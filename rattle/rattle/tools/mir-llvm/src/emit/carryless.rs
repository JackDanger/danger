use super::*;

impl FunctionEmitter<'_, '_, '_> {
    pub(super) fn carryless_in_hardware(&self, width: u32) -> bool {
        width <= 128
            && match self.module.target {
                Target::X86_64 => self.module.features.has(self.feature_set, "pclmul"),
                Target::Aarch64 => self.module.features.has(self.feature_set, "aes"),
                Target::Riscv64 => false,
            }
    }

    fn carryless_product(&mut self, a: &str, b: &str) -> String {
        let product = self.fresh();
        match self.module.target {
            Target::X86_64 => {
                self.module.declare("declare <2 x i64> @llvm.x86.pclmulqdq(<2 x i64>, <2 x i64>, i8)");
                let (left, right, pair) = (self.fresh(), self.fresh(), self.fresh());
                self.line(&format!("{left} = insertelement <2 x i64> zeroinitializer, i64 {a}, i64 0"));
                self.line(&format!("{right} = insertelement <2 x i64> zeroinitializer, i64 {b}, i64 0"));
                self.line(&format!("{pair} = call <2 x i64> @llvm.x86.pclmulqdq(<2 x i64> {left}, <2 x i64> {right}, i8 0)"));
                self.line(&format!("{product} = bitcast <2 x i64> {pair} to i128"));
            }
            Target::Aarch64 => {
                self.module.declare("declare <16 x i8> @llvm.aarch64.neon.pmull64(i64, i64)");
                let bytes = self.fresh();
                self.line(&format!("{bytes} = call <16 x i8> @llvm.aarch64.neon.pmull64(i64 {a}, i64 {b})"));
                self.line(&format!("{product} = bitcast <16 x i8> {bytes} to i128"));
            }
            Target::Riscv64 => unreachable!("RISC-V has no such product before Zbc"),
        }
        product
    }

    pub(super) fn carryless_low(&mut self, ty: Ty, a: &str, b: &str, result: &str) {
        if bits_of(ty) <= 64 {
            let (a, b) = (self.convert_integer(ty, a, 64, false), self.convert_integer(ty, b, 64, false));
            let product = self.carryless_product(&a, &b);
            self.narrow_from_i128(&product, ty, result);
            return;
        }
        let (high_a, high_b, high, narrow) = (self.fresh(), self.fresh(), self.fresh(), self.fresh());
        self.line(&format!("{high_a} = lshr i128 {a}, 64"));
        self.line(&format!("{high_b} = lshr i128 {b}, 64"));
        self.line(&format!("{high} = or i128 {high_a}, {high_b}"));
        self.line(&format!("{narrow} = icmp eq i128 {high}, 0"));
        let slot = self.alloca(16, 16);
        let (fast, slow, join) = (self.label(), self.label(), self.label());
        self.terminate(&format!("br i1 {narrow}, label %{fast}, label %{slow}"));
        self.start_block(&fast);
        let (low_a, low_b) = (self.fresh(), self.fresh());
        self.line(&format!("{low_a} = trunc i128 {a} to i64"));
        self.line(&format!("{low_b} = trunc i128 {b} to i64"));
        let product = self.carryless_product(&low_a, &low_b);
        self.line(&format!("store i128 {product}, ptr {slot}, align 16"));
        self.terminate(&format!("br label %{join}"));
        self.start_block(&slow);
        let wide = self.runtime_bits("rattle_carryless_low", ty, a, b);
        self.line(&format!("store i128 {wide}, ptr {slot}, align 16"));
        self.terminate(&format!("br label %{join}"));
        self.start_block(&join);
        self.line(&format!("{result} = load i128, ptr {slot}, align 16"));
    }

    pub(super) fn carryless_halves(&mut self, width: u32, a: &str, b: &str) -> (String, String) {
        let ty = Ty::Int(int_of_width(width));
        let (a, b) = (self.convert_integer(ty, a, 64, false), self.convert_integer(ty, b, 64, false));
        let product = self.carryless_product(&a, &b);
        let (low, shifted, high) = (self.fresh(), self.fresh(), self.fresh());
        self.narrow_from_i128(&product, ty, &low);
        self.line(&format!("{shifted} = lshr i128 {product}, {width}"));
        self.narrow_from_i128(&shifted, ty, &high);
        (low, high)
    }
}
