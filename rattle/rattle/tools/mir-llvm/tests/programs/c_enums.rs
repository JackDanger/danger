use std::mem::size_of;

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Debug)]
enum Color {
    Red,
    Green = 5,
    Blue,
}

#[repr(C)]
#[derive(Clone, Copy)]
enum Signed {
    Low = -2,
    High = 0x7fff_ffff,
}

#[repr(C, u8)]
#[derive(Clone, Copy)]
enum Small {
    A,
    B = 200,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
enum Shape {
    Point,
    Circle(u8),
    Rect { width: u16, height: u64 },
}

#[repr(C, u8)]
#[derive(Clone, Copy, Debug)]
enum Packet {
    Empty,
    Byte(u8),
    Wide(u32, u16),
}

#[repr(C)]
struct Holder {
    flag: u8,
    color: Color,
    tail: u8,
}

fn main() {
    println!("{}", size_of::<Color>());
    println!("{}", size_of::<Option<Color>>());
    println!("{}", size_of::<Signed>());
    println!("{}", size_of::<Small>());
    println!("{}", size_of::<Holder>());
    println!("{} {} {}", Color::Red as i32, Color::Green as i32, Color::Blue as i32);
    println!("{} {}", Signed::Low as i32, Signed::High as i32);
    println!("{} {}", Small::A as u8, Small::B as u8);
    let holder = Holder { flag: 1, color: Color::Blue, tail: 2 };
    println!("{} {:?} {}", holder.flag, holder.color, holder.tail);
    let bytes: [u8; 4] = unsafe { std::mem::transmute(Color::Blue) };
    println!("{:?}", bytes);
    let green: Color = unsafe { std::mem::transmute(5u32) };
    println!("{:?} {}", green, green == Color::Green);
    println!("{} {}", size_of::<Shape>(), size_of::<Packet>());
    println!("{}", size_of::<Option<Shape>>());
    let shapes = [Shape::Point, Shape::Circle(3), Shape::Rect { width: 4, height: 5 }];
    for shape in shapes {
        let tag = unsafe { *(&shape as *const Shape as *const u32) };
        println!("{:?} {}", shape, tag);
    }
    let rect = Shape::Rect { width: 0x0102, height: 7 };
    let base = &rect as *const Shape as *const u8;
    let width = unsafe { *(base.add(8) as *const u16) };
    let height = unsafe { *(base.add(16) as *const u64) };
    println!("{:#x} {}", width, height);
    let wide = Packet::Wide(0x0a0b0c0d, 0x0e0f);
    let base = &wide as *const Packet as *const u8;
    let tag = unsafe { *base };
    let first = unsafe { *(base.add(4) as *const u32) };
    let second = unsafe { *(base.add(8) as *const u16) };
    println!("{:?} {} {:#x} {:#x}", wide, tag, first, second);
    if let Packet::Byte(value) = Packet::Byte(9) {
        println!("{value}");
    }
}
