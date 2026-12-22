typedef double double_t;
typedef float float_t;

#define isnan(x) __builtin_isnan(x)

double ceil(double);
float ceilf(float);
double floor(double);
float floorf(float);
double fma(double, double, double);
float fmaf(float, float, float);
double fmod(double, double);
float fmodf(float, float);
double rint(double);
float rintf(float);
double round(double);
float roundf(float);
double scalbn(double, int);
double trunc(double);
float truncf(float);
