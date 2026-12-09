> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# One closed R10 cell with negative exact residual

Route 253. Author: TFC project records 项目内部记录. Fixed Gamma/unit (N,alpha,p,q)=(3,1,3/2,4). Predispatch: 原记录 declaration.json and coord-check.json. The earlier failed preparation misclassified the administrative test and performed no mathematics. This proof is independently reviewable from elementary rational comparisons and the previously reviewed full-field Route196 theorem.

## Statement

Let dmu=dOmega/(2 pi^2), t=(100-r^2)/(100+r^2), v=(1+t)/2, and U_l the Chebyshev polynomials of the second kind, orthonormal for radial dmu. Write x_l(f)=int f U_l dmu. Define
```
y=(1+8v)/12,    W0=y+v^4 y^5,
B={x in R^7 : |x_l-x_l(W0)|<=1/10000 (l=0,...,6)}.
```
The zero-mode row of the exact Route196 residual in these normalized coordinates is less than -1/250 everywhere on the closed box B. Hence no auxiliary zero and no centered original ground projects there. The entire box is inside the projected variational upper ellipsoid derived from Route234 and outside the low projection of Route233's entire closed reference ball.

## Physical extension and finite trial defect

Write w=vy. The original nonlinearity is F(w+w^5)=w^3. Here 0<=y<=3/4, vW0=w+w^5<2. For the radial tail band use
```
(1-v)(y+v^4 y^5)
 <= (1/12+2/3)^2/(4*(2/3)) + (256/3125)*(3/4)^5 < 12/25.
```
The first maximum is from completing a square. The second uses the maximum of (1-v)v^4 at v=4/5. Since r^2=100(1-v)/v, this proves r^2 vW0<=48 including endpoints by limits. Thus the extended source equals the original one pointwise, N(W0)=5 v y^3 of degree four. It has no high part for Q projecting onto l>=7. The actual nearby solutions always use the all-real extension with the complete infinite high space.

For binomial coefficients outside their natural range use zero. Expansion of v^k=(1+z)^(2k)/(4^k z^k) for t=(z+z^-1)/2 gives
```
b(k,l)=x_l(v^k)=[binom(2k,k-l)-binom(2k,k-l-2)]/4^k.
```
Indeed U_l=z^l+z^(l-2)+...+z^(-l), so subtraction extracts the coefficient. All b(k,l) are nonnegative. Consequently for B_l=x_l(v^4 y^5),
```
B_l = sum_{j=0}^5 binom(5,j) 8^j b(4+j,l)/12^5 .
```
Only l=7,8,9 contribute to QW0. Raising each denominator to 4^9 gives
```
||QW0||_2 <= B_7+B_8+B_9
 = [5120*16 + 20480*(16+1)*4 + 32768*(152+18+1)]/(248832*262144)
 = 7077888/(248832*262144) < 1/8000 .
```
Here and below L2 uses dmu. Since x_0(v),...,x_0(v^4) are 1/2,5/16,7/32,21/128,
```
x_0(N(W0)) = (5/1728)*(1/2+24*(5/16)+192*(7/32)+512*(21/128)) =335/864.
x_0(W0) >= x_0(y)=5/12,  hence x_0(N(W0))-x_0(W0) <= -25/864.
```

## Passing from a polynomial to every exact high response

Route196 supplies ||N(f)-N(g)||_2<=7||f-g||_2, ||QT0||<=1/8, and for every x a unique h(x)=QT0 N(x+h(x)). Identify low coordinates with their polynomial and put W_x=x+h(x), delta=||x-PW0||_2<=sqrt(7)/10000<3/10000. Subtract the exact high equation from the trial high field. Since QT0N(W0)=0,
```
||h(x)-QW0||_2 <= (7/8)*(delta+||h(x)-QW0||_2) + ||QW0||_2 .
||W_x-W0||_2 <= 8*(delta+||QW0||_2).
```
The degree-zero eigenvalue of T0 is one. On the entire closed box,
```
R_0(x) = x_0(N(W_x))-x_0
 <= -25/864 + 56*(3/10000+1/8000)+1/10000
 = -25/864+239/10000 < -1/250 .
```
The estimate uses every high mode through the fixed-point equation. Only the trial defect has finite support.

## Location relative to original necessary bounds

With coefficients in these coordinates, Route196 gives F(V)=v^2 N(W)/5, V=vW and dx=125 v^-3 dOmega. For a true ground this yields D=int V F(V) dx=50 pi^2 sum_{l>=0}(l+1)x_l^2 by the true equation. Therefore Route234's D=9A/7 and A<=250 pi^2 n/d give K=45n/(7d) as a necessary upper on the weighted sum. Here n=277719101830822407068413473217364339758390514616179200088 and d=2^192. Direct comparison gives 11/250<n/d<1/20 and hence K>7/25. The low-coordinate ellipsoid below uses the projected necessary bound and makes no assertion of attainability.

For completeness, b(k,l) is an averaging recurrence in k with coefficients 1/4,1/2,1/4 and the boundary b(k,-1)=0 in that recurrence, by U_1 U_l=U_(l+1)+U_(l-1), U_(-1)=0. Therefore max_l b(k,l) is nonincreasing in k. The binomial formula gives maxima 572/4096<1/6 at k=6 and 2002/16384<1/8 at k=7. Also b(k,l)<=1 by evaluation at t=1. Thus
```
B_l <= [1+40+640/6+(5120+20480+32768)/8]/248832 < 3/100 .
```
For the constant mode, v in [0,1] gives b(k,0)<=b(4,0)=21/128<1/5 for k>=4 and b(k,0)<=b(7,0)=1430/16384<9/100 for k>=7. Hence B_0<[(1+40+640)/5+(5120+20480+32768)*9/100]/248832<22/1000. Throughout B, |x_0|<44/100 and |x_1|<197/1000, using x_1(y)=1/6. For 2<=l<=6, |x_l|<301/10000 and by positivity and U_l(1)=l+1,
```
sum_{l=2}^6 (l+1)|x_l| <= (3/4)^5+25/10000 < 24/100 .
sum_{l=0}^6(l+1)x_l^2 < (44/100)^2+2*(197/1000)^2+(301/10000)*(24/100) < 7/25 < K .
```
This also puts the box inside the much larger Route196 low ball. A coordinate in a projected necessary set need not have a physical extension.

## Separation from the whole validated local capture ball

For any y' in Route233's closed coefficient ball ||y'-ybar||_A<=1/100, positivity and |y'-ybar|<=1/100 hold on the full interval. The complete Route239 peak certificate proves v(ybar+1/100)<1. The Route234 moment certificate gives int v(ybar+1/100)^4 dmu<=n/d. Since v^3 y'<=vy'<=1,
```
x_0(y'+v^4(y')^5) <= x_0(ybar)+1/100 + int v(ybar+1/100)^4 dmu < 34/100.
```
Here x_0(ybar) is the first Z coefficient y[0] of the frozen Route233 input, whose binary64 value is below 7/25 (the stored number begins 0.271048904274229). Its approved SHA256 is 58061348C3BA82B27BF310E55483046AB828C6D5F453CAB35CBB1DAAEA16D6C9. In B we have x_0>=5/12-1/10000>2/5. This gap applies to every profile in the reference ball.

## Scope and evidence

Route187 concerned a different S2 chart and a constant-dominated 32-mode tube. Route188's degree-22 source inequality uses a different projection. The bound above excludes zeros of the full auxiliary R10 equation itself and is stronger locally than removing only non-ground zeros by a variational filter. No assertion of disjointness from every historical cut is needed or proved. There is no partition of the surviving candidate region, proof of uniqueness beyond the local ball, ground identification for the reference, formalization, or parent proof credit. Repetition on unguided nearby boxes has no established return. The references used here are Route196 common-scale-seven-low and review, Route233 polynomial-lift-local-test and review, Route234 certified-root-ownP-consumer and review, and Route239 certified-reference-secant-falsifier and review.
