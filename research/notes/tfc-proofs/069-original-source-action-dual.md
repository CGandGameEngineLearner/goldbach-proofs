> 项目内部纸面论证，未经同行评审。与冻结命题及内部独立复核的对照见[成果索引](../tfc-proof-index.md)。原稿与阅读副本的 SHA-256 见附件清单。

# Original source/action dual test and complete ground-projection exclusion

Route 254. Author: TFC project records 项目内部记录. Fixed Gamma/unit (3,1,3/2,4). See 原记录 declaration.json and coord-check.json. Use dmu=dOmega/(2 pi^2), v=(1+t)/2 and x_l=int W U_l dmu. The first m+1 entries have the same normalization for either the seven-low or five-low description.

## A necessary family for every original representative

For a centered positive original ground, put w=sqrt(u), y=w/v and W=V/v=y+v^4 y^5. At finite radii all formulas use the physical source. On the sphere the exact equation is W=T0(5v y^3). The pole has zero measure and the reviewed full-tail R10 formula supplies its continuous representative. The Jacobian gives a_g=A(u)/(250 pi^2)=int v y^4 dmu. The original variational competitor in Route234 gives a_g<=a_+=n/d with
```
n=277719101830822407068413473217364339758390514616179200088,   d=2^192.
```
Coordinate x_l times l+1 is the U_l coefficient of the exact full source. For every real P=sum_(l=0)^m p_l U_l define J(P)=sum p_l(l+1)x_l. With P_+=max(P,0), positivity and weighted Holder imply
```
J(P) = 5 int v y^3 P dmu <= 5 a_g^(3/4) (int v P_+^4 dmu)^(1/4).
```
Use -P for the corresponding lower bound. An immediately evaluable, symmetric consequence is |J(P)|^4 <=625 a_+^3 int v P^4 dmu; the integral on the right is the constant Chebyshev coefficient of the full polynomial v P^4. The identity uses the whole unknown source. Neither the cut nor the formula for the polynomial integral fixes any omitted low or high coordinates or physical source mass. The earlier degree-22 positivity test of Route188 was in the R2 chart and did not impose this R10 original-action norm budget.

## A global scalar result and its relevance to the previous cell

With P=1 and int v dmu=1/2 one obtains
```
0<x_0 <= 5(a_+^3/2)^(1/4) < 41/100 .
```
All comparisons are rational after raising to the fourth power: 45n<2d, hence x_0^4 < 2500/91125 < (41/100)^4. Thus all of the slab x_0>=41/100 is impossible for original centered grounds, including every point above any choice of x_1,...,x_4. The cell fixed in Route253 has x_0>=5/12-1/10000>41/100. Its projection onto the first five coordinates therefore has no original-ground completion. This proof does not use the Route253 residual sign or a provisional five-mode contraction. In particular the bound excludes the slab even if modes 5 and 6 leave the seven-dimensional box.

This original-ground decision is already sufficient throughout that projected region. The separate seven-dimensional sign certificate has a different consequence: no zero of the all-real auxiliary equation lies in the full seven-cell. Projecting that latter statement alone cannot certify that its entire five-projection is free of auxiliary zeros. The strip is compatible with the certified local reference's prior bound x_0<34/100; the present upper does not identify the reference as a ground.

## Sharp logical limitation of this proposed filter

For any 1/5<=e<=1/4, the relaxed source y=e gives 5v e^3 as source. Its diagonal inverse moments are
```
x_0=(5/2)e^3,   x_1=(5/8)e^3,   x_l=0 for l>=2 .
```
Indeed v=(2+U_1)/4. The mass for the Holder calculation is int v e^4 dmu=e^4/2<a_+ (use 11/250<a_+). The entire family therefore passes *all* the signed-polynomial cuts using the common competitor budget, with any polynomial degree. The weighted ellipsoid also admits it: sum(l+1)x_l^2=(225/32)e^6<7/25. This test deliberately does not assign original ground status or original Pohozaev equality to the trial y=e.

For a direct discriminator on the actual seven-coordinate reduced map, let P_e=x_0+x_1 U_1, so 0<P_e<=(15/4)e^3<=15/256. Testing the trial W=P_e stays on the physical scalar branch: vP_e<=15/256<3 and r^2 vP_e=100(1-v)P_e<48. Since 0<=F(z)<=z^3 for z>=0, ||N(P_e)||_2<=5(15/4)^3 e^9. In Route196's exact seven-low graph h_7, ||h_7||_2 <= (7/8)||h_7||_2+||N(P_e)||_2/8, hence ||h_7||_2<=||N(P_e)||_2. The complete true auxiliary residual at these data satisfies
```
R_0(x) <= 8||N(P_e)||_2 - (5/2)e^3
       <= [40(15/4)^3/4^6 - 5/2]e^3 < 0.
```
For the independently adjudicated five-low reduction of Route251 the analogous statement, conditional only on its proved 17/3 bound, uses ||h_5||<=3||N(P_e)|| and ||N(P_e+h_5)||<=18||N(P_e)||. The same upper reads [90(15/4)^3/4^6-5/2]e^3<0. This supplementary calculation is not a premise of the ground cap. It illustrates why even the full polynomial family coupled to a sharp upper action cannot substitute for the actual stationary equation. It establishes no impossibility of combining the residual and other ground filters.

## Investment and status

The new cut acts on the whole domain before any box-by-box computation and qualifies Route253's incremental value for grounds. Adding more directions to this necessary family alone cannot eliminate the explicit relaxed survivors. The remaining original decision is the existence of a second lowest-action genuine zero in the surviving domain, or identification of all grounds with a validated local solution. Parent open; this pre-Lean analytic work has no formal acceptance or complete global count. Primary premises are Route196 common-scale-seven-low, and Route234 certified-root-ownP-consumer with their independent reviews.
