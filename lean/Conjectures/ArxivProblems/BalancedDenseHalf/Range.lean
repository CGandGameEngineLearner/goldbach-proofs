import Conjectures.ArxivProblems.BalancedDenseHalf.Transfer

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
namespace State

set_option maxHeartbeats 1100000 in
theorem commonRows {z : State}
    (h0 : 0 ≤ z.E-4*target)
    (h1 : 0 ≤ z.d^2/4-z.e)
    (h2 : 0 ≤ z.c^2/3-z.H)
    (h3 : 0 ≤ z.d*z.c-z.M)
    (h4 : 0 ≤ z.c*z.D-z.xi)
    (h5 : 0 ≤ (z.d*z.U-2*z.e+z.M)*z.D+z.d*z.xi)
    (h6 : 0 ≤ (z.d-2*z.E)*z.D+z.xi)
    (h8 : 0 ≤ z.K+z.s^2/4)
    (h9 : 0 ≤ z.X)
    (h10 : 0 ≤ z.N)
    (h11 : 0 ≤ z.r^2/4-z.X)
    (h13 : 0 ≤ z.r*z.p-z.S)
    (h15 : 0 ≤ (z.m+z.U*z.p-z.S)*z.D+z.p*z.xi)
    (h16 : 0 ≤ (z.N+z.U*z.r-z.B)*z.D+z.r*z.xi)
    (h17 : 0 ≤ z.c*z.p-z.m)
    (h18 : 0 ≤ z.c*z.r-z.N)
    (h20 : 0 ≤ z.K*z.r^2+z.s^2*z.X-z.s*z.r*z.N)
    (h27 : 0 ≤ z.J+2*z.e-z.d*z.s)
    (h33 : ∀ u v : ℝ, 0 ≤ z.score 1 u v)
    (h37 : ∀ u v : ℝ, 0 ≤ (z.p+4*z.r)*z.F-beta*(z.S+4*z.B)+9/4*z.r*z.X+ tangent (2*z.S) z.p u+tangent (z.S+5*z.X) z.r v)
    (h38 : ∀ u : ℝ, 0 ≤ z.W+tangent (2*z.e) z.d u)
    (h41 : ∀ u v : ℝ, 0 ≤ z.Z+z.D*(-z.U*z.M+z.W/4+tangent (z.m-z.S/2) z.p u+ tangent (z.N-z.B/2) z.r v)) :
    z.Meets 2620065820543 := by
  have p0 : z.Pass 0 := by
    intro u v w hw
    exact h0
  have p1 : z.Pass 1 := by
    intro u v w hw
    exact h1
  have p2 : z.Pass 2 := by
    intro u v w hw
    exact h2
  have p3 : z.Pass 3 := by
    intro u v w hw
    exact h3
  have p4 : z.Pass 4 := by
    intro u v w hw
    exact h4
  have p5 : z.Pass 5 := by
    intro u v w hw
    exact h5
  have p6 : z.Pass 6 := by
    intro u v w hw
    exact h6
  have p8 : z.Pass 8 := by
    intro u v w hw
    exact h8
  have p9 : z.Pass 9 := by
    intro u v w hw
    exact h9
  have p10 : z.Pass 10 := by
    intro u v w hw
    exact h10
  have p11 : z.Pass 11 := by
    intro u v w hw
    exact h11
  have p13 : z.Pass 13 := by
    intro u v w hw
    exact h13
  have p15 : z.Pass 15 := by
    intro u v w hw
    exact h15
  have p16 : z.Pass 16 := by
    intro u v w hw
    exact h16
  have p17 : z.Pass 17 := by
    intro u v w hw
    exact h17
  have p18 : z.Pass 18 := by
    intro u v w hw
    exact h18
  have p20 : z.Pass 20 := by
    intro u v w hw
    exact h20
  have p27 : z.Pass 27 := by
    intro u v w hw
    exact h27
  have p33 : z.Pass 33 := by
    intro u v w hw
    exact h33 u v
  have p37 : z.Pass 37 := by
    intro u v w hw
    exact h37 u v
  have p38 : z.Pass 38 := by
    intro u v w hw
    exact h38 u
  have p41 : z.Pass 41 := by
    intro u v w hw
    exact h41 u v
  exact ((((((((((((((((((((((Meets.single p0).join (Meets.single p1)).join (Meets.single p2)).join (Meets.single p3)).join (Meets.single p4)).join (Meets.single p5)).join (Meets.single p6)).join (Meets.single p8)).join (Meets.single p9)).join (Meets.single p10)).join (Meets.single p11)).join (Meets.single p13)).join (Meets.single p15)).join (Meets.single p16)).join (Meets.single p17)).join (Meets.single p18)).join (Meets.single p20)).join (Meets.single p27)).join (Meets.single p33)).join (Meets.single p37)).join (Meets.single p38)).join (Meets.single p41))

set_option maxHeartbeats 1100000 in
theorem negKRows {z : State}
    (h7 : 0 ≤ z.d*z.s-2*z.e)
    (h12 : 0 ≤ z.s*z.p-z.S)
    (h14 : 0 ≤ z.s*z.r-z.B)
    (h19 : 0 ≤ -z.K)
    (h30 : 0 ≤ -(z.J+2*z.e-z.d*z.s))
    (h39 : ∀ u v : ℝ, 0 ≤ z.moment z.s z.s u v)
    (h40 : ∀ u v : ℝ, 0 ≤ z.moment z.r z.s u v)
    (h42 : ∀ u v : ℝ, 0 ≤ z.lambda z.s u v) :
    z.Meets 6048388239488 := by
  have p7 : z.Pass 7 := by
    intro u v w hw
    exact h7
  have p12 : z.Pass 12 := by
    intro u v w hw
    exact h12
  have p14 : z.Pass 14 := by
    intro u v w hw
    exact h14
  have p19 : z.Pass 19 := by
    intro u v w hw
    exact h19
  have p30 : z.Pass 30 := by
    intro u v w hw
    exact h30
  have p39 : z.Pass 39 := by
    intro u v w hw
    exact h39 u v
  have p40 : z.Pass 40 := by
    intro u v w hw
    exact h40 u v
  have p42 : z.Pass 42 := by
    intro u v w hw
    exact h42 u v
  exact ((((((((Meets.single p7).join (Meets.single p12)).join (Meets.single p14)).join (Meets.single p19)).join (Meets.single p30)).join (Meets.single p39)).join (Meets.single p40)).join (Meets.single p42))

set_option maxHeartbeats 1100000 in
theorem smallPRows {z : State}
    (h21 : 0 ≤ z.s-z.p)
    (h22 : 0 ≤ (z.K-z.m)*z.r^2+(z.s-z.p)*z.r*(z.S-z.N)+(z.s-z.p)^2*z.X)
    (h34 : ∀ u v : ℝ, 0 ≤ z.score (1/2) u v)
    (h35 : ∀ u v : ℝ, 0 ≤ z.score (3/2) u v)
    (h36 : ∀ u v : ℝ, 0 ≤ z.score 2 u v) :
    z.Meets 120265375744 := by
  have p21 : z.Pass 21 := by
    intro u v w hw
    exact h21
  have p22 : z.Pass 22 := by
    intro u v w hw
    exact h22
  have p34 : z.Pass 34 := by
    intro u v w hw
    exact h34 u v
  have p35 : z.Pass 35 := by
    intro u v w hw
    exact h35 u v
  have p36 : z.Pass 36 := by
    intro u v w hw
    exact h36 u v
  exact (((((Meets.single p21).join (Meets.single p22)).join (Meets.single p34)).join (Meets.single p35)).join (Meets.single p36))

set_option maxHeartbeats 1100000 in
theorem secondRows {z : State}
    (h23 : 0 ≤ z.r-z.a)
    (h24 : 0 ≤ (z.U*z.r-z.B+z.N)*z.c-z.xi*z.r)
    (h25 : 0 ≤ z.onLeft z.X z.N)
    (h26 : 0 ≤ z.onRight z.X z.N z.B)
    (h28 : 0 ≤ z.f*z.r-z.a)
    (h29 : 0 ≤ z.balance z.B z.N)
    (h31 : 0 ≤ -(z.f*z.r-z.a))
    (h32 : 0 ≤ -z.balance z.B z.N) :
    z.Meets 7373586432 := by
  have p23 : z.Pass 23 := by
    intro u v w hw
    exact h23
  have p24 : z.Pass 24 := by
    intro u v w hw
    exact h24
  have p25 : z.Pass 25 := by
    intro u v w hw
    exact h25
  have p26 : z.Pass 26 := by
    intro u v w hw
    exact h26
  have p28 : z.Pass 28 := by
    intro u v w hw
    exact h28
  have p29 : z.Pass 29 := by
    intro u v w hw
    exact h29
  have p31 : z.Pass 31 := by
    intro u v w hw
    exact h31
  have p32 : z.Pass 32 := by
    intro u v w hw
    exact h32
  exact ((((((((Meets.single p23).join (Meets.single p24)).join (Meets.single p25)).join (Meets.single p26)).join (Meets.single p28)).join (Meets.single p29)).join (Meets.single p31)).join (Meets.single p32))

set_option maxHeartbeats 1100000 in
theorem nonnegKRows {z : State}
    (h43 : 0 ≤ z.d*cap-2*z.e)
    (h44 : 0 ≤ cap*z.p-z.S)
    (h45 : 0 ≤ cap*z.r-z.B)
    (h46 : 0 ≤ z.K)
    (h47 : 0 ≤ z.d*z.s-z.J)
    (h48 : 0 ≤ cap*(z.d*z.s-z.J)-2*z.s*z.e)
    (h51 : ∀ u v : ℝ, 0 ≤ z.moment cap cap u v)
    (h52 : ∀ u v : ℝ, 0 ≤ z.moment z.r cap u v)
    (h53 : ∀ u : ℝ, 0 ≤ z.W+z.d*z.s^2-4*z.s*z.e+tangent (2*z.e+2*z.J-z.d*z.s) z.d u)
    (h54 : ∀ u v : ℝ, 0 ≤ z.lambda cap u v) :
    z.Meets 34331151065677824 := by
  have p43 : z.Pass 43 := by
    intro u v w hw
    exact h43
  have p44 : z.Pass 44 := by
    intro u v w hw
    exact h44
  have p45 : z.Pass 45 := by
    intro u v w hw
    exact h45
  have p46 : z.Pass 46 := by
    intro u v w hw
    exact h46
  have p47 : z.Pass 47 := by
    intro u v w hw
    exact h47
  have p48 : z.Pass 48 := by
    intro u v w hw
    exact h48
  have p51 : z.Pass 51 := by
    intro u v w hw
    exact h51 u v
  have p52 : z.Pass 52 := by
    intro u v w hw
    exact h52 u v
  have p53 : z.Pass 53 := by
    intro u v w hw
    exact h53 u
  have p54 : z.Pass 54 := by
    intro u v w hw
    exact h54 u v
  exact ((((((((((Meets.single p43).join (Meets.single p44)).join (Meets.single p45)).join (Meets.single p46)).join (Meets.single p47)).join (Meets.single p48)).join (Meets.single p51)).join (Meets.single p52)).join (Meets.single p53)).join (Meets.single p54))

set_option maxHeartbeats 1100000 in
theorem extraDRows {z : State}
    (h49 : 0 ≤ 2*z.X-(z.s-z.p)*cap)
    (h50 : 0 ≤ (z.K-z.m+(z.s-z.p)*(z.p+z.s)/4)*z.c-(z.s-z.p)*z.H/2) :
    z.Meets 1688849860263936 := by
  have p49 : z.Pass 49 := by
    intro u v w hw
    exact h49
  have p50 : z.Pass 50 := by
    intro u v w hw
    exact h50
  exact ((Meets.single p49).join (Meets.single p50))

set_option maxHeartbeats 1100000 in
theorem otherDRows {z : State}
    (h55 : 0 ≤ (z.s-z.p)*cap-2*z.X) :
    z.Meets 36028797018963968 := by
  have p55 : z.Pass 55 := by
    intro u v w hw
    exact h55
  exact (Meets.single p55)

set_option maxHeartbeats 1100000 in
theorem largePRows {z : State}
    (h56 : 0 ≤ z.p-z.s)
    (h57 : 0 ≤ z.K*z.p-z.s*z.m) :
    z.Meets 216172782113783808 := by
  have p56 : z.Pass 56 := by
    intro u v w hw
    exact h56
  have p57 : z.Pass 57 := by
    intro u v w hw
    exact h57
  exact ((Meets.single p56).join (Meets.single p57))

set_option maxHeartbeats 1100000 in
theorem outsidePRows {z : State}
    (h58 : 0 ≤ z.outside z.p z.m 0) :
    z.Meets 288230376151711744 := by
  have p58 : z.Pass 58 := by
    intro u v w hw
    exact h58
  exact (Meets.single p58)

set_option maxHeartbeats 1100000 in
theorem degree44Rows {z : State}
    (h59 : 0 ≤ (44/100-z.c)*z.p-z.S+z.m) :
    z.Meets 576460752303423488 := by
  have p59 : z.Pass 59 := by
    intro u v w hw
    exact h59
  exact (Meets.single p59)

set_option maxHeartbeats 1100000 in
theorem degree43Rows {z : State}
    (h60 : 0 ≤ (43/100-z.c)*z.p-z.S+z.m) :
    z.Meets 1152921504606846976 := by
  have p60 : z.Pass 60 := by
    intro u v w hw
    exact h60
  exact (Meets.single p60)

set_option maxHeartbeats 1100000 in
theorem firstRows {z : State}
    (h61 : 0 ≤ z.outside z.r z.N z.X)
    (h62 : 0 ≤ z.p-z.a)
    (h63 : 0 ≤ (z.U*z.p-z.S+z.m)*z.c-z.xi*z.p)
    (h64 : 0 ≤ z.onLeft 0 z.m)
    (h65 : 0 ≤ z.onRight 0 z.m z.S)
    (h66 : 0 ≤ z.f*z.p-z.a)
    (h67 : 0 ≤ z.balance z.S z.m)
    (h68 : 0 ≤ -(z.f*z.p-z.a))
    (h69 : 0 ≤ -z.balance z.S z.m) :
    z.Meets 1178285777708197609472 := by
  have p61 : z.Pass 61 := by
    intro u v w hw
    exact h61
  have p62 : z.Pass 62 := by
    intro u v w hw
    exact h62
  have p63 : z.Pass 63 := by
    intro u v w hw
    exact h63
  have p64 : z.Pass 64 := by
    intro u v w hw
    exact h64
  have p65 : z.Pass 65 := by
    intro u v w hw
    exact h65
  have p66 : z.Pass 66 := by
    intro u v w hw
    exact h66
  have p67 : z.Pass 67 := by
    intro u v w hw
    exact h67
  have p68 : z.Pass 68 := by
    intro u v w hw
    exact h68
  have p69 : z.Pass 69 := by
    intro u v w hw
    exact h69
  exact (((((((((Meets.single p61).join (Meets.single p62)).join (Meets.single p63)).join (Meets.single p64)).join (Meets.single p65)).join (Meets.single p66)).join (Meets.single p67)).join (Meets.single p68)).join (Meets.single p69))

set_option maxHeartbeats 1100000 in
theorem strongRows {z : State}
    (h70 : 0 ≤ z.e-z.s*cap)
    (h72 : ∀ u v : ℝ, 0 ≤ z.shortLambda u v) :
    z.Meets 5902958103587056517120 := by
  have p70 : z.Pass 70 := by
    intro u v w hw
    exact h70
  have p72 : z.Pass 72 := by
    intro u v w hw
    exact h72 u v
  exact ((Meets.single p70).join (Meets.single p72))

set_option maxHeartbeats 1100000 in
theorem regRows {z : State}
    (h71 : 0 ≤ z.s*z.c-z.H) :
    z.Meets 2361183241434822606848 := by
  have p71 : z.Pass 71 := by
    intro u v w hw
    exact h71
  exact (Meets.single p71)

set_option maxHeartbeats 1100000 in
theorem weakRows {z : State}
    (h73 : 0 ≤ -(z.e-z.s*cap)) :
    z.Meets 9444732965739290427392 := by
  have p73 : z.Pass 73 := by
    intro u v w hw
    exact h73
  exact (Meets.single p73)

set_option maxHeartbeats 1100000 in
theorem tiltedDRows {z : State}
    (h74 : 0 ≤ (z.S-z.s*z.p)*z.A-z.M*z.p)
    (h75 : ∀ u v w : ℝ, 0 ≤ w → 0 ≤ z.tilted u v (v+w)) :
    z.Meets 56668397794435742564352 := by
  have p74 : z.Pass 74 := by
    intro u v w hw
    exact h74
  have p75 : z.Pass 75 := by
    intro u v w hw
    exact h75 u v w hw
  exact ((Meets.single p74).join (Meets.single p75))

set_option maxHeartbeats 1100000 in
theorem plainDRows {z : State}
    (h76 : 0 ≤ -((z.S-z.s*z.p)*z.A-z.M*z.p)) :
    z.Meets 75557863725914323419136 := by
  have p76 : z.Pass 76 := by
    intro u v w hw
    exact h76
  exact (Meets.single p76)

set_option maxHeartbeats 1100000 in
theorem tiltedPRows {z : State}
    (h77 : 0 ≤ (z.p-z.s)*z.A-z.M)
    (h78 : 0 ≤ z.p*z.lead-(z.S-z.m)*z.sf) :
    z.Meets 453347182355485940514816 := by
  have p77 : z.Pass 77 := by
    intro u v w hw
    exact h77
  have p78 : z.Pass 78 := by
    intro u v w hw
    exact h78
  exact ((Meets.single p77).join (Meets.single p78))

set_option maxHeartbeats 1100000 in
theorem plainPRows {z : State}
    (h79 : 0 ≤ -((z.p-z.s)*z.A-z.M)) :
    z.Meets 604462909807314587353088 := by
  have p79 : z.Pass 79 := by
    intro u v w hw
    exact h79
  exact (Meets.single p79)

end State
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
namespace State

structure Ranges (z : State) : Prop where
  s0 : 0 ≤ z.s
  s1 : z.s ≤ 1/2
  f0 : 0 ≤ z.f
  f1 : z.f ≤ 1
  t0 : 0 ≤ z.t
  t1 : z.t ≤ 1
  e0 : 0 ≤ z.e
  e1 : z.e ≤ 1/5
  e2 : z.e ≤ z.d^2/4
  e3 : z.e ≤ cap*z.d/2
  h0 : 0 ≤ z.H
  h1 : z.H ≤ z.c^2/3
  x0 : 0 ≤ z.xi
  x1 : 4*target ≤ z.E
  r0 : 0 ≤ z.S
  r1 : z.S ≤ 1/5
  m0 : 0 ≤ z.m
  m1 : z.m ≤ 1/5
  j0 : 0 ≤ z.J
  j1 : z.J ≤ 38/100

def InSlice (z : State) (l h : ℕ) := (l:ℝ) ≤ 1000*z.s ∧ 1000*z.s ≤ (h:ℝ)
def InZone (z : State) (p q : ℕ) := (p:ℝ) ≤ 1000*z.p ∧ 1000*z.p ≤ (q:ℝ)

def edgeCap (h : ℕ) := min 800000 (min ((500+h)^2) (770*(500+h)))

def fits (b : Cell) (l h p q : ℕ) : Bool :=
  decide (b.low 0 ≤ 500*l ∧ 500*h ≤ b.high 0 ∧
    b.low 1 ≤ 500*p ∧ 500*q ≤ b.high 1 ∧
    b.low 2 = 0 ∧ 500000 ≤ b.high 2 ∧
    b.low 3 = 0 ∧ 500000 ≤ b.high 3 ∧
    b.low 4 = 0 ∧ edgeCap h ≤ 8*b.high 4 ∧
    b.low 5 = 0 ∧ (500-l)^2 ≤ 6*b.high 5 ∧
    b.low 6 = 0 ∧ 6498*edgeCap h ≤ 6498*(8*b.high 6+4*l^2)+302000000 ∧
    b.low 7 = 0 ∧ 100000 ≤ b.high 7 ∧
    b.low 8 = 0 ∧ 100000 ≤ b.high 8 ∧
    b.low 9 = 0 ∧ 190000 ≤ b.high 9)

variable {z : State} {l h p q : ℕ} {b : Cell}

theorem Ranges.edgeBound (hz : z.Ranges) (hs : z.InSlice l h) :
    4000000*z.e ≤ (edgeCap h:ℝ) := by
  have ha : 1000*z.d ≤ 500+(h:ℝ) := by unfold d; linarith only [hs.2]
  have hd : 0 ≤ 1000*z.d := by unfold d; linarith only [hz.s0]
  unfold edgeCap
  push_cast
  refine le_min (by linarith only [hz.e1]) (le_min ?_ ?_)
  · have he := pow_le_pow_left₀ hd ha 2
    linarith only [he,hz.e2]
  · have hc := hz.e3
    unfold cap at hc
    linarith only [ha,hc]

theorem Ranges.hBound (hz : z.Ranges) (hs : z.InSlice l h) :
    3000000*z.H ≤ (((500-l)^2:ℕ):ℝ) := by
  have hl : l ≤ 500 := by
    have he : (l:ℝ) ≤ 500 := by linarith only [hs.1,hz.s1]
    exact_mod_cast he
  rw [Nat.cast_pow,Nat.cast_sub hl,Nat.cast_ofNat]
  have ha : 1000*z.c ≤ 500-(l:ℝ) := by unfold c; linarith only [hs.1]
  have hd : 0 ≤ 1000*z.c := by unfold c; linarith only [hz.s1]
  linarith only [pow_le_pow_left₀ hd ha 2,hz.h1]

theorem Ranges.xBound (hz : z.Ranges) (hs : z.InSlice l h) :
    6498*(4000000*z.xi+4*(l:ℝ)^2)+302000000 ≤ 6498*(edgeCap h:ℝ) := by
  have hs' := pow_le_pow_left₀ (Nat.cast_nonneg l) hs.1 2
  have he := hz.x1
  unfold E d c target at he
  linarith only [he,hz.h0,hs',hz.edgeBound hs]

theorem within {y : ℝ} {a k : ℕ} (hl : a = 0) (h : 0 ≤ y)
    (hu : 1000000*y ≤ 2*k) : 2*(a:ℝ) ≤ 1000000*y ∧ 1000000*y ≤ 2*k := by
  subst a
  exact ⟨by push_cast; linarith,hu⟩

theorem withinThousand {y : ℝ} {a k l h : ℕ} (hl : a ≤ 500*l) (hu : 500*h ≤ k)
    (hy : (l:ℝ) ≤ 1000*y ∧ 1000*y ≤ h) :
    2*(a:ℝ) ≤ 1000000*y ∧ 1000000*y ≤ 2*k := by
  have hl' : (a:ℝ) ≤ 500*l := by exact_mod_cast hl
  have hu' : 500*(h:ℝ) ≤ k := by exact_mod_cast hu
  constructor <;> linarith only [hl',hu',hy.1,hy.2]

set_option maxHeartbeats 800000 in
theorem Ranges.holds (hz : z.Ranges) (hs : z.InSlice l h) (hp : z.InZone p q)
    (hf : fits b l h p q = true) : b.Holds z.vec := by
  unfold fits at hf
  rw [decide_eq_true_eq] at hf
  obtain ⟨s0,s1,p0,p1,f0,f1,t0,t1,e0,e1,h0,h1,x0,x1,r0,r1,m0,m1,j0,j1⟩ := hf
  intro i hi
  interval_cases i <;> simp only [vec]
  · exact withinThousand s0 s1 hs
  · exact withinThousand p0 p1 hp
  · refine within f0 hz.f0 ?_
    have : (500000:ℝ) ≤ b.high 2 := by exact_mod_cast f1
    linarith only [this,hz.f1]
  · refine within t0 hz.t0 ?_
    have : (500000:ℝ) ≤ b.high 3 := by exact_mod_cast t1
    linarith only [this,hz.t1]
  · refine within e0 hz.e0 ?_
    have : (edgeCap h:ℝ) ≤ 8*b.high 4 := by exact_mod_cast e1
    linarith only [this,hz.edgeBound hs]
  · refine within h0 hz.h0 ?_
    have : (((500-l)^2:ℕ):ℝ) ≤ 6*b.high 5 := by exact_mod_cast h1
    linarith only [this,hz.hBound hs]
  · refine within x0 hz.x0 ?_
    have : 6498*(edgeCap h:ℝ) ≤ 6498*(8*b.high 6+4*(l:ℝ)^2)+302000000 := by
      exact_mod_cast x1
    linarith only [this,hz.xBound hs]
  · refine within r0 hz.r0 ?_
    have : (100000:ℝ) ≤ b.high 7 := by exact_mod_cast r1
    linarith only [this,hz.r1]
  · refine within m0 hz.m0 ?_
    have : (100000:ℝ) ≤ b.high 8 := by exact_mod_cast m1
    linarith only [this,hz.m1]
  · refine within j0 hz.j0 ?_
    have : (190000:ℝ) ≤ b.high 9 := by exact_mod_cast j1
    linarith only [this,hz.j1]

theorem Ranges.refute {m : ℕ} (hz : z.Ranges) (hs : z.InSlice l h)
    (hp : z.InZone p q) (hm : z.Meets m) (hf : Refuted m b)
    (hfit : fits b l h p q = true) (hw : m < 2^80) : False :=
  hm.exclude hw hf (hz.holds hs hp hfit)

end State
end


end BDH
