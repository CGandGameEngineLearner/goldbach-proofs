import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part026
import Mathlib.Data.Nat.Choose.Sum

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- Adapted from BPSW.JointItem in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointItem

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointGrowth BPSW.CutoffMenu

set_option maxHeartbeats 850000 in
def cutoff := 2000*o.C*o.c
set_option maxHeartbeats 850000 in
def fee (M : ℕ) := 10000000*o.c*M
set_option maxHeartbeats 850000 in
def base (M : ℕ) := 10000*d*(o.C+1)+100*fee o M+1
set_option maxHeartbeats 850000 in
def threshold (M : ℕ) := 5+2000*o.c*(1+2*base o M+o.C)+
    1000*o.c*(3*base o M+o.C+fee o M+4)

set_option maxHeartbeats 850000 in
structure Entry (o : Base s d r) (m i e : ℕ) : Prop where
  hp : i < Pbit o m
  large : (i+1)*k o m ≤ rho o m
  lower : 2^(4*o.B+2*o.C+i+7) ≤ bits s m+1
  he : e ≤ W s m
  hb : e^(4*4410000) ≤ W s m
  hA : 60*e ≤ W s m

set_option maxHeartbeats 850000 in
theorem entries {J : ℕ} (u : Menu J) :
    ∀ᶠ m : ℕ in atTop, ∀ i, Entry o m (u.n i) (u.E i) := by
  rw [Filter.eventually_all]
  intro i
  filter_upwards [eventually_ge_atTop (u.n i+1),lower o (u.n i+1),
    eventually_ge_atTop (2^(4*o.B+2*o.C+u.n i+7)),
    eventually_ge_atTop (u.E i^(4*4410000)),eventually_ge_atTop (60*u.E i)]
    with m hm h1 h2 h3 h4
  obtain ⟨hl,hh,hw,_⟩ := JointGrowth.floor o (show 0 < m by omega)
  have he : step s m ≤ Pbit o m :=
    Nat.le_mul_of_pos_left _ (by have := o.hP; omega)
  exact ⟨by omega,h1,by omega,by omega,h3.trans hw,h4.trans hw⟩

set_option maxHeartbeats 850000 in
theorem rate {M i : ℕ} (_hm : 0 < m) (hi : threshold o M ≤ i)
    (hv : 2*v o m+2 ≤ k o m) :
    5 ≤ i ∧ 2*(o.C*k o m) ≤ cutoff o*order o m ∧
    2*v o m+2*(base o M*k o m)+o.C*k o m+2 ≤ i*order o m/2 ∧
    3*(base o M*k o m)+o.C*k o m+fee o M*k o m+4*k o m ≤ i*order o m := by
  have he : k o m = 1000*o.c*order o m := by
    unfold order
    linarith only [(exacts o m).2.1]
  unfold threshold at hi
  refine ⟨by omega,?_,?_,?_⟩
  · unfold cutoff
    rw [he]; exact le_of_eq (by ring)
  · rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have ht : 2000*o.c*(1+2*base o M+o.C) ≤ i := by omega
    have hu := Nat.mul_le_mul_right (order o m) ht
    have hh := congrArg (fun q => (1+2*base o M+o.C)*q) he
    linarith only [hv,hu,hh]
  · have ht : 1000*o.c*(3*base o M+o.C+fee o M+4) ≤ i := by omega
    have hu := Nat.mul_le_mul_right (order o m) ht
    have hh := congrArg (fun q => (3*base o M+o.C+fee o M+4)*q) he
    linarith only [hu,hh]

end BPSW.JointItem
end

/- Adapted from BPSW.JointPaid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.JointPaid

set_option maxHeartbeats 650000 in
private theorem count_le {s d r m F R M b l q : ℕ} (hm : 0 < m)
    (o : JointBase.Base s d r) {x : NumberOuter.Numbers s d r m}
    (hshape : NumberScalars.Shape F R M b l q x) :
    CutoffPaid.count x ≤ (1+4*2^s+48*s+width d)*W s m^8 := by
  have hw := (initial o.toParameters hm).1
  have hw₈ : 0 < W s m^8 := pow_pos (by omega) _
  rw [CutoffPaid.count, hshape.J, hshape.D]
  change T s m + 4*(2^s + 12*s*T s m) + width d ≤ _
  rw [(powers s m).2.2]
  calc
    _ = (1+48*s)*W s m^8+(4*2^s+width d) := by ring
    _ ≤ (1+48*s)*W s m^8+(4*2^s+width d)*W s m^8 :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hw₈) _
    _ = _ := by ring

set_option maxHeartbeats 650000 in
theorem eventual {s d r : ℕ} (o : JointBase.Base s d r) (R : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {M : ℕ} (x : NumberOuter.Numbers s d r m),
      NumberScalars.Shape (JointGrid.F o) R M (JointGrid.freq o m) (JointGrid.k o m/50)
        (2^JointGrid.Pbit o m) x → 4*(6+(bits s m+1)*CutoffPaid.count x) ≤ JointGrid.v o m := by
  let c := 1+4*2^s+48*s+width d
  filter_upwards [eventually_ge_atTop (4*(6+c)), eventually_ge_atTop 1] with m hc hm
  have hW := (JointGrowth.floor o hm).2.2.1
  let n := bits s m+1
  let w := W s m
  have hw : 0 < w := hm.trans hW
  have hlarge : 4*(6+c) ≤ w := hc.trans hW
  have h3 : 6 ≤ 6*(n*w^8) := Nat.le_mul_of_pos_right _
    (Nat.mul_pos (Nat.succ_pos _) (pow_pos hw _))
  have hr := (JointGrid.positive o).1
  intro M x hshape
  have hcount : CutoffPaid.count x ≤ c*w^8 := count_le hm o hshape
  change 4*(6+n*CutoffPaid.count x) ≤ _
  calc
    _ ≤ 4*(6+n*(c*w^8)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcount) _)
    _ ≤ 4*(6*(n*w^8)+n*(c*w^8)) := Nat.mul_le_mul_left _ (Nat.add_le_add h3 le_rfl)
    _ = n*((4*(6+c))*w^8) := by ring
    _ ≤ n*(w*w^8) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlarge)
    _ = n*w^9 := by rw [← pow_succ' w 8]
    _ ≤ n*w^100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw (by decide))
    _ ≤ _ := by
      change n*w^100 ≤ JointGrid.mulR o*n*w^100
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left n hr)

end BPSW.JointPaid
end

/- Adapted from BPSW.JointAmp in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.JointAmp

set_option maxHeartbeats 650000 in
theorem place {s d r : ℕ} (o : JointBase.Base s d r) (m : ℕ) :
    5000*step s m ≤ bits s m/(2*d) ∧ Z s d m = 2^(2*(bits s m/(2*d))) := by
  have hd : 0 < d := by have := o.big; omega
  have hr : 5000 ≤ r+10 := by have := o.large; have := o.hP; omega
  have hs : 5000*(2*d) ≤ 8*s := by
    calc
      _ = (2*d)*5000 := mul_comm _ _
      _ ≤ (2*d)*(r+10) := Nat.mul_le_mul_left _ hr
      _ ≤ s := o.margin
      _ ≤ _ := by omega
  have hexact := (lengths o.toParameters m).2.1
  refine ⟨?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*d), (powers s m).1]
    calc
      _ = (5000*(2*d))*step s m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  · have hdiv : bits s m/d = 2*(bits s m/(2*d)) := by
      apply Nat.div_eq_of_eq_mul_left hd
      calc
        _ = (bits s m/(2*d))*(2*d) := hexact.symm
        _ = _ := by ring
    rw [Z, hdiv]

set_option maxHeartbeats 650000 in
theorem eventual {s d r : ℕ} (o : JointBase.Base s d r) (R : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {M : ℕ} (x : NumberOuter.Numbers s d r m),
      NumberScalars.Shape (JointGrid.F o) R M (JointGrid.freq o m) (JointGrid.k o m/50)
        (2^JointGrid.Pbit o m) x →
        (x.a*(2*x.G+1) ≤ (W s m : ℝ)^804 ∧
          x.a*(2*x.G+1)/(Z s d m : ℝ) ≤ 1/(2 : ℝ)^(bits s m/(2*d))) := by
  have hr : 1000 ≤ r := by have := o.large; have := o.hP; omega
  have hD : 0 < width d := by unfold width; omega
  have hF := (JointGrid.positive o).2.1
  filter_upwards [NumberSample.growth o.toParameters hF R, eventually_ge_atTop 1] with m hg hm
  obtain ⟨hlo, hhi, hD', hpay, _⟩ := hg
  obtain ⟨hw, hbit, _, _⟩ := initial o.toParameters hm
  have hw₂ : 2 ≤ W s m := by omega
  have hw₂' : (2 : ℝ) ≤ W s m := by exact_mod_cast hw₂
  have hw₀ : (0 : ℝ) ≤ W s m := Nat.cast_nonneg _
  have hau := (NumberSample.compares hw₂ hD hr hlo hhi hD').2.1
  intro M x hshape
  have ha : x.a ≤ (W s m : ℝ)^802 := by
    rw [hshape.a]
    exact_mod_cast hau
  have hpay' : 10*x.G*(2*(bits s m : ℝ))^4 ≤ W s m := by
    rw [hshape.G]
    exact hpay
  have hbit' : (1 : ℝ) ≤ bits s m := by exact_mod_cast (show 1 ≤ bits s m by omega)
  have hlo' : 1 ≤ (2*(bits s m : ℝ))^4 := one_le_pow₀ (by linarith)
  have hG : 10*x.G ≤ W s m := by
    have hh := mul_le_mul_of_nonneg_left hlo'
      (show 0 ≤ (10 : ℝ)*x.G from mul_nonneg (by norm_num) x.hG.le)
    linarith only [hh, hpay']
  have hG' : 2*x.G+1 ≤ (W s m : ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_right hw₂' hw₀
    rw [← pow_two] at hh
    linarith only [hh, hG, hw₂', x.hG.le]
  have hAmp : x.a*(2*x.G+1) ≤ (W s m : ℝ)^804 := by
    calc
      _ ≤ (W s m : ℝ)^802*(W s m : ℝ)^2 :=
        mul_le_mul ha hG' (by linarith only [x.hG.le]) (by positivity)
      _ = _ := by rw [← pow_add]
  obtain ⟨hp, hZ⟩ := place o m
  let e := bits s m/(2*d)
  have hsmall : (W s m : ℝ)^804 ≤ (2 : ℝ)^e := by
    rw [W, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    calc
      _ ≤ step s m*5000 := Nat.mul_le_mul_left _ (by decide)
      _ = 5000*step s m := mul_comm _ _
      _ ≤ _ := hp
  have hZ' : (Z s d m : ℝ) = ((2 : ℝ)^e)^2 := by
    rw [hZ, Nat.cast_pow, Nat.cast_ofNat, show 2*(bits s m/(2*d)) = e*2 by dsimp [e]; ring,
      pow_mul]
  refine ⟨hAmp, ?_⟩
  change x.a*(2*x.G+1)/(Z s d m : ℝ) ≤ 1/(2 : ℝ)^e
  rw [hZ']
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (2 : ℝ)^e*(2 : ℝ)^e := mul_le_mul_of_nonneg_right (hAmp.trans hsmall) (by positivity)
    _ = _ := by ring

end BPSW.JointAmp
end

/- Adapted from BPSW.NumberUnits in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveBridge BPSW.PrimeStage

namespace BPSW.NumberUnits

variable {X T Z A B H W v j d K l c u n r : ℕ}

set_option maxHeartbeats 850000 in
theorem ceiling (x : Scalars X T Z A B H W) (hx : X ≤ 2^n) :
    CleanNeeds.ceiling x ≤ 2^(6+n*CutoffPaid.count x) := by
  rw [pow_add,pow_mul]
  exact (Nat.mul_le_mul_right _ (by decide : 40 ≤ 64)).trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hx _))

set_option maxHeartbeats 850000 in
theorem space (hd : d^4 ≤ cut v) (hv : v^30 ≤ 2^v) :
    units d (2^l) (2^c) K v ≤ 2^(2*v+2*l+c*K) := by
  have hd' : d^2 ≤ 2^v := by
    rcases Nat.eq_zero_or_pos d with he | he
    · simp [he]
    exact (Nat.pow_le_pow_right he (by decide : 2 ≤ 4)).trans hd
  refine (Nat.mul_le_mul (Nat.mul_le_mul hd' (le_refl (index (2^l) (2^c) K))) hv).trans ?_
  rw [index,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by linarith)

set_option maxHeartbeats 850000 in
theorem bounds (x : Scalars X T Z A B H W) (hx : X ≤ 2^n) (hn : n ≤ v^8)
    (ht : 4*(6+n*CutoffPaid.count x) ≤ v) (hv : v^30 ≤ 2^v)
    (hk : x.K ≤ v^9) (hz : v^30 ≤ Z) (hj : n*x.K ≤ bits v*j)
    (hr : 0 < r) (hb : v^8 = 64*4410000*r)
    (hs : 2*v+2*l+c*x.K+2 ≤ u) (hu : u+2*v^7+1 ≤ 3*r) :
    CleanNeeds.Bounds x v j (2^(64*r)) (2^l) (2^(v^8-u)+2^(v^8-u)) (2^c) := by
  have hd : (CleanNeeds.ceiling x)^4 ≤ cut v := by
    refine (Nat.pow_le_pow_left (ceiling x hx) 4).trans ?_
    rw [← pow_mul,cut,mul_comm _ 4]
    exact Nat.pow_le_pow_right (by decide) ht
  have he := space (l := l) (c := c) (K := x.K) hd hv
  refine ⟨one_lt_pow₀ (by decide) (by positivity),?_,hd,hx.trans
    (Nat.pow_le_pow_right (by decide) hn),hk,hz,?_,by positivity,by positivity,?_,?_⟩
  · rw [← pow_mul,radix]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine (Nat.pow_le_pow_left hx _).trans ?_
    rw [hi,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hj
  · refine (Nat.mul_le_mul_left _ he).trans ?_
    rw [← two_mul,← mul_assoc,show (2:ℕ)*2 = 2^2 by decide,← pow_add,← pow_add,lo]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine (Nat.mul_le_mul_left _ he).trans ?_
    rw [show (8:ℕ) = 2^3 by decide,hi,lo,← pow_add,← pow_add,← pow_add,bits]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end BPSW.NumberUnits
end

/- Adapted from BPSW.JointData in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointData

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointTail BPSW.JointItem

set_option maxHeartbeats 850000 in
structure Ready (o : Base s d r) (R M : ℕ) (x : Numbers s d r m) : Prop where
  smalls : Basic o m
  more : Further o m
  shape : Shape (F o) R M (freq o m) (k o m/50) (2^Pbit o m) x
  paid : 4*(6+(bits s m+1)*CutoffPaid.count x) ≤ v o m
  amp : x.a*(2*x.G+1) ≤ (W s m:ℝ)^804
  eta : x.a*(2*x.G+1)/(Z s d m:ℝ) ≤ 1/(2:ℝ)^(bits s m/(2*d))

set_option maxHeartbeats 850000 in
theorem eventual (R M : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ x : Numbers s d r m,
    Shape (F o) R M (freq o m) (k o m/50) (2^Pbit o m) x → Ready o R M x := by
  filter_upwards [basic o,further o,JointPaid.eventual o R,JointAmp.eventual o R]
    with m hb hf hp ha
  intro x hx
  exact ⟨hb,hf,hx,hp x hx,(ha x hx).1,(ha x hx).2⟩

variable {R M : ℕ} {x : Numbers s d r m}
variable (u : Ready o R M x)
include u

set_option maxHeartbeats 850000 in
theorem bounds :
    X s m+1 ≤ 2^(bits s m+1) ∧ W s m^1000 ≤ 2^Pbit o m ∧
    (2^Pbit o m)^7000 ≤ W s m^r ∧
    (W s m)^1600 ≤ Z s d m ∧ bits s m + 1 ≤ k o m := by
  have he := (JointHeight.bounds o u.smalls.hm).2.2.2.2.2
  have hw : W s m ≤ k o m := (Nat.le_self_pow (by decide : 800 ≠ 0) _).trans u.smalls.hk
  refine ⟨?_,?_,?_,?_,u.smalls.hn.trans hw⟩
  · rw [X,pow_succ]
    have := Nat.one_le_pow (bits s m) 2 (by decide); omega
  · rw [W,← pow_mul,Pbit]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [Nat.mul_le_mul_right (step s m) o.hP])
  · rw [W,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [he])
  · rw [W,← pow_mul,(JointAmp.place o m).2]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [(JointAmp.place o m).1, Nat.zero_le (step s m)])

set_option maxHeartbeats 850000 in
theorem ceiling : CleanNeeds.ceiling x ≤ 2^v o m := by
  refine (NumberUnits.ceiling x (bounds o u).1).trans ?_
  exact Nat.pow_le_pow_right (by decide) (by have := u.paid; omega)

end BPSW.JointData
end

/- Adapted from BPSW.NumberPlan in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveDyadic BPSW.CleanScale BPSW.PrimeStage

namespace BPSW.NumberPlan

variable {X T Z U P H W v z j k n : ℕ}

set_option maxHeartbeats 850000 in
theorem scale {c t J : ℝ} (ht : 0 ≤ t) (hc : c ≤ 3*t) (hj : 1 ≤ J) :
    t*(c*(1/J^128)) ≤ (3*t/J^64)^2 := by
  have hp : 0 < J := by linarith
  rw [div_pow,← pow_mul,show 64*2 = (128:ℕ) by decide,← mul_div_assoc,
      mul_one,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hc ht,sq_nonneg t]

set_option maxHeartbeats 850000 in
theorem power {J t y : ℝ} (ht : 0 ≤ t) (hj : 1 ≤ J) (hy : y ≤ J^384) :
    y*(t/J^512) ≤ t*(1/J^128) := by
  have hp : 0 < J := by linarith
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ J^384*t*J^128 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hy ht) (by positivity)
    _ = _ := by rw [mul_comm _ t,mul_assoc,← pow_add]

set_option maxHeartbeats 850000 in
noncomputable def make (d : Scalars X T Z U P H W)
    (v z j i L H' k t Q N B : ℕ) (p : ℝ)
    (hj : 1 ≤ j) (ht : 0 < t) (hcap : cap d ≤ 3*d.t)
    (hn : X^d.K ≤ 2^N) (hh : t^d.K*X^(k-1) ≤ H')
    (hx : X ≤ z) (hr : (hi v)^2 ≤ z^B) : Plan d v z where
  m := i
  j := j
  L := L
  H := H'
  k := k
  t := t
  e := 3*(d.t:ℝ)/(j:ℝ)^64
  quota := Q
  N := N
  width := B
  lists := Q
  loss := Q
  p := p
  ζ := 1/(j:ℝ)^128
  ε := (d.t:ℝ)/(j:ℝ)^512
  hz := by positivity
  hN := hn
  quota_le := le_rfl
  hs := div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast hj))
  he := by positivity
  scaleF := scale (by positivity) hcap (by exact_mod_cast hj)
  hδ := by
    simpa only [one_mul] using power (t := (d.t:ℝ)) (J := j) (y := 1) (by positivity)
      (by exact_mod_cast hj) (one_le_pow₀ (by exact_mod_cast hj))
  power := NumberPlan.power (by positivity) (by exact_mod_cast hj)
    (pow_le_pow_right₀ (by exact_mod_cast hj) (by decide : 2 ≤ 384))
  ht := ht
  hH := hh
  hx := hx
  rough := hr

end BPSW.NumberPlan
end

/- Adapted from BPSW.NumberAt in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveDyadic BPSW.CleanScale BPSW.PrimeStage

namespace BPSW.NumberAt

variable {d X Y A E k j t u n : ℕ}

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem sieve {c : ℝ} (hd : 0 < d) (hx : 0 < X) (hy : 0 < Y) (ha : 0 < A)
    (he : 0 < E) (ht : 0 < t) (hu : 0 < u) (hj : 0 < j) (hc : c ≤ 3*t)
    (hh : 2*A*u ≤ t) (hf : 192*A*(u*E^k)^2 ≤ t)
    (hn : 2*(d*(X*Y)) ≤ 2^n) (hl : 4*(A+1)*n*j^512 < u) :
    HitSieve.Bounds d X Y k E A c ((u:ℝ)/t) ((t:ℝ)/(j:ℝ)^512) := by
  have hp : u ≤ t := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*A)).trans hh
  have hm : Real.log (2*(↑(d*(X*Y):ℕ):ℝ)) ≤ n := by
    have hh' : (2:ℝ)*(↑(d*(X*Y):ℕ):ℝ) ≤ 2^n := by exact_mod_cast hn
    have h := Real.log_le_log (by positivity) hh'
    rw [Real.log_pow] at h
    linarith only [h,mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.2
      (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hp),
    ha,he,by positivity,?_,?_,?_⟩
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (show A*u*2 ≤ t by linarith)
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 64*(A:ℝ))) (sq_nonneg _)).trans ?_
    have hf' : 192*(A:ℝ)*(u*(E:ℝ)^k)^2 ≤ (t:ℝ) := by exact_mod_cast hf
    field_simp
    linarith only [hf']
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (by positivity)) ?_
    have hl' : 4*((A:ℝ)+1)*n*(j:ℝ)^512 < u := by exact_mod_cast hl
    field_simp
    linarith only [hl']

open BPSW.NumberPlan BPSW.CutoffMenu

set_option maxHeartbeats 850000 in
theorem at_index {T Z U P H W v z I V : ℕ} (x : Scalars X T Z U P H W)
    (a : Plan x v z) (s : Menu I) (i : Fin I)
    (hj : 0 < j) (hu : 0 < u) (hv : 0 < V) (hc : cap x ≤ 3*x.t)
    (hm : a.m ≤ 2^(s.n i)) (hp : a.p = (u:ℝ)/x.t)
    (hζ : a.ζ = 1/(j:ℝ)^128) (hε : a.ε = (x.t:ℝ)/(j:ℝ)^512)
    (hsc : (a.N*s.E i)^2 ≤ j^384)
    (hh : 2*exponent s V i*u ≤ x.t)
    (hf : 192*exponent s V i*(u*s.E i^a.width)^2 ≤ x.t)
    (hn : 2*(CleanNeeds.ceiling x*(X^x.K*(hi v)^2)) ≤ 2^n)
    (hl : 4*(exponent s V i+1)*n*j^512 < u) : At a s V i := by
  have he : 0 < s.E i := Nat.pos_of_dvd_of_pos (s.dvd i) (by have := s.hl; omega)
  have hx : 0 < X := x.hH.trans_le x.hX
  have hy := CleanScale.positive v
  refine ⟨hm,?_,?_⟩
  · rw [hε,hζ,← mul_assoc,← mul_pow]
    exact power (by positivity) (by exact_mod_cast hj) (by exact_mod_cast hsc)
  rw [hp,hε]
  exact sieve (by unfold CleanNeeds.ceiling; positivity) (by positivity) (by positivity)
    (by unfold exponent; positivity) he x.ht hu hj hc hh hf hn hl

end BPSW.NumberAt
end

/- Adapted from BPSW.NumberIndex in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveDyadic BPSW.CleanScale BPSW.PrimeStage BPSW.CutoffMenu

namespace BPSW.NumberIndex

variable {A E B n N j t : ℕ}

set_option maxHeartbeats 850000 in
theorem limits (hj : 192 ≤ j) (ha : A ≤ j) (he : E ≤ j) (hb : E^B ≤ j)
    (hn : n ≤ j) (hN : N ≤ j) (ht : j^7000 ≤ t) :
    (N*E)^2 ≤ j^384 ∧ 2*A*j^3072 ≤ t ∧
    192*A*(j^3072*E^B)^2 ≤ t ∧ 4*(A+1)*n*j^512 < j^3072 := by
  have hp : 1 < j := by omega
  have h0 : 0 < j := by omega
  have hw : 4*(A+1) ≤ j^3 := by
    have hu : A+1 ≤ j^2 := by nlinarith
    rw [pow_succ' j 2]
    exact Nat.mul_le_mul (by omega) hu
  refine ⟨?_,?_,?_,?_⟩
  · refine (Nat.pow_le_pow_left (Nat.mul_le_mul hN he) 2).trans ?_
    rw [← sq,← pow_mul]
    exact Nat.pow_le_pow_right h0 (by decide)
  · refine le_trans ?_ ht
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 2 ≤ j by omega) ha)).trans ?_
    rw [← sq,← pow_add]
    exact Nat.pow_le_pow_right h0 (by decide)
  · refine le_trans ?_ ht
    refine (Nat.mul_le_mul (Nat.mul_le_mul hj ha)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb) 2)).trans ?_
    rw [← sq,← pow_succ,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right h0 (by decide)
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul hw hn)) ?_
  rw [← pow_succ,← pow_add]
  exact Nat.pow_lt_pow_right hp (by decide)

set_option maxHeartbeats 850000 in
theorem check {X T Z U P H W v z I V : ℕ} (x : Scalars X T Z U P H W)
    (a : Plan x v z) (s : Menu I) (i : Fin I)
    (hj : 192 ≤ j) (hv : 0 < V) (hc : cap x ≤ 3*x.t)
    (hm : a.m ≤ 2^(s.n i)) (hp : a.p = (↑(j^3072:ℕ):ℝ)/x.t)
    (hζ : a.ζ = 1/(j:ℝ)^128) (hε : a.ε = (x.t:ℝ)/(j:ℝ)^512)
    (hd : CleanNeeds.ceiling x ≤ 2^v)
    (ha : exponent s V i ≤ j) (he : s.E i ≤ j) (hb : s.E i^a.width ≤ j)
    (hn : 1+v+a.N+2*bits v ≤ j) (ht : j^7000 ≤ x.t) : At a s V i := by
  obtain ⟨h1,h2,h3,h4⟩ := limits hj ha he hb hn (by omega : a.N ≤ j) ht
  refine NumberAt.at_index x a s i (by omega : 0 < j) (by positivity) hv hc hm
    hp hζ hε h1 h2 h3 ?_ h4
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hd (Nat.mul_le_mul_right _ a.hN))).trans ?_
  rw [hi,← pow_mul,← pow_add,← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

end BPSW.NumberIndex
end

/- Adapted from BPSW.JointPlan in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointPlan

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointData BPSW.JointTail BPSW.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

open BPSW.CutoffMenu

set_option maxHeartbeats 850000 in
theorem cap : CleanScale.cap x ≤ 3*x.t := by
  have he : x.target = (x.t:ℝ) := by rw [u.shape.target,u.shape.t]
  rw [CleanScale.cap,he]
  linarith only [Nat.cast_nonneg (α := ℝ) x.t]

set_option maxHeartbeats 850000 in
theorem height :
    (2^Ubit o m)^x.K * (X s m+1)^(slope o m-1) ≤ 2^(Hbit o m*k o m) ∧
    X s m+1 ≤ 2^(64*rho o m) ∧
    SieveDyadic.hi (v o m)^2 ≤ (2^(64*rho o m))^(4*4410000) := by
  have hx := (JointData.bounds o u).1
  have hn := (JointData.bounds o u).2.2.2.2
  have hr : k o m ≤ rho o m :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2*(o.C+1) by positivity)).trans u.more.hρ
  have hv := u.smalls.hv
  have he := (exacts o m).1
  refine ⟨?_,hx.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  · refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)).trans ?_
    rw [← pow_mul,← pow_mul,← pow_add,u.shape.K,← o.order_eq]
    exact Nat.pow_le_pow_right (by decide) (JointHeight.plan o u.smalls.hm)
  rw [SieveDyadic.hi,← pow_mul,← pow_mul,SieveDyadic.bits]
  have hw : 2*v o m^7 ≤ v o m^8 := by
    rw [pow_succ' _ 7]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 850000 in
noncomputable def make (i : ℕ) : CleanScale.Plan x (v o m) (2^(64*rho o m)) :=
  NumberPlan.make x (v o m) (2^(64*rho o m)) (2^Pbit o m) (2^i)
    (2^(base o M*k o m)) (2^(Hbit o m*k o m)) (slope o m) (2^Ubit o m)
    (2^(v o m^8-i*order o m)) ((bits s m+1)*x.K) (4*4410000)
    ((↑((2^Pbit o m)^3072:ℕ):ℝ)/x.t)
    (Nat.one_le_pow _ _ (by decide)) (by positivity) (cap o u)
    (by rw [pow_mul]; exact Nat.pow_le_pow_left (JointData.bounds o u).1 _)
    (height o u).1 (height o u).2.1 (height o u).2.2

set_option maxHeartbeats 850000 in
theorem atIndex {J : ℕ} (s' : Menu J) (i : Fin J) (h : Entry o m (s'.n i) (s'.E i)) :
    CleanScale.At (make o u (s'.n i)) s' (W s m) i := by
  have hw := u.smalls.hw
  have hw' : 0 < W s m := by omega
  have he := (JointData.bounds o u).2.1
  have ht := (JointData.bounds o u).2.2.1
  have h2 : W s m^2 ≤ 2^Pbit o m :=
    (Nat.pow_le_pow_right hw' (by decide : 2 ≤ 1000)).trans he
  have h1 := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h2
  have hx : 192 ≤ 2^Pbit o m := by
    refine le_trans (show 192 ≤ 10^3 by decide) ?_
    exact ((Nat.pow_le_pow_left hw _).trans (Nat.pow_le_pow_right hw'
      (by decide : 3 ≤ 1000))).trans he
  refine NumberIndex.check x (make o u (s'.n i)) s' i hx hw' (cap o u) le_rfl rfl rfl rfl
    (JointData.ceiling o u) ?_ (h.he.trans h1) ?_ ?_ ?_
  · rw [CleanScale.exponent]
    exact (Nat.mul_le_mul_right _ h.hA).trans (by rw [← sq]; exact h2)
  · rw [show (make o u (s'.n i)).width = 4*4410000 by rfl]
    exact h.hb.trans h1
  · change 1+v o m+(bits s m+1)*x.K+2*SieveDyadic.bits (v o m) ≤ _
    have hl : x.K = o.C*k o m := by rw [u.shape.K,o.order_eq]; rfl
    rw [hl,mul_comm (bits s m+1), (JointGrid.lengths o m).2.2]
    exact u.smalls.idx.trans he
  · rw [u.shape.t]; exact ht

end BPSW.JointPlan
end

/- Adapted from BPSW.NumberWindow in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveDyadic

namespace BPSW.NumberWindow

variable {X w r p u y n : ℕ}

set_option maxHeartbeats 850000 in
theorem range (hp : (2:ℕ)^(1000*p) ≤ X) (hr : 300 ≤ r) (hu : 0 < X)
    (hx : X^100 ≤ 2^r) :
    1000*Real.log (↑(2^p:ℕ):ℝ) ≤ Real.log X ∧
    100*Real.log 2 ≤ Real.log (↑(2^r:ℕ):ℝ)/3 ∧
    100*Real.log X ≤ Real.log (↑(2^r:ℕ):ℝ) := by
  have hb := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := Real.log_le_log (by positivity : (0:ℝ) < 2^(1000*p))
    (by exact_mod_cast hp : (2:ℝ)^(1000*p) ≤ X)
  have ht := Real.log_le_log (by positivity : (0:ℝ) < (X:ℝ)^100)
    (by exact_mod_cast hx : (X:ℝ)^100 ≤ (2:ℝ)^r)
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at he
  rw [Real.log_pow,Nat.cast_ofNat] at ht
  push_cast
  rw [Real.log_pow,Real.log_pow]
  rw [Real.log_pow] at ht
  refine ⟨by linarith only [he],?_,ht⟩
  linarith only [mul_le_mul_of_nonneg_right
    (by exact_mod_cast hr : (300:ℝ) ≤ r) hb.le]

set_option maxHeartbeats 850000 in
theorem cover (hx : 2 ≤ X) (hw : (3*(w+r)+1)^200 ≤ X) :
    23*Real.log ((2:ℝ)^w*(↑(2^r:ℕ):ℝ))/(10*Real.log X)+1 ≤ (X:ℝ)^(1/200:ℝ) := by
  have hh : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hl := Real.log_pos (by linarith : (1:ℝ) < X)
  have he := Real.log_le_log (by norm_num) hh
  have ht := Real.pow_rpow_inv_natCast (x := 3*(↑(w+r:ℕ):ℝ)+1) (n := 200)
    (by positivity) (by decide)
  norm_num only [Nat.cast_ofNat,← one_div] at ht
  apply le_trans _ (Real.rpow_le_rpow (by positivity : 0 ≤ (3*(↑(w+r:ℕ):ℝ)+1)^200)
    (by exact_mod_cast hw : (3*(↑(w+r:ℕ):ℝ)+1)^200 ≤ (X:ℝ)) (by norm_num))
  rw [ht,Nat.cast_pow,Nat.cast_ofNat,← pow_add,Real.log_pow,add_le_add_iff_right,
    div_le_iff₀ (by positivity)]
  have hh' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (w+r))
  linarith only [hh',mul_nonneg (Nat.cast_nonneg (α := ℝ) (w+r)) hl.le]

set_option maxHeartbeats 850000 in
theorem big (hw : 4*y ≤ w+r) :
    (↑(2^y:ℕ):ℝ)^4 ≤ 2^w * (↑(2^r:ℕ):ℝ) := by
  push_cast
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end BPSW.NumberWindow
end

/- Adapted from BPSW.LinePrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimeStage BPSW.CleanBand

namespace BPSW.LinePrice

variable {d D k K c s m R r n a p v f g τ h : ℕ}

set_option maxHeartbeats 850000 in
theorem algebra (_hd : 1 ≤ d) (hD : 1 ≤ D) (hs : 1 ≤ s) (hR : 1 ≤ R)
    (hc : 100000000*d*D ≤ c) (hk : k = c*(s+1)) (hτ : 10000000*τ ≤ s+1)
    (hr : r = R*k) (hp : p = 10000*c*R)
    (hf : f = 6*(s+1)+2*(s+1)*(D+1)*(100*R)) :
    1000*d*f ≤ r ∧ 5000*r ≤ p*s ∧ 1000*(p*τ) ≤ r := by
  subst f p r k
  refine ⟨?_,?_,?_⟩
  · have hb : 6*(s+1)+2*(s+1)*(D+1)*(100*R) ≤ 406*R*D*(s+1) := by
      have hh : 1 ≤ R*D := Nat.mul_pos hR hD
      have he := Nat.mul_le_mul_left R hD
      nlinarith only [Nat.mul_le_mul_right (s+1) hh,Nat.mul_le_mul_right (s+1) he]
    have ht := Nat.mul_le_mul_left (1000*d) hb
    have hu := Nat.mul_le_mul_right (R*(s+1)) hc
    linarith only [ht,hu,Nat.zero_le (d*R*D*(s+1))]
  · linarith only [Nat.mul_le_mul_left (R*c) hs]
  · linarith only [Nat.mul_le_mul_left (R*c) hτ]

set_option maxHeartbeats 850000 in
theorem fees (hd : 1 ≤ d) (hn : 1 ≤ n) (hk : n ≤ k) (ha : n ≤ 4*d*a)
    (hv : v ≤ k) (hs : s ≤ k) (hp : p ≤ k)
    (hr : 10000*d*(K+k) ≤ r) (hf : 1000*d*f ≤ r) (ht : 5000*r ≤ p*s)
    (hh : h = r/(4*n)) :
    f+v+12*r+2*K+2*s+2*k+2 ≤ p*s ∧
    f+K+2*k+2 ≤ a*(h+1) ∧ f+v+p+v+2*k+2 ≤ a*(h+1) ∧
    100*n ≤ 2*a*(h+1) := by
  have hw : r < (h+1)*(4*n) := by
    rw [hh]
    have := Nat.mod_lt r (show 0 < 4*n by omega)
    have := Nat.div_add_mod r (4*n)
    nlinarith
  have he : r < 16*d*(a*(h+1)) := by
    linarith only [hw,Nat.mul_le_mul_right (h+1) ha]
  have hi : f+K+7*k ≤ a*(h+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000*d by positivity)
    linarith only [hr,hf,he,Nat.zero_le (d*K),Nat.zero_le (d*k),Nat.zero_le r]
  have hu : 100*n ≤ 2*a*(h+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
    linarith only [hr,he,Nat.mul_le_mul_left d hk,Nat.zero_le (d*K),Nat.zero_le (d*k)]
  have hh' : 10000*(K+k) ≤ r := by
    linarith only [hr,Nat.mul_le_mul_right (K+k) hd]
  have hf' : 1000*f ≤ r := by linarith only [hf,Nat.mul_le_mul_right f hd]
  omega

set_option maxHeartbeats 850000 in
theorem top (hr : 0 < R) (hm : k < 50*(m+1)) :
    (2:ℕ)^(2*(R*k)) < (2^(100*R))^(m+1) := by
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by linarith only [Nat.mul_lt_mul_of_pos_left hm hr])

end BPSW.LinePrice
end

/- Adapted from BPSW.LineSlice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimeStage BPSW.CleanBand

namespace BPSW.LineSlice

variable {X T Z A B H W n w v y p a h k b r R : ℕ}

set_option maxHeartbeats 850000 in
theorem place (hx : X ≤ 2^n) (hn : 3 ≤ n) (ha : 2*a ≤ n) (hZ : Z = 2^(2*a))
    (hh : h = r/(4*n)) (hy : 100*n ≤ 2*a*(h+1))
    (ht : 2^(1000*p) ≤ X) (hq : 0 < p) (hw : w+r+n ≤ 2^p) :
    300 ≤ 2*a*(h+1) ∧ X^100 ≤ 2^(2*a*(h+1)) ∧
    (3*(w+2*a*(h+1))+1)^200 ≤ X ∧ Z^(h+1) = 2^(2*a*(h+1)) := by
  have he : h*(4*n) ≤ r := by rw [hh]; exact Nat.div_mul_le_self _ _
  have hf : 2*a*(h+1) ≤ r+n := by
    linarith only [he,Nat.mul_le_mul_right (h+1) ha,Nat.zero_le r]
  have hp : 2 ≤ 2^p := Nat.le_self_pow (by omega) _
  have hu : 3*(w+2*a*(h+1))+1 ≤ (2^p)^3 := by
    have := Nat.pow_le_pow_left hp 2
    rw [pow_succ _ 2]
    nlinarith
  refine ⟨by omega,(Nat.pow_le_pow_left hx 100).trans ?_,
    (Nat.pow_le_pow_left hu 200).trans (le_trans ?_ ht),by rw [hZ,← pow_mul]⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 850000 in
noncomputable def slice (d : Scalars X T Z A B H W)
    (n a h w P p k R : ℕ)
    (hx : X ≤ 2^n) (hn : 3 ≤ n) (ha : 2*a ≤ n) (hZ : Z = 2^(2*a))
    (hh : h = R*k/(4*n)) (hy : 100*n ≤ 2*a*(h+1))
    (ht : 2^(1000*P) ≤ X) (hq : 0 < P) (hw : w+R*k+n ≤ 2^P)
    (hr : 0 < R) (hm : k < 50*(d.m+1)) (hp : p ≤ P) (hmax : 2^P ≤ d.qmax)
    (hj : 2*n*d.K ≤ w) : Slice d := by
  have he := place hx hn ha hZ hh hy ht hq hw
  have hh' : 2 ≤ X := (Nat.le_self_pow (by omega : 1000*P ≠ 0) _).trans ht
  have hw' : 2^(1000*p) ≤ X :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 1000 hp)).trans ht
  have hl := NumberWindow.range hw' he.1 (by omega) he.2.1
  refine ⟨2^(R*k),2^(2*(R*k)),2^(100*R),2^p,h,h,w,
    (↑(2^(2*a*(h+1)):ℕ):ℝ),by positivity,by exact_mod_cast LinePrice.top hr hm,
    by positivity,(Nat.pow_le_pow_right (by decide) hp).trans hmax,hl.1,
    by rw [he.2.2.2],hl.2.1,hl.2.2,NumberWindow.cover hh' he.2.2.1,?_⟩
  have h1 : X^(d.K+d.K) ≤ 2^w*2^(2*a*(h+1)) := by
    refine (Nat.pow_le_pow_left hx _).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [hj,Nat.zero_le (2*a*(h+1))])
  exact_mod_cast h1

end BPSW.LineSlice
end

/- Adapted from BPSW.LineSpace in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimeStage BPSW.CleanBand

namespace BPSW.LineSpace

variable {X V n h l s D r g p τ b k L : ℕ}

set_option maxHeartbeats 850000 in
theorem room (C : HitTorsion.Control V)
    (hx : X ≤ 2^n) (hh : h = r/(4*n)) (hg : 100*g ≤ r)
    (hc : ∀ j, C.cap j ≤ 2^g*j^τ) (hp : 1000*(p*τ) ≤ r)
    (hf : 1000*(6*(s+1)+2*(s+1)*(D+1)*l) ≤ r) (j : ℕ) (hj : j < 2^p) :
    (2^l)^((s+1)*(D+1))*X^h*C.cap j*X^h ≤ 2^r := by
  have ht : h*(4*n) ≤ r := by rw [hh]; exact Nat.div_mul_le_self _ _
  have hu := (hc j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj.le τ))
  have he := Nat.pow_le_pow_left hx h
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl he) hu) he).trans ?_
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by linarith only [ht,hg,hp,hf,Nat.zero_le s,Nat.zero_le r])

set_option maxHeartbeats 850000 in
theorem spans (hL : 0 < L) (i : ℕ) (hi : 2^(L*k) < i) (hh : i ≤ 2^(b*k)) :
    ∃ R ∈ Finset.Ico L b, 2^(R*k) < i ∧ i ≤ 2^(2*(R*k)) := by
  induction b with
  | zero => simp at hh; have := Nat.one_le_pow (L*k) 2 (by decide); omega
  | succ b ih =>
    by_cases ha : i ≤ 2^(b*k)
    · obtain ⟨R,hR,hl,hr⟩ := ih ha
      rw [Finset.mem_Ico] at hR
      exact ⟨R,Finset.mem_Ico.mpr (by omega),hl,hr⟩
    have hl : L ≤ b := by
      by_contra! h
      exact (not_lt.mpr (hh.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right k h)))) hi
    refine ⟨b,Finset.mem_Ico.mpr (by omega),by omega,hh.trans ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    linarith only [Nat.mul_le_mul_right k (show 1 ≤ b by omega)]

set_option maxHeartbeats 850000 in
theorem sum (f : ↥(Finset.Ico L b) → ℝ)
    (hb : b ≤ k) (hk : 100*k ≤ 2^k)
    (hf : ∀ i, f i ≤ 1/(2:ℝ)^k) : ∑ i, f i ≤ 1/100 := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hf i).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,Nat.card_Ico,
    ← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast (show (b-L)*100 ≤ 2^k by omega)

end BPSW.LineSpace
end

/- Adapted from BPSW.NumberBandCost in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.NumberBandCost

set_option maxHeartbeats 650000 in
private theorem payment {f n e k : ℕ} (h : f+n+2*k+2 ≤ e) :
    (2 : ℝ)^f * ((2 : ℝ)^n/(2 : ℝ)^e) ≤ 1/(2 : ℝ)^(2*k+2) := by
  rw [← mul_div_assoc, ← pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

set_option maxHeartbeats 650000 in
private theorem decay (n : ℕ) :
    (((2 : ℝ)^n)^2)^(-68/100 : ℝ) ≤ 1/(2 : ℝ)^n := by
  have hbase : 1 ≤ ((2 : ℝ)^n)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  refine (Real.rpow_le_rpow_of_exponent_le hbase
    (show (-68/100 : ℝ) ≤ -((2 : ℝ)⁻¹) by norm_num)).trans_eq ?_
  have hroot := Real.pow_rpow_inv_natCast (x := (2 : ℝ)^n) (n := 2)
    (by positivity) (by decide)
  norm_num only [Nat.cast_ofNat] at hroot
  rw [Real.rpow_neg (by positivity), ← one_div (2 : ℝ), hroot, one_div]

set_option maxHeartbeats 650000 in
theorem bound {X T Z A B H W : ℕ} {d : PrimeStage.Scalars X T Z A B H W}
    (b : CleanBand.Slice d) {r l p v a k f : ℕ}
    (hhi : b.hi = 2^(2*r)) (hL : b.L = 2^l) (hq : b.q = 2^p) (hj : b.j+1 ≤ 2^v)
    (he : b.e = b.h) (hZ : Z = 2^(2*a)) (hc : CleanNeeds.ceiling d ≤ 2^v)
    (heta : d.a*(2*d.G+1)/Z ≤ 1/(2 : ℝ)^a)
    (hf : f = 6*(d.s+1)+2*(d.s+1)*(d.D+1)*l)
    (h₁ : f+v+12*r+2*d.K+2*d.s+2*k+2 ≤ p*d.s)
    (h₂ : f+d.K+2*k+2 ≤ a*(b.h+1))
    (h₃ : f+v+p+v+2*k+2 ≤ a*(b.h+1)) :
    Real.sqrt (CleanBand.charge b (CleanNeeds.ceiling d)) ≤ 1/(2 : ℝ)^k := by
  let c : ℝ := CleanNeeds.ceiling d
  let η : ℝ := d.a*(2*d.G+1)/Z
  let E := a*(b.h+1)
  let u : ℝ := 1/(2 : ℝ)^(2*k+2)
  have hc' : c ≤ (2 : ℝ)^v := by dsimp [c]; exact_mod_cast hc
  have hj' : (↑(b.j+1 : ℕ) : ℝ) ≤ (2 : ℝ)^v := by exact_mod_cast hj
  have hF : b.F = ((2 : ℝ)^E)^2 := by
    have hZ' : (Z : ℝ) = (2 : ℝ)^(2*a) := by exact_mod_cast hZ
    rw [b.hf, he, Nat.cast_pow, hZ', ← pow_mul, ← pow_mul]
    congr 1
    dsimp [E]
    ring
  have hout :
      (8 : ℝ)^(2*(d.s+1)) * (↑((b.L^2)^((d.s+1)*(d.D+1)) : ℕ) : ℝ) = (2 : ℝ)^f := by
    have h8 : (8 : ℝ)^(2*(d.s+1)) = (2 : ℝ)^(6*(d.s+1)) := by
      rw [show (8 : ℝ) = 2^3 by norm_num, ← pow_mul]
      congr 1
      ring
    have hLpow : (↑((b.L^2)^((d.s+1)*(d.D+1)) : ℕ) : ℝ) =
        (2 : ℝ)^(2*(d.s+1)*(d.D+1)*l) := by
      rw [hL, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [h8, hLpow, ← pow_add, hf]
  have htop : (((b.hi : ℝ)^2)^3) = (2 : ℝ)^(12*r) := by
    rw [hhi, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul]
    congr 1
    omega
  have hqPow : (4/(b.q : ℝ))^d.s = (2 : ℝ)^(2*d.s)/(2 : ℝ)^(p*d.s) := by
    rw [hq, Nat.cast_pow, Nat.cast_ofNat, div_pow, show (4 : ℝ) = 2^2 by norm_num,
      ← pow_mul, ← pow_mul]
  have hfirst :
      c * ((((b.hi : ℝ)^2)^3) * (2 : ℝ)^(d.K+d.K)) * (4/(b.q : ℝ))^d.s ≤
        (2 : ℝ)^(v+12*r+2*d.K+2*d.s)/(2 : ℝ)^(p*d.s) := by
    rw [htop, hqPow]
    calc
      _ ≤ (2 : ℝ)^v * ((2 : ℝ)^(12*r)*(2 : ℝ)^(d.K+d.K)) *
          ((2 : ℝ)^(2*d.s)/(2 : ℝ)^(p*d.s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (by positivity)) (by positivity)
      _ = _ := by
        rw [← mul_div_assoc, ← pow_add, ← pow_add, ← pow_add]
        congr 2
        omega
  have hη : 0 ≤ η := div_nonneg (mul_nonneg d.ha.le (by linarith [d.hG.le])) (Nat.cast_nonneg _)
  have hsecond : (2 : ℝ)^d.K * η^(b.h+1) ≤ (2 : ℝ)^d.K/(2 : ℝ)^E := by
    calc
      _ ≤ (2 : ℝ)^d.K * (1/(2 : ℝ)^a)^(b.h+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη heta _) (by positivity)
      _ = _ := by rw [div_pow, one_pow, ← pow_mul, mul_one_div]
  have hdecay : b.F^(-68/100 : ℝ) ≤ 1/(2 : ℝ)^E := by rw [hF]; exact decay E
  have hq' : (b.q : ℝ) = (2 : ℝ)^p := by rw [hq, Nat.cast_pow, Nat.cast_ofNat]
  have hthird :
      c * ((b.q : ℝ)*(↑(b.j+1 : ℕ) : ℝ)) * b.F^(-68/100 : ℝ) ≤
        (2 : ℝ)^(v+p+v)/(2 : ℝ)^E := by
    rw [hq']
    have hF₀ : 0 ≤ b.F := by rw [hF]; positivity
    have hc₀ : 0 ≤ c := Nat.cast_nonneg _
    calc
      _ ≤ (2 : ℝ)^v * ((2 : ℝ)^p*(2 : ℝ)^v) * (1/(2 : ℝ)^E) :=
        mul_le_mul (mul_le_mul hc' (mul_le_mul_of_nonneg_left hj' (by positivity))
          (by positivity) (by positivity)) hdecay (Real.rpow_nonneg hF₀ _) (by positivity)
      _ = _ := by rw [mul_one_div, ← pow_add, ← pow_add]; congr 2; omega
  have hp₁ : f+(v+12*r+2*d.K+2*d.s)+2*k+2 ≤ p*d.s := by omega
  have hp₃ : f+(v+p+v)+2*k+2 ≤ a*(b.h+1) := by omega
  have hb₁ := (mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ (2 : ℝ)^f)).trans (payment hp₁)
  have hb₂ := (mul_le_mul_of_nonneg_left hsecond (by positivity : 0 ≤ (2 : ℝ)^f)).trans (payment h₂)
  have hb₃ := (mul_le_mul_of_nonneg_left hthird (by positivity : 0 ≤ (2 : ℝ)^f)).trans (payment hp₃)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hcharge : CleanBand.charge b (CleanNeeds.ceiling d) ≤ (1/(2 : ℝ)^k)^2 := by
    unfold CleanBand.charge
    rw [hout, mul_add, mul_add]
    calc
      _ ≤ u+(u+u) := add_le_add hb₁ (add_le_add hb₂ hb₃)
      _ ≤ 4*u := by linarith only [hu]
      _ = _ := by
        dsimp [u]
        rw [show 2*k+2 = k*2+2 by omega, pow_add, div_pow, one_pow, ← pow_mul]
        norm_num
        ring
  exact (Real.sqrt_le_sqrt hcharge).trans_eq (Real.sqrt_sq (by positivity))

end BPSW.NumberBandCost
end

/- Adapted from BPSW.LineCover in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimeStage BPSW.CleanBand

namespace BPSW.LineCover

variable {X T Z A B H W d a k n w v z g c P b L τ : ℕ}
    {x : Scalars X T Z A B H W}

set_option maxHeartbeats 850000 in
structure Fit (x : Scalars X T Z A B H W) (d a k n w v g c P b L τ : ℕ) : Prop where
  hd : 1 ≤ d
  hD : 1 ≤ x.D
  hs : 1 ≤ x.s
  hc : 100000000*d*x.D ≤ c
  hk : k = c*(x.s+1)
  hm : k < 50*(x.m+1)
  hτ : 10000000*τ ≤ x.s+1
  hX : X ≤ 2^n
  hn : 3 ≤ n
  hnk : n ≤ k
  ha : 2*a ≤ n
  hna : n ≤ 4*d*a
  hZ : Z = 2^(2*a)
  hv : v ≤ k
  hP : P ≤ k
  hb : b ≤ k
  hp : 10000*c*b ≤ P
  ht : 2^(1000*P) ≤ X
  hq : 0 < P
  hmax : 2^P ≤ x.qmax
  hw : w+b*k+n ≤ 2^P
  hj : 2*n*x.K ≤ w
  hL : 0 < L
  hr : 10000*d*(x.K+k) ≤ L*k
  hg : 100*g ≤ L*k
  hwin : w+1 ≤ 2^v
  hpay : CleanNeeds.ceiling x ≤ 2^v
  heta : x.a*(2*x.G+1)/Z ≤ 1/(2:ℝ)^a
  hsum : 100*k ≤ 2^k

variable (p : Fit x d a k n w v g c P b L τ) (C : HitTorsion.Control x.V)
    (hc : ∀ j, C.cap j ≤ 2^g*j^τ)

include p C hc

set_option maxHeartbeats 850000 in
theorem available (R : ℕ) (hR : R ∈ Finset.Ico L b) :
    ∃ y : Slice x, y.lo = 2^(R*k) ∧ y.hi = 2^(2*(R*k)) ∧
      (∀ j, 0 < j → j < y.q →
        y.L^((x.s+1)*(x.D+1))*X^y.h*C.cap j*X^y.e ≤ y.lo) ∧
      Real.sqrt (charge y (CleanNeeds.ceiling x)) ≤ 1/(2:ℝ)^k := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hR
  have hr := Nat.mul_le_mul_right k hl
  have ht := Nat.mul_le_mul_right k hu.le
  have h₀ := p.hL.trans_le hl
  have hp := (Nat.mul_le_mul_left (10000*c) hu.le).trans p.hp
  have hs : x.s ≤ k := by
    have := p.hd
    have := p.hD
    have h : 0 < c := lt_of_lt_of_le (by positivity) p.hc
    rw [p.hk]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ h)
  obtain ⟨hf,hs',hτ⟩ := LinePrice.algebra p.hd p.hD p.hs h₀ p.hc p.hk p.hτ
    (r := R*k) rfl rfl rfl
  obtain ⟨h1,h2,h3,h4⟩ := LinePrice.fees p.hd (by have := p.hn; omega : 1 ≤ n)
    p.hnk p.hna p.hv hs (hp.trans p.hP) (p.hr.trans hr) hf hs' rfl
  let y := LineSlice.slice x n a (R*k/(4*n)) w P (10000*c*R) k R
    p.hX p.hn p.ha p.hZ rfl h4 p.ht p.hq (by have := p.hw; omega) h₀ p.hm hp p.hmax p.hj
  refine ⟨y,rfl,rfl,?_,NumberBandCost.bound y rfl rfl rfl p.hwin rfl p.hZ p.hpay
    p.heta rfl h1 h2 h3⟩
  have hf' := le_trans (Nat.mul_le_mul_right _ p.hd) (show
    d*(1000*(6*(x.s+1)+2*(x.s+1)*(x.D+1)*(100*R))) ≤ R*k by linarith only [hf])
  rw [one_mul] at hf'
  exact fun j _ hj => LineSpace.room C p.hX (h := R*k/(4*n)) rfl (p.hg.trans hr)
    hc hτ hf' j hj

set_option maxHeartbeats 850000 in
theorem cover (a' : CleanScale.Plan x v z) (hl : a'.L = 2^(L*k))
    (hh : a'.H = 2^(b*k)) : Nonempty (Cover a' C) := by
  have he (i : ↥(Finset.Ico L b)) := available p C hc i i.property
  choose f hf using he
  refine ⟨{
    κ := ↥(Finset.Ico L b)
    f := f
    spans := ?_
    room := fun i => (hf i).2.2.1
    fee := LineSpace.sum _ p.hb p.hsum (fun i => (hf i).2.2.2)
  }⟩
  rw [hl,hh]
  intro i hi hu
  obtain ⟨R,hR,hr,hb⟩ := LineSpace.spans p.hL i hi hu
  let j : ↥(Finset.Ico L b) := ⟨R,hR⟩
  refine ⟨j,?_⟩
  rw [(hf j).1,(hf j).2.1]
  exact ⟨hr,hb⟩

end BPSW.LineCover
end

/- Adapted from BPSW.JointBand in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointBand

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointData BPSW.JointTail BPSW.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

set_option maxHeartbeats 850000 in
theorem fit :
    LineCover.Fit x d (bits s m/(2*d)) (k o m) (bits s m+1) (win o m)
      (v o m) (fee o M*k o m) o.c (Pbit o m) (Hbit o m) (base o M) (E o m+1) := by
  obtain ⟨hx,hp,_,_,hn⟩ := JointData.bounds o u
  obtain ⟨_,_,ht,hq,hb,_⟩ := JointHeight.bounds o u.smalls.hm
  obtain ⟨_,he,_,hk,_,hτ⟩ := weights o u.smalls.hm
  have hh := u.shape
  have hd := o.big
  have ha := (BoxDyadic.lengths o.toParameters m).2.1
  have hl := (initial o.toParameters u.smalls.hm).2.1
  have hc := o.hc
  have hpk : Pbit o m ≤ k o m := u.smalls.hp.trans
    ((Nat.le_self_pow (by decide : 800 ≠ 0) _).trans u.smalls.hk)
  have he' : freq o m ≥ 1 := by unfold freq order; omega
  have hK : x.K = o.C*k o m := by rw [hh.K,o.order_eq]; rfl
  refine ⟨by omega,by rw [hh.D]; unfold width; omega,by rw [hh.mix]; exact he',
    by rw [hh.D]; exact o.hcD,by rw [hh.mix]; exact hk,by rw [hh.freq]; omega,
    by rw [hh.mix]; exact hτ,hx,by omega,hn,?_,?_,(JointAmp.place o m).2,
    (JointGrowth.floor o u.smalls.hm).2.2.2.2.1,hpk,?_,hb,?_,hq,hh.top.symm.le,
    ?_,?_,by unfold base; omega,?_,?_,u.more.hw,JointData.ceiling o u,u.eta,u.more.hsum⟩
  · have hh' : bits s m/(2*d) ≤ bits s m/2 := Nat.div_le_div_left (by omega) (by decide)
    omega
  · linarith only [ha,hl]
  · exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hc)).trans (hb.trans hpk)
  · exact (Nat.pow_le_pow_right (by decide) ht).trans (Nat.le_succ _)
  · have := u.smalls.tag
    omega
  · rw [hK,win]
    linarith only [(JointGrid.lengths o m).2.2,Nat.zero_le (v o m^8)]
  · rw [hK,base]
    linarith only [Nat.zero_le (fee o M*k o m),Nat.zero_le (k o m)]
  · unfold base
    linarith only [Nat.zero_le (d*o.C*k o m),Nat.zero_le (d*k o m),Nat.zero_le (k o m)]

end BPSW.JointBand
end

/- Adapted from BPSW.NumberMaster in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.NumberMaster

set_option maxHeartbeats 650000 in
theorem lower {k b s N Q Y a : ℕ} (hb : 0 < b) (hs : 0 < s) (hQ : 0 < Q)
    (h : 64*Y*N ≤ Q*(4000*b*s)^a) :
    (Y : ℝ) * (1/(↑(4000*b*s : ℕ) : ℝ))^a * (↑(N-1 : ℕ) : ℝ) <
      (1/10 - (↑((4*b*k)*s : ℕ) : ℝ) * (1/(↑(4000*b*s : ℕ) : ℝ)) /
        (↑(k+1 : ℕ) : ℝ)) * (Q : ℝ) := by
  let L : ℕ := 4000*b*s
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (by dsimp [L]; positivity)
  have hmass : 64*(Y : ℝ)*N ≤ (Q : ℝ)*(L : ℝ)^a := by
    dsimp [L]
    exact_mod_cast h
  have hleft : (Y : ℝ)*(1/(L : ℝ))^a*(↑(N-1 : ℕ) : ℝ) ≤ (Q : ℝ)/64 := by
    calc
      _ ≤ (Y : ℝ)*(1/(L : ℝ))^a*(N : ℝ) := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
      _ = ((64*(Y : ℝ)*N)/(L : ℝ)^a)/64 := by
        rw [div_pow]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        ((div_le_iff₀ (pow_pos hL _)).mpr hmass) (by norm_num)
  have he :
      (↑((4*b*k)*s : ℕ) : ℝ)*(1/(L : ℝ))/(↑(k+1 : ℕ) : ℝ) =
        (k : ℝ)/(1000*((k : ℝ)+1)) := by
    dsimp [L]
    push_cast
    field_simp [hb₀.ne', hs₀.ne']
    ring
  have hsmall : (k : ℝ)/(1000*((k : ℝ)+1)) ≤ 1/1000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hgap : (1/64 : ℝ) <
      1/10 - (↑((4*b*k)*s : ℕ) : ℝ)*(1/(L : ℝ))/(↑(k+1 : ℕ) : ℝ) := by
    rw [he]
    linarith
  calc
    _ ≤ (Q : ℝ)/64 := hleft
    _ = (1/64 : ℝ)*(Q : ℝ) := by ring
    _ < _ := mul_lt_mul_of_pos_right hgap (Nat.cast_pos.mpr hQ : (0 : ℝ) < Q)

set_option maxHeartbeats 650000 in
theorem hbin {K : ℕ} (hK : 0 < K) :
    (∑ i ∈ Finset.range (K+1), (2*K).choose i) < 2^(2*K) := by
  have hs : Finset.range (K+1) ⊆ Finset.range (2*K) :=
    Finset.range_mono (by omega)
  calc
    _ ≤ ∑ i ∈ Finset.range (2*K), (2*K).choose i :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    _ < ∑ i ∈ Finset.range (2*K+1), (2*K).choose i := by
      rw [Finset.sum_range_succ, Nat.choose_self]
      exact Nat.lt_succ_self _
    _ = _ := Nat.sum_range_choose (2*K)

set_option maxHeartbeats 650000 in
theorem need (K h : ℕ) :
    (2*K)^h * 2^(2*K) ≤ (2*K-K)^h * (2^h * 2^(2*K)) := by
  rw [show 2*K-K = K by omega, mul_pow]
  exact le_of_eq (by ring)

set_option maxHeartbeats 650000 in
theorem count {L : ℕ} (hL : 0 < L) (K : ℕ) :
    (K : ℝ)+1 ≤ (1/(L : ℝ)) * ((↑((K+1)*L : ℕ) : ℝ)+1) := by
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have he : (1/(L : ℝ)) * ((↑((K+1)*L : ℕ) : ℝ)+1) = ((K : ℝ)+1) + 1/(L : ℝ) := by
    push_cast
    field_simp [hL₀.ne']
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

end BPSW.NumberMaster
end

/- Adapted from BPSW.NumberMasterGap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.NumberMasterGap

set_option maxHeartbeats 650000 in
theorem gap {a y τ b k d j u K s v : ℕ} (hd : d ≤ 2^v)
    (hy : 2*y ≤ τ*b*k) (hA : a*K ≤ τ*b*k*s) (hrest : 6+v+2*j+u ≤ τ*b*k*s) :
    12*((d*1*((2^y)^2)^s)*(2^(2*j)*(1+2^u*(2^a)^K))) < (2^τ)^((4*b*k)*s) := by
  let E := τ*b*k*s
  let U := (2 : ℕ)^u*(2^a)^K
  have hU : 1 ≤ U := by
    exact Nat.mul_pos (Nat.one_le_pow _ _ (by decide))
      (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide)))
  have h12 : 12*(1+U) ≤ (2 : ℕ)^6*U := by
    rw [show (2 : ℕ)^6 = 64 by decide]
    omega
  have hY : (((2 : ℕ)^y)^2)^s ≤ 2^E := by
    rw [← pow_mul, ← pow_mul, show y*(2*s) = 2*y*s by ring]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right s hy)
  have hAK : ((2 : ℕ)^a)^K ≤ 2^E := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hA
  have hE : 0 < E := by change 6+v+2*j+u ≤ E at hrest; omega
  calc
    _ = d*((2^y)^2)^s*2^(2*j)*(12*(1+U)) := by dsimp [U]; ring
    _ ≤ d*((2^y)^2)^s*2^(2*j)*(2^6*U) := Nat.mul_le_mul_left _ h12
    _ ≤ (2^v)*2^E*2^(2*j)*(2^6*(2^u*2^E)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hY))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hAK))
    _ = 2^((6+v+2*j+u)+E+E) := by
      repeat rw [← pow_add]
      congr 1
      omega
    _ ≤ 2^(3*E) := Nat.pow_le_pow_right (by decide) (by change 6+v+2*j+u ≤ E at hrest; omega)
    _ < _ := by
      rw [← pow_mul, show τ*(4*b*k*s) = 4*E by dsimp [E]; ring]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

set_option maxHeartbeats 650000 in
theorem lower {v b k C i t L a H : ℕ} (hv : 2*v^7 ≤ k) (hk : 0 < k) (ht : t ≤ k)
    (hH : 2^(4*b+2*C+i+7) ≤ H) (hL : H^k ≤ L^a) :
    64*2^(v^8+2*v^7)*(2^(4*b*k)*2^(2*(C*k))) ≤ 2^(v^8-i*t)*L^a := by
  have hi : i*t ≤ i*k := Nat.mul_le_mul_left _ ht
  have hsame : (4*b+2*C+i+7)*k = 4*b*k+2*(C*k)+i*k+7*k := by ring
  have he : v^8+2*v^7+4*b*k+2*(C*k)+6 ≤ (v^8-i*t)+(4*b+2*C+i+7)*k := by
    rw [hsame]
    omega
  have hpow : (2 : ℕ)^((4*b+2*C+i+7)*k) ≤ L^a := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hH k).trans hL
  calc
    _ = 2^(v^8+2*v^7+4*b*k+2*(C*k)+6) := by
      rw [show (64 : ℕ) = 2^6 by decide]
      repeat rw [← pow_add]
      congr 1
      omega
    _ ≤ 2^((v^8-i*t)+(4*b+2*C+i+7)*k) := Nat.pow_le_pow_right (by decide) he
    _ = 2^(v^8-i*t)*2^((4*b+2*C+i+7)*k) := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hpow

end BPSW.NumberMasterGap
end

/- Adapted from BPSW.NumberRoom in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.NumberRoom

set_option maxHeartbeats 650000 in
private theorem correction {t Q : ℕ} (hQ : 2 ≤ Q) :
    1600 * (Q : ℝ)^2 * (((t : ℝ)+(t : ℝ)/8+t) * (1/(Q : ℝ)^128)) ≤ (t : ℝ)/8 := by
  have hQ₂ : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ₀ : (0 : ℝ) < Q := by linarith
  have hpow : (27200 : ℝ) ≤ (Q : ℝ)^126 := by
    calc
      _ ≤ (2 : ℝ)^15 := by norm_num
      _ ≤ (Q : ℝ)^15 := pow_le_pow_left₀ (by norm_num) hQ₂ _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ = (3400*(t : ℝ))/(Q : ℝ)^126 := by
      rw [show (128 : ℕ) = 2+126 by decide, pow_add]
      field_simp [hQ₀.ne']
      ring
    _ ≤ _ := (div_le_div_iff₀ (pow_pos hQ₀ _) (by norm_num)).mpr (by
      have hh := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) t)
      linarith only [hh])

set_option maxHeartbeats 650000 in
theorem room {D k t Q s m b : ℕ} (hD : 1 ≤ D) (hk : 100*k ≤ t) (hs : s+1 ≤ k)
    (hm : m ≤ k) (hb : b*(100*D*k) ≤ t) (hQ : 2 ≤ Q) :
    (t : ℝ)/8 + (↑(s+1 : ℕ) : ℝ) * (1+(↑(D+1 : ℕ) : ℝ)*b) + (m : ℝ)*b +
      1600*(Q : ℝ)^2*(((t : ℝ)+(t : ℝ)/8+t)*(1/(Q : ℝ)^128)) ≤
        (t : ℝ) - 2*((t : ℝ)/8) - (k : ℝ)*b := by
  have hdegree : (s+1)*(D+1)*b + m*b + k*b ≤ 4*D*b*k := by
    calc
      _ ≤ k*(D+1)*b + k*b + k*b := Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs))
          (Nat.mul_le_mul_right _ hm)) le_rfl
      _ = (D+3)*k*b := by ring
      _ ≤ (4*D)*k*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  have hdegree' : (↑(s+1 : ℕ) : ℝ)*(↑(D+1 : ℕ) : ℝ)*b+(m : ℝ)*b+(k : ℝ)*b ≤
      4*(D : ℝ)*b*k := by exact_mod_cast hdegree
  have hb' : (b : ℝ)*(100*(D : ℝ)*k) ≤ t := by exact_mod_cast hb
  have hslots : (↑(s+1 : ℕ) : ℝ) ≤ (t : ℝ)/100 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    exact_mod_cast (show (s+1)*100 ≤ t by
      rw [mul_comm (s+1)]
      exact (Nat.mul_le_mul_left _ hs).trans hk)
  have hc := correction (t := t) hQ
  linarith only [hdegree', hb', hslots, hc, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

set_option maxHeartbeats 650000 in
theorem hsmall {z h s Q t : ℕ} (hbound : 12*z*h*s ≤ Q^64) :
    4*(z : ℝ)*((↑(h*s : ℕ) : ℝ)*(3*(t : ℝ)/(Q : ℝ)^64)) ≤ (t : ℝ) := by
  by_cases hQ : Q = 0
  · subst Q
    simp
  have hQ₀ : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ)
  have h' : (12 : ℝ)*z*h*s ≤ (Q : ℝ)^64 := by exact_mod_cast hbound
  calc
    _ = (t : ℝ)*((12*(z : ℝ)*h*s)/(Q : ℝ)^64) := by
      push_cast
      ring
    _ ≤ (t : ℝ)*1 := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (pow_pos hQ₀ _)).mpr (by rwa [one_mul])) (Nat.cast_nonneg _)
    _ = _ := mul_one _

end BPSW.NumberRoom
end

/- Adapted from BPSW.NumberCheck in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.NumberCheck

open BPSW.PrimeStage BPSW.SieveDyadic

set_option maxHeartbeats 650000 in
structure Fit {X T Z U B H W v z : ℕ} (x : Scalars X T Z U B H W)
    (a : CleanScale.Plan x v z) (b k s j u α τ i t C H₂ : ℕ) : Prop where
  target_eq : x.target = (x.t : ℝ)
  step_eq : a.t = 2^τ
  error_eq : a.e = 3*(x.t : ℝ)/(x.qmax : ℝ)^64
  zeta_eq : a.ζ = 1/(x.qmax : ℝ)^128
  quota_eq : a.quota = (↑(2^(v^8-i*t) : ℕ) : ℝ)
  order_eq : x.K = C*k
  order_pos : 0 < x.K
  b_pos : 0 < b
  s_pos : 0 < s
  amplification : x.a*(2*x.G+1)*(↑(4000*b*s : ℕ) : ℝ) ≤ (↑(2^α : ℕ) : ℝ)
  amplification_le : 2^α ≤ Z
  power : X^j ≤ Z^u
  diagonal : X^((x.K+1)*(4000*b*s))*j^j ≤ x.t^j
  ceiling : CleanNeeds.ceiling x ≤ 2^v
  gap_height : 2*bits v ≤ τ*b*k
  gap_amplification : α*((x.K+1)*(4000*b*s)) ≤ τ*b*k*s
  gap_rest : 6+v+2*j+u ≤ τ*b*k*s
  lower_height : 2*v^7 ≤ k
  lower_time : t ≤ k
  lower_base : 2^(4*b+2*C+i+7) ≤ H₂
  lower_amplification : H₂^k ≤ (4000*b*s)^a.k
  small : 12*a.t*(4*b*k)*s ≤ x.qmax^64
  width_pos : 1 ≤ x.D
  room_time : 100*k ≤ x.t
  room_slots : x.s+1 ≤ k
  room_trim : x.m ≤ k
  room_degree : x.degree*(100*x.D*k) ≤ x.t
  room_qmax : 2 ≤ x.qmax

set_option maxHeartbeats 650000 in
theorem build {X T Z U B H W v z : ℕ} {x : Scalars X T Z U B H W}
    {a : CleanScale.Plan x v z} {b k s j u α τ i t C H₂ : ℕ}
    (fit : Fit x a b k s j u α τ i t C H₂) : Nonempty (CleanMaster.Check a) := by
  let L : ℕ := 4000*b*s
  let M := (x.K+1)*L
  let N := (2 : ℕ)^(4*b*k)*2^(2*x.K)
  have hL : 0 < L := by
    dsimp [L]
    exact Nat.mul_pos (Nat.mul_pos (by decide) fit.b_pos) fit.s_pos
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hZ : 0 < Z := (pow_pos (by decide : 0 < (2 : ℕ)) α).trans_le fit.amplification_le
  have hZ' : (0 : ℝ) < Z := Nat.cast_pos.mpr hZ
  have hA : (↑(2^α : ℕ) : ℝ) ≤ Z := Nat.cast_le.mpr fit.amplification_le
  have hk : 0 < k := by
    have hp := fit.order_pos
    rw [fit.order_eq] at hp
    exact Nat.pos_of_mul_pos_left hp
  have hlo : 64*hi v*N ≤ 2^(v^8-i*t)*L^a.k := by
    dsimp [hi, bits, N, L]
    rw [fit.order_eq]
    exact NumberMasterGap.lower fit.lower_height hk fit.lower_time fit.lower_base fit.lower_amplification
  refine ⟨{
    rate := 1/(L : ℝ)
    pos := div_pos (by norm_num) hL'
    le := (div_le_iff₀ hL').mpr (by simpa only [one_mul] using
      (show (1 : ℝ) ≤ L by exact_mod_cast hL))
    thin := ?_
    A := 2^α
    ha := Nat.one_le_pow _ _ (by decide)
    hp := ?_
    K := M
    j := j
    u := u
    hpow := fit.power
    diag := fit.diagonal
    B := 2*x.K
    h := 4*b*k
    s := s
    gap := ?_
    g := 2^(2*x.K)
    N := N
    del := k
    hq := ?_
    hB := Nat.mul_pos (by decide) fit.order_pos
    hD := by omega
    hbin := NumberMaster.hbin fit.order_pos
    hsmall := ?_
    lower := ?_
    need := NumberMaster.need x.K (4*b*k)
    count := NumberMaster.count hL x.K
    room := ?_
  }⟩
  · apply (div_le_div_iff₀ hZ' hL').mpr
    rw [one_mul]
    exact fit.amplification.trans hA
  · rw [mul_one_div]
    exact (le_div_iff₀ hL').mpr fit.amplification
  · rw [fit.step_eq]
    exact NumberMasterGap.gap fit.ceiling fit.gap_height fit.gap_amplification fit.gap_rest
  · rw [fit.quota_eq]
    positivity
  · rw [fit.error_eq]
    exact NumberRoom.hsmall fit.small
  · rw [fit.quota_eq]
    exact NumberMaster.lower fit.b_pos fit.s_pos (pow_pos (by decide : 0 < (2 : ℕ)) _) hlo
  · rw [CleanScale.cap, fit.target_eq, fit.zeta_eq]
    exact NumberRoom.room fit.width_pos fit.room_time fit.room_slots fit.room_trim
      fit.room_degree fit.room_qmax

end BPSW.NumberCheck
end

/- Adapted from BPSW.JointMasterCost in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.JointMasterCost

set_option maxHeartbeats 650000 in
theorem bound {b k S w v X W s r C U d L M j : ℕ}
    (hL : L = 4000*b*S) (hM : M = (C*k+1)*L) (hj : j = 16*s*M)
    (hb : 1 ≤ b) (hk : 1 ≤ k) (hS : 1 ≤ S) (_hw : 1 ≤ w) (hv : v ≤ k)
    (hX : X ≤ W^(16*s)) (hjW : j ≤ W^804) (hW : 2 ≤ W) (hr : 805 ≤ r)
    (hU : 6400000*(C+1) ≤ U)
    (hmargin : 6+1+2*16*s*(C+1)*4000+2*d*16*s*(C+1)*4000 ≤ w) :
    X^M*j^j ≤ (W^r)^j ∧
      1600*w*M ≤ (U*w)*b*k*S ∧
        6+v+2*j+2*d*j ≤ (U*w)*b*k*S := by
  have hMbound : M ≤ (C+1)*4000*(b*k*S) := by
    calc
      _ = (C*k+1)*(4000*b*S) := by rw [hM, hL]
      _ ≤ ((C+1)*k)*(4000*b*S) := by
        apply Nat.mul_le_mul_right
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left hk _
      _ = _ := by ring
  have hjbound : j ≤ (16*s*(C+1)*4000)*(b*k*S) := by
    calc
      _ = 16*s*M := hj
      _ ≤ (16*s)*((C+1)*4000*(b*k*S)) := Nat.mul_le_mul_left _ hMbound
      _ = _ := by ring
  have hmin : 1 ≤ b*k*S := Nat.mul_pos (Nat.mul_pos hb hk) hS
  have hvbound : v ≤ b*k*S := hv.trans (by
    simpa only [one_mul, mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_right k hb) hS)
  have hU₁ : 1 ≤ U := by omega
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ (W^(16*s))^M*(W^804)^j :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hX _) (Nat.pow_le_pow_left hjW _)
      _ = W^(805*j) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← hj]
        congr 1
        omega
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hr)
  · calc
      _ ≤ (1600*w)*((C+1)*4000*(b*k*S)) := Nat.mul_le_mul_left _ hMbound
      _ = (6400000*(C+1))*w*(b*k*S) := by ring
      _ ≤ (U*w)*(b*k*S) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hU)
      _ = _ := by ring
  · calc
      _ ≤ 6*(b*k*S) + (b*k*S) + 2*((16*s*(C+1)*4000)*(b*k*S)) +
          (2*d)*((16*s*(C+1)*4000)*(b*k*S)) :=
        Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (by simpa only [mul_one] using Nat.mul_le_mul_left 6 hmin)
            hvbound) (Nat.mul_le_mul_left _ hjbound)) (Nat.mul_le_mul_left _ hjbound)
      _ = (6+1+2*16*s*(C+1)*4000+2*d*16*s*(C+1)*4000)*(b*k*S) := by ring
      _ ≤ w*(b*k*S) := Nat.mul_le_mul_right _ hmargin
      _ ≤ (U*w)*(b*k*S) := by
        apply Nat.mul_le_mul_right
        simpa only [one_mul] using Nat.mul_le_mul_right w hU₁
      _ = _ := by ring

end BPSW.JointMasterCost
end

/- Adapted from BPSW.JointCheck in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.JointBase BPSW.JointGrid BPSW.JointData BPSW.JointItem
open BPSW.NumberOuter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.JointCheck

set_option maxHeartbeats 850000 in
theorem build {s d r m R M : ℕ} (o : Base s d r) {x : Numbers s d r m}
    (u : Ready o R M x) {i e z : ℕ} (h : Entry o m i e) (a : CleanScale.Plan x (v o m) z)
    (ht : a.t = 2^Ubit o m) (he : a.e = 3*(x.t : ℝ)/(x.qmax : ℝ)^64)
    (hζ : a.ζ = 1/(x.qmax : ℝ)^128)
    (hq : a.quota = (↑(2^(v o m^8-i*order o m) : ℕ) : ℝ)) (hak : a.k = slope o m) :
    Nonempty (CleanMaster.Check a) := by
  let k₀ := k o m
  let S := tower (s := s) m
  let L := 4000*o.B*S
  let j := idx o m
  let α := 1600*step s m
  have hm : 0 < m := u.smalls.hm
  have hW : 2 ≤ W s m := (by decide : 2 ≤ 10).trans u.smalls.hw
  have hW₀ : 0 < W s m := by omega
  have hW₁ : (1 : ℝ) ≤ W s m := by exact_mod_cast (show 1 ≤ W s m by omega)
  have hr : 1000 ≤ r := by have := o.hP; have := o.large; omega
  have hk : 0 < k₀ := (weights o hm).1
  have hS : 0 < S := pow_pos (Nat.succ_pos (bits s m)) _
  have hxK : x.K = o.C*k₀ := by
    rw [u.shape.K, o.order_eq]
    rfl
  have hX₀ : 2 ≤ X s m := hW.trans (initial o.toParameters hm).2.2.2
  have hXX : X s m+1 ≤ (X s m)^2 := by
    calc
      _ ≤ X s m+X s m := by omega
      _ = 2*X s m := by ring
      _ ≤ X s m*X s m := Nat.mul_le_mul_right _ hX₀
      _ = _ := (pow_two _).symm
  have hX16 : X s m+1 ≤ W s m^(16*s) := hXX.trans_eq (by
    rw [(powers s m).2.1, ← pow_mul]
    congr 1
    ring)
  have hZpow : (Z s d m)^d = X s m := by
    rw [Z, ← pow_mul, (BoxDyadic.lengths o.toParameters m).2.2.1, X]
  have hpowers : (X s m+1)^j ≤ Z s d m^(2*d*j) := by
    calc
      _ ≤ ((X s m)^2)^j := Nat.pow_le_pow_left hXX _
      _ = _ := by
        rw [← hZpow, ← pow_mul, ← pow_mul]
        congr 1
        ring
  have hWα : (2 : ℕ)^α = W s m^1600 := by
    dsimp [α]
    rw [W, ← pow_mul]
    congr 1
    ring
  have hAmp : x.a*(2*x.G+1)*(L : ℝ) ≤ (↑(2^α : ℕ) : ℝ) := by
    rw [hWα, Nat.cast_pow]
    calc
      _ ≤ (W s m : ℝ)^804*(W s m : ℝ) :=
        mul_le_mul u.amp (Nat.cast_le.mpr u.smalls.rate) (Nat.cast_nonneg _) (by positivity)
      _ = (W s m : ℝ)^805 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hW₁ (by decide)
  have hslot : freq o m+1 ≤ k₀ :=
    (Nat.le_mul_of_pos_left _ o.hc).trans_eq (weights o hm).2.2.2.1.symm
  have horder : order o m ≤ k₀ := by
    have hh := (JointGrowth.floor o hm).2.2.2.2.2
    exact (show order o m ≤ freq o m+1 by unfold freq; omega).trans hslot
  have hmaster := JointMasterCost.bound
    (L := L) (M := (o.C*k₀+1)*L) (j := j) rfl rfl rfl
    o.hB hk hS (JointHeight.bounds o hm).1 (JointGrowth.floor o hm).2.2.2.2.1
    hX16 u.smalls.diagonal hW (show 805 ≤ r by omega) o.hU u.smalls.hrest
  have hsmall : 12*a.t*(4*o.B*k₀)*S ≤ x.qmax^64 := by
    rw [ht, u.shape.top]
    calc
      _ = (2:ℕ)^Ubit o m * (12*(4*o.B*k₀)*S) := by ring
      _ ≤ (2:ℕ)^Ubit o m * W s m^804 := Nat.mul_le_mul_left _ u.smalls.small
      _ = (2:ℕ)^(Ubit o m+step s m*804) := by rw [W, ← pow_mul, ← pow_add]
      _ ≤ _ := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        have hh := Nat.mul_le_mul_right (step s m) o.hU'
        unfold Ubit Pbit
        linarith only [hh]
  have hlowAmp : (bits s m+1)^k₀ ≤ L^a.k := by
    have hH := (JointGrid.positive o).2.2.1
    calc
      _ ≤ (bits s m+1)^(o.H*k₀) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_mul_of_pos_left _ hH)
      _ = S^slope o m := by rw [← (exacts o m).2.2]; dsimp [S, tower]; rw [pow_mul]
      _ ≤ _ := by
        rw [hak]
        exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) o.hB)) _
  have htime : 100*k₀ ≤ x.t := by
    rw [u.shape.t]
    calc
      _ ≤ W s m^2*W s m^801 := Nat.mul_le_mul
        (show 100 ≤ W s m^2 from Nat.pow_le_pow_left u.smalls.hw 2) u.smalls.hbig
      _ = W s m^803 := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right hW₀ (by omega)
  apply NumberCheck.build (b := o.B) (k := k₀) (s := S) (j := j) (u := 2*d*j)
    (α := α) (τ := Ubit o m) (i := i) (t := order o m) (C := o.C) (H₂ := bits s m+1)
  exact {
    target_eq := u.shape.target.trans (congrArg (fun q : ℕ => (q : ℝ)) u.shape.t).symm
    step_eq := ht
    error_eq := he
    zeta_eq := hζ
    quota_eq := hq
    order_eq := hxK
    order_pos := by rw [hxK]; exact Nat.mul_pos o.hC hk
    b_pos := o.hB
    s_pos := hS
    amplification := hAmp
    amplification_le := by rw [hWα]; exact (JointData.bounds o u).2.2.2.1
    power := hpowers
    diagonal := by rw [hxK, u.shape.t]; exact hmaster.1
    ceiling := JointData.ceiling o u
    gap_height := JointHeight.master o hm u.smalls.hv
    gap_amplification := by
      rw [hxK]
      exact hmaster.2.1
    gap_rest := hmaster.2.2
    lower_height := (Nat.le_succ _).trans ((JointGrowth.floor o hm).2.2.2.2.2.trans horder)
    lower_time := horder
    lower_base := h.lower
    lower_amplification := hlowAmp
    small := hsmall
    width_pos := by rw [u.shape.D]; unfold width; omega
    room_time := htime
    room_slots := by rw [u.shape.mix]; exact hslot
    room_trim := by rw [u.shape.freq]; exact Nat.div_le_self _ _
    room_degree := by
      rw [u.shape.degree_eq, u.shape.D, u.shape.t, NumberRisk.degree, NumberRisk.divisor]
      exact Nat.div_mul_le_self _ _
    room_qmax := by
      rw [u.shape.top]
      exact (hW.trans (Nat.le_self_pow (by decide : 1000 ≠ 0) _)).trans (JointData.bounds o u).2.1
  }

end BPSW.JointCheck
end

/- Adapted from BPSW.NumberMix in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.HitTorsion BPSW.SieveMixFee

namespace BPSW.NumberMix

set_option maxHeartbeats 650000 in
private noncomputable def lowWidth (J Y B u j : ℕ) : ℝ :=
  32*(J : ℝ)*Y*(j : ℝ)^B*32^u/(j : ℝ)^u

set_option maxHeartbeats 650000 in
private theorem top_threshold {Y B J s : ℕ} (hJ : 0 < J)
    (h : 800*J*Y^6*32^s ≤ J^s) : threshold Y B J s J ≤ 2 := by
  have h' : (800 : ℝ)*J*(Y : ℝ)^6*32^s ≤ (J : ℝ)^s := by exact_mod_cast h
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  calc
    _ = 1 + (800*(J : ℝ)*(Y : ℝ)^6*32^s)/(J : ℝ)^s := by
      simp only [threshold, MixBucket.cap, lt_irrefl, if_false, Nat.cast_pow]
      ring
    _ ≤ 1 + 1 := add_le_add le_rfl ((div_le_iff₀ (pow_pos hJ' _)).mpr (by simpa using h'))
    _ = 2 := by norm_num

set_option maxHeartbeats 650000 in
private theorem low_threshold {Y B J u j : ℕ} (h32 : 32 ≤ j) (hj : j < J) :
    threshold Y B J (2*u+1) j ≤ 1 + (lowWidth J Y B u j)^2 := by
  have hj₀ : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hj₃₂ : (32 : ℝ) ≤ j := by exact_mod_cast h32
  have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  let v : ℝ := (Y : ℝ)*(j : ℝ)^B*(32 : ℝ)^u/(j : ℝ)^u
  have hpow (x : ℝ) : x^(2*u+1) = (x^u)^2*x := by
    rw [pow_add, mul_comm 2 u, pow_mul, pow_one]
  have hfactor : (800 : ℝ)*J*(32/(j : ℝ)) ≤ (32*(J : ℝ))^2 := by
    have hdiv : (32 : ℝ)/(j : ℝ) ≤ 1 := (div_le_iff₀ hj₀).mpr (by simpa using hj₃₂)
    calc
      _ ≤ (800 : ℝ)*J*1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ _ := by
        have hsq := mul_le_mul_of_nonneg_right hJ₁ (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
        nlinarith only [hsq, (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  calc
    _ = 1 + (800*(J : ℝ)*(32/(j : ℝ)))*v^2 := by
      simp only [threshold, MixBucket.cap, if_pos hj, Nat.cast_pow, hpow]
      dsimp [v]
      field_simp [hj₀.ne']
      ring
    _ ≤ 1 + (32*(J : ℝ))^2*v^2 := add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor (sq_nonneg _))
    _ = _ := by
      dsimp [v, lowWidth]
      ring

set_option maxHeartbeats 650000 in
private theorem low_term {m Y B J u a τ j : ℕ} {A : ℝ}
    (hm : 0 < m) (hmj : m ≤ j) (hu : B+τ+a ≤ u) (hA : 0 ≤ A) :
    (A*(j : ℝ)^τ) * lowWidth J Y B u j ≤ 32*(J : ℝ)*Y*A*32^u/(m : ℝ)^a := by
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hj₀ : (0 : ℝ) < j := Nat.cast_pos.mpr (hm.trans_le hmj)
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hratio : (j : ℝ)^(B+τ)/(j : ℝ)^u ≤ 1/(m : ℝ)^a := by
    apply (div_le_div_iff₀ (pow_pos hj₀ _) (pow_pos hm₀ _)).mpr
    rw [one_mul]
    calc
      _ ≤ (j : ℝ)^(B+τ)*(j : ℝ)^a :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hmj) _)
          (by positivity)
      _ = (j : ℝ)^(B+τ+a) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hj₁ hu
  calc
    _ = (32*(J : ℝ)*Y*A*32^u) * ((j : ℝ)^(B+τ)/(j : ℝ)^u) := by
      rw [pow_add]
      unfold lowWidth
      ring
    _ ≤ (32*(J : ℝ)*Y*A*32^u) * (1/(m : ℝ)^a) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 650000 in
theorem bound {V : ℕ} (C : Control V) {d K L H m J s Y B z n u a τ : ℕ}
    {A_H A_L R₀ : ℝ} (hm : 32 ≤ m) (hJ : m < J) (hs : s = 2*u+1) (hu : B+τ+a ≤ u)
    (hAH : 0 ≤ A_H) (hAL : 0 ≤ A_L) (hR : 0 ≤ R₀)
    (hP : SieveMixBuild.pairs Y B z n + 2 ≤ R₀^2)
    (hTop : 800*J*Y^6*32^s ≤ J^s)
    (hHigh : ∀ j ∈ Finset.Ioc m J, (amount C d K L H J j : ℝ) ≤ A_H)
    (hLow : ∀ j ∈ Finset.Ioc m J, j < J →
      (amount C d K L H J j : ℝ) ≤ A_L*(j : ℝ)^τ) :
    SieveMixBuild.price C d K L H m J s Y B z n ≤
      (J : ℝ)*A_H*R₀ + 32*(J : ℝ)^2*Y*A_L*32^u/(m : ℝ)^a := by
  let extra : ℝ := 32*(J : ℝ)*Y*A_L*32^u/(m : ℝ)^a
  have hExtra : 0 ≤ extra := by dsimp [extra]; positivity
  have hm₀ : 0 < m := by omega
  have hJ₀ : 0 < J := hm₀.trans hJ
  have hpoint (j : ℕ) (hj : j ∈ Finset.Ioc m J) :
      (amount C d K L H J j : ℝ) *
        Real.sqrt (SieveMixBuild.pairs Y B z n + threshold Y B J s j) ≤ A_H*R₀+extra := by
    obtain ⟨hl, hh⟩ := Finset.mem_Ioc.mp hj
    by_cases hfull : j = J
    · subst j
      have hsqrt : Real.sqrt (SieveMixBuild.pairs Y B z n + threshold Y B J s J) ≤ R₀ :=
        (Real.sqrt_le_sqrt ((add_le_add le_rfl (top_threshold hJ₀ hTop)).trans hP)).trans_eq
          (Real.sqrt_sq hR)
      exact (mul_le_mul (hHigh J hj) hsqrt (Real.sqrt_nonneg _) hAH).trans
        (le_add_of_nonneg_right hExtra)
    · have hlt : j < J := lt_of_le_of_ne hh hfull
      have hw : 0 ≤ lowWidth J Y B u j := by unfold lowWidth; positivity
      have hth : threshold Y B J s j ≤ 1 + (lowWidth J Y B u j)^2 := by
        rw [hs]
        exact low_threshold (hm.trans hl.le) hlt
      have hsqrt :
          Real.sqrt (SieveMixBuild.pairs Y B z n + threshold Y B J s j) ≤
            R₀ + lowWidth J Y B u j := by
        refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (add_nonneg hR hw))
        nlinarith only [hP, hth, mul_nonneg hR hw]
      calc
        _ ≤ (amount C d K L H J j : ℝ) * (R₀ + lowWidth J Y B u j) :=
          mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg _)
        _ = (amount C d K L H J j : ℝ)*R₀ +
            (amount C d K L H J j : ℝ)*lowWidth J Y B u j := mul_add _ _ _
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hHigh j hj) hR)
          ((mul_le_mul_of_nonneg_right (hLow j hj hlt) hw).trans (low_term hm₀ hl.le hu hAL))
  unfold SieveMixBuild.price
  calc
    _ ≤ ∑ _j ∈ Finset.Ioc m J, (A_H*R₀+extra) := Finset.sum_le_sum hpoint
    _ = ((Finset.Ioc m J).card : ℝ) * (A_H*R₀+extra) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (J : ℝ) * (A_H*R₀+extra) := by
      apply mul_le_mul_of_nonneg_right _ (add_nonneg (mul_nonneg hAH hR) hExtra)
      exact Nat.cast_le.mpr (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
    _ = _ := by
      dsimp [extra]
      ring

end BPSW.NumberMix
end

/- Adapted from BPSW.NumberCost in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.HitTorsion

namespace BPSW.NumberCost

variable {d V K l h p g B u τ t b j : ℕ}

set_option maxHeartbeats 850000 in
def control (V b g τ : ℕ) (hb : 0 < b) (hv : V ≤ 2^(g*(2*b)))
    (ht : b+1 ≤ τ*2) : Control V where
  b := b
  pos := hb
  cap j := 2^g*j^τ
  h j hj := by
    rw [mul_pow,← pow_mul,← pow_mul]
    exact Nat.mul_le_mul hv (Nat.pow_le_pow_right hj (by
      linarith only [Nat.mul_le_mul_left b ht]))

set_option maxHeartbeats 850000 in
theorem high (C : Control V) (hd : d ≤ 2^B) (j : ℕ) :
    (amount C d K (2^l) (2^h) (2^p) j:ℝ) ≤ (2:ℝ)^(B+3*h+K) := by
  have he : amount C d K (2^l) (2^h) (2^p) j ≤ 2^B*((2^h)^3*2^K) := by
    unfold amount
    apply Nat.mul_le_mul hd
    split
    · exact min_le_left _ _
    · exact le_rfl
  rw [← pow_mul,← pow_add,← pow_add,← add_assoc,mul_comm h] at he
  exact_mod_cast he

set_option maxHeartbeats 850000 in
theorem low (C : Control V) (hd : d ≤ 2^B)
    (hc : ∀ j, C.cap j ≤ 2^g*j^τ) (hj : j < 2^p) :
    (amount C d K (2^l) (2^h) (2^p) j:ℝ) ≤ (2:ℝ)^(B+3*l+K+g)*(j:ℝ)^τ := by
  have he : amount C d K (2^l) (2^h) (2^p) j ≤
      2^B*((2^l)^3*2^K*(2^g*j^τ)) := by
    rw [amount,if_pos hj]
    exact Nat.mul_le_mul hd ((min_le_right _ _).trans (Nat.mul_le_mul_left _ (hc j)))
  rw [← pow_mul,mul_comm l] at he
  simp only [← mul_assoc,← pow_add,← add_assoc] at he
  exact_mod_cast he

set_option maxHeartbeats 850000 in
theorem top {y s : ℕ} (ht : 10+p+6*y+5*s ≤ p*s) :
    800*2^p*(2^y)^6*32^s ≤ (2^p)^s := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by decide : 800 ≤ 2^10)))).trans ?_
  rw [show (32:ℕ) = 2^5 by decide,← pow_mul,← pow_mul,← pow_mul,
    ← pow_add,← pow_add,← pow_add,mul_comm y]
  exact Nat.pow_le_pow_right (by decide) ht

end BPSW.NumberCost
end

/- Adapted from BPSW.JointControl in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointControl

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointData BPSW.JointTail BPSW.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

set_option maxHeartbeats 850000 in
theorem control :
    ∃ C : HitTorsion.Control x.V, ∀ j, C.cap j ≤ 2^(fee o M*k o m)*j^(E o m+1) := by
  have he := (weights o u.smalls.hm).2.1
  have hv : x.V ≤ 2^((fee o M*k o m)*(2*(2*E o m))) := by
    rw [u.shape.V]
    apply Nat.pow_le_pow_right (by decide)
    change M*(k o m)^2 ≤ _
    have hh := congrArg (fun q => M*k o m*q) (exacts o m).2.1
    unfold fee
    linarith only [hh,Nat.zero_le (M*(k o m)^2)]
  exact ⟨NumberCost.control x.V (2*E o m) (fee o M*k o m) (E o m+1)
    (by positivity) hv (by omega),fun _ => le_rfl⟩

set_option maxHeartbeats 850000 in
theorem window :
    1000*Real.log (↑(2^Pbit o m:ℕ):ℝ) ≤ Real.log (↑(X s m+1:ℕ):ℝ) ∧
    100*Real.log 2 ≤ Real.log (↑(2^(64*rho o m):ℕ):ℝ)/3 ∧
    100*Real.log (↑(X s m+1:ℕ):ℝ) ≤ Real.log (↑(2^(64*rho o m):ℕ):ℝ) ∧
    23*Real.log ((2:ℝ)^win o m*(↑(2^(64*rho o m):ℕ):ℝ)) /
      (10*Real.log (↑(X s m+1:ℕ):ℝ))+1 ≤ (↑(X s m+1:ℕ):ℝ)^(1/200:ℝ) ∧
    (SieveDyadic.hi (v o m):ℝ)^4 ≤ 2^win o m*(↑(2^(64*rho o m):ℕ):ℝ) := by
  obtain ⟨hx,hp,_,_,hn⟩ := JointData.bounds o u
  obtain ⟨_,_,ht,hq,_⟩ := JointHeight.bounds o u.smalls.hm
  have hh : 2^(1000*Pbit o m) ≤ X s m+1 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans (Nat.le_succ _)
  have he : 2 ≤ X s m+1 := (Nat.le_self_pow (by omega : 1000*Pbit o m ≠ 0) _).trans hh
  have hr := u.more.hρ
  have hv := u.smalls.hv
  have hu := (exacts o m).1
  have hi := u.more.hB
  have hK : 2*k o m ≤ rho o m := by linarith only [hr,Nat.zero_le (o.C*k o m)]
  have hs : (X s m+1)^100 ≤ 2^(64*rho o m) := by
    refine (Nat.pow_le_pow_left hx _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨h1,h2,h3⟩ := NumberWindow.range hh (by omega) (by omega) hs
  refine ⟨h1,h2,h3,NumberWindow.cover he ?_,NumberWindow.big ?_⟩
  · have hm := u.smalls.tag
    have hl : 3*(win o m+64*rho o m)+1 ≤ (2^Pbit o m)^3 := by
      have ha : 2 ≤ 2^Pbit o m := Nat.le_self_pow (by omega) _
      have hb := Nat.pow_le_pow_left ha 2
      rw [pow_succ _ 2]
      have ht' : win o m+64*rho o m ≤ 2^Pbit o m := by omega
      nlinarith only [ht',ha,hb,Nat.mul_le_mul_right (2^Pbit o m) hb]
    exact (Nat.pow_le_pow_left hl _).trans (le_trans (by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by linarith only [Nat.zero_le (Pbit o m)])) hh)
  · have hs' : 2*v o m^7 ≤ v o m^8 := by
      rw [pow_succ' _ 7]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [SieveDyadic.bits,win]
    linarith only [hs',Nat.zero_le (amb o*v o m^8),Nat.zero_le (rho o m)]

end BPSW.JointControl
end

/- Adapted from BPSW.NumberPairs in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.NumberPairs

set_option maxHeartbeats 650000 in
theorem rpow_le (r : ℕ) :
    (↑((2 : ℕ)^(64*r)) : ℝ)^(-29/100 : ℝ) ≤ ((2 : ℝ)^(16*r))⁻¹ := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have hbase : 1 ≤ (2 : ℝ)^(64*r) := one_le_pow₀ (by norm_num)
  refine (Real.rpow_le_rpow_of_exponent_le hbase
    (show (-29/100 : ℝ) ≤ -((4 : ℝ)⁻¹) by norm_num)).trans_eq ?_
  have he : (2 : ℝ)^(64*r) = ((2 : ℝ)^(16*r))^4 := by
    rw [← pow_mul]
    congr 1
    omega
  have hc := Real.pow_rpow_inv_natCast (x := (2 : ℝ)^(16*r)) (n := 4)
    (by positivity) (by decide)
  norm_num only [Nat.cast_ofNat] at hc
  rw [Real.rpow_neg (by positivity), he, ← one_div (4 : ℝ), hc]

set_option maxHeartbeats 650000 in
private theorem first {r B y : ℕ} (hy : 64*r ≤ y) (hB : 4*B ≤ 2^r) :
    2^y * (B * (2 * (2^y / 2^(64*r) + 1))) ≤ ((2 : ℕ)^(y-7*r))^2 := by
  have he : (2 : ℕ)^y = 2^(64*r) * 2^(y-64*r) := by
    rw [← pow_add]
    congr 1
    omega
  have hq : (2 : ℕ)^y / 2^(64*r) = 2^(y-64*r) :=
    Nat.div_eq_of_eq_mul_left (by positivity) (by simpa only [mul_comm] using he)
  rw [hq]
  have hq₁ : 1 ≤ (2 : ℕ)^(y-64*r) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2^y * ((4*B) * 2^(y-64*r)) := by
      apply Nat.mul_le_mul_left
      calc
        _ ≤ B * (2 * (2^(y-64*r) + 2^(y-64*r))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hq₁ _))
        _ = _ := by ring
    _ ≤ 2^y * (2^r * 2^(y-64*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
    _ = 2^(y+(r+(y-64*r))) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 650000 in
private theorem second {r B w y : ℕ} (hy : 64*r ≤ y) (hw : w+1 ≤ 2^r) (hB : 4*B+2 ≤ r) :
    (↑(w+1 : ℕ) : ℝ) *
      (4^(B+B) * (2*(↑((2 : ℕ)^y) : ℝ))^2 *
        (↑((2 : ℕ)^(64*r)) : ℝ)^(-29/100 : ℝ)) ≤ ((2 : ℝ)^(y-7*r))^2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcost : (4 : ℝ)^(B+B) * (2*(2 : ℝ)^y)^2 = (2 : ℝ)^(4*B+2) * (2 : ℝ)^(y*2) := by
    have hfour : (4 : ℝ)^(B+B) = (2 : ℝ)^(4*B) := by
      rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul]
      congr 1
      omega
    rw [hfour, mul_pow, ← pow_mul, pow_add, mul_assoc]
  have hcoef : (↑(w+1 : ℕ) : ℝ) * ((2 : ℝ)^(4*B+2) * (2 : ℝ)^(y*2)) ≤
      (2 : ℝ)^(2*r+2*y) := by
    have hw' : (↑(w+1 : ℕ) : ℝ) ≤ (2 : ℝ)^r := by exact_mod_cast hw
    have hpow : (2 : ℝ)^(4*B+2) ≤ (2 : ℝ)^r := pow_le_pow_right₀ (by norm_num) hB
    calc
      _ ≤ (2 : ℝ)^r * ((2 : ℝ)^r * (2 : ℝ)^(y*2)) := by
        exact mul_le_mul hw' (mul_le_mul_of_nonneg_right hpow (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  calc
    _ = ((↑(w+1 : ℕ) : ℝ) * ((2 : ℝ)^(4*B+2) * (2 : ℝ)^(y*2))) *
        (↑((2 : ℕ)^(64*r)) : ℝ)^(-29/100 : ℝ) := by
      rw [hcost]
      ring
    _ ≤ (2 : ℝ)^(2*r+2*y) * ((2 : ℝ)^(16*r))⁻¹ :=
      mul_le_mul hcoef (rpow_le r) (by positivity) (by positivity)
    _ = _ := by
      rw [show 2*r+2*y = (y-7*r)*2 + 16*r by omega, pow_add, mul_assoc,
        mul_inv_cancel₀ (by positivity), mul_one, pow_mul]

set_option maxHeartbeats 650000 in
theorem bound {r B w y : ℕ} (hr : 1 ≤ r) (hy : 64*r ≤ y) (hw : w+1 ≤ 2^r)
    (hB : 4*B+2 ≤ r) (hB' : 4*B ≤ 2^r) :
    SieveMixBuild.pairs (2^y) B (2^(64*r)) w + 2 ≤ ((2 : ℝ)^(y-4*r))^2 := by
  let E : ℝ := ((2 : ℝ)^(y-7*r))^2
  have hfirst :
      (↑(2^y * (B * (2 * (2^y / 2^(64*r) + 1))) : ℕ) : ℝ) ≤ E := by
    dsimp [E]
    exact_mod_cast first hy hB'
  have hsecond := second hy hw hB
  have hsmall : (2 : ℝ) ≤ E := by
    dsimp [E]
    rw [← pow_mul]
    simpa only [pow_one] using (show (2 : ℝ)^1 ≤ (2 : ℝ)^((y-7*r)*2) from
      pow_le_pow_right₀ (by norm_num) (by omega))
  have hscale : (3 : ℝ) ≤ (2 : ℝ)^(6*r) := by
    exact (by norm_num : (3 : ℝ) ≤ (2 : ℝ)^2).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    _ ≤ E+E+E := by
      unfold SieveMixBuild.pairs
      exact add_le_add (add_le_add hfirst hsecond) hsmall
    _ = 3*E := by ring
    _ ≤ (2 : ℝ)^(6*r)*E := mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
    _ = _ := by
      dsimp [E]
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      omega

end BPSW.NumberPairs
end

/- Adapted from BPSW.NumberLoss in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.HitTorsion BPSW.NumberCost

namespace BPSW.NumberLoss

variable {d V K l h p g B u τ i s y a r w x D : ℕ}

set_option maxHeartbeats 850000 in
private theorem half {P Q z : ℕ} (hP : 1+p+P+z ≤ x)
    (hQ : 6+2*p+y+Q+5*u ≤ x+i*a) :
    (↑(2^p:ℕ):ℝ)*2^P*2^z +
      32*(↑(2^p:ℕ):ℝ)^2*(↑(2^y:ℕ):ℝ)*2^Q*32^u/(↑(2^i:ℕ):ℝ)^a ≤ (↑(2^x:ℕ):ℝ) := by
  push_cast
  have ha : (2:ℝ)*(2^p*2^P*2^z) ≤ 2^x := by
    rw [← pow_add,← pow_add,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : (2:ℝ)*(32*(2^p)^2*2^y*2^Q*32^u/(2^i)^a) ≤ 2^x := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),show (32:ℝ) = 2^5 by norm_num,
      ← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,
      ← pow_add,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [ha,hb]

set_option maxHeartbeats 850000 in
theorem price (C : Control V)
    (hd : d ≤ 2^D) (hc : ∀ j, C.cap j ≤ 2^g*j^τ)
    (hi : 5 ≤ i) (hp : i < p) (hs : s = 2*u+1) (hu : B+τ+a ≤ u)
    (hr : 1 ≤ r) (hy : 64*r ≤ y) (hw : w+1 ≤ 2^r) (hb : 4*B+2 ≤ r)
    (hb' : 4*B ≤ 2^r) (ht : 10+p+6*y+5*s ≤ p*s)
    (hH : 1+p+(D+3*h+K)+(y-4*r) ≤ x)
    (hL : 6+2*p+y+(D+3*l+K+g)+5*u ≤ x+i*a) :
    SieveMixBuild.price C d K (2^l) (2^h) (2^i) (2^p) s (2^y) B (2^(64*r)) w ≤
      (↑(2^x:ℕ):ℝ) := by
  refine le_trans ?_ (half hH hL)
  refine NumberMix.bound C ((show 32 = (2:ℕ)^5 by decide).le.trans
    (Nat.pow_le_pow_right (by decide) hi)) (Nat.pow_lt_pow_right (by decide) hp)
    hs hu (by positivity) (by positivity) (by positivity)
    (NumberPairs.bound hr hy hw hb hb') (top ht) (fun j _ => high C hd j)
    (fun _ _ hj => low C hd hc hj)

end BPSW.NumberLoss
end

/- Adapted from BPSW.NumberQuota in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveDyadic BPSW.HitTorsion BPSW.PrimeStage

namespace BPSW.NumberQuota

variable {v p u r h l K D g i t k c A x m B τ w : ℕ}

set_option maxHeartbeats 850000 in
theorem split (hs : 2*v+2*l+K+2 ≤ i*t/2) (ha : 2*K ≤ A*t)
    (hl : 5+2*p+D ≤ k) (hm : 2*u ≤ k)
    (hlo : 3*l+K+g+4*k ≤ i*t) (ht : 2*v^7+1 ≤ t)
    (hi : 5 ≤ i) (hh : 6*h ≤ r) (hd : 2*(p+D+K) ≤ r)
    (hr : i*t+2*v^7+1 ≤ 3*r) (hb : v^8 = 64*4410000*r) :
    2*v+2*l+(i/A+1)*K+2 ≤ i*t ∧
    1+p+(D+3*h+K)+(bits v-4*r) ≤ v^8-i*t ∧
    6+2*p+bits v+(D+3*l+K+g)+5*u ≤ v^8-i*t+i*(4*t) := by
  have he : 2*(i/A*K) ≤ i*t := by
    calc
      _ = i/A*(2*K) := by ring
      _ ≤ i/A*(A*t) := Nat.mul_le_mul_left _ ha
      _ ≤ i*t := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  rw [add_mul _ 1,one_mul,bits,show i*(4*t)=4*(i*t) by ring]
  have hi' : t ≤ i*t := Nat.le_mul_of_pos_left _ (by omega)
  omega

variable {X T Z U P H W j n : ℕ}

set_option maxHeartbeats 850000 in
theorem build (z : Scalars X T Z U P H W) (C : Control z.V)
    (hx : X ≤ 2^n) (hn : n ≤ v^8)
    (hD : D = 6+n*CutoffPaid.count z) (hp : 4*D ≤ v) (hv : v^30 ≤ 2^v)
    (hk : z.K ≤ v^9) (hz : v^30 ≤ Z) (hj : n*z.K ≤ bits v*j)
    (hb : v^8 = 64*4410000*r) (hw : w+1 ≤ 2^r)
    (hB : 4*B+2 ≤ r) (hc : ∀ j, C.cap j ≤ 2^g*j^τ)
    (hi : 5 ≤ i) (hpi : i < p) (hzu : z.s = 2*u+1)
    (hu : B+τ+4*t ≤ u) (hTop : 10+p+6*bits v+5*z.s ≤ p*z.s)
    (hs : 2*v+2*l+z.K+2 ≤ i*t/2) (ha : 2*z.K ≤ A*t)
    (hl : 5+2*p+D ≤ k) (hm : 2*u ≤ k)
    (hlo : 3*l+z.K+g+4*k ≤ i*t) (ht : 2*v^7+1 ≤ t)
    (hh : 6*h ≤ r) (hd : 2*(p+D+z.K) ≤ r)
    (hr : i*t+2*v^7+1 ≤ 3*r) :
    CleanNeeds.Bounds z v j (2^(64*r)) (2^l)
      (2^(v^8-i*t)+2^(v^8-i*t)) (2^(i/A+1)) ∧
    SieveMixBuild.price C (CleanNeeds.ceiling z) z.K (2^l) (2^h) (2^i) (2^p) z.s
      (SieveDyadic.hi v) B (2^(64*r)) w ≤ (↑(2^(v^8-i*t):ℕ):ℝ) := by
  obtain ⟨h1,h2,h3⟩ := split hs ha hl hm hlo ht hi hh hd hr hb
  subst D
  have hh' : 4*B ≤ 2^r := (show 4*B ≤ r by omega).trans (Nat.lt_two_pow_self (n := r)).le
  exact ⟨NumberUnits.bounds z hx hn hp hv hk hz hj (by omega) hb h1 hr,
    NumberLoss.price C (NumberUnits.ceiling z hx) hc hi hpi hzu hu (by omega)
      (by unfold bits; omega) hw hB hh' hTop h2 h3⟩

end BPSW.NumberQuota
end

/- Adapted from BPSW.JointQuota in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointQuota

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointData BPSW.JointTail BPSW.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

set_option maxHeartbeats 850000 in
theorem range :
    k o m ≤ rho o m ∧ 100*(bits s m+1) ≤ 64*rho o m ∧
    bits s m+1 ≤ v o m^8 ∧ x.K ≤ v o m^9 ∧
    (bits s m+1)*x.K ≤ SieveDyadic.bits (v o m)*amb o ∧
    v o m^30 ≤ Z s d m := by
  have hr : k o m ≤ rho o m :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2*(o.C+1) by positivity)).trans u.more.hρ
  have hh := u.more.hρ
  have hx := (JointData.bounds o u).2.2.2.2
  have hw := u.smalls.hw
  have hb := (exacts o m).1
  have hk : x.K = o.C*k o m := by rw [u.shape.K,o.order_eq]; rfl
  have he : x.K*(bits s m+1) = amb o*v o m^8 := by
    rw [hk]; exact (JointGrid.lengths o m).2.2
  refine ⟨hr,by linarith only [hh,hx,Nat.zero_le (o.C*k o m),Nat.zero_le (k o m)],
    by omega,?_,?_,?_⟩
  · rw [pow_succ' _ 8]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (he.le.trans (Nat.mul_le_mul_right _ u.more.hK))
  · rw [mul_comm _ x.K,he,mul_comm (amb o)]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · refine (Nat.pow_le_pow_left u.smalls.hv' 30).trans ?_
    rw [← pow_mul,W,← pow_mul,(JointAmp.place o m).2]
    exact Nat.pow_le_pow_right (by decide)
      (by linarith only [(JointAmp.place o m).1,Nat.zero_le (step s m)])

set_option maxHeartbeats 850000 in
theorem costs {i e : ℕ} (a : Entry o m i e) (hi : threshold o M ≤ i)
    (hv : 4*4410000 ≤ v o m) (C : HitTorsion.Control x.V)
    (hc : ∀ j, C.cap j ≤ 2^(fee o M*k o m)*j^(E o m+1)) :
    CleanNeeds.Bounds x (v o m) (amb o) (2^(64*rho o m)) (2^(base o M*k o m))
      (2^(v o m^8-i*order o m)+2^(v o m^8-i*order o m)) (2^(i/cutoff o+1)) ∧
    SieveMixBuild.price C (CleanNeeds.ceiling x) x.K (2^(base o M*k o m)) (2^(Hbit o m*k o m))
      (2^i) (2^Pbit o m) x.s (SieveDyadic.hi (v o m)) (4*4410000)
      (2^(64*rho o m)) (win o m) ≤ (↑(2^(v o m^8-i*order o m):ℕ):ℝ) := by
  have hm := u.smalls.hm
  obtain ⟨hr,_,hn,hk,hj,hz⟩ := range o u
  obtain ⟨hi',ha,hs,hlo⟩ := rate o hm hi u.more.hsize
  obtain ⟨_,_,_,hk',hzu,_⟩ := weights o hm
  obtain ⟨_,_,hw,hv',_,ht⟩ := JointGrowth.floor o hm
  have he : freq o m+1 ≤ k o m := (Nat.le_mul_of_pos_left _ o.hc).trans_eq hk'.symm
  have hK : x.K = o.C*k o m := by rw [u.shape.K,o.order_eq]; rfl
  have hp := u.smalls.hp
  have hpay := u.paid
  have ht' := Nat.le_self_pow (by decide : 7 ≠ 0) (v o m)
  have ho : order o m ≤ k o m := by unfold freq at he; omega
  have hsize : 5+2*Pbit o m+(6+(bits s m+1)*CutoffPaid.count x) ≤ k o m := by
    unfold freq at he; omega
  refine NumberQuota.build x C (JointData.bounds o u).1 hn rfl u.paid u.more.hv hk hz hj
    (exacts o m).1 u.more.hr u.more.hB hc hi' a.hp (u.shape.mix.trans hzu)
    ?_ ?_ (by rw [hK]; exact hs) (by rw [hK]; exact ha) hsize ?_
    (by rw [hK]; exact hlo) ht (JointHeight.high o m) ?_ ?_
  · unfold order at ht ⊢
    omega
  · have hh := JointHeight.top o hm u.smalls.hv
    have hh' := (exacts o m).1
    rw [u.shape.mix]
    unfold SieveDyadic.bits at hh ⊢
    omega
  · omega
  · rw [hK]
    linarith only [hsize,u.more.hρ,Nat.zero_le (Pbit o m)]
  · have := a.large
    linarith only [this,ht,ho,Nat.mul_le_mul_left i ho,Nat.zero_le (rho o m)]

end BPSW.JointQuota
end

/- Adapted from BPSW.JointTest in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointTest

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointData BPSW.JointTail BPSW.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

open BPSW.CutoffMenu

set_option maxHeartbeats 850000 in
theorem test {J : ℕ} (a : Menu J) (i : Fin J)
    (ht : threshold o M ≤ a.n i) (h : Entry o m (a.n i) (a.E i))
    (hv : 4*4410000 ≤ v o m) :
    Nonempty (CleanPackage.Test x a (cutoff o) (W s m) (v o m) (amb o) i) := by
  let l := JointPlan.make o u (a.n i)
  obtain ⟨C,hC⟩ := JointControl.control o u
  obtain ⟨hc,hl⟩ := JointQuota.costs o u h ht hv C hC
  obtain ⟨hb⟩ := LineCover.cover (JointBand.fit o u) C hC l rfl rfl
  obtain ⟨hm⟩ := JointCheck.build o u h l rfl (by rw [u.shape.top]; rfl)
    (by rw [u.shape.top]; rfl) rfl rfl
  obtain ⟨h1,h2,h3,h4,h5⟩ := JointControl.window o u
  exact ⟨⟨2^(64*rho o m),l,JointPlan.atIndex o u a i h,C,hb,hm,
    CleanNeeds.limit a (cutoff o) i,le_rfl,hc,win o m,
    Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h.hp,
    u.shape.top.symm.le,h1,h2,h3,h4,h5,hl⟩⟩

end BPSW.JointTest
end

/- Adapted from BPSW.JointClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointClosure

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)
open BPSW.JointData BPSW.JointItem

include o in
set_option maxHeartbeats 850000 in
theorem compatible : NumberTests.Compatible s d r := by
  refine ⟨cutoff o,?_,?_⟩
  · unfold cutoff
    linarith only [Nat.mul_pos o.hC o.hc]
  intro R M _ _
  refine ⟨F o,threshold o M,(positive o).2.1,?_⟩
  intro J a h
  refine ⟨amb o,?_⟩
  filter_upwards [JointData.eventual o R M,entries o a,eventually_ge_atTop (4*4410000)]
    with m hu he hm
  obtain ⟨_,_,hw,hv,_⟩ := JointGrowth.floor o (show 0 < m by omega)
  refine ⟨v o m,freq o m,k o m/50,2^Pbit o m,hw.trans hv,?_⟩
  exact fun x hx i => JointTest.test o (hu x hx) a i (h i) (he i) (hm.trans (hw.trans hv))

set_option maxHeartbeats 850000 in
theorem budget : NumberTests.Budget :=
  JointBase.enough fun _ _ _ a => compatible a

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : BoxClosure.PrimeMass) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  NumberTests.not_correct_ss h budget

end BPSW.JointClosure
end

/- Adapted from BPSW.MassClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MassData BPSW.MassTarget

namespace BPSW.MassClosure

set_option maxHeartbeats 850000 in
def Supply := ∀ᶠ s : ℕ in atTop, ∃ r p : ℕ, MassFee.Choice (K s) r p ∧
  ∃ᶠ m : ℕ in atTop, Correlation s r p m

set_option maxHeartbeats 850000 in
theorem prime_mass (h : Supply) : BoxClosure.PrimeMass := by
  refine ⟨1/368640,by norm_num,?_⟩
  filter_upwards [h,eventually_ge_atTop 100] with s hh hs
  obtain ⟨r,p,c,hf⟩ := hh
  exact reduction hs c hf

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Supply) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  JointClosure.not_correct_ss (prime_mass h)

end BPSW.MassClosure
end

/- Adapted from BPSW.SlotClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MassBox BPSW.MassRough BPSW.MassData BPSW.MassClass BPSW.SlotPrice BPSW.SlotSum

namespace BPSW.SlotClosure

open BPSW.SlotTail BPSW.MassRamp
set_option maxHeartbeats 850000 in
def TerminalBound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∃ n : ℕ, ∃ e : ℝ, denom s r p ≤ n ∧ ∀ᶠ m : ℕ in atTop, Terminal s r p n e m

set_option maxHeartbeats 850000 in
def ExchangeBound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ m : ℕ in atTop, Exchange s r p n e m

set_option maxHeartbeats 850000 in
theorem supply (ht : TerminalBound) (hx : ExchangeBound) : MassClosure.Supply := by
  filter_upwards [ht,hx,eventually_ge_atTop 100] with s h1 h2 hs
  have hh : 0 < s := by omega
  obtain ⟨r,p,c⟩ := MassFee.choose (K := K s) (by unfold K; exact Nat.mul_pos (Nat.mul_pos (by decide) hh) hh)
  obtain ⟨n,e,hn,he⟩ := h1 r p c
  refine ⟨r,p,c,?_⟩
  apply ((h2 r p c n e hn).and_eventually (he.and (SlotTail.eventual hs c hn e))).mono
  exact fun _ h => h.2.2 h.2.1 h.1

set_option maxHeartbeats 850000 in
theorem not_correct_ss (ht : TerminalBound) (hx : ExchangeBound) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MassClosure.not_correct_ss (supply ht hx)

end BPSW.SlotClosure
end

/- Adapted from BPSW.TerminalClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.TerminalClosure

set_option maxHeartbeats 850000 in
theorem terminal : SlotClosure.TerminalBound := by
  filter_upwards [eventually_ge_atTop 100] with s hs
  exact fun _ _ c => TerminalEstimate.terminal hs c

set_option maxHeartbeats 850000 in
theorem not_correct_ss (hx : SlotClosure.ExchangeBound) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  SlotClosure.not_correct_ss terminal hx

end BPSW.TerminalClosure
end

/- Adapted from BPSW.FreezeClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.FreezeClosure

open BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.FreezeExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ m : ℕ in atTop,
      FreezeExchange.compare s p (denom s r p) n e m ≤ center s m / 128

set_option maxHeartbeats 850000 in
theorem exchange (h : Bound) : SlotClosure.ExchangeBound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply ((h' r p c n e hn).and_eventually (FreezeExchange.eventual hs p e hr
    (hr.trans_le hn))).mono
  intro m hh
  unfold SlotTail.Exchange
  linarith only [hh.1,(abs_le.mp hh.2).2]

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  TerminalClosure.not_correct_ss (exchange h)

end BPSW.FreezeClosure
end

/- Adapted from BPSW.MarginClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.MarginClosure

open BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.MarginExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop, ∃ᶠ m : ℕ in atTop,
      kept s p (denom s r p) n e d m ≤ 3 * center s m / 512

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : FreezeClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  obtain ⟨d,h1,h2⟩ := ((h' r p c n e hn).and_eventually
    (MarginExchange.eventual hs p n e hr)).exists
  apply (h1.and_eventually h2).mono
  intro m hh
  linarith only [hh.1,(abs_le.mp hh.2).2]

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  FreezeClosure.not_correct_ss (reduce h)

end BPSW.MarginClosure
end

/- Adapted from BPSW.StairClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SlotRows BPSW.SlotIndex BPSW.TerminalMean BPSW.TerminalClip

namespace BPSW.StairClosure

open BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.StairExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop, ∃ᶠ m : ℕ in atTop,
      value s p (denom s r p) n e d m ≤ center s m / 256

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : MarginClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  apply (hd.1.and_eventually (StairExchange.eventual hs hd.2 p n e hr)).mono
  intro m hh
  linarith only [hh.1,(abs_le.mp hh.2).2]

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MarginClosure.not_correct_ss (reduce h)

end BPSW.StairClosure
end

/- Adapted from BPSW.MarkClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt BPSW.ShortCount

namespace BPSW.MarkClosure

open BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.MarkExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ∃ I P, Eligible s m J ε I P ∧
        value s p (denom s r p) n e d m I P ≤ center s m / 512

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : StairClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ⟩ := hd.1
  obtain ⟨ε,he,hu⟩ := MarkExchange.eventual hs hd.2 p n e hr J
  apply ((hJ ε he).and_eventually hu).mono
  intro m hh
  obtain ⟨I,P,hI,hv⟩ := hh.1
  linarith only [hv,(abs_le.mp (hh.2 I P hI)).2]

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  StairClosure.not_correct_ss (reduce h)

end BPSW.MarkClosure
end

/- Adapted from BPSW.TagClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagClosure

open BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.BandFamily BPSW.BoxDyadic BPSW.TagExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 4 ∣ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Square s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : MarkClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hf⟩ := hd.1
  exact TagExchange.reduce hs hd.2 hJ hf

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MarkClosure.not_correct_ss (reduce h)

end BPSW.TagClosure
end

/- Adapted from BPSW.PairClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter

namespace BPSW.PairClosure

open BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.BandFamily BPSW.BoxDyadic BPSW.PairExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 4 ∣ J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Target s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : TagClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,?_⟩
  apply (hf.and_eventually (PairExchange.eventual hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  TagClosure.not_correct_ss (reduce h)

end BPSW.PairClosure
end

/- Adapted from BPSW.ArcClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter

namespace BPSW.ArcClosure

open BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.BandFamily BPSW.BoxDyadic BPSW.ArcExchange

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 4 ∣ J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : PairClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (ArcExchange.eventual hs hd.2 J hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  PairClosure.not_correct_ss (reduce h)

end BPSW.ArcClosure
end

/- Adapted from BPSW.ArcConclusion in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcConclusion

open Filter BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.BandFamily BPSW.BoxDyadic BPSW.ArcTransfer

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 4 ∣ J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : ArcClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (ArcTransfer.eventual hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  ArcClosure.not_correct_ss (reduce h)

end BPSW.ArcConclusion
end

/- Adapted from BPSW.SignalClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SignalClosure

open Filter BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.BandFamily BPSW.BoxDyadic BPSW.SignalTransfer

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 4 ∣ J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : ArcConclusion.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (SignalTransfer.reduce hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  ArcConclusion.not_correct_ss (reduce h)

end BPSW.SignalClosure
end

/- Adapted from BPSW.GramClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramClosure

open Filter BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.BandFamily BPSW.BoxDyadic BPSW.GramTransfer

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 4 ∣ J ∧ 1 ≤ J ∧ ∃ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
        Input s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : SignalClosure.Bound := by
  filter_upwards [h,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  refine ⟨J,hJ,hpos,?_⟩
  apply (hf.and_eventually (GramTransfer.reduce hs hd.2 hpos hr p n e)).mono
  intro m hm I P hI
  exact hm.2 I P hI (hm.1 I P hI)

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  SignalClosure.not_correct_ss (reduce h)

end BPSW.GramClosure
end

/- Adapted from BPSW.SignedGoal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SignedGoal

open Filter BPSW.BandFamily BPSW.BoxDyadic BPSW.ArcTask BPSW.SlotCut
open BPSW.StairGrid BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.TagChoice

set_option maxHeartbeats 850000 in
def Slot : Prop := ∀ (s d : ℕ), 100 ≤ s → 8 ≤ d → ∀ᶠ m : ℕ in atTop,
  PageRoot.Good s m →
  let b := bits s m
  let w := W s m
  ∀ H A C : ℕ, 2^(b/d) ≤ H → H ≤ A → A < C → C ≤ 2*H → 2*H ≤ 2^b →
    SignedSlot.estimate b w H (Finset.Ioc A C) (ShiftTriangle.delta w (SlotPrice.C w))

set_option maxHeartbeats 850000 in
def Minor : Prop := ∀ᶠ s : ℕ in atTop,
  ∀ r p : ℕ, MassFee.Choice (K s) r p →
    ∀ n : ℕ, ∀ e : ℝ, denom s r p ≤ n → ∃ᶠ d : ℕ in atTop,
      ∃ J : ℕ, 4 ∣ J ∧ 1 ≤ J ∧ ∀ᶠ m : ℕ in atTop, PageRoot.Good s m →
        ∀ I P, Family J (bits s m) I P →
          SignalTransfer.allCells (fun b N Y _ _ => ArcTask.minor b N Y)
            s p (denom s r p) n e d m I P

set_option maxHeartbeats 850000 in
theorem reduce (hsig : Slot) (hmin : Minor) : GramClosure.Bound := by
  filter_upwards [hmin,eventually_ge_atTop 100] with s h' hs
  intro r p c n e hn
  apply ((h' r p c n e hn).and_eventually (eventually_ge_atTop 8)).mono
  intro d hd
  obtain ⟨J,hJ,hpos,hf⟩ := hd.1
  refine ⟨J,hJ,hpos,?_⟩
  have he := (hsig s d hs hd.2).and (hf.and ((PageWidth.eventual hs).and
    ((MarginScales.eventual hs hd.2).and
      ((StairExchange.grows hs).eventually (StairScale.eventual hd.2)))))
  apply ((PageRoot.frequent hs).and_eventually he).mono
  intro m hm I P hI i hi j hj y hy ha
  obtain ⟨hg,hs',hf',hw,hsc,ht⟩ := hm
  refine ⟨?_,hf' hg I P hI i hi j hj y hy ha⟩
  let b := bits s m
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  obtain ⟨_,_,hk,h1,h2⟩ := hsc
  obtain ⟨hq,_,_,_⟩ := ht h1 h2
  obtain ⟨hl,hac,hr,_,_,_,hx,hH,hV,_⟩ :=
    TagGeometry.bounds heven hk hq hi (Finset.mem_range.mp hj)
  have hv := (by positivity : 0 < (2:ℕ)^(b/d)).trans_le hV
  have hi' : 2^i ≤ 2^(b-1) := (Nat.le_mul_of_pos_right _ hv).trans hx
  have hb : 1 ≤ b := by omega
  have hh : 2*2^i ≤ (2:ℕ)^b := by
    refine (Nat.mul_le_mul_left 2 hi').trans_eq ?_
    rw [← pow_succ',Nat.sub_add_cancel hb]
  refine SignedSlot.reduce (by positivity) ?_ hw (hs' hg _ _ _ hH hl hac hr hh)
  intro u hu
  exact ((by positivity : (0:ℕ) < 2^i).trans_le hl).trans (Finset.mem_Ioc.mp hu).1

set_option maxHeartbeats 850000 in
theorem not_correct_ss (hsig : Slot) (hmin : Minor) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  GramClosure.not_correct_ss (reduce hsig hmin)

end BPSW.SignedGoal
end

/- Adapted from BPSW.BalanceSlot in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.BalanceSlot

open Filter DirichletCharacter BPSW.SlotCut BPSW.BoxDyadic BPSW.BalancePack BPSW.BalancePoly
open BPSW.TwistTarget BPSW.PerronTime

set_option maxHeartbeats 850000 in
theorem slot (hband : Band) : SignedGoal.Slot := by
  intro s d hs hd
  let D := 10000*d
  have hD : 1 ≤ D := by unfold D; omega
  have ht := StairExchange.grows hs
  filter_upwards [hband s D hs hD,ht.eventually (PerronScale.eventual hd),
    ht.eventually PerronTime.eventual,ht.eventually BalanceMass.eventual,
    BalanceScale.eventual hs hd] with m hc hscale htime hrad hsize
  intro hgood
  let b := bits s m
  let w := W s m
  let v := index s m
  obtain ⟨hb,hδ,hδ',hH⟩ := hscale
  have hd₀ : 0 ≤ TwistPrice.width D b := (by positivity : 0 ≤ 1/(b:ℝ)).trans hδ
  obtain ⟨r,hr,hw,hv,hfee,hlog,hlevel⟩ := hsize
  have hb₀ : v^4 ≤ b := (SlotCut.root s m _).mp le_rfl
  obtain ⟨a,ha,he⟩ := ShortSieve.uniform w (by omega) (PrimeMask.mask 1 w)
    (PrimeMask.prime 1 w) (fun _ hi => (PrimeMask.mem.mp hi).2.1) r hr
    PrimeModel.inv (fun _ hi => PrimeMask.limits hi)
  have h₁ : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    eq_one_iff_conductor_eq_one.mp rfl
  have hp := BalancePoly.poly a h₁ ha hw hv hb₀ rfl hd₀ hlog
  have hvb := (BalanceMoments.bounds a hv hb₀ rfl).1
  intro _ _ H A C hlow hha hac hch htop q hq hqb _ χ hχ k hk
  obtain ⟨hl,hh⟩ := hH H hlow
  obtain ⟨hwH,hm⟩ := hlevel H hlow
  have hA := BalancePoly.poly a hχ ha hw hv hb₀ rfl hd₀ hlog
  obtain ⟨hi,hsum⟩ := BalanceInput.input hb hδ hrad (nonneg a ha)
    hp (expands a _) hχ hA (expands a χ) (time b k)
  have he₀ : 0 ≤ ShortTail.fee r := by unfold ShortTail.fee; positivity
  have hdata := BalanceLocal.data a hb hw ha he he₀ hfee htop hvb hm hi hsum
  have hbox := BalanceStrip.box hb (hc hgood) hqb hχ hA hδ (htime k hk)
  exact PerronReplace.bound (g:=smooth a) (δ:=TwistPrice.width D b)
    (B:=fun z => BalanceStrip.series χ (BalancePoly.A a χ) (z-time b k*Complex.I))
    ⟨hdata,hbox,hb,Nat.zero_lt_of_lt hwH,htop,hδ,hδ',hl⟩ hh hwH hha hac hch

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Wide) (hm : SignedGoal.Minor) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  SignedGoal.not_correct_ss (slot (band h)) hm

end BPSW.BalanceSlot
end

/- Adapted from BPSW.WideGoal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.WideGoal

open Filter BPSW.WideLate BPSW.TwistPrice BPSW.TwistTarget
open BPSW.WideBlocks BPSW.WideDiff

set_option maxHeartbeats 850000 in
def Dyadic : Prop := ∀ D : ℕ, 1 ≤ D → ∀ᶠ b : ℕ in atTop,
  ∀ (q : ℕ) [NeZero q], q ≤ b^64 → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ z : ℂ, |z.re-1| ≤ 4*radius D b → |z.im|+3 ≤ (2:ℝ)^(2*b+3) →
    ∀ j : ℕ, start D b ≤ j → j ≤ 5*b → (2:ℝ)^j ≤ |z.im|^3 →
      ‖total χ z (2^j)‖ ≤ 5*(↑((2:ℕ)^j):ℝ)/(2:ℝ)^(u D b)

set_option maxHeartbeats 850000 in
private theorem final_price {b : ℕ} (hb : 64 ≤ b) :
    2*(b:ℝ)*Real.sqrt b + 1 + (b:ℝ)*Real.sqrt b + 16 ≤ (b:ℝ)^2 := by
  have hb' : (64:ℝ) ≤ b := by exact_mod_cast hb
  have hs : Real.sqrt b ≤ (b:ℝ)/8 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg b : (0:ℝ) ≤ b)]

set_option maxHeartbeats 850000 in
theorem wide (h : Dyadic) : Wide := by
  intro D hD
  filter_upwards [h D hD,WideLate.eventual hD] with b hdy ht
  obtain ⟨hb,hl,he,h5,hN,_,_,_,hr⟩ := ht
  obtain ⟨ha,hinit,hprice⟩ := WideFee.price hD hb hl he
  obtain ⟨h₁,h₂,hi,_,_⟩ := TwistPrice.size hD (by omega : 2 ≤ b) hl
  have hpos : 0 < radius D b := by unfold TwistPrice.scale at h₂; linarith
  intro q hq hq' χ hχ z hz hT hn
  have ht' : |z.im|+3 ≤ (2:ℝ)^(2*b+3) := by
    unfold height at hT
    rw [pow_add,pow_mul',show (2:ℝ)^3 = 8 by norm_num]
    have hu : 1 ≤ ((2:ℝ)^b)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    linarith
  obtain ⟨m,hm,hm',hcut,hbig⟩ :=
    WideCutoff.exists_index hb h5 (NeZero.pos q) hq' hN (abs_nonneg _) ht'
  have hu := WideBlocks.bound (χ:=χ) hb hm hm' hz hprice (fun j hj hj' =>
    hdy q hq' χ hχ z hz ht' j hj (by omega) ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      hj'.le).trans (hbig (hj.trans_lt hj'))))
  have hone : χ ≠ 1 ∨ z ≠ 1 := hn.imp_right fun h' h'' => by
    rw [h'',sub_self,norm_zero] at h'
    exact hpos.not_ge h'
  have hP (h' : χ = 1) := WideShort.pole hb hm hz hpos hr hi
    (hn.resolve_left (not_not.mpr h')) hinit hbig
  refine (WideTail.bound hχ (hz.trans hr) hone hcut (by positivity) hP).trans ?_
  have hi' := WideShort.initial χ hb ha hz hinit
  linarith only [hu,hi',final_price hb]

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Dyadic) (hm : SignedGoal.Minor) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  BalanceSlot.not_correct_ss (wide h) hm

end BPSW.WideGoal
end

