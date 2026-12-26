import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band26
import Mathlib.Data.Nat.Choose.Sum

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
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


/- Upstream section JointItem. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointItem

open FiveCycle.JointBase FiveCycle.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open FiveCycle.JointGrowth FiveCycle.CutoffMenu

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

end FiveCycle.JointItem
end

/- Upstream section JointPaid. -/
section
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase

namespace FiveCycle.JointPaid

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
        (2^JointGrid.Pbit o m) x → 4*(3+(bits s m+1)*CutoffPaid.count x) ≤ JointGrid.v o m := by
  let c := 1+4*2^s+48*s+width d
  filter_upwards [eventually_ge_atTop (4*(3+c)), eventually_ge_atTop 1] with m hc hm
  have hW := (JointGrowth.floor o hm).2.2.1
  let n := bits s m+1
  let w := W s m
  have hw : 0 < w := hm.trans hW
  have hlarge : 4*(3+c) ≤ w := hc.trans hW
  have h3 : 3 ≤ 3*(n*w^8) := Nat.le_mul_of_pos_right _
    (Nat.mul_pos (Nat.succ_pos _) (pow_pos hw _))
  have hr := (JointGrid.positive o).1
  intro M x hshape
  have hcount : CutoffPaid.count x ≤ c*w^8 := count_le hm o hshape
  change 4*(3+n*CutoffPaid.count x) ≤ _
  calc
    _ ≤ 4*(3+n*(c*w^8)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcount) _)
    _ ≤ 4*(3*(n*w^8)+n*(c*w^8)) := Nat.mul_le_mul_left _ (Nat.add_le_add h3 le_rfl)
    _ = n*((4*(3+c))*w^8) := by ring
    _ ≤ n*(w*w^8) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlarge)
    _ = n*w^9 := by rw [← pow_succ' w 8]
    _ ≤ n*w^100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw (by decide))
    _ ≤ _ := by
      change n*w^100 ≤ JointGrid.mulR o*n*w^100
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left n hr)

end FiveCycle.JointPaid
end

/- Upstream section JointAmp. -/
section
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase

namespace FiveCycle.JointAmp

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

end FiveCycle.JointAmp
end

/- Upstream section NumberUnits. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveDyadic FiveCycle.SieveRadix FiveCycle.SieveBridge FiveCycle.PrimeStage

namespace FiveCycle.NumberUnits

variable {X T Z A B H W v j d K l c u n r : ℕ}

set_option maxHeartbeats 850000 in
theorem ceiling (x : Scalars X T Z A B H W) (hx : X ≤ 2^n) :
    CleanNeeds.ceiling x ≤ 2^(3+n*CutoffPaid.count x) := by
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hx _)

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
    (ht : 4*(3+n*CutoffPaid.count x) ≤ v) (hv : v^30 ≤ 2^v)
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

end FiveCycle.NumberUnits
end

/- Upstream section JointData. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointData

open FiveCycle.JointBase FiveCycle.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open FiveCycle.JointTail FiveCycle.JointItem

set_option maxHeartbeats 850000 in
structure Ready (o : Base s d r) (R M : ℕ) (x : Numbers s d r m) : Prop where
  smalls : Basic o m
  more : Further o m
  shape : Shape (F o) R M (freq o m) (k o m/50) (2^Pbit o m) x
  paid : 4*(3+(bits s m+1)*CutoffPaid.count x) ≤ v o m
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

end FiveCycle.JointData
end

/- Upstream section NumberPlan. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveDyadic FiveCycle.CleanScale FiveCycle.PrimeStage

namespace FiveCycle.NumberPlan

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

end FiveCycle.NumberPlan
end

/- Upstream section NumberAt. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveDyadic FiveCycle.CleanScale FiveCycle.PrimeStage

namespace FiveCycle.NumberAt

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

open FiveCycle.NumberPlan FiveCycle.CutoffMenu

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

end FiveCycle.NumberAt
end

/- Upstream section NumberIndex. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveDyadic FiveCycle.CleanScale FiveCycle.PrimeStage FiveCycle.CutoffMenu

namespace FiveCycle.NumberIndex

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

end FiveCycle.NumberIndex
end

/- Upstream section JointPlan. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointPlan

open FiveCycle.JointBase FiveCycle.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open FiveCycle.JointData FiveCycle.JointTail FiveCycle.JointItem
variable {R M : ℕ} {x : Numbers s d r m} (u : Ready o R M x)
include u

open FiveCycle.CutoffMenu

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

end FiveCycle.JointPlan
end

/- Upstream section NumberWindow. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveDyadic

namespace FiveCycle.NumberWindow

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

end FiveCycle.NumberWindow
end

/- Upstream section LinePrice. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimeStage FiveCycle.CleanBand

namespace FiveCycle.LinePrice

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

end FiveCycle.LinePrice
end

/- Upstream section LineSlice. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimeStage FiveCycle.CleanBand

namespace FiveCycle.LineSlice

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

end FiveCycle.LineSlice
end

/- Upstream section LineSpace. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimeStage FiveCycle.CleanBand

namespace FiveCycle.LineSpace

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

end FiveCycle.LineSpace
end

/- Upstream section NumberBandCost. -/
section
namespace FiveCycle.NumberBandCost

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

end FiveCycle.NumberBandCost
end

/- Upstream section LineCover. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimeStage FiveCycle.CleanBand

namespace FiveCycle.LineCover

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

end FiveCycle.LineCover
end

/- Upstream section JointBand. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.NumberBase FiveCycle.NumberFloor FiveCycle.NumberScalars FiveCycle.NumberOuter

namespace FiveCycle.JointBand

open FiveCycle.JointBase FiveCycle.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open FiveCycle.JointData FiveCycle.JointTail FiveCycle.JointItem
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

end FiveCycle.JointBand
end

/- Upstream section NumberMaster. -/
section
open scoped BigOperators

namespace FiveCycle.NumberMaster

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

end FiveCycle.NumberMaster
end

/- Upstream section NumberMasterGap. -/
section
namespace FiveCycle.NumberMasterGap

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

end FiveCycle.NumberMasterGap
end

/- Upstream section NumberRoom. -/
section
namespace FiveCycle.NumberRoom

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

end FiveCycle.NumberRoom
end

/- Upstream section NumberCheck. -/
section
namespace FiveCycle.NumberCheck

open FiveCycle.PrimeStage FiveCycle.SieveDyadic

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

end FiveCycle.NumberCheck
end
