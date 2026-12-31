import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Level
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Progression
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Uniform
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Folding
-- SPDX-License-Identifier: Apache-2.0

/-! ### ScaleFrame -/

/-! Scaling the five-variable ABL test. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical ContDiff

variable {a : ℤ} {k u v d n : ℕ} {C D N R S : ℝ}
variable {W : ℕ → ℝ} {g : Weight}

def Params.box (e : Params C D N R S a k) : WattSum.Box :=
  ⟨R,S,(a.natAbs:ℝ),N,C,D,e.hr,e.hs,e.basic.2.2.2.2.2.1,e.hn,e.hc,e.hd⟩

lemma Params.boxN (e : Params C D N R S a k) : e.box.N = (a.natAbs:ℝ)*N := rfl

lemma Params.boxX (e : Params C D N R S a 1) : e.box.X = scale C D N R S a 1 := by
  unfold WattSum.Box.X box scale
  simp only [Nat.cast_one]
  ring

lemma mul_chain {f : ℝ → ℂ} (hc : 0 < C)
    (hd : ∀ i, Differentiable ℝ (iteratedDeriv i f))
    (hb : ∀ i y, ‖iteratedDeriv i f y‖ ≤ W i * C^(-(i:ℝ))) :
    (∀ i, Differentiable ℝ (iteratedDeriv i (fun z => f (C*z)))) ∧
    (∀ i z, ‖iteratedDeriv i (fun z => f (C*z)) z‖ ≤ W i) := by
  have h : ContDiff ℝ ∞ f := contDiff_of_differentiable_iteratedDeriv fun j _ => hd j
  have h' := h.comp (show ContDiff ℝ ∞ (fun x : ℝ => C*x) from contDiff_const.mul contDiff_id)
  refine ⟨?_,fun i z => ?_⟩
  · intro i
    rw [iteratedDeriv_comp_const_smul (h.of_le (by simp))]
    exact ((hd i).comp (differentiable_const C |>.mul differentiable_id)).const_smul _
  rw [iteratedDeriv_comp_const_smul (h.of_le (by simp)),norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hb i (C*z)) (by positivity)).trans_eq ?_
  rw [Real.rpow_neg hc.le,Real.rpow_natCast]
  field_simp

lemma Smooth.d_norm (hg : Smooth C D N R S W g) (hd : 0 < D) (c n r s : ℝ) :
    (∀ j, Differentiable ℝ (iteratedDeriv j (fun y => g c (D*y) n r s))) ∧
    (∀ j y, ‖iteratedDeriv j (fun y => g c (D*y) n r s) y‖ ≤ W j) := by
  refine mul_chain (f:=fun d => g c d n r s) hd (fun i => ?_) (fun i y => ?_)
  · simpa using hg.2.2.2.1 i 0 0 0 c n r s
  · simpa using (hg.2.2.2.2.2 0 i 0 0 0).2 c y n r s

lemma Smooth.c_norm (hg : Smooth C D N R S W g) (hc : 0 < C) (d n r s : ℝ) :
    (∀ j, Differentiable ℝ (iteratedDeriv j (fun z => g (C*z) d n r s))) ∧
    (∀ j z, ‖iteratedDeriv j (fun z => g (C*z) d n r s) z‖ ≤ W j) := by
  refine mul_chain (f:=fun c => g c d n r s) hc (fun i => ?_) (fun i z => ?_)
  · simpa using hg.2.2.2.2.1 i 0 0 0 0 d n r s
  · simpa using (hg.2.2.2.2.2 i 0 0 0 0).2 z d n r s

def Params.frame (e : Params C D N R S a k) (hb : OnBox C D N R S g)
    (hg : Smooth C D N R S W g) : WattSum.Frame W where
  sign := Int.sign a
  hs := (lt_or_gt_of_ne e.ha).elim (fun h => .inr (Int.sign_eq_neg_one_of_neg h))
    (fun h => .inl (Int.sign_eq_one_of_pos h))
  test r s x y z := g (C*z) (D*y) (N*x) r s
  ht := by
    intro r s x y z h
    apply hb
    obtain ⟨hc,hd,_⟩ := e.basic
    rcases h with h|h|h|h
    · right; right; left; nlinarith only [hd,h]
    · right; right; right; left; nlinarith only [hd,h]
    · left; nlinarith only [hc,h]
    · right; left; nlinarith only [hc,h]
  dy r s j x z := (hg.d_norm e.basic.2.1 _ _ _ _).1 j
  byy r s j x y z := (hg.d_norm e.basic.2.1 _ _ _ _).2 j y
  dz r s j x y := (hg.c_norm e.basic.1 _ _ _ _).1 j
  bzz r s j x y z := (hg.c_norm e.basic.1 _ _ _ _).2 j z

lemma Params.frame_applied (e : Params C D N R S a k) (hb : OnBox C D N R S g)
    (hg : Smooth C D N R S W g) (c d n r s : ℝ) :
    e.box.flatTestFn (e.frame hb hg) c d n r s = g c d (n/a.natAbs) ⌊r⌋₊ ⌊s⌋₊ := by
  change g (C*(c/C)) (D*(d/D)) (N*(n/((a.natAbs:ℝ)*N))) ⌊r⌋₊ ⌊s⌋₊ = _
  obtain ⟨hc,hd,hn,_,_,ha,_⟩ := e.basic
  rw [mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hd.ne']
  have ha' : 0 < (a.natAbs:ℝ) := by linarith
  congr 1
  field_simp

end MovingKloosterman
end

/-! ### ShiftTrial -/

/-! Normalize a progression test separately in each real variable. -/

noncomputable section
namespace MovingKloosterman
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

section Shades

variable {a : ℤ} {k : ℕ} {C D N R S : ℝ} {g : Weight} {W : ℕ → ℝ}

def RegularLine (W : ℕ → ℝ) (f : ℝ → ℂ) :=
  (∀ j, Differentiable ℝ (iteratedDeriv j f)) ∧
  ∀ j x, ‖iteratedDeriv j f x‖ ≤ W j

structure Separate (C D : ℝ) (W : ℕ → ℝ) (g : Weight) : Prop where
  c_norm : 0 < C → ∀ d n r s, RegularLine W (fun x => g (C*x) d n r s)
  d_norm : 0 < D → ∀ c n r s, RegularLine W (fun y => g c (D*y) n r s)

lemma Smooth.separate (hg : Smooth C D N R S W g) : Separate C D W g :=
  ⟨hg.c_norm,hg.d_norm⟩

def Params.sheet (e : Params C D N R S a k) (hb : OnBox C D N R S g)
    (hg : Separate C D W g) : WattSum.Frame W where
  sign := Int.sign a
  hs := (lt_or_gt_of_ne e.ha).elim (fun h => .inr (Int.sign_eq_neg_one_of_neg h))
    (fun h => .inl (Int.sign_eq_one_of_pos h))
  test r s x y z := g (C*z) (D*y) (N*x) r s
  ht := by
    intro r s x y z h
    apply hb
    obtain ⟨hc,hd,_⟩ := e.basic
    rcases h with h|h|h|h
    · right; right; left; nlinarith only [hd,h]
    · right; right; right; left; nlinarith only [hd,h]
    · left; nlinarith only [hc,h]
    · right; left; nlinarith only [hc,h]
  dy r s j x z := (hg.d_norm e.basic.2.1 _ _ _ _).1 j
  byy r s j x y z := (hg.d_norm e.basic.2.1 _ _ _ _).2 j y
  dz r s j x y := (hg.c_norm e.basic.1 _ _ _ _).1 j
  bzz r s j x y z := (hg.c_norm e.basic.1 _ _ _ _).2 j z

end Shades

structure Trial where
  C : ℝ
  D : ℝ
  N : ℝ
  R : ℝ
  S : ℝ
  a : ℤ
  k : ℕ
  u : ℕ
  v : ℕ
  W : ℕ → ℝ
  g : Weight
  e : Params C D N R S a k
  hw : ∀ j, 0 < W j
  hb : OnBox C D N R S g
  hg : Separate C D W g

namespace Trial
variable (p : Trial) {n r s c : ℕ} {η T : ℝ}

instance : NeZero p.k := ⟨Nat.ne_of_gt p.e.hk⟩
lemma cp : 0 < p.C := p.e.basic.1
lemma dp : 0 < p.D := p.e.basic.2.1
lemma np : 0 < p.N := p.e.basic.2.2.1
lemma rp : 0 < p.R := p.e.basic.2.2.2.1
lemma sp : 0 < p.S := p.e.basic.2.2.2.2.1
lemma kp : 1 ≤ (p.k:ℝ) := p.e.basic.2.2.2.2.2.2
lemma kpos : 0 < (p.k:ℝ) := zero_lt_one.trans_le p.kp

def box : WattSum.Box :=
  ⟨p.R,p.k*p.S,p.a.natAbs,p.N,p.C,p.D,p.e.hr,
    one_le_mul_of_one_le_of_one_le p.kp p.e.hs,p.e.basic.2.2.2.2.2.1,p.e.hn,p.e.hc,p.e.hd⟩

lemma box_X : p.box.X = scale p.C p.D p.N p.R p.S p.a p.k := by
  unfold box WattSum.Box.X scale
  ring

def y (s : ℕ) : ZMod p.k := ((s:ZMod p.k)*p.u)⁻¹*p.v

lemma y_eq (hc : c ∈ active p.k p.u p.C) (hk : p.k.Coprime (s*c)) :
    (↑(s*c:ℕ):ZMod p.k)*p.y s=p.v := by
  have he : (↑(s*c:ℕ):ZMod p.k)=(s:ZMod p.k)*p.u := by
    rw [Nat.cast_mul,(ZMod.natCast_eq_natCast_iff _ _ _).mpr (show c ≡ p.u [MOD p.k] from
      (mem_filter.mp (mem_filter.mp hc).1).2)]
  rw [y,←he,←mul_assoc,ZMod.coe_mul_inv_eq_one _ hk.symm,one_mul]

def test (n r s c : ℕ) := (p.e.sheet p.hb p.hg).slice r s (n/p.N) (c/p.C)

lemma test_val (n r s c : ℕ) (z : ℝ) : p.test n r s c z = p.g c (p.D*z) n r s := by
  change p.g (p.C*(c/p.C)) (p.D*z) (p.N*(n/p.N)) r s = _
  rw [mul_div_cancel₀ _ p.cp.ne',mul_div_cancel₀ _ p.np.ne']

lemma test_supp (n r s c : ℕ) (z : ℝ) (hz : z ∉ Set.Icc (1/2:ℝ) (5/2)) :
    p.test n r s c z = 0 :=
  (p.e.sheet p.hb p.hg).d_supp r s (n/p.N) (c/p.C) z hz

lemma test_zero (n r s c : ℕ) (z : ℝ) (hz : 2 < z) : p.test n r s c z = 0 := by
  rw [test_val]
  apply p.hb
  right; right; right; left
  linarith only [mul_lt_mul_of_pos_left hz p.dp]

def atom (n r s c : ℕ) (j : ℤ) :=
  term p.D (s*c) r (p.y s) (p.a*n) (p.test n r s c) j

def col (j : ℤ) : Coef :=
  fun n r s => ∑ c ∈ active p.k p.u p.C, p.atom n r s c j

def original := kernel p.C p.D p.a p.k p.u p.v p.g

lemma col_sum (n r s : ℕ) : Summable (fun j => p.col j n r s) :=
  summable_sum fun _ _ => term_sum p.dp _ _ _ _ _

theorem total (n r : ℕ) (hs : s ∈ band p.S) :
    HasSum (fun j => p.col j n r s) (p.original n r s) := by
  suffices hh : (∑' j : ℤ, p.col j n r s) = p.original n r s by
    rw [←hh]
    exact (p.col_sum n r s).hasSum
  unfold col original atom
  rw [Summable.tsum_finsetSum (fun c _ => term_sum p.dp (s*c) r (p.y s) (p.a*n)
    (p.test n r s c)),kernel_active p.hb]
  refine sum_congr rfl fun c hc => ?_
  have hm := Nat.mul_pos (mem_Icc.mp (band_sub _ hs)).1 (mem_Icc.mp (active_sub _ _ _ hc)).1
  let : NeZero (s*c) := ⟨hm.ne'⟩
  rw [←poisson p.dp (p.y_eq hc) r (p.a*n) (p.test n r s c) (p.test_supp n r s c) (p.test_zero n r s c)]
  simp only [test_val,mul_div_cancel₀ _ p.dp.ne']

end Trial
end MovingKloosterman
end

/-! ### ShiftShape -/

/-! Uniform regularity and size of the rescaled progression amplitudes. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum
variable {m : ℕ} {z : ℝ} {σ : ℤ}

def smoothCost (W : ℕ → ℝ) := W 0 + W 1 + W 2
lemma smoothPos : 0 < smoothCost p.W := add_pos (add_pos (p.hw 0) (p.hw 1)) (p.hw 2)

def amplitude (r s n : ℕ) (z x : ℝ) := p.g (p.C*x) (p.D*z) n r s

lemma amp_x (r s n : ℕ) (z : ℝ) :
    Continuous (p.amplitude r s n z) := by
  unfold amplitude
  simpa [amplitude] using ((p.hg.c_norm p.cp (p.D*z) n r s).1 0).continuous

lemma amp_z (r s n : ℕ) (x : ℝ) :
    Continuous (fun z => p.amplitude r s n z x) := by
  simpa [amplitude] using ((p.hg.d_norm p.dp (p.C*x) n r s).1 0).continuous

lemma amp_twice (r s n : ℕ) (z : ℝ) :
    MovingPlane.Sep.Twice (p.amplitude r s n z) (smoothCost p.W) := by
  have he (j : ℕ) : Differentiable ℝ (iteratedDeriv j (p.amplitude r s n z)) :=
    (p.hg.c_norm p.cp (p.D*z) n r s).1 j
  have hb (j : ℕ) (x : ℝ) : ‖iteratedDeriv j (p.amplitude r s n z) x‖ ≤ p.W j :=
    (p.hg.c_norm p.cp (p.D*z) n r s).2 j x
  have h₀ := p.hw 0
  have h₁ := p.hw 1
  have h₂ := p.hw 2
  refine MovingPlane.Sep.twice_of_deriv (h:=iteratedDeriv 1 (p.amplitude r s n z))
    (k:=iteratedDeriv 2 (p.amplitude r s n z)) p.smoothPos.le (fun x _ => ?_)
    (fun x _ => ?_) (fun x _ => ?_) (fun x _ => ?_) (fun x _ => ?_)
  · simpa only [iteratedDeriv_zero] using (hb 0 x).trans
      (show p.W 0 ≤ smoothCost p.W by unfold smoothCost; linarith)
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (he 0 x).hasDerivAt
  · exact (hb 1 x).trans (by unfold smoothCost; linarith)
  · rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ (n:=1)]
    exact (he 1 x).hasDerivAt
  exact (hb 2 x).trans (by unfold smoothCost; linarith)

lemma amp_supp (r s n : ℕ) (z x : ℝ) (hx : x ∉ Set.Icc (1:ℝ) 2) :
    p.amplitude r s n z x = 0 := by
  apply p.hb
  by_cases h : 1 ≤ x
  · have ht := lt_of_not_ge (fun he => hx ⟨h,he⟩)
    right; left
    linarith only [mul_lt_mul_of_pos_left ht p.cp]
  left
  exact mul_le_of_le_one_right p.cp.le (le_of_not_ge h)

def phase (s : ℕ) (j : ℤ) (z : ℝ) := -((j:ℝ)*(p.D/p.k)/(s*p.C))*z

lemma phase_le (hs : s ∈ band p.S) (hz : z ∈ ys) (hσ : |σ| = 1)
    (hm : m ∈ small (p.box.window η)) :
    |p.phase s (σ*m) z| ≤ 15*p.box.X^η := by
  have h₁ := p.kpos
  have h₂ := p.cp
  have h₃ := p.dp
  have h₄ := p.sp
  have h₅ := (band_range p.sp hs).1
  have h₆ := p.box.xp
  have h₇ := h₄.trans h₅
  have hm' := (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans (Nat.floor_le (p.box.window_pos η).le)
  rw [phase,abs_mul,abs_neg,abs_div,abs_mul,abs_of_pos (div_pos h₃ h₁),
    abs_of_pos (mul_pos h₇ h₂),Int.cast_mul,Int.cast_natCast,abs_mul,←Int.cast_abs,hσ,
    Int.cast_one,one_mul,abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hz.1)]
  calc
    _ ≤ p.box.window η*(p.D/p.k)/(p.S*p.C)*(5/2) := by
      have hz' : 0 ≤ z := (by norm_num : (0:ℝ) ≤ 1/2).trans hz.1
      have hh := hz.2
      have hw := p.box.window_pos η
      gcongr
    _ = _ := by
      change 6*(p.k*p.S*p.C/p.D)*p.box.X^η*(p.D/p.k)/(p.S*p.C)*(5/2) = _
      field_simp
      ring

end MovingKloosterman.Trial
end

/-! ### ShiftZero -/

/-! The Ramanujan term on every progression. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

lemma mass_bound (b : Coef) (hd : d ∈ partA p.N p.a.natAbs) :
    mass p.N p.R p.S p.a.natAbs d b ≤ energy p.N p.R p.S b := by
  rw [mass_sum p.np p.a.natAbs]
  exact single_le_sum (f:=fun l => mass p.N p.R p.S p.a.natAbs l b)
    (fun _ _ => mass_nn) hd

lemma tau_bound (ht : Allowance (4*p.box.X) T) (hn : n ∈ small p.N) :
    1 ≤ (p.a*n:ℤ).natAbs ∧ tau (p.a*n:ℤ).natAbs ≤ T := by
  obtain ⟨h,h'⟩ := p.e.numerator hn
  rw [p.box_X] at ht
  have h₁ : 1 ≤ (p.a*n:ℤ).natAbs := Int.natAbs_pos.mpr h
  exact ⟨h₁,ht.divisors _ h₁ h'⟩

lemma zero_each (ht : Allowance (4*p.box.X) T)
    (hn : n ∈ small p.N) (hs : s ∈ band p.S) (hc : c ∈ active p.k p.u p.C) (r : ℕ) :
    ‖p.atom n r s c 0‖ ≤ (p.D/(p.S*p.C) * (2*p.W 0*(T*gfac (p.a*n:ℤ).natAbs s))) *
      gfac (p.a*n:ℤ).natAbs c := by
  have h₁ := p.sp
  have h₂ := p.dp
  have h₃ := p.cp
  have h₄ := p.hw 0
  have h₅ := ht.pos
  have h₆ := p.kpos
  have hsc := (sc_range p.cp p.sp hs hc).1
  have hm := (show 0 < p.S*p.C by positivity).trans_le hsc
  have hns := gcd_nn (p.a*n:ℤ).natAbs s
  have hnc := gcd_nn (p.a*n:ℤ).natAbs c
  let : NeZero (s*c) := ⟨(Nat.cast_pos.mp hm).ne'⟩
  by_cases hr : (p.k*r).Coprime (s*c)
  · have h := WattSum.ram_gcd hr (p.e.numerator hn).1
    obtain ⟨hA,hτ⟩ := p.tau_bound ht hn
    have hh := h.trans (mul_le_mul hτ (gcd_prod hA s c) (gcd_nn ..) ht.pos.le)
    rw [atom,term,spin_zero,one_mul,WattSum.harmonic_of_coprime hr,Int.cast_zero,Int.cast_zero,
      norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have he : p.D/p.k/(↑(s*c:ℕ):ℝ) ≤ p.D/(p.S*p.C) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hsc).trans
      (div_le_div_of_nonneg_right (div_le_self h₂.le p.kp) (by positivity))
    refine (mul_le_mul he (mul_le_mul
      ((p.e.sheet p.hb p.hg).hat_bound r s (n/p.N) (c/p.C) _) hh
      (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    ring
  · rw [atom,term_zero hr,norm_zero]
    positivity

lemma zero_column (ht : Allowance (4*p.box.X) T)
    (hn : n ∈ small p.N) (hs : s ∈ band p.S) (r : ℕ) :
    ‖p.col 0 n r s‖ ≤ (4*p.W 0*T^2*p.D/p.S)*gfac (p.a*n:ℤ).natAbs s := by
  have h₁ := p.sp
  have h₂ := p.dp
  have h₃ := p.cp
  have h₄ := p.hw 0
  have h₅ := ht.pos
  have hns := gcd_nn (p.a*n:ℤ).natAbs s
  rw [col]
  refine (norm_sum_le ..).trans ((sum_le_sum fun c hc => p.zero_each ht hn hs hc r).trans ?_)
  rw [←mul_sum]
  obtain ⟨hA,hτ⟩ := p.tau_bound ht hn
  refine (mul_le_mul_of_nonneg_left
    (gcd_sum hA hτ h₃.le (active_sub ..)) (by positivity)).trans_eq ?_
  field_simp
  ring

lemma zero_row (ht : Allowance (4*p.box.X) T) (hn : n ∈ small p.N) (r : ℕ) :
    ∑ s ∈ band p.S, ‖p.col 0 n r s‖^2 ≤ 64*(p.W 0)^2*T^5*p.D^2 := by
  obtain ⟨hA,hτ⟩ := p.tau_bound ht hn
  have h := gcd_sq_sum hA hτ p.sp.le (band_sub p.S)
  have h₁ := p.sp
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h
    (sq_nonneg (4*p.W 0*T^2*p.D/p.S))).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (p.zero_column ht hn hs r) 2
  · field_simp
    ring

theorem zero_energy (ht : Allowance (4*p.box.X) T) :
    energy p.N p.R p.S (p.col 0) ≤ 128*(p.W 0)^2*T^5*(p.D^2*p.N*p.R) := by
  have hr := p.rp
  have ht' := ht.pos
  have hp : 0 ≤ 64*(p.W 0)^2*T^5*p.D^2 := by positivity
  refine (upper_sum (range_card p.np.le (Subset.rfl : small p.N ⊆ Icc 1 ⌊p.N⌋₊))
    (mul_nonneg (by positivity : 0 ≤ 2*p.R) hp) (fun _ hnn =>
      upper_sum (range_card (by positivity) (band_sub p.R)) hp
        (fun r _ => p.zero_row ht hnn r))).trans_eq ?_
  ring

end MovingKloosterman.Trial
end

/-! ### ShiftTail -/

/-! The dual progression can be cut off with an error bounded by the diagonal. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum
variable {j : ℤ}

lemma cut_atom (hη : 0 < η) (hj : p.box.window η < |(j:ℝ)|)
    (hs : s ∈ band p.S) (hc : c ∈ active p.k p.u p.C) (n r : ℕ) :
    ‖p.atom n r s c j‖ * (p.box.X^2 * (j:ℝ)^2) ≤
    36 * decayCost p.W (cutoffPower η + 2) := by
  let q := s*c
  let m := p.k*q
  have h₁ := p.dp
  have h₂ := p.box.xp
  have h₃ := p.kpos
  have hq := sc_range p.cp p.sp hs hc
  have hpq : 0 < (q:ℝ) := (mul_pos p.sp p.cp).trans_le hq.1
  have hp : 0 < (m:ℝ) := by rw [show m = p.k*q from rfl,Nat.cast_mul]; positivity
  have hsc : (m:ℝ) ≤ 6*(p.box.S*p.box.C) := by
    change (↑(p.k*q:ℕ):ℝ) ≤ 6*(p.k*p.S*p.C)
    rw [Nat.cast_mul]
    have := mul_pos p.sp p.cp
    linarith only [mul_le_mul_of_nonneg_left hq.2 h₃.le, mul_pos h₃ this]
  let f := p.test n r s c
  let u := (j:ℝ)*p.D/m
  let t := cutoffPower η
  have hz := p.box.cutoff_scale hη hj (Nat.cast_pos.mp hp) hsc
  have hh : |u|^(t+2) * ‖𝓕 (f:ℝ → ℂ) u‖ ≤ decayCost p.W (t+2) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans
      ((p.e.sheet p.hb p.hg).hat_decay r s (n/p.N) (c/p.C) (t+2) u)
  have hml : (m:ℝ)^2 ≤ 36*p.box.X^2*p.D := by
    have hl := hsc.trans (mul_le_mul_of_nonneg_left p.box.sc_le_X (by norm_num))
    refine (pow_le_pow_left₀ hp.le hl 2).trans ?_
    rw [mul_pow,show (6:ℝ)^2 = 36 by norm_num]
    exact le_mul_of_one_le_right (by positivity) p.e.hd
  have hgeom : p.D * (p.box.X^2*(j:ℝ)^2) ≤ 36 * (p.box.X^4 * |u|^2) := by
    rw [sq_abs]
    unfold u
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hml (sq_nonneg (j:ℝ))]
  have he : (j:ℝ)*(p.D/p.k)/q=u := by unfold u m; rw [Nat.cast_mul p.k q]; ring
  have ht : ‖p.atom n r s c j‖ ≤ p.D * ‖𝓕 (f:ℝ → ℂ) u‖ := by
    rw [atom,term,norm_mul,spin_norm,one_mul]
    refine (harmonic_bound (div_pos h₁ h₃) q (p.k*r) (p.a*n) f j).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right (div_le_self h₁.le p.kp) (norm_nonneg _)
  calc
    _ ≤ (p.D * ‖𝓕 (f:ℝ → ℂ) u‖) * (p.box.X^2 * (j:ℝ)^2) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = p.D * (p.box.X^2*(j:ℝ)^2) * ‖𝓕 (f:ℝ → ℂ) u‖ := by ring
    _ ≤ 36 * (|u|^t * |u|^2) * ‖𝓕 (f:ℝ → ℂ) u‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact hgeom.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hz (sq_nonneg _)) (by norm_num))
    _ ≤ 36 * decayCost p.W (t+2) := by
      rw [←pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by norm_num)

lemma cut_col (hη : 0 < η) (hj : p.box.window η < |(j:ℝ)|)
    (hs : s ∈ band p.S) (n r : ℕ) :
    ‖p.col j n r s‖ ≤ (72 * decayCost p.W (cutoffPower η + 2)/p.S) * (1/(j:ℝ)^2) := by
  have hx := p.box.xp
  have hd := decay_pos p.hw (cutoffPower η + 2)
  have hj' : 0 < (j:ℝ)^2 := sq_pos_of_ne_zero (abs_pos.mp ((p.box.window_pos η).trans hj))
  have h₁ := p.sp
  have h₂ := p.cp
  have hy : p.S*p.C ≤ p.box.X^2 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h₁.le p.kp) h₂.le).trans
      (p.box.sc_le_X.trans (le_self_pow₀ p.box.hX (by decide : (2:ℕ) ≠ 0)))
  apply le_of_mul_le_mul_right _ (show 0 < p.box.X^2*(j:ℝ)^2 by positivity)
  refine (scaled_sum (by positivity)
    (range_card (by positivity) (active_sub p.k p.u p.C)) (by positivity)
    (fun _ hc => p.cut_atom hη hj hs hc n r)).trans ?_
  have hjn := (sq_pos_iff.mp hj')
  field_simp
  linarith only [hy]

end MovingKloosterman.Trial
end

/-! ### ShiftFinite -/

/-! Splitting the exact progression into two finite sums with an energy error. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum

def distant (η : ℝ) : Coef :=
  fun n r s => ∑' j : ↥((↑(p.box.fullBand η) : Set ℤ)ᶜ), p.col j n r s

def side (η : ℝ) (σ : ℤ) : Coef :=
  fun n r s => ∑ m ∈ small (p.box.window η), p.col (σ*m) n r s

theorem decompose (η : ℝ) (n r : ℕ) (hs : s ∈ band p.S) :
    p.original n r s =
      p.col 0 n r s + (p.side η 1 n r s + p.side η (-1) n r s) + p.distant η n r s := by
  have h := p.total n r hs
  rw [←h.tsum_eq,←h.summable.sum_add_tsum_compl (s:=p.box.fullBand η)]
  have hz : 0 ∈ p.box.fullBand η := mem_Icc.mpr ⟨by simp,by simp⟩
  rw [←add_sum_erase _ _ hz,Box.fullBand,signs]
  rfl

def tailCost (W : ℕ → ℝ) (η : ℝ) := 72*decayCost W (cutoffPower η + 2)*zeta₂

lemma distant_le (hη : 0 < η) (n r : ℕ) (hs : s ∈ band p.S) :
    ‖p.distant η n r s‖ ≤ tailCost p.W η / p.S := by
  let L := 72 * decayCost p.W (cutoffPower η + 2)/p.S
  have hL : 0 ≤ L := div_nonneg (mul_nonneg (by norm_num) (decay_pos p.hw _).le) p.sp.le
  have hh := (p.col_sum n r s).subtype (fun j => j ∉ p.box.fullBand η)
  have hq := zeta₂_sum.mul_left L
  have hsub := hq.subtype (fun j => j ∉ p.box.fullBand η)
  refine (norm_tsum_le_tsum_norm hh.norm).trans
    ((hh.norm.tsum_le_tsum (fun j => p.cut_col hη (p.box.away η j.property) hs n r) hsub).trans ?_)
  have ht := hq.sum_add_tsum_compl (s:=p.box.fullBand η)
  refine (le_add_of_nonneg_left (sum_nonneg (s:=p.box.fullBand η)
    (f:=fun j : ℤ => L*(1/(j:ℝ)^2)) (fun _ _ => by positivity))).trans (ht.le.trans_eq ?_)
  rw [tsum_mul_left]
  unfold L tailCost zeta₂
  ring

theorem distant_energy (hη : 0 < η) :
    energy p.N p.R p.S (p.distant η) ≤ 4*(tailCost p.W η)^2*(p.D^2*p.N*p.R) := by
  have hr := p.rp
  have hs := p.sp
  have hn := p.np
  have hd := one_le_pow₀ p.e.hd (n:=2)
  refine (upper_sum (range_card hn.le (Subset.rfl : small p.N ⊆ Icc 1 ⌊p.N⌋₊))
    (show 0 ≤ 2*p.R*(2*p.S*(tailCost p.W η / p.S)^2) by positivity)
    (fun n _ => upper_sum (range_card (by positivity) (band_sub p.R)) (by positivity)
      (fun r _ => upper_sum (range_card (by positivity) (band_sub p.S)) (sq_nonneg _)
        (fun _ hs' => pow_le_pow_left₀ (norm_nonneg _) (p.distant_le hη n r hs') 2)))).trans ?_
  calc
    _ = 4*(tailCost p.W η)^2 * (1/p.S*p.N*p.R) := by field_simp; ring
    _ ≤ _ := by
      gcongr
      exact (div_le_self zero_le_one p.e.hs).trans hd

def budget (d : ℕ) := prize p.C p.D p.N p.R p.S p.a p.k d
def totalMass (d : ℕ) (f : Coef) := mass p.N p.R p.S p.a.natAbs d f

lemma mass_split (η : ℝ) (d : ℕ) :
    p.totalMass d p.original ≤ 4*(p.totalMass d (p.col 0) +
      (p.totalMass d (p.side η 1) + p.totalMass d (p.side η (-1))) +
        p.totalMass d (p.distant η)) := by
  unfold totalMass mass slice
  simp only [←sum_add_distrib]
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [p.decompose η _ _ hs]
  generalize p.col 0 (n*d) r s = w
  generalize p.side η 1 (n*d) r s = x
  generalize p.side η (-1) (n*d) r s = y
  generalize p.distant η (n*d) r s = z
  have h : ‖w+(x+y)+z‖ ≤ ‖w‖+(‖x‖+‖y‖)+‖z‖ :=
    (norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add le_rfl (norm_add_le ..))) le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖w‖-‖z‖),sq_nonneg (‖x‖-‖y‖),
    sq_nonneg ((‖w‖+‖z‖)-(‖x‖+‖y‖))]

lemma settle (hη : 0 < η) (ht : Allowance (4*p.box.X) T) (hd : d ∈ partA p.N p.a.natAbs)
    {K : ℝ} (h : ∀ σ : ℤ, |σ| = 1 → p.totalMass d (p.side η σ) ≤ K*p.budget d) :
    p.totalMass d p.original ≤
    4*(128*(p.W 0)^2*T^5 + 2*K + 4*(tailCost p.W η)^2)*p.budget d := by
  have hd' : p.D^2*p.N*p.R ≤ p.budget d := (prize_each p.e hd).2.1
  have ht' := ht.pos
  have ha := (p.mass_bound (p.col 0) hd).trans
    ((p.zero_energy ht).trans (mul_le_mul_of_nonneg_left hd' (by positivity)))
  have hb := (p.mass_bound (p.distant η) hd).trans
    ((p.distant_energy hη).trans (mul_le_mul_of_nonneg_left hd' (by positivity)))
  refine (p.mass_split η d).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ha (add_le_add (h 1 (by norm_num)) (h (-1) (by norm_num)))) hb)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  ring

end MovingKloosterman.Trial
end

/-! ### ShiftIndices -/

/-! Denominator index set of the progression, including non-unit c₀. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

abbrev level (hr : r ∈ band p.R) (hs : s ∈ band p.S) : MovingPlane.Level :=
  ⟨p.k,p.k*r,s,p.e.hk,Nat.mul_pos p.e.hk (mem_Icc.mp (band_sub _ hr)).1,
    (mem_Icc.mp (band_sub _ hs)).1,dvd_mul_right _ _⟩

def res (s : ℕ) : ZMod p.k := s*p.u

def validC (r s : ℕ) := (residue p.k p.u p.C).filter fun c => (p.k*r).Coprime (s*c)

lemma col_valid (n r s : ℕ) (j : ℤ) : p.col j n r s =
    ∑ c ∈ p.validC r s, p.atom n r s c j := by
  unfold col active validC
  apply Eq.trans (b:=∑ c ∈ residue p.k p.u p.C, p.atom n r s c j)
  · refine sum_subset (filter_subset ..) fun c hc h => ?_
    have ht := le_of_not_gt (fun he => h (mem_filter.mpr ⟨hc,he⟩))
    rw [atom,term,WattSum.harmonic_vanish _ _ _ _ _ (fun y => ?_),mul_zero]
    rw [test_val]
    exact p.hb _ _ _ _ _ (.inl ht)
  symm
  exact sum_subset (filter_subset ..) fun c hc h => term_zero
    (fun ht => h (mem_filter.mpr ⟨hc,ht⟩)) _ _ _ _

lemma sc_equiv (hr : r ∈ band p.R) (hs : s ∈ band p.S) :
    c ∈ p.validC r s ↔
    s*c ∈ (p.level hr hs).indices (p.res s) (2*(s*p.C)) := by
  have hp : 0 < s := (mem_Icc.mp (band_sub _ hs)).1
  have hp' : 0 < (s:ℝ) := Nat.cast_pos.mpr hp
  rw [MovingPlane.Level.mem_indices,validC,residue,mem_filter,mem_filter,mem_Icc]
  rw [and_assoc]
  constructor
  · rintro ⟨⟨hc,hu⟩,he,h⟩
    have he' : (c:ZMod p.k)=p.u := (ZMod.natCast_eq_natCast_iff ..).mpr he
    refine ⟨⟨Nat.mul_pos hp hc,h,dvd_mul_right s c,?_⟩,?_⟩
    · change (↑(s*c:ℕ):ZMod p.k)=_
      rw [Nat.cast_mul,he']; rfl
    rw [Nat.cast_mul,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hu).trans
      (Nat.floor_le (mul_nonneg (by norm_num) p.cp.le))) hp'.le
  rintro ⟨⟨hc,h,_,he⟩,hu⟩
  change 0 < s*c at hc
  change (p.k*r).Coprime (s*c) at h
  change (↑(s*c:ℕ):ZMod p.k)=(s:ZMod p.k)*p.u at he
  have hks := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp h).1).1.symm
  rw [Nat.cast_mul] at he
  have ht := ((ZMod.isUnit_iff_coprime ..).mpr hks).mul_left_cancel he
  rw [Nat.cast_mul,mul_left_comm 2] at hu
  exact ⟨⟨Nat.pos_of_mul_pos_left hc,Nat.le_floor ((mul_le_mul_iff_right₀ hp').mp hu)⟩,
    (ZMod.natCast_eq_natCast_iff ..).mp ht,h⟩

lemma indices (hr : r ∈ band p.R) (hs : s ∈ band p.S) :
    (p.level hr hs).indices (p.res s) (2*(s*p.C)) =
    (p.validC r s).image (s * ·) := by
  ext m
  rw [mem_image]
  constructor
  · intro hm
    obtain ⟨c,rfl⟩ := (MovingPlane.Level.mem_indices.mp hm).1.2.2.1
    exact ⟨c,(p.sc_equiv hr hs).mpr hm,rfl⟩
  rintro ⟨c,hc,rfl⟩
  exact (p.sc_equiv hr hs).mp hc

lemma sum_indices (hr : r ∈ band p.R) (hs : s ∈ band p.S) (f : ℕ → ℂ) :
    (∑ q ∈ (p.level hr hs).indices (p.res s) (2*(s*p.C)), f q) =
    ∑ c ∈ p.validC r s, f (s*c) := by
  rw [p.indices hr hs,sum_image]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (mem_Icc.mp (band_sub _ hs)).1 h

end MovingKloosterman.Trial
end

/-! ### ShiftIntegral -/

/-! Representation after completion of d. The Fourier parameter remains in a fixed interval. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MeasureTheory Filter

def modulate (r s n : ℕ) (j : ℤ) (q : ℕ) (z : ℝ) :=
  p.amplitude r s n z (q/(s*p.C)) * MovingPlane.osc (p.phase s j z * (q/(s*p.C))⁻¹)

lemma mod_cont (r s n : ℕ) (j : ℤ) (q : ℕ) :
    Continuous (p.modulate r s n j q) := by
  refine (p.amp_z r s n (q/(s*p.C))).mul ?_
  unfold phase MovingPlane.osc
  fun_prop

lemma mod_eq (hs : s ∈ band p.S) (n r c : ℕ) (j : ℤ) (z : ℝ) :
    p.modulate r s n j (s*c) z =
    MovingPlane.osc (-((j:ℝ)*(p.D/p.k)/(↑(s*c:ℕ):ℝ))*z) * p.test n r s c z := by
  have h₁ := p.cp
  have h₂ := p.sp.trans (band_range p.sp hs).1
  have he : (↑(s*c:ℕ):ℝ)/(s*p.C) = c/p.C := by rw [Nat.cast_mul,mul_div_mul_left _ _ h₂.ne']
  rw [modulate,amplitude,he,mul_div_cancel₀ _ h₁.ne',test_val,mul_comm]
  congr 2
  rw [phase,Nat.cast_mul]
  field_simp

lemma hat_eq (hs : s ∈ band p.S) (n r c : ℕ) (j : ℤ) :
    𝓕 (p.test n r s c : ℝ → ℂ) ((j:ℝ)*(p.D/p.k)/(↑(s*c:ℕ):ℝ)) =
      ∫ z in ys, p.modulate r s n j (s*c) z := by
  rw [Real.fourier_eq',setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [smul_eq_mul,p.mod_eq hs,RCLike.inner_apply,conj_trivial,MovingPlane.osc]
    apply congrArg (fun e : ℂ => e * p.test n r s c z)
    apply congrArg Complex.exp
    push_cast
    ring
  · intro z hz
    rw [p.mod_eq hs,p.test_supp _ _ _ _ _ hz,mul_zero]

def summand (b : ℕ → ℂ) (d r s : ℕ) (j : ℤ) (n q : ℕ) (z : ℝ) :=
  spin (p.y s) j * b n * p.modulate r s (n*d) j q z *
    MovingPlane.kl (p.k*r) q j (p.a*d*n) / (q:ℂ)

lemma summand_int (b : ℕ → ℂ) (d r s : ℕ) (j : ℤ) (n q : ℕ) :
    IntegrableOn (p.summand b d r s j n q) ys := by
  have h : Continuous (p.summand b d r s j n q) :=
    ((continuous_const.mul (p.mod_cont r s (n*d) j q)).mul continuous_const).div_const _
  exact h.integrableOn_Icc

lemma summand_eq (hs : s ∈ band p.S) (hc : c ∈ p.validC r s)
    (b : ℕ → ℂ) (d n : ℕ) (j : ℤ) :
    b n * p.atom (n*d) r s c j =
      ((p.D/p.k:ℝ):ℂ) * ∫ z in ys, p.summand b d r s j n (s*c) z := by
  have hp : 0 < s*c := Nat.mul_pos (mem_Icc.mp (band_sub _ hs)).1
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hc).1).1).1
  let : NeZero (s*c) := ⟨hp.ne'⟩
  rw [atom,term_eq (mem_filter.mp hc).2,p.hat_eq hs]
  simp only [summand,integral_div,integral_mul_const,integral_const_mul]
  rw [show p.a*↑(n*d:ℕ)=p.a*(d:ℤ)*n by push_cast; ring,
    Complex.ofReal_div,Complex.ofReal_natCast]
  ring

def transform (η : ℝ) (σ : ℤ) (b : ℕ → ℂ) (d r s : ℕ) (z : ℝ) :=
  ∑ m ∈ small (p.box.window η), ∑ n ∈ partB p.N p.a.natAbs d, ∑ c ∈ p.validC r s,
    p.summand b d r s (σ*m) n (s*c) z

def pairing (η : ℝ) (σ : ℤ) (b : ℕ → ℂ) (d r s : ℕ) :=
  ∑ n ∈ partB p.N p.a.natAbs d, b n * p.side η σ (n*d) r s

theorem pairing_eq (hs : s ∈ band p.S) (η : ℝ) (σ : ℤ) (b : ℕ → ℂ) (d r : ℕ) :
    p.pairing η σ b d r s = ((p.D/p.k:ℝ):ℂ) * ∫ z in ys, p.transform η σ b d r s z := by
  let F := small (p.box.window η)
  let G := partB p.N p.a.natAbs d
  let H := p.validC r s
  let f := fun m n c => p.summand b d r s (σ*m) n (s*c)
  have h₀ (m n c : ℕ) : IntegrableOn (f m n c) ys := p.summand_int ..
  have h₁ (m n : ℕ) : IntegrableOn (fun z => ∑ c ∈ H, f m n c z) ys :=
    integrable_finsetSum _ fun c _ => h₀ m n c
  have h₂ (m : ℕ) : IntegrableOn (fun z => ∑ n ∈ G, ∑ c ∈ H, f m n c z) ys :=
    integrable_finsetSum _ fun n _ => h₁ m n
  simp only [pairing,side,mul_sum]
  rw [sum_comm]
  change _ = _ * ∫ z in ys, ∑ m ∈ F, ∑ n ∈ G, ∑ c ∈ H, f m n c z
  rw [integral_finsetSum F (fun m _ => h₂ m),mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum G (fun n _ => h₁ m n),mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum H (fun c _ => h₀ m n c),mul_sum,p.col_valid,mul_sum]
  exact sum_congr rfl fun c hc => p.summand_eq hs hc b d n (σ*m)

end MovingKloosterman.Trial
end

/-! ### ShiftEdges -/

/-! The progression transform as a mixed-modulus sum between two edges. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

lemma sig_abs (hσ : |σ| = 1) : σ.natAbs = 1 := by
  exact_mod_cast (show (σ.natAbs:ℤ) = (1:ℕ) by rw [Int.natCast_natAbs,hσ]; rfl)

def leftEdge (w : Windows U V Z) (s : ℕ) (η : ℝ) (hσ : |σ| = 1) : Edge where
  U := w.left
  half := w.half₁
  I := small (p.box.window η)
  a m := spin (p.y s) (σ*m)
  σ := σ
  nz := Int.natAbs_pos.mp (by rw [sig_abs hσ]; decide)
  M := p.box.window η
  pos := (p.box.window_pos η).le
  indices _ hm := ⟨(mem_Icc.mp hm).1,(Nat.cast_le.mpr (mem_Icc.mp hm).2).trans
    (Nat.floor_le (p.box.window_pos η).le)⟩

def rightEdge (w : Windows U V Z) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) : Edge where
  U := w.right
  half := w.half₂
  I := partB p.N p.a.natAbs d
  a := b
  σ := p.a*d
  nz := (p.e.numerator (mem_filter.mp hd).1).1
  M := p.N/d
  pos := div_nonneg p.np.le (Nat.cast_nonneg _)
  indices _ hm := ⟨(mem_Icc.mp (mem_filter.mp hm).1).1,
    (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hm).1).2).trans
      (Nat.floor_le (div_nonneg p.np.le (Nat.cast_nonneg _)))⟩

lemma left_energy (w : Windows U V Z) (s : ℕ) (η : ℝ) (hσ : |σ| = 1) :
    (p.leftEdge w s η hσ).energy ≤ p.box.window η := by
  simp only [Edge.energy,leftEdge,spin_norm,one_pow,sum_const,nsmul_eq_mul,mul_one]
  exact range_card (p.box.window_pos η).le Subset.rfl

lemma right_rate (w : Windows U V Z) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) :
    (p.rightEdge w hd b).rate = p.a.natAbs*p.N := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
  rw [Edge.rate,rightEdge]
  dsimp only
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ hd'.ne']

def weight (w : Windows U V Z) (r : ℕ) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) (hz : z ∈ ys) :
    MovingPlane.Weight (p.leftEdge w s η hσ) (p.rightEdge w hd b) where
  g n := p.amplitude r s (n*d) z
  ξ m := p.phase s (σ*m) z
  C := smoothCost p.W
  Y := 15*p.box.X^η
  nn := p.smoothPos.le
  one := one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow p.box.hX hη.le)
  phase _ hm := p.phase_le hs hz hσ hm
  meas _ := (p.amp_x ..).measurable
  smooth _ _ := p.amp_twice ..
  outside _ _ := p.amp_supp _ _ _ _

theorem transform_eq (w : Windows U V Z) (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) (hz : z ∈ ys) :
    p.transform η σ b d r s z = (p.weight w r hs hη hσ hd b hz).arithmetic
      (p.level hr hs) (p.res s) (s*p.C) := by
  rw [MovingPlane.Weight.arithmetic,p.sum_indices hr hs,Finset.sum_comm (s:=p.validC r s)]
  refine sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm (s:=p.validC r s)]
  rfl

lemma compatible (w : Windows U V Z) (s : ℕ) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ)
    (h₁ : p.box.window η*V ≤ 4*Z^2) (h₂ : p.a.natAbs*p.N*U ≤ 4*Z^2) :
    Match (p.leftEdge w s η hσ) (p.rightEdge w hd b) Z := by
  apply w.matching rfl rfl
  · simpa only [Edge.rate,leftEdge,sig_abs hσ,Nat.cast_one,one_mul] using h₁
  rwa [p.right_rate]

def charge (W : ℕ → ℝ) (L : ℝ) := MovingPlane.Weight.constant*smoothCost W*(15*L)^2

lemma charge_cast (w : Windows U V Z) (r : ℕ) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) (hz : z ∈ ys) :
    (p.weight w r hs hη hσ hd b hz).charge = charge p.W (p.box.X^η) := rfl

end MovingKloosterman.Trial
end

/-! ### ShiftLocal -/

/-! A per-level bilinear estimate, with the common factor retained in the price. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

def modulus (r s : ℕ) := p.k*r*s
def height (r s : ℕ) := (s*p.C)^2 * (↑(p.k*r:ℕ):ℝ)
def mult (d : ℕ) := (p.a*d:ℤ).natAbs
def norm2 (d : ℕ) (b : ℕ → ℂ) := ∑ n ∈ partB p.N p.a.natAbs d, ‖b n‖^2

structure Valid (η X U V : ℝ) (r s : ℕ) : Prop where
  up : 0 < U
  vp : 0 < V
  ux : 4*U ≤ X
  vx : 4*V ≤ X
  upper : 4*p.box.X ≤ X
  prod : U*V ≤ 4*p.height r s
  pos : p.box.window η*V ≤ 4*p.height r s
  neg : p.a.natAbs*p.N*U ≤ 4*p.height r s

def localCost (η T U V : ℝ) (d r s : ℕ) :=
  (↑(p.k*r:ℕ):ℝ)*((720*T^3*charge p.W (p.box.X^η))^2*(p.height r s/(U*V))*
    p.box.window η*(price (p.modulus r s) 1 (p.box.window η) U*
      price (p.modulus r s) (p.mult d) (p.N/d) V))

lemma local_nn (h : p.Valid η X U V r s) (T : ℝ) (d : ℕ) :
    0 ≤ p.localCost η T U V d r s := by
  have hu := h.up
  have hv := h.vp
  have he := p.box.window_pos η
  have h₁ := one_pos.trans_le (price_one (p.modulus r s) 1 he.le hu.le)
  have h₂ := one_pos.trans_le (price_one (p.modulus r s) (p.mult d)
    (div_nonneg p.np.le (Nat.cast_nonneg d)) hv.le)
  unfold localCost height
  positivity

lemma level_height (hr : r ∈ band p.R) (hs : s ∈ band p.S) :
    (s*p.C*(p.level hr hs).root)^2 = p.height r s := by
  rw [mul_pow,MovingPlane.Level.root_sq]
  rfl

set_option maxHeartbeats 800000 in
theorem transform_le (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) (hz : z ∈ ys)
    (h : p.Valid η X U V r s) (ht : WattEnergy.Allowance X T) :
    ‖p.transform η σ b d r s z‖^2 ≤ p.localCost η T U V d r s * p.norm2 d b := by
  let L := p.level hr hs
  let Y : ℝ := s*p.C
  have hy : 0 < Y := mul_pos (p.sp.trans (band_range p.sp hs).1) p.cp
  have hq : (Y*L.root)^2 = p.height r s := p.level_height hr hs
  obtain ⟨w⟩ := windows_exist h.up h.vp (mul_pos hy L.root_pos) (by rw [hq]; exact h.prod)
  let i := p.leftEdge w s η hσ
  let j := p.rightEdge w hd b
  have hu : i.U.area = U := w.one
  have hv : j.U.area = V := w.two
  have hi : i.Fits X := by
    have he : i.σ.natAbs = 1 := sig_abs hσ
    rw [Edge.Fits,he,hu,Nat.cast_one]
    exact ⟨le_trans (by linarith only [p.box.hX]) h.upper,h.ux⟩
  have hj : j.Fits X := ⟨((p.e.numerator (mem_filter.mp hd).1).2.trans
    (by rw [←p.box_X]; exact h.upper)),by rw [hv]; exact h.vx⟩
  have hm : Match i j (Y*L.root) := p.compatible w s hσ hd b
    (by rw [hq]; exact h.pos) (by rw [hq]; exact h.neg)
  rw [p.transform_eq w hr hs hη hσ hd b hz]
  have he := (p.weight w r hs hη hσ hd b hz).arithmetic_le L (p.res s) Y hy hm ht hi hj
  have hn := j.energy_nn
  have hc := mul_nonneg (i.cost_pos L).le (j.cost_pos L).le
  refine he.trans ?_
  rw [charge_cast,hq]
  change (L.r:ℝ)*((720*T^3*charge p.W (p.box.X^η))^2*(p.height r s/(i.U.area*j.U.area))*
      (i.energy*j.energy)*(i.cost L*j.cost L)) ≤ _
  rw [hu,hv]
  have hu' := h.up
  have hv' := h.vp
  have hp : 0 ≤ p.height r s := by unfold height; positivity
  calc
    _ ≤ (L.r:ℝ)*((720*T^3*charge p.W (p.box.X^η))^2*(p.height r s/(U*V))*
      (p.box.window η*j.energy)*(i.cost L*j.cost L)) := by
        have hi' : i.energy ≤ p.box.window η := p.left_energy w s η hσ
        gcongr
    _ = _ := by
      have ha : i.σ.natAbs = 1 := sig_abs hσ
      rw [price_eq i,price_eq j,ha,hu,hv]
      change _ = (L.r:ℝ)*((720*T^3*charge p.W (p.box.X^η))^2*(p.height r s/(U*V))*
        p.box.window η*(price L.q 1 i.M U * price L.q j.σ.natAbs j.M V))*j.energy
      ring

end MovingKloosterman.Trial
end

/-! ### ShiftRows -/

/-! Dualization within a single level and summation over r,s. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MeasureTheory
open scoped ComplexConjugate

theorem pairing_le (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ)
    (h : p.Valid η X U V r s) (ht : WattEnergy.Allowance X T) :
    ‖p.pairing η σ b d r s‖^2 ≤ (4*(p.D/p.k)^2*p.localCost η T U V d r s)*p.norm2 d b := by
  let H := p.localCost η T U V d r s*p.norm2 d b
  have hh : 0 ≤ H := mul_nonneg (p.local_nn h _ _) (sum_nonneg fun _ _ => sq_nonneg _)
  have he : ‖∫ z in ys, p.transform η σ b d r s z‖ ≤ Real.sqrt H * 2 := by
    refine (norm_setIntegral_le_of_norm_le_const (C:=Real.sqrt H)
      (by rw [ys,Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (fun _ hz => Real.le_sqrt_of_sq_le (p.transform_le hr hs hη hσ hd b hz h ht))).trans_eq ?_
    rw [ys,Real.volume_real_Icc]
    norm_num
  rw [p.pairing_eq hs,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2)
    (sq_nonneg _)).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hh]
  unfold H
  ring

def row (d r s : ℕ) (f : Coef) := ∑ n ∈ partB p.N p.a.natAbs d, ‖f (n*d) r s‖^2

lemma row_nn (d r s : ℕ) (f : Coef) : 0 ≤ p.row d r s f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma rows_eq (d : ℕ) (f : Coef) : p.totalMass d f =
    ∑ r ∈ band p.R, ∑ s ∈ band p.S, p.row d r s f := by
  unfold totalMass mass slice
  rw [sum_comm (s:=partB p.N p.a.natAbs d)]
  exact sum_congr rfl fun r _ => sum_comm

theorem row_le (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs)
    (h : p.Valid η X U V r s) (ht : WattEnergy.Allowance X T) :
    p.row d r s (p.side η σ) ≤ 4*(p.D/p.k)^2*p.localCost η T U V d r s := by
  let b := fun n => conj (p.side η σ (n*d) r s)
  have hn : p.norm2 d b = p.row d r s (p.side η σ) := by simp [b,norm2,row]
  have hp := p.row_nn d r s (p.side η σ)
  have he : ‖p.pairing η σ b d r s‖ = p.row d r s (p.side η σ) := by
    have hr' : p.pairing η σ b d r s = (p.row d r s (p.side η σ):ℂ) := by
      simp only [b,pairing,row,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]
    rw [hr',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  have hh := p.pairing_le hr hs hη hσ hd b h ht
  rw [he,hn,sq] at hh
  rcases hp.eq_or_lt with he'|hp'
  · rw [←he']
    exact mul_nonneg (by positivity) (p.local_nn h _ _)
  exact le_of_mul_le_mul_right hh hp'

theorem side_le (hη : 0 < η) (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs)
    (h : ∀ r ∈ band p.R, ∀ s ∈ band p.S, p.Valid η X U V r s)
    (ht : WattEnergy.Allowance X T) :
    p.totalMass d (p.side η σ) ≤ 4*(p.D/p.k)^2*
      ∑ r ∈ band p.R, ∑ s ∈ band p.S, p.localCost η T U V d r s := by
  rw [p.rows_eq,mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_sum]
  exact sum_le_sum fun s hs => p.row_le hr hs hη hσ hd (h r hr s hs) ht

end MovingKloosterman.Trial
end

/-! ### ShiftAverage -/

/-! The averaged common factor and the price without gcd factors. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

def fare (Q M U : ℝ) := 1 + min (U/Q) (M*Real.sqrt U/Q)

variable {A q k : ℕ} {M N Q U V T R S L : ℝ}

lemma fare_one (hq : 0 < Q) (hm : 0 ≤ M) (hu : 0 ≤ U) : 1 ≤ fare Q M U := by
  unfold fare
  exact le_add_of_nonneg_right (le_min (by positivity) (by positivity))

lemma price_control (ha : 0 < A) (hq : 0 < Q) (hq' : Q ≤ q) (hl : 1 ≤ L)
    (_hm : 0 ≤ M) (hn : 0 ≤ N) (hv : 0 ≤ V) (hu : V ≤ U) (he : M ≤ L*N) :
    MovingPlane.price q A M V ≤ L*gfac A q * fare Q N U := by
  have hg : 1 ≤ gfac A q := by exact_mod_cast Nat.gcd_pos_of_pos_left q ha
  have hg' : Real.sqrt (gfac A q) ≤ gfac A q := Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hg,le_self_pow₀ hg (by decide)⟩
  have h₁ := one_le_mul_of_one_le_of_one_le hl hg
  have h₂ := hv.trans hu
  have h₃ := one_pos.trans_le hl
  have h₄ := one_pos.trans_le hg
  have h₅ := hq.trans_le hq'
  unfold MovingPlane.price fare WattEnergy.gfac
  rw [Nat.gcd_comm q A,mul_add,mul_one,mul_min_of_nonneg _ _ (one_pos.trans_le h₁).le]
  apply add_le_add h₁
  apply min_le_min
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h₁)
    gcongr
  · change M*Real.sqrt (gfac A q)*Real.sqrt V/q ≤ _
    calc
      _ ≤ L*N*gfac A q*Real.sqrt U/Q := by gcongr
      _ = _ := by ring

lemma common_sum (ha : 0 < A) (hk : 0 < k) (hr : 0 < R) (hs : 0 < S)
    (ht : tau A ≤ T) :
    ∑ r ∈ band R, ∑ s ∈ band S, gfac A (k*r*s) ≤ 4*T^2*k*(R*S) := by
  have ht' := (Nat.cast_nonneg _).trans ht
  have he (r s : ℕ) : gfac A (k*r*s) ≤ k*(gfac A r*gfac A s) := by
    rw [mul_assoc k]
    exact (gcd_prod ha k _).trans (mul_le_mul (Nat.cast_le.mpr (Nat.gcd_le_right _ hk))
      (gcd_prod ha r s) (gcd_nn ..) (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ r ∈ band R, ∑ s ∈ band S, k*(gfac A r*gfac A s) :=
      sum_le_sum fun r _ => sum_le_sum fun s _ => he r s
    _ = k*((∑ r ∈ band R, gfac A r)*(∑ s ∈ band S, gfac A s)) := by
      simp only [←mul_sum,←sum_mul]
    _ ≤ k*((T*(2*R))*(T*(2*S))) := mul_le_mul_of_nonneg_left
      (mul_le_mul (gcd_sum ha ht hr.le (band_sub _)) (gcd_sum ha ht hs.le (band_sub _))
        (sum_nonneg fun _ _ => gcd_nn ..) (by positivity)) (Nat.cast_nonneg _)
    _ = _ := by ring

end MovingKloosterman
end

/-! ### ShiftCaps -/

/-! Scale restrictions in terms of the real parameters only. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

def dualSize (C D S : ℝ) (k : ℕ) := k*S*C/D
def traceSize (C R S : ℝ) (k : ℕ) := (S*C)^2 * (k*R)
def levelSize (R S : ℝ) (k : ℕ) := (k*R)*S

structure Caps (C D N R S : ℝ) (a : ℤ) (k : ℕ) (U V : ℝ) : Prop where
  up : 0 < U
  vp : 0 < V
  ux : U ≤ (scale C D N R S a k)^2
  vx : V ≤ (scale C D N R S a k)^2
  prod : U*V ≤ 4*traceSize C R S k
  pos : dualSize C D S k*V ≤ 4*traceSize C R S k
  neg : a.natAbs*N*U ≤ 4*traceSize C R S k

def planeCost (C D N R S : ℝ) (k d : ℕ) (U V : ℝ) :=
  D^2*R*(R*S)*dualSize C D S k * (traceSize C R S k/(U*V)) *
    (fare (levelSize R S k) (dualSize C D S k) U * fare (levelSize R S k) (N/d) V)

def PlaneFits (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  ∃ U V, Caps C D N R S a k U V ∧
    planeCost C D N R S k d U V ≤ 64 * prize C D N R S a k d

namespace Trial
variable (p : Trial) {n r s c d : ℕ} {η U V T : ℝ}

def expand (η : ℝ) := 6*p.box.X^η
def large := 4*p.box.X^2

lemma expanded (η : ℝ) : p.box.window η = p.expand η * dualSize p.C p.D p.S p.k := by
  change 6*(p.k*p.S*p.C/p.D)*p.box.X^η = 6*p.box.X^η*(p.k*p.S*p.C/p.D)
  ring

lemma expand_one (hη : 0 < η) : 1 ≤ p.expand η :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow p.box.hX hη.le)

lemma large_enough : 4*p.box.X ≤ p.large :=
  mul_le_mul_of_nonneg_left (le_self_pow₀ p.box.hX (by decide)) (by norm_num)

lemma level_pos : 0 < levelSize p.R p.S p.k := mul_pos (mul_pos p.kpos p.rp) p.sp

lemma dual_pos : 0 < dualSize p.C p.D p.S p.k :=
  div_pos (mul_pos (mul_pos p.kpos p.sp) p.cp) p.dp

lemma trace_pos : 0 < traceSize p.C p.R p.S p.k :=
  mul_pos (pow_pos (mul_pos p.sp p.cp) _) (mul_pos p.kpos p.rp)

lemma level_lower (hr : r ∈ band p.R) (hs : s ∈ band p.S) :
    levelSize p.R p.S p.k ≤ p.modulus r s := by
  rw [levelSize,modulus,Nat.cast_mul,Nat.cast_mul]
  have hr' := p.rp
  have hs' := p.sp
  gcongr
  · exact (band_range p.rp hr).1.le
  exact (band_range p.sp hs).1.le

lemma height_range (hr : r ∈ band p.R) (hs : s ∈ band p.S) :
    traceSize p.C p.R p.S p.k ≤ p.height r s ∧
    p.height r s ≤ 8 * traceSize p.C p.R p.S p.k := by
  obtain ⟨hl,hu⟩ := band_range p.rp hr
  obtain ⟨hl',hu'⟩ := band_range p.sp hs
  have h₁ := p.cp
  have h₂ := p.rp
  have h₃ := p.sp
  rw [height,traceSize,Nat.cast_mul]
  constructor
  · gcongr
  calc
    _ ≤ (2*p.S*p.C)^2*(p.k*(2*p.R)) := by gcongr
    _ = _ := by ring

lemma valid_all (hη : 0 < η) (h : Caps p.C p.D p.N p.R p.S p.a p.k U V)
    (r : ℕ) (hr : r ∈ band p.R) (s : ℕ) (hs : s ∈ band p.S) :
    p.Valid η p.large U (V/p.expand η) r s := by
  have he := p.expand_one hη
  have he' := one_pos.trans_le he
  have ht := (p.height_range hr hs).1
  have hv := div_le_self h.vp.le he
  have hu := h.up
  refine ⟨h.up,div_pos h.vp he',?_,?_,p.large_enough,?_,?_,?_⟩
  · rw [large,p.box_X]
    gcongr
    exact h.ux
  · rw [large,p.box_X]
    exact mul_le_mul_of_nonneg_left (hv.trans h.vx) (by norm_num)
  · exact (mul_le_mul_of_nonneg_left hv hu.le).trans
      (h.prod.trans (mul_le_mul_of_nonneg_left ht (by norm_num)))
  · rw [p.expanded,mul_comm (p.expand η),mul_assoc,mul_div_cancel₀ _ he'.ne']
    exact h.pos.trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  exact h.neg.trans (mul_le_mul_of_nonneg_left ht (by norm_num))

end Trial
end MovingKloosterman
end

/-! ### ShiftPrice -/

/-! Bounding the two factors of the local estimate and isolating the common factor. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

lemma left_price (hη : 0 < η) (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hu : 0 ≤ U) :
    price (p.modulus r s) 1 (p.box.window η) U ≤
    p.expand η * fare (levelSize p.R p.S p.k) (dualSize p.C p.D p.S p.k) U := by
  have h := price_control (A:=1) one_pos p.level_pos (p.level_lower hr hs)
    (p.expand_one hη) (p.box.window_pos η).le p.dual_pos.le hu le_rfl (p.expanded η).le
  simpa only [gfac,Nat.gcd_one_left,Nat.cast_one,mul_one] using h

lemma right_price (hη : 0 < η) (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hv : 0 ≤ V)
    (hd : d ∈ partA p.N p.a.natAbs) :
    price (p.modulus r s) (p.mult d) (p.N/d) (V/p.expand η) ≤
    gfac (p.mult d) (p.modulus r s) * fare (levelSize p.R p.S p.k) (p.N/d) V := by
  have he := p.expand_one hη
  have ht := div_le_self hv he
  have h₁ : 0 < p.mult d := Int.natAbs_pos.mpr (p.e.numerator (mem_filter.mp hd).1).1
  have h₂ := div_nonneg p.np.le (Nat.cast_nonneg d)
  have h := price_control h₁ p.level_pos (p.level_lower hr hs)
    (le_refl (1:ℝ)) h₂ h₂ (div_nonneg hv (zero_le_one.trans he)) ht (one_mul _).ge
  rwa [one_mul] at h

def perLevel (η T U V : ℝ) (d : ℕ) :=
  (p.k*(2*p.R))*((720*T^3*charge p.W (p.box.X^η))^2*
    ((8*traceSize p.C p.R p.S p.k)/(U*(V/p.expand η)))*
    (p.expand η*dualSize p.C p.D p.S p.k)*
      (p.expand η*fare (levelSize p.R p.S p.k) (dualSize p.C p.D p.S p.k) U*
        fare (levelSize p.R p.S p.k) (p.N/d) V))

lemma per_nn (hη : 0 < η) (hu : 0 < U) (hv : 0 < V) (T : ℝ) (d : ℕ) :
    0 ≤ p.perLevel η T U V d := by
  have h₁ := one_pos.trans_le (p.expand_one hη)
  have h₂ := p.rp
  have h₃ := p.trace_pos
  have h₄ := p.dual_pos
  have h₅ := one_pos.trans_le (fare_one p.level_pos h₄.le hu.le)
  have h₆ := one_pos.trans_le (fare_one p.level_pos (div_nonneg p.np.le (Nat.cast_nonneg d)) hv.le)
  unfold perLevel
  positivity

set_option maxHeartbeats 600000 in
lemma local_le (hη : 0 < η) (hr : r ∈ band p.R) (hs : s ∈ band p.S)
    (hu : 0 < U) (hv : 0 < V) (hd : d ∈ partA p.N p.a.natAbs) (T : ℝ) :
    p.localCost η T U (V/p.expand η) d r s ≤
      p.perLevel η T U V d * gfac (p.mult d) (p.modulus r s) := by
  have h₁ := one_pos.trans_le (p.expand_one hη)
  have h₂ := p.rp
  have h₃ := p.trace_pos
  have h₄ := p.dual_pos
  have h₅ := one_pos.trans_le (fare_one p.level_pos h₄.le hu.le)
  have h₆ := one_pos.trans_le (fare_one p.level_pos (div_nonneg p.np.le (Nat.cast_nonneg d)) hv.le)
  have h₇ := p.box.window_pos η
  have h₈ := gcd_nn (p.mult d) (p.modulus r s)
  have h₉ := one_pos.trans_le (price_one (p.modulus r s) (p.mult d)
    (div_nonneg p.np.le (Nat.cast_nonneg d)) (div_nonneg hv.le h₁.le))
  have hP := one_pos.trans_le (price_one (p.modulus r s) 1 h₇.le hu.le)
  have hH := h₃.trans_le (p.height_range hr hs).1
  rw [localCost,Nat.cast_mul]
  calc
    _ ≤ (p.k*(2*p.R))*((720*T^3*charge p.W (p.box.X^η))^2*
        ((8*traceSize p.C p.R p.S p.k)/(U*(V/p.expand η)))*
        p.box.window η*
          (p.expand η*fare (levelSize p.R p.S p.k) (dualSize p.C p.D p.S p.k) U*
            (gfac (p.mult d) (p.modulus r s)*fare (levelSize p.R p.S p.k) (p.N/d) V))) := by
      have hl := p.left_price hη hr hs hu.le
      have ht := p.right_price hη hr hs hv.le hd
      have hq := (p.height_range hr hs).2
      have hr' := (band_range p.rp hr).2
      gcongr
    _ = _ := by rw [perLevel,p.expanded]; ring

lemma sum_le (hη : 0 < η) (hu : 0 < U) (hv : 0 < V)
    (hd : d ∈ partA p.N p.a.natAbs) (ht : WattEnergy.Allowance p.large T) :
    (∑ r ∈ band p.R, ∑ s ∈ band p.S, p.localCost η T U (V/p.expand η) d r s) ≤
    p.perLevel η T U V d * (4*T^2*p.k*(p.R*p.S)) := by
  have ha : 0 < p.mult d := Int.natAbs_pos.mpr (p.e.numerator (mem_filter.mp hd).1).1
  have hm := (p.e.numerator (mem_filter.mp hd).1).2
  rw [←p.box_X] at hm
  have hτ : tau (p.mult d) ≤ T := ht.divisors _ ha (hm.trans p.large_enough)
  refine (sum_le_sum fun _ hr => sum_le_sum fun _ hs => p.local_le hη hr hs hu hv hd T).trans ?_
  simp only [←mul_sum]
  exact mul_le_mul_of_nonneg_left (common_sum ha p.e.hk p.rp p.sp hτ) (p.per_nn hη hu hv T d)

end MovingKloosterman.Trial
end

/-! ### ShiftPlane -/

/-! A geometric bound for the ABL blocks, with arbitrary moving residue and progressions. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

def planeConstant (W : ℕ → ℝ) := 256 * (720*charge W 1)^2 * 6^3

lemma constant_nn (W : ℕ → ℝ) : 0 ≤ planeConstant W := by unfold planeConstant; positivity

lemma scalar_factors (D k R S F G B M T E W : ℝ) (hk : 0 < k) :
    4*(D/k)^2 * ((k*(2*R))*((720*T^3*(W*(15*E)^2))^2*
        (8*B*(6*E))*(6*E*M)*(6*E*F*G)) * (4*T^2*k*(R*S))) =
    256 * (720*(W*(15*1)^2))^2 * 6^3 * (T^8*E^7) * (D^2*R*(R*S)*M*B*(F*G)) := by
  field_simp
  ring

lemma per_eq (η T U V : ℝ) (d : ℕ) :
    4*(p.D/p.k)^2 * (p.perLevel η T U V d * (4*T^2*p.k*(p.R*p.S))) =
    planeConstant p.W * (T^8*(p.box.X^η)^7) * planeCost p.C p.D p.N p.R p.S p.k d U V := by
  have hk := p.kpos
  have he : 0 < p.expand η := mul_pos (by norm_num) (Real.rpow_pos_of_pos p.box.xp _)
  have hd : (8*traceSize p.C p.R p.S p.k)/(U*(V/p.expand η)) =
      (8*(traceSize p.C p.R p.S p.k/(U*V)))*p.expand η := by
    rw [←mul_div_assoc,div_div_eq_mul_div]
    ring
  rw [perLevel,hd,planeConstant,planeCost,expand,charge,charge]
  exact scalar_factors _ _ _ _ _ _ _ _ _ _ _ hk

theorem geometric (hη : 0 < η) (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs)
    (h : Caps p.C p.D p.N p.R p.S p.a p.k U V) (ht : WattEnergy.Allowance p.large T) :
    p.totalMass d (p.side η σ) ≤
      planeConstant p.W * (T^8*(p.box.X^η)^7) * planeCost p.C p.D p.N p.R p.S p.k d U V := by
  refine (p.side_le hη hσ hd (p.valid_all hη h) ht).trans ?_
  exact (mul_le_mul_of_nonneg_left (p.sum_le hη h.up h.vp hd ht) (by positivity)).trans_eq
    (p.per_eq η T U V d)

def totalConstant (W : ℕ → ℝ) (η : ℝ) :=
  4*(128*(W 0)^2 + 2*(planeConstant W*64) + 4*(tailCost W η)^2) + 1

lemma total_pos (W : ℕ → ℝ) (η : ℝ) : 0 < totalConstant W η := by
  have := constant_nn W
  unfold totalConstant
  positivity

theorem plane_fit (hη : 0 < η) (hd : d ∈ partA p.N p.a.natAbs)
    (h : PlaneFits p.C p.D p.N p.R p.S p.a p.k d) (ht : WattEnergy.Allowance p.large T) :
    p.totalMass d p.original ≤ totalConstant p.W η * (T^8*(p.box.X^η)^7) * p.budget d := by
  have hs : Allowance (4*p.box.X) T :=
    ⟨ht.one,fun _ h₁ h₂ => ht.divisors _ h₁ (h₂.trans p.large_enough),
      fun _ h₁ h₂ => ht.logarithms _ h₁ (h₂.trans p.large_enough)⟩
  obtain ⟨U,V,hc,h⟩ := h
  let L := T^8*(p.box.X^η)^7
  have h₁ := one_le_pow₀ (Real.one_le_rpow p.box.hX hη.le) (n:=7)
  have h₂ : 1 ≤ L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht.one) h₁
  have h₃ : T^5 ≤ L := (pow_le_pow_right₀ ht.one (by decide : (5:ℕ) ≤ 8)).trans
    (le_mul_of_one_le_right (by positivity) h₁)
  have hp := one_pos.trans_le h₂
  have hpn := constant_nn p.W
  have hz : ∀ σ : ℤ, |σ| = 1 → p.totalMass d (p.side η σ) ≤ planeConstant p.W*64*L*p.budget d := by
    intro σ hσ
    refine (p.geometric hη hσ hd hc ht).trans ?_
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg hpn hp.le)).trans_eq ?_
    unfold budget L
    ring
  refine (p.settle hη hs hd hz).trans (mul_le_mul_of_nonneg_right ?_ (prize_nn p.e d))
  unfold totalConstant
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (p.W 0)),hp,
    le_mul_of_one_le_right (sq_nonneg (tailCost p.W η)) h₂]

end MovingKloosterman.Trial
end
