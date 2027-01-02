import Mathlib
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.SpinSpace

open scoped BigOperators Real ComplexConjugate
open Filter Topology MeasureTheory

namespace Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit

open Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section

/-! ### Centered torus coordinates and discrete dispersion relation `en` -/

abbrev TorX (l : ℕ) := Fin 3 → ZMod (l + 3)

def en (l : ℕ) (x : TorX l) : ℝ :=
  ∑ i : Fin 3, (1 - Real.cos (2 * Real.pi * ((x i).val : ℝ) / R l))

def cCoord (l : ℕ) (a : ZMod (l + 3)) : ℤ :=
  if 2 * a.val ≤ l + 3 then (a.val : ℤ) else (a.val : ℤ) - ((l + 3 : ℕ) : ℤ)

def cVec (l : ℕ) (x : TorX l) : Fin 3 → ℤ := fun i => cCoord l (x i)

def cSq (l : ℕ) (x : TorX l) : ℝ := ∑ i : Fin 3, ((cVec l x i : ℝ)) ^ 2

lemma cCoord_zero (l : ℕ) : cCoord l 0 = 0 := by
  simp [cCoord]

lemma cCoord_eq_zero_iff (l : ℕ) (a : ZMod (l + 3)) : cCoord l a = 0 ↔ a = 0 := by
  have hlt : a.val < l + 3 := a.val_lt
  constructor
  · intro h
    unfold cCoord at h
    split_ifs at h with hle
    · have hv : a.val = 0 := by omega
      exact (ZMod.val_eq_zero a).mp hv
    · omega
  · rintro rfl; exact cCoord_zero l

lemma cCoord_abs_le (l : ℕ) (a : ZMod (l + 3)) : |(cCoord l a : ℝ)| ≤ R l / 2 := by
  have hlt : a.val < l + 3 := a.val_lt
  have hR : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; rfl
  rw [hR]
  unfold cCoord
  split_ifs with hle
  · have hnn : (0 : ℝ) ≤ ((a.val : ℤ) : ℝ) := by positivity
    rw [abs_of_nonneg hnn]
    have h2 : (2 : ℝ) * (a.val : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast hle
    have hcast : ((a.val : ℤ) : ℝ) = (a.val : ℝ) := by simp
    rw [hcast]; linarith
  · push Not at hle
    have hcast : (((a.val : ℤ) - ((l + 3 : ℕ) : ℤ) : ℤ) : ℝ) = (a.val : ℝ) - ((l + 3 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    have h1 : (a.val : ℝ) - ((l + 3 : ℕ) : ℝ) ≤ 0 := by
      have : (a.val : ℝ) < ((l + 3 : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    rw [abs_of_nonpos h1]
    have : ((l + 3 : ℕ) : ℝ) < 2 * (a.val : ℝ) := by exact_mod_cast hle
    linarith

lemma cCoord_injective (l : ℕ) : Function.Injective (cCoord l) := by
  intro a b hab
  have ha : a.val < l + 3 := a.val_lt
  have hb : b.val < l + 3 := b.val_lt
  have hv : a.val = b.val := by
    unfold cCoord at hab
    split_ifs at hab <;> omega
  exact (ZMod.val_injective (l + 3)) hv

lemma cVec_injective (l : ℕ) : Function.Injective (cVec l) := by
  intro x y hxy
  funext i
  exact cCoord_injective l (congr_fun hxy i)

lemma cVec_eq_zero_iff (l : ℕ) (x : TorX l) : cVec l x = 0 ↔ x = 0 := by
  constructor
  · intro h; funext i; exact (cCoord_eq_zero_iff l (x i)).mp (congr_fun h i)
  · rintro rfl; funext i; exact cCoord_zero l

lemma cCoord_of_int (l : ℕ) (k : ℤ) (hlo : -((l + 3 : ℕ) : ℤ) < 2 * k)
    (hhi : 2 * k ≤ ((l + 3 : ℕ) : ℤ)) :
    cCoord l (k : ZMod (l + 3)) = k := by
  by_cases hk : 0 ≤ k
  · have hlt : k.toNat < l + 3 := by omega
    have hval : ((k : ZMod (l + 3))).val = k.toNat := by
      have hk' : (k : ZMod (l + 3)) = ((k.toNat : ℕ) : ZMod (l + 3)) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]
      rw [hk', ZMod.val_natCast_of_lt hlt]
    unfold cCoord
    rw [hval]
    have hle : 2 * k.toNat ≤ l + 3 := by omega
    simp [hle, Int.toNat_of_nonneg hk]
  · push Not at hk
    set m : ℕ := (k + (l + 3 : ℕ)).toNat
    have hm_eq : (m : ℤ) = k + (l + 3 : ℕ) := by omega
    have hm_lt : m < l + 3 := by omega
    have hcast : (k : ZMod (l + 3)) = (m : ZMod (l + 3)) := by
      have : (m : ZMod (l + 3)) = ((k + (l + 3 : ℕ) : ℤ) : ZMod (l + 3)) := by
        rw [← hm_eq]; simp
      rw [this, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
    have hval : ((k : ZMod (l + 3))).val = m := by
      rw [hcast, ZMod.val_natCast_of_lt hm_lt]
    unfold cCoord
    rw [hval]
    have hgt : ¬ (2 * m ≤ l + 3) := by omega
    simp [hgt]
    omega

lemma cos_cCoord (l : ℕ) (a : ZMod (l + 3)) :
    Real.cos (2 * Real.pi * (a.val : ℝ) / R l) =
      Real.cos (2 * Real.pi * (cCoord l a : ℝ) / R l) := by
  have hR : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; rfl
  have hRpos : R l ≠ 0 := (R_pos l).ne'
  unfold cCoord
  split_ifs with hle
  · rfl
  · have hcast : (((a.val : ℤ) - ((l + 3 : ℕ) : ℤ) : ℤ) : ℝ) = (a.val : ℝ) - ((l + 3 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    have hdiff : 2 * Real.pi * ((a.val : ℝ) - ((l + 3 : ℕ) : ℝ)) / R l =
        2 * Real.pi * (a.val : ℝ) / R l - 2 * Real.pi := by
      rw [← hR]; field_simp [hRpos]
    rw [hdiff, Real.cos_sub_two_pi]

/-! ### Elementary trigonometric bounds -/

lemma one_sub_cos_eq_two_mul_sin_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  have h1 := Real.sin_sq_add_cos_sq (θ / 2)
  nlinarith

lemma one_sub_cos_ge_sq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ := by
  rw [one_sub_cos_eq_two_mul_sin_sq]
  have hy : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsin : (2 / Real.pi) * |θ / 2| ≤ |Real.sin (θ / 2)| := by
    have h0 : 0 ≤ |θ / 2| := abs_nonneg _
    have hle := Real.mul_le_sin h0 hy
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have habs : |Real.sin (θ / 2)| = Real.sin |θ / 2| := by
      rcases le_or_gt 0 (θ / 2) with h | h
      · have hle_pi : θ / 2 ≤ Real.pi := by
          have : θ / 2 ≤ Real.pi / 2 := by rwa [abs_of_nonneg h] at hy
          linarith
        rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hle_pi)]
      · have hle_pi : -(θ / 2) ≤ Real.pi := by
          have : -(θ / 2) ≤ Real.pi / 2 := by rwa [abs_of_neg h] at hy
          linarith
        have hsin_nn : 0 ≤ Real.sin (-(θ / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle_pi
        rw [Real.sin_neg] at hsin_nn
        rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by linarith)]
    rw [habs]; exact hle
  have hsq : ((2 / Real.pi) * |θ / 2|) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have hnn : 0 ≤ (2 / Real.pi) * |θ / 2| := by positivity
    have := mul_self_le_mul_self hnn hsin
    simpa [sq, sq_abs] using this
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have : 2 * ((2 / Real.pi) * |θ / 2|) ^ 2 = (2 / Real.pi ^ 2) * θ ^ 2 := by
    rw [mul_pow, sq_abs]; field_simp [hpi]
  linarith

lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  rw [one_sub_cos_eq_two_mul_sin_sq]
  have h1 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have h2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h1
    simpa [sq, sq_abs] using this
  nlinarith

lemma one_sub_cos_approx (θ : ℝ) :
    |1 - Real.cos θ - θ ^ 2 / 2| ≤ θ ^ 4 / 24 := by
  have h1 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := one_sub_cos_le_half_sq θ
  rw [abs_of_nonpos (by linarith), neg_sub]
  rw [one_sub_cos_eq_two_mul_sin_sq]
  set y := |θ / 2|
  have hy : 0 ≤ y := abs_nonneg _
  have hsin_le : Real.sin y ≤ y := Real.sin_le hy
  have hsin_sq : Real.sin (θ / 2) ^ 2 = Real.sin y ^ 2 := by
    rcases le_or_gt 0 (θ / 2) with h | h
    · simp [y, abs_of_nonneg h]
    · simp [y, abs_of_neg h, Real.sin_neg]
  have hsub : y - Real.sin y ≤ y ^ 3 / 6 := by
    have hg : MonotoneOn (fun t : ℝ => t ^ 3 / 6 - t + Real.sin t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_pow 3).div_const 6).sub continuous_id |>.add Real.continuous_sin).continuousOn
      · exact ((((differentiable_pow 3).div_const 6).sub differentiable_id).add Real.differentiable_sin).differentiableOn
      · intro t _
        have hd : HasDerivAt (fun s : ℝ => s ^ 3 / 6 - s + Real.sin s) (t ^ 2 / 2 - 1 + Real.cos t) t := by
          have ha : HasDerivAt (fun s : ℝ => s ^ 3 / 6 - s) ((3 : ℕ) * t ^ (3 - 1) / 6 - 1) t :=
            ((hasDerivAt_pow 3 t).div_const 6).fun_sub (hasDerivAt_id t)
          have hb := ha.fun_add (Real.hasDerivAt_sin t)
          convert hb using 1; norm_num; ring
        rw [hd.deriv]
        linarith [one_sub_cos_le_half_sq t]
    have h0 := hg (Set.mem_Ici.mpr le_rfl) hy hy
    simp at h0
    linarith
  have hprod : y ^ 2 - Real.sin y ^ 2 ≤ y ^ 4 / 3 := by
    have hfac : y ^ 2 - Real.sin y ^ 2 = (y - Real.sin y) * (y + Real.sin y) := by ring
    rw [hfac]
    have hnn1 : 0 ≤ y - Real.sin y := by linarith
    have hle2 : y + Real.sin y ≤ 2 * y := by linarith
    have hnn2 : 0 ≤ y + Real.sin y := by
      have habs : |Real.sin y| ≤ y := by simpa [abs_of_nonneg hy] using Real.abs_sin_le_abs (x := y)
      linarith [(abs_le.mp habs).1]
    calc (y - Real.sin y) * (y + Real.sin y)
        ≤ (y ^ 3 / 6) * (2 * y) := mul_le_mul hsub hle2 hnn2 (by positivity)
      _ = y ^ 4 / 3 := by ring
  rw [hsin_sq]
  have hy2 : y ^ 2 = θ ^ 2 / 4 := by
    have : y ^ 2 = (θ / 2) ^ 2 := sq_abs _
    linarith
  have hy4 : y ^ 4 = θ ^ 4 / 16 := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (θ ^ 2 / 4) ^ 2 := by rw [hy2]
      _ = θ ^ 4 / 16 := by ring
  nlinarith

lemma en_eq_cVec (l : ℕ) (x : TorX l) :
    en l x = ∑ i : Fin 3, (1 - Real.cos (2 * Real.pi * (cVec l x i : ℝ) / R l)) := by
  unfold en cVec
  exact Finset.sum_congr rfl fun i _ => by rw [cos_cCoord]

lemma en_zero (l : ℕ) : en l 0 = 0 := by
  simp [en]

lemma en_ge_cSq (l : ℕ) (x : TorX l) :
    8 * cSq l x / R l ^ 2 ≤ en l x := by
  rw [en_eq_cVec, cSq, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  set θ := 2 * Real.pi * (cVec l x i : ℝ) / R l
  have hθ : |θ| ≤ Real.pi := by
    have hR : 0 < R l := R_pos l
    have habs : |(cVec l x i : ℝ)| ≤ R l / 2 := cCoord_abs_le l (x i)
    rw [show θ = 2 * Real.pi * (cVec l x i : ℝ) / R l from rfl, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hR]
    rw [div_le_iff₀ hR]
    nlinarith [Real.pi_pos]
  have h := one_sub_cos_ge_sq hθ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR : R l ≠ 0 := (R_pos l).ne'
  have heq : (2 / Real.pi ^ 2) * θ ^ 2 = 8 * (cVec l x i : ℝ) ^ 2 / R l ^ 2 := by
    dsimp [θ]; field_simp [hpi, hR]; ring
  linarith

lemma en_le_cSq (l : ℕ) (x : TorX l) :
    en l x ≤ 2 * Real.pi ^ 2 * cSq l x / R l ^ 2 := by
  rw [en_eq_cVec, cSq, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := one_sub_cos_le_half_sq (2 * Real.pi * (cVec l x i : ℝ) / R l)
  have hR : R l ≠ 0 := (R_pos l).ne'
  have heq : (2 * Real.pi * (cVec l x i : ℝ) / R l) ^ 2 / 2 =
      2 * Real.pi ^ 2 * (cVec l x i : ℝ) ^ 2 / R l ^ 2 := by
    field_simp [hR]
  linarith

lemma en_approx_cSq (l : ℕ) (x : TorX l) :
    |R l ^ 2 * en l x - 2 * Real.pi ^ 2 * cSq l x| ≤
      (2 * Real.pi ^ 4 / 3) * (∑ i : Fin 3, (cVec l x i : ℝ) ^ 4) / R l ^ 2 := by
  have hR : R l ≠ 0 := (R_pos l).ne'
  have hRpos : 0 < R l := R_pos l
  have hdiff : R l ^ 2 * en l x - 2 * Real.pi ^ 2 * cSq l x =
      R l ^ 2 * ∑ i : Fin 3,
        ((1 - Real.cos (2 * Real.pi * (cVec l x i : ℝ) / R l)) -
          (2 * Real.pi * (cVec l x i : ℝ) / R l) ^ 2 / 2) := by
    rw [en_eq_cVec, cSq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hR]
  rw [hdiff, abs_mul, abs_of_pos (pow_pos hRpos 2)]
  calc R l ^ 2 * |∑ i : Fin 3, _|
      ≤ R l ^ 2 * ∑ i : Fin 3,
          |(1 - Real.cos (2 * Real.pi * (cVec l x i : ℝ) / R l)) -
            (2 * Real.pi * (cVec l x i : ℝ) / R l) ^ 2 / 2| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ R l ^ 2 * ∑ i : Fin 3,
          (2 * Real.pi * (cVec l x i : ℝ) / R l) ^ 4 / 24 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => one_sub_cos_approx _) (by positivity)
    _ = (2 * Real.pi ^ 4 / 3) * (∑ i : Fin 3, (cVec l x i : ℝ) ^ 4) / R l ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hR]; ring

lemma cSq_ge_one {l : ℕ} {x : TorX l} (hx : x ≠ 0) : 1 ≤ cSq l x := by
  have hne : cVec l x ≠ 0 := mt (cVec_eq_zero_iff l x).mp hx
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, cVec l x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have h1 : (1 : ℝ) ≤ (cVec l x i : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ (cVec l x i) ^ 2 := by
      have : (cVec l x i) ^ 2 ≠ 0 := pow_ne_zero 2 hi
      have : 0 ≤ (cVec l x i) ^ 2 := sq_nonneg _
      omega
    exact_mod_cast this
  unfold cSq
  exact h1.trans (Finset.single_le_sum (f := fun j : Fin 3 => (cVec l x j : ℝ) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

lemma en_pos {l : ℕ} {x : TorX l} (hx : x ≠ 0) : 0 < en l x := by
  have h1 := cSq_ge_one hx
  have h2 := en_ge_cSq l x
  have h3 : 0 < 8 * cSq l x / R l ^ 2 := by
    have := R_pos l; positivity
  linarith

lemma en_nonneg (l : ℕ) (x : TorX l) : 0 ≤ en l x := by
  by_cases h : x = 0
  · rw [h, en_zero]
  · exact (en_pos h).le

/-! ### Free Boson occupation-number distribution `W0`, `Zstar`, `p0` -/

abbrev NonzeroX (l : ℕ) := {x : TorX l // x ≠ 0}

def modeQ (l : ℕ) (t : ℝ) (x : TorX l) : ℝ := Real.exp (-t * en l x)

lemma modeQ_pos (l : ℕ) (t : ℝ) (x : TorX l) : 0 < modeQ l t x := Real.exp_pos _

lemma modeQ_lt_one {l : ℕ} {t : ℝ} (ht : 0 < t) {x : TorX l} (hx : x ≠ 0) :
    modeQ l t x < 1 := by
  rw [modeQ, Real.exp_lt_one_iff]
  nlinarith [en_pos hx]

def unitMode (l : ℕ) : NonzeroX l :=
  ⟨fun i => if i = 0 then (1 : ZMod (l + 3)) else 0, by
    intro h
    have h0 := congr_fun h 0
    simp only [↓reduceIte, Pi.zero_apply] at h0
    have hval := congr_arg ZMod.val h0
    have : Fact (1 < l + 3) := ⟨by omega⟩
    simp [ZMod.val_one] at hval⟩

lemma cSq_unitMode (l : ℕ) : cSq l (unitMode l).1 = 1 := by
  have h1 : cCoord l (1 : ZMod (l + 3)) = 1 := by
    have := cCoord_of_int l 1 (by omega) (by omega)
    simpa using this
  simp [cSq, cVec, unitMode, Fin.sum_univ_three, h1, cCoord_zero]

def Occ (l : ℕ) (p : ℕ) := {n : NonzeroX l → Fin (p + 1) // ∑ x, (n x).val = p}

instance (l p : ℕ) : Fintype (Occ l p) := by
  unfold Occ; infer_instance

instance (l p : ℕ) : DecidableEq (Occ l p) := by
  unfold Occ; infer_instance

def W0 (l : ℕ) (t : ℝ) (p : ℕ) : ℝ :=
  ∑ n : Occ l p, ∏ x : NonzeroX l, (modeQ l t x.1) ^ (n.1 x).val

def Zstar (l : ℕ) (t : ℝ) : ℝ :=
  ∏ x : NonzeroX l, (1 - modeQ l t x.1)⁻¹

def p0 (l : ℕ) (t : ℝ) (k : ℕ) : ℝ := W0 l t k / Zstar l t

lemma Zstar_pos {l : ℕ} {t : ℝ} (ht : 0 < t) : 0 < Zstar l t := by
  unfold Zstar
  refine Finset.prod_pos fun x _ => inv_pos.mpr (sub_pos.mpr (modeQ_lt_one ht x.2))

lemma W0_ge_single_mode_nonneg {l : ℕ} {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    Real.exp (-2 * Real.pi ^ 2 * (t / R l ^ 2) * (p : ℝ)) ≤ W0 l t p := by
  let n0 : Occ l p :=
    ⟨fun x => if x = unitMode l then ⟨p, Nat.lt_succ_self p⟩ else ⟨0, Nat.succ_pos p⟩, by
      rw [Finset.sum_eq_single (unitMode l)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim⟩
  let g : Occ l p → ℝ := fun n => ∏ x : NonzeroX l, (modeQ l t x.1) ^ (n.1 x).val
  have hterm : g n0 ≤ W0 l t p := by
    change g n0 ≤ ∑ n : Occ l p, g n
    exact Finset.single_le_sum (f := g) (fun n _ => Finset.prod_nonneg fun x _ =>
      pow_nonneg (modeQ_pos l t x.1).le _) (Finset.mem_univ n0)
  have hprod : g n0 = (modeQ l t (unitMode l).1) ^ p := by
    dsimp only [g]
    rw [Finset.prod_eq_single (unitMode l)]
    · simp [n0]
    · intro x _ hx; simp [n0, hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hprod] at hterm
  have hq : Real.exp (-2 * Real.pi ^ 2 * (t / R l ^ 2) * (p : ℝ)) ≤
      (modeQ l t (unitMode l).1) ^ p := by
    rw [modeQ, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hen := en_le_cSq l (unitMode l).1
    rw [cSq_unitMode, mul_one] at hen
    have hmul : (p : ℝ) * (t * en l (unitMode l).1) ≤
        (p : ℝ) * (t * (2 * Real.pi ^ 2 / R l ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hen ht) (Nat.cast_nonneg p)
    calc -2 * Real.pi ^ 2 * (t / R l ^ 2) * (p : ℝ)
        = -((p : ℝ) * (t * (2 * Real.pi ^ 2 / R l ^ 2))) := by ring
      _ ≤ -((p : ℝ) * (t * en l (unitMode l).1)) := neg_le_neg hmul
      _ = (p : ℝ) * (-t * en l (unitMode l).1) := by ring
  exact hq.trans hterm

lemma W0_pos {l : ℕ} {t : ℝ} (ht : 0 ≤ t) (p : ℕ) : 0 < W0 l t p :=
  lt_of_lt_of_le (Real.exp_pos _) (W0_ge_single_mode_nonneg ht p)

lemma p0_pos {l : ℕ} {t : ℝ} (ht : 0 < t) (k : ℕ) : 0 < p0 l t k :=
  div_pos (W0_pos ht.le k) (Zstar_pos ht)

/-- Subset-indexed occupation-number partition sum for inductive convolution. -/
def W0Sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ n : {n : s → Fin (k + 1) // ∑ x, (n x).val = k}, ∏ x : s, (q x.1) ^ (n.1 x).val

lemma W0Sub_empty {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (k : ℕ) :
    W0Sub (∅ : Finset ι) q k = if k = 0 then 1 else 0 := by
  unfold W0Sub
  split_ifs with hk
  · subst hk
    have huniq : Unique {n : (∅ : Finset ι) → Fin 1 // ∑ x, (n x).val = 0} :=
      { default := ⟨fun x => (Finset.notMem_empty x.1 x.2).elim, by simp⟩
        uniq := fun ⟨n, _⟩ => by
          ext ⟨x, hx⟩; exact (Finset.notMem_empty x hx).elim }
    rw [Fintype.sum_unique]; simp
  · have : IsEmpty {n : (∅ : Finset ι) → Fin (k + 1) // ∑ x, (n x).val = k} :=
      ⟨fun ⟨n, hn⟩ => by simp at hn; exact hk hn.symm⟩
    exact Fintype.sum_empty _

lemma W0Sub_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s)
    (q : ι → ℝ) (k : ℕ) :
    W0Sub (insert a s) q k = ∑ j ∈ Finset.range (k + 1), (q a) ^ j * W0Sub s q (k - j) := by
  classical
  unfold W0Sub
  set T := {n : ↥(insert a s) → Fin (k + 1) // ∑ x, (n x).val = k}
  let aMem : ↥(insert a s) := ⟨a, Finset.mem_insert_self a s⟩
  have hpart :
      (∑ n : T, ∏ x : ↥(insert a s), (q x.1) ^ (n.1 x).val) =
      ∑ j ∈ Finset.range (k + 1),
        ∑ n ∈ Finset.univ.filter (fun n : T => (n.1 aMem).val = j),
          ∏ x : ↥(insert a s), (q x.1) ^ (n.1 x).val := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : T => (n.1 aMem).val)
      (t := Finset.range (k + 1)) (fun n _ => Finset.mem_range.mpr (n.1 aMem).2)]
  rw [hpart]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Finset.mul_sum]
  set S_j := {m : s → Fin (k - j + 1) // ∑ x, (m x).val = k - j}
  let eOpt : Option s ≃ ↥(insert a s) :=
    { toFun := fun o => match o with
        | none => aMem
        | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
      invFun := fun y =>
        if h : y.1 = a then none else some ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left h⟩
      left_inv := fun o => by
        cases o with
        | none => simp [aMem]
        | some x =>
          have hxa : x.1 ≠ a := fun h => ha (h ▸ x.2)
          simp [hxa]
      right_inv := fun y => by
        by_cases h : y.1 = a
        · simp [h, aMem]; exact Subtype.ext h.symm
        · simp [h] }
  refine Finset.sum_bij
    (fun (n : T) (hn : n ∈ Finset.univ.filter (fun n : T => (n.1 aMem).val = j)) =>
      (⟨fun x => ⟨(n.1 ⟨x.1, Finset.mem_insert_of_mem x.2⟩).val, by
        have hnj : (n.1 aMem).val = j := (Finset.mem_filter.mp hn).2
        have hsplit : ∑ y : ↥(insert a s), (n.1 y).val =
            (n.1 aMem).val + ∑ y : s, (n.1 ⟨y.1, Finset.mem_insert_of_mem y.2⟩).val := by
          rw [← Fintype.sum_equiv eOpt (fun o => (n.1 (eOpt o)).val) (fun y => (n.1 y).val) (fun _ => rfl)]
          rw [Fintype.sum_option]; rfl
        have hle := Finset.single_le_sum (f := fun y : s => (n.1 ⟨y.1, Finset.mem_insert_of_mem y.2⟩).val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        omega⟩, by
        have hnj : (n.1 aMem).val = j := (Finset.mem_filter.mp hn).2
        have hsplit : ∑ y : ↥(insert a s), (n.1 y).val =
            (n.1 aMem).val + ∑ y : s, (n.1 ⟨y.1, Finset.mem_insert_of_mem y.2⟩).val := by
          rw [← Fintype.sum_equiv eOpt (fun o => (n.1 (eOpt o)).val) (fun y => (n.1 y).val) (fun _ => rfl)]
          rw [Fintype.sum_option]; rfl
        have hn2 : ∑ y : ↥(insert a s), (n.1 y).val = k := n.2
        change ∑ y : s, (n.1 ⟨y.1, Finset.mem_insert_of_mem y.2⟩).val = k - j
        omega⟩ : S_j))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro n₁ hn₁ n₂ hn₂ hEq
    have h1 : (n₁.1 aMem).val = j := (Finset.mem_filter.mp hn₁).2
    have h2 : (n₂.1 aMem).val = j := (Finset.mem_filter.mp hn₂).2
    apply Subtype.ext; funext y
    by_cases hy : y.1 = a
    · have : y = aMem := Subtype.ext hy
      subst this; exact Fin.ext (h1.trans h2.symm)
    · have hys : y.1 ∈ s := (Finset.mem_insert.mp y.2).resolve_left hy
      have hval := congr_arg (fun m : S_j => (m.1 ⟨y.1, hys⟩).val) hEq
      exact Fin.ext hval
  · intro m _
    let nFun : ↥(insert a s) → Fin (k + 1) := fun y =>
      if h : y.1 = a then ⟨j, by omega⟩
      else ⟨(m.1 ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left h⟩).val, by
        have := (m.1 ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left h⟩).2; omega⟩
    have hnSum : ∑ y : ↥(insert a s), (nFun y).val = k := by
      rw [← Fintype.sum_equiv eOpt (fun o => (nFun (eOpt o)).val) (fun y => (nFun y).val) (fun _ => rfl)]
      rw [Fintype.sum_option]
      have h0 : (nFun (eOpt none)).val = j := by simp [eOpt, nFun, aMem]
      have h1 : ∀ x : s, (nFun (eOpt (some x))).val = (m.1 x).val := by
        intro x
        have hxa : x.1 ≠ a := fun h => ha (h ▸ x.2)
        simp [eOpt, nFun, hxa]
      rw [h0]; simp_rw [h1, m.2]; omega
    refine ⟨⟨nFun, hnSum⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [nFun, aMem]⟩
    · apply Subtype.ext; funext x
      have hxa : x.1 ≠ a := fun h => ha (h ▸ x.2)
      exact Fin.ext (by simp [nFun, hxa])
  · intro n hn
    have hnj : (n.1 aMem).val = j := (Finset.mem_filter.mp hn).2
    rw [← Fintype.prod_equiv eOpt (fun o => (q (eOpt o).1) ^ (n.1 (eOpt o)).val)
      (fun y => (q y.1) ^ (n.1 y).val) (fun _ => rfl)]
    rw [Fintype.prod_option]
    simp [eOpt, aMem, hnj]

lemma W0_eq_W0Sub (l : ℕ) (t : ℝ) (k : ℕ) :
    W0 l t k = W0Sub (Finset.univ : Finset (NonzeroX l)) (fun x => modeQ l t x.1) k := by
  unfold W0 W0Sub
  let e1 : ↥(Finset.univ : Finset (NonzeroX l)) ≃ NonzeroX l := Equiv.subtypeUnivEquiv Finset.mem_univ
  let e2 : Occ l k ≃ {n : ↥(Finset.univ : Finset (NonzeroX l)) → Fin (k + 1) // ∑ x, (n x).val = k} :=
    { toFun := fun n => ⟨fun x => n.1 x.1, by
        have h1 : ∑ x : ↥(Finset.univ : Finset (NonzeroX l)), (n.1 x.1).val = ∑ x : NonzeroX l, (n.1 x).val :=
          Fintype.sum_equiv e1 _ _ (fun _ => rfl)
        exact h1.trans n.2⟩
      invFun := fun n => ⟨fun x => n.1 ⟨x, Finset.mem_univ x⟩, by
        have h1 : ∑ x : NonzeroX l, (n.1 ⟨x, Finset.mem_univ x⟩).val =
            ∑ x : ↥(Finset.univ : Finset (NonzeroX l)), (n.1 x).val :=
          (Fintype.sum_equiv e1 _ _ (fun _ => rfl)).symm
        exact h1.trans n.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e2 _ _ fun n => ?_
  exact (Fintype.prod_equiv e1 _ _ (fun _ => rfl)).symm

lemma W0Sub_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {q : ι → ℝ}
    (hq : ∀ x ∈ s, 0 ≤ q x) (k : ℕ) : 0 ≤ W0Sub s q k := by
  unfold W0Sub
  exact Finset.sum_nonneg fun n _ => Finset.prod_nonneg fun x _ => pow_nonneg (hq x.1 x.2) _

/-- Cauchy product of two absolutely summable complex power series on `ℕ`. -/
lemma hasSum_cauchy_nat {f g : ℕ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b)
    (hf_abs : Summable (fun n => ‖f n‖)) (hg_abs : Summable (fun n => ‖g n‖)) :
    HasSum (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), f j * g (k - j)) (a * b) := by
  have h := hasSum_sum_range_mul_of_summable_norm hf_abs hg_abs
  rwa [hf.tsum_eq, hg.tsum_eq] at h

/-- Universal generating-function identity on any finite subset of modes, valid over `ℂ`. -/
lemma hasSum_W0Sub_complex {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ x ∈ s, 0 ≤ q x) :
    ∀ z : ℂ, (∀ x ∈ s, ‖z‖ * q x < 1) →
      HasSum (fun k : ℕ => (W0Sub s q k : ℂ) * z ^ k)
        (∏ x ∈ s, (1 - (q x : ℂ) * z)⁻¹) := by
  induction s using Finset.induction_on with
  | empty =>
    intro z _
    simp only [Finset.prod_empty, W0Sub_empty]
    have heq : (fun k : ℕ => ((if k = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) * z ^ k) =
        fun k : ℕ => if k = 0 then (1 : ℂ) else 0 := by
      funext k; split_ifs with hk <;> [subst hk; skip] <;> simp
    rw [heq]
    exact hasSum_ite_eq 0 (1 : ℂ)
  | @insert a s ha ih =>
    intro z hlt
    have hq_s : ∀ x ∈ s, 0 ≤ q x := fun x hx => hq x (Finset.mem_insert_of_mem hx)
    have hq_a : 0 ≤ q a := hq a (Finset.mem_insert_self a s)
    have hlt_a : ‖(q a : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_a, mul_comm]
      exact hlt a (Finset.mem_insert_self a s)
    have hlt_s : ∀ x ∈ s, ‖z‖ * q x < 1 := fun x hx => hlt x (Finset.mem_insert_of_mem hx)
    have hgeom : HasSum (fun j : ℕ => ((q a : ℂ) * z) ^ j) (1 - (q a : ℂ) * z)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hlt_a
    have hgeom_abs : Summable (fun j : ℕ => ‖((q a : ℂ) * z) ^ j‖) := by
      simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) hlt_a
    have ih_z := ih hq_s z hlt_s
    have ih_norm : HasSum (fun k : ℕ => (W0Sub s q k : ℂ) * (‖z‖ : ℂ) ^ k)
        (∏ x ∈ s, (1 - (q x : ℂ) * (‖z‖ : ℂ))⁻¹) := by
      refine ih hq_s (‖z‖ : ℂ) fun x hx => ?_
      simpa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)] using hlt_s x hx
    have ih_abs : Summable (fun k : ℕ => ‖(W0Sub s q k : ℂ) * z ^ k‖) := by
      have hre : Summable (fun k : ℕ => Complex.reCLM ((W0Sub s q k : ℂ) * (‖z‖ : ℂ) ^ k)) :=
        Complex.reCLM.summable ih_norm.summable
      refine hre.congr fun k => ?_
      change ((W0Sub s q k : ℂ) * (‖z‖ : ℂ) ^ k).re = ‖(W0Sub s q k : ℂ) * z ^ k‖
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (W0Sub_nonneg s hq_s k), norm_pow]
    have hcauchy := hasSum_cauchy_nat hgeom ih_z hgeom_abs ih_abs
    rw [Finset.prod_insert ha]
    refine hcauchy.congr_fun fun k => ?_
    rw [W0Sub_insert ha q k, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : z ^ k = z ^ j * z ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjk]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, hpow]; ring

lemma hasSum_p0_complex {l : ℕ} {t : ℝ} (ht : 0 < t) (z : ℂ)
    (hlt : ∀ x : NonzeroX l, ‖z‖ * modeQ l t x.1 < 1) :
    HasSum (fun k : ℕ => (p0 l t k : ℂ) * z ^ k)
      (∏ x : NonzeroX l, (1 - (modeQ l t x.1 : ℂ)) / (1 - (modeQ l t x.1 : ℂ) * z)) := by
  have hW := hasSum_W0Sub_complex (Finset.univ : Finset (NonzeroX l))
    (fun x => modeQ l t x.1) (fun x _ => (modeQ_pos l t x.1).le) z (fun x _ => hlt x)
  have hZpos : (Zstar l t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Zstar_pos ht).ne'
  have hdiv := hW.div_const (Zstar l t : ℂ)
  have hrhs : (∏ x : NonzeroX l, (1 - (modeQ l t x.1 : ℂ) * z)⁻¹) / (Zstar l t : ℂ) =
      ∏ x : NonzeroX l, (1 - (modeQ l t x.1 : ℂ)) / (1 - (modeQ l t x.1 : ℂ) * z) := by
    unfold Zstar
    rw [div_eq_mul_inv, Complex.ofReal_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, inv_inv, div_eq_inv_mul]
  rw [hrhs] at hdiv
  refine hdiv.congr_fun fun k => ?_
  rw [p0, W0_eq_W0Sub]; push_cast; ring

lemma hasSum_p0_real {l : ℕ} {t : ℝ} (ht : 0 < t) (z : ℝ)
    (hlt : ∀ x : NonzeroX l, |z| * modeQ l t x.1 < 1) :
    HasSum (fun k : ℕ => p0 l t k * z ^ k)
      (∏ x : NonzeroX l, (1 - modeQ l t x.1) / (1 - modeQ l t x.1 * z)) := by
  have hC := hasSum_p0_complex ht (z : ℂ) fun x => by
    simpa [Complex.norm_real] using hlt x
  have hre := Complex.reCLM.hasSum hC
  have hprod_re : Complex.reCLM (∏ x : NonzeroX l, (1 - (modeQ l t x.1 : ℂ)) / (1 - (modeQ l t x.1 : ℂ) * (z : ℂ))) =
      ∏ x : NonzeroX l, (1 - modeQ l t x.1) / (1 - modeQ l t x.1 * z) := by
    have heq : (∏ x : NonzeroX l, (1 - (modeQ l t x.1 : ℂ)) / (1 - (modeQ l t x.1 : ℂ) * (z : ℂ))) =
        ((∏ x : NonzeroX l, (1 - modeQ l t x.1) / (1 - modeQ l t x.1 * z) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
    rw [heq]; exact Complex.ofReal_re _
  rw [hprod_re] at hre
  refine hre.congr_fun fun k => ?_
  change p0 l t k * z ^ k = ((p0 l t k : ℂ) * (z : ℂ) ^ k).re
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma hasSum_p0_one {l : ℕ} {t : ℝ} (ht : 0 < t) : HasSum (p0 l t) 1 := by
  have h := hasSum_p0_real (l := l) ht 1 fun x => by
    simpa using modeQ_lt_one ht x.2
  have hprod : (∏ x : NonzeroX l, (1 - modeQ l t x.1) / (1 - modeQ l t x.1 * 1)) = 1 := by
    refine Finset.prod_eq_one fun x _ => ?_
    rw [mul_one, div_self (sub_ne_zero.mpr (modeQ_lt_one ht x.2).ne')]
  rw [hprod] at h
  simpa using h

lemma tsum_p0_genFun {l : ℕ} {t : ℝ} (ht : 0 < t) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (∑' k : ℕ, p0 l t k * z ^ k) =
      ∏ x : TorX l, if x = 0 then 1 else
        (1 - Real.exp (-t * en l x)) / (1 - z * Real.exp (-t * en l x)) := by
  have h := hasSum_p0_real (l := l) ht z fun x => by
    rw [abs_of_pos hz0]
    have hq := modeQ_lt_one ht x.2
    have hq0 := modeQ_pos l t x.1
    nlinarith
  rw [h.tsum_eq]
  have hsub : (∏ x : NonzeroX l, (1 - modeQ l t x.1) / (1 - modeQ l t x.1 * z)) =
      ∏ x ∈ Finset.univ.filter (fun x : TorX l => x ≠ 0),
        (1 - modeQ l t x) / (1 - modeQ l t x * z) := by
    exact (Finset.prod_subtype (Finset.univ.filter (fun x : TorX l => x ≠ 0))
      (fun x => by simp) (fun x => (1 - modeQ l t x) / (1 - modeQ l t x * z))).symm
  rw [hsub]
  have hsplit : (∏ x : TorX l, if x = 0 then (1 : ℝ) else
      (1 - Real.exp (-t * en l x)) / (1 - z * Real.exp (-t * en l x))) =
      ∏ x ∈ Finset.univ.filter (fun x : TorX l => x ≠ 0),
        (1 - Real.exp (-t * en l x)) / (1 - z * Real.exp (-t * en l x)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : TorX l => x ≠ 0)]
    have h1 : (∏ x ∈ Finset.univ.filter (fun x : TorX l => ¬ x ≠ 0),
        if x = 0 then (1 : ℝ) else (1 - Real.exp (-t * en l x)) / (1 - z * Real.exp (-t * en l x))) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hx0 : x = 0 := not_not.mp (Finset.mem_filter.mp hx).2
      simp [hx0]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hne : x ≠ 0 := (Finset.mem_filter.mp hx).2
    simp [hne]
  rw [hsplit]
  refine Finset.prod_congr rfl fun x _ => ?_
  unfold modeQ; ring

/-! ### Mean, variance, and exponential tails of `p0` -/

def m0 (l : ℕ) (t : ℝ) : ℝ :=
  ∑ x : TorX l, if x = 0 then 0 else (Real.exp (t * en l x) - 1)⁻¹

def var0 (l : ℕ) (t : ℝ) : ℝ :=
  ∑ x : NonzeroX l, modeQ l t x.1 / (1 - modeQ l t x.1) ^ 2

lemma m0_eq_sum_modeQ (l : ℕ) (t : ℝ) :
    m0 l t = ∑ x : NonzeroX l, modeQ l t x.1 / (1 - modeQ l t x.1) := by
  unfold m0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : TorX l => x ≠ 0)]
  have h0 : (∑ x ∈ Finset.univ.filter (fun x : TorX l => ¬ x ≠ 0),
      if x = 0 then (0 : ℝ) else (Real.exp (t * en l x) - 1)⁻¹) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have : x = 0 := not_not.mp (Finset.mem_filter.mp hx).2
    simp [this]
  rw [h0, add_zero]
  rw [Finset.sum_subtype (Finset.univ.filter (fun x : TorX l => x ≠ 0))
    (p := fun x : TorX l => x ≠ 0) (fun x => by simp)
    (fun x => if x = 0 then 0 else (Real.exp (t * en l x) - 1)⁻¹)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [x.2, ↓reduceIte, modeQ]
  have he : Real.exp (t * en l x.1) ≠ 0 := (Real.exp_pos _).ne'
  rw [neg_mul, Real.exp_neg]
  field_simp [he]

lemma hasSum_geom_mean {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun j : ℕ => (j : ℝ) * ((1 - q) * q ^ j)) (q / (1 - q)) := by
  have h1 : HasSum (fun j : ℕ => ((j : ℝ) + 1) * q ^ j) ((1 - q) ^ 2)⁻¹ := by
    have hgeom_C : HasSum (fun j : ℕ => (q : ℂ) ^ j) (1 - (q : ℂ))⁻¹ :=
      hasSum_geometric_of_norm_lt_one (ξ := (q : ℂ)) (by
        rw [Complex.norm_real, Real.norm_of_nonneg hq0]; exact hq1)
    have hgeom_abs : Summable (fun j : ℕ => ‖(q : ℂ) ^ j‖) := by
      simp_rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0]
      exact summable_geometric_of_lt_one hq0 hq1
    have hC := hasSum_cauchy_nat hgeom_C hgeom_C hgeom_abs hgeom_abs
    have hre := Complex.reCLM.hasSum hC
    have hsum_eq : ∀ k : ℕ, Complex.reCLM (∑ j ∈ Finset.range (k + 1), (q : ℂ) ^ j * (q : ℂ) ^ (k - j)) =
        ((k : ℝ) + 1) * q ^ k := by
      intro k
      have hterm : ∀ j ∈ Finset.range (k + 1), (q : ℂ) ^ j * (q : ℂ) ^ (k - j) = (q : ℂ) ^ k := by
        intro j hj
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      change (((k + 1 : ℕ) : ℂ) * (q : ℂ) ^ k).re = _
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      push_cast; ring
    have hrhs : Complex.reCLM ((1 - (q : ℂ))⁻¹ * (1 - (q : ℂ))⁻¹) = ((1 - q) ^ 2)⁻¹ := by
      have : (1 - (q : ℂ))⁻¹ * (1 - (q : ℂ))⁻¹ = ((((1 - q) ^ 2)⁻¹ : ℝ) : ℂ) := by
        push_cast; rw [sq, mul_inv]
      rw [this]; exact Complex.ofReal_re _
    rw [hrhs] at hre
    exact hre.congr_fun fun k => (hsum_eq k).symm
  have h2 := h1.mul_left ((1 - q) * q)
  have h2' : HasSum (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * ((1 - q) * q ^ (j + 1)))
      ((1 - q) * q * ((1 - q) ^ 2)⁻¹) := by
    refine h2.congr_fun fun j => ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
  have hfin : ∑ i ∈ Finset.range 1, (i : ℝ) * ((1 - q) * q ^ i) = 0 := by simp
  have h2'' : HasSum (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * ((1 - q) * q ^ (j + 1)))
      ((1 - q) * q * ((1 - q) ^ 2)⁻¹ - ∑ i ∈ Finset.range 1, (i : ℝ) * ((1 - q) * q ^ i)) := by
    rwa [hfin, sub_zero]
  have hshift := (hasSum_nat_add_iff' 1 (f := fun j : ℕ => (j : ℝ) * ((1 - q) * q ^ j))).mp h2''
  have hval : (1 - q) * q * ((1 - q) ^ 2)⁻¹ = q / (1 - q) := by
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    field_simp [hne]
  rw [hval] at hshift
  exact hshift

lemma hasSum_geom_sq_mean {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun j : ℕ => (j : ℝ) ^ 2 * ((1 - q) * q ^ j)) (q * (1 + q) / (1 - q) ^ 2) := by
  have hgeom_C : HasSum (fun j : ℕ => (q : ℂ) ^ j) (1 - (q : ℂ))⁻¹ :=
    hasSum_geometric_of_norm_lt_one (ξ := (q : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg hq0]; exact hq1)
  have hgeom_abs : Summable (fun j : ℕ => ‖(q : ℂ) ^ j‖) := by
    simp_rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0]
    exact summable_geometric_of_lt_one hq0 hq1
  have h1_C : HasSum (fun j : ℕ => (((j : ℝ) + 1 : ℝ) : ℂ) * (q : ℂ) ^ j) ((1 - (q : ℂ)) ^ 2)⁻¹ := by
    have hC := hasSum_cauchy_nat hgeom_C hgeom_C hgeom_abs hgeom_abs
    rw [← sq, inv_pow] at hC
    refine hC.congr_fun fun k => ?_
    have hterm : ∀ j ∈ Finset.range (k + 1), (q : ℂ) ^ j * (q : ℂ) ^ (k - j) = (q : ℂ) ^ k := by
      intro j hj; rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have h1_abs : Summable (fun j : ℕ => ‖(((j : ℝ) + 1 : ℝ) : ℂ) * (q : ℂ) ^ j‖) := by
    have hre := Complex.reCLM.summable h1_C.summable
    refine hre.congr fun j => ?_
    change ((((j : ℝ) + 1 : ℝ) : ℂ) * (q : ℂ) ^ j).re = ‖(((j : ℝ) + 1 : ℝ) : ℂ) * (q : ℂ) ^ j‖
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2_C := hasSum_cauchy_nat hgeom_C h1_C hgeom_abs h1_abs
  have h2_re := Complex.reCLM.hasSum h2_C
  have htri : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (((k - j : ℕ) : ℝ) + 1) =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ']
      have hstep : ∀ j ∈ Finset.range (m + 1),
          (((m + 1 - (j + 1) : ℕ) : ℝ) + 1) = (((m - j : ℕ) : ℝ) + 1) := by
        intro j _; simp [Nat.succ_sub_succ]
      rw [Finset.sum_congr rfl hstep, ih]
      simp only [Nat.sub_zero]; push_cast; ring
  have h2_term : ∀ k : ℕ,
      Complex.reCLM (∑ j ∈ Finset.range (k + 1), (q : ℂ) ^ j * ((((k - j : ℕ) : ℝ) + 1 : ℝ) : ℂ) * (q : ℂ) ^ (k - j)) =
        (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * q ^ k := by
    intro k
    have hsum : (∑ j ∈ Finset.range (k + 1), (q : ℂ) ^ j * ((((k - j : ℕ) : ℝ) + 1 : ℝ) : ℂ) * (q : ℂ) ^ (k - j)) =
        ((∑ j ∈ Finset.range (k + 1), (((k - j : ℕ) : ℝ) + 1) : ℝ) : ℂ) * (q : ℂ) ^ k := by
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hp : (q : ℂ) ^ j * (q : ℂ) ^ (k - j) = (q : ℂ) ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hjk]
      calc (q : ℂ) ^ j * ((((k - j : ℕ) : ℝ) + 1 : ℝ) : ℂ) * (q : ℂ) ^ (k - j)
          = ((((k - j : ℕ) : ℝ) + 1 : ℝ) : ℂ) * ((q : ℂ) ^ j * (q : ℂ) ^ (k - j)) := by ring
        _ = ((((k - j : ℕ) : ℝ) + 1 : ℝ) : ℂ) * (q : ℂ) ^ k := by rw [hp]
    rw [hsum, htri k]
    change (((((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 : ℝ) : ℂ) * (q : ℂ) ^ k).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2_rhs : Complex.reCLM ((1 - (q : ℂ))⁻¹ * ((1 - (q : ℂ)) ^ 2)⁻¹) = ((1 - q) ^ 3)⁻¹ := by
    have : (1 - (q : ℂ))⁻¹ * ((1 - (q : ℂ)) ^ 2)⁻¹ = ((((1 - q) ^ 3)⁻¹ : ℝ) : ℂ) := by
      have hr : (1 - q)⁻¹ * ((1 - q) ^ 2)⁻¹ = ((1 - q) ^ 3)⁻¹ := by
        rw [show (1 - q) ^ 3 = (1 - q) * (1 - q) ^ 2 by ring, mul_inv]
      exact_mod_cast hr
    rw [this]; exact Complex.ofReal_re _
  have h2 : HasSum (fun k : ℕ => (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) * q ^ k) (((1 - q) ^ 3)⁻¹) := by
    rw [h2_rhs] at h2_re
    refine h2_re.congr_fun fun k => ?_
    simpa only [mul_assoc] using (h2_term k).symm
  have hmean := hasSum_geom_mean hq0 hq1
  have hsq_shift : HasSum (fun j : ℕ => (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1)) * ((1 - q) * q ^ (j + 1)))
      (2 * q / (1 - q) ^ 2) := by
    have h := h2.mul_left (2 * (1 - q) * q)
    have hval : 2 * (1 - q) * q * ((1 - q) ^ 3)⁻¹ = 2 * q / (1 - q) ^ 2 := by
      have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
      field_simp [hne]
    rw [hval] at h
    refine h.congr_fun fun j => ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
  have h3 : HasSum (fun k : ℕ => ((k : ℝ) * ((k : ℝ) + 1)) * ((1 - q) * q ^ k)) (2 * q / (1 - q) ^ 2) := by
    have h0 : ∑ i ∈ Finset.range 1, ((i : ℝ) * ((i : ℝ) + 1)) * ((1 - q) * q ^ i) = 0 := by simp
    have hsq_shift' : HasSum (fun j : ℕ => (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1)) * ((1 - q) * q ^ (j + 1)))
        (2 * q / (1 - q) ^ 2 - ∑ i ∈ Finset.range 1, ((i : ℝ) * ((i : ℝ) + 1)) * ((1 - q) * q ^ i)) := by
      rwa [h0, sub_zero]
    exact (hasSum_nat_add_iff' 1 (f := fun k : ℕ => ((k : ℝ) * ((k : ℝ) + 1)) * ((1 - q) * q ^ k))).mp hsq_shift'
  have hfin := h3.sub hmean
  have hval : 2 * q / (1 - q) ^ 2 - q / (1 - q) = q * (1 + q) / (1 - q) ^ 2 := by
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    field_simp [hne]; ring
  rw [hval] at hfin
  refine hfin.congr_fun fun k => ?_; ring

/-- Mean and second moment under Cauchy convolution of nonnegative discrete distributions. -/
lemma conv_moments {p r : ℕ → ℝ} {μp μr vp vr : ℝ}
    (hp0 : ∀ n, 0 ≤ p n) (hr0 : ∀ n, 0 ≤ r n)
    (hp1 : HasSum p 1) (hr1 : HasSum r 1)
    (hpm : HasSum (fun n : ℕ => (n : ℝ) * p n) μp) (hrm : HasSum (fun n : ℕ => (n : ℝ) * r n) μr)
    (hp2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * p n) (vp + μp ^ 2))
    (hr2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * r n) (vr + μr ^ 2)) :
    let conv := fun k : ℕ => ∑ j ∈ Finset.range (k + 1), p j * r (k - j)
    HasSum conv 1 ∧
    HasSum (fun k : ℕ => (k : ℝ) * conv k) (μp + μr) ∧
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * conv k) ((vp + vr) + (μp + μr) ^ 2) := by
  intro conv
  have hp_abs : Summable (fun n : ℕ => ‖(p n : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hp0 _)] using hp1.summable
  have hr_abs : Summable (fun n : ℕ => ‖(r n : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hr0 _)] using hr1.summable
  have hpm_abs : Summable (fun n : ℕ => ‖(((n : ℝ) * p n : ℝ) : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp0 _))] using hpm.summable
  have hrm_abs : Summable (fun n : ℕ => ‖(((n : ℝ) * r n : ℝ) : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hr0 _))] using hrm.summable
  have hp2_abs : Summable (fun n : ℕ => ‖(((n : ℝ) ^ 2 * p n : ℝ) : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp0 _))] using hp2.summable
  have hr2_abs : Summable (fun n : ℕ => ‖(((n : ℝ) ^ 2 * r n : ℝ) : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hr0 _))] using hr2.summable
  have cauchy_real : ∀ {a b : ℕ → ℝ} {A B : ℝ},
      HasSum a A → HasSum b B →
      Summable (fun n : ℕ => ‖(a n : ℂ)‖) → Summable (fun n : ℕ => ‖(b n : ℂ)‖) →
      HasSum (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), a j * b (k - j)) (A * B) := by
    intro a b A B ha hb ha_abs hb_abs
    have hC := hasSum_cauchy_nat (Complex.ofRealCLM.hasSum ha) (Complex.ofRealCLM.hasSum hb) ha_abs hb_abs
    have hre := Complex.reCLM.hasSum hC
    simp only [Complex.ofRealCLM_apply] at hre
    have hAB : Complex.reCLM ((A : ℂ) * (B : ℂ)) = A * B := by
      rw [← Complex.ofReal_mul]; exact Complex.ofReal_re _
    rw [hAB] at hre
    refine hre.congr_fun fun k => ?_
    change _ = (∑ j ∈ Finset.range (k + 1), (a j : ℂ) * (b (k - j) : ℂ)).re
    have hs : (∑ j ∈ Finset.range (k + 1), (a j : ℂ) * (b (k - j) : ℂ)) =
        ((∑ j ∈ Finset.range (k + 1), a j * b (k - j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun j _ => by rw [Complex.ofReal_mul]
    rw [hs, Complex.ofReal_re]
  refine ⟨?_, ?_, ?_⟩
  · simpa using cauchy_real hp1 hr1 hp_abs hr_abs
  · have hA := cauchy_real hpm hr1 hpm_abs hr_abs
    have hB := cauchy_real hp1 hrm hp_abs hrm_abs
    have hAB := hA.add hB
    rw [mul_one, one_mul] at hAB
    refine hAB.congr_fun fun k => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : (k : ℝ) = (j : ℝ) + ((k - j : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hjk).symm
    rw [hcast]; ring
  · have hA := cauchy_real hp2 hr1 hp2_abs hr_abs
    have hB := cauchy_real hp1 hr2 hp_abs hr2_abs
    have hM := (cauchy_real hpm hrm hpm_abs hrm_abs).mul_left 2
    have hAll := (hA.add hB).add hM
    have hval : (vp + μp ^ 2) * 1 + 1 * (vr + μr ^ 2) + 2 * (μp * μr) =
        (vp + vr) + (μp + μr) ^ 2 := by ring
    rw [hval] at hAll
    refine hAll.congr_fun fun k => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : (k : ℝ) = (j : ℝ) + ((k - j : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hjk).symm
    rw [hcast]; ring

/-- Normalized subset distribution `p0Sub` and its exact mean and variance. -/
def p0Sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℝ) (k : ℕ) : ℝ :=
  (∏ x ∈ s, (1 - q x)) * W0Sub s q k

lemma p0Sub_moments {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℝ)
    (hq0 : ∀ x ∈ s, 0 ≤ q x) (hq1 : ∀ x ∈ s, q x < 1) :
    HasSum (p0Sub s q) 1 ∧
    HasSum (fun k : ℕ => (k : ℝ) * p0Sub s q k) (∑ x ∈ s, q x / (1 - q x)) ∧
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * p0Sub s q k)
      ((∑ x ∈ s, q x / (1 - q x) ^ 2) + (∑ x ∈ s, q x / (1 - q x)) ^ 2) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · have hf : p0Sub (∅ : Finset ι) q = fun k : ℕ => if k = 0 then (1 : ℝ) else 0 := by
        funext k; simp [p0Sub, W0Sub_empty]
      rw [hf]; exact hasSum_ite_eq 0 (1 : ℝ)
    · simp only [p0Sub, Finset.prod_empty, one_mul, W0Sub_empty, Finset.sum_empty]
      have h0 : (fun k : ℕ => (k : ℝ) * (if k = 0 then (1 : ℝ) else 0)) = fun _ => 0 := by
        funext k; split_ifs with h <;> simp [h]
      rw [h0]; exact hasSum_zero
    · simp only [p0Sub, Finset.prod_empty, one_mul, W0Sub_empty, Finset.sum_empty, sq, mul_zero, add_zero]
      have h0 : (fun k : ℕ => (k : ℝ) * (k : ℝ) * (if k = 0 then (1 : ℝ) else 0)) = fun _ => 0 := by
        funext k; split_ifs with h <;> simp [h]
      rw [h0]; exact hasSum_zero
  | @insert a s ha ih =>
    have hqa0 : 0 ≤ q a := hq0 a (Finset.mem_insert_self a s)
    have hqa1 : q a < 1 := hq1 a (Finset.mem_insert_self a s)
    have hqs0 : ∀ x ∈ s, 0 ≤ q x := fun x hx => hq0 x (Finset.mem_insert_of_mem hx)
    have hqs1 : ∀ x ∈ s, q x < 1 := fun x hx => hq1 x (Finset.mem_insert_of_mem hx)
    obtain ⟨hs1, hsm, hs2⟩ := ih hqs0 hqs1
    have hga1 : HasSum (fun j : ℕ => (1 - q a) * q a ^ j) 1 := by
      have h := (hasSum_geometric_of_lt_one hqa0 hqa1).mul_left (1 - q a)
      rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hqa1.ne')] at h
    have hgam : HasSum (fun j : ℕ => (j : ℝ) * ((1 - q a) * q a ^ j)) (q a / (1 - q a)) :=
      hasSum_geom_mean hqa0 hqa1
    have hga2 : HasSum (fun j : ℕ => (j : ℝ) ^ 2 * ((1 - q a) * q a ^ j))
        (q a / (1 - q a) ^ 2 + (q a / (1 - q a)) ^ 2) := by
      have h := hasSum_geom_sq_mean hqa0 hqa1
      have heq : q a * (1 + q a) / (1 - q a) ^ 2 = q a / (1 - q a) ^ 2 + (q a / (1 - q a)) ^ 2 := by
        have hne : 1 - q a ≠ 0 := sub_ne_zero.mpr hqa1.ne'
        field_simp [hne]
      rwa [heq] at h
    have hconv := conv_moments
      (fun j => mul_nonneg (sub_nonneg.mpr hqa1.le) (pow_nonneg hqa0 j))
      (fun k => mul_nonneg (Finset.prod_nonneg fun x hx => sub_nonneg.mpr (hqs1 x hx).le)
        (W0Sub_nonneg s hqs0 k))
      hga1 hs1 hgam hsm hga2 hs2
    have hfun : ∀ k : ℕ, p0Sub (insert a s) q k =
        ∑ j ∈ Finset.range (k + 1), ((1 - q a) * q a ^ j) * ((∏ i ∈ s, (1 - q i)) * W0Sub s q (k - j)) := by
      intro k
      rw [p0Sub, Finset.prod_insert ha, W0Sub_insert ha q k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨hconv.1.congr_fun hfun,
      hconv.2.1.congr_fun fun k => congr_arg ((k : ℝ) * ·) (hfun k),
      hconv.2.2.congr_fun fun k => congr_arg (((k : ℝ) ^ 2) * ·) (hfun k)⟩

lemma p0Sub_univ_eq_p0 (l : ℕ) (t : ℝ) (k : ℕ) :
    p0Sub (Finset.univ : Finset (NonzeroX l)) (fun x => modeQ l t x.1) k = p0 l t k := by
  rw [p0Sub, p0, W0_eq_W0Sub, Zstar, div_eq_inv_mul, Finset.prod_inv_distrib]
  simp only [inv_inv]

lemma hasSum_p0_mean {l : ℕ} {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => (k : ℝ) * p0 l t k) (m0 l t) := by
  have h := (p0Sub_moments (Finset.univ : Finset (NonzeroX l)) (fun x => modeQ l t x.1)
    (fun x _ => (modeQ_pos l t x.1).le) (fun x _ => modeQ_lt_one ht x.2)).2.1
  rw [m0_eq_sum_modeQ]
  exact h.congr_fun fun k => by rw [p0Sub_univ_eq_p0]

lemma hasSum_p0_var {l : ℕ} {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => ((k : ℝ) - m0 l t) ^ 2 * p0 l t k) (var0 l t) := by
  have h := p0Sub_moments (Finset.univ : Finset (NonzeroX l)) (fun x => modeQ l t x.1)
    (fun x _ => (modeQ_pos l t x.1).le) (fun x _ => modeQ_lt_one ht x.2)
  have h1 : HasSum (p0 l t) 1 := h.1.congr_fun (fun k => (p0Sub_univ_eq_p0 l t k).symm)
  have hm : HasSum (fun k : ℕ => (k : ℝ) * p0 l t k) (m0 l t) := by
    rw [m0_eq_sum_modeQ]; exact h.2.1.congr_fun fun k => by rw [p0Sub_univ_eq_p0]
  have h2 : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * p0 l t k) (var0 l t + (m0 l t) ^ 2) := by
    rw [m0_eq_sum_modeQ]; exact h.2.2.congr_fun fun k => by rw [p0Sub_univ_eq_p0]
  have hcomb := (h2.sub (hm.mul_left (2 * m0 l t))).add (h1.mul_left ((m0 l t) ^ 2))
  have hrhs : var0 l t + m0 l t ^ 2 - 2 * m0 l t * m0 l t + m0 l t ^ 2 * 1 = var0 l t := by ring
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun k => ?_; ring

/-! ### Uniform bounds on `var0`, `Zstar`, and exponential tails of `p0` -/

lemma sum_int_rpow_neg_four_lt :
    Summable (fun k : Fin 3 → ℤ => if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) := by
  have h1d : Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ (-(4 : ℝ) / 3))) := by
    have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ (-(4 : ℝ) / 3))) := by
      have h : Summable (fun n : ℕ => ((n : ℝ) ^ (-(4 : ℝ) / 3))) :=
        Real.summable_nat_rpow.mpr (by norm_num : (-(4 : ℝ) / 3) < -1)
      have hsh : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 3))) :=
        (summable_nat_add_iff 1).mpr h
      exact hsh.congr fun n => by push_cast; rw [add_comm]
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp⟩
  have h3d : Summable (fun k : Fin 3 → ℤ => ∏ i : Fin 3, (1 + |(k i : ℝ)|) ^ (-(4 : ℝ) / 3)) := by
    let e : (Fin 3 → ℤ) ≃ ℤ × (ℤ × ℤ) :=
      { toFun := fun k => (k 0, (k 1, k 2))
        invFun := fun p i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
        left_inv := fun k => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    set φ : ℤ → ℝ := fun n => (1 + |(n : ℝ)|) ^ (-(4 : ℝ) / 3)
    have hφ_nn : ∀ n : ℤ, 0 ≤ φ n := fun n => by dsimp [φ]; positivity
    have h1d_norm : Summable (fun n : ℤ => ‖φ n‖) :=
      h1d.congr fun n => (Real.norm_of_nonneg (hφ_nn n)).symm
    have h2 : Summable (fun p : ℤ × ℤ => φ p.1 * φ p.2) :=
      summable_mul_of_summable_norm (f := φ) (g := φ) h1d_norm h1d_norm
    have h2_norm : Summable (fun p : ℤ × ℤ => ‖φ p.1 * φ p.2‖) :=
      h2.congr fun p => (Real.norm_of_nonneg (mul_nonneg (hφ_nn p.1) (hφ_nn p.2))).symm
    have h3 : Summable (fun p : ℤ × (ℤ × ℤ) => φ p.1 * (φ p.2.1 * φ p.2.2)) :=
      summable_mul_of_summable_norm (f := φ) (g := fun q : ℤ × ℤ => φ q.1 * φ q.2) h1d_norm h2_norm
    have hcomp := h3.comp_injective e.injective
    refine hcomp.congr fun k => ?_
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Fin.prod_univ_three, φ]; ring
  refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
    (fun k => ?_) (h3d.mul_left (16 : ℝ))
  split_ifs with hk
  · positivity
  · set S : ℝ := ∑ i : Fin 3, (k i : ℝ) ^ 2
    have hS1 : 1 ≤ S := by
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, k i ≠ 0 := by
        by_contra hall; push Not at hall; exact hk (funext hall)
      have h1 : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ (k i) ^ 2 := by
          have := pow_ne_zero 2 hi; have := sq_nonneg (k i); omega
        exact_mod_cast this
      exact h1.trans (Finset.single_le_sum (f := fun j : Fin 3 => (k j : ℝ) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    have hSpos : 0 < S := by linarith
    have hfac : ∀ i : Fin 3, 1 + |(k i : ℝ)| ≤ 2 * Real.sqrt S := by
      intro i
      have hki : |(k i : ℝ)| ≤ Real.sqrt S := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin 3 => (k j : ℝ) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
      have h1s : 1 ≤ Real.sqrt S := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hS1
      linarith
    have hprod_le : (∏ i : Fin 3, (1 + |(k i : ℝ)|)) ≤ 8 * S ^ ((3 : ℝ) / 2) := by
      calc ∏ i : Fin 3, (1 + |(k i : ℝ)|)
          ≤ ∏ _i : Fin 3, (2 * Real.sqrt S) := by
            gcongr with i _
            exact hfac i
        _ = (2 * Real.sqrt S) ^ 3 := by simp
        _ = 8 * (Real.sqrt S) ^ 3 := by ring
        _ = 8 * S ^ ((3 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hSpos.le]; norm_num
    have hrpow : (∏ i : Fin 3, (1 + |(k i : ℝ)|)) ^ (-(4 : ℝ) / 3) ≥ (8 * S ^ ((3 : ℝ) / 2)) ^ (-(4 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos (Finset.prod_pos fun _ _ => by positivity) hprod_le (by norm_num)
    have h8 : (8 : ℝ) ^ (-(4 : ℝ) / 3) = 1 / 16 := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hrhs_eq : (8 * S ^ ((3 : ℝ) / 2)) ^ (-(4 : ℝ) / 3) = (1 / 16 : ℝ) * S ^ (-2 : ℤ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), h8, ← Real.rpow_mul hSpos.le]
      rw [show ((3 : ℝ) / 2) * (-(4 : ℝ) / 3) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    have hprod_pow : (∏ i : Fin 3, (1 + |(k i : ℝ)|)) ^ (-(4 : ℝ) / 3) =
        ∏ i : Fin 3, (1 + |(k i : ℝ)|) ^ (-(4 : ℝ) / 3) := by
      rw [Fin.prod_univ_three, Fin.prod_univ_three,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    rw [hrhs_eq] at hrpow
    rw [← hprod_pow]
    linarith

lemma exp_div_sub_one_sq_le {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 ≤ x ^ (-2 : ℤ) := by
  have hsinh : x ≤ Real.exp (x / 2) - Real.exp (-(x / 2)) := by
    have hmon : MonotoneOn (fun y : ℝ => Real.exp y - Real.exp (-y) - 2 * y) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).sub
          (continuous_const.mul continuous_id)).continuousOn
      · exact ((Real.differentiable_exp.sub (Real.differentiable_exp.comp differentiable_neg)).sub
          ((differentiable_const _).mul differentiable_id)).differentiableOn
      · intro y _
        have hd : HasDerivAt (fun s : ℝ => Real.exp s - Real.exp (-s) - 2 * s)
            (Real.exp y + Real.exp (-y) - 2) y := by
          have d1 : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp y) y := Real.hasDerivAt_exp y
          have d2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-y) * (-1)) y :=
            HasDerivAt.comp y (Real.hasDerivAt_exp (-y)) (hasDerivAt_neg y)
          have d3 : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) y := (hasDerivAt_id y).const_mul 2
          convert (d1.fun_sub d2).fun_sub d3 using 1; ring
        rw [hd.deriv, Real.exp_neg]
        have hpos' : 0 < Real.exp y := Real.exp_pos y
        have : Real.exp y + (Real.exp y)⁻¹ - 2 = (Real.exp y - 1) ^ 2 / Real.exp y := by
          field_simp [hpos'.ne']; ring
        rw [this]; positivity
    have h0 := hmon (Set.mem_Ici.mpr le_rfl) (by linarith : (0 : ℝ) ≤ x / 2) (by linarith)
    simp at h0; linarith
  have heq2 : Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 =
      ((Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2)⁻¹ := by
    have hpos' : Real.exp (x / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hne : Real.exp (-x) = (Real.exp (-(x / 2))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have : Real.exp (-(x / 2)) = (Real.exp (x / 2))⁻¹ := Real.exp_neg _
    rw [hne, this]
    field_simp [hpos']
  rw [heq2, zpow_neg, zpow_ofNat]
  exact inv_anti₀ (pow_pos hx 2) (by nlinarith)

lemma var0_uniform_bound :
    ∃ CV : ℝ, 0 < CV ∧ ∀ (l : ℕ) (t : ℝ), 0 < t →
      (t / R l ^ 2) ^ 2 * var0 l t ≤ CV := by
  set S4 := ∑' k : Fin 3 → ℤ, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)
  refine ⟨S4 / 64 + 1, by
    have hnn : 0 ≤ S4 := tsum_nonneg fun k => by split_ifs <;> positivity
    linarith, ?_⟩
  intro l t ht
  set u := t / R l ^ 2
  have hu : 0 < u := div_pos ht (pow_pos (R_pos l) 2)
  have hsum : u ^ 2 * var0 l t ≤
      (1 / 64 : ℝ) * ∑ x : NonzeroX l, (cSq l x.1) ^ (-2 : ℤ) := by
    rw [var0, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have htx : 0 < t * en l x.1 := mul_pos ht (en_pos x.2)
    have h1 : modeQ l t x.1 / (1 - modeQ l t x.1) ^ 2 ≤ (t * en l x.1) ^ (-2 : ℤ) := by
      have h1' := exp_div_sub_one_sq_le htx
      rw [modeQ, neg_mul]
      exact h1'
    have h2 : 8 * u * cSq l x.1 ≤ t * en l x.1 := by
      have hen := en_ge_cSq l x.1
      have hR : R l ≠ 0 := (R_pos l).ne'
      have : 8 * u * cSq l x.1 = t * (8 * cSq l x.1 / R l ^ 2) := by
        dsimp [u]; field_simp [hR]
      rw [this]
      exact mul_le_mul_of_nonneg_left hen ht.le
    have hpos8 : 0 < 8 * u * cSq l x.1 := by have := cSq_ge_one x.2; positivity
    have h3 : (t * en l x.1) ^ (-2 : ℤ) ≤ (8 * u * cSq l x.1) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
      exact inv_anti₀ (pow_pos hpos8 2) (pow_le_pow_left₀ hpos8.le h2 2)
    have h4 : u ^ 2 * (8 * u * cSq l x.1) ^ (-2 : ℤ) = (1 / 64 : ℝ) * (cSq l x.1) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
      field_simp [hu.ne']; ring
    calc u ^ 2 * (modeQ l t x.1 / (1 - modeQ l t x.1) ^ 2)
        ≤ u ^ 2 * (t * en l x.1) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
      _ ≤ u ^ 2 * (8 * u * cSq l x.1) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
      _ = (1 / 64 : ℝ) * (cSq l x.1) ^ (-2 : ℤ) := h4
  have hts : (∑ x : NonzeroX l, (cSq l x.1) ^ (-2 : ℤ)) ≤ S4 := by
    let f : (Fin 3 → ℤ) → ℝ := fun k => if k = 0 then 0 else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)
    let g : NonzeroX l → (Fin 3 → ℤ) := fun x => cVec l x.1
    let img : Finset (Fin 3 → ℤ) := Finset.univ.image g
    have hinj : Function.Injective g := fun x y h => Subtype.ext (cVec_injective l h)
    have hEq : (∑ x : NonzeroX l, (cSq l x.1) ^ (-2 : ℤ)) = ∑ k ∈ img, f k := by
      rw [Finset.sum_image (f := f) (fun x _ y _ h => hinj h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hne : g x ≠ 0 := mt (cVec_eq_zero_iff l x.1).mp x.2
      simp only [f, hne, ↓reduceIte, g, cSq]
    rw [hEq]
    exact sum_int_rpow_neg_four_lt.sum_le_tsum img (fun k _ => by dsimp [f]; split_ifs <;> positivity)
  linarith

end
end Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit
