import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash

/-! ## Section 3: Unit Flows on `Z^d` and Finite Torus + Riesz Convolution Bounds -/

/-! ### 3.1 Positive-Orthant Unit Flow on `Z^d` -/

def divZ (d : ℕ) (F : ZPt d × Fin d → ℝ) (x : ZPt d) : ℝ := ∑ j : Fin d, (F (x, j) - F (x - eVec d j, j))

noncomputable def orthantFlow (d : ℕ) (y : ZPt d) (e : ZPt d × Fin d) : ℝ :=
  if ∀ i : Fin d, y i ≤ e.1 i then
    let v : Fin d → ℕ := fun i => (e.1 i - y i).toNat
    let n : ℕ := ∑ i : Fin d, v i
    (((v e.2 + 1 : ℕ) : ℝ) / ((n + d : ℕ) : ℝ)) / (Nat.choose (n + d - 1) (d - 1) : ℝ)
  else 0

lemma orthantFlow_nonneg (d : ℕ) (y : ZPt d) (e : ZPt d × Fin d) : 0 ≤ orthantFlow d y e := by
  unfold orthantFlow; split_ifs <;> positivity

private lemma choose_orthant_id {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (n + d - 1) * Nat.choose (n + d - 2) (d - 1) = n * Nat.choose (n + d - 1) (d - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn; obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [show n' + 1 + (d' + 1) - 1 = n' + d' + 1 by omega, show n' + 1 + (d' + 1) - 2 = n' + d' by omega, show d' + 1 - 1 = d' by omega]
  have h1 := Nat.choose_mul_factorial_mul_factorial (show d' ≤ n' + d' by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show d' ≤ n' + d' + 1 by omega)
  rw [show n' + d' - d' = n' by omega] at h1
  rw [show n' + d' + 1 - d' = n' + 1 by omega, Nat.factorial_succ (n' + d'), Nat.factorial_succ n'] at h2
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos d') (Nat.factorial_pos n'))
  calc (n' + d' + 1) * (n' + d').choose d' * (d'.factorial * n'.factorial)
      = (n' + d' + 1) * ((n' + d').choose d' * d'.factorial * n'.factorial) := by ring
    _ = (n' + d' + 1) * (n' + d').factorial := by rw [h1]
    _ = (n' + d' + 1).choose d' * d'.factorial * ((n' + 1) * n'.factorial) := h2.symm
    _ = (n' + 1) * (n' + d' + 1).choose d' * (d'.factorial * n'.factorial) := by ring

theorem divZ_orthantFlow {d : ℕ} (hd : 1 ≤ d) (y x : ZPt d) :
    divZ d (orthantFlow d y) x = if x = y then 1 else 0 := by
  unfold divZ; by_cases horth : ∀ i : Fin d, y i ≤ x i
  · set v : Fin d → ℕ := fun i => (x i - y i).toNat; set n : ℕ := ∑ i : Fin d, v i
    have hv_cast : ∀ i : Fin d, (v i : ℤ) = x i - y i := fun i => Int.toNat_of_nonneg (by have := horth i; omega)
    have hch_pos : 0 < Nat.choose (n + d - 1) (d - 1) := Nat.choose_pos (by omega)
    have hout : ∑ j : Fin d, orthantFlow d y (x, j) = 1 / (Nat.choose (n + d - 1) (d - 1) : ℝ) := by
      have h1 : ∀ j : Fin d, orthantFlow d y (x, j) =
          (((v j + 1 : ℕ) : ℝ) / ((n + d : ℕ) : ℝ)) / (Nat.choose (n + d - 1) (d - 1) : ℝ) := fun j => by
        simp [orthantFlow, horth, v, n]
      simp_rw [h1, ← sum_div]
      have hsum : ∑ j : Fin d, ((v j + 1 : ℕ) : ℝ) = ((n + d : ℕ) : ℝ) := by
        simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_sum, n]
      rw [hsum, div_self (Nat.cast_ne_zero.mpr (by omega))]
    rw [sum_sub_distrib, hout]; by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      have hn0 : n = 0 := sum_eq_zero (fun i _ => by simp [v])
      have hin0 : ∑ j : Fin d, orthantFlow d x (x - eVec d j, j) = 0 := sum_eq_zero (fun j _ => by
        unfold orthantFlow; have hnot : ¬ ∀ i : Fin d, x i ≤ (x - eVec d j) i := fun h => by have := h j; simp [eVec] at this
        simp only [hnot, ↓reduceIte])
      rw [hin0, sub_zero, hn0, Nat.zero_add, Nat.choose_self, Nat.cast_one, div_one]
    · simp only [hxy, ↓reduceIte]
      have hn_pos : 1 ≤ n := by
        by_contra hn0; have h0 : n = 0 := by omega
        apply hxy; ext i; have := hv_cast i; have := (sum_eq_zero_iff.mp h0) i (mem_univ i); omega
      have hin_term : ∀ j : Fin d, orthantFlow d y (x - eVec d j, j) =
          ((v j : ℝ) / ((n + d - 1 : ℕ) : ℝ)) / (Nat.choose (n + d - 2) (d - 1) : ℝ) := fun j => by
        unfold orthantFlow; by_cases hvj : 1 ≤ v j
        · have horth' : ∀ i : Fin d, y i ≤ (x - eVec d j) i := fun i => by
            by_cases hij : i = j
            · subst hij; simp only [Pi.sub_apply, eVec, ↓reduceIte]; have := hv_cast i; omega
            · simp [eVec, hij, horth i]
          have hv' : ∀ i : Fin d, ((x - eVec d j) i - y i).toNat = if i = j then v i - 1 else v i := fun i => by
            by_cases hij : i = j
            · subst hij; simp only [Pi.sub_apply, eVec, ↓reduceIte]; have := hv_cast i; omega
            · simp [eVec, hij, v]
          have hsum' : ∑ i : Fin d, ((x - eVec d j) i - y i).toNat = n - 1 := by
            simp_rw [hv']
            have hadd : (∑ i : Fin d, if i = j then v i - 1 else v i) + 1 = ∑ i : Fin d, v i := by
              rw [← add_sum_erase univ _ (mem_univ j)]; conv_rhs => rw [← add_sum_erase univ _ (mem_univ j)]
              have hc : ∑ i ∈ univ.erase j, (if i = j then v i - 1 else v i) = ∑ i ∈ univ.erase j, v i :=
                sum_congr rfl (fun i hi => by simp [(mem_erase.mp hi).1])
              simp only [↓reduceIte, hc]; omega
            omega
          split_ifs with h
          · dsimp only
            rw [hsum', hv' j, show (if j = j then v j - 1 else v j) = v j - 1 by simp,
              show v j - 1 + 1 = v j by omega, show n - 1 + d = n + d - 1 by omega,
              show n + d - 1 - 1 = n + d - 2 by omega]
          · exact absurd horth' h
        · have hnot : ¬ ∀ i : Fin d, y i ≤ (x - eVec d j) i := fun h => by
            have hj := h j; have hvc := hv_cast j
            simp only [Pi.sub_apply, eVec, ↓reduceIte] at hj; omega
          split_ifs with h
          · exact absurd h hnot
          · simp [show v j = 0 by omega]
      simp_rw [hin_term, ← sum_div, ← Nat.cast_sum]
      have hch2_pos : 0 < Nat.choose (n + d - 2) (d - 1) := Nat.choose_pos (by omega)
      have hid : ((n + d - 1 : ℕ) : ℝ) * (Nat.choose (n + d - 2) (d - 1) : ℝ) =
          (n : ℝ) * (Nat.choose (n + d - 1) (d - 1) : ℝ) := by exact_mod_cast choose_orthant_id hn_pos hd
      have heq : ((n : ℝ) / ((n + d - 1 : ℕ) : ℝ)) / (Nat.choose (n + d - 2) (d - 1) : ℝ) =
          1 / (Nat.choose (n + d - 1) (d - 1) : ℝ) := by
        rw [div_div, div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hch2_pos)))
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hch_pos)), hid]; ring
      change 1 / (Nat.choose (n + d - 1) (d - 1) : ℝ) - ((n : ℝ) / ((n + d - 1 : ℕ) : ℝ)) / (Nat.choose (n + d - 2) (d - 1) : ℝ) = 0
      linarith
  · have hxy : x ≠ y := fun h => horth (fun i => by rw [h])
    simp only [hxy, ↓reduceIte]
    have hnot_prev : ∀ j : Fin d, ¬ ∀ i : Fin d, y i ≤ (x - eVec d j) i := fun j h => horth (fun i => by
      have hi := h i; by_cases hij : i = j
      · subst hij; simp only [Pi.sub_apply, eVec, ↓reduceIte] at hi; omega
      · simpa [eVec, hij] using hi)
    exact sum_eq_zero (fun j _ => by unfold orthantFlow; simp only [horth, hnot_prev j, ↓reduceIte, sub_self])

private lemma pow_le_factorial_mul_choose (k n : ℕ) : (n + 1) ^ k ≤ k.factorial * Nat.choose (n + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + k by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n + (k + 1) by omega)
    rw [show n + k - k = n by omega] at h1
    rw [show n + (k + 1) - (k + 1) = n by omega, show n + (k + 1) = n + k + 1 by omega, Nat.factorial_succ (n + k)] at h2
    have hstep : (k + 1).factorial * (n + k + 1).choose (k + 1) = (n + k + 1) * (k.factorial * (n + k).choose k) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
      calc (k + 1).factorial * (n + k + 1).choose (k + 1) * n.factorial
          = (n + k + 1).choose (k + 1) * (k + 1).factorial * n.factorial := by ring
        _ = (n + k + 1) * (n + k).factorial := h2
        _ = (n + k + 1) * ((n + k).choose k * k.factorial * n.factorial) := by rw [h1]
        _ = _ := by ring
    rw [show n + (k + 1) = n + k + 1 by omega, hstep, pow_succ']; exact Nat.mul_le_mul (by omega) ih

def C_flow (d : ℕ) : ℝ := ((d - 1).factorial : ℝ)
lemma C_flow_pos (d : ℕ) : 0 < C_flow d := Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem abs_orthantFlow_le {d : ℕ} (hd : 1 ≤ d) (y : ZPt d) (e : ZPt d × Fin d) :
    |orthantFlow d y e| ≤ C_flow d * (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ)) := by
  rw [abs_of_nonneg (orthantFlow_nonneg d y e)]; unfold orthantFlow; split_ifs with horth
  · set v : Fin d → ℕ := fun i => (e.1 i - y i).toNat; set n : ℕ := ∑ i : Fin d, v i
    have hfrac : ((v e.2 + 1 : ℕ) : ℝ) / ((n + d : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (by omega))]
      have := single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ e.2)
      exact_mod_cast (show v e.2 + 1 ≤ n + d by omega)
    have hdist_le : linfDist e.1 y ≤ n := (linfDist_le_iff _ _ _).mpr (fun i => by
      have h1 : (e.1 i - y i).natAbs = v i := by
        have := Int.toNat_of_nonneg (show 0 ≤ e.1 i - y i by have := horth i; omega); dsimp only [v]; omega
      rw [h1]; exact single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i))
    have hch_pos : (0 : ℝ) < (Nat.choose (n + d - 1) (d - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpow_nat : (1 + linfDist e.1 y) ^ (d - 1) ≤ (d - 1).factorial * Nat.choose (n + d - 1) (d - 1) := by
      have h1 := pow_le_factorial_mul_choose (d - 1) n; rw [show n + (d - 1) = n + d - 1 by omega] at h1
      exact le_trans (Nat.pow_le_pow_left (by omega) _) h1
    have hpow_R : (1 + (linfDist e.1 y : ℝ)) ^ (d - 1) ≤ C_flow d * (Nat.choose (n + d - 1) (d - 1) : ℝ) := by
      unfold C_flow; exact_mod_cast hpow_nat
    have hbase_pos : (0 : ℝ) < 1 + (linfDist e.1 y : ℝ) := by positivity
    have hrpow : (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ)) = ((1 + (linfDist e.1 y : ℝ)) ^ (d - 1))⁻¹ := by
      rw [show (1 : ℝ) - (d : ℝ) = -(((d - 1 : ℕ) : ℝ)) by rw [Nat.cast_sub hd, Nat.cast_one]; ring,
        Real.rpow_neg (le_of_lt hbase_pos), Real.rpow_natCast]
    have hinv : 1 / (Nat.choose (n + d - 1) (d - 1) : ℝ) ≤ C_flow d * (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ)) := by
      rw [hrpow, ← div_eq_mul_inv, div_le_div_iff₀ hch_pos (pow_pos hbase_pos _)]; linarith
    exact le_trans (div_le_div_of_nonneg_right hfrac (le_of_lt hch_pos)) hinv
  · exact mul_nonneg (le_of_lt (C_flow_pos d)) (Real.rpow_nonneg (by positivity) _)

/-! ### 3.2 Torus Distance and Dyadic Torus Unit Flow (Section 15.3) -/

abbrev TPt (d m : ℕ) : Type := Fin d → ZMod m
def eVecT (d m : ℕ) (j : Fin d) : TPt d m := fun i => if i = j then 1 else 0
def zmodDist (m : ℕ) (a : ZMod m) : ℕ := min a.val (-a).val
def torusDist (d m : ℕ) (x y : TPt d m) : ℕ := univ.sup (fun i => zmodDist m (x i - y i))
def divTorus (d m : ℕ) (J : TPt d m × Fin d → ℝ) (x : TPt d m) : ℝ :=
  ∑ j : Fin d, (J (x, j) - J (x - eVecT d m j, j))

lemma zmodDist_neg (m : ℕ) (a : ZMod m) : zmodDist m (-a) = zmodDist m a := by unfold zmodDist; rw [neg_neg, min_comm]
lemma zmodDist_zero (m : ℕ) : zmodDist m 0 = 0 := by simp [zmodDist]

lemma zmodDist_natCast_le (m : ℕ) [NeZero m] (k : ℕ) : zmodDist m (k : ZMod m) ≤ k := by
  have h1 : zmodDist m (k : ZMod m) ≤ (k : ZMod m).val := min_le_left _ _
  rw [ZMod.val_natCast] at h1; exact le_trans h1 (Nat.mod_le k m)

lemma zmodDist_intCast_le (m : ℕ) [NeZero m] (k : ℤ) : zmodDist m (k : ZMod m) ≤ k.natAbs := by
  by_cases hk : 0 ≤ k
  · rw [← Int.toNat_of_nonneg hk, Int.cast_natCast, Int.natAbs_natCast]; exact zmodDist_natCast_le m k.toNat
  · rw [← zmodDist_neg, ← Int.cast_neg, ← Int.natAbs_neg, ← Int.toNat_of_nonneg (show 0 ≤ -k by omega),
      Int.cast_natCast, Int.natAbs_natCast]; exact zmodDist_natCast_le m (-k).toNat

lemma exists_int_lift_zmodDist (m : ℕ) [NeZero m] (a : ZMod m) :
    ∃ k : ℤ, (k : ZMod m) = a ∧ k.natAbs = zmodDist m a := by
  unfold zmodDist; by_cases h : a.val ≤ (-a).val
  · exact ⟨(a.val : ℤ), by simp, by rw [Int.natAbs_natCast, min_eq_left h]⟩
  · exact ⟨-((-a).val : ℤ), by simp, by rw [Int.natAbs_neg, Int.natAbs_natCast, min_eq_right (le_of_not_ge h)]⟩

lemma zmodDist_add_le (m : ℕ) [NeZero m] (a b : ZMod m) : zmodDist m (a + b) ≤ zmodDist m a + zmodDist m b := by
  rcases exists_int_lift_zmodDist m a with ⟨ka, rfl, hka⟩
  rcases exists_int_lift_zmodDist m b with ⟨kb, rfl, hkb⟩
  rw [← Int.cast_add, ← hka, ← hkb]; exact le_trans (zmodDist_intCast_le m (ka + kb)) (Int.natAbs_add_le ka kb)

lemma torusDist_self (d m : ℕ) (x : TPt d m) : torusDist d m x x = 0 := by simp [torusDist, zmodDist_zero]
lemma torusDist_comm (d m : ℕ) (x y : TPt d m) : torusDist d m x y = torusDist d m y x := by
  unfold torusDist; congr 1; ext i; rw [← zmodDist_neg, neg_sub]

lemma torusDist_triangle (d m : ℕ) [NeZero m] (x y z : TPt d m) :
    torusDist d m x z ≤ torusDist d m x y + torusDist d m y z := by
  unfold torusDist; rw [Finset.sup_le_iff]; intro i _
  have h1 := le_sup (f := fun j => zmodDist m (x j - y j)) (mem_univ i)
  have h2 := le_sup (f := fun j => zmodDist m (y j - z j)) (mem_univ i)
  have h3 : zmodDist m (x i - z i) ≤ zmodDist m (x i - y i) + zmodDist m (y i - z i) := by
    rw [show x i - z i = (x i - y i) + (y i - z i) by ring]; exact zmodDist_add_le m _ _
  omega

lemma card_torusBall_le (d m : ℕ) [NeZero m] (z : TPt d m) (R : ℕ) :
    (univ.filter (fun x : TPt d m => torusDist d m x z ≤ R)).card ≤ (2 * R + 1) ^ d := by
  let fiber : Fin d → Finset (ZMod m) := fun i => (Icc (-(R : ℤ)) (R : ℤ)).image (fun k : ℤ => z i + (k : ZMod m))
  have hsub : univ.filter (fun x : TPt d m => torusDist d m x z ≤ R) ⊆ Fintype.piFinset fiber := fun x hx => by
    rw [Fintype.mem_piFinset]; intro i
    have hle := le_trans (le_sup (f := fun j => zmodDist m (x j - z j)) (mem_univ i)) (mem_filter.mp hx).2
    rcases exists_int_lift_zmodDist m (x i - z i) with ⟨k, hk, hka⟩
    exact mem_image.mpr ⟨k, mem_Icc.mpr (by omega), by rw [hk]; ring⟩
  calc (univ.filter (fun x : TPt d m => torusDist d m x z ≤ R)).card
      ≤ (Fintype.piFinset fiber).card := card_le_card hsub
    _ = ∏ i : Fin d, (fiber i).card := Fintype.card_piFinset fiber
    _ ≤ ∏ _i : Fin d, (2 * R + 1) := prod_le_prod (fun i _ => by
        calc (fiber i).card ≤ (Icc (-(R : ℤ)) (R : ℤ)).card := card_image_le
          _ = 2 * R + 1 := by rw [Int.card_Icc]; omega)
    _ = (2 * R + 1) ^ d := by simp

private noncomputable def unif1D (s r : ℕ) : ℝ := if r < s then 1 / (s : ℝ) else 0
private noncomputable def cdfDiff1D (s t r : ℕ) : ℝ :=
  ((min (r + 1) s : ℕ) : ℝ) / (s : ℝ) - ((min (r + 1) t : ℕ) : ℝ) / (t : ℝ)

private lemma zmod_sub_one_val {m : ℕ} [NeZero m] (a : ZMod m) :
    (a - 1).val = if a.val = 0 then m - 1 else a.val - 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  split_ifs with ha
  · have ha0 : a = 0 := (ZMod.val_eq_zero a).mp ha
    have heq : ((m - 1 : ℕ) : ZMod m) = a - 1 := by
      rw [ha0, zero_sub]; apply eq_neg_of_add_eq_zero_left
      rw [show ((m - 1 : ℕ) : ZMod m) + 1 = ((m - 1 + 1 : ℕ) : ZMod m) by push_cast; rfl,
        show m - 1 + 1 = m by omega, ZMod.natCast_self]
    rw [← heq, ZMod.val_natCast_of_lt (by omega)]
  · have heq : ((a.val - 1 : ℕ) : ZMod m) = a - 1 := by
      apply eq_sub_of_add_eq
      rw [show ((a.val - 1 : ℕ) : ZMod m) + 1 = ((a.val - 1 + 1 : ℕ) : ZMod m) by push_cast; rfl,
        show a.val - 1 + 1 = a.val by omega, ZMod.natCast_zmod_val]
    rw [← heq, ZMod.val_natCast_of_lt (by have := ZMod.val_lt a; omega)]

private lemma cdfDiff1D_sub {m s t : ℕ} [NeZero m] (hs : 1 ≤ s) (ht : 1 ≤ t) (hsm : s ≤ m) (htm : t ≤ m) (a : ZMod m) :
    cdfDiff1D s t a.val - cdfDiff1D s t (a - 1).val = unif1D s a.val - unif1D t a.val := by
  have h1 : ∀ u r : ℕ, 1 ≤ u → ((min (r + 1) u : ℕ) : ℝ) / (u : ℝ) - ((min r u : ℕ) : ℝ) / (u : ℝ) = unif1D u r :=
    fun u r hu => by
      unfold unif1D; rw [← sub_div]; split_ifs with hru
      · rw [min_eq_left (by omega), min_eq_left (by omega)]; push_cast; ring
      · rw [min_eq_right (by omega), min_eq_right (by omega)]; simp
  rw [zmod_sub_one_val a]; split_ifs with ha
  · rw [ha]; unfold cdfDiff1D unif1D
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    rw [show m - 1 + 1 = m by omega, min_eq_right hsm, min_eq_right htm, min_eq_left hs, min_eq_left ht,
      div_self (Nat.cast_ne_zero.mpr (by omega)), div_self (Nat.cast_ne_zero.mpr (by omega))]
    simp [show 0 < s by omega, show 0 < t by omega]
  · have hr : a.val - 1 + 1 = a.val := by omega
    unfold cdfDiff1D
    rw [show ((min (a.val + 1) s : ℕ) : ℝ) / (s : ℝ) - ((min (a.val + 1) t : ℕ) : ℝ) / (t : ℝ) -
        (((min (a.val - 1 + 1) s : ℕ) : ℝ) / (s : ℝ) - ((min (a.val - 1 + 1) t : ℕ) : ℝ) / (t : ℝ)) =
        (((min (a.val + 1) s : ℕ) : ℝ) / (s : ℝ) - ((min a.val s : ℕ) : ℝ) / (s : ℝ)) -
        (((min (a.val + 1) t : ℕ) : ℝ) / (t : ℝ) - ((min a.val t : ℕ) : ℝ) / (t : ℝ)) by rw [hr]; ring,
      h1 s a.val hs, h1 t a.val ht]

private noncomputable def stepFlowT (d m s t : ℕ) (e : TPt d m × Fin d) : ℝ :=
  (∏ i ∈ univ.filter (fun i : Fin d => i < e.2), unif1D t (e.1 i).val) *
  cdfDiff1D s t (e.1 e.2).val *
  (∏ i ∈ univ.filter (fun i : Fin d => e.2 < i), unif1D s (e.1 i).val)

private lemma divTorus_stepFlowT {d m s t : ℕ} [NeZero m] (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hsm : s ≤ m) (htm : t ≤ m) (x : TPt d m) :
    divTorus d m (stepFlowT d m s t) x = (∏ i : Fin d, unif1D s (x i).val) - ∏ i : Fin d, unif1D t (x i).val := by
  let G : ℕ → ℝ := fun k =>
    (∏ i ∈ univ.filter (fun i : Fin d => i.val < k), unif1D t (x i).val) *
    (∏ i ∈ univ.filter (fun i : Fin d => k ≤ i.val), unif1D s (x i).val)
  have hterm : ∀ j : Fin d, stepFlowT d m s t (x, j) - stepFlowT d m s t (x - eVecT d m j, j) = G j.val - G (j.val + 1) := fun j => by
    have hprev : stepFlowT d m s t (x - eVecT d m j, j) =
        (∏ i ∈ univ.filter (fun i : Fin d => i < j), unif1D t (x i).val) * cdfDiff1D s t (x j - 1).val *
        (∏ i ∈ univ.filter (fun i : Fin d => j < i), unif1D s (x i).val) := by
      unfold stepFlowT
      have h1 : ∏ i ∈ univ.filter (fun i : Fin d => i < j), unif1D t ((x - eVecT d m j) i).val =
          ∏ i ∈ univ.filter (fun i : Fin d => i < j), unif1D t (x i).val :=
        prod_congr rfl (fun i hi => by simp [eVecT, ne_of_lt (mem_filter.mp hi).2])
      have h2 : ∏ i ∈ univ.filter (fun i : Fin d => j < i), unif1D s ((x - eVecT d m j) i).val =
          ∏ i ∈ univ.filter (fun i : Fin d => j < i), unif1D s (x i).val :=
        prod_congr rfl (fun i hi => by simp [eVecT, ne_of_gt (mem_filter.mp hi).2])
      dsimp only; rw [h1, h2, show (x - eVecT d m j) j = x j - 1 by simp [eVecT]]
    rw [hprev]; unfold stepFlowT; dsimp only
    rw [show ∀ a b c₁ c₂ : ℝ, a * c₁ * b - a * c₂ * b = a * (c₁ - c₂) * b from fun _ _ _ _ => by ring,
      cdfDiff1D_sub hs ht hsm htm (x j)]
    have hsplit1 : (∏ i ∈ univ.filter (fun i : Fin d => j.val ≤ i.val), unif1D s (x i).val) =
        unif1D s (x j).val * ∏ i ∈ univ.filter (fun i : Fin d => j < i), unif1D s (x i).val := by
      rw [show univ.filter (fun i : Fin d => j.val ≤ i.val) = insert j (univ.filter (fun i : Fin d => j < i)) by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def]
        exact ⟨fun h => if hij : i = j then Or.inl hij else Or.inr (lt_of_le_of_ne h (fun he => hij (Fin.ext he.symm))),
          fun h => h.elim (fun he => he ▸ le_rfl) le_of_lt⟩, prod_insert (by simp)]
    have hsplit2 : (∏ i ∈ univ.filter (fun i : Fin d => i.val < j.val + 1), unif1D t (x i).val) =
        unif1D t (x j).val * ∏ i ∈ univ.filter (fun i : Fin d => i < j), unif1D t (x i).val := by
      rw [show univ.filter (fun i : Fin d => i.val < j.val + 1) = insert j (univ.filter (fun i : Fin d => i < j)) by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def]
        exact ⟨fun h => if hij : i = j then Or.inl hij else Or.inr (by have : i.val ≠ j.val := fun he => hij (Fin.ext he); omega),
          fun h => by rcases h with rfl | h <;> omega⟩, prod_insert (by simp)]
    have hlt_eq : univ.filter (fun i : Fin d => i.val < j.val) = univ.filter (fun i : Fin d => i < j) := by
      ext i; simp only [mem_filter, mem_univ, true_and]; rfl
    have hgt_eq : univ.filter (fun i : Fin d => j.val + 1 ≤ i.val) = univ.filter (fun i : Fin d => j < i) := by
      ext i; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; omega
    dsimp only [G]; rw [hlt_eq, hgt_eq, hsplit1, hsplit2]; ring
  unfold divTorus; simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => G k - G (k + 1)), sum_range_sub' G d]
  have hGd : G d = ∏ i : Fin d, unif1D t (x i).val := by
    dsimp only [G]
    rw [show univ.filter (fun i : Fin d => i.val < d) = univ by ext i; simp,
      show univ.filter (fun i : Fin d => d ≤ i.val) = ∅ by ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega,
      prod_empty, mul_one]
  rw [show G 0 = ∏ i : Fin d, unif1D s (x i).val by simp [G], hGd]

noncomputable def torusUnitFlow (d m : ℕ) (z : TPt d m) (e : TPt d m × Fin d) : ℝ :=
  ∑ k ∈ range m, stepFlowT d m (min (2 ^ k) m) (min (2 ^ (k + 1)) m) (e.1 - z, e.2)

theorem divTorus_torusUnitFlow {d m : ℕ} [NeZero m] (z x : TPt d m) :
    divTorus d m (torusUnitFlow d m z) x = (if x = z then 1 else 0) - 1 / (m : ℝ) ^ d := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  let s : ℕ → ℕ := fun k => min (2 ^ k) m
  unfold divTorus torusUnitFlow
  have hswap : ∑ j : Fin d, ((∑ k ∈ range m, stepFlowT d m (s k) (s (k + 1)) (x - z, j)) -
       (∑ k ∈ range m, stepFlowT d m (s k) (s (k + 1)) (x - eVecT d m j - z, j))) =
      ∑ k ∈ range m, divTorus d m (stepFlowT d m (s k) (s (k + 1))) (x - z) := by
    simp_rw [← sum_sub_distrib]; rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun j _ => by rw [show x - eVecT d m j - z = x - z - eVecT d m j by ext i; simp; ring]))
  change ∑ j : Fin d, ((∑ k ∈ range m, stepFlowT d m (s k) (s (k + 1)) (x - z, j)) -
      (∑ k ∈ range m, stepFlowT d m (s k) (s (k + 1)) (x - eVecT d m j - z, j))) = _
  rw [hswap]
  have hterm : ∀ k ∈ range m, divTorus d m (stepFlowT d m (s k) (s (k + 1))) (x - z) =
      (∏ i : Fin d, unif1D (s k) ((x - z) i).val) - ∏ i : Fin d, unif1D (s (k + 1)) ((x - z) i).val :=
    fun k _ => divTorus_stepFlowT (le_min Nat.one_le_two_pow hm) (le_min Nat.one_le_two_pow hm) (min_le_right _ _) (min_le_right _ _) (x - z)
  rw [sum_congr rfl hterm, sum_range_sub' (fun k => ∏ i : Fin d, unif1D (s k) ((x - z) i).val) m]
  have h0 : ∏ i : Fin d, unif1D (s 0) ((x - z) i).val = if x = z then 1 else 0 := by
    dsimp only [s]; rw [pow_zero, min_eq_left hm]; by_cases hxz : x = z
    · subst hxz; simp [unif1D]
    · simp only [hxz, ↓reduceIte]
      have hex : ∃ i : Fin d, (x - z) i ≠ 0 := by by_contra hall; push Not at hall; exact hxz (funext fun i => sub_eq_zero.mp (hall i))
      rcases hex with ⟨i, hi⟩; refine prod_eq_zero (mem_univ i) ?_
      have hpos : 0 < ((x - z) i).val := Nat.pos_of_ne_zero (fun h0 => hi ((ZMod.val_eq_zero _).mp h0))
      unfold unif1D; simp only [show ¬ ((x - z) i).val < 1 by omega, ↓reduceIte]
  have hm_eq : ∏ i : Fin d, unif1D (s m) ((x - z) i).val = 1 / (m : ℝ) ^ d := by
    dsimp only [s]; rw [min_eq_right (le_of_lt (Nat.lt_two_pow_self (n := m)))]
    have hlt : ∀ i : Fin d, unif1D m ((x - z) i).val = 1 / (m : ℝ) := fun i => by unfold unif1D; simp only [ZMod.val_lt _, ↓reduceIte]
    simp_rw [hlt]; simp [one_div]
  rw [h0, hm_eq]

private lemma geom_sum_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (N : ℕ) : ∑ k ∈ range N, r ^ k ≤ 2 := by
  suffices h : ∑ k ∈ range N, r ^ k ≤ 2 - 2 * r ^ N by nlinarith [pow_nonneg hr0 N]
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, pow_succ]; nlinarith [pow_nonneg hr0 N]

private lemma prod_le_pow_card_nonneg {ι : Type} {s : Finset ι} {f : ι → ℝ} {c : ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfc : ∀ i ∈ s, f i ≤ c) : ∏ i ∈ s, f i ≤ c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hfc a (mem_insert_self a s))
      (ih (fun i hi => hf0 i (mem_insert_of_mem hi)) (fun i hi => hfc i (mem_insert_of_mem hi)))
      (prod_nonneg (fun i hi => hf0 i (mem_insert_of_mem hi)))
      (le_trans (hf0 a (mem_insert_self a s)) (hfc a (mem_insert_self a s)))

def C_tflow (d : ℕ) : ℝ := (2 : ℝ) ^ d
lemma C_tflow_pos (d : ℕ) : 0 < C_tflow d := pow_pos (by norm_num) d

private lemma abs_stepFlowT_le {d m s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (e : TPt d m × Fin d) :
    |stepFlowT d m s t e| ≤ (1 / (s : ℝ)) ^ (d - 1) := by
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcdf : |cdfDiff1D s t (e.1 e.2).val| ≤ 1 := by
    unfold cdfDiff1D; set r := (e.1 e.2).val
    have h1 : 0 ≤ ((min (r + 1) s : ℕ) : ℝ) / (s : ℝ) := by positivity
    have h2 : ((min (r + 1) s : ℕ) : ℝ) / (s : ℝ) ≤ 1 := (div_le_one hspos).mpr (by exact_mod_cast min_le_right (r + 1) s)
    have h3 : 0 ≤ ((min (r + 1) t : ℕ) : ℝ) / (t : ℝ) := by positivity
    have h4 : ((min (r + 1) t : ℕ) : ℝ) / (t : ℝ) ≤ 1 := (div_le_one htpos).mpr (by exact_mod_cast min_le_right (r + 1) t)
    rw [abs_le]; constructor <;> linarith
  have hu_le : ∀ u r : ℕ, s ≤ u → |unif1D u r| ≤ 1 / (s : ℝ) := fun u r hsu => by
    unfold unif1D; split_ifs
    · rw [abs_of_nonneg (by positivity)]; exact one_div_le_one_div_of_le hspos (by exact_mod_cast hsu)
    · rw [abs_zero]; positivity
  let F1 := univ.filter (fun i : Fin d => i < e.2); let F2 := univ.filter (fun i : Fin d => e.2 < i)
  unfold stepFlowT; rw [abs_mul, abs_mul, abs_prod, abs_prod]
  have hpl := prod_le_pow_card_nonneg (s := F1) (fun _ _ => abs_nonneg _) (fun i _ => hu_le t (e.1 i).val hst)
  have hpr := prod_le_pow_card_nonneg (s := F2) (fun _ _ => abs_nonneg _) (fun i _ => hu_le s (e.1 i).val le_rfl)
  have hcards : F1.card + F2.card = d - 1 := by
    have hunion : F1 ∪ F2 = univ.erase e.2 := by
      ext i; simp only [F1, F2, mem_union, mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun h => ⟨h.elim ne_of_lt ne_of_gt, trivial⟩, fun h => lt_or_gt_of_ne h.1⟩
    rw [← card_union_of_disjoint (disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)),
      hunion, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  calc _ ≤ (1 / (s : ℝ)) ^ F1.card * 1 * (1 / (s : ℝ)) ^ F2.card :=
        mul_le_mul (mul_le_mul hpl hcdf (abs_nonneg _) (by positivity)) hpr (prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
    _ = (1 / (s : ℝ)) ^ (d - 1) := by rw [mul_one, ← pow_add, hcards]

private lemma stepFlowT_eq_zero_of_le_dist {d m s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    (x : TPt d m) (j : Fin d) (hdist : t ≤ torusDist d m x 0) : stepFlowT d m s t (x, j) = 0 := by
  have hex : ∃ i : Fin d, t ≤ (x i).val := by
    by_contra hall; push Not at hall
    have hlt : torusDist d m x 0 < t := by
      unfold torusDist; rw [Finset.sup_lt_iff (show (⊥ : ℕ) < t by change 0 < t; omega)]; intro i _
      exact lt_of_le_of_lt (show zmodDist m (x i - 0) ≤ (x i).val by rw [sub_zero]; exact min_le_left _ _) (hall i)
    omega
  rcases hex with ⟨i, hi⟩; unfold stepFlowT; rcases lt_trichotomy i j with hij | rfl | hij
  · rw [prod_eq_zero (mem_filter.mpr ⟨mem_univ i, hij⟩) (by unfold unif1D; simp only [show ¬ (x i).val < t by omega, ↓reduceIte])]; ring
  · have h0 : cdfDiff1D s t (x i).val = 0 := by
      unfold cdfDiff1D
      rw [min_eq_right (by omega), min_eq_right (by omega),
        div_self (Nat.cast_ne_zero.mpr (by omega)), div_self (Nat.cast_ne_zero.mpr (by omega)), sub_self]
    dsimp only; rw [h0]; ring
  · rw [prod_eq_zero (mem_filter.mpr ⟨mem_univ i, hij⟩) (by unfold unif1D; simp only [show ¬ (x i).val < s by omega, ↓reduceIte])]; ring

theorem abs_torusUnitFlow_le {d m : ℕ} (hd : 3 ≤ d) [NeZero m] (z : TPt d m) (e : TPt d m × Fin d) :
    |torusUnitFlow d m z e| ≤ C_tflow d * (1 + (torusDist d m e.1 z : ℝ)) ^ (1 - (d : ℝ)) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  set h : ℕ := torusDist d m e.1 z
  have hdist0 : torusDist d m (e.1 - z) 0 = h := by unfold torusDist; simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]; rfl
  let T : ℕ → ℝ := fun k => stepFlowT d m (min (2 ^ k) m) (min (2 ^ (k + 1)) m) (e.1 - z, e.2)
  let r : ℝ := (1 / 2 : ℝ) ^ (d - 1)
  have hr_le : r ≤ 1 / 2 := le_trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (show 1 ≤ d - 1 by omega)) (by norm_num)
  have hterm_bound : ∀ k : ℕ, |T k| ≤ r ^ k := fun k => by
    dsimp only [T]; by_cases hkm : 2 ^ k < m
    · have h1 := abs_stepFlowT_le (le_min Nat.one_le_two_pow hm)
        (min_le_min_right m (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))) (e.1 - z, e.2)
      rw [min_eq_left (le_of_lt hkm)] at h1 ⊢
      have hrk : (1 / ((2 ^ k : ℕ) : ℝ)) ^ (d - 1) = r ^ k := by
        dsimp only [r]; push_cast; rw [← pow_mul, one_div_pow, one_div_pow, ← pow_mul, mul_comm]
      rwa [hrk] at h1
    · rw [min_eq_right (le_of_not_gt hkm),
        min_eq_right (le_trans (le_of_not_gt hkm) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))]
      unfold stepFlowT cdfDiff1D; simp; positivity
  change |∑ k ∈ range m, T k| ≤ _
  by_cases hh0 : h = 0
  · rw [hh0, Nat.cast_zero, add_zero, Real.one_rpow, mul_one]
    calc |∑ k ∈ range m, T k| ≤ ∑ k ∈ range m, |T k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range m, r ^ k := sum_le_sum (fun k _ => hterm_bound k)
      _ ≤ 2 := geom_sum_le_two (by positivity) hr_le m
      _ ≤ C_tflow d := by unfold C_tflow; exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ d by omega))
  · set k₀ : ℕ := Nat.log 2 h
    have hk0_le : 2 ^ k₀ ≤ h := Nat.pow_log_le_self 2 hh0
    have hk0_gt : h < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) h
    have hvan : ∀ k < k₀, T k = 0 := fun k hk => by
      apply stepFlowT_eq_zero_of_le_dist (le_min Nat.one_le_two_pow hm) (min_le_min_right m (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
      rw [hdist0]; exact le_trans (min_le_left _ _) (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hk0_le)
    have hsum_le : |∑ k ∈ range m, T k| ≤ r ^ k₀ * 2 := by
      have h1 : |∑ k ∈ range m, T k| ≤ ∑ k ∈ (range m).filter (fun k => k₀ ≤ k), r ^ k :=
        calc _ ≤ ∑ k ∈ range m, |T k| := abs_sum_le_sum_abs _ _
          _ = ∑ k ∈ (range m).filter (fun k => k₀ ≤ k), |T k| := by
              symm; exact sum_subset (filter_subset _ _) (fun k hk hnot => by
                have hlt : k < k₀ := by by_contra hge; exact hnot (mem_filter.mpr ⟨hk, le_of_not_gt hge⟩)
                rw [hvan k hlt, abs_zero])
          _ ≤ _ := sum_le_sum (fun k _ => hterm_bound k)
      have hsub : (range m).filter (fun k => k₀ ≤ k) ⊆ (range m).image (fun j => k₀ + j) := fun k hk => by
        rcases mem_filter.mp hk with ⟨hkm, hge⟩; have := mem_range.mp hkm
        exact mem_image.mpr ⟨k - k₀, mem_range.mpr (by omega), by omega⟩
      calc _ ≤ ∑ k ∈ (range m).image (fun j => k₀ + j), r ^ k := le_trans h1 (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        _ = r ^ k₀ * ∑ j ∈ range m, r ^ j := by rw [sum_image (fun _ _ _ _ heq => Nat.add_left_cancel heq)]; simp_rw [pow_add]; rw [← mul_sum]
        _ ≤ r ^ k₀ * 2 := mul_le_mul_of_nonneg_left (geom_sum_le_two (by positivity) hr_le m) (by positivity)
    have h2k0 : (1 + (h : ℝ)) ≤ 2 * (2 : ℝ) ^ k₀ := by
      have : 1 + h ≤ 2 * 2 ^ k₀ := by rw [pow_succ'] at hk0_gt; omega
      exact_mod_cast this
    have hrk0 : r ^ k₀ = 1 / ((2 : ℝ) ^ k₀) ^ (d - 1) := by
      dsimp only [r]; rw [← pow_mul, one_div_pow, ← pow_mul, mul_comm]
    have hbase_pos : (0 : ℝ) < 1 + (h : ℝ) := by positivity
    have hpow_le : ((1 + (h : ℝ)) / 2) ^ (d - 1) ≤ ((2 : ℝ) ^ k₀) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (d - 1)
    have hinv_le : 1 / ((2 : ℝ) ^ k₀) ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) * (1 + (h : ℝ)) ^ (1 - (d : ℝ)) := by
      rw [show (1 : ℝ) - (d : ℝ) = -(((d - 1 : ℕ) : ℝ)) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring,
        Real.rpow_neg (le_of_lt hbase_pos), Real.rpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (pow_pos hbase_pos _)]
      rw [div_pow] at hpow_le
      linarith [(div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) (d - 1))).mp hpow_le]
    have hfin : r ^ k₀ * 2 ≤ C_tflow d * (1 + (h : ℝ)) ^ (1 - (d : ℝ)) := by
      rw [hrk0]; unfold C_tflow
      calc 1 / ((2 : ℝ) ^ k₀) ^ (d - 1) * 2 ≤ ((2 : ℝ) ^ (d - 1) * (1 + (h : ℝ)) ^ (1 - (d : ℝ))) * 2 :=
            mul_le_mul_of_nonneg_right hinv_le (by norm_num)
        _ = (2 : ℝ) ^ d * (1 + (h : ℝ)) ^ (1 - (d : ℝ)) := by
            rw [show (2 : ℝ) ^ (d - 1) * (1 + (h : ℝ)) ^ (1 - (d : ℝ)) * 2 =
                ((2 : ℝ) ^ (d - 1) * 2) * (1 + (h : ℝ)) ^ (1 - (d : ℝ)) by ring, ← pow_succ, show d - 1 + 1 = d by omega]
    exact le_trans hsum_le hfin

/-! ### 3.3 Abstract Dyadic Shells, Riesz Convolution, and Multi-Source Bounds -/

private noncomputable def rW (n : ℕ) (p : ℝ) : ℝ := (1 + (n : ℝ)) ^ p
private lemma rW_nonneg (n : ℕ) (p : ℝ) : 0 ≤ rW n p := Real.rpow_nonneg (by positivity) _

private lemma sum_union_le_nonneg {α : Type} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  rw [← sum_union_inter]; linarith [sum_nonneg (s := s ∩ t) (fun x _ => hf x)]

private lemma sum_biUnion_le_nonneg {ι α : Type} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    linarith [sum_union_le_nonneg (s := t a) (t := s.biUnion t) hf]

private lemma sum_geom_ge_two {c : ℝ} (hc : 2 ≤ c) (K : ℕ) : ∑ k ∈ range (K + 1), c ^ k ≤ 2 * c ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih => rw [sum_range_succ, pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ c) K]

private lemma rpow_one_add {x : ℝ} (hx : 0 < x) (p : ℝ) : x * x ^ p = x ^ (1 + p) := by
  rw [Real.rpow_add hx, Real.rpow_one]

private lemma rW_half_neg {a b : ℕ} {k : ℕ} (h : 1 + a ≤ 2 * (1 + b)) :
    rW b (-(k : ℝ)) ≤ (2 : ℝ) ^ k * rW a (-(k : ℝ)) := by
  unfold rW
  have hle : (1 + (a : ℝ)) / 2 ≤ 1 + (b : ℝ) := by
    have : (1 + (a : ℝ)) ≤ 2 * (1 + (b : ℝ)) := by exact_mod_cast h
    linarith
  have hr := Real.rpow_le_rpow_of_nonpos (z := -(k : ℝ)) (by positivity) hle (neg_nonpos.mpr (Nat.cast_nonneg k))
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast, div_inv_eq_mul, mul_comm] at hr
  exact hr

private lemma card_dyadic_layer {α : Type} [DecidableEq α] {d : ℕ}
    (F : Finset α) (dist : α → α → ℕ)
    (hvol : ∀ z R, (F.filter (fun x => dist x z ≤ R)).card ≤ (2 * R + 1) ^ d) (z : α) (k : ℕ) :
    (F.filter (fun x => 2 ^ k ≤ 1 + dist x z ∧ 1 + dist x z < 2 ^ (k + 1))).card ≤ 4 ^ d * (2 ^ k) ^ d := by
  have hsub : F.filter (fun x => 2 ^ k ≤ 1 + dist x z ∧ 1 + dist x z < 2 ^ (k + 1)) ⊆
      F.filter (fun x => dist x z ≤ 2 ^ (k + 1) - 1) := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2.2; omega⟩
  have h2 : 2 * (2 ^ (k + 1) - 1) + 1 ≤ 4 * 2 ^ k := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; rw [pow_succ'] at this ⊢; omega
  calc _ ≤ (2 * (2 ^ (k + 1) - 1) + 1) ^ d := le_trans (card_le_card hsub) (hvol z (2 ^ (k + 1) - 1))
    _ ≤ (4 * 2 ^ k) ^ d := Nat.pow_le_pow_left h2 d
    _ = 4 ^ d * (2 ^ k) ^ d := Nat.mul_pow 4 (2 ^ k) d

private lemma shell_sum_inner {α : Type} [DecidableEq α] {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d)
    (F : Finset α) (dist : α → α → ℕ)
    (hvol : ∀ z R, (F.filter (fun x => dist x z ≤ R)).card ≤ (2 * R + 1) ^ d) (z : α) (R : ℕ) :
    ∑ x ∈ F.filter (fun x => dist x z ≤ R), rW (dist x z) ((m : ℝ) - (d : ℝ)) ≤
      2 * (4 : ℝ) ^ d * (1 + (R : ℝ)) ^ m := by
  set K := Nat.log 2 (1 + R)
  have hK_le : 2 ^ K ≤ 1 + R := Nat.pow_log_le_self 2 (by omega)
  have hK_gt : 1 + R < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) (1 + R)
  let layer : ℕ → Finset α := fun k => F.filter (fun x => 2 ^ k ≤ 1 + dist x z ∧ 1 + dist x z < 2 ^ (k + 1))
  have hcover : F.filter (fun x => dist x z ≤ R) ⊆ (range (K + 1)).biUnion layer := fun x hx => by
    rcases mem_filter.mp hx with ⟨hxF, hle⟩; set k := Nat.log 2 (1 + dist x z)
    have hk1 : 2 ^ k ≤ 1 + dist x z := Nat.pow_log_le_self 2 (by omega)
    have hk2 : 1 + dist x z < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (1 + dist x z)
    have hkK : k < K + 1 := by by_contra hge; have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : K + 1 ≤ k); omega
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hkK, mem_filter.mpr ⟨hxF, hk1, hk2⟩⟩
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)
  have hmdR : (m : ℝ) - (d : ℝ) ≤ 0 := by
    have : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
    linarith
  calc ∑ x ∈ F.filter (fun x => dist x z ≤ R), rW (dist x z) ((m : ℝ) - (d : ℝ))
      ≤ ∑ x ∈ (range (K + 1)).biUnion layer, rW (dist x z) ((m : ℝ) - (d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => rW_nonneg _ _)
    _ ≤ ∑ k ∈ range (K + 1), ∑ x ∈ layer k, rW (dist x z) ((m : ℝ) - (d : ℝ)) := sum_biUnion_le_nonneg (fun _ => rW_nonneg _ _)
    _ ≤ ∑ k ∈ range (K + 1), (4 : ℝ) ^ d * ((2 : ℝ) ^ m) ^ k := sum_le_sum (fun k _ => by
        have hterm : ∀ x ∈ layer k, rW (dist x z) ((m : ℝ) - (d : ℝ)) ≤ ((2 : ℝ) ^ k) ^ ((m : ℝ) - (d : ℝ)) := fun x hx =>
          Real.rpow_le_rpow_of_nonpos (z := (m : ℝ) - (d : ℝ)) (by positivity) (by exact_mod_cast (mem_filter.mp hx).2.1) hmdR
        calc ∑ x ∈ layer k, rW (dist x z) ((m : ℝ) - (d : ℝ))
            ≤ ((layer k).card : ℝ) * ((2 : ℝ) ^ k) ^ ((m : ℝ) - (d : ℝ)) := by simpa using sum_le_sum hterm
          _ ≤ ((4 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d) * ((2 : ℝ) ^ k) ^ ((m : ℝ) - (d : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_dyadic_layer F dist hvol z k) (Real.rpow_nonneg (by positivity) _)
          _ = (4 : ℝ) ^ d * ((2 : ℝ) ^ m) ^ k := by
              rw [mul_assoc, ← Real.rpow_natCast ((2 : ℝ) ^ k) d, ← Real.rpow_add (by positivity),
                show (d : ℝ) + ((m : ℝ) - (d : ℝ)) = (m : ℝ) by ring, Real.rpow_natCast, ← pow_mul, mul_comm k m, pow_mul])
    _ = (4 : ℝ) ^ d * ∑ k ∈ range (K + 1), ((2 : ℝ) ^ m) ^ k := (mul_sum _ _ _).symm
    _ ≤ (4 : ℝ) ^ d * (2 * ((2 : ℝ) ^ m) ^ K) := mul_le_mul_of_nonneg_left (sum_geom_ge_two h2m K) (by positivity)
    _ ≤ 2 * (4 : ℝ) ^ d * (1 + (R : ℝ)) ^ m := by
        have heq : ((2 : ℝ) ^ m) ^ K = ((2 : ℝ) ^ K) ^ m := by rw [← pow_mul, mul_comm m K, pow_mul]
        have hKR := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK_le : (2 : ℝ) ^ K ≤ 1 + (R : ℝ)) m
        rw [heq]; have h4 : 0 ≤ (4 : ℝ) ^ d := by positivity
        nlinarith

private lemma shell_sum_outer_sq {α : Type} [DecidableEq α] {d : ℕ} (hd : 3 ≤ d)
    (F : Finset α) (dist : α → α → ℕ)
    (hvol : ∀ z R, (F.filter (fun x => dist x z ≤ R)).card ≤ (2 * R + 1) ^ d) (z : α) (R : ℕ) :
    ∑ x ∈ F.filter (fun x => R ≤ dist x z), rW (dist x z) (2 - 2 * (d : ℝ)) ≤
      (4 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * rW R (2 - (d : ℝ)) := by
  set k₀ := Nat.log 2 (1 + R); set K := max k₀ (F.sup (fun x => Nat.log 2 (1 + dist x z)))
  let layer : ℕ → Finset α := fun k => F.filter (fun x => 2 ^ k ≤ 1 + dist x z ∧ 1 + dist x z < 2 ^ (k + 1))
  have hcover : F.filter (fun x => R ≤ dist x z) ⊆ (Icc k₀ K).biUnion layer := fun x hx => by
    rcases mem_filter.mp hx with ⟨hxF, hge⟩; set k := Nat.log 2 (1 + dist x z)
    exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨Nat.log_mono_right (by omega),
      le_trans (le_sup (f := fun y => Nat.log 2 (1 + dist y z)) hxF) (le_max_right _ _)⟩,
      mem_filter.mpr ⟨hxF, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩⟩
  let q : ℝ := (2 : ℝ) ^ (2 - (d : ℝ))
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq_le : q ≤ 1 / 2 := by
    dsimp only [q]
    rw [show (2 : ℝ) - (d : ℝ) = -(((d - 2 : ℕ) : ℝ)) by rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← one_div, ← one_div_pow]
    exact le_trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (show 1 ≤ d - 2 by omega)) (by norm_num)
  have hlayer : ∀ k : ℕ, ∑ x ∈ layer k, rW (dist x z) (2 - 2 * (d : ℝ)) ≤ (4 : ℝ) ^ d * q ^ k := fun k => by
    have hterm : ∀ x ∈ layer k, rW (dist x z) (2 - 2 * (d : ℝ)) ≤ ((2 : ℝ) ^ k) ^ (2 - 2 * (d : ℝ)) := fun x hx =>
      Real.rpow_le_rpow_of_nonpos (z := 2 - 2 * (d : ℝ)) (by positivity) (by exact_mod_cast (mem_filter.mp hx).2.1) (by linarith)
    calc ∑ x ∈ layer k, rW (dist x z) (2 - 2 * (d : ℝ))
        ≤ ((layer k).card : ℝ) * ((2 : ℝ) ^ k) ^ (2 - 2 * (d : ℝ)) := by simpa using sum_le_sum hterm
      _ ≤ ((4 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d) * ((2 : ℝ) ^ k) ^ (2 - 2 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_dyadic_layer F dist hvol z k) (Real.rpow_nonneg (by positivity) _)
      _ = (4 : ℝ) ^ d * q ^ k := by
          rw [mul_assoc, ← Real.rpow_natCast ((2 : ℝ) ^ k) d, ← Real.rpow_add (by positivity),
            show (d : ℝ) + (2 - 2 * (d : ℝ)) = 2 - (d : ℝ) by ring]; congr 1; dsimp only [q]
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (2 - (d : ℝ))) k, ← Real.rpow_mul (by norm_num), mul_comm]
  have hIcc : ∑ k ∈ Icc k₀ K, q ^ k = q ^ k₀ * ∑ j ∈ range (K - k₀ + 1), q ^ j := by
    have hbij : Icc k₀ K = (range (K - k₀ + 1)).image (fun j => k₀ + j) := by
      ext k; simp only [mem_Icc, mem_image, mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨k - k₀, by omega, by omega⟩, fun ⟨j, hj, hkj⟩ => by omega⟩
    rw [hbij, sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]; simp_rw [pow_add]; rw [← mul_sum]
  have hqk0 : q ^ k₀ ≤ (2 : ℝ) ^ (d - 2) * rW R (2 - (d : ℝ)) := by
    have hgt : 1 + R < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) (1 + R)
    have hleR : (1 + (R : ℝ)) / 2 ≤ (2 : ℝ) ^ k₀ := by
      have : 1 + R ≤ 2 * 2 ^ k₀ := by rw [pow_succ'] at hgt; omega
      have hR : (1 + (R : ℝ)) ≤ 2 * (2 : ℝ) ^ k₀ := by exact_mod_cast this
      linarith
    have hp := Real.rpow_le_rpow_of_nonpos (z := 2 - (d : ℝ)) (by positivity) hleR (by linarith)
    have hlhs : q ^ k₀ = ((2 : ℝ) ^ k₀) ^ (2 - (d : ℝ)) := by
      dsimp only [q]
      rw [← Real.rpow_natCast _ k₀, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) k₀, ← Real.rpow_mul (by norm_num), mul_comm]
    have hrhs : ((1 + (R : ℝ)) / 2) ^ (2 - (d : ℝ)) = (2 : ℝ) ^ (d - 2) * rW R (2 - (d : ℝ)) := by
      unfold rW; rw [Real.div_rpow (by positivity) (by norm_num)]
      rw [show (2 : ℝ) ^ (2 - (d : ℝ)) = ((2 : ℝ) ^ (d - 2))⁻¹ by
        rw [show (2 : ℝ) - (d : ℝ) = -(((d - 2 : ℕ) : ℝ)) by rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast], div_inv_eq_mul, mul_comm]
    rw [hlhs, ← hrhs]; exact hp
  calc ∑ x ∈ F.filter (fun x => R ≤ dist x z), rW (dist x z) (2 - 2 * (d : ℝ))
      ≤ ∑ x ∈ (Icc k₀ K).biUnion layer, rW (dist x z) (2 - 2 * (d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => rW_nonneg _ _)
    _ ≤ ∑ k ∈ Icc k₀ K, ∑ x ∈ layer k, rW (dist x z) (2 - 2 * (d : ℝ)) := sum_biUnion_le_nonneg (fun _ => rW_nonneg _ _)
    _ ≤ ∑ k ∈ Icc k₀ K, (4 : ℝ) ^ d * q ^ k := sum_le_sum (fun k _ => hlayer k)
    _ = (4 : ℝ) ^ d * (q ^ k₀ * ∑ j ∈ range (K - k₀ + 1), q ^ j) := by rw [← mul_sum, hIcc]
    _ ≤ (4 : ℝ) ^ d * (q ^ k₀ * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (geom_sum_le_two (by positivity) hq_le _) (by positivity)) (by positivity)
    _ ≤ (4 : ℝ) ^ d * ((2 : ℝ) ^ (d - 2) * rW R (2 - (d : ℝ)) * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqk0 (by norm_num)) (by positivity)
    _ = (4 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * rW R (2 - (d : ℝ)) := by
        rw [show (4 : ℝ) ^ d * ((2 : ℝ) ^ (d - 2) * rW R (2 - (d : ℝ)) * 2) =
            (4 : ℝ) ^ d * ((2 : ℝ) ^ (d - 2) * 2) * rW R (2 - (d : ℝ)) by ring,
          ← pow_succ, show d - 2 + 1 = d - 1 by omega]

def C_conv (d : ℕ) : ℝ := (16 : ℝ) ^ d
lemma C_conv_pos (d : ℕ) : 0 < C_conv d := pow_pos (by norm_num) d

private lemma riesz_conv_abstract {α : Type} [DecidableEq α] {d : ℕ} (hd : 3 ≤ d)
    (F : Finset α) (dist : α → α → ℕ)
    (hsym : ∀ x y, dist x y = dist y x) (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hvol : ∀ z R, (F.filter (fun x => dist x z ≤ R)).card ≤ (2 * R + 1) ^ d) (u v : α) :
    ∑ x ∈ F, rW (dist x u) (1 - (d : ℝ)) * rW (dist x v) (1 - (d : ℝ)) ≤ C_conv d * rW (dist u v) (2 - (d : ℝ)) := by
  set L := dist u v; let A1 := F.filter (fun x => dist x u ≤ L / 2)
  let A2 := F.filter (fun x => dist x v ≤ L / 2); let A3 := F.filter (fun x => L / 2 ≤ dist x u ∧ L / 2 ≤ dist x v)
  let term : α → ℝ := fun x => rW (dist x u) (1 - (d : ℝ)) * rW (dist x v) (1 - (d : ℝ))
  have htnn : ∀ x, 0 ≤ term x := fun _ => mul_nonneg (rW_nonneg _ _) (rW_nonneg _ _)
  have hcover : F ⊆ A1 ∪ (A2 ∪ A3) := fun x hx => by
    simp only [mem_union, A1, A2, A3, mem_filter]
    by_cases h1 : dist x u ≤ L / 2
    · exact Or.inl ⟨hx, h1⟩
    · by_cases h2 : dist x v ≤ L / 2
      · exact Or.inr (Or.inl ⟨hx, h2⟩)
      · exact Or.inr (Or.inr ⟨hx, by omega, by omega⟩)
  have hsplit : ∑ x ∈ F, term x ≤ (∑ x ∈ A1, term x) + (∑ x ∈ A2, term x) + ∑ x ∈ A3, term x := by
    have h1 := sum_le_sum_of_subset_of_nonneg hcover (fun x _ _ => htnn x)
    have h2 := sum_union_le_nonneg (s := A1) (t := A2 ∪ A3) htnn
    have h3 := sum_union_le_nonneg (s := A2) (t := A3) htnn; linarith
  have h1d : (1 : ℝ) - (d : ℝ) = -(((d - 1 : ℕ) : ℝ)) := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  have h2d : (2 : ℝ) - (d : ℝ) = -(((d - 2 : ℕ) : ℝ)) := by rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
  have hnear : ∀ (a b : α), dist a b = L →
      ∑ x ∈ F.filter (fun x => dist x a ≤ L / 2), rW (dist x a) (1 - (d : ℝ)) * rW (dist x b) (1 - (d : ℝ)) ≤
      (2 : ℝ) ^ d * (4 : ℝ) ^ d * rW L (2 - (d : ℝ)) := fun a b hab => by
    have hxb : ∀ x ∈ F.filter (fun x => dist x a ≤ L / 2), rW (dist x b) (1 - (d : ℝ)) ≤ (2 : ℝ) ^ (d - 1) * rW L (1 - (d : ℝ)) := fun x hx => by
      have hxa := (mem_filter.mp hx).2; have htri1 := htri a x b; rw [hab, hsym a x] at htri1
      rw [h1d]; exact rW_half_neg (show 1 + L ≤ 2 * (1 + dist x b) by omega)
    have hhalf_le : 1 + ((L / 2 : ℕ) : ℝ) ≤ 1 + (L : ℝ) := by
      have : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L 2
      linarith
    calc _ ≤ ∑ x ∈ F.filter (fun x => dist x a ≤ L / 2), rW (dist x a) (1 - (d : ℝ)) * ((2 : ℝ) ^ (d - 1) * rW L (1 - (d : ℝ))) :=
          sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hxb x hx) (rW_nonneg _ _))
      _ = (2 : ℝ) ^ (d - 1) * rW L (1 - (d : ℝ)) * ∑ x ∈ F.filter (fun x => dist x a ≤ L / 2), rW (dist x a) ((1 : ℕ) - (d : ℝ)) := by
          rw [← sum_mul]; norm_num; ring
      _ ≤ (2 : ℝ) ^ (d - 1) * rW L (1 - (d : ℝ)) * (2 * (4 : ℝ) ^ d * (1 + ((L / 2 : ℕ) : ℝ)) ^ 1) :=
          mul_le_mul_of_nonneg_left (shell_sum_inner (m := 1) le_rfl (by omega) F dist hvol a (L / 2)) (mul_nonneg (by positivity) (rW_nonneg _ _))
      _ ≤ (2 : ℝ) ^ (d - 1) * rW L (1 - (d : ℝ)) * (2 * (4 : ℝ) ^ d * (1 + (L : ℝ))) := by
          rw [pow_one]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhalf_le (by positivity)) (mul_nonneg (by positivity) (rW_nonneg _ _))
      _ = (2 : ℝ) ^ d * (4 : ℝ) ^ d * rW L (2 - (d : ℝ)) := by
          have hp1 : (1 + (L : ℝ)) * rW L (1 - (d : ℝ)) = rW L (2 - (d : ℝ)) := by
            unfold rW; rw [rpow_one_add (by positivity), show (1 : ℝ) + (1 - (d : ℝ)) = 2 - (d : ℝ) by ring]
          have hp2 : (2 : ℝ) ^ (d - 1) * 2 = (2 : ℝ) ^ d := by rw [← pow_succ, show d - 1 + 1 = d by omega]
          calc _ = ((2 : ℝ) ^ (d - 1) * 2) * (4 : ℝ) ^ d * ((1 + (L : ℝ)) * rW L (1 - (d : ℝ))) := by ring
            _ = _ := by rw [hp1, hp2]
  have hA1 := hnear u v rfl
  have hA2 : ∑ x ∈ A2, term x ≤ (2 : ℝ) ^ d * (4 : ℝ) ^ d * rW L (2 - (d : ℝ)) := by
    rw [show ∑ x ∈ A2, term x = ∑ x ∈ F.filter (fun x => dist x v ≤ L / 2), rW (dist x v) (1 - (d : ℝ)) * rW (dist x u) (1 - (d : ℝ)) from
      sum_congr rfl (fun _ _ => mul_comm _ _)]
    exact hnear v u (hsym v u)
  have hfar_side : ∀ (a : α), A3 ⊆ F.filter (fun x => L / 2 ≤ dist x a) →
      ∑ x ∈ A3, rW (dist x a) (2 - 2 * (d : ℝ)) ≤ (4 : ℝ) ^ d * (2 : ℝ) ^ (2 * d - 3) * rW L (2 - (d : ℝ)) := fun a hsub => by
    have hsq_half : rW (L / 2) (2 - (d : ℝ)) ≤ (2 : ℝ) ^ (d - 2) * rW L (2 - (d : ℝ)) := by
      rw [h2d]; exact rW_half_neg (show 1 + L ≤ 2 * (1 + L / 2) by omega)
    calc _ ≤ ∑ x ∈ F.filter (fun x => L / 2 ≤ dist x a), rW (dist x a) (2 - 2 * (d : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => rW_nonneg _ _)
      _ ≤ (4 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * rW (L / 2) (2 - (d : ℝ)) := shell_sum_outer_sq hd F dist hvol a (L / 2)
      _ ≤ (4 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ (d - 2) * rW L (2 - (d : ℝ))) := mul_le_mul_of_nonneg_left hsq_half (by positivity)
      _ = (4 : ℝ) ^ d * (2 : ℝ) ^ (2 * d - 3) * rW L (2 - (d : ℝ)) := by
          rw [show (4 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ (d - 2) * rW L (2 - (d : ℝ))) =
              (4 : ℝ) ^ d * ((2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 2)) * rW L (2 - (d : ℝ)) by ring,
            ← pow_add, show d - 1 + (d - 2) = 2 * d - 3 by omega]
  have hA3 : ∑ x ∈ A3, term x ≤ 2 * (4 : ℝ) ^ d * (2 : ℝ) ^ (2 * d - 3) * rW L (2 - (d : ℝ)) := by
    have hamgm : ∀ x ∈ A3, term x ≤ rW (dist x u) (2 - 2 * (d : ℝ)) + rW (dist x v) (2 - 2 * (d : ℝ)) := fun x _ => by
      dsimp only [term]
      have hsq : ∀ n : ℕ, (rW n (1 - (d : ℝ))) ^ 2 = rW n (2 - 2 * (d : ℝ)) := fun n => by
        unfold rW; rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), show (1 - (d : ℝ)) * 2 = 2 - 2 * (d : ℝ) by ring]
      rw [← hsq, ← hsq]; nlinarith [sq_nonneg (rW (dist x u) (1 - (d : ℝ)) - rW (dist x v) (1 - (d : ℝ)))]
    have hsu := hfar_side u (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩)
    have hsv := hfar_side v (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.2⟩)
    calc ∑ x ∈ A3, term x ≤ (∑ x ∈ A3, rW (dist x u) (2 - 2 * (d : ℝ))) + ∑ x ∈ A3, rW (dist x v) (2 - 2 * (d : ℝ)) := by
          rw [← sum_add_distrib]; exact sum_le_sum hamgm
      _ ≤ _ := by linarith
  have hconst : (2 : ℝ) ^ d * (4 : ℝ) ^ d + (2 : ℝ) ^ d * (4 : ℝ) ^ d + 2 * (4 : ℝ) ^ d * (2 : ℝ) ^ (2 * d - 3) ≤ C_conv d := by
    unfold C_conv
    rw [show (16 : ℝ) ^ d = (4 : ℝ) ^ d * (2 : ℝ) ^ (2 * d) by rw [show (16 : ℝ) = 4 * 2 ^ 2 by norm_num, mul_pow, ← pow_mul]]
    have hle1 : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (2 * d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hle2 : (2 : ℝ) ^ (2 * d - 2) ≤ (2 : ℝ) ^ (2 * d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2eq : (2 : ℝ) ^ (2 * d - 1) + (2 : ℝ) ^ (2 * d - 1) = (2 : ℝ) ^ (2 * d) := by
      have : 2 * (2 : ℝ) ^ (2 * d - 1) = (2 : ℝ) ^ (2 * d) := by rw [← pow_succ', show 2 * d - 1 + 1 = 2 * d by omega]
      linarith
    rw [show (2 : ℝ) ^ d * (4 : ℝ) ^ d + (2 : ℝ) ^ d * (4 : ℝ) ^ d = (4 : ℝ) ^ d * (2 : ℝ) ^ (d + 1) by rw [pow_succ]; ring,
      show 2 * (4 : ℝ) ^ d * (2 : ℝ) ^ (2 * d - 3) = (4 : ℝ) ^ d * (2 : ℝ) ^ (2 * d - 2) by
        rw [show 2 * (4 : ℝ) ^ d * (2 : ℝ) ^ (2 * d - 3) = (4 : ℝ) ^ d * (2 * (2 : ℝ) ^ (2 * d - 3)) by ring,
          ← pow_succ', show 2 * d - 3 + 1 = 2 * d - 2 by omega], ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_right hconst (rW_nonneg _ _))

theorem riesz_conv_Z {d : ℕ} (hd : 3 ≤ d) (F : Finset (ZPt d)) (u v : ZPt d) :
    ∑ x ∈ F, (1 + (linfDist x u : ℝ)) ^ (1 - (d : ℝ)) * (1 + (linfDist x v : ℝ)) ^ (1 - (d : ℝ)) ≤
      C_conv d * (1 + (linfDist u v : ℝ)) ^ (2 - (d : ℝ)) :=
  riesz_conv_abstract hd F linfDist linfDist_comm linfDist_triangle (fun z R => by
    rw [← card_linfBall d z R]
    exact card_le_card (fun x hx => (mem_linfBall_iff z x R).mpr (by rw [linfDist_comm]; exact (mem_filter.mp hx).2))) u v

theorem riesz_conv_torus {d m : ℕ} (hd : 3 ≤ d) [NeZero m] (u v : TPt d m) :
    ∑ x : TPt d m, (1 + (torusDist d m x u : ℝ)) ^ (1 - (d : ℝ)) * (1 + (torusDist d m x v : ℝ)) ^ (1 - (d : ℝ)) ≤
      C_conv d * (1 + (torusDist d m u v : ℝ)) ^ (2 - (d : ℝ)) :=
  riesz_conv_abstract hd univ (torusDist d m) (torusDist_comm d m) (torusDist_triangle d m) (card_torusBall_le d m) u v

noncomputable def multiSourceTorusFlow (d m : ℕ) (S : Finset (TPt d m)) (e : TPt d m × Fin d) : ℝ :=
  ∑ z ∈ S, torusUnitFlow d m z e

theorem divTorus_multiSourceTorusFlow {d m : ℕ} [NeZero m] (S : Finset (TPt d m)) (x : TPt d m) :
    divTorus d m (multiSourceTorusFlow d m S) x = (if x ∈ S then 1 else 0) - (S.card : ℝ) / (m : ℝ) ^ d := by
  unfold divTorus multiSourceTorusFlow
  have hswap : ∑ j : Fin d, ((∑ z ∈ S, torusUnitFlow d m z (x, j)) - ∑ z ∈ S, torusUnitFlow d m z (x - eVecT d m j, j)) =
      ∑ z ∈ S, divTorus d m (torusUnitFlow d m z) x := by simp_rw [← sum_sub_distrib]; rw [sum_comm]; rfl
  rw [hswap]; simp_rw [divTorus_torusUnitFlow]; rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one_div]
  congr 1; by_cases hx : x ∈ S
  · simp only [hx, ↓reduceIte]
    rw [sum_eq_single x (fun z _ hzx => by simp only [Ne.symm hzx, ↓reduceIte]) (fun h => absurd hx h)]
    simp only [↓reduceIte]
  · simp only [hx, ↓reduceIte]
    exact sum_eq_zero (fun z hz => by simp only [show x ≠ z from fun h => hx (h.symm ▸ hz), ↓reduceIte])

private lemma sum_rpow_torus_subset {d m_exp m : ℕ} (hm1 : 1 ≤ m_exp) (hmd : m_exp < d) [NeZero m]
    (S : Finset (TPt d m)) (x : TPt d m) :
    ∑ z ∈ S, rW (torusDist d m x z) ((m_exp : ℝ) - (d : ℝ)) ≤
      (2 * (3 : ℝ) ^ m_exp * (4 : ℝ) ^ d + 1) * (S.card : ℝ) ^ ((m_exp : ℝ) / (d : ℝ)) := by
  set k : ℕ := S.card; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hk0 : k = 0
  · have hS0 : S = ∅ := card_eq_zero.mp hk0
    subst hS0; simp only [sum_empty]; positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  set R : ℕ := Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
  have hkr1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := Real.one_le_rpow hk1 (by positivity)
  have hR_ge : (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (R : ℝ) := Nat.le_ceil _
  have hR_le : (R : ℝ) ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    linarith [Nat.ceil_lt_add_one (a := (k : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (by positivity)]
  have hmdR : (m_exp : ℝ) - (d : ℝ) ≤ 0 := by
    have : (m_exp : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hmd
    linarith
  have hnear : ∑ z ∈ S.filter (fun z => torusDist d m x z ≤ R), rW (torusDist d m x z) ((m_exp : ℝ) - (d : ℝ)) ≤
      2 * (3 : ℝ) ^ m_exp * (4 : ℝ) ^ d * (k : ℝ) ^ ((m_exp : ℝ) / (d : ℝ)) := by
    have hsub : S.filter (fun z => torusDist d m x z ≤ R) ⊆ univ.filter (fun z => torusDist d m z x ≤ R) :=
      fun z hz => mem_filter.mpr ⟨mem_univ _, by rw [torusDist_comm]; exact (mem_filter.mp hz).2⟩
    have h1 : ∑ z ∈ S.filter (fun z => torusDist d m x z ≤ R), rW (torusDist d m x z) ((m_exp : ℝ) - (d : ℝ)) ≤
        ∑ z ∈ univ.filter (fun z => torusDist d m z x ≤ R), rW (torusDist d m z x) ((m_exp : ℝ) - (d : ℝ)) := by
      rw [sum_congr rfl (fun z _ => by rw [torusDist_comm d m x z])]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => rW_nonneg _ _)
    have h2 := shell_sum_inner hm1 (le_of_lt hmd) univ (torusDist d m) (card_torusBall_le d m) x R
    have h3 : (1 + (R : ℝ)) ^ m_exp ≤ (3 : ℝ) ^ m_exp * (k : ℝ) ^ ((m_exp : ℝ) / (d : ℝ)) := by
      have hpow := pow_le_pow_left₀ (by positivity) (show 1 + (R : ℝ) ≤ 3 * (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) by linarith) m_exp
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ ((1 : ℝ) / (d : ℝ))) m_exp,
        ← Real.rpow_mul (le_of_lt hk_pos), show (1 : ℝ) / (d : ℝ) * (m_exp : ℝ) = (m_exp : ℝ) / (d : ℝ) by ring] at hpow
      exact hpow
    have h4 : 0 ≤ (4 : ℝ) ^ d := by positivity
    nlinarith
  have hfar : ∑ z ∈ S.filter (fun z => ¬ torusDist d m x z ≤ R), rW (torusDist d m x z) ((m_exp : ℝ) - (d : ℝ)) ≤
      (k : ℝ) ^ ((m_exp : ℝ) / (d : ℝ)) := by
    have hterm : ∀ z ∈ S.filter (fun z => ¬ torusDist d m x z ≤ R),
        rW (torusDist d m x z) ((m_exp : ℝ) - (d : ℝ)) ≤ (k : ℝ) ^ ((m_exp : ℝ) / (d : ℝ) - 1) := fun z hz => by
      have hgt : R < torusDist d m x z := lt_of_not_ge (mem_filter.mp hz).2
      have hle : (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 1 + (torusDist d m x z : ℝ) := by
        have : (R : ℝ) ≤ (torusDist d m x z : ℝ) := by exact_mod_cast le_of_lt hgt
        linarith
      have hr := Real.rpow_le_rpow_of_nonpos (z := (m_exp : ℝ) - (d : ℝ)) (by positivity) hle hmdR
      rw [← Real.rpow_mul (le_of_lt hk_pos),
        show (1 : ℝ) / (d : ℝ) * ((m_exp : ℝ) - (d : ℝ)) = (m_exp : ℝ) / (d : ℝ) - 1 by field_simp [ne_of_gt hd_pos]] at hr
      exact hr
    calc _ ≤ ((S.filter (fun z => ¬ torusDist d m x z ≤ R)).card : ℝ) * (k : ℝ) ^ ((m_exp : ℝ) / (d : ℝ) - 1) := by
          simpa using sum_le_sum hterm
      _ ≤ (k : ℝ) * (k : ℝ) ^ ((m_exp : ℝ) / (d : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _)) (Real.rpow_nonneg (le_of_lt hk_pos) _)
      _ = (k : ℝ) ^ ((m_exp : ℝ) / (d : ℝ)) := by
          rw [rpow_one_add hk_pos, show (1 : ℝ) + ((m_exp : ℝ) / (d : ℝ) - 1) = (m_exp : ℝ) / (d : ℝ) by ring]
  rw [← sum_filter_add_sum_filter_not S (fun z => torusDist d m x z ≤ R)]; linarith

noncomputable def C_ms (d : ℕ) : ℝ :=
  max (C_tflow d * (6 * (4 : ℝ) ^ d + 1)) ((C_tflow d) ^ 2 * (d : ℝ) * C_conv d * (18 * (4 : ℝ) ^ d + 1))

lemma C_ms_pos (d : ℕ) : 0 < C_ms d :=
  lt_of_lt_of_le (mul_pos (C_tflow_pos d) (by positivity)) (le_max_left _ _)

theorem multiSourceTorusFlow_linf {d m : ℕ} (hd : 3 ≤ d) [NeZero m]
    (S : Finset (TPt d m)) (e : TPt d m × Fin d) :
    |multiSourceTorusFlow d m S e| ≤ C_ms d * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hsub := sum_rpow_torus_subset (m_exp := 1) le_rfl (by omega) S e.1
  simp only [Nat.cast_one, pow_one, rW] at hsub
  calc |multiSourceTorusFlow d m S e|
      ≤ ∑ z ∈ S, |torusUnitFlow d m z e| := abs_sum_le_sum_abs _ _
    _ ≤ C_tflow d * ∑ z ∈ S, (1 + (torusDist d m e.1 z : ℝ)) ^ (1 - (d : ℝ)) := by
        rw [mul_sum]; exact sum_le_sum (fun z _ => abs_torusUnitFlow_le hd z e)
    _ ≤ C_tflow d * ((6 * (4 : ℝ) ^ d + 1) * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (C_tflow_pos d))
    _ = (C_tflow d * (6 * (4 : ℝ) ^ d + 1)) * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by ring
    _ ≤ C_ms d * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem multiSourceTorusFlow_l2 {d m : ℕ} (hd : 3 ≤ d) [NeZero m] (S : Finset (TPt d m)) :
    ∑ e : TPt d m × Fin d, (multiSourceTorusFlow d m S e) ^ 2 ≤ C_ms d * (S.card : ℝ) ^ (1 + 2 / (d : ℝ)) := by
  set k : ℕ := S.card
  by_cases hk0 : k = 0
  · have hS0 : S = ∅ := card_eq_zero.mp hk0
    subst hS0; simp only [multiSourceTorusFlow, sum_empty, zero_pow (by norm_num : 2 ≠ 0), sum_const_zero]
    exact mul_nonneg (le_of_lt (C_ms_pos d)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  let W : TPt d m → TPt d m → ℝ := fun x z => rW (torusDist d m x z) (1 - (d : ℝ))
  have hexpand : ∑ e : TPt d m × Fin d, (multiSourceTorusFlow d m S e) ^ 2 ≤
      (C_tflow d) ^ 2 * (d : ℝ) * ∑ z ∈ S, ∑ w ∈ S, ∑ x : TPt d m, W x z * W x w := by
    have hpt : ∀ e : TPt d m × Fin d, (multiSourceTorusFlow d m S e) ^ 2 ≤
        (C_tflow d) ^ 2 * ∑ z ∈ S, ∑ w ∈ S, W e.1 z * W e.1 w := fun e => by
      have habs : |multiSourceTorusFlow d m S e| ≤ C_tflow d * ∑ z ∈ S, W e.1 z := by
        rw [mul_sum]; exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun z _ => abs_torusUnitFlow_le hd z e))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs, mul_pow] at hsq
      have hprod : (∑ z ∈ S, W e.1 z) ^ 2 = ∑ z ∈ S, ∑ w ∈ S, W e.1 z * W e.1 w := by
        rw [sq, sum_mul]; exact sum_congr rfl (fun _ _ => mul_sum _ _ _)
      rwa [hprod] at hsq
    calc ∑ e : TPt d m × Fin d, (multiSourceTorusFlow d m S e) ^ 2
        ≤ ∑ e : TPt d m × Fin d, (C_tflow d) ^ 2 * ∑ z ∈ S, ∑ w ∈ S, W e.1 z * W e.1 w := sum_le_sum (fun e _ => hpt e)
      _ = (C_tflow d) ^ 2 * ∑ x : TPt d m, ∑ _j : Fin d, ∑ z ∈ S, ∑ w ∈ S, W x z * W x w := by rw [← mul_sum, Fintype.sum_prod_type]
      _ = (C_tflow d) ^ 2 * (d : ℝ) * ∑ x : TPt d m, ∑ z ∈ S, ∑ w ∈ S, W x z * W x w := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [← mul_sum]; ring
      _ = _ := by congr 1; rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
  have hconv : ∑ z ∈ S, ∑ w ∈ S, ∑ x : TPt d m, W x z * W x w ≤
      C_conv d * ((18 * (4 : ℝ) ^ d + 1) * (k : ℝ) ^ (1 + 2 / (d : ℝ))) := by
    have hpair : ∀ z ∈ S, ∑ w ∈ S, rW (torusDist d m z w) (2 - (d : ℝ)) ≤ (18 * (4 : ℝ) ^ d + 1) * (k : ℝ) ^ (2 / (d : ℝ)) := fun z _ => by
      have h1 := sum_rpow_torus_subset (m_exp := 2) (by omega) (by omega) S z
      norm_num at h1; linarith
    calc _ ≤ ∑ z ∈ S, ∑ w ∈ S, C_conv d * rW (torusDist d m z w) (2 - (d : ℝ)) :=
          sum_le_sum (fun z _ => sum_le_sum (fun w _ => riesz_conv_torus hd z w))
      _ = C_conv d * ∑ z ∈ S, ∑ w ∈ S, rW (torusDist d m z w) (2 - (d : ℝ)) := by simp_rw [← mul_sum]
      _ ≤ C_conv d * ∑ _z ∈ S, (18 * (4 : ℝ) ^ d + 1) * (k : ℝ) ^ (2 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hpair) (le_of_lt (C_conv_pos d))
      _ = C_conv d * ((18 * (4 : ℝ) ^ d + 1) * (k : ℝ) ^ (1 + 2 / (d : ℝ))) := by
          simp only [sum_const, nsmul_eq_mul]
          rw [show (k : ℝ) * ((18 * (4 : ℝ) ^ d + 1) * (k : ℝ) ^ (2 / (d : ℝ))) =
              (18 * (4 : ℝ) ^ d + 1) * ((k : ℝ) * (k : ℝ) ^ (2 / (d : ℝ))) by ring, rpow_one_add hk_pos]
  calc ∑ e : TPt d m × Fin d, (multiSourceTorusFlow d m S e) ^ 2
      ≤ (C_tflow d) ^ 2 * (d : ℝ) * (C_conv d * ((18 * (4 : ℝ) ^ d + 1) * (k : ℝ) ^ (1 + 2 / (d : ℝ)))) :=
        le_trans hexpand (mul_le_mul_of_nonneg_left hconv (by positivity))
    _ = ((C_tflow d) ^ 2 * (d : ℝ) * C_conv d * (18 * (4 : ℝ) ^ d + 1)) * (k : ℝ) ^ (1 + 2 / (d : ℝ)) := by ring
    _ ≤ C_ms d * (k : ℝ) ^ (1 + 2 / (d : ℝ)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hk_pos) _)

end Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
