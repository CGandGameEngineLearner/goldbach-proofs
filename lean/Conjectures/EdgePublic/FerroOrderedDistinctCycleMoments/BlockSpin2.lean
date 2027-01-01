import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.BlockSpin
import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.EwensLimit

/-
Block-spin SU(2) operators, highest-weight pinching, free-vs-periodic cube
comparison, and block-magnetization concentration (Z9) for the 3D spin-1/2
Heisenberg ferromagnet.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section SU2

variable {B : Type*} [Fintype B] [DecidableEq B]

def spinFlip (w : B → Bool) (x : B) : B → Bool :=
  Function.update w x (!w x)

omit [Fintype B] in
lemma spinFlip_invol (w : B → Bool) (x : B) : spinFlip (spinFlip w x) x = w := by
  funext y; by_cases h : y = x <;> simp [spinFlip, h]

omit [Fintype B] in
lemma spinFlip_comm (w : B → Bool) (x y : B) :
    spinFlip (spinFlip w x) y = spinFlip (spinFlip w y) x := by
  funext z
  by_cases hxy : x = y
  · subst hxy; rfl
  · by_cases hx : z = x
    · subst hx; simp [spinFlip, hxy]
    · by_cases hy : z = y
      · subst hy; simp [spinFlip, Ne.symm hxy]
      · simp [spinFlip, hx, hy]

omit [Fintype B] in
lemma spinFlip_comp (w : B → Bool) (x : B) (σ : Perm B) :
    spinFlip w (σ x) ∘ σ = spinFlip (w ∘ σ) x := by
  funext y
  by_cases h : y = x
  · subst h; simp [spinFlip]
  · have : σ y ≠ σ x := fun he => h (σ.injective he)
    simp [spinFlip, h, this]

lemma magZ_spinFlip_false {w : B → Bool} {x : B} (hx : w x = false) :
    magZ (spinFlip w x) = magZ w + 1 := by
  unfold magZ
  have h1 : ∀ y : B, (if spinFlip w x y then (1 / 2 : ℝ) else -1 / 2) -
      (if w y then (1 / 2 : ℝ) else -1 / 2) = if y = x then 1 else 0 := by
    intro y; by_cases hy : y = x
    · subst hy; simp [spinFlip, hx]; norm_num
    · simp [spinFlip, hy]
  have hs : ∑ y : B, ((if spinFlip w x y then (1 / 2 : ℝ) else -1 / 2) -
      (if w y then (1 / 2 : ℝ) else -1 / 2)) = 1 := by
    simp_rw [h1]; simp
  rw [Finset.sum_sub_distrib] at hs
  linarith

lemma magZ_spinFlip_true {w : B → Bool} {x : B} (hx : w x = true) :
    magZ (spinFlip w x) = magZ w - 1 := by
  have h := magZ_spinFlip_false (w := spinFlip w x) (x := x) (by simp [spinFlip, hx])
  rw [spinFlip_invol] at h
  linarith

omit [DecidableEq B] in
lemma two_magZ_eq_int (w : B → Bool) :
    2 * magZ w = ((2 * (univ.filter fun x : B => w x = true).card : ℤ) - (Fintype.card B : ℤ) : ℤ) := by
  unfold magZ
  rw [Finset.mul_sum]
  have : ∑ x : B, 2 * (if w x then (1 / 2 : ℝ) else -1 / 2) =
      ∑ x : B, (if w x = true then (1 : ℝ) else -1) :=
    Finset.sum_congr rfl fun x _ => by cases w x <;> norm_num
  rw [this]
  have hsp : ∑ x : B, (if w x = true then (1 : ℝ) else -1) =
      ((univ.filter fun x : B => w x = true).card : ℝ) -
      ((univ.filter fun x : B => w x ≠ true).card : ℝ) := by
    have : ∀ x : B, (if w x = true then (1 : ℝ) else -1) =
        (if w x = true then 1 else 0) - (if w x ≠ true then 1 else 0) := by
      intro x; by_cases h : w x = true <;> simp [h]
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_boole]
  rw [hsp]
  have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset B)) (p := fun x => w x = true)
  rw [card_univ] at htot
  have htotR : ((univ.filter fun x : B => w x = true).card : ℝ) +
      ((univ.filter fun x : B => w x ≠ true).card : ℝ) = (Fintype.card B : ℝ) := by
    exact_mod_cast htot
  push_cast; linarith

/-- Raising operator `L+` on `B → Bool`. -/
def Lp (B : Type*) [Fintype B] [DecidableEq B] : Matrix (B → Bool) (B → Bool) ℝ :=
  fun w v => ∑ x : B, if v x = false ∧ w = spinFlip v x then 1 else 0

/-- Lowering operator `L- = L+ᵀ` on `B → Bool`. -/
def Lm (B : Type*) [Fintype B] [DecidableEq B] : Matrix (B → Bool) (B → Bool) ℝ :=
  (Lp B)ᵀ

/-- Total Casimir operator `L^2 = L- L+ + Lz^2 + Lz`. -/
def Lsq (B : Type*) [Fintype B] [DecidableEq B] : Matrix (B → Bool) (B → Bool) ℝ :=
  Lm B * Lp B + magMat * magMat + magMat

lemma Lm_apply (w v : B → Bool) :
    Lm B w v = ∑ x : B, if v x = true ∧ w = spinFlip v x then 1 else 0 := by
  simp only [Lm, Matrix.transpose_apply, Lp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiff : (w x = false ∧ v = spinFlip w x) ↔ (v x = true ∧ w = spinFlip v x) := by
    constructor
    · rintro ⟨hw, rfl⟩; exact ⟨by simp [spinFlip, hw], (spinFlip_invol w x).symm⟩
    · rintro ⟨hv, rfl⟩; exact ⟨by simp [spinFlip, hv], (spinFlip_invol v x).symm⟩
  exact if_congr hiff rfl rfl

omit [Fintype B] in
lemma spinFlip_eq_imp_eq {v : B → Bool} {x y : B} (h : spinFlip v x = spinFlip v y) : x = y := by
  by_contra hne
  have := congrFun h x
  simp [spinFlip, hne] at this

lemma Lp_eq_ite (w v : B → Bool) :
    Lp B w v = if ∃ x : B, v x = false ∧ w = spinFlip v x then 1 else 0 := by
  unfold Lp
  by_cases h : ∃ x : B, v x = false ∧ w = spinFlip v x
  · obtain ⟨x, hx1, hx2⟩ := h
    rw [ite_eq_left ⟨x, hx1, hx2⟩, Finset.sum_eq_single x]
    · simp [hx1, hx2]
    · intro y _ hne; exact ite_eq_right fun hy => hne (spinFlip_eq_imp_eq (hy.2.symm.trans hx2))
    · intro hn; exact (hn (mem_univ x)).elim
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => h ⟨x, hx⟩

lemma Lm_eq_ite (w v : B → Bool) :
    Lm B w v = if ∃ x : B, v x = true ∧ w = spinFlip v x then 1 else 0 := by
  rw [Lm_apply]
  by_cases h : ∃ x : B, v x = true ∧ w = spinFlip v x
  · obtain ⟨x, hx1, hx2⟩ := h
    rw [ite_eq_left ⟨x, hx1, hx2⟩, Finset.sum_eq_single x]
    · simp [hx1, hx2]
    · intro y _ hne; exact ite_eq_right fun hy => hne (spinFlip_eq_imp_eq (hy.2.symm.trans hx2))
    · intro hn; exact (hn (mem_univ x)).elim
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => h ⟨x, hx⟩

lemma Lz_Lp_comm : magMat * Lp B - Lp B * magMat = Lp B := by
  ext w v
  simp only [Matrix.sub_apply, magMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Lp_eq_ite]
  split_ifs with h
  · obtain ⟨x, hx1, rfl⟩ := h; rw [magZ_spinFlip_false hx1]; ring
  · ring

lemma Lz_Lm_comm : magMat * Lm B - Lm B * magMat = -Lm B := by
  ext w v
  simp only [Matrix.sub_apply, Matrix.neg_apply, magMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Lm_eq_ite]
  split_ifs with h
  · obtain ⟨x, hx1, rfl⟩ := h; rw [magZ_spinFlip_true hx1]; ring
  · ring

lemma Lp_Lm_mul_apply (w v : B → Bool) :
    (Lp B * Lm B) w v =
    ∑ x : B, ∑ y : B, if v x = true ∧ spinFlip v x y = false ∧ w = spinFlip (spinFlip v x) y
      then (1 : ℝ) else 0 := by
  simp only [Matrix.mul_apply, Lp, Lm_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : v x = true
  · rw [Finset.sum_eq_single (spinFlip v x)]
    · by_cases h2 : spinFlip v x y = false ∧ w = spinFlip (spinFlip v x) y
      · simp [h1, h2]
      · simp only [h1, true_and, ite_eq_right h2]
        by_cases h3 : spinFlip v x y = false
        · have : w ≠ spinFlip (spinFlip v x) y := fun hw => h2 ⟨h3, hw⟩
          simp [h3, this]
        · simp [h3]
    · intro u _ hne; simp [hne]
    · intro hn; exact (hn (mem_univ _)).elim
  · rw [ite_eq_right (fun h => h1 h.1)]
    exact Finset.sum_eq_zero fun u _ => by simp [h1]

lemma Lm_Lp_mul_apply (w v : B → Bool) :
    (Lm B * Lp B) w v =
    ∑ x : B, ∑ y : B, if v x = false ∧ spinFlip v x y = true ∧ w = spinFlip (spinFlip v x) y
      then (1 : ℝ) else 0 := by
  simp only [Matrix.mul_apply, Lm_apply, Lp]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : v x = false
  · rw [Finset.sum_eq_single (spinFlip v x)]
    · by_cases h2 : spinFlip v x y = true ∧ w = spinFlip (spinFlip v x) y
      · simp [h1, h2]
      · simp only [h1, true_and, ite_eq_right h2]
        by_cases h3 : spinFlip v x y = true
        · have : w ≠ spinFlip (spinFlip v x) y := fun hw => h2 ⟨h3, hw⟩
          simp [h3, this]
        · simp [h3]
    · intro u _ hne; simp [hne]
    · intro hn; exact (hn (mem_univ _)).elim
  · rw [ite_eq_right (fun h => h1 h.1)]
    exact Finset.sum_eq_zero fun u _ => by simp [h1]

lemma Lp_Lm_comm : Lp B * Lm B - Lm B * Lp B = (2 : ℝ) • magMat := by
  ext w v
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, magMat, Matrix.diagonal_apply,
    Lp_Lm_mul_apply, Lm_Lp_mul_apply]
  have hoff : ∀ x y : B, x ≠ y →
      (if v x = true ∧ spinFlip v x y = false ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0) =
      (if v y = false ∧ spinFlip v y x = true ∧ w = spinFlip (spinFlip v y) x then (1 : ℝ) else 0) := by
    intro x y hne
    refine if_congr ?_ rfl rfl
    have hsf1 : spinFlip v x y = v y := by simp [spinFlip, hne.symm]
    have hsf2 : spinFlip v y x = v x := by simp [spinFlip, hne]
    rw [hsf1, hsf2]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3.trans (spinFlip_comm v x y)⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3.trans (spinFlip_comm v y x)⟩
  have hswap : (∑ x : B, ∑ y : B,
      if x ≠ y ∧ v x = true ∧ spinFlip v x y = false ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0) =
      ∑ x : B, ∑ y : B,
      if x ≠ y ∧ v x = false ∧ spinFlip v x y = true ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hne : x = y
    · subst hne; simp
    · simp only [hne, ne_eq, not_false_eq_true, true_and, show y ≠ x from Ne.symm hne]
      exact hoff x y hne
  have hsub : (∑ x : B, ∑ y : B, if v x = true ∧ spinFlip v x y = false ∧ w = spinFlip (spinFlip v x) y
        then (1 : ℝ) else 0) -
      (∑ x : B, ∑ y : B, if v x = false ∧ spinFlip v x y = true ∧ w = spinFlip (spinFlip v x) y
        then (1 : ℝ) else 0) =
      (∑ x : B, if v x = true ∧ spinFlip v x x = false ∧ w = spinFlip (spinFlip v x) x
        then (1 : ℝ) else 0) -
      (∑ x : B, if v x = false ∧ spinFlip v x x = true ∧ w = spinFlip (spinFlip v x) x
        then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsplit_xy : ∀ x y : B,
        (if v x = true ∧ spinFlip v x y = false ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0) -
        (if v x = false ∧ spinFlip v x y = true ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0) =
        (if x = y then
          (if v x = true ∧ spinFlip v x x = false ∧ w = spinFlip (spinFlip v x) x then (1 : ℝ) else 0) -
          (if v x = false ∧ spinFlip v x x = true ∧ w = spinFlip (spinFlip v x) x then (1 : ℝ) else 0)
         else
          (if x ≠ y ∧ v x = true ∧ spinFlip v x y = false ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0) -
          (if x ≠ y ∧ v x = false ∧ spinFlip v x y = true ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0)) := by
      intro x y; by_cases h : x = y
      · subst h; simp
      · simp [h]
    calc ∑ x : B, ((∑ y : B, if v x = true ∧ spinFlip v x y = false ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0) -
          ∑ y : B, if v x = false ∧ spinFlip v x y = true ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0)
        = ∑ x : B, ∑ y : B,
            ((if v x = true ∧ spinFlip v x y = false ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0) -
             (if v x = false ∧ spinFlip v x y = true ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun x _ => (Finset.sum_sub_distrib _ _).symm
      _ = ∑ x : B, ((if v x = true ∧ spinFlip v x x = false ∧ w = spinFlip (spinFlip v x) x then (1 : ℝ) else 0) -
            (if v x = false ∧ spinFlip v x x = true ∧ w = spinFlip (spinFlip v x) x then (1 : ℝ) else 0)) +
          ∑ x : B, ∑ y : B,
            ((if x ≠ y ∧ v x = true ∧ spinFlip v x y = false ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0) -
             (if x ≠ y ∧ v x = false ∧ spinFlip v x y = true ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hd : (if v x = true ∧ spinFlip v x x = false ∧ w = spinFlip (spinFlip v x) x then (1 : ℝ) else 0) -
                (if v x = false ∧ spinFlip v x x = true ∧ w = spinFlip (spinFlip v x) x then (1 : ℝ) else 0) =
                ∑ y : B, if x = y then
                  (if v x = true ∧ spinFlip v x x = false ∧ w = spinFlip (spinFlip v x) x then (1 : ℝ) else 0) -
                  (if v x = false ∧ spinFlip v x x = true ∧ w = spinFlip (spinFlip v x) x then (1 : ℝ) else 0) else 0 := by
              rw [Finset.sum_eq_single x (fun y _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ x)).elim)]
              simp
            rw [hd, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hsplit_xy x y]; by_cases h : x = y <;> simp [h]
      _ = ∑ x : B, ((if v x = true ∧ spinFlip v x x = false ∧ w = spinFlip (spinFlip v x) x then (1 : ℝ) else 0) -
            (if v x = false ∧ spinFlip v x x = true ∧ w = spinFlip (spinFlip v x) x then (1 : ℝ) else 0)) := by
            have hz : ∑ x : B, ∑ y : B,
                ((if x ≠ y ∧ v x = true ∧ spinFlip v x y = false ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0) -
                 (if x ≠ y ∧ v x = false ∧ spinFlip v x y = true ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0)) = 0 := by
              simp_rw [Finset.sum_sub_distrib]
              refine sub_eq_zero.mpr ?_
              have hsw1 : ∀ x y : B,
                  (if x ≠ y ∧ v x = true ∧ spinFlip v x y = false ∧ w = spinFlip (spinFlip v x) y then (1 : ℝ) else 0) =
                  (if y ≠ x ∧ v y = false ∧ spinFlip v y x = true ∧ w = spinFlip (spinFlip v y) x then (1 : ℝ) else 0) :=
                fun x y => by
                  by_cases h : x = y
                  · subst h; simp
                  · simp only [h, Ne.symm h, ne_eq, not_false_eq_true, true_and]
                    exact hoff x y h
              conv_lhs =>
                arg 2; ext x; arg 2; ext y; rw [hsw1 x y]
              rw [Finset.sum_comm]
            rw [hz, add_zero]
  rw [hsub]
  have hdiag : (∑ x : B, if v x = true ∧ spinFlip v x x = false ∧ w = spinFlip (spinFlip v x) x
        then (1 : ℝ) else 0) -
      (∑ x : B, if v x = false ∧ spinFlip v x x = true ∧ w = spinFlip (spinFlip v x) x
        then (1 : ℝ) else 0) =
      if w = v then 2 * magZ v else 0 := by
    by_cases h : w = v
    · subst h; rw [ite_eq_left rfl, ← Finset.sum_sub_distrib, magZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases hx : w x <;> simp [spinFlip, hx] <;> norm_num
    · rw [ite_eq_right h]
      have h1 : ∀ x : B, ¬(v x = true ∧ spinFlip v x x = false ∧ w = spinFlip (spinFlip v x) x) :=
        fun x ⟨_, _, hw⟩ => h (hw.trans (spinFlip_invol v x))
      have h2 : ∀ x : B, ¬(v x = false ∧ spinFlip v x x = true ∧ w = spinFlip (spinFlip v x) x) :=
        fun x ⟨_, _, hw⟩ => h (hw.trans (spinFlip_invol v x))
      simp [h1, h2]
  by_cases h : w = v
  · subst h; simpa using hdiag
  · simpa [h] using hdiag

lemma Lsq_eq_alt : Lsq B = Lp B * Lm B + magMat * magMat - magMat := by
  unfold Lsq
  have h := Lp_Lm_comm (B := B)
  have he : Lm B * Lp B = Lp B * Lm B - (2 : ℝ) • magMat := by
    calc Lm B * Lp B = Lp B * Lm B - (Lp B * Lm B - Lm B * Lp B) := by abel
      _ = Lp B * Lm B - (2 : ℝ) • magMat := by rw [h]
  rw [he]; ext w v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma Lsq_symm : (Lsq B)ᵀ = Lsq B := by
  simp only [Lsq, Lm, transpose_add, transpose_mul, transpose_transpose, magMat_symm]

lemma Lsq_isHermitian : (Lsq B).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Lsq_symm]

lemma Lsq_comm_Lz : Lsq B * magMat = magMat * Lsq B := by
  have h1 : magMat * (Lm B * Lp B) = (Lm B * Lp B) * magMat := by
    have hLp : magMat * Lp B = Lp B * magMat + Lp B := eq_add_of_sub_eq' Lz_Lp_comm
    have hLm : magMat * Lm B = Lm B * magMat - Lm B := by
      calc magMat * Lm B = (magMat * Lm B - Lm B * magMat) + Lm B * magMat := by abel
        _ = -Lm B + Lm B * magMat := by rw [Lz_Lm_comm]
        _ = Lm B * magMat - Lm B := by abel
    calc magMat * (Lm B * Lp B) = (magMat * Lm B) * Lp B := by rw [Matrix.mul_assoc]
      _ = (Lm B * magMat - Lm B) * Lp B := by rw [hLm]
      _ = Lm B * (magMat * Lp B) - Lm B * Lp B := by rw [sub_mul, Matrix.mul_assoc]
      _ = Lm B * (Lp B * magMat + Lp B) - Lm B * Lp B := by rw [hLp]
      _ = (Lm B * Lp B) * magMat := by rw [mul_add, Matrix.mul_assoc]; abel
  simp only [Lsq, add_mul, mul_add, h1, Matrix.mul_assoc]

lemma Lsq_comm_Lp : Lsq B * Lp B = Lp B * Lsq B := by
  have hLp : magMat * Lp B = Lp B * magMat + Lp B := eq_add_of_sub_eq' Lz_Lp_comm
  have hLmLp : Lp B * Lm B = Lm B * Lp B + (2 : ℝ) • magMat := eq_add_of_sub_eq' Lp_Lm_comm
  have hsq : (magMat * magMat) * Lp B = Lp B * (magMat * magMat) + (2 : ℝ) • (Lp B * magMat) + Lp B := by
    calc (magMat * magMat) * Lp B = magMat * (magMat * Lp B) := by rw [Matrix.mul_assoc]
      _ = magMat * (Lp B * magMat + Lp B) := by rw [hLp]
      _ = (magMat * Lp B) * magMat + magMat * Lp B := by rw [mul_add, Matrix.mul_assoc]
      _ = (Lp B * magMat + Lp B) * magMat + (Lp B * magMat + Lp B) := by rw [hLp]
      _ = Lp B * (magMat * magMat) + (2 : ℝ) • (Lp B * magMat) + Lp B := by
          rw [add_mul, Matrix.mul_assoc]; ext w v; simp [Matrix.add_apply, Matrix.smul_apply]; ring
  calc Lsq B * Lp B
      = Lm B * (Lp B * Lp B) + (magMat * magMat) * Lp B + magMat * Lp B := by
          simp only [Lsq, add_mul, Matrix.mul_assoc]
    _ = Lm B * Lp B * Lp B + Lp B * (magMat * magMat) + (2 : ℝ) • (Lp B * magMat) + Lp B +
        (Lp B * magMat + Lp B) := by rw [← Matrix.mul_assoc (Lm B), hsq, hLp]; abel
    _ = (Lp B * Lm B - (2 : ℝ) • magMat) * Lp B + Lp B * (magMat * magMat) +
        (2 : ℝ) • (Lp B * magMat) + Lp B + (Lp B * magMat + Lp B) := by
          have : Lm B * Lp B = Lp B * Lm B - (2 : ℝ) • magMat := by
            calc Lm B * Lp B = Lp B * Lm B - (Lp B * Lm B - Lm B * Lp B) := by abel
              _ = Lp B * Lm B - (2 : ℝ) • magMat := by rw [Lp_Lm_comm]
          rw [this]
    _ = Lp B * (Lm B * Lp B) + Lp B * (magMat * magMat) + Lp B * magMat := by
          rw [sub_mul, Matrix.smul_mul, hLp, Matrix.mul_assoc]
          ext w v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    _ = Lp B * Lsq B := by simp only [Lsq, mul_add]

lemma Lsq_comm_Lm : Lsq B * Lm B = Lm B * Lsq B := by
  have := congrArg Matrix.transpose (Lsq_comm_Lp (B := B))
  simpa only [transpose_mul, Lsq_symm, Lm] using this.symm

lemma permMat_comm_Lp (σ : Perm B) : permMat σ * Lp B = Lp B * permMat σ := by
  ext w v
  have hL : (permMat σ * Lp B) w v = Lp B (w ∘ σ) v := by
    simp [Matrix.mul_apply, permMat]
  have hR : (Lp B * permMat σ) w v = Lp B w (v ∘ σ.symm) := by
    simp only [Matrix.mul_apply, permMat, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (v ∘ σ.symm)]
    · have : (v ∘ σ.symm) ∘ σ = v := by funext x; simp
      simp [this]
    · intro u _ hne
      have : u ∘ σ ≠ v := fun he => hne (by funext x; have := congrFun he (σ.symm x); simpa using this)
      simp [this]
    · intro hn; exact (hn (mem_univ _)).elim
  rw [hL, hR]; unfold Lp
  symm
  refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
  refine if_congr ?_ rfl rfl
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hw; rw [hw, spinFlip_comp]
    congr 1; funext y; simp
  · intro hw
    have : (w ∘ σ) ∘ σ.symm = spinFlip v x ∘ σ.symm := by rw [hw]
    have h1 : (w ∘ σ) ∘ σ.symm = w := by funext y; simp
    rw [h1] at this
    rw [this, ← spinFlip_comp]
    simp

lemma permMat_comm_Lm (σ : Perm B) : permMat σ * Lm B = Lm B * permMat σ := by
  have := congrArg Matrix.transpose (permMat_comm_Lp σ⁻¹)
  simpa only [transpose_mul, permMat_transpose, inv_inv, Lm] using this.symm

lemma permMat_comm_Lsq (σ : Perm B) : permMat σ * Lsq B = Lsq B * permMat σ := by
  simp only [Lsq, mul_add, add_mul, ← Matrix.mul_assoc, permMat_comm_Lm, permMat_comm_magMat]
  simp only [Matrix.mul_assoc, permMat_comm_Lp, permMat_comm_magMat]

lemma Lsq_eq_casimir :
    Lsq B = ((2 * (Fintype.card B : ℝ) - (Fintype.card B : ℝ) ^ 2) / 4) • (1 : Matrix (B → Bool) (B → Bool) ℝ) +
      (1 / 2 : ℝ) • ∑ x : B, ∑ y : B, permMat (Equiv.swap x y) := by
  ext w v
  have h1 : (Lm B * Lp B) w v =
      ∑ x : B, ∑ y : B, if v x = false ∧ (if y = x then true else v y) = true ∧
        w = Function.update (Function.update v x true) y false then (1 : ℝ) else 0 := by
    rw [Lm_Lp_mul_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
    by_cases hx : v x = false
    · have hu : spinFlip v x = Function.update v x true := by simp [spinFlip, hx]
      simp only [hx, true_and, hu]
      by_cases hy : y = x
      · subst hy; simp [spinFlip]
      · simp only [hy, ↓reduceIte, Function.update_of_ne hy]
        refine and_congr_right fun hvy => ?_
        have hup : Function.update v x true y = true := by simp [hy, hvy]
        simp [spinFlip, hup]
    · simp [hx]
  have hsum_swap : (∑ x : B, ∑ y : B, permMat (Equiv.swap x y) w v) =
      (∑ x : B, if w = v then (1 : ℝ) else 0) +
      ∑ x : B, ∑ y : B, if x ≠ y ∧ w ∘ Equiv.swap x y = v then (1 : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hdx : (if w = v then (1 : ℝ) else 0) =
        ∑ y : B, if y = x ∧ w = v then (1 : ℝ) else 0 := by
      rw [Finset.sum_eq_single x (fun y _ hne => by simp [hne]) (fun hn => (hn (mem_univ x)).elim)]
      simp
    rw [hdx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : x = y
    · subst h; simp [permMat]
    · simp [h, Ne.symm h, permMat]
  have hswap_split : ∀ x y : B, x ≠ y →
      (if w ∘ Equiv.swap x y = v then (1 : ℝ) else 0) =
      (if w = v ∧ v x = v y then (1 : ℝ) else 0) +
      (if v x = false ∧ v y = true ∧ w = Function.update (Function.update v x true) y false then (1 : ℝ) else 0) +
      (if v x = true ∧ v y = false ∧ w = Function.update (Function.update v y true) x false then (1 : ℝ) else 0) := by
    intro x y hne
    have hcomp : w ∘ Equiv.swap x y = v ↔ w = v ∘ Equiv.swap x y :=
      ⟨fun h => by rw [← h]; funext z; simp, fun h => by rw [h]; funext z; simp⟩
    have hif := if_congr hcomp (rfl : (1 : ℝ) = 1) (rfl : (0 : ℝ) = 0)
    rw [hif]
    cases hx : v x <;> cases hy : v y
    · have : v ∘ Equiv.swap x y = v := by
        funext z; by_cases h1 : z = x
        · subst h1; simp [hx, hy]
        · by_cases h2 : z = y
          · subst h2; simp [hx, hy]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [this]
    · have : v ∘ Equiv.swap x y = Function.update (Function.update v x true) y false := by
        funext z; by_cases h1 : z = x
        · subst h1; simp [hne, hy]
        · by_cases h2 : z = y
          · subst h2; simp [hx]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
      have hne' : w = v → w ≠ Function.update (Function.update v x true) y false := by
        intro hw h2; have := congrFun (hw.symm.trans h2) x; simp [hx, hne] at this
      by_cases hw : w = Function.update (Function.update v x true) y false
      · have hnv : w ≠ v := fun h => hne' h hw
        simp [this, hw, hnv]
      · simp [this, hw]
    · have : v ∘ Equiv.swap x y = Function.update (Function.update v y true) x false := by
        funext z; by_cases h1 : z = y
        · subst h1; simp [hne.symm, hx]
        · by_cases h2 : z = x
          · subst h2; simp [hy]
          · simp [Equiv.swap_apply_of_ne_of_ne h2 h1, h1, h2]
      have hne' : w = v → w ≠ Function.update (Function.update v y true) x false := by
        intro hw h2; have := congrFun (hw.symm.trans h2) y; simp [hy, hne.symm] at this
      by_cases hw : w = Function.update (Function.update v y true) x false
      · have hnv : w ≠ v := fun h => hne' h hw
        simp [this, hw, hnv]
      · simp [this, hw]
    · have : v ∘ Equiv.swap x y = v := by
        funext z; by_cases h1 : z = x
        · subst h1; simp [hx, hy]
        · by_cases h2 : z = y
          · subst h2; simp [hx, hy]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [this]
  have h1_split : (Lm B * Lp B) w v =
      (if w = v then (univ.filter fun x : B => v x = false).card else 0) +
      ∑ x : B, ∑ y : B, if x ≠ y ∧ v x = false ∧ v y = true ∧
        w = Function.update (Function.update v x true) y false then (1 : ℝ) else 0 := by
    rw [h1]
    have hsp : ∀ x y : B,
        (if v x = false ∧ (if y = x then true else v y) = true ∧
            w = Function.update (Function.update v x true) y false then (1 : ℝ) else 0) =
        (if y = x ∧ v x = false ∧ w = v then (1 : ℝ) else 0) +
        (if x ≠ y ∧ v x = false ∧ v y = true ∧
            w = Function.update (Function.update v x true) y false then (1 : ℝ) else 0) := by
      intro x y; by_cases hy : y = x
      · subst hy
        have hf : Function.update (Function.update v y true) y false =
            if v y = false then v else Function.update v y false := by
          funext z; by_cases hz : z = y
          · subst hz; by_cases hv : v z = false <;> simp [hv]
          · by_cases hv : v y = false <;> simp [hz, hv]
        by_cases hv : v y = false
        · simp [hv, hf]
        · simp [hv]
      · simp [hy, Ne.symm hy]
    simp_rw [hsp, Finset.sum_add_distrib]
    congr 1
    by_cases hw : w = v
    · subst hw; rw [ite_eq_left rfl]
      calc ∑ x : B, ∑ y : B, (if y = x ∧ w x = false ∧ w = w then (1 : ℝ) else 0)
          = ∑ x : B, if w x = false then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun x _ => by
              rw [Finset.sum_eq_single x (fun y _ hne => by simp [hne]) (fun hn => (hn (mem_univ x)).elim)]
              simp
        _ = (univ.filter fun x : B => w x = false).card := by rw [Finset.sum_boole]
    · rw [ite_eq_right hw]
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hw]
  have hLsq_lhs : Lsq B w v = (Lm B * Lp B) w v + (if w = v then magZ v * magZ v + magZ v else 0) := by
    simp only [Lsq, Matrix.add_apply, magMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : w = v <;> simp [h]; ring
  rw [hLsq_lhs, h1_split]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.sum_apply, hsum_swap]
  have hpart : ∑ x : B, ∑ y : B, (if x ≠ y ∧ w ∘ Equiv.swap x y = v then (1 : ℝ) else 0) =
      (if w = v then ∑ x : B, ∑ y : B, if x ≠ y ∧ v x = v y then (1 : ℝ) else 0 else 0) +
      2 * ∑ x : B, ∑ y : B, if x ≠ y ∧ v x = false ∧ v y = true ∧
        w = Function.update (Function.update v x true) y false then (1 : ℝ) else 0 := by
    have hr : ∀ x y : B,
        (if x ≠ y ∧ w ∘ Equiv.swap x y = v then (1 : ℝ) else 0) =
        (if x ≠ y ∧ w = v ∧ v x = v y then (1 : ℝ) else 0) +
        (if x ≠ y ∧ v x = false ∧ v y = true ∧ w = Function.update (Function.update v x true) y false then (1 : ℝ) else 0) +
        (if x ≠ y ∧ v x = true ∧ v y = false ∧ w = Function.update (Function.update v y true) x false then (1 : ℝ) else 0) := by
      intro x y; by_cases hne : x = y
      · subst hne; simp
      · simp only [hne, ne_eq, not_false_eq_true, true_and]; exact hswap_split x y hne
    simp_rw [hr, Finset.sum_add_distrib]
    have hsym : (∑ x : B, ∑ y : B, if x ≠ y ∧ v x = true ∧ v y = false ∧
          w = Function.update (Function.update v y true) x false then (1 : ℝ) else 0) =
        ∑ x : B, ∑ y : B, if x ≠ y ∧ v x = false ∧ v y = true ∧
          w = Function.update (Function.update v x true) y false then (1 : ℝ) else 0 := by
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
      tauto
    rw [hsym, add_assoc, ← two_mul]
    congr 1
    by_cases hw : w = v
    · subst hw; simp
    · rw [ite_eq_right hw]
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hw]
  rw [hpart]
  by_cases hw : w = v
  · subst hw
    simp only [ite_true]
    set a := (univ.filter fun x : B => w x = true).card
    set b := (univ.filter fun x : B => w x = false).card
    have hab : (a : ℝ) + (b : ℝ) = (Fintype.card B : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset B)) (p := fun x => w x = true)
      have he : (univ.filter fun x : B => ¬ w x = true) = univ.filter fun x : B => w x = false := by
        ext x; cases w x <;> simp
      rw [he, card_univ] at h
      exact_mod_cast h
    have hmz : magZ w = ((a : ℝ) - (b : ℝ)) / 2 := by
      have h := two_magZ_eq_int w
      push_cast at h
      linarith
    have hsame : ∑ x : B, ∑ y : B, (if x ≠ y ∧ w x = w y then (1 : ℝ) else 0) =
        (a : ℝ) * (a - 1) + (b : ℝ) * (b - 1) := by
      have h1' : ∀ x y : B, (if x ≠ y ∧ w x = w y then (1 : ℝ) else 0) =
          (if w x = w y then (1 : ℝ) else 0) - (if x = y then (1 : ℝ) else 0) := by
        intro x y; by_cases h : x = y <;> simp [h]
      simp_rw [h1', Finset.sum_sub_distrib]
      have hd : ∑ x : B, ∑ y : B, (if x = y then (1 : ℝ) else 0) = (Fintype.card B : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hall : ∑ x : B, ∑ y : B, (if w x = w y then (1 : ℝ) else 0) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
        have h2 : ∀ x y : B, (if w x = w y then (1 : ℝ) else 0) =
            (if w x = true then 1 else 0) * (if w y = true then 1 else 0) +
            (if w x = false then 1 else 0) * (if w y = false then 1 else 0) := by
          intro x y; cases w x <;> cases w y <;> norm_num
        simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]
        change (a : ℝ) * a + (b : ℝ) * b = _; ring
      rw [hall, hd]; linarith
    have hcard_sum : (∑ _x : B, (1 : ℝ)) = (Fintype.card B : ℝ) := by simp
    rw [hsame, hcard_sum, hmz]
    change (b : ℝ) + _ + _ = _
    rw [← hab]; ring
  · simp only [hw, ite_false, zero_add, add_zero, mul_zero, Finset.sum_const_zero]; ring

lemma trace_permMat_eq {X : Type*} [Fintype X] [DecidableEq X] (ρ : Perm X) :
    Matrix.trace (permMat ρ) = (2 : ℝ) ^ numCyc ρ := by
  have hw : (∑ w : X → Bool, if w ∘ ρ = w then (1 : ℝ) else 0) = (2 : ℝ) ^ numCyc ρ := by
    let e : (cycRep ρ → Bool) ≃ {w : X → Bool // w ∘ ρ = w} := {
      toFun := fun f =>
        ⟨fun z => f ⟨cycSet ρ z, mem_image_of_mem _ (mem_univ z)⟩, by
          rw [inv_cycRep_iff]; intro C hC a ha b hb
          obtain ⟨z, -, rfl⟩ := mem_image.mp hC
          rw [mem_cycSet] at ha hb
          congr 1; ext1; exact (cycSet_eq_of_sameCycle ha).symm.trans (cycSet_eq_of_sameCycle hb)⟩
      invFun := fun w C => w.1 (Classical.choose (mem_image.mp C.2))
      left_inv := fun f => funext fun C =>
        congrArg f (Subtype.ext (Classical.choose_spec (mem_image.mp C.2)).2)
      right_inv := fun w => Subtype.ext <| funext fun z => by
        set u := Classical.choose (mem_image.mp (mem_image_of_mem (cycSet ρ) (mem_univ z)))
        have hu : cycSet ρ u = cycSet ρ z :=
          (Classical.choose_spec (mem_image.mp (mem_image_of_mem (cycSet ρ) (mem_univ z)))).2
        have hum : u ∈ cycSet ρ z := by rw [← hu]; exact (mem_cycSet ρ u u).mpr SameCycle.rfl
        exact (inv_cycRep_iff ρ w.1).mp w.2 (cycSet ρ z) (mem_image_of_mem _ (mem_univ z))
          u hum z ((mem_cycSet ρ z z).mpr SameCycle.rfl)
    }
    rw [← Finset.sum_filter, show (∑ w ∈ univ.filter (fun w : X → Bool => w ∘ ρ = w), (1 : ℝ)) =
        ((univ.filter fun w : X → Bool => w ∘ ρ = w).card : ℝ) by rw [Finset.sum_const, nsmul_one]]
    have hcard : (univ.filter fun w : X → Bool => w ∘ ρ = w).card = 2 ^ numCyc ρ := by
      have h1 : (univ.filter fun w : X → Bool => w ∘ ρ = w).card =
          Fintype.card {w : X → Bool // w ∘ ρ = w} := by
        rw [Fintype.card_subtype]
      rw [h1, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, numCyc]
    exact_mod_cast hcard
  simpa [Matrix.trace, Matrix.diag_apply, permMat] using hw

lemma trace_permMat_swap_mul {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Perm X) (x y : X) :
    Matrix.trace (permMat σ * permMat (Equiv.swap x y)) =
    (2 : ℝ) ^ numCyc σ * (if x = y then (1 : ℝ) else if σ.SameCycle x y then (2 : ℝ) else (1 / 2 : ℝ)) := by
  rw [permMat_mul, trace_permMat_eq]
  by_cases hxy : x = y
  · subst hxy; simp [show σ * Equiv.refl X = σ from mul_one σ]
  · rw [ite_eq_right hxy]
    have hdiff : ∀ (ρ : Perm X) (a b : X), a ≠ b →
        (numCyc (ρ * Equiv.swap a b) : ℤ) = (numCyc ρ : ℤ) + (if ρ.SameCycle a b then 1 else -1) := by
      intro ρ a b hne
      let S : Finset X := {a, b}
      have haS : a ∈ S := by simp [S]
      have hbS : b ∈ S := by simp [S]
      let τ : Perm S := Equiv.swap ⟨a, haS⟩ ⟨b, hbS⟩
      have hext : extendPerm S τ = Equiv.swap a b := by
        ext z; by_cases h1 : z = a
        · subst h1; simp [extendPerm, S, τ]
        · by_cases h2 : z = b
          · subst h2; simp [extendPerm, S, τ, h1]
          · simp [extendPerm, S, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [← hext]
      have hn := numCyc_mul_extend ρ S τ
      have hret_cases : ∀ (π : Perm S),
          (π = 1 ∧ numCyc π = 2 ∧ ¬ π.SameCycle ⟨a, haS⟩ ⟨b, hbS⟩) ∨
          (π = τ ∧ numCyc π = 1 ∧ π.SameCycle ⟨a, haS⟩ ⟨b, hbS⟩) := by
        intro π
        have hmem_a : π ⟨a, haS⟩ = ⟨a, haS⟩ ∨ π ⟨a, haS⟩ = ⟨b, hbS⟩ := by
          have hm : (π ⟨a, haS⟩).1 ∈ S := (π ⟨a, haS⟩).2
          simp only [S, mem_insert, mem_singleton] at hm
          exact hm.imp Subtype.ext Subtype.ext
        have hmem_b : π ⟨b, hbS⟩ = ⟨a, haS⟩ ∨ π ⟨b, hbS⟩ = ⟨b, hbS⟩ := by
          have hm : (π ⟨b, hbS⟩).1 ∈ S := (π ⟨b, hbS⟩).2
          simp only [S, mem_insert, mem_singleton] at hm
          exact hm.imp Subtype.ext Subtype.ext
        rcases hmem_a with ha1 | ha2
        · have hb2 : π ⟨b, hbS⟩ = ⟨b, hbS⟩ := hmem_b.resolve_left fun hb1 =>
            hne (congrArg Subtype.val (π.injective (ha1.trans hb1.symm)))
          have hπ : π = 1 := by
            ext ⟨z, hz⟩; simp only [S, mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact congrArg Subtype.val ha1
            · exact congrArg Subtype.val hb2
          subst hπ
          refine Or.inl ⟨rfl, ?_, ?_⟩
          · unfold numCyc cycRep
            have : univ.image (cycSet (1 : Perm S)) = {{⟨a, haS⟩}, {⟨b, hbS⟩}} := by
              ext C; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
              constructor
              · rintro ⟨⟨z, hz⟩, rfl⟩
                simp only [S, mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl
                · left; ext ⟨w, hw⟩; simp [mem_cycSet, SameCycle, eq_comm]
                · right; ext ⟨w, hw⟩; simp [mem_cycSet, SameCycle, eq_comm]
              · rintro (rfl | rfl)
                · exact ⟨⟨a, haS⟩, by ext ⟨w, hw⟩; simp [mem_cycSet, SameCycle, eq_comm]⟩
                · exact ⟨⟨b, hbS⟩, by ext ⟨w, hw⟩; simp [mem_cycSet, SameCycle, eq_comm]⟩
            rw [this, card_pair]; intro he
            have : (⟨a, haS⟩ : S) ∈ ({⟨b, hbS⟩} : Finset S) := by rw [← he]; simp
            simp [hne] at this
          · intro ⟨k, hk⟩; simp at hk; exact hne hk
        · have hb1 : π ⟨b, hbS⟩ = ⟨a, haS⟩ := hmem_b.resolve_right fun hb2 =>
            hne (congrArg Subtype.val (π.injective (ha2.trans hb2.symm)))
          have hπ : π = τ := by
            ext ⟨z, hz⟩; simp only [S, mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · simpa [τ] using congrArg Subtype.val ha2
            · simpa [τ] using congrArg Subtype.val hb1
          subst hπ
          refine Or.inr ⟨rfl, ?_, ⟨1, by simp [τ]⟩⟩
          unfold numCyc cycRep
          have : univ.image (cycSet τ) = {univ} := by
            ext C; simp only [mem_image, mem_univ, true_and, mem_singleton]
            have hall : ∀ x y : S, τ.SameCycle x y := by
              rintro ⟨x, hx⟩ ⟨y, hy⟩
              simp only [S, mem_insert, mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact SameCycle.rfl
              · exact ⟨1, by simp [τ]⟩
              · exact ⟨1, by simp [τ]⟩
              · exact SameCycle.rfl
            constructor
            · rintro ⟨x, rfl⟩; ext y; simp [mem_cycSet, hall x y]
            · rintro rfl; exact ⟨⟨a, haS⟩, by ext y; simp [mem_cycSet, hall _ y]⟩
          rw [this, card_singleton]
      have hsc_iff : ρ.SameCycle a b ↔ (retPerm ρ S).SameCycle ⟨a, haS⟩ ⟨b, hbS⟩ :=
        (sameCycle_retPerm_iff ρ S ⟨a, haS⟩ ⟨b, hbS⟩).symm
      rcases hret_cases (retPerm ρ S) with ⟨h1, _, hns⟩ | ⟨h2, _, hs⟩
      · have hτ2 : numCyc τ = 1 := (hret_cases τ).elim
          (fun ⟨ht, _, _⟩ => absurd (congrArg (fun p : Perm S => (p ⟨a, haS⟩).1) ht) (by simp [τ, hne.symm]))
          (fun ⟨_, hc, _⟩ => hc)
        have h12 : numCyc (1 : Perm S) = 2 := (hret_cases 1).elim
          (fun ⟨_, hc, _⟩ => hc)
          (fun ⟨ht, _, _⟩ => absurd (congrArg (fun p : Perm S => (p ⟨a, haS⟩).1) ht) (by simp [τ, hne]))
        rw [h1, one_mul, hτ2, h12] at hn
        rw [ite_eq_right (fun h => hns (hsc_iff.mp h))]
        omega
      · have h12 : numCyc (1 : Perm S) = 2 := (hret_cases 1).elim
          (fun ⟨_, hc, _⟩ => hc)
          (fun ⟨ht, _, _⟩ => absurd (congrArg (fun p : Perm S => (p ⟨a, haS⟩).1) ht) (by simp [τ, hne]))
        have hτ2 : numCyc τ = 1 := (hret_cases τ).elim
          (fun ⟨ht, _, _⟩ => absurd (congrArg (fun p : Perm S => (p ⟨a, haS⟩).1) ht) (by simp [τ, hne.symm]))
          (fun ⟨_, hc, _⟩ => hc)
        have hττ : τ * τ = 1 := by ext ⟨z, hz⟩; simp [τ]
        rw [h2, hττ, h12, hτ2] at hn
        rw [ite_eq_left (hsc_iff.mpr hs)]
        omega
    have hd := hdiff σ x y hxy
    by_cases hs : σ.SameCycle x y
    · rw [ite_eq_left hs] at hd ⊢
      have heq : numCyc (σ * Equiv.swap x y) = numCyc σ + 1 := by omega
      rw [heq, pow_succ]
    · rw [ite_eq_right hs] at hd ⊢
      have hpos : 1 ≤ numCyc σ := by
        unfold numCyc; exact Finset.card_pos.mpr ⟨cycSet σ x, mem_image_of_mem _ (mem_univ x)⟩
      have heq : numCyc (σ * Equiv.swap x y) = numCyc σ - 1 := by omega
      rw [heq, show (2 : ℝ) ^ numCyc σ = (2 : ℝ) ^ (numCyc σ - 1) * 2 by
        rw [← pow_succ, Nat.sub_add_cancel hpos]]
      ring

lemma Lsq_trace_permMat {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    Matrix.trace (permMat σ * Lsq X) =
    (2 : ℝ) ^ numCyc σ * ((3 / 4 : ℝ) * ∑ x : X, ((cycSet σ x).card : ℝ)) := by
  rw [Lsq_eq_casimir, mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, mul_one,
    Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum]
  simp_rw [Finset.mul_sum, Matrix.trace_sum, trace_permMat_swap_mul]
  rw [trace_permMat_eq]
  simp_rw [← Finset.mul_sum]
  have hsum : ∑ x : X, ∑ y : X,
      (if x = y then (1 : ℝ) else if σ.SameCycle x y then (2 : ℝ) else 1 / 2) =
      (Fintype.card X : ℝ) ^ 2 / 2 - (Fintype.card X : ℝ) +
      (3 / 2 : ℝ) * ∑ x : X, ((cycSet σ x).card : ℝ) := by
    have hpt : ∀ x y : X,
        (if x = y then (1 : ℝ) else if σ.SameCycle x y then (2 : ℝ) else 1 / 2) =
        1 / 2 + (3 / 2 : ℝ) * (if σ.SameCycle x y then 1 else 0) -
        (if x = y then 1 else 0) := by
      intro x y
      by_cases h : x = y
      · subst h; simp [SameCycle.rfl]; norm_num
      · simp only [h, ite_false, sub_zero]; split_ifs <;> norm_num
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ _x : X, ∑ _y : X, (1 / 2 : ℝ) = (Fintype.card X : ℝ) ^ 2 / 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ x : X, ∑ y : X, (if σ.SameCycle x y then (1 : ℝ) else 0) =
        ∑ x : X, ((cycSet σ x).card : ℝ) :=
      Finset.sum_congr rfl fun x _ => by rw [Finset.sum_boole]; rfl
    have h3 : ∑ x : X, ∑ y : X, (if x = y then (1 : ℝ) else 0) = (Fintype.card X : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, h3]; ring
  rw [hsum, smul_eq_mul, smul_eq_mul]
  ring

end SU2

section HighestWeight

variable {B : Type*} [Fintype B] [DecidableEq B]

private lemma dp_conj_mv {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (U : Matrix m₁ m₂ ℝ) (D : Matrix m₂ m₂ ℝ) (v : m₁ → ℝ) :
    dotProduct v ((U * D * Uᵀ).mulVec v) = dotProduct (Uᵀ.mulVec v) (D.mulVec (Uᵀ.mulVec v)) := by
  have hvt : v ᵥ* U = Uᵀ.mulVec v := by
    funext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [Matrix.mul_assoc U, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvt,
    ← Matrix.mulVec_mulVec]

private lemma eb_dp_self {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (j : m) :
    dotProduct (hA.eigenvectorBasis j : m → ℝ) (hA.eigenvectorBasis j : m → ℝ) = 1 := by
  have hnorm : ‖hA.eigenvectorBasis j‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.orthonormal.1 j]; norm_num
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hnorm
  rw [dotProduct]
  have hsq : ∑ x : m, (hA.eigenvectorBasis j x) ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, sq_abs] using hnorm
  simpa [sq] using hsq

private lemma dp_Lm_self (u : (B → Bool) → ℝ) :
    dotProduct ((Lm B).mulVec u) ((Lm B).mulVec u) = dotProduct u ((Lp B * Lm B).mulVec u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Lm, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => by ring

private lemma dp_pos_of_ne {m : Type*} [Fintype m] {v : m → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  rw [dotProduct]
  calc (0 : ℝ) < v i * v i := mul_self_pos.mpr hi
    _ ≤ ∑ j : m, v j * v j := Finset.single_le_sum (fun j _ => mul_self_nonneg _) (mem_univ i)

/-- Weight projection onto `2 * magZ w = m`. -/
def wtProj (B : Type*) [Fintype B] [DecidableEq B] (m : ℤ) : Matrix (B → Bool) (B → Bool) ℝ :=
  Matrix.diagonal fun w : B → Bool => if 2 * magZ w = (m : ℝ) then 1 else 0

lemma wtProj_symm (m : ℤ) : (wtProj B m)ᵀ = wtProj B m := Matrix.diagonal_transpose _

lemma wtProj_isHermitian (m : ℤ) : (wtProj B m).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, wtProj_symm]

lemma wtProj_mul_self (m : ℤ) : wtProj B m * wtProj B m = wtProj B m := by
  unfold wtProj; rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext w; split_ifs <;> norm_num

lemma wtProj_mul_ne {m₁ m₂ : ℤ} (h : m₁ ≠ m₂) : wtProj B m₁ * wtProj B m₂ = 0 := by
  unfold wtProj; rw [Matrix.diagonal_mul_diagonal]
  ext w v; simp only [Matrix.diagonal_apply, Matrix.zero_apply]
  split_ifs with h1 h2 h3
  · exfalso; exact h (by exact_mod_cast (h2.symm.trans h3))
  · ring
  · ring
  · ring
  · rfl

lemma wtProj_sum : ∑ m ∈ Finset.Icc (-(Fintype.card B : ℤ)) (Fintype.card B : ℤ), wtProj B m = 1 := by
  ext w v
  simp only [Matrix.sum_apply, wtProj, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : w = v
  · subst h; simp only [ite_true]
    set k : ℤ := 2 * (univ.filter fun x : B => w x = true).card - Fintype.card B
    have hk_eq : 2 * magZ w = (k : ℝ) := by
      have := two_magZ_eq_int w
      rw [this]
    have hk_mem : k ∈ Finset.Icc (-(Fintype.card B : ℤ)) (Fintype.card B : ℤ) := by
      have hle : (univ.filter fun x : B => w x = true).card ≤ Fintype.card B := by
        simpa [card_univ] using Finset.card_le_univ (univ.filter fun x : B => w x = true)
      rw [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single k]
    · simp [hk_eq]
    · intro m _ hne; exact ite_eq_right fun hm => hne (by exact_mod_cast (hm.symm.trans hk_eq))
    · intro hn; exact (hn hk_mem).elim
  · simp [h]

lemma wtProj_comm_Lsq (m : ℤ) : wtProj B m * Lsq B = Lsq B * wtProj B m := by
  have h : ∀ w v : B → Bool, Lsq B w v ≠ 0 → magZ w = magZ v := by
    intro w v hne
    by_contra hnm
    have := congrFun (congrFun (Lsq_comm_Lz (B := B)) w) v
    simp only [magMat, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    have : Lsq B w v * (magZ v - magZ w) = 0 := by linarith
    exact hne ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm hnm)))
  ext w v
  simp only [wtProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : Lsq B w v = 0
  · simp [h0]
  · rw [h w v h0]; ring

lemma wtProj_comm_of_comm_magMat {M : Matrix (B → Bool) (B → Bool) ℝ}
    (hcomm : M * magMat = magMat * M) (m : ℤ) : wtProj B m * M = M * wtProj B m := by
  have h : ∀ w v : B → Bool, M w v ≠ 0 → magZ w = magZ v := by
    intro w v hne
    by_contra hnm
    have := congrFun (congrFun hcomm w) v
    simp only [magMat, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    have : M w v * (magZ v - magZ w) = 0 := by linarith
    exact hne ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm hnm)))
  ext w v
  simp only [wtProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : M w v = 0
  · simp [h0]
  · rw [h w v h0]; ring

lemma Lp_wtProj (m : ℤ) : Lp B * wtProj B m = wtProj B (m + 2) * Lp B := by
  ext w v
  simp only [wtProj, Matrix.mul_diagonal, Matrix.diagonal_mul, Lp_eq_ite]
  split_ifs with h1 h2 h3
  · rfl
  · obtain ⟨x, hx1, rfl⟩ := h1; exfalso; apply h3; push_cast; linarith [magZ_spinFlip_false hx1]
  · obtain ⟨x, hx1, rfl⟩ := h1; exfalso; apply h2; push_cast at *; linarith [magZ_spinFlip_false hx1]
  all_goals ring

lemma Lm_wtProj (m : ℤ) : Lm B * wtProj B m = wtProj B (m - 2) * Lm B := by
  have h := congrArg Matrix.transpose (Lp_wtProj (B := B) (m - 2))
  simp only [transpose_mul, wtProj_symm, show m - 2 + 2 = m by omega] at h
  exact h.symm

lemma magMat_mul_wtProj (m : ℤ) :
    magMat * wtProj B m = ((m : ℝ) / 2) • wtProj B m := by
  ext w v
  simp only [magMat, wtProj, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  split_ifs with h1 h2 <;> linarith

/-- Joint highest-weight characterization of eigenvalues of `Lsq B`. -/
lemma Lsq_joint_highest_weight (lam : ℝ) (m₀ : ℤ) (u₀ : (B → Bool) → ℝ) (hu₀ : u₀ ≠ 0)
    (hL : (Lsq B).mulVec u₀ = lam • u₀) (hwt : (wtProj B m₀).mulVec u₀ = u₀) :
    ∃ k : ℕ, k ≤ Fintype.card B ∧ lam = (k : ℝ) * (k + 2) / 4 ∧
      ∃ t : ℕ, m₀ + 2 * (t : ℤ) = (k : ℤ) := by
  have hstep_L : ∀ t : ℕ, (Lsq B).mulVec ((Lp B ^ t).mulVec u₀) = lam • (Lp B ^ t).mulVec u₀ := by
    intro t; induction t with
    | zero => simpa using hL
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        show (Lsq B * Lp B) = Lp B * Lsq B from Lsq_comm_Lp,
        ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
  have hstep_wt : ∀ t : ℕ,
      (wtProj B (m₀ + 2 * (t : ℤ))).mulVec ((Lp B ^ t).mulVec u₀) = (Lp B ^ t).mulVec u₀ := by
    intro t; induction t with
    | zero => simpa using hwt
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        show m₀ + 2 * ((t + 1 : ℕ) : ℤ) = (m₀ + 2 * (t : ℤ)) + 2 by push_cast; ring,
        ← Lp_wtProj (m₀ + 2 * (t : ℤ)), ← Matrix.mulVec_mulVec, ih]
  have hbound : ∀ t : ℕ, (Lp B ^ t).mulVec u₀ ≠ 0 → m₀ + 2 * (t : ℤ) ≤ Fintype.card B := by
    intro t hne
    obtain ⟨w, hw⟩ : ∃ w, (Lp B ^ t).mulVec u₀ w ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have h1 := congrFun (hstep_wt t) w
    simp only [wtProj, Matrix.mulVec_diagonal] at h1
    by_cases he : 2 * magZ w = ((m₀ + 2 * (t : ℤ) : ℤ) : ℝ)
    · have hk := two_magZ_eq_int w
      have hle : (univ.filter fun x : B => w x = true).card ≤ Fintype.card B := by
        simpa [card_univ] using Finset.card_le_univ (univ.filter fun x : B => w x = true)
      have hcast : ((m₀ + 2 * (t : ℤ) : ℤ) : ℝ) =
          (((2 * (univ.filter fun x : B => w x = true).card : ℤ) - (Fintype.card B : ℤ) : ℤ) : ℝ) := by
        linarith
      have hint : m₀ + 2 * (t : ℤ) =
          2 * (univ.filter fun x : B => w x = true).card - Fintype.card B := by
        exact_mod_cast hcast
      omega
    · rw [ite_eq_right he, zero_mul] at h1; exact (hw h1.symm).elim
  have hzero_big : ∃ t : ℕ, (Lp B ^ (t + 1)).mulVec u₀ = 0 := by
    refine ⟨(Fintype.card B + 1) + m₀.natAbs, ?_⟩
    by_contra hne
    have := hbound _ hne
    omega
  have hzero_s : ∃ s : ℕ, (Lp B ^ s).mulVec u₀ = 0 := by
    obtain ⟨t, ht⟩ := hzero_big; exact ⟨t + 1, ht⟩
  have hS_pos : 0 < Nat.find hzero_s := by
    by_contra h0; push Not at h0
    have hS0 : Nat.find hzero_s = 0 := by omega
    have hsp := Nat.find_spec hzero_s
    rw [hS0, pow_zero, Matrix.one_mulVec] at hsp
    exact hu₀ hsp
  set t := Nat.find hzero_s - 1
  set u := (Lp B ^ t).mulVec u₀
  have hu_ne : u ≠ 0 := by
    intro hz; exact Nat.find_min hzero_s (show t < Nat.find hzero_s by omega) hz
  have hLp_u : (Lp B).mulVec u = 0 := by
    have hsp := Nat.find_spec hzero_s
    rw [show Nat.find hzero_s = t + 1 by omega, pow_succ', ← Matrix.mulVec_mulVec] at hsp
    exact hsp
  have hwt_u : (wtProj B (m₀ + 2 * (t : ℤ))).mulVec u = u := hstep_wt t
  have hL_u : (Lsq B).mulVec u = lam • u := hstep_L t
  have hLz_u : (magMat).mulVec u = (((m₀ + 2 * (t : ℤ) : ℤ) : ℝ) / 2) • u := by
    rw [← hwt_u, Matrix.mulVec_mulVec, magMat_mul_wtProj, Matrix.smul_mulVec]
  have hnn_Lm : 0 ≤ ((m₀ + 2 * (t : ℤ) : ℤ) : ℝ) * dotProduct u u := by
    have h1 : 0 ≤ dotProduct ((Lm B).mulVec u) ((Lm B).mulVec u) :=
      Finset.sum_nonneg fun w _ => mul_self_nonneg _
    rw [dp_Lm_self, show Lp B * Lm B = Lm B * Lp B + (2 : ℝ) • magMat from eq_add_of_sub_eq' Lp_Lm_comm,
      Matrix.add_mulVec, show (Lm B * Lp B).mulVec u = (Lm B).mulVec ((Lp B).mulVec u) from
        (Matrix.mulVec_mulVec u (Lm B) (Lp B)).symm, hLp_u, Matrix.mulVec_zero, zero_add,
      Matrix.smul_mulVec, hLz_u, smul_smul, dotProduct_smul, smul_eq_mul] at h1
    linarith
  have hdp_pos : 0 < dotProduct u u := dp_pos_of_ne hu_ne
  have hm_nn : 0 ≤ m₀ + 2 * (t : ℤ) := by
    have : (0 : ℝ) ≤ ((m₀ + 2 * (t : ℤ) : ℤ) : ℝ) := by nlinarith
    exact_mod_cast this
  have hm_le : m₀ + 2 * (t : ℤ) ≤ Fintype.card B := hbound t hu_ne
  set k : ℕ := (m₀ + 2 * (t : ℤ)).toNat
  have hk_eq : (k : ℤ) = m₀ + 2 * (t : ℤ) := Int.toNat_of_nonneg hm_nn
  have hlam_eq : lam = (k : ℝ) * (k + 2) / 4 := by
    have h1 : dotProduct u ((Lsq B).mulVec u) = lam * dotProduct u u := by
      rw [hL_u, dotProduct_smul, smul_eq_mul]
    have h2 : dotProduct u ((Lsq B).mulVec u) =
        (((k : ℝ) / 2) * ((k : ℝ) / 2) + (k : ℝ) / 2) * dotProduct u u := by
      have hkR : (((m₀ + 2 * (t : ℤ) : ℤ) : ℝ) / 2) = (k : ℝ) / 2 := by
        rw [← hk_eq]; push_cast; ring
      simp only [Lsq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hLp_u, Matrix.mulVec_zero,
        zero_add, hLz_u, hkR, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    nlinarith
  exact ⟨k, by omega, hlam_eq, t, hk_eq.symm⟩

lemma Lsq_eigenvalue_form (i : B → Bool) :
    ∃ k : Fin (Fintype.card B + 1),
      (Lsq_isHermitian (B := B)).eigenvalues i = (k.val : ℝ) * (k.val + 2) / 4 := by
  set hL := Lsq_isHermitian (B := B)
  set v : (B → Bool) → ℝ := ⇑(hL.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := by
    intro h0; have := eb_dp_self hL i
    change dotProduct v v = 1 at this
    rw [h0, dotProduct_zero] at this; norm_num at this
  have hsum : ∑ m ∈ Finset.Icc (-(Fintype.card B : ℤ)) (Fintype.card B : ℤ),
      (wtProj B m).mulVec v = v := by
    rw [← Matrix.sum_mulVec, wtProj_sum, Matrix.one_mulVec]
  obtain ⟨m₀, -, hm₀⟩ : ∃ m ∈ Finset.Icc (-(Fintype.card B : ℤ)) (Fintype.card B : ℤ),
      (wtProj B m).mulVec v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_ne (by rw [← hsum]; exact Finset.sum_eq_zero hall)
  have hLu : (Lsq B).mulVec ((wtProj B m₀).mulVec v) =
      hL.eigenvalues i • (wtProj B m₀).mulVec v := by
    rw [Matrix.mulVec_mulVec, ← wtProj_comm_Lsq, ← Matrix.mulVec_mulVec,
      hL.mulVec_eigenvectorBasis i, Matrix.mulVec_smul]
  have hwu : (wtProj B m₀).mulVec ((wtProj B m₀).mulVec v) = (wtProj B m₀).mulVec v := by
    rw [Matrix.mulVec_mulVec, wtProj_mul_self]
  obtain ⟨k, hkle, hlam, _, _⟩ := Lsq_joint_highest_weight _ m₀ _ hm₀ hLu hwu
  exact ⟨⟨k, by omega⟩, hlam⟩

/-- Spectral projection onto the total-spin sector `L^2 = k(k+2)/4`. -/
def spinQ (B : Type*) [Fintype B] [DecidableEq B] (k : Fin (Fintype.card B + 1)) :
    Matrix (B → Bool) (B → Bool) ℝ :=
  matFun (Lsq B) (Lsq_isHermitian (B := B))
    (fun x => if |x - (k.val : ℝ) * (k.val + 2) / 4| < 1 / 4 then 1 else 0)

lemma spinQ_isHermitian (k : Fin (Fintype.card B + 1)) : (spinQ B k).IsHermitian :=
  matFun_symm _ _ _

lemma spinQ_mul_self (k : Fin (Fintype.card B + 1)) : spinQ B k * spinQ B k = spinQ B k := by
  unfold spinQ; rw [matFun_mul]; congr 1; funext x; split_ifs <;> norm_num

lemma spinQ_mul_ne {k₁ k₂ : Fin (Fintype.card B + 1)} (h : k₁ ≠ k₂) :
    spinQ B k₁ * spinQ B k₂ = 0 := by
  unfold spinQ; rw [matFun_mul]
  have h0 : ∀ x : ℝ, (if |x - (k₁.val : ℝ) * (k₁.val + 2) / 4| < 1 / 4 then (1 : ℝ) else 0) *
      (if |x - (k₂.val : ℝ) * (k₂.val + 2) / 4| < 1 / 4 then 1 else 0) = 0 := by
    intro x; split_ifs with h1 h2
    · exfalso
      have hd : (3 / 4 : ℝ) ≤ |(k₁.val : ℝ) * (k₁.val + 2) / 4 - (k₂.val : ℝ) * (k₂.val + 2) / 4| := by
        have hne : k₁.val ≠ k₂.val := Fin.val_ne_of_ne h
        have hfac : (k₁.val : ℝ) * (k₁.val + 2) - (k₂.val : ℝ) * (k₂.val + 2) =
            ((k₁.val : ℝ) - k₂.val) * ((k₁.val : ℝ) + k₂.val + 2) := by ring
        rw [show (k₁.val : ℝ) * (k₁.val + 2) / 4 - (k₂.val : ℝ) * (k₂.val + 2) / 4 =
            ((k₁.val : ℝ) - k₂.val) * ((k₁.val : ℝ) + k₂.val + 2) / 4 by linarith,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (k₁.val : ℝ) + k₂.val + 2)]
        have h1' : (1 : ℝ) ≤ |(k₁.val : ℝ) - k₂.val| := by
          rcases lt_or_gt_of_ne hne with hl | hg
          · have hlt' : (k₁.val : ℝ) < k₂.val := by exact_mod_cast hl
            rw [abs_of_neg (sub_neg.mpr hlt')]
            have : (k₁.val : ℝ) + 1 ≤ k₂.val := by exact_mod_cast hl
            linarith
          · have hgt' : (k₂.val : ℝ) < k₁.val := by exact_mod_cast hg
            rw [abs_of_pos (sub_pos.mpr hgt')]
            have : (k₂.val : ℝ) + 1 ≤ k₁.val := by exact_mod_cast hg
            linarith
        have h2' : (3 : ℝ) ≤ (k₁.val : ℝ) + k₂.val + 2 := by
          have : 1 ≤ k₁.val + k₂.val := by omega
          exact_mod_cast (show 3 ≤ k₁.val + k₂.val + 2 by omega)
        nlinarith
      have htri := abs_add_le ((k₁.val : ℝ) * (k₁.val + 2) / 4 - x)
        (x - (k₂.val : ℝ) * (k₂.val + 2) / 4)
      rw [show ((k₁.val : ℝ) * (k₁.val + 2) / 4 - x) + (x - (k₂.val : ℝ) * (k₂.val + 2) / 4) =
          (k₁.val : ℝ) * (k₁.val + 2) / 4 - (k₂.val : ℝ) * (k₂.val + 2) / 4 by ring,
        abs_sub_comm ((k₁.val : ℝ) * (k₁.val + 2) / 4) x] at htri
      linarith
    · ring
    · ring
    · ring
  calc matFun (Lsq B) (Lsq_isHermitian (B := B)) _
      = matFun (Lsq B) (Lsq_isHermitian (B := B)) (fun _ => 0) := congrArg _ (funext h0)
    _ = 0 := by rw [matFun_const, zero_smul]

lemma spinQ_sum : ∑ k : Fin (Fintype.card B + 1), spinQ B k = 1 := by
  unfold spinQ
  have hsum : ∀ s : Finset (Fin (Fintype.card B + 1)),
      ∑ k ∈ s, matFun (Lsq B) (Lsq_isHermitian (B := B))
        (fun x => if |x - (k.val : ℝ) * (k.val + 2) / 4| < 1 / 4 then 1 else 0) =
      matFun (Lsq B) (Lsq_isHermitian (B := B))
        (fun x => ∑ k ∈ s, if |x - (k.val : ℝ) * (k.val + 2) / 4| < 1 / 4 then 1 else 0) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [matFun_const]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, matFun_add]
      congr 1; funext x; rw [Finset.sum_insert ha]
  rw [hsum, matFun_apply_eq]
  have hdiag : Matrix.diagonal (fun i : B → Bool =>
      ∑ k : Fin (Fintype.card B + 1),
        if |(Lsq_isHermitian (B := B)).eigenvalues i - (k.val : ℝ) * (k.val + 2) / 4| < 1 / 4
        then (1 : ℝ) else 0) = 1 := by
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp only [ite_true]
      obtain ⟨k₀, hk₀⟩ := Lsq_eigenvalue_form (B := B) i
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne; refine ite_eq_right fun hlt => ?_
        rw [hk₀] at hlt
        have hne' : k₀.val ≠ k.val := Fin.val_ne_of_ne hne.symm
        have h1 : (1 : ℝ) ≤ |(k₀.val : ℝ) - k.val| := by
          rcases lt_or_gt_of_ne hne' with hl | hg
          · have hlt' : (k₀.val : ℝ) < k.val := by exact_mod_cast hl
            rw [abs_of_neg (sub_neg.mpr hlt')]
            have : (k₀.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hl
            linarith
          · have hgt' : (k.val : ℝ) < k₀.val := by exact_mod_cast hg
            rw [abs_of_pos (sub_pos.mpr hgt')]
            have : (k.val : ℝ) + 1 ≤ k₀.val := by exact_mod_cast hg
            linarith
        have h2 : (3 : ℝ) ≤ (k₀.val : ℝ) + k.val + 2 := by
          exact_mod_cast (show 3 ≤ k₀.val + k.val + 2 by omega)
        have hfac : |(k₀.val : ℝ) * (k₀.val + 2) / 4 - (k.val : ℝ) * (k.val + 2) / 4| =
            |(k₀.val : ℝ) - k.val| * ((k₀.val : ℝ) + k.val + 2) / 4 := by
          rw [show (k₀.val : ℝ) * (k₀.val + 2) / 4 - (k.val : ℝ) * (k.val + 2) / 4 =
              ((k₀.val : ℝ) - k.val) * ((k₀.val : ℝ) + k.val + 2) / 4 by ring,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < (k₀.val : ℝ) + k.val + 2)]
        nlinarith
      · intro hn; exact (hn (mem_univ k₀)).elim
    · simp [h]
  rw [hdiag, mul_one, unitary_mul_transpose]

lemma Lsq_mul_spinQ (k : Fin (Fintype.card B + 1)) :
    Lsq B * spinQ B k = ((k.val : ℝ) * (k.val + 2) / 4) • spinQ B k := by
  have h1 : Lsq B = matFun (Lsq B) (Lsq_isHermitian (B := B)) id := (matFun_id _ _).symm
  conv_lhs => rw [h1]
  unfold spinQ; rw [matFun_mul, matFun_smul, matFun_apply_eq, matFun_apply_eq]
  refine congrArg (fun M => _ * M * _) (congrArg Matrix.diagonal (funext fun i => ?_))
  obtain ⟨k₀, hk₀⟩ := Lsq_eigenvalue_form (B := B) i
  dsimp only [id]
  rw [hk₀]
  by_cases h : k₀ = k
  · subst h; simp
  · have hne : k₀.val ≠ k.val := Fin.val_ne_of_ne h
    have hgt : ¬ |(k₀.val : ℝ) * (k₀.val + 2) / 4 - (k.val : ℝ) * (k.val + 2) / 4| < 1 / 4 := by
      have h1' : (1 : ℝ) ≤ |(k₀.val : ℝ) - k.val| := by
        rcases lt_or_gt_of_ne hne with hl | hg
        · have hlt' : (k₀.val : ℝ) < k.val := by exact_mod_cast hl
          rw [abs_of_neg (sub_neg.mpr hlt')]
          have : (k₀.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hl
          linarith
        · have hgt' : (k.val : ℝ) < k₀.val := by exact_mod_cast hg
          rw [abs_of_pos (sub_pos.mpr hgt')]
          have : (k.val : ℝ) + 1 ≤ k₀.val := by exact_mod_cast hg
          linarith
      have h2' : (3 : ℝ) ≤ (k₀.val : ℝ) + k.val + 2 := by
        exact_mod_cast (show 3 ≤ k₀.val + k.val + 2 by omega)
      have hfac : |(k₀.val : ℝ) * (k₀.val + 2) / 4 - (k.val : ℝ) * (k.val + 2) / 4| =
          |(k₀.val : ℝ) - k.val| * ((k₀.val : ℝ) + k.val + 2) / 4 := by
        rw [show (k₀.val : ℝ) * (k₀.val + 2) / 4 - (k.val : ℝ) * (k.val + 2) / 4 =
            ((k₀.val : ℝ) - k.val) * ((k₀.val : ℝ) + k.val + 2) / 4 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (k₀.val : ℝ) + k.val + 2)]
      nlinarith
    have hgt' : ¬ |(k₀.val : ℝ) * (k₀.val + 2) / 4 - (k.val : ℝ) * (k.val + 2) / 4| < 1 / 4 := hgt
    rw [ite_eq_right hgt']; simp

lemma spinQ_comm_of_comm_Lsq {M : Matrix (B → Bool) (B → Bool) ℝ}
    (h : Lsq B * M = M * Lsq B) (k : Fin (Fintype.card B + 1)) :
    spinQ B k * M = M * spinQ B k := matFun_comm _ _ _ h _

/-- Joint projection `P_{k, s} = Q_k Π_{k - 2s}`. -/
def spinP (B : Type*) [Fintype B] [DecidableEq B]
    (k : Fin (Fintype.card B + 1)) (s : Fin (k.val + 1)) : Matrix (B → Bool) (B → Bool) ℝ :=
  spinQ B k * wtProj B ((k.val : ℤ) - 2 * (s.val : ℤ))

lemma spinP_isHermitian (k : Fin (Fintype.card B + 1)) (s : Fin (k.val + 1)) :
    (spinP B k s).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  unfold spinP
  have hQ : (spinQ B k)ᵀ = spinQ B k := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using spinQ_isHermitian (B := B) k
  rw [transpose_mul, wtProj_symm, hQ, ← spinQ_comm_of_comm_Lsq (wtProj_comm_Lsq _).symm]

lemma spinP_mul_self (k : Fin (Fintype.card B + 1)) (s : Fin (k.val + 1)) :
    spinP B k s * spinP B k s = spinP B k s := by
  unfold spinP
  set m : ℤ := (k.val : ℤ) - 2 * (s.val : ℤ)
  calc spinQ B k * wtProj B m * (spinQ B k * wtProj B m)
      = spinQ B k * (wtProj B m * spinQ B k) * wtProj B m := by simp only [Matrix.mul_assoc]
    _ = (spinQ B k * spinQ B k) * (wtProj B m * wtProj B m) := by
        rw [← spinQ_comm_of_comm_Lsq (wtProj_comm_Lsq m).symm]; simp only [Matrix.mul_assoc]
    _ = spinQ B k * wtProj B m := by rw [spinQ_mul_self, wtProj_mul_self]

lemma spinP_mul_ne {k₁ k₂ : Fin (Fintype.card B + 1)} {s₁ : Fin (k₁.val + 1)} {s₂ : Fin (k₂.val + 1)}
    (h : k₁ ≠ k₂ ∨ (k₁ = k₂ ∧ s₁.val ≠ s₂.val)) :
    spinP B k₁ s₁ * spinP B k₂ s₂ = 0 := by
  unfold spinP
  set m₁ : ℤ := (k₁.val : ℤ) - 2 * (s₁.val : ℤ)
  set m₂ : ℤ := (k₂.val : ℤ) - 2 * (s₂.val : ℤ)
  calc spinQ B k₁ * wtProj B m₁ * (spinQ B k₂ * wtProj B m₂)
      = (spinQ B k₁ * spinQ B k₂) * (wtProj B m₁ * wtProj B m₂) := by
        rw [Matrix.mul_assoc (spinQ B k₁), ← Matrix.mul_assoc (wtProj B m₁),
          ← spinQ_comm_of_comm_Lsq (wtProj_comm_Lsq m₁).symm]
        simp only [Matrix.mul_assoc]
    _ = 0 := by
        rcases h with hk | ⟨rfl, hs⟩
        · rw [spinQ_mul_ne hk, Matrix.zero_mul]
        · rw [wtProj_mul_ne (by dsimp [m₁, m₂]; omega), Matrix.mul_zero]

lemma spinQ_eq_sum_spinP (k : Fin (Fintype.card B + 1)) :
    ∑ s : Fin (k.val + 1), spinP B k s = spinQ B k := by
  have hvanish : ∀ m ∈ Finset.Icc (-(Fintype.card B : ℤ)) (Fintype.card B : ℤ),
      (¬ ∃ s : Fin (k.val + 1), m = (k.val : ℤ) - 2 * (s.val : ℤ)) →
      spinQ B k * wtProj B m = 0 := by
    intro m _ hno
    ext w v
    have hmul : (spinQ B k * wtProj B m).mulVec (Pi.single v 1) = 0 := by
      by_contra hne
      set u := (spinQ B k * wtProj B m).mulVec (Pi.single v 1)
      have hLu : (Lsq B).mulVec u = ((k.val : ℝ) * (k.val + 2) / 4) • u := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Lsq_mul_spinQ, Matrix.smul_mul,
          Matrix.smul_mulVec]
      have hwu : (wtProj B m).mulVec u = u := by
        rw [Matrix.mulVec_mulVec,
          show wtProj B m * (spinQ B k * wtProj B m) = spinQ B k * (wtProj B m * wtProj B m) by
            rw [← Matrix.mul_assoc, ← spinQ_comm_of_comm_Lsq (wtProj_comm_Lsq m).symm,
              Matrix.mul_assoc],
          wtProj_mul_self]
      obtain ⟨k', _, hlam', t, ht⟩ := Lsq_joint_highest_weight _ m u hne hLu hwu
      have hk_eq : k' = k.val := by
        by_contra hnk
        have : (k' : ℝ) * (k' + 2) = (k.val : ℝ) * (k.val + 2) := by linarith
        have : ((k' : ℝ) - k.val) * ((k' : ℝ) + k.val + 2) = 0 := by linarith
        have h1 : (k' : ℝ) = k.val := sub_eq_zero.mp
          ((mul_eq_zero.mp this).resolve_right (by positivity))
        exact hnk (by exact_mod_cast h1)
      have ht_le : t ≤ k.val := by
        have hdp_u : 0 < dotProduct u u := dp_pos_of_ne hne
        have hnn_Lm : 0 ≤ dotProduct ((Lm B).mulVec u) ((Lm B).mulVec u) :=
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have hLz_u : magMat.mulVec u = ((m : ℝ) / 2) • u := by
          rw [← hwu, Matrix.mulVec_mulVec, magMat_mul_wtProj, Matrix.smul_mulVec]
        rw [dp_Lm_self, show Lp B * Lm B = Lsq B - magMat * magMat + magMat by
          rw [Lsq_eq_alt]; abel] at hnn_Lm
        simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hLu, hLz_u,
          Matrix.mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn_Lm
        have hquad : 0 ≤ ((k.val : ℝ) * (k.val + 2) / 4 - (m : ℝ) * m / 4 + (m : ℝ) / 2) * dotProduct u u := by
          linarith
        have hm_ge : -(k.val : ℝ) ≤ (m : ℝ) := by
          have : 0 ≤ ((k.val : ℝ) + m) * ((k.val : ℝ) - m + 2) := by nlinarith
          have hm_le' : (m : ℝ) ≤ k.val := by exact_mod_cast (show m ≤ k.val by omega)
          nlinarith
        have hm_geZ : -(k.val : ℤ) ≤ m := by exact_mod_cast hm_ge
        change t ≤ k.val; omega
      exact hno ⟨⟨t, by omega⟩, by dsimp only; omega⟩
    have := congrFun hmul w
    simpa [Matrix.mulVec_single, Matrix.zero_apply] using this
  have htot : spinQ B k = ∑ m ∈ Finset.Icc (-(Fintype.card B : ℤ)) (Fintype.card B : ℤ),
      spinQ B k * wtProj B m := by
    rw [← Finset.mul_sum, wtProj_sum, mul_one]
  rw [htot]
  let f : Fin (k.val + 1) → ℤ := fun s => (k.val : ℤ) - 2 * (s.val : ℤ)
  have hf_inj : Function.Injective f := fun s₁ s₂ h => Fin.ext (by dsimp [f] at h; omega)
  have hf_mem : ∀ s : Fin (k.val + 1), f s ∈ Finset.Icc (-(Fintype.card B : ℤ)) (Fintype.card B : ℤ) :=
    fun s => by rw [Finset.mem_Icc]; have := s.isLt; have := k.isLt; dsimp [f]; omega
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Icc (-(Fintype.card B : ℤ)) (Fintype.card B : ℤ))
      (p := fun m => ∃ s : Fin (k.val + 1), m = f s)]
  have hzero : ∑ m ∈ (Finset.Icc (-(Fintype.card B : ℤ)) (Fintype.card B : ℤ)).filter
      (fun m => ¬ ∃ s : Fin (k.val + 1), m = f s), spinQ B k * wtProj B m = 0 :=
    Finset.sum_eq_zero fun m hm => hvanish m (mem_filter.mp hm).1 (mem_filter.mp hm).2
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (s : Fin (k.val + 1)) _ => f s)
    (fun s _ => mem_filter.mpr ⟨hf_mem s, s, rfl⟩)
    (fun _ _ _ _ h => hf_inj h)
    (fun m hm => let ⟨s, hs⟩ := (mem_filter.mp hm).2; ⟨s, mem_univ s, hs.symm⟩)
    (fun _ _ => rfl)

lemma spinP_sum : ∑ k : Fin (Fintype.card B + 1), ∑ s : Fin (k.val + 1), spinP B k s = 1 := by
  simp_rw [spinQ_eq_sum_spinP]; exact spinQ_sum

lemma spinP_comm_of_comm {M : Matrix (B → Bool) (B → Bool) ℝ}
    (h1 : M * magMat = magMat * M) (h2 : Lsq B * M = M * Lsq B)
    (k : Fin (Fintype.card B + 1)) (s : Fin (k.val + 1)) :
    spinP B k s * M = M * spinP B k s := by
  unfold spinP
  rw [Matrix.mul_assoc, wtProj_comm_of_comm_magMat h1, ← Matrix.mul_assoc,
    spinQ_comm_of_comm_Lsq h2, Matrix.mul_assoc]

lemma magMat_mul_spinP (k : Fin (Fintype.card B + 1)) (s : Fin (k.val + 1)) :
    magMat * spinP B k s = (((k.val : ℝ) - 2 * (s.val : ℝ)) / 2) • spinP B k s := by
  unfold spinP
  have hcomm : magMat * spinQ B k = spinQ B k * magMat :=
    (spinQ_comm_of_comm_Lsq Lsq_comm_Lz k).symm
  rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, magMat_mul_wtProj, Matrix.mul_smul]
  push_cast; rfl

lemma Lm_spinP (k : Fin (Fintype.card B + 1)) (s : Fin k.val) :
    Lm B * spinP B k ⟨s.val, by omega⟩ = spinP B k ⟨s.val + 1, by omega⟩ * Lm B := by
  unfold spinP
  rw [← Matrix.mul_assoc, ← spinQ_comm_of_comm_Lsq Lsq_comm_Lm k, Matrix.mul_assoc,
    Lm_wtProj, show (k.val : ℤ) - 2 * (s.val : ℤ) - 2 = (k.val : ℤ) - 2 * ((s.val + 1 : ℕ) : ℤ) by push_cast; ring,
    ← Matrix.mul_assoc]

lemma Lp_Lm_spinP (k : Fin (Fintype.card B + 1)) (s : Fin k.val) :
    Lp B * Lm B * spinP B k ⟨s.val, by omega⟩ =
    (((k.val - s.val : ℕ) : ℝ) * ((s.val + 1 : ℕ) : ℝ)) • spinP B k ⟨s.val, by omega⟩ := by
  rw [show Lp B * Lm B = Lsq B - magMat * magMat + magMat by rw [Lsq_eq_alt]; abel, add_mul, sub_mul]
  have h1 : Lsq B * spinP B k ⟨s.val, by omega⟩ =
      ((k.val : ℝ) * (k.val + 2) / 4) • spinP B k ⟨s.val, by omega⟩ := by
    unfold spinP; rw [← Matrix.mul_assoc, Lsq_mul_spinQ, Matrix.smul_mul]
  have h2 := magMat_mul_spinP (B := B) k ⟨s.val, by omega⟩
  have h3 : (magMat * magMat) * spinP B k ⟨s.val, by omega⟩ =
      ((((k.val : ℝ) - 2 * s.val) / 2) * (((k.val : ℝ) - 2 * s.val) / 2)) •
        spinP B k ⟨s.val, by omega⟩ := by
    rw [Matrix.mul_assoc, h2, Matrix.mul_smul, h2, smul_smul]
  rw [h1, h3, h2]
  ext w v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hsub : ((k.val - s.val : ℕ) : ℝ) = (k.val : ℝ) - (s.val : ℝ) :=
    Nat.cast_sub (by omega)
  rw [hsub]; push_cast; ring

lemma Lm_Lp_spinP_succ (k : Fin (Fintype.card B + 1)) (s : Fin k.val) :
    Lm B * Lp B * spinP B k ⟨s.val + 1, by omega⟩ =
    (((k.val - s.val : ℕ) : ℝ) * ((s.val + 1 : ℕ) : ℝ)) • spinP B k ⟨s.val + 1, by omega⟩ := by
  rw [show Lm B * Lp B = Lsq B - magMat * magMat - magMat by unfold Lsq; abel,
    sub_mul, sub_mul]
  have h1 : Lsq B * spinP B k ⟨s.val + 1, by omega⟩ =
      ((k.val : ℝ) * (k.val + 2) / 4) • spinP B k ⟨s.val + 1, by omega⟩ := by
    unfold spinP; rw [← Matrix.mul_assoc, Lsq_mul_spinQ, Matrix.smul_mul]
  have h2 := magMat_mul_spinP (B := B) k ⟨s.val + 1, by omega⟩
  have h3 : (magMat * magMat) * spinP B k ⟨s.val + 1, by omega⟩ =
      ((((k.val : ℝ) - 2 * ((s.val + 1 : ℕ) : ℝ)) / 2) *
       (((k.val : ℝ) - 2 * ((s.val + 1 : ℕ) : ℝ)) / 2)) •
        spinP B k ⟨s.val + 1, by omega⟩ := by
    rw [Matrix.mul_assoc, h2, Matrix.mul_smul, h2, smul_smul]
  rw [h1, h3, h2]
  ext w v
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hsub : ((k.val - s.val : ℕ) : ℝ) = (k.val : ℝ) - (s.val : ℝ) :=
    Nat.cast_sub (by omega)
  rw [hsub]; push_cast; ring

def ladderCoeff (k s : ℕ) : ℝ :=
  ∏ t ∈ Finset.range s, ((k - t : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)

lemma ladderCoeff_pos {k s : ℕ} (hs : s ≤ k) : 0 < ladderCoeff k s :=
  Finset.prod_pos fun t ht => by
    have : t < s := Finset.mem_range.mp ht
    exact mul_pos (by exact_mod_cast (show 0 < k - t by omega)) (by positivity)

lemma ladder_iso (k : Fin (Fintype.card B + 1)) (s : Fin (k.val + 1)) :
    let U := (Real.sqrt (ladderCoeff k.val s.val))⁻¹ • ((Lm B) ^ s.val * spinP B k ⟨0, by omega⟩)
    Uᵀ * U = spinP B k ⟨0, by omega⟩ ∧ U * Uᵀ = spinP B k s := by
  have hP_sym : ∀ r : Fin (k.val + 1), (spinP B k r)ᵀ = spinP B k r := fun r => by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using spinP_isHermitian (B := B) k r
  have hLp_pow : ∀ r : ℕ, (hr : r ≤ k.val) →
      (Lp B) ^ r * (Lm B) ^ r * spinP B k ⟨0, by omega⟩ =
      ladderCoeff k.val r • spinP B k ⟨0, by omega⟩ := by
    intro r; induction r with
    | zero => intro _; simp [ladderCoeff]
    | succ r ih =>
      intro hr
      have hshift : (Lm B) ^ r * spinP B k ⟨0, by omega⟩ =
          spinP B k ⟨r, by omega⟩ * (Lm B) ^ r := by
        clear ih
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ', Matrix.mul_assoc, ihr (by omega), ← Matrix.mul_assoc,
            Lm_spinP k ⟨r, by omega⟩, Matrix.mul_assoc, ← pow_succ']
      calc (Lp B) ^ (r + 1) * (Lm B) ^ (r + 1) * spinP B k ⟨0, by omega⟩
          = (Lp B) ^ r * (Lp B * Lm B * ((Lm B) ^ r * spinP B k ⟨0, by omega⟩)) := by
              rw [pow_succ (Lp B), pow_succ' (Lm B)]; simp only [Matrix.mul_assoc]
        _ = (Lp B) ^ r * ((Lp B * Lm B * spinP B k ⟨r, by omega⟩) * (Lm B) ^ r) := by
              rw [hshift]; simp only [Matrix.mul_assoc]
        _ = (((k.val - r : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) •
              ((Lp B) ^ r * (Lm B) ^ r * spinP B k ⟨0, by omega⟩) := by
              rw [Lp_Lm_spinP k ⟨r, by omega⟩, Matrix.smul_mul, Matrix.mul_smul,
                ← hshift]; simp only [Matrix.mul_assoc]
        _ = ladderCoeff k.val (r + 1) • spinP B k ⟨0, by omega⟩ := by
              rw [ih (by omega), smul_smul]; congr 1
              unfold ladderCoeff; rw [Finset.prod_range_succ]; ring
  have hLm_pow : ∀ r : ℕ, (hr : r ≤ k.val) →
      (Lm B) ^ r * (Lp B) ^ r * spinP B k ⟨r, by omega⟩ =
      ladderCoeff k.val r • spinP B k ⟨r, by omega⟩ := by
    intro r; induction r with
    | zero => intro _; simp [ladderCoeff]
    | succ r ih =>
      intro hr
      have hshift_p : Lp B * spinP B k ⟨r + 1, by omega⟩ =
          spinP B k ⟨r, by omega⟩ * Lp B := by
        have ht := congrArg Matrix.transpose (Lm_spinP (B := B) k ⟨r, by omega⟩)
        simp only [transpose_mul, hP_sym, Lm, transpose_transpose] at ht
        exact ht.symm
      have hshift_r : (Lp B) ^ r * spinP B k ⟨r, by omega⟩ =
          spinP B k ⟨0, by omega⟩ * (Lp B) ^ r := by
        clear ih hshift_p
        induction r with
        | zero => simp
        | succ r ihr =>
          have hsp : Lp B * spinP B k ⟨r + 1, by omega⟩ = spinP B k ⟨r, by omega⟩ * Lp B := by
            have ht := congrArg Matrix.transpose (Lm_spinP (B := B) k ⟨r, by omega⟩)
            simp only [transpose_mul, hP_sym, Lm, transpose_transpose] at ht
            exact ht.symm
          rw [pow_succ (Lp B), Matrix.mul_assoc, hsp, ← Matrix.mul_assoc,
            ihr (by omega), Matrix.mul_assoc, ← pow_succ]
      calc (Lm B) ^ (r + 1) * (Lp B) ^ (r + 1) * spinP B k ⟨r + 1, by omega⟩
          = Lm B * ((Lm B) ^ r * (Lp B) ^ r) * (Lp B * spinP B k ⟨r + 1, by omega⟩) := by
              rw [pow_succ' (Lm B), pow_succ (Lp B)]; simp only [Matrix.mul_assoc]
        _ = Lm B * ((Lm B) ^ r * (Lp B) ^ r * spinP B k ⟨r, by omega⟩) * Lp B := by
              rw [hshift_p]; simp only [Matrix.mul_assoc]
        _ = ladderCoeff k.val r • (Lm B * spinP B k ⟨r, by omega⟩ * Lp B) := by
              rw [ih (by omega), Matrix.mul_smul, Matrix.smul_mul]
        _ = ladderCoeff k.val r • (Lm B * Lp B * spinP B k ⟨r + 1, by omega⟩) := by
              rw [Matrix.mul_assoc (Lm B), ← hshift_p, ← Matrix.mul_assoc]
        _ = ladderCoeff k.val (r + 1) • spinP B k ⟨r + 1, by omega⟩ := by
              rw [Lm_Lp_spinP_succ k ⟨r, by omega⟩, smul_smul]; congr 1
              unfold ladderCoeff; rw [Finset.prod_range_succ]
  intro U
  have hcpos : 0 < ladderCoeff k.val s.val := ladderCoeff_pos (by omega)
  have hsq : (Real.sqrt (ladderCoeff k.val s.val))⁻¹ * (Real.sqrt (ladderCoeff k.val s.val))⁻¹ =
      (ladderCoeff k.val s.val)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hcpos.le]
  have hLmT : ∀ r : ℕ, ((Lm B) ^ r)ᵀ = (Lp B) ^ r := fun r => by
    rw [transpose_pow, show (Lm B)ᵀ = Lp B from transpose_transpose _]
  constructor
  · simp only [U, transpose_smul, transpose_mul, hP_sym, hLmT, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hsq]
    rw [show spinP B k ⟨0, by omega⟩ * (Lp B) ^ s.val * ((Lm B) ^ s.val * spinP B k ⟨0, by omega⟩) =
        spinP B k ⟨0, by omega⟩ * ((Lp B) ^ s.val * (Lm B) ^ s.val * spinP B k ⟨0, by omega⟩) by
          simp only [Matrix.mul_assoc]]
    rw [hLp_pow s.val (by omega), Matrix.mul_smul, spinP_mul_self, smul_smul,
      inv_mul_cancel₀ hcpos.ne', one_smul]
  · simp only [U, transpose_smul, transpose_mul, hP_sym, hLmT, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hsq]
    have hshift : (Lm B) ^ s.val * spinP B k ⟨0, by omega⟩ =
        spinP B k s * (Lm B) ^ s.val := by
      have : ∀ r : ℕ, (hr : r ≤ k.val) →
          (Lm B) ^ r * spinP B k ⟨0, by omega⟩ = spinP B k ⟨r, by omega⟩ * (Lm B) ^ r := by
        intro r; induction r with
        | zero => intro _; simp
        | succ r ihr =>
          intro hr
          rw [pow_succ', Matrix.mul_assoc, ihr (by omega), ← Matrix.mul_assoc,
            Lm_spinP k ⟨r, by omega⟩, Matrix.mul_assoc, ← pow_succ']
      exact this s.val (by omega)
    have htshift : spinP B k ⟨0, by omega⟩ * (Lp B) ^ s.val =
        (Lp B) ^ s.val * spinP B k s := by
      have ht := congrArg Matrix.transpose hshift
      simpa only [transpose_mul, hP_sym, hLmT] using ht
    rw [show (Lm B) ^ s.val * spinP B k ⟨0, by omega⟩ *
        (spinP B k ⟨0, by omega⟩ * (Lp B) ^ s.val) =
        spinP B k s * ((Lm B) ^ s.val * (Lp B) ^ s.val) * spinP B k s by
          calc (Lm B) ^ s.val * spinP B k ⟨0, by omega⟩ * (spinP B k ⟨0, by omega⟩ * (Lp B) ^ s.val)
              = ((Lm B) ^ s.val * spinP B k ⟨0, by omega⟩) *
                (spinP B k ⟨0, by omega⟩ * (Lp B) ^ s.val) := rfl
            _ = (spinP B k s * (Lm B) ^ s.val) * ((Lp B) ^ s.val * spinP B k s) := by
                rw [hshift, htshift]
            _ = spinP B k s * ((Lm B) ^ s.val * (Lp B) ^ s.val) * spinP B k s := by
                simp only [Matrix.mul_assoc]]
    rw [show spinP B k s * ((Lm B) ^ s.val * (Lp B) ^ s.val) * spinP B k s =
        spinP B k s * ((Lm B) ^ s.val * (Lp B) ^ s.val * spinP B k s) by
          simp only [Matrix.mul_assoc]]
    rw [hLm_pow s.val (by omega), Matrix.mul_smul, spinP_mul_self, smul_smul,
      inv_mul_cancel₀ hcpos.ne', one_smul]

end HighestWeight

end FerroODCM
end
