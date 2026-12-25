import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation
import Conjectures.CenterManuscripts.ModelProjectionSingleBranch.LinearSysK
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H07Centre

noncomputable section

namespace Conjectures.CenterManuscripts.ModelProjectionSingleBranch

open MvPolynomial IntermediateField Curve WithZero FunctionField
open Conjectures.CenterManuscripts.ModelProjectionEquation
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore

-- Part 1: Bivariate Taylor decomposition

lemma bivariate_taylor {L : Type*} [CommRing L] (p : MvPolynomial (Fin 2) L) (a0 a1 : L) :
    ∃ A B : MvPolynomial (Fin 2) L,
      p - MvPolynomial.C (MvPolynomial.aeval ![a0, a1] p) =
        A * (MvPolynomial.X 0 - MvPolynomial.C a0) +
        B * (MvPolynomial.X 1 - MvPolynomial.C a1) ∧
      MvPolynomial.aeval ![a0, a1] A = MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 0 p) ∧
      MvPolynomial.aeval ![a0, a1] B = MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, 0, by simp, by simp, by simp⟩
  | add p1 p2 ih1 ih2 =>
    rcases ih1 with ⟨A1, B1, h1, hA1, hB1⟩
    rcases ih2 with ⟨A2, B2, h2, hA2, hB2⟩
    refine ⟨A1 + A2, B1 + B2, ?_, ?_, ?_⟩
    · rw [map_add, map_add]
      linear_combination h1 + h2
    · simp [map_add, hA1, hA2]
    · simp [map_add, hB1, hB2]
  | mul_X p1 i ih =>
    rcases ih with ⟨A1, B1, h1, hA1, hB1⟩
    fin_cases i
    · dsimp only
      refine ⟨A1 * MvPolynomial.X 0 + MvPolynomial.C (MvPolynomial.aeval ![a0, a1] p1),
        B1 * MvPolynomial.X 0, ?_, ?_, ?_⟩
      · change p1 * MvPolynomial.X 0 - MvPolynomial.C (MvPolynomial.aeval ![a0, a1] (p1 * MvPolynomial.X 0)) = _
        have hm : p1 * MvPolynomial.X 0 - MvPolynomial.C (MvPolynomial.aeval ![a0, a1] (p1 * MvPolynomial.X 0)) =
            (p1 - MvPolynomial.C (MvPolynomial.aeval ![a0, a1] p1)) * MvPolynomial.X 0 +
            MvPolynomial.C (MvPolynomial.aeval ![a0, a1] p1) * (MvPolynomial.X 0 - MvPolynomial.C a0) := by
          simp only [map_mul, aeval_X, Matrix.cons_val_zero]
          ring
        rw [hm, h1]; ring
      · simp [map_add, map_mul, hA1, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]
        ring
      · change MvPolynomial.aeval ![a0, a1] (B1 * MvPolynomial.X 0) =
          MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 1 (p1 * MvPolynomial.X 0))
        rw [map_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hB1,
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero, mul_zero, add_zero]
    · dsimp only
      refine ⟨A1 * MvPolynomial.X 1,
        B1 * MvPolynomial.X 1 + MvPolynomial.C (MvPolynomial.aeval ![a0, a1] p1), ?_, ?_, ?_⟩
      · change p1 * MvPolynomial.X 1 - MvPolynomial.C (MvPolynomial.aeval ![a0, a1] (p1 * MvPolynomial.X 1)) = _
        have hm : p1 * MvPolynomial.X 1 - MvPolynomial.C (MvPolynomial.aeval ![a0, a1] (p1 * MvPolynomial.X 1)) =
            (p1 - MvPolynomial.C (MvPolynomial.aeval ![a0, a1] p1)) * MvPolynomial.X 1 +
            MvPolynomial.C (MvPolynomial.aeval ![a0, a1] p1) * (MvPolynomial.X 1 - MvPolynomial.C a1) := by
          simp only [map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
          ring
        rw [hm, h1]; ring
      · change MvPolynomial.aeval ![a0, a1] (A1 * MvPolynomial.X 1) =
          MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 0 (p1 * MvPolynomial.X 1))
        rw [map_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hA1,
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero, mul_zero, add_zero]
      · simp [map_add, map_mul, hB1, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]
        ring

lemma aeval_mem_fibre_two {L M : Type*} [Field L] [Field M] [Algebra L M]
    {P : Place L M} {x y : M} {a0 a1 : L}
    (hx : P ∈ fibre L x a0) (hy : P ∈ fibre L y a1) (p : MvPolynomial (Fin 2) L) :
    P ∈ fibre L (MvPolynomial.aeval ![x, y] p) (MvPolynomial.aeval ![a0, a1] p) := by
  have hP : ∀ i : Fin 2, P ∈ fibre L (![x, y] i) (![a0, a1] i) := by
    intro i; fin_cases i
    · exact hx
    · exact hy
  have h1 := P.aeval_mem_fibre hP p
  exact h1

lemma adjoin_pair_eq_range_aeval {L M : Type*} [Field L] [Field M] [Algebra L M]
    (x y : M) :
    (Algebra.adjoin L ({x, y} : Set M) : Set M) =
      Set.range (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) L → M) := by
  have hset : ({x, y} : Set M) = Set.range ![x, y] := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · left; rfl
      · right; rfl
  rw [hset, Algebra.adjoin_range_eq_range_aeval]
  rfl

lemma exists_div_of_adjoin_eq_top {L M : Type*} [Field L] [Field M] [Algebra L M]
    {x y : M} (htop : L⟮x, y⟯ = ⊤) (w : M) :
    ∃ f ∈ Algebra.adjoin L ({x, y} : Set M),
      ∃ g ∈ Algebra.adjoin L ({x, y} : Set M), g ≠ 0 ∧ w = f / g := by
  let B : Subalgebra L M := Algebra.adjoin L ({x, y} : Set M)
  let F : IntermediateField L M :=
    { toAddSubmonoid :=
        ⟨⟨{z : M | ∃ f ∈ B, ∃ g ∈ B, g ≠ 0 ∧ z = f / g}, by
            rintro _ _ ⟨f1, hf1, g1, hg1, hne1, rfl⟩ ⟨f2, hf2, g2, hg2, hne2, rfl⟩
            exact ⟨f1 * g2 + g1 * f2, B.add_mem (B.mul_mem hf1 hg2) (B.mul_mem hg1 hf2),
              g1 * g2, B.mul_mem hg1 hg2, mul_ne_zero hne1 hne2, div_add_div f1 f2 hne1 hne2⟩⟩,
          ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp⟩⟩
      mul_mem' := by
        rintro _ _ ⟨f1, hf1, g1, hg1, hne1, rfl⟩ ⟨f2, hf2, g2, hg2, hne2, rfl⟩
        exact ⟨f1 * f2, B.mul_mem hf1 hf2, g1 * g2, B.mul_mem hg1 hg2,
          mul_ne_zero hne1 hne2, div_mul_div_comm f1 g1 f2 g2⟩
      one_mem' := ⟨1, B.one_mem, 1, B.one_mem, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨f, hf, g, hg, hne, rfl⟩
        by_cases hf0 : f = 0
        · rw [hf0, zero_div, inv_zero]; exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp⟩
        · exact ⟨g, hg, f, hf, hf0, inv_div f g⟩
      algebraMap_mem' := fun a =>
        ⟨algebraMap L M a, B.algebraMap_mem a, 1, B.one_mem, one_ne_zero, by simp⟩ }
  have hle : L⟮x, y⟯ ≤ F := IntermediateField.adjoin_le_iff.mpr (by
    intro z hz; rcases hz with rfl | rfl
    · exact ⟨z, Algebra.subset_adjoin (Set.mem_insert z _), 1, B.one_mem, one_ne_zero, by simp⟩
    · exact ⟨z, Algebra.subset_adjoin (Set.mem_insert_of_mem x (Set.mem_singleton z)),
        1, B.one_mem, one_ne_zero, by simp⟩)
  rw [htop] at hle
  exact hle trivial

private lemma localAt_le_ring {L M : Type*} [Field L] [Field M] [Algebra L M]
    {P : Place L M} {B : Subalgebra L M} (hB : (B : Set M) ⊆ P.ring) :
    (localAt B P.ring : Set M) ⊆ P.ring := by
  rintro r ⟨g, hgB, hg1, hgrB⟩
  have h1 : P.1 (g * r) ≤ 1 := hB hgrB
  have h2 : P.1 g = 1 := P.1.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.mpr hg1
  have h3 : P.1 g * P.1 r ≤ 1 := by rwa [← map_mul]
  change P.1 r ≤ 1
  rwa [h2, one_mul] at h3

private lemma mem_localAt_adjoin_pair_iff {L M : Type*} [Field L] [Field M] [Algebra L M]
    {P : Place L M} {x y : M} {a0 a1 : L}
    (hx : P ∈ fibre L x a0) (hy : P ∈ fibre L y a1) (r : M) :
    r ∈ localAt (Algebra.adjoin L ({x, y} : Set M)) P.ring ↔
      ∃ H K : MvPolynomial (Fin 2) L,
        MvPolynomial.aeval ![a0, a1] K ≠ 0 ∧
        MvPolynomial.aeval ![x, y] K * r = MvPolynomial.aeval ![x, y] H := by
  constructor
  · rintro ⟨g, hgB, hg_unit, hgrB⟩
    have hgB' : g ∈ Set.range (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) L → M) := by
      rw [← adjoin_pair_eq_range_aeval]; exact hgB
    have hgrB' : g * r ∈ Set.range (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) L → M) := by
      rw [← adjoin_pair_eq_range_aeval]; exact hgrB
    rcases hgB' with ⟨K, rfl⟩
    rcases hgrB' with ⟨H, heq⟩
    have hK_val1 : P.1 (MvPolynomial.aeval ![x, y] K) = 1 :=
      P.1.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.mpr hg_unit
    have hK_ne : MvPolynomial.aeval ![a0, a1] K ≠ 0 := by
      intro h0
      have hm := aeval_mem_fibre_two hx hy K
      rw [h0, mem_fibre, map_zero, sub_zero] at hm
      exact ne_of_lt hm hK_val1
    exact ⟨H, K, hK_ne, heq.symm⟩
  · rintro ⟨H, K, hK_ne, heq⟩
    have hK_val1 : P.1 (MvPolynomial.aeval ![x, y] K) = 1 := by
      have hm := aeval_mem_fibre_two hx hy K
      exact le_antisymm (fibre.valuation_le_one hm)
        (le_of_not_gt ((P.valuation_lt_one_iff_of_mem_fibre hm).not.mpr hK_ne))
    refine ⟨MvPolynomial.aeval ![x, y] K, ?_, ?_, ?_⟩
    · change MvPolynomial.aeval ![x, y] K ∈ (Algebra.adjoin L ({x, y} : Set M) : Set M)
      rw [adjoin_pair_eq_range_aeval]; exact ⟨K, rfl⟩
    · exact P.1.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.mp hK_val1
    · rw [heq]
      change MvPolynomial.aeval ![x, y] H ∈ (Algebra.adjoin L ({x, y} : Set M) : Set M)
      rw [adjoin_pair_eq_range_aeval]; exact ⟨H, rfl⟩

-- Part 2: Smooth point -> localAt = P.ring, ord = 1, unique place

lemma smooth_dy_localAt_eq {L M : Type*} [Field L] [IsAlgClosed L] [Field M]
    [Algebra L M] [IsFunctionField L M]
    {G : MvPolynomial (Fin 2) L} {x y : M}
    (hG_eval : MvPolynomial.aeval ![x, y] G = 0)
    (htop : L⟮x, y⟯ = ⊤)
    {a0 a1 : L} (hG0 : MvPolynomial.aeval ![a0, a1] G = 0)
    (hdy : MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 1 G) ≠ 0)
    {P : Place L M} (hx : P ∈ fibre L x a0) (hy : P ∈ fibre L y a1) :
    (localAt (Algebra.adjoin L ({x, y} : Set M)) P.ring : Set M) = P.ring ∧
    P.ord (x - algebraMap L M a0) = 1 := by
  let B : Subalgebra L M := Algebra.adjoin L ({x, y} : Set M)
  let R : Subalgebra L M := localAt B P.ring
  have hB_le : (B : Set M) ⊆ P.ring := by
    intro z hz
    rw [adjoin_pair_eq_range_aeval] at hz
    rcases hz with ⟨p, rfl⟩
    exact fibre.valuation_le_one (aeval_mem_fibre_two hx hy p)
  have hR_le : (R : Set M) ⊆ P.ring := localAt_le_ring hB_le
  obtain ⟨GA, GB, hG_tay, hGA, hGB⟩ := bivariate_taylor G a0 a1
  have hGB_ne : MvPolynomial.aeval ![a0, a1] GB ≠ 0 := hGB.symm ▸ hdy
  have hG_rel : MvPolynomial.aeval ![x, y] GA * (x - algebraMap L M a0) +
      MvPolynomial.aeval ![x, y] GB * (y - algebraMap L M a1) = 0 := by
    have h1 := congrArg (MvPolynomial.aeval ![x, y]) hG_tay
    simp only [hG_eval, hG0, map_zero, sub_zero, map_add, map_mul, map_sub, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact h1.symm
  have hGB_val1 : P.1 (MvPolynomial.aeval ![x, y] GB) = 1 := by
    have hm := aeval_mem_fibre_two hx hy GB
    exact le_antisymm (fibre.valuation_le_one hm)
      (le_of_not_gt ((P.valuation_lt_one_iff_of_mem_fibre hm).not.mpr hGB_ne))
  have hGB_x_ne : MvPolynomial.aeval ![x, y] GB ≠ 0 :=
    P.ne_zero_of_valuation_eq hGB_val1
  set π : M := x - algebraMap L M a0
  have hy_eq_mul : y - algebraMap L M a1 =
      (-(MvPolynomial.aeval ![x, y] GA) / MvPolynomial.aeval ![x, y] GB) * π := by
    rw [div_mul_eq_mul_div, eq_div_iff hGB_x_ne]
    linear_combination hG_rel
  have hpi_ne : π ≠ 0 := by
    intro h0
    have hx_eq : x = algebraMap L M a0 := sub_eq_zero.mp h0
    have hy_eq : y = algebraMap L M a1 := by
      rw [h0, mul_zero] at hy_eq_mul; exact sub_eq_zero.mp hy_eq_mul
    have hle_bot : L⟮x, y⟯ ≤ ⊥ := IntermediateField.adjoin_le_iff.mpr (by
      intro z hz; rcases hz with rfl | rfl
      · rw [hx_eq]; exact IntermediateField.algebraMap_mem ⊥ a0
      · rw [hy_eq]; exact IntermediateField.algebraMap_mem ⊥ a1)
    rw [htop] at hle_bot
    have ht_tr : Transcendental L P.uniformizer :=
      P.transcendental_of_ord_ne_zero (by have := P.ord_uniformizer; omega)
    have ht_mem : P.uniformizer ∈ (⊥ : IntermediateField L M) := hle_bot trivial
    rcases IntermediateField.mem_bot.mp ht_mem with ⟨c, hc⟩
    exact ht_tr (hc ▸ isAlgebraic_algebraMap c)
  have hpi_lt1 : P.1 π < 1 := mem_fibre.mp hx
  have hpi_ord_pos : 0 < P.ord π := (P.valuation_lt_one_iff hpi_ne).mp hpi_lt1
  have hu_mem_R : -(MvPolynomial.aeval ![x, y] GA) / MvPolynomial.aeval ![x, y] GB ∈ R := by
    rw [mem_localAt_adjoin_pair_iff hx hy]
    refine ⟨-GA, GB, hGB_ne, ?_⟩
    rw [map_neg, mul_div_cancel₀ _ hGB_x_ne]
  have hdiv_pi : ∀ r ∈ R, P.1 r < 1 → r / π ∈ R := by
    intro r hr hlt
    rw [mem_localAt_adjoin_pair_iff hx hy] at hr
    rcases hr with ⟨H, K, hK_ne, heq⟩
    have hK_val1 : P.1 (MvPolynomial.aeval ![x, y] K) = 1 := by
      have hm := aeval_mem_fibre_two hx hy K
      exact le_antisymm (fibre.valuation_le_one hm)
        (le_of_not_gt ((P.valuation_lt_one_iff_of_mem_fibre hm).not.mpr hK_ne))
    have hH_lt1 : P.1 (MvPolynomial.aeval ![x, y] H) < 1 := by
      rw [← heq, map_mul, hK_val1, one_mul]; exact hlt
    have hH0 : MvPolynomial.aeval ![a0, a1] H = 0 :=
      (P.valuation_lt_one_iff_of_mem_fibre (aeval_mem_fibre_two hx hy H)).mp hH_lt1
    obtain ⟨HA, HB, hH_tay, _, _⟩ := bivariate_taylor H a0 a1
    have hH_eq : MvPolynomial.aeval ![x, y] H =
        (MvPolynomial.aeval ![x, y] HA +
          MvPolynomial.aeval ![x, y] HB * (-(MvPolynomial.aeval ![x, y] GA) / MvPolynomial.aeval ![x, y] GB)) * π := by
      have h1 := congrArg (MvPolynomial.aeval ![x, y]) hH_tay
      simp only [hH0, map_zero, sub_zero, map_add, map_mul, map_sub, aeval_X, aeval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      rw [h1, hy_eq_mul]; ring
    have hK_x_ne : MvPolynomial.aeval ![x, y] K ≠ 0 := P.ne_zero_of_valuation_eq hK_val1
    have hr_div : r / π =
        (MvPolynomial.aeval ![x, y] HA +
          MvPolynomial.aeval ![x, y] HB * (-(MvPolynomial.aeval ![x, y] GA) / MvPolynomial.aeval ![x, y] GB)) /
        MvPolynomial.aeval ![x, y] K := by
      rw [eq_div_iff hK_x_ne, div_mul_eq_mul_div, mul_comm r, heq, hH_eq, mul_div_cancel_right₀ _ hpi_ne]
    rw [hr_div]
    have hK_inv : (MvPolynomial.aeval ![x, y] K)⁻¹ ∈ R := by
      rw [mem_localAt_adjoin_pair_iff hx hy]
      exact ⟨1, K, hK_ne, by rw [map_one, mul_inv_cancel₀ hK_x_ne]⟩
    have hHA_R : MvPolynomial.aeval ![x, y] HA ∈ R :=
      le_localAt B P.ring (by
        change MvPolynomial.aeval ![x, y] HA ∈ (B : Set M)
        rw [adjoin_pair_eq_range_aeval]; exact ⟨HA, rfl⟩)
    have hHB_R : MvPolynomial.aeval ![x, y] HB ∈ R :=
      le_localAt B P.ring (by
        change MvPolynomial.aeval ![x, y] HB ∈ (B : Set M)
        rw [adjoin_pair_eq_range_aeval]; exact ⟨HB, rfl⟩)
    rw [div_eq_mul_inv]
    exact R.mul_mem (R.add_mem hHA_R (R.mul_mem hHB_R hu_mem_R)) hK_inv
  have hinv_unit : ∀ v ∈ R, P.1 v = 1 → v⁻¹ ∈ R := by
    intro v hv hv1
    rw [mem_localAt_adjoin_pair_iff hx hy] at hv ⊢
    rcases hv with ⟨H, K, hK_ne, heq⟩
    have hK_val1 : P.1 (MvPolynomial.aeval ![x, y] K) = 1 := by
      have hm := aeval_mem_fibre_two hx hy K
      exact le_antisymm (fibre.valuation_le_one hm)
        (le_of_not_gt ((P.valuation_lt_one_iff_of_mem_fibre hm).not.mpr hK_ne))
    have hH_val1 : P.1 (MvPolynomial.aeval ![x, y] H) = 1 := by
      rw [← heq, map_mul, hK_val1, hv1, mul_one]
    have hH_ne : MvPolynomial.aeval ![a0, a1] H ≠ 0 := by
      intro h0
      have hm := aeval_mem_fibre_two hx hy H
      rw [h0, mem_fibre, map_zero, sub_zero] at hm
      exact ne_of_lt hm hH_val1
    have hv_ne : v ≠ 0 := P.ne_zero_of_valuation_eq hv1
    refine ⟨K, H, hH_ne, ?_⟩
    rw [← heq, mul_assoc, mul_inv_cancel₀ hv_ne, mul_one]
  have hfactor : ∀ (n : ℕ) (h : M), h ∈ R → h ≠ 0 → P.ord h = n →
      ∃ u ∈ R, P.1 u = 1 ∧ ∃ k : ℕ, h = u * π ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro h hhR hhne hord
      by_cases hn0 : n = 0
      · subst hn0
        have hu1 : P.1 h = 1 := (P.1.ord_eq_zero_iff hhne).mp hord
        exact ⟨h, hhR, hu1, 0, by simp⟩
      · have hord_pos : 0 < P.ord h := by omega
        have hlt1 : P.1 h < 1 := (P.valuation_lt_one_iff hhne).mpr hord_pos
        have hdivR : h / π ∈ R := hdiv_pi h hhR hlt1
        have hdiv_ne : h / π ≠ 0 := div_ne_zero hhne hpi_ne
        have hdiv_ord : P.ord (h / π) = P.ord h - P.ord π := by
          change P.1.ord (h / π) = P.1.ord h - P.1.ord π
          exact P.1.ord_div hhne hpi_ne
        have hdiv_nonneg : 0 ≤ P.ord (h / π) := P.valuation_le_one_iff.mp (hR_le hdivR)
        set m : ℕ := (P.ord (h / π)).toNat
        have hm_eq : P.ord (h / π) = m := by omega
        have hm_lt : m < n := by omega
        obtain ⟨u, huR, hu1, k, hk⟩ := ih m hm_lt (h / π) hdivR hdiv_ne hm_eq
        refine ⟨u, huR, hu1, k + 1, ?_⟩
        rw [pow_succ, ← mul_assoc, ← hk, div_mul_cancel₀ _ hpi_ne]
  have hpi_R : π ∈ R :=
    le_localAt B P.ring (B.sub_mem (Algebra.subset_adjoin (Set.mem_insert x _)) (B.algebraMap_mem a0))
  have hR_eq : (R : Set M) = P.ring := by
    refine Set.Subset.antisymm hR_le fun w hw => ?_
    by_cases hw0 : w = 0
    · rw [hw0]; exact R.zero_mem
    · obtain ⟨f, hfB, g, hgB, hgne, rfl⟩ := exists_div_of_adjoin_eq_top htop w
      have hfne : f ≠ 0 := fun h0 => hw0 (by rw [h0, zero_div])
      have hfR : f ∈ R := le_localAt B P.ring hfB
      have hgR : g ∈ R := le_localAt B P.ring hgB
      have hf_nonneg : 0 ≤ P.ord f := P.valuation_le_one_iff.mp (hR_le hfR)
      have hg_nonneg : 0 ≤ P.ord g := P.valuation_le_one_iff.mp (hR_le hgR)
      obtain ⟨u, huR, hu1, j, hj⟩ := hfactor (P.ord f).toNat f hfR hfne (by omega)
      obtain ⟨v, hvR, hv1, k, hk⟩ := hfactor (P.ord g).toNat g hgR hgne (by omega)
      have hu_ne : u ≠ 0 := P.ne_zero_of_valuation_eq hu1
      have hv_ne : v ≠ 0 := P.ne_zero_of_valuation_eq hv1
      have hw_nonneg : 0 ≤ P.ord (f / g) := P.valuation_le_one_iff.mp hw
      have hord_f : P.ord f = (j : ℤ) * P.ord π := by
        rw [hj]
        change P.1.ord (u * π ^ j) = _
        rw [P.1.ord_mul hu_ne (pow_ne_zero j hpi_ne), P.1.ord_pow π j,
          (P.1.ord_eq_zero_iff hu_ne).mpr hu1, zero_add]
      have hord_g : P.ord g = (k : ℤ) * P.ord π := by
        rw [hk]
        change P.1.ord (v * π ^ k) = _
        rw [P.1.ord_mul hv_ne (pow_ne_zero k hpi_ne), P.1.ord_pow π k,
          (P.1.ord_eq_zero_iff hv_ne).mpr hv1, zero_add]
      have hord_div : P.ord (f / g) = P.ord f - P.ord g := P.1.ord_div hfne hgne
      have hkj : k ≤ j := by
        have h1 : 0 ≤ ((j : ℤ) - k) * P.ord π := by linarith
        have h2 : (0 : ℤ) ≤ (j : ℤ) - k := by nlinarith
        omega
      have hfg_eq : f / g = u * v⁻¹ * π ^ (j - k) := by
        calc f / g = (u * π ^ j) / (v * π ^ k) := by rw [hj, hk]
          _ = (u * π ^ (k + (j - k))) / (v * π ^ k) := by rw [Nat.add_sub_of_le hkj]
          _ = (u * (π ^ k * π ^ (j - k))) / (v * π ^ k) := by rw [pow_add]
          _ = u * v⁻¹ * π ^ (j - k) := by
              have hpk : π ^ k ≠ 0 := pow_ne_zero k hpi_ne
              field_simp [hv_ne, hpk]
      rw [hfg_eq]
      exact R.mul_mem (R.mul_mem huR (hinv_unit v hvR hv1)) (R.pow_mem hpi_R (j - k))
  refine ⟨hR_eq, ?_⟩
  have hu_mem : P.uniformizer ∈ R := hR_eq.symm.subset (P.valuation_le_one_iff.mpr (by
    have := P.ord_uniformizer; omega))
  have hu_ne : P.uniformizer ≠ 0 := P.ne_zero_of_valuation_eq P.valuation_uniformizer
  obtain ⟨u, _, hu1, k, hk⟩ := hfactor 1 P.uniformizer hu_mem hu_ne P.ord_uniformizer
  have hu_ne' : u ≠ 0 := P.ne_zero_of_valuation_eq hu1
  have h1 : (1 : ℤ) = (k : ℤ) * P.ord π := by
    have hord_u := P.ord_uniformizer
    rw [hk] at hord_u
    change P.1.ord (u * π ^ k) = 1 at hord_u
    rw [P.1.ord_mul hu_ne' (pow_ne_zero k hpi_ne), P.1.ord_pow π k,
      (P.1.ord_eq_zero_iff hu_ne').mpr hu1, zero_add] at hord_u
    exact hord_u.symm
  have hk_pos : 0 < (k : ℤ) := by nlinarith
  nlinarith

lemma unique_place_of_smooth_point {L M : Type*} [Field L] [IsAlgClosed L] [Field M]
    [Algebra L M] [IsFunctionField L M]
    {G : MvPolynomial (Fin 2) L} {x y : M}
    (hG_eval : MvPolynomial.aeval ![x, y] G = 0)
    (htop : L⟮x, y⟯ = ⊤)
    {a0 a1 : L} (hG0 : MvPolynomial.aeval ![a0, a1] G = 0)
    (hsmooth : MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 0 G) ≠ 0 ∨
      MvPolynomial.aeval ![a0, a1] (MvPolynomial.pderiv 1 G) ≠ 0)
    {P1 P2 : Place L M}
    (hx1 : P1 ∈ fibre L x a0) (hy1 : P1 ∈ fibre L y a1)
    (hx2 : P2 ∈ fibre L x a0) (hy2 : P2 ∈ fibre L y a1) :
    P1 = P2 := by
  have hP1 : ∀ i : Fin 2, P1 ∈ fibre L (![x, y] i) (![a0, a1] i) := fun i => by
    fin_cases i; exact hx1; exact hy1
  have hP2 : ∀ i : Fin 2, P2 ∈ fibre L (![x, y] i) (![a0, a1] i) := fun i => by
    fin_cases i; exact hx2; exact hy2
  have hset : Set.range ![x, y] = ({x, y} : Set M) := by
    ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i; left; rfl; right; rfl
    · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
  rcases hsmooth with hdx | hdy
  · let sw : MvPolynomial (Fin 2) L := MvPolynomial.rename (Equiv.swap 0 1) G
    have hsw_eval : MvPolynomial.aeval ![y, x] sw = 0 := by
      simp only [sw, MvPolynomial.aeval_rename]
      have hcomp : ![y, x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x, y] := by ext i; fin_cases i <;> rfl
      rw [hcomp]; exact hG_eval
    have hsw0 : MvPolynomial.aeval ![a1, a0] sw = 0 := by
      simp only [sw, MvPolynomial.aeval_rename]
      have hcomp : ![a1, a0] ∘ Equiv.swap (0 : Fin 2) 1 = ![a0, a1] := by ext i; fin_cases i <;> rfl
      rw [hcomp]; exact hG0
    have hsw_dy : MvPolynomial.aeval ![a1, a0] (MvPolynomial.pderiv 1 sw) ≠ 0 := by
      have hpd : MvPolynomial.pderiv 1 sw = MvPolynomial.rename (Equiv.swap 0 1) (MvPolynomial.pderiv 0 G) := by
        simpa [sw] using MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 0 G
      rw [hpd, MvPolynomial.aeval_rename]
      have hcomp : ![a1, a0] ∘ Equiv.swap (0 : Fin 2) 1 = ![a0, a1] := by ext i; fin_cases i <;> rfl
      rw [hcomp]; exact hdx
    have hnorm := (smooth_dy_localAt_eq hsw_eval (by rwa [Set.pair_comm]) hsw0 hsw_dy hy1 hx1).1
    rw [Set.pair_comm] at hnorm
    exact Curve.Place.eq_of_common_values hP1 hP2 (by rwa [hset])
  · have hnorm := (smooth_dy_localAt_eq hG_eval htop hG0 hdy hx1 hy1).1
    exact Curve.Place.eq_of_common_values hP1 hP2 (by rwa [hset])

-- Part 3: Singular point -> either two distinct places or ramified place

private lemma mem_integralClosure_of_forall_val {A M : Type*} [CommRing A] [Field M] [Algebra A M]
    {f : M} (hf : ∀ W : ValuationSubring M, (∀ a : A, algebraMap A M a ∈ W) → f ∈ W) :
    f ∈ integralClosure A M := by
  by_cases hf0 : f = 0
  · rw [hf0]; exact (integralClosure A M).zero_mem
  · -- Consider subalgebra A[f⁻¹] in M
    let Ainv : Subalgebra A M := Algebra.adjoin A ({f⁻¹} : Set M)
    let x : Ainv := ⟨f⁻¹, Algebra.subset_adjoin rfl⟩
    by_cases hu : IsUnit x
    · rcases isUnit_iff_exists_inv.mp hu with ⟨y, hy⟩
      have hy_val : y.1 = f := by
        have h1 : f⁻¹ * y.1 = 1 := congrArg Subtype.val hy
        calc y.1 = f * (f⁻¹ * y.1) := by rw [← mul_assoc, mul_inv_cancel₀ hf0, one_mul]
          _ = f := by rw [h1, mul_one]
      have hf_mem : f ∈ Ainv := hy_val ▸ y.2
      dsimp only [Ainv] at hf_mem
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hf_mem
      rcases hf_mem with ⟨p, hp⟩
      -- f = sum_{k=0}^d a_k * f^{-k}, so f^{d+1} - sum a_k f^{d-k} = 0
      set d := p.natDegree + 1
      let q : Polynomial A := Polynomial.X ^ d - ∑ k ∈ Finset.range d, Polynomial.C (p.coeff k) * Polynomial.X ^ (d - 1 - k)
      refine ⟨q, ?_, ?_⟩
      · refine Polynomial.monic_X_pow_sub ?_
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k hk => ?_
        have hk' : k < d := Finset.mem_range.mp hk
        refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
        have hlt_nat : d - 1 - k < d := by dsimp only [d]; omega
        exact Nat.cast_lt.mpr hlt_nat
      · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow]
        have heval_sum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial A),
            Polynomial.eval₂ (algebraMap A M) f (∑ k ∈ s, g k) =
              ∑ k ∈ s, Polynomial.eval₂ (algebraMap A M) f (g k) := fun s g => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval₂_add, ih]
        rw [heval_sum]
        have hsum : ∑ k ∈ Finset.range d, Polynomial.eval₂ (algebraMap A M) f
            (Polynomial.C (p.coeff k) * Polynomial.X ^ (d - 1 - k)) = f ^ d := by
          have hp_eq : f = ∑ k ∈ Finset.range d, algebraMap A M (p.coeff k) * (f⁻¹) ^ k := by
            dsimp only [d]
            calc f = Polynomial.aeval f⁻¹ p := hp.symm
              _ = ∑ k ∈ Finset.range (p.natDegree + 1), algebraMap A M (p.coeff k) * (f⁻¹) ^ k := by
                    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree)]
                    simp [Algebra.smul_def]
          calc ∑ k ∈ Finset.range d, Polynomial.eval₂ (algebraMap A M) f
                (Polynomial.C (p.coeff k) * Polynomial.X ^ (d - 1 - k))
              = ∑ k ∈ Finset.range d, algebraMap A M (p.coeff k) * f ^ (d - 1 - k) := by
                  refine Finset.sum_congr rfl fun k _ => by simp
            _ = f ^ (d - 1) * ∑ k ∈ Finset.range d, algebraMap A M (p.coeff k) * (f⁻¹) ^ k := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k hk => ?_
                  have hk' : k ≤ d - 1 := by have := Finset.mem_range.mp hk; omega
                  calc algebraMap A M (p.coeff k) * f ^ (d - 1 - k)
                      = algebraMap A M (p.coeff k) * (f ^ (d - 1) * (f⁻¹) ^ k) := by
                          congr 1
                          rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k hf0), ← pow_add,
                            Nat.sub_add_cancel hk']
                    _ = f ^ (d - 1) * (algebraMap A M (p.coeff k) * (f⁻¹) ^ k) := by ring
            _ = f ^ (d - 1) * f := by rw [← hp_eq]
            _ = f ^ d := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hsum, sub_self]
    · exfalso
      have hne_top : Ideal.span ({x} : Set Ainv) ≠ ⊤ := by
        intro htopI; rw [Ideal.span_singleton_eq_top] at htopI; exact hu htopI
      obtain ⟨I, hI_max, hle_I⟩ := Ideal.exists_le_maximal _ hne_top
      haveI : I.IsPrime := hI_max.isPrime
      have hker : RingHom.ker Ainv.val.toRingHom ≤ I := fun a ha => by
        have : a = 0 := Subtype.ext ha
        rw [this]; exact I.zero_mem
      obtain ⟨W, hW⟩ := I.exists_valuationSubring_lt_one_iff Ainv.val.toRingHom hker
      have hW_A : ∀ a : A, algebraMap A M a ∈ W := fun a => (hW ⟨algebraMap A M a, Ainv.algebraMap_mem a⟩).1
      have hfW : f ∈ W := hf W hW_A
      have hx_lt : W.valuation f⁻¹ < 1 := (hW x).2.mpr (hle_I (Ideal.subset_span rfl))
      have hf_le : W.valuation f ≤ 1 := (W.valuation_le_one_iff f).mpr hfW
      have hmul : W.valuation f * W.valuation f⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hf_le bot_le) (by simpa using hx_lt)
      rw [← map_mul, mul_inv_cancel₀ hf0, map_one] at hmul
      exact lt_irrefl 1 hmul

private lemma exists_finite_O0 {L M : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    [Field M] [Algebra L M] [IsFunctionField L M]
    {y : M} (hy_tr : Transcendental L y) {P : Place L M} (hPy : P.1 y ≤ 1) :
    ∃ (O0 : Subalgebra L M),
      (O0 : Set M) ⊆ P.ring ∧
      (∀ f : M, (∀ Q : Place L M, Q.1 y ≤ 1 → Q.1 f ≤ 1) → f ∈ O0) ∧
      ∃ (s : Finset M), (∀ u ∈ s, u ∈ O0) ∧
        ∀ u ∈ O0, u ∈ Submodule.span (Algebra.adjoin L ({y} : Set M)) (s : Set M) := by
  classical
  let eRF : RatFunc L ≃ₐ[L] L⟮y⟯ := RatFunc.algEquivOfTranscendental y hy_tr
  let φRF : RatFunc L →+* M := (IntermediateField.val L⟮y⟯).toRingHom.comp eRF.toRingHom
  letI : Algebra (RatFunc L) M := φRF.toAlgebra
  let φPoly : Polynomial L →+* M := (Polynomial.aeval y : Polynomial L →ₐ[L] M).toRingHom
  letI : Algebra (Polynomial L) M := φPoly.toAlgebra
  have hcomp_poly : φRF.comp (algebraMap (Polynomial L) (RatFunc L)) = φPoly := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, φPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
      rw [show (Polynomial.C a : Polynomial L) = algebraMap L (Polynomial L) a from rfl,
        ← IsScalarTower.algebraMap_apply L (Polynomial L) (RatFunc L) a]
      change (eRF (algebraMap L (RatFunc L) a) : M) = algebraMap L M a
      rw [eRF.commutes a]
      rfl
    · simp [φRF, φPoly, eRF, RatFunc.algEquivOfTranscendental_X]
  haveI : IsScalarTower (Polynomial L) (RatFunc L) M :=
    IsScalarTower.of_algebraMap_eq fun p => by
      change φPoly p = φRF (algebraMap (Polynomial L) (RatFunc L) p)
      exact (congrArg (fun f : Polynomial L →+* M => f p) hcomp_poly).symm
  haveI : FiniteDimensional (RatFunc L) M := by
    haveI : FiniteDimensional L⟮y⟯ M := Curve.finiteDimensional_adjoin hy_tr
    have hfin : Module.Finite L⟮y⟯ M := inferInstance
    obtain ⟨s, hs⟩ := hfin.fg_top
    change Module.Finite (RatFunc L) M
    rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
    refine ⟨s.card, fun i => (s.equivFin.symm i).1, ?_⟩
    rw [eq_top_iff]
    intro m _
    have hm : m ∈ Submodule.span L⟮y⟯ (s : Set M) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro x hx
      refine Submodule.subset_span ?_
      exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      have hc : c • a = (eRF.symm c) • a := by
        change (c : M) * a = φRF (eRF.symm c) * a
        simp [φRF]
      rw [hc]
      exact Submodule.smul_mem _ _ ha
  haveI : CharZero (RatFunc L) :=
    charZero_of_injective_algebraMap (algebraMap L (RatFunc L)).injective
  haveI : Algebra.IsSeparable (RatFunc L) M := inferInstance
  let O0 : Subalgebra (Polynomial L) M := integralClosure (Polynomial L) M
  have hO0_fin : Module.Finite (Polynomial L) O0 :=
    IsIntegralClosure.finite (Polynomial L) (RatFunc L) M O0
  have hPoly_Pring : ∀ p : Polynomial L, φPoly p ∈ P.ring := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => rw [map_add]; exact P.ring.toSubring.add_mem ih1 ih2
    | monomial k a =>
      simp only [φPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial]
      exact P.ring.toSubring.mul_mem (P.algebraMap_mem_ring a) (P.ring.toSubring.pow_mem hPy k)
  let O0L : Subalgebra L M :=
    { toSubsemiring := O0.toSubsemiring
      algebraMap_mem' := fun a => by
        have h1 : φPoly (Polynomial.C a) ∈ O0 := O0.algebraMap_mem (Polynomial.C a)
        simpa [φPoly] using h1 }
  refine ⟨O0L, ?_, ?_, ?_⟩
  · intro w hw
    have hw_int : IsIntegral P.ring w := by
      rcases hw with ⟨q, hq_monic, hq_eval⟩
      let ψ : Polynomial L →+* P.ring := φPoly.codRestrict P.ring.toSubring hPoly_Pring
      refine ⟨q.map ψ, hq_monic.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hq_eval
    rcases IsIntegrallyClosed.isIntegral_iff.mp hw_int with ⟨⟨u, hu⟩, rfl⟩
    exact hu
  · intro f hf
    refine mem_integralClosure_of_forall_val fun W hW => ?_
    by_cases htopW : W = ⊤
    · rw [htopW]; trivial
    · have hW_over : W.IsOver L := fun c => by
        have h1 : φPoly (Polynomial.C c) ∈ W := hW (Polynomial.C c)
        simpa [φPoly] using h1
      obtain ⟨Q, hQ⟩ := (eq_top_or_exists_ring_eq W hW_over).resolve_left htopW
      have hQy : Q.1 y ≤ 1 := by
        have h1 : φPoly Polynomial.X ∈ W := hW Polynomial.X
        have hyW : y ∈ W := by simpa [φPoly] using h1
        rw [← hQ] at hyW; exact hyW
      rw [← hQ]; exact hf Q hQy
  · obtain ⟨s, hs⟩ := hO0_fin.fg_top
    refine ⟨s.image Subtype.val, fun u hu => ?_, fun u hu => ?_⟩
    · rcases Finset.mem_image.mp hu with ⟨v, _, rfl⟩; exact v.2
    · have hu_mem : (⟨u, hu⟩ : O0) ∈ Submodule.span (Polynomial L) (s : Set O0) := by rw [hs]; trivial
      have hspan_le : ∀ v : O0, v ∈ Submodule.span (Polynomial L) (s : Set O0) →
          v.1 ∈ Submodule.span (Algebra.adjoin L ({y} : Set M)) ((s.image Subtype.val : Finset M) : Set M) := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · intro x hx
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
        · exact Submodule.zero_mem _
        · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
        · intro p a _ ha
          have hp_mem : φPoly p ∈ Algebra.adjoin L ({y} : Set M) := by
            rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
          change φPoly p * a.1 ∈ _
          exact Submodule.smul_mem _ (⟨φPoly p, hp_mem⟩ : Algebra.adjoin L ({y} : Set M)) ha
      exact hspan_le ⟨u, hu⟩ hu_mem

private lemma singular_unique_ord_one_false {L M : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    [Field M] [Algebra L M] [IsFunctionField L M]
    {G : MvPolynomial (Fin 2) L} {y z : M}
    (hrel : ∀ p : MvPolynomial (Fin 2) L, MvPolynomial.aeval ![y, z] p = 0 ↔ G ∣ p)
    {y0 z0 : L}
    (hG0 : MvPolynomial.aeval ![y0, z0] G = 0)
    (hG_dy : MvPolynomial.aeval ![y0, z0] (MvPolynomial.pderiv 1 G) = 0)
    {P : Place L M} (hy : P ∈ fibre L y y0) (hz : P ∈ fibre L z z0)
    (huniq : ∀ Q : Place L M, Q ∈ fibre L y y0 → Q ∈ fibre L z z0 → Q = P)
    (hord1 : P.ord (y - algebraMap L M y0) = 1) : False := by
  classical
  let B : Subalgebra L M := Algebra.adjoin L ({y, z} : Set M)
  let R : Subalgebra L M := localAt B P.ring
  have hB_le : (B : Set M) ⊆ P.ring := by
    intro w hw
    rw [adjoin_pair_eq_range_aeval] at hw
    rcases hw with ⟨p, rfl⟩
    exact fibre.valuation_le_one (aeval_mem_fibre_two hy hz p)
  have hR_le : (R : Set M) ⊆ P.ring := localAt_le_ring hB_le
  have hy_sub_ne : y - algebraMap L M y0 ≠ 0 := by
    intro h0; rw [h0] at hord1
    have : P.ord (0 : M) = 0 := by simp
    omega
  have hy_tr : Transcendental L y := by
    have htr_sub : Transcendental L (y - algebraMap L M y0) :=
      P.transcendental_of_ord_ne_zero (by omega)
    intro halg
    exact htr_sub (halg.sub (isAlgebraic_algebraMap y0))
  obtain ⟨O0, hO0_le_Pring, hmem_O0_of_val, sO0, hsO0_mem, hsO0_span⟩ :=
    exists_finite_O0 hy_tr (fibre.valuation_le_one hy)
  have hAy_le_R : ∀ a : Algebra.adjoin L ({y} : Set M), a.1 ∈ R := fun a =>
    le_localAt B P.ring ((Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert y _))) a.2)
  let S : Subalgebra R M := Algebra.adjoin R (O0 : Set M)
  have hS_le_Pring : (S : Set M) ⊆ P.ring := by
    let PringR : Subalgebra R M :=
      { toSubsemiring := P.ring.toSubring.toSubsemiring
        algebraMap_mem' := fun r => hR_le r.2 }
    exact (Algebra.adjoin_le (R := R) (A := M) (S := PringR) hO0_le_Pring : S ≤ PringR)
  have hS_fin : Module.Finite R S := by
    rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
    refine ⟨sO0.card, fun i => ⟨(sO0.equivFin.symm i).1, Algebra.subset_adjoin (hsO0_mem _ (sO0.equivFin.symm i).2)⟩, ?_⟩
    rw [eq_top_iff]
    intro x _
    let spanO0 : Subalgebra R M :=
      { toAddSubmonoid := (Submodule.span R (O0 : Set M)).toAddSubmonoid
        mul_mem' := by
          intro a b ha hb
          refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
          · intro u hu
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
            · intro v hv; exact Submodule.subset_span (O0.mul_mem hu hv)
            · rw [mul_zero]; exact Submodule.zero_mem _
            · intro v1 v2 _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
            · intro r v _ hv
              rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]
              exact Submodule.smul_mem _ r hv
          · rw [zero_mul]; exact Submodule.zero_mem _
          · intro u1 u2 _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
          · intro r u _ hu
            rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]
            exact Submodule.smul_mem _ r hu
        one_mem' := Submodule.subset_span O0.one_mem
        algebraMap_mem' := fun r => by
          have : algebraMap R M r = r • (1 : M) := by simp [Algebra.smul_def]
          rw [this]; exact Submodule.smul_mem _ r (Submodule.subset_span O0.one_mem) }
    have hS_le_span : S ≤ spanO0 := Algebra.adjoin_le fun u hu => Submodule.subset_span hu
    have hx_span : x.1 ∈ Submodule.span R (O0 : Set M) := hS_le_span x.2
    have hO0_in : ∀ (u : M) (hu : u ∈ O0), (⟨u, Algebra.subset_adjoin hu⟩ : S) ∈
        Submodule.span R (Set.range fun i : Fin sO0.card =>
          (⟨(sO0.equivFin.symm i).1, Algebra.subset_adjoin (hsO0_mem _ (sO0.equivFin.symm i).2)⟩ : S)) := by
      intro u hu
      have hu_mem := hsO0_span u hu
      have hliftA : ∀ m : M, m ∈ Submodule.span (Algebra.adjoin L ({y} : Set M)) (sO0 : Set M) →
          ∀ (hmS : m ∈ S), (⟨m, hmS⟩ : S) ∈ Submodule.span R (Set.range fun i : Fin sO0.card =>
            (⟨(sO0.equivFin.symm i).1, Algebra.subset_adjoin (hsO0_mem _ (sO0.equivFin.symm i).2)⟩ : S)) := by
        intro m hm
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
        · intro v hv _
          refine Submodule.subset_span ?_
          exact ⟨sO0.equivFin ⟨v, hv⟩, by ext; simp⟩
        · intro _; exact Submodule.zero_mem _
        · intro a b ha hb iha ihb _
          have haS : a ∈ S :=
            Submodule.span_induction (fun v hv => Algebra.subset_adjoin (hsO0_mem v hv)) S.zero_mem
              (fun _ _ _ _ h1 h2 => S.add_mem h1 h2)
              (fun r _ _ h1 => by change r.1 * _ ∈ S; exact S.mul_mem (S.algebraMap_mem ⟨r.1, hAy_le_R r⟩) h1) ha
          have hbS : b ∈ S :=
            Submodule.span_induction (fun v hv => Algebra.subset_adjoin (hsO0_mem v hv)) S.zero_mem
              (fun _ _ _ _ h1 h2 => S.add_mem h1 h2)
              (fun r _ _ h1 => by change r.1 * _ ∈ S; exact S.mul_mem (S.algebraMap_mem ⟨r.1, hAy_le_R r⟩) h1) hb
          exact Submodule.add_mem _ (iha haS) (ihb hbS)
        · intro r a ha iha _
          have haS : a ∈ S :=
            Submodule.span_induction (fun v hv => Algebra.subset_adjoin (hsO0_mem v hv)) S.zero_mem
              (fun _ _ _ _ h1 h2 => S.add_mem h1 h2)
              (fun r' _ _ h1 => by change r'.1 * _ ∈ S; exact S.mul_mem (S.algebraMap_mem ⟨r'.1, hAy_le_R r'⟩) h1) ha
          have hmulS : r • a ∈ S := by
            change r.1 * a ∈ S; exact S.mul_mem (S.algebraMap_mem ⟨r.1, hAy_le_R r⟩) haS
          have hsmul : (⟨r • a, hmulS⟩ : S) = (⟨r.1, hAy_le_R r⟩ : R) • (⟨a, haS⟩ : S) := by ext; rfl
          rw [hsmul]
          exact Submodule.smul_mem _ _ (iha haS)
      exact hliftA u hu_mem (Algebra.subset_adjoin hu)
    have hlift : ∀ m : M, m ∈ Submodule.span R (O0 : Set M) →
        ∀ (hmS : m ∈ S), (⟨m, hmS⟩ : S) ∈ Submodule.span R (Set.range fun i : Fin sO0.card =>
          (⟨(sO0.equivFin.symm i).1, Algebra.subset_adjoin (hsO0_mem _ (sO0.equivFin.symm i).2)⟩ : S)) := by
      intro m hm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · intro u hu _; exact hO0_in u hu
      · intro _; exact Submodule.zero_mem _
      · intro a b ha hb iha ihb _
        have haS : a ∈ S :=
          Submodule.span_induction (fun u hu => Algebra.subset_adjoin hu) S.zero_mem
            (fun _ _ _ _ h1 h2 => S.add_mem h1 h2)
            (fun r _ _ h1 => by rw [Algebra.smul_def]; exact S.mul_mem (S.algebraMap_mem r) h1) ha
        have hbS : b ∈ S :=
          Submodule.span_induction (fun u hu => Algebra.subset_adjoin hu) S.zero_mem
            (fun _ _ _ _ h1 h2 => S.add_mem h1 h2)
            (fun r _ _ h1 => by rw [Algebra.smul_def]; exact S.mul_mem (S.algebraMap_mem r) h1) hb
        exact Submodule.add_mem _ (iha haS) (ihb hbS)
      · intro r a ha iha _
        have haS : a ∈ S :=
          Submodule.span_induction (fun u hu => Algebra.subset_adjoin hu) S.zero_mem
            (fun _ _ _ _ h1 h2 => S.add_mem h1 h2)
            (fun r' _ _ h1 => by rw [Algebra.smul_def]; exact S.mul_mem (S.algebraMap_mem r') h1) ha
        have hmulS : r • a ∈ S := by
          rw [Algebra.smul_def]; exact S.mul_mem (S.algebraMap_mem r) haS
        have hsmul : (⟨r • a, hmulS⟩ : S) = r • (⟨a, haS⟩ : S) := by ext; rfl
        rw [hsmul]
        exact Submodule.smul_mem _ r (iha haS)
    exact hlift x.1 hx_span x.2
  have hPring_le_S : (P.ring : Set M) ⊆ S := by
    intro w hw
    let F : Finset (Place L M) := (poles L w).support.filter (fun Q => Q.1 y ≤ 1)
    have hP_not_F : P ∉ F := by
      intro hmem
      have h1 := (Finset.mem_filter.mp hmem).1
      rw [Finsupp.mem_support_iff, poles_apply] at h1
      have hord : 0 ≤ P.ord w := P.valuation_le_one_iff.mp hw
      omega
    let D_bad : Curve.Divisor L M := ∑ Q ∈ F, (poles L w Q) • Finsupp.single Q 1
    have hD_bad_apply : ∀ Q : Place L M, D_bad Q = if Q ∈ F then poles L w Q else 0 := by
      intro Q
      have hsum_apply : ∀ s : Finset (Place L M),
          (∑ Q' ∈ s, (poles L w Q') • Finsupp.single Q' (1 : ℤ)) Q =
            ∑ Q' ∈ s, ((poles L w Q') • Finsupp.single Q' (1 : ℤ)) Q := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      change (∑ Q' ∈ F, (poles L w Q') • Finsupp.single Q' (1 : ℤ)) Q = _
      rw [hsum_apply F]
      by_cases hQ : Q ∈ F
      · rw [if_pos hQ, Finset.sum_eq_single Q]
        · simp
        · intro Q' _ hne; simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
        · intro hnot; exact absurd hQ hnot
      · rw [if_neg hQ, Finset.sum_eq_zero]
        intro Q' hQ'
        have hne : Q' ≠ Q := fun h => hQ (h ▸ hQ')
        simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
    have hD_bad_nonneg : ∀ Q : Place L M, 0 ≤ D_bad Q := by
      intro Q; rw [hD_bad_apply]; split_ifs
      · exact poles_nonneg w Q
      · exact le_rfl
    have hpoles_y_deg : 1 ≤ (poles L y).deg := by
      rw [Curve.deg_poles_eq_finrank]
      haveI : FiniteDimensional L⟮y⟯ M := Curve.finiteDimensional_adjoin hy_tr
      exact_mod_cast Module.finrank_pos (R := L⟮y⟯) (M := M)
    let N : ℕ := 2 * genus L M + D_bad.deg.toNat + 2
    let D1 : Curve.Divisor L M := (N : ℤ) • poles L y - D_bad
    let D2 : Curve.Divisor L M := D1 - Finsupp.single P 1
    have hD1_deg : 2 * (genus L M : ℤ) ≤ D1.deg := by
      have h1 : D1.deg = (N : ℤ) * (poles L y).deg - D_bad.deg := by
        simp [D1, map_sub, map_zsmul]
      have hD_bad_deg_nonneg : 0 ≤ D_bad.deg := Curve.Divisor.deg_nonneg hD_bad_nonneg
      have hN_ge : (2 * (genus L M : ℤ) + D_bad.deg + 2) ≤ (N : ℤ) := by
        dsimp only [N]; omega
      rw [h1]; nlinarith
    have hD2_deg : 2 * (genus L M : ℤ) - 1 ≤ D2.deg := by
      have h1 : D2.deg = D1.deg - 1 := by simp [D2, Place.deg_eq_one]
      omega
    have hD1_ell : (D1.ell : ℤ) = D1.deg + 1 - genus L M :=
      Curve.Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (by omega)
    have hD2_ell : (D2.ell : ℤ) = D2.deg + 1 - genus L M :=
      Curve.Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (by omega)
    have hD2_deg_eq : D2.deg = D1.deg - 1 := by simp [D2, Place.deg_eq_one]
    have hle_sec : D2.sections ≤ D1.sections :=
      Curve.Divisor.sections_mono (by intro Q; by_cases h : Q = P <;> simp [D2, h])
    have hlt_sec : D2.sections < D1.sections := by
      refine lt_of_le_of_ne hle_sec fun heq => ?_
      have : D2.ell = D1.ell := by
        change Module.finrank L D2.sections = Module.finrank L D1.sections; rw [heq]
      omega
    obtain ⟨s, hs1, hs2⟩ := IsConcreteLE.exists_of_lt hlt_sec
    have hD1_P : D1 P = 0 := by
      have hpy : poles L y P = 0 := by
        rw [poles_apply]; have := P.valuation_le_one_iff.mp (fibre.valuation_le_one hy); omega
      simp [D1, hpy, hD_bad_apply, hP_not_F]
    have hs_P1 : P.1 s = 1 := by
      have hle : P.1 s ≤ 1 := by simpa [hD1_P] using hs1 P
      by_contra hne
      apply hs2
      exact Curve.Divisor.mem_sections_sub_single hs1 (by simpa [hD1_P] using hne)
    have hs_ne : s ≠ 0 := P.ne_zero_of_valuation_eq hs_P1
    have hs_O0 : s ∈ O0 := by
      apply hmem_O0_of_val
      intro Q hQy
      have hpy : poles L y Q = 0 := by
        rw [poles_apply]; have := Q.valuation_le_one_iff.mp hQy; omega
      have hQ := hs1 Q
      simp only [D1, Finsupp.sub_apply, Finsupp.smul_apply, hpy, smul_zero, zero_sub] at hQ
      exact le_trans hQ (WithZero.exp_le_exp.mpr (by have := hD_bad_nonneg Q; omega))
    have hsw_O0 : s * w ∈ O0 := by
      apply hmem_O0_of_val
      intro Q hQy
      have hpy : poles L y Q = 0 := by
        rw [poles_apply]; have := Q.valuation_le_one_iff.mp hQy; omega
      have hQ := hs1 Q
      simp only [D1, Finsupp.sub_apply, Finsupp.smul_apply, hpy, smul_zero, zero_sub] at hQ
      by_cases hQF : Q ∈ F
      · rw [hD_bad_apply, if_pos hQF] at hQ
        by_cases hw0 : w = 0
        · rw [hw0, mul_zero, map_zero]; exact bot_le
        · have hord_w : Q.ord w < 0 := by
            have hmem := (Finset.mem_filter.mp hQF).1
            rw [Finsupp.mem_support_iff, poles_apply] at hmem
            omega
          have hord_s : poles L w Q ≤ Q.ord s := by
            have hdiv := (Curve.Divisor.mem_sections_iff_div_add_nonneg hs_ne).mp hs1 Q
            simp only [Finsupp.add_apply, Finsupp.zero_apply, Curve.div_apply, D1,
              Finsupp.sub_apply, Finsupp.smul_apply, hpy, smul_zero, zero_sub,
              hD_bad_apply, if_pos hQF] at hdiv
            omega
          have hord_sw : 0 ≤ Q.ord (s * w) := by
            change 0 ≤ Q.1.ord (s * w)
            rw [Q.1.ord_mul hs_ne hw0]
            have hp : poles L w Q = -Q.ord w := by rw [poles_apply]; omega
            have hord_s' : poles L w Q ≤ Q.1.ord s := hord_s
            have hp' : poles L w Q = -Q.1.ord w := hp
            omega
          exact Q.valuation_le_one_iff.mpr hord_sw
      · have hQw : Q.1 w ≤ 1 := by
          by_contra hgt; push Not at hgt
          apply hQF
          rw [Finset.mem_filter]
          refine ⟨?_, hQy⟩
          rw [Finsupp.mem_support_iff, poles_apply]
          have := Q.one_lt_valuation_iff.mp hgt
          omega
        rw [map_mul]
        exact mul_le_one' (le_trans hQ (WithZero.exp_le_exp.mpr (by have := hD_bad_nonneg Q; omega))) hQw
    let sS : S := ⟨s, Algebra.subset_adjoin hs_O0⟩
    have hs_unit : IsUnit sS := by
      by_contra hnu
      have hne_top : Ideal.span ({sS} : Set S) ≠ ⊤ := by
        intro htopI
        rw [Ideal.span_singleton_eq_top] at htopI
        exact hnu htopI
      obtain ⟨I, hI_max, hle_I⟩ := Ideal.exists_le_maximal _ hne_top
      have hs_in_I : sS ∈ I := hle_I (Ideal.subset_span rfl)
      haveI : I.IsPrime := hI_max.isPrime
      have hker : RingHom.ker (S.val.toRingHom) ≤ I := by
        intro a ha
        have ha0 : a = 0 := Subtype.ext ha
        rw [ha0]; exact I.zero_mem
      obtain ⟨W, hW⟩ := I.exists_valuationSubring_lt_one_iff S.val.toRingHom hker
      have hs_lt : W.valuation s < 1 := (hW sS).2.mpr hs_in_I
      have hW_ne_top : W ≠ ⊤ := by
        intro htopW
        have hle1 : W.valuation s⁻¹ ≤ 1 := (W.valuation_le_one_iff s⁻¹).mpr (by rw [htopW]; trivial)
        have hmul : W.valuation s * W.valuation s⁻¹ < 1 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle1 bot_le) (by simpa using hs_lt)
        rw [← map_mul, mul_inv_cancel₀ hs_ne, map_one] at hmul
        exact lt_irrefl 1 hmul
      have hW_over : W.IsOver L := fun c =>
        (hW ⟨algebraMap L M c, S.algebraMap_mem ⟨algebraMap L M c, R.algebraMap_mem c⟩⟩).1
      obtain ⟨Q, hQ⟩ := (eq_top_or_exists_ring_eq W hW_over).resolve_left hW_ne_top
      have hR_le_Q : (R : Set M) ⊆ Q.ring := by
        intro r hr
        rw [hQ]
        exact (hW ⟨r, S.algebraMap_mem ⟨r, hr⟩⟩).1
      have hQy_le : Q.1 y ≤ 1 := hR_le_Q (le_localAt B P.ring (Algebra.subset_adjoin (Set.mem_insert y _)))
      have hQz_le : Q.1 z ≤ 1 := hR_le_Q (le_localAt B P.ring (Algebra.subset_adjoin (Set.mem_insert_of_mem y (Set.mem_singleton z))))
      have hQ_y : Q ∈ fibre L y y0 := by
        by_contra hnot
        have hval_ne : Q.value y ≠ y0 := fun h => hnot ((Place.mem_fibre_iff Q).mpr ⟨hQy_le, h⟩)
        have hne0 : y - algebraMap L M (Q.value y) ≠ 0 := by
          intro h0
          have hm : P ∈ fibre L (y - algebraMap L M (Q.value y)) (y0 - Q.value y) := by
            have h1 := aeval_mem_fibre_two hy hz (MvPolynomial.X 0 - MvPolynomial.C (Q.value y))
            simpa [map_sub, aeval_X, aeval_C] using h1
          rw [h0] at hm
          exact hval_ne (sub_eq_zero.mp (fibre.unique hm (show P ∈ fibre L (0 : M) 0 by rw [mem_fibre]; simp))).symm
        have hinv_R : (y - algebraMap L M (Q.value y))⁻¹ ∈ R := by
          rw [mem_localAt_adjoin_pair_iff hy hz]
          refine ⟨1, MvPolynomial.X 0 - MvPolynomial.C (Q.value y), ?_, ?_⟩
          · simp only [map_sub, aeval_X, aeval_C, Matrix.cons_val_zero]
            exact sub_ne_zero.mpr hval_ne.symm
          · simp only [map_sub, aeval_X, aeval_C, Matrix.cons_val_zero, map_one]
            exact mul_inv_cancel₀ hne0
        have hQ_inv : Q.1 (y - algebraMap L M (Q.value y))⁻¹ ≤ 1 := hR_le_Q hinv_R
        have hQ_lt : Q.1 (y - algebraMap L M (Q.value y)) < 1 :=
          mem_fibre.mp ((Place.mem_fibre_iff Q).mpr ⟨hQy_le, rfl⟩)
        rw [map_inv₀] at hQ_inv
        have hmul := mul_le_mul_of_nonneg_left hQ_inv (bot_le : (0 : ℤᵐ⁰) ≤ Q.1 (y - algebraMap L M (Q.value y)))
        rw [mul_inv_cancel₀ (Q.1.ne_zero_iff.mpr hne0), mul_one] at hmul
        exact not_lt_of_ge hmul hQ_lt
      have hQ_z : Q ∈ fibre L z z0 := by
        by_contra hnot
        have hval_ne : Q.value z ≠ z0 := fun h => hnot ((Place.mem_fibre_iff Q).mpr ⟨hQz_le, h⟩)
        have hne0 : z - algebraMap L M (Q.value z) ≠ 0 := by
          intro h0
          have hm : P ∈ fibre L (z - algebraMap L M (Q.value z)) (z0 - Q.value z) := by
            have h1 := aeval_mem_fibre_two hy hz (MvPolynomial.X 1 - MvPolynomial.C (Q.value z))
            simpa [map_sub, aeval_X, aeval_C] using h1
          rw [h0] at hm
          exact hval_ne (sub_eq_zero.mp (fibre.unique hm (show P ∈ fibre L (0 : M) 0 by rw [mem_fibre]; simp))).symm
        have hinv_R : (z - algebraMap L M (Q.value z))⁻¹ ∈ R := by
          rw [mem_localAt_adjoin_pair_iff hy hz]
          refine ⟨1, MvPolynomial.X 1 - MvPolynomial.C (Q.value z), ?_, ?_⟩
          · simp only [map_sub, aeval_X, aeval_C, Matrix.cons_val_one, Matrix.cons_val_zero]
            exact sub_ne_zero.mpr hval_ne.symm
          · simp only [map_sub, aeval_X, aeval_C, Matrix.cons_val_one, Matrix.cons_val_zero, map_one]
            exact mul_inv_cancel₀ hne0
        have hQ_inv : Q.1 (z - algebraMap L M (Q.value z))⁻¹ ≤ 1 := hR_le_Q hinv_R
        have hQ_lt : Q.1 (z - algebraMap L M (Q.value z)) < 1 :=
          mem_fibre.mp ((Place.mem_fibre_iff Q).mpr ⟨hQz_le, rfl⟩)
        rw [map_inv₀] at hQ_inv
        have hmul := mul_le_mul_of_nonneg_left hQ_inv (bot_le : (0 : ℤᵐ⁰) ≤ Q.1 (z - algebraMap L M (Q.value z)))
        rw [mul_inv_cancel₀ (Q.1.ne_zero_iff.mpr hne0), mul_one] at hmul
        exact not_lt_of_ge hmul hQ_lt
      have hQP : Q = P := huniq Q hQ_y hQ_z
      rw [hQP] at hQ
      have hPs_lt : P.1 s < 1 := by
        apply P.valuation_ring_lt_one_iff.mp
        rwa [hQ]
      exact ne_of_lt hPs_lt hs_P1
    rcases hs_unit with ⟨u, hu⟩
    have hw_eq : w = (s * w) * (↑(u⁻¹) : S).1 := by
      have hu1 : s * (↑(u⁻¹) : S).1 = 1 := by
        have := congrArg (Subtype.val : S → M) u.mul_inv
        simpa [hu] using this
      calc w = (s * (↑(u⁻¹) : S).1) * w := by rw [hu1, one_mul]
        _ = (s * w) * (↑(u⁻¹) : S).1 := by ring
    rw [hw_eq]
    exact S.mul_mem (Algebra.subset_adjoin hsw_O0) (↑(u⁻¹) : S).2
  have hinv_unit : ∀ v ∈ R, P.1 v = 1 → v⁻¹ ∈ R := by
    intro v hv hv1
    rw [mem_localAt_adjoin_pair_iff hy hz] at hv ⊢
    rcases hv with ⟨H, K, hK_ne, heq⟩
    have hK_val1 : P.1 (MvPolynomial.aeval ![y, z] K) = 1 := by
      have hm := aeval_mem_fibre_two hy hz K
      exact le_antisymm (fibre.valuation_le_one hm)
        (le_of_not_gt ((P.valuation_lt_one_iff_of_mem_fibre hm).not.mpr hK_ne))
    have hH_val1 : P.1 (MvPolynomial.aeval ![y, z] H) = 1 := by
      rw [← heq, map_mul, hK_val1, hv1, mul_one]
    have hH_ne : MvPolynomial.aeval ![y0, z0] H ≠ 0 := by
      intro h0
      have hm := aeval_mem_fibre_two hy hz H
      rw [h0, mem_fibre, map_zero, sub_zero] at hm
      exact ne_of_lt hm hH_val1
    have hv_ne : v ≠ 0 := P.ne_zero_of_valuation_eq hv1
    refine ⟨K, H, hH_ne, ?_⟩
    rw [← heq, mul_assoc, mul_inv_cancel₀ hv_ne, mul_one]
  haveI : IsLocalRing R := IsLocalRing.of_nonunits_add (by
    intro a b ha hb hsum
    have hlt_of_nu : ∀ x : R, x ∈ nonunits R → P.1 x.1 < 1 := by
      intro x hx
      refine lt_of_le_of_ne (hR_le x.2) fun h1 => hx ?_
      refine isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, hinv_unit x.1 x.2 h1⟩, ?_⟩
      ext; exact mul_inv_cancel₀ (P.ne_zero_of_valuation_eq h1)
    have hlt : P.1 (a + b).1 < 1 :=
      lt_of_le_of_lt (P.1.map_add a.1 b.1) (max_lt (hlt_of_nu a ha) (hlt_of_nu b hb))
    rcases isUnit_iff_exists_inv.mp hsum with ⟨c, hc⟩
    have h1 : P.1 (a + b).1 * P.1 c.1 = 1 := by
      rw [← map_mul]; exact (congrArg P.1 (congrArg Subtype.val hc)).trans (map_one P.1)
    have hc_le : P.1 c.1 ≤ 1 := hR_le c.2
    have hlt1 : P.1 (a + b).1 * P.1 c.1 < 1 := by
      calc P.1 (a + b).1 * P.1 c.1 ≤ P.1 (a + b).1 * 1 := mul_le_mul_of_nonneg_left hc_le bot_le
        _ = P.1 (a + b).1 := mul_one _
        _ < 1 := hlt
    exact ne_of_lt hlt1 h1)
  let πR : R := ⟨y - algebraMap L M y0,
    le_localAt B P.ring (B.sub_mem (Algebra.subset_adjoin (Set.mem_insert y _)) (B.algebraMap_mem y0))⟩
  have hpiR_mem_max : πR ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨c, hc⟩
    have h1 : P.1 πR.1 * P.1 c.1 = 1 := by
      rw [← map_mul]; exact (congrArg P.1 (congrArg Subtype.val hc)).trans (map_one P.1)
    have hlt : P.1 πR.1 < 1 := mem_fibre.mp hy
    have hlt1 : P.1 πR.1 * P.1 c.1 < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hR_le c.2) bot_le) (by simpa using hlt)
    exact ne_of_lt hlt1 h1
  let N : Submodule R S := 1
  have htop_le : (⊤ : Submodule R S) ≤ N ⊔ IsLocalRing.maximalIdeal R • ⊤ := by
    intro w _
    have hwP : w.1 ∈ P.ring := hS_le_Pring w.2
    set c : L := P.value w.1
    set d : M := w.1 - algebraMap L M c
    have hd_lt : P.1 d < 1 := mem_fibre.mp ((Place.mem_fibre_iff P).mpr ⟨hwP, rfl⟩)
    have hquot_P : d / (y - algebraMap L M y0) ∈ P.ring := by
      by_cases hd0 : d = 0
      · rw [hd0, zero_div]; exact P.ring.zero_mem
      · have hord_d : 0 < P.ord d := (P.valuation_lt_one_iff hd0).mp hd_lt
        have hord_div : 0 ≤ P.ord (d / (y - algebraMap L M y0)) := by
          change 0 ≤ P.1.ord (d / (y - algebraMap L M y0))
          rw [P.1.ord_div hd0 hy_sub_ne]
          have hord_d' : 0 < P.1.ord d := hord_d
          have hord1' : P.1.ord (y - algebraMap L M y0) = 1 := hord1
          omega
        exact P.valuation_le_one_iff.mpr hord_div
    have hquot_S : d / (y - algebraMap L M y0) ∈ S := hPring_le_S hquot_P
    let qS : S := ⟨d / (y - algebraMap L M y0), hquot_S⟩
    let cS : S := algebraMap R S ⟨algebraMap L M c, R.algebraMap_mem c⟩
    have hw_eq : w = cS + πR • qS := by
      ext
      change w.1 = algebraMap L M c + (y - algebraMap L M y0) * (d / (y - algebraMap L M y0))
      rw [mul_div_cancel₀ _ hy_sub_ne]
      dsimp only [d]; ring
    rw [hw_eq]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Submodule.mem_one.mpr ⟨⟨algebraMap L M c, R.algebraMap_mem c⟩, rfl⟩
    · exact Submodule.smul_mem_smul hpiR_mem_max trivial
  have hN_top : N = ⊤ :=
    top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson_bot hS_fin.fg_top
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]) htop_le)
  have hz_quot_P : (z - algebraMap L M z0) / (y - algebraMap L M y0) ∈ P.ring := by
    by_cases hz0 : z - algebraMap L M z0 = 0
    · rw [hz0, zero_div]; exact P.ring.zero_mem
    · have hord_z : 0 < P.ord (z - algebraMap L M z0) := (P.valuation_lt_one_iff hz0).mp (mem_fibre.mp hz)
      have hord_div : 0 ≤ P.ord ((z - algebraMap L M z0) / (y - algebraMap L M y0)) := by
        change 0 ≤ P.1.ord ((z - algebraMap L M z0) / (y - algebraMap L M y0))
        rw [P.1.ord_div hz0 hy_sub_ne]
        have hord_z' : 0 < P.1.ord (z - algebraMap L M z0) := hord_z
        have hord1' : P.1.ord (y - algebraMap L M y0) = 1 := hord1
        omega
      exact P.valuation_le_one_iff.mpr hord_div
  have hz_quot_R : (z - algebraMap L M z0) / (y - algebraMap L M y0) ∈ R := by
    have hmemN : (⟨(z - algebraMap L M z0) / (y - algebraMap L M y0), hPring_le_S hz_quot_P⟩ : S) ∈ N := by
      rw [hN_top]; trivial
    rcases Submodule.mem_one.mp hmemN with ⟨r, hr⟩
    have heq : r.1 = (z - algebraMap L M z0) / (y - algebraMap L M y0) := congrArg (Subtype.val : S → M) hr
    exact heq ▸ r.2
  rw [mem_localAt_adjoin_pair_iff hy hz] at hz_quot_R
  rcases hz_quot_R with ⟨H, K, hK_ne, heq⟩
  have hF_zero : MvPolynomial.aeval ![y, z]
      (K * (MvPolynomial.X 1 - MvPolynomial.C z0) - H * (MvPolynomial.X 0 - MvPolynomial.C y0)) = 0 := by
    simp only [map_sub, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := congrArg (· * (y - algebraMap L M y0)) heq
    rw [mul_assoc, div_mul_cancel₀ _ hy_sub_ne] at h1
    linear_combination h1
  obtain ⟨Q, hQ⟩ := (hrel _).mp hF_zero
  have hpd := congrArg (fun p => MvPolynomial.aeval ![y0, z0] (MvPolynomial.pderiv 1 p)) hQ
  simp only [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), MvPolynomial.pderiv_C,
    sub_zero, mul_one, mul_zero, add_zero, zero_add, map_add, map_mul, aeval_X, aeval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply,
    sub_self, zero_mul, map_zero, hG0, hG_dy] at hpd
  exact hK_ne hpd

lemma singular_point_two_places_or_ramified {L M : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    [Field M] [Algebra L M] [IsFunctionField L M]
    {G : MvPolynomial (Fin 2) L} {y z : M}
    (hrel : ∀ p : MvPolynomial (Fin 2) L, MvPolynomial.aeval ![y, z] p = 0 ↔ G ∣ p)
    {y0 z0 : L}
    (hG0 : MvPolynomial.aeval ![y0, z0] G = 0)
    (hG_dx : MvPolynomial.aeval ![y0, z0] (MvPolynomial.pderiv 0 G) = 0)
    (hG_dy : MvPolynomial.aeval ![y0, z0] (MvPolynomial.pderiv 1 G) = 0) :
    (∃ P1 P2 : Place L M, P1 ≠ P2 ∧
      P1 ∈ fibre L y y0 ∧ P1 ∈ fibre L z z0 ∧
      P2 ∈ fibre L y y0 ∧ P2 ∈ fibre L z z0) ∨
    (∃ P : Place L M, P ∈ fibre L y y0 ∧ P ∈ fibre L z z0 ∧
      2 ≤ P.ord (y - algebraMap L M y0) ∧ 2 ≤ P.ord (z - algebraMap L M z0)) := by
  classical
  have hker : RingHom.ker (MvPolynomial.aeval ![y, z] : MvPolynomial (Fin 2) L →ₐ[L] M).toRingHom ≤
      RingHom.ker (MvPolynomial.aeval ![y0, z0] : MvPolynomial (Fin 2) L →ₐ[L] L).toRingHom := by
    intro p hp
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp ⊢
    obtain ⟨q, rfl⟩ := (hrel p).mp hp
    rw [map_mul, hG0, zero_mul]
  obtain ⟨P, hP_all⟩ := Curve.Place.chevalley_exists_mem_fibre
    (MvPolynomial.aeval ![y, z]) (MvPolynomial.aeval ![y0, z0]) hker
  have hyP : P ∈ fibre L y y0 := by simpa using hP_all (MvPolynomial.X 0)
  have hzP : P ∈ fibre L z z0 := by simpa using hP_all (MvPolynomial.X 1)
  by_cases htwo : ∃ Q : Place L M, Q ≠ P ∧ Q ∈ fibre L y y0 ∧ Q ∈ fibre L z z0
  · rcases htwo with ⟨Q, hne, hyQ, hzQ⟩
    exact Or.inl ⟨P, Q, hne.symm, hyP, hzP, hyQ, hzQ⟩
  · push Not at htwo
    have huniq : ∀ Q : Place L M, Q ∈ fibre L y y0 → Q ∈ fibre L z z0 → Q = P := fun Q hyQ hzQ =>
      by_contra fun hne => htwo Q hne hyQ hzQ
    right
    refine ⟨P, hyP, hzP, ?_, ?_⟩
    · by_contra hlt
      have hy_ne : y - algebraMap L M y0 ≠ 0 := by
        intro h0
        have hdvd : G ∣ MvPolynomial.X 0 - MvPolynomial.C y0 :=
          (hrel _).mp (by simpa using h0)
        rcases hdvd with ⟨q, hq⟩
        have hpd := congrArg (fun p => MvPolynomial.aeval ![y0, z0] (MvPolynomial.pderiv 0 p)) hq
        simp only [map_sub, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C, sub_zero, map_one,
          MvPolynomial.pderiv_mul, map_add, map_mul, hG0, hG_dx, zero_mul, add_zero] at hpd
        exact one_ne_zero hpd
      have hpos : 0 < P.ord (y - algebraMap L M y0) := (P.valuation_lt_one_iff hy_ne).mp (mem_fibre.mp hyP)
      have hord1 : P.ord (y - algebraMap L M y0) = 1 := by omega
      exact singular_unique_ord_one_false hrel hG0 hG_dy hyP hzP huniq hord1
    · by_contra hlt
      have hz_ne : z - algebraMap L M z0 ≠ 0 := by
        intro h0
        have hdvd : G ∣ MvPolynomial.X 1 - MvPolynomial.C z0 :=
          (hrel _).mp (by simpa using h0)
        rcases hdvd with ⟨q, hq⟩
        have hpd := congrArg (fun p => MvPolynomial.aeval ![y0, z0] (MvPolynomial.pderiv 1 p)) hq
        simp only [map_sub, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C, sub_zero, map_one,
          MvPolynomial.pderiv_mul, map_add, map_mul, hG0, hG_dy, zero_mul, add_zero] at hpd
        exact one_ne_zero hpd
      have hpos : 0 < P.ord (z - algebraMap L M z0) := (P.valuation_lt_one_iff hz_ne).mp (mem_fibre.mp hzP)
      have hord1 : P.ord (z - algebraMap L M z0) = 1 := by omega
      let sw : MvPolynomial (Fin 2) L := MvPolynomial.rename (Equiv.swap 0 1) G
      have hsw_rel : ∀ p : MvPolynomial (Fin 2) L, MvPolynomial.aeval ![z, y] p = 0 ↔ sw ∣ p := by
        intro p
        let p' := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p
        have hp_eq : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p' = p := by
          simp only [p', MvPolynomial.rename_rename]
          have hid : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id := by ext i; simp
          rw [hid, MvPolynomial.rename_id]; rfl
        have haeval : MvPolynomial.aeval ![z, y] p = MvPolynomial.aeval ![y, z] p' := by
          simp only [p', MvPolynomial.aeval_rename]
          have hcomp : ![y, z] ∘ Equiv.swap (0 : Fin 2) 1 = ![z, y] := by ext i; fin_cases i <;> rfl
          rw [hcomp]
        rw [haeval, hrel p']
        constructor
        · rintro ⟨q, hq⟩; refine ⟨MvPolynomial.rename (Equiv.swap 0 1) q, ?_⟩; rw [← hp_eq, hq, map_mul]
        · rintro ⟨q, hq⟩; refine ⟨MvPolynomial.rename (Equiv.swap 0 1) q, ?_⟩
          simp only [p', hq, map_mul, sw, MvPolynomial.rename_rename]
          have hid : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id := by ext i; simp
          rw [hid, MvPolynomial.rename_id]; rfl
      have hsw0 : MvPolynomial.aeval ![z0, y0] sw = 0 := by
        simp only [sw, MvPolynomial.aeval_rename]
        have hcomp : ![z0, y0] ∘ Equiv.swap (0 : Fin 2) 1 = ![y0, z0] := by ext i; fin_cases i <;> rfl
        rw [hcomp]; exact hG0
      have hsw_dy : MvPolynomial.aeval ![z0, y0] (MvPolynomial.pderiv 1 sw) = 0 := by
        have hpd : MvPolynomial.pderiv 1 sw = MvPolynomial.rename (Equiv.swap 0 1) (MvPolynomial.pderiv 0 G) := by
          simpa [sw] using MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 0 G
        rw [hpd, MvPolynomial.aeval_rename]
        have hcomp : ![z0, y0] ∘ Equiv.swap (0 : Fin 2) 1 = ![y0, z0] := by ext i; fin_cases i <;> rfl
        rw [hcomp]; exact hG_dx
      exact singular_unique_ord_one_false hsw_rel hsw0 hsw_dy
        hzP hyP (fun Q hzQ hyQ => huniq Q hyQ hzQ) hord1

end Conjectures.CenterManuscripts.ModelProjectionSingleBranch
