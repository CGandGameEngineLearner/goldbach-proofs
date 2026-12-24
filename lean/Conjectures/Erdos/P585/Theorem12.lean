import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.BernsteinChernoff
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.Sec4Sampling
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.SpectralBridge
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.Theorem12Cycles
import Conjectures.Erdos.P585.Theorem12Helpers

/-!
# Section 9: Completing the Proof of Theorem 1.2 (`Spec.Prop_Theorem12`)

This module assembles Lemmas 4.1, 5.1, 5.3, 5.4, 6.2, 7.1, 7.2, and 8.2
from Wang-Yu (`2612.05410v1`, pages 16-17) into `theorem12_of_lemmas : Spec.Prop_Theorem12`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open Conjectures.Erdos.P585.Spec

/-! ## Section 1: Flat 4-way Max Helpers -/

private lemma le_max4_1 {α : Type*} [LinearOrder α] (a b c d : α) :
    a ≤ max (max a b) (max c d) :=
  le_trans (le_max_left _ _) (le_max_left _ _)

private lemma le_max4_2 {α : Type*} [LinearOrder α] (a b c d : α) :
    b ≤ max (max a b) (max c d) :=
  le_trans (le_max_right _ _) (le_max_left _ _)

private lemma le_max4_3 {α : Type*} [LinearOrder α] (a b c d : α) :
    c ≤ max (max a b) (max c d) :=
  le_trans (le_max_left _ _) (le_max_right _ _)

private lemma le_max4_4 {α : Type*} [LinearOrder α] (a b c d : α) :
    d ≤ max (max a b) (max c d) :=
  le_trans (le_max_right _ _) (le_max_right _ _)

private def HasSigning54 {X : Type} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) [DecidableRel G.Adj]
    (L R : Set X) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (D C_54 : ℝ) : Prop :=
  ∃ σ : X → X → ℝ,
    (∀ u v : X, σ u v = σ v u) ∧
    (∀ u v : X, G.Adj u v → σ u v = 1 ∨ σ u v = -1) ∧
    (∀ f : X → ℝ,
      |(1 / 2 : ℝ) * ∑ x : X, ∑ y ∈ G.neighborFinset x, σ x y * (f x - f y) ^ 2| ≤
        (1 / 100 : ℝ) * dirichletEnergy G f) ∧
    (∀ S : Finset X,
      |∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x, σ x y| ≤
        C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D *
          ((cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ)))

/-! ## Section 2: Modular Assembly Steps (Steps 2, 3, 5, 6) -/

/-- Step 2a-2b: Balance the sampled subset `U₀` via `h53` to obtain `U ⊆ U₀` satisfying `(9.1)`,
`(P)`, `(B)` with error `1 / 25`, balance `|U ∩ L| = |U ∩ R|`, and degree cap `≤ 2 q d`. -/
private lemma step2a_balance_U
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    {d : ℕ} {T q ν_41 ρ C_P_U0 C_P_U C_53 M_g_53 : ℝ}
    (hd16 : 16 ≤ d) (hq_pos : 0 < q) (hγH_le : (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ 1 / 100)
    (hd16_rpow : (d : ℝ) ^ (-(1 / 16 : ℝ)) ≤ 1 / 100)
    (hρ_small : ρ ≤ 1 / 16)
    (h4_le_rho : 4 * (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ ρ / 2)
    (h53_gamma : C_53 * ρ * Real.log (q * (d : ℝ)) ≤ 1 / 25)
    (hcardV : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hgirth_53 : girthGt H (Nat.ceil (M_g_53 * Real.log T)))
    (hB_H : ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))))
    (hdeg_H_half : ∀ x : V, (1 / 2 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧
      (H.degree x : ℝ) ≤ 2 * (d : ℝ))
    (hpos_deg : ∀ x : V, 0 < H.degree x)
    (U₀ : Finset V) (hU₀_ne : U₀.Nonempty)
    (hU₀_deg : ∀ x : V,
      |(∑ _y ∈ H.neighborFinset x ∩ U₀, (1 : ℝ) / q) - (H.degree x : ℝ)| ≤
        (d : ℝ) ^ (-(1 / 16 : ℝ)) * (H.degree x : ℝ))
    (hU₀_P : ConditionP (induceFinset H U₀) C_P_U0 T)
    (hU₀_loc : ∀ g ∈ spectralSubspace H ν_41,
      (∑ x ∈ U₀, localDirichlet H x g) ≤ 4 * q * dirichletEnergy H g)
    (hU₀_en : ∀ g ∈ spectralSubspace H ν_41,
      dirichletEnergy (induceFinset H U₀) (fun x => g x.1) ≤ 2 * q ^ 2 * dirichletEnergy H g)
    (h53_U0 :
      letI : Nonempty U₀ := hU₀_ne.to_subtype
      ∀ extraRows : Finset (Finset U₀),
        (Fintype.card U₀ : ℝ) ≤ Real.exp T →
        ((BlockPartition.singletons hbip).induce U₀).SatisfiesCycleCond
          (Nat.ceil (M_g_53 * Real.log T)) →
        ConditionP (induceFinset H U₀) C_P_U0 T →
        (∀ x : U₀, |((induceFinset H U₀).degree x : ℝ) / (q * (d : ℝ)) - 1| ≤ ρ / 2) →
        (∀ A ∈ extraRows, (1 / 4 : ℝ) * (q * (d : ℝ)) ≤ (A.card : ℝ) ∧
          (A.card : ℝ) ≤ 4 * (q * (d : ℝ))) →
        (∀ x : U₀, ((extraRows.filter (fun A => x ∈ A)).card : ℝ) ≤ (2 / q) * (q * (d : ℝ))) →
        ∃ W_U : Finset U₀,
          W_U.Nonempty ∧
          ConditionP (induceFinset (induceFinset H U₀) W_U) C_P_U T ∧
          ConditionB (induceFinset (induceFinset H U₀) W_U)
            (induceLeft (induceLeft L U₀) W_U) (induceRight (induceRight R U₀) W_U)
            (q * (d : ℝ)) (C_53 * ρ * Real.log (q * (d : ℝ))) ∧
          (∀ x : U₀, (((induceFinset H U₀).neighborFinset x \ W_U).card : ℝ) ≤
            4 * ρ * ((induceFinset H U₀).degree x : ℝ)) ∧
          (∀ A ∈ extraRows, ((A \ W_U).card : ℝ) ≤ 4 * ρ * (A.card : ℝ)) ∧
          (∀ g ∈ spectralSubspace (induceFinset H U₀) ν_41,
            (∑ x ∈ Finset.univ \ W_U, localDirichlet (induceFinset H U₀) x g) ≤
              8 * ρ * dirichletEnergy (induceFinset H U₀) g)) :
    ∃ U : Finset V,
      U.Nonempty ∧
      ConditionP (induceFinset H U) C_P_U T ∧
      ConditionB (induceFinset H U) (induceLeft L U) (induceRight R U) (q * (d : ℝ)) (1 / 25) ∧
      (∀ x : V, q / 2 ≤ rwMass H 1 x U ∧ rwMass H 1 x U ≤ 2 * q) ∧
      (∀ x ∉ U, ∃ y ∈ U, H.Adj x y) ∧
      (∀ g ∈ spectralSubspace H ν_41,
        ∑ x ∈ U, localDirichlet H x g ≤ 4 * q * dirichletEnergy H g) ∧
      (∀ g ∈ spectralSubspace H ν_41,
        dirichletEnergy (induceFinset H U) (fun x => g x.1) ≤ 2 * q ^ 2 * dirichletEnergy H g) ∧
      (U.filter (· ∈ L)).card = (U.filter (· ∈ R)).card ∧
      (∀ x ∈ U, ((H.neighborFinset x ∩ U).card : ℝ) ≤ 2 * q * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hqd_pos : 0 < q * (d : ℝ) := mul_pos hq_pos hd_pos
  have hU₀_nbhd_bound : ∀ x : V,
      |((H.neighborFinset x ∩ U₀).card : ℝ) - q * (H.degree x : ℝ)| ≤
        (d : ℝ) ^ (-(1 / 16 : ℝ)) * q * (H.degree x : ℝ) := by
    intro x
    have h1 := hU₀_deg x
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hq_pos.le
    have hrew : |((H.neighborFinset x ∩ U₀).card : ℝ) - q * (H.degree x : ℝ)| =
        q * |((H.neighborFinset x ∩ U₀).card : ℝ) * (1 / q) - (H.degree x : ℝ)| := by
      have hmul_eq : ((H.neighborFinset x ∩ U₀).card : ℝ) - q * (H.degree x : ℝ) =
          q * (((H.neighborFinset x ∩ U₀).card : ℝ) * (1 / q) - (H.degree x : ℝ)) := by
        field_simp [hq_pos.ne']
      rw [hmul_eq, abs_mul, abs_of_pos hq_pos]
    rw [hrew]
    linarith [show q * ((d : ℝ) ^ (-(1 / 16 : ℝ)) * (H.degree x : ℝ)) =
      (d : ℝ) ^ (-(1 / 16 : ℝ)) * q * (H.degree x : ℝ) by ring]
  have hU₀_indeg_eq : ∀ x : U₀,
      ((induceFinset H U₀).degree x : ℝ) = ((H.neighborFinset x.1 ∩ U₀).card : ℝ) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast Finset.card_bij (fun (y : U₀) _ => y.1)
      (fun y hy => Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x.1 y.1).mpr
        (((induceFinset H U₀).mem_neighborFinset x y).mp hy), y.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_inter.mp hy).2⟩,
        ((induceFinset H U₀).mem_neighborFinset x ⟨y, (Finset.mem_inter.mp hy).2⟩).mpr
          ((H.mem_neighborFinset x.1 y).mp (Finset.mem_inter.mp hy).1), rfl⟩)
  have hU₀_reg : ∀ x : U₀, |((induceFinset H U₀).degree x : ℝ) / (q * (d : ℝ)) - 1| ≤ ρ / 2 := by
    intro x
    rw [hU₀_indeg_eq x]
    have hdb := ConditionB.degree_bounds hbip (Real.rpow_nonneg hd_pos.le _) (by linarith) hB_H x.1
    have hH_rel : |(H.degree x.1 : ℝ) / (d : ℝ) - 1| ≤ 2 * (d : ℝ) ^ (-(1 / 40 : ℝ)) := by
      have h1 : 1 - (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ (H.degree x.1 : ℝ) / (d : ℝ) := by
        have hinv : 1 - (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ 1 / (1 + (d : ℝ) ^ (-(1 / 40 : ℝ))) := by
          rw [le_div_iff₀ (by linarith [Real.rpow_nonneg hd_pos.le (-(1 / 40 : ℝ))])]
          nlinarith [sq_nonneg ((d : ℝ) ^ (-(1 / 40 : ℝ)))]
        have h2 : 1 / (1 + (d : ℝ) ^ (-(1 / 40 : ℝ))) ≤ (H.degree x.1 : ℝ) / (d : ℝ) := by
          rw [div_le_div_iff₀ (by linarith [Real.rpow_nonneg hd_pos.le (-(1 / 40 : ℝ))]) hd_pos]
          have := (div_le_iff₀ (by linarith [Real.rpow_nonneg hd_pos.le (-(1 / 40 : ℝ))])).mp hdb.1
          linarith
        linarith
      have h2 : (H.degree x.1 : ℝ) / (d : ℝ) ≤ 1 + 2 * (d : ℝ) ^ (-(1 / 40 : ℝ)) := by
        have hinv : 1 / (1 - (d : ℝ) ^ (-(1 / 40 : ℝ))) ≤ 1 + 2 * (d : ℝ) ^ (-(1 / 40 : ℝ)) := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [Real.rpow_nonneg hd_pos.le (-(1 / 40 : ℝ))]
        have hhi : (H.degree x.1 : ℝ) / (d : ℝ) ≤ 1 / (1 - (d : ℝ) ^ (-(1 / 40 : ℝ))) := by
          rw [div_le_div_iff₀ hd_pos (by linarith)]
          have := (le_div_iff₀ (by linarith)).mp hdb.2
          linarith
        linarith
      rw [abs_le]
      constructor <;> linarith [Real.rpow_nonneg hd_pos.le (-(1 / 40 : ℝ))]
    have hnb := hU₀_nbhd_bound x.1
    have hdiv := div_le_div_of_nonneg_right hnb hqd_pos.le
    have hdiv_eq : |((H.neighborFinset x.1 ∩ U₀).card : ℝ) / (q * (d : ℝ)) -
          (H.degree x.1 : ℝ) / (d : ℝ)| =
        |((H.neighborFinset x.1 ∩ U₀).card : ℝ) - q * (H.degree x.1 : ℝ)| / (q * (d : ℝ)) := by
      have h1 : ((H.neighborFinset x.1 ∩ U₀).card : ℝ) / (q * (d : ℝ)) - (H.degree x.1 : ℝ) / (d : ℝ) =
          (((H.neighborFinset x.1 ∩ U₀).card : ℝ) - q * (H.degree x.1 : ℝ)) / (q * (d : ℝ)) := by
        field_simp [hq_pos.ne', hd_pos.ne']
      rw [h1, abs_div, abs_of_pos hqd_pos]
    have hrew2 : (d : ℝ) ^ (-(1 / 16 : ℝ)) * q * (H.degree x.1 : ℝ) / (q * (d : ℝ)) ≤
        2 * (d : ℝ) ^ (-(1 / 40 : ℝ)) := by
      have h1 : (d : ℝ) ^ (-(1 / 16 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 40 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d)) (by norm_num)
      have h2 : (H.degree x.1 : ℝ) / (d : ℝ) ≤ 2 := (div_le_iff₀ hd_pos).mpr (hdeg_H_half x.1).2
      have h3 : (d : ℝ) ^ (-(1 / 16 : ℝ)) * q * (H.degree x.1 : ℝ) / (q * (d : ℝ)) =
          (d : ℝ) ^ (-(1 / 16 : ℝ)) * ((H.degree x.1 : ℝ) / (d : ℝ)) := by
        field_simp [hq_pos.ne', hd_pos.ne']
      rw [h3]
      nlinarith [Real.rpow_nonneg hd_pos.le (-(1 / 16 : ℝ))]
    have htri : |((H.neighborFinset x.1 ∩ U₀).card : ℝ) / (q * (d : ℝ)) - 1| ≤
        4 * (d : ℝ) ^ (-(1 / 40 : ℝ)) := by
      have hsub : ((H.neighborFinset x.1 ∩ U₀).card : ℝ) / (q * (d : ℝ)) - 1 =
          (((H.neighborFinset x.1 ∩ U₀).card : ℝ) / (q * (d : ℝ)) - (H.degree x.1 : ℝ) / (d : ℝ)) +
          ((H.degree x.1 : ℝ) / (d : ℝ) - 1) := by ring
      rw [hsub]
      exact le_trans (abs_add_le _ _) (by linarith)
    exact le_trans htri h4_le_rho
  have : Nonempty U₀ := hU₀_ne.to_subtype
  let rowAt : V → Finset U₀ := fun x => Finset.univ.filter (fun y : U₀ => H.Adj x y.1)
  let extraRows_U0 : Finset (Finset U₀) := Finset.univ.image rowAt
  have hrow_card : ∀ x : V, (rowAt x).card = (H.neighborFinset x ∩ U₀).card := fun x => by
    refine Finset.card_bij (fun (y : U₀) _ => y.1) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x y.1).mpr (Finset.mem_filter.mp hy).2, y.2⟩
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro y hy
      have hy' := Finset.mem_inter.mp hy
      exact ⟨⟨y, hy'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.mem_neighborFinset x y).mp hy'.1⟩, rfl⟩
  have hcard_U0 : (Fintype.card U₀ : ℝ) ≤ Real.exp T := by
    have hle : (Fintype.card U₀ : ℝ) ≤ (Fintype.card V : ℝ) := by
      rw [Fintype.card_coe]; exact_mod_cast Finset.card_le_univ U₀
    exact le_trans hle hcardV
  have hbp_U0 : ((BlockPartition.singletons hbip).induce U₀).SatisfiesCycleCond
      (Nat.ceil (M_g_53 * Real.log T)) := by
    refine BlockPartition.SatisfiesCycleCond.of_no_short_cycle _ ?_
    intro u p hp
    have hmap : (p.map (SimpleGraph.Embedding.induce (U₀ : Set V)).toHom).IsCycle :=
      hp.map Subtype.val_injective
    have hgt := hgirth_53 _ _ hmap
    rwa [SimpleGraph.Walk.length_map] at hgt
  obtain ⟨W_U, hW_U_ne, hWU_P, hWU_B, _, hWU_rows, _⟩ :=
    h53_U0 extraRows_U0 hcard_U0 hbp_U0 hU₀_P hU₀_reg
      (fun A hA => by
        rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
        rw [hrow_card x]
        have hnb := abs_le.mp (hU₀_nbhd_bound x)
        have hd_x := hdeg_H_half x
        have hmul_le : (d : ℝ) ^ (-(1 / 16 : ℝ)) * q * (H.degree x : ℝ) ≤
            (1 / 100 : ℝ) * (q * (H.degree x : ℝ)) := by
          have hqdeg_nn : 0 ≤ q * (H.degree x : ℝ) := mul_nonneg hq_pos.le (Nat.cast_nonneg _)
          nlinarith
        constructor <;> nlinarith)
      (fun y => by
        have hsub : extraRows_U0.filter (fun A => y ∈ A) ⊆
            (H.neighborFinset y.1).image rowAt := by
          intro A hA
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨x, _, rfl⟩
          have hxy : H.Adj x y.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).2).2
          exact Finset.mem_image.mpr ⟨x, (H.mem_neighborFinset y.1 x).mpr hxy.symm, rfl⟩
        have hle1 : ((extraRows_U0.filter (fun A => y ∈ A)).card : ℝ) ≤ (H.degree y.1 : ℝ) := by
          rw [← H.card_neighborFinset_eq_degree]
          exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_image_le
        have h2d : (H.degree y.1 : ℝ) ≤ (2 / q) * (q * (d : ℝ)) := by
          have : (2 / q) * (q * (d : ℝ)) = 2 * (d : ℝ) := by field_simp [hq_pos.ne']
          rw [this]; exact (hdeg_H_half y.1).2
        exact le_trans hle1 h2d)
  let U : Finset V := W_U.map ⟨Subtype.val, Subtype.val_injective⟩
  have hU_sub : U ⊆ U₀ := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  have hU_ne : U.Nonempty := hW_U_ne.map
  obtain ⟨hU_P, hU_B_raw⟩ := transport_induce_subset H L R U₀ W_U hWU_P hWU_B
  have hU_B : ConditionB (induceFinset H U) (induceLeft L U) (induceRight R U) (q * (d : ℝ)) (1 / 25) :=
    hU_B_raw.mono_gamma h53_gamma
  have hU_mass : ∀ x : V, q / 2 ≤ rwMass H 1 x U ∧ rwMass H 1 x U ≤ 2 * q := by
    intro x
    rw [t12_rwMass_one_eq_card_div_deg]
    have hdx_pos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hpos_deg x)
    have hnb := abs_le.mp (hU₀_nbhd_bound x)
    have hmul_le : (d : ℝ) ^ (-(1 / 16 : ℝ)) * q * (H.degree x : ℝ) ≤
        (1 / 100 : ℝ) * (q * (H.degree x : ℝ)) := by
      have hqdeg_nn : 0 ≤ q * (H.degree x : ℝ) := mul_nonneg hq_pos.le (Nat.cast_nonneg _)
      nlinarith
    have hloss := hWU_rows (rowAt x) (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    have hcard_inter : (H.neighborFinset x ∩ U).card = (rowAt x ∩ W_U).card := by
      refine Finset.card_bij (fun y hy => (⟨y, hU_sub (Finset.mem_inter.mp hy).2⟩ : U₀)) ?_ ?_ ?_
      · intro y hy
        have hy' := Finset.mem_inter.mp hy
        refine Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.mem_neighborFinset x y).mp hy'.1⟩, ?_⟩
        rcases Finset.mem_map.mp hy'.2 with ⟨z, hzW, hzy⟩
        have : (⟨y, hU_sub hy'.2⟩ : U₀) = z := Subtype.ext hzy.symm
        exact this ▸ hzW
      · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
      · intro z hz
        have hz' := Finset.mem_inter.mp hz
        exact ⟨z.1, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x z.1).mpr (Finset.mem_filter.mp hz'.1).2,
          Finset.mem_map.mpr ⟨z, hz'.2, rfl⟩⟩, Subtype.ext rfl⟩
    have hsplit_row : ((rowAt x \ W_U).card : ℝ) + ((rowAt x ∩ W_U).card : ℝ) = ((rowAt x).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_inter (rowAt x) W_U
    rw [hcard_inter]
    constructor
    · rw [le_div_iff₀ hdx_pos]
      rw [hrow_card x] at hloss hsplit_row
      nlinarith
    · rw [div_le_iff₀ hdx_pos]
      have hle_U0 : ((rowAt x ∩ W_U).card : ℝ) ≤ ((H.neighborFinset x ∩ U₀).card : ℝ) := by
        rw [← hrow_card x]
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      nlinarith
  have hU_nbhd_exists : ∀ x ∉ U, ∃ y ∈ U, H.Adj x y := by
    intro x _
    have hlo := (hU_mass x).1
    rw [t12_rwMass_one_eq_card_div_deg] at hlo
    have hpos_card : 0 < (H.neighborFinset x ∩ U).card := by
      by_contra h0
      have hcard0 : (H.neighborFinset x ∩ U).card = 0 := by omega
      rw [hcard0, Nat.cast_zero, zero_div] at hlo
      linarith
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos_card
    exact ⟨y, (Finset.mem_inter.mp hy).2, (H.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy).1⟩
  have hU_loc : ∀ g ∈ spectralSubspace H ν_41,
      ∑ x ∈ U, localDirichlet H x g ≤ 4 * q * dirichletEnergy H g := fun g hg =>
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun x _ _ => localDirichlet_nonneg H x g)
      (hU₀_loc g hg)
  have hU_en : ∀ g ∈ spectralSubspace H ν_41,
      dirichletEnergy (induceFinset H U) (fun x => g x.1) ≤ 2 * q ^ 2 * dirichletEnergy H g := by
    intro g hg
    have hle : dirichletEnergy (induceFinset H U) (fun x => g x.1) ≤
        dirichletEnergy (induceFinset H U₀) (fun x => g x.1) := by
      unfold dirichletEnergy localDirichlet
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h1 : ∀ A : Finset V,
          ∑ x : A, ∑ y ∈ (induceFinset H A).neighborFinset x, (g x.1 - g y.1) ^ 2 =
            ∑ x ∈ A, ∑ y ∈ H.neighborFinset x ∩ A, (g x - g y) ^ 2 := fun A => by
        rw [← Finset.sum_coe_sort A]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_bij (fun (y : A) _ => y.1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro y hy
          exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x.1 y.1).mpr
            (((induceFinset H A).mem_neighborFinset x y).mp hy), y.2⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro y hy
          have hy' := Finset.mem_inter.mp hy
          exact ⟨⟨y, hy'.2⟩, ((induceFinset H A).mem_neighborFinset x ⟨y, hy'.2⟩).mpr
            ((H.mem_neighborFinset x.1 y).mp hy'.1), rfl⟩
      rw [h1 U, h1 U₀]
      refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.inter_subset_inter_left hU_sub) fun _ _ _ => sq_nonneg _) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact le_trans hle (hU₀_en g hg)
  have hbip_U : BipartiteParts (induceFinset H U) (induceLeft L U) (induceRight R U) := hbip.induce U
  have hU_bal : (U.filter (· ∈ L)).card = (U.filter (· ∈ R)).card := by
    have hsub := ConditionB.card_left_eq_card_right hbip_U hqd_pos hU_B
    have hL : (Finset.univ.filter (· ∈ induceLeft L U)).card = (U.filter (· ∈ L)).card :=
      Finset.card_bij (fun (x : U) _ => x.1)
        (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    have hR : (Finset.univ.filter (· ∈ induceRight R U)).card = (U.filter (· ∈ R)).card :=
      Finset.card_bij (fun (x : U) _ => x.1)
        (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    rw [← hL, ← hR]; exact hsub
  have hDelta_U : ∀ x ∈ U, ((H.neighborFinset x ∩ U).card : ℝ) ≤ 2 * q * (d : ℝ) := by
    intro x hx
    have hdb := (ConditionB.degree_bounds hbip_U (by norm_num) (by norm_num) hU_B ⟨x, hx⟩).2
    have hdeg_eq : ((induceFinset H U).degree ⟨x, hx⟩ : ℝ) = ((H.neighborFinset x ∩ U).card : ℝ) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast Finset.card_bij (fun (y : U) _ => y.1)
        (fun y hy => Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x y.1).mpr
          (((induceFinset H U).mem_neighborFinset ⟨x, hx⟩ y).mp hy), y.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_inter.mp hy).2⟩,
          ((induceFinset H U).mem_neighborFinset ⟨x, hx⟩ ⟨y, (Finset.mem_inter.mp hy).2⟩).mpr
            ((H.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy).1), rfl⟩)
    rw [← hdeg_eq]
    have h1 : q * (d : ℝ) / (1 - (1 / 25 : ℝ)) ≤ 2 * q * (d : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    exact le_trans hdb h1
  exact ⟨U, hU_ne, hU_P, hU_B, hU_mass, hU_nbhd_exists, hU_loc, hU_en, hU_bal, hDelta_U⟩

/-- Step 2c-2e: Bisect `H[U]` twice via `h54` into `H₁`, `H₂a`, `H₂b`, extract a perfect
matching `M ≤ H₂a`, and build base paths `P_base` via `h62` part (i). -/
private lemma step2b_bisect_and_base_paths
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    {d : ℕ} {T q C_P_U C_54 C_P_62 M_g_U1 M_g_U2 M_g_62 : ℝ}
    (hd16 : 16 ≤ d) (hq_pos : 0 < q) (hq_le1 : q ≤ 1)
    (h1_le_62 : 1 ≤ C_P_62) (h16_le_62 : 16 * C_P_U ≤ C_P_62)
    (h54_U1_err : C_54 * (q * (d : ℝ)) ^ (-(1 / 20 : ℝ)) * Real.log (q * (d : ℝ)) ≤ 1 / 100)
    (h54_U2_err : C_54 * (q * (d : ℝ) / 2) ^ (-(1 / 20 : ℝ)) * Real.log (q * (d : ℝ) / 2) ≤ 1 / 100)
    (hcardV : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hgirth_U1 : girthGt H (Nat.ceil (M_g_U1 * Real.log T)))
    (hgirth_U2 : girthGt H (Nat.ceil (M_g_U2 * Real.log T)))
    (hgirth_62 : girthGt H (Nat.ceil (M_g_62 * Real.log T)))
    (hP_H : ConditionP H 1 T)
    (hB_H : ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))))
    (hdeg_H_half : ∀ x : V, (1 / 2 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧
      (H.degree x : ℝ) ≤ 2 * (d : ℝ))
    (hpos_deg : ∀ x : V, 0 < H.degree x)
    (U : Finset V) (hU_ne : U.Nonempty)
    (hU_bal : (U.filter (· ∈ L)).card = (U.filter (· ∈ R)).card)
    (hU_P : ConditionP (induceFinset H U) C_P_U T)
    (hU_B : ConditionB (induceFinset H U) (induceLeft L U) (induceRight R U) (q * (d : ℝ)) (1 / 25))
    (h54_U1_U :
      ∀ (G : SimpleGraph U) [DecidableRel G.Adj]
        (bp : BlockPartition G (induceLeft L U) (induceRight R U) 1),
        (Fintype.card U : ℝ) ≤ Real.exp T →
        bp.SatisfiesCycleCond (Nat.ceil (M_g_U1 * Real.log T)) →
        ConditionP G C_P_U T →
        (∀ x : U, (q * (d : ℝ)) / 4 ≤ (G.degree x : ℝ) ∧ (G.degree x : ℝ) ≤ 4 * (q * (d : ℝ))) →
        HasSigning54 G (induceLeft L U) (induceRight R U) (q * (d : ℝ)) C_54)
    (h54_U2_U :
      ∀ (G : SimpleGraph U) [DecidableRel G.Adj]
        (bp : BlockPartition G (induceLeft L U) (induceRight R U) 1),
        (Fintype.card U : ℝ) ≤ Real.exp T →
        bp.SatisfiesCycleCond (Nat.ceil (M_g_U2 * Real.log T)) →
        ConditionP G (4 * C_P_U) T →
        (∀ x : U, (q * (d : ℝ) / 2) / 4 ≤ (G.degree x : ℝ) ∧
          (G.degree x : ℝ) ≤ 4 * (q * (d : ℝ) / 2)) →
        HasSigning54 G (induceLeft L U) (induceRight R U) (q * (d : ℝ) / 2) C_54)
    (h62_U :
      ∀ (M J : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel J.Adj] (D_J : ℝ),
        BipartiteParts H L R →
        (Fintype.card V : ℝ) ≤ Real.exp T →
        girthGt H (Nat.ceil (M_g_62 * Real.log T)) →
        ConditionP H C_P_62 T →
        ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))) →
        U.Nonempty →
        M ≤ induceFinset H U →
        J ≤ induceFinset H U →
        EdgeDisjoint M J →
        IsPerfectMatching M →
        (q / 4) * (d : ℝ) ≤ D_J → D_J ≤ 1 * (d : ℝ) →
        ConditionP J C_P_62 T →
        ConditionB J (induceLeft L U) (induceRight R U) D_J (1 / 2) →
        ∃ (F : SimpleGraph U) (_ : DecidableRel F.Adj),
          M ≤ F ∧ F ≤ M ⊔ J ∧ IsLinearForest F ∧
          (∀ x : U, (Finset.univ.filter (fun y : U => F.Reachable x y)).card ≤ (sec6_K d T) ^ 9) ∧
          (∀ (x : V) (u v : U),
            u.1 ∈ ballFinset H x (20 * sec6_ell d T) →
            v.1 ∈ ballFinset H x (20 * sec6_ell d T) →
            F.Reachable u v →
            ∀ (p : F.Walk u v), p.IsPath →
              ∀ w ∈ p.support, w.1 ∈ ballFinset H x (20 * sec6_ell d T)) ∧
          rwMassLe H (sec6_ell d T) ((endSet F).map ⟨Subtype.val, Subtype.val_injective⟩)
            (((sec6_K d T : ℝ)) ^ (-7 : ℤ))) :
    ∃ (H₁ M P_base : SimpleGraph U) (_ : DecidableRel H₁.Adj) (_ : DecidableRel M.Adj)
      (_ : DecidableRel P_base.Adj) (s : ℕ),
      let P₀ : Finset V := (endSet P_base).map ⟨Subtype.val, Subtype.val_injective⟩
      H₁ ≤ induceFinset H U ∧
      ConditionP H₁ (4 * C_P_U) T ∧
      ConditionB H₁ (induceLeft L U) (induceRight R U) (q * (d : ℝ) / 2) (1 / 15) ∧
      M ≤ P_base ∧
      P_base ≤ induceFinset H U ∧
      EdgeDisjoint P_base H₁ ∧
      IsPerfectMatching M ∧
      IsLinearForest P_base ∧
      (∀ x : U, (Finset.univ.filter (fun y : U => P_base.Reachable x y)).card ≤
        (sec6_K d T) ^ 9) ∧
      (∀ (x : V) (u v : U),
        u.1 ∈ ballFinset H x (20 * sec6_ell d T) →
        v.1 ∈ ballFinset H x (20 * sec6_ell d T) →
        P_base.Reachable u v →
        ∀ (p : P_base.Walk u v), p.IsPath →
          ∀ w ∈ p.support, w.1 ∈ ballFinset H x (20 * sec6_ell d T)) ∧
      rwMassLe H (sec6_ell d T) P₀ (((sec6_K d T : ℝ)) ^ (-7 : ℤ)) ∧
      1 ≤ s ∧ P₀.card = 2 * s ∧
      signedCardInt (fun x => if x ∈ L then (1 : ℤ) else -1) P₀ = 0 ∧
      (s : ℝ) ≤ 2 * (Fintype.card V : ℝ) * ((sec6_K d T : ℝ)) ^ (-7 : ℤ) := by
  have : Nonempty U := hU_ne.to_subtype
  have hbip_U : BipartiteParts (induceFinset H U) (induceLeft L U) (induceRight R U) := hbip.induce U
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hqd_pos : 0 < q * (d : ℝ) := mul_pos hq_pos hd_pos
  have hcard_U : (Fintype.card U : ℝ) ≤ Real.exp T := by
    rw [Fintype.card_coe]; exact le_trans (by exact_mod_cast Finset.card_le_univ U) hcardV
  have hbp_U1 : (BlockPartition.singletons hbip_U).SatisfiesCycleCond
      (Nat.ceil (M_g_U1 * Real.log T)) := by
    refine BlockPartition.SatisfiesCycleCond.of_no_short_cycle _ ?_
    intro u p hp
    have hmap : (p.map (SimpleGraph.Embedding.induce (U : Set V)).toHom).IsCycle :=
      hp.map Subtype.val_injective
    have hgt := hgirth_U1 _ _ hmap
    rwa [SimpleGraph.Walk.length_map] at hgt
  obtain ⟨σ1, hσ1_symm, hσ1_pm, hσ1_dir, hσ1_cut⟩ :=
    h54_U1_U (induceFinset H U) (BlockPartition.singletons hbip_U) hcard_U hbp_U1 hU_P
      (fun u => by
        have hdb := ConditionB.degree_bounds hbip_U (by norm_num) (by norm_num) hU_B u
        constructor
        · have h1 : q * (d : ℝ) / 4 ≤ q * (d : ℝ) / (1 + (1 / 25 : ℝ)) := by
            rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
          exact le_trans h1 hdb.1
        · have h2 : q * (d : ℝ) / (1 - (1 / 25 : ℝ)) ≤ 4 * (q * (d : ℝ)) := by
            rw [div_le_iff₀ (by norm_num)]; linarith
          exact le_trans hdb.2 h2)
  obtain ⟨H₁, H₂, _, _, hH₁_le, hH₂_le, hH12_disj, hH₁_P, hH₂_P, hH₁_B_raw, hH₂_B_raw⟩ :=
    bisect_of_signing (induceFinset H U) (induceLeft L U) (induceRight R U) hbip_U
      (by norm_num) hU_P hU_B h54_U1_err σ1 hσ1_symm hσ1_pm hσ1_dir hσ1_cut
  have hH₁_B : ConditionB H₁ (induceLeft L U) (induceRight R U) (q * (d : ℝ) / 2) (1 / 15) :=
    hH₁_B_raw.mono_gamma (by norm_num)
  have hH₂_B : ConditionB H₂ (induceLeft L U) (induceRight R U) (q * (d : ℝ) / 2) (1 / 15) :=
    hH₂_B_raw.mono_gamma (by norm_num)
  have hbp_U2 : (BlockPartition.singletons (hbip_U.mono hH₂_le)).SatisfiesCycleCond
      (Nat.ceil (M_g_U2 * Real.log T)) := by
    refine BlockPartition.SatisfiesCycleCond.of_no_short_cycle _ ?_
    intro u p hp
    have hmap : ((p.mapLe hH₂_le).map (SimpleGraph.Embedding.induce (U : Set V)).toHom).IsCycle :=
      ((SimpleGraph.Walk.isCycle_mapLe hH₂_le).2 hp).map Subtype.val_injective
    have hgt := hgirth_U2 _ _ hmap
    rwa [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_mapLe] at hgt
  obtain ⟨σ2, hσ2_symm, hσ2_pm, hσ2_dir, hσ2_cut⟩ :=
    h54_U2_U H₂ (BlockPartition.singletons (hbip_U.mono hH₂_le)) hcard_U hbp_U2 hH₂_P
      (fun u => by
        have hdb := ConditionB.degree_bounds (hbip_U.mono hH₂_le) (by norm_num) (by norm_num) hH₂_B u
        constructor
        · have h1 : (q * (d : ℝ) / 2) / 4 ≤ (q * (d : ℝ) / 2) / (1 + (1 / 15 : ℝ)) := by
            rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
          exact le_trans h1 hdb.1
        · have h2 : (q * (d : ℝ) / 2) / (1 - (1 / 15 : ℝ)) ≤ 4 * (q * (d : ℝ) / 2) := by
            rw [div_le_iff₀ (by norm_num)]; linarith
          exact le_trans hdb.2 h2)
  obtain ⟨H₂a, H₂b, _, _, hH₂a_le, hH₂b_le, hH2ab_disj, _, hH₂b_P, hH₂a_B_raw, hH₂b_B_raw⟩ :=
    bisect_of_signing H₂ (induceLeft L U) (induceRight R U) (hbip_U.mono hH₂_le)
      (by norm_num) hH₂_P hH₂_B h54_U2_err σ2 hσ2_symm hσ2_pm hσ2_dir hσ2_cut
  have hH₂a_B : ConditionB H₂a (induceLeft L U) (induceRight R U) (q * (d : ℝ) / 4) (1 / 10) := by
    have hrew : q * (d : ℝ) / 2 / 2 = q * (d : ℝ) / 4 := by ring
    rw [hrew] at hH₂a_B_raw
    exact hH₂a_B_raw.mono_gamma (by norm_num)
  have hH₂b_B : ConditionB H₂b (induceLeft L U) (induceRight R U) (q * (d : ℝ) / 4) (1 / 2) := by
    have hrew : q * (d : ℝ) / 2 / 2 = q * (d : ℝ) / 4 := by ring
    rw [hrew] at hH₂b_B_raw
    exact hH₂b_B_raw.mono_gamma (by norm_num)
  obtain ⟨M, _, hM_le_H2a, hM_pm⟩ :=
    conditionB_exists_perfect_matching (hbip_U.mono (hH₂a_le.trans hH₂_le))
      (by positivity) (by norm_num) (by norm_num) hH₂a_B
  have hP_H_62 : ConditionP H C_P_62 T :=
    hP_H.mono_const (mul_le_mul_of_nonneg_right h1_le_62 (sq_nonneg T))
  have hH₂b_P_62 : ConditionP H₂b C_P_62 T :=
    hH₂b_P.mono_const (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg T))
  obtain ⟨P_base, _, hMP, hP_le_MJ, hP_LF, hP_comp, hP_int, hP_beta⟩ :=
    h62_U M H₂b (q * (d : ℝ) / 4) hbip hcardV hgirth_62 hP_H_62 hB_H hU_ne
      (hM_le_H2a.trans (hH₂a_le.trans hH₂_le)) (hH₂b_le.trans hH₂_le)
      (fun u v ⟨h1, h2⟩ => hH2ab_disj u v ⟨hM_le_H2a h1, h2⟩)
      hM_pm (by linarith) (by nlinarith) hH₂b_P_62 hH₂b_B
  have hP_le_H2 : P_base ≤ H₂ := le_trans hP_le_MJ (sup_le (hM_le_H2a.trans hH₂a_le) hH₂b_le)
  have hP_le_U : P_base ≤ induceFinset H U := hP_le_H2.trans hH₂_le
  have hP_disj_H1 : EdgeDisjoint P_base H₁ := fun u v ⟨h1, h2⟩ => hH12_disj u v ⟨h2, hP_le_H2 h1⟩
  obtain ⟨⟨s, hs_ge1, hP₀_card⟩, hP₀_bal⟩ :=
    endSet_card_and_balance H L R hbip U hU_ne hU_bal M P_base hMP hP_le_U hM_pm hP_LF
  have hs_le : (s : ℝ) ≤ 2 * (Fintype.card V : ℝ) * ((sec6_K d T : ℝ)) ^ (-7 : ℤ) := by
    have hcard_le := card_le_of_rwMassLe H hpos_deg hdeg_H_half (sec6_ell d T)
      ((endSet P_base).map ⟨Subtype.val, Subtype.val_injective⟩) (((sec6_K d T : ℝ)) ^ (-7 : ℤ)) hP_beta
    rw [hP₀_card] at hcard_le
    push_cast at hcard_le
    nlinarith
  exact ⟨H₁, M, P_base, inferInstance, inferInstance, inferInstance, s,
    hH₁_le, hH₁_P, hH₁_B, hMP, hP_le_U, hP_disj_H1, hM_pm, hP_LF, hP_comp, hP_int, hP_beta,
    hs_ge1, hP₀_card, hP₀_bal, hs_le⟩

/-- Helper for Step 3: girth lower bound `T^{100000} ≤ |V|` and tree-ball walk decay `(4.1)`. -/
private lemma step3_walk41_and_cardV_lb
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    {d : ℕ} {T : ℝ}
    (hd16 : 16 ≤ d) (hT_2 : 2 ≤ T)
    (hwalk41_d : 3 * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (d : ℝ) ^ (-(44 / 100 : ℝ)))
    (hK_ge16 : 16 ≤ sec6_K d T)
    (hell_ub : (sec6_ell d T : ℝ) ≤ 1000000 * (Real.log T / Real.log (d : ℝ)) + 100)
    (hgirth_4M : girthGt H (Nat.ceil (4000000 * Real.log T)))
    (hdeg_H : ∀ x : V, (9 / 10 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧
      (H.degree x : ℝ) ≤ (11 / 10 : ℝ) * (d : ℝ))
    (hdeg_H_half : ∀ x : V, (1 / 2 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧
      (H.degree x : ℝ) ≤ 2 * (d : ℝ)) :
    T ^ (100000 : ℕ) ≤ (Fintype.card V : ℝ) ∧
      ∀ x y : V, rwPow H (sec6_ell d T) x y ≤ ((sec6_K d T : ℝ)) ^ (-43 : ℤ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hT_pos : 0 < T := by linarith only [hT_2]
  let K : ℕ := sec6_K d T
  let ℓ : ℕ := sec6_ell d T
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  constructor
  · let k_g : ℕ := Nat.floor (1000000 * Real.log T)
    have hlogT : 1 / 2 < Real.log T := lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) hT_2)
    have h2k : 2 * (k_g + 1) ≤ Nat.ceil (4000000 * Real.log T) := by
      have h1 : (k_g : ℝ) ≤ 1000000 * Real.log T := Nat.floor_le (by positivity)
      have h2 : (2 * (k_g + 1) : ℝ) ≤ 4000000 * Real.log T := by linarith only [h1, hlogT]
      have h3 : ((2 * (k_g + 1) : ℕ) : ℝ) ≤ (Nat.ceil (4000000 * Real.log T) : ℝ) := by
        push_cast; exact le_trans h2 (Nat.le_ceil _)
      exact_mod_cast h3
    have hgirth_k : girthGt H (2 * (k_g + 1)) := fun u p hp => lt_of_le_of_lt h2k (hgirth_4M u p hp)
    have hdeg3 : ∀ v : V, 3 ≤ H.degree v := fun v => by
      have : (3 : ℝ) ≤ (H.degree v : ℝ) := by
        have hd16R : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd16
        linarith only [(hdeg_H_half v).1, hd16R]
      exact_mod_cast this
    have hV_ge := card_ge_of_girthGt_min_deg_three H hdeg3 k_g hgirth_k
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
    have hk_ge : 1000000 * Real.log T - 1 ≤ (k_g : ℝ) := by
      have := Nat.lt_floor_add_one (1000000 * Real.log T); linarith only [this]
    have hpow_ge : T ^ (100000 : ℕ) ≤ (3 * 2 ^ k_g : ℝ) := by
      have hlog_le : Real.log (T ^ (100000 : ℕ)) ≤ Real.log ((2 : ℝ) ^ k_g) := by
        rw [Real.log_pow, Real.log_pow]; push_cast; nlinarith only [hlog2, hk_ge, hlogT]
      have h2k_ge : T ^ (100000 : ℕ) ≤ (2 : ℝ) ^ k_g :=
        (Real.log_le_log_iff (pow_pos hT_pos _) (pow_pos (by norm_num) _)).mp hlog_le
      nlinarith only [h2k_ge, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k_g]
    exact le_trans hpow_ge (by exact_mod_cast hV_ge)
  · have h2ell_le : 2 * ℓ ≤ Nat.ceil (4000000 * Real.log T) := by
      have hlogd : (1 : ℝ) ≤ Real.log (d : ℝ) := by
        have h16 : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd16
        have h1 : Real.exp 1 ≤ (d : ℝ) := by linarith only [Real.exp_one_lt_d9, h16]
        have h2 := Real.log_le_log (Real.exp_pos 1) h1
        rwa [Real.log_exp] at h2
      have hlogT : 1 / 2 < Real.log T := lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) hT_2)
      have h1 : (2 * ℓ : ℝ) ≤ 4000000 * Real.log T := by
        have hdiv : Real.log T / Real.log (d : ℝ) ≤ Real.log T := div_le_self (by linarith only [hlogT]) hlogd
        linarith only [hell_ub, hdiv, hlogT]
      have h2 : ((2 * ℓ : ℕ) : ℝ) ≤ (Nat.ceil (4000000 * Real.log T) : ℝ) := by
        push_cast; exact le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    have hgirth_2l : girthGt H (2 * ℓ) := fun u p hp => lt_of_le_of_lt h2ell_le (hgirth_4M u p hp)
    intro x y
    have h41_pt := rwPow_tree_bound_eq41 H L R hbip (c_d := 9 / 10) (C_d := 11 / 10) (D := (d : ℝ))
      (by norm_num) (by norm_num) hd_pos hdeg_H ℓ hgirth_2l x y
    have hbase : 2 * Real.sqrt ((11 / 10 : ℝ) * (d : ℝ)) / ((9 / 10 : ℝ) * (d : ℝ)) ≤
        (d : ℝ) ^ (-(44 / 100 : ℝ)) := by
      have hsq : Real.sqrt ((11 / 10 : ℝ) * (d : ℝ)) ≤ (11 / 10 : ℝ) * Real.sqrt (d : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt (11 / 10 : ℝ) ≤ 11 / 10 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      have hstep1 : 2 * Real.sqrt ((11 / 10 : ℝ) * (d : ℝ)) / ((9 / 10 : ℝ) * (d : ℝ)) ≤
          3 * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hsqrt_eq : Real.sqrt (d : ℝ) / (d : ℝ) = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_neg hd_pos.le]
          have h1 : (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) := by
            rw [← Real.rpow_add hd_pos]; norm_num
          field_simp [(Real.rpow_pos_of_pos hd_pos (1 / 2)).ne', hd_pos.ne']
          linarith only [h1]
        have hdiv : 2 * ((11 / 10 : ℝ) * Real.sqrt (d : ℝ)) / ((9 / 10 : ℝ) * (d : ℝ)) =
            (22 / 9 : ℝ) * (Real.sqrt (d : ℝ) / (d : ℝ)) := by ring
        calc 2 * Real.sqrt ((11 / 10 : ℝ) * (d : ℝ)) / ((9 / 10 : ℝ) * (d : ℝ))
            ≤ 2 * ((11 / 10 : ℝ) * Real.sqrt (d : ℝ)) / ((9 / 10 : ℝ) * (d : ℝ)) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
          _ = (22 / 9 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hdiv, hsqrt_eq]
          _ ≤ 3 * (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hd_pos.le _)
      exact le_trans hstep1 hwalk41_d
    have hpow : (2 * Real.sqrt ((11 / 10 : ℝ) * (d : ℝ)) / ((9 / 10 : ℝ) * (d : ℝ))) ^ ℓ ≤
        (K : ℝ) ^ (-44 : ℤ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hbase ℓ
      have h2 : ((d : ℝ) ^ (-(44 / 100 : ℝ))) ^ ℓ = (K : ℝ) ^ (-44 : ℤ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
        simp only [K, ℓ, sec6_K, sec6_ell, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
        rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
        congr 1; push_cast; ring
      rwa [h2] at h1
    have hpref : (11 / 10 : ℝ) / (9 / 10) ≤ (K : ℝ) := by
      have : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge16
      linarith only [this]
    have hfinal : (11 / 10 : ℝ) / (9 / 10) * (K : ℝ) ^ (-44 : ℤ) ≤ (K : ℝ) ^ (-43 : ℤ) := by
      have h1 := mul_le_mul_of_nonneg_right hpref (zpow_nonneg hK_pos.le (-44))
      have h2 : (K : ℝ) * (K : ℝ) ^ (-44 : ℤ) = (K : ℝ) ^ (-43 : ℤ) := by
        rw [← zpow_one_add₀ hK_pos.ne']; norm_num
      linarith only [h1, h2]
    exact le_trans h41_pt (le_trans (mul_le_mul_of_nonneg_left hpow (by norm_num)) hfinal)

/-- Step 3: Select `s - 1` vertex-disjoint even switch cycles `Cyc` disjoint from `U` with
`P(x, C) ≤ 2 δ_C` and `β_ℓ(C) ≤ 2 K^{-6}`. -/
private lemma step3_choose_switches
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    {d s : ℕ} {T q δ_C : ℝ}
    (hd16 : 16 ≤ d) (hT_100 : 100 ≤ T) (hT_d : (d : ℝ) ≤ T)
    (hq_le18 : q ≤ 1 / 8) (hδC_pos : 0 < δ_C) (hδC_le1 : δ_C ≤ 1)
    (hlll : Real.exp 1 * (2 * Real.exp (-δ_C * (d : ℝ) / 32)) * (4 * (d : ℝ) ^ 2 + 1) ≤ 1)
    (hd_pack : 1000 / δ_C ≤ (d : ℝ))
    (hwalk41_d : 3 * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (d : ℝ) ^ (-(44 / 100 : ℝ)))
    (hT_d6 : 1000000 * (d : ℝ) ^ (6 : ℕ) / δ_C ≤ T)
    (hcardV : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hgirth_4M : girthGt H (Nat.ceil (4000000 * Real.log T)))
    (hdeg_H : ∀ x : V, (9 / 10 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧
      (H.degree x : ℝ) ≤ (11 / 10 : ℝ) * (d : ℝ))
    (hdeg_H_half : ∀ x : V, (1 / 2 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧
      (H.degree x : ℝ) ≤ 2 * (d : ℝ))
    (hpos_deg : ∀ x : V, 0 < H.degree x)
    (U : Finset V) (hU_mass_hi : ∀ x : V, rwMass H 1 x U ≤ 2 * q)
    (hs_le : (s : ℝ) ≤ 2 * (Fintype.card V : ℝ) * ((sec6_K d T : ℝ)) ^ (-7 : ℤ)) :
    ∃ (Cyc : Fin (s - 1) → SimpleGraph V) (_ : ∀ i, DecidableRel (Cyc i).Adj)
      (CVert : Fin (s - 1) → Finset V),
      let C : Finset V := Finset.univ.biUnion CVert
      (∀ i, Cyc i ≤ H) ∧
      (∀ i, Disjoint (CVert i) U) ∧
      (∀ i j, i ≠ j → Disjoint (CVert i) (CVert j)) ∧
      (∀ i, Even (CVert i).card ∧ 4 ≤ (CVert i).card) ∧
      (∀ i, ∀ u v : V, (Cyc i).Adj u v → u ∈ CVert i ∧ v ∈ CVert i) ∧
      (∀ i, ∀ u ∈ CVert i, (Cyc i).degree u = 2) ∧
      (∀ i, ∀ u v : V, u ∈ CVert i → v ∈ CVert i → (Cyc i).Reachable u v) ∧
      (∀ x : V, rwMass H 1 x C ≤ 2 * δ_C) ∧
      rwMassLe H (sec6_ell d T) C (2 * ((sec6_K d T : ℝ)) ^ (-6 : ℤ)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hT_2 : 2 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hlog_cond : Real.log (d : ℝ) ≤ 10000 * Real.log T := by
    have h1 := Real.log_le_log hd_pos hT_d
    have h2 : 0 < Real.log T := Real.log_pos (by linarith)
    linarith
  let K : ℕ := sec6_K d T
  let ℓ : ℕ := sec6_ell d T
  obtain ⟨_, hK_ge16, hK_lb, hK_ub, hell_ub⟩ := sec6_K_bounds hd16 hT_2 hlog_cond
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨V', hV'_disj, hV'_mass⟩ :=
    exists_switch_pool_V' H U hq_le18 hδC_pos hδC_le1
      (fun x => ⟨by linarith only [(hdeg_H_half x).1], (hdeg_H_half x).2⟩)
      (by omega : 0 < d) hU_mass_hi hlll
  let k_bfs : ℕ := Nat.ceil (2 * T)
  let L_cyc : ℕ := 2 * (k_bfs + 1)
  have hL_ge1 : 1 ≤ L_cyc := by omega
  have hL_le_5T : (L_cyc : ℝ) ≤ 5 * T := by
    have hk_lt : (k_bfs : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by linarith)
    simp only [L_cyc]; push_cast; linarith
  obtain ⟨Cs, hCs_len, hV'_card_lb, hCs_sub, hCs_prop, hCs_disj⟩ :=
    step3_pack_cycles_in_V' H L R hbip hT_100 hδC_pos hd_pack hcardV hdeg_H hdeg_H_half hpos_deg
      V' hV'_mass
  obtain ⟨hcardV_lb, hwalk41⟩ :=
    step3_walk41_and_cardV_lb H L R hbip hd16 hT_2 hwalk41_d hK_ge16 hell_ub hgirth_4M hdeg_H hdeg_H_half
  have hN_lb : (δ_C / (3000 * T)) * (Fintype.card V : ℝ) ≤ (Cs.length : ℝ) := by
    have h1 : (V'.card / (40 * L_cyc) : ℕ) ≤ Cs.length := hCs_len
    have hdiv_ge : (V'.card : ℝ) / (40 * (L_cyc : ℝ)) - 1 ≤ (V'.card / (40 * L_cyc) : ℕ) := by
      have hpos_den : (0 : ℝ) < (40 * L_cyc : ℕ) := Nat.cast_pos.mpr (by omega)
      have hmul : (V'.card : ℝ) < (((V'.card / (40 * L_cyc) : ℕ) + 1 : ℕ) : ℝ) * ((40 * L_cyc : ℕ) : ℝ) := by
        have hlt : V'.card < (V'.card / (40 * L_cyc) + 1) * (40 * L_cyc) := by
          have ha := Nat.div_add_mod V'.card (40 * L_cyc)
          have hb := Nat.mod_lt V'.card (by omega : 0 < 40 * L_cyc)
          nlinarith only [ha, hb]
        exact_mod_cast hlt
      have hdiv := (div_lt_iff₀ hpos_den).mpr hmul
      push_cast at hdiv ⊢; linarith only [hdiv]
    have hV'_ge : (δ_C / (2400 * T)) * (Fintype.card V : ℝ) ≤ (V'.card : ℝ) / (40 * (L_cyc : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hcoeff : (δ_C / (2400 * T)) * (40 * (L_cyc : ℝ)) ≤ δ_C / 12 := by
        have : (δ_C / (2400 * T)) * (40 * (L_cyc : ℝ)) = δ_C * (L_cyc : ℝ) / (60 * T) := by
          field_simp [hT_pos.ne']; ring
        rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hL_le_5T, hδC_pos, hT_pos]
      calc (δ_C / (2400 * T)) * (Fintype.card V : ℝ) * (40 * (L_cyc : ℝ))
          = (δ_C / (2400 * T)) * (40 * (L_cyc : ℝ)) * (Fintype.card V : ℝ) := by ring
        _ ≤ (δ_C / 12) * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
        _ ≤ (V'.card : ℝ) := hV'_card_lb
    have h1_small : 1 ≤ (δ_C / (12000 * T)) * (Fintype.card V : ℝ) := by
      have hT3 : T ^ (2 : ℕ) ≤ T ^ (100000 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_100]) (by norm_num)
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (6 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
      have h1' : 1000000 / δ_C ≤ T :=
        le_trans (div_le_div_of_nonneg_right (by linarith only [hd_ge1]) hδC_pos.le) hT_d6
      have h2' := (div_le_iff₀ hδC_pos).mp h1'
      have h2 : 12000 * T ≤ δ_C * (Fintype.card V : ℝ) := by
        have hT2_le : T ^ (2 : ℕ) ≤ (Fintype.card V : ℝ) := le_trans hT3 hcardV_lb
        nlinarith only [h2', hT2_le, hT_100, hδC_pos]
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      exact h2
    have h1R : ((V'.card / (40 * L_cyc) : ℕ) : ℝ) ≤ (Cs.length : ℝ) := by exact_mod_cast h1
    have hfrac_split : δ_C / (3000 * T) + δ_C / (12000 * T) = δ_C / (2400 * T) := by
      field_simp [hT_pos.ne']; ring
    nlinarith only [hdiv_ge, hV'_ge, h1_small, h1R, hfrac_split]
  have hmean_s : 2 * (s : ℝ) ≤ (Cs.length : ℝ) * (K : ℝ) ^ (-6 : ℤ) := by
    have h1 : 4 * (K : ℝ) ^ (-7 : ℤ) ≤ (δ_C / (3000 * T)) * (K : ℝ) ^ (-6 : ℤ) := by
      have hK_eq : (K : ℝ) ^ (-7 : ℤ) = (K : ℝ)⁻¹ * (K : ℝ) ^ (-6 : ℤ) := by
        rw [← zpow_neg_one, ← zpow_add₀ hK_pos.ne']; norm_num
      rw [hK_eq]
      have hK_big : 12000 * T / δ_C ≤ (K : ℝ) := by
        have hT2 : T ^ (2 : ℕ) ≤ T ^ (10000 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_100]) (by norm_num)
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (6 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
        have h1' : 1000000 / δ_C ≤ T :=
          le_trans (div_le_div_of_nonneg_right (by linarith only [hd_ge1]) hδC_pos.le) hT_d6
        have h2' := (div_le_iff₀ hδC_pos).mp h1'
        have hT2K : T ^ (2 : ℕ) ≤ (K : ℝ) := le_trans hT2 hK_lb
        rw [div_le_iff₀ hδC_pos]; nlinarith only [h2', hT2K, hT_100, hδC_pos]
      have hinv : 4 * (K : ℝ)⁻¹ ≤ δ_C / (3000 * T) := by
        have hmul := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hK_big) (by norm_num : (0 : ℝ) ≤ 4)
        rw [inv_div] at hmul
        have h4 : 4 * (δ_C / (12000 * T)) = δ_C / (3000 * T) := by field_simp [hT_pos.ne']; ring
        linarith only [hmul, h4]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hinv (zpow_nonneg hK_pos.le (-6))
    have hs_le' : (s : ℝ) ≤ 2 * (Fintype.card V : ℝ) * (K : ℝ) ^ (-7 : ℤ) := hs_le
    calc 2 * (s : ℝ)
        ≤ 4 * (Fintype.card V : ℝ) * (K : ℝ) ^ (-7 : ℤ) := by linarith only [hs_le']
      _ = (Fintype.card V : ℝ) * (4 * (K : ℝ) ^ (-7 : ℤ)) := by ring
      _ ≤ (Fintype.card V : ℝ) * ((δ_C / (3000 * T)) * (K : ℝ) ^ (-6 : ℤ)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = ((δ_C / (3000 * T)) * (Fintype.card V : ℝ)) * (K : ℝ) ^ (-6 : ℤ) := by ring
      _ ≤ (Cs.length : ℝ) * (K : ℝ) ^ (-6 : ℤ) :=
            mul_le_mul_of_nonneg_right hN_lb (zpow_nonneg hK_pos.le (-6))
  have hmean_ge16 : (16 : ℝ) ≤ (Cs.length : ℝ) * (K : ℝ) ^ (-6 : ℤ) := by
    let P60 : ℝ := T ^ (60000 : ℝ)
    have hP60_pos : 0 < P60 := Real.rpow_pos_of_pos hT_pos _
    have hK6_ub : (K : ℝ) ^ (6 : ℝ) ≤ (d : ℝ) ^ (6 : ℕ) * P60 := by
      have hK_ub' : (K : ℝ) ≤ (d : ℝ) * T ^ ((10000 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact hK_ub
      have h1 := Real.rpow_le_rpow hK_pos.le hK_ub' (by norm_num : (0 : ℝ) ≤ 6)
      rw [Real.mul_rpow hd_pos.le (Real.rpow_nonneg hT_pos.le _), ← Real.rpow_mul hT_pos.le,
        show ((10000 : ℕ) : ℝ) * 6 = 60000 by norm_num] at h1
      have hd6_eq : (d : ℝ) ^ (6 : ℝ) = (d : ℝ) ^ (6 : ℕ) := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hd6_eq] at h1
      exact h1
    have hK6_inv : ((d : ℝ) ^ (6 : ℕ) * P60)⁻¹ ≤ (K : ℝ) ^ (-6 : ℤ) := by
      rw [← Real.rpow_intCast, show ((-6 : ℤ) : ℝ) = -(6 : ℝ) by norm_num, Real.rpow_neg hK_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hK_pos _) hK6_ub
    have hV_over : 16 * (3000 * T / δ_C) * ((d : ℝ) ^ (6 : ℕ) * P60) ≤ (Fintype.card V : ℝ) := by
      have hT2_P60 : T ^ (2 : ℕ) * P60 ≤ T ^ (100000 : ℕ) := by
        dsimp only [P60]
        rw [← Real.rpow_natCast T 2, ← Real.rpow_natCast T 100000, ← Real.rpow_add hT_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_100]) (by norm_num)
      have hcoeff : 16 * (3000 * (d : ℝ) ^ (6 : ℕ) / δ_C) ≤ T := by
        have hnum : 16 * (3000 * (d : ℝ) ^ (6 : ℕ) / δ_C) ≤ 1000000 * (d : ℝ) ^ (6 : ℕ) / δ_C := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by nlinarith only [pow_nonneg hd_pos.le 6]) hδC_pos.le
        linarith only [hnum, hT_d6]
      have h1 : 16 * (3000 * T / δ_C) * ((d : ℝ) ^ (6 : ℕ) * P60) =
          (16 * (3000 * (d : ℝ) ^ (6 : ℕ) / δ_C)) * (T * P60) := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hT_pos.le hP60_pos.le)
      have h3 : T * (T * P60) = T ^ (2 : ℕ) * P60 := by ring
      linarith only [h2, h3, hT2_P60, hcardV_lb]
    have h1 : 16 ≤ (δ_C / (3000 * T)) * (Fintype.card V : ℝ) * ((d : ℝ) ^ (6 : ℕ) * P60)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h2 : 16 * ((d : ℝ) ^ (6 : ℕ) * P60) ≤ (δ_C / (3000 * T)) * (Fintype.card V : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h3 := mul_le_mul_of_nonneg_left hV_over hδC_pos.le
        have h4 : δ_C * (16 * (3000 * T / δ_C) * ((d : ℝ) ^ (6 : ℕ) * P60)) =
            16 * ((d : ℝ) ^ (6 : ℕ) * P60) * (3000 * T) := by
          field_simp [hδC_pos.ne']
        linarith only [h3, h4]
      linarith only [h2]
    have h2 : (δ_C / (3000 * T)) * (Fintype.card V : ℝ) * ((d : ℝ) ^ (6 : ℕ) * P60)⁻¹ ≤
        (Cs.length : ℝ) * (K : ℝ) ^ (-6 : ℤ) :=
      mul_le_mul hN_lb hK6_inv (by positivity) (Nat.cast_nonneg _)
    linarith only [h1, h2]
  have hch_tail : Real.exp (-(Cs.length : ℝ) * (K : ℝ) ^ (-6 : ℤ) / 8) ≤ 1 / 4 := by
    have hexp_le : Real.exp (-(Cs.length : ℝ) * (K : ℝ) ^ (-6 : ℤ) / 8) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by linarith only [hmean_ge16])
    have hexp2 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [he1, he2]
    exact le_trans hexp_le hexp2
  have hbern_exp : 2 * T ≤ (3 / 8 : ℝ) * (K : ℝ) ^ (37 : ℕ) / (L_cyc : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < L_cyc))]
    have hK_pow : (K : ℝ) ≤ (K : ℝ) ^ (37 : ℕ) := by
      calc (K : ℝ) = (K : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (K : ℝ) ^ (37 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ K)) (by omega)
    have hT2_big : 2 * T * (5 * T) ≤ (3 / 8 : ℝ) * T ^ (3 : ℕ) := by
      have hsq : 0 ≤ T ^ (2 : ℕ) := sq_nonneg T
      nlinarith only [hT_100, hsq]
    have hT3_le_T10k : T ^ (3 : ℕ) ≤ T ^ (10000 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_100]) (by norm_num)
    have hT3_le : T ^ (3 : ℕ) ≤ (K : ℝ) ^ (37 : ℕ) :=
      le_trans hT3_le_T10k (le_trans hK_lb hK_pow)
    nlinarith only [hT2_big, hT3_le, hL_le_5T, hT_pos]
  have hexpT : Real.exp (-T) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    refine inv_strictAnti₀ (by norm_num) ?_
    have := Real.add_one_lt_exp (show T ≠ 0 by linarith only [hT_100])
    linarith only [this, hT_100]
  obtain ⟨Cyc, _, CVert, hCyc_le, hCVert_sub, hC_disj, hC_ev4, hCyc_adj, hCyc_deg, hCyc_reach, hC_beta⟩ :=
    exists_switch_cycles_C H hpos_deg V' Cs hCs_sub hCs_prop hCs_disj
      hK_ge16 hL_ge1 hwalk41 hcardV hmean_s hch_tail hbern_exp hexpT
  have hC_sub_V' : Finset.univ.biUnion CVert ⊆ V' := Finset.biUnion_subset.mpr fun i _ => hCVert_sub i
  exact ⟨Cyc, inferInstance, CVert, hCyc_le, fun i => Disjoint.mono_left (hCVert_sub i) hV'_disj,
    hC_disj, hC_ev4, hCyc_adj, hCyc_deg, hCyc_reach,
    fun x => le_trans (rwMass_mono H 1 x hC_sub_V') (hV'_mass x).2, hC_beta⟩

/-- Step 5b: Bisect `H[W]` into `J₁, J₂` via `h54`, extract perfect matching `M_W ≤ J₁`, and
cover `W` with paths `F_W` and sparse end sets `A₁, A₂` via `h62` part (ii). -/
private lemma step5_cover_W
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    {d : ℕ} {T q C_P_W C_54 C_P_62 M_g_W M_g_62 : ℝ}
    (hd16 : 16 ≤ d) (hq_le1 : q ≤ 1)
    (h1_le_62 : 1 ≤ C_P_62) (h4W_le_62 : 4 * C_P_W ≤ C_P_62)
    (h54_W_err : C_54 * (d : ℝ) ^ (-(1 / 20 : ℝ)) * Real.log (d : ℝ) ≤ 1 / 100)
    (hcardV : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hgirth_W : girthGt H (Nat.ceil (M_g_W * Real.log T)))
    (hgirth_62 : girthGt H (Nat.ceil (M_g_62 * Real.log T)))
    (hP_H : ConditionP H 1 T)
    (hB_H : ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))))
    (W : Finset V) (hW_ne : W.Nonempty)
    (hW_P : ConditionP (induceFinset H W) C_P_W T)
    (hW_B : ConditionB (induceFinset H W) (induceLeft L W) (induceRight R W) (d : ℝ) (1 / 20))
    (h54_W_sig :
      (Fintype.card W : ℝ) ≤ Real.exp T →
      (BlockPartition.singletons (hbip.induce W)).SatisfiesCycleCond
        (Nat.ceil (M_g_W * Real.log T)) →
      ConditionP (induceFinset H W) C_P_W T →
      (∀ x : W, (d : ℝ) / 4 ≤ ((induceFinset H W).degree x : ℝ) ∧
        ((induceFinset H W).degree x : ℝ) ≤ 4 * (d : ℝ)) →
      HasSigning54 (induceFinset H W) (induceLeft L W) (induceRight R W) (d : ℝ) C_54)
    (h62_W :
      ∀ (M J : SimpleGraph W) [DecidableRel M.Adj] [DecidableRel J.Adj] (D_J : ℝ),
        BipartiteParts H L R →
        (Fintype.card V : ℝ) ≤ Real.exp T →
        girthGt H (Nat.ceil (M_g_62 * Real.log T)) →
        ConditionP H C_P_62 T →
        ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))) →
        W.Nonempty →
        M ≤ induceFinset H W →
        J ≤ induceFinset H W →
        EdgeDisjoint M J →
        IsPerfectMatching M →
        (q / 4) * (d : ℝ) ≤ D_J → D_J ≤ 1 * (d : ℝ) →
        ConditionP J C_P_62 T →
        ConditionB J (induceLeft L W) (induceRight R W) D_J (1 / 2) →
        ∃ (F : SimpleGraph W) (_ : DecidableRel F.Adj) (A₁ A₂ : Finset V),
          M ≤ F ∧ F ≤ M ⊔ J ∧ IsLinearForest F ∧
          ((endSet F).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆ A₁ ∪ A₂ ∧
          (∀ x : V, ((A₁ ∩ ballFinset H x (2 * sec6_t1 d T)).card : ℝ) ≤
            (d : ℝ) ^ ((sec6_t1 d T : ℝ) / 4)) ∧
          (∀ x : V, ((A₂ ∩ ballFinset H x (2 * sec6_t2 d T)).card : ℝ) ≤
            (d : ℝ) ^ ((sec6_t2 d T : ℝ) / 4))) :
    ∃ (F_W : SimpleGraph W) (_ : DecidableRel F_W.Adj) (A₁ A₂ : Finset V),
      (∀ w : W, (d : ℝ) / 2 ≤ ((induceFinset H W).degree w : ℝ)) ∧
      F_W ≤ induceFinset H W ∧
      IsLinearForest F_W ∧
      (∀ w : W, F_W.degree w ≠ 0) ∧
      ((endSet F_W).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆ A₁ ∪ A₂ ∧
      (∀ x : V, ((A₁ ∩ ballFinset H x (2 * sec6_t1 d T)).card : ℝ) ≤
        (d : ℝ) ^ ((sec6_t1 d T : ℝ) / 4)) ∧
      (∀ x : V, ((A₂ ∩ ballFinset H x (2 * sec6_t2 d T)).card : ℝ) ≤
        (d : ℝ) ^ ((sec6_t2 d T : ℝ) / 4)) := by
  have : Nonempty W := hW_ne.to_subtype
  have hbip_W : BipartiteParts (induceFinset H W) (induceLeft L W) (induceRight R W) := hbip.induce W
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hW_deg_bounds : ∀ w : W, (d : ℝ) / 2 ≤ ((induceFinset H W).degree w : ℝ) ∧
      ((induceFinset H W).degree w : ℝ) ≤ 4 * (d : ℝ) := by
    intro w
    have hdb := ConditionB.degree_bounds hbip_W (by norm_num) (by norm_num) hW_B w
    constructor
    · have h1 : (d : ℝ) / 2 ≤ (d : ℝ) / (1 + (1 / 20 : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
      exact le_trans h1 hdb.1
    · have h2 : (d : ℝ) / (1 - (1 / 20 : ℝ)) ≤ 4 * (d : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; linarith
      exact le_trans hdb.2 h2
  have hcard_W : (Fintype.card W : ℝ) ≤ Real.exp T := by
    rw [Fintype.card_coe]; exact le_trans (by exact_mod_cast Finset.card_le_univ W) hcardV
  have hbp_W : (BlockPartition.singletons hbip_W).SatisfiesCycleCond
      (Nat.ceil (M_g_W * Real.log T)) := by
    refine BlockPartition.SatisfiesCycleCond.of_no_short_cycle _ ?_
    intro u p hp
    have hmap : (p.map (SimpleGraph.Embedding.induce (W : Set V)).toHom).IsCycle :=
      hp.map Subtype.val_injective
    have hgt := hgirth_W _ _ hmap
    rwa [SimpleGraph.Walk.length_map] at hgt
  obtain ⟨σW, hσW_symm, hσW_pm, hσW_dir, hσW_cut⟩ :=
    h54_W_sig hcard_W hbp_W hW_P (fun w => ⟨by linarith [(hW_deg_bounds w).1], (hW_deg_bounds w).2⟩)
  obtain ⟨J₁, J₂, _, _, hJ₁_le, hJ₂_le, hJ12_disj, _, hJ₂_P, hJ₁_B_raw, hJ₂_B_raw⟩ :=
    bisect_of_signing (induceFinset H W) (induceLeft L W) (induceRight R W) hbip_W
      (by norm_num) hW_P hW_B h54_W_err σW hσW_symm hσW_pm hσW_dir hσW_cut
  have hJ₁_B : ConditionB J₁ (induceLeft L W) (induceRight R W) ((d : ℝ) / 2) (1 / 10) :=
    hJ₁_B_raw.mono_gamma (by norm_num)
  have hJ₂_B : ConditionB J₂ (induceLeft L W) (induceRight R W) ((d : ℝ) / 2) (1 / 2) :=
    hJ₂_B_raw.mono_gamma (by norm_num)
  obtain ⟨M_W, _, hMW_le_J1, hMW_pm⟩ :=
    conditionB_exists_perfect_matching (hbip_W.mono hJ₁_le)
      (by positivity) (by norm_num) (by norm_num) hJ₁_B
  have hP_H_62 : ConditionP H C_P_62 T :=
    hP_H.mono_const (mul_le_mul_of_nonneg_right h1_le_62 (sq_nonneg T))
  have hJ₂_P_62 : ConditionP J₂ C_P_62 T :=
    hJ₂_P.mono_const (mul_le_mul_of_nonneg_right h4W_le_62 (sq_nonneg T))
  obtain ⟨F_W, _, A₁, A₂, hMW_F, hFW_le, hFW_LF, hFW_ends, hA₁_ball, hA₂_ball⟩ :=
    h62_W M_W J₂ ((d : ℝ) / 2) hbip hcardV hgirth_62 hP_H_62 hB_H hW_ne
      (hMW_le_J1.trans hJ₁_le) hJ₂_le
      (fun u v ⟨h1, h2⟩ => hJ12_disj u v ⟨hMW_le_J1 h1, h2⟩)
      hMW_pm (by nlinarith) (by linarith) hJ₂_P_62 hJ₂_B
  have hFW_no0 : ∀ w : W, F_W.degree w ≠ 0 := by
    intro w h0
    have h1 : 1 ≤ F_W.degree w := by
      rw [← hMW_pm w, ← M_W.card_neighborFinset_eq_degree, ← F_W.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun v hv =>
        (F_W.mem_neighborFinset w v).mpr (hMW_F ((M_W.mem_neighborFinset w v).mp hv))
    omega
  exact ⟨F_W, inferInstance, A₁, A₂, fun w => (hW_deg_bounds w).1,
    le_trans hFW_le (sup_le (hMW_le_J1.trans hJ₁_le) hJ₂_le), hFW_LF, hFW_no0,
    hFW_ends, hA₁_ball, hA₂_ball⟩

/-- Helper for Steps 4-5: clean `zpow` coefficient bounds for `K`, `T`, `ν_41`, `ν_71`. -/
private lemma step4_zpow_bounds
    {K ℓ : ℕ} {T ν_41 ν_71 δ_Z η₀_71 : ℝ}
    (hT_2 : 2 ≤ T) (hK_ge16 : 16 ≤ K) (hK_lb : T ^ (10000 : ℕ) ≤ (K : ℝ))
    (hν41_pos : 0 < ν_41) (hν41_le_ν71 : ν_41 ≤ ν_71)
    (hδZ_pos : 0 < δ_Z) (hη₀_71_pos : 0 < η₀_71)
    (hnu41_T : ν_41 ^ (-(2 * (ℓ : ℤ))) ≤ T)
    (hT_dZ : 100 / δ_Z ≤ T) (hT_eta71 : 1000 / η₀_71 ≤ T) :
    4 * 1 * T ^ 2 * (2 * (K : ℝ) ^ (-6 : ℤ)) * ν_71 ^ (-(2 * (ℓ : ℤ))) ≤ η₀_71 / 4 ∧
    (K : ℝ) ^ (-7 : ℤ) + 2 * (K : ℝ) ^ (-6 : ℤ) ≤ (K : ℝ) ^ (-5 : ℤ) ∧
    2 * (K : ℝ) ^ (-6 : ℤ) ≤ T ^ (-10 : ℤ) ∧
    12 * T ^ (-7 : ℤ) ≤ δ_Z ∧
    4 * 1 * T ^ 2 * (2 * T ^ (-10 : ℤ)) * ν_41 ^ (-(2 * (ℓ : ℤ))) ≤ δ_Z := by
  have hT_pos : 0 < T := by linarith only [hT_2]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hν71_pos : 0 < ν_71 := lt_of_lt_of_le hν41_pos hν41_le_ν71
  have hnu71_T : ν_71 ^ (-(2 * (ℓ : ℤ))) ≤ T := by
    have hle : ν_71 ^ (-(2 * (ℓ : ℤ))) ≤ ν_41 ^ (-(2 * (ℓ : ℤ))) := by
      rw [zpow_neg, zpow_neg,
        show (2 : ℤ) * (ℓ : ℤ) = ((2 * ℓ : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hν41_pos _) (pow_le_pow_left₀ hν41_pos.le hν41_le_ν71 _)
    exact le_trans hle hnu41_T
  have hK6_le_T60k : (K : ℝ) ^ (-6 : ℤ) ≤ T ^ (-60000 : ℤ) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast]
    have hK_lb' : T ^ ((10000 : ℕ) : ℝ) ≤ (K : ℝ) := by
      rw [Real.rpow_natCast]; exact hK_lb
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hT_pos.le _) hK_lb' (by norm_num : (0 : ℝ) ≤ 6)
    rw [← Real.rpow_mul hT_pos.le, show ((10000 : ℕ) : ℝ) * 6 = 60000 by norm_num] at h1
    rw [show ((-6 : ℤ) : ℝ) = -(6 : ℝ) by norm_num,
      show ((-60000 : ℤ) : ℝ) = -(60000 : ℝ) by norm_num,
      Real.rpow_neg hK_pos.le, Real.rpow_neg hT_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hT_pos _) h1
  have hT7_le_dZ : 12 * T ^ (-7 : ℤ) ≤ δ_Z := by
    have hTinv : T ^ (-7 : ℤ) ≤ T ^ (-1 : ℤ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_2]) (by norm_num)
    have h1 : 12 * T ^ (-1 : ℤ) ≤ δ_Z := by
      rw [zpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hT_pos]
      have h2 := (div_le_iff₀ hδZ_pos).mp hT_dZ
      linarith only [h2]
    linarith only [hTinv, h1]
  refine ⟨?_, ?_, ?_, hT7_le_dZ, ?_⟩
  · have hT_pow : T ^ (2 : ℕ) * T ^ (-60000 : ℤ) * T ≤ T ^ (-1 : ℤ) := by
      have hlhs : T ^ (2 : ℕ) * T ^ (-60000 : ℤ) * T = T ^ (-59997 : ℤ) := by
        rw [← zpow_natCast T 2, ← zpow_add₀ hT_pos.ne', ← zpow_add_one₀ hT_pos.ne']
        exact congrArg (T ^ ·) (by norm_num)
      rw [hlhs, ← Real.rpow_intCast, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_2]) (by norm_num)
    have h1 : 4 * 1 * T ^ 2 * (2 * (K : ℝ) ^ (-6 : ℤ)) * ν_71 ^ (-(2 * (ℓ : ℤ))) ≤
        8 * (T ^ 2 * T ^ (-60000 : ℤ) * T) := by
      have ha := mul_le_mul_of_nonneg_left hK6_le_T60k (sq_nonneg T)
      have hb := mul_le_mul ha hnu71_T (zpow_nonneg hν71_pos.le _) (by positivity)
      linarith only [hb]
    have hTinv : 8 * T ^ (-1 : ℤ) ≤ η₀_71 / 4 := by
      rw [zpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hT_pos]
      have h2 := (div_le_iff₀ hη₀_71_pos).mp hT_eta71
      linarith only [h2]
    linarith only [h1, hT_pow, hTinv]
  · have hK7_le : (K : ℝ) ^ (-7 : ℤ) ≤ (K : ℝ) ^ (-6 : ℤ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ K)) (by norm_num)
    have h3K6 : 3 * (K : ℝ) ^ (-6 : ℤ) ≤ (K : ℝ) ^ (-5 : ℤ) := by
      have hK_eq : (K : ℝ) ^ (-5 : ℤ) = (K : ℝ) * (K : ℝ) ^ (-6 : ℤ) := by
        rw [← zpow_one_add₀ hK_pos.ne']; norm_num
      rw [hK_eq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 ≤ K)) (zpow_nonneg hK_pos.le (-6))
    linarith only [hK7_le, h3K6]
  · have h2_le : 2 * T ^ (-60000 : ℤ) ≤ T ^ (-10 : ℤ) := by
      have hT1 : T ^ (-60000 : ℤ) ≤ T ^ (-11 : ℤ) := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_2]) (by norm_num)
      have hT2 : 2 * T ^ (-11 : ℤ) ≤ T ^ (-10 : ℤ) := by
        have heq : T * T ^ (-11 : ℤ) = T ^ (-10 : ℤ) := by
          rw [← zpow_one_add₀ hT_pos.ne']; exact congrArg (T ^ ·) (by norm_num)
        have hmul := mul_le_mul_of_nonneg_right hT_2 (zpow_nonneg hT_pos.le (-11))
        linarith only [hmul, heq]
      linarith only [hT1, hT2]
    linarith only [hK6_le_T60k, h2_le]
  · have hpow : T ^ (2 : ℕ) * T ^ (-10 : ℤ) * T = T ^ (-7 : ℤ) := by
      rw [← zpow_natCast T 2, ← zpow_add₀ hT_pos.ne', ← zpow_add_one₀ hT_pos.ne']
      exact congrArg (T ^ ·) (by norm_num)
    have hstep : 4 * 1 * T ^ 2 * (2 * T ^ (-10 : ℤ)) * ν_41 ^ (-(2 * (ℓ : ℤ))) ≤
        8 * (T ^ 2 * T ^ (-10 : ℤ) * T) := by
      have hb := mul_le_mul_of_nonneg_left hnu41_T (by positivity : 0 ≤ 8 * T ^ 2 * T ^ (-10 : ℤ))
      linarith only [hb]
    rw [hpow] at hstep
    have hT7_nn : 0 ≤ T ^ (-7 : ℤ) := zpow_nonneg hT_pos.le _
    linarith only [hstep, hT7_le_dZ, hT7_nn]

/-! ## Section 3: Main Assembly (`theorem12_unit_of_lemmas` and `theorem12_of_lemmas`) -/

/-- Specialized Theorem 1.2 at `C_P = 1`. -/
private theorem theorem12_unit_of_lemmas
    (h41 : Spec.Prop_Lemma41)
    (h51 : Spec.Prop_Lemma51)
    (h53 : Spec.Prop_Lemma53)
    (h54 : Spec.Prop_Lemma54)
    (h62 : Spec.Prop_Lemma62)
    (h71 : Spec.Prop_Lemma71)
    (h72 : Spec.Prop_Lemma72)
    (h82 : Spec.Prop_Lemma82) :
    ∃ (d₀ : ℕ), 16 ≤ d₀ ∧
      ∀ (d : ℕ), d₀ ≤ d →
        ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
          ∀ (T : ℝ), T₀ ≤ T →
            ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
              (H : SimpleGraph V) [DecidableRel H.Adj]
              (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)],
              BipartiteParts H L R →
              (Fintype.card V : ℝ) ≤ Real.exp T →
              girthGt H (Nat.ceil (M_g * Real.log T)) →
              ConditionP H 1 T →
              ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))) →
              IsHamiltonian H := by
  -- Step 1: Choose small constants cleanly without circularity
  obtain ⟨η₀_51, C_P_W, C_ext_51, hη₀_51_pos, hη₀_51_lt, hC_P_W_pos, _, h51_body⟩ :=
    h51 (1 / 2) 2 (1 / 8) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
  let δ_Z : ℝ := min (1 / 4000000) (η₀_51 / 8)
  have hδZ_pos : 0 < δ_Z := lt_min (by norm_num) (by positivity)
  have hδZ_lt : δ_Z < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let ν_71 : ℝ := min (δ_Z / 200) (1 / 8)
  have hν71_pos : 0 < ν_71 := lt_min (by positivity) (by norm_num)
  have hν71_lt : ν_71 < δ_Z / 100 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨η₀_71, d₀_71, hη₀_71_pos, _, h71_body⟩ :=
    h71 δ_Z ν_71 1 hδZ_pos hδZ_lt hν71_pos hν71_lt one_pos
  let q : ℝ := min (1 / 4000000) (min (η₀_51 / 16) (η₀_71 / 8))
  let δ_C : ℝ := min (1 / 8000000) (min (η₀_51 / 16) (η₀_71 / 8))
  have hq_pos : 0 < q := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hq_le1 : q ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hδC_pos : 0 < δ_C := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδC_le1 : δ_C ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  let ν_41 : ℝ := min (q / 8) ν_71
  have hν41_pos : 0 < ν_41 := lt_min (by positivity) hν71_pos
  have hν41_lt_q4 : ν_41 < q / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hν41_le_ν71 : ν_41 ≤ ν_71 := min_le_right _ _
  have hν71_le_18 : ν_71 ≤ 1 / 8 := min_le_right _ _
  have hν41_lt_14 : ν_41 < 1 / 4 := by linarith
  -- Instantiate outer layers of h41, h53, h54, h62, h82
  obtain ⟨C_P_U0, hC_P_U0_pos, h41_rows⟩ :=
    h41 (1 / 2) 2 q ν_41 1 1 (by norm_num) (by norm_num) hq_pos hq_le1
      hν41_pos hν41_lt_q4 one_pos le_rfl
  obtain ⟨D₀_41, _, h41_D⟩ := h41_rows (1 / 2) 2 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_P_U, C_53, hC_P_U_pos, hC_53_pos, h53_rows⟩ :=
    h53 ν_41 C_P_U0 1 hν41_pos hν41_lt_14 hC_P_U0_pos le_rfl
  obtain ⟨D₀_53, _, h53_D⟩ := h53_rows (1 / 4) 4 (2 / q) (by norm_num) (by norm_num) (by positivity)
  obtain ⟨C_54, hC_54_pos, h54_eps⟩ := h54
  obtain ⟨R_Dr_U1, _, h54_U1⟩ := h54_eps (1 / 100) C_P_U (by norm_num) hC_P_U_pos
  obtain ⟨R_Dr_U2, _, h54_U2⟩ := h54_eps (1 / 100) (4 * C_P_U) (by norm_num) (by positivity)
  obtain ⟨R_Dr_W, _, h54_W⟩ := h54_eps (1 / 100) C_P_W (by norm_num) hC_P_W_pos
  let C_P_62 : ℝ := max 1 (max (16 * C_P_U) (4 * C_P_W))
  let C_P_82 : ℝ := max 1 (4 * C_P_U)
  have hC_P_62_pos : 0 < C_P_62 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC_P_82_pos : 0 < C_P_82 := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨d₀_62, _, h62_d⟩ := h62 (q / 4) 1 C_P_62 (by positivity) (by linarith) hC_P_62_pos
  obtain ⟨d₀_82, _, h82_d⟩ := h82 (q / 2) 1 C_P_82 (by positivity) (by linarith) hC_P_82_pos
  -- Analytic thresholds on d
  obtain ⟨D_logsq, _, hD_logsq⟩ := exists_log_sq_le_rpow (α := 1 / 60) (by norm_num)
  obtain ⟨D_53_err, _, hD_53_err⟩ := exists_rpow_log_le (α := 1 / 60) (C := C_53) (ε := 1 / 25)
    (by norm_num) hC_53_pos (by norm_num)
  obtain ⟨D_54_err, _, hD_54_err⟩ := exists_rpow_log_le (α := 1 / 20) (C := C_54) (ε := 1 / 100)
    (by norm_num) hC_54_pos (by norm_num)
  obtain ⟨D_rho_comp, _, hD_rho_comp⟩ := exists_rpow_le_rpow (α := 1 / 60) (β := 1 / 40)
    (C := 8 * q ^ (1 / 60 : ℝ)) (by norm_num) (by norm_num) (by positivity)
  obtain ⟨d₀_lll, _, hd₀_lll⟩ := exists_d_exp_neg_poly_le hδC_pos
  obtain ⟨D_walk41, _, hD_walk41⟩ := exists_rpow_le_rpow (α := 44 / 100) (β := 1 / 2)
    (C := 3) (by norm_num) (by norm_num) (by norm_num)
  -- Grouped 4-way max for D_req and d₀
  let D_g1 : ℝ := max (max D₀_41 (D₀_53 / q)) (max (R_Dr_U1 / q) (2 * R_Dr_U2 / q))
  let D_g2 : ℝ := max (max R_Dr_W (D_logsq / q)) (max (D_53_err / q) (2 * D_54_err / q))
  let D_g3 : ℝ := max (max D_rho_comp D_walk41) (max (1000 / δ_C) (64 / q))
  let D_g4 : ℝ := max (max ((100 : ℝ) ^ (40 : ℕ)) ((16 : ℝ) ^ (60 : ℕ) / q))
    (max (Real.exp (4000000 * Real.log (1 / ν_41))) (16 : ℝ))
  let D_req : ℝ := max (max D_g1 D_g2) (max D_g3 D_g4)
  let d₀_g1 : ℕ := max (max 16 d₀_71) (max d₀_62 d₀_82)
  let d₀ : ℕ := max d₀_g1 (max d₀_lll (Nat.ceil D_req + 1))
  refine ⟨d₀, le_trans (le_max4_1 16 d₀_71 d₀_62 d₀_82) (le_max_left _ _), ?_⟩
  intro d hd
  have hd_g1 : d₀_g1 ≤ d := le_trans (le_max_left _ _) hd
  have hd_g2 : max d₀_lll (Nat.ceil D_req + 1) ≤ d := le_trans (le_max_right _ _) hd
  have hd16 : 16 ≤ d := le_trans (le_max4_1 _ _ _ _) hd_g1
  have hd_71 : d₀_71 ≤ d := le_trans (le_max4_2 _ _ _ _) hd_g1
  have hd_62 : d₀_62 ≤ d := le_trans (le_max4_3 _ _ _ _) hd_g1
  have hd_82 : d₀_82 ≤ d := le_trans (le_max4_4 _ _ _ _) hd_g1
  have hd_lll : d₀_lll ≤ d := le_trans (le_max_left _ _) hd_g2
  have hd_Dreq : D_req ≤ (d : ℝ) := by
    have h1 : Nat.ceil D_req ≤ d := by
      have := le_trans (le_max_right _ _) hd_g2; omega
    exact le_trans (Nat.le_ceil D_req) (by exact_mod_cast h1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hqd_pos : 0 < q * (d : ℝ) := mul_pos hq_pos hd_pos
  have hDg1 : D_g1 ≤ (d : ℝ) := le_trans (le_max4_1 _ _ _ _) hd_Dreq
  have hDg2 : D_g2 ≤ (d : ℝ) := le_trans (le_max4_2 _ _ _ _) hd_Dreq
  have hDg3 : D_g3 ≤ (d : ℝ) := le_trans (le_max4_3 _ _ _ _) hd_Dreq
  have hDg4 : D_g4 ≤ (d : ℝ) := le_trans (le_max4_4 _ _ _ _) hd_Dreq
  have hd_D41 : D₀_41 ≤ (d : ℝ) := le_trans (le_max4_1 _ _ _ _) hDg1
  have hqd_D53 : D₀_53 ≤ q * (d : ℝ) := by
    have h := (div_le_iff₀ hq_pos).mp (le_trans (le_max4_2 _ _ _ _) hDg1); linarith
  have hqd_U1 : R_Dr_U1 * (1 : ℕ) ≤ q * (d : ℝ) := by
    have h := (div_le_iff₀ hq_pos).mp (le_trans (le_max4_3 _ _ _ _) hDg1)
    simp only [Nat.cast_one, mul_one]; linarith
  have hqd_U2 : R_Dr_U2 * (1 : ℕ) ≤ q * (d : ℝ) / 2 := by
    have h := (div_le_iff₀ hq_pos).mp (le_trans (le_max4_4 _ _ _ _) hDg1)
    simp only [Nat.cast_one, mul_one]; linarith
  have hd_W : R_Dr_W * (1 : ℕ) ≤ (d : ℝ) := by simpa using le_trans (le_max4_1 _ _ _ _) hDg2
  have hqd_logsq : D_logsq ≤ q * (d : ℝ) := by
    have h := (div_le_iff₀ hq_pos).mp (le_trans (le_max4_2 _ _ _ _) hDg2); linarith
  have hqd_53err : D_53_err ≤ q * (d : ℝ) := by
    have h := (div_le_iff₀ hq_pos).mp (le_trans (le_max4_3 _ _ _ _) hDg2); linarith
  have hqd2_54err : D_54_err ≤ q * (d : ℝ) / 2 := by
    have h := (div_le_iff₀ hq_pos).mp (le_trans (le_max4_4 _ _ _ _) hDg2); linarith
  have hd_rhocomp : D_rho_comp ≤ (d : ℝ) := le_trans (le_max4_1 _ _ _ _) hDg3
  have hd_walk41 : D_walk41 ≤ (d : ℝ) := le_trans (le_max4_2 _ _ _ _) hDg3
  have hd_pack : 1000 / δ_C ≤ (d : ℝ) := le_trans (le_max4_3 _ _ _ _) hDg3
  have hqd_64 : 64 ≤ q * (d : ℝ) := by
    have h := (div_le_iff₀ hq_pos).mp (le_trans (le_max4_4 _ _ _ _) hDg3); linarith
  have hd_lognu : 4000000 * Real.log (1 / ν_41) ≤ Real.log (d : ℝ) := by
    have h2 := Real.log_le_log (Real.exp_pos _) (le_trans (le_max4_3 _ _ _ _) hDg4)
    rwa [Real.log_exp] at h2
  -- Key derived inequalities on d and ρ
  let ρ : ℝ := (q * (d : ℝ)) ^ (-(1 / 60 : ℝ))
  have hγH_le : (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ 1 / 100 := by
    have hd_100 : ((100 : ℝ) ^ (40 : ℕ)) ≤ (d : ℝ) := le_trans (le_max4_1 _ _ _ _) hDg4
    rw [Real.rpow_neg hd_pos.le, one_div (100 : ℝ)]
    refine inv_anti₀ (by norm_num : (0 : ℝ) < 100) ?_
    have h1 := Real.rpow_le_rpow (by positivity) hd_100 (by norm_num : (0 : ℝ) ≤ 1 / 40)
    have h40 : ((40 : ℕ) : ℝ) * (1 / 40 : ℝ) = 1 := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), h40, Real.rpow_one] at h1
    exact h1
  have hd16_rpow : (d : ℝ) ^ (-(1 / 16 : ℝ)) ≤ 1 / 100 := by
    have h1 : (d : ℝ) ^ (-(1 / 16 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 40 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d)) (by norm_num)
    linarith only [h1, hγH_le]
  have hρ_lo : (q * (d : ℝ)) ^ (-(1 / 20 : ℝ)) ≤ ρ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hqd_64]) (by norm_num)
  have hρ_hi : ρ ≤ (Real.log (q * (d : ℝ))) ^ (-2 : ℤ) := by
    have hsq := hD_logsq (q * (d : ℝ)) hqd_logsq
    have hlog_pos : 0 < Real.log (q * (d : ℝ)) := Real.log_pos (by linarith only [hqd_64])
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    simp only [ρ]
    rw [Real.rpow_neg hqd_pos.le]
    exact inv_anti₀ (pow_pos hlog_pos 2) hsq
  have hρ_small : ρ ≤ 1 / 16 := by
    have hqd_1660 : ((16 : ℝ) ^ (60 : ℕ)) ≤ q * (d : ℝ) := by
      have h := (div_le_iff₀ hq_pos).mp (le_trans (le_max4_2 _ _ _ _) hDg4); linarith only [h]
    simp only [ρ]
    rw [Real.rpow_neg hqd_pos.le, one_div (16 : ℝ)]
    refine inv_anti₀ (by norm_num : (0 : ℝ) < 16) ?_
    have h1 := Real.rpow_le_rpow (by positivity) hqd_1660 (by norm_num : (0 : ℝ) ≤ 1 / 60)
    have h60 : ((60 : ℕ) : ℝ) * (1 / 60 : ℝ) = 1 := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), h60, Real.rpow_one] at h1
    exact h1
  have h4_le_rho : 4 * (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ ρ / 2 := by
    have hcomp := hD_rho_comp (d : ℝ) hd_rhocomp
    have hρ_eq : ρ = q ^ (-(1 / 60 : ℝ)) * (d : ℝ) ^ (-(1 / 60 : ℝ)) :=
      Real.mul_rpow hq_pos.le hd_pos.le
    have hq_inv : q ^ (1 / 60 : ℝ) * q ^ (-(1 / 60 : ℝ)) = 1 := by
      rw [← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero]
    have h1 := mul_le_mul_of_nonneg_left hcomp (Real.rpow_nonneg hq_pos.le (-(1 / 60 : ℝ)))
    rw [← mul_assoc, mul_comm (q ^ (-(1 / 60 : ℝ))), mul_assoc (8 : ℝ), hq_inv, mul_one] at h1
    rw [hρ_eq]; linarith only [h1]
  have h53_gamma : C_53 * ρ * Real.log (q * (d : ℝ)) ≤ 1 / 25 :=
    hD_53_err (q * (d : ℝ)) hqd_53err
  have h54_U2_err : C_54 * (q * (d : ℝ) / 2) ^ (-(1 / 20 : ℝ)) * Real.log (q * (d : ℝ) / 2) ≤ 1 / 100 :=
    hD_54_err (q * (d : ℝ) / 2) hqd2_54err
  have h54_U1_err : C_54 * (q * (d : ℝ)) ^ (-(1 / 20 : ℝ)) * Real.log (q * (d : ℝ)) ≤ 1 / 100 :=
    hD_54_err (q * (d : ℝ)) (by linarith only [hqd2_54err, hqd_pos])
  have h54_W_err : C_54 * (d : ℝ) ^ (-(1 / 20 : ℝ)) * Real.log (d : ℝ) ≤ 1 / 100 :=
    hD_54_err (d : ℝ) (by
      have hqd_le_d : q * (d : ℝ) / 2 ≤ (d : ℝ) := by nlinarith only [hq_le1, hd_pos]
      linarith only [hqd2_54err, hqd_le_d])
  -- Instantiate inner (M_g, T₀) from every lemma at this fixed d
  obtain ⟨M_g_41, T₀_41, _, _, h41_T⟩ := h41_D (d : ℝ) hd_D41
  obtain ⟨M_g_53, T₀_53, _, _, h53_T⟩ := h53_D (q * (d : ℝ)) ρ hqd_D53 hρ_lo hρ_hi
  obtain ⟨M_g_U1, T₀_U1, _, _, h54_U1_T⟩ := h54_U1 (q * (d : ℝ)) 1 le_rfl hqd_U1
  obtain ⟨M_g_U2, T₀_U2, _, _, h54_U2_T⟩ := h54_U2 (q * (d : ℝ) / 2) 1 le_rfl hqd_U2
  obtain ⟨M_g_W, T₀_W, _, _, h54_W_T⟩ := h54_W (d : ℝ) 1 le_rfl hd_W
  obtain ⟨M_g_62, T₀_62, _, _, h62_T⟩ := h62_d d hd_62
  obtain ⟨M_g_71, T₀_71, _, _, h71_T⟩ := h71_body d hd_71
  obtain ⟨M_g_82, T₀_82, _, _, h82_T⟩ := h82_d d hd_82
  -- Grouped 4-way max for M_g and T₀
  let M_g1 : ℝ := max (max M_g_41 M_g_53) (max M_g_U1 M_g_U2)
  let M_g2 : ℝ := max (max M_g_W M_g_62) (max M_g_71 M_g_82)
  let M_g : ℝ := max (max M_g1 M_g2) 4000000
  have hMg_pos : 0 < M_g := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4000000) (le_max_right _ _)
  let T_g1 : ℝ := max (max T₀_41 T₀_53) (max T₀_U1 T₀_U2)
  let T_g2 : ℝ := max (max T₀_W T₀_62) (max T₀_71 T₀_82)
  let T_g3 : ℝ := max (max (100 : ℝ) (d : ℝ))
    (max (((1 / ν_41) ^ (200 : ℕ)) ^ 2) (1000000 * (d : ℝ) ^ (6 : ℕ) / δ_C))
  let T_g4 : ℝ := max (100 / δ_Z) (1000 / η₀_71)
  let T₀ : ℝ := max (max T_g1 T_g2) (max T_g3 T_g4)
  have hT₀_ge2 : 2 ≤ T₀ := le_trans (by norm_num : (2 : ℝ) ≤ 100)
    (le_trans (le_max4_1 _ _ _ _) (le_max4_3 _ _ _ _))
  refine ⟨M_g, T₀, hMg_pos, hT₀_ge2, ?_⟩
  intro T hT V _ _ _ H _ L R _ _ hbip hcardV hgirth hP_H hB_H
  -- Unpack T ≥ T₀ bounds
  have hTg1 : T_g1 ≤ T := le_trans (le_max4_1 _ _ _ _) hT
  have hTg2 : T_g2 ≤ T := le_trans (le_max4_2 _ _ _ _) hT
  have hTg3 : T_g3 ≤ T := le_trans (le_max4_3 _ _ _ _) hT
  have hTg4 : T_g4 ≤ T := le_trans (le_max4_4 _ _ _ _) hT
  have hT_41 : T₀_41 ≤ T := le_trans (le_max4_1 _ _ _ _) hTg1
  have hT_53 : T₀_53 ≤ T := le_trans (le_max4_2 _ _ _ _) hTg1
  have hT_U1 : T₀_U1 ≤ T := le_trans (le_max4_3 _ _ _ _) hTg1
  have hT_U2 : T₀_U2 ≤ T := le_trans (le_max4_4 _ _ _ _) hTg1
  have hT_W : T₀_W ≤ T := le_trans (le_max4_1 _ _ _ _) hTg2
  have hT_62 : T₀_62 ≤ T := le_trans (le_max4_2 _ _ _ _) hTg2
  have hT_71 : T₀_71 ≤ T := le_trans (le_max4_3 _ _ _ _) hTg2
  have hT_82 : T₀_82 ≤ T := le_trans (le_max4_4 _ _ _ _) hTg2
  have hT_100 : 100 ≤ T := le_trans (le_max4_1 _ _ _ _) hTg3
  have hT_d : (d : ℝ) ≤ T := le_trans (le_max4_2 _ _ _ _) hTg3
  have hT_nu41 : ((1 / ν_41) ^ (200 : ℕ)) ^ 2 ≤ T := le_trans (le_max4_3 _ _ _ _) hTg3
  have hT_d6 : 1000000 * (d : ℝ) ^ (6 : ℕ) / δ_C ≤ T := le_trans (le_max4_4 _ _ _ _) hTg3
  have hT_dZ : 100 / δ_Z ≤ T := le_trans (le_max_left _ _) hTg4
  have hT_eta71 : 1000 / η₀_71 ≤ T := le_trans (le_max_right _ _) hTg4
  have hT_2 : 2 ≤ T := by linarith only [hT_100]
  have hT_pos : 0 < T := by linarith only [hT_100]
  have hlog_cond : Real.log (d : ℝ) ≤ 10000 * Real.log T := by
    have h1 := Real.log_le_log hd_pos hT_d
    have h2 : 0 < Real.log T := Real.log_pos (by linarith only [hT_2])
    linarith only [h1, h2]
  have hgirth_of : ∀ M : ℝ, M ≤ M_g → girthGt H (Nat.ceil (M * Real.log T)) := by
    intro M hM u p hp
    have hceil := Nat.ceil_mono (mul_le_mul_of_nonneg_right hM (Real.log_nonneg (by linarith only [hT_2])))
    exact lt_of_le_of_lt hceil (hgirth u p hp)
  have hMg1 : M_g1 ≤ M_g := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMg2 : M_g2 ≤ M_g := le_trans (le_max_right _ _) (le_max_left _ _)
  -- Degree bounds and balance on H
  have hdeg_H : ∀ x : V, (9 / 10 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧
      (H.degree x : ℝ) ≤ (11 / 10 : ℝ) * (d : ℝ) := by
    intro x
    have hγnn : 0 ≤ (d : ℝ) ^ (-(1 / 40 : ℝ)) := Real.rpow_nonneg hd_pos.le _
    have hdb := ConditionB.degree_bounds hbip hγnn (by linarith only [hγH_le]) hB_H x
    constructor
    · have h1 : (9 / 10 : ℝ) * (d : ℝ) ≤ (d : ℝ) / (1 + (d : ℝ) ^ (-(1 / 40 : ℝ))) := by
        rw [le_div_iff₀ (by linarith only [hγnn])]; nlinarith only [hγH_le, hd_pos]
      linarith only [h1, hdb.1]
    · have h1 : (d : ℝ) / (1 - (d : ℝ) ^ (-(1 / 40 : ℝ))) ≤ (11 / 10 : ℝ) * (d : ℝ) := by
        rw [div_le_iff₀ (by linarith only [hγH_le])]; nlinarith only [hγH_le, hd_pos]
      linarith only [h1, hdb.2]
  have hdeg_H_half : ∀ x : V, (1 / 2 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧
      (H.degree x : ℝ) ≤ 2 * (d : ℝ) := fun x => by
    have := hdeg_H x; constructor <;> linarith only [this.1, this.2, hd_pos]
  have hpos_deg : ∀ x : V, 0 < H.degree x := fun x =>
    Nat.cast_pos.mp (by linarith only [(hdeg_H x).1, hd_pos] : (0 : ℝ) < (H.degree x : ℝ))
  have hV_bal : (Finset.univ.filter (· ∈ L)).card = (Finset.univ.filter (· ∈ R)).card :=
    ConditionB.card_left_eq_card_right hbip hd_pos hB_H
  -- Step 2: Sample U₀ via h41, balance to U via step2a, bisect and build P_base via step2b
  let extraRows_H : Finset (Finset V) := Finset.univ.image (fun x : V => H.neighborFinset x)
  have hbp_H : (BlockPartition.singletons hbip).SatisfiesCycleCond (Nat.ceil (M_g_41 * Real.log T)) :=
    BlockPartition.SatisfiesCycleCond.of_no_short_cycle _
      (hgirth_of M_g_41 (le_trans (le_max4_1 _ _ _ _) hMg1))
  obtain ⟨U₀, hU₀_ne, hU₀_deg, hU₀_P, hU₀_const⟩ :=
    h41_T T hT_41 H L R (BlockPartition.singletons hbip) (fun _ => q) extraRows_H
      hcardV hbp_H hdeg_H_half hP_H (fun _ => ⟨le_rfl, hq_le1⟩)
      (fun A hA => by
        rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
        rw [H.card_neighborFinset_eq_degree]; exact hdeg_H_half x)
      (fun x => by
        have hsub : extraRows_H.filter (fun A => x ∈ A) ⊆
            (H.neighborFinset x).image (fun y => H.neighborFinset y) := by
          intro A hA
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hA).1 with ⟨y, _, rfl⟩
          exact Finset.mem_image.mpr ⟨y, (H.mem_neighborFinset x y).mpr
            ((H.mem_neighborFinset y x).mp (Finset.mem_filter.mp hA).2).symm, rfl⟩
        have hle1 : ((extraRows_H.filter (fun A => x ∈ A)).card : ℝ) ≤ (H.degree x : ℝ) := by
          rw [← H.card_neighborFinset_eq_degree]
          exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_image_le
        exact le_trans hle1 (hdeg_H_half x).2)
  obtain ⟨_, hU₀_loc, hU₀_en⟩ := hU₀_const q (fun _ => rfl)
  obtain ⟨U, hU_ne, hU_P, hU_B, hU_mass, hU_nbhd_exists, hU_loc, hU_en, hU_bal, hDelta_U⟩ :=
    step2a_balance_U H L R hbip hd16 hq_pos hγH_le hd16_rpow hρ_small h4_le_rho h53_gamma
      hcardV (hgirth_of M_g_53 (le_trans (le_max4_2 _ _ _ _) hMg1)) hB_H hdeg_H_half hpos_deg
      U₀ hU₀_ne hU₀_deg hU₀_P hU₀_loc hU₀_en
      (fun extraRows => by
        have : Nonempty U₀ := hU₀_ne.to_subtype
        exact h53_T T hT_53 (induceFinset H U₀) (induceLeft L U₀) (induceRight R U₀)
          ((BlockPartition.singletons hbip).induce U₀) extraRows)
  obtain ⟨H₁, M, P_base, _, _, _, s, hH₁_le, hH₁_P, hH₁_B, hMP, hP_le_U, hP_disj_H1,
      hM_pm, hP_LF, hP_comp, hP_int, hP_beta, hs_ge1, hP₀_card, hP₀_bal, hs_le⟩ :=
    step2b_bisect_and_base_paths H L R hbip hd16 hq_pos hq_le1
      (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      h54_U1_err h54_U2_err hcardV
      (hgirth_of M_g_U1 (le_trans (le_max4_3 _ _ _ _) hMg1))
      (hgirth_of M_g_U2 (le_trans (le_max4_4 _ _ _ _) hMg1))
      (hgirth_of M_g_62 (le_trans (le_max4_2 _ _ _ _) hMg2))
      hP_H hB_H hdeg_H_half hpos_deg U hU_ne hU_bal hU_P hU_B
      (fun G _ bp h1 h2 h3 h4 => by
        have : Nonempty U := hU_ne.to_subtype
        obtain ⟨σ, hσ1, hσ2, _, _, _, hσ6, hσ7⟩ :=
          h54_U1_T T hT_U1 G (induceLeft L U) (induceRight R U) bp G le_rfl h1 h2 h3 h4
        exact ⟨σ, hσ1, hσ2, hσ6, hσ7⟩)
      (fun G _ bp h1 h2 h3 h4 => by
        have : Nonempty U := hU_ne.to_subtype
        obtain ⟨σ, hσ1, hσ2, _, _, _, hσ6, hσ7⟩ :=
          h54_U2_T T hT_U2 G (induceLeft L U) (induceRight R U) bp G le_rfl h1 h2 h3 h4
        exact ⟨σ, hσ1, hσ2, hσ6, hσ7⟩)
      (fun M' J' _ _ D_J h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
        (h62_T T hT_62 H L R U M' J' D_J h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14).1)
  let P₀ : Finset V := (endSet P_base).map ⟨Subtype.val, Subtype.val_injective⟩
  have hP₀_sub_U : P₀ ⊆ U := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
  -- Step 3: Choose s - 1 vertex-disjoint even switch cycles disjoint from U
  have hq_le18 : q ≤ 1 / 8 := le_trans (min_le_left _ _) (by norm_num)
  obtain ⟨Cyc, _, CVert, hCyc_le, hCVert_disj_U, hC_disj, hC_ev4, hCyc_adj, hCyc_deg,
      hCyc_reach, hC_mass, hC_beta⟩ :=
    step3_choose_switches H L R hbip hd16 hT_100 hT_d hq_le18 hδC_pos hδC_le1
      (hd₀_lll d hd_lll) hd_pack (hD_walk41 (d : ℝ) hd_walk41) hT_d6 hcardV
      (hgirth_of 4000000 (le_max_right _ _)) hdeg_H hdeg_H_half hpos_deg U (fun x => (hU_mass x).2) hs_le
  let C : Finset V := Finset.univ.biUnion CVert
  have hUC_disj : Disjoint U C := by
    rw [Finset.disjoint_left]
    intro x hxU hxC
    rcases Finset.mem_biUnion.mp hxC with ⟨i, _, hxi⟩
    exact Finset.disjoint_left.mp (hCVert_disj_U i) hxi hxU
  have hCVert_disj_P0 : ∀ i, Disjoint (CVert i) P₀ := fun i =>
    Disjoint.mono_right hP₀_sub_U (hCVert_disj_U i)
  -- Step 4: Apply h72 to P₀ and Cyc, then h71 with forbidden set U ∪ C and terminals P₀ ∪ C
  obtain ⟨Pair, _, hPair_on, h72_cont⟩ :=
    h72 s P₀ Cyc CVert hs_ge1 hP₀_card hCVert_disj_P0 hC_disj hC_ev4 hCyc_adj hCyc_deg hCyc_reach
  let K : ℕ := sec6_K d T
  let ℓ : ℕ := sec6_ell d T
  obtain ⟨_, hK_ge16, hK_lb, _, _⟩ := sec6_K_bounds hd16 hT_2 hlog_cond
  have hnu41_T : ν_41 ^ (-(2 * (ℓ : ℤ))) ≤ T :=
    nu_neg_two_ell_le_T hν41_pos (by linarith only [hν41_lt_14]) hd16 hT_2 hd_lognu hT_nu41 hlog_cond
  obtain ⟨hC_coeff, hA_coeff, h2K6_T10, hT7_le_dZ, hB_coeff⟩ :=
    step4_zpow_bounds hT_2 hK_ge16 hK_lb hν41_pos hν41_le_ν71 hδZ_pos hη₀_71_pos
      hnu41_T hT_dZ hT_eta71
  have hUC_mass_71 : ∀ x : V, rwMass H 1 x (U ∪ C) ≤ η₀_71 := by
    intro x
    have h1 := rwMass_union_le H 1 x U C
    have h2 := (hU_mass x).2
    have h3 : rwMass H 1 x C ≤ 2 * δ_C := hC_mass x
    have hq_71 : q ≤ η₀_71 / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hδC_71 : δ_C ≤ η₀_71 / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith only [h1, h2, h3, hq_71, hδC_71, hη₀_71_pos]
  have hUC_loc_71 : ∀ g ∈ spectralSubspace H ν_71,
      ∑ x ∈ U ∪ C, localDirichlet H x g ≤ η₀_71 * dirichletEnergy H g := by
    intro g hg
    have hg41 : g ∈ spectralSubspace H ν_41 := spectralSubspace_anti H hν41_le_ν71 hg
    rw [Finset.sum_union hUC_disj]
    have hU_part := hU_loc g hg41
    have hC_part : ∑ x ∈ C, localDirichlet H x g ≤
        4 * 1 * T ^ 2 * (2 * (K : ℝ) ^ (-6 : ℤ)) * ν_71 ^ (-(2 * (ℓ : ℤ))) * dirichletEnergy H g :=
      eq42_localDirichlet_on_subset H hpos_deg hν71_pos zero_le_one hP_H hg hC_beta
    have hC_coeff' : 4 * 1 * T ^ 2 * (2 * (K : ℝ) ^ (-6 : ℤ)) * ν_71 ^ (-(2 * (ℓ : ℤ))) ≤ η₀_71 / 4 :=
      hC_coeff
    have hq_71 : q ≤ η₀_71 / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hE_nn := dirichletEnergy_nonneg H g
    nlinarith only [hU_part, hC_part, hC_coeff', hq_71, hE_nn, hη₀_71_pos]
  have hA_beta : rwMassLe H ℓ (P₀ ∪ C) ((K : ℝ) ^ (-5 : ℤ)) := fun x => by
    have h1 := rwMass_union_le H ℓ x P₀ C
    have h2 : rwMass H ℓ x P₀ ≤ (K : ℝ) ^ (-7 : ℤ) := hP_beta x
    have h3 : rwMass H ℓ x C ≤ 2 * (K : ℝ) ^ (-6 : ℤ) := hC_beta x
    have h4 : (K : ℝ) ^ (-7 : ℤ) + 2 * (K : ℝ) ^ (-6 : ℤ) ≤ (K : ℝ) ^ (-5 : ℤ) := hA_coeff
    linarith only [h1, h2, h3, h4]
  obtain ⟨Q, _, Z, hQ_le, hZ_disj_UC, hQ_adj_in, hQ_no_AA, hQ_degA, hQ_degZ, hQ_deg0, hQ_reach,
      hQ_acyc, hZ_mass, hZ_beta⟩ :=
    h71_T T hT_71 H L R (U ∪ C) (P₀ ∪ C) Pair hbip hcardV
      (hgirth_of M_g_71 (le_trans (le_max4_3 _ _ _ _) hMg2))
      hP_H hB_H hUC_mass_71 hUC_loc_71 (Finset.union_subset_union_left hP₀_sub_U) hA_beta hPair_on
  -- Step 5: Remainder W = univ \ (U ∪ B), balance, (P), (B), and path cover F_W
  let B : Finset V := C ∪ Z
  let W : Finset V := Finset.univ \ (U ∪ B)
  have hUB_disj : Disjoint U B :=
    Finset.disjoint_union_right.mpr ⟨hUC_disj, (Disjoint.mono_right Finset.subset_union_left hZ_disj_UC).symm⟩
  have hW_bal : (W.filter (· ∈ L)).card = (W.filter (· ∈ R)).card :=
    balanced_W_of_P0_cycles_Q H L R hbip hV_bal U P₀ Z hU_bal Cyc CVert hCyc_le hC_disj
      hCyc_adj hCyc_deg hP₀_bal Q hQ_le hUC_disj hP₀_sub_U hZ_disj_UC hQ_degA hQ_degZ hQ_deg0
  let δ_tot : ℝ := 2 * δ_C + δ_Z
  have hδ_tot_nn : 0 ≤ δ_tot := by dsimp only [δ_tot]; linarith only [hδC_pos, hδZ_pos]
  have hB_beta : rwMassLe H ℓ B (2 * T ^ (-10 : ℤ)) := fun x => by
    have h1 := rwMass_union_le H ℓ x C Z
    have h2 : rwMass H ℓ x C ≤ 2 * (K : ℝ) ^ (-6 : ℤ) := hC_beta x
    have h3 : rwMass H ℓ x Z ≤ T ^ (-10 : ℤ) := hZ_beta x
    have h4 : 2 * (K : ℝ) ^ (-6 : ℤ) ≤ T ^ (-10 : ℤ) := h2K6_T10
    linarith only [h1, h2, h3, h4]
  have hUB_mass : ∀ x : V, rwMass H 1 x (U ∪ B) ≤ 4 * q + 2 * δ_tot := fun x => by
    have h1 := rwMass_union_le H 1 x U B
    have h2 := rwMass_union_le H 1 x C Z
    have h3 : rwMass H 1 x C ≤ 2 * δ_C := hC_mass x
    dsimp only [B, δ_tot] at h1 ⊢
    linarith only [h1, h2, (hU_mass x).2, h3, hZ_mass x, hq_pos, hδC_pos, hδZ_pos]
  have hUB_loc : ∀ g ∈ spectralSubspace H ν_41,
      ∑ x ∈ U ∪ B, localDirichlet H x g ≤ (4 * q + 2 * δ_tot) * dirichletEnergy H g := by
    intro g hg
    rw [Finset.sum_union hUB_disj]
    have h1 := hU_loc g hg
    have h2 := eq42_localDirichlet_on_subset H hpos_deg hν41_pos zero_le_one hP_H hg hB_beta
    have hE_nn := dirichletEnergy_nonneg H g
    dsimp only [δ_tot]
    nlinarith only [h1, h2, hB_coeff, hδC_pos, hδZ_pos, hE_nn]
  have hη51_le : 4 * q + 2 * δ_tot ≤ η₀_51 := by
    have hq_51 : q ≤ η₀_51 / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδC_51 : δ_C ≤ η₀_51 / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδZ_51 : δ_Z ≤ η₀_51 / 8 := min_le_right _ _
    dsimp only [δ_tot]
    linarith only [hq_51, hδC_51, hδZ_51, hη₀_51_pos]
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have h51_out := h51_body (d : ℝ) T (4 * q + 2 * δ_tot) hd_ge1 hT_2
    (by linarith only [hq_pos, hδ_tot_nn]) hη51_le H (U ∪ B) hdeg_H_half hP_H hUB_mass
    (fun g hg => hUB_loc g (spectralSubspace_anti H (le_trans hν41_le_ν71 hν71_le_18) hg))
  have hW_ne : W.Nonempty := h51_out.1
  have hW_P : ConditionP (induceFinset H W) C_P_W T := h51_out.2.1
  have hqδ_small : q + δ_tot ≤ 1 / 1000000 := by
    have hq_s : q ≤ 1 / 4000000 := min_le_left _ _
    have hδC_s : δ_C ≤ 1 / 8000000 := min_le_left _ _
    have hδZ_s : δ_Z ≤ 1 / 4000000 := min_le_left _ _
    dsimp only [δ_tot]
    linarith only [hq_s, hδC_s, hδZ_s]
  have hW_B : ConditionB (induceFinset H W) (induceLeft L W) (induceRight R W) (d : ℝ) (1 / 20) :=
    conditionB_on_W_of_q_cancel H L R hbip U B hUB_disj hd16 hq_pos hδ_tot_nn hqδ_small
      hν41_pos (by linarith only [hν41_lt_14]) hT_2 hγH_le (by norm_num) hP_H hB_H hdeg_H hU_B
      hDelta_U hW_bal hUB_mass hUB_loc hU_en hB_beta hnu41_T
      (by dsimp only [δ_tot]; linarith only [hT7_le_dZ, hδC_pos])
  obtain ⟨F_W, _, A₁, A₂, hW_mindeg, hFW_le, hFW_LF, hFW_no0, hFW_ends, hA₁_ball, hA₂_ball⟩ :=
    step5_cover_W H L R hbip hd16 hq_le1
      (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      h54_W_err hcardV
      (hgirth_of M_g_W (le_trans (le_max4_1 _ _ _ _) hMg2))
      (hgirth_of M_g_62 (le_trans (le_max4_2 _ _ _ _) hMg2))
      hP_H hB_H W hW_ne hW_P hW_B
      (fun h1 h2 h3 h4 => by
        have : Nonempty W := hW_ne.to_subtype
        obtain ⟨σ, hσ1, hσ2, _, _, _, hσ6, hσ7⟩ :=
          h54_W_T T hT_W (induceFinset H W) (induceLeft L W) (induceRight R W)
            (BlockPartition.singletons (hbip.induce W)) (induceFinset H W) le_rfl h1 h2 h3 h4
        exact ⟨σ, hσ1, hσ2, hσ6, hσ7⟩)
      (fun M' J' _ _ D_J h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
        (h62_T T hT_62 H L R W M' J' D_J h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14).2)
  -- Step 6: Apply h82 to attach W to U, then assemble Hamilton cycle via step6
  have hP_H_82 : ConditionP H C_P_82 T :=
    hP_H.mono_const (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg T))
  have hH₁_P_82 : ConditionP H₁ C_P_82 T :=
    hH₁_P.mono_const (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg T))
  have hUW_disj : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left B hxU)
  obtain ⟨F_out, _, hFout_le, hFout_in, hFout_degP0, hFout_degRest, hFout_deg0, hFout_acyc⟩ :=
    h82_T T hT_82 H L R U W M P_base H₁ (q * (d : ℝ) / 2) F_W A₁ A₂ hbip hcardV
      (hgirth_of M_g_82 (le_trans (le_max4_4 _ _ _ _) hMg2))
      hP_H_82 hB_H hU_ne hUW_disj hW_bal hU_nbhd_exists hMP hP_le_U hH₁_le hP_disj_H1
      hM_pm hP_LF hP_comp hP_int (by linarith only [hqd_pos]) (by nlinarith only [hq_le1, hd_pos]) hH₁_P_82
      (hH₁_B.mono_gamma (by norm_num)) hW_mindeg hFW_le hFW_LF hFW_no0 hFW_ends hA₁_ball hA₂_ball
  exact step6_assemble_hamiltonian H U P₀ Z Cyc CVert hCyc_le hP₀_sub_U hUC_disj hZ_disj_UC
    Pair Q F_out hQ_le hQ_adj_in hQ_no_AA hQ_degA hQ_degZ hQ_deg0 hQ_reach hQ_acyc
    hFout_le hFout_in hFout_degP0 hFout_degRest hFout_deg0 hFout_acyc h72_cont

/-- **Theorem 1.2 (`2612.05410v1`, Section 9)**:
Assembling Lemmas 4.1, 5.1, 5.3, 5.4, 6.2, 7.1, 7.2, and 8.2 proves `Spec.Prop_Theorem12`
for arbitrary `C_P > 0` by rescaling `T ↦ (√C_P + 1) * T` to reduce to `C_P = 1`. -/
theorem theorem12_of_lemmas
    (h41 : Spec.Prop_Lemma41)
    (h51 : Spec.Prop_Lemma51)
    (h53 : Spec.Prop_Lemma53)
    (h54 : Spec.Prop_Lemma54)
    (h62 : Spec.Prop_Lemma62)
    (h71 : Spec.Prop_Lemma71)
    (h72 : Spec.Prop_Lemma72)
    (h82 : Spec.Prop_Lemma82) :
    Spec.Prop_Theorem12 := by
  obtain ⟨d₀, hd₀_16, hunit⟩ := theorem12_unit_of_lemmas h41 h51 h53 h54 h62 h71 h72 h82
  refine ⟨d₀, hd₀_16, fun d hd C_P hCP => ?_⟩
  obtain ⟨M_g_u, T₀_u, hMg_u, hT₀_u, hbody⟩ := hunit d hd
  let scale : ℝ := Real.sqrt C_P + 1
  have hscale_gt1 : 1 < scale := by
    have : 0 < Real.sqrt C_P := Real.sqrt_pos.mpr hCP
    linarith
  have hscale_sq : C_P ≤ scale ^ 2 := by
    have hsq : Real.sqrt C_P ^ 2 = C_P := Real.sq_sqrt hCP.le
    have hnn : 0 ≤ Real.sqrt C_P := Real.sqrt_nonneg C_P
    nlinarith
  refine ⟨2 * M_g_u, max T₀_u scale, by linarith, le_trans hT₀_u (le_max_left _ _), ?_⟩
  intro T hT V _ _ _ H _ L R _ _ hbip hcardV hgirth hP hB
  let T' : ℝ := scale * T
  have hT_ge_T0 : T₀_u ≤ T := le_trans (le_max_left _ _) hT
  have hT_ge_sc : scale ≤ T := le_trans (le_max_right _ _) hT
  have hT_le_T' : T ≤ T' := by nlinarith
  have hT'_ge : T₀_u ≤ T' := le_trans hT_ge_T0 hT_le_T'
  have hcardV' : (Fintype.card V : ℝ) ≤ Real.exp T' :=
    le_trans hcardV (Real.exp_le_exp.mpr hT_le_T')
  have hgirth' : girthGt H (Nat.ceil (M_g_u * Real.log T')) := by
    have hlog_sc : Real.log scale ≤ Real.log T := Real.log_le_log (by linarith) hT_ge_sc
    have hlog_T' : Real.log T' = Real.log scale + Real.log T :=
      Real.log_mul (by linarith) (by linarith)
    have hmul_le : M_g_u * Real.log T' ≤ 2 * M_g_u * Real.log T := by nlinarith
    have hceil_le : Nat.ceil (M_g_u * Real.log T') ≤ Nat.ceil (2 * M_g_u * Real.log T) :=
      Nat.ceil_mono hmul_le
    exact fun u p hp => lt_of_le_of_lt hceil_le (hgirth u p hp)
  have hP' : ConditionP H 1 T' := by
    refine hP.mono_const ?_
    have hsq_T : 0 ≤ T ^ 2 := sq_nonneg T
    calc C_P * T ^ 2 ≤ scale ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right hscale_sq hsq_T
      _ = 1 * T' ^ 2 := by simp only [T']; ring
  exact hbody T' hT'_ge H L R hbip hcardV' hgirth' hP' hB

end Conjectures.Erdos.P585
