import Mathlib

/- W6-G10b. Weighted retention of correct pairs for the high-variation argument. -/
namespace SCG10bVProof
open Finset
variable {J : Type}

theorem pairMass {n : ℕ} (hn : 0 < n) (F : Finset J) (w : J → ℝ)
    (hw : ∀ x ∈ F, 0 ≤ w x) (ht : ∑ x ∈ F, w x = 1)
    (C : J → Fin (2*n) → Prop) [∀ x i, Decidable (C x i)]
    (hb : ∀ i, (∑ x ∈ F, if C x i then 0 else w x) ≤ 1/4) :
    (1:ℝ)/2 ≤ ∑ x ∈ F.filter (fun x => n ≤ (univ.filter (C x)).card), w x := by
  classical
  let bad (x : J) (i : Fin (2*n)) : ℝ := if C x i then 0 else w x
  let keep (x : J) := n ≤ (univ.filter (C x)).card
  have lower (x : J) (hx : x ∈ F) :
      (if keep x then (0:ℝ) else w x) * (n:ℝ) ≤ ∑ i, bad x i := by
    have hp := hw x hx
    by_cases hg : keep x
    · simp only [hg, ↓reduceIte,zero_mul]
      apply sum_nonneg
      intro i _
      unfold bad
      split <;> simp [hp]
    · have c := card_filter_add_card_filter_not (s := univ) (C x)
      rw [card_univ,Fintype.card_fin] at c
      have hle : n ≤ (univ.filter fun i => ¬ C x i).card := by
        unfold keep at hg
        omega
      have eq : (∑ i, bad x i) = ∑ _i ∈ univ.filter (fun i => ¬ C x i), w x := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : C x i <;> simp [bad,h]
      rw [eq,sum_const,nsmul_eq_mul,ite_eq_right hg,mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hp
  have full : (∑ x ∈ F, if keep x then (0:ℝ) else w x) * (n:ℝ) ≤ (2*(n:ℝ))*(1/4) := by
    rw [sum_mul]
    refine (sum_le_sum lower).trans ?_
    rw [sum_comm]
    have hu : (∑ i : Fin (2*n), ∑ x ∈ F, bad x i) ≤ ∑ _i : Fin (2*n), (1:ℝ)/4 :=
      sum_le_sum (fun i _ => hb i)
    simpa [nsmul_eq_mul] using hu
  have hbad : (∑ x ∈ F, if keep x then (0:ℝ) else w x) ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hn : (0:ℝ) < n)
    linarith
  have hsum : (∑ x ∈ F.filter keep, w x) +
      (∑ x ∈ F, if keep x then (0:ℝ) else w x) = 1 := by
    rw [sum_filter,← sum_add_distrib,← ht]
    apply sum_congr rfl
    intro x _
    split <;> simp
  change (1:ℝ)/2 ≤ ∑ x ∈ F.filter keep, w x
  linarith
end SCG10bVProof

theorem Conjectures.SampleCompression.RetainedPairMass : (by
  classical
  exact ∀ (J : Type) (n : ℕ), 0 < n → ∀ (F : Finset J) (w : J → ℝ),
    (∀ x ∈ F, 0 ≤ w x) → (∑ x ∈ F, w x) = 1 →
    ∀ (C : J → Fin (2*n) → Prop) [∀ x i, Decidable (C x i)],
      (∀ i, (∑ x ∈ F, if C x i then 0 else w x) ≤ 1/4) →
      (1:ℝ)/2 ≤ ∑ x ∈ F.filter (fun x => n ≤ (Finset.univ.filter (C x)).card), w x) := by
  intro J n hn F w hw ht C inst hb
  exact SCG10bVProof.pairMass hn F w hw ht C hb
