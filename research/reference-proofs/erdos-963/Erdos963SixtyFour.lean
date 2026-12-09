import Erdos963Dyadic

/-! Transfer the sixty-four-point layer between the integer and real formulations.
The integer model and reflection lemma are from Plasma AI's Apache-2.0 proof in
`Erdos963NearLog`. -/

open scoped Classical BigOperators
noncomputable section

namespace Erdos963SixtyFour

open Erdos.Problem963 Erdos963Dyadic

def HasSubset {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (k : ℕ) : Prop :=
  ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set G)

theorem transfer_from_integer {k n : ℕ}
    (hInt : ∀ S : Finset ℤ, S.card = n → HasSubset S k) (A : Finset ℝ) (hA : A.card = n) :
    HasSubset A k := by
  obtain ⟨g,hg,hrel⟩ := exists_integer_subset_sum_model A
  let M : Finset ℤ := (Finset.univ : Finset A).image g
  have hm : M.card = n := by simpa [M,Finset.card_image_of_injective _ hg] using hA
  obtain ⟨B,hBM,hB,hDB⟩ := hInt M hm
  obtain ⟨T,_,hT⟩ := Finset.subset_image_iff.mp (show B ⊆ (Finset.univ : Finset A).image g from hBM)
  have hd := addDissociated_image_of_subset_sum_reflection g (fun a : A => (a.1 : ℝ))
    hg Subtype.val_injective (fun X Y => (hrel X Y).symm) T (by simpa only [hT] using hDB)
  refine ⟨T.image Subtype.val, ?_, ?_, hd⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact a.property
  · simpa only [← hT, Finset.card_image_of_injective T hg,
      Finset.card_image_of_injective T Subtype.val_injective] using hB

theorem subset_of_real_layer {k n : ℕ} (h : ∀ S : Finset ℝ, S.card = n → HasSubset S k)
    (A : Finset ℤ) (hn : A.card = n) : HasSubset A k := by
  let f : ℤ → ℝ := (↑·)
  have hf : Function.Injective f := Int.cast_injective
  let B := A.image f
  have hB : B.card = n := by simpa only [B,Finset.card_image_of_injective _ hf] using hn
  obtain ⟨D,hDB,hD,hd⟩ := h B hB
  obtain ⟨T,hTA,hT⟩ := Finset.subset_image_iff.mp (show D ⊆ A.image f from hDB)
  have hsum (X Y : Finset ℤ) : (∑ a ∈ X, f a) = ∑ a ∈ Y, f a ↔
      (∑ a ∈ X, id a) = ∑ a ∈ Y, id a := by
    have hc (Z : Finset ℤ) : (∑ a ∈ Z, f a) = f (∑ a ∈ Z, id a) :=
      (map_sum (Int.castAddHom ℝ) id Z).symm
    rw [hc, hc]
    exact hf.eq_iff
  have hs := addDissociated_image_of_subset_sum_reflection f id hf Function.injective_id
    hsum T (by simpa only [hT] using hd)
  exact ⟨T,hTA,by simpa only [← hT, Finset.card_image_of_injective T hf] using hD,by simpa using hs⟩

theorem integer_iff_real (k n : ℕ) :
    (∀ S : Finset ℤ, S.card = n → HasSubset S k) ↔
    (∀ S : Finset ℝ, S.card = n → HasSubset S k) :=
  ⟨transfer_from_integer,subset_of_real_layer⟩

/-- The integer case at one cardinality gives the entire next interval in the frozen lower bound. -/
theorem sixty_four_through_127 (h : ∀ S : Finset ℤ, S.card = 64 → HasSubset S 6) :
    ∀ n, 64 ≤ n → n ≤ 127 → Nat.log 2 n ≤ minimum n := by
  intro n hlo hhi
  obtain ⟨A,hA,hmin⟩ := minimizes n
  obtain ⟨T,hTA,hT⟩ := Finset.exists_subset_card_eq (show 64 ≤ A.card by omega)
  obtain ⟨B,hBT,hB,hD⟩ := transfer_from_integer h T hT
  have hd : Dissociated B := fun X hX Y hY he => hD hX hY he
  have hdim : B.card ≤ dimension A := Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hBT.trans hTA), hd⟩)
  have hlog : Nat.log 2 n ≤ 6 := (Nat.log_mono_right hhi).trans (by decide : Nat.log 2 127 ≤ 6)
  omega

#print axioms integer_iff_real
#print axioms sixty_four_through_127

end Erdos963SixtyFour
