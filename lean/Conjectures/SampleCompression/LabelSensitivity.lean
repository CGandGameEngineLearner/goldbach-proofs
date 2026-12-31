import Mathlib
import Conjectures.SampleCompression.LabelSensitivity.Lower
import Conjectures.SampleCompression.LabelSensitivity.Upper
import Conjectures.SampleCompression.LabelSensitivity.SixLower
import Conjectures.SampleCompression.LabelSensitivity.SixCover

/-!
A sharp cost for prediction from labeled pairs in a saturated class.
The finite family agrees, up to coordinate complementation and relabeling,
with the family of Frankl, Kiselev, Kupavskii and Patkós,
VC-saturated set systems, Claim 6. The complete-slice question comes
from Floyd and Warmuth (1995), Section 7.2.
-/

namespace PairSix

open PairRule PairRep
open scoped Classical

private theorem of_traces {C : Set Row} (hv : LocalVC C) : VC2 C := by
  intro i j k ij ik jk
  obtain ⟨a,b,c,h⟩ := hv i j k ij ik jk
  exact ⟨a,b,c,fun f hf e e' e'' => h ⟨f,hf,e,e',e''⟩⟩

private theorem sat : Sat H := by
  intro f hv
  by_contra h
  obtain ⟨i,j,k,ij,ik,jk,hfull⟩ := maximal f h
  obtain ⟨a,b,c,no⟩ := hv i j k ij ik jk
  obtain ⟨t,ht,hi,hj,hk⟩ := hfull a b c
  exact no t ht hi hj hk

private theorem count_rows {Y : Type} (q : Y → X) (hq : Function.Surjective q) :
    (pull q H).ncard = 10 := by
  have e : pull q H = (fun f : Row => f ∘ q) '' H := by
    ext f
    simp only [pull, Set.mem_ofPred_eq, Set.mem_image]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  rw [e, Set.ncard_image_of_injective _ (fun f t eq => funext fun i => by
    obtain ⟨x, rfl⟩ := hq i
    exact congrFun eq x), card_H]

private theorem near_anchor {Y : Type} (q : Y → X) :
    ∃ f ∈ pull q H, ∃ a : Y → Bool, VC2 {g | (g ∈ pull q H ∧ g ≠ f) ∨ g = a ∨
        ∃ x, g = fun y => if y = x then !a y else a y} := by
  refine ⟨zero ∘ q, ⟨zero,zero_mem,rfl⟩, ones ∘ q, ?_⟩
  have ha : VC2 (Aug {f | f ∈ H ∧ f ≠ zero} ones) := by
    apply (of_traces augmented_vc).mono
    rintro _ (h | h | ⟨x,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨x, ?_⟩)
      funext y
      by_cases e : y = x <;> simp [e]
  apply (vc2_aug_pull q ha).mono
  rintro _ (⟨⟨h, hh, rfl⟩, ne⟩ | h)
  · exact Or.inl ⟨h, ⟨hh, fun e => ne (congrArg (fun t : Row => t ∘ q) e)⟩, rfl⟩
  · exact Or.inr h

/-- On six points every full target contradicts the complete-slice
prediction of every potential message somewhere outside the pair. -/
private theorem fail_all :
    ∀ f ∈ pull (Prod.fst : X × Fin 1 → X) H, ∀ i j, i ≠ j →
      ∃ k, i ≠ k ∧ j ≠ k ∧ ∀ a b, ∃ h ∈ pull (Prod.fst : X × Fin 1 → X) H,
        h i = a ∧ h j = b ∧ h k = !f k := by
  rintro _ ⟨f,hf,rfl⟩ ⟨i,u⟩ ⟨j,v⟩ h
  have ij : i ≠ j := fun e => h (Prod.ext e (Subsingleton.elim _ _))
  obtain ⟨k,ik,jk,hk⟩ := all_slices f hf i j ij
  refine ⟨(k,0), fun e => ik (congrArg Prod.fst e), fun e => jk (congrArg Prod.fst e), ?_⟩
  intro a b
  obtain ⟨t, ht, hi, hj, e⟩ := hk a b
  exact ⟨t ∘ Prod.fst, ⟨t, ht, rfl⟩, hi, hj, e⟩

end PairSix

open PairRule PairRep PairSix

theorem Conjectures.SampleCompression.LabelSensitivity : (by
  classical
  let VC2 (X : Type) (H : Set (X → Bool)) : Prop :=
    ∀ i j k : X, i ≠ j → i ≠ k → j ≠ k →
      ∃ a b c : Bool, ∀ f ∈ H, f i = a → f j = b → f k = c → False
  let Rich (X : Type) (H : Set (X → Bool)) (i j : X) : Prop :=
    ∀ a b : Bool, ∃ f ∈ H, f i = a ∧ f j = b
  let Rule (X : Type) := X → X → Bool → Bool → X → Bool
  let Works (X : Type) (H : Set (X → Bool)) (g : Rule X) : Prop :=
    (∀ i j a b, g i j a b = g j i b a) ∧
    ∀ f ∈ H, ∀ S : Finset X, 2 ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ k ∈ S, g i j (f i) (f j) k = f k
  let Cost (X : Type) (H : Set (X → Bool)) (g : Rule X) :=
    {p : X × X | Rich X H p.1 p.2 ∧ ∃ k, Rich X H p.1 k ∧ Rich X H p.2 k ∧
      ∃ a b c d, g p.1 p.2 a b k ≠ g p.1 p.2 c d k}.ncard
  exact ∀ m : ℕ, 0 < m → ∃ X : Type, Nat.card X = 6 * m ∧
    ∃ H : Set (X → Bool), H.ncard = 10 ∧ VC2 X H ∧
      (∀ K, H ⊆ K → VC2 X K → K = H) ∧
      (∃ f ∈ H, ∃ a : X → Bool, VC2 X {g | (g ∈ H ∧ g ≠ f) ∨ g = a ∨
        ∃ x, g = fun y => if y = x then !a y else a y}) ∧
      (m = 1 → ∀ f ∈ H, ∀ i j : X, i ≠ j →
        ∃ k : X, i ≠ k ∧ j ≠ k ∧ ∀ a b : Bool,
          ∃ h ∈ H, h i = a ∧ h j = b ∧ h k = !f k) ∧
      IsLeast {n : ℕ | ∃ g : Rule X, Works X H g ∧ Cost X H g = n} (6 * m^2)) := by
  dsimp only
  intro m hm
  let q : X × Fin m → X := Prod.fst
  have hq : Function.Surjective q := fun x => ⟨(x,⟨0,hm⟩),rfl⟩
  have hm' := maximal_pull hq (of_traces H_vc) sat rigidity
  refine ⟨X × Fin m, by simp [X], pull q H, count_rows q hq, hm'.1, hm'.2, near_anchor q, ?_, ?_⟩
  · rintro rfl
    exact fail_all
  · obtain ⟨g, hw, hc⟩ := PairCover.achieves
    obtain ⟨d, hd, hle⟩ := PairLift.upper hw m
    refine ⟨⟨d, hd, Nat.le_antisymm
      (hle.trans (Nat.mul_le_mul_right _ hc)) (PairLift.lower PairSix.lower hm d hd)⟩, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact PairLift.lower PairSix.lower hm d hd
