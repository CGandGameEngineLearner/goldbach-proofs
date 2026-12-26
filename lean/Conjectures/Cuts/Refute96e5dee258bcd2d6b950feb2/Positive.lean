import Mathlib
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Design
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Linear
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Petals
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Space

/- GoodM -/

namespace Reed
open Finset

theorem goodM : joint (row 2) own := by
  refine ⟨fixed_design,⟨fixed_separates,oneDeleteM⟩,twoDeleteM,?_,actual_flips.2⟩
  rw [← card_pos,actual_flips.1]
  decide
end Reed

/- LiftM -/

namespace Reed
open Finset
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem liftM (hr : joint (row 2) own) (hc : (flips (row 2)).card = 74) : ¬ (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let P := Finset.range 28
let K := Finset.Ico 28 175
let enc := fun U : Finset ℕ =>
  Even (U ∩ (Finset.Ico 48 91 ∪ Finset.Ico 134 171)).card ∧
  Even (U ∩ Finset.Ico 91 171).card
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let tests := fun H : Finset (Finset ℕ) =>
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => sep U x y ∧ sep U x z).card ∧
    ∀ w ∈ D, w ≠ x → w ≠ y → w ≠ z →
      2 ≤ (H.filter fun U => sep U x y ∧ ¬ sep U z w).card) ∧
  ∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E, lin U d = 0) → ∀ i ∈ D, d i = 0
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card = 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q))
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let flips := fun (r : ℕ → Finset ℕ) => I.powerset.filter fun G => ∃ w v,
  pos w ∧ pos v ∧ ¬ eqD w v ∧ (∀ i ∈ I, (lin (r i) w)^2 = (lin (r i) v)^2) ∧
  (I.filter fun i => lin (r i) w ≠ lin (r i) v) = G
let joint := fun r owner => design r owner ∧ tests (I.image r) ∧
  (∀ E ∈ I.powersetCard 2, ∀ d : ℕ → ℝ, (∀ i ∈ I \ E, lin (r i) d = 0) → ∀ x ∈ D, d x = 0) ∧
  (flips r).Nonempty ∧ ∀ G ∈ flips r, G.card = 3 ∧ ∃ x ∈ D, ∀ i ∈ G, x ∈ r i
(∃ r owner, joint r owner ∧ (flips r).card = 75) ∧
  ∀ r owner, joint r owner → 75 ≤ (flips r).card) := by
  change (open scoped Classical in
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  let D := Finset.range 171
  let I := Finset.range 175
  let P := Finset.range 28
  let K := Finset.Ico 28 175
  let enc := fun U : Finset ℕ =>
    Even (U ∩ (Finset.Ico 48 91 ∪ Finset.Ico 134 171)).card ∧
    Even (U ∩ Finset.Ico 91 171).card
  let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
  let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
  let tests := fun H : Finset (Finset ℕ) =>
    (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
      2 ≤ (H.filter fun U => sep U x y ∧ sep U x z).card ∧
      ∀ w ∈ D, w ≠ x → w ≠ y → w ≠ z →
        2 ≤ (H.filter fun U => sep U x y ∧ ¬ sep U z w).card) ∧
    ∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E, lin U d = 0) → ∀ i ∈ D, d i = 0
  let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
    let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
    (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
    (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
    (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
    (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
    (P.filter fun p => (gap p).card = 2).card = 11 ∧
    (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
    (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
    (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
    (∀ i ∈ I, enc (r i)) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q))
  let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
  let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
  let flips := fun (r : ℕ → Finset ℕ) => I.powerset.filter fun G => ∃ w v,
    pos w ∧ pos v ∧ ¬ eqD w v ∧ (∀ i ∈ I, (lin (r i) w)^2 = (lin (r i) v)^2) ∧
    (I.filter fun i => lin (r i) w ≠ lin (r i) v) = G
  let joint := fun r owner => design r owner ∧ tests (I.image r) ∧
    (∀ E ∈ I.powersetCard 2, ∀ d : ℕ → ℝ, (∀ i ∈ I \ E, lin (r i) d = 0) → ∀ x ∈ D, d x = 0) ∧
    (flips r).Nonempty ∧ ∀ G ∈ flips r, G.card = 3 ∧ ∃ x ∈ D, ∀ i ∈ G, x ∈ r i
  ¬ ((∃ r owner, joint r owner ∧ (flips r).card = 75) ∧
    ∀ r owner, joint r owner → 75 ≤ (flips r).card))
  intro d i p k enc0 lin0 sep0 tests0 design0 pos0 eq0 flips0 joint0 bad
  let view {α : Type} (s : Finset α) (q : α → Prop) :=
    @Finset.filter α q (fun x => Classical.propDecidable (q x)) s
  have norm {α : Type} (s : Finset α) (q : α → Prop) [h : DecidablePred q] :
      s.filter q = view s q := by
    ext x
    simp only [view,mem_filter]
  have en : enc0 = enc := by
    funext U
    unfold enc0 enc
    apply congrArg₂ And
    · apply congrArg Even
      apply congrArg Finset.card
      ext x
      simp only [A,mem_inter,mem_union,mem_Ico]
    · apply congrArg Even
      apply congrArg Finset.card
      ext x
      simp only [B,mem_inter,mem_Ico]
  have el : lin0 = lin := by
    funext U w
    unfold lin0 lin
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx,ite_true,ite_false]
  have es : sep0 = sep := rfl
  have dn : (fun a b : ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ℕ) := Subsingleton.elim _ _
  have df : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  have et : tests0 = tests := by
    funext H
    simp only [tests0,tests,separates,norm,es,el,d,D]
    rw [df]
  have ed : design0 = design := by
    funext r owner
    simp only [design0,design,norm,en,d,D,i,I,p,P,k,K]
    rw [dn,df]
  have ef : flips0 = flips := by
    classical
    funext r
    ext G
    unfold flips0 flips
    rw [mem_filter,mem_filter]
    refine and_congr_right fun _ => exists_congr fun w => exists_congr fun v => ?_
    simp only [el,pos0,pos,eq0,eqD,d,D,i,I]
  have ej : joint0 = joint := by
    funext r owner
    simp only [joint0,joint,ed,et,ef,el,d,D,i,I]
    rw [dn,df]
  have bound := bad.2 (row 2) own
  rw [ej,ef] at bound
  have contra := bound hr
  rw [hc] at contra
  exact (by decide : ¬ (75 : ℕ) ≤ 74) contra
end Reed
