import Conjectures.TriangleLogSaving.Ks04.Pins
import Conjectures.TriangleLogSaving.Ks04.Tests
import Conjectures.TriangleLogSaving.Ks04.Tape

namespace KPIN
open Finset KAO

def orig := fun i : ℕ =>
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  row i


lemma original (i : ℕ) (hi : i ∈ J) : orig i = r i := by
  have e : i < 175 := mem_range.mp hi
  have t := tapeOK i (memBase hi)
  rw [ite_eq_right (ne_of_lt e)] at t
  rw [← t]
  unfold orig b
  rw [ite_eq_right (ne_of_lt e)]

def condition (b : ℕ → Finset ℕ) (y : ℕ) :=
  ∀ x ∈ ({13,95,154} : Finset ℕ), ∀ G ∈ (range 175).powerset, 1 ≤ G.card → G.card ≤ 4 →
  (∀ i ∈ G, ∀ j ∈ G, i ≠ j →
    ¬ Disjoint (b i) (b j) ∧ ¬ b i ⊆ b j ∧ ¬ b j ⊆ b i) →
  ∀ W ∈ G.powerset, (∀ i ∈ W, 28 ≤ i ∧ b i ⊆ b (i % 28)) →
    let H := G ∪ W.image (fun i => i % 28)
    ∀ e ∈ (range 175) \ H, ∀ d : ℕ → ℝ, sc d {x} = 0 →
      (∀ j ∈ (range 175) \ insert e H, sc d (b j) = 0) →
      (∀ i ∈ W, sc d (b i) = sc d (b (i % 28))) →
      ((∃ i ∈ W, y ∈ b (i % 28) \ b i) → d y = 0) →
      ∀ i ∈ D, d i = 0


lemma transfer {a b : ℕ → Finset ℕ} (eq : ∀ i ∈ J, a i = b i)
    {y : ℕ} (p : condition a y) : condition b y := by
  intro x hx G hG hL hU pair W hW link H e he d hd off same zero
  have g : G ⊆ J := mem_powerset.mp hG
  have sub : W ⊆ G := mem_powerset.mp hW
  have parent (i : ℕ) : i % 28 ∈ J := mem_range.mpr (by omega)
  have both : ∀ i ∈ G, ∀ j ∈ G, i ≠ j →
      ¬ Disjoint (a i) (a j) ∧ ¬ a i ⊆ a j ∧ ¬ a j ⊆ a i := by
    intro i hi j hj ne
    rw [eq i (g hi),eq j (g hj)]
    exact pair i hi j hj ne
  have links : ∀ i ∈ W, 28 ≤ i ∧ a i ⊆ a (i % 28) := by
    intro i hi
    rw [eq i (g (sub hi)),eq _ (parent i)]
    exact link i hi
  refine p x hx G hG hL hU both W hW links e he d hd ?_ ?_ ?_
  · intro i hi
    rw [eq i (mem_sdiff.mp hi).1]
    exact off i hi
  · intro i hi
    rw [eq i (g (sub hi)),eq _ (parent i)]
    exact same i hi
  · rintro ⟨i,hi,z⟩
    rw [eq i (g (sub hi)),eq _ (parent i)] at z
    exact zero ⟨i,hi,z⟩

open scoped Classical in
lemma finish : D.filter (condition orig) = {54} := by
  ext y
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hy,h⟩
    exact only y hy (transfer original h)
  · rintro rfl
    exact ⟨by decide,transfer (a := r) (fun i hi => (original i hi).symm) (pin54 rootOK emptyOK)⟩
end KPIN
