import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace PB06
namespace Neg
noncomputable section

def D := Finset.range 171
def lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
def good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun i => 0 < w i).card
def eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
def same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
def inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → same M w v → eqD w v
def safe := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ C ∈ M, inj p (M.erase C)

private def triple (x y u : ℕ) (a b : ℝ) (i : ℕ) : ℝ :=
  if i = x then a else if i = y then b else if i = u then 1 else 0

variable {x y u : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hu : u ∈ D)
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)

include hx hy hu hxy hxu hyu in
private theorem triple_good {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    good (triple x y u a b) := by
  constructor
  · intro i _
    unfold triple
    split
    · exact ha.le
    split
    · exact hb.le
    split
    · exact zero_le_one
    · exact le_rfl
  · have hcard : ({x, y, u} : Finset ℕ).card = 3 :=
      Finset.card_triple_eq_three_iff.mpr ⟨hxy, hxu, hyu⟩
    rw [← hcard]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    apply Finset.mem_filter.mpr
    rcases hi with rfl | rfl | rfl <;>
      simp [triple, hx, hy, hu, hxy.symm, hxu.symm, hyu.symm, ha, hb]

include hx hy hu hxy hxu hyu in
private theorem triple_lin (C : Finset ℕ) (a b : ℝ) :
    lin C (triple x y u a b) =
      (if x ∈ C then -a else a) +
      ((if y ∈ C then -b else b) + (if u ∈ C then -1 else 1)) := by
  have hs : ({x, y, u} : Finset ℕ) ⊆ D := by
    simp [Finset.insert_subset_iff, hx, hy, hu]
  unfold lin
  rw [← Finset.sum_subset hs]
  · simp [triple, hxy, hxu, hyu, hxy.symm, hxu.symm, hyu.symm]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [triple, hi.1, hi.2.1, hi.2.2]

end
end Neg
open PB06.Neg

theorem gap_not_safe (G : Finset (Finset ℕ)) (x y u : ℕ)
    (hx : x ∈ D) (hy : y ∈ D) (hu : u ∈ D)
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u) (hG : G.Nonempty)
    (hgap : (G.filter fun C => (x ∈ C ↔ y ∉ C) ∧ (x ∈ C ↔ u ∉ C)).card < 2) :
    ¬ safe good G := by
  let S := G.filter fun C => (x ∈ C ↔ y ∉ C) ∧ (x ∈ C ↔ u ∉ C)
  have hremove : ∃ A ∈ G, ∀ C ∈ G.erase A, C ∉ S := by
    by_cases h : S.Nonempty
    · obtain ⟨A, hA⟩ := h
      refine ⟨A, (Finset.mem_filter.mp hA).1, ?_⟩
      intro C hC hCS
      exact (Finset.mem_erase.mp hC).1
        (Finset.card_le_one.mp (Nat.le_of_lt_succ hgap) C hCS A hA)
    · obtain ⟨A, hA⟩ := hG
      exact ⟨A, hA, fun C _ hC => h ⟨C, hC⟩⟩
  obtain ⟨A, hA, hrem⟩ := hremove
  intro hsafe
  have hs : same (G.erase A) (triple x y u 3 2) (triple x y u 1 4) := by
    intro C hC
    have hn : ¬ ((x ∈ C ↔ y ∉ C) ∧ (x ∈ C ↔ u ∉ C)) :=
      fun hp => hrem C hC (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hC).2, hp⟩)
    rw [triple_lin hx hy hu hxy hxu hyu, triple_lin hx hy hu hxy hxu hyu]
    by_cases cx : x ∈ C <;> by_cases cy : y ∈ C <;> by_cases cu : u ∈ C <;>
      simp [cx, cy, cu] at hn <;> norm_num [cx, cy, cu]
  have heq := hsafe A hA _ _
    (triple_good hx hy hu hxy hxu hyu (by norm_num) (by norm_num))
    (triple_good hx hy hu hxy hxu hyu (by norm_num) (by norm_num))
    hs x hx
  norm_num [triple] at heq

theorem gap_not_safe_target (G : Finset (Finset ℕ)) (x y u : ℕ) :
    open scoped Classical in
    letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
    let D := Finset.range 171
    let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
    let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun i => 0 < w i).card
    let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
    let same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
    let inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
      ∀ w v, p w → p v → same M w v → eqD w v
    let safe := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
      ∀ C ∈ M, inj p (M.erase C)
    let hit := fun (C : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) =>
      let (x,y,z,u) := t
      (x ∈ C ↔ y ∉ C) ∧ (if x = z then (x ∈ C ↔ u ∉ C) else (z ∈ C ↔ u ∈ C))
    let count := fun (M : Finset (Finset ℕ)) (t : ℕ × ℕ × ℕ × ℕ) => (M.filter fun C => hit C t).card
    x ∈ D → y ∈ D → u ∈ D → x ≠ y → x ≠ u → y ≠ u → G.Nonempty →
      count G (x,y,x,u) < 2 → ¬ safe good G := by

  intro D lin good eqD same inj safe hit count hx hy hu hxy hxu hyu hG hgap
  have el : lin = PB06.Neg.lin := by
    funext C w
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ C <;> simp only [hi, ite_true, ite_false]
  have eg : good = PB06.Neg.good := by
    funext w
    have ef : @Finset.filter ℕ (fun i => 0 < w i) (fun _ => Classical.propDecidable _) D =
        D.filter fun i => 0 < w i := by
      ext i
      simp only [Finset.mem_filter]
    unfold good PB06.Neg.good
    rw [ef]
    rfl
  have df : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  have es : safe = PB06.Neg.safe := by
    unfold safe PB06.Neg.safe inj PB06.Neg.inj same PB06.Neg.same
    rw [el, df]
    rfl
  rw [eg, es]
  apply gap_not_safe G x y u hx hy hu hxy hxu hyu hG
  have he : (G.filter fun C => (x ∈ C ↔ y ∉ C) ∧ (x ∈ C ↔ u ∉ C)).card = count G (x,y,x,u) := by
    unfold count
    apply congrArg Finset.card
    ext C
    simp [Finset.mem_filter, hit]
  exact he ▸ hgap

end PB06
