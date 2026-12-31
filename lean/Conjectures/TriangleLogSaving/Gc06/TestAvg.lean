import Conjectures.TriangleLogSaving.Gc06.Mass
import Conjectures.TriangleLogSaving.Gc06.Uniform
import Conjectures.TriangleLogSaving.Gc06.Factors

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
open Finset GreenTao
open scoped Classical
noncomputable section
namespace TileC

variable {l N : ℕ} [NeZero N]

private def active (P Q : Finset ℤ) : Gate l → Bool
  | .inl _ => false
  | .inr (false,i) => decide (i.val ∈ P)
  | .inr (true,i) => decide (i.val ∈ Q)

private def label (a b : ℕ) (T : Finset ℤ) : Gate l → Bool × ℕ
  | .inr (true,_) => (false,b)
  | .inr (false,i) => (decide (i.val ∈ T),a)
  | _ => (false,a)

private def checkAt (E : Finset (ZMod N × ZMod N)) (j : Gate l) (s d : ZMod N) : ℝ :=
  match j with
  | .inl false => if (s,d) ∈ E then 1 else 0
  | .inl true => if loc l s 0 d then 1 else 0
  | .inr _ => 1

private def guardAt (l : ℕ) (E : Finset (ZMod N × ZMod N))
    (j : Fin (dim l)) (y : Fin (dim l) → ZMod N) : ℝ :=
  checkAt E ((index l).symm j) (lin (apShape l) j y) (coord dd y)

omit [NeZero N] in
private theorem indepAt (E : Finset (ZMod N × ZMod N)) (j : Fin (dim l)) :
    IndepOf j (guardAt l E j) := by
  intro x y h
  have hl : lin (apShape l) j x = lin (apShape l) j y := by
    unfold lin
    apply sum_congr rfl
    intro i _
    by_cases hi : i = j
    · simp [hi, Ridge.diag]
    rw [h i hi]
  unfold guardAt
  rw [hl]
  cases he : (index l).symm j with
  | inr p => rfl
  | inl t =>
    have hd : coord dd x = coord dd y := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = j
      · simp [hi, he, dd]
      rw [h i hi]
    rw [hd]

private theorem winProd (P : Finset ℤ) (hp : P ⊆ window l) (f : ℤ → ℝ) :
    (∏ i : ↥(window l), if i.val ∈ P then f i.val else 1) = ∏ i ∈ P, f i := by
  have e : (window l).filter (fun i => i ∈ P) = P := by
    ext i
    exact mem_filter.trans ⟨And.right, fun hi => ⟨hp hi, hi⟩⟩
  rw [prod_coe_sort (window l) (fun i => if i ∈ P then f i else 1), ← prod_filter, e]

private theorem indicatorProd (p p' q : Prop) (h : p ↔ p') [Decidable p] [Decidable p'] [Decidable q] (a b : ℝ) :
    ((if p then 1 else 0) * (if q then 1 else 0)) * (b*a) =
      if q then (if p' then a*b else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [← h, hp, hq, mul_comm]

private theorem merged (P T : Finset ℤ) (hp : P ⊆ window l) (ht : T ⊆ window l)
    (hd : Disjoint P T) (f : Bool → ℤ → ℝ) :
    (∏ i : ↥(window l), if i.val ∈ P ∪ T then f (decide (i.val ∈ T)) i.val else 1) =
    (∏ i ∈ P, f false i) * ∏ i ∈ T, f true i := by
  rw [winProd (P ∪ T) (union_subset hp ht) (fun i => f (decide (i ∈ T)) i), prod_union hd]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [disjoint_left.mp hd hi]
  · exact prod_congr rfl fun i hi => by simp [hi]

omit [NeZero N] in
private theorem atPoint (F : Bool × ℕ → ZMod N → ℝ) (a b : ℕ) (P Q T : Finset ℤ)
    (hp : P ⊆ window l) (hq : Q ⊆ window l)
    (ht : T ⊆ window l) (hd : Disjoint P T) (E : Finset (ZMod N × ZMod N))
    (y : Fin (dim l) → ZMod N) :
    factors (apShape l) (univ.filter fun j => active (P ∪ T) Q ((index l).symm j))
      (fun j => F (label a b T ((index l).symm j))) (guardAt l E) y =
    if (coord dx y + coord dz y, coord dd y) ∈ E then
      testX l P Q T (F (false,a)) (F (false,b)) (F (true,a)) (coord dx y) (coord dz y) (coord dd y) else 0 := by
  unfold factors
  rw [← Equiv.prod_comp (index l)]
  simp only [mem_filter, mem_univ, true_and, guardAt, Equiv.symm_apply_apply, readout,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [active, label, spec, checkAt, Bool.false_eq_true, decide_eq_true_eq, ite_false, testX]
  rw [merged P T hp ht hd (fun t i => F (t,a) (coord dx y + i * coord dd y)),
    winProd Q hq (fun i => F (false,b) (coord dz y + i * coord dd y))]
  have hh (s d : ZMod N) : loc l s 0 d ↔ 0 < d.val ∧ 10*l*d.val ≤ s.val ∧ 10*s.val ≤ N := by simp [loc]
  have he : loc l (coord dx y - coord dz y) 0 (coord dd y) ↔ loc l (coord dx y) (coord dz y) (coord dd y) := hh _ _
  exact indicatorProd (loc l (coord dx y - coord dz y) 0 (coord dd y)) (loc l (coord dx y) (coord dz y) (coord dd y))
    ((coord dx y + coord dz y, coord dd y) ∈ E) he
    ((∏ i ∈ P, F (false,a) (coord dx y + i * coord dd y)) * ∏ i ∈ T, F (true,a) (coord dx y + i * coord dd y))
    (∏ i ∈ Q, F (false,b) (coord dz y + i * coord dd y))

private theorem avgEq (hl : 1 ≤ l) (F : Bool × ℕ → ZMod N → ℝ) (a b : ℕ) (P Q T : Finset ℤ)
    (hp : P ⊆ window l) (hq : Q ⊆ window l)
    (ht : T ⊆ window l) (hd : Disjoint P T) (E : Finset (ZMod N × ZMod N)) :
    (∑ y, factors (apShape l) (univ.filter fun j => active (P ∪ T) Q ((index l).symm j))
      (fun j => F (label a b T ((index l).symm j))) (guardAt l E) y) / (N:ℝ)^dim l =
    (∑ u ∈ E, massX l P Q T (F (false,a)) (F (false,b)) (F (true,a)) u.1 u.2) / (N:ℝ)^3 := by
  simp_rw [atPoint F a b P Q T hp hq ht hd E]
  rw [uniform l hl N (fun x z d => if (x+z,d) ∈ E then testX l P Q T (F (false,a)) (F (false,b)) (F (true,a)) x z d else 0)]
  have e : univ.filter (fun u => u ∈ E) = E := by ext; simp
  conv_rhs => rw [← e, sum_filter, Fintype.sum_prod_type, sum_comm]
  simp [massX]

theorem testAvg {l N : ℕ} [NeZero N] (hl : 1 ≤ l)
    (F G : Bool × ℕ → ZMod N → ℝ) (γ : ℝ)
    (hc : ∀ (b : Fin (dim l) → Bool × ℕ) (A : Finset (Fin (dim l))) (u : Fin (dim l) → (Fin (dim l) → ZMod N) → ℝ),
      (∀ j, IndepOf j (u j)) → (∀ j x, 0 ≤ u j x ∧ u j x ≤ 1) →
      |(∑ x, factors (apShape l) A (fun j => F (b j)) u x) / (N:ℝ)^dim l -
        (∑ x, factors (apShape l) A (fun j => G (b j)) u x) / (N:ℝ)^dim l| ≤ γ)
    (a b : ℕ) (P Q T : Finset ℤ) (hp : P ⊆ window l) (hq : Q ⊆ window l)
    (ht : T ⊆ window l) (hd : Disjoint P T)
    (E : Finset (ZMod N × ZMod N)) :
    |(∑ u ∈ E, massX l P Q T (F (false,a)) (F (false,b)) (F (true,a)) u.1 u.2) -
     (∑ u ∈ E, massX l P Q T (G (false,a)) (G (false,b)) (G (true,a)) u.1 u.2)| ≤ γ * N^3 := by
  have h := hc (fun j => label a b T ((index l).symm j))
    (univ.filter fun j => active (P ∪ T) Q ((index l).symm j)) (guardAt l E) (indepAt E) (by
      intro j x
      unfold guardAt
      rcases (index l).symm j with (t|p)
      · cases t <;> simp only [checkAt] <;> split <;> norm_num
      · simp [checkAt])
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [avgEq hl F a b P Q T hp hq ht hd E, avgEq hl G a b P Q T hp hq ht hd E, ← sub_div,
    abs_div, abs_of_pos (show 0 < (N:ℝ)^3 by positivity)] at h
  exact (div_le_iff₀ (by positivity)).mp h

end TileC
