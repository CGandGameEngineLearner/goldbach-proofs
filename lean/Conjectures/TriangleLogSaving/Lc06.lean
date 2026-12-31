import Conjectures.TriangleLogSaving.Lc06.LResults
import Conjectures.TriangleLogSaving.Lc06.ColDups
import Conjectures.TriangleLogSaving.Lc06.Costs
import Conjectures.TriangleLogSaving.Lc06.ShiftRead

theorem Conjectures.TriangleLogSaving.Lc06 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
let H := fun S : Finset ℕ => ((rows S).filter fun x => x.minFac^5 ≤ N^2).card
let M := fun S : Finset ℕ => 30*(H S : ℤ) + 10*(G S : ℤ) - 27*(S.card : ℤ)
let C := fun (S : Finset ℕ) (h : ℕ) => (S.filter fun j => (j+h) % k ∈ S).card
let good := fun R : Finset (Fin 5) → Finset ℕ =>
  (∀ b, R b ⊆ A ∧ same (R b) (R ∅) ∧ (R b).card = 335 ∧ G (R b) = 570+b.card ∧ H (R b) = 110) ∧
  (∀ j ∈ A, (∀ b, j ∈ R b ↔ j ∈ R ∅) ∨
    ∃ i : Fin 5, (∀ b, j ∈ R b ↔ i ∈ b) ∨ (∀ b, j ∈ R b ↔ i ∉ b))
let pass := fun S : Finset ℕ => if 0 ≤ M S then 1 else (0 : ℕ)
let cost := fun (R : Finset (Fin 5) → Finset ℕ) (f : Finset ℕ → ℕ) (m : ℕ) =>
  ∀ n : ℕ, (∃ h : Fin n → ℕ, (∀ i, h i ∈ Finset.Icc 1 (k/2)) ∧
    ∀ b c, (∀ i, C (R b) (h i) = C (R c) (h i)) → f (R b) = f (R c)) ↔ m ≤ n
∃ R T : Finset (Fin 5) → Finset ℕ, good R ∧ good T ∧
  (∃ u v : ℕ, u ≠ v ∧ G {u} = 3 ∧ G {v} = 3 ∧ ∀ b, u ∈ R b ∧ v ∉ R b ∧
    T b = insert v ((R b).erase u) ∧ same (R b) (T b)) ∧
  cost R pass 3 ∧ cost T pass 2 ∧ cost R G 4 ∧ cost T G 4) := by
  have both (s : Bool) := LC06.costs (LC06.Q s) s (LC06.Q_totals s)
    (LC06.models LC06.diff_unique s) (LC06.upper LC06.diff_unique s)
  have valid (s : Bool) (b : LC06.Bits) :=
    And.intro (LC06.table_stats s b).1
      (And.intro (LC06.sameSheet (LC06.table_stats s b) (LC06.table_stats s ∅))
        (LC06.Q_totals s b))
  refine ⟨LC06.R,LC06.T,⟨valid false,fun x _ => LC06.Q_mem false x⟩,
    ⟨valid true,fun x _ => LC06.Q_mem true x⟩, ?_,
    (both false).1, (both true).1, (both false).2, (both true).2⟩
  exact ⟨LC06.u, LC06.v, by decide,
    (LC06.layer_u (by simp)).2.2.1,
    (LC06.layer_v (by simp)).2.2.1, LC06.switch⟩
