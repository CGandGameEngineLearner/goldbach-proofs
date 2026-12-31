import Conjectures.TriangleLogSaving.Lc06.Upper

namespace LC06
open Finset

/- Counting pairs separated by a query. The repeated pairs give double weight
   to the two coordinates absent from every exceptional three-bit query. -/
def edgeHi (i : Fin 5) : Bits × Bits := (univ, univ.erase i)
def edgeLo (i : Fin 5) : Bits × Bits := (∅, {i})
def testPass : List (Bits × Bits) := [edgeHi 0, edgeHi 1, edgeHi 2, edgeHi 3, edgeHi 4]
def testG : List (Bits × Bits) :=
  [edgeHi 0, edgeHi 1, edgeHi 2, edgeHi 3, edgeHi 4, edgeHi 3, edgeHi 4,
   edgeLo 0, edgeLo 1, edgeLo 2, edgeLo 3, edgeLo 4, edgeLo 3, edgeLo 4]

def score (f : Bits → ℕ) : List (Bits × Bits) → ℕ
  | [] => 0
  | e :: t => (if f e.1 = f e.2 then 0 else 1) + score f t

private lemma score_mono {f g : Bits → ℕ} (hf : Lit f) (hg : Lit g) :
    score (fun b => f b * g b) testPass ≤ 2 ∧ score (fun b => f b * g b) testG ≤ 4 := by
  cases hf <;> cases hg
  all_goals first
    | (rename_i i j; revert i j; decide +kernel)
    | (rename_i i; revert i; decide +kernel)
    | decide +kernel

theorem score_bound {f : Bits → ℕ} {s : Bool} (hf : Model s f) :
    score f testPass ≤ (if s then 3 else 2) ∧ score f testG ≤ 4 := by
  cases hf with
  | mono hf hg =>
    obtain ⟨h,h'⟩ := score_mono hf hg
    exact ⟨by split <;> omega, h'⟩
  | add => cases s <;> decide +kernel
  | left ht => subst s; decide +kernel
  | right ht => subst s; decide +kernel

end LC06
