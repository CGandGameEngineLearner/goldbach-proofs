import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Plan

open OA09Flags
namespace OA09Search


/- Extend a previously checked suffix by several parents. Each stored
list for a small budget is checked by equality in the kernel. -/
def extend : List (List Out) → (ℕ → List Out) → ℕ → List Out
  | [], rest, b => rest b
  | L :: ls, rest, b =>
    L.flatMap fun u =>
      if u.1 ≤ b then (extend ls rest (b-u.1)).map (merge u) else []

lemma extend_eq (as bs : List (List Out)) :
    extend as (sums bs) = sums (as ++ bs) := by
  induction as with
  | nil => rfl
  | cons L ls ih =>
    funext b
    simp only [List.cons_append, extend, sums, ih]

def record (rest : ℕ → List Out) (a b c d : List Out) : ℕ → List Out
  | 0 => a
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | n => rest n

lemma record_ok {rest : ℕ → List Out} {a b c d : List Out}
    (h0 : rest 0 = a) (h1 : rest 1 = a)
    (h2 : rest 2 = b) (h3 : rest 3 = c) (h4 : rest 4 = d) :
    record rest a b c d = rest := by
  funext n
  unfold record
  split
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm
  · exact h4.symm
  · rfl

end OA09Search
