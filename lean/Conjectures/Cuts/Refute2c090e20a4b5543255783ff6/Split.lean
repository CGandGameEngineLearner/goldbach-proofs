import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Board

/- Partition the tree at a fixed depth. Concatenation recovers the full
enumeration even when a branch had no compatible continuation. -/
namespace OA09Search

def splitWalk : ℕ → List (ℕ × List Tile) → ℕ → List ℕ → List (List Out)
  | 0, l, w, t => [walk l w t]
  | _+1, [], _, _ => [[(0,0,0)]]
  | n+1, (x,cs)::l, w, t =>
    if w.testBit x then
      cs.flatMap fun c =>
        if (c.row &&& w == c.row) && t.contains c.tag then
          (splitWalk n l (w ^^^ c.row) (t.erase c.tag)).map (List.map (merge c.out))
        else []
    else splitWalk n l w t

lemma flatten_branch {α : Type} (xs : List α) (f : α → List (List Out)) :
    (xs.flatMap f).flatten = xs.flatMap (fun x => (f x).flatten) := by
  induction xs with
  | nil => rfl
  | cons x xs h => rw [List.flatMap_cons, List.flatten_append, h, List.flatMap_cons]

lemma splitWalk_spec (n : ℕ) (l : List (ℕ × List Tile)) (w : ℕ) (t : List ℕ) :
    (splitWalk n l w t).flatten = walk l w t := by
  induction n generalizing l w t with
  | zero => simp [splitWalk]
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons elt l =>
      rcases elt with ⟨x,cs⟩
      rw [splitWalk,walk]
      split
      · rw [flatten_branch]
        apply List.flatMap_congr
        intro c _
        split
        · rw [← List.map_flatten, ih]
        · rfl
      · exact ih _ _ _

def sections (n p : ℕ) (b : Board) : List (List Out) :=
  splitWalk n (buckets b.order b.items) (mark b.order.toFinset) (tags p)

lemma sections_spec (n p : ℕ) (b : Board) :
    (sections n p b).flatten = runBoard p b := splitWalk_spec _ _ _ _

lemma join_sections {us : List (List Out)} {vs : List Out} {i j : ℕ}
    (left : (us.take i).flatten = vs.take j)
    (right : (us.drop i).flatten = vs.drop j) : us.flatten = vs := by
  calc
    _ = (us.take i ++ us.drop i).flatten := by rw [List.take_append_drop]
    _ = vs.take j ++ vs.drop j := by rw [List.flatten_append, left, right]
    _ = vs := List.take_append_drop _ _

end OA09Search
