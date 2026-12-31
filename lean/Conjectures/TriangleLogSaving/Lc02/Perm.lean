import Conjectures.TriangleLogSaving.Lc02.Defs

namespace LC02

private def weave : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, x::xs, y::ys =>
    bif x ≤ y then x :: weave n xs (y::ys) else y :: weave n (x::xs) ys

private lemma weave_perm (n : ℕ) (l r : List ℕ) : (weave n l r).Perm (l ++ r) := by
  induction n generalizing l r with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    match l,r with
    | [], r => exact List.Perm.refl _
    | x::xs, [] => simp [weave]
    | x::xs, y::ys =>
      rw [weave, Bool.cond_eq_ite]
      split
      · exact (ih xs (y::ys)).cons x
      · exact ((ih (x::xs) ys).cons y).trans List.perm_middle.symm

private def mergeRound : List (List ℕ) → List (List ℕ)
  | [] => []
  | [l] => [l]
  | l::r::x => weave (l.length+r.length) l r :: mergeRound x

private lemma round_perm (x : List (List ℕ)) : (mergeRound x).flatten.Perm x.flatten := by
  match x with
  | [] => exact List.Perm.refl _
  | [_] => exact List.Perm.refl _
  | l::r::x =>
    simp only [mergeRound,List.flatten_cons,← List.append_assoc]
    exact (weave_perm _ _ _).append (round_perm x)

private def mergeRounds : ℕ → List (List ℕ) → List ℕ
  | 0, x => x.flatten
  | n+1, x => mergeRounds n (mergeRound x)

private lemma rounds_perm (n : ℕ) (x : List (List ℕ)) :
    (mergeRounds n x).Perm x.flatten := by
  induction n generalizing x with
  | zero => exact List.Perm.refl _
  | succ n ih => exact (ih _).trans (round_perm x)

private def ranked (x : List ℕ) := mergeRounds 16 (x.map fun i => [i])

private lemma ranked_perm (x : List ℕ) : (ranked x).Perm x := by
  refine (rounds_perm _ _).trans ?_
  induction x with
  | nil => exact List.Perm.refl _
  | cons a xs ih => exact ih.cons a

def permCheck (l r : List ℕ) : Bool := ranked l == ranked r

lemma perm_ok {l r : List ℕ} (h : permCheck l r = true) : List.Perm l r := by
  have e : ranked l = ranked r := beq_iff_eq.mp h
  exact (ranked_perm l).symm.trans (e.symm ▸ ranked_perm r)

private def increasing : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => (x < y) && increasing (y :: xs)

private lemma inc_ok {l : List ℕ} (h : increasing l = true) : l.IsChain (· < ·) := by
  match l with
  | [] => simp
  | [_] => simp
  | x :: y :: xs =>
    rw [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.isChain_cons_cons.mpr ⟨h.1,inc_ok h.2⟩

def nodupCheck (l : List ℕ) : Bool := increasing (ranked l)

lemma nodup_ok {l : List ℕ} (h : nodupCheck l = true) : l.Nodup :=
  (ranked_perm l).nodup (inc_ok h).pairwise.nodup

end LC02
