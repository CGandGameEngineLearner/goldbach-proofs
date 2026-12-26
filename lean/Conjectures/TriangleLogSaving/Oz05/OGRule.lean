import Conjectures.TriangleLogSaving.Oz05.OGGroup

namespace OZG
open Finset RowZ0.Gale

variable {y : ℕ → ℝ} {e b : ℕ} {s : List ℕ} {f : ℕ → V} {p : V}

def detAt (f : ℕ → V) (e : ℕ) : List (List ℕ) → Prop
  | [a] => dot (orth f a [] [] []) (f e) ≠ 0
  | [a,b] => dot (orth f a b [] []) (f e) ≠ 0
  | [a,b,c] => dot (orth f a b c []) (f e) ≠ 0
  | [a,b,c,d] => dot (orth f a b c d) (f e) ≠ 0
  | _ => False

theorem Packed.result (hp : Packed f p) (he : e < 184) {l : List (List ℕ)}
    (hn : e ∉ l.flatten) (ok : testGroups f p l = true) : detAt f e l := by
  match l with
  | [] => simp [testGroups] at ok
  | [a] =>
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hn
    exact hp.detect he hn (by simp) (by simp) (by simp) ok
  | [a,b] =>
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,not_or] at hn
    exact hp.detect he hn.1 hn.2 (by simp) (by simp) ok
  | [a,b,c] =>
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,not_or] at hn
    exact hp.detect he hn.1 hn.2.1 hn.2.2 (by simp) ok
  | [a,b,c,d] =>
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,not_or] at hn
    exact hp.detect he hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 ok
  | _::_::_::_::_::_ => simp [testGroups] at ok

private theorem four {a b c u : List ℕ}
    (hl : listed y e s) (hf : faithful f y) (hne : a ≠ [])
    (perm : (a ++ (b ++ (c ++ u))).Perm s)
    (ua : uniform y a) (ub : uniform y b) (uc : uniform y c) (uu : uniform y u)
    (hd : dot (orth f a b c u) (f e) ≠ 0) : False := by
  have main : val y a = 0 := by
    refine (independent (r := val y a) (s := val y b) (t := val y c) (u := val y u)
      (z := y e) hd ?_).1
    intro k
    have hs := rows_sum hl hf k
    rw [← (perm.map _).sum_eq] at hs
    simp only [List.map_append,List.sum_append] at hs
    rw [col_sum f k ua,cell_sum f pad1 k ub,cell_sum f pad2 k uc,cell_sum f pad3 k uu] at hs
    simpa only [term,add_assoc] using hs
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hne
  have mem : i ∈ s := perm.mem_iff.mp (List.mem_append_left _ hi)
  exact ((hl.2.2.2.2 i).mp mem).2.2 ((val_eq ua hi).trans main)

theorem exclude (hl : listed y e s) (hf : faithful f y)
    (ag : ∀ i ∈ s, ∀ j ∈ s, linked b i j = true → y i = y j)
    (hd : detAt f e (clusters b s)) : False := by
  obtain ⟨perm,hu⟩ := grouped y s ag
  have head : ∀ a t, clusters b s = a :: t → a ≠ [] := by
    intro a t h
    cases s with
    | nil => simp [clusters] at h
    | cons i t =>
      rw [clusters,List.partition_eq_filter_filter] at h
      exact fun he => by simp [he] at h
  generalize clusters b s = l at *
  have emp : uniform y [] := by simp [uniform]
  match l with
  | [] => exact hd.elim
  | [a] =>
    exact four (b := []) (c := []) (u := []) hl hf (head _ _ rfl) perm
      (hu _ (by simp)) emp emp emp hd
  | [a,b] =>
    exact four (c := []) (u := []) hl hf (head _ _ rfl) perm
      (hu _ (by simp)) (hu _ (by simp)) emp emp hd
  | [a,b,c] =>
    exact four (u := []) hl hf (head _ _ rfl) perm
      (hu _ (by simp)) (hu _ (by simp)) (hu _ (by simp)) emp hd
  | [a,b,c,u] =>
    have eq : [a,b,c,u].flatten = a ++ (b ++ (c ++ u)) := by simp
    rw [eq] at perm
    exact four hl hf (head _ _ rfl) perm
      (hu _ (by simp)) (hu _ (by simp)) (hu _ (by simp)) (hu _ (by simp)) hd
  | _::_::_::_::_::_ => exact hd.elim

theorem reject (hl : listed y e s) (hf : faithful f y)
    (ag : ∀ i ∈ s, ∀ j ∈ s, linked b i j = true → y i = y j)
    (hp : Packed f p) (ok : testGroups f p (clusters b s) = true) : False := by
  refine exclude hl hf ag (hp.result hl.1 ?_ ok)
  exact fun h => hl.2.1 ((grouped y s ag).1.mem_iff.mp h)

end OZG
