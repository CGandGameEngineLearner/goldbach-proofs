import Conjectures.TriangleLogSaving.Lc06.LData
namespace LC06

def mergeNat : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
    cond (Nat.ble x y) (x :: mergeNat n xs (y::ys)) (y :: mergeNat n (x::xs) ys)

theorem merge_perm (n : ℕ) (xs ys : List ℕ) :
    (mergeNat n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      cases ys with
      | nil => simp [mergeNat]
      | cons y ys =>
        rw [mergeNat]
        cases Nat.ble x y
        · exact (List.Perm.cons y (ih (x::xs) ys)).trans (List.perm_middle.symm)
        · exact (List.Perm.cons x (ih xs (y::ys)))

def merged : List (List ℕ) → List ℕ
  | [] => []
  | l :: ls => mergeNat 600 l (merged ls)

theorem merged_perm (ls : List (List ℕ)) : (merged ls).Perm ls.flatten := by
  induction ls with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (merge_perm 600 x (merged xs)).trans (ih.append_left x)


def rising (a : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => Nat.blt a x && rising x xs

theorem rising_chain {a : ℕ} {l : List ℕ} (h : rising a l = true) :
    (a :: l).IsChain (· < ·) := by
  induction l generalizing a with
  | nil => exact .singleton _
  | cons x xs ih =>
    have hh := Bool.and_eq_true_iff.mp h
    exact .cons_cons (Nat.blt_eq.mp hh.1) (ih hh.2)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem full_nd : full.Nodup := by
  let y := [[u], [v], common, hi0, lo0, hi1, lo1, hi2, lo2, hi3, lo3, hi4, lo4]
  let z := merged y
  have ht : rising 0 z = true := by rfl
  have hp : y.flatten = full := by rfl
  rw [← hp]
  exact (merged_perm y).nodup ((List.isChain_iff_pairwise.mp
    (rising_chain ht)).nodup.tail)

set_option maxRecDepth 4000 in
theorem U_lt : ∀ x ∈ U, x < k := by
  have h : full.all (fun x => Nat.blt x k) = true := by rfl
  intro x hx
  exact Nat.blt_eq.mp (List.all_eq_true.mp h x (List.mem_toFinset.mp hx))

end LC06
