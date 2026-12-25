import Mathlib
import Conjectures.Bsd.ClosureTransHwSweetSpotV1

namespace Conjectures.Bsd.TransHwSsHwFlatsSortBatchAux

open Conjectures.Bsd.TransHwSweetSpotV1.SortBatch

theorem run_succ {α : Type} {n : ℕ} (init : α) (step : Fin n → α → α) (i : Fin n) :
    run n init step i.succ = step i (run n init step i.castSucc) := rfl

theorem fill_rule {α : Type} {n : ℕ} {x : Fin n → Option α} {a : α} {j i : Fin n}
    (le : j ≤ i) (anchor : x j = some a)
    (ok : ∀ k, j ≤ k → k ≤ i → (x k).isSome → x k = some a) :
    fill x i = some a := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    simp only [fill, run_succ]
    split
    · exact ok i le le_rfl (by assumption)
    · rename_i hn
      have lt : j < i := le.lt_of_ne (by rintro rfl; simp [anchor] at hn)
      let p : Fin n := ⟨i.val - 1, by omega⟩
      have e : p.succ = i.castSucc := by ext; dsimp [p]; omega
      rw [← e]
      have pl : p < i := Fin.lt_def.mpr (by dsimp [p]; omega)
      exact ih p pl (Fin.le_def.mpr (by dsimp [p]; omega))
        (fun k jk kp => ok k jk (kp.trans pl.le))

theorem deliver_rule {α β : Type} {n : ℕ} [LinearOrder α] {keys : Fin n → α}
    {x : Fin n → Option β}
    {a : β} {i j : Fin n}
    (le : j ≤ i) (same : keys j = keys i) (anchor : x j = some a)
    (ok : ∀ k, keys k = keys i → (x k).isSome → x k = some a) :
    deliver keys x i = some a := by
  let σ := Tuple.sort keys
  have mono : Monotone (keys ∘ σ) := Tuple.monotone_sort keys
  have early : σ.symm j ≤ σ.symm i := by
    by_contra! late
    have tie := (Tuple.eq_sort_iff.mp (show σ = Tuple.sort keys from rfl)).2 late.le
      (by simpa using same.symm)
    simp at tie
    have hij : i = j := le_antisymm tie le
    subst hij
    exact lt_irrefl _ late
  unfold deliver reorder sortIdx
  rw [Tuple.sort_perm]
  apply fill_rule early
  · change x (σ (σ.symm j)) = _
    simpa
  · intro k lk rk
    have lo := mono lk
    have hi := mono rk
    simp only [Function.comp_apply, Equiv.apply_symm_apply, same] at lo hi
    exact ok _ (le_antisymm hi lo)

theorem deliver_batch {α β ι : Type} {m n : ℕ} [LinearOrder α] (mem : Fin m → ι)
    (covers : Function.Surjective mem)
    (key : ι → α) (inj : Function.Injective key)
    (data : ι → β) (query : Fin n → ι) (i : Fin n) :
    deliver (Fin.append (fun j => key (mem j)) (fun j => key (query j)))
      (Fin.append (fun j => some (data (mem j))) (fun _ => none))
      (i.natAdd m) = some (data (query i)) := by
  obtain ⟨j, h⟩ := covers (query i)
  apply deliver_rule (j := j.castAdd n)
  · rw [Fin.le_def]; simp; omega
  · simp [h]
  · simp [h]
  · intro k
    induction k using Fin.addCases with
    | left l =>
      intro e
      have : mem l = query i := inj (by simpa using e)
      simp [this]
    | right l => simp

theorem seq_sorted {R γ : Type} {n m : ℕ} [LinearOrder γ] (lt : n ≤ m)
    (x : Fin m → R) (σ : Equiv.Perm (Fin m)) (key : R → γ)
    (mono : Monotone (key ∘ x ∘ σ))
    (sep : ∀ i j : Fin m, i.val < n → n ≤ j.val → key (x i) < key (x j)) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, σ (Fin.castLE lt i) = Fin.castLE lt (τ i) := by
  have ok (i : Fin n) : (σ (Fin.castLE lt i)).val < n := by
    by_contra! hn
    let a (j : Fin n) := σ.symm (Fin.castLE lt j)
    have h (j) : (a j).val < i.val := by
      by_contra! h
      have e := mono (show Fin.castLE lt i ≤ a j from h)
      exact (sep _ _ j.isLt hn).not_ge (by simpa [a] using e)
    have hinj : Function.Injective (fun j => (⟨(a j).val, h j⟩ : Fin i.val)) := by
      intro j k e
      have e' := congrArg Fin.val e
      exact Fin.castLE_injective lt (σ.symm.injective (Fin.ext e'))
    have := Fintype.card_le_of_injective _ hinj
    simp [Nat.not_le.mpr i.isLt] at this
  let f i := (⟨_, ok i⟩ : Fin n)
  have hinj : Function.Injective f := by
    intro j k e
    have e' := congrArg Fin.val e
    exact Fin.castLE_injective lt (σ.injective (Fin.ext e'))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj), fun _ => rfl⟩

end Conjectures.Bsd.TransHwSsHwFlatsSortBatchAux

open Conjectures.Bsd.TransHwSsHwFlatsSortBatchAux in
theorem Conjectures.Bsd.TransHwSsHwFlatsSortBatch : (Conjectures.Bsd.TransHwSweetSpotV1.HwFlatsSortBatchProp) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α n x a j i h1 h2 h3
    exact fill_rule h1 h2 h3
  · intro α β n _ keys x a i j h1 h2 h3 h4
    exact deliver_rule h1 h2 h3 h4
  · intro α β ι m n _ mem hm key hk data query i
    exact deliver_batch mem hm key hk data query i
  · intro R γ n m _ lt x σ key h1 h2
    exact seq_sorted lt x σ key h1 h2
