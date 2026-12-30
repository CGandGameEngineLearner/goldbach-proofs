import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Build

/-
SPDX-License-Identifier: Apache-2.0
-/

/-! A countable selection, one per cylinder and row, preserves all
bad positions. Thus the countable requests already handle arbitrary
subsets, even those not present at any intermediate stage. -/

noncomputable section
namespace CylinderSpace

open Set

variable {A : Data}

theorem capture (d : Done A) (E : ℕ → Set X) (i : ℕ) (h : ¬(Bad A E i).Countable) :
    ∃ y, ∀ n, ∃ m ≥ n, ∃ x ∈ E m, x ∈ (A y).B n ∧ x ≠ y := by
  classical
  obtain ⟨r,hr⟩ := (show (Bad A E i).Nonempty from
    nonempty_iff_ne_empty.mpr (fun e => h (e.symm ▸ countable_empty)))
  have get (n : ℕ) (w : Word) :
      ∃ x ∈ E n, (∃ z ∈ E n, key n (A z).r = w ∧ n < (A z).a i) →
        key n (A x).r = w ∧ n < (A x).a i := by
    by_cases g : ∃ z ∈ E n, key n (A z).r = w ∧ n < (A z).a i
    · exact ⟨_,g.choose_spec.1,fun _ => g.choose_spec.2⟩
    · obtain ⟨x,hx,_⟩ := hr n
      exact ⟨x,hx,fun a => (g a).elim⟩
  choose f hf gf using get
  have ne (n : ℕ) : (range (f n)).Nonempty := ⟨_,mem_range_self (key n r)⟩
  choose F eq using fun n => (countable_range (f n)).exists_eq_range (ne n)
  let q : Req := (i,F)
  have e (n : ℕ) : hits q n = range (f n) := (eq n).symm
  have b : Bad A E i ⊆ Bad A (hits q) q.1 := by
    intro t ht n
    obtain ⟨z,hz,k,g⟩ := ht n
    obtain ⟨v,l⟩ := gf n (key n t) ⟨z,hz,k.symm.eq_key,g⟩
    exact ⟨f n (key n t),by rw [e]; exact mem_range_self _,near_of_key v.symm,l⟩
  obtain ⟨y,hy⟩ := d.limit q (fun c => h (c.mono b))
  refine ⟨y,?_⟩
  intro n
  obtain ⟨m,l,x,hx,hb,hne⟩ := hy n
  refine ⟨m,l,x,?_,hb,hne⟩
  rw [e] at hx
  obtain ⟨w,rfl⟩ := hx
  exact hf _ _

end CylinderSpace
