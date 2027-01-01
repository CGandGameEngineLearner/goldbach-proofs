import Conjectures.TriangleLogSaving.Gc06.Street

open Finset
open scoped Classical
noncomputable section
namespace TileC

private lemma onMirror {k : ℕ} {v : V k}
    (hs : ∀ x ∈ v.Z, ∀ d ∈ allF v.s, x+d ∈ mirror v.n v.E)
    {i : Fin 4} {z : ℤ} (hz : v.col i z = 1) : z ∈ mirror v.n v.E := by
  by_contra hn
  have zero (x : ℤ) (hx : x ∈ v.Z) : ii (full v.s i) (z-x) = 0 := by
    apply ite_eq_right
    intro hm
    have hh := hs x hx (z-x) (mem_biUnion.mpr ⟨i,mem_univ _,hm⟩)
    exact hn ((show x+(z-x) = z by omega) ▸ hh)
  rw [V.col,hot,mark,sig,sum_eq_zero (fun x hx => zero x (mem_union_left _ hx)),
    sum_eq_zero (fun x hx => zero x (mem_union_right _ hx)),sub_zero] at hz
  exact zero_ne_one hz

theorem contacts {k N m : ℕ} {v : V k} (h : Ready N m v) :
   let E := v.E
   let g := v.panel
   (∀ i, ∀ x ∈ E, 0 ≤ g i x) ∧
   (∀ i : Fin 3, ∀ x ∈ E, g i.castSucc x = 0 ∨ g i.castSucc x = 1) ∧
   (∀ x ∈ E, (∑ i : Fin 3, g i.castSucc x) ≤ 2) ∧
   (∀ x ∈ E, g 3 x ≤ 2) ∧
   (∀ j, ∃ x ∈ E, ∀ i, g i x = if i=j then 1 else 0) ∧
   (∀ t : Fin 3, ∃ x ∈ E, (∀ i : Fin 3, i ≠ t → g i.castSucc x = 1) ∧ (t ≠ 2 → g 3 x = 2)) := by
  intro E g
  obtain ⟨_,_,profile,two,pairs,peaks⟩ := products h.toDry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hit,_⟩ := street h
  have last (z : ℤ) : 0 ≤ v.col 3 z ∧ v.col 3 z ≤ 2 := by
    rcases (profile z).2.2 with (h0|h1)|h2 <;> constructor <;> linarith
  refine ⟨?_,fun i x _ => (profile ((v.n:ℤ)-x)).1 i,
    fun x _ => (profile ((v.n:ℤ)-x)).2.1,fun x _ => (last ((v.n:ℤ)-x)).2,?_,?_⟩
  · intro i x _
    change 0 ≤ v.col i ((v.n:ℤ)-x)
    by_cases hi : i = 3
    · subst i
      exact (last _).1
    let j : Fin 3 := ⟨i.val,by omega⟩
    have hj : j.castSucc = i := by ext; rfl
    rw [← hj]
    rcases (profile ((v.n:ℤ)-x)).1 j with e|e <;> simp [e]
  · intro j
    have hp : v.col j (v.a + peak v.s j) = 1 := by simp [peaks]
    obtain ⟨x,hx,ex⟩ := onMirror hit hp
    refine ⟨x,hx,fun i => ?_⟩
    change v.col i ((v.n:ℤ)-x) = _
    rw [← ex,peaks]
  intro t
  obtain ⟨j,hj⟩ := exists_ne t
  obtain ⟨x,hx,ex⟩ := onMirror hit (pairs t j hj)
  refine ⟨x,hx,?_,?_⟩
  · intro i hi
    change v.col i.castSucc ((v.n:ℤ)-x) = 1
    rw [← ex,pairs t i hi]
  intro ht
  change v.col 3 ((v.n:ℤ)-x) = 2
  rw [← ex,two]
  rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl <;> simp

end TileC
