
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Apartments
import Mathlib.Data.Fin.Tuple.Sort



namespace LanglandsGroups.HigherRankBT.Building
noncomputable section
open Matrix
open scoped Matrix Pointwise

variable {n : ℕ} {R F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

open Weyl

/-- Sorting nested binary rows by their column sums sorts every row simultaneously. -/
theorem simultaneous_sort {α : Type*} [Fintype α] (x : α → Fin n → ℤ)
    (hc : ∀ a b, x a ≤ x b ∨ x b ≤ x a) (hr : ∀ a i, 0 ≤ x a i ∧ x a i ≤ 1) :
    ∃ p : Equiv.Perm (Fin n), ∀ a, Monotone (x a ∘ p) := by
  let sumCol : Fin n → ℤ := fun i => ∑ a, x a i
  let p := Tuple.sort sumCol
  refine ⟨p,?_⟩
  intro a i j hij
  by_contra! h
  change x a (p j) < x a (p i) at h
  have H : sumCol (p j) < sumCol (p i) := by
    refine Finset.sum_lt_sum (fun b _ => ?_) ⟨a,Finset.mem_univ _,h⟩
    have h0 := hr a (p j)
    have h1 := hr a (p i)
    have h2 := hr b (p j)
    have h3 := hr b (p i)
    rcases hc a b with h|h
    · have hi : x a (p i) ≤ x b (p i) := h _
      omega
    · have hj : x b (p j) ≤ x a (p j) := h _
      omega
  exact H.not_ge (Tuple.monotone_sort sumCol hij)

theorem monotone_cut (x : Fin n → ℤ) (hm : Monotone x)
    (hr : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hz : ¬ (fun _ => (1 : ℤ)) ≤ x) :
    ∃ k : Fin n, cut k.val = x := by
  let s : Finset (Fin n) := Finset.univ.filter fun i => x i = 0
  have hs : s.Nonempty := by
    by_contra h
    apply hz
    intro i
    have hi : x i ≠ 0 := fun e => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    change 1 ≤ x i
    have := hr i
    omega
  obtain ⟨m,hms,hmax⟩ := Finset.exists_max_image s (fun i => i) hs
  have hm0 : x m = 0 := (Finset.mem_filter.mp hms).2
  refine ⟨⟨n-1-m.val,by omega⟩,?_⟩
  funext i
  have h := hr i
  simp only [cut]
  split
  · have := hm (show i ≤ m by omega)
    omega
  · have hi : x i ≠ 0 := by
      intro e
      have : i ≤ m := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
      omega
    omega

theorem rescale_chain {α : Type*} [Fintype α] (g : G n F) (x : α → Fin n → ℤ)
    (hc : ∀ a b, x a ≤ x b ∨ x b ≤ x a) (hr : ∀ a i, 0 ≤ x a i ∧ x a i ≤ 1)
    (hz : ∀ a, ¬ (fun _ => (1 : ℤ)) ≤ x a) :
    ∃ b : G n F, lattice R b = lattice R g ∧
      ∀ a, ∃ k : Fin n, chain hp b k.val = lattice R (g * diagFrame F hp (x a)) := by
  obtain ⟨p,hp'⟩ := simultaneous_sort x hc hr
  let w := elem (0 : Fin n → ℤ) p
  have h (v : Fin n → ℤ) : transform w (v ∘ p) = v := by
    funext i
    change v (p (p.symm i)) - 0 = _
    simp
  refine ⟨g * mono F hp w,?_,?_⟩
  · have e := mono_lattice hp w ((0 : Fin n → ℤ) ∘ p) g
    rw [h, show (0 : Fin n → ℤ) ∘ p = 0 by rfl,diag_zero,mul_one,mul_one] at e
    exact e
  · intro a
    obtain ⟨k,hk⟩ := monotone_cut (x a ∘ p) (hp' a) (fun i => hr a (p i)) (by
      intro h1
      apply hz a
      intro i
      simpa using (show 1 ≤ x a (p (p.symm i)) from h1 (p.symm i)))
    exact ⟨k,by rw [chain,hk,mono_lattice,h]⟩

/-- A family represented by diagonal lattices between adjacent periods can be
carried to a subchain of the standard complete chain by permuting the frame. -/
theorem adapt_diagonal {α : Type*} [Fintype α] (g : G n F) (A : α → G n F)
    (hx : ∀ i, ∃ x : Fin n → ℤ, lattice R (g * diagFrame F hp x) = lattice R (A i))
    (hc : ∀ i j, lattice R (A i) ≤ lattice R (A j) ∨ lattice R (A j) ≤ lattice R (A i))
    (hr : ∀ i, uniform F hp • lattice R g < lattice R (A i) ∧ lattice R (A i) ≤ lattice R g) :
    ∃ b : G n F, lattice R b = lattice R g ∧
      ∀ a, ∃ k : Fin n, chain hp b k.val = lattice R (A a) := by
  choose x hx using hx
  have hr' (i) : 0 ≤ x i ∧ x i < (fun _ => (1 : ℤ)) := by
    have h := hr i
    rw [← hx, ← chain_start hp g, ← chain_period,chain,chain,cut_zero,cut_end,
      lt_iff_le_not_ge,diag_le,diag_le,diag_le,← lt_iff_le_not_ge] at h
    exact h.symm
  have hc' (i j) : x i ≤ x j ∨ x j ≤ x i := by
    have h := hc j i
    rwa [← hx,← hx,diag_le,diag_le] at h
  obtain ⟨b,hb,hk⟩ := rescale_chain hp g x hc'
    (fun a i => ⟨(hr' a).1 i,(hr' a).2.le i⟩) (fun a => (hr' a).2.not_ge)
  exact ⟨b,hb,fun i => by rw [← hx]; exact hk i⟩

end
end LanglandsGroups.HigherRankBT.Building

