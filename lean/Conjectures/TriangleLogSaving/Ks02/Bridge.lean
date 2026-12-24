import Conjectures.TriangleLogSaving.Ks02.Join
import Conjectures.TriangleLogSaving.Ks02.Solve
import Conjectures.TriangleLogSaving.Ks02.Wit
import Conjectures.TriangleLogSaving.Ks02.Tape

namespace KSD
open KAO Finset

def orig := fun i : ℕ =>
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  row i

lemma original (i : ℕ) (hi : i ∈ U) : orig i = r i := by
  have e : i < 175 := mem_range.mp (mem_erase.mp hi).2
  have t := tapeOK i (mem_range.mpr (by omega))
  rw [ite_eq_right (ne_of_lt e)] at t
  rw [← t]
  unfold orig b
  rw [ite_eq_right (ne_of_lt e)]

lemma pickedAll (w v : ℕ → ℝ)
    (hw : ∀ i ∈ D, 0 < w i) (hv : ∀ i ∈ D, 0 < v i)
    (ha : ∀ i ∈ U, sc w (r i)^2 = sc v (r i)^2) : picked (active (w-v)) := by
  have sub : active (w-v) ⊆ U := filter_subset _ _
  by_cases h : (active (w-v)).Nonempty
  · refine groupRoot _ sub h ?_ allTests
    intro i hi j hj lt
    obtain ⟨nd,ns,nt⟩ := (mid hw hv ha).1 i hi j hj lt
    exact ((allEdge i (sub hi) j (sub hj) lt).resolve_right fun he =>
      (he.resolve_left nd).elim ns nt)
  · exact ⟨[],not_nonempty_iff_eq_empty.mp h,okEmpty⟩

lemma full (T : Finset ℕ) :
    (∃ w v : ℕ → ℝ, (∀ i ∈ D, 0 < w i) ∧ (∀ i ∈ D, 0 < v i) ∧
      ¬ (∀ i ∈ D, w i = v i) ∧
      (∀ i ∈ U, sc w (orig i)^2 = sc v (orig i)^2) ∧
      Z0.filter (fun x => sc w {x}^2 ≠ sc v {x}^2) = T) ↔
       T = Z0 ∨ T = Z6 ∨ T = Z9 := by
  constructor
  · rintro ⟨w,v,hw,hv,hd,ha,rfl⟩
    have ag : ∀ i ∈ U, sc w (r i)^2 = sc v (r i)^2 := by
      intro i hi
      rw [← original i hi]
      exact ha i hi
    have nd : ¬ ∀ i ∈ D, (w-v) i = 0 :=
      fun h => hd fun i hi => sub_eq_zero.mp (h i hi)
    obtain ⟨l,el,ok⟩ := pickedAll w v hw hv ag
    obtain ⟨hne,H⟩ := solve (w-v) nd l el ok
    have sub : Z0 ⊆ D := by decide
    have red := fun x (hx : x ∈ Z0) => (mid hw hv ag).2 hne x (sub hx)
    rcases H with h|h|h
    · exact Or.inl (filter_true_of_mem fun x hx => (red x hx).mpr (h x hx))
    · right; left
      ext x
      rw [mem_filter]
      exact ⟨fun ⟨hx,hy⟩ => (h x hx).mp ((red x hx).mp hy), fun hx => by
        have mem := (show Z6 ⊆ Z0 by decide) hx
        exact ⟨mem,(red x mem).mpr ((h x mem).mpr hx)⟩⟩
    · right; right
      ext x
      rw [mem_filter]
      exact ⟨fun ⟨hx,hy⟩ => (h x hx).mp ((red x hx).mp hy), fun hx => by
        have mem := (show Z9 ⊆ Z0 by decide) hx
        exact ⟨mem,(red x mem).mpr ((h x mem).mpr hx)⟩⟩
  · intro h
    obtain ⟨w,v,hw,hv,hd,ha,hp⟩ := KSW.witness Z0 T (by decide) (Subset.refl _) h
    refine ⟨w,v,hw,hv,hd,?_,hp⟩
    intro i hi
    rw [original i hi]
    exact ha i hi
end KSD
