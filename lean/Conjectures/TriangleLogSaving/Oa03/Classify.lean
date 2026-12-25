import Conjectures.TriangleLogSaving.Oa03.Shape
import Conjectures.TriangleLogSaving.Oa03.Alt
import Conjectures.TriangleLogSaving.Oa03.Algebra

open Finset WOa01
namespace WOa03


lemma alt_of_sweep {a b c : ℕ} (h : sweep a b c = true) : sweepAlt a b c = true := by
  unfold sweep at h
  unfold sweepAlt
  refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun j hj => ?_
  have he := List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj
  simp only [checkEdge,Bool.and_eq_true] at he
  simp only [checkAlt,Bool.and_eq_true]
  refine ⟨he.1,List.all_eq_true.mpr fun k hk => ?_⟩
  simp only [Bool.or_eq_true]; exact .inl (List.all_eq_true.mp he.2 k hk)

lemma check_of_sweep {a b c i j : ℕ} (h : sweepAlt a b c = true) (hi : i ∈ I) (hj : j ∈ nb i) :
    checkAlt a b c i j = true := by
  unfold sweepAlt at h
  exact List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr (mem_range.mp hi))) j hj

-- In particular, for (86,127,177) the dependent columns are the outer two.
-- Exchange the last two summands to use the same rank-two test.
lemma triple_alt {i j k : ℕ} (hij : i < j) (hjk : j < k) {g : ℕ → Col} {d : ℕ → ℝ}
    (hi : d i ≠ 0) (hj : d j ≠ 0) (h : system3 {i,j,k} d g) (hg : good3 (g i) (g k) (g j) = true) : False := by
  have hne : i ∉ ({k,j} : Finset ℕ) := by simp [hij.ne,(hij.trans hjk).ne]
  have h' : system3 {i,k,j} d g := by rw [show ({i,k,j} : Finset ℕ) = {i,j,k} by ext; simp [or_comm]]; exact h
  simp only [system3,Rel,sum_insert hne,sum_pair hjk.ne.symm] at h'
  exact three_alg _ _ _ _ _ _ hi hj h'.1 h'.2.1 h'.2.2 hg

lemma classify {a b c : ℕ} (H : sweepAlt a b c = true) (S : Finset ℕ) (d : ℕ → ℝ)
    (hs : S ⊆ I) (hg : connected S) (hn : ∀ i ∈ S, d i ≠ 0)
    (hr : ∀ e ∈ I, ¬ S ⊆ {e}) (he : system3 S d (col a b c)) :
    cfg a b c = y0 ∧ S = {86,177} := by
  rcases shape S hs hg with rfl | ⟨i,rfl⟩ | ⟨i,j,hij,rfl⟩ | ⟨i,j,k,hij,hjk,rfl⟩
  · exact False.elim (hr 0 (by decide) (empty_subset _))
  · exact False.elim (hr i (hs (mem_singleton_self _)) (Subset.refl _))
  · have mi : i ∈ ({i,j} : Finset ℕ) := by simp
    have mj : j ∈ ({i,j} : Finset ℕ) := by simp
    have h := check_of_sweep H (hs mi) (hg i mi j mj hij)
    have hd := pair_det hij (hn i mi) he
    simp only [checkAlt,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h.1.resolve_left (not_not.mpr hd)
    exact ⟨ymem.2,rfl⟩
  · have mi : i ∈ ({i,j,k} : Finset ℕ) := by simp
    have mj : j ∈ ({i,j,k} : Finset ℕ) := by simp
    have mk : k ∈ ({i,j,k} : Finset ℕ) := by simp
    have h := check_of_sweep H (hs mi) (hg i mi j mj hij)
    simp only [checkAlt,Bool.and_eq_true] at h
    have hk := List.all_eq_true.mp h.2 k (cmem (hg i mi k mk (hij.trans hjk)) (hg j mj k mk hjk))
    simp only [Bool.or_eq_true] at hk
    rcases hk with ha | ha
    · exact False.elim (not_triple hij hjk (hn i mi) (hn k mk) he ha)
    · exact False.elim (triple_alt hij hjk (hn i mi) (hn j mj) he ha)

end WOa03
