
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.LeviSubdatum


/-! Positivity and generation for integral data with a Mathlib base.
Both sides of a base are integral. Thus a simple root admits no other
positive multiple among the roots, without a separate reducedness hypothesis. -/
noncomputable section
namespace LFInfra.RootTits.FiniteRootDatum
open RootPairing
variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (R : FiniteRootDatum ι X Y)
    (b : R.datum.Base)

theorem simple_preserves_pos {i j : ι} (hi : b.IsPos i) (hj : j ∈ b.support) (hne : i ≠ j) :
    b.IsPos (R.datum.reflectionPerm j i) := by
  classical
  let := R.indices
  have := Module.IsReflexive.of_isPerfPair R.datum.toLinearMap
  have := Module.IsReflexive.of_isPerfPair R.datum.flip.toLinearMap
  have : HasUniqueDiv X := .of_isTorsionFree ℤ X
  have : HasUniqueDiv Y := .of_isTorsionFree ℤ Y
  obtain ⟨f, hf, hs, he⟩ := b.exists_root_eq_sum_int i
  have hpos := (b.isPos_iff.mp hi)
  rw [Base.height_eq_sum he] at hpos
  have hf0 : 0 ≤ f := (hs.resolve_right fun h =>
    hpos.not_ge (Finset.sum_nonpos fun a _ => h.le a)).le
  let g := fun a => f a - (if a = j then R.datum.pairing i j else 0)
  have hg : Function.support g ⊆ ↑b.support := by
    intro a ha
    by_cases h : a = j
    · exact h.symm ▸ hj
    · apply hf
      simpa [Function.mem_support, g, h] using ha
  have he' : R.datum.root (R.datum.reflectionPerm j i) = ∑ a ∈ b.support, g a • R.datum.root a := by
    rw [root_reflectionPerm, reflection_apply_root, he]
    simp [g, sub_smul, Finset.sum_sub_distrib,
      ite_smul, hj]
  rw [b.isPos_iff', Base.height_eq_sum he']
  refine Finset.sum_nonneg fun a _ => ?_
  have hg0 : 0 < g := by
    apply (b.not_nonpos_iff_pos_of_sum_mem_range_root g ⟨_, he'⟩ hg).mp
    intro h
    have heq : R.datum.root i = f j • R.datum.root j := by
      rw [he, Finset.sum_eq_single_of_mem j hj]
      intro k _ hkj
      have hk : f k ≤ 0 := by simpa [g, hkj] using h k
      rw [le_antisymm hk (hf0 k), zero_smul]
    rcases b.eq_one_or_neg_one_of_mem_support_of_smul_mem j hj (f j) ⟨i, heq⟩ with h1 | h1
    · exact hne (R.datum.root.injective (heq.trans (by rw [h1, one_smul])))
    · exact (show (0 : ℤ) ≤ -1 from h1 ▸ hf0 j).not_gt (by decide)
  exact hg0.le a

theorem pos_in_closure {i : ι} (hi : b.IsPos i) : i ∈ R.rootsOf b.support := by
  let := R.indices
  generalize hN : (b.height i).natAbs = N
  induction N using Nat.strongRecOn generalizing i with
  | ind n ih =>
    obtain ⟨j, hj, hp⟩ := hi.exists_mem_support_pos_pairingIn
    have hj' := R.subset_rootsOf b.support hj
    rcases eq_or_ne i j with rfl | hne
    · exact hj'
    have hk := R.simple_preserves_pos b hi hj hne
    have hd : (b.height (R.datum.reflectionPerm j i)).natAbs < n := by
      have he := R.datum.reflection_apply_root' ℤ (i := j) (j := i)
      rw [← root_reflectionPerm, sub_eq_add_neg, ← neg_smul] at he
      have hh := b.height_add_zsmul he
      rw [b.height_one_of_mem_support hj, zsmul_eq_mul, Int.cast_id, mul_one] at hh
      rw [R.datum.zero_lt_pairingIn_iff'] at hp
      have := b.isPos_iff.mp hk
      omega
    have h := R.rootsOf_stable b.support j hj' _ (ih _ hd hk rfl)
    rwa [reflectionPerm_self] at h

@[simp] theorem rootsOf_base : R.rootsOf b.support = Set.univ := by
  let := R.datum.indexNeg
  apply Set.eq_univ_of_forall
  intro i
  rcases Base.IsPos.or_neg b i with h | h
  · exact R.pos_in_closure b h
  · have hn := R.pos_in_closure b h
    exact neg_neg i ▸ (show - -i ∈ R.rootsOf b.support from
      R.rootsOf_stable _ _ hn _ hn)

theorem base_generates : R.parabolic b.support = ⊤ := by
  apply top_unique
  rintro ⟨w, hw⟩ _
  induction hw using weylGroup.induction with
  | mem i =>
    exact R.refl_mem_of_closed b.support (i := i) (by rw [rootsOf_base]; trivial)
  | one => exact (R.parabolic _).one_mem
  | mul _ _ _ _ ha hb => exact (R.parabolic _).mul_mem (ha trivial) (hb trivial)

end LFInfra.RootTits.FiniteRootDatum
