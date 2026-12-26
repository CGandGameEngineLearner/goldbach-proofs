import Conjectures.TriangleLogSaving.Ou01.General

namespace PairErasure
open Finset

theorem eq_ne_pair {C E U : Finset ℕ} :
    U ∈ M \ {C,E} ↔ U ∈ M ∧ U ≠ C ∧ U ≠ E := by
  simp [not_or]

set_option maxRecDepth 8192 in
theorem flip_iff {C : Finset ℕ} (hC : C ∈ M) (s : Full (M.erase C)) :
    Flip C ↔ ∃ E ∈ M.erase C, ¬ Full (M \ {C,E}) := by
  classical
  constructor
  · rintro ⟨w,v,_,_,_,hc⟩
    obtain ⟨E,hE⟩ := card_eq_one.mp hc
    have hm' := mem_singleton_self E
    rw [← hE] at hm'
    have mem := mem_filter.mp hm'
    refine ⟨E,mem.1,fun h => ?_⟩
    have hz : ∀ x ∈ D, w x - v x = 0 := by
      apply h (fun x => w x - v x)
      intro U hU
      obtain ⟨hu,hn,hn'⟩ := eq_ne_pair.mp hU
      rw [obs_minus,sub_eq_zero]
      by_contra he
      apply hn'
      apply mem_singleton.mp
      rw [← hE]
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hn,hu⟩,he⟩
    apply mem.2
    exact sum_congr rfl fun x hx => by rw [sub_eq_zero.mp (hz x hx)]
  · rintro ⟨E,he,h⟩
    obtain ⟨_,hem⟩ := mem_erase.mp he
    unfold Full at h
    obtain ⟨d,hd⟩ := not_forall.mp h
    obtain ⟨h0,h1⟩ := not_imp.mp hd
    have hn : obs E d ≠ 0 := by
      intro hz
      apply h1
      apply s d
      intro U hu
      by_cases e : U = E
      · exact e.symm ▸ hz
      · exact h0 U (eq_ne_pair.mpr ⟨(mem_erase.mp hu).2,(mem_erase.mp hu).1,e⟩)
    obtain ⟨m,hm,hz⟩ := positive_center E hem d
    have allz : ∀ U ∈ M.erase C, U ≠ E → obs U d = 0 := by
      intro U hu hne
      exact h0 U (eq_ne_pair.mpr ⟨(mem_erase.mp hu).2,(mem_erase.mp hu).1,hne⟩)
    refine ⟨fun x => m x + d x,fun x => m x - d x,?_,?_,?_,card_eq_one.mpr ⟨E,?_⟩⟩
    · intro x hx
      linarith [(abs_lt.mp (hm x hx)).1]
    · intro x hx
      exact sub_pos.mpr (abs_lt.mp (hm x hx)).2
    · intro U hu
      rw [obs_plus,obs_minus]
      by_cases e : U = E
      · rw [e,hz]
        ring
      · simp [allz U hu e]
    · ext U
      rw [mem_filter,mem_singleton,obs_plus,obs_minus]
      constructor
      · rintro ⟨hu,hne⟩
        by_contra hUE
        exact hne (by simp [allz U hu hUE])
      · rintro rfl
        exact ⟨he,fun eq => hn (by linarith)⟩

end PairErasure
