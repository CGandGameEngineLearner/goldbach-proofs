import Conjectures.TriangleLogSaving.Pa04.Rank

namespace PA4
open PairErasure Finset

namespace Exceptional
private def quad : Finset ℕ := {113,148,163,180}

-- All four exceptional supports fit in this one coordinate subspace.
private noncomputable def localSpace : Submodule ℝ W :=
  ⨅ i ∈ I, ⨅ _ : i ∉ quad, LinearMap.ker (ev i)

private lemma local_iff {d : W} :
    d ∈ localSpace ↔ ∀ i ∈ I, i ∉ quad → ev i d = 0 := by
  simp only [localSpace,Submodule.mem_iInf,LinearMap.mem_ker]

-- Single erasure in OU01 means the three other coordinates already
-- determine a vector supported here.
set_option maxRecDepth 10000 in
private lemma local_bound : Module.finrank ℝ localSpace ≤ 3 := by
  let s := quad.erase 163
  have cs : s.card = 3 := by decide
  refine (upper (S := localSpace) (s := s) ?_).trans cs.le
  intro d hd hz
  have hm : row 163 ∈ M := mem_image_of_mem _ (show 163 ∈ I by decide)
  have zero : ∀ x ∈ D, extD d x = 0 := by
    apply PairErasure.single _ hm
    intro U hu
    obtain ⟨hne,hU⟩ := mem_erase.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
    change ev i d = 0
    by_cases hq : i ∈ quad
    · exact hz i (mem_erase.mpr ⟨fun he => hne (congrArg row he),hq⟩)
    · exact local_iff.mp hd i hi hq
  ext i
  simpa only [extD,dite_eq_left i.isLt,Pi.zero_apply,Fin.eta] using
    zero i.val (mem_range.mpr i.isLt)

private def outside (L : List (Finset ℕ)) := L.filter fun s => decide (¬ s ⊆ quad)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
private lemma outside_count : (outside (parts 2)).length = 28 := by decide +kernel

-- From every remaining support keep a single representative, retaining
-- the additional condition P imposed by the extra row.
private lemma cover_aux {L : List (Finset ℕ)} {P : Finset ℕ → W → Prop}
    (hw : ∀ s ∈ L, ∃ d, exactOn s d ∧ P s d) :
    ∃ T : Submodule ℝ W, Module.finrank ℝ T ≤ 3 + (outside L).length ∧
      ∀ s ∈ L, ∃ d ∈ T, exactOn s d ∧ P s d := by
  let E := (outside L).toFinset
  have rep (s : ↥E) : ∃ d, exactOn s.val d ∧ P s.val d :=
    hw s.val (List.mem_filter.mp (List.mem_toFinset.mp s.property)).1
  choose v hv using rep
  let U := Submodule.span ℝ (Set.range v)
  have dim : Module.finrank ℝ U ≤ (outside L).length := by
    have e : Module.finrank ℝ U ≤ Fintype.card ↥E := finrank_range_le_card v
    rw [Fintype.card_coe] at e
    exact e.trans (List.toFinset_card_le _)
  refine ⟨localSpace ⊔ U,(Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add local_bound dim),?_⟩
  intro s hs
  by_cases h : s ⊆ quad
  · obtain ⟨d,hx,hp⟩ := hw s hs
    refine ⟨d,?_,hx,hp⟩
    apply (show localSpace ≤ localSpace ⊔ U from le_sup_left)
    apply local_iff.mpr
    intro i hi hn
    by_contra ne
    exact hn (h ((hx i hi).mp ne))
  · let q : ↥E := ⟨s,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hs,decide_eq_true h⟩)⟩
    refine ⟨v q,?_,hv q⟩
    apply (show U ≤ localSpace ⊔ U from le_sup_right)
    exact Submodule.subset_span (Set.mem_range_self q)

lemma cover {P : Finset ℕ → W → Prop}
    (hw : ∀ s ∈ parts 2, ∃ d, exactOn s d ∧ P s d) :
    ∃ T : Submodule ℝ W, Module.finrank ℝ T ≤ 31 ∧
      ∀ s ∈ parts 2, ∃ d ∈ T, exactOn s d ∧ P s d := by
  obtain ⟨T,hT,hv⟩ := cover_aux hw
  rw [outside_count] at hT
  exact ⟨T,hT,hv⟩

end Exceptional
end PA4
