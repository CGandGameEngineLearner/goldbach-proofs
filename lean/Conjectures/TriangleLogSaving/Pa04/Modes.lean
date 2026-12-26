import Conjectures.TriangleLogSaving.Pa04.ModesIndex

namespace PA4
open PairErasure Finset OV2 OV03 ModeAux
open scoped Classical
noncomputable section

private lemma restrict_reads {C : Finset ℕ} {F : Rows} {s : Finset ℕ} {d : W}
    (h : Links C s F) (hr : reads C F d) :
    exactOn s d ∧ (s ∈ cores → rd C d = 0) := by
  refine ⟨fun i hi => (hr _ (mem_insert_of_mem (mem_image_of_mem row hi))).trans
    (h.rows i hi),fun hs => ?_⟩
  exact not_ne_iff.mp (mt (hr C (mem_insert_self _ _)).mp (h.extra.mpr hs))

theorem parts_rep {b : ℕ} (hb : b ∈ range 42) {s : Finset ℕ} (hs : s ∈ parts b) :
    ∃ d ∈ fixed b, exactOn s d ∧ (s ∈ cores → rd (OU02.winner b) d = 0) := by
  obtain ⟨F,hf,h⟩ := part_mode hb hs
  obtain ⟨d,hd,hr⟩ := mode_raw hf
  exact ⟨d,Submodule.subset_span hd,restrict_reads h hr⟩

theorem parts_has {b : ℕ} (hb : b ∈ range 42) {s : Finset ℕ} (hs : s ∈ parts b) :
    has (fixed b) s := by
  obtain ⟨d,hd,hr,_⟩ := parts_rep hb hs
  exact ⟨d,hd,hr⟩

theorem core_has {b : ℕ} (hb : b ∈ range 42) {s : Finset ℕ} (hs : s ∈ cores) :
    ∃ d ∈ fixed b, exactOn s d ∧ rd (OU02.winner b) d = 0 := by
  have hs' : s ∈ parts b := List.mem_append.mpr (Or.inl hs)
  obtain ⟨d,hd,hr,hz⟩ := parts_rep hb hs'
  exact ⟨d,hd,hr,hz hs⟩

theorem parts_raw {b : ℕ} (hb : b ∈ range 42) {d : W}
    (hd : d ∈ raw (insert (OU02.winner b) M)) (hne : d ≠ 0) :
    ∃ s ∈ parts b, exactOn s d ∧ (s ∈ cores → rd (OU02.winner b) d = 0) := by
  obtain ⟨F,hf,hr⟩ := raw_mode (fix_mem hb) hd hne
  obtain ⟨s,hs,h⟩ := mode_part hb hf
  exact ⟨s,hs,restrict_reads h hr⟩

private lemma off_mode {C : Finset ℕ} {F : Rows} {s : Finset ℕ} {d : W}
    (h : Links C s F) (hd : exactOn s d) (hz : s ∈ cores → rd C d = 0)
    {U : Finset ℕ} (hu : U ∈ insert C M) (hn : U ∉ F) : rd U d = 0 := by
  rcases mem_insert.mp hu with rfl | hm
  · exact hz (h.extra.mp hn)
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact not_ne_iff.mp (mt ((hd i hi).trans (h.rows i hi).symm).mp hn)

/- Cancel one old reading. The residual vector vanishes off the other
   two rows, so double-erasure full rank forces it to be zero. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem parts_prop {b : ℕ} (hb : b ∈ range 42) {s : Finset ℕ} (hs : s ∈ parts b)
    {x y : W} (hx : exactOn s x) (hx0 : s ∈ cores → rd (OU02.winner b) x = 0)
    (hy : exactOn s y) (hy0 : s ∈ cores → rd (OU02.winner b) y = 0) :
    ∃ c : ℝ, x = c • y := by
  obtain ⟨F,hf,h⟩ := part_mode hb hs
  obtain ⟨i,hi,his⟩ := h.pick
  obtain ⟨hsub,n⟩ := mem_powersetCard.mp (mem_filter.mp hf).1
  have hiF := (h.rows i hi).mpr his
  have he : F.erase (row i) ∈ (insert (OU02.winner b) M).powersetCard 2 := by
    refine mem_powersetCard.mpr ⟨Subset.trans (erase_subset _ _) hsub,?_⟩
    rw [card_erase_of_mem hiF,n]
  refine ⟨ev i x / ev i y,sub_eq_zero.mp ?_⟩
  apply full_zero (fix_double (fix_mem hb) _ he)
  intro U hu
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hu
  rw [map_sub,map_smul,smul_eq_mul]
  by_cases e : U = row i
  · subst U
    exact sub_eq_zero.mpr (div_mul_cancel₀ (ev i x) ((hy i hi).mpr his)).symm
  · have out : U ∉ F := fun hu => hn (mem_erase.mpr ⟨e,hu⟩)
    rw [off_mode h hx hx0 hm out,off_mode h hy hy0 hm out,mul_zero,sub_zero]

theorem parts_le {b : ℕ} (hb : b ∈ range 42) {T : Submodule ℝ W}
    (h : ∀ s ∈ parts b, ∃ d ∈ T, exactOn s d ∧ (s ∈ cores → rd (OU02.winner b) d = 0)) :
    fixed b ≤ T := by
  apply Submodule.span_le.mpr
  intro x hx
  by_cases e : x = 0
  · exact e.symm ▸ T.zero_mem
  obtain ⟨s,hs,hx,hx0⟩ := parts_raw hb hx e
  obtain ⟨y,hy,hy',hy0⟩ := h s hs
  obtain ⟨c,rfl⟩ := parts_prop hb hs hx hx0 hy' hy0
  exact T.smul_mem c hy

theorem parts_cover {b : ℕ} (hb : b ∈ range 42) {A : Finset ℕ}
    (hA : ∀ s ∈ parts b, s ⊆ A) : ∀ d ∈ fixed b, ∀ i ∈ I, i ∉ A → ev i d = 0 := by
  intro d hd i hi hn
  have le : fixed b ≤ LinearMap.ker (ev i) := by
    apply parts_le hb
    intro s hs
    obtain ⟨x,_,hx,hz⟩ := parts_rep hb hs
    exact ⟨x,LinearMap.mem_ker.mpr (not_ne_iff.mp fun h => hn
      (hA s hs ((hx i hi).mp h))),hx,hz⟩
  exact LinearMap.mem_ker.mp (le hd)

theorem upper_fix {b : ℕ} (hb : b ∈ range 42) :
    Module.finrank ℝ (fixed b) ≤ 30 + OV03.extraCount b := by
  let J := (parts b).toFinset
  have get (s : ↥J) := parts_rep hb (List.mem_toFinset.mp s.property)
  choose f hf hr using get
  have le : fixed b ≤ Submodule.span ℝ (Set.range f) := by
    apply parts_le hb
    intro s hs
    let u : ↥J := ⟨s,List.mem_toFinset.mpr hs⟩
    exact ⟨f u,Submodule.subset_span ⟨u,rfl⟩,hr u⟩
  calc
    _ ≤ _ := Submodule.finrank_mono le
    _ ≤ Fintype.card ↥J := finrank_range_le_card (R := ℝ) f
    _ = J.card := Fintype.card_coe J
    _ ≤ (parts b).length := List.toFinset_card_le _
    _ = _ := by rw [parts,List.length_append,cores,List.length_map,List.length_map,
      shared_size,(inspected_all hb).1]

end
end PA4
