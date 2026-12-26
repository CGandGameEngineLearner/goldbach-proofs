import Conjectures.TriangleLogSaving.Pa04.Defs
import Conjectures.TriangleLogSaving.Ov03.Result

/- The no-four argument adapts OV01/Bound by wcwishson, Apache-2.0.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/TriangleLogSaving/Ov01/Bound.lean
   Here the support includes the repair, so the double-erasure property
   also supplies a matching lower bound. -/
namespace PA4
open PairErasure Finset OV2 OV03
open scoped Classical
noncomputable section

namespace ModeAux

lemma full_zero {G : Rows} (h : Full G) {d : W} (hz : ∀ U ∈ G, rd U d = 0) : d = 0 := by
  have z := h (extD d) hz
  ext i
  simpa only [extD,dite_eq_left i.isLt,Pi.zero_apply,Fin.eta] using
    z i.val (mem_range.mpr i.isLt)

def reads (C : Finset ℕ) (F : Rows) (d : W) : Prop :=
  ∀ U ∈ insert C M, rd U d ≠ 0 ↔ U ∈ F

private lemma reads_dv {C : Finset ℕ} {F : Rows} {x y : ℕ → ℝ}
    (he : ∀ U, U ∈ F ↔ U ∈ insert C M ∧ obs U x ≠ obs U y) :
    reads C F (dv x y) := by
  intro U hu
  rw [read_dv,ne_eq,sub_eq_zero,he,and_iff_right hu]

lemma mode_raw {C : Finset ℕ} {F : Rows} (hf : F ∈ modes C) :
    ∃ d ∈ raw (insert C M), reads C F d := by
  obtain ⟨_,x,y,hx,hy,_,hs,he⟩ := mem_filter.mp hf
  exact ⟨dv x y,⟨x,y,hx,hy,hs,fun _ => rfl⟩,reads_dv he⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
lemma raw_mode {C : Finset ℕ} (hc : C ∈ OU02.fixes) {d : W}
    (hd : d ∈ raw (insert C M)) (hne : d ≠ 0) :
    ∃ F ∈ modes C, reads C F d := by
  obtain ⟨x,y,hx,hy,hs,he⟩ := hd
  have eq : d = dv x y := funext he
  subst d
  have ne : ¬ ∀ i ∈ D, x i = y i := by
    intro h
    apply hne
    ext i
    exact sub_eq_zero.mpr (h i.val (mem_range.mpr i.isLt))
  let F := diff (insert C M) x y
  have exactF (U) : U ∈ F ↔ U ∈ insert C M ∧ obs U x ≠ obs U y := mem_filter
  have sub : F ⊆ insert C M := filter_subset _ _
  have hr := reads_dv exactF
  have low : 2 ≤ F.card := by
    have old := OV01.bound hx hy ne (fun U hu => hs U (mem_insert_of_mem hu))
      (F := diff M x y) (fun U => mem_filter)
    have incl : diff M x y ⊆ F := by
      intro U hu
      obtain ⟨hm,hn⟩ := mem_filter.mp hu
      exact (exactF U).mpr ⟨mem_insert_of_mem hm,hn⟩
    have := card_le_card incl
    omega
  have two : F.card ≠ 2 := by
    intro h
    apply hne
    apply full_zero (fix_double hc F (mem_powersetCard.mpr ⟨sub,h⟩))
    intro U hu
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hu
    exact not_ne_iff.mp (mt (hr U hm).mp hn)
  have four : ¬ 4 ≤ F.card := by
    intro ge
    obtain ⟨T,ht,n⟩ := exists_subset_card_eq ge
    have clear : OU02.free (insert C M) := by
      rw [← OU02.original]
      exact (mem_filter.mp hc).2.2.2.2.1
    have bad : T ∈ OU02.quads (insert C M) := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.trans ht sub,n⟩,
        fun i => x i + y i,fun i hi => add_pos (hx i hi) (hy i hi),?_⟩
      intro U hu
      obtain ⟨hm,hn⟩ := (exactF U).mp (ht hu)
      change obs U (fun i => x i + y i) = 0
      rw [obs_plus,(sq_eq_sq_iff_eq_or_eq_neg.mp (hs U hm)).resolve_left hn]
      exact neg_add_cancel _
    unfold OU02.free at clear
    rw [clear] at bad
    exact notMem_empty _ bad
  exact ⟨F,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,by omega⟩,x,y,hx,hy,ne,hs,exactF⟩,hr⟩

end ModeAux
end
end PA4
