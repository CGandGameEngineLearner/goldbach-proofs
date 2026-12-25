import Mathlib
import Conjectures.Bsd.ClosureUpperWaveCV1

namespace ConeFaces
open Conjectures.Bsd.UpperWaveCV1.Wind Set Filter Topology
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] (K : Sector ι)

set_option maxHeartbeats 2000000 in
theorem dir_cont : Continuous (dir (ι := ι)) := by
  apply continuous_pi
  rintro (_ | i)
  · exact continuous_const
  · exact continuous_apply i

set_option maxHeartbeats 2000000 in
theorem slope_id (x : Slope ι) : Conjectures.Bsd.UpperWaveCV1.Wind.slope (dir x) = x := by
  ext i
  simp [Conjectures.Bsd.UpperWaveCV1.Wind.slope, dir]

set_option maxHeartbeats 2000000 in
theorem rescale (p : Mom ι) (h : 0 < p none) :
    p = p none • dir (Conjectures.Bsd.UpperWaveCV1.Wind.slope p) := by
  ext i
  cases i with
  | none => simp [dir]
  | some i =>
    simp only [Pi.smul_apply, dir, Conjectures.Bsd.UpperWaveCV1.Wind.slope, smul_eq_mul]
    field_simp

set_option maxHeartbeats 2000000 in
theorem eliminate_horizontal (p : Mom ι) (h : p none = 0)
    (x : Slope ι) (hx : x ∈ K.carrier)
    (H : ∀ t : ℝ, 0 ≤ t → (fun i => x i + t * p (some i)) ∈ K.carrier) :
    p = 0 := by
  ext j
  cases j with
  | none => exact h
  | some i =>
    obtain ⟨M,hM⟩ := (K.compact.image (continuous_apply i)).isBounded.exists_norm_le
    change p (some i) = 0
    by_contra hn
    have hpos := abs_pos.mpr hn
    have hxM := hM _ (mem_image_of_mem (fun y : Slope ι => y i) hx)
    rw [Real.norm_eq_abs] at hxM
    let t := (2*M+1) / |p (some i)|
    have hM0 := (abs_nonneg _).trans hxM
    have ht : 0 ≤ t := by unfold t; positivity
    have hpM := hM _ (mem_image_of_mem (fun y : Slope ι => y i) (H t ht))
    rw [Real.norm_eq_abs] at hpM
    have ha := abs_sub (x i + t * p (some i)) (x i)
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht] at ha
    have he : t * |p (some i)| = 2*M+1 := div_mul_cancel₀ _ hpos.ne'
    linarith

set_option maxHeartbeats 2000000 in
theorem cone_iff (F : Finset (Face ι)) (hn : -coord none ∈ F)
    (hF : ∀ x, x ∈ K.carrier ↔ ∀ f ∈ F, f (dir x) ≤ 0) (p : Mom ι) :
    p ∈ K.cone ↔ ∀ f ∈ F, f p ≤ 0 := by
  constructor
  · rintro ⟨r, hr, x, hx, rfl⟩ f hf
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hr ((hF x).mp hx f hf)
  intro hp
  have h0 : 0 ≤ p none := neg_nonpos.mp (show -(p none) ≤ 0 from hp _ hn)
  obtain he | he := h0.eq_or_lt
  · obtain ⟨x,hx⟩ := K.solid
    have hc := interior_subset hx
    have hz : p = 0 := by
      apply eliminate_horizontal K p he.symm x hc
      intro t ht
      apply (hF _).mpr
      intro f hf
      have hd : dir (fun i => x i + t * p (some i)) = dir x + t • p := by
        ext i
        cases i <;> simp [dir, ← he]
      rw [hd, map_add, map_smul, smul_eq_mul]
      exact add_nonpos ((hF _).mp hc _ hf) (mul_nonpos_of_nonneg_of_nonpos ht (hp _ hf))
    exact ⟨0, le_rfl, x, hc, hz.trans (zero_smul _ _).symm⟩
  · refine ⟨p none, he.le, Conjectures.Bsd.UpperWaveCV1.Wind.slope p, (hF _).mpr ?_, rescale p he⟩
    intro f hf
    have hv := hp f hf
    nth_rw 1 [rescale p he] at hv
    rw [map_smul, smul_eq_mul] at hv
    exact nonpos_of_mul_nonpos_right hv he

set_option maxHeartbeats 2000000 in
theorem slice (r : ℝ) : IsCompact {p ∈ K.cone | p none ≤ r} := by
  have he : {p ∈ K.cone | p none ≤ r} =
      (fun t : ℝ × Slope ι => t.1 • dir t.2) '' (Icc 0 r ×ˢ K.carrier) := by
    ext p
    constructor
    · rintro ⟨⟨a,ha,x,hx,rfl⟩,hb⟩
      exact ⟨(a,x),⟨⟨ha,by simpa [dir] using hb⟩,hx⟩,rfl⟩
    · rintro ⟨⟨a,x⟩,⟨⟨ha,hb⟩,hx⟩,rfl⟩
      exact ⟨⟨a,ha,x,hx,rfl⟩,by simpa [dir] using hb⟩
  rw [he]
  exact (isCompact_Icc.prod K.compact).image (continuous_fst.smul (dir_cont.comp continuous_snd))

set_option maxHeartbeats 2000000 in
theorem criterion (F : Finset (Face ι)) (h0 : 0 ∉ F)
    (hc : ∀ p, p ∈ K.cone ↔ ∀ f ∈ F, f p ≤ 0) (p : Mom ι) :
    p ∈ interior K.cone ↔ ∀ f ∈ F, f p < 0 := by
  constructor
  · intro hp f hf
    have hf0 : f ≠ 0 := fun he => h0 (he ▸ hf)
    have sur : Function.Surjective f := by
      obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp hf0
      change f w ≠ 0 at hw
      intro y
      exact ⟨(y/f w) • w, by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hw]⟩
    have hi : p ∈ interior (f ⁻¹' Iic (0:ℝ)) := interior_mono (fun q hq => (hc q).mp hq f hf) hp
    rw [f.interior_preimage sur, interior_Iic] at hi
    exact hi
  · intro h
    rw [mem_interior_iff_mem_nhds]
    have HH : ∀ᶠ q in 𝓝 p, ∀ f ∈ F, f q < 0 :=
      (eventually_all_finset F).mpr fun f hf =>
        f.continuous.continuousAt.eventually (gt_mem_nhds (h f hf))
    exact Filter.mem_of_superset HH fun q hq => (hc q).mpr fun f hf => (hq f hf).le

set_option maxHeartbeats 2000000 in
theorem interior_equiv (F : Finset (Face ι))
    (hF : ∀ x, x ∈ K.carrier ↔ ∀ f ∈ F, f (dir x) ≤ 0)
    (hc : ∀ p, p ∈ K.cone ↔ ∀ f ∈ F, f p ≤ 0) (x : Slope ι) :
    x ∈ interior K.carrier ↔ dir x ∈ interior K.cone := by
  rw [mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
  constructor
  · intro hx
    have hs : ContinuousAt (Conjectures.Bsd.UpperWaveCV1.Wind.slope (ι := ι)) (dir x) := continuousAt_pi.mpr fun i =>
      (continuous_apply (some i)).continuousAt.div (continuous_apply none).continuousAt
        (by simp [dir])
    have hm : ∀ᶠ p in 𝓝 (dir x), Conjectures.Bsd.UpperWaveCV1.Wind.slope p ∈ K.carrier := hs.eventually (by rw [slope_id]; exact hx)
    have hp : ∀ᶠ p in 𝓝 (dir x), 0 < p none :=
      (continuous_apply none).continuousAt.eventually (lt_mem_nhds (by simp [dir] : (0:ℝ)<dir x none))
    exact (hp.and hm).mono fun p h => ⟨_,h.1.le,_,h.2,rescale p h.1⟩
  · intro h
    have H : ∀ᶠ y in 𝓝 x, dir y ∈ K.cone := dir_cont.continuousAt.eventually h
    exact H.mono fun y hy => (hF y).mpr ((hc _).mp hy)

set_option maxHeartbeats 2000000 in
theorem main : WaveCWindSectorFaces := by
  intro ι _ K
  classical
  obtain ⟨s,hs⟩ := K.poly
  let F := insert (-coord (ι:=ι) none) (s.erase 0)
  have hn : -coord none ∈ F := Finset.mem_insert_self ..
  have h0 : (0:Face ι) ∉ F := by
    have ne : -coord (ι:=ι) none ≠ 0 := by
      intro he
      have := DFunLike.congr_fun he (dir 0)
      change -(1:ℝ) = 0 at this
      norm_num at this
    simp [F, Ne.symm ne]
  have hF : ∀ x, x ∈ K.carrier ↔ ∀ f ∈ F, f (dir x) ≤ 0 := by
    intro x
    rw [hs]
    constructor
    · intro h f hf
      rcases Finset.mem_insert.mp hf with rfl|ha
      · exact (show -(1:ℝ) ≤ 0 by norm_num)
      · exact h _ (Finset.mem_erase.mp ha).2
    · intro h f hf
      by_cases hz : f = 0
      · simp [hz]
      · exact h _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz,hf⟩))
  have hc := cone_iff K F hn hF
  have hi := criterion K F h0 hc
  refine ⟨F, ⟨_,hn⟩,h0,hn,hF,hc,?_,?_,slice K,?_,hi,?_⟩
  · have e : K.cone = ⋂ f ∈ F, {p | f p ≤ (0:ℝ)} := by
      ext p
      simp only [hc, mem_iInter,mem_ofPred_eq]
    rw [e]
    exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_le f.continuous continuous_const
  · intro x hx y hy a b ha hb _
    apply (hc _).mpr
    intro f hf
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha ((hc _).mp hx f hf))
      (mul_nonpos_of_nonneg_of_nonpos hb ((hc _).mp hy f hf))
  · intro p q hp hq
    apply (hc _).mpr
    intro f hf
    rw [map_add]
    exact add_nonpos ((hc _).mp hp f hf) ((hc _).mp hq f hf)
  · intro x
    exact (interior_equiv K F hF hc x).trans (hi _)

end
end ConeFaces

set_option maxHeartbeats 2000000 in
theorem Conjectures.Bsd.UpperWcWindSectorFaces : (Conjectures.Bsd.UpperWaveCV1.Wind.WaveCWindSectorFaces) := by
  exact ConeFaces.main
