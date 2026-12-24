import Mathlib
/- Extracted definition-level indicator step from ShaFiniteness/Flags/Canonical
   2d5f5118a6f8fdc053b6c9679ed7cdf7c4ebd4b0, HeckeWeil/AR/Flags
   b68fe1b694efbc68d22c069d4bd41c23149c70e4 and Ind
   4c559bee31ea6703e4a38bdf8c9f36f62ca230b7,
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   This is the concrete bounded-filtration part, not the full geometry. -/
noncomputable section
open Set Filter MeasureTheory Topology
namespace DOT1.FlagIndicator

variable {L : Type*} [Lattice L] [BoundedOrder L] [TopologicalSpace L]

def cut (U : L) (t : ℝ) : L :=
  if t≤0 then ⊤ else if t≤1 then U else ⊥

theorem anti (U : L) : Antitone (cut U) := by
  intro s t hst
  by_cases hs : s≤0
  · simp only [cut,if_pos hs]
    exact le_top
  · have ht : ¬t≤0 := fun h=>hs (hst.trans h)
    simp only [cut,if_neg hs,if_neg ht]
    by_cases ht' : t≤1
    · rw [if_pos ht',if_pos (hst.trans ht')]
    · rw [if_neg ht']
      exact bot_le

theorem left (U : L) (t : ℝ) :
    ContinuousWithinAt (cut U) (Iic t) t := by
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt t 0 with ht|ht
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s≤t)
    simp [cut,ht,hs.trans ht]
  · rcases le_or_gt t 1 with h1|h1
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with s (hs : s≤t) (h0 : 0<s)
      simp [cut,ht.not_ge,h1,h0.not_ge,hs.trans h1]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h1)] with s (hs : 1<s)
      simp [cut,ht.not_ge,h1.not_ge,(zero_lt_one.trans hs).not_ge,hs.not_ge]

theorem cut_one (U : L) : cut U 1=U := by simp [cut]

theorem cut_mono_iff (U V : L) : (∀ t,cut U t≤cut V t)↔U≤V := by
  constructor
  · intro h
    simpa only [cut_one] using h 1
  · intro h t
    unfold cut
    split_ifs <;> first | exact h | exact le_rfl

theorem cut_inf (U V : L) (t : ℝ) : cut (U⊓V) t=cut U t⊓cut V t := by
  unfold cut
  split_ifs <;> simp

theorem cut_sup (U V : L) (t : ℝ) : cut (U⊔V) t=cut U t⊔cut V t := by
  unfold cut
  split_ifs <;> simp

def tailLen (ell : L→ℝ) (f : ℝ→L) (t : ℝ) : ℝ :=
  ell (f t)-if t≤0 then ell ⊤ else 0

theorem tail_eq (ell : L→ℝ) (hbot : ell ⊥=0) (U : L) :
    tailLen ell (cut U) = (Ioc (0:ℝ) 1).indicator (fun _=>ell U) := by
  funext t
  rcases le_or_gt t 0 with h0|h0
  · rw [tailLen,cut,if_pos h0,if_pos h0,sub_self,indicator_of_notMem]
    exact fun h=>h0.not_gt h.1
  · rcases le_or_gt t 1 with h1|h1
    · have hmem : t ∈ Ioc (0:ℝ) 1 := Set.mem_Ioc.mpr ⟨h0,h1⟩
      rw [tailLen,cut,if_neg h0.not_ge,if_pos h1,if_neg h0.not_ge,sub_zero,
        indicator_of_mem hmem]
    · have hmem : t ∉ Ioc (0:ℝ) 1 := fun h=>h1.not_ge (Set.mem_Ioc.mp h).2
      rw [tailLen,cut,if_neg h0.not_ge,if_neg h1.not_ge,if_neg h0.not_ge,hbot,sub_zero,
        indicator_of_notMem hmem]

theorem second_moment_integrable (ell : L→ℝ) (hbot : ell ⊥=0) (U : L) :
    Integrable (fun t=> (1+|t|)*tailLen ell (cut U) t) volume := by
  have hf : Continuous (fun t : ℝ=>(1+|t|)*ell U) :=
    (continuous_const.add continuous_abs).mul continuous_const
  have hi : IntegrableOn (fun t : ℝ=>(1+|t|)*ell U) (Ioc 0 1) :=
    (hf.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have he : (fun t=>(1+|t|)*tailLen ell (cut U) t)=
      (Ioc (0:ℝ) 1).indicator (fun t=>(1+|t|)*ell U) := by
    funext t
    rw [tail_eq ell hbot U]
    by_cases h : t∈Ioc (0:ℝ) 1 <;> simp [h]
  rw [he,integrable_indicator_iff measurableSet_Ioc]
  exact hi

theorem indicator_length (ell : L→ℝ) (hbot : ell ⊥=0) (U : L) :
    (∫ t,tailLen ell (cut U) t)=ell U := by
  rw [tail_eq ell hbot U,integral_indicator measurableSet_Ioc,setIntegral_const]
  simp

end DOT1.FlagIndicator
