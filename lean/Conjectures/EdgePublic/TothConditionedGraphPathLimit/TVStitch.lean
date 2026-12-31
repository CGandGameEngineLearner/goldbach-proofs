import Conjectures.EdgePublic.TothConditionedGraphPathLimit.TVLaw

noncomputable section
open TothPTL MeasureTheory Filter Topology GPath GPathBridge
open scoped Classical
namespace GPathTV

variable {d r : ℕ}

private lemma recover_head (s : Scene d r) (hv : s.Valid) (R : RWData d)
    (j : J r) (i : Fin r) {t : ℝ} (ht : 0 ≤ t) (hh : t < s.h) :
    ∀ᵐ ω ∂s.I.μ, ∀ᵐ ξ ∂s.law R j ω,
      recover t (raw s R j ω ξ i) = s.stitch R j ω i (ξ i) t := by
  have hhβ : s.h ≤ s.β := by linarith only [hv.2.2,h_pos s hv]
  obtain ⟨hq,hlim⟩ := phase_bounds s j i ht (hh.le.trans (hhβ.trans (tm_ge s hv j i)))
  have he := hlim.eventually (gt_mem_nhds hh)
  have hp := right_pi s.I ht (hh.le.trans hhβ) hlim
    (Eventually.of_forall fun n => (hq n).1) (he.mono fun _ hn => hn.le.trans hhβ)
  filter_upwards [hp] with ω hω
  refine ae_of_all _ fun ξ => recover_eq ?_
  filter_upwards [hω (s.a i),he] with n hn hn'
  simp only [raw,Scene.stitch,ite_eq_left hh.le,ite_eq_left hn'.le,Scene.left]
  exact hn

private lemma recover_tail (s : Scene d r) (hv : s.Valid) (R : RWData d)
    (j : J r) (i : Fin r) {t : ℝ} (ht : 0 ≤ t) (hT : t ≤ s.tm j i)
    (hh : s.tm j i - s.h ≤ t) :
    ∀ᵐ ω ∂s.I.μ, ∀ᵐ ξ ∂s.law R j ω,
      recover t (raw s R j ω ξ i) = s.stitch R j ω i (ξ i) t := by
  obtain ⟨hq,hlim⟩ := phase_bounds s j i ht hT
  let u := fun x => s.β - (s.tm j i - x)
  have hlim' : Tendsto (fun n => u (phase s j i (nextRat t n))) atTop (𝓝 (u t)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.sub hlim)
  have hlo : 0 ≤ u t := by unfold u; linarith only [hh,hv.2.2,h_pos s hv]
  have hhi (x : ℝ) (hx : x ≤ s.tm j i) : u x ≤ s.β :=
    sub_le_self _ (sub_nonneg.mpr hx)
  have hp := right_pi s.I hlo (hhi t hT) hlim'
    (Eventually.of_forall fun n => sub_le_sub_left (sub_le_sub_left (hq n).1 _) _)
    (Eventually.of_forall fun n => hhi _ (hq n).2)
  have ht' : s.h < t := by linarith only [tm_big s hv j i,hh]
  filter_upwards [hp] with ω hω
  refine ae_of_all _ fun ξ => recover_eq ?_
  filter_upwards [hω ((s.I.π s.β ω).symm (s.b i))] with n hn
  simp only [raw,Scene.stitch,ite_eq_right ht'.not_ge,
    ite_eq_right (ht'.trans_le (hq n).1).not_ge,
    ite_eq_left hh,ite_eq_left (hh.trans (hq n).1),Scene.right]
  exact hn

private lemma recover_mid (s : Scene d r) (hv : s.Valid) (R : RWData d)
    (j : J r) (i : Fin r) {t : ℝ} (ht : s.h ≤ t) (hh : t < s.tm j i - s.h) :
    ∀ᵐ ω ∂s.I.μ, ∀ᵐ ξ ∂s.law R j ω,
      recover t (raw s R j ω ξ i) = s.stitch R j ω i (ξ i) t := by
  have hT := hh.trans (sub_lt_self _ (h_pos s hv))
  obtain ⟨hq,hlim⟩ := phase_bounds s j i ((h_pos s hv).le.trans ht) hT.le
  have hq' (n) : s.h < phase s j i (nextRat t n) :=
    ht.trans_lt (lt_max_of_lt_right (lt_min hT (nextRat_bounds t n).1))
  have hr := right_rw R (sub_nonneg.mpr ht) (hlim.sub_const s.h)
    (Eventually.of_forall fun n => sub_le_sub_right (hq n).1 _)
  refine ae_of_all _ fun ω => ?_
  filter_upwards [law_ae s hv R j ω i hr] with ξ hξ
  have he : s.stitch R j ω i (ξ i) t = rwPos R (s.left i s.h ω) (ξ i) (t-s.h) := by
    rcases ht.eq_or_lt with e|e
    · rw [← e,Scene.stitch,ite_eq_left le_rfl,sub_self]
      ext k
      simp [rwPos,R.hN0]
    · simp only [Scene.stitch,ite_eq_right e.not_ge,ite_eq_right hh.not_ge]
  rw [he]
  refine recover_eq ?_
  filter_upwards [hξ (s.left i s.h ω),hlim.eventually (gt_mem_nhds hh)] with n hn hn'
  simp only [raw,Scene.stitch,ite_eq_right (hq' n).not_ge,ite_eq_right hn'.not_ge]
  exact hn

lemma recover_stitch (s : Scene d r) (hv : s.Valid) (R : RWData d)
    (j : J r) (i : Fin r) (u : Q) :
    let t := (u.val:ℝ)*s.tm j i
    ∀ᵐ ω ∂s.I.μ, ∀ᵐ ξ ∂s.law R j ω,
      recover t (raw s R j ω ξ i) = s.stitch R j ω i (ξ i) t := by
  intro t
  have hb := (beta_pos s hv).le.trans (tm_ge s hv j i)
  have ht : 0 ≤ t := mul_nonneg (umem u).1 hb
  have hT : t ≤ s.tm j i := mul_le_of_le_one_left hb (umem u).2
  rcases lt_or_ge t s.h with hh|hh
  · exact recover_head s hv R j i ht hh
  rcases lt_or_ge t (s.tm j i - s.h) with hh'|hh'
  · exact recover_mid s hv R j i hh hh'
  · exact recover_tail s hv R j i ht hT hh'

lemma refPath_ae (s : Scene d r) (hv : s.Valid) (R : RWData d) (j : J r) :
    ∀ᵐ ω ∂s.I.μ, ∀ᵐ ξ ∂s.law R j ω,
      readOut s j (raw s R j ω ξ) = s.refPath R j ω ξ := by
  have hc := ae_all_iff.mpr fun i => ae_all_iff.mpr fun u => recover_stitch s hv R j i u
  filter_upwards [hc] with ω hω
  have hh := ae_all_iff.mpr fun i => ae_all_iff.mpr fun u => hω i u
  filter_upwards [hh] with ξ hξ
  ext i u k
  simp only [readOut,Scene.refPath,hξ i u]

lemma integral_rho (s : Scene d r) (hv : s.Valid) (R : RWData d)
    {F : J r → U d r → ℝ} (hF : ∀ j, Test (F j)) (j : J r) :
    (∫ ω, ∫ z, test s F (j,z) ∂rho s R j ω ∂s.I.μ) =
    (∫ ω, s.value R j (F j) ω ∂s.I.μ) := by
  refine integral_congr_ae ?_
  filter_upwards [refPath_ae s hv R j] with ω hw
  have hm : Measurable (fun z => test s F (j,z)) := (test_meas s hF).comp measurable_prodMk_left
  rw [rho,integral_map (at_meas s R j ω).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hw] with ξ hξ
  exact congrArg (F j) hξ

end GPathTV
end
