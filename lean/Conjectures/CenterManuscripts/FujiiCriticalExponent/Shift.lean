import Conjectures.CenterManuscripts.FujiiCriticalExponent.Displacement
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Translation
import Conjectures.CenterManuscripts.FujiiOriginalFailure.ContourBounds
import Conjectures.CenterManuscripts.FujiiOriginalFailure.InfiniteShift

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: EffectiveContourRectangle, EffectiveContourBounds, EffectiveContour
-/

noncomputable section
open Complex Filter Set
open scoped Topology
namespace Fujii.EffectiveMangoldt

private lemma oddCharacter : chi4.Odd := by
  change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
  rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from by decide]
  norm_num

lemma stripZero_of_beta_zero {w : ℂ} (hw : -1 < w.re) (hz : chi4.LFunction w = 0) :
    ∃ ρ : StripZero, w = ρ.val := by
  have hg : chi4.gammaFactor w ≠ 0 := by
    rw [oddCharacter.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [chi4.LFunction_eq_completed_div_gammaFactor w (.inr (by decide))] at hz
  have hc := (div_eq_zero_iff.mp hz).resolve_right hg
  apply (betaCompletion_zero_iff w).mp
  change (4:ℂ) ^ (w/2) * chi4.completedLFunction w = 0
  rw [hc, mul_zero]

private lemma gammaNumerator_analytic {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : -a < s.re) :
    AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 + z / (a : ℂ))) s := by
  have hg : AnalyticOnNhd ℂ Complex.Gamma rightHalfPlane := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_rightHalfPlane
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro n he
    have h := congrArg Complex.re he
    simp only [Complex.neg_re, Complex.natCast_re] at h
    change 0 < z.re at hz
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : (1 + s / (a : ℂ)) ∈ rightHalfPlane := by
    change 0 < (1 + s / (a : ℂ)).re
    rw [Complex.add_re, Complex.one_re, Complex.div_ofReal_re]
    have := (lt_div_iff₀ ha).mpr (show (-1:ℝ)*a < s.re by linarith)
    linarith
  exact (hg _ hp).comp (f := fun z : ℂ ↦ 1 + z / (a : ℂ)) (analyticAt_const.add analyticAt_id.div_const)

private lemma betaShift_analytic {u : ℝ} {s : ℂ} (hn : chi4.LFunction (s+u) ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ -logDeriv chi4.LFunction (z+u)) s := by
  have hb := analyticAt_beta (s+u)
  have hd : AnalyticAt ℂ (logDeriv chi4.LFunction) (s+u) := hb.deriv.div hb hn
  exact (hd.comp (f := fun z : ℂ ↦ z+u) (analyticAt_id.add analyticAt_const)).neg

private lemma expScale (y : ℝ) (s : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (z*y)) s :=
  ((Complex.differentiable_exp (𝕜 := ℂ)).analyticAt _).fun_comp (analyticAt_id.mul analyticAt_const)

private lemma continued_mero {a : ℝ} (ha : 0 < a) (u y : ℝ) {s : ℂ} (hs : -a < s.re) :
    MeromorphicAt (continuedIntegrand a u y) s := by
  have hb := analyticAt_beta (s+u)
  have hd : MeromorphicAt (logDeriv chi4.LFunction) (s+u) := hb.deriv.meromorphicAt.div hb.meromorphicAt
  have ht := hd.comp_analyticAt (g := fun z : ℂ ↦ z+u) (x := s) (analyticAt_id.add analyticAt_const)
  exact (ht.neg.mul ((gammaNumerator_analytic ha hs).meromorphicAt.div analyticAt_id.meromorphicAt)).mul
    (expScale y s).meromorphicAt

private lemma continued_analytic {a u : ℝ} (ha : 0 < a) (y : ℝ) {s : ℂ} (hs : -a < s.re)
    (hs₀ : s ≠ 0) (hn : chi4.LFunction (s+u) ≠ 0) : AnalyticAt ℂ (continuedIntegrand a u y) s :=
  ((betaShift_analytic hn).mul ((gammaNumerator_analytic ha hs).div analyticAt_id hs₀)).mul (expScale y s)

private lemma translated_coefficient (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a)
    (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) (ρ : StripZero) :
    Tendsto (fun s : ℂ ↦ (s-(ρ.val-u)) * continuedIntegrand a u y s)
      (𝓝[≠] (ρ.val-u)) (𝓝 (translatedResidue a u y ρ)) := by
  let p := ρ.val - (u : ℂ)
  have hshift : Tendsto (fun s : ℂ ↦ s+u) (𝓝[≠] p) (𝓝[≠] ρ.val) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : ContinuousAt (fun s : ℂ ↦ s+(u:ℂ)) p := by fun_prop
      simpa only [p, sub_add_cancel] using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] p ≤ 𝓝 p)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun he ↦ hs (eq_sub_of_add_eq he)
  have hp : -a < p.re := by simp only [p, sub_re, ofReal_re, re_stripZero hRH]; linarith [hu.2]
  have hM : AnalyticAt ℂ (continuedSymbol a) p :=
    (gammaNumerator_analytic (by linarith) hp).div analyticAt_id (translated_zero_ne hRH ρ u)
  have h := ((((tendsto_mul_logDeriv_beta ρ).comp hshift).neg).mul
    (hM.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).mul
    ((expScale y p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  apply h.congr (fun s ↦ ?_)
  dsimp [Function.comp_def, continuedIntegrand, p]
  ring

theorem residue_continuedIntegrand_translated (hRH : RH4) {a u : ℝ} (ha : 10 ≤ a)
    (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) (ρ : StripZero) :
    residue (continuedIntegrand a u y) (ρ.val-u) = translatedResidue a u y ρ :=
  residue_eq_of_tendsto (translated_coefficient hRH ha hu y ρ)

private lemma order_ge_neg_one {f : ℂ → ℂ} {p c : ℂ} (hm : MeromorphicAt f p)
    (ht : Tendsto (fun s ↦ (s-p)*f s) (𝓝[≠] p) (𝓝 c)) : (-1 : ℤ) ≤ meromorphicOrderAt f p := by
  have hsub : MeromorphicAt (fun s : ℂ ↦ s-p) p := (analyticAt_id.sub analyticAt_const).meromorphicAt
  have h := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hsub.mul hm)).mp ⟨c, ht⟩
  rw [meromorphicOrderAt_mul hsub hm, meromorphicOrderAt_id_sub_const] at h
  cases he : meromorphicOrderAt f p with
  | top => exact le_top
  | coe k =>
    rw [he, ← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at h
    exact WithTop.coe_le_coe.mpr (by omega)

private lemma order_at_mellin_pole {a u : ℝ} (ha : 0 < a) (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    (-1 : ℤ) ≤ meromorphicOrderAt (continuedIntegrand a u y) 0 := by
  have hn : chi4.LFunction ((0 : ℂ)+u) ≠ 0 := by
    rw [zero_add]
    rcases hu.1.eq_or_lt with h | h
    · subst u; simp [beta_at_zero]
    · exact Complex.ne_zero_of_re_pos (beta_re_pos_of_real_pos h)
  have hp : -a < (0:ℂ).re := by simpa using neg_lt_zero.mpr ha
  have h := (((betaShift_analytic hn).mul (gammaNumerator_analytic ha hp)).mul
    (expScale y 0)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)
  apply order_ge_neg_one (continued_mero ha u y hp) (h.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := hz
  dsimp [continuedIntegrand, continuedSymbol]
  field_simp [hz']; ring

private def translateZero (u : ℝ) : StripZero ↪ ℂ where
  toFun ρ := ρ.val-u
  inj' := fun _ _ h ↦ Subtype.ext (sub_left_inj.mp h)

theorem effectiveContour_rectangle (hRH : RH4) {a u T : ℝ} (ha : 10 ≤ a)
    (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) (hT : 0 < T)
    (havoid : ∀ ρ : StripZero, ρ.val.im ≠ -T ∧ ρ.val.im ≠ T) :
    RectangleIntegral' (continuedIntegrand a u y) (vertical (-u-1/2) (-T)) (vertical 2 T) =
      -logDeriv chi4.LFunction (u:ℂ) + ∑ ρ ∈ stripZerosIn (-T) T, translatedResidue a u y ρ := by
  classical
  let l := -u-1/2
  let R := Rectangle (vertical l (-T)) (vertical 2 T)
  let f := continuedIntegrand a u y
  let P : Set ℂ := {s | meromorphicOrderAt f s < 0}
  let S := (stripZerosIn (-T) T).map (translateZero u)
  let K := insert (0:ℂ) S
  have hl : l < 0 := by dsimp only [l]; linarith [hu.1]
  have hl' : l ≤ 2 := by linarith
  have ht : -T ≤ T := by linarith
  have hmem {s : ℂ} : s ∈ R ↔ s.re ∈ Icc l 2 ∧ s.im ∈ Icc (-T) T := by
    simp only [R, Rectangle, vertical_re, vertical_im, uIcc_of_le hl', uIcc_of_le ht, mem_reProdIm]
  have hγ {s : ℂ} (hs : s ∈ R) : -a < s.re := by
    have := (hmem.mp hs).1.1; dsimp only [l] at this; linarith [hu.2]
  have hβ {s : ℂ} (hs : s ∈ R) : -1 < (s+u).re := by
    have := (hmem.mp hs).1.1; dsimp only [l] at this; simp; linarith
  have hmero {s : ℂ} (hs : s ∈ R) : MeromorphicAt f s := continued_mero (by linarith) u y (hγ hs)
  have candidates {s : ℂ} (hs : s ∈ R) (hp : s ∈ P) : s ∈ K := by
    by_cases h : s = 0
    · exact Finset.mem_insert.mpr (.inl h)
    · have hz : chi4.LFunction (s+u) = 0 := by
        by_contra hn
        exact (show meromorphicOrderAt f s < 0 from hp).not_ge
          (continued_analytic (by linarith) y (hγ hs) h hn).meromorphicOrderAt_nonneg
      obtain ⟨ρ, he⟩ := stripZero_of_beta_zero (hβ hs) hz
      have hp' : ρ.val - (u:ℂ) = s := by rw [← he, add_sub_cancel_right]
      have hρ : ρ ∈ stripZerosIn (-T) T := mem_stripZerosIn.mpr (by rw [← he]; simpa using (hmem.mp hs).2)
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨ρ, hρ, hp'⟩)
  have inside {s : ℂ} (hs : s ∈ K) : s ∈ R := by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · apply hmem.mpr; simp only [zero_re, zero_im, mem_Icc]; exact ⟨⟨hl.le, by norm_num⟩, ⟨by linarith,hT.le⟩⟩
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp (show _ ∈ S from hs)
      apply hmem.mpr
      change (ρ.val-(u:ℂ)).re ∈ Icc l 2 ∧ (ρ.val-(u:ℂ)).im ∈ Icc (-T) T
      simp only [sub_re, ofReal_re, re_stripZero hRH, sub_im, ofReal_im, sub_zero]
      exact ⟨⟨by dsimp only [l]; linarith, by linarith [hu.1]⟩, mem_stripZerosIn.mp hρ⟩
  have simple : HasSimplePolesOn f R := by
    intro s hs
    by_cases hp : s ∈ P
    · rcases Finset.mem_insert.mp (candidates hs hp) with rfl | hz
      · exact order_at_mellin_pole (by linarith) hu y
      · obtain ⟨ρ, _, rfl⟩ := Finset.mem_map.mp (show _ ∈ S from hz)
        exact order_ge_neg_one (hmero hs) (translated_coefficient hRH ha hu y ρ)
    · exact (WithTop.coe_le_coe.mpr (by decide : (-1:ℤ) ≤ 0)).trans (le_of_not_gt hp)
  have border : Disjoint (RectangleBorder (vertical l (-T)) (vertical 2 T)) P := by
    apply Set.disjoint_left.mpr
    intro s hs hp
    have hk := candidates (rectangleBorder_subset_rectangle _ _ hs) hp
    have sides : s.im = -T ∨ s.re = 2 ∨ s.im = T ∨ s.re = l := by
      simp only [RectangleBorder, vertical_re, vertical_im, mem_union, mem_reProdIm, mem_singleton_iff] at hs
      rcases hs with (((h | h) | h) | h)
      · exact .inl h.2
      · exact .inr (.inr (.inr h.1))
      · exact .inr (.inr (.inl h.2))
      · exact .inr (.inl h.1)
    rcases Finset.mem_insert.mp hk with rfl | hz
    · simp only [zero_im, zero_re] at sides; rcases sides with h|h|h|h <;> linarith
    · obtain ⟨ρ, _, rfl⟩ := Finset.mem_map.mp (show _ ∈ S from hz)
      change (ρ.val-(u:ℂ)).im = -T ∨ (ρ.val-(u:ℂ)).re = 2 ∨ (ρ.val-(u:ℂ)).im = T ∨ (ρ.val-(u:ℂ)).re = l at sides
      simp only [sub_re, ofReal_re, re_stripZero hRH, sub_im, ofReal_im, sub_zero] at sides
      rcases sides with hb|hr|ht'|hl''
      · exact (havoid ρ).1 hb
      · linarith [hu.1]
      · exact (havoid ρ).2 ht'
      · dsimp only [l] at hl''; linarith
  have hsub : R ∩ P ⊆ (K : Set ℂ) := fun _ hs ↦ candidates hs.1 hs.2
  have hset : R ∩ P = (K : Set ℂ) ∩ P :=
    Set.Subset.antisymm (fun _ hs ↦ ⟨hsub hs,hs.2⟩) (fun _ hs ↦ ⟨inside hs.1,hs.2⟩)
  have he := RectangleIntegral'_eq_sumResiduesIn (f := f) (z := vertical l (-T)) (w := vertical 2 T)
    (by simpa using hl') (by simpa using ht) (fun _ hs ↦ hmero hs) border (K.finite_toSet.subset hsub) simple
  have extend := sumResiduesIn_inter_eq_of_set_eq (F := f) hset
    (fun _ hk hp ↦ residue_eq_zero_of_not_pole_of_meromorphicAt (hmero (inside hk)) (le_of_not_gt hp))
  have h0 : (0:ℂ) ∉ S := by
    intro h; obtain ⟨ρ, _, he⟩ := Finset.mem_map.mp h; exact translated_zero_ne hRH ρ u he
  change RectangleIntegral' f _ _ = _
  rw [he, extend, sumResiduesIn, Finset.tsum_subtype', Finset.sum_insert h0, Finset.sum_map]
  change residue (continuedIntegrand a u y) 0 + _ = _
  rw [residue_continuedIntegrand_zero a hu y]
  congr 1
  exact Finset.sum_congr rfl (fun ρ _ ↦ residue_continuedIntegrand_translated hRH ha hu y ρ)

end Fujii.EffectiveMangoldt

end

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology Interval
open GBLinnikMajorAnalyticGlobalRow (term)
namespace Fujii.EffectiveMangoldt

private lemma completion_nonzero_of_separation {w : ℂ} {η : ℝ} (hη : 0 < η)
    (hsep : ∀ ρ : StripZero, η ≤ ‖w-ρ.val‖) : betaCompletion w ≠ 0 := by
  intro h
  obtain ⟨ρ,rfl⟩ := (betaCompletion_zero_iff w).mp h
  exact hη.not_ge (by simpa using hsep ρ)

private lemma canonical_term_le {w z : ℂ} {η : ℝ} (hz : z ≠ 0) (hη : 0 < η)
    (hsep : η ≤ ‖w-z‖) : ‖term z w‖ ≤ (‖w‖^2 * (1/η) + ‖w‖) / ‖z‖^2 := by
  have hd : w-z ≠ 0 := norm_pos_iff.mp (hη.trans_le hsep)
  have he : term z w = (w^2/(w-z)-w)/z^2 := by
    unfold term
    field_simp [hz, hd]
    ring
  rw [he, norm_div, norm_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (norm_sub_le ..).trans
  rw [norm_div, norm_pow, div_eq_mul_one_div]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hη hsep) (sq_nonneg _)) _

private lemma completion_estimate (hRH : RH4) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ {w : ℂ} {η : ℝ}, 0 < η → (∀ ρ : StripZero, η ≤ ‖w-ρ.val‖) →
    ‖logDeriv betaCompletion w‖ ≤ B + (‖w‖^2*(1/η)+‖w‖)*betaZeroMass := by
  obtain ⟨b,hb⟩ := betaCompletion_canonicalLogDeriv
  refine ⟨‖b‖, norm_nonneg _, fun {w η} hη hsep ↦ ?_⟩
  obtain ⟨hs,he⟩ := hb w (completion_nonzero_of_separation hη hsep)
  let k := ‖w‖^2*(1/η)+‖w‖
  have point (ρ : StripZero) : ‖(zeroMultiplicity ρ : ℂ) * term ρ.val w‖ ≤
      k * ((zeroMultiplicity ρ : ℝ)/(1/4 + ρ.val.im^2)) := by
    have hz : ρ.val ≠ 0 := fun h ↦ by have := ρ.property.1; simp [h] at this
    have hd : ‖ρ.val‖^2 = 1/4 + ρ.val.im^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, re_stripZero hRH]; ring
    rw [norm_mul, Complex.norm_natCast]
    calc _ ≤ (zeroMultiplicity ρ : ℝ) * (k/‖ρ.val‖^2) :=
             mul_le_mul_of_nonneg_left (canonical_term_le hz hη (hsep ρ)) (Nat.cast_nonneg _)
         _ = _ := by rw [hd]; ring
  rw [he]
  apply (norm_add_le ..).trans
  apply add_le_add_right
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  have h := hs.norm.tsum_le_tsum point ((betaZeroMass_hasSum_completed hRH).summable.mul_left k)
  simpa only [tsum_mul_left, betaZeroMass, k] using h

private lemma beta_decompose {w : ℂ} (hw : -1 < w.re) (hn : betaCompletion w ≠ 0) :
    logDeriv chi4.LFunction w = logDeriv betaCompletion w - Complex.log 4 / 2 -
      (-Complex.log (Real.pi:ℂ) + digamma ((w+1)/2)) / 2 := by
  have odd : chi4.Odd := by
    change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
    rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from by decide]; norm_num
  have hc : chi4.completedLFunction w ≠ 0 := fun h ↦ hn (by
    change (4:ℂ)^(w/2)*chi4.completedLFunction w = 0; rw [h,mul_zero])
  have hgR : Gammaℝ (w+1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hg : chi4.gammaFactor w ≠ 0 := by rwa [odd.gammaFactor_def]
  have hd := (differentiable_Gammaℝ_inv (w+1)).inv (inv_ne_zero hgR)
  change DifferentiableAt ℂ (fun s : ℂ ↦ ((Gammaℝ s)⁻¹)⁻¹) (w+1) at hd
  have hdg : DifferentiableAt ℂ chi4.gammaFactor w := by
    rw [funext odd.gammaFactor_def]
    exact (show DifferentiableAt ℂ Gammaℝ (w+1) by simpa only [inv_inv] using hd).comp w
      (differentiableAt_id.add_const 1)
  have hdc := DirichletCharacter.differentiable_completedLFunction chi4_ne_one w
  have hpow := ((hasDerivAt_id w).div_const (2:ℂ)).const_cpow (Or.inl (by norm_num : (4:ℂ) ≠ 0))
  simp only [id_eq] at hpow
  have hpn : (4:ℂ)^(w/2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have hp : logDeriv (fun z : ℂ ↦ (4:ℂ)^(z/2)) w = Complex.log 4 / 2 := by
    rw [logDeriv_apply, hpow.deriv]
    exact (div_eq_iff hpn).mpr (by ring)
  have hcomp : logDeriv betaCompletion w = Complex.log 4/2 + logDeriv chi4.completedLFunction w := by
    change logDeriv (fun z : ℂ ↦ (4:ℂ)^(z/2)*chi4.completedLFunction z) w = _
    rw [logDeriv_fun_mul w hpn hc hpow.differentiableAt hdc, hp]
  have hfun : chi4.LFunction = fun z ↦ chi4.completedLFunction z / chi4.gammaFactor z :=
    funext fun z ↦ chi4.LFunction_eq_completed_div_gammaFactor z (.inr (by decide))
  rw [hfun, logDeriv_fun_div w hc hg hdc hdg, hcomp,
    GBLinnikWeilRightDecomp.logDeriv_gammaFactor_eq_digamma hg, ite_eq_right odd.not_even]
  ring

private lemma digamma_estimate {w : ℂ} (hw : -1/2 ≤ w.re) :
    ‖digamma ((w+1)/2)‖ ≤ |Real.eulerMascheroniConstant| + ‖w‖ + 5 := by
  let z : ℂ := (w+1)/2
  have hz : 1/4 ≤ z.re := by simp [z]; linarith
  have hinv : ‖z⁻¹‖ ≤ 4 := by
    have hp := hz.trans (Complex.re_le_norm z)
    rw [norm_inv, inv_eq_one_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖z‖)).mpr (by linarith)
  have hd := norm_digamma_le_euler_add (z := z+1) (by simp; linarith)
  rw [add_sub_cancel_right] at hd
  have hrec := Complex.digamma_apply_add_one z (fun n e ↦ by
    have h := congrArg Complex.re e; simp only [neg_re,natCast_re] at h
    linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hz' : ‖z‖ ≤ (‖w‖+1)/2 := by
    simp only [z,norm_div,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ((norm_add_le ..).trans_eq (by rw [norm_one])) (by norm_num)
  calc ‖digamma z‖ = ‖digamma (z+1) - z⁻¹‖ := by rw [hrec,add_sub_cancel_right]
       _ ≤ ‖digamma (z+1)‖ + ‖z⁻¹‖ := norm_sub_le ..
       _ ≤ _ := by linarith only [hd, hinv, hz', le_abs_self Real.eulerMascheroniConstant]

private def archConstant := ‖Complex.log 4‖ + ‖Complex.log (Real.pi:ℂ)‖ +
  |Real.eulerMascheroniConstant| + 5

private lemma beta_norm_estimate {w : ℂ} (hw : -1/2 ≤ w.re) (hn : betaCompletion w ≠ 0) :
    ‖logDeriv chi4.LFunction w‖ ≤ ‖logDeriv betaCompletion w‖ + archConstant + ‖w‖ := by
  rw [beta_decompose (by linarith) hn]
  apply (norm_sub_le ..).trans
  have hleft := norm_sub_le (logDeriv betaCompletion w) (Complex.log 4 / 2)
  have hright := norm_add_le (-Complex.log (Real.pi:ℂ)) (digamma ((w+1)/2))
  simp only [norm_div, Complex.norm_ofNat, norm_neg] at hleft hright ⊢
  dsimp only [archConstant]
  linarith only [hleft,hright,digamma_estimate hw,norm_nonneg (Complex.log 4),
    norm_nonneg (Complex.log (Real.pi:ℂ)), abs_nonneg Real.eulerMascheroniConstant, norm_nonneg w]

theorem effectiveContour_beta_bound (hRH : RH4) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ t η : ℝ}, σ ∈ Icc (-(1/2:ℝ)) 4 → 0 < η →
      1/η ≤ D*(1+|t|) → (∀ ρ : StripZero, η ≤ ‖vertical σ t-ρ.val‖) →
      ‖logDeriv chi4.LFunction (vertical σ t)‖ ≤ C*(1+|t|)^3 := by
  obtain ⟨B,hB,hb⟩ := completion_estimate hRH
  have hm : 0 ≤ betaZeroMass := tsum_nonneg (fun _ ↦ by positivity)
  have hA : 0 ≤ archConstant := by unfold archConstant; positivity
  refine ⟨B+(16*D+4)*betaZeroMass+archConstant+4, by positivity,
    fun {σ t η} hσ hη hg hs ↦ ?_⟩
  let R : ℝ := 1+|t|
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg t]
  have hRpos : 0 ≤ R := zero_le_one.trans hR
  have hR₃ : R ≤ R^3 := by simpa only [pow_one] using pow_le_pow_right₀ hR (by decide : 1 ≤ 3)
  have hw : ‖vertical σ t‖ ≤ 4*R := by
    have hs' : |σ| ≤ 4 := abs_le.mpr ⟨by linarith [hσ.1],hσ.2⟩
    have h := Complex.norm_le_abs_re_add_abs_im (vertical σ t)
    rw [vertical_re,vertical_im] at h
    dsimp [R]; linarith only [h,hs',abs_nonneg t]
  have hk : ‖vertical σ t‖^2*(1/η)+‖vertical σ t‖ ≤ (16*D+4)*R^3 := by
    have hp := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw 2) hg (by positivity) (sq_nonneg (4*R))
    calc _ ≤ (4*R)^2*(D*R)+4*R^3 := add_le_add hp (hw.trans (by gcongr))
         _ = _ := by ring
  apply (beta_norm_estimate (by rw [vertical_re]; linarith [hσ.1]) (completion_nonzero_of_separation hη hs)).trans
  have hc := (hb hη hs).trans (add_le_add_right (mul_le_mul_of_nonneg_right hk hm) B)
  have hOne := one_le_pow₀ (n := 3) hR
  have hB' := le_mul_of_one_le_right hB hOne
  have hA' := le_mul_of_one_le_right hA hOne
  have hw' := hw.trans (mul_le_mul_of_nonneg_left hR₃ (by norm_num : (0:ℝ) ≤ 4))
  change _ ≤ (B+(16*D+4)*betaZeroMass+archConstant+4)*R^3
  linarith only [hc,hB',hA',hw']

end Fujii.EffectiveMangoldt

end

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology Interval
namespace Fujii.EffectiveMangoldt

private def horizontalGap (t : ℝ) := 1 / (4*betaLogCountConstant*Real.log (2+|t|))

private lemma horizontalGap_pos (t : ℝ) : 0 < horizontalGap t := by
  unfold horizontalGap
  positivity [betaLogCountConstant_pos,Real.log_pos (show 1 < 2+|t| by linarith [abs_nonneg t])]

private lemma inverse_horizontalGap_le (t : ℝ) : 1/horizontalGap t ≤ (8*betaLogCountConstant)*(1+|t|) := by
  simp only [horizontalGap,one_div_one_div]
  have h := (Real.log_le_self (by positivity : 0 ≤ 2+|t|)).trans
    (show 2+|t| ≤ 2*(1+|t|) by linarith [abs_nonneg t])
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 4*betaLogCountConstant by positivity [betaLogCountConstant_pos])]

private lemma horizontal_symbol_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Icc (10:ℝ) 45,
    ∀ σ ∈ Icc (-(5/2:ℝ)) 2, ∀ t : ℝ, 1/4 ≤ |t| →
    ‖continuedSymbol a (vertical σ t)‖ ≤ B / (1+|t|)^5 := by
  obtain ⟨M,hM,hm⟩ := mellinSymbol_polyBound_box (a₀:=10) (a₁:=45) (r₀:=1) (r₁:=1) (l:=7) (b:=47)
    (by norm_num) one_pos (by norm_num) 5
  refine ⟨180*M, by positivity, fun a ha σ hσ t ht ↦ ?_⟩
  have ha₀ : 0 < a := by linarith [ha.1]
  have haN : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
  have hs : σ+a ∈ Icc (7:ℝ) 47 := ⟨by linarith [hσ.1,ha.1], by linarith [hσ.2,ha.2]⟩
  have harg : (vertical σ t + (a:ℂ))/(a:ℂ) = 1 + vertical σ t/(a:ℂ) := by rw [add_div,div_self haN,add_comm]
  have hpos : 0 < (vertical σ t + (a:ℂ)).re := by rw [vertical_add_real,vertical_re]; linarith [hs.1]
  have he : continuedSymbol a (vertical σ t) = (a:ℂ) * mellinSymbol a 1 (vertical (σ+a) t) / vertical σ t := by
    rw [← vertical_add_real σ t a, mellinSymbol_one ha₀ hpos, harg, continuedSymbol,
      ← mul_div_assoc, mul_div_cancel_left₀ _ haN]
  have denom : 1/4 ≤ ‖vertical σ t‖ := ht.trans (by simpa using Complex.abs_im_le_norm (vertical σ t))
  rw [he,norm_div,norm_mul,Complex.norm_of_nonneg ha₀.le]
  have hmul := mul_le_mul ha.2 (hm a ha 1 ⟨le_rfl,le_rfl⟩ _ hs t) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 45)
  calc _ ≤ (45*(M/(1+|t|)^5))/(1/4) := div_le_div₀ (by positivity) hmul (by norm_num) denom
       _ = _ := by ring

theorem effectiveContour_horizontal_limits (hRH : RH4) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ (∀ n, 0 < T n) ∧
      (∀ n (ρ : StripZero), ρ.val.im ≠ -T n ∧ ρ.val.im ≠ T n) ∧
      ∀ {a u y : ℝ}, a ∈ Icc (10:ℝ) 45 → u ∈ Icc (0:ℝ) 2 → 0 ≤ y →
        Tendsto (fun n ↦ HIntegral (continuedIntegrand a u y) (-u-1/2) 2 (T n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ HIntegral (continuedIntegrand a u y) (-u-1/2) 2 (-T n)) atTop (𝓝 0) := by
  obtain ⟨T,_,hT,hsep⟩ := exists_beta_avoiding_truncations hRH
  have hquarters (n : ℕ) : 1/4 ≤ T n := by linarith only [(hsep n).1.1,Nat.cast_nonneg (α:=ℝ) n]
  have hpos (n : ℕ) : 0 < T n := lt_of_lt_of_le (by norm_num) (hquarters n)
  have avoid (n : ℕ) (ρ : StripZero) : ρ.val.im ≠ -T n ∧ ρ.val.im ≠ T n := by
    have h (he : ρ.val.im = T n ∨ ρ.val.im = -T n) : False := by
      have hh := (hsep n).2 ρ.val he ρ 0
      exact (horizontalGap_pos (T n)).not_ge (by simpa only [horizontalGap,ofReal_zero,sub_zero,sub_self,norm_zero] using hh)
    exact ⟨fun e ↦ h (.inr e), fun e ↦ h (.inl e)⟩
  refine ⟨T,hT,hpos,avoid,fun {a u y} ha hu hy ↦ ?_⟩
  obtain ⟨C,hC,hβ⟩ := effectiveContour_beta_bound hRH (show 0 ≤ 8*betaLogCountConstant by positivity [betaLogCountConstant_pos])
  obtain ⟨B,hB,hM⟩ := horizontal_symbol_bound
  let l := -u-1/2
  let A := C*B*Real.exp (2*y)
  have hl : l ≤ 2 := by dsimp only [l]; linarith [hu.1]
  have bound (n : ℕ) (t : ℝ) (he : t = T n ∨ t = -T n) :
      ‖HIntegral (continuedIntegrand a u y) l 2 t‖ ≤ A*(1+T n)^(-(2:ℝ))*|2-l| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro σ hσ
    have hσ' : l ≤ σ ∧ σ ≤ 2 := by simpa only [uIcc_of_le hl,mem_Icc] using uIoc_subset_uIcc hσ
    have habs : |t| = T n := he.elim (fun h ↦ by rw [h, abs_of_pos (hpos n)])
      (fun h ↦ by rw [h,abs_neg,abs_of_pos (hpos n)])
    have hβ' := hβ (σ:=σ+u) (t:=t) (η:=horizontalGap t)
      ⟨by dsimp only [l] at hσ'; linarith [hσ'.1],by linarith [hσ'.2,hu.2]⟩
      (horizontalGap_pos t) (inverse_horizontalGap_le t) (fun ρ ↦ by
        simpa only [horizontalGap,habs,abs_of_pos (hpos n),ofReal_zero,sub_zero] using
          (hsep n).2 (vertical (σ+u) t) (by simpa only [vertical_im] using he) ρ 0)
    have hm := hM a ha σ ⟨by dsimp only [l] at hσ'; linarith [hσ'.1,hu.2],hσ'.2⟩ t (habs ▸ hquarters n)
    have hp := mul_le_mul hβ' hm (norm_nonneg _) ((norm_nonneg _).trans hβ')
    have hE := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ'.2 hy)
    change ‖continuedIntegrand a u y (vertical σ t)‖ ≤ _
    have hn : ‖continuedIntegrand a u y (vertical σ t)‖ = ‖logDeriv chi4.LFunction (vertical (σ+u) t)‖ *
        ‖continuedSymbol a (vertical σ t)‖ * Real.exp (σ*y) := by simp [continuedIntegrand, Complex.norm_exp]
    rw [hn]
    apply (mul_le_mul hp hE (Real.exp_pos _).le (by positivity)).trans_eq
    rw [habs, Real.rpow_neg (by linarith [hpos n] : 0 ≤ 1+T n), Real.rpow_two]
    dsimp only [A]
    have hbase : 1 + T n ≠ 0 := by linarith [hpos n]
    field_simp [hbase]
  have hlim : Tendsto (fun n ↦ A*(1+T n)^(-(2:ℝ))*|2-l|) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (2:ℝ))).comp (tendsto_atTop_add_const_left atTop 1 hT)
    simpa only [Function.comp_def,mul_zero,zero_mul] using (h.const_mul A).mul_const |2-l|
  exact ⟨squeeze_zero_norm' (.of_forall fun n ↦ bound n _ (.inl rfl)) hlim,
    squeeze_zero_norm' (.of_forall fun n ↦ bound n _ (.inr rfl)) hlim⟩

set_option maxHeartbeats 1600000 in
private lemma rectangle_limit {f : ℂ → ℂ} {l b : ℝ} {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (ht : Tendsto (fun n ↦ HIntegral f l b (T n)) atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ HIntegral f l b (-T n)) atTop (𝓝 0))
    (hl : Integrable (fun t ↦ f (vertical l t))) (hr : Integrable (fun t ↦ f (vertical b t))) :
    Tendsto (fun n ↦ RectangleIntegral' f (vertical l (-T n)) (vertical b (T n))) atTop
      (𝓝 (VerticalIntegral' f b - VerticalIntegral' f l)) := by
  have hneg : Tendsto (fun n ↦ -T n) atTop atBot := tendsto_neg_atTop_atBot.comp hT
  have hv₁ := (intervalIntegral_tendsto_integral hl hneg hT).const_smul I
  have hv₂ := (intervalIntegral_tendsto_integral hr hneg hT).const_smul I
  have h := (((hb.sub ht).add hv₂).sub hv₁).const_smul (1/(2*(Real.pi:ℂ)*I))
  simp only [RectangleIntegral', RectangleIntegral, vertical_re, vertical_im, VIntegral,
    VerticalIntegral', VerticalIntegral, smul_sub]
  simpa only [vertical, sub_self, zero_add, smul_sub] using h

theorem effectiveContour_shift (hRH : RH4) {a y : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hy : 0 ≤ y) :
    ∀ u ∈ Icc (0:ℝ) 2, startingLine a y u =
      VerticalIntegral' (continuedIntegrand a u y) (-u-1/2) - logDeriv chi4.LFunction (u:ℂ) +
        ∑' ρ : StripZero, translatedResidue a u y ρ := by
  obtain ⟨T,hT,hpos,havoid,horiz⟩ := effectiveContour_horizontal_limits hRH
  intro u hu
  obtain ⟨ht,hb⟩ := horiz ⟨ha,ha'⟩ hu hy
  have ha₀ : 0 < a := by linarith
  have hfun : (fun t ↦ continuedIntegrand a u y (vertical 2 t)) =
      (fun t ↦ shiftedIntegrand a 1 u y (vertical 2 t)) :=
    funext fun _ ↦ continuedIntegrand_eq_start ha₀ u y (by norm_num)
  have hr : Integrable (fun t ↦ continuedIntegrand a u y (vertical 2 t)) := by
    rw [hfun]
    exact shiftedLine_integrable hRH ha₀ one_pos ⟨by norm_num, le_rfl⟩ hu.1
      (by linarith only [le_abs_self (2+u-1/2),hu.1]) y
  have hs : VerticalIntegral' (continuedIntegrand a u y) 2 = startingLine a y u := by
    simp only [startingLine,verticalIntegral_normalized]
    exact congrArg (fun f : ℝ → ℂ ↦ (1/(2*Real.pi):ℝ) • ∫ t, f t) hfun
  have hrect := rectangle_limit hT ht hb (displacedLine_integrable ha ha' hu y) hr
  have he (n : ℕ) := effectiveContour_rectangle hRH ha hu y (hpos n) (havoid n)
  simp_rw [he] at hrect
  have hsum : Tendsto (fun n ↦ ∑ ρ ∈ stripZerosIn (-T n) (T n), translatedResidue a u y ρ) atTop
      (𝓝 (∑' ρ, translatedResidue a u y ρ)) :=
    (translatedResidue_absSummable hRH ha hu y).of_norm.hasSum.comp
      (tendsto_stripZerosIn (tendsto_neg_atTop_atBot.comp hT) hT)
  have h := tendsto_nhds_unique hrect (tendsto_const_nhds.add hsum)
  rw [hs] at h
  linear_combination h

end Fujii.EffectiveMangoldt

end
