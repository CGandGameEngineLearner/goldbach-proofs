import Mathlib
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.C3Calc

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-- Convex hull of `closedBall z d` and `closedBall z_far r_far`. -/
def hullSet (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far : ℝ) : Set ℂ :=
  {x : ℂ | ∃ a ∈ Metric.closedBall z d, ∃ b ∈ Metric.closedBall z_far r_far,
    ∃ t ∈ Set.Icc (0 : ℝ) 1, x = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b}

lemma isCompact_hullSet (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far : ℝ) :
    IsCompact (hullSet z d z_far r_far) := by
  let f : (ℂ × ℂ × ℝ) → ℂ := fun q => ((1 - q.2.2 : ℝ) : ℂ) * q.1 + (q.2.2 : ℂ) * q.2.1
  have hf : Continuous f := by
    dsimp [f]
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_snd.comp continuous_snd))).mul continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul (continuous_fst.comp continuous_snd))
  have hcomp : IsCompact (Metric.closedBall z d ×ˢ (Metric.closedBall z_far r_far ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_closedBall z d).prod ((isCompact_closedBall z_far r_far).prod isCompact_Icc)
  have heq : hullSet z d z_far r_far = f '' (Metric.closedBall z d ×ˢ (Metric.closedBall z_far r_far ×ˢ Set.Icc (0 : ℝ) 1)) := by
    ext x; simp only [hullSet, Set.mem_image, Set.mem_prod, Prod.exists, f]
    constructor
    · rintro ⟨a, ha, b, hb, t, ht, rfl⟩; exact ⟨a, b, t, ⟨ha, hb, ht⟩, rfl⟩
    · rintro ⟨a, b, t, ⟨ha, hb, ht⟩, rfl⟩; exact ⟨a, ha, b, hb, t, ht, rfl⟩
  rw [heq]; exact hcomp.image hf

lemma closedBall_subset_hullSet {z : ℂ} {d : ℝ} (z_far : ℂ) {r_far : ℝ} (hr : 0 ≤ r_far) :
    Metric.closedBall z d ⊆ hullSet z d z_far r_far := fun x hx =>
  ⟨x, hx, z_far, Metric.mem_closedBall_self hr, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

lemma farBall_subset_hullSet {z : ℂ} {d : ℝ} (hd : 0 ≤ d) (z_far : ℂ) (r_far : ℝ) :
    Metric.closedBall z_far r_far ⊆ hullSet z d z_far r_far := fun x hx =>
  ⟨z, Metric.mem_closedBall_self hd, x, hx, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩

/-- Split parameter `t_* = d / (130 * r_far)`. -/
noncomputable def tSplit (d r_far : ℝ) : ℝ := d / (130 * r_far)

/-- Low-`t` Bogovskii component integrands on `[0, t_*] × closedBall z_far r_far`. -/
noncomputable def wLoKer1 (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far : ℝ) (x : ℂ) (p : ℝ × ℂ) : ℝ :=
  (x.re - p.2.re) / (1 - p.1) ^ 3 * pDens z d ((x - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ)) * xiDens z_far r_far p.2

noncomputable def wLoKer2 (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far : ℝ) (x : ℂ) (p : ℝ × ℂ) : ℝ :=
  (x.im - p.2.im) / (1 - p.1) ^ 3 * pDens z d ((x - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ)) * xiDens z_far r_far p.2

/-- High-`t` Bogovskii component integrands on `[t_*, 1] × closedBall z d`. -/
noncomputable def wHiKer1 (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far : ℝ) (x : ℂ) (p : ℝ × ℂ) : ℝ :=
  (x.re - p.2.re) / p.1 ^ 3 * xiDens z_far r_far ((x - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ)) * pDens z d p.2

noncomputable def wHiKer2 (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far : ℝ) (x : ℂ) (p : ℝ × ℂ) : ℝ :=
  (x.im - p.2.im) / p.1 ^ 3 * xiDens z_far r_far ((x - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ)) * pDens z d p.2

/-- Low-`t` and high-`t` Bogovskii fields. -/
noncomputable def wLo1 (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far h m : ℝ) (x : ℂ) : ℝ :=
  (2 * Real.pi * m / h) * ∫ p in Set.Icc (0 : ℝ) (tSplit d r_far) ×ˢ Metric.closedBall z_far r_far,
    wLoKer1 z d z_far r_far x p

noncomputable def wLo2 (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far h m : ℝ) (x : ℂ) : ℝ :=
  (2 * Real.pi * m / h) * ∫ p in Set.Icc (0 : ℝ) (tSplit d r_far) ×ˢ Metric.closedBall z_far r_far,
    wLoKer2 z d z_far r_far x p

noncomputable def wHi1 (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far h m : ℝ) (x : ℂ) : ℝ :=
  -(2 * Real.pi * m / h) * ∫ p in Set.Icc (tSplit d r_far) 1 ×ˢ Metric.closedBall z d,
    wHiKer1 z d z_far r_far x p

noncomputable def wHi2 (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far h m : ℝ) (x : ℂ) : ℝ :=
  -(2 * Real.pi * m / h) * ∫ p in Set.Icc (tSplit d r_far) 1 ×ˢ Metric.closedBall z d,
    wHiKer2 z d z_far r_far x p

/-- Raw Bogovskii vector field `W0 = (w01, w02)`. -/
noncomputable def w01 (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far h m : ℝ) (x : ℂ) : ℝ :=
  wLo1 z d z_far r_far h m x + wHi1 z d z_far r_far h m x

noncomputable def w02 (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far h m : ℝ) (x : ℂ) : ℝ :=
  wLo2 z d z_far r_far h m x + wHi2 z d z_far r_far h m x

private lemma contDiffOn_wLoKer (z : ℂ) (d : ℝ) (z_far : ℂ) (r_far : ℝ) :
    ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => wLoKer1 z d z_far r_far q.1 q.2)
      (Set.univ ×ˢ (Set.Ioo (-1 / 4 : ℝ) (3 / 4) ×ˢ Set.univ)) ∧
    ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => wLoKer2 z d z_far r_far q.1 q.2)
      (Set.univ ×ˢ (Set.Ioo (-1 / 4 : ℝ) (3 / 4) ×ˢ Set.univ)) := by
  let U : Set (ℂ × (ℝ × ℂ)) := Set.univ ×ˢ (Set.Ioo (-1 / 4 : ℝ) (3 / 4) ×ˢ Set.univ)
  have hne : ∀ q ∈ U, (1 - q.2.1 : ℝ) ≠ 0 := fun q hq => by linarith only [hq.2.1.2]
  have hne_c : ∀ q ∈ U, ((1 - q.2.1 : ℝ) : ℂ) ≠ 0 := fun q hq => Complex.ofReal_ne_zero.mpr (hne q hq)
  have h1mt : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => 1 - q.2.1) U :=
    contDiffOn_const.sub (contDiff_fst.comp contDiff_snd).contDiffOn
  have harg : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) =>
      (q.1 - (q.2.1 : ℂ) * q.2.2) / ((1 - q.2.1 : ℝ) : ℂ)) U := by
    have hnum : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => q.1 - (q.2.1 : ℂ) * q.2.2) U :=
      (contDiff_fst.sub ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_snd.comp contDiff_snd))).contDiffOn
    have hinv : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => (((1 - q.2.1 : ℝ)⁻¹ : ℝ) : ℂ)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (h1mt.inv hne)
    exact (hnum.mul hinv).congr fun q _ => by rw [div_eq_mul_inv, Complex.ofReal_inv]
  have hp : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) =>
      pDens z d ((q.1 - (q.2.1 : ℂ) * q.2.2) / ((1 - q.2.1 : ℝ) : ℂ))) U :=
    (contDiff_pDens z d).comp_contDiffOn harg
  have hxi : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => xiDens z_far r_far q.2.2) U :=
    ((contDiff_xiDens z_far r_far).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hre : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => q.1.re - q.2.2.re) U :=
    ((Complex.reCLM.contDiff.comp contDiff_fst).sub
      (Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have him : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => q.1.im - q.2.2.im) U :=
    ((Complex.imCLM.contDiff.comp contDiff_fst).sub
      (Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  exact ⟨((hre.div (h1mt.pow 3) fun q hq => pow_ne_zero 3 (hne q hq)).mul hp).mul hxi,
         ((him.div (h1mt.pow 3) fun q hq => pow_ne_zero 3 (hne q hq)).mul hp).mul hxi⟩

private lemma contDiffOn_wHiKer (z : ℂ) {d : ℝ} (z_far : ℂ) {r_far : ℝ} (hd : 0 < d) (hr : 0 < r_far) :
    ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => wHiKer1 z d z_far r_far q.1 q.2)
      (Set.univ ×ˢ (Set.Ioo (tSplit d r_far / 2) 2 ×ˢ Set.univ)) ∧
    ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => wHiKer2 z d z_far r_far q.1 q.2)
      (Set.univ ×ˢ (Set.Ioo (tSplit d r_far / 2) 2 ×ˢ Set.univ)) := by
  let U : Set (ℂ × (ℝ × ℂ)) := Set.univ ×ˢ (Set.Ioo (tSplit d r_far / 2) 2 ×ˢ Set.univ)
  have ht_pos : 0 < tSplit d r_far := by dsimp [tSplit]; positivity
  have hne : ∀ q ∈ U, q.2.1 ≠ 0 := fun q hq => by linarith only [hq.2.1.1, ht_pos]
  have ht : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => q.2.1) U :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have h1mt : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => 1 - q.2.1) U :=
    contDiffOn_const.sub ht
  have harg : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) =>
      (q.1 - ((1 - q.2.1 : ℝ) : ℂ) * q.2.2) / (q.2.1 : ℂ)) U := by
    have hnum : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => q.1 - ((1 - q.2.1 : ℝ) : ℂ) * q.2.2) U :=
      contDiffOn_fst.sub ((Complex.ofRealCLM.contDiff.comp_contDiffOn h1mt).mul
        (contDiff_snd.comp contDiff_snd).contDiffOn)
    have hinv : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => ((q.2.1⁻¹ : ℝ) : ℂ)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (ht.inv hne)
    exact (hnum.mul hinv).congr fun q _ => by rw [div_eq_mul_inv, Complex.ofReal_inv]
  have hxi : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) =>
      xiDens z_far r_far ((q.1 - ((1 - q.2.1 : ℝ) : ℂ) * q.2.2) / (q.2.1 : ℂ))) U :=
    (contDiff_xiDens z_far r_far).comp_contDiffOn harg
  have hp : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => pDens z d q.2.2) U :=
    ((contDiff_pDens z d).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hre : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => q.1.re - q.2.2.re) U :=
    ((Complex.reCLM.contDiff.comp contDiff_fst).sub
      (Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have him : ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => q.1.im - q.2.2.im) U :=
    ((Complex.imCLM.contDiff.comp contDiff_fst).sub
      (Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  exact ⟨((hre.div (ht.pow 3) fun q hq => pow_ne_zero 3 (hne q hq)).mul hxi).mul hp,
         ((him.div (ht.pow 3) fun q hq => pow_ne_zero 3 (hne q hq)).mul hxi).mul hp⟩

lemma contDiff_w0 {z z_far : ℂ} {d r_far h m : ℝ} (hd : 0 < d) (hr : 0 < r_far) (hdr : d ≤ r_far / 8) :
    ContDiff ℝ smTop (wLo1 z d z_far r_far h m) ∧ ContDiff ℝ smTop (wLo2 z d z_far r_far h m) ∧
    ContDiff ℝ smTop (wHi1 z d z_far r_far h m) ∧ ContDiff ℝ smTop (wHi2 z d z_far r_far h m) ∧
    ContDiff ℝ smTop (w01 z d z_far r_far h m) ∧ ContDiff ℝ smTop (w02 z d z_far r_far h m) := by
  have ht_pos : 0 < tSplit d r_far := by dsimp [tSplit]; positivity
  have ht_le : tSplit d r_far ≤ 1 / 2 := by
    dsimp [tSplit]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 130 * r_far)]; linarith only [hdr, hr]
  have hKlo_c : IsCompact (Set.Icc (0 : ℝ) (tSplit d r_far) ×ˢ Metric.closedBall z_far r_far) :=
    isCompact_Icc.prod (isCompact_closedBall z_far r_far)
  have hKlo_m : MeasurableSet (Set.Icc (0 : ℝ) (tSplit d r_far) ×ˢ Metric.closedBall z_far r_far) :=
    measurableSet_Icc.prod measurableSet_closedBall
  have hKlo_fin : volume (Set.Icc (0 : ℝ) (tSplit d r_far) ×ˢ Metric.closedBall z_far r_far) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne (measure_closedBall_lt_top (μ := volume)).ne
  have hKlo_sub : Set.Icc (0 : ℝ) (tSplit d r_far) ×ˢ Metric.closedBall z_far r_far ⊆
      Set.Ioo (-1 / 4 : ℝ) (3 / 4) ×ˢ Set.univ := fun p hp =>
    ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2, ht_le]⟩, Set.mem_univ _⟩
  have hKhi_c : IsCompact (Set.Icc (tSplit d r_far) 1 ×ˢ Metric.closedBall z d) :=
    isCompact_Icc.prod (isCompact_closedBall z d)
  have hKhi_m : MeasurableSet (Set.Icc (tSplit d r_far) 1 ×ˢ Metric.closedBall z d) :=
    measurableSet_Icc.prod measurableSet_closedBall
  have hKhi_fin : volume (Set.Icc (tSplit d r_far) 1 ×ˢ Metric.closedBall z d) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne (measure_closedBall_lt_top (μ := volume)).ne
  have hKhi_sub : Set.Icc (tSplit d r_far) 1 ×ˢ Metric.closedBall z d ⊆
      Set.Ioo (tSplit d r_far / 2) 2 ×ˢ Set.univ := fun p hp =>
    ⟨⟨by linarith only [hp.1.1, ht_pos], by linarith only [hp.1.2]⟩, Set.mem_univ _⟩
  have hlo := contDiffOn_wLoKer z d z_far r_far
  have hhi := contDiffOn_wHiKer z z_far hd hr
  have h1 : ContDiff ℝ smTop (wLo1 z d z_far r_far h m) :=
    contDiff_const.mul (param_setIntegral_smooth hKlo_c hKlo_m hKlo_fin (isOpen_Ioo.prod isOpen_univ) hKlo_sub hlo.1).1
  have h2 : ContDiff ℝ smTop (wLo2 z d z_far r_far h m) :=
    contDiff_const.mul (param_setIntegral_smooth hKlo_c hKlo_m hKlo_fin (isOpen_Ioo.prod isOpen_univ) hKlo_sub hlo.2).1
  have h3 : ContDiff ℝ smTop (wHi1 z d z_far r_far h m) :=
    contDiff_const.mul (param_setIntegral_smooth hKhi_c hKhi_m hKhi_fin (isOpen_Ioo.prod isOpen_univ) hKhi_sub hhi.1).1
  have h4 : ContDiff ℝ smTop (wHi2 z d z_far r_far h m) :=
    contDiff_const.mul (param_setIntegral_smooth hKhi_c hKhi_m hKhi_fin (isOpen_Ioo.prod isOpen_univ) hKhi_sub hhi.2).1
  exact ⟨h1, h2, h3, h4, h1.add h3, h2.add h4⟩

/-- Support of `W0` is contained in `hullSet z d z_far r_far`. -/
lemma w0_zero_of_notMem_hull {z z_far : ℂ} {d r_far h m : ℝ} (hd : 0 < d) (hr : 0 < r_far)
    (hdr : d ≤ r_far / 8) {x : ℂ} (hx : x ∉ hullSet z d z_far r_far) :
    w01 z d z_far r_far h m x = 0 ∧ w02 z d z_far r_far h m x = 0 := by
  have ht_pos : 0 < tSplit d r_far := by dsimp [tSplit]; positivity
  have ht_le : tSplit d r_far ≤ 1 / 2 := by
    dsimp [tSplit]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 130 * r_far)]; linarith only [hdr, hr]
  have hlo0 : ∀ p ∈ Set.Icc (0 : ℝ) (tSplit d r_far) ×ˢ Metric.closedBall z_far r_far,
      pDens z d ((x - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ)) = 0 := fun p hp => by
    apply pDens_zero_of_ge hd
    by_contra hlt; push Not at hlt
    have h1mt : (1 - p.1 : ℝ) ≠ 0 := by linarith only [hp.1.2, ht_le]
    have ha : (x - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ) ∈ Metric.closedBall z d := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le
    have hxeq : x = ((1 - p.1 : ℝ) : ℂ) * ((x - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ)) + (p.1 : ℂ) * p.2 := by
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h1mt)]; ring
    exact hx ⟨_, ha, p.2, hp.2, p.1, ⟨hp.1.1, hp.1.2.trans (by linarith only [ht_le])⟩, hxeq⟩
  have hhi0 : ∀ p ∈ Set.Icc (tSplit d r_far) 1 ×ˢ Metric.closedBall z d,
      xiDens z_far r_far ((x - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ)) = 0 := fun p hp => by
    apply xiDens_zero_of_ge hr
    by_contra hlt; push Not at hlt
    have htne : p.1 ≠ 0 := by linarith only [hp.1.1, ht_pos]
    have hb : (x - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ) ∈ Metric.closedBall z_far r_far := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le
    have hxeq : x = ((1 - p.1 : ℝ) : ℂ) * p.2 + (p.1 : ℂ) * ((x - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ)) := by
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr htne)]; ring
    exact hx ⟨p.2, hp.2, _, hb, p.1, ⟨ht_pos.le.trans hp.1.1, hp.1.2⟩, hxeq⟩
  have i1 : ∫ p in Set.Icc (0 : ℝ) (tSplit d r_far) ×ˢ Metric.closedBall z_far r_far, wLoKer1 z d z_far r_far x p = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun p hp => by dsimp [wLoKer1]; rw [hlo0 p hp]; ring
  have i2 : ∫ p in Set.Icc (0 : ℝ) (tSplit d r_far) ×ˢ Metric.closedBall z_far r_far, wLoKer2 z d z_far r_far x p = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun p hp => by dsimp [wLoKer2]; rw [hlo0 p hp]; ring
  have i3 : ∫ p in Set.Icc (tSplit d r_far) 1 ×ˢ Metric.closedBall z d, wHiKer1 z d z_far r_far x p = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun p hp => by dsimp [wHiKer1]; rw [hhi0 p hp]; ring
  have i4 : ∫ p in Set.Icc (tSplit d r_far) 1 ×ˢ Metric.closedBall z d, wHiKer2 z d z_far r_far x p = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun p hp => by dsimp [wHiKer2]; rw [hhi0 p hp]; ring
  simp [w01, w02, wLo1, wLo2, wHi1, wHi2, i1, i2, i3, i4]

/-- Exact divergence identity: `dx w01 x + dy w02 x = (2 π m / h) (xiDens z_far r_far x - pDens z d x)`. -/
lemma div_w0_eq {z z_far : ℂ} {d r_far h m : ℝ} (hd : 0 < d) (hr : 0 < r_far) (hdr : d ≤ r_far / 8) (x : ℂ) :
    dx (w01 z d z_far r_far h m) x + dy (w02 z d z_far r_far h m) x =
      (2 * Real.pi * m / h) * (xiDens z_far r_far x - pDens z d x) := by
  set t₀ := tSplit d r_far
  have ht_pos : 0 < t₀ := by dsimp [t₀, tSplit]; positivity
  have ht_le : t₀ ≤ 1 / 2 := by
    dsimp [t₀, tSplit]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 130 * r_far)]; linarith only [hdr, hr]
  have hKlo_c : IsCompact (Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far) :=
    isCompact_Icc.prod (isCompact_closedBall z_far r_far)
  have hKlo_m : MeasurableSet (Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far) :=
    measurableSet_Icc.prod measurableSet_closedBall
  have hKlo_fin : volume (Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne (measure_closedBall_lt_top (μ := volume)).ne
  have hKlo_sub : Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far ⊆ Set.Ioo (-1 / 4 : ℝ) (3 / 4) ×ˢ Set.univ :=
    fun p hp => ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2, ht_le]⟩, Set.mem_univ _⟩
  have hKhi_c : IsCompact (Set.Icc t₀ 1 ×ˢ Metric.closedBall z d) :=
    isCompact_Icc.prod (isCompact_closedBall z d)
  have hKhi_m : MeasurableSet (Set.Icc t₀ 1 ×ˢ Metric.closedBall z d) :=
    measurableSet_Icc.prod measurableSet_closedBall
  have hKhi_fin : volume (Set.Icc t₀ 1 ×ˢ Metric.closedBall z d) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne (measure_closedBall_lt_top (μ := volume)).ne
  have hKhi_sub : Set.Icc t₀ 1 ×ˢ Metric.closedBall z d ⊆ Set.Ioo (t₀ / 2) 2 ×ˢ Set.univ :=
    fun p hp => ⟨⟨by linarith only [hp.1.1, ht_pos], by linarith only [hp.1.2]⟩, Set.mem_univ _⟩
  have hlo_cd := contDiffOn_wLoKer z d z_far r_far
  have hhi_cd := contDiffOn_wHiKer z z_far hd hr
  have plo1 := param_setIntegral_smooth hKlo_c hKlo_m hKlo_fin (isOpen_Ioo.prod isOpen_univ) hKlo_sub hlo_cd.1
  have plo2 := param_setIntegral_smooth hKlo_c hKlo_m hKlo_fin (isOpen_Ioo.prod isOpen_univ) hKlo_sub hlo_cd.2
  have phi1 := param_setIntegral_smooth hKhi_c hKhi_m hKhi_fin (isOpen_Ioo.prod isOpen_univ) hKhi_sub hhi_cd.1
  have phi2 := param_setIntegral_smooth hKhi_c hKhi_m hKhi_fin (isOpen_Ioo.prod isOpen_univ) hKhi_sub hhi_cd.2
  -- Pointwise identity: `dx wLoKer1 + dy wLoKer2 = ∂_t [(1 - t)^{-2} p((x - t b)/(1 - t))] * ξ(b)`.
  have hpt_lo : ∀ p ∈ Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far,
      dx (fun u => wLoKer1 z d z_far r_far u p) x + dy (fun u => wLoKer2 z d z_far r_far u p) x =
      deriv (fun t : ℝ => (1 - t)⁻¹ ^ 2 * pDens z d ((x - (t : ℂ) * p.2) / ((1 - t : ℝ) : ℂ))) p.1 *
        xiDens z_far r_far p.2 := fun p hp => by
    have h1mt : 0 < 1 - p.1 := by linarith only [hp.1.2, ht_le]
    let u₀ : ℂ := (x - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ)
    have hdiv_eq : ∀ w : ℂ, (w - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ) =
        (1 - p.1)⁻¹ • w + (-(p.1 : ℂ) * p.2 / ((1 - p.1 : ℝ) : ℂ)) := fun w => by
      rw [Complex.real_smul, Complex.ofReal_inv]; field_simp [Complex.ofReal_ne_zero.mpr h1mt.ne']; ring
    have hgp : ContDiff ℝ smTop (fun w : ℂ => pDens z d ((w - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ))) := by
      simp_rw [hdiv_eq]; exact (contDiff_pDens z d).comp (((contDiff_const (c := (1 - p.1)⁻¹)).smul contDiff_id).add contDiff_const)
    have hdx_p : dx (fun w => pDens z d ((w - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ))) x =
        (1 - p.1)⁻¹ * dx (pDens z d) u₀ := by
      simp_rw [hdiv_eq]; rw [dx_affine_eq (contDiff_pDens z d)]; dsimp only [u₀]; rw [← hdiv_eq x]
    have hdy_p : dy (fun w => pDens z d ((w - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ))) x =
        (1 - p.1)⁻¹ * dy (pDens z d) u₀ := by
      simp_rw [hdiv_eq]; rw [dy_affine_eq (contDiff_pDens z d)]; dsimp only [u₀]; rw [← hdiv_eq x]
    have hre_cd : ContDiff ℝ smTop (fun u : ℂ => u.re - p.2.re) := Complex.reCLM.contDiff.sub contDiff_const
    have him_cd : ContDiff ℝ smTop (fun u : ℂ => u.im - p.2.im) := Complex.imCLM.contDiff.sub contDiff_const
    have h1 : dx (fun u => wLoKer1 z d z_far r_far u p) x =
        (pDens z d u₀ / (1 - p.1) ^ 3 + (x.re - p.2.re) / (1 - p.1) ^ 4 * dx (pDens z d) u₀) *
          xiDens z_far r_far p.2 := by
      have heq : (fun u => wLoKer1 z d z_far r_far u p) =
          fun u => (xiDens z_far r_far p.2 / (1 - p.1) ^ 3) * ((u.re - p.2.re) * pDens z d ((u - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ))) :=
        funext fun u => by dsimp [wLoKer1]; ring
      rw [heq, dx_const_mul_eq _ (hre_cd.mul hgp), dx_mul_eq hre_cd hgp]
      have hre1 : dx (fun u : ℂ => u.re - p.2.re) x = 1 := by
        have hd : HasDerivAt (fun s : ℝ => (x + (s : ℂ)).re - p.2.re) 1 0 := by
          have : (fun s : ℝ => (x + (s : ℂ)).re - p.2.re) = fun s => x.re - p.2.re + s := funext fun s => by simp; ring
          rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).const_add _
        exact hd.deriv
      dsimp only; rw [hre1, hdx_p]; dsimp [u₀]; field_simp [h1mt.ne']
    have h2 : dy (fun u => wLoKer2 z d z_far r_far u p) x =
        (pDens z d u₀ / (1 - p.1) ^ 3 + (x.im - p.2.im) / (1 - p.1) ^ 4 * dy (pDens z d) u₀) *
          xiDens z_far r_far p.2 := by
      have heq : (fun u => wLoKer2 z d z_far r_far u p) =
          fun u => (xiDens z_far r_far p.2 / (1 - p.1) ^ 3) * ((u.im - p.2.im) * pDens z d ((u - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ))) :=
        funext fun u => by dsimp [wLoKer2]; ring
      rw [heq, dy_const_mul_eq _ (him_cd.mul hgp), dy_mul_eq him_cd hgp]
      have him1 : dy (fun u : ℂ => u.im - p.2.im) x = 1 := by
        have hd : HasDerivAt (fun s : ℝ => (x + Complex.I * (s : ℂ)).im - p.2.im) 1 0 := by
          have : (fun s : ℝ => (x + Complex.I * (s : ℂ)).im - p.2.im) = fun s => x.im - p.2.im + s := funext fun s => by simp; ring
          rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).const_add _
        exact hd.deriv
      dsimp only; rw [him1, hdy_p]; dsimp [u₀]; field_simp [h1mt.ne']
    have hdt_inv : HasDerivAt (fun t : ℝ => (1 - t)⁻¹ ^ 2) (2 / (1 - p.1) ^ 3) p.1 := by
      have h1' : HasDerivAt (fun t : ℝ => 1 - t) (-1) p.1 := (hasDerivAt_id p.1).const_sub 1
      have h2' := (h1'.inv h1mt.ne').pow 2
      exact h2'.congr_deriv (by simp only [Pi.inv_apply, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; field_simp [h1mt.ne'])
    have hdt_u : HasDerivAt (fun t : ℝ => (x - (t : ℂ) * p.2) / ((1 - t : ℝ) : ℂ))
        ((x - p.2) / (((1 - p.1) ^ 2 : ℝ) : ℂ)) p.1 := by
      have hnum : HasDerivAt (fun t : ℝ => x - (t : ℂ) * p.2) (-p.2) p.1 := by
        have h := ((Complex.ofRealCLM.hasDerivAt (x := p.1)).mul_const p.2).const_sub x
        simpa using h
      have hden : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1 : ℂ) p.1 := by
        have heq : (fun t : ℝ => ((1 - t : ℝ) : ℂ)) = fun t : ℝ => (1 : ℂ) - (t : ℂ) := funext fun t => by push_cast; rfl
        rw [heq]; simpa using (Complex.ofRealCLM.hasDerivAt (x := p.1)).const_sub (1 : ℂ)
      exact (hnum.div hden (Complex.ofReal_ne_zero.mpr h1mt.ne')).congr_deriv (by push_cast; ring)
    have hdt_p : HasDerivAt (fun t : ℝ => pDens z d ((x - (t : ℂ) * p.2) / ((1 - t : ℝ) : ℂ)))
        ((x.re - p.2.re) / (1 - p.1) ^ 2 * dx (pDens z d) u₀ +
         (x.im - p.2.im) / (1 - p.1) ^ 2 * dy (pDens z d) u₀) p.1 := by
      have hcomp := ((contDiff_pDens z d).differentiable smTop_ne_zero u₀).hasFDerivAt.comp_hasDerivAt p.1 hdt_u
      refine hcomp.congr_deriv ?_
      rw [clm_complex_real_eq (fderiv ℝ (pDens z d) u₀)]
      have hre_v : ((x - p.2) / (((1 - p.1) ^ 2 : ℝ) : ℂ)).re = (x.re - p.2.re) / (1 - p.1) ^ 2 := by
        rw [Complex.div_ofReal_re, Complex.sub_re]
      have him_v : ((x - p.2) / (((1 - p.1) ^ 2 : ℝ) : ℂ)).im = (x.im - p.2.im) / (1 - p.1) ^ 2 := by
        rw [Complex.div_ofReal_im, Complex.sub_im]
      simp only [add_apply, smul_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, smul_eq_mul, hre_v, him_v,
        ← dx_eq_fderiv ((contDiff_pDens z d).differentiable smTop_ne_zero u₀),
        ← dy_eq_fderiv ((contDiff_pDens z d).differentiable smTop_ne_zero u₀)]; ring
    have hdt_prod := (hdt_inv.mul hdt_p).deriv
    change _ = deriv ((fun t : ℝ => (1 - t)⁻¹ ^ 2) * fun t : ℝ => pDens z d ((x - (t : ℂ) * p.2) / ((1 - t : ℝ) : ℂ))) p.1 * _
    rw [h1, h2, hdt_prod]; dsimp [u₀]; field_simp [h1mt.ne']; ring
  -- Pointwise identity for `wHi`: `-(dx wHiKer1 + dy wHiKer2) = ∂_t [t^{-2} ξ((x - (1-t) a)/t)] * p(a)`.
  have hpt_hi : ∀ p ∈ Set.Icc t₀ 1 ×ˢ Metric.closedBall z d,
      -(dx (fun u => wHiKer1 z d z_far r_far u p) x + dy (fun u => wHiKer2 z d z_far r_far u p) x) =
      deriv (fun t : ℝ => t⁻¹ ^ 2 * xiDens z_far r_far ((x - ((1 - t : ℝ) : ℂ) * p.2) / (t : ℂ))) p.1 *
        pDens z d p.2 := fun p hp => by
    have htp : 0 < p.1 := lt_of_lt_of_le ht_pos hp.1.1
    let v₀ : ℂ := (x - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ)
    have hdiv_eq : ∀ w : ℂ, (w - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ) =
        p.1⁻¹ • w + (-((1 - p.1 : ℝ) : ℂ) * p.2 / (p.1 : ℂ)) := fun w => by
      rw [Complex.real_smul, Complex.ofReal_inv]; field_simp [Complex.ofReal_ne_zero.mpr htp.ne']; ring
    have hgxi : ContDiff ℝ smTop (fun w : ℂ => xiDens z_far r_far ((w - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ))) := by
      simp_rw [hdiv_eq]; exact (contDiff_xiDens z_far r_far).comp (((contDiff_const (c := p.1⁻¹)).smul contDiff_id).add contDiff_const)
    have hdx_xi : dx (fun w => xiDens z_far r_far ((w - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ))) x =
        p.1⁻¹ * dx (xiDens z_far r_far) v₀ := by
      simp_rw [hdiv_eq]; rw [dx_affine_eq (contDiff_xiDens z_far r_far)]; dsimp only [v₀]; rw [← hdiv_eq x]
    have hdy_xi : dy (fun w => xiDens z_far r_far ((w - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ))) x =
        p.1⁻¹ * dy (xiDens z_far r_far) v₀ := by
      simp_rw [hdiv_eq]; rw [dy_affine_eq (contDiff_xiDens z_far r_far)]; dsimp only [v₀]; rw [← hdiv_eq x]
    have hre_cd : ContDiff ℝ smTop (fun u : ℂ => u.re - p.2.re) := Complex.reCLM.contDiff.sub contDiff_const
    have him_cd : ContDiff ℝ smTop (fun u : ℂ => u.im - p.2.im) := Complex.imCLM.contDiff.sub contDiff_const
    have h1 : dx (fun u => wHiKer1 z d z_far r_far u p) x =
        (xiDens z_far r_far v₀ / p.1 ^ 3 + (x.re - p.2.re) / p.1 ^ 4 * dx (xiDens z_far r_far) v₀) *
          pDens z d p.2 := by
      have heq : (fun u => wHiKer1 z d z_far r_far u p) =
          fun u => (pDens z d p.2 / p.1 ^ 3) * ((u.re - p.2.re) * xiDens z_far r_far ((u - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ))) :=
        funext fun u => by dsimp [wHiKer1]; ring
      rw [heq, dx_const_mul_eq _ (hre_cd.mul hgxi), dx_mul_eq hre_cd hgxi]
      have hre1 : dx (fun u : ℂ => u.re - p.2.re) x = 1 := by
        have hd : HasDerivAt (fun s : ℝ => (x + (s : ℂ)).re - p.2.re) 1 0 := by
          have : (fun s : ℝ => (x + (s : ℂ)).re - p.2.re) = fun s => x.re - p.2.re + s := funext fun s => by simp; ring
          rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).const_add _
        exact hd.deriv
      dsimp only; rw [hre1, hdx_xi]; dsimp [v₀]; field_simp [htp.ne']
    have h2 : dy (fun u => wHiKer2 z d z_far r_far u p) x =
        (xiDens z_far r_far v₀ / p.1 ^ 3 + (x.im - p.2.im) / p.1 ^ 4 * dy (xiDens z_far r_far) v₀) *
          pDens z d p.2 := by
      have heq : (fun u => wHiKer2 z d z_far r_far u p) =
          fun u => (pDens z d p.2 / p.1 ^ 3) * ((u.im - p.2.im) * xiDens z_far r_far ((u - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ))) :=
        funext fun u => by dsimp [wHiKer2]; ring
      rw [heq, dy_const_mul_eq _ (him_cd.mul hgxi), dy_mul_eq him_cd hgxi]
      have him1 : dy (fun u : ℂ => u.im - p.2.im) x = 1 := by
        have hd : HasDerivAt (fun s : ℝ => (x + Complex.I * (s : ℂ)).im - p.2.im) 1 0 := by
          have : (fun s : ℝ => (x + Complex.I * (s : ℂ)).im - p.2.im) = fun s => x.im - p.2.im + s := funext fun s => by simp; ring
          rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).const_add _
        exact hd.deriv
      dsimp only; rw [him1, hdy_xi]; dsimp [v₀]; field_simp [htp.ne']
    have hdt_inv : HasDerivAt (fun t : ℝ => t⁻¹ ^ 2) (-2 / p.1 ^ 3) p.1 := by
      have h2' := ((hasDerivAt_id p.1).inv htp.ne').pow 2
      exact h2'.congr_deriv (by simp only [Pi.inv_apply, id_eq, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; field_simp [htp.ne'])
    have hdt_v : HasDerivAt (fun t : ℝ => (x - ((1 - t : ℝ) : ℂ) * p.2) / (t : ℂ))
        (-(x - p.2) / ((p.1 ^ 2 : ℝ) : ℂ)) p.1 := by
      have h1mt : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1 : ℂ) p.1 := by
        have heq : (fun t : ℝ => ((1 - t : ℝ) : ℂ)) = fun t : ℝ => (1 : ℂ) - (t : ℂ) := funext fun t => by push_cast; rfl
        rw [heq]; simpa using (Complex.ofRealCLM.hasDerivAt (x := p.1)).const_sub (1 : ℂ)
      have hnum : HasDerivAt (fun t : ℝ => x - ((1 - t : ℝ) : ℂ) * p.2) p.2 p.1 := by
        have h := (h1mt.mul_const p.2).const_sub x
        simpa using h
      have hden : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) p.1 := Complex.ofRealCLM.hasDerivAt
      exact (hnum.div hden (Complex.ofReal_ne_zero.mpr htp.ne')).congr_deriv (by push_cast; ring)
    have hdt_xi : HasDerivAt (fun t : ℝ => xiDens z_far r_far ((x - ((1 - t : ℝ) : ℂ) * p.2) / (t : ℂ)))
        (-((x.re - p.2.re) / p.1 ^ 2 * dx (xiDens z_far r_far) v₀ +
           (x.im - p.2.im) / p.1 ^ 2 * dy (xiDens z_far r_far) v₀)) p.1 := by
      have hcomp := ((contDiff_xiDens z_far r_far).differentiable smTop_ne_zero v₀).hasFDerivAt.comp_hasDerivAt p.1 hdt_v
      refine hcomp.congr_deriv ?_
      rw [clm_complex_real_eq (fderiv ℝ (xiDens z_far r_far) v₀)]
      have hre_v : (-(x - p.2) / ((p.1 ^ 2 : ℝ) : ℂ)).re = -(x.re - p.2.re) / p.1 ^ 2 := by
        rw [Complex.div_ofReal_re, Complex.neg_re, Complex.sub_re]
      have him_v : (-(x - p.2) / ((p.1 ^ 2 : ℝ) : ℂ)).im = -(x.im - p.2.im) / p.1 ^ 2 := by
        rw [Complex.div_ofReal_im, Complex.neg_im, Complex.sub_im]
      simp only [add_apply, smul_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, smul_eq_mul, hre_v, him_v,
        ← dx_eq_fderiv ((contDiff_xiDens z_far r_far).differentiable smTop_ne_zero v₀),
        ← dy_eq_fderiv ((contDiff_xiDens z_far r_far).differentiable smTop_ne_zero v₀)]; ring
    have hdt_prod := (hdt_inv.mul hdt_xi).deriv
    change _ = deriv ((fun t : ℝ => t⁻¹ ^ 2) * fun t : ℝ => xiDens z_far r_far ((x - ((1 - t : ℝ) : ℂ) * p.2) / (t : ℂ))) p.1 * _
    rw [h1, h2, hdt_prod]; dsimp [v₀]; field_simp [htp.ne']; ring
  -- Integrate `hpt_lo` by Fubini + 1D FTC!
  let F_lo : ℝ := ∫ b in Metric.closedBall z_far r_far,
    (1 - t₀)⁻¹ ^ 2 * pDens z d ((x - (t₀ : ℂ) * b) / ((1 - t₀ : ℝ) : ℂ)) * xiDens z_far r_far b
  let F_hi : ℝ := ∫ a in Metric.closedBall z d,
    t₀⁻¹ ^ 2 * xiDens z_far r_far ((x - ((1 - t₀ : ℝ) : ℂ) * a) / (t₀ : ℂ)) * pDens z d a
  have hdiv_lo : dx (wLo1 z d z_far r_far h m) x + dy (wLo2 z d z_far r_far h m) x =
      (2 * Real.pi * m / h) * (F_lo - pDens z d x) := by
    have h1 := dx_const_mul_eq (2 * Real.pi * m / h) plo1.1
    have h2 := dy_const_mul_eq (2 * Real.pi * m / h) plo2.1
    have hw1_eq : wLo1 z d z_far r_far h m = fun u => (2 * Real.pi * m / h) *
        ∫ p in Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far, wLoKer1 z d z_far r_far u p := rfl
    have hw2_eq : wLo2 z d z_far r_far h m = fun u => (2 * Real.pi * m / h) *
        ∫ p in Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far, wLoKer2 z d z_far r_far u p := rfl
    rw [hw1_eq, hw2_eq, congrFun h1 x, congrFun h2 x, plo1.2.1 x, plo2.2.2 x]
    have hpair_lo : ContinuousOn (fun p : ℝ × ℂ => (x, p)) (Set.Ioo (-1 / 4 : ℝ) (3 / 4) ×ˢ Set.univ) :=
      continuousOn_const.prodMk continuousOn_id
    have hI1 : IntegrableOn (fun p : ℝ × ℂ => dx (fun u => wLoKer1 z d z_far r_far u p) x)
        (Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far) := by
      have hc := ((contDiffOn_dx_param (isOpen_Ioo.prod isOpen_univ) hlo_cd.1).continuousOn.comp
        hpair_lo fun p hp => ⟨Set.mem_univ _, hp⟩).congr fun _ _ => rfl
      exact (hc.mono hKlo_sub).integrableOn_compact hKlo_c
    have hI2 : IntegrableOn (fun p : ℝ × ℂ => dy (fun u => wLoKer2 z d z_far r_far u p) x)
        (Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far) := by
      have hc := ((contDiffOn_dy_param (isOpen_Ioo.prod isOpen_univ) hlo_cd.2).continuousOn.comp
        hpair_lo fun p hp => ⟨Set.mem_univ _, hp⟩).congr fun _ _ => rfl
      exact (hc.mono hKlo_sub).integrableOn_compact hKlo_c
    rw [← mul_add, ← integral_add hI1 hI2]
    congr 1
    rw [setIntegral_congr_fun hKlo_m hpt_lo]
    have hI_dt : IntegrableOn (fun p : ℝ × ℂ =>
        deriv (fun t : ℝ => (1 - t)⁻¹ ^ 2 * pDens z d ((x - (t : ℂ) * p.2) / ((1 - t : ℝ) : ℂ))) p.1 *
          xiDens z_far r_far p.2) (Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far) :=
      (hI1.add hI2).congr_fun (fun p hp => hpt_lo p hp) hKlo_m
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_symm _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
    have hftc : ∀ b ∈ Metric.closedBall z_far r_far,
        ∫ t in Set.Icc (0 : ℝ) t₀,
          deriv (fun s : ℝ => (1 - s)⁻¹ ^ 2 * pDens z d ((x - (s : ℂ) * b) / ((1 - s : ℝ) : ℂ))) t *
            xiDens z_far r_far b =
        ((1 - t₀)⁻¹ ^ 2 * pDens z d ((x - (t₀ : ℂ) * b) / ((1 - t₀ : ℝ) : ℂ)) - pDens z d x) *
          xiDens z_far r_far b := fun b _ => by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht_pos.le,
          intervalIntegral.integral_mul_const]
      let g : ℝ → ℝ := fun s => (1 - s)⁻¹ ^ 2 * pDens z d ((x - (s : ℂ) * b) / ((1 - s : ℝ) : ℂ))
      have hg_cd : ContDiffOn ℝ smTop g (Set.Ioo (-1 / 4 : ℝ) (3 / 4)) := by
        have h1mt : ContDiffOn ℝ smTop (fun s : ℝ => 1 - s) (Set.Ioo (-1 / 4 : ℝ) (3 / 4)) :=
          contDiffOn_const.sub contDiffOn_id
        have hne : ∀ s ∈ Set.Ioo (-1 / 4 : ℝ) (3 / 4), (1 - s : ℝ) ≠ 0 := fun s hs => by linarith only [hs.2]
        have harg : ContDiffOn ℝ smTop (fun s : ℝ => (x - (s : ℂ) * b) / ((1 - s : ℝ) : ℂ)) (Set.Ioo (-1 / 4 : ℝ) (3 / 4)) := by
          have hnum : ContDiffOn ℝ smTop (fun s : ℝ => x - (s : ℂ) * b) (Set.Ioo (-1 / 4 : ℝ) (3 / 4)) :=
            contDiffOn_const.sub ((Complex.ofRealCLM.contDiff.contDiffOn).mul contDiffOn_const)
          have hinv : ContDiffOn ℝ smTop (fun s : ℝ => (((1 - s : ℝ)⁻¹ : ℝ) : ℂ)) (Set.Ioo (-1 / 4 : ℝ) (3 / 4)) :=
            Complex.ofRealCLM.contDiff.comp_contDiffOn (h1mt.inv hne)
          exact (hnum.mul hinv).congr fun s _ => by rw [div_eq_mul_inv, Complex.ofReal_inv]
        exact ((h1mt.inv hne).pow 2).mul ((contDiff_pDens z d).comp_contDiffOn harg)
      have hsub_u : Set.uIcc (0 : ℝ) t₀ ⊆ Set.Ioo (-1 / 4 : ℝ) (3 / 4) := fun s hs => by
        rw [Set.uIcc_of_le ht_pos.le] at hs; exact ⟨by linarith only [hs.1], by linarith only [hs.2, ht_le]⟩
      have hcont_dg : ContinuousOn (deriv g) (Set.uIcc (0 : ℝ) t₀) :=
        ((hg_cd.deriv_of_isOpen isOpen_Ioo (m := 0) (by rw [zero_add]; exact one_le_smTop)).continuousOn).mono hsub_u
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => ((hg_cd.contDiffAt (isOpen_Ioo.mem_nhds (hsub_u hs))).differentiableAt smTop_ne_zero).hasDerivAt)
        (hcont_dg.intervalIntegrable)
      rw [hftc1]; dsimp [g]; simp
    rw [setIntegral_congr_fun measurableSet_closedBall hftc]
    have hsplit : ∀ b : ℂ,
        ((1 - t₀)⁻¹ ^ 2 * pDens z d ((x - (t₀ : ℂ) * b) / ((1 - t₀ : ℝ) : ℂ)) - pDens z d x) *
          xiDens z_far r_far b =
        (1 - t₀)⁻¹ ^ 2 * pDens z d ((x - (t₀ : ℂ) * b) / ((1 - t₀ : ℝ) : ℂ)) * xiDens z_far r_far b -
          pDens z d x * xiDens z_far r_far b := fun b => by ring
    simp_rw [hsplit]
    have hIa : IntegrableOn (fun b => (1 - t₀)⁻¹ ^ 2 * pDens z d ((x - (t₀ : ℂ) * b) / ((1 - t₀ : ℝ) : ℂ)) * xiDens z_far r_far b)
        (Metric.closedBall z_far r_far) := by
      have hc : Continuous (fun b : ℂ => (1 - t₀)⁻¹ ^ 2 * pDens z d ((x - (t₀ : ℂ) * b) / ((1 - t₀ : ℝ) : ℂ)) * xiDens z_far r_far b) :=
        (continuous_const.mul ((contDiff_pDens z d).continuous.comp
          ((continuous_const.sub (continuous_const.mul continuous_id)).div_const _))).mul (contDiff_xiDens z_far r_far).continuous
      exact hc.continuousOn.integrableOn_compact (isCompact_closedBall z_far r_far)
    have hIb : IntegrableOn (fun b => pDens z d x * xiDens z_far r_far b) (Metric.closedBall z_far r_far) :=
      (continuous_const.mul (contDiff_xiDens z_far r_far).continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall z_far r_far)
    rw [integral_sub hIa hIb, integral_const_mul]
    have hxi_tot : ∫ b in Metric.closedBall z_far r_far, xiDens z_far r_far b = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun b hb =>
        xiDens_zero_of_ge hr (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb)).le]
      exact integral_xiDens z_far hr
    rw [hxi_tot, mul_one]
  -- Integrate `hpt_hi` by Fubini + 1D FTC!
  have hdiv_hi : dx (wHi1 z d z_far r_far h m) x + dy (wHi2 z d z_far r_far h m) x =
      (2 * Real.pi * m / h) * (xiDens z_far r_far x - F_hi) := by
    have h1 := dx_const_mul_eq (-(2 * Real.pi * m / h)) phi1.1
    have h2 := dy_const_mul_eq (-(2 * Real.pi * m / h)) phi2.1
    have hw1_eq : wHi1 z d z_far r_far h m = fun u => -(2 * Real.pi * m / h) *
        ∫ p in Set.Icc t₀ 1 ×ˢ Metric.closedBall z d, wHiKer1 z d z_far r_far u p := rfl
    have hw2_eq : wHi2 z d z_far r_far h m = fun u => -(2 * Real.pi * m / h) *
        ∫ p in Set.Icc t₀ 1 ×ˢ Metric.closedBall z d, wHiKer2 z d z_far r_far u p := rfl
    rw [hw1_eq, hw2_eq, congrFun h1 x, congrFun h2 x, phi1.2.1 x, phi2.2.2 x]
    have hpair_hi : ContinuousOn (fun p : ℝ × ℂ => (x, p)) (Set.Ioo (t₀ / 2) 2 ×ˢ Set.univ) :=
      continuousOn_const.prodMk continuousOn_id
    have hI1 : IntegrableOn (fun p : ℝ × ℂ => dx (fun u => wHiKer1 z d z_far r_far u p) x)
        (Set.Icc t₀ 1 ×ˢ Metric.closedBall z d) := by
      have hc := ((contDiffOn_dx_param (isOpen_Ioo.prod isOpen_univ) hhi_cd.1).continuousOn.comp
        hpair_hi fun p hp => ⟨Set.mem_univ _, hp⟩).congr fun _ _ => rfl
      exact (hc.mono hKhi_sub).integrableOn_compact hKhi_c
    have hI2 : IntegrableOn (fun p : ℝ × ℂ => dy (fun u => wHiKer2 z d z_far r_far u p) x)
        (Set.Icc t₀ 1 ×ˢ Metric.closedBall z d) := by
      have hc := ((contDiffOn_dy_param (isOpen_Ioo.prod isOpen_univ) hhi_cd.2).continuousOn.comp
        hpair_hi fun p hp => ⟨Set.mem_univ _, hp⟩).congr fun _ _ => rfl
      exact (hc.mono hKhi_sub).integrableOn_compact hKhi_c
    have hrew : -(2 * Real.pi * m / h) * (∫ p in Set.Icc t₀ 1 ×ˢ Metric.closedBall z d, dx (fun u => wHiKer1 z d z_far r_far u p) x) +
        -(2 * Real.pi * m / h) * (∫ p in Set.Icc t₀ 1 ×ˢ Metric.closedBall z d, dy (fun u => wHiKer2 z d z_far r_far u p) x) =
        (2 * Real.pi * m / h) * (∫ p in Set.Icc t₀ 1 ×ˢ Metric.closedBall z d,
          -(dx (fun u => wHiKer1 z d z_far r_far u p) x + dy (fun u => wHiKer2 z d z_far r_far u p) x)) := by
      rw [integral_neg, integral_add hI1 hI2]; ring
    rw [hrew]; congr 1
    rw [setIntegral_congr_fun hKhi_m hpt_hi]
    have hI_dt : IntegrableOn (fun p : ℝ × ℂ =>
        deriv (fun t : ℝ => t⁻¹ ^ 2 * xiDens z_far r_far ((x - ((1 - t : ℝ) : ℂ) * p.2) / (t : ℂ))) p.1 *
          pDens z d p.2) (Set.Icc t₀ 1 ×ˢ Metric.closedBall z d) :=
      (hI1.add hI2).neg.congr_fun (fun p hp => hpt_hi p hp) hKhi_m
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_symm _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
    have hftc : ∀ a ∈ Metric.closedBall z d,
        ∫ t in Set.Icc t₀ (1 : ℝ),
          deriv (fun s : ℝ => s⁻¹ ^ 2 * xiDens z_far r_far ((x - ((1 - s : ℝ) : ℂ) * a) / (s : ℂ))) t *
            pDens z d a =
        (xiDens z_far r_far x - t₀⁻¹ ^ 2 * xiDens z_far r_far ((x - ((1 - t₀ : ℝ) : ℂ) * a) / (t₀ : ℂ))) *
          pDens z d a := fun a _ => by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith only [ht_le]),
          intervalIntegral.integral_mul_const]
      let g : ℝ → ℝ := fun s => s⁻¹ ^ 2 * xiDens z_far r_far ((x - ((1 - s : ℝ) : ℂ) * a) / (s : ℂ))
      have hg_cd : ContDiffOn ℝ smTop g (Set.Ioo (t₀ / 2) 2) := by
        have hne : ∀ s ∈ Set.Ioo (t₀ / 2) 2, s ≠ 0 := fun s hs => by linarith only [hs.1, ht_pos]
        have harg : ContDiffOn ℝ smTop (fun s : ℝ => (x - ((1 - s : ℝ) : ℂ) * a) / (s : ℂ)) (Set.Ioo (t₀ / 2) 2) := by
          have hnum : ContDiffOn ℝ smTop (fun s : ℝ => x - ((1 - s : ℝ) : ℂ) * a) (Set.Ioo (t₀ / 2) 2) :=
            contDiffOn_const.sub ((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub contDiffOn_id)).mul contDiffOn_const)
          have hinv : ContDiffOn ℝ smTop (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ)) (Set.Ioo (t₀ / 2) 2) :=
            Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_id.inv hne)
          exact (hnum.mul hinv).congr fun s _ => by rw [div_eq_mul_inv, Complex.ofReal_inv]
        exact ((contDiffOn_id.inv hne).pow 2).mul ((contDiff_xiDens z_far r_far).comp_contDiffOn harg)
      have hsub_u : Set.uIcc t₀ 1 ⊆ Set.Ioo (t₀ / 2) 2 := fun s hs => by
        rw [Set.uIcc_of_le (by linarith only [ht_le])] at hs; exact ⟨by linarith only [hs.1, ht_pos], by linarith only [hs.2]⟩
      have hcont_dg : ContinuousOn (deriv g) (Set.uIcc t₀ 1) :=
        ((hg_cd.deriv_of_isOpen isOpen_Ioo (m := 0) (by rw [zero_add]; exact one_le_smTop)).continuousOn).mono hsub_u
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => ((hg_cd.contDiffAt (isOpen_Ioo.mem_nhds (hsub_u hs))).differentiableAt smTop_ne_zero).hasDerivAt)
        (hcont_dg.intervalIntegrable)
      rw [hftc1]; dsimp [g]; simp
    rw [setIntegral_congr_fun measurableSet_closedBall hftc]
    have hsplit : ∀ a : ℂ,
        (xiDens z_far r_far x - t₀⁻¹ ^ 2 * xiDens z_far r_far ((x - ((1 - t₀ : ℝ) : ℂ) * a) / (t₀ : ℂ))) *
          pDens z d a =
        xiDens z_far r_far x * pDens z d a -
          t₀⁻¹ ^ 2 * xiDens z_far r_far ((x - ((1 - t₀ : ℝ) : ℂ) * a) / (t₀ : ℂ)) * pDens z d a := fun a => by ring
    simp_rw [hsplit]
    have hIa : IntegrableOn (fun a => xiDens z_far r_far x * pDens z d a) (Metric.closedBall z d) :=
      (continuous_const.mul (contDiff_pDens z d).continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall z d)
    have hIb : IntegrableOn (fun a => t₀⁻¹ ^ 2 * xiDens z_far r_far ((x - ((1 - t₀ : ℝ) : ℂ) * a) / (t₀ : ℂ)) * pDens z d a)
        (Metric.closedBall z d) := by
      have hc : Continuous (fun a : ℂ => t₀⁻¹ ^ 2 * xiDens z_far r_far ((x - ((1 - t₀ : ℝ) : ℂ) * a) / (t₀ : ℂ)) * pDens z d a) :=
        (continuous_const.mul ((contDiff_xiDens z_far r_far).continuous.comp
          ((continuous_const.sub (continuous_const.mul continuous_id)).div_const _))).mul (contDiff_pDens z d).continuous
      exact hc.continuousOn.integrableOn_compact (isCompact_closedBall z d)
    rw [integral_sub hIa hIb, integral_const_mul]
    have hp_tot : ∫ a in Metric.closedBall z d, pDens z d a = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha =>
        pDens_zero_of_ge hd (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using ha)).le]
      exact integral_pDens z hd
    rw [hp_tot, mul_one]
  -- Match `F_lo = F_hi` by linear substitution `a = (x - t₀ b) / (1 - t₀)` on `ℂ`!
  have hF_eq : F_lo = F_hi := by
    have h1mt : 0 < 1 - t₀ := by linarith only [ht_le]
    have hlo_all : F_lo = ∫ b : ℂ, (1 - t₀)⁻¹ ^ 2 * pDens z d ((x - (t₀ : ℂ) * b) / ((1 - t₀ : ℝ) : ℂ)) * xiDens z_far r_far b :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun b hb => by
        rw [xiDens_zero_of_ge hr (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb)).le, mul_zero]
    have hhi_all : F_hi = ∫ a : ℂ, t₀⁻¹ ^ 2 * xiDens z_far r_far ((x - ((1 - t₀ : ℝ) : ℂ) * a) / (t₀ : ℂ)) * pDens z d a :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => by
        rw [pDens_zero_of_ge hd (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using ha)).le, mul_zero]
    rw [hlo_all, hhi_all]
    let g : ℂ → ℝ := fun a => t₀⁻¹ ^ 2 * xiDens z_far r_far ((x - ((1 - t₀ : ℝ) : ℂ) * a) / (t₀ : ℂ)) * pDens z d a
    have hcomp := Measure.integral_comp_smul (μ := volume) (f := fun w : ℂ => g (w + x / ((1 - t₀ : ℝ) : ℂ)))
      (R := -(t₀ / (1 - t₀)))
    rw [Complex.finrank_real_complex, neg_pow, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul,
        div_pow, inv_div, abs_of_pos (div_pos (pow_pos h1mt 2) (pow_pos ht_pos 2)), smul_eq_mul] at hcomp
    have hsh := MeasureTheory.integral_add_right_eq_self (μ := volume) g (x / ((1 - t₀ : ℝ) : ℂ))
    rw [hsh] at hcomp
    have hfun : (fun b : ℂ => g ((-(t₀ / (1 - t₀))) • b + x / ((1 - t₀ : ℝ) : ℂ))) =
        fun b => (t₀⁻¹ ^ 2 * (1 - t₀) ^ 2) * ((1 - t₀)⁻¹ ^ 2 * pDens z d ((x - (t₀ : ℂ) * b) / ((1 - t₀ : ℝ) : ℂ)) * xiDens z_far r_far b) := by
      ext b
      have harg1 : (-(t₀ / (1 - t₀))) • b + x / ((1 - t₀ : ℝ) : ℂ) = (x - (t₀ : ℂ) * b) / ((1 - t₀ : ℝ) : ℂ) := by
        rw [Complex.real_smul]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr h1mt.ne']; ring
      have harg2 : (x - ((1 - t₀ : ℝ) : ℂ) * ((x - (t₀ : ℂ) * b) / ((1 - t₀ : ℝ) : ℂ))) / (t₀ : ℂ) = b := by
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h1mt.ne'), sub_sub_cancel,
            mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht_pos.ne')]
      dsimp only [g]
      rw [harg1, harg2]; field_simp [h1mt.ne', ht_pos.ne']
    rw [hfun, integral_const_mul] at hcomp
    have hmul : (t₀⁻¹ ^ 2 * (1 - t₀) ^ 2) = (1 - t₀) ^ 2 / t₀ ^ 2 := by ring
    rw [hmul] at hcomp
    have hne : (1 - t₀) ^ 2 / t₀ ^ 2 ≠ 0 := (div_pos (pow_pos h1mt 2) (pow_pos ht_pos 2)).ne'
    exact mul_left_cancel₀ hne hcomp
  have hcd := contDiff_w0 (z := z) (z_far := z_far) (h := h) (m := m) hd hr hdr
  have hw01_eq : w01 z d z_far r_far h m = fun u => wLo1 z d z_far r_far h m u + wHi1 z d z_far r_far h m u := rfl
  have hw02_eq : w02 z d z_far r_far h m = fun u => wLo2 z d z_far r_far h m u + wHi2 z d z_far r_far h m u := rfl
  rw [hw01_eq, hw02_eq, congrFun (dx_add_eq hcd.1 hcd.2.2.1) x, congrFun (dy_add_eq hcd.2.1 hcd.2.2.2.1) x]
  calc dx (wLo1 z d z_far r_far h m) x + dx (wHi1 z d z_far r_far h m) x +
        (dy (wLo2 z d z_far r_far h m) x + dy (wHi2 z d z_far r_far h m) x)
      = (dx (wLo1 z d z_far r_far h m) x + dy (wLo2 z d z_far r_far h m) x) +
        (dx (wHi1 z d z_far r_far h m) x + dy (wHi2 z d z_far r_far h m) x) := by ring
    _ = (2 * Real.pi * m / h) * (F_lo - pDens z d x) + (2 * Real.pi * m / h) * (xiDens z_far r_far x - F_hi) := by
        rw [hdiv_lo, hdiv_hi]
    _ = (2 * Real.pi * m / h) * (xiDens z_far r_far x - pDens z d x) := by rw [hF_eq]; ring

/-- Universal `C^3` derivative bounds for `wLo1, wLo2` on all of `ℂ`. -/
private lemma c3Bound_wLo :
    ∃ C_lo : ℝ, 1 ≤ C_lo ∧
      ∀ {z z_far : ℂ} {d r_far h m : ℝ}, 0 < d → 0 < r_far → d ≤ r_far / 8 →
        ‖z_far - z‖ ≤ 64 * r_far → 0 < h → |m| ≤ 1 →
        ∀ x : ℂ,
          C3BoundAt (wLo1 z d z_far r_far h m) x
            (C_lo / (h * (d + ‖x - z‖))) (C_lo / (h * (d + ‖x - z‖) ^ 2))
            (C_lo / (h * (d + ‖x - z‖) ^ 3)) (C_lo / (h * (d + ‖x - z‖) ^ 4)) ∧
          C3BoundAt (wLo2 z d z_far r_far h m) x
            (C_lo / (h * (d + ‖x - z‖))) (C_lo / (h * (d + ‖x - z‖) ^ 2))
            (C_lo / (h * (d + ‖x - z‖) ^ 3)) (C_lo / (h * (d + ‖x - z‖) ^ 4)) := by
  obtain ⟨Mp, hMp1, hMp⟩ := exists_c3_bounds_of_support (R := 1) contDiff_phiAnn fun u hu => phiAnn_zero_of_ge hu.le
  let C_lo : ℝ := max 1 (2 * Real.pi * (2 ^ 16 * Mp))
  have hClo_ge : 2 * Real.pi * (2 ^ 16 * Mp) ≤ C_lo := le_max_right _ _
  refine ⟨C_lo, le_max_left _ _, fun {z z_far d r_far h m} hd hr hdr hzf_hi hh hm x => ?_⟩
  set t₀ := tSplit d r_far
  set R_far : ℝ := 65 * r_far
  have ht_pos : 0 < t₀ := by dsimp [t₀, tSplit]; positivity
  have ht_eq : t₀ = d / (2 * R_far) := by dsimp [t₀, tSplit, R_far]; ring
  have ht_le : t₀ ≤ 1 / 2 := by
    dsimp [t₀, tSplit]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 130 * r_far)]; linarith only [hdr, hr]
  have hR_pos : 0 < R_far := by dsimp [R_far]; positivity
  have hrx_pos : 0 < d + ‖x - z‖ := by linarith only [hd, norm_nonneg (x - z)]
  have h2pm : |2 * Real.pi * m / h| ≤ 2 * Real.pi / h := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hh]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hm) hh.le
  have hKlo_c : IsCompact (Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far) :=
    isCompact_Icc.prod (isCompact_closedBall z_far r_far)
  have hKlo_m : MeasurableSet (Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far) :=
    measurableSet_Icc.prod measurableSet_closedBall
  have hKlo_fin : volume (Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne (measure_closedBall_lt_top (μ := volume)).ne
  have hKlo_sub : Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far ⊆ Set.Ioo (-1 / 4 : ℝ) (3 / 4) ×ˢ Set.univ :=
    fun p hp => ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2, ht_le]⟩, Set.mem_univ _⟩
  have hlo_cd := contDiffOn_wLoKer z d z_far r_far
  by_cases hx_far : 2 * d < ‖x - z‖
  · have hzero_nb : ∀ w, 2 * d < ‖w - z‖ →
        wLo1 z d z_far r_far h m w = 0 ∧ wLo2 z d z_far r_far h m w = 0 := fun w hw => by
      have hp0 : ∀ p ∈ Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far,
          pDens z d ((w - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ)) = 0 := fun p hp => by
        apply pDens_zero_of_ge hd
        have h1mt : 1 / 2 ≤ 1 - p.1 := by linarith only [hp.1.2, ht_le]
        have hbz : ‖p.2 - z‖ ≤ R_far := by
          have h1 : ‖p.2 - z_far‖ ≤ r_far := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2
          have ht : ‖p.2 - z‖ ≤ ‖p.2 - z_far‖ + ‖z_far - z‖ := by
            calc ‖p.2 - z‖ = ‖(p.2 - z_far) + (z_far - z)‖ := by congr 1; ring
              _ ≤ _ := norm_add_le _ _
          dsimp [R_far]; linarith only [ht, h1, hzf_hi]
        have hne_c : ((1 - p.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith only [h1mt])
        have hrew : (w - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ) - z =
            ((w - z) - (p.1 : ℂ) * (p.2 - z)) / ((1 - p.1 : ℝ) : ℂ) := by
          rw [div_sub' hne_c]; congr 1; push_cast; ring
        rw [hrew, norm_div, Complex.norm_of_nonneg (by linarith only [h1mt]), le_div_iff₀ (by linarith only [h1mt])]
        have htb : ‖(p.1 : ℂ) * (p.2 - z)‖ ≤ d / 2 := by
          rw [norm_mul, Complex.norm_of_nonneg hp.1.1]
          calc p.1 * ‖p.2 - z‖ ≤ t₀ * R_far := mul_le_mul hp.1.2 hbz (norm_nonneg _) ht_pos.le
            _ = d / 2 := by rw [ht_eq]; field_simp [hR_pos.ne']
        have htri := norm_sub_norm_le (w - z) ((p.1 : ℂ) * (p.2 - z))
        have hdp : d * (1 - p.1) ≤ d := by nlinarith only [hd, hp.1.1]
        linarith only [htri, hw, htb, hdp, hd]
      constructor
      · dsimp [wLo1]; rw [setIntegral_eq_zero_of_forall_eq_zero fun p hp => by dsimp [wLoKer1]; rw [hp0 p hp]; ring, mul_zero]
      · dsimp [wLo2]; rw [setIntegral_eq_zero_of_forall_eq_zero fun p hp => by dsimp [wLoKer2]; rw [hp0 p hp]; ring, mul_zero]
    have hopen : IsOpen {w : ℂ | 2 * d < ‖w - z‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hc3_zero : ∀ f : ℂ → ℝ, (f =ᶠ[𝓝 x] 0) →
        C3BoundAt f x (C_lo / (h * (d + ‖x - z‖))) (C_lo / (h * (d + ‖x - z‖) ^ 2))
          (C_lo / (h * (d + ‖x - z‖) ^ 3)) (C_lo / (h * (d + ‖x - z‖) ^ 4)) := fun f hf => by
      have h1x : dx f =ᶠ[𝓝 x] 0 := hf.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
      have h1y : dy f =ᶠ[𝓝 x] 0 := hf.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
      have h2xx : dx (dx f) =ᶠ[𝓝 x] 0 := h1x.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
      have h2xy : dx (dy f) =ᶠ[𝓝 x] 0 := h1y.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
      have h2yx : dy (dx f) =ᶠ[𝓝 x] 0 := h1x.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
      have h2yy : dy (dy f) =ᶠ[𝓝 x] 0 := h1y.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
      dsimp only [C3BoundAt]
      rw [hf.self_of_nhds, h1x.self_of_nhds, h1y.self_of_nhds,
          h2xx.self_of_nhds, h2xy.self_of_nhds, h2yx.self_of_nhds, h2yy.self_of_nhds,
          dx_zero_of_ev_zero h2xx, dx_zero_of_ev_zero h2xy, dx_zero_of_ev_zero h2yx, dx_zero_of_ev_zero h2yy,
          dy_zero_of_ev_zero h2xx, dy_zero_of_ev_zero h2xy, dy_zero_of_ev_zero h2yx, dy_zero_of_ev_zero h2yy]
      simp only [Pi.zero_apply, abs_zero]
      have hClo_nn : 0 ≤ C_lo := le_trans zero_le_one (le_max_left _ _)
      refine ⟨by positivity, by positivity, by positivity,
        by positivity, by positivity, by positivity, by positivity,
        by positivity, by positivity, by positivity, by positivity,
        by positivity, by positivity, by positivity, by positivity⟩
    exact ⟨hc3_zero _ (Filter.eventually_of_mem (hopen.mem_nhds hx_far) fun w hw => (hzero_nb w hw).1),
           hc3_zero _ (Filter.eventually_of_mem (hopen.mem_nhds hx_far) fun w hw => (hzero_nb w hw).2)⟩
  · have hx_le : ‖x - z‖ ≤ 2 * d := not_lt.mp hx_far
    have hrx_le : d + ‖x - z‖ ≤ 3 * d := by linarith only [hx_le]
    have hd_le_R : d ≤ R_far := by dsimp [R_far]; linarith only [hdr, hr]
    have hpt_ker : ∀ p ∈ Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far,
        C3BoundAt (fun u => wLoKer1 z d z_far r_far u p) x
          (16 * R_far * Mp / d ^ 2 * xiDens z_far r_far p.2)
          (48 * R_far * Mp / d ^ 3 * xiDens z_far r_far p.2)
          (128 * R_far * Mp / d ^ 4 * xiDens z_far r_far p.2)
          (320 * R_far * Mp / d ^ 5 * xiDens z_far r_far p.2) ∧
        C3BoundAt (fun u => wLoKer2 z d z_far r_far u p) x
          (16 * R_far * Mp / d ^ 2 * xiDens z_far r_far p.2)
          (48 * R_far * Mp / d ^ 3 * xiDens z_far r_far p.2)
          (128 * R_far * Mp / d ^ 4 * xiDens z_far r_far p.2)
          (320 * R_far * Mp / d ^ 5 * xiDens z_far r_far p.2) := fun p hp => by
      have h1mt_lo : 1 / 2 ≤ 1 - p.1 := by linarith only [hp.1.2, ht_le]
      have h1mt_pos : 0 < 1 - p.1 := by linarith only [h1mt_lo]
      have hinv_le : (1 - p.1)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1mt_pos (by norm_num)]; linarith only [h1mt_lo]
      have hinv3_le : 1 / (1 - p.1) ^ 3 ≤ 8 := by
        rw [one_div, ← inv_pow]; exact (pow_le_pow_left₀ (by positivity) hinv_le 3).trans_eq (by norm_num)
      have hxb : ‖x - p.2‖ ≤ 2 * R_far := by
        have hb1 : ‖p.2 - z_far‖ ≤ r_far := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2
        have hbz : ‖p.2 - z‖ ≤ R_far := by
          have ht : ‖p.2 - z‖ ≤ ‖p.2 - z_far‖ + ‖z_far - z‖ := by
            calc ‖p.2 - z‖ = ‖(p.2 - z_far) + (z_far - z)‖ := by congr 1; ring
              _ ≤ _ := norm_add_le _ _
          dsimp [R_far]; linarith only [ht, hb1, hzf_hi]
        have ht : ‖x - p.2‖ ≤ ‖x - z‖ + ‖p.2 - z‖ := by
          calc ‖x - p.2‖ = ‖(x - z) - (p.2 - z)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        have h2d : 2 * d ≤ R_far := by dsimp [R_far]; linarith only [hdr, hr]
        linarith only [ht, hx_le, hbz, h2d]
      let a_sc : ℝ := ((1 - p.1) * d)⁻¹
      have ha_pos : 0 < a_sc := by dsimp [a_sc]; positivity
      have ha_le : a_sc ≤ 2 / d := by
        dsimp [a_sc]; rw [mul_inv, show 2 / d = 2 * d⁻¹ by ring]
        exact mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr hd.le)
      let c_sh : ℂ := -((p.1 : ℂ) * p.2 / ((1 - p.1 : ℝ) : ℂ) + z) / (d : ℂ)
      have harg_eq : ∀ u : ℂ, ((u - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ) - z) / (d : ℂ) = a_sc • u + c_sh := fun u => by
        rw [Complex.real_smul]; dsimp only [a_sc, c_sh]
        have hne1 : ((1 - p.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mt_pos.ne'
        have hned : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
        rw [Complex.ofReal_inv, Complex.ofReal_mul]
        field_simp [hne1, hned]; ring
      have hp_eq : (fun u => pDens z d ((u - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ))) =
          fun u => d⁻¹ ^ 2 * phiAnn (a_sc • u + c_sh) := funext fun u => by
        dsimp only [pDens]; rw [harg_eq u]; ring
      have hφ_c3 : C3BoundAt (fun u => phiAnn (a_sc • u + c_sh)) x Mp (a_sc * Mp) (a_sc ^ 2 * Mp) (a_sc ^ 3 * Mp) :=
        c3Bound_affine_comp contDiff_phiAnn ha_pos.le c_sh x (hMp _)
      have hφ_cd : ContDiff ℝ smTop (fun u => phiAnn (a_sc • u + c_sh)) :=
        contDiff_phiAnn.comp (((contDiff_const (c := a_sc)).smul contDiff_id).add contDiff_const)
      have hp_c3 := c3Bound_const_mul hφ_cd (d⁻¹ ^ 2) hφ_c3
      rw [← hp_eq] at hp_c3
      have hp_cd : ContDiff ℝ smTop (fun u => pDens z d ((u - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ))) := by
        rw [hp_eq]; exact contDiff_const.mul hφ_cd
      have hB0 : |d⁻¹ ^ 2| * Mp ≤ Mp / d ^ 2 := by rw [abs_of_pos (by positivity)]; ring_nf; rfl
      have hB1 : |d⁻¹ ^ 2| * (a_sc * Mp) ≤ 2 * Mp / d ^ 3 := by
        rw [abs_of_pos (by positivity)]
        calc d⁻¹ ^ 2 * (a_sc * Mp) ≤ d⁻¹ ^ 2 * (2 / d * Mp) := by gcongr
          _ = 2 * Mp / d ^ 3 := by ring
      have hB2 : |d⁻¹ ^ 2| * (a_sc ^ 2 * Mp) ≤ 4 * Mp / d ^ 4 := by
        rw [abs_of_pos (by positivity)]
        calc d⁻¹ ^ 2 * (a_sc ^ 2 * Mp) ≤ d⁻¹ ^ 2 * ((2 / d) ^ 2 * Mp) := by gcongr
          _ = 4 * Mp / d ^ 4 := by ring
      have hB3 : |d⁻¹ ^ 2| * (a_sc ^ 3 * Mp) ≤ 8 * Mp / d ^ 5 := by
        rw [abs_of_pos (by positivity)]
        calc d⁻¹ ^ 2 * (a_sc ^ 3 * Mp) ≤ d⁻¹ ^ 2 * ((2 / d) ^ 3 * Mp) := by gcongr
          _ = 8 * Mp / d ^ 5 := by ring
      have hmono : ∀ {f : ℂ → ℝ} {A0 A1 A2 A3 B0 B1 B2 B3 : ℝ},
          C3BoundAt f x A0 A1 A2 A3 → A0 ≤ B0 → A1 ≤ B1 → A2 ≤ B2 → A3 ≤ B3 → C3BoundAt f x B0 B1 B2 B3 :=
        fun h k0 k1 k2 k3 => ⟨h.1.trans k0, h.2.1.trans k1, h.2.2.1.trans k1,
          h.2.2.2.1.trans k2, h.2.2.2.2.1.trans k2, h.2.2.2.2.2.1.trans k2, h.2.2.2.2.2.2.1.trans k2,
          h.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.2.1.trans k3,
          h.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans k3⟩
      have hp_c3' := hmono hp_c3 hB0 hB1 hB2 hB3
      have hcf_nn : 0 ≤ xiDens z_far r_far p.2 / (1 - p.1) ^ 3 :=
        div_nonneg (xiDens_nonneg _ _ _) (pow_nonneg h1mt_pos.le 3)
      have hcf_le : |xiDens z_far r_far p.2 / (1 - p.1) ^ 3| ≤ 8 * xiDens z_far r_far p.2 := by
        rw [abs_of_nonneg hcf_nn, div_eq_mul_inv, mul_comm]
        exact (mul_le_mul_of_nonneg_right (by simpa [one_div] using hinv3_le) (xiDens_nonneg _ _ _))
      have hprod_finish : ∀ {L : ℂ → ℝ}, ContDiff ℝ smTop L → C3BoundAt L x (2 * R_far) 1 0 0 →
          C3BoundAt (fun u => (xiDens z_far r_far p.2 / (1 - p.1) ^ 3) * (L u * pDens z d ((u - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ)))) x
            (16 * R_far * Mp / d ^ 2 * xiDens z_far r_far p.2)
            (48 * R_far * Mp / d ^ 3 * xiDens z_far r_far p.2)
            (128 * R_far * Mp / d ^ 4 * xiDens z_far r_far p.2)
            (320 * R_far * Mp / d ^ 5 * xiDens z_far r_far p.2) := fun hL hLb => by
        have hm1 := c3Bound_mul_prod hL hp_cd (by positivity) zero_le_one le_rfl le_rfl
          (by positivity) (by positivity) (by positivity) (by positivity) hLb hp_c3'
        have hm2 := c3Bound_const_mul (hL.mul hp_cd) (xiDens z_far r_far p.2 / (1 - p.1) ^ 3) hm1
        have hMp_nn : 0 ≤ Mp := by linarith only [hMp1]
        have hxi_nn : 0 ≤ xiDens z_far r_far p.2 := xiDens_nonneg _ _ _
        refine hmono hm2 ?_ ?_ ?_ ?_
        · calc _ ≤ (8 * xiDens z_far r_far p.2) * (2 * R_far * (Mp / d ^ 2)) :=
                mul_le_mul_of_nonneg_right hcf_le (by positivity)
            _ = _ := by ring
        · have h1d : Mp / d ^ 2 ≤ R_far * Mp / d ^ 3 := by
            rw [show R_far * Mp / d ^ 3 = (R_far / d) * (Mp / d ^ 2) by ring]
            exact le_mul_of_one_le_left (by positivity) ((one_le_div hd).mpr hd_le_R)
          have hmul4 : 2 * R_far * (2 * Mp / d ^ 3) = 4 * (R_far * Mp / d ^ 3) := by ring
          have hmul6 : 6 * R_far * Mp / d ^ 3 = 6 * (R_far * Mp / d ^ 3) := by ring
          calc _ ≤ (8 * xiDens z_far r_far p.2) * (1 * (Mp / d ^ 2) + 2 * R_far * (2 * Mp / d ^ 3)) :=
                mul_le_mul_of_nonneg_right hcf_le (by positivity)
            _ ≤ (8 * xiDens z_far r_far p.2) * (6 * R_far * Mp / d ^ 3) :=
                mul_le_mul_of_nonneg_left (by linarith only [h1d, hmul4, hmul6,
                  show (0 : ℝ) ≤ R_far * Mp / d ^ 3 by positivity]) (by positivity)
            _ = _ := by ring
        · have h2d : 2 * Mp / d ^ 3 ≤ 2 * (R_far * Mp / d ^ 4) := by
            rw [show 2 * (R_far * Mp / d ^ 4) = (R_far / d) * (2 * Mp / d ^ 3) by ring]
            exact le_mul_of_one_le_left (by positivity) ((one_le_div hd).mpr hd_le_R)
          have hmul8 : 2 * R_far * (4 * Mp / d ^ 4) = 8 * (R_far * Mp / d ^ 4) := by ring
          have hmul16 : 16 * R_far * Mp / d ^ 4 = 16 * (R_far * Mp / d ^ 4) := by ring
          calc _ ≤ (8 * xiDens z_far r_far p.2) * (0 * (Mp / d ^ 2) + 2 * 1 * (2 * Mp / d ^ 3) + 2 * R_far * (4 * Mp / d ^ 4)) :=
                mul_le_mul_of_nonneg_right hcf_le (by positivity)
            _ ≤ (8 * xiDens z_far r_far p.2) * (16 * R_far * Mp / d ^ 4) :=
                mul_le_mul_of_nonneg_left (by linarith only [h2d, hmul8, hmul16,
                  show (0 : ℝ) ≤ R_far * Mp / d ^ 4 by positivity]) (by positivity)
            _ = _ := by ring
        · have h3d : 4 * Mp / d ^ 4 ≤ 4 * (R_far * Mp / d ^ 5) := by
            rw [show 4 * (R_far * Mp / d ^ 5) = (R_far / d) * (4 * Mp / d ^ 4) by ring]
            exact le_mul_of_one_le_left (by positivity) ((one_le_div hd).mpr hd_le_R)
          have hmul16 : 2 * R_far * (8 * Mp / d ^ 5) = 16 * (R_far * Mp / d ^ 5) := by ring
          have hmul40 : 40 * R_far * Mp / d ^ 5 = 40 * (R_far * Mp / d ^ 5) := by ring
          calc _ ≤ (8 * xiDens z_far r_far p.2) * (0 * (Mp / d ^ 2) + 3 * 0 * (2 * Mp / d ^ 3) + 3 * 1 * (4 * Mp / d ^ 4) + 2 * R_far * (8 * Mp / d ^ 5)) :=
                mul_le_mul_of_nonneg_right hcf_le (by positivity)
            _ ≤ (8 * xiDens z_far r_far p.2) * (40 * R_far * Mp / d ^ 5) :=
                mul_le_mul_of_nonneg_left (by linarith only [h3d, hmul16, hmul40,
                  show (0 : ℝ) ≤ R_far * Mp / d ^ 5 by positivity]) (by positivity)
            _ = _ := by ring
      have hre_eq : (fun u => wLoKer1 z d z_far r_far u p) =
          fun u => (xiDens z_far r_far p.2 / (1 - p.1) ^ 3) * ((u.re - p.2.re) * pDens z d ((u - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ))) :=
        funext fun u => by dsimp [wLoKer1]; ring
      have him_eq : (fun u => wLoKer2 z d z_far r_far u p) =
          fun u => (xiDens z_far r_far p.2 / (1 - p.1) ^ 3) * ((u.im - p.2.im) * pDens z d ((u - (p.1 : ℂ) * p.2) / ((1 - p.1 : ℝ) : ℂ))) :=
        funext fun u => by dsimp [wLoKer2]; ring
      rw [hre_eq, him_eq]
      exact ⟨hprod_finish (Complex.reCLM.contDiff.sub contDiff_const) (hmono (c3Bound_re_sub p.2 x) hxb le_rfl le_rfl le_rfl),
             hprod_finish (Complex.imCLM.contDiff.sub contDiff_const) (hmono (c3Bound_im_sub p.2 x) hxb le_rfl le_rfl le_rfl)⟩
    have hI_xi : ∫ p in Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far, xiDens z_far r_far p.2 = t₀ := by
      rw [Measure.volume_eq_prod]
      have hprod := MeasureTheory.setIntegral_prod_mul (μ := volume) (ν := volume) (f := fun _ : ℝ => (1 : ℝ))
        (g := xiDens z_far r_far) (Set.Icc (0 : ℝ) t₀) (Metric.closedBall z_far r_far)
      simp only [one_mul] at hprod; rw [hprod]
      have h1 : ∫ _t in Set.Icc (0 : ℝ) t₀, (1 : ℝ) = t₀ := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith only [ht_pos])]; ring
      have h2 : ∫ b in Metric.closedBall z_far r_far, xiDens z_far r_far b = 1 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun b hb =>
          xiDens_zero_of_ge hr (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb)).le]
        exact integral_xiDens z_far hr
      rw [h1, h2, mul_one]
    have hxi_int : IntegrableOn (fun p : ℝ × ℂ => xiDens z_far r_far p.2)
        (Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far) :=
      ((contDiff_xiDens z_far r_far).continuous.comp continuous_snd).continuousOn.integrableOn_compact hKlo_c
    have finish_lo : ∀ {f : ℂ → (ℝ × ℂ) → ℝ},
        ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => f q.1 q.2) (Set.univ ×ˢ (Set.Ioo (-1 / 4 : ℝ) (3 / 4) ×ˢ Set.univ)) →
        (∀ p ∈ Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far,
          C3BoundAt (fun u => f u p) x
            (16 * R_far * Mp / d ^ 2 * xiDens z_far r_far p.2)
            (48 * R_far * Mp / d ^ 3 * xiDens z_far r_far p.2)
            (128 * R_far * Mp / d ^ 4 * xiDens z_far r_far p.2)
            (320 * R_far * Mp / d ^ 5 * xiDens z_far r_far p.2)) →
        C3BoundAt (fun u => (2 * Real.pi * m / h) * ∫ p in Set.Icc (0 : ℝ) t₀ ×ˢ Metric.closedBall z_far r_far, f u p) x
          (C_lo / (h * (d + ‖x - z‖))) (C_lo / (h * (d + ‖x - z‖) ^ 2))
          (C_lo / (h * (d + ‖x - z‖) ^ 3)) (C_lo / (h * (d + ‖x - z‖) ^ 4)) := fun hf hpt => by
      have hI := c3Bound_param_integral hKlo_c hKlo_m hKlo_fin (isOpen_Ioo.prod isOpen_univ) hKlo_sub hf
        (hxi_int.const_mul _) (hxi_int.const_mul _) (hxi_int.const_mul _) (hxi_int.const_mul _) hpt
      rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hI_xi] at hI
      have hcd_I := (param_setIntegral_smooth hKlo_c hKlo_m hKlo_fin (isOpen_Ioo.prod isOpen_univ) hKlo_sub hf).1
      have hM := c3Bound_const_mul hcd_I (2 * Real.pi * m / h) hI
      have hstep : ∀ (k : ℕ) (c_num : ℝ), 0 ≤ c_num → c_num * 3 ^ (k + 1) ≤ 2 ^ 17 →
          |2 * Real.pi * m / h| * (c_num * R_far * Mp / d ^ (k + 2) * t₀) ≤
            C_lo / (h * (d + ‖x - z‖) ^ (k + 1)) := fun k c_num hcn hle_c => by
        have h1 : c_num * R_far * Mp / d ^ (k + 2) * t₀ = (c_num / 2) * Mp / d ^ (k + 1) := by
          rw [ht_eq]; field_simp [hR_pos.ne', hd.ne']; ring
        rw [h1]
        have hpow : (d + ‖x - z‖) ^ (k + 1) ≤ 3 ^ (k + 1) * d ^ (k + 1) := by
          calc (d + ‖x - z‖) ^ (k + 1) ≤ (3 * d) ^ (k + 1) := pow_le_pow_left₀ hrx_pos.le hrx_le _
            _ = 3 ^ (k + 1) * d ^ (k + 1) := mul_pow _ _ _
        have hinv : 1 / d ^ (k + 1) ≤ 3 ^ (k + 1) / (d + ‖x - z‖) ^ (k + 1) := by
          rw [div_le_div_iff₀ (pow_pos hd _) (pow_pos hrx_pos _)]; linarith only [hpow]
        calc |2 * Real.pi * m / h| * ((c_num / 2) * Mp / d ^ (k + 1))
            ≤ (2 * Real.pi / h) * ((c_num / 2) * Mp * (3 ^ (k + 1) / (d + ‖x - z‖) ^ (k + 1))) := by
              refine mul_le_mul h2pm ?_ (by positivity) (by positivity)
              rw [div_eq_mul_inv (c_num / 2 * Mp), show (d ^ (k + 1))⁻¹ = 1 / d ^ (k + 1) by rw [one_div]]
              exact mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (2 * Real.pi * ((c_num * 3 ^ (k + 1) / 2) * Mp)) / (h * (d + ‖x - z‖) ^ (k + 1)) := by
              rw [mul_div_assoc', div_mul_div_comm]; ring
          _ ≤ C_lo / (h * (d + ‖x - z‖) ^ (k + 1)) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              have hmp_pos : 0 < Mp := by linarith only [hMp1]
              have hcoeff : c_num * 3 ^ (k + 1) / 2 ≤ 2 ^ 16 := by linarith only [hle_c]
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ 2 * Real.pi)) hmp_pos.le
              linarith only [this, hClo_ge]
      have k0 := hstep 0 16 (by norm_num) (by norm_num); simp only [zero_add, pow_one] at k0
      have k1 := hstep 1 48 (by norm_num) (by norm_num)
      have k2 := hstep 2 128 (by norm_num) (by norm_num)
      have k3 := hstep 3 320 (by norm_num) (by norm_num)
      exact ⟨hM.1.trans k0, hM.2.1.trans k1, hM.2.2.1.trans k1,
        hM.2.2.2.1.trans k2, hM.2.2.2.2.1.trans k2, hM.2.2.2.2.2.1.trans k2, hM.2.2.2.2.2.2.1.trans k2,
        hM.2.2.2.2.2.2.2.1.trans k3, hM.2.2.2.2.2.2.2.2.1.trans k3, hM.2.2.2.2.2.2.2.2.2.1.trans k3, hM.2.2.2.2.2.2.2.2.2.2.1.trans k3,
        hM.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, hM.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans k3⟩
    exact ⟨finish_lo hlo_cd.1 fun p hp => (hpt_ker p hp).1, finish_lo hlo_cd.2 fun p hp => (hpt_ker p hp).2⟩

/-- Universal `C^3` derivative bounds for `wHi1, wHi2` on all of `ℂ`. -/
private lemma c3Bound_wHi :
    ∃ C_hi : ℝ, 1 ≤ C_hi ∧
      ∀ {z z_far : ℂ} {d r_far h m : ℝ}, 0 < d → 0 < r_far → d ≤ r_far / 8 →
        ‖z_far - z‖ ≤ 64 * r_far → 0 < h → |m| ≤ 1 →
        ∀ x : ℂ,
          C3BoundAt (wHi1 z d z_far r_far h m) x
            (C_hi / (h * (d + ‖x - z‖))) (C_hi / (h * (d + ‖x - z‖) ^ 2))
            (C_hi / (h * (d + ‖x - z‖) ^ 3)) (C_hi / (h * (d + ‖x - z‖) ^ 4)) ∧
          C3BoundAt (wHi2 z d z_far r_far h m) x
            (C_hi / (h * (d + ‖x - z‖))) (C_hi / (h * (d + ‖x - z‖) ^ 2))
            (C_hi / (h * (d + ‖x - z‖) ^ 3)) (C_hi / (h * (d + ‖x - z‖) ^ 4)) := by
  obtain ⟨Mxi, hMxi1, hMxi⟩ := exists_c3_bounds_of_support (R := 1) contDiff_phiDisc fun u hu => phiDisc_zero_of_ge hu.le
  let C_hi : ℝ := max 1 (2 * Real.pi * (10 ^ 13 * Mxi))
  have hChi_ge : 2 * Real.pi * (10 ^ 13 * Mxi) ≤ C_hi := le_max_right _ _
  refine ⟨C_hi, le_max_left _ _, fun {z z_far d r_far h m} hd hr hdr hzf_hi hh hm x => ?_⟩
  set t₀ := tSplit d r_far
  set R_far : ℝ := 65 * r_far
  have ht_pos : 0 < t₀ := by dsimp [t₀, tSplit]; positivity
  have ht_eq : t₀ = d / (2 * R_far) := by dsimp [t₀, tSplit, R_far]; ring
  have ht_le : t₀ ≤ 1 / 2 := by
    dsimp [t₀, tSplit]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 130 * r_far)]; linarith only [hdr, hr]
  have hR_pos : 0 < R_far := by dsimp [R_far]; positivity
  have hrx_pos : 0 < d + ‖x - z‖ := by linarith only [hd, norm_nonneg (x - z)]
  have h2pm : |2 * Real.pi * m / h| ≤ 2 * Real.pi / h := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hh]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hm) hh.le
  have hKhi_c : IsCompact (Set.Icc t₀ 1 ×ˢ Metric.closedBall z d) :=
    isCompact_Icc.prod (isCompact_closedBall z d)
  have hKhi_m : MeasurableSet (Set.Icc t₀ 1 ×ˢ Metric.closedBall z d) :=
    measurableSet_Icc.prod measurableSet_closedBall
  have hKhi_fin : volume (Set.Icc t₀ 1 ×ˢ Metric.closedBall z d) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne (measure_closedBall_lt_top (μ := volume)).ne
  have hKhi_sub : Set.Icc t₀ 1 ×ˢ Metric.closedBall z d ⊆ Set.Ioo (t₀ / 2) 2 ×ˢ Set.univ :=
    fun p hp => ⟨⟨by linarith only [hp.1.1, ht_pos], by linarith only [hp.1.2]⟩, Set.mem_univ _⟩
  have hhi_cd := contDiffOn_wHiKer z z_far hd hr
  let t_min : ℝ := max t₀ ((d + ‖x - z‖) / (6 * R_far))
  have htmin_pos : 0 < t_min := lt_of_lt_of_le ht_pos (le_max_left _ _)
  have hpt_hi_ker : ∀ p ∈ Set.Icc t₀ 1 ×ˢ Metric.closedBall z d,
      C3BoundAt (fun u => wHiKer1 z d z_far r_far u p) x
        ((if t_min ≤ p.1 then 260 * Mxi / r_far * p.1⁻¹ ^ 2 else 0) * pDens z d p.2)
        ((if t_min ≤ p.1 then 265 * Mxi / r_far ^ 2 * p.1⁻¹ ^ 3 else 0) * pDens z d p.2)
        ((if t_min ≤ p.1 then 270 * Mxi / r_far ^ 3 * p.1⁻¹ ^ 4 else 0) * pDens z d p.2)
        ((if t_min ≤ p.1 then 275 * Mxi / r_far ^ 4 * p.1⁻¹ ^ 5 else 0) * pDens z d p.2) ∧
      C3BoundAt (fun u => wHiKer2 z d z_far r_far u p) x
        ((if t_min ≤ p.1 then 260 * Mxi / r_far * p.1⁻¹ ^ 2 else 0) * pDens z d p.2)
        ((if t_min ≤ p.1 then 265 * Mxi / r_far ^ 2 * p.1⁻¹ ^ 3 else 0) * pDens z d p.2)
        ((if t_min ≤ p.1 then 270 * Mxi / r_far ^ 3 * p.1⁻¹ ^ 4 else 0) * pDens z d p.2)
        ((if t_min ≤ p.1 then 275 * Mxi / r_far ^ 4 * p.1⁻¹ ^ 5 else 0) * pDens z d p.2) := fun p hp => by
    have htp : 0 < p.1 := lt_of_lt_of_le ht_pos hp.1.1
    have ha_d : ‖p.2 - z‖ ≤ d := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2
    by_cases hlt_t : p.1 < t_min
    · have hnot : ¬ t_min ≤ p.1 := not_le.mpr hlt_t
      have hgt_r : r_far < ‖(x - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ) - z_far‖ := by
        have hlt2 : p.1 < (d + ‖x - z‖) / (6 * R_far) :=
          (lt_max_iff.mp hlt_t).resolve_left (not_lt.mpr hp.1.1)
        have h6t : 6 * R_far * p.1 < d + ‖x - z‖ := by
          rw [lt_div_iff₀ (by positivity)] at hlt2; linarith only [hlt2]
        have hne_c : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp.ne'
        have hrew : (x - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ) - z_far =
            ((x - z) - ((1 - p.1 : ℝ) : ℂ) * (p.2 - z) - (p.1 : ℂ) * (z_far - z)) / (p.1 : ℂ) := by
          rw [div_sub' hne_c]; congr 1; push_cast; ring
        rw [hrew, norm_div, Complex.norm_of_nonneg htp.le, lt_div_iff₀ htp]
        have h1 : ‖((1 - p.1 : ℝ) : ℂ) * (p.2 - z)‖ ≤ d := by
          rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hp.1.2)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [htp])).trans ha_d
        have h2 : ‖(p.1 : ℂ) * (z_far - z)‖ ≤ 64 * r_far * p.1 := by
          rw [norm_mul, Complex.norm_of_nonneg htp.le]
          exact (mul_le_mul_of_nonneg_left hzf_hi htp.le).trans_eq (by ring)
        have h3 : ‖x - z‖ - d - 64 * (r_far * p.1) ≤ ‖(x - z) - ((1 - p.1 : ℝ) : ℂ) * (p.2 - z) - (p.1 : ℂ) * (z_far - z)‖ := by
          have t1 := norm_sub_norm_le ((x - z) - ((1 - p.1 : ℝ) : ℂ) * (p.2 - z)) ((p.1 : ℂ) * (z_far - z))
          have t2 := norm_sub_norm_le (x - z) (((1 - p.1 : ℝ) : ℂ) * (p.2 - z))
          have h2' : ‖(p.1 : ℂ) * (z_far - z)‖ ≤ 64 * (r_far * p.1) := by linarith only [h2, show 64 * r_far * p.1 = 64 * (r_far * p.1) by ring]
          linarith only [t1, t2, h1, h2']
        have hd_le_2t : 2 * d ≤ 260 * (r_far * p.1) := by
          have := mul_le_mul_of_nonneg_left hp.1.1 (by positivity : 0 ≤ 4 * R_far)
          rw [ht_eq] at this
          have h4 : 4 * R_far * (d / (2 * R_far)) = 2 * d := by field_simp [hR_pos.ne']; ring
          have h5 : 4 * R_far * p.1 = 260 * (r_far * p.1) := by dsimp [R_far]; ring
          linarith only [this, h4, h5]
        have h6t' : 390 * (r_far * p.1) < d + ‖x - z‖ := by
          have h5 : 6 * R_far * p.1 = 390 * (r_far * p.1) := by dsimp [R_far]; ring
          linarith only [h6t, h5]
        have hrp_pos : 0 < r_far * p.1 := mul_pos hr htp
        linarith only [h3, h6t', hd_le_2t, hrp_pos]
      have hopen : IsOpen {u : ℂ | r_far < ‖(u - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ) - z_far‖} :=
        isOpen_lt continuous_const (((continuous_id.sub continuous_const).div_const _).sub continuous_const).norm
      have hev1 : (fun u => wHiKer1 z d z_far r_far u p) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hopen.mem_nhds hgt_r) fun u hu => by
          dsimp [wHiKer1]; rw [xiDens_zero_of_ge hr (show r_far < _ from hu).le]; ring
      have hev2 : (fun u => wHiKer2 z d z_far r_far u p) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hopen.mem_nhds hgt_r) fun u hu => by
          dsimp [wHiKer2]; rw [xiDens_zero_of_ge hr (show r_far < _ from hu).le]; ring
      have hcz : ∀ f : ℂ → ℝ, (f =ᶠ[𝓝 x] 0) → C3BoundAt f x 0 0 0 0 := fun f hf => by
        have h1x : dx f =ᶠ[𝓝 x] 0 := hf.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
        have h1y : dy f =ᶠ[𝓝 x] 0 := hf.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
        have h2xx : dx (dx f) =ᶠ[𝓝 x] 0 := h1x.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
        have h2xy : dx (dy f) =ᶠ[𝓝 x] 0 := h1y.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
        have h2yx : dy (dx f) =ᶠ[𝓝 x] 0 := h1x.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
        have h2yy : dy (dy f) =ᶠ[𝓝 x] 0 := h1y.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
        dsimp only [C3BoundAt]
        rw [hf.self_of_nhds, h1x.self_of_nhds, h1y.self_of_nhds,
            h2xx.self_of_nhds, h2xy.self_of_nhds, h2yx.self_of_nhds, h2yy.self_of_nhds,
            dx_zero_of_ev_zero h2xx, dx_zero_of_ev_zero h2xy, dx_zero_of_ev_zero h2yx, dx_zero_of_ev_zero h2yy,
            dy_zero_of_ev_zero h2xx, dy_zero_of_ev_zero h2xy, dy_zero_of_ev_zero h2yx, dy_zero_of_ev_zero h2yy]
        simp
      simp only [ite_eq_right hnot, zero_mul]
      exact ⟨hcz _ hev1, hcz _ hev2⟩
    · have hge_t : t_min ≤ p.1 := not_lt.mp hlt_t
      simp only [ite_eq_left hge_t]
      by_cases hfar_xi : r_far < ‖(x - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ) - z_far‖
      · have hopen : IsOpen {u : ℂ | r_far < ‖(u - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ) - z_far‖} :=
          isOpen_lt continuous_const (((continuous_id.sub continuous_const).div_const _).sub continuous_const).norm
        have hev1 : (fun u => wHiKer1 z d z_far r_far u p) =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem (hopen.mem_nhds hfar_xi) fun u hu => by
            dsimp [wHiKer1]; rw [xiDens_zero_of_ge hr (show r_far < _ from hu).le]; ring
        have hev2 : (fun u => wHiKer2 z d z_far r_far u p) =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem (hopen.mem_nhds hfar_xi) fun u hu => by
            dsimp [wHiKer2]; rw [xiDens_zero_of_ge hr (show r_far < _ from hu).le]; ring
        have hcz : ∀ f : ℂ → ℝ, (f =ᶠ[𝓝 x] 0) →
            C3BoundAt f x
              (260 * Mxi / r_far * p.1⁻¹ ^ 2 * pDens z d p.2)
              (265 * Mxi / r_far ^ 2 * p.1⁻¹ ^ 3 * pDens z d p.2)
              (270 * Mxi / r_far ^ 3 * p.1⁻¹ ^ 4 * pDens z d p.2)
              (275 * Mxi / r_far ^ 4 * p.1⁻¹ ^ 5 * pDens z d p.2) := fun f hf => by
          have h1x : dx f =ᶠ[𝓝 x] 0 := hf.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
          have h1y : dy f =ᶠ[𝓝 x] 0 := hf.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
          have h2xx : dx (dx f) =ᶠ[𝓝 x] 0 := h1x.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
          have h2xy : dx (dy f) =ᶠ[𝓝 x] 0 := h1y.eventually_nhds.mono fun w hw => dx_zero_of_ev_zero hw
          have h2yx : dy (dx f) =ᶠ[𝓝 x] 0 := h1x.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
          have h2yy : dy (dy f) =ᶠ[𝓝 x] 0 := h1y.eventually_nhds.mono fun w hw => dy_zero_of_ev_zero hw
          dsimp only [C3BoundAt]
          rw [hf.self_of_nhds, h1x.self_of_nhds, h1y.self_of_nhds,
              h2xx.self_of_nhds, h2xy.self_of_nhds, h2yx.self_of_nhds, h2yy.self_of_nhds,
              dx_zero_of_ev_zero h2xx, dx_zero_of_ev_zero h2xy, dx_zero_of_ev_zero h2yx, dx_zero_of_ev_zero h2yy,
              dy_zero_of_ev_zero h2xx, dy_zero_of_ev_zero h2xy, dy_zero_of_ev_zero h2yx, dy_zero_of_ev_zero h2yy]
          simp only [Pi.zero_apply, abs_zero]
          have hpd := pDens_nonneg z d p.2
          have hmx : 0 ≤ Mxi := by linarith only [hMxi1]
          refine ⟨by positivity, by positivity, by positivity,
            by positivity, by positivity, by positivity, by positivity,
            by positivity, by positivity, by positivity, by positivity,
            by positivity, by positivity, by positivity, by positivity⟩
        exact ⟨hcz _ hev1, hcz _ hev2⟩
      · have hnear : ‖(x - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ) - z_far‖ ≤ r_far := not_lt.mp hfar_xi
        have hxa : ‖x - p.2‖ ≤ 260 * r_far * p.1 := by
          let b := (x - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ)
          have hxb_eq : x - p.2 = (p.1 : ℂ) * (b - p.2) := by
            dsimp only [b]; rw [mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr htp.ne')]; push_cast; ring
          have hba : ‖b - p.2‖ ≤ 260 * r_far := by
            have t1 : ‖b - p.2‖ ≤ ‖b - z_far‖ + ‖z_far - z‖ + ‖p.2 - z‖ := by
              calc ‖b - p.2‖ = ‖(b - z_far) + (z_far - z) - (p.2 - z)‖ := by congr 1; ring
                _ ≤ ‖(b - z_far) + (z_far - z)‖ + ‖p.2 - z‖ := norm_sub_le _ _
                _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
            linarith only [t1, hnear, hzf_hi, ha_d, hdr, hr]
          rw [hxb_eq, norm_mul, Complex.norm_of_nonneg htp.le]
          exact (mul_le_mul_of_nonneg_left hba htp.le).trans_eq (by ring)
        let a_sc : ℝ := (p.1 * r_far)⁻¹
        have ha_pos : 0 < a_sc := by dsimp [a_sc]; positivity
        let c_sh : ℂ := -(((1 - p.1 : ℝ) : ℂ) * p.2 / (p.1 : ℂ) + z_far) / (r_far : ℂ)
        have harg_eq : ∀ u : ℂ, ((u - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ) - z_far) / (r_far : ℂ) = a_sc • u + c_sh := fun u => by
          rw [Complex.real_smul]; dsimp only [a_sc, c_sh]
          have hne1 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp.ne'
          have hner : (r_far : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
          rw [Complex.ofReal_inv, Complex.ofReal_mul]
          field_simp [hne1, hner]; ring
        have hxi_eq : (fun u => xiDens z_far r_far ((u - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ))) =
            fun u => r_far⁻¹ ^ 2 * phiDisc (a_sc • u + c_sh) := funext fun u => by
          dsimp only [xiDens]; rw [harg_eq u]; ring
        have hφ_cd : ContDiff ℝ smTop (fun u => phiDisc (a_sc • u + c_sh)) :=
          contDiff_phiDisc.comp (((contDiff_const (c := a_sc)).smul contDiff_id).add contDiff_const)
        have hxi_c3 := c3Bound_const_mul hφ_cd (r_far⁻¹ ^ 2)
          (c3Bound_affine_comp contDiff_phiDisc ha_pos.le c_sh x (hMxi _))
        rw [← hxi_eq] at hxi_c3
        have hxi_cd : ContDiff ℝ smTop (fun u => xiDens z_far r_far ((u - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ))) := by
          rw [hxi_eq]; exact contDiff_const.mul hφ_cd
        have hmono : ∀ {f : ℂ → ℝ} {A0 A1 A2 A3 B0 B1 B2 B3 : ℝ},
            C3BoundAt f x A0 A1 A2 A3 → A0 ≤ B0 → A1 ≤ B1 → A2 ≤ B2 → A3 ≤ B3 → C3BoundAt f x B0 B1 B2 B3 :=
          fun h k0 k1 k2 k3 => ⟨h.1.trans k0, h.2.1.trans k1, h.2.2.1.trans k1,
            h.2.2.2.1.trans k2, h.2.2.2.2.1.trans k2, h.2.2.2.2.2.1.trans k2, h.2.2.2.2.2.2.1.trans k2,
            h.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.2.1.trans k3,
            h.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans k3⟩
        have hxi_c3' : C3BoundAt (fun u => xiDens z_far r_far ((u - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ))) x
            (Mxi / r_far ^ 2) (Mxi / r_far ^ 3 * p.1⁻¹) (Mxi / r_far ^ 4 * p.1⁻¹ ^ 2) (Mxi / r_far ^ 5 * p.1⁻¹ ^ 3) :=
          hmono hxi_c3
            (by rw [abs_of_pos (by positivity)]; ring_nf; rfl)
            (by dsimp [a_sc]; rw [abs_of_pos (by positivity)]; field_simp [hr.ne', htp.ne']; ring_nf; rfl)
            (by dsimp [a_sc]; rw [abs_of_pos (by positivity)]; field_simp [hr.ne', htp.ne']; ring_nf; rfl)
            (by dsimp [a_sc]; rw [abs_of_pos (by positivity)]; field_simp [hr.ne', htp.ne']; ring_nf; rfl)
        have hprod_finish : ∀ {L : ℂ → ℝ}, ContDiff ℝ smTop L → C3BoundAt L x (260 * r_far * p.1) 1 0 0 →
            C3BoundAt (fun u => (pDens z d p.2 / p.1 ^ 3) * (L u * xiDens z_far r_far ((u - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ)))) x
              (260 * Mxi / r_far * p.1⁻¹ ^ 2 * pDens z d p.2)
              (265 * Mxi / r_far ^ 2 * p.1⁻¹ ^ 3 * pDens z d p.2)
              (270 * Mxi / r_far ^ 3 * p.1⁻¹ ^ 4 * pDens z d p.2)
              (275 * Mxi / r_far ^ 4 * p.1⁻¹ ^ 5 * pDens z d p.2) := fun hL hLb => by
          have hm1 := c3Bound_mul_prod hL hxi_cd (by positivity) zero_le_one le_rfl le_rfl
            (by positivity) (by positivity) (by positivity) (by positivity) hLb hxi_c3'
          have hm2 := c3Bound_const_mul (hL.mul hxi_cd) (pDens z d p.2 / p.1 ^ 3) hm1
          have habs_c : |pDens z d p.2 / p.1 ^ 3| = pDens z d p.2 / p.1 ^ 3 :=
            abs_of_nonneg (div_nonneg (pDens_nonneg _ _ _) (pow_nonneg htp.le 3))
          have hpd := pDens_nonneg z d p.2
          have hmx : 0 ≤ Mxi := by linarith only [hMxi1]
          refine hmono hm2 ?_ ?_ ?_ ?_
          · rw [habs_c]; field_simp [hr.ne', htp.ne']; exact le_rfl
          · rw [habs_c]
            have heq1 : pDens z d p.2 / p.1 ^ 3 * (1 * (Mxi / r_far ^ 2) + 260 * r_far * p.1 * (Mxi / r_far ^ 3 * p.1⁻¹)) =
                261 * (Mxi / r_far ^ 2 * p.1⁻¹ ^ 3 * pDens z d p.2) := by field_simp [hr.ne', htp.ne']; ring
            rw [heq1, show 265 * Mxi / r_far ^ 2 * p.1⁻¹ ^ 3 * pDens z d p.2 =
                265 * (Mxi / r_far ^ 2 * p.1⁻¹ ^ 3 * pDens z d p.2) by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          · rw [habs_c]
            have heq2 : pDens z d p.2 / p.1 ^ 3 * (0 * (Mxi / r_far ^ 2) + 2 * 1 * (Mxi / r_far ^ 3 * p.1⁻¹) + 260 * r_far * p.1 * (Mxi / r_far ^ 4 * p.1⁻¹ ^ 2)) =
                262 * (Mxi / r_far ^ 3 * p.1⁻¹ ^ 4 * pDens z d p.2) := by field_simp [hr.ne', htp.ne']; ring
            rw [heq2, show 270 * Mxi / r_far ^ 3 * p.1⁻¹ ^ 4 * pDens z d p.2 =
                270 * (Mxi / r_far ^ 3 * p.1⁻¹ ^ 4 * pDens z d p.2) by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          · rw [habs_c]
            have heq3 : pDens z d p.2 / p.1 ^ 3 * (0 * (Mxi / r_far ^ 2) + 3 * 0 * (Mxi / r_far ^ 3 * p.1⁻¹) + 3 * 1 * (Mxi / r_far ^ 4 * p.1⁻¹ ^ 2) + 260 * r_far * p.1 * (Mxi / r_far ^ 5 * p.1⁻¹ ^ 3)) =
                263 * (Mxi / r_far ^ 4 * p.1⁻¹ ^ 5 * pDens z d p.2) := by field_simp [hr.ne', htp.ne']; ring
            rw [heq3, show 275 * Mxi / r_far ^ 4 * p.1⁻¹ ^ 5 * pDens z d p.2 =
                275 * (Mxi / r_far ^ 4 * p.1⁻¹ ^ 5 * pDens z d p.2) by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        have hre_eq : (fun u => wHiKer1 z d z_far r_far u p) =
            fun u => (pDens z d p.2 / p.1 ^ 3) * ((u.re - p.2.re) * xiDens z_far r_far ((u - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ))) :=
          funext fun u => by dsimp [wHiKer1]; ring
        have him_eq : (fun u => wHiKer2 z d z_far r_far u p) =
            fun u => (pDens z d p.2 / p.1 ^ 3) * ((u.im - p.2.im) * xiDens z_far r_far ((u - ((1 - p.1 : ℝ) : ℂ) * p.2) / (p.1 : ℂ))) :=
          funext fun u => by dsimp [wHiKer2]; ring
        rw [hre_eq, him_eq]
        exact ⟨hprod_finish (Complex.reCLM.contDiff.sub contDiff_const) (hmono (c3Bound_re_sub p.2 x) hxa le_rfl le_rfl le_rfl),
               hprod_finish (Complex.imCLM.contDiff.sub contDiff_const) (hmono (c3Bound_im_sub p.2 x) hxa le_rfl le_rfl le_rfl)⟩
  have hpow_int : ∀ (k : ℕ) (c_k : ℝ), 0 ≤ c_k →
      IntegrableOn (fun p : ℝ × ℂ => (if t_min ≤ p.1 then c_k * p.1⁻¹ ^ (k + 2) else 0) * pDens z d p.2)
        (Set.Icc t₀ 1 ×ˢ Metric.closedBall z d) ∧
      ∫ p in Set.Icc t₀ 1 ×ˢ Metric.closedBall z d,
        (if t_min ≤ p.1 then c_k * p.1⁻¹ ^ (k + 2) else 0) * pDens z d p.2 ≤
        c_k * t_min⁻¹ ^ (k + 1) := fun k c_k hck => by
    have h1d_i : IntegrableOn (fun t : ℝ => if t_min ≤ t then c_k * t⁻¹ ^ (k + 2) else 0) (Set.Icc t₀ 1) := by
      have hdom : IntegrableOn (fun _ : ℝ => c_k * t₀⁻¹ ^ (k + 2)) (Set.Icc t₀ 1) :=
        integrableOn_const measure_Icc_lt_top.ne
      have hmeas : Measurable (fun t : ℝ => if t_min ≤ t then c_k * t⁻¹ ^ (k + 2) else 0) :=
        Measurable.ite (measurableSet_Ici) ((measurable_id.inv.pow_const _).const_mul _) measurable_const
      refine hdom.mono' hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
      rw [Real.norm_eq_abs]
      split_ifs with h
      · rw [abs_of_nonneg (by have : 0 < t := lt_of_lt_of_le ht_pos ht.1; positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have : 0 < t := lt_of_lt_of_le ht_pos ht.1; positivity)
          (inv_anti₀ ht_pos ht.1) _) hck
      · rw [abs_zero]; positivity
    have hp_i : IntegrableOn (pDens z d) (Metric.closedBall z d) :=
      (contDiff_pDens z d).continuous.continuousOn.integrableOn_compact (isCompact_closedBall z d)
    refine ⟨by rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict]; exact h1d_i.mul_prod hp_i, ?_⟩
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul (μ := volume) (ν := volume) (f := fun t : ℝ => if t_min ≤ t then c_k * t⁻¹ ^ (k + 2) else 0) (g := pDens z d)]
    have hp_tot : ∫ a in Metric.closedBall z d, pDens z d a = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha =>
        pDens_zero_of_ge hd (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using ha)).le]
      exact integral_pDens z hd
    rw [hp_tot, mul_one]
    by_cases ht1 : 1 < t_min
    · have hz : ∫ t in Set.Icc t₀ 1, (if t_min ≤ t then c_k * t⁻¹ ^ (k + 2) else 0) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => ite_eq_right (by linarith only [ht.2, ht1])
      rw [hz]; positivity
    · have ht1' : t_min ≤ 1 := not_lt.mp ht1
      have hrew : ∫ t in Set.Icc t₀ 1, (if t_min ≤ t then c_k * t⁻¹ ^ (k + 2) else 0) =
          ∫ t in Set.Icc t_min 1, c_k * t⁻¹ ^ (k + 2) := by
        have hsub : Set.Icc t_min 1 ⊆ Set.Icc t₀ 1 := fun t ht => ⟨(le_max_left _ _).trans ht.1, ht.2⟩
        have hfn : ∀ t ∈ Set.Icc t₀ 1,
            (if t_min ≤ t then c_k * t⁻¹ ^ (k + 2) else 0) =
            (Set.Icc t_min 1).indicator (fun s => c_k * s⁻¹ ^ (k + 2)) t := fun t ht => by
          by_cases h : t_min ≤ t
          · rw [ite_eq_left h, Set.indicator_of_mem (s := Set.Icc t_min 1) ⟨h, ht.2⟩]
          · rw [ite_eq_right h, Set.indicator_of_notMem (s := Set.Icc t_min 1) fun hm => h hm.1]
        rw [setIntegral_congr_fun measurableSet_Icc hfn, setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_right.mpr hsub]
      rw [hrew, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht1',
          intervalIntegral.integral_const_mul]
      have hftc : ∫ t in t_min..1, t⁻¹ ^ (k + 2) =
          (t_min⁻¹ ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℝ) := by
        let F : ℝ → ℝ := fun t => -(t⁻¹ ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)
        have hder : ∀ t ∈ Set.uIcc t_min 1, HasDerivAt F (t⁻¹ ^ (k + 2)) t := fun t ht => by
          rw [Set.uIcc_of_le ht1'] at ht
          have htp' : 0 < t := lt_of_lt_of_le htmin_pos ht.1
          have hd1 : HasDerivAt (fun s : ℝ => s⁻¹ ^ (k + 1))
              (((k + 1 : ℕ) : ℝ) * t⁻¹ ^ k * (-(t ^ 2)⁻¹)) t := by
            refine ((((hasDerivAt_id t).inv htp'.ne').pow (k + 1)).congr_of_eventuallyEq
              (Eventually.of_forall fun s => by simp only [Pi.pow_apply, Pi.inv_apply, id_eq])).congr_deriv ?_
            simp only [Pi.inv_apply, id_eq, Nat.add_one_sub_one, neg_div, one_div]
          have hd2 := (hd1.neg).div_const ((k + 1 : ℕ) : ℝ)
          refine hd2.congr_deriv ?_
          have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          rw [show t⁻¹ ^ (k + 2) = t⁻¹ ^ k * (t ^ 2)⁻¹ by rw [inv_pow, inv_pow, ← mul_inv, ← pow_add]]
          field_simp [hk_ne, htp'.ne']
        have hcont : ContinuousOn (fun t : ℝ => t⁻¹ ^ (k + 2)) (Set.uIcc t_min 1) :=
          ((continuousOn_id.inv₀ fun t ht => by
            rw [Set.uIcc_of_le ht1'] at ht; dsimp only [id]; linarith only [ht.1, htmin_pos]).pow _)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
        dsimp [F]; ring
      rw [hftc]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hle1 : (t_min⁻¹ ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℝ) ≤ t_min⁻¹ ^ (k + 1) := by
        have h1 : t_min⁻¹ ^ (k + 1) - 1 ≤ t_min⁻¹ ^ (k + 1) := by linarith
        calc _ ≤ t_min⁻¹ ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ t_min⁻¹ ^ (k + 1) := div_le_self (by positivity) hk1
      exact mul_le_mul_of_nonneg_left hle1 hck
  have finish_hi : ∀ {f : ℂ → (ℝ × ℂ) → ℝ},
      ContDiffOn ℝ smTop (fun q : ℂ × (ℝ × ℂ) => f q.1 q.2) (Set.univ ×ˢ (Set.Ioo (t₀ / 2) 2 ×ˢ Set.univ)) →
      (∀ p ∈ Set.Icc t₀ 1 ×ˢ Metric.closedBall z d,
        C3BoundAt (fun u => f u p) x
          ((if t_min ≤ p.1 then 260 * Mxi / r_far * p.1⁻¹ ^ 2 else 0) * pDens z d p.2)
          ((if t_min ≤ p.1 then 265 * Mxi / r_far ^ 2 * p.1⁻¹ ^ 3 else 0) * pDens z d p.2)
          ((if t_min ≤ p.1 then 270 * Mxi / r_far ^ 3 * p.1⁻¹ ^ 4 else 0) * pDens z d p.2)
          ((if t_min ≤ p.1 then 275 * Mxi / r_far ^ 4 * p.1⁻¹ ^ 5 else 0) * pDens z d p.2)) →
      C3BoundAt (fun u => -(2 * Real.pi * m / h) * ∫ p in Set.Icc t₀ 1 ×ˢ Metric.closedBall z d, f u p) x
        (C_hi / (h * (d + ‖x - z‖))) (C_hi / (h * (d + ‖x - z‖) ^ 2))
        (C_hi / (h * (d + ‖x - z‖) ^ 3)) (C_hi / (h * (d + ‖x - z‖) ^ 4)) := fun hf hpt => by
    have hi0 := hpow_int 0 (260 * Mxi / r_far) (by positivity)
    have hi1 := hpow_int 1 (265 * Mxi / r_far ^ 2) (by positivity)
    have hi2 := hpow_int 2 (270 * Mxi / r_far ^ 3) (by positivity)
    have hi3 := hpow_int 3 (275 * Mxi / r_far ^ 4) (by positivity)
    have hI := c3Bound_param_integral hKhi_c hKhi_m hKhi_fin (isOpen_Ioo.prod isOpen_univ) hKhi_sub hf
      hi0.1 hi1.1 hi2.1 hi3.1 hpt
    have hcd_I := (param_setIntegral_smooth hKhi_c hKhi_m hKhi_fin (isOpen_Ioo.prod isOpen_univ) hKhi_sub hf).1
    have hM := c3Bound_const_mul hcd_I (-(2 * Real.pi * m / h)) hI
    have hinv_tmin : t_min⁻¹ ≤ 6 * R_far / (d + ‖x - z‖) := by
      have h1 : (d + ‖x - z‖) / (6 * R_far) ≤ t_min := le_max_right _ _
      have h2 := inv_anti₀ (div_pos hrx_pos (by positivity)) h1
      rwa [inv_div] at h2
    have hstep : ∀ (k : ℕ) (c_num : ℝ) (I_val : ℝ), 0 ≤ c_num → c_num ≤ 300 → k ≤ 3 →
        I_val ≤ (c_num * Mxi / r_far ^ (k + 1)) * t_min⁻¹ ^ (k + 1) →
        |-(2 * Real.pi * m / h)| * I_val ≤ C_hi / (h * (d + ‖x - z‖) ^ (k + 1)) := fun k c_num I_val hcn hcle hk hI_le => by
      rw [abs_neg]
      have hpow : t_min⁻¹ ^ (k + 1) ≤ (6 * 65 * r_far / (d + ‖x - z‖)) ^ (k + 1) := by
        have : 6 * R_far / (d + ‖x - z‖) = 6 * 65 * r_far / (d + ‖x - z‖) := by dsimp [R_far]; ring
        exact pow_le_pow_left₀ (by positivity) (this ▸ hinv_tmin) _
      have hbound : (c_num * Mxi / r_far ^ (k + 1)) * t_min⁻¹ ^ (k + 1) ≤
          (c_num * 390 ^ (k + 1) * Mxi) / (d + ‖x - z‖) ^ (k + 1) := by
        calc _ ≤ (c_num * Mxi / r_far ^ (k + 1)) * (6 * 65 * r_far / (d + ‖x - z‖)) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (c_num * 390 ^ (k + 1) * Mxi) / (d + ‖x - z‖) ^ (k + 1) := by
              rw [div_pow, show (6 * 65 * r_far : ℝ) = 390 * r_far by ring, mul_pow]
              field_simp [hr.ne']
      have h390 : c_num * 390 ^ (k + 1) ≤ 10 ^ 13 := by
        have hp : (390 : ℝ) ^ (k + 1) ≤ 390 ^ 4 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h1 : c_num * 390 ^ (k + 1) ≤ 300 * 390 ^ 4 :=
          mul_le_mul hcle hp (by positivity) (by norm_num)
        have hnum : (300 : ℝ) * 390 ^ 4 ≤ 10 ^ 13 := by norm_num
        linarith only [h1, hnum]
      calc |2 * Real.pi * m / h| * I_val
          ≤ (2 * Real.pi / h) * ((c_num * 390 ^ (k + 1) * Mxi) / (d + ‖x - z‖) ^ (k + 1)) := by
            by_cases hI_nn : 0 ≤ I_val
            · exact mul_le_mul h2pm (hI_le.trans hbound) hI_nn (by positivity)
            · exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (le_of_not_ge hI_nn)).trans (by positivity)
        _ = (2 * Real.pi * (c_num * 390 ^ (k + 1) * Mxi)) / (h * (d + ‖x - z‖) ^ (k + 1)) := by
            rw [div_mul_div_comm]
        _ ≤ C_hi / (h * (d + ‖x - z‖) ^ (k + 1)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hmx : 0 < Mxi := by linarith only [hMxi1]
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h390 (by positivity : 0 ≤ 2 * Real.pi)) hmx.le
            linarith only [this, hChi_ge]
    have k0 := hstep 0 260 _ (by norm_num) (by norm_num) (by norm_num)
      (by convert hi0.2 using 2; rw [zero_add, pow_one])
    rw [show (d + ‖x - z‖) ^ (0 + 1) = d + ‖x - z‖ by ring] at k0
    have k1 := hstep 1 265 _ (by norm_num) (by norm_num) (by norm_num) hi1.2
    have k2 := hstep 2 270 _ (by norm_num) (by norm_num) (by norm_num) hi2.2
    have k3 := hstep 3 275 _ (by norm_num) (by norm_num) (by norm_num) hi3.2
    exact ⟨hM.1.trans k0, hM.2.1.trans k1, hM.2.2.1.trans k1,
      hM.2.2.2.1.trans k2, hM.2.2.2.2.1.trans k2, hM.2.2.2.2.2.1.trans k2, hM.2.2.2.2.2.2.1.trans k2,
      hM.2.2.2.2.2.2.2.1.trans k3, hM.2.2.2.2.2.2.2.2.1.trans k3, hM.2.2.2.2.2.2.2.2.2.1.trans k3, hM.2.2.2.2.2.2.2.2.2.2.1.trans k3,
      hM.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, hM.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans k3, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans k3⟩
  exact ⟨finish_hi hhi_cd.1 fun p hp => (hpt_hi_ker p hp).1, finish_hi hhi_cd.2 fun p hp => (hpt_hi_ker p hp).2⟩

/-- Universal `C^3` derivative bounds for `w01, w02` on all of `ℂ`. -/
lemma c3Bound_w0 :
    ∃ C_w0 : ℝ, 1 ≤ C_w0 ∧
      ∀ {z z_far : ℂ} {d r_far h m : ℝ}, 0 < d → 0 < r_far → d ≤ r_far / 8 →
        ‖z_far - z‖ ≤ 64 * r_far → 0 < h → |m| ≤ 1 →
        ∀ x : ℂ,
          C3BoundAt (w01 z d z_far r_far h m) x
            (C_w0 / (h * (d + ‖x - z‖)))
            (C_w0 / (h * (d + ‖x - z‖) ^ 2))
            (C_w0 / (h * (d + ‖x - z‖) ^ 3))
            (C_w0 / (h * (d + ‖x - z‖) ^ 4)) ∧
          C3BoundAt (w02 z d z_far r_far h m) x
            (C_w0 / (h * (d + ‖x - z‖)))
            (C_w0 / (h * (d + ‖x - z‖) ^ 2))
            (C_w0 / (h * (d + ‖x - z‖) ^ 3))
            (C_w0 / (h * (d + ‖x - z‖) ^ 4)) := by
  obtain ⟨C_lo, hClo1, hlo⟩ := c3Bound_wLo
  obtain ⟨C_hi, hChi1, hhi⟩ := c3Bound_wHi
  refine ⟨C_lo + C_hi, by linarith only [hClo1, hChi1], fun {z z_far d r_far h m} hd hr hdr hzf_hi hh hm x => ?_⟩
  have hrx_pos : 0 < d + ‖x - z‖ := by linarith only [hd, norm_nonneg (x - z)]
  have hlo_bd := hlo hd hr hdr hzf_hi hh hm x
  have hhi_bd := hhi hd hr hdr hzf_hi hh hm x
  have hcd := contDiff_w0 (z := z) (z_far := z_far) (h := h) (m := m) hd hr hdr
  have hmono_sum : ∀ {f g : ℂ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ smTop g →
      C3BoundAt f x (C_lo / (h * (d + ‖x - z‖))) (C_lo / (h * (d + ‖x - z‖) ^ 2))
        (C_lo / (h * (d + ‖x - z‖) ^ 3)) (C_lo / (h * (d + ‖x - z‖) ^ 4)) →
      C3BoundAt g x (C_hi / (h * (d + ‖x - z‖))) (C_hi / (h * (d + ‖x - z‖) ^ 2))
        (C_hi / (h * (d + ‖x - z‖) ^ 3)) (C_hi / (h * (d + ‖x - z‖) ^ 4)) →
      C3BoundAt (fun u => f u + g u) x
        ((C_lo + C_hi) / (h * (d + ‖x - z‖))) ((C_lo + C_hi) / (h * (d + ‖x - z‖) ^ 2))
        ((C_lo + C_hi) / (h * (d + ‖x - z‖) ^ 3)) ((C_lo + C_hi) / (h * (d + ‖x - z‖) ^ 4)) := fun hf hg hb1 hb2 => by
    have hs := c3Bound_add hf hg hb1 hb2
    have hk : ∀ k : ℕ, C_lo / (h * (d + ‖x - z‖) ^ k) + C_hi / (h * (d + ‖x - z‖) ^ k) =
        (C_lo + C_hi) / (h * (d + ‖x - z‖) ^ k) := fun k => (add_div _ _ _).symm
    have k1 := hk 1; simp only [pow_one] at k1
    rw [k1, hk 2, hk 3, hk 4] at hs
    exact hs
  exact ⟨hmono_sum hcd.1 hcd.2.2.1 hlo_bd.1 hhi_bd.1, hmono_sum hcd.2.1 hcd.2.2.2.1 hlo_bd.2 hhi_bd.2⟩

end GeoSampleMI1
