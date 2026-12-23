import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1
import Conjectures.Bsd.ClosureHwRailExistenceGaussian

noncomputable section
open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
namespace FirstPowerScore

private def canonRail (d θ : ℝ) : Rail d θ where
  μ := volume.prod (gauss.prod gauss)
  marginal := (MeasurePreserving.id volume).prod measurePreserving_fst
  invariant := (measurePreserving_add_right volume d).prod
    (ClosureHwRailExistenceGaussianAux.rot_preserving θ)

private lemma canonStrip (d θ : ℝ) (s : Set ℝ) :
    (canonRail d θ).strip s = (volume.restrict s).prod (gauss.prod gauss) := by
  unfold Rail.strip canonRail
  rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (ℝ × ℝ)) by ext; simp,
    ← Measure.prod_restrict, Measure.restrict_univ]

private lemma payoff_inner (P : Palette) (X h φ : ℝ) (a : Two) :
    (∫ v : ℝ × ℝ, P.payoff X h a v.1 (rot φ v).1 ∂gauss.prod gauss) =
    P.fb X a.1 * P.fb X a.2 +
      h*(P.ff a * clipCov φ (P.C a.1) (P.C a.2)) +
      jitWeight X*(P.ff a * clipCov φ (P.C a.1 / jitter X) (P.C a.2 / jitter X)) := by
  have hm : Measurable (fun v : ℝ × ℝ => P.payoff X h a v.1 v.2) := by
    have := P.meas_payoff X h
    fun_prop
  have eq := int_map (pair_mp φ) (fun v : ℝ × ℝ => P.payoff X h a v.1 v.2) hm.aestronglyMeasurable
  change (∫ v : ℝ × ℝ, P.payoff X h a v.1 (rot φ v).1 ∂gauss.prod gauss) = _ at eq
  rw [eq]
  unfold Palette.payoff clipCov
  rw [integral_const_mul, integral_add _ ((clip_prod_int _ _).const_mul _),
    integral_add (integrable_const _) ((clip_prod_int _ _).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  · unfold Palette.fb Palette.ff; ring
  · exact (integrable_const _).add ((clip_prod_int _ _).const_mul _)

private lemma payoff_outer (P : Palette) (X h φ : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (b : ℝ → Two) (hb : Measurable b) :
    (∫ z : RailPoint, P.payoff X h (b z.1) z.2.1 (rot φ z.2).1 ∂μ.prod (gauss.prod gauss)) =
      (∫ z, P.fb X (b z).1 * P.fb X (b z).2 ∂μ) +
      h*(∫ z, P.ff (b z) * clipCov φ (P.C (b z).1) (P.C (b z).2) ∂μ) +
      jitWeight X*(∫ z, P.ff (b z) * clipCov φ (P.C (b z).1 / jitter X) (P.C (b z).2 / jitter X) ∂μ) := by
  have hm : Measurable (fun z : RailPoint => P.payoff X h (b z.1) z.2.1 (rot φ z.2).1) := by
    have := P.meas_payoff X h
    have := @measurable_rot
    fun_prop
  obtain ⟨B,hB⟩ := P.payoff_bdd X h
  have hi : Integrable (fun z : RailPoint => P.payoff X h (b z.1) z.2.1 (rot φ z.2).1)
      (μ.prod (gauss.prod gauss)) := intable_c hm.aestronglyMeasurable B (fun z => hB _ _ _)
  rw [integral_prod _ hi]
  simp_rw [payoff_inner]
  have hi1 : Integrable (fun z => P.fb X (b z).1 * P.fb X (b z).2) μ := by
    apply intable_c (c := (2*(bank X*2))*(2*(bank X*2)))
    · apply Measurable.aestronglyMeasurable
      have := P.meas_fb X
      fun_prop
    · intro z
      rw [abs_mul]
      exact mul_le_mul (P.abs_fb X _) (P.abs_fb X _) (abs_nonneg _) (by positivity [bank_nonneg X])
  have hi2 (t : ℝ) : Integrable (fun z => P.ff (b z)*clipCov φ (P.C (b z).1/t) (P.C (b z).2/t)) μ := by
    apply intable_c (c := (2*2)*2)
    · apply Measurable.aestronglyMeasurable
      have := P.meas_ff
      have := P.meas_C
      have := measurable_clipCov φ
      fun_prop
    · intro z
      rw [abs_mul,abs_of_pos (P.ff_pos _)]
      exact mul_le_mul (P.ff_le _) (clipCov_le _ _ _) (abs_nonneg _) (by norm_num)
  have hi3 : Integrable (fun z => P.ff (b z)*clipCov φ (P.C (b z).1) (P.C (b z).2)) μ := by
    simpa only [div_one] using hi2 1
  have ha : Integrable (fun z => P.fb X (b z).1 * P.fb X (b z).2 +
      h*(P.ff (b z)*clipCov φ (P.C (b z).1) (P.C (b z).2))) μ := hi1.add (hi3.const_mul h)
  rw [integral_add ha ((hi2 _).const_mul _),
    integral_add hi1 (hi3.const_mul h), integral_const_mul, integral_const_mul]

private lemma clip_mean_zero (a : ℝ) : (∫ x, clip a x ∂gauss) = 0 := by
  have hm : Measurable (clip a) := by
    have := @measurable_clip
    fun_prop
  have h := int_map gauss_neg (clip a) hm.aestronglyMeasurable
  simp_rw [clip_neg, integral_neg] at h
  linarith

private lemma cov_quarter_zero (a b : ℝ) : clipCov (π/2) a b = 0 := by
  have h := int_map (pair_mp (π/2)) (fun z : ℝ × ℝ => clip a z.1 * clip b z.2)
    ((clip_prod_int a b).aestronglyMeasurable)
  change (∫ v : ℝ × ℝ, clip a v.1 * clip b (cos (π/2)*v.1+sin (π/2)*v.2) ∂gauss.prod gauss) =
    clipCov (π/2) a b at h
  simp only [cos_pi_div_two, sin_pi_div_two,zero_mul,one_mul,zero_add] at h
  rw [← h, integral_prod_mul (clip a) (clip b), clip_mean_zero, zero_mul]

end FirstPowerScore
open FirstPowerScore

theorem Conjectures.Bsd.ClosureHwCanonicalFirstPowerScore : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ),
  ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ,
    (∀ (p : Nat.Primes) (hp : p ∈ S),
      (R.rail p hp).μ = MeasureTheory.volume.prod
        (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧
    ∀ (P : Conjectures.Bsd.SeedTests.Window.Palette) (X : ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color)
      (p : Nat.Primes) (hp : p ∈ S) (x y i t : ℝ) (a : Conjectures.Bsd.SeedTests.Window.Two),
      let q : Conjectures.Bsd.SeedTests.Window.PPIdx := (p, false)
      let μ : MeasureTheory.Measure ℝ :=
        MeasureTheory.volume.restrict (Conjectures.Bsd.SeedTests.Window.stripe x y q t)
      let b : ℝ → Conjectures.Bsd.SeedTests.Window.Two := fun z =>
        (P.atStyle (z-(t+x)) a.1, P.atStyle (z+Conjectures.Bsd.SeedTests.Window.shift q-(t+y)) a.2)
      let B : ℝ := MeasureTheory.integral μ (fun z =>
        P.fb X (b z).1 * P.fb X (b z).2)
      let A : ℝ := i * MeasureTheory.integral μ (fun z =>
        P.ff (b z) * Conjectures.Bsd.SeedTests.Window.clipCov
          (Conjectures.Bsd.SeedTests.Window.ppAngle (Conjectures.Bsd.SeedTests.Window.colored θ χ) q)
          (P.C (b z).1) (P.C (b z).2))
      let J : ℝ := Conjectures.Bsd.SeedTests.Window.jitWeight X * MeasureTheory.integral μ (fun z =>
        P.ff (b z) * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)
          (P.C (b z).1 / Conjectures.Bsd.SeedTests.Window.jitter X) (P.C (b z).2 / Conjectures.Bsd.SeedTests.Window.jitter X))
      P.reward X R χ q x y i t a = B + A + J ∧
        (∀ R' : Conjectures.Bsd.SeedTests.Window.Tracks S θ, Irrational (θ p / Real.pi) →
          P.reward X R' χ q x y i t a = P.reward X R χ q x y i t a) ∧
        (θ p = Real.pi / 2 → P.reward X R χ q x y i t a = B) := by
  intro S θ
  let R : Tracks S θ := ⟨fun p _ => canonRail (logp p) (θ p)⟩
  refine ⟨R, fun p hp => rfl, ?_⟩
  intro P X χ p hp x y i t a
  let q : PPIdx := (p,false)
  let μ : Measure ℝ := volume.restrict (stripe x y q t)
  let b : ℝ → Two := fun z =>
    (P.atStyle (z-(t+x)) a.1, P.atStyle (z+shift q-(t+y)) a.2)
  let B := ∫ z, P.fb X (b z).1 * P.fb X (b z).2 ∂μ
  let A := i*(∫ z, P.ff (b z)*clipCov (ppAngle (colored θ χ) q) (P.C (b z).1) (P.C (b z).2) ∂μ)
  let J := jitWeight X*(∫ z, P.ff (b z)*clipCov (ppAngle θ q) (P.C (b z).1/jitter X) (P.C (b z).2/jitter X) ∂μ)
  change P.reward X R χ q x y i t a = B+A+J ∧
    (∀ R' : Tracks S θ, Irrational (θ p / π) → P.reward X R' χ q x y i t a = P.reward X R χ q x y i t a) ∧
    (θ p = π/2 → P.reward X R χ q x y i t a = B)
  have hstrip : R.strip p (stripe x y q t) = μ.prod (gauss.prod gauss) := by
    rw [Tracks.strip, dite_eq_left hp]
    exact canonStrip _ _ _
  have hb : Measurable b := by
    unfold b
    have := P.meas_atStyle
    fun_prop
  have : IsFiniteMeasure μ := by dsimp [μ,stripe]; infer_instance
  have hre : P.reward X R χ q x y i t a = B+A+J := by
    unfold Palette.reward
    change (∫ z : RailPoint, P.payoff X (i*hue χ q) (b z.1) z.2.1
        (rot (ppAngle θ q) z.2).1 ∂R.strip p (stripe x y q t)) = _
    rw [hstrip, payoff_outer P X _ _ μ b hb]
    dsimp [B,A,J]
    simp_rw [cov_colored, mul_left_comm (P.ff _) (hue χ q)]
    rw [integral_const_mul]
    ring
  refine ⟨hre,?_,?_⟩
  · intro R' hirr
    have hstrip' : R'.strip p (stripe x y q t) = μ.prod (gauss.prod gauss) := by
      rw [Tracks.strip, dite_eq_left hp]
      exact (R'.rail p hp).strip_gaussian hirr (by unfold stripe; exact measurableSet_Ioc)
        (by unfold stripe; exact measure_Ioc_lt_top.ne)
    unfold Palette.reward
    change (∫ z : RailPoint, P.payoff X (i*hue χ q) (b z.1) z.2.1
        (rot (ppAngle θ q) z.2).1 ∂R'.strip p (stripe x y q t)) = _
    rw [hstrip', hstrip]
  · intro hθ
    have hφ : ppAngle θ q = π/2 := by simp [ppAngle,ppow,q,hθ]
    have hA : A = 0 := by
      dsimp only [A]
      simp_rw [cov_colored, hφ, cov_quarter_zero, mul_zero]
      simp
    have hJ : J = 0 := by dsimp only [J]; simp_rw [hφ,cov_quarter_zero,mul_zero]; simp
    rw [hre,hA,hJ,add_zero,add_zero]
