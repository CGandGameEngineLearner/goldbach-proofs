import Mathlib
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Selberg
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack25
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.EmberEdisonNumberTheory.FrontierKloostermanInterface.Goldbach.DoubleSieve7PublishedBound

/-!
# Frontier Kloosterman 7/32 from a spectral gap on `Γ₀(N)`

Re-threading of the merged `BlueKloostermanModulationV2` (exponent `1/2`) to the exponent
`2θ`, under the hypothesis `SurfaceSpecGap (1/4 - θ²)`: every `L²` eigenvector of the Friedrichs
Laplacian `surfaceLaplacian` of `Γ₀(N)\ℍ` (Erdős-287 vocabulary, the operator the merged module
runs on) with positive eigenvalue `λ` has `λ ≥ 1/4 - θ²`.  At `θ = 7/64` this is the Kim–Sarnak
bound `λ₁(Γ₀(N)) ≥ 975/4096` and the conclusion is the platform statement
`Goldbach.DS7.PublishedKloostermanBoundWith (7/32)`.

Structure of the proof.
* `RegW`, `RegLS`, `RegTau`: the merged leaves are generic in `κ`.
* `RegST4` (`H²R < mJ`): here `T < 1`, so the merged `1/2` leaf converts to any `κ ≤ 1/2`.
* `RegST2 ∧ Z < Z₀`: here `T ≤ Z < 10⁴`, same conversion.
* `RegST2 ∧ Z ≥ Z₀`: the only genuinely spectral piece.  The spectral measures of the merged
  model are supported on `[1/4 - θ², U]` under the gap hypothesis (`repoMu_gap_support`), so the
  weighted Cauchy–Schwarz (`maass_bound_ksgap`) pays `max(1, Y²/(X₁X₂))^θ` instead of `^(1/4)`,
  which propagates through the large sieve (`kls_ksgap`) and the arithmetic (`exc_arith_ksgap`)
  to `(1+T)^{2θ}`.
-/


open MeasureTheory Set

namespace Erdos287.KSGap

open Erdos287.MaassPoincare Erdos287.SpectralProbe

/-- **Spectral gap `λ₀` on every `Γ₀(N)`** (Erdős-287 vocabulary): every nonzero `L²`
eigenvector of the Friedrichs Laplacian of `Γ₀(N)\ℍ` with positive eigenvalue `λ` has
`λ₀ ≤ λ`.  `SurfaceSpecGap (3/16)` is Selberg's theorem
(`Erdos287.ClassicalDI.Selberg.surface_eigengraph_selberg`); `SurfaceSpecGap (975/4096)` is
Kim–Sarnak. -/
def SurfaceSpecGap (lam0 : ℝ) : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (lam : ℝ), 0 < lam → ∀ u : Lp ℂ 2 (quotientArea N), u ≠ 0 →
    (u, (lam : ℂ) • u) ∈ (surfaceLaplacian hN).graph → lam0 ≤ lam

/-- Selberg's `3/16` in this form is a theorem of the merged library. -/
theorem surfaceSpecGap_selberg : SurfaceSpecGap (3 / 16) := fun _ hN _ hlam u hu hg =>
  Erdos287.ClassicalDI.Selberg.surface_eigengraph_selberg hN hlam u hu hg

theorem SurfaceSpecGap.mono {a b : ℝ} (hab : a ≤ b) (h : SurfaceSpecGap b) : SurfaceSpecGap a :=
  fun N hN lam hlam u hu hg => hab.trans (h N hN lam hlam u hu hg)

/-- Under the gap, the spectral projection onto `(0, λ₀)` vanishes identically. -/
theorem surface_gapBand_projection_eq_zero {lam0 : ℝ} (h0 : 0 ≤ lam0) (h1 : lam0 < 1 / 4)
    (hG : SurfaceSpecGap lam0) {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Ioo 0 lam0) measurableSet_Ioo u = 0 := by
  apply Erdos287.ClassicalDI.Selberg.projection_zero_of_atoms hN h0 h1 _ measurableSet_Ioo
    (fun _ he => ⟨he.1.le, he.2.le⟩) u
  intro lam hlam
  by_contra hu
  have h := hG N hN lam hlam.1 _ hu
    (Erdos287.SpectralGap.surfaceSpectralProjection_singleton_graph hN lam u)
  linarith [hlam.2]

/-- Under the gap, the spectral measure of every band coefficient vector lives on `[λ₀, T]`. -/
theorem bandCoefficientVector_gap_support {lam0 : ℝ} (h0 : 0 ≤ lam0) (h1 : lam0 < 1 / 4)
    (hG : SurfaceSpecGap lam0) {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ∀ᵐ e ∂surfaceSpectralMeasure hN (bandCoefficientVector hN T I a hn0), e ∈ Icc lam0 T := by
  set z := bandCoefficientVector hN T I a hn0 with hz
  have hsel := Erdos287.ClassicalDI.Selberg.bandCoefficientVector_surface_selberg_support hN T I a hn0
  have hnull : surfaceSpectralMeasure hN z (Ioo 0 lam0) = 0 :=
    Erdos287.ClassicalDI.Selberg.surfaceMeasure_null_of_projection_zero hN z _ measurableSet_Ioo
      (surface_gapBand_projection_eq_zero h0 h1 hG hN z)
  have hbad : ∀ᵐ e ∂surfaceSpectralMeasure hN z, e ∉ Ioo (0 : ℝ) lam0 :=
    ae_iff.mpr (measure_mono_null (fun e he => not_not.mp he) hnull)
  filter_upwards [hsel, hbad] with e he hgap
  have hep : 0 < e := lt_of_lt_of_le (by norm_num) he.1
  exact ⟨le_of_not_gt (fun h => hgap ⟨hep, h⟩), he.2⟩

end Erdos287.KSGap

/-! ### Poincaré form of the gap

`SurfaceSpecGap λ₀` is equivalent to a statement about the spectral measures of the band-limited
Poincaré vectors alone: their projections onto `(0, λ₀)` vanish.  This is the interface through
which a Kuznetsov-type description of the Poincaré spectral measures (e.g. the Dyadic2k
`ScsAnyRes` resolutions, whose exceptional labels satisfy `a ≤ θ` under `ExcEigBound θ`) can feed
the hypothesis.  Generalizes the merged `bad_eigengraph_eq_zero_of_radial` from `3/16` to any
`λ₀ ≤ 1/4`. -/

namespace Erdos287.ClassicalDI.Selberg.KSGapPoincare

noncomputable section
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe SpectralResolution PoincareBound
open scoped Topology ComplexConjugate

/-- **Kim–Sarnak in Poincaré form**: for every `Γ₀(N)` and `n ≠ 0`, the band Poincaré vector
`P_n` has no spectral mass in `(0, λ₀)`. -/
def PoincareSpecGap (lam0 : ℝ) : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (n : ℤ) (hn : n ≠ 0),
    surfaceSpectralProjection hN (Ioo 0 lam0) measurableSet_Ioo (bandRadialCoefficient hN lam0 n hn) = 0

lemma singleVector_gapBand_projection_zero {lam0 : ℝ} {N : ℕ} (hN : 0 < N)
    (n : ℤ) (hn : n ≠ 0)
    (hzero : surfaceSpectralProjection hN (Ioo 0 lam0) measurableSet_Ioo
      (bandRadialCoefficient hN lam0 n hn) = 0) :
    surfaceSpectralProjection hN (Ioo 0 lam0) measurableSet_Ioo (singleVector hN n hn) = 0 := by
  classical
  let I : Finset ℤ := {n}
  have hI : ∀ m ∈ I, m ≠ 0 := fun m hm => (Finset.mem_singleton.mp hm) ▸ hn
  have hP : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hbound : ∀ m ∈ I, (m.natAbs : ℝ) ≤ 2 * (n.natAbs : ℝ) := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]
    linarith [show (0 : ℝ) ≤ (n.natAbs : ℝ) from Nat.cast_nonneg _]
  have hh := subband_project_scaledCombination_eq_nAtive_calculus hN lam0 (Ioo 0 lam0)
    measurableSet_Ioo (fun _ he => ⟨he.1.le, he.2.le⟩) I (fun _ => 1)
    (scaledProbe (1/100)) (scaledProbe_continuous _) hP (by norm_num : (0 : ℝ) < 1/100)
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1/100) hs) hI hbound
  rw [bandCoefficientVector_singleton hN lam0 n hn hI, hzero, map_zero] at hh
  rw [singleProbe_scaledCombination hN n hn] at hh
  exact hh.symm

/-- The Poincaré form implies the eigenvalue form (`λ₀ ≤ 1/4`). -/
theorem surfaceSpecGap_of_poincare {lam0 : ℝ} (h1 : lam0 ≤ 1/4) (hP : PoincareSpecGap lam0) :
    Erdos287.KSGap.SurfaceSpecGap lam0 := by
  intro N hN lam hlam0 u hu hg
  by_contra hlt
  push_neg at hlt
  have hlam : lam ∈ Ioo (0 : ℝ) lam0 := ⟨hlam0, hlt⟩
  let r := Real.sqrt (1/4 - lam)
  have hlamhi : lam < 1/4 := lt_of_lt_of_le hlt h1
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrsq : r ^ 2 = 1/4 - lam := Real.sq_sqrt (by linarith)
  have hrhalf : r < 1/2 := by nlinarith [Real.sqrt_nonneg (1/4 - lam)]
  let v : (surfaceLaplacian hN).domain := ⟨u, LinearPMap.mem_domain_of_mem_graph hg⟩
  have heig : surfaceLaplacian hN v = ((1/4 - r ^ 2 : ℝ) : ℂ) • v.val := by
    rw [show 1/4 - r ^ 2 = lam by linarith]
    exact ((LinearPMap.image_iff v.property).mpr hg).symm
  obtain ⟨n, hn, hcoeff⟩ :=
    SpectralGap.Residual.exists_nonzero_fullCoefficient_of_positive hN v hr hrhalf heig hu
  have hprobe := singleVector_gapBand_projection_zero hN n hn (hP N hN n hn)
  have hfix := SpectralGap.FullBand.projection_eigengraph hN hlam.1.le u hg (Ioo 0 lam0)
    measurableSet_Ioo
  rw [ite_eq_left hlam] at hfix
  have hsym := (surfaceSpectralProjection_isStarProjection hN (Ioo 0 lam0)
    measurableSet_Ioo).isSelfAdjoint.isSymmetric u (singleVector hN n hn)
  change inner ℂ (surfaceSpectralProjection hN (Ioo 0 lam0) measurableSet_Ioo u)
    (singleVector hN n hn) = inner ℂ u
      (surfaceSpectralProjection hN (Ioo 0 lam0) measurableSet_Ioo (singleVector hN n hn)) at hsym
  rw [hfix, hprobe, inner_zero_right] at hsym
  apply hcoeff
  change exceptionalCoefficient hN u r n = 0
  simp only [exceptionalCoefficient, dite_eq_right hn, hsym, map_zero, zero_div]

/-- The eigenvalue form implies the Poincaré form (`0 ≤ λ₀ < 1/4`). -/
theorem poincare_of_surfaceSpecGap {lam0 : ℝ} (h0 : 0 ≤ lam0) (h1 : lam0 < 1/4)
    (hG : Erdos287.KSGap.SurfaceSpecGap lam0) : PoincareSpecGap lam0 :=
  fun N hN n hn => Erdos287.KSGap.surface_gapBand_projection_eq_zero h0 h1 hG hN _

theorem surfaceSpecGap_iff_poincare {lam0 : ℝ} (h0 : 0 ≤ lam0) (h1 : lam0 < 1/4) :
    Erdos287.KSGap.SurfaceSpecGap lam0 ↔ PoincareSpecGap lam0 :=
  ⟨poincare_of_surfaceSpecGap h0 h1, surfaceSpecGap_of_poincare h1.le⟩

end

end Erdos287.ClassicalDI.Selberg.KSGapPoincare

namespace BlueMod.Exc

open Erdos287.KSGap
open Erdos287.BesselTransform (LogTest derivativeBudget derivativeBudget_nonneg)

/-- The merged spectral measures (`FI.repoMu`) are supported on `[λ₀, U]` under the gap. -/
theorem repoMu_gap_support {lam0 : ℝ} (h0 : 0 ≤ lam0) (h1 : lam0 < 1 / 4)
    (hG : SurfaceSpecGap lam0) (R : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (U : ℝ) (hR : 0 < R)
    (hn0 : ∀ n ∈ I, n ≠ 0) : FI.repoMu R I a U (Set.Icc lam0 U)ᶜ = 0 := by
  unfold FI.repoMu
  rw [dite_eq_left_of_eq_true (eq_true ⟨hR, hn0⟩)]
  exact mem_ae_iff.mp (bandCoefficientVector_gap_support h0 h1 hG hR U I a hn0)

/-- Support of a `SpecData` above a threshold `λ₀`. -/
def SpecSupportGap (lam0 : ℝ) (D : SpecData) : Prop :=
  (∀ (R : ℕ) (n : ℤ) (U : ℕ), 0 < R → n ≠ 0 → D.μ R n U (Set.Icc lam0 (U : ℝ))ᶜ = 0) ∧
  (∀ (R : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (U : ℕ), 0 < R → 1/2 ≤ J → (s = 1 ∨ s = -1) →
    D.ν R s J β U (Set.Icc lam0 (U : ℝ))ᶜ = 0)

theorem repoSpecData_supportGap {lam0 : ℝ} (h0 : 0 ≤ lam0) (h1 : lam0 < 1 / 4)
    (hG : SurfaceSpecGap lam0) : SpecSupportGap lam0 repoSpecData := by
  refine ⟨fun R n U hR hn => ?_, fun R s J β U hR _ hs => ?_⟩
  · exact repoMu_gap_support h0 h1 hG R {n} FI.one (U : ℝ) hR
      (fun m hm => (Finset.mem_singleton.mp hm) ▸ hn)
  · exact repoMu_gap_support h0 h1 hG R (jIdx s J) _ (U : ℝ) hR (jIdx_ne_zero hs J)

theorem repoSpecData_ok : SpecOK repoSpecData :=
  ⟨b_trace, b_cauchy, b_support, b_profile, b_excCoercive, b_regWindows, b_jSide, b_petDiag, b_holo⟩

namespace KSGapAux

open LeafMaass

lemma sqrt_quarter_sub_le {θ r : ℝ} (hθ0 : 0 ≤ θ) (hr : 1/4 - θ ^ 2 ≤ r) :
    Real.sqrt (1/4 - r) ≤ θ := by
  calc Real.sqrt (1/4 - r) ≤ Real.sqrt (θ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = θ := Real.sqrt_sq hθ0

lemma lam0_ge {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/4) : (3/16 : ℝ) ≤ 1/4 - θ ^ 2 := by
  nlinarith

lemma alg_gap {Y X₁ X₂ t θ : ℝ} (hY : 1 ≤ Y) (h1 : 1 ≤ X₁) (h2 : 1 ≤ X₂) (ht0 : 0 ≤ t)
    (ht : t ≤ θ) :
    Y ^ (2 * t) * (X₁ / X₂) ^ t ≤ max 1 (Y ^ 2 / (X₁ * X₂)) ^ θ * X₁ ^ (2 * t) := by
  have hY0 : 0 < Y := by linarith
  have h10 : 0 < X₁ := by linarith
  have h20 : 0 < X₂ := by linarith
  set A : ℝ := Y ^ 2 / (X₁ * X₂) with hA
  have hA0 : 0 ≤ A := by positivity
  have key : Y ^ (2 * t) * (X₁ / X₂) ^ t = A ^ t * X₁ ^ (2 * t) := by
    have e1 : Y ^ (2 * t) = Y ^ t * Y ^ t := by rw [two_mul, Real.rpow_add hY0]
    have e2 : X₁ ^ (2 * t) = X₁ ^ t * X₁ ^ t := by rw [two_mul, Real.rpow_add h10]
    have e3 : (X₁ / X₂) ^ t = X₁ ^ t / X₂ ^ t := Real.div_rpow h10.le h20.le t
    have e4 : A ^ t = (Y ^ t) ^ 2 / (X₁ ^ t * X₂ ^ t) := by
      rw [hA, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow h10.le h20.le,
        ← Real.rpow_pow_comm hY0.le]
    have p1 : 0 < X₁ ^ t := Real.rpow_pos_of_pos h10 t
    have p2 : 0 < X₂ ^ t := Real.rpow_pos_of_pos h20 t
    rw [e1, e2, e3, e4]
    field_simp
  rw [key]
  have hx2 : 0 ≤ X₁ ^ (2 * t) := Real.rpow_nonneg h10.le _
  apply mul_le_mul_of_nonneg_right _ hx2
  calc A ^ t ≤ (max 1 A) ^ t := Real.rpow_le_rpow hA0 (le_max_right _ _) ht0
    _ ≤ (max 1 A) ^ θ := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) ht

lemma integral_le_bands_gap {lam0 : ℝ} (hl : 3/16 ≤ lam0) (μ' : Measure ℝ) [IsFiniteMeasure μ']
    (U : ℕ) (hsupp : μ' (Set.Icc lam0 (U : ℝ))ᶜ = 0) {X C : ℝ} (hX : 1 ≤ X) (hC : 0 ≤ C)
    (φ : ℝ → ℝ) (hφ0 : ∀ r, 0 ≤ φ r)
    (hexc : ∀ r, lam0 ≤ r → r < 1/4 → φ r ≤ C * excW X r)
    (hreg : ∀ r, 1/4 ≤ r → φ r ≤ C * regW 1 r) :
    ∫ r, φ r ∂μ' ≤ C * (∫ r in excBand, excW X r ∂μ' + ∫ r in regBand, regW 1 r ∂μ') := by
  have hX0 : 0 < X := by linarith
  have hae : ∀ᵐ r ∂μ', r ∈ Set.Icc lam0 (U : ℝ) := ae_iff.mpr hsupp
  have hEm : MeasurableSet excBand := (measurableSet_Icc : MeasurableSet (Set.Icc (3/16 : ℝ) (1/4)))
  have hRm : MeasurableSet regBand := (measurableSet_Ici : MeasurableSet (Set.Ici (1/4 : ℝ)))
  have hint1 : Integrable (excBand.indicator (excW X)) μ' := by
    rw [integrable_indicator_iff hEm]
    exact (continuous_excW hX0).integrableOn_Icc
  have hint2 : Integrable (regBand.indicator (regW 1)) μ' := by
    rw [integrable_indicator_iff hRm]
    refine (Integrable.of_bound measurable_regW.aestronglyMeasurable 1
      (ae_of_all _ fun r => ?_)).integrableOn
    rw [Real.norm_eq_abs, abs_of_nonneg (regW_nonneg r)]
    exact regW_le_one r
  calc ∫ r, φ r ∂μ'
      ≤ ∫ r, C * (excBand.indicator (excW X) r + regBand.indicator (regW 1) r) ∂μ' := by
        refine integral_mono_of_nonneg (ae_of_all _ hφ0) ((hint1.add hint2).const_mul C) ?_
        filter_upwards [hae] with r hr
        by_cases h : 1/4 ≤ r
        · have h1 : regBand.indicator (regW 1) r = regW 1 r := Set.indicator_of_mem h _
          have h2 : 0 ≤ excBand.indicator (excW X) r :=
            Set.indicator_nonneg (fun r _ => excW_nonneg hX0 r) r
          rw [h1]
          calc φ r ≤ C * regW 1 r := hreg r h
            _ ≤ C * (excBand.indicator (excW X) r + regW 1 r) := by
              apply mul_le_mul_of_nonneg_left _ hC; linarith
        · replace h : r < 1/4 := lt_of_not_ge h
          have h1 : excBand.indicator (excW X) r = excW X r :=
            Set.indicator_of_mem (show r ∈ excBand from ⟨hl.trans hr.1, h.le⟩) _
          have h2 : regBand.indicator (regW 1) r = 0 :=
            Set.indicator_of_notMem (by simp only [regBand, Set.mem_Ici, not_le]; exact h) _
          rw [h1, h2, add_zero]
          exact hexc r hr.1 h
    _ = C * (∫ r in excBand, excW X r ∂μ' + ∫ r in regBand, regW 1 r ∂μ') := by
        rw [integral_const_mul, integral_add hint1 hint2, integral_indicator hEm,
          integral_indicator hRm]

end KSGapAux

open KSGapAux LeafMaass in
/-- **Weighted Cauchy–Schwarz at exceptional exponent `θ`.**  Copy of the merged `maass_bound'`
with the support `[3/16, U]` replaced by `[1/4 - θ², U]`; the exceptional growth is paid by
`max(1, Y²/(X₁X₂))^θ` instead of `^(1/4)`. -/
theorem maass_bound_ksgap {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/4) (D : SpecData) (hC : SpecCauchy D)
    (hS : SpecSupport D) (hS' : SpecSupportGap (1/4 - θ ^ 2) D) (hP : SpecProfile D)
    (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y) (U : ℕ) (X₁ X₂ : ℝ)
    (hpt : TracePt R m s J Y) (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂) :
    ‖D.maass R m s J β Y g U‖ ≤ Dg g * max 1 (Y ^ 2 / (X₁ * X₂)) ^ θ *
      Real.sqrt (∫ r in excBand, excW X₁ r ∂D.μ R m U + ∫ r in regBand, regW 1 r ∂D.μ R m U) *
      Real.sqrt (∫ r in excBand, excW X₂ r ∂D.ν R s J β U +
        ∫ r in regBand, regW 1 r ∂D.ν R s J β U) := by
  obtain ⟨hR, hm, hJ, hs, hY⟩ := hpt
  have hl : (3/16 : ℝ) ≤ 1/4 - θ ^ 2 := lam0_ge hθ0 hθ
  have h10 : 0 < X₁ := by linarith
  have h20 : 0 < X₂ := by linarith
  have hq : 0 < X₁ / X₂ := div_pos h10 h20
  set ρ : ℝ → ℝ := fun r => (X₁ / X₂) ^ Real.sqrt (1/4 - r) with hρdef
  have hρc : Continuous ρ :=
    Continuous.rpow continuous_const (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
      (fun _ => Or.inl hq.ne')
  have hρp : ∀ r, 0 < ρ r := fun r => Real.rpow_pos_of_pos hq _
  have hcs := hC R m s J β Y g U ρ ⟨hR, hm, hJ, hs, hY⟩ hρc hρp
  set G : ℝ := max 1 (Y ^ 2 / (X₁ * X₂)) ^ θ with hGdef
  set f : ℝ → ℂ := D.mult R s Y g U with hfdef
  have hDg : 0 ≤ Dg g := by
    have hb := derivativeBudget_nonneg g
    have hl : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    unfold Dg
    have : 0 ≤ 1 + Real.log (2 * Y) := by linarith
    positivity
  have hG1 : 1 ≤ G := Real.one_le_rpow (le_max_left _ _) hθ0
  have hDG : 0 ≤ Dg g * G := mul_nonneg hDg (by linarith)
  have hθ' : ∀ r, 1/4 - θ ^ 2 ≤ r → Real.sqrt (1/4 - r) ≤ θ :=
    fun r hr => sqrt_quarter_sub_le hθ0 hr
  have hθ0' : ∀ r, 1/4 ≤ r → ρ r = 1 := by
    intro r hr
    simp only [hρdef, Real.sqrt_eq_zero'.mpr (by linarith : 1/4 - r ≤ 0), Real.rpow_zero]
  have hreg' : ∀ r, 1/4 ≤ r → ‖f r‖ ≤ Dg g * G * regW 1 r := by
    intro r hr
    calc ‖f r‖ ≤ Dg g * regW 1 r := (hP R s Y g U r hR hs hY).2 hr
      _ = Dg g * 1 * regW 1 r := by ring
      _ ≤ Dg g * G * regW 1 r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG1 hDg) (regW_nonneg r)
  obtain ⟨hμfin, -⟩ := hS.1 R (m : ℤ) U hR (by exact_mod_cast hm.ne')
  have hμsupp := hS'.1 R (m : ℤ) U hR (by exact_mod_cast hm.ne')
  have h1 : ∫ r, ‖f r‖ * ρ r ∂D.μ R m U ≤
      Dg g * G * (∫ r in excBand, excW X₁ r ∂D.μ R m U + ∫ r in regBand, regW 1 r ∂D.μ R m U) := by
    refine integral_le_bands_gap hl _ U hμsupp hX₁ hDG _
      (fun r => mul_nonneg (norm_nonneg _) (hρp r).le) ?_ ?_
    · intro r hr1 hr2
      have hp := (hP R s Y g U r hR hs hY).1 ⟨hl.trans hr1, hr2.le⟩
      calc ‖f r‖ * ρ r ≤ Dg g * Y ^ (2 * Real.sqrt (1/4 - r)) * ρ r :=
            mul_le_mul_of_nonneg_right hp (hρp r).le
        _ = Dg g * (Y ^ (2 * Real.sqrt (1/4 - r)) * (X₁ / X₂) ^ Real.sqrt (1/4 - r)) := by
            rw [hρdef]; ring
        _ ≤ Dg g * (G * X₁ ^ (2 * Real.sqrt (1/4 - r))) :=
            mul_le_mul_of_nonneg_left (alg_gap hY hX₁ hX₂ (Real.sqrt_nonneg _) (hθ' r hr1)) hDg
        _ = Dg g * G * excW X₁ r := by unfold excW; ring
    · intro r hr
      rw [hθ0' r hr, mul_one]; exact hreg' r hr
  obtain ⟨hνfin, -⟩ := hS.2 R s J β U hR hJ hs
  have hνsupp := hS'.2 R s J β U hR hJ hs
  have h2 : ∫ r, ‖f r‖ / ρ r ∂D.ν R s J β U ≤
      Dg g * G * (∫ r in excBand, excW X₂ r ∂D.ν R s J β U +
        ∫ r in regBand, regW 1 r ∂D.ν R s J β U) := by
    refine integral_le_bands_gap hl _ U hνsupp hX₂ hDG _
      (fun r => div_nonneg (norm_nonneg _) (hρp r).le) ?_ ?_
    · intro r hr1 hr2
      have hp := (hP R s Y g U r hR hs hY).1 ⟨hl.trans hr1, hr2.le⟩
      set t := Real.sqrt (1/4 - r) with ht
      have hsw : Y ^ (2 * t) / (X₁ / X₂) ^ t = Y ^ (2 * t) * (X₂ / X₁) ^ t := by
        rw [Real.div_rpow h10.le h20.le, Real.div_rpow h20.le h10.le]
        have p1 : 0 < X₁ ^ t := Real.rpow_pos_of_pos h10 t
        have p2 : 0 < X₂ ^ t := Real.rpow_pos_of_pos h20 t
        field_simp
      have hG' : G = max 1 (Y ^ 2 / (X₂ * X₁)) ^ θ := by rw [hGdef, mul_comm X₂ X₁]
      calc ‖f r‖ / ρ r ≤ Dg g * Y ^ (2 * t) / ρ r :=
            div_le_div_of_nonneg_right hp (hρp r).le
        _ = Dg g * (Y ^ (2 * t) / (X₁ / X₂) ^ t) := by rw [hρdef]; ring
        _ = Dg g * (Y ^ (2 * t) * (X₂ / X₁) ^ t) := by rw [hsw]
        _ ≤ Dg g * (G * X₂ ^ (2 * t)) := by
            rw [hG']
            exact mul_le_mul_of_nonneg_left (alg_gap hY hX₂ hX₁ (Real.sqrt_nonneg _) (hθ' r hr1)) hDg
        _ = Dg g * G * excW X₂ r := by unfold excW; ring
    · intro r hr
      rw [hθ0' r hr, div_one]; exact hreg' r hr
  calc ‖D.maass R m s J β Y g U‖
      ≤ Real.sqrt (∫ r, ‖f r‖ * ρ r ∂D.μ R m U) * Real.sqrt (∫ r, ‖f r‖ / ρ r ∂D.ν R s J β U) := hcs
    _ ≤ Real.sqrt (Dg g * G * (∫ r in excBand, excW X₁ r ∂D.μ R m U +
            ∫ r in regBand, regW 1 r ∂D.μ R m U)) *
        Real.sqrt (Dg g * G * (∫ r in excBand, excW X₂ r ∂D.ν R s J β U +
            ∫ r in regBand, regW 1 r ∂D.ν R s J β U)) :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = _ := by
        rw [Real.sqrt_mul hDG, Real.sqrt_mul hDG]
        have hsq := Real.mul_self_sqrt hDG
        set a := Real.sqrt (Dg g * G)
        set b := Real.sqrt (∫ r in excBand, excW X₁ r ∂D.μ R m U +
          ∫ r in regBand, regW 1 r ∂D.μ R m U)
        set c := Real.sqrt (∫ r in excBand, excW X₂ r ∂D.ν R s J β U +
          ∫ r in regBand, regW 1 r ∂D.ν R s J β U)
        calc a * b * (a * c) = (a * a) * b * c := by ring
          _ = Dg g * G * b * c := by rw [hsq]

/-- **Kuznetsov large sieve at exceptional exponent `θ`.**  Copy of the merged `kls`, with
`maass_bound` replaced by `maass_bound_ksgap`. -/
theorem kls_ksgap {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/4) (D : SpecData) (hD : SpecOK D)
    (hgap : SpecSupportGap (1/4 - θ ^ 2) D) (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y), TracePt R m s J Y →
      ‖geomSum R m s J g β‖ ≤ K * Dg g * max 1 (Y ^ 2 / (Xm R m * XJ R J)) ^ θ *
        Real.sqrt (((R : ℝ) * m * Xm R m) ^ δ * (1 + Real.sqrt (gR R m * m * Xm R m) / R)) *
        Real.sqrt (1 + J / R) * Anorm J β := by
  obtain ⟨KM, hKM, hM⟩ := fixedIndexMass D hD.excCoercive hD.regWindows δ hδ
  obtain ⟨KH, hKH, hHol⟩ := fixedIndexHolo D hD.petDiag δ hδ
  obtain ⟨Kj, hKj, hj⟩ := hD.jSide
  obtain ⟨Kh, hKh, hh⟩ := hD.holo
  refine ⟨2 * (Kh * Real.sqrt (1 + KH) + Real.sqrt (4 * KM) * Real.sqrt Kj), by positivity, ?_⟩
  intro R m s J β Y g hpt
  obtain ⟨hR, hm, hJ, hs, hY⟩ := hpt
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hXm : 1 ≤ Xm R m := le_max_left _ _
  have hXJ : 1 ≤ XJ R J := le_max_left _ _
  have hg0 : 0 ≤ gR R m := by unfold gR; positivity
  set A : ℝ := Anorm J β with hAdef
  set G : ℝ := max 1 (Y ^ 2 / (Xm R m * XJ R J)) ^ θ with hGdef
  set Fm : ℝ := ((R : ℝ) * m * Xm R m) ^ δ * (1 + Real.sqrt (gR R m * m * Xm R m) / R) with hFdef
  set W : ℝ := Real.sqrt (1 + J / R) with hWdef
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hG1 : 1 ≤ G := Real.one_le_rpow (le_max_left _ _) hθ0
  have hDg : 0 ≤ Dg g := Dg_nonneg g hY
  have hFm1 : 1 ≤ Fm := by
    have h1 : 1 ≤ ((R : ℝ) * m * Xm R m) ^ δ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hR1 hm1) hXm)
        hδ.le
    have h2 : 1 ≤ 1 + Real.sqrt (gR R m * m * Xm R m) / R := by
      have : 0 ≤ Real.sqrt (gR R m * m * Xm R m) / R := by positivity
      linarith
    nlinarith
  have hMm : ∀ U : ℕ, ∫ r in excBand, excW (Xm R m) r ∂D.μ R m U +
      ∫ r in regBand, regW 1 r ∂D.μ R m U ≤ 4 * KM * Fm := by
    intro U
    have h := hM R (m : ℤ) U (Xm R m) 1 hR (by exact_mod_cast hm.ne') hXm le_rfl
    simp only [Int.natAbs_natCast] at h
    refine h.trans (le_of_eq ?_)
    rw [hFdef]; ring
  have hmaass : ∀ U : ℕ, ‖D.maass R m s J β Y g U‖ ≤
      Dg g * G * (Real.sqrt (4 * KM) * Real.sqrt Fm) * (Real.sqrt Kj * W * A) := by
    intro U
    have h6 := maass_bound_ksgap hθ0 hθ D hD.cauchy hD.support hgap hD.profile R m s J β Y g U
      (Xm R m) (XJ R J) ⟨hR, hm, hJ, hs, hY⟩ hXm hXJ
    refine h6.trans ?_
    have s1 : Real.sqrt (∫ r in excBand, excW (Xm R m) r ∂D.μ R m U +
        ∫ r in regBand, regW 1 r ∂D.μ R m U) ≤ Real.sqrt (4 * KM) * Real.sqrt Fm := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hMm U)
    have s2 : Real.sqrt (∫ r in excBand, excW (XJ R J) r ∂D.ν R s J β U +
        ∫ r in regBand, regW 1 r ∂D.ν R s J β U) ≤ Real.sqrt Kj * W * A := by
      calc _ ≤ Real.sqrt (Kj * (1 + J / R) * A ^ 2) := Real.sqrt_le_sqrt (hj R s J β U hR hJ hs)
        _ = Real.sqrt Kj * W * A := by
          have : 0 ≤ 1 + J / (R : ℝ) := by
            have : 0 ≤ J / (R : ℝ) := by
              have hJ0 : 0 ≤ J := by linarith
              positivity
            linarith
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hKj.le, Real.sqrt_sq hA0]
    have hDG : 0 ≤ Dg g * G := mul_nonneg hDg (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left s1 hDG) s2 (Real.sqrt_nonneg _)
      (mul_nonneg hDG (by positivity))
  have hpetB : ∀ w : ℕ, 1 ≤ w → D.pet R m w ≤ KH * Fm := by
    intro w hw
    obtain ⟨-, h⟩ := hHol R m w hR hm hw
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hKH.le)
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity) hXm) hδ.le
    · have : Real.sqrt (gR R m * m) ≤ Real.sqrt (gR R m * m * Xm R m) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hXm)
      have h' : Real.sqrt (gR R m * m) / R ≤ Real.sqrt (gR R m * m * Xm R m) / R :=
        div_le_div_of_nonneg_right this (by positivity)
      linarith
  have hholo := hh R m s J β Y g (KH * Fm) ⟨hR, hm, hJ, hs, hY⟩ (by positivity) hpetB
  have hsq : Real.sqrt (1 + KH * Fm) ≤ Real.sqrt (1 + KH) * Real.sqrt Fm := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hholo' : ‖D.holo R m s J β Y g‖ ≤
      Kh * Dg g * (Real.sqrt (1 + KH) * Real.sqrt Fm) * W * A := by
    refine hholo.trans ?_
    have h0 : 0 ≤ Kh * Dg g := mul_nonneg hKh.le hDg
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsq h0) le_rfl hW0
      (mul_nonneg h0 (by positivity))) le_rfl hA0 (by positivity)
  set V : ℝ := Kh * Dg g * (Real.sqrt (1 + KH) * Real.sqrt Fm) * W * A +
    Dg g * G * (Real.sqrt (4 * KM) * Real.sqrt Fm) * (Real.sqrt Kj * W * A) with hVdef
  have hV : ∀ U : ℕ, ‖D.holo R m s J β Y g - D.maass R m s J β Y g U‖ ≤ V := fun U =>
    (norm_sub_le _ _).trans (add_le_add hholo' (hmaass U))
  have hle : ‖sgnC s * geomSum R m s J g β‖ ≤ V :=
    le_of_tendsto' (hD.trace R m s J β Y g ⟨hR, hm, hJ, hs, hY⟩).norm hV
  rw [norm_mul] at hle
  have hsg := half_le_norm_sgnC s hs
  have hgeo : ‖geomSum R m s J g β‖ ≤ 2 * V := by
    nlinarith [norm_nonneg (geomSum R m s J g β)]
  set Q : ℝ := Dg g * G * Real.sqrt Fm * W * A with hQdef
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ G := by linarith
    positivity
  have hP0 : 0 ≤ Dg g * Real.sqrt Fm * W * A := by positivity
  have h1 : Kh * Dg g * (Real.sqrt (1 + KH) * Real.sqrt Fm) * W * A ≤
      Kh * Real.sqrt (1 + KH) * Q := by
    have : Dg g * Real.sqrt Fm * W * A ≤ Q := by
      rw [hQdef]
      calc Dg g * Real.sqrt Fm * W * A = 1 * (Dg g * Real.sqrt Fm * W * A) := by ring
        _ ≤ G * (Dg g * Real.sqrt Fm * W * A) := mul_le_mul_of_nonneg_right hG1 hP0
        _ = Dg g * G * Real.sqrt Fm * W * A := by ring
    calc Kh * Dg g * (Real.sqrt (1 + KH) * Real.sqrt Fm) * W * A
        = (Kh * Real.sqrt (1 + KH)) * (Dg g * Real.sqrt Fm * W * A) := by ring
      _ ≤ (Kh * Real.sqrt (1 + KH)) * Q := mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : Dg g * G * (Real.sqrt (4 * KM) * Real.sqrt Fm) * (Real.sqrt Kj * W * A) =
      Real.sqrt (4 * KM) * Real.sqrt Kj * Q := by rw [hQdef]; ring
  calc ‖geomSum R m s J g β‖ ≤ 2 * V := hgeo
    _ ≤ 2 * (Kh * Real.sqrt (1 + KH) * Q + Real.sqrt (4 * KM) * Real.sqrt Kj * Q) := by
        rw [hVdef, h2]; linarith
    _ = 2 * (Kh * Real.sqrt (1 + KH) + Real.sqrt (4 * KM) * Real.sqrt Kj) * Dg g * G *
          Real.sqrt Fm * W * A := by rw [hQdef]; ring

namespace KSGapAux

open LeafArith

lemma maxY_le_gap {R m : ℕ} {H J θ : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 0 ≤ H) (hJ : 0 < J)
    (hθ0 : 0 ≤ θ) :
    max 1 (Ypar R m H J ^ 2 / (Xm R m * XJ R J)) ^ θ ≤ max 1 (Tsh R m H J) ^ (2 * θ) := by
  have hT0 : 0 ≤ Tsh R m H J := by unfold Tsh; positivity
  have hle : max 1 (Ypar R m H J ^ 2 / (Xm R m * XJ R J)) ≤ max 1 (Tsh R m H J) ^ (2 : ℝ) := by
    rw [Real.rpow_two, Y_sq_div hR hm hJ]
    apply max_le
    · exact one_le_pow₀ (le_max_left _ _)
    · have h1 : Tsh R m H J ^ 2 / 196 ≤ Tsh R m H J ^ 2 := by
        have : 0 ≤ Tsh R m H J ^ 2 := sq_nonneg _
        linarith
      exact h1.trans (pow_le_pow_left₀ hT0 (le_max_right _ _) 2)
  calc max 1 (Ypar R m H J ^ 2 / (Xm R m * XJ R J)) ^ θ
      ≤ (max 1 (Tsh R m H J) ^ (2 : ℝ)) ^ θ :=
        Real.rpow_le_rpow (by positivity) hle hθ0
    _ = max 1 (Tsh R m H J) ^ (2 * θ) := by
        rw [← Real.rpow_mul (by positivity)]

lemma star_core (P E t1 t2 c sM A u1 u2 v1 v2 : ℝ) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (ht1 : 0 ≤ t1) (ht : t1 ≤ t2) (hc : 0 < c) (hsM0 : 0 ≤ sM) (hsM : sM ≤ c) (hA : 0 ≤ A)
    (hu1 : 0 ≤ u1) (hu : u1 ≤ u2) (hv1 : 0 ≤ v1) (hv : v1 ≤ v2) :
    P * E * t1 * c * A * u1 * v1 ≤ 2 * (P * E * t2 * (c ^ 2 * A / (c + sM)) * u2 * v2) := by
  have hcs : 0 < c + sM := by linarith
  have hkey : c * A ≤ 2 * (c ^ 2 * A / (c + sM)) := by
    rw [mul_div_assoc', le_div_iff₀ hcs]
    nlinarith [mul_nonneg hc.le hA, mul_nonneg (mul_nonneg hc.le hA) (sub_nonneg.mpr hsM)]
  have hq0 : 0 ≤ c ^ 2 * A / (c + sM) := by positivity
  have hPE : 0 ≤ P * E := mul_nonneg hP hE
  have h1 : t1 * (c * A) * (u1 * v1) ≤ t2 * (2 * (c ^ 2 * A / (c + sM))) * (u2 * v2) := by
    apply mul_le_mul (mul_le_mul ht hkey (mul_nonneg hc.le hA) (ht1.trans ht))
      (mul_le_mul hu hv hv1 (hu1.trans hu)) (mul_nonneg hu1 hv1)
      (mul_nonneg (ht1.trans ht) (by positivity))
  calc P * E * t1 * c * A * u1 * v1 = (P * E) * (t1 * (c * A) * (u1 * v1)) := by ring
    _ ≤ (P * E) * (t2 * (2 * (c ^ 2 * A / (c + sM))) * (u2 * v2)) :=
        mul_le_mul_of_nonneg_left h1 hPE
    _ = 2 * (P * E * t2 * (c ^ 2 * A / (c + sM)) * u2 * v2) := by ring

end KSGapAux

/-- `starRHS` with the exponent `κ` in place of `1/2`. -/
noncomputable def starRHSκ (κ ε : ℝ) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ) : ℝ :=
  (1 + |τ|) ^ (7 : ℕ) * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε *
    max 1 (Tsh R m H J) ^ κ * (H * Real.sqrt R) * Anorm J γ *
      Real.sqrt (1 + Real.sqrt (gR R m * m) / R) * Real.sqrt (1 + J / R)

open KSGapAux in
theorem starRHSκ_le_shape {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ)
    (hR : 0 < R) (hH : 1 ≤ H) (hJ : 1/2 ≤ J) (hM : (m : ℝ) * J ≤ H ^ 2 * R) :
    starRHSκ κ ε R m H J τ γ ≤ 2 * shape κ ε R m H J τ γ := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hH0 : 0 < H := by linarith
  have hJ0 : 0 < J := by linarith
  have hc : 0 < H * Real.sqrt R := by positivity
  have hsM : Real.sqrt ((m : ℝ) * J) ≤ H * Real.sqrt R := by
    calc Real.sqrt ((m : ℝ) * J) ≤ Real.sqrt (H ^ 2 * R) := Real.sqrt_le_sqrt hM
      _ = H * Real.sqrt R := by rw [Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH0.le]
  have hT0 : 0 ≤ Tsh R m H J := by unfold Tsh; positivity
  have ht : max 1 (Tsh R m H J) ^ κ ≤ (1 + Tsh R m H J) ^ κ :=
    Real.rpow_le_rpow (by positivity) (max_le (by linarith) (by linarith)) hκ
  have hq : 0 ≤ (m : ℝ) * J / (H * Real.sqrt R) ^ 2 := by positivity
  have hu : Real.sqrt (1 + Real.sqrt (gR R m * m) / R) ≤
      Real.sqrt (1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 + Real.sqrt (gR R m * m) / R) :=
    Real.sqrt_le_sqrt (by linarith)
  have hv : Real.sqrt (1 + J / R) ≤ Real.sqrt (1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 + J / R) :=
    Real.sqrt_le_sqrt (by linarith)
  have key := star_core ((1 + |τ|) ^ (7 : ℕ)) (((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε)
    (max 1 (Tsh R m H J) ^ κ) ((1 + Tsh R m H J) ^ κ) (H * Real.sqrt R)
    (Real.sqrt ((m : ℝ) * J)) (Anorm J γ) _ _ _ _ (by positivity) (by positivity) (by positivity)
    ht hc (Real.sqrt_nonneg _) hsM (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hu
    (Real.sqrt_nonneg _) hv
  simpa only [starRHSκ, shape, Tsh, gR] using key

open LeafArith KSGapAux in
/-- Arithmetic step at exceptional exponent `θ`: `max(1, Y²/(X_m X_J))^θ ≤ max(1, T)^{2θ}`. -/
theorem exc_arith_ksgap {θ : ℝ} (hθ0 : 0 ≤ θ) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (H J : ℝ),
    0 < R → 0 < m → 1 ≤ H → 1/2 ≤ J → (m : ℝ) * J ≤ H ^ 2 * R → Z0 ≤ Zpar R m H J →
    (1 + Real.log (2 * Ypar R m H J)) * max 1 (Ypar R m H J ^ 2 / (Xm R m * XJ R J)) ^ θ *
        Real.sqrt (((R : ℝ) * m * Xm R m) ^ (ε / 8) * (1 + Real.sqrt (gR R m * m * Xm R m) / R))
      ≤ K * (((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε * max 1 (Tsh R m H J) ^ (2 * θ) *
          Real.sqrt (1 + Real.sqrt (gR R m * m) / R)) := by
  have hδpos : 0 < 7 * ε / 8 := by positivity
  refine ⟨(1 + 1 / (7 * ε / 8)) * 2 ^ (ε / 8) * Real.sqrt 2, by positivity, ?_⟩
  intro R m H J hR hm hH hJ _ hZ
  obtain ⟨h2Y1, h2YP, hRP⟩ := P_bounds hR hm hH hJ hZ
  have hPpos : 0 < (R : ℝ) * m * J * (H * Real.sqrt R) := by linarith
  have hA1 := log_le hδpos h2Y1 h2YP
  have hA1nn : 0 ≤ 1 + Real.log (2 * Ypar R m H J) := by
    have := Real.log_nonneg h2Y1; linarith
  have hA2 := maxY_le_gap hR hm (by linarith : (0 : ℝ) ≤ H) (by linarith : (0 : ℝ) < J) hθ0
  have hA3 := third_le hR hm hε hPpos hRP
  have hPe : ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ (7 * ε / 8) *
      ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ (ε / 8) =
        ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε := by
    rw [← Real.rpow_add hPpos]; congr 1; ring
  calc _ ≤ ((1 + 1 / (7 * ε / 8)) * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ (7 * ε / 8)) *
          max 1 (Tsh R m H J) ^ (2 * θ) *
          (2 ^ (ε / 8) * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ (ε / 8) *
            (Real.sqrt 2 * Real.sqrt (1 + Real.sqrt (gR R m * m) / R))) :=
        mul_le_mul (mul_le_mul hA1 hA2 (by positivity) (by positivity)) hA3 (Real.sqrt_nonneg _)
          (by positivity)
    _ = (1 + 1 / (7 * ε / 8)) * 2 ^ (ε / 8) * Real.sqrt 2 *
          ((((R : ℝ) * m * J * (H * Real.sqrt R)) ^ (7 * ε / 8) *
            ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ (ε / 8)) *
          max 1 (Tsh R m H J) ^ (2 * θ) * Real.sqrt (1 + Real.sqrt (gR R m * m) / R)) := by ring
    _ = _ := by rw [hPe]

/-- **The spectral leaf `RegST2 ∧ Z ≥ Z₀` at exponent `2θ`**, under the gap. -/
theorem exc_main_Zlarge_ksgap {θ : ℝ} (hθpos : 0 < θ) (hθ : θ ≤ 1/4)
    (hG : SurfaceSpecGap (1/4 - θ ^ 2)) :
    RegionBound (fun R m H J τ => RegST2 R m H J τ ∧ ¬ Zpar R m H J < Z0) (2 * θ) := by
  have hθ0 : 0 ≤ θ := hθpos.le
  have hl0 : (0 : ℝ) ≤ 1/4 - θ ^ 2 := by nlinarith
  have hl1 : 1/4 - θ ^ 2 < 1/4 := by nlinarith [sq_pos_of_pos hθpos]
  intro ω hω ε hε
  obtain ⟨KM, hKM, hMel⟩ := exc_mellin' ω hω
  obtain ⟨KS, hKS, hS⟩ := kls_ksgap hθ0 hθ repoSpecData repoSpecData_ok
    (repoSpecData_supportGap hl0 hl1 hG) (ε / 8) (by positivity)
  obtain ⟨KA, hKA, hAr⟩ := exc_arith_ksgap hθ0 ε hε
  refine ⟨KM * KS * (2 * Real.exp 200) * 2 * KA * 2, by positivity, ?_⟩
  intro R m H J τ s γ hA hP
  obtain ⟨hST, hZ⟩ := hP
  have hZ' : Z0 ≤ Zpar R m H J := not_lt.mp hZ
  obtain ⟨hR, hm, hH, hJ, hs⟩ := hA
  have hY : 1 ≤ Ypar R m H J := by
    unfold Ypar; unfold Z0 at hZ'; linarith
  set Y : ℝ := Ypar R m H J with hYdef
  set G : ℝ := max 1 (Y ^ 2 / (Xm R m * XJ R J)) ^ θ with hGdef
  set Fm : ℝ := ((R : ℝ) * m * Xm R m) ^ (ε / 8) * (1 + Real.sqrt (gR R m * m * Xm R m) / R)
    with hFdef
  set W : ℝ := Real.sqrt (1 + J / R) with hWdef
  set A : ℝ := Anorm J γ with hAdef
  set Lg : ℝ := 1 + Real.log (2 * Y) with hLgdef
  have hLg : 0 ≤ Lg := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith)
    linarith
  have hG0 : 0 ≤ G := by positivity
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  set B : ℝ := KS * (2 * Real.exp 200) * Lg * G * Real.sqrt Fm * W * (2 * A) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hhyp : ∀ (g : LogTest Y) (β : ℕ → ℂ), (∀ j, ‖β j‖ ≤ 2 * ‖γ j‖) →
      ‖geomSum R m s J g β‖ ≤ B * derivativeBudget g := by
    intro g β hβ
    have h := hS R m s J β Y g ⟨hR, hm, hJ, hs, hY⟩
    have hAβ := anorm_le_two J β γ hβ
    have hdb := derivativeBudget_nonneg g
    have hc : 0 ≤ KS * Dg g * G * Real.sqrt Fm * W := by
      unfold Dg; positivity
    calc ‖geomSum R m s J g β‖ ≤ KS * Dg g * G * Real.sqrt Fm * W * Anorm J β := h
      _ ≤ KS * Dg g * G * Real.sqrt Fm * W * (2 * A) := mul_le_mul_of_nonneg_left hAβ hc
      _ = B * derivativeBudget g := by rw [hBdef, hLgdef]; unfold Dg; ring
  have hL := hMel R m H J τ s γ B ⟨hR, hm, hH, hJ, hs⟩ hZ' hB0 hhyp
  have hAr' := hAr R m H J hR hm hH hJ hST.2 hZ'
  have hstar := starRHSκ_le_shape (by linarith : (0 : ℝ) ≤ 2 * θ) ε R m H J τ γ hR hH hJ hST.2
  have hC0 : 0 ≤ (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * W * A := by
    have : 0 ≤ H := by linarith
    positivity
  have hK0 : 0 ≤ KM * KS * (2 * Real.exp 200) * 2 := by positivity
  calc LHS ω R m H J τ s γ ≤ KM * (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * B := hL
    _ = (KM * KS * (2 * Real.exp 200) * 2) * (((1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * W * A) *
          (Lg * G * Real.sqrt Fm)) := by rw [hBdef]; ring
    _ ≤ (KM * KS * (2 * Real.exp 200) * 2) * (((1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * W * A) *
          (KA * (((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε * max 1 (Tsh R m H J) ^ (2 * θ) *
            Real.sqrt (1 + Real.sqrt (gR R m * m) / R)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAr' hC0) hK0
    _ = (KM * KS * (2 * Real.exp 200) * 2 * KA) * starRHSκ (2 * θ) ε R m H J τ γ := by
        rw [hWdef, hAdef]; unfold starRHSκ; ring
    _ ≤ (KM * KS * (2 * Real.exp 200) * 2 * KA) * (2 * shape (2 * θ) ε R m H J τ γ) :=
        mul_le_mul_of_nonneg_left hstar (by positivity)
    _ = KM * KS * (2 * Real.exp 200) * 2 * KA * 2 * shape (2 * θ) ε R m H J τ γ := by ring

end BlueMod.Exc

namespace BlueMod

/-- The shape with its `(1+T)^κ` factor removed. -/
noncomputable def shapeRest (ε : ℝ) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ) : ℝ :=
  (1 + |τ|) ^ (7 : ℕ) * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε *
    ((H * Real.sqrt R) ^ 2 * Anorm J γ / (H * Real.sqrt R + Real.sqrt ((m : ℝ) * J))) *
    Real.sqrt (1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 +
      Real.sqrt ((Nat.gcd R m : ℝ) * m) / (R : ℝ)) *
    Real.sqrt (1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 + J / (R : ℝ))

lemma shape_split (κ ε : ℝ) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ) :
    shape κ ε R m H J τ γ = (1 + Exc.Tsh R m H J) ^ κ * shapeRest ε R m H J τ γ := by
  simp only [shape, shapeRest, Exc.Tsh, Exc.gR]
  ring

/-- **Exponent lowering on a region where `T` is bounded.**  If `T ≤ B` on `P`, a bound with
`(1+T)^κ₁` gives one with `(1+T)^κ₂` for any `κ₂ ≤ κ₁`, at the cost of `(1+B)^(κ₁-κ₂)`. -/
theorem RegionBound.lower_of_Tsh_le {P : Region} {κ₁ κ₂ B : ℝ} (h12 : κ₂ ≤ κ₁) (hB : 0 ≤ B)
    (h : RegionBound P κ₁)
    (hT : ∀ R m H J τ, 0 < R → 0 < m → 1 ≤ H → 1/2 ≤ J → P R m H J τ → Exc.Tsh R m H J ≤ B) :
    RegionBound P κ₂ := by
  intro ω hω ε hε
  obtain ⟨K, hK, hb⟩ := h ω hω ε hε
  refine ⟨K * (1 + B) ^ (κ₁ - κ₂), by positivity, ?_⟩
  intro R m H J τ s γ hA hP
  have hb' := hb R m H J τ s γ hA hP
  obtain ⟨hR, hm, hH, hJ, -⟩ := hA
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hJ0 : (0 : ℝ) ≤ J := by linarith
  have hT0 : 0 ≤ Exc.Tsh R m H J := by unfold Exc.Tsh; positivity
  have hTB := hT R m H J τ hR hm hH hJ hP
  have hrest : 0 ≤ shapeRest ε R m H J τ γ := by unfold shapeRest Anorm; positivity
  have h1 : (0 : ℝ) < 1 + Exc.Tsh R m H J := by linarith
  have hpow : (1 + Exc.Tsh R m H J) ^ κ₁ ≤ (1 + B) ^ (κ₁ - κ₂) * (1 + Exc.Tsh R m H J) ^ κ₂ := by
    calc (1 + Exc.Tsh R m H J) ^ κ₁
        = (1 + Exc.Tsh R m H J) ^ (κ₁ - κ₂) * (1 + Exc.Tsh R m H J) ^ κ₂ := by
          rw [← Real.rpow_add h1]; congr 1; ring
      _ ≤ (1 + B) ^ (κ₁ - κ₂) * (1 + Exc.Tsh R m H J) ^ κ₂ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h1.le _)
          exact Real.rpow_le_rpow h1.le (by linarith) (by linarith)
  calc LHS ω R m H J τ s γ ≤ K * shape κ₁ ε R m H J τ γ := hb'
    _ = K * ((1 + Exc.Tsh R m H J) ^ κ₁ * shapeRest ε R m H J τ γ) := by rw [shape_split]
    _ ≤ K * (((1 + B) ^ (κ₁ - κ₂) * (1 + Exc.Tsh R m H J) ^ κ₂) * shapeRest ε R m H J τ γ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hrest) hK.le
    _ = K * (1 + B) ^ (κ₁ - κ₂) * shape κ₂ ε R m H J τ γ := by rw [shape_split]; ring

lemma Tsh_le_Zpar {R m : ℕ} {H J : ℝ} (hm : 0 < m) (hH : 0 ≤ H) (hJ : 0 < J) :
    Exc.Tsh R m H J ≤ Exc.Zpar R m H J := by
  unfold Exc.Tsh Exc.Zpar
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmJ : 0 < Real.sqrt ((m : ℝ) * J) := Real.sqrt_pos.mpr (mul_pos hm' hJ)
  apply div_le_div_of_nonneg_left (by positivity) hmJ
  rw [Real.sqrt_mul hm'.le]
  exact mul_le_mul (Real.sqrt_le_sqrt (le_max_left _ _)) (Real.sqrt_le_sqrt (le_max_left _ _))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma Zpar_lt_one_of_ST4 {R m : ℕ} {H J : ℝ} (hm : 0 < m) (hH : 1 ≤ H) (hJ : 1/2 ≤ J)
    (h : H ^ 2 * R < (m : ℝ) * J) : Exc.Zpar R m H J < 1 := by
  unfold Exc.Zpar
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hJ0 : (0 : ℝ) < J := by linarith
  have hmJ : 0 < Real.sqrt ((m : ℝ) * J) := Real.sqrt_pos.mpr (mul_pos hm' hJ0)
  rw [div_lt_one hmJ]
  have e : H * Real.sqrt R = Real.sqrt (H ^ 2 * R) := by
    rw [Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq (by linarith)]
  rw [e]
  exact Real.sqrt_lt_sqrt (by positivity) h

open FI in
/-- The merged fixed-index leaf (identical to `BlueMod.leaf_fixed_index'` of the top module). -/
theorem leaf_fixed_index_half : RegionBound RegST4 (1/2) :=
  chain_main (oppPost_of specModel kuzOpp_cs) (samePost_of_cs specModel fiInverse_cs)

/-- `RegST4` (`H²R < mJ`): `T < 1`, so the merged `1/2` leaf gives every `κ ∈ [0, 1/2]`. -/
theorem leaf_ST4_lower {κ : ℝ} (hκ : κ ≤ 1/2) : RegionBound RegST4 κ :=
  RegionBound.lower_of_Tsh_le hκ zero_le_one leaf_fixed_index_half
    (fun _ _ _ _ _ _ hm hH hJ hP =>
      ((Tsh_le_Zpar hm (by linarith) (by linarith)).trans (Zpar_lt_one_of_ST4 hm hH hJ hP.2).le))

/-- `RegST2 ∧ Z < Z₀`: `T ≤ Z < 10⁴`, so the merged `1/2` leaf gives every `κ ∈ [0, 1/2]`. -/
theorem leaf_ST2_smallZ_lower {κ : ℝ} (hκ : κ ≤ 1/2) :
    RegionBound (fun R m H J τ => RegST2 R m H J τ ∧ Exc.Zpar R m H J < Exc.Z0) κ :=
  RegionBound.lower_of_Tsh_le (B := Exc.Z0) hκ (by unfold Exc.Z0; norm_num)
    (RegionBound.mono leaf_spectral_main' (fun _ _ _ _ _ h => h.1))
    (fun _ _ _ _ _ _ hm hH hJ hP => (Tsh_le_Zpar hm (by linarith) (by linarith)).trans hP.2.le)

/-- `RegST2` at exponent `2θ`, under the spectral gap `1/4 - θ²`. -/
theorem leaf_ST2_ksgap {θ : ℝ} (hθpos : 0 < θ) (hθ : θ ≤ 1/4)
    (hG : Erdos287.KSGap.SurfaceSpecGap (1/4 - θ ^ 2)) : RegionBound RegST2 (2 * θ) :=
  RegionBound.split (fun R m H J _ => Exc.Zpar R m H J < Exc.Z0)
    (leaf_ST2_smallZ_lower (by linarith)) (Exc.exc_main_Zlarge_ksgap hθpos hθ hG)

/-- **Full target at exponent `2θ`** under the spectral gap `1/4 - θ²` on every `Γ₀(N)`. -/
theorem target_ksgap {θ : ℝ} (hθpos : 0 < θ) (hθ : θ ≤ 1/4)
    (hG : Erdos287.KSGap.SurfaceSpecGap (1/4 - θ ^ 2)) : Target (2 * θ) := by
  unfold Target
  have hκ : (0 : ℝ) ≤ 2 * θ := by linarith
  refine RegionBound.split RegW (RegionBound.mono (leaf_weil' _ hκ) (fun _ _ _ _ _ h => h.2)) ?_
  refine RegionBound.split RegLS
    (RegionBound.mono (leaf_largeSieve' _ hκ) (fun _ _ _ _ _ h => h.2)) ?_
  refine RegionBound.split RegTau
    (RegionBound.mono (leaf_tau' _ hκ) (fun _ _ _ _ _ h => h.2)) ?_
  refine RegionBound.split (fun R m H J _ => (m : ℝ) * J ≤ H ^ 2 * R)
    (RegionBound.mono (leaf_ST2_ksgap hθpos hθ hG) ?_)
    (RegionBound.mono (leaf_ST4_lower (by linarith)) ?_)
  · rintro R m H J τ ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  · rintro R m H J τ ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h1, h2, h3⟩, not_le.mp h4⟩

end BlueMod

namespace Erdos287.KSGap

/-- **Frontier Kloosterman 7/32 from the Kim–Sarnak spectral gap.**
`λ₁(Γ₀(N)) ≥ 975/4096` for every `N` (in the merged module's own Laplacian) implies the platform
statement `Goldbach.DS7.PublishedKloostermanBoundWith (7/32)`. -/
theorem frontier_of_specGap (hG : SurfaceSpecGap (975 / 4096)) :
    Goldbach.DS7.PublishedKloostermanBoundWith (7 / 32) := by
  have hG' : SurfaceSpecGap (1/4 - (7/64 : ℝ) ^ 2) := by
    have e : (1/4 - (7/64 : ℝ) ^ 2) = 975 / 4096 := by norm_num
    rw [e]; exact hG
  have hT := BlueMod.target_ksgap (θ := 7/64) (by norm_num) (by norm_num) hG'
  rw [show (2 * (7/64 : ℝ)) = 7/32 by norm_num] at hT
  intro ω hω hsupp ε hε
  obtain ⟨K, hK, h⟩ := hT ω
    ⟨fun j => hω.of_le (by exact_mod_cast (show (j : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)), hsupp⟩ ε hε
  refine ⟨K, hK, ?_⟩
  intro R m H J τ s γ hR hm hH hJ hs
  intro C g d M T A
  have key := h R m H J τ s γ ⟨hR, hm, hH, hJ, hs⟩ trivial
  unfold BlueMod.LHS at key
  refine Eq.trans_le ?_ (key.trans_eq ?_)
  · rfl
  · simp only [BlueMod.shape, mul_assoc]
    rfl

/-- The same corollary from the Poincaré form of the gap. -/
theorem frontier_of_poincareGap
    (hP : Erdos287.ClassicalDI.Selberg.KSGapPoincare.PoincareSpecGap (975 / 4096)) :
    Goldbach.DS7.PublishedKloostermanBoundWith (7 / 32) :=
  frontier_of_specGap
    (Erdos287.ClassicalDI.Selberg.KSGapPoincare.surfaceSpecGap_of_poincare (by norm_num) hP)

/-- The `1/2` endpoint from Selberg's `3/16` (sanity instance of the same re-threading). -/
theorem half_of_selberg : BlueMod.Target (2 * (1/4)) :=
  BlueMod.target_ksgap (θ := 1/4) (by norm_num) le_rfl
    (by have e : (1/4 - (1/4 : ℝ) ^ 2) = 3/16 := by norm_num
        rw [e]; exact surfaceSpecGap_selberg)

end Erdos287.KSGap

namespace Erdos287.KSGap

/-- Bridge: the merged `WattSum.Cusps.Apex.selberg : WattSum.SurfaceGap 0` is
`SurfaceSpecGap (1/4)`, hence `SurfaceSpecGap (975/4096)` by monotonicity. -/
theorem surfaceSpecGap_of_wattSelberg : SurfaceSpecGap (975 / 4096) := by
  have h4 : SurfaceSpecGap (1 / 4) := fun N hN lam hlam u hu hg => by
    have := WattSum.Cusps.Apex.selberg hN hlam u hu hg
    simpa using this
  exact SurfaceSpecGap.mono (by norm_num) h4

end Erdos287.KSGap

theorem Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32 :
    (Goldbach.DS7.PublishedKloostermanBoundWith (7 / 32)) :=
  Erdos287.KSGap.frontier_of_specGap Erdos287.KSGap.surfaceSpecGap_of_wattSelberg
