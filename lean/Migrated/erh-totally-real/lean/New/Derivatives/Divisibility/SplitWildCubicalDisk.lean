import Lib.GroupScheme.Cubical.IntegralFrame
import Mathlib.Data.Nat.Choose.Lucas
import New.Derivatives.Divisibility.AuxPrimeCubicalSections
import New.Derivatives.Divisibility.SplitWildLines
import New.Derivatives.Divisibility.SplitWildCMCartier
import New.Derivatives.Divisibility.SplitWildExitFraction
import New.Derivatives.Vacuum.EtaleMatchedPoint
import Lib.Shimura.Uniformisation.HolomorphicPair
import Lib.Shimura.AbelianScheme.CubeLaw
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.JointStageNormalization
import New.Derivatives.Divisibility.EtaleMultiplication

/-!
# Geometric JR-002 G1–G6 fixed-prime Schur bound from a single origin `IntegralMarkedDisk`

Connects the signed integral cubical fibre model (`ERH.VacuumDescent.CubicalFibreModel.SignedCharts`,
`MarkedPrincipalCMStage`, `ERH.canonicalCMStage`, `ERH.canonicalCMStageOver`, and `IntegralMarkedDisk`)
directly to the live flagship fixed-support divisibility bound (`p ∣ P.q₁ s`, including `p = 2` and
`p ∣ discr k`):

1. **Separatedness & cubical unit cancellation on an origin disk
   (`originDisk_constantCoeff_eq_origin`, `originDisk_landsIn_multiple`,
   `SignedCharts.power_basis_unit_on_disk`):**
   for ANY `C : SignedCharts σ M E` and ONE origin `IntegralMarkedDisk p` `D`, separatedness forces
   `constantCoeff` to land at `integralBase σ p ≫ M.origin`, so `D ≫ M.multiple m` stays in the
   same origin chart for every `m : ℕ` and yields integral cubical units on `D`.
2. **Prime-power axis & affine étale-chart disk construction
   (`SignedCharts.integralMarkedDisk_of_etaleCoords`, `integralParams_of_primePowerCoefficients`,
   `integralDisk_of_matchedParameters`):**
   constructs `IntegralMarkedDisk p` directly from an affine étale chart `(V, z)` or a
   `MatchedFormalPoint` with integral prime-power axis coefficients.
3. **Complete `M.U`-free geometric G1(i) + G2 + G3 + G4 + G5 → G6 Schur bound on `SignedCharts`
   (`SignedCharts.hasIntegralCube_basis_of_originDisk`, `SignedCharts.rosati_adj_basis_of_originDisk`,
   `SignedCharts.normSimilitude_basis_on_originDisk`,
   `SignedCharts.norm_schurJet_le_of_dvd_q₁_asymmetric_of_originDisk`):**
   discharges ALL of JR-002 G1–G6 (for EVERY `p ∣ P.q₁ s`, including `p = 2` and `p ∣ discr k`) from
   ONE single 1-copy origin `IntegralMarkedDisk p` `D₀` at initial Cartier radii `r₀`, with ZERO
   assumption of `T.U` integrality or `hBθ`.
4. **Zero-premise canonical-stage and M0 `ERH.canonicalCMStage` / `ERH.canonicalCMStageOver` discharge
   (`MarkedPrincipalCMStage.HasSplitWildOriginDisk`,
   `MarkedPrincipalCMStage.norm_schurJet_le_of_dvd_q₁_asymmetric_of_originDisk`,
   `ERH.canonicalCMStage_norm_schurJet_le_of_dvd_q₁_asymmetric`,
   `ERH.canonicalCMStageOver_norm_schurJet_le_of_dvd_q₁_asymmetric`):**
   unconditionally discharges `CubeLaw`, `hrosati`, `h_normSim`, `h_cm_F`/`h_cm_k`, `hunit`/`h_prim`,
   `i_chart`/`B`, and `h_vac` (`T.hasIntegralVacuum`) on `MarkedPrincipalCMStage` and on the M0
   `TM`-independent canonical stage `ERH.canonicalCMStage P s` (and `ERH.canonicalCMStageOver`),
   plus disk/scale monotonicity (`HasSplitWildOriginDisk.{of_disk_ge, of_scale_norm_le, prescribedDisk}`)
   and zero-`IntegralMarkedDisk` étale-chart / Cartier-balance / prime-power constructors.

Next consumer: `carbon-6` (`DivisibilityAssembly.lean`, `Divisibility/All.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space New.stdLattice
open MvPowerSeries Filter Topology

namespace ERH

/-- **Direct zero-shrinking `SplitWildCert` from proved polydisc integrality:**
whenever a constant-one series `θ : MvPowerSeries R ℂ_[p]` has `IntegralCoeffs (θ.rescale t)`,
it satisfies `ERH.SplitWildCert p θ t Δ` for every `0 ≤ Δ` (in particular `Δ = 0`, zero shrinking
loss!) via `SplitWildCert.uncontrolledLimit` with an empty auxiliary factor set. -/
theorem splitWildCert_of_integralCoeffs {R : Type} [Fintype R] [DecidableEq R]
    {p : ℕ} [Fact p.Prime] {θ : MvPowerSeries R ℂ_[p]} {t : R → ℂ_[p]} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hθ₀ : constantCoeff θ = 1)
    (hInt : WildThetaDisc.IntegralCoeffs (θ.rescale t)) :
    ERH.SplitWildCert p θ t Δ :=
  .uncontrolledLimit hΔ Empty (fun _ ↦ θ.rescale t) hθ₀ (fun _ ↦ tendsto_const_nhds)
    (fun _ ↦ ∅) (fun _ e ↦ Empty.elim e) (fun _ e ↦ Empty.elim e) (fun _ _ ↦ 0)
    (fun _ _ ↦ le_rfl) (fun _ ↦ tendsto_const_nhds)
    (fun _ j hj ↦ by simp at hj) (fun _ _ j hj ↦ by simp at hj)
    (fun _ ↦ by simpa using hInt)

end ERH

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Rational valuations for the marked axes are realized by complex
radicals of rational powers of the reading prime. -/
theorem exists_complex_rationalScale {X : Type} (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (v : X → ℚ) :
    ∃ r : X → ℂ, ∀ i, r i ≠ 0 ∧ ‖ιₚ (r i)‖ = (p : ℝ) ^ (-(v i : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h1 (i : X) : ∃ r : ℂ, r ≠ 0 ∧ ‖ιₚ r‖ = (p : ℝ) ^ (-(v i : ℝ)) := by
    let q := v i
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ) ^ q.num) q.den_pos
    have hnorm : ‖ιₚ r‖ = (p : ℝ) ^ (-(q : ℝ)) := by
      refine (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp0.le _) q.den_ne_zero).mp ?_
      rw [← norm_pow, ← map_pow, hr, map_zpow₀, map_natCast, norm_zpow, norm_p_eq_inv,
        inv_zpow, ← Real.rpow_mul_natCast hp0.le]
      have hnum : (-(q : ℝ)) * q.den = -(q.num : ℝ) := by
        rw [Rat.cast_def]; field_simp
      rw [hnum, Real.rpow_neg hp0.le, Real.rpow_intCast]
    have hne : r ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, norm_zero] at hnorm
      exact (Real.rpow_pos_of_pos hp0 _).ne' hnorm.symm
    exact ⟨r, hne, hnorm⟩
  choose r hr using h1
  exact ⟨r, hr⟩

/-- **Complex algebraic scales matching the exact split-wild partner Cartier radii:**
for every stage `s`, every prime `p`, and every `[PadicPlace p]`, there exist nonzero complex
algebraic numbers `r : P.Φ s → ℂ` with `‖ιₚ (r τ)‖ = p ^ (-(1 / (p - 1) - splitWildPartnerGain s p τ))`
(matching `‖M.splitWildUpperRadius 1 τ‖` for every `M : ERH.ThetaModel P s`). -/
theorem exists_complex_splitWildPartnerScale (P : Parameters k) (s p : ℕ)
    [hp : Fact p.Prime] [PadicPlace p] :
    ∃ r : P.Φ s → ℂ, ∀ τ : P.Φ s,
      r τ ≠ 0 ∧ ‖ιₚ (r τ)‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - P.splitWildPartnerGain s p τ)) := by
  simpa using exists_complex_rationalScale p (fun τ ↦ 1 / ((p : ℚ) - 1) - P.splitWildPartnerGain s p τ)

/-- Complex radii for the actual exit gain, after independently shrinking
each marked axis by a rational valuation. -/
theorem exists_complex_splitWildExitScale (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (loss : P.Φ s → ℚ) :
    ∃ r : P.Φ s → ℂ, ∀ τ, r τ ≠ 0 ∧ ‖ιₚ (r τ)‖ =
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - ((P.splitWildExitGain s p τ : ℝ) - (loss τ : ℝ)))) := by
  simpa using exists_complex_rationalScale p
    (fun τ ↦ 1 / ((p : ℚ) - 1) - (P.splitWildExitGain s p τ - loss τ))

open Finset in
/-- Intermediate radii for the actual departure fractions. Going from
step k to k+1 pays precisely the occupied fraction at degree p^(k+1). -/
theorem exists_partialExitScales (P : Parameters k) (s p : ℕ) [hp : Fact p.Prime] [PadicPlace p] :
    let w := primeBelow (realPlaceGaloisClosureC P.F) (p := p)
    ∃ r : P.Φ s → ℕ → ℂ_[p], (∀ i, ‖r i 0‖ = 1) ∧ (∀ i, Antitone (fun k ↦ ‖r i k‖)) ∧
      (∀ i k, ‖(P.exists_splitWildExitScale s p i).choose‖ ≤ ‖r i k‖) ∧
      ∀ i k, let n := p ^ (k + 1)
        ‖r i (k + 1)‖ ^ n = (p : ℝ) ^ (-(1 - P.exitFractionAt p (k + 1) (P.placeRow s i) w)) *
          ‖r i k‖ ^ n := by
  classical
  intro w
  let φ := padicEmbOfPlace (galoisClosureC P.F) (p := p)
  let I := (frobCoset φ 0).card
  let B (i : P.Φ s) (j : ℕ) : ℚ :=
    1 - (P.exitCosetCount p (j+1) (P.placeRow s i) : ℚ) / (I : ℚ)
  have hw := P.primeBelow_realPlaceGaloisClosureC_eq (p := p)
  have hfrac (i j) : P.exitFractionAt p (j+1) (P.placeRow s i) w =
      (P.exitCosetCount p (j+1) (P.placeRow s i) : ℝ) / (I : ℝ) := by
    dsimp only [w]
    rw [← hw, P.exitFractionAt_eq_of_emb (Nat.succ_ne_zero j) (P.placeRow s i) φ,
      card_frobCoset, ← card_frobCoset φ 0]
    rfl
  have hb (i j) : (B i j : ℝ) = 1 - P.exitFractionAt p (j+1) (P.placeRow s i) w := by
    simp only [B, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast, hfrac]
  have hb0 (i j) : 0 ≤ B i j := by
    have h : (0 : ℝ) ≤ (B i j : ℝ) := by rw [hb]; exact sub_nonneg.mpr (P.exitFractionAt_le_one ..)
    exact_mod_cast h
  let v (i : P.Φ s) (l : ℕ) := ∑ j ∈ range l, B i j / (p : ℚ) ^ (j+1)
  obtain ⟨R, hR⟩ := exists_complex_rationalScale p (fun q : P.Φ s × ℕ ↦ v q.1 q.2)
  let r (i : P.Φ s) (j : ℕ) := ιₚ (R (i,j))
  have hr (i j) : ‖r i j‖ = (p : ℝ) ^ (-(v i j : ℝ)) := (hR (i,j)).2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hv (i j) : v i (j+1) = v i j + B i j / (p : ℚ) ^ (j+1) := Finset.sum_range_succ _ _
  have hv0 (i) : Monotone (v i) := monotone_nat_of_le_succ fun j ↦ by
    rw [hv]
    exact le_add_of_nonneg_right (div_nonneg (hb0 i j) (by positivity))
  refine ⟨r, fun i ↦ by simp [hr, v], fun i u z huz ↦ ?_, fun i l ↦ ?_, fun i l ↦ ?_⟩
  · simp only [hr]
    apply Real.rpow_le_rpow_of_exponent_le hp1.le
    exact neg_le_neg (by exact_mod_cast hv0 i huz)
  · have hgeom := (summable_geometric_of_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp1)).comp_injective Nat.succ_injective
    have hs : Summable fun j : ℕ ↦ (B i j : ℝ) * (p : ℝ)⁻¹ ^ (j+1) := hgeom.of_nonneg_of_le
      (fun j ↦ mul_nonneg (by exact_mod_cast hb0 i j) (by positivity))
      (fun j ↦ mul_le_of_le_one_left (by positivity) (by rw [hb]; linarith [P.exitFractionAt_nonneg p (j+1) (P.placeRow s i) w]))
    rw [(P.exists_splitWildExitScale s p i).choose_spec, hr]
    apply Real.rpow_le_rpow_of_exponent_le hp1.le
    apply neg_le_neg
    rw [P.splitWildExitExponent_eq_tsum]
    rw [← Nat.succ_injective.tsum_eq (fun n hn ↦ by cases n <;> simp_all)]
    simp only [Nat.succ_pos, ↓reduceIte]
    simpa [v, div_eq_mul_inv, hb, w] using hs.sum_le_tsum (range l) (fun j _ ↦ mul_nonneg (by exact_mod_cast hb0 i j) (by positivity))
  · intro n
    simp only [hr, ← Real.rpow_mul_natCast hp0.le, ← Real.rpow_add hp0]
    congr 1
    rw [hv]
    push_cast
    rw [hb]
    dsimp only [n]
    rw [Nat.cast_pow]
    field_simp
    ring

end New.Parameters

namespace ERH.VacuumDescent.CubicalFibreModel

section OriginDiskSeparatedness

variable {K E X : Type} [Field K] [Field E] [CMType E] [WeilData E] [Fintype X]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : SignedCharts σ M E) {p : ℕ} [Fact p.Prime] [PadicPlace p]

local notation "V₁" => InfinitePlace E × Unit → ℂ

private lemma specMap_embValRing_subtype_isDominant :
    IsDominant (specMap (embValRing (p := p)).subtype) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]; exact bot_le)⟩

/-- **Separatedness at the origin:** for ANY `IntegralMarkedDisk p` `D` centered at `0` (`x 0 = 0`),
the `constantCoeff` specialization of `(C.originDisk x D).point` equals the integral zero section
`integralBase σ p ≫ M.origin`. -/
theorem SignedCharts.originDisk_constantCoeff_eq_origin
    (x : (X → ℂ) → V₁) (hx0 : x 0 = 0)
    (D : IntegralMarkedDisk p (fun z ↦ (C.integralChartPoint (p := p) (x z)).left)) :
    specMap (constantCoeff (σ := X) (R := embValRing (p := p))) ≫ (C.originDisk x D).point =
      integralBase σ p ≫ M.origin := by
  let f₁ : Spec (CommRingCat.of (embValRing (p := p))) ⟶ M.X :=
    specMap (constantCoeff (σ := X) (R := embValRing (p := p))) ≫ (C.originDisk x D).point
  let f₂ : Spec (CommRingCat.of (embValRing (p := p))) ⟶ M.X :=
    integralBase σ p ≫ M.origin
  have : IsDominant (specMap (embValRing (p := p)).subtype) :=
    specMap_embValRing_subtype_isDominant (p := p)
  have hgen_f1 : specMap (embValRing (p := p)).subtype ≫ f₁ = C.point 0 := by
    dsimp only [f₁]
    rw [← Category.assoc]
    have hcomp : specMap (embValRing (p := p)).subtype ≫
        specMap (constantCoeff (σ := X) (R := embValRing (p := p))) =
        specMap ((embValRing (p := p)).subtype.comp (constantCoeff (σ := X))) :=
      (Spec.map_comp _ _).symm
    rw [hcomp]
    simpa [hx0] using (C.originDisk x D).center
  have hgen_f2 : specMap (embValRing (p := p)).subtype ≫ f₂ = C.point 0 := by
    dsimp only [f₂]
    have h0 : C.point 0 = complexBase σ ≫ M.origin := by
      change (C.expMap 0).left = (0 : Over.mk (complexBase σ) ⟶ M.group).left
      rw [map_zero]
    rw [h0, ← Category.assoc, show specMap (embValRing (p := p)).subtype ≫ integralBase σ p =
      complexBase σ from (Spec.map_comp _ _).symm]
  have hbase_f2 : f₂ ≫ M.group.hom = integralBase σ p := by
    dsimp only [f₂, CubicalFibreModel.origin]
    rw [Category.assoc, (0 : Over.mk (𝟙 _) ⟶ M.group).w]
    exact Category.comp_id _
  have hbase_f1 : f₁ ≫ M.group.hom = integralBase σ p := by
    have hdom_over :
        specMap (embValRing (p := p)).subtype ≫ (f₁ ≫ M.group.hom) =
          specMap (embValRing (p := p)).subtype ≫ integralBase σ p := by
      rw [← Category.assoc, hgen_f1, ← hgen_f2, Category.assoc, hbase_f2]
    have hring : Spec.preimage (f₁ ≫ M.group.hom) ≫ CommRingCat.ofHom (embValRing (p := p)).subtype =
        Spec.preimage (integralBase σ p) ≫ CommRingCat.ofHom (embValRing (p := p)).subtype := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
      exact hdom_over
    have hpre : Spec.preimage (f₁ ≫ M.group.hom) = Spec.preimage (integralBase σ p) := by
      apply CommRingCat.hom_ext
      ext r
      exact congrArg (fun g ↦ g.hom r) hring
    simpa [Spec.map_preimage] using congrArg Spec.map hpre
  exact ext_of_isDominant_of_isSeparated M.group.hom (by rw [hbase_f1, hbase_f2])
    (specMap (embValRing (p := p)).subtype) (by rw [hgen_f1, hgen_f2])

/-- **Automatic chart stability under `[m]`:** if an origin `IntegralMarkedDisk p` lands in
`M.line.opens i`, then its `[m]`-multiple AUTOMATICALLY lands in the SAME chart `M.line.opens i`
for every `m : ℕ`! -/
theorem SignedCharts.originDisk_landsIn_multiple
    (x : (X → ℂ) → V₁) (hx0 : x 0 = 0)
    (D : IntegralMarkedDisk p (fun z ↦ (C.integralChartPoint (p := p) (x z)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk x D).point (M.line.opens i)) (m : ℕ) :
    LandsIn ((C.originDisk x D).point ≫ M.multiple m) (M.line.opens i) := by
  apply New.MarkedFrame.landsIn_of_constantCoeff
  rw [← Category.assoc, C.originDisk_constantCoeff_eq_origin x hx0 D, Category.assoc]
  have h0m : M.origin ≫ M.multiple m = M.origin := by
    change ((0 : Over.mk (𝟙 _) ⟶ M.group) ≫ (m • 𝟙 M.group)).left = _
    simp [comp_nsmul]
  rw [h0m, ← C.originDisk_constantCoeff_eq_origin x hx0 D]
  exact hi.comp _

end OriginDiskSeparatedness

section SplitWildCubicalLines

variable {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : SignedCharts σ M (P.E s))

local notation "Z₁" => P.Φ s × Unit

omit [PadicPlace p] in
private lemma integralCoeffs_of_mem_seriesToCp_range {Z : Type} {F : MvPowerSeries Z ℂ_[p]}
    (hF : F ∈ seriesToCp.range) : WildThetaDisc.IntegralCoeffs F := by
  obtain ⟨G, rfl⟩ := hF
  intro d
  exact (G.coeff d).property

omit [PadicPlace p] in
private lemma integralCoeffs_rescale_of_norm_le_one {Z : Type} {F : MvPowerSeries Z ℂ_[p]}
    (hF : WildThetaDisc.IntegralCoeffs F) {u : Z → ℂ_[p]} (hu : ∀ z, ‖u z‖ ≤ 1) :
    WildThetaDisc.IntegralCoeffs (F.rescale u) := by
  intro d
  rw [MvPowerSeries.coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
  have hprod : ∏ z ∈ d.support, ‖u z ^ d z‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun z _ ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu z)
  exact (mul_le_of_le_one_left (norm_nonneg _) hprod).trans (hF d)

omit [PadicPlace p] in
private lemma integralCoeffs_mul {Z : Type} {F G : MvPowerSeries Z ℂ_[p]}
    (hF : WildThetaDisc.IntegralCoeffs F) (hG : WildThetaDisc.IntegralCoeffs G) :
    WildThetaDisc.IntegralCoeffs (F * G) := by
  have hFm : F ∈ seriesToCp.range := ⟨fun d ↦ ⟨F.coeff d, hF d⟩, rfl⟩
  have hGm : G ∈ seriesToCp.range := ⟨fun d ↦ ⟨G.coeff d, hG d⟩, rfl⟩
  exact integralCoeffs_of_mem_seriesToCp_range (seriesToCp.range.mul_mem hFm hGm)

/-- **Exact cubical basis cancellation on the origin disk:**
for every `m : ℕ` (in particular every `m` coprime to `p`), on an origin `IntegralMarkedDisk p` `D`
landing in `M.line.opens i` with Taylor basis `B`, `((B.map ιₚ) ^ (m ^ 2))` equals
`(B.map ιₚ).rescale m` times a formal series whose rescaling to the disk radii is integral. -/
theorem SignedCharts.power_basis_unit_on_disk
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (a r : P.Φ s → ℂ) (hr : ∀ τ, r τ ≠ 0)
    (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk p (fun z : Z₁ → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * a q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * a q.1) * z q) i))
    (m : ℕ) :
    ∃ V : MvPowerSeries Z₁ ℂ_[p],
      WildThetaDisc.IntegralCoeffs (V.rescale (fun q ↦ ιₚ (r q.1))) ∧
      (B.map ιₚ) ^ (m ^ 2) = ((B.map ιₚ).rescale (fun _ ↦ (m : ℂ_[p]))) * V := by
  let x : (Z₁ → ℂ) → (InfinitePlace (P.E s) × Unit → ℂ) := fun z q ↦ (r q.1 * a q.1) * z q
  have hx0 : x 0 = 0 := by ext q; simp [x]
  have hx_cont : Continuous x := by dsimp only [x]; fun_prop
  let D₀ := C.originDisk x D
  have hm_i : LandsIn (D₀.point ≫ M.multiple m) (M.line.opens i) :=
    C.originDisk_landsIn_multiple x hx0 D hi m
  obtain ⟨U, hU⟩ := D₀.frame (M := M) m i i hi hm_i
  obtain ⟨c, hc_norm, hc_eq⟩ := C.exists_unit_power_basis hS m p
  have hBm : ReadsTaylor ((B.rescale (fun q ↦ r q.1)).rescale (fun _ ↦ (m : ℂ)))
      (fun z ↦ C.basis (m • x z) i) := by
    intro v
    have hsmul : (fun z : ℂ ↦ C.basis (m • x (z • v)) i) =
        fun z : ℂ ↦ C.basis (x (z • ((m : ℂ) • v))) i := by
      funext z; congr 1; funext q
      simp only [x, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]; ring
    rw [hsmul]
    refine ⟨(hB ((m : ℂ) • v)).1, ?_⟩
    rw [← (hB ((m : ℂ) • v)).2, rescale_rescale]
    have hmul : (fun _ : Z₁ ↦ (m : ℂ)) * v = (m : ℂ) • v := by
      funext q; simp [smul_eq_mul]
    rw [hmul]
  have h_lhs := (hB.pow (m ^ 2)).mul hU
  have h_rhs := (readsTaylor_C (X := Z₁) c).mul hBm
  have heq_C :
      (B.rescale (fun q ↦ r q.1)) ^ (m ^ 2) * ((U : MvPowerSeries Z₁ (embValRing (p := p))).map embValRing.subtype) =
        MvPowerSeries.C c * ((B.rescale (fun q ↦ r q.1)).rescale (fun _ ↦ (m : ℂ))) := by
    refine h_lhs.eq_of_germ h_rhs ?_
    have hi0 := D₀.lands_center hi
    have hmul0 : C.point (m • x 0) = C.point 0 := by simp [hx0]
    have hh (v : (Z₁ → ℂ) → (InfinitePlace (P.E s) × Unit → ℂ)) (hv : Continuous v)
        (hv0 : LandsIn (C.point (v 0)) (M.line.opens i)) :
        ∀ᶠ z : Z₁ → ℂ in 𝓝 0, LandsIn (C.point (v z)) (M.line.opens i) :=
      (hv.tendsto 0).eventually ((C.holomorphic _ (PointFn.isRegularOn_ofSection 0) hv0).1)
    filter_upwards [hh x hx_cont hi0, hh (fun z ↦ m • x z) (hx_cont.const_smul m) (by
        have h0' : C.point (m • x 0) = C.point (x 0) := by simp [hx0]
        rwa [h0'])] with z hzi hzm
    exact hc_eq (x z) i i hzi hzm
  -- Map `heq_C` to `ℂ_[p]` via `ιₚ` and invert the integral unit `U`.
  let t : Z₁ → ℂ_[p] := fun q ↦ ιₚ (r q.1)
  have ht_ne (q : Z₁) : t q ≠ 0 := (map_ne_zero ιₚ).2 (hr q.1)
  let U_cp : MvPowerSeries Z₁ ℂ_[p] := ((U : MvPowerSeries Z₁ (embValRing (p := p))).map embValRing.subtype).map ιₚ
  let Uinv_cp : MvPowerSeries Z₁ ℂ_[p] := ((U⁻¹.val : MvPowerSeries Z₁ (embValRing (p := p))).map
      embValRing.subtype).map ιₚ
  have hU_mul : U_cp * Uinv_cp = 1 := by
    dsimp only [U_cp, Uinv_cp]
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have hUinv_int : WildThetaDisc.IntegralCoeffs Uinv_cp := by
    intro d
    dsimp only [Uinv_cp]
    rw [coeff_map, coeff_map]
    exact (U⁻¹.val.coeff d).property
  have hc_int : WildThetaDisc.IntegralCoeffs (MvPowerSeries.C (ιₚ c) : MvPowerSeries Z₁ ℂ_[p]) := by
    intro d
    by_cases hd : d = 0
    · subst hd; simp [coeff_C, hc_norm]
    · simp [coeff_C, hd]
  let V_t : MvPowerSeries Z₁ ℂ_[p] := MvPowerSeries.C (ιₚ c) * Uinv_cp
  have hVt_int : WildThetaDisc.IntegralCoeffs V_t := integralCoeffs_mul hc_int hUinv_int
  have heq_cp := congrArg (MvPowerSeries.map ιₚ) heq_C
  simp only [map_mul, map_pow, map_C, map_rescale, Function.comp_def, map_natCast] at heq_cp
  change ((B.map ιₚ).rescale t) ^ (m ^ 2) * U_cp =
      MvPowerSeries.C (ιₚ c) * (((B.map ιₚ).rescale t).rescale (fun _ ↦ (m : ℂ_[p]))) at heq_cp
  have heq_t : ((B.map ιₚ).rescale t) ^ (m ^ 2) =
      (((B.map ιₚ).rescale (fun _ ↦ (m : ℂ_[p]))).rescale t) * V_t := by
    have h1 := congrArg (· * Uinv_cp) heq_cp
    rw [mul_assoc, hU_mul, mul_one] at h1
    rw [h1, rescale_rescale, rescale_rescale]
    have hcomm : (fun _ : Z₁ ↦ (m : ℂ_[p])) * t = t * (fun _ : Z₁ ↦ (m : ℂ_[p])) := mul_comm _ _
    rw [hcomm]
    dsimp only [V_t]
    ring
  refine ⟨V_t.rescale t⁻¹, ?_, ?_⟩
  · have ht_inv : t⁻¹ * t = 1 := funext fun q ↦ inv_mul_cancel₀ (ht_ne q)
    rw [rescale_rescale, ht_inv, rescale_one]
    exact hVt_int
  · have htr : t * t⁻¹ = 1 := funext fun q ↦ mul_inv_cancel₀ (ht_ne q)
    have h := congrArg (rescale t⁻¹) heq_t
    simp only [map_pow, map_mul, rescale_rescale, htr, rescale_one, RingHom.id_apply] at h
    rw [mul_assoc, htr, mul_one] at h
    exact h

/-- On a marked disk with independent radii, every permitted torsion translate
of the vacuum jet is its unshifted analytic basis times an integral series.
The basis is common to all denominators and the radius of each mark is retained. -/
theorem SignedCharts.exists_translatedJetFactor_on_disk
    (T : ThetaModel P s)
    (r : P.Φ s → ℂ) (hr_ne : ∀ τ, r τ ≠ 0)
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1)
    (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk p (fun z : Z₁ → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * T.s_upper q.1) * z q)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * T.s_upper q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * T.s_upper q.1) * z q) i))
    (γ : P.E s) (m : ℕ) (hm : p.Coprime m)
    (hγ_mem : finiteImage id ((m : P.E s) * γ) ∈ Ô (P.E s)) :
    let W := stdSpace (P.E s) Unit
    ∃ H : MvPowerSeries Z₁ ℂ_[p],
      WildThetaDisc.IntegralCoeffs (H.rescale (fun q ↦ ιₚ (r q.1))) ∧
      (W.jetSeriesPi T.s_upper
        (W.ϱ (finVec (fun _ : Unit ↦ finiteImage id γ)) (T.a • W.vacElem))).map ιₚ =
          B.map ιₚ * H := by
  have hcleared := C.clearedTorsionFactors T T.s_upper r hr_ne S hS hunit B D hi hB
  have hγ_lat : m • (fun _ : Unit ↦ γ) ∈ idealLattice (P.E s) Unit := by
    intro ⟨⟩
    simpa [nsmul_eq_mul, finiteImage] using hγ_mem
  obtain ⟨H₁, hH₁_mem, hH₁_eq⟩ := hcleared (fun _ : Unit ↦ γ) m hm hγ_lat
  obtain ⟨V, hV_int, hB_eq⟩ := C.power_basis_unit_on_disk S hS T.s_upper r hr_ne B D hi hB m
  have hH₁_int : WildThetaDisc.IntegralCoeffs (H₁.rescale (fun q ↦ ιₚ (r q.1))) :=
    integralCoeffs_of_mem_seriesToCp_range hH₁_mem
  let W := stdSpace (P.E s) Unit
  have hm_norm : ‖(m : ℂ_[p])‖ = 1 := hm.norm_natCast_eq_one ℂ_[p]
  have hm_ne : (m : ℂ_[p]) ≠ 0 := norm_pos_iff.1 (by rw [hm_norm]; exact zero_lt_one)
  have hm_inv_norm : ‖(m : ℂ_[p])⁻¹‖ = 1 := by rw [norm_inv, hm_norm, inv_one]
  -- Rescale `hH₁_eq` by `m⁻¹` to strip the `m` factor from `W.jetSeriesPi (m * T.s_upper)`.
  have hJ_m :
      (W.jetSeriesPi (fun τ ↦ (m : ℂ) * T.s_upper τ)
          (W.ϱ (finVec (finiteImage (fun _ : Unit ↦ γ))) (T.a • W.vacElem))).map ιₚ =
        ((W.jetSeriesPi T.s_upper
          (W.ϱ (finVec (fun _ : Unit ↦ finiteImage id γ)) (T.a • W.vacElem))).map ιₚ).rescale
            (fun _ ↦ (m : ℂ_[p])) := by
    have hfin : finiteImage (fun _ : Unit ↦ γ) = fun _ : Unit ↦ finiteImage id γ :=
      funext fun ⟨⟩ ↦ rfl
    rw [hfin, W.jetSeriesPi_mul_eq_rescale (fun _ ↦ (m : ℂ)) T.s_upper, map_rescale]
    have hcomp : (ιₚ ∘ fun _ : Z₁ ↦ (m : ℂ)) = fun _ : Z₁ ↦ (m : ℂ_[p]) := by
      funext _; simp
    rw [hcomp]
  have h1_res : (fun z : Z₁ ↦ (1 : P.Φ s → ℂ_[p]) z.1) = 1 := rfl
  dsimp only at hH₁_eq
  rw [h1_res, rescale_one, RingHom.id_apply] at hH₁_eq
  rw [hJ_m, hB_eq, mul_assoc] at hH₁_eq
  have h_unscaled := congrArg (rescale (fun _ : Z₁ ↦ (m : ℂ_[p])⁻¹)) hH₁_eq
  have hminv : (fun _ : Z₁ ↦ (m : ℂ_[p])) * (fun _ : Z₁ ↦ (m : ℂ_[p])⁻¹) = 1 :=
    funext fun _ ↦ mul_inv_cancel₀ hm_ne
  simp only [map_mul, rescale_rescale, hminv, rescale_one, RingHom.id_apply] at h_unscaled
  refine ⟨V.rescale (fun _ ↦ (m : ℂ_[p])⁻¹) * H₁.rescale (fun _ ↦ (m : ℂ_[p])⁻¹), ?_, h_unscaled⟩
  rw [map_mul]
  apply integralCoeffs_mul
  · rw [rescale_rescale, mul_comm, ← rescale_rescale]
    exact integralCoeffs_rescale_of_norm_le_one hV_int (fun _ ↦ hm_inv_norm.le)
  · rw [rescale_rescale, mul_comm, ← rescale_rescale]
    exact integralCoeffs_rescale_of_norm_le_one hH₁_int (fun _ ↦ hm_inv_norm.le)

/-- Integrality of the ratio of the unshifted basis to the normalized theta
series extends to the prefactor of every prime-to-`p` rational translate
on exactly the same disk. -/
theorem SignedCharts.integral_linePrefactor_on_disk
    (T : ThetaModel P s)
    (r : P.Φ s → ℂ) (hr_ne : ∀ τ, r τ ≠ 0)
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1)
    (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk p (fun z : Z₁ → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * T.s_upper q.1) * z q)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * T.s_upper q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * T.s_upper q.1) * z q) i))
    (hBθ : WildThetaDisc.IntegralCoeffs
      ((B.map ιₚ * (rename (fun τ ↦ (τ, ())) ((thetaModelNormU P T).map (ιₚ.comp T.K.val.toRingHom))).invOfUnit 1).rescale
        (fun q ↦ ιₚ (r q.1))))
    (γ : P.E s) (m : ℕ) (hm : p.Coprime m)
    (hγ_mem : finiteImage id ((m : P.E s) * γ) ∈ Ô (P.E s)) :
    WildThetaDisc.IntegralCoeffs ((T.splitWildLinePrefactor (p := p) (finiteImage id γ)).rescale
      (fun q ↦ ιₚ (r q.1))) := by
  obtain ⟨H, hH, hjet⟩ := C.exists_translatedJetFactor_on_disk T r hr_ne S hS hunit B D hi hB γ m hm hγ_mem
  unfold ThetaModel.splitWildLinePrefactor
  dsimp only at hjet ⊢
  rw [hjet, mul_right_comm, map_mul]
  exact integralCoeffs_mul hBθ hH

/-- Schur entries on the actual level-one source lattice at a fixed reading.
Each mark pays its own loss, through the number of boxes at that mark.
The two coefficient assumptions concern only the unshifted disk. -/
theorem SignedCharts.norm_schurJet_le_on_exitDisk
    (T : ThetaModel P s)
    (r : P.Φ s → ℂ) (hr_ne : ∀ τ, r τ ≠ 0)
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1)
    (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk p (fun z : Z₁ → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * T.s_upper q.1) * z q)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * T.s_upper q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * T.s_upper q.1) * z q) i))
    (hBθ : WildThetaDisc.IntegralCoeffs
      ((B.map ιₚ * (rename (fun τ ↦ (τ, ())) ((thetaModelNormU P T).map (ιₚ.comp T.K.val.toRingHom))).invOfUnit 1).rescale
        (fun q ↦ ιₚ (r q.1))))
    (hθ : WildThetaDisc.IntegralCoeffs (((thetaModelNormU P T).map
      (ιₚ.comp T.K.val.toRingHom)).rescale (fun τ ↦ ιₚ (r τ))))
    (loss : P.Φ s → ℝ) (hr : ∀ τ, ‖ιₚ (r τ)‖ = (p : ℝ) ^
      (-(1 / ((p : ℝ) - 1) - ((P.splitWildExitGain s p τ : ℝ) - loss τ))))
    (hv : P.HasIntegralVacuum)
    (hprim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ T.F_vac 0)‖ = 1)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (c : P.Φ s → ℂ) (hc : ∀ τ, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N := Fintype.card n'
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
      (fun τ ↦ c τ * T.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (diagramDigitSumLoss p κ N - ∑ τ : P.Φ s,
        ((P.splitWildExitGain s p τ : ℝ) - loss τ) * boxesAt κ N τ) := by
  classical
  let t (τ : P.Φ s) := ιₚ (r τ)
  let gain (τ : P.Φ s) : ℝ := P.splitWildExitGain s p τ - loss τ
  let θ := (thetaModelNormU P T).map (ιₚ.comp T.K.val.toRingHom)
  have hθ₀ : constantCoeff θ = 1 := by
    dsimp only [θ]
    rw [constantCoeff_map, constantCoeff_thetaModelNormU, map_one]
  have cert := splitWildCert_of_integralCoeffs (Δ := 0) le_rfl hθ₀ hθ
  change SplitWildCert p ((thetaModelNormU P T).map _) t 0 at cert
  rw [thetaModelNormU_eq_smul] at cert
  let model := T.splitWildModel p t gain hr 0 le_rfl cert
  let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  have hspan : f ∈ thetaModelStandardSpan (p := p) P V T 1 := by
    rw [← standardData_eq_thetaModelStandardSpan P V T hv hprim]
    exact hf
  have hrows := T.hasRowProducts_of_linePrefactors t gain hr 0 le_rfl (cert := cert)
    (fun γ m hm hγ ↦ .direct (C.integral_linePrefactor_on_disk T r hr_ne S hS hunit B D hi hB hBθ γ m hm hγ)) n n'
  have hjet := model.norm_schurJet_le hrows hspan hκ i' i
  have hprod : ∏ τ : P.Φ s, ‖ιₚ (c τ)‖ ^ boxesAt κ (Fintype.card n') τ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun τ _ ↦
      pow_le_one₀ (norm_nonneg _) (hc τ)
  rw [V.jetSeriesPi_mul_eq_rescale, schurJet_rescale_pi hκ, Matrix.smul_apply,
    smul_eq_mul, map_mul, norm_mul, map_prod, norm_prod]
  simp only [map_pow, norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg _) hprod).trans ?_
  simpa only [model, ThetaModel.splitWildModel, gain, id_eq, mul_zero, add_zero] using hjet

/-- When the geometric estimate is on the physical Hermitian basis itself,
its integral product with the translated factor gives the fixed-prime Schur
bound directly. This consumes the estimate on the chosen frame. -/
theorem SignedCharts.norm_schurJet_le_of_integralBasis
    (T : ThetaModel P s)
    (r : P.Φ s → ℂ) (hr_ne : ∀ τ, r τ ≠ 0)
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1)
    (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk p (fun z : Z₁ → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * T.s_upper q.1) * z q)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * T.s_upper q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * T.s_upper q.1) * z q) i))
    (hInt : WildThetaDisc.IntegralCoeffs ((B.map ιₚ).rescale (fun q ↦ ιₚ (r q.1))))
    (loss : P.Φ s → ℝ) (hr : ∀ τ, ‖ιₚ (r τ)‖ = (p : ℝ) ^
      (-(1 / ((p : ℝ) - 1) - ((P.splitWildExitGain s p τ : ℝ) - loss τ))))
    (hv : P.HasIntegralVacuum)
    (hprim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ T.F_vac 0)‖ = 1)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (c : P.Φ s → ℂ) (hc : ∀ τ, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N := Fintype.card n'
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
      (fun τ ↦ c τ * T.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (diagramDigitSumLoss p κ N - ∑ τ : P.Φ s,
        ((P.splitWildExitGain s p τ : ℝ) - loss τ) * boxesAt κ N τ) := by
  classical
  let t (τ : P.Φ s) := ιₚ (r τ)
  let gain (τ : P.Φ s) : ℝ := P.splitWildExitGain s p τ - loss τ
  let model : SplitWildThetaModel (P.E s) p :=
    { R := P.Φ s
      row := id
      t := t
      gain := gain
      ht := hr
      θ := 1
      Δ := 0
      hΔ := le_rfl
      cert := splitWildCert_of_integralCoeffs le_rfl (map_one _) (by
        rw [map_one]
        intro d
        by_cases h : d = 0 <;> simp [coeff_one, h]) }
  let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  have hspan : f ∈ thetaModelStandardSpan (p := p) P V T 1 := by
    rw [← standardData_eq_thetaModelStandardSpan P V T hv hprim]
    exact hf
  have hrows : model.HasRowProducts T.s_upper (thetaModelGenSet (p := p) P V T 1) := by
    intro g hg
    have hraw := T.generatorJet_integral_of_translatedLines t (fun γ m hm hγ ↦ by
      obtain ⟨H, hH, eq⟩ := C.exists_translatedJetFactor_on_disk T r hr_ne S hS hunit B D hi hB γ m hm hγ
      dsimp only
      rw [eq, map_mul]
      exact integralCoeffs_mul hInt hH) g hg
    refine ⟨0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, _, .direct hraw, ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have hjet := model.norm_schurJet_le hrows hspan hκ i' i
  have hprod : ∏ τ : P.Φ s, ‖ιₚ (c τ)‖ ^ boxesAt κ (Fintype.card n') τ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun τ _ ↦
      pow_le_one₀ (norm_nonneg _) (hc τ)
  rw [V.jetSeriesPi_mul_eq_rescale, schurJet_rescale_pi hκ, Matrix.smul_apply,
    smul_eq_mul, map_mul, norm_mul, map_prod, norm_prod]
  simp only [map_pow, norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg _) hprod).trans ?_
  simpa only [model, gain, id_eq, mul_zero, add_zero] using hjet

end SplitWildCubicalLines

section ValuativeCoordinates

open New.MarkedFrame PointFn CommRingCat

variable {X Y : Type} [Fintype X] [Fintype Y] {Z : Scheme.{0}}
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {e : (X → ℂ) → (Spec (of ℂ) ⟶ Z)}

/-- An affine Taylor point descends coefficient by coefficient when its regular
functions read integrally. Its complexification is the original Taylor point. -/
private theorem integralDisk_of_affineTaylor
    (he : HolomorphicAt e 0) {x : Spec (of (MvPowerSeries X ℂ)) ⟶ Z}
    (hx : IsTaylorPoint e x) {W : Z.Opens} (hW : IsAffineOpen W) (hxW : LandsIn x W)
    (hcoeff : ∀ g : Γ(Z, W), WildThetaDisc.IntegralCoeffs ((ofSection g _ x).map ιₚ)) :
    ∃ D : IntegralMarkedDisk p e, LandsIn D.point W ∧
      specMap (MvPowerSeries.map (σ := X) (embValRing (p := p)).subtype) ≫ D.point = x := by
  let ι := MvPowerSeries.map (σ := X) (embValRing (p := p)).subtype
  let ev := (evalSection x hxW).hom
  let lift (g : Γ(Z, W)) : MvPowerSeries X (embValRing (p := p)) := fun d ↦
    ⟨coeff d (ev g), by
      change ‖ιₚ (coeff d (ev g))‖ ≤ 1
      simpa only [ev, ← ofSection_eq hxW, coeff_map] using hcoeff g d⟩
  have inj : Function.Injective ι := by
    intro a b hab
    ext d
    exact congrArg (coeff d) hab
  have hl (g : Γ(Z, W)) : ι (lift g) = ev g := rfl
  let L : Γ(Z, W) →+* MvPowerSeries X (embValRing (p := p)) :=
    { toFun := lift
      map_zero' := inj ((hl 0).trans ((map_zero ev).trans (map_zero ι).symm))
      map_one' := inj ((hl 1).trans ((map_one ev).trans (map_one ι).symm))
      map_add' := fun a b ↦ inj (by rw [hl, map_add, map_add, hl, hl])
      map_mul' := fun a b ↦ inj (by rw [hl, map_mul, map_mul, hl, hl]) }
  let u := specMap L ≫ hW.fromSpec
  have hu : specMap ι ≫ u = x := by
    rw [show u = _ from rfl, ← Category.assoc, ← Spec.map_comp]
    exact (congrArg (fun f ↦ Spec.map f ≫ hW.fromSpec) (hom_ext (RingHom.ext hl))).trans
      (map_evalSection_fromSpec hW hxW)
  have hbase : specMap ((embValRing (p := p)).subtype.comp (constantCoeff (σ := X))) =
      specMap (constantCoeff (σ := X) (R := ℂ)) ≫ specMap ι := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply hom_ext
    ext1 f
    exact (constantCoeff_map (embValRing (p := p)).subtype f).symm
  have hcenter : specMap ((embValRing (p := p)).subtype.comp (constantCoeff (σ := X))) ≫ u = e 0 := by
    rw [hbase, Category.assoc, hu, hx.constantCoeff_comp]
  refine ⟨⟨u, hcenter, ?_⟩, landsIn_fromSpec hW _, hu⟩
  intro V g hg hin v
  have h0 : LandsIn (e 0) V := hcenter ▸ hin.comp _
  refine ⟨(he hg h0).2.comp_of_eq (by fun_prop : AnalyticAt ℂ (fun b : ℂ ↦ b • v) 0) (zero_smul ℂ v), ?_⟩
  have hread := (hx h0).2 g hg v
  rw [← hu, hg (ofHom ι) u hin] at hread
  exact hread

/-- An integral parameter chart on the base change to the valuation ring
suffices to construct the entire rescaled disk. Only its parameter series
are tested. All other regular functions are pulled back from the same
integral formal point. -/
theorem integralDisk_of_matchedParameters (he : HolomorphicAt e 0)
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ Z} (hx : IsTaylorPoint e x)
    {I : Spec (of (MvPowerSeries Y (valRingCp p))) ⟶ Z} {W : Z.Opens}
    (hW : IsAffineOpen W) (hxW : LandsIn x W) (hiW : LandsIn I W)
    (T : Y → MvPowerSeries X ℂ_[p]) (hT : ∀ y, constantCoeff (T y) = 0)
    (hcmp : specMap (MvPowerSeries.map (σ := X) ιₚ) ≫ x = specMap (coordinatePullback T hT) ≫ I)
    (c : X → ℂ) (hint : ∀ y, WildThetaDisc.IntegralCoeffs ((T y).rescale (ιₚ ∘ c))) :
    ∃ D : IntegralMarkedDisk p (fun w ↦ e (c * w)), LandsIn D.point W ∧
      specMap (MvPowerSeries.map (σ := X) (embValRing (p := p)).subtype) ≫ D.point =
        specMap (rescale c) ≫ x := by
  have h0 : c * (0 : X → ℂ) = 0 := mul_zero _
  have hx' : IsTaylorPoint (fun w ↦ e (c * w)) (specMap (rescale c) ≫ x) := by
    intro V hV
    obtain ⟨hxV, hr⟩ := hx (by simpa only [h0] using hV)
    refine ⟨hxV.comp _, fun g hg v ↦ ?_⟩
    rw [hg (ofHom (rescale c)) x hxV]
    change alongLine v (rescale c (g _ x)) = _
    rw [show alongLine v (rescale c (g _ x)) = alongLine (c * v) (g _ x) by
      simp only [alongLine, RingHom.coe_comp, Function.comp_apply, rescale_rescale], hr g hg]
    congr 1
    funext b
    change g _ (e (b • (c * v))) = g _ (e (c * (b • v)))
    rw [mul_smul_comm]
  have he' : HolomorphicAt (fun w ↦ e (c * w)) 0 :=
    (show HolomorphicAt e (c * 0) by simpa only [h0] using he).comp (g := fun w : X → ℂ ↦ c * w) (v₀ := 0) (by fun_prop)
  apply integralDisk_of_affineTaylor he' hx' hW (hxW.comp _)
  intro g
  have ev : (ofSection g _ x).map ιₚ = coordinatePullback T hT (ofSection g _ I) := by
    change (ofHom (MvPowerSeries.map (σ := X) ιₚ)).hom (ofSection g _ x) = _
    rw [← isRegularOn_ofSection g (ofHom (MvPowerSeries.map (σ := X) ιₚ)) x hxW, hcmp,
      isRegularOn_ofSection g (ofHom (coordinatePullback T hT)) I hiW]
    rfl
  rw [isRegularOn_ofSection g (ofHom (rescale c)) x hxW]
  change WildThetaDisc.IntegralCoeffs (MvPowerSeries.map ιₚ (rescale c (ofSection g _ x)))
  rw [map_rescale, ev]
  have hF (d) : ‖coeff d (seriesToCp (ofSection g _ I))‖ ≤ 1 := (coeff d (ofSection g _ I)).property
  simpa only [coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, substAlgHom_apply] using
    (WildThetaDisc.integralCoeffs_rescale_subst_of_cartier hF hT hint).1

omit [Fintype X] [PadicPlace p] in
/-- Smooth regular functions are integral on the closed ordinary disk. The
factorial at each mark is paid separately, including its boundary. -/
theorem integralCoeffs_of_smoothChart (D : SmoothChart p X)
    {F : MvPowerSeries X ℂ_[p]} (hF : F ∈ D.ring)
    {c : X → ℂ_[p]} (hc : ∀ i, ‖c i‖ ≤ (p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) :
    WildThetaDisc.IntegralCoeffs (F.rescale c) := by
  intro d
  have hjet := norm_jet_le_one_of_pderiv_mem D.eval_integral D.deriv_mem
    (φ := (valRingCp p).subtype) (fun a ↦ a.property) (MvPolynomial.monomial d 1) hF
  simp only [MvPolynomial.map_monomial, map_one, jet_monomial, one_mul, norm_mul] at hjet
  rw [coeff_rescale, norm_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans hjet
  simp only [Finsupp.prod, norm_prod, norm_pow]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro i _
  exact (norm_pow_le_norm_factorial_succ (hc i) (d i)).trans (by
    rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))

omit [PadicPlace p] in
private theorem subst_two_increments (b : Fin 2 → X → ℂ_[p])
    (u : Fin 2 → X → ℂ_[p]) (F : MvPowerSeries X ℂ_[p]) :
    (New.MarkedFrame.pull u F).subst (fun v : Fin 2 × X ↦ b v.1 v.2 • MvPowerSeries.X v.2) =
      F.rescale (fun i ↦ u 0 i * b 0 i + u 1 i * b 1 i) := by
  let A (v : Fin 2 × X) : MvPowerSeries X ℂ_[p] := b v.1 v.2 • MvPowerSeries.X v.2
  have hA : HasSubst A := hasSubst_of_constantCoeff_zero (by simp [A])
  change (New.MarkedFrame.pull u F).subst A = _
  rw [New.MarkedFrame.pull, substAlgHom_apply, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp)) hA,
    rescale_eq_subst]
  congr 1
  funext i
  rw [← coe_substAlgHom hA, map_sum, Fin.sum_univ_two]
  simp [substAlgHom_apply, subst_X hA, A, smul_smul, add_smul]

/-- The integral addition law assembles disks for separate marked directions
at arbitrary radii. This also works when their supports overlap. -/
theorem integralParams_add {t : X → ℂ} (M : MatchedFormalPoint e t p Y) (a b : X → ℂ_[p])
    (ha : ∀ y, WildThetaDisc.IntegralCoeffs ((M.param y).rescale a))
    (hb : ∀ y, WildThetaDisc.IntegralCoeffs ((M.param y).rescale b)) (y : Y) :
    WildThetaDisc.IntegralCoeffs ((M.param y).rescale (a + b)) := by
  let v : Fin 2 → X → ℂ_[p] := ![a,b]
  let L (j : Fin 2 × X) : MvPowerSeries X ℂ_[p] := v j.1 j.2 • MvPowerSeries.X j.2
  have hL : HasSubst L := hasSubst_of_constantCoeff_zero (by simp [L])
  have hblock (q : Fin 2 × Y) : (block M.param q).subst L = (M.param q.2).rescale (v q.1) := by
    rw [block, show L = _ from rfl, subst_two_increments]
    rcases q with ⟨j, z⟩
    fin_cases j <;> simp
  have hh := congrArg (fun f : MvPowerSeries (Fin 2 × X) ℂ_[p] ↦ f.subst L) (M.addition y)
  change (New.MarkedFrame.pull _ _).subst L = ((seriesToCp _).subst _).subst L at hh
  rw [show L = _ from rfl, subst_two_increments] at hh
  have hh' : (M.param y).rescale (a + b) =
      (seriesToCp (M.law y)).subst (fun q : Fin 2 × Y ↦ (M.param q.2).rescale (v q.1)) := by
    have hs : HasSubst (block M.param) := hasSubst_of_constantCoeff_zero fun q ↦
      (origin_pull ..).trans (M.centered q.2)
    rw [subst_comp_subst_apply hs hL] at hh
    simpa only [one_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      ← Pi.add_def, hblock] using hh
  rw [hh']
  have hunit (q : Fin 2 × Y) :
      WildThetaDisc.IntegralCoeffs ((M.param q.2).rescale (v q.1)) := by
    obtain ⟨j,z⟩ := q
    fin_cases j
    · exact ha z
    · exact hb z
  have h := WildThetaDisc.integralCoeffs_rescale_subst_of_cartier (t := (1 : X → ℂ_[p]))
    (H := seriesToCp (M.law y)) (fun d ↦ (coeff d (M.law y)).property)
    (fun q : Fin 2 × Y ↦ (origin_rescale (v q.1) (M.param q.2)).trans (M.centered q.2))
    (fun q ↦ by simpa only [rescale_one, RingHom.id_apply] using hunit q)
  simpa only [rescale_one, RingHom.id_apply] using h.1

/-- At any ramified reading it suffices to bound the pure marked rays of the
actual exponential. All mixed terms follow from its integral addition law. -/
theorem integralParams_of_axes [DecidableEq X] {t : X → ℂ} (M : MatchedFormalPoint e t p Y)
    (a : X → ℂ_[p]) (h : ∀ i y, WildThetaDisc.IntegralCoeffs
      ((M.param y).rescale (Pi.single i (a i)))) (y : Y) :
    WildThetaDisc.IntegralCoeffs ((M.param y).rescale a) := by
  have hpartial (s : Finset X) : ∀ z, WildThetaDisc.IntegralCoeffs
      ((M.param z).rescale (∑ i ∈ s, Pi.single i (a i))) := by
    induction s using Finset.induction_on with
    | empty => simp [M.centered, WildThetaDisc.IntegralCoeffs]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact integralParams_add M _ _ (h i) ih
  have hsum : ∑ i : X, Pi.single i (a i) = a := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [hsum] using hpartial Finset.univ y

/-- Pure coefficients suffice for the marked disk. The input contains one
integer exponent per marked tangent and no coefficients of mixed monomials. -/
theorem integralParams_of_pureCoefficients {t : X → ℂ} (M : MatchedFormalPoint e t p Y)
    (a : X → ℂ_[p]) (h : ∀ i y n, ‖a i ^ n * coeff (Finsupp.single i n) (M.param y)‖ ≤ 1)
    (y : Y) : WildThetaDisc.IntegralCoeffs ((M.param y).rescale a) := by
  classical
  apply integralParams_of_axes M a _ y
  intro i z d
  rw [coeff_rescale]
  by_cases hd : d = Finsupp.single i (d i)
  · obtain ⟨n, rfl⟩ : ∃ n, d = Finsupp.single i n := ⟨d i, hd⟩
    let b : X → ℂ_[p] := Pi.single i (a i)
    rw [Finsupp.prod_single_index (h := fun (k : X) (m : ℕ) ↦ b k ^ m) (pow_zero (b i))]
    rw [show b i = a i by simp [b]]
    exact h i z n
  · have hj : ∃ j, j ≠ i ∧ d j ≠ 0 := by
      by_contra! h0
      exact hd (Finsupp.ext fun j ↦ by
        by_cases hji : j = i
        · subst j; simp
        · simp [h0 j hji, hji])
    obtain ⟨j, hji, hj⟩ := hj
    rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj)
      (by simp [Pi.single_eq_of_ne hji, hj]), zero_mul, norm_zero]
    exact zero_le_one

section PrimePowerAxes

open Finset IsUltrametricDist

omit [Fintype X] [PadicPlace p] in
private def integralBox (d : X →₀ ℕ) : Subring (MvPowerSeries X ℂ_[p]) where
  carrier := {F | ∀ b ≤ d, ‖coeff b F‖ ≤ 1}
  one_mem' := by
    intro b _
    classical
    by_cases hb : b = 0 <;> simp [coeff_one, hb]
  zero_mem' := by simp
  add_mem' := by
    intro F H hF hH b hb
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hF b hb) (hH b hb))
  neg_mem' := by
    intro F hF b hb
    simpa using hF b hb
  mul_mem' := by
    classical
    intro F H hF hH b hb
    rw [coeff_mul]
    apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro z hz
    obtain hz := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    have h₁ : z.1 ≤ b := hz ▸ self_le_add_right _ _
    have h₂ : z.2 ≤ b := hz ▸ self_le_add_left _ _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hF _ (h₁.trans hb)) (norm_nonneg _)).trans
      (by simpa using hH _ (h₂.trans hb))

omit [Fintype X] [PadicPlace p] in
private lemma norm_coeff_subst_on_box {ι : Type} [Fintype ι] {d : X →₀ ℕ}
    {B : ι → MvPowerSeries X ℂ_[p]} (hB : HasSubst B) (h : ∀ j, B j ∈ integralBox (p := p) d)
    (L : MvPowerSeries ι (valRingCp p)) : ‖coeff d ((seriesToCp L).subst B)‖ ≤ 1 := by
  classical
  rw [coeff_subst hB, finsum_eq_sum _ (coeff_subst_finite hB _ d)]
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro m _
  rw [smul_eq_mul, norm_mul]
  have hm : (m.prod fun j k ↦ B j ^ k) ∈ integralBox (p := p) d := by
    exact Subring.prod_mem _ fun j _ ↦ Subring.pow_mem _ (h j) _
  exact (mul_le_mul_of_nonneg_right (coeff m L).property (norm_nonneg _)).trans
    (by simpa using hm _ le_rfl)

omit [Fintype X] [PadicPlace p] in
private lemma norm_coeff_curve_of_nonpower {ι : Type} [Fintype ι]
    (g : ι → PowerSeries ℂ_[p]) (L : ι → MvPowerSeries (Fin 2 × ι) (valRingCp p))
    (h0 : ∀ j, PowerSeries.constantCoeff (g j) = 0)
    (hadd : ∀ j, (g j).subst (MvPowerSeries.X (R := ℂ_[p]) (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2)) =
      (seriesToCp (L j)).subst (fun v ↦ (g v.2).subst (MvPowerSeries.X v.1)))
    {n : ℕ} (hn : 0 < n) (hpow : ¬∃ k, n = p ^ k)
    (ih : ∀ m < n, ∀ j, ‖PowerSeries.coeff m (g j)‖ ≤ 1) (j : ι) :
    ‖PowerSeries.coeff n (g j)‖ ≤ 1 := by
  have hsplit : ∃ m ∈ Icc 1 (n-1), ¬ p ∣ n.choose m := by
    by_contra! hall
    exact hpow ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hn
      (fun m hm ↦ Nat.modEq_zero_iff_dvd.mpr (hall m hm))⟩
  obtain ⟨m, hm, hu⟩ := hsplit
  have hm' := mem_Icc.mp hm
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 (n-m)
  have hd0 : d 0 = m := by simp [d]
  have hd1 : d 1 = n-m := by simp [d]
  have hbound (v : Fin 2 × ι) :
      (g v.2).subst (MvPowerSeries.X v.1) ∈ integralBox (p := p) d := by
    intro b hb
    rw [PowerSeries.coeff_subst_single]
    split_ifs
    · apply ih _ _ v.2
      have hb' := hb v.1
      have hd' : d v.1 < n := by
        obtain ⟨t,y⟩ := v
        fin_cases t
        · change d 0 < n; rw [hd0]; omega
        · change d 1 < n; rw [hd1]; omega
      omega
    · simp
  have hs : HasSubst (fun v : Fin 2 × ι ↦ (g v.2).subst (MvPowerSeries.X v.1)) :=
    hasSubst_of_constantCoeff_zero fun v ↦ PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X (R := ℂ_[p]) v.1) _ (h0 _)
  have hcoef := norm_coeff_subst_on_box hs hbound (L j)
  rw [← hadd, PowerSeries.coeff_subst_X_zero_add_X_one, hd0, hd1,
    Nat.add_sub_of_le (by omega : m ≤ n), norm_mul,
    ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr hu).norm_natCast_eq_one ℂ_[p], one_mul] at hcoef
  exact hcoef

omit [Fintype X] [PadicPlace p] in
private lemma norm_coeff_curve_of_powers {ι : Type} [Fintype ι]
    (g : ι → PowerSeries ℂ_[p]) (L : ι → MvPowerSeries (Fin 2 × ι) (valRingCp p))
    (h0 : ∀ j, PowerSeries.constantCoeff (g j) = 0)
    (hadd : ∀ j, (g j).subst (MvPowerSeries.X (R := ℂ_[p]) (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2)) =
      (seriesToCp (L j)).subst (fun v ↦ (g v.2).subst (MvPowerSeries.X v.1)))
    (hpowers : ∀ j k, ‖PowerSeries.coeff (p ^ k) (g j)‖ ≤ 1) :
    ∀ n j, ‖PowerSeries.coeff n (g j)‖ ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [PowerSeries.coeff_zero_eq_constantCoeff, h0]
    by_cases hpow : ∃ k, n = p ^ k
    · obtain ⟨k, rfl⟩ := hpow
      exact hpowers j k
    exact norm_coeff_curve_of_nonpower g L h0 hadd hn hpow ih j

omit [PadicPlace p] in
private lemma coeff_axis_subst [DecidableEq X] (i : X) (r : ℂ_[p]) (F : MvPowerSeries X ℂ_[p]) (n : ℕ) :
    PowerSeries.coeff n (F.subst (Pi.single i (r • (PowerSeries.X : PowerSeries ℂ_[p])))) =
      r ^ n * coeff (Finsupp.single i n) F := by
  classical
  let A : X → PowerSeries ℂ_[p] := Pi.single i (r • PowerSeries.X)
  have hA : HasSubst A := hasSubst_of_constantCoeff_zero (by
    intro j; by_cases h : j = i <;> simp [A, h])
  change coeff (Finsupp.single () n) (F.subst A) = _
  rw [coeff_subst hA, finsum_eq_single _ (Finsupp.single i n)]
  · rw [Finsupp.prod_single_index (h := fun j k ↦ A j ^ k) (pow_zero _)]
    simp [A, smul_pow, PowerSeries.X, coeff_X_pow, smul_eq_mul, mul_comm]
  · intro b hb
    by_cases h : b = Finsupp.single i (b i)
    · obtain ⟨l, rfl⟩ : ∃ l, b = Finsupp.single i l := ⟨_, h⟩
      rw [Finsupp.prod_single_index (h := fun j k ↦ A j ^ k) (pow_zero _)]
      have hl : l ≠ n := fun he ↦ hb (he ▸ rfl)
      simp [A, smul_pow, PowerSeries.X, coeff_X_pow, Ne.symm hl]
    · obtain ⟨j, hj, hj'⟩ : ∃ j, j ≠ i ∧ b j ≠ 0 := by
        by_contra! he
        exact h (Finsupp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj, he])
      rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj') (by simp [A, hj, hj'])]
      simp

omit [PadicPlace p] in
private lemma subst_curve_pair (i : X) [DecidableEq X] (r : ℂ_[p]) (F : MvPowerSeries X ℂ_[p])
    (c : Fin 2 → ℂ_[p]) :
    let g : PowerSeries ℂ_[p] := F.subst (Pi.single i (r • PowerSeries.X))
    (New.MarkedFrame.pull (fun j _ ↦ c j) F).subst
      (fun v : Fin 2 × X ↦ if v.2 = i then r • MvPowerSeries.X (R := ℂ_[p]) v.1 else 0) =
      g.subst (∑ j, c j • MvPowerSeries.X j) := by
  intro g
  let A : X → PowerSeries ℂ_[p] := Pi.single i (r • PowerSeries.X)
  let B (v : Fin 2 × X) : MvPowerSeries (Fin 2) ℂ_[p] := if v.2 = i then r • MvPowerSeries.X v.1 else 0
  let S : MvPowerSeries (Fin 2) ℂ_[p] := ∑ j, c j • MvPowerSeries.X j
  have hA : HasSubst A := hasSubst_of_constantCoeff_zero (by
    intro j; by_cases h : j = i <;> simp [A, h])
  have hB : HasSubst B := hasSubst_of_constantCoeff_zero (by
    intro v; by_cases h : v.2 = i <;> simp [B, h])
  have hS : HasSubst (fun _ : Unit ↦ S) := hasSubst_of_constantCoeff_zero (by simp [S])
  change (New.MarkedFrame.pull (fun j _ ↦ c j) F).subst B = (F.subst A).subst (fun _ : Unit ↦ S)
  rw [New.MarkedFrame.pull, substAlgHom_apply, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp)) hB,
    subst_comp_subst_apply hA hS]
  congr 1
  funext j
  rw [← coe_substAlgHom hB, map_sum, ← coe_substAlgHom hS]
  by_cases hj : j = i
  · subst j
    rw [show A i = r • MvPowerSeries.X () by simp [A, PowerSeries.X], map_smul,
      substAlgHom_apply, subst_X hS]
    simp [B, S, substAlgHom_apply, subst_X hB, Fin.sum_univ_two, smul_smul, smul_add, mul_comm]
  · rw [show A j = 0 by simp [A, hj], map_zero]
    simp [B, hj, substAlgHom_apply, subst_X hB]

private def axisSeries [DecidableEq X] (i : X) (a : ℂ_[p]) (F : MvPowerSeries X ℂ_[p]) :
    PowerSeries ℂ_[p] :=
  F.subst (Pi.single i (a • PowerSeries.X))

private lemma axisSeries_addition [DecidableEq X] {t : X → ℂ} (M : MatchedFormalPoint e t p Y)
    (i : X) (r : ℂ_[p]) (u : Y) :
    (axisSeries i r (M.param u)).subst (MvPowerSeries.X (R := ℂ_[p]) (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2)) =
      (seriesToCp (M.law u)).subst (fun v ↦ (axisSeries i r (M.param v.2)).subst (MvPowerSeries.X v.1)) := by
  let A : X → PowerSeries ℂ_[p] := Pi.single i (r • PowerSeries.X)
  let B (v : Fin 2 × X) : MvPowerSeries (Fin 2) ℂ_[p] := if v.2 = i then r • MvPowerSeries.X v.1 else 0
  let g (z : Y) : PowerSeries ℂ_[p] := (M.param z).subst A
  have hB : HasSubst B := hasSubst_of_constantCoeff_zero (by intro v; by_cases hv : v.2 = i <;> simp [B, hv])
  have hblocks (v : Fin 2 × Y) : (block M.param v).subst B = (g v.2).subst (MvPowerSeries.X v.1) := by
    rw [block, show B = _ from rfl, subst_curve_pair]
    simp [g, A]
  have hadd (u : Y) := congrArg (fun H : MvPowerSeries (Fin 2 × X) ℂ_[p] ↦ H.subst B) (M.addition u)
  have h := hadd u
  change (New.MarkedFrame.pull _ _).subst B = ((seriesToCp _).subst _).subst B at h
  have hb : HasSubst (block M.param) := hasSubst_of_constantCoeff_zero fun v ↦
    (origin_pull ..).trans (M.centered v.2)
  rw [subst_comp_subst_apply hb hB] at h
  rw [show B = _ from rfl, subst_curve_pair] at h
  simpa only [Fin.sum_univ_two, one_smul, hblocks, g, A, axisSeries] using h

/-- At arbitrary radii the integral addition law recovers every parameter
coefficient from its pure coefficients in degrees that are powers of the
residue characteristic.  This applies to the original parameters of the
marked point and includes residue characteristic two. -/
theorem integralParams_of_primePowerCoefficients {t : X → ℂ} (M : MatchedFormalPoint e t p Y)
    (a : X → ℂ_[p]) (h : ∀ i y k, ‖((p ^ k).factorial : ℂ_[p])‖ < ‖a i‖ ^ (p ^ k) →
      ‖a i ^ (p ^ k) * coeff (Finsupp.single i (p ^ k)) (M.param y)‖ ≤ 1)
    (y : Y) : WildThetaDisc.IntegralCoeffs ((M.param y).rescale a) := by
  classical
  apply integralParams_of_pureCoefficients M a _ y
  intro i z n
  let A : X → PowerSeries ℂ_[p] := Pi.single i (a i • PowerSeries.X)
  let g (u : Y) : PowerSeries ℂ_[p] := (M.param u).subst A
  have hg (u l) : PowerSeries.coeff l (g u) = a i ^ l * coeff (Finsupp.single i l) (M.param u) :=
    coeff_axis_subst i _ _ _
  have h0 (u) : PowerSeries.constantCoeff (g u) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hg]
    simp [M.centered]
  rw [← hg]
  apply norm_coeff_curve_of_powers g M.law h0 (axisSeries_addition M i (a i)) _ n z
  intro u k
  rw [hg]
  by_cases htest : ‖((p ^ k).factorial : ℂ_[p])‖ < ‖a i‖ ^ (p ^ k)
  · exact h i u k htest
  let D := SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent
  have hmem : M.param u ∈ D.ring := by
    rw [← coordinatePullback_X M.param M.centered u]
    exact SmoothChart.ofGroupLaw_mem _ _ _ _ _ _
  have hjet := norm_jet_le_one_of_pderiv_mem D.eval_integral D.deriv_mem
    (φ := (valRingCp p).subtype) (fun c ↦ c.property) (MvPolynomial.monomial (Finsupp.single i (p ^ k)) 1) hmem
  simp only [MvPolynomial.map_monomial, map_one, jet_monomial, one_mul,
    Finsupp.prod_single_index (h := fun (_ : X) (l : ℕ) ↦ (l.factorial : ℂ_[p])) (by simp), norm_mul] at hjet
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_right (le_of_not_gt htest) (norm_nonneg _)).trans hjet


/-- Restrict the endomorphism equation to one marked axis. Only its eigenvalue
on that axis enters the left side, in the original coordinate frame. -/
private lemma coeff_axis_end [DecidableEq X] {t : X → ℂ} (M : MatchedFormalPoint e t p Y)
    (i : X) (r : ℂ_[p]) (c : X → valRingCp p) (F : Y → MvPowerSeries Y (valRingCp p))
    (hF : ∀ u, rescale (fun j ↦ (c j : ℂ_[p])) (M.param u) =
      coordinatePullback M.param M.centered (F u)) (n : ℕ) (u : Y) :
    ((c i : ℂ_[p]) ^ n) * PowerSeries.coeff n (axisSeries i r (M.param u)) =
      PowerSeries.coeff n ((seriesToCp (F u)).subst fun j ↦ axisSeries i r (M.param j)) := by
  let A : X → PowerSeries ℂ_[p] := Pi.single i (r • PowerSeries.X)
  have hA : HasSubst A := hasSubst_of_constantCoeff_zero (by intro j; by_cases h : j = i <;> simp [A, h])
  have h := congrArg (fun J : MvPowerSeries X ℂ_[p] ↦ PowerSeries.coeff n (J.subst A)) (hF u)
  change PowerSeries.coeff n ((rescale _ (M.param u)).subst A) =
    PowerSeries.coeff n ((substAlgHom (hasSubst_of_constantCoeff_zero M.centered) (seriesToCp (F u))).subst A) at h
  rw [substAlgHom_apply, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero M.centered) hA] at h
  change _ = PowerSeries.coeff n ((seriesToCp (F u)).subst fun j ↦ (M.param j).subst A)
  rw [← h]
  dsimp only [axisSeries, A]
  rw [coeff_axis_subst, coeff_axis_subst, coeff_rescale,
    Finsupp.prod_single_index (h := fun j (m : ℕ) ↦ (c j : ℂ_[p]) ^ m) (pow_zero _)]
  ring

open Matrix in
/-- Each prime power costs at most the valuation of the tangent determinant
of the chosen endomorphism. Shrinking the marked axis by that cost divided
by the degree pays for the next power. All intervening degrees follow from
the actual group law with no further shrink. -/
theorem integralParams_of_endDetRadii [DecidableEq Y] {t : X → ℂ} (M : MatchedFormalPoint e t p Y)
    (a : X → ℂ_[p]) (r : X → ℕ → ℂ_[p])
    (ha : ∀ i k, ‖a i‖ ≤ ‖r i k‖) (hr₀ : ∀ i, ‖r i 0‖ ≤ 1)
    (hmono : ∀ i, Antitone (fun k ↦ ‖r i k‖))
    (hCM : ∀ i k, ∃ (c : X → valRingCp p) (F : Y → MvPowerSeries Y (valRingCp p)),
      (∀ u, rescale (fun j ↦ (c j : ℂ_[p])) (M.param u) = coordinatePullback M.param M.centered (F u)) ∧
      let n := p ^ (k + 1)
      let A := diagonal (fun _ : Y ↦ c i ^ n) - Matrix.of (fun u j ↦ coeff (Finsupp.single j 1) (F u))
      ‖r i (k + 1)‖ ^ n ≤ ‖(A.det : ℂ_[p])‖ * ‖r i k‖ ^ n) (y : Y) :
    WildThetaDisc.IntegralCoeffs ((M.param y).rescale a) := by
  classical
  apply integralParams_of_pureCoefficients M a _ y
  intro i u n
  let G (k : ℕ) (j : Y) := axisSeries i (r i k) (M.param j)
  have hG (k j m) : PowerSeries.coeff m (G k j) = r i k ^ m * coeff (Finsupp.single i m) (M.param j) :=
    coeff_axis_subst ..
  have hzero (k j) : PowerSeries.constantCoeff (G k j) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hG]
    simp [M.centered]
  have htransition (m k l) (hkl : k ≤ l) (j) :
      ‖PowerSeries.coeff m (G l j)‖ ≤ ‖PowerSeries.coeff m (G k j)‖ := by
    simp only [hG, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hmono i hkl) m) (norm_nonneg _)
  have hp := (Fact.out : Nat.Prime p).one_lt
  have H (m : ℕ) : ∀ k, m < p ^ (k + 1) → ∀ j, ‖PowerSeries.coeff m (G k j)‖ ≤ 1 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hm j
      rcases m.eq_zero_or_pos with rfl | hm₀
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hzero]
      by_cases hmP : ∃ l, m = p ^ l
      · obtain ⟨l, rfl⟩ := hmP
        have hl : l ≤ k := by
          by_contra! h
          exact hm.not_ge (Nat.pow_le_pow_right (by omega) h)
        apply (htransition _ _ _ hl j).trans
        cases l with
        | zero =>
          have h1 := M.tangent i j
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv] at h1
          simp only [pow_zero, hG, pow_one, norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa using h1)).trans (hr₀ i)
        | succ l =>
          obtain ⟨c, F, hF, hstep⟩ := hCM i l
          let N := p ^ (l + 1)
          have hN : 0 < N := pow_pos (by omega) _
          have hd : (Finsupp.single () N).degree = N - 1 + 1 := by simp; omega
          have hbound (z : Y) (e' : Unit →₀ ℕ) (he : e'.degree ≤ N - 1) :
              ‖coeff e' (G l z)‖ ≤ 1 := by
            rw [Finsupp.unique_single e'] at he ⊢
            rw [Finsupp.degree_single] at he
            exact ih _ (by change _ < N; omega) l (by change _ < N; omega) z
          have h := New.Raynaud.norm_det_mul_coeff_of_end F (G l) (hzero l) hbound hd (c i ^ N)
            (fun z ↦ by
              change (((c i ^ N : valRingCp p) : ℂ_[p])) * PowerSeries.coeff N (G l z) =
                PowerSeries.coeff N ((seriesToCp (F z)).subst (G l))
              rw [Subring.coe_pow]
              exact coeff_axis_end M i (r i l) c F hF N z) j
          let A := diagonal (fun _ : Y ↦ c i ^ N) - Matrix.of (fun u z ↦ coeff (Finsupp.single z 1) (F u))
          change ‖(A.det : ℂ_[p])‖ * ‖PowerSeries.coeff N (G l j)‖ ≤ 1 at h
          change ‖r i (l + 1)‖ ^ N ≤ ‖(A.det : ℂ_[p])‖ * ‖r i l‖ ^ N at hstep
          rw [hG, norm_mul, norm_pow] at h ⊢
          exact (mul_le_mul_of_nonneg_right hstep (norm_nonneg _)).trans (by simpa only [mul_assoc] using h)
      · exact norm_coeff_curve_of_nonpower (G k) M.law (hzero k) (axisSeries_addition M i (r i k))
          hm₀ hmP (fun m' hm' z ↦ ih m' hm' k (hm'.trans hm) z) j
  have hs := H n n ((Nat.lt_pow_self hp).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))) u
  rw [hG, norm_mul, norm_pow] at hs
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i n) n) (norm_nonneg _)).trans hs

end PrimePowerAxes

open scoped MonoidalCategory in
/-- On an affine étale neighbourhood of the identity, the existence of the
marked integral disk in that neighbourhood is equivalent to integrality of
the pure prime-power coefficients of its actual étale coordinate functions. -/
theorem integralDisk_iff_etalePrimePowers {O : Type} [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] (U : Uniformisation A (X → ℂ)) (t : X → ℂ)
    {V : A.left.Opens} (hV : IsAffineOpen V) (z : Y → Γ(A.left, V)) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left V)
    (β : O →+* valRingCp p) (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) :
    (∃ D : IntegralMarkedDisk p (fun w ↦ atGeneric U.expMap (t * w)), LandsIn D.point V) ↔
      ∀ i y k, ‖ιₚ (coeff (Finsupp.single i (p ^ k)) (ofSection (z y) _ x))‖ ≤ 1 := by
  have hV0 : LandsIn (atGeneric U.expMap (t * 0)) V := by
    rw [mul_zero, atGeneric_expMap_zero]
    exact h₀.comp _
  constructor
  · rintro ⟨D, hD⟩ i y k
    have hread := D.reads (ofSection (z y)) (isRegularOn_ofSection _) hD
    have hcoord : ofSection (z y) _ x = (ofSection (z y) _ D.point).map embValRing.subtype :=
      eq_of_forall_alongLine fun v ↦ ((hx hV0).2 _ (isRegularOn_ofSection _) v).trans (hread v).2.symm
    rw [hcoord, coeff_map]
    exact (coeff _ (ofSection (z y) _ D.point)).property
  · intro h
    have hcoeff (i y k) : ‖coeff (Finsupp.single i (p ^ k)) (chartParam z β x y)‖ ≤ 1 := by
      rw [chartParam, map_sub, coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr
        (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)), sub_zero, coeff_map]
      exact h i y k
    have htan (x') (hx' : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x') (i y) :
        ‖constantCoeff (pderiv i (chartParam z β x' y))‖ ≤ 1 := by
      rw [hx'.unique hx, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
      simpa using hcoeff i y 0
    obtain ⟨N, hN, he⟩ := exists_matchedFormalPoint U t hV hz h₀ hβ htan
    have hparam (y) : WildThetaDisc.IntegralCoeffs (chartParam z β x y) := by
      have hpt := hN.unique hx
      rw [hpt] at he
      have hb := integralParams_of_primePowerCoefficients N (1 : X → ℂ_[p]) (fun i u k _ ↦ by
        simpa [he] using hcoeff i u k) y
      simpa only [rescale_one, RingHom.id_apply, he] using hb
    have hz_f : integralZero (A := A) β ≫ A.hom = specMap β := by
      rw [integralZero, Category.assoc, Over.w]
      exact Category.comp_id _
    obtain ⟨I, ⟨hI_f, hI_V, hI_coords, hI_const⟩, -⟩ :=
      existsUnique_formalPoint (ι := Y) hV hz hz_f (h₀.comp _)
    obtain ⟨hc, hcmp⟩ := exists_compare_chartParam hV hz h₀ hβ hx hI_f hI_V hI_coords hI_const
    have hint (y) : WildThetaDisc.IntegralCoeffs ((chartParam z β x y).rescale
        (ιₚ ∘ (1 : X → ℂ))) := by simpa [Function.comp_def, ← Pi.one_def] using hparam y
    obtain ⟨D, hD, -⟩ := integralDisk_of_matchedParameters (holomorphicAt_expMap_mul U t)
      hx hV (hx hV0).1 hI_V _ hc hcmp 1 hint
    let D' : IntegralMarkedDisk p (fun w ↦ atGeneric U.expMap (t * w)) :=
      D.mapOfEq (𝟙 _) (fun w ↦ by simp)
    refine ⟨D', ?_⟩
    change LandsIn (D.point ≫ 𝟙 _) V
    simpa only [Category.comp_id] using hD

open scoped MonoidalCategory in
/-- The two centered points in the chosen marked CM presentation give an
integral disk on the same scheme and with the same marked exponential. -/
theorem integralDisk_of_pointedUniformisation {O : Type} [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] (U : Uniformisation A (X → ℂ)) (t : X → ℂ)
    (M : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc : CenteredAtIdentity M.complexPoint) (hi : CenteredAtIdentity M.integralPoint)
    (c : X → ℂ) (hint : ∀ y, WildThetaDisc.IntegralCoeffs ((M.param y).rescale (ιₚ ∘ c))) :
    ∃ D : IntegralMarkedDisk p (fun w ↦ atGeneric U.expMap (t * (c * w))),
      specMap (MvPowerSeries.map (σ := X) (embValRing (p := p)).subtype) ≫ D.point =
        specMap (rescale c) ≫ M.complexPoint := by
  let o := (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left
  obtain ⟨W, hW, hw⟩ := exists_isAffineOpen_landsIn o
  have centered {R : Type} [CommRing R] [IsLocalRing R] {u : Spec (of R) ⟶ A.left}
      (h : CenteredAtIdentity u) : LandsIn u W := by
    obtain ⟨a, ha⟩ := h
    rw [landsIn_iff_mem, ← ha]
    exact hw (Set.mem_univ a)
  have h0 : LandsIn (atGeneric U.expMap 0) W := by
    rw [atGeneric_expMap_zero]
    exact hw.comp _
  have he := holomorphicAt_expMap_mul U t
  obtain ⟨x, hx⟩ := exists_isTaylorPoint _ he
  have hxW := (hx (by simpa only [mul_zero] using h0)).1
  have heq : x = M.complexPoint := by
    refine point_eq_of_ofSection_eq hW hxW (centered hc) fun g ↦ eq_of_forall_alongLine fun v ↦ ?_
    exact ((hx.readsMarkedGerms t) _ (isRegularOn_ofSection g) h0 hxW v).trans
      (M.reads _ (isRegularOn_ofSection g) h0 (centered hc) v).symm
  subst x
  obtain ⟨D, _, hD⟩ := integralDisk_of_matchedParameters he hx hW (centered hc)
    (centered hi) M.param M.centered M.compare c hint
  exact ⟨D, hD⟩

/-- No additional coefficient bounds at ordinary radii: the marked integral
addition law and first derivatives already control every smooth parameter. -/
theorem ordinaryDisk_of_pointedUniformisation {O : Type} [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] (U : Uniformisation A (X → ℂ)) (t : X → ℂ)
    (M : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc : CenteredAtIdentity M.complexPoint) (hi : CenteredAtIdentity M.integralPoint)
    (c : X → ℂ) (hr : ∀ i, ‖ιₚ (c i)‖ ≤ (p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) :
    ∃ D : IntegralMarkedDisk p (fun w ↦ atGeneric U.expMap (t * (c * w))),
      specMap (MvPowerSeries.map (σ := X) (embValRing (p := p)).subtype) ≫ D.point =
        specMap (rescale c) ≫ M.complexPoint := by
  apply integralDisk_of_pointedUniformisation U t M hc hi c
  intro y
  apply integralCoeffs_of_smoothChart (SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent) _ hr
  rw [← coordinatePullback_X M.param M.centered y]
  exact SmoothChart.ofGroupLaw_mem _ _ _ _ _ _

end ValuativeCoordinates

section EtaleCartierDisk

variable {K E X Y : Type} [Field K] [Field E] [CMType E] [WeilData E] [Fintype X]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : SignedCharts σ M E) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

local notation "V₁" => InfinitePlace E × Unit → ℂ

/-- **Holomorphicity of the integral base-change uniformisation:** for any analytic map
`x : (X → ℂ) → V₁` at `0`, the lifted family `w ↦ (C.integralChartPoint (x w)).left` on
`M.X ×_{Spec (𝓞 K)} Spec embValRing` is `HolomorphicAt` `0`. -/
theorem SignedCharts.holomorphicAt_integralChartPoint
    (x : (X → ℂ) → V₁) (hx : AnalyticAt ℂ x 0) :
    HolomorphicAt (fun w : X → ℂ ↦ (C.integralChartPoint (p := p) (x w)).left) 0 := by
  have hCx : HolomorphicAt (fun w : X → ℂ ↦ C.point (x w)) 0 := (C.holomorphic (x 0)).comp hx
  obtain ⟨U, hU, hxU⟩ : ∃ U : M.X.Opens, IsAffineOpen U ∧ LandsIn (C.point (x 0)) U := by
    simpa [landsIn_iff_mem] using
      exists_isAffineOpen_mem_and_subset (x := C.point (x 0) (IsLocalRing.closedPoint ℂ))
        (U := ⊤) trivial
  let p₁ := pullback.fst M.group.hom (integralBase σ p)
  let p₂ := pullback.snd M.group.hom (integralBase σ p)
  let W : (Spec (CommRingCat.of (embValRing (p := p)))).Opens := ⊤
  let T : (Spec (CommRingCat.of (𝓞 K))).Opens := ⊤
  let D : (integralChartSpace σ M p).left.Opens := p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ W
  let e (w : X → ℂ) := (C.integralChartPoint (p := p) (x w)).left
  have hp₁ (w : X → ℂ) : e w ≫ p₁ = C.point (x w) := pullback.lift_fst _ _ _
  have hp₂ (w : X → ℂ) : e w ≫ p₂ = specMap (embValRing (p := p)).subtype := pullback.lift_snd _ _ _
  have near : ∀ᶠ w in 𝓝 (0 : X → ℂ), LandsIn (e w) D := by
    filter_upwards [(hCx (PointFn.isRegularOn_ofSection 0) hxU).1] with w hw
    exact landsIn_inf.mpr ⟨landsIn_preimage.mpr ((hp₁ w).symm ▸ hw), landsIn_preimage.mpr (by simp [W])⟩
  have sq : IsPullback p₁ p₂ M.group.hom (integralBase σ p) := IsPullback.of_hasPullback ..
  have hu : U ≤ M.group.hom ⁻¹ᵁ T := by simp [T]
  have hw : W ≤ (integralBase σ p) ⁻¹ᵁ T := by simp [T]
  have hW : IsAffineOpen W := isAffineOpen_top _
  have hT : IsAffineOpen T := isAffineOpen_top _
  have : IsAffine U := hU
  have : IsAffine W := hW
  have : IsAffine T := hT
  have aff : IsAffineOpen D :=
    .of_isIso (Scheme.Hom.isPullback_resLE sq hw hu (show D = _ from rfl)).isoPullback.hom
  have iso := isIso_pushoutSection_of_isAffineOpen sq hw hu (show D = _ from rfl) hT hW hU
  have gen := CommRingCat.closure_range_union_range_eq_top_of_isPushout
    ((isIso_pushoutSection_iff sq hw hu (show D = _ from rfl)).mp iso)
  let eval (s : Γ((integralChartSpace σ M p).left, D)) (w : X → ℂ) :=
    PointFn.ofSection s (.of ℂ) (e w)
  let B : Subring Γ((integralChartSpace σ M p).left, D) :=
    { carrier := {s | AnalyticAt ℂ (eval s) 0}
      one_mem' := (analyticAt_const (v := (1 : ℂ))).congr (near.mono fun w h ↦ by
        simp [eval, PointFn.ofSection_eq h])
      zero_mem' := (analyticAt_const (v := (0 : ℂ))).congr (near.mono fun w h ↦ by
        simp [eval, PointFn.ofSection_eq h])
      add_mem' := fun {s t} hs ht ↦ (hs.add ht).congr (near.mono fun w h ↦ by
        simp [eval, PointFn.ofSection_eq h])
      mul_mem' := fun {s t} hs ht ↦ (hs.mul ht).congr (near.mono fun w h ↦ by
        simp [eval, PointFn.ofSection_eq h])
      neg_mem' := fun {s} hs ↦ hs.neg.congr (near.mono fun w h ↦ by
        simp [eval, PointFn.ofSection_eq h]) }
  have htop : B = ⊤ := by
    apply top_unique
    rw [← gen, Subring.closure_le]
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact (hCx (PointFn.isRegularOn_ofSection s) hxU).2.congr (near.mono fun w h ↦ by
        simp only [eval, PointFn.ofSection_appLE p₁ _ _ h, hp₁])
    · exact (analyticAt_const (v := PointFn.ofSection s (.of ℂ) (specMap (embValRing (p := p)).subtype))).congr
        (near.mono fun w h ↦ by simp only [eval, PointFn.ofSection_appLE p₂ _ _ h, hp₂])
  exact HasGermAt.of_affine aff near (fun s ↦ show s ∈ B from htop ▸ Subring.mem_top s)

/-- **Construction of `IntegralMarkedDisk p` from ANY étale chart `(V, z)` at the integral origin
whose complex exponential coordinates are `p`-integral:**
combines `New.existsUnique_formalPoint_of_coords` (`FormalPoint.lean`) with
`New.MarkedFrame.exists_isTaylorPoint` (`TaylorPoint.lean`) and `holomorphicAt_integralChartPoint`.
Eliminates `IntegralMarkedDisk p` completely in favor of `WildThetaDisc.IntegralCoeffs` of the
étale coordinates `z y`! -/
theorem SignedCharts.integralMarkedDisk_of_etaleCoords
    (V : M.X.Opens) (hV : IsAffineOpen V) {z : Y → Γ(M.X, V)}
    (hz : IsEtaleChart M.group.hom V z)
    (hV₀ : LandsIn (integralBase σ p ≫ M.origin) V)
    (x : (X → ℂ) → V₁) (hx : AnalyticAt ℂ x 0) (hx0 : x 0 = 0)
    (hY_int : ∀ (x_ℂ : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ M.X),
      New.MarkedFrame.IsTaylorPoint (fun w ↦ C.point (x w)) x_ℂ →
      ∀ y : Y, WildThetaDisc.IntegralCoeffs ((PointFn.ofSection (z y) _ x_ℂ).map ιₚ)) :
    Nonempty (IntegralMarkedDisk p (fun w : X → ℂ ↦ (C.integralChartPoint (p := p) (x w)).left)) := by
  let e_pb (w : X → ℂ) : Spec (CommRingCat.of ℂ) ⟶ (integralChartSpace σ M p).left :=
    (C.integralChartPoint (p := p) (x w)).left
  have h_hol_pb : HolomorphicAt e_pb 0 := C.holomorphicAt_integralChartPoint x hx
  obtain ⟨x_pb, hx_pb⟩ := New.MarkedFrame.exists_isTaylorPoint e_pb h_hol_pb
  let p₁ := pullback.fst M.group.hom (integralBase σ p)
  let p₂ := pullback.snd M.group.hom (integralBase σ p)
  have hp1 (w : X → ℂ) : e_pb w ≫ p₁ = C.point (x w) := pullback.lift_fst _ _ _
  have hp2 (w : X → ℂ) : e_pb w ≫ p₂ = specMap (embValRing (p := p)).subtype := pullback.lift_snd _ _ _
  let x_ℂ : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ M.X := x_pb ≫ p₁
  have hx_ℂ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C.point (x w)) x_ℂ := by
    intro U hU
    have hU' : LandsIn (e_pb 0) (p₁ ⁻¹ᵁ U) := landsIn_preimage.mpr (by rw [hp1]; exact hU)
    refine ⟨landsIn_preimage.mp (hx_pb hU').1, fun g hg v ↦ ?_⟩
    have h1 := (hx_pb hU').2 (g.pull p₁) (hg.pull p₁) v
    simpa only [x_ℂ, PointFn.pull, hp1] using h1
  have hC0 : C.point (x 0) = complexBase σ ≫ M.origin := by
    rw [hx0]
    change (C.expMap 0).left = (0 : Over.mk (complexBase σ) ⟶ M.group).left
    rw [map_zero]
  have hV_C0 : LandsIn (C.point (x 0)) V := by
    rw [hC0, ← show specMap (embValRing (p := p)).subtype ≫ integralBase σ p = complexBase σ from
      (Spec.map_comp _ _).symm, Category.assoc]
    exact hV₀.comp _
  have hY_ℂ_int := hY_int x_ℂ hx_ℂ
  -- Package the `p`-integral complex étale coordinates into `MvPowerSeries X embValRing`.
  let Y_O (y : Y) : MvPowerSeries X (embValRing (p := p)) :=
    fun d ↦ ⟨coeff d (PointFn.ofSection (z y) _ x_ℂ), hY_ℂ_int y d⟩
  have hYO_map (y : Y) : (Y_O y).map (embValRing (p := p)).subtype = PointFn.ofSection (z y) _ x_ℂ := by
    ext d; rfl
  let x₀ : Spec (CommRingCat.of (embValRing (p := p))) ⟶ M.X := integralBase σ p ≫ M.origin
  let b : CommRingCat.of (𝓞 K) ⟶ CommRingCat.of (embValRing (p := p)) :=
    CommRingCat.ofHom ((σ.comp (algebraMap (𝓞 K) K)).codRestrict (embValRing (p := p)).toSubring
      (norm_ringOfIntegers_le (ιₚ.comp σ)))
  have hx₀_base : x₀ ≫ M.group.hom = Spec.map b := by
    dsimp only [x₀, CubicalFibreModel.origin]
    rw [Category.assoc, (0 : Over.mk (𝟙 _) ⟶ M.group).w]
    exact Category.comp_id _
  have hYO_const (y : Y) : constantCoeff (Y_O y) = PointFn.ofSection (z y) _ x₀ := by
    apply Subtype.ext
    have h1 := PointFn.isRegularOn_ofSection (z y)
      (CommRingCat.ofHom (constantCoeff (σ := X) (R := ℂ))) x_ℂ (hx_ℂ hV_C0).1
    have h2 := PointFn.isRegularOn_ofSection (z y)
      (CommRingCat.ofHom (embValRing (p := p)).subtype) x₀ hV₀
    change (CommRingCat.ofHom (constantCoeff (σ := X) (R := ℂ))).hom (PointFn.ofSection (z y) _ x_ℂ) =
      (CommRingCat.ofHom (embValRing (p := p)).subtype).hom (PointFn.ofSection (z y) _ x₀)
    rw [← h1, ← h2, hx_ℂ.constantCoeff_comp, hC0]
    dsimp only [x₀]
    rw [← Category.assoc, show specMap (embValRing (p := p)).subtype ≫ integralBase σ p =
      complexBase σ from (Spec.map_comp _ _).symm]
  -- Construct the unique integral formal point `y_O : Spec (MvPowerSeries X embValRing) ⟶ M.X`.
  obtain ⟨y_O, ⟨hyO_f, hyO_V, hyO_coords, hyO_const⟩, _⟩ :=
    New.existsUnique_formalPoint_of_coords hV hz hx₀_base hV₀ Y_O hYO_const
  -- Lift `y_O` into `integralChartSpace σ M p = M.X ×_{Spec (𝓞 K)} Spec embValRing`.
  have hpb_comm : y_O ≫ M.group.hom =
      specMap (MvPowerSeries.C (σ := X) (R := embValRing (p := p))) ≫ integralBase σ p := by
    rw [hyO_f, Spec.map_comp]; rfl
  let pt : Spec (CommRingCat.of (MvPowerSeries X (embValRing (p := p)))) ⟶ (integralChartSpace σ M p).left :=
    pullback.lift y_O (specMap (MvPowerSeries.C (σ := X) (R := embValRing (p := p)))) hpb_comm
  -- Identify `x_pb ≫ p₂` as the constant family `specMap (C.comp embValRing.subtype)`.
  have h_const_pb : x_pb ≫ p₂ =
      specMap ((MvPowerSeries.C (σ := X) (R := ℂ)).comp (embValRing (p := p)).subtype) := by
    have hp2_t : New.MarkedFrame.IsTaylorPoint
        (fun _ : X → ℂ ↦ specMap (embValRing (p := p)).subtype) (x_pb ≫ p₂) := by
      intro U hU
      have hU' : LandsIn (e_pb 0) (p₂ ⁻¹ᵁ U) := landsIn_preimage.mpr (by rw [hp2]; exact hU)
      refine ⟨landsIn_preimage.mp (hx_pb hU').1, fun g hg v ↦ ?_⟩
      simpa only [PointFn.pull, hp2] using (hx_pb hU').2 (g.pull p₂) (hg.pull p₂) v
    have hcomp_c : specMap ((MvPowerSeries.C (σ := X) (R := ℂ)).comp (embValRing (p := p)).subtype) =
        specMap (MvPowerSeries.C (σ := X) (R := ℂ)) ≫ specMap (embValRing (p := p)).subtype :=
      Spec.map_comp (CommRingCat.ofHom (embValRing (p := p)).subtype)
        (CommRingCat.ofHom (MvPowerSeries.C (σ := X) (R := ℂ)))
    have h_rhs_t : New.MarkedFrame.IsTaylorPoint
        (fun _ : X → ℂ ↦ specMap (embValRing (p := p)).subtype)
        (specMap ((MvPowerSeries.C (σ := X) (R := ℂ)).comp (embValRing (p := p)).subtype)) := by
      intro U hU
      refine ⟨hcomp_c ▸ hU.comp _, fun g hg v ↦ ?_⟩
      rw [hcomp_c, hg (CommRingCat.ofHom (MvPowerSeries.C (σ := X) (R := ℂ))) _ hU,
        New.MarkedFrame.alongLine_eq_subst]
      change subst (fun i ↦ linearSeries fun _ ↦ v i)
          (MvPowerSeries.C (g _ (specMap (embValRing (p := p)).subtype))) = _
      rw [subst_C, taylorAtZero_const]
      rfl
    exact hp2_t.unique h_rhs_t
  -- Show `specMap (MvPowerSeries.map embValRing.subtype) ≫ y_O = x_ℂ` by uniqueness in `existsUnique_formalPoint_of_coords` over `ℂ`.
  have hx_ℂ_f : x_ℂ ≫ M.group.hom =
      Spec.map (CommRingCat.ofHom (σ.comp (algebraMap (𝓞 K) K)) ≫
        CommRingCat.ofHom (MvPowerSeries.C (σ := X) (R := ℂ))) := by
    calc x_ℂ ≫ M.group.hom
        = x_pb ≫ p₁ ≫ M.group.hom := Category.assoc _ _ _
      _ = x_pb ≫ p₂ ≫ integralBase σ p := by rw [pullback.condition]
      _ = (x_pb ≫ p₂) ≫ integralBase σ p := (Category.assoc _ _ _).symm
      _ = specMap ((MvPowerSeries.C (σ := X) (R := ℂ)).comp (embValRing (p := p)).subtype) ≫ integralBase σ p := by
          rw [h_const_pb]
      _ = _ := by
          rw [integralBase, ← Spec.map_comp]
          rfl
  have hx_C0_base : C.point (x 0) ≫ M.group.hom = Spec.map (CommRingCat.ofHom (σ.comp (algebraMap (𝓞 K) K))) := by
    rw [(C.expMap (x 0)).w]; rfl
  have hY_ℂ_const (y : Y) : constantCoeff (PointFn.ofSection (z y) _ x_ℂ) = PointFn.ofSection (z y) _ (C.point (x 0)) := by
    rw [← hx_ℂ.constantCoeff_comp]
    exact (PointFn.isRegularOn_ofSection (z y)
      (CommRingCat.ofHom (constantCoeff (σ := X) (R := ℂ))) x_ℂ (hx_ℂ hV_C0).1).symm
  obtain ⟨_, -, h_uniq_C⟩ := New.existsUnique_formalPoint_of_coords hV hz hx_C0_base hV_C0
    (fun y ↦ PointFn.ofSection (z y) _ x_ℂ) hY_ℂ_const
  have hyO_eq_xC : specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ y_O = x_ℂ := by
    refine (h_uniq_C _ ⟨?_, hyO_V.comp _, fun y ↦ ?_, ?_⟩).trans
      (h_uniq_C _ ⟨hx_ℂ_f, (hx_ℂ hV_C0).1, fun _ ↦ rfl, hx_ℂ.constantCoeff_comp⟩).symm
    · rw [Category.assoc, hyO_f, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
      change (MvPowerSeries.C (b.hom a)).map (embValRing (p := p)).subtype =
        MvPowerSeries.C (σ (algebraMap (𝓞 K) K a))
      rw [MvPowerSeries.map_C]
      rfl
    · rw [PointFn.isRegularOn_ofSection (z y) _ y_O hyO_V, hyO_coords y]
      exact hYO_map y
    · have hcomp : specMap (constantCoeff (σ := X) (R := ℂ)) ≫
          specMap (MvPowerSeries.map (embValRing (p := p)).subtype) =
          specMap (embValRing (p := p)).subtype ≫
          specMap (constantCoeff (σ := X) (R := embValRing (p := p))) := by
        rw [← Spec.map_comp, ← Spec.map_comp]
        refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_))
        simp
      rw [← Category.assoc, hcomp, Category.assoc, hyO_const]
      dsimp only [x₀]
      rw [hC0, ← Category.assoc, show specMap (embValRing (p := p)).subtype ≫ integralBase σ p =
        complexBase σ from (Spec.map_comp _ _).symm]
  have hpt_eq_xpb : specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ pt = x_pb := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]; exact hyO_eq_xC
    · rw [Category.assoc, pullback.lift_snd, h_const_pb, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_))
      simp
  refine ⟨{ point := pt, center := ?_, reads := ?_ }⟩
  · have hcomp : specMap ((embValRing (p := p)).subtype.comp (constantCoeff (σ := X))) =
        specMap (constantCoeff (σ := X) (R := ℂ)) ≫ specMap (MvPowerSeries.map (embValRing (p := p)).subtype) := by
      rw [← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_))
      simp
    rw [hcomp, Category.assoc, hpt_eq_xpb, hx_pb.constantCoeff_comp]
  · intro W f hf hW v
    have hW0 : LandsIn (e_pb 0) W := by
      have hcomp : specMap ((embValRing (p := p)).subtype.comp (constantCoeff (σ := X))) =
          specMap (constantCoeff (σ := X) (R := ℂ)) ≫ specMap (MvPowerSeries.map (embValRing (p := p)).subtype) := by
        rw [← Spec.map_comp]
        refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_))
        simp
      have h0 : specMap ((embValRing (p := p)).subtype.comp (constantCoeff (σ := X))) ≫ pt = e_pb 0 := by
        rw [hcomp, Category.assoc, hpt_eq_xpb, hx_pb.constantCoeff_comp]
      rw [← h0]
      exact hW.comp _
    have h_ana : AnalyticAt ℂ (fun c : ℂ ↦ f _ (e_pb (c • v))) 0 :=
      ((h_hol_pb hf hW0).2).comp_of_eq (by fun_prop : AnalyticAt ℂ (fun c : ℂ ↦ c • v) 0) (zero_smul ℂ v)
    refine ⟨h_ana, ?_⟩
    have h_eval : (f _ pt).map (embValRing (p := p)).subtype = f _ x_pb := by
      rw [← hpt_eq_xpb]
      exact (hf (CommRingCat.ofHom (MvPowerSeries.map (embValRing (p := p)).subtype)) pt hW).symm
    rw [h_eval]
    exact (hx_pb hW0).2 f hf v

end EtaleCartierDisk


end ERH.VacuumDescent.CubicalFibreModel

/-! ## JR-002 §§6–8 & G1–G6: Asymmetric light-row-debited split-wild line, block-cube constructor,
and asymmetric Schur-jet bound -/

section AsymmetricJR002Line

open New NumberField InfinitePlace Fintype Space MvPowerSeries

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Realises the rational fixed-bottom light-row shrinking norm `p ^ (-P.splitWildLightRowDebit p)`
as the norm of an algebraic element of `ℂ_[p]`. -/
theorem exists_splitWildLightRowScale (P : Parameters k) (p : ℕ) [hp : Fact p.Prime] :
    ∃ a : ℂ_[p], a ≠ 0 ∧ ‖a‖ = (p : ℝ) ^ (-(P.splitWildLightRowDebit p)) := by
  let q : ℚ := max 1 ((padicValNat p (NumberField.discr k).natAbs : ℚ) / 2)
  have hq : (q : ℝ) = P.splitWildLightRowDebit p := by
    simp [q, splitWildLightRowDebit]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p]) ^ q.num) q.den_pos
  have hnorm : ‖a‖ = (p : ℝ) ^ (-(q : ℝ)) := by
    refine (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp0.le _) q.den_ne_zero).mp ?_
    rw [← norm_pow, ha, norm_zpow, norm_p_eq_inv, inv_zpow, ← Real.rpow_mul_natCast hp0.le]
    have hnum : (-(q : ℝ)) * q.den = -(q.num : ℝ) := by
      rw [Rat.cast_def]; field_simp
    rw [hnum, Real.rpow_neg hp0.le, Real.rpow_intCast]
  have hne : a ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    exact (Real.rpow_pos_of_pos hp0 _).ne' hnorm.symm
  exact ⟨a, hne, hq ▸ hnorm⟩

/-- A light-row contraction of the prescribed size in the valuation ring of the complex reading. -/
theorem exists_complexLightRowContraction (P : Parameters k) (p : ℕ) [hp : Fact p.Prime] [PadicPlace p] :
    ∃ a : embValRing (p := p), ‖ιₚ (a : ℂ)‖ = (p : ℝ) ^ (-P.splitWildLightRowDebit p) := by
  let q : ℚ := max 1 ((padicValNat p (NumberField.discr k).natAbs : ℚ) / 2)
  have hq : (q : ℝ) = P.splitWildLightRowDebit p := by simp [q, splitWildLightRowDebit]
  obtain ⟨r, hr⟩ := exists_complex_rationalScale (X := Unit) p (fun _ ↦ q)
  have h := (hr ()).2.trans (congrArg (fun d : ℝ ↦ (p : ℝ) ^ (-d)) hq)
  exact ⟨⟨r (), h.le.trans (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.out.one_le)
    (neg_nonpos.mpr (zero_le_one.trans (P.one_le_splitWildLightRowDebit p))))⟩, h⟩

/-- The complex diagonal used to restrict the initial signed disk in the Schur estimate. -/
def splitWildSchurContraction (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) : embValRing (p := p) :=
  if P.placeRow s τ = P.basePlace then 1 else (P.exists_complexLightRowContraction p).choose

/-- **Unconditional block norm-similitude for EVERY `p ∣ P.q₁ s` (INCLUDING `p = 2`!):**
combining `P.quadChar_eq_one_of_dvd`, `P.quadChar_eq_one_iff_star_ne`, and
`ERH.VacuumDescent.exists_integral_normSimilitude_approx_idempotent` (`VacuumDescent.lean:2122`),
for every `p ∣ P.q₁ s`, every `[PadicPlace p]`, and every base block `ς : InfinitePlace k`,
there exist `a : 𝓞 P.F` and `M_pow : ℕ` (`M_pow = h ^ 2 * p ^ 2`) with:
1. `(a : P.F) * star (a : P.F) = (M_pow : P.F)`,
2. `‖(M_pow : ℂ_[p])‖ < 1` (since `p ∣ M_pow`, valid at ALL `p` incl. `p = 2`!), and
3. `‖ιₚ (Φ τ (algebraMap P.F (P.E s) (a : P.F))) - 1‖ < 1` for EVERY `τ : P.Φ s` in block `ς`! -/
theorem exists_block_normSimilitude (P : Parameters k) {s p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hp_q1 : p ∣ P.q₁ s) (ς : InfinitePlace k) :
    ∃ (a : 𝓞 P.F) (M_pow : ℕ),
      (a : P.F) * star (a : P.F) = (M_pow : P.F) ∧
      ‖(M_pow : ℂ_[p])‖ < 1 ∧
      ∀ τ : P.Φ s, P.placeRow s τ = ς →
        ‖ιₚ (Φ τ (algebraMap P.F (P.E s) (a : P.F))) - 1‖ < 1 := by
  classical
  -- Pick one representative `τ₀ : P.Φ s` in block `ς`.
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : P.Φ s, P.placeRow s τ₀ = ς := by
    let : Algebra k ℂ := ς.embedding.toAlgebra
    let embE : P.E s →ₐ[k] ℂ := IsAlgClosed.lift
    refine ⟨InfinitePlace.mk embE.toRingHom, ?_⟩
    change (InfinitePlace.mk embE.toRingHom).comap (algebraMap k (P.E s)) = ς
    rw [InfinitePlace.comap_mk]
    have hcomp : embE.toRingHom.comp (algebraMap k (P.E s)) = ς.embedding :=
      RingHom.ext fun x ↦ embE.commutes x
    rw [hcomp, InfinitePlace.mk_embedding]
  let φF : P.F →+* ℂ_[p] := (ιₚ.comp (Φ τ₀)).comp (algebraMap P.F (P.E s))
  let v₀ : FinPlace P.F := placeOfEmb φF
  have hv₀_above : v₀ ∈ finPlacesAbove P.F p := by
    rw [mem_finPlacesAbove_iff hp.out, mem_placeOfEmb]
    simp [φF, norm_p_lt_one]
  -- Every `v ∈ finPlacesAbove P.F p` satisfies `star v ≠ v` since every prime of `k` above `p` splits in `P.F`.
  have hstar_ne : ∀ v ∈ finPlacesAbove P.F p, star v ≠ v := by
    intro v hv
    let q : FinPlace k := FinPlace.comap (algebraMap k P.F) v
    have hq_eq : v.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal := rfl
    have hq_above : q ∈ finPlacesAbove k p := by
      rw [mem_finPlacesAbove_iff hp.out]
      have hpv : (p : 𝓞 P.F) ∈ v.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hv
      simpa [q, FinPlace.mem_comap] using hpv
    exact (P.quadChar_eq_one_iff_star_ne hq_eq).1 (P.quadChar_eq_one_of_dvd hp.out hp_q1 hq_above)
  have hstar_mem : ∀ v ∈ finPlacesAbove P.F p, star v ∈ finPlacesAbove P.F p := by
    intro v hv
    rw [mem_finPlacesAbove_iff hp.out, mem_star_place]
    have hpv : (p : 𝓞 P.F) ∈ v.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hv
    simpa using hpv
  -- Construct a conjugate-disjoint CM-half `S_pos ⊆ finPlacesAbove P.F p` containing `v₀`.
  let e_fin := Fintype.equivFin ↥(finPlacesAbove P.F p)
  let S_pos : Finset (FinPlace P.F) :=
    (finPlacesAbove P.F p).filter fun v ↦
      v = v₀ ∨ (v ≠ star v₀ ∧
        ∃ (hv : v ∈ finPlacesAbove P.F p) (hvs : star v ∈ finPlacesAbove P.F p),
          e_fin ⟨v, hv⟩ < e_fin ⟨star v, hvs⟩)
  have hv₀_mem : v₀ ∈ S_pos := Finset.mem_filter.2 ⟨hv₀_above, Or.inl rfl⟩
  have hS_sub : ∀ v ∈ S_pos, v ∈ finPlacesAbove P.F p := fun v hv ↦ (Finset.mem_filter.1 hv).1
  have hS_cover : ∀ v ∈ finPlacesAbove P.F p, v ∈ S_pos ∨ star v ∈ S_pos := by
    intro v hv
    by_cases h1 : v = v₀
    · exact Or.inl (h1 ▸ hv₀_mem)
    · by_cases h2 : v = star v₀
      · right; rw [h2, star_star]; exact hv₀_mem
      · have hsv : star v ∈ finPlacesAbove P.F p := hstar_mem v hv
        have hne_s : star v ≠ v := hstar_ne v hv
        have hne_fin : e_fin ⟨v, hv⟩ ≠ e_fin ⟨star v, hsv⟩ := fun h ↦
          hne_s (congrArg Subtype.val (e_fin.injective h)).symm
        rcases lt_or_gt_of_ne hne_fin with hlt | hgt
        · exact Or.inl (Finset.mem_filter.2 ⟨hv, Or.inr ⟨h2, hv, hsv, hlt⟩⟩)
        · right
          refine Finset.mem_filter.2 ⟨hsv, Or.inr ⟨fun hs ↦ h1 (by simpa [star_star] using congrArg star hs),
            hsv, by rwa [star_star], by simpa [star_star] using hgt⟩⟩
  have hS_disj : ∀ v ∈ S_pos, star v ∉ S_pos := by
    intro v hv hsv
    have hv_a := (Finset.mem_filter.1 hv).1
    rcases (Finset.mem_filter.1 hv).2 with rfl | ⟨hv_ns, _, _, hlt⟩
    · rcases (Finset.mem_filter.1 hsv).2 with hs0 | ⟨hns, _, _, _⟩
      · exact hstar_ne v₀ hv₀_above hs0
      · exact hns rfl
    · rcases (Finset.mem_filter.1 hsv).2 with hs0 | ⟨_, _, _, hlt2⟩
      · exact hv_ns (by simpa [star_star] using congrArg star hs0)
      · have hlt2' : e_fin ⟨star v, hstar_mem v hv_a⟩ < e_fin ⟨v, hv_a⟩ := by
          simpa [star_star] using hlt2
        exact lt_asymm hlt hlt2'
  obtain ⟨a, h, _, _, _, hnorm_a, hv_le, _⟩ :=
    ERH.VacuumDescent.exists_integral_normSimilitude_approx_idempotent S_pos hS_sub hS_cover hS_disj 1
  refine ⟨a, h ^ 2 * p ^ (2 * 1), hnorm_a, ?_, ?_⟩
  · -- `‖((h ^ 2 * p ^ 2 : ℕ) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ 2 < 1`.
    simp only [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_p_eq_inv (p := p)]
    have hh1 : ‖(h : ℂ_[p])‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℂ_[p] h)
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hpow_lt : ((p : ℝ)⁻¹) ^ (2 * 1) < 1 := pow_lt_one₀ (by positivity) hinv_lt (by omega)
    exact (mul_le_of_le_one_left (by positivity) hh1).trans_lt hpow_lt
  · intro τ hτ
    have hcomp_eq : (Φ τ).comp (algebraMap P.F (P.E s)) = (Φ τ₀).comp (algebraMap P.F (P.E s)) :=
      (P.comp_algebraMap_F_eq_iff_placeRow_eq τ τ₀).2 (hτ.trans hτ₀.symm)
    have hval_eq : ιₚ (Φ τ (algebraMap P.F (P.E s) (a : P.F))) - 1 = φF ((a : P.F) - 1) := by
      have h1 := RingHom.congr_fun hcomp_eq (a : P.F)
      simp only [RingHom.comp_apply] at h1
      rw [h1]
      simp [φF]
    rw [hval_eq]
    have hmem_v₀ : (a - 1 : 𝓞 P.F) ∈ v₀.asIdeal := by
      have hval1 := hv_le v₀ hv₀_mem
      rw [pow_one] at hval1
      have hp_lt : v₀.valuation P.F (p : P.F) < 1 := by
        have hp_in : (p : 𝓞 P.F) ∈ v₀.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hv₀_above
        change v₀.valuation P.F (algebraMap (𝓞 P.F) P.F (p : 𝓞 P.F)) < 1
        rw [v₀.valuation_of_algebraMap]
        exact (v₀.intValuation_lt_one_iff_mem (p : 𝓞 P.F)).2 hp_in
      have ha_lt : v₀.valuation P.F (algebraMap (𝓞 P.F) P.F (a - 1 : 𝓞 P.F)) < 1 := by
        simpa using lt_of_le_of_lt hval1 hp_lt
      rw [v₀.valuation_of_algebraMap] at ha_lt
      exact (v₀.intValuation_lt_one_iff_mem (a - 1 : 𝓞 P.F)).1 ha_lt
    have hnorm_lt : ‖φF ((a - 1 : 𝓞 P.F) : P.F)‖ < 1 := by
      rwa [mem_placeOfEmb] at hmem_v₀
    simpa using hnorm_lt

end New.Parameters

namespace ERH

/-- **Asymmetric Cartier radii (JR-002 §§6–7, G3/G6):**
retains the FULL Cartier radius `1 / (p - 1) - P.splitWildPartnerGain s p τ` on the single heavy
block `P.placeRow s τ = P.basePlace`, and shrinks ONLY the light blocks `P.placeRow s τ ≠ P.basePlace`
by the fixed-bottom constant `P.splitWildLightRowDebit p = max 1 (v_p(disc k) / 2)`. -/
noncomputable def ThetaModel.splitWildAsymmetricRadius
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] (_M : ThetaModel P s) (τ : P.Φ s) : ℂ_[p] :=
  open scoped Classical in
  if P.placeRow s τ = P.basePlace then
    (P.exists_splitWildPartnerScale s p τ).choose
  else
    (P.exists_splitWildPartnerScale s p τ).choose * (P.exists_splitWildLightRowScale p).choose

lemma ThetaModel.norm_splitWildAsymmetricRadius
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (M : ThetaModel P s) (τ : P.Φ s) :
    ‖M.splitWildAsymmetricRadius τ‖ =
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
        ((P.splitWildPartnerGain s p τ : ℝ) -
          if P.placeRow s τ = P.basePlace then 0 else P.splitWildLightRowDebit p))) := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  unfold splitWildAsymmetricRadius
  split_ifs with hrow
  · simpa only [sub_zero] using (P.exists_splitWildPartnerScale s p τ).choose_spec
  · rw [norm_mul, (P.exists_splitWildPartnerScale s p τ).choose_spec,
      (P.exists_splitWildLightRowScale p).choose_spec.2, ← Real.rpow_add hp0]
    congr 1; ring

/-- **Asymmetric light-row-debited split-wild endpoint line (JR-002 §§6–8, G1–G6):**
requires the normalized unit `θ` AND the prime-to-`p` rational torsion translate prefactors to be
integral ONLY on the asymmetric radii `M.splitWildAsymmetricRadius` (full Cartier radius on the
single heavy block `P.basePlace`; shrunk by `P.splitWildLightRowDebit p` on light blocks
`P.placeRow s τ ≠ P.basePlace`). -/
def ThetaModel.HasSplitWildAsymmetricLine
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s : ℕ} (M : ThetaModel P s) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  WildThetaDisc.IntegralCoeffs
      ((((MvPowerSeries.constantCoeff M.U)⁻¹ • M.U).map (ιₚ.comp M.K.val.toRingHom)).rescale
        M.splitWildAsymmetricRadius) ∧
    ∀ (γ : P.E s) (m : ℕ), p.Coprime m →
      finiteImage id ((m : P.E s) * γ) ∈ Ô (P.E s) →
      SplitWildPrefactorCert p (fun z ↦ M.splitWildAsymmetricRadius z.1)
        (M.splitWildLinePrefactor (finiteImage id γ))

/-- **JR-002 §7 / G6 asymmetric Schur-jet bound:**
from `M.HasSplitWildAsymmetricLine p`, directly feeds `SplitWildThetaModel.norm_schurJet_le`
(`ThetaLiftGauge.lean`) with `Δ = 0` and per-mark gain `splitWildPartnerGain - lightRowDebit` to
bound every matrix-rank Schur jet with debit ONLY on off-`basePlace` (light) boxes! -/
theorem ThetaModel.norm_schurJet_le_of_splitWildAsymmetric
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (M : ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (hasym : M.HasSplitWildAsymmetricLine p)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * M.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, (P.splitWildPartnerGain s p τ : ℝ) * boxesAt κ N τ) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) := by
  classical
  intro N
  obtain ⟨hθ_int, hline⟩ := hasym
  let G (τ : P.Φ s) : ℝ :=
    (P.splitWildPartnerGain s p τ : ℝ) -
      if P.placeRow s τ = P.basePlace then 0 else P.splitWildLightRowDebit p
  have hθ₀ : constantCoeff (((constantCoeff M.U)⁻¹ • M.U).map (ιₚ.comp M.K.val.toRingHom)) = 1 := by
    rw [show ((constantCoeff M.U)⁻¹ • M.U) = thetaModelNormU P M from (thetaModelNormU_eq_smul P M).symm,
      constantCoeff_map, constantCoeff_thetaModelNormU, map_one]
  let cert : SplitWildCert p (((constantCoeff M.U)⁻¹ • M.U).map (ιₚ.comp M.K.val.toRingHom))
      M.splitWildAsymmetricRadius 0 :=
    splitWildCert_of_integralCoeffs le_rfl hθ₀ hθ_int
  let W : SplitWildThetaModel (P.E s) p :=
    M.splitWildModel p M.splitWildAsymmetricRadius G (fun τ ↦ M.norm_splitWildAsymmetricRadius τ) 0 le_rfl cert
  -- Row products on the asymmetric domain via `hasRowProducts_of_linePrefactors`.
  have hprodRows : W.HasRowProducts (n := n) (n' := n') M.s_upper
      (thetaModelGenSet (p := p) P ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) M 1) :=
    M.hasRowProducts_of_linePrefactors M.splitWildAsymmetricRadius G
      (fun τ ↦ M.norm_splitWildAsymmetricRadius τ) 0 le_rfl (cert := cert) hline n n'
  let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  have hprod : ∏ τ : P.Φ s, ‖ιₚ (c τ)‖ ^ boxesAt κ N τ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun τ _ ↦ pow_le_one₀ (norm_nonneg _) (hc τ)
  have hspan : f ∈ thetaModelStandardSpan (p := p) P V M 1 := by
    rw [← standardData_eq_thetaModelStandardSpan P V M h_vac h_prim]; exact hf
  have hjet := W.norm_schurJet_le hprodRows hspan hκ i' i
  rw [V.jetSeriesPi_mul_eq_rescale, schurJet_rescale_pi hκ, Matrix.smul_apply,
    smul_eq_mul, map_mul, norm_mul, map_prod, norm_prod]
  simp only [map_pow, norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg _) hprod).trans (hjet.trans_eq ?_)
  congr 1
  have hsumG :
      ∑ τ : P.Φ s, W.gain (W.row τ) * (boxesAt κ N τ : ℝ) =
        (∑ τ : P.Φ s, (P.splitWildPartnerGain s p τ : ℝ) * (boxesAt κ N τ : ℝ)) -
          P.splitWildLightRowDebit p *
            ∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ) := by
    change ∑ τ : P.Φ s, G τ * (boxesAt κ N τ : ℝ) = _
    simp_rw [G, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hrow : P.placeRow s τ = P.basePlace <;> simp [hrow]
  change (diagramDigitSumLoss p κ N : ℝ) - (∑ τ : P.Φ s, W.gain (W.row τ) * (boxesAt κ N τ : ℝ)) +
      (boxes κ N : ℝ) * (0 : ℝ) = _
  rw [hsumG]
  ring

/-- **Complete fixed-support asymmetric Schur-jet bound at ALL `p ∣ P.q₁ s` (G6 consumer entry point):**
combines `norm_schurJet_le_of_splitWildAsymmetric` on positive-gain readings with
`norm_schurJet_le_of_markedEndpointSections_of_splitWildExitGain_eq_zero` on all zero-gain
(`F`-ordinary, including ordinary readings above `p ∣ discr k`) readings! -/
theorem ThetaModel.norm_schurJet_le_of_dvd_q₁_asymmetric
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (M : ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (h_marked : M.HasMarkedEndpointSections (p := p) 1) (hdvd : p ∣ P.q₁ s)
    (hline : (∃ τ : P.Φ s, P.splitWildPartnerGain s p τ ≠ 0) → M.HasSplitWildAsymmetricLine p)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ)
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * M.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) := by
  classical
  intro N wt
  have hwt_eq (τ : P.Φ s) :
      (∑' e : ℕ, if 0 < e then
        wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
          ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) =
      (P.splitWildPartnerGain s p τ : ℝ) * boxesAt κ N τ := by
    rw [P.splitWildPartnerGain_eq_tsum τ, ← tsum_mul_right, boxesAt_eq_add]
    refine tsum_congr fun e ↦ by split_ifs <;> ring
  simp_rw [hwt_eq]
  by_cases hpos : ∃ τ : P.Φ s, P.splitWildPartnerGain s p τ ≠ 0
  · exact M.norm_schurJet_le_of_splitWildAsymmetric h_vac h_prim (hline hpos) hκ hf hc i' i
  · push Not at hpos
    simp only [hpos, Rat.cast_zero, zero_mul, Finset.sum_const_zero, neg_zero, zero_add]
    refine (M.norm_schurJet_le_of_markedEndpointSections_of_splitWildExitGain_eq_zero
      hdvd h_marked hpos hκ hf hc i' i).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le) ?_
    have hnn : 0 ≤ P.splitWildLightRowDebit p *
        ∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ) :=
      mul_nonneg (le_trans zero_le_one (P.one_le_splitWildLightRowDebit p))
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    linarith

/-- Initial Cartier-rescaled normalized theta unit `θ(t₀ · Z)` at the full reading-dependent
Cartier radii `t₀ τ = (P.exists_splitWildPartnerScale s p τ).choose`. -/
noncomputable def ThetaModel.splitWildInitUnit
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s : ℕ} (M : ThetaModel P s) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    MvPowerSeries (P.Φ s) ℂ_[p] :=
  (((MvPowerSeries.constantCoeff M.U)⁻¹ • M.U).map (ιₚ.comp M.K.val.toRingHom)).rescale
    (fun τ : P.Φ s ↦ (P.exists_splitWildPartnerScale s p τ).choose)

/-- **MASTER JR-002 §§6–8 CONSTRUCTOR FOR `M.HasSplitWildAsymmetricLine p`:**
directly consumes `WildThetaDisc.integral_rescale_of_hasIntegralCube_blocks_of_sep`,
`WildThetaDisc.integral_of_normSimilitude_power_eq`, AND `New.Parameters.exists_selfAdjoint_sep_of_placeRow_ne`!
Requires ONLY:
1. **(G1/G2 cube):** `HasIntegralCube (M.splitWildInitUnit p)` on the initial Cartier radii
   (eliminating G1 pair-factorization, `(U)`, AND `(C)` automatically!);
2. **(G4 pure blocks, incl. `p = 2`):** for each `k`-block `ς : InfinitePlace k`, EITHER pure-block
   integrality at its block scale (`1` on `P.basePlace`, `a_light` on `ς ≠ P.basePlace`), OR a
   dyadic-safe norm-similitude power identity `(face (B_ς) F).rescale a_sim = Q * (face (B_ς) F) ^ M`
   (`‖(M : ℂ_[p])‖ < 1`, `∀ x, ‖a_sim x - 1‖ < 1`, `IntegralCoeffs Q`);
3. **(G2 separating adjunction `(S)` ONLY):** for each pair of distinct `k`-blocks `ς₁ ≠ ς₂` and
   every self-adjoint `b : 𝓞 k`, `IntegralCoeffs (blockAdjointQuotient B_{ς₁,ς₂} (ιₚ (ς₁.embedding b)) (ιₚ (ς₂.embedding b)))`;
4. **(G5 asymmetric translate prefactors):** `SplitWildPrefactorCert` on `M.splitWildAsymmetricRadius`
   for prime-to-`p` rational torsion translates `γ`. -/
theorem ThetaModel.hasSplitWildAsymmetricLine_of_cube_blocks
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (M : ThetaModel P s)
    (hCube : WildThetaDisc.HasIntegralCube (M.splitWildInitUnit p))
    (hPure : ∀ (ς : InfinitePlace k) (Bς : Finset (P.Φ s)),
      (∀ τ, τ ∈ Bς ↔ P.placeRow s τ = ς) →
      WildThetaDisc.IntegralCoeffs
          (rescale (fun τ ↦ if P.placeRow s τ = P.basePlace then (1 : ℂ_[p]) else
              (P.exists_splitWildLightRowScale p).choose) (WildThetaDisc.face Bς (M.splitWildInitUnit p))) ∨
        ∃ (Q : MvPowerSeries (P.Φ s) ℂ_[p]) (M_pow : ℕ) (a_sim : P.Φ s → ℂ_[p]),
          WildThetaDisc.IntegralCoeffs Q ∧ ‖(M_pow : ℂ_[p])‖ < 1 ∧ (∀ τ, ‖a_sim τ - 1‖ < 1) ∧
          (WildThetaDisc.face Bς (M.splitWildInitUnit p)).rescale a_sim =
            Q * (WildThetaDisc.face Bς (M.splitWildInitUnit p)) ^ M_pow)
    (hAdj : ∀ (ς₁ ς₂ : InfinitePlace k) (_ : ς₁ ≠ ς₂) (b : 𝓞 k)
      (A₁ A₂ : Finset (P.Φ s)) (e : ↥A₁ ⊕ ↥A₂ ↪ P.Φ s),
      (∀ x : ↥A₁, P.placeRow s (e (.inl x)) = ς₁) →
      (∀ y : ↥A₂, P.placeRow s (e (.inr y)) = ς₂) →
      WildThetaDisc.IntegralCoeffs
        (WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed (M.splitWildInitUnit p) e)
          (ιₚ (ς₁.embedding (b : k))) (ιₚ (ς₂.embedding (b : k)))))
    (hG5 : ∀ (γ : P.E s) (m : ℕ), p.Coprime m →
      finiteImage id ((m : P.E s) * γ) ∈ Ô (P.E s) →
      SplitWildPrefactorCert p (fun z ↦ M.splitWildAsymmetricRadius z.1)
        (M.splitWildLinePrefactor (finiteImage id γ))) :
    M.HasSplitWildAsymmetricLine p := by
  classical
  refine ⟨?_, hG5⟩
  let lo : LinearOrder (InfinitePlace k) :=
    LinearOrder.lift' (Fintype.equivFin (InfinitePlace k)) (Fintype.equivFin _).injective
  let a_blk : InfinitePlace k → ℂ_[p] :=
    fun ς ↦ if ς = P.basePlace then 1 else (P.exists_splitWildLightRowScale p).choose
  have ha_le (ς : InfinitePlace k) : ‖a_blk ς‖ ≤ 1 := by
    dsimp only [a_blk]
    split_ifs
    · simp
    · rw [(P.exists_splitWildLightRowScale p).choose_spec.2]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.out.one_le)
        (neg_nonpos.2 (le_trans zero_le_one (P.one_le_splitWildLightRowDebit p)))
  have hF1 : constantCoeff (M.splitWildInitUnit p) = 1 := by
    unfold ThetaModel.splitWildInitUnit
    rw [show ((constantCoeff M.U)⁻¹ • M.U) = thetaModelNormU P M from (thetaModelNormU_eq_smul P M).symm]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_map, constantCoeff_thetaModelNormU, map_one]
  have h_res_eq :
      ((((MvPowerSeries.constantCoeff M.U)⁻¹ • M.U).map (ιₚ.comp M.K.val.toRingHom)).rescale
          M.splitWildAsymmetricRadius) =
        (M.splitWildInitUnit p).rescale (fun τ : P.Φ s ↦ a_blk (P.placeRow s τ)) := by
    unfold ThetaModel.splitWildInitUnit
    rw [rescale_rescale]
    refine congrArg (fun f ↦ rescale f _) (funext fun τ ↦ ?_)
    dsimp only [ThetaModel.splitWildAsymmetricRadius, a_blk, Pi.mul_apply]
    split_ifs <;> ring
  rw [h_res_eq]
  refine @WildThetaDisc.integral_rescale_of_hasIntegralCube_blocks_of_sep (P.Φ s) (InfinitePlace k)
    p hp _ _ _ lo _ hF1 hCube (P.placeRow s) a_blk ha_le ?_ ?_
  · intro ς
    let Bς : Finset (P.Φ s) :=
      @Finset.filter (P.Φ s) (fun r ↦ P.placeRow s r = ς)
        (fun r ↦ lo.toDecidableEq (P.placeRow s r) ς) Finset.univ
    have hBς (τ : P.Φ s) : τ ∈ Bς ↔ P.placeRow s τ = ς := by
      simp only [Bς, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hPure ς Bς hBς with hdir | ⟨Q, M_pow, a_sim, hQ, hM, ha_sim, heq⟩
    · exact hdir
    · have hface1 : constantCoeff (WildThetaDisc.face Bς (M.splitWildInitUnit p)) = 1 := by
        unfold WildThetaDisc.face
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
          coeff_zero_eq_constantCoeff_apply]
        exact hF1
      have hface_int := WildThetaDisc.integral_of_normSimilitude_power_eq hface1 hQ hM ha_sim heq
      intro d
      rw [coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
      have hprod_le : ∏ τ ∈ d.support, ‖a_blk (P.placeRow s τ) ^ d τ‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦ by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha_le _)
      exact (mul_le_of_le_one_left (norm_nonneg _) hprod_le).trans (hface_int d)
  · intro ς₁ ς₂ hij
    right
    have hne : ς₁ ≠ ς₂ := @ne_of_lt _ lo.toPreorder _ _ hij
    obtain ⟨b, hb₁, hb₂, hsep⟩ := P.exists_selfAdjoint_sep_of_placeRow_ne hne
    refine ⟨ιₚ (ς₁.embedding (b : k)), ιₚ (ς₂.embedding (b : k)), hb₁, hb₂,
      hAdj ς₁ ς₂ hne b _ _ _
        (fun x ↦ (@Finset.mem_filter _ _ (fun a ↦ lo.toDecidableEq (P.placeRow s a) ς₁) _ _).1 x.2 |>.2)
        (fun y ↦ (@Finset.mem_filter _ _ (fun a ↦ lo.toDecidableEq (P.placeRow s a) ς₂) _ _).1 y.2 |>.2), ?_⟩
    -- At least one of `ς₁, ς₂` is a light block (`≠ P.basePlace`), so `‖a_blk ς₁‖ * ‖a_blk ς₂‖ ≤ ‖a_light‖`!
    have hprod_le : ‖a_blk ς₁‖ * ‖a_blk ς₂‖ ≤ (p : ℝ) ^ (-(P.splitWildLightRowDebit p)) := by
      rcases P.exists_ne_basePlace_of_ne hne with h1 | h2
      · have h1' : ‖a_blk ς₁‖ = (p : ℝ) ^ (-(P.splitWildLightRowDebit p)) := by
          simp only [a_blk, ite_eq_right h1, (P.exists_splitWildLightRowScale p).choose_spec.2]
        rw [h1']
        exact mul_le_of_le_one_right (by positivity) (ha_le ς₂)
      · have h2' : ‖a_blk ς₂‖ = (p : ℝ) ^ (-(P.splitWildLightRowDebit p)) := by
          simp only [a_blk, ite_eq_right h2, (P.exists_splitWildLightRowScale p).choose_spec.2]
        rw [h2']
        exact mul_le_of_le_one_left (by positivity) (ha_le ς₁)
    exact hprod_le.trans hsep

/-- **END-TO-END G1–G5 CONSTRUCTOR USING GLOBAL NORM-SIMILITUDE (ALL `p ∣ P.q₁ s`, INCLUDING `p = 2`!):**
combines `P.exists_block_normSimilitude` (`VacuumDescent:2122`), `WildThetaDisc.integral_of_normSimilitude_power_eq`,
`WildThetaDisc.integral_rescale_of_hasIntegralCube_blocks_of_sep`, and `P.exists_selfAdjoint_sep_of_placeRow_ne`!
Discharges `M.HasSplitWildAsymmetricLine p` for EVERY `p ∣ P.q₁ s` (incl. `p = 2` and `p ∣ discr k`)
from ONLY:
1. **(G1(i))** `WildThetaDisc.HasIntegralCube (M.splitWildInitUnit p)` on the initial Cartier radii `t₀`;
2. **(G4, ZERO `p = 2` case split!)** ONE global norm-similitude identity on `t₀`:
   for every `a : 𝓞 P.F` with `a * star a = M_pow`, `(M.splitWildInitUnit p).rescale a = Q * (M.splitWildInitUnit p) ^ M_pow`
   with `IntegralCoeffs Q`;
3. **(G2, ZERO `(U)` & ZERO `(C)`!)** separating Rosati self-adjoint `b : 𝓞 k` block-adjunction on `t₀`;
4. **(G5)** prime-to-`p` rational torsion prefactors on `M.splitWildAsymmetricRadius`
   (itself discharged from ONE origin disk by `SignedCharts.hasSplitWildAsymmetricPrefactors_of_originDisk`). -/
theorem ThetaModel.hasSplitWildAsymmetricLine_of_normSimilitude_cube_rosati
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (M : ThetaModel P s)
    (hp_q1 : p ∣ P.q₁ s)
    (hCube : WildThetaDisc.HasIntegralCube (M.splitWildInitUnit p))
    (hNormSim : ∀ (a : 𝓞 P.F) (M_pow : ℕ),
      (a : P.F) * star (a : P.F) = (M_pow : P.F) →
      ∃ Q : MvPowerSeries (P.Φ s) ℂ_[p], WildThetaDisc.IntegralCoeffs Q ∧
        (M.splitWildInitUnit p).rescale (fun τ ↦ ιₚ (Φ τ (algebraMap P.F (P.E s) (a : P.F)))) =
          Q * (M.splitWildInitUnit p) ^ M_pow)
    (hAdj : ∀ (ς₁ ς₂ : InfinitePlace k) (_ : ς₁ ≠ ς₂) (b : 𝓞 k)
      (A₁ A₂ : Finset (P.Φ s)) (e : ↥A₁ ⊕ ↥A₂ ↪ P.Φ s),
      (∀ x : ↥A₁, P.placeRow s (e (.inl x)) = ς₁) →
      (∀ y : ↥A₂, P.placeRow s (e (.inr y)) = ς₂) →
      WildThetaDisc.IntegralCoeffs
        (WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed (M.splitWildInitUnit p) e)
          (ιₚ (ς₁.embedding (b : k))) (ιₚ (ς₂.embedding (b : k)))))
    (hG5 : ∀ (γ : P.E s) (m : ℕ), p.Coprime m →
      finiteImage id ((m : P.E s) * γ) ∈ Ô (P.E s) →
      SplitWildPrefactorCert p (fun z ↦ M.splitWildAsymmetricRadius z.1)
        (M.splitWildLinePrefactor (finiteImage id γ))) :
    M.HasSplitWildAsymmetricLine p := by
  classical
  refine M.hasSplitWildAsymmetricLine_of_cube_blocks hCube ?_ hAdj hG5
  intro ς Bς hBς
  right
  obtain ⟨a, M_pow, hnorm_a, hM_lt, ha_lt⟩ := P.exists_block_normSimilitude (s := s) hp_q1 ς
  obtain ⟨Q, hQ_int, hQ_eq⟩ := hNormSim a M_pow hnorm_a
  let a_sim : P.Φ s → ℂ_[p] :=
    fun τ ↦ if τ ∈ Bς then ιₚ (Φ τ (algebraMap P.F (P.E s) (a : P.F))) else 1
  refine ⟨WildThetaDisc.face Bς Q, M_pow, a_sim, ?_, hM_lt, ?_, ?_⟩
  · intro d
    unfold WildThetaDisc.face
    rw [coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
    have hprod : ∏ τ ∈ d.support, ‖(if τ ∈ Bς then (1 : ℂ_[p]) else 0) ^ d τ‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦ by
        rw [norm_pow]; split_ifs <;> [simp; exact pow_le_one₀ (by simp) (by simp)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hprod).trans (hQ_int d)
  · intro τ
    dsimp only [a_sim]
    split_ifs with hτ
    · exact ha_lt τ ((hBς τ).1 hτ)
    · simp
  · have hface_eq := congrArg (WildThetaDisc.face Bς) hQ_eq
    unfold WildThetaDisc.face at hface_eq ⊢
    rw [map_mul, map_pow, rescale_rescale] at hface_eq
    rw [rescale_rescale]
    refine (congrArg (fun f ↦ rescale f (M.splitWildInitUnit p)) (funext fun τ ↦ ?_)).trans hface_eq
    dsimp only [a_sim, Pi.mul_apply]
    split_ifs <;> ring

/-- **G5 FROM ONE ORIGIN DISK ON THE ASYMMETRIC DOMAIN:**
for any signed cubical fibre model `C : SignedCharts σ M (P.E s)` and ONE origin
`IntegralMarkedDisk p` at complex scales `r : P.Φ s → ℂ` matching `‖T.splitWildAsymmetricRadius τ‖`,
automatically discharges the infinite prime-to-`p` rational torsion translate quantifier `hG5` of
`ThetaModel.hasSplitWildAsymmetricLine_of_cube_blocks`! -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.hasSplitWildAsymmetricPrefactors_of_originDisk
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (T : ThetaModel P s)
    (r : P.Φ s → ℂ) (hr_norm : ∀ τ : P.Φ s, ‖ιₚ (r τ)‖ = ‖T.splitWildAsymmetricRadius τ‖)
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * T.s_upper q.1) * z q)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * T.s_upper q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * T.s_upper q.1) * z q) i))
    (hBθ : WildThetaDisc.IntegralCoeffs
      ((B.map ιₚ * (rename (fun τ ↦ (τ, ())) ((thetaModelNormU P T).map (ιₚ.comp T.K.val.toRingHom))).invOfUnit 1).rescale
        (fun q ↦ ιₚ (r q.1)))) :
    ∀ (γ : P.E s) (m : ℕ), p.Coprime m →
      finiteImage id ((m : P.E s) * γ) ∈ Ô (P.E s) →
      SplitWildPrefactorCert p (fun z ↦ T.splitWildAsymmetricRadius z.1)
        (T.splitWildLinePrefactor (finiteImage id γ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hr_ne (τ : P.Φ s) : r τ ≠ 0 := by
    intro h0
    have h := hr_norm τ
    rw [h0, map_zero, norm_zero, T.norm_splitWildAsymmetricRadius] at h
    exact (Real.rpow_pos_of_pos hp0 _).ne' h.symm
  intro γ m hm hγ_mem
  let t : P.Φ s × Unit → ℂ_[p] := fun q ↦ ιₚ (r q.1)
  have h_int_t : WildThetaDisc.IntegralCoeffs
      ((T.splitWildLinePrefactor (p := p) (finiteImage id γ)).rescale t) :=
    C.integral_linePrefactor_on_disk T r hr_ne S hS hunit B D hi hB hBθ γ m hm hγ_mem
  refine .direct ?_
  let u : P.Φ s × Unit → ℂ_[p] := fun q ↦ T.splitWildAsymmetricRadius q.1 / t q
  have hu_norm (q : P.Φ s × Unit) : ‖u q‖ ≤ 1 := by
    dsimp only [u, t]
    rw [norm_div, hr_norm q.1, div_self]
    rw [← hr_norm q.1]
    exact norm_ne_zero_iff.2 ((map_ne_zero ιₚ).2 (hr_ne q.1))
  have hfac : (fun q : P.Φ s × Unit ↦ T.splitWildAsymmetricRadius q.1) = t * u := by
    funext q; dsimp only [u, t, Pi.mul_apply]
    exact (mul_div_cancel₀ _ ((map_ne_zero ιₚ).2 (hr_ne q.1))).symm
  rw [hfac, ← rescale_rescale]
  intro d
  rw [coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
  have hp_le : ∏ q ∈ d.support, ‖u q ^ d q‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun q _ ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu_norm q)
  exact (mul_le_of_le_one_left (norm_nonneg _) hp_le).trans (h_int_t d)

private lemma specMap_rescale_closedPoint {X R : Type} [CommRing R] [IsLocalRing R] (c : X → R) :
    (specMap (MvPowerSeries.rescale c)) (IsLocalRing.closedPoint (MvPowerSeries X R)) =
      IsLocalRing.closedPoint (MvPowerSeries X R) := by
  have hloc : IsLocalHom (MvPowerSeries.rescale c) := by
    refine ⟨fun f hf ↦ ?_⟩
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at hf ⊢
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_zero_eq_constantCoeff_apply] at hf
    exact hf
  exact IsLocalRing.comap_closedPoint (MvPowerSeries.rescale c)

/-- Shrinking an `IntegralMarkedDisk p e` by any integral coordinate scaling
`c : X → embValRing (p := p)` yields an `IntegralMarkedDisk p (fun z ↦ e (fun q ↦ (c q : ℂ) * z q))`. -/
def VacuumDescent.CubicalFibreModel.IntegralMarkedDisk.rescale
    {X : Type} [Fintype X] {Y : Scheme.{0}} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Y)}
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p e)
    (c : X → embValRing (p := p)) :
    VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z ↦ e (fun q ↦ (c q : ℂ) * z q)) where
  point := specMap (MvPowerSeries.rescale c) ≫ D.point
  center := by
    have h0 : (fun q : X ↦ (c q : ℂ) * (0 : X → ℂ) q) = 0 := funext fun _ ↦ mul_zero _
    rw [h0, ← D.center, ← Category.assoc, ← Spec.map_comp]
    congr 1
    change Spec.map _ = Spec.map _
    congr 1
    apply CommRingCat.hom_ext
    ext1 f
    change (embValRing (p := p)).subtype (constantCoeff (MvPowerSeries.rescale c f)) =
      (embValRing (p := p)).subtype (constantCoeff f)
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_zero_eq_constantCoeff_apply]
  reads {V} f hf hV := by
    have hD_V : LandsIn D.point V := by
      refine ((IsLocalRing.closedPoint_mem_iff (D.point ⁻¹ᵁ V)).1 ?_).ge
      change D.point (IsLocalRing.closedPoint _) ∈ V
      rw [← specMap_rescale_closedPoint c]
      exact hV (show IsLocalRing.closedPoint _ ∈ (⊤ : (Spec _).Opens) from trivial)
    have hreads := D.reads f hf hD_V
    have hf_eq : f _ (specMap (MvPowerSeries.rescale c) ≫ D.point) =
        MvPowerSeries.rescale c (f _ D.point) :=
      hf (CommRingCat.ofHom (MvPowerSeries.rescale c)) D.point hD_V
    intro v
    have hfn : (fun z : ℂ ↦ f (CommRingCat.of ℂ) (e fun q : X ↦ (c q : ℂ) * (z • v) q)) =
        fun z : ℂ ↦ f (CommRingCat.of ℂ) (e (z • fun q : X ↦ (c q : ℂ) * v q)) := by
      funext z; congr 2; funext q; simp [Pi.smul_apply]; ring
    have hmap_res :
        MvPowerSeries.map (embValRing (p := p)).subtype (MvPowerSeries.rescale c (f _ D.point)) =
          MvPowerSeries.rescale (fun q : X ↦ (c q : ℂ))
            (MvPowerSeries.map (embValRing (p := p)).subtype (f _ D.point)) := by
      ext d
      simp only [coeff_map, coeff_rescale, map_mul, Finsupp.prod, map_prod, map_pow]
      rfl
    refine ⟨by rw [hfn]; exact (hreads (fun q ↦ (c q : ℂ) * v q)).1, ?_⟩
    rw [hf_eq, hmap_res, MvPowerSeries.rescale_rescale,
      show (fun q : X ↦ (c q : ℂ)) * v = fun q : X ↦ (c q : ℂ) * v q from rfl]
    change rename (fun _ : X ↦ ()) _ = taylorAtZero (fun z : ℂ ↦ f _ (e fun q : X ↦ (c q : ℂ) * (z • v) q))
    rw [hfn]
    exact (hreads (fun q ↦ (c q : ℂ) * v q)).2

/-- **`M.U`-FREE G6 asymmetric Schur-jet bound directly from an integral signed basis `B`:**
consumes `erh-21`'s `SignedCharts.norm_schurJet_le_of_integralBasis` at the exact JR-002 §8
asymmetric debit `loss τ := if P.placeRow s τ = P.basePlace then 0 else P.splitWildLightRowDebit p`
and produces the EXACT `HasStandardDataDivisibility.norm_schurJet_le_of_dvd_q₁` G6 Schur bound
**WITHOUT requiring `M.U` or `hBθ` (`#1908 08:08Z` / `#1950 08:16Z`)**! -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.norm_schurJet_le_of_dvd_q₁_asymmetric_of_integralBasis
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (T : ThetaModel P s)
    (r : P.Φ s → ℂ) (hr_norm : ∀ τ : P.Φ s, ‖ιₚ (r τ)‖ = ‖T.splitWildAsymmetricRadius τ‖)
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * T.s_upper q.1) * z q)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * T.s_upper q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * T.s_upper q.1) * z q) i))
    (hInt : WildThetaDisc.IntegralCoeffs ((B.map ιₚ).rescale (fun q ↦ ιₚ (r q.1))))
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ T.F_vac 0)‖ = 1)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ)
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * T.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) := by
  classical
  intro N wt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hr_ne (τ : P.Φ s) : r τ ≠ 0 := by
    intro h0
    have h := hr_norm τ
    rw [h0, map_zero, norm_zero, T.norm_splitWildAsymmetricRadius] at h
    exact (Real.rpow_pos_of_pos hp0 _).ne' h.symm
  let loss : P.Φ s → ℝ := fun τ ↦
    if P.placeRow s τ = P.basePlace then 0 else P.splitWildLightRowDebit p
  have hr_exit (τ : P.Φ s) :
      ‖ιₚ (r τ)‖ = (p : ℝ) ^
        (-(1 / ((p : ℝ) - 1) - ((P.splitWildExitGain s p τ : ℝ) - loss τ))) := by
    rw [hr_norm τ, T.norm_splitWildAsymmetricRadius τ]
  have hjet := C.norm_schurJet_le_of_integralBasis T r hr_ne S hS hunit B D hi hB hInt
    loss hr_exit h_vac h_prim hκ hf c hc i' i
  refine hjet.trans_eq ?_
  congr 1
  have hwt_eq (τ : P.Φ s) :
      (∑' e : ℕ, if 0 < e then
        wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
          ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) =
      (P.splitWildExitGain s p τ : ℝ) * boxesAt κ N τ := by
    change (∑' e : ℕ, if 0 < e then
        wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
          ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) =
      (P.splitWildPartnerGain s p τ : ℝ) * boxesAt κ N τ
    rw [P.splitWildPartnerGain_eq_tsum τ, ← tsum_mul_right, boxesAt_eq_add]
    refine tsum_congr fun e ↦ by split_ifs <;> ring
  simp_rw [hwt_eq]
  have hsum :
      ∑ τ : P.Φ s, ((P.splitWildExitGain s p τ : ℝ) - loss τ) * (boxesAt κ N τ : ℝ) =
        (∑ τ : P.Φ s, (P.splitWildExitGain s p τ : ℝ) * (boxesAt κ N τ : ℝ)) -
          P.splitWildLightRowDebit p *
            ∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hrow : P.placeRow s τ = P.basePlace <;> simp [loss, hrow]
  rw [hsum]
  ring

/-- The actual complex parameters of the restricted disk have the model's asymmetric radii. -/
theorem ThetaModel.norm_splitWildSchurContraction_mul
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (T : ThetaModel P s) (r₀ : P.Φ s → ℂ)
    (hr₀ : ∀ τ, ‖ιₚ (r₀ τ)‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ : ℝ))))
    (τ : P.Φ s) :
    ‖ιₚ ((P.splitWildSchurContraction s p τ : ℂ) * r₀ τ)‖ = ‖T.splitWildAsymmetricRadius (p := p) τ‖ := by
  rw [T.norm_splitWildAsymmetricRadius]
  dsimp only [Parameters.splitWildSchurContraction]
  split_ifs
  · simpa only [OneMemClass.coe_one, one_mul, sub_zero] using hr₀ τ
  · rw [map_mul, norm_mul, (P.exists_complexLightRowContraction p).choose_spec, hr₀ τ,
      ← Real.rpow_add (by exact_mod_cast hp.out.pos : (0 : ℝ) < p)]
    congr 1
    change _ = -(1 / ((p : ℝ) - 1) - ((P.splitWildExitGain s p τ : ℝ) - P.splitWildLightRowDebit p))
    ring

/-- **END-TO-END `M.U`-FREE G1–G6 SCHUR BOUND FROM ONE INITIAL CARTIER DISK AND SIGNED BASIS `B`:**
combines `erh-21`'s `SignedCharts.norm_schurJet_le_of_integralBasis`, `IntegralMarkedDisk.rescale`,
`WildThetaDisc.integral_rescale_of_hasIntegralCube_blocks_of_sep`,
`WildThetaDisc.integral_of_normSimilitude_power_eq` (including `p = 2`), and
`New.Parameters.exists_selfAdjoint_sep_of_placeRow_ne` directly on the normalized occupied signed
basis `B` on ONE initial Cartier disk `D₀` — **completely bypassing `M.U` / `hBθ` (`#1908 08:08Z`,
`#1950 08:16Z`)**! -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.norm_schurJet_le_of_dvd_q₁_asymmetric_of_basis_cube_blocks
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (T : ThetaModel P s)
    (r₀ : P.Φ s → ℂ)
    (hr₀_norm : ∀ τ : P.Φ s,
      ‖ιₚ (r₀ τ)‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ : ℝ))))
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (hB0 : ‖ιₚ (constantCoeff B)‖ = 1)
    (D₀ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r₀ q.1 * T.s_upper q.1) * z q)).left))
    {i_chart : M.chart} (hi₀ : LandsIn (C.originDisk (fun z q ↦ (r₀ q.1 * T.s_upper q.1) * z q) D₀).point (M.line.opens i_chart))
    (hB₀ : ReadsTaylor (B.rescale (fun q ↦ r₀ q.1))
      (fun z ↦ C.basis (fun q ↦ (r₀ q.1 * T.s_upper q.1) * z q) i_chart))
    (hCube : let B_init : MvPowerSeries (P.Φ s) ℂ_[p] :=
        ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r₀ τ))
      WildThetaDisc.HasIntegralCube B_init)
    (hPure : let B_init : MvPowerSeries (P.Φ s) ℂ_[p] :=
        ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r₀ τ))
      ∀ (ς : InfinitePlace k) (Bς : Finset (P.Φ s)),
        (∀ τ, τ ∈ Bς ↔ P.placeRow s τ = ς) →
        WildThetaDisc.IntegralCoeffs
            (rescale (fun τ ↦ if P.placeRow s τ = P.basePlace then (1 : ℂ_[p]) else
                (P.exists_splitWildLightRowScale p).choose) (WildThetaDisc.face Bς B_init)) ∨
          ∃ (Q : MvPowerSeries (P.Φ s) ℂ_[p]) (M_pow : ℕ) (a_sim : P.Φ s → ℂ_[p]),
            WildThetaDisc.IntegralCoeffs Q ∧ ‖(M_pow : ℂ_[p])‖ < 1 ∧ (∀ τ, ‖a_sim τ - 1‖ < 1) ∧
            (WildThetaDisc.face Bς B_init).rescale a_sim =
              Q * (WildThetaDisc.face Bς B_init) ^ M_pow)
    (hAdj : let B_init : MvPowerSeries (P.Φ s) ℂ_[p] :=
        ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r₀ τ))
      ∀ (ς₁ ς₂ : InfinitePlace k) (_ : ς₁ ≠ ς₂) (b : 𝓞 k)
        (A₁ A₂ : Finset (P.Φ s)) (e : ↥A₁ ⊕ ↥A₂ ↪ P.Φ s),
        (∀ x : ↥A₁, P.placeRow s (e (.inl x)) = ς₁) →
        (∀ y : ↥A₂, P.placeRow s (e (.inr y)) = ς₂) →
        WildThetaDisc.IntegralCoeffs
          (WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B_init e)
            (ιₚ (ς₁.embedding (b : k))) (ιₚ (ς₂.embedding (b : k)))))
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ T.F_vac 0)‖ = 1)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ)
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * T.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) := by
  classical
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  let c_blk := P.splitWildSchurContraction s p
  let r : P.Φ s → ℂ := fun τ ↦ (c_blk τ : ℂ) * r₀ τ
  have hr_norm := T.norm_splitWildSchurContraction_mul r₀ hr₀_norm
  -- Shrink the initial origin disk `D₀` by `c_blk` using `IntegralMarkedDisk.rescale`.
  let D_sh := D₀.rescale (fun q : P.Φ s × Unit ↦ c_blk q.1)
  have hmap_eq (z : P.Φ s × Unit → ℂ) :
      (C.integralChartPoint (p := p) (fun q ↦ (r₀ q.1 * T.s_upper q.1) * ((c_blk q.1 : ℂ) * z q))).left =
        (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * T.s_upper q.1) * z q)).left := by
    congr 2; funext q; dsimp only [r]; ring
  let D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * T.s_upper q.1) * z q)).left) :=
    D_sh.mapOfEq (𝟙 _) (fun z ↦ (Category.comp_id _).trans (hmap_eq z))
  have hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * T.s_upper q.1) * z q) D).point (M.line.opens i_chart) := by
    change LandsIn (((specMap (MvPowerSeries.rescale (fun q : P.Φ s × Unit ↦ c_blk q.1)) ≫ D₀.point) ≫ 𝟙 _) ≫
      (chartProjection (σ := σ) (M := M) (p := p)).left) (M.line.opens i_chart)
    rw [Category.comp_id, Category.assoc]
    exact hi₀.comp _
  have hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * T.s_upper q.1) * z q) i_chart) := by
    intro v
    let v' : P.Φ s × Unit → ℂ := fun q ↦ (c_blk q.1 : ℂ) * v q
    have hfn : (fun z : ℂ ↦ C.basis (fun q ↦ (r q.1 * T.s_upper q.1) * (z • v) q) i_chart) =
        fun z : ℂ ↦ C.basis (fun q ↦ (r₀ q.1 * T.s_upper q.1) * (z • v') q) i_chart := by
      funext z; congr 1; funext q; dsimp only [r, v', Pi.smul_apply]; ring
    have hres : MvPowerSeries.rescale v (B.rescale (fun q ↦ r q.1)) =
        MvPowerSeries.rescale v' (B.rescale (fun q ↦ r₀ q.1)) := by
      rw [MvPowerSeries.rescale_rescale, MvPowerSeries.rescale_rescale]
      congr 1; congr 1; funext q; dsimp only [r, v', Pi.mul_apply]; ring
    rw [hfn, hres]
    exact hB₀ v'
  -- Prove integrality of `B_init` at the asymmetric block scale via `integral_rescale_of_hasIntegralCube_blocks_of_sep`.
  let B_init : MvPowerSeries (P.Φ s) ℂ_[p] :=
    ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r₀ τ))
  have hB0_ne : constantCoeff B ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hB0; norm_num at hB0
  have hB_init1 : constantCoeff B_init = 1 := by
    dsimp only [B_init]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_map, constantCoeff_rename,
      ← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply,
      inv_mul_cancel₀ hB0_ne, map_one]
  let lo : LinearOrder (InfinitePlace k) :=
    LinearOrder.lift' (Fintype.equivFin (InfinitePlace k)) (Fintype.equivFin _).injective
  let a_blk : InfinitePlace k → ℂ_[p] :=
    fun ς ↦ if ς = P.basePlace then 1 else (P.exists_splitWildLightRowScale p).choose
  have ha_le (ς : InfinitePlace k) : ‖a_blk ς‖ ≤ 1 := by
    dsimp only [a_blk]
    split_ifs
    · simp
    · rw [(P.exists_splitWildLightRowScale p).choose_spec.2]
      exact Real.rpow_le_one_of_one_le_of_nonpos hp1
        (neg_nonpos.2 (le_trans zero_le_one (P.one_le_splitWildLightRowDebit p)))
  have hB_init_asym :
      WildThetaDisc.IntegralCoeffs (B_init.rescale (fun τ : P.Φ s ↦ a_blk (P.placeRow s τ))) := by
    refine @WildThetaDisc.integral_rescale_of_hasIntegralCube_blocks_of_sep (P.Φ s) (InfinitePlace k)
      p hp _ _ _ lo _ hB_init1 hCube (P.placeRow s) a_blk ha_le ?_ ?_
    · intro ς
      let Bς : Finset (P.Φ s) :=
        @Finset.filter (P.Φ s) (fun τ ↦ P.placeRow s τ = ς)
          (fun τ ↦ lo.toDecidableEq (P.placeRow s τ) ς) Finset.univ
      have hBς (τ : P.Φ s) : τ ∈ Bς ↔ P.placeRow s τ = ς := by
        simp only [Bς, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hPure ς Bς hBς with hdir | ⟨Q, M_pow, a_sim, hQ, hM, ha_sim, heq⟩
      · exact hdir
      · have hface1 : constantCoeff (WildThetaDisc.face Bς B_init) = 1 := by
          unfold WildThetaDisc.face
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
            coeff_zero_eq_constantCoeff_apply]
          exact hB_init1
        have hface_int := WildThetaDisc.integral_of_normSimilitude_power_eq hface1 hQ hM ha_sim heq
        intro d
        rw [coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
        have hprod_le : ∏ τ ∈ d.support, ‖a_blk (P.placeRow s τ) ^ d τ‖ ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦ by
            rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha_le _)
        exact (mul_le_of_le_one_left (norm_nonneg _) hprod_le).trans (hface_int d)
    · intro ς₁ ς₂ hij
      right
      have hne : ς₁ ≠ ς₂ := @ne_of_lt _ lo.toPreorder _ _ hij
      obtain ⟨b, hb₁, hb₂, hsep⟩ := P.exists_selfAdjoint_sep_of_placeRow_ne hne
      refine ⟨ιₚ (ς₁.embedding (b : k)), ιₚ (ς₂.embedding (b : k)), hb₁, hb₂,
        hAdj ς₁ ς₂ hne b _ _ _
          (fun x ↦ (@Finset.mem_filter _ _ (fun a ↦ lo.toDecidableEq (P.placeRow s a) ς₁) _ _).1 x.2 |>.2)
          (fun y ↦ (@Finset.mem_filter _ _ (fun a ↦ lo.toDecidableEq (P.placeRow s a) ς₂) _ _).1 y.2 |>.2), ?_⟩
      have hprod_le : ‖a_blk ς₁‖ * ‖a_blk ς₂‖ ≤ (p : ℝ) ^ (-(P.splitWildLightRowDebit p)) := by
        rcases P.exists_ne_basePlace_of_ne hne with h1 | h2
        · have h1' : ‖a_blk ς₁‖ = (p : ℝ) ^ (-(P.splitWildLightRowDebit p)) := by
            simp only [a_blk, ite_eq_right h1, (P.exists_splitWildLightRowScale p).choose_spec.2]
          rw [h1']; exact mul_le_of_le_one_right (by positivity) (ha_le ς₂)
        · have h2' : ‖a_blk ς₂‖ = (p : ℝ) ^ (-(P.splitWildLightRowDebit p)) := by
            simp only [a_blk, ite_eq_right h2, (P.exists_splitWildLightRowScale p).choose_spec.2]
          rw [h2']; exact mul_le_of_le_one_left (by positivity) (ha_le ς₁)
      exact hprod_le.trans hsep
  -- Transport `IntegralCoeffs` back from `B_init` (on `P.Φ s`) to `(B.map ιₚ).rescale (fun q ↦ ιₚ (r q.1))`.
  have hInt : WildThetaDisc.IntegralCoeffs ((B.map ιₚ).rescale (fun q ↦ ιₚ (r q.1))) := by
    intro d
    let eΦ : P.Φ s × Unit ≃ P.Φ s := Equiv.prodPUnit (P.Φ s)
    let d' : P.Φ s →₀ ℕ := d.mapDomain Prod.fst
    have hd_eq : coeff d' (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)) =
        (constantCoeff B)⁻¹ * coeff d B := by
      have hren : coeff d' (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)) =
          coeff d ((constantCoeff B)⁻¹ • B) := by
        have hinj : Function.Injective (Prod.fst : P.Φ s × Unit → P.Φ s) :=
          fun a b hab ↦ Prod.ext hab (Subsingleton.elim _ _)
        have hXprod (b : P.Φ s × Unit →₀ ℕ) :
            b.prod (fun s_1 e ↦ ((MvPowerSeries.X ∘ Prod.fst : P.Φ s × Unit → MvPowerSeries (P.Φ s) ℂ) s_1) ^ e) =
              monomial (b.mapDomain Prod.fst) 1 := by
          induction b using Finsupp.induction with
          | zero => simp [Finsupp.prod_zero_index, monomial_zero_eq_C]
          | single_add a k b ha hk ih =>
            rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
              Finsupp.prod_single_index (h := fun x e ↦
                ((MvPowerSeries.X ∘ Prod.fst : P.Φ s × Unit → MvPowerSeries (P.Φ s) ℂ) x) ^ e) (pow_zero _),
              ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
            change (monomial (Finsupp.single a.1 1) (1 : ℂ)) ^ k * monomial (b.mapDomain Prod.fst) 1 = _
            rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one,
              show k • Finsupp.single a.1 1 = Finsupp.single a.1 k by
                ext τ; simp [Finsupp.single_apply]]
        rw [rename_eq_subst, coeff_subst (.X_comp _), finsum_eq_single _ d]
        · rw [hXprod d, coeff_monomial]; simp [d']
        · intro b hb
          have hbne : d' ≠ b.mapDomain Prod.fst := fun h ↦ hb (Finsupp.mapDomain_injective hinj h.symm)
          rw [hXprod b, coeff_monomial]; simp [hbne]
      rw [hren, coeff_smul]
    have hcoeff_asym := hB_init_asym d'
    dsimp only [B_init] at hcoeff_asym
    rw [rescale_rescale, coeff_rescale, coeff_map, hd_eq, map_mul, norm_mul, norm_mul] at hcoeff_asym
    have hinv_norm : ‖ιₚ (constantCoeff B)⁻¹‖ = 1 := by rw [map_inv₀, norm_inv, hB0, inv_one]
    rw [hinv_norm, one_mul] at hcoeff_asym
    have hprod_norm :
        ‖d.prod (fun q n ↦ (ιₚ (r q.1)) ^ n)‖ =
          ‖d'.prod (fun τ n ↦ (ιₚ (r₀ τ) * a_blk (P.placeRow s τ)) ^ n)‖ := by
      have hd'_prod : d'.prod (fun τ n ↦ (ιₚ (r₀ τ) * a_blk (P.placeRow s τ)) ^ n) =
          d.prod (fun q n ↦ (ιₚ (r₀ q.1) * a_blk (P.placeRow s q.1)) ^ n) :=
        Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
      rw [hd'_prod, Finsupp.prod, Finsupp.prod, norm_prod, norm_prod]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [norm_pow, norm_pow]
      congr 1
      dsimp only [r, c_blk, Parameters.splitWildSchurContraction, a_blk]
      split_ifs with hrow
      · simp
      · rw [map_mul, norm_mul, norm_mul, (P.exists_complexLightRowContraction p).choose_spec,
          (P.exists_splitWildLightRowScale p).choose_spec.2, mul_comm]
    rw [coeff_rescale, coeff_map, norm_mul, hprod_norm]
    exact hcoeff_asym
  exact C.norm_schurJet_le_of_dvd_q₁_asymmetric_of_integralBasis T r hr_norm S hS hunit B D hi hB
    hInt h_vac h_prim hκ hf hc i' i

/-! ## G4 Geometric Norm-Similitude Pullback on ONE Origin `IntegralMarkedDisk p` (ALL `p ∣ P.q₁ s`, incl. `p = 2`) -/

/-- **Geometric G4 norm-similitude identity on ONE origin `IntegralMarkedDisk p` (ALL `p`, incl. `p = 2`):**
given `C : SignedCharts σ M (P.E s)` with `[ModuleObj (𝓞 P.F) M.group]` intertwining `cmDiag`,
any `a : 𝓞 P.F` and `M_pow : ℕ` with `(a : P.F) * star (a : P.F) = (M_pow : P.F)` and rigidified
Picard class equality `M.line.picClass.atPoint (a • 𝟙 M.group) = M_pow • M.line.picClass`, and
ONE origin `IntegralMarkedDisk p` `D` at scales `r : P.Φ s → ℂ` landing in `M.line.opens i` with
Taylor basis `B`, pulling back the global frame of `(M.line.pow M_pow) ⊗ (M.line.pull [a])⁻¹`
along `D` and cancelling the constant `c_a` at `z = 0` proves:
```
((B_norm.map ιₚ).rescale (ιₚ ∘ r)).rescale (ιₚ ∘ Φ · a) =
  Q * ((B_norm.map ιₚ).rescale (ιₚ ∘ r)) ^ M_pow
```
with `WildThetaDisc.IntegralCoeffs Q` (and ZERO `c_a` norm hypothesis, ZERO `p ≠ 2`!). -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.normSimilitude_basis_on_originDisk
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [ModuleObj (𝓞 P.F) M.group]
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (h_cm : ∀ (a : 𝓞 P.F) (z : P.Φ s × Unit → ℂ),
      C.point z ≫ (a • 𝟙 M.group).left =
        C.point (VacuumDescent.cmDiag (algebraMap P.F (P.E s) (a : P.F)) z))
    (a : 𝓞 P.F) (M_pow : ℕ)
    (hnorm_a : (a : P.F) * star (a : P.F) = (M_pow : P.F))
    (hclass : M.line.picClass.atPoint (a • 𝟙 M.group) = M_pow • M.line.picClass)
    (s_sc r : P.Φ s → ℂ)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * s_sc q.1) * z q)).left))
    {i : M.chart}
    (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * s_sc q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * s_sc q.1) * z q) i)) :
    let B_norm : MvPowerSeries (P.Φ s × Unit) ℂ := (MvPowerSeries.constantCoeff B)⁻¹ • B
    ∃ Q : MvPowerSeries (P.Φ s × Unit) ℂ_[p],
      WildThetaDisc.IntegralCoeffs Q ∧
      ((B_norm.map ιₚ).rescale (fun q ↦ ιₚ (r q.1))).rescale
          (fun q ↦ ιₚ (Φ q.1 (algebraMap P.F (P.E s) (a : P.F)))) =
        Q * ((B_norm.map ιₚ).rescale (fun q ↦ ιₚ (r q.1))) ^ M_pow := by
  classical
  intro B_norm
  let aE : P.E s := algebraMap P.F (P.E s) (a : P.F)
  have hnorm_aE : aE * star aE = (M_pow : P.E s) := by
    have h1 := congrArg (algebraMap P.F (P.E s)) hnorm_a
    simpa [aE, map_mul, map_star_CM, map_natCast] using h1
  -- Step 1: Global frame `f_a` of `(M.line.pow M_pow) ⊗ (M.line.pull [a])⁻¹` over `M.X`.
  have hiso : (M.line.pow M_pow).IsIsomorphic (M.line.pull (a • 𝟙 M.group).left) := by
    apply New.LineBundle.picClass_eq_iff.mp
    rw [New.LineBundle.picClass_pow]
    exact hclass.symm
  obtain ⟨f_a, hf_a⟩ := hiso
  -- Step 2: On `Spec ℂ`, the global ratio `C.basis z i ^ M_pow * f_a (C.point z) / C.basis (cmDiag aE z) j`
  -- is chart-independent, holomorphic, and `idealLattice`-periodic, hence a constant `c_a : ℂ`!
  have hpower_basis :
      ∃ c_a : ℂ, ∀ (z : P.Φ s × Unit → ℂ) (i₁ j₁ : M.chart),
        LandsIn (C.point z) (M.line.opens i₁) →
        LandsIn (C.point (VacuumDescent.cmDiag aE z)) (M.line.opens j₁) →
        C.basis z i₁ ^ M_pow * f_a (fun _ ↦ i₁, j₁) _ (C.point z) =
          c_a * C.basis (VacuumDescent.cmDiag aE z) j₁ := by
    choose J hJ using fun z : P.Φ s × Unit → ℂ ↦ M.line.exists_landsIn (C.point z)
    have hflands {z : P.Φ s × Unit → ℂ} {i₁ j₁ : M.chart}
        (hi₁ : LandsIn (C.point z) (M.line.opens i₁))
        (hj₁ : LandsIn (C.point (VacuumDescent.cmDiag aE z)) (M.line.opens j₁)) :
        LandsIn (C.point z)
          (((M.line.pow M_pow).mul (M.line.pull (a • 𝟙 M.group).left).inv).opens (fun _ ↦ i₁, j₁)) :=
      landsIn_inf.mpr ⟨(landsIn_iInf _).2 fun _ ↦ hi₁,
        landsIn_preimage.mpr (h_cm a z ▸ hj₁)⟩
    let fn (z : P.Φ s × Unit → ℂ) (i₁ j₁ : M.chart) : ℂ :=
      C.basis z i₁ ^ M_pow * f_a (fun _ ↦ i₁, j₁) _ (C.point z) /
        C.basis (VacuumDescent.cmDiag aE z) j₁
    let G (z : P.Φ s × Unit → ℂ) : ℂ := fn z (J z) (J (VacuumDescent.cmDiag aE z))
    have hG (z : P.Φ s × Unit → ℂ) (i₁ j₁ : M.chart)
        (hi₁ : LandsIn (C.point z) (M.line.opens i₁))
        (hj₁ : LandsIn (C.point (VacuumDescent.cmDiag aE z)) (M.line.opens j₁)) :
        G z = fn z i₁ j₁ := by
      have hframe := hf_a.1.2 _ _ _ _
        (hflands (hJ z) (hJ (VacuumDescent.cmDiag aE z))) (hflands hi₁ hj₁)
      have ht := C.transition z (J z) i₁ (hJ z) hi₁
      have hu := C.transition (VacuumDescent.cmDiag aE z) j₁ (J (VacuumDescent.cmDiag aE z)) hj₁ (hJ _)
      simp only [New.LineBundle.mul_transition, New.LineBundle.inv_transition,
        New.LineBundle.pull_transition, New.LineBundle.pow, New.LineBundle.pi_transition,
        Pi.mul_apply, New.PointFn.pull, Pi.pow_apply, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, h_cm] at hframe
      apply (div_eq_div_iff (C.nonzero _ _ (hJ (VacuumDescent.cmDiag aE z))) (C.nonzero _ _ hj₁)).mpr
      rw [hframe, ← ht, ← hu]
      ring
    have hdiff : Differentiable ℂ G := by
      intro z
      let i₁ := J z
      let j₁ := J (VacuumDescent.cmDiag aE z)
      have hij := hflands (hJ z) (hJ (VacuumDescent.cmDiag aE z))
      obtain ⟨hnear, ha_an⟩ := C.holomorphic z (hf_a.1.1 (fun _ ↦ i₁, j₁)) hij
      have hmul : AnalyticAt ℂ (fun w : P.Φ s × Unit → ℂ ↦ VacuumDescent.cmDiag aE w) z := by
        let L : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
          ContinuousLinearMap.pi fun q ↦ Φ q.1 aE • ContinuousLinearMap.proj q
        exact L.analyticAt z
      have hd : DifferentiableAt ℂ (fun w ↦ fn w i₁ j₁) z :=
        ((((C.analytic z i₁ (hJ _)).pow _).mul ha_an).div
          ((C.analytic _ j₁ (hJ _)).comp hmul) (C.nonzero _ _ (hJ _))).differentiableAt
      apply hd.congr_of_eventuallyEq
      have hnear_i := (C.holomorphic z (New.PointFn.isRegularOn_ofSection 0) (hJ z)).1
      filter_upwards [hnear, hnear_i] with w hw hiw
      obtain ⟨-, hjw⟩ := landsIn_inf.mp hw
      exact hG w i₁ j₁ hiw (h_cm a w ▸ landsIn_preimage.mp hjw)
    have hper (l : Unit → P.E s) (hl : l ∈ idealLattice (P.E s) Unit) (z : P.Φ s × Unit → ℂ) :
        G (z + realImage l) = G z := by
      let i₁ := J z
      let j₁ := J (VacuumDescent.cmDiag aE z)
      have hl' : aE • l ∈ idealLattice (P.E s) Unit := by
        intro u
        have hlu : finiteImage l u ∈ Ô (P.E s) := hl u
        have ha_int : algebraMap (P.E s) (𝔸f (P.E s)) aE ∈ Ô (P.E s) := by
          let aO : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) a
          exact algebraMap_mem_Ô.2 aO.isIntegral_coe
        have h1 : finiteImage (aE • l) u = algebraMap (P.E s) (𝔸f (P.E s)) aE * finiteImage l u := by
          ext v; simp [finiteImage, Pi.smul_apply, smul_eq_mul]; ring
        change finiteImage (aE • l) u ∈ Ô (P.E s)
        rw [h1]
        exact (Ô (P.E s)).mul_mem ha_int hlu
      have haz : VacuumDescent.cmDiag aE (z + realImage l) =
          VacuumDescent.cmDiag aE z + realImage (aE • l) := by
        rw [← VacuumDescent.cmDiag_realImage aE l]
        ext q; simp [VacuumDescent.cmDiag, mul_add]
      have hpower := VacuumDescent.ahMultiplier_smul_cmDiag_eq_pow hnorm_aE l z
      have hpt1 : C.point (z + realImage l) = C.point z := by
        simp [VacuumDescent.CubicalFibreModel.SignedCharts.point, C.period l hl]
      have hpt2 : C.point (VacuumDescent.cmDiag aE z + realImage (aE • l)) =
          C.point (VacuumDescent.cmDiag aE z) := by
        simp [VacuumDescent.CubicalFibreModel.SignedCharts.point, C.period (aE • l) hl']
      rw [hG _ i₁ j₁ (hpt1 ▸ hJ z) (by rw [haz, hpt2]; exact hJ _), hG _ i₁ j₁ (hJ _) (hJ _)]
      dsimp only [fn]
      rw [haz, hpt1, C.automorphy l hl _ i₁ (hJ _), C.automorphy _ hl' _ j₁ (hJ _), hpower, mul_pow]
      have hn : VacuumDescent.ahMultiplier l z ≠ 0 :=
        mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
      rw [mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hn)]
    have hmem : G ∈ RealComplexForm.thetaSpace (L := realLattice (P.E s) Unit) 1 0 := by
      refine ⟨hdiff, fun l hl z ↦ ?_⟩
      obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
      simpa using hper γ hγ z
    have hdata : IsAppellHumbert (L := realLattice (P.E s) Unit) 0 1 := by simp [isAppellHumbert_iff]
    refine ⟨G 0, fun z i₁ j₁ hi₁ hj₁ ↦ ?_⟩
    have hconst : G z = G 0 := by simpa using hdata.apply_smul_of_nonpos hmem z (by simp) 1
    exact (div_eq_iff (C.nonzero _ _ hj₁)).mp ((hG _ _ _ hi₁ hj₁).symm.trans hconst)
  obtain ⟨c_a, hc_a⟩ := hpower_basis
  -- Step 3: Pull back `f_a` along the origin disk `D₀` (using `LandsIn (D₀.point ≫ [a]) (M.line.opens i)`).
  let x : (P.Φ s × Unit → ℂ) → (P.Φ s × Unit → ℂ) := fun z q ↦ (r q.1 * s_sc q.1) * z q
  have hx0 : x 0 = 0 := by ext q; simp [x]
  have hx_cont : Continuous x := by dsimp only [x]; fun_prop
  let D₀ := C.originDisk x D
  have ha_i : LandsIn (D₀.point ≫ (a • 𝟙 M.group).left) (M.line.opens i) := by
    apply New.MarkedFrame.landsIn_of_constantCoeff
    rw [← Category.assoc, C.originDisk_constantCoeff_eq_origin x hx0 D, Category.assoc]
    have h0a : M.origin ≫ (a • 𝟙 M.group).left = M.origin := by
      change ((0 : Over.mk (𝟙 _) ⟶ M.group) ≫ (a • 𝟙 M.group)).left = _
      rw [ModuleObj.comp_smul, Category.comp_id, smul_zero]
    rw [h0a, ← C.originDisk_constantCoeff_eq_origin x hx0 D]
    exact hi.comp _
  have hlands_D₀ : LandsIn D₀.point
      (((M.line.pow M_pow).mul (M.line.pull (a • 𝟙 M.group).left).inv).opens (fun _ ↦ i, i)) :=
    landsIn_inf.mpr ⟨(landsIn_iInf D₀.point).2 fun _ ↦ hi, landsIn_preimage.mpr ha_i⟩
  let U : (MvPowerSeries (P.Φ s × Unit) (embValRing (p := p)))ˣ :=
    (hf_a.2 (fun _ ↦ i, i) _ D₀.point hlands_D₀).unit
  have hU_reads : ReadsTaylor ((U : MvPowerSeries _ _).map embValRing.subtype)
      (fun z ↦ f_a (fun _ ↦ i, i) _ (C.point (x z))) :=
    D₀.reads (f_a (fun _ ↦ i, i)) (hf_a.1.1 (fun _ ↦ i, i)) hlands_D₀
  -- Step 4: Identify the complex Taylor series `B(r·z)^M_pow * U(z) = c_a * B(a · r·z)`.
  have hBa : ReadsTaylor ((B.rescale (fun q ↦ r q.1)).rescale (fun q ↦ Φ q.1 aE))
      (fun z ↦ C.basis (VacuumDescent.cmDiag aE (x z)) i) := by
    intro v
    have hsmul : (fun z : ℂ ↦ C.basis (VacuumDescent.cmDiag aE (x (z • v))) i) =
        fun z : ℂ ↦ C.basis (x (z • (fun q ↦ Φ q.1 aE * v q))) i := by
      funext z; congr 1; funext q
      simp only [x, VacuumDescent.cmDiag_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul]
    refine ⟨(hB (fun q ↦ Φ q.1 aE * v q)).1, ?_⟩
    rw [← (hB (fun q ↦ Φ q.1 aE * v q)).2, rescale_rescale]
    rfl
  have h_lhs := (hB.pow M_pow).mul hU_reads
  have h_rhs := (readsTaylor_C (X := P.Φ s × Unit) c_a).mul hBa
  have heq_C :
      (B.rescale (fun q ↦ r q.1)) ^ M_pow * ((U : MvPowerSeries _ _).map embValRing.subtype) =
        MvPowerSeries.C c_a * ((B.rescale (fun q ↦ r q.1)).rescale (fun q ↦ Φ q.1 aE)) := by
    refine h_lhs.eq_of_germ h_rhs ?_
    have hi0 : LandsIn (C.point (x 0)) (M.line.opens i) := D₀.lands_center hi
    have hh (v : (P.Φ s × Unit → ℂ) → (P.Φ s × Unit → ℂ)) (hv : Continuous v)
        (hv0 : LandsIn (C.point (v 0)) (M.line.opens i)) :
        ∀ᶠ z : P.Φ s × Unit → ℂ in 𝓝 0, LandsIn (C.point (v z)) (M.line.opens i) :=
      (hv.tendsto 0).eventually ((C.holomorphic _ (PointFn.isRegularOn_ofSection 0) hv0).1)
    have hdiag_cont : Continuous (fun z : P.Φ s × Unit → ℂ ↦ VacuumDescent.cmDiag aE (x z)) := by
      let L : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
        ContinuousLinearMap.pi fun q ↦ Φ q.1 aE • ContinuousLinearMap.proj q
      exact L.continuous.comp hx_cont
    have hdiag0 : VacuumDescent.cmDiag aE (x 0) = x 0 := by ext q; simp [hx0, VacuumDescent.cmDiag_apply]
    filter_upwards [hh x hx_cont hi0, hh _ hdiag_cont (by rwa [hdiag0])] with z hzi hza
    exact hc_a (x z) i i hzi hza
  -- Step 5: Cancel `c_a` by normalizing at `z = 0`!
  have hB0_ne : constantCoeff B ≠ 0 := by
    have h0 := congrArg (MvPowerSeries.coeff 0) (hB 0).2
    have h1 : coeff 0 (taylorAtZero (fun z : ℂ ↦ C.basis (x (z • 0)) i)) = C.basis (x 0) i := by
      rw [coeff_zero_eq_constantCoeff_apply]
      change PowerSeries.constantCoeff (taylorAtZero (fun z : ℂ ↦ C.basis (x (z • 0)) i)) = _
      simp [taylorAtZero]
    have h2 : coeff 0 (rename (fun _ : P.Φ s × Unit ↦ ()) (rescale (0 : P.Φ s × Unit → ℂ)
        (B.rescale (fun q ↦ r q.1)))) = constantCoeff B := by
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_rename,
        show constantCoeff (rescale (0 : P.Φ s × Unit → ℂ) (B.rescale (fun q ↦ r q.1))) =
          constantCoeff B by
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
            coeff_rescale, Finsupp.prod_zero_index, one_mul, coeff_zero_eq_constantCoeff_apply]]
    rw [h2, h1] at h0
    rw [h0]
    exact C.nonzero (x 0) i (D₀.lands_center hi)
  have hU0_unit : IsUnit (constantCoeff (σ := P.Φ s × Unit) (R := embValRing (p := p)) U.val) :=
    U.isUnit.map (constantCoeff (σ := P.Φ s × Unit) (R := embValRing (p := p)))
  let u0 : (embValRing (p := p))ˣ := hU0_unit.unit
  -- `c_a = (constantCoeff B) ^ (M_pow - 1) * (u0 : ℂ)` via `constantCoeff` of `heq_C`.
  have hconst_eq : constantCoeff B ^ M_pow * ((u0 : embValRing (p := p)) : ℂ) =
      c_a * constantCoeff B := by
    have h1 := congrArg constantCoeff heq_C
    have hcr (F : MvPowerSeries (P.Φ s × Unit) ℂ) (s : P.Φ s × Unit → ℂ) :
        constantCoeff (F.rescale s) = constantCoeff F := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
        coeff_zero_eq_constantCoeff_apply]
    simpa [hcr, u0, constantCoeff_map] using h1
  have hc_a_ne : c_a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hconst_eq
    have hu0_ne : ((u0 : embValRing (p := p)) : ℂ) ≠ 0 := by
      intro h0'
      have : (u0 : embValRing (p := p)) = 0 := Subtype.ext h0'
      exact u0.ne_zero this
    exact (mul_ne_zero (pow_ne_zero _ hB0_ne) hu0_ne) hconst_eq
  -- Define `V_O := (u0⁻¹ : embValRing) * U` (integral in `MvPowerSeries _ embValRing`!) and map to `ℂ_[p]`.
  let V_O : MvPowerSeries (P.Φ s × Unit) (embValRing (p := p)) :=
    MvPowerSeries.C ((u0⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p)) * (U : MvPowerSeries _ _)
  let Q : MvPowerSeries (P.Φ s × Unit) ℂ_[p] := (V_O.map embValRing.subtype).map ιₚ
  have hQ_int : WildThetaDisc.IntegralCoeffs Q := by
    intro d
    dsimp only [Q]
    rw [coeff_map, coeff_map]
    exact (V_O.coeff d).property
  -- Algebra on `MvPowerSeries _ ℂ`:
  -- `B_norm(a·r·z) = (V_O.map subtype) * B_norm(r·z) ^ M_pow`!
  have heq_norm_C :
      ((B_norm.rescale (fun q ↦ r q.1)).rescale (fun q ↦ Φ q.1 aE)) =
        (V_O.map embValRing.subtype) * (B_norm.rescale (fun q ↦ r q.1)) ^ M_pow := by
    have hBn_res : B_norm.rescale (fun q ↦ r q.1) =
        MvPowerSeries.C (constantCoeff B)⁻¹ * (B.rescale (fun q ↦ r q.1)) := by
      dsimp only [B_norm]
      rw [MvPowerSeries.smul_eq_C_mul, map_mul, rescale_eq_subst, subst_C]
    have hBn_res_a : (B_norm.rescale (fun q ↦ r q.1)).rescale (fun q ↦ Φ q.1 aE) =
        MvPowerSeries.C (constantCoeff B)⁻¹ * ((B.rescale (fun q ↦ r q.1)).rescale (fun q ↦ Φ q.1 aE)) := by
      rw [hBn_res, map_mul, rescale_eq_subst, subst_C]
    have hcaB_unit : IsUnit (MvPowerSeries.C (σ := P.Φ s × Unit) (c_a * constantCoeff B)) :=
      isUnit_iff_constantCoeff.mpr (by simpa using mul_ne_zero hc_a_ne hB0_ne)
    apply hcaB_unit.mul_left_cancel
    have hu0_mul : (((u0 : embValRing (p := p)) : ℂ) * (((u0⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p)) : ℂ)) = 1 := by
      have h1 : (u0 : embValRing (p := p)) * ((u0⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p)) = 1 :=
        u0.mul_inv
      exact congrArg ((↑) : embValRing (p := p) → ℂ) h1
    have hcoef_one :
        (c_a * constantCoeff B) * (((u0⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p)) : ℂ) *
          (constantCoeff B)⁻¹ ^ M_pow = 1 := by
      rw [← hconst_eq]
      calc constantCoeff B ^ M_pow * ((u0 : embValRing (p := p)) : ℂ) *
            (((u0⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p)) : ℂ) *
            (constantCoeff B)⁻¹ ^ M_pow
          = (constantCoeff B ^ M_pow * (constantCoeff B)⁻¹ ^ M_pow) *
            (((u0 : embValRing (p := p)) : ℂ) *
              (((u0⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p)) : ℂ)) := by ring
        _ = 1 * 1 := by rw [← mul_pow, mul_inv_cancel₀ hB0_ne, one_pow, hu0_mul]
        _ = 1 := mul_one 1
    rw [hBn_res_a, hBn_res, mul_pow, ← map_pow]
    dsimp only [V_O]
    rw [map_mul (MvPowerSeries.map embValRing.subtype), MvPowerSeries.map_C]
    calc MvPowerSeries.C (c_a * constantCoeff B) *
          (MvPowerSeries.C (constantCoeff B)⁻¹ *
            ((B.rescale (fun q ↦ r q.1)).rescale (fun q ↦ Φ q.1 aE)))
        = MvPowerSeries.C (c_a * (constantCoeff B * (constantCoeff B)⁻¹)) *
            ((B.rescale (fun q ↦ r q.1)).rescale (fun q ↦ Φ q.1 aE)) := by
          rw [← mul_assoc, ← map_mul, mul_assoc]
      _ = MvPowerSeries.C c_a * ((B.rescale (fun q ↦ r q.1)).rescale (fun q ↦ Φ q.1 aE)) := by
          rw [mul_inv_cancel₀ hB0_ne, mul_one]
      _ = (B.rescale (fun q ↦ r q.1)) ^ M_pow * ((U : MvPowerSeries _ _).map embValRing.subtype) :=
          heq_C.symm
      _ = MvPowerSeries.C 1 *
            ((U : MvPowerSeries _ _).map embValRing.subtype * (B.rescale (fun q ↦ r q.1)) ^ M_pow) := by
          rw [map_one, one_mul, mul_comm]
      _ = MvPowerSeries.C ((c_a * constantCoeff B) *
            (((u0⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p)) : ℂ) *
            (constantCoeff B)⁻¹ ^ M_pow) *
            ((U : MvPowerSeries _ _).map embValRing.subtype * (B.rescale (fun q ↦ r q.1)) ^ M_pow) := by
          rw [hcoef_one]
      _ = MvPowerSeries.C (c_a * constantCoeff B) *
            (MvPowerSeries.C (((u0⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p)) : ℂ) *
              ((U : MvPowerSeries _ _).map embValRing.subtype) *
              (MvPowerSeries.C ((constantCoeff B)⁻¹ ^ M_pow) * (B.rescale (fun q ↦ r q.1)) ^ M_pow)) := by
          simp only [map_mul]
          ac_rfl
  refine ⟨Q, hQ_int, ?_⟩
  have hmap := congrArg (MvPowerSeries.map ιₚ) heq_norm_C
  rw [map_rescale, map_rescale, map_mul, map_pow, map_rescale] at hmap
  exact hmap

/-! ## Split-Wild Satisfiability: Elimination of the `not_hasSplitWildEndpointLine_of_ordinary_coord`
Obstruction at Non-Ordinary Readings from One Initial Cartier Origin Disk -/

/-- **Automatic unit norm of `C.basis 0 i` from rigidification on any origin disk:**
if an origin `IntegralMarkedDisk p` centered at `0` lands in `M.line.opens i`, then
`integralBase σ p` lands in `(M.line.pull M.origin).opens i` and `M.rigidified` forces
`‖ιₚ (C.basis 0 i)‖ = 1`. -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.norm_basis_zero_of_originDisk
    {K E X : Type} [Field K] [Field E] [CMType E] [WeilData E] [Fintype X]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M E)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (x : (X → ℂ) → (InfinitePlace E × Unit → ℂ)) (hx0 : x 0 = 0)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z ↦
      (C.integralChartPoint (p := p) (x z)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk x D).point (M.line.opens i)) :
    ‖ιₚ (C.basis 0 i)‖ = 1 := by
  have hi_int : LandsIn (integralBase σ p) ((M.line.pull M.origin).opens i) := by
    change LandsIn (integralBase σ p) (M.origin ⁻¹ᵁ M.line.opens i)
    rw [landsIn_preimage]
    have h1 := hi.comp (specMap (constantCoeff (σ := X) (R := embValRing (p := p))))
    rwa [C.originDisk_constantCoeff_eq_origin x hx0 D] at h1
  have hi_cx : LandsIn (complexBase σ) ((M.line.pull M.origin).opens i) := by
    have hgen : specMap (embValRing (p := p)).subtype ≫ integralBase σ p = complexBase σ :=
      (Spec.map_comp _ _).symm
    exact hgen ▸ hi_int.comp _
  have hr := M.rigidified.1.1 i (CommRingCat.ofHom (embValRing (p := p)).subtype) (integralBase σ p) hi_int
  change M.rigidification i _ (specMap (embValRing (p := p)).subtype ≫ integralBase σ p) =
    ((M.rigidification i _ (integralBase σ p) : embValRing (p := p)) : ℂ) at hr
  have hgen : specMap (embValRing (p := p)).subtype ≫ integralBase σ p = complexBase σ :=
    (Spec.map_comp _ _).symm
  rw [hgen] at hr
  have hunit_rig : ‖ιₚ ((M.rigidification i _ (integralBase σ p) : embValRing (p := p)) : ℂ)‖ = 1 := by
    let f : embValRing (p := p) →+* valRingCp p :=
      (ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun z ↦ z.property
    exact isUnit_integer_iff_norm_eq_one.1 ((M.rigidified.2 i _ _ hi_int).map f)
  have hrig := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) (C.rigidified i hi_cx)
  simpa only [hr, map_mul, norm_mul, hunit_rig, mul_one, map_one, norm_one] using hrig

/-- **Automatic unit norm of `constantCoeff B` from `ReadsTaylor` on an origin disk:**
combines `norm_basis_zero_of_originDisk` with `ReadsTaylor` at `v = 0`. -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.norm_constantCoeff_of_originDisk
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (s_sc r : P.Φ s → ℂ)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * s_sc q.1) * z q)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * s_sc q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * s_sc q.1) * z q) i)) :
    ‖ιₚ (constantCoeff B)‖ = 1 := by
  let x : (P.Φ s × Unit → ℂ) → (P.Φ s × Unit → ℂ) := fun z q ↦ (r q.1 * s_sc q.1) * z q
  have hx0 : x 0 = 0 := by ext q; simp [x]
  have h0 := congrArg (MvPowerSeries.coeff 0) (hB 0).2
  have h1 : coeff 0 (taylorAtZero (fun z : ℂ ↦ C.basis (x (z • 0)) i)) = C.basis 0 i := by
    rw [coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.constantCoeff (taylorAtZero (fun z : ℂ ↦ C.basis (x (z • 0)) i)) = _
    simp [taylorAtZero, hx0]
  have h2 : coeff 0 (rename (fun _ : P.Φ s × Unit ↦ ()) (rescale (0 : P.Φ s × Unit → ℂ)
      (B.rescale (fun q ↦ r q.1)))) = constantCoeff B := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_rename,
      ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_rescale, Finsupp.prod_zero_index, one_mul, coeff_zero_eq_constantCoeff_apply]
  rw [h2, h1] at h0
  rw [h0]
  exact C.norm_basis_zero_of_originDisk x hx0 D hi

/-- A pure real-place face of the occupied Cartier basis is integral at the supplied
disk. The CM similitude acts on each direction in the face, including at a dyadic prime. -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.pure_face_integral_of_originDisk
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [instF : ModuleObj (𝓞 P.F) M.group]
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (hp_q1 : p ∣ P.q₁ s)
    (h_cm : ∀ (a : 𝓞 P.F) (z : P.Φ s × Unit → ℂ),
      C.point z ≫ (a • 𝟙 M.group).left =
        C.point (VacuumDescent.cmDiag (algebraMap P.F (P.E s) (a : P.F)) z))
    (hclass : ∀ (a : 𝓞 P.F) (M_pow : ℕ), (a : P.F) * star (a : P.F) = (M_pow : P.F) →
      M.line.picClass.atPoint (a • 𝟙 M.group) = M_pow • M.line.picClass)
    (scale r : P.Φ s → ℂ)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * scale q.1) * z q)).left))
    {i : M.chart}
    (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * scale q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * scale q.1) * z q) i))
    (v : InfinitePlace k) (S : Finset (P.Φ s)) (hv : ∀ i ∈ S, P.placeRow s i = v) :
    let F := ((rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun i ↦ ιₚ (r i))
    WildThetaDisc.IntegralCoeffs (WildThetaDisc.face S F) := by
  classical
  intro F
  have hB0 := C.norm_constantCoeff_of_originDisk scale r B D hi hB
  have hne : constantCoeff B ≠ 0 := by
    intro h
    simp [h] at hB0
  have hF : constantCoeff (WildThetaDisc.face S F) = 1 := by
    unfold WildThetaDisc.face
    dsimp only [F]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_rescale, Finsupp.prod_zero_index, one_mul, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_map, constantCoeff_rename, ← coeff_zero_eq_constantCoeff_apply, coeff_smul,
      coeff_zero_eq_constantCoeff_apply, inv_mul_cancel₀ hne, map_one]
  obtain ⟨a, m, hnorm, hm, ha⟩ := P.exists_block_normSimilitude hp_q1 v
  obtain ⟨Q, hQ, hEq⟩ := C.normSimilitude_basis_on_originDisk h_cm a m hnorm
    (hclass a m hnorm) scale r B D hi hB
  let b : P.Φ s → ℂ_[p] := fun τ ↦ if τ ∈ S then ιₚ (Φ τ (algebraMap P.F (P.E s) (a : P.F))) else 1
  let Qface := WildThetaDisc.face S (rename (Prod.fst : P.Φ s × Unit → P.Φ s) Q)
  have hren_res (G : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) (u : P.Φ s → ℂ_[p]) :
      (G.rescale (fun q ↦ u q.1)).rename Prod.fst = (G.rename Prod.fst).rescale u :=
    ERH.rename_rescale (Equiv.prodPUnit _) (fun q ↦ u q.1) G
  refine WildThetaDisc.integral_of_normSimilitude_power_eq hF (Q := Qface) ?_ hm (a := b) ?_ ?_
  · apply WildThetaDisc.integralCoeffs_rescale
    · obtain ⟨q, hq⟩ := WildThetaDisc.integralCoeffs_iff_mem_range.mp hQ
      exact WildThetaDisc.integralCoeffs_iff_mem_range.mpr ⟨q.rename Prod.fst, by rw [← hq, rename_map]⟩
    · intro τ
      split_ifs <;> simp
  · intro τ
    by_cases h : τ ∈ S
    · simpa [b, h] using ha τ (hv τ h)
    · simp [b, h]
  · have eq := congrArg (fun G ↦ WildThetaDisc.face S (rename (Prod.fst : P.Φ s × Unit → P.Φ s) G)) hEq
    change WildThetaDisc.face S (rename Prod.fst _) = WildThetaDisc.face S (rename Prod.fst _) at eq
    rw [hren_res _ (fun τ ↦ ιₚ (Φ τ (algebraMap P.F (P.E s) (a : P.F)))),
      hren_res _ (fun τ ↦ ιₚ (r τ)), map_mul, map_pow, hren_res _ (fun τ ↦ ιₚ (r τ))] at eq
    have hf : ((((constantCoeff B)⁻¹ • B).map ιₚ).rename Prod.fst).rescale (fun τ ↦ ιₚ (r τ)) = F := by
      dsimp only [F]
      rw [rename_map]
    rw [hf] at eq
    have hleft : (WildThetaDisc.face S F).rescale b =
        WildThetaDisc.face S (F.rescale (fun τ ↦ ιₚ (Φ τ (algebraMap P.F (P.E s) (a : P.F))))) := by
      ext d
      dsimp only [WildThetaDisc.face, b]
      simp only [coeff_rescale, ← mul_assoc]
      congr 1
      rw [← Finsupp.prod_mul, ← Finsupp.prod_mul]
      refine Finsupp.prod_congr fun τ hτ ↦ ?_
      by_cases h : τ ∈ S <;> simp [h, zero_pow (Finsupp.mem_support_iff.mp hτ)]
    rw [hleft]
    exact eq.trans (by dsimp only [Qface, WildThetaDisc.face]; rw [map_mul, map_pow])

/-- The corresponding normalized model series has integral pure blocks at the
partner radius whenever the occupied basis reads that model series. -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.pure_block_integral_of_originDisk
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [ModuleObj (𝓞 P.F) M.group]
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (T : ThetaModel P s)
    (hp_q1 : p ∣ P.q₁ s)
    (h_cm : ∀ (a : 𝓞 P.F) (z : P.Φ s × Unit → ℂ),
      C.point z ≫ (a • 𝟙 M.group).left =
        C.point (VacuumDescent.cmDiag (algebraMap P.F (P.E s) (a : P.F)) z))
    (hclass : ∀ (a : 𝓞 P.F) (M_pow : ℕ), (a : P.F) * star (a : P.F) = (M_pow : P.F) →
      M.line.picClass.atPoint (a • 𝟙 M.group) = M_pow • M.line.picClass)
    (r : P.Φ s → ℂ)
    (hr_norm : ∀ τ : P.Φ s, ‖ιₚ (r τ)‖ = ‖(P.exists_splitWildPartnerScale s p τ).choose‖)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * T.s_upper q.1) * z q)).left))
    {i : M.chart}
    (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * T.s_upper q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * T.s_upper q.1) * z q) i))
    (hB_eq : rename (fun τ : P.Φ s ↦ (τ, ()))
        ((((MvPowerSeries.constantCoeff T.U)⁻¹ • T.U).map (ιₚ.comp T.K.val.toRingHom))) =
      ((MvPowerSeries.constantCoeff B)⁻¹ • B).map ιₚ)
    (ς : InfinitePlace k) (Bς : Finset (P.Φ s)) (hBς : ∀ τ, τ ∈ Bς ↔ P.placeRow s τ = ς) :
    WildThetaDisc.IntegralCoeffs (WildThetaDisc.face Bς (T.splitWildInitUnit p)) := by
  have h := C.pure_face_integral_of_originDisk hp_q1 h_cm hclass T.s_upper r B D hi hB ς Bς
    (fun τ hτ ↦ (hBς τ).1 hτ)
  have read := congrArg (rename (Prod.fst : P.Φ s × Unit → P.Φ s)) hB_eq
  rw [rename_rename] at read
  change rename id _ = _ at read
  rw [rename_id_apply, rename_map] at read
  dsimp only at h
  rw [← read] at h
  intro d
  specialize h d
  simpa only [WildThetaDisc.face, ThetaModel.splitWildInitUnit, coeff_rescale, norm_mul,
    Finsupp.prod, norm_prod, norm_pow, hr_norm] using h

/-- **Elimination of the `SplitWildCMCartier.norm_le_of_expSubst_integral_rescale`
obstruction at ALL readings (including non-ordinary ramified readings and `p = 2`) on any
initial Cartier origin disk (`#1908 08:08Z`, `lead-c 08:55Z`):**
given ONE signed cubical fibre model `C` with a primitive section `(S, hS, hunit)` and ONE
initial origin `IntegralMarkedDisk p` `D` at radii `r` matching `‖ιₚ (r τ)‖ = p ^ (-(1/(p-1) - gain τ))`
— with **ZERO** integrality of `T.U` or `B`, and **ZERO** `hBθ` — the basis `B` cancels identically
in the ratio `Q = F₁ * F₀n⁻¹` of any two `p`-integral translates, forcing `Q` (and hence
`h(Q - Q(0))`) to be integral on `r`, and therefore proving
**`‖c (τ₀, ())‖ ≤ p ^ (-gain τ₀)` for EVERY admissible `(x₀, x₁, h, c)` and EVERY mark `τ₀`**! -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.norm_coord_le_of_originDisk_of_gain
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (T : ThetaModel P s)
    (gain : P.Φ s → ℝ)
    (r : P.Φ s → ℂ)
    (hr_norm : ∀ τ : P.Φ s, ‖ιₚ (r τ)‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - gain τ)))
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * T.s_upper q.1) * z q)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * T.s_upper q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * T.s_upper q.1) * z q) i))
    (x₀ x₁ : 𝔸f (P.E s))
    (hx₀ : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → Valued.v (evalAt w x₀) ≤ 1)
    (hx₁ : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → Valued.v (evalAt w x₁) ≤ 1)
    (hunit₀ : ‖constantCoeff (((stdSpace (P.E s) Unit).jetSeriesPi T.s_upper
      ((stdSpace (P.E s) Unit).ϱ (finVec fun _ : Unit ↦ x₀) (T.a • (stdSpace (P.E s) Unit).vacElem))).map ιₚ)‖ = 1)
    (h : PowerSeries (valRingCp p)) (c : P.Φ s × Unit → ℂ_[p])
    (hcoord :
      let V := stdSpace (P.E s) Unit
      let F₀ := (V.jetSeriesPi T.s_upper (V.ϱ (finVec fun _ : Unit ↦ x₀) (T.a • V.vacElem))).map ιₚ
      let F₁ := (V.jetSeriesPi T.s_upper (V.ϱ (finVec fun _ : Unit ↦ x₁) (T.a • V.vacElem))).map ιₚ
      let F₀n := (constantCoeff F₀)⁻¹ • F₀
      let Q := F₁ * F₀n.invOfUnit 1
      let R := Q - MvPowerSeries.C (constantCoeff Q)
      (h.map (valRingCp p).subtype).subst R =
        New.expSubst (∑ j : P.Φ s × Unit, c j • (MvPowerSeries.X j : MvPowerSeries (P.Φ s × Unit) ℂ_[p])) - 1)
    (τ₀ : P.Φ s) :
    ‖c (τ₀, ())‖ ≤ (p : ℝ) ^ (-gain τ₀) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hr_ne (τ : P.Φ s) : r τ ≠ 0 := by
    intro h0
    have h1 := hr_norm τ
    rw [h0, map_zero, norm_zero] at h1
    exact (Real.rpow_pos_of_pos hp0 _).ne' h1.symm
  let W := stdSpace (P.E s) Unit
  let t : P.Φ s × Unit → ℂ_[p] := fun q ↦ ιₚ (r q.1)
  have hcleared := C.clearedTorsionFactors T T.s_upper r hr_ne S hS hunit B D hi hB
  -- For any `p`-integral finite adele `x`, `J_x = B.map ιₚ * A_x` with `A_x.rescale t ∈ seriesToCp.range`.
  have hfac (x : 𝔸f (P.E s))
      (hx : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → Valued.v (evalAt w x) ≤ 1) :
      ∃ A : MvPowerSeries (P.Φ s × Unit) ℂ_[p],
        A.rescale t ∈ seriesToCp.range ∧
        (W.jetSeriesPi T.s_upper (W.ϱ (finVec fun _ : Unit ↦ x) (T.a • W.vacElem))).map ιₚ =
          B.map ιₚ * A := by
    have hx_i : (fun _ : Unit ↦ x) ∈
        Parameters.integralAfter (1 : 𝓞 (P.E s))
          (fun w : FinPlace (P.E s) ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal) :=
      fun _ w hw ↦ by simpa using hx w hw
    obtain ⟨γ, m, h_rho, hm_cop, h_clear⟩ :=
      Parameters.exists_rho_finiteImage_eq_and_coprime_mul_mem
        (W.finitePart.smul_mem T.a W.vacElem_mem_finitePart) hx_i
    have hγ_lat : finiteImage (fun _ : Unit ↦ m • γ ()) ∈ stdLattice (P.E s) Unit := by
      intro ⟨⟩; simpa [nsmul_eq_mul, finiteImage, one_mul] using h_clear ()
    obtain ⟨H₁, hH₁_mem, hH₁_eq⟩ := hcleared (fun _ : Unit ↦ γ ()) m hm_cop hγ_lat
    obtain ⟨V, hV_int, hB_eq⟩ := C.power_basis_unit_on_disk S hS T.s_upper r hr_ne B D hi hB m
    have hm_norm : ‖(m : ℂ_[p])‖ = 1 := hm_cop.norm_natCast_eq_one ℂ_[p]
    have hm_ne : (m : ℂ_[p]) ≠ 0 := norm_pos_iff.1 (by rw [hm_norm]; exact zero_lt_one)
    have hm_inv_norm : ‖(m : ℂ_[p])⁻¹‖ = 1 := by rw [norm_inv, hm_norm, inv_one]
    have hJ_m :
        (W.jetSeriesPi (fun τ ↦ (m : ℂ) * T.s_upper τ)
            (W.ϱ (finVec (finiteImage (fun _ : Unit ↦ γ ()))) (T.a • W.vacElem))).map ιₚ =
          ((W.jetSeriesPi T.s_upper
            (W.ϱ (finVec fun _ : Unit ↦ x) (T.a • W.vacElem))).map ιₚ).rescale
              (fun _ ↦ (m : ℂ_[p])) := by
      have hfin : finiteImage (fun _ : Unit ↦ γ ()) = finiteImage γ := funext fun ⟨⟩ ↦ rfl
      rw [hfin, h_rho, W.jetSeriesPi_mul_eq_rescale (fun _ ↦ (m : ℂ)) T.s_upper, map_rescale]
      have hcomp : (ιₚ ∘ fun _ : P.Φ s × Unit ↦ (m : ℂ)) = fun _ ↦ (m : ℂ_[p]) :=
        funext fun _ ↦ by simp
      rw [hcomp]
    have h1_res : (fun z : P.Φ s × Unit ↦ (1 : P.Φ s → ℂ_[p]) z.1) = 1 := rfl
    dsimp only at hH₁_eq
    rw [h1_res, rescale_one, RingHom.id_apply, hJ_m, hB_eq, mul_assoc] at hH₁_eq
    have h_unscaled := congrArg (rescale (fun _ : P.Φ s × Unit ↦ (m : ℂ_[p])⁻¹)) hH₁_eq
    have hminv : (fun _ : P.Φ s × Unit ↦ (m : ℂ_[p])) * (fun _ ↦ (m : ℂ_[p])⁻¹) = 1 :=
      funext fun _ ↦ mul_inv_cancel₀ hm_ne
    simp only [map_mul, rescale_rescale, hminv, rescale_one, RingHom.id_apply] at h_unscaled
    refine ⟨V.rescale (fun _ ↦ (m : ℂ_[p])⁻¹) * H₁.rescale (fun _ ↦ (m : ℂ_[p])⁻¹), ?_, h_unscaled⟩
    rw [map_mul]
    have hV_mem : (V.rescale (fun _ ↦ (m : ℂ_[p])⁻¹)).rescale t ∈ seriesToCp.range := by
      rw [rescale_rescale, mul_comm, ← rescale_rescale]
      refine New.Raynaud.mem_range_seriesToCp_iff.2 fun d ↦ ?_
      rw [coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
      have hp_le : ∏ q ∈ d.support, ‖((m : ℂ_[p])⁻¹) ^ d q‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun q _ ↦ by
          rw [norm_pow, hm_inv_norm, one_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp_le).trans (hV_int d)
    have hH₁_mem' : (H₁.rescale (fun _ ↦ (m : ℂ_[p])⁻¹)).rescale t ∈ seriesToCp.range := by
      rw [rescale_rescale, mul_comm, ← rescale_rescale]
      obtain ⟨L, hL⟩ := hH₁_mem
      refine New.Raynaud.mem_range_seriesToCp_iff.2 fun d ↦ ?_
      rw [coeff_rescale, norm_mul, Finsupp.prod, norm_prod, ← hL, coeff_map]
      have hp_le : ∏ q ∈ d.support, ‖((m : ℂ_[p])⁻¹) ^ d q‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun q _ ↦ by
          rw [norm_pow, hm_inv_norm, one_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp_le).trans (coeff d L).property
    exact seriesToCp.range.mul_mem hV_mem hH₁_mem'
  obtain ⟨A₀, hA₀_mem, hF₀_eq⟩ := hfac x₀ hx₀
  obtain ⟨A₁, hA₁_mem, hF₁_eq⟩ := hfac x₁ hx₁
  let F₀ := (W.jetSeriesPi T.s_upper (W.ϱ (finVec fun _ : Unit ↦ x₀) (T.a • W.vacElem))).map ιₚ
  let F₁ := (W.jetSeriesPi T.s_upper (W.ϱ (finVec fun _ : Unit ↦ x₁) (T.a • W.vacElem))).map ιₚ
  have hB0_norm : ‖constantCoeff (B.map ιₚ)‖ = 1 := by
    rw [constantCoeff_map]
    exact C.norm_constantCoeff_of_originDisk T.s_upper r B D hi hB
  have hB0_ne : constantCoeff (B.map ιₚ) ≠ 0 :=
    norm_pos_iff.1 (by rw [hB0_norm]; exact zero_lt_one)
  have hc₀_ne : constantCoeff F₀ ≠ 0 := norm_pos_iff.1 (by rw [hunit₀]; exact zero_lt_one)
  have hA₀_norm : ‖constantCoeff A₀‖ = 1 := by
    have hmul0 := congrArg (fun f : MvPowerSeries (P.Φ s × Unit) ℂ_[p] ↦ ‖constantCoeff f‖) hF₀_eq
    change ‖constantCoeff F₀‖ = ‖constantCoeff (B.map ιₚ * A₀)‖ at hmul0
    rw [hunit₀, map_mul, norm_mul, hB0_norm, one_mul] at hmul0
    exact hmul0.symm
  have hA₀_ne : constantCoeff A₀ ≠ 0 := norm_pos_iff.1 (by rw [hA₀_norm]; exact zero_lt_one)
  let F₀n := (constantCoeff F₀)⁻¹ • F₀
  let A₀n := (constantCoeff A₀)⁻¹ • A₀
  have hF₀n_one : constantCoeff F₀n = 1 := by
    dsimp only [F₀n]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply,
      inv_mul_cancel₀ hc₀_ne]
  have hA₀n_one : constantCoeff A₀n = 1 := by
    dsimp only [A₀n]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply,
      inv_mul_cancel₀ hA₀_ne]
  have hc₀_eq : constantCoeff F₀ = constantCoeff (B.map ιₚ) * constantCoeff A₀ := by
    have h0 := congrArg constantCoeff hF₀_eq
    simpa [F₀, map_mul] using h0
  -- Exact cancellation of `B.map ιₚ` in `Q = F₁ * F₀n.invOfUnit 1 = constantCoeff (B.map ιₚ) • (A₁ * A₀n.invOfUnit 1)`.
  have hQ_eq : F₁ * F₀n.invOfUnit 1 = constantCoeff (B.map ιₚ) • (A₁ * A₀n.invOfUnit 1) := by
    have hF₀n_unit : IsUnit F₀n := isUnit_iff_constantCoeff.2 (hF₀n_one ▸ isUnit_one)
    apply hF₀n_unit.mul_right_cancel
    rw [mul_assoc, mul_comm (F₀n.invOfUnit 1) F₀n, mul_invOfUnit F₀n 1 hF₀n_one, mul_one]
    have hF₀n_fac : F₀n = ((constantCoeff (B.map ιₚ))⁻¹ • B.map ιₚ) * A₀n := by
      dsimp only [F₀n, A₀n, F₀]
      rw [hc₀_eq, mul_inv, hF₀_eq]
      ext d; simp only [coeff_smul, coeff_mul, Finset.mul_sum]; congr 1; ext pq; ring
    dsimp only [F₁]
    rw [hF₁_eq, hF₀n_fac]
    have hB_scale : constantCoeff (B.map ιₚ) • ((constantCoeff (B.map ιₚ))⁻¹ • B.map ιₚ) = B.map ιₚ := by
      rw [smul_smul, mul_inv_cancel₀ hB0_ne, one_smul]
    calc B.map ιₚ * A₁
        = B.map ιₚ * (A₁ * (A₀n.invOfUnit 1 * A₀n)) := by
            rw [mul_comm (A₀n.invOfUnit 1) A₀n, mul_invOfUnit A₀n 1 hA₀n_one, mul_one]
      _ = (constantCoeff (B.map ιₚ) • ((constantCoeff (B.map ιₚ))⁻¹ • B.map ιₚ)) *
            (A₁ * (A₀n.invOfUnit 1 * A₀n)) := by rw [hB_scale]
      _ = constantCoeff (B.map ιₚ) • (A₁ * A₀n.invOfUnit 1) *
            (((constantCoeff (B.map ιₚ))⁻¹ • B.map ιₚ) * A₀n) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hB0_ne,
            inv_mul_cancel₀ hB0_ne, one_smul]
          ring
  -- Deduce `Q.rescale t ∈ seriesToCp.range` directly from `hA₀_mem`, `hA₁_mem`, and `hB0_norm`.
  obtain ⟨U₀, hU₀⟩ := hA₀_mem
  obtain ⟨U₁, hU₁⟩ := hA₁_mem
  have hA₀_inv_norm : ‖(constantCoeff A₀)⁻¹‖ = 1 := by rw [norm_inv, hA₀_norm, inv_one]
  let u₀_inv : valRingCp p := ⟨(constantCoeff A₀)⁻¹, hA₀_inv_norm.le⟩
  let U₀n : MvPowerSeries (P.Φ s × Unit) (valRingCp p) := u₀_inv • U₀
  have hU₀n : seriesToCp U₀n = A₀n.rescale t := by
    ext d
    change ((u₀_inv * coeff d U₀ : valRingCp p) : ℂ_[p]) = _
    rw [Subring.coe_mul]
    have hcoeff := congrArg (coeff d) hU₀
    change ((coeff d U₀ : valRingCp p) : ℂ_[p]) = coeff d (A₀.rescale t) at hcoeff
    rw [hcoeff]
    simp [A₀n, u₀_inv, coeff_rescale, mul_left_comm]
  have hU₀n_one : constantCoeff U₀n = 1 := by
    apply Subtype.ext
    have h0 := congrArg constantCoeff hU₀n
    rw [Raynaud.constantCoeff_rescale_mv, hA₀n_one] at h0
    exact h0
  have hinv_mem : (A₀n.invOfUnit 1).rescale t ∈ seriesToCp.range := by
    refine ⟨U₀n.invOfUnit 1, ?_⟩
    have hmul1 := congrArg (rescale t) (mul_invOfUnit A₀n 1 hA₀n_one)
    have hmul2 := congrArg seriesToCp (mul_invOfUnit U₀n 1 hU₀n_one)
    rw [map_mul, map_one] at hmul1 hmul2
    rw [hU₀n] at hmul2
    have hA₀nt_unit : IsUnit (A₀n.rescale t) :=
      isUnit_iff_constantCoeff.2 ((Raynaud.constantCoeff_rescale_mv t A₀n).symm ▸ hA₀n_one ▸ isUnit_one)
    exact hA₀nt_unit.mul_left_cancel (hmul2.trans hmul1.symm)
  let Q := F₁ * F₀n.invOfUnit 1
  have hQ_mem : Q.rescale t ∈ seriesToCp.range := by
    change (F₁ * F₀n.invOfUnit 1).rescale t ∈ seriesToCp.range
    rw [hQ_eq]
    have hB_int : constantCoeff (B.map ιₚ) ∈ valRingCp p := hB0_norm.le
    obtain ⟨UA, hUA⟩ := seriesToCp.range.mul_mem ⟨U₁, hU₁⟩ hinv_mem
    rw [← map_mul] at hUA
    refine ⟨(⟨constantCoeff (B.map ιₚ), hB_int⟩ : valRingCp p) • UA, ?_⟩
    ext d
    change ((⟨constantCoeff (B.map ιₚ), hB_int⟩ * coeff d UA : valRingCp p) : ℂ_[p]) = _
    rw [Subring.coe_mul]
    have hcoeff := congrArg (coeff d) hUA
    change ((coeff d UA : valRingCp p) : ℂ_[p]) = coeff d ((A₁ * A₀n.invOfUnit 1).rescale t) at hcoeff
    rw [hcoeff, coeff_rescale, coeff_rescale, coeff_smul]
    simp [mul_left_comm]
  obtain ⟨UQ, hUQ⟩ := hQ_mem
  let R := Q - MvPowerSeries.C (constantCoeff Q)
  have hR_mem : R.rescale t = seriesToCp (UQ - MvPowerSeries.C (constantCoeff UQ)) := by
    have h0 : constantCoeff Q = ((constantCoeff UQ : valRingCp p) : ℂ_[p]) := by
      have hc := congrArg constantCoeff hUQ
      rw [Raynaud.constantCoeff_rescale_mv] at hc
      simpa [seriesToCp] using hc.symm
    change (Q - MvPowerSeries.C (constantCoeff Q)).rescale t = _
    rw [map_sub, ← hUQ, map_sub, show (MvPowerSeries.C (constantCoeff Q)).rescale t =
        MvPowerSeries.C (constantCoeff Q) by rw [rescale_eq_subst, subst_C], h0]
    simp [seriesToCp]
  have hR0 : constantCoeff R = 0 := by simp only [R, map_sub, constantCoeff_C, sub_self]
  have hUQ0 : constantCoeff (UQ - MvPowerSeries.C (constantCoeff UQ)) = 0 := by
    simp only [map_sub, constantCoeff_C, sub_self]
  have hexp_int : WildThetaDisc.IntegralCoeffs
      ((New.expSubst (∑ j : P.Φ s × Unit, c j • (MvPowerSeries.X j : MvPowerSeries (P.Φ s × Unit) ℂ_[p])) - 1).rescale t) := by
    rw [← hcoord]
    have hsubst_res : ((h.map (valRingCp p).subtype).subst R).rescale t =
        (h.map (valRingCp p).subtype).subst (R.rescale t) := by
      rw [rescale_eq_subst, PowerSeries.subst, PowerSeries.subst,
        MvPowerSeries.subst_comp_subst_apply
          (PowerSeries.HasSubst.of_constantCoeff_zero hR0).const (HasSubst.smul_X t)]
      congr 1
      funext _
      rw [rescale_eq_subst]
    rw [hsubst_res, hR_mem]
    apply New.Raynaud.mem_range_seriesToCp_iff.1
    refine ⟨h.subst (UQ - MvPowerSeries.C (constantCoeff UQ)), ?_⟩
    change (h.subst (UQ - MvPowerSeries.C (constantCoeff UQ))).map (valRingCp p).subtype = _
    rw [PowerSeries.subst, PowerSeries.subst,
      MvPowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero hUQ0).const]
    rfl
  exact norm_le_of_expSubst_integral_rescale (i := (τ₀, ())) (g := gain τ₀) (hr_norm τ₀) hexp_int

/-- **Exact specialization to `P.splitWildPartnerGain s p` (`lead-c 08:55Z` split-wild satisfiability):**
on ANY signed cubical fibre model `C` carrying an initial Cartier origin disk `D` at the
reading-dependent radii `P.splitWildPartnerGain s p` (without assuming integrality of `T.U` / `B`),
the strict inequality `p ^ (-splitWildPartnerGain s p τ₀) < ‖c (τ₀, ())‖` FAILS for ALL admissible
`(x₀, x₁, h, c)` and ALL marks `τ₀` (including every non-ordinary ramified reading and `p = 2`)! -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.not_exists_ordinary_coord_of_originDisk
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (T : ThetaModel P s)
    (r : P.Φ s → ℂ)
    (hr_norm : ∀ τ : P.Φ s,
      ‖ιₚ (r τ)‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildPartnerGain s p τ : ℝ))))
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * T.s_upper q.1) * z q)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * T.s_upper q.1) * z q) D).point (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * T.s_upper q.1) * z q) i)) :
    ¬ ∃ (τ₀ : P.Φ s) (x₀ x₁ : 𝔸f (P.E s)),
      (∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → Valued.v (evalAt w x₀) ≤ 1) ∧
      (∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → Valued.v (evalAt w x₁) ≤ 1) ∧
      ‖constantCoeff (((stdSpace (P.E s) Unit).jetSeriesPi T.s_upper
        ((stdSpace (P.E s) Unit).ϱ (finVec fun _ : Unit ↦ x₀) (T.a • (stdSpace (P.E s) Unit).vacElem))).map ιₚ)‖ = 1 ∧
      ∃ (h : PowerSeries (valRingCp p)) (c : P.Φ s × Unit → ℂ_[p]),
        (let V := stdSpace (P.E s) Unit
         let F₀ := (V.jetSeriesPi T.s_upper (V.ϱ (finVec fun _ : Unit ↦ x₀) (T.a • V.vacElem))).map ιₚ
         let F₁ := (V.jetSeriesPi T.s_upper (V.ϱ (finVec fun _ : Unit ↦ x₁) (T.a • V.vacElem))).map ιₚ
         let F₀n := (constantCoeff F₀)⁻¹ • F₀
         let Q := F₁ * F₀n.invOfUnit 1
         let R := Q - MvPowerSeries.C (constantCoeff Q)
         (h.map (valRingCp p).subtype).subst R =
           New.expSubst (∑ j : P.Φ s × Unit, c j • (MvPowerSeries.X j : MvPowerSeries (P.Φ s × Unit) ℂ_[p])) - 1) ∧
        (p : ℝ) ^ (-(P.splitWildPartnerGain s p τ₀ : ℝ)) < ‖c (τ₀, ())‖ := by
  rintro ⟨τ₀, x₀, x₁, hx₀, hx₁, hunit₀, h, c, hcoord, hc_gt⟩
  have hle := C.norm_coord_le_of_originDisk_of_gain T (fun τ ↦ (P.splitWildPartnerGain s p τ : ℝ))
    r hr_norm S hS hunit B D hi hB x₀ x₁ hx₀ hx₁ hunit₀ h c hcoord τ₀
  linarith


/-! ## G1(i) & G2: Binary Product of `IntegralMarkedDisk p`, Asymmetric Rescaling, and `ahMultiplier` Cube/Rosati Identities -/

section GeometricCubeAndRosati

open CartesianMonoidalCategory MonoidalCategory

/-- Two holomorphic families over an affine base `Spec R` give a holomorphic family on their fibre
product `X ⊗ Y` in `Over (Spec R)` (same affine pushout proof as `New.HolomorphicAt.pair`). -/
private theorem holomorphicAt_pair_over_spec {V : Type} [FinComplexSpace V] {R : CommRingCat.{0}}
    {X Y : Over (Spec R)} {b : Spec (CommRingCat.of ℂ) ⟶ Spec R}
    {φ : V → (Over.mk b ⟶ X)} {ψ : V → (Over.mk b ⟶ Y)} {z : V}
    (hφ : HolomorphicAt (fun w ↦ (φ w).left) z) (hψ : HolomorphicAt (fun w ↦ (ψ w).left) z) :
    HolomorphicAt (fun w ↦ (CartesianMonoidalCategory.lift (φ w) (ψ w)).left) z := by
  obtain ⟨U, hU, hx⟩ : ∃ U : X.left.Opens, IsAffineOpen U ∧ LandsIn (φ z).left U := by
    simpa [landsIn_iff_mem] using
      exists_isAffineOpen_mem_and_subset (x := (φ z).left (IsLocalRing.closedPoint ℂ)) (U := ⊤) trivial
  obtain ⟨W, hW, hy⟩ : ∃ W : Y.left.Opens, IsAffineOpen W ∧ LandsIn (ψ z).left W := by
    simpa [landsIn_iff_mem] using
      exists_isAffineOpen_mem_and_subset (x := (ψ z).left (IsLocalRing.closedPoint ℂ)) (U := ⊤) trivial
  let p := (CartesianMonoidalCategory.fst X Y).left
  let q := (CartesianMonoidalCategory.snd X Y).left
  let D := p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ W
  let e (w : V) := (CartesianMonoidalCategory.lift (φ w) (ψ w)).left
  have px (w) : e w ≫ p = (φ w).left := by simp [e, p]
  have qy (w) : e w ≫ q = (ψ w).left := by simp [e, q]
  have near : ∀ᶠ w in 𝓝 z, LandsIn (e w) D := by
    filter_upwards [(hφ (PointFn.isRegularOn_ofSection 0) hx).1,
      (hψ (PointFn.isRegularOn_ofSection 0) hy).1] with w h k
    exact landsIn_inf.mpr ⟨landsIn_preimage.mpr ((px w).symm ▸ h), landsIn_preimage.mpr ((qy w).symm ▸ k)⟩
  have sq : IsPullback p q X.hom Y.hom := IsPullback.of_hasPullback ..
  let T : (Spec R).Opens := ⊤
  have hu : U ≤ X.hom ⁻¹ᵁ T := by simp [T]
  have hw : W ≤ Y.hom ⁻¹ᵁ T := by simp [T]
  have ht : IsAffineOpen T := isAffineOpen_top _
  have : IsAffine U := hU
  have : IsAffine W := hW
  have : IsAffine T := ht
  have aff : IsAffineOpen D :=
    .of_isIso (Scheme.Hom.isPullback_resLE sq hw hu (show D = _ from rfl)).isoPullback.hom
  have iso := isIso_pushoutSection_of_isAffineOpen sq hw hu (show D = _ from rfl) ht hW hU
  have gen := CommRingCat.closure_range_union_range_eq_top_of_isPushout
    ((isIso_pushoutSection_iff sq hw hu (show D = _ from rfl)).mp iso)
  let eval (s : Γ((X ⊗ Y).left, D)) (w : V) := PointFn.ofSection s (.of ℂ) (e w)
  let B : Subring Γ((X ⊗ Y).left, D) := {
    carrier := {s | AnalyticAt ℂ (eval s) z}
    one_mem' := (analyticAt_const (v := (1 : ℂ))).congr (near.mono fun w h ↦ by simp [eval, PointFn.ofSection_eq h])
    zero_mem' := (analyticAt_const (v := (0 : ℂ))).congr (near.mono fun w h ↦ by simp [eval, PointFn.ofSection_eq h])
    add_mem' := fun {s t} hs ht ↦ (hs.add ht).congr (near.mono fun w h ↦ by simp [eval, PointFn.ofSection_eq h])
    mul_mem' := fun {s t} hs ht ↦ (hs.mul ht).congr (near.mono fun w h ↦ by simp [eval, PointFn.ofSection_eq h])
    neg_mem' := fun {s} hs ↦ hs.neg.congr (near.mono fun w h ↦ by simp [eval, PointFn.ofSection_eq h]) }
  have top : B = ⊤ := by
    apply top_unique
    rw [← gen, Subring.closure_le]
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact (hφ (PointFn.isRegularOn_ofSection s) hx).2.congr (near.mono fun w h ↦ by
        simp only [eval, PointFn.ofSection_appLE p _ _ h, px])
    · exact (hψ (PointFn.isRegularOn_ofSection s) hy).2.congr (near.mono fun w h ↦ by
        simp only [eval, PointFn.ofSection_appLE q _ _ h, qy])
  exact HasGermAt.of_affine aff near (fun s ↦ show s ∈ B from top ▸ Subring.mem_top s)

/-- Any `IntegralMarkedDisk p` whose complex reading is holomorphic at `0` has complex base change
equal to the unique `IsTaylorPoint` of its complex reading! -/
private theorem integralMarkedDisk_isTaylorPoint
    {W : Type} [Fintype W] {Y : Scheme.{0}} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {e : (W → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Y)}
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p e)
    (he_hol : HolomorphicAt e 0) :
    New.MarkedFrame.IsTaylorPoint e (specMap (MvPowerSeries.map (σ := W) embValRing.subtype) ≫ D.point) := by
  obtain ⟨x_ℂ, hx_ℂ⟩ := New.MarkedFrame.exists_isTaylorPoint e he_hol
  obtain ⟨U, hU, hu_closed⟩ := exists_isAffineOpen_landsIn
    (specMap (constantCoeff (σ := W) (R := embValRing (p := p))) ≫ D.point)
  have hUD : LandsIn D.point U := New.MarkedFrame.landsIn_of_constantCoeff hu_closed
  have hU0 : LandsIn (e 0) U := D.lands_center hUD
  have heq : specMap (MvPowerSeries.map (σ := W) embValRing.subtype) ≫ D.point = x_ℂ := by
    refine PointFn.point_eq_of_ofSection_eq hU (hUD.comp _) (hx_ℂ hU0).1 fun a ↦
      New.MarkedFrame.eq_of_forall_alongLine fun v ↦ ?_
    have hpe : PointFn.ofSection a (CommRingCat.of (MvPowerSeries W ℂ))
        (specMap (MvPowerSeries.map (σ := W) embValRing.subtype) ≫ D.point) =
        (PointFn.ofSection a _ D.point).map embValRing.subtype :=
      PointFn.isRegularOn_ofSection a
        (CommRingCat.ofHom (MvPowerSeries.map (σ := W) embValRing.subtype)) D.point hUD
    rw [hpe, (hx_ℂ hU0).2 _ (PointFn.isRegularOn_ofSection a) v]
    exact (D.reads (PointFn.ofSection a) (PointFn.isRegularOn_ofSection a) hUD v).2
  exact heq.symm ▸ hx_ℂ

/-- Underlying `Over (Spec R)`-morphism of the product of two `IntegralMarkedDisk p`s. -/
private noncomputable def VacuumDescent.CubicalFibreModel.IntegralMarkedDisk.pairOver
    {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {R : CommRingCat.{0}} {X Y : Over (Spec R)}
    {bO : Spec (CommRingCat.of (embValRing (p := p))) ⟶ Spec R}
    {e₁ : (W₁ → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ X.left)}
    {e₂ : (W₂ → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Y.left)}
    (D₁ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p e₁)
    (D₂ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p e₂)
    (hD₁ : D₁.point ≫ X.hom = specMap (MvPowerSeries.C (σ := W₁) (R := embValRing (p := p))) ≫ bO)
    (hD₂ : D₂.point ≫ Y.hom = specMap (MvPowerSeries.C (σ := W₂) (R := embValRing (p := p))) ≫ bO) :
    Over.mk (specMap (MvPowerSeries.C (σ := W₁ ⊕ W₂) (R := embValRing (p := p))) ≫ bO) ⟶ X ⊗ Y :=
  CartesianMonoidalCategory.lift
    (Over.homMk (specMap (rename (R := embValRing (p := p)) Sum.inl).toRingHom ≫ D₁.point) (by
      rw [Category.assoc, hD₁, ← Category.assoc, ← Spec.map_comp]
      congr 1; apply Spec.map_inj.mpr; apply CommRingCat.hom_ext; ext a; simp [MvPowerSeries.rename_C]))
    (Over.homMk (specMap (rename (R := embValRing (p := p)) Sum.inr).toRingHom ≫ D₂.point) (by
      rw [Category.assoc, hD₂, ← Category.assoc, ← Spec.map_comp]
      congr 1; apply Spec.map_inj.mpr; apply CommRingCat.hom_ext; ext a; simp [MvPowerSeries.rename_C]))

private theorem VacuumDescent.CubicalFibreModel.IntegralMarkedDisk.pair_spec
    {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {R : CommRingCat.{0}} {X Y : Over (Spec R)}
    {bO : Spec (CommRingCat.of (embValRing (p := p))) ⟶ Spec R}
    {φ : (W₁ → ℂ) → (Over.mk (specMap embValRing.subtype ≫ bO) ⟶ X)}
    {ψ : (W₂ → ℂ) → (Over.mk (specMap embValRing.subtype ≫ bO) ⟶ Y)}
    (D₁ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun w ↦ (φ w).left))
    (D₂ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun w ↦ (ψ w).left))
    (hD₁ : D₁.point ≫ X.hom = specMap (MvPowerSeries.C (σ := W₁) (R := embValRing (p := p))) ≫ bO)
    (hD₂ : D₂.point ≫ Y.hom = specMap (MvPowerSeries.C (σ := W₂) (R := embValRing (p := p))) ≫ bO)
    (hφ_hol : HolomorphicAt (fun w ↦ (φ w).left) 0)
    (hψ_hol : HolomorphicAt (fun w ↦ (ψ w).left) 0) :
    let y_O := (IntegralMarkedDisk.pairOver D₁ D₂ hD₁ hD₂).left
    let e₁₂ : (W₁ ⊕ W₂ → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ (X ⊗ Y).left) :=
      fun w ↦ (CartesianMonoidalCategory.lift (φ (w ∘ Sum.inl)) (ψ (w ∘ Sum.inr))).left
    specMap (embValRing.subtype.comp (constantCoeff (σ := W₁ ⊕ W₂))) ≫ y_O = e₁₂ 0 ∧
    ∀ {V : (X ⊗ Y).left.Opens} (f : PointFn (X ⊗ Y).left),
      f.IsRegularOn V → LandsIn y_O V →
      ReadsTaylor ((f _ y_O).map embValRing.subtype) (fun w ↦ f _ (e₁₂ w)) := by
  let bC : Spec (CommRingCat.of ℂ) ⟶ Spec R := specMap embValRing.subtype ≫ bO
  let bS : Spec (CommRingCat.of (MvPowerSeries (W₁ ⊕ W₂) (embValRing (p := p)))) ⟶ Spec R :=
    specMap (MvPowerSeries.C (σ := W₁ ⊕ W₂) (R := embValRing (p := p))) ≫ bO
  let p₁ : Over.mk bS ⟶ X := Over.homMk
    (specMap (rename (R := embValRing (p := p)) Sum.inl).toRingHom ≫ D₁.point) (by
      rw [Category.assoc, hD₁, ← Category.assoc, ← Spec.map_comp]
      congr 1; apply Spec.map_inj.mpr; ext a; simp [MvPowerSeries.rename_C])
  let p₂ : Over.mk bS ⟶ Y := Over.homMk
    (specMap (rename (R := embValRing (p := p)) Sum.inr).toRingHom ≫ D₂.point) (by
      rw [Category.assoc, hD₂, ← Category.assoc, ← Spec.map_comp]
      congr 1; apply Spec.map_inj.mpr; ext a; simp [MvPowerSeries.rename_C])
  let y_O : Spec (CommRingCat.of (MvPowerSeries (W₁ ⊕ W₂) (embValRing (p := p)))) ⟶ (X ⊗ Y).left :=
    (IntegralMarkedDisk.pairOver D₁ D₂ hD₁ hD₂).left
  let e₁₂ (w : W₁ ⊕ W₂ → ℂ) : Spec (CommRingCat.of ℂ) ⟶ (X ⊗ Y).left :=
    (CartesianMonoidalCategory.lift (φ (w ∘ Sum.inl)) (ψ (w ∘ Sum.inr))).left
  -- Complex Taylor point `x_ℂ` for `e₁₂`.
  have hhol₁ : HolomorphicAt (fun w : W₁ ⊕ W₂ → ℂ ↦ (φ (w ∘ Sum.inl)).left) 0 := by
    let L₁ : (W₁ ⊕ W₂ → ℂ) →L[ℂ] (W₁ → ℂ) := ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj (.inl x)
    intro U f hf hU
    have hL0 : L₁ 0 = 0 := map_zero L₁
    obtain ⟨hnear, han⟩ := hφ_hol hf hU
    refine ⟨?_, ?_⟩
    · have ht := L₁.continuous.continuousAt (x := 0)
      rw [ContinuousAt, hL0] at ht
      exact ht.eventually hnear
    · exact AnalyticAt.comp (g := fun w ↦ f _ (φ w).left) (f := L₁) (hL0.symm ▸ han) (L₁.analyticAt 0)
  have hhol₂ : HolomorphicAt (fun w : W₁ ⊕ W₂ → ℂ ↦ (ψ (w ∘ Sum.inr)).left) 0 := by
    let L₂ : (W₁ ⊕ W₂ → ℂ) →L[ℂ] (W₂ → ℂ) := ContinuousLinearMap.pi fun y ↦ ContinuousLinearMap.proj (.inr y)
    intro U f hf hU
    have hL0 : L₂ 0 = 0 := map_zero L₂
    obtain ⟨hnear, han⟩ := hψ_hol hf hU
    refine ⟨?_, ?_⟩
    · have ht := L₂.continuous.continuousAt (x := 0)
      rw [ContinuousAt, hL0] at ht
      exact ht.eventually hnear
    · exact AnalyticAt.comp (g := fun w ↦ f _ (ψ w).left) (f := L₂) (hL0.symm ▸ han) (L₂.analyticAt 0)
  have hhol₁₂ : HolomorphicAt e₁₂ 0 := holomorphicAt_pair_over_spec hhol₁ hhol₂
  let x_ℂ := (New.MarkedFrame.exists_isTaylorPoint e₁₂ hhol₁₂).choose
  have hx_ℂ : New.MarkedFrame.IsTaylorPoint e₁₂ x_ℂ :=
    (New.MarkedFrame.exists_isTaylorPoint e₁₂ hhol₁₂).choose_spec
  have hD₁_t := integralMarkedDisk_isTaylorPoint D₁ hφ_hol
  have hD₂_t := integralMarkedDisk_isTaylorPoint D₂ hψ_hol
  -- Identify `specMap (MvPowerSeries.map embValRing.subtype) ≫ y_O = x_ℂ` via `IsTaylorPoint.unique` on `fst` and `snd`!
  have h_eq_xC : specMap (MvPowerSeries.map (σ := W₁ ⊕ W₂) embValRing.subtype) ≫ y_O = x_ℂ := by
    have hbase_xC : x_ℂ ≫ (X ⊗ Y).hom =
        specMap (MvPowerSeries.C (σ := W₁ ⊕ W₂) (R := ℂ)) ≫ bC := by
      have h1 := hx_ℂ.comp_hom (X ⊗ Y).hom
      have hconst : New.MarkedFrame.IsTaylorPoint (fun _ : W₁ ⊕ W₂ → ℂ ↦ bC)
          (specMap (MvPowerSeries.C (σ := W₁ ⊕ W₂) (R := ℂ)) ≫ bC) := by
        intro U hU
        refine ⟨hU.comp _, fun g hg v ↦ ?_⟩
        rw [hg (CommRingCat.ofHom (MvPowerSeries.C (σ := W₁ ⊕ W₂) (R := ℂ))) bC hU]
        change rename (fun _ ↦ ()) (MvPowerSeries.rescale v (MvPowerSeries.C (g _ bC))) =
          taylorAtZero (fun _ : ℂ ↦ g _ bC)
        rw [rescale_eq_subst, subst_C, rename_C, taylorAtZero_const]; rfl
      have h2 : (fun w : W₁ ⊕ W₂ → ℂ ↦ e₁₂ w ≫ (X ⊗ Y).hom) = fun _ ↦ bC := funext fun w ↦
        (CartesianMonoidalCategory.lift (φ (w ∘ Sum.inl)) (ψ (w ∘ Sum.inr))).w
      rw [h2] at h1
      exact h1.unique hconst
    have hbase_yO : (specMap (MvPowerSeries.map (σ := W₁ ⊕ W₂) embValRing.subtype) ≫ y_O) ≫ (X ⊗ Y).hom =
        specMap (MvPowerSeries.C (σ := W₁ ⊕ W₂) (R := ℂ)) ≫ bC := by
      rw [Category.assoc, (IntegralMarkedDisk.pairOver D₁ D₂ hD₁ hD₂).w]
      change specMap (MvPowerSeries.map (σ := W₁ ⊕ W₂) embValRing.subtype) ≫
          (specMap (MvPowerSeries.C (σ := W₁ ⊕ W₂) (R := embValRing (p := p))) ≫ bO) =
        specMap (MvPowerSeries.C (σ := W₁ ⊕ W₂) (R := ℂ)) ≫ (specMap embValRing.subtype ≫ bO)
      rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply Spec.map_inj.mpr; apply CommRingCat.hom_ext; ext a; simp
    let mx : Over.mk (specMap (MvPowerSeries.C (σ := W₁ ⊕ W₂) (R := ℂ)) ≫ bC) ⟶ X ⊗ Y :=
      Over.homMk x_ℂ hbase_xC
    let my : Over.mk (specMap (MvPowerSeries.C (σ := W₁ ⊕ W₂) (R := ℂ)) ≫ bC) ⟶ X ⊗ Y :=
      Over.homMk (specMap (MvPowerSeries.map (σ := W₁ ⊕ W₂) embValRing.subtype) ≫ y_O) hbase_yO
    suffices h : my = mx from congrArg Over.Hom.left h
    apply CartesianMonoidalCategory.hom_ext
    · apply Over.OverMorphism.ext
      change (specMap (MvPowerSeries.map embValRing.subtype) ≫ y_O) ≫ (CartesianMonoidalCategory.fst X Y).left =
        x_ℂ ≫ (CartesianMonoidalCategory.fst X Y).left
      have h1 : New.MarkedFrame.IsTaylorPoint (fun w : W₁ ⊕ W₂ → ℂ ↦ (φ (w ∘ Sum.inl)).left)
          (x_ℂ ≫ (CartesianMonoidalCategory.fst X Y).left) := by
        have hcomp := hx_ℂ.comp_hom (CartesianMonoidalCategory.fst X Y).left
        have hfn : (fun w : W₁ ⊕ W₂ → ℂ ↦ e₁₂ w ≫ (CartesianMonoidalCategory.fst X Y).left) =
            fun w ↦ (φ (w ∘ Sum.inl)).left := funext fun w ↦
          congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst (φ (w ∘ Sum.inl)) (ψ (w ∘ Sum.inr)))
        rwa [hfn] at hcomp
      have h2 : New.MarkedFrame.IsTaylorPoint (fun w : W₁ ⊕ W₂ → ℂ ↦ (φ (w ∘ Sum.inl)).left)
          ((specMap (MvPowerSeries.map embValRing.subtype) ≫ y_O) ≫ (CartesianMonoidalCategory.fst X Y).left) := by
        rw [Category.assoc, show y_O ≫ (CartesianMonoidalCategory.fst X Y).left = p₁.left from
          congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst p₁ p₂)]
        have hspec : specMap (MvPowerSeries.map (σ := W₁ ⊕ W₂) embValRing.subtype) ≫ p₁.left =
            specMap (rename (R := ℂ) Sum.inl).toRingHom ≫
              (specMap (MvPowerSeries.map (σ := W₁) embValRing.subtype) ≫ D₁.point) := by
          change specMap (MvPowerSeries.map (σ := W₁ ⊕ W₂) embValRing.subtype) ≫
              (specMap (rename (R := embValRing (p := p)) Sum.inl).toRingHom ≫ D₁.point) = _
          rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
          congr 1; apply Spec.map_inj.mpr; apply CommRingCat.hom_ext
          exact RingHom.ext fun F ↦ (MvPowerSeries.rename_map Sum.inl embValRing.subtype F).symm
        rw [hspec]
        intro U hU
        have hU1 := hD₁_t hU
        refine ⟨hU1.1.comp _, fun g hg v ↦ ?_⟩
        have h_ren := hg (CommRingCat.ofHom (rename (R := ℂ) (Sum.inl : W₁ → W₁ ⊕ W₂)).toRingHom) _ hU1.1
        rw [h_ren]
        have hv := hU1.2 g hg (v ∘ Sum.inl)
        refine Eq.trans ?_ hv
        change rename (fun _ ↦ ()) (MvPowerSeries.rescale v (rename Sum.inl _)) =
          rename (fun _ ↦ ()) (MvPowerSeries.rescale (v ∘ Sum.inl) _)
        simp only [rescale_eq_subst, rename_eq_subst]
        rw [subst_comp_subst_apply (.X_comp _) (.smul_X _),
          subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun x ↦ by
            simp [MvPowerSeries.subst_X (.smul_X v)]) (.X_comp _),
          subst_comp_subst_apply (.smul_X _) (.X_comp _)]
        congr 1; funext x
        simp [MvPowerSeries.subst_X (.smul_X _), MvPowerSeries.subst_smul (.X_comp _),
          MvPowerSeries.subst_X (.X_comp _)]
      exact h2.unique h1
    · apply Over.OverMorphism.ext
      change (specMap (MvPowerSeries.map embValRing.subtype) ≫ y_O) ≫ (CartesianMonoidalCategory.snd X Y).left =
        x_ℂ ≫ (CartesianMonoidalCategory.snd X Y).left
      have h1 : New.MarkedFrame.IsTaylorPoint (fun w : W₁ ⊕ W₂ → ℂ ↦ (ψ (w ∘ Sum.inr)).left)
          (x_ℂ ≫ (CartesianMonoidalCategory.snd X Y).left) := by
        have hcomp := hx_ℂ.comp_hom (CartesianMonoidalCategory.snd X Y).left
        have hfn : (fun w : W₁ ⊕ W₂ → ℂ ↦ e₁₂ w ≫ (CartesianMonoidalCategory.snd X Y).left) =
            fun w ↦ (ψ (w ∘ Sum.inr)).left := funext fun w ↦
          congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd (φ (w ∘ Sum.inl)) (ψ (w ∘ Sum.inr)))
        rwa [hfn] at hcomp
      have h2 : New.MarkedFrame.IsTaylorPoint (fun w : W₁ ⊕ W₂ → ℂ ↦ (ψ (w ∘ Sum.inr)).left)
          ((specMap (MvPowerSeries.map embValRing.subtype) ≫ y_O) ≫ (CartesianMonoidalCategory.snd X Y).left) := by
        rw [Category.assoc, show y_O ≫ (CartesianMonoidalCategory.snd X Y).left = p₂.left from
          congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd p₁ p₂)]
        have hspec : specMap (MvPowerSeries.map (σ := W₁ ⊕ W₂) embValRing.subtype) ≫ p₂.left =
            specMap (rename (R := ℂ) Sum.inr).toRingHom ≫
              (specMap (MvPowerSeries.map (σ := W₂) embValRing.subtype) ≫ D₂.point) := by
          change specMap (MvPowerSeries.map (σ := W₁ ⊕ W₂) embValRing.subtype) ≫
              (specMap (rename (R := embValRing (p := p)) Sum.inr).toRingHom ≫ D₂.point) = _
          rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
          congr 1; apply Spec.map_inj.mpr; apply CommRingCat.hom_ext
          exact RingHom.ext fun F ↦ (MvPowerSeries.rename_map Sum.inr embValRing.subtype F).symm
        rw [hspec]
        intro U hU
        have hU2 := hD₂_t hU
        refine ⟨hU2.1.comp _, fun g hg v ↦ ?_⟩
        have h_ren := hg (CommRingCat.ofHom (rename (R := ℂ) (Sum.inr : W₂ → W₁ ⊕ W₂)).toRingHom) _ hU2.1
        rw [h_ren]
        have hv := hU2.2 g hg (v ∘ Sum.inr)
        refine Eq.trans ?_ hv
        change rename (fun _ ↦ ()) (MvPowerSeries.rescale v (rename Sum.inr _)) =
          rename (fun _ ↦ ()) (MvPowerSeries.rescale (v ∘ Sum.inr) _)
        simp only [rescale_eq_subst, rename_eq_subst]
        rw [subst_comp_subst_apply (.X_comp _) (.smul_X _),
          subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun y ↦ by
            simp [MvPowerSeries.subst_X (.smul_X v)]) (.X_comp _),
          subst_comp_subst_apply (.smul_X _) (.X_comp _)]
        congr 1; funext y
        simp [MvPowerSeries.subst_X (.smul_X _), MvPowerSeries.subst_smul (.X_comp _),
          MvPowerSeries.subst_X (.X_comp _)]
      exact h2.unique h1
  have hcenter : specMap (embValRing.subtype.comp (constantCoeff (σ := W₁ ⊕ W₂))) ≫ y_O = e₁₂ 0 := by
    have hspec : specMap (embValRing.subtype.comp (constantCoeff (σ := W₁ ⊕ W₂))) =
        specMap (constantCoeff (σ := W₁ ⊕ W₂) (R := ℂ)) ≫
          specMap (MvPowerSeries.map (σ := W₁ ⊕ W₂) embValRing.subtype) := by
      rw [← Spec.map_comp]
      apply Spec.map_inj.mpr; apply CommRingCat.hom_ext; ext F; simp [constantCoeff_map]
    rw [hspec, Category.assoc, h_eq_xC]
    exact hx_ℂ.constantCoeff_comp
  refine ⟨hcenter, ?_⟩
  · intro V f hf hV
    have hV_C : LandsIn (e₁₂ 0) V := hcenter ▸ hV.comp _
    have hpe : (f _ y_O).map embValRing.subtype = f _ x_ℂ := by
      rw [← h_eq_xC]
      exact (hf (CommRingCat.ofHom (MvPowerSeries.map (σ := W₁ ⊕ W₂) embValRing.subtype)) y_O hV).symm
    rw [hpe]
    intro v
    have hline : AnalyticAt ℂ (fun c : ℂ ↦ f _ (e₁₂ (c • v))) 0 := by
      have h1 := (hhol₁₂ hf hV_C).2
      let L : ℂ →L[ℂ] (W₁ ⊕ W₂ → ℂ) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v
      have hL0 : L 0 = 0 := map_zero L
      exact AnalyticAt.comp (g := fun w ↦ f _ (e₁₂ w)) (f := L) (hL0.symm ▸ h1) (L.analyticAt 0)
    exact ⟨hline, (hx_ℂ hV_C).2 f hf v⟩

/-- **Product of two `IntegralMarkedDisk p` over an affine base `Spec R` (`IsTaylorPoint.unique`):**
given two integral marked disks `D₁` on `X` (variables `W₁`) and `D₂` on `Y` (variables `W₂`) over
`Spec R` whose complex readings are holomorphic at `0`, their fibre product is AUTOMATICALLY an
`IntegralMarkedDisk p` on `(X ⊗ Y).left` (variables `W₁ ⊕ W₂`)! -/
noncomputable def VacuumDescent.CubicalFibreModel.IntegralMarkedDisk.pair
    {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {R : CommRingCat.{0}} {X Y : Over (Spec R)}
    {bO : Spec (CommRingCat.of (embValRing (p := p))) ⟶ Spec R}
    {φ : (W₁ → ℂ) → (Over.mk (specMap embValRing.subtype ≫ bO) ⟶ X)}
    {ψ : (W₂ → ℂ) → (Over.mk (specMap embValRing.subtype ≫ bO) ⟶ Y)}
    (D₁ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun w ↦ (φ w).left))
    (D₂ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun w ↦ (ψ w).left))
    (hD₁ : D₁.point ≫ X.hom = specMap (MvPowerSeries.C (σ := W₁) (R := embValRing (p := p))) ≫ bO)
    (hD₂ : D₂.point ≫ Y.hom = specMap (MvPowerSeries.C (σ := W₂) (R := embValRing (p := p))) ≫ bO)
    (hφ_hol : HolomorphicAt (fun w ↦ (φ w).left) 0)
    (hψ_hol : HolomorphicAt (fun w ↦ (ψ w).left) 0) :
    VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p
      (fun w : W₁ ⊕ W₂ → ℂ ↦
        (CartesianMonoidalCategory.lift (φ (w ∘ Sum.inl)) (ψ (w ∘ Sum.inr))).left) where
  point := (IntegralMarkedDisk.pairOver D₁ D₂ hD₁ hD₂).left
  center := (IntegralMarkedDisk.pair_spec D₁ D₂ hD₁ hD₂ hφ_hol hψ_hol).1
  reads := (IntegralMarkedDisk.pair_spec D₁ D₂ hD₁ hD₂ hφ_hol hψ_hol).2

/-- **Opaque existential form of `IntegralMarkedDisk.pair`:** keeps `D₁₂.point` completely opaque
in the kernel while exposing its base projection and first/second projections! -/
theorem VacuumDescent.CubicalFibreModel.IntegralMarkedDisk.exists_pair
    {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {R : CommRingCat.{0}} {X Y : Over (Spec R)}
    {bO : Spec (CommRingCat.of (embValRing (p := p))) ⟶ Spec R}
    {φ : (W₁ → ℂ) → (Over.mk (specMap embValRing.subtype ≫ bO) ⟶ X)}
    {ψ : (W₂ → ℂ) → (Over.mk (specMap embValRing.subtype ≫ bO) ⟶ Y)}
    (D₁ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun w ↦ (φ w).left))
    (D₂ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun w ↦ (ψ w).left))
    (hD₁ : D₁.point ≫ X.hom = specMap (MvPowerSeries.C (σ := W₁) (R := embValRing (p := p))) ≫ bO)
    (hD₂ : D₂.point ≫ Y.hom = specMap (MvPowerSeries.C (σ := W₂) (R := embValRing (p := p))) ≫ bO)
    (hφ_hol : HolomorphicAt (fun w ↦ (φ w).left) 0)
    (hψ_hol : HolomorphicAt (fun w ↦ (ψ w).left) 0) :
    ∃ D₁₂ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p
        (fun w : W₁ ⊕ W₂ → ℂ ↦
          (CartesianMonoidalCategory.lift (φ (w ∘ Sum.inl)) (ψ (w ∘ Sum.inr))).left),
      (D₁₂.point ≫ (X ⊗ Y).hom =
        specMap (MvPowerSeries.C (σ := W₁ ⊕ W₂) (R := embValRing (p := p))) ≫ bO) ∧
      (D₁₂.point ≫ (CartesianMonoidalCategory.fst X Y).left =
        specMap (rename (R := embValRing (p := p)) Sum.inl).toRingHom ≫ D₁.point) ∧
      (D₁₂.point ≫ (CartesianMonoidalCategory.snd X Y).left =
        specMap (rename (R := embValRing (p := p)) Sum.inr).toRingHom ≫ D₂.point) :=
  ⟨D₁.pair D₂ hD₁ hD₂ hφ_hol hψ_hol,
    (IntegralMarkedDisk.pairOver D₁ D₂ hD₁ hD₂).w,
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst _ _),
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd _ _)⟩

/-- **Exact `ahMultiplier` cube identity on `idealLattice E Unit` (G1(i) complex periodicity):**
for all `l₀, l₁, l₂ ∈ idealLattice E Unit` and `z₀, z₁, z₂ : InfinitePlace E × Unit → ℂ`,
the alternating product of `ahMultiplier` over the 8 partial sums cancels identically! -/
theorem ahMultiplier_cube_eq {E : Type} [Field E] [CMType E] [WeilData E]
    {l₀ l₁ l₂ : Unit → E} (h₀ : l₀ ∈ idealLattice E Unit)
    (h₁ : l₁ ∈ idealLattice E Unit) (h₂ : l₂ ∈ idealLattice E Unit)
    (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) :
    VacuumDescent.ahMultiplier (l₀ + l₁ + l₂) (z₀ + z₁ + z₂) *
        (VacuumDescent.ahMultiplier l₀ z₀ * VacuumDescent.ahMultiplier l₁ z₁ *
          VacuumDescent.ahMultiplier l₂ z₂) =
      VacuumDescent.ahMultiplier (l₀ + l₂) (z₀ + z₂) *
        VacuumDescent.ahMultiplier (l₀ + l₁) (z₀ + z₁) *
        VacuumDescent.ahMultiplier (l₁ + l₂) (z₁ + z₂) := by
  have hsem (x y : Unit → E) (hx : x ∈ idealLattice E Unit) (hy : y ∈ idealLattice E Unit) :
      semichar (finiteImage (x + y)) =
        semichar (finiteImage x) * semichar (finiteImage y) *
          (finHeisenberg E Unit).β (finiteImage x) (finiteImage y) := by
    have h_one : selfDualAddChar E (star traceOneAdele * star (finiteImage y) ⬝ᵥ finiteImage x) = 1 :=
      selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem)
        (star_dotProduct_mem hx hy))
    have h1 := semichar_add (finiteImage x) (finiteImage y)
    rw [h_one, one_mul] at h1
    have hadd : finiteImage (x + y) = finiteImage x + finiteImage y := map_add finiteImage x y
    rw [hadd, ← h1]
  have hβ_add_left (a b c : Unit → 𝔸f E) :
      (finHeisenberg E Unit).β (a + b) c =
        (finHeisenberg E Unit).β a c * (finHeisenberg E Unit).β b c := by
    simp only [finHeisenberg, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.add_apply]
    rw [mul_add, mul_add, AddChar.map_add_eq_mul]
  have hsem_cube :
      semichar (finiteImage (l₀ + l₁ + l₂)) *
          (semichar (finiteImage l₀) * semichar (finiteImage l₁) * semichar (finiteImage l₂)) =
        semichar (finiteImage (l₀ + l₂)) * semichar (finiteImage (l₀ + l₁)) *
          semichar (finiteImage (l₁ + l₂)) := by
    rw [hsem (l₀ + l₁) l₂ (add_mem h₀ h₁) h₂, hsem l₀ l₁ h₀ h₁,
      hsem l₀ l₂ h₀ h₂, hsem l₁ l₂ h₁ h₂, map_add, hβ_add_left]
    ring
  have hsemi_inv :
      (semichar (finiteImage (l₀ + l₁ + l₂)))⁻¹ *
          ((semichar (finiteImage l₀))⁻¹ * (semichar (finiteImage l₁))⁻¹ *
            (semichar (finiteImage l₂))⁻¹) =
        (semichar (finiteImage (l₀ + l₂)))⁻¹ * (semichar (finiteImage (l₀ + l₁)))⁻¹ *
          (semichar (finiteImage (l₁ + l₂)))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← mul_inv, ← mul_inv, ← mul_inv, hsem_cube]
  have hreal_add (x y : Unit → E) : realImage (x + y) = realImage x + realImage y := by
    ext q; simp [realImage_apply, add_div]
  have hexp_eq :
      (fockForm _ (realImage (l₀ + l₁ + l₂)) (z₀ + z₁ + z₂) +
          fockForm _ (realImage (l₀ + l₁ + l₂)) (realImage (l₀ + l₁ + l₂)) / 2) +
        ((fockForm _ (realImage l₀) z₀ + fockForm _ (realImage l₀) (realImage l₀) / 2) +
          (fockForm _ (realImage l₁) z₁ + fockForm _ (realImage l₁) (realImage l₁) / 2) +
          (fockForm _ (realImage l₂) z₂ + fockForm _ (realImage l₂) (realImage l₂) / 2)) =
      (fockForm _ (realImage (l₀ + l₂)) (z₀ + z₂) +
          fockForm _ (realImage (l₀ + l₂)) (realImage (l₀ + l₂)) / 2) +
        (fockForm _ (realImage (l₀ + l₁)) (z₀ + z₁) +
          fockForm _ (realImage (l₀ + l₁)) (realImage (l₀ + l₁)) / 2) +
        (fockForm _ (realImage (l₁ + l₂)) (z₁ + z₂) +
          fockForm _ (realImage (l₁ + l₂)) (realImage (l₁ + l₂)) / 2) := by
    simp only [hreal_add, fockForm_apply, dotProduct, Pi.add_apply, Pi.star_apply, star_add,
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  unfold VacuumDescent.ahMultiplier
  calc (semichar (finiteImage (l₀ + l₁ + l₂)))⁻¹ * Complex.exp _ *
        ((semichar (finiteImage l₀))⁻¹ * Complex.exp _ *
          ((semichar (finiteImage l₁))⁻¹ * Complex.exp _) *
          ((semichar (finiteImage l₂))⁻¹ * Complex.exp _))
      = ((semichar (finiteImage (l₀ + l₁ + l₂)))⁻¹ *
          ((semichar (finiteImage l₀))⁻¹ * (semichar (finiteImage l₁))⁻¹ *
            (semichar (finiteImage l₂))⁻¹)) *
        Complex.exp ((fockForm _ (realImage (l₀ + l₁ + l₂)) (z₀ + z₁ + z₂) +
            fockForm _ (realImage (l₀ + l₁ + l₂)) (realImage (l₀ + l₁ + l₂)) / 2) +
          ((fockForm _ (realImage l₀) z₀ + fockForm _ (realImage l₀) (realImage l₀) / 2) +
            (fockForm _ (realImage l₁) z₁ + fockForm _ (realImage l₁) (realImage l₁) / 2) +
            (fockForm _ (realImage l₂) z₂ + fockForm _ (realImage l₂) (realImage l₂) / 2))) := by
        simp only [Complex.exp_add]; ring
    _ = _ := by
        rw [hsemi_inv, hexp_eq]
        simp only [Complex.exp_add]; ring

/-- **Exact `ahMultiplier` Rosati identity for self-adjoint `b : 𝓞 k` (G2 complex periodicity):**
for any `b : 𝓞 k` (automatically `star b = b`), `l₀, l₁ ∈ idealLattice (P.E s) Unit`, and
`z₀, z₁ : P.Φ s × Unit → ℂ`, the Poincaré Rosati ratio of `ahMultiplier` cancels identically! -/
theorem ahMultiplier_rosati_eq {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (b : 𝓞 k)
    {l₀ l₁ : Unit → P.E s} (h₀ : l₀ ∈ idealLattice (P.E s) Unit) (h₁ : l₁ ∈ idealLattice (P.E s) Unit)
    (z₀ z₁ : P.Φ s × Unit → ℂ) :
    let bE : P.E s := algebraMap k (P.E s) (b : k)
    VacuumDescent.ahMultiplier (bE • l₀ + l₁) (VacuumDescent.cmDiag bE z₀ + z₁) *
        VacuumDescent.ahMultiplier l₀ z₀ * VacuumDescent.ahMultiplier (bE • l₁) (VacuumDescent.cmDiag bE z₁) =
      VacuumDescent.ahMultiplier (l₀ + bE • l₁) (z₀ + VacuumDescent.cmDiag bE z₁) *
        VacuumDescent.ahMultiplier (bE • l₀) (VacuumDescent.cmDiag bE z₀) * VacuumDescent.ahMultiplier l₁ z₁ := by
  intro bE
  have hb_star : star bE = bE := by
    let τ₀ : P.Φ s := P.basePlaceE s
    apply (Φ τ₀).injective
    rw [map_star_complex]
    have h1 : Φ τ₀ bE = (P.placeRow s τ₀).embedding (b : k) := by
      dsimp only [bE]
      rw [P.placeRow_embedding s τ₀, RingHom.comp_apply]
    rw [h1]
    exact RingHom.congr_fun
      (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal (P.placeRow s τ₀).embedding))
      (b : k)
  have hb_mem (l : Unit → P.E s) (hl : l ∈ idealLattice (P.E s) Unit) :
      bE • l ∈ idealLattice (P.E s) Unit := by
    intro u
    have hlu : finiteImage l u ∈ Ô (P.E s) := hl u
    let bO : 𝓞 (P.E s) := algebraMap (𝓞 k) (𝓞 (P.E s)) b
    have hb_int : algebraMap (P.E s) (𝔸f (P.E s)) bE ∈ Ô (P.E s) :=
      algebraMap_mem_Ô.2 bO.isIntegral_coe
    have h1 : finiteImage (bE • l) u = algebraMap (P.E s) (𝔸f (P.E s)) bE * finiteImage l u := by
      ext v; simp [finiteImage, Pi.smul_apply, smul_eq_mul]; ring
    change finiteImage (bE • l) u ∈ Ô (P.E s)
    rw [h1]
    exact (Ô (P.E s)).mul_mem hb_int hlu
  have hsem (x y : Unit → P.E s) (hx : x ∈ idealLattice (P.E s) Unit) (hy : y ∈ idealLattice (P.E s) Unit) :
      semichar (finiteImage (x + y)) =
        semichar (finiteImage x) * semichar (finiteImage y) *
          (finHeisenberg (P.E s) Unit).β (finiteImage x) (finiteImage y) := by
    have h_one : selfDualAddChar (P.E s) (star traceOneAdele * star (finiteImage y) ⬝ᵥ finiteImage x) = 1 :=
      selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem)
        (star_dotProduct_mem hx hy))
    have h1 := semichar_add (finiteImage x) (finiteImage y)
    rw [h_one, one_mul] at h1
    have hadd : finiteImage (x + y) = finiteImage x + finiteImage y := map_add finiteImage x y
    rw [hadd, ← h1]
  have hβ_ros :
      (finHeisenberg (P.E s) Unit).β (finiteImage (bE • l₀)) (finiteImage l₁) =
        (finHeisenberg (P.E s) Unit).β (finiteImage l₀) (finiteImage (bE • l₁)) := by
    simp only [finHeisenberg, dotProduct, Finset.univ_unique, Finset.sum_singleton]
    congr 1
    have hstar_bA : star (algebraMap (P.E s) (𝔸f (P.E s)) bE) = algebraMap (P.E s) (𝔸f (P.E s)) bE := by
      rw [star_algebraMap_finAdele, hb_star]
    have h1 : finiteImage (bE • l₀) default = algebraMap (P.E s) (𝔸f (P.E s)) bE * finiteImage l₀ default := by
      ext v; simp [finiteImage, Pi.smul_apply, smul_eq_mul]; ring
    have h2 : finiteImage (bE • l₁) default = algebraMap (P.E s) (𝔸f (P.E s)) bE * finiteImage l₁ default := by
      ext v; simp [finiteImage, Pi.smul_apply, smul_eq_mul]; ring
    rw [Pi.star_apply, Pi.star_apply, h1, h2, star_mul', hstar_bA]
    ring
  have hsem_ros :
      semichar (finiteImage (bE • l₀ + l₁)) * semichar (finiteImage l₀) * semichar (finiteImage (bE • l₁)) =
        semichar (finiteImage (l₀ + bE • l₁)) * semichar (finiteImage (bE • l₀)) * semichar (finiteImage l₁) := by
    rw [hsem (bE • l₀) l₁ (hb_mem l₀ h₀) h₁, hsem l₀ (bE • l₁) h₀ (hb_mem l₁ h₁), hβ_ros]
    ring
  have hsemi_inv :
      (semichar (finiteImage (bE • l₀ + l₁)))⁻¹ * (semichar (finiteImage l₀))⁻¹ *
          (semichar (finiteImage (bE • l₁)))⁻¹ =
        (semichar (finiteImage (l₀ + bE • l₁)))⁻¹ * (semichar (finiteImage (bE • l₀)))⁻¹ *
          (semichar (finiteImage l₁))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← mul_inv, ← mul_inv, hsem_ros]
  have hreal_b (q : P.Φ s × Unit) : star (Φ q.1 bE) = Φ q.1 bE := by
    rw [← map_star_complex, hb_star]
  have hreal_add (x y : Unit → P.E s) : realImage (x + y) = realImage x + realImage y := by
    ext q; simp [realImage_apply, add_div]
  have hexp_eq :
      (fockForm _ (realImage (bE • l₀ + l₁)) (VacuumDescent.cmDiag bE z₀ + z₁) +
          fockForm _ (realImage (bE • l₀ + l₁)) (realImage (bE • l₀ + l₁)) / 2) +
        (fockForm _ (realImage l₀) z₀ + fockForm _ (realImage l₀) (realImage l₀) / 2) +
        (fockForm _ (realImage (bE • l₁)) (VacuumDescent.cmDiag bE z₁) +
          fockForm _ (realImage (bE • l₁)) (realImage (bE • l₁)) / 2) =
      (fockForm _ (realImage (l₀ + bE • l₁)) (z₀ + VacuumDescent.cmDiag bE z₁) +
          fockForm _ (realImage (l₀ + bE • l₁)) (realImage (l₀ + bE • l₁)) / 2) +
        (fockForm _ (realImage (bE • l₀)) (VacuumDescent.cmDiag bE z₀) +
          fockForm _ (realImage (bE • l₀)) (realImage (bE • l₀)) / 2) +
        (fockForm _ (realImage l₁) z₁ + fockForm _ (realImage l₁) (realImage l₁) / 2) := by
    simp only [hreal_add, ← VacuumDescent.cmDiag_realImage, fockForm_apply, dotProduct,
      Pi.add_apply, Pi.star_apply, VacuumDescent.cmDiag_apply, star_add, star_mul', hreal_b,
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  unfold VacuumDescent.ahMultiplier
  calc (semichar (finiteImage (bE • l₀ + l₁)))⁻¹ * Complex.exp _ *
        ((semichar (finiteImage l₀))⁻¹ * Complex.exp _) *
        ((semichar (finiteImage (bE • l₁)))⁻¹ * Complex.exp _)
      = ((semichar (finiteImage (bE • l₀ + l₁)))⁻¹ * (semichar (finiteImage l₀))⁻¹ *
          (semichar (finiteImage (bE • l₁)))⁻¹) *
        Complex.exp ((fockForm _ (realImage (bE • l₀ + l₁)) (VacuumDescent.cmDiag bE z₀ + z₁) +
            fockForm _ (realImage (bE • l₀ + l₁)) (realImage (bE • l₀ + l₁)) / 2) +
          (fockForm _ (realImage l₀) z₀ + fockForm _ (realImage l₀) (realImage l₀) / 2) +
          (fockForm _ (realImage (bE • l₁)) (VacuumDescent.cmDiag bE z₁) +
            fockForm _ (realImage (bE • l₁)) (realImage (bE • l₁)) / 2)) := by
        simp only [Complex.exp_add]; ring
    _ = _ := by
        rw [hsemi_inv, hexp_eq]
        simp only [Complex.exp_add]; ring

/-- Every origin disk `D₀ = C.originDisk x D` automatically factors over `integralBase σ p`
(via `IsTaylorPoint.unique` + injectivity of `embValRing.subtype`). -/
private theorem VacuumDescent.CubicalFibreModel.SignedCharts.originDisk_comp_hom
    {K E X : Type} [Field K] [Field E] [CMType E] [WeilData E] [Fintype X]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M E)
    (x : (X → ℂ) → (InfinitePlace E × Unit → ℂ)) (hx : AnalyticAt ℂ x 0)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p
      (fun z ↦ (C.integralChartPoint (p := p) (x z)).left)) :
    (C.originDisk x D).point ≫ M.group.hom =
      specMap (MvPowerSeries.C (σ := X) (R := embValRing (p := p))) ≫
        VacuumDescent.CubicalFibreModel.integralBase σ p := by
  let p₂ := pullback.snd M.group.hom (VacuumDescent.CubicalFibreModel.integralBase σ p)
  have h1 : (C.originDisk x D).point ≫ M.group.hom =
      (D.point ≫ p₂) ≫ VacuumDescent.CubicalFibreModel.integralBase σ p := by
    change (D.point ≫ pullback.fst _ _) ≫ M.group.hom = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  rw [h1]
  congr 1
  have hhol : HolomorphicAt (fun z : X → ℂ ↦ (C.integralChartPoint (p := p) (x z)).left) 0 :=
    C.holomorphicAt_integralChartPoint x hx
  have hDt := integralMarkedDisk_isTaylorPoint D hhol
  have ht1 : New.MarkedFrame.IsTaylorPoint (fun _ : X → ℂ ↦ specMap (embValRing (p := p)).subtype)
      (specMap (MvPowerSeries.map (σ := X) embValRing.subtype) ≫ (D.point ≫ p₂)) := by
    rw [← Category.assoc]
    have hcomp := hDt.comp_hom p₂
    have hfn : (fun z : X → ℂ ↦ (C.integralChartPoint (p := p) (x z)).left ≫ p₂) =
        fun _ ↦ specMap (embValRing (p := p)).subtype := funext fun z ↦ pullback.lift_snd _ _ _
    rwa [hfn] at hcomp
  have ht2 : New.MarkedFrame.IsTaylorPoint (fun _ : X → ℂ ↦ specMap (embValRing (p := p)).subtype)
      (specMap (MvPowerSeries.C (σ := X) (R := ℂ)) ≫ specMap (embValRing (p := p)).subtype) := by
    intro U hU
    refine ⟨hU.comp _, fun g hg v ↦ ?_⟩
    rw [hg (CommRingCat.ofHom (MvPowerSeries.C (σ := X) (R := ℂ))) _ hU]
    change rename (fun _ ↦ ()) (rescale v (MvPowerSeries.C (g (CommRingCat.of ℂ) _))) =
      taylorAtZero (fun _ : ℂ ↦ g (CommRingCat.of ℂ) _)
    rw [rescale_eq_subst, subst_C, rename_C, taylorAtZero_const]; rfl
  have heq_C : specMap (MvPowerSeries.map (σ := X) embValRing.subtype) ≫ (D.point ≫ p₂) =
      specMap (MvPowerSeries.map (σ := X) embValRing.subtype) ≫
        specMap (MvPowerSeries.C (σ := X) (R := embValRing (p := p))) := by
    refine (ht1.unique ht2).trans ?_
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply Spec.map_inj.mpr; apply CommRingCat.hom_ext; ext a; simp
  -- Cancel the epimorphism `specMap (MvPowerSeries.map embValRing.subtype)` using `Spec.map_inj`!
  obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of (embValRing (p := p)) ⟶
      CommRingCat.of (MvPowerSeries X (embValRing (p := p))), Spec.map φ = D.point ≫ p₂ :=
    ⟨Spec.preimage (D.point ≫ p₂), Spec.map_preimage _⟩
  rw [← hφ] at heq_C ⊢
  rw [← Spec.map_comp, ← Spec.map_comp] at heq_C
  have hring := Spec.map_inj.mp heq_C
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  refine RingHom.ext fun a ↦ ?_
  have h1 := congrArg (fun f ↦ f.hom a) hring
  change (MvPowerSeries.map embValRing.subtype) (φ.hom a) =
      (MvPowerSeries.map embValRing.subtype) (MvPowerSeries.C a) at h1
  ext d
  have h2 := congrArg (MvPowerSeries.coeff d) h1
  rw [coeff_map, coeff_map] at h2
  exact h2

/-- Step 1–2 of G2: complex constancy of the global Rosati frame on `M.group ⊗ M.group`
for self-adjoint `b : 𝓞 k`. -/
private theorem VacuumDescent.CubicalFibreModel.SignedCharts.rosati_basis_const
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [ModuleObj (𝓞 k) M.group]
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (h_cm : ∀ (b : 𝓞 k) (z : P.Φ s × Unit → ℂ),
      C.point z ≫ (b • 𝟙 M.group).left =
        C.point (VacuumDescent.cmDiag (algebraMap k (P.E s) (b : k)) z))
    (hrosati : ∀ b : 𝓞 k,
      let π₀ := CartesianMonoidalCategory.fst M.group M.group
      let π₁ := CartesianMonoidalCategory.snd M.group M.group
      M.line.picClass.pairing (b • π₀) π₁ = M.line.picClass.pairing π₀ (b • π₁))
    (b : 𝓞 k) :
    let bE : P.E s := algebraMap k (P.E s) (b : k)
    let π₀ := CartesianMonoidalCategory.fst M.group M.group
    let π₁ := CartesianMonoidalCategory.snd M.group M.group
    let L₁ := ((M.line.pull (b • π₀ + π₁).left).mul (M.line.pull π₀.left)).mul (M.line.pull (b • π₁).left)
    let L₂ := ((M.line.pull (π₀ + b • π₁).left).mul (M.line.pull (b • π₀).left)).mul (M.line.pull π₁.left)
    ∃ (f_ros : ((M.chart × M.chart) × M.chart) × ((M.chart × M.chart) × M.chart) →
        PointFn (M.group ⊗ M.group).left) (c_ros : ℂ),
      (L₁.mul L₂.inv).IsFrame f_ros ∧
      ∀ (z₀ z₁ : P.Φ s × Unit → ℂ) (i₁ i₂ i₃ j₁ j₂ j₃ : M.chart),
        LandsIn (C.point (VacuumDescent.cmDiag bE z₀ + z₁)) (M.line.opens i₁) →
        LandsIn (C.point z₀) (M.line.opens i₂) →
        LandsIn (C.point (VacuumDescent.cmDiag bE z₁)) (M.line.opens i₃) →
        LandsIn (C.point (z₀ + VacuumDescent.cmDiag bE z₁)) (M.line.opens j₁) →
        LandsIn (C.point (VacuumDescent.cmDiag bE z₀)) (M.line.opens j₂) →
        LandsIn (C.point z₁) (M.line.opens j₃) →
        (C.basis (VacuumDescent.cmDiag bE z₀ + z₁) i₁ * C.basis z₀ i₂ *
            C.basis (VacuumDescent.cmDiag bE z₁) i₃) *
          f_ros (((i₁, i₂), i₃), ((j₁, j₂), j₃)) _
            (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁)).left =
        c_ros * (C.basis (z₀ + VacuumDescent.cmDiag bE z₁) j₁ *
            C.basis (VacuumDescent.cmDiag bE z₀) j₂ * C.basis z₁ j₃) := by
  classical
  let bE : P.E s := algebraMap k (P.E s) (b : k)
  let π₀ := CartesianMonoidalCategory.fst M.group M.group
  let π₁ := CartesianMonoidalCategory.snd M.group M.group
  let L₁ := ((M.line.pull (b • π₀ + π₁).left).mul (M.line.pull π₀.left)).mul (M.line.pull (b • π₁).left)
  let L₂ := ((M.line.pull (π₀ + b • π₁).left).mul (M.line.pull (b • π₀).left)).mul (M.line.pull π₁.left)
  have hcls : L₁.picClass = L₂.picClass := by
    have hr := hrosati b
    simp only [L₁, L₂, New.LineBundle.picClass_mul, ← New.Pic.pull_picClass]
    simp only [New.Pic.pairing, New.Pic.atPoint] at hr
    linear_combination (norm := module) hr
  obtain ⟨f_ros, hf_ros⟩ := New.LineBundle.picClass_eq_iff.mp hcls
  let pt2 (z₀ z₁ : P.Φ s × Unit → ℂ) : Spec (CommRingCat.of ℂ) ⟶ (M.group ⊗ M.group).left :=
    (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁)).left
  have hpt_add (z₀ z₁ : P.Φ s × Unit → ℂ) :
      pt2 z₀ z₁ ≫ (b • π₀ + π₁).left = C.point (VacuumDescent.cmDiag bE z₀ + z₁) := by
    change (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁) ≫ (b • π₀ + π₁)).left = _
    rw [comp_add, ModuleObj.comp_smul, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd]
    have h1 : b • C.expMap z₀ = C.expMap (VacuumDescent.cmDiag bE z₀) := by
      apply Over.OverMorphism.ext
      have h2 := h_cm b z₀
      change (C.expMap z₀ ≫ (b • 𝟙 M.group)).left = _ at h2
      simpa [ModuleObj.comp_smul, Category.comp_id] using h2
    rw [h1, ← map_add]
  have hpt_add' (z₀ z₁ : P.Φ s × Unit → ℂ) :
      pt2 z₀ z₁ ≫ (π₀ + b • π₁).left = C.point (z₀ + VacuumDescent.cmDiag bE z₁) := by
    change (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁) ≫ (π₀ + b • π₁)).left = _
    rw [comp_add, ModuleObj.comp_smul, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd]
    have h1 : b • C.expMap z₁ = C.expMap (VacuumDescent.cmDiag bE z₁) := by
      apply Over.OverMorphism.ext
      have h2 := h_cm b z₁
      change (C.expMap z₁ ≫ (b • 𝟙 M.group)).left = _ at h2
      simpa [ModuleObj.comp_smul, Category.comp_id] using h2
    rw [h1, ← map_add]
  have hpt_b0 (z₀ z₁ : P.Φ s × Unit → ℂ) :
      pt2 z₀ z₁ ≫ (b • π₀).left = C.point (VacuumDescent.cmDiag bE z₀) := by
    change (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁) ≫ (b • π₀)).left = _
    rw [ModuleObj.comp_smul, CartesianMonoidalCategory.lift_fst]
    have h2 := h_cm b z₀
    change (C.expMap z₀ ≫ (b • 𝟙 M.group)).left = _ at h2
    simpa [ModuleObj.comp_smul, Category.comp_id] using h2
  have hpt_b1 (z₀ z₁ : P.Φ s × Unit → ℂ) :
      pt2 z₀ z₁ ≫ (b • π₁).left = C.point (VacuumDescent.cmDiag bE z₁) := by
    change (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁) ≫ (b • π₁)).left = _
    rw [ModuleObj.comp_smul, CartesianMonoidalCategory.lift_snd]
    have h2 := h_cm b z₁
    change (C.expMap z₁ ≫ (b • 𝟙 M.group)).left = _ at h2
    simpa [ModuleObj.comp_smul, Category.comp_id] using h2
  have hpt_0 (z₀ z₁ : P.Φ s × Unit → ℂ) : pt2 z₀ z₁ ≫ π₀.left = C.point z₀ :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst _ _)
  have hpt_1 (z₀ z₁ : P.Φ s × Unit → ℂ) : pt2 z₀ z₁ ≫ π₁.left = C.point z₁ :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd _ _)
  have hros_basis :
      ∃ c_ros : ℂ, ∀ (z₀ z₁ : P.Φ s × Unit → ℂ) (i₁ i₂ i₃ j₁ j₂ j₃ : M.chart),
        LandsIn (C.point (VacuumDescent.cmDiag bE z₀ + z₁)) (M.line.opens i₁) →
        LandsIn (C.point z₀) (M.line.opens i₂) →
        LandsIn (C.point (VacuumDescent.cmDiag bE z₁)) (M.line.opens i₃) →
        LandsIn (C.point (z₀ + VacuumDescent.cmDiag bE z₁)) (M.line.opens j₁) →
        LandsIn (C.point (VacuumDescent.cmDiag bE z₀)) (M.line.opens j₂) →
        LandsIn (C.point z₁) (M.line.opens j₃) →
        (C.basis (VacuumDescent.cmDiag bE z₀ + z₁) i₁ * C.basis z₀ i₂ *
            C.basis (VacuumDescent.cmDiag bE z₁) i₃) *
          f_ros (((i₁, i₂), i₃), ((j₁, j₂), j₃)) _ (pt2 z₀ z₁) =
        c_ros * (C.basis (z₀ + VacuumDescent.cmDiag bE z₁) j₁ *
            C.basis (VacuumDescent.cmDiag bE z₀) j₂ * C.basis z₁ j₃) := by
    choose J hJ using fun z : P.Φ s × Unit → ℂ ↦ M.line.exists_landsIn (C.point z)
    have hflands {z₀ z₁ : P.Φ s × Unit → ℂ} {i₁ i₂ i₃ j₁ j₂ j₃ : M.chart}
        (hi₁ : LandsIn (C.point (VacuumDescent.cmDiag bE z₀ + z₁)) (M.line.opens i₁))
        (hi₂ : LandsIn (C.point z₀) (M.line.opens i₂))
        (hi₃ : LandsIn (C.point (VacuumDescent.cmDiag bE z₁)) (M.line.opens i₃))
        (hj₁ : LandsIn (C.point (z₀ + VacuumDescent.cmDiag bE z₁)) (M.line.opens j₁))
        (hj₂ : LandsIn (C.point (VacuumDescent.cmDiag bE z₀)) (M.line.opens j₂))
        (hj₃ : LandsIn (C.point z₁) (M.line.opens j₃)) :
        LandsIn (pt2 z₀ z₁) ((L₁.mul L₂.inv).opens (((i₁, i₂), i₃), ((j₁, j₂), j₃))) :=
      landsIn_inf.mpr
        ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_preimage.mpr (hpt_add z₀ z₁ ▸ hi₁),
          landsIn_preimage.mpr (hpt_0 z₀ z₁ ▸ hi₂)⟩, landsIn_preimage.mpr (hpt_b1 z₀ z₁ ▸ hi₃)⟩,
        landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_preimage.mpr (hpt_add' z₀ z₁ ▸ hj₁),
          landsIn_preimage.mpr (hpt_b0 z₀ z₁ ▸ hj₂)⟩, landsIn_preimage.mpr (hpt_1 z₀ z₁ ▸ hj₃)⟩⟩
    let fn (z₀ z₁ : P.Φ s × Unit → ℂ) (i₁ i₂ i₃ j₁ j₂ j₃ : M.chart) : ℂ :=
      (C.basis (VacuumDescent.cmDiag bE z₀ + z₁) i₁ * C.basis z₀ i₂ *
          C.basis (VacuumDescent.cmDiag bE z₁) i₃) *
        f_ros (((i₁, i₂), i₃), ((j₁, j₂), j₃)) _ (pt2 z₀ z₁) /
        (C.basis (z₀ + VacuumDescent.cmDiag bE z₁) j₁ *
          C.basis (VacuumDescent.cmDiag bE z₀) j₂ * C.basis z₁ j₃)
    let G (z₀ z₁ : P.Φ s × Unit → ℂ) : ℂ :=
      fn z₀ z₁ (J (VacuumDescent.cmDiag bE z₀ + z₁)) (J z₀) (J (VacuumDescent.cmDiag bE z₁))
        (J (z₀ + VacuumDescent.cmDiag bE z₁)) (J (VacuumDescent.cmDiag bE z₀)) (J z₁)
    have hG (z₀ z₁ : P.Φ s × Unit → ℂ) (i₁ i₂ i₃ j₁ j₂ j₃ : M.chart)
        (hi₁ : LandsIn (C.point (VacuumDescent.cmDiag bE z₀ + z₁)) (M.line.opens i₁))
        (hi₂ : LandsIn (C.point z₀) (M.line.opens i₂))
        (hi₃ : LandsIn (C.point (VacuumDescent.cmDiag bE z₁)) (M.line.opens i₃))
        (hj₁ : LandsIn (C.point (z₀ + VacuumDescent.cmDiag bE z₁)) (M.line.opens j₁))
        (hj₂ : LandsIn (C.point (VacuumDescent.cmDiag bE z₀)) (M.line.opens j₂))
        (hj₃ : LandsIn (C.point z₁) (M.line.opens j₃)) :
        G z₀ z₁ = fn z₀ z₁ i₁ i₂ i₃ j₁ j₂ j₃ := by
      have hframe := hf_ros.1.2 _ _ _ _
        (hflands (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _))
        (hflands hi₁ hi₂ hi₃ hj₁ hj₂ hj₃)
      have ht₁ := C.transition _ (J _) i₁ (hJ _) hi₁
      have ht₂ := C.transition _ (J _) i₂ (hJ _) hi₂
      have ht₃ := C.transition _ (J _) i₃ (hJ _) hi₃
      have hu₁ := C.transition _ j₁ (J _) hj₁ (hJ _)
      have hu₂ := C.transition _ j₂ (J _) hj₂ (hJ _)
      have hu₃ := C.transition _ j₃ (J _) hj₃ (hJ _)
      simp only [L₁, L₂, New.LineBundle.mul_transition, New.LineBundle.inv_transition,
        New.LineBundle.pull_transition, Pi.mul_apply, New.PointFn.pull,
        hpt_add, hpt_add', hpt_b0, hpt_b1, hpt_0, hpt_1] at hframe
      have hne1 : C.basis (z₀ + VacuumDescent.cmDiag bE z₁) (J _) *
          C.basis (VacuumDescent.cmDiag bE z₀) (J _) * C.basis z₁ (J _) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (C.nonzero _ _ (hJ _)) (C.nonzero _ _ (hJ _))) (C.nonzero _ _ (hJ _))
      have hne2 : C.basis (z₀ + VacuumDescent.cmDiag bE z₁) j₁ *
          C.basis (VacuumDescent.cmDiag bE z₀) j₂ * C.basis z₁ j₃ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (C.nonzero _ _ hj₁) (C.nonzero _ _ hj₂)) (C.nonzero _ _ hj₃)
      apply (div_eq_div_iff hne1 hne2).mpr
      rw [hframe, ← ht₁, ← ht₂, ← ht₃, ← hu₁, ← hu₂, ← hu₃]
      ring
    have hdiff_left (z₁ : P.Φ s × Unit → ℂ) : Differentiable ℂ (fun z₀ ↦ G z₀ z₁) := by
      intro z₀
      have hhol_pt : HolomorphicAt (fun w ↦ pt2 w z₁) z₀ :=
        holomorphicAt_pair_over_spec
          (fun U f hf hU ↦ C.holomorphic z₀ hf hU)
          (fun U f hf hU ↦ ⟨Filter.Eventually.of_forall fun _ ↦ hU, analyticAt_const⟩)
      have hlands := hflands (hJ (VacuumDescent.cmDiag bE z₀ + z₁)) (hJ z₀)
        (hJ (VacuumDescent.cmDiag bE z₁)) (hJ (z₀ + VacuumDescent.cmDiag bE z₁))
        (hJ (VacuumDescent.cmDiag bE z₀)) (hJ z₁)
      obtain ⟨hnear, ha_an⟩ := hhol_pt (hf_ros.1.1 _) hlands
      let Lb : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
        ContinuousLinearMap.pi fun q ↦ Φ q.1 bE • ContinuousLinearMap.proj q
      have hLb_eq (w : P.Φ s × Unit → ℂ) : Lb w = VacuumDescent.cmDiag bE w := rfl
      have h_a1 : AnalyticAt ℂ (fun w ↦ VacuumDescent.cmDiag bE w + z₁) z₀ :=
        (Lb.analyticAt z₀).add analyticAt_const
      have h_a2 : AnalyticAt ℂ (fun w ↦ w + VacuumDescent.cmDiag bE z₁) z₀ :=
        (analyticAt_id (𝕜 := ℂ) (z := z₀)).add analyticAt_const
      have hne_d : C.basis (z₀ + VacuumDescent.cmDiag bE z₁) (J _) *
          C.basis (VacuumDescent.cmDiag bE z₀) (J _) * C.basis z₁ (J _) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (C.nonzero _ _ (hJ _)) (C.nonzero _ _ (hJ _))) (C.nonzero _ _ (hJ _))
      have hd : DifferentiableAt ℂ (fun w ↦ fn w z₁
          (J (VacuumDescent.cmDiag bE z₀ + z₁)) (J z₀) (J (VacuumDescent.cmDiag bE z₁))
          (J (z₀ + VacuumDescent.cmDiag bE z₁)) (J (VacuumDescent.cmDiag bE z₀)) (J z₁)) z₀ :=
        (((((C.analytic _ _ (hJ _)).comp h_a1).mul (C.analytic _ _ (hJ _))).mul analyticAt_const).mul ha_an
          |>.div ((((C.analytic _ _ (hJ _)).comp h_a2).mul ((C.analytic _ _ (hJ _)).comp (Lb.analyticAt z₀))).mul
            analyticAt_const) hne_d).differentiableAt
      apply hd.congr_of_eventuallyEq
      filter_upwards [hnear] with w hw
      obtain ⟨hL1, hL2⟩ := landsIn_inf.mp hw
      obtain ⟨hL1a, hL1b⟩ := landsIn_inf.mp hL1
      obtain ⟨hL1aa, hL1ab⟩ := landsIn_inf.mp hL1a
      obtain ⟨hL2a, hL2b⟩ := landsIn_inf.mp hL2
      obtain ⟨hL2aa, hL2ab⟩ := landsIn_inf.mp hL2a
      exact hG w z₁ _ _ _ _ _ _
        (hpt_add w z₁ ▸ landsIn_preimage.mp hL1aa)
        (hpt_0 w z₁ ▸ landsIn_preimage.mp hL1ab)
        (hpt_b1 w z₁ ▸ landsIn_preimage.mp hL1b)
        (hpt_add' w z₁ ▸ landsIn_preimage.mp hL2aa)
        (hpt_b0 w z₁ ▸ landsIn_preimage.mp hL2ab)
        (hpt_1 w z₁ ▸ landsIn_preimage.mp hL2b)
    have hdiff_right (z₀ : P.Φ s × Unit → ℂ) : Differentiable ℂ (fun z₁ ↦ G z₀ z₁) := by
      intro z₁
      have hhol_pt : HolomorphicAt (fun w ↦ pt2 z₀ w) z₁ :=
        holomorphicAt_pair_over_spec
          (fun U f hf hU ↦ ⟨Filter.Eventually.of_forall fun _ ↦ hU, analyticAt_const⟩)
          (fun U f hf hU ↦ C.holomorphic z₁ hf hU)
      have hlands := hflands (hJ (VacuumDescent.cmDiag bE z₀ + z₁)) (hJ z₀)
        (hJ (VacuumDescent.cmDiag bE z₁)) (hJ (z₀ + VacuumDescent.cmDiag bE z₁))
        (hJ (VacuumDescent.cmDiag bE z₀)) (hJ z₁)
      obtain ⟨hnear, ha_an⟩ := hhol_pt (hf_ros.1.1 _) hlands
      let Lb : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
        ContinuousLinearMap.pi fun q ↦ Φ q.1 bE • ContinuousLinearMap.proj q
      have h_a1 : AnalyticAt ℂ (fun w ↦ VacuumDescent.cmDiag bE z₀ + w) z₁ :=
        analyticAt_const.add (analyticAt_id (𝕜 := ℂ) (z := z₁))
      have h_a2 : AnalyticAt ℂ (fun w ↦ z₀ + VacuumDescent.cmDiag bE w) z₁ :=
        analyticAt_const.add (Lb.analyticAt z₁)
      have hne_d : C.basis (z₀ + VacuumDescent.cmDiag bE z₁) (J _) *
          C.basis (VacuumDescent.cmDiag bE z₀) (J _) * C.basis z₁ (J _) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (C.nonzero _ _ (hJ _)) (C.nonzero _ _ (hJ _))) (C.nonzero _ _ (hJ _))
      have hd : DifferentiableAt ℂ (fun w ↦ fn z₀ w
          (J (VacuumDescent.cmDiag bE z₀ + z₁)) (J z₀) (J (VacuumDescent.cmDiag bE z₁))
          (J (z₀ + VacuumDescent.cmDiag bE z₁)) (J (VacuumDescent.cmDiag bE z₀)) (J z₁)) z₁ :=
        (((((C.analytic _ _ (hJ _)).comp h_a1).mul analyticAt_const).mul
          ((C.analytic _ _ (hJ _)).comp (Lb.analyticAt z₁))).mul ha_an
          |>.div ((((C.analytic _ _ (hJ _)).comp h_a2).mul analyticAt_const).mul
            (C.analytic _ _ (hJ _))) hne_d).differentiableAt
      apply hd.congr_of_eventuallyEq
      filter_upwards [hnear] with w hw
      obtain ⟨hL1, hL2⟩ := landsIn_inf.mp hw
      obtain ⟨hL1a, hL1b⟩ := landsIn_inf.mp hL1
      obtain ⟨hL1aa, hL1ab⟩ := landsIn_inf.mp hL1a
      obtain ⟨hL2a, hL2b⟩ := landsIn_inf.mp hL2
      obtain ⟨hL2aa, hL2ab⟩ := landsIn_inf.mp hL2a
      exact hG z₀ w _ _ _ _ _ _
        (hpt_add z₀ w ▸ landsIn_preimage.mp hL1aa)
        (hpt_0 z₀ w ▸ landsIn_preimage.mp hL1ab)
        (hpt_b1 z₀ w ▸ landsIn_preimage.mp hL1b)
        (hpt_add' z₀ w ▸ landsIn_preimage.mp hL2aa)
        (hpt_b0 z₀ w ▸ landsIn_preimage.mp hL2ab)
        (hpt_1 z₀ w ▸ landsIn_preimage.mp hL2b)
    have hper_both (l₀ l₁ : Unit → P.E s) (hl₀ : l₀ ∈ idealLattice (P.E s) Unit)
        (hl₁ : l₁ ∈ idealLattice (P.E s) Unit) (z₀ z₁ : P.Φ s × Unit → ℂ) :
        G (z₀ + realImage l₀) (z₁ + realImage l₁) = G z₀ z₁ := by
      have hb_mem (l : Unit → P.E s) (hl : l ∈ idealLattice (P.E s) Unit) :
          bE • l ∈ idealLattice (P.E s) Unit := by
        intro u
        let bO : 𝓞 (P.E s) := algebraMap (𝓞 k) (𝓞 (P.E s)) b
        have hb_int : algebraMap (P.E s) (𝔸f (P.E s)) bE ∈ Ô (P.E s) :=
          algebraMap_mem_Ô.2 bO.isIntegral_coe
        have h1 : finiteImage (bE • l) u = algebraMap (P.E s) (𝔸f (P.E s)) bE * finiteImage l u := by
          ext v; simp [finiteImage, Pi.smul_apply, smul_eq_mul]; ring
        change finiteImage (bE • l) u ∈ Ô (P.E s)
        rw [h1]; exact (Ô (P.E s)).mul_mem hb_int (hl u)
      have hreal_add (x y : Unit → P.E s) : realImage (x + y) = realImage x + realImage y := by
        ext q; simp [realImage_apply, add_div]
      have hdiag_add (w l : P.Φ s × Unit → ℂ) :
          VacuumDescent.cmDiag bE (w + l) = VacuumDescent.cmDiag bE w + VacuumDescent.cmDiag bE l := by
        ext q; simp [VacuumDescent.cmDiag_apply, mul_add]
      have h1 : VacuumDescent.cmDiag bE (z₀ + realImage l₀) + (z₁ + realImage l₁) =
          (VacuumDescent.cmDiag bE z₀ + z₁) + realImage (bE • l₀ + l₁) := by
        rw [hdiag_add, VacuumDescent.cmDiag_realImage, hreal_add]; abel
      have h2 : (z₀ + realImage l₀) + VacuumDescent.cmDiag bE (z₁ + realImage l₁) =
          (z₀ + VacuumDescent.cmDiag bE z₁) + realImage (l₀ + bE • l₁) := by
        rw [hdiag_add, VacuumDescent.cmDiag_realImage, hreal_add]; abel
      have h3 : VacuumDescent.cmDiag bE (z₀ + realImage l₀) =
          VacuumDescent.cmDiag bE z₀ + realImage (bE • l₀) := by
        rw [hdiag_add, VacuumDescent.cmDiag_realImage]
      have h4 : VacuumDescent.cmDiag bE (z₁ + realImage l₁) =
          VacuumDescent.cmDiag bE z₁ + realImage (bE • l₁) := by
        rw [hdiag_add, VacuumDescent.cmDiag_realImage]
      have hpt_per : pt2 (z₀ + realImage l₀) (z₁ + realImage l₁) = pt2 z₀ z₁ := by
        dsimp only [pt2]
        rw [map_add, map_add, C.period l₀ hl₀, C.period l₁ hl₁, add_zero, add_zero]
      have hp (l : Unit → P.E s) (hl : l ∈ idealLattice (P.E s) Unit) (w : P.Φ s × Unit → ℂ) :
          C.point (w + realImage l) = C.point w := by
        simp [VacuumDescent.CubicalFibreModel.SignedCharts.point, C.period l hl]
      rw [hG (z₀ + realImage l₀) (z₁ + realImage l₁)
          (J (VacuumDescent.cmDiag bE z₀ + z₁)) (J z₀) (J (VacuumDescent.cmDiag bE z₁))
          (J (z₀ + VacuumDescent.cmDiag bE z₁)) (J (VacuumDescent.cmDiag bE z₀)) (J z₁)
          (by rw [h1, hp _ (add_mem (hb_mem _ hl₀) hl₁)]; exact hJ _)
          (by rw [hp _ hl₀]; exact hJ _)
          (by rw [h4, hp _ (hb_mem _ hl₁)]; exact hJ _)
          (by rw [h2, hp _ (add_mem hl₀ (hb_mem _ hl₁))]; exact hJ _)
          (by rw [h3, hp _ (hb_mem _ hl₀)]; exact hJ _)
          (by rw [hp _ hl₁]; exact hJ _),
        hG z₀ z₁ _ _ _ _ _ _ (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _)]
      dsimp only [fn]
      rw [h1, h2, h3, h4, hpt_per,
        C.automorphy _ (add_mem (hb_mem _ hl₀) hl₁) _ _ (hJ _),
        C.automorphy _ hl₀ _ _ (hJ _),
        C.automorphy _ (hb_mem _ hl₁) _ _ (hJ _),
        C.automorphy _ (add_mem hl₀ (hb_mem _ hl₁)) _ _ (hJ _),
        C.automorphy _ (hb_mem _ hl₀) _ _ (hJ _),
        C.automorphy _ hl₁ _ _ (hJ _)]
      have hmul_ah := ahMultiplier_rosati_eq b hl₀ hl₁ z₀ z₁
      have hne_ah : VacuumDescent.ahMultiplier (l₀ + bE • l₁) (z₀ + VacuumDescent.cmDiag bE z₁) *
          VacuumDescent.ahMultiplier (bE • l₀) (VacuumDescent.cmDiag bE z₀) *
          VacuumDescent.ahMultiplier l₁ z₁ ≠ 0 :=
        mul_ne_zero (mul_ne_zero
          (mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _))
          (mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)))
          (mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _))
      have hnum :
          (VacuumDescent.ahMultiplier (bE • l₀ + l₁) (VacuumDescent.cmDiag bE z₀ + z₁) *
              C.basis (VacuumDescent.cmDiag bE z₀ + z₁) (J (VacuumDescent.cmDiag bE z₀ + z₁)) *
            (VacuumDescent.ahMultiplier l₀ z₀ * C.basis z₀ (J z₀)) *
            (VacuumDescent.ahMultiplier (bE • l₁) (VacuumDescent.cmDiag bE z₁) *
              C.basis (VacuumDescent.cmDiag bE z₁) (J (VacuumDescent.cmDiag bE z₁)))) *
            f_ros (((J (VacuumDescent.cmDiag bE z₀ + z₁), J z₀), J (VacuumDescent.cmDiag bE z₁)),
              ((J (z₀ + VacuumDescent.cmDiag bE z₁), J (VacuumDescent.cmDiag bE z₀)), J z₁))
              (CommRingCat.of ℂ) (pt2 z₀ z₁) =
          (VacuumDescent.ahMultiplier (l₀ + bE • l₁) (z₀ + VacuumDescent.cmDiag bE z₁) *
              VacuumDescent.ahMultiplier (bE • l₀) (VacuumDescent.cmDiag bE z₀) *
              VacuumDescent.ahMultiplier l₁ z₁) *
            ((C.basis (VacuumDescent.cmDiag bE z₀ + z₁) (J (VacuumDescent.cmDiag bE z₀ + z₁)) *
              C.basis z₀ (J z₀) *
              C.basis (VacuumDescent.cmDiag bE z₁) (J (VacuumDescent.cmDiag bE z₁))) *
              f_ros (((J (VacuumDescent.cmDiag bE z₀ + z₁), J z₀), J (VacuumDescent.cmDiag bE z₁)),
                ((J (z₀ + VacuumDescent.cmDiag bE z₁), J (VacuumDescent.cmDiag bE z₀)), J z₁))
                (CommRingCat.of ℂ) (pt2 z₀ z₁)) := by
        rw [← hmul_ah]; ring
      have hden :
          VacuumDescent.ahMultiplier (l₀ + bE • l₁) (z₀ + VacuumDescent.cmDiag bE z₁) *
              C.basis (z₀ + VacuumDescent.cmDiag bE z₁) (J (z₀ + VacuumDescent.cmDiag bE z₁)) *
            (VacuumDescent.ahMultiplier (bE • l₀) (VacuumDescent.cmDiag bE z₀) *
              C.basis (VacuumDescent.cmDiag bE z₀) (J (VacuumDescent.cmDiag bE z₀))) *
            (VacuumDescent.ahMultiplier l₁ z₁ * C.basis z₁ (J z₁)) =
          (VacuumDescent.ahMultiplier (l₀ + bE • l₁) (z₀ + VacuumDescent.cmDiag bE z₁) *
              VacuumDescent.ahMultiplier (bE • l₀) (VacuumDescent.cmDiag bE z₀) *
              VacuumDescent.ahMultiplier l₁ z₁) *
            (C.basis (z₀ + VacuumDescent.cmDiag bE z₁) (J (z₀ + VacuumDescent.cmDiag bE z₁)) *
              C.basis (VacuumDescent.cmDiag bE z₀) (J (VacuumDescent.cmDiag bE z₀)) *
              C.basis z₁ (J z₁)) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ hne_ah]
    have hdata : IsAppellHumbert (L := realLattice (P.E s) Unit) 0 1 := by simp [isAppellHumbert_iff]
    have hreal0 : realImage (0 : Unit → P.E s) = 0 := by ext q; simp [realImage_apply]
    have hconst (z₀ z₁ : P.Φ s × Unit → ℂ) : G z₀ z₁ = G 0 0 := by
      have h1 : G z₀ z₁ = G 0 z₁ := by
        have hmem : (fun w ↦ G w z₁) ∈ RealComplexForm.thetaSpace (L := realLattice (P.E s) Unit) 1 0 := by
          refine ⟨hdiff_left z₁, fun l hl w ↦ ?_⟩
          obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
          simpa [hreal0] using hper_both γ 0 hγ (zero_mem _) w z₁
        simpa using hdata.apply_smul_of_nonpos hmem z₀ (by simp) 1
      have h2 : G 0 z₁ = G 0 0 := by
        have hmem : (fun w ↦ G 0 w) ∈ RealComplexForm.thetaSpace (L := realLattice (P.E s) Unit) 1 0 := by
          refine ⟨hdiff_right 0, fun l hl w ↦ ?_⟩
          obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
          simpa [hreal0] using hper_both 0 γ (zero_mem _) hγ 0 w
        simpa using hdata.apply_smul_of_nonpos hmem z₁ (by simp) 1
      exact h1.trans h2
    refine ⟨G 0 0, fun z₀ z₁ i₁ i₂ i₃ j₁ j₂ j₃ hi₁ hi₂ hi₃ hj₁ hj₂ hj₃ ↦ ?_⟩
    have hne : C.basis (z₀ + VacuumDescent.cmDiag bE z₁) j₁ *
        C.basis (VacuumDescent.cmDiag bE z₀) j₂ * C.basis z₁ j₃ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C.nonzero _ _ hj₁) (C.nonzero _ _ hj₂)) (C.nonzero _ _ hj₃)
    exact (div_eq_iff hne).mp ((hG z₀ z₁ i₁ i₂ i₃ j₁ j₂ j₃ hi₁ hi₂ hi₃ hj₁ hj₂ hj₃).symm.trans (hconst z₀ z₁))
  obtain ⟨c_ros, hc_ros⟩ := hros_basis
  exact ⟨f_ros, c_ros, hf_ros, hc_ros⟩

/-- Pure `MvPowerSeries` algebra: extracts `blockAdjointQuotient (blockPairMixed B e) α β = W`
from the 6-factor block-scale Rosati equation on `G := killCompl e B`. -/
private theorem blockAdjointQuotient_eq_of_blockScale_eq
    {R X Y K : Type} [NormedField K] (B : MvPowerSeries R K) (hB : constantCoeff B = 1)
    (e : X ⊕ Y ↪ R) (α β : K) (W : MvPowerSeries (X ⊕ Y) K)
    (hG_eq : let G := killCompl e B
      WildThetaDisc.blockScale α 1 G * WildThetaDisc.blockScale 1 0 G * WildThetaDisc.blockScale 0 β G =
        (WildThetaDisc.blockScale 1 β G * WildThetaDisc.blockScale α 0 G * WildThetaDisc.blockScale 0 1 G) * W) :
    WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B e) α β = W := by
  let G : MvPowerSeries (X ⊕ Y) K := killCompl e B
  have hG1 : constantCoeff G = 1 := by
    change coeff 0 (killCompl e B) = 1
    rw [coeff_killCompl, Finsupp.embDomain_zero]
    exact hB
  have hbs1 (u v : K) : constantCoeff (WildThetaDisc.blockScale u v G) = 1 := by
    change coeff 0 (rescale _ G) = 1
    rw [coeff_rescale, Finsupp.prod_zero_index, one_mul]
    exact hG1
  have hbs_bs (a₁ b₁ a₂ b₂ : K) :
      WildThetaDisc.blockScale a₁ b₁ (WildThetaDisc.blockScale a₂ b₂ G) =
        WildThetaDisc.blockScale (a₁ * a₂) (b₁ * b₂) G := by
    rw [WildThetaDisc.blockScale, WildThetaDisc.blockScale, WildThetaDisc.blockScale, rescale_rescale]
    exact congrArg (fun f ↦ rescale f G) (funext fun z ↦ by cases z <;> simp [Pi.mul_apply, mul_comm])
  have hbpm : WildThetaDisc.blockPairMixed B e =
      G * (WildThetaDisc.blockScale 1 0 G * WildThetaDisc.blockScale 0 1 G).invOfUnit 1 := rfl
  have hscale_inv (u v : K) (F : MvPowerSeries (X ⊕ Y) K) (hF : constantCoeff F = 1) :
      WildThetaDisc.blockScale u v (F.invOfUnit 1) = (WildThetaDisc.blockScale u v F).invOfUnit 1 := by
    have hF' : constantCoeff (WildThetaDisc.blockScale u v F) = 1 := by
      change coeff 0 (rescale _ F) = 1
      rw [coeff_rescale, Finsupp.prod_zero_index, one_mul]; exact hF
    have hmul : WildThetaDisc.blockScale u v F * WildThetaDisc.blockScale u v (F.invOfUnit 1) = 1 := by
      rw [← map_mul, mul_invOfUnit F 1 hF, map_one]
    calc WildThetaDisc.blockScale u v (F.invOfUnit 1)
        = (WildThetaDisc.blockScale u v F).invOfUnit 1 *
            (WildThetaDisc.blockScale u v F * WildThetaDisc.blockScale u v (F.invOfUnit 1)) := by
          rw [← mul_assoc, invOfUnit_mul _ 1 hF', one_mul]
      _ = (WildThetaDisc.blockScale u v F).invOfUnit 1 := by rw [hmul, mul_one]
  have h10_01 : constantCoeff (WildThetaDisc.blockScale 1 0 G * WildThetaDisc.blockScale 0 1 G) = 1 := by
    rw [map_mul, hbs1, hbs1, mul_one]
  have hL_bp : WildThetaDisc.blockScale α 1 (WildThetaDisc.blockPairMixed B e) *
      (WildThetaDisc.blockScale α 0 G * WildThetaDisc.blockScale 0 1 G) =
        WildThetaDisc.blockScale α 1 G := by
    rw [hbpm, map_mul, hscale_inv α 1 _ h10_01, map_mul, hbs_bs, hbs_bs]
    simp only [mul_one, mul_zero]
    rw [mul_assoc, invOfUnit_mul _ 1 (by rw [map_mul, hbs1, hbs1, mul_one]; rfl), mul_one]
  have hR_bp : WildThetaDisc.blockScale 1 β (WildThetaDisc.blockPairMixed B e) *
      (WildThetaDisc.blockScale 1 0 G * WildThetaDisc.blockScale 0 β G) =
        WildThetaDisc.blockScale 1 β G := by
    rw [hbpm, map_mul, hscale_inv 1 β _ h10_01, map_mul, hbs_bs, hbs_bs]
    simp only [mul_one, mul_zero]
    rw [mul_assoc, invOfUnit_mul _ 1 (by rw [map_mul, hbs1, hbs1, mul_one]; rfl), mul_one]
  have hbp1 : constantCoeff (WildThetaDisc.blockScale 1 β (WildThetaDisc.blockPairMixed B e)) = 1 := by
    rw [hbpm, map_mul, hscale_inv 1 β _ h10_01, map_mul]
    have h1 : constantCoeff (WildThetaDisc.blockScale 1 β G) = 1 := hbs1 1 β
    have h2 : constantCoeff ((WildThetaDisc.blockScale 1 β (WildThetaDisc.blockScale 1 0 G) *
        WildThetaDisc.blockScale 1 β (WildThetaDisc.blockScale 0 1 G)).invOfUnit 1) = 1 := by
      rw [hbs_bs, hbs_bs]
      simp only [mul_one, mul_zero]
      have hc1 : constantCoeff (WildThetaDisc.blockScale 1 0 G * WildThetaDisc.blockScale 0 β G) = 1 := by
        rw [map_mul, hbs1, hbs1, mul_one]
      have hm := congrArg constantCoeff (mul_invOfUnit _ 1 hc1)
      rw [map_mul, hc1, one_mul, map_one] at hm
      exact hm
    rw [map_mul, h1, h2, mul_one]
  unfold WildThetaDisc.blockAdjointQuotient
  set Q := WildThetaDisc.blockScale α 1 (WildThetaDisc.blockPairMixed B e) *
    (WildThetaDisc.blockScale 1 β (WildThetaDisc.blockPairMixed B e)).invOfUnit 1
  have hQ_mul : WildThetaDisc.blockScale 1 β (WildThetaDisc.blockPairMixed B e) * Q =
      WildThetaDisc.blockScale α 1 (WildThetaDisc.blockPairMixed B e) := by
    dsimp only [Q]
    rw [mul_left_comm, mul_invOfUnit _ 1 hbp1, mul_one]
  have hDen1 : constantCoeff (WildThetaDisc.blockScale 1 β G *
      WildThetaDisc.blockScale α 0 G * WildThetaDisc.blockScale 0 1 G) = 1 := by
    rw [map_mul, map_mul, hbs1, hbs1, hbs1, mul_one, mul_one]
  have hEQ : (WildThetaDisc.blockScale 1 β G * WildThetaDisc.blockScale α 0 G *
      WildThetaDisc.blockScale 0 1 G) * Q =
      (WildThetaDisc.blockScale 1 β G * WildThetaDisc.blockScale α 0 G *
      WildThetaDisc.blockScale 0 1 G) * W := by
    set A := WildThetaDisc.blockScale 1 β (WildThetaDisc.blockPairMixed B e)
    set C₁ := WildThetaDisc.blockScale 1 0 G * WildThetaDisc.blockScale 0 β G
    set C₂ := WildThetaDisc.blockScale α 0 G * WildThetaDisc.blockScale 0 1 G
    have h1 : (WildThetaDisc.blockScale 1 β G * WildThetaDisc.blockScale α 0 G *
        WildThetaDisc.blockScale 0 1 G) * Q = (A * Q) * C₂ * C₁ := by
      rw [← hR_bp]; dsimp only [A, C₁, C₂]; ring
    rw [h1, hQ_mul]
    have h2 : WildThetaDisc.blockScale α 1 (WildThetaDisc.blockPairMixed B e) * C₂ * C₁ =
        WildThetaDisc.blockScale α 1 G * WildThetaDisc.blockScale 1 0 G * WildThetaDisc.blockScale 0 β G := by
      rw [hL_bp]; dsimp only [C₁]; rw [mul_assoc]
    rw [h2]
    exact hG_eq
  calc Q = (WildThetaDisc.blockScale 1 β G * WildThetaDisc.blockScale α 0 G *
            WildThetaDisc.blockScale 0 1 G).invOfUnit 1 *
          ((WildThetaDisc.blockScale 1 β G * WildThetaDisc.blockScale α 0 G *
            WildThetaDisc.blockScale 0 1 G) * Q) := by
        rw [← mul_assoc, invOfUnit_mul _ 1 hDen1, one_mul]
    _ = (WildThetaDisc.blockScale 1 β G * WildThetaDisc.blockScale α 0 G *
            WildThetaDisc.blockScale 0 1 G).invOfUnit 1 *
          ((WildThetaDisc.blockScale 1 β G * WildThetaDisc.blockScale α 0 G *
            WildThetaDisc.blockScale 0 1 G) * W) := by rw [hEQ]
    _ = W := by rw [← mul_assoc, invOfUnit_mul _ 1 hDen1, one_mul]

private lemma specMap_constantCoeff_comp_C {W A : Type} [CommRing A] :
    specMap (constantCoeff (σ := W) (R := A)) ≫ specMap (MvPowerSeries.C (σ := W) (R := A)) =
      𝟙 (Spec (CommRingCat.of A)) := by
  have h1 : CommRingCat.ofHom (MvPowerSeries.C (σ := W) (R := A)) ≫
      CommRingCat.ofHom (constantCoeff (σ := W) (R := A)) = 𝟙 (CommRingCat.of A) := by
    apply CommRingCat.hom_ext; ext a; simp
  calc specMap (constantCoeff (σ := W) (R := A)) ≫ specMap (MvPowerSeries.C (σ := W) (R := A))
      = Spec.map (CommRingCat.ofHom (MvPowerSeries.C (σ := W) (R := A)) ≫
          CommRingCat.ofHom (constantCoeff (σ := W) (R := A))) := (Spec.map_comp _ _).symm
    _ = Spec.map (𝟙 (CommRingCat.of A)) := by rw [h1]
    _ = 𝟙 (Spec (CommRingCat.of A)) := Spec.map_id _

/-- Pure `ReadsTaylor` composition with a linear combination `c₀ • X_inl + c₁ • X_inr` on `W ⊕ W`. -/
private theorem readsTaylor_subst_lin {W : Type} [Fintype W]
    (F : MvPowerSeries W ℂ) (g : (W → ℂ) → ℂ) (hg : VacuumDescent.CubicalFibreModel.ReadsTaylor F g)
    (c₀ c₁ : W → ℂ) :
    VacuumDescent.CubicalFibreModel.ReadsTaylor
      (F.subst fun q ↦ c₀ q • MvPowerSeries.X (Sum.inl q) + c₁ q • MvPowerSeries.X (Sum.inr q))
      (fun w ↦ g (fun q ↦ c₀ q * w (Sum.inl q) + c₁ q * w (Sum.inr q))) := by
  intro v
  have hline : (fun z : ℂ ↦ g (fun q ↦ c₀ q * (z • v) (Sum.inl q) + c₁ q * (z • v) (Sum.inr q))) =
      fun z : ℂ ↦ g (z • fun q ↦ c₀ q * v (Sum.inl q) + c₁ q * v (Sum.inr q)) := by
    funext z; congr 1; funext q; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hline]
  refine ⟨(hg (fun q ↦ c₀ q * v (Sum.inl q) + c₁ q * v (Sum.inr q))).1, ?_⟩
  rw [← (hg (fun q ↦ c₀ q * v (Sum.inl q) + c₁ q * v (Sum.inr q))).2]
  let u2 : W ⊕ W → Unit := fun _ ↦ ()
  let u1 : W → Unit := fun _ ↦ ()
  let hX2 : HasSubst (MvPowerSeries.X (R := ℂ) ∘ u2) := HasSubst.X_comp u2
  let hX1 : HasSubst (MvPowerSeries.X (R := ℂ) ∘ u1) := HasSubst.X_comp u1
  let hV : HasSubst (v • (MvPowerSeries.X : W ⊕ W → MvPowerSeries (W ⊕ W) ℂ)) := HasSubst.smul_X v
  have hS1 : HasSubst (fun q : W ↦
      c₀ q • (MvPowerSeries.X (Sum.inl q) : MvPowerSeries (W ⊕ W) ℂ) +
      c₁ q • MvPowerSeries.X (Sum.inr q)) :=
    hasSubst_of_constantCoeff_zero fun q ↦ by simp
  have hS2 : HasSubst ((fun q : W ↦ c₀ q * v (Sum.inl q) + c₁ q * v (Sum.inr q)) •
      (MvPowerSeries.X : W → MvPowerSeries W ℂ)) :=
    HasSubst.smul_X (fun q : W ↦ c₀ q * v (Sum.inl q) + c₁ q * v (Sum.inr q))
  have hq_v (q : W) :
      (c₀ q • (MvPowerSeries.X (Sum.inl q) : MvPowerSeries (W ⊕ W) ℂ) +
        c₁ q • MvPowerSeries.X (Sum.inr q)).subst
          (v • (MvPowerSeries.X : W ⊕ W → MvPowerSeries (W ⊕ W) ℂ)) =
      (c₀ q * v (Sum.inl q)) • MvPowerSeries.X (Sum.inl q) +
        (c₁ q * v (Sum.inr q)) • MvPowerSeries.X (Sum.inr q) := by
    rw [← substAlgHom_apply hV, map_add, map_smul, map_smul, substAlgHom_apply, substAlgHom_apply,
      MvPowerSeries.subst_X hV, MvPowerSeries.subst_X hV, Pi.smul_apply', Pi.smul_apply',
      smul_smul, smul_smul]
  have hS1' : HasSubst (fun q : W ↦
      (c₀ q • (MvPowerSeries.X (Sum.inl q) : MvPowerSeries (W ⊕ W) ℂ) +
      c₁ q • MvPowerSeries.X (Sum.inr q)).subst
        (v • (MvPowerSeries.X : W ⊕ W → MvPowerSeries (W ⊕ W) ℂ))) :=
    hasSubst_of_constantCoeff_zero fun q ↦ by rw [hq_v q]; simp
  change rename u2 (rescale v _) = rename u1 (rescale _ F)
  simp only [rescale_eq_subst, rename_eq_subst]
  rw [subst_comp_subst_apply hS1 hV, subst_comp_subst_apply hS1' hX2, subst_comp_subst_apply hS2 hX1]
  congr 1; funext q
  rw [hq_v q, ← substAlgHom_apply hX2, map_add, map_smul, map_smul, substAlgHom_apply,
    substAlgHom_apply, MvPowerSeries.subst_X hX2, MvPowerSeries.subst_X hX2, Pi.smul_apply',
    ← substAlgHom_apply hX1, map_smul, substAlgHom_apply, MvPowerSeries.subst_X hX1]
  simp only [Function.comp_apply, u1, u2, add_smul]

/-- Disjoint two-copy block embedding `X ⊕ Y ↪ (R × Unit) ⊕ (R × Unit)` induced by `e : X ⊕ Y ↪ R`. -/
private def pairBlockEmb {R X Y : Type} (e : X ⊕ Y ↪ R) :
    X ⊕ Y ↪ (R × Unit) ⊕ (R × Unit) :=
  ⟨Sum.elim (fun x ↦ Sum.inl (e (Sum.inl x), ())) (fun y ↦ Sum.inr (e (Sum.inr y), ())), by
    rintro (x₁ | y₁) (x₂ | y₂) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Sum.inl.inj (e.injective (Prod.ext_iff.mp (Sum.inl.inj h)).1))
    · exact False.elim (Sum.inl_ne_inr h)
    · exact False.elim (Sum.inr_ne_inl h)
    · exact congrArg Sum.inr (Sum.inr.inj (e.injective (Prod.ext_iff.mp (Sum.inr.inj h)).1))⟩

private lemma pairBlockEmb_inl {R X Y : Type} (e : X ⊕ Y ↪ R) (x : X) :
    pairBlockEmb e (Sum.inl x) = Sum.inl (e (Sum.inl x), ()) := rfl

private lemma pairBlockEmb_inr {R X Y : Type} (e : X ⊕ Y ↪ R) (y : Y) :
    pairBlockEmb e (Sum.inr y) = Sum.inr (e (Sum.inr y), ()) := rfl

/-- Pure `MvPowerSeries` lemma: restricting a 2-copy linear substitution of `B` along the
disjoint block embedding `pairBlockEmb e` produces `blockScale (ιₚ l₀) (ιₚ l₁) (killCompl e B_init)`. -/
private theorem killCompl_subB_eq_blockScale
    {R X Y : Type} [Fintype R] [Fintype X] [Fintype Y] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (B : MvPowerSeries (R × Unit) ℂ) (r : R → ℂ) (b₀ : ℂ)
    (e : X ⊕ Y ↪ R)
    (c₀ c₁ : R × Unit → ℂ) (l₀ l₁ : ℂ)
    (hc₀ : ∀ x : X, c₀ (e (.inl x), ()) = l₀)
    (hc₁ : ∀ y : Y, c₁ (e (.inr y), ()) = l₁) :
    let Br : MvPowerSeries (R × Unit) ℂ := B.rescale (fun q ↦ r q.1)
    let subB : MvPowerSeries ((R × Unit) ⊕ (R × Unit)) ℂ :=
      Br.subst fun q ↦ c₀ q • MvPowerSeries.X (Sum.inl q) + c₁ q • MvPowerSeries.X (Sum.inr q)
    let B_init : MvPowerSeries R ℂ_[p] :=
      ((MvPowerSeries.rename Prod.fst (b₀⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r τ))
    killCompl (pairBlockEmb e) ((b₀⁻¹ • subB).map ιₚ) =
      WildThetaDisc.blockScale (ιₚ l₀) (ιₚ l₁) (killCompl e B_init) := by
  classical
  intro Br subB B_init
  let e_pair := pairBlockEmb e
  let G : MvPowerSeries (X ⊕ Y) ℂ_[p] := killCompl e B_init
  let σ_emb : (R × Unit) ⊕ (R × Unit) → MvPowerSeries (X ⊕ Y) ℂ_[p] := fun z ↦
    if h : ∃ w, e_pair w = z then MvPowerSeries.X h.choose else 0
  have hσ_emb : HasSubst σ_emb := hasSubst_of_constantCoeff_zero fun z ↦ by
    dsimp only [σ_emb]; split_ifs <;> simp
  have hkill_eq (F : MvPowerSeries ((R × Unit) ⊕ (R × Unit)) ℂ_[p]) :
      killCompl e_pair F = F.subst σ_emb := by
    ext d
    rw [coeff_killCompl, coeff_subst hσ_emb, finsum_eq_single _ (d.embDomain e_pair)]
    · have hprod : (d.embDomain e_pair).prod (fun z n ↦ σ_emb z ^ n) = monomial d 1 := by
        rw [Finsupp.prod_embDomain]
        have hσ_apply (w : X ⊕ Y) : σ_emb (e_pair w) = MvPowerSeries.X w := by
          have hex : ∃ w', e_pair w' = e_pair w := ⟨w, rfl⟩
          dsimp only [σ_emb]; rw [dite_eq_left hex, e_pair.injective hex.choose_spec]
        simp_rw [hσ_apply]
        induction d using Finsupp.induction with
        | zero => simp [Finsupp.prod_zero_index, monomial_zero_eq_C]
        | single_add a k b ha hk ih =>
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_single_index (h := fun (z : X ⊕ Y) (n : ℕ) ↦
              (MvPowerSeries.X z : MvPowerSeries (X ⊕ Y) ℂ_[p]) ^ n) (pow_zero _), ih]
          change (monomial (Finsupp.single a 1) (1 : ℂ_[p])) ^ k * monomial b 1 = _
          rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one,
            show k • Finsupp.single a 1 = Finsupp.single a k by ext z; simp [Finsupp.single_apply]]
      rw [hprod, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro m hm
      by_cases hmem : ∀ z ∈ m.support, ∃ w, e_pair w = z
      · let d' : X ⊕ Y →₀ ℕ := Finsupp.comapDomain e_pair m e_pair.injective.injOn
        have hm_eq : d'.embDomain e_pair = m := by
          ext z
          by_cases hz : z ∈ m.support
          · obtain ⟨w, rfl⟩ := hmem z hz
            rw [Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
          · rw [Finsupp.notMem_support_iff.mp hz]
            by_cases hex : ∃ w, e_pair w = z
            · obtain ⟨w, rfl⟩ := hex
              rw [Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply, Finsupp.notMem_support_iff.mp hz]
            · have hnot : z ∉ Set.range e_pair := fun ⟨w, hw⟩ ↦ hex ⟨w, hw⟩
              exact Finsupp.embDomain_of_notMem_range e_pair d' z hnot
        have hprod : m.prod (fun z n ↦ σ_emb z ^ n) = monomial d' 1 := by
          rw [← hm_eq, Finsupp.prod_embDomain]
          have hσ_apply (w : X ⊕ Y) : σ_emb (e_pair w) = MvPowerSeries.X w := by
            have hex : ∃ w', e_pair w' = e_pair w := ⟨w, rfl⟩
            dsimp only [σ_emb]; rw [dite_eq_left hex, e_pair.injective hex.choose_spec]
          simp_rw [hσ_apply]
          induction d' using Finsupp.induction with
          | zero => simp [Finsupp.prod_zero_index, monomial_zero_eq_C]
          | single_add a k b ha hk ih =>
            rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
              Finsupp.prod_single_index (h := fun (z : X ⊕ Y) (n : ℕ) ↦
                (MvPowerSeries.X z : MvPowerSeries (X ⊕ Y) ℂ_[p]) ^ n) (pow_zero _), ih]
            change (monomial (Finsupp.single a 1) (1 : ℂ_[p])) ^ k * monomial b 1 = _
            rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one,
              show k • Finsupp.single a 1 = Finsupp.single a k by ext z; simp [Finsupp.single_apply]]
        have hne : d' ≠ d := fun h ↦ hm (by rw [← hm_eq, h])
        rw [hprod, coeff_monomial, ite_eq_right hne.symm, smul_zero]
      · push Not at hmem
        obtain ⟨z, hz, hno⟩ := hmem
        have hσ0 : σ_emb z = 0 := by dsimp only [σ_emb]; rw [dite_eq_right (fun ⟨w, hw⟩ ↦ hno w hw)]
        rw [Finsupp.prod, Finset.prod_eq_zero hz (by rw [hσ0, zero_pow (Finsupp.mem_support_iff.mp hz)]),
          map_zero, smul_zero]
  rw [hkill_eq]
  have hS0 : HasSubst (fun q : R × Unit ↦
      c₀ q • (MvPowerSeries.X (Sum.inl q) : MvPowerSeries ((R × Unit) ⊕ (R × Unit)) ℂ) +
      c₁ q • MvPowerSeries.X (Sum.inr q)) :=
    hasSubst_of_constantCoeff_zero fun q ↦ by simp
  have hmap_sub : ((b₀⁻¹ • subB).map ιₚ) =
      (((b₀⁻¹ • B).map ιₚ).rescale (fun q ↦ ιₚ (r q.1))).subst
        (fun q ↦ ιₚ (c₀ q) • MvPowerSeries.X (Sum.inl q) + ιₚ (c₁ q) • MvPowerSeries.X (Sum.inr q)) := by
    have hsc : b₀⁻¹ • subB = (b₀⁻¹ • Br).subst
        (fun q ↦ c₀ q • MvPowerSeries.X (Sum.inl q) + c₁ q • MvPowerSeries.X (Sum.inr q)) := by
      dsimp only [subB]
      rw [smul_eq_C_mul, smul_eq_C_mul]
      conv_rhs => rw [← substAlgHom_apply hS0, map_mul, substAlgHom_apply, substAlgHom_apply, subst_C]
    rw [hsc, map_subst hS0]
    have hBr_sc : (b₀⁻¹ • Br).map ιₚ = ((b₀⁻¹ • B).map ιₚ).rescale (fun q ↦ ιₚ (r q.1)) := by
      dsimp only [Br]
      rw [smul_eq_C_mul, map_mul, map_C, map_rescale, ← smul_eq_C_mul]
      ext d; simp [coeff_rescale, coeff_map, mul_left_comm]
    rw [hBr_sc]
    congr 1; funext q
    rw [map_add, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_mul, map_C, map_C, map_X, map_X,
      ← smul_eq_C_mul, ← smul_eq_C_mul]
  have hS0_p : HasSubst (fun q : R × Unit ↦
      ιₚ (c₀ q) • (MvPowerSeries.X (Sum.inl q) : MvPowerSeries ((R × Unit) ⊕ (R × Unit)) ℂ_[p]) +
      ιₚ (c₁ q) • MvPowerSeries.X (Sum.inr q)) :=
    hasSubst_of_constantCoeff_zero fun q ↦ by simp
  rw [hmap_sub, subst_comp_subst_apply hS0_p hσ_emb]
  ext d
  rw [WildThetaDisc.blockScale, coeff_rescale, coeff_killCompl]
  have hG_coeff : coeff (d.embDomain e) B_init =
      (d.embDomain e).prod (fun τ n ↦ (ιₚ (r τ)) ^ n) *
        ιₚ (coeff ((d.embDomain e).mapDomain (fun τ ↦ (τ, ()))) (b₀⁻¹ • B)) := by
    dsimp only [B_init]
    rw [coeff_rescale, coeff_map]
    congr 1
    have hinj : Function.Injective (Prod.fst : R × Unit → R) :=
      fun a b hab ↦ Prod.ext hab (Subsingleton.elim _ _)
    have hren (d' : R →₀ ℕ) (F : MvPowerSeries (R × Unit) ℂ) :
        coeff d' (MvPowerSeries.rename Prod.fst F) = coeff (d'.mapDomain (fun τ ↦ (τ, ()))) F := by
      have hXprod (m : R × Unit →₀ ℕ) :
          m.prod (fun q k ↦ ((MvPowerSeries.X ∘ Prod.fst : R × Unit → MvPowerSeries R ℂ) q) ^ k) =
            monomial (m.mapDomain Prod.fst) 1 := by
        induction m using Finsupp.induction with
        | zero => simp [Finsupp.prod_zero_index, monomial_zero_eq_C]
        | single_add a k b ha hk ih =>
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_single_index (h := fun q k ↦
              ((MvPowerSeries.X ∘ Prod.fst : R × Unit → MvPowerSeries R ℂ) q) ^ k) (pow_zero _),
            ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
          change (monomial (Finsupp.single a.1 1) (1 : ℂ)) ^ k * monomial (b.mapDomain Prod.fst) 1 = _
          rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one,
            show k • Finsupp.single a.1 1 = Finsupp.single a.1 k by ext τ; simp [Finsupp.single_apply]]
      rw [rename_eq_subst, coeff_subst (.X_comp _), finsum_eq_single _ (d'.mapDomain (fun τ ↦ (τ, ())))]
      · have hmd : (d'.mapDomain (fun τ ↦ (τ, ()))).mapDomain Prod.fst = d' := by
          rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id
        rw [hXprod, hmd, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro m hm
        have hne : m.mapDomain Prod.fst ≠ d' := by
          intro heq
          apply hm
          ext ⟨τ, ⟨⟩⟩
          have h1 := congrArg (fun f : R →₀ ℕ ↦ f τ) heq
          have hm1 : (m.mapDomain Prod.fst) τ = m (τ, ()) := by
            simpa using Finsupp.mapDomain_apply_of_injective hinj m (τ, ())
          have h2 : (d'.mapDomain (fun τ ↦ (τ, ()))) (τ, ()) = d' τ :=
            Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).1) d' τ
          exact hm1.symm.trans (h1.trans h2.symm)
        rw [hXprod, coeff_monomial, ite_eq_right hne.symm, smul_zero]
    rw [hren]
  rw [hG_coeff]
  let τ_sub : R × Unit → MvPowerSeries (X ⊕ Y) ℂ_[p] := fun q ↦
    (ιₚ (c₀ q) • (MvPowerSeries.X (Sum.inl q) : MvPowerSeries ((R × Unit) ⊕ (R × Unit)) ℂ_[p]) +
      ιₚ (c₁ q) • MvPowerSeries.X (Sum.inr q)).subst σ_emb
  have hτ_sub : HasSubst τ_sub := hasSubst_of_constantCoeff_zero fun q ↦ by
    dsimp only [τ_sub]
    rw [← substAlgHom_apply hσ_emb, map_add, map_smul, map_smul, substAlgHom_apply, substAlgHom_apply,
      subst_X hσ_emb, subst_X hσ_emb]
    dsimp only [σ_emb]; split_ifs <;> simp
  have hτ_eq (q : R × Unit) :
      τ_sub q = if h : ∃ w, e w = q.1 then
        Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) h.choose • MvPowerSeries.X h.choose else 0 := by
    rcases q with ⟨τ, ⟨⟩⟩
    dsimp only [τ_sub]
    rw [← substAlgHom_apply hσ_emb, map_add, map_smul, map_smul, substAlgHom_apply, substAlgHom_apply,
      subst_X hσ_emb, subst_X hσ_emb]
    by_cases h : ∃ w, e w = τ
    · rw [dite_eq_left h]
      rcases hch : h.choose with x₁ | y₁
      · have hx_eq : e (.inl x₁) = τ := by rw [← hch]; exact h.choose_spec
        have hex1 : ∃ w, e_pair w = .inl (τ, ()) := ⟨.inl x₁, by simp [e_pair, pairBlockEmb_inl, hx_eq]⟩
        have hno2 : ¬ ∃ w, e_pair w = .inr (τ, ()) := by
          rintro ⟨x' | y', hw⟩
          · simp [e_pair, pairBlockEmb_inl] at hw
          · simp [e_pair, pairBlockEmb_inr] at hw
            exact Sum.inr_ne_inl (e.injective (hw.trans hx_eq.symm))
        have hch1 : hex1.choose = .inl x₁ := e_pair.injective
          (hex1.choose_spec.trans (by simp [e_pair, pairBlockEmb_inl, hx_eq]))
        dsimp only [σ_emb]
        rw [dite_eq_left hex1, dite_eq_right hno2, smul_zero, add_zero, hch1, ← hx_eq, hc₀ x₁]; rfl
      · have hy_eq : e (.inr y₁) = τ := by rw [← hch]; exact h.choose_spec
        have hex2 : ∃ w, e_pair w = .inr (τ, ()) := ⟨.inr y₁, by simp [e_pair, pairBlockEmb_inr, hy_eq]⟩
        have hno1 : ¬ ∃ w, e_pair w = .inl (τ, ()) := by
          rintro ⟨x' | y', hw⟩
          · simp [e_pair, pairBlockEmb_inl] at hw
            exact Sum.inl_ne_inr (e.injective (hw.trans hy_eq.symm))
          · simp [e_pair, pairBlockEmb_inr] at hw
        have hch2 : hex2.choose = .inr y₁ := e_pair.injective
          (hex2.choose_spec.trans (by simp [e_pair, pairBlockEmb_inr, hy_eq]))
        dsimp only [σ_emb]
        rw [dite_eq_right hno1, dite_eq_left hex2, smul_zero, zero_add, hch2, ← hy_eq, hc₁ y₁]; rfl
    · rw [dite_eq_right h]
      have hno1 : ¬ ∃ w, e_pair w = .inl (τ, ()) := by
        rintro ⟨x' | y', hw⟩
        · simp [e_pair, pairBlockEmb_inl] at hw; exact h ⟨.inl x', hw⟩
        · simp [e_pair, pairBlockEmb_inr] at hw
      have hno2 : ¬ ∃ w, e_pair w = .inr (τ, ()) := by
        rintro ⟨x' | y', hw⟩
        · simp [e_pair, pairBlockEmb_inl] at hw
        · simp [e_pair, pairBlockEmb_inr] at hw; exact h ⟨.inr y', hw⟩
      dsimp only [σ_emb]
      rw [dite_eq_right hno1, dite_eq_right hno2, smul_zero, smul_zero, add_zero]
  let e_unit : X ⊕ Y ↪ R × Unit :=
    ⟨fun w ↦ (e w, ()), fun a b hab ↦ e.injective (Prod.ext_iff.mp hab).1⟩
  have hdm_eq : (d.embDomain e).mapDomain (fun τ ↦ (τ, ())) = d.embDomain e_unit := by
    ext ⟨τ, ⟨⟩⟩
    by_cases hex : ∃ w, e w = τ
    · obtain ⟨w, rfl⟩ := hex
      rw [Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
        Finsupp.embDomain_apply_self]
      exact (Finsupp.embDomain_apply_self e_unit d w).symm
    · have hnot1 : τ ∉ Set.range e := fun ⟨w, hw⟩ ↦ hex ⟨w, hw⟩
      have hnot2 : (τ, ()) ∉ Set.range e_unit := fun ⟨w, hw⟩ ↦ hex ⟨w, (Prod.ext_iff.mp hw).1⟩
      rw [Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
        Finsupp.embDomain_of_notMem_range e d τ hnot1,
        Finsupp.embDomain_of_notMem_range e_unit d (τ, ()) hnot2]
  change coeff d ((((b₀⁻¹ • B).map ιₚ).rescale (fun q ↦ ιₚ (r q.1))).subst τ_sub) = _
  rw [coeff_subst hτ_sub, finsum_eq_single _ (d.embDomain e_unit)]
  · have hprod : (d.embDomain e_unit).prod (fun q n ↦ τ_sub q ^ n) =
        monomial d (d.prod fun w n ↦ (Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) w) ^ n) := by
      rw [Finsupp.prod_embDomain]
      have hτ_apply (w : X ⊕ Y) :
          τ_sub (e_unit w) = Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) w • MvPowerSeries.X w := by
        rw [hτ_eq]
        have hex : ∃ w', e w' = (e_unit w).1 := ⟨w, rfl⟩
        rw [dite_eq_left hex, e.injective hex.choose_spec]
      simp_rw [hτ_apply]
      clear hG_coeff hdm_eq
      induction d using Finsupp.induction with
      | zero => simp [Finsupp.prod_zero_index, monomial_zero_eq_C]
      | single_add a k b ha hk ih =>
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (h := fun w n ↦
            (Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) w • MvPowerSeries.X w) ^ n) (pow_zero _),
          Finsupp.prod_single_index (h := fun w n ↦
            (Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) w) ^ n) (pow_zero _), ih]
        change (Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) a • monomial (Finsupp.single a 1) (1 : ℂ_[p])) ^ k *
            monomial b _ = _
        rw [smul_pow, monomial_pow, one_pow,
          show (Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) a ^ k • monomial (k • Finsupp.single a 1) (1 : ℂ_[p])) =
            monomial (k • Finsupp.single a 1) (Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) a ^ k) by
            ext m; simp [coeff_monomial],
          monomial_mul_monomial,
          show k • Finsupp.single a 1 = Finsupp.single a k by ext z; simp [Finsupp.single_apply]]
    rw [hprod, coeff_monomial, ite_eq_left rfl, coeff_rescale, coeff_map, smul_eq_mul, hdm_eq]
    have hp_eq : (d.embDomain e_unit).prod (fun q n ↦ ιₚ (r q.1) ^ n) =
        (d.embDomain e).prod (fun τ n ↦ ιₚ (r τ) ^ n) := by
      rw [Finsupp.prod_embDomain, Finsupp.prod_embDomain]; rfl
    rw [hp_eq]; ring
  · intro m hm
    by_cases hmem : ∀ q ∈ m.support, ∃ w, e w = q.1
    · let d' : X ⊕ Y →₀ ℕ := Finsupp.comapDomain e_unit m e_unit.injective.injOn
      have hm_eq : d'.embDomain e_unit = m := by
        ext ⟨τ, ⟨⟩⟩
        by_cases hz : (τ, ()) ∈ m.support
        · obtain ⟨w, hw⟩ := hmem (τ, ()) hz
          have hw' : e_unit w = (τ, ()) := Prod.ext hw rfl
          rw [← hw', Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
        · rw [Finsupp.notMem_support_iff.mp hz]
          by_cases hex : ∃ w, e_unit w = (τ, ())
          · obtain ⟨w, hw⟩ := hex
            rw [← hw, Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply,
              Finsupp.notMem_support_iff.mp (hw ▸ hz)]
          · have hnot : (τ, ()) ∉ Set.range e_unit := fun ⟨w, hw⟩ ↦ hex ⟨w, hw⟩
            exact Finsupp.embDomain_of_notMem_range e_unit d' (τ, ()) hnot
      have hprod : m.prod (fun q n ↦ τ_sub q ^ n) =
          monomial d' (d'.prod fun w n ↦ (Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) w) ^ n) := by
        rw [← hm_eq, Finsupp.prod_embDomain]
        have hτ_apply (w : X ⊕ Y) :
            τ_sub (e_unit w) = Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) w • MvPowerSeries.X w := by
          rw [hτ_eq]
          have hex : ∃ w', e w' = (e_unit w).1 := ⟨w, rfl⟩
          rw [dite_eq_left hex, e.injective hex.choose_spec]
        simp_rw [hτ_apply]
        induction d' using Finsupp.induction with
        | zero => simp [Finsupp.prod_zero_index, monomial_zero_eq_C]
        | single_add a k b ha hk ih =>
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_single_index (h := fun w n ↦
              (Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) w • MvPowerSeries.X w) ^ n) (pow_zero _),
            Finsupp.prod_single_index (h := fun w n ↦
              (Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) w) ^ n) (pow_zero _), ih]
          change (Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) a • monomial (Finsupp.single a 1) (1 : ℂ_[p])) ^ k *
              monomial b _ = _
          rw [smul_pow, monomial_pow, one_pow,
            show (Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) a ^ k • monomial (k • Finsupp.single a 1) (1 : ℂ_[p])) =
              monomial (k • Finsupp.single a 1) (Sum.elim (fun _ ↦ ιₚ l₀) (fun _ ↦ ιₚ l₁) a ^ k) by
              ext m; simp [coeff_monomial],
            monomial_mul_monomial,
            show k • Finsupp.single a 1 = Finsupp.single a k by ext z; simp [Finsupp.single_apply]]
      have hne : d' ≠ d := fun h ↦ hm (by rw [← hm_eq, h])
      rw [hprod, coeff_monomial, ite_eq_right hne.symm, smul_zero]
    · push Not at hmem
      obtain ⟨q, hq, hno⟩ := hmem
      have hτ0 : τ_sub q = 0 := by rw [hτ_eq, dite_eq_right (fun ⟨w, hw⟩ ↦ hno w hw)]
      rw [Finsupp.prod, Finset.prod_eq_zero hq (by rw [hτ0, zero_pow (Finsupp.mem_support_iff.mp hq)]),
        map_zero, smul_zero]

private lemma specMap_constantCoeff_comp_rename {W₁ W₂ A : Type} [Finite W₁] [CommRing A] (f : W₁ → W₂) :
    specMap (constantCoeff (σ := W₂) (R := A)) ≫
        specMap (rename (R := A) f).toRingHom =
      specMap (constantCoeff (σ := W₁) (R := A)) := by
  rw [← Spec.map_comp]
  apply Spec.map_inj.mpr; apply CommRingCat.hom_ext
  exact RingHom.ext fun F ↦ by simp [constantCoeff_rename]

/-- Abstract-base `subst` lemma (0.001s in kernel, avoids unfolding `Spec (𝓞 K)`):
changing the base proof `hb : b₁ = b₂` does not change `(CartesianMonoidalCategory.lift f g).left`. -/
private lemma lift_left_eq_of_base_eq {B T : Scheme.{0}} {X Y : Over B}
    {b₁ b₂ : T ⟶ B} (hb : b₁ = b₂)
    (f : Over.mk b₂ ⟶ X) (g : Over.mk b₂ ⟶ Y) :
    (CartesianMonoidalCategory.lift
      (Over.homMk f.left (f.w.trans hb.symm) : Over.mk b₁ ⟶ X)
      (Over.homMk g.left (g.w.trans hb.symm) : Over.mk b₁ ⟶ Y)).left =
    (CartesianMonoidalCategory.lift f g).left := by
  subst hb; rfl

/-- Abstract-base constant-coefficient lemma for a product `IntegralMarkedDisk p` over ANY
`B : Scheme.{0}` and `G : Over B` (0.05s in kernel, avoids unfolding `Spec (𝓞 K)`!). -/
private lemma pair_constantCoeff_eq_lift {B : Scheme.{0}} {G : Over B}
    {W : Type} [Finite W] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {bO : Spec (CommRingCat.of (embValRing (p := p))) ⟶ B}
    {pt₀ : Spec (CommRingCat.of (MvPowerSeries W (embValRing (p := p)))) ⟶ G.left}
    {pt₂ : Spec (CommRingCat.of (MvPowerSeries (W ⊕ W) (embValRing (p := p)))) ⟶ (G ⊗ G).left}
    (zO : Over.mk bO ⟶ G)
    (h₂_hom : pt₂ ≫ (G ⊗ G).hom = specMap (MvPowerSeries.C (σ := W ⊕ W) (R := embValRing (p := p))) ≫ bO)
    (h₂_fst : pt₂ ≫ (CartesianMonoidalCategory.fst G G).left =
      specMap (rename (R := embValRing (p := p)) Sum.inl).toRingHom ≫ pt₀)
    (h₂_snd : pt₂ ≫ (CartesianMonoidalCategory.snd G G).left =
      specMap (rename (R := embValRing (p := p)) Sum.inr).toRingHom ≫ pt₀)
    (h₀_cc : specMap (constantCoeff (σ := W) (R := embValRing (p := p))) ≫ pt₀ = zO.left) :
    specMap (constantCoeff (σ := W ⊕ W) (R := embValRing (p := p))) ≫ pt₂ =
      (CartesianMonoidalCategory.lift zO zO).left := by
  have hbase_lhs :
      (specMap (constantCoeff (σ := W ⊕ W) (R := embValRing (p := p))) ≫ pt₂) ≫ (G ⊗ G).hom = bO := by
    rw [Category.assoc, h₂_hom, ← Category.assoc, specMap_constantCoeff_comp_C, Category.id_comp]
  let mL : Over.mk bO ⟶ G ⊗ G :=
    Over.homMk (specMap (constantCoeff (σ := W ⊕ W) (R := embValRing (p := p))) ≫ pt₂) hbase_lhs
  suffices h : mL = CartesianMonoidalCategory.lift zO zO from congrArg Over.Hom.left h
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.lift_fst]
    apply Over.OverMorphism.ext
    change (specMap constantCoeff ≫ pt₂) ≫ (CartesianMonoidalCategory.fst G G).left = zO.left
    rw [Category.assoc, h₂_fst, ← Category.assoc, specMap_constantCoeff_comp_rename]
    exact h₀_cc
  · rw [CartesianMonoidalCategory.lift_snd]
    apply Over.OverMorphism.ext
    change (specMap constantCoeff ≫ pt₂) ≫ (CartesianMonoidalCategory.snd G G).left = zO.left
    rw [Category.assoc, h₂_snd, ← Category.assoc, specMap_constantCoeff_comp_rename]
    exact h₀_cc

/-- Abstract-base zero-evaluation lemma for `(G ⊗ G ⟶ G)` over ANY `B : Scheme.{0}` (0.01s in kernel!). -/
private lemma lift_zero_comp_left {B : Scheme.{0}} {G : Over B} [AddObj G]
    {T : Scheme.{0}} (b : T ⟶ B)
    (g : G ⊗ G ⟶ G)
    (hg0 : (CartesianMonoidalCategory.lift (0 : Over.mk (𝟙 B) ⟶ G) 0) ≫ g = 0) :
    let zO : Over.mk b ⟶ G :=
      Over.homMk (b ≫ (0 : Over.mk (𝟙 B) ⟶ G).left)
        (by rw [Category.assoc, (0 : Over.mk (𝟙 B) ⟶ G).w]; exact Category.comp_id b)
    (CartesianMonoidalCategory.lift zO zO).left ≫ g.left = b ≫ (0 : Over.mk (𝟙 B) ⟶ G).left := by
  intro zO
  let b_over : Over.mk b ⟶ Over.mk (𝟙 B) := Over.homMk b (Category.comp_id _)
  have h1 : CartesianMonoidalCategory.lift zO zO =
      b_over ≫ CartesianMonoidalCategory.lift (0 : Over.mk (𝟙 B) ⟶ G) 0 := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [b_over] <;> exact Over.OverMorphism.ext rfl
  exact congrArg Over.Hom.left (show CartesianMonoidalCategory.lift zO zO ≫ g = b_over ≫ 0 by
    rw [h1, Category.assoc, hg0])

/-- Step 3–4 helper (opaque boundary + abstract-base helpers for 0.1s kernel checking, reused for G2 and G1(i)):
given ONE 1-copy origin disk `D` landing in `M.line.opens i`, any morphism
`g : M.group ⊗ M.group ⟶ M.group` sending `(0, 0) ↦ 0` maps the 2-fold product disk
`D₂ = D₀.pair D₀` into `M.line.opens i`, and `D₂`'s complex reading agrees with `pt2`. -/
private theorem VacuumDescent.CubicalFibreModel.SignedCharts.originDisk_pair_landsIn_and_reads
    {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M E)
    (x : (InfinitePlace E × Unit → ℂ) → (InfinitePlace E × Unit → ℂ))
    (hx0 : x 0 = 0) (hx_an : AnalyticAt ℂ x 0)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p
      (fun z ↦ (C.integralChartPoint (p := p) (x z)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk x D).point (M.line.opens i)) :
    ∃ D₂ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p
        (fun w : (InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit) → ℂ ↦
          (CartesianMonoidalCategory.lift (C.expMap (x (w ∘ Sum.inl)))
            (C.expMap (x (w ∘ Sum.inr)))).left),
      (D₂.point ≫ (M.group ⊗ M.group).hom =
        specMap (MvPowerSeries.C (σ := (InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit))
          (R := embValRing (p := p))) ≫ VacuumDescent.CubicalFibreModel.integralBase σ p) ∧
      (∀ (g : M.group ⊗ M.group ⟶ M.group),
        (CartesianMonoidalCategory.lift (0 : Over.mk (𝟙 _) ⟶ M.group) 0) ≫ g = 0 →
        LandsIn (D₂.point ≫ g.left) (M.line.opens i)) := by
  let D₀ := C.originDisk x D
  have hD₀_base : D₀.point ≫ M.group.hom =
      specMap (MvPowerSeries.C (σ := InfinitePlace E × Unit) (R := embValRing (p := p))) ≫
        VacuumDescent.CubicalFibreModel.integralBase σ p :=
    C.originDisk_comp_hom x hx_an D
  have hφ_hol : HolomorphicAt (fun z : InfinitePlace E × Unit → ℂ ↦ C.point (x z)) 0 := by
    intro U f hf hU
    obtain ⟨hnear, han⟩ := C.holomorphic (x 0) hf hU
    refine ⟨hx_an.continuousAt.tendsto.eventually hnear, ?_⟩
    exact AnalyticAt.comp (g := fun v ↦ f _ (C.point v)) (f := x) han hx_an
  have hbaseC : specMap (embValRing (p := p)).subtype ≫ VacuumDescent.CubicalFibreModel.integralBase σ p =
      VacuumDescent.CubicalFibreModel.complexBase σ := (Spec.map_comp _ _).symm
  let φ_over (z : InfinitePlace E × Unit → ℂ) :
      Over.mk (specMap (embValRing (p := p)).subtype ≫ VacuumDescent.CubicalFibreModel.integralBase σ p) ⟶ M.group :=
    Over.homMk (C.point (x z)) ((C.expMap (x z)).w.trans hbaseC.symm)
  obtain ⟨D₂_raw, hD₂_hom, hD₂_fst, hD₂_snd⟩ :=
    VacuumDescent.CubicalFibreModel.IntegralMarkedDisk.exists_pair (φ := φ_over) (ψ := φ_over)
      D₀ D₀ hD₀_base hD₀_base hφ_hol hφ_hol
  have hpt2_eq (w : (InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit) → ℂ) :
      (CartesianMonoidalCategory.lift (φ_over (w ∘ Sum.inl)) (φ_over (w ∘ Sum.inr))).left =
        (CartesianMonoidalCategory.lift (C.expMap (x (w ∘ Sum.inl)))
          (C.expMap (x (w ∘ Sum.inr)))).left :=
    lift_left_eq_of_base_eq hbaseC (C.expMap (x (w ∘ Sum.inl))) (C.expMap (x (w ∘ Sum.inr)))
  let D₂ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p
      (fun w : (InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit) → ℂ ↦
        (CartesianMonoidalCategory.lift (C.expMap (x (w ∘ Sum.inl)))
          (C.expMap (x (w ∘ Sum.inr)))).left) :=
    { point := D₂_raw.point
      center := D₂_raw.center.trans (hpt2_eq 0)
      reads := fun f hf hV ↦ by
        have hr := D₂_raw.reads f hf hV
        have hfun : (fun w ↦ f (CommRingCat.of ℂ)
            (CartesianMonoidalCategory.lift (φ_over (w ∘ Sum.inl)) (φ_over (w ∘ Sum.inr))).left) =
            fun w ↦ f (CommRingCat.of ℂ)
              (CartesianMonoidalCategory.lift (C.expMap (x (w ∘ Sum.inl)))
                (C.expMap (x (w ∘ Sum.inr)))).left := funext fun w ↦ by rw [hpt2_eq]
        exact hfun ▸ hr }
  let zO : Over.mk (VacuumDescent.CubicalFibreModel.integralBase σ p) ⟶ M.group :=
    Over.homMk (VacuumDescent.CubicalFibreModel.integralBase σ p ≫ (0 : Over.mk (𝟙 _) ⟶ M.group).left)
      (by rw [Category.assoc, (0 : Over.mk (𝟙 _) ⟶ M.group).w]; exact Category.comp_id _)
  have hD₂_zero :
      specMap (constantCoeff (σ := (InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit))
          (R := embValRing (p := p))) ≫ D₂.point =
        (CartesianMonoidalCategory.lift zO zO).left :=
    pair_constantCoeff_eq_lift zO hD₂_hom hD₂_fst hD₂_snd
      (C.originDisk_constantCoeff_eq_origin x hx0 D)
  refine ⟨D₂, hD₂_hom, fun g hg0 ↦ ?_⟩
  apply New.MarkedFrame.landsIn_of_constantCoeff
  rw [← Category.assoc, hD₂_zero,
    lift_zero_comp_left (VacuumDescent.CubicalFibreModel.integralBase σ p) g hg0,
    ← C.originDisk_constantCoeff_eq_origin x hx0 D]
  exact hi.comp _

/-- **G2 GEOMETRIC ROSATI BLOCK-ADJUNCTION DIRECTLY ON THE SIGNED BASIS `B` FROM ONE 1-COPY ORIGIN
`IntegralMarkedDisk p` (ZERO `T`, ZERO `M.U`, ZERO `hBθ`!):**
given ONE origin `IntegralMarkedDisk p` `D` at initial Cartier radii `r` (`x z q := (r q.1 * s_upper q.1) * z q`),
`[ModuleObj (𝓞 k) M.group]` intertwining `cmDiag`, and the integral Rosati symmetry
`M.line.picClass.pairing (b • π₀) π₁ = M.line.picClass.pairing π₀ (b • π₁)` on `M.group ⊗ M.group`
for self-adjoint `b : 𝓞 k`, proves `hAdj` directly for the normalized signed basis
`B_init := ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r τ))`:
```
WildThetaDisc.IntegralCoeffs
  (WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B_init e)
    (ιₚ (ς₁.embedding b)) (ιₚ (ς₂.embedding b)))
```
for EVERY pair of `k`-blocks `ς₁, ς₂` and EVERY `b : 𝓞 k`! -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.rosati_adj_basis_of_originDisk
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [ModuleObj (𝓞 k) M.group]
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (h_cm : ∀ (b : 𝓞 k) (z : P.Φ s × Unit → ℂ),
      C.point z ≫ (b • 𝟙 M.group).left =
        C.point (VacuumDescent.cmDiag (algebraMap k (P.E s) (b : k)) z))
    (hrosati : ∀ b : 𝓞 k,
      let π₀ := CartesianMonoidalCategory.fst M.group M.group
      let π₁ := CartesianMonoidalCategory.snd M.group M.group
      M.line.picClass.pairing (b • π₀) π₁ = M.line.picClass.pairing π₀ (b • π₁))
    (s_upper r : P.Φ s → ℂ)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * s_upper q.1) * z q)).left))
    {i : M.chart}
    (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * s_upper q.1) * z q) D).point (M.line.opens i))
    (hB : VacuumDescent.CubicalFibreModel.ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * s_upper q.1) * z q) i))
    (ς₁ ς₂ : InfinitePlace k) (b : 𝓞 k)
    (A₁ A₂ : Finset (P.Φ s)) (e : ↥A₁ ⊕ ↥A₂ ↪ P.Φ s)
    (he₁ : ∀ x : ↥A₁, P.placeRow s (e (.inl x)) = ς₁)
    (he₂ : ∀ y : ↥A₂, P.placeRow s (e (.inr y)) = ς₂) :
    let B_init : MvPowerSeries (P.Φ s) ℂ_[p] :=
      ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r τ))
    WildThetaDisc.IntegralCoeffs
      (WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B_init e)
        (ιₚ (ς₁.embedding (b : k))) (ιₚ (ς₂.embedding (b : k)))) := by
  classical
  let bE : P.E s := algebraMap k (P.E s) (b : k)
  let π₀ := CartesianMonoidalCategory.fst M.group M.group
  let π₁ := CartesianMonoidalCategory.snd M.group M.group
  let L₁ := ((M.line.pull (b • π₀ + π₁).left).mul (M.line.pull π₀.left)).mul (M.line.pull (b • π₁).left)
  let L₂ := ((M.line.pull (π₀ + b • π₁).left).mul (M.line.pull (b • π₀).left)).mul (M.line.pull π₁.left)
  obtain ⟨f_ros, c_ros, hf_ros, hc_ros⟩ := C.rosati_basis_const h_cm hrosati b
  let x : (P.Φ s × Unit → ℂ) → (P.Φ s × Unit → ℂ) := fun z q ↦ (r q.1 * s_upper q.1) * z q
  have hx0 : x 0 = 0 := by ext q; simp [x]
  have hx_an : AnalyticAt ℂ x 0 := by
    let L : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
      ContinuousLinearMap.pi fun q ↦ (r q.1 * s_upper q.1) • ContinuousLinearMap.proj q
    exact L.analyticAt 0
  let D₀ := C.originDisk x D
  obtain ⟨D₂, _, hlands_lin⟩ := C.originDisk_pair_landsIn_and_reads x hx0 hx_an D hi
  have hlands_D₂ : LandsIn D₂.point ((L₁.mul L₂.inv).opens (((i, i), i), ((i, i), i))) :=
    landsIn_inf.mpr
      ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr
        ⟨landsIn_preimage.mpr (hlands_lin (b • π₀ + π₁) (by simp [π₀, π₁, comp_add, ModuleObj.comp_smul])),
         landsIn_preimage.mpr (hlands_lin π₀ (by simp [π₀]))⟩,
        landsIn_preimage.mpr (hlands_lin (b • π₁) (by simp [π₁, ModuleObj.comp_smul]))⟩,
      landsIn_inf.mpr ⟨landsIn_inf.mpr
        ⟨landsIn_preimage.mpr (hlands_lin (π₀ + b • π₁) (by simp [π₀, π₁, comp_add, ModuleObj.comp_smul])),
         landsIn_preimage.mpr (hlands_lin (b • π₀) (by simp [π₀, ModuleObj.comp_smul]))⟩,
        landsIn_preimage.mpr (hlands_lin π₁ (by simp [π₁]))⟩⟩
  let U : (MvPowerSeries ((P.Φ s × Unit) ⊕ (P.Φ s × Unit)) (embValRing (p := p)))ˣ :=
    (hf_ros.2 (((i, i), i), ((i, i), i)) _ D₂.point hlands_D₂).unit
  have hU_reads : VacuumDescent.CubicalFibreModel.ReadsTaylor ((U : MvPowerSeries _ _).map embValRing.subtype)
      (fun w ↦ f_ros (((i, i), i), ((i, i), i)) _
        (CartesianMonoidalCategory.lift (C.expMap (x (w ∘ Sum.inl))) (C.expMap (x (w ∘ Sum.inr)))).left) :=
    D₂.reads (f_ros _) (hf_ros.1.1 _) hlands_D₂
  -- Step 5: Identify the complex Taylor series on `(P.Φ s × Unit) ⊕ (P.Φ s × Unit)`!
  let Br : MvPowerSeries (P.Φ s × Unit) ℂ := B.rescale (fun q ↦ r q.1)
  have hBr_lin (c₀ c₁ : P.Φ s × Unit → ℂ) :
      VacuumDescent.CubicalFibreModel.ReadsTaylor
        (Br.subst fun q ↦ c₀ q • MvPowerSeries.X (Sum.inl q) + c₁ q • MvPowerSeries.X (Sum.inr q))
        (fun w ↦ C.basis (fun q ↦ c₀ q * x (w ∘ Sum.inl) q + c₁ q * x (w ∘ Sum.inr) q) i) := by
    have hr := readsTaylor_subst_lin Br (fun z ↦ C.basis (x z) i) hB c₀ c₁
    have hfun : (fun w : (P.Φ s × Unit) ⊕ (P.Φ s × Unit) → ℂ ↦
        C.basis (x (fun q ↦ c₀ q * w (Sum.inl q) + c₁ q * w (Sum.inr q))) i) =
        fun w ↦ C.basis (fun q ↦ c₀ q * x (w ∘ Sum.inl) q + c₁ q * x (w ∘ Sum.inr) q) i := by
      funext w; congr 1; funext q; simp only [x, Function.comp_apply]; ring
    exact hfun ▸ hr
  let subB (c₀ c₁ : P.Φ s × Unit → ℂ) : MvPowerSeries ((P.Φ s × Unit) ⊕ (P.Φ s × Unit)) ℂ :=
    Br.subst fun q ↦ c₀ q • MvPowerSeries.X (Sum.inl q) + c₁ q • MvPowerSeries.X (Sum.inr q)
  let Φb : P.Φ s × Unit → ℂ := fun q ↦ Φ q.1 bE
  have hi0 : LandsIn (C.point (x 0)) (M.line.opens i) := D₀.lands_center hi
  have heq_C :
      (subB Φb 1 * subB 1 0 * subB 0 Φb) * ((U : MvPowerSeries _ _).map embValRing.subtype) =
        MvPowerSeries.C c_ros * (subB 1 Φb * subB Φb 0 * subB 0 1) := by
    have hL := (((hBr_lin Φb 1).mul (hBr_lin 1 0)).mul (hBr_lin 0 Φb)).mul hU_reads
    have hR := (readsTaylor_C (X := (P.Φ s × Unit) ⊕ (P.Φ s × Unit)) c_ros).mul
      (((hBr_lin 1 Φb).mul (hBr_lin Φb 0)).mul (hBr_lin 0 1))
    refine hL.eq_of_germ hR ?_
    have hh (c₀ c₁ : P.Φ s × Unit → ℂ) :
        ∀ᶠ w in 𝓝 (0 : (P.Φ s × Unit) ⊕ (P.Φ s × Unit) → ℂ),
          LandsIn (C.point (fun q ↦ c₀ q * x (w ∘ Sum.inl) q + c₁ q * x (w ∘ Sum.inr) q))
            (M.line.opens i) := by
      have hv : Continuous (fun w : (P.Φ s × Unit) ⊕ (P.Φ s × Unit) → ℂ ↦
          fun q ↦ c₀ q * x (w ∘ Sum.inl) q + c₁ q * x (w ∘ Sum.inr) q) := by
        refine continuous_pi fun q ↦ Continuous.add ?_ ?_
        · exact continuous_const.mul (continuous_const.mul (continuous_apply (Sum.inl q)))
        · exact continuous_const.mul (continuous_const.mul (continuous_apply (Sum.inr q)))
      have hv0 : (fun q ↦ c₀ q * x ((0 : ((P.Φ s × Unit) ⊕ (P.Φ s × Unit)) → ℂ) ∘ Sum.inl) q +
          c₁ q * x ((0 : ((P.Φ s × Unit) ⊕ (P.Φ s × Unit)) → ℂ) ∘ Sum.inr) q) = x 0 := by
        funext q; simp [x]
      exact (hv.tendsto 0).eventually (by rw [hv0]; exact (C.holomorphic _ (PointFn.isRegularOn_ofSection 0) hi0).1)
    filter_upwards [hh Φb 1, hh 1 0, hh 0 Φb, hh 1 Φb, hh Φb 0, hh 0 1] with w h1 h2 h3 h4 h5 h6
    have he1 : (fun q ↦ Φb q * x (w ∘ Sum.inl) q + (1 : P.Φ s × Unit → ℂ) q * x (w ∘ Sum.inr) q) =
        VacuumDescent.cmDiag bE (x (w ∘ Sum.inl)) + x (w ∘ Sum.inr) := by
      funext q; simp [Φb, VacuumDescent.cmDiag_apply]
    have he2 : (fun q ↦ (1 : P.Φ s × Unit → ℂ) q * x (w ∘ Sum.inl) q + (0 : P.Φ s × Unit → ℂ) q * x (w ∘ Sum.inr) q) =
        x (w ∘ Sum.inl) := by funext q; simp
    have he3 : (fun q ↦ (0 : P.Φ s × Unit → ℂ) q * x (w ∘ Sum.inl) q + Φb q * x (w ∘ Sum.inr) q) =
        VacuumDescent.cmDiag bE (x (w ∘ Sum.inr)) := by
      funext q; simp [Φb, VacuumDescent.cmDiag_apply]
    have he4 : (fun q ↦ (1 : P.Φ s × Unit → ℂ) q * x (w ∘ Sum.inl) q + Φb q * x (w ∘ Sum.inr) q) =
        x (w ∘ Sum.inl) + VacuumDescent.cmDiag bE (x (w ∘ Sum.inr)) := by
      funext q; simp [Φb, VacuumDescent.cmDiag_apply]
    have he5 : (fun q ↦ Φb q * x (w ∘ Sum.inl) q + (0 : P.Φ s × Unit → ℂ) q * x (w ∘ Sum.inr) q) =
        VacuumDescent.cmDiag bE (x (w ∘ Sum.inl)) := by
      funext q; simp [Φb, VacuumDescent.cmDiag_apply]
    have he6 : (fun q ↦ (0 : P.Φ s × Unit → ℂ) q * x (w ∘ Sum.inl) q + (1 : P.Φ s × Unit → ℂ) q * x (w ∘ Sum.inr) q) =
        x (w ∘ Sum.inr) := by funext q; simp
    rw [he1] at h1; rw [he2] at h2; rw [he3] at h3; rw [he4] at h4; rw [he5] at h5; rw [he6] at h6
    dsimp only [Pi.mul_apply]
    rw [he1, he2, he3, he4, he5, he6]
    exact hc_ros (x (w ∘ Sum.inl)) (x (w ∘ Sum.inr)) i i i i i i h1 h2 h3 h4 h5 h6
  -- Step 6: Cancel `c_ros` at `0` and restrict via `killCompl (pairBlockEmb e)` to `blockAdjointQuotient`!
  let b₀ : ℂ := constantCoeff B
  have hb₀_ne : b₀ ≠ 0 := by
    have h0 := congrArg PowerSeries.constantCoeff (hB 0).2
    have hL0 : PowerSeries.constantCoeff (rename (fun _ : P.Φ s × Unit ↦ ()) (rescale (0 : P.Φ s × Unit → ℂ) Br)) = b₀ := by
      change constantCoeff (rename (fun _ : P.Φ s × Unit ↦ ()) (rescale (0 : P.Φ s × Unit → ℂ) Br)) = b₀
      rw [constantCoeff_rename, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
        Finsupp.prod_zero_index, one_mul, coeff_zero_eq_constantCoeff_apply]
      change constantCoeff (B.rescale (fun q ↦ r q.1)) = b₀
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
        coeff_zero_eq_constantCoeff_apply]
    have hR0 : PowerSeries.constantCoeff (taylorAtZero (fun z : ℂ ↦ C.basis (x (z • 0)) i)) = C.basis (x 0) i := by
      rw [constantCoeff_taylorAtZero]; simp
    rw [hL0, hR0] at h0
    rw [h0]
    exact C.nonzero (x 0) i hi0
  have hsubB_cc (c₀ c₁ : P.Φ s × Unit → ℂ) : constantCoeff (subB c₀ c₁) = b₀ := by
    dsimp only [subB]
    rw [constantCoeff_subst (hasSubst_of_constantCoeff_zero fun q ↦ by simp)]
    rw [finsum_eq_single _ 0]
    · simp only [Finsupp.prod_zero_index, map_one, smul_eq_mul, mul_one, coeff_zero_eq_constantCoeff_apply]
      change constantCoeff (B.rescale (fun q ↦ r q.1)) = b₀
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
        coeff_zero_eq_constantCoeff_apply]
    · intro d hd
      obtain ⟨q, hq⟩ : ∃ q, d q ≠ 0 := by
        by_contra! h; exact hd (Finsupp.ext h)
      have h0q : constantCoeff (c₀ q • (MvPowerSeries.X (Sum.inl q) :
          MvPowerSeries ((P.Φ s × Unit) ⊕ (P.Φ s × Unit)) ℂ) + c₁ q • MvPowerSeries.X (Sum.inr q)) = 0 := by
        simp
      rw [map_finsuppProd, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq)
        (by rw [map_pow, h0q, zero_pow hq]), smul_zero]
  let u₀ : (embValRing (p := p))ˣ := Units.map (constantCoeff (σ := (P.Φ s × Unit) ⊕ (P.Φ s × Unit))
    (R := embValRing (p := p))).toMonoidHom U
  have hc_ros_eq : c_ros = ((u₀ : embValRing (p := p)) : ℂ) := by
    have hcc := congrArg constantCoeff heq_C
    simp only [map_mul, constantCoeff_C, hsubB_cc, constantCoeff_map] at hcc
    change (b₀ * b₀ * b₀) * ((u₀ : embValRing (p := p)) : ℂ) = c_ros * (b₀ * b₀ * b₀) at hcc
    have hb3 : b₀ * b₀ * b₀ ≠ 0 := mul_ne_zero (mul_ne_zero hb₀_ne hb₀_ne) hb₀_ne
    have hcc' : (b₀ * b₀ * b₀) * ((u₀ : embValRing (p := p)) : ℂ) = (b₀ * b₀ * b₀) * c_ros := by
      rw [hcc, mul_comm]
    exact (mul_left_cancel₀ hb3 hcc').symm
  let Uinv : MvPowerSeries ((P.Φ s × Unit) ⊕ (P.Φ s × Unit)) (embValRing (p := p)) := ↑U⁻¹
  let W_int : MvPowerSeries ((P.Φ s × Unit) ⊕ (P.Φ s × Unit)) (embValRing (p := p)) :=
    MvPowerSeries.C (u₀ : embValRing (p := p)) * Uinv
  have heq_W :
      (b₀⁻¹ • subB Φb 1) * (b₀⁻¹ • subB 1 0) * (b₀⁻¹ • subB 0 Φb) =
        ((b₀⁻¹ • subB 1 Φb) * (b₀⁻¹ • subB Φb 0) * (b₀⁻¹ • subB 0 1)) * (W_int.map embValRing.subtype) := by
    have hU_inv : ((U : MvPowerSeries _ _).map embValRing.subtype) *
        (Uinv.map embValRing.subtype) = 1 := by
      dsimp only [Uinv]; rw [← map_mul, Units.mul_inv, map_one]
    have h1 : subB Φb 1 * subB 1 0 * subB 0 Φb =
        (subB 1 Φb * subB Φb 0 * subB 0 1) * (W_int.map embValRing.subtype) := by
      calc subB Φb 1 * subB 1 0 * subB 0 Φb
          = ((subB Φb 1 * subB 1 0 * subB 0 Φb) * ((U : MvPowerSeries _ _).map embValRing.subtype)) *
              (Uinv.map embValRing.subtype) := by
            rw [mul_assoc (subB Φb 1 * subB 1 0 * subB 0 Φb), hU_inv, mul_one]
        _ = (MvPowerSeries.C c_ros * (subB 1 Φb * subB Φb 0 * subB 0 1)) *
              (Uinv.map embValRing.subtype) := by rw [heq_C]
        _ = (subB 1 Φb * subB Φb 0 * subB 0 1) * (W_int.map embValRing.subtype) := by
            dsimp only [W_int]
            rw [map_mul, map_C, hc_ros_eq, mul_comm (MvPowerSeries.C _), mul_assoc]
            rfl
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [h1]
  let e_pair := pairBlockEmb e
  let B_init : MvPowerSeries (P.Φ s) ℂ_[p] :=
    ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r τ))
  let G : MvPowerSeries (↥A₁ ⊕ ↥A₂) ℂ_[p] := killCompl e B_init
  have hkill_subB (c₀ c₁ : P.Φ s × Unit → ℂ) (l₀ l₁ : ℂ)
      (hc₀ : ∀ x : ↥A₁, c₀ (e (.inl x), ()) = l₀) (hc₁ : ∀ y : ↥A₂, c₁ (e (.inr y), ()) = l₁) :
      killCompl e_pair ((b₀⁻¹ • subB c₀ c₁).map ιₚ) = WildThetaDisc.blockScale (ιₚ l₀) (ιₚ l₁) G :=
    killCompl_subB_eq_blockScale B r b₀ e c₀ c₁ l₀ l₁ hc₀ hc₁
  have hΦ₁ (x : ↥A₁) : Φb (e (.inl x), ()) = ς₁.embedding (b : k) := by
    dsimp only [Φb, bE]
    rw [← RingHom.comp_apply, ← P.placeRow_embedding s (e (.inl x)), he₁ x]
  have hΦ₂ (y : ↥A₂) : Φb (e (.inr y), ()) = ς₂.embedding (b : k) := by
    dsimp only [Φb, bE]
    rw [← RingHom.comp_apply, ← P.placeRow_embedding s (e (.inr y)), he₂ y]
  let α : ℂ_[p] := ιₚ (ς₁.embedding (b : k))
  let β : ℂ_[p] := ιₚ (ς₂.embedding (b : k))
  let W_blk : MvPowerSeries (↥A₁ ⊕ ↥A₂) ℂ_[p] :=
    killCompl e_pair ((W_int.map embValRing.subtype).map ιₚ)
  have hW_blk_int : WildThetaDisc.IntegralCoeffs W_blk := by
    intro d
    dsimp only [W_blk]
    rw [coeff_killCompl, coeff_map, coeff_map]
    exact (coeff (d.embDomain e_pair) W_int).2
  have hG_eq :
      WildThetaDisc.blockScale α 1 G * WildThetaDisc.blockScale 1 0 G * WildThetaDisc.blockScale 0 β G =
        (WildThetaDisc.blockScale 1 β G * WildThetaDisc.blockScale α 0 G * WildThetaDisc.blockScale 0 1 G) *
          W_blk := by
    have h1 := congrArg (fun F ↦ killCompl e_pair (F.map ιₚ)) heq_W
    simp only [map_mul] at h1
    rw [hkill_subB Φb 1 (ς₁.embedding b) 1 hΦ₁ (fun _ ↦ rfl),
      hkill_subB 1 0 1 0 (fun _ ↦ rfl) (fun _ ↦ rfl),
      hkill_subB 0 Φb 0 (ς₂.embedding b) (fun _ ↦ rfl) hΦ₂,
      hkill_subB 1 Φb 1 (ς₂.embedding b) (fun _ ↦ rfl) hΦ₂,
      hkill_subB Φb 0 (ς₁.embedding b) 0 hΦ₁ (fun _ ↦ rfl),
      hkill_subB 0 1 0 1 (fun _ ↦ rfl) (fun _ ↦ rfl),
      map_one, map_zero] at h1
    exact h1
  have hB_init1 : constantCoeff B_init = 1 := by
    dsimp only [B_init]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_map, constantCoeff_rename,
      ← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply,
      inv_mul_cancel₀ hb₀_ne, map_one]
  dsimp only
  rw [blockAdjointQuotient_eq_of_blockScale_eq B_init hB_init1 e α β W_blk hG_eq]
  exact hW_blk_int

/-! ### G1(i): Geometric `WildThetaDisc.HasIntegralCube` on the signed basis `B` from ONE 1-copy origin `IntegralMarkedDisk p` -/

/-- Step 1–2 of G1(i): complex constancy of the global theorem-of-the-cube frame on
`(M.group ⊗ M.group) ⊗ M.group` from `M.line.picClass.CubeLaw` and `ahMultiplier_cube_eq`. -/
private theorem VacuumDescent.CubicalFibreModel.SignedCharts.cube_basis_const
    {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M E)
    (hcube : M.line.picClass.CubeLaw) :
    let G3 := (M.group ⊗ M.group) ⊗ M.group
    let p01 : G3 ⟶ M.group ⊗ M.group := CartesianMonoidalCategory.fst (M.group ⊗ M.group) M.group
    let q0 : G3 ⟶ M.group := p01 ≫ CartesianMonoidalCategory.fst M.group M.group
    let q1 : G3 ⟶ M.group := p01 ≫ CartesianMonoidalCategory.snd M.group M.group
    let q2 : G3 ⟶ M.group := CartesianMonoidalCategory.snd (M.group ⊗ M.group) M.group
    let L₁ := ((M.line.pull (q0 + q1 + q2).left).mul (M.line.pull q0.left)).mul
      ((M.line.pull q1.left).mul (M.line.pull q2.left))
    let L₂ := (((M.line.pull (q0 + q2).left).mul (M.line.pull (q0 + q1).left)).mul
      (M.line.pull (q1 + q2).left)).mul (M.line.pull (0 : G3 ⟶ M.group).left)
    ∃ (f_cube : ((M.chart × M.chart) × (M.chart × M.chart)) ×
        (((M.chart × M.chart) × M.chart) × M.chart) → PointFn G3.left) (c_cube : ℂ),
      (L₁.mul L₂.inv).IsFrame f_cube ∧
      ∀ (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : M.chart),
        LandsIn (C.point (z₀ + z₁ + z₂)) (M.line.opens i₁) →
        LandsIn (C.point z₀) (M.line.opens i₂) →
        LandsIn (C.point z₁) (M.line.opens i₃) →
        LandsIn (C.point z₂) (M.line.opens i₄) →
        LandsIn (C.point (z₀ + z₂)) (M.line.opens j₁) →
        LandsIn (C.point (z₀ + z₁)) (M.line.opens j₂) →
        LandsIn (C.point (z₁ + z₂)) (M.line.opens j₃) →
        LandsIn (C.point 0) (M.line.opens j₄) →
        ((C.basis (z₀ + z₁ + z₂) i₁ * C.basis z₀ i₂) * (C.basis z₁ i₃ * C.basis z₂ i₄)) *
          f_cube (((i₁, i₂), (i₃, i₄)), (((j₁, j₂), j₃), j₄)) _
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁)) (C.expMap z₂)).left =
        c_cube * (((C.basis (z₀ + z₂) j₁ * C.basis (z₀ + z₁) j₂) * C.basis (z₁ + z₂) j₃) *
            C.basis 0 j₄) := by
  classical
  let G3 := (M.group ⊗ M.group) ⊗ M.group
  let p01 : G3 ⟶ M.group ⊗ M.group := CartesianMonoidalCategory.fst (M.group ⊗ M.group) M.group
  let q0 : G3 ⟶ M.group := p01 ≫ CartesianMonoidalCategory.fst M.group M.group
  let q1 : G3 ⟶ M.group := p01 ≫ CartesianMonoidalCategory.snd M.group M.group
  let q2 : G3 ⟶ M.group := CartesianMonoidalCategory.snd (M.group ⊗ M.group) M.group
  let L₁ := ((M.line.pull (q0 + q1 + q2).left).mul (M.line.pull q0.left)).mul
    ((M.line.pull q1.left).mul (M.line.pull q2.left))
  let L₂ := (((M.line.pull (q0 + q2).left).mul (M.line.pull (q0 + q1).left)).mul
    (M.line.pull (q1 + q2).left)).mul (M.line.pull (0 : G3 ⟶ M.group).left)
  have hcls : L₁.picClass = L₂.picClass := by
    have hc := hcube q0 q1 q2
    simp only [L₁, L₂, New.LineBundle.picClass_mul, ← New.Pic.pull_picClass]
    simp only [New.Pic.atPoint] at hc
    linear_combination (norm := module) hc
  obtain ⟨f_cube, hf_cube⟩ := New.LineBundle.picClass_eq_iff.mp hcls
  let pt3 (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) : Spec (CommRingCat.of ℂ) ⟶ G3.left :=
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁)) (C.expMap z₂)).left
  have hpt_q0 (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) : pt3 z₀ z₁ z₂ ≫ q0.left = C.point z₀ := by
    change (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
      (C.expMap z₂) ≫ (p01 ≫ CartesianMonoidalCategory.fst M.group M.group)).left = _
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
  have hpt_q1 (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) : pt3 z₀ z₁ z₂ ≫ q1.left = C.point z₁ := by
    change (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
      (C.expMap z₂) ≫ (p01 ≫ CartesianMonoidalCategory.snd M.group M.group)).left = _
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  have hpt_q2 (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) : pt3 z₀ z₁ z₂ ≫ q2.left = C.point z₂ :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd _ _)
  have hpt_012 (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) :
      pt3 z₀ z₁ z₂ ≫ (q0 + q1 + q2).left = C.point (z₀ + z₁ + z₂) := by
    change (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
      (C.expMap z₂) ≫ (q0 + q1 + q2)).left = _
    rw [comp_add, comp_add]
    have h0 : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
        (C.expMap z₂) ≫ q0 = C.expMap z₀ := by
      dsimp only [q0, p01]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
    have h1 : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
        (C.expMap z₂) ≫ q1 = C.expMap z₁ := by
      dsimp only [q1, p01]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
    have h2 : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
        (C.expMap z₂) ≫ q2 = C.expMap z₂ := CartesianMonoidalCategory.lift_snd _ _
    rw [h0, h1, h2, ← map_add, ← map_add]
  have hpt_02 (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) :
      pt3 z₀ z₁ z₂ ≫ (q0 + q2).left = C.point (z₀ + z₂) := by
    change (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
      (C.expMap z₂) ≫ (q0 + q2)).left = _
    rw [comp_add]
    have h0 : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
        (C.expMap z₂) ≫ q0 = C.expMap z₀ := by
      dsimp only [q0, p01]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
    have h2 : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
        (C.expMap z₂) ≫ q2 = C.expMap z₂ := CartesianMonoidalCategory.lift_snd _ _
    rw [h0, h2, ← map_add]
  have hpt_01 (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) :
      pt3 z₀ z₁ z₂ ≫ (q0 + q1).left = C.point (z₀ + z₁) := by
    change (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
      (C.expMap z₂) ≫ (q0 + q1)).left = _
    rw [comp_add]
    have h0 : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
        (C.expMap z₂) ≫ q0 = C.expMap z₀ := by
      dsimp only [q0, p01]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
    have h1 : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
        (C.expMap z₂) ≫ q1 = C.expMap z₁ := by
      dsimp only [q1, p01]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
    rw [h0, h1, ← map_add]
  have hpt_12 (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) :
      pt3 z₀ z₁ z₂ ≫ (q1 + q2).left = C.point (z₁ + z₂) := by
    change (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
      (C.expMap z₂) ≫ (q1 + q2)).left = _
    rw [comp_add]
    have h1 : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
        (C.expMap z₂) ≫ q1 = C.expMap z₁ := by
      dsimp only [q1, p01]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
    have h2 : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
        (C.expMap z₂) ≫ q2 = C.expMap z₂ := CartesianMonoidalCategory.lift_snd _ _
    rw [h1, h2, ← map_add]
  have hpt_zero (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) :
      pt3 z₀ z₁ z₂ ≫ (0 : G3 ⟶ M.group).left = C.point 0 := by
    change (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap z₁))
      (C.expMap z₂) ≫ (0 : G3 ⟶ M.group)).left = (C.expMap 0).left
    rw [AddMonObj.comp_zero, map_zero]
  choose J hJ using fun z : InfinitePlace E × Unit → ℂ ↦ M.line.exists_landsIn (C.point z)
  have hflands {z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ} {i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : M.chart}
      (hi₁ : LandsIn (C.point (z₀ + z₁ + z₂)) (M.line.opens i₁))
      (hi₂ : LandsIn (C.point z₀) (M.line.opens i₂))
      (hi₃ : LandsIn (C.point z₁) (M.line.opens i₃))
      (hi₄ : LandsIn (C.point z₂) (M.line.opens i₄))
      (hj₁ : LandsIn (C.point (z₀ + z₂)) (M.line.opens j₁))
      (hj₂ : LandsIn (C.point (z₀ + z₁)) (M.line.opens j₂))
      (hj₃ : LandsIn (C.point (z₁ + z₂)) (M.line.opens j₃))
      (hj₄ : LandsIn (C.point 0) (M.line.opens j₄)) :
      LandsIn (pt3 z₀ z₁ z₂) ((L₁.mul L₂.inv).opens (((i₁, i₂), (i₃, i₄)), (((j₁, j₂), j₃), j₄))) :=
    landsIn_inf.mpr
      ⟨landsIn_inf.mpr
        ⟨landsIn_inf.mpr ⟨landsIn_preimage.mpr (hpt_012 z₀ z₁ z₂ ▸ hi₁),
          landsIn_preimage.mpr (hpt_q0 z₀ z₁ z₂ ▸ hi₂)⟩,
         landsIn_inf.mpr ⟨landsIn_preimage.mpr (hpt_q1 z₀ z₁ z₂ ▸ hi₃),
          landsIn_preimage.mpr (hpt_q2 z₀ z₁ z₂ ▸ hi₄)⟩⟩,
      landsIn_inf.mpr
        ⟨landsIn_inf.mpr
          ⟨landsIn_inf.mpr ⟨landsIn_preimage.mpr (hpt_02 z₀ z₁ z₂ ▸ hj₁),
            landsIn_preimage.mpr (hpt_01 z₀ z₁ z₂ ▸ hj₂)⟩,
           landsIn_preimage.mpr (hpt_12 z₀ z₁ z₂ ▸ hj₃)⟩,
         landsIn_preimage.mpr (hpt_zero z₀ z₁ z₂ ▸ hj₄)⟩⟩
  let fn (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : M.chart) : ℂ :=
    ((C.basis (z₀ + z₁ + z₂) i₁ * C.basis z₀ i₂) * (C.basis z₁ i₃ * C.basis z₂ i₄)) *
      f_cube (((i₁, i₂), (i₃, i₄)), (((j₁, j₂), j₃), j₄)) _ (pt3 z₀ z₁ z₂) /
      (((C.basis (z₀ + z₂) j₁ * C.basis (z₀ + z₁) j₂) * C.basis (z₁ + z₂) j₃) * C.basis 0 j₄)
  let G (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) : ℂ :=
    fn z₀ z₁ z₂ (J (z₀ + z₁ + z₂)) (J z₀) (J z₁) (J z₂) (J (z₀ + z₂)) (J (z₀ + z₁)) (J (z₁ + z₂)) (J 0)
  have hG (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : M.chart)
      (hi₁ : LandsIn (C.point (z₀ + z₁ + z₂)) (M.line.opens i₁))
      (hi₂ : LandsIn (C.point z₀) (M.line.opens i₂))
      (hi₃ : LandsIn (C.point z₁) (M.line.opens i₃))
      (hi₄ : LandsIn (C.point z₂) (M.line.opens i₄))
      (hj₁ : LandsIn (C.point (z₀ + z₂)) (M.line.opens j₁))
      (hj₂ : LandsIn (C.point (z₀ + z₁)) (M.line.opens j₂))
      (hj₃ : LandsIn (C.point (z₁ + z₂)) (M.line.opens j₃))
      (hj₄ : LandsIn (C.point 0) (M.line.opens j₄)) :
      G z₀ z₁ z₂ = fn z₀ z₁ z₂ i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ := by
    have hframe := hf_cube.1.2 _ _ _ _
      (hflands (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _))
      (hflands hi₁ hi₂ hi₃ hi₄ hj₁ hj₂ hj₃ hj₄)
    have ht₁ := C.transition _ (J _) i₁ (hJ _) hi₁
    have ht₂ := C.transition _ (J _) i₂ (hJ _) hi₂
    have ht₃ := C.transition _ (J _) i₃ (hJ _) hi₃
    have ht₄ := C.transition _ (J _) i₄ (hJ _) hi₄
    have hu₁ := C.transition _ j₁ (J _) hj₁ (hJ _)
    have hu₂ := C.transition _ j₂ (J _) hj₂ (hJ _)
    have hu₃ := C.transition _ j₃ (J _) hj₃ (hJ _)
    have hu₄ := C.transition _ j₄ (J _) hj₄ (hJ _)
    simp only [L₁, L₂, New.LineBundle.mul_transition, New.LineBundle.inv_transition,
      New.LineBundle.pull_transition, Pi.mul_apply, New.PointFn.pull,
      hpt_012, hpt_q0, hpt_q1, hpt_q2, hpt_02, hpt_01, hpt_12, hpt_zero] at hframe
    have hne1 : ((C.basis (z₀ + z₂) (J _) * C.basis (z₀ + z₁) (J _)) *
        C.basis (z₁ + z₂) (J _)) * C.basis 0 (J _) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (C.nonzero _ _ (hJ _)) (C.nonzero _ _ (hJ _)))
        (C.nonzero _ _ (hJ _))) (C.nonzero _ _ (hJ _))
    have hne2 : ((C.basis (z₀ + z₂) j₁ * C.basis (z₀ + z₁) j₂) *
        C.basis (z₁ + z₂) j₃) * C.basis 0 j₄ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (C.nonzero _ _ hj₁) (C.nonzero _ _ hj₂))
        (C.nonzero _ _ hj₃)) (C.nonzero _ _ hj₄)
    apply (div_eq_div_iff hne1 hne2).mpr
    rw [hframe, ← ht₁, ← ht₂, ← ht₃, ← ht₄, ← hu₁, ← hu₂, ← hu₃, ← hu₄]
    ring
  have hdiff0 (z₁ z₂ : InfinitePlace E × Unit → ℂ) : Differentiable ℂ (fun z₀ ↦ G z₀ z₁ z₂) := by
    intro z₀
    have hhol01 : HolomorphicAt (fun w ↦ (CartesianMonoidalCategory.lift (C.expMap w) (C.expMap z₁)).left) z₀ :=
      holomorphicAt_pair_over_spec
        (fun U f hf hU ↦ C.holomorphic z₀ hf hU)
        (fun U f hf hU ↦ ⟨Filter.Eventually.of_forall fun _ ↦ hU, analyticAt_const⟩)
    have hhol_pt : HolomorphicAt (fun w ↦ pt3 w z₁ z₂) z₀ :=
      holomorphicAt_pair_over_spec hhol01
        (fun U f hf hU ↦ ⟨Filter.Eventually.of_forall fun _ ↦ hU, analyticAt_const⟩)
    have hlands := hflands (hJ (z₀ + z₁ + z₂)) (hJ z₀) (hJ z₁) (hJ z₂)
      (hJ (z₀ + z₂)) (hJ (z₀ + z₁)) (hJ (z₁ + z₂)) (hJ 0)
    obtain ⟨hnear, ha_an⟩ := hhol_pt (hf_cube.1.1 _) hlands
    have ha012 : AnalyticAt ℂ (fun w ↦ w + z₁ + z₂) z₀ :=
      ((analyticAt_id (𝕜 := ℂ) (z := z₀)).add analyticAt_const).add analyticAt_const
    have ha02 : AnalyticAt ℂ (fun w ↦ w + z₂) z₀ :=
      (analyticAt_id (𝕜 := ℂ) (z := z₀)).add analyticAt_const
    have ha01 : AnalyticAt ℂ (fun w ↦ w + z₁) z₀ :=
      (analyticAt_id (𝕜 := ℂ) (z := z₀)).add analyticAt_const
    have hne_d : ((C.basis (z₀ + z₂) (J _) * C.basis (z₀ + z₁) (J _)) *
        C.basis (z₁ + z₂) (J _)) * C.basis 0 (J _) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (C.nonzero _ _ (hJ _)) (C.nonzero _ _ (hJ _)))
        (C.nonzero _ _ (hJ _))) (C.nonzero _ _ (hJ _))
    have hd : DifferentiableAt ℂ (fun w ↦ fn w z₁ z₂
        (J (z₀ + z₁ + z₂)) (J z₀) (J z₁) (J z₂) (J (z₀ + z₂)) (J (z₀ + z₁)) (J (z₁ + z₂)) (J 0)) z₀ :=
      ((((((C.analytic _ _ (hJ _)).comp ha012).mul (C.analytic _ _ (hJ _))).mul
          (analyticAt_const.mul analyticAt_const)).mul ha_an).div
        (((((C.analytic _ _ (hJ _)).comp ha02).mul ((C.analytic _ _ (hJ _)).comp ha01)).mul
          analyticAt_const).mul analyticAt_const) hne_d).differentiableAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [hnear] with w hw
    obtain ⟨hL1, hL2⟩ := landsIn_inf.mp hw
    obtain ⟨hL1a, hL1b⟩ := landsIn_inf.mp hL1
    obtain ⟨hL1aa, hL1ab⟩ := landsIn_inf.mp hL1a
    obtain ⟨hL1ba, hL1bb⟩ := landsIn_inf.mp hL1b
    obtain ⟨hL2a, hL2b⟩ := landsIn_inf.mp hL2
    obtain ⟨hL2aa, hL2ab⟩ := landsIn_inf.mp hL2a
    obtain ⟨hL2aaa, hL2aab⟩ := landsIn_inf.mp hL2aa
    exact hG w z₁ z₂ _ _ _ _ _ _ _ _
      (hpt_012 w z₁ z₂ ▸ landsIn_preimage.mp hL1aa)
      (hpt_q0 w z₁ z₂ ▸ landsIn_preimage.mp hL1ab)
      (hpt_q1 w z₁ z₂ ▸ landsIn_preimage.mp hL1ba)
      (hpt_q2 w z₁ z₂ ▸ landsIn_preimage.mp hL1bb)
      (hpt_02 w z₁ z₂ ▸ landsIn_preimage.mp hL2aaa)
      (hpt_01 w z₁ z₂ ▸ landsIn_preimage.mp hL2aab)
      (hpt_12 w z₁ z₂ ▸ landsIn_preimage.mp hL2ab)
      (hpt_zero w z₁ z₂ ▸ landsIn_preimage.mp hL2b)
  have hdiff1 (z₀ z₂ : InfinitePlace E × Unit → ℂ) : Differentiable ℂ (fun z₁ ↦ G z₀ z₁ z₂) := by
    intro z₁
    have hhol01 : HolomorphicAt (fun w ↦ (CartesianMonoidalCategory.lift (C.expMap z₀) (C.expMap w)).left) z₁ :=
      holomorphicAt_pair_over_spec
        (fun U f hf hU ↦ ⟨Filter.Eventually.of_forall fun _ ↦ hU, analyticAt_const⟩)
        (fun U f hf hU ↦ C.holomorphic z₁ hf hU)
    have hhol_pt : HolomorphicAt (fun w ↦ pt3 z₀ w z₂) z₁ :=
      holomorphicAt_pair_over_spec hhol01
        (fun U f hf hU ↦ ⟨Filter.Eventually.of_forall fun _ ↦ hU, analyticAt_const⟩)
    have hlands := hflands (hJ (z₀ + z₁ + z₂)) (hJ z₀) (hJ z₁) (hJ z₂)
      (hJ (z₀ + z₂)) (hJ (z₀ + z₁)) (hJ (z₁ + z₂)) (hJ 0)
    obtain ⟨hnear, ha_an⟩ := hhol_pt (hf_cube.1.1 _) hlands
    have ha012 : AnalyticAt ℂ (fun w ↦ z₀ + w + z₂) z₁ :=
      (analyticAt_const.add (analyticAt_id (𝕜 := ℂ) (z := z₁))).add analyticAt_const
    have ha01 : AnalyticAt ℂ (fun w ↦ z₀ + w) z₁ :=
      analyticAt_const.add (analyticAt_id (𝕜 := ℂ) (z := z₁))
    have ha12 : AnalyticAt ℂ (fun w ↦ w + z₂) z₁ :=
      (analyticAt_id (𝕜 := ℂ) (z := z₁)).add analyticAt_const
    have hne_d : ((C.basis (z₀ + z₂) (J _) * C.basis (z₀ + z₁) (J _)) *
        C.basis (z₁ + z₂) (J _)) * C.basis 0 (J _) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (C.nonzero _ _ (hJ _)) (C.nonzero _ _ (hJ _)))
        (C.nonzero _ _ (hJ _))) (C.nonzero _ _ (hJ _))
    have hd : DifferentiableAt ℂ (fun w ↦ fn z₀ w z₂
        (J (z₀ + z₁ + z₂)) (J z₀) (J z₁) (J z₂) (J (z₀ + z₂)) (J (z₀ + z₁)) (J (z₁ + z₂)) (J 0)) z₁ :=
      ((((((C.analytic _ _ (hJ _)).comp ha012).mul analyticAt_const).mul
          ((C.analytic _ _ (hJ _)).mul analyticAt_const)).mul ha_an).div
        ((((analyticAt_const.mul ((C.analytic _ _ (hJ _)).comp ha01)).mul
          ((C.analytic _ _ (hJ _)).comp ha12)).mul analyticAt_const)) hne_d).differentiableAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [hnear] with w hw
    obtain ⟨hL1, hL2⟩ := landsIn_inf.mp hw
    obtain ⟨hL1a, hL1b⟩ := landsIn_inf.mp hL1
    obtain ⟨hL1aa, hL1ab⟩ := landsIn_inf.mp hL1a
    obtain ⟨hL1ba, hL1bb⟩ := landsIn_inf.mp hL1b
    obtain ⟨hL2a, hL2b⟩ := landsIn_inf.mp hL2
    obtain ⟨hL2aa, hL2ab⟩ := landsIn_inf.mp hL2a
    obtain ⟨hL2aaa, hL2aab⟩ := landsIn_inf.mp hL2aa
    exact hG z₀ w z₂ _ _ _ _ _ _ _ _
      (hpt_012 z₀ w z₂ ▸ landsIn_preimage.mp hL1aa)
      (hpt_q0 z₀ w z₂ ▸ landsIn_preimage.mp hL1ab)
      (hpt_q1 z₀ w z₂ ▸ landsIn_preimage.mp hL1ba)
      (hpt_q2 z₀ w z₂ ▸ landsIn_preimage.mp hL1bb)
      (hpt_02 z₀ w z₂ ▸ landsIn_preimage.mp hL2aaa)
      (hpt_01 z₀ w z₂ ▸ landsIn_preimage.mp hL2aab)
      (hpt_12 z₀ w z₂ ▸ landsIn_preimage.mp hL2ab)
      (hpt_zero z₀ w z₂ ▸ landsIn_preimage.mp hL2b)
  have hdiff2 (z₀ z₁ : InfinitePlace E × Unit → ℂ) : Differentiable ℂ (fun z₂ ↦ G z₀ z₁ z₂) := by
    intro z₂
    have hhol_pt : HolomorphicAt (fun w ↦ pt3 z₀ z₁ w) z₂ :=
      holomorphicAt_pair_over_spec
        (fun U f hf hU ↦ ⟨Filter.Eventually.of_forall fun _ ↦ hU, analyticAt_const⟩)
        (fun U f hf hU ↦ C.holomorphic z₂ hf hU)
    have hlands := hflands (hJ (z₀ + z₁ + z₂)) (hJ z₀) (hJ z₁) (hJ z₂)
      (hJ (z₀ + z₂)) (hJ (z₀ + z₁)) (hJ (z₁ + z₂)) (hJ 0)
    obtain ⟨hnear, ha_an⟩ := hhol_pt (hf_cube.1.1 _) hlands
    have ha012 : AnalyticAt ℂ (fun w ↦ z₀ + z₁ + w) z₂ :=
      analyticAt_const.add (analyticAt_id (𝕜 := ℂ) (z := z₂))
    have ha02 : AnalyticAt ℂ (fun w ↦ z₀ + w) z₂ :=
      analyticAt_const.add (analyticAt_id (𝕜 := ℂ) (z := z₂))
    have ha12 : AnalyticAt ℂ (fun w ↦ z₁ + w) z₂ :=
      analyticAt_const.add (analyticAt_id (𝕜 := ℂ) (z := z₂))
    have hne_d : ((C.basis (z₀ + z₂) (J _) * C.basis (z₀ + z₁) (J _)) *
        C.basis (z₁ + z₂) (J _)) * C.basis 0 (J _) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (C.nonzero _ _ (hJ _)) (C.nonzero _ _ (hJ _)))
        (C.nonzero _ _ (hJ _))) (C.nonzero _ _ (hJ _))
    have hd : DifferentiableAt ℂ (fun w ↦ fn z₀ z₁ w
        (J (z₀ + z₁ + z₂)) (J z₀) (J z₁) (J z₂) (J (z₀ + z₂)) (J (z₀ + z₁)) (J (z₁ + z₂)) (J 0)) z₂ :=
      ((((((C.analytic _ _ (hJ _)).comp ha012).mul analyticAt_const).mul
          (analyticAt_const.mul (C.analytic _ _ (hJ _)))).mul ha_an).div
        (((((C.analytic _ _ (hJ _)).comp ha02).mul analyticAt_const).mul
          ((C.analytic _ _ (hJ _)).comp ha12)).mul analyticAt_const) hne_d).differentiableAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [hnear] with w hw
    obtain ⟨hL1, hL2⟩ := landsIn_inf.mp hw
    obtain ⟨hL1a, hL1b⟩ := landsIn_inf.mp hL1
    obtain ⟨hL1aa, hL1ab⟩ := landsIn_inf.mp hL1a
    obtain ⟨hL1ba, hL1bb⟩ := landsIn_inf.mp hL1b
    obtain ⟨hL2a, hL2b⟩ := landsIn_inf.mp hL2
    obtain ⟨hL2aa, hL2ab⟩ := landsIn_inf.mp hL2a
    obtain ⟨hL2aaa, hL2aab⟩ := landsIn_inf.mp hL2aa
    exact hG z₀ z₁ w _ _ _ _ _ _ _ _
      (hpt_012 z₀ z₁ w ▸ landsIn_preimage.mp hL1aa)
      (hpt_q0 z₀ z₁ w ▸ landsIn_preimage.mp hL1ab)
      (hpt_q1 z₀ z₁ w ▸ landsIn_preimage.mp hL1ba)
      (hpt_q2 z₀ z₁ w ▸ landsIn_preimage.mp hL1bb)
      (hpt_02 z₀ z₁ w ▸ landsIn_preimage.mp hL2aaa)
      (hpt_01 z₀ z₁ w ▸ landsIn_preimage.mp hL2aab)
      (hpt_12 z₀ z₁ w ▸ landsIn_preimage.mp hL2ab)
      (hpt_zero z₀ z₁ w ▸ landsIn_preimage.mp hL2b)
  have hper_all (l₀ l₁ l₂ : Unit → E) (hl₀ : l₀ ∈ idealLattice E Unit)
      (hl₁ : l₁ ∈ idealLattice E Unit) (hl₂ : l₂ ∈ idealLattice E Unit)
      (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) :
      G (z₀ + realImage l₀) (z₁ + realImage l₁) (z₂ + realImage l₂) = G z₀ z₁ z₂ := by
    have hreal_add (x y : Unit → E) : realImage (x + y) = realImage x + realImage y := by
      ext q; simp [realImage_apply, add_div]
    have h012 : (z₀ + realImage l₀) + (z₁ + realImage l₁) + (z₂ + realImage l₂) =
        (z₀ + z₁ + z₂) + realImage (l₀ + l₁ + l₂) := by rw [hreal_add, hreal_add]; abel
    have h02 : (z₀ + realImage l₀) + (z₂ + realImage l₂) = (z₀ + z₂) + realImage (l₀ + l₂) := by
      rw [hreal_add]; abel
    have h01 : (z₀ + realImage l₀) + (z₁ + realImage l₁) = (z₀ + z₁) + realImage (l₀ + l₁) := by
      rw [hreal_add]; abel
    have h12 : (z₁ + realImage l₁) + (z₂ + realImage l₂) = (z₁ + z₂) + realImage (l₁ + l₂) := by
      rw [hreal_add]; abel
    have hpt_per : pt3 (z₀ + realImage l₀) (z₁ + realImage l₁) (z₂ + realImage l₂) = pt3 z₀ z₁ z₂ := by
      dsimp only [pt3]
      rw [map_add, map_add, map_add, C.period l₀ hl₀, C.period l₁ hl₁, C.period l₂ hl₂,
        add_zero, add_zero, add_zero]
    have hp (l : Unit → E) (hl : l ∈ idealLattice E Unit) (w : InfinitePlace E × Unit → ℂ) :
        C.point (w + realImage l) = C.point w := by
      simp [VacuumDescent.CubicalFibreModel.SignedCharts.point, C.period l hl]
    rw [hG (z₀ + realImage l₀) (z₁ + realImage l₁) (z₂ + realImage l₂)
        (J (z₀ + z₁ + z₂)) (J z₀) (J z₁) (J z₂) (J (z₀ + z₂)) (J (z₀ + z₁)) (J (z₁ + z₂)) (J 0)
        (by rw [h012, hp _ (add_mem (add_mem hl₀ hl₁) hl₂)]; exact hJ _)
        (by rw [hp _ hl₀]; exact hJ _)
        (by rw [hp _ hl₁]; exact hJ _)
        (by rw [hp _ hl₂]; exact hJ _)
        (by rw [h02, hp _ (add_mem hl₀ hl₂)]; exact hJ _)
        (by rw [h01, hp _ (add_mem hl₀ hl₁)]; exact hJ _)
        (by rw [h12, hp _ (add_mem hl₁ hl₂)]; exact hJ _)
        (hJ 0),
      hG z₀ z₁ z₂ _ _ _ _ _ _ _ _ (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _)]
    dsimp only [fn]
    rw [h012, h02, h01, h12, hpt_per,
      C.automorphy _ (add_mem (add_mem hl₀ hl₁) hl₂) _ _ (hJ _),
      C.automorphy _ hl₀ _ _ (hJ _),
      C.automorphy _ hl₁ _ _ (hJ _),
      C.automorphy _ hl₂ _ _ (hJ _),
      C.automorphy _ (add_mem hl₀ hl₂) _ _ (hJ _),
      C.automorphy _ (add_mem hl₀ hl₁) _ _ (hJ _),
      C.automorphy _ (add_mem hl₁ hl₂) _ _ (hJ _)]
    have hmul_ah := ahMultiplier_cube_eq hl₀ hl₁ hl₂ z₀ z₁ z₂
    have hne_ah : VacuumDescent.ahMultiplier (l₀ + l₂) (z₀ + z₂) *
        VacuumDescent.ahMultiplier (l₀ + l₁) (z₀ + z₁) *
        VacuumDescent.ahMultiplier (l₁ + l₂) (z₁ + z₂) ≠ 0 :=
      mul_ne_zero (mul_ne_zero
        (mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _))
        (mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)))
        (mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _))
    let fval := f_cube (((J (z₀ + z₁ + z₂), J z₀), (J z₁, J z₂)),
      (((J (z₀ + z₂), J (z₀ + z₁)), J (z₁ + z₂)), J 0)) (CommRingCat.of ℂ) (pt3 z₀ z₁ z₂)
    have hnum :
        ((VacuumDescent.ahMultiplier (l₀ + l₁ + l₂) (z₀ + z₁ + z₂) * C.basis (z₀ + z₁ + z₂) (J (z₀ + z₁ + z₂)) *
            (VacuumDescent.ahMultiplier l₀ z₀ * C.basis z₀ (J z₀))) *
          (VacuumDescent.ahMultiplier l₁ z₁ * C.basis z₁ (J z₁) *
            (VacuumDescent.ahMultiplier l₂ z₂ * C.basis z₂ (J z₂)))) * fval =
        (VacuumDescent.ahMultiplier (l₀ + l₂) (z₀ + z₂) * VacuumDescent.ahMultiplier (l₀ + l₁) (z₀ + z₁) *
            VacuumDescent.ahMultiplier (l₁ + l₂) (z₁ + z₂)) *
          (((C.basis (z₀ + z₁ + z₂) (J (z₀ + z₁ + z₂)) * C.basis z₀ (J z₀)) *
            (C.basis z₁ (J z₁) * C.basis z₂ (J z₂))) * fval) := by
      rw [← hmul_ah]; ring
    have hden :
        ((VacuumDescent.ahMultiplier (l₀ + l₂) (z₀ + z₂) * C.basis (z₀ + z₂) (J (z₀ + z₂)) *
            (VacuumDescent.ahMultiplier (l₀ + l₁) (z₀ + z₁) * C.basis (z₀ + z₁) (J (z₀ + z₁)))) *
          (VacuumDescent.ahMultiplier (l₁ + l₂) (z₁ + z₂) * C.basis (z₁ + z₂) (J (z₁ + z₂)))) *
            C.basis 0 (J 0) =
        (VacuumDescent.ahMultiplier (l₀ + l₂) (z₀ + z₂) * VacuumDescent.ahMultiplier (l₀ + l₁) (z₀ + z₁) *
            VacuumDescent.ahMultiplier (l₁ + l₂) (z₁ + z₂)) *
          (((C.basis (z₀ + z₂) (J (z₀ + z₂)) * C.basis (z₀ + z₁) (J (z₀ + z₁))) *
            C.basis (z₁ + z₂) (J (z₁ + z₂))) * C.basis 0 (J 0)) := by ring
    change _ / _ = _ / _
    rw [hnum, hden, mul_div_mul_left _ _ hne_ah]
  have hdata : IsAppellHumbert (L := realLattice E Unit) 0 1 := by simp [isAppellHumbert_iff]
  have hreal0 : realImage (0 : Unit → E) = 0 := by ext q; simp [realImage_apply]
  have hconst (z₀ z₁ z₂ : InfinitePlace E × Unit → ℂ) : G z₀ z₁ z₂ = G 0 0 0 := by
    have h1 : G z₀ z₁ z₂ = G 0 z₁ z₂ := by
      have hmem : (fun w ↦ G w z₁ z₂) ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) 1 0 := by
        refine ⟨hdiff0 z₁ z₂, fun l hl w ↦ ?_⟩
        obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
        simpa [hreal0] using hper_all γ 0 0 hγ (zero_mem _) (zero_mem _) w z₁ z₂
      simpa using hdata.apply_smul_of_nonpos hmem z₀ (by simp) 1
    have h2 : G 0 z₁ z₂ = G 0 0 z₂ := by
      have hmem : (fun w ↦ G 0 w z₂) ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) 1 0 := by
        refine ⟨hdiff1 0 z₂, fun l hl w ↦ ?_⟩
        obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
        simpa [hreal0] using hper_all 0 γ 0 (zero_mem _) hγ (zero_mem _) 0 w z₂
      simpa using hdata.apply_smul_of_nonpos hmem z₁ (by simp) 1
    have h3 : G 0 0 z₂ = G 0 0 0 := by
      have hmem : (fun w ↦ G 0 0 w) ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) 1 0 := by
        refine ⟨hdiff2 0 0, fun l hl w ↦ ?_⟩
        obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
        simpa [hreal0] using hper_all 0 0 γ (zero_mem _) (zero_mem _) hγ 0 0 w
      simpa using hdata.apply_smul_of_nonpos hmem z₂ (by simp) 1
    exact (h1.trans h2).trans h3
  refine ⟨f_cube, G 0 0 0, hf_cube, fun z₀ z₁ z₂ i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ hi₁ hi₂ hi₃ hi₄ hj₁ hj₂ hj₃ hj₄ ↦ ?_⟩
  have hne : ((C.basis (z₀ + z₂) j₁ * C.basis (z₀ + z₁) j₂) * C.basis (z₁ + z₂) j₃) * C.basis 0 j₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (C.nonzero _ _ hj₁) (C.nonzero _ _ hj₂))
      (C.nonzero _ _ hj₃)) (C.nonzero _ _ hj₄)
  exact (div_eq_iff hne).mp
    ((hG z₀ z₁ z₂ i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ hi₁ hi₂ hi₃ hi₄ hj₁ hj₂ hj₃ hj₄).symm.trans (hconst z₀ z₁ z₂))

/-- Abstract-base constant-coefficient lemma for a 3-fold product `(G ⊗ G) ⊗ G` over ANY `B : Scheme.{0}`. -/
private lemma triple_constantCoeff_eq_lift {B : Scheme.{0}} {G : Over B}
    {W : Type} [Finite W] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {bO : Spec (CommRingCat.of (embValRing (p := p))) ⟶ B}
    {pt₀ : Spec (CommRingCat.of (MvPowerSeries W (embValRing (p := p)))) ⟶ G.left}
    {pt₂ : Spec (CommRingCat.of (MvPowerSeries (W ⊕ W) (embValRing (p := p)))) ⟶ (G ⊗ G).left}
    {pt₃ : Spec (CommRingCat.of (MvPowerSeries ((W ⊕ W) ⊕ W) (embValRing (p := p)))) ⟶ ((G ⊗ G) ⊗ G).left}
    (zO : Over.mk bO ⟶ G)
    (h₃_hom : pt₃ ≫ ((G ⊗ G) ⊗ G).hom = specMap (MvPowerSeries.C (σ := (W ⊕ W) ⊕ W) (R := embValRing (p := p))) ≫ bO)
    (h₃_fst : pt₃ ≫ (CartesianMonoidalCategory.fst (G ⊗ G) G).left =
      specMap (rename (R := embValRing (p := p)) Sum.inl).toRingHom ≫ pt₂)
    (h₃_snd : pt₃ ≫ (CartesianMonoidalCategory.snd (G ⊗ G) G).left =
      specMap (rename (R := embValRing (p := p)) Sum.inr).toRingHom ≫ pt₀)
    (h₂_cc : specMap (constantCoeff (σ := W ⊕ W) (R := embValRing (p := p))) ≫ pt₂ =
      (CartesianMonoidalCategory.lift zO zO).left)
    (h₀_cc : specMap (constantCoeff (σ := W) (R := embValRing (p := p))) ≫ pt₀ = zO.left) :
    specMap (constantCoeff (σ := (W ⊕ W) ⊕ W) (R := embValRing (p := p))) ≫ pt₃ =
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift zO zO) zO).left := by
  have hbase_lhs :
      (specMap (constantCoeff (σ := (W ⊕ W) ⊕ W) (R := embValRing (p := p))) ≫ pt₃) ≫ ((G ⊗ G) ⊗ G).hom = bO := by
    rw [Category.assoc, h₃_hom, ← Category.assoc, specMap_constantCoeff_comp_C, Category.id_comp]
  let mL : Over.mk bO ⟶ (G ⊗ G) ⊗ G :=
    Over.homMk (specMap (constantCoeff (σ := (W ⊕ W) ⊕ W) (R := embValRing (p := p))) ≫ pt₃) hbase_lhs
  suffices h : mL = CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift zO zO) zO from
    congrArg Over.Hom.left h
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.lift_fst]
    apply Over.OverMorphism.ext
    change (specMap constantCoeff ≫ pt₃) ≫ (CartesianMonoidalCategory.fst (G ⊗ G) G).left =
      (CartesianMonoidalCategory.lift zO zO).left
    rw [Category.assoc, h₃_fst, ← Category.assoc, specMap_constantCoeff_comp_rename]
    exact h₂_cc
  · rw [CartesianMonoidalCategory.lift_snd]
    apply Over.OverMorphism.ext
    change (specMap constantCoeff ≫ pt₃) ≫ (CartesianMonoidalCategory.snd (G ⊗ G) G).left = zO.left
    rw [Category.assoc, h₃_snd, ← Category.assoc, specMap_constantCoeff_comp_rename]
    exact h₀_cc

/-- Abstract-base zero-evaluation lemma for `((G ⊗ G) ⊗ G ⟶ G)` over ANY `B : Scheme.{0}`. -/
private lemma lift3_zero_comp_left {B : Scheme.{0}} {G : Over B} [AddObj G]
    {T : Scheme.{0}} (b : T ⟶ B)
    (g : (G ⊗ G) ⊗ G ⟶ G)
    (hg0 : (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (0 : Over.mk (𝟙 B) ⟶ G) 0) 0) ≫ g = 0) :
    let zO : Over.mk b ⟶ G :=
      Over.homMk (b ≫ (0 : Over.mk (𝟙 B) ⟶ G).left)
        (by rw [Category.assoc, (0 : Over.mk (𝟙 B) ⟶ G).w]; exact Category.comp_id b)
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift zO zO) zO).left ≫ g.left =
      b ≫ (0 : Over.mk (𝟙 B) ⟶ G).left := by
  intro zO
  let b_over : Over.mk b ⟶ Over.mk (𝟙 B) := Over.homMk b (Category.comp_id _)
  have h02 : CartesianMonoidalCategory.lift zO zO =
      b_over ≫ CartesianMonoidalCategory.lift (0 : Over.mk (𝟙 B) ⟶ G) 0 := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [b_over] <;> exact Over.OverMorphism.ext rfl
  have h1 : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift zO zO) zO =
      b_over ≫ CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (0 : Over.mk (𝟙 B) ⟶ G) 0) 0 := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, CartesianMonoidalCategory.lift_fst]; exact h02
    · simp [b_over]; exact Over.OverMorphism.ext rfl
  exact congrArg Over.Hom.left (show CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift zO zO) zO ≫ g =
    b_over ≫ 0 by rw [h1, Category.assoc, hg0])

/-- Abstract-base 3-fold `IntegralMarkedDisk p` lift over `Spec R` (keeps `G`, `X`, `b`, `bC`
abstract to avoid `Spec (CommRingCat.of (𝓞 K))` kernel unfolding inside `exists_pair`). -/
private theorem triple_disk_of_abstract_originDisk
    {R : Type} [CommRing R] {X : Type} [Fintype X] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {G : Over (Spec (CommRingCat.of R))} [AddObj G]
    {b : Spec (CommRingCat.of (embValRing (p := p))) ⟶ Spec (CommRingCat.of R)}
    {bC : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of R)}
    (hbaseC : specMap (embValRing (p := p)).subtype ≫ b = bC)
    (e : (X → ℂ) → (Over.mk bC ⟶ G))
    (he_hol : HolomorphicAt (fun z : X → ℂ ↦ (e z).left) 0)
    (D₀ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : X → ℂ ↦ (e z).left))
    (hD₀_base : D₀.point ≫ G.hom = specMap (MvPowerSeries.C (σ := X) (R := embValRing (p := p))) ≫ b)
    (hD₀_zero : specMap (constantCoeff (σ := X) (R := embValRing (p := p))) ≫ D₀.point =
      b ≫ (0 : Over.mk (𝟙 _) ⟶ G).left)
    {U : G.left.Opens} (hi : LandsIn D₀.point U) :
    ∃ D₃ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p
        (fun w : (X ⊕ X) ⊕ X → ℂ ↦
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift (e (w ∘ Sum.inl ∘ Sum.inl))
              (e (w ∘ Sum.inl ∘ Sum.inr)))
            (e (w ∘ Sum.inr))).left),
      ∀ (g : (G ⊗ G) ⊗ G ⟶ G),
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (0 : Over.mk (𝟙 _) ⟶ G) 0) 0) ≫ g = 0 →
        LandsIn (D₃.point ≫ g.left) U := by
  let φ_over (z : X → ℂ) : Over.mk (specMap (embValRing (p := p)).subtype ≫ b) ⟶ G :=
    Over.homMk (e z).left ((e z).w.trans hbaseC.symm)
  obtain ⟨D₂_raw, hD₂_hom, hD₂_fst, hD₂_snd⟩ :=
    VacuumDescent.CubicalFibreModel.IntegralMarkedDisk.exists_pair (φ := φ_over) (ψ := φ_over)
      D₀ D₀ hD₀_base hD₀_base he_hol he_hol
  let φ₂_over (w : X ⊕ X → ℂ) : Over.mk (specMap (embValRing (p := p)).subtype ≫ b) ⟶ G ⊗ G :=
    CartesianMonoidalCategory.lift (φ_over (w ∘ Sum.inl)) (φ_over (w ∘ Sum.inr))
  have hφ₂_hol : HolomorphicAt (fun w ↦ (φ₂_over w).left) 0 := by
    have h1 : HolomorphicAt (fun w : X ⊕ X → ℂ ↦ (φ_over (w ∘ Sum.inl)).left) 0 := by
      let L₁ : (X ⊕ X → ℂ) →L[ℂ] (X → ℂ) :=
        ContinuousLinearMap.pi fun q ↦ ContinuousLinearMap.proj (Sum.inl q)
      intro W f hf hW
      have hL0 : L₁ 0 = 0 := map_zero L₁
      obtain ⟨hnear, han⟩ := he_hol hf hW
      refine ⟨?_, AnalyticAt.comp (g := fun z ↦ f _ (e z).left) (f := L₁) (hL0.symm ▸ han) (L₁.analyticAt 0)⟩
      have ht := L₁.continuous.continuousAt (x := 0); rw [ContinuousAt, hL0] at ht; exact ht.eventually hnear
    have h2 : HolomorphicAt (fun w : X ⊕ X → ℂ ↦ (φ_over (w ∘ Sum.inr)).left) 0 := by
      let L₂ : (X ⊕ X → ℂ) →L[ℂ] (X → ℂ) :=
        ContinuousLinearMap.pi fun q ↦ ContinuousLinearMap.proj (Sum.inr q)
      intro W f hf hW
      have hL0 : L₂ 0 = 0 := map_zero L₂
      obtain ⟨hnear, han⟩ := he_hol hf hW
      refine ⟨?_, AnalyticAt.comp (g := fun z ↦ f _ (e z).left) (f := L₂) (hL0.symm ▸ han) (L₂.analyticAt 0)⟩
      have ht := L₂.continuous.continuousAt (x := 0); rw [ContinuousAt, hL0] at ht; exact ht.eventually hnear
    exact holomorphicAt_pair_over_spec h1 h2
  obtain ⟨D₃_raw, hD₃_hom, hD₃_fst, hD₃_snd⟩ :=
    VacuumDescent.CubicalFibreModel.IntegralMarkedDisk.exists_pair (φ := φ₂_over) (ψ := φ_over)
      D₂_raw D₀ hD₂_hom hD₀_base hφ₂_hol he_hol
  have hpt3_eq (w : (X ⊕ X) ⊕ X → ℂ) :
      (CartesianMonoidalCategory.lift (φ₂_over (w ∘ Sum.inl)) (φ_over (w ∘ Sum.inr))).left =
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (e (w ∘ Sum.inl ∘ Sum.inl))
            (e (w ∘ Sum.inl ∘ Sum.inr)))
          (e (w ∘ Sum.inr))).left := by
    have h_inner : φ₂_over (w ∘ Sum.inl) =
        (Over.homMk (CartesianMonoidalCategory.lift (e (w ∘ Sum.inl ∘ Sum.inl))
            (e (w ∘ Sum.inl ∘ Sum.inr))).left
          ((CartesianMonoidalCategory.lift (e (w ∘ Sum.inl ∘ Sum.inl))
            (e (w ∘ Sum.inl ∘ Sum.inr))).w.trans hbaseC.symm) :
          Over.mk (specMap (embValRing (p := p)).subtype ≫ b) ⟶ G ⊗ G) := by
      apply Over.OverMorphism.ext
      exact lift_left_eq_of_base_eq hbaseC (e (w ∘ Sum.inl ∘ Sum.inl)) (e (w ∘ Sum.inl ∘ Sum.inr))
    rw [h_inner]
    exact lift_left_eq_of_base_eq hbaseC
      (CartesianMonoidalCategory.lift (e (w ∘ Sum.inl ∘ Sum.inl)) (e (w ∘ Sum.inl ∘ Sum.inr)))
      (e (w ∘ Sum.inr))
  let D₃ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p
      (fun w : (X ⊕ X) ⊕ X → ℂ ↦
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (e (w ∘ Sum.inl ∘ Sum.inl))
            (e (w ∘ Sum.inl ∘ Sum.inr)))
          (e (w ∘ Sum.inr))).left) :=
    { point := D₃_raw.point
      center := D₃_raw.center.trans (hpt3_eq 0)
      reads := fun f hf hV ↦ by
        have hr := D₃_raw.reads f hf hV
        have hfun : (fun w ↦ f (CommRingCat.of ℂ)
            (CartesianMonoidalCategory.lift (φ₂_over (w ∘ Sum.inl)) (φ_over (w ∘ Sum.inr))).left) =
            fun w ↦ f (CommRingCat.of ℂ)
              (CartesianMonoidalCategory.lift
                (CartesianMonoidalCategory.lift (e (w ∘ Sum.inl ∘ Sum.inl))
                  (e (w ∘ Sum.inl ∘ Sum.inr)))
                (e (w ∘ Sum.inr))).left := funext fun w ↦ by rw [hpt3_eq]
        exact hfun ▸ hr }
  let zO : Over.mk b ⟶ G :=
    Over.homMk (b ≫ (0 : Over.mk (𝟙 _) ⟶ G).left)
      (by rw [Category.assoc, (0 : Over.mk (𝟙 _) ⟶ G).w]; exact Category.comp_id _)
  have hD₂_zero :
      specMap (constantCoeff (σ := X ⊕ X) (R := embValRing (p := p))) ≫ D₂_raw.point =
        (CartesianMonoidalCategory.lift zO zO).left :=
    pair_constantCoeff_eq_lift zO hD₂_hom hD₂_fst hD₂_snd hD₀_zero
  have hD₃_zero :
      specMap (constantCoeff (σ := (X ⊕ X) ⊕ X) (R := embValRing (p := p))) ≫ D₃.point =
        (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift zO zO) zO).left :=
    triple_constantCoeff_eq_lift zO hD₃_hom hD₃_fst hD₃_snd hD₂_zero hD₀_zero
  refine ⟨D₃, fun g hg0 ↦ ?_⟩
  apply New.MarkedFrame.landsIn_of_constantCoeff
  rw [← Category.assoc, hD₃_zero, lift3_zero_comp_left b g hg0, ← hD₀_zero]
  exact hi.comp _

/-- Step 3–4 of G1(i): lifts ONE 1-copy origin `IntegralMarkedDisk p` `D` to the 3-fold product
`(M.group ⊗ M.group) ⊗ M.group` (`D₃`), landing in `M.line.opens i` under every zero-preserving
morphism `g : (M.group ⊗ M.group) ⊗ M.group ⟶ M.group`. -/
private theorem VacuumDescent.CubicalFibreModel.SignedCharts.originDisk_triple_landsIn_and_reads
    {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M E)
    (x : (InfinitePlace E × Unit → ℂ) → (InfinitePlace E × Unit → ℂ))
    (hx0 : x 0 = 0) (hx_an : AnalyticAt ℂ x 0)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p
      (fun z ↦ (C.integralChartPoint (p := p) (x z)).left))
    {i : M.chart} (hi : LandsIn (C.originDisk x D).point (M.line.opens i)) :
    ∃ D₃ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p
        (fun w : ((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕ (InfinitePlace E × Unit) → ℂ ↦
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift (C.expMap (x (w ∘ Sum.inl ∘ Sum.inl)))
              (C.expMap (x (w ∘ Sum.inl ∘ Sum.inr))))
            (C.expMap (x (w ∘ Sum.inr)))).left),
      ∀ (g : (M.group ⊗ M.group) ⊗ M.group ⟶ M.group),
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (0 : Over.mk (𝟙 _) ⟶ M.group) 0) 0) ≫ g = 0 →
        LandsIn (D₃.point ≫ g.left) (M.line.opens i) := by
  have hφ_hol : HolomorphicAt (fun z : InfinitePlace E × Unit → ℂ ↦ C.point (x z)) 0 := by
    intro U f hf hU
    obtain ⟨hnear, han⟩ := C.holomorphic (x 0) hf hU
    refine ⟨hx_an.continuousAt.tendsto.eventually hnear, ?_⟩
    exact AnalyticAt.comp (g := fun v ↦ f _ (C.point v)) (f := x) han hx_an
  exact triple_disk_of_abstract_originDisk (R := 𝓞 K) (G := M.group)
    ((Spec.map_comp _ _).symm : specMap (embValRing (p := p)).subtype ≫
      VacuumDescent.CubicalFibreModel.integralBase σ p =
      VacuumDescent.CubicalFibreModel.complexBase σ)
    (fun z ↦ C.expMap (x z)) hφ_hol (C.originDisk x D)
    (C.originDisk_comp_hom x hx_an D) (C.originDisk_constantCoeff_eq_origin x hx0 D) hi

/-- Pure `ReadsTaylor` composition with a 3-copy linear combination
`a₀ • X_0 + a₁ • X_1 + a₂ • X_2` on `(W ⊕ W) ⊕ W`. -/
private theorem readsTaylor_subst_triple {W : Type} [Fintype W]
    (F : MvPowerSeries W ℂ) (g : (W → ℂ) → ℂ) (hg : VacuumDescent.CubicalFibreModel.ReadsTaylor F g)
    (a₀ a₁ a₂ : ℂ) :
    VacuumDescent.CubicalFibreModel.ReadsTaylor
      (F.subst fun q ↦ a₀ • MvPowerSeries.X (Sum.inl (Sum.inl q)) +
        a₁ • MvPowerSeries.X (Sum.inl (Sum.inr q)) + a₂ • MvPowerSeries.X (Sum.inr q))
      (fun w ↦ g (fun q ↦ a₀ * w (Sum.inl (Sum.inl q)) + a₁ * w (Sum.inl (Sum.inr q)) +
        a₂ * w (Sum.inr q))) := by
  intro v
  have hline : (fun z : ℂ ↦ g (fun q ↦ a₀ * (z • v) (Sum.inl (Sum.inl q)) +
      a₁ * (z • v) (Sum.inl (Sum.inr q)) + a₂ * (z • v) (Sum.inr q))) =
      fun z : ℂ ↦ g (z • fun q ↦ a₀ * v (Sum.inl (Sum.inl q)) +
        a₁ * v (Sum.inl (Sum.inr q)) + a₂ * v (Sum.inr q)) := by
    funext z; congr 1; funext q; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hline]
  refine ⟨(hg (fun q ↦ a₀ * v (Sum.inl (Sum.inl q)) + a₁ * v (Sum.inl (Sum.inr q)) + a₂ * v (Sum.inr q))).1, ?_⟩
  rw [← (hg (fun q ↦ a₀ * v (Sum.inl (Sum.inl q)) + a₁ * v (Sum.inl (Sum.inr q)) + a₂ * v (Sum.inr q))).2]
  let u3 : (W ⊕ W) ⊕ W → Unit := fun _ ↦ ()
  let u1 : W → Unit := fun _ ↦ ()
  let hX3 : HasSubst (MvPowerSeries.X (R := ℂ) ∘ u3) := HasSubst.X_comp u3
  let hX1 : HasSubst (MvPowerSeries.X (R := ℂ) ∘ u1) := HasSubst.X_comp u1
  let hV : HasSubst (v • (MvPowerSeries.X : (W ⊕ W) ⊕ W → MvPowerSeries ((W ⊕ W) ⊕ W) ℂ)) := HasSubst.smul_X v
  have hS1 : HasSubst (fun q : W ↦
      a₀ • (MvPowerSeries.X (Sum.inl (Sum.inl q)) : MvPowerSeries ((W ⊕ W) ⊕ W) ℂ) +
      a₁ • MvPowerSeries.X (Sum.inl (Sum.inr q)) + a₂ • MvPowerSeries.X (Sum.inr q)) :=
    hasSubst_of_constantCoeff_zero fun q ↦ by simp
  have hS2 : HasSubst ((fun q : W ↦ a₀ * v (Sum.inl (Sum.inl q)) +
      a₁ * v (Sum.inl (Sum.inr q)) + a₂ * v (Sum.inr q)) •
      (MvPowerSeries.X : W → MvPowerSeries W ℂ)) :=
    HasSubst.smul_X (fun q : W ↦ a₀ * v (Sum.inl (Sum.inl q)) +
      a₁ * v (Sum.inl (Sum.inr q)) + a₂ * v (Sum.inr q))
  have hq_v (q : W) :
      (a₀ • (MvPowerSeries.X (Sum.inl (Sum.inl q)) : MvPowerSeries ((W ⊕ W) ⊕ W) ℂ) +
        a₁ • MvPowerSeries.X (Sum.inl (Sum.inr q)) + a₂ • MvPowerSeries.X (Sum.inr q)).subst
          (v • (MvPowerSeries.X : (W ⊕ W) ⊕ W → MvPowerSeries ((W ⊕ W) ⊕ W) ℂ)) =
      (a₀ * v (Sum.inl (Sum.inl q))) • MvPowerSeries.X (Sum.inl (Sum.inl q)) +
        (a₁ * v (Sum.inl (Sum.inr q))) • MvPowerSeries.X (Sum.inl (Sum.inr q)) +
        (a₂ * v (Sum.inr q)) • MvPowerSeries.X (Sum.inr q) := by
    rw [← substAlgHom_apply hV, map_add, map_add, map_smul, map_smul, map_smul,
      substAlgHom_apply, substAlgHom_apply, substAlgHom_apply,
      MvPowerSeries.subst_X hV, MvPowerSeries.subst_X hV, MvPowerSeries.subst_X hV,
      Pi.smul_apply', Pi.smul_apply', Pi.smul_apply', smul_smul, smul_smul, smul_smul]
  have hS1' : HasSubst (fun q : W ↦
      (a₀ • (MvPowerSeries.X (Sum.inl (Sum.inl q)) : MvPowerSeries ((W ⊕ W) ⊕ W) ℂ) +
        a₁ • MvPowerSeries.X (Sum.inl (Sum.inr q)) + a₂ • MvPowerSeries.X (Sum.inr q)).subst
          (v • (MvPowerSeries.X : (W ⊕ W) ⊕ W → MvPowerSeries ((W ⊕ W) ⊕ W) ℂ))) :=
    hasSubst_of_constantCoeff_zero fun q ↦ by rw [hq_v q]; simp
  change rename u3 (rescale v _) = rename u1 (rescale _ F)
  simp only [rescale_eq_subst, rename_eq_subst]
  rw [subst_comp_subst_apply hS1 hV, subst_comp_subst_apply hS1' hX3, subst_comp_subst_apply hS2 hX1]
  congr 1; funext q
  rw [hq_v q, ← substAlgHom_apply hX3, map_add, map_add, map_smul, map_smul, map_smul,
    substAlgHom_apply, substAlgHom_apply, substAlgHom_apply,
    MvPowerSeries.subst_X hX3, MvPowerSeries.subst_X hX3, MvPowerSeries.subst_X hX3, Pi.smul_apply',
    ← substAlgHom_apply hX1, map_smul, substAlgHom_apply, MvPowerSeries.subst_X hX1]
  simp only [Function.comp_apply, u1, u3, add_smul]

/-- Bijection `Fin 3 × R ≃ ((R × Unit) ⊕ (R × Unit)) ⊕ (R × Unit)` matching the 3-fold product
`(M.group ⊗ M.group) ⊗ M.group` to `WildThetaDisc.cubeValue`. -/
private def tripleCubeEquiv (R : Type) :
    Fin 3 × R ≃ ((R × Unit) ⊕ (R × Unit)) ⊕ (R × Unit) where
  toFun p := match p.1 with
    | ⟨0, _⟩ => Sum.inl (Sum.inl (p.2, ()))
    | ⟨1, _⟩ => Sum.inl (Sum.inr (p.2, ()))
    | ⟨2, _⟩ => Sum.inr (p.2, ())
  invFun
    | Sum.inl (Sum.inl (r, ())) => (0, r)
    | Sum.inl (Sum.inr (r, ())) => (1, r)
    | Sum.inr (r, ()) => (2, r)
  left_inv := by rintro ⟨i, r⟩; fin_cases i <;> rfl
  right_inv := by rintro ((⟨r, ⟨⟩⟩ | ⟨r, ⟨⟩⟩) | ⟨r, ⟨⟩⟩) <;> rfl

/-- Pure `MvPowerSeries` lemma: pulling back the 3-copy sum `sub3B S` along `(tripleCubeEquiv R).toEmbedding`
produces `WildThetaDisc.cubeValue B_init S` identically! -/
private theorem killCompl_sub3B_eq_cubeValue
    {R : Type} [Fintype R] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (B : MvPowerSeries (R × Unit) ℂ) (r : R → ℂ) (b₀ : ℂ) (S : Finset (Fin 3)) :
    let a0 : ℂ := if (0 : Fin 3) ∈ S then 1 else 0
    let a1 : ℂ := if (1 : Fin 3) ∈ S then 1 else 0
    let a2 : ℂ := if (2 : Fin 3) ∈ S then 1 else 0
    let Br : MvPowerSeries (R × Unit) ℂ := B.rescale (fun q ↦ r q.1)
    let sub3B : MvPowerSeries (((R × Unit) ⊕ (R × Unit)) ⊕ (R × Unit)) ℂ :=
      Br.subst fun q ↦ a0 • MvPowerSeries.X (Sum.inl (Sum.inl q)) +
        a1 • MvPowerSeries.X (Sum.inl (Sum.inr q)) + a2 • MvPowerSeries.X (Sum.inr q)
    let B_init : MvPowerSeries R ℂ_[p] :=
      ((MvPowerSeries.rename Prod.fst (b₀⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r τ))
    killCompl (tripleCubeEquiv R).toEmbedding ((b₀⁻¹ • sub3B).map ιₚ) =
      WildThetaDisc.cubeValue B_init S := by
  classical
  intro a0 a1 a2 Br sub3B B_init
  let e3 := tripleCubeEquiv R
  -- Since `e3` is an equivalence, `killCompl e3.toEmbedding = rename e3.symm`!
  have hkill_ren (F : MvPowerSeries (((R × Unit) ⊕ (R × Unit)) ⊕ (R × Unit)) ℂ_[p]) :
      killCompl e3.toEmbedding F = MvPowerSeries.rename e3.symm F := by
    ext d
    rw [coeff_killCompl, rename_eq_subst, coeff_subst (.X_comp _), finsum_eq_single _ (d.embDomain e3.toEmbedding)]
    · have hprod : (d.embDomain e3.toEmbedding).prod
          (fun z n ↦ ((MvPowerSeries.X ∘ e3.symm : _ → MvPowerSeries (Fin 3 × R) ℂ_[p]) z) ^ n) =
          monomial d 1 := by
        rw [Finsupp.prod_embDomain]
        have hcomp (w : Fin 3 × R) :
            (MvPowerSeries.X (R := ℂ_[p]) ∘ e3.symm) (e3 w) = MvPowerSeries.X w := by
          simp only [Function.comp_apply, Equiv.symm_apply_apply]
        simp_rw [Equiv.toEmbedding_apply, hcomp]
        induction d using Finsupp.induction with
        | zero => simp [Finsupp.prod_zero_index, monomial_zero_eq_C]
        | single_add a k b ha hk ih =>
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_single_index (h := fun (z : Fin 3 × R) (n : ℕ) ↦
              (MvPowerSeries.X z : MvPowerSeries (Fin 3 × R) ℂ_[p]) ^ n) (pow_zero _), ih]
          change (monomial (Finsupp.single a 1) (1 : ℂ_[p])) ^ k * monomial b 1 = _
          rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one,
            show k • Finsupp.single a 1 = Finsupp.single a k by ext z; simp [Finsupp.single_apply]]
      rw [hprod, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro m hm
      let d' : Fin 3 × R →₀ ℕ := m.mapDomain e3.symm
      have hm_eq : d'.embDomain e3.toEmbedding = m := by
        ext z
        have h1 : z = e3 (e3.symm z) := (e3.apply_symm_apply z).symm
        conv_lhs => rw [h1]
        change (d'.embDomain e3.toEmbedding) (e3.toEmbedding (e3.symm z)) = m z
        rw [Finsupp.embDomain_apply_self]
        dsimp only [d']
        exact Finsupp.mapDomain_apply_of_injective e3.symm.injective m z
      have hprod : m.prod
          (fun z n ↦ ((MvPowerSeries.X ∘ e3.symm : _ → MvPowerSeries (Fin 3 × R) ℂ_[p]) z) ^ n) =
          monomial d' 1 := by
        rw [← hm_eq, Finsupp.prod_embDomain]
        have hcomp (w : Fin 3 × R) :
            (MvPowerSeries.X (R := ℂ_[p]) ∘ e3.symm) (e3 w) = MvPowerSeries.X w := by
          simp only [Function.comp_apply, Equiv.symm_apply_apply]
        simp_rw [Equiv.toEmbedding_apply, hcomp]
        induction d' using Finsupp.induction with
        | zero => simp [Finsupp.prod_zero_index, monomial_zero_eq_C]
        | single_add a k b ha hk ih =>
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_single_index (h := fun (z : Fin 3 × R) (n : ℕ) ↦
              (MvPowerSeries.X z : MvPowerSeries (Fin 3 × R) ℂ_[p]) ^ n) (pow_zero _), ih]
          change (monomial (Finsupp.single a 1) (1 : ℂ_[p])) ^ k * monomial b 1 = _
          rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one,
            show k • Finsupp.single a 1 = Finsupp.single a k by ext z; simp [Finsupp.single_apply]]
      have hne : d' ≠ d := fun h ↦ hm (by rw [← hm_eq, h])
      rw [hprod, coeff_monomial, ite_eq_right hne.symm, smul_zero]
  rw [hkill_ren]
  have hS0 : HasSubst (fun q : R × Unit ↦
      a0 • (MvPowerSeries.X (Sum.inl (Sum.inl q)) : MvPowerSeries (((R × Unit) ⊕ (R × Unit)) ⊕ (R × Unit)) ℂ) +
      a1 • MvPowerSeries.X (Sum.inl (Sum.inr q)) + a2 • MvPowerSeries.X (Sum.inr q)) :=
    hasSubst_of_constantCoeff_zero fun q ↦ by simp
  have hsc : b₀⁻¹ • sub3B = (b₀⁻¹ • Br).subst (fun q ↦
      a0 • MvPowerSeries.X (Sum.inl (Sum.inl q)) + a1 • MvPowerSeries.X (Sum.inl (Sum.inr q)) +
      a2 • MvPowerSeries.X (Sum.inr q)) := by
    dsimp only [sub3B]
    rw [smul_eq_C_mul, smul_eq_C_mul]
    conv_rhs => rw [← substAlgHom_apply hS0, map_mul, substAlgHom_apply, substAlgHom_apply, subst_C]
  have hBr_sc : (b₀⁻¹ • Br).map ιₚ = ((b₀⁻¹ • B).map ιₚ).rescale (fun q ↦ ιₚ (r q.1)) := by
    dsimp only [Br]
    rw [smul_eq_C_mul, map_mul, map_C, map_rescale, ← smul_eq_C_mul]
    ext d; simp [coeff_rescale, coeff_map, mul_left_comm]
  have hmap_sub : (b₀⁻¹ • sub3B).map ιₚ =
      (((b₀⁻¹ • B).map ιₚ).rescale (fun q ↦ ιₚ (r q.1))).subst (fun q ↦
        ιₚ a0 • MvPowerSeries.X (Sum.inl (Sum.inl q)) +
        ιₚ a1 • MvPowerSeries.X (Sum.inl (Sum.inr q)) +
        ιₚ a2 • MvPowerSeries.X (Sum.inr q)) := by
    rw [hsc, map_subst hS0, hBr_sc]
    congr 1; funext q
    rw [map_add, map_add, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
      map_mul, map_mul, map_mul, map_C, map_C, map_C, map_X, map_X, map_X,
      ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul]
  have hS0_p : HasSubst (fun q : R × Unit ↦
      ιₚ a0 • (MvPowerSeries.X (Sum.inl (Sum.inl q)) : MvPowerSeries (((R × Unit) ⊕ (R × Unit)) ⊕ (R × Unit)) ℂ_[p]) +
      ιₚ a1 • MvPowerSeries.X (Sum.inl (Sum.inr q)) + ιₚ a2 • MvPowerSeries.X (Sum.inr q)) :=
    hasSubst_of_constantCoeff_zero fun q ↦ by simp
  have hXe3 : HasSubst (MvPowerSeries.X (R := ℂ_[p]) ∘ e3.symm) := HasSubst.X_comp e3.symm
  rw [hmap_sub, rename_eq_subst, subst_comp_subst_apply hS0_p hXe3]
  -- Now match RHS `WildThetaDisc.cubeValue B_init S`!
  unfold WildThetaDisc.cubeValue
  have hB_init_eq : B_init = (((b₀⁻¹ • B).map ιₚ).rescale (fun q ↦ ιₚ (r q.1))).rename Prod.fst := by
    dsimp only [B_init]
    have hren_res : ∀ (F : MvPowerSeries (R × Unit) ℂ_[p]),
        (F.rescale (fun q ↦ ιₚ (r q.1))).rename Prod.fst = (F.rename Prod.fst).rescale (fun τ ↦ ιₚ (r τ)) := by
      intro F
      rw [rescale_eq_subst, rescale_eq_subst, rename_eq_subst, rename_eq_subst,
        subst_comp_subst_apply (.smul_X _) (.X_comp _), subst_comp_subst_apply (.X_comp _) (.smul_X _)]
      congr 1; funext q
      rw [← substAlgHom_apply (.X_comp _), Pi.smul_apply', map_smul, substAlgHom_apply,
        MvPowerSeries.subst_X (.X_comp _)]
      simp only [Function.comp_apply]
      rw [MvPowerSeries.subst_X (.smul_X _), Pi.smul_apply']
    rw [hren_res, rename_map]
  rw [hB_init_eq, rename_eq_subst,
    subst_comp_subst_apply (.X_comp _) (hasSubst_of_constantCoeff_zero fun τ ↦ by simp)]
  congr 1; funext ⟨τ, ⟨⟩⟩
  rw [← substAlgHom_apply hXe3, map_add, map_add, map_smul, map_smul, map_smul,
    substAlgHom_apply, substAlgHom_apply, substAlgHom_apply,
    MvPowerSeries.subst_X hXe3, MvPowerSeries.subst_X hXe3, MvPowerSeries.subst_X hXe3]
  simp only [Function.comp_apply, e3, tripleCubeEquiv, Equiv.coe_fn_symm_mk]
  rw [MvPowerSeries.subst_X (hasSubst_of_constantCoeff_zero fun τ ↦ by simp)]
  have hsum3 : (∑ i ∈ S, (MvPowerSeries.X (i, τ) : MvPowerSeries (Fin 3 × R) ℂ_[p])) =
      (if (0 : Fin 3) ∈ S then MvPowerSeries.X (0, τ) else 0) +
      (if (1 : Fin 3) ∈ S then MvPowerSeries.X (1, τ) else 0) +
      (if (2 : Fin 3) ∈ S then MvPowerSeries.X (2, τ) else 0) := by
    rw [← Fin.sum_univ_three (fun i ↦ if i ∈ S then (MvPowerSeries.X (i, τ) : MvPowerSeries (Fin 3 × R) ℂ_[p]) else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum3]
  dsimp only [a0, a1, a2]
  split_ifs <;> simp

/-- **G1(i) GEOMETRIC `WildThetaDisc.HasIntegralCube` DIRECTLY ON THE SIGNED BASIS `B` FROM ONE
1-COPY ORIGIN `IntegralMarkedDisk p` (ZERO `T`, ZERO `M.U`, ZERO `hBθ`, ANY CM FIELD `E`!):**
given ONE origin `IntegralMarkedDisk p` `D` at initial Cartier radii `r`
(`x z q := (r q.1 * s_upper q.1) * z q`) and `hcube : M.line.picClass.CubeLaw` on the integral
cubical fibre model `M`, proves `WildThetaDisc.HasIntegralCube B_init` where
`B_init := ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r τ))`! -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.hasIntegralCube_basis_of_originDisk
    {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M E)
    (hcube : M.line.picClass.CubeLaw)
    (s_upper r : InfinitePlace E → ℂ)
    (B : MvPowerSeries (InfinitePlace E × Unit) ℂ)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (InfinitePlace E × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * s_upper q.1) * z q)).left))
    {i : M.chart}
    (hi : LandsIn (C.originDisk (fun z q ↦ (r q.1 * s_upper q.1) * z q) D).point (M.line.opens i))
    (hB : VacuumDescent.CubicalFibreModel.ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * s_upper q.1) * z q) i)) :
    let B_init : MvPowerSeries (InfinitePlace E) ℂ_[p] :=
      ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r τ))
    WildThetaDisc.HasIntegralCube B_init := by
  classical
  let G3 := (M.group ⊗ M.group) ⊗ M.group
  let p01 : G3 ⟶ M.group ⊗ M.group := CartesianMonoidalCategory.fst (M.group ⊗ M.group) M.group
  let q0 : G3 ⟶ M.group := p01 ≫ CartesianMonoidalCategory.fst M.group M.group
  let q1 : G3 ⟶ M.group := p01 ≫ CartesianMonoidalCategory.snd M.group M.group
  let q2 : G3 ⟶ M.group := CartesianMonoidalCategory.snd (M.group ⊗ M.group) M.group
  let L₁ := ((M.line.pull (q0 + q1 + q2).left).mul (M.line.pull q0.left)).mul
    ((M.line.pull q1.left).mul (M.line.pull q2.left))
  let L₂ := (((M.line.pull (q0 + q2).left).mul (M.line.pull (q0 + q1).left)).mul
    (M.line.pull (q1 + q2).left)).mul (M.line.pull (0 : G3 ⟶ M.group).left)
  obtain ⟨f_cube, c_cube, hf_cube, hc_cube⟩ := C.cube_basis_const hcube
  let x : (InfinitePlace E × Unit → ℂ) → (InfinitePlace E × Unit → ℂ) := fun z q ↦ (r q.1 * s_upper q.1) * z q
  have hx0 : x 0 = 0 := by ext q; simp [x]
  have hx_an : AnalyticAt ℂ x 0 := by
    let L : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
      ContinuousLinearMap.pi fun q ↦ (r q.1 * s_upper q.1) • ContinuousLinearMap.proj q
    exact L.analyticAt 0
  let D₀ := C.originDisk x D
  obtain ⟨D₃, hlands_lin⟩ := C.originDisk_triple_landsIn_and_reads x hx0 hx_an D hi
  have hq0_0 : (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (0 : Over.mk (𝟙 _) ⟶ M.group) 0) 0) ≫ q0 = 0 := by
    dsimp only [q0, p01]; rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
  have hq1_0 : (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (0 : Over.mk (𝟙 _) ⟶ M.group) 0) 0) ≫ q1 = 0 := by
    dsimp only [q1, p01]; rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  have hq2_0 : (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (0 : Over.mk (𝟙 _) ⟶ M.group) 0) 0) ≫ q2 = 0 :=
    CartesianMonoidalCategory.lift_snd _ _
  have hlands_D₃ : LandsIn D₃.point ((L₁.mul L₂.inv).opens (((i, i), (i, i)), (((i, i), i), i))) :=
    landsIn_inf.mpr
      ⟨landsIn_inf.mpr
        ⟨landsIn_inf.mpr
          ⟨landsIn_preimage.mpr (hlands_lin (q0 + q1 + q2) (by rw [comp_add, comp_add, hq0_0, hq1_0, hq2_0, add_zero, add_zero])),
           landsIn_preimage.mpr (hlands_lin q0 hq0_0)⟩,
         landsIn_inf.mpr
          ⟨landsIn_preimage.mpr (hlands_lin q1 hq1_0),
           landsIn_preimage.mpr (hlands_lin q2 hq2_0)⟩⟩,
      landsIn_inf.mpr
        ⟨landsIn_inf.mpr
          ⟨landsIn_inf.mpr
            ⟨landsIn_preimage.mpr (hlands_lin (q0 + q2) (by rw [comp_add, hq0_0, hq2_0, add_zero])),
             landsIn_preimage.mpr (hlands_lin (q0 + q1) (by rw [comp_add, hq0_0, hq1_0, add_zero]))⟩,
           landsIn_preimage.mpr (hlands_lin (q1 + q2) (by rw [comp_add, hq1_0, hq2_0, add_zero]))⟩,
         landsIn_preimage.mpr (hlands_lin 0 (by rw [AddMonObj.comp_zero]))⟩⟩
  let U : (MvPowerSeries (((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕
      (InfinitePlace E × Unit)) (embValRing (p := p)))ˣ :=
    (hf_cube.2 (((i, i), (i, i)), (((i, i), i), i)) _ D₃.point hlands_D₃).unit
  have hU_reads : VacuumDescent.CubicalFibreModel.ReadsTaylor ((U : MvPowerSeries _ _).map embValRing.subtype)
      (fun w ↦ f_cube (((i, i), (i, i)), (((i, i), i), i)) _
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (C.expMap (x (w ∘ Sum.inl ∘ Sum.inl)))
            (C.expMap (x (w ∘ Sum.inl ∘ Sum.inr))))
          (C.expMap (x (w ∘ Sum.inr)))).left) :=
    D₃.reads (f_cube _) (hf_cube.1.1 _) hlands_D₃
  let Br : MvPowerSeries (InfinitePlace E × Unit) ℂ := B.rescale (fun q ↦ r q.1)
  have hBr_tri (a₀ a₁ a₂ : ℂ) :
      VacuumDescent.CubicalFibreModel.ReadsTaylor
        (Br.subst fun q ↦ a₀ • MvPowerSeries.X (Sum.inl (Sum.inl q)) +
          a₁ • MvPowerSeries.X (Sum.inl (Sum.inr q)) + a₂ • MvPowerSeries.X (Sum.inr q))
        (fun w ↦ C.basis (fun q ↦ a₀ * x (w ∘ Sum.inl ∘ Sum.inl) q +
          a₁ * x (w ∘ Sum.inl ∘ Sum.inr) q + a₂ * x (w ∘ Sum.inr) q) i) := by
    have hr := readsTaylor_subst_triple Br (fun z ↦ C.basis (x z) i) hB a₀ a₁ a₂
    have hfun : (fun w : ((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕ (InfinitePlace E × Unit) → ℂ ↦
        C.basis (x (fun q ↦ a₀ * w (Sum.inl (Sum.inl q)) + a₁ * w (Sum.inl (Sum.inr q)) + a₂ * w (Sum.inr q))) i) =
        fun w ↦ C.basis (fun q ↦ a₀ * x (w ∘ Sum.inl ∘ Sum.inl) q +
          a₁ * x (w ∘ Sum.inl ∘ Sum.inr) q + a₂ * x (w ∘ Sum.inr) q) i := by
      funext w; congr 1; funext q; simp only [x, Function.comp_apply]; ring
    exact hfun ▸ hr
  let sub3 (a₀ a₁ a₂ : ℂ) :
      MvPowerSeries (((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕ (InfinitePlace E × Unit)) ℂ :=
    Br.subst fun q ↦ a₀ • MvPowerSeries.X (Sum.inl (Sum.inl q)) +
      a₁ • MvPowerSeries.X (Sum.inl (Sum.inr q)) + a₂ • MvPowerSeries.X (Sum.inr q)
  have hi0 : LandsIn (C.point (x 0)) (M.line.opens i) := D₀.lands_center hi
  have heq_C :
      ((sub3 1 1 1 * sub3 1 0 0) * (sub3 0 1 0 * sub3 0 0 1)) * ((U : MvPowerSeries _ _).map embValRing.subtype) =
        MvPowerSeries.C c_cube * (((sub3 1 0 1 * sub3 1 1 0) * sub3 0 1 1) * sub3 0 0 0) := by
    have hL := (((hBr_tri 1 1 1).mul (hBr_tri 1 0 0)).mul ((hBr_tri 0 1 0).mul (hBr_tri 0 0 1))).mul hU_reads
    have hR := (readsTaylor_C (X := ((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕
        (InfinitePlace E × Unit)) c_cube).mul
      ((((hBr_tri 1 0 1).mul (hBr_tri 1 1 0)).mul (hBr_tri 0 1 1)).mul (hBr_tri 0 0 0))
    refine hL.eq_of_germ hR ?_
    have hh (a₀ a₁ a₂ : ℂ) :
        ∀ᶠ w in 𝓝 (0 : ((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕ (InfinitePlace E × Unit) → ℂ),
          LandsIn (C.point (fun q ↦ a₀ * x (w ∘ Sum.inl ∘ Sum.inl) q +
            a₁ * x (w ∘ Sum.inl ∘ Sum.inr) q + a₂ * x (w ∘ Sum.inr) q)) (M.line.opens i) := by
      have hv : Continuous (fun w : ((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕ (InfinitePlace E × Unit) → ℂ ↦
          fun q ↦ a₀ * x (w ∘ Sum.inl ∘ Sum.inl) q + a₁ * x (w ∘ Sum.inl ∘ Sum.inr) q + a₂ * x (w ∘ Sum.inr) q) := by
        refine continuous_pi fun q ↦ Continuous.add (Continuous.add ?_ ?_) ?_
        · exact continuous_const.mul (continuous_const.mul (continuous_apply (Sum.inl (Sum.inl q))))
        · exact continuous_const.mul (continuous_const.mul (continuous_apply (Sum.inl (Sum.inr q))))
        · exact continuous_const.mul (continuous_const.mul (continuous_apply (Sum.inr q)))
      have hv0 : (fun q ↦ a₀ * x ((0 : (((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕
            (InfinitePlace E × Unit)) → ℂ) ∘ Sum.inl ∘ Sum.inl) q +
          a₁ * x ((0 : (((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕
            (InfinitePlace E × Unit)) → ℂ) ∘ Sum.inl ∘ Sum.inr) q +
          a₂ * x ((0 : (((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕
            (InfinitePlace E × Unit)) → ℂ) ∘ Sum.inr) q) = x 0 := by
        funext q; simp [x]
      exact (hv.tendsto 0).eventually (by rw [hv0]; exact (C.holomorphic _ (PointFn.isRegularOn_ofSection 0) hi0).1)
    filter_upwards [hh 1 1 1, hh 1 0 0, hh 0 1 0, hh 0 0 1, hh 1 0 1, hh 1 1 0, hh 0 1 1, hh 0 0 0] with
      w h1 h2 h3 h4 h5 h6 h7 h8
    set z₀ := x (w ∘ Sum.inl ∘ Sum.inl)
    set z₁ := x (w ∘ Sum.inl ∘ Sum.inr)
    set z₂ := x (w ∘ Sum.inr)
    have he1 : (fun q ↦ (1 : ℂ) * z₀ q + 1 * z₁ q + 1 * z₂ q) = z₀ + z₁ + z₂ := by funext q; simp
    have he2 : (fun q ↦ (1 : ℂ) * z₀ q + 0 * z₁ q + 0 * z₂ q) = z₀ := by funext q; simp
    have he3 : (fun q ↦ (0 : ℂ) * z₀ q + 1 * z₁ q + 0 * z₂ q) = z₁ := by funext q; simp
    have he4 : (fun q ↦ (0 : ℂ) * z₀ q + 0 * z₁ q + 1 * z₂ q) = z₂ := by funext q; simp
    have he5 : (fun q ↦ (1 : ℂ) * z₀ q + 0 * z₁ q + 1 * z₂ q) = z₀ + z₂ := by funext q; simp
    have he6 : (fun q ↦ (1 : ℂ) * z₀ q + 1 * z₁ q + 0 * z₂ q) = z₀ + z₁ := by funext q; simp
    have he7 : (fun q ↦ (0 : ℂ) * z₀ q + 1 * z₁ q + 1 * z₂ q) = z₁ + z₂ := by funext q; simp
    have he8 : (fun q ↦ (0 : ℂ) * z₀ q + 0 * z₁ q + 0 * z₂ q) = 0 := by funext q; simp
    rw [he1] at h1; rw [he2] at h2; rw [he3] at h3; rw [he4] at h4
    rw [he5] at h5; rw [he6] at h6; rw [he7] at h7; rw [he8] at h8
    dsimp only [Pi.mul_apply]
    rw [he1, he2, he3, he4, he5, he6, he7, he8]
    exact hc_cube z₀ z₁ z₂ i i i i i i i i h1 h2 h3 h4 h5 h6 h7 h8
  -- Cancel `c_cube` and `b₀ ^ 4`, note `b₀⁻¹ • sub3 0 0 0 = 1`, and pull back via `killCompl (tripleCubeEquiv _)`.
  let b₀ : ℂ := constantCoeff B
  have hb₀_ne : b₀ ≠ 0 := by
    have h0 := congrArg PowerSeries.constantCoeff (hB 0).2
    have hL0 : PowerSeries.constantCoeff (rename (fun _ : InfinitePlace E × Unit ↦ ())
        (rescale (0 : InfinitePlace E × Unit → ℂ) Br)) = b₀ := by
      change constantCoeff (rename (fun _ : InfinitePlace E × Unit ↦ ()) (rescale (0 : InfinitePlace E × Unit → ℂ) Br)) = b₀
      rw [constantCoeff_rename, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
        Finsupp.prod_zero_index, one_mul, coeff_zero_eq_constantCoeff_apply]
      change constantCoeff (B.rescale (fun q ↦ r q.1)) = b₀
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
        coeff_zero_eq_constantCoeff_apply]
    have hR0 : PowerSeries.constantCoeff (taylorAtZero (fun z : ℂ ↦ C.basis (x (z • 0)) i)) = C.basis (x 0) i := by
      rw [constantCoeff_taylorAtZero]; simp
    rw [hL0, hR0] at h0; rw [h0]; exact C.nonzero (x 0) i hi0
  have hsub3_cc (a₀ a₁ a₂ : ℂ) : constantCoeff (sub3 a₀ a₁ a₂) = b₀ := by
    dsimp only [sub3]
    rw [constantCoeff_subst (hasSubst_of_constantCoeff_zero fun q ↦ by simp), finsum_eq_single _ 0]
    · simp only [Finsupp.prod_zero_index, map_one, smul_eq_mul, mul_one, coeff_zero_eq_constantCoeff_apply]
      change constantCoeff (B.rescale (fun q ↦ r q.1)) = b₀
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
        coeff_zero_eq_constantCoeff_apply]
    · intro d hd
      obtain ⟨q, hq⟩ : ∃ q, d q ≠ 0 := by by_contra! h; exact hd (Finsupp.ext h)
      have h0q : constantCoeff (a₀ • (MvPowerSeries.X (Sum.inl (Sum.inl q)) :
          MvPowerSeries (((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕ (InfinitePlace E × Unit)) ℂ) +
          a₁ • MvPowerSeries.X (Sum.inl (Sum.inr q)) + a₂ • MvPowerSeries.X (Sum.inr q)) = 0 := by simp
      rw [map_finsuppProd, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq)
        (by rw [map_pow, h0q, zero_pow hq]), smul_zero]
  have hsub3_000 : b₀⁻¹ • sub3 0 0 0 = 1 := by
    have h000 : sub3 0 0 0 = MvPowerSeries.C b₀ := by
      dsimp only [sub3]
      simp only [zero_smul, add_zero]
      ext d
      rw [coeff_subst (hasSubst_of_constantCoeff_zero fun _ ↦ by simp), coeff_C]
      by_cases hd : d = 0
      · subst hd; rw [ite_eq_left rfl, finsum_eq_single _ 0]
        · simp only [Finsupp.prod_zero_index, coeff_one, ite_true, smul_eq_mul, mul_one,
            coeff_zero_eq_constantCoeff_apply]
          change constantCoeff (B.rescale (fun q ↦ r q.1)) = b₀
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
            coeff_zero_eq_constantCoeff_apply]
        · intro m hm
          obtain ⟨q, hq⟩ : ∃ q, m q ≠ 0 := by by_contra! h; exact hm (Finsupp.ext h)
          rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (zero_pow hq), map_zero, smul_zero]
      · rw [ite_eq_right hd]
        refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
        by_cases hm : m = 0
        · subst hm; rw [Finsupp.prod_zero_index, coeff_one, ite_eq_right hd, smul_zero]
        · obtain ⟨q, hq⟩ : ∃ q, m q ≠ 0 := by by_contra! h; exact hm (Finsupp.ext h)
          rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hq) (zero_pow hq), map_zero, smul_zero]
    rw [h000, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hb₀_ne, map_one]
  let u₀ : (embValRing (p := p))ˣ := Units.map (constantCoeff
    (σ := ((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕ (InfinitePlace E × Unit))
    (R := embValRing (p := p))).toMonoidHom U
  have hc_cube_eq : c_cube = ((u₀ : embValRing (p := p)) : ℂ) := by
    have hcc := congrArg constantCoeff heq_C
    simp only [map_mul, constantCoeff_C, hsub3_cc, constantCoeff_map] at hcc
    have hb4 : ((b₀ * b₀) * (b₀ * b₀)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hb₀_ne hb₀_ne) (mul_ne_zero hb₀_ne hb₀_ne)
    have hcc' : ((b₀ * b₀) * (b₀ * b₀)) * ((u₀ : embValRing (p := p)) : ℂ) =
        ((b₀ * b₀) * (b₀ * b₀)) * c_cube := by
      change ((b₀ * b₀) * (b₀ * b₀)) * ((u₀ : embValRing (p := p)) : ℂ) =
        c_cube * (((b₀ * b₀) * b₀) * b₀) at hcc
      linear_combination hcc
    exact (mul_left_cancel₀ hb4 hcc').symm
  let Uinv : MvPowerSeries (((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕ (InfinitePlace E × Unit))
      (embValRing (p := p)) := ↑U⁻¹
  let W_int : MvPowerSeries (((InfinitePlace E × Unit) ⊕ (InfinitePlace E × Unit)) ⊕ (InfinitePlace E × Unit))
      (embValRing (p := p)) :=
    MvPowerSeries.C (u₀ : embValRing (p := p)) * Uinv
  have heq_W :
      (b₀⁻¹ • sub3 1 1 1) * ((b₀⁻¹ • sub3 1 0 0) * (b₀⁻¹ • sub3 0 1 0) * (b₀⁻¹ • sub3 0 0 1)) =
        ((b₀⁻¹ • sub3 1 0 1) * (b₀⁻¹ • sub3 1 1 0) * (b₀⁻¹ • sub3 0 1 1)) * (W_int.map embValRing.subtype) := by
    have hU_inv : ((U : MvPowerSeries _ _).map embValRing.subtype) * (Uinv.map embValRing.subtype) = 1 := by
      dsimp only [Uinv]; rw [← map_mul, Units.mul_inv, map_one]
    have h1 : ((sub3 1 1 1 * sub3 1 0 0) * (sub3 0 1 0 * sub3 0 0 1)) =
        (((sub3 1 0 1 * sub3 1 1 0) * sub3 0 1 1) * sub3 0 0 0) * (W_int.map embValRing.subtype) := by
      calc ((sub3 1 1 1 * sub3 1 0 0) * (sub3 0 1 0 * sub3 0 0 1))
          = (((sub3 1 1 1 * sub3 1 0 0) * (sub3 0 1 0 * sub3 0 0 1)) *
              ((U : MvPowerSeries _ _).map embValRing.subtype)) * (Uinv.map embValRing.subtype) := by
            rw [mul_assoc ((sub3 1 1 1 * sub3 1 0 0) * (sub3 0 1 0 * sub3 0 0 1)), hU_inv, mul_one]
        _ = (MvPowerSeries.C c_cube * (((sub3 1 0 1 * sub3 1 1 0) * sub3 0 1 1) * sub3 0 0 0)) *
              (Uinv.map embValRing.subtype) := by rw [heq_C]
        _ = (((sub3 1 0 1 * sub3 1 1 0) * sub3 0 1 1) * sub3 0 0 0) * (W_int.map embValRing.subtype) := by
            dsimp only [W_int]
            rw [map_mul, map_C, hc_cube_eq, mul_comm (MvPowerSeries.C _), mul_assoc]
            rfl
    have h2 : ((b₀⁻¹ • sub3 1 1 1) * (b₀⁻¹ • sub3 1 0 0)) * ((b₀⁻¹ • sub3 0 1 0) * (b₀⁻¹ • sub3 0 0 1)) =
        (((b₀⁻¹ • sub3 1 0 1) * (b₀⁻¹ • sub3 1 1 0)) * (b₀⁻¹ • sub3 0 1 1) * (b₀⁻¹ • sub3 0 0 0)) *
          (W_int.map embValRing.subtype) := by
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [h1]
    rw [hsub3_000, mul_one] at h2
    calc (b₀⁻¹ • sub3 1 1 1) * ((b₀⁻¹ • sub3 1 0 0) * (b₀⁻¹ • sub3 0 1 0) * (b₀⁻¹ • sub3 0 0 1))
        = ((b₀⁻¹ • sub3 1 1 1) * (b₀⁻¹ • sub3 1 0 0)) * ((b₀⁻¹ • sub3 0 1 0) * (b₀⁻¹ • sub3 0 0 1)) := by
          simp only [mul_assoc]
      _ = ((b₀⁻¹ • sub3 1 0 1) * (b₀⁻¹ • sub3 1 1 0) * (b₀⁻¹ • sub3 0 1 1)) * (W_int.map embValRing.subtype) := h2
  let B_init : MvPowerSeries (InfinitePlace E) ℂ_[p] :=
    ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r τ))
  let U_cube : MvPowerSeries (Fin 3 × InfinitePlace E) ℂ_[p] :=
    killCompl (tripleCubeEquiv (InfinitePlace E)).toEmbedding ((W_int.map embValRing.subtype).map ιₚ)
  refine ⟨U_cube, ?_, ?_⟩
  · intro d
    dsimp only [U_cube]
    rw [coeff_killCompl, coeff_map, coeff_map]
    exact (coeff (d.embDomain (tripleCubeEquiv (InfinitePlace E)).toEmbedding) W_int).2
  · unfold WildThetaDisc.CubeEquation
    have h1 := congrArg (fun F ↦ killCompl (tripleCubeEquiv (InfinitePlace E)).toEmbedding (F.map ιₚ)) heq_W
    simp only [map_mul] at h1
    have hcv (S : Finset (Fin 3)) :
        killCompl (tripleCubeEquiv (InfinitePlace E)).toEmbedding
          ((b₀⁻¹ • sub3 (if (0 : Fin 3) ∈ S then 1 else 0)
            (if (1 : Fin 3) ∈ S then 1 else 0) (if (2 : Fin 3) ∈ S then 1 else 0)).map ιₚ) =
          WildThetaDisc.cubeValue B_init S :=
      killCompl_sub3B_eq_cubeValue B r b₀ S
    have h_univ : killCompl (tripleCubeEquiv (InfinitePlace E)).toEmbedding ((b₀⁻¹ • sub3 1 1 1).map ιₚ) =
        WildThetaDisc.cubeValue B_init Finset.univ := by simpa using hcv Finset.univ
    have h_0 : killCompl (tripleCubeEquiv (InfinitePlace E)).toEmbedding ((b₀⁻¹ • sub3 1 0 0).map ιₚ) =
        WildThetaDisc.cubeValue B_init {0} := by simpa using hcv {0}
    have h_1 : killCompl (tripleCubeEquiv (InfinitePlace E)).toEmbedding ((b₀⁻¹ • sub3 0 1 0).map ιₚ) =
        WildThetaDisc.cubeValue B_init {1} := by simpa using hcv {1}
    have h_2 : killCompl (tripleCubeEquiv (InfinitePlace E)).toEmbedding ((b₀⁻¹ • sub3 0 0 1).map ιₚ) =
        WildThetaDisc.cubeValue B_init {2} := by simpa using hcv {2}
    have h_02 : killCompl (tripleCubeEquiv (InfinitePlace E)).toEmbedding ((b₀⁻¹ • sub3 1 0 1).map ιₚ) =
        WildThetaDisc.cubeValue B_init {0, 2} := by simpa using hcv {0, 2}
    have h_01 : killCompl (tripleCubeEquiv (InfinitePlace E)).toEmbedding ((b₀⁻¹ • sub3 1 1 0).map ιₚ) =
        WildThetaDisc.cubeValue B_init {0, 1} := by simpa using hcv {0, 1}
    have h_12 : killCompl (tripleCubeEquiv (InfinitePlace E)).toEmbedding ((b₀⁻¹ • sub3 0 1 1).map ιₚ) =
        WildThetaDisc.cubeValue B_init {1, 2} := by simpa using hcv {1, 2}
    rw [h_univ, h_0, h_1, h_2, h_02, h_01, h_12] at h1
    exact h1

/-- **MASTER ALL-PRIME END-TO-END G1–G6 ASYMMETRIC SCHUR BOUND FROM ONE 1-COPY ORIGIN
`IntegralMarkedDisk p` (ZERO `hCube`, ZERO `hAdj`, ZERO `hPure`, ZERO `hNormSim`-series, ZERO `hB0`,
ZERO `hBθ`, ZERO `M.U` — ALL `p ∣ P.q₁ s` INCLUDING `p = 2` AND `p ∣ discr k`!):**
combines:
- **G1(i):** `SignedCharts.hasIntegralCube_basis_of_originDisk` (from `hcube : M.line.picClass.CubeLaw` + `D₀`),
- **G2:** `SignedCharts.rosati_adj_basis_of_originDisk` (from `h_cm_k` + `hrosati` + `D₀`),
- **G3:** `SplitWildExitFraction.{comp_algebraMap_F_eq_iff_placeRow_eq, exists_ne_basePlace_of_ne, exists_selfAdjoint_sep_of_placeRow_ne}` (single heavy block `B_{P.basePlace}` + fixed-bottom light-row debit),
- **G4:** `New.Parameters.exists_block_normSimilitude` + `SignedCharts.normSimilitude_basis_on_originDisk` (dyadic-safe norm-similitude power equation for ALL `p ∣ P.q₁ s` incl. `p = 2` on `D₀`),
- **G5:** `SignedCharts.norm_constantCoeff_of_originDisk` + `IntegralMarkedDisk.rescale` + `SignedCharts.norm_schurJet_le_of_dvd_q₁_asymmetric_of_basis_cube_blocks` (`M.U`-free, `hBθ`-free!),
producing the exact live `HasStandardDataDivisibility.norm_schurJet_le_of_dvd_q₁` G6 bound! -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.norm_schurJet_le_of_dvd_q₁_asymmetric_of_originDisk
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_q1 : p ∣ P.q₁ s)
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [instF : ModuleObj (𝓞 P.F) M.group] [ModuleObj (𝓞 k) M.group]
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (T : ThetaModel P s)
    (h_cm_F : ∀ (a : 𝓞 P.F) (z : P.Φ s × Unit → ℂ),
      C.point z ≫ (a • 𝟙 M.group).left =
        C.point (VacuumDescent.cmDiag (algebraMap P.F (P.E s) (a : P.F)) z))
    (h_cm_k : ∀ (b : 𝓞 k) (z : P.Φ s × Unit → ℂ),
      C.point z ≫ (b • 𝟙 M.group).left =
        C.point (VacuumDescent.cmDiag (algebraMap k (P.E s) (b : k)) z))
    (hcube : M.line.picClass.CubeLaw)
    (h_normSim : ∀ (a : 𝓞 P.F) (M_pow : ℕ),
      (a : P.F) * star (a : P.F) = (M_pow : P.F) →
      M.line.picClass.atPoint (a • 𝟙 M.group) = M_pow • M.line.picClass)
    (hrosati : ∀ b : 𝓞 k,
      let π₀ := CartesianMonoidalCategory.fst M.group M.group
      let π₁ := CartesianMonoidalCategory.snd M.group M.group
      M.line.picClass.pairing (b • π₀) π₁ = M.line.picClass.pairing π₀ (b • π₁))
    (r₀ : P.Φ s → ℂ)
    (hr₀_norm : ∀ τ : P.Φ s,
      ‖ιₚ (r₀ τ)‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ : ℝ))))
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D₀ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r₀ q.1 * T.s_upper q.1) * z q)).left))
    {i_chart : M.chart}
    (hi₀ : LandsIn (C.originDisk (fun z q ↦ (r₀ q.1 * T.s_upper q.1) * z q) D₀).point (M.line.opens i_chart))
    (hB₀ : VacuumDescent.CubicalFibreModel.ReadsTaylor (B.rescale (fun q ↦ r₀ q.1))
      (fun z ↦ C.basis (fun q ↦ (r₀ q.1 * T.s_upper q.1) * z q) i_chart))
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ T.F_vac 0)‖ = 1)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ)
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * T.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) := by
  classical
  have hB0 : ‖ιₚ (constantCoeff B)‖ = 1 :=
    C.norm_constantCoeff_of_originDisk T.s_upper r₀ B D₀ hi₀ hB₀
  have hCube : let B_init : MvPowerSeries (P.Φ s) ℂ_[p] :=
      ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r₀ τ))
    WildThetaDisc.HasIntegralCube B_init :=
    C.hasIntegralCube_basis_of_originDisk hcube T.s_upper r₀ B D₀ hi₀ hB₀
  have hAdj : let B_init : MvPowerSeries (P.Φ s) ℂ_[p] :=
      ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r₀ τ))
    ∀ (ς₁ ς₂ : InfinitePlace k) (_ : ς₁ ≠ ς₂) (b : 𝓞 k)
      (A₁ A₂ : Finset (P.Φ s)) (e : ↥A₁ ⊕ ↥A₂ ↪ P.Φ s),
      (∀ x : ↥A₁, P.placeRow s (e (.inl x)) = ς₁) →
      (∀ y : ↥A₂, P.placeRow s (e (.inr y)) = ς₂) →
      WildThetaDisc.IntegralCoeffs
        (WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B_init e)
          (ιₚ (ς₁.embedding (b : k))) (ιₚ (ς₂.embedding (b : k)))) :=
    fun ς₁ ς₂ _ b A₁ A₂ e he₁ he₂ ↦
      C.rosati_adj_basis_of_originDisk h_cm_k hrosati T.s_upper r₀ B D₀ hi₀ hB₀ ς₁ ς₂ b A₁ A₂ e he₁ he₂
  have hPure : let B_init : MvPowerSeries (P.Φ s) ℂ_[p] :=
      ((MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ).rescale (fun τ ↦ ιₚ (r₀ τ))
    ∀ (ς : InfinitePlace k) (Bς : Finset (P.Φ s)),
      (∀ τ, τ ∈ Bς ↔ P.placeRow s τ = ς) →
      WildThetaDisc.IntegralCoeffs
          (rescale (fun τ ↦ if P.placeRow s τ = P.basePlace then (1 : ℂ_[p]) else
              (P.exists_splitWildLightRowScale p).choose) (WildThetaDisc.face Bς B_init)) ∨
        ∃ (Q : MvPowerSeries (P.Φ s) ℂ_[p]) (M_pow : ℕ) (a_sim : P.Φ s → ℂ_[p]),
          WildThetaDisc.IntegralCoeffs Q ∧ ‖(M_pow : ℂ_[p])‖ < 1 ∧ (∀ τ, ‖a_sim τ - 1‖ < 1) ∧
          (WildThetaDisc.face Bς B_init).rescale a_sim =
            Q * (WildThetaDisc.face Bς B_init) ^ M_pow := by
    intro B_init ς Bς hBς
    left
    apply WildThetaDisc.integralCoeffs_rescale
    · exact C.pure_face_integral_of_originDisk (instF := instF) hp_q1 h_cm_F h_normSim T.s_upper r₀ B D₀ hi₀ hB₀ ς Bς
        (fun τ hτ ↦ (hBς τ).1 hτ)
    · intro τ
      split_ifs
      · simp
      · rw [(P.exists_splitWildLightRowScale p).choose_spec.2]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.out.one_le)
          (neg_nonpos.2 (le_trans zero_le_one (P.one_le_splitWildLightRowDebit p)))
  exact C.norm_schurJet_le_of_dvd_q₁_asymmetric_of_basis_cube_blocks T r₀ hr₀_norm S hS hunit
    B hB0 D₀ hi₀ hB₀ hCube hPure hAdj h_vac h_prim hκ hf hc i' i

/-! ### Zero-premise Canonical-Stage (`MarkedPrincipalCMStage`) G1–G6 Asymmetric Schur Bound -/

/-- **Automatic origin chart `i_chart` and analytic Taylor basis `B` on ANY 1-copy origin
`IntegralMarkedDisk p`:** eliminates `i_chart`, `hi₀`, `B`, and `hB₀` completely via
`M.line.cover` + `IsLocalRing.closedPoint_mem_iff` + `New.MarkedFrame.exists_lineTaylor`! -/
theorem VacuumDescent.CubicalFibreModel.SignedCharts.exists_originChart_and_basis
    {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M E)
    (s_upper r₀ : InfinitePlace E → ℂ)
    (D₀ : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (InfinitePlace E × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r₀ q.1 * s_upper q.1) * z q)).left)) :
    ∃ (i_chart : M.chart) (B : MvPowerSeries (InfinitePlace E × Unit) ℂ),
      LandsIn (C.originDisk (fun z q ↦ (r₀ q.1 * s_upper q.1) * z q) D₀).point (M.line.opens i_chart) ∧
      VacuumDescent.CubicalFibreModel.ReadsTaylor (B.rescale (fun q ↦ r₀ q.1))
        (fun z ↦ C.basis (fun q ↦ (r₀ q.1 * s_upper q.1) * z q) i_chart) := by
  let x : (InfinitePlace E × Unit → ℂ) → (InfinitePlace E × Unit → ℂ) :=
    fun z q ↦ (r₀ q.1 * s_upper q.1) * z q
  have hx0 : x 0 = 0 := by ext q; simp [x]
  let orig : Spec (CommRingCat.of (embValRing (p := p))) ⟶ M.group.left :=
    VacuumDescent.CubicalFibreModel.integralBase σ p ≫ M.origin
  have hmem : orig (IsLocalRing.closedPoint (embValRing (p := p))) ∈ (⨆ i, M.line.opens i) := by
    rw [M.line.cover]; trivial
  obtain ⟨i_chart, hi_mem⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
  have hi_orig : LandsIn orig (M.line.opens i_chart) :=
    ((IsLocalRing.closedPoint_mem_iff (orig ⁻¹ᵁ M.line.opens i_chart)).1 hi_mem).ge
  have hi₀ : LandsIn (C.originDisk x D₀).point (M.line.opens i_chart) := by
    apply New.MarkedFrame.landsIn_of_constantCoeff
    rw [C.originDisk_constantCoeff_eq_origin x hx0 D₀]
    exact hi_orig
  have hi_zero : LandsIn (C.point 0) (M.line.opens i_chart) :=
    hx0 ▸ (C.originDisk x D₀).lands_center hi₀
  let L_sc : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
    ContinuousLinearMap.pi fun q ↦ s_upper q.1 • ContinuousLinearMap.proj q
  have hL0 : L_sc 0 = 0 := map_zero L_sc
  have hB_an : AnalyticAt ℂ (fun z : InfinitePlace E × Unit → ℂ ↦
      C.basis (fun q ↦ s_upper q.1 * z q) i_chart) 0 :=
    AnalyticAt.comp (g := fun v ↦ C.basis v i_chart) (f := L_sc)
      (hL0.symm ▸ C.analytic 0 i_chart hi_zero) (L_sc.analyticAt 0)
  obtain ⟨B, hB_line⟩ := New.MarkedFrame.exists_lineTaylor hB_an
  refine ⟨i_chart, B, hi₀, fun v ↦ ?_⟩
  let v' : InfinitePlace E × Unit → ℂ := fun q ↦ r₀ q.1 * v q
  have hfn : (fun z : ℂ ↦ C.basis (fun q ↦ (r₀ q.1 * s_upper q.1) * (z • v) q) i_chart) =
      fun z : ℂ ↦ C.basis (fun q ↦ s_upper q.1 * (z • v') q) i_chart := by
    funext z; congr 1; funext q; simp only [v', Pi.smul_apply, smul_eq_mul]; ring
  have h_an_line : AnalyticAt ℂ (fun z : ℂ ↦ C.basis (fun q ↦ s_upper q.1 * (z • v') q) i_chart) 0 := by
    let Lv : ℂ →L[ℂ] (InfinitePlace E × Unit → ℂ) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v'
    have hLv0 : Lv 0 = 0 := map_zero Lv
    exact AnalyticAt.comp (g := fun z ↦ C.basis (fun q ↦ s_upper q.1 * z q) i_chart) (f := Lv)
      (hLv0.symm ▸ hB_an) (Lv.analyticAt 0)
  rw [hfn]
  refine ⟨h_an_line, ?_⟩
  rw [← hB_line v']
  change rename (fun _ ↦ ()) (MvPowerSeries.rescale v (B.rescale (fun q ↦ r₀ q.1))) =
    rename (fun _ ↦ ()) (MvPowerSeries.rescale v' B)
  rw [MvPowerSeries.rescale_rescale]
  rfl

/-- **MINIMAL 1-COPY INITIAL CARTIER ORIGIN-DISK INPUT ON `MarkedPrincipalCMStage P s K`:**
the SOLE remaining geometric input for `C/END-16` (`splitWild_rows`, ALL `p ∣ P.q₁ s` including
`p = 2` and `p ∣ discr k`) once G1(i)–G6 are discharged unconditionally from
`G : MarkedPrincipalCMStage P s K`!
Contains ZERO `i_chart`, ZERO `B`, ZERO `M.U`, ZERO `hBθ`, ZERO `HasSplitWildLines`, ZERO
`hCube`/`hAdj`/`hPure`/`hNormSim`, and ZERO `CubeLaw`/`hrosati`/`h_normSim`/`h_cm`/`h_prim`/`hunit`! -/
def VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.HasSplitWildOriginDisk
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s K)
    (s_upper : P.Φ s → ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  ∃ (r₀ : P.Φ s → ℂ),
    (∀ τ : P.Φ s,
      ‖ιₚ (r₀ τ)‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ : ℝ)))) ∧
    Nonempty (VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (G.chart.integralChartPoint (p := p) (fun q ↦ (r₀ q.1 * s_upper q.1) * z q)).left))

/-- The initial Cartier disk of the marked stage gives the fixed-prime Schur bound for
every exit gain, including zero. The integral cube, Rosati adjunction, pure faces and torsion
translates are evaluated on the basis read from this disk. -/
theorem VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.norm_schurJet_le_of_splitWildOriginDisk
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_q1 : p ∣ P.q₁ s)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s K)
    (T : ThetaModel P s)
    (hvac : G.chart.sectionFunction G.principal.section = T.F_vac)
    (h_vac : P.HasIntegralVacuum)
    (hdisk : G.HasSplitWildOriginDisk T.s_upper p)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ)
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * T.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) := by
  classical
  have h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ T.F_vac 0)‖ = 1 :=
    G.exists_unit_ratShift_of_eq P s hvac p
  obtain ⟨r₀, hr₀_norm, ⟨D₀⟩⟩ := hdisk
  obtain ⟨i_chart, B, hi₀, hB₀⟩ := G.chart.exists_originChart_and_basis T.s_upper r₀ D₀
  let instE : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  let restrictMod {R : Type} [Ring R] (φ : R →+* 𝓞 (P.E s)) :
      ModuleObj R (G.principal.model G.parallelogram).group :=
    { homModule := fun T ↦ Module.compHom (T ⟶ (G.principal.model G.parallelogram).group) φ
      comp_smul := fun a r x ↦ G.action.comp_smul a (φ r) x }
  let instF : ModuleObj (𝓞 P.F) (G.principal.model G.parallelogram).group :=
    restrictMod (algebraMap (𝓞 P.F) (𝓞 (P.E s)))
  let instk : ModuleObj (𝓞 k) (G.principal.model G.parallelogram).group :=
    restrictMod (algebraMap (𝓞 k) (𝓞 (P.E s)))
  have h_cm_E (a : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ) :
      G.chart.point z ≫ (@SMul.smul (𝓞 (P.E s)) _ (instE.homModule _).toSMul a
        (𝟙 (G.principal.model G.parallelogram).group)).left =
        G.chart.point (VacuumDescent.cmDiag (a : P.E s) z) := by
    have h1 := congrArg Over.Hom.left (G.cm_marked a z)
    have hcm_eq : cmActionFock (P.E s) Unit a z = VacuumDescent.cmDiag (a : P.E s) z := by
      ext q; simp [cmActionFock, VacuumDescent.cmDiag_apply]
    rw [hcm_eq] at h1
    have h2 := congrArg Over.Hom.left
      (instE.comp_smul (G.chart.expMap z) a (𝟙 (G.principal.model G.parallelogram).group))
    rw [Category.comp_id] at h2
    exact h2.trans h1.symm
  have h_cm_F (a : 𝓞 P.F) (z : P.Φ s × Unit → ℂ) :
      G.chart.point z ≫ (@SMul.smul (𝓞 P.F) _ (instF.homModule _).toSMul a
        (𝟙 (G.principal.model G.parallelogram).group)).left =
        G.chart.point (VacuumDescent.cmDiag (algebraMap P.F (P.E s) (a : P.F)) z) :=
    h_cm_E (algebraMap (𝓞 P.F) (𝓞 (P.E s)) a) z
  have h_cm_k (b : 𝓞 k) (z : P.Φ s × Unit → ℂ) :
      G.chart.point z ≫ (@SMul.smul (𝓞 k) _ (instk.homModule _).toSMul b
        (𝟙 (G.principal.model G.parallelogram).group)).left =
        G.chart.point (VacuumDescent.cmDiag (algebraMap k (P.E s) (b : k)) z) :=
    h_cm_E (algebraMap (𝓞 k) (𝓞 (P.E s)) b) z
  have hcube : (G.principal.model G.parallelogram).line.picClass.CubeLaw :=
    G.integralCubeLaw P s
  have h_normSim (a : 𝓞 P.F) (M_pow : ℕ) (hnorm_a : (a : P.F) * star (a : P.F) = (M_pow : P.F)) :
      (G.principal.model G.parallelogram).line.picClass.atPoint
          (@SMul.smul (𝓞 P.F) _ (instF.homModule _).toSMul a
            (𝟙 (G.principal.model G.parallelogram).group)) =
        M_pow • (G.principal.model G.parallelogram).line.picClass := by
    let aE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) a
    have hM_E : aE * star aE = (M_pow : 𝓞 (P.E s)) := by
      apply Subtype.ext
      have h1 := congrArg (algebraMap P.F (P.E s)) hnorm_a
      rw [map_mul, map_star_CM, map_natCast] at h1
      exact h1
    have hpull := G.pull_cm_eq_nsmul P s aE hM_E
    rw [← New.Pic.pull_picClass] at hpull
    exact hpull
  have hrosati (b : 𝓞 k) :
      let π₀ := CartesianMonoidalCategory.fst (G.principal.model G.parallelogram).group
        (G.principal.model G.parallelogram).group
      let π₁ := CartesianMonoidalCategory.snd (G.principal.model G.parallelogram).group
        (G.principal.model G.parallelogram).group
      (G.principal.model G.parallelogram).line.picClass.pairing
          (@SMul.smul (𝓞 k) _ (instk.homModule _).toSMul b π₀) π₁ =
        (G.principal.model G.parallelogram).line.picClass.pairing π₀
          (@SMul.smul (𝓞 k) _ (instk.homModule _).toSMul b π₁) := by
    intro π₀ π₁
    let bE : 𝓞 (P.E s) := algebraMap (𝓞 k) (𝓞 (P.E s)) b
    have hb_star : star bE = bE := by
      apply Subtype.ext
      let τ₀ : P.Φ s := P.basePlaceE s
      apply (Φ τ₀).injective
      change Φ τ₀ (star (bE : P.E s)) = Φ τ₀ (bE : P.E s)
      rw [map_star_complex]
      have h1 : Φ τ₀ (bE : P.E s) = (P.placeRow s τ₀).embedding (b : k) := by
        change Φ τ₀ (algebraMap k (P.E s) (b : k)) = _
        rw [P.placeRow_embedding s τ₀, RingHom.comp_apply]
      rw [h1]
      exact RingHom.congr_fun
        (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal (P.placeRow s τ₀).embedding))
        (b : k)
    have hr := G.rosati P s bE π₀ π₁
    rw [hb_star] at hr
    exact hr
  exact @VacuumDescent.CubicalFibreModel.SignedCharts.norm_schurJet_le_of_dvd_q₁_asymmetric_of_originDisk
    K k _ _ _ _ P s p hp _ hp_q1 K.val.toRingHom (G.principal.model G.parallelogram)
    instF instk G.chart T h_cm_F h_cm_k hcube h_normSim hrosati r₀ hr₀_norm
    G.principal.section G.principal.isSection (G.exists_unit_ratShift P s p) B D₀ i_chart hi₀ hB₀
    h_vac h_prim n n' _ _ _ _ κ f c hκ hf hc i' i

/-- **ZERO-PREMISE CANONICAL-STAGE G1–G6 ASYMMETRIC SCHUR BOUND ON `MarkedPrincipalCMStage P s K`
(ALL `p ∣ P.q₁ s`, INCLUDING `p = 2` AND `p ∣ discr k`!):**
discharges the EXACT live flagship `HasStandardDataDivisibility.norm_schurJet_le_of_dvd_q₁` G6
bound on ANY `G : MarkedPrincipalCMStage P s K` (such as the unconditional flagship
`ERH.canonicalCMStage P s (TM P s).K`!) from:
- `T.HasMarkedEndpointSections 1` at `F`-ordinary (zero-gain) readings, AND
- `G.HasSplitWildOriginDisk T.s_upper p` (ONE single 1-copy origin `IntegralMarkedDisk p` `D₀` at
  initial Cartier radii `r₀`) at positive-gain readings!
ALL Picard identities (`CubeLaw`, `hrosati`, `h_normSim`), ALL CM actions (`h_cm_F`, `h_cm_k`),
primitivity (`hunit`, `h_prim`), origin chart/basis (`i_chart`, `B`, `hB0`), AND G1(i)–G6 are
discharged **unconditionally** from `G : MarkedPrincipalCMStage P s K`! -/
theorem VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.norm_schurJet_le_of_dvd_q₁_asymmetric_of_originDisk
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_q1 : p ∣ P.q₁ s)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s K)
    (T : ThetaModel P s)
    (hvac : G.chart.sectionFunction G.principal.section = T.F_vac)
    (h_vac : P.HasIntegralVacuum)
    (h_marked : T.HasMarkedEndpointSections (p := p) 1)
    (hdisk : (∃ τ : P.Φ s, P.splitWildExitGain s p τ ≠ 0) → G.HasSplitWildOriginDisk T.s_upper p)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ)
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * T.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) := by
  classical
  by_cases hpos : ∃ τ : P.Φ s, P.splitWildExitGain s p τ ≠ 0
  · exact G.norm_schurJet_le_of_splitWildOriginDisk hp_q1 T hvac h_vac (hdisk hpos) hκ hf hc i' i
  · -- Zero-gain (`F`-ordinary) reading: discharged directly from `h_marked` (`HasMarkedEndpointSections 1`)!
    push Not at hpos
    intro N wt
    have hwt_eq (τ : P.Φ s) :
        (∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) =
        (P.splitWildPartnerGain s p τ : ℝ) * boxesAt κ N τ := by
      rw [P.splitWildPartnerGain_eq_tsum τ, ← tsum_mul_right, boxesAt_eq_add]
      refine tsum_congr fun e ↦ by split_ifs <;> ring
    simp_rw [hwt_eq]
    have hpos' (τ : P.Φ s) : P.splitWildPartnerGain s p τ = 0 := hpos τ
    simp only [hpos', Rat.cast_zero, zero_mul, Finset.sum_const_zero, neg_zero, zero_add]
    have h0 := T.norm_schurJet_le_of_markedEndpointSections_of_splitWildExitGain_eq_zero
      hp_q1 h_marked hpos hκ hf hc i' i
    have hnonneg : 0 ≤ P.splitWildLightRowDebit p *
        ∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ) :=
      mul_nonneg (le_trans zero_le_one (P.one_le_splitWildLightRowDebit p))
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
    refine h0.trans (Real.rpow_le_rpow_of_exponent_le hp1 ?_)
    linarith

/-- Abstract-model étale-chart helper (0.5s in kernel: keeps `M` and `C` abstract, avoiding
unfolding `G.principal.model G.parallelogram` inside `IsTaylorPoint.unique`). -/
private theorem VacuumDescent.CubicalFibreModel.SignedCharts.exists_splitWildOriginDisk_of_etaleChart
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (s_upper : P.Φ s → ℂ)
    {Y : Type} [Fintype Y]
    (V : M.X.Opens) (hV : IsAffineOpen V)
    {z : Y → Γ(M.X, V)} (hz : IsEtaleChart M.group.hom V z)
    (hV₀ : LandsIn (VacuumDescent.CubicalFibreModel.integralBase σ p ≫ M.origin) V)
    (Y_ℂ : Y → MvPowerSeries (P.Φ s × Unit) ℂ)
    (hY_read : ∀ (x_ℂ : Spec (CommRingCat.of (MvPowerSeries (P.Φ s × Unit) ℂ)) ⟶ M.X),
      New.MarkedFrame.IsTaylorPoint (fun w ↦ C.point (fun q ↦ s_upper q.1 * w q)) x_ℂ →
      ∀ u : Y, PointFn.ofSection (z u) _ x_ℂ = Y_ℂ u)
    (hY_int : ∀ u : Y, WildThetaDisc.IntegralCoeffs
      (((Y_ℂ u).map ιₚ).rescale (fun w ↦ (P.exists_splitWildExitScale s p w.1).choose))) :
    ∃ (r₀ : P.Φ s → ℂ),
      (∀ τ : P.Φ s,
        ‖ιₚ (r₀ τ)‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ : ℝ)))) ∧
      Nonempty (VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun w : (P.Φ s × Unit) → ℂ ↦
        (C.integralChartPoint (p := p) (fun q ↦ (r₀ q.1 * s_upper q.1) * w q)).left)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨r₀, hr₀⟩ := P.exists_complex_splitWildPartnerScale s p
  refine ⟨r₀, fun τ ↦ (hr₀ τ).2, ?_⟩
  let x_r : (P.Φ s × Unit → ℂ) → (P.Φ s × Unit → ℂ) := fun w q ↦ (r₀ q.1 * s_upper q.1) * w q
  have hx_r0 : x_r 0 = 0 := by ext q; simp [x_r]
  have hdiag (c : P.Φ s × Unit → ℂ) : AnalyticAt ℂ (fun w : P.Φ s × Unit → ℂ ↦ fun q ↦ c q * w q) 0 := by
    let L : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
      ContinuousLinearMap.pi fun q ↦ c q • ContinuousLinearMap.proj q
    exact L.analyticAt 0
  have hx_r_ana : AnalyticAt ℂ x_r 0 := hdiag (fun q ↦ r₀ q.1 * s_upper q.1)
  have hY_int_r (u : Y) : WildThetaDisc.IntegralCoeffs
      (((Y_ℂ u).map ιₚ).rescale (fun q ↦ ιₚ (r₀ q.1))) := by
    let tE (w : P.Φ s × Unit) : ℂ_[p] := (P.exists_splitWildExitScale s p w.1).choose
    let u_unit (w : P.Φ s × Unit) : ℂ_[p] := ιₚ (r₀ w.1) / tE w
    have htE_ne (w : P.Φ s × Unit) : tE w ≠ 0 := by
      intro h0
      have h := (P.exists_splitWildExitScale s p w.1).choose_spec
      change ‖tE w‖ = _ at h
      rw [h0, norm_zero] at h
      exact (Real.rpow_pos_of_pos hp0 _).ne' h.symm
    have hu_le (w : P.Φ s × Unit) : ‖u_unit w‖ ≤ 1 := by
      dsimp only [u_unit, tE]
      rw [norm_div, (hr₀ w.1).2, (P.exists_splitWildExitScale s p w.1).choose_spec]
      change (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p w.1 : ℝ))) /
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p w.1 : ℝ))) ≤ 1
      rw [div_self (Real.rpow_pos_of_pos hp0 _).ne']
    have hfac : (fun w : P.Φ s × Unit ↦ ιₚ (r₀ w.1)) = tE * u_unit := by
      funext w; dsimp only [u_unit, Pi.mul_apply]; exact (mul_div_cancel₀ _ (htE_ne w)).symm
    rw [hfac, ← rescale_rescale]
    intro d
    rw [coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
    have hp_le : ∏ q ∈ d.support, ‖u_unit q ^ d q‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun q _ ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu_le q)
    exact (mul_le_of_le_one_left (norm_nonneg _) hp_le).trans (hY_int u d)
  have hhol_un : HolomorphicAt (fun w : P.Φ s × Unit → ℂ ↦ C.point (fun q ↦ s_upper q.1 * w q)) 0 := by
    intro U f hf hU
    have h0_arg : (fun q : P.Φ s × Unit ↦ s_upper q.1 * (0 : P.Φ s × Unit → ℂ) q) = 0 := by ext q; simp
    have h0 := C.holomorphic 0 hf (h0_arg ▸ hU)
    refine ⟨((hdiag (fun q ↦ s_upper q.1)).continuousAt.tendsto.mono_right (by rw [h0_arg])).eventually h0.1, ?_⟩
    exact AnalyticAt.comp (g := fun v ↦ f _ (C.point v))
      (f := fun w : P.Φ s × Unit → ℂ ↦ fun q ↦ s_upper q.1 * w q) (h0_arg.symm ▸ h0.2)
      (hdiag (fun q ↦ s_upper q.1))
  obtain ⟨x_un, hx_un⟩ := New.MarkedFrame.exists_isTaylorPoint
    (fun w : P.Φ s × Unit → ℂ ↦ C.point (fun q ↦ s_upper q.1 * w q)) hhol_un
  refine C.integralMarkedDisk_of_etaleCoords V hV hz hV₀ x_r hx_r_ana hx_r0 ?_
  intro x_ℂ hx_ℂ u
  have hx_res : New.MarkedFrame.IsTaylorPoint (fun w ↦ C.point (x_r w))
      (specMap (MvPowerSeries.rescale (fun q : P.Φ s × Unit ↦ r₀ q.1)) ≫ x_un) := by
    intro U hU
    have hU0 : LandsIn (C.point (fun q ↦ s_upper q.1 * (0 : P.Φ s × Unit → ℂ) q)) U := by
      simpa [x_r] using hU
    obtain ⟨hxU, hread⟩ := hx_un hU0
    refine ⟨hxU.comp _, fun g hg v ↦ ?_⟩
    rw [hg (CommRingCat.ofHom (MvPowerSeries.rescale (fun q : P.Φ s × Unit ↦ r₀ q.1))) x_un hxU]
    have hv_eq : rename (fun _ : P.Φ s × Unit ↦ ())
        (MvPowerSeries.rescale v (MvPowerSeries.rescale (fun q ↦ r₀ q.1) (g _ x_un))) =
        rename (fun _ : P.Φ s × Unit ↦ ())
          (MvPowerSeries.rescale (fun q : P.Φ s × Unit ↦ r₀ q.1 * v q) (g _ x_un)) := by
      rw [MvPowerSeries.rescale_rescale]; rfl
    change rename (fun _ : P.Φ s × Unit ↦ ())
        (MvPowerSeries.rescale v (MvPowerSeries.rescale (fun q ↦ r₀ q.1) (g _ x_un))) = _
    refine hv_eq.trans ((hread g hg (fun q ↦ r₀ q.1 * v q)).trans ?_)
    congr 1; funext c
    exact congrArg (fun v ↦ g (CommRingCat.of ℂ) (C.point v))
      (funext fun q ↦ by simp only [x_r, Pi.smul_apply, smul_eq_mul]; ring)
  have hxeq : x_ℂ = specMap (MvPowerSeries.rescale (fun q : P.Φ s × Unit ↦ r₀ q.1)) ≫ x_un :=
    hx_ℂ.unique hx_res
  have hV_C0 : LandsIn (C.point (fun q ↦ s_upper q.1 * (0 : P.Φ s × Unit → ℂ) q)) V := by
    have h0 : C.point (fun q ↦ s_upper q.1 * (0 : P.Φ s × Unit → ℂ) q) =
        VacuumDescent.CubicalFibreModel.complexBase σ ≫ M.origin := by
      have harg : (fun q : P.Φ s × Unit ↦ s_upper q.1 * (0 : P.Φ s × Unit → ℂ) q) = 0 := by ext q; simp
      rw [harg]
      let b_over : Over.mk (VacuumDescent.CubicalFibreModel.complexBase σ) ⟶
          Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) :=
        Over.homMk (VacuumDescent.CubicalFibreModel.complexBase σ) (Category.comp_id _)
      have hzero : (0 : Over.mk (VacuumDescent.CubicalFibreModel.complexBase σ) ⟶ M.group) =
          b_over ≫ 0 := (AddMonObj.comp_zero b_over).symm
      exact (congrArg Over.Hom.left (map_zero C.expMap)).trans (congrArg Over.Hom.left hzero)
    rw [h0, ← show specMap (embValRing (p := p)).subtype ≫
        VacuumDescent.CubicalFibreModel.integralBase σ p =
        VacuumDescent.CubicalFibreModel.complexBase σ from (Spec.map_comp _ _).symm,
      Category.assoc]
    exact hV₀.comp _
  have hsec : PointFn.ofSection (z u) _ x_ℂ = (Y_ℂ u).rescale (fun q ↦ r₀ q.1) := by
    rw [hxeq, PointFn.isRegularOn_ofSection (z u)
      (CommRingCat.ofHom (MvPowerSeries.rescale (fun q : P.Φ s × Unit ↦ r₀ q.1))) x_un (hx_un hV_C0).1,
      hY_read x_un hx_un u]
    rfl
  rw [hsec, map_rescale]
  exact hY_int_r u

/-- Abstract-model prime-power axis helper (0.5s in kernel: keeps `M` and `C` abstract). -/
private theorem VacuumDescent.CubicalFibreModel.SignedCharts.exists_splitWildOriginDisk_of_matchedFormalPoint_primePower
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : VacuumDescent.CubicalFibreModel.SignedCharts σ M (P.E s))
    (s_upper : P.Φ s → ℂ)
    {Y : Type} [Fintype Y]
    (M_pt : New.MarkedFrame.MatchedFormalPoint
      (fun z : P.Φ s × Unit → ℂ ↦ (C.integralChartPoint (p := p) z).left)
      (fun q ↦ s_upper q.1) p Y)
    {W : (VacuumDescent.CubicalFibreModel.integralChartSpace σ M p).left.Opens}
    (hW : IsAffineOpen W)
    (hxW : LandsIn M_pt.complexPoint W) (hiW : LandsIn M_pt.integralPoint W)
    (hx_t : New.MarkedFrame.IsTaylorPoint
      (fun w : P.Φ s × Unit → ℂ ↦
        (C.integralChartPoint (p := p) (fun q ↦ s_upper q.1 * w q)).left)
      M_pt.complexPoint)
    (hprime : ∀ (q : P.Φ s × Unit) (y : Y) (j : ℕ),
      ‖((p ^ j).factorial : ℂ_[p])‖ < ‖(P.exists_splitWildExitScale s p q.1).choose‖ ^ (p ^ j) →
      ‖((P.exists_splitWildExitScale s p q.1).choose) ^ (p ^ j) *
          coeff (Finsupp.single q (p ^ j)) (M_pt.param y)‖ ≤ 1) :
    ∃ (r₀ : P.Φ s → ℂ),
      (∀ τ : P.Φ s,
        ‖ιₚ (r₀ τ)‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ : ℝ)))) ∧
      Nonempty (VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun w : (P.Φ s × Unit) → ℂ ↦
        (C.integralChartPoint (p := p) (fun q ↦ (r₀ q.1 * s_upper q.1) * w q)).left)) := by
  obtain ⟨r₀, hr₀⟩ := P.exists_complex_splitWildPartnerScale s p
  refine ⟨r₀, fun τ ↦ (hr₀ τ).2, ?_⟩
  have hhol : HolomorphicAt (fun w : P.Φ s × Unit → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ s_upper q.1 * w q)).left) 0 := by
    let L : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
      ContinuousLinearMap.pi fun q ↦ s_upper q.1 • ContinuousLinearMap.proj q
    exact C.holomorphicAt_integralChartPoint (fun w q ↦ s_upper q.1 * w q) (L.analyticAt 0)
  have hr_eq (q : P.Φ s × Unit) : ‖ιₚ (r₀ q.1)‖ = ‖(P.exists_splitWildExitScale s p q.1).choose‖ := by
    rw [(hr₀ q.1).2, (P.exists_splitWildExitScale s p q.1).choose_spec]
  have hint : ∀ y : Y, WildThetaDisc.IntegralCoeffs
      ((M_pt.param y).rescale (ιₚ ∘ fun q : P.Φ s × Unit ↦ r₀ q.1)) := by
    intro y
    refine VacuumDescent.CubicalFibreModel.integralParams_of_primePowerCoefficients M_pt
      (ιₚ ∘ fun q : P.Φ s × Unit ↦ r₀ q.1) (fun q u j hlt ↦ ?_) y
    simp only [Function.comp_apply, norm_mul, norm_pow, hr_eq q] at hlt ⊢
    simpa only [norm_mul, norm_pow] using hprime q u j hlt
  obtain ⟨D_raw, _, _⟩ := VacuumDescent.CubicalFibreModel.integralDisk_of_matchedParameters
    hhol hx_t hW hxW hiW M_pt.param M_pt.centered M_pt.compare (fun q ↦ r₀ q.1) hint
  refine ⟨D_raw.mapOfEq (𝟙 _) fun z ↦ ?_⟩
  rw [Category.comp_id]
  exact congrArg (fun v ↦ (C.integralChartPoint (p := p) v).left)
    (funext fun q ↦ by simp only [Pi.mul_apply]; ring)

/-- **Étale-chart constructor of `MarkedPrincipalCMStage.HasSplitWildOriginDisk`
(ZERO `IntegralMarkedDisk`, ZERO `B`, ZERO `i_chart`, ZERO `M.U`, ZERO `hBθ`!):**
from ANY affine étale chart `(V, z)` at `integralBase K.val.toRingHom p ≫ M.origin` whose
unscaled complex Taylor coordinate series `Y_ℂ` are `p`-integral at the reading-dependent
exit radii `(P.exists_splitWildExitScale s p τ).choose`, automatically constructs
`G.HasSplitWildOriginDisk s_upper p` (and hence the complete live flagship G6 Schur bound!). -/
theorem VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.hasSplitWildOriginDisk_of_etaleChart
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s K)
    (s_upper : P.Φ s → ℂ)
    {Y : Type} [Fintype Y]
    (V : (G.principal.model G.parallelogram).X.Opens) (hV : IsAffineOpen V)
    {z : Y → Γ((G.principal.model G.parallelogram).X, V)}
    (hz : IsEtaleChart (G.principal.model G.parallelogram).group.hom V z)
    (hV₀ : LandsIn (VacuumDescent.CubicalFibreModel.integralBase K.val.toRingHom p ≫
      (G.principal.model G.parallelogram).origin) V)
    (Y_ℂ : Y → MvPowerSeries (P.Φ s × Unit) ℂ)
    (hY_read : ∀ (x_ℂ : Spec (CommRingCat.of (MvPowerSeries (P.Φ s × Unit) ℂ)) ⟶
        (G.principal.model G.parallelogram).X),
      New.MarkedFrame.IsTaylorPoint (fun w ↦ G.chart.point (fun q ↦ s_upper q.1 * w q)) x_ℂ →
      ∀ u : Y, PointFn.ofSection (z u) _ x_ℂ = Y_ℂ u)
    (hY_int : ∀ u : Y, WildThetaDisc.IntegralCoeffs
      (((Y_ℂ u).map ιₚ).rescale (fun w ↦ (P.exists_splitWildExitScale s p w.1).choose))) :
    G.HasSplitWildOriginDisk s_upper p :=
  G.chart.exists_splitWildOriginDisk_of_etaleChart s_upper V hV hz hV₀ Y_ℂ hY_read hY_int

/-- **UNIVERSAL ALL-PRIME ÉTALE CARTIER-BALANCE CONSTRUCTOR OF
`MarkedPrincipalCMStage.HasSplitWildOriginDisk` (ZERO `IntegralMarkedDisk`, ZERO `B`, ZERO `i_chart`,
ZERO `M.U`, ZERO `hBθ`, ZERO `θ₀`, ALL `p ∣ P.q₁ s` INCL. `p = 2` AND `p ∣ discr k`!):**
combines `SplitWildExitFraction.integralCoeffs_of_splitWildExitCartier` with
`MarkedPrincipalCMStage.hasSplitWildOriginDisk_of_etaleChart`! -/
theorem VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.hasSplitWildOriginDisk_of_etaleChart_splitWildExitCartier
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s K)
    (s_upper : P.Φ s → ℂ)
    (V : (G.principal.model G.parallelogram).X.Opens) (hV : IsAffineOpen V)
    {z : (P.Φ s × Unit) → Γ((G.principal.model G.parallelogram).X, V)}
    (hz : IsEtaleChart (G.principal.model G.parallelogram).group.hom V z)
    (hV₀ : LandsIn (VacuumDescent.CubicalFibreModel.integralBase K.val.toRingHom p ≫
      (G.principal.model G.parallelogram).origin) V)
    (Y_ℂ : (P.Φ s × Unit) → MvPowerSeries (P.Φ s × Unit) ℂ)
    (hY_read : ∀ (x_ℂ : Spec (CommRingCat.of (MvPowerSeries (P.Φ s × Unit) ℂ)) ⟶
        (G.principal.model G.parallelogram).X),
      New.MarkedFrame.IsTaylorPoint (fun w ↦ G.chart.point (fun q ↦ s_upper q.1 * w q)) x_ℂ →
      ∀ u : P.Φ s × Unit, PointFn.ofSection (z u) _ x_ℂ = Y_ℂ u)
    (hY0 : ∀ u, constantCoeff ((Y_ℂ u).map ιₚ) = 0)
    (hYlin_norm : ∀ u w, ‖coeff (Finsupp.single w 1) ((Y_ℂ u).map ιₚ)‖ ≤ 1)
    (hYlin_rad : ∀ u w, coeff (Finsupp.single w 1) ((Y_ℂ u).map ιₚ) ≠ 0 →
      (1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p u.1 : ℝ)) ≤
        (1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p w.1 : ℝ)))
    (Q : (P.Φ s × Unit) → MvPowerSeries (P.Φ s × Unit) (valRingCp p))
    (hQ_low : ∀ u (d : (P.Φ s × Unit) →₀ ℕ), d.degree < 2 → coeff d (Q u) = 0)
    (hfe : ∀ u, MvPowerSeries.rescale (fun _ ↦ (p : ℂ_[p])) ((Y_ℂ u).map ιₚ) =
      (p : ℂ_[p]) • ((Y_ℂ u).map ιₚ) + (seriesToCp (Q u)).subst (fun w ↦ (Y_ℂ w).map ιₚ))
    (hbalance : ∀ u (d : (P.Φ s × Unit) →₀ ℕ), 2 ≤ d.degree → coeff d (Q u) ≠ 0 →
      let rad := fun w : P.Φ s × Unit ↦ 1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p w.1 : ℝ)
      ‖((coeff d (Q u) : valRingCp p) : ℂ_[p])‖ * (p : ℝ) ^ (-d.sum (fun w n ↦ (n : ℝ) * rad w)) ≤
        (p : ℝ) ^ (-(1 + rad u))) :
    G.HasSplitWildOriginDisk s_upper p :=
  G.hasSplitWildOriginDisk_of_etaleChart s_upper V hV hz hV₀ Y_ℂ hY_read
    (ERH.integralCoeffs_of_splitWildExitCartier (fun w ↦ (Y_ℂ w).map ιₚ)
      hY0 hYlin_norm hYlin_rad Q hQ_low hfe hbalance)

/-- **PRIME-POWER AXIS CONSTRUCTOR OF `MarkedPrincipalCMStage.HasSplitWildOriginDisk`
(connects `erh-21`'s `MatchedFormalPoint` + `integralParams_of_primePowerCoefficients` +
`integralDisk_of_matchedParameters` directly into our canonical-stage G1–G6 theorem!):**
ONLY pure prime-power axis coefficients `‖tE q ^ (p ^ j) * coeff (single q (p ^ j)) (M_pt.param y)‖ ≤ 1`
(at degrees `p ^ j` where `‖(p ^ j)!‖ < ‖tE q‖ ^ (p ^ j)`) are needed — valid for ALL `p ∣ P.q₁ s`
including `p = 2` and `p ∣ discr k`! -/
theorem VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.hasSplitWildOriginDisk_of_matchedFormalPoint_primePower
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s K)
    (s_upper : P.Φ s → ℂ)
    {Y : Type} [Fintype Y]
    (M_pt : New.MarkedFrame.MatchedFormalPoint
      (fun z : P.Φ s × Unit → ℂ ↦ (G.chart.integralChartPoint (p := p) z).left)
      (fun q ↦ s_upper q.1) p Y)
    {W : (VacuumDescent.CubicalFibreModel.integralChartSpace K.val.toRingHom
      (G.principal.model G.parallelogram) p).left.Opens}
    (hW : IsAffineOpen W)
    (hxW : LandsIn M_pt.complexPoint W) (hiW : LandsIn M_pt.integralPoint W)
    (hx_t : New.MarkedFrame.IsTaylorPoint
      (fun w : P.Φ s × Unit → ℂ ↦
        (G.chart.integralChartPoint (p := p) (fun q ↦ s_upper q.1 * w q)).left)
      M_pt.complexPoint)
    (hprime : ∀ (q : P.Φ s × Unit) (y : Y) (j : ℕ),
      ‖((p ^ j).factorial : ℂ_[p])‖ < ‖(P.exists_splitWildExitScale s p q.1).choose‖ ^ (p ^ j) →
      ‖((P.exists_splitWildExitScale s p q.1).choose) ^ (p ^ j) *
          coeff (Finsupp.single q (p ^ j)) (M_pt.param y)‖ ≤ 1) :
    G.HasSplitWildOriginDisk s_upper p :=
  G.chart.exists_splitWildOriginDisk_of_matchedFormalPoint_primePower s_upper M_pt hW hxW hiW hx_t hprime

/-- **Larger-or-equal radius & phase-independence of `MarkedPrincipalCMStage.HasSplitWildOriginDisk`:**
from ANY `IntegralMarkedDisk p` at ANY complex radii `r : P.Φ s → ℂ` with
`‖ιₚ (r τ)‖ ≥ p ^ (-(1 / (p - 1) - P.splitWildExitGain s p τ))`, shrinking by the `p`-integral
coordinate ratio `r₀ τ / r τ ∈ embValRing p` yields `G.HasSplitWildOriginDisk s_upper p`. -/
theorem VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.HasSplitWildOriginDisk.of_disk_ge
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {G : VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s K}
    {s_upper r : P.Φ s → ℂ}
    (hr_ge : ∀ τ : P.Φ s,
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ : ℝ))) ≤ ‖ιₚ (r τ)‖)
    (D : VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (G.chart.integralChartPoint (p := p) (fun q ↦ (r q.1 * s_upper q.1) * z q)).left)) :
    G.HasSplitWildOriginDisk s_upper p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨r₀, hr₀⟩ := P.exists_complex_splitWildPartnerScale s p
  have hr_ne (τ : P.Φ s) : r τ ≠ 0 := by
    intro h0
    have h := hr_ge τ
    rw [h0, map_zero, norm_zero] at h
    exact (Real.rpow_pos_of_pos hp0 _).not_ge h
  let c : (P.Φ s × Unit) → embValRing (p := p) := fun q ↦
    ⟨r₀ q.1 / r q.1, by
      change ‖ιₚ (r₀ q.1 / r q.1)‖ ≤ 1
      rw [map_div₀, norm_div, (hr₀ q.1).2]
      exact div_le_one_of_le₀ (hr_ge q.1) (norm_nonneg _)⟩
  refine ⟨r₀, fun τ ↦ (hr₀ τ).2, ⟨(D.rescale c).mapOfEq (𝟙 _) fun z ↦ ?_⟩⟩
  rw [Category.comp_id]
  exact congrArg (fun v ↦ (G.chart.integralChartPoint (p := p) v).left)
    (funext fun q ↦ by
      change (r q.1 * s_upper q.1) * (r₀ q.1 / r q.1 * z q) = (r₀ q.1 * s_upper q.1) * z q
      field_simp [hr_ne q.1])

/-- **Prescribed complex scalar & integral coordinate restriction extraction (`erh-6` `E-LOCAL-CUBE`):**
from `G.HasSplitWildOriginDisk s_upper p`, extract an `IntegralMarkedDisk p` at EVERY complex scalar
`r : P.Φ s → ℂ` with `‖ιₚ (r τ)‖ ≤ p ^ (-(1 / (p - 1) - P.splitWildExitGain s p τ))` and EVERY
integral coordinate multiplier `u : (P.Φ s × Unit) → ℂ` with `‖ιₚ (u q)‖ ≤ 1`. -/
theorem VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.HasSplitWildOriginDisk.prescribedDisk
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {G : VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s K}
    {s_upper : P.Φ s → ℂ}
    (hD : G.HasSplitWildOriginDisk s_upper p)
    (r : P.Φ s → ℂ)
    (hr_le : ∀ τ : P.Φ s,
      ‖ιₚ (r τ)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ : ℝ))))
    (u : (P.Φ s × Unit) → ℂ) (hu : ∀ q, ‖ιₚ (u q)‖ ≤ 1) :
    Nonempty (VacuumDescent.CubicalFibreModel.IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (G.chart.integralChartPoint (p := p) (fun q ↦ (u q * (r q.1 * s_upper q.1)) * z q)).left)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨r₀, hr₀_norm, ⟨D₀⟩⟩ := hD
  have hr₀_ne (τ : P.Φ s) : r₀ τ ≠ 0 := by
    intro h0
    have h := hr₀_norm τ
    rw [h0, map_zero, norm_zero] at h
    exact (Real.rpow_pos_of_pos hp0 _).ne' h.symm
  let c : (P.Φ s × Unit) → embValRing (p := p) := fun q ↦
    ⟨u q * (r q.1 / r₀ q.1), by
      change ‖ιₚ (u q * (r q.1 / r₀ q.1))‖ ≤ 1
      rw [map_mul, map_div₀, norm_mul, norm_div, hr₀_norm q.1]
      exact (mul_le_mul (hu q) (div_le_one_of_le₀ (hr_le q.1) (by positivity))
        (by positivity) zero_le_one).trans_eq (mul_one 1)⟩
  refine ⟨(D₀.rescale c).mapOfEq (𝟙 _) fun z ↦ ?_⟩
  rw [Category.comp_id]
  exact congrArg (fun v ↦ (G.chart.integralChartPoint (p := p) v).left)
    (funext fun q ↦ by
      change (r₀ q.1 * s_upper q.1) * (u q * (r q.1 / r₀ q.1) * z q) =
        (u q * (r q.1 * s_upper q.1)) * z q
      field_simp [hr₀_ne q.1])

/-- **Scale-norm monotonicity of `MarkedPrincipalCMStage.HasSplitWildOriginDisk`:**
if `‖ιₚ (s_upper' τ)‖ ≤ ‖ιₚ (s_upper τ)‖` for every `τ` (in particular, any `p`-adic unit rescaling
between physical primitive coordinates and `T.s_upper`), then
`G.HasSplitWildOriginDisk s_upper p → G.HasSplitWildOriginDisk s_upper' p`. -/
theorem VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.HasSplitWildOriginDisk.of_scale_norm_le
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {G : VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s K}
    {s_upper s_upper' : P.Φ s → ℂ}
    (hs_ne : ∀ τ : P.Φ s, s_upper τ ≠ 0)
    (hs_le : ∀ τ : P.Φ s, ‖ιₚ (s_upper' τ)‖ ≤ ‖ιₚ (s_upper τ)‖)
    (hD : G.HasSplitWildOriginDisk s_upper p) :
    G.HasSplitWildOriginDisk s_upper' p := by
  obtain ⟨r₀, hr₀_norm, ⟨D₀⟩⟩ := hD
  let c : (P.Φ s × Unit) → embValRing (p := p) := fun q ↦
    ⟨s_upper' q.1 / s_upper q.1, by
      change ‖ιₚ (s_upper' q.1 / s_upper q.1)‖ ≤ 1
      rw [map_div₀, norm_div]
      exact div_le_one_of_le₀ (hs_le q.1) (norm_nonneg _)⟩
  refine ⟨r₀, hr₀_norm, ⟨(D₀.rescale c).mapOfEq (𝟙 _) fun z ↦ ?_⟩⟩
  rw [Category.comp_id]
  exact congrArg (fun v ↦ (G.chart.integralChartPoint (p := p) v).left)
    (funext fun q ↦ by
      change (r₀ q.1 * s_upper q.1) * (s_upper' q.1 / s_upper q.1 * z q) =
        (r₀ q.1 * s_upper' q.1) * z q
      field_simp [hs_ne q.1])

/-- **M0 `TM`-INDEPENDENT CANONICAL-STAGE G1–G6 ASYMMETRIC SCHUR BOUND (`EF-PLAN-002 · D4`):**
stated directly on the `TM`-independent canonical stage `ERH.canonicalCMStage P s`
(`GlobalCMModelToTheta.lean:990`), taking the EXACT M0 `hvac` hypothesis of
`ERH.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean:294`) with ZERO field extension `M`,
ZERO `T.K` matching, and ZERO `h_vac` hypothesis (`T.hasIntegralVacuum` supplies it automatically!). -/
theorem canonicalCMStage_norm_schurJet_le_of_dvd_q₁_asymmetric
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp_q1 : p ∣ P.q₁ s)
    (T : ThetaModel P s)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction
      (ERH.canonicalCMStage P s).principal.section = T.F_vac)
    (h_marked : T.HasMarkedEndpointSections (p := p) 1)
    (hdisk : (∃ τ : P.Φ s, P.splitWildExitGain s p τ ≠ 0) →
      (ERH.canonicalCMStage P s).HasSplitWildOriginDisk T.s_upper p)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ)
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * T.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) :=
  (ERH.canonicalCMStage P s).norm_schurJet_le_of_dvd_q₁_asymmetric_of_originDisk
    hp_q1 T hvac T.hasIntegralVacuum h_marked hdisk hκ hf hc i' i

/-- **M0 `ERH.canonicalCMStageOver` G1–G6 ASYMMETRIC SCHUR BOUND (`EF-PLAN-002 · D4`):**
stated directly on `ERH.canonicalCMStageOver P s M hM` (`GlobalCMModelToTheta.lean:1068`),
taking M0's `TM`-independent `hvac` (transported via `ERH.canonicalCMStageOver_sectionFunction_eq`)
and `T.hasIntegralVacuum` automatically. -/
theorem canonicalCMStageOver_norm_schurJet_le_of_dvd_q₁_asymmetric
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp_q1 : p ∣ P.q₁ s)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hM : ERH.canonicalCMStageField P s ≤ M)
    (T : ThetaModel P s)
    (hvac : (ERH.canonicalCMStage P s).chart.sectionFunction
      (ERH.canonicalCMStage P s).principal.section = T.F_vac)
    (h_marked : T.HasMarkedEndpointSections (p := p) 1)
    (hdisk : (∃ τ : P.Φ s, P.splitWildExitGain s p τ ≠ 0) →
      (ERH.canonicalCMStageOver P s M hM).HasSplitWildOriginDisk T.s_upper p)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ)
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * T.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) :=
  (ERH.canonicalCMStageOver P s M hM).norm_schurJet_le_of_dvd_q₁_asymmetric_of_originDisk
    hp_q1 T ((ERH.canonicalCMStageOver_sectionFunction_eq P s M hM).symm.trans hvac)
    T.hasIntegralVacuum h_marked hdisk hκ hf hc i' i

/-- Abstract-scheme pullback isomorphism along a Cartesian base-change square (keeps all base/group
schemes abstract to avoid `Spec (CommRingCat.of (𝓞 K))` kernel unfolding inside `pullback.hom_ext`). -/
private theorem exists_abstract_pullback_iso
    {B₁ B₂ B₀ Y₁ Y₂ : Scheme.{0}}
    {h₁ : Y₁ ⟶ B₁} {h₂ : Y₂ ⟶ B₂} {b₁ : B₀ ⟶ B₁} {b₂ : B₀ ⟶ B₂} {j : B₂ ⟶ B₁}
    (hbase : b₂ ≫ j = b₁) (π : Y₂ ⟶ Y₁) (pb : IsPullback π h₂ h₁ j) :
    ∃ e : pullback h₂ b₂ ≅ pullback h₁ b₁,
      e.hom ≫ pullback.fst h₁ b₁ = pullback.fst h₂ b₂ ≫ π ∧
      e.hom ≫ pullback.snd h₁ b₁ = pullback.snd h₂ b₂ := by
  let f₁ : pullback h₂ b₂ ⟶ pullback h₁ b₁ :=
    pullback.lift (pullback.fst h₂ b₂ ≫ π) (pullback.snd h₂ b₂)
      (by rw [Category.assoc, pb.w, pullback.condition_assoc, hbase])
  let u₂ : pullback h₁ b₁ ⟶ Y₂ :=
    pb.lift (pullback.fst h₁ b₁) (pullback.snd h₁ b₁ ≫ b₂)
      (by rw [Category.assoc, hbase, pullback.condition])
  let f₂ : pullback h₁ b₁ ⟶ pullback h₂ b₂ :=
    pullback.lift u₂ (pullback.snd h₁ b₁) (pb.lift_snd _ _ _)
  refine ⟨⟨f₁, f₂, ?_, ?_⟩, pullback.lift_fst .., pullback.lift_snd ..⟩
  · apply pullback.hom_ext
    · apply pb.hom_ext
      · simp only [Category.assoc, Category.id_comp, f₁, f₂, u₂, pullback.lift_fst, pb.lift_fst]
      · simp only [Category.assoc, Category.id_comp, f₁, f₂, u₂, pullback.lift_fst,
          pb.lift_snd, pullback.lift_snd_assoc, pullback.condition]
    · simp only [f₁, f₂, Category.assoc, pullback.lift_snd, Category.id_comp]
  · apply pullback.hom_ext
    · simp only [f₁, f₂, u₂, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pb.lift_fst, Category.id_comp]
    · simp only [f₁, f₂, Category.assoc, pullback.lift_snd, Category.id_comp]

private theorem abstract_pullback_hom_eq
    {B₁ B₂ B₀ Y₁ Y₂ Z : Scheme.{0}}
    {h₁ : Y₁ ⟶ B₁} {h₂ : Y₂ ⟶ B₂} {b₁ : B₀ ⟶ B₁} {b₂ : B₀ ⟶ B₂}
    {π : Y₂ ⟶ Y₁} {f : pullback h₂ b₂ ⟶ pullback h₁ b₁}
    (hf_fst : f ≫ pullback.fst h₁ b₁ = pullback.fst h₂ b₂ ≫ π)
    (hf_snd : f ≫ pullback.snd h₁ b₁ = pullback.snd h₂ b₂)
    {q₁ : Z ⟶ pullback h₁ b₁} {q₂ : Z ⟶ pullback h₂ b₂} {s₀ : Z ⟶ B₀}
    (hq_fst : (q₂ ≫ pullback.fst h₂ b₂) ≫ π = q₁ ≫ pullback.fst h₁ b₁)
    (hq₁_snd : q₁ ≫ pullback.snd h₁ b₁ = s₀)
    (hq₂_snd : q₂ ≫ pullback.snd h₂ b₂ = s₀) :
    q₂ ≫ f = q₁ := by
  apply pullback.hom_ext
  · rw [Category.assoc, hf_fst, ← Category.assoc, hq_fst]
  · rw [Category.assoc, hf_snd, hq₂_snd, hq₁_snd]

/-- Pulling a Cartesian comparison of signed stages back to the chosen valuation ring
gives an isomorphism preserving both projections and every marked complex point
(0.1s in kernel via `exists_abstract_pullback_iso` + `abstract_pullback_hom_eq`). -/
private theorem exists_integralChartIso_of_baseChange
    {E : Type} [Field E] [CMType E] [WeilData E]
    {K_sub F_sub : IntermediateField ℚ ℂ} [NumberField K_sub] [NumberField F_sub]
    (j : K_sub ≤ F_sub) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {M₁ : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K_sub)))}
    {M₂ : VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 F_sub)))}
    (C₁ : VacuumDescent.CubicalFibreModel.SignedCharts K_sub.val.toRingHom M₁ E)
    (C₂ : VacuumDescent.CubicalFibreModel.SignedCharts F_sub.val.toRingHom M₂ E)
    (π : M₂.group.left ⟶ M₁.group.left)
    (pb : IsPullback π M₂.group.hom M₁.group.hom
      (specMap (VacuumDescent.ringOfIntegersIncl j)))
    (mark : ∀ z, C₂.point z ≫ π = C₁.point z) :
    ∃ e : (VacuumDescent.CubicalFibreModel.integralChartSpace F_sub.val.toRingHom M₂ p).left ≅
          (VacuumDescent.CubicalFibreModel.integralChartSpace K_sub.val.toRingHom M₁ p).left,
      e.hom ≫ pullback.fst M₁.group.hom (VacuumDescent.CubicalFibreModel.integralBase K_sub.val.toRingHom p) =
        pullback.fst M₂.group.hom (VacuumDescent.CubicalFibreModel.integralBase F_sub.val.toRingHom p) ≫ π ∧
      e.hom ≫ pullback.snd M₁.group.hom (VacuumDescent.CubicalFibreModel.integralBase K_sub.val.toRingHom p) =
        pullback.snd M₂.group.hom (VacuumDescent.CubicalFibreModel.integralBase F_sub.val.toRingHom p) ∧
      ∀ z, (C₂.integralChartPoint (p := p) z).left ≫ e.hom = (C₁.integralChartPoint (p := p) z).left := by
  have hbase : VacuumDescent.CubicalFibreModel.integralBase F_sub.val.toRingHom p ≫
      specMap (VacuumDescent.ringOfIntegersIncl j) =
      VacuumDescent.CubicalFibreModel.integralBase K_sub.val.toRingHom p := by
    rw [VacuumDescent.CubicalFibreModel.integralBase, VacuumDescent.CubicalFibreModel.integralBase,
      specMap, specMap, specMap, ← Spec.map_comp]
    rfl
  obtain ⟨e, hfst, hsnd⟩ := exists_abstract_pullback_iso hbase π pb
  refine ⟨e, hfst, hsnd, fun z ↦ abstract_pullback_hom_eq hfst hsnd
    (s₀ := specMap (embValRing (p := p)).subtype) ?_ (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)⟩
  change (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ π = pullback.lift _ _ _ ≫ pullback.fst _ _
  rw [pullback.lift_fst, pullback.lift_fst, mark z]

/-- **2-way base-change invariance of `HasSplitWildOriginDisk` on M0 (`ERH.canonicalCMStage` ↔
`ERH.canonicalCMStageOver`):**
via `ERH.canonicalCMStageOver_chartFrame` (`GlobalCMModelToTheta.lean:1150`), an initial Cartier
origin disk on the `TM`-independent canonical stage `ERH.canonicalCMStage P s` is **logically
equivalent** to an initial Cartier origin disk on `ERH.canonicalCMStageOver P s F hF` for EVERY
finite overfield `F ≥ canonicalCMStageField P s`, EVERY scale `s_upper`, EVERY prime `p`
(including `p = 2` and `p ∣ discr k`), and EVERY `[PadicPlace p]`! -/
theorem canonicalCMStage_hasSplitWildOriginDisk_iff_over
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (F : IntermediateField ℚ ℂ) [NumberField F] (hF : ERH.canonicalCMStageField P s ≤ F)
    (s_upper : P.Φ s → ℂ) :
    (ERH.canonicalCMStage P s).HasSplitWildOriginDisk s_upper p ↔
      (ERH.canonicalCMStageOver P s F hF).HasSplitWildOriginDisk s_upper p := by
  let _ := (ERH.canonicalCMStage P s).action
  let _ := (ERH.canonicalCMStageOver P s F hF).action
  obtain ⟨π, _, cart, _, mark, _⟩ := ERH.canonicalCMStageOver_chartFrame P s F hF
  obtain ⟨e, _, _, he⟩ := exists_integralChartIso_of_baseChange hF
    (canonicalCMStage P s).chart (canonicalCMStageOver P s F hF).chart π.left cart.isPullback mark (p := p)
  refine exists_congr fun r₀ ↦ and_congr_right fun _ ↦ ?_
  let x (z : P.Φ s × Unit → ℂ) (q : P.Φ s × Unit) := (r₀ q.1 * s_upper q.1) * z q
  exact ⟨fun ⟨D⟩ ↦ ⟨D.mapOfEq e.inv (fun z ↦ (e.eq_comp_inv.mpr (he (x z))).symm)⟩,
    fun ⟨D⟩ ↦ ⟨D.mapOfEq e.hom (fun z ↦ he (x z))⟩⟩

/-- **2-way base-change invariance of `HasSplitWildOriginDisk` between ANY two M0 overfields**
`F, T ≥ canonicalCMStageField P s` (in particular between `R.chartStage` and `R.modelStage` inside
`ERH.JointStageRealization P s`!). -/
theorem canonicalCMStageOver_hasSplitWildOriginDisk_iff_between
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (F T : IntermediateField ℚ ℂ) [NumberField F] [NumberField T]
    (hF : ERH.canonicalCMStageField P s ≤ F) (hT : ERH.canonicalCMStageField P s ≤ T)
    (s_upper : P.Φ s → ℂ) :
    (ERH.canonicalCMStageOver P s F hF).HasSplitWildOriginDisk s_upper p ↔
      (ERH.canonicalCMStageOver P s T hT).HasSplitWildOriginDisk s_upper p :=
  (canonicalCMStage_hasSplitWildOriginDisk_iff_over F hF s_upper).symm.trans
    (canonicalCMStage_hasSplitWildOriginDisk_iff_over T hT s_upper)

/-- **M1 `ERH.JointStageRealization` invariance (`R.chartStage` ↔ `R.modelStage`):**
an origin disk on `R.chartStage` (over `R.chartField`) is equivalent to an origin disk on
`R.modelStage` (over `R.model.K`, consumed by `EndpointInputs.lean:324`). -/
theorem JointStageRealization.hasSplitWildOriginDisk_chartStage_iff_modelStage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (R : ERH.JointStageRealization P s) :
    R.chartStage.HasSplitWildOriginDisk R.model.s_upper p ↔
      R.modelStage.HasSplitWildOriginDisk R.model.s_upper p :=
  canonicalCMStageOver_hasSplitWildOriginDisk_iff_between R.chartField R.model.K
    R.le_chartField R.le_modelK R.model.s_upper

/-- **M1 `ERH.JointStageRealization` invariance (`ERH.canonicalCMStage` ↔ `R.modelStage`):**
an origin disk on the `TM`-independent stage `ERH.canonicalCMStage P s` transfers unconditionally
to `R.modelStage`! -/
theorem JointStageRealization.hasSplitWildOriginDisk_canonical_iff_modelStage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (R : ERH.JointStageRealization P s) :
    (ERH.canonicalCMStage P s).HasSplitWildOriginDisk R.model.s_upper p ↔
      R.modelStage.HasSplitWildOriginDisk R.model.s_upper p :=
  canonicalCMStage_hasSplitWildOriginDisk_iff_over R.model.K R.le_modelK R.model.s_upper

/-- **Direct `ERH.JointStageRealization` (`M1`) constructor of `HasSplitWildOriginDisk` from
integrality of `R.model.X` at the exit radii (`ZERO V`, `ZERO z`, `ZERO IntegralMarkedDisk`!):**
uses the fixed affine étale origin chart `(R.originOpen, R.originCoords, R.origin_landsIn, R.X_reads)`
already carried inside `R : ERH.JointStageRealization P s`, then transports from `R.chartStage` to
`R.modelStage` via `hasSplitWildOriginDisk_chartStage_iff_modelStage`! -/
theorem JointStageRealization.hasSplitWildOriginDisk_of_X_integral
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (R : ERH.JointStageRealization P s)
    (hX_int : ∀ j : P.Φ s, WildThetaDisc.IntegralCoeffs
      (((R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom)).rescale
        (fun τ ↦ (P.exists_splitWildExitScale s p τ).choose))) :
    R.modelStage.HasSplitWildOriginDisk R.model.s_upper p := by
  rw [← R.hasSplitWildOriginDisk_chartStage_iff_modelStage]
  let G := R.chartStage
  let c₀ : P.Φ s → ℂ := fun j ↦ PointFn.ofSection (R.originCoords j) _ (G.chart.point 0)
  let Y_ℂ : P.Φ s → MvPowerSeries (P.Φ s × Unit) ℂ := fun j ↦
    MvPowerSeries.C (c₀ j) +
      MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) ((R.model.X j).map R.model.K.val.toRingHom)
  have hV₀ : LandsIn (VacuumDescent.CubicalFibreModel.integralBase R.chartField.val.toRingHom p ≫
      (G.principal.model G.parallelogram).origin) R.originOpen := R.origin_landsIn.comp _
  have hzero_pt : G.chart.point 0 =
      VacuumDescent.CubicalFibreModel.complexBase R.chartField.val.toRingHom ≫
        (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ G.principal.group).left := by
    let b_over : Over.mk (VacuumDescent.CubicalFibreModel.complexBase R.chartField.val.toRingHom) ⟶
        Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) :=
      Over.homMk (VacuumDescent.CubicalFibreModel.complexBase R.chartField.val.toRingHom)
        (Category.comp_id _)
    have h0 : (0 : Over.mk (VacuumDescent.CubicalFibreModel.complexBase R.chartField.val.toRingHom) ⟶
        G.principal.group) = b_over ≫ 0 := (AddMonObj.comp_zero b_over).symm
    exact (congrArg Over.Hom.left (map_zero G.chart.expMap)).trans (congrArg Over.Hom.left h0)
  have hc₀_norm (j : P.Φ s) : ‖ιₚ (c₀ j)‖ ≤ 1 := by
    let a₀ : 𝓞 R.chartField := PointFn.ofSection (R.originCoords j) _
      (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ G.principal.group).left
    have hc₀_eq : c₀ j = R.chartField.val (a₀ : R.chartField) := by
      change PointFn.ofSection (R.originCoords j) _ (G.chart.point 0) = _
      rw [hzero_pt]
      exact PointFn.isRegularOn_ofSection (R.originCoords j)
        (CommRingCat.ofHom (R.chartField.val.toRingHom.comp (algebraMap (𝓞 R.chartField) R.chartField)))
        (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ G.principal.group).left
        R.origin_landsIn
    rw [hc₀_eq]
    exact norm_ringOfIntegers_le (ιₚ.comp R.chartField.val.toRingHom) a₀
  refine G.hasSplitWildOriginDisk_of_etaleChart R.model.s_upper R.originOpen R.originOpen_isAffine
    R.originCoords_isEtale hV₀ Y_ℂ ?_ ?_
  · intro x_ℂ hx_ℂ j
    have h0_in : LandsIn (G.chart.point (fun q ↦ R.model.s_upper q.1 * (0 : P.Φ s × Unit → ℂ) q))
        R.originOpen := by
      have harg : (fun q : P.Φ s × Unit ↦ R.model.s_upper q.1 * (0 : P.Φ s × Unit → ℂ) q) = 0 := by
        ext q; simp
      rw [harg, hzero_pt]
      exact R.origin_landsIn.comp _
    obtain ⟨_, hread⟩ := hx_ℂ h0_in
    refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
    let v' : P.Φ s → ℂ := fun τ ↦ v (τ, ())
    have hL := hread (PointFn.ofSection (R.originCoords j))
      (PointFn.isRegularOn_ofSection (R.originCoords j)) v
    have hR := R.X_reads j v'
    have hC_line : MvPowerSeries.rename (fun _ : P.Φ s × Unit ↦ ())
        (MvPowerSeries.rescale v (MvPowerSeries.C (c₀ j))) =
        taylorAtZero (fun _ : ℂ ↦ c₀ j) := by
      rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_C, MvPowerSeries.rename_C,
        taylorAtZero_const]
      rfl
    have hX_line : MvPowerSeries.rename (fun _ : P.Φ s × Unit ↦ ())
        (MvPowerSeries.rescale v
          (MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) ((R.model.X j).map R.model.K.val.toRingHom))) =
        MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
          (MvPowerSeries.rescale v' ((R.model.X j).map R.model.K.val.toRingHom)) := by
      have hinj : Function.Injective (fun τ : P.Φ s ↦ (τ, ())) := fun _ _ h ↦ congrArg Prod.fst h
      have hcomp : MvPowerSeries.rescale v
          (MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) ((R.model.X j).map R.model.K.val.toRingHom)) =
          MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ()))
            (MvPowerSeries.rescale v' ((R.model.X j).map R.model.K.val.toRingHom)) := by
        ext e
        let e₀ : P.Φ s →₀ ℕ := e.comapDomain (fun τ : P.Φ s ↦ (τ, ())) hinj.injOn
        have he₀ : e₀.mapDomain (fun τ : P.Φ s ↦ (τ, ())) = e := by
          ext ⟨τ, ⟨⟩⟩
          rw [Finsupp.mapDomain_apply_of_injective hinj]
          exact Finsupp.comapDomain_apply _ _ _ _
        rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename]
        rw [Finset.sum_eq_single e₀, Finset.sum_eq_single e₀, MvPowerSeries.coeff_rescale]
        · congr 1
          rw [← he₀]
          exact Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
        · intro b hb hne
          have hb' : b.mapDomain (fun τ : P.Φ s ↦ (τ, ())) = e := by simpa using hb
          exact (hne (Finsupp.mapDomain_injective hinj (hb'.trans he₀.symm))).elim
        · intro hnot
          exact (hnot (by simpa using he₀)).elim
        · intro b hb hne
          have hb' : b.mapDomain (fun τ : P.Φ s ↦ (τ, ())) = e := by simpa using hb
          exact (hne (Finsupp.mapDomain_injective hinj (hb'.trans he₀.symm))).elim
        · intro hnot
          exact (hnot (by simpa using he₀)).elim
      rw [hcomp]
      change ((MvPowerSeries.rename (fun _ : P.Φ s × Unit ↦ ())).comp
        (MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())))) _ = _
      rw [MvPowerSeries.rename_comp_rename]
    have ht_sub : taylorAtZero (fun c : ℂ ↦
        PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
          (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1))) - c₀ j) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
            (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1)))) -
          PowerSeries.C (c₀ j) := by
      ext n
      rw [map_sub, coeff_taylorAtZero, coeff_taylorAtZero]
      cases n with
      | zero => simp
      | succ m =>
        simp only [PowerSeries.coeff_succ_C, sub_zero]
        congr 1
        have hiter : iteratedDeriv (m + 1) (fun c : ℂ ↦
            PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
              (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1))) - c₀ j) =
            iteratedDeriv (m + 1) (fun c : ℂ ↦
              PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
                (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1)))) := by
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
          congr 1
          ext c
          exact deriv_sub_const (c₀ j)
        rw [hiter]
    have hL_eq : (fun c : ℂ ↦ PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
        (G.chart.point (fun q ↦ R.model.s_upper q.1 * (c • v) q))) =
        fun c : ℂ ↦ PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
          (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1))) :=
      funext fun c ↦ congrArg (fun w ↦ PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
        (G.chart.point w)) (funext fun ⟨τ, ⟨⟩⟩ ↦ rfl)
    dsimp only [Y_ℂ]
    rw [map_add, map_add, hC_line, hX_line, hR]
    change New.MarkedFrame.alongLine v _ = _
    rw [hL]
    dsimp only
    change taylorAtZero (fun c : ℂ ↦ PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
        (G.chart.point (fun q ↦ R.model.s_upper q.1 * (c • v) q))) =
        taylorAtZero (fun _ : ℂ ↦ c₀ j) +
          taylorAtZero (fun c : ℂ ↦ PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
            (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1))) - c₀ j)
    rw [hL_eq, ht_sub, taylorAtZero_const]
    ring
  · intro j d
    dsimp only [Y_ℂ]
    rw [map_add, map_add, MvPowerSeries.map_C, MvPowerSeries.rescale_eq_subst,
      MvPowerSeries.subst_C, map_add]
    have hinj : Function.Injective (fun τ : P.Φ s ↦ (τ, ())) := fun _ _ h ↦ congrArg Prod.fst h
    have hX_map : (MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ()))
        ((R.model.X j).map R.model.K.val.toRingHom)).map ιₚ =
        MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ()))
          ((R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom)) := by
      rw [← MvPowerSeries.map_map, ← MvPowerSeries.rename_map]
    rw [hX_map]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · by_cases hd : d = 0
      · subst hd; simpa [MvPowerSeries.coeff_C] using hc₀_norm j
      · rw [MvPowerSeries.coeff_C, ite_eq_right hd, norm_zero]; exact zero_le_one
    · let e₀ : P.Φ s →₀ ℕ := d.comapDomain (fun τ : P.Φ s ↦ (τ, ())) hinj.injOn
      have he₀_eq : e₀.mapDomain (fun τ : P.Φ s ↦ (τ, ())) = d := by
        ext ⟨τ, ⟨⟩⟩
        rw [Finsupp.mapDomain_apply_of_injective hinj]
        exact Finsupp.comapDomain_apply _ _ _ _
      rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rename]
      rw [Finset.sum_eq_single e₀]
      · have hprod : d.prod (fun w n ↦ (P.exists_splitWildExitScale s p w.1).choose ^ n) =
            e₀.prod (fun τ n ↦ (P.exists_splitWildExitScale s p τ).choose ^ n) := by
          rw [← he₀_eq]
          exact Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
        rw [hprod, ← MvPowerSeries.coeff_rescale]
        exact hX_int j e₀
      · intro b hb hne
        have hb' : b.mapDomain (fun τ : P.Φ s ↦ (τ, ())) = d := by simpa using hb
        exact (hne (Finsupp.mapDomain_injective hinj (hb'.trans he₀_eq.symm))).elim
      · intro hnot
        exact (hnot (by simpa using he₀_eq)).elim

/-- **Direct `ERH.JointStageRealization` (`M1`/`M6`) G1–G6 fixed-prime Schur bound (`EF-PLAN-002 · D4`):**
matches `carbon-7` Wave 32 (`EndpointInputs.lean:324`) verbatim — takes `R : ERH.JointStageRealization P s`,
`h_marked : R.model.HasMarkedEndpointSections (p := p) 1`, and an origin disk on `R.modelStage`
(equivalently on `R.chartStage` or `ERH.canonicalCMStage P s` by base-change invariance!). -/
theorem JointStageRealization.norm_schurJet_le_of_dvd_q₁_asymmetric
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp_q1 : p ∣ P.q₁ s)
    (R : ERH.JointStageRealization P s)
    (h_marked : R.model.HasMarkedEndpointSections (p := p) 1)
    (hdisk : (∃ τ : P.Φ s, P.splitWildExitGain s p τ ≠ 0) →
      R.modelStage.HasSplitWildOriginDisk R.model.s_upper p)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ)
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * R.model.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) :=
  canonicalCMStageOver_norm_schurJet_le_of_dvd_q₁_asymmetric hp_q1 R.model.K R.le_modelK
    R.model R.hvac h_marked hdisk hκ hf hc i' i

/-- **Direct `ERH.JointStageRealization` (`M1`/`M6`) G1–G6 fixed-prime Schur bound from
integrality of `R.model.X` at the exit radii (`ZERO V`, `ZERO z`, `ZERO IntegralMarkedDisk`,
`ZERO hvac`, `ZERO h_vac`, `ZERO M.U`!):**
composes `JointStageRealization.hasSplitWildOriginDisk_of_X_integral` with
`JointStageRealization.norm_schurJet_le_of_dvd_q₁_asymmetric` for ALL `p ∣ P.q₁ s`
(including `p = 2` and `p ∣ discr k`)! -/
theorem JointStageRealization.norm_schurJet_le_of_dvd_q₁_asymmetric_of_X_integral
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp_q1 : p ∣ P.q₁ s)
    (R : ERH.JointStageRealization P s)
    (h_marked : R.model.HasMarkedEndpointSections (p := p) 1)
    (hX_int : (∃ τ : P.Φ s, P.splitWildExitGain s p τ ≠ 0) →
      ∀ j : P.Φ s, WildThetaDisc.IntegralCoeffs
        (((R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom)).rescale
          (fun τ ↦ (P.exists_splitWildExitScale s p τ).choose)))
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ)
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * R.model.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) :=
  R.norm_schurJet_le_of_dvd_q₁_asymmetric hp_q1 h_marked
    (fun hpos ↦ R.hasSplitWildOriginDisk_of_X_integral (hX_int hpos)) hκ hf hc i' i

/-- Abstract-scheme CM-endomorphism determinant induction on a pulled-back affine étale chart
(0.5s in kernel: keeps `A` and `U` abstract, avoiding unfolding `ERH.canonicalCMStageOver` inside
`IsTaylorPoint.unique` and `det_etaleEnd_eq_markedProduct`). -/
private theorem integralCoeffs_exitScale_of_placeEtaleChart
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))}
    [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    (U : Uniformisation A (P.Φ s × Unit → ℂ))
    (hU_cm : ∀ (bE : 𝓞 (P.E s)) (v : P.Φ s × Unit → ℂ),
      U.expMap (cmActionFock (P.E s) Unit bE v) = bE • U.expMap v)
    (s_upper : P.Φ s → ℂ) (hs_ne : ∀ τ, s_upper τ ≠ 0)
    {V : A.left.Opens} (hV : IsAffineOpen V)
    (z : (P.Φ s × Unit) → Γ(A.left, V)) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
    (X_p : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
    (hcp_eq : ∀ (x' : Spec (CommRingCat.of (MvPowerSeries (P.Φ s × Unit) ℂ)) ⟶ A.left),
      New.MarkedFrame.IsTaylorPoint (fun w ↦ atGeneric U.expMap ((fun q ↦ s_upper q.1) * w)) x' →
      (∀ q, constantCoeff (New.MarkedFrame.chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x' q) = 0) →
      ∀ q : P.Φ s × Unit,
        New.MarkedFrame.chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x' q =
          MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) (X_p q.1))
    (htan : ∀ j τ : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ 1) (X_p j)‖ ≤ 1)
    (j : P.Φ s) :
    WildThetaDisc.IntegralCoeffs
      ((X_p j).rescale (fun τ ↦ (P.exists_splitWildExitScale s p τ).choose)) := by
  classical
  let β := New.Parameters.embValRingToValRingCp (p := p)
  let t : P.Φ s × Unit → ℂ := fun q ↦ s_upper q.1
  obtain ⟨x, I, hx, _, _, _, hi₀, hT, hcmp, -⟩ :=
    New.MarkedFrame.exists_chartParam_multiplication U t hV hz h₀ (β := β) (fun _ ↦ rfl)
  have hcenter : LandsIn (atGeneric U.expMap 0) V := by
    rw [New.MarkedFrame.atGeneric_expMap_zero]; exact h₀.comp _
  have hxV : LandsIn x V := (hx (by simpa using hcenter)).1
  have htan' (x') (hx' : New.MarkedFrame.IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x')
      (i u : P.Φ s × Unit) :
      ‖constantCoeff (pderiv i (New.MarkedFrame.chartParam z β x' u))‖ ≤ 1 := by
    have hT' (q : P.Φ s × Unit) : constantCoeff (New.MarkedFrame.chartParam z β x' q) = 0 := by
      rw [hx'.unique hx]; exact hT q
    rw [hcp_eq x' hx' hT' u]
    have hinj : Function.Injective (fun τ : P.Φ s ↦ (τ, ())) := fun _ _ h ↦ congrArg Prod.fst h
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add, Finsupp.coe_zero, Pi.zero_apply,
      Nat.cast_zero, zero_add, mul_one, MvPowerSeries.coeff_rename]
    have he1 : (Finsupp.single i.1 1).mapDomain (fun τ : P.Φ s ↦ (τ, ())) = Finsupp.single i 1 := by
      rcases i with ⟨τ, ⟨⟩⟩
      exact Finsupp.mapDomain_single
    rw [Finset.sum_eq_single (Finsupp.single i.1 1)]
    · exact htan u.1 i.1
    · intro b' hb' hne'
      have hb'' : b'.mapDomain (fun τ : P.Φ s ↦ (τ, ())) = Finsupp.single i 1 := by simpa using hb'
      exact (hne' (Finsupp.mapDomain_injective hinj (hb''.trans he1.symm))).elim
    · intro hnot
      exact (hnot (by simp [he1])).elim
  obtain ⟨N, hNx, hN⟩ :=
    New.MarkedFrame.exists_matchedFormalPoint U t hV hz h₀ (β := β) (fun _ ↦ rfl) htan'
  rw [hNx.unique hx] at hN
  have hcm (bE : 𝓞 (P.E s)) (y : P.Φ s × Unit) :
      MvPowerSeries.rescale (fun q : P.Φ s × Unit ↦ ιₚ (PlaceEmbedding.Φ q.1 (bE : P.E s))) (N.param y) =
        New.MarkedFrame.coordinatePullback N.param N.centered
          (New.MarkedFrame.etaleEnd z β I (bE • 𝟙 A) y) := by
    have hfix : New.MarkedFrame.integralZero (A := A) β ≫ (bE • 𝟙 A).left =
        New.MarkedFrame.integralZero β := by
      unfold New.MarkedFrame.integralZero
      rw [Category.assoc, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, smul_zero]
    have fend : LandsIn (I ≫ (bE • 𝟙 A).left) V := by
      apply New.MarkedFrame.landsIn_of_constantCoeff
      have h1 : (specMap (constantCoeff (σ := P.Φ s × Unit) (R := valRingCp p)) ≫ I) ≫
          (bE • 𝟙 A).left = New.MarkedFrame.integralZero (A := A) β := by
        rw [hi₀, hfix]
      rw [← Category.assoc, h1]
      exact h₀.comp _
    have heq (v : P.Φ s × Unit → ℂ) : atGeneric U.expMap (t * v) ≫ (bE • 𝟙 A).left =
        atGeneric U.expMap (t * ((fun q : P.Φ s × Unit ↦ PlaceEmbedding.Φ q.1 (bE : P.E s)) * v)) := by
      have h1 : t * ((fun q : P.Φ s × Unit ↦ PlaceEmbedding.Φ q.1 (bE : P.E s)) * v) =
          cmActionFock (P.E s) Unit bE (t * v) := by ext q; simp [cmActionFock_apply, mul_left_comm]
      rw [h1, atGeneric, atGeneric, hU_cm bE _, ← Over.comp_left, ModuleObj.comp_smul,
        Category.comp_id, ModuleObj.comp_smul]
    have hce := New.MarkedFrame.chartParam_end (fun q : P.Φ s × Unit ↦ PlaceEmbedding.Φ q.1 (bE : P.E s))
      (bE • 𝟙 A) hxV fend hT hcmp
      (New.MarkedFrame.taylorPoint_rescale_end U t _ _ heq hx) y
    simpa only [hN, Function.comp_def] using hce
  have hJ : (Matrix.of (fun u i : P.Φ s × Unit ↦ constantCoeff (pderiv i (N.param u)))).det ≠ 0 := by
    simpa only [hN, Function.comp_def] using
      New.MarkedFrame.chartParam_det_ne_zero U hz h₀ β t (fun q ↦ hs_ne q.1) hx
  obtain ⟨r, hr⟩ := P.exists_complex_splitWildExitScale s p 0
  have hrad (τ : P.Φ s) : ‖ιₚ (r τ)‖ = ‖(P.exists_splitWildExitScale s p τ).choose‖ := by
    simpa only [Pi.zero_apply, Rat.cast_zero, sub_zero,
      (P.exists_splitWildExitScale s p τ).choose_spec] using (hr τ).2
  obtain ⟨R_sc, hR0, hmono, ha, hstep⟩ := P.exists_partialExitScales s p
  have hint_N : WildThetaDisc.IntegralCoeffs
      ((N.param (j, ())).rescale (fun i : P.Φ s × Unit ↦ ιₚ (r i.1))) := by
    apply VacuumDescent.CubicalFibreModel.integralParams_of_endDetRadii N _
      (fun i ↦ R_sc i.1) (fun i k' ↦ (hrad i.1).le.trans (ha i.1 k'))
      (fun i ↦ (hR0 i.1).le) (fun i ↦ hmono i.1) _ (j, ())
    intro i k'
    obtain ⟨bE, hbE⟩ := P.exists_markedProduct_exitFraction s p i.1
    refine ⟨fun q ↦ ⟨ιₚ (PlaceEmbedding.Φ q.1 (bE : P.E s)),
        norm_ringOfIntegers_le (ιₚ.comp (PlaceEmbedding.Φ q.1)) bE⟩,
      New.MarkedFrame.etaleEnd z β I (bE • 𝟙 A), hcm bE, ?_⟩
    dsimp only
    rw [hstep, New.MarkedFrame.det_etaleEnd_eq_markedProduct N.param N.centered _ _ (hcm bE) hJ]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [Subring.coe_pow, Fintype.prod_prod_type, Fintype.prod_unique, RingHom.comp_apply] using hbE k'
  have hN_eq : N.param (j, ()) = MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) (X_p j) :=
    (congrFun hN (j, ())).trans (hcp_eq x hx hT (j, ()))
  rw [hN_eq] at hint_N
  intro d
  have hinj : Function.Injective (fun τ : P.Φ s ↦ (τ, ())) := fun _ _ h ↦ congrArg Prod.fst h
  have hd_le := hint_N (d.mapDomain (fun τ : P.Φ s ↦ (τ, ())))
  rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rename] at hd_le
  rw [Finset.sum_eq_single d] at hd_le
  · rw [norm_mul] at hd_le
    rw [MvPowerSeries.coeff_rescale, norm_mul]
    have hprod_norm : ‖(d.mapDomain (fun τ : P.Φ s ↦ (τ, ()))).prod (fun w n ↦ ιₚ (r w.1) ^ n)‖ =
        ‖d.prod (fun τ n ↦ (P.exists_splitWildExitScale s p τ).choose ^ n)‖ := by
      rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod, Finsupp.prod, norm_prod, norm_prod]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [norm_pow, norm_pow, hrad τ]
    rwa [← hprod_norm]
  · intro b' hb' hne'
    have hb'' : b'.mapDomain (fun τ : P.Φ s ↦ (τ, ())) = d.mapDomain (fun τ : P.Φ s ↦ (τ, ())) := by
      simpa using hb'
    exact (hne' (Finsupp.mapDomain_injective hinj hb'')).elim
  · intro hnot
    exact (hnot (by simp)).elim

/-- **ALL-PRIME 1ST-ORDER TANGENT → ALL-ORDER EXIT-RADIUS INTEGRALITY ON `ERH.JointStageRealization`
(`EF-PLAN-002 · D4`, ALL PRIMES `p` INCLUDING `p = 2`, `p ∣ discr k`, `p ∣ P.q₁ s`, AND `p = P.d`!):**
from **ONLY** 1st-order tangent integrality of `R.model.X` at the single prime `p`
(`∀ j τ, ‖ιₚ (R.model.K.val (coeff (single τ 1) (R.model.X j)))‖ ≤ 1` — the exact same predicate
as `JointStageTangentData.goodPrime_tangent_int`, ZERO global `HasIntegralMarkedTangents`!),
pulls back `R`'s built-in affine étale origin chart `(R.originOpen, R.originCoords)` to `Spec(embValRing p)`,
identifies `chartParam` verbatim with `R.model.X`, and applies the CM-endomorphism determinant
induction (`integralParams_of_endDetRadii` + `det_etaleEnd_eq_markedProduct` +
`exists_markedProduct_exitFraction`) to prove all-order integrality of `R.model.X` at the exact
`splitWildExitScale` radii! -/
theorem JointStageRealization.integralCoeffs_X_exitScale_of_firstOrder_tangent_int
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (R : ERH.JointStageRealization P s)
    (htan : ∀ j τ : P.Φ s,
      ‖ιₚ (R.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (R.model.X j)))‖ ≤ 1)
    (j : P.Φ s) :
    WildThetaDisc.IntegralCoeffs
      (((R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom)).rescale
        (fun τ ↦ (P.exists_splitWildExitScale s p τ).choose)) := by
  classical
  let G := ERH.canonicalCMStageOver P s R.chartField R.le_chartField
  let H := G.toIntegralCMStage P s
  let _ : ModuleObj (𝓞 (P.E s)) H.principal.group := H.action
  let η := R.chartField.val.toRingHom
  let b := VacuumDescent.CubicalFibreModel.integralBase η p
  let A := (Over.pullback b).obj H.principal.group
  let π := pullback.fst H.principal.group.hom b
  let β := New.Parameters.embValRingToValRingCp (p := p)
  let U := (H.overPlace p).choose
  let t : P.Φ s × Unit → ℂ := fun q ↦ R.model.s_upper q.1
  let V_H : H.principal.group.left.Opens := R.originOpen
  let coords_H : P.Φ s → Γ(H.principal.group.left, V_H) := R.originCoords
  let V : A.left.Opens := π ⁻¹ᵁ V_H
  have hπ_aff : IsAffineHom π :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback H.principal.group.hom b).flip
      inferInstance
  have hV : IsAffineOpen V := @IsAffineOpen.preimage _ _ V_H R.originOpen_isAffine π hπ_aff
  let e_idx : (P.Φ s × Unit) ≃ P.Φ s := Equiv.prodPUnit (P.Φ s)
  let z : (P.Φ s × Unit) → Γ(A.left, V) := fun q ↦ π.app V_H (coords_H q.1)
  have hz : IsEtaleChart A.hom V z :=
    ERH.VacuumDescent.StageModelFromPrincipal.isEtaleChart_pullback b e_idx R.originCoords_isEtale
  have h₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V := by
    have h0_comp : (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left ≫ π =
        b ≫ (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ H.principal.group).left := by
      let cart := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) b (A := H.principal.group)
      have h1 : (Over.map b).map (0 : 𝟙_ _ ⟶ A) ≫ (Over.mapPullbackAdj b).counit.app H.principal.group =
          (0 : (Over.map b).obj (Over.mk (𝟙 _)) ⟶ H.principal.group) :=
        cart.linear (U := Over.mk (𝟙 _)) |>.map_zero
      have h2 : (Over.homMk b (by simp) : (Over.map b).obj (Over.mk (𝟙 _)) ⟶ Over.mk (𝟙 _)) ≫
          (0 : Over.mk (𝟙 _) ⟶ H.principal.group) = 0 := AddMonObj.comp_zero _
      exact congrArg CommaMorphism.left (h1.trans h2.symm)
    exact landsIn_preimage.mpr (h0_comp.symm ▸ R.origin_landsIn.comp _)
  have hproj (v : P.Φ s × Unit → ℂ) : atGeneric U.expMap v ≫ π = G.chart.point v :=
    (H.overPlace p).choose_spec.2.1 v
  have hsec_eq {C_ring : CommRingCat} (u : Spec C_ring ⟶ A.left) (q : P.Φ s × Unit) :
      PointFn.ofSection (z q) C_ring u = PointFn.ofSection (coords_H q.1) C_ring (u ≫ π) := by
    by_cases hu : LandsIn u V
    · change PointFn.ofSection (π.app V_H (coords_H q.1)) C_ring u = _
      rw [Scheme.Hom.app_eq_appLE]
      exact PointFn.ofSection_appLE π le_rfl (coords_H q.1) hu
    · have hu' : ¬ LandsIn (u ≫ π) V_H := fun h ↦ hu (landsIn_preimage.mpr h)
      rw [PointFn.ofSection_eq_zero hu, PointFn.ofSection_eq_zero hu']
  refine integralCoeffs_exitScale_of_placeEtaleChart U (H.overPlace p).choose_spec.2.2.1
    R.model.s_upper R.model.hs_upper_ne hV z hz h₀
    (fun i ↦ (R.model.X i).map (ιₚ.comp R.model.K.val.toRingHom)) ?_ ?_ j
  · intro x' hx' hT' q
    let c₀ : ℂ := PointFn.ofSection (R.originCoords q.1) (CommRingCat.of ℂ) (G.chart.point 0)
    have hofSec : PointFn.ofSection (z q) (CommRingCat.of (MvPowerSeries (P.Φ s × Unit) ℂ)) x' =
        MvPowerSeries.C c₀ +
          MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ()))
            ((R.model.X q.1).map R.model.K.val.toRingHom) := by
      have h0_in : LandsIn (atGeneric U.expMap (t * 0)) V := by
        rw [mul_zero, New.MarkedFrame.atGeneric_expMap_zero]; exact h₀.comp _
      obtain ⟨_, hread⟩ := hx' h0_in
      refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
      let v' : P.Φ s → ℂ := fun τ ↦ v (τ, ())
      have hL := hread (PointFn.ofSection (z q)) (PointFn.isRegularOn_ofSection (z q)) v
      have hR := R.X_reads q.1 v'
      have hC_line : MvPowerSeries.rename (fun _ : P.Φ s × Unit ↦ ())
          (MvPowerSeries.rescale v (MvPowerSeries.C c₀)) = taylorAtZero (fun _ : ℂ ↦ c₀) := by
        rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_C, MvPowerSeries.rename_C,
          taylorAtZero_const]; rfl
      have hinj : Function.Injective (fun τ : P.Φ s ↦ (τ, ())) := fun _ _ h ↦ congrArg Prod.fst h
      have hX_line : MvPowerSeries.rename (fun _ : P.Φ s × Unit ↦ ())
          (MvPowerSeries.rescale v
            (MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) ((R.model.X q.1).map R.model.K.val.toRingHom))) =
          MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
            (MvPowerSeries.rescale v' ((R.model.X q.1).map R.model.K.val.toRingHom)) := by
        have hcomp : MvPowerSeries.rescale v
            (MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) ((R.model.X q.1).map R.model.K.val.toRingHom)) =
            MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ()))
              (MvPowerSeries.rescale v' ((R.model.X q.1).map R.model.K.val.toRingHom)) := by
          ext e
          let e₀ : P.Φ s →₀ ℕ := e.comapDomain (fun τ : P.Φ s ↦ (τ, ())) hinj.injOn
          have he₀ : e₀.mapDomain (fun τ : P.Φ s ↦ (τ, ())) = e := by
            ext ⟨τ, ⟨⟩⟩
            rw [Finsupp.mapDomain_apply_of_injective hinj]
            exact Finsupp.comapDomain_apply _ _ _ _
          rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename]
          rw [Finset.sum_eq_single e₀, Finset.sum_eq_single e₀, MvPowerSeries.coeff_rescale]
          · congr 1
            rw [← he₀]
            exact Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
          · intro b' hb' hne'
            have hb'' : b'.mapDomain (fun τ : P.Φ s ↦ (τ, ())) = e := by simpa using hb'
            exact (hne' (Finsupp.mapDomain_injective hinj (hb''.trans he₀.symm))).elim
          · intro hnot; exact (hnot (by simpa using he₀)).elim
          · intro b' hb' hne'
            have hb'' : b'.mapDomain (fun τ : P.Φ s ↦ (τ, ())) = e := by simpa using hb'
            exact (hne' (Finsupp.mapDomain_injective hinj (hb''.trans he₀.symm))).elim
          · intro hnot; exact (hnot (by simpa using he₀)).elim
        rw [hcomp]
        change ((MvPowerSeries.rename (fun _ : P.Φ s × Unit ↦ ())).comp
          (MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())))) _ = _
        rw [MvPowerSeries.rename_comp_rename]
      have ht_sub : taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (R.originCoords q.1) (CommRingCat.of ℂ)
            (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1))) - c₀) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (R.originCoords q.1) (CommRingCat.of ℂ)
              (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1)))) -
            PowerSeries.C c₀ := by
        ext n
        rw [map_sub, coeff_taylorAtZero, coeff_taylorAtZero]
        cases n with
        | zero => simp
        | succ m =>
          simp only [PowerSeries.coeff_succ_C, sub_zero]
          congr 1
          have hiter : iteratedDeriv (m + 1) (fun c : ℂ ↦
              PointFn.ofSection (R.originCoords q.1) (CommRingCat.of ℂ)
                (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1))) - c₀) =
              iteratedDeriv (m + 1) (fun c : ℂ ↦
                PointFn.ofSection (R.originCoords q.1) (CommRingCat.of ℂ)
                  (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1)))) := by
            rw [iteratedDeriv_succ', iteratedDeriv_succ']
            congr 1
            ext c
            exact deriv_sub_const c₀
          rw [hiter]
      have hL_eq : (fun c : ℂ ↦ PointFn.ofSection (z q) (CommRingCat.of ℂ)
          (atGeneric U.expMap (t * (c • v)))) =
          fun c : ℂ ↦ PointFn.ofSection (R.originCoords q.1) (CommRingCat.of ℂ)
            (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1))) := by
        funext c
        rw [hsec_eq]
        exact (congrArg (PointFn.ofSection (R.originCoords q.1) (CommRingCat.of ℂ))
          (hproj (t * (c • v)))).trans
          (congrArg (fun w ↦ PointFn.ofSection (R.originCoords q.1) (CommRingCat.of ℂ)
            (G.chart.point w)) (funext fun ⟨τ, ⟨⟩⟩ ↦ rfl))
      have hL' : MvPowerSeries.rename (fun _ : P.Φ s × Unit ↦ ())
          (MvPowerSeries.rescale v
            (PointFn.ofSection (z q) (CommRingCat.of (MvPowerSeries (P.Φ s × Unit) ℂ)) x')) =
          taylorAtZero (fun c : ℂ ↦ PointFn.ofSection (R.originCoords q.1) (CommRingCat.of ℂ)
            (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1)))) :=
        hL.trans (congrArg taylorAtZero hL_eq)
      rw [map_add, map_add, hC_line, hX_line, hR, hL']
      change taylorAtZero (fun c : ℂ ↦ PointFn.ofSection (R.originCoords q.1) (CommRingCat.of ℂ)
          (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1)))) =
          taylorAtZero (fun _ : ℂ ↦ c₀) +
            taylorAtZero (fun c : ℂ ↦ PointFn.ofSection (R.originCoords q.1) (CommRingCat.of ℂ)
              (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v' y.1))) - c₀)
      rw [ht_sub, taylorAtZero_const]
      ring
    have hX0 : constantCoeff (R.model.X q.1) = 0 := by
      apply R.model.K.val.injective
      have h0 := congrArg (PowerSeries.coeff 0) (R.X_reads q.1 0)
      rw [coeff_taylorAtZero] at h0
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero,
        Pi.zero_apply, mul_zero] at h0
      have hzero : (fun _ : P.Φ s × Unit ↦ (0 : ℂ)) = 0 := rfl
      rw [hzero, sub_self] at h0
      have hlhs : PowerSeries.coeff 0 (MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
          (MvPowerSeries.rescale (0 : P.Φ s → ℂ) ((R.model.X q.1).map R.model.K.val.toRingHom))) =
          R.model.K.val (constantCoeff (R.model.X q.1)) := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        change MvPowerSeries.constantCoeff (MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
          (MvPowerSeries.rescale (0 : P.Φ s → ℂ) ((R.model.X q.1).map R.model.K.val.toRingHom))) = _
        rw [MvPowerSeries.constantCoeff_rename, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
          MvPowerSeries.coeff_rescale, Finsupp.prod_zero_index, one_mul,
          MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_map]
        rfl
      rw [hlhs] at h0
      exact h0.trans (map_zero R.model.K.val).symm
    have hcp : New.MarkedFrame.chartParam z β x' q =
        MvPowerSeries.C (ιₚ c₀ - ((PointFn.ofSection (z q) _ (New.MarkedFrame.integralZero (A := A) β) : valRingCp p) : ℂ_[p])) +
        MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ()))
          ((R.model.X q.1).map (ιₚ.comp R.model.K.val.toRingHom)) := by
      unfold New.MarkedFrame.chartParam
      rw [hofSec, map_add, MvPowerSeries.map_C, ← MvPowerSeries.map_map, ← MvPowerSeries.rename_map,
        map_sub]
      ring
    have hconst0 : ιₚ c₀ - ((PointFn.ofSection (z q) _ (New.MarkedFrame.integralZero (A := A) β) : valRingCp p) : ℂ_[p]) = 0 := by
      have h := congrArg constantCoeff hcp
      rw [hT' q, map_add, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_rename,
        MvPowerSeries.constantCoeff_map, hX0, map_zero, add_zero] at h
      exact h.symm
    rw [hcp, hconst0, map_zero, zero_add]
  · intro i τ
    rw [MvPowerSeries.coeff_map]
    exact htan i τ

/-- **Direct `ERH.JointStageRealization` (`M1`) constructor of `HasSplitWildOriginDisk` from ONLY
1st-order tangent integrality of `R.model.X` at the single prime `p`** (`ZERO` global
`HasIntegralMarkedTangents`, `ZERO V`/`z`/`IntegralMarkedDisk`; ALL primes `p`, incl. `p = 2`
and `p ∣ discr k`!). -/
theorem JointStageRealization.hasSplitWildOriginDisk_of_firstOrder_tangent_int
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (R : ERH.JointStageRealization P s)
    (htan : ∀ j τ : P.Φ s,
      ‖ιₚ (R.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (R.model.X j)))‖ ≤ 1) :
    R.modelStage.HasSplitWildOriginDisk R.model.s_upper p :=
  R.hasSplitWildOriginDisk_of_X_integral
    (R.integralCoeffs_X_exitScale_of_firstOrder_tangent_int htan)

/-- **Direct `ERH.JointStageRealization` (`M1`/`M6`) G1–G6 fixed-prime Schur bound from ONLY
1st-order tangent integrality of `R.model.X` at the single prime `p` (`EF-PLAN-002 · D4`):**
matches `carbon-2`'s `HasCMCartierBounds.of_jointStageRealization` 1st-order `htan` predicate
verbatim (and needs ZERO `hprim`, ZERO global `HasIntegralMarkedTangents`, ZERO `V`/`z`,
ZERO `IntegralMarkedDisk`, ZERO `M.U`!), discharging ALL of JR-002 G1–G6 for EVERY `p ∣ P.q₁ s`
(including `p = 2` and `p ∣ discr k`)! -/
theorem JointStageRealization.norm_schurJet_le_of_dvd_q₁_asymmetric_of_firstOrder_tangent_int
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp_q1 : p ∣ P.q₁ s)
    (R : ERH.JointStageRealization P s)
    (h_marked : R.model.HasMarkedEndpointSections (p := p) 1)
    (htan : (∃ τ : P.Φ s, P.splitWildExitGain s p τ ≠ 0) →
      ∀ j τ : P.Φ s,
        ‖ιₚ (R.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (R.model.X j)))‖ ≤ 1)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ)
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * R.model.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) :=
  R.norm_schurJet_le_of_dvd_q₁_asymmetric hp_q1 h_marked
    (fun hpos ↦ R.hasSplitWildOriginDisk_of_firstOrder_tangent_int (htan hpos)) hκ hf hc i' i

/-- **ZERO-`h_marked` / ZERO-`HasIntegralMarkedTangents` / ZERO-`h_proj` ALL-GAIN FIXED-PRIME
SCHUR BOUND ON `ERH.JointStageRealization` (`EF-PLAN-002 · D4`):**
combines `MarkedPrincipalCMStage.norm_schurJet_le_of_splitWildOriginDisk` (valid for EVERY exit
gain including zero without `HasMarkedEndpointSections 1` or projective embedding!) with
`JointStageRealization.hasSplitWildOriginDisk_of_firstOrder_tangent_int`, proving the exact live
flagship `HasStandardDataDivisibility.norm_schurJet_le_of_dvd_q₁` G6 Schur bound for ALL
`p ∣ P.q₁ s` (including `p = 2` and `p ∣ discr k`) and ALL readings `[PadicPlace p]` from **ONLY**
single-prime 1st-order tangent integrality `htan` of `R.model.X`! -/
theorem JointStageRealization.norm_schurJet_le_of_firstOrder_tangent_int
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp_q1 : p ∣ P.q₁ s)
    (R : ERH.JointStageRealization P s)
    (htan : ∀ j τ : P.Φ s,
      ‖ιₚ (R.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (R.model.X j)))‖ ≤ 1)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ)
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ c τ * R.model.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
          wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
            ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
        P.splitWildLightRowDebit p *
          (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
        diagramDigitSumLoss p κ N : ℝ) :=
  R.modelStage.norm_schurJet_le_of_splitWildOriginDisk hp_q1 R.model R.hvac_modelStage
    R.model.hasIntegralVacuum (R.hasSplitWildOriginDisk_of_firstOrder_tangent_int htan)
    hκ hf hc i' i

end GeometricCubeAndRosati

section

open CommRingCat PointFn New.MarkedFrame VacuumDescent VacuumDescent.CubicalFibreModel
open scoped Classical

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
variable {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The integral point of a prescribed disk reads the stored coordinates of the
joint model after centering, at the scale of this disk. -/
theorem JointStageRealization.centeredCoordinates_of_integralDisk (R : JointStageRealization P s)
    (r : P.Φ s → ℂ) (D : IntegralMarkedDisk p (fun z : P.Φ s × Unit → ℂ ↦
      (R.chartStage.chart.integralChartPoint (p := p)
        (fun q ↦ (r q.1 * R.model.s_upper q.1) * z q)).left)) :
    let x (z : P.Φ s × Unit → ℂ) (q : P.Φ s × Unit) := (r q.1 * R.model.s_upper q.1) * z q
    let y := (R.chartStage.chart.originDisk x D).point
    LandsIn y R.originOpen ∧
      y ≫ R.chartStage.principal.group.hom = specMap C ≫ integralBase R.chartField.val.toRingHom p ∧
      specMap constantCoeff ≫ y = integralBase R.chartField.val.toRingHom p ≫
        (0 : Over.mk (𝟙 _) ⟶ R.chartStage.principal.group).left ∧
      ∀ j, let Y := rename Prod.fst (ofSection (R.originCoords j) _ y)
           (Y - C (constantCoeff Y)).map embValRing.subtype =
             ((R.model.X j).map R.model.K.val.toRingHom).rescale r := by
  let G := R.chartStage
  let x (z : P.Φ s × Unit → ℂ) (i : P.Φ s × Unit) := (r i.1 * R.model.s_upper i.1) * z i
  have hx : x 0 = 0 := by ext; simp [x]
  let A := G.chart.originDisk x D
  have land : LandsIn A.point R.originOpen := by
    apply landsIn_of_constantCoeff
    rw [G.chart.originDisk_constantCoeff_eq_origin x hx D]
    exact R.origin_landsIn.comp _
  let L : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun q ↦ (r q.1 * R.model.s_upper q.1) • ContinuousLinearMap.proj q
  refine ⟨land, G.chart.originDisk_comp_hom x (L.analyticAt 0) D,
    G.chart.originDisk_constantCoeff_eq_origin x hx D, fun j ↦ ?_⟩
  let f := ofSection (R.originCoords j)
  let Y := rename Prod.fst (f _ A.point)
  let g (z : P.Φ s × Unit → ℂ) := f (of ℂ) (G.chart.point (x z))
  have raw (v : P.Φ s → ℂ) :
      alongLine v (Y.map (embValRing (p := p)).subtype) =
        taylorAtZero (fun c : ℂ ↦ g (c • (fun i ↦ v i.1))) := by
    have read := (A.reads f (isRegularOn_ofSection (R.originCoords j)) land (fun i ↦ v i.1)).2
    dsimp only [Y]
    rw [← rename_map, alongLine_eq_subst, Cubical.subst_rename Prod.fst
      (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_linearSeries _))]
    exact (alongLine_eq_subst _ _).symm.trans read
  have val0 : (embValRing (p := p)).subtype (constantCoeff Y) = g 0 := by
    have e := congrArg PowerSeries.constantCoeff (raw 0)
    simpa only [constantCoeff_alongLine, constantCoeff_map, constantCoeff_taylorAtZero, zero_smul] using e
  change (Y - C (constantCoeff Y)).map _ = _
  apply mvPowerSeries_eq_of_forall_line
  intro v
  change alongLine v ((Y - C (constantCoeff Y)).map _) = alongLine v _
  rw [map_sub, MvPowerSeries.map_C, map_sub, alongLine_C, raw, val0]
  simp only [alongLine, RingHom.comp_apply, rescale_rescale]
  refine Eq.trans ?_ (R.X_reads j (r * v)).symm
  let b := g 0
  let h (c : ℂ) := g (c • (fun i ↦ v i.1))
  have ha : AnalyticAt ℂ h 0 := (A.reads f (isRegularOn_ofSection (R.originCoords j)) land _).1
  have centered : AnalyticAt ℂ (fun c ↦ h c - b) 0 := ha.sub analyticAt_const
  have cent : taylorAtZero h - PowerSeries.C b = taylorAtZero (fun c ↦ h c - b) := by
    rw [sub_eq_iff_eq_add, ← taylorAtZero_const b,
      ← taylorAtZero_add centered (analyticAt_const (v := b))]
    apply congrArg taylorAtZero
    funext c
    exact (sub_add_cancel _ _).symm
  refine cent.trans (congrArg taylorAtZero (funext fun c ↦ ?_))
  dsimp only [h, b, g]
  rw [hx]
  apply congrArg (fun t ↦ f _ (G.chart.point t) - f _ (G.chart.point 0))
  funext i
  change (r i.1 * R.model.s_upper i.1) * (c * v i.1) =
    R.model.s_upper i.1 * (c * (r i.1 * v i.1))
  ring

/-- A formal point with the centered coordinate readings of the supplied disk. -/
theorem JointStageRealization.exists_centeredCoordinates_of_integralDisk (R : JointStageRealization P s)
    (r : P.Φ s → ℂ) (D : IntegralMarkedDisk p (fun z : P.Φ s × Unit → ℂ ↦
      (R.chartStage.chart.integralChartPoint (p := p)
        (fun q ↦ (r q.1 * R.model.s_upper q.1) * z q)).left)) :
    ∃ y : Spec (of (MvPowerSeries (P.Φ s × Unit) (embValRing (p := p)))) ⟶
        R.chartStage.principal.group.left, LandsIn y R.originOpen ∧
      y ≫ R.chartStage.principal.group.hom = specMap C ≫ integralBase R.chartField.val.toRingHom p ∧
      specMap constantCoeff ≫ y = integralBase R.chartField.val.toRingHom p ≫
        (0 : Over.mk (𝟙 _) ⟶ R.chartStage.principal.group).left ∧
      ∀ j, let Y := rename Prod.fst (ofSection (R.originCoords j) _ y)
           (Y - C (constantCoeff Y)).map embValRing.subtype =
             ((R.model.X j).map R.model.K.val.toRingHom).rescale r :=
  ⟨_, R.centeredCoordinates_of_integralDisk r D⟩

/-- Comparison of the two marked charts on the valuation ring of the given reading.
The same index equivalence transports the line opens and their normalized Taylor bases. -/
structure JointStageRealization.IntegralChartComparison (R : JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] where
  iso : (integralChartSpace R.model.K.val.toRingHom
      (R.modelStage.principal.model R.modelStage.parallelogram) p).left ≅
    (integralChartSpace R.chartField.val.toRingHom
      (R.chartStage.principal.model R.chartStage.parallelogram) p).left
  index : R.modelStage.principal.chart ≃ R.chartStage.principal.chart
  markedPoint : ∀ z, (R.modelStage.chart.integralChartPoint (p := p) z).left ≫ iso.hom =
    (R.chartStage.chart.integralChartPoint (p := p) z).left
  overReading : iso.hom ≫ pullback.snd R.chartStage.principal.group.hom (integralBase R.chartField.val.toRingHom p) =
    pullback.snd R.modelStage.principal.group.hom (integralBase R.model.K.val.toRingHom p)
  lineOpen : ∀ j, pullback.fst R.modelStage.principal.group.hom (integralBase R.model.K.val.toRingHom p) ⁻¹ᵁ
      R.modelStage.principal.line.opens j =
    iso.hom ⁻¹ᵁ (pullback.fst R.chartStage.principal.group.hom (integralBase R.chartField.val.toRingHom p) ⁻¹ᵁ
      R.chartStage.principal.line.opens (index j))
  normalizedBasis : ∀ j, LandsIn (R.chartStage.chart.point 0) (R.chartStage.principal.line.opens (index j)) →
    ∀ (t v : P.Φ s → ℂ),
      taylorAtZero (fun c : ℂ ↦ R.modelStage.chart.basis (fun y ↦ t y.1 * (c * v y.1)) j /
        R.modelStage.chart.basis 0 j) =
      taylorAtZero (fun c : ℂ ↦ R.chartStage.chart.basis (fun y ↦ t y.1 * (c * v y.1)) (index j) /
        R.chartStage.chart.basis 0 (index j))

/-- The comparison comes from the Cartesian map along the given inclusion of coefficient fields. -/
def JointStageRealization.integralChartComparison (R : JointStageRealization P s) (p : ℕ)
    [Fact p.Prime] [PadicPlace p] : R.IntegralChartComparison p := Classical.choice <| by
  let _ := (canonicalCMStageOver P s R.chartField R.le_chartField).action
  let _ := (canonicalCMStageOver P s R.model.K R.le_modelK).action
  obtain ⟨π, i, cart, opens, mark, basis⟩ := canonicalCMStageOver_exists_chartFrame_factor P s
    R.le_chartField R.le_modelK R.chartField_le_modelK
  obtain ⟨e, hπ, hb, he⟩ := exists_integralChartIso_of_baseChange R.chartField_le_modelK
    R.chartStage.chart R.modelStage.chart π.left cart.isPullback mark (p := p)
  refine ⟨⟨e, i, he, hb, fun j ↦ ?_, fun j hj ↦ (basis j hj).2⟩⟩
  have hopen : R.modelStage.principal.line.opens j = π.left ⁻¹ᵁ R.chartStage.principal.line.opens (i j) := opens j
  rw [hopen]
  exact congrArg (fun f : _ ⟶ R.chartStage.principal.group.left ↦ f ⁻¹ᵁ R.chartStage.principal.line.opens (i j)) hπ.symm

/-- Transport the supplied disk at its given parameters, including its formal point,
from the model of the Schur estimate to the coefficient field of the étale chart. -/
def JointStageRealization.chartDiskOfModelDisk (R : JointStageRealization P s)
    {I : Type} [Fintype I] (x : (I → ℂ) → (P.Φ s × Unit → ℂ))
    (D : IntegralMarkedDisk p (fun z ↦ (R.modelStage.chart.integralChartPoint (p := p) (x z)).left)) :
    IntegralMarkedDisk p (fun z ↦ (R.chartStage.chart.integralChartPoint (p := p) (x z)).left) :=
  let cmp := R.integralChartComparison p
  D.mapOfEq cmp.iso.hom (fun z ↦ cmp.markedPoint (x z))

/-- The given formal point on the chosen étale chart reads the stored coordinates
at `u` and specializes to the zero section over the specified finite reading. -/
def JointStageRealization.IsPadicExitPoint (R : JointStageRealization P s) (u : P.Φ s → ℂ_[p])
    (z : Spec (of (MvPowerSeries (P.Φ s) (valRingCp p))) ⟶ R.chartStage.principal.group.left) : Prop :=
  let b := specMap (Parameters.embValRingToValRingCp (p := p)) ≫ integralBase R.chartField.val.toRingHom p
  let o := b ≫ (0 : Over.mk (𝟙 _) ⟶ R.chartStage.principal.group).left
  LandsIn z R.originOpen ∧ z ≫ R.chartStage.principal.group.hom = specMap C ≫ b ∧
    specMap constantCoeff ≫ z = o ∧ ∀ j,
      let f := ofSection (R.originCoords j)
      seriesToCp (f _ z - C (f _ o)) = ((R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom)).rescale u

/-- Existence of a based formal point with the prescribed completed coordinates. -/
def JointStageRealization.ReadsPadicExitCoordinates (R : JointStageRealization P s) (u : P.Φ s → ℂ_[p]) : Prop :=
  ∃ z, R.IsPadicExitPoint u z

/-- Extend coefficients to the completed valuation ring, identify the marked variables
and rescale them by the given integral diagonal. -/
def padicDiskRescale {I : Type} [Fintype I] (v : I → valRingCp p) :
    MvPowerSeries (I × Unit) (embValRing (p := p)) →+* MvPowerSeries I (valRingCp p) :=
  (rescale v).comp ((MvPowerSeries.map Parameters.embValRingToValRingCp).comp (rename (Prod.fst : I × Unit → I)).toRingHom)

/-- Centering commutes with coefficient extension and integral rescaling. -/
private theorem centered_baseChange {I : Type} (Y : MvPowerSeries I (embValRing (p := p)))
    (v : I → valRingCp p) :
    let Z := (Y.map Parameters.embValRingToValRingCp).rescale v
    seriesToCp (Z - C (constantCoeff Z)) =
      (((Y - C (constantCoeff Y)).map embValRing.subtype).map ιₚ).rescale
        (fun i ↦ (v i : ℂ_[p])) := by
  intro Z
  apply MvPowerSeries.ext
  intro d
  by_cases hd : d = 0
  · subst d
    simp [seriesToCp, coeff_zero_eq_constantCoeff_apply, Raynaud.constantCoeff_rescale_mv]
  · simp only [seriesToCp, coeff_map, map_sub, coeff_C_of_ne_zero hd, sub_zero,
      Z, coeff_rescale, Finsupp.prod, map_mul, map_prod, map_pow, map_zero, mul_zero]
    rfl

/-- Coefficient extension followed by dilation preserves both the structural map
and the zero section of a formal point. -/
private theorem baseChangePoint {I : Type} [Fintype I] {X S : Scheme.{0}} {U : X.Opens}
    (coords : I → Γ(X, U)) (π : X ⟶ S) (b : Spec (of (embValRing (p := p))) ⟶ S)
    (o : Spec (of (embValRing (p := p))) ⟶ X)
    (y : Spec (of (MvPowerSeries (I × Unit) (embValRing (p := p)))) ⟶ X) (hy : LandsIn y U)
    (hb : y ≫ π = specMap C ≫ b) (ho : specMap constantCoeff ≫ y = o) (v : I → valRingCp p) :
    let β := Parameters.embValRingToValRingCp (p := p)
    let z := specMap (padicDiskRescale v) ≫ y
    LandsIn z U ∧
      z ≫ π = specMap C ≫ specMap β ≫ b ∧ specMap constantCoeff ≫ z = specMap β ≫ o ∧ ∀ j,
      let f := ofSection (coords j)
      let Y := rename Prod.fst (f _ y)
      seriesToCp (f _ z - C (f _ (specMap β ≫ o))) =
        (((Y - C (constantCoeff Y)).map embValRing.subtype).map ιₚ).rescale
          (fun i ↦ (v i : ℂ_[p])) := by
  intro β z
  let φ := padicDiskRescale v
  have hC : specMap φ ≫ specMap C = specMap C ≫ specMap β := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply Spec.map_inj.mpr
    apply CommRingCat.hom_ext
    refine RingHom.ext fun a ↦ ?_
    change (rescale v) ((rename (Prod.fst : I × Unit → I) (C a)).map β) = C (β a)
    rw [rename_C, MvPowerSeries.map_C, rescale_eq_subst, subst_C]
  have hε : specMap constantCoeff ≫ specMap φ = specMap β ≫ specMap constantCoeff := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply Spec.map_inj.mpr
    apply CommRingCat.hom_ext
    refine RingHom.ext fun t ↦ ?_
    change constantCoeff ((rescale v) ((rename Prod.fst t).map β)) = β (constantCoeff t)
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_map, constantCoeff_rename]
    simp
  have hz : LandsIn z U := hy.comp _
  have center : specMap constantCoeff ≫ z = specMap β ≫ o := by
    dsimp only [z]
    rw [← Category.assoc, hε, Category.assoc, ho]
  refine ⟨hz, ?_, center, fun j ↦ ?_⟩
  · dsimp only [z]
    rw [Category.assoc, hb, ← Category.assoc, hC, Category.assoc]
  intro f Y
  have hzj : f _ z = (Y.map β).rescale v := isRegularOn_ofSection _ (ofHom φ) y hy
  have hcenter : f _ (specMap β ≫ o) = constantCoeff (f _ z) := by
    rw [← center]
    exact isRegularOn_ofSection (coords j) (ofHom (constantCoeff (σ := I) (R := valRingCp p))) z hz
  rw [hcenter, hzj]
  exact centered_baseChange Y v

/-- The explicit completed pullback of this marked disk reads exactly the
prescribed coordinates multiplied by the given integral diagonal. -/
theorem JointStageRealization.padicExitPoint_of_integralDisk (R : JointStageRealization P s)
    (r : P.Φ s → ℂ) (D : IntegralMarkedDisk p (fun z : P.Φ s × Unit → ℂ ↦
      (R.chartStage.chart.integralChartPoint (p := p)
        (fun q ↦ (r q.1 * R.model.s_upper q.1) * z q)).left)) (v : P.Φ s → valRingCp p) :
    let x (z : P.Φ s × Unit → ℂ) (q : P.Φ s × Unit) := (r q.1 * R.model.s_upper q.1) * z q
    let y := (R.chartStage.chart.originDisk x D).point
    R.IsPadicExitPoint ((ιₚ ∘ r) * (fun i ↦ (v i : ℂ_[p]))) (specMap (padicDiskRescale v) ≫ y) := by
  intro x y
  obtain ⟨hy, hb, ho, read⟩ := R.centeredCoordinates_of_integralDisk r D
  obtain ⟨hz, base, center, centered⟩ := baseChangePoint R.originCoords _ _ _ y hy hb ho v
  refine ⟨hz, base, ?_, fun j ↦ (centered j).trans ?_⟩
  · exact center.trans (Category.assoc _ _ _).symm
  · have h := congrArg (fun T : MvPowerSeries (P.Φ s) ℂ ↦
      (T.map (ιₚ (p := p))).rescale (fun i ↦ (v i : ℂ_[p]))) (read j)
    simpa only [New.map_rescale, MvPowerSeries.map_map, rescale_rescale] using h

/-- The boundary point of the marked disk gives an integral formal point over the
completed valuation ring for every smaller tuple, including zero coordinates. -/
theorem JointStageRealization.exists_padicExitCoordinates (R : JointStageRealization P s)
    (disk : R.modelStage.HasSplitWildOriginDisk R.model.s_upper p)
    (u : P.Φ s → ℂ_[p]) (hu : ∀ i, ‖u i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖) :
    R.ReadsPadicExitCoordinates u := by
  obtain ⟨a, ha, ⟨D⟩⟩ := disk
  have hab (i) : ‖ιₚ (p := p) (a i)‖ = ‖(P.exists_splitWildExitScale s p i).choose‖ :=
    (ha i).trans (P.exists_splitWildExitScale s p i).choose_spec.symm
  have hne (i) : ιₚ (p := p) (a i) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [ha]
    exact Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : Nat.Prime p).pos) _
  let v (i : P.Φ s) : valRingCp p := ⟨u i / ιₚ (a i), by
    apply mem_valRingCp.mpr
    rw [norm_div]
    exact div_le_one_of_le₀ ((hu i).trans_eq (hab i).symm) (norm_nonneg _)⟩
  have scale : (ιₚ ∘ a) * (fun i ↦ (v i : ℂ_[p])) = u := by
    funext i
    change ιₚ (a i) * (u i / ιₚ (a i)) = u i
    rw [mul_comm, div_mul_cancel₀ _ (hne i)]
  have point := R.padicExitPoint_of_integralDisk a
    (R.chartDiskOfModelDisk (fun z q ↦ (a q.1 * R.model.s_upper q.1) * z q) D) v
  exact ⟨_, scale ▸ point⟩

/-- A joint stage has the signed exit disk exactly when its stored Taylor
coordinates are integral at the chosen complementary Cartier radii. -/
theorem JointStageRealization.hasSplitWildOriginDisk_iff_X_integral (R : JointStageRealization P s) :
    R.modelStage.HasSplitWildOriginDisk R.model.s_upper p ↔
      ∀ j : P.Φ s, WildThetaDisc.IntegralCoeffs
        (((R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom)).rescale
          (fun i ↦ (P.exists_splitWildExitScale s p i).choose)) := by
  refine ⟨?_, R.hasSplitWildOriginDisk_of_X_integral⟩
  intro disk j d
  obtain ⟨z, _, _, _, read⟩ := R.exists_padicExitCoordinates disk
    (fun i ↦ (P.exists_splitWildExitScale s p i).choose) (fun _ ↦ le_rfl)
  rw [← read j, MvPowerSeries.coeff_map]
  exact mem_valRingCp.mp (Subtype.property _)

end

end ERH

end AsymmetricJR002Line
