import GbAbsorbedGaussEnergyPowerScales

namespace GoldbachAbsorbedConjugatedGaussEnergy

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase OAI.CompletedHeight
open OAI.ActualEisensteinCoordinates (residue lift residue_lift odd_residue_iff_not_two_dvd)
open OAI.CompletedGauss (primaryGenerator primaryGenerator_spec squarefreeGaussCoefficient)
open OAI.CanonicalQuadraticSieve (Supported primaryGenerator_admissible)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals outsideSquarefree_admissible)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.QuadraticGaussRay hiding O
open OAI.QuadraticAllOddCRT OAI.ConcreteTraceCRT
open GoldbachSexticBandKernel (gaussAmplitude)
open GoldbachActualDualGaussRaySaving GoldbachModFourSixthRaySelector GoldbachSquarefreeDualGaussPhase
open GoldbachDampedMovingL2Scale GoldbachAbsorbedGaussEnergyPowerScales
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate ContDiff

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => Ideal.span ({z} : Set O)

theorem norm_fixedGValue_of_odd (r : Coord) (hr : odd r) : ‖fixedGValue r‖ = 1 := by
  let a := lift r
  have ha : residue a = r := residue_lift r
  have had : odd (residue a) := ha.symm ▸ hr
  have hu : IsUnit (Ideal.Quotient.mk cubicTwoIdeal a) := by
    let : Field (O ⧸ cubicTwoIdeal) := Ideal.Quotient.field _
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hm := Ideal.Quotient.eq_zero_iff_mem.mp hz
    have hd : (2 : O) ∣ a := by simpa only [cubicTwoIdeal, Ideal.mem_span_singleton, neg_dvd] using hm
    exact (odd_residue_iff_not_two_dvd a).mp had hd
  have hχ := congrArg (fun η : MulChar (O ⧸ cubicTwoIdeal) O => η (Ideal.Quotient.mk cubicTwoIdeal a))
    (cubicChar_pow_three cubicTwoIdeal cubicTwoIdeal_good)
  simp only [MulChar.pow_apply' _ (by decide : (3 : ℕ) ≠ 0), MulChar.one_apply hu] at hχ
  have he := congrArg eisEmbedding hχ
  simp only [map_pow, map_one] at he
  have hn := Complex.norm_eq_one_of_pow_eq_one he (by decide : (3 : ℕ) ≠ 0)
  rw [← ha]
  simp only [fixedGValue, ← fixed_two_mk_eq_residue_lift, norm_mul, norm_inv, hn, inv_one, one_mul]
  rw [quadraticRayValue_eq_fourthRoot _ had]
  simp [fourthRoot]

theorem star_conjugate_norm_window (W : ℝ → ℂ) (θ x : ℝ) :
    star (normTwistedSource (fun x => star (W x)) (-θ) x) = normTwistedSource W θ x := by
  simp only [normTwistedSource, star_mul, OAI.SecondPassIntegration.logPhase_conjugate, neg_neg, star_star]
  exact mul_comm _ _

noncomputable def starRay (right : Bool) (G : Coord → ℂ) (r : Coord) : ℂ :=
  star (sourceDualRayWeight right G r) / fixedGValue r

theorem norm_starRay_le (right : Bool) (G : Coord → ℂ) (B : ℝ) (hG : ∀ r, odd r → ‖G r‖ ≤ B)
    (r : Coord) (hr : odd r) : ‖starRay right G r‖ ≤ 2 * B := by
  rw [starRay, norm_div, norm_star, norm_fixedGValue_of_odd r hr, div_one]
  exact norm_sourceDualRayWeight right G B hG r hr

set_option maxHeartbeats 1100000 in
/-- This is the dual orientation of the Gauss profile after conjugation of
both the norm character and the sextic row character. -/
theorem conjugated_gauss_absorbed_energy_power_scales (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) (σ ε η : ℝ) (hσ : 1 / 20 < σ) (hσ' : σ ≤ 1 / 4)
    (hε : 0 < ε) (hη : 0 < η) (hη' : η < 1 / 4) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ degree : ℕ, ∀ W : ℝ → ℂ,
      Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W → ∃ C : ℝ, 0 < C ∧
      ∀ (θ Z y t c w : ℝ), 1 ≤ Z → 0 ≤ y → 0 ≤ c → b ≤ Z ^ w →
      ∀ (s : O), s ≠ 0 → L * N[J[s]] ≤ Z ^ t →
      ∀ (D : ℕ), b * Z ^ y ≤ D → ∀ T : Finset O,
      (∀ d ∈ T, d ≠ 0 ∧ N[J[d]] ≤ Z ^ c ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[d]).count P < 6) →
      ∀ (M : Id), M ≠ 0 → ∀ (right : Bool) (G : Coord → ℂ) (B : ℝ),
      0 < B → (∀ r, odd r → ‖G r‖ ≤ B) →
      let u := ((1 + σ) * y - (t + c)) / 6
      (∑ d ∈ T, ‖∑ I ∈ outsideSquarefreeIdeals (primeSupport M ∪ reflectionExcludedPrimes q) D,
        (moebius I : ℂ) * star (χ I.absNorm) * star (idealRowHom (s * d) I) *
          sourceDualRayWeight right G (residue (primaryGenerator I)) *
          normTwistedSource W θ (N[I] / Z ^ y)‖ ^ 2) ≤
        C * (1 + ‖θ‖) ^ degree * (B ^ 2 *
          dampedSixthEnvelope σ ε (Z ^ c) (Z ^ w) (Z ^ y) (Z ^ u) * N[M] ^ (2 * η)) := by
  obtain ⟨L, hL, degree, hBound⟩ := actual_gauss_absorbed_energy_power_scales q χ a b ha hb σ ε η hσ hσ' hε hη hη'
  refine ⟨L, hL, degree, ?_⟩
  intro W hs hW
  let W' (x : ℝ) := star (W x)
  have hs' : Function.support W' ⊆ Set.Icc a b := fun x hx => hs (fun h => hx (by simp [W', h]))
  have hW' : ContDiff ℝ ∞ W' := Complex.conjCLE.contDiff.comp hW
  obtain ⟨C, hC, h⟩ := hBound W' hs' hW'
  refine ⟨4 * C, by positivity, ?_⟩
  intro θ Z y t c w hZ hy hc hw s hS hShift D hD T hT M hM right G B hB hG
  let S := primeSupport M ∪ reflectionExcludedPrimes q
  let F := outsideSquarefreeIdeals S D
  let f (d : O) (I : Id) := squarefreeGaussCoefficient I * gaussAmplitude false I * χ I.absNorm *
    idealRowHom (s * d) I * starRay right G (residue (primaryGenerator I)) *
    normTwistedSource W' (-θ) (N[I] / Z ^ y)
  let g (d : O) (I : Id) := (moebius I : ℂ) * star (χ I.absNorm) * star (idealRowHom (s * d) I) *
    sourceDualRayWeight right G (residue (primaryGenerator I)) * normTwistedSource W θ (N[I] / Z ^ y)
  have hTerm (d : O) (I : Id) (hI : I ∈ F) : star (f d I) = g d I := by
    have hbad : OAI.CanonicalQuadraticSieve.fixedBadPrimes ⊆ S :=
      (reflectionExcludedPrimes_bad q).trans Finset.subset_union_right
    have hAdm := outsideSquarefree_admissible S D hbad I hI
    have hSup : Supported I := ⟨hAdm.1, hAdm.2.2⟩
    have hGen := primaryGenerator_spec I (primaryGenerator_admissible I hAdm)
    have hOdd : odd (residue (primaryGenerator I)) :=
      supported_residue_odd _ (hGen.1.symm ▸ hSup)
    let r := residue (primaryGenerator I)
    have hG0 : fixedGValue r ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_fixedGValue_of_odd r hOdd]; norm_num)
    have hphase : fixedGValue r * starRay right G r = star (sourceDualRayWeight right G r) := by
      rw [starRay, mul_comm, div_mul_cancel₀ _ hG0]
    have hphase' : star (fixedGValue r) * star (starRay right G r) = sourceDualRayWeight right G r := by
      simpa only [star_mul, star_star, mul_comm (star (fixedGValue r))] using congrArg star hphase
    unfold f g
    rw [squarefree_source_dual_phase I hSup hAdm.2.1]
    simp only [star_mul, star_intCast, W', star_conjugate_norm_window]
    calc
      _ = ((moebius I : ℂ) * star (χ I.absNorm) * star (idealRowHom (s * d) I)) *
          (star (fixedGValue r) * star (starRay right G r)) * normTwistedSource W θ (N[I] / Z ^ y) := by ring
      _ = _ := by rw [hphase']
  have hNorm (d : O) : ‖∑ I ∈ F, g d I‖ = ‖∑ I ∈ F, f d I‖ := by
    have he : (∑ I ∈ F, g d I) = star (∑ I ∈ F, f d I) := by
      rw [star_sum]
      exact Finset.sum_congr rfl (fun I hI => (hTerm d I hI).symm)
    rw [he, norm_star]
  change (∑ d ∈ T, ‖∑ I ∈ F, g d I‖ ^ 2) ≤ _
  simp_rw [hNorm]
  have h' := h (-θ) Z y t c w hZ hy hc hw s hS hShift D hD T hT M hM false
    (starRay right G) (2 * B) (mul_pos (by norm_num) hB) (norm_starRay_le right G B hG)
  rw [norm_neg] at h'
  exact h'.trans_eq (by ring)

#print axioms conjugated_gauss_absorbed_energy_power_scales

end GoldbachAbsorbedConjugatedGaussEnergy

