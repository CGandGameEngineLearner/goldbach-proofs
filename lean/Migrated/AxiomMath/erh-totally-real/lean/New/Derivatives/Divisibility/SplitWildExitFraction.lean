import New.Derivatives.Divisibility.SplitWildWeight
import New.Derivatives.Vacuum.MarkedPhysicalFrame
import New.Derivatives.Vacuum.PhysicalEndpointJets
import New.UpperBound.Divisibility.JetExponent
import New.UpperBound.Kernels.ThetaLiftGauge
import Lib.CM.Integrality.ThetaChartOfMultiplication

/-!
# Inertia-averaged split-wild Cartier radii (`ExitFractionAverage.exitFractionAt`) and ordinary-reading `D = 1` Hessian integrality

Provides the complete `p ∣ discr k` repair for `splitWild_rows` on top of
`New.Derivatives.Sharpness.ExitFractionAverage` (`P.exitFractionAt`, which averages identically to
`P.localWeight q e` over `w ∈ finPlacesAbove L⁺ p` at EVERY prime `p`, including `p ∣ discr k`,
`p = 2`, and `p = P.d`):

1. **Periodicity, rationality, and strictly positive complementary Cartier radius at EVERY prime `p`
   (including `p ∣ discr k` and `p = 2`):**
   * `New.frobCoset_add_orderOf`: `frobCoset φ (e + orderOf (frobAtEmb φ)) = frobCoset φ e`;
   * `New.Parameters.splitWildExitGain`: exact rational value of
     `∑'_{e > 0} P.exitFractionAt p e (P.placeRow s τ) w / p ^ e`;
   * `New.Parameters.splitWildExitGain_eq_tsum`: exact real series identity;
   * `New.Parameters.inv_frobCoset_le_splitWildExitExponent`:
     `1 / (Fintype.card (inertiaSubgroup φ) * (p ^ orderOf (frobAtEmb φ) - 1)) ≤ 1 / (p - 1) - P.splitWildExitGain s p τ`;
   * `New.Parameters.exists_splitWildExitScale`: algebraic scale `t : ℂ_[p]` of exact norm
     `p ^ (-(1 / (p - 1) - P.splitWildExitGain s p τ))`.
2. **Exact agreement with `P.frobPartnerWeight` and `P.splitWildPartnerGain` at ALL unramified
   fixed-support primes (`p ∣ P.q₁ s`, `¬(p : ℤ) ∣ discr k`):**
   * `New.Parameters.exitFractionAt_eq_frobPartnerWeight_of_dvd_q₁_not_dvd_discr`;
   * `New.Parameters.splitWildExitGain_eq_splitWildPartnerGain_of_dvd_q₁_not_dvd_discr`.
3. **Complete elimination of the `p ∣ discr k` ordinary-reading obstruction:**
   at ANY `F`-ordinary reading `ι : PadicPlace p` (i.e.
   `∀ τ₁ τ₂ : P.Φ s, star (placeOfEmb (ιₚ.comp ((Φ τ₁).comp (algebraMap P.F (P.E s))))) ≠ placeOfEmb (ιₚ.comp ((Φ τ₂).comp (algebraMap P.F (P.E s))))`):
   * `New.Parameters.exitFractionAt_eq_zero_of_ordinaryF`: `P.exitFractionAt p e (P.placeRow s τ) w = 0`
     for every `e` and every `τ`;
   * `New.Parameters.splitWildExitGain_eq_zero_of_ordinaryF`: `P.splitWildExitGain s p τ = 0` for all `τ`;
   * `New.Parameters.exists_rosati_unit_gap_of_ordinaryF`: for every `i, j : P.Φ s`, there exists
     `b : 𝓞 P.F` with `‖ιₚ (Φ i b) - ιₚ (star (Φ j b))‖ = 1` (a `p`-adic unit);
   * `New.Parameters.norm_constantCoeff_hessian_le_one_of_ordinaryF`: therefore
     `‖constantCoeff (MarkedFrame.hessian f i j)‖ ≤ 1` with **ZERO `P.markedDiscrClearer` factor (`D = 1`)**,
     closing the zero-weight branch at ordinary `p ∣ discr k` readings directly;
   * `New.Parameters.integralMarkedTranslateDerivatives_one_of_ordinaryF` and
     `New.Parameters.norm_schurJet_le_diagramDigitSumLoss_of_ordinaryF`: complete all-rank `D = 1`
     Schur-jet bound `‖ιₚ (schurJet κ (V.jetSeriesPi (fun τ ↦ c τ * t τ) f) i' i)‖ ≤ p ^ (diagramDigitSumLoss p κ N)`
     at every `F`-ordinary reading (including every ordinary reading above `p ∣ discr k`) directly
     from the primitive CM presentation (zero `splitWild` Cartier certificate needed).

Next consumer: `carbon-6` (`FrobeniusPatternAverage.lean` / `SplitWildWeight.lean` / `SplitWildLines.lean`)
to unify `P.frobPartnerWeight` at `p ∣ discr k` with `P.exitFractionAt` and consume
`splitWildExitGain` + `norm_schurJet_le_diagramDigitSumLoss_of_ordinaryF` on `ERH.main_of_thetaModel`.
-/

noncomputable section

open New NumberField InfinitePlace Finset MvPowerSeries
open scoped Classical

namespace New

/-- When two integers agree modulo I and q is zero in its residue ring,
their q-th powers agree modulo the square of I. -/
private theorem pow_sub_pow_mem_sq {R : Type*} [CommRing R] {I : Ideal R} {q : ℕ}
    (hq : (q : R ⧸ I) = 0) {a b : R} (hab : a - b ∈ I) : a ^ q - b ^ q ∈ I ^ 2 := by
  let red := Ideal.Quotient.mk I
  have heq : red a = red b := Ideal.Quotient.eq.mpr hab
  have hsum : ∑ i ∈ range q, a ^ i * b ^ (q - 1 - i) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change red _ = 0
    rw [map_sum]
    calc
      _ = ∑ _i ∈ range q, (red b) ^ (q - 1) := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, map_pow, map_pow, heq, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (mem_range.mp hi))]
      _ = 0 := by simp [nsmul_eq_mul, hq]
  rw [← geom_sum₂_mul a b q, sq]
  exact Ideal.mul_mem_mul hsum hab

/-- A single global CM integer separates a chosen prime above p and all
its residue embeddings. At that prime b^q-b is a uniformizer, even at 2. -/
theorem exists_ramifiedResidueSeparator {E : Type} [Field E] [NumberField E] {p : ℕ}
    [Fact p.Prime] (w : FinPlace E) (hw : w ∈ finPlacesAbove E p) :
    ∃ b : 𝓞 E, b ∉ w.asIdeal ∧
      (∀ x : 𝓞 E, x ∉ w.asIdeal → ∃ n : ℕ, x - b ^ n ∈ w.asIdeal) ∧
      b ^ w.q - b ∈ w.asIdeal ∧ b ^ w.q - b ∉ w.asIdeal ^ 2 ∧
      ∀ w' ∈ finPlacesAbove E p, w' ≠ w → b ∈ w'.asIdeal := by
  classical
  let κ := 𝓞 E ⧸ w.asIdeal
  let red := Ideal.Quotient.mk w.asIdeal
  let : w.asIdeal.IsMaximal := w.isMaximal
  let : Field κ := Ideal.Quotient.field _
  let : Fintype κ := Fintype.ofFinite _
  have hq : w.q = Fintype.card κ := by
    rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_eq_fintype_card
  have hq0 : (w.q : κ) = 0 := by rw [hq, Nat.cast_card_eq_zero]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := κˣ)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g : κ)
  change red a = (g : κ) at ha
  have hqa : red (a ^ w.q) = red a := by rw [map_pow, hq, FiniteField.pow_card]
  have hlt : w.asIdeal ^ 2 < w.asIdeal := by
    have := w.isPrime
    simpa using Ideal.pow_succ_lt_pow w.ne_bot 1
  obtain ⟨π, hπ, hπ2⟩ := IsConcreteLE.exists_of_lt hlt
  let c := a ^ w.q + π
  have hc : red c = red a := by simp only [c, map_add, hqa, Ideal.Quotient.eq_zero_iff_mem.mpr hπ, add_zero, red]
  obtain ⟨b, hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := finPlacesAbove E p) (fun v : FinPlace E ↦ v.asIdeal)
    (fun v ↦ if v = w then 2 else 1) (fun v _ ↦ Ideal.prime_of_isPrime v.ne_bot v.isPrime)
    (fun v _ v' _ hne h ↦ hne (IsDedekindDomain.HeightOneSpectrum.ext h))
    (fun v ↦ if v = w then c else 0)
  have hbc : b - c ∈ w.asIdeal ^ 2 := by simpa using hb w hw
  have hred : red b = red a := (Ideal.Quotient.eq.mpr (Ideal.pow_le_self (by decide : 2 ≠ 0) hbc)).trans hc
  have hsq := pow_sub_pow_mem_sq hq0 (Ideal.Quotient.eq.mp hred)
  have hfirst : b ^ w.q - b + π ∈ w.asIdeal ^ 2 := by
    convert (w.asIdeal ^ 2).sub_mem hsq hbc using 1
    dsimp [c]
    ring
  refine ⟨b, fun h ↦ g.ne_zero (ha ▸ hred ▸ Ideal.Quotient.eq_zero_iff_mem.mpr h), ?_,
    Ideal.Quotient.eq.mp (by change red (b ^ w.q) = red b; rw [map_pow, hq, FiniteField.pow_card]), ?_, ?_⟩
  · intro x hx
    let u : κˣ := Units.mk0 (red x) (fun hz ↦ hx (Ideal.Quotient.eq_zero_iff_mem.mp hz))
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.mpr (hg u) : u ∈ Submonoid.powers g)
    refine ⟨n, Ideal.Quotient.eq.mp ?_⟩
    change red x = red (b ^ n)
    rw [map_pow, hred, ha]
    exact (congrArg Units.val hn).symm
  · intro h
    exact hπ2 (by simpa using (w.asIdeal ^ 2).sub_mem hfirst h)
  · intro w' hw' hne
    simpa [hne] using hb w' hw'

/-- The norm of a uniformizer measured by the actual coefficient embedding. -/
private theorem norm_of_mem_notMem_sq {E : Type} [Field E] [NumberField E] {p : ℕ}
    [hp : Fact p.Prime] (σ : E →+* ℂ_[p]) (a : 𝓞 E)
    (ha : a ∈ (placeOfEmb σ).asIdeal) (ha₂ : a ∉ (placeOfEmb σ).asIdeal ^ 2) :
    ‖σ (a : E)‖ = (p : ℝ) ^ (-(1 / ((placeOfEmb σ).asIdeal.ramificationIdx ℤ : ℝ))) := by
  let w := placeOfEmb σ
  let e := w.asIdeal.ramificationIdx ℤ
  have he : 0 < e := w.asIdeal.ramificationIdx_pos ℤ
  have hm : multiplicity w.asIdeal (Ideal.span {a}) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd
      (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (by simpa only [pow_one] using ha)))
      (fun h ↦ ha₂ ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp h)))
  have hne : a ≠ 0 := by
    rintro rfl
    exact ha₂ (Ideal.zero_mem _)
  have hv : w.valuation E (a : E) = WithZero.exp (-1) := by
    rw [show w.valuation E (a : E) = w.intValuation a from w.valuation_of_algebraMap a,
      w.intValuation_eq_exp_neg_multiplicity hne, hm]
    rfl
  have hvp : w.valuation E (p : E) = WithZero.exp (-(e : ℤ)) := by
    rw [show w.valuation E (p : E) = w.intValuation (p : 𝓞 E) by simpa using w.valuation_of_algebraMap (p : 𝓞 E),
      w.intValuation_eq_exp_neg_multiplicity (Nat.cast_ne_zero.mpr hp.out.ne_zero),
      ← ramificationIdx_eq_multiplicity_natCast (natCast_mem_placeOfEmb σ)]
  have heq := (isEquiv_placeOfEmb σ).eq_iff.mpr (show w.valuation E ((a : E) ^ e) = w.valuation E (p : E) by
    rw [map_pow, hv, hvp, ← WithZero.exp_nsmul, nsmul_eq_mul]; simp)
  have heq' : ‖σ (a : E)‖ ^ e = (p : ℝ)⁻¹ := by
    simpa [Valuation.comap_apply, NormedField.valuation_apply, norm_pow, norm_p_eq_inv] using congrArg NNReal.toReal heq
  change _ = (p : ℝ) ^ (-(1 / (e : ℝ)))
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) he.ne').mp
  rw [heq', ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ p)]
  rw [show -(1 / (e : ℝ)) * e = -1 by field_simp]
  exact (Real.rpow_neg_one _).symm

private theorem norm_pow_gap_le {p : ℕ} [Fact p.Prime] {a b : ℂ_[p]} (n : ℕ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a ^ n - b ^ n‖ ≤ ‖a-b‖ := by
  rw [← geom_sum₂_mul a b n, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_mul, norm_pow, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) ha)).trans
    (pow_le_one₀ (norm_nonneg _) hb)

/-- Frobenius strictly contracts differences of distinct integral elements with equal residue. -/
private theorem norm_frob_sub_lt {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : p ∣ n)
    {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hpos : 0 < ‖x-y‖) (hclose : ‖x-y‖ < 1) :
    ‖x ^ n - y ^ n‖ < ‖x-y‖ := by
  let a : valRingCp p := ⟨x,hx⟩
  let b : valRingCp p := ⟨y,hy⟩
  let red := IsLocalRing.residue (valRingCp p)
  have heq : red a = red b := residue_eq_iff_valuation_sub_lt_one.mpr hclose
  let S := ∑ i ∈ range n, a ^ i * b ^ (n-1-i)
  have hred : red S = red 0 := by
    simp only [S, map_sum, map_zero]
    calc
      _ = ∑ _i ∈ range n, red b ^ (n-1) := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, map_pow, map_pow, heq, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (mem_range.mp hi))]
      _ = 0 := by simp [nsmul_eq_mul, (CharP.cast_eq_zero_iff _ p n).mpr hn]
  have hs : ‖(S : ℂ_[p])‖ < 1 := by simpa [← NNReal.coe_lt_coe] using (residue_eq_iff_valuation_sub_lt_one.mp hred)
  have hfac : x ^ n - y ^ n = (S : ℂ_[p]) * (x - y) := by
    exact congrArg ((valRingCp p).subtype) (geom_sum₂_mul a b n).symm
  rw [hfac, norm_mul]
  exact mul_lt_of_lt_one_left hpos hs

/-- The CM integer chosen at a marked prime separates every conjugate of its
Frobenius power by at least one uniformizer. This is a lower bound on each
factor of the tangent determinant at any ramified or unramified reading. -/
theorem exists_cmInteger_frobeniusGap {E : Type} [Field E] [NumberField E] {p : ℕ}
    [hp : Fact p.Prime] (σ : E →+* ℂ_[p]) :
    let w := placeOfEmb σ
    ∃ b : 𝓞 E, (∀ x : 𝓞 E, x ∉ w.asIdeal → ∃ n : ℕ, x - b ^ n ∈ w.asIdeal) ∧
      ∀ (τ : E →+* ℂ_[p]) (k : ℕ),
        (p : ℝ) ^ (-(1 / (w.asIdeal.ramificationIdx ℤ : ℝ))) ≤ ‖σ (b : E) ^ (p ^ (k+1)) - τ (b : E)‖ ∧
        (placeOfEmb τ ≠ w → ‖σ (b : E) ^ (p ^ (k+1)) - τ (b : E)‖ = 1) := by
  intro w
  have hw := (mem_finPlacesAbove_iff hp.out).mpr (natCast_mem_placeOfEmb σ)
  obtain ⟨b,hunit,hgen,hb,hb₂,hother⟩ := exists_ramifiedResidueSeparator w hw
  refine ⟨b,hgen,fun τ k ↦ ?_⟩
  let q := w.q
  let n := p ^ (k+1)
  let a := σ (b : E)
  let c := τ (b : E)
  have ha : ‖a‖ = 1 := le_antisymm (norm_ringOfIntegers_le σ b) (not_lt.mp (fun h ↦ hunit ((mem_placeOfEmb σ b).mpr h)))
  have hc : ‖c‖ ≤ 1 := norm_ringOfIntegers_le τ b
  have H (η : E →+* ℂ_[p]) (hη : placeOfEmb η = w) :
      ‖η (b : E) ^ q - η (b : E)‖ = (p : ℝ) ^ (-(1 / (w.asIdeal.ramificationIdx ℤ : ℝ))) := by
    have h := norm_of_mem_notMem_sq η (b ^ q - b) (hη ▸ hb) (hη ▸ hb₂)
    simpa [hη] using h
  have hav := H σ rfl
  have hd : ‖a ^ q - a‖ < 1 := by
    simpa [a, q, map_sub, map_pow] using (mem_placeOfEmb σ _).mp hb
  have hd0 : 0 < ‖a ^ q - a‖ := by rw [show a = σ (b : E) from rfl, hav]; exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _
  have haN : ‖a ^ n‖ = 1 := by rw [norm_pow, ha, one_pow]
  by_cases hτ : placeOfEmb τ = w
  · have hcv := H τ hτ
    have hf := norm_frob_sub_lt (p := p) (n := n) (dvd_pow_self p (Nat.succ_ne_zero k))
      (x := a ^ q) (y := a) (by rw [norm_pow, ha, one_pow]) ha.le hd0 hd
    have hf' : ‖(a ^ n) ^ q - a ^ n‖ < ‖c ^ q - c‖ := by
      simpa only [pow_right_comm a n q, hcv, ← hav, a, c] using hf
    have hbig : ‖(a^n)^q - a^n - (c^q-c)‖ = ‖c^q-c‖ := by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa only [norm_neg] using hf'.ne), norm_neg, max_eq_right hf'.le]
    refine ⟨?_,fun h ↦ (h hτ).elim⟩
    change _ ≤ ‖a ^ n - c‖
    rw [← hcv, ← hbig]
    rw [show (a ^ n) ^ q - a ^ n - (c ^ q - c) = ((a ^ n) ^ q - c ^ q) + -(a ^ n - c) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_pow_gap_le q haN.le hc) (by rw [norm_neg]))
  · have hsmall : ‖c‖ < 1 := (mem_placeOfEmb τ b).mp (hother _ ((mem_finPlacesAbove_iff hp.out).mpr (natCast_mem_placeOfEmb τ)) hτ)
    have hh : ‖a ^ n - c‖ = 1 := by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa only [norm_neg, haN] using hsmall.ne'), norm_neg, haN, max_eq_left hsmall.le]
    exact ⟨hh.symm ▸ (hav ▸ hd.le), fun _ ↦ hh⟩

/-- A single CM integer detects equality of the two residue readings on the
whole order. Hence nonmatching rows contribute unit factors to the determinant. -/
theorem exists_cmInteger_frobeniusRows {E : Type} [Field E] [NumberField E] {p : ℕ}
    [hp : Fact p.Prime] (σ : E →+* ℂ_[p]) :
    let w := placeOfEmb σ
    ∃ b : 𝓞 E, ∀ (τ : E →+* ℂ_[p]) (k : ℕ),
      (if ∀ x : 𝓞 E, ‖σ (x : E) ^ (p ^ (k+1)) - τ (x : E)‖ < 1
       then (p : ℝ) ^ (-(1 / (w.asIdeal.ramificationIdx ℤ : ℝ))) else 1) ≤
        ‖σ (b : E) ^ (p ^ (k+1)) - τ (b : E)‖ := by
  classical
  intro w
  obtain ⟨b,hgen,hb⟩ := exists_cmInteger_frobeniusGap σ
  refine ⟨b,fun τ k ↦ ?_⟩
  split_ifs with hrow
  · exact (hb τ k).1
  by_contra! hclose
  have hw : placeOfEmb τ = w := by
    by_contra h
    exact hclose.ne ((hb τ k).2 h)
  let inc (η : E →+* ℂ_[p]) : 𝓞 E →+* valRingCp p :=
    (η.comp (algebraMap (𝓞 E) E)).codRestrict _ (fun x ↦ norm_ringOfIntegers_le η x)
  let red (η : E →+* ℂ_[p]) := (IsLocalRing.residue (valRingCp p)).comp (inc η)
  let f := (iterateFrobenius _ p (k+1)).comp (red σ)
  let g := red τ
  have heq (x : 𝓞 E) : f x = g x ↔ ‖σ (x : E) ^ (p ^ (k+1)) - τ (x : E)‖ < 1 := by
    change (IsLocalRing.residue _ (inc σ x)) ^ (p ^ (k+1)) = IsLocalRing.residue _ (inc τ x) ↔ _
    rw [← map_pow]
    exact residue_eq_iff_valuation_sub_lt_one
  have hk (η : E →+* ℂ_[p]) (x : 𝓞 E) (hx : x ∈ (placeOfEmb η).asIdeal) : red η x = 0 := by
    change IsLocalRing.residue _ (inc η x) = 0
    rw [← map_zero (IsLocalRing.residue _)]
    apply residue_eq_iff_valuation_sub_lt_one.mpr
    change ‖η (x : E) - 0‖ < 1
    simpa only [sub_zero] using (mem_placeOfEmb η x).mp hx
  have hk' (x : 𝓞 E) (hx : x ∈ w.asIdeal) : f x = 0 ∧ g x = 0 := by
    exact ⟨by change iterateFrobenius _ p (k+1) (red σ x) = 0; rw [hk σ x hx, map_zero],
      hk τ x (hw ▸ hx)⟩
  apply hrow
  intro x
  apply (heq x).mp
  by_cases hx : x ∈ w.asIdeal
  · exact (hk' x hx).1.trans (hk' x hx).2.symm
  obtain ⟨n,hn⟩ := hgen x hx
  obtain ⟨hf,hg⟩ := hk' _ hn
  rw [map_sub, map_pow, sub_eq_zero] at hf hg
  rw [hf,hg,(heq b).mpr hclose]

/-- A product over the actual tangent CM type loses at most the proportion
of a single inertia row that lies in the type. Every other factor is a unit. -/
theorem Parameters.exists_markedProduct_frobeniusGap {K : Type} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (P : Parameters K) (s p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (i : P.Φ s) :
    let η (j : P.Φ s) := ιₚ.comp (PlaceEmbedding.Φ j)
    let w := placeOfEmb (η i)
    ∃ b : 𝓞 (P.E s), ∀ k : ℕ,
      let n := p ^ (k+1)
      let row := univ.filter (fun j : P.Φ s ↦ ∀ x : 𝓞 (P.E s), ‖η i (x : P.E s) ^ n - η j (x : P.E s)‖ < 1)
      (p : ℝ) ^ (-((row.card : ℝ) / w.asIdeal.ramificationIdx ℤ)) ≤
        ‖∏ j : P.Φ s, (η i (b : P.E s) ^ n - η j (b : P.E s))‖ := by
  classical
  intro η w
  obtain ⟨b,hb⟩ := exists_cmInteger_frobeniusRows (η i)
  refine ⟨b,fun k ↦ ?_⟩
  intro n row
  rw [norm_prod]
  have h := prod_le_prod₀ (s := (univ : Finset (P.Φ s)))
    (f := fun j ↦ if j ∈ row then (p : ℝ) ^ (-(1 / (w.asIdeal.ramificationIdx ℤ : ℝ))) else 1)
    (g := fun j ↦ ‖η i (b : P.E s) ^ n - η j (b : P.E s)‖)
    (fun j _ ↦ by split_ifs <;> positivity) (fun j _ ↦ by simpa [row, n] using hb (η j) k)
  rw [← prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const] at h
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (p : ℝ))] at h
  convert h using 2
  ring

section FrobCosetPeriod

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p : ℕ} [hp : Fact p.Prime]

/-- Every element of `frobCoset e n` lies in the decomposition subgroup `decompSubgroup e`. -/
lemma mem_decompSubgroup_of_mem_frobCoset {e : L →ₐ[ℚ] PadicAlgCl p} {n : ℕ} {g : Gal(L / ℚ)}
    (hg : g ∈ frobCoset e n) : g ∈ decompSubgroup e := by
  have hI : g * (frobAtEmb e ^ n)⁻¹ ∈ decompSubgroup e :=
    inertiaSubgroup_le_decompSubgroup e ((mem_frobCoset_iff_mul_inv_mem_inertia e n g).1 hg)
  have hF : frobAtEmb e ∈ decompSubgroup e := by
    intro x
    have hspec := frobAtEmb_spec e x
    have hpow : ‖e (x : L) ^ p‖ < 1 ↔ ‖e (x : L)‖ < 1 := by
      rw [norm_pow]
      constructor
      · intro hlt
        by_contra hge
        push Not at hge
        exact (not_lt_of_ge (one_le_pow₀ hge)) hlt
      · intro hlt
        exact pow_lt_one₀ (norm_nonneg _) hlt hp.out.ne_zero
    rw [← hpow]
    constructor
    · intro hlt
      have hsplit : e (x : L) ^ p = e ((frobAtEmb e) (x : L)) + -(e ((frobAtEmb e) (x : L)) - e (x : L) ^ p) := by ring
      rw [hsplit]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt (by rwa [norm_neg]))
    · intro hlt
      have hsplit : e ((frobAtEmb e) (x : L)) = (e ((frobAtEmb e) (x : L)) - e (x : L) ^ p) + e (x : L) ^ p := by ring
      rw [hsplit]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hspec hlt)
  have hmul : (g * (frobAtEmb e ^ n)⁻¹) * frobAtEmb e ^ n ∈ decompSubgroup e :=
    (decompSubgroup e).mul_mem hI ((decompSubgroup e).pow_mem hF n)
  simpa only [inv_mul_cancel_right] using hmul

/-- In a Galois closure, the fibre above a marked embedding in a
Frobenius coset has size the relative inertia order. This formula also
applies when the field of the marking ramifies at the reading. -/
theorem card_frobCoset_embedding_fibre {E : Type} [Field E] [NumberField E]
    (e : L →ₐ[ℚ] PadicAlgCl p) (a : E →ₐ[ℚ] L) (n : ℕ)
    {b : E →ₐ[ℚ] L} (hb : b ∈ (frobCoset e n).image (fun g ↦ g.toAlgHom.comp a)) :
    ((frobCoset e n).filter (fun g ↦ g.toAlgHom.comp a = b)).card *
      (placeOfEmb (e.comp a).toRingHom).asIdeal.ramificationIdx ℤ = (frobCoset e n).card := by
  classical
  obtain ⟨g₀,h₀,rfl⟩ := mem_image.mp hb
  let b := g₀.toAlgHom.comp a
  let H : Subgroup Gal(L / ℚ) :=
    { carrier := {g | ∀ x : E, g (b x) = b x}
      one_mem' := fun _ ↦ rfl
      mul_mem' := fun {g h} hg hh x ↦ by change g (h (b x)) = b x; rw [hh, hg]
      inv_mem' := fun {g} hg x ↦ by
        change g.symm (b x) = b x
        exact g.injective (by rw [AlgEquiv.apply_symm_apply, hg]) }
  have hplace : placeOfEmb (e.comp b).toRingHom = placeOfEmb (e.comp a).toRingHom := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext x
    rw [mem_placeOfEmb,mem_placeOfEmb]
    exact mem_decompSubgroup_of_mem_frobCoset h₀ ⟨a (x : E), x.prop.map a.toRingHom.toIntAlgHom⟩
  let J := inertiaSubgroup e ⊓ H
  have himage : (frobCoset e n).filter (fun g ↦ g.toAlgHom.comp a = b) =
      (univ : Finset J).image (fun h ↦ h.val * g₀) := by
    ext g
    simp only [mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨hg,hgb⟩
      have hI : g * g₀⁻¹ ∈ inertiaSubgroup e := by
        have hg' := (mem_frobCoset_iff_mul_inv_mem_inertia e n g).mp hg
        have h₀' := (mem_frobCoset_iff_mul_inv_mem_inertia e n g₀).mp h₀
        convert (inertiaSubgroup e).mul_mem hg' ((inertiaSubgroup e).inv_mem h₀') using 1
        group
      have hH : g * g₀⁻¹ ∈ H := by
        intro x
        change g (g₀.symm (g₀ (a x))) = b x
        rw [AlgEquiv.symm_apply_apply]
        exact AlgHom.congr_fun hgb x
      exact ⟨⟨g * g₀⁻¹,hI,hH⟩,inv_mul_cancel_right _ _⟩
    · rintro ⟨h,rfl⟩
      constructor
      · rw [mem_frobCoset_iff_mul_inv_mem_inertia,mul_assoc]
        exact (inertiaSubgroup e).mul_mem h.2.1 ((mem_frobCoset_iff_mul_inv_mem_inertia e n g₀).mp h₀)
      · ext x
        exact h.2.2 x
  have hcard := (frobCoset_inter_fixing_card e b 0).2.2
  change Fintype.card J * (placeOfEmb (e.comp b).toRingHom).asIdeal.ramificationIdx ℤ =
    Fintype.card (inertiaSubgroup e) at hcard
  rw [hplace] at hcard
  change ((frobCoset e n).filter (fun g ↦ g.toAlgHom.comp a = b)).card * _ = _
  rw [himage, card_image_of_injective _ (fun x y h ↦ Subtype.ext (mul_right_cancel h)),
    card_univ, card_frobCoset]
  exact hcard

/-- One Frobenius residue class contains exactly e distinct embeddings of
the stage field. Only the inertia of the Galois closure fixing that field
is divided out, including at primes of its cyclotomic level. -/
theorem card_frobCoset_embedding_image {E : Type} [Field E] [NumberField E]
    (e : L →ₐ[ℚ] PadicAlgCl p) (a : E →ₐ[ℚ] L) (n : ℕ) :
    ((frobCoset e n).image (fun g ↦ g.toAlgHom.comp a)).card =
      (placeOfEmb (e.comp a).toRingHom).asIdeal.ramificationIdx ℤ := by
  classical
  let S := frobCoset e n
  let r (g : Gal(L / ℚ)) := g.toAlgHom.comp a
  let q := placeOfEmb (e.comp a).toRingHom
  have h : S.card * q.asIdeal.ramificationIdx ℤ = (S.image r).card * S.card := by
    calc
      _ = (∑ b ∈ S.image r, (S.filter (fun g ↦ r g = b)).card) * q.asIdeal.ramificationIdx ℤ := by
        rw [← card_eq_sum_card_image]
      _ = ∑ b ∈ S.image r, S.card := by
        rw [sum_mul]
        exact sum_congr rfl fun b hb ↦ card_frobCoset_embedding_fibre e a n hb
      _ = _ := by simp
  rw [mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_right (card_frobCoset_pos e n) h.symm

/-- The congruence describing a residue embedding after n Frobenius steps,
tested on the full ring of integers, in one fixed algebraic closure. -/
def IsFrobeniusResidueReading {E : Type} [Field E] [NumberField E]
    (σ τ : E →ₐ[ℚ] PadicAlgCl p) (n : ℕ) : Prop :=
  ∀ x : 𝓞 E, ‖τ (x : E) - σ (x : E) ^ (p ^ n)‖ < 1

omit [IsGalois ℚ L] in
private theorem residueReading_of_mem_frobCoset {E : Type} [Field E] [NumberField E]
    (e : L →ₐ[ℚ] PadicAlgCl p) (a : E →ₐ[ℚ] L) {g : Gal(L / ℚ)} {n : ℕ}
    (hg : g ∈ frobCoset e n) :
    IsFrobeniusResidueReading (e.comp a) (e.comp (g.toAlgHom.comp a)) n := by
  intro x
  have h := mem_frobCoset.mp hg ⟨a (x : E), x.prop.map a.toRingHom.toIntAlgHom⟩
  change ‖e (g (a (x : E)) - a (x : E) ^ (p ^ n))‖ < 1 at h
  rwa [map_sub,map_pow] at h

private theorem IsFrobeniusResidueReading.place_eq {E : Type} [Field E] [NumberField E]
    {σ τ : E →ₐ[ℚ] PadicAlgCl p} {n : ℕ} (h : IsFrobeniusResidueReading σ τ n) :
    placeOfEmb τ.toRingHom = placeOfEmb σ.toRingHom := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [mem_placeOfEmb,mem_placeOfEmb]
  have hpow : ‖σ (x : E) ^ (p ^ n)‖ < 1 ↔ ‖σ (x : E)‖ < 1 := by
    rw [norm_pow]
    exact ⟨fun hc ↦ by contrapose! hc; exact one_le_pow₀ hc,
      fun hc ↦ pow_lt_one₀ (norm_nonneg _) hc (pow_ne_zero n hp.out.ne_zero)⟩
  change ‖τ (x : E)‖ < 1 ↔ ‖σ (x : E)‖ < 1
  rw [← hpow]
  constructor
  · intro ht
    have heq : σ (x : E) ^ (p ^ n) = τ (x : E) - (τ (x : E) - σ (x : E) ^ (p ^ n)) := by ring
    rw [heq]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ht (by simpa only [norm_neg] using h x))
  · intro hs
    rw [← sub_add_cancel (τ (x : E)) (σ (x : E) ^ (p ^ n))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h x) hs)

/-- Within a full period of the residue field, different powers of
Frobenius give disjoint rows, even if the characteristic divides e. -/
private theorem IsFrobeniusResidueReading.shift_ne {E : Type} [Field E] [NumberField E]
    {σ τ : E →ₐ[ℚ] PadicAlgCl p} (n : ℕ) {d : ℕ} (hd : 0 < d)
    (hf : d < (placeOfEmb σ.toRingHom).asIdeal.inertiaDeg ℤ)
    (h₀ : IsFrobeniusResidueReading σ τ n) (h₁ : IsFrobeniusResidueReading σ τ (n+d)) : False := by
  classical
  let w := placeOfEmb σ.toRingHom
  let κ := 𝓞 E ⧸ w.asIdeal
  let red := Ideal.Quotient.mk w.asIdeal
  let : w.asIdeal.IsMaximal := w.isMaximal
  let : Field κ := Ideal.Quotient.field _
  let : Fintype κ := Fintype.ofFinite _
  have hpw := natCast_mem_placeOfEmb σ.toRingHom
  let : CharP κ p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    change red (p : 𝓞 E) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpw)
  have hfix (y : κ) : y ^ (p ^ d) = y := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    apply iterateFrobenius_inj κ p n
    change (red x ^ (p ^ d)) ^ (p ^ n) = red x ^ (p ^ n)
    rw [← pow_mul, ← pow_add, Nat.add_comm d n, ← map_pow, ← map_pow]
    apply Ideal.Quotient.eq.mpr
    apply (mem_placeOfEmb σ.toRingHom _).mpr
    simp only [map_sub,map_pow]
    change ‖σ (x : E) ^ (p ^ (n+d)) - σ (x : E) ^ (p ^ n)‖ < 1
    have h := (IsUltrametricDist.norm_add_le_max
      (τ (x : E) - σ (x : E) ^ (p ^ n)) (-(τ (x : E) - σ (x : E) ^ (p ^ (n+d))))).trans_lt
        (max_lt (h₀ x) (by simpa only [norm_neg] using h₁ x))
    convert h using 2
    ring
  have hcard : Fintype.card κ = p ^ w.asIdeal.inertiaDeg ℤ := by
    rw [← w.q_eq_pow_inertiaDeg hpw, FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  let : Algebra (ZMod p) κ := ZMod.algebra κ p
  have hrank : Module.finrank (ZMod p) κ = w.asIdeal.inertiaDeg ℤ := by
    apply Nat.pow_right_injective hp.out.one_lt
    simpa only [Module.card_eq_pow_finrank (K := ZMod p) (V := κ), ZMod.card] using hcard
  have hid : FiniteField.frobeniusAlgHom (ZMod p) κ ^ d = 1 := by
    apply DFunLike.ext
    intro y
    simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom,pow_iterate,AlgHom.one_apply,ZMod.card] using hfix y
  have hdiv := orderOf_dvd_of_pow_eq_one hid
  rw [FiniteField.orderOf_frobeniusAlgHom, hrank] at hdiv
  exact (Nat.not_le_of_lt hf) (Nat.le_of_dvd hd hdiv)

/-- Over one residue period the restricted Frobenius cosets partition all
embeddings inducing the chosen prime, from any initial Frobenius power. -/
theorem frobCoset_image_period_partition {E : Type} [Field E] [NumberField E]
    (e : L →ₐ[ℚ] PadicAlgCl p) (a : E →ₐ[ℚ] L) (n : ℕ) :
    let q := placeOfEmb (e.comp a).toRingHom
    let f := q.asIdeal.inertiaDeg ℤ
    let rows := fun j : ℕ ↦ (frobCoset e (n+j)).image (fun g ↦ e.comp (g.toAlgHom.comp a))
    ((range f : Finset ℕ) : Set ℕ).PairwiseDisjoint rows ∧
      (range f).biUnion rows = univ.filter (fun τ : E →ₐ[ℚ] PadicAlgCl p ↦ placeOfEmb τ.toRingHom = q) := by
  classical
  let σ := e.comp a
  let q := placeOfEmb σ.toRingHom
  let f := q.asIdeal.inertiaDeg ℤ
  let R (j : ℕ) := (frobCoset e (n+j)).image (fun g ↦ e.comp (g.toAlgHom.comp a))
  have hrow {j : ℕ} {τ} (ht : τ ∈ R j) : IsFrobeniusResidueReading σ τ (n+j) := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
    exact residueReading_of_mem_frobCoset e a hg
  have hcard (j : ℕ) : (R j).card = q.asIdeal.ramificationIdx ℤ := by
    let r (b : E →ₐ[ℚ] L) := e.comp b
    have hinj : Function.Injective r := fun b c h ↦ AlgHom.ext fun x ↦ e.injective (AlgHom.congr_fun h x)
    change ((frobCoset e (n+j)).image (r ∘ (fun g ↦ g.toAlgHom.comp a))).card = _
    rw [← image_image,card_image_of_injective _ hinj]
    exact card_frobCoset_embedding_image e a _
  have hdiff {j k : ℕ} (hj : j < k) (hk : k < f) {τ} (h₁ : IsFrobeniusResidueReading σ τ (n+j))
      (h₂ : IsFrobeniusResidueReading σ τ (n+k)) : False :=
    h₁.shift_ne (n+j) (d := k-j) (by omega) (show k-j < f by omega)
      (by simpa only [show n+j+(k-j) = n+k by omega] using h₂)
  have hdisj : ((range f : Finset ℕ) : Set ℕ).PairwiseDisjoint R := by
    intro j hj k hk hjk
    apply Finset.disjoint_left.mpr
    intro τ h₁ h₂
    rcases lt_or_gt_of_ne hjk with hlt|hgt
    · exact hdiff hlt (mem_range.mp hk) (hrow h₁) (hrow h₂)
    · exact hdiff hgt (mem_range.mp hj) (hrow h₂) (hrow h₁)
  let T := univ.filter (fun τ : E →ₐ[ℚ] PadicAlgCl p ↦ placeOfEmb τ.toRingHom = q)
  have hcover : (range f).biUnion R = T := by
    apply eq_of_subset_of_card_le
    · intro τ h
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      exact mem_filter.mpr ⟨mem_univ _,(hrow hj).place_eq⟩
    · have hT : T.card = q.localDeg := card_filter_placeOfEmb_eq_localDeg E
        ((mem_finPlacesAbove_iff hp.out).mpr (natCast_mem_placeOfEmb σ.toRingHom))
      rw [hT,card_biUnion hdisj]
      simp [hcard,FinPlace.localDeg,f,mul_comm]
  exact ⟨hdisj, hcover⟩

/-- The p-adic embeddings inducing a fixed residue embedding are exactly
the restrictions of the specified Frobenius coset. A potentially ramified
non-Galois intermediate field is allowed. -/
theorem frobCoset_image_eq_residueReadings {E : Type} [Field E] [NumberField E]
    (e : L →ₐ[ℚ] PadicAlgCl p) (a : E →ₐ[ℚ] L) (n : ℕ) :
    (frobCoset e n).image (fun g ↦ e.comp (g.toAlgHom.comp a)) =
      univ.filter (fun τ ↦ IsFrobeniusResidueReading (e.comp a) τ n) := by
  classical
  let σ := e.comp a
  let R (j : ℕ) := (frobCoset e (n+j)).image (fun g ↦ e.comp (g.toAlgHom.comp a))
  have hrow {j : ℕ} {τ} (ht : τ ∈ R j) : IsFrobeniusResidueReading σ τ (n+j) := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
    exact residueReading_of_mem_frobCoset e a hg
  obtain ⟨_, hcover⟩ := frobCoset_image_period_partition e a n
  ext τ
  constructor
  · intro h
    exact mem_filter.mpr ⟨mem_univ _, by simpa [R] using hrow (j := 0) (by simpa [R] using h)⟩
  · intro h
    have ht := (mem_filter.mp h).2
    obtain ⟨j, hj, hR⟩ := mem_biUnion.mp (hcover.symm ▸ mem_filter.mpr ⟨mem_univ τ, ht.place_eq⟩)
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simpa [R] using hR
    · exact (ht.shift_ne n hpos (mem_range.mp hj) (hrow hR)).elim

/-- The normalized count of a predicate on stage embeddings is its
Frobenius-coset average. Both denominators belong to the actual reading. -/
theorem frobCoset_marked_proportion {E : Type} [Field E] [NumberField E]
    (e : L →ₐ[ℚ] PadicAlgCl p) (a : E →ₐ[ℚ] L) (n : ℕ) (P : (E →ₐ[ℚ] L) → Prop) :
    let S := frobCoset e n
    let r (g : Gal(L / ℚ)) := g.toAlgHom.comp a
    ((((S.image r).filter P).card : ℝ) / (placeOfEmb (e.comp a).toRingHom).asIdeal.ramificationIdx ℤ) =
      ((S.filter (fun g ↦ P (r g))).card : ℝ) / S.card := by
  classical
  intro S r
  let q := placeOfEmb (e.comp a).toRingHom
  let T := S.filter fun g ↦ P (r g)
  let B := (S.image r).filter P
  have hmap : (T : Set _).MapsTo r B := fun g hg ↦
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hg).1,(mem_filter.mp hg).2⟩
  have hcard : T.card * q.asIdeal.ramificationIdx ℤ = B.card * S.card := by
    calc
      _ = (∑ b ∈ B, (T.filter (fun g ↦ r g = b)).card) * q.asIdeal.ramificationIdx ℤ := by
        rw [← card_eq_sum_card_fiberwise hmap]
      _ = ∑ _b ∈ B, S.card := by
        rw [sum_mul]
        refine sum_congr rfl fun b hb ↦ ?_
        have hfib : T.filter (fun g ↦ r g = b) = S.filter (fun g ↦ r g = b) := by
          ext g
          simp only [T,mem_filter]
          exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2 ▸ (mem_filter.mp hb).2⟩,h.2⟩⟩
        rw [hfib]
        exact card_frobCoset_embedding_fibre e a n (mem_filter.mp hb).1
      _ = _ := by simp
  apply (div_eq_div_iff (by exact_mod_cast q.asIdeal.ramificationIdx_pos ℤ |>.ne')
    (by exact_mod_cast (card_frobCoset_pos e n).ne')).mpr
  exact_mod_cast hcard.symm

/-- Averaging a mark over the Frobenius coset is intrinsic to its
residue reading on the intermediate field. -/
theorem residueReading_marked_proportion {E : Type} [Field E] [NumberField E]
    (e : L →ₐ[ℚ] PadicAlgCl p) (a : E →ₐ[ℚ] L) (n : ℕ)
    (Q : (E →ₐ[ℚ] PadicAlgCl p) → Prop) :
    let σ := e.comp a
    let R := univ.filter (fun τ ↦ IsFrobeniusResidueReading σ τ n)
    (((R.filter Q).card : ℝ) / (placeOfEmb σ.toRingHom).asIdeal.ramificationIdx ℤ) =
      (((frobCoset e n).filter (fun g ↦ Q (e.comp (g.toAlgHom.comp a)))).card : ℝ) / (frobCoset e n).card := by
  classical
  intro σ R
  let m (b : E →ₐ[ℚ] L) := e.comp b
  have hm : Function.Injective m := fun b c h ↦ AlgHom.ext fun x ↦ e.injective (AlgHom.congr_fun h x)
  have hR : R = ((frobCoset e n).image (fun g ↦ g.toAlgHom.comp a)).image m := by
    rw [image_image]
    exact (frobCoset_image_eq_residueReadings e a n).symm
  have hfilter : R.filter Q =
      (((frobCoset e n).image (fun g ↦ g.toAlgHom.comp a)).filter (fun b ↦ Q (m b))).image m := by
    rw [hR]
    ext t
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,hq⟩
      exact ⟨b,⟨hb,hq⟩,rfl⟩
    · rintro ⟨b,⟨hb,hq⟩,rfl⟩
      exact ⟨⟨b,hb,rfl⟩,hq⟩
  rw [hfilter,card_image_of_injective _ hm]
  exact frobCoset_marked_proportion e a n (fun b ↦ Q (m b))

/-- Passing to a stage with a pulled-back marking preserves the
ramification-normalized occupation of each residue row. -/
theorem residueReading_tower_proportion {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    (e : L →ₐ[ℚ] PadicAlgCl p) (a : E →ₐ[ℚ] L) (u : F →ₐ[ℚ] E) (n : ℕ)
    (Q : (F →ₐ[ℚ] PadicAlgCl p) → Prop) :
    let σ := e.comp a
    let ρ := σ.comp u
    ((((univ.filter (fun τ ↦ IsFrobeniusResidueReading σ τ n)).filter (fun τ ↦ Q (τ.comp u))).card : ℝ) /
        (placeOfEmb σ.toRingHom).asIdeal.ramificationIdx ℤ) =
      ((((univ.filter (fun τ ↦ IsFrobeniusResidueReading ρ τ n)).filter Q).card : ℝ) /
        (placeOfEmb ρ.toRingHom).asIdeal.ramificationIdx ℤ) := by
  exact (residueReading_marked_proportion e a n (fun τ ↦ Q (τ.comp u))).trans
    (residueReading_marked_proportion e (a.comp u) n Q).symm

private lemma norm_sub_pow_prime_pow_lt_one {a b : PadicAlgCl p}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ < 1) (n : ℕ) :
    ‖a ^ (p ^ n) - b ^ (p ^ n)‖ < 1 := by
  induction n with
  | zero => simpa using hab
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul]
    have ha' : ‖a ^ (p ^ n)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
    have hb' : ‖b ^ (p ^ n)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
    have hfac : (a ^ (p ^ n)) ^ p - (b ^ (p ^ n)) ^ p =
        (a ^ (p ^ n) - b ^ (p ^ n)) * ∑ i ∈ range p, (a ^ (p ^ n)) ^ i * (b ^ (p ^ n)) ^ (p - 1 - i) := by
      have h := geom_sum₂_mul (a ^ (p ^ n)) (b ^ (p ^ n)) p
      rw [mul_comm] at h
      exact h.symm
    rw [hfac, norm_mul]
    have hsum_le : ‖∑ i ∈ range p, (a ^ (p ^ n)) ^ i * (b ^ (p ^ n)) ^ (p - 1 - i)‖ ≤ 1 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha')
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb')
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_of_le_one_right (norm_nonneg _) hsum_le).trans_lt ih

omit [IsGalois ℚ L] in
/-- **Exact coset composition law for `frobCoset` at ANY prime `p` (including ramified primes!):**
for any `g₁ ∈ frobCoset e m`, `g ∈ frobCoset e (n + m) ↔ g * g₁⁻¹ ∈ frobCoset e n`. -/
theorem mem_frobCoset_add_iff_mul_inv {e : L →ₐ[ℚ] PadicAlgCl p} {m n : ℕ} {g₁ g : Gal(L / ℚ)}
    (hg₁ : g₁ ∈ frobCoset e m) :
    g ∈ frobCoset e (n + m) ↔ g * g₁⁻¹ ∈ frobCoset e n := by
  rw [mem_frobCoset, mem_frobCoset]
  constructor
  · intro hg y
    let x : 𝓞 L := ⟨g₁⁻¹ (y : L), y.prop.map g₁⁻¹.toRingHom.toIntAlgHom⟩
    have hgx : g₁ (x : L) = (y : L) := g₁.apply_symm_apply _
    have h1 : ‖e (g (x : L) - (x : L) ^ (p ^ (n + m)))‖ < 1 := hg x
    have h2 : ‖e ((y : L) - (x : L) ^ (p ^ m))‖ < 1 := by
      simpa [hgx] using (mem_frobCoset.1 hg₁) x
    have h3 : ‖e ((y : L) ^ (p ^ n) - (x : L) ^ (p ^ (n + m)))‖ < 1 := by
      have ha : ‖e (y : L)‖ ≤ 1 := norm_ringOfIntegers_le e.toRingHom y
      have hb : ‖e ((x : L) ^ (p ^ m))‖ ≤ 1 := by
        rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_ringOfIntegers_le e.toRingHom x)
      have hpow := norm_sub_pow_prime_pow_lt_one (p := p) ha hb (by simpa [map_sub] using h2) n
      rw [map_pow, ← pow_mul, ← pow_add, add_comm m n] at hpow
      simpa only [map_sub, map_pow] using hpow
    have hsplit : e ((g * g₁⁻¹) (y : L) - (y : L) ^ (p ^ n)) =
        e (g (x : L) - (x : L) ^ (p ^ (n + m))) + -(e ((y : L) ^ (p ^ n) - (x : L) ^ (p ^ (n + m)))) := by
      rw [← map_neg, ← map_add]; congr 1
      have hgx' : (g * g₁⁻¹) (y : L) = g (x : L) := rfl
      rw [hgx']; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 (by rwa [norm_neg]))
  · intro hg x
    let y : 𝓞 L := ⟨g₁ (x : L), x.prop.map g₁.toRingHom.toIntAlgHom⟩
    have h1 : ‖e ((g * g₁⁻¹) (y : L) - (y : L) ^ (p ^ n))‖ < 1 := hg y
    have hcancel : (g * g₁⁻¹) (y : L) = g (x : L) := by
      change g (g₁.symm (g₁ (x : L))) = g (x : L); rw [g₁.symm_apply_apply]
    have h2 : ‖e ((y : L) - (x : L) ^ (p ^ m))‖ < 1 := (mem_frobCoset.1 hg₁) x
    have h3 : ‖e ((y : L) ^ (p ^ n) - (x : L) ^ (p ^ (n + m)))‖ < 1 := by
      have ha : ‖e (y : L)‖ ≤ 1 := norm_ringOfIntegers_le e.toRingHom y
      have hb : ‖e ((x : L) ^ (p ^ m))‖ ≤ 1 := by
        rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_ringOfIntegers_le e.toRingHom x)
      have hpow := norm_sub_pow_prime_pow_lt_one (p := p) ha hb (by simpa [map_sub] using h2) n
      rw [map_pow, ← pow_mul, ← pow_add, add_comm m n] at hpow
      simpa only [map_sub, map_pow] using hpow
    have hsplit : e (g (x : L) - (x : L) ^ (p ^ (n + m))) =
        e ((g * g₁⁻¹) (y : L) - (y : L) ^ (p ^ n)) + e ((y : L) ^ (p ^ n) - (x : L) ^ (p ^ (n + m))) := by
      rw [← map_add]; congr 1; rw [hcancel]; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h3)

/-- **Decomposition-group coset partition:** every element `g ∈ decompSubgroup e` lies in
`frobCoset e n` for some positive integer `n` (`1 ≤ n ≤ (placeOfEmb e).asIdeal.inertiaDeg ℤ`). -/
theorem exists_pos_mem_frobCoset_of_mem_decompSubgroup {e : L →ₐ[ℚ] PadicAlgCl p}
    {g : Gal(L / ℚ)} (hg : g ∈ decompSubgroup e) :
    ∃ n : ℕ, 0 < n ∧ g ∈ frobCoset e n := by
  let w : FinPlace L := placeOfEmb e.toRingHom
  have hw_above : w ∈ finPlacesAbove L p :=
    (mem_finPlacesAbove_iff hp.out).2 (by rw [mem_placeOfEmb]; simp [norm_p_lt_one])
  set f : ℕ := w.asIdeal.inertiaDeg ℤ
  have hf_pos : 0 < f := w.asIdeal.inertiaDeg_pos ℤ
  set e_ram : ℕ := w.asIdeal.ramificationIdx ℤ
  -- Card of `decompSubgroup e` equals `w.localDeg = e_ram * f`.
  have hcard_D : Fintype.card (decompSubgroup e) = e_ram * f := by
    let fwd : Gal(L / ℚ) → (L →ₐ[ℚ] PadicAlgCl p) := fun σ ↦ e.comp σ.toAlgHom
    have hfwd_inj : Function.Injective fwd := fun σ₁ σ₂ h ↦
      AlgEquiv.ext fun x ↦ e.injective (AlgHom.congr_fun h x)
    have hcard_eq : Fintype.card Gal(L / ℚ) = Fintype.card (L →ₐ[ℚ] PadicAlgCl p) := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, AlgHom.card ℚ L (PadicAlgCl p)]
    have hfwd_bij : Function.Bijective fwd :=
      (Fintype.bijective_iff_injective_and_card fwd).2 ⟨hfwd_inj, hcard_eq⟩
    let eqv : decompSubgroup e ≃ { ψ : L →ₐ[ℚ] PadicAlgCl p // placeOfEmb ψ.toRingHom = w } :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨fwd σ, (mem_decompSubgroup_iff_placeOfEmb_eq e σ).1 hσ⟩
        invFun := fun ⟨ψ, hψ⟩ ↦
          let σ := (Equiv.ofBijective fwd hfwd_bij).symm ψ
          ⟨σ, (mem_decompSubgroup_iff_placeOfEmb_eq e σ).2 (by
            have h1 : fwd σ = ψ := (Equiv.ofBijective fwd hfwd_bij).apply_symm_apply ψ
            dsimp only [w] at hψ
            simpa only [fwd, h1] using hψ)⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext ((Equiv.ofBijective fwd hfwd_bij).symm_apply_apply σ)
        right_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext ((Equiv.ofBijective fwd hfwd_bij).apply_symm_apply ψ) }
    rw [Fintype.card_congr eqv, Fintype.card_subtype]
    exact card_filter_placeOfEmb_eq_localDeg L hw_above
  -- Card of `inertiaSubgroup e` equals `e_ram`.
  have hcard_I : Fintype.card (inertiaSubgroup e) = e_ram := by
    have hcard := (frobCoset_inter_fixing_card e (AlgHom.id ℚ L) 0).2.2
    let H_L : Subgroup Gal(L / ℚ) :=
      { carrier := {σ | ∀ x : L, σ (AlgHom.id ℚ L x) = AlgHom.id ℚ L x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} ha hb x ↦ by
          change a (b (AlgHom.id ℚ L x)) = AlgHom.id ℚ L x; rw [hb x, ha x]
        inv_mem' := fun {a} ha x ↦ by
          change a.symm (AlgHom.id ℚ L x) = AlgHom.id ℚ L x
          exact a.injective (by rw [AlgEquiv.apply_symm_apply, ha x]) }
    have hcard_bot : Fintype.card ↥(inertiaSubgroup e ⊓ H_L : Subgroup Gal(L / ℚ)) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨1, (inertiaSubgroup e ⊓ H_L).one_mem⟩, fun ⟨x, hx⟩ ↦
        Subtype.ext (AlgEquiv.ext fun z ↦ hx.2 z)⟩
    change Fintype.card ↥(inertiaSubgroup e ⊓ H_L : Subgroup Gal(L / ℚ)) *
        (placeOfEmb (e.comp (AlgHom.id ℚ L)).toRingHom).asIdeal.ramificationIdx ℤ =
      Fintype.card (inertiaSubgroup e) at hcard
    rw [hcard_bot, one_mul] at hcard
    exact hcard.symm
  -- The `f` cosets `frobCoset e (j + 1)` (`j ∈ range f`) are pairwise disjoint inside `decompSubgroup e`.
  have hdisj : Set.PairwiseDisjoint (Finset.range f : Set ℕ) (fun j ↦ frobCoset e (j + 1)) := by
    intro a ha b hb hab
    change Disjoint (frobCoset e (a + 1)) (frobCoset e (b + 1))
    rw [Finset.disjoint_left]
    intro σ hσa hσb
    have hdiff_mem : ∀ {i j : ℕ}, i < j → j < f → σ ∈ frobCoset e (i + 1) → σ ∈ frobCoset e (j + 1) → False := by
      intro i j hij hjf hsi hsj
      have h1 : (1 : Gal(L / ℚ)) ∈ frobCoset e (j - i) := by
        have hsj' : σ ∈ frobCoset e ((j - i) + (i + 1)) := by
          rwa [show (j - i) + (i + 1) = j + 1 by omega]
        simpa using (mem_frobCoset_add_iff_mul_inv hsi).1 hsj'
      have h_ne : ((frobCoset e (j - i)).filter fun τ ↦ ∀ x : L, τ (AlgHom.id ℚ L x) = AlgHom.id ℚ L x).Nonempty :=
        ⟨1, Finset.mem_filter.2 ⟨h1, fun _ ↦ rfl⟩⟩
      have hdvd : f ∣ (j - i) := (frobCoset_inter_fixing_card e (AlgHom.id ℚ L) (j - i)).1.1 h_ne
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hdiff_mem hlt (Finset.mem_range.1 hb) hσa hσb
    · exact hdiff_mem hgt (Finset.mem_range.1 ha) hσb hσa
  let U : Finset Gal(L / ℚ) := (Finset.range f).biUnion fun j ↦ frobCoset e (j + 1)
  let Dfin : Finset Gal(L / ℚ) := Finset.univ.filter (· ∈ decompSubgroup e)
  have hsub : U ⊆ Dfin := by
    intro σ hσ
    obtain ⟨j, _, hσj⟩ := Finset.mem_biUnion.1 hσ
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_decompSubgroup_of_mem_frobCoset hσj⟩
  have hcard_U : U.card = Dfin.card := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∑ j ∈ Finset.range f, (frobCoset e (j + 1)).card = f * e_ram := by
      simp only [card_frobCoset, hcard_I, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hsum, show Dfin.card = Fintype.card (decompSubgroup e) from (Fintype.card_subtype _).symm,
      hcard_D, mul_comm]
  have hU_eq : U = Dfin := Finset.eq_of_subset_of_card_le hsub hcard_U.ge
  have hg_in_U : g ∈ U := hU_eq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩
  obtain ⟨j, _, hgj⟩ := Finset.mem_biUnion.1 hg_in_U
  exact ⟨j + 1, Nat.succ_pos j, hgj⟩

end FrobCosetPeriod

namespace Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- At the actual level stage the fraction of a Frobenius residue row
occupied by the marked CM type is the complement of the bottom exit
fraction. The stage ramification index includes the cyclotomic step. -/
theorem markedResidueRow_div_ramificationIdx (P : Parameters k) (s p : ℕ)
    [hp : Fact p.Prime] [PadicPlace p] (i : P.Φ s) {n : ℕ} (hn : n ≠ 0) :
    let η (j : P.Φ s) := ιₚ.comp (PlaceEmbedding.Φ j)
    let q := placeOfEmb (η i)
    let R := univ.filter (fun j : P.Φ s ↦ ∀ x : 𝓞 (P.E s),
      ‖η i (x : P.E s) ^ (p ^ n) - η j (x : P.E s)‖ < 1)
    (R.card : ℝ) / q.asIdeal.ramificationIdx ℤ =
      1 - P.exitFractionAt p n (P.placeRow s i) (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) := by
  classical
  intro η q R
  let E := P.E s
  let L := galoisClosureC E
  let G := galoisClosureC P.F
  let e := padicEmbOfPlace L (p := p)
  let f := padicEmbOfPlace G (p := p)
  let a := toGaloisClosureC E (PlaceEmbedding.Φ i)
  let u := IsScalarTower.toAlgHom ℚ P.F E
  let b := toGaloisClosureC P.F ((PlaceEmbedding.Φ i).comp u.toRingHom)
  let m (j : P.Φ s) := ERH.toPadicEmb E p (PlaceEmbedding.Φ j)
  let Q (t : P.F →ₐ[ℚ] PadicAlgCl p) := ∃ z : ℂ, ιₚ z = algebraMap (PadicAlgCl p) ℂ_[p] (t P.rF) ∧ 0 < z.im
  have hres (i j : P.Φ s) : IsFrobeniusResidueReading (m i) (m j) n ↔
      ∀ x : 𝓞 E, ‖η i (x : E) ^ (p ^ n) - η j (x : E)‖ < 1 := by
    apply forall_congr'
    intro x
    rw [← norm_algebraMap' ℂ_[p], map_sub,map_pow]
    simp only [m,ERH.algebraMap_toPadicEmb,η,RingHom.comp_apply]
    rw [norm_sub_rev]
  have hQ (v : E →+* ℂ) : Q ((ERH.toPadicEmb E p v).comp u) ↔ 0 < (v (P.rE s)).im := by
    change (∃ z : ℂ, ιₚ z = algebraMap (PadicAlgCl p) ℂ_[p] (ERH.toPadicEmb E p v (P.rE s)) ∧ _) ↔ _
    rw [ERH.algebraMap_toPadicEmb]
    exact ⟨fun ⟨z,hz,hpos⟩ ↦ ιₚ.injective hz ▸ hpos, fun h ↦ ⟨_,rfl,h⟩⟩
  let B := (univ.filter (fun t ↦ IsFrobeniusResidueReading (m i) t n)).filter (fun t ↦ Q (t.comp u))
  have hcard : R.card = B.card := by
    apply Finset.card_bij (fun j _ ↦ m j)
    · intro j hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hres i j).mpr (mem_filter.mp hj).2⟩,
        (hQ _).mpr (P.phi_rE_im_pos s j)⟩
    · intro j _ l _ heq
      have hv := (ERH.toPadicEmb_bijective E p).1 heq
      exact (PlaceEmbedding.mk_Φ j).symm.trans ((congrArg InfinitePlace.mk hv).trans (PlaceEmbedding.mk_Φ l))
    · intro t ht
      obtain ⟨v,rfl⟩ := (ERH.toPadicEmb_bijective E p).2 t
      let j : P.Φ s := InfinitePlace.mk v
      have hpos := (hQ v).mp (mem_filter.mp ht).2
      have hv : PlaceEmbedding.Φ j = v := by
        rcases InfinitePlace.mk_eq_iff.mp (PlaceEmbedding.mk_Φ j) with h|h
        · exact h
        · have him := congrArg Complex.im (RingHom.congr_fun h (P.rE s))
          simp only [ComplexEmbedding.conjugate_coe_eq, Complex.conj_im] at him
          linarith [P.phi_rE_im_pos s j]
      have hm : m j = ERH.toPadicEmb E p v := congrArg (ERH.toPadicEmb E p) hv
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,(hres i j).mp (hm ▸ (mem_filter.mp (mem_filter.mp ht).1).2)⟩,hm⟩
  have hplace := ERH.placeOfEmb_toPadicEmb E p (PlaceEmbedding.Φ i)
  have hbase : (e.comp a).comp u = f.comp b := by
    ext x
    apply (algebraMap (PadicAlgCl p) ℂ_[p]).injective
    exact (algebraMap_padicEmbOfPlace L (a (u x))).trans (algebraMap_padicEmbOfPlace G (b x)).symm
  have hroot : b P.rF = P.rootNegDelta (P.placeRow s i) := by
    apply Subtype.ext
    exact P.phi_rE s i
  let C := frobCoset f n
  let y (g : Gal(G / ℚ)) : ℂ := g (P.rootNegDelta (P.placeRow s i))
  have hpos (g : Gal(G / ℚ)) : Q (f.comp (g.toAlgHom.comp b)) ↔ 0 < (y g).im := by
    change (∃ z : ℂ, ιₚ z = algebraMap (PadicAlgCl p) ℂ_[p] (f (g (b P.rF))) ∧ 0 < z.im) ↔ _
    rw [hroot,algebraMap_padicEmbOfPlace]
    change (∃ z : ℂ, ιₚ z = ιₚ (y g) ∧ 0 < z.im) ↔ _
    exact ⟨fun ⟨z,hz,h⟩ ↦ ιₚ.injective hz ▸ h, fun h ↦ ⟨_,rfl,h⟩⟩
  have hne (g : Gal(G / ℚ)) : (y g).im ≠ 0 := by
    rcases P.gal_rootNegDelta_eq_or_neg g (P.placeRow s i) with h|h
    · exact (by simpa only [y,h] using (P.rootNegDelta_im_pos (P.galActPlace g (P.placeRow s i))).ne')
    · simpa only [y,h,NegMemClass.coe_neg,Complex.neg_im,neg_ne_zero] using
        (P.rootNegDelta_im_pos (P.galActPlace g (P.placeRow s i))).ne'
  have hpart : (C.filter (fun g ↦ 0 < (y g).im)).card + (C.filter (fun g ↦ (y g).im < 0)).card = C.card := by
    have hsign (g) : (y g).im < 0 ↔ ¬ 0 < (y g).im := by
      rw [not_lt,le_iff_lt_or_eq,or_iff_left (hne g)]
    simp_rw [hsign]
    exact card_filter_add_card_filter_not ..
  have hstage := residueReading_tower_proportion e a u n Q
  dsimp only at hstage
  rw [hbase] at hstage
  have hbottom := residueReading_marked_proportion f b n Q
  change placeOfEmb (m i).toRingHom = q at hplace
  rw [hcard,← hplace]
  refine hstage.trans (hbottom.trans ?_)
  simp_rw [hpos]
  rw [← P.primeBelow_realPlaceGaloisClosureC_eq, P.exitFractionAt_eq_of_emb hn (P.placeRow s i) f]
  change _ / (C.card : ℝ) = 1 - ((C.filter (fun g ↦ (y g).im < 0)).card : ℝ) / C.card
  have hC : (C.card : ℝ) ≠ 0 := by exact_mod_cast (card_frobCoset_pos f n).ne'
  have hsum : ((C.filter (fun g ↦ 0 < (y g).im)).card : ℝ) + (C.filter (fun g ↦ (y g).im < 0)).card = C.card := by exact_mod_cast hpart
  field_simp
  linarith

/-- One integer in the actual CM order simultaneously gives the required
product bound at every positive Frobenius power of the marked axis. -/
theorem exists_markedProduct_exitFraction (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (i : P.Φ s) :
    let η (j : P.Φ s) := ιₚ.comp (PlaceEmbedding.Φ j)
    let w := primeBelow (realPlaceGaloisClosureC P.F) (p := p)
    ∃ b : 𝓞 (P.E s), ∀ k : ℕ,
      (p : ℝ) ^ (-(1 - P.exitFractionAt p (k+1) (P.placeRow s i) w)) ≤
        ‖∏ j : P.Φ s, (η i (b : P.E s) ^ (p ^ (k+1)) - η j (b : P.E s))‖ := by
  obtain ⟨b,hb⟩ := P.exists_markedProduct_frobeniusGap s p i
  exact ⟨b,fun k ↦ (P.markedResidueRow_div_ramificationIdx s p i (Nat.succ_ne_zero k)) ▸ hb k⟩

/-- Alias for the unified all-prime inertia-averaged partner gain `P.splitWildPartnerGain`. -/
abbrev splitWildExitGain (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) : ℚ :=
  P.splitWildPartnerGain s p τ

/-- **Exact real-series evaluation of `P.splitWildExitGain`:** holds at EVERY prime `p`
(including `p ∣ discr k`, `p = 2`, and `p = P.d`) and EVERY `[PadicPlace p]`. -/
theorem splitWildExitGain_eq_tsum (P : Parameters k) (s p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) :
    (P.splitWildExitGain s p τ : ℝ) =
      ∑' e : ℕ, if 0 < e then
        P.exitFractionAt p e (P.placeRow s τ) (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) /
          (p : ℝ) ^ e else 0 := by
  simpa only [P.frobPartnerWeight_eq_exitFractionAt] using P.splitWildPartnerGain_eq_tsum τ

/-- The exponent of the physical exit scale is the sum of the fractions
remaining in the CM type after the successive Frobenius powers. -/
theorem splitWildExitExponent_eq_tsum (P : Parameters k) (s p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (σ : P.Φ s) :
    let w := primeBelow (realPlaceGaloisClosureC P.F) (p := p)
    1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p σ : ℝ) =
      ∑' e : ℕ, if 0 < e then (1 - P.exitFractionAt p e (P.placeRow s σ) w) * (p : ℝ)⁻¹ ^ e else 0 := by
  intro w
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have h_geom : Summable fun n : ℕ ↦ (p : ℝ)⁻¹ ^ n :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have h_tsum_one : (∑' e : ℕ, if 0 < e then (p : ℝ)⁻¹ ^ e else 0) = 1 / ((p : ℝ) - 1) := by
    rw [← Nat.succ_injective.tsum_eq (fun n hn ↦ by cases n <;> simp_all)]
    have hshift : (∑' n : ℕ, if 0 < n + 1 then (p : ℝ)⁻¹ ^ (n + 1) else 0) =
        ∑' n : ℕ, (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ n :=
      tsum_congr fun n ↦ by simp [_root_.pow_succ']
    rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)]
    have hpm1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 hp1).ne'
    field_simp [hp0.ne', hpm1]
  rw [P.splitWildExitGain_eq_tsum s p σ, ← h_tsum_one]
  have hs1 : Summable fun e : ℕ ↦ if 0 < e then (p : ℝ)⁻¹ ^ e else 0 :=
    h_geom.of_nonneg_of_le (fun e ↦ by split_ifs <;> positivity) (fun e ↦ by split_ifs; exact le_rfl; positivity)
  have hs2 : Summable fun e : ℕ ↦ if 0 < e then P.exitFractionAt p e (P.placeRow s σ) w / (p : ℝ) ^ e else 0 :=
    h_geom.of_nonneg_of_le
      (fun e ↦ by split_ifs; exact div_nonneg (P.exitFractionAt_nonneg ..) (by positivity); exact le_rfl)
      (fun e ↦ by
        split_ifs
        · rw [inv_pow, div_eq_mul_inv]
          exact mul_le_of_le_one_left (by positivity) (P.exitFractionAt_le_one ..)
        · positivity)
  rw [← hs1.tsum_sub hs2]
  refine tsum_congr fun e ↦ ?_
  by_cases he : 0 < e
  · simp only [he, ↓reduceIte, inv_pow, div_eq_mul_inv]; ring
  · simp [he]

/-- **Universal positive lower bound on the complementary exit-fraction Cartier exponent:**
at EVERY prime `p` (including `p ∣ discr k` and `p = 2`) and EVERY `[PadicPlace p]`,
the identity `1 ∈ frobCoset φ h` fixes `P.rootNegDelta (P.placeRow s τ)` (which has `Im > 0`),
giving `1 / (|I| * (p ^ h - 1)) ≤ 1 / (p - 1) - P.splitWildExitGain s p τ`. -/
theorem inv_frobCoset_le_splitWildExitExponent (P : Parameters k) (s p : ℕ)
    [hp : Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
    let φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace (galoisClosureC P.F)
    1 / ((Fintype.card (inertiaSubgroup φ) : ℚ) * ((p : ℚ) ^ orderOf (frobAtEmb φ) - 1)) ≤
      1 / ((p : ℚ) - 1) - P.splitWildExitGain s p τ := by
  intro φ
  set h : ℕ := orderOf (frobAtEmb φ)
  set I : ℕ := Fintype.card (inertiaSubgroup φ)
  have hh : 0 < h := orderOf_pos _
  have hI_pos : (0 : ℚ) < (I : ℚ) := Nat.cast_pos.2 Fintype.card_pos
  have hp1 : (1 : ℚ) < p := mod_cast hp.out.one_lt
  have hph : (1 : ℚ) < (p : ℚ) ^ h := one_lt_pow₀ hp1 hh.ne'
  have hden_pos : (0 : ℚ) < (I : ℚ) * ((p : ℚ) ^ h - 1) := mul_pos hI_pos (sub_pos.2 hph)
  -- `1 / (p - 1) = (∑ j ∈ range h, p^(h - 1 - j) * I) / (I * (p^h - 1))`.
  have hgeom : (∑ j ∈ range h, (p : ℚ) ^ (h - 1 - j)) * ((p : ℚ) - 1) = (p : ℚ) ^ h - 1 := by
    have hrev : ∑ j ∈ range h, (p : ℚ) ^ (h - 1 - j) = ∑ j ∈ range h, (p : ℚ) ^ j :=
      Finset.sum_range_reflect (fun j ↦ (p : ℚ) ^ j) h
    rw [hrev, geom_sum_mul]
  have hone_div : 1 / ((p : ℚ) - 1) =
      (∑ j ∈ range h, (p : ℚ) ^ (h - 1 - j) * (I : ℚ)) / ((I : ℚ) * ((p : ℚ) ^ h - 1)) := by
    rw [← Finset.sum_mul, eq_div_iff hden_pos.ne', one_div]
    have hpm1 : (p : ℚ) - 1 ≠ 0 := (sub_pos.2 hp1).ne'
    have h1 : (p : ℚ) ^ h - 1 = (∑ j ∈ range h, (p : ℚ) ^ (h - 1 - j)) * ((p : ℚ) - 1) := hgeom.symm
    rw [h1]
    field_simp [hpm1]
  rw [hone_div, splitWildExitGain, splitWildPartnerGain]
  simp only [card_frobCoset]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hden_pos.le
  -- Every summand is `p^(h-1-j) * (I - count(j+1)) ≥ 0`, and at `j = h - 1` it is `≥ 1`.
  have hterm_nn (j : ℕ) :
      0 ≤ (p : ℚ) ^ (h - 1 - j) * (I : ℚ) -
        (p : ℚ) ^ (h - 1 - j) * (P.exitCosetCount p (j + 1) (P.placeRow s τ) : ℚ) := by
    rw [← mul_sub]
    refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
    have hle : P.exitCosetCount p (j + 1) (P.placeRow s τ) ≤ I := by
      dsimp only [exitCosetCount, I]
      rw [← card_frobCoset φ (j + 1)]
      exact Finset.card_filter_le _ _
    exact_mod_cast hle
  have hlast :
      1 ≤ (p : ℚ) ^ (h - 1 - (h - 1)) * (I : ℚ) -
        (p : ℚ) ^ (h - 1 - (h - 1)) * (P.exitCosetCount p ((h - 1) + 1) (P.placeRow s τ) : ℚ) := by
    rw [Nat.sub_self, pow_zero, one_mul, one_mul, Nat.sub_add_cancel hh]
    have h1_mem : (1 : Gal(galoisClosureC P.F / ℚ)) ∈ frobCoset φ h := by
      rw [mem_frobCoset_iff_mul_inv_mem_inertia, pow_orderOf_eq_one, inv_one, mul_one]
      exact (inertiaSubgroup φ).one_mem
    have h1_not : ¬(((1 : Gal(galoisClosureC P.F / ℚ)) (P.rootNegDelta (P.placeRow s τ)) : ℂ).im < 0) :=
      not_lt.2 (P.rootNegDelta_im_pos (P.placeRow s τ)).le
    have hlt : P.exitCosetCount p h (P.placeRow s τ) < I := by
      dsimp only [exitCosetCount, I]
      rw [← card_frobCoset φ h]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have h1_in : (1 : Gal(galoisClosureC P.F / ℚ)) ∈
          (frobCoset φ h).filter fun g ↦ ((g (P.rootNegDelta (P.placeRow s τ)) : ℂ).im < 0) :=
        heq.symm ▸ h1_mem
      exact h1_not (Finset.mem_filter.1 h1_in).2
    have hle1 : P.exitCosetCount p h (P.placeRow s τ) + 1 ≤ I := hlt
    have hq : (P.exitCosetCount p h (P.placeRow s τ) : ℚ) + 1 ≤ (I : ℚ) := by exact_mod_cast hle1
    linarith
  exact hlast.trans (Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_range.2 (by omega)))

/-- Existence of a `ℂ_[p]`-element realizing the exact complementary Cartier radius of
`P.splitWildExitGain s p τ` at every prime `p` and every `[PadicPlace p]`. -/
theorem exists_splitWildExitScale (P : Parameters k) (s p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) :
    ∃ t : ℂ_[p], ‖t‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - P.splitWildExitGain s p τ)) := by
  let r : ℚ := 1 / ((p : ℚ) - 1) - P.splitWildExitGain s p τ
  have hr : (r : ℝ) = 1 / ((p : ℝ) - 1) - P.splitWildExitGain s p τ := by simp [r]
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p]) ^ r.num) r.den_pos
  rw [← hr]
  refine ⟨t, (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp0 _) r.den_ne_zero).mp ?_⟩
  rw [← norm_pow, ht, norm_zpow, norm_p_eq_inv, inv_zpow, ← Real.rpow_mul_natCast hp0]
  have hnum : (-(r : ℝ)) * r.den = -(r.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp
  rw [hnum, Real.rpow_neg hp0, Real.rpow_intCast]

namespace ResiduePeriod

variable {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Number of marked embeddings in the specified residue Frobenius row. -/
def markedCount (i : P.Φ s) (n : ℕ) : ℕ :=
  let η (j : P.Φ s) := ιₚ (p := p) |>.comp (PlaceEmbedding.Φ j)
  let row := Finset.univ.filter (fun j : P.Φ s ↦ ∀ x : 𝓞 (P.E s),
    ‖η i (x : P.E s) ^ (p ^ n) - η j (x : P.E s)‖ < 1)
  row.card

/-- The marked part of the Frobenius residue row divided by the stage ramification index. -/
def occupancy (i : P.Φ s) (n : ℕ) : ℝ :=
  let w := placeOfEmb (ιₚ (p := p) |>.comp (PlaceEmbedding.Φ i))
  (markedCount (p := p) i n : ℝ) / w.asIdeal.ramificationIdx ℤ

/-- The radius exponent read directly from the positive Frobenius powers. -/
def exponent (i : P.Φ s) : ℝ :=
  ∑' n : ℕ, if 0 < n then occupancy (p := p) i n * (p : ℝ)⁻¹ ^ n else 0

theorem exponent_eq (i : P.Φ s) :
    exponent (p := p) i = 1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p i : ℝ) := by
  rw [P.splitWildExitExponent_eq_tsum]
  apply tsum_congr
  intro n
  by_cases hn : 0 < n
  · simp only [hn, ite_true]
    exact congrArg (· * (p : ℝ)⁻¹ ^ n) (P.markedResidueRow_div_ramificationIdx s p i hn.ne')
  · simp only [hn, ite_false]

/-- The finite sum uses the residue degree of the chosen prime of the stage field.
Each entry already includes that prime's ramification denominator. -/
def residuePeriodExponent (i : P.Φ s) : ℝ :=
  let w := placeOfEmb (ιₚ (p := p) |>.comp (PlaceEmbedding.Φ i))
  let f := w.asIdeal.inertiaDeg ℤ
  (∑ j ∈ Finset.range f, occupancy (p := p) i (j + 1) * (p : ℝ)⁻¹ ^ (j + 1)) /
    (1 - (p : ℝ)⁻¹ ^ f)

private theorem occupancy_add_residueDegree (i : P.Φ s) (n : ℕ) :
    let w := placeOfEmb (ιₚ (p := p) |>.comp (PlaceEmbedding.Φ i))
    occupancy (p := p) i (n + w.asIdeal.inertiaDeg ℤ) = occupancy (p := p) i n := by
  let η (j : P.Φ s) := ιₚ (p := p) |>.comp (PlaceEmbedding.Φ j)
  let w := placeOfEmb (η i)
  let f := w.asIdeal.inertiaDeg ℤ
  have hF := (w.inertiaDeg_dvd_iff_forall_pow_eq (natCast_mem_placeOfEmb (η i)) f).1 dvd_rfl
  have hrow (j : P.Φ s) (x : 𝓞 (P.E s)) :
      ‖η i (x : P.E s) ^ (p ^ (n + f)) - η j (x : P.E s)‖ < 1 ↔
      ‖η i (x : P.E s) ^ (p ^ n) - η j (x : P.E s)‖ < 1 := by
    let y := x ^ (p ^ n)
    have hmem : y ^ (p ^ f) - y ∈ w.asIdeal :=
      Ideal.Quotient.eq.mp (by simpa only [map_pow] using hF y)
    have hclose := (mem_placeOfEmb (η i) _).1 hmem
    have hdist : dist (η i (x : P.E s) ^ (p ^ (n + f))) (η i (x : P.E s) ^ (p ^ n)) < 1 := by
      simpa only [dist_eq_norm, y, map_sub, map_pow, Subalgebra.coe_sub,
        Subalgebra.coe_pow, pow_add, pow_mul] using hclose
    have hballs := IsUltrametricDist.ball_eq_of_mem (Metric.mem_ball.mpr hdist)
    simpa only [Metric.mem_ball, dist_comm (η j (x : P.E s)), dist_eq_norm] using
      (Set.ext_iff.mp hballs.symm (η j (x : P.E s)))
  exact congrArg (fun row : Finset (P.Φ s) ↦ (row.card : ℝ) / w.asIdeal.ramificationIdx ℤ)
    (Finset.filter_congr fun j _ ↦ forall_congr' (hrow j))

theorem occupancy_succ_le_one (i : P.Φ s) (j : ℕ) :
    occupancy (p := p) i (j + 1) ≤ 1 := by
  rw [show occupancy (p := p) i (j + 1) = _ from
    P.markedResidueRow_div_ramificationIdx s p i (Nat.succ_ne_zero j)]
  exact sub_le_self _ (P.exitFractionAt_nonneg ..)

/-- One residue Frobenius cycle gives the exact boundary exponent at every reading. -/
theorem exponent_eq_residuePeriod (i : P.Φ s) :
    exponent (p := p) i = residuePeriodExponent (p := p) i := by
  let w := placeOfEmb (ιₚ (p := p) |>.comp (PlaceEmbedding.Φ i))
  let f := w.asIdeal.inertiaDeg ℤ
  let t := (p : ℝ)⁻¹
  let a (j : ℕ) := occupancy (p := p) i (j + 1) * t ^ (j + 1)
  have ht : t < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have ht₀ : 0 ≤ t := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hs : Summable a :=
    ((summable_geometric_of_lt_one ht₀ ht).comp_injective Nat.succ_injective).of_nonneg_of_le
      (fun j ↦ mul_nonneg (by unfold occupancy; positivity) (pow_nonneg ht₀ _))
      (fun j ↦ mul_le_of_le_one_left (pow_nonneg ht₀ _) (occupancy_succ_le_one i j))
  have hshift : exponent (p := p) i = ∑' j, a j := by
    unfold exponent
    rw [← Nat.succ_injective.tsum_eq (fun n hn ↦ by cases n <;> simp_all)]
    simp [a, t]
  have htail : (∑' j, a (j + f)) = t ^ f * ∑' j, a j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp only [a]
    rw [show j + f + 1 = j + 1 + f by omega, occupancy_add_residueDegree i, pow_add]
    ring
  have split := hs.sum_add_tsum_nat_add f
  rw [htail] at split
  rw [hshift]
  apply (eq_div_iff (sub_pos.mpr (pow_lt_one₀ ht₀ ht (w.asIdeal.inertiaDeg_pos ℤ).ne')).ne').2
  change (∑' j, a j) * (1 - t ^ f) = ∑ j ∈ Finset.range f, a j
  linarith only [split]

/-- The power needed to express a boundary parameter using one residue cycle. -/
def radiusDenominator (i : P.Φ s) : ℕ :=
  let w := placeOfEmb (ιₚ (p := p) |>.comp (PlaceEmbedding.Φ i))
  w.asIdeal.ramificationIdx ℤ * (p ^ w.asIdeal.inertiaDeg ℤ - 1)

/-- Contributions of the marked residue rows, with the first positive Frobenius
power in the highest place and the last in the units place. -/
def radiusNumerator (i : P.Φ s) : ℕ :=
  let w := placeOfEmb (ιₚ (p := p) |>.comp (PlaceEmbedding.Φ i))
  let f := w.asIdeal.inertiaDeg ℤ
  ∑ j ∈ Finset.range f, markedCount (p := p) i (j + 1) * p ^ (f - 1 - j)

theorem radiusDenominator_pos (i : P.Φ s) : 0 < radiusDenominator (p := p) i := by
  let w := placeOfEmb (ιₚ (p := p) |>.comp (PlaceEmbedding.Φ i))
  exact Nat.mul_pos (w.asIdeal.ramificationIdx_pos ℤ)
    (Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (w.asIdeal.inertiaDeg_pos ℤ).ne'))

theorem exponent_eq_radiusQuotient (i : P.Φ s) :
    exponent (p := p) i = (radiusNumerator (p := p) i : ℝ) / radiusDenominator (p := p) i := by
  let w := placeOfEmb (ιₚ (p := p) |>.comp (PlaceEmbedding.Φ i))
  let f := w.asIdeal.inertiaDeg ℤ
  let e := w.asIdeal.ramificationIdx ℤ
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have he : 0 < (e : ℝ) := Nat.cast_pos.mpr (w.asIdeal.ramificationIdx_pos ℤ)
  have scale : (e : ℝ) * (p : ℝ) ^ f ≠ 0 := mul_ne_zero he.ne' (pow_ne_zero _ hp.ne')
  have hnum : (∑ j ∈ Finset.range f, occupancy (p := p) i (j + 1) * (p : ℝ)⁻¹ ^ (j + 1)) *
      ((e : ℝ) * (p : ℝ) ^ f) = (radiusNumerator (p := p) i : ℝ) := by
    simp only [radiusNumerator, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hjf := Finset.mem_range.mp hj
    change ((markedCount (p := p) i (j + 1) : ℝ) / e * (p : ℝ)⁻¹ ^ (j + 1)) *
      ((e : ℝ) * (p : ℝ) ^ f) = _
    rw [show (p : ℝ) ^ f = (p : ℝ) ^ (f - 1 - j) * (p : ℝ) ^ (j + 1) by
      rw [← pow_add]; congr 1; omega, inv_pow]
    field_simp [he.ne', hp.ne']
    ring
  have hden : (1 - (p : ℝ)⁻¹ ^ f) * ((e : ℝ) * (p : ℝ) ^ f) =
      (radiusDenominator (p := p) i : ℝ) := by
    have hp1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    change _ = ((e * (p ^ f - 1) : ℕ) : ℝ)
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one, inv_pow]
    field_simp [hp.ne']
  rw [exponent_eq_residuePeriod, ← hnum, ← hden, mul_div_mul_right _ _ scale]
  rfl

end ResiduePeriod

/-- Summing the occupied fractions in one positive residue period counts every
CM mark at the chosen prime once, with its ramification denominator. -/
theorem markedPlaceCard_div_ramificationIdx_eq_period (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
    let η (i : P.Φ s) := ιₚ (p := p) |>.comp (PlaceEmbedding.Φ i)
    let l := placeOfEmb (η τ)
    let h := l.asIdeal.inertiaDeg ℤ
    ((univ.filter fun i : P.Φ s ↦ placeOfEmb (η i) = l).card : ℝ) / l.asIdeal.ramificationIdx ℤ =
      ∑ j ∈ range h, ResiduePeriod.occupancy (p := p) τ (j+1) := by
  intro η l h
  let E := P.E s
  let m (i : P.Φ s) := ERH.toPadicEmb E p (PlaceEmbedding.Φ i)
  let e := padicEmbOfPlace (galoisClosureC E) (p := p)
  let a := toGaloisClosureC E (PlaceEmbedding.Φ τ)
  let S (j : ℕ) := (frobCoset e (1+j)).image (fun g ↦ e.comp (g.toAlgHom.comp a))
  let R (j : ℕ) := univ.filter fun i : P.Φ s ↦
    ∀ x : 𝓞 E, ‖η τ (x : E) ^ (p ^ (j+1)) - η i (x : E)‖ < 1
  have place (i : P.Φ s) : placeOfEmb (m i).toRingHom = placeOfEmb (η i) :=
    ERH.placeOfEmb_toPadicEmb E p (PlaceEmbedding.Φ i)
  have member (j : ℕ) (i : P.Φ s) : m i ∈ S j ↔ i ∈ R j := by
    dsimp only [S, R]
    rw [frobCoset_image_eq_residueReadings, Nat.add_comm 1 j]
    simp only [mem_filter, mem_univ, true_and]
    change IsFrobeniusResidueReading (m τ) (m i) (j+1) ↔ _
    apply forall_congr'
    intro x
    rw [← norm_algebraMap' ℂ_[p], map_sub, map_pow]
    simp only [m, ERH.algebraMap_toPadicEmb, η, RingHom.comp_apply]
    rw [norm_sub_rev]
  have part := frobCoset_image_period_partition e a 1
  change ((range ((placeOfEmb (m τ).toRingHom).asIdeal.inertiaDeg ℤ) : Finset ℕ) : Set ℕ).PairwiseDisjoint S ∧
    (range ((placeOfEmb (m τ).toRingHom).asIdeal.inertiaDeg ℤ)).biUnion S =
      univ.filter (fun b : E →ₐ[ℚ] PadicAlgCl p ↦ placeOfEmb b.toRingHom = placeOfEmb (m τ).toRingHom) at part
  rw [place τ] at part
  have disj : ((range h : Finset ℕ) : Set ℕ).PairwiseDisjoint R := by
    intro j hj k hk ne
    exact disjoint_left.mpr fun i hi hk' ↦
      (disjoint_left.mp (part.1 hj hk ne)) ((member j i).mpr hi) ((member k i).mpr hk')
  have cover : (range h).biUnion R = univ.filter fun i : P.Φ s ↦ placeOfEmb (η i) = l := by
    ext i
    calc
      i ∈ (range h).biUnion R ↔ m i ∈ (range h).biUnion S := by
        simp only [mem_biUnion, member]
      _ ↔ _ := by
        rw [part.2]
        simp only [mem_filter, mem_univ, true_and, place, l]
  rw [← cover, card_biUnion disj, Nat.cast_sum, Finset.sum_div]
  rfl

open ResiduePeriod in
/-- On this reading the boundary parameters can be chosen as roots of explicit
integer powers of p. The numerator and denominator use the stage prime itself. -/
theorem exists_complex_residuePeriodExitScale (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] :
    ∃ r : P.Φ s → ℂ, (∀ i, r i ^ radiusDenominator (p := p) i = (p : ℂ) ^ radiusNumerator (p := p) i) ∧
      ∀ i, ‖ιₚ (p := p) (r i)‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p i : ℝ))) := by
  choose r hr using fun i : P.Φ s ↦
    IsAlgClosed.exists_pow_nat_eq ((p : ℂ) ^ radiusNumerator (p := p) i) (radiusDenominator_pos (p := p) i)
  refine ⟨r, hr, fun i ↦ ?_⟩
  let d := radiusDenominator (p := p) i
  let n := radiusNumerator (p := p) i
  have hd : 0 < d := radiusDenominator_pos i
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hnorm : ‖ιₚ (r i)‖ ^ d = (p : ℝ)⁻¹ ^ n := by
    simpa only [map_pow, map_natCast, norm_pow, New.norm_p_eq_inv] using
      congrArg (fun z : ℂ ↦ ‖ιₚ (p := p) z‖) (hr i)
  rw [← exponent_eq, exponent_eq_radiusQuotient]
  apply (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp.le _) hd.ne').mp
  change ‖ιₚ (r i)‖ ^ d = ((p : ℝ) ^ (-((n : ℝ) / d))) ^ d
  rw [hnorm, ← Real.rpow_mul_natCast hp.le, neg_mul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_neg hp.le, Real.rpow_natCast, inv_pow]

/-- At any prime `p ∤ discr P.F` (in particular any `p ∣ P.q₁ s` with `¬(p : ℤ) ∣ discr k`),
`galoisClosureC P.F` is unramified at `p`, so `inertiaSubgroup φ = ⊥` and `frobCoset φ e = {frobAtEmb φ ^ e}`. -/
theorem inertiaSubgroup_eq_bot_of_dvd_q₁_not_dvd_discr (P : Parameters k) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hp_q1 : p ∣ P.q₁ s)
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) :
    inertiaSubgroup (padicEmbOfPlace (galoisClosureC P.F) (p := p)) = ⊥ := by
  let L := galoisClosureC P.F
  let φ : L →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace L
  have hp_ne_d : p ≠ P.d := fun h ↦ P.not_dvd_d_of_dvd_q₁ hp.out hp_q1 (h ▸ dvd_rfl)
  have hF_discr : ¬(p : ℤ) ∣ NumberField.discr P.F := P.not_dvd_discr_F hp.out hp_discr hp_ne_d
  have hL_discr : ¬(p : ℤ) ∣ NumberField.discr L :=
    not_dvd_discr_galoisClosureC_of_not_dvd_discr hF_discr
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  by_contra hne
  let w : FinPlace L := placeOfEmb φ.toRingHom
  have hw_mem : (p : 𝓞 L) ∈ w.asIdeal := by
    rw [mem_placeOfEmb]; simp [norm_p_lt_one]
  have h_ram1 : w.asIdeal.ramificationIdx ℤ = 1 :=
    ramificationIdx_eq_one_of_not_dvd_discr hL_discr hw_mem
  have h_card1 : Fintype.card (inertiaSubgroup φ) = 1 := by
    have hcard := (frobCoset_inter_fixing_card φ (AlgHom.id ℚ L) 0).2.2
    let H_L : Subgroup Gal(L / ℚ) :=
      { carrier := {g | ∀ x : L, g (AlgHom.id ℚ L x) = AlgHom.id ℚ L x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} ha hb x ↦ by
          change a (b (AlgHom.id ℚ L x)) = AlgHom.id ℚ L x
          rw [hb x, ha x]
        inv_mem' := fun {a} ha x ↦ by
          change a.symm (AlgHom.id ℚ L x) = AlgHom.id ℚ L x
          exact a.injective (by rw [AlgEquiv.apply_symm_apply, ha x]) }
    have hcard_bot : Fintype.card ↥(inertiaSubgroup φ ⊓ H_L : Subgroup Gal(L / ℚ)) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨1, (inertiaSubgroup φ ⊓ H_L).one_mem⟩, fun ⟨x, hx⟩ ↦
        Subtype.ext (AlgEquiv.ext fun z ↦ hx.2 z)⟩
    change Fintype.card ↥(inertiaSubgroup φ ⊓ H_L : Subgroup Gal(L / ℚ)) *
        (placeOfEmb (φ.comp (AlgHom.id ℚ L)).toRingHom).asIdeal.ramificationIdx ℤ =
      Fintype.card (inertiaSubgroup φ) at hcard
    rw [hcard_bot, one_mul] at hcard
    have hq_eq : placeOfEmb (φ.comp (AlgHom.id ℚ L)).toRingHom = w := rfl
    rw [hq_eq, h_ram1] at hcard
    exact hcard.symm
  have h_triv : ∀ x : inertiaSubgroup φ, x = 1 := by
    have : Subsingleton (inertiaSubgroup φ) := Fintype.card_le_one_iff_subsingleton.1 h_card1.le
    intro x; exact Subsingleton.elim x 1
  exact hne (congrArg Subtype.val (h_triv ⟨g, hg⟩))

/-- **Exact agreement of `P.exitFractionAt` with `P.frobPartnerWeight` at every unramified
fixed-support prime (`p ∣ P.q₁ s`, `¬(p : ℤ) ∣ discr k`):** switching from `frobPartnerWeight` to
`exitFractionAt` preserves every unramified fixed-support prime identically. -/
theorem exitFractionAt_eq_frobPartnerWeight_of_dvd_q₁_not_dvd_discr (P : Parameters k) {s p e : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hp_q1 : p ∣ P.q₁ s)
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) (τ : P.Φ s) :
    P.exitFractionAt p e (P.placeRow s τ) (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) =
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e (P.placeRow s τ) := by
  rcases eq_or_ne e 0 with rfl | he
  · rw [P.exitFractionAt_zero, P.frobPartnerWeight_zero]
  · let φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace (galoisClosureC P.F)
    have hbot := P.inertiaSubgroup_eq_bot_of_dvd_q₁_not_dvd_discr (p := p) hp_q1 hp_discr
    have hcos : frobCoset φ e = {frobAtEmb φ ^ e} := by
      ext g
      rw [mem_frobCoset_iff_mul_inv_mem_inertia, hbot, Subgroup.mem_bot, mul_inv_eq_one,
        Finset.mem_singleton]
    have hw := P.primeBelow_realPlaceGaloisClosureC_eq (p := p)
    have h_quad : P.quadChar (primeBelow (P.placeRow s τ) (p := p)).asIdeal = 1 :=
      P.quadChar_eq_one_of_dvd hp.out hp_q1
        ((mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeBelow (P.placeRow s τ)))
    rw [← hw, P.exitFractionAt_eq_of_emb he (P.placeRow s τ) φ, hw,
      P.frobPartnerWeight_primeBelow hp_discr he (P.placeRow s τ), h_quad, hcos]
    simp only [one_ne_zero, ↓reduceIte, Finset.card_singleton, Nat.cast_one, div_one]
    by_cases hlt : (((frobAtEmb φ ^ e) (P.rootNegDelta (P.placeRow s τ)) : ℂ).im < 0)
    · rw [Finset.filter_singleton, ite_eq_left hlt, Finset.card_singleton, Nat.cast_one]
      exact (ite_eq_left hlt).symm
    · rw [Finset.filter_singleton, ite_eq_right hlt, Finset.card_empty, Nat.cast_zero]
      exact (ite_eq_right hlt).symm

/-- Exact equality `P.splitWildExitGain s p τ = P.splitWildPartnerGain s p τ` (now definitional
across ALL primes `p`, including `p ∣ discr k`). -/
theorem splitWildExitGain_eq_splitWildPartnerGain_of_dvd_q₁_not_dvd_discr (P : Parameters k)
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
    P.splitWildExitGain s p τ = P.splitWildPartnerGain s p τ :=
  rfl

/-- **Exact vanishing of `P.exitFractionAt` at EVERY `F`-ordinary reading `ι` (including EVERY
ordinary reading above `p ∣ discr k`!):**
if no two marked embeddings of `P.E s` restrict to conjugate primes of `P.F` under `ιₚ`, then
`P.exitFractionAt p e (P.placeRow s τ) w = 0` for ALL `e` and ALL `τ : P.Φ s`. -/
theorem exitFractionAt_eq_zero_of_ordinaryF (P : Parameters k) {s p e : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hord : ∀ τ₁ τ₂ : P.Φ s,
      star (placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₁).comp (algebraMap P.F (P.E s))))) ≠
        placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₂).comp (algebraMap P.F (P.E s)))))
    (τ : P.Φ s) :
    P.exitFractionAt p e (P.placeRow s τ) (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) = 0 := by
  rcases eq_or_ne e 0 with rfl | he
  · exact P.exitFractionAt_zero p (P.placeRow s τ) _
  · let L := galoisClosureC P.F
    let φ : L →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace L
    have hw := P.primeBelow_realPlaceGaloisClosureC_eq (p := p)
    rw [← hw, P.exitFractionAt_eq_of_emb he (P.placeRow s τ) φ]
    have hempty : (frobCoset φ e).filter
        (fun g ↦ ((g (P.rootNegDelta (P.placeRow s τ)) : ℂ).im < 0)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro g hg hlt
      have hg_dec : g ∈ decompSubgroup φ := mem_decompSubgroup_of_mem_frobCoset hg
      -- `σ₀ := (Φ τ)|_{P.F}` maps `P.rF` to `P.rootNegDelta (P.placeRow s τ)`.
      let σ₀ : P.F →+* ℂ := (PlaceEmbedding.Φ τ).comp (algebraMap P.F (P.E s))
      have hσ₀_rF : toGaloisClosureC P.F σ₀ P.rF = P.rootNegDelta (P.placeRow s τ) := by
        apply Subtype.ext
        change PlaceEmbedding.Φ τ (P.rE s) = (P.rootNegDelta (P.placeRow s τ) : ℂ)
        rw [P.phi_rE s τ]
        have hsq := congrArg ((↑) : L → ℂ) (P.rootNegDelta_sq (P.placeRow s τ))
        have him_pos : 0 < (P.rootNegDelta (P.placeRow s τ) : ℂ).im :=
          P.rootNegDelta_im_pos (P.placeRow s τ)
        have hre_zero : (P.rootNegDelta (P.placeRow s τ) : ℂ).re = 0 := by
          have hstar : star (P.rootNegDelta (P.placeRow s τ) : ℂ) =
              -(P.rootNegDelta (P.placeRow s τ) : ℂ) := by
            rw [← P.coe_complexConjGal]
            have hc : P.complexConjGal (P.rootNegDelta (P.placeRow s τ)) =
                -P.rootNegDelta (P.placeRow s τ) := by
              simpa [complexConjGal] using P.signFlipAut_rootNegDelta (fun _ ↦ -1) (P.placeRow s τ)
            rw [hc]; simp
          have hre := congrArg Complex.re hstar
          simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
          linarith
        have hsqC : ((P.rootNegDelta (P.placeRow s τ) : ℂ)) ^ 2 =
            -(P.placeRow s τ).embedding (P.δ : k) := by
          rw [← Subalgebra.coe_pow, hsq, Subalgebra.coe_neg]; rfl
        have him_sq : (P.rootNegDelta (P.placeRow s τ) : ℂ).im ^ 2 =
            ((P.placeRow s τ).embedding (P.δ : k)).re := by
          have h1 := congrArg Complex.re hsqC
          rw [sq, Complex.mul_re, hre_zero, zero_mul, zero_sub, ← sq, Complex.neg_re] at h1
          linarith
        have him_eq : (P.rootNegDelta (P.placeRow s τ) : ℂ).im =
            Real.sqrt ((P.placeRow s τ).embedding (P.δ : k)).re := by
          rw [← Real.sqrt_sq him_pos.le, him_sq]
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
            Complex.ofReal_im, mul_zero, sub_self, hre_zero]
        · simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
            Complex.ofReal_re, one_mul, zero_add, him_eq]
      let σ₁ : P.F →+* ℂ := L.val.toRingHom.comp (g.toRingHom.comp (toGaloisClosureC P.F σ₀).toRingHom)
      let σ₁c : P.F →+* ℂ := (starRingEnd ℂ).comp σ₁
      have hσ₁c_im : 0 < (σ₁c P.rF).im := by
        change 0 < (starRingEnd ℂ (g (toGaloisClosureC P.F σ₀ P.rF) : ℂ)).im
        rw [hσ₀_rF, Complex.conj_im]
        linarith
      -- Lift `σ₁c : P.F →+* ℂ` to `τ' : P.Φ s` by extending `σ₀ → σ₁c` to `γC : ℂ ≃+* ℂ`.
      have : Countable P.F :=
        Function.Injective.countable (Module.Basis.ofVectorSpace ℚ P.F).equivFun.injective
      obtain ⟨γC, hγC⟩ := New.exists_ringEquiv_extend (Eq.refl (Cardinal.mk ℂ))
        σ₀ σ₁c σ₀.injective σ₁c.injective
      let embE : P.E s →+* ℂ := γC.toRingHom.comp (PlaceEmbedding.Φ τ)
      let τ' : P.Φ s := InfinitePlace.mk embE
      have hτ'_F : (PlaceEmbedding.Φ τ').comp (algebraMap P.F (P.E s)) = σ₁c := by
        have hcomp : embE.comp (algebraMap P.F (P.E s)) = σ₁c := by
          ext x
          exact hγC x
        rcases InfinitePlace.mk_eq_iff.1 (PlaceEmbedding.mk_Φ τ') with h | h
        · rw [h, hcomp]
        · exfalso
          have h1 := RingHom.congr_fun h (P.rE s)
          simp only [ComplexEmbedding.conjugate_coe_eq] at h1
          have hpos1 : 0 < (PlaceEmbedding.Φ τ' (P.rE s)).im := P.phi_rE_im_pos s τ'
          have hpos2 : 0 < (embE (P.rE s)).im := by
            change 0 < (embE (algebraMap P.F (P.E s) P.rF)).im
            rw [← RingHom.comp_apply, hcomp]
            exact hσ₁c_im
          have him := congrArg Complex.im h1
          simp only [Complex.conj_im] at him
          linarith
      -- Since `g ∈ decompSubgroup φ`, `placeOfEmb (ιₚ ∘ σ₁) = placeOfEmb (ιₚ ∘ σ₀)`.
      have hpl_eq : placeOfEmb (ιₚ.comp σ₁) = placeOfEmb (ιₚ.comp σ₀) := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        ext a
        rw [mem_placeOfEmb, mem_placeOfEmb]
        let x : 𝓞 L := ⟨toGaloisClosureC P.F σ₀ (a : P.F),
          a.2.map (toGaloisClosureC P.F σ₀).toRingHom.toIntAlgHom⟩
        have hdec := hg_dec x
        change ‖φ (g (toGaloisClosureC P.F σ₀ (a : P.F)))‖ < 1 ↔
          ‖φ (toGaloisClosureC P.F σ₀ (a : P.F))‖ < 1 at hdec
        rw [← norm_algebraMap' ℂ_[p] (φ _), ← norm_algebraMap' ℂ_[p] (φ _),
          algebraMap_padicEmbOfPlace, algebraMap_padicEmbOfPlace] at hdec
        exact hdec
      -- Meanwhile `placeOfEmb (ιₚ ∘ σ₁) = star (placeOfEmb (ιₚ ∘ σ₁c)) = star (placeOfEmb (ιₚ ∘ Φ τ'|_F))`.
      have hstar_eq : star (placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ').comp (algebraMap P.F (P.E s))))) =
          placeOfEmb (ιₚ.comp σ₁) := by
        rw [hτ'_F]
        apply IsDedekindDomain.HeightOneSpectrum.ext
        ext a
        rw [mem_star_place, mem_placeOfEmb, mem_placeOfEmb]
        change ‖ιₚ (starRingEnd ℂ (σ₁ ((star a : 𝓞 P.F) : P.F)))‖ < 1 ↔ ‖ιₚ (σ₁ (a : P.F))‖ < 1
        rw [show ((star a : 𝓞 P.F) : P.F) = star (a : P.F) from rfl, map_star_complex σ₁,
          Complex.star_def, starRingEnd_self_apply]
      exact hord τ' τ (hstar_eq.trans hpl_eq)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **Exact vanishing of `P.splitWildExitGain` at every `F`-ordinary reading (including every
ordinary reading above `p ∣ discr k`!).** -/
theorem splitWildExitGain_eq_zero_of_ordinaryF (P : Parameters k) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hord : ∀ τ₁ τ₂ : P.Φ s,
      star (placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₁).comp (algebraMap P.F (P.E s))))) ≠
        placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₂).comp (algebraMap P.F (P.E s)))))
    (τ : P.Φ s) :
    P.splitWildExitGain s p τ = 0 := by
  exact_mod_cast (by
    rw [P.splitWildExitGain_eq_tsum s p τ]
    refine (tsum_congr fun e ↦ ?_).trans tsum_zero
    by_cases he : 0 < e
    · rw [ite_eq_left he, P.exitFractionAt_eq_zero_of_ordinaryF hord τ, zero_div]
    · rw [ite_eq_right he] : (P.splitWildExitGain s p τ : ℝ) = (0 : ℚ))

/-- **Exact characterization of zero split-wild exit gain (`∀ τ, splitWildExitGain = 0 ↔ F-ordinary`):**
holds at EVERY prime `p` (including `p ∣ discr k` and `p = 2`) and EVERY `[PadicPlace p]`!
In particular, whenever `∀ τ, P.splitWildExitGain s p τ = 0`, the reading is automatically
`F`-ordinary, unlocking `D = 1` Hessian integrality (`integralMarkedTranslateDerivatives_one_of_ordinaryF`
→ `norm_schurJet_le_diagramDigitSumLoss_of_rankOne_one`) even when `p ∣ discr k`! -/
theorem splitWildExitGain_eq_zero_iff_ordinaryF (P : Parameters k) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] :
    (∀ τ : P.Φ s, P.splitWildExitGain s p τ = 0) ↔
      ∀ τ₁ τ₂ : P.Φ s,
        star (placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₁).comp (algebraMap P.F (P.E s))))) ≠
          placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₂).comp (algebraMap P.F (P.E s)))) := by
  refine ⟨fun hzero τ₁ τ₂ heq ↦ ?_, fun hord τ ↦ P.splitWildExitGain_eq_zero_of_ordinaryF hord τ⟩
  let L := galoisClosureC P.F
  let φ : L →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace L
  let σ₁ : P.F →+* ℂ := (PlaceEmbedding.Φ τ₁).comp (algebraMap P.F (P.E s))
  let σ₂ : P.F →+* ℂ := (PlaceEmbedding.Φ τ₂).comp (algebraMap P.F (P.E s))
  let σ₁c : P.F →+* ℂ := (starRingEnd ℂ).comp σ₁
  -- Both `toGaloisClosureC P.F σ₁c` and `toGaloisClosureC P.F σ₂` embed `P.F ↪ L`,
  -- inducing the SAME prime of `P.F` under `φ`.
  have hpl_F : placeOfEmb (φ.toRingHom.comp (toGaloisClosureC P.F σ₁c).toRingHom) =
      placeOfEmb (φ.toRingHom.comp (toGaloisClosureC P.F σ₂).toRingHom) := by
    have h1 : placeOfEmb (φ.toRingHom.comp (toGaloisClosureC P.F σ₁c).toRingHom) =
        star (placeOfEmb (ιₚ.comp σ₁)) := by
      apply IsDedekindDomain.HeightOneSpectrum.ext
      ext a
      rw [mem_star_place, mem_placeOfEmb, mem_placeOfEmb]
      change ‖φ (toGaloisClosureC P.F σ₁c (a : P.F))‖ < 1 ↔ ‖ιₚ (σ₁ ((star a : 𝓞 P.F) : P.F))‖ < 1
      rw [← norm_algebraMap' ℂ_[p] (φ _), algebraMap_padicEmbOfPlace]
      change ‖ιₚ (starRingEnd ℂ (σ₁ (a : P.F)))‖ < 1 ↔ ‖ιₚ (σ₁ (star (a : P.F)))‖ < 1
      rw [map_star_complex σ₁, Complex.star_def]
    have h2 : placeOfEmb (φ.toRingHom.comp (toGaloisClosureC P.F σ₂).toRingHom) =
        placeOfEmb (ιₚ.comp σ₂) := by
      apply IsDedekindDomain.HeightOneSpectrum.ext
      ext a
      rw [mem_placeOfEmb, mem_placeOfEmb]
      change ‖φ (toGaloisClosureC P.F σ₂ (a : P.F))‖ < 1 ↔ ‖ιₚ (σ₂ (a : P.F))‖ < 1
      rw [← norm_algebraMap' ℂ_[p] (φ _), algebraMap_padicEmbOfPlace]
      rfl
    rw [h1, h2]
    exact heq
  -- Lift `σ₂ ↦ σ₁c` to `g₀ ∈ Gal(L / ℚ)`.
  let f₂ : P.F →ₐ[ℚ] L := toGaloisClosureC P.F σ₂
  let f₁c : P.F →ₐ[ℚ] L := toGaloisClosureC P.F σ₁c
  let eF : f₂.fieldRange ≃ₐ[ℚ] f₁c.fieldRange :=
    (AlgEquiv.ofInjectiveField f₂).symm.trans (AlgEquiv.ofInjectiveField f₁c)
  let g₀Hom : L →ₐ[ℚ] L := (f₁c.fieldRange.val.comp eF.toAlgHom).liftNormal L
  let g₀ : Gal(L / ℚ) := AlgEquiv.ofBijective g₀Hom
    ⟨g₀Hom.injective, (LinearMap.injective_iff_surjective (f := g₀Hom.toLinearMap)).1 g₀Hom.injective⟩
  have hg₀_map : ∀ x : P.F, g₀ (f₂ x) = f₁c x := fun x ↦ by
    have h1 := AlgHom.liftNormal_commutes (f₁c.fieldRange.val.comp eF.toAlgHom) L ⟨f₂ x, ⟨x, rfl⟩⟩
    have hsymm : (AlgEquiv.ofInjectiveField f₂).symm ⟨f₂ x, ⟨x, rfl⟩⟩ = x :=
      (AlgEquiv.ofInjectiveField f₂).symm_apply_apply x
    have h2 : eF ⟨f₂ x, ⟨x, rfl⟩⟩ = ⟨f₁c x, ⟨x, rfl⟩⟩ := by
      change (AlgEquiv.ofInjectiveField f₁c) ((AlgEquiv.ofInjectiveField f₂).symm ⟨f₂ x, ⟨x, rfl⟩⟩) =
        ⟨f₁c x, ⟨x, rfl⟩⟩
      rw [hsymm]
      rfl
    change g₀Hom (f₂ x) = f₁c x
    simpa [h2] using h1
  -- Find `h ∈ Gal(L / f₂.fieldRange)` so that `g := g₀ * h ∈ decompSubgroup φ` (via prime avoidance + Galois norm).
  let E' : IntermediateField ℚ L := f₂.fieldRange
  have h_exists_h : ∃ h : Gal(L / E'), placeOfEmb (φ.comp (g₀.toAlgHom.comp (h.restrictScalars ℚ).toAlgHom)).toRingHom =
      placeOfEmb φ.toRingHom := by
    by_contra hnone
    push Not at hnone
    let w : FinPlace L := placeOfEmb φ.toRingHom
    let S : Finset (Gal(L / E')) := Finset.univ
    let P_of : Gal(L / E') → Ideal (𝓞 L) := fun h ↦
      (placeOfEmb (φ.comp (g₀.toAlgHom.comp (h.restrictScalars ℚ).toAlgHom)).toRingHom).asIdeal
    have hnot_sub : ¬ (w.asIdeal : Set (𝓞 L)) ⊆ ⋃ h ∈ S, (P_of h : Set (𝓞 L)) := by
      intro hsub
      obtain ⟨h, -, hle⟩ := (Ideal.subset_union_prime (s := S) (f := P_of) (1 : Gal(L / E')) (1 : Gal(L / E'))
        (fun h _ _ _ ↦ (placeOfEmb _).isPrime)).1 hsub
      exact hnone h (IsDedekindDomain.HeightOneSpectrum.ext
        (w.isMaximal.eq_of_le (placeOfEmb _).isPrime.ne_top hle).symm)
    obtain ⟨x, hx_w, hx_not⟩ := Set.not_subset.1 hnot_sub
    simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists] at hx_not
    -- Form the `L / E'` Galois norm `y := ∏ h : Gal(L / E'), h x ∈ E'`.
    let yL : L := ∏ h : Gal(L / E'), h (x : L)
    have hy_fixed : ∀ σ : Gal(L / E'), σ yL = yL := fun σ ↦ by
      dsimp only [yL]
      rw [map_prod]
      exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ fun h ↦ rfl
    have hy_mem_E' : yL ∈ E' := by
      have hfix : yL ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L / E')) :=
        fun ⟨σ, _⟩ ↦ hy_fixed σ
      rw [IsGalois.fixedField_top] at hfix
      obtain ⟨u, hu⟩ := hfix
      exact hu ▸ u.2
    obtain ⟨aF, haF⟩ := hy_mem_E'
    have haF_int : IsIntegral ℤ aF := by
      let : Algebra P.F L := f₂.toRingHom.toAlgebra
      have : IsScalarTower ℤ P.F L := .of_algebraMap_eq (fun n ↦ by simp [RingHom.algebraMap_toAlgebra])
      refine (isIntegral_algebraMap_iff (A := P.F) (B := L)).1 ?_
      change IsIntegral ℤ (f₂.toRingHom aF)
      rw [haF]
      exact Finset.prod_induction _ _ (fun _ _ ha hb ↦ IsIntegral.mul ha hb) isIntegral_one fun h _ ↦
        x.2.map (h.restrictScalars ℚ).toRingHom.toIntAlgHom
    let aO : 𝓞 P.F := ⟨aF, haF_int⟩
    have hnorm_lt : ‖φ (f₂ (aO : P.F))‖ < 1 := by
      change ‖φ (f₂.toRingHom aF)‖ < 1
      rw [haF]
      dsimp only [yL]
      rw [map_prod, norm_prod]
      have h1_lt : ‖φ ((1 : Gal(L / E')) (x : L))‖ < 1 := by
        simpa using (mem_placeOfEmb (σ := φ.toRingHom) x).1 hx_w
      have hle_all : ∀ h : Gal(L / E'), ‖φ (h (x : L))‖ ≤ 1 := fun h ↦ by
        let hx_int : 𝓞 L := ⟨h (x : L), x.2.map (h.restrictScalars ℚ).toRingHom.toIntAlgHom⟩
        exact norm_ringOfIntegers_le φ.toRingHom hx_int
      have hprod_split : ∏ h : Gal(L / E'), ‖φ (h (x : L))‖ =
          ‖φ ((1 : Gal(L / E')) (x : L))‖ * ∏ h ∈ Finset.univ.erase (1 : Gal(L / E')), ‖φ (h (x : L))‖ :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ _)).symm
      rw [hprod_split]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun h _ ↦ hle_all h))).trans_lt h1_lt
    -- Since `placeOfEmb (φ ∘ f₁c) = placeOfEmb (φ ∘ f₂)`, also `‖φ (g₀ yL)‖ = ‖φ (f₁c aO)‖ < 1`!
    have hnorm_g0_lt : ‖φ (g₀ yL)‖ < 1 := by
      have haO_in : aO ∈ (placeOfEmb (φ.toRingHom.comp f₂.toRingHom)).asIdeal :=
        (mem_placeOfEmb ..).2 hnorm_lt
      rw [← hpl_F] at haO_in
      have hlt' : ‖φ (f₁c (aO : P.F))‖ < 1 := (mem_placeOfEmb ..).1 haO_in
      rwa [← hg₀_map (aO : P.F), show f₂ (aO : P.F) = yL from haF] at hlt'
    -- Yet every factor `φ (g₀ (h x))` has norm `= 1`, contradicting `‖φ (g₀ yL)‖ < 1`!
    have hnorm_g0_ge : 1 ≤ ‖φ (g₀ yL)‖ := by
      dsimp only [yL]
      rw [map_prod, map_prod, norm_prod]
      refine Finset.prod_induction _ (fun r : ℝ ↦ 1 ≤ r)
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun h _ ↦ ?_
      by_contra hlt
      push Not at hlt
      exact hx_not h (Finset.mem_univ h) ((mem_placeOfEmb ..).2 hlt)
    linarith
  obtain ⟨h, hh⟩ := h_exists_h
  let g : Gal(L / ℚ) := g₀ * h.restrictScalars ℚ
  have hg_dec : g ∈ decompSubgroup φ := (mem_decompSubgroup_iff_placeOfEmb_eq φ g).2 hh
  obtain ⟨e, he_pos, hg_cos⟩ := exists_pos_mem_frobCoset_of_mem_decompSubgroup hg_dec
  -- Compute `g (P.rootNegDelta (P.placeRow s τ₂)) = -P.rootNegDelta (P.placeRow s τ₁)` (`Im < 0`)!
  have hroot_eq (τ : P.Φ s) :
      toGaloisClosureC P.F ((PlaceEmbedding.Φ τ).comp (algebraMap P.F (P.E s))) P.rF =
        P.rootNegDelta (P.placeRow s τ) := by
    apply Subtype.ext
    change PlaceEmbedding.Φ τ (P.rE s) = (P.rootNegDelta (P.placeRow s τ) : ℂ)
    rw [P.phi_rE s τ]
    have hsq := congrArg ((↑) : L → ℂ) (P.rootNegDelta_sq (P.placeRow s τ))
    have him_pos : 0 < (P.rootNegDelta (P.placeRow s τ) : ℂ).im :=
      P.rootNegDelta_im_pos (P.placeRow s τ)
    have hre_zero : (P.rootNegDelta (P.placeRow s τ) : ℂ).re = 0 := by
      have hstar : star (P.rootNegDelta (P.placeRow s τ) : ℂ) =
          -(P.rootNegDelta (P.placeRow s τ) : ℂ) := by
        rw [← P.coe_complexConjGal]
        have hc : P.complexConjGal (P.rootNegDelta (P.placeRow s τ)) =
            -P.rootNegDelta (P.placeRow s τ) := by
          simpa [complexConjGal] using P.signFlipAut_rootNegDelta (fun _ ↦ -1) (P.placeRow s τ)
        rw [hc]; simp
      have hre := congrArg Complex.re hstar
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
      linarith
    have hsqC : ((P.rootNegDelta (P.placeRow s τ) : ℂ)) ^ 2 =
        -(P.placeRow s τ).embedding (P.δ : k) := by
      rw [← Subalgebra.coe_pow, hsq, Subalgebra.coe_neg]; rfl
    have him_sq : (P.rootNegDelta (P.placeRow s τ) : ℂ).im ^ 2 =
        ((P.placeRow s τ).embedding (P.δ : k)).re := by
      have h1 := congrArg Complex.re hsqC
      rw [sq, Complex.mul_re, hre_zero, zero_mul, zero_sub, ← sq, Complex.neg_re] at h1
      linarith
    have him_eq : (P.rootNegDelta (P.placeRow s τ) : ℂ).im =
        Real.sqrt ((P.placeRow s τ).embedding (P.δ : k)).re := by
      rw [← Real.sqrt_sq him_pos.le, him_sq]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_self, hre_zero]
    · simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_add, him_eq]
  have hg_im_lt : (g (P.rootNegDelta (P.placeRow s τ₂)) : ℂ).im < 0 := by
    have hr2 : P.rootNegDelta (P.placeRow s τ₂) = f₂ P.rF := (hroot_eq τ₂).symm
    have hfix_rF : (h.restrictScalars ℚ) (f₂ P.rF) = f₂ P.rF :=
      h.commutes ⟨f₂ P.rF, ⟨P.rF, rfl⟩⟩
    have hval : (g (P.rootNegDelta (P.placeRow s τ₂)) : ℂ) = starRingEnd ℂ (PlaceEmbedding.Φ τ₁ (P.rE s)) := by
      rw [hr2]
      change (g₀ ((h.restrictScalars ℚ) (f₂ P.rF)) : ℂ) = _
      rw [hfix_rF, hg₀_map P.rF]
      rfl
    rw [hval, Complex.conj_im]
    linarith [P.phi_rE_im_pos s τ₁]
  -- Hence `P.exitFractionAt p e (P.placeRow s τ₂) w > 0`, contradicting `P.splitWildExitGain s p τ₂ = 0`!
  have hexit_pos : 0 < P.exitFractionAt p e (P.placeRow s τ₂)
      (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) := by
    have hw := P.primeBelow_realPlaceGaloisClosureC_eq (p := p)
    rw [← hw, P.exitFractionAt_eq_of_emb he_pos.ne' (P.placeRow s τ₂) φ]
    apply div_pos
    · exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨hg_cos, hg_im_lt⟩⟩)
    · exact Nat.cast_pos.2 (card_frobCoset_pos φ e)
  have hgain0 : (P.splitWildExitGain s p τ₂ : ℝ) = 0 := by exact_mod_cast hzero τ₂
  rw [P.splitWildExitGain_eq_tsum s p τ₂] at hgain0
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have h_geom : Summable fun n : ℕ ↦ (p : ℝ)⁻¹ ^ n :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hs : Summable fun n : ℕ ↦ if 0 < n then
      P.exitFractionAt p n (P.placeRow s τ₂) (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) /
        (p : ℝ) ^ n else 0 :=
    h_geom.of_nonneg_of_le
      (fun n ↦ by split_ifs; exact div_nonneg (P.exitFractionAt_nonneg ..) (by positivity); exact le_rfl)
      (fun n ↦ by
        split_ifs
        · rw [inv_pow, div_eq_mul_inv]
          exact mul_le_of_le_one_left (by positivity) (P.exitFractionAt_le_one ..)
        · positivity)
  have hterm_le : P.exitFractionAt p e (P.placeRow s τ₂)
      (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) / (p : ℝ) ^ e ≤
      ∑' n : ℕ, if 0 < n then
        P.exitFractionAt p n (P.placeRow s τ₂) (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) /
          (p : ℝ) ^ n else 0 := by
    have h1 := Summable.le_tsum hs e (fun n _ ↦ by
      split_ifs; exact div_nonneg (P.exitFractionAt_nonneg ..) (by positivity); exact le_rfl)
    rwa [ite_eq_left he_pos] at h1
  have hterm_pos : 0 < P.exitFractionAt p e (P.placeRow s τ₂)
      (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) / (p : ℝ) ^ e :=
    div_pos hexit_pos (pow_pos (zero_lt_one.trans hp1) e)
  linarith

/-- **Exact `D = 1` Rosati unit gap at EVERY `F`-ordinary reading (even when `p ∣ discr k`!):**
if no two marked embeddings restrict to conjugate primes of `P.F` under `ιₚ`, then for EVERY pair
`i, j : P.Φ s` there exists an integer `b : 𝓞 P.F` with
`‖ιₚ (Φ i (algebraMap P.F (P.E s) b)) - ιₚ (star (Φ j (algebraMap P.F (P.E s) b)))‖ = 1`. -/
theorem exists_rosati_unit_gap_of_ordinaryF (P : Parameters k) {s p : ℕ}
    [Fact p.Prime] [PadicPlace p]
    (hord : ∀ τ₁ τ₂ : P.Φ s,
      star (placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₁).comp (algebraMap P.F (P.E s))))) ≠
        placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₂).comp (algebraMap P.F (P.E s)))))
    (i j : P.Φ s) :
    ∃ b : 𝓞 P.F,
      ‖ιₚ (PlaceEmbedding.Φ i (algebraMap P.F (P.E s) (b : P.F))) -
        ιₚ (star (PlaceEmbedding.Φ j (algebraMap P.F (P.E s) (b : P.F))))‖ = 1 := by
  let w₁ : FinPlace P.F := placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ i).comp (algebraMap P.F (P.E s))))
  let w₂ : FinPlace P.F := star (placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ j).comp (algebraMap P.F (P.E s)))))
  have hne : w₁.asIdeal ≠ w₂.asIdeal := fun h ↦
    hord j i (IsDedekindDomain.HeightOneSpectrum.ext h).symm
  have hcop : w₁.asIdeal ⊔ w₂.asIdeal = ⊤ :=
    Ideal.IsMaximal.coprime_of_ne w₁.isMaximal w₂.isMaximal hne
  have h1_mem : (1 : 𝓞 P.F) ∈ w₁.asIdeal ⊔ w₂.asIdeal := hcop.symm ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1_mem
  refine ⟨b, ?_⟩
  have ha_lt : ‖ιₚ (PlaceEmbedding.Φ i (algebraMap P.F (P.E s) (a : P.F)))‖ < 1 :=
    (mem_placeOfEmb ..).1 ha
  have hb_lt : ‖ιₚ (star (PlaceEmbedding.Φ j (algebraMap P.F (P.E s) (b : P.F))))‖ < 1 := by
    have hb' : star b ∈ (placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ j).comp (algebraMap P.F (P.E s))))).asIdeal :=
      (mem_star_place ..).1 hb
    have hlt := (mem_placeOfEmb ..).1 hb'
    change ‖ιₚ (PlaceEmbedding.Φ j (algebraMap P.F (P.E s) (star (b : P.F))))‖ < 1 at hlt
    have hmap_star : PlaceEmbedding.Φ j (algebraMap P.F (P.E s) (star (b : P.F))) =
        star (PlaceEmbedding.Φ j (algebraMap P.F (P.E s) (b : P.F))) := by
      rw [← RingHom.comp_apply, map_star_complex]
      rfl
    rwa [hmap_star] at hlt
  have hsub_eq :
      ιₚ (PlaceEmbedding.Φ i (algebraMap P.F (P.E s) (b : P.F))) -
          ιₚ (star (PlaceEmbedding.Φ j (algebraMap P.F (P.E s) (b : P.F)))) =
        1 - (ιₚ (PlaceEmbedding.Φ i (algebraMap P.F (P.E s) (a : P.F))) +
          ιₚ (star (PlaceEmbedding.Φ j (algebraMap P.F (P.E s) (b : P.F))))) := by
    have habC : ιₚ (PlaceEmbedding.Φ i (algebraMap P.F (P.E s) (a : P.F))) +
        ιₚ (PlaceEmbedding.Φ i (algebraMap P.F (P.E s) (b : P.F))) = 1 := by
      have h1 := congrArg (fun x : 𝓞 P.F ↦ ιₚ (PlaceEmbedding.Φ i (algebraMap P.F (P.E s) (x : P.F)))) hab
      simpa only [Subring.coe_add, map_add, map_one] using h1
    linear_combination habC
  set z : ℂ_[p] := ιₚ (PlaceEmbedding.Φ i (algebraMap P.F (P.E s) (a : P.F))) +
      ιₚ (star (PlaceEmbedding.Φ j (algebraMap P.F (P.E s) (b : P.F))))
  have hsmall : ‖z‖ < 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha_lt hb_lt)
  rw [hsub_eq]
  apply le_antisymm
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_one.le) (by rw [norm_neg]; exact hsmall.le))
  · have h1le : (1 : ℝ) ≤ max ‖(1 : ℂ_[p]) - z‖ ‖z‖ := by
      have hsum : (1 : ℂ_[p]) = (1 - z) + z := by ring
      calc (1 : ℝ) = ‖(1 : ℂ_[p])‖ := norm_one.symm
        _ = ‖(1 - z) + z‖ := congrArg norm hsum
        _ ≤ max ‖(1 : ℂ_[p]) - z‖ ‖z‖ := IsUltrametricDist.norm_add_le_max _ _
    rcases le_max_iff.1 h1le with h | h
    · exact h
    · exact absurd h (not_le.2 hsmall)

/-- **Unconditional `D = 1` Hessian integrality at EVERY `F`-ordinary reading (even when
`p ∣ discr k`!):** combines `exists_rosati_unit_gap_of_ordinaryF` with
`MarkedFrame.SmoothChart.norm_adjoint_mul_hessian_le_one` to bound
`‖constantCoeff (MarkedFrame.hessian f i j)‖ ≤ 1` directly without `P.markedDiscrClearer`. -/
theorem norm_constantCoeff_hessian_le_one_of_ordinaryF (P : Parameters k) {s p : ℕ}
    [Fact p.Prime] [PadicPlace p]
    (hord : ∀ τ₁ τ₂ : P.Φ s,
      star (placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₁).comp (algebraMap P.F (P.E s))))) ≠
        placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₂).comp (algebraMap P.F (P.E s)))))
    {f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ}
    (hadj : ∀ b : 𝓞 (P.E s), (MarkedFrame.SmoothChart.maximal p _).unitMem
      (MarkedFrame.poincare f (fun i ↦ ιₚ (PlaceEmbedding.Φ i.1 (b : P.E s))) 1 /
        MarkedFrame.poincare f 1 (fun i ↦ ιₚ (PlaceEmbedding.Φ i.1 ((star b : 𝓞 (P.E s)) : P.E s)))))
    (i j : P.Φ s × Unit) :
    ‖constantCoeff (MarkedFrame.hessian f i j)‖ ≤ 1 := by
  obtain ⟨b, hb⟩ := P.exists_rosati_unit_gap_of_ordinaryF hord i.1 j.1
  let v : 𝓞 (P.E s) := ⟨algebraMap P.F (P.E s) (b : P.F),
    b.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ P.F (P.E s))⟩
  have h := (MarkedFrame.SmoothChart.maximal p _).norm_adjoint_mul_hessian_le_one f _ _ (hadj v) i j
  change ‖constantCoeff (MarkedFrame.hessian f i j) *
      (ιₚ (PlaceEmbedding.Φ i.1 (algebraMap P.F (P.E s) (b : P.F))) -
        ιₚ (PlaceEmbedding.Φ j.1 (star (algebraMap P.F (P.E s) (b : P.F)))))‖ ≤ 1 at h
  rw [map_star_complex (PlaceEmbedding.Φ j.1), norm_mul, hb, mul_one] at h
  exact h

open CategoryTheory AlgebraicGeometry Space Variety MarkedFrame in
/-- **Literal `D = 1` `IntegralFrameFactorization` at ANY `F`-ordinary reading (even when
`p ∣ discr k`!):** combines `norm_constantCoeff_hessian_le_one_of_ordinaryF` with
`centeredHessian_mem_of_trace_one` and `hasSmoothMarkedTranslates_of_cm_chart` at `δ = 1`,
eliminating `P.markedDiscrClearer` completely at ordinary readings. -/
def integralFrameFactorization_one_of_ordinaryF (P : Parameters k) {s p : ℕ}
    [Fact p.Prime] [PadicPlace p]
    (hord : ∀ τ₁ τ₂ : P.Φ s,
      star (placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₁).comp (algebraMap P.F (P.E s))))) ≠
        placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₂).comp (algebraMap P.F (P.E s)))))
    {O κ ι Y : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A] {U : Uniformisation A (P.Φ s × Unit → ℂ)} {L : LineBundle A.left κ}
    [Finite ι] [Fintype Y] {q : ℕ} {t : P.Φ s → ℂ} {f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ}
    (C : ClearedThetaChart (stdSpace (P.E s) Unit) (intVacuum (stdSpace (P.E s) Unit)) U L q t f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hpar : L.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hq : p.Coprime q) (hqO : IsUnit (q : O)) (hemb : C.line.IsProjEmbedding A.hom)
    (hnorm : ‖constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p])‖ ≤ 1)
    (hadj : ∀ b : 𝓞 (P.E s), (SmoothChart.maximal p _).unitMem
      (poincare f (fun i ↦ ιₚ (PlaceEmbedding.Φ i.1 (b : P.E s))) 1 /
        poincare f 1 (fun i ↦ ιₚ (PlaceEmbedding.Φ i.1 ((star b : 𝓞 (P.E s)) : P.E s)))))
    (x : Unit → 𝔸f (P.E s)) (hx : x ∈ integralAfter (1 : 𝓞 (P.E s)) (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal)) :
    IntegralFrameFactorization (((stdSpace (P.E s) Unit).jetSeriesPi
      (markedDerivativeScale t 1 1)
      ((stdSpace (P.E s) Unit).finHeisenbergOp x (intVacuum (stdSpace (P.E s) Unit)))).map ιₚ) := by
  apply Classical.choice
  let W := stdSpace (P.E s) Unit
  let χ (i : P.Φ s × Unit) := ιₚ.comp (PlaceEmbedding.Φ i.1)
  let act (b : 𝓞 (P.E s)) (i : P.Φ s × Unit) := χ i (b : P.E s)
  have hb (b : 𝓞 (P.E s)) (i) : ‖act b i‖ ≤ 1 := norm_ringOfIntegers_le (χ i) b
  obtain ⟨ω, htrace, hn⟩ := HasPrimitiveRoot5040.exists_add_star_eq_one_mul_star_eq_two (E := P.E s)
  have ht : act ω + act (star ω) = 1 := by
    funext i
    exact (map_add ((χ i).comp (algebraMap (𝓞 (P.E s)) (P.E s))) _ _).symm.trans (by rw [htrace, map_one]; rfl)
  have hm : act ω * act (star ω) = 2 := by
    funext i
    exact (map_mul ((χ i).comp (algebraMap (𝓞 (P.E s)) (P.E s))) _ _).symm.trans (by rw [hn, map_ofNat]; rfl)
  obtain ⟨r, hr, hr1⟩ := exists_norm_one_rotation (E := P.E s)
  have hvac : W.entireTheta (intVacuum W) = P.vacuumScale s • W.entireTheta W.vacElem := by
    rw [intVacuum, Fintype.card_unique, pow_one, ← W.entireThetaHom_apply, map_smul, W.entireThetaHom_apply]
  have hθ : IsThetaFunction (idealLattice (P.E s) Unit) (W.entireTheta (intVacuum W)) :=
    W.isThetaFunction_iff.mpr ⟨_, hvac.symm⟩
  have hne : W.entireTheta (intVacuum W) ≠ 0 := by
    rw [hvac]
    exact smul_ne_zero (P.vacuumScale_ne_zero s) W.entireTheta_vacElem_ne_zero
  have hrot := C.rotation_mem hc hi hΛ hq hqO hemb hpar hθ hne r hr
  have hgrad : ∀ i, ‖constantCoeff (gradient f i)‖ ≤ 1 :=
    (SmoothChart.maximal p _).norm_gradient_le_one_of_rotation f χ r hr1 hrot
  have hhess_mem (i j : P.Φ s × Unit) : hessian f i j ∈ (SmoothChart.maximal p _).ring := by
    have hω := hadj ω
    have hs := hadj (star ω)
    rw [star_star] at hs
    have hcent := centeredHessian_mem_of_trace_one (SmoothChart.maximal p _) f (act ω) (act (star ω))
      (hb _) (hb _) ht hm hω hs i j
    have hc_mem : (MvPowerSeries.C (constantCoeff (hessian f i j)) :
          MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ∈ (SmoothChart.maximal p (P.Φ s × Unit)).ring :=
      (SmoothChart.maximal p (P.Φ s × Unit)).const_mem _
        (P.norm_constantCoeff_hessian_le_one_of_ordinaryF hord hadj i j)
    simpa only [sub_add_cancel] using (SmoothChart.maximal p (P.Φ s × Unit)).ring.add_mem hcent hc_mem
  obtain ⟨H, hH_mem, h1⟩ := hasSmoothMarkedTranslates_of_cm_chart W C hc hi hΛ hpar he hq
    (δ := 1) one_ne_zero (fun x y ↦ by simp) x hx
  have hH_eq : (W.jetSeriesPi (markedDerivativeScale t 1 1) (W.finHeisenbergOp x (intVacuum W))).map ιₚ =
      (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) * H := by
    have hscale_eq : markedDerivativeScale t 1 1 =
        fun τ ↦ PlaceEmbedding.Φ τ (star ((1 : 𝓞 (P.E s)) : P.E s)) * t τ := by
      ext τ; simp [markedDerivativeScale]
    have hres1 : rescale (fun i : P.Φ s × Unit ↦ ιₚ (PlaceEmbedding.Φ i.1 (star ((1 : 𝓞 (P.E s)) : P.E s))))
        (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) := by
      have h1fn : (fun i : P.Φ s × Unit ↦ ιₚ (PlaceEmbedding.Φ i.1 (star ((1 : 𝓞 (P.E s)) : P.E s)))) = 1 := by
        ext i; simp
      rw [h1fn, rescale_one, RingHom.id_apply]
    rw [hscale_eq]
    simpa only [hres1] using h1
  exact
    ⟨{ smooth := (SmoothChart.maximal p _).ring
       eval_integral := (SmoothChart.maximal p _).eval_integral
       deriv_mem := (SmoothChart.maximal p _).deriv_mem
       frame := (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p])
       factor := H
       logGradient := gradient f
       factor_mem := hH_mem
       eq_mul := hH_eq
       frame_integral := hnorm
       gradient_integral := hgrad
       frame_deriv := fun i ↦ pderiv_eq_mul_gradient f i
       hessian_mem := fun i j ↦ hhess_mem i j }⟩

open CategoryTheory AlgebraicGeometry Space Variety MarkedFrame in
/-- **Literal `D = 1` rank-one derivative integrality at ANY `F`-ordinary reading (even when
`p ∣ discr k`!):** `IntegralMarkedTranslateDerivatives (p := p) (stdSpace (P.E s) Unit) t 1 1`. -/
theorem integralMarkedTranslateDerivatives_one_of_ordinaryF (P : Parameters k) {s p : ℕ}
    [Fact p.Prime] [PadicPlace p]
    (hord : ∀ τ₁ τ₂ : P.Φ s,
      star (placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₁).comp (algebraMap P.F (P.E s))))) ≠
        placeOfEmb (ιₚ.comp ((PlaceEmbedding.Φ τ₂).comp (algebraMap P.F (P.E s)))))
    {O κ ι Y : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A] {U : Uniformisation A (P.Φ s × Unit → ℂ)} {L : LineBundle A.left κ}
    [Finite ι] [Fintype Y] {q : ℕ} {t : P.Φ s → ℂ} {f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ}
    (C : ClearedThetaChart (stdSpace (P.E s) Unit) (intVacuum (stdSpace (P.E s) Unit)) U L q t f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hpar : L.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hq : p.Coprime q) (hqO : IsUnit (q : O)) (hemb : C.line.IsProjEmbedding A.hom)
    (hnorm : ‖constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p])‖ ≤ 1)
    (hadj : ∀ b : 𝓞 (P.E s), (SmoothChart.maximal p _).unitMem
      (poincare f (fun i ↦ ιₚ (PlaceEmbedding.Φ i.1 (b : P.E s))) 1 /
        poincare f 1 (fun i ↦ ιₚ (PlaceEmbedding.Φ i.1 ((star b : 𝓞 (P.E s)) : P.E s))))) :
    IntegralMarkedTranslateDerivatives (p := p) (stdSpace (P.E s) Unit) t 1 1 := by
  intro x hx α
  have hfac := P.integralFrameFactorization_one_of_ordinaryF hord C hc hi hΛ hpar he hq hqO hemb
    hnorm hadj x hx
  have hjet := hfac.norm_jet_le_one (φ := (valRingCp p).subtype) (fun a ↦ a.property)
    (MvPolynomial.monomial α (1 : valRingCp p))
  rw [New.map_jet]
  simpa only [MvPolynomial.map_monomial, map_one] using hjet

/-- **All-rank zero-weight Schur-jet bound directly from `D = 1` rank-one derivative integrality:**
at ANY `F`-ordinary reading (including every ordinary reading above `p ∣ discr k`!),
`IntegralMarkedTranslateDerivatives (stdSpace (P.E s) Unit) t 1 1` (supplied by
`integralMarkedTranslateDerivatives_one_of_ordinaryF`) gives
`‖ιₚ (schurJet κ (V.jetSeriesPi (fun τ ↦ c τ * t τ) f) i' i)‖ ≤ (p : ℝ) ^ (diagramDigitSumLoss p κ (card n'))`
for every rank `(n, n')`, every `f ∈ P.standardData V 1`, and every `p`-integral multiplier `c` —
completely discharging the ordinary-reading case at `p ∣ discr k` with ZERO split-wild Cartier
certificate needed. -/
theorem norm_schurJet_le_diagramDigitSumLoss_of_rankOne_one (P : Parameters k) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] {t : P.Φ s → ℂ}
    (h₁ : IntegralMarkedTranslateDerivatives (p := p) (stdSpace (P.E s) Unit) t 1 1)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
        (fun τ ↦ c τ * t τ) f) i' i)‖ ≤
      (p : ℝ) ^ (diagramDigitSumLoss p κ (Fintype.card n') : ℝ) := by
  let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  have h_le_one : ‖ιₚ (schurJet κ (V.jetSeriesPi t f) i' i)‖ ≤ 1 := by
    let Q : MvPolynomial (P.Φ s × n' × n) embValRing :=
      schur κ (fun τ ↦ Matrix.of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i
    have hjet := norm_jet_rescale_le_one_of_rankOne V (δF := 1) (D := 1)
      (by simpa only [map_one] using h₁) (by simpa only [map_one] using hf) Q
    have hres1 : MvPowerSeries.rescale (fun _ : P.Φ s × n' × n ↦ ((1 : ℕ) : ℂ_[p]))
        ((V.jetSeriesPi (fun τ ↦ PlaceEmbedding.Φ τ (star (algebraMap P.F (P.E s) ((1 : 𝓞 P.F) : P.F))) * t τ) f).map ιₚ) =
        (V.jetSeriesPi t f).map ιₚ := by
      have hscale : (fun τ : P.Φ s ↦ PlaceEmbedding.Φ τ (star (algebraMap P.F (P.E s) ((1 : 𝓞 P.F) : P.F))) * t τ) = t := by
        ext τ; simp
      rw [hscale]
      simp only [Nat.cast_one]
      change MvPowerSeries.rescale (1 : P.Φ s × n' × n → ℂ_[p]) _ = _
      rw [rescale_one, RingHom.id_apply]
    have h_map : Q.map (ιₚ.comp embValRing.subtype) =
        schur κ (fun τ ↦ Matrix.of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i := by
      simp [Q, map_schur hκ]
    have h_entry : ιₚ (schurJet κ (V.jetSeriesPi t f) i' i) =
        jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype)) ((V.jetSeriesPi t f).map ιₚ) := by
      have hmap (F : MvPowerSeries (P.Φ s × n' × n) ℂ) :
          ιₚ (schurJet κ F i' i) = schurJet κ (F.map ιₚ) i' i := by
        simp [schurJet, map_jet, map_schur hκ]
      rw [hmap, h_map]
      simp [schurJet]
    rw [hres1, ← h_entry] at hjet
    exact hjet
  have h_c_prod : ‖∏ τ : P.Φ s, ιₚ (c τ) ^ boxesAt κ (Fintype.card n') τ‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc τ)
  have h_scaled : ‖ιₚ (schurJet κ (V.jetSeriesPi (fun τ ↦ c τ * t τ) f) i' i)‖ ≤ 1 := by
    rw [V.jetSeriesPi_mul_eq_rescale, schurJet_rescale_pi hκ, Matrix.smul_apply, smul_eq_mul,
      map_mul, norm_mul, map_prod]
    simp only [map_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) h_c_prod).trans h_le_one
  have h_nn : (0 : ℝ) ≤ diagramDigitSumLoss p κ (Fintype.card n') :=
    (polyDigitSumLoss_nonneg _).trans (polyDigitSumLoss_columnDetProd_le_diagramDigitSumLoss (p := p) i')
  exact h_scaled.trans (Real.one_le_rpow (by exact_mod_cast hp.out.one_le) h_nn)

/-- **Frobenius-coset shift identity for `P.exitFractionAt` at ANY prime `p` (including ramified
primes `p ∣ discr k`!):**
if `g₁ ∈ frobCoset (padicEmbOfPlace (galoisClosureC P.F)) m` preserves the upper half-plane sign of
`P.rootNegDelta ς` (`0 < (g₁ (P.rootNegDelta ς) : ℂ).im`), then for EVERY `n > 0`:
`P.exitFractionAt p (n + m) ς w = P.exitFractionAt p n (P.galActPlace g₁ ς) w`. -/
theorem exitFractionAt_add_of_mem_frobCoset_im_pos (P : Parameters k) {p m n : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hn : 0 < n) (ς : InfinitePlace k)
    {g₁ : Gal(galoisClosureC P.F / ℚ)}
    (hg₁ : g₁ ∈ frobCoset (padicEmbOfPlace (galoisClosureC P.F) (p := p)) m)
    (hpos : 0 < (g₁ (P.rootNegDelta ς) : ℂ).im) :
    P.exitFractionAt p (n + m) ς (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) =
      P.exitFractionAt p n (P.galActPlace g₁ ς) (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) := by
  let L := galoisClosureC P.F
  let φ : L →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace L
  have hw := P.primeBelow_realPlaceGaloisClosureC_eq (p := p)
  have hg₁_eq : g₁ (P.rootNegDelta ς) = P.rootNegDelta (P.galActPlace g₁ ς) := by
    have hsq : (g₁ (P.rootNegDelta ς)) ^ 2 = (P.rootNegDelta (P.galActPlace g₁ ς)) ^ 2 := by
      rw [← map_pow, P.rootNegDelta_sq, map_neg, P.rootNegDelta_sq]
      congr 1
      apply Subtype.ext
      change (g₁ (P.galoisInclK (toGaloisClosureC k ς.embedding (P.δ : k))) : ℂ) =
        (P.galActPlace g₁ ς).embedding (P.δ : k)
      rw [P.galActPlace_embedding]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · exfalso
      have him := congrArg (fun z : L ↦ (z : ℂ).im) h
      simp only [IntermediateField.coe_neg, Complex.neg_im] at him
      linarith [P.rootNegDelta_im_pos (P.galActPlace g₁ ς)]
  rw [← hw, P.exitFractionAt_eq_of_emb (by omega) ς φ, P.exitFractionAt_eq_of_emb hn.ne' (P.galActPlace g₁ ς) φ,
    card_frobCoset, card_frobCoset]
  congr 1
  norm_cast
  refine Finset.card_bij (fun g _ ↦ g * g₁⁻¹) ?_ ?_ ?_
  · intro g hg
    obtain ⟨hg_cos, hg_lt⟩ := Finset.mem_filter.1 hg
    rw [Finset.mem_filter]
    refine ⟨(mem_frobCoset_add_iff_mul_inv hg₁).1 hg_cos, ?_⟩
    have hact : (g * g₁⁻¹) (P.rootNegDelta (P.galActPlace g₁ ς)) = g (P.rootNegDelta ς) := by
      rw [← hg₁_eq]
      change g (g₁.symm (g₁ (P.rootNegDelta ς))) = g (P.rootNegDelta ς)
      rw [g₁.symm_apply_apply]
    rwa [hact]
  · intro a _ b _ hab
    exact mul_right_cancel hab
  · intro g' hg'
    obtain ⟨hg'_cos, hg'_lt⟩ := Finset.mem_filter.1 hg'
    refine ⟨g' * g₁, ?_, mul_inv_cancel_right g' g₁⟩
    rw [Finset.mem_filter]
    refine ⟨(mem_frobCoset_add_iff_mul_inv hg₁).2 (by simpa only [mul_inv_cancel_right] using hg'_cos), ?_⟩
    have hact : (g' * g₁) (P.rootNegDelta ς) = g' (P.rootNegDelta (P.galActPlace g₁ ς)) := by
      change g' (g₁ (P.rootNegDelta ς)) = _; rw [hg₁_eq]
    rwa [hact]

/-- **Universal ramified + inert CM-Cartier balance identity for `P.splitWildExitGain` at EVERY
prime `p` (including `p ∣ discr k`, `p = 2`, and `p = P.d`!):**
if `m > 0`, `P.exitFractionAt p i (P.placeRow s τ) w = 1` for all `0 < i < m`, and
`g₁ ∈ frobCoset φ m` satisfies `0 < (g₁ (P.rootNegDelta (P.placeRow s τ)) : ℂ).im` with
`P.placeRow s τ' = P.galActPlace g₁ (P.placeRow s τ)`, then:
`P.exitFractionAt p m (P.placeRow s τ) w + p ^ m * (1 / (p - 1) - P.splitWildExitGain s p τ) = 1 + (1 / (p - 1) - P.splitWildExitGain s p τ')`.
Unifies unramified `CMCartier` (`exitFractionAt = 0`), ramified 1-dim `[√5](X) = √5 X + X^5`
(`exitFractionAt = 1/2`), ramified+inert `1 / (e_q (p^{f_q} - 1))`, and ordinary `𝔾̂_m`! -/
theorem exitFractionAt_add_pow_mul_splitWildExitRadius (P : Parameters k) {s p m : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hm : 0 < m) (τ τ' : P.Φ s)
    {g₁ : Gal(galoisClosureC P.F / ℚ)}
    (hg₁ : g₁ ∈ frobCoset (padicEmbOfPlace (galoisClosureC P.F) (p := p)) m)
    (hpos : 0 < (g₁ (P.rootNegDelta (P.placeRow s τ)) : ℂ).im)
    (hrow : P.placeRow s τ' = P.galActPlace g₁ (P.placeRow s τ))
    (hskip : ∀ i : ℕ, 0 < i → i < m →
      P.exitFractionAt p i (P.placeRow s τ) (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) = 1) :
    let w := primeBelow (realPlaceGaloisClosureC P.F) (p := p)
    P.exitFractionAt p m (P.placeRow s τ) w +
      (p : ℝ) ^ m * (1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ : ℝ)) =
      1 + (1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ' : ℝ)) := by
  intro w
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have h_geom : Summable fun n : ℕ ↦ (p : ℝ)⁻¹ ^ n :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  let f (e : ℕ) : ℝ := if 0 < e then (1 - P.exitFractionAt p e (P.placeRow s τ) w) * (p : ℝ)⁻¹ ^ e else 0
  have hf_summ : Summable f :=
    h_geom.of_nonneg_of_le
      (fun e ↦ by dsimp only [f]; split_ifs; exact mul_nonneg (sub_nonneg.2 (P.exitFractionAt_le_one ..)) (by positivity); exact le_rfl)
      (fun e ↦ by
        dsimp only [f]
        split_ifs
        · exact mul_le_of_le_one_left (by positivity) (by linarith [P.exitFractionAt_nonneg p e (P.placeRow s τ) w])
        · positivity)
  have hsplit := hf_summ.sum_add_tsum_nat_add (m + 1)
  have hfin : ∑ e ∈ range (m + 1), f e = (1 - P.exitFractionAt p m (P.placeRow s τ) w) * (p : ℝ)⁻¹ ^ m := by
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.2 (Nat.lt_succ_self m))]
    · simp only [f, hm, ↓reduceIte]
    · intro e he hne
      have he_lt : e < m := by have := Finset.mem_range.1 he; omega
      dsimp only [f]
      by_cases hep : 0 < e
      · rw [ite_eq_left hep, hskip e hep he_lt, sub_self, zero_mul]
      · rw [ite_eq_right hep]
  have htail : (∑' n : ℕ, f (n + (m + 1))) =
      (p : ℝ)⁻¹ ^ m * (1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ' : ℝ)) := by
    rw [P.splitWildExitExponent_eq_tsum s p τ', ← tsum_mul_left]
    conv_rhs => rw [← Nat.succ_injective.tsum_eq (fun n hn ↦ by cases n <;> simp_all)]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]
    have hpos1 : 0 < n + (m + 1) := by omega
    have hpos2 : 0 < n + 1 := Nat.succ_pos n
    rw [ite_eq_left hpos1, ite_eq_left hpos2, show n + (m + 1) = (n + 1) + m by omega,
      P.exitFractionAt_add_of_mem_frobCoset_im_pos hpos2 (P.placeRow s τ) hg₁ hpos, ← hrow]
    change (1 - P.exitFractionAt p (n + 1) (P.placeRow s τ') w) * (p : ℝ)⁻¹ ^ (n + 1 + m) =
      (p : ℝ)⁻¹ ^ m * ((1 - P.exitFractionAt p (n + 1) (P.placeRow s τ') w) * (p : ℝ)⁻¹ ^ (n + 1))
    rw [pow_add]
    ring
  rw [P.splitWildExitExponent_eq_tsum s p τ]
  change P.exitFractionAt p m (P.placeRow s τ) w + (p : ℝ) ^ m * (∑' e, f e) = _
  rw [← hsplit, hfin, htail, mul_add]
  have hcancel : (p : ℝ) ^ m * (p : ℝ)⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow]
  have h1 : (p : ℝ) ^ m * ((1 - P.exitFractionAt p m (P.placeRow s τ) w) * (p : ℝ)⁻¹ ^ m) =
      1 - P.exitFractionAt p m (P.placeRow s τ) w := by
    calc _ = ((p : ℝ) ^ m * (p : ℝ)⁻¹ ^ m) * (1 - P.exitFractionAt p m (P.placeRow s τ) w) := by ring
      _ = 1 - P.exitFractionAt p m (P.placeRow s τ) w := by rw [hcancel, one_mul]
  have h2 : (p : ℝ) ^ m * ((p : ℝ)⁻¹ ^ m * (1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ' : ℝ))) =
      1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p τ' : ℝ) := by
    rw [← mul_assoc, hcancel, one_mul]
  rw [h1, h2]
  ring

end Parameters

end New

namespace ERH

open New New.Raynaud NumberField MvPowerSeries

/-- **Universal ALL-PRIME (unramified + ramified + dyadic) CM-Cartier polydisc integrality
theorem on `P.splitWildExitGain`:**
for EVERY prime `p` (including `p ∣ discr k` and `p = 2`) and EVERY `[PadicPlace p]`, let
`r(u) := 1 / (p - 1) - P.splitWildExitGain s p u.1` be the exact complementary exit-fraction radius.
If `Y : (P.Φ s × Unit) → MvPowerSeries (P.Φ s × Unit) ℂ_[p]` satisfies `Y(0) = 0`, `r`-respecting
linear tangent, and `Y_z(p Z) = p Y_z(Z) + Q_z(Y(Z))` where every nonzero term `d` of `Q_z`
satisfies the universal Cartier balance inequality
`‖coeff d (Q z)‖ * p ^ (-∑_u d u * r u) ≤ p ^ (-(1 + r z))`
(satisfied with **equality** by EVERY ramified+inert Frobenius leading term `c • Y_{z'}^{p^m}` with
`‖c‖ = p ^ (-exitFractionAt p m)` via `exitFractionAt_add_pow_mul_splitWildExitRadius`, AND by
every `p`-divisible term of weight `≥ r z`), then EVERY `Y z` is integral on the exact
`P.exists_splitWildExitScale` polydisc! -/
theorem integralCoeffs_of_splitWildExitCartier
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (Y : P.Φ s × Unit → MvPowerSeries (P.Φ s × Unit) ℂ_[p])
    (hY0 : ∀ z, constantCoeff (Y z) = 0)
    (hYlin_norm : ∀ z w, ‖coeff (Finsupp.single w 1) (Y z)‖ ≤ 1)
    (hYlin_rad : ∀ z w, coeff (Finsupp.single w 1) (Y z) ≠ 0 →
      (1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p z.1 : ℝ)) ≤
        (1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p w.1 : ℝ)))
    (Q : P.Φ s × Unit → MvPowerSeries (P.Φ s × Unit) (valRingCp p))
    (hQ_low : ∀ z (d : P.Φ s × Unit →₀ ℕ), d.degree < 2 → coeff d (Q z) = 0)
    (hfe : ∀ z, rescale (fun _ ↦ (p : ℂ_[p])) (Y z) =
      (p : ℂ_[p]) • Y z + (seriesToCp (Q z)).subst Y)
    (hbalance : ∀ z (d : P.Φ s × Unit →₀ ℕ), 2 ≤ d.degree → coeff d (Q z) ≠ 0 →
      let r := fun u : P.Φ s × Unit ↦ 1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p u.1 : ℝ)
      ‖((coeff d (Q z) : valRingCp p) : ℂ_[p])‖ * (p : ℝ) ^ (-d.sum (fun u n ↦ (n : ℝ) * r u)) ≤
        (p : ℝ) ^ (-(1 + r z)))
    (z : P.Φ s × Unit) :
    WildThetaDisc.IntegralCoeffs
      ((Y z).rescale (fun u ↦ (P.exists_splitWildExitScale s p u.1).choose)) := by
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hp_ne : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let t (u : P.Φ s × Unit) : ℂ_[p] := (P.exists_splitWildExitScale s p u.1).choose
  let r (u : P.Φ s × Unit) : ℝ := 1 / ((p : ℝ) - 1) - (P.splitWildExitGain s p u.1 : ℝ)
  have ht_norm (u : P.Φ s × Unit) : ‖t u‖ = (p : ℝ) ^ (-r u) :=
    (P.exists_splitWildExitScale s p u.1).choose_spec
  have ht_ne (u : P.Φ s × Unit) : t u ≠ 0 := by
    intro h0; have h := ht_norm u; rw [h0, norm_zero] at h
    exact (Real.rpow_pos_of_pos hp0 _).ne' h.symm
  have hr_nn (u : P.Φ s × Unit) : 0 ≤ r u := by
    have hq : (0 : ℚ) ≤ 1 / ((p : ℚ) - 1) - P.splitWildExitGain s p u.1 := by
      have hlb := P.inv_frobCoset_le_splitWildExitExponent s p u.1
      have hpos : (0 : ℚ) ≤ 1 / ((Fintype.card (inertiaSubgroup (padicEmbOfPlace (galoisClosureC P.F) (p := p))) : ℚ) *
          ((p : ℚ) ^ orderOf (frobAtEmb (padicEmbOfPlace (galoisClosureC P.F) (p := p))) - 1)) := by
        apply div_nonneg zero_le_one
        apply mul_nonneg (Nat.cast_nonneg _)
        exact sub_nonneg.2 (one_le_pow₀ (by exact_mod_cast hp.out.one_le))
      exact hpos.trans hlb
    dsimp only [r]
    exact_mod_cast hq
  have ht_le_one (u : P.Φ s × Unit) : ‖t u‖ ≤ 1 := by
    rw [ht_norm]
    calc (p : ℝ) ^ (-r u) ≤ (p : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le (neg_nonpos.2 (hr_nn u))
      _ = 1 := Real.rpow_zero _
  let c (u : P.Φ s × Unit) : ℂ_[p] := (p : ℂ_[p]) * t u
  have hc_ne (u : P.Φ s × Unit) : c u ≠ 0 := mul_ne_zero hp_ne (ht_ne u)
  let W (u : P.Φ s × Unit) : MvPowerSeries (P.Φ s × Unit) ℂ_[p] := (seriesToCp (Q u)).rescale t
  have hW_bound (u : P.Φ s × Unit) (d : P.Φ s × Unit →₀ ℕ) : ‖coeff d (W u)‖ ≤ ‖c u‖ := by
    by_cases hcz : coeff d (Q u) = 0
    · dsimp only [W]; rw [coeff_rescale]
      change ‖_ * ((coeff d (Q u) : valRingCp p) : ℂ_[p])‖ ≤ _
      rw [hcz, Subring.coe_zero, mul_zero, norm_zero]
      exact norm_nonneg _
    have hd2 : 2 ≤ d.degree := by by_contra hlt; exact hcz (hQ_low u d (by omega))
    have hprod_t :
        ‖d.prod (fun j n ↦ t j ^ n)‖ = (p : ℝ) ^ (-d.sum (fun j n ↦ (n : ℝ) * r j)) := by
      rw [Finsupp.prod, norm_prod, Finsupp.sum, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp0]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [norm_pow, ht_norm, ← Real.rpow_mul_natCast hp0.le]; congr 1; ring
    dsimp only [W, c]
    rw [coeff_rescale, norm_mul, hprod_t, mul_comm, norm_mul, norm_p_eq_inv, ht_norm,
      ← Real.rpow_neg_one, ← Real.rpow_add hp0, show (-1 : ℝ) + -r u = -(1 + r u) by ring]
    exact hbalance u d hd2 hcz
  let N (u : P.Φ s × Unit) : MvPowerSeries (P.Φ s × Unit) (valRingCp p) := fun d ↦
    ⟨coeff d (W u) / c u, by
      change ‖_ / _‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.2 (hc_ne u))]
      exact hW_bound u d⟩
  have hN_low (u : P.Φ s × Unit) (d : P.Φ s × Unit →₀ ℕ) (hd : d.degree < 2) : coeff d (N u) = 0 := by
    apply Subtype.ext
    change coeff d (W u) / c u = 0
    have h0 : coeff d (W u) = 0 := by
      dsimp only [W]; rw [coeff_rescale]
      change _ * ((coeff d (Q u) : valRingCp p) : ℂ_[p]) = 0
      rw [hQ_low u d hd, Subring.coe_zero, mul_zero]
    rw [h0, zero_div]
  have hNc (u : P.Φ s × Unit) : seriesToCp (N u) = (c u)⁻¹ • W u := by
    ext d; rw [coeff_smul]; change coeff d (W u) / c u = _; rw [div_eq_inv_mul]
  let Z (u : P.Φ s × Unit) : MvPowerSeries (P.Φ s × Unit) ℂ_[p] := (t u)⁻¹ • (Y u).rescale t
  have hZ0 (u : P.Φ s × Unit) : constantCoeff (Z u) = 0 := by
    dsimp only [Z]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply,
      Raynaud.constantCoeff_rescale_mv, hY0 u, mul_zero]
  have hZs : HasSubst Z := hasSubst_of_constantCoeff_zero hZ0
  have hZ1 (u : P.Φ s × Unit) (d : P.Φ s × Unit →₀ ℕ) (hd : d.degree ≤ 1) : ‖coeff d (Z u)‖ ≤ 1 := by
    by_cases h0 : d = 0
    · subst d; rw [coeff_zero_eq_constantCoeff_apply, hZ0 u, norm_zero]; exact zero_le_one
    obtain ⟨w, hw⟩ := Finsupp.ne_iff.1 h0
    obtain ⟨d', hd'⟩ : ∃ d', d = Finsupp.single w 1 + d' := exists_add_of_le
      (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (by simpa using hw)))
    have hd'0 : d'.degree = 0 := by rw [hd', map_add, Finsupp.degree_single] at hd; omega
    rw [d'.degree_eq_zero_iff.1 hd'0, add_zero] at hd'
    rw [hd']
    dsimp only [Z]
    rw [coeff_smul, coeff_rescale, Finsupp.prod_single_index (h := fun j n ↦ t j ^ n) (pow_zero _),
      pow_one, norm_mul, norm_inv, norm_mul]
    by_cases hcz : coeff (Finsupp.single w 1) (Y u) = 0
    · rw [hcz, norm_zero, mul_zero, mul_zero]; exact zero_le_one
    have htw : ‖t w‖ ≤ ‖t u‖ := by
      rw [ht_norm, ht_norm]
      exact Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg (hYlin_rad u w hcz))
    have hmul_le : ‖t w‖ * ‖coeff (Finsupp.single w 1) (Y u)‖ ≤ ‖t u‖ :=
      (mul_le_of_le_one_right (norm_nonneg _) (hYlin_norm u w)).trans htw
    calc ‖t u‖⁻¹ * (‖t w‖ * ‖coeff (Finsupp.single w 1) (Y u)‖)
        ≤ ‖t u‖⁻¹ * ‖t u‖ := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.2 (norm_nonneg _))
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 (ht_ne u))
  have hZfe (u : P.Φ s × Unit) :
      rescale (fun _ ↦ (p : ℂ_[p])) (Z u) = (p : ℂ_[p]) • (Z u + (seriesToCp (N u)).subst Z) := by
    have hYt (j : P.Φ s × Unit) : t j • Z j = (Y j).rescale t := by
      dsimp only [Z]; rw [smul_smul, mul_inv_cancel₀ (ht_ne j), one_smul]
    have hWsubst : (W u).subst Z = ((seriesToCp (Q u)).subst Y).rescale t := by
      dsimp only [W]
      rw [Raynaud.subst_rescale_eq t hZs, show (fun j ↦ t j • Z j) = fun j ↦ (Y j).rescale t from funext hYt,
        Raynaud.rescale_subst_eq t (hasSubst_of_constantCoeff_zero hY0)]
    have hres_comm : rescale (fun _ ↦ (p : ℂ_[p])) ((Y u).rescale t) =
        (rescale (fun _ ↦ (p : ℂ_[p])) (Y u)).rescale t := by
      rw [rescale_rescale, rescale_rescale, mul_comm]
    have hresZ : rescale (fun _ ↦ (p : ℂ_[p])) (Z u) =
        (t u)⁻¹ • (rescale (fun _ ↦ (p : ℂ_[p])) (Y u)).rescale t := by
      rw [← hres_comm]
      ext d
      dsimp only [Z]
      simp only [coeff_rescale, coeff_smul]
      ring
    have hres_smul : ((p : ℂ_[p]) • Y u).rescale t = (p : ℂ_[p]) • (Y u).rescale t := by
      ext d; rw [coeff_rescale, coeff_smul, coeff_smul, coeff_rescale]; ring
    rw [hresZ, hfe u, map_add, hres_smul, hNc, subst_smul hZs, hWsubst, smul_add, smul_add]
    simp only [Z, smul_smul]
    have hcoeff_eq : (t u)⁻¹ = (p : ℂ_[p]) * (c u)⁻¹ := by
      change (t u)⁻¹ = (p : ℂ_[p]) * ((p : ℂ_[p]) * t u)⁻¹
      field_simp [hp_ne, ht_ne u]
    rw [mul_comm (t u)⁻¹ (p : ℂ_[p]), ← hcoeff_eq]
  intro d
  have hZ_le := Raynaud.norm_coeff_le_one_of_functionalEquation N hN_low Z hZ0 hZ1 hZfe z d
  have hY_eq : coeff d ((Y z).rescale t) = t z * coeff d (Z z) := by
    dsimp only [Z]
    rw [coeff_smul, ← mul_assoc, mul_inv_cancel₀ (ht_ne z), one_mul]
  rw [hY_eq, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hZ_le).trans (ht_le_one z)

open New.MarkedFrame Space in
/-- **Zero-new-hypothesis `D = 1` rank-one derivative integrality at EVERY zero-gain (`F`-ordinary)
fixed-support reading (including ordinary readings above `p ∣ discr k`!) directly from
`M.HasMarkedEndpointSections (p := p) 1`:**
combines `splitWildExitGain_eq_zero_iff_ordinaryF`, `exists_rosati_unit_gap_of_ordinaryF`, and the
`Comparisons` / `HasSmoothMarkedTranslates` already packaged inside `HasMarkedEndpointSections 1`
(already live on `ERH.main_of_thetaModel_markedSections`) to discharge literal `D = 1`
`IntegralMarkedTranslateDerivatives` without `P.markedDiscrClearer`. -/
theorem ThetaModel.integralMarkedTranslateDerivatives_one_of_markedEndpointSections_of_splitWildExitGain_eq_zero
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (M : ThetaModel P s)
    (hp_q1 : p ∣ P.q₁ s) (h_marked : M.HasMarkedEndpointSections (p := p) 1)
    (hzero : ∀ τ : P.Φ s, P.splitWildExitGain s p τ = 0) :
    Parameters.IntegralMarkedTranslateDerivatives (p := p) (stdSpace (P.E s) Unit) M.s_upper 1 1 := by
  have hord := (P.splitWildExitGain_eq_zero_iff_ordinaryF (s := s) (p := p)).1 hzero
  rcases h_marked with ⟨hnq1, -⟩ | ⟨u, η, h1_eq, _, f, A, ⟨G⟩, hsec⟩
  · exact absurd hp_q1 hnq1
  -- Since `1 = u * η` in `𝓞 (P.E s)`, `η` (and `star η`) is a global unit!
  have hη_norm (τ : P.Φ s) : ‖ιₚ (PlaceEmbedding.Φ τ (star (η : P.E s)))‖ = 1 := by
    have hle1 : ‖ιₚ (PlaceEmbedding.Φ τ (star (η : P.E s)))‖ ≤ 1 :=
      norm_ringOfIntegers_le (ιₚ.comp (PlaceEmbedding.Φ τ)) (star η)
    have hle2 : ‖ιₚ (PlaceEmbedding.Φ τ (star (u : P.E s)))‖ ≤ 1 :=
      norm_ringOfIntegers_le (ιₚ.comp (PlaceEmbedding.Φ τ)) (star u)
    have hmul1 : ιₚ (PlaceEmbedding.Φ τ (star (u : P.E s))) *
        ιₚ (PlaceEmbedding.Φ τ (star (η : P.E s))) = 1 := by
      rw [← map_mul, ← map_mul, ← star_mul, show ((η : P.E s) * (u : P.E s)) = 1 by
        have := congrArg ((↑) : 𝓞 (P.E s) → P.E s) h1_eq
        simpa [mul_comm] using this.symm, star_one, map_one, map_one]
    have hnorm_mul : ‖ιₚ (PlaceEmbedding.Φ τ (star (u : P.E s)))‖ *
        ‖ιₚ (PlaceEmbedding.Φ τ (star (η : P.E s)))‖ = 1 := by
      rw [← norm_mul, hmul1, norm_one]
    nlinarith [norm_nonneg (ιₚ (PlaceEmbedding.Φ τ (star (u : P.E s)))),
      norm_nonneg (ιₚ (PlaceEmbedding.Φ τ (star (η : P.E s))))]
  let W := stdSpace (P.E s) Unit
  let B := G.cubeChart.restrict (Function.Embedding.sectR (0 : Fin 3) (P.Φ s × Unit))
  have hlin : ∀ i, ‖constantCoeff (gradient f i)‖ ≤ 1 := by
    obtain ⟨r, hunit, hrot⟩ := G.rotation
    exact G.singleChart.norm_gradient_le_one_of_rotation f (fun i ↦ ιₚ.comp (PlaceEmbedding.Φ i.1)) r hunit hrot
  have hcent : ∀ i j, hessian f i j - MvPowerSeries.C (constantCoeff (hessian f i j)) ∈ B.ring :=
    B.centeredHessian_mem G.cubeChart (fun g hg ↦ ⟨g, hg, rfl⟩) f G.cubeUnit G.cube_eq G.cube_integral
  have hhess_const (i j : P.Φ s × Unit) : ‖constantCoeff (hessian f i j)‖ ≤ 1 := by
    obtain ⟨b, hb⟩ := P.exists_rosati_unit_gap_of_ordinaryF hord i.1 j.1
    have h := G.pairChart.norm_adjoint_mul_hessian_le_one f _ _ (G.adjoint b) i j
    rw [norm_mul, hb, mul_one] at h
    exact h
  have hhess_B (i j : P.Φ s × Unit) : hessian f i j ∈ B.ring :=
    by simpa only [sub_add_cancel] using B.ring.add_mem (hcent i j) (B.const_mem _ (hhess_const i j))
  intro x hx α
  -- Since `η` is a unit, `integralAfter 1 = integralAfter η`.
  have hxη : x ∈ Parameters.integralAfter η (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal) := by
    intro i w hw
    have hηv : w.valuation (P.E s) (algebraMap (𝓞 (P.E s)) (P.E s) η) ≤ 1 :=
      w.valuation_le_one η
    have h1 : Valued.v (evalAt w (x i)) ≤ 1 := by simpa using hx i w hw
    have h2 : Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s)) (η : P.E s))) ≤ 1 := by
      simpa [RingOfIntegers.coe_eq_algebraMap] using hηv
    rw [map_mul, map_mul]
    exact (mul_le_mul' h2 h1).trans_eq (mul_one 1)
  obtain ⟨H, hH_mem, hH_eq⟩ := hsec x hxη
  let sc : P.Φ s × Unit → ℂ_[p] := fun z ↦ ιₚ (PlaceEmbedding.Φ z.1 (star (η : P.E s)))
  let sc_inv : P.Φ s × Unit → ℂ_[p] := fun z ↦ (sc z)⁻¹
  have hsc_inv_norm (z : P.Φ s × Unit) : ‖sc_inv z‖ ≤ 1 := by
    simp only [sc_inv, sc, norm_inv, hη_norm z.1, inv_one, le_rfl]
  let T := B.sup (A.rescaled sc_inv hsc_inv_norm)
  have h_eq_f : (W.jetSeriesPi (Parameters.markedDerivativeScale M.s_upper 1 1)
      (W.finHeisenbergOp x (Parameters.intVacuum W))).map ιₚ =
      (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) * H.rescale sc_inv := by
    have hscale : Parameters.markedDerivativeScale M.s_upper 1 1 =
        fun τ ↦ (PlaceEmbedding.Φ τ (star (η : P.E s)))⁻¹ *
          (PlaceEmbedding.Φ τ (star (η : P.E s)) * M.s_upper τ) := by
      ext τ
      have hne : PlaceEmbedding.Φ τ (star (η : P.E s)) ≠ 0 := fun h0 ↦ by
        have h := hη_norm τ; rw [h0, map_zero, norm_zero] at h; norm_num at h
      rw [Parameters.markedDerivativeScale]
      simp only [Nat.cast_one, map_one, star_one, one_mul, inv_mul_cancel_left₀ hne]
    have hsc_inv_eq : (ιₚ ∘ fun z : P.Φ s × Unit ↦ (PlaceEmbedding.Φ z.1 (star (η : P.E s)))⁻¹) =
        sc_inv := funext fun z ↦ map_inv₀ ιₚ _
    rw [hscale, W.jetSeriesPi_mul_eq_rescale, map_rescale, hsc_inv_eq, hH_eq, map_mul, rescale_rescale]
    have hprod1 : sc * sc_inv = 1 := by
      funext z
      have hne : sc z ≠ 0 := norm_pos_iff.1 (by rw [hη_norm z.1]; exact zero_lt_one)
      exact mul_inv_cancel₀ hne
    change rescale (sc * sc_inv) (f : _) * _ = _
    rw [hprod1, rescale_one, RingHom.id_apply]
  let fac : IntegralFrameFactorization
      ((W.jetSeriesPi (Parameters.markedDerivativeScale M.s_upper 1 1)
        (W.finHeisenbergOp x (Parameters.intVacuum W))).map ιₚ) :=
    { smooth := T.ring
      eval_integral := T.eval_integral
      deriv_mem := T.deriv_mem
      frame := (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p])
      factor := H.rescale sc_inv
      logGradient := gradient f
      factor_mem := (show (A.rescaled sc_inv hsc_inv_norm).ring ≤ T.ring from le_sup_right) ⟨H, hH_mem, rfl⟩
      eq_mul := h_eq_f
      frame_integral := by rw [G.normalized, norm_one]
      gradient_integral := hlin
      frame_deriv := fun i ↦ pderiv_eq_mul_gradient f i
      hessian_mem := fun i j ↦ (show B.ring ≤ T.ring from le_sup_left) (hhess_B i j) }
  have hjet := fac.norm_jet_le_one (φ := (valRingCp p).subtype) (fun a ↦ a.property)
    (MvPolynomial.monomial α (1 : valRingCp p))
  rw [New.map_jet]
  simpa only [MvPolynomial.map_monomial, map_one] using hjet

/-- **All-rank zero-weight Schur-jet bound at EVERY zero-gain (`F`-ordinary) fixed-support reading
(including ordinary readings above `p ∣ discr k`!) directly from `M.HasMarkedEndpointSections 1`
(ZERO new hypotheses on `ERH.main_of_thetaModel_markedSections`!):** -/
theorem ThetaModel.norm_schurJet_le_of_markedEndpointSections_of_splitWildExitGain_eq_zero
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] (M : ThetaModel P s)
    (hp_q1 : p ∣ P.q₁ s) (h_marked : M.HasMarkedEndpointSections (p := p) 1)
    (hzero : ∀ τ : P.Φ s, P.splitWildExitGain s p τ = 0)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    {c : P.Φ s → ℂ} (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
        (fun τ ↦ c τ * M.s_upper τ) f) i' i)‖ ≤
      (p : ℝ) ^ (diagramDigitSumLoss p κ (Fintype.card n') : ℝ) :=
  P.norm_schurJet_le_diagramDigitSumLoss_of_rankOne_one
    (M.integralMarkedTranslateDerivatives_one_of_markedEndpointSections_of_splitWildExitGain_eq_zero
      hp_q1 h_marked hzero) hκ hf hc i' i

end ERH

/-! ## JR-002 §§7–8 & G3/G6: Fixed-bottom discriminant separator, single-block heavy structure,
asymmetric light-row Schur bound, and `D.loss p / D.m` upper-chain budget -/

section JR002DiscrSeparatorAndG3G6

open New NumberField InfinitePlace Finset MvPowerSeries

/-- **JR-002 §8 (Explicit fixed-bottom separating constant via row subtraction on the integral
basis embedding matrix):**
for any number field `K`, any prime `p`, and any two distinct embeddings `σ ≠ τ : K →ₐ[ℚ] ℂ_[p]`,
there exists an element `b j` of the integral `ℤ`-basis `NumberField.RingOfIntegers.basis K` with
```
p ^ (-v_p(disc K) / 2) ≤ ‖σ (b j) - τ (b j)‖.
```
Proof: form the embedding matrix `A` (`A.det ^ 2 = disc K`), subtract row `τ` from row `σ`
(preserving `det`), expand by Leibniz (every factor outside row `σ` has norm `≤ 1`), and apply
the ultrametric triangle inequality. -/
theorem New.exists_integralBasis_sub_norm_ge_discr
    (K : Type*) [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]
    {σ τ : K →ₐ[ℚ] ℂ_[p]} (hne : σ ≠ τ) :
    let b := NumberField.RingOfIntegers.basis K
    ∃ j, (p : ℝ) ^ (-((padicValNat p (NumberField.discr K).natAbs : ℝ) / 2)) ≤
      ‖σ (b j : K) - τ (b j : K)‖ := by
  classical
  intro b
  let bK := NumberField.integralBasis K
  have hbK_eq (j) : bK j = ((b j : 𝓞 K) : K) := NumberField.integralBasis_apply K j
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ_[p]) = Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) := by
    rw [AlgHom.card ℚ K ℂ_[p], ← Module.finrank_eq_card_basis bK]
  let e : (K →ₐ[ℚ] ℂ_[p]) ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 K) :=
    Fintype.equivOfCardEq hcard
  let A : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℂ_[p] :=
    (Algebra.embeddingsMatrixReindex ℚ ℂ_[p] bK e.symm).transpose
  have hA_apply (i j) : A i j = (e.symm i) (b j : K) := by
    simp [A, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, hbK_eq]
  have hdet_sq : A.det ^ 2 = (NumberField.discr K : ℂ_[p]) := by
    rw [Matrix.det_transpose, ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ_[p] bK e.symm]
    change (algebraMap ℚ ℂ_[p]) (Algebra.discr ℚ bK) = _
    rw [show Algebra.discr ℚ bK = (NumberField.discr K : ℚ) by
      rw [NumberField.discr]
      exact Algebra.discr_localizationLocalization (Rₘ := ℚ) ℤ (nonZeroDivisors ℤ) K b]
    simp
  -- Subtract row `e τ` from row `e σ` in `A`.
  let iσ := e σ
  let iτ := e τ
  have hi_ne : iσ ≠ iτ := fun h ↦ hne (e.injective h)
  let A' : Matrix _ _ ℂ_[p] := A.updateRow iσ (fun j ↦ A iσ j + (-1 : ℂ_[p]) * A iτ j)
  have hdet_eq : A'.det = A.det := Matrix.det_updateRow_add_smul_self A hi_ne (-1)
  -- Every entry of `A` is integral (`‖A i j‖ ≤ 1`).
  have hA_le (i j) : ‖A i j‖ ≤ 1 := by
    rw [hA_apply]
    exact norm_ringOfIntegers_le (e.symm i).toRingHom (b j)
  -- Bound `‖A'.det‖` by `M = sup_j ‖σ (b j) - τ (b j)‖`.
  let M : ℝ := (Finset.univ : Finset (Module.Free.ChooseBasisIndex ℤ (𝓞 K))).sup'
    Finset.univ_nonempty (fun j ↦ ‖σ (b j : K) - τ (b j : K)‖)
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _)
    (Finset.le_sup' (f := fun j ↦ ‖σ (b j : K) - τ (b j : K)‖) (Finset.mem_univ (e σ)))
  have hA'_rowσ (j) : A' iσ j = σ (b j : K) - τ (b j : K) := by
    simp [A', hA_apply, iσ, iτ, sub_eq_add_neg]
  have hA'_other (i j) (hi : i ≠ iσ) : ‖A' i j‖ ≤ 1 := by
    simp only [A', Matrix.updateRow_ne hi]
    exact hA_le i j
  have hdet_le_M : ‖A.det‖ ≤ M := by
    rw [← hdet_eq, Matrix.det_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM_nn fun π _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, norm_mul,
      show ‖((Equiv.Perm.sign π : ℤ) : ℂ_[p])‖ = 1 by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h],
      one_mul, norm_prod]
    let j₀ := π⁻¹ iσ
    have hπj₀ : π j₀ = iσ := Equiv.apply_symm_apply π iσ
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ‖A' (π i) i‖) (Finset.mem_univ j₀)]
    have hrest : ∏ i ∈ Finset.univ.erase j₀, ‖A' (π i) i‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦
        hA'_other (π i) i (fun hpi ↦ (Finset.ne_of_mem_erase hi) (π.injective (hpi.trans hπj₀.symm)))
    have hj₀ : ‖A' (π j₀) j₀‖ ≤ M := by
      rw [hπj₀, hA'_rowσ]
      exact Finset.le_sup' (f := fun j ↦ ‖σ (b j : K) - τ (b j : K)‖) (Finset.mem_univ j₀)
    exact (mul_le_of_le_one_right (norm_nonneg _) hrest).trans hj₀
  -- Compute `‖A.det‖ = p ^ (-v_p(disc K) / 2)`.
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hdisc_ne : (NumberField.discr K).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero K)
  have hnorm_disc : ‖(NumberField.discr K : ℂ_[p])‖ =
      (p : ℝ) ^ (-(padicValNat p (NumberField.discr K).natAbs : ℝ)) := by
    have h1 : ‖(NumberField.discr K : ℂ_[p])‖ = ‖((NumberField.discr K).natAbs : ℂ_[p])‖ := by
      rcases Int.natAbs_eq (NumberField.discr K) with h | h
      · exact congrArg (fun z : ℤ ↦ ‖(z : ℂ_[p])‖) h |>.trans (by simp)
      · exact congrArg (fun z : ℤ ↦ ‖(z : ℂ_[p])‖) h |>.trans (by simp)
    rw [h1, New.norm_natCast_eq_inv_pow_padicValNat hdisc_ne, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg hp0.le]
  have hdet_norm : ‖A.det‖ = (p : ℝ) ^ (-((padicValNat p (NumberField.discr K).natAbs : ℝ) / 2)) := by
    have hsq : ‖A.det‖ ^ 2 = ((p : ℝ) ^ (-((padicValNat p (NumberField.discr K).natAbs : ℝ) / 2))) ^ 2 := by
      rw [← norm_pow, hdet_sq, hnorm_disc, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      congr 1; ring
    have h1 := sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hp0.le _) |>.1 hsq
    exact h1
  obtain ⟨j, -, hj_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j ↦ ‖σ (b j : K) - τ (b j : K)‖)
  exact ⟨j, by rw [← hdet_norm, ← hj_eq]; exact hdet_le_M⟩

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **JR-002 §8 on the totally real base `k`:**
for any two distinct base blocks `ς₁ ≠ ς₂ : InfinitePlace k`, there exists an integral element
`b : 𝓞 k` (automatically Rosati self-adjoint: `star (algebraMap k (P.E s) b) = algebraMap k (P.E s) b`!)
with `‖ιₚ (ς₁.embedding b)‖ ≤ 1`, `‖ιₚ (ς₂.embedding b)‖ ≤ 1`, and
`p ^ (-P.splitWildLightRowDebit p) ≤ min p⁻¹ ‖ιₚ (ς₁.embedding b) - ιₚ (ς₂.embedding b)‖`! -/
theorem exists_selfAdjoint_sep_of_placeRow_ne (P : Parameters k) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] {ς₁ ς₂ : InfinitePlace k} (hne : ς₁ ≠ ς₂) :
    ∃ b : 𝓞 k, ‖ιₚ (ς₁.embedding (b : k))‖ ≤ 1 ∧ ‖ιₚ (ς₂.embedding (b : k))‖ ≤ 1 ∧
      (p : ℝ) ^ (-(P.splitWildLightRowDebit p)) ≤
        min (p : ℝ)⁻¹ ‖ιₚ (ς₁.embedding (b : k)) - ιₚ (ς₂.embedding (b : k))‖ := by
  let σ₁ : k →ₐ[ℚ] ℂ_[p] := (ιₚ.comp ς₁.embedding).toRatAlgHom
  let σ₂ : k →ₐ[ℚ] ℂ_[p] := (ιₚ.comp ς₂.embedding).toRatAlgHom
  have hσ_ne : σ₁ ≠ σ₂ := fun h ↦ hne <| by
    have hemb : ς₁.embedding = ς₂.embedding := RingHom.ext fun x ↦
      ιₚ.injective (AlgHom.congr_fun h x)
    rw [← InfinitePlace.mk_embedding ς₁, ← InfinitePlace.mk_embedding ς₂, hemb]
  obtain ⟨j, hj⟩ := New.exists_integralBasis_sub_norm_ge_discr k hσ_ne
  let b : 𝓞 k := NumberField.RingOfIntegers.basis k j
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨b, norm_ringOfIntegers_le (ιₚ.comp ς₁.embedding) b,
    norm_ringOfIntegers_le (ιₚ.comp ς₂.embedding) b, le_min ?_ ?_⟩
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (le_max_left _ _))
  · refine (Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (le_max_right _ _))).trans ?_
    exact hj

/-- **G1(ii) & G3 (Scalar bottom `P.F`-action on `P.placeRow s` blocks):**
two marked embeddings `τ₁, τ₂ : P.Φ s` induce the SAME complex embedding of the bottom CM field
`P.F = k(√−δ)` IF AND ONLY IF they lie in the SAME `k`-row `P.placeRow s τ₁ = P.placeRow s τ₂`!
Consequently:
1. The bottom `𝓞 P.F`-action is strictly SCALAR on each `P.placeRow s`-block `B_ς`;
2. Since every heavy row `τ ∈ D.aPlaces ∪ D.bPlaces` satisfies `P.placeRow D.towerExp τ = P.basePlace`,
   ALL heavy rows lie in ONE SINGLE block `B_{P.basePlace}` and there are **ZERO cross-block
   heavy–heavy interactions**! -/
theorem comp_algebraMap_F_eq_iff_placeRow_eq (P : Parameters k) {s : ℕ} (τ₁ τ₂ : P.Φ s) :
    (Φ τ₁).comp (algebraMap P.F (P.E s)) = (Φ τ₂).comp (algebraMap P.F (P.E s)) ↔
      P.placeRow s τ₁ = P.placeRow s τ₂ := by
  constructor
  · intro h
    have hk : (P.placeRow s τ₁).embedding = (P.placeRow s τ₂).embedding := by
      rw [P.placeRow_embedding s τ₁, P.placeRow_embedding s τ₂]
      ext x
      have h1 := RingHom.congr_fun h (algebraMap k P.F x)
      simpa [IsScalarTower.algebraMap_apply k P.F (P.E s)] using h1
    rw [← InfinitePlace.mk_embedding (P.placeRow s τ₁),
      ← InfinitePlace.mk_embedding (P.placeRow s τ₂), hk]
  · intro hrow
    have hk : ∀ x : k, (Φ τ₁) (algebraMap P.F (P.E s) (algebraMap k P.F x)) =
        (Φ τ₂) (algebraMap P.F (P.E s) (algebraMap k P.F x)) := fun x ↦ by
      rw [← IsScalarTower.algebraMap_apply k P.F (P.E s),
        ← RingHom.comp_apply, ← P.placeRow_embedding s τ₁,
        ← RingHom.comp_apply, ← P.placeRow_embedding s τ₂, hrow]
    have hrF : (Φ τ₁) (algebraMap P.F (P.E s) P.rF) = (Φ τ₂) (algebraMap P.F (P.E s) P.rF) := by
      change Φ τ₁ (P.rE s) = Φ τ₂ (P.rE s)
      rw [P.phi_rE s τ₁, P.phi_rE s τ₂, hrow]
    ext y
    have hy : y ∈ Algebra.adjoin k ({P.rF} : Set P.F) := by
      rw [P.adjoin_rF_eq_top]; trivial
    refine Algebra.adjoin_induction ?_ hk
      (fun a b _ _ ha hb ↦ by
        simp only [RingHom.comp_apply] at ha hb
        simp only [RingHom.comp_apply, map_add, ha, hb])
      (fun a b _ _ ha hb ↦ by
        simp only [RingHom.comp_apply] at ha hb
        simp only [RingHom.comp_apply, map_mul, ha, hb]) hy
    rintro _ rfl
    exact hrF

/-- Every pair of distinct `k`-blocks contains at least one light block (`≠ P.basePlace`). -/
lemma exists_ne_basePlace_of_ne (P : Parameters k) {ς₁ ς₂ : InfinitePlace k} (hne : ς₁ ≠ ς₂) :
    ς₁ ≠ P.basePlace ∨ ς₂ ≠ P.basePlace := by
  by_cases h1 : ς₁ = P.basePlace
  · exact Or.inr fun h2 ↦ hne (h1.trans h2.symm)
  · exact Or.inl h1

end New.Parameters

namespace New.Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase}

/-- **G6 UPPER-CHAIN BUDGET PROOF (`#1908 05:53Z`):**
for EVERY admissible datum `D : Data P`, EVERY prime `p ∣ P.q₁ D.towerExp`, and EVERY lift step
`j < D.m`, the total light-row debit `P.splitWildLightRowDebit p` summed over ALL off-`basePlace`
boxes in step `j` fits inside the UNUSED second `D.loss p / D.m` of `LocalDivisibility.lean:647`!
Consequently, allowing the fixed-bottom light-row debit `P.splitWildLightRowDebit p` on light rows
(`P.placeRow D.towerExp τ ≠ P.basePlace`) preserves `g_lift j ≤ (2 * D.loss p - D.gainAtReading p w₀) / D.m`
and requires ZERO change to `D.allowedLoss`, `ShortAndEnough`, `MainInequality`, or `ERH.main`! -/
theorem splitWildLightRowDebit_mul_offBaseBoxes_le_loss_div_m (D : Data P)
    {p : ℕ} [hp : Fact p.Prime] (hp_q1 : p ∣ P.q₁ D.towerExp) {j : ℕ} (hj : j < D.m) :
    P.splitWildLightRowDebit p *
        (∑ τ : D.Φ with P.placeRow D.towerExp τ ≠ P.basePlace,
          (boxesAt D.columnCount (D.n (j + 1)) τ : ℝ)) ≤
      D.loss p / D.m := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hC_nn : 0 ≤ P.splitWildLightRowDebit p := le_trans zero_le_one (P.one_le_splitWildLightRowDebit p)
  have h1_n : 1 < D.n (j + 1) := by grind [n]
  -- Each off-`basePlace` row has `heightOneColumns = 0` and `weight τ = offWeight = a / natX₁`.
  have hrow_le (τ : D.Φ) (hτ : P.placeRow D.towerExp τ ≠ P.basePlace) :
      (boxesAt D.columnCount (D.n (j + 1)) τ : ℝ) ≤ D.k * (D.a / D.x₁) + D.x ^ 60 := by
    have hnot_a : τ ∉ D.aPlaces := fun ha ↦ hτ (Finset.mem_filter.1 ha).2.1
    have hnot_b : τ ∉ D.bPlaces := fun hb ↦ hτ (D.placeRow_of_mem_bPlaces τ hb)
    have h1 : heightOneColumns D.columnCount (D.n (j + 1)) τ = 0 := by
      simp [heightOneColumns, columnCount, h1_n, hnot_a]
    have hw : (D.weight τ : ℝ) ≤ D.a / D.x₁ := by
      rw [D.weight_eq_ite, ite_eq_right hnot_b, offWeight]
      rw [show (D.x₁ : ℝ) = D.natX₁ from D.exp_logX₁]
      exact Nat.cast_div_le
    rw [boxesAt_eq_add, h1, Nat.cast_zero, zero_add]
    calc (lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ)
        = (D.lowBoxes j τ : ℝ) := rfl
      _ ≤ D.k * (D.weight τ : ℝ) + D.x ^ 60 := D.lowBoxes_le hj τ
      _ ≤ D.k * (D.a / D.x₁) + D.x ^ 60 := by gcongr
  have hsum_le :
      (∑ τ : D.Φ with P.placeRow D.towerExp τ ≠ P.basePlace,
        (boxesAt D.columnCount (D.n (j + 1)) τ : ℝ)) ≤
        D.f * (D.k * (D.a / D.x₁) + D.x ^ 60) := by
    calc ∑ τ : D.Φ with P.placeRow D.towerExp τ ≠ P.basePlace,
          (boxesAt D.columnCount (D.n (j + 1)) τ : ℝ)
        ≤ ∑ _τ : D.Φ with P.placeRow D.towerExp _τ ≠ P.basePlace,
          (D.k * (D.a / D.x₁) + D.x ^ 60) :=
          Finset.sum_le_sum fun τ hτ ↦ hrow_le τ (Finset.mem_filter.1 hτ).2
      _ = ((Finset.univ.filter fun τ : D.Φ ↦ P.placeRow D.towerExp τ ≠ P.basePlace).card : ℝ) *
          (D.k * (D.a / D.x₁) + D.x ^ 60) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D.f * (D.k * (D.a / D.x₁) + D.x ^ 60) := by
          gcongr
          have hcard : (Finset.univ.filter fun τ : D.Φ ↦ P.placeRow D.towerExp τ ≠ P.basePlace).card ≤
              Fintype.card D.Φ := Finset.card_le_univ _
          exact_mod_cast hcard
  have hp_le_q1 : (p : ℝ) ≤ D.q₁ := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos _) hp_q1
  have hC_le : P.splitWildLightRowDebit p ≤ (NumberField.discr kBase).natAbs :=
    P.splitWildLightRowDebit_le_natAbs_discr
  have : D.HasLogUpper ((NumberField.discr kBase).natAbs : ℝ) (Real.log D.logB) :=
    D.hasLogUpper_of_le_of_nonneg (le_constantBound (P := P)).2.2.2.2.2.1 (Nat.cast_nonneg _)
  have hloss_ge : D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.loss p / D.m :=
    div_le_div_of_nonneg_right (D.le_loss p) hm_pos.le
  refine (mul_le_mul_of_nonneg_left hsum_le hC_nn).trans ?_
  refine le_trans ?_ hloss_ge
  rw [le_div_iff₀ hm_pos]
  have hmul : P.splitWildLightRowDebit p * (D.f * (D.k * (D.a / D.x₁) + D.x ^ 60)) * D.m ≤
      D.f * (((NumberField.discr kBase).natAbs : ℝ) * D.m * D.q₁ *
        (D.k * (D.a / D.x₁) + D.x ^ 60)) / p := by
    rw [le_div_iff₀ hp_pos]
    have hnn : 0 ≤ (D.f : ℝ) * (D.k * (D.a / D.x₁) + D.x ^ 60) := by positivity
    calc P.splitWildLightRowDebit p * (D.f * (D.k * (D.a / D.x₁) + D.x ^ 60)) * D.m * p
        ≤ ((NumberField.discr kBase).natAbs : ℝ) * (D.f * (D.k * (D.a / D.x₁) + D.x ^ 60)) *
            D.m * D.q₁ := by gcongr
      _ = D.f * (((NumberField.discr kBase).natAbs : ℝ) * D.m * D.q₁ *
            (D.k * (D.a / D.x₁) + D.x ^ 60)) := by ring
  refine hmul.trans ?_
  have hcore : ((NumberField.discr kBase).natAbs : ℝ) * D.m * D.q₁ *
      (D.k * (D.a / D.x₁) + D.x ^ 60) ≤ D.logB ^ 2 * D.a := by
    have h1 : ((NumberField.discr kBase).natAbs : ℝ) * D.m * D.q₁ * (D.k * (D.a / D.x₁)) ≤
        D.logB ^ 2 * D.a / 2 := D.le_of_hasLogBound
    have h2 : ((NumberField.discr kBase).natAbs : ℝ) * D.m * D.q₁ * D.x ^ 60 ≤
        D.logB ^ 2 * D.a / 2 := D.le_of_hasLogBound
    linarith
  calc D.f * (((NumberField.discr kBase).natAbs : ℝ) * D.m * D.q₁ *
          (D.k * (D.a / D.x₁) + D.x ^ 60)) / p
      ≤ D.f * (D.logB ^ 2 * D.a) / p := by gcongr
    _ = D.f * D.logB ^ 2 * (D.a / p) := by ring

end New.Data

end JR002DiscrSeparatorAndG3G6
