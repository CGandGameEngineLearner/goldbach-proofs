import New.Derivatives.Vacuum.Divisibility
import New.Derivatives.Divisibility.PatternCount

/-! # The local weight at primes of the fixed support -/

noncomputable section

open NumberField InfinitePlace Finset
open scoped Classical

namespace New

section FrobCosetPeriod

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p : ℕ} [hp : Fact p.Prime]

/-- The Frobenius coset `frobCoset e n` is strictly periodic in `n` with period
`orderOf (frobAtEmb e)`. -/
theorem frobCoset_add_orderOf (e : L →ₐ[ℚ] PadicAlgCl p) (n : ℕ) :
    frobCoset e (n + orderOf (frobAtEmb e)) = frobCoset e n := by
  ext g
  rw [mem_frobCoset_iff_mul_inv_mem_inertia, mem_frobCoset_iff_mul_inv_mem_inertia,
    pow_add, pow_orderOf_eq_one, mul_one]

end FrobCosetPeriod

namespace Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  (P : Parameters k) {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

lemma primeBelow_realPlaceGaloisClosureC_eq {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    let incl := IsScalarTower.toAlgHom ℚ
      (NumberField.maximalRealSubfield (galoisClosureC P.F)) (galoisClosureC P.F)
    placeOfEmb ((padicEmbOfPlace (galoisClosureC P.F) (p := p)).comp incl).toRingHom =
      primeBelow (realPlaceGaloisClosureC P.F) (p := p) := by
  intro incl
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [mem_placeOfEmb]
  change ‖padicEmbOfPlace (galoisClosureC P.F) (p := p)
      ((x : NumberField.maximalRealSubfield (galoisClosureC P.F)) : galoisClosureC P.F)‖ < 1 ↔
    ‖ιₚ ((realPlaceGaloisClosureC P.F).embedding x)‖ < 1
  rw [realPlaceGaloisClosureC_embedding, ← algebraMap_padicEmbOfPlace, norm_algebraMap']

/-- Periodicity of `P.exitFractionAt` at `primeBelow (realPlaceGaloisClosureC P.F)` with period
`orderOf (frobAtGal (galoisClosureC P.F))`. -/
theorem exitFractionAt_add_orderOf {p e : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (he : 0 < e) (ς : InfinitePlace k) :
    P.exitFractionAt p (e + orderOf (frobAtGal (galoisClosureC P.F) (p := p))) ς
        (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) =
      P.exitFractionAt p e ς (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) := by
  let φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace (galoisClosureC P.F)
  have hw := P.primeBelow_realPlaceGaloisClosureC_eq (p := p)
  rw [← hw, P.exitFractionAt_eq_of_emb (by omega) ς φ, P.exitFractionAt_eq_of_emb he.ne' ς φ]
  have hcos : frobCoset φ (e + orderOf (frobAtEmb φ)) = frobCoset φ e :=
    frobCoset_add_orderOf φ e
  change (((frobCoset φ (e + orderOf (frobAtEmb φ))).filter _).card : ℝ) /
      ((frobCoset φ (e + orderOf (frobAtEmb φ))).card : ℝ) = _
  rw [hcos]

/-- Exact rational numerator count of exiting Frobenius coset elements at exponent `e`. -/
def exitCosetCount (p e : ℕ) [Fact p.Prime] [PadicPlace p] (ς : InfinitePlace k) : ℕ :=
  let φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace (galoisClosureC P.F)
  ((frobCoset φ e).filter fun g ↦ ((g (P.rootNegDelta ς) : ℂ).im < 0)).card

/-- Exact rational value of the inertia-averaged partner gain
`∑'_{e > 0} P.frobPartnerWeight p w e (P.placeRow s τ) / p ^ e` at EVERY prime `p`
(including `p ∣ discr k`, `p = 2`, and `p = P.d`). -/
def splitWildPartnerGain (s p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) : ℚ :=
  let φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace (galoisClosureC P.F)
  let h : ℕ := orderOf (frobAtEmb φ)
  let I : ℕ := (frobCoset φ 0).card
  (∑ j ∈ range h, (p : ℚ) ^ (h - 1 - j) * (P.exitCosetCount p (j + 1) (P.placeRow s τ) : ℚ)) /
    ((I : ℚ) * ((p : ℚ) ^ h - 1))

private lemma periodic_tsum_inv_pow {p h : ℕ} [hp : Fact p.Prime] (hh : 0 < h)
    (a : ℕ → ℝ) (hper : ∀ n, 0 < n → a (n + h) = a n)
    (hnn : ∀ n, 0 ≤ a n) (hle : ∀ n, a n ≤ 1) :
    (∑' e : ℕ, if 0 < e then a e / (p : ℝ) ^ e else 0) =
      (∑ j ∈ range h, (p : ℝ) ^ (h - 1 - j) * a (j + 1)) / ((p : ℝ) ^ h - 1) := by
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hph : (1 : ℝ) < (p : ℝ) ^ h := one_lt_pow₀ hp1 hh.ne'
  let f (j : ℕ) : ℝ := a (j + 1) * (p : ℝ)⁻¹ ^ (j + 1)
  have h_geom := summable_geometric_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hp1)
  have hf : Summable f := (h_geom.comp_injective Nat.succ_injective).of_nonneg_of_le
    (fun j ↦ mul_nonneg (hnn _) (by positivity))
    (fun j ↦ mul_le_of_le_one_left (by positivity) (hle _))
  have hshift : (∑' e : ℕ, if 0 < e then a e / (p : ℝ) ^ e else 0) = ∑' j : ℕ, f j := by
    rw [← Nat.succ_injective.tsum_eq (fun e he ↦ by cases e <;> simp_all)]
    refine tsum_congr fun j ↦ ?_
    simp only [Nat.succ_pos, ↓reduceIte, f, inv_pow, div_eq_mul_inv]
  rw [hshift]
  have htail : (∑' j : ℕ, f (j + h)) = (p : ℝ)⁻¹ ^ h * ∑' j : ℕ, f j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp only [f]
    rw [show j + h + 1 = (j + 1) + h by omega, hper (j + 1) (Nat.succ_pos j), pow_add]
    ring
  have hfin : (p : ℝ) ^ h * ∑ j ∈ range h, f j =
      ∑ j ∈ range h, (p : ℝ) ^ (h - 1 - j) * a (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjh : j < h := Finset.mem_range.1 hj
    dsimp only [f]
    rw [show (p : ℝ) ^ h = (p : ℝ) ^ (h - 1 - j) * (p : ℝ) ^ (j + 1) by
      rw [← pow_add]; congr 1; omega, inv_pow]
    field_simp
  have hsplit := hf.sum_add_tsum_nat_add h
  rw [htail, inv_pow] at hsplit
  apply (eq_div_iff (sub_pos.2 hph).ne').2
  have heq := congrArg (fun x : ℝ ↦ (p : ℝ) ^ h * x) hsplit
  rw [mul_add, hfin, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at heq
  linarith

theorem splitWildPartnerGain_eq_tsum (τ : P.Φ s) :
    (P.splitWildPartnerGain s p τ : ℝ) = ∑' e : ℕ, if 0 < e then
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ) / (p : ℝ) ^ e else 0 := by
  let φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace (galoisClosureC P.F)
  let h : ℕ := orderOf (frobAtEmb φ)
  have hh : 0 < h := orderOf_pos _
  let I : ℕ := (frobCoset φ 0).card
  have hw := P.primeBelow_realPlaceGaloisClosureC_eq (p := p)
  have hper : ∀ n, 0 < n →
      P.exitFractionAt p (n + h) (P.placeRow s τ)
          (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) =
        P.exitFractionAt p n (P.placeRow s τ)
          (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) := fun n hn ↦
    P.exitFractionAt_add_orderOf hn (P.placeRow s τ)
  simp_rw [P.frobPartnerWeight_eq_exitFractionAt]
  rw [periodic_tsum_inv_pow (p := p) hh
    (fun e ↦ P.exitFractionAt p e (P.placeRow s τ)
      (primeBelow (realPlaceGaloisClosureC P.F) (p := p)))
    hper (fun e ↦ P.exitFractionAt_nonneg p e _ _) (fun e ↦ P.exitFractionAt_le_one p e _ _)]
  have hterm (j : ℕ) :
      P.exitFractionAt p (j + 1) (P.placeRow s τ)
          (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) =
        (P.exitCosetCount p (j + 1) (P.placeRow s τ) : ℝ) / (I : ℝ) := by
    rw [← hw, P.exitFractionAt_eq_of_emb (Nat.succ_ne_zero j) (P.placeRow s τ) φ,
      card_frobCoset, ← card_frobCoset φ 0]
    rfl
  simp_rw [hterm]
  unfold splitWildPartnerGain
  push_cast
  have hsum :
      (∑ j ∈ range h, (p : ℝ) ^ (h - 1 - j) * ((P.exitCosetCount p (j + 1) (P.placeRow s τ) : ℝ) / (I : ℝ))) =
        (∑ j ∈ range h, (p : ℝ) ^ (h - 1 - j) * (P.exitCosetCount p (j + 1) (P.placeRow s τ) : ℝ)) / (I : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, div_div, mul_comm (I : ℝ)]

/-- The rational Cartier radius complementary to the exact partner gain is realised in
the completed algebraic closure at every prime `p` (including `p ∣ discr k`). -/
theorem exists_splitWildPartnerScale (s p : ℕ) [hp : Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
    ∃ t : ℂ_[p], ‖t‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - P.splitWildPartnerGain s p τ)) := by
  let r : ℚ := 1 / ((p : ℚ) - 1) - P.splitWildPartnerGain s p τ
  have hr : (r : ℝ) = 1 / ((p : ℝ) - 1) - P.splitWildPartnerGain s p τ := by
    simp [r]
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p]) ^ r.num) r.den_pos
  rw [← hr]
  refine ⟨t, (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp0 _) r.den_ne_zero).mp ?_⟩
  rw [← norm_pow, ht, norm_zpow, norm_p_eq_inv, inv_zpow, ← Real.rpow_mul_natCast hp0]
  have hnum : (-(r : ℝ)) * r.den = -(r.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp
  rw [hnum, Real.rpow_neg hp0, Real.rpow_intCast]

end Parameters

end New
