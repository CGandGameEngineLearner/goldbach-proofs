import New.Derivatives.FormalGroup.ThetaProducts
import New.UpperBound.Size.ShortColumns
import New.Reduction.Data.SignedLabelCertificate

/-!
# Near pairs of `b`-places and the losses in the sharpness bound

This file studies places at a prime `p` that does not split in `K = ℚ(√-d)`, their partners, and the
`b`-places among them. A near pair is a `b`-place whose partner at an exponent `e < l₀ / 2` in `I_p`
is a `b`-place; `I_p` is the set of odd numbers, or of all `e ≥ 1` if `p = d`. For non-split `p ≤ k`
the `b`-places are sparse along the powers `(-p) ^ j` with `j < l₀`. For `p = d` there are no near
pairs. Writing `v` for the `p`-adic valuation, the file then bounds the losses in the sharpness
bound: for `p ≤ k` the terms of the sums `R_τ = D.partnerMinSum p τ` not coming from a near pair are
covered by `v(B)` for a product `B` of consecutive integers.

Notions from other files:
* `New.Data P`: the data over the parameters `P = (q₀, d)`, with the size parameters `b`, `x`, `x₁`,
  `k`, the exponent `s` and the group `D.Φ` of infinite places of the field `E`.
* `l₀ = New.l₀ D.towerExp`: the least power of `3` above `27 s`, where `2 ^ s = m ^ 22`.
* `D.bPlaces`, `D.weight`: the set of `b`-places and the weight `κ` of a place, equal to `b` at the
  `b`-places and to `a / x₁` elsewhere, where `a = x b`.
* `D.placeOfInt ν`: the place named by the integer `ν`; the partner of `τ` at the exponent `e` is
  `P.partner D.towerExp p e τ = D.placeOfInt (-p ^ e) * τ`.
* `P.placeClass`: the class of a place modulo a divisor of `q₁ = towerDeg s * q₀`.
* `P.quadChar`: the intrinsic quadratic ray-class character of `P.F = k(√−δ) / k`.
* `positivePartnerExponents d p`, `piPrimeValuation d p`, `gammaPrime d p`: the set `I_p`, which is
  empty if `p` splits, and the numbers `v(π_p)` and `γ_p = v(π_p) ∑_{e ∈ I_p} p⁻ᵉ`.

## Main definitions and results

* `New.Data.summable_indicator_posPart_sub_weight`: the series in the predicted valuation `S_p`
  converges for any exit set `S`.
* `New.Data.notMem_bPlaces_of_signed_ratios`: physical signed-power sparseness of the `b`-places.
* `New.Data.IsNearPair.exponent_unique`, `New.Data.IsNearPair.eq_and_eq_of_partner_eq`,
  `New.Data.IsNearPair.end_ne_start`: for `p ≤ k` coprime to `q₁` no place occurs twice among the
  starts and ends of near pairs; two pairs that share a place contradict sparseness.
* `New.Data.lossProduct`: a product `B` of `n♯ = ⌈6 b / k⌉` consecutive integers, the last ones up
  to `l` if `n♯ ≤ l`, with `v(n♯!) ≤ v(B)` and `v(l!) ≤ v((l - n♯)₊!) + v(B)`.
* `New.Data.sum_exitGamma_mul_weight_sub_clippedSum`: exact varying-rate complement identity
  `∑ γ_τ(S) κ(τ) - S_p(S) = ∑ R_τ(S)`.
* `New.Data.partnerMinSum_le`, `New.Data.error_le_padicValNat_lossProduct`: for `p ≤ k` the terms of
  `R_τ` other than that of a near pair are covered by `v(B)`.

## Relation to the literature

Legendre's formula for `v(n!)` is classical.
-/

open Finset Real Nat New.Parameters

namespace New.Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : Parameters kBase}

/-! ## Partners of places at a non-split prime

For `p = d` a place and its partner lie in different classes modulo `q₀`. For a non-split `p ≤ k`
the `b`-places are sparse along the iterates of `P.frobStep D.towerExp p`.
-/

/-- If the partner `P.partner D.towerExp p e σ` has the same class modulo `q₀` as `σ`, then `p` is
not the prime `d` with `K = ℚ(√-d)`. -/
lemma ne_d_of_placeClass_eq (D : Data P) {p e : ℕ} [Fact p.Prime] [PadicPlace p] {σ : D.Φ}
    (h_class :
      P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) (P.partner D.towerExp p e σ) =
        P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) σ) :
    p ≠ P.d := by
  -- For `p = d` the hypothesis says `-d ^ e = 1` modulo `q₀`, which `d_pow_ne_neg_one` excludes.
  rintro rfl
  have hcop : P.d.Coprime (P.q₁ D.towerExp) := (P.coprime_q₁_d D.towerExp).symm
  have h_coord := P.placeCoord_partner D.towerExp hcop e σ
  have h_map := congrArg (ZMod.castHom (P.q₀.dvd_mul_right (towerDeg D.towerExp)) (ZMod P.q₀)) h_coord
  have h_eq :
      (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) (P.partner D.towerExp P.d e σ) :
          ZMod P.q₀) =
        -(P.d : ZMod P.q₀) ^ e *
          (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) σ : ZMod P.q₀) := by
    simpa [placeClass, ZMod.unitsMap_val] using h_map
  rw [h_class] at h_eq
  have h_one : -(P.d : ZMod P.q₀) ^ e = 1 :=
    (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) σ).isUnit.mul_right_cancel
      (by simpa [one_mul] using h_eq.symm)
  exact P.d_pow_ne_neg_one e (by rwa [neg_eq_iff_eq_neg] at h_one)

/-- The series of `(y / p ^ e - κ(partner p e σ))⁺` over `e ∈ S` converges for any set `S : Set ℕ`;
`κ = D.weight` is the weight of a place. -/
lemma summable_indicator_posPart_sub_weight (D : Data P) (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (S : Set ℕ) (y : ℝ) (σ : D.Φ) :
    Summable (S.indicator fun e : ℕ ↦ (y / p ^ e - D.weight (P.partner D.towerExp p e σ))⁺) := by
  have h_geom : Summable fun e : ℕ ↦ |y| * ((p : ℝ)⁻¹) ^ e :=
    (summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))).mul_left |y|
  refine h_geom.of_nonneg_of_le (fun e ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) e)
    fun e ↦ ?_
  by_cases he : e ∈ S
  · rw [Set.indicator_of_mem he, posPart_def]
    refine sup_le ?_ (by positivity)
    calc (y / (p : ℝ) ^ e - D.weight (P.partner D.towerExp p e σ))
        ≤ y / (p : ℝ) ^ e := sub_le_self _ (cast_nonneg _)
      _ ≤ |y / (p : ℝ) ^ e| := le_abs_self _
      _ = |y| * ((p : ℝ)⁻¹) ^ e := by
        rw [abs_div, abs_pow, Nat.abs_cast, div_eq_mul_inv, inv_pow]
  · rw [Set.indicator_of_notMem he]
    positivity

/-- For `p` coprime to `P.q₁ D.towerExp`, the partner `P.partner D.towerExp p e σ` multiplies
`placeCoord` by `-(p : ZMod q₁) ^ e`. -/
lemma placeCoord_partner_div (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (e : ℕ) (σ : D.Φ) :
    (P.placeCoord D.towerExp (P.partner D.towerExp p e σ) /
        P.placeCoord D.towerExp σ : ZMod (P.q₁ D.towerExp)) =
      (((-1 : ℤˣ) : ℤ) : ZMod (P.q₁ D.towerExp)) * (p : ZMod (P.q₁ D.towerExp)) ^ e := by
  have hu := (P.placeCoord D.towerExp σ).isUnit
  refine hu.mul_right_cancel ?_
  rw [← Units.val_mul, div_mul_cancel]
  simpa [neg_one_mul] using P.placeCoord_partner D.towerExp hcop e σ

/-- **Physical signed-power sparsity** (`small-prime-sharpness.md` §2): for any prime `p ≤ D.k`
and exponents `0 < i < j < l₀`, no triple of `b`-places `(σ, σ₁, σ₂)` (repetitions allowed) can
have cyclotomic coordinate ratios `ε₁ * p ^ i` and `ε₂ * p ^ j` modulo `P.q₁ D.towerExp` with
independent signs `ε₁, ε₂ : ℤˣ`. No quadratic-host `chiK` or odd-exponent hypothesis is used. -/
lemma notMem_bPlaces_of_signed_ratios (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    (hk : p ≤ D.k) {σ σ₁ σ₂ : D.Φ} (i j : ℕ) (hi : 0 < i) (hij : i < j)
    (hj : j < l₀ D.towerExp) (hσ : σ ∈ D.bPlaces) (hσ₁ : σ₁ ∈ D.bPlaces)
    (hσ₂ : σ₂ ∈ D.bPlaces) (ε₁ ε₂ : ℤˣ)
    (h₁ : (P.placeCoord D.towerExp σ₁ / P.placeCoord D.towerExp σ : ZMod (P.q₁ D.towerExp)) =
      ((ε₁ : ℤ) : ZMod (P.q₁ D.towerExp)) * (p : ZMod (P.q₁ D.towerExp)) ^ i)
    (h₂ : (P.placeCoord D.towerExp σ₂ / P.placeCoord D.towerExp σ : ZMod (P.q₁ D.towerExp)) =
      ((ε₂ : ℤ) : ZMod (P.q₁ D.towerExp)) * (p : ZMod (P.q₁ D.towerExp)) ^ j) : False := by
  have h_cast {τ : D.Φ} {n : ℕ} {ε : ℤˣ}
      (h : (P.placeCoord D.towerExp τ / P.placeCoord D.towerExp σ : ZMod (P.q₁ D.towerExp)) =
        ((ε : ℤ) : ZMod (P.q₁ D.towerExp)) * (p : ZMod (P.q₁ D.towerExp)) ^ n) :
      (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ D.towerExp) p)
          (P.placeCoord D.towerExp τ / P.placeCoord D.towerExp σ)).val =
        ((ε : ℤ) : ZMod (ordCompl[p] (P.q₁ D.towerExp))) *
          (p : ZMod (ordCompl[p] (P.q₁ D.towerExp))) ^ n := by
    rw [ZMod.unitsMap_val]
    change ZMod.castHom (Nat.ordCompl_dvd (P.q₁ D.towerExp) p)
      (ZMod (ordCompl[p] (P.q₁ D.towerExp)))
      ((P.placeCoord D.towerExp τ /
        P.placeCoord D.towerExp σ : (ZMod (P.q₁ D.towerExp))ˣ) : ZMod (P.q₁ D.towerExp)) = _
    rw [h, map_mul, map_intCast, map_pow, map_natCast]
  exact D.signedLabelCertificate hp.out (hk.trans (Nat.le_mul_of_pos_right _ D.t_odd.pos))
    i j hi hij hj ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨σ₁, hσ₁, rfl⟩, _, ⟨σ₂, hσ₂, rfl⟩, ε₁, ε₂,
      h_cast h₁, h_cast h₂⟩

/-! ## Near pairs -/

/-- `(τ, e)` is a physical near pair (heavy-to-heavy exit) for an allowed exit-exponent family
`S : D.Φ → Set ℕ`: `0 < e`, `e ∈ S τ`, `2 * e < l₀`, and both `τ` and `P.partner D.towerExp p e τ`
are `b`-places. Works for arbitrary unramified CM exit words without assuming `Odd e` or
`chiK P.d p ≠ 1` (`small-prime-sharpness.md` §2). -/
structure IsNearPair (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (S : D.Φ → Set ℕ) (τ : D.Φ) (e : ℕ) : Prop where
  /-- The exponent is positive. -/
  pos : 0 < e
  /-- The exponent lies in the allowed exit set `S τ`. -/
  exponent_mem : e ∈ S τ
  /-- The exponent is less than `l₀ / 2`. -/
  two_mul_lt : 2 * e < l₀ D.towerExp
  /-- The start is a `b`-place. -/
  start_mem : τ ∈ D.bPlaces
  /-- The end is a `b`-place. -/
  end_mem : P.partner D.towerExp p e τ ∈ D.bPlaces

/-- The first near-pair exponent at a source, with value zero when there is no near pair. -/
noncomputable def nearPairExponent (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (S : D.Φ → Set ℕ) (τ : D.Φ) : ℕ := by
  classical
  exact if h : ∃ e, D.IsNearPair p S τ e then Nat.find h else 0

/-- At an active source the selected exponent gives a physical near pair. -/
lemma isNearPair_nearPairExponent {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Set ℕ} {τ : D.Φ} (h : ∃ e, D.IsNearPair p S τ e) :
    D.IsNearPair p S τ (D.nearPairExponent p S τ) := by
  classical
  simpa [nearPairExponent, h] using Nat.find_spec h

/-- For `p = d` there are no near pairs, as all `b`-places have the same class modulo `q₀`. -/
lemma IsNearPair.ne_d {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : D.Φ → Set ℕ}
    {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p S τ e) : p ≠ P.d :=
  D.ne_d_of_placeClass_eq
    ((D.placeClass_of_mem_bPlaces _ h.end_mem).trans
      (D.placeClass_of_mem_bPlaces _ h.start_mem).symm)

/-- Special to `ℚ`: for the quadratic exit set `positivePartnerExponents P.d p`, near pairs occur
only at primes inert in `P.F = ℚ(√−d)` (`P.quadChar (primeBelow P.basePlace).asIdeal = -1`), and
their exponents are odd, as there are none for `p = d`. -/
lemma IsNearPair.inert_and_odd {P : Parameters ℚ} {D : Data P} {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] {τ : D.Φ} {e : ℕ}
    (h : D.IsNearPair p (fun _ ↦ positivePartnerExponents P.d p) τ e) :
    P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1 ∧ Odd e := by
  obtain ⟨-, h_mem⟩ := mem_positivePartnerExponents.1 h.exponent_mem
  obtain ⟨hchi, hodd⟩ := (mem_partnerExponents.1 h_mem).resolve_left h.ne_d
  set q : FinPlace ℚ := primeBelow P.basePlace (p := p)
  have hq_eq : q.q = p := by
    have h_le : Ideal.span {(p : NumberField.RingOfIntegers ℚ)} ≤ q.asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).2 (natCast_mem_primeBelow P.basePlace)
    have h_norm : q.q ∣ p := by
      have := Ideal.absNorm_dvd_absNorm_of_le h_le
      rwa [New.absNorm_span_natCast_rat] at this
    exact (Nat.dvd_prime hp.out).1 h_norm |>.resolve_left q.one_lt_q.ne'
  refine ⟨?_, hodd⟩
  rw [P.quadChar_rat q, hq_eq, hchi]
  norm_num

lemma IsNearPair.inert {P : Parameters ℚ} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p (fun _ ↦ positivePartnerExponents P.d p) τ e) :
    P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1 := h.inert_and_odd.1

lemma IsNearPair.odd {P : Parameters ℚ} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p (fun _ ↦ positivePartnerExponents P.d p) τ e) : Odd e :=
  h.inert_and_odd.2

/-- For any prime `p ≤ D.k` coprime to `P.q₁ D.towerExp` and any exit family `S`, near pairs
`(τ, e)`, `(τ, e')` with the same start have the same exponent (`small-prime-sharpness.md` §2). -/
lemma IsNearPair.exponent_unique {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Set ℕ} {τ : D.Φ} {e e' : ℕ}
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k)
    (h : D.IsNearPair p S τ e) (h' : D.IsNearPair p S τ e') : e = e' := by
  by_contra hne
  wlog hlt : e < e' generalizing e e' with h_symm
  · exact h_symm h' h (Ne.symm hne) (by lia)
  exact D.notMem_bPlaces_of_signed_ratios hk e e' h.pos hlt (by linarith [h'.two_mul_lt])
    h.start_mem h.end_mem h'.end_mem (-1) (-1)
    (D.placeCoord_partner_div hcop e τ) (D.placeCoord_partner_div hcop e' τ)

/-- Any physical near pair at a small unramified prime has the selected exponent at its
source. Thus an identity in terms of the selected near pairs is independent of that choice. -/
lemma IsNearPair.eq_nearPairExponent {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Set ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p S τ e)
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k) : e = D.nearPairExponent p S τ :=
  h.exponent_unique hcop hk (isNearPair_nearPairExponent ⟨e, h⟩)

/-- For any prime `p ≤ D.k` coprime to `P.q₁ D.towerExp` and any exit family `S`, two near pairs
`(τ, e)`, `(τ', e')` with the same end are equal (`small-prime-sharpness.md` §2). -/
lemma IsNearPair.eq_and_eq_of_partner_eq {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Set ℕ} {τ τ' : D.Φ} {e e' : ℕ}
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k)
    (h : D.IsNearPair p S τ e) (h' : D.IsNearPair p S τ' e')
    (h_end : P.partner D.towerExp p e τ = P.partner D.towerExp p e' τ') : τ = τ' ∧ e = e' := by
  suffices he : e = e' by
    subst he
    exact ⟨(P.partner_bijective D.towerExp p e).injective h_end, rfl⟩
  by_contra hne
  wlog hlt : e < e' generalizing τ τ' e e' with h_symm
  · exact h_symm h' h h_end.symm (Ne.symm hne) (by lia)
  have h_ratio :
      (P.placeCoord D.towerExp τ / P.placeCoord D.towerExp τ' : ZMod (P.q₁ D.towerExp)) =
        (((1 : ℤˣ) : ℤ) : ZMod (P.q₁ D.towerExp)) * (p : ZMod (P.q₁ D.towerExp)) ^ (e' - e) := by
    have h_coord := congrArg (fun w ↦ (P.placeCoord D.towerExp w : ZMod (P.q₁ D.towerExp))) h_end
    rw [P.placeCoord_partner D.towerExp hcop e τ,
      P.placeCoord_partner D.towerExp hcop e' τ'] at h_coord
    have hu : IsUnit (-(p : ZMod (P.q₁ D.towerExp)) ^ e) :=
      (((ZMod.isUnit_iff_coprime p (P.q₁ D.towerExp)).2 hcop).pow e).neg
    have h_eq : (P.placeCoord D.towerExp τ : ZMod (P.q₁ D.towerExp)) =
        (p : ZMod (P.q₁ D.towerExp)) ^ (e' - e) *
          (P.placeCoord D.towerExp τ' : ZMod (P.q₁ D.towerExp)) := by
      refine hu.mul_left_cancel ?_
      rw [h_coord, ← mul_assoc, neg_mul, neg_mul, ← pow_add, Nat.add_sub_cancel' hlt.le, neg_mul]
    refine (P.placeCoord D.towerExp τ').isUnit.mul_right_cancel ?_
    rw [← Units.val_mul, div_mul_cancel]
    simpa [one_mul] using h_eq
  exact D.notMem_bPlaces_of_signed_ratios hk (e' - e) e' (Nat.sub_pos_of_lt hlt)
    (Nat.sub_lt h'.pos h.pos) (by linarith [h'.two_mul_lt])
    h'.start_mem h.start_mem h'.end_mem 1 (-1) h_ratio (D.placeCoord_partner_div hcop e' τ')

/-- For any prime `p ≤ D.k` coprime to `P.q₁ D.towerExp` and any exit family `S`, the end of a near
pair `(τ, e)` is not the start `τ'` of a near pair `(τ', e')` (`small-prime-sharpness.md` §2). -/
lemma IsNearPair.end_ne_start {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : D.Φ → Set ℕ}
    {τ τ' : D.Φ} {e e' : ℕ} (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k)
    (h : D.IsNearPair p S τ e) (h' : D.IsNearPair p S τ' e') :
    P.partner D.towerExp p e τ ≠ τ' := by
  rintro rfl
  have h_comp :
      (P.placeCoord D.towerExp (P.partner D.towerExp p e' (P.partner D.towerExp p e τ)) /
          P.placeCoord D.towerExp τ : ZMod (P.q₁ D.towerExp)) =
        (((1 : ℤˣ) : ℤ) : ZMod (P.q₁ D.towerExp)) * (p : ZMod (P.q₁ D.towerExp)) ^ (e + e') := by
    refine (P.placeCoord D.towerExp τ).isUnit.mul_right_cancel ?_
    rw [← Units.val_mul, div_mul_cancel, P.placeCoord_partner D.towerExp hcop e',
      P.placeCoord_partner D.towerExp hcop e]
    simp [pow_add]
    ring
  exact D.notMem_bPlaces_of_signed_ratios hk e (e + e') h.pos (lt_add_of_pos_right e h'.pos)
    (by linarith [h.two_mul_lt, h'.two_mul_lt]) h.start_mem h.end_mem h'.end_mem (-1) 1
    (D.placeCoord_partner_div hcop e τ) h_comp

end New.Data

/-! ## The losses allowed in the sharpness bound -/

namespace New

/-- The `p`-adic valuation is monotone for divisibility of nonzero natural numbers. -/
lemma padicValNat_mono_of_dvd {p : ℕ} [hp : Fact p.Prime] {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    padicValNat p a ≤ padicValNat p b := by
  simp only [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le hb).1 ((pow_multiplicity_dvd p a).trans hab)

/-- One step of Legendre's formula: for the `p`-adic valuation `v = padicValNat p`,
`v(n!) = ⌊n / p⌋ + v(⌊n / p⌋!)`. -/
lemma padicValNat_factorial_eq_div_add {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValNat p n ! = n / p + padicValNat p (n / p)! := by
  simp only [Nat.padicValNat_def]
  rw [← multiplicity_mul_div_factorial, multiplicity_factorial_mul, add_comm]

/-- For a prime `p`, the first term of Legendre's formula gives `n / p - 1 ≤ v(n!)`, with
`v = padicValNat p` and `n / p` taken as real division. -/
lemma div_sub_one_le_padicValNat_factorial {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (n / p - 1 : ℝ) ≤ padicValNat p n ! := by
  grw [sub_one_lt_floor (n / p : ℝ), floor_div_eq_div, padicValNat_factorial_eq_div_add n,
    ← Nat.le_add_right]

namespace Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : Parameters kBase}

/-- The number `n♯ = ⌈6 b / k⌉` of factors given up at each place, for the numbers `b` and `k` of
the data `D`. -/
noncomputable def lossFactorCount (D : Data P) : ℕ := ⌈6 * D.b / D.k⌉₊

/-- The product `B = (l⁻ + 1) ⋯ (l⁻ + n♯)` of the `n♯` integers after `l⁻ = (l - n♯)₊`, where
`n♯ = D.lossFactorCount`. -/
noncomputable def lossProduct (D : Data P) (l : ℕ) : ℕ :=
  (l - D.lossFactorCount + 1).ascFactorial D.lossFactorCount

lemma lossProduct_ne_zero (D : Data P) (l : ℕ) : D.lossProduct l ≠ 0 := (ascFactorial_pos _ _).ne'

/-- `v(n♯!) ≤ v(B)` for the `p`-adic valuation `v = padicValNat p`, as the product
`B = D.lossProduct l` of `n♯ = D.lossFactorCount` consecutive integers is a multiple of `n♯!`. -/
lemma padicValNat_factorial_lossFactorCount_le (D : Data P) {p : ℕ} [Fact p.Prime] (l : ℕ) :
    padicValNat p D.lossFactorCount ! ≤ padicValNat p (D.lossProduct l) :=
  padicValNat_mono_of_dvd (factorial_dvd_ascFactorial _ _) (D.lossProduct_ne_zero l)

/-- `v(l!) ≤ v(l⁻!) + v(B)` with `v = padicValNat p`, for `l⁻ = (l - n♯)₊`, `n♯ = D.lossFactorCount`
and the product `B = D.lossProduct l` of the `n♯` integers after `l⁻`, as `l!` divides
`(l⁻ + n♯)! = l⁻! B`. -/
lemma padicValNat_factorial_le_add_lossProduct (D : Data P) {p : ℕ} [Fact p.Prime] (l : ℕ) :
    padicValNat p l ! ≤
      padicValNat p (l - D.lossFactorCount)! + padicValNat p (D.lossProduct l) := by
  simp only [Nat.padicValNat_def]
  rw [← Nat.multiplicity_mul (factorial_ne_zero _) (D.lossProduct_ne_zero l), lossProduct,
    factorial_mul_ascFactorial]
  simpa only [← Nat.padicValNat_def] using
    padicValNat_mono_of_dvd (factorial_dvd_factorial le_tsub_add) (factorial_ne_zero _)

/-- `x ^ 42 ≤ n♯ = ⌈6 b / k⌉` for the numbers `x`, `b` and `k` of the data `D`, as `b` is far larger
than `x` and `k`. -/
lemma x_pow_le_lossFactorCount (D : Data P) : D.x ^ 42 ≤ D.lossFactorCount :=
  (D.le_of_hasLogBound : D.x ^ 42 ≤ (⌈6 * D.b / D.k⌉₊ : ℝ))

/-- Base-`p` digit-sum loss up to `O(log b)`: for `n ≤ 2 b` and `p ≥ 3`,
`s_p(n) / (p - 1) ≤ log b + 2`; here `b` is the size parameter of `D` and `D.logB = log b`. -/
lemma digits_sum_div_le_logB_add_two (D : Data P) {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {n : ℕ}
    (hn : n ≤ 2 * D.b) :
    ((p.digits n).sum : ℝ) / (p - 1) ≤ D.logB + 2 := by
  -- The number of digits of `n` in base `p ≥ e` is at most `⌈log b⌉ + 1`.
  have h_logB : 0 ≤ D.logB := (HasLogBound.pos D).le
  have h_digits : n < p ^ (⌈D.logB⌉₊ + 1) := by
    rify
    calc (n : ℝ) ≤ 2 * exp D.logB := hn -- by the definition of `b`
      _ < exp 1 * exp D.logB := mul_lt_mul_of_pos_right exp_one_gt_two (exp_pos _)
      _ ≤ exp 1 ^ (⌈D.logB⌉₊ + 1) := by grw [_root_.pow_succ', exp_one_pow, ← le_ceil]
      _ ≤ p ^ (⌈D.logB⌉₊ + 1) := by grw [exp_one_lt_three.le, ← hp3, cast_ofNat]
  refine (digits_sum_div_le_of_lt_pow h_digits).trans ?_
  push_cast
  linarith [ceil_lt_add_one h_logB]

/-- Exact Legendre identity for the `p`-adic valuation of a trinomial coefficient
`(n₁ + n₂ + n₃)! / (n₁! n₂! n₃!)` (valid for all primes `p` and all `n₁, n₂, n₃ : ℕ`). -/
lemma _root_.New.padicValNat_factorial_add_add_eq {p : ℕ} [Fact p.Prime] (n₁ n₂ n₃ : ℕ) :
    (padicValNat p (n₁ + n₂ + n₃)! : ℝ) =
      padicValNat p n₁ ! + padicValNat p n₂ ! + padicValNat p n₃ ! +
        (((p.digits n₁).sum + (p.digits n₂).sum + (p.digits n₃).sum : ℝ) -
          (p.digits (n₁ + n₂ + n₃)).sum) / (p - 1) := by
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have h_ne : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 hp).ne'
  simp only [padicValNat_factorial_eq_div, cast_add]
  field_simp [h_ne]
  ring

/-- `n♯ / p - 1 ≤ v(n♯!) ≤ v(B)` for the `p`-adic valuation `v = padicValNat p`,
`n♯ = D.lossFactorCount` and the product `B = D.lossProduct l` of `n♯` consecutive integers. -/
lemma lossFactorCount_div_sub_one_le (D : Data P) {p : ℕ} [Fact p.Prime] (l : ℕ) :
    (D.lossFactorCount / p - 1 : ℝ) ≤ padicValNat p (D.lossProduct l) := by
  grw [div_sub_one_le_padicValNat_factorial, D.padicValNat_factorial_lossFactorCount_le l]

/-- The term `min (κ(τ) / p ^ e) (κ(partner p e τ))` for `e ∈ S τ`, and `0` for other `e`;
`κ` is the weight of a place. -/
noncomputable def partnerMinTerm (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (S : D.Φ → Set ℕ) (τ : D.Φ) (e : ℕ) : ℝ :=
  (S τ).indicator (fun e ↦ min (D.weight τ / p ^ e : ℝ) (D.weight (P.partner D.towerExp p e τ))) e

/-- The sum `R_τ(S)` of `min (κ(τ) / p ^ e) (κ(partner p e τ))` over `e ∈ S τ`;
`κ` is the weight of a place. -/
noncomputable def partnerMinSum (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (S : D.Φ → Set ℕ) (τ : D.Φ) : ℝ :=
  ∑' e : ℕ, D.partnerMinTerm p S τ e

lemma partnerMinTerm_nonneg (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (S : D.Φ → Set ℕ) (τ : D.Φ) (e : ℕ) :
    0 ≤ D.partnerMinTerm p S τ e :=
  Set.indicator_nonneg (fun _ _ ↦ by positivity) e

/-- Each term `D.partnerMinTerm p S τ e` is at most `κ(τ) / p ^ e`, where `κ(τ) = D.weight τ` is the
weight of `τ`. -/
lemma partnerMinTerm_le_div (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (S : D.Φ → Set ℕ) (τ : D.Φ) (e : ℕ) :
    D.partnerMinTerm p S τ e ≤ D.weight τ / p ^ e := by
  unfold partnerMinTerm
  by_cases he : e ∈ S τ
  · rw [Set.indicator_of_mem he]
    exact min_le_left _ _
  · rw [Set.indicator_of_notMem he]
    positivity

lemma partnerMinSum_nonneg (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (S : D.Φ → Set ℕ) (τ : D.Φ) :
    0 ≤ D.partnerMinSum p S τ :=
  tsum_nonneg (D.partnerMinTerm_nonneg p S τ)

/-- **Exact varying-rate complement identity** (`small-prime-sharpness.md` §4 eq. (2)):
for any prime `p` and arbitrary per-place exit family `S : D.Φ → Set ℕ`, writing
`γ_τ(S) = ∑_{e ∈ S τ} p⁻ᵉ` and `S_p(S) = ∑_τ ∑_{e ∈ S τ} (κ(τ) / p^e - κ(partner p e τ))⁺`,
`∑_τ γ_τ(S) κ(τ) - S_p(S) = ∑_τ R_τ(S)`. -/
lemma sum_exitGamma_mul_weight_sub_clippedSum (D : Data P) (p : ℕ) [hp : Fact p.Prime]
    [PadicPlace p] (S : D.Φ → Set ℕ) :
    ∑ τ : D.Φ, (∑' e : ℕ, (S τ).indicator (fun e ↦ ((p : ℝ)⁻¹) ^ e) e) * (D.weight τ : ℝ) -
      ∑ τ : D.Φ, ∑' e : ℕ, (S τ).indicator
        (fun e ↦ (D.weight τ / p ^ e - D.weight (P.partner D.towerExp p e τ) : ℝ)⁺) e =
      ∑ τ : D.Φ, D.partnerMinSum p S τ := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  have h_geom_base : Summable fun e : ℕ ↦ ((p : ℝ)⁻¹) ^ e :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
  have h_geom : Summable ((S τ).indicator fun e : ℕ ↦ (D.weight τ : ℝ) / p ^ e) := by
    refine (h_geom_base.mul_left (D.weight τ : ℝ)).of_nonneg_of_le
      (fun e ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) e) fun e ↦ ?_
    by_cases he : e ∈ S τ
    · rw [Set.indicator_of_mem he, div_eq_mul_inv, inv_pow]
    · rw [Set.indicator_of_notMem he]
      positivity
  have h_mul :
      (∑' e : ℕ, (S τ).indicator (fun e ↦ ((p : ℝ)⁻¹) ^ e) e) * (D.weight τ : ℝ) =
        ∑' e : ℕ, (S τ).indicator (fun e ↦ (D.weight τ : ℝ) / p ^ e) e := by
    rw [← tsum_mul_right]
    refine tsum_congr fun e ↦ ?_
    by_cases he : e ∈ S τ
    · simp [Set.indicator_of_mem he, div_eq_mul_inv, inv_pow, mul_comm]
    · simp [Set.indicator_of_notMem he]
  have h_sub_posPart (y z : ℝ) : y - (y - z)⁺ = min y z := by grind [posPart_def]
  rw [h_mul, ← h_geom.tsum_sub (D.summable_indicator_posPart_sub_weight p (S τ) _ τ)]
  refine tsum_congr fun e ↦ ?_
  by_cases he : e ∈ S τ
  · simp [partnerMinTerm, Set.indicator_of_mem he, h_sub_posPart]
  · simp [partnerMinTerm, Set.indicator_of_notMem he]

/-- Off the `b`-places the weight of a place is `a / x₁`. -/
lemma weight_of_notMem (D : Data P) {τ : D.Φ} (hτ : τ ∉ D.bPlaces) :
    (D.weight τ : ℝ) = D.a / D.x₁ := by
  rw [cast_weight, ite_eq_right hτ]

/-- A `b`-place has weight `a / x = b`, as `a = x b`. -/
lemma weight_of_mem (D : Data P) {τ : D.Φ} (hτ : τ ∈ D.bPlaces) : (D.weight τ : ℝ) = D.b := by
  rw [cast_weight, ite_eq_left hτ, cast_a, mul_div_cancel_left₀ _ (exp_ne_zero D.logX : D.x ≠ 0)]

lemma b_le_weight (D : Data P) {τ : D.Φ} (hτ : τ ∈ D.bPlaces) : D.b ≤ D.weight τ :=
  (D.weight_of_mem hτ).ge

/-- For any `n` and `e`, the term of `R_τ(S)` with exponent `e + n` is at most `b / (p ^ n 2 ^ e)`,
the general term of a geometric series with sum `2 b / p ^ n`. -/
lemma partnerMinTerm_add_le (D : Data P) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (S : D.Φ → Set ℕ) (τ : D.Φ) (n e : ℕ) :
    D.partnerMinTerm p S τ (e + n) ≤ 2 * D.b / p ^ n / 2 / 2 ^ e := by
  have hp2 : (2 : ℝ) ≤ p := mod_cast hp.out.two_le
  calc D.partnerMinTerm p S τ (e + n) ≤ D.weight τ / p ^ (e + n) := D.partnerMinTerm_le_div p S τ _
    _ ≤ D.b / (2 ^ e * p ^ n) := by
        grw [D.weight_le_b τ, pow_add, ← pow_le_pow_left₀ zero_le_two hp2 e]
    _ = 2 * D.b / p ^ n / 2 / 2 ^ e := by field

/-- The series of the terms `D.partnerMinTerm p S τ e` over `e` converges, by comparison with a
geometric series. -/
lemma summable_partnerMinTerm (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (S : D.Φ → Set ℕ) (τ : D.Φ) :
    Summable (D.partnerMinTerm p S τ) :=
  (summable_geometric_two' _).of_nonneg_of_le (D.partnerMinTerm_nonneg p S τ)
    (D.partnerMinTerm_add_le S τ 0)

/-- Tail of `D.partnerMinTerm p S τ`: for every `n`, the terms from `n` onward add up to at most
`2 b / p ^ n`. -/
lemma tsum_partnerMinTerm_add_le_pow (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (S : D.Φ → Set ℕ) (τ : D.Φ) (n : ℕ) :
    ∑' e : ℕ, D.partnerMinTerm p S τ (e + n) ≤ 2 * D.b / p ^ n :=
  hasSum_le (D.partnerMinTerm_add_le S τ n)
    ((summable_nat_add_iff n).2 (D.summable_partnerMinTerm S τ)).hasSum
    (hasSum_geometric_two' _)

/-- For `n` with `l₀ D.towerExp ≤ 2 * n` and any prime `p`, `k * p ≤ p ^ n`. -/
lemma k_mul_prime_le_pow_of_l₀_le (D : Data P) {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    (hn : l₀ D.towerExp ≤ 2 * n) : (D.k : ℝ) * p ≤ (p : ℝ) ^ n := by
  have hp2 : (2 : ℝ) ≤ p := mod_cast hp.out.two_le
  have h_towerExp_lt : D.towerExp < n := by linarith [mul_lt_l₀ D.towerExp]
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' + 1 := exists_eq_succ_of_ne_zero h_towerExp_lt.ne_bot
  have hk_le : (D.k : ℝ) ≤ p ^ n' :=
    calc (D.k : ℝ) ≤ 2 ^ D.towerExp := D.le_of_hasLogBound
      _ ≤ 2 ^ n' := pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ h_towerExp_lt)
      _ ≤ p ^ n' := pow_le_pow_left₀ zero_le_two hp2 n'
  calc (D.k : ℝ) * p ≤ (p : ℝ) ^ n' * p := mul_le_mul_of_nonneg_right hk_le (by positivity)
    _ = (p : ℝ) ^ (n' + 1) := (_root_.pow_succ _ _).symm

/-- If `e < l₀ / 2`, `0 ∉ S τ`, and `(τ, e)` is not a near pair for `S`, then the term
`D.partnerMinTerm p S τ e` is at most `a / x₁`. -/
lemma partnerMinTerm_le_of_not_isNearPair (D : Data P) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Set ℕ} {τ : D.Φ} {e : ℕ} (hS0 : 0 ∉ S τ) (he : 2 * e < l₀ D.towerExp)
    (h_not_near : ¬D.IsNearPair p S τ e) :
    D.partnerMinTerm p S τ e ≤ D.a / D.x₁ := by
  by_cases h_start : τ ∈ D.bPlaces
  · unfold partnerMinTerm
    by_cases h_exponent : e ∈ S τ
    · rw [Set.indicator_of_mem h_exponent]
      have h_pos : 0 < e := Nat.pos_of_ne_zero fun h0 ↦ hS0 (h0 ▸ h_exponent)
      have h_end : P.partner D.towerExp p e τ ∉ D.bPlaces := fun h_mem ↦
        h_not_near ⟨h_pos, h_exponent, he, h_start, h_mem⟩
      exact min_le_of_right_le (D.weight_of_notMem h_end).le
    · rw [Set.indicator_of_notMem h_exponent]
      positivity
  · calc D.partnerMinTerm p S τ e ≤ D.weight τ / p ^ e := D.partnerMinTerm_le_div p S τ e
      _ ≤ D.weight τ := div_le_self (cast_nonneg _) (one_le_pow₀ (mod_cast hp.out.one_le))
      _ = D.a / D.x₁ := D.weight_of_notMem h_start

/-- Let `c ≥ 0`, `0 ∉ S τ`, and suppose that a near pair `(τ, e)` for `S` can occur only for
`e = e₀`, and that `κ(τ) / p ^ e₀ ≤ c + 1` if it occurs. Then
`R_τ(S) ≤ c + 1 + l₀ a / x₁ + 2 b / p ^ ⌈l₀ / 2⌉` (strengthening `2 b / (k p)` exponentially). -/
lemma partnerMinSum_le (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : D.Φ → Set ℕ}
    {τ : D.Φ} {e₀ : ℕ} {c : ℝ} (hS0 : 0 ∉ S τ) (hc : 0 ≤ c)
    (h_near : ∀ e : ℕ, D.IsNearPair p S τ e → e = e₀ ∧ (D.weight τ : ℝ) / p ^ e ≤ c + 1) :
    D.partnerMinSum p S τ ≤
      c + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2) := by
  -- Cut the series at `n = ⌈l₀ / 2⌉`.
  set n : ℕ := (l₀ D.towerExp + 1) / 2
  have hn_lower : l₀ D.towerExp ≤ 2 * n := by lia
  have hn_upper : 2 * n ≤ l₀ D.towerExp + 1 := by lia
  have h_term_le (e : ℕ) (he : e ∈ range n) :
      D.partnerMinTerm p S τ e ≤ (if e = e₀ then c + 1 else 0) + D.a / D.x₁ := by
    by_cases h_pair : D.IsNearPair p S τ e
    · obtain ⟨rfl, h_term⟩ := h_near e h_pair
      rw [ite_eq_left rfl]
      exact le_add_of_le_of_nonneg ((D.partnerMinTerm_le_div p S τ e).trans h_term) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        (D.partnerMinTerm_le_of_not_isNearPair hS0 (by grind) h_pair)
  have h_single : ∑ e ∈ range n, (if e = e₀ then c + 1 else 0) ≤ c + 1 := by
    simp [sum_ite_eq', apply_ite (· ≤ c + 1), add_nonneg hc zero_le_one]
  calc D.partnerMinSum p S τ = ∑ e ∈ range n, D.partnerMinTerm p S τ e + ∑' e : ℕ,
         D.partnerMinTerm p S τ (e + n) :=
        ((D.summable_partnerMinTerm S τ).sum_add_tsum_nat_add n).symm
    _ ≤ ∑ e ∈ range n, ((if e = e₀ then c + 1 else 0) + D.a / D.x₁) + 2 * D.b / (p : ℝ) ^ n :=
        add_le_add (sum_le_sum h_term_le) (D.tsum_partnerMinTerm_add_le_pow S τ n)
    _ ≤ c + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (p : ℝ) ^ n := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        have h_n_le : (n : ℝ) ≤ l₀ D.towerExp := mod_cast (show n ≤ l₀ D.towerExp by lia)
        have h_mul : (n : ℝ) * (D.a / D.x₁) ≤ l₀ D.towerExp * (D.a / D.x₁) :=
          mul_le_mul_of_nonneg_right h_n_le (by positivity)
        linarith

/-- For a prime `p ≤ k` and any `l`, the errors at one place add up to at most
`3 b / (k p) ≤ n♯ / p - 1 ≤ v(B)`. There are three errors: `3 (log b + 2) + x ^ 42 + 1`, which is at
most the weight `a / x₁` off the `b`-places; `l₀` times that weight; and `2 b / (k p)`. -/
lemma error_le_padicValNat_lossProduct (D : Data P) {p : ℕ} [hp : Fact p.Prime] (hk : p ≤ D.k)
    (l : ℕ) :
    3 * (D.logB + 2) + D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p) ≤
      padicValNat p (D.lossProduct l) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hk_pos : (0 : ℝ) < D.k := mod_cast D.k_pos
  have h_small : 3 * (D.logB + 2) + D.x ^ 42 + 1 ≤ D.a / D.x₁ := D.le_of_hasLogBound
  have h_one : (1 : ℝ) ≤ (l₀ D.towerExp + 1) * (D.a / D.x₁) :=
    one_le_mul_of_one_le_of_one_le (by simp) D.le_of_hasLogBound
  have h_gap : (l₀ D.towerExp + 1) * (D.a / D.x₁) ≤ D.b / (D.k * p) :=
    calc (l₀ D.towerExp + 1) * (D.a / D.x₁) ≤ (81 * D.towerExp + 1) * (D.a / D.x₁) := by
          grw [l₀_le_mul D.towerExp_ne_zero, cast_mul, cast_ofNat]
      _ ≤ D.b / (D.k * D.k) := D.le_of_hasLogBound
      _ ≤ D.b / (D.k * p) := by grw [hk]
  have h_length : 6 * (D.b / (D.k * p)) ≤ D.lossFactorCount / p := by
    grw [lossFactorCount, ← le_ceil, ← mul_div_assoc, div_div]
  calc 3 * (D.logB + 2) + D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p)
      ≤ 3 * (D.b / (D.k * p)) := by linarith [h_small, h_gap, mul_div_assoc 2 D.b (D.k * p)]
    _ ≤ D.lossFactorCount / p - 1 := by linarith [h_one, h_gap, h_length]
    _ ≤ padicValNat p (D.lossProduct l) := D.lossFactorCount_div_sub_one_le l

end Data

end New
