import SexticCompletedRowArithmetic

namespace GoldbachSexticCompletedRowSplit

open OAI
open OAI.ActualEisensteinCubic (O lambda)
open OAI.CanonicalQuadraticSieve (Supported fullRange mem_fullRange supported_primaryGenerator_ne_zero)
open OAI.CanonicalRowCompletion (rowTwist idealRowHom idealRowHom_argument_mul idealRowHom_norm)
open OAI.CompletedGauss (completedT norm_at_least_one primaryGenerator primaryGenerator_spec)
open OAI.ConcretePrimeRowBridge (idealGenerator span_idealGenerator idealGenerator_ne_zero
  rowNormDisk mem_rowNormDisk idealsUpTo mem_idealsUpTo)
open GoldbachSexticIdealPowerParts
open GoldbachSexticBadRowCompletion (badFactor exists_badFactor_mul_supported rowSize_mul)
open GoldbachSexticEisensteinCompletion (freeRange)
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul)
open scoped Classical BigOperators

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

abbrev FreePointTag := Fin 6 × Fin 6 × Oˣ

def twistFactor (u : FreePointTag) (D : Id) : O :=
  idealGenerator D ^ 6 * badFactor u.1.val u.2.1.val * (u.2.2 : O)

def shortPowers (K U : ℝ) : Finset Id :=
  (idealsUpTo ⌊U⌋₊).filter fun D => N[D] ^ 6 ≤ K

theorem shortPowers_norm_pow_le {K U : ℝ} {D : Id} (hD : D ∈ shortPowers K U) :
    N[D] ^ 6 ≤ K := (Finset.mem_filter.mp hD).2

theorem shortPowers_norm_ge_one {K U : ℝ} {D : Id} (hD : D ∈ shortPowers K U) :
    1 ≤ N[D] := by
  exact_mod_cast (mem_idealsUpTo.mp (Finset.mem_filter.mp hD).1).1

theorem shortPowers_norm_le {K U : ℝ} (hU : 0 ≤ U) {D : Id} (hD : D ∈ shortPowers K U) :
    N[D] ≤ U :=
  (Nat.le_floor_iff hU).1 (mem_idealsUpTo.mp (Finset.mem_filter.mp hD).1).2

theorem shortPowers_ne_zero {K U : ℝ} {D : Id} (hD : D ∈ shortPowers K U) :
    D ≠ 0 := by
  have hn : 1 ≤ Ideal.absNorm D := (mem_idealsUpTo.mp (Finset.mem_filter.mp hD).1).1
  have hp : 0 < Ideal.absNorm D := hn
  exact fun hz => hp.ne' (Ideal.absNorm_eq_zero_iff.mpr hz)

private theorem one_le_fiberCap {K U : ℝ} {D : Id} (hD : D ∈ shortPowers K U) :
    1 ≤ K / N[D] ^ 6 :=
  (le_div_iff₀ (pow_pos (zero_lt_one.trans_le (shortPowers_norm_ge_one hD)) 6)).2
    (by simpa only [one_mul] using shortPowers_norm_pow_le hD)

private theorem elementNorm_mul (a b : O) : elementNorm (a * b) = elementNorm a * elementNorm b :=
  rowSize_mul a b

private theorem elementNorm_pow (a : O) (k : ℕ) : elementNorm (a ^ k) = elementNorm a ^ k := by
  unfold elementNorm
  rw [← Ideal.span_singleton_pow, map_pow, Nat.cast_pow]

private theorem elementNorm_idealGenerator (I : Id) : elementNorm (idealGenerator I) = N[I] := by
  unfold elementNorm
  rw [span_idealGenerator]

private theorem elementNorm_primaryGenerator {I : Id} (hI : Supported I) :
    elementNorm (primaryGenerator I) = N[I] := by
  unfold elementNorm
  rw [(primaryGenerator_spec I (supported_primaryGenerator_ne_zero I hI)).1]

private theorem elementNorm_unit (u : Oˣ) : elementNorm (u : O) = 1 := by
  unfold elementNorm
  rw [Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.absNorm_top, Nat.cast_one]

private theorem elementNorm_ge_one {z : O} (hz : z ≠ 0) : 1 ≤ elementNorm z :=
  norm_at_least_one _ (Ideal.span_singleton_eq_bot.not.mpr hz)

private theorem freePoint_has_tag {z : O} (hz : z ≠ 0) :
    ∃ (u : FreePointTag) (G : Id), Supported G ∧ IsSixthPowerFree G ∧
      z = twistFactor u (sixthIdeal z) * primaryGenerator G := by
  let q := freePoint z
  have hq : q ≠ 0 := freePoint_ne_zero hz
  have hfree := freePoint_sixth_free hz
  let pLam : Id := Ideal.span {lambda}
  let pTwo : Id := Ideal.span {(2 : O)}
  let a := (normalizedFactors (Ideal.span {q} : Id)).count pLam
  let b := (normalizedFactors (Ideal.span {q} : Id)).count pTwo
  obtain ⟨g, hg, hprod⟩ := exists_badFactor_mul_supported hq
  change q = badFactor a b * g at hprod
  let G : Id := Ideal.span {g}
  have hbad : badFactor a b ≠ 0 := by
    intro he
    exact hq (by rw [hprod, he, zero_mul])
  have hFact :
      normalizedFactors (Ideal.span {q} : Id) =
        normalizedFactors (Ideal.span {badFactor a b} : Id) + normalizedFactors G := by
    rw [hprod, ← Ideal.span_singleton_mul_span_singleton,
      normalizedFactors_mul (Ideal.span_singleton_eq_bot.not.mpr hbad) hg.1]
  have hG : IsSixthPowerFree G := by
    refine ⟨hg.1, fun P => ?_⟩
    have h := hfree.2 P
    change (normalizedFactors (Ideal.span {q} : Id)).count P < 6 at h
    rw [hFact, Multiset.count_add] at h
    omega
  have hspan := (primaryGenerator_spec G (supported_primaryGenerator_ne_zero G hg)).1
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  refine ⟨(⟨a, hfree.2 pLam⟩, ⟨b, hfree.2 pTwo⟩, u), G, hg, hG, ?_⟩
  calc
    z = sixthGenerator z ^ 6 * q := row_eq_sixth_mul_freePoint hz
    _ = _ := by
      change sixthGenerator z ^ 6 * q =
        idealGenerator (sixthIdeal z) ^ 6 * badFactor a b * u.val * primaryGenerator G
      rw [hprod, ← hu]
      unfold sixthGenerator
      ring

private theorem short_point_mem_powers {K U : ℝ} (hK : 0 ≤ K) (hU : 0 ≤ U)
    {z : O} (hz : z ∈ shortRows K U) :
    sixthIdeal z ∈ shortPowers K U := by
  have hz' := (Finset.mem_filter.mp hz).1
  have hz0 := disk_point_ne_zero hz'
  have hN := norm_at_least_one (sixthIdeal z) (powerPart_ne_zero _)
  apply Finset.mem_filter.mpr
  refine ⟨mem_idealsUpTo.mpr ⟨by exact_mod_cast hN,
    (Nat.le_floor_iff hU).2 (Finset.mem_filter.mp hz).2⟩, ?_⟩
  have h := absNorm_powerPart_pow_le (Ideal.span_singleton_eq_bot.not.mpr hz0 : (Ideal.span {z} : Id) ≠ 0)
  have h' : N[sixthIdeal z] ^ 6 ≤ elementNorm z := by
    dsimp only [sixthIdeal, elementNorm]
    exact_mod_cast h
  exact h'.trans (disk_point_norm hK hz')

/-- Exact squarefree-column energy on the short part of the actual row disk. -/
theorem shortRows_energy_le_free_fibres (K U : ℝ) (hK : 1 ≤ K) (hU : 1 ≤ U)
    (cols : Finset Id) (a : Id → ℂ) (B : ℝ → ℝ) (hB : ∀ A : ℝ, 1 ≤ A → 0 ≤ B A)
    (hfree : ∀ A : ℝ, 1 ≤ A → ∀ c : Id → ℂ,
      (∑ I ∈ freeRange A, ‖∑ J ∈ cols, idealRowHom (primaryGenerator I) J * c J‖ ^ 2) ≤
        B A * ∑ J ∈ cols, ‖c J‖ ^ 2) :
    (∑ z ∈ shortRows K U, ‖∑ J ∈ cols, idealRowHom z J * a J‖ ^ 2) ≤
      216 * (∑ D ∈ shortPowers K U, B (K / N[D] ^ 6)) * ∑ J ∈ cols, ‖a J‖ ^ 2 := by
  let : Finite Oˣ := OAI.PrimaryIdealUnitReindex.finite_units
  let : Fintype Oˣ := Fintype.ofFinite _
  let rows := shortRows K U
  let tags : Finset FreePointTag := Finset.univ
  let powers := shortPowers K U
  let gen (z : O) (hz : z ∈ rows) :=
    freePoint_has_tag (disk_point_ne_zero (Finset.mem_filter.mp hz).1)
  let decompose (z : O) : FreePointTag × (Σ _ : Id, Id) :=
    if hz : z ∈ rows then ⟨(gen z hz).choose, ⟨sixthIdeal z, (gen z hz).choose_spec.choose⟩⟩
    else ⟨⟨0, 0, 1⟩, ⟨1, 1⟩⟩
  have hData (z : O) (hz : z ∈ rows) :
      Supported (decompose z).2.2 ∧ IsSixthPowerFree (decompose z).2.2 ∧
        z = twistFactor (decompose z).1 (decompose z).2.1 * primaryGenerator (decompose z).2.2 := by
    simp only [decompose, dite_eq_left hz]
    exact (gen z hz).choose_spec.choose_spec
  have hd (z : O) (hz : z ∈ rows) : (decompose z).2.1 = sixthIdeal z := by
    simp only [decompose, dite_eq_left hz]
  have hMem (z : O) (hz : z ∈ rows) :
      (decompose z).1 ∈ tags ∧ (decompose z).2.1 ∈ powers ∧
        (decompose z).2.2 ∈ freeRange (K / N[(decompose z).2.1] ^ 6) := by
    have hD : (decompose z).2.1 ∈ powers := hd z hz ▸ short_point_mem_powers
      (zero_le_one.trans hK) (zero_le_one.trans hU) hz
    have h := hData z hz
    refine ⟨Finset.mem_univ _, hD, Finset.mem_filter.mpr ⟨mem_fullRange.mpr ⟨h.1, ?_⟩, h.2.1⟩⟩
    have hnorm := disk_point_norm (zero_le_one.trans hK) (Finset.mem_filter.mp hz).1
    have hbad : badFactor (decompose z).1.1.val (decompose z).1.2.1.val ≠ 0 := by
      intro he
      have hz0 := disk_point_ne_zero (Finset.mem_filter.mp hz).1
      apply hz0
      rw [h.2.2, twistFactor, he, mul_zero, zero_mul, zero_mul]
    rw [h.2.2, elementNorm_mul, twistFactor, elementNorm_mul, elementNorm_mul,
      elementNorm_pow, elementNorm_idealGenerator, elementNorm_unit, mul_one,
      elementNorm_primaryGenerator h.1] at hnorm
    have hN : 0 < N[(decompose z).2.1] ^ 6 :=
      pow_pos (zero_lt_one.trans_le (shortPowers_norm_ge_one hD)) _
    apply (le_div_iff₀ hN).2
    calc
      _ = N[(decompose z).2.1] ^ 6 * N[(decompose z).2.2] := mul_comm _ _
      _ ≤ (N[(decompose z).2.1] ^ 6 *
          elementNorm (badFactor (decompose z).1.1.val (decompose z).1.2.1.val)) * N[(decompose z).2.2] :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN.le (elementNorm_ge_one hbad)) (Nat.cast_nonneg _)
      _ ≤ K := hnorm
  have hInj : Set.InjOn decompose (↑rows : Set O) := by
    intro z hz w hw he
    rw [(hData z hz).2.2, (hData w hw).2.2, he]
  have hEntry (z : O) (hz : z ∈ rows) (J : Id) (_ : J ∈ cols) :
      idealRowHom z J = idealRowHom (primaryGenerator (decompose z).2.2) J *
        idealRowHom (twistFactor (decompose z).1 (decompose z).2.1) J := by
    calc
      _ = idealRowHom (twistFactor (decompose z).1 (decompose z).2.1 *
          primaryGenerator (decompose z).2.2) J :=
        congrArg (fun w => idealRowHom w J) (hData z hz).2.2
      _ = _ := by rw [idealRowHom_argument_mul, mul_comm]
  have hUCard : Fintype.card Oˣ = 6 := by
    rw [← Nat.card_eq_fintype_card, OAI.PrimaryIdealUnitReindex.card_units_eq_six]
  have hcard : tags.card = 216 := by
    simp only [tags, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hUCard]
  have result := GoldbachSexticSixthPowerCompletion.energy_le_card_mul_sum rows tags powers
    (fun D => freeRange (K / N[D] ^ 6)) cols decompose hInj hMem
    (fun z J => idealRowHom z J) (fun I J => idealRowHom (primaryGenerator I) J)
    (fun tag D J => idealRowHom (twistFactor tag D) J) hEntry (fun tag _ D _ J _ => idealRowHom_norm _ _)
    (fun D => B (K / N[D] ^ 6)) (fun D hD => hB _ (one_le_fiberCap hD))
    (fun D hD c => hfree _ (one_le_fiberCap hD) c) a
  rw [hcard, Nat.cast_ofNat] at result
  exact result

end
end GoldbachSexticCompletedRowSplit

#print axioms GoldbachSexticCompletedRowSplit.shortRows_energy_le_free_fibres
