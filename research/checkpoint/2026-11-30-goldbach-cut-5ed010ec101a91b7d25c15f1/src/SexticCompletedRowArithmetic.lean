import SexticDirectDetectorActual

namespace GoldbachSexticCompletedRowSplit

open OAI
open OAI.ActualEisensteinCubic (O lambda)
open OAI.CanonicalQuadraticSieve (Supported fullRange mem_fullRange)
open OAI.CanonicalRowCompletion (rowTwist idealRowHom)
open OAI.CompletedGauss (completedT norm_at_least_one primaryGenerator primaryGenerator_spec)
open OAI.ConcretePrimeRowBridge (idealGenerator span_idealGenerator idealGenerator_ne_zero
  rowNormDisk mem_rowNormDisk idealsUpTo mem_idealsUpTo)
open OAI.SecondPassArithmetic (normHeightTwist)
open GoldbachSexticIdealPowerParts
open UniqueFactorizationMonoid (normalizedFactors)
open scoped Classical BigOperators ContDiff SchwartzMap

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def elementNorm (z : O) : ℝ := N[Ideal.span {z}]

def sixthIdeal (z : O) : Id := powerPart (Ideal.span {z})

def sixthGenerator (z : O) : O := idealGenerator (sixthIdeal z)

theorem sixthGenerator_ne_zero (z : O) : sixthGenerator z ≠ 0 :=
  idealGenerator_ne_zero _ (powerPart_ne_zero _)

theorem sixthGenerator_norm (z : O) : elementNorm (sixthGenerator z) = N[sixthIdeal z] := by
  unfold elementNorm sixthGenerator
  rw [span_idealGenerator]

private theorem exists_freePoint {z : O} (hz : z ≠ 0) :
    ∃ a : O, z = sixthGenerator z ^ 6 * a ∧
      (Ideal.span {a} : Id) = freePart (Ideal.span {z} : Id) := by
  let J : Id := freePart (Ideal.span {z} : Id)
  let b := idealGenerator J
  have hI : (Ideal.span {z} : Id) ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hz
  have hspan : (Ideal.span {sixthGenerator z ^ 6 * b} : Id) = Ideal.span {z} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
      sixthGenerator, span_idealGenerator, show (Ideal.span {b} : Id) = J from span_idealGenerator J]
    exact powerPart_pow_mul_freePart hI
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  refine ⟨u.val * b, ?_, ?_⟩
  · calc
      z = (sixthGenerator z ^ 6 * b) * u.val := hu.symm
      _ = _ := by ac_rfl
  · rw [Ideal.span_singleton_mul_left_unit u.isUnit]
    exact span_idealGenerator J

def freePoint (z : O) : O := if hz : z ≠ 0 then (exists_freePoint hz).choose else 1

theorem row_eq_sixth_mul_freePoint {z : O} (hz : z ≠ 0) :
    z = sixthGenerator z ^ 6 * freePoint z := by
  rw [freePoint, dite_eq_left hz]
  exact (exists_freePoint hz).choose_spec.1

theorem span_freePoint {z : O} (hz : z ≠ 0) :
    (Ideal.span {freePoint z} : Id) = freePart (Ideal.span {z} : Id) := by
  rw [freePoint, dite_eq_left hz]
  exact (exists_freePoint hz).choose_spec.2

theorem freePoint_sixth_free {z : O} (hz : z ≠ 0) :
    IsSixthPowerFree (Ideal.span {freePoint z} : Id) := by
  rw [span_freePoint hz]
  exact freePart_isSixthPowerFree _

theorem freePoint_ne_zero {z : O} (hz : z ≠ 0) : freePoint z ≠ 0 :=
  Ideal.span_singleton_eq_bot.not.mp (freePoint_sixth_free hz).1

def shortRows (K U : ℝ) : Finset O :=
  (rowNormDisk ⌊K⌋₊).filter fun z => N[sixthIdeal z] ≤ U

def longRows (K U : ℝ) : Finset O :=
  (rowNormDisk ⌊K⌋₊).filter fun z => U < N[sixthIdeal z]

theorem disk_sum_split {M : Type*} [AddCommMonoid M] (K U : ℝ) (F : O → M) :
    (∑ z ∈ rowNormDisk ⌊K⌋₊, F z) =
      (∑ z ∈ shortRows K U, F z) + ∑ z ∈ longRows K U, F z := by
  simpa only [shortRows, longRows, not_le] using
    (Finset.sum_filter_add_sum_filter_not (rowNormDisk ⌊K⌋₊) (fun z => N[sixthIdeal z] ≤ U) F).symm

theorem disk_point_ne_zero {K : ℝ} {z : O} (hz : z ∈ rowNormDisk ⌊K⌋₊) : z ≠ 0 := by
  intro he
  subst z
  simpa only [Ideal.span_singleton_zero, Ideal.absNorm_bot, lt_self_iff_false] using
    (mem_rowNormDisk.mp hz).1

theorem disk_point_norm {K : ℝ} (hK : 0 ≤ K) {z : O} (hz : z ∈ rowNormDisk ⌊K⌋₊) :
    elementNorm z ≤ K :=
  (Nat.cast_le.mpr (mem_rowNormDisk.mp hz).2).trans (Nat.floor_le hK)

theorem shortRows_norm_sixth {K U : ℝ} {z : O} (hz : z ∈ shortRows K U) :
    elementNorm (sixthGenerator z) ≤ U := by
  rw [sixthGenerator_norm]
  exact (Finset.mem_filter.mp hz).2

theorem longRows_norm_sixth {K U : ℝ} {z : O} (hz : z ∈ longRows K U) :
    U ≤ elementNorm (sixthGenerator z) := by
  rw [sixthGenerator_norm]
  exact (Finset.mem_filter.mp hz).2.le

end
end GoldbachSexticCompletedRowSplit

#print axioms GoldbachSexticCompletedRowSplit.disk_sum_split
