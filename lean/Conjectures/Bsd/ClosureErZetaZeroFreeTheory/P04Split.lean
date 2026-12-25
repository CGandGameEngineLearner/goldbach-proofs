import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB

/-!
Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
OAI/NumberTheory/RankCircuits/Analytic/Zeta/Split
Adapted to the definitions exported by ClosureExportErUpperMegaB.
-/

noncomputable section



namespace Conjectures.Bsd.ErUpperMegaB.Zeta

open NumberField
variable (K : Type*) [Field K] [NumberField K]

instance bp_prime (p : Nat.Primes) : (bp p).IsPrime := by
  have h := Nat.prime_iff_prime_int.mp p.property
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h

lemma bp_nonzero (p : Nat.Primes) : bp p ≠ ⊥ := by
  rw [bp, Ne, Ideal.span_singleton_eq_bot]
  exact (Nat.prime_iff_prime_int.mp p.property).ne_zero

variable [IsGalois ℚ K] (p : Nat.Primes)

lemma factor_count : efac K p * (ffac K p * gfac K p) = Module.finrank ℚ K := by
  rw [← mul_assoc, mul_comm]
  exact (Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (bp p) (𝓞 K) Gal(K/ℚ)).trans (IsGalois.card_aut_eq_finrank ℚ K)

private lemma pos : 0 < efac K p ∧ 0 < ffac K p ∧ 0 < gfac K p := by
  simp only [Nat.pos_iff_ne_zero, ← mul_ne_zero_iff, factor_count]
  exact Module.finrank_pos.ne'

lemma efac_pos : 0 < efac K p := (pos K p).1
lemma ffac_pos : 0 < ffac K p := (pos K p).2.1
lemma gfac_pos : 0 < gfac K p := (pos K p).2.2

lemma finite_over : Finite (Over K p) := by
  exact (Set.finite_of_ncard_ne_zero (gfac_pos K p).ne').to_subtype

lemma norm_over (P : Over K p) : Ideal.absNorm P.1 = p.val ^ ffac K p := by
  rw [ffac, Ideal.inertiaDegIn_eq_inertiaDeg (bp p) P.1 Gal(K/ℚ)]
  have : P.1.LiesOver (Ideal.span {(p.val : ℤ)}) := P.property.2
  exact (Ideal.pow_inertiaDeg p.val P.1).symm

end Conjectures.Bsd.ErUpperMegaB.Zeta
