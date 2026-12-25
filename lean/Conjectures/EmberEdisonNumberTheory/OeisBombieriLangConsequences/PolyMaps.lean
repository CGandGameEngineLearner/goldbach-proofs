import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Alpöge's statement file `FueterPolyaExplicit.lean`, verbatim except that `theorem statement : Statement := sorry` is removed. -/

namespace FueterPolyaExplicit

namespace Arithmetic.Deduction.RationalValues

def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

end Arithmetic.Deduction.RationalValues

def Statement : Prop :=
  Arithmetic.Deduction.RationalValues.InjectiveFrom 421

end FueterPolyaExplicit

set_option linter.unusedVariables false

/-! ## Alpöge's statement file `FueterPolyaConjecture.lean`, verbatim except that `theorem statement : Statement := sorry` is removed (its duplicate `import`/`set_option` header lines are merged into the header above). -/

namespace FueterPolyaConjecture

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ

def evaluation (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

def integerEvaluation (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ := evaluation f ((z.1 : ℚ), (z.2 : ℚ))

def NotOntoNat : Prop := ∀ f : BinaryPolynomial, Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)

def PairingUnique : Prop := ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
  (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1

def NoIntPairing : Prop := ∀ f : BinaryPolynomial, ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

end Arithmetic.Deduction.BinaryValues

end

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

def NoRatPairing : Prop := ∀ f : MvPolynomial (Fin 2) ℚ,
  ¬ Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f

def RatInjective (N : ℕ) : Prop := ∀ n : ℕ, Odd n → N < n → Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n

end Arithmetic.Deduction.RationalValues

end

namespace Arithmetic.ConstantTuple

def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

end Arithmetic.ConstantTuple

namespace Arithmetic.BoundConstants.ConstantFamily

def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k

end Arithmetic.BoundConstants.ConstantFamily

namespace Arithmetic.BoundConstants

def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)

def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k

def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2

def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))

end Arithmetic.BoundConstants

namespace Arithmetic.BoundConstants

def constantZero : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant

end Arithmetic.BoundConstants

namespace Arithmetic

def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def kappa1 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)

end Arithmetic

namespace Arithmetic.Roth.Subspace

def kappa2 (m Ds : ℕ) : ℕ := (2 * Ds + 2) ^ 4 ^ m + (m + 1) * Ds

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa3 (d : ℕ) : ℕ := 16 * (d + 1) ^ 2

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa4 (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)

def kappa5 (N t : ℕ) : ℕ := kappa4 N t ^ 2

def kappa6 (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1

def kappa7 (N q : ℕ) : ℕ := N + (kappa6 N q + 1) * N + kappa6 N q

def kappa8 (N q : ℕ) : ℕ := kappa6 N q + 2 * kappa7 N q + 4

def kappa9 (N q t : ℕ) : ℕ := 16 * N * kappa8 N q * (t + 1)

def kappa10 (N q t : ℕ) : ℕ := 4 ^ ((kappa9 N q t + 3 + kappa6 N q + 1) / 2) - 1

def kappa11 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) + 1

def kappa12 (N q d t : ℕ) : ℕ := (4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) + 8 * kappa11 N q d t + 5

def kappa13 (N q d t : ℕ) : ℕ := d * ((kappa10 N q t + 1) * N * (kappa9 N q t + kappa8 N q) + 1)

def kappa14 (N q d t : ℕ) : ℕ := N * (kappa9 N q t + kappa8 N q) * kappa12 N q d t

def kappa15 (N q t : ℕ) : ℕ := kappa9 N q t * N * kappa5 N t

def kappa16 (N q d t : ℕ) : ℕ := kappa2 (kappa10 N q t) (kappa14 N q d t)

def kappa17 (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q d t +
    2 * kappa16 N q d t * N)

def kappa18 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * kappa16 N q d t
  | j + 2 => kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u)

def kappa19 (N q d t u j : ℕ) : ℕ := 4 * (kappa18 N q d t u (j - 1) + kappa16 N q d t) + 2 + kappa17 N q d t u

def kappa20 (N q t : ℕ) : ℕ := q * (kappa5 N t + 1) ^ N

def kappa21 (N q d t : ℕ) : ℕ :=
  4 * kappa11 N q d t * kappa13 N q d t + 4 * kappa11 N q d t + kappa15 N q t * kappa20 N q t * (8 * d * N + 8) + 4 * N + 4

def kappa22 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t + kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) +
    kappa21 N q d t + kappa20 N q t + 10) ^ 8

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa23 (cI cN cP : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d + 4) * (cI N q d t u + cN N q d t u + cP N q d t u + 1)

def kappa24 (N d : ℕ) : ℕ := 16 * (d + 1) ^ 2 + (d + 1) * N ^ 2 + (d + 1) * N + 2 * N + d + 3

def kappa25 (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (kappa13 N q d t + 1) * kappa24 N d

def kappa26 (N q d t _u : ℕ) : ℕ :=
  kappa3 d * (2 + kappa20 N q t * d + (d + 2) * kappa15 N q t * kappa20 N q t + kappa15 N q t * kappa20 N q t * d +
    kappa20 N q t + kappa5 N t * kappa20 N q t * d + kappa5 N t * d) + N + 1

def kappa27 (N q d t u : ℕ) : ℕ := 2 * N.factorial + 64 * (d + 1) ^ 3 * (u + 1) * N

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa28 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23 kappa25 kappa26 kappa27

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa29 (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * kappa22 N q d t u ^ 2) + 1) * (cF N q d t u + 1)

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa30 (heightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  heightThreshold N q d t u + (u + 1) + 6 * d ^ 2 * N ^ 2

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa31 (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ := (B (blockSize k) + 1) * (blockSize k + 1)

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa32 (d : ℕ) : ℕ := 2 * d * (d + 1)

def kappa33 (C : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun n _ d => 2 ^ n * n + n ^ 2 + n * C d

def kappa34 (n R d : ℕ) : ℕ := 6 * ((n + 1) ^ 2 * (d + 1) ^ 2 * (R ^ n + d + 2))

def kappa35 (C₃ : ℕ → ℕ → ℕ → ℕ) (n R d : ℕ) : ℕ :=
  n * C₃ n R d + 16 * (R ^ n + 1) * 2 ^ n * (n + 1) ^ 3

def kappa36 (d : ℕ) : ℕ := 2 * d + 2

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa37 (heightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ Cₑ : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + Cₑ n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, heightThreshold (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def kappa38 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + Cₚ d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa39 (heightThreshold : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ Cₑ C₇ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => kappa38 (kappa37 heightThreshold C₃ Cₑ) C₃ C₇ (fun _ _ _ => 0) Cₚ n (n + 1) d t

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def kappa40 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

open Arithmetic.BoundConstants

def kappa41 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30 (kappa29 (kappa31 constantZero blockSize) kappa28)

end Arithmetic.Roth.Subspace

namespace Arithmetic.Deduction.RationalValues

open Arithmetic.Roth.Subspace in
def subspaceConstant : ℕ → ℕ → ℕ → ℕ :=
  kappa40 (kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)

def sumOfTwoBounds (A : ℕ → ℕ → ℕ → ℕ) : ℕ := A 2 1 0 + A 3 1 0

def termsConst : ℕ := sumOfTwoBounds subspaceConstant

end Arithmetic.Deduction.RationalValues

def IntegerStatement : Prop :=
  Arithmetic.Deduction.BinaryValues.PairingUnique ∧
  Arithmetic.Deduction.BinaryValues.NotOntoNat ∧
  Arithmetic.Deduction.BinaryValues.NoIntPairing

def RationalStatement (c : ℕ) : Prop :=
  Arithmetic.Deduction.RationalValues.NoRatPairing ∧
  ∀ A : ℕ, A = c → Arithmetic.Deduction.RationalValues.RatInjective (24 + 2 * A)

def RationalCase : Prop :=
  RationalStatement Arithmetic.Deduction.RationalValues.termsConst

def Statement : Prop :=
  IntegerStatement ∧ RationalCase

end FueterPolyaConjecture

/-! ## The MathOverflow 21003 statement, verbatim from google-deepmind/formal-conjectures
(`FormalConjectures/Mathoverflow/21003.lean`, commit `ebeedec`), as a proposition. -/

namespace Mathoverflow21003

/-- The statement of `Mathoverflow21003.mathoverflow_21003`: there is a polynomial
`f(x, y) ∈ ℚ[x, y]` inducing a bijection `ℚ × ℚ → ℚ`. -/
def Statement : Prop :=
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Bijective fun x ↦ f.eval x

end Mathoverflow21003

namespace PolynomialMapsFromAlpoge

/-- The evaluation map on `Fin 2 → ℚ` and the map on `ℚ × ℚ` used in Alpöge's files agree up to the
standard equivalence `ℚ × ℚ ≃ (Fin 2 → ℚ)`. -/
lemma eval_comp_equiv (f : MvPolynomial (Fin 2) ℚ) :
    (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) =
      (fun x : Fin 2 → ℚ => f.eval x) ∘ (finTwoArrowEquiv ℚ).symm := by
  funext z
  simp [finTwoArrowEquiv]

/-- **MathOverflow 21003 has a negative answer.** Alpöge's proposition `NoRatPairing` (no
polynomial `f(x, y) ∈ ℚ[x, y]` induces a bijection `ℚ × ℚ → ℚ`) refutes the formal-conjectures
statement `mathoverflow_21003`, which writes pairs of rationals as functions `Fin 2 → ℚ`. -/
theorem not_mathoverflow_21003_of_noRatPairing
    (h : FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.NoRatPairing) :
    ¬ Mathoverflow21003.Statement := by
  rintro ⟨f, hf⟩
  apply h f
  rw [eval_comp_equiv]
  exact hf.comp (finTwoArrowEquiv ℚ).symm.bijective

/-- The same from Alpöge's full `FueterPolyaConjecture` statement (`NoRatPairing` is one of its
conjuncts). -/
theorem not_mathoverflow_21003_of_alpoge (h : FueterPolyaConjecture.Statement) :
    ¬ Mathoverflow21003.Statement :=
  not_mathoverflow_21003_of_noRatPairing h.2.1

/-- **Friedman's question has a positive answer.** Under Alpöge's `FueterPolyaExplicit` statement,
some polynomial `f(x, y) ∈ ℚ[x, y]` (namely `x^n + 3 y^n` for a suitable odd `n`) induces an injection
`ℚ × ℚ → ℚ`. -/
theorem friedman_of_alpoge (h : FueterPolyaExplicit.Statement) :
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun x : Fin 2 → ℚ ↦ f.eval x := by
  set T := (fun x : ℕ => 2 ^ x)^[6] 421 with hT
  have hinj := h (2 * T + 1) ⟨T, by ring⟩ (by omega)
  refine ⟨MvPolynomial.X 0 ^ (2 * T + 1) + 3 * MvPolynomial.X 1 ^ (2 * T + 1), ?_⟩
  intro x y hxy
  have key : (x 0, x 1) = (y 0, y 1) := by
    apply hinj
    simpa using hxy
  simp only [Prod.mk.injEq] at key
  funext i
  fin_cases i
  · exact key.1
  · exact key.2

/-- The same, in the `ℚ × ℚ` form used by Alpöge: for every odd `n ≥ (2^·)^[6] 421` the polynomial
`x^n + 3 y^n` is injective on `ℚ × ℚ` (this is Alpöge's statement itself, recorded for reference). -/
theorem zagier_type_injective (h : FueterPolyaExplicit.Statement) (n : ℕ) (hn : Odd n)
    (hbig : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) :
    Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n :=
  h n hn hbig

end PolynomialMapsFromAlpoge

#print axioms PolynomialMapsFromAlpoge.not_mathoverflow_21003_of_noRatPairing
#print axioms PolynomialMapsFromAlpoge.not_mathoverflow_21003_of_alpoge
#print axioms PolynomialMapsFromAlpoge.friedman_of_alpoge
