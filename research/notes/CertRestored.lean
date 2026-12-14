/-
Copyright (c) 2026 The Goldbach Project Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Restoring the five vanished Ramanujan-sum certificates

`Conjectures.Goldbach.Cert25` proves Kluyver's identity for every modulus: for
`Nat.Coprime a q`,

  `∑ b ∈ (range q).filter (Nat.Coprime · q), exp (2 * π * a * b / q * I) = moebius q`.

The catalogue marks `Cert18`, `Cert49`, `Cert64`, `Cert121` and `Cert125` as
proved, but the modules registered for them do not exist in the tree (they were
retired together with the legacy `PEqualNP.Outside` namespace).  Each of them is
an immediate corollary of Kluyver's identity once we note that all five moduli
are *not* squarefree, so `moebius q = 0`.

This file records the five statements with complete proofs.
-/

import Mathlib
import Conjectures.Goldbach.Cert25

open ArithmeticFunction
open scoped BigOperators

namespace GoldbachResearch.CertRestored

/-- `18 = 2 * 3 ^ 2` is not squarefree, so `moebius 18 = 0`. -/
theorem moebius_eighteen : moebius 18 = (0 : ℤ) := by
  simp only [moebius, coe_mk, cardFactors_apply,
    Nat.squarefree_iff_nodup_primeFactorsList (by decide : 18 ≠ 0),
    Nat.primeFactorsList_ofNat]
  decide

/-- `49 = 7 ^ 2` is not squarefree, so `moebius 49 = 0`. -/
theorem moebius_fortyNine : moebius 49 = (0 : ℤ) := by
  simp only [moebius, coe_mk, cardFactors_apply,
    Nat.squarefree_iff_nodup_primeFactorsList (by decide : 49 ≠ 0),
    Nat.primeFactorsList_ofNat]
  decide

/-- `64 = 2 ^ 6` is not squarefree, so `moebius 64 = 0`. -/
theorem moebius_sixtyFour : moebius 64 = (0 : ℤ) := by
  simp only [moebius, coe_mk, cardFactors_apply,
    Nat.squarefree_iff_nodup_primeFactorsList (by decide : 64 ≠ 0),
    Nat.primeFactorsList_ofNat]
  decide

/-- `121 = 11 ^ 2` is not squarefree, so `moebius 121 = 0`. -/
theorem moebius_hundredTwentyOne : moebius 121 = (0 : ℤ) := by
  simp only [moebius, coe_mk, cardFactors_apply,
    Nat.squarefree_iff_nodup_primeFactorsList (by decide : 121 ≠ 0),
    Nat.primeFactorsList_ofNat]
  decide

/-- `125 = 5 ^ 3` is not squarefree, so `moebius 125 = 0`. -/
theorem moebius_hundredTwentyFive : moebius 125 = (0 : ℤ) := by
  simp only [moebius, coe_mk, cardFactors_apply,
    Nat.squarefree_iff_nodup_primeFactorsList (by decide : 125 ≠ 0),
    Nat.primeFactorsList_ofNat]
  decide

/-- Register entry `L-goldbach-cert-18`. -/
theorem Conjectures.Goldbach.Cert18 :
    ∀ a : ℕ, Nat.Coprime a 18 →
      (∑ b ∈ (Finset.range 18).filter (fun b => Nat.Coprime b 18),
        Complex.exp (((2 * Real.pi * (a : ℝ) * b / 18 : ℝ) : ℂ) * Complex.I)) /
        (6 : ℂ) = (0 : ℂ) / 6 := by
  intro a ha
  refine congrArg (fun z : ℂ => z / 6)
    ((GoldbachCert_25.kluyver 18 a (by decide) ha).trans ?_)
  exact_mod_cast moebius_eighteen

/-- Register entry `L-goldbach-cert-49`. -/
theorem Conjectures.Goldbach.Cert49 :
    ∀ a : ℕ, Nat.Coprime a 49 →
      (∑ b ∈ (Finset.range 49).filter (fun b => Nat.Coprime b 49),
        Complex.exp (((2 * Real.pi * (a : ℝ) * b / 49 : ℝ) : ℂ) * Complex.I)) /
        (42 : ℂ) = (0 : ℂ) / 42 := by
  intro a ha
  refine congrArg (fun z : ℂ => z / 42)
    ((GoldbachCert_25.kluyver 49 a (by decide) ha).trans ?_)
  exact_mod_cast moebius_fortyNine

/-- Register entry `L-goldbach-cert-64`. -/
theorem Conjectures.Goldbach.Cert64 :
    ∀ a : ℕ, Nat.Coprime a 64 →
      (∑ b ∈ (Finset.range 64).filter (fun b => Nat.Coprime b 64),
        Complex.exp (((2 * Real.pi * (a : ℝ) * b / 64 : ℝ) : ℂ) * Complex.I)) /
        (32 : ℂ) = (0 : ℂ) / 32 := by
  intro a ha
  refine congrArg (fun z : ℂ => z / 32)
    ((GoldbachCert_25.kluyver 64 a (by decide) ha).trans ?_)
  exact_mod_cast moebius_sixtyFour

/-- Register entry `L-goldbach-cert-121`. -/
theorem Conjectures.Goldbach.Cert121 :
    ∀ a : ℕ, Nat.Coprime a 121 →
      (∑ b ∈ (Finset.range 121).filter (fun b => Nat.Coprime b 121),
        Complex.exp (((2 * Real.pi * (a : ℝ) * b / 121 : ℝ) : ℂ) * Complex.I)) /
        (110 : ℂ) = (0 : ℂ) / 110 := by
  intro a ha
  refine congrArg (fun z : ℂ => z / 110)
    ((GoldbachCert_25.kluyver 121 a (by decide) ha).trans ?_)
  exact_mod_cast moebius_hundredTwentyOne

/-- Register entry `L-goldbach-cert-125`. -/
theorem Conjectures.Goldbach.Cert125 :
    ∀ a : ℕ, Nat.Coprime a 125 →
      (∑ b ∈ (Finset.range 125).filter (fun b => Nat.Coprime b 125),
        Complex.exp (((2 * Real.pi * (a : ℝ) * b / 125 : ℝ) : ℂ) * Complex.I)) /
        (100 : ℂ) = (0 : ℂ) / 100 := by
  intro a ha
  refine congrArg (fun z : ℂ => z / 100)
    ((GoldbachCert_25.kluyver 125 a (by decide) ha).trans ?_)
  exact_mod_cast moebius_hundredTwentyFive

end GoldbachResearch.CertRestored
