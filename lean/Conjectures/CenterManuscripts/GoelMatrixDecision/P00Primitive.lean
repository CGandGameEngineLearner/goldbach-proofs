import Conjectures.CenterManuscripts.FieldBoundedRootTable
import Conjectures.CenterManuscripts.GoelMatrixDecision.N10Bound

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Primrec

theorem factorial_p : Primrec Nat.factorial := by
  have h : Primrec₂ (fun n m : ℕ ↦ (n+1)*m) :=
    (nat_mul.comp (nat_add.comp fst (const 1)) snd).to₂
  apply (nat_rec₁ 1 h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.factorial_succ, ih]

theorem dim_p : Primrec scale.dim :=
  RootC.powP.comp (const 2) (RootC.powP.comp (const 2) Primrec.id)

theorem size_p : Primrec scale.size :=
  RootC.powP.comp (const 2) dim_p
end OrbitMeet
