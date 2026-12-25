import Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHn
import Conjectures.Bsd.ShaAvTapeP457SolProfHn.OpBase
import Conjectures.Bsd.ShaAvTapeP457SolProfHn.OpRadix

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Assembles complete `opFacts_of_script : ∀ D : Script, OpFacts D` combining
`OpBase.lean` (from `saturation`) with pure-Mathlib `Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod.op_radix` and `Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod.op_rat_mul`.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvTapeP457SolProfHn (op_good_one op_cost_nonneg op_good_rat op_good_qpow op_cost_qpow script_scalar_one script_pow_ne_zero script_pow_zero script_rat_pow)

theorem opFacts_of_script (D : Script) : OpFacts D where
  good_one := (op_good_one (Fits.large D.S (n := D.n))).1
  cost_one := (op_good_one (Fits.large D.S (n := D.n))).2
  scalar_one := script_scalar_one D
  one_ne_zero := by
    have h0 := script_pow_ne_zero D ⟨2, Nat.prime_two⟩ 0
    have h1 := script_pow_zero D ⟨2, Nat.prime_two⟩
    exact fun he => h0 (by rw [h1]; exact he)
  cost_nonneg hf := op_cost_nonneg (Fits.large D.S (n := D.n)) hf
  good_rat hf := op_good_rat hf
  rat_mul hf hg := Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod.op_rat_mul hf hg
  good_qpow q _ hd := (op_good_qpow q hd).1
  cost_qpow q _ hd := op_cost_qpow q hd
  rat_qpow q d := script_rat_pow D q d
  radix hf p _ _ hd he hc := Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod.op_radix hf p hd he hc

end Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod
