import Conjectures.Bsd.ClosureShaAvTapeV1
import Conjectures.Bsd.ShaAvTapeP457SolProfHn.Solutions
import Conjectures.Bsd.ShaAvTapeP457SolProfHn.Perturb
import Conjectures.Bsd.ShaAvTapeP457SolProfHn.OpFactsProof

/-
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete proof of L-bsd-sha-av-tape-p457-sol-prof-hn:
  Conjectures.Bsd.ShaAvTapeV1.BlockTape6VerticalSolProfHN.

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- Vert/Put/Red/Charts/Win + Digits/Spot/Rebate + OnLat/OnSol/Growth/NeutralProof
- Delay/Loss/LossCompare/Profile/HNProof/Perturb + pure-Mathlib Radix
-/

noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvTapeV1

theorem Conjectures.Bsd.ShaAvTapeP457SolProfHn :
    Conjectures.Bsd.ShaAvTapeV1.BlockTape6VerticalSolProfHN := by
  refine ⟨fun {D} S t0 hreg hsat hgen hdig => ?_⟩
  obtain ⟨vert, put, ⟨ch⟩⟩ :=
    Conjectures.Bsd.ShaAvTapeP457SolProfHn.exists_vert_put_charts S t0
  let t : Tape S := { t0 with vert := vert, put := put }
  have hreg' : RegisterOk t := by cases hreg; constructor <;> assumption
  have hsat' : SaturationOk t := by cases hsat; constructor <;> assumption
  have hgen' : GenerationOk t := by cases hgen; constructor <;> assumption
  have hdig' : DigitsOk t := by cases hdig; constructor <;> assumption
  have hlow : t.digit = Conjectures.Bsd.ShaAvTapeP457SolProfHn.sqLow S :=
    Conjectures.Bsd.ShaAvTapeP457SolProfHn.t_digit_eq_sqLow t hdig'
  have hv : VerticalOk t :=
    Conjectures.Bsd.ShaAvTapeP457SolProfHn.t_verticalOk t ch hreg' hsat' hlow
  have hsol : SolutionsOk t :=
    Conjectures.Bsd.ShaAvTapeP457SolProfHn.t_solutionsOk t ch hreg' hsat' hlow
  have hsq : Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod.SqFacts S :=
    { send_one_self := fun w => Conjectures.Bsd.ShaAvTapeP457SolProfHn.cab_send_one_self S.toCabinet w
      len_sat_increment := fun hreg'' hsat'' _ _ hle X =>
        Conjectures.Bsd.ShaAvTapeP457SolProfHn.t_len_sat_increment _ hreg'' hsat'' hle X }
  have hop := Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod.opFacts_of_script D
  obtain ⟨hprof, hhn⟩ :=
    Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod.profiles_and_hn
      t hop hsq hreg' hsat' hgen' hv hsol
      (fun B {X} hX => Conjectures.Bsd.ShaAvTapeP457SolProfHn.t_sec_growth' t ch hreg' hsat' hlow B hX)
      (fun {A B} hAB => Conjectures.Bsd.ShaAvTapeP457SolProfHn.t_sol_le_of_lat_le t ch hAB)
  exact ⟨vert, put, hv, hsol, hprof, hhn⟩
