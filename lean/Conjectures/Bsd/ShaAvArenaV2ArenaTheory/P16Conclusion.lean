import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P15Shift
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P12Transfer
import Conjectures.Bsd.ShaFinitenessNumberField.Part092
-- SPDX-License-Identifier: Apache-2.0

/-! Adapted from Conjectures.Bsd.ShaFinitenessNumberField.
The scalar construction below uses precision 9 times scale times P
for the transferred matrix data. The rest of the argument is imported. -/

-- Win
section
open scoped OAI.NumberTheory.RFS.BsdFinite
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Win.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P125 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS

namespace Assembly
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Activation Terminal
open Filter Topology

set_option maxRecDepth 18000 in
private lemma narrowV (s : Finset ℚ) :
    ∃ d, 0 < d ∧ ∀ t ∈ s, d ≤ scale t / 10 :=
  Eventually.exists (f := 𝓝[>] (0 : ℝ))
    (Eventually.and self_mem_nhdsWithin ((eventually_all_finset s).mpr fun t _ =>
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by have := scale_pos t; positivity))))

theorem access9 {u : ParamV} (a : ActDataV u) (kit : Jets.MatrixKit9 a) :
    ∃ ac : AccountV a, ∀ S : Model a.script, targetMenu ≤ S.menu → TensorModel (hereV S) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q → ReadyV (hereV S) q ac.bill := by
    obtain ⟨ac,h⟩ := activate9 a kit
    refine ⟨ac,fun S menu T _ prep => ExperimentV.ready prep ?_⟩
    intro n k x req
    obtain ⟨d,hd,thin⟩ := narrowV req
    refine ⟨x.family S hd, ?_⟩
    intro t ht low
    let y : LeafV a n k := {x with S,menu,T,time := t}
    rw [bill_hereV] at low
    have act := h y.scene T low
    filter_upwards [eventually_cofinite_ne a.arena.p] with q hq
    exact y.won hd (thin t ht) act hq

end Assembly
end OAI.NumberTheory.RFS
end
end

/-! Adapted from Conjectures.Bsd.ShaFinitenessNumberField.
The scalar construction below uses precision 9 times scale times P
for the transferred matrix data. The rest of the argument is imported. -/

-- Top
section
open scoped OAI.NumberTheory.RFS.BsdFinite
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Top.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

namespace OAI.NumberTheory.RFS
namespace Assembly

set_option maxRecDepth 21000 in
theorem impossible9 (init : InitialTheory) (ops : OpsTheory)
    (edges : EdgeCollisionV) : Conjectures.Bsd.ShaAvArenaV2.ArenaTheory := by

  have _ := init
  have _ := ops
  obtain ⟨C, -, hstart⟩ := InitialTheory.start
  refine ⟨⟨1e30 * C, ?_⟩⟩
  intro u hu K nf gal arena hasKit q hq

  obtain ⟨t, ht₁, ht₂⟩ := spectator
  obtain ⟨sp, hn, hs, ⟨kit⟩⟩ := ArenaTransport.matchingKit hasKit t
  have sp₁ := hn.trans ht₁
  have sp₂ := ht₂
  rw [← hs] at sp₂
  let a : ActDataV u := { sp with K, arena }
  obtain ⟨S₀, hmenu, ho⟩ := hstart a.script ⟨arena.imag, sp₁, sp₂⟩ sp.room

  obtain ⟨ac, hactive⟩ := access9 a kit
  have hi : ∃ m : Requested a.script targetMenu, ∀ q, ac.bill q (hereV m.val).budget ≤ 1 := by
    refine ⟨⟨S₀, by rw [hmenu]; exact le_top⟩, fun s => ?_⟩
    rw [bill_hereV]
    exact ac.opening hu ho s
  obtain ⟨m, T, approx⟩ := Tensorization.tensorize
    (OpsTheory.space (D := a.script) a.arena.unram targetMenu_countable)
    ac.bill ac.isFee hi

  exact contradictionV edges approx (hactive m.val m.prop T q hq)

end Assembly
end OAI.NumberTheory.RFS
end
