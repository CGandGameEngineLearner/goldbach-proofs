import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part086
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part077
-- SPDX-License-Identifier: Apache-2.0

-- Win
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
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
set_option maxHeartbeats 2300000 in
private lemma narrowV (s : Finset ℚ) :
    ∃ d, 0 < d ∧ ∀ t ∈ s, d ≤ scale t / 10 :=
  Eventually.exists (f := 𝓝[>] (0 : ℝ))
    (Eventually.and self_mem_nhdsWithin ((eventually_all_finset s).mpr fun t _ =>
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by have := scale_pos t; positivity))))



instance avBc087Line40 : AccessVBc where
  activate a kit := by
    obtain ⟨ac,h⟩ := ActivationTheoryVBc.activate a kit
    refine ⟨ac,fun S menu T _ prep => ExperimentVBc.ready prep ?_⟩
    intro n k x req
    obtain ⟨d,hd,thin⟩ := narrowV req
    refine ⟨x.family S hd, ?_⟩
    intro t ht low
    let y : LeafVBc a n k := {x with S,menu,T,time := t}
    rw [bill_hereVBc] at low
    have act := h y.scene T low
    filter_upwards [eventually_cofinite_ne a.arena.p] with q hq
    exact y.won hd (thin t ht) act hq

end Assembly
end OAI.NumberTheory.RFS
end
end
