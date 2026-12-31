import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part085
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm
-- SPDX-License-Identifier: Apache-2.0

-- CashOut
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.CashOut.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Terminal

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma financeV {u : ParamV} {s g d : ℝ} (hg : 0 < g) (hd : 0 < d)
    {ι : Type*} [Fintype ι] {e : Finset ι} (he : 0 < (e.card : ℝ))
    {c₀ c G H z : ℝ} {D A B f : ι → ℝ} (hz : z ≤ s)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (ha' : G / d + (∑ i, A i) / (2*g) ≤ c₀ + z)
    (hb' : H / d + (∑ i, B i) / (2*g) ≤ c + z)
    (hf : ∀ i, f i ≤ d * (D i + A i + B i)) :
    (2 * g * (G+H) + ∑ i ∈ e, f i) / (e.card * u.P) ≤
      proxyVBc u s g e.card c₀ c (∑ i ∈ e, D i) * d := by
  have h : (∑ i ∈ e, f i) ≤ d * ((∑ i ∈ e, D i) + (∑ i, A i) + ∑ i, B i) := by
    refine (Finset.sum_le_sum (fun i _ => hf i)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    gcongr <;> aesop
  rw [proxyVBc, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (mul_pos he u.P_posBc).le
  field_simp at ha' hb'
  linear_combination h + ha' + hb' + 4 * g * d * hz

end Assembly

namespace Assembly
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Activation Terminal


variable {u : ParamV} {a : ActDataVBc u} {n k : ℕ}

namespace LeafVBc
variable (x : LeafVBc a n k)

variable {d : ℝ} (hd : 0 < d) (thin : d ≤ x.s / 10) {q : Nat.Primes}
include thin

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cost_le (r : x.scene.dose.Report x.scene.slot q d u.P)
    {M N} (hm : x.S.Mask x.scene.slot M) (hn : x.S.Mask x.scene.slot N) (i b) :
    ((x.projection x.S hd q).link i b).cost (r.flag M) (r.flag N) ≤ x.toll i b M N * d := by
  refine le_of_eq_of_le
    (((x.event i b).probe x.S.toCabinet d).cost_eq (r.simple hm) (r.simple hn)) ?_
  let _ := NumberField.Embeddings.instFintypeRingHom a.script.K (Cp a.arena.p)
  refine financeV a.script.g_pos hd (x.event i b).card_pos ?_
    (r.nonneg hm) (r.nonneg hn) (r.budget hm) (r.budget hn)
      (fun w => r.comparison hm hn (x.event_fixed i b w) w)
  change (actSlot x.time).nu * d ≤ x.s
  linear_combination d * (actSlot_nu_bounds x.time).2 + 10 * thin + 9.9 * hd

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma won  (h : x.scene.Active) (hq : q ≠ a.arena.p) :
    (x.projection x.S hd q).Won x.signal
      (x.site.leaf (x.test x.site) x.time) (targetVBc u) := by
  have _ := qqI
  obtain ⟨M,N,hm,hn,ahead⟩ := x.harvest h
  obtain ⟨r⟩ := CrossTheory.report x.scene.dose x.scene.slot hq hd u.P_posBc
  refine ahead.won x.pos _ x.len_signal
    ⟨r.simple hm,r.good hm⟩ (fun i => ⟨r.simple (hn i), r.good (hn i)⟩)
    (x.near.close _ ((r.near hm).trans ?_)) ?_
    (fun i b => x.cost_le hd thin r hm (hn i) i b)
  · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg d)
    change (actSlot x.time).width + d ≤ _
    rw [actSlot_width]
    linarith only [thin,hd]
  · rw [mul_comm]
    refine le_trans ?_ (r.signal hm x.cheap_signal x.len_signal)
    rw [x.signal_fee, zero_add]; exact le_rfl

end LeafVBc
end Assembly
end OAI.NumberTheory.RFS
end
end
