import Conjectures.Bsd.ShaFinitenessNumberField.Part069
-- SPDX-License-Identifier: Apache-2.0

-- Trial
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Trial.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV IsEdgeV)
noncomputable section

namespace OAI.NumberTheory.RFS

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

structure DimensionsV (u : ParamV) (n k : ℕ) : Prop where
  blocks : (n : ℝ) = (u.Y : ℝ) ^ 40
  digits : (k : ℝ) = u.steps

def targetV (u : ParamV) : ℝ := (u.Y : ℝ) ^ 31

def multiplierV (u : ParamV) : ℝ := u.P * u.L / √u.h

def shrinkV (u : ParamV) : ℝ := 1 / (u.Y : ℝ) ^ 4

def normerV (u : ParamV) : ℝ := shrinkV u * (√u.g)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma normer_posV {u : ParamV} : 0 < normerV u := by
  have hg := u.g_pos
  have hy := u.Y_pos
  unfold normerV shrinkV
  positivity

section

variable (u : ParamV) (n k : ℕ)

abbrev WordV := Step n k → (u.Box × u.Γ) × Fin u.r

abbrev TagsV := Step n k → u.Γ

variable {u n k}

def tagsV (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (w : WordV u n k) : TagsV u n k :=
  fun step => tagV q e (w step).1.1 (w step).1.2 (w step).2

def offsetV (τ : Fin k → u.Γ) (step : Step n k) (ℓ : Bool)
    (f : u.Box → u.Γ) (w : WordV u n k) : u.Γ :=
  f (w step).1.1 + (if ℓ then ((w step).2 : ℕ) • τ step.2 else 0)

def movesV (l : LayoutV u (WordV u n k)) (τ : Fin k → u.Γ) : Moves n k :=
  fun step ℓ => range fun f => l.shift (offsetV τ step ℓ f)

end

variable  {u : ParamV} {n k : ℕ}
  {V B : Type} [Fintype V] {w : V → ℝ}

def testRV (s : Site w B) (q : V → Fin u.d → u.Γ)
    (l : LayoutV u (WordV u n k)) (e : Fin u.d → ℤ) (v : V) : s.X :=
  dil (multiplierV u) (s.meter.read (tagsV (q v) e ∘ l.mark))

def signalV (s : Site w B) {M : Type} (l : LayoutV u M) : s.X :=
  dil (normerV u) (s.meter.read l.y)

def ReadyV (s : Site w B) (q : V → Fin u.d → u.Γ)
    (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ n k, DimensionsV u n k →
  ∀ (l : LayoutV u (WordV u n k)) (τ : Fin k → u.Γ) (e : Fin u.d → ℤ),
    IsEdgeV e → (∀ v, Balanced (tagsV (q v) e ∘ l.mark)) →
      Winnable s.meter (movesV l τ) (signalV s l)
        (s.leaf (testRV s q l e)) (fun a => bill a s.budget ≤ 21) (targetV u)

end Assembly
end OAI.NumberTheory.RFS
end
end

-- Access
section
open scoped OAI.NumberTheory.RFS.BsdFinite
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Access.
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

open OAI.NumberTheory.RankCircuits EC

variable {u : ParamV}

section
variable {a : ActDataV u} (ac : AccountV a) (S : Model a.script)



abbrev hereV := S.site a.arena.unram targetMenu

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma bill_hereV (q : ℚ) :
    ac.bill q (hereV S).budget = ac.bill q S.fee :=
  ac.congr (fun _ hb => S.budget_valid hb)

end

class AccessV    : Prop where
  activate {u : ParamV} (a : ActDataV u) (kit : Jets.MatrixKitV a) :
    ∃ ac : AccountV a, ∀ S : Model a.script, targetMenu ≤ S.menu → TensorModel (hereV S) →
      ∀ q : a.arena.Offsets, a.arena.Prepared q → ReadyV (hereV S) q ac.bill

end Assembly
end OAI.NumberTheory.RFS
end
end

-- Event
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Event.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Terminal Stage

namespace Assembly

structure EventV (u : ParamV) (D : Script) (p : Nat.Primes) where
  ev : Finset (FinEmb D.K p)
  gate : FinEmb D.K p → Gate
  mass : D.g ≤ ev.card * (2 * u.P / u.X ^ 60)

namespace EventV
variable {u : ParamV} {D : Script} {p : Nat.Primes} (E : EventV u D p)
variable (S : Cabinet D) (d : ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma card_pos : 0 < (E.ev.card : ℝ) := by
  exact pos_of_mul_pos_left (D.g_pos.trans_le E.mass) (by have hp := u.P_pos; have hx := u.X_pos; positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma ne : E.ev.Nonempty := Finset.card_pos.mp (by exact_mod_cast E.card_pos)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma rebate {x y} (hx : (S.V d).Good x) (hy : (S.V d).Good y) :
    let ht := fun z => - (S.V d).price z
    ∑ i ∈ E.ev, loss ((S.V d).trace ⟨p,i⟩ u.P) x y ≤
      D.g * ((ht x + ht y) - (ht (x ⊓ y) + ht (x ⊔ y))) := by
  let v : FinEmb D.K p ↪ FinPlace D.K := ⟨fun i => ⟨p,i⟩, by intro; simp⟩
  have h := WC.Bundle.loss_rebate hx hy (E.ev.map v) u.P
  simp only [Finset.sum_map, Script.wt, ← Finset.mul_sum] at h
  dsimp only
  rw [← inv_mul_le_iff₀ D.g_pos]
  linarith! only [h]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3000000 in
def probe : Probe.{1,1} {z | (S.V d).Good z} E.ev where
  lattice := (S.V d).lattice_good
  bot_mem := (S.V d).good_bot
  top_mem := (S.V d).good_top
  ne := E.ne
  g := D.g
  hn := D.g_pos.le
  ht x := - (S.V d).price x
  nn {x} hx := by
    have h := (S.neutral d).le x
    rw [WC.Bundle.Good.price hx] at h
    exact neg_nonneg.mpr (WithBot.coe_le_coe.mp h)
  ht_bot := by rw [(S.V d).price_bot, neg_zero]
  ht_top := by rw [(S.V d).price_top, (S.neutral d).mass, neg_zero]
  M i := ((S.V d).bar ⟨p,i⟩ u.P).Cut
  q i := (S.V d).trace ⟨p,i⟩ u.P ∘ S.sendMotion d (E.gate i)
  r i := (S.V d).trace ⟨p,i⟩ u.P
  p := u.P
  pos := u.P_pos
  gradeR i := (S.V d).grade_trace _ u.P_pos.le
  gradeQ i := by
    simpa only [mul_one] using ((S.V d).grade_trace ⟨p,i⟩ u.P_pos.le).comp
      (S.sendMotion d (E.gate i)).embed.toGrade
  inv i _ _ _ _ := by
    refine (S.send_gate_integral d (E.gate i)).dist_trace_map
      (S.send_gate_integral d (E.gate i)⁻¹) (fun x => ?_) _ u.P_pos.le _ _
    change (S.send (Op.gate ((E.gate i)⁻¹)) d d * S.send (Op.gate (E.gate i)) d d) x = _
    rw [← S.send_gate_mul, inv_mul_cancel, S.send_gate_one]
    rfl
  rebate := E.rebate S d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma free {x y} (hx : (S.V d).Neutral x) (hy : (S.V d).Neutral y)
    (h : ∀ i ∈ E.ev, S.sendMotion d (E.gate i) x = y) :
    (E.probe S d).link.Free x y :=
  (E.probe S d).free hx.good hy.good
    (neg_eq_zero.mpr hx.price) (neg_eq_zero.mpr hy.price)
    (fun i hi => congrArg ((S.V d).trace _ _) (h i hi))

end EventV
end Assembly
end OAI.NumberTheory.RFS
end
end
