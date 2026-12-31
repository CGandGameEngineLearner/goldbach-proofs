import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part066
-- SPDX-License-Identifier: Apache-2.0

-- Walk
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Chi.Walk.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P123 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS

namespace Activation.SceneVBc
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma branch_route (x : c.S.State) (g t σ) :
    c.P.branch σ (cut (c.P.route g (c.showFlag x)) t) =
    c.P.branch σ (c.S.realize c.slot (cut (c.S.meter.act (g σ) x) t)) := by
  rw [← c.cut_show, c.show_act, c.P.cut_route, c.P.cut_route,
    c.P.branch_act _ (d.script.rat_gates _), c.P.branch_act _ (d.script.rat_gates _)]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma split_route (x : c.S.State) (g t) :
    c.P.Split (cut (c.P.route g (c.showFlag x)) t) := by
  rw [c.P.cut_route, c.cut_show]
  exact (c.S.tie.split _ (c.S.good _)).map (d.script.rat_gates _)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cal_route (x : c.S.State) (g t) :
    c.P.Cal (cut (c.P.route g (c.showFlag x)) t) := by
  refine c.full.cal_split (c.split_route x g t) fun σ => ?_
  rw [c.branch_route]
  exact c.S.tie.cal_branch _ _ (c.S.good _)

variable (w : FinEmb d.K d.arena.p)

abbrev L := c.P.base (c.day w).v

abbrev R (x : ℝ) := c.P.shift (c.day w).v x (c.L w)

def cuts (v : VPlace d.K d.arena.p) (i : Fin c.dose.g.n) : c.S.tape.Cut :=
  (cut (c.dose.Q v) (c.dose.g i.succ) : c.S.states).val

def walk (j : Fin (c.dose.g.n + 1)) :=
  c.S.bases (c.dose.g.rush c.cuts j) c.slot (c.day w).v

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma walk_zero : c.walk w 0 = c.L w := by rw [walk, Levels.rush_zero]; rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma walk_last : c.walk w (Fin.last _) = (c.day w).lat := by
  have e : c.dose.hist = c.dose.g.rounds c.cuts := c.S.charges_eq ..
  unfold walk
  rw [← Levels.rounds, ← e]
  rfl

namespace Duo
variable {c} (m : c.Duo)

abbrev A (t) := c.P.red (c.day w).v (cut (m.fst w) t)

abbrev B (t : ℝ) := c.P.red (c.day w).v (cut (m.snd w) (-t))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma calA (t) : c.P.Cal (cut (m.fst w) t) := c.cal_route ..

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma calB (t : ℝ) : c.P.Cal (cut (m.snd w) (-t)) := c.cal_route ..

open Chi (multVBc pullVBc)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma path :
    Chi.Track (c.P.flow (c.day w).v) c.dose.g (c.walk w)
      (fun i => m.A w (pullVBc u c.q (c.dose.g i.succ))) := by
  refine c.S.track c.slot d.arena.unram w c.dose.g c.cuts
    (fun _ _ => c.S.tie.split _ (c.S.good _)) _
    (fun _ => c.split_route _ _ _) (fun _ => (m.calA w _).stable) fun i σ => ?_
  rw [fst, src, c.branch_route, cuts, c.cut_dose, m.send]
  rfl

include m in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma shrink : (c.day w).lat ≤ c.L w := by
  rw [← c.walk_last, ← c.walk_zero]
  exact (m.path w).shrink _

structure Sampler (t x : ℝ) : Prop where
  weighted : Chi.Weighted (c.day w).lat (m.A w t) (c.R w x)
  lo : c.cash - t * multVBc u c.q ≤ x
  hi : x ≤ c.cash - t * multVBc u c.q + scale c.q
  nonneg : 0 ≤ x
  bound : x ≤ 3 * c.cash

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma sample {t} (ht : t ∈ Set.Icc (-u.P) u.P) :
    ∃ x, m.Sampler w t x := by
  let z := t * multVBc u c.q - c.cash
  have hz : c.dose.g.lo ≤ z ∧ z ≤ c.dose.g.hi := by
    have h : c.dose.g.lo = -(2*c.cash) := by rw [c.cash_eq]; exact Chi.loVBc ..
    rw [h, c.dose.hi]
    have hm1 := Chi.mult_posVBc u c.q
    have hl := mul_le_mul_of_nonneg_right ht.1 hm1.le
    have hr := mul_le_mul_of_nonneg_right ht.2 hm1.le
    have e : c.cash = Chi.multVBc u c.q * u.P := by rw [c.cash_eq]; rfl
    unfold z
    constructor <;> linarith only [hl,hr,e]
  obtain ⟨x,hx,kx,wt⟩ := (m.path w).weighted (c.P.stable_red _ (m.calA w t).stable) hz.1 hz.2
    (fun i h => c.P.red_mono _ (antitone_cut _ (by
      rw [pullVBc, div_le_iff₀ (Chi.mult_posVBc ..), ← c.cash_eq, ← le_sub_iff_add_le]
      exact h))) (fun i h => c.P.red_mono _ (antitone_cut _ (by
        rw [pullVBc, le_div_iff₀ (Chi.mult_posVBc ..), ← c.cash_eq, ← sub_le_iff_le_add]
        exact h.le)))
  rw [c.walk_last, c.walk_zero] at wt
  rw [c.dose.hi] at hx kx
  have hm : c.dose.g.mesh ≤ scale c.q / u.P ^ 2 := Chi.meshVBc ..
  have hm1 := Chi.mult_posVBc u c.q
  have hl := mul_le_mul_of_nonneg_right ht.1 hm1.le
  have hr := mul_le_mul_of_nonneg_right ht.2 hm1.le
  have e : c.cash = Chi.multVBc u c.q * u.P := by rw [c.cash_eq]; rfl
  have sq := scale_pos c.q
  have cp : scale c.q ≤ c.cash := by
    unfold cash
    exact (le_mul_of_one_le_right sq.le (one_le_pow₀ u.P0Bc)).trans
      (le_mul_of_one_le_right (by positivity) u.L0Bc)
  have h₂ := div_le_self sq.le (one_le_pow₀ u.P0Bc (n:=2))
  unfold z at hx kx
  refine ⟨x,wt,?_,?_,?_,?_⟩ <;> linarith only [hl,hr,e,hx,kx,hm,cp,h₂]

end Duo
end Activation.SceneVBc
end OAI.NumberTheory.RFS
end
end

-- Interest
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Interest.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P099 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Filter
open scoped BigOperators

namespace Activation
open Classical

variable {u : ParamV} {D : ActDataVBc u}
variable {M : Type} (q : ℚ) (S : SwitchV D.arena M)

def fringeVBc (u : ParamV) (q : ℚ) := scale q / u.P ^ (2*A)

def interestVBc (v : FinPlace D.K) :=
  6 * diffLog D.K v.1 *
    (if v.1 ∈ D.arena.exc then 5*C0Bc * scale q
     else if D.arena.Hot v.1 ∧ S.Involved v.2 then fringeVBc u q else 0)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 2800000 in
lemma interest_excVBc {v} (h : v.1 ∈ D.arena.exc) :
    interestVBc q S v = 6 * diffLog D.K v.1 * (5*C0Bc * scale q) := by
  rw [interestVBc, ite_eq_left h]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 2800000 in
lemma interest_unramVBc {v} (h : Unram D.K v.1) :
    interestVBc q S v = 0 := by
  rw [interestVBc, h.diffLog_eq, mul_zero, zero_mul]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 2800000 in
lemma interest_hotVBc {v} (h : D.arena.Hot v.1) :
    interestVBc q S v = 6 * diffLog D.K v.1 * (if S.Involved v.2 then fringeVBc u q else 0) := by
  simp [interestVBc, h.1, h]

def interestAVBc (D : ActDataVBc u) (r) := if r ∈ D.arena.exc then diffLog D.K r else 0

def interestBVBc (r) := if D.arena.Hot r then
    diffLog D.K r * 𝔼 v : FinEmb D.K r, (if S.Involved v then (1 : ℝ) else 0)
  else 0

set_option maxRecDepth 17000 in
set_option maxHeartbeats 2800000 in
lemma expect_interestVBc (r) :
    (𝔼 v : FinEmb D.K r, interestVBc q S ⟨r,v⟩) =
      6 * interestAVBc D r * (5*C0Bc * scale q) + 6 * interestBVBc S r * fringeVBc u q := by
  by_cases h : D.arena.Hot r
  · simp only [interestVBc, interestAVBc, interestBVBc, ite_eq_right h.1, h, true_and, ite_true,
      mul_zero, zero_mul, zero_add]
    rw [← mul_assoc, Finset.mul_expect, Finset.expect_mul]
    exact Finset.expect_congr rfl fun _ _ => by split <;> ring
  · simp [interestVBc, interestAVBc, interestBVBc, h]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 2800000 in
private lemma diff_eq (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    diffLog K p = Conjectures.Bsd.ShaAvCoarseV1.diffLog K p := by
  rw [diffLog, Conjectures.Bsd.ShaAvCoarseV1.diffLog, zero_sub, neg_div]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 2800000 in
lemma interest_sumVBc (I : Finset Nat.Primes) :
    ∑ v ∈ D.script.patch I, D.script.wt v * interestVBc q S v ≤ scale q * u.L ^ 3 := by
  have ha : ∑ r ∈ I, interestAVBc D r ≤ u.L ^ 2 := by
    unfold interestAVBc
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ _ => diffLog_nonneg ..)).trans ?_
    simp_rw [diff_eq]
    exact D.arena.exc_cost
  have hb : ∑ r ∈ I, interestBVBc S r ≤ u.P ^ A := by
    unfold interestBVBc
    rw [← Finset.sum_filter]
    refine le_of_eq_of_le ?_
      (S.light (I.filter D.arena.Hot) (fun _ h => (Finset.mem_filter.mp h).2))
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [diff_eq, Finset.expect_eq_sum_div_card, Finset.card_univ, ← Nat.card_eq_fintype_card, ← mul_div_assoc]
    refine congrArg (fun z : ℝ => Conjectures.Bsd.ShaAvCoarseV1.diffLog D.K r * z / (Nat.card (FinEmb D.K r) : ℝ)) ?_
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases h : S.Involved v
    · exact (ite_eq_left h).trans (ite_eq_left (show ∃ i σ τ, _ from h)).symm
    · exact (ite_eq_right h).trans (ite_eq_right (show ¬∃ i σ τ, _ from h)).symm
  rw [D.script.zd7]
  refine le_trans (b := ∑ r ∈ I, (6 * interestAVBc D r * (5*C0Bc * scale q) + 6 * interestBVBc S r * fringeVBc u q)) (le_of_eq (Finset.sum_congr rfl ?_)) ?_
  · intro r _
    refine Eq.trans ?_ (expect_interestVBc q S r)
    refine Finset.expect_congr ?_ (fun _ _ => rfl)
    exact congrArg (@Finset.univ (FinEmb D.K r)) (Subsingleton.elim _ _)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  refine le_trans (b := 6 * u.L ^ 2 * (5*C0Bc * scale q) + 6 * u.P ^ A * fringeVBc u q) ?_ ?_
  · have sq:=scale_pos q
    have hp:=u.P_posBc
    have cu:0<=5*C0Bc*scale q:=by unfold C0Bc;positivity
    have fr:0<=fringeVBc u q:=by unfold fringeVBc;positivity
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) cu)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) fr)
  · (have sq:=scale_pos q;have hl:=u.L_posBc;have hp:=u.P_posBc
     have h1:=u.coefLNBc (i:=2) (j:=3) (c:=60*C0Bc) (by decide) (by norm_num [C0Bc])
     have h2:6*u.P^A*fringeVBc u q<=6*scale q:=by
       rw [fringeVBc, <-mul_div_assoc,div_le_iff₀ (by positivity)]
       have e:=pow_le_pow_right₀ u.P0Bc (show A<=2*A by omega)
       linarith only [mul_le_mul_of_nonneg_right e sq.le]
     have h3:12<=u.L^3:=by linarith only [u.ubLBc,pow_le_pow_right₀ u.L0Bc (show 1<=3 by decide),pow_one u.L]
     linarith only [mul_le_mul_of_nonneg_right h1 sq.le,h2,mul_le_mul_of_nonneg_right h3 sq.le])
end Activation
end OAI.NumberTheory.RFS
end
end

-- Rebate
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Chi.Rebate.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P102 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS

open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open scoped BigOperators

namespace Activation.SceneVBc
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

open MeasureTheory

abbrev initial := c.P.can (actSlot c.q).width

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
lemma solvent {X : c.S.states} (hx : c.S.Cheap X) :
    0 ≤ c.initial.deg (c.S.realize c.slot X) := by
  have h := c.S.valid_nil.deg hx.nice.toFine c.slot
  rw [c.S.tape.deg_nil, hx.raw.ht, neg_zero, mul_zero, WithBot.coe_zero] at h
  exact h

namespace Duo
variable {c} (m : c.Duo) {r : ℝ} (hr : 0 ≤ r) (w : FinEmb d.K d.arena.p)

def col (t : ℝ) : ℝ := gap ⊤ ((c.dawn w hr).trace (cut m.src t) ⊔
  (c.dawn w hr).trace (cut m.dst (-t)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
lemma col_nonneg (t) : 0 ≤ m.col hr w t := gap_nonneg ..

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
lemma col_int : IntegrableOn (m.col hr w) (band u.rbaseBc) := by
  let e := c.dawn w hr
  refine (gap_cadd_clip (e.iris m.src) (e.iris m.dst) (scope_pos u.rbaseBc).le).1.congr_fun
    (fun t _ => ?_) measurableSet_Icc
  dsimp only
  rw [e.cut_iris, e.cut_iris]
  exact (Chi.qEn (Y := F e.bar.Cut) e.grade (m.source.compl t)).symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
lemma col_ave (t) :
    (𝔼 w, m.col hr w t) ≤ c.initial.mass := by
  refine le_of_eq_of_le ?_ (c.initial.zop (m.source.compl t) ?_ ?_ d.arena.p r)
  · refine Finset.expect_congr ?_ (fun _ _ => rfl)
    exact congrArg (@Finset.univ (FinEmb d.K d.arena.p)) (Subsingleton.elim _ _)
  · rw [src, showFlag, (c.S.embed_realize _).toPush.cut_push]
    exact c.solvent (c.cheap_marker _ t)
  · rw [dst, showFlag, (c.S.embed_realize _).toPush.cut_push]
    exact c.solvent (m.cheapNeg _)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
lemma col_dest (t) :
    gap ⊤ ((c.dawn w hr).trace (cut (m.fst w) t) ⊔
      (c.dawn w hr).trace (cut (m.snd w) (-t))) = m.col hr w t := by
  let e := c.dawn w hr
  have h : ∀ σ, m.g w σ ∈ e.safe := fun _ => trivial
  rw [← e.cut_iris, ← e.cut_iris, fst, snd, e.iris_route h, e.iris_route h, cut_warpIso,
      cut_warpIso, e.cut_iris, e.cut_iris]
  let j := warpIso (e.see (d.script.gates (m.g w)))
  have h := j.embed
  rw [← h.sup, ← h.top, h.gap_eq, one_mul]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
lemma leak_ave (low : c.initial.mass ≤ scale c.q * u.L ^ 4) :
    (𝔼 w, u.L * leak u.rbaseBc (m.col hr w)) ≤ scale c.q * u.X ^ 10 := by
  simp only [Finset.expect_eq_sum_div_card, ← Finset.mul_sum, mul_div_assoc, leak,
    ← integral_finsetSum _ (fun w _ => m.col_int hr w), ← integral_div]
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((integrable_finsetSum _ (fun w _ => m.col_int hr w)).div_const _)
    (integrable_const (scale c.q * u.L ^ 4)) measurableSet_Icc ?_)
      u.L_posBc.le).trans ?_
  · intro t _
    simpa [Finset.expect_eq_sum_div_card] using (m.col_ave hr t).trans low

  · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
    have hl := u.L_posBc
    have hs := scale_pos c.q
    have h : scope u.rbaseBc ≤ u.L := by
      rw [scope,u.rbase_LBc]
      exact (Real.rpow_le_rpow_of_exponent_le u.L0Bc (show (0.1 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
    have h₁ : max (scope u.rbaseBc - -scope u.rbaseBc) 0 ≤ 2*u.L :=
      max_le (by linarith only [h]) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (mul_pos hs (pow_pos hl 4)).le) hl.le
    have a := (u.coefLNBc (i:=6) (j:=7) (c:=2) (by decide) (by norm_num)).trans (u.LpowXBc (by norm_num))
    have b := a.trans (le_self_pow₀ u.X0Bc (by decide : 10 ≠ 0))
    linarith only [h₂,mul_le_mul_of_nonneg_left b hs.le]

end Duo
end Activation.SceneVBc
end OAI.NumberTheory.RFS
end
end
