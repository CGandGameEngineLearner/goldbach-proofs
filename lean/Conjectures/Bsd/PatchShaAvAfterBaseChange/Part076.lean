import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part075
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part068
-- SPDX-License-Identifier: Apache-2.0

-- ActivationShift
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Shift.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P119 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)
variable (w : WorkshopVBc d (scale c.q)) (N : ℕ) [NeZero N]

variable {c w N} {J : ArchKitVBc d.arena} {s : SwitchV d.arena c.M}
  {T : d.script.Bop} {m : FinEmb d.K d.arena.p}

private def raw (s : SwitchV d.arena c.M) (t : u.IndexBc → u.ΓBc) (x) :=
  -(∑ i, s.β i x • t i)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma branch (spec : SpecsVBc w J c.l s T) (σ) (good : Prop) (f)
    (hit : good → s.CanShift m σ (c.key m σ) f) :
    ∃ X U G V g, ∃ a : c.α → u.ΓBc,
      Eligible d.n c.l.safe X ∧ OnPort w.pool X ∧
      CloseVBc w J c.l s (T σ) U ∧ At (d.script.emb m σ) U ∧
      CloseVBc w J c.l s X G ∧ At (d.script.emb m σ) G ∧
      TranslateVBc w (d.script.emb m σ) V ∧
      (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q))) *
        (V * U - G * V)).DivAt d.n (d.script.emb m σ) (10 * scale c.q * u.P) ∧
      g ∈ c.l.safe ∧
      c.l.shift f * (permVBc d c.l) σ = g * c.l.shift (a ∘ c.key m σ) ∧
      (good → c.EndMove w J s σ X g) := by
  have πs : (permVBc d c.l) σ ∈ c.l.safe := by
    intro x
    unfold permVBc
    split <;> simp
  have sh (f) : c.l.shift f ∈ c.l.safe := fun x => c.l.mark_shift f x
  by_cases h : good ∧ σ ∈ d.arena.active
  · obtain ⟨t,tHit,χ,e⟩ := hit h.1 h.2
    obtain ⟨X,U,G,V,x,_,p,u₁,q,u₂,a,b⟩ := spec.bridge m σ t tHit
    refine ⟨X,U,G,V, (permVBc d c.l) σ * c.l.shift (raw s t), (d.arena.action σ).symm ∘ χ,
      x.eligible, x.onPool, p,u₁,q,u₂,a,b,c.l.safe.mul_mem πs (sh _),
      ?_, fun _ => .inl ⟨t,x,rfl⟩⟩
    rw [permVBc, ite_eq_left h.2]
    rw [mul_assoc, ← c.l.shift_add, c.l.perm_mul_shift]
    congr 2
    funext i
    simp only [Function.comp_apply, Pi.add_apply, map_add, AddEquiv.apply_symm_apply]
    exact e i
  · have el := spec.eligible σ
    have pool := spec.onPool σ
    have p := CloseVBc.refl (J := J) (S := s) el pool.triVBc
    have k := spec.atP σ (d.script.emb m σ)
    refine ⟨T σ,T σ,T σ,1, _, fun _ => 0, el,pool,p,k,p,k,.one,
      by simp, c.l.safe.mul_mem (sh f) πs,
      (by change _ = _ * c.l.shift 0; simp), fun g => ?_⟩
    have hn : σ ∉ d.arena.active := fun ha => h ⟨g,ha⟩
    rw [spec.inactive σ hn, permVBc, ite_eq_right hn, c.l.inv_dummyGate]
    exact .inr ⟨rfl, f, rfl⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma iris_small {x y : c.Flag} (h : dist x y ≤ √(scale c.q) / u.L ^ (0.04:ℝ)) :
    dist ((Board.Eye.iris (c.day m)) x) ((Board.Eye.iris (c.day m)) y) ≤ c.mist := by
  refine le_of_sq_le_sq (((c.day m).dist_sq ..).trans ?_) (by unfold mist; have :=u.L_posBc; positivity)
  change u.P * _ ≤ _
  have hs:=scale_pos c.q
  have hl:=u.L_posBc
  have hp:=u.P_posBc
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h 2) hp.le).trans ?_
  rw [mist,div_pow,div_pow,Real.sq_sqrt hs.le,Real.sq_sqrt (mul_pos hs hp).le,←mul_div_assoc,
    mul_comm u.P,pow_two (u.L^(0.04:ℝ)),pow_two (u.L^(0.03:ℝ)),←Real.rpow_add hl,←Real.rpow_add hl]
  exact div_le_div_of_nonneg_left (mul_pos hs hp).le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le u.L0Bc (by norm_num))

namespace Primer

variable  {Y Z : c.Flag} (h : c.Primer w J N Y Z)
include h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma shift (fine : u.P ^ (100*A) ≤ N) (spec : SpecsVBc w J c.l s T)
    {ev sh} (hit : s.Realizes ev sh c.tag) (hm : m ∈ ev) :
    ∃ g a, (∀ σ, g σ ∈ c.l.safe) ∧
      (fun _ => c.l.shift (sh m)) * (permVBc d c.l) = g * c.ripple m a ∧
      dist ((Board.Eye.iris (c.day m)) (c.printFlag N T Z)) ((Board.Eye.iris (c.day m)) (c.P.route g (clip Y (-C0Bc) C0Bc))) ≤ 7 * c.mist := by
  obtain ⟨F,many,can⟩ := hit.branches m hm
  choose X U G V g a el pool pu au pg ag translate transit safe gate finish
    using fun σ => branch spec σ _ _ (can σ)
  have sp : c.Splice w J s m T X :=
    ⟨V,U,G,⟨translate⟩, ⟨c.operator spec,pu,au⟩, ⟨⟨el,pool⟩,pg,ag⟩, transit⟩
  have approx := h.ends s X g F many el finish
  refine ⟨g,a,safe,funext gate,?_⟩
  refine (dist_triangle4 _ ((Board.Eye.iris (c.day m)) (c.printFlag N X Z)) ((Board.Eye.iris (c.day m)) (unwarp (c.P.act X) (clip Y (-C0Bc) C0Bc))) _).trans ?_
  refine (add_le_add (add_le_add (h.splice fine sp) (iris_small ?_)) (iris_small ?_)).trans_eq
    (by ring)
  · rw [printFlag, dist_unwarp, dist_comm]
    exact h.close_work
  · have hs:=scale_pos c.q
    have hl:=u.L_posBc
    apply le_of_sq_le_sq _ (by positivity)
    refine approx.trans ?_
    rw [div_pow,Real.sq_sqrt hs.le,pow_two (u.L^(0.04:ℝ)),←Real.rpow_add hl]
    exact div_le_div_of_nonneg_left hs.le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le u.L0Bc (by norm_num))

end Primer
end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

-- Follow
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Follow.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P119 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

open scoped BigOperators
namespace OAI.NumberTheory.RFS.Activation.SceneVBc

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma conditional {ι : Type*} [Fintype ι] {e : Finset ι} {f : ι → ℝ} {k b : ℝ}
    (he : e.Nonempty) (hf : ∀ i, 0 ≤ f i) (hb : 0 ≤ b) (h : (𝔼 i, f i) ≤ b)
    (w : (Nat.card ι : ℝ) ≤ e.card * k) :
    (𝔼 i ∈ e, f i) ≤ k * b := by
  have : Nonempty ι := ⟨he.choose⟩
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_le_iff₀ (by positivity),
    ← Nat.card_eq_fintype_card] at h
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left w hb
    _ = _ := by ring

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)
variable (w : WorkshopVBc d (scale c.q)) (N : ℕ) [NeZero N]

variable {c w N} {J : ArchKitVBc d.arena} {s : SwitchV d.arena c.M}
  {T : d.script.Bop} {m : FinEmb d.K d.arena.p}

namespace Primer

variable  {Y Z : c.Flag} (h : c.Primer w J N Y Z)
include h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma follow (fine : u.P ^ (100*A) ≤ N) (spec : SpecsVBc w J c.l s T)
    {ev sh} (hit : s.Realizes ev sh c.tag) (hm : m ∈ ev) {r : ℝ}
    (quiet : ∀ a, dist ((Board.Eye.iris (c.day m)) (c.P.route (c.ripple m a) Y)) ((Board.Eye.iris (c.day m)) Y) ^ 2 ≤ r) :
    dist ((Board.Eye.iris (c.day m)) (c.printFlag N T Z)) ((Board.Eye.iris (c.day m)) (c.targetFlag (sh m) (c.baseFlag N Z))) ^ 2 ≤
      2 * (8 * c.mist) ^ 2 + 2 * r := by
  obtain ⟨g,a,safe,gate,bound⟩ := h.shift fine spec hit hm
  rw [targetFlag, baseFlag, ← c.P.route_mul, gate]
  let b := c.ripple m a
  let δ := dist ((Board.Eye.iris (c.day m)) (c.P.route b Y)) ((Board.Eye.iris (c.day m)) Y)
  have err : dist ((Board.Eye.iris (c.day m)) (c.P.route g (clip Y (-C0Bc) C0Bc))) ((Board.Eye.iris (c.day m)) (c.P.route (g*b) (clip Y (-C0Bc) C0Bc))) ≤ δ := by
    rw [c.P.route_mul, (c.day m).iris_route safe, (c.day m).iris_route safe, dist_warp, dist_comm]
    have push (x : c.Flag) : (Board.Eye.iris (c.day m)) (clip x (-C0Bc) C0Bc) = clip ((Board.Eye.iris (c.day m)) x) (-C0Bc) C0Bc :=
      (c.day m).grade.toPush.push_clip ..
    rw [c.P.route_clip, push, push]
    exact dist_clip_le ..
  have back : dist ((Board.Eye.iris (c.day m)) (c.P.route (g*b) (clip Y (-C0Bc) C0Bc))) ((Board.Eye.iris (c.day m)) (c.P.route (g*b) (c.work N Z))) ≤
      c.mist := by
    apply iris_small
    rw [c.P.dist_route]
    exact h.close_work
  calc
    _ ≤ (7*c.mist + δ + c.mist)^2 := by
      apply pow_le_pow_left₀ dist_nonneg
      exact (dist_triangle4 ..).trans (add_le_add (add_le_add bound err) back)
    _ ≤ 2 * (8 * c.mist) ^ 2 + 2 * δ^2 := by linarith only [sq_nonneg (8*c.mist - δ)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (quiet a) zero_le_two)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma tracks (fine : u.P ^ (100*A) ≤ N) (spec : SpecsVBc w J c.l s T) (quiet : c.Quiet Y) :
    c.Tracks (c.baseFlag N Z) s (c.printFlag N T Z) := by
  intro ev sh hit
  rcases ev.eq_empty_or_nonempty with rfl|he
  · rw [Finset.expect_empty]; have := u.P_posBc; have := u.L_posBc; have := scale_pos c.q; positivity
  obtain ⟨ε,p,av,bd⟩ := quiet
  calc
    _ ≤ 𝔼 m ∈ ev, (2 * (8*c.mist)^2 + 2 * (scale c.q * u.P / u.L ^ (0.1:ℝ) + ε m)) :=
      Finset.expect_le_expect fun m hm => h.follow fine spec hit hm (bd m)
    _ ≤ _ := by
      rw [Finset.expect_add_distrib, Finset.expect_const he, ← Finset.mul_expect,
        Finset.expect_add_distrib, Finset.expect_const he]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (conditional he p (by have := u.X_posBc; have := scale_pos c.q; positivity) av hit.mass)) zero_le_two)).trans ?_
      have sq:=scale_pos c.q
      have hp:=u.P_posBc
      have hl:=u.L_posBc
      have hx:=u.X_posBc
      have hs:=mul_pos sq hp
      have h1:=u.rbaseBc.slackDivL hs.le 0.06 0.01 384 (by norm_num) (by norm_num)
      have h2:=u.rbaseBc.slackDivL hs.le 0.1 0.01 6 (by norm_num) (by norm_num)
      rw [u.rbase_LBc] at h1 h2
      have h3:6*((2*u.P/u.X^60)*(scale c.q*u.X^10)) ≤ scale c.q*u.P/u.L^(0.01:ℝ):=by
        have a:=(Real.rpow_le_rpow_of_exponent_le u.L0Bc
          (show (0.01:ℝ)≤1 by norm_num)).trans ((Real.rpow_one _).le.trans u.LXBc)
        have e:=u.coefXBc (i:=1) (j:=50) (c:=12) (by decide) (by norm_num)
        rw [pow_one] at e
        rw [show 6*((2*u.P/u.X^60)*(scale c.q*u.X^10))=12*(scale c.q*u.P)/u.X^50 by
          field_simp
          ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm 12, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hs.le
        exact (mul_le_mul_of_nonneg_left a (by norm_num)).trans e
      have e:c.mist^2=scale c.q*u.P/u.L^(0.06:ℝ):=by
        rw [mist,div_pow,Real.sq_sqrt hs.le,pow_two,← Real.rpow_add hl]
        norm_num
      rw [mul_pow,e]
      linarith only [h1,h2,h3]

end Primer
end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end
