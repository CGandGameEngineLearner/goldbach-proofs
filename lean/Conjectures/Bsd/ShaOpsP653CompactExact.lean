import Mathlib
import Conjectures.Bsd.ClosureShaOpsExactSupportsV2
import Conjectures.Bsd.ShaOpsP653CompactExact.Transfer

/-!
# Compactness of exact sites

The tape, rounding grid and push lemmas form independent inputs to the
transfer argument. That argument uses one-sided truncations controlled by
the common displacement law and integration relative to the lower anchor.
Here the reconstruction interval is taken to be the entire bin, so no
selection of a generic optimizer is needed. The assigned price is the
exact one in the statement, including its canonical choice of function.

Source credits and changes are recorded in the corresponding sections.
SPDX-License-Identifier: Apache-2.0
This distribution includes material by OpenAI. A full, unmodified copy
of the license for the pinned source is available directly at
https://raw.githubusercontent.com/openai/math/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE
-/

/-!
# Compactness on a single full reconstruction interval

Adapted from OpenAI, openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness
The sources in that directory are
  Ops/WholeBin.lean
  Ops/PackLift.lean
  Ops/Compact.lean
  Folded square sources: BranchAPI.lean
  BAction.lean
  Core.lean
  Full.lean
  Fee/Ends.lean
  Tape/Profile.lean
  Tape/Section.lean
SPDX-License-Identifier: Apache-2.0
https://raw.githubusercontent.com/openai/math/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE

Changes for p653. Use the staged folded squares, packs and prices directly.
Derive the endpoint views from the vanishing branch projections and evaluation
surjectivity. At empty history the credit equals the actual fee for either kind
of probe. Transport the optimizer through the given one-sided degree bound and
the exact limiting value.
-/

noncomputable section

namespace Conjectures.Bsd

open Filter Topology ShaAvArenaV2
open ShaAvCoarseV1 (Unram diffLog Cp)
open ShaAvImpossibleV1 ShaAvImpossibleV1.AR
open ShaInitialV2.Fixed ShaOpsSweetspotV2 ShaOpsExactSupportsV2

namespace ShaAvImpossibleV1

namespace Op
open ShaAvArenaV2.NSA ShaAvArenaV2.NSA.GermKit FsRebuildFixed.OpExt
variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [NumberField K] [Group G] [HIdx S]
  {n : Hy ℕ}

theorem good_zero : Op.Good n (0 : Op S K G) := by
  let r : Reidx (obj_single_tok S).choose := Reidx.grow le_rfl
  have h := binary (op_zero_pay (K := K) (G := G) r)
    (.of_forall fun _ _ _ _ => by simp)
  refine ⟨⟨∅, Set.finite_empty, supported_zero _⟩, h.1, 0, ?_⟩
  rw [h.2, abs_zero, pow_zero, one_mul]
  exact abs_nonneg _

theorem rat_zero : Op.Rat n (0 : Op S K G) := Good.rat good_zero
end Op

namespace BAction

variable {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)

theorem rat_proj (s : Set D.Br) : scriptBopRat D (scriptProj D s) := by
  intro σ
  unfold scriptProj
  split
  · exact Op.Good.rat Op.good_one
  · exact Op.rat_zero

lemma pr_finset (s : Finset D.Br) : P.pr (s : Set D.Br) = ∑ σ ∈ s, P.pr {σ} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have z : scriptBopRat D 0 := fun _ => Op.rat_zero
    have e := P.act_add z z
    rw [zero_add] at e
    have hz : P.act 0 = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
    simp only [Finset.coe_empty, Finset.sum_empty, BAction.pr,
      show scriptProj D ∅ = 0 from funext fun _ => by simp [scriptProj], hz]
  | insert σ s h ih =>
    have hp : scriptProj D (↑(insert σ s : Finset D.Br)) =
        scriptProj D {σ} + scriptProj D (↑s) := by
      funext τ
      by_cases e : τ = σ
      · subst τ
        simp [scriptProj, h]
      · simp [scriptProj, e]
    rw [Finset.sum_insert h, ← ih]
    exact (congrArg P.act hp).trans (P.act_add (rat_proj _) (rat_proj _))

lemma sum_pr : ∑ σ, P.pr {σ} = Stage.Obj.id V := by
  rw [← P.pr_finset, Finset.coe_univ, BAction.pr,
    show scriptProj D Set.univ = 1 from funext fun _ => by simp [scriptProj], P.act_one]

end BAction

private lemma cpNorm {p : ℕ} [Fact p.Prime] (E : Type) [NormedField E]
    [NormedAlgebra (Padic p) E] (z : ℤ) : ‖(z : E)‖ = ‖(z : Padic p)‖ := by
  simpa using norm_algebraMap E (z : Padic p)

lemma diffLog_zero {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (h : Unram K p) : diffLog K p = 0 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have hu : ‖(NumberField.discr K : Cp p)‖ = 1 := by
    rw [cpNorm (p := p.val) (Cp p), Padic.norm_intCast_eq_one_iff, isCoprime_comm,
      (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]
    exact h
  simp [diffLog, hu]

namespace Plate
variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp} (P : Plate D W s)

lemma enf_eq {u : FinPlace D.K} (hu : Unram D.K u.1) : P.enf u = P.base u := by
  have hr : s.ram D u.1 = 0 := by simp [Stamp.ram, diffLog_zero hu]
  exact le_antisymm (by simpa only [hr, Tower.Lat.down_zero] using P.ram u) (P.le_enf u)

end Plate

namespace Tape

variable {D : Script} {S : Square D} (t : Tape S)
variable {B : t.Hist} {X Y : t.Cut} {s w : ℝ}

theorem Opt.small {t : Tape S} {B : t.Hist} {X : t.Cut} (h : t.Opt B s X) :
    t.Small X := h.1

theorem Opt.eq {t : Tape S} {B : t.Hist} {X : t.Cut} (h : t.Opt B s X) :
    t.deg B X + s * len X = len (t.sol B s) := h.2

theorem Opt.le_hn {t : Tape S} {B : t.Hist} {X : t.Cut} (h : t.Opt B s X) :
    X ≤ t.hn B s := Delay.Good.le_leader (D := t.delay B) h

variable [Fact t.Valid]

theorem len_le_one (Z : t.Cut) : len Z ≤ 1 := (len_mono le_top).trans_eq t.len_top

theorem le_len_sol (B : t.Hist) (h : t.Small X) (w) :
    t.deg B X + w * len X ≤ len (t.sol B w) :=
  (t.valid.delay_good B).bound h w

theorem opt_hn (B s) : t.Opt B s (t.hn B s) := (t.valid.delay_good B).opt_leader s

theorem Opt.mono {t : Tape S} [Fact t.Valid] {B : t.Hist} {X Y : t.Cut}
    (h : t.Opt B s X) (k : t.Opt B w Y) (hw : s < w) : X ≤ Y :=
  (t.valid.delay_good B).opt_mono h k hw

lemma sat_top : t.sat ⊤ = ⊤ := by
  apply top_unique
  rw [← t.valid.sol_nil]
  exact t.valid.le_sat (t.valid.module_sol []) (t.valid.deg_sol []) le_top

lemma sat_bot : t.sat ⊥ = ⊥ := by
  funext w
  apply AR.len_eq_zero.mp
  refine le_antisymm ?_ (len_nonneg _)
  rcases le_total 0 w with hw|hw
  · have h := t.valid.len_le_generic (t.valid.module_sat ⊥) hw
    rw [bot_unique (t.valid.generic_sat_le ⊥), len_bot, mul_zero] at h
    exact h
  · refine (len_mono le_top).trans ?_
    change (S.V w).obj.vol ≤ 0
    rw [S.V_vol, max_eq_right hw]

lemma sec_top (B : t.Hist) : t.sec B ⊤ = t.sol B := by
  funext w
  simp only [sec, sat_top, Pi.top_apply, inf_top_eq]

lemma sec_bot (B : t.Hist) : t.sec B ⊥ = ⊥ := by
  funext w
  simp only [sec, sat_bot, Pi.bot_apply, inf_bot_eq]

end Tape

end ShaAvImpossibleV1

namespace ShaInitialV2.Fixed.FoldedSqFixed

variable {D : Script} [TapeTheory] (S : FoldedSqFixed D)

lemma view_bot (s : S.menu) : S.view s ⊥ = ⊥ := by
  apply bot_unique
  intro x hx
  apply Stage.Obj.Cut.mem_bot.mpr
  have hz (σ : D.Br) : (S.slot s).pr {σ} x = 0 := by
    have h : (S.slot s).branch σ (S.view s ⊥) = ⊥ :=
      AR.len_eq_zero.mp (by rw [S.tie.len_branch s σ S.tie.bot, len_bot, mul_zero])
    have hx' : (S.slot s).pr {σ} x ∈ (S.slot s).branch σ (S.view s ⊥) :=
      Stage.Obj.Hom.map_mem _ hx
    rwa [h, Stage.Obj.Cut.mem_bot] at hx'
  have e := congrArg (fun f : Stage.Obj.Hom (S.slot s).obj (S.slot s).obj => f x)
    (S.slot s).sum_pr
  rw [Stage.Obj.Hom.sum_apply, Stage.Obj.id_apply, Finset.sum_eq_zero fun σ _ => hz σ] at e
  exact e.symm

lemma view_top (s : S.menu) : S.view s ⊤ = ⊤ := by
  have hn : (0 : ℝ) ≤ s.val.width := (mul_pos s.val.t_pos s.val.toBand.ell_pos).le
  have h := S.tie.ev_le (B := []) (History.at_nil _) (History.on_nil _) s s.val.width
  rw [S.tape_valid.sol_nil, Pi.top_apply, Stage.Obj.Hom.map_top,
    Stage.Obj.Hom.range_eq_top.mpr (square_ev_surjective S.toSquare s),
    S.tape.hn_top (by rw [History.cost_nil]; exact hn)] at h
  exact top_unique h

omit [TapeTheory] in
private lemma base_price_bot {ι : Type} {w : ι → ℝ} {W : WC w} [W.Sound] (A : W.Bundle) :
    A.price ⊥ = 0 :=
  A.price_eq (WC.Sound.deg_bot A)

lemma phi_bot (B : S.tape.Hist) (f : Fee D) : phiFixed S B f ⊥ = 0 := by
  unfold phiFixed
  split
  · rename_i hf
    let s : S.menu := ⟨f.slot, hf.mem⟩
    have z := base_price_bot (chargedWithFixed S B s s.val.width)
    cases f.probe with
    | none =>
      rw [potFixed, S.view_bot, S.tape.deg_bot, mul_zero, sub_zero]
      exact z
    | some p =>
      erw [potFixed, prongFixed, S.view_bot, inf_bot_eq (S.probe s p),
        S.tape.deg_bot, mul_zero, sub_zero]
      exact sub_eq_zero.mpr (z.trans (base_price_bot (clippedFixed S B s p s.val.width)).symm)
  · rfl

lemma clips_nil (s : S.menu) (p : FeeProbe D) :
    clipsFixed S [] s p = S.shrink s p := by
  funext u
  unfold clipsFixed
  split
  · exact (S.shrink_eq s p ((S.slot s).enf_eq ‹_›)).symm
  · rfl

omit [TapeTheory] in
private lemma same_price {ι : Type} {w : ι → ℝ} {W : WC w} (A : W.Bundle)
    {L K : A.Bases} {h : ∀ᶠ v in cofinite, L v = A.base v}
    {k : ∀ᶠ v in cofinite, K v = A.base v} (e : L = K) (X : A.obj.Cut) :
    (A.modify L h).price X = (A.modify K k).price X := by
  subst K
  rfl

lemma phi_nil_top (f : Fee D) : phiFixed S [] f ⊤ = S.fee f := by
  rw [phiFixed, Cabinet.fee]
  split
  · rename_i hf
    cases f.probe with
    | none =>
      simp only [potFixed, S.view_top, S.tape.deg_nil, S.tape.ht_top, neg_zero,
        mul_zero, sub_zero]
      rfl
    | some p =>
      let s : S.menu := ⟨f.slot, hf.mem⟩
      have e : (clippedFixed S [] s p s.val.width).price (S.probe s p) =
          (S.shrunk s p s.val.width).price (S.probe s p) :=
        same_price ((S.slot s).can _) (S.clips_nil s p) _
      erw [potFixed, prongFixed, S.view_top, inf_top_eq (S.probe s p), S.tape.deg_nil,
        S.tape.ht_top, neg_zero, mul_zero, sub_zero, e]
      rfl
  · rfl


def wholeBin : BinFixed S where
  H := []
  lo := ⊥
  hi := ⊤
  a := 0
  δ := 0
  valid := ⟨History.at_nil _, History.on_nil _⟩
  fine_lo := S.nice_bot.toFine
  fine_hi := S.nice_top.toFine
  le := bot_le
  a_nonneg := le_rfl
  δ_nonneg := le_rfl
  opt_lo := S.tape.opt_bot []
  opt_hi := by simpa only [History.cost_nil, add_zero] using S.tape.opt_top []
  sp := History.on_nil _
  sp_lo := S.tape.sp_bot
  sp_hi := S.tape.sp_top

lemma respects_wholeBin {e : Gate →* Gate} (h : Function.Injective e) :
    S.wholeBin.Respects e where
  inj := h
  stable _ := History.on_nil _
  stable_lo _ := S.tape.stable_bot _
  stable_hi _ := S.tape.stable_top _

lemma wt_wholeBin (X) : S.wholeBin.wt X = len X := by
  simp only [BinFixed.wt, wholeBin, len_bot, sub_zero]

lemma mass_wholeBin : S.wholeBin.mass = 1 := by
  rw [BinFixed.mass, wt_wholeBin]; exact S.tape_valid.total_cut

lemma score_wholeBin (B X) : S.wholeBin.score B X = S.tape.deg B X := by
  simp only [BinFixed.score, wholeBin, List.append_nil, S.tape.deg_bot, sub_zero, zero_mul, add_zero]

lemma value_wholeBin (B w) : S.wholeBin.value B w = len (S.tape.sol B w) := by
  change len (S.tape.sec (B ++ []) ⊤ (0+w)) - len (S.tape.sec (B ++ []) ⊥ (0+w)) = _
  rw [zero_add, List.append_nil, S.tape.sec_top, S.tape.sec_bot, Pi.bot_apply, len_bot, sub_zero]

lemma good_wholeBin {X} (h : S.Good X) : S.wholeBin.Good X := ⟨bot_le, le_top,h⟩

lemma fine_wholeBin {X} (h : S.Fine X) : S.wholeBin.Fine X := ⟨bot_le, le_top,h⟩

lemma deg_nil_lb {B w X} (h : S.tape.Opt B w X) : -|w| ≤ S.tape.deg [] X := by
  rw [S.tape.deg_nil]
  apply le_trans _ (S.tape.deg_le_neg_ht B X)
  have p : w * len X ≤ |w| :=
    (mul_le_mul (le_abs_self _) (S.tape.len_le_one X) (len_nonneg _) (abs_nonneg _)).trans_eq
      (mul_one _)
  linarith [h.eq, len_nonneg (S.tape.sol B w)]

lemma opt_cut_price [FlagTheory.{1}] [BasicPriceTheoryExact] (S : FoldedSqFixed D)
    {p} (hp : Unram D.K p) {g : Levels} {Q : VPlace D.K p → S.State}
    (h : ∀ v, SupportsExact g (Q v)) (t) :
    S.tape.Opt (S.charges g Q) (g.hi - t) (cut (S.priceP Q) t : S.states).val := by
  rw [S.cut_price' hp h]
  exact S.tape.opt_hn ..

lemma eq_cut_price [FlagTheory.{1}] [BasicPriceTheoryExact] (S : FoldedSqFixed D)
    {p} (hp : Unram D.K p) {g : Levels} {Q : VPlace D.K p → S.State}
    (h : ∀ v, SupportsExact g (Q v)) {t} (ht : ContinuousAt (cut (S.priceP Q)) t)
    {X} (hx : S.tape.Opt (S.charges g Q) (g.hi - t) X) :
    X = (cut (S.priceP Q) t : S.states).val := by
  apply le_antisymm
  · rw [S.cut_price' hp h]
    exact hx.le_hn
  have lim : Tendsto (fun u => (cut (S.priceP Q) u : S.states).val)
      (𝓝[>] t) (𝓝 (cut (S.priceP Q) t : S.states).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (ht.tendsto.mono_left nhdsWithin_le_nhds)
  exact le_of_tendsto lim <| eventually_mem_nhdsWithin.mono fun _ hu =>
    (S.opt_cut_price hp h _).mono hx (sub_lt_sub_left hu _)

end ShaInitialV2.Fixed.FoldedSqFixed

namespace ShaOpsSweetspotV2.PackFixed

variable [TapeTheory] {D : Script} {P : PackFixed D}

lemma valid_nil (P : PackFixed D) : P.Valid [] := ⟨History.at_nil _, History.on_nil _⟩

lemma Bounded.good {X : P.Cuts} (h : P.Bounded X) : P.Good X :=
  fun i => ⟨(h.fine i).lo, (h.fine i).hi, (h.fine i).cut.good⟩

lemma valid_rounds {p : Nat.Primes} (hp : Unram D.K p) (g : Levels)
    {a : VPlace D.K p → Fin g.n → P.Cuts} (h : ∀ v i, P.Bounded (a v i)) :
    P.Valid (g.rounds a) where
  active := (g.rounds_at a).imp fun v e => by rw [e]; exact hp
  bounded := (g.on_rounds ..).mpr h

namespace Transfer
variable {S : FoldedSqFixed D} (r : P.Transfer S)

lemma lift_motion {X} (h : P.Good X) (g : Gate) :
    r.lift (fun i => (P.S i.1).tape.motion (P.e g) (X i)) =
      S.tape.motion g (r.lift X) :=
  r.lift_gate h g

lemma nice_lift {X} (h : P.Bounded X) (k : ∀ i, (P.S i.1).tape.Sp (X i)) :
    S.Nice (r.lift X) :=
  ⟨r.fine h, r.sp h.good k⟩

lemma cheap_lift {X} (h : P.Bounded X) (k : Tendsto (P.score [] X) ultra (𝓝 0)) :
    S.tape.Cheap (r.lift X) := by
  have small := (r.fine h).small
  obtain ⟨_, t, le⟩ := r.deg h P.valid_nil
  rw [tendsto_nhds_unique t k, History.instCut_nil, S.tape.deg_nil] at le
  exact ⟨small, le_antisymm (neg_nonneg.mp (nonneg_of_mul_nonneg_right le P.pos))
    small.ht_nonneg⟩

lemma opt_lift {B} (k : P.Valid B) {X} (h : P.Bounded X) (w : ℝ)
    (e : ∀ n, P.score B X n + w * P.wt X n = P.value B w n) :
    S.tape.Opt (B.instCut r.lift) w (r.lift X) := by
  obtain ⟨c,t,le⟩ := r.deg h k
  have ev := tendsto_nhds_unique (r.value k w)
    ((t.add ((r.len_lift h.good).const_mul w)).congr e)
  have small := (r.fine h).small
  exact ⟨small, le_antisymm (S.tape.le_len_sol _ small _)
    ((mul_le_mul_iff_right₀ P.pos).mp (by rw [ev]; linarith))⟩

lemma lift_rounds [FlagTheory.{1}] {p} (g : Levels) {a : VPlace D.K p → Fin g.n → P.Cuts}
    (Q : VPlace D.K p → S.State)
    (h : ∀ v i, r.lift (a v i) = (cut (Q v) (g i.succ) : S.states).val) :
    (g.rounds a).instCut r.lift = S.charges g Q := by
  rw [g.instCut_rounds, S.charges_eq]
  simp_rw [h]

end Transfer

end ShaOpsSweetspotV2.PackFixed

namespace ShaAvImpossibleV1.Ops.Compact
open ShaOpsSweetspotV2.PackFixed

variable [TapeTheory] [FlagTheory.{1}] {D : Script}

variable (S : ℕ → ModelFixed D)

def pack : PackFixed D where
  S n := (S n).toFoldedSqFixed
  J _ := Unit
  finite _ := inferInstance
  bin n _ := (S n).wholeBin
  e := MonoidHom.id Gate
  respects n _ := (S n).respects_wholeBin (fun _ _ e => e)
  m := 1
  pos := zero_lt_one
  mass := by simp [FoldedSqFixed.mass_wholeBin]
  mesh _ he := .of_forall fun _ _ => he.le

lemma sum_eq {n} (f : (pack S).J n → ℝ) :
    (letI := (pack S).finite n; ∑ j, f j) = f () := by
  exact Fintype.sum_unique (fun u : Unit => f u)

lemma credits_eq (f : Fee D) (n : ℕ) : (pack S).credits f n = (S n).fee f := by
  rw [credits, sum_eq]
  change phiFixed (S n).toFoldedSqFixed [] f ⊤ - phiFixed (S n).toFoldedSqFixed [] f ⊥ = _
  rw [FoldedSqFixed.phi_bot, sub_zero, FoldedSqFixed.phi_nil_top]

lemma credits_le (f : Fee D) (n : ℕ) : (pack S).credits f n ≤ (S n).fee f :=
  (credits_eq S f n).le

lemma mass_one : (pack S).m = 1 := rfl

abbrev Seq := ∀ n, (S n).states

def cuts (X : Seq S) : (pack S).Cuts := fun i => (X i.1).val

lemma good (X : Seq S) : (pack S).Good (cuts S X) :=
  fun i => (S i.1).good_wholeBin ((S i.1).good _)

lemma weight (X : Seq S) (n) :
    (pack S).wt (cuts S X) n = len (X n) := by
  rw [wt, sum_eq]
  exact (S n).wt_wholeBin _

lemma score (B : (pack S).Hist) (X : Seq S) (n) :
    (pack S).score B (cuts S X) n =
      (S n).tape.deg ((pack S).run B ⟨n,()⟩) (X n) := by
  rw [PackFixed.score, sum_eq]
  exact (S n).score_wholeBin ..

lemma value (B : (pack S).Hist) (w : ℝ) (n) :
    (pack S).value B w n = len ((S n).tape.sol ((pack S).run B ⟨n,()⟩) w) := by
  rw [PackFixed.value, sum_eq]
  exact (S n).value_wholeBin ..

lemma score_cheap (X : Seq S) (h : ∀ n, (S n).Cheap (X n)) (n) :
    (pack S).score [] (cuts S X) n = 0 := by
  rw [score]
  change (S n).tape.deg [] (X n) = 0
  rw [(S n).tape.deg_nil, (h n).raw.ht, neg_zero]

lemma bounded_cheap (X : Seq S) (h : ∀ n, (S n).Cheap (X n)) :
    (pack S).Bounded (cuts S X) where
  fine i := (S i.1).fine_wholeBin (h i.1).nice.toFine
  bound := ⟨0, .of_forall fun n => (score_cheap S X h n).ge⟩

variable {S} {T : FoldedSqFixed D} (r : (pack S).Transfer T)

lemma lift_optimizer {B} (k : (pack S).Valid B) (w : ℝ) (X : Seq S)
    (h : ∀ n, (S n).tape.Opt ((pack S).run B ⟨n,()⟩) w (X n)) :
    T.tape.Opt (B.instCut r.lift) w (r.lift (cuts S X)) := by
  have hx : (pack S).Bounded (cuts S X) := {
    fine := fun i => (S i.1).fine_wholeBin ⟨(S i.1).good (X i.1), (h i.1).small⟩
    bound := ⟨-|w|, .of_forall fun n => by rw [score]; exact (S n).deg_nil_lb (h n)⟩ }
  exact r.opt_lift k hx w fun n => by rw [score, weight, value]; exact (h n).eq

end ShaAvImpossibleV1.Ops.Compact

namespace ShaAvImpossibleV1.Fee
variable {D : Script} {M N : Menu}

lemma valid_ordinary {s : Stamp} (hs : s ∈ M) : (ordinary (D := D) s).Valid M where
  mem := hs
  thinner := by intro p hp; cases hp

lemma Valid.mono {f : Fee D} (h : f.Valid M) (k : M ≤ N) : f.Valid N where
  mem := k h.mem
  thinner hp i t ht := ⟨k (h.thinner hp i t ht).1, (h.thinner hp i t ht).2⟩

end ShaAvImpossibleV1.Fee

namespace ShaInitialV2.Fixed.ModelFixed
variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : ModelFixed D)
  {f : Fee D} {M : Menu}

lemma budget_valid (h : f.Valid M) : S.budget M f = S.fee f := by
  rw [budget, ite_eq_left h]

lemma budget_invalid (h : ¬ f.Valid M) : S.budget M f = 0 := by
  rw [budget, ite_eq_right h]

end ShaInitialV2.Fixed.ModelFixed

end Conjectures.Bsd

end

/- Compactness conclusion, adapted from OpenAI, openai/math,
25d68c071b4859f800ddbe07a3d51f37830104d2, Apache 2.0,
lean/OAI/NumberTheory/ShaFiniteness/Ops/Compact.lean.
Integrated the exact sites with the single-bin transfer for the fixed API. -/
noncomputable section
namespace Conjectures.Bsd
open Filter Topology ShaAvArenaV2
open ShaAvCoarseV1 (Unram)
open ShaAvImpossibleV1 ShaAvImpossibleV1.AR
open ShaInitialV2.Fixed ShaOpsSweetspotV2 ShaOpsExactSupportsV2
open ShaOpsExactSupportsV2.ModelFixedExact
namespace ShaAvImpossibleV1.Ops.Compact
open ShaOpsSweetspotV2.PackFixed
variable [TapeTheory] [FlagTheory.{1}] {D : Script}
variable {S : ℕ → ModelFixed D} {T : FoldedSqFixed D} (r : (pack S).Transfer T)
def matchCuts : CutMatch ultra (fun n => (S n).State) T.State where
  Rel X x := r.lift (cuts S X) = (x : T.states).val
  bot := r.lift_lo
  top := r.lift_hi
  sup {X _ Y _} h k :=
    (r.lift_sup (good S X) (good S Y)).trans (congrArg₂ _ h k)
  inf {X _ Y _} h k :=
    (r.lift_inf (good S X) (good S Y)).trans (congrArg₂ _ h k)
  trace {X _} h := by
    have t := r.len_lift (good S X)
    rw [h, mass_one, one_mul] at t
    exact t.congr (weight S X)

variable [PriceTheoryExact]

def relimit : Relimit ultra S T where
  m := matchCuts r
  move g {X x} h := by
    change r.lift (cuts S (fun n => (S n).motion g (X n))) = (T.motion g x).val
    rw [T.coe_motion]
    refine Eq.trans ?_ ((r.lift_motion (good S X) g).trans (congrArg (T.tape.motion g) h))
    apply congrArg r.lift
    funext i
    exact (S i.1).coe_motion g (X i.1)
  cheap X h := by
    have k := bounded_cheap S X h
    have n := r.nice_lift k (fun i => (S i.1).inv (X i.1))
    exact ⟨⟨_, n.mem_states⟩, rfl, r.cheap_lift k
      (tendsto_const_nhds.congr fun n => (score_cheap S X h n).symm)⟩
  optimizer {p} hp g x y hx hy samples free t ht := by
    let a (v : VPlace D.K p) (i : Fin g.n) := cuts S (fun n => cut (x n v) (g i.succ))
    have valid := valid_rounds hp g (a := a)
      (fun v i => bounded_cheap S _ (fun n => free n v i))
    change r.lift (cuts S (fun n => cut ((S n).priceP (x n)) t)) = _
    apply T.eq_cut_price hp hy ht
    rw [← r.lift_rounds g (a := a) y samples]
    apply lift_optimizer r valid
    intro n
    have eq : (pack S).run (g.rounds a) ⟨n,()⟩ = (S n).charges g (x n) := by
      rw [run, g.instCut_rounds, (S n).charges_eq]
      rfl
    rw [eq]
    exact (S n).opt_cut_price hp (hx n) t

variable [RebuildTheoryFixed]

theorem compact {p} (hp : Unram D.K p) {M : Menu} (hc : Countable M) :
    let site := fun w : RequestedFixed D M => exactSite w.val hp M
    ∃ need : Set (Fee D), need.Countable ∧ ∀ m : ℕ → RequestedFixed D M,
      (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in ultra, (site (m n)).budget b ≤ C) →
      ∃ t, Nonempty (Ops.Transfer ultra (site ∘ m) (site t)) := by
  let ord (a : M) : Fee D := .ordinary a.val
  refine ⟨Set.range ord, Set.countable_range _, ?_⟩
  intro m h
  let S n := (m n).val
  have fits : (pack S).Fits M := by
    refine ⟨fun n => (m n).property, ?_⟩
    intro a
    have valid : (ord a).Valid M := Fee.valid_ordinary a.property
    obtain ⟨C, k⟩ := h _ (Set.mem_range_self a)
    exact ⟨C, k.mono fun n hn => (credits_le S (ord a) n).trans
      (((S n).budget_valid valid).symm.trans_le hn)⟩
  obtain ⟨T, e, ⟨r⟩⟩ := RebuildTheoryFixed.rebuild _ fits
  apply (relimit r).compact hp e.ge
  intro f hf ε he
  filter_upwards [r.fee (hf.mono e.ge) ε he] with n hn
  rw [mass_one, one_mul] at hn
  exact hn.trans (add_le_add (credits_le S f n) le_rfl)

end ShaAvImpossibleV1.Ops.Compact
end Conjectures.Bsd
end

theorem Conjectures.Bsd.ShaOpsP653CompactExact : (Conjectures.Bsd.ShaOpsExactSupportsV2.BlockOpsCompactExact) := by
  intro t f p r D q hq M hc
  exact Conjectures.Bsd.ShaAvImpossibleV1.Ops.Compact.compact hq hc
