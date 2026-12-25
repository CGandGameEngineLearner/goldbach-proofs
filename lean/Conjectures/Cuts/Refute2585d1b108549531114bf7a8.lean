import Mathlib
import Conjectures.Bsd.ClosureExportNsaShaMega

noncomputable section

namespace CabinetPortalRefute

open Filter Topology Classical
open scoped BigOperators
open Conjectures.Bsd.NsaShaMega
open Conjectures.Bsd.NsaShaMega.NSA
open Conjectures.Bsd.NsaShaMega.Growth
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ## Section 1: Concrete Script D0 with 1-by-1 index set and exact cost on powers -/

section ScriptSetup

open Conjectures.Bsd.NsaShaMega.NSA.ShelfModel

private abbrev S0 : NSA.Obj.{0} := NSA.fixed PUnit.{1}

private lemma hyVal_std_fun {α : Type*} (x : α) :
    hyVal (std x) = (↑(fun _ : World => x) : Germ full α) := rfl

private lemma hyVal_germ_fun (j : ShelfModel.Stage) {α : Type*} (f : Sample → α) :
    hyVal (germ j f) = (↑(fun w : World => f (trim j w)) : Germ full α) := by
  change ((hyEquivG α) ((hyEquivG α).symm (GermKit.g j f))).1 = _
  rw [(hyEquivG α).apply_symm_apply]
  rfl

private lemma repSeq_S0_eq :
    ∀ᶠ i in base (repStage S0), repSeq S0 i = PUnit.{1} := by
  have h := (GermKit.g_surj _ (GermKit.image S0)).choose_spec.choose_spec
  change GermKit.g (repStage S0) (repSeq S0) = GermKit.gc (Type 0) PUnit.{1} at h
  have hv : (↑(fun w : World => repSeq S0 (trim (repStage S0) w)) : Germ full (Type 0)) =
      (↑(fun _ : World => PUnit.{1}) : Germ full (Type 0)) := congrArg Subtype.val h
  have hev : ∀ᶠ w in full, repSeq S0 (trim (repStage S0) w) = PUnit.{1} := Germ.coe_eq.mp hv
  exact hev

private def hidxFinS0 : (objOfSeq (repStage S0) fun i => Fintype (repSeq S0 i)).El :=
  let hr := reindex_of_eventually repSeq_S0_eq
  let r : Reidx (repStage S0) := hr.choose
  let hreq : ∀ i, repSeq S0 (r i) = PUnit.{1} := hr.choose_spec.2
  (GermKit.fiberEquiv (objOfSeq (repStage S0) fun i => Fintype (repSeq S0 i))).symm
    ⟨GermKit.pay r.stage (fun i =>
        cast (congrArg Fintype (hreq i).symm) (inferInstance : Fintype PUnit.{1})),
     by
       rw [GermKit.tok_pay]
       have hg : GermKit.g r.stage (fun i => Fintype (repSeq S0 (r i))) =
           GermKit.g (repStage S0) (fun i => Fintype (repSeq S0 i)) :=
         GermKit.g_reidx r (fun i => Fintype (repSeq S0 i))
       exact hg.trans ((GermKit.imageEquiv (Type 0)).apply_symm_apply _).symm⟩

private def hidxDecS0 : (objOfSeq (repStage S0) fun i => DecidableEq (repSeq S0 i)).El :=
  let hr := reindex_of_eventually repSeq_S0_eq
  let r : Reidx (repStage S0) := hr.choose
  let hreq : ∀ i, repSeq S0 (r i) = PUnit.{1} := hr.choose_spec.2
  (GermKit.fiberEquiv (objOfSeq (repStage S0) fun i => DecidableEq (repSeq S0 i))).symm
    ⟨GermKit.pay r.stage (fun i =>
        cast (congrArg DecidableEq (hreq i).symm) (inferInstance : DecidableEq PUnit.{1})),
     by
       rw [GermKit.tok_pay]
       have hg : GermKit.g r.stage (fun i => DecidableEq (repSeq S0 (r i))) =
           GermKit.g (repStage S0) (fun i => DecidableEq (repSeq S0 i)) :=
         GermKit.g_reidx r (fun i => DecidableEq (repSeq S0 i))
       exact hg.trans ((GermKit.imageEquiv (Type 0)).apply_symm_apply _).symm⟩

private lemma hcard_S0 : hcard S0 = std 1 := by
  apply hyVal_injective
  change ((hyEquivG ℕ) ((hyEquivG ℕ).symm (GermKit.G.map Nat.card (GermKit.image S0)))).1 =
    hyVal (std 1)
  rw [(hyEquivG ℕ).apply_symm_apply, hyVal_std_fun]
  change Germ.map Nat.card (↑(fun _ : World => PUnit.{1}) : Germ full (Type 0)) = _
  rw [Germ.map_coe]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => by simp)

private def n0 : HNat := hyLift1 (fun m : ℕ => m.factorial ^ 3) NSA.idx

private lemma hyVal_idx :
    hyVal NSA.idx = (↑(fun w : World => w.idx) : Germ full ℕ) :=
  hyVal_germ_fun ShelfModel.Stage.first Sample.idx

private lemma idx_eventually_ge (k : ℕ) : ∀ᶠ w in full, k ≤ w.idx :=
  ShelfModel.idx_ge (fun _ => k)

private lemma hyVal_n0_real :
    hyVal (hnatToReal n0) = (↑(fun w : World => ((w.idx.factorial ^ 3 : ℕ) : ℝ)) : Germ full ℝ) := by
  rw [hnatToReal, n0, hyVal_lift1, hyVal_lift1, hyVal_idx]
  rfl

private lemma hnatToReal_n0_pos : (0 : HReal) < hnatToReal n0 := by
  refine lt_of_le_of_ne ?_ ?_
  · change hyVal (std (0 : ℝ)) ≤ hyVal (hnatToReal n0)
    rw [hyVal_std_fun, hyVal_n0_real, Germ.coe_le]
    exact Eventually.of_forall fun w => by positivity
  · intro h
    have he := Germ.coe_eq.mp ((hyVal_std_fun (0 : ℝ)).symm.trans ((congrArg hyVal h).trans hyVal_n0_real))
    obtain ⟨w, hw⟩ := he.exists
    have hpos : (0 : ℝ) < ((w.idx.factorial ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast pow_pos (Nat.factorial_pos w.idx) 3
    linarith

private lemma fits_S0_n0 : Fits S0 n0 where
  large := by
    rintro ⟨k, hk⟩
    have h1 : |hnatToReal n0| = hnatToReal n0 := abs_of_pos hnatToReal_n0_pos
    rw [h1, abs_one, mul_one] at hk
    have h2 : max (2 : HReal) |(2 : HReal)| = std 2 := by
      have habs : |(2 : HReal)| = std 2 := abs_of_nonneg (by
        change hyVal (std (0 : ℝ)) ≤ hyVal (std (2 : ℝ))
        rw [hyVal_std_fun, hyVal_std_fun, Germ.coe_le]
        exact Eventually.of_forall fun _ => by norm_num)
      rw [habs]
      change max (std 2) (std 2) = std 2
      exact max_self _
    rw [h2] at hk
    have hpow : (std (2 : ℝ) : HReal) ^ k = std ((2 : ℝ) ^ k) := by
      apply hyVal_injective
      change hyVal (hyLift1 (fun x : ℝ => x ^ k) (std 2)) = hyVal (std ((2 : ℝ) ^ k))
      rw [hyVal_lift1, hyVal_std_fun, hyVal_std_fun]
      rfl
    rw [hpow] at hk
    have hle : ∀ᶠ w in full, ((w.idx.factorial ^ 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      change hyVal (hnatToReal n0) ≤ hyVal (std ((2 : ℝ) ^ k)) at hk
      rw [hyVal_n0_real, hyVal_std_fun, Germ.coe_le] at hk
      exact hk
    have hbig : ∀ᶠ w in full, 2 ^ k + 1 ≤ w.idx := idx_eventually_ge (2 ^ k + 1)
    obtain ⟨w, hw1, hw2⟩ := (hle.and hbig).exists
    have hfac : w.idx ≤ w.idx.factorial := Nat.self_le_factorial w.idx
    have hpow3 : w.idx ≤ w.idx.factorial ^ 3 :=
      hfac.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
    have hnat : 2 ^ k + 1 ≤ w.idx.factorial ^ 3 := hw2.trans hpow3
    have hreal : ((2 ^ k + 1 : ℕ) : ℝ) ≤ ((w.idx.factorial ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal hw1
    linarith
  small := by
    have hlog0 : hlog (hnatToReal (hcard S0)) = (0 : HReal) := by
      rw [hcard_S0]
      apply hyVal_injective
      change hyVal (hlog (hnatToReal (std 1))) = hyVal (std (0 : ℝ))
      rw [hlog, hnatToReal, hyVal_lift1, hyVal_lift1, hyVal_std_fun, hyVal_std_fun]
      rw [Germ.map_coe, Germ.map_coe]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => by simp)
    rw [hlog0]
    rintro ⟨k, hk⟩
    rw [abs_zero, mul_zero, abs_of_pos hnatToReal_n0_pos] at hk
    exact (not_lt_of_ge hk) hnatToReal_n0_pos

private def D0 : Script where
  K := ℚ
  field := inferInstance
  numberField := inferInstance
  galois := inferInstance
  S := S0
  n := n0
  idx := ⟨hidxFinS0, hidxDecS0⟩
  ne := ⟨std PUnit.unit⟩
  fits := fits_S0_n0

private lemma std_le_std_iff (a b : ℝ) : (std a : HReal) ≤ std b ↔ a ≤ b := by
  change hyVal (std a) ≤ hyVal (std b) ↔ a ≤ b
  rw [hyVal_std_fun, hyVal_std_fun, Germ.coe_le]
  exact ⟨fun h => h.exists.choose_spec, fun h => Eventually.of_forall fun _ => h⟩

private lemma std_add_eq (a b : ℝ) : (std (a + b) : HReal) = std a + std b :=
  EmbedStd.add (K := HReal) a b

private lemma std_mul_eq (a b : ℝ) : (std (a * b) : HReal) = std a * std b :=
  EmbedStd.mul (K := HReal) a b

private lemma hasSt_sts {x : HReal} {r : ℝ} (h : HasSt x r) : sts x = r := by
  unfold sts
  have hne : {a : ℝ | EmbedStd.up a ≤ x}.Nonempty :=
    ⟨r - 1, h.1 (r - 1) (by linarith)⟩
  have hbdd : BddAbove {a : ℝ | EmbedStd.up a ≤ x} := by
    refine ⟨r + 1, fun a ha => ?_⟩
    exact (std_le_std_iff a (r + 1)).mp (ha.trans (h.2 (r + 1) (by linarith)))
  apply le_antisymm
  · refine csSup_le hne fun a ha => ?_
    by_contra hlt
    push Not at hlt
    have hm : r < (r + a) / 2 := by linarith
    have h1 := h.2 ((r + a) / 2) hm
    have h2 : a ≤ (r + a) / 2 := (std_le_std_iff a ((r + a) / 2)).mp (ha.trans h1)
    linarith
  · apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    exact le_csSup hbdd (h.1 a ha)

private lemma hasSt_std (r : ℝ) : HasSt (std r) r :=
  ⟨fun a ha => (std_le_std_iff a r).mpr ha.le, fun b hb => (std_le_std_iff r b).mpr hb.le⟩

private lemma hasSt_add {x y : HReal} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (x + y) (a + b) := by
  constructor
  · intro c hc
    let ε := (a + b - c) / 2
    have hε : 0 < ε := by positivity
    have h1 := hx.1 (a - ε) (by linarith)
    have h2 := hy.1 (b - ε) (by linarith)
    have hsum : (std c : HReal) = std (a - ε) + std (b - ε) := by
      have : c = (a - ε) + (b - ε) := by dsimp [ε]; ring
      rw [this]
      exact std_add_eq (a - ε) (b - ε)
    rw [hsum]
    exact add_le_add h1 h2
  · intro c hc
    let ε := (c - (a + b)) / 2
    have hε : 0 < ε := by positivity
    have h1 := hx.2 (a + ε) (by linarith)
    have h2 := hy.2 (b + ε) (by linarith)
    have hsum : (std c : HReal) = std (a + ε) + std (b + ε) := by
      have : c = (a + ε) + (b + ε) := by dsimp [ε]; ring
      rw [this]
      exact std_add_eq (a + ε) (b + ε)
    rw [hsum]
    exact add_le_add h1 h2

private lemma hasSt_mul_pos_std {x : HReal} {a c : ℝ} (hc : 0 < c) (hx : HasSt x a) :
    HasSt (x * std c) (a * c) := by
  have hsc : (0 : HReal) < std c := by
    refine lt_of_le_of_ne ((std_le_std_iff 0 c).mpr hc.le) ?_
    intro e
    have := (std_le_std_iff c 0).mp e.ge
    linarith
  constructor
  · intro t ht
    have h1 : t / c < a := (div_lt_iff₀ hc).mpr ht
    have h2 := mul_le_mul_of_nonneg_right (hx.1 (t / c) h1) hsc.le
    have h3 : (std (t / c) : HReal) * std c = std t := by
      rw [← std_mul_eq, div_mul_cancel₀ t hc.ne']
    rwa [h3] at h2
  · intro t ht
    have h1 : a < t / c := (lt_div_iff₀ hc).mpr ht
    have h2 := mul_le_mul_of_nonneg_right (hx.2 (t / c) h1) hsc.le
    have h3 : (std (t / c) : HReal) * std c = std t := by
      rw [← std_mul_eq, div_mul_cancel₀ t hc.ne']
    rwa [h3] at h2

private lemma hasSt_mul_std {x : HReal} {a c : ℝ} (hx : HasSt x a) :
    HasSt (x * std c) (a * c) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hpos : 0 < -c := neg_pos.mpr hc
    have h1 := hasSt_mul_pos_std hpos hx
    have hneg : ∀ y : ℝ, (std (-y) : HReal) = -(std y) := fun y => by
      apply eq_neg_of_add_eq_zero_left
      rw [← std_add_eq, neg_add_cancel]
      rfl
    constructor
    · intro t ht
      have h2 := h1.2 (-t) (by linarith)
      rw [hneg c, mul_neg, hneg t] at h2
      exact neg_le_neg_iff.mp h2
    · intro t ht
      have h2 := h1.1 (-t) (by linarith)
      rw [hneg c, mul_neg, hneg t] at h2
      exact neg_le_neg_iff.mp h2
  · rw [mul_zero]
    change HasSt (x * 0) 0
    rw [mul_zero]
    exact hasSt_std 0
  · exact hasSt_mul_pos_std hc hx

private lemma opRank_zero_or_one (T : D0.R) : Op.rank T = 0 ∨ Op.rank T = 1 := by
  let uFin := opIdxFinSeq D0.S
  let uA := opUnpack T
  let k := uA.1.stage.joint uFin.1.stage
  let pA := Reidx.grow (ShelfModel.Stage.le_joint_left uA.1.stage uFin.1.stage)
  let pF := Reidx.grow (ShelfModel.Stage.le_joint_right uA.1.stage uFin.1.stage)
  let fRank : Sample → ℕ := fun i =>
    if hF : repSeq D0.S (uFin.1 (pF i)) = repSeq D0.S (uA.1 (pA i)) then
      letI : Fintype (repSeq D0.S (uA.1 (pA i))) := cast (congrArg Fintype hF) (uFin.2 (pF i))
      Matrix.rank (fun a b => (uA.2 (pA i) a b).coeff 1)
    else 0
  have hraw_eq : T.rawRank = germ k fRank := rfl
  have hS : ∀ᶠ w in full, repSeq D0.S (uA.1 (pA (trim k w))) = PUnit.{1} := by
    have h1 : ∀ᶠ w in full, uA.1 (pA (trim k w)) = trim (repStage D0.S) w :=
      (pA.eqv.and uA.1.eqv).mono fun w hw => by
        obtain ⟨hw1, hw2⟩ := hw
        change pA (trim k w) = trim uA.1.stage w at hw1
        change uA.1 (trim uA.1.stage w) = trim (repStage D0.S) w at hw2
        rw [hw1, hw2]
    filter_upwards [h1, repSeq_S0_eq] with w hw1 hw2
    rw [hw1]
    exact hw2
  have h01 : ∀ᶠ w in full, fRank (trim k w) = 0 ∨ fRank (trim k w) = 1 := by
    filter_upwards [hS] with w hw
    dsimp only [fRank]
    split_ifs with hF
    · let : Fintype (repSeq D0.S (uA.1 (pA (trim k w)))) :=
        cast (congrArg Fintype hF) (uFin.2 (pF (trim k w)))
      have hcard1 : Fintype.card (repSeq D0.S (uA.1 (pA (trim k w)))) = 1 := by
        have hnc : Nat.card (repSeq D0.S (uA.1 (pA (trim k w)))) = 1 := by
          rw [hw]; simp
        rwa [Nat.card_eq_fintype_card] at hnc
      have hle : Matrix.rank (fun a b => (uA.2 (pA (trim k w)) a b).coeff 1) ≤ 1 := by
        calc
          Matrix.rank (fun a b => (uA.2 (pA (trim k w)) a b).coeff 1)
              ≤ Fintype.card (repSeq D0.S (uA.1 (pA (trim k w)))) := Matrix.rank_le_card_height _
          _ = 1 := hcard1
      omega
    · left; rfl
  have hor := (Ultrafilter.eventually_or (f := uf)).mp h01
  rcases hor with hzero | hone
  · left
    have hraw : T.rawRank = std 0 := by
      rw [hraw_eq]
      apply hyVal_injective
      rw [hyVal_germ_fun, hyVal_std_fun]
      exact Germ.coe_eq.mpr hzero
    unfold Op.rank
    have hcard_D0 : hcard D0.S = std 1 := hcard_S0
    rw [hraw, hcard_D0]
    have hdiv : hnatToReal (std 0) / hnatToReal (std 1) = std (0 : ℝ) := by
      apply hyVal_injective
      change hyVal (hyLift2 (· / ·) (hyLift1 Nat.cast (std 0)) (hyLift1 Nat.cast (std 1))) = hyVal (std 0)
      rw [hyVal_lift2, hyVal_lift1, hyVal_lift1, hyVal_std_fun, hyVal_std_fun, hyVal_std_fun]
      rw [Germ.map_coe, Germ.map_coe, Germ.map₂_coe]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => by simp)
    rw [hdiv]
    exact hasSt_sts (hasSt_std 0)
  · right
    have hraw : T.rawRank = std 1 := by
      rw [hraw_eq]
      apply hyVal_injective
      rw [hyVal_germ_fun, hyVal_std_fun]
      exact Germ.coe_eq.mpr hone
    unfold Op.rank
    have hcard_D0 : hcard D0.S = std 1 := hcard_S0
    rw [hraw, hcard_D0]
    have hdiv : hnatToReal (std 1) / hnatToReal (std 1) = std (1 : ℝ) := by
      apply hyVal_injective
      change hyVal (hyLift2 (· / ·) (hyLift1 Nat.cast (std 1)) (hyLift1 Nat.cast (std 1))) = hyVal (std 1)
      rw [hyVal_lift2, hyVal_lift1, hyVal_std_fun, hyVal_std_fun]
      rw [Germ.map_coe, Germ.map₂_coe]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => by simp)
    rw [hdiv]
    exact hasSt_sts (hasSt_std 1)

private lemma opCost_nonneg (T : D0.R) : 0 ≤ Op.cost D0.n T := by
  have hlog_nn : (0 : HReal) ≤ T.logHouse := by
    let u := opUnpack T
    let fH : Sample → ℝ := fun i =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ a b g (v : Arch D0.K), ‖v ((u.2 i a b).coeff g)‖ ≤ Real.exp c}
    have hlh : T.logHouse = germ u.1.stage fH := rfl
    change hyVal (std (0 : ℝ)) ≤ hyVal T.logHouse
    rw [hlh, hyVal_std_fun, hyVal_germ_fun, Germ.coe_le]
    exact Eventually.of_forall fun w => Real.sInf_nonneg fun c hc => hc.1
  have hdiv_nn : (0 : HReal) ≤ T.logHouse / hnatToReal D0.n :=
    div_nonneg hlog_nn hnatToReal_n0_pos.le
  unfold Op.cost sts
  by_cases hbdd : BddAbove {a : ℝ | EmbedStd.up a ≤ T.logHouse / hnatToReal D0.n}
  · exact le_csSup hbdd hdiv_nn
  · rw [Real.sSup_of_not_bddAbove hbdd]

private lemma approx_exp_n0 (a : ℝ) :
    ∃ y : HReal, HasSt (y / hnatToReal n0) a ∧ ∀ q : ℚ, ∃ z : HInt, hintToReal z = (q : ℚ) • y := by
  let fz : Sample → ℤ := fun s => ⌊a * ((s.idx.factorial ^ 2 : ℕ) : ℝ)⌋
  let fk : Sample → ℕ := fun s => s.idx.factorial
  let y : HReal := germ ShelfModel.Stage.first (fun s => (fz s : ℝ) * (fk s : ℝ))
  have hy_val : hyVal y = (↑(fun w : World => (⌊a * ((w.idx.factorial ^ 2 : ℕ) : ℝ)⌋ : ℝ) * (w.idx.factorial : ℝ)) : Germ full ℝ) :=
    hyVal_germ_fun ShelfModel.Stage.first _
  refine ⟨y, ?_, ?_⟩
  · constructor
    · intro c hc
      change hyVal (std c) ≤ hyVal (hyLift2 (· / ·) y (hnatToReal n0))
      rw [hyVal_std_fun, hyVal_lift2, hy_val, hyVal_n0_real, Germ.map₂_coe, Germ.coe_le]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (a - c))
      filter_upwards [idx_eventually_ge (N + 1)] with w hw
      have hfpos : (0 : ℝ) < (w.idx.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos w.idx
      have hf2pos : (0 : ℝ) < ((w.idx.factorial ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast pow_pos (Nat.factorial_pos w.idx) 2
      have hgeN : (N : ℝ) < (w.idx.factorial : ℝ) := by
        have h1 : N < w.idx := by omega
        have h2 : w.idx ≤ w.idx.factorial := Nat.self_le_factorial w.idx
        exact_mod_cast lt_of_lt_of_le h1 h2
      have hinv : 1 / (w.idx.factorial : ℝ) < a - c := by
        have h1 : 1 / (a - c) < (w.idx.factorial : ℝ) := hN.trans hgeN
        exact (div_lt_iff₀ hfpos).mpr ((div_lt_iff₀ (sub_pos.mpr hc)).mp h1 |>.trans_eq (mul_comm _ _))
      have hfl := Int.sub_one_lt_floor (a * ((w.idx.factorial ^ 2 : ℕ) : ℝ))
      have hdiv : (⌊a * ((w.idx.factorial ^ 2 : ℕ) : ℝ)⌋ : ℝ) * (w.idx.factorial : ℝ) /
          ((w.idx.factorial ^ 3 : ℕ) : ℝ) =
          (⌊a * ((w.idx.factorial ^ 2 : ℕ) : ℝ)⌋ : ℝ) / ((w.idx.factorial ^ 2 : ℕ) : ℝ) := by
        push_cast
        field_simp
      rw [hdiv, le_div_iff₀ hf2pos]
      have h1le : (1 : ℝ) ≤ (w.idx.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos w.idx
      have hmul : 1 < (a - c) * (w.idx.factorial : ℝ) := (div_lt_iff₀ hfpos).mp hinv
      have hmul2 : 1 < (a - c) * ((w.idx.factorial ^ 2 : ℕ) : ℝ) := by
        push_cast
        have : (w.idx.factorial : ℝ) ≤ (w.idx.factorial : ℝ) ^ 2 := by nlinarith
        nlinarith [sub_pos.mpr hc]
      linarith
    · intro c hc
      change hyVal (hyLift2 (· / ·) y (hnatToReal n0)) ≤ hyVal (std c)
      rw [hyVal_std_fun, hyVal_lift2, hy_val, hyVal_n0_real, Germ.map₂_coe, Germ.coe_le]
      exact Eventually.of_forall fun w => by
        dsimp only
        have hfpos : (0 : ℝ) < (w.idx.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos w.idx
        have hf2pos : (0 : ℝ) < ((w.idx.factorial ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast pow_pos (Nat.factorial_pos w.idx) 2
        have hdiv : (⌊a * ((w.idx.factorial ^ 2 : ℕ) : ℝ)⌋ : ℝ) * (w.idx.factorial : ℝ) /
            ((w.idx.factorial ^ 3 : ℕ) : ℝ) =
            (⌊a * ((w.idx.factorial ^ 2 : ℕ) : ℝ)⌋ : ℝ) / ((w.idx.factorial ^ 2 : ℕ) : ℝ) := by
          push_cast
          field_simp
        rw [hdiv, div_le_iff₀ hf2pos]
        have hfl := Int.floor_le (a * ((w.idx.factorial ^ 2 : ℕ) : ℝ))
        nlinarith
  · intro q
    let g : Sample → ℤ := fun s =>
      if q.den ≤ s.idx then
        fz s * ((s.idx.factorial / q.den : ℕ) : ℤ) * q.num
      else 0
    refine ⟨germ ShelfModel.Stage.first g, ?_⟩
    apply hyVal_injective
    change hyVal (hyLift1 (Int.cast : ℤ → ℝ) (germ ShelfModel.Stage.first g)) =
      hyVal (hyLift1 (fun x : ℝ => q • x) y)
    rw [hyVal_lift1, hyVal_lift1, hyVal_germ_fun, hy_val, Germ.map_coe, Germ.map_coe]
    refine Germ.coe_eq.mpr ?_
    filter_upwards [idx_eventually_ge q.den] with w hw
    change ((g (trim ShelfModel.Stage.first w) : ℤ) : ℝ) =
      q • ((⌊a * ((w.idx.factorial ^ 2 : ℕ) : ℝ)⌋ : ℝ) * (w.idx.factorial : ℝ))
    have hidx : (trim ShelfModel.Stage.first w).idx = w.idx := rfl
    simp only [g, hidx, ite_eq_left hw, fz]
    have hdvd : q.den ∣ w.idx.factorial := Nat.dvd_factorial q.den_pos hw
    have hmulR : ((w.idx.factorial / q.den : ℕ) : ℝ) * (q.den : ℝ) = (w.idx.factorial : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have hdiv : ((w.idx.factorial / q.den : ℕ) : ℝ) = (w.idx.factorial : ℝ) / (q.den : ℝ) := by
      rw [← hmulR, mul_div_cancel_right₀ _ hden_ne]
    rw [Rat.smul_def, Rat.cast_def, Int.cast_mul, Int.cast_mul, Int.cast_natCast, hdiv]
    ring

private lemma qExponent_n0_hasSt (p : Nat.Primes) :
    ∀ d : ℝ, HasSt (hintToReal (qExponent n0 p d) / hnatToReal n0) (d / Real.log p.val) := by
  have hex : ∃ f : ℝ →ₗ[ℚ] HReal, ∀ d : ℝ, HasSt (f d / hnatToReal n0) d ∧
      ∀ q : ℚ, ∃ z : HInt, hintToReal z = q • f d := by
    let b := Module.Free.chooseBasis ℚ ℝ
    choose y hy he using fun i => approx_exp_n0 (b i)
    let f := b.constr ℚ y
    refine ⟨f, fun d => ?_⟩
    have hd : d ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
    induction hd using Submodule.span_induction with
    | mem d h =>
      obtain ⟨i, rfl⟩ := h
      rw [show f (b i) = y i from b.constr_basis ..]
      exact ⟨hy i, he i⟩
    | zero =>
      rw [map_zero, zero_div]
      refine ⟨hasSt_std 0, fun q => ⟨std 0, ?_⟩⟩
      rw [smul_zero]
      apply hyVal_injective
      change hyVal (hintToReal (std 0)) = hyVal (std (0 : ℝ))
      rw [hintToReal, hyVal_lift1, hyVal_std_fun, hyVal_std_fun, Germ.map_coe]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => by simp)
    | add d e _ _ hd' he' =>
      rw [map_add, add_div]
      refine ⟨hasSt_add hd'.1 he'.1, fun q => ?_⟩
      obtain ⟨x, hx⟩ := hd'.2 q
      obtain ⟨y', hy'⟩ := he'.2 q
      refine ⟨x + y', ?_⟩
      rw [smul_add, ← hx, ← hy']
      exact map_add hintToRealHom x y'
    | smul q d _ hd' =>
      rw [map_smul]
      refine ⟨?_, fun r => by rw [smul_smul]; exact hd'.2 (r * q)⟩
      rw [Rat.smul_def, Rat.smul_def, mul_div_assoc, mul_comm, mul_comm (q : ℝ)]
      have hcast : (q : HReal) = std (q : ℝ) := rfl
      rw [hcast]
      exact hasSt_mul_std hd'.1
  obtain ⟨f, hf⟩ := hex
  have hlift : ∀ d : ℝ, ∃ z : HInt, hintToReal z = f (d / Real.log p.val) := fun d => by
    obtain ⟨z, hz⟩ := (hf (d / Real.log p.val)).2 1
    rw [one_smul] at hz
    exact ⟨z, hz⟩
  choose z hz using hlift
  have hinj : Function.Injective hintToReal := by
    intro a b hab
    apply hyVal_injective
    have h1 : hyVal (hyLift1 (Int.cast : ℤ → ℝ) a) = hyVal (hyLift1 (Int.cast : ℤ → ℝ) b) :=
      congrArg hyVal hab
    rw [hyVal_lift1, hyVal_lift1] at h1
    induction ha : hyVal a using Germ.inductionOn with
    | _ fa =>
      induction hb : hyVal b using Germ.inductionOn with
      | _ fb =>
        rw [ha, hb, Germ.map_coe, Germ.map_coe] at h1
        exact Germ.coe_eq.mpr ((Germ.coe_eq.mp h1).mono fun w hw => Int.cast_injective hw)
  let g : ℝ →+ HInt :=
    { toFun := z
      map_zero' := hinj (by
        rw [hz, zero_div, map_zero]
        exact (map_zero hintToRealHom).symm)
      map_add' := fun x y => hinj (by
        rw [hz, add_div, map_add, ← hz, ← hz]
        exact (map_add hintToRealHom (z x) (z y)).symm) }
  exact Classical.epsilon_spec (p := fun g : ℝ →+ HInt =>
      ∀ d : ℝ, HasSt (hintToReal (g d) / hnatToReal n0) (d / Real.log p.val))
    ⟨g, fun d => by change HasSt (hintToReal (z d) / hnatToReal n0) _; rw [hz]; exact (hf _).1⟩

private lemma opCost_qpow (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    Op.cost D0.n (D0.pow p d) = d := by
  have hlogp : 0 < Real.log (p.val : ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hqst : HasSt (hintToReal (qExponent D0.n p d) * std (Real.log p.val) / hnatToReal D0.n) d := by
    have h1 := hasSt_mul_pos_std hlogp (qExponent_n0_hasSt p d)
    rw [div_mul_cancel₀ d hlogp.ne', div_mul_eq_mul_div] at h1
    exact h1
  obtain ⟨jk, fk, hfk⟩ := GermKit.g_surj ℤ (hyEquivG ℤ (qExponent D0.n p d))
  have hfk_val : hyVal (qExponent D0.n p d) = (↑(fun w : World => fk (trim jk w)) : Germ full ℤ) :=
    congrArg Subtype.val hfk.symm
  have hfk_nn : ∀ᶠ w in full, 0 ≤ fk (trim jk w) := by
    by_cases hd0 : d = 0
    · subst hd0
      have hz0 : qExponent D0.n p 0 = std 0 := map_zero (qExponent D0.n p)
      have heq : (↑(fun w : World => fk (trim jk w)) : Germ full ℤ) = (↑(fun _ : World => (0 : ℤ)) : Germ full ℤ) :=
        hfk_val.symm.trans ((congrArg hyVal hz0).trans (hyVal_std_fun (0 : ℤ)))
      exact (Germ.coe_eq.mp heq).mono fun w hw => by dsimp only at hw; rw [hw]
    · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      have hlt : (0 : HReal) < hintToReal (qExponent D0.n p d) / hnatToReal D0.n := by
        have hle := (qExponent_n0_hasSt p d).1 (d / (2 * Real.log p.val)) (by
          rw [div_lt_div_iff₀ (by positivity) hlogp]; nlinarith)
        have h0lt : (0 : HReal) < std (d / (2 * Real.log p.val)) := by
          refine lt_of_le_of_ne ((std_le_std_iff 0 _).mpr (by positivity)) ?_
          intro e
          have := (std_le_std_iff _ 0).mp e.ge
          have : 0 < d / (2 * Real.log p.val) := by positivity
          linarith
        exact lt_of_lt_of_le h0lt hle
      have hpos_int : (0 : HReal) ≤ hintToReal (qExponent D0.n p d) :=
        ((div_pos_iff_of_pos_right hnatToReal_n0_pos).mp hlt).le
      change hyVal (std (0 : ℝ)) ≤ hyVal (hyLift1 (Int.cast : ℤ → ℝ) (qExponent D0.n p d)) at hpos_int
      rw [hyVal_std_fun, hyVal_lift1, hfk_val, Germ.map_coe, Germ.coe_le] at hpos_int
      exact hpos_int.mono fun w hw => by
        change (0 : ℝ) ≤ (fk (trim jk w) : ℝ) at hw
        exact_mod_cast hw
  have hlogH : (D0.pow p d).logHouse = hintToReal (qExponent D0.n p d) * std (Real.log p.val) := by
    let A : D0.R := D0.pow p d
    let uA := opUnpack A
    let uDec := opIdxDecSeq D0.S
    let xq : Hy D0.K := qScalar D0.n p d
    let jx := (GermKit.g_surj D0.K (hyEquivG D0.K xq)).choose
    let vx := (GermKit.g_surj D0.K (hyEquivG D0.K xq)).choose_spec.choose
    let hvx : GermKit.g jx vx = hyEquivG D0.K xq := (GermKit.g_surj D0.K (hyEquivG D0.K xq)).choose_spec.choose_spec
    let pD := Reidx.grow (ShelfModel.Stage.le_joint_left uDec.1.stage jx)
    let px := Reidx.grow (ShelfModel.Stage.le_joint_right uDec.1.stage jx)
    let f : ∀ i, opSeq D0.S D0.K Gate ((uDec.1.comp pD) i) := fun i =>
      Matrix.diagonal fun _ => MonoidAlgebra.single (1 : Gate) (vx (px i))
    have hAdef : A = opPay (uDec.1.comp pD) f := by
      change opPay (uDec.1.comp pD) _ = opPay (uDec.1.comp pD) f
      congr 1
    have hepay : GermKit.pay uA.1.stage uA.2 = GermKit.pay (uDec.1.comp pD).stage f := by
      have h1 : GermKit.pay uA.1.stage uA.2 = (opFiberEquiv D0.S D0.K Gate A).1 :=
        (GermKit.exists_pay (opFiberEquiv D0.S D0.K Gate A).2).choose_spec.choose_spec
      refine h1.trans ?_
      rw [hAdef]
      exact congrArg Subtype.val ((opFiberEquiv D0.S D0.K Gate).apply_symm_apply
        ⟨GermKit.pay (uDec.1.comp pD).stage f,
          (GermKit.tok_pay (uDec.1.comp pD).stage f).trans (GermKit.g_reidx (uDec.1.comp pD) _)⟩)
    have hdyn : ∀ᶠ w in full,
        GermKit.D.mk _ (uA.2 (trim uA.1.stage w)) = GermKit.D.mk _ (f (trim (uDec.1.comp pD).stage w)) :=
      Germ.coe_eq.mp (congrArg Subtype.val hepay)
    have hS : ∀ᶠ w in full, repSeq D0.S (uA.1 (trim uA.1.stage w)) = PUnit.{1} := by
      filter_upwards [uA.1.eqv, repSeq_S0_eq] with w hw1 hw2
      change uA.1 (trim uA.1.stage w) = trim (repStage D0.S) w at hw1
      rw [hw1]
      exact hw2
    have hS2 : ∀ᶠ w in full, repSeq D0.S (uDec.1 (pD (trim (uDec.1.comp pD).stage w))) = PUnit.{1} := by
      filter_upwards [(uDec.1.comp pD).eqv, repSeq_S0_eq] with w hw1 hw2
      change uDec.1 (pD (trim (uDec.1.comp pD).stage w)) = trim (repStage D0.S) w at hw1
      rw [hw1]
      exact hw2
    have hvx_eq : ∀ᶠ w in full, vx (px (trim (uDec.1.comp pD).stage w)) = (p.val : D0.K) ^ (fk (trim jk w)) := by
      have hx1 : hyVal xq = (↑(fun w : World => vx (trim jx w)) : Germ full D0.K) := congrArg Subtype.val hvx.symm
      have hx2 : hyVal xq = Germ.map₂ (fun (a : D0.K) (b : ℤ) => a ^ b) (hyVal (std (p.val : D0.K))) (hyVal (qExponent D0.n p d)) :=
        hyVal_lift2 _ _ _
      rw [hyVal_std_fun, hfk_val, Germ.map₂_coe] at hx2
      have hx3 : ∀ᶠ w in full, vx (trim jx w) = (p.val : D0.K) ^ (fk (trim jk w)) :=
        Germ.coe_eq.mp (hx1.symm.trans hx2)
      filter_upwards [px.eqv, hx3] with w hpx hw
      change px (trim (uDec.1.comp pD).stage w) = trim jx w at hpx
      rw [hpx]
      exact hw
    apply hyVal_injective
    let fLH : Sample → ℝ := fun i =>
      sInf {c : ℝ | 0 ≤ c ∧ ∀ a b g (v : Arch D0.K), ‖v ((uA.2 i a b).coeff g)‖ ≤ Real.exp c}
    have hlhs : hyVal A.logHouse = (↑(fun w : World => fLH (trim uA.1.stage w)) : Germ full ℝ) :=
      hyVal_germ_fun uA.1.stage fLH
    have hrhs : hyVal (hintToReal (qExponent D0.n p d) * std (Real.log p.val)) =
        (↑(fun w : World => (fk (trim jk w) : ℝ) * Real.log (p.val : ℝ)) : Germ full ℝ) := by
      change hyVal (hyLift2 (· * ·) (hyLift1 Int.cast (qExponent D0.n p d)) (std (Real.log p.val))) = _
      rw [hyVal_lift2, hyVal_lift1, hyVal_std_fun, hfk_val, Germ.map_coe, Germ.map₂_coe]
      rfl
    rw [hlhs, hrhs]
    refine Germ.coe_eq.mpr ?_
    filter_upwards [hdyn, hS, hS2, hfk_nn, hvx_eq] with w hdw hSw hS2w hnnw hvxw
    dsimp only [fLH]
    let k0 : ℤ := fk (trim jk w)
    have hlog_eq : Real.exp ((k0 : ℝ) * Real.log (p.val : ℝ)) = (p.val : ℝ) ^ k0 := by
      have hppos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
      rw [← Real.log_zpow, Real.exp_log (zpow_pos hppos k0)]
    have hc0_nn : 0 ≤ (k0 : ℝ) * Real.log (p.val : ℝ) := mul_nonneg (by exact_mod_cast hnnw) hlogp.le
    have hmat_cast : ∀ {α β : Type} (M : Matrix α α (MonoidAlgebra D0.K Gate))
        (N : Matrix β β (MonoidAlgebra D0.K Gate)),
        α = PUnit.{1} → β = PUnit.{1} →
        GermKit.D.mk _ M = GermKit.D.mk _ N →
        ∀ (v0 : D0.K), (∀ a b g, (N a b).coeff g = if g = 1 then v0 else 0) →
        ∀ a b g, (M a b).coeff g = if g = 1 then v0 else 0 := by
      intro α β M N hα hβ heq v0 hN
      subst hα; subst hβ
      have hMN : M = N := GermKit.dyn_inj heq
      subst hMN
      exact hN
    have hf_entry : ∀ a b g,
        (f (trim (uDec.1.comp pD).stage w) a b).coeff g =
          if g = 1 then (p.val : D0.K) ^ k0 else 0 := by
      intro a b g
      have hab : a = b := by
        have hsub : Subsingleton (repSeq D0.S ((uDec.1.comp pD).run (trim (uDec.1.comp pD).stage w))) := by
          change Subsingleton (repSeq D0.S (uDec.1 (pD (trim (uDec.1.comp pD).stage w))))
          rw [hS2w]; infer_instance
        exact @Subsingleton.elim _ hsub a b
      subst hab
      change (Matrix.diagonal (fun _ => MonoidAlgebra.single (1 : Gate) (vx (px (trim (uDec.1.comp pD).stage w)))) a a).coeff g = _
      rw [Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single, hvxw, Finsupp.single_apply]
      by_cases hg : g = 1
      · subst hg
        rw [ite_eq_left rfl]
      · have hg' : (1 : Gate) ≠ g := Ne.symm hg
        rw [ite_eq_right hg', ite_eq_right hg]
    have hM_entry := hmat_cast (uA.2 (trim uA.1.stage w)) (f (trim (uDec.1.comp pD).stage w))
      hSw hS2w hdw ((p.val : D0.K) ^ k0) hf_entry
    have hset : {c : ℝ | 0 ≤ c ∧ ∀ a b g (v : Arch D0.K),
        ‖v ((uA.2 (trim uA.1.stage w) a b).coeff g)‖ ≤ Real.exp c} =
        Set.Ici ((k0 : ℝ) * Real.log (p.val : ℝ)) := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      constructor
      · rintro ⟨_, hle⟩
        have hne : Nonempty (repSeq D0.S (uA.1 (trim uA.1.stage w))) := by rw [hSw]; exact ⟨PUnit.unit⟩
        obtain ⟨a⟩ := hne
        let v0 : Arch D0.K := Rat.castHom ℂ
        have h1 := hle a a 1 v0
        have hv0 : v0 ((p.val : D0.K) ^ k0) = (p.val : ℂ) ^ k0 := by
          rw [map_zpow₀, map_natCast]
        rw [hM_entry a a 1, ite_eq_left rfl, hv0, norm_zpow, Complex.norm_natCast, ← hlog_eq] at h1
        exact Real.exp_le_exp.mp h1
      · intro hc
        refine ⟨hc0_nn.trans hc, fun a b g v => ?_⟩
        rw [hM_entry a b g]
        split_ifs with hg
        · have hv : v ((p.val : D0.K) ^ k0) = (p.val : ℂ) ^ k0 := by
            rw [map_zpow₀, map_natCast]
          rw [hv, norm_zpow, Complex.norm_natCast, ← hlog_eq]
          exact Real.exp_le_exp.mpr hc
        · rw [map_zero, norm_zero]
          exact (Real.exp_pos c).le
    rw [hset, csInf_Ici]
  unfold Op.cost
  rw [hlogH]
  exact hasSt_sts hqst

end ScriptSetup

/-! ## Section 2: Finite-dimensional Q-vector-space Stage, trivial Tower, and Drop-Label WC -/

section StageAndWC

private structure QMark (α : Type 1) [AddCommGroup α] : Type 2 where
  mod : Module ℚ α
  fin : @Module.Finite ℚ α _ _ mod

private def ratStage (u : ℝ) (hu : 0 < u) : Stage where
  Mark α _ := QMark α
  adm {α _} X U := ∀ (q : ℚ) ⦃x : α⦄, x ∈ U → @HSMul.hSMul ℚ α α (@instHSMul _ _ X.mod.toSMul) q x ∈ U
  wt {α _} X U :=
    letI : Module ℚ α := X.mod
    if h : ∀ (q : ℚ) ⦃x : α⦄, x ∈ U → q • x ∈ U then
      (Module.finrank ℚ ({ U with smul_mem' := fun q _ hx => h q hx } : Submodule ℚ α) : ℝ) * u
    else 0
  wire {α β _ _} X Y :=
    letI : Module ℚ α := X.mod
    letI : Module ℚ β := Y.mod
    { carrier := { f : α →+ β | ∀ (q : ℚ) (x : α), f (q • x) = q • f x }
      zero_mem' := (fun _ _ => (smul_zero _).symm), add_mem' := fun {f g} hf hg q x => by
        change f (q • x) + g (q • x) = q • (f x + g x)
        rw [hf, hg, smul_add]
      neg_mem' := fun {f} hf q x => by
        change -(f (q • x)) = q • (-(f x))
        rw [hf, smul_neg] }
  mp {α β _ _} X Y :=
    letI : Module ℚ α := X.mod
    letI : Module ℚ β := Y.mod
    haveI : Module.Finite ℚ α := X.fin
    haveI : Module.Finite ℚ β := Y.fin
    QMark.mk inferInstance inferInstance
  mPi {ι _ α _} X :=
    letI (i : ι) : Module ℚ (α i) := (X i).mod
    haveI (i : ι) : Module.Finite ℚ (α i) := (X i).fin
    QMark.mk inferInstance inferInstance
  ms {α _} X U h :=
    letI : Module ℚ α := X.mod
    haveI : Module.Finite ℚ α := X.fin
    let W : Submodule ℚ α := { U with smul_mem' := fun q _ hx => h q hx }
    haveI : Module.Finite ℚ ↥W := inferInstance
    QMark.mk W.module this
  mq {α _} X U h :=
    letI : Module ℚ α := X.mod
    haveI : Module.Finite ℚ α := X.fin
    let W : Submodule ℚ α := { U with smul_mem' := fun q _ hx => h q hx }
    haveI : Module.Finite ℚ (α ⧸ W) := inferInstance
    QMark.mk (Submodule.Quotient.module W) this
  mt {α β _ _} X e :=
    letI : Module ℚ α := X.mod
    haveI : Module.Finite ℚ α := X.fin
    let m : Module ℚ β :=
      { smul := fun q b => e (q • e.symm b)
        one_smul := fun b => by change e ((1 : ℚ) • e.symm b) = b; rw [one_smul, e.apply_symm_apply]
        mul_smul := fun q r b => by
          change e ((q * r) • e.symm b) = e (q • e.symm (e (r • e.symm b)))
          rw [e.symm_apply_apply, mul_smul]
        smul_zero := fun q => by change e (q • e.symm 0) = 0; rw [map_zero, smul_zero, map_zero]
        smul_add := fun q b₁ b₂ => by
          change e (q • e.symm (b₁ + b₂)) = e (q • e.symm b₁) + e (q • e.symm b₂)
          rw [map_add, smul_add, map_add]
        zero_smul := (fun b => by change e ((0 : ℚ) • e.symm b) = 0; rw [zero_smul, map_zero]), add_smul := fun q r b => by
          change e ((q + r) • e.symm b) = e (q • e.symm b) + e (r • e.symm b)
          rw [add_smul, map_add] }
    let leq : α ≃ₗ[ℚ] β :=
      @LinearEquiv.mk ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _ α β _ _ X.mod m
        ⟨⟨e, e.map_add⟩, fun q a => by
          change e (q • a) = e (q • e.symm (e a))
          rw [e.symm_apply_apply]⟩
        e.symm e.left_inv e.right_inv
    QMark.mk m (@Module.Finite.equiv ℚ α β _ _ X.mod _ m X.fin leq)
  adm_bot {α _} X := fun q x hx => by
    let : Module ℚ α := X.mod
    change x = 0 at hx
    subst hx
    change q • (0 : α) = 0
    exact smul_zero q
  adm_top _ := fun _ _ _ => trivial
  adm_inf _ _ _ hU hV := fun q _ hx => ⟨hU q hx.1, hV q hx.2⟩
  adm_sup {α _} X {U V} hU hV := fun q x hx => by
    let : Module ℚ α := X.mod
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [smul_add]
    exact AddSubgroup.mem_sup.mpr ⟨q • a, hU q ha, q • b, hV q hb, rfl⟩
  wt_bot {α _} X := by
    let : Module ℚ α := X.mod
    have h0 : ∀ (q : ℚ) ⦃x : α⦄, x ∈ (⊥ : AddSubgroup α) → q • x ∈ (⊥ : AddSubgroup α) :=
      fun q x hx => by change x = 0 at hx; subst hx; exact smul_zero q
    rw [dite_eq_left h0]
    have hbot : ({ (⊥ : AddSubgroup α) with smul_mem' := fun q _ hx => h0 q hx } : Submodule ℚ α) = ⊥ := rfl
    rw [hbot, finrank_bot, Nat.cast_zero, zero_mul]
  wt_mono {α _} X {U V} hU hV hle := by
    let : Module ℚ α := X.mod
    have : Module.Finite ℚ α := X.fin
    rw [dite_eq_left hU, dite_eq_left hV]
    apply mul_le_mul_of_nonneg_right _ hu.le
    exact_mod_cast Submodule.finrank_mono (show ({ U with smul_mem' := fun q _ hx => hU q hx } : Submodule ℚ α) ≤
      { V with smul_mem' := fun q _ hx => hV q hx } from hle)
  wt_val {α _} X {U V} hU hV := by
    let : Module ℚ α := X.mod
    have : Module.Finite ℚ α := X.fin
    have hinf : ∀ (q : ℚ) ⦃x : α⦄, x ∈ U ⊓ V → q • x ∈ U ⊓ V := fun q _ hx => ⟨hU q hx.1, hV q hx.2⟩
    have hsup : ∀ (q : ℚ) ⦃x : α⦄, x ∈ U ⊔ V → q • x ∈ U ⊔ V := fun q x hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      rw [smul_add]
      exact AddSubgroup.mem_sup.mpr ⟨q • a, hU q ha, q • b, hV q hb, rfl⟩
    rw [dite_eq_left hinf, dite_eq_left hsup, dite_eq_left hU, dite_eq_left hV]
    let WU : Submodule ℚ α := { U with smul_mem' := fun q _ hx => hU q hx }
    let WV : Submodule ℚ α := { V with smul_mem' := fun q _ hx => hV q hx }
    have h1 : ({ U ⊓ V with smul_mem' := fun q _ hx => hinf q hx } : Submodule ℚ α) = WU ⊓ WV := rfl
    have h2 : ({ U ⊔ V with smul_mem' := fun q _ hx => hsup q hx } : Submodule ℚ α) = WU ⊔ WV := by
      ext x
      change x ∈ U ⊔ V ↔ x ∈ WU ⊔ WV
      rw [AddSubgroup.mem_sup, Submodule.mem_sup]
      rfl
    rw [h1, h2, ← add_mul, ← add_mul]
    congr 1
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq WU WV
    have hdimR : (Module.finrank ℚ ↥(WU ⊔ WV) : ℝ) + (Module.finrank ℚ ↥(WU ⊓ WV) : ℝ) =
        (Module.finrank ℚ ↥WU : ℝ) + (Module.finrank ℚ ↥WV : ℝ) := by exact_mod_cast hdim
    linarith
  adm_map {α β _ _} {X Y f U} hf hU := fun q y hy => by
    let : Module ℚ α := X.mod
    let : Module ℚ β := Y.mod
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨q • x, hU q hx, hf q x⟩
  adm_comap {α β _ _} {X Y f V} hf hV := fun q x hx => by
    let : Module ℚ α := X.mod
    let : Module ℚ β := Y.mod
    show f (q • x) ∈ V
    rw [hf q x]
    exact hV q hx
  wt_map {α β _ _} {X Y f U} hf hU := by
    let : Module ℚ α := X.mod
    let : Module ℚ β := Y.mod
    have : Module.Finite ℚ α := X.fin
    have : Module.Finite ℚ β := Y.fin
    let fl : α →ₗ[ℚ] β := { f with map_smul' := hf }
    let WU : Submodule ℚ α := { U with smul_mem' := fun q _ hx => hU q hx }
    have hmap : ∀ (q : ℚ) ⦃y : β⦄, y ∈ U.map f → q • y ∈ U.map f := fun q _ ⟨x, hx, he⟩ =>
      ⟨q • x, hU q hx, he ▸ hf q x⟩
    have hker : ∀ (q : ℚ) ⦃x : α⦄, x ∈ U ⊓ f.ker → q • x ∈ U ⊓ f.ker := fun q x hx =>
      ⟨hU q hx.1, by show f (q • x) = 0; rw [hf q x, hx.2, smul_zero]⟩
    rw [dite_eq_left hmap, dite_eq_left hker, dite_eq_left hU, ← add_mul]
    congr 1
    let g : WU →ₗ[ℚ] β := fl.domRestrict WU
    have hrg : ({ U.map f with smul_mem' := fun q _ hy => hmap q hy } : Submodule ℚ β) = LinearMap.range g := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    have heqKer : Module.finrank ℚ ↥({ U ⊓ f.ker with smul_mem' := fun q _ hx => hker q hx } : Submodule ℚ α) =
        Module.finrank ℚ ↥(LinearMap.ker g) := by
      let e : ↥(LinearMap.ker g) ≃ₗ[ℚ]
          ↥({ U ⊓ f.ker with smul_mem' := fun q _ hx => hker q hx } : Submodule ℚ α) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq.symm
    rw [hrg, heqKer]
    exact_mod_cast LinearMap.finrank_range_add_finrank_ker g
  wid _ := fun _ _ => rfl
  wcomp {α β γ _ _ _ X Y Z f g} hf hg := fun q x => by
    let : Module ℚ α := X.mod
    let : Module ℚ β := Y.mod
    let : Module ℚ γ := Z.mod
    change f (g (q • x)) = q • f (g x)
    rw [hg q x, hf q (g x)]
  wpair hf hg := fun q x => Prod.ext (hf q x) (hg q x)
  wfst _ _ := fun _ _ => rfl
  wsnd _ _ := fun _ _ => rfl
  weval _ _ := fun _ _ => rfl
  wincl _ _ _ := fun _ _ => rfl
  wproj _ _ _ := fun _ _ => rfl
  wtrans X e := fun q a => by
    let : Module ℚ _ := X.mod
    change e (q • a) = e (q • e.symm (e a))
    rw [e.symm_apply_apply]

private lemma ratStage_wt {u : ℝ} {hu : 0 < u} {X : (ratStage u hu).Obj} (U : X.Cut) :
    let : Module ℚ X.α := X.mark.mod
    len U = (Module.finrank ℚ ({ U.sg with smul_mem' := fun q _ hx => U.adm q hx } : Submodule ℚ X.α) : ℝ) * u := by
  let : Module ℚ X.α := X.mark.mod
  change (ratStage u hu).wt X.mark U.sg = _
  dsimp only [ratStage]
  exact dite_eq_left U.adm

private lemma ratStage_strict (u : ℝ) (hu : 0 < u) : (ratStage u hu).Strict := by
  refine ⟨fun X => ⟨fun U V hlt => ?_⟩⟩
  let : Module ℚ X.α := X.mark.mod
  have : Module.Finite ℚ X.α := X.mark.fin
  rw [ratStage_wt U, ratStage_wt V]
  apply mul_lt_mul_of_pos_right _ hu
  let WU : Submodule ℚ X.α := { U.sg with smul_mem' := fun q _ hx => U.adm q hx }
  let WV : Submodule ℚ X.α := { V.sg with smul_mem' := fun q _ hx => V.adm q hx }
  have hltW : WU < WV := lt_of_le_of_ne hlt.le (fun e => hlt.ne (Stage.Obj.Cut.sg_injective (congrArg Submodule.toAddSubgroup e)))
  exact_mod_cast Submodule.finrank_lt_finrank_of_lt hltW

private lemma ratStage_full (u : ℝ) (hu : 0 < u) : (ratStage u hu).Full where
  cuts := (ratStage_strict u hu).cuts
  complete X := by
    let : Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strict X.Cut := (ratStage_strict u hu).cuts X
    let : MetricSpace X.Cut := rankMetric X.Cut
    let : Module ℚ X.α := X.mark.mod
    have : Module.Finite ℚ X.α := X.mark.fin
    have hsep : ∀ U V : X.Cut, U ≠ V → u ≤ dist U V := by
      intro U V hne
      have hne_inf : U ⊓ V < U ∨ U ⊓ V < V := by
        by_contra h
        push Not at h
        have h1 : U ⊓ V = U := eq_of_le_of_not_lt inf_le_left h.1
        have h2 : U ⊓ V = V := eq_of_le_of_not_lt inf_le_right h.2
        exact hne (h1.symm.trans h2)
      have hgap : ∀ A B : X.Cut, A < B → u ≤ len B - len A := by
        intro A B hab
        rw [ratStage_wt B, ratStage_wt A, ← sub_mul]
        let WA : Submodule ℚ X.α := { A.sg with smul_mem' := fun q _ hx => A.adm q hx }
        let WB : Submodule ℚ X.α := { B.sg with smul_mem' := fun q _ hx => B.adm q hx }
        have hltW : WA < WB := lt_of_le_of_ne hab.le (fun e => hab.ne (Stage.Obj.Cut.sg_injective (congrArg Submodule.toAddSubgroup e)))
        have h1 : Module.finrank ℚ WA + 1 ≤ Module.finrank ℚ WB := Submodule.finrank_lt_finrank_of_lt hltW
        have h1R : (1 : ℝ) ≤ (Module.finrank ℚ WB : ℝ) - (Module.finrank ℚ WA : ℝ) := by
          have : (Module.finrank ℚ WA : ℝ) + 1 ≤ (Module.finrank ℚ WB : ℝ) := by exact_mod_cast h1
          linarith
        nlinarith
      have hnn1 : 0 ≤ len U - len (U ⊓ V) := sub_nonneg.mpr (len_mono inf_le_left)
      have hnn2 : 0 ≤ len V - len (V ⊓ U) := sub_nonneg.mpr (len_mono inf_le_left)
      change u ≤ (len U - len (U ⊓ V)) + (len V - len (V ⊓ U))
      rcases hne_inf with h1 | h2
      · linarith [hgap _ _ h1]
      · rw [inf_comm V U]
        linarith [hgap _ _ h2]
    refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf u hu
    refine ⟨f N, Metric.tendsto_atTop.mpr fun ε hε => ⟨N, fun n hn => ?_⟩⟩
    have heq : f n = f N := by
      by_contra hne
      linarith [hsep (f n) (f N) hne, hN n hn N le_rfl]
    rw [heq, dist_self]
    exact hε

private lemma ratStage_bounded (u : ℝ) (hu : 0 < u) : (ratStage u hu).Bounded :=
  ⟨fun _ _ _ => ⟨⊤, fun _ => le_top⟩⟩

private def ratHom {u : ℝ} {hu : 0 < u} {X Y : (ratStage u hu).Obj}
    (f : X →+ Y) (hf : ∀ (q : ℚ) (x : X),
      f (@HSMul.hSMul ℚ X.α X.α (@instHSMul _ _ X.mark.mod.toSMul) q x) =
      @HSMul.hSMul ℚ Y.α Y.α (@instHSMul _ _ Y.mark.mod.toSMul) q (f x)) :
    Stage.Obj.Hom X Y := by
  let C := ratStage u hu
  refine ⟨f, ⟨f, fun _ => rfl, ?_⟩⟩
  have hw : (f.comp (AddMonoidHom.fst X Y) - AddMonoidHom.snd X Y) ∈ C.wire (Stage.Obj.prod X Y).mark Y.mark :=
    (C.wire _ _).sub_mem (C.wcomp hf (C.wfst _ _)) (C.wsnd _ _)
  refine ⟨⟨_, C.adm_comap hw (C.adm_bot Y.mark)⟩, fun p => ?_⟩
  show f p.1 - p.2 = 0 ↔ p.2 = f p.1
  rw [sub_eq_zero, eq_comm]

private lemma hom_ext {C : Stage} {X Y : C.Obj} {f g : Stage.Obj.Hom X Y}
    (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g
  congr 1
  exact AddMonoidHom.ext h

private def unitObj (u : ℝ) (hu : 0 < u) : (ratStage u hu).Obj where
  α := PUnit.{2}
  group := inferInstance
  mark := @QMark.mk PUnit.{2} _ inferInstance inferInstance

private def unitTower (u : ℝ) (hu : 0 < u) :
    Tower ((ratStage u hu).trivialMotion 1 one_pos) where
  α := PUnit.{2}
  group := inferInstance
  suf _ := ⊤
  run _ := 0
  anti _ _ _ := le_rfl
  cover _ := ⟨0, trivial⟩
  sep _ _ := rfl
  complete _ _ := ⟨PUnit.unit, fun _ => trivial⟩
  run_zero _ := rfl
  run_add _ _ _ := rfl
  run_mem _ {_ _} _ := trivial
  bar _ _ := unitObj u hu
  see _ _ := 0
  surj _ _ _ := ⟨⟨PUnit.unit, trivial⟩, rfl⟩
  see_eq_zero _ := ⟨fun _ => trivial, fun _ => rfl⟩
  trim_ex _ _ := ⟨Stage.Obj.Hom.zero _ _, fun _ => rfl⟩
  slide_ex _ _ _ := ⟨fun _ => PUnit.unit, (Stage.Obj.Hom.zero _ _).isHom, fun _ => rfl⟩

private def unitLat (u : ℝ) (hu : 0 < u) : (unitTower u hu).Lat where
  sg := ⊤
  adm _ _ _ := ⟨⊤, fun _ => ⟨fun _ => ⟨⟨PUnit.unit, trivial⟩, trivial, rfl⟩, fun _ => trivial⟩⟩
  lower := ⟨0, le_rfl⟩
  upper := ⟨0, le_rfl⟩
  rolls _ _ _ := trivial

private def unitSub (u : ℝ) (hu : 0 < u) : (unitTower u hu).Sub where
  sg := ⊥
  adm _ _ _ := ⟨⊥, fun _ => ⟨fun _ => ⟨0, rfl, rfl⟩, fun _ => rfl⟩⟩
  closed _ _ := rfl
  rolls _ _ _ := rfl

private lemma unitSub_idx (u : ℝ) (hu : 0 < u) (L K : (unitTower u hu).Lat) :
    (unitSub u hu).idx L K = 0 := by
  dsimp only [Tower.Sub.idx]
  split
  · rename_i hab
    have hsub : ∀ (a b : ℝ) (A B : ((unitTower u hu).bar a b).Cut), A = B := fun a b A B =>
      Stage.Obj.Cut.sg_injective (SetLike.ext fun x => by
        cases x
        exact ⟨fun _ => B.sg.zero_mem, fun _ => A.sg.zero_mem⟩)
    rw [hsub _ _ (((unitSub u hu).adm _ _ hab).choose ⊓ (K.adm _ _ hab).choose)
      (((unitSub u hu).adm _ _ hab).choose ⊓ (L.adm _ _ hab).choose), sub_self, zero_div]
  · rfl

private def unitSafeHom (u : ℝ) (hu : 0 < u) :
    Tower.SafeHom (unitTower u hu) (unitTower u hu) where
  toAdd := 0
  shift := ⟨0, fun _ _ _ => trivial⟩
  rolls _ _ := rfl
  shiftVal := 0
  shift_spec _ _ _ := trivial
  barMap _ _ := Stage.Obj.Hom.zero _ _
  barMap_see _ _ _ := rfl

private structure DropLabel (u : ℝ) (hu : 0 < u)
    (F : WC.Contour (ratStage u hu) (fun _ : FinPlace D0.K => (ratStage u hu).trivialMotion 1 one_pos)) : Type 2 where
  cut : F.obj.Cut
  amount : ℝ
  nonpos : amount ≤ 0
  zeroIdx : ∀ v U L K, (F.red v U).idx L K = 0

private def dropVal {C : Stage} {X : C.Obj} (cut : X.Cut) (r : ℝ) (U : X.Cut) : WithBot ℝ :=
  if U ≤ cut then (0 : WithBot ℝ) else (r : WithBot ℝ)

private lemma dropVal_super {C : Stage} {X : C.Obj} (c : X.Cut) {r : ℝ} (hr : r ≤ 0) (U V : X.Cut) :
    dropVal c r U + dropVal c r V ≤ dropVal c r (U ⊓ V) + dropVal c r (U ⊔ V) := by
  have hle : ∀ W : X.Cut, (r : WithBot ℝ) ≤ dropVal c r W := fun W => by
    unfold dropVal
    split_ifs
    · exact WithBot.coe_le_coe.mpr hr
    · exact le_rfl
  by_cases hU : U ≤ c
  · by_cases hV : V ≤ c
    · have hinf : U ⊓ V ≤ c := inf_le_left.trans hU
      have hsup : U ⊔ V ≤ c := sup_le hU hV
      simp only [dropVal, ite_eq_left hU, ite_eq_left hV, ite_eq_left hinf, ite_eq_left hsup, le_refl]
    · have hinf : U ⊓ V ≤ c := inf_le_left.trans hU
      have hsup : ¬ (U ⊔ V ≤ c) := fun h => hV (le_sup_right.trans h)
      simp only [dropVal, ite_eq_left hU, ite_eq_right hV, ite_eq_left hinf, ite_eq_right hsup, le_refl]
  · by_cases hV : V ≤ c
    · have hinf : U ⊓ V ≤ c := inf_le_right.trans hV
      have hsup : ¬ (U ⊔ V ≤ c) := fun h => hU (le_sup_left.trans h)
      simp only [dropVal, ite_eq_right hU, ite_eq_left hV, ite_eq_left hinf, ite_eq_right hsup]
      rw [add_comm]
    · have hsup : ¬ (U ⊔ V ≤ c) := fun h => hU (le_sup_left.trans h)
      have h1 : dropVal c r U = (r : WithBot ℝ) := by unfold dropVal; exact ite_eq_right hU
      have h2 : dropVal c r V = (r : WithBot ℝ) := by unfold dropVal; exact ite_eq_right hV
      have h3 : dropVal c r (U ⊔ V) = (r : WithBot ℝ) := by unfold dropVal; exact ite_eq_right hsup
      rw [h1, h2, h3]
      exact add_le_add (hle (U ⊓ V)) le_rfl

private def dropData (u : ℝ) (hu : 0 < u) : WC.Data D0.wt where
  pos _ := by
    unfold Script.wt Script.g
    have hpos : (0 : ℝ) < (Module.finrank ℚ D0.K : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := D0.K)
    exact inv_pos.mpr hpos
  C := ratStage u hu
  H _ := ratStage u hu
  motion _ := (ratStage u hu).trivialMotion 1 one_pos
  unit _ := rfl
  cFull := ratStage_full u hu
  cBounded := ratStage_bounded u hu
  hFull _ := ratStage_full u hu
  hBounded _ := ratStage_bounded u hu
  Label := DropLabel u hu
  d l U := dropVal l.cut l.amount U

private lemma dropData_deg (u : ℝ) (hu : 0 < u) (B : WC.Bundle (dropData u hu)) (U : B.obj.Cut) :
    B.deg U = dropVal B.coat.label.cut B.coat.label.amount U := by
  have hz : ∀ v, (B.red v U).idx (B.base v) (B.coat.origin v) = 0 :=
    fun v => B.coat.label.zeroIdx v U _ _
  unfold WC.Bundle.deg
  simp only [hz, mul_zero, finsum_zero, WithBot.coe_zero, add_zero]
  rfl

private lemma dropData_good (u : ℝ) (hu : 0 < u) (B : WC.Bundle (dropData u hu)) (U : B.obj.Cut) :
    B.Good U := by
  unfold WC.Bundle.Good
  rw [dropData_deg]
  unfold dropVal
  split_ifs
  · change (↑(0 : ℝ) : WithBot ℝ) ≠ ⊥; exact WithBot.coe_ne_bot
  · exact WithBot.coe_ne_bot

private lemma dropData_sound (u : ℝ) (hu : 0 < u) : WC.Sound (dropData u hu) where
  deg_bot B := by
    rw [dropData_deg]
    unfold dropVal
    exact ite_eq_left bot_le
  deg_top_ne B := dropData_good u hu B ⊤
  val B := by
    intro U V _ _
    rw [ge_iff_le, dropData_deg, dropData_deg, dropData_deg, dropData_deg]
    exact dropVal_super B.coat.label.cut B.coat.label.nonpos U V

private def dropBundle (u : ℝ) (hu : 0 < u) (X : (ratStage u hu).Obj)
    (cut : X.Cut) (r : ℝ) (hr : r ≤ 0) : WC.Bundle (dropData u hu) where
  obj := X
  loc _ := unitTower u hu
  red _ _ := unitSub u hu
  red_mono _ _ _ _ := show (unitSub u hu).sg ≤ (unitSub u hu).sg from le_rfl
  base _ := unitLat u hu
  coat :=
    { origin := fun _ => unitLat u hu
      near := Eventually.of_forall fun _ => rfl
      label := ⟨cut, r, hr, fun _ _ L K => unitSub_idx u hu L K⟩ }

private lemma dropBundle_deg (u : ℝ) (hu : 0 < u) (X : (ratStage u hu).Obj)
    (cut : X.Cut) (r : ℝ) (hr : r ≤ 0) (U : X.Cut) :
    (dropBundle u hu X cut r hr).deg U = dropVal cut r U :=
  dropData_deg u hu (dropBundle u hu X cut r hr) U

end StageAndWC

/-! ## Section 3: Vandermonde Cabinet Family A n -/

section VandermondeCabinet

private def menuM : Menu where
  carrier := Set.range Stamp.long
  reserved k := ⟨k, rfl⟩

private def slotIdx (s : menuM.carrier) : ℕ := s.property.choose

private lemma slotIdx_spec (s : menuM.carrier) : Stamp.long (slotIdx s) = s.val :=
  s.property.choose_spec

private lemma stamp_long_width (k : ℕ) : (Stamp.long k).width = (k : ℝ) + 1 := by
  unfold Stamp.width Stamp.long Band.ell
  norm_num

private lemma slot_width (s : menuM.carrier) : s.val.width = (slotIdx s : ℝ) + 1 := by
  rw [← slotIdx_spec s, stamp_long_width]

private lemma slotIdx_le_of_thin {s t : menuM.carrier} (h : t.val.Thin s.val) :
    slotIdx t ≤ slotIdx s := by
  have ht := h.2
  rw [← slotIdx_spec s, ← slotIdx_spec t] at ht
  change (slotIdx t : ℝ) + 1 ≤ (slotIdx s : ℝ) + 1 at ht
  have : (slotIdx t : ℝ) ≤ (slotIdx s : ℝ) := by linarith
  exact_mod_cast this

private lemma slotIdx_long (k : ℕ) :
    slotIdx ⟨Stamp.long k, menuM.reserved k⟩ = k := by
  have h := slotIdx_spec ⟨Stamp.long k, menuM.reserved k⟩
  have ht := congrArg Stamp.t h
  change (slotIdx ⟨Stamp.long k, menuM.reserved k⟩ : ℝ) + 1 = (k : ℝ) + 1 at ht
  have : (slotIdx ⟨Stamp.long k, menuM.reserved k⟩ : ℝ) = (k : ℝ) := by linarith
  exact_mod_cast this

private def vecObj (u : ℝ) (hu : 0 < u) (d : ℕ) : (ratStage u hu).Obj where
  α := ULift.{1} (Fin d → ℚ)
  group := inferInstance
  mark := @QMark.mk (ULift.{1} (Fin d → ℚ)) _ inferInstance inferInstance

private lemma vecExt {u : ℝ} {hu : 0 < u} {d : ℕ} {a b : (vecObj u hu d).α}
    (h : ∀ j : Fin d, a.down j = b.down j) : a = b :=
  ULift.ext (funext h)

private lemma vecObj_cut_len {u : ℝ} {hu : 0 < u} {N : ℕ} (U : (vecObj u hu N).Cut) :
    len U = (Module.finrank ℚ ({ U.sg with smul_mem' := fun q _ hx => U.adm q hx } :
      Submodule ℚ (ULift.{1} (Fin N → ℚ))) : ℝ) * u := by
  change (ratStage u hu).wt (vecObj u hu N).mark U.sg = _
  dsimp only [ratStage, vecObj]
  exact dite_eq_left U.adm

private lemma vecObj_vol (u : ℝ) (hu : 0 < u) (d : ℕ) :
    (vecObj u hu d).vol = (d : ℝ) * u := by
  unfold Stage.Obj.vol
  rw [vecObj_cut_len (⊤ : (vecObj u hu d).Cut)]
  congr 1
  have htop : ({ (⊤ : (vecObj u hu d).Cut).sg with smul_mem' := fun q _ hx => (⊤ : (vecObj u hu d).Cut).adm q hx } :
      Submodule ℚ (ULift.{1} (Fin d → ℚ))) = ⊤ := rfl
  rw [htop, finrank_top]
  have hf : Module.finrank ℚ (ULift.{1} (Fin d → ℚ)) = d := by
    rw [ULift.moduleEquiv.finrank_eq, Module.finrank_fin_fun]
  exact_mod_cast hf

private def dimV (m : ℕ) (w : ℝ) : ℕ := ⌊(m : ℝ) * max w 0⌋₊
private def dimSlot (m : ℕ) (k : ℕ) : ℕ := (k + 1) * m

private lemma dimSlot_pos (m k : ℕ) (hm : 0 < m) : 0 < dimSlot m k :=
  Nat.mul_pos (Nat.succ_pos k) hm

private def evFun {d N : ℕ} (a : ULift.{1} (Fin d → ℚ)) : ULift.{1} (Fin N → ℚ) :=
  ULift.up fun j => ∑ r : Fin d, a.down r * ((j.val : ℚ) + 1) ^ r.val

private def evHom (u : ℝ) (hu : 0 < u) (d N : ℕ) :
    Stage.Obj.Hom (vecObj u hu d) (vecObj u hu N) :=
  ratHom
    { toFun := evFun
      map_zero' := vecExt fun j => by
        change (∑ r : Fin d, (0 : ℚ) * ((j.val : ℚ) + 1) ^ r.val) = 0
        simp
      map_add' := fun a b => vecExt fun j => by
        change (∑ r : Fin d, (a.down r + b.down r) * ((j.val : ℚ) + 1) ^ r.val) =
          (∑ r : Fin d, a.down r * ((j.val : ℚ) + 1) ^ r.val) +
          (∑ r : Fin d, b.down r * ((j.val : ℚ) + 1) ^ r.val)
        simp only [add_mul, Finset.sum_add_distrib] }
    (fun q a => vecExt fun j => by
      change (∑ r : Fin d, (q * a.down r) * ((j.val : ℚ) + 1) ^ r.val) =
        q * ∑ r : Fin d, a.down r * ((j.val : ℚ) + 1) ^ r.val
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring)

private lemma evHom_injective (u : ℝ) (hu : 0 < u) {d N : ℕ} (hle : d ≤ N) :
    Function.Injective (evHom u hu d N) := by
  intro a b hab
  have hsub : evHom u hu d N (a - b) = 0 := by
    rw [map_sub, sub_eq_zero]; exact hab
  suffices h : a - b = 0 from sub_eq_zero.mp h
  let c : Fin d → ℚ := (a - b).down
  let P : Polynomial ℚ := ∑ r : Fin d, Polynomial.C (c r) * Polynomial.X ^ r.val
  have heval : ∀ j : Fin N, P.eval ((j.val : ℚ) + 1) = 0 := fun j => by
    have hj := congrArg (fun x : ULift.{1} (Fin N → ℚ) => x.down j) hsub
    change (∑ r : Fin d, c r * ((j.val : ℚ) + 1) ^ r.val) = 0 at hj
    have hsum : P.eval ((j.val : ℚ) + 1) =
        ∑ r : Fin d, (Polynomial.C (c r) * Polynomial.X ^ r.val).eval ((j.val : ℚ) + 1) := by
      simpa only [Polynomial.coe_evalRingHom] using
        map_sum (Polynomial.evalRingHom ((j.val : ℚ) + 1)) (fun r : Fin d => Polynomial.C (c r) * Polynomial.X ^ r.val) Finset.univ
    rw [hsum]
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hj
  have hP0 : P = 0 := by
    by_contra hne
    let pts : Finset ℚ := Finset.univ.image (fun j : Fin N => ((j.val : ℚ) + 1))
    have hcard : pts.card = N := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        have hnat : i.val = j.val := by
          have : (i.val : ℚ) = (j.val : ℚ) := by linarith
          exact_mod_cast this
        exact Fin.ext hnat
    have hsub_roots : pts ⊆ P.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact heval j
    have hdeg_le : N ≤ P.natDegree := by
      calc
        N = pts.card := hcard.symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le P.roots
        _ ≤ P.natDegree := Polynomial.card_roots' P
    have hdpos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      exact hne (by simp [P])
    have hdeg_le_d : P.natDegree ≤ d - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro r _
      calc
        (Polynomial.C (c r) * Polynomial.X ^ r.val).natDegree
            ≤ (Polynomial.C (c r)).natDegree + (Polynomial.X ^ r.val).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 0 + r.val := by simp
        _ ≤ d - 1 := by omega
    omega
  apply vecExt
  intro r
  change (a - b).down r = 0
  have hcoeff : (∑ s : Fin d, (Polynomial.C (c s) * Polynomial.X ^ s.val).coeff r.val) = 0 := by
    have h0 := congrArg (Polynomial.lcoeff ℚ r.val) hP0
    simpa only [P, map_sum, map_zero, Polynomial.lcoeff_apply] using h0
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
  have hcr : ∀ s : Fin d, (if r.val = s.val then c s else 0) = if s = r then c s else 0 := fun s => by
    by_cases h : s = r
    · subst h; simp
    · have hne : r.val ≠ s.val := fun e => h (Fin.ext e.symm)
      simp [h, hne]
  simpa [c, hcr] using hcoeff

private lemma evHom_surjective_self (u : ℝ) (hu : 0 < u) (N : ℕ) :
    Function.Surjective (evHom u hu N N) := by
  let fl : ULift.{1} (Fin N → ℚ) →ₗ[ℚ] ULift.{1} (Fin N → ℚ) :=
    { (evHom u hu N N).toAdd with
      map_smul' := fun q a => vecExt fun j => by
        change (∑ r : Fin N, (q * a.down r) * ((j.val : ℚ) + 1) ^ r.val) =
          q * ∑ r : Fin N, a.down r * ((j.val : ℚ) + 1) ^ r.val
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring }
  exact (LinearMap.injective_iff_surjective (f := fl)).mp (evHom_injective u hu le_rfl)

private def resHom (u : ℝ) (hu : 0 < u) (N1 N2 : ℕ) (h : N2 ≤ N1) :
    Stage.Obj.Hom (vecObj u hu N1) (vecObj u hu N2) :=
  ratHom
    { toFun := fun v => ULift.up fun j => v.down ⟨j.val, lt_of_lt_of_le j.isLt h⟩
      map_zero' := vecExt fun _ => rfl
      map_add' := fun _ _ => vecExt fun _ => rfl }
    (fun _ _ => vecExt fun _ => rfl)

private def opShift (m : ℕ) (T : D0.R) : ℕ := ⌊(m : ℝ) * Op.cost D0.n T⌋₊

private def diagHom (u : ℝ) (hu : 0 < u) (m N : ℕ) (T : D0.R) :
    Stage.Obj.Hom (vecObj u hu N) (vecObj u hu N) :=
  ratHom
    { toFun := fun v => ULift.up fun j => ((j.val : ℚ) + 1) ^ opShift m T * v.down j
      map_zero' := vecExt fun j => by
        change ((j.val : ℚ) + 1) ^ opShift m T * (0 : ℚ) = 0
        exact mul_zero _
      map_add' := fun a b => vecExt fun j => by
        change ((j.val : ℚ) + 1) ^ opShift m T * (a.down j + b.down j) =
          ((j.val : ℚ) + 1) ^ opShift m T * a.down j + ((j.val : ℚ) + 1) ^ opShift m T * b.down j
        exact mul_add _ _ _ }
    (fun q v => vecExt fun j => by
      change ((j.val : ℚ) + 1) ^ opShift m T * (q * v.down j) =
        q * (((j.val : ℚ) + 1) ^ opShift m T * v.down j)
      ring)

private def vertHom (u : ℝ) (hu : 0 < u) (m N : ℕ) (T : D0.R) :
    Stage.Obj.Hom (vecObj u hu N) (vecObj u hu N) :=
  if Op.rank T = 0 then Stage.Obj.Hom.zero _ _ else diagHom u hu m N T

private def sendHom (u : ℝ) (hu : 0 < u) (m : ℕ) (T : D0.R) (w w' : ℝ) :
    Stage.Obj.Hom (vecObj u hu (dimV m w)) (vecObj u hu (dimV m w')) :=
  if Op.rank T ≠ 0 ∧ dimV m w + opShift m T ≤ dimV m w' then
    ratHom
      { toFun := fun a => ULift.up fun r =>
          if hr : opShift m T ≤ r.val ∧ r.val - opShift m T < dimV m w then
            a.down ⟨r.val - opShift m T, hr.2⟩
          else 0
        map_zero' := vecExt fun r => by
          change (if hr : opShift m T ≤ r.val ∧ r.val - opShift m T < dimV m w then (0 : ℚ) else 0) = 0
          split_ifs <;> rfl
        map_add' := fun a b => vecExt fun r => by
          change (if hr : opShift m T ≤ r.val ∧ r.val - opShift m T < dimV m w then
              a.down ⟨r.val - opShift m T, hr.2⟩ + b.down ⟨r.val - opShift m T, hr.2⟩ else 0) =
            (if hr : opShift m T ≤ r.val ∧ r.val - opShift m T < dimV m w then
              a.down ⟨r.val - opShift m T, hr.2⟩ else 0) +
            (if hr : opShift m T ≤ r.val ∧ r.val - opShift m T < dimV m w then
              b.down ⟨r.val - opShift m T, hr.2⟩ else 0)
          split_ifs <;> simp }
      (fun q a => vecExt fun r => by
        change (if hr : opShift m T ≤ r.val ∧ r.val - opShift m T < dimV m w then
            q * a.down ⟨r.val - opShift m T, hr.2⟩ else 0) =
          q * (if hr : opShift m T ≤ r.val ∧ r.val - opShift m T < dimV m w then
            a.down ⟨r.val - opShift m T, hr.2⟩ else 0)
        split_ifs <;> simp)
  else Stage.Obj.Hom.zero _ _

private lemma ev_comp_send (u : ℝ) (hu : 0 < u) (m N : ℕ) (T : D0.R) {w w' : ℝ}
    (hw : w + Op.cost D0.n T ≤ w') :
    (evHom u hu (dimV m w') N).comp (sendHom u hu m T w w') =
      (vertHom u hu m N T).comp (evHom u hu (dimV m w) N) := by
  by_cases hr : Op.rank T = 0
  · apply hom_ext
    intro a
    have hnot : ¬ (Op.rank T ≠ 0 ∧ dimV m w + opShift m T ≤ dimV m w') := fun h => h.1 hr
    simp only [Stage.Obj.Hom.comp, sendHom, vertHom, ite_eq_right hnot, ite_eq_left hr,
      AddMonoidHom.comp_apply]
    exact map_zero (evHom u hu (dimV m w') N).toAdd
  · by_cases hw0 : w ≤ 0
    · apply hom_ext
      intro a
      have ha0 : a = 0 := vecExt fun r => by
        have hdim : dimV m w = 0 := by
          unfold dimV
          rw [max_eq_right hw0, mul_zero, Nat.floor_zero]
        exact (Fin.elim0 (hdim ▸ r))
      subst ha0
      simp only [Stage.Obj.Hom.comp, map_zero]
    · push Not at hw0
      have hc0 : 0 ≤ Op.cost D0.n T := opCost_nonneg T
      have hw'0 : 0 ≤ w' := by linarith
      have hdim_le : dimV m w + opShift m T ≤ dimV m w' := by
        unfold dimV opShift
        rw [max_eq_left hw0.le, max_eq_left hw'0]
        calc
          ⌊(m : ℝ) * w⌋₊ + ⌊(m : ℝ) * Op.cost D0.n T⌋₊
              ≤ ⌊(m : ℝ) * w + (m : ℝ) * Op.cost D0.n T⌋₊ :=
                Nat.le_floor (by
                  push_cast
                  exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)))
          _ = ⌊(m : ℝ) * (w + Op.cost D0.n T)⌋₊ := by rw [← mul_add]
          _ ≤ ⌊(m : ℝ) * w'⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg m))
      apply hom_ext
      intro a
      apply vecExt
      intro j
      have hcond_send : Op.rank T ≠ 0 ∧ dimV m w + opShift m T ≤ dimV m w' := ⟨hr, hdim_le⟩
      simp only [Stage.Obj.Hom.comp, sendHom, vertHom, ite_eq_left hcond_send, ite_eq_right hr,
        AddMonoidHom.comp_apply, evHom, diagHom, ratHom]
      change (∑ r : Fin (dimV m w'),
        (if hr' : opShift m T ≤ r.val ∧ r.val - opShift m T < dimV m w then
          a.down ⟨r.val - opShift m T, hr'.2⟩ else 0) * ((j.val : ℚ) + 1) ^ r.val) =
        ((j.val : ℚ) + 1) ^ opShift m T * ∑ k : Fin (dimV m w), a.down k * ((j.val : ℚ) + 1) ^ k.val
      rw [Finset.mul_sum]
      let fEmbed : Fin (dimV m w) → Fin (dimV m w') := fun k =>
        ⟨k.val + opShift m T, lt_of_lt_of_le (Nat.add_lt_add_right k.isLt _) hdim_le⟩
      have hinj : Function.Injective fEmbed := fun k1 k2 h => by
        have hval : k1.val + opShift m T = k2.val + opShift m T := congrArg Fin.val h
        exact Fin.ext (Nat.add_right_cancel hval)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fEmbed))]
      · rw [Finset.sum_image (fun x _ y _ h => hinj h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcond : opShift m T ≤ (fEmbed k).val ∧ (fEmbed k).val - opShift m T < dimV m w := by
          refine ⟨Nat.le_add_left _ _, ?_⟩
          change k.val + opShift m T - opShift m T < dimV m w
          rw [Nat.add_sub_cancel]
          exact k.isLt
        rw [dite_eq_left hcond]
        have hk : (⟨(fEmbed k).val - opShift m T, hcond.2⟩ : Fin (dimV m w)) = k :=
          Fin.ext (Nat.add_sub_cancel k.val (opShift m T))
        rw [hk, show (fEmbed k).val = k.val + opShift m T from rfl, pow_add]
        ring
      · intro r _ hrnot
        have hcond : ¬ (opShift m T ≤ r.val ∧ r.val - opShift m T < dimV m w) := by
          intro hc
          apply hrnot
          exact Finset.mem_image.mpr ⟨⟨r.val - opShift m T, hc.2⟩, Finset.mem_univ _,
            Fin.ext (by change r.val - opShift m T + opShift m T = r.val; exact Nat.sub_add_cancel hc.1)⟩
        rw [dite_eq_right hcond, zero_mul]

private lemma radix_disjoint (u : ℝ) (hu : 0 < u) (m : ℕ) (q : Nat.Primes) {d w w' : ℝ}
    (hd : 0 ≤ d) :
    (sendHom u hu m (D0.pow ⟨2, Nat.prime_two⟩ 0) d w').range ⊓
      (sendHom u hu m (D0.pow q d) w w').range = ⊥ := by
  apply le_antisymm _ bot_le
  rintro x ⟨⟨a, _, ha⟩, ⟨b, _, hb⟩⟩
  change x = 0
  apply vecExt
  intro r
  have hc0 : Op.cost D0.n (D0.pow ⟨2, Nat.prime_two⟩ 0) = 0 := opCost_qpow ⟨2, Nat.prime_two⟩ le_rfl
  have hcd : Op.cost D0.n (D0.pow q d) = d := opCost_qpow q hd
  have hsh0 : opShift m (D0.pow ⟨2, Nat.prime_two⟩ 0) = 0 := by
    unfold opShift; rw [hc0, mul_zero, Nat.floor_zero]
  have hshd : opShift m (D0.pow q d) = dimV m d := by
    unfold opShift dimV; rw [hcd, max_eq_left hd]
  by_cases hr1 : r.val < dimV m d
  · rw [← hb]
    unfold sendHom
    split_ifs with h2
    · change (if hr' : opShift m (D0.pow q d) ≤ r.val ∧ r.val - opShift m (D0.pow q d) < dimV m w then _ else 0) = 0
      have hnot : ¬ (opShift m (D0.pow q d) ≤ r.val ∧ r.val - opShift m (D0.pow q d) < dimV m w) := by
        omega
      exact dite_eq_right hnot
    · rfl
  · rw [← ha]
    unfold sendHom
    split_ifs with h1
    · change (if hr' : opShift m (D0.pow ⟨2, Nat.prime_two⟩ 0) ≤ r.val ∧ r.val - opShift m (D0.pow ⟨2, Nat.prime_two⟩ 0) < dimV m d then _ else 0) = 0
      have hnot : ¬ (opShift m (D0.pow ⟨2, Nat.prime_two⟩ 0) ≤ r.val ∧ r.val - opShift m (D0.pow ⟨2, Nat.prime_two⟩ 0) < dimV m d) := by
        omega
      exact dite_eq_right hnot
    · rfl

private def hypCut (u : ℝ) (hu : 0 < u) (N : ℕ) (hN : 0 < N) : (vecObj u hu N).Cut where
  sg :=
    { carrier := { v | v.down ⟨0, hN⟩ = 0 }
      zero_mem' := rfl, add_mem' := fun {a b} ha hb => by change a.down _ + b.down _ = 0; rw [ha, hb, add_zero]
      neg_mem' := fun {a} ha => by change -(a.down _) = 0; rw [ha, neg_zero] }
  adm := fun q {_} hv => by change q * _ = 0; rw [hv, mul_zero]

private lemma hypCut_len (u : ℝ) (hu : 0 < u) (N : ℕ) (hN : 0 < N) :
    len (hypCut u hu N hN) = ((N - 1 : ℕ) : ℝ) * u := by
  rw [vecObj_cut_len (hypCut u hu N hN)]
  congr 1
  let ev0 : ULift.{1} (Fin N → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => v.down ⟨0, hN⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : ({ (hypCut u hu N hN).sg with smul_mem' := fun q _ hx => (hypCut u hu N hN).adm q hx } :
      Submodule ℚ (ULift.{1} (Fin N → ℚ))) = LinearMap.ker ev0 := rfl
  have hsurj : Function.Surjective ev0 := fun q => ⟨ULift.up (fun _ => q), rfl⟩
  have hrg : LinearMap.range ev0 = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker ev0
  rw [hrg, finrank_top, Module.finrank_self, ULift.moduleEquiv.finrank_eq, Module.finrank_fin_fun] at hrn
  rw [hker]
  have hdim : Module.finrank ℚ ↥(LinearMap.ker ev0) = N - 1 := by omega
  exact_mod_cast hdim

private lemma hypCut_not_top (u : ℝ) (hu : 0 < u) (N : ℕ) (hN : 0 < N) :
    ¬ ((⊤ : (vecObj u hu N).Cut) ≤ hypCut u hu N hN) := by
  intro h
  have h1 : (ULift.up (fun _ : Fin N => (1 : ℚ))) ∈ (hypCut u hu N hN).sg := h trivial
  exact one_ne_zero h1

private lemma vertHom_preserves_hypCut (u : ℝ) (hu : 0 < u) (m N : ℕ) (hN : 0 < N) (T : D0.R)
    {U : (vecObj u hu N).Cut} (hU : U ≤ hypCut u hu N hN) :
    (vertHom u hu m N T).map U ≤ hypCut u hu N hN := by
  rintro y ⟨x, hx, rfl⟩
  have hx0 : x.down ⟨0, hN⟩ = 0 := hU hx
  unfold vertHom
  split_ifs with hr
  · rfl
  · change (((0 : ℕ) : ℚ) + 1) ^ opShift m T * x.down ⟨0, hN⟩ = 0
    rw [hx0, mul_zero]

private lemma vertHom_range_len (u : ℝ) (hu : 0 < u) (m N : ℕ) (T : D0.R) :
    len (vertHom u hu m N T).range = (vecObj u hu N).vol * Op.rank T := by
  rcases opRank_zero_or_one T with hr | hr
  · rw [hr, mul_zero]
    unfold vertHom
    rw [ite_eq_left hr]
    have hbot : (Stage.Obj.Hom.zero (vecObj u hu N) (vecObj u hu N)).range = ⊥ := by
      apply le_antisymm _ bot_le
      rintro _ ⟨_, _, rfl⟩
      rfl
    rw [hbot]
    exact (ratStage u hu).wt_bot _
  · rw [hr, mul_one]
    unfold vertHom
    rw [ite_eq_right (by rw [hr]; norm_num)]
    have htop : (diagHom u hu m N T).range = ⊤ := by
      apply le_antisymm le_top
      intro y _
      refine ⟨ULift.up fun j => (((j.val : ℚ) + 1) ^ opShift m T)⁻¹ * y.down j, trivial, ?_⟩
      apply vecExt
      intro j
      have hne : ((j.val : ℚ) + 1) ^ opShift m T ≠ 0 := by positivity
      change ((j.val : ℚ) + 1) ^ opShift m T * ((((j.val : ℚ) + 1) ^ opShift m T)⁻¹ * y.down j) = y.down j
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [htop]
    rfl

private def plateCut (n : ℕ) (s : menuM.carrier) :
    (vecObj (((n + 2 : ℕ) : ℝ)⁻¹) (by positivity) (dimSlot (n + 2) (slotIdx s))).Cut :=
  if slotIdx s = 0 then
    hypCut (((n + 2 : ℕ) : ℝ)⁻¹) (by positivity) (dimSlot (n + 2) (slotIdx s))
      (dimSlot_pos (n + 2) (slotIdx s) (by omega))
  else ⊤

private def plateAmt (s : menuM.carrier) : ℝ :=
  if slotIdx s = 0 then -1 else 0

private lemma plateAmt_nonpos (s : menuM.carrier) : plateAmt s ≤ 0 := by
  unfold plateAmt
  split_ifs <;> norm_num

private def cabPlate (n : ℕ) (s : menuM.carrier) :
    Plate D0 (dropData (((n + 2 : ℕ) : ℝ)⁻¹) (by positivity)) s.val :=
  let m := n + 2
  let u : ℝ := (m : ℝ)⁻¹
  have hu : 0 < u := by positivity
  let N := dimSlot m (slotIdx s)
  let obj := vecObj u hu N
  { obj := obj
    loc := fun _ => unitTower u hu
    red := fun _ _ => unitSub u hu
    red_mono := fun _ _ _ _ => show (unitSub u hu).sg ≤ (unitSub u hu).sg from le_rfl
    base := fun _ => unitLat u hu
    enf := fun _ => unitLat u hu
    enf_fin := Eventually.of_forall fun _ => rfl
    can := fun _ => dropBundle u hu obj (plateCut n s) (plateAmt s) (plateAmt_nonpos s)
    sep := fun _ => dropBundle u hu obj (plateCut n s) (plateAmt s) (plateAmt_nonpos s)
    act := fun _ => Stage.Obj.Hom.id obj
    vert := fun T => vertHom u hu m N T
    hot := fun _ _ => unitSafeHom u hu
    pr := fun _ => Stage.Obj.Hom.id obj
    cal_top := dropData_good u hu _ ⊤
    le_enf := fun _ => show (unitLat u hu).sg ≤ (unitLat u hu).sg from le_rfl
    can_obj := fun _ => rfl
    sep_obj := fun _ => rfl
    can_loc := fun _ _ => rfl
    can_base := fun _ _ => rfl
    block := fun _ _ => Stage.Obj.Hom.zero obj obj }

private lemma cabPlate_full (n : ℕ) (s : menuM.carrier) :
    (cabPlate n s).Full := by
  let m := n + 2
  let u : ℝ := (m : ℝ)⁻¹
  have hu : 0 < u := by positivity
  let N := dimSlot m (slotIdx s)
  let hN : 0 < N := dimSlot_pos m (slotIdx s) (by omega)
  constructor
  · intro T _
    exact vertHom_range_len u hu m N T
  · intro _ _ _ _ _; trivial
  · intro T _ w w' _ U _
    refine ⟨dropData_good u hu _ _, ?_⟩
    rw [WithBot.coe_zero, add_zero]
    let U0 : (vecObj u hu N).Cut := U
    have hd1 := dropBundle_deg u hu (vecObj u hu N) (plateCut n s) (plateAmt s) (plateAmt_nonpos s) U0
    have hd2 := dropBundle_deg u hu (vecObj u hu N) (plateCut n s) (plateAmt s) (plateAmt_nonpos s)
      ((vertHom u hu m N T).map U0)
    change (dropBundle u hu (vecObj u hu N) (plateCut n s) (plateAmt s) (plateAmt_nonpos s)).deg U0 ≤
      (dropBundle u hu (vecObj u hu N) (plateCut n s) (plateAmt s) (plateAmt_nonpos s)).deg ((vertHom u hu m N T).map U0)
    rw [hd1, hd2]
    by_cases hk : slotIdx s = 0
    · have hcut : plateCut n s = hypCut u hu N hN := by unfold plateCut; exact ite_eq_left hk
      have hamt : plateAmt s = -1 := by unfold plateAmt; exact ite_eq_left hk
      rw [hcut, hamt]
      by_cases hU : U0 ≤ hypCut u hu N hN
      · have hU' := vertHom_preserves_hypCut u hu m N hN T hU
        unfold dropVal
        rw [ite_eq_left hU, ite_eq_left hU']
      · unfold dropVal
        rw [ite_eq_right hU]
        split_ifs
        · exact WithBot.coe_le_coe.mpr (by norm_num)
        · exact le_rfl
    · have hcut : plateCut n s = ⊤ := by unfold plateCut; exact ite_eq_right hk
      rw [hcut]
      unfold dropVal
      split_ifs <;> first | exact le_rfl | (exfalso; exact ‹¬ _ ≤ ⊤› le_top)

private def cab (n : ℕ) : Cabinet D0 :=
  let m := n + 2
  let u : ℝ := (m : ℝ)⁻¹
  have hu : 0 < u := by positivity
  { W := dropData u hu
    sound := dropData_sound u hu
    menu := menuM
    slot := fun s => cabPlate n s
    full := fun s => cabPlate_full n s
    V := fun w => dropBundle u hu (vecObj u hu (dimV m w)) ⊤ 0 le_rfl
    neutral := fun w =>
      ⟨by
        unfold WC.Bundle.Neutral
        change (dropBundle u hu (vecObj u hu (dimV m w)) ⊤ 0 le_rfl).deg (⊤ : (vecObj u hu (dimV m w)).Cut) = 0
        rw [dropBundle_deg]
        unfold dropVal
        exact ite_eq_left le_top,
       fun U => by
        have hd := dropBundle_deg u hu (vecObj u hu (dimV m w)) ⊤ 0 le_rfl U
        rw [hd]
        unfold dropVal
        split_ifs <;> exact le_rfl⟩
    ev := fun s w => evHom u hu (dimV m w) (dimSlot m (slotIdx s))
    surj := fun s =>
      ⟨(slotIdx s : ℝ) + 1, by
        have hdim : dimV m ((slotIdx s : ℝ) + 1) = dimSlot m (slotIdx s) := by
          unfold dimV dimSlot
          have hnn : (0 : ℝ) ≤ (slotIdx s : ℝ) + 1 := by positivity
          rw [max_eq_left hnn]
          have hnat : (m : ℝ) * ((slotIdx s : ℝ) + 1) = (((slotIdx s + 1) * m : ℕ) : ℝ) := by
            push_cast; ring
          rw [hnat, Nat.floor_natCast]
        have hsurj : ∀ d (hd : d = dimSlot m (slotIdx s)),
            Function.Surjective (evHom u hu d (dimSlot m (slotIdx s))) := by
          intro d hd; subst hd; exact evHom_surjective_self u hu _
        exact hsurj _ hdim⟩
    inj := fun s {w} hw => by
      apply evHom_injective u hu
      rw [slot_width s] at hw
      unfold dimV dimSlot
      have hle : (m : ℝ) * max w 0 ≤ (((slotIdx s + 1) * m : ℕ) : ℝ) := by
        have h1 : max w 0 ≤ (slotIdx s : ℝ) + 1 := max_le hw (by positivity)
        have h2 : (m : ℝ) * max w 0 ≤ (m : ℝ) * ((slotIdx s : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
        have h3 : (m : ℝ) * ((slotIdx s : ℝ) + 1) = (((slotIdx s + 1) * m : ℕ) : ℝ) := by
          push_cast; ring
        linarith
      exact Nat.floor_le_of_le hle
    send := fun T w w' => sendHom u hu m T w w'
    ev_send := fun s _ _ _ _ hw => ev_comp_send u hu m (dimSlot m (slotIdx s)) _ hw
    radix := fun q _ _ _ hd _ _ => radix_disjoint u hu m q hd
    res := fun s t =>
      if h : dimSlot m (slotIdx t) ≤ dimSlot m (slotIdx s) then
        resHom u hu (dimSlot m (slotIdx s)) (dimSlot m (slotIdx t)) h
      else Stage.Obj.Hom.zero _ _
    res_ev := fun {s t} hthin w => by
      have hle : dimSlot m (slotIdx t) ≤ dimSlot m (slotIdx s) :=
        Nat.mul_le_mul_right m (Nat.add_le_add_right (slotIdx_le_of_thin hthin) 1)
      apply hom_ext
      intro a
      apply vecExt
      intro j
      change ((if h : dimSlot m (slotIdx t) ≤ dimSlot m (slotIdx s) then
          resHom u hu (dimSlot m (slotIdx s)) (dimSlot m (slotIdx t)) h
        else Stage.Obj.Hom.zero _ _) (evHom u hu (dimV m w) (dimSlot m (slotIdx s)) a)).down j =
        (evHom u hu (dimV m w) (dimSlot m (slotIdx t)) a).down j
      rw [dite_eq_left hle]
      rfl
    res_act := fun {s t} _ _ _ => hom_ext fun _ => rfl }

end VandermondeCabinet

/-! ## Section 4: ScoreScale and Refutation of CabinetPortalTheory -/

section FinalRefutation

private def scaleNat : ScoreScale ℕ where
  ultra := Ultrafilter.of atTop
  round := id
  row n := {n}
  mem_row := Finset.mem_singleton
  wt _ := 1
  pos _ := one_pos

private lemma scaleNat_free : scaleNat.Free := Ultrafilter.of_le atTop

private lemma scaleNat_total (x : ℕ → ℝ) (n : ℕ) : scaleNat.total x n = x n := by
  simp [ScoreScale.total, scaleNat]

private lemma scaleNat_reads_of_tendsto {x : ℕ → ℝ} {a : ℝ} (h : Tendsto x atTop (𝓝 a)) :
    scaleNat.Reads x a := by
  unfold ScoreScale.Reads
  have heq : scaleNat.total x = x := funext (scaleNat_total x)
  rw [heq]
  exact h.mono_left scaleNat_free

private lemma scaleNat_reads_const (c : ℝ) : scaleNat.Reads (fun _ => c) c :=
  scaleNat_reads_of_tendsto tendsto_const_nhds

private lemma tendsto_floor_div (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (⌊((n + 2 : ℕ) : ℝ) * x⌋₊ : ℝ) * (((n + 2 : ℕ) : ℝ)⁻¹)) atTop (𝓝 x) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => x - (((n + 2 : ℕ) : ℝ)⁻¹))
    (h := fun _ => x) ?_ tendsto_const_nhds ?_ ?_
  · have hinv : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  · exact Eventually.of_forall fun n => by
      have hm : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hfl := Nat.sub_one_lt_floor (((n + 2 : ℕ) : ℝ) * x)
      rw [← div_eq_mul_inv, le_div_iff₀ hm]
      have hsub : (x - ((n + 2 : ℕ) : ℝ)⁻¹) * ((n + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) * x - 1 := by
        field_simp
      linarith
  · exact Eventually.of_forall fun n => by
      have hm : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hfl := Nat.floor_le (show 0 ≤ ((n + 2 : ℕ) : ℝ) * x by positivity)
      rw [← div_eq_mul_inv, div_le_iff₀ hm]
      linarith

private lemma cab_ordinary_of_idx_zero (n : ℕ) (t : menuM.carrier) (ht : slotIdx t = 0) :
    (cab n).ordinary t = -1 := by
  let m := n + 2
  let u : ℝ := (m : ℝ)⁻¹
  have hu : 0 < u := by positivity
  let N := dimSlot m (slotIdx t)
  let hN : 0 < N := dimSlot_pos m (slotIdx t) (by omega)
  unfold Cabinet.ordinary WC.Bundle.mass WC.Bundle.price
  change ((dropBundle u hu (vecObj u hu N) (plateCut n t) (plateAmt t) (plateAmt_nonpos t)).deg
    (⊤ : (vecObj u hu N).Cut)).unbotD 0 = -1
  rw [dropBundle_deg]
  have hcut : plateCut n t = hypCut u hu N hN := by unfold plateCut; exact ite_eq_left ht
  have hamt : plateAmt t = -1 := by unfold plateAmt; exact ite_eq_left ht
  rw [hcut, hamt]
  unfold dropVal
  rw [ite_eq_right (hypCut_not_top u hu N hN)]
  rfl

private lemma cab_ordinary_of_idx_ne (n : ℕ) (t : menuM.carrier) (ht : slotIdx t ≠ 0) :
    (cab n).ordinary t = 0 := by
  let m := n + 2
  let u : ℝ := (m : ℝ)⁻¹
  have hu : 0 < u := by positivity
  let N := dimSlot m (slotIdx t)
  unfold Cabinet.ordinary WC.Bundle.mass WC.Bundle.price
  change ((dropBundle u hu (vecObj u hu N) (plateCut n t) (plateAmt t) (plateAmt_nonpos t)).deg
    (⊤ : (vecObj u hu N).Cut)).unbotD 0 = 0
  rw [dropBundle_deg]
  have hcut : plateCut n t = ⊤ := by unfold plateCut; exact ite_eq_right ht
  rw [hcut]
  unfold dropVal
  rw [ite_eq_left le_top]
  rfl

private lemma scaleNat_fits : scaleNat.FitsCabinet cab menuM where
  sub _ := Set.Subset.rfl
  reads_V w := by
    refine scaleNat_reads_of_tendsto ?_
    have hvol : (fun n : ℕ => ((cab n).V w).obj.vol) =
        fun n : ℕ => (⌊((n + 2 : ℕ) : ℝ) * max w 0⌋₊ : ℝ) * (((n + 2 : ℕ) : ℝ)⁻¹) := by
      funext n
      exact vecObj_vol (((n + 2 : ℕ) : ℝ)⁻¹) (by positivity) (dimV (n + 2) w)
    rw [hvol]
    exact tendsto_floor_div (max w 0) (le_max_right w 0)
  reads_slot t := by
    have hvol : (fun n : ℕ => ((cab n).slot ⟨t.val, t.prop⟩).obj.vol) = fun _ => t.val.width := by
      funext n
      rw [slot_width t]
      change (vecObj (((n + 2 : ℕ) : ℝ)⁻¹) (by positivity) (dimSlot (n + 2) (slotIdx t))).vol = _
      rw [vecObj_vol]
      unfold dimSlot
      have hm : (((n + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [hvol]
    exact scaleNat_reads_const t.val.width
  fee_bound t := by
    refine ⟨1, Eventually.of_forall fun n => ?_⟩
    rw [scaleNat_total]
    change |(cab n).ordinary t| ≤ 1
    by_cases hk : slotIdx t = 0
    · rw [cab_ordinary_of_idx_zero n t hk]
      norm_num
    · rw [cab_ordinary_of_idx_ne n t hk]
      norm_num
  surj t := by
    refine ⟨(slotIdx t : ℝ) + 1, Eventually.of_forall fun n => ?_⟩
    have hdim : dimV (n + 2) ((slotIdx t : ℝ) + 1) = dimSlot (n + 2) (slotIdx t) := by
      unfold dimV dimSlot
      have hnn : (0 : ℝ) ≤ (slotIdx t : ℝ) + 1 := by positivity
      rw [max_eq_left hnn]
      have hnat : ((n + 2 : ℕ) : ℝ) * ((slotIdx t : ℝ) + 1) = (((slotIdx t + 1) * (n + 2) : ℕ) : ℝ) := by
        push_cast; ring
      rw [hnat, Nat.floor_natCast]
    have hsurj : ∀ d (hd : d = dimSlot (n + 2) (slotIdx t)),
        Function.Surjective (evHom (((n + 2 : ℕ) : ℝ)⁻¹) (by positivity) d (dimSlot (n + 2) (slotIdx t))) := by
      intro d hd; subst hd; exact evHom_surjective_self _ _ _
    exact hsurj _ hdim

private lemma iso_comap_len {C : Stage} {X Y : C.Obj} (e : Stage.Obj.Iso X Y) (V : X.Cut) :
    len (e.inv.comap V) = len V := by
  obtain ⟨_, hfeq, ⟨G, hG⟩⟩ := e.inv.isHom
  let W : AddSubgroup (Y.α × X.α) := G.sg ⊓ V.sg.comap (AddMonoidHom.snd Y X)
  have hW : C.adm (C.mp Y.mark X.mark) W := C.adm_inf _ G.adm (C.adm_comap (C.wsnd _ _) V.adm)
  have h1 := C.wt_map (C.wfst Y.mark X.mark) hW
  have h2 := C.wt_map (C.wsnd Y.mark X.mark) hW
  have hmap1 : W.map (AddMonoidHom.fst Y X) = (e.inv.comap V).sg := by
    ext y
    constructor
    · rintro ⟨⟨y', x⟩, ⟨hgr, hx⟩, rfl⟩
      have : x = e.inv y' := by simpa [hfeq] using (hG (y', x)).mp hgr
      show e.inv y' ∈ V.sg
      rwa [← this]
    · intro hy
      exact ⟨(y, e.inv y), ⟨(hG (y, e.inv y)).mpr rfl, hy⟩, rfl⟩
  have hker1 : W ⊓ (AddMonoidHom.fst Y X).ker = ⊥ := by
    apply le_antisymm _ bot_le
    rintro ⟨y, x⟩ ⟨⟨hgr, _⟩, hy0⟩
    change y = 0 at hy0
    subst hy0
    have hx : x = e.inv 0 := by simpa [hfeq] using (hG (0, x)).mp hgr
    rw [map_zero e.inv.toAdd] at hx
    exact Prod.ext rfl hx
  have hmap2 : W.map (AddMonoidHom.snd Y X) = V.sg := by
    ext x
    constructor
    · rintro ⟨⟨y, x'⟩, ⟨_, hx'⟩, rfl⟩
      exact hx'
    · intro hx
      refine ⟨(e.hom x, x), ⟨?_, hx⟩, rfl⟩
      have hinv : e.inv (e.hom x) = x := e.left x
      exact (hG (e.hom x, x)).mpr (by simpa [hfeq] using hinv.symm)
  have hker2 : W ⊓ (AddMonoidHom.snd Y X).ker = ⊥ := by
    apply le_antisymm _ bot_le
    rintro ⟨y, x⟩ ⟨⟨hgr, _⟩, hx0⟩
    change x = 0 at hx0
    subst hx0
    have hinv : (0 : X) = e.inv y := by simpa [hfeq] using (hG (y, 0)).mp hgr
    have hy : y = 0 := by
      calc
        y = e.hom (e.inv y) := (e.right y).symm
        _ = e.hom 0 := congrArg e.hom hinv.symm
        _ = 0 := map_zero e.hom.toAdd
    exact Prod.ext hy rfl
  rw [hmap1, hker1, C.wt_bot, add_zero] at h1
  rw [hmap2, hker2, C.wt_bot, add_zero] at h2
  exact h1.trans h2.symm

private lemma cab_cal_hyp (n : ℕ) (t : menuM.carrier) (ht : slotIdx t = 0) :
    ((cab n).slot t).Cal
      (hypCut (((n + 2 : ℕ) : ℝ)⁻¹) (by positivity) (dimSlot (n + 2) (slotIdx t))
        (dimSlot_pos (n + 2) (slotIdx t) (by omega))) := by
  let m := n + 2
  let u : ℝ := (m : ℝ)⁻¹
  have hu : 0 < u := by positivity
  let N := dimSlot m (slotIdx t)
  let hN : 0 < N := dimSlot_pos m (slotIdx t) (by omega)
  unfold Plate.Cal WC.Bundle.Neutral
  change (dropBundle u hu (vecObj u hu N) (plateCut n t) (plateAmt t) (plateAmt_nonpos t)).deg
    (hypCut u hu N hN) = 0
  rw [dropBundle_deg]
  have hcut : plateCut n t = hypCut u hu N hN := by unfold plateCut; exact ite_eq_left ht
  rw [hcut]
  unfold dropVal
  exact ite_eq_left le_rfl

private lemma eq_rec_top {C : Stage} {X Y : C.Obj} (h : Y = X) :
    (h ▸ (⊤ : X.Cut) : Y.Cut) = (⊤ : Y.Cut) := by
  subst h
  rfl

theorem refute_cabinetPortalTheory : ¬ CabinetPortalTheory := by
  intro hCPT
  obtain ⟨S, _, ⟨P⟩⟩ := hCPT.create scaleNat_free scaleNat_fits
  let tS : S.menu.carrier := ⟨Stamp.long 0, S.menu.reserved 0⟩
  have hk0 : ∀ n : ℕ, slotIdx (requestAt P.sub tS n) = 0 := fun _ => slotIdx_long 0
  let X : ∀ n, ((cab n).slot (requestAt P.sub tS n)).obj.Cut := fun n =>
    hypCut (((n + 2 : ℕ) : ℝ)⁻¹) (by positivity) (dimSlot (n + 2) (slotIdx (requestAt P.sub tS n)))
      (dimSlot_pos (n + 2) (slotIdx (requestAt P.sub tS n)) (by omega))
  -- 1. Show len ((P.sLink tS).cut X) = 1
  have hX_len : ∀ n : ℕ, len (X n) = ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ)⁻¹) := fun n => by
    have h1 := hypCut_len (((n + 2 : ℕ) : ℝ)⁻¹) (by positivity)
      (dimSlot (n + 2) (slotIdx (requestAt P.sub tS n)))
      (dimSlot_pos (n + 2) (slotIdx (requestAt P.sub tS n)) (by omega))
    have hdim : dimSlot (n + 2) (slotIdx (requestAt P.sub tS n)) = n + 2 := by
      unfold dimSlot; rw [hk0 n]; ring
    change len (hypCut (((n + 2 : ℕ) : ℝ)⁻¹) (by positivity)
      (dimSlot (n + 2) (slotIdx (requestAt P.sub tS n)))
      (dimSlot_pos (n + 2) (slotIdx (requestAt P.sub tS n)) (by omega))) = _
    rw [h1, hdim]
    simp
  have htend1 : Tendsto (fun n : ℕ => len (X n)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ => len (X n)) = fun n : ℕ => 1 - (((n + 2 : ℕ) : ℝ)⁻¹) := by
      funext n
      rw [hX_len n]
      have hm : (((n + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [heq]
    have hinv : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hreads1 : scaleNat.Reads (fun n => len (X n)) 1 := scaleNat_reads_of_tendsto htend1
  have hreads_cut : scaleNat.Reads (fun n => len (X n)) (len ((P.sLink tS).cut X)) := by
    have h1 := P.cold.transCut_len (P.sLink tS).bound X
    rwa [← iso_comap_len (P.sLink tS).iso (P.cold.transCut (P.sLink tS).bound X)] at h1
  have hcut_len_eq : len ((P.sLink tS).cut X) = 1 :=
    tendsto_nhds_unique hreads_cut hreads1
  -- 2. By Strictness, (P.sLink tS).cut X = ⊤
  have htop_len : len (⊤ : (S.slot tS).obj.Cut) = 1 := by
    have hvol := S.slot_vol tS
    unfold Stage.Obj.vol at hvol
    rw [hvol]
    simpa using stamp_long_width 0
  have hcut_eq_top : (P.sLink tS).cut X = ⊤ := by
    by_contra hne
    have hlt : (P.sLink tS).cut X < ⊤ := lt_of_le_of_ne le_top hne
    have hstrict := (S.W.cFull.toStrict.cuts (S.slot tS).obj).strictMono_len hlt
    linarith
  -- 3. Each X n is Cal in cab n, so (S.slot tS).Cal ⊤
  have hcal_all : ∀ n : ℕ, ((cab n).slot (requestAt P.sub tS n)).Cal (X n) := fun n =>
    cab_cal_hyp n (requestAt P.sub tS n) (hk0 n)
  have hS_cal : (S.slot tS).Cal ⊤ := by
    rw [← hcut_eq_top]
    exact P.cal tS X (Eventually.of_forall hcal_all)
  have hS_ord : S.ordinary tS = 0 := by
    unfold Cabinet.ordinary WC.Bundle.mass WC.Bundle.price
    have hneut : ((S.slot tS).can tS.val.width).deg ((S.slot tS).can_obj tS.val.width ▸ ⊤) = 0 := hS_cal
    rw [eq_rec_top ((S.slot tS).can_obj tS.val.width)] at hneut
    rw [hneut]
    rfl
  -- 4. By fee_le on Fee.ordinary (Stamp.long 0), S.ordinary tS ≤ -1
  let fOrd : Fee D0 := Fee.ordinary (Stamp.long 0)
  have hfValid : fOrd.Valid S.menu := ⟨S.menu.reserved 0, by intro p hp; cases hp⟩
  have hfee_cab : ∀ n : ℕ, (cab n).fee fOrd = -1 := fun n => by
    have hv : fOrd.Valid (cab n).menu := ⟨menuM.reserved 0, by intro p hp; cases hp⟩
    unfold Cabinet.fee
    rw [dite_eq_left hv]
    exact cab_ordinary_of_idx_zero n ⟨Stamp.long 0, menuM.reserved 0⟩ (slotIdx_long 0)
  have hreads_fee : scaleNat.Reads (fun n => (cab n).fee fOrd) (-1) := by
    have heq : (fun n => (cab n).fee fOrd) = fun _ => (-1 : ℝ) := funext hfee_cab
    rw [heq]
    exact scaleNat_reads_const (-1)
  have hle : S.fee fOrd ≤ -1 := P.fee_le hfValid hreads_fee
  have hS_fee : S.fee fOrd = S.ordinary tS := by
    unfold Cabinet.fee
    rw [dite_eq_left hfValid]
    rfl
  rw [hS_fee, hS_ord] at hle
  norm_num at hle

end FinalRefutation

end CabinetPortalRefute

theorem Conjectures.Cuts.Refute2585d1b108549531114bf7a8 : ¬ (Conjectures.Bsd.NsaShaMega.CabinetPortalTheory) :=
  CabinetPortalRefute.refute_cabinetPortalTheory
