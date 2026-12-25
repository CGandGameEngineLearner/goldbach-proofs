import Conjectures.Bsd.ShaAvJetsComplete.M12dPShift

/-!
Forward-transfer eligibility and cost (`Drive`) and twisting comparisons (`Turn`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/SF/Jets/{Drive,Turn}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Classical

namespace JetsW3

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}

/-! ## Helpers: `arr_repr'`, `LayoutV` safe membership, and `control` commutation -/

private lemma arr_repr' {S : Obj.{0}} [HIdx S] {G : Type} [Group G] (fn : Arr S (fixed G)) :
    ∃ (j : Stage) (α : Sample → Type) (fv : ∀ k, Fintype (α k)) (dv : ∀ k, DecidableEq (α k))
      (gv : ∀ k, α k → G),
      S.token = GermKit.g j α ∧
      payload (inferInstance : HIdx S).idxFin = pay j fv ∧
      payload (inferInstance : HIdx S).idxDec = pay j dv ∧
      payload fn = pay j gv := by
  obtain ⟨j0, α0, f0, d0, _, hS0, hf0, hd0, _⟩ := op_repr1 (0 : Op S ℚ G)
  have hF0 : (Arr S (fixed G)).token = GermKit.g j0 (fun k => α0 k → G) := by
    rw [Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨r, gv, hgv⟩ := exists_pay ((tok_payload fn).trans hF0)
  exact ⟨r.stage, fun k => α0 (r k), fun k => f0 (r k), fun k => d0 (r k), gv,
    hS0.trans (g_reidx r α0).symm, hf0.trans (pay_reidx r f0).symm,
    hd0.trans (pay_reidx r d0).symm, hgv.symm⟩

private lemma layout_mark_shift (l : LayoutV u M) (f : M → pΓ u) : l.shift f ∈ l.safe := by
  intro w
  let P := l.y.prod l.mark l.disj
  have hP : P (P.put w ((P w).1 - f (P w).2, (P w).2)) = ((P w).1 - f (P w).2, (P w).2) :=
    P.put_apply w _
  exact congrArg Prod.snd hP

private lemma layout_mark_perm (l : LayoutV u M) (π : Equiv.Perm (pΓ u)) : l.perm π ∈ l.safe := by
  intro w
  exact l.mark.dep fun i hi => l.y.put_out w _ (Finset.disjoint_right.mp l.disj hi)

private lemma layout_mark_dummyGate (l : LayoutV u M) : l.dummyGate ∈ l.safe := by
  intro w
  exact l.mark.dep fun i hi =>
    (l.dummy.prod l.y l.dummy_disjoint_y).put_out w _ (by
      intro hmem
      change i ∈ l.dummy.bits ∪ l.y.bits at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.disjoint_right.mp l.dummy_disjoint (Finset.mem_union_right l.y.bits hi) h1
      · exact Finset.disjoint_right.mp l.disj hi h2)

private lemma fixed_val_germ {G : Type} {st : Stage} {xv : Sample → G} {a : Hy G}
    (h : payload a = pay st xv) : a = germ st xv := by
  have hpayC : payload a = payC G (germEquiv G a) := rfl
  have hge : germEquiv G a = GermKit.g st xv :=
    (payCEquiv G).injective (Subtype.ext (hpayC.symm.trans h))
  exact (germEquiv G).injective (hge.trans (by simp [germ]))

private lemma control_commute_ptwise {S : Obj.{0}} [HIdx S] [Nonempty S]
    {K G : Type} [Field K] [Group G]
    (fn₁ fn₂ : Arr S (fixed G)) (hc : ∀ x : S, fn₁ x * fn₂ x = fn₂ x * fn₁ x) :
    Commute (Op.control (K := K) fn₁) (Op.control (K := K) fn₂) := by
  rw [Commute, SemiconjBy]
  obtain ⟨j, α, fv, dv, gv₁, hSt, hF, hD, hG₁⟩ := arr_repr' fn₁
  obtain ⟨r2, gv₂, hG₂⟩ := exists_pay ((tok_payload fn₂).trans
    (show (Arr S (fixed G)).token = GermKit.g j (fun k => α k → G) by
      rw [Arr, obj₂, Obj.token_ofToken, hSt, fixed_tok_g' G j]; rfl))
  have hStr := hSt.trans (g_reidx r2 α).symm
  have hFr := hF.trans (pay_reidx r2 fv).symm
  have hDr := hD.trans (pay_reidx r2 dv).symm
  have h1r := hG₁.trans (pay_reidx r2 gv₁).symm
  refine OpAlg.op_eq_of_pay
    (OpExt.mul_pay hStr hFr hDr (OpExt.control_pay hStr hDr h1r) (OpExt.control_pay hStr hDr hG₂.symm))
    (OpExt.mul_pay hStr hFr hDr (OpExt.control_pay hStr hDr hG₂.symm) (OpExt.control_pay hStr hDr h1r)) ?_
  by_contra hnot
  have hbad : ∀ᶠ k in base r2.stage, ∃ x : α (r2 k),
      gv₁ (r2 k) x * gv₂ k x ≠ gv₂ k x * gv₁ (r2 k) x :=
    ((Ultrafilter.eventually_or (f := uf.map (trim r2.stage))).mp
      (Eventually.of_forall fun k => by
        letI := fv (r2 k); letI := dv (r2 k)
        by_cases hall : ∀ x : α (r2 k), gv₁ (r2 k) x * gv₂ k x = gv₂ k x * gv₁ (r2 k) x
        · left
          refine Matrix.ext fun a b => ?_
          simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
            MonoidAlgebra.single_mul_single, mul_one, hall]
        · right; push Not at hall; exact hall)).resolve_left hnot
  obtain ⟨s0⟩ := ‹Nonempty S›
  obtain ⟨rs, sv0, _⟩ := exists_pay ((tok_payload s0).trans hStr)
  let P k := ∃ x : α (r2 (rs k)), gv₁ (r2 (rs k)) x * gv₂ (rs k) x ≠ gv₂ (rs k) x * gv₁ (r2 (rs k)) x
  let xv : ∀ k, α (r2 (rs k)) := fun k => if hk : P k then hk.choose else sv0 k
  let x : S := fromPayload S (pay rs.stage xv) ((tok_pay ..).trans (hStr.trans (g_reidx rs _).symm).symm)
  have hx : payload x = pay rs.stage xv := payload_fromPayload' _ _
  have hval : ∀ {fn : Arr S (fixed G)} {gv : ∀ k, α (r2 k) → G},
      payload fn = pay r2.stage gv → fn x = germ rs.stage (fun k => gv (rs k) (xv k)) :=
    fun {fn gv} hfn => fixed_val_germ (OpAlg.ieval_pay (hStr.trans (g_reidx rs _).symm)
      (fixed_tok_g' G rs.stage) (hfn.trans (pay_reidx rs gv).symm) hx)
  have hce : germ rs.stage (fun k => gv₁ (r2 (rs k)) (xv k) * gv₂ (rs k) (xv k)) =
      germ rs.stage (fun k => gv₂ (rs k) (xv k) * gv₁ (r2 (rs k)) (xv k)) := by
    rw [← germ_mul, ← germ_mul, ← hval h1r, ← hval hG₂.symm, hc x]
  obtain ⟨k, hpk, hke⟩ := (((eventually_reidx_iff rs _).mpr hbad).and (germ_eq_iff.mp hce)).exists
  dsimp only [xv] at hke
  rw [dif_pos hpk] at hke
  exact hpk.choose_spec hke

private lemma bend_control_fn (W : WorkshopV D s) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    letI := D.nf; letI := D.gal; letI := D.idx
    ∃ fn : Arr D.S (fixed Gate),
      WorkshopV_bend W l S i = Op.control (K := D.K) fn ∧
      ∀ x : D.S, ∃ (st : Stage) (f : M → pΓ u), fn x = germ st (fun _ => l.shift f) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  let sj := g_surj ℕ (germEquiv ℕ (pJ u D.n s i))
  let s0 := sj.choose; let jv0 := sj.choose_spec.choose
  have hj0 : GermKit.g s0 jv0 = germEquiv ℕ (pJ u D.n s i) := sj.choose_spec.choose_spec
  have h0t : (StationV u D.n s i).token =
      GermKit.g s0 (fun k => CoordV u (pLvl u i) (jv0 k)) :=
    j_tok_g u D.n s i ((germEquiv ℕ).injective (by simpa [germ] using hj0.symm))
  have hA0 : (Arr (StationV u D.n s i) (fixed Gate)).token =
      GermKit.g s0 (fun k => CoordV u (pLvl u i) (jv0 k) → Gate) := by
    rw [Arr, obj₂, Obj.token_ofToken, h0t, fixed_tok_g' Gate s0]; rfl
  let gfn : Arr (StationV u D.n s i) (fixed Gate) :=
    fromPayload _ (pay s0 (fun _ c => SwitchV_gatesV S l i c.1)) ((tok_pay ..).trans hA0.symm)
  obtain ⟨fn, hctrl, happ⟩ := inflate_control_eq (K := D.K) (W.station i) gfn
  refine ⟨fn, hctrl, fun x => ?_⟩
  obtain ⟨rx, cv, hcv⟩ := exists_pay ((tok_payload (W.station i x)).trans h0t)
  have hfnx : fn x = germ rx.stage (fun k => SwitchV_gatesV S l i (cv k).1) := by
    rw [happ x]
    have hp_g : payload gfn = pay rx.stage (fun k (c : CoordV u (pLvl u i) (jv0 (rx k))) =>
        SwitchV_gatesV S l i c.1) :=
      (payload_fromPayload' _ _).trans (pay_reidx rx _).symm
    exact fixed_val_germ (OpAlg.ieval_pay (h0t.trans (g_reidx rx _).symm)
      (fixed_tok_g' Gate rx.stage) hp_g hcv.symm)
  letI : Finite (pGrid u (pLvl u i)) := inferInstance
  have hex : ∃ c : pGrid u (pLvl u i), ∀ᶠ k in base rx.stage, (cv k).1 = c := by
    by_contra hnot; push Not at hnot
    have hall : ∀ᶠ k in base rx.stage, ∃ c : pGrid u (pLvl u i), (cv k).1 = c :=
      Eventually.of_forall fun k => ⟨(cv k).1, rfl⟩
    obtain ⟨k, ⟨c, hc⟩, hne⟩ := (hall.and (Filter.eventually_all.mpr hnot)).exists
    exact hne c hc
  obtain ⟨c, hc⟩ := hex
  exact ⟨rx.stage, fun m => S.β i m • D.arena.iso.symm (GridV.inc (pLvl_dvd u i) c),
    hfnx.trans (germ_eq_iff.mpr (hc.mono fun k hk => by rw [hk]; rfl))⟩

/-! ## `Drive`: eligibility and cost of forward transfers -/

private lemma hy_comm_of_comm {G : Type} [Group G] {st1 st2 : Stage} {a b : G}
    (h : a * b = b * a) :
    germ st1 (fun _ => a) * germ st2 (fun _ => b) =
      germ st2 (fun _ => b) * germ st1 (fun _ => a) := by
  have heq : germ st2 (fun _ => b) = germ st1 (fun _ => b) :=
    (germ_const st2 b).trans (germ_const st1 b).symm
  rw [heq]
  have hm1 : germ st1 (fun _ => a) * germ st1 (fun _ => b) = germ st1 (fun _ => a * b) :=
    germ_mul (fun _ => a) (fun _ => b)
  have hm2 : germ st1 (fun _ => b) * germ st1 (fun _ => a) = germ st1 (fun _ => b * a) :=
    germ_mul (fun _ => b) (fun _ => a)
  rw [hm1, hm2, h]

lemma WorkshopV_bend_bend (W : WorkshopV D s) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i j : pIndex u) :
    letI := D.nf; letI := D.idx
    Commute (WorkshopV_bend W l S i) (WorkshopV_bend W l S j) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  obtain ⟨fi, hci, hri⟩ := bend_control_fn W l S i
  obtain ⟨fj, hcj, hrj⟩ := bend_control_fn W l S j
  rw [hci, hcj]
  refine control_commute_ptwise fi fj fun x => ?_
  obtain ⟨st1, f1, h1⟩ := hri x
  obtain ⟨st2, f2, h2⟩ := hrj x
  rw [h1, h2]
  exact hy_comm_of_comm (shift_commuteV (K := D.K) l f1 f2).eq

lemma WorkshopV_shift_bend (W : WorkshopV D s) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) (f : M → pΓ u) :
    letI := D.nf; letI := D.idx
    Commute (Op.gate (l.shift f) : D.script.R) (WorkshopV_bend W l S i) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  obtain ⟨fi, hci, hri⟩ := bend_control_fn W l S i
  obtain ⟨j, α, _, _, _, hSt, _, _, _⟩ := arr_repr' fi
  let A_f : Arr D.S (fixed Gate) :=
    fromPayload _ (pay j (fun _ _ => l.shift f))
      ((tok_pay ..).trans (show (Arr D.S (fixed Gate)).token = GermKit.g j (fun k => α k → Gate) by
        rw [Arr, obj₂, Obj.token_ofToken, hSt, fixed_tok_g' Gate j]; rfl).symm)
  have hAf : payload A_f = pay j (fun _ _ => l.shift f) := payload_fromPayload' _ _
  rw [hci, ← OpAlg.control_const (K := D.K) (l.shift f) hSt A_f hAf]
  refine control_commute_ptwise A_f fi fun x => ?_
  obtain ⟨rx, xv, hxv⟩ := exists_pay ((tok_payload x).trans hSt)
  have hax : A_f x = germ rx.stage (fun _ => l.shift f) :=
    fixed_val_germ (OpAlg.ieval_pay (hSt.trans (g_reidx rx α).symm)
      (fixed_tok_g' Gate rx.stage) (hAf.trans (pay_reidx rx _).symm) hxv.symm)
  obtain ⟨st2, g, hg⟩ := hri x
  rw [hax, hg]
  exact hy_comm_of_comm (shift_commuteV (K := D.K) l f g).eq

section Drive

local instance (D : ActDataV u) : NumberField D.K := D.nf
local instance (D : ActDataV u) : IsGalois ℚ D.K := D.gal
local instance (D : ActDataV u) : HIdx D.S := D.idx
local instance (D : ActDataV u) : Nonempty D.S := D.ne
local instance (D : ActDataV u) : Fits D.S D.n := D.fits

lemma WorkshopV_bend_station (W : WorkshopV D s) (l : LayoutV u M)
    (S : SwitchV D.arena M) (i : pIndex u) :
    OnPort (W.station i) (WorkshopV_bend W l S i) :=
  ⟨_, rfl⟩

lemma WorkshopV_raw_bend (W : WorkshopV D s)
    (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)
    {i j : pIndex u} (hne : i ≠ j) (P : D.arena.Zone) (a : FactoryExt.Path F i) :
    Commute (WorkshopV_raw W F i P a) (WorkshopV_bend W l S j) := by
  letI : HIdx (WheelIdx D s i) := hidxBoth u D.n s i
  letI : HIdx (StationV u D.n s j) := hidxStation u D.n s j
  exact JetsExt.onPort_commute (WorkshopV_raw_on W F i P a) (WorkshopV_raw_pure W F i P a)
    (WorkshopV_bend_station W l S j) (hpOrth_symm (WorkshopV_orth_both W hne.symm))

lemma WorkshopV_bend_term (W : WorkshopV D s)
    (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)
    {i j : pIndex u} (hne : i ≠ j) (P : D.arena.Zone) (a : FactoryExt.Path F j) :
    Commute (WorkshopV_bend W l S i) (WorkshopV_term W F l S j P a) := by
  have h := WorkshopV_bend_bend W l S i j
  exact ((OpAlg.inverseR h).mul_right (WorkshopV_raw_bend W F l S hne.symm P a).symm).mul_right h

lemma WorkshopV_center_term (W : WorkshopV D s)
    (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)
    {i j : pIndex u} (hne : i ≠ j) {P : D.arena.Zone} (hp : (F.table i).Site P)
    (Q : D.arena.Zone) (a : FactoryExt.Path F j) :
    Commute (WorkshopV_term W F l S i P (FactoryExt.quiet F i)) (WorkshopV_term W F l S j Q a) := by
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  letI : HIdx (WheelIdx D s j) := hidxBoth u D.n s j
  have h := WorkshopV_bend_term W F l S hne Q a
  have k := WorkshopV_raw_bend W F l S hne P (FactoryExt.quiet F i)
  have g := JetsExt.onPort_commute (WorkshopV_raw_station W F i hp)
    (WorkshopV_raw_pure W F i P (FactoryExt.quiet F i))
    (WorkshopV_raw_on W F j Q a) (WorkshopV_orth_both W hne)
  exact ((OpAlg.inverseL h).mul_left (((OpAlg.inverseR k).mul_right g).mul_right k)).mul_left h

lemma WorkshopV_term_supported (W : WorkshopV D s)
    (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)
    (i : pIndex u) (P : D.arena.Zone) (a : FactoryExt.Path F i) :
    (WorkshopV_term W F l S i P a).Supported l.safe := by
  have hsub : Set.range (SwitchV_gatesV S l i) ⊆ (l.safe : Set Gate) := by
    rintro _ ⟨x, rfl⟩
    unfold SwitchV_gatesV gatesV
    exact layout_mark_shift l (fun m => S.β i m • D.arena.iso.symm (GridV.inc (pLvl_dvd u i) x))
  obtain ⟨_, _, hsupp⟩ := WorkshopV_twist_eq_control W i (SwitchV_gatesV S l i)
  have hb : (WorkshopV_bend W l S i).Supported l.safe := OpAlg.supported_mono hsupp hsub
  exact OpAlg.supported_mul_subgroup
    (OpAlg.supported_mul_subgroup (OpAlg.Supported.inverse hb)
      (OpAlg.pure_supported_subgroup (WorkshopV_raw_pure W F i P a) l.safe)) hb

private lemma eligible_of {S : Obj.{0}} {K : Type} [Field K] [NumberField K] [HIdx S]
    {n : Hy ℕ} [Fits S n] {safe : Subgroup Gate} {X : Op S K Gate} (hs : X.Supported safe)
    {L R C : Op S K Gate} (hl : TwoWay n L) (hr : TwoWay n R)
    (hc : Op.Rat n C) (hp : C.Pure) (hu : IsUnit C) (e : X = L * C * R) :
    Eligible n safe X :=
  ⟨e.symm ▸ (hl.1.mul hu).mul hr.1,
    e.symm ▸ OpAlg.Rat.mul (OpAlg.Rat.mul hl.2.1 hc) hr.2.1,
    hs, OpAlg.Supported.inverse hs,
    L, C, R, hl, hr, hc, hp, hu, e⟩

lemma WorkshopV_eligible (W : WorkshopV D s)
    (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)
    {P : pIndex u → D.arena.Zone} (hP : ∀ i, (F.table i).Site (P i))
    (σ : D.script.Br) (a : FactoryExt.Paths F) :
    Eligible D.n l.safe (WorkshopV_ride W F l S σ P a) := by
  let π := (permV D l σ)⁻¹
  let U := wheelV u
  have hπ : π ∈ l.safe := by
    apply l.safe.inv_mem
    unfold permV
    split_ifs
    · exact layout_mark_perm l _
    · exact layout_mark_dummyGate l
  have hs : (WorkshopV_ride W F l S σ P a).Supported l.safe :=
    OpAlg.supported_mul_subgroup
      (OpAlg.run_closed (p := fun x : D.script.R => x.Supported l.safe)
        (OpAlg.pure_supported_subgroup OpAlg.pure_one l.safe)
        (fun h1 h2 => OpAlg.supported_mul_subgroup h1 h2)
        (fun i => WorkshopV_term_supported W F l S i (P i) (a i)))
      (OpAlg.supported_mono (OpAlg.supported_gate π) (Set.singleton_subset_iff.mpr hπ))
  let left i := Ring.inverse (WorkshopV_bend W l S i)
  let center i := WorkshopV_raw W F i (P i) (a i)
  have htwo_one : TwoWay D.n (1 : D.script.R) :=
    ⟨isUnit_one, OpAlg.rat_one, by rw [Ring.inverse_one]; exact OpAlg.rat_one⟩
  have htwo_mul : ∀ {x y : D.script.R}, TwoWay D.n x → TwoWay D.n y → TwoWay D.n (x * y) :=
    fun hx hy => ⟨hx.1.mul hy.1, OpAlg.Rat.mul hx.2.1 hy.2.1, by
      rw [Ring.inverse_mul (.inl hx.1)]
      exact OpAlg.Rat.mul hy.2.2 hx.2.2⟩
  have htwo_bend : ∀ i, TwoWay D.n (WorkshopV_bend W l S i) := fun i =>
    ⟨WorkshopV_bend_unit W l S i, OpAlg.Good.rat (WorkshopV_bend_good W l S i),
      OpAlg.Good.rat (WorkshopV_bend_inv_good W l S i)⟩
  have htwo_inv_bend : ∀ i, TwoWay D.n (left i) := fun i => by
    have hu := WorkshopV_bend_unit W l S i
    have hi_eq : Ring.inverse (left i) = WorkshopV_bend W l S i := by
      have hlu := hu.ringInverse
      exact (hlu.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ hlu, Ring.inverse_mul_cancel _ hu])).symm
    exact ⟨hu.ringInverse, OpAlg.Good.rat (WorkshopV_bend_inv_good W l S i), by
      rw [hi_eq]; exact OpAlg.Good.rat (WorkshopV_bend_good W l S i)⟩
  have htwo_gate : TwoWay D.n (Op.gate π : D.script.R) := by
    have hgu : IsUnit (Op.gate π : D.script.R) :=
      ⟨⟨Op.gate π, Op.gate π⁻¹, by rw [← OpAlg.gate_mul, mul_inv_cancel, OpAlg.gate_one],
        by rw [← OpAlg.gate_mul, inv_mul_cancel, OpAlg.gate_one]⟩, rfl⟩
    have hgi : Ring.inverse (Op.gate π : D.script.R) = Op.gate π⁻¹ :=
      (hgu.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ hgu, ← OpAlg.gate_mul, mul_inv_cancel, OpAlg.gate_one])).symm
    exact ⟨hgu, OpAlg.Good.rat (OpAlg.good_gate π),
      by rw [hgi]; exact OpAlg.Good.rat (OpAlg.good_gate π⁻¹)⟩
  have hL : TwoWay D.n (OpAlg.run U left) := OpAlg.run_closed htwo_one htwo_mul htwo_inv_bend
  have hR : TwoWay D.n (OpAlg.run U (WorkshopV_bend W l S)) :=
    OpAlg.run_closed htwo_one htwo_mul htwo_bend
  refine eligible_of hs hL (htwo_mul hR htwo_gate) (C := OpAlg.run U center) ?_ ?_ ?_ ?_
  · exact OpAlg.run_closed OpAlg.rat_one OpAlg.Rat.mul (fun i => WorkshopV_raw_rat W F i (hP i) (a i))
  · exact OpAlg.run_closed OpAlg.pure_one OpAlg.pure_mul (fun i => WorkshopV_raw_pure W F i (P i) (a i))
  · exact OpAlg.run_closed (p := fun x : D.script.R => IsUnit x) isUnit_one
      (fun h1 h2 => IsUnit.mul h1 h2) (fun i => WorkshopV_raw_unit W F i (a i) (hP i))
  have h1 : OpAlg.run U (fun i => left i * center i) = OpAlg.run U left * OpAlg.run U center :=
    OpAlg.run_mul (wheel_ndV u) fun i j h =>
      OpAlg.inverseL (WorkshopV_raw_bend W F l S h.symm (P j) (a j)).symm
  have h2 : OpAlg.run U (fun i => left i * center i * WorkshopV_bend W l S i) =
      OpAlg.run U (fun i => left i * center i) * OpAlg.run U (WorkshopV_bend W l S) :=
    OpAlg.run_mul (wheel_ndV u) fun i j h =>
      (OpAlg.inverseL (WorkshopV_bend_bend W l S i j)).mul_left
        (WorkshopV_raw_bend W F l S h (P i) (a i))
  change OpAlg.run U (fun i => left i * center i * WorkshopV_bend W l S i) * Op.gate π =
    OpAlg.run U left * OpAlg.run U center * (OpAlg.run U (WorkshopV_bend W l S) * Op.gate π)
  rw [h2, h1, mul_assoc]

private def hidxPool (u : ParamV) (n : Hy ℕ) (s : ℝ) : HIdx (PoolV u n s) := by
  let sn := g_surj ℕ (germEquiv ℕ n)
  let s0 := sn.choose; let nv := sn.choose_spec.choose
  have hn : GermKit.g s0 nv = germEquiv ℕ n := sn.choose_spec.choose_spec
  have hPool : (PoolV u n s).token = GermKit.g s0 (fun k => PoolStdV u (nv k) s) := by
    rw [PoolV, Obj.token_ofToken, ← hn]; rfl
  have hF : (FintObj (PoolV u n s)).token = GermKit.g s0 (fun k => Fintype (PoolStdV u (nv k) s)) := by
    rw [FintObj, obj₁, Obj.token_ofToken, hPool]; exact G.map_g ..
  have hD : (DecEqObj (PoolV u n s)).token = GermKit.g s0 (fun k => DecidableEq (PoolStdV u (nv k) s)) := by
    rw [DecEqObj, obj₁, Obj.token_ofToken, hPool]; exact G.map_g ..
  let fv : ∀ k, Fintype (PoolStdV u (nv k) s) := fun k => by
    letI : ∀ i : pIndex u, Fintype (CoordV u (pLvl u i) (upDy ((nv k : ℝ) * pJScale u s i))) :=
      fun _ => inferInstance
    exact Pi.instFintype
  let dv : ∀ k, DecidableEq (PoolStdV u (nv k) s) := fun k => by
    letI : ∀ i : pIndex u, DecidableEq (CoordV u (pLvl u i) (upDy ((nv k : ℝ) * pJScale u s i))) :=
      fun _ => inferInstance
    exact Fintype.decidablePiFintype
  exact ⟨fromPayload _ (pay s0 fv) ((tok_pay ..).trans hF.symm),
    fromPayload _ (pay s0 dv) ((tok_pay ..).trans hD.symm)⟩

lemma WorkshopV_onPool (W : WorkshopV D s)
    (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)
    {P : pIndex u → D.arena.Zone} (hP : ∀ i, (F.table i).Site (P i))
    (σ : D.script.Br) :
    OnPort W.pool (WorkshopV_ride W F l S σ P (FactoryExt.quiet F)) := by
  letI : HIdx (PoolV u D.n s) := hidxPool u D.n s
  refine JetsExt.onPort_mul (OpAlg.run_closed JetsExt.onPort_one JetsExt.onPort_mul (fun i => ?_))
    (JetsExt.onPort_gate _)
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  have hpi : W.station i = hpSub W.pool (PoolV.port u D.n s i) := rfl
  apply JetsExt.onPort_larger (q' := PoolV.port u D.n s i)
  rw [← hpi, WorkshopV_term, WorkshopV_bend_inv_eq]
  refine JetsExt.onPort_mul (JetsExt.onPort_mul ⟨_, rfl⟩ (WorkshopV_raw_station W F i (hP i)))
    (WorkshopV_bend_station W l S i)

end Drive

lemma WorkshopV_idle (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M)
    (σ : D.script.Br)
    (hz : letI := D.nf; letI := D.gal; ∀ i, S.z i σ = D.arena.zero.zero) :
    letI := D.nf; letI := D.idx
    WorkshopV_hub W F l S σ = Op.gate ((permV D l σ)⁻¹) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  have hrun1 : OpAlg.run (wheelV u) (fun i => WorkshopV_term W F l S i (S.z i σ) (FactoryExt.quiet F i)) = 1 := by
    have heq : OpAlg.run (wheelV u) (fun i => WorkshopV_term W F l S i (S.z i σ) (FactoryExt.quiet F i)) =
        OpAlg.run (wheelV u) (fun _ => (1 : D.script.R)) :=
      OpAlg.run_congr fun i _ => by rw [hz i, WorkshopV_term_zero]
    rw [heq]
    exact OpAlg.run_closed (p := fun x : D.script.R => x = 1) rfl
      (fun a b => by rw [a, b, one_mul]) (fun _ => rfl)
  change OpAlg.run (wheelV u) (fun i => WorkshopV_term W F l S i (S.z i σ) (FactoryExt.quiet F i)) * _ = _
  rw [hrun1, one_mul]

lemma WorkshopV_clears (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (σ : D.script.Br) :
    letI := D.nf; letI := D.idx
    Clears D.n (s * u.X ^ 39) (WorkshopV_hub W F l S σ) := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  haveI : Fits D.S D.n := D.fits
  let f i := WorkshopV_term W F l S i (S.z i σ) (FactoryExt.quiet F i)
  have k (L : List (Fin (pCap u))) :
      Clears D.n ((L.length : ℝ) * (s / (pCap u : ℝ))) (OpAlg.run (L.map some) f) := by
    induction L with
    | nil =>
      rw [List.length_nil, Nat.cast_zero, zero_mul, List.map_nil, OpAlg.run_nil]
      exact JetsExt.clears_free (OpAlg.good_one (n := D.n)) (OpAlg.cost_one D.n)
    | cons i L ih =>
      rw [List.map_cons, OpAlg.run_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        show ((L.length : ℝ) + 1) * (s / (pCap u : ℝ)) =
          s / (pCap u : ℝ) + (L.length : ℝ) * (s / (pCap u : ℝ)) by ring]
      exact JetsExt.clears_mul (WorkshopV_term_clears W F l S (some i) σ) ih
  change Clears D.n (s * u.X ^ 39) (OpAlg.run (none :: (List.finRange (pCap u)).map some) f * _)
  rw [OpAlg.run_cons]
  refine JetsExt.clears_mono (JetsExt.clears_mul
    (JetsExt.clears_mul (WorkshopV_term_clears W F l S none σ) (k (List.finRange (pCap u))))
    (JetsExt.clears_free (OpAlg.good_gate _) (OpAlg.cost_gate D.n _))) ?_
  rw [shareV, List.length_finRange, add_zero, mul_div_cancel₀ _ (pCap_pos u).ne']
  have hX2 : (2 : ℝ) ≤ u.X := by
    have h1 : Real.exp 1e100 ≤ (u.t : ℝ) := u.base.t_big
    have h2 : (1 : ℝ) ≤ (u.t : ℝ) := le_trans (by
      have := Real.add_one_le_exp (1e100 : ℝ); linarith) h1
    have ht1 : 1 ≤ u.t := by exact_mod_cast h2
    change (2 : ℝ) ≤ ((2 ^ u.t : ℕ) : ℝ)
    exact_mod_cast (show 2 ≤ 2 ^ u.t from le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) ht1))
  have hXnn : 0 ≤ u.X ^ 38 := pow_nonneg (by linarith) 38
  have hXge : (1 : ℝ) ≤ u.X ^ 38 := one_le_pow₀ (by linarith)
  have hpow : u.X ^ 39 = u.X ^ 38 * u.X := by rw [pow_succ]
  have hstep : u.X ^ 38 + 1 ≤ u.X ^ 39 := by rw [hpow]; nlinarith
  calc s * u.X ^ 38 + s = s * (u.X ^ 38 + 1) := by ring
    _ ≤ s * u.X ^ 39 := mul_le_mul_of_nonneg_left hstep W.pos.le

/-! ## `Turn`: conjugating by the controlled shift -/

private lemma coeff_pure_eq_zero {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {X : Op S K G} (hp : X.Pure) {i j : S} {g : Hy G} (hne : g ≠ 1) :
    Op.coeff X i j g = 0 := by
  obtain ⟨j0, α0, _, _, mv0, hS0, _, _, hM0⟩ := op_repr1 X
  obtain ⟨ri, iv0, hiv0⟩ := exists_pay ((tok_payload i).trans hS0)
  obtain ⟨rj, jv0, hjv0⟩ := exists_pay ((tok_payload j).trans (hS0.trans (g_reidx ri α0).symm))
  obtain ⟨sg, gv0, hgv0⟩ := g_surj G (germEquiv G g)
  let w := rj.stage.joint sg
  let r1 := Reidx.grow (Stage.le_joint_left rj.stage sg)
  let r2 := Reidx.grow (Stage.le_joint_right rj.stage sg)
  let r := (ri.comp rj).comp r1
  have hSt := hS0.trans (g_reidx r α0).symm
  have hM := hM0.trans (pay_reidx r mv0).symm
  have hi : payload i = pay w (fun k => iv0 (rj (r1 k))) :=
    hiv0.symm.trans (pay_reidx (rj.comp r1) iv0).symm
  have hj : payload j = pay w (fun k => jv0 (r1 k)) :=
    hjv0.symm.trans (pay_reidx r1 jv0).symm
  have hg : germEquiv G g = GermKit.g w (fun k => gv0 (r2 k)) :=
    hgv0.symm.trans (g_reidx r2 gv0).symm
  have hg_ne : ∀ᶠ k in base w, gv0 (r2 k) ≠ 1 := by
    by_contra hnot
    have heq1 : ∀ᶠ k in base w, gv0 (r2 k) = 1 :=
      ((Ultrafilter.eventually_or (f := uf.map (trim w))).mp
        (Eventually.of_forall fun k => Classical.em _)).resolve_right hnot
    have h1 : g = germ w (fun _ => (1 : G)) :=
      (germEquiv G).injective (hg.trans (by
        have heq_g : GermKit.g w (fun k => gv0 (r2 k)) = GermKit.g w (fun _ => (1 : G)) :=
          geq.mpr heq1
        exact heq_g.trans (by simp [germ])))
    exact hne (h1.trans (germ_const w 1))
  have hsupp := (OpExt.supported_iff_pay {1} hSt hM).mp hp
  rw [OpAlg.coeff_eq_pay hSt hM hi hj hg, show (0 : Hy K) = germ w (fun _ => 0) from (germ_const w 0).symm]
  refine germ_eq_iff.mpr ((hsupp.and hg_ne).mono fun k ⟨hk, hgk⟩ => ?_)
  by_contra hnz
  exact hgk (hk (iv0 (rj (r1 k))) (jv0 (r1 k)) (gv0 (r2 k)) hnz)

private lemma hy_mul_inv_self {G : Type} [Group G] (a : Hy G) : a * a⁻¹ = 1 := by
  obtain ⟨s, av, hav⟩ := hy_single_germ a
  rw [← hav, show (germ s av)⁻¹ = germ s (fun k => (av k)⁻¹) from hyMap_germ Inv.inv s av,
    germ_mul, show (1 : Hy G) = germ s (fun _ => 1) from (germ_const s 1).symm]
  exact germ_eq_iff.mpr (Eventually.of_forall fun k => mul_inv_cancel (av k))

private lemma hy_inv_mul_self {G : Type} [Group G] (a : Hy G) : a⁻¹ * a = 1 := by
  obtain ⟨s, av, hav⟩ := hy_single_germ a
  rw [← hav, show (germ s av)⁻¹ = germ s (fun k => (av k)⁻¹) from hyMap_germ Inv.inv s av,
    germ_mul, show (1 : Hy G) = germ s (fun _ => 1) from (germ_const s 1).symm]
  exact germ_eq_iff.mpr (Eventually.of_forall fun k => inv_mul_cancel (av k))

private lemma hy_eq_of_mul_inv_eq_one {G : Type} [Group G] {a b : Hy G} (h : a * b⁻¹ = 1) : a = b := by
  obtain ⟨s1, av, hav⟩ := hy_single_germ a
  obtain ⟨s2, bv, hbv⟩ := hy_single_germ b
  let s := s1.joint s2
  let r1 := Reidx.grow (Stage.le_joint_left s1 s2)
  let r2 := Reidx.grow (Stage.le_joint_right s1 s2)
  have ha : a = germ s (fun k => av (r1 k)) := hav.symm.trans (germ_reidx r1 av).symm
  have hb : b = germ s (fun k => bv (r2 k)) := hbv.symm.trans (germ_reidx r2 bv).symm
  rw [ha, hb] at h ⊢
  rw [show (germ s (fun k => bv (r2 k)))⁻¹ = germ s (fun k => (bv (r2 k))⁻¹) from hyMap_germ Inv.inv s _,
    germ_mul, show (1 : Hy G) = germ s (fun _ => 1) from (germ_const s 1).symm] at h
  exact germ_eq_iff.mpr ((germ_eq_iff.mp h).mono fun k hk => eq_of_mul_inv_eq_one hk)

private lemma hy_eq_of_inv_mul_eq_one {G : Type} [Group G] {a b : Hy G} (h : a⁻¹ * b = 1) : a = b := by
  obtain ⟨s1, av, hav⟩ := hy_single_germ a
  obtain ⟨s2, bv, hbv⟩ := hy_single_germ b
  let s := s1.joint s2
  let r1 := Reidx.grow (Stage.le_joint_left s1 s2)
  let r2 := Reidx.grow (Stage.le_joint_right s1 s2)
  have ha : a = germ s (fun k => av (r1 k)) := hav.symm.trans (germ_reidx r1 av).symm
  have hb : b = germ s (fun k => bv (r2 k)) := hbv.symm.trans (germ_reidx r2 bv).symm
  rw [ha, hb] at h ⊢
  rw [show (germ s (fun k => av (r1 k)))⁻¹ = germ s (fun k => (av (r1 k))⁻¹) from hyMap_germ Inv.inv s _,
    germ_mul, show (1 : Hy G) = germ s (fun _ => 1) from (germ_const s 1).symm] at h
  exact germ_eq_iff.mpr ((germ_eq_iff.mp h).mono fun k hk => eq_of_inv_mul_eq_one hk)

private lemma shift_control {S : Obj.{0}} [HIdx S] [Nonempty S] {K G : Type} [Field K] [Group G]
    {X : Op S K G} (hp : X.Pure)
    {a b : Arr S (fixed G)}
    (h : ∀ i j g, Op.coeff X i j g ≠ 0 → a j = b i) :
    X * Op.control a = Op.control b * X := by
  refine OpAlg.op_ext fun i j g => ?_
  rw [OpAlg.coeff_mul_control, OpAlg.coeff_control_mul]
  by_cases e : a j = b i
  · rw [e]
    by_cases f : g = b i
    · rw [f, hy_mul_inv_self, hy_inv_mul_self]
    · have h1 : g * (b i)⁻¹ ≠ 1 := fun he => f (hy_eq_of_mul_inv_eq_one he)
      have h2 : (b i)⁻¹ * g ≠ 1 := fun he => f (hy_eq_of_inv_mul_eq_one he).symm
      rw [coeff_pure_eq_zero hp h1, coeff_pure_eq_zero hp h2]
  · have hx : ∀ g', Op.coeff X i j g' = 0 := fun g' =>
      by_contra fun ne => e (h i j g' ne)
    rw [hx, hx]

def WorkshopV_turn (W : WorkshopV D s) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) :
    letI := D.nf; letI := D.idx; D.script.R ≃+* D.script.R :=
  letI := D.nf; letI := D.gal; letI := D.idx
  let h := WorkshopV_bend_unit W l S i
  let u_b : D.script.Rˣ :=
    ⟨Ring.inverse (WorkshopV_bend W l S i), WorkshopV_bend W l S i,
      Ring.inverse_mul_cancel _ h, Ring.mul_inverse_cancel _ h⟩
  { toFun := fun X => u_b.val * X * u_b.inv
    invFun := fun X => u_b.inv * X * u_b.val
    left_inv := fun X => by
      simp only [mul_assoc, u_b.val_inv, mul_one]
      rw [← mul_assoc, u_b.inv_val, one_mul, mul_one]
    right_inv := fun X => by
      simp only [mul_assoc, u_b.inv_val, mul_one]
      rw [← mul_assoc, u_b.val_inv, one_mul, mul_one]
    map_mul' := fun X Y => by
      simp only [mul_assoc]
      congr 1; rw [← mul_assoc u_b.inv u_b.val, u_b.inv_val, one_mul]
    map_add' := fun X Y => by rw [mul_add, add_mul] }

lemma WorkshopV_turn_apply (W : WorkshopV D s) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u) (X : D.script.R) :
    letI := D.nf; letI := D.idx
    WorkshopV_turn W l S i X = Ring.inverse (WorkshopV_bend W l S i) * X * WorkshopV_bend W l S i :=
  rfl

lemma WorkshopV_turn_raw (W : WorkshopV D s)
    (F : letI := D.nf; letI := D.gal; Raw.Factory D.arena) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u)
    (P : letI := D.nf; letI := D.gal; D.arena.Zone)
    (a : letI := D.nf; letI := D.gal; FactoryExt.Path F i) :
    letI := D.nf; letI := D.idx
    WorkshopV_turn W l S i (WorkshopV_raw W F i P a) = WorkshopV_term W F l S i P a :=
  rfl

lemma WorkshopV_turn_testF (W : WorkshopV D s)
    (J : letI := D.nf; letI := D.gal; ArchKitV D.arena) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (t : pΓ u) :
    letI := D.nf; letI := D.gal; letI := D.idx
    letI : HIdx (StationV u D.n s none) := hidxStation u D.n s none
    WorkshopV_turn W l S none
      (Op.inflate (W.station none) (J.torOp (pLvl u none) (pJ u D.n s none) t)) =
      W.testF J l (S.β none) t := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (StationV u D.n s none) := hidxStation u D.n s none
  rw [WorkshopV_turn_apply, WorkshopV_bend_inv_eq, WorkshopV_bend, WorkshopV.testF,
    ArchKitV.torTest, ← OpAlg.inflate_mul, ← OpAlg.inflate_mul]
  rfl

lemma WorkshopV_turn_testO (W : WorkshopV D s)
    (J : letI := D.nf; letI := D.gal; ArchKitV D.arena) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : Fin (pCap u)) (axis : Fin u.dim) :
    letI := D.nf; letI := D.gal; letI := D.idx
    letI : HIdx (WheelIdx D s (some i)) := hidxBoth u D.n s (some i)
    WorkshopV_turn W l S (some i)
      (Op.inflate (W.both (some i)) (J.formalOp (pLvl u (some i)) (pJ u D.n s (some i)) (pK u D.n s) axis)) =
      W.testO J l i (S.β (some i)) axis := by
  letI := D.nf; letI := D.gal; letI := D.idx
  letI : HIdx (StationV u D.n s (some i)) := hidxStation u D.n s (some i)
  letI : HIdx (ProbeV u D.n s) := hidxProbe u D.n s
  letI : HIdx (WheelIdx D s (some i)) := hidxBoth u D.n s (some i)
  rw [WorkshopV_turn_apply, WorkshopV_bend_inv_eq, WorkshopV_bend, WorkshopV.testO,
    ArchKitV.formalTest, OpAlg.inflate_mul, OpAlg.inflate_mul,
    ← OpAlg.inflate_subport, ← OpAlg.inflate_subport, WorkshopV_both_fst]
  rfl

lemma WorkshopV_turn_overflow (W : WorkshopV D s) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u)
    {X : D.script.R} (h : OverflowV W X) :
    letI := D.nf; letI := D.idx; OverflowV W (WorkshopV_turn W l S i X) := by
  letI := D.nf; letI := D.gal; letI := D.idx
  obtain ⟨fn, hci, _⟩ := bend_control_fn W l S i
  obtain ⟨fn_inv, hci_inv, _⟩ := WorkshopV_twist_eq_control W i (SwitchV_gatesV S l i)⁻¹
  intro x y g he
  rw [WorkshopV_turn_apply, WorkshopV_bend_inv_eq, hci_inv, hci,
    OpAlg.coeff_mul_control, OpAlg.coeff_control_mul] at he
  exact h x y _ he

lemma WorkshopV_turn_shift (W : WorkshopV D s) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u)
    {X : D.script.R} (hp : letI := D.nf; letI := D.idx; X.Pure) (f : Gate)
    (h : letI := D.nf; letI := D.gal; letI := D.idx
      ∀ x y g, Op.coeff X x y g ≠ 0 →
        ∃ (st : Stage) (ax ay : Sample → pGrid u (pLvl u i)),
          hpFst (W.station i x) = germ st ax ∧
          hpFst (W.station i y) = germ st ay ∧
          ∀ᶠ r in base st, SwitchV_gatesV S l i (ay r) = SwitchV_gatesV S l i (ax r) * f) :
    letI := D.nf; letI := D.idx
    WorkshopV_turn W l S i X = X * Op.gate f := by
  letI := D.nf; letI := D.gal; letI := D.idx; letI := D.ne
  letI : HIdx (StationV u D.n s i) := hidxStation u D.n s i
  let sj := g_surj ℕ (germEquiv ℕ (pJ u D.n s i))
  let s0 := sj.choose; let jv0 := sj.choose_spec.choose
  have hj0 : GermKit.g s0 jv0 = germEquiv ℕ (pJ u D.n s i) := sj.choose_spec.choose_spec
  have h0t : (StationV u D.n s i).token =
      GermKit.g s0 (fun k => CoordV u (pLvl u i) (jv0 k)) :=
    j_tok_g u D.n s i ((germEquiv ℕ).injective (by simpa [germ] using hj0.symm))
  have hA0 : (Arr (StationV u D.n s i) (fixed Gate)).token =
      GermKit.g s0 (fun k => CoordV u (pLvl u i) (jv0 k) → Gate) := by
    rw [Arr, obj₂, Obj.token_ofToken, h0t, fixed_tok_g' Gate s0]; rfl
  let gfn : Arr (StationV u D.n s i) (fixed Gate) :=
    fromPayload _ (pay s0 (fun _ c => SwitchV_gatesV S l i c.1)) ((tok_pay ..).trans hA0.symm)
  obtain ⟨fn, hctrl, happ⟩ := inflate_control_eq (K := D.K) (W.station i) gfn
  obtain ⟨ji, αi, fvi, dvi, gv, hSi, hFi, hDi, hGi⟩ := arr_repr' fn
  let fn_f : Arr D.S (fixed Gate) :=
    fromPayload _ (pay ji (fun _ _ => f))
      ((tok_pay ..).trans (show (Arr D.S (fixed Gate)).token = GermKit.g ji (fun k => αi k → Gate) by
        rw [Arr, obj₂, Obj.token_ofToken, hSi, fixed_tok_g' Gate ji]; rfl).symm)
  let fn_bf : Arr D.S (fixed Gate) :=
    fromPayload _ (pay ji (fun k x => gv k x * f))
      ((tok_pay ..).trans (show (Arr D.S (fixed Gate)).token = GermKit.g ji (fun k => αi k → Gate) by
        rw [Arr, obj₂, Obj.token_ofToken, hSi, fixed_tok_g' Gate ji]; rfl).symm)
  have hAf : payload fn_f = pay ji (fun _ _ => f) := payload_fromPayload' _ _
  have hAbf : payload fn_bf = pay ji (fun k x => gv k x * f) := payload_fromPayload' _ _
  have hval_fn : ∀ (z : D.S) (st : Stage) (az : Sample → pGrid u (pLvl u i)),
      hpFst (W.station i z) = germ st az →
      ∃ (w : Stage) (hsw : st ≤ w),
        fn z = germ w (fun r => SwitchV_gatesV S l i (az ((Reidx.grow hsw) r))) := by
    intro z st az haz
    obtain ⟨rz0, cv, hcv⟩ := exists_pay ((tok_payload (W.station i z)).trans h0t)
    let w := rz0.stage.joint st
    let q1 := Reidx.grow (Stage.le_joint_left rz0.stage st)
    let hsw : st ≤ w := Stage.le_joint_right rz0.stage st
    let q2 := Reidx.grow hsw
    have hfnz : fn z = germ rz0.stage (fun r => SwitchV_gatesV S l i (cv r).1) := by
      rw [happ z]
      have hp_g : payload gfn = pay rz0.stage (fun k (c : CoordV u (pLvl u i) (jv0 (rz0 k))) =>
          SwitchV_gatesV S l i c.1) :=
        (payload_fromPayload' _ _).trans (pay_reidx rz0 _).symm
      exact fixed_val_germ (OpAlg.ieval_pay (h0t.trans (g_reidx rz0 _).symm)
        (fixed_tok_g' Gate rz0.stage) hp_g hcv.symm)
    have hfst : hpFst (W.station i z) = germ rz0.stage (fun r => (cv r).1) := by
      have hpay : payload (W.station i z) = pay rz0.stage cv := hcv.symm
      have h1 : (HFin (hyMap (fun m => m ^ (u.dim + 1)) (pJ u D.n s i))).token =
          GermKit.g rz0.stage (fun r => Fin (jv0 (rz0 r) ^ (u.dim + 1))) := by
        rw [HFin, Obj.token_ofToken,
          germEquiv_hyMap_g' (fun m => m ^ (u.dim + 1)) hj0, ← g_reidx rz0]; rfl
      have h2 : (HFin (pJ u D.n s i)).token = GermKit.g rz0.stage (fun r => Fin (jv0 (rz0 r))) := by
        rw [HFin, Obj.token_ofToken, ← hj0, ← g_reidx rz0]; rfl
      have hpad_t : (HPadV u.dim (pJ u D.n s i)).token =
          GermKit.g rz0.stage (fun r => Fin (jv0 (rz0 r) ^ (u.dim + 1)) × Fin (jv0 (rz0 r))) := by
        rw [HPadV, ProdObj, obj₂, Obj.token_ofToken, h1, h2]; rfl
      have hst_t := h0t.trans (g_reidx rz0 _).symm
      have hfst_p := JetsW3.hpFst_pay_at (fixed_tok_g' (pGrid u (pLvl u i)) rz0.stage) hpad_t
      exact fixed_val_germ (OpAlg.hp_apply_pay hst_t (fixed_tok_g' _ rz0.stage) hfst_p hpay)
    have heq_c : ∀ᶠ r in base w, (cv (q1 r)).1 = az (q2 r) :=
      germ_eq_iff.mp ((germ_reidx q1 _).trans (hfst.symm.trans (haz.trans (germ_reidx q2 az).symm)))
    refine ⟨w, hsw, hfnz.trans ((germ_reidx q1 _).symm.trans ?_)⟩
    exact germ_eq_iff.mpr (heq_c.mono fun r hr => by rw [hr])
  have hs : X * WorkshopV_bend W l S i = WorkshopV_bend W l S i * Op.gate f * X := by
    rw [show WorkshopV_bend W l S i = Op.control (K := D.K) fn from hctrl,
      ← OpAlg.control_const (K := D.K) f hSi fn_f hAf,
      ← OpAlg.control_mul fn fn_f hSi hFi hDi hGi hAf hAbf]
    refine shift_control hp fun x y g hne => ?_
    obtain ⟨st, ax, ay, hax, hay, heq⟩ := h x y g hne
    have hbf_val : fn_bf x = fn x * germ ji (fun _ => f) := by
      obtain ⟨rx, xv, hxv⟩ := exists_pay ((tok_payload x).trans hSi)
      have hf_eq : fn x = germ rx.stage (fun r => gv (rx r) (xv r)) :=
        fixed_val_germ (OpAlg.ieval_pay (hSi.trans (g_reidx rx αi).symm)
          (fixed_tok_g' Gate rx.stage) (hGi.trans (pay_reidx rx gv).symm) hxv.symm)
      have hbf_eq : fn_bf x = germ rx.stage (fun r => gv (rx r) (xv r) * f) :=
        fixed_val_germ (OpAlg.ieval_pay (hSi.trans (g_reidx rx αi).symm)
          (fixed_tok_g' Gate rx.stage) (hAbf.trans (pay_reidx rx _).symm) hxv.symm)
      rw [hbf_eq, hf_eq, (germ_const ji f).trans (germ_const rx.stage f).symm, germ_mul]
    obtain ⟨wx, hsx, hx_eq⟩ := hval_fn x st ax hax
    obtain ⟨wy, hsy, hy_eq⟩ := hval_fn y st ay hay
    rw [hbf_val, hx_eq, hy_eq]
    let ww := wx.joint wy
    let px := Reidx.grow (Stage.le_joint_left wx wy)
    let py := Reidx.grow (Stage.le_joint_right wx wy)
    let rw_x : Reidx st := (Reidx.grow hsx).comp px
    let rw_y : Reidx st := (Reidx.grow hsy).comp py
    have hxy : ∀ᶠ r in base ww, rw_x r = rw_y r := by
      change ∀ᶠ k in full, rw_x (trim ww k) = rw_y (trim ww k)
      exact (rw_x.eqv.and rw_y.eqv).mono fun k ⟨hx, hy⟩ => hx.trans hy.symm
    rw [← germ_reidx px, ← germ_reidx py, (germ_const ji f).trans (germ_const ww f).symm]
    change (germ ww fun k => SwitchV_gatesV S l i (ay ((Reidx.grow hsy).run (py.run k)))) =
      (germ ww fun k => SwitchV_gatesV S l i (ax ((Reidx.grow hsx).run (px.run k)))) * germ ww (fun _ => f)
    rw [germ_mul]
    exact germ_eq_iff.mpr ((((eventually_reidx_iff rw_x _).mpr heq).and hxy).mono fun r ⟨hr, he⟩ => by
      change _ = _ * _ at hr ⊢
      have h1 : Reidx.grow hsx (px r) = rw_x r := rfl
      have h2 : Reidx.grow hsy (py r) = rw_x r := he.symm
      rw [h1, h2, hr])
  rw [WorkshopV_turn_apply, mul_assoc, hs, mul_assoc, ← mul_assoc,
    Ring.inverse_mul_cancel _ (WorkshopV_bend_unit W l S i), one_mul,
    (OpAlg.pure_commute_gate hp f).eq]

lemma WorkshopV_turn_fixed (W : WorkshopV D s) (l : LayoutV u M)
    (S : letI := D.nf; letI := D.gal; SwitchV D.arena M) (i : pIndex u)
    {X : D.script.R} (hp : letI := D.nf; letI := D.idx; X.Pure)
    (h : letI := D.nf; letI := D.gal; letI := D.idx
      ∀ x y g, Op.coeff X x y g ≠ 0 → hpFst (W.station i x) = hpFst (W.station i y)) :
    letI := D.nf; letI := D.idx; WorkshopV_turn W l S i X = X := by
  letI := D.nf; letI := D.gal; letI := D.idx
  rw [WorkshopV_turn_shift W l S i hp 1, OpAlg.gate_one, mul_one]
  intro x y g he
  have hk := h x y g he
  obtain ⟨st, ax, hax⟩ := hy_single_germ (hpFst (W.station i x))
  exact ⟨st, ax, ax, hax.symm, hk.symm.trans hax.symm, Eventually.of_forall fun _ => by rw [mul_one]⟩

end JetsW3

end Conjectures.Bsd.ShaAvJetsComplete
