import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M05PoincareDescent

/-!
Proof of `Conjectures.Bsd.ShaAvCoarseV1.BlockPoincareDescent`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
`OAI/NumberTheory/ShaAV/Descent/Proof.lean` and its transitive closure
(excluding unused `EC.Atlas` / `StrongArtin.Arithmetic` / `Mist.Tactic`).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge

private def pvToL (X : Conjectures.Bsd.ShaAvCoarseV1.SAV.PV) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.PV :=
  { pts := X.pts
    ι := X.ι
    fin := X.fin
    ord := X.ord
    coord := X.coord
    coord_injective := X.coord_injective
    normalized := X.normalized
    cut := X.cut }

private def pvToG (X : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.PV) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.PV :=
  { pts := X.pts
    ι := X.ι
    fin := X.fin
    ord := X.ord
    coord := X.coord
    coord_injective := X.coord_injective
    normalized := X.normalized
    cut := X.cut }

private def avToL (X : Conjectures.Bsd.ShaAvCoarseV1.SAV.AV) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV :=
  { toPV := pvToL X.toPV
    add := X.add
    irred := X.irred
    reg_add := X.reg_add
    reg_neg := X.reg_neg }

private def avToG (X : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.AV :=
  { toPV := pvToG X.toPV
    add := X.add
    irred := X.irred
    reg_add := X.reg_add
    reg_neg := X.reg_neg }

private def actToL {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*}
    (A : Conjectures.Bsd.ShaAvCoarseV1.SAV.Action F X) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Action F X :=
  { act := A.act
    act_one := A.act_one
    act_mul := A.act_mul }

private def actToG {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*}
    (A : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Action F X) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.Action F X :=
  { act := A.act
    act_one := A.act_one
    act_mul := A.act_mul }

private def gactToL {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*} [AddCommGroup X]
    (A : Conjectures.Bsd.ShaAvCoarseV1.SAV.GAction F X) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.GAction F X :=
  { toAction := actToL A.toAction
    act_add := A.act_add }

private def gactToG {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*} [AddCommGroup X]
    (A : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.GAction F X) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.GAction F X :=
  { toAction := actToG A.toAction
    act_add := A.act_add }

private def twistToG {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*} [AddCommGroup X]
    {A : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.GAction F X}
    (T : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Twist A) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.Twist (gactToG A) :=
  { toAction := actToG T.toAction
    act_add_auto := T.act_add_auto
    smooth_zero := T.smooth_zero
    ctr := T.ctr
    cov := T.cov
    defined_ctr := T.defined_ctr }

private theorem unbounded_toG {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*} [AddCommGroup X]
    {A : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.GAction F X}
    (h : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.GAction.Unbounded A) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.GAction.Unbounded (gactToG A) := fun n =>
  let ⟨T, hT⟩ := h n
  ⟨twistToG T, hT⟩

private theorem pv_stable_toG {X : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.PV}
    {g : Conjectures.Bsd.ShaAvCoarseV1.AutC} (h : X.Stable g) : (pvToG X).Stable g :=
  ⟨h.coord_act, h.coord_act_inv⟩

private theorem pv_stable_toL {X : Conjectures.Bsd.ShaAvCoarseV1.SAV.PV}
    {g : Conjectures.Bsd.ShaAvCoarseV1.AutC} (h : X.Stable g) : (pvToL X).Stable g :=
  ⟨h.coord_act, h.coord_act_inv⟩

private theorem av_stable_toG {X : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV}
    {g : Conjectures.Bsd.ShaAvCoarseV1.AutC} (h : X.Stable g) : (avToG X).Stable g :=
  ⟨pv_stable_toG h.toStable, h.act_add⟩

private theorem av_stable_toL {X : Conjectures.Bsd.ShaAvCoarseV1.SAV.AV}
    {g : Conjectures.Bsd.ShaAvCoarseV1.AutC} (h : X.Stable g) : (avToL X).Stable g :=
  ⟨pv_stable_toL h.toStable, h.act_add⟩

private theorem av_def_toG {X : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV}
    {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} (d : X.Defined F) : (avToG X).Defined F :=
  fun _ hg => av_stable_toG (d hg)

private theorem lawData_iff (X : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV) :
    (∃ D : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.LawData X, D.Valid X) ↔
    (∃ D : Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.LawData (avToG X), D.Valid (avToG X)) := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨⟨D.normer, D.para, D.mulPoly, D.addPoly⟩,
      ⟨hD.normer_ne_zero, hD.normer_zero, hD.para_ne_zero, hD.para_zero_right,
       hD.para_zero_left, hD.para_self, hD.normer_mul, hD.para_zsmul,
       hD.mulPoly_homogeneous, hD.mulPoly_eval, hD.addPoly_homogeneous,
       hD.addPoly_eval,
       fun g hg => hD.normer_act g (av_stable_toL hg),
       fun g hg => hD.para_act g (av_stable_toL hg),
       fun g hg => hD.mulPoly_map g (av_stable_toL hg),
       fun g hg => hD.addPoly_map g (av_stable_toL hg)⟩⟩
  · rintro ⟨D, hD⟩
    refine ⟨⟨D.normer, D.para, D.mulPoly, D.addPoly⟩,
      ⟨hD.normer_ne_zero, hD.normer_zero, hD.para_ne_zero, hD.para_zero_right,
       hD.para_zero_left, hD.para_self, hD.normer_mul, hD.para_zsmul,
       hD.mulPoly_homogeneous, hD.mulPoly_eval, hD.addPoly_homogeneous,
       hD.addPoly_eval,
       fun g hg => hD.normer_act g (av_stable_toG hg),
       fun g hg => hD.para_act g (av_stable_toG hg),
       fun g hg => hD.mulPoly_map g (av_stable_toG hg),
       fun g hg => hD.addPoly_map g (av_stable_toG hg)⟩⟩

private def abVarToG {k : Type} [Field k]
    (A : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AbVar k) :
    Conjectures.Bsd.PatchShaFaithful.SAV.AbVar k :=
  { sch := A.sch
    proper := A.proper
    integral := A.integral
    group := A.group }

private abbrev abVarToL {k : Type} [Field k]
    (A : Conjectures.Bsd.PatchShaFaithful.SAV.AbVar k) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AbVar k :=
  { sch := A.sch
    proper := A.proper
    integral := A.integral
    group := A.group }

private abbrev liftToL {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L]
    (f : Conjectures.Bsd.PatchShaFaithful.SAV.Lift k K L) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Lift k K L :=
  { base := f.base
    top := f.top
    comm := f.comm }

private def slackToL (c : Conjectures.Bsd.ShaAvCoarseV1.Slack) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Slack :=
  { toFun := c.toFun
    one_le' := c.one_le'
    wact' := c.wact'
    cofinite' := c.cofinite' }

set_option maxHeartbeats 600000 in
private theorem sha_mem_transfer {k : Type} [Field k] [NumberField k]
    (A : Conjectures.Bsd.PatchShaFaithful.SAV.AbVar k)
    (K : Type) [Field K] [NumberField K] [Algebra k K]
    (x : A.H1 K) (hx : x ∈ A.Sha K) :
    (show (abVarToL A).H1 K from x) ∈ (abVarToL A).Sha K := by
  letI := A.h1AddCommGroup K
  letI : ∀ v : Conjectures.Bsd.PatchShaFaithful.SAV.Place K, AddCommGroup
      (letI := v.normedField.toField; letI := v.algebra (k := k); A.H1 v.Completion) :=
    fun v =>
      letI := v.normedField.toField
      letI := v.algebra (k := k)
      A.h1AddCommGroup v.Completion
  have hker : A.localization K x = 0 := hx
  change (show (abVarToL A).H1 K from x) ∈ ((abVarToL A).localization K).ker
  rw [AddMonoidHom.mem_ker]
  funext v
  cases v with
  | infinite w =>
    let vp : Conjectures.Bsd.PatchShaFaithful.SAV.Place K := .infinite w
    let vl : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Place K := .infinite w
    letI : Field vp.Completion := vp.normedField.toField
    letI : Algebra k vp.Completion := vp.algebra (k := k)
    have h1 : A.res (vp.lift k) x = 0 := congrFun hker vp
    let lp := vp.lift k
    let ll := vl.lift k
    have hbase : ll.base =
        (⟨lp.base, lp.top, lp.comm⟩ :
          Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Lift k K vp.Completion).base :=
      AlgHom.ext fun _ => rfl
    have heq := DFunLike.congr_fun
      (Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AbVar.res_eq
        (abVarToL A) ll ⟨lp.base, lp.top, lp.comm⟩ hbase) x
    exact heq.trans h1
  | finite w =>
    let vp : Conjectures.Bsd.PatchShaFaithful.SAV.Place K := .finite w
    let vl : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Place K := .finite w
    letI : Field vp.Completion := vp.normedField.toField
    letI : Algebra k vp.Completion := vp.algebra (k := k)
    have h1 : A.res (vp.lift k) x = 0 := congrFun hker vp
    let lp := vp.lift k
    let ll := vl.lift k
    have hbase : ll.base =
        (⟨lp.base, lp.top, lp.comm⟩ :
          Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Lift k K vp.Completion).base :=
      AlgHom.ext fun _ => rfl
    have heq := DFunLike.congr_fun
      (Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AbVar.res_eq
        (abVarToL A) ll ⟨lp.base, lp.top, lp.comm⟩ hbase) x
    exact heq.trans h1

end Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge

theorem Conjectures.Bsd.ShaAvCoarsePoincareDescent :
    (Conjectures.Bsd.ShaAvCoarseV1.BlockPoincareDescent) := by
  intro hM hNB hT hMet hR
  haveI : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.HasProjectiveModel :=
    ⟨fun A _ => by
      obtain ⟨X, e, he⟩ := hM.exists_model
        (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.abVarToG A)
      exact ⟨Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.avToL X, e, he⟩⟩
  haveI : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.NoBad :=
    ⟨fun X F hF d hu =>
      @hNB.ok (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.avToG X) F hF
        (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.av_def_toG d)
        (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.unbounded_toG hu)⟩
  haveI : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.TorusKit :=
    ⟨fun X => hT.torus (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.avToG X)⟩
  haveI : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.MetricKit :=
    ⟨fun X hStd hAlg => by
      haveI : (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.avToG X).Standard :=
        ⟨hStd.full,
          (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.lawData_iff X).mp hStd.exists_laws⟩
      haveI : (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.avToG X).Algebraic :=
        let ⟨F, hF, d⟩ := hAlg.exists_defined
        ⟨F, hF, Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.av_def_toG d⟩
      obtain ⟨c, hc⟩ := hMet.exists_laws
        (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.avToG X)
      refine ⟨Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.slackToL c, fun w => ?_⟩
      obtain ⟨wt, hwt⟩ := hc w
      refine ⟨wt,
        ⟨hwt.one_le, hwt.pos, hwt.zero, hwt.upper, hwt.lower,
         hwt.normer, hwt.para,
         (by
           intro hU x y h
           letI : Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v := ⟨fun a b => hU.na a b⟩
           exact hwt.const x y h),
         hwt.dup, hwt.addPoly, hwt.add,
         (by
           intro hU hc1 n hn x hx
           letI : Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v := ⟨fun a b => hU.na a b⟩
           exact hwt.nsmul hc1 n hn x hx),
         (by
           intro hU hc1 n hn x hx
           letI : Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v := ⟨fun a b => hU.na a b⟩
           exact hwt.surj hc1 n hn x hx)⟩⟩⟩
  haveI : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.ReembedKit :=
    ⟨fun X => by
      obtain ⟨Y, e, h1, h2, hstd, hact⟩ :=
        hR.reembed (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.avToG X)
      exact ⟨Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.avToL Y, e, h1, h2,
        ⟨hstd.full,
          (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.lawData_iff
            (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.avToL Y)).mpr hstd.exists_laws⟩,
        fun g hg =>
          let ⟨hY, hE⟩ :=
            hact g (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.av_stable_toG hg)
          ⟨Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.av_stable_toL hY, hE⟩⟩⟩
  intro k _ _ A K _ _ _
  haveI hfin : Finite
      ((Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.abVarToL A).Sha K) :=
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.ShaFinite.finite
      (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.abVarToL A) K
  let f : A.Sha K → (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.abVarToL A).Sha K :=
    fun x => ⟨x.val, Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.sha_mem_transfer A K x.val x.property⟩
  exact Finite.of_injective f fun x y h => Subtype.ext (congrArg (fun z : (Conjectures.Bsd.ShaAvCoarsePoincareDescent.Bridge.abVarToL A).Sha K => z.val) h)
