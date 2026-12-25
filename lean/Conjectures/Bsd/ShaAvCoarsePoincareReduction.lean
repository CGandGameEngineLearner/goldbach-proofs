import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvCoarsePoincareReduction.M03PoincareReduction

/-!
Proof of `Conjectures.Bsd.ShaAvCoarseV1.BlockPoincareReduction`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
`OAI/NumberTheory/ShaAV/Poincare/Reduction.lean` together with `OAI/NumberTheory/ShaAV/Line/Cube.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge

private def pvToL (X : Conjectures.Bsd.ShaAvCoarseV1.SAV.PV) :
    Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.PV :=
  { pts := X.pts
    ι := X.ι
    fin := X.fin
    ord := X.ord
    coord := X.coord
    coord_injective := X.coord_injective
    normalized := X.normalized
    cut := X.cut }

private def pvToG (X : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.PV) :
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
    Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.AV :=
  { toPV := pvToL X.toPV
    add := X.add
    irred := X.irred
    reg_add := X.reg_add
    reg_neg := X.reg_neg }

private def avToG (X : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.AV) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.AV :=
  { toPV := pvToG X.toPV
    add := X.add
    irred := X.irred
    reg_add := X.reg_add
    reg_neg := X.reg_neg }

private def actToL {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*}
    (A : Conjectures.Bsd.ShaAvCoarseV1.SAV.Action F X) :
    Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.Action F X :=
  { act := A.act
    act_one := A.act_one
    act_mul := A.act_mul }

private def actToG {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*}
    (A : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.Action F X) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.Action F X :=
  { act := A.act
    act_one := A.act_one
    act_mul := A.act_mul }

private def gactToL {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*} [AddCommGroup X]
    (A : Conjectures.Bsd.ShaAvCoarseV1.SAV.GAction F X) :
    Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.GAction F X :=
  { toAction := actToL A.toAction
    act_add := A.act_add }

private def gactToG {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*} [AddCommGroup X]
    (A : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.GAction F X) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.GAction F X :=
  { toAction := actToG A.toAction
    act_add := A.act_add }

private def twistToL {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*} [AddCommGroup X]
    {A : Conjectures.Bsd.ShaAvCoarseV1.SAV.GAction F X}
    (T : Conjectures.Bsd.ShaAvCoarseV1.SAV.Twist A) :
    Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.Twist (gactToL A) :=
  { toAction := actToL T.toAction
    act_add_auto := T.act_add_auto
    smooth_zero := T.smooth_zero
    ctr := T.ctr
    cov := T.cov
    defined_ctr := T.defined_ctr }

private def twistToG {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*} [AddCommGroup X]
    {A : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.GAction F X}
    (T : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.Twist A) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.Twist (gactToG A) :=
  { toAction := actToG T.toAction
    act_add_auto := T.act_add_auto
    smooth_zero := T.smooth_zero
    ctr := T.ctr
    cov := T.cov
    defined_ctr := T.defined_ctr }

private theorem unbounded_toG {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*} [AddCommGroup X]
    {A : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.GAction F X}
    (h : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.GAction.Unbounded A) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.GAction.Unbounded (gactToG A) := fun n =>
  let ⟨T, hT⟩ := h n
  ⟨twistToG T, hT⟩

private theorem unbounded_toL {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} {X : Type*} [AddCommGroup X]
    {A : Conjectures.Bsd.ShaAvCoarseV1.SAV.GAction F X}
    (h : Conjectures.Bsd.ShaAvCoarseV1.SAV.GAction.Unbounded A) :
    Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.GAction.Unbounded (gactToL A) := fun n =>
  let ⟨T, hT⟩ := h n
  ⟨twistToL T, hT⟩

private theorem pv_stable_toG {X : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.PV}
    {g : Conjectures.Bsd.ShaAvCoarseV1.AutC} (h : X.Stable g) : (pvToG X).Stable g :=
  ⟨h.coord_act, h.coord_act_inv⟩

private theorem pv_stable_toL {X : Conjectures.Bsd.ShaAvCoarseV1.SAV.PV}
    {g : Conjectures.Bsd.ShaAvCoarseV1.AutC} (h : X.Stable g) : (pvToL X).Stable g :=
  ⟨h.coord_act, h.coord_act_inv⟩

private theorem av_stable_toG {X : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.AV}
    {g : Conjectures.Bsd.ShaAvCoarseV1.AutC} (h : X.Stable g) : (avToG X).Stable g :=
  ⟨pv_stable_toG h.toStable, h.act_add⟩

private theorem av_stable_toL {X : Conjectures.Bsd.ShaAvCoarseV1.SAV.AV}
    {g : Conjectures.Bsd.ShaAvCoarseV1.AutC} (h : X.Stable g) : (avToL X).Stable g :=
  ⟨pv_stable_toL h.toStable, h.act_add⟩

private theorem av_def_toG {X : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.AV}
    {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} (d : X.Defined F) : (avToG X).Defined F :=
  fun _ hg => av_stable_toG (d hg)

private theorem av_def_toL {X : Conjectures.Bsd.ShaAvCoarseV1.SAV.AV}
    {F : Conjectures.Bsd.ShaAvCoarseV1.Amb} (d : X.Defined F) : (avToL X).Defined F :=
  fun _ hg => av_stable_toL (d hg)

private theorem lawData_iff (X : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.AV) :
    (∃ D : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.AV.LawData X, D.Valid X) ↔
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

private theorem std_toG {X : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.AV}
    (h : X.Standard) : (avToG X).Standard :=
  ⟨h.full, (lawData_iff X).mp h.exists_laws⟩

private theorem simple_toG {X : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.AV}
    (h : X.Simple) : (avToG X).Simple :=
  ⟨h.nontrivial, h.finite⟩

end Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge

theorem Conjectures.Bsd.ShaAvCoarsePoincareReduction : (Conjectures.Bsd.ShaAvCoarseV1.BlockPoincareReduction) := by
  intro hT hR hNSB
  letI : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.PV.CubeLaw :=
    Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.PV.cubeLaw
  haveI : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.TorusKit :=
    ⟨fun X => hT.torus (Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.avToG X)⟩
  haveI : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.ReembedKit :=
    ⟨fun X => by
      obtain ⟨Y, e, h1, h2, hstd, hact⟩ :=
        hR.reembed (Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.avToG X)
      exact ⟨Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.avToL Y, e, h1, h2,
        ⟨hstd.full, (Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.lawData_iff
          (Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.avToL Y)).mpr hstd.exists_laws⟩,
        fun g hg =>
          let ⟨hY, hE⟩ := hact g (Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.av_stable_toG hg)
          ⟨Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.av_stable_toL hY, hE⟩⟩⟩
  haveI : Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.NoSimpleBad :=
    ⟨fun X hS hStd F hF d hu => by
      letI := Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.simple_toG hS
      letI := Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.std_toG hStd
      exact @hNSB.ok (Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.avToG X) _ _ F hF
        (Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.av_def_toG d)
        (Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.unbounded_toG hu)⟩
  refine ⟨fun X F hF d hu => ?_⟩
  letI : AddCommGroup X.pts := X.add
  exact @Conjectures.Bsd.ShaAvCoarsePoincareReduction.SAV.NoBad.ok _
    (Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.avToL X) F hF
    (Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.av_def_toL d)
    (Conjectures.Bsd.ShaAvCoarsePoincareReduction.Bridge.unbounded_toL hu)
