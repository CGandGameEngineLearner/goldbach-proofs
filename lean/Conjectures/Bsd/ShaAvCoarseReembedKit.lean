import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvCoarseReembedKit.M03ReembedProof

/-!
Proof of `Conjectures.Bsd.ShaAvCoarseV1.Block1ReembedKit`.

Mechanically ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/ShaAV/Line/{Cube,StandardProof,ReembedProof}.lean` and transitive closure.
-/

namespace Conjectures.Bsd.ShaAvCoarseReembedKit.Bridge

private def pvToL (X : Conjectures.Bsd.ShaAvCoarseV1.SAV.PV) :
    Conjectures.Bsd.ShaAvCoarseReembedKit.SAV.PV :=
  { pts := X.pts
    ι := X.ι
    fin := X.fin
    ord := X.ord
    coord := X.coord
    coord_injective := X.coord_injective
    normalized := X.normalized
    cut := X.cut }

private def pvToG (X : Conjectures.Bsd.ShaAvCoarseReembedKit.SAV.PV) :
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
    Conjectures.Bsd.ShaAvCoarseReembedKit.SAV.AV :=
  { toPV := pvToL X.toPV
    add := X.add
    irred := X.irred
    reg_add := X.reg_add
    reg_neg := X.reg_neg }

private def avToG (X : Conjectures.Bsd.ShaAvCoarseReembedKit.SAV.AV) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.AV :=
  { toPV := pvToG X.toPV
    add := X.add
    irred := X.irred
    reg_add := X.reg_add
    reg_neg := X.reg_neg }

private theorem lawData_toG (X : Conjectures.Bsd.ShaAvCoarseReembedKit.SAV.AV)
    (D : Conjectures.Bsd.ShaAvCoarseReembedKit.SAV.AV.LawData X) (hD : D.Valid X) :
    ∃ DG : Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.LawData (avToG X), DG.Valid (avToG X) :=
  ⟨⟨D.normer, D.para, D.mulPoly, D.addPoly⟩,
    ⟨hD.normer_ne_zero, hD.normer_zero, hD.para_ne_zero, hD.para_zero_right,
     hD.para_zero_left, hD.para_self, hD.normer_mul, hD.para_zsmul,
     hD.mulPoly_homogeneous, hD.mulPoly_eval, hD.addPoly_homogeneous,
     hD.addPoly_eval,
     fun g hg => hD.normer_act g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩,
     fun g hg => hD.para_act g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩,
     fun g hg => hD.mulPoly_map g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩,
     fun g hg => hD.addPoly_map g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩⟩⟩

private theorem std_toG {X : Conjectures.Bsd.ShaAvCoarseReembedKit.SAV.AV}
    (h : X.Standard) : (avToG X).Standard :=
  let ⟨D, hD⟩ := h.exists_laws
  ⟨h.full, lawData_toG X D hD⟩

private theorem buildReembedKit : Conjectures.Bsd.ShaAvCoarseV1.SAV.ReembedKit where
  reembed X := by
    let : Conjectures.Bsd.ShaAvCoarseReembedKit.SAV.PV.CubeLaw :=
      Conjectures.Bsd.ShaAvCoarseReembedKit.SAV.PV.cubeLaw
    let rk : Conjectures.Bsd.ShaAvCoarseReembedKit.SAV.ReembedKit :=
      Conjectures.Bsd.ShaAvCoarseReembedKit.SAV.reembedKit
        Conjectures.Bsd.ShaAvCoarseReembedKit.SAV.AV.standard
    obtain ⟨Y, e, hgo, hback, hstd, heq⟩ := rk.reembed (avToL X)
    refine ⟨avToG Y, e, hgo, hback, std_toG hstd, ?_⟩
    intro g hg
    obtain ⟨hy, hcomm⟩ := heq g ⟨⟨hg.coord_act, hg.coord_act_inv⟩, hg.act_add⟩
    exact ⟨⟨⟨hy.coord_act, hy.coord_act_inv⟩, hy.act_add⟩, hcomm⟩

end Conjectures.Bsd.ShaAvCoarseReembedKit.Bridge

theorem Conjectures.Bsd.ShaAvCoarseReembedKit : (Conjectures.Bsd.ShaAvCoarseV1.Block1ReembedKit) :=
  Conjectures.Bsd.ShaAvCoarseReembedKit.Bridge.buildReembedKit
