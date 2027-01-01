import Conjectures.Bsd.S3P761CommonSupply.M12OriBasis
import Conjectures.Bsd.S3P761CommonSupply.M14EPolyWeight

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/Orientation/Syn/Compose.lean (contraction & trace identification). -/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupplyAux.Ori

open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedEcTower (Color)
open Conjectures.Bsd.SeedC03 (HMat QMat QRow)
open Conjectures.Bsd.C06StageSig (Face Shape)
open Conjectures.Bsd.RadcomMegaC04C06.Eul
  (DiffOp PolyShell ux bra ux_sub ux_neg ux_on bra_on)
open Conjectures.Bsd.S3P761CommonSupplyAux.OriFace
open Conjectures.Bsd.S3P761CommonSupplyAux.Loop
open Moves Shapes

section Compose
variable {κ : Type*} [Deck κ] {P : Page κ} {x y u w z : Tile κ}

private abbrev rowA (x : Tile κ) : QRow ℕ := Pick.a.row x.face
private abbrev rowB (x : Tile κ) : QRow ℕ := Pick.b.row x.face
private abbrev joinRow (x y : Tile κ) : QRow ℕ := rowA x - rowB y

private lemma colsA (x : Tile κ) : (rowA x).Cols x.supp := Pick.a.cols _
private lemma colsB (x : Tile κ) : (rowB x).Cols x.supp := Pick.b.cols _

private lemma cols_mono {r : QRow ℕ} {s t : Finset ℕ} (hr : r.Cols s) (hst : s ⊆ t) :
    r.Cols t := fun _ _ h => hst (hr h)

lemma compose_hit (h : Skeleton P) (dxy : Disjoint x.supp y.supp)
    (hw : (P [x, y]).Weight x.supp 2) (i j k : Pick) :
    ((ux (i.row x.face) * ux (j.row x.face - k.row y.face)) • P [x, y]) 0 = 1 := by
  have p : Pattern [x, y] := by simp [dxy]
  rw [ux_sub, mul_add, mul_add, add_smul, add_smul,
    Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply,
    Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply]
  have ci := i.cols x.face
  have cj := j.cols x.face
  have ck := k.cols y.face
  rw [hw.op_at_zero (.mul (.ux_in ci) (.ux_in cj)) (by decide),
      hw.op_at_zero (.mul (.ux_in ci) (.bra_left cj ck dxy.symm)) (by decide),
      zero_add, add_zero]
  have t := h.split_eval (x := [x]) (y := [y]) p
    (ux_on (by simpa using ci)) (ux_on (by simpa using ck))
  rw [h.ux_pick, h.ux_pick, one_mul] at t
  exact t

lemma compose_peel (p : Pattern [x, y, u, w])
    (wt : (P [x, y, u, w]).Weight x.supp 2)
    {A : DiffOp (HMat ℕ)} (hw : A.Weight x.supp 1) :
    (A • ux (joinRow x y) • P [x, y, u, w]) 0 =
      ((A * bra (rowA x) (rowB y)) • P [x, y, u, w]) 0 := by
  have dxy : Disjoint x.supp y.supp := by simp at p; exact p.1.1
  rw [← mul_smul, joinRow, ux_sub, mul_add, mul_add, add_smul, add_smul,
      Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply,
      Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply,
      wt.op_at_zero (hw.mul (.ux_in (colsA x))) (by decide),
      wt.op_at_zero (hw.mul ((ux_on (colsB y)).weight dxy.symm)) (by decide),
      zero_add, zero_add]

lemma trace_contract (h : Skeleton P)
    (p : Pattern [x, y, u, w]) (p' : Pattern [z, u, w])
    (wt : (P [x, y, u, w]).Weight x.supp 2)
    (za : z.face.a = y.face.a) (zb : z.face.b = x.face.b)
    (eq : ∀ W, W.On (foot [z, u, w]) →
      P [z, u, w] W = (ux (joinRow x y) • P [x, y, u, w]) W) :
    trace P [fwd z.kind, rv (fwd u.kind), rv (fwd w.kind)] =
      trace P [fwd x.kind, fwd y.kind, rv (fwd u.kind), rv (fwd w.kind)] := by
  have hA : rowA z = rowA y := by simp [rowA, za]
  have hB : rowB z = rowB x := by simp [rowB, zb]
  have support :
      (bra (rowB w) (rowB z) * (bra (rowA z) (rowA u) * bra (rowB u) (rowA w))).On
        (foot [z, u, w]) :=
    let zz : z.supp ⊆ foot [z, u, w] := supp_subset (by simp)
    let uu : u.supp ⊆ foot [z, u, w] := supp_subset (by simp)
    let ww : w.supp ⊆ foot [z, u, w] := supp_subset (by simp)
    (bra_on (cols_mono (colsB w) ww) (cols_mono (colsB z) zz)).mul
      ((bra_on (cols_mono (colsA z) zz) (cols_mono (colsA u) uu)).mul
        (bra_on (cols_mono (colsB u) uu) (cols_mono (colsA w) ww)))
  have hwt :
      (bra (rowB w) (rowB x) * (bra (rowA y) (rowA u) * bra (rowB u) (rowA w))).Weight
        x.supp 1 :=
    let dd := (pattern_cons.mp p).1.symm
    let yy : y.supp ⊆ foot [y, u, w] := supp_subset (by simp)
    let uu : u.supp ⊆ foot [y, u, w] := supp_subset (by simp)
    let ww : w.supp ⊆ foot [y, u, w] := supp_subset (by simp)
    DiffOp.Weight.mul (.bra_right (cols_mono (colsB w) ww) (colsB x) dd)
      (((bra_on (cols_mono (colsA y) yy) (cols_mono (colsA u) uu)).mul
        (bra_on (cols_mono (colsB u) uu) (cols_mono (colsA w) ww))).weight dd)
  have hz0 : (0 : HMat ℕ).On (foot [z, u, w]) :=
    ⟨fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩
  refine (h.trace_three (fwd z) (rv (fwd u)) (rv (fwd w)) p').trans
    (Eq.trans ?_ (h.trace_four (fwd x) (fwd y) (rv (fwd u)) (rv (fwd w)) p).symm)
  apply congrArg Neg.neg
  refine (Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.op_eq_on eq support hz0).trans ?_
  rw [hA, hB, compose_peel p wt hwt, mul_assoc, mul_comm (_ * _) (bra (rowA x) (rowB y))]
  rfl

lemma identify_contract {cp : Compass κ} (h : LivePage P cp)
    {c d : Color} {x y z : Move κ}
    (w : Walk d [x, y] c) (wz : Walk d [z] c)
    (hn : ‖cp.val P x * cp.val P y‖ = 1)
    (he : trace P [z, rv y, rv x] = trace P [x, y, rv y, rv x]) :
    cp.val P z = cp.val P x * cp.val P y := by
  have i := h.alive.eval_inner w wz
  have j := h.alive.eval_inner w w
  have hcyc1 : trace P (rev [x, y] ++ [z]) = trace P [z, rv y, rv x] := by
    simpa [rev] using h.trace_cyc [rv y, rv x] [z]
  have hcyc2 : trace P (rev [x, y] ++ [x, y]) = trace P [x, y, rv y, rv x] := by
    simpa [rev] using h.trace_cyc [rv y, rv x] [x, y]
  rw [hcyc1] at i
  rw [hcyc2] at j
  have hi : ⟪cp.val P x * cp.val P y, cp.val P z⟫ = trace P [z, rv y, rv x] / 2 := by
    simpa [Compass.val] using i
  have hj : ⟪cp.val P x * cp.val P y, cp.val P x * cp.val P y⟫ =
      trace P [x, y, rv y, rv x] / 2 := by
    simpa [Compass.val] using j
  rw [real_inner_self_eq_norm_sq, hn, one_pow] at hj
  rw [he] at hi
  apply h.saturated hn.le
  rw [real_inner_comm]
  exact hi.trans hj.symm

end Compose
end Conjectures.Bsd.S3P761CommonSupplyAux.Ori
