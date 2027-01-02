import Conjectures.Bsd.S3P761CommonSupply.M12OriBasis
import Conjectures.Bsd.S3P761CommonSupply.M14EPolyWeight
import Conjectures.Bsd.S3P761CommonSupply.M18OriStepGap

/-!
# Pair calculus and gap criteria on a skeleton

Ported from `RADCOM/C06/Orientation/Skeleton/Pair.lean` and
`RADCOM/C06/Orientation/Skeleton/Gap.lean`.
-/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupplyAux.Ori

open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedC03 (HMat QMat QRow)
open Conjectures.Bsd.SeedC04 (qi)
open Conjectures.Bsd.C06StageSig (Face Shape)
open Conjectures.Bsd.RadcomMegaC04C06.Eul
  (DiffOp PolyPins PolyShell PolySunny PolyAlong ux bra
   bra_comm ux_add ux_sub ux_on diffOpApply diffOpApply_eq_smul)
open Conjectures.Bsd.S3P761CommonSupplyAux.OriFace
open Conjectures.Bsd.S3P761CommonSupplyAux.Loop
open Conjectures.Bsd.S3P761CommonSupplyAux.Loop.Moves
open Conjectures.Bsd.S3P761CommonSupply.SF

private abbrev EPoly := Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly

/-! ## Helpers for `PolySunny` and `mixed` -/

lemma polySunny_d_of_along {p : EPoly (HMat ℕ)} {W X : HMat ℕ}
    (hs : PolySunny p W) (ha : PolyAlong p X) (hX : 0 ≤ X) :
    PolySunny (DiffOp.d X • p) W := by
  intro V hWV
  by_contra hlt
  push Not at hlt
  have hneg : 0 < -(DiffOp.d X • p) V := neg_pos.mpr hlt
  let t : ℝ := max 0 (p V / (-(DiffOp.d X • p) V)) + 1
  have ht0 : 0 ≤ t := by positivity
  have hle : W ≤ V + t • X := hWV.trans (le_add_of_nonneg_right (smul_nonneg ht0 hX))
  have hpos : 0 ≤ p (V + t • X) := hs hle
  have hlin : p (V + t • X) = p V + t * (DiffOp.d X • p) V :=
    ((Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.polyAlong_iff p X).mp ha).eval_add_smul V t
  rw [hlin] at hpos
  have ht_gt : p V / (-(DiffOp.d X • p) V) < t := by
    have : p V / (-(DiffOp.d X • p) V) ≤ max 0 (p V / (-(DiffOp.d X • p) V)) := le_max_right _ _
    dsimp only [t]
    linarith
  have hmul := mul_lt_mul_of_pos_right ht_gt hneg
  rw [div_mul_cancel₀ _ hneg.ne'] at hmul
  linarith

lemma polySunny_ux {p : EPoly (HMat ℕ)} {s : Finset ℕ} {W : HMat ℕ}
    (hs : PolySunny p W) (hp : PolyShell p s) {x : QRow ℕ} {c : Conjectures.Bsd.SeedC03.Color}
    (hx : x.TintRay c) :
    PolySunny (ux x • p) W :=
  polySunny_d_of_along hs (hp.along hx) (qrow_sq_nonneg x)

/-- Mixed second derivative along two rank-one squares at `0`. -/
def mixed (f : EPoly (HMat ℕ)) (i j : QRow ℕ) : ℝ :=
  ((ux i * ux j) • f) 0

lemma mixed_op (i j k l : QRow ℕ) :
    ux (i + j) * ux (k + l) + ux (j - i) * ux (l - k) =
      (2 : ℝ) • ((ux i + ux j) * (ux k + ux l) + bra i j * bra k l) := by
  have h1 : ux (i + j) = (ux i + ux j) - bra i j := ux_add (x := i) (y := j)
  have h2 : ux (k + l) = (ux k + ux l) - bra k l := ux_add (x := k) (y := l)
  have h3 : ux (j - i) = (ux i + ux j) + bra i j := by
    rw [ux_sub (x := j) (y := i), bra_comm j i, add_comm (ux j) (ux i)]
  have h4 : ux (l - k) = (ux k + ux l) + bra k l := by
    rw [ux_sub (x := l) (y := k), bra_comm l k, add_comm (ux l) (ux k)]
  have hgen : ∀ A B C D : DiffOp (HMat ℕ),
      (A - C) * (B - D) + (A + C) * (B + D) = (2 : ℝ) • (A * B + C * D) := fun A B C D => by
    have htwo : (2 : ℝ) • (A * B + C * D) = (A * B + C * D) + (A * B + C * D) := by
      rw [← one_add_one_eq_two, add_smul, one_smul]
    rw [htwo, sub_mul, mul_sub, mul_sub, add_mul, mul_add, mul_add]
    abel
  rw [h1, h2, h3, h4]
  exact hgen _ _ _ _

lemma mixed_const {f : EPoly (HMat ℕ)} (g : f.Homog 2) (i j : QRow ℕ) (W : HMat ℕ) :
    (ux i • ux j • f) W = mixed f i j := by
  rw [mixed, mul_smul]
  exact ((g.d _).d _).const W

lemma mixed_box {s : Finset ℕ} {f : EPoly (HMat ℕ)} (g : f.Homog 2) (hs : PolyShell f s)
    {i j : QRow ℕ} {c c' : Conjectures.Bsd.SeedC03.Color}
    (hi : i.TintRay c) (hj : j.TintRay c') (r t : ℝ) :
    f (r • i.sq + t • j.sq) = r * t * mixed f i j := by
  have h1 : f (0 + r • i.sq + t • j.sq) =
      f (0 + r • i.sq) + t * (ux j • f) (0 + r • i.sq) :=
    hs.eval_add_smul_sq hj _ t
  have h2 : f (0 + r • i.sq) = f 0 + r * (ux i • f) 0 :=
    hs.eval_add_smul_sq hi 0 r
  have h3 : (ux j • f) (0 + r • i.sq) = (ux j • f) 0 + r * (ux i • ux j • f) 0 :=
    (hs.op (ux j)).eval_add_smul_sq hi 0 r
  have h0 : f 0 = 0 := by
    have := g 0 0
    simpa only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using this
  have hz : ∀ k : QRow ℕ, (ux k • f) 0 = 0 := fun k => by
    have h1' : (ux k • f).Homog 1 := g.d _
    have := h1' 0 0
    simpa only [zero_smul, pow_one, zero_mul] using this
  rw [← zero_add (r • i.sq), h1, h2, h3, h0, hz i, hz j, mixed_const g]
  ring

lemma mixed_diff {s : Finset ℕ} {f : EPoly (HMat ℕ)} (g : f.Homog 2) (hs : PolyShell f s)
    {i j : QRow ℕ} {c c' : Conjectures.Bsd.SeedC03.Color}
    (hi : i.TintRay c) (hj : j.TintRay c') (W : HMat ℕ) :
    f (W + (i.sq + j.sq)) + f W - f (W + i.sq) - f (W + j.sq) = mixed f i j := by
  have h1 : f (W + i.sq + j.sq) = f (W + i.sq) + (ux j • f) (W + i.sq) := by
    have := hs.eval_add_smul_sq hj (W + i.sq) 1
    rwa [one_smul, one_mul] at this
  have h2 : (ux j • f) (W + i.sq) = (ux j • f) W + (ux i • ux j • f) W := by
    have := (hs.op (ux j)).eval_add_smul_sq hi W 1
    rwa [one_smul, one_mul] at this
  have h3 : f (W + j.sq) = f W + (ux j • f) W := by
    have := hs.eval_add_smul_sq hj W 1
    rwa [one_smul, one_mul] at this
  rw [← add_assoc, h1, h2, mixed_const g, h3]
  ring

private lemma pick_row_cols (p : Pick) (e : Face) : (p.row e).Cols e.supp := by
  have hunit : ∀ k ∈ e.supp, (QMat.unitRow k).Cols e.supp := fun k hk u j hj => by
    simp only [QMat.unitRow, QMat.single_apply] at hj
    have hjk : j = k := by by_contra hne; exact hj (by simp [hne])
    exact hjk ▸ hk
  have hturn : ∀ {x : QRow ℕ}, x.Cols e.supp → (Pick.turn x).Cols e.supp := fun {x} hx u j hj => by
    change (QMat.scalar qi * x) u j ≠ 0 at hj
    rw [QMat.mul_apply, finsum_eq_single _ () (fun l hl => by cases l; exact absurd rfl hl)] at hj
    exact hx (right_ne_zero_of_mul hj)
  unfold Pick.row
  split_ifs
  · exact hturn (hunit _ (p.axis_mem e))
  · exact hunit _ (p.axis_mem e)

namespace Skeleton

variable {κ : Type*} [Deck κ] {P : Page κ} (h : Skeleton P)
include h

lemma mixed_pure {x y : Mark κ} (d : Disjoint x.edge.supp y.edge.supp)
    (hwx : (P [x.edge, y.edge]).Weight x.edge.supp 2)
    (hwy : (P [x.edge, y.edge]).Weight y.edge.supp 2) :
    (((ux x.inRow + ux y.inRow) * (ux x.outRow + ux y.outRow)) •
      P [x.edge, y.edge]) 0 = 2 := by
  have p : Pattern [x.edge, y.edge] := by simp [d]
  have same_x : ((ux x.inRow * ux x.outRow) • P [x.edge, y.edge]) 0 = 0 :=
    hwx.op_at_zero (.mul (.ux_in (pick_row_cols x.pin x.edge.face))
      (.ux_in (pick_row_cols x.pout x.edge.face))) (by decide)
  have same_y : ((ux y.inRow * ux y.outRow) • P [x.edge, y.edge]) 0 = 0 :=
    hwy.op_at_zero (.mul (.ux_in (pick_row_cols y.pin y.edge.face))
      (.ux_in (pick_row_cols y.pout y.edge.face))) (by decide)
  have cross (i j : Pick) :
      ((ux (i.row x.edge.face) * ux (j.row y.edge.face)) •
        P [x.edge, y.edge]) 0 = 1 := by
    have t := h.split_eval (x := [x.edge]) (y := [y.edge]) p
      (ux_on (by simpa using pick_row_cols i x.edge.face))
      (ux_on (by simpa using pick_row_cols j y.edge.face))
    rw [h.ux_pick, h.ux_pick, one_mul] at t
    exact t
  have hexp : (ux x.inRow + ux y.inRow) * (ux x.outRow + ux y.outRow) =
      ux x.inRow * ux x.outRow + ux x.inRow * ux y.outRow +
      ux y.inRow * ux x.outRow + ux y.inRow * ux y.outRow := by
    rw [add_mul, mul_add, mul_add]
    abel
  rw [hexp, add_smul, add_smul, add_smul,
    Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply,
    Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply,
    Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply,
    same_x, same_y, mul_comm (ux y.inRow)]
  simp only [Move.inRow, Move.outRow, cross]
  norm_num

lemma mixed_nonneg {l : List (Tile κ)} (p : Pattern l)
    {i j : QRow ℕ} {c c' : Conjectures.Bsd.SeedC03.Color}
    (hi : i.TintRay c) (hj : j.TintRay c') :
    0 ≤ mixed (P l) i j := by
  rw [mixed, mul_smul]
  have s := h.shell p
  exact (polySunny_ux (polySunny_ux (h.sunny p) s hj) (s.op _) hi) le_rfl

lemma mixed_sum {x y : Mark κ} (d : Disjoint x.edge.supp y.edge.supp)
    (hwx : (P [x.edge, y.edge]).Weight x.edge.supp 2)
    (hwy : (P [x.edge, y.edge]).Weight y.edge.supp 2) :
    mixed (P [x.edge, y.edge]) (x.inRow + y.inRow) (x.outRow + y.outRow) +
    mixed (P [x.edge, y.edge]) (y.inRow - x.inRow) (y.outRow - x.outRow) =
      2 * (2 - trace P [rv y.blue, x.blue]) := by
  rw [mixed, mixed, ← Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply, ← add_smul, mixed_op,
    smul_assoc, Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.smul_apply, add_smul,
    Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply,
    h.mixed_pure d hwx hwy, h.mixed_bra d, sub_eq_add_neg]

lemma pair_bound_mark {x y : Mark κ} (d : Disjoint x.edge.supp y.edge.supp)
    (hwx : (P [x.edge, y.edge]).Weight x.edge.supp 2)
    (hwy : (P [x.edge, y.edge]).Weight y.edge.supp 2)
    {c c' : Conjectures.Bsd.SeedC03.Color}
    (hxi : x.inRow.TintRay c) (hyi : y.inRow.TintRay c)
    (hxo : x.outRow.TintRay c') (hyo : y.outRow.TintRay c') :
    trace P [rv y.blue, x.blue] ≤ 2 := by
  have p : Pattern [x.edge, y.edge] := by simp [d]
  have hsum := h.mixed_sum d hwx hwy
  have h1 : 0 ≤ mixed (P [x.edge, y.edge]) (x.inRow + y.inRow) (x.outRow + y.outRow) :=
    h.mixed_nonneg p (hxi.add hyi) (hxo.add hyo)
  have h2 : 0 ≤ mixed (P [x.edge, y.edge]) (y.inRow - x.inRow) (y.outRow - x.outRow) :=
    h.mixed_nonneg p (hyi.sub hxi) (hyo.sub hxo)
  linarith

lemma spike {x y : Mark κ} (d : Disjoint x.edge.supp y.edge.supp)
    (hwx : (P [x.edge, y.edge]).Weight x.edge.supp 2)
    (hwy : (P [x.edge, y.edge]).Weight y.edge.supp 2)
    (hg : (P [x.edge, y.edge]).Homog 2)
    {c c' : Conjectures.Bsd.SeedC03.Color}
    (hxi : x.inRow.TintRay c) (hyi : y.inRow.TintRay c)
    (hxo : x.outRow.TintRay c') (hyo : y.outRow.TintRay c')
    (e : trace P [rv y.blue, x.blue] = 2) (r u : ℝ) :
    P [x.edge, y.edge]
      (r • (y.inRow - x.inRow).sq + u • (y.outRow - x.outRow).sq) = 0 := by
  have p : Pattern [x.edge, y.edge] := by simp [d]
  have z := h.mixed_sum d hwx hwy
  rw [e, sub_self, mul_zero] at z
  have h1 : 0 ≤ mixed (P [x.edge, y.edge]) (x.inRow + y.inRow) (x.outRow + y.outRow) :=
    h.mixed_nonneg p (hxi.add hyi) (hxo.add hyo)
  have h2 : 0 ≤ mixed (P [x.edge, y.edge]) (y.inRow - x.inRow) (y.outRow - x.outRow) :=
    h.mixed_nonneg p (hyi.sub hxi) (hyo.sub hxo)
  have hm0 : mixed (P [x.edge, y.edge]) (y.inRow - x.inRow) (y.outRow - x.outRow) = 0 := by
    linarith
  rw [mixed_box hg (h.shell p) (hyi.sub hxi) (hyo.sub hxo), hm0, mul_zero]

end Skeleton

end Conjectures.Bsd.S3P761CommonSupplyAux.Ori
