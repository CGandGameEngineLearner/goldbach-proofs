import Conjectures.Bsd.S3P761CommonSupply.M10OriSkeletonSlide
import Conjectures.Bsd.S3P761CommonSupply.M11LoopCorePath

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/Orientation/Skeleton/{Slide,Pair,Basis}.lean. -/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupplyAux.Ori

open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedEcTower (Color)
open Conjectures.Bsd.SeedC03 (HMat QMat QRow)
open Conjectures.Bsd.SeedC04 (qi)
open Conjectures.Bsd.C06StageSig (Face Shape)
open Conjectures.Bsd.RadcomMegaC04C06.Eul
  (DiffOp PolyShell PolySunny ux bra bra_comm bra_self bra_sum_left bra_sum_right
    bra_smul_left bra_smul_right)
open Conjectures.Bsd.S3P761CommonSupplyAux.OriFace
open Conjectures.Bsd.S3P761CommonSupplyAux.Loop
open Moves Shapes

private lemma quat_eq {x y : ℍ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ⟪x, y⟫ = 1) :
    x = y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_sub_sq_real x y, norm_nonneg x, norm_nonneg y]

private lemma real_inner_quat_re (x y : ℍ) : ⟪x, y⟫ = (star x * y).re := by
  rw [Quaternion.inner_def]
  simp

private lemma qRe_inner (x : ℍ) : ⟪x, (1 : ℍ)⟫ = x.re := by
  rw [Quaternion.inner_def]
  simp

variable {κ : Type*} [Deck κ]

namespace Skeleton

variable {P : Page κ} (h : Skeleton P)
include h

/-- A label with phase added on output (`Slide.lean`). -/
lemma val_lit {S : Token (Move κ)} (live : S.LiveFull (trace P))
    {b : κ} (hb : (shape b).src = Color.M) (hi : S.i = istep b)
    {x : Move κ} (ho : tgt x = Color.M) (hp : x.pout.phased = false) :
    S.val (trace P) x.lit = qi * S.val (trace P) x := by
  apply live.val_eq
  intro w hw _
  have wa : Walk (src x) w Color.M := by
    have e : tgt x.lit = tgt x := by rcases x with ⟨_, _, _ | _ | _ | _⟩ <;> rfl
    rw [e, ho] at hw
    exact hw
  have wb : Walk Color.M (x :: w) Color.M := walk_cons.mpr ⟨ho.symm, wa⟩
  rw [← h.slide hb wb hp, ← hi, mul_assoc, ← live.val_i,
      ← Token.eval_cons, ← Token.eval_cons, live.eval_re (a := Color.M) (by simp [ho, wa])]

lemma mixed_bra {x y : Mark κ} (d : Disjoint x.edge.supp y.edge.supp) :
    (((bra x.inRow y.inRow * bra x.outRow y.outRow) • P [x.edge, y.edge]) 0) =
      -trace P [rv y.blue, x.blue] := by
  change _ = -trace P ([rv y.blue] ++ [x.blue])
  rw [h.trace_cyc [rv y.blue] [x.blue], ← Move.blue_rv]
  change _ = -trace P [x.blue, (rv y).blue]
  rw [h.trace_two x (rv y) d, neg_neg, mul_comm, bra_comm x.outRow]
  rfl

end Skeleton

/-! ## `LivePage` and quaternion basis from anchor `M` (`Basis.lean`) -/

/-- A skeleton equipped with a live compass token. -/
structure LivePage (P : Page κ) (a : Compass κ) : Prop extends Skeleton P where
  alive : a.token.LiveFull (trace P)
  norm_bound_hyp (m : Move κ) : ‖a.token.val (trace P) m‖ ≤ 1

namespace Compass

def val (a : Compass κ) (P : Page κ) : Move κ → ℍ :=
  a.token.val (trace P)

/-- Four quaternions giving an ℝ-basis of `ℍ`. -/
def vector (a : Compass κ) (P : Page κ) (i : Pick) : ℍ :=
  a.val P (a.pins .a i)

end Compass

namespace LivePage
variable {P : Page κ} {a : Compass κ} (h : LivePage P a)
include h

lemma val_rv (m : Move κ) : a.val P (rv m) = star (a.val P m) :=
  h.alive.val_rv m

lemma norm_le (m : Move κ) : ‖a.val P m‖ ≤ 1 :=
  h.norm_bound_hyp m

lemma saturated {m : Move κ} {q : ℍ} (hq : ‖q‖ ≤ 1)
    (hi : ⟪a.val P m, q⟫ = 1) : a.val P m = q :=
  quat_eq (h.norm_le _) hq hi

lemma trace_val {m : Move κ} (e : src m = tgt m) :
    trace P [m] = 2 * (a.val P m).re := by
  have w : Walk (tgt m) [m] (tgt m) := by simp [e]
  have hr := h.alive.eval_re w
  simp only [Token.eval_cons, Token.eval_nil, mul_one] at hr
  change (a.val P m).re = trace P [m] / 2 at hr
  linarith

lemma trace_pair {x y : Move κ} (s : src x = src y) (t : tgt x = tgt y) :
    trace P [rv x, y] = 2 * ⟪a.val P x, a.val P y⟫ := by
  have w : Walk (tgt x) [y] (src x) := by simp [s, t]
  have hi := h.alive.eval_inner (.one x) w
  simp only [Token.eval_cons, Token.eval_nil, mul_one, rev_cons, rev_nil,
    List.nil_append, List.singleton_append] at hi
  change ⟪a.val P x, a.val P y⟫ = trace P [rv x, y] / 2 at hi
  linarith

lemma val_diag (k : κ) (p : Pick) : a.val P ⟨k, p, p⟩ = 1 := by
  apply h.saturated (le_of_eq norm_one)
  rw [qRe_inner]
  have e := h.trace_axis k p
  rw [h.trace_val rfl] at e
  linarith

lemma trace_back_unit {x : Move κ} (hx : ‖a.val P x‖ = 1) :
    trace P [rv x, x] = 2 := by
  rw [h.trace_pair rfl rfl, real_inner_self_eq_norm_sq, hx]; norm_num

lemma val_x : a.val P (fwd (a.pick Color.E)) = 1 := h.alive.val_x

lemma pins_diag (i) : a.val P (a.pins i i) = 1 := h.val_diag _ _

lemma pins_rv (i j) : a.val P (a.pins j i) = star (a.val P (a.pins i j)) :=
  h.val_rv (a.pins i j)

lemma pins_lit (i) {j : Pick} (hp : j.phased = false) :
    a.val P (a.pins i j.lit) = qi * a.val P (a.pins i j) :=
  h.toSkeleton.val_lit h.alive (x := a.pins i j) (b := a.pick Color.M) (by simp) rfl
    (a.pins_tgt i j) hp

lemma vector_lit {i : Pick} (hp : i.phased = false) :
    a.vector P i.lit = qi * a.vector P i :=
  h.pins_lit .a hp

lemma vector_a : a.vector P .a = 1 := h.pins_diag _
lemma vector_ia : a.vector P .ia = qi := h.alive.val_i
lemma vector_ib : a.vector P .ib = qi * a.vector P .b := h.vector_lit (i := .b) rfl
lemma norm_b : ‖a.vector P .b‖ = 1 := h.alive.val_unit _ h.alive.b_back

lemma vector_norm (i) : ‖a.vector P i‖ = 1 := by
  have hqi : ‖qi‖ = 1 := by
    have hsq : ‖qi‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Quaternion.inner_def]; simp [qi]
    nlinarith [norm_nonneg qi]
  cases i <;> simp [h.vector_a, h.vector_ia, h.norm_b, h.vector_ib, hqi]

lemma pins_value (i j) : a.val P (a.pins i j) = a.vector P j * star (a.vector P i) := by
  have row (k) : a.val P (a.pins .a k) = a.vector P k := rfl
  have same : a.val P (a.pins .b .b) = a.vector P .b * star (a.vector P .b) := by
    rw [h.pins_diag]
    have hn : ⟪a.vector P .b, a.vector P .b⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, h.norm_b]; norm_num
    rw [Quaternion.inner_def] at hn
    ext
    · simp at hn ⊢; linarith
    · simp; ring
    · simp; ring
    · simp; ring
  have col (k) : a.val P (a.pins k .b) = a.vector P .b * star (a.vector P k) := by
    rw [h.pins_rv]
    have back : a.val P (a.pins .b .a) = star (a.vector P .b) :=
      (h.pins_rv ..).trans (congrArg star (row _))
    rw [← star_star (a.vector P .b), ← star_mul]
    apply congrArg star
    cases k with
    | a => rw [back, h.vector_a, one_mul]
    | b => exact same
    | ia => exact (h.pins_lit _ (j := .a) rfl).trans (by rw [back, h.vector_ia])
    | ib => exact (h.pins_lit _ (j := .b) rfl).trans (by rw [same, h.vector_ib, mul_assoc])
  have first : a.val P (a.pins i .a) = star (a.vector P i) :=
    (h.pins_rv ..).trans (congrArg star (row _))
  cases j with
  | a => rw [first, h.vector_a, one_mul]
  | b => exact col i
  | ia => exact (h.pins_lit i (j := .a) rfl).trans (by rw [first, h.vector_ia])
  | ib => exact (h.pins_lit i (j := .b) rfl).trans (by rw [col, h.vector_ib, mul_assoc])

omit h in
private lemma coords (β : ℍ) (pos : 0 < β.imJ) (k : β.imK = 0) (q : ℍ) :
    ∃ x y z t : ℝ, x • (1 : ℍ) + (y • β + (z • qi + t • (qi * β))) = q := by
  let y := q.imJ / β.imJ
  let t := q.imK / β.imJ
  refine ⟨q.re - y * β.re + t * β.imI, y, q.imI - y * β.imI - t * β.re, t, ?_⟩
  ext
  · simp [qi]; ring
  · simp [qi]
  · simp [qi, k, y, pos.ne']
  · simp [qi, k, t, pos.ne']

lemma span (q : ℍ) : ∃ r : Pick → ℝ, ∑ i, r i • a.vector P i = q := by
  obtain ⟨x, y, z, t, e⟩ := coords (a.vector P .b) h.alive.b_pos h.alive.b_normed.2 q
  refine ⟨fun | .a => x | .b => y | .ia => z | .ib => t, ?_⟩
  rw [show (Finset.univ : Finset Pick) = {.a, .b, .ia, .ib} from rfl]
  simpa [h.vector_a, h.vector_ia, h.vector_ib] using e

lemma inner_ext {p q : ℍ} (e : ∀ i, ⟪p, a.vector P i⟫ = ⟪q, a.vector P i⟫) : p = q := by
  apply ext_inner_right ℝ
  intro x
  obtain ⟨r, rfl⟩ := h.span x
  simp_rw [inner_sum, real_inner_smul_right, e]

lemma bra_vector {x : Tile κ} (hx : x.kind = a.pick Color.M) (i j : Pick) :
    (bra (i.row x.face) (j.row x.face) • P [x]) 0 =
      -2 * ⟪a.vector P i, a.vector P j⟫ := by
  have t := h.trace_one ⟨x, i, j⟩
  rw [Move.blue_mk, hx] at t
  change trace P [a.pins i j] = -((bra (i.row x.face) (j.row x.face) • P [x]) 0) at t
  rw [h.trace_val (by rw [a.pins_src, a.pins_tgt]), h.pins_value] at t
  have hre : (a.vector P j * star (a.vector P i)).re = ⟪a.vector P i, a.vector P j⟫ := by
    rw [real_inner_quat_re]
    simp
    ring
  rw [hre] at t
  linarith

lemma bra_vector_sum {x : Tile κ} (hx : x.kind = a.pick Color.M) (r t : Pick → ℝ) :
    (bra (∑ i, r i • i.row x.face) (∑ i, t i • i.row x.face) • P [x]) 0 =
      -2 * ⟪∑ i, r i • a.vector P i, ∑ i, t i • a.vector P i⟫ := by
  rw [bra_sum_left, sum_inner]
  simp_rw [bra_sum_right, bra_smul_left, bra_smul_right,
    Finset.sum_smul, smul_assoc,
    Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.sum_apply,
    Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.smul_apply,
    h.bra_vector hx, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma ux_vector_sum {x : Tile κ} (hx : x.kind = a.pick Color.M) (r : Pick → ℝ) :
    (ux (∑ i, r i • i.row x.face) • P [x]) 0 = ‖∑ i, r i • a.vector P i‖ ^ 2 := by
  have e := h.bra_vector_sum hx r r
  rw [real_inner_self_eq_norm_sq, bra_self, two_mul, neg_smul, add_smul,
      Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.neg_apply,
      Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply] at e
  linarith

lemma cross {x y : Mark κ} (d : Disjoint x.edge.supp y.edge.supp)
    (s : src x = src y) (t : tgt x = tgt y) :
    ((bra x.inRow y.inRow * bra x.outRow y.outRow) • P [x.edge, y.edge]) 0 =
      -2 * ⟪a.val P x.blue, a.val P y.blue⟫ := by
  rw [h.mixed_bra d, h.trace_pair (by simp [s]) (by simp [t]), neg_mul, real_inner_comm]

lemma cross_vector {x y : Tile κ} (d : Disjoint x.supp y.supp)
    (hx : x.kind = a.pick Color.M) (hy : y.kind = a.pick Color.M)
    (i j : Pick) :
    ((bra (Pick.a.row x.face) (Pick.a.row y.face) * bra (i.row x.face) (j.row y.face)) •
      P [x, y]) 0 = -2 * ⟪a.vector P i, a.vector P j⟫ := by
  have ci (o : Pick) : o.col ⟨Color.M, Color.M⟩ = Color.M := by cases o <;> rfl
  have e := h.cross (x := ⟨x, .a, i⟩) (y := ⟨y, .a, j⟩) d (by simp [hx, hy])
    (by simp [hx, hy, ci, -Pick.col])
  rw [Move.blue_mk, Move.blue_mk, hx, hy] at e
  exact e

lemma cross_vector_sum {x y : Tile κ} (d : Disjoint x.supp y.supp)
    (hx : x.kind = a.pick Color.M) (hy : y.kind = a.pick Color.M)
    (r : Pick → ℝ) (j : Pick) :
    ((bra (Pick.a.row x.face) (Pick.a.row y.face) *
      bra (∑ i, r i • i.row x.face) (j.row y.face)) • P [x, y]) 0 =
      -2 * ⟪∑ i, r i • a.vector P i, a.vector P j⟫ := by
  rw [bra_sum_left, Finset.mul_sum, Finset.sum_smul,
    Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.sum_apply, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bra_smul_left, mul_smul_comm, smul_assoc,
      Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.smul_apply,
      h.cross_vector d hx hy, real_inner_smul_left]
  ring

end LivePage
end Conjectures.Bsd.S3P761CommonSupplyAux.Ori
