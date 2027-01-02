import Conjectures.Bsd.S3P761CommonSupply.M02OriLoopPath
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Quaternion

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/Loop/{Core,Path,Transport}.lean. -/

noncomputable section

open scoped Quaternion RealInnerProductSpace

namespace Conjectures.Bsd.S3P761CommonSupplyAux.Loop

open Conjectures.Bsd.SeedEcTower (Color)
open Conjectures.Bsd.SeedC04 (qi)

/-- Quaternion constructor helper. -/
private abbrev qmk (a b c d : ℝ) : ℍ := ⟨a, b, c, d⟩
private abbrev qj : ℍ := ⟨0, 0, 1, 0⟩

private lemma real_inner_quat_def' (x y : ℍ) : ⟪x, y⟫ = (star x * y).re := by
  rw [Quaternion.inner_def]
  simp

/-! ## `Loop.Core`: quaternion reconstruction from a skein trace on a `StarMul` monoid -/

namespace Core

variable {M : Type*} [Monoid M] [StarMul M]

structure Hyp (t : M → ℝ) (i b : M) (d : ℝ) : Prop where
  one : t 1 = 2
  cyc (x y) : t (x * y) = t (y * x)
  skein (x y) : t (x * y) + t (x * star y) = t x * t y
  i_re : t i = 0
  i_back : t (star i * i) = 2
  b_back : t (star b * b) = 2
  sq : d ^ 2 = 2 - t (star b * (i * b * star i))
  ne : d ≠ 0

def q (t : M → ℝ) (i b : M) (d : ℝ) (x : M) : ℍ :=
  let c := i * b * star i
  qmk (t x / 2) (-t (x * i) / 2)
    (-(t (x * b) - t (x * c)) / d / 2)
    (-(t (x * (i * b)) - t (x * (i * c))) / d / 2)

structure Laws (q : M → ℍ) (i b : M) (d : ℝ) : Prop where
  one : q 1 = 1
  mul (x y) : q (x * y) = q x * q y
  rev (x) : q (star x) = star (q x)
  q_i : q i = qi
  q_diff : q b - q (i * b * star i) = d • qj

variable {t : M → ℝ} {i b : M} {d : ℝ}

private def cyclic (t : M → ℝ) : Submodule ℝ (M → ℝ) where
  carrier := { f | ∀ x y z, f (x * y * z) + f (x * star y * z) = t y * f (x * z) }
  zero_mem' := by intro x y z; simp
  add_mem' := by
    intro f g hf hg x y z
    simp only [Pi.add_apply]
    rw [add_add_add_comm, hf, hg, mul_add]
  smul_mem' := by
    intro a f hf x y z
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, hf, mul_left_comm]

private theorem nontrivial_cyclic (h : Hyp t i b d) : Nontrivial (cyclic t) := by
  have ht : t ∈ cyclic t := by
    intro x y z
    rw [h.cyc, h.cyc (_ * star y), ← mul_assoc, ← mul_assoc, h.skein, mul_comm _ (t y), h.cyc x]
  refine ⟨⟨⟨t, ht⟩, 0, fun he => ?_⟩⟩
  have : t 1 = 0 := congrArg (fun x : cyclic t => x.val 1) he
  exact (two_ne_zero : (2 : ℝ) ≠ 0) (h.one.symm.trans this)

private def rho (t : M → ℝ) : M →* Module.End ℝ (cyclic t) where
  toFun x := {
    toFun := fun f => ⟨fun y => f.val (y * x), by
      intro a b c
      simp only [mul_assoc _ c x]
      exact f.property a b (c * x)⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by
    ext f y
    change f.val (y * 1) = f.val y
    rw [mul_one]
  map_mul' := by
    intro x z
    ext f y
    change f.val (y * (x * z)) = f.val (y * x * z)
    rw [mul_assoc]

private theorem rho_tr (t : M → ℝ) (x : M) :
    rho t x + rho t (star x) = t x • 1 := by
  ext f y
  change f.val (y * x) + f.val (y * star x) = t x * f.val y
  simpa only [mul_one] using f.property y x 1

section Algebra

variable {A : Type*} [Ring A] [Algebra ℝ A]

private abbrev QBasis (A : Type*) [Ring A] [Algebra ℝ A] :=
  QuaternionAlgebra.Basis A (-1 : ℝ) 0 (-1)

private def lift (s : QBasis A) : ℍ →ₐ[ℝ] A := s.liftHom

private theorem lift_mk (s : QBasis A) (a b c d : ℝ) :
    lift s (qmk a b c d) = a • (1 : A) + b • s.i + c • s.j + d • s.k := by
  change algebraMap ℝ A a + b • s.i + c • s.j + d • s.k = _
  rw [Algebra.algebraMap_eq_smul_one]

private theorem reconstruct (s : QBasis A) {x y : A} {a b c d : ℝ}
    (ha : x + y = a • 1)
    (hb : x * s.i - s.i * y = b • 1)
    (hc : x * s.j - s.j * y = c • 1)
    (hd : x * s.k - s.k * y = d • 1) :
    x = lift s (qmk (a / 2) (-(b / 2)) (-(c / 2)) (-(d / 2))) := by
  have hc' : y * s.j = s.j * x - c • 1 := by
    rw [← hc, sub_sub_eq_add_sub, ← mul_add, ha, mul_smul_comm, mul_one]
    rw [eq_sub_iff_add_eq, ← add_mul, add_comm y, ha, smul_mul_assoc, one_mul]
  have hx : x * s.k = b • s.j + (s.k * x - c • s.i) := by
    rw [← s.i_mul_j, ← mul_assoc, sub_eq_iff_eq_add.mp hb, add_mul, smul_mul_assoc,
      one_mul, mul_assoc, hc', mul_sub, ← mul_assoc, mul_smul_comm, mul_one]
  have hky := congrArg (fun z => s.k * z) ha
  rw [mul_add, mul_smul_comm, mul_one] at hky
  apply_fun (· * s.k)
  · rw [lift_mk]
    simp only [add_mul, smul_mul_assoc, one_mul, s.i_mul_k, s.j_mul_k, s.k_mul_k]
    linear_combination (norm := module)
      (1 / 2 : ℝ) • hx + (1 / 2 : ℝ) • hd + (1 / 2 : ℝ) • hky
  · intro u v huv
    have e := congrArg (· * s.k) huv
    simpa only [mul_assoc, s.k_mul_k, neg_smul, one_smul, neg_neg, mul_neg, mul_one, neg_inj] using e

private theorem algebra [Nontrivial A] (h : Hyp t i b d)
    (r : M →* A) (tr : ∀ x, r x + r (star x) = t x • 1) :
    Laws (q t i b d) i b d := by
  have back (x : M) (hx : t (star x * x) = 2) : r (star x) * r x = 1 := by
    apply smul_right_injective A (two_ne_zero' ℝ)
    have e := tr (star x * x)
    rw [star_mul, star_star, map_mul, hx] at e
    simpa only [two_smul] using e
  have hi := back i h.i_back
  have hb := back b h.b_back
  have di : r (star i) = -r i := by
    have e := tr i
    rw [h.i_re, zero_smul] at e
    rwa [eq_neg_iff_add_eq_zero, add_comm]
  have i2 : r i * r i = -1 := by
    rw [← neg_eq_iff_eq_neg, ← neg_mul, ← di, hi]
  have ih : r i * r (star i) = 1 := by rw [di, mul_neg, i2, neg_neg]
  let c := i * b * star i
  have c_eq : r c = r i * (r b * r (star i)) := by rw [map_mul, map_mul, mul_assoc]
  have sc_eq : r (star c) = r i * (r (star b) * r (star i)) := by simp [c]
  have hc : r (star c) * r c = 1 := by
    rw [sc_eq, c_eq, mul_assoc, mul_assoc, ← mul_assoc (r (star i)), hi,
      one_mul, ← mul_assoc (r (star b)), hb, one_mul, ih]
  have dj : r (star b) - r (star c) = -(r b - r c) := by
    have e : r c + r (star c) = t b • 1 := by
      rw [sc_eq, c_eq, ← mul_add, ← add_mul, tr, smul_mul_assoc, one_mul,
        mul_smul_comm, ih]
    linear_combination (norm := abel) (tr b) - e
  have ji : (r b - r c) * r i = -(r i * (r b - r c)) := by
    rw [mul_sub, sub_mul, c_eq, mul_assoc, mul_assoc, hi, mul_one, ← mul_assoc (r i) (r i),
      i2, neg_one_mul, di, mul_neg, neg_neg, neg_sub]
  have dk : r (star (i * b)) - r (star (i * c)) = -(r (i * b) - r (i * c)) := by
    rw [star_mul, star_mul, map_mul, map_mul, map_mul, map_mul, ← mul_sub,
      ← sub_mul, dj, di, neg_mul_neg, ji]
  let j := d⁻¹ • (r b - r c)
  have j2 : j * j = -1 := by
    have jsq : -(r b - r c) * (r b - r c) = d ^ 2 • 1 := by
      have e := tr (star b * c)
      rw [star_mul, star_star, map_mul, map_mul r (star c)] at e
      rw [← dj, sub_mul, mul_sub, mul_sub, hb, hc, h.sq, sub_smul, two_smul, ← e]
      abel
    have jsq' : (r b - r c) * (r b - r c) = -(d ^ 2 • 1) := by
      rw [← neg_eq_iff_eq_neg, ← neg_mul, jsq]
    unfold j
    rw [smul_mul_assoc, mul_smul_comm, jsq', smul_smul, smul_neg, ← pow_two, inv_pow,
      inv_smul_smul₀ (pow_ne_zero 2 h.ne)]
  let s : QBasis A :=
    { i := r i, j := j, k := r i * j
      i_mul_i := by simp [i2]
      j_mul_j := by simp [j2]
      i_mul_j := rfl
      j_mul_i := by
        unfold j
        rw [smul_mul_assoc, mul_smul_comm, ji, smul_neg, zero_smul, zero_sub] }
  have sk : s.k = d⁻¹ • (r (i * b) - r (i * c)) := by
    rw [map_mul, map_mul, ← mul_sub, ← mul_smul_comm]
  have flip (x y) : r x * r y + r (star y) * r (star x) = t (x * y) • 1 := by
    simpa only [star_mul, map_mul] using tr (x * y)
  have blend (x u v : M) (hs : r (star u) - r (star v) = -(r u - r v)) :
      r x * (d⁻¹ • (r u - r v)) - (d⁻¹ • (r u - r v)) * r (star x) =
        ((t (x * u) - t (x * v)) / d) • 1 := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, div_eq_inv_mul, ← smul_smul,
      sub_smul, ← flip, ← flip, mul_sub, add_sub_add_comm, ← sub_mul (r (star u)), hs,
      neg_mul, sub_eq_add_neg (_ - _) (_ * _)]
  have eq (x) : r x = lift s (q t i b d x) := by
    simp only [q, neg_div]
    apply reconstruct s (y := r (star x))
    · exact tr _
    · have e := flip x i
      rwa [di, neg_mul, ← sub_eq_add_neg] at e
    · exact blend x b c dj
    · rw [sk]; exact blend x _ _ dk
  have inj : Function.Injective (lift s) := (lift s).injective
  constructor
  · apply inj; rw [← eq, map_one, map_one]
  · intro x y; apply inj; rw [map_mul, ← eq, ← eq, ← eq, map_mul]
  · intro x
    have e : q t i b d x + star (q t i b d x) = t x • 1 := by
      ext <;> simp [q]
    apply inj
    rw [← eq]
    apply add_left_cancel (a := r x)
    rw [tr, eq, ← map_add, e, map_smul, map_one]
  · apply inj
    have hqi : qi = qmk 0 1 0 0 := rfl
    rw [← eq, hqi, lift_mk]
    simp [s]
  · apply inj
    have hqj : qj = qmk 0 0 1 0 := rfl
    rw [map_sub, ← eq, ← eq, map_smul, hqj, lift_mk]
    simp only [zero_smul, one_smul, zero_add, add_zero]
    exact (smul_inv_smul₀ h.ne _).symm

end Algebra

theorem result (h : Hyp t i b d) : Laws (q t i b d) i b d := by
  have := nontrivial_cyclic h
  exact algebra (A := Module.End ℝ (cyclic t)) h (rho t) (rho_tr t)

end Core

/-! ## `Token` coordinates, `val`, `eval`, and `LiveFull` -/

namespace Token

open Moves

variable {α : Type*} [Moves α]

def conj (S : Token α) : List α := [S.i, S.b, rv S.i]
def hop (S : Token α) : Color → List α | .E => [S.x] | .M => []
def route (S : Token α) (b : Color) (u : List α) (a : Color) : List α :=
  S.hop b ++ u ++ rev (S.hop a)

def d (S : Token α) (t : List α → ℝ) : ℝ := Real.sqrt (2 - S.τ t)

def coords (S : Token α) (t : List α → ℝ) (u : List α) : ℍ :=
  let c := S.conj
  let D := S.d t
  qmk (t u / 2) (-t (u ++ [S.i]) / 2)
    (-(t (u ++ [S.b]) - t (u ++ c)) / D / 2)
    (-(t (u ++ [S.i, S.b]) - t (u ++ (S.i :: c))) / D / 2)

def val (S : Token α) (t : List α → ℝ) (x : α) : ℍ :=
  S.coords t (S.route (tgt x) [x] (src x))

def eval (S : Token α) (t : List α → ℝ) : List α → ℍ
  | [] => 1
  | x :: u => S.val t x * S.eval t u

@[simp] lemma eval_nil (S : Token α) (t) : S.eval t [] = 1 := rfl
@[simp] lemma eval_cons (S : Token α) (t) (x u) : S.eval t (x :: u) = S.val t x * S.eval t u := rfl
lemma eval_append (S : Token α) (t) (u v) : S.eval t (u ++ v) = S.eval t u * S.eval t v := by
  induction u with
  | nil => simp
  | cons x u ih => simp [ih, mul_assoc]

theorem wi (S : Token α) : Walk Color.M [S.i] Color.M := by simp
theorem wb (S : Token α) : Walk Color.M [S.b] Color.M := by simp
theorem wx (S : Token α) : Walk Color.M [S.x] Color.E := by simp
theorem wh (S : Token α) (a : Color) : Walk Color.M (S.hop a) a := by cases a <;> simp [hop]

theorem walk_route (S : Token α) {a b : Color} {u : List α} (hu : Walk b u a) :
    Walk Color.M (S.route b u a) Color.M :=
  ((S.wh b).append hu).append (S.wh a).rev

/-- Full liveness predicate (adds unit-backtrack hypotheses to `Token.Live`). -/
structure LiveFull (S : Token α) (t : List α → ℝ) : Prop extends S.Live t where
  i_back : t [rv S.i, S.i] = 2
  b_back : t [rv S.b, S.b] = 2
  x_back : t [rv S.x, S.x] = 2

lemma LiveFull.d_pos {S : Token α} {t : List α → ℝ} (h : S.LiveFull t) : 0 < S.d t :=
  Real.sqrt_pos.mpr (sub_pos.mpr h.b_noncom)

private structure Word (α : Type*) [Moves α] where
  w : List α
  path : Walk Color.M w Color.M

private theorem Word.ext {x y : Word α} (h : x.w = y.w) : x = y := by
  cases x; cases y; cases h; rfl

private instance : Monoid (Word α) where
  one := ⟨[], .nil Color.M⟩
  mul x y := ⟨x.w ++ y.w, x.path.append y.path⟩
  one_mul _ := rfl
  mul_one x := Word.ext <| List.append_nil x.w
  mul_assoc x y z := Word.ext <| List.append_assoc x.w y.w z.w

private instance : StarMul (Word α) where
  star x := ⟨rev x.w, x.path.rev⟩
  star_involutive x := Word.ext <| rev_rev x.w
  star_mul x y := Word.ext <| rev_append x.w y.w

section LiveFullProps
variable {t : List α → ℝ} {S : Token α} {a b c : Color} {u v : List α}
variable (h : S.LiveFull t)
include h

private theorem coords_laws :
    Core.Laws (fun x : Word α => S.coords t x.w) ⟨_, S.wi⟩ ⟨_, S.wb⟩ (S.d t) :=
  Core.result (t := fun x : Word α => t x.w) (i := ⟨_, S.wi⟩) (b := ⟨_, S.wb⟩) (d := S.d t) {
    one := h.nil
    cyc := fun x y => h.cyc x.path y.path
    skein := fun x y => h.skein x.path y.path
    i_re := h.i_re
    i_back := h.i_back
    b_back := h.b_back
    sq := Real.sq_sqrt (sub_nonneg.mpr h.b_noncom.le)
    ne := h.d_pos.ne' }

private theorem unback {l : List α} (hl : Walk a l a) (hr : rev l = l)
    (ht : t l = 2) (hu : Walk b u a) (hv : Walk a v b) :
    t (u ++ l ++ v) = t (u ++ v) := by
  rw [h.cyc (hu.append hl) hv, ← List.append_assoc]
  have e := h.skein (hv.append hu) hl
  rw [hr, ht, h.cyc hv hu] at e
  linarith

private theorem coords_unback {l : List α} (hl : Walk a l a) (hr : rev l = l)
    (ht : t l = 2) (hu : Walk Color.M u a) (hv : Walk a v Color.M) :
    S.coords t (u ++ l ++ v) = S.coords t (u ++ v) := by
  have e (w) (p : Walk Color.M w Color.M) :
      t (u ++ l ++ v ++ w) = t (u ++ v ++ w) := by
    rw [List.append_assoc, List.append_assoc u v]
    exact unback h hl hr ht hu (hv.append p)
  unfold coords
  dsimp only
  rw [unback h hl hr ht hu hv, e _ S.wi, e _ S.wb, e, e, e] <;> simp [conj]

private theorem hop_back (a : Color) : t (rev (S.hop a) ++ S.hop a) = 2 := by
  cases a
  · exact h.x_back
  · exact h.nil

private theorem coords_route_append (hu : Walk c u b) (hv : Walk b v a) :
    S.coords t (S.route c (u ++ v) a) =
    S.coords t (S.route c u b) * S.coords t (S.route b v a) := by
  have e : S.coords t (S.route c u b ++ S.route b v a) = _ :=
    (coords_laws h).mul ⟨_, S.walk_route hu⟩ ⟨_, S.walk_route hv⟩
  refine Eq.trans ?_ e
  have d := coords_unback h ((S.wh b).rev.append (S.wh b)) (by simp)
    (hop_back h b) ((S.wh c).append hu) (hv.append (S.wh a).rev)
  simpa only [route, List.append_assoc] using d.symm

private theorem coords_hop (a : Color) :
    S.coords t (S.hop a ++ rev (S.hop a)) = 1 := by
  have e : t (S.hop a ++ rev (S.hop a)) = 2 :=
    (h.cyc (S.wh a) (S.wh a).rev).trans (hop_back h a)
  have d := coords_unback h ((S.wh a).append (S.wh a).rev) (by simp) e (.nil Color.M) (.nil Color.M)
  simp only [List.nil_append, List.append_nil] at d
  exact d.trans (coords_laws h).one

theorem LiveFull.eval_eq (hu : Walk b u a) : S.eval t u = S.coords t (S.route b u a) := by
  induction u generalizing b with
  | nil =>
    rw [walk_nil] at hu
    simp [hu, route, coords_hop h]
  | cons x u ih =>
    obtain ⟨rfl, hv⟩ := walk_cons.mp hu
    rw [eval_cons, ih hv]
    exact (coords_route_append h (Walk.one x) hv).symm

theorem LiveFull.eval_re (hu : Walk a u a) : (S.eval t u).re = t u / 2 := by
  have e : t (S.route a u a) = t u := by
    unfold route
    rw [List.append_assoc, h.cyc (S.wh a) (hu.append (S.wh a).rev)]
    simpa only [List.append_nil, List.append_assoc] using
      (unback h ((S.wh a).rev.append (S.wh a)) (by simp) (hop_back h a) hu (.nil _))
  rw [h.eval_eq hu]
  simp [coords, e]

theorem LiveFull.val_rv (x : α) : S.val t (rv x) = star (S.val t x) := by
  have e : S.coords t (rev (S.route (tgt x) [x] (src x))) = star (S.val t x) :=
    (coords_laws h).rev ⟨_, S.walk_route (.one x)⟩
  simpa [route, val] using e

theorem LiveFull.eval_rev (w : List α) : S.eval t (rev w) = star (S.eval t w) := by
  induction w with
  | nil => simp
  | cons x w ih => simp [eval_append, ih, h.val_rv]

theorem LiveFull.val_i : S.val t S.i = qi := by
  unfold val
  rw [S.src_i, S.tgt_i]
  exact (coords_laws h).q_i

theorem LiveFull.val_x : S.val t S.x = 1 := by
  unfold val
  rw [S.src_x, S.tgt_x]
  exact coords_hop h Color.E

theorem LiveFull.eval_hop (a : Color) : S.eval t (S.hop a) = 1 := by
  cases a <;> simp [hop, h.val_x]

theorem LiveFull.diff : S.val t S.b - S.eval t S.conj = (S.d t) • qj := by
  unfold val
  rw [S.src_b, S.tgt_b, h.eval_eq (a := Color.M) (b := Color.M) (by simp [conj])]
  exact (coords_laws h).q_diff

theorem LiveFull.b_normed : (S.val t S.b).imJ = S.d t / 2 ∧ (S.val t S.b).imK = 0 := by
  have e := h.diff
  simp [conj, h.val_rv, h.val_i, qi, qj] at e
  constructor
  · have u := congrArg (fun q : ℍ => q.imJ) e
    simp at u
    linarith
  · have u := congrArg (fun q : ℍ => q.imK) e
    simp at u
    linarith

theorem LiveFull.b_pos : 0 < (S.val t S.b).imJ := by
  rw [h.b_normed.1]; exact half_pos h.d_pos

theorem LiveFull.eval_inner (hu : Walk b u a) (hv : Walk b v a) :
    ⟪S.eval t u, S.eval t v⟫ = t (rev u ++ v) / 2 := by
  rw [← h.eval_re (hu.rev.append hv), eval_append, h.eval_rev, real_inner_quat_def']

theorem LiveFull.val_norm_sq (x : α) :
    ‖S.val t x‖ ^ 2 = t [rv x, x] / 2 := by
  simpa [real_inner_self_eq_norm_sq] using
    (h.eval_inner (.one x) (.one x))

theorem LiveFull.val_unit (x : α) (e : t [rv x, x] = 2) : ‖S.val t x‖ = 1 := by
  have d := h.val_norm_sq x
  rw [e] at d
  nlinarith [norm_nonneg (S.val t x)]

def Anchor (S : Token α) (x : α) : Prop :=
  x = S.i ∨ x = rv S.i ∨ x = S.b ∨ x = rv S.b ∨ x = S.x ∨ x = rv S.x

theorem LiveFull.span (b a : Color) (P : ℍ → Prop)
    (path : ∀ w, Walk b w a → (∀ x ∈ w, S.Anchor x) → P (S.eval t w))
    (add : ∀ {x y}, P x → P y → P (x + y)) (smul : ∀ (c : ℝ) {x}, P x → P (c • x))
    (q : ℍ) : P q := by
  have m (w) (hw : Walk Color.M w Color.M) (ha : ∀ x ∈ w, S.Anchor x) : P (S.eval t w) := by
    have hp := path _ (((S.wh b).rev.append hw).append (S.wh a))
    rw [eval_append, eval_append, h.eval_rev, h.eval_hop, h.eval_hop, star_one, one_mul,
      mul_one] at hp
    apply hp
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · cases b <;> simp [hop] at hx; simp [hx, Anchor]
    · exact ha x hx
    · cases a <;> simp [hop] at hx; simp [hx, Anchor]
  have sub {x y} (hx : P x) (hy : P y) : P (x - y) := by
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using add hx (smul (-1) hy)
  have mj (w) (hw : Walk Color.M w Color.M) (ha : ∀ x ∈ w, S.Anchor x) :
      P (S.eval t w * qj) := by
    have mp := m _ (hw.append S.wb)
    have mn := m (w ++ S.conj) (hw.append (by simp [conj]))
    simp only [List.mem_append, or_imp, forall_and] at mp mn
    have g := sub (mp ⟨ha, by simp [Anchor]⟩) (mn ⟨ha, by simp [conj, Anchor]⟩)
    rw [eval_append, eval_append, eval_cons, eval_nil, mul_one,
      ← mul_sub, h.diff, mul_smul_comm] at g
    simpa only [inv_smul_smul₀ h.d_pos.ne'] using smul (S.d t)⁻¹ g
  have hq : q = q.re • (1 : ℍ) + q.imI • qi + q.imJ • qj + q.imK • (qi * qj) := by
    ext <;> simp [qi, qj]
  rw [hq]
  apply add
  · apply add
    · apply add
      · exact smul _ (m _ (.nil Color.M) (by simp))
      · apply smul
        simpa [h.val_i] using m _ S.wi (by simp [Anchor])
    · apply smul
      simpa using mj _ (.nil Color.M) (by simp)
  · apply smul
    simpa [h.val_i] using mj _ S.wi (by simp [Anchor])

theorem LiveFull.inner_ext (b a : Color) {x y : ℍ}
    (ht : ∀ w, Walk b w a → (∀ z ∈ w, S.Anchor z) →
      ⟪x, S.eval t w⟫ = ⟪y, S.eval t w⟫) : x = y := by
  apply ext_inner_right ℝ
  refine h.span b a _ ht ?_ ?_
  · intros; rw [inner_add_right, inner_add_right]; congr 1
  · intros; rw [real_inner_smul_right, real_inner_smul_right]; congr 1

theorem LiveFull.re_mul_ext (b a : Color) {x y : ℍ}
    (ht : ∀ w, Walk b w a → (∀ z ∈ w, S.Anchor z) →
      (x * S.eval t w).re = (y * S.eval t w).re) : x = y := by
  apply star_injective
  apply h.inner_ext b a
  intro w hw ha
  simpa only [real_inner_quat_def', star_star] using ht w hw ha

theorem LiveFull.val_eq (x : α) (q : ℍ)
    (ht : ∀ w, Walk (src x) w (tgt x) → (∀ z ∈ w, S.Anchor z) →
      t (x :: w) / 2 = (q * S.eval t w).re) : S.val t x = q := by
  apply h.re_mul_ext (src x) (tgt x)
  intro w hw ha
  rw [← eval_cons, h.eval_re (show Walk (tgt x) (x :: w) (tgt x) by simp [hw]), ht w hw ha]

end LiveFullProps
end Token
end Conjectures.Bsd.S3P761CommonSupplyAux.Loop
