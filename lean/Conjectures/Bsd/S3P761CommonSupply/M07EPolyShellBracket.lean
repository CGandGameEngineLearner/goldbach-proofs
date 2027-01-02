import Conjectures.Bsd.S3P761CommonSupply.M06EPolyDiffOp

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/HMat/Cross.lean and RADCOM/C06/EPoly/{Along,Shell,Bracket}.lean. -/

noncomputable section

open Conjectures.Bsd.SeedC03 (Color HMat QMat QRow)

/-! ## Hermitian cross terms (`RADCOM/HMat/Cross.lean`) -/

namespace Conjectures.Bsd.SeedC03

variable {ι κ : Type} (X Y Z : QMat ι κ)

/-- Cross-term, with both summands (twice the Hermitian part). -/
def QMat.cross (X Y : QMat ι κ) : HMat κ :=
  (X + Y).sq - X.sq - Y.sq

@[simp] theorem HMat.mat_cross :
    (X.cross Y).mat = X.adj * Y + Y.adj * X := by
  simp only [QMat.cross, HMat.mat_sub, HMat.mat_sq, QMat.adj_add, QMat.add_mul, QMat.mul_add]
  abel

namespace QMat

theorem sq_add : (X + Y).sq = X.sq + Y.sq + X.cross Y := by
  unfold cross
  abel

theorem cross_comm : X.cross Y = Y.cross X := by
  apply HMat.ext
  rw [HMat.mat_cross, HMat.mat_cross, add_comm]

@[simp] theorem sq_zero : (0 : QMat ι κ).sq = 0 := by
  apply HMat.ext; simp [HMat.mat_sq]

@[simp] theorem sq_neg : (-X).sq = X.sq := by
  apply HMat.ext; simp [HMat.mat_sq]

@[simp] theorem zero_cross : (0 : QMat ι κ).cross X = 0 := by
  simp [cross]

@[simp] theorem cross_zero : X.cross 0 = 0 := by
  simp [cross]

theorem cross_self : X.cross X = (2 : ℝ) • X.sq := by
  apply HMat.ext
  simp [two_smul]

theorem add_cross : (X + Y).cross Z = X.cross Z + Y.cross Z := by
  apply HMat.ext
  simp only [HMat.mat_cross, HMat.mat_add, adj_add, add_mul, mul_add]
  exact add_add_add_comm ..

theorem cross_add : X.cross (Y + Z) = X.cross Y + X.cross Z := by
  rw [cross_comm, add_cross, cross_comm Y, cross_comm Z]

@[simp] theorem neg_cross : (-X).cross Y = -X.cross Y :=
  eq_neg_of_add_eq_zero_left (by rw [← add_cross, neg_add_cancel, zero_cross])

@[simp] theorem cross_neg : X.cross (-Y) = -X.cross Y := by
  rw [cross_comm, neg_cross, cross_comm]

theorem sub_cross : (X - Y).cross Z = X.cross Z - Y.cross Z := by
  simp only [sub_eq_add_neg, add_cross, neg_cross]

theorem cross_sub : X.cross (Y - Z) = X.cross Y - X.cross Z := by
  simp only [sub_eq_add_neg, cross_add, cross_neg]

theorem sq_sub : (X - Y).sq = X.sq + Y.sq - X.cross Y := by
  simp only [sub_eq_add_neg, sq_add, sq_neg, cross_neg]

@[simp] theorem smul_cross (s : ℝ) : (s • X).cross Y = s • X.cross Y := by
  apply HMat.ext
  rw [HMat.mat_cross, HMat.mat_smul, HMat.mat_cross, adj_smul, smul_mul, mul_smul, smul_add]

@[simp] theorem cross_smul (s : ℝ) : X.cross (s • Y) = s • X.cross Y := by
  rw [cross_comm, smul_cross, cross_comm]

theorem sq_smul_aux (s : ℝ) : (s • X).sq = (s ^ 2) • X.sq := by
  apply HMat.ext
  rw [HMat.mat_sq, HMat.mat_smul, HMat.mat_sq, adj_smul, smul_mul, mul_smul, smul_smul, pow_two]

lemma Cols.sq' {X : QMat ι κ} {s : Finset κ} (h : X.Cols s) : X.sq.On s := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    by_contra hi
    apply hij
    change (X.adj * X) i j = 0
    rw [QMat.mul_apply]
    apply finsum_eq_zero_of_forall_eq_zero
    intro k
    have hk : X k i = 0 := by_contra fun hne => hi (h hne)
    simp [hk]
  · intro i j hij
    by_contra hj
    apply hij
    change (X.adj * X) i j = 0
    rw [QMat.mul_apply]
    apply finsum_eq_zero_of_forall_eq_zero
    intro k
    have hk : X k j = 0 := by_contra fun hne => hj (h hne)
    simp [hk]

theorem Cols.cross {X Y : QMat ι κ} {s : Finset κ} (h : X.Cols s) (h' : Y.Cols s) :
    (X.cross Y).On s := by
  have hadd : (X + Y).Cols s := fun i j hij => by
    by_contra hj
    have h1 : X i j = 0 := by_contra fun hne => hj (h hne)
    have h2 : Y i j = 0 := by_contra fun hne => hj (h' hne)
    exact hij (by change X i j + Y i j = 0; rw [h1, h2, add_zero])
  have h1 := hadd.sq'
  have h2 := h.sq'
  have h3 := h'.sq'
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hi
    apply hij
    change ((X + Y).sq.mat i j - X.sq.mat i j) - Y.sq.mat i j = 0
    have e1 : (X + Y).sq.mat i j = 0 := by_contra fun hne => hi (h1.1 hne)
    have e2 : X.sq.mat i j = 0 := by_contra fun hne => hi (h2.1 hne)
    have e3 : Y.sq.mat i j = 0 := by_contra fun hne => hi (h3.1 hne)
    rw [e1, e2, e3]; simp
  · by_contra hj
    apply hij
    change ((X + Y).sq.mat i j - X.sq.mat i j) - Y.sq.mat i j = 0
    have e1 : (X + Y).sq.mat i j = 0 := by_contra fun hne => hj (h1.2 hne)
    have e2 : X.sq.mat i j = 0 := by_contra fun hne => hj (h2.2 hne)
    have e3 : Y.sq.mat i j = 0 := by_contra fun hne => hj (h3.2 hne)
    rw [e1, e2, e3]; simp

lemma TintRay.add {x y : QRow ℕ} {c : Color} (hx : x.TintRay c) (hy : y.TintRay c) :
    (x + y).TintRay c := by
  refine ⟨fun i j hij => ?_, fun i j => add_mem (hx.mem i j) (hy.mem i j)⟩
  by_cases h1 : x i j = 0
  · exact hy.color (by intro h2; exact hij (by change x i j + y i j = 0; rw [h1, h2, add_zero]))
  · exact hx.color h1

lemma TintRay.sub {x y : QRow ℕ} {c : Color} (hx : x.TintRay c) (hy : y.TintRay c) :
    (x - y).TintRay c := by
  refine ⟨fun i j hij => ?_, fun i j => sub_mem (hx.mem i j) (hy.mem i j)⟩
  by_cases h1 : x i j = 0
  · exact hy.color (by intro h2; exact hij (by change x i j - y i j = 0; rw [h1, h2, sub_zero]))
  · exact hx.color h1

end QMat
end Conjectures.Bsd.SeedC03

/-! ## Affinity, Shell, and Bracket calculus (`RADCOM/C06/EPoly/{Along,Shell,Bracket}.lean`) -/

namespace Conjectures.Bsd.RadcomMegaC04C06.Eul

open scoped RealInnerProductSpace Quaternion
open Polynomial

namespace Poly

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Affinity along `v`. -/
def Along (p : Poly E) (v : E) : Prop := DiffOp.d v ^ 2 • p = 0

theorem polyAlong_iff (p : Poly (HMat ℕ)) (v : HMat ℕ) :
    PolyAlong p v ↔ p.Along v := by
  unfold PolyAlong Along
  constructor
  · intro h
    ext x
    have hx := congrFun h x
    rw [diffOpApply_eq_smul] at hx
    exact hx
  · intro h
    funext x
    rw [diffOpApply_eq_smul, h, zero_apply]
    rfl

variable {p q : Poly E} {v : E}

namespace Along

theorem sq (h : p.Along v) : DiffOp.d v ^ 2 • p = 0 := h
theorem zero : (0 : Poly E).Along v := smul_zero _
theorem add (hp : p.Along v) (hq : q.Along v) : (p + q).Along v := by
  rw [Along, smul_add, hp.sq, hq.sq, add_zero]
theorem neg (hp : p.Along v) : (-p).Along v := by rw [Along, smul_neg, hp.sq, neg_zero]
theorem sub (hp : p.Along v) (hq : q.Along v) : (p - q).Along v := by
  rw [Along, smul_sub, hp.sq, hq.sq, sub_self]
theorem smul (hp : p.Along v) (r : ℝ) : (r • p).Along v := by
  rw [Along, smul_comm, hp.sq, smul_zero]
theorem op (hp : p.Along v) (A : DiffOp E) : (A • p).Along v := by
  rw [Along, smul_comm, hp.sq, smul_zero]
theorem sum {ι : Type*} {s : Finset ι} {f : ι → Poly E}
    (h : ∀ i ∈ s, (f i).Along v) : (∑ i ∈ s, f i).Along v := by
  rw [Along, Finset.smul_sum]; exact Finset.sum_eq_zero h
theorem smul_dir (hp : p.Along v) (r : ℝ) : p.Along (r • v) := by
  rw [Along, map_smul, _root_.smul_pow, smul_assoc, hp.sq, smul_zero]
theorem aff {L : F →L[ℝ] E} {w : F} (hp : p.Along (L w)) (x : E) : (aff L x p).Along w := by
  rw [Along, smul_aff, map_pow, DiffOp.push_d, hp.sq, map_zero]
theorem comp {L : F →L[ℝ] E} {w : F} (hp : p.Along (L w)) : (comp L p).Along w := by
  rw [comp_eq_aff]; exact hp.aff _
theorem shift (hp : p.Along v) (x : E) : (shift x p).Along v := by
  rw [Along, smul_shift, hp.sq, map_zero]

end Along

@[simp] theorem along_zero_dir (p : Poly E) : p.Along 0 := by
  rw [Along, map_zero, zero_pow (by norm_num), zero_smul]

theorem derivative_line (p : Poly E) (x v : E) :
    derivative (line x v p) = line x v (DiffOp.d v • p) := by
  induction p using Poly.induction with
  | algebraMap r => rw [line_const, derivative_C, d_const, map_zero]
  | lin L =>
    rw [line_lin, d_lin, line_const, map_add, derivative_C, derivative_mul, derivative_X,
      derivative_C, mul_zero, add_zero, one_mul, zero_add]
  | add p q hp hq => simp only [map_add, smul_add, hp, hq]
  | mul p q hp hq => simp only [map_add, map_mul, derivative_mul, d_mul, hp, hq]

theorem line_eq_const (h : DiffOp.d v • p = 0) (x : E) : line x v p = C (p x) := by
  rw [eq_C_of_derivative_eq_zero (p := line x v p)
    (by rw [derivative_line, h, map_zero]), coeff_zero_line]

theorem eval_add_of_d_zero (h : DiffOp.d v • p = 0) (x : E) : p (x + v) = p x := by
  simpa using congrArg (eval (1 : ℝ)) (line_eq_const h x)

theorem Along.line_eq (h : p.Along v) (x : E) :
    line x v p = C (p x) + Polynomial.X * C ((DiffOp.d v • p) x) := by
  have h' : DiffOp.d v • (DiffOp.d v • p) = 0 := by rw [← mul_smul, ← pow_two, h.sq]
  rw [← sub_eq_iff_eq_add]
  have hd : derivative (line x v p - Polynomial.X * C ((DiffOp.d v • p) x)) = 0 := by
    rw [map_sub, derivative_line, line_eq_const h', derivative_mul, derivative_X, derivative_C,
      one_mul, mul_zero, add_zero, sub_self]
  rw [eq_C_of_derivative_eq_zero hd, coeff_sub, coeff_zero_line, coeff_mul_C]
  simp

theorem Along.eval_add_smul (h : p.Along v) (x : E) (t : ℝ) :
    p (x + t • v) = p x + t * (DiffOp.d v • p) x := by
  rw [← eval_line, h.line_eq, eval_add, eval_mul, eval_X, eval_C, eval_C]

theorem Along.eval_add (h : p.Along v) (x : E) :
    p (x + v) = p x + (DiffOp.d v • p) x := by simpa using h.eval_add_smul x 1

theorem Along.d_eval (h : p.Along v) (x : E) :
    (DiffOp.d v • p) x = p (x + v) - p x := by rw [h.eval_add, add_sub_cancel_left]

theorem Along.shift_eq (h : p.Along v) : Poly.shift v p = (1 + DiffOp.d v) • p := by
  ext x; rw [shift_apply, h.eval_add, add_smul, one_smul, add_apply]

end Poly

/-! ### `PolyPins`, `PolyShell`, `PolySunny` lemmas -/

namespace PolyPins
variable {p q : Poly (HMat ℕ)} {s t : Finset ℕ}

lemma zero : PolyPins (0 : Poly (HMat ℕ)) s := ⟨fun _ => by simp⟩
lemma one : PolyPins (1 : Poly (HMat ℕ)) s := ⟨fun _ => by simp⟩
lemma add (hp : PolyPins p s) (hq : PolyPins q s) : PolyPins (p + q) s :=
  ⟨fun h => by rw [Poly.add_apply, Poly.add_apply, hp.same h, hq.same h]⟩
lemma sub (hp : PolyPins p s) (hq : PolyPins q s) : PolyPins (p - q) s :=
  ⟨fun h => by rw [Poly.sub_apply, Poly.sub_apply, hp.same h, hq.same h]⟩
lemma neg (hp : PolyPins p s) : PolyPins (-p) s :=
  ⟨fun h => by rw [Poly.neg_apply, Poly.neg_apply, hp.same h]⟩
lemma mul (hp : PolyPins p s) (hq : PolyPins q s) : PolyPins (p * q) s :=
  ⟨fun h => by rw [Poly.mul_apply, Poly.mul_apply, hp.same h, hq.same h]⟩
lemma smul (hp : PolyPins p s) (r : ℝ) : PolyPins (r • p) s :=
  ⟨fun h => by rw [Poly.smul_apply, Poly.smul_apply, hp.same h]⟩
lemma shift (hp : PolyPins p s) (W : HMat ℕ) : PolyPins (Poly.shift W p) s :=
  ⟨fun h => by
    rw [Poly.shift_apply, Poly.shift_apply]
    exact hp.same fun X hc hs => by rw [inner_add_left, inner_add_left, h _ hc hs]⟩
lemma mono (hp : PolyPins p s) (h : s ⊆ t) : PolyPins p t :=
  ⟨fun hh => hp.same fun X hc hs => hh X hc ⟨fun _ _ h0 => h (hs.1 h0), fun _ _ h0 => h (hs.2 h0)⟩⟩
lemma op (hp : PolyPins p s) (A : DiffOp (HMat ℕ)) : PolyPins (A • p) s := by
  constructor
  intro W V h
  have he : Poly.shift W p = Poly.shift V p := by
    ext X
    rw [Poly.shift_apply, Poly.shift_apply]
    exact hp.same fun Y hc hs => by rw [inner_add_left, inner_add_left, h _ hc hs]
  have he' := congrArg (A • ·) he
  rw [Poly.smul_shift, Poly.smul_shift] at he'
  simpa using congrArg (fun q : Poly _ => q 0) he'

end PolyPins

namespace PolyShell
variable {p q : Poly (HMat ℕ)} {s t : Finset ℕ}

lemma along' (hp : PolyShell p s) {x : QRow ℕ} {c : Color} (hx : x.TintRay c) : p.Along x.sq :=
  (Poly.polyAlong_iff p x.sq).mp (hp.along hx)

lemma zero : PolyShell (0 : Poly (HMat ℕ)) s :=
  ⟨.zero, fun _ => (Poly.polyAlong_iff _ _).mpr .zero⟩

lemma one : PolyShell (1 : Poly (HMat ℕ)) s :=
  ⟨.one, fun _ => (Poly.polyAlong_iff _ _).mpr (by simp [Poly.Along, pow_two, mul_smul])⟩

lemma add (hp : PolyShell p s) (hq : PolyShell q s) : PolyShell (p + q) s :=
  ⟨hp.toPolyPins.add hq.toPolyPins, fun h =>
    (Poly.polyAlong_iff _ _).mpr ((hp.along' h).add (hq.along' h))⟩

lemma sub (hp : PolyShell p s) (hq : PolyShell q s) : PolyShell (p - q) s :=
  ⟨hp.toPolyPins.sub hq.toPolyPins, fun h =>
    (Poly.polyAlong_iff _ _).mpr ((hp.along' h).sub (hq.along' h))⟩

lemma neg (hp : PolyShell p s) : PolyShell (-p) s :=
  ⟨hp.toPolyPins.neg, fun h => (Poly.polyAlong_iff _ _).mpr (hp.along' h).neg⟩

lemma smul (hp : PolyShell p s) (r : ℝ) : PolyShell (r • p) s :=
  ⟨hp.toPolyPins.smul r, fun h => (Poly.polyAlong_iff _ _).mpr ((hp.along' h).smul r)⟩

lemma mono (hp : PolyShell p s) (h : s ⊆ t) : PolyShell p t :=
  ⟨hp.toPolyPins.mono h, hp.along⟩

lemma shift (hp : PolyShell p s) (W : HMat ℕ) : PolyShell (Poly.shift W p) s :=
  ⟨hp.toPolyPins.shift W, fun h => (Poly.polyAlong_iff _ _).mpr ((hp.along' h).shift W)⟩

lemma op (hp : PolyShell p s) (A : DiffOp (HMat ℕ)) : PolyShell (A • p) s :=
  ⟨hp.toPolyPins.op A, fun h => (Poly.polyAlong_iff _ _).mpr ((hp.along' h).op A)⟩

end PolyShell

namespace DiffOp.On
variable {s t : Finset ℕ} {A B : DiffOp (HMat ℕ)}

lemma zero : DiffOp.On 0 s := fun _ _ => map_zero _
lemma one : DiffOp.On 1 s := fun _ _ => map_one _
lemma mono (ha : A.On s) (h : s ⊆ t) : A.On t :=
  fun _ hf => ha fun x hx => hf x ⟨fun _ _ h0 => h (hx.1 h0), fun _ _ h0 => h (hx.2 h0)⟩
lemma d {v : HMat ℕ} (h : v.On s) : (DiffOp.d v).On s :=
  fun _ hf => by rw [DiffOp.push_d, hf v h]
lemma add (ha : A.On s) (hb : B.On s) : (A + B).On s :=
  fun _ hf => by rw [map_add, ha hf, hb hf]
lemma neg (ha : A.On s) : (-A).On s :=
  fun _ hf => by rw [map_neg, ha hf]
lemma sub (ha : A.On s) (hb : B.On s) : (A - B).On s :=
  fun _ hf => by rw [map_sub, ha hf, hb hf]
lemma mul (ha : A.On s) (hb : B.On s) : (A * B).On s :=
  fun _ hf => by rw [map_mul, ha hf, hb hf]
lemma smul (ha : A.On s) (r : ℝ) : (r • A).On s :=
  fun _ hf => by rw [map_smul, ha hf]
lemma pow (ha : A.On s) (n : ℕ) : (A ^ n).On s :=
  fun _ hf => by rw [map_pow, ha hf]

end DiffOp.On

/-! ### Bracket calculus (`Bracket.lean`) -/

section Bracket
variable (x y z : QRow ℕ)

@[simp] lemma ux_zero : ux 0 = 0 := by rw [ux, QMat.sq_zero, map_zero]
@[simp] lemma ux_neg : ux (-x) = ux x := by rw [ux, QMat.sq_neg, ux]

lemma ux_smul (r : ℝ) : ux (r • x) = r ^ 2 • ux x := by
  unfold ux
  rw [QMat.sq_smul_aux, map_smul]

lemma bra_eq_neg_d_cross : bra x y = -DiffOp.d (x.cross y) := by
  unfold bra ux
  rw [QMat.sq_sub, map_sub, map_add]
  abel

lemma ux_add : ux (x + y) = ux x + ux y - bra x y := by
  rw [bra_eq_neg_d_cross]
  unfold ux
  rw [QMat.sq_add, map_add, map_add, sub_neg_eq_add]

lemma ux_sub : ux (x - y) = ux x + ux y + bra x y := by
  unfold bra; abel

lemma bra_comm : bra x y = bra y x := by
  rw [bra_eq_neg_d_cross, QMat.cross_comm, ← bra_eq_neg_d_cross]

lemma br_comm (i j) : br i j = br j i := bra_comm ..

lemma bra_self : bra x x = -(2 * ux x) := by
  rw [bra, sub_self, ux_zero, two_mul]
  abel

def braLinear : QRow ℕ →ₗ[ℝ] DiffOp (HMat ℕ) where
  toFun := bra x
  map_add' := by
    intro y z
    rw [bra_eq_neg_d_cross, bra_eq_neg_d_cross, bra_eq_neg_d_cross,
      QMat.cross_add, map_add, neg_add]
  map_smul' := by
    intro r y
    rw [bra_eq_neg_d_cross, bra_eq_neg_d_cross, QMat.cross_smul, map_smul, smul_neg]
    rfl

@[simp] lemma braLinear_apply : braLinear x y = bra x y := rfl
@[simp] lemma bra_zero_left : bra 0 x = 0 := by simp [bra]
@[simp] lemma bra_zero_right : bra x 0 = 0 := by simp [bra]
@[simp] lemma bra_neg_right : bra x (-y) = -bra x y := map_neg (braLinear x) y
@[simp] lemma bra_neg_left : bra (-x) y = -bra x y := by
  rw [bra_comm, bra_neg_right, bra_comm]
lemma bra_add_right : bra x (y + z) = bra x y + bra x z := map_add (braLinear x) y z
lemma bra_add_left : bra (x + y) z = bra x z + bra y z := by
  rw [bra_comm, bra_add_right, bra_comm z x, bra_comm z y]
lemma bra_sub_right : bra x (y - z) = bra x y - bra x z := map_sub (braLinear x) y z
lemma bra_sub_left : bra (x - y) z = bra x z - bra y z := by
  rw [bra_comm, bra_sub_right, bra_comm z x, bra_comm z y]
lemma bra_smul_right (r : ℝ) : bra x (r • y) = r • bra x y := map_smul (braLinear x) r y
lemma bra_smul_left (r : ℝ) : bra (r • x) y = r • bra x y := by
  rw [bra_comm, bra_smul_right, bra_comm]
lemma bra_sum_right {ι : Type*} (s : Finset ι) (f : ι → QRow ℕ) :
    bra x (∑ i ∈ s, f i) = ∑ i ∈ s, bra x (f i) := map_sum (braLinear x) f s
lemma bra_sum_left {ι : Type*} (s : Finset ι) (f : ι → QRow ℕ) :
    bra (∑ i ∈ s, f i) x = ∑ i ∈ s, bra (f i) x := by
  rw [bra_comm, bra_sum_right]; exact Finset.sum_congr rfl fun _ _ => bra_comm ..

lemma bra_slide (q : ℍ) :
    bra (QMat.scalar q * x) y = bra x (QMat.scalar (star q) * y) := by
  have h : (QMat.scalar q * x).cross y = x.cross (QMat.scalar (star q) * y) := by
    apply HMat.ext
    have hadj (r : ℍ) : (QMat.scalar r).adj = QMat.scalar (star r) := by
      apply QMat.ext; intro i j
      by_cases hij : i = j
      · subst hij; simp [QMat.adj, QMat.scalar]
      · simp [QMat.adj, QMat.scalar]
    simp only [HMat.mat_cross, QMat.adj_mul, hadj, star_star, QMat.mul_assoc]
  rw [bra_eq_neg_d_cross, h, ← bra_eq_neg_d_cross]

variable {x y z} {s : Finset ℕ}

lemma ux_on (hx : x.Cols s) : (ux x).On s := .d hx.sq'

lemma bra_on (hx : x.Cols s) (hy : y.Cols s) : (bra x y).On s := by
  rw [bra_eq_neg_d_cross]
  exact .neg (.d (hx.cross hy))

end Bracket

namespace PolyShell

variable {p : Poly (HMat ℕ)} {s : Finset ℕ} {c : Color} {x y z : QRow ℕ}
variable (hp : PolyShell p s)
include hp

lemma ux_sq (hx : x.TintRay c) : ux x ^ 2 • p = 0 := (hp.along' hx).sq

omit hp in
private lemma kill_of_double {A : DiffOp (HMat ℕ)} (h : (A + A) • p = 0) : A • p = 0 := by
  ext W
  have hW : ((A + A) • p) W = 0 := by rw [h, Poly.zero_apply]
  rw [add_smul, Poly.add_apply] at hW
  rw [Poly.zero_apply]
  linarith

lemma bra_sq (hx : x.TintRay c) (hy : y.TintRay c) :
    (bra x y ^ 2 + 2 * (ux x * ux y)) • p = 0 := by
  apply kill_of_double
  have alg :
      (bra x y ^ 2 + 2 * (ux x * ux y)) + (bra x y ^ 2 + 2 * (ux x * ux y)) =
      ux (x + y) ^ 2 + ux (x - y) ^ 2 - (ux x ^ 2 + ux y ^ 2) - (ux x ^ 2 + ux y ^ 2) := by
    rw [ux_add, ux_sub]; ring
  rw [alg]
  simp only [add_smul, sub_smul, hp.ux_sq (QMat.TintRay.add hx hy),
    hp.ux_sq (QMat.TintRay.sub hx hy), hp.ux_sq hx, hp.ux_sq hy, add_zero, sub_zero]

lemma contract_sub (hx : x.TintRay c) (hy : y.TintRay c) (hz : z.TintRay c) :
    (bra x y * bra y z - ux y * bra x z) • p = 0 := by
  apply kill_of_double
  have alg :
      (bra x y * bra y z - ux y * bra x z) + (bra x y * bra y z - ux y * bra x z) =
      (bra y (x + z) ^ 2 + 2 * (ux y * ux (x + z))) -
      (bra y x ^ 2 + 2 * (ux y * ux x)) -
      (bra y z ^ 2 + 2 * (ux y * ux z)) := by
    rw [ux_add, bra_add_right, bra_comm x y]
    ring
  rw [alg, sub_smul, sub_smul, hp.bra_sq hy (QMat.TintRay.add hx hz), hp.bra_sq hy hx,
    hp.bra_sq hy hz, sub_zero, sub_zero]

lemma contract (hx : x.TintRay c) (hy : y.TintRay c) (hz : z.TintRay c) :
    (bra x y * bra y z) • p = (ux y * bra x z) • p :=
  sub_eq_zero.mp (by rw [← sub_smul]; exact hp.contract_sub hx hy hz)

lemma endpoint (hx : x.TintRay c) (hy : y.TintRay c) :
    (ux x * bra x y) • p = 0 := by
  have h := hp.contract hx hx hy
  rw [bra_self, two_mul, neg_mul, neg_smul, add_mul, add_smul] at h
  ext W
  have hW := congrArg (fun q : Poly (HMat ℕ) => q W) h
  rw [Poly.neg_apply, Poly.add_apply] at hW
  rw [Poly.zero_apply]
  linarith

lemma plucker {w : QRow ℕ} (hx : x.TintRay c) (hy : y.TintRay c)
    (hz : z.TintRay c) (hw : w.TintRay c) :
    (bra x y * bra z w + bra x z * bra y w + bra x w * bra y z) • p = 0 := by
  have alg :
      (bra x y * bra z w + bra x z * bra y w + bra x w * bra y z) =
      (bra x (y + z) * bra (y + z) w - ux (y + z) * bra x w) -
      (bra x y * bra y w - ux y * bra x w) -
      (bra x z * bra z w - ux z * bra x w) := by
    rw [bra_add_right, bra_add_left, ux_add]
    ring
  rw [alg, sub_smul, sub_smul, hp.contract_sub hx (QMat.TintRay.add hy hz) hw,
    hp.contract_sub hx hy hw, hp.contract_sub hx hz hw, sub_zero, sub_zero]

lemma eval_add_smul_sq (hx : x.TintRay c) (W) (r : ℝ) :
    p (W + r • x.sq) = p W + r * (ux x • p) W :=
  (hp.along' hx).eval_add_smul W r

lemma eval_add_sq (hx : x.TintRay c) (W) :
    p (W + x.sq) = p W + (ux x • p) W :=
  (hp.along' hx).eval_add W

lemma eval_ux_add (hx : x.TintRay c) (W) (r : ℝ) :
    (ux x • p) (W + r • x.sq) = (ux x • p) W := by
  rw [(hp.op _).eval_add_smul_sq hx, ← mul_smul, ← sq, hp.ux_sq hx]
  simp

lemma eval_endpoint (hx : x.TintRay c) (hy : y.TintRay c) (W) (r : ℝ) :
    (bra x y • p) (W + r • x.sq) = (bra x y • p) W := by
  rw [(hp.op _).eval_add_smul_sq hx, ← mul_smul, hp.endpoint hx hy]
  simp

end PolyShell
end Conjectures.Bsd.RadcomMegaC04C06.Eul
