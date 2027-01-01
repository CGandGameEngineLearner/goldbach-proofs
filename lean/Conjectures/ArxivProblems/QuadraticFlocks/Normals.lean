import Mathlib
import Conjectures.ArxivProblems.QuadraticFlocks.Interpolation

/-!
# Null normals on the residual

In the dual quadratic expression, discard a multiple of the
residual before bounding degree. A local quadratic calculation on
the remaining rational roots and another descent make the dual
expression vanish modulo the residual.
-/

/-! Correcting the derivatives for the weight-one quadratic form. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

namespace Below

variable {n : ℕ} {f g : Ring3 K}

lemma norm (h : Below n f) : Below (n+1) (quad K * f) := by
  apply Below.succ
  cases n with
  | zero => rw [h.2 rfl, mul_zero]; exact Bound.zero _
  | succ k => exact h.1.norm

lemma trans (hg : Below n g) (e : f = g) : Below n f := e.symm ▸ hg

end Below

def part (F W : Ring3 K) (i : Axis) :=
  pderiv i F - pderiv i (quad K) * W

def traceError (n : ℕ) (F W : Ring3 K) :=
  X .x * pderiv .x F + X .y * pderiv .y F + X .z * pderiv .z F - quad K * W - (n : Ring3 K)*F

structure LiftData (n : ℕ) (F W : Ring3 K) : Prop where
  dW : Below n W
  parts : ∀ i, Below n (part F W i)
  trace : Below n (traceError n F W)

namespace LiftData

variable {n : ℕ} {F G V W : Ring3 K}

lemma add (h : LiftData n F W) (j : LiftData n G V) : LiftData n (F+G) (W+V) := by
  refine ⟨h.dW.add j.dW,fun i => ((h.parts i).add (j.parts i)).trans ?_,
    (h.trace.add j.trace).trans ?_⟩
  · simp only [part,map_add]; ring
  · simp only [traceError,map_add]; ring

lemma coord (h : LiftData n F W) (d : Bound n F) (i : Axis) :
    LiftData (n+1) (X i * F) (X i * W) := by
  refine ⟨h.dW.coord i,fun j => ?_,(h.trace.coord i).trans ?_⟩
  · have t : Below (n+1) (pderiv j (X i) * F) := by
      by_cases e : i = j
      · subst i; rw [pderiv_X_self,one_mul]; exact Below.succ d
      · rw [pderiv_X_of_ne e,zero_mul]; exact Below.zero _
    refine (t.add ((h.parts j).coord i)).trans ?_
    unfold part
    rw [pderiv_mul]
    ring
  · cases i <;> simp [traceError,pderiv_X] <;> ring

lemma norm (h : LiftData n F W) (d : Bound n F) :
    LiftData (n+1) (quad K * F) (F + quad K * W) := by
  refine ⟨(Below.succ d).add h.dW.norm,fun i => (h.parts i).norm.trans ?_,h.trace.norm.trans ?_⟩
  · unfold part
    rw [pderiv_mul]
    ring
  · simp [traceError,quad,pderiv_X]
    ring

end LiftData

lemma Bound.lift {n : ℕ} {F : Ring3 K} (h : Bound n F) : ∃ W, LiftData n F W := by
  induction h with
  | c n c =>
    refine ⟨0,Below.zero _,fun i => ?_,?_⟩
    · simpa [part] using Below.zero (K:=K) n
    · cases n with
      | zero => simpa [traceError] using Below.zero (K:=K) 0
      | succ k =>
        apply Below.succ
        refine (Bound.c k (-((↑(k+1) : K) * c))).trans ?_
        simp [traceError]
  | add _ _ i j =>
    obtain ⟨w,hw⟩ := i
    obtain ⟨v,hv⟩ := j
    exact ⟨_,hw.add hv⟩
  | coord hf i hi =>
    obtain ⟨w,hw⟩ := hi
    exact ⟨_,hw.coord hf i⟩
  | norm hf hi =>
    obtain ⟨w,hw⟩ := hi
    exact ⟨_,hw.norm hf⟩

end ConeFlocks

end

/-! The dual norm has filtered degree at most twice the degree minus two modulo the original polynomial. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

def dual (F : Ring3 K) := 4 * pderiv .x F * pderiv .y F + pderiv .z F ^ 2

lemma dual_small {n : ℕ} {F : Ring3 K} (d : Bound n F) :
    ∃ E H, Bound (2*n-2) E ∧ dual F = E + H*F := by
  obtain ⟨W,k⟩ := d.lift
  have d₁ := (((k.parts .x).1.mul (k.parts .y).1).smul 4).mono
    (show n-1+(n-1) ≤ 2*n-2 by omega)
  have d₂ := ((k.parts .z).1.pow 2).mono (show 2*(n-1) ≤ 2*n-2 by omega)
  have d₃ := ((k.dW.1.mul k.trace.1).smul 4).mono (show n-1+(n-1) ≤ 2*n-2 by omega)
  refine ⟨_,4*W*(n : Ring3 K),(d₁.add d₂).add d₃,?_⟩
  simp [part, dual, traceError, quad, pderiv_X,map_ofNat]
  ring

end ConeFlocks

end

/-! A second-order test for a null normal at rational intersections. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

/-- Contraction with the adjugate of a symmetric matrix. -/
def adj (h : Axis → Axis → K) (u : Axis → K) : K :=
  (h .y .y * h .z .z - h .y .z^2)*u .x^2 +
  (h .x .x * h .z .z - h .x .z^2)*u .y^2 +
  (h .x .x * h .y .y - h .x .y^2)*u .z^2 +
  2*(h .x .z * h .y .z - h .x .y * h .z .z)*u .x*u .y +
  2*(h .x .y * h .y .z - h .x .z * h .y .y)*u .x*u .z +
  2*(h .x .y * h .x .z - h .y .z * h .x .x)*u .y*u .z

lemma adj_zero (b c u : Axis → K) :
    adj (fun i j => 2*b i*b j + c i*u j + c j*u i) u = 0 := by
  unfold adj
  ring

def grad (a : Pt K) (F : Ring3 K) (i : Axis) : K := point a (pderiv i F)

def hessian (a : Pt K) (F : Ring3 K) (i j : Axis) : K := grad a (pderiv i F) j

lemma hessian_mul (a : Pt K) (f g : Ring3 K) (hf : point a f = 0) (hg : point a g = 0)
    (i j : Axis) :
    hessian a (f*g) i j = grad a f i * grad a g j + grad a f j * grad a g i := by
  unfold hessian grad
  rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul]
  simp only [map_add,map_mul,hf,hg,zero_mul,mul_zero,zero_add,add_zero]

@[simp] lemma pd_two (i : Axis) : pderiv i (2 : Ring3 K) = 0 := by
  rw [← map_ofNat (C : K →+* Ring3 K) 2]
  exact pderiv_C

variable [Fintype K]

lemma hessian_frob (a : Pt K) : hessian a (frobNorm (Fintype.card K)) =
    hessian a (quad K) := by
  funext i j
  have h0 : (Fintype.card K : Ring3 K) = 0 := poly_card_cast
  cases i <;> cases j <;>
    simp [hessian, grad, frobNorm, quad, h0, pderiv_X]

lemma dual_at {B P D : Ring3 K} {a : Pt K} (e : residual B = P * D)
    (hp : point a P = 0) (hd : point a D = 0) :
    point a (dual D) = 0 := by
  have hb : point a B = 0 := by
    have t := congrArg (point a) e
    simpa [residual,hp] using t
  have w := adj_zero (grad a B) (grad a P) (grad a D)
  have u : hessian a (quad K) = fun i j =>
      2 * grad a B i * grad a B j + grad a P i * grad a D j + grad a P j * grad a D i := by
    rw [← hessian_frob]
    have z : frobNorm (Fintype.card K) = B*B+P*D := by rw [add_comm]; exact sub_eq_iff_eq_add.mp (by simpa only [sq,residual] using e)
    rw [z]
    funext i j
    have s := hessian_mul a B B hb hb i j
    have t := hessian_mul a P D hp hd i j
    simp only [hessian,grad,map_add] at s t ⊢
    rw [s,t]
    ring
  rw [← u] at w
  have h : adj (hessian a (quad K)) (grad a D) = -point a (dual D) := by
    simp [adj,hessian,grad,quad,pderiv_X,dual,map_ofNat]
    ring_nf
    simp
  exact neg_eq_zero.mp (h.symm.trans w)

end ConeFlocks

end

/-! A divisibility test on the remaining roots of many marked pencils. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [Fintype K] {T S : Finset (Pt K)} {B D E : Ring3 K} {a : Pt K}

def Hits [DecidableEq K] (T S : Finset (Pt K)) (E D : Ring3 K) : Prop :=
  ∀ a ∈ S, ∀ r t, (ray a r D).eval t = 0 →
    (ray a r (product (T.erase a))).eval t ≠ 0 → (ray a r E).eval t = 0

lemma Hits.share [DecidableEq K] (hit : Hits T S E D) (e : residual B = product T * D)
    (hT : Admits T) (sub : S ⊆ T) (ha : a ∈ S) :
    Share a (Fintype.card K - T.card) E D := by
  intro r
  obtain ⟨A,hA,h⟩ := holes e hT (sub ha) r
  refine ⟨A,hA,fun t ht => ?_⟩
  obtain ⟨hn,hd,hp⟩ := h t ht
  exact ⟨hn,hit a ha r t hd hp,hd⟩

omit [Fintype K] in
lemma Hits.remove [DecidableEq K] {L V : Ring3 K}
    (hit : Hits T S E D) (ha : a ∈ T) (w : E - D * V = cone a * L) :
    Hits T (S.erase a) L D := by
  intro b hb r t hd hp
  have hv := hit b (mem_of_mem_erase hb) r t hd hp
  have hne : (ray b r (cone a)).eval t ≠ 0 := by
    intro hz
    apply hp
    rw [product, map_prod, Polynomial.eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨(ne_of_mem_erase hb).symm, ha⟩) hz
  have eq := congrArg (fun f => (ray b r f).eval t) w
  simp only [map_sub,map_mul,Polynomial.eval_sub,Polynomial.eval_mul,hv,hd,zero_mul,
    sub_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left hne

lemma descend_marks [DecidableEq K] (hT : Admits T) (e : residual B = product T * D)
    (dD : Bound (Fintype.card K - T.card) D) {s : ℕ} (height : Bound s E)
    (low : 2*s < Fintype.card K) (enough : s < S.card) (sub : S ⊆ T)
    (hit : Hits T S E D) : D ∣ E := by
  induction s using Nat.strong_induction_on generalizing S E with
  | ind s ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_le s |>.trans_lt enough)
    obtain ⟨V,dv,hv⟩ := splice height dD (unit_center e (sub ha)) (hit.share e hT sub ha)
    obtain ⟨L,hL,w⟩ := (height.sub dv).divide low a hv
    have hl : D ∣ L := by
      by_cases hs : s = 0
      · rw [hL.2 hs]; exact dvd_zero _
      exact ih (s-1) (by omega) hL.1 (by omega)
        (by rw [card_erase_of_mem ha]; omega)
        ((erase_subset a S).trans sub) (hit.remove (sub ha) w)
    rw [sub_eq_iff_eq_add.mp w]
    exact dvd_add (dvd_mul_of_dvd_right hl _) (dvd_mul_right _ _)

end ConeFlocks

end

/-! Globalizing the null condition. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [Fintype K] {T : Finset (Pt K)} {B D : Ring3 K}

/-- Small deficiency forces the gradient to be null modulo the residual polynomial. -/
lemma null_normal (hT : Admits T) (e : residual B = product T * D)
    (dD : Bound (Fintype.card K - T.card) D)
    (small : 4*(Fintype.card K - T.card) < Fintype.card K + 5)
    (odd : Fintype.card K % 2 = 1) : D ∣ dual D := by
  classical
  obtain ⟨E,H,dE,w⟩ := dual_small dD
  have hit : Hits T T E D := by
    intro a ha r t hd _
    have hp : (ray a r (product T)).eval t = 0 := by
      rw [product,map_prod,Polynomial.eval_prod]
      exact prod_eq_zero ha (by simp)
    have hu : (ray a r (dual D)).eval t = 0 := by
      rw [origin_ray_eq] at hp hd ⊢
      exact dual_at e hp hd
    rw [w,map_add,map_mul,Polynomial.eval_add,Polynomial.eval_mul,hd,mul_zero,add_zero] at hu
    exact hu
  have := Fintype.one_lt_card (α:=K)
  have hE := descend_marks hT e dD dE (by omega) (by omega) (Subset.refl T) hit
  rw [w]
  exact dvd_add hE (dvd_mul_left _ _)

end ConeFlocks

end
