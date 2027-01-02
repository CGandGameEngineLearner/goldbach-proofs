import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.EPolyTests
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/EPoly/{Poly,Line,DiffOp}.lean. -/

noncomputable section
namespace Conjectures.Bsd.RadcomMegaC04C06.Eul

open Conjectures.Bsd.SeedC03 (HMat)

variable {X Y Z : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Poly

@[ext]
theorem ext {p q : Poly X} (h : ∀ x, p x = q x) : p = q :=
  DFunLike.ext _ _ h

variable (p q : Poly X) (x : X) (r : ℝ)

@[simp] theorem ev_apply : ev x p = p x := rfl
@[simp] theorem algebraMap_apply : algebraMap ℝ (Poly X) r x = r := rfl
@[simp] theorem zero_apply : (0 : Poly X) x = 0 := rfl
@[simp] theorem one_apply : (1 : Poly X) x = 1 := rfl
@[simp] theorem natCast_apply (n : ℕ) : (n : Poly X) x = n := map_natCast (ev x) _
@[simp] theorem intCast_apply (n : ℤ) : (n : Poly X) x = n := map_intCast (ev x) _
@[simp] theorem ofNat_apply (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : Poly X) x = OfNat.ofNat n := map_ofNat (ev x) _
@[simp] theorem add_apply : (p + q) x = p x + q x := rfl
@[simp] theorem sub_apply : (p - q) x = p x - q x := rfl
@[simp] theorem neg_apply : (-p) x = -p x := rfl
@[simp] theorem mul_apply : (p * q) x = p x * q x := rfl
@[simp] theorem pow_apply (n : ℕ) : (p ^ n) x = p x ^ n := map_pow (ev x) _ _
@[simp] theorem smul_apply : (r • p) x = r * p x := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Poly X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := map_sum (ev x) f s

@[simp] theorem prod_apply {ι : Type*} (s : Finset ι) (f : ι → Poly X) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := map_prod (ev x) f s

@[simp] theorem lin_apply (L : X →L[ℝ] ℝ) : lin L x = L x := rfl

@[elab_as_elim]
theorem induction {motive : Poly X → Prop}
    (algebraMap : ∀ r, motive (algebraMap ℝ (Poly X) r))
    (lin : ∀ L, motive (lin L))
    (add : ∀ p q, motive p → motive q → motive (p + q))
    (mul : ∀ p q, motive p → motive q → motive (p * q))
    (p) : motive p := by
  obtain ⟨p, hp⟩ := p
  induction hp using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨L, rfl⟩
    exact lin L
  | algebraMap r => exact algebraMap r
  | add f g _ _ h k => exact add _ _ h k
  | mul f g _ _ h k => exact mul _ _ h k

theorem continuous : Continuous p := by
  induction p using Poly.induction with
  | algebraMap r =>
    simp_rw [show ⇑(algebraMap ℝ (Poly X) r) = fun _ => r from funext fun _ => algebraMap_apply ..]
    exact continuous_const
  | lin L => exact L.continuous
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

instance : ContinuousMapClass (Poly X) X ℝ := ⟨Poly.continuous⟩

end Poly

/-- Unbundled polynomial predicate. -/
def IsPoly (f : X → ℝ) : Prop := ∃ p : Poly X, ⇑p = f

theorem Poly.isPoly (p : Poly X) : IsPoly p := ⟨p, rfl⟩

namespace IsPoly
variable {f g : X → ℝ}

theorem congr (hf : IsPoly f) (h : ∀ x, f x = g x) : IsPoly g := funext h ▸ hf

theorem const (r : ℝ) : IsPoly (fun _ : X => r) :=
  ⟨algebraMap _ _ r, funext fun _ => Poly.algebraMap_apply ..⟩

theorem lin (L : X →L[ℝ] ℝ) : IsPoly L :=
  ⟨Poly.lin L, funext fun _ => Poly.lin_apply ..⟩

theorem id : IsPoly (fun x : ℝ => x) := lin (ContinuousLinearMap.id ..)

theorem add (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x + g x) := by
  obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg; exact (p + q).isPoly

theorem neg (hf : IsPoly f) : IsPoly (fun x => -f x) := by
  obtain ⟨p, rfl⟩ := hf; exact (-p).isPoly

theorem sub (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x - g x) := by
  obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg; exact (p - q).isPoly

theorem mul (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x * g x) := by
  obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg; exact (p * q).isPoly

theorem pow (hf : IsPoly f) (n : ℕ) : IsPoly (fun x => f x ^ n) := by
  obtain ⟨p, rfl⟩ := hf; exact ⟨p ^ n, funext fun _ => Poly.pow_apply ..⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → ℝ} (h : ∀ i ∈ s, IsPoly (f i)) :
    IsPoly (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (X := X) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} {s : Finset ι} {f : ι → X → ℝ} (h : ∀ i ∈ s, IsPoly (f i)) :
    IsPoly (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (X := X) 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem continuous (hf : IsPoly f) : Continuous f := by
  obtain ⟨p, rfl⟩ := hf; exact p.continuous

/-- Bundle. -/
def poly (hf : IsPoly f) : Poly X := hf.choose

@[simp]
theorem poly_apply (hf : IsPoly f) (x : X) : hf.poly x = f x := congrFun hf.choose_spec x

theorem comp (hf : IsPoly f) {g : Y → X}
    (hg : ∀ L : X →L[ℝ] ℝ, IsPoly (fun y => L (g y))) :
    IsPoly (fun y => f (g y)) := by
  obtain ⟨p, rfl⟩ := hf
  induction p using Poly.induction with
  | algebraMap r => exact const _
  | lin L => exact hg L
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

end IsPoly

namespace Poly

section
variable {g : X → Y}
variable (hg : ∀ L : Y →L[ℝ] ℝ, IsPoly (fun x => L (g x)))

/-- Substitution of `g` when all linear coordinates are polynomial. -/
def subst (hg : ∀ L : Y →L[ℝ] ℝ, IsPoly (fun x => L (g x))) : Poly Y →ₐ[ℝ] Poly X where
  toFun p := (p.isPoly.comp hg).poly
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
  commutes' r := by ext; simp

@[simp] theorem subst_apply (p : Poly Y) (x : X) : subst hg p x = p (g x) :=
  (p.isPoly.comp hg).poly_apply x

end

/-- Pullback along `x ↦ v + L x`. -/
def aff (L : X →L[ℝ] Y) (v : Y) : Poly Y →ₐ[ℝ] Poly X :=
  subst (g := fun x => v + L x) fun M =>
    ((IsPoly.const (M v)).add (IsPoly.lin (M.comp L))).congr fun _ => (map_add ..).symm

/-- Pullback along `L`. -/
def comp (L : X →L[ℝ] Y) : Poly Y →ₐ[ℝ] Poly X := aff L 0

/-- Pullback along `x ↦ x + v`. -/
def shift (v : X) : Poly X →ₐ[ℝ] Poly X := aff (ContinuousLinearMap.id ..) v

variable (L : X →L[ℝ] Y) (v : Y) (p : Poly Y) (x : X)

@[simp] theorem aff_apply : aff L v p x = p (v + L x) := subst_apply ..
@[simp] theorem comp_apply : comp L p x = p (L x) := by simp [comp]
@[simp] theorem shift_apply (y : Y) : shift v p y = p (y + v) := by simp [shift, add_comm]

theorem aff_eq_comp_shift : aff L v p = comp L (shift v p) := by ext; simp [add_comm]
theorem comp_eq_aff : comp L = aff L 0 := rfl
theorem shift_eq_aff : shift v = aff (ContinuousLinearMap.id ..) v := rfl

@[simp] theorem shift_zero : shift 0 p = p := by ext; simp
theorem shift_add (w : Y) : shift (v + w) p = shift v (shift w p) := by ext; simp [add_assoc]
@[simp] theorem comp_id : comp (ContinuousLinearMap.id ..) p = p := by ext; simp
theorem comp_comp (M : Z →L[ℝ] X) : comp M (comp L p) = comp (L.comp M) p := by ext; simp
theorem aff_lin (M : Y →L[ℝ] ℝ) :
    aff L v (lin M) = algebraMap _ _ (M v) + lin (M.comp L) := by ext; simp

/-! ### Scalar restriction (`Line.lean`) -/

open Polynomial

private def scalarInv : Polynomial ℝ →ₐ[ℝ] Poly ℝ :=
  aeval (lin (ContinuousLinearMap.id ..))

private theorem scalarInv_apply (p : Polynomial ℝ) (t : ℝ) : scalarInv p t = p.eval t := by
  rw [scalarInv, ← ev_apply, ← aeval_algHom_apply, coe_aeval_eq_eval, ev_apply, lin_apply]
  rfl

private theorem scalarInv_bijective : Function.Bijective scalarInv := by
  constructor
  · intro p q h
    apply Polynomial.funext
    intro t
    rw [← scalarInv_apply, ← scalarInv_apply, h]
  · intro p
    induction p using Poly.induction with
    | algebraMap r => exact ⟨_, scalarInv.commutes r⟩
    | lin L =>
      refine ⟨Polynomial.X * C (L 1), ?_⟩
      ext t
      rw [scalarInv_apply, eval_mul, eval_X, eval_C, lin_apply]
      simpa using (map_smul L t (1 : ℝ)).symm
    | add p q hp hq =>
      obtain ⟨p, rfl⟩ := hp; obtain ⟨q, rfl⟩ := hq; exact ⟨_, map_add _ _ _⟩
    | mul p q hp hq =>
      obtain ⟨p, rfl⟩ := hp; obtain ⟨q, rfl⟩ := hq; exact ⟨_, map_mul _ _ _⟩

/-- Scalar polynomials are ordinary polynomials. -/
def scalar : Poly ℝ ≃ₐ[ℝ] Polynomial ℝ :=
  (AlgEquiv.ofBijective scalarInv scalarInv_bijective).symm

@[simp] theorem scalar_symm_apply (p : Polynomial ℝ) (t : ℝ) :
    scalar.symm p t = p.eval t := scalarInv_apply ..

@[simp] theorem eval_scalar (p : Poly ℝ) (t : ℝ) : (scalar p).eval t = p t := by
  rw [← scalar_symm_apply, AlgEquiv.symm_apply_apply]

theorem ext_infinite {p q : Poly ℝ} {s : Set ℝ} (hs : s.Infinite)
    (h : Set.EqOn p q s) : p = q := by
  apply scalar.injective
  apply Polynomial.eq_of_infinite_eval_eq
  simp only [eval_scalar]
  exact hs.mono h

section Line
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction to a line, `t ↦ p (x + t • v)`. -/
def line (x v : E) : Poly E →ₐ[ℝ] Polynomial ℝ :=
  scalar.toAlgHom.comp (aff (ContinuousLinearMap.toSpanSingleton ℝ v) x)

variable (x v : E) (p q : Poly E)

@[simp] theorem eval_line (t : ℝ) : (line x v p).eval t = p (x + t • v) := by
  simp [line]

@[simp] theorem coeff_zero_line : (line x v p).coeff 0 = p x := by
  simp [coeff_zero_eq_eval_zero]

theorem line_const (r : ℝ) : line x v (algebraMap _ _ r) = C r := by
  rw [AlgHom.commutes, algebraMap_eq]

theorem line_lin (L : E →L[ℝ] ℝ) : line x v (lin L) = C (L x) + Polynomial.X * C (L v) := by
  apply Polynomial.funext
  intro t
  rw [eval_line, eval_add, eval_mul, eval_X, eval_C, eval_C, lin_apply, map_add, map_smul,
    smul_eq_mul]

open Filter Topology

/-- Polynomial continuation. -/
theorem ext_nhds {p q : Poly E} {x : E} (h : p =ᶠ[𝓝 x] q) : p = q := by
  apply Poly.ext
  intro y
  have hh : line x (y - x) p = line x (y - x) q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds 0
    simp only [eval_line]
    have ht : Tendsto (fun t : ℝ => x + t • (y - x)) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x + t • (y - x)) := by fun_prop
      simpa using hc.tendsto 0
    exact ht.eventually h
  simpa using congrArg (eval (1 : ℝ)) hh

theorem ext_eqOn {p q : Poly E} {s : Set E} (hs : (interior s).Nonempty)
    (h : Set.EqOn p q s) : p = q := by
  obtain ⟨x, hx⟩ := hs
  exact ext_nhds (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx) h)

theorem isPoly_coeff_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x v : F → E}
    (hx : ∀ L : E →L[ℝ] ℝ, IsPoly (fun y => L (x y)))
    (hv : ∀ L : E →L[ℝ] ℝ, IsPoly (fun y => L (v y)))
    (n : ℕ) :
    IsPoly (fun y => (line (x y) (v y) p).coeff n) := by
  induction p using Poly.induction generalizing n with
  | algebraMap r =>
    simp only [line_const]
    exact IsPoly.const _
  | lin L =>
    simp only [line_lin, coeff_add, coeff_C, coeff_mul_C]
    refine IsPoly.add ?_ (IsPoly.mul (IsPoly.const _) (hv L))
    by_cases hn : n = 0
    · simpa [hn] using hx L
    · simpa [hn] using (IsPoly.const (X := F) 0)
  | add p q hp hq =>
    simp only [map_add, coeff_add]
    exact (hp n).add (hq n)
  | mul p q hp hq =>
    simp only [map_mul, coeff_mul]
    exact IsPoly.sum fun i _ => (hp _).mul (hq _)

private theorem coeff_one_mul (p q : Polynomial ℝ) :
    (p * q).coeff 1 = p.coeff 1 * q.coeff 0 + p.coeff 0 * q.coeff 1 := by
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  simp [Finset.sum_range_succ, add_comm]

private theorem isPoly_coeff_one : IsPoly (fun x => (line x v p).coeff 1) :=
  p.isPoly_coeff_line IsPoly.lin (fun _ => IsPoly.const _) 1

/-- Directional derivative endomorphism on `Poly E`. -/
def directionalEnd (v : E) : Module.End ℝ (Poly E) where
  toFun p := (isPoly_coeff_one v p).poly
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem directionalEnd_apply : directionalEnd v p x = (line x v p).coeff 1 :=
  IsPoly.poly_apply ..

theorem directionalEnd_const (r : ℝ) : directionalEnd v (algebraMap ℝ (Poly E) r) = 0 := by
  ext x
  rw [directionalEnd_apply, line_const, zero_apply, coeff_C]
  simp

theorem directionalEnd_lin (L : E →L[ℝ] ℝ) :
    directionalEnd v (lin L) = algebraMap ℝ (Poly E) (L v) := by
  ext x
  rw [directionalEnd_apply, line_lin, algebraMap_apply, coeff_add, coeff_mul_C, coeff_C]
  simp

theorem directionalEnd_mul :
    directionalEnd v (p * q) = directionalEnd v p * q + p * directionalEnd v q := by
  ext x
  simp only [add_apply, mul_apply, directionalEnd_apply, map_mul, coeff_one_mul, coeff_zero_line]

theorem directionalEnd_add (w : E) :
    directionalEnd (v + w) = directionalEnd v + directionalEnd w := by
  apply LinearMap.ext
  intro p
  rw [LinearMap.add_apply]
  induction p using Poly.induction with
  | algebraMap r => simp [directionalEnd_const]
  | lin L => simp [directionalEnd_lin]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, add_add_add_comm]
  | mul p q hp hq =>
    rw [directionalEnd_mul, directionalEnd_mul, directionalEnd_mul, hp, hq,
      add_mul, mul_add, add_add_add_comm]

theorem directionalEnd_smul (r : ℝ) : directionalEnd (r • v) = r • directionalEnd v := by
  apply LinearMap.ext
  intro p
  rw [LinearMap.smul_apply]
  induction p using Poly.induction with
  | algebraMap s => simp [directionalEnd_const]
  | lin L =>
    rw [directionalEnd_lin, directionalEnd_lin, map_smul, smul_eq_mul, map_mul, Algebra.smul_def r]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, smul_add]
  | mul p q hp hq =>
    rw [directionalEnd_mul, directionalEnd_mul, hp, hq, smul_mul_assoc, mul_smul_comm, smul_add]

theorem directionalEnd_commute (w : E) : Commute (directionalEnd v) (directionalEnd w) := by
  apply LinearMap.ext
  intro p
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  induction p using Poly.induction with
  | algebraMap r => simp [directionalEnd_const]
  | lin L => simp [directionalEnd_lin, directionalEnd_const]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul p q hp hq =>
    simp only [directionalEnd_mul, map_add, hp, hq]
    rw [add_assoc, add_assoc]
    congr 1
    rw [add_left_comm]

end Line
end Poly

/-! ### Differential operator action (`DiffOp.lean`) -/

namespace DiffOp

@[elab_as_elim]
theorem induction {motive : DiffOp X → Prop}
    (algebraMap : ∀ r, motive (algebraMap ℝ _ r))
    (d : ∀ x, motive (DiffOp.d x))
    (add : ∀ A B, motive A → motive B → motive (A + B))
    (mul : ∀ A B, motive A → motive B → motive (A * B))
    (A) : motive A :=
  SymmetricAlgebra.induction _ _ algebraMap d mul add A

@[simp] theorem lift_d {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (f : X →ₗ[ℝ] R) (x : X) : lift f (d x) = f x :=
  SymmetricAlgebra.lift_ι_apply f x

variable (A : DiffOp X) (L : X →L[ℝ] Y)

@[simp] theorem push_d (x : X) : push L (d x) = d (L x) :=
  lift_d (d.comp L.toLinearMap) x

@[simp] theorem push_id : push (ContinuousLinearMap.id ..) A = A := by
  induction A using DiffOp.induction <;> simp [*]

theorem push_comp (M : Y →L[ℝ] Z) : push (M.comp L) A = push M (push L A) := by
  induction A using DiffOp.induction <;> simp [*]

open scoped IsMulCommutative in
private theorem exists_lift_nc {R : Type*} [Semiring R] [Algebra ℝ R]
    (f : X →ₗ[ℝ] R) (h : ∀ x y, Commute (f x) (f y)) :
    ∃ g : DiffOp X →ₐ[ℝ] R, ∀ x, g (d x) = f x := by
  let S := Algebra.adjoin ℝ (Set.range f)
  have hc : IsMulCommutative S := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact fun _ => h x y
  let f' : X →ₗ[ℝ] S :=
    f.codRestrict S.toSubmodule fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  refine ⟨S.val.comp (lift (R := ↥S) f'), fun x => ?_⟩
  rw [AlgHom.comp_apply, lift_d]
  rfl

private theorem rep_exists (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∃ g : DiffOp X →ₐ[ℝ] Module.End ℝ (Poly X), ∀ x, g (d x) = Poly.directionalEnd x :=
  exists_lift_nc {
    toFun := Poly.directionalEnd
    map_add' := Poly.directionalEnd_add
    map_smul' := fun r x => Poly.directionalEnd_smul x r
  } Poly.directionalEnd_commute

private def rep : DiffOp X →ₐ[ℝ] Module.End ℝ (Poly X) := (rep_exists X).choose

instance : Module (DiffOp X) (Poly X) := Module.compHom _ rep.toRingHom

instance : IsScalarTower ℝ (DiffOp X) (Poly X) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r p
  change rep _ p = _
  rw [rep.commutes]
  rfl

instance : SMulCommClass ℝ (DiffOp X) (Poly X) := IsScalarTower.to_smulCommClass

instance : SMulCommClass (DiffOp X) ℝ (Poly X) := .symm ..

end DiffOp

namespace Poly

open DiffOp

variable (p q : Poly X) (v : X)

theorem d_eq_directionalEnd : d v • p = directionalEnd v p := by
  change DiffOp.rep (d v) p = _
  rw [show DiffOp.rep (d v) = _ from (DiffOp.rep_exists X).choose_spec v]

theorem coeff_one_line (x : X) : (line x v p).coeff 1 = (d v • p) x := by
  rw [d_eq_directionalEnd, directionalEnd_apply]

@[simp] theorem d_const (r : ℝ) : d v • algebraMap ℝ (Poly X) r = 0 := by
  rw [d_eq_directionalEnd, directionalEnd_const]

@[simp] theorem d_one : d v • (1 : Poly X) = 0 := by
  rw [← map_one (algebraMap ℝ _), d_const]

@[simp] theorem d_lin (L : X →L[ℝ] ℝ) :
    d v • lin L = algebraMap ℝ (Poly X) (L v) := by
  rw [d_eq_directionalEnd, directionalEnd_lin]

theorem d_mul : d v • (p * q) = (d v • p) * q + p * (d v • q) := by
  simp only [d_eq_directionalEnd, directionalEnd_mul]

theorem isPoly_d {x v : Y → X}
    (hx : ∀ L : X →L[ℝ] ℝ, IsPoly (fun y => L (x y)))
    (hv : ∀ L : X →L[ℝ] ℝ, IsPoly (fun y => L (v y))) :
    IsPoly (fun y => (d (v y) • p) (x y)) := by
  simpa only [coeff_one_line] using p.isPoly_coeff_line hx hv 1

theorem d_aff (L : Y →L[ℝ] X) (x : X) (v : Y) :
    d v • aff L x p = aff L x (d (L v) • p) := by
  induction p using Poly.induction with
  | algebraMap r => simp
  | lin M => simp [aff_lin, smul_add]
  | add p q hp hq => simp only [map_add, smul_add, hp, hq]
  | mul p q hp hq => simp only [map_mul, d_mul, hp, hq, map_add]

/-- Chain rule. -/
theorem smul_aff (L : Y →L[ℝ] X) (x : X) (A : DiffOp Y) :
    A • aff L x p = aff L x (push L A • p) := by
  induction A using DiffOp.induction generalizing p with
  | algebraMap r => rw [AlgHom.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | d v => rw [d_aff, push_d]
  | add A B h k => rw [map_add, add_smul, add_smul, h, k, map_add]
  | mul A B h k => rw [map_mul, mul_smul, k, h, mul_smul]

theorem smul_comp (L : Y →L[ℝ] X) (A : DiffOp Y) :
    A • comp L p = comp L (push L A • p) := by rw [comp_eq_aff, smul_aff]

theorem smul_shift (A : DiffOp X) : A • shift v p = shift v (A • p) := by
  rw [shift_eq_aff, smul_aff, push_id]

theorem push_smul_eval {p : Poly X} {q : Poly Y} (L : Y →L[ℝ] X) (x : X)
    (h : ∀ y, p (x + L y) = q y) (A : DiffOp Y) (y : Y) :
    (push L A • p) (x + L y) = (A • q) y := by
  have he : aff L x p = q := by ext; rw [aff_apply, h]
  rw [← he, smul_aff, aff_apply]

section Split

variable {p : Poly X}
variable (L : Y →L[ℝ] X) (M : Z →L[ℝ] X) (x : X)

theorem split_sum {ι : Type*} (s : Finset ι) (l : ι → Poly Y) (r : ι → Poly Z)
    (h : ∀ y z, p (x + L y + M z) = ∑ i ∈ s, l i y * r i z)
    (A : DiffOp Y) (B : DiffOp Z) (y : Y) (z : Z) :
    ((push L A * push M B) • p) (x + L y + M z) =
      ∑ i ∈ s, (A • l i) y * (B • r i) z := by
  have h₁ (y : Y) :
      (push M B • p) (x + L y + M z) = ∑ i ∈ s, l i y * (B • r i) z := by
    rw [push_smul_eval (q := ∑ i ∈ s, l i y • r i)]
    · rw [Finset.smul_sum, sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm B, smul_apply]
    · intro z
      simp [h]
  rw [mul_smul, add_right_comm x,
    push_smul_eval (q := ∑ i ∈ s, (B • r i) z • l i)]
  · rw [Finset.smul_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm A, smul_apply, mul_comm]
  · intro y
    rw [add_right_comm, h₁, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, mul_comm]

theorem split {l : Poly Y} {r : Poly Z}
    (h : ∀ y z, p (x + L y + M z) = l y * r z)
    (A : DiffOp Y) (B : DiffOp Z) (y : Y) (z : Z) :
    ((push L A * push M B) • p) (x + L y + M z) = (A • l) y * (B • r) z := by
  simpa only [Finset.sum_singleton] using
    split_sum (p := p) L M x {()} (fun _ => l) (fun _ => r) (by simpa) A B y z

end Split

end Poly

/-! ### Bridge to `Eul.directional` and `Eul.diffOpApply` -/

theorem directionalEnd_eq_directional (v : HMat ℕ) (p : Poly (HMat ℕ)) (x : HMat ℕ) :
    Poly.directionalEnd v p x = directional v p x := by
  rw [Poly.directionalEnd_apply, directional]
  have hfun : (fun t : ℝ => p (x + t • v)) = fun t : ℝ => (Poly.line x v p).eval t :=
    funext fun t => (Poly.eval_line x v p t).symm
  rw [hfun, (Poly.line x v p).hasDerivAt 0 |>.deriv, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_derivative]
  simp

theorem diffOpApply_eq_smul (A : DiffOp (HMat ℕ)) (p : Poly (HMat ℕ)) (x : HMat ℕ) :
    diffOpApply A p x = (A • p) x := by
  have hex : ∃ f : DiffOp (HMat ℕ) →ₐ[ℝ] Module.End ℝ (Poly (HMat ℕ)),
      ∀ (v : HMat ℕ) (q : Poly (HMat ℕ)) (y : HMat ℕ), f (DiffOp.d v) q y = directional v q y := by
    refine ⟨DiffOp.rep, fun v q y => ?_⟩
    have h1 : DiffOp.rep (DiffOp.d v) q = DiffOp.d v • q := rfl
    rw [h1, Poly.d_eq_directionalEnd, directionalEnd_eq_directional]
  unfold diffOpApply
  simp only [hex, ↓reduceDIte]
  have heq : ∀ B : DiffOp (HMat ℕ), hex.choose B = DiffOp.rep B := by
    intro B
    induction B using DiffOp.induction with
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
    | d v =>
      apply LinearMap.ext; intro q; apply Poly.ext; intro y
      rw [hex.choose_spec v q y]
      have h1 : DiffOp.rep (DiffOp.d v) q = DiffOp.d v • q := rfl
      rw [h1, Poly.d_eq_directionalEnd, directionalEnd_eq_directional]
    | add A B ha hb => rw [map_add, map_add, ha, hb]
    | mul A B ha hb => rw [map_mul, map_mul, ha, hb]
  rw [heq A]
  rfl

end Conjectures.Bsd.RadcomMegaC04C06.Eul
