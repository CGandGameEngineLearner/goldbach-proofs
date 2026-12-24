import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC06Faithful

/-!
Frobenius normed/inner-product structure on `SeedEcTower.{QMat,HMat}`,
real polynomials & constant-coefficient differential operators `Eul.{Poly,DiffOp}`,
shell polynomials, quaternionic test systems `Eul.{PSys,Test,gram}`,
pencil predicates (`Lex`, `Ex`, `Fine`, `Sound`, `Colors`, `Product`, `IsOne`,
`closeCut`, `dpDom`, `dpHull`, `pdDom`, `wallDom`), and `Tests.{Valid,Good,Tuned,Tagged,c,g}`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
HMat/Analysis.lean, C06/EPoly/{Poly,Line,DiffOp,Along,Shell}.lean,
C06/QGram/Defs.lean, C06/Euler/{Defs,Neutral}.lean, C06/Tagged.lean,
Pencil/{Defs,Core,Sound,ProdDefs,Word,Cut/Defs,Positive/Defs,Wall/Defs,Diag/Defs,Diag/HullDefs}.lean,
Cat/Tensor/Extra.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter Set MeasureTheory Polynomial
open scoped BigOperators Quaternion RealInnerProductSpace Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC06.Eul
open Conjectures.Bsd.SeedEcTower

/-! ## 1. Normed inner-product space on `SeedEcTower.QMat` and `HMat` -/

private lemma qmat_fin_supp {ι κ : Type} (A : SeedEcTower.QMat ι κ) :
    (Function.support fun p : ι × κ => A p.1 p.2).Finite := by
  obtain ⟨s, t, hst⟩ := A.isFinite
  exact (s.product t).finite_toSet.subset fun p hp =>
    Finset.mem_coe.mpr (Finset.mem_product.mpr (hst hp))

def qmatInner {ι κ : Type} (A B : SeedEcTower.QMat ι κ) : ℝ :=
  ∑ᶠ p : ι × κ, ⟪A p.1 p.2, B p.1 p.2⟫

private lemma qmatInner_eq_sum {ι κ : Type} (A B : SeedEcTower.QMat ι κ)
    {s : Finset (ι × κ)}
    (hs : (Function.support fun p : ι × κ => A p.1 p.2) ⊆ s) :
    qmatInner A B = ∑ p ∈ s, ⟪A p.1 p.2, B p.1 p.2⟫ := by
  apply finsum_eq_sum_of_support_subset
  intro p hp
  apply hs
  intro h0
  change A p.1 p.2 = 0 at h0
  exact hp (by change ⟪A p.1 p.2, B p.1 p.2⟫ = 0; rw [h0, inner_zero_left])

private lemma qmatInner_self_nonneg {ι κ : Type} (A : SeedEcTower.QMat ι κ) :
    0 ≤ qmatInner A A := by
  classical
  rw [qmatInner_eq_sum A A (s := (qmat_fin_supp A).toFinset) (by simp)]
  exact Finset.sum_nonneg fun p _ => real_inner_self_nonneg

private def qmatInnerCore (ι κ : Type) : InnerProductSpace.Core ℝ (SeedEcTower.QMat ι κ) :=
  let hsymm : ∀ A B : SeedEcTower.QMat ι κ, qmatInner A B = qmatInner B A := by
    intro A B; classical
    let s := (qmat_fin_supp A).toFinset ∪ (qmat_fin_supp B).toFinset
    have hA : (Function.support fun p : ι × κ => A p.1 p.2) ⊆ s :=
      fun p hp => Finset.mem_union_left _ ((qmat_fin_supp A).mem_toFinset.mpr hp)
    have hB : (Function.support fun p : ι × κ => B p.1 p.2) ⊆ s :=
      fun p hp => Finset.mem_union_right _ ((qmat_fin_supp B).mem_toFinset.mpr hp)
    rw [qmatInner_eq_sum A B hA, qmatInner_eq_sum B A hB]
    exact Finset.sum_congr rfl fun p _ => real_inner_comm _ _
  let hadd : ∀ A B C : SeedEcTower.QMat ι κ, qmatInner (A + B) C = qmatInner A C + qmatInner B C := by
    intro A B C; classical
    let s := (qmat_fin_supp A).toFinset ∪ (qmat_fin_supp B).toFinset
    have hA : (Function.support fun p : ι × κ => A p.1 p.2) ⊆ s :=
      fun p hp => Finset.mem_union_left _ ((qmat_fin_supp A).mem_toFinset.mpr hp)
    have hB : (Function.support fun p : ι × κ => B p.1 p.2) ⊆ s :=
      fun p hp => Finset.mem_union_right _ ((qmat_fin_supp B).mem_toFinset.mpr hp)
    have hAB : (Function.support fun p : ι × κ => (A + B) p.1 p.2) ⊆ s := by
      intro p hp; by_contra hn
      have ha : A p.1 p.2 = 0 := by_contra fun h => hn (hA h)
      have hb : B p.1 p.2 = 0 := by_contra fun h => hn (hB h)
      exact hp (by change A p.1 p.2 + B p.1 p.2 = 0; rw [ha, hb, add_zero])
    rw [qmatInner_eq_sum (A + B) C hAB, qmatInner_eq_sum A C hA, qmatInner_eq_sum B C hB,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => inner_add_left _ _ _
  let hsmul : ∀ (A B : SeedEcTower.QMat ι κ) (r : ℝ), qmatInner (r • A) B = r * qmatInner A B := by
    intro A B r; classical
    let s := (qmat_fin_supp A).toFinset
    have hA : (Function.support fun p : ι × κ => A p.1 p.2) ⊆ s := by simp [s]
    have hrA : (Function.support fun p : ι × κ => (r • A) p.1 p.2) ⊆ s := by
      intro p hp; apply hA; intro h0; change A p.1 p.2 = 0 at h0
      exact hp (by change r • A p.1 p.2 = 0; rw [h0, smul_zero])
    rw [qmatInner_eq_sum (r • A) B hrA, qmatInner_eq_sum A B hA, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => real_inner_smul_left _ _ _
  let hdef : ∀ A : SeedEcTower.QMat ι κ, qmatInner A A = 0 → A = 0 := by
    intro A h; classical
    rw [qmatInner_eq_sum A A (s := (qmat_fin_supp A).toFinset) (by simp)] at h
    have hall : ∀ p ∈ (qmat_fin_supp A).toFinset, ⟪A p.1 p.2, A p.1 p.2⟫ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => real_inner_self_nonneg)).mp h
    apply SeedEcTower.QMat.ext; intro i j
    by_cases hp : A i j = 0
    · exact hp
    · exact inner_self_eq_zero.mp (hall (i, j) ((qmat_fin_supp A).mem_toFinset.mpr hp))
  ⟨⟨⟨qmatInner⟩, fun A B => by simpa [conj_trivial] using hsymm B A,
    qmatInner_self_nonneg, hadd, hsmul⟩, hdef⟩

instance instNormedAddCommGroupQMat {ι κ : Type} : NormedAddCommGroup (SeedEcTower.QMat ι κ) :=
  (qmatInnerCore ι κ).toNormedAddCommGroup

instance instInnerProductSpaceQMat {ι κ : Type} :
    InnerProductSpace ℝ (SeedEcTower.QMat ι κ) :=
  InnerProductSpace.ofCore (qmatInnerCore ι κ).toCore

instance instNormedAddCommGroupHMat {ι : Type} : NormedAddCommGroup (SeedEcTower.HMat ι) :=
  NormedAddCommGroup.induced _ _ SeedEcTower.HMat.matLinear SeedEcTower.HMat.mat_injective

instance instInnerProductSpaceHMat {ι : Type} :
    InnerProductSpace ℝ (SeedEcTower.HMat ι) :=
  InnerProductSpace.induced SeedEcTower.HMat.matLinear

/-! ## 2. Real polynomials & differential operators (`C06/EPoly/{Poly,Line,DiffOp,Along}.lean`) -/

namespace Eul

private def polySA (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Subalgebra ℝ (X → ℝ) :=
  Algebra.adjoin ℝ (Set.range fun L : X →L[ℝ] ℝ => ⇑L)

def Poly (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ↥(polySA X)

namespace Poly

variable {X Y Z : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

instance : CommRing (Poly X) := inferInstanceAs (CommRing (polySA X))
instance : Algebra ℝ (Poly X) := inferInstanceAs (Algebra ℝ (polySA X))
instance : FunLike (Poly X) X ℝ where
  coe p := (p : polySA X).val
  coe_injective := Subtype.val_injective

theorem ext {p q : Poly X} (h : ∀ x, p x = q x) : p = q := DFunLike.ext _ _ h

def ev (x : X) : Poly X →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : X => ℝ) x).comp (polySA X).val

@[simp] theorem ev_apply (p : Poly X) (x : X) : ev x p = p x := rfl
@[simp] theorem algebraMap_apply (r : ℝ) (x : X) : algebraMap ℝ (Poly X) r x = r := rfl
@[simp] theorem zero_apply (x : X) : (0 : Poly X) x = 0 := rfl
@[simp] theorem one_apply (x : X) : (1 : Poly X) x = 1 := rfl
@[simp] theorem add_apply (p q : Poly X) (x : X) : (p + q) x = p x + q x := rfl
@[simp] theorem sub_apply (p q : Poly X) (x : X) : (p - q) x = p x - q x := rfl
@[simp] theorem neg_apply (p : Poly X) (x : X) : (-p) x = -p x := rfl
@[simp] theorem mul_apply (p q : Poly X) (x : X) : (p * q) x = p x * q x := rfl
@[simp] theorem smul_apply (r : ℝ) (p : Poly X) (x : X) : (r • p) x = r * p x := rfl
@[simp] theorem pow_apply (p : Poly X) (n : ℕ) (x : X) : (p ^ n) x = p x ^ n :=
  map_pow (ev x) _ _
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Poly X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := map_sum (ev x) f s
@[simp] theorem prod_apply {ι : Type*} (s : Finset ι) (f : ι → Poly X) (x : X) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := map_prod (ev x) f s

def lin (L : X →L[ℝ] ℝ) : Poly X :=
  ⟨⇑L, Algebra.subset_adjoin ⟨L, rfl⟩⟩

@[simp] theorem lin_apply (L : X →L[ℝ] ℝ) (x : X) : lin L x = L x := rfl

theorem induction {motive : Poly X → Prop}
    (algebraMap : ∀ r, motive (algebraMap ℝ (Poly X) r))
    (lin : ∀ L, motive (lin L))
    (add : ∀ p q, motive p → motive q → motive (p + q))
    (mul : ∀ p q, motive p → motive q → motive (p * q))
    (p : Poly X) : motive p := by
  obtain ⟨p, hp⟩ := p
  induction hp using Algebra.adjoin_induction with
  | mem f hf => rcases hf with ⟨L, rfl⟩; exact lin L
  | algebraMap r => exact algebraMap r
  | add _ _ _ _ h k => exact add _ _ h k
  | mul _ _ _ _ h k => exact mul _ _ h k

theorem continuous (p : Poly X) : Continuous p := by
  induction p using Poly.induction with
  | algebraMap r =>
    simp_rw [show ⇑(algebraMap ℝ (Poly X) r) = fun _ => r from funext fun _ => algebraMap_apply ..]
    exact continuous_const
  | lin L => exact L.continuous
  | add _ _ hp hq => exact hp.add hq
  | mul _ _ hp hq => exact hp.mul hq

instance : ContinuousMapClass (Poly X) X ℝ := ⟨Poly.continuous⟩

end Poly

def IsPoly {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℝ) : Prop :=
  ∃ p : Poly X, ⇑p = f

theorem Poly.isPoly {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (p : Poly X) :
    IsPoly p := ⟨p, rfl⟩

namespace IsPoly

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → ℝ}

theorem congr (hf : IsPoly f) (h : ∀ x, f x = g x) : IsPoly g := funext h ▸ hf
theorem const (r : ℝ) : IsPoly (fun _ : X => r) :=
  ⟨algebraMap _ _ r, funext fun _ => Poly.algebraMap_apply ..⟩
theorem lin (L : X →L[ℝ] ℝ) : IsPoly L := ⟨Poly.lin L, funext fun _ => Poly.lin_apply ..⟩
theorem add (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x + g x) := by
  obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg; exact (p + q).isPoly
theorem mul (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x * g x) := by
  obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg; exact (p * q).isPoly
theorem sum {ι : Type*} {s : Finset ι} {h : ι → X → ℝ} (hh : ∀ i ∈ s, IsPoly (h i)) :
    IsPoly (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (X := X) 0)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (by simp)).add (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

def poly (hf : IsPoly f) : Poly X := hf.choose
@[simp] theorem poly_apply (hf : IsPoly f) (x : X) : hf.poly x = f x := congrFun hf.choose_spec x

theorem comp (hf : IsPoly f) {g : Y → X}
    (hg : ∀ L : X →L[ℝ] ℝ, IsPoly (fun y => L (g y))) :
    IsPoly (fun y => f (g y)) := by
  obtain ⟨p, rfl⟩ := hf
  induction p using Poly.induction with
  | algebraMap r => exact const _
  | lin L => exact hg L
  | add _ _ hp hq => exact hp.add hq
  | mul _ _ hp hq => exact hp.mul hq

end IsPoly

namespace Poly

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def subst {g : X → Y} (hg : ∀ L : Y →L[ℝ] ℝ, IsPoly (fun x => L (g x))) :
    Poly Y →ₐ[ℝ] Poly X where
  toFun p := (p.isPoly.comp hg).poly
  map_one' := by apply Poly.ext; intro; simp
  map_mul' _ _ := by apply Poly.ext; intro; simp
  map_zero' := by apply Poly.ext; intro; simp
  map_add' _ _ := by apply Poly.ext; intro; simp
  commutes' _ := by apply Poly.ext; intro; simp

@[simp] theorem subst_apply {g : X → Y} (hg : ∀ L : Y →L[ℝ] ℝ, IsPoly (fun x => L (g x)))
    (p : Poly Y) (x : X) : subst hg p x = p (g x) :=
  (p.isPoly.comp hg).poly_apply x

def aff (L : X →L[ℝ] Y) (v : Y) : Poly Y →ₐ[ℝ] Poly X :=
  subst (g := fun x => v + L x) fun M =>
    ((IsPoly.const (M v)).add (IsPoly.lin (M.comp L))).congr fun _ => (map_add ..).symm

def shift (v : X) : Poly X →ₐ[ℝ] Poly X := aff (ContinuousLinearMap.id ..) v

@[simp] theorem aff_apply (L : X →L[ℝ] Y) (v : Y) (p : Poly Y) (x : X) :
    aff L v p x = p (v + L x) := subst_apply ..

@[simp] theorem shift_apply (v : X) (p : Poly X) (y : X) :
    shift v p y = p (y + v) := by simp [shift, add_comm]

theorem aff_lin (L : X →L[ℝ] Y) (v : Y) (M : Y →L[ℝ] ℝ) :
    aff L v (lin M) = algebraMap _ _ (M v) + lin (M.comp L) := by apply Poly.ext; intro; simp

private def scalarInv : Polynomial ℝ →ₐ[ℝ] Poly ℝ :=
  aeval (lin (ContinuousLinearMap.id ..))

private theorem scalarInv_apply (p : Polynomial ℝ) (t : ℝ) : scalarInv p t = p.eval t := by
  rw [scalarInv, ← ev_apply, ← aeval_algHom_apply, coe_aeval_eq_eval, ev_apply, lin_apply]; rfl

private theorem scalarInv_bijective : Function.Bijective scalarInv := by
  constructor
  · intro p q h
    apply Polynomial.funext; intro t
    rw [← scalarInv_apply, ← scalarInv_apply, h]
  · intro p
    induction p using Poly.induction with
    | algebraMap r => exact ⟨_, scalarInv.commutes r⟩
    | lin L =>
      refine ⟨Polynomial.X * C (L 1), ?_⟩
      apply Poly.ext; intro t
      rw [scalarInv_apply, eval_mul, eval_X, eval_C, lin_apply]
      simpa using (map_smul L t (1 : ℝ)).symm
    | add _ _ hp hq => obtain ⟨p, rfl⟩ := hp; obtain ⟨q, rfl⟩ := hq; exact ⟨_, map_add _ _ _⟩
    | mul _ _ hp hq => obtain ⟨p, rfl⟩ := hp; obtain ⟨q, rfl⟩ := hq; exact ⟨_, map_mul _ _ _⟩

def scalar : Poly ℝ ≃ₐ[ℝ] Polynomial ℝ :=
  (AlgEquiv.ofBijective scalarInv scalarInv_bijective).symm

@[simp] theorem scalar_symm_apply (p : Polynomial ℝ) (t : ℝ) :
    scalar.symm p t = p.eval t := scalarInv_apply ..

@[simp] theorem eval_scalar (p : Poly ℝ) (t : ℝ) : (scalar p).eval t = p t := by
  rw [← scalar_symm_apply, AlgEquiv.symm_apply_apply]

def line (x v : X) : Poly X →ₐ[ℝ] Polynomial ℝ :=
  scalar.toAlgHom.comp (aff (ContinuousLinearMap.toSpanSingleton ℝ v) x)

@[simp] theorem eval_line (x v : X) (p : Poly X) (t : ℝ) :
    (line x v p).eval t = p (x + t • v) := by simp [line]

@[simp] theorem coeff_zero_line (x v : X) (p : Poly X) :
    (line x v p).coeff 0 = p x := by simp [coeff_zero_eq_eval_zero]

theorem line_const (x v : X) (r : ℝ) : line x v (algebraMap _ _ r) = C r := by
  rw [AlgHom.commutes, algebraMap_eq]

theorem line_lin (x v : X) (L : X →L[ℝ] ℝ) :
    line x v (lin L) = C (L x) + Polynomial.X * C (L v) := by
  apply Polynomial.funext; intro t
  rw [eval_line, eval_add, eval_mul, eval_X, eval_C, eval_C, lin_apply, map_add, map_smul, smul_eq_mul]

theorem isPoly_coeff_line (p : Poly X) {x v : Y → X}
    (hx : ∀ L : X →L[ℝ] ℝ, IsPoly (fun y => L (x y)))
    (hv : ∀ L : X →L[ℝ] ℝ, IsPoly (fun y => L (v y))) (n : ℕ) :
    IsPoly (fun y => (line (x y) (v y) p).coeff n) := by
  induction p using Poly.induction generalizing n with
  | algebraMap _ => simp only [line_const]; exact IsPoly.const _
  | lin L =>
    simp only [line_lin, coeff_add, coeff_C, coeff_mul_C]
    refine IsPoly.add ?_ (IsPoly.mul (IsPoly.const _) (hv L))
    by_cases hn : n = 0
    · simpa [hn] using hx L
    · simpa [hn] using (IsPoly.const (X := Y) 0)
  | add _ _ hp hq => simp only [map_add, coeff_add]; exact (hp n).add (hq n)
  | mul _ _ hp hq =>
    simp only [map_mul, coeff_mul]
    exact IsPoly.sum fun i _ => (hp _).mul (hq _)

private theorem coeff_one_mul (p q : Polynomial ℝ) :
    (p * q).coeff 1 = p.coeff 1 * q.coeff 0 + p.coeff 0 * q.coeff 1 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  simp [Finset.sum_range_succ, add_comm]

def directional (v : X) : Module.End ℝ (Poly X) where
  toFun p := (p.isPoly_coeff_line (v := fun _ => v) IsPoly.lin (fun _ => IsPoly.const _) 1).poly
  map_add' p q := by
    apply Poly.ext; intro x
    change (IsPoly.poly _) x = (IsPoly.poly _) x + (IsPoly.poly _) x
    rw [IsPoly.poly_apply, IsPoly.poly_apply, IsPoly.poly_apply, map_add, coeff_add]
  map_smul' r p := by
    apply Poly.ext; intro x
    change (IsPoly.poly _) x = r * (IsPoly.poly _) x
    rw [IsPoly.poly_apply, IsPoly.poly_apply, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

theorem directional_apply (v : X) (p : Poly X) (x : X) :
    directional v p x = (line x v p).coeff 1 :=
  (p.isPoly_coeff_line (v := fun _ => v) IsPoly.lin (fun _ => IsPoly.const _) 1).poly_apply x

theorem directional_const (v : X) (r : ℝ) : directional v (algebraMap ℝ (Poly X) r) = 0 := by
  apply Poly.ext; intro x; rw [directional_apply, line_const, zero_apply, coeff_C]; simp

theorem directional_lin (v : X) (L : X →L[ℝ] ℝ) :
    directional v (lin L) = algebraMap ℝ (Poly X) (L v) := by
  apply Poly.ext; intro x; rw [directional_apply, line_lin, algebraMap_apply, coeff_add, coeff_mul_C, coeff_C]; simp

theorem directional_mul (v : X) (p q : Poly X) :
    directional v (p * q) = directional v p * q + p * directional v q := by
  apply Poly.ext; intro x; simp only [add_apply, mul_apply, directional_apply, map_mul, coeff_one_mul, coeff_zero_line]

theorem directional_add (v w : X) : directional (v + w) = directional v + directional w := by
  apply LinearMap.ext; intro p; rw [LinearMap.add_apply]
  induction p using Poly.induction with
  | algebraMap _ => simp [directional_const]
  | lin _ => simp [directional_lin]
  | add _ _ hp hq => rw [map_add, map_add, map_add, hp, hq, add_add_add_comm]
  | mul _ _ hp hq =>
    rw [directional_mul, directional_mul, directional_mul, hp, hq, add_mul, mul_add, add_add_add_comm]

theorem directional_smul (v : X) (r : ℝ) : directional (r • v) = r • directional v := by
  apply LinearMap.ext; intro p; rw [LinearMap.smul_apply]
  induction p using Poly.induction with
  | algebraMap _ => simp [directional_const]
  | lin _ => rw [directional_lin, directional_lin, map_smul, smul_eq_mul, map_mul, Algebra.smul_def r]
  | add _ _ hp hq => rw [map_add, map_add, hp, hq, smul_add]
  | mul _ _ hp hq =>
    rw [directional_mul, directional_mul, hp, hq, smul_mul_assoc, mul_smul_comm, smul_add]

theorem directional_commute (v w : X) : Commute (directional v) (directional w) := by
  apply LinearMap.ext; intro p; rw [mul_apply_eq_comp, mul_apply_eq_comp]
  induction p using Poly.induction with
  | algebraMap _ => simp [directional_const]
  | lin _ => simp [directional_lin, directional_const]
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul _ _ hp hq => simp only [directional_mul, map_add, hp, hq]; rw [add_assoc, add_assoc]; congr 1; rw [add_left_comm]

end Poly

def DiffOp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  SymmetricAlgebra ℝ X

instance {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] : CommRing (DiffOp X) :=
  inferInstanceAs (CommRing (SymmetricAlgebra ℝ X))
instance {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] : Algebra ℝ (DiffOp X) :=
  inferInstanceAs (Algebra ℝ (SymmetricAlgebra ℝ X))

def d {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] : X →ₗ[ℝ] DiffOp X :=
  SymmetricAlgebra.ι ..

namespace DiffOp

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def lift {R : Type*} [CommSemiring R] [Algebra ℝ R] (f : X →ₗ[ℝ] R) : DiffOp X →ₐ[ℝ] R :=
  SymmetricAlgebra.lift f

@[simp] theorem lift_d {R : Type*} [CommSemiring R] [Algebra ℝ R] (f : X →ₗ[ℝ] R) (x : X) :
    lift f (d x) = f x := SymmetricAlgebra.lift_ι_apply f x

def push (L : X →L[ℝ] Y) : DiffOp X →ₐ[ℝ] DiffOp Y := lift (d.comp L.toLinearMap)

@[simp] theorem push_d (L : X →L[ℝ] Y) (x : X) : push L (d x) = d (L x) :=
  lift_d (d.comp L.toLinearMap) x

open scoped IsMulCommutative in
private theorem exists_lift_nc {R : Type*} [Semiring R] [Algebra ℝ R]
    (f : X →ₗ[ℝ] R) (h : ∀ x y, Commute (f x) (f y)) :
    ∃ g : DiffOp X →ₐ[ℝ] R, ∀ x, g (d x) = f x := by
  let S := Algebra.adjoin ℝ (Set.range f)
  have : IsMulCommutative S := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact fun _ => h x y
  let f' : X →ₗ[ℝ] S := f.codRestrict S.toSubmodule fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  refine ⟨S.val.comp (lift (R := ↥S) f'), fun x => ?_⟩
  rw [AlgHom.comp_apply, lift_d]; rfl

private theorem rep_exists (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∃ g : DiffOp X →ₐ[ℝ] Module.End ℝ (Poly X), ∀ x, g (d x) = Poly.directional x :=
  exists_lift_nc { toFun := Poly.directional, map_add' := Poly.directional_add,
                   map_smul' := fun r x => Poly.directional_smul x r } Poly.directional_commute

private def rep : DiffOp X →ₐ[ℝ] Module.End ℝ (Poly X) := (rep_exists X).choose

instance : Module (DiffOp X) (Poly X) := Module.compHom _ rep.toRingHom

instance : IsScalarTower ℝ (DiffOp X) (Poly X) :=
  IsScalarTower.of_algebraMap_smul fun r p => by
    change rep _ p = _; rw [rep.commutes]; rfl

instance : SMulCommClass ℝ (DiffOp X) (Poly X) := IsScalarTower.to_smulCommClass
instance : SMulCommClass (DiffOp X) ℝ (Poly X) := .symm ..

def On (A : DiffOp (SeedEcTower.HMat ℕ)) (s : Finset ℕ) : Prop :=
  ∀ ⦃f : SeedEcTower.HMat ℕ →L[ℝ] SeedEcTower.HMat ℕ⦄,
    (∀ x, x.On s → f x = x) → push f A = A

end DiffOp

def Poly.Along {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (p : Poly X) (v : X) : Prop :=
  d v ^ 2 • p = 0

/-! ## 3. Shell polynomials & quaternionic test systems (`C06/EPoly/Shell`, `C06/QGram/Defs`) -/

namespace Poly

structure Pins (p : Poly (SeedEcTower.HMat ℕ)) (s : Finset ℕ) : Prop where
  same {W V} : (∀ X : SeedEcTower.HMat ℕ, X.Tint → X.On s → ⟪W, X⟫ = ⟪V, X⟫) → p W = p V

structure Shell (p : Poly (SeedEcTower.HMat ℕ)) (s : Finset ℕ) : Prop extends p.Pins s where
  along {x : SeedEcTower.QRow ℕ} {c} : x.TintRay c → p.Along x.sq

def Sunny (p : Poly (SeedEcTower.HMat ℕ)) (W : SeedEcTower.HMat ℕ) : Prop :=
  ∀ ⦃V⦄, W ≤ V → 0 ≤ p V

end Poly

def ux (x : SeedEcTower.QRow ℕ) : DiffOp (SeedEcTower.HMat ℕ) := d x.sq
def bra (x y : SeedEcTower.QRow ℕ) : DiffOp (SeedEcTower.HMat ℕ) := ux (x - y) - ux x - ux y
abbrev br (i j : ℕ) : DiffOp (SeedEcTower.HMat ℕ) :=
  bra (SeedEcTower.QMat.unitRow i) (SeedEcTower.QMat.unitRow j)

abbrev PSys := Finset Edge → Poly (SeedEcTower.HMat ℕ)

structure Tensorial (J : PSys) (s : Finset ℕ) (P : PSys) : Prop where
  shell {S} (h : Fresh s S) : (P S).Shell (s ∪ footprint S)
  split {S T} {W U : SeedEcTower.HMat ℕ} :
    Fresh s S → Fresh (s ∪ footprint S) T →
    W.On (s ∪ footprint S) → U.On (footprint T) →
    P (S ∪ T) (W + U) = P S W * J T U

structure Moments (J : PSys) : Prop where
  diag (e : Edge) (r t : ℝ) :
    J {e} (r • SeedEcTower.HMat.diagId {e.a} + t • SeedEcTower.HMat.diagId {e.b}) = r + t
  one {e E : Edge} :
    e.Reads E → SeedEcTower.color E.b = SeedEcTower.color E.a →
    (br E.b E.a • J {e}) 0 = -2 * E.q.re
  two {e f E F : Edge} :
    Disjoint e.supp f.supp → e.Reads E → f.Reads F →
    SeedEcTower.color E.b = SeedEcTower.color F.a →
    SeedEcTower.color F.b = SeedEcTower.color E.a →
    ((br E.b F.a * br F.b E.a) • J {e, f}) 0 = -2 * (F.q * E.q).re
  three {e f g E F G : Edge} :
    Disjoint e.supp f.supp → Disjoint e.supp g.supp → Disjoint f.supp g.supp →
    e.Reads E → f.Reads F → g.Reads G →
    SeedEcTower.color E.b = SeedEcTower.color F.a →
    SeedEcTower.color F.b = SeedEcTower.color G.a →
    SeedEcTower.color G.b = SeedEcTower.color E.a →
    ((br E.b F.a * br F.b G.a * br G.b E.a) • J {e, f, g}) 0 =
      -2 * (G.q * F.q * E.q).re

structure Test (J : PSys) : Prop extends Tensorial J ∅ J, Moments J where
  emp : J ∅ = 1

structure PositiveAt (s : Finset ℕ) (P : PSys) (W : SeedEcTower.HMat ℕ) : Prop where
  on : W.On s
  sunny {S} (h : Fresh s S) : (P S).Sunny W

def fit (s : Finset ℕ) (D : Set (SeedEcTower.HMat ℕ)) (f : SeedEcTower.HMat ℕ → ℝ) :
    Poly (SeedEcTower.HMat ℕ) :=
  Classical.epsilon fun p => p.Shell s ∧ Set.EqOn p f D

def qBasisVec : Fin 4 → ℍ
  | ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨2, _⟩ => ⟨0, 0, 1, 0⟩
  | ⟨3, _⟩ => ⟨0, 0, 0, 1⟩

lemma qBasisVec_norm (k : Fin 4) : ‖qBasisVec k‖ = 1 := by
  have hsq : ‖qBasisVec k‖ * ‖qBasisVec k‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self]
    fin_cases k <;> simp [qBasisVec, Quaternion.normSq_def]
  nlinarith [norm_nonneg (qBasisVec k)]

private lemma exists_edge_local (s : Finset ℕ) (c d : SeedEcTower.Color) {q : ℍ} (hq : ‖q‖ = 1) :
    ∃ e : Edge, Disjoint s e.supp ∧ SeedEcTower.color e.a = c ∧ SeedEcTower.color e.b = d ∧ e.q = q := by
  have hax : ∀ (t : Finset ℕ) (col : SeedEcTower.Color), ∃ i, SeedEcTower.color i = col ∧ i ∉ t := by
    intro t col
    refine ⟨col.axis (t.sup id + 1), SeedEcTower.color_axis col _, fun hm => ?_⟩
    have h1 : col.axis (t.sup id + 1) ≤ t.sup id := Finset.le_sup (f := id) hm
    have h2 : col.axis (t.sup id + 1) / 2 = t.sup id + 1 := col.axis_div_two _
    omega
  obtain ⟨a, ha, ha'⟩ := hax s c
  obtain ⟨b, hb, hb'⟩ := hax (insert a s) d
  rw [Finset.mem_insert, not_or] at hb'
  exact ⟨⟨a, b, q, Ne.symm hb'.1, hq⟩, by simp [Edge.supp, ha', hb'.2], ha, hb, rfl⟩

def gramEdge (s : Finset ℕ) (c d : SeedEcTower.Color) (k : Fin 4) : Edge :=
  (exists_edge_local s c d (qBasisVec_norm k)).choose

def gramRaw (s : Finset ℕ) (P : PSys) (W : SeedEcTower.HMat ℕ) : SeedEcTower.QMat ℕ ℕ :=
  ∑ i ∈ s, ∑ j ∈ s, SeedEcTower.QMat.single i j
    ((-(1 / 2 : ℝ)) • ∑ k : Fin 4,
      let e := gramEdge s (SeedEcTower.color i) (SeedEcTower.color j) k
      ((br i e.a * br j e.b) • P {e}) W • star (qBasisVec k))

def gram (s : Finset ℕ) (P : PSys) (W : SeedEcTower.HMat ℕ) : SeedEcTower.HMat ℕ :=
  (gramRaw s P W).herm

end Eul

/-! ## 4. Object colors & `TowerUnified.Pen` / `Tests` extensions -/

inductive ObColors {C : Sheet} [C.Tensor] [C.Tag] : C.Ob → Set ℝ → Prop
  | tag {s : Set ℝ} (X : C.Ob) {r : ℝ} : r ∈ s → ObColors (X.tag r) s
  | one (s) : ObColors 1 s
  | of_zero (h : ∀ Y : C.Ob, (0 : C.Ob).Apart Y) (s) : ObColors 0 s
  | mul {X Y s} : ObColors X s → ObColors Y s → ObColors (X * Y) s

namespace PenExt

variable {T : SeedEcTower.Tower} {C : Sheet}

structure KClosed (P : C.Ob → Prop) : Prop where
  zero : P 0
  plus {X Y} : P X → P Y → P (HasPlus.plus X Y)
  kernel {f g : C.Arr} : f.Mono → Sheet.Exact f g → P g.src → P g.tgt → P f.src

structure AdditiveOn (P : C.Ob → Prop) (ν : C.Ob → ℝ) : Prop extends KClosed P where
  shortExact {f g : C.Arr} : Sheet.ShortExact f g → P f.src → P f.tgt → P g.tgt →
    ν f.tgt = ν f.src + ν g.tgt

def restrictDom (F : TowerUnified.Pen T C) (D : Set (SeedEcTower.HMat ℕ)) : TowerUnified.Pen T C :=
  { F with dom := D }

structure LexAt (F : TowerUnified.Pen T C) (u d : SeedEcTower.HMat ℕ) (s t : T.A) : Prop where
  mono : (F.col u d s t).Mono
  exact : Sheet.Exact (F.col u d s t) (F.row u d s t)

abbrev ExAt (F : TowerUnified.Pen T C) (u d : SeedEcTower.HMat ℕ) (s t : T.A) : Prop :=
  Sheet.ShortExact (F.col u d s t) (F.row u d s t)

structure Linear (F : TowerUnified.Pen T C) [C.Linear SeedC03.KB] : Prop where
  map_sca {u} : u ∈ F.dom → ∀ a : SeedC03.KB,
    F.map u u (algebraMap SeedC03.KB T.A a) = (F.obj u).sca a

structure Lex (F : TowerUnified.Pen T C) : Prop
    extends TowerUnified.Pen.Domain F.supp F.dom, F.Act where
  lexAt {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → LexAt F u d s t

structure Ex (F : TowerUnified.Pen T C) : Prop extends Lex F where
  epi {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → (F.row u d s t).Epi

structure Fine (F : TowerUnified.Pen T C) [C.Linear SeedC03.KB] : Prop
    extends Ex F, Linear F where
  nonempty : F.dom.Nonempty

structure IsOne (F : TowerUnified.Pen T C) [C.Tensor] [C.Linear SeedC03.KB] : Prop
    extends Ex F, Linear F where
  supp : F.supp = ∅
  dom : F.dom = {0}
  obj : F.obj 0 = 1

def Colors (F : TowerUnified.Pen T C) [C.Tensor] [C.Tag] (s : Set ℝ) : Prop :=
  F.All fun X => ObColors X s

def boxDom (D E : Set (SeedEcTower.HMat ℕ)) : Set (SeedEcTower.HMat ℕ) :=
  {w | ∃ u ∈ D, ∃ v ∈ E, w = u + v}

structure Joint [C.Tensor] (H F G : TowerUnified.Pen T C) : Prop where
  supp : H.supp = F.supp ∪ G.supp
  disjoint : Disjoint F.supp G.supp
  mem {u v} : u ∈ F.dom → v ∈ G.dom → u + v ∈ H.dom
  obj {u v} : u ∈ F.dom → v ∈ G.dom → H.obj (u + v) = F.obj u * G.obj v
  map {u u' v v' s t} : u ∈ F.dom → u' ∈ F.dom → v ∈ G.dom → v' ∈ G.dom →
    s ∈ T.H (u' - u) → t ∈ T.H (v' - v) →
    H.map (u + v) (u' + v') (s * t) = F.map u u' s * G.map v v' t

structure Product [C.Tensor] (H F G : TowerUnified.Pen T C) : Prop extends Joint H F G where
  dom : H.dom = TowerUnified.Pen.hull (F.supp ∪ G.supp) (boxDom F.dom G.dom)

def prod [C.Tensor] (F G : TowerUnified.Pen T C) : TowerUnified.Pen T C :=
  haveI : Nonempty (TowerUnified.Pen T C) :=
    ⟨{ supp := ∅, dom := ∅, obj := fun _ => 0,
       map := fun _ _ _ => (0 : C.Ob).zero 0, map_on := fun _ _ _ => ⟨rfl, rfl⟩ }⟩
  Classical.epsilon fun H : TowerUnified.Pen T C =>
    H.supp = F.supp ∪ G.supp ∧
    H.dom = TowerUnified.Pen.hull (F.supp ∪ G.supp) (boxDom F.dom G.dom) ∧
    (∀ u ∈ F.dom, ∀ v ∈ G.dom, H.obj (u + v) = F.obj u * G.obj v) ∧
    (∀ u ∈ F.dom, ∀ u' ∈ F.dom, ∀ v ∈ G.dom, ∀ v' ∈ G.dom,
      ∀ s ∈ T.H (u' - u), ∀ t ∈ T.H (v' - v),
        H.map (u + v) (u' + v') (s * t) = F.map u u' s * G.map v v' t)

def ep (F : TowerUnified.Pen T C) (ν : C.Ob → ℝ) : Eul.Poly (SeedEcTower.HMat ℕ) :=
  Eul.fit F.supp F.dom (fun w => ν (F.obj w))

def extSys [C.Tensor] (F : TowerUnified.Pen T C) (Y : TowerUnified.Tests T C) (ν : C.Ob → ℝ) :
    Eul.PSys :=
  fun S => ep (prod F (Y S)) ν

def gram [C.Tensor] (F : TowerUnified.Pen T C) (Y : TowerUnified.Tests T C) (ν : C.Ob → ℝ)
    (W : SeedEcTower.HMat ℕ) : SeedEcTower.HMat ℕ :=
  Eul.gram F.supp (extSys F Y ν) W

def Detect (F : TowerUnified.Pen T C) (X : SeedEcTower.HMat ℕ → C.Cut)
    (u v : SeedEcTower.HMat ℕ) (s t : T.A) : Prop :=
  (F.map u v s).comap (X v) ⊓ (F.map u v t).comap (X v) ≤ X u

def closeCut (F : TowerUnified.Pen T C) (D : Set (SeedEcTower.HMat ℕ))
    (X : SeedEcTower.HMat ℕ → C.Cut) (u : SeedEcTower.HMat ℕ) : C.Cut :=
  Classical.epsilon fun Y : C.Cut =>
    ∀ x, x ∈ Y ↔ x ∈ (F.obj u).full ∧
      ∀ v ∈ D, ∀ s ∈ T.H (v - u), F.map u v s x ∈ X v

def quot (F : TowerUnified.Pen T C) [C.Coker] (X : SeedEcTower.HMat ℕ → C.Cut) :
    TowerUnified.Pen T C where
  supp := F.supp
  dom := F.dom
  obj u := (F.obj u).quot (X u)
  map u v s :=
    letI : Nonempty C.Arr := ⟨((F.obj u).quot (X u)).zero ((F.obj v).quot (X v))⟩
    let p := (F.obj u).proj (X u)
    let q := (F.obj v).proj (X v)
    let g := Classical.epsilon fun g : C.Arr =>
      Arr.On g ((F.obj u).quot (X u)) ((F.obj v).quot (X v)) ∧
      Arr.comp g p = Arr.comp q (F.map u v s)
    letI := Classical.propDecidable (Arr.On g ((F.obj u).quot (X u)) ((F.obj v).quot (X v)))
    if Arr.On g ((F.obj u).quot (X u)) ((F.obj v).quot (X v)) then g
    else ((F.obj u).quot (X u)).zero ((F.obj v).quot (X v))
  map_on u v s := by
    dsimp only
    split_ifs with h
    · exact h
    · exact ⟨rfl, rfl⟩

def pdDom (s : Finset ℕ) : Set (SeedEcTower.HMat ℕ) :=
  {W | W.Width s ∧ W.PosDefOn s}

def dpDom (s : Finset ℕ) : Set (SeedEcTower.HMat ℕ) :=
  {W | W.Width s ∧ W.PosDefOn s ∧ ∀ i j, i ≠ j → W.mat i j = 0}

def dpSet (s : Finset ℕ) (p : SeedEcTower.HMat ℕ → Prop) : Set (SeedEcTower.HMat ℕ) :=
  {A | A ∈ dpDom s ∧ p A}

def dpHull (s : Finset ℕ) (p : SeedEcTower.HMat ℕ → Prop) : Set (SeedEcTower.HMat ℕ) :=
  TowerUnified.Pen.hull s (dpSet s p)

structure PD (F : TowerUnified.Pen T C) [C.Linear SeedC03.KB] (s : Finset ℕ) : Prop
    extends Ex F, Linear F where
  supp : F.supp = s
  dom : F.dom = pdDom s

def red {W : Coh} (F : TowerUnified.Pen T W.C) (v : W.Place) (h : ℝ) : TowerUnified.Pen T W.C where
  supp := F.supp
  dom := F.dom
  obj u := v.red h (F.obj u)
  map u w s := v.redArr h (F.map u w s)
  map_on u w s := ⟨by rw [SeedC03.Coh.Place.redArr, Tensor.src_mul, F.src_map]; rfl,
    by rw [SeedC03.Coh.Place.redArr, Tensor.tgt_mul, F.tgt_map]; rfl⟩

def spec {W : Coh} (F : TowerUnified.Pen T W.C) (v : W.Place) (h : ℝ)
    (X : SeedEcTower.HMat ℕ → W.G.Cut) (u : SeedEcTower.HMat ℕ) : W.C.Cut :=
  v.spec h (F.obj u) (X u)

def tensR [C.Tensor] (F : TowerUnified.Pen T C) (X : C.Ob) : TowerUnified.Pen T C where
  supp := F.supp
  dom := F.dom
  obj u := F.obj u * X
  map u v s := F.map u v s * X.id
  map_on u v s := ⟨by rw [Tensor.src_mul, F.src_map]; rfl, by rw [Tensor.tgt_mul, F.tgt_map]; rfl⟩

end PenExt

namespace TestsExt

variable {T : SeedEcTower.Tower} {C : Sheet}

def ep (Y : TowerUnified.Tests T C) (ν : C.Ob → ℝ) : Eul.PSys :=
  fun S => PenExt.ep (Y S) ν

abbrev J (Y : TowerUnified.Tests T C) [C.Length] : Eul.PSys := ep Y Ob.rk

structure Valid (Y : TowerUnified.Tests T C) [C.Tensor] [C.Linear SeedC03.KB] : Prop where
  fine {S} : Batch S → PenExt.Fine (Y S)
  supp {S} : Batch S → (Y S).supp = footprint S
  diag (e : Edge) {a b : ℚ} : 0 < a + b →
    a • SeedEcTower.HMat.diagId {e.a} + b • SeedEcTower.HMat.diagId {e.b} ∈ (Y {e}).dom
  product {S S'} : Batch S → Batch S' → Disjoint (footprint S) (footprint S') →
    PenExt.Product (Y (S ∪ S')) (Y S) (Y S')
  emp : PenExt.IsOne (Y ∅)

structure Good (Y : TowerUnified.Tests T C) [C.Tensor] [C.Linear SeedC03.KB] [C.Length] : Prop
    extends Valid Y where
  test : Eul.Test (J Y)

structure Tuned (Y : TowerUnified.Tests T C) [C.Tensor] [C.Linear SeedC03.KB]
    (J : Eul.PSys) (P : C.Ob → Prop) (ν : C.Ob → ℝ) : Prop
    extends Valid Y, PenExt.AdditiveOn P ν where
  test : Eul.Test J
  flat {S} : Batch S → (Y S).All Ob.Flat
  pure {S} : Batch S → ∀ X, PenExt.Ex (PenExt.tensR (Y S) X)
  closed {X S u} : P X → Batch S → u ∈ (Y S).dom → P (X * (Y S).obj u)
  scale {X S u} : P X → Batch S → u ∈ (Y S).dom → ν (X * (Y S).obj u) = ν X * J S u

def Tagged (Y : TowerUnified.Tests T C) [C.Tensor] [C.Tag] : Prop :=
  ∀ ⦃S⦄, Batch S → PenExt.Colors (Y S) (⋃ e ∈ S, {(e.a : ℝ)})

end TestsExt

end Conjectures.Bsd.RadcomMegaC07C08
