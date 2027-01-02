import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.PolynomialAveraging
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Reduction
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Forms

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/GeneralizedRamanujan/PureInnerClassFiniteness/Representations.lean c02343043afb618f751ec88da06db5fadc59854875dd767489676fffac101218
Modifications for this proof: renamed the overlapping C3, PI or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
section CQRepDefs

/-! Coordinates for a finite-dimensional family of regular functions on GL, stable under
left translation. We keep formal polynomials over the ground field, including the full
degree-bounded space of right invariants, so that base change is transparent. -/
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction

namespace PIIntegral100.CQ
variable {F K : Type} [Field F] [Field K] {n : ℕ}

abbrev Root (n : ℕ) := {a : Fin n × Fin n // a.1 ≠ a.2}

def tr (a : Root n) (s : K) : MatG n K :=
  Matrix.GeneralLinearGroup.transvection a.val.1 a.val.2 a.property s

theorem tr_val (a : Root n) (s : K) :
    (tr a s).val = Matrix.transvection a.val.1 a.val.2 s := rfl

theorem tr_inv_val (a : Root n) (s : K) :
    ((tr a s)⁻¹).val = Matrix.transvection a.val.1 a.val.2 (-s) := rfl

def Universal (H : GroupModel F n) (p : Reg n F) : Prop :=
  ∀ (K : Type) [Field K] [Algebra F K] (x y : MatGroup n K),
    y ∈ H.points K → test p (x*y) = test p x

structure Rep (H : GroupModel F n) (d : ℕ) (I : Type) [Fintype I] where
  p : I → Reg n F
  invariant : ∀ i, Universal H (p i)
  bounded : ∀ i, (p i).totalDegree ≤ d
  spans : ∀ q : Reg n F, Universal H q → q.totalDegree ≤ d →
    ∃ c : I → F, q = ∑ i, c i • p i
  exponent : I → Fin n → ℤ
  hom : ∀ (K : Type) [Field K] [Algebra F K] (j : I) (t : Fin n → Kˣ)
    (x : MatGroup n K), test (p j) ((torus t)⁻¹ * x) =
      (character (exponent j) t).val * test (p j) x
  steps : GRSingle.Root.Steps F I (Root n)
  compatible : ∀ t : Fin n → ℤ, ∃ e : Root n → ℤ,
    steps.Compatible (fun j => weight (exponent j) t) e
  action : ∀ (K : Type) [Field K] [Algebra F K] (a : Root n) (j : I)
    (s : K) (x : MatGroup n K), test (p j) (tr a s * x) =
      test (p j) x + ∑ m ∈ Finset.range (steps.degree + 1), s^(m+1) *
        ∑ i, algebraMap F K (steps.C a m j i) * test (p i) x

end PIIntegral100.CQ
end

end CQRepDefs

section CQTangDefs

/-! Left matrix directions and first-order evaluation on GL. -/
noncomputable section
namespace PIIntegral100.CQ
open MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

def dcoord (g : MatG n K) (a : Fin n × Fin n) (i : Slot n) : K :=
  if i.1 then (if i.2.1 = a.1 then g.val a.2 i.2.2 else 0)
  else if i.2.2 = a.2 then -(g⁻¹).val i.2.1 a.1 else 0

def dtest (p : MvPolynomial (Slot n) K) (g : MatG n K) (a : Fin n × Fin n) : K :=
  (GRSingle.Root.restrict p (GRSingle.Root.line (coord g) (dcoord g a))).coeff 1

end PIIntegral100.CQ
end

end CQTangDefs

section CQRepUse

/-! Arbitrary left translation and first derivatives in a system of weight coordinates. -/
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction
open scoped Classical

namespace PIIntegral100.CQ
variable {F K : Type} [Field F] [Field K] {n : ℕ}
variable {H : GroupModel F n} {d : ℕ} {I : Type} [Fintype I]

theorem torus_val (t : Fin n → Kˣ) :
    (torus t).val = Matrix.diagonal fun i => (t i).val := rfl

theorem torus_inv (t : Fin n → Kˣ) :
    (torus t)⁻¹ = torus (fun i => (t i)⁻¹) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  rw [Units.val_mul,torus_val,torus_val,Matrix.diagonal_mul_diagonal,Units.val_one]
  simp

theorem tr_map (f : F →+* K) (a : Root n) (s : F) :
    Matrix.GeneralLinearGroup.map f (tr a s) = tr a (f s) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change f ((tr a s).val i j) = _
  rw [tr_val,tr_val,Matrix.transvection,Matrix.transvection,Matrix.add_apply,Matrix.add_apply]
  simp only [Matrix.one_apply,Matrix.single_apply,map_add]
  split_ifs <;> simp

theorem torus_map (f : F →+* K) (t : Fin n → Fˣ) :
    Matrix.GeneralLinearGroup.map f (torus t) =
      torus (fun i => Units.map f.toMonoidHom (t i)) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change f ((torus t).val i j) = _
  rw [torus_val,torus_val,Matrix.diagonal_apply,Matrix.diagonal_apply]
  split
  · rfl
  exact map_zero f

theorem character_map (f : F →+* K) (e : Fin n → ℤ) (t : Fin n → Fˣ) :
    character e (fun i => Units.map f.toMonoidHom (t i)) =
      Units.map f.toMonoidHom (character e t) := by
  simp only [character,map_prod,map_zpow]

variable (R : Rep H d I)

theorem Rep.stable [Algebra F K] (g : MatG n K) (j : I) :
    ∃ c : I → K, ∀ x : MatG n K, test (R.p j) (g*x) = ∑ i, c i * test (R.p i) x := by
  let P (M : Matrix (Fin n) (Fin n) K) := ∃ u : MatG n K, u.val = M ∧
    ∀ j : I, ∃ c : I → K, ∀ x : MatG n K,
      test (R.p j) (u*x) = ∑ i, c i * test (R.p i) x
  suffices h : P g.val by
    obtain ⟨u,hu,he⟩ := h
    rw [show g = u from Units.ext hu.symm]
    exact he j
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero P g.val g.det_ne_zero
  · intro D hD
    rw [Matrix.det_diagonal,Finset.prod_ne_zero_iff] at hD
    let t := fun i => Units.mk0 (D i) (hD i (Finset.mem_univ i))
    refine ⟨torus t,rfl,fun k =>
      ⟨fun i => if i = k then (character (R.exponent k) (fun l => (t l)⁻¹)).val else 0,
       fun x => ?_⟩⟩
    have hh := R.hom K k (fun l => (t l)⁻¹) x
    rw [← torus_inv,inv_inv] at hh
    simp [hh]
  · intro b
    let a : Root n := ⟨(b.i,b.j),b.hij⟩
    refine ⟨tr a b.c,rfl,fun k => ⟨fun i => (if i = k then 1 else 0) +
      ∑ m ∈ Finset.range (R.steps.degree + 1), b.c^(m+1) *
        algebraMap F K (R.steps.C a m k i),fun x => ?_⟩⟩
    rw [R.action]
    simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (R.steps.degree + 1))]
    simp
  intro A B _ _ hA hB
  obtain ⟨u,hu,ha⟩ := hA
  obtain ⟨v,hv,hb⟩ := hB
  refine ⟨u*v,by rw [Units.val_mul,hu,hv],fun k => ?_⟩
  obtain ⟨c,hc⟩ := ha k
  choose b he using hb
  refine ⟨fun i => ∑ l, c l * b l i, fun x => ?_⟩
  rw [mul_assoc,hc]
  simp only [he,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

def Rep.tests (sep : ∀ x y : MatG n (AlgebraicClosure F), (∀ i, test (R.p i) x = test (R.p i) y) →
    x⁻¹*y ∈ H.geom) : Tests H I where
  p := R.p
  invariant K _ _ j := R.invariant j K
  separate := sep

def Rep.representation (sep : ∀ x y : MatG n (AlgebraicClosure F),
    (∀ i, test (R.p i) x = test (R.p i) y) → x⁻¹*y ∈ H.geom)
    (smooth : R.steps.Smooth (Locus (R.tests sep))) :
    Representation (R.tests sep) (Root n) where
  exponent := R.exponent
  homogeneous K _ _ j t x := by
    change test (R.p j) _ = _ * test (R.p j) x
    rw [torus_map,R.hom,character_map]
    rfl
  steps := R.steps
  compatible := R.compatible
  move a s := by
    refine ⟨tr a s,fun u x hx j => ?_⟩
    change algebraMap F (AlgebraicClosure F) _ = test (R.p j) (Matrix.GeneralLinearGroup.map
      (algebraMap F (AlgebraicClosure F)) (tr a s) * u)
    rw [tr_map,R.action]
    have hh : ∀ i, algebraMap F (AlgebraicClosure F) (x i) = test (R.p i) u := hx
    simp only [GRSingle.Root.Steps.step,GRSingle.Root.Steps.piece,map_add,map_sum,
      map_mul,map_pow,hh]
  smooth := smooth

open Polynomial GRSingle.Root

theorem line_tr (g : MatG n K) (a : Root n) (s : K) :
    (fun i => (line (coord g) (dcoord g a.val) i).eval s) = coord (tr a s * g) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b
  · change ((C ((g⁻¹).val i j) + C (if j = a.val.2 then -(g⁻¹).val i a.val.1 else 0) *
      X : Polynomial K).eval s) = ((tr a s * g)⁻¹).val i j
    rw [mul_inv_rev,Units.val_mul,tr_inv_val,eval_add,eval_mul,eval_C,eval_C,eval_X]
    by_cases he : j = a.val.2
    · rw [ite_eq_left he,he,Matrix.mul_transvection_apply_same]
      ring
    rw [ite_eq_right he,Matrix.mul_transvection_apply_of_ne _ _ _ _ he,zero_mul,add_zero]
  change ((C (g.val i j) + C (if i = a.val.1 then g.val a.val.2 j else 0) *
    X : Polynomial K).eval s) = (tr a s * g).val i j
  rw [Units.val_mul,tr_val,eval_add,eval_mul,eval_C,eval_C,eval_X]
  by_cases he : i = a.val.1
  · rw [ite_eq_left he,he,Matrix.transvection_mul_apply_same,mul_comm _ s]
  rw [ite_eq_right he,Matrix.transvection_mul_apply_of_ne _ _ _ _ he,zero_mul,add_zero]

theorem Rep.dtest_tr [Algebra F K] [Infinite K] (g : MatG n K) (a : Root n) (j : I) :
    dtest (MvPolynomial.map (algebraMap F K) (R.p j)) g a.val =
      ∑ i, algebraMap F K (R.steps.C a 0 j i) * test (R.p i) g := by
  let c (m : ℕ) := ∑ i, algebraMap F K (R.steps.C a m j i) * test (R.p i) g
  let Q := C (test (R.p j) g) + ∑ m ∈ Finset.range (R.steps.degree + 1), X^(m+1) * C (c m)
  have he : GRSingle.Root.restrict (MvPolynomial.map (algebraMap F K) (R.p j))
      (line (coord g) (dcoord g a.val)) = Q := by
    apply Polynomial.funext
    intro s
    rw [restrict_eval,line_tr,← MvPolynomial.eval₂_eq_eval_map]
    change test (R.p j) (tr a s * g) = _
    rw [R.action]
    simp only [Q,eval_add,eval_C,eval_finsetSum,eval_mul,eval_pow,eval_X]
    rfl
  rw [dtest,he]
  simp only [Q,coeff_add,coeff_C,ite_eq_right one_ne_zero,zero_add,finsetSum_coeff,coeff_mul_C,coeff_X_pow]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · simp [c]
  intro m _ hm
  simp [hm]

/-- Clearing a common factor of 1+s changes neither the first jet nor the test for
vanishing of the tangent vector, provided the constant term is zero. -/
theorem line_denominator {J : Type} (f : K → J → K) (L : J → Polynomial K)
    (h : ∀ i, ∃ e : Polynomial K, ∀ s : K, 1+s ≠ 0 →
      (1+s) * f s i = (1+s) * (L i).eval s + s^2 * e.eval s)
    (p : MvPolynomial J K) :
    ∃ (m : ℕ) (r : Polynomial K), ∀ s : K, 1+s ≠ 0 →
      (1+s)^m * MvPolynomial.eval (f s) p =
        (1+s)^m * (GRSingle.Root.restrict p L).eval s + s^2 * r.eval s := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,0,fun s _ => ?_⟩
    simp [restrict_eval]
  | add p q hp hq =>
    obtain ⟨m,r,hr⟩ := hp
    obtain ⟨n,t,ht⟩ := hq
    refine ⟨m+n,(1+X)^n * r + (1+X)^m * t,fun s hs => ?_⟩
    have he (P Q : MvPolynomial J K) : GRSingle.Root.restrict (P+Q) L =
        GRSingle.Root.restrict P L + GRSingle.Root.restrict Q L := MvPolynomial.eval₂_add ..
    simp only [map_add,he,eval_add,eval_mul,eval_pow,eval_one,eval_X,pow_add]
    linear_combination (1+s)^n * hr s hs + (1+s)^m * ht s hs
  | mul_X p i hp =>
    obtain ⟨m,r,hr⟩ := hp
    obtain ⟨e,he⟩ := h i
    refine ⟨m+1,(1+X)^m * GRSingle.Root.restrict p L * e +
      r * ((1+X) * L i + X^2 * e),fun s hs => ?_⟩
    have hh : GRSingle.Root.restrict (p * MvPolynomial.X i) L =
        GRSingle.Root.restrict p L * L i := by
      rw [GRSingle.Root.restrict,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
      rfl
    simp only [map_mul,MvPolynomial.eval_X,hh,eval_add,eval_mul,eval_pow,eval_one,
      eval_X,pow_add,pow_one]
    rw [mul_mul_mul_comm,hr s hs,he s hs]
    ring

theorem line_denominator_zero [Infinite K] {J : Type} (f : K → J → K)
    (L : J → Polynomial K)
    (h : ∀ i, ∃ e : Polynomial K, ∀ s : K, 1+s ≠ 0 →
      (1+s) * f s i = (1+s) * (L i).eval s + s^2 * e.eval s)
    (p : MvPolynomial J K) (hp : ∀ s, MvPolynomial.eval (f s) p = 0) :
    (GRSingle.Root.restrict p L).coeff 1 = 0 := by
  obtain ⟨m,r,hr⟩ := line_denominator f L h p
  let Q := GRSingle.Root.restrict p L
  have hz : (1+X)^m * Q + X^2 * r = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ (α := K)).sdiff (Set.finite_singleton (-1)) |>.mono
    rintro s ⟨_,hs⟩
    have hn : 1+s ≠ 0 := by
      intro ha
      exact hs (show s = -1 from eq_neg_of_add_eq_zero_right ha)
    change Polynomial.eval s _ = _
    rw [eval_add,eval_mul,eval_pow,eval_add,eval_one,eval_X,eval_mul,eval_pow,eval_X,
      ← hr s hn,hp,mul_zero,eval_zero]
  have h₀ : Q.coeff 0 = 0 := by
    have hh := congrArg (fun t : Polynomial K => t.eval 0) hz
    simpa [coeff_zero_eq_eval_zero] using hh
  have h₁ := congrArg (fun t : Polynomial K => t.coeff 1) hz
  rw [coeff_add,sparse _ _ one_pos (by intros; omega),h₀,coeff_X_pow_mul',
    coeff_zero_eq_eval_zero,eval_pow,eval_add,eval_one,eval_X] at h₁
  simpa using h₁

theorem Rep.dtest_diag [Algebra F K] [Infinite K] (g : MatG n K) (k : Fin n) (j : I)
    (hz : test (R.p j) g = 0) :
    dtest (MvPolynomial.map (algebraMap F K) (R.p j)) g (k,k) = 0 := by
  let u (s : K) : Kˣ := if h : 1+s ≠ 0 then Units.mk0 (1+s) h else 1
  let t (s : K) (i : Fin n) : Kˣ := if i = k then u s else 1
  let f (s : K) := coord (torus (t s) * g)
  apply line_denominator_zero f
  · rintro ⟨b,i,l⟩
    cases b
    · refine ⟨C (if l = k then (g⁻¹).val i l else 0),fun s hs => ?_⟩
      change (1+s) * ((torus (t s) * g)⁻¹).val i l = (1+s) *
        (C ((g⁻¹).val i l) + C (if l = k then -(g⁻¹).val i k else 0) * X).eval s + _
      rw [mul_inv_rev,Units.val_mul,torus_inv,torus_val,Matrix.mul_diagonal,
        eval_add,eval_mul,eval_C,eval_C,eval_X,eval_C]
      by_cases hl : l = k
      · subst l
        simp [t,u,hs]
        field_simp
        ring
      simp [t,hl]
    refine ⟨0,fun s hs => ?_⟩
    change (1+s) * (torus (t s) * g).val i l = (1+s) *
      (C (g.val i l) + C (if i = k then g.val k l else 0) * X).eval s + _
    rw [Units.val_mul,torus_val,Matrix.diagonal_mul,eval_add,eval_mul,eval_C,
      eval_C,eval_X,eval_zero]
    by_cases hi : i = k
    · subst i
      simp [t,u,hs]
      ring
    simp [t,hi]
  intro s
  rw [← MvPolynomial.eval₂_eq_eval_map]
  change test (R.p j) (torus (t s) * g) = 0
  have he := R.hom K j (fun i => (t s i)⁻¹) g
  rwa [← torus_inv,inv_inv,hz,mul_zero] at he

end PIIntegral100.CQ
end

end CQRepUse

section CQRepWeights

/-! A split torus acts diagonally on the monomials in the matrix and inverse matrix
entries. Its characters separate, so the degree-bounded subspace of right invariants
has a weight basis. All identities are maintained under arbitrary field extension. -/
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction
open scoped Classical
open MvPolynomial

namespace PIIntegral100.CQ
variable {F K : Type} [Field F] [Field K] {n : ℕ}
variable {H : GroupModel F n} {d : ℕ}

theorem character_add (e b : Fin n → ℤ) (t : Fin n → Kˣ) :
    character (e+b) t = character e t * character b t := by
  simp only [character,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem character_single (k : Fin n) (r : ℤ) (t : Fin n → Kˣ) :
    character (Pi.single k r) t = t k ^ r := by
  rw [character,Finset.prod_eq_single_of_mem k (Finset.mem_univ k),Pi.single_eq_same]
  intro i _ hi
  rw [Pi.single_eq_of_ne hi,zpow_zero]

def charHom (K : Type) [Field K] (e : Fin n → ℤ) : (Fin n → Kˣ) →* K where
  toFun t := (character e t).val
  map_one' := by simp [character]
  map_mul' t u := by
    simp only [character,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib,Units.val_mul]

theorem zpow_unique [Infinite K] {a b : ℤ} (h : ∀ z : Kˣ, z ^ a = z ^ b) : a = b := by
  have bad (m p : ℤ) (hlt : m < p) (he : ∀ z : Kˣ, z ^ m = z ^ p) : False := by
    let r := (p-m).toNat
    have hr : 0 < r := by unfold r; omega
    have hp : (Polynomial.X : Polynomial K)^r = 1 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_univ (α := K)).sdiff (Set.finite_singleton 0) |>.mono
      rintro t ⟨_,ht⟩
      let z := Units.mk0 t (show t ≠ 0 from ht)
      have hz : z ^ r = 1 := by
        rw [← zpow_natCast,show (r : ℤ) = p-m by unfold r; omega,zpow_sub,← he z,mul_inv_cancel]
      change Polynomial.eval t _ = _
      rw [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one]
      exact (Units.val_pow_eq_pow_val z r).symm.trans (congrArg Units.val hz)
    have h0 := congrArg (Polynomial.eval 0) hp
    simp [zero_pow hr.ne'] at h0
  rcases lt_trichotomy a b with ha|ha|ha
  · exact (bad a b ha h).elim
  · exact ha
  exact (bad b a ha (fun z => (h z).symm)).elim

theorem character_unique [Infinite K] {a b : Fin n → ℤ}
    (h : ∀ t : Fin n → Kˣ, (character a t).val = (character b t).val) : a = b := by
  funext k
  apply zpow_unique (K := K)
  intro z
  let t := fun i : Fin n => if i = k then z else 1
  have he (e : Fin n → ℤ) : character e t = z ^ e k := by
    rw [character,Finset.prod_eq_single_of_mem k (Finset.mem_univ k)]
    · simp [t]
    intro i _ hi
    simp [t,hi]
  rw [← he a,← he b]
  exact Units.ext (h t)

theorem char_independent [Infinite K] :
    LinearIndependent K (fun (e : Fin n → ℤ) (t : Fin n → Kˣ) => (character e t).val) := by
  have hi : Function.Injective (charHom (n := n) K) := by
    intro a b hab
    exact character_unique (K := K) fun t => DFunLike.congr_fun hab t
  exact (linearIndependent_monoidHom (Fin n → Kˣ) K).comp _ hi

def stretch (t : Fin n → Kˣ) (x : Slot n → K) (i : Slot n) : K :=
  if i.1 then ((t i.2.1)⁻¹).val * x i else (t i.2.2).val * x i

theorem stretch_coord (t : Fin n → Kˣ) (x : MatG n K) :
    coord ((torus t)⁻¹ * x) = stretch t (coord x) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b
  · change (((torus t)⁻¹ * x)⁻¹).val i j = (t j).val * (x⁻¹).val i j
    rw [mul_inv_rev,inv_inv,Units.val_mul,torus_val,Matrix.mul_diagonal,mul_comm]
  change ((torus t)⁻¹ * x).val i j = ((t i)⁻¹).val * x.val i j
  rw [Units.val_mul,torus_inv,torus_val,Matrix.diagonal_mul]

def Weighs (e : Fin n → ℤ) (p : Reg n F) : Prop :=
  ∀ (K : Type) [Field K] [Algebra F K] (t : Fin n → Kˣ) (x : Slot n → K),
    aeval (stretch t x) p = (character e t).val * aeval x p

theorem Weighs.hom {p : Reg n F} {e : Fin n → ℤ} (hp : Weighs e p)
    [Algebra F K] (t : Fin n → Kˣ) (x : MatG n K) :
    test p ((torus t)⁻¹ * x) = (character e t).val * test p x := by
  change aeval (coord ((torus t)⁻¹ * x)) p = _ * aeval (coord x) p
  rw [stretch_coord,hp K]

theorem weighs_X (i : Slot n) : ∃ e : Fin n → ℤ, Weighs (F := F) e (X i) := by
  rcases i with ⟨b,i,j⟩
  cases b
  · refine ⟨Pi.single j 1,fun K _ _ t x => ?_⟩
    rw [aeval_X,aeval_X,character_single,zpow_one]
    rfl
  refine ⟨Pi.single i (-1),fun K _ _ t x => ?_⟩
  rw [aeval_X,aeval_X,character_single,zpow_neg,zpow_one]
  rfl

theorem weighs_monomial (s : Slot n →₀ ℕ) (c : F) :
    ∃ e, Weighs e (monomial s c) := by
  apply MvPolynomial.induction_on_monomial (motive := fun p : Reg n F => ∃ e, Weighs e p)
  · intro a
    refine ⟨0,fun K _ _ t x => ?_⟩
    simp [character]
  intro p i hp
  obtain ⟨e,he⟩ := hp
  obtain ⟨b,hb⟩ := weighs_X (F := F) i
  refine ⟨e+b,fun K _ _ t x => ?_⟩
  rw [map_mul,map_mul,he K,hb K,character_add,Units.val_mul]
  ring

theorem weighs_decomp (p : Reg n F) :
    ∃ (s : Finset (Fin n → ℤ)) (q : (Fin n → ℤ) → Reg n F),
      p = ∑ e ∈ s, q e ∧ ∀ e, Weighs e (q e) ∧ (q e).totalDegree ≤ p.totalDegree := by
  choose w hw using fun u => weighs_monomial u (p.coeff u)
  let q := fun e => ∑ u ∈ p.support with w u = e, monomial u (p.coeff u)
  refine ⟨p.support.image w,q,?_,fun e => ⟨?_,?_⟩⟩
  · exact p.as_sum.trans (Finset.sum_fiberwise_of_maps_to
      (fun _ => Finset.mem_image_of_mem w) (fun u => monomial u (p.coeff u))).symm
  · intro K _ _ t x
    simp only [q,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [← (Finset.mem_filter.mp hu).2]
    exact hw u K t x
  apply totalDegree_finsetSum_le
  intro u hu
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree (Finset.mem_filter.mp hu).1)

set_option maxHeartbeats 800000 in
theorem invariant_components [Infinite F] (p : Reg n F) (hp : Universal H p)
    (s : Finset (Fin n → ℤ)) (q : (Fin n → ℤ) → Reg n F)
    (he : p = ∑ e ∈ s, q e) (hw : ∀ e, Weighs e (q e)) :
    ∀ e ∈ s, Universal H (q e) := by
  intro e he' K _ _ x y hy
  let : Infinite K := Infinite.of_injective _ (algebraMap F K).injective
  let c := fun b => test (q b) (x*y) - test (q b) x
  have hc : ∑ b ∈ s, c b • (fun t : Fin n → Kˣ => (character b t).val) = 0 := by
    funext t
    have hx := hp K ((torus t)⁻¹ * x) y hy
    rw [mul_assoc,he] at hx
    have hs (z : MatG n K) : test (∑ b ∈ s, q b) z = ∑ b ∈ s, test (q b) z :=
      map_sum (aeval (coord z)) _ _
    rw [hs,hs] at hx
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c,Pi.zero_apply]
    rw [← sub_eq_zero,← Finset.sum_sub_distrib] at hx
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) hx
    rw [(hw b).hom t,(hw b).hom t]
    ring
  exact sub_eq_zero.mp (linearIndependent_iff'.mp char_independent s c hc e he')

structure BasisFamily (H : GroupModel F n) (d : ℕ) (I : Type) [Fintype I] where
  p : I → Reg n F
  e : I → Fin n → ℤ
  invariant : ∀ i, Universal H (p i)
  bounded : ∀ i, (p i).totalDegree ≤ d
  weighs : ∀ i, Weighs (e i) (p i)
  indep : LinearIndependent F p
  spans : ∀ q : Reg n F, Universal H q → q.totalDegree ≤ d →
    ∃ c : I → F, q = ∑ i, c i • p i

theorem exists_basis [Infinite F] (H : GroupModel F n) (d : ℕ) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (BasisFamily H d I) := by
  let S := {q : Reg n F | Universal H q ∧ q.totalDegree ≤ d ∧ ∃ e, Weighs e q}
  obtain ⟨B,hB,hs,hl⟩ := exists_linearIndependent F S
  let V := restrictTotalDegree (Slot n) F d
  have hb (i : B) : i.val ∈ V := (mem_restrictTotalDegree _ _ _).mpr (hB i.property).2.1
  have hl' : LinearIndependent F (fun i : B => (⟨_,hb i⟩ : V)) :=
    LinearIndependent.of_comp V.subtype hl
  let : Finite B := hl'.finite
  let : Fintype B := Fintype.ofFinite B
  choose e hw using fun i : B => (hB i.property).2.2
  refine ⟨B,inferInstance,⟨⟨Subtype.val,e,fun i => (hB i.property).1,
    fun i => (hB i.property).2.1,hw,hl,?_⟩⟩⟩
  intro p hp hd
  have hh : p ∈ Submodule.span F (Set.range (Subtype.val : B → Reg n F)) := by
    rw [Subtype.range_val,hs]
    obtain ⟨s,q,he,hq⟩ := weighs_decomp p
    have hi := invariant_components p hp s q he fun b => (hq b).1
    rw [he]
    exact Submodule.sum_mem _ fun b h => Submodule.subset_span
      ⟨hi b h,(hq b).2.trans hd,b,(hq b).1⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hh
  exact ⟨c,hc.symm⟩

end PIIntegral100.CQ
end

end CQRepWeights

section CQRepRoot

/-! Polynomial dependence of left elementary matrices on the parameter. Each coefficient
has the same degree bound in the matrix coordinates and inherits right invariance. -/
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure
open scoped Classical
open MvPolynomial

namespace PIIntegral100.CQ
variable {F K : Type} [Field F] [Field K] {n : ℕ}
variable {H : GroupModel F n} {d : ℕ}

def changeEntry {R : Type} [CommRing R] (a : Root n) (x : Slot n → R) (i : Slot n) : R :=
  if i.1 then (if i.2.1 = a.val.1 then x (true,a.val.2,i.2.2) else 0)
  else if i.2.2 = a.val.2 then -x (false,i.2.1,a.val.1) else 0

def shiftEntry (a : Root n) (s : K) (x : Slot n → K) (i : Slot n) : K :=
  x i + changeEntry a x i * s

theorem shift_coord (a : Root n) (s : K) (x : MatG n K) :
    shiftEntry a s (coord x) = coord (tr a s * x) := by
  rw [← line_tr]
  funext i
  simp only [GRSingle.Root.line,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
    Polynomial.eval_X]
  rfl

theorem changeEntry_degree (a : Root n) (i : Slot n) :
    (changeEntry a (X : Slot n → Reg n F) i).totalDegree ≤ 1 := by
  unfold changeEntry
  split_ifs
  · rw [totalDegree_X]
  · rw [totalDegree_zero]; exact Nat.zero_le _
  · rw [← neg_one_smul F (X _),← totalDegree_X (R := F) (false,i.2.1,a.val.1)]
    exact totalDegree_smul_le _ _
  rw [totalDegree_zero]; exact Nat.zero_le _

theorem changeEntry_eval [Algebra F K] (a : Root n) (x : Slot n → K) (i : Slot n) :
    aeval x (changeEntry a (X : Slot n → Reg n F) i) = changeEntry a x i := by
  unfold changeEntry
  split_ifs <;> simp

def rootSeries (a : Root n) : Reg n F →+* Polynomial (Reg n F) :=
  eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (X i) + Polynomial.C (changeEntry a X i) * Polynomial.X)

theorem rootSeries_C (a : Root n) (c : F) :
    rootSeries a (C c) = Polynomial.C (C c) := by
  rw [rootSeries,eval₂Hom_C]
  rfl

theorem rootSeries_X (a : Root n) (i : Slot n) :
    rootSeries a (X i : Reg n F) =
      Polynomial.C (X i) + Polynomial.C (changeEntry a X i) * Polynomial.X := by
  rw [rootSeries,eval₂Hom_X']

theorem rootSeries_zero (a : Root n) (p : Reg n F) :
    (rootSeries a p).coeff 0 = p := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction p using MvPolynomial.induction_on with
  | C c => rw [rootSeries_C,Polynomial.eval_C]
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,rootSeries_X,Polynomial.eval_mul,hp,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_X,mul_zero,add_zero]

theorem rootSeries_monomial_degree (a : Root n) (u : Slot n →₀ ℕ) (c : F) :
    ∀ m, ((rootSeries a (monomial u c)).coeff m).totalDegree ≤
      (monomial u c).totalDegree := by
  apply MvPolynomial.induction_on_monomial (motive := fun p : Reg n F =>
    ∀ m, ((rootSeries a p).coeff m).totalDegree ≤ p.totalDegree)
  · intro b m
    rw [rootSeries_C,Polynomial.coeff_C]
    split <;> simp
  intro p i hp m
  by_cases hz : p = 0
  · simp [hz]
  rw [map_mul,rootSeries_X,mul_add,← mul_assoc,Polynomial.coeff_add,Polynomial.coeff_mul_C,
    totalDegree_mul_of_isDomain hz (X_ne_zero _),totalDegree_X]
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (add_le_add (hp m) (totalDegree_X i).le)
  cases m with
  | zero => rw [Polynomial.coeff_mul_X_zero,totalDegree_zero]; exact Nat.zero_le _
  | succ m =>
    rw [Polynomial.coeff_mul_X,Polynomial.coeff_mul_C]
    exact (totalDegree_mul _ _).trans (add_le_add (hp m) (changeEntry_degree a i))

theorem rootSeries_degree (a : Root n) (p : Reg n F) (m : ℕ) :
    ((rootSeries a p).coeff m).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum,map_sum,Polynomial.finsetSum_coeff]
  apply totalDegree_finsetSum_le
  intro u hu
  exact (rootSeries_monomial_degree a u (p.coeff u) m).trans
    ((totalDegree_monomial_le _ _).trans (le_totalDegree hu))

theorem rootSeries_eval [Algebra F K] (a : Root n) (p : Reg n F) (x : Slot n → K) (s : K) :
    ((rootSeries a p).map (aeval x).toRingHom).eval s = aeval (shiftEntry a s x) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [rootSeries_C,Polynomial.map_C,Polynomial.eval_C,aeval_C]
    exact aeval_C x c
  | add p q hp hq => rw [map_add,Polynomial.map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.map_mul,Polynomial.eval_mul,hp,map_mul,aeval_X,rootSeries_X,
      Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X]
    change _ * (aeval x (X i : Reg n F) + aeval x (changeEntry a (X : Slot n → Reg n F) i) *
      s) = _
    rw [aeval_X,changeEntry_eval]
    rfl

theorem rootSeries_test [Algebra F K] (a : Root n) (p : Reg n F) (x : MatG n K) (s : K) :
    ((rootSeries a p).map (aeval (coord x)).toRingHom).eval s = test p (tr a s * x) := by
  rw [rootSeries_eval,shift_coord]
  rfl

theorem rootSeries_invariant [Infinite F] (a : Root n) (p : Reg n F) (hp : Universal H p)
    (m : ℕ) : Universal H ((rootSeries a p).coeff m) := by
  intro K _ _ x y hy
  let : Infinite K := Infinite.of_injective _ (algebraMap F K).injective
  have he : (rootSeries a p).map (aeval (coord (x*y))).toRingHom =
      (rootSeries a p).map (aeval (coord x)).toRingHom := by
    apply Polynomial.funext
    intro s
    rw [rootSeries_test,rootSeries_test,← mul_assoc,hp K _ _ hy]
  have hc := congrArg (fun r : Polynomial K => r.coeff m) he
  rw [Polynomial.coeff_map,Polynomial.coeff_map] at hc
  exact hc

theorem rootSeries_expansion [Algebra F K] (a : Root n) (p : Reg n F) (x : MatG n K) (s : K)
    (D : ℕ) (hd : (rootSeries a p).natDegree ≤ D) :
    test p (tr a s * x) = test p x +
      ∑ m ∈ Finset.range (D+1), s^(m+1) * test ((rootSeries a p).coeff (m+1)) x := by
  rw [← rootSeries_test,Polynomial.eval_map,Polynomial.eval₂_eq_sum_range'
    _ (show (rootSeries a p).natDegree < D+1+1 by omega),Finset.sum_range_succ',
    rootSeries_zero,pow_zero,mul_one,add_comm]
  apply congrArg (test p x + ·)
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

end PIIntegral100.CQ
end

end CQRepRoot

section CQRep

/-! Coefficients of the root actions and the weight displacement imposed by diagonal
conjugation. This provides the finite stable family for every degree cutoff. -/
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction
open scoped Classical
open MvPolynomial

namespace PIIntegral100.CQ
variable {F K : Type} [Field F] [Field K] {n : ℕ}
variable {H : GroupModel F n} {d : ℕ} {I : Type} [Fintype I]

def ratio (a : Root n) (t : Fin n → Kˣ) : K := (t a.val.1 * (t a.val.2)⁻¹).val

theorem stretch_shift (a : Root n) (t : Fin n → Kˣ) (x : Slot n → K) (s : K) :
    shiftEntry a s (stretch t x) = stretch t (shiftEntry a (ratio a t * s) x) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b
  · by_cases h : j = a.val.2
    · subst j
      simp [shiftEntry,changeEntry,stretch,ratio]
      field_simp
    simp [shiftEntry,changeEntry,stretch,h]
  by_cases h : i = a.val.1
  · subst i
    simp [shiftEntry,changeEntry,stretch,ratio]
    field_simp
  simp [shiftEntry,changeEntry,stretch,h]

theorem rootSeries_weight [Infinite F] (a : Root n) {e : Fin n → ℤ} {p : Reg n F}
    (hp : Weighs e p) (t : Fin n → Fˣ) (x : Slot n → F) (m : ℕ) :
    eval (stretch t x) ((rootSeries a p).coeff m) =
      ((character e t).val * (ratio a t)^m) * eval x ((rootSeries a p).coeff m) := by
  have he : (rootSeries a p).map (aeval (stretch t x)).toRingHom =
      Polynomial.C (character e t).val *
        ((rootSeries a p).map (aeval x).toRingHom).comp
          (Polynomial.C (ratio a t) * Polynomial.X) := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,rootSeries_eval,rootSeries_eval,stretch_shift,hp F]
  have hc := congrArg (fun r : Polynomial F => r.coeff m) he
  rw [Polynomial.coeff_map,Polynomial.coeff_C_mul,Polynomial.comp_C_mul_X_coeff,
    Polynomial.coeff_map] at hc
  refine hc.trans ?_
  change (character e t).val * (eval x ((rootSeries a p).coeff m) * (ratio a t)^m) = _
  ring

variable (B : BasisFamily H d I)

theorem BasisFamily.unique_action [Infinite F] {q : Reg n F} (t : Fin n → Fˣ)
    (b : F) (h : ∀ x, eval (stretch t x) q = b * eval x q)
    (c : I → F) (hc : q = ∑ i, c i • B.p i) (i : I) (hi : c i ≠ 0) :
    (character (B.e i) t).val = b := by
  have he : ∑ j, (c j * (character (B.e j) t).val) • B.p j =
      ∑ j, (c j * b) • B.p j := by
    apply MvPolynomial.funext
    intro x
    have hq := h x
    rw [hc] at hq
    have hx (j : I) : eval (stretch t x) (B.p j) =
        (character (B.e j) t).val * eval x (B.p j) := B.weighs j F t x
    simp only [map_sum,smul_eval,hx,Finset.mul_sum] at hq ⊢
    calc
      _ = ∑ j, c j * ((character (B.e j) t).val * eval x (B.p j)) :=
        Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      _ = _ := hq.trans (Finset.sum_congr rfl fun j _ => by ring)
  exact mul_left_cancel₀ hi ((Fintype.linearIndependent_iffₛ.mp B.indep) _ _ he i)

theorem BasisFamily.displacement [Infinite F] (a : Root n) (j : I) (m : ℕ)
    (c : I → F) (hc : (rootSeries a (B.p j)).coeff (m+1) = ∑ i, c i • B.p i)
    (i : I) (hi : c i ≠ 0) (t : Fin n → ℤ) :
    weight (B.e j) t = weight (B.e i) t + ((m : ℤ) + 1) * (t a.val.2 - t a.val.1) := by
  have he : weight (B.e i) t =
      weight (B.e j) t + (t a.val.1 - t a.val.2) * ((m : ℤ) + 1) := by
    apply zpow_unique (K := F)
    intro z
    let T := fun k => z ^ t k
    have hh := B.unique_action T _ (fun x =>
      rootSeries_weight a (B.weighs j) T x (m+1)) c hc i hi
    apply Units.ext
    rw [zpow_add,zpow_mul,zpow_sub,← Nat.cast_succ,zpow_natCast,Units.val_mul,
      Units.val_pow_eq_pow_val]
    unfold T at hh
    rw [char_pow,char_pow] at hh
    exact hh
  rw [he]
  ring

include B in
theorem BasisFamily.realize [Infinite F] : Nonempty (Rep H d I) := by
  have expansions (a : Root n) (m : ℕ) (j : I) :
      ∃ c : I → F, (rootSeries a (B.p j)).coeff (m+1) = ∑ i, c i • B.p i :=
    B.spans _ (rootSeries_invariant a _ (B.invariant j) _)
      ((rootSeries_degree a _ _).trans (B.bounded j))
  choose c hc using expansions
  obtain ⟨D,hD⟩ := (Set.finite_range (fun b : Root n × I =>
    (rootSeries b.1 (B.p b.2)).natDegree)).bddAbove
  let R : GRSingle.Root.Steps F I (Root n) := ⟨D,c⟩
  refine ⟨⟨B.p,B.invariant,B.bounded,B.spans,B.e,fun K _ _ j t x => (B.weighs j).hom t x,
    R,?_,?_⟩⟩
  · intro t
    exact ⟨fun a => t a.val.2 - t a.val.1,
      fun a m j i hi => B.displacement a j m _ (hc a m j) i hi t⟩
  intro K _ _ a j s x
  have hd : (rootSeries a (B.p j)).natDegree ≤ D := hD (Set.mem_range_self (a,j))
  rw [rootSeries_expansion a _ _ _ D hd]
  apply congrArg (test (B.p j) x + ·)
  apply Finset.sum_congr rfl
  intro m _
  rw [hc]
  apply congrArg (s^(m+1) * ·)
  change aeval (coord x) (∑ i, c a m j i • B.p i) =
    ∑ i, algebraMap F K (c a m j i) * aeval (coord x) (B.p i)
  simp only [map_sum,MvPolynomial.smul_eq_C_mul,map_mul,aeval_C]

theorem exists_rep [Infinite F] (H : GroupModel F n) (d : ℕ) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Rep H d I) := by
  obtain ⟨I,hI,⟨B⟩⟩ := exists_basis H d
  exact ⟨I,hI,B.realize⟩

theorem Rep.map_spans (R : Rep H d I) (K : Type) [Field K] [Algebra F K] (q : Reg n F)
    (hq : Universal H q) (hd : q.totalDegree ≤ d) :
    MvPolynomial.map (algebraMap F K) q ∈ Submodule.span K
      (Set.range (fun i => MvPolynomial.map (algebraMap F K) (R.p i))) := by
  obtain ⟨c,hc⟩ := R.spans q hq hd
  apply (Submodule.mem_span_range_iff_exists_fun K).mpr
  refine ⟨fun i => algebraMap F K (c i),?_⟩
  rw [hc]
  simp only [MvPolynomial.smul_eq_C_mul,map_sum,map_mul,map_C]

theorem Rep.test_spans (R : Rep H d I) (K : Type) [Field K] [Algebra F K] (q : Reg n F)
    (hq : Universal H q) (hd : q.totalDegree ≤ d) :
    ∃ c : I → K, ∀ x : MatG n K, test q x = ∑ i, c i * test (R.p i) x := by
  obtain ⟨c,hc⟩ := R.spans q hq hd
  refine ⟨fun i => algebraMap F K (c i),fun x => ?_⟩
  change aeval (coord x) q = ∑ i, algebraMap F K (c i) * aeval (coord x) (R.p i)
  rw [hc]
  simp only [map_sum,MvPolynomial.smul_eq_C_mul,map_mul,aeval_C]

end PIIntegral100.CQ
end

end CQRep

section CQTangLocal

/-! Two algebraic facts for the proof of tangent surjectivity.

* Any finite list in an extension of a reduced noetherian algebra can be
  projected back, preserving all linear relations, after scaling by one
  fixed nonzero element of the base algebra.
* A smooth quotient has a section on its first infinitesimal neighbourhood.
-/
noncomputable section
namespace PIIntegral100.CQ
open MvPolynomial

/-- Polynomial differences among the specified coordinates generate the vanishing
ideal of the identity fibre, as an ideal of functions on GL. -/
def FiberGenerated {n : ℕ} {I K : Type} [Field K] (H : Subgroup (MatG n K))
    (q : MatG n K → I → K) : Prop :=
  ∀ p : MvPolynomial (Slot n) K, (∀ h : H, eval (coord h.val) p = 0) →
    ∃ (m : ℕ) (Q : Fin m → MvPolynomial (Slot n) K) (P : Fin m → MvPolynomial I K),
      (∀ i, eval (q 1) (P i) = 0) ∧
      ∀ x, eval (coord x) p = ∑ i, eval (coord x) (Q i) * eval (q x) (P i)

end PIIntegral100.CQ
namespace PIIntegral100.CQ.Tangent

section Projection
variable {A M J : Type} [CommRing A] [Nontrivial A] [IsReduced A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Fintype J]

theorem project_finite (v : M) (hv : ∀ a : A, a • v = 0 → a = 0) (u : J → M) :
    ∃ (d : A) (w : J → A), d ≠ 0 ∧
      ∀ (a : A) (b : J → A), a • v = ∑ j, b j • u j → a * d = ∑ j, b j * w j := by
  obtain ⟨p,hp⟩ := Ideal.nonempty_minimalPrimes (R := A) (I := ⊥) bot_ne_top
  have hp' : p ∈ associatedPrimes A A := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    rw [Module.annihilator_eq_bot.mpr (by infer_instance)]
    exact hp
  obtain ⟨hprime,t,ht⟩ := isAssociatedPrime_iff.mp hp'
  have hpt (x : A) : x ∈ p ↔ x * t = 0 := by
    rw [ht,Submodule.mem_colon_singleton,Submodule.mem_bot,smul_eq_mul]
  let F := Localization.AtPrime p
  have : Ring.KrullDimLE 0 F := .of_isLocalization _ hp _
  let : Field F := Ring.KrullDimLE.isField_of_isReduced.toField
  let f := LocalizedModule.mkLinearMap p.primeCompl M
  have hfv : f v ≠ 0 := by
    intro h
    obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl f).mp h
    exact s.prop ((hv s.val hs).symm ▸ p.zero_mem)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F hfv
  let L := (l.restrictScalars A).comp f
  have hL : L v = 1 := hl
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite p.primeCompl
    (fun j => L (u j))
  choose w hw using (show ∀ j, ∃ y : A, algebraMap A F y = d.val • L (u j) from hd)
  refine ⟨d.val * t,fun j => w j * t,mt (hpt _).mpr d.prop,?_⟩
  intro a b h
  have eq : algebraMap A F (a * d.val - ∑ j, b j * w j) = 0 := by
    have he : algebraMap A F a = ∑ j, algebraMap A F (b j) * L (u j) := by
      simpa only [map_smul,map_sum,hL,Algebra.smul_def,mul_one] using congrArg L h
    rw [map_sub,map_mul,map_sum,he,sub_eq_zero,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,hw,Algebra.smul_def]
    ring
  have ha : (a * d.val - ∑ j, b j * w j) ∈ p := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff F p,eq]
    exact (IsLocalRing.maximalIdeal F).zero_mem
  have hh := (hpt _).mp ha
  simpa only [sub_mul,Finset.sum_mul,sub_eq_zero,mul_assoc] using hh

end Projection

section Section

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem first_order_section [Algebra.FormallySmooth K S] (f : R →ₐ[K] S)
    (hf : Function.Surjective f) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (J : Ideal T)
      (α : R →ₐ[K] T) (β : S →ₐ[K] T),
      J ^ 2 = ⊥ ∧ (∀ x, α x - β (f x) ∈ J) ∧
      ∀ x, α x = 0 → x ∈ RingHom.ker f.toRingHom ^ 2 := by
  let I := RingHom.ker f.toRingHom
  let T := R ⧸ I ^ 2
  let J := RingHom.ker f.kerSquareLift.toRingHom
  have hJ : J ^ 2 = ⊥ := by
    rw [show J = I.cotangentIdeal from AlgHom.ker_kerSquareLift f,Ideal.cotangentIdeal_square]
  have hs : Function.Surjective f.kerSquareLift :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ hf
  let β := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K S) f.kerSquareLift hs
    (show IsNilpotent J from ⟨2,hJ⟩)
  refine ⟨T,inferInstance,inferInstance,J,Ideal.Quotient.mkₐ K (I ^ 2),β,hJ,?_,
    fun _ h => Ideal.Quotient.eq_zero_iff_mem.mp h⟩
  intro x
  change f.kerSquareLift (Ideal.Quotient.mk (I ^ 2) x - β (f x)) = 0
  rw [map_sub,AlgHom.kerSquareLift_mk,sub_eq_zero]
  exact (Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K S)
    f.kerSquareLift hs (show IsNilpotent J from ⟨2,hJ⟩) (f x)).symm

end Section
end PIIntegral100.CQ.Tangent
end

end CQTangLocal

section CQTangPair

/-! Elementary base change for polynomial functions on two sets of points.
Finite sums of separated variables suffice, including over square-zero rings. -/
noncomputable section
namespace PIIntegral100.CQ.Tangent

open MvPolynomial
variable {K I X Y T : Type} [Field K] [CommRing T] [Algebra K T] {n : ℕ}

section Ring
variable (c : X → I → K)

abbrev funcs := (aeval (R := K) (fun i x => c x i)).range

abbrev fn : MvPolynomial I K →ₐ[K] funcs c :=
  (aeval (R := K) (fun i x => c x i)).rangeRestrict

theorem at_fn (p : MvPolynomial I K) (x : X) : (fn c p).val x = eval (c x) p :=
  comp_aeval_apply (fun i x => c x i) (Pi.evalAlgHom K (fun _ : X => K) x) p

theorem onto_fn : Function.Surjective (fn c) := AlgHom.rangeRestrict_surjective _

theorem funcs_finite [Finite I] : Algebra.FiniteType K (funcs c) := by
  rw [funcs,aeval_range]
  exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

end Ring

section Pair
variable {A : Subalgebra K (X → K)} {B : Subalgebra K (Y → K)}
variable (α : A →ₐ[K] T) (β : B →ₐ[K] T)

def Pair (f : X → Y → K) (z : T) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → A) (b : J → B),
    (∀ x y, f x y = ∑ i, (a i).val x * (b i).val y) ∧ z = ∑ i, α (a i) * β (b i)

variable {α β}

theorem sum_zero {J : Type} [Fintype J] (a : J → A) (b : J → B)
    (h : ∀ x y, ∑ i, (a i).val x * (b i).val y = 0) :
    ∑ i, α (a i) * β (b i) = 0 := by
  let U := Submodule.span K (Set.range fun i => α (a i))
  have : FiniteDimensional K U := FiniteDimensional.span_of_finite K (Set.finite_range _)
  let e (i : J) : U := ⟨α (a i), Submodule.subset_span ⟨i,rfl⟩⟩
  have hs (y : Y) : ∑ i, (b i).val y • e i = 0 := by
    have ha : ∑ i, (b i).val y • a i = 0 := by
      apply Subtype.ext
      funext x
      let ε := (Pi.evalAlgHom K (fun _ : X => K) x).comp A.val
      change ε _ = ε 0
      rw [map_sum,map_zero]
      simp only [map_smul,smul_eq_mul]
      rw [← h x y]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    apply U.subtype_injective
    simpa only [map_sum,map_smul,map_zero] using! congrArg α ha
  let D := Module.finBasis K U
  have hb (k) : ∑ i, D.coord k (e i) • b i = 0 := by
    apply Subtype.ext
    funext y
    let ε := (Pi.evalAlgHom K (fun _ : Y => K) y).comp B.val
    change ε _ = ε 0
    rw [map_sum,map_zero]
    simp only [map_smul,smul_eq_mul]
    have hy := congrArg (D.coord k) (hs y)
    rw [map_sum,map_zero] at hy
    simp only [map_smul,smul_eq_mul] at hy
    rw [← hy]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hex (i) : α (a i) = ∑ k, D.coord k (e i) • (D k).val := by
    simpa only [map_sum,map_smul,Module.Basis.coord_apply] using!
      congrArg U.subtype (D.sum_repr (e i)).symm
  simp only [hex,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hz := congrArg β (hb k)
  rw [map_sum,map_zero] at hz
  rw [← mul_zero (D k).val,← hz,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_mul_assoc,mul_smul_comm]

variable {f g : X → Y → K} {z w : T}

theorem Pair.add (h : Pair α β f z) (k : Pair α β g w) :
    Pair α β (fun x y => f x y + g x y) (z+w) := by
  obtain ⟨I,fi,a,b,h,rfl⟩ := h
  obtain ⟨J,fj,c,d,k,rfl⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim a c,Sum.elim b d,fun x y => ?_,?_⟩
  · change f x y + g x y = _
    rw [Fintype.sum_sum_type,h,k]
    rfl
  rw [Fintype.sum_sum_type]
  rfl

theorem Pair.mul (h : Pair α β f z) (k : Pair α β g w) :
    Pair α β (fun x y => f x y * g x y) (z*w) := by
  obtain ⟨I,fi,a,b,h,rfl⟩ := h
  obtain ⟨J,fj,c,d,k,rfl⟩ := k
  refine ⟨I × J,inferInstance,fun ij => a ij.1 * c ij.2,fun ij => b ij.1 * d ij.2,
    fun x y => ?_,?_⟩
  · change f x y * g x y = _
    rw [Fintype.sum_prod_type,h,k,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul,map_mul,mul_mul_mul_comm]

theorem Pair.left (a : A) : Pair α β (fun x _ => a.val x) (α a) := by
  refine ⟨Unit,inferInstance,fun _ => a,fun _ => 1,fun x y => ?_,?_⟩ <;> simp

theorem Pair.const (c : K) : Pair α β (fun _ _ => c) (algebraMap K T c) := by
  rw [← α.commutes c]
  exact Pair.left (algebraMap K A c)

theorem Pair.transfer (h : Pair α β f z) (a : A) (ha : ∀ x y, f x y = a.val x) :
    z = α a := by
  have hy := h.add (Pair.left (-a))
  obtain ⟨J,fj,u,v,hf,hz⟩ := hy
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg,← map_neg]
  rw [show z + α (-a) = ∑ i, α (u i) * β (v i) from hz]
  exact sum_zero u v (fun x y => by
    rw [← hf]
    change f x y + -(a.val x) = 0
    rw [ha,add_neg_cancel])

theorem pair_eval {L : Type} (x : X → Y → L → K) (t : L → T)
    (hx : ∀ i, Pair α β (fun a b => x a b i) (t i)) (p : MvPolynomial L K) :
    Pair α β (fun a b => eval (x a b) p) (aeval t p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,aeval_C]
    exact Pair.const c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X,aeval_X]
    exact hp.mul (hx i)
end Pair

def mulPoint {R : Type} [CommRing R] (x y : Slot n → R) (i : Slot n) : R :=
  if i.1 then ∑ k, x (true,i.2.1,k) * y (true,k,i.2.2)
  else ∑ k, x (false,k,i.2.2) * y (false,i.2.1,k)

theorem mul_coord (x y : MatG n K) : coord (x*y) = mulPoint (coord x) (coord y) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp only [coord,mulPoint,Bool.false_eq_true,↓reduceIte,mul_inv_rev,
    Units.val_mul,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem pair_product {A : Subalgebra K (X → K)} {B : Subalgebra K (Y → K)}
    (α : A →ₐ[K] T) (β : B →ₐ[K] T) (x : X → MatG n K) (y : Y → MatG n K)
    (u : Slot n → A) (v : Slot n → B) (hu : ∀ a i, coord (x a) i = (u i).val a)
    (hv : ∀ b i, coord (y b) i = (v i).val b) (p : MvPolynomial (Slot n) K) :
    Pair α β (fun a b => eval (coord (x a * y b)) p)
      (aeval (mulPoint (α ∘ u) (β ∘ v)) p) := by
  apply pair_eval
  rintro ⟨b,i,j⟩
  cases b
  · refine ⟨Fin n,inferInstance,fun k => u (false,k,j),fun k => v (false,i,k),
      fun a b => ?_,rfl⟩
    simp only [mul_coord,mulPoint,Bool.false_eq_true,↓reduceIte,hu,hv]
  refine ⟨Fin n,inferInstance,fun k => u (true,i,k),fun k => v (true,k,j),
    fun a b => ?_,rfl⟩
  simp only [mul_coord,mulPoint,↓reduceIte,hu,hv]

section Subgroup

open ResearchSupport.Defs.Ramanujan.C3Integral100

abbrev OG (n : ℕ) (K : Type) [Field K] := funcs (coord (n := n) (K := K))
abbrev OH (H : Subgroup (MatG n K)) := funcs (fun h : H => coord h.val)

def atPoint (A : Subalgebra K (X → K)) (x : X) : A →ₐ[K] K :=
  (Pi.evalAlgHom K (fun _ : X => K) x).comp A.val

theorem finite_translates (r : OG n K) :
    ∃ (J : Type) (_ : Fintype J) (u v : J → OG n K),
      ∀ a x, r.val (a*x) = ∑ i, (u i).val a * (v i).val x := by
  obtain ⟨p,rfl⟩ := onto_fn _ r
  let e := atPoint (OG n K) 1
  let c (i : Slot n) := fn (coord (K := K)) (MvPolynomial.X i)
  have hc (x : MatG n K) (i : Slot n) : coord x i = (c i).val x := by
    rw [show c i = _ from rfl,at_fn,eval_X]
  obtain ⟨J,hJ,u,v,h,_⟩ := pair_product e e id id c c hc hc p
  exact ⟨J,hJ,u,v,fun a x => (at_fn _ _ _).trans (h a x)⟩

variable (H : Subgroup (MatG n K))

theorem smooth_H [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H) :
    Algebra.FormallySmooth K (OH H) := by
  let u := fun h : H => coord h.val
  have he : RingHom.ker (fn u) = InnerFormsIntegral100.van (H : Set (MatG n K)) := by
    ext p
    rw [InnerFormsIntegral100.mem_van]
    change fn u p = 0 ↔ _
    constructor
    · intro h x hx
      have h' := congrArg (fun r : OH H => r.val ⟨x,hx⟩) h
      rw [at_fn] at h'
      exact h'
    intro h
    apply Subtype.ext
    funext x
    rw [at_fn]
    exact h x.val x.property
  have : Algebra.FormallySmooth K (MvPolynomial (Slot n) K ⧸ RingHom.ker (fn u)) := by
    rw [he]
    exact (InnerFormsIntegral100.smooth_geom H hi hc).1
  exact Algebra.FormallySmooth.of_equiv (Ideal.quotientKerAlgEquivOfSurjective (onto_fn u))

def restrict_coset (g : MatG n K) : OG n K →ₐ[K] OH H where
  toFun r := ⟨fun h => r.val (g*h.val),by
    obtain ⟨p,rfl⟩ := onto_fn _ r
    refine ⟨InnerFormsIntegral100.changeVars g 1 p,funext fun h => ?_⟩
    change (fn (fun y : H => coord y.val) (InnerFormsIntegral100.changeVars g 1 p)).val h = _
    rw [at_fn,at_fn]
    simpa only [mul_one] using! InnerFormsIntegral100.change_ev g 1 h.val p⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem restrict_onto (g : MatG n K) : Function.Surjective (restrict_coset H g) := by
  intro r
  obtain ⟨p,rfl⟩ := onto_fn _ r
  refine ⟨fn coord (InnerFormsIntegral100.changeVars g⁻¹ 1 p),Subtype.ext (funext fun h => ?_)⟩
  change (fn coord (InnerFormsIntegral100.changeVars g⁻¹ 1 p)).val (g*h.val) = _
  rw [at_fn,at_fn]
  simpa only [mul_one,inv_mul_cancel_left] using! InnerFormsIntegral100.change_ev g⁻¹ 1 (g*h.val) p

end Subgroup

end PIIntegral100.CQ.Tangent
end

end CQTangPair

section CQTangDiff

/-! Polynomial first-order expansions in matrix coordinates, with no factorials. -/
noncomputable section
namespace PIIntegral100.CQ.Tangent
open MvPolynomial
variable {K T I E : Type} [Field K] [CommRing T] [Algebra K T] {n : ℕ}

section Derivative
open GRSingle.Root

def der (x v : I → K) : MvPolynomial I K →+ K where
  toFun p := (restrict p (line x v)).coeff 1
  map_zero' := by simp [restrict]
  map_add' p q := by simp [restrict,MvPolynomial.eval₂_add]

theorem der_C (x v : I → K) (c : K) : der x v (C c) = 0 := by
  simp [der,restrict]

theorem der_X (x v : I → K) (i : I) : der x v (X i) = v i := by
  simp [der,restrict,line]

theorem der_mul (x v : I → K) (p q : MvPolynomial I K) :
    der x v (p*q) = eval x p * der x v q + der x v p * eval x q := by
  have he : restrict (p*q) (line x v) = restrict p (line x v) * restrict q (line x v) :=
    MvPolynomial.eval₂_mul ..
  have h0 : (fun i => (line x v i).coeff 0) = x := funext fun i => by simp [line]
  change (restrict (p*q) (line x v)).coeff 1 = _
  rw [he,sparse _ _ one_pos (by intros; omega),c_zero,c_zero,h0]
  rfl

end Derivative

theorem expand_first [Fintype E] (x : I → K) (v : E → I → K) (t : E → T)
    (z : I → T) (ht : ∀ a b, t a * t b = 0)
    (hz : ∀ i, z i = algebraMap K T (x i) + ∑ a, t a * algebraMap K T (v a i))
    (p : MvPolynomial I K) :
    aeval z p = algebraMap K T (eval x p) + ∑ a, t a * algebraMap K T (der x (v a) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [der_C]
  | add p q hp hq =>
    simp only [map_add,hp,hq,mul_add,Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    have hnil : (∑ a, t a * algebraMap K T (der x (v a) p)) *
        (∑ b, t b * algebraMap K T (v b i)) = 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro a _
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b _ => by rw [mul_mul_mul_comm,ht,zero_mul]
    rw [map_mul,hp,aeval_X,hz,map_mul,eval_X,map_mul,add_mul,mul_add,mul_add,hnil,add_zero]
    simp only [der_mul,der_X,eval_X,map_add,map_mul,mul_add,Finset.sum_add_distrib]
    rw [add_assoc,add_right_inj,Finset.mul_sum,Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

section Matrix
abbrev Mat (n : ℕ) (T : Type) := Matrix (Fin n) (Fin n) T

def part (z : Slot n → T) (b : Bool) : Mat n T := Matrix.of fun i j => z (b,i,j)

theorem matrix_first (g : MatG n K) (z : Slot n → T) (J : Ideal T) (hJ : J ^ 2 = ⊥)
    (h : part z true * part z false = 1)
    (hz : ∀ i j, z (true,i,j) - algebraMap K T (g.val i j) ∈ J) :
    ∃ t : Fin n × Fin n → T, (∀ a b, t a * t b = 0) ∧
      ∀ i, z i = algebraMap K T (coord g i) + ∑ a, t a * algebraMap K T (dcoord g a i) := by
  let G := g.val.map (algebraMap K T)
  let L := (g⁻¹).val.map (algebraMap K T)
  have hGL : G * L = 1 := by
    rw [show G * L = (g.val * (g⁻¹).val).map (algebraMap K T) from Matrix.map_mul.symm]
    rw [show g.val * (g⁻¹).val = 1 from g.val_inv,Matrix.map_one]
    · exact map_zero _
    · exact map_one _
  have hLG : L * G = 1 := by
    rw [show L * G = ((g⁻¹).val * g.val).map (algebraMap K T) from Matrix.map_mul.symm]
    rw [show (g⁻¹).val * g.val = 1 from g.inv_val,Matrix.map_one]
    · exact map_zero _
    · exact map_one _
  let D := (part z true - G) * L
  have hD (i j) : D i j ∈ J := by
    rw [show D = (part z true - G) * L from rfl,Matrix.mul_apply]
    exact J.sum_mem fun k _ => J.mul_mem_right _ (hz i k)
  have hnil (i j k l) : D i j * D k l = 0 := by
    rw [← Ideal.mem_bot,← hJ,pow_two]
    exact Ideal.mul_mem_mul (hD i j) (hD k l)
  have hD2 : D * D = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => hnil i k k j
  have hx : part z true = (1 + D) * G := by
    rw [add_mul,one_mul,show D = (part z true - G) * L from rfl,mul_assoc,hLG,mul_one]
    abel
  have hy : part z false = L * (1 - D) := by
    have e : (L * (1-D)) * part z true = 1 := by
      rw [hx,← mul_assoc,mul_assoc L,sub_mul,one_mul,mul_add,mul_one,hD2,add_zero]
      rw [add_sub_cancel_right,mul_one,hLG]
    calc
      _ = (L * (1-D)) * part z true * part z false := by rw [e,one_mul]
      _ = _ := by rw [mul_assoc,h,mul_one]
  refine ⟨fun a => D a.1 a.2,fun _ _ => hnil _ _ _ _,?_⟩
  rintro ⟨b,i,j⟩
  cases b
  · change part z false i j = _
    rw [hy,mul_sub,mul_one,Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [coord,dcoord,Bool.false_eq_true,↓reduceIte,apply_ite (algebraMap K T),
      map_neg,map_zero,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
      mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
    exact congrArg (_ + ·) (congrArg Neg.neg (Finset.sum_congr rfl fun k _ => mul_comm _ _))
  change part z true i j = _
  rw [hx,add_mul,one_mul,Matrix.add_apply,Matrix.mul_apply,Fintype.sum_prod_type_right]
  simp only [coord,dcoord,↓reduceIte,apply_ite (algebraMap K T),map_zero,mul_ite,
    mul_zero,Finset.sum_ite_eq,Finset.mem_univ]
  rfl

theorem matrix_taylor (g : MatG n K) (z : Slot n → T) (J : Ideal T) (hJ : J ^ 2 = ⊥)
    (h : part z true * part z false = 1)
    (hz : ∀ i j, z (true,i,j) - algebraMap K T (g.val i j) ∈ J) :
    ∃ t : Fin n × Fin n → T, ∀ p : MvPolynomial (Slot n) K,
      aeval z p = algebraMap K T (eval (coord g) p) +
        ∑ a, t a * algebraMap K T (dtest p g a) := by
  obtain ⟨t,ht,hz'⟩ := matrix_first g z J hJ h hz
  exact ⟨t,expand_first (coord g) (dcoord g) t z ht hz'⟩
end Matrix

end PIIntegral100.CQ.Tangent
end

end CQTangDiff

section CQTang

/-! Tangent lifting for a finite-dimensional homogeneous quotient of GL.

The identity fibre is generated scheme-theoretically by the given coordinates.
We compare a matrix to the lift of its restriction to the fibre, modulo the
square of the fibre ideal. The resulting first-order matrix gives the tangent
directions. To descend an identity modulo squares, keep a finite list of all
coefficients needed for the family of left translates, and project that list
linearly over the coordinate algebra of the image.
-/
noncomputable section
namespace PIIntegral100.CQ.Tangent
open MvPolynomial
open ResearchSupport.Defs.Ramanujan.C3Integral100
variable {K I : Type} [Field K] {n : ℕ} {H : Subgroup (MatG n K)}
variable {q : MatG n K → I → K}

def Stable (q : MatG n K → I → K) : Prop :=
  ∀ a : MatG n K, ∀ P : MvPolynomial I K,
    ∃ Q : MvPolynomial I K, ∀ x, eval (q (a*x)) P = eval (q x) Q

theorem stable_of_linear [Fintype I]
    (h : ∀ a : MatG n K, ∀ j, ∃ c : I → K, ∀ x, q (a*x) j = ∑ i, c i * q x i) :
    Stable q := by
  intro a P
  choose c hc using h a
  let v := fun j => ∑ i, C (c j i) * X i
  refine ⟨aeval v P,fun x => ?_⟩
  have he : q (a*x) = fun j => aeval (q x) (v j) := by
    funext j
    rw [hc]
    simp only [v,aeval_eq_eval,map_sum,map_mul,eval_C,eval_X]
  rw [he]
  exact (comp_aeval_apply v (aeval (q x)) P).symm

theorem shift_eval (a x : MatG n K) (p : MvPolynomial (Slot n) K) :
    eval (coord x) (InnerFormsIntegral100.changeVars a 1 p) = eval (coord (a*x)) p := by
  simpa only [mul_one] using! InnerFormsIntegral100.change_ev a 1 x p

section Spread

/-- Uniform expansions under all left translates, with a specified condition
on the factors coming from the image. -/
def Spread (q : MatG n K → I → K) (Z : MvPolynomial I K → Prop)
    (r : MatG n K → K) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (u v : J → MatG n K → K) (P : J → MvPolynomial I K),
    (∀ i, Z (P i)) ∧
    ∀ a x, r (a*x) = ∑ i, u i a * v i x * eval (q (a*x)) (P i)

variable {Z W U : MvPolynomial I K → Prop} {r s : MatG n K → K}

theorem Spread.add (h : Spread q Z r) (k : Spread q Z s) : Spread q Z (r+s) := by
  obtain ⟨A,fa,u,v,P,hP,hr⟩ := h
  obtain ⟨B,fb,w,z,Q,hQ,hs⟩ := k
  refine ⟨A ⊕ B,inferInstance,Sum.elim u w,Sum.elim v z,Sum.elim P Q,?_,?_⟩
  · rintro (i|j)
    · exact hP i
    exact hQ j
  intro a x
  rw [Pi.add_apply,hr,hs,Fintype.sum_sum_type]
  rfl

theorem Spread.mul (h : Spread q Z r) (k : Spread q W s)
    (hm : ∀ P Q, Z P → W Q → U (P*Q)) : Spread q U (r*s) := by
  obtain ⟨A,fa,u,v,P,hP,hr⟩ := h
  obtain ⟨B,fb,w,z,Q,hQ,hs⟩ := k
  refine ⟨A × B,inferInstance,fun i a => u i.1 a * w i.2 a,
    fun i x => v i.1 x * z i.2 x,fun i => P i.1 * Q i.2,
    fun i => hm _ _ (hP i.1) (hQ i.2),?_⟩
  intro a x
  rw [Pi.mul_apply,hr,hs,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul]
  ring

theorem Spread.sum {J : Type} (t : Finset J) (b : J → MatG n K → K)
    (hb : ∀ i, Spread q Z (b i)) : Spread q Z (∑ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,Empty.elim,fun i => i.elim,?_⟩
    simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact (hb j).add ih

theorem Spread.single (f : OG n K) {p : MvPolynomial I K} (hp : Z p) :
    Spread q Z (fun x => f.val x * eval (q x) p) := by
  obtain ⟨J,fj,u,v,h⟩ := finite_translates f
  refine ⟨J,fj,fun j => (u j).val,fun j => (v j).val,fun _ => p,fun _ => hp,?_⟩
  intro a x
  simp only [h,Finset.sum_mul]

theorem spread_of_vanish (hgen : FiberGenerated H q) (st : Stable q) (g : MatG n K)
    (r : OG n K) (hr : r ∈ RingHom.ker (restrict_coset H g).toRingHom) :
    Spread q (fun p => eval (q g) p = 0) r.val := by
  obtain ⟨p,rfl⟩ := onto_fn _ r
  have hp (h : H) : eval (coord h.val) (InnerFormsIntegral100.changeVars g 1 p) = 0 := by
    rw [shift_eval,← at_fn]
    exact congrArg (fun f : OH H => f.val h)
      (show restrict_coset H g (fn coord p) = 0 from hr)
  obtain ⟨m,Q,P,hP,he⟩ := hgen _ hp
  choose T hT using fun j => st g⁻¹ (P j)
  let f (j : Fin m) := fn coord (InnerFormsIntegral100.changeVars g⁻¹ 1 (Q j))
  have ht (j : Fin m) : eval (q g) (T j) = 0 := by
    rw [← hT,inv_mul_cancel,hP]
  have e : (fn coord p).val = ∑ j, fun x => (f j).val x * eval (q x) (T j) := by
    funext x
    have hh := he (g⁻¹*x)
    rw [shift_eval,mul_inv_cancel_left] at hh
    simp only [Finset.sum_apply,f,at_fn,shift_eval,← hT]
    exact hh
  rw [e]
  exact Spread.sum _ _ fun j => Spread.single (f j) (ht j)

theorem spread_of_square (hgen : FiberGenerated H q) (st : Stable q) (g : MatG n K)
    (v : I → K) (r : OG n K) (hr : r ∈ RingHom.ker (restrict_coset H g).toRingHom ^ 2) :
    Spread q (fun p => eval (q g) p = 0 ∧ der (q g) v p = 0) r.val := by
  rw [pow_two] at hr
  refine Submodule.mul_induction_on hr ?_ ?_
  · intro x hx y hy
    refine (spread_of_vanish hgen st g x hx).mul (spread_of_vanish hgen st g y hy) ?_
    intro P Q hP hQ
    simp only [map_mul,hP,hQ,der_mul,zero_mul,mul_zero,add_zero,and_self]
  exact fun _ _ hx hy => hx.add hy

end Spread

section Descent
variable [Fintype I]

theorem descent (st : Stable q) (g : MatG n K) (v : I → K)
    (ht : GRSingle.Root.Tangent (Set.range q) (q g) v) (F : MvPolynomial I K)
    (hF : eval (q g) F = 0)
    (h : Spread q (fun p => eval (q g) p = 0 ∧ der (q g) v p = 0) (fun x => eval (q x) F)) :
    der (q g) v F = 0 := by
  obtain ⟨J,fJ,u,b,P,hP,he⟩ := h
  have : Algebra.FiniteType K (funcs q) := funcs_finite q
  have : IsNoetherianRing (funcs q) := Algebra.FiniteType.isNoetherianRing K _
  have : IsReduced (funcs q) := isReduced_of_injective (funcs q).val Subtype.val_injective
  have hone (a : funcs q) (ha : a • (1 : MatG n K → K) = 0) : a = 0 := by
    apply Subtype.ext
    change a.val * 1 = 0 at ha
    rwa [mul_one] at ha
  obtain ⟨d,w,hd,hw⟩ := project_finite (A := funcs q) (1 : MatG n K → K) hone b
  obtain ⟨y,hy⟩ : ∃ y, d.val y ≠ 0 := by
    by_contra! h0
    exact hd (Subtype.ext (funext h0))
  let a := g*y⁻¹
  obtain ⟨F',hF'⟩ := st a F
  choose P' hP' using fun i => st a (P i)
  let U (i : J) := fn q (C (u i a) * P' i)
  have he' : fn q F' • (1 : MatG n K → K) = ∑ j, U j • b j := by
    funext x
    rw [Finset.sum_apply]
    change (fn q F').val x * 1 = ∑ j, (U j).val x * b j x
    rw [at_fn,← hF',mul_one]
    refine (he a x).trans (Finset.sum_congr rfl fun j _ => ?_)
    unfold U
    rw [at_fn,map_mul,eval_C,← hP']
    ring
  have eh := hw (fn q F') U he'
  have pol (r : funcs q) : ∃ R : MvPolynomial I K, ∀ x, r.val (a⁻¹*x) = eval (q x) R := by
    obtain ⟨p,rfl⟩ := onto_fn _ r
    obtain ⟨R,hR⟩ := st a⁻¹ p
    exact ⟨R,fun x => (at_fn _ _ _).trans (hR x)⟩
  obtain ⟨D,hD⟩ := pol d
  choose W hW using fun j => pol (w j)
  let R (j : J) := P j * (C (u j a) * W j)
  have hp (z : I → K) (hz : z ∈ Set.range q) : eval z (F*D - ∑ j, R j) = 0 := by
    obtain ⟨x,rfl⟩ := hz
    let e := atPoint (funcs q) (a⁻¹*x)
    have hh := congrArg e eh
    rw [map_mul,map_sum] at hh
    rw [map_sub,map_mul,map_sum,sub_eq_zero]
    have hf : e (fn q F') = eval (q x) F := by
      change (fn q F').val (a⁻¹*x) = _
      rw [at_fn,← hF',mul_inv_cancel_left]
    rw [← hf,← hD]
    change e (fn q F') * e d = _
    rw [hh]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    change (fn q (C (u j a) * P' j)).val (a⁻¹*x) * (w j).val (a⁻¹*x) = _
    rw [at_fn,hW,map_mul,eval_C,← hP',mul_inv_cancel_left]
    simp only [R,map_mul,eval_C]
    ring
  have hh : der (q g) v (F*D - ∑ j, R j) = 0 := (ht _ hp).2
  have hz (j : J) : der (q g) v (R j) = 0 := by
    rw [show R j = P j * _ from rfl,der_mul,(hP j).1,(hP j).2,zero_mul,zero_mul,add_zero]
  simp only [map_sub,map_sum,hz,Finset.sum_const_zero,sub_zero,der_mul,hF,zero_mul,zero_add] at hh
  refine (mul_eq_zero.mp hh).resolve_right ?_
  rw [← hD,show a⁻¹*g = y by unfold a; group]
  exact hy

end Descent

section Square

variable {T : Type} [CommRing T] [Algebra K T]

def gu (i : Slot n) : OG n K := fn coord (X i)
def hv (H : Subgroup (MatG n K)) (i : Slot n) : OH H :=
  fn (fun h : H => coord h.val) (X (!i.1,i.2))

theorem gu_apply (x : MatG n K) (i : Slot n) : coord x i = (gu i).val x := by
  rw [gu,at_fn,eval_X]

theorem hv_apply (h : H) (i : Slot n) : coord h.val⁻¹ i = (hv H i).val h := by
  rw [hv,at_fn,eval_X]
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [coord]

variable (α : OG n K →ₐ[K] T) (β : OH H →ₐ[K] T)

def genericPoint : Slot n → T := mulPoint (α ∘ gu) (β ∘ hv H)

theorem generic_eval (p : MvPolynomial (Slot n) K) (r : OG n K)
    (hr : ∀ x : MatG n K, ∀ h : H, eval (coord (x*h.val⁻¹)) p = r.val x) :
    aeval (genericPoint α β) p = α r :=
  (pair_product α β id (fun h : H => h.val⁻¹) gu (hv H) gu_apply hv_apply p).transfer r hr

theorem generic_inverse :
    part (genericPoint α β) true * part (genericPoint α β) false = 1 := by
  ext i j
  let p : MvPolynomial (Slot n) K := ∑ k : Fin n, X (true,i,k) * X (false,k,j)
  let c := (1 : Mat n K) i j
  have hh (x : MatG n K) (h : H) :
      eval (coord (x*h.val⁻¹)) p = (algebraMap K (OG n K) c).val x := by
    simp only [p,map_sum,map_mul,eval_X]
    exact congrArg (fun M : Mat n K => M i j) (x*h.val⁻¹).val_inv
  have he := generic_eval α β p _ hh
  rw [α.commutes] at he
  simp only [p,map_sum,map_mul,aeval_X,c,Matrix.one_apply,apply_ite (algebraMap K T),
    map_zero,map_one] at he
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact he

theorem coord_identity (g : MatG n K) (i j : Fin n) :
    ∑ k, restrict_coset H g (gu (true,i,k)) * hv H (true,k,j) =
      algebraMap K (OH H) (g.val i j) := by
  apply Subtype.ext
  funext h
  let e := atPoint (OH H) h
  change e (∑ k, restrict_coset H g (gu (true,i,k)) * hv H (true,k,j)) =
    e (algebraMap K (OH H) (g.val i j))
  rw [map_sum,e.commutes]
  simp only [map_mul]
  have h' : ((g*h.val)*h.val⁻¹).val i j = g.val i j := by rw [mul_inv_cancel_right]
  rw [Units.val_mul,Matrix.mul_apply] at h'
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h'
  change (gu (true,i,k)).val (g*h.val) * (hv H (true,k,j)).val h = _
  rw [← gu_apply,← hv_apply]
  rfl

theorem generic_at (g : MatG n K) (J : Ideal T)
    (hab : ∀ x, α x - β (restrict_coset H g x) ∈ J) (i j : Fin n) :
    genericPoint α β (true,i,j) - algebraMap K T (g.val i j) ∈ J := by
  have he := congrArg β (coord_identity (H := H) g i j)
  rw [map_sum,β.commutes] at he
  change (∑ k, α (gu (true,i,k)) * β (hv H (true,k,j))) - _ ∈ J
  rw [← he,← Finset.sum_sub_distrib]
  refine J.sum_mem fun k _ => ?_
  rw [map_mul,← sub_mul]
  exact J.mul_mem_right _ (hab _)

theorem square [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (g : MatG n K) (p : MvPolynomial (Slot n) K)
    (hinv : ∀ x : MatG n K, ∀ h : H, eval (coord (x*h.val)) p = eval (coord x) p)
    (h0 : eval (coord g) p = 0) (hd : ∀ a, dtest p g a = 0) :
    fn coord p ∈ RingHom.ker (restrict_coset H g).toRingHom ^ 2 := by
  have := smooth_H H hi hc
  obtain ⟨T,hT,hK,J,α,β,hJ,hab,ha⟩ :=
    first_order_section (restrict_coset H g) (restrict_onto H g)
  have hp := generic_eval α β p (fn coord p) (fun x h =>
    (hinv x h⁻¹).trans (at_fn _ _ x).symm)
  obtain ⟨t,ht⟩ := matrix_taylor g (genericPoint α β) J hJ (generic_inverse α β)
    (generic_at α β g J hab)
  apply ha
  rw [← hp,ht]
  simp only [h0,hd,map_zero,mul_zero,Finset.sum_const_zero,add_zero]

end Square

section Tangent
variable [Fintype I]

def centered {L : Type} (c z : I → K) (r : I → MvPolynomial L K) : MvPolynomial L K :=
  ∑ i, C (c i) * (r i - C (z i))

theorem centered_eval {L : Type} (c z : I → K) (r : I → MvPolynomial L K) (x : L → K) :
    eval x (centered c z r) = ∑ i, c i * (eval x (r i) - z i) := by
  simp only [centered,map_sum,map_mul,eval_C,map_sub]

theorem centered_der {L : Type} (c z : I → K) (r : I → MvPolynomial L K) (x w : L → K) :
    der x w (centered c z r) = ∑ i, c i * der x w (r i) := by
  simp only [centered,map_sum,der_mul,eval_C,map_sub,der_C,zero_mul,add_zero,sub_zero]

theorem annihilator [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (P : I → MvPolynomial (Slot n) K) (he : ∀ x i, eval (coord x) (P i) = q x i)
    (hinv : ∀ x : MatG n K, ∀ h : H, q (x*h.val) = q x)
    (hgen : FiberGenerated H q) (st : Stable q) (g : MatG n K) (v : I → K)
    (ht : GRSingle.Root.Tangent (Set.range q) (q g) v)
    (c : I → K) (hd : ∀ a, ∑ i, c i * dtest (P i) g a = 0) :
    ∑ i, c i * v i = 0 := by
  let F := centered c (q g) X
  let p := centered c (q g) P
  have h0 : eval (q g) F = 0 := by
    simp only [F,centered_eval,eval_X,sub_self,mul_zero,Finset.sum_const_zero]
  have hf (x) : eval (coord x) p = eval (q x) F := by
    simp only [p,F,centered_eval,eval_X,he]
  have hsq := square hi hc g p (fun x h => by rw [hf,hf,hinv]) ((hf g).trans h0)
    (fun a => by
      change der (coord g) (dcoord g a) (centered c (q g) P) = 0
      rw [centered_der]
      exact hd a)
  have h := spread_of_square hgen st g v _ hsq
  rw [show (fn coord p).val = fun x => eval (q x) F from
    funext fun x => (at_fn _ _ _).trans (hf x)] at h
  have hh := descent st g v ht F h0 h
  simpa only [F,centered_der,der_X] using hh

/-- Tangent vectors to the image at an actual point are obtained by moving
the matrix, in arbitrary characteristic. -/
theorem surjective [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (P : I → MvPolynomial (Slot n) K) (he : ∀ x i, eval (coord x) (P i) = q x i)
    (hinv : ∀ x : MatG n K, ∀ h : H, q (x*h.val) = q x)
    (hgen : FiberGenerated H q) (st : Stable q) (g : MatG n K) (v : I → K)
    (ht : GRSingle.Root.Tangent (Set.range q) (q g) v) :
    ∃ c : Fin n × Fin n → K, ∀ i, v i = ∑ a, c a * dtest (P i) g a := by
  let D (a : Fin n × Fin n) (i : I) := dtest (P i) g a
  let W := Submodule.span K (Set.range D)
  have hw : v ∈ W := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W v).mp ?_
    intro f h
    let c (i : I) := f (Pi.basisFun K I i)
    have hlin (x : I → K) : f x = ∑ i, c i * x i := by
      have h' := congrArg f ((Pi.basisFun K I).sum_repr x).symm
      rw [map_sum] at h'
      rw [h']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,smul_eq_mul,Pi.basisFun_repr,mul_comm]
    rw [hlin]
    apply annihilator hi hc P he hinv hgen st g v ht
    intro a
    rw [← show f (D a) = ∑ i, c i * dtest (P i) g a from hlin (D a)]
    exact (W.mem_dualAnnihilator f).mp h _ (Submodule.subset_span ⟨a,rfl⟩)
  obtain ⟨c,heq⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
  refine ⟨c,fun i => ?_⟩
  have h := congrFun heq.symm i
  rw [Finset.sum_apply] at h
  exact h

end Tangent

end PIIntegral100.CQ.Tangent

namespace PIIntegral100.CQ
open ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction
open GRSingle.Root.Descent
open MvPolynomial

variable {F : Type} [Field F] {n d : ℕ} {I : Type} [Fintype I]
    {H : GroupModel F n} (R : Rep H d I)

theorem Rep.smooth (hi : ZIrreducible H.geom) (hc : ZClosed H.geom)
    (sep : ∀ x y : MatG n (AlgebraicClosure F), (∀ i, test (R.p i) x = test (R.p i) y) → x⁻¹*y ∈ H.geom)
    (hgen : FiberGenerated H.geom (fun g i => test (R.p i) g))
    (hclosed : ∀ z : I → (AlgebraicClosure F), (∀ p : MvPolynomial I (AlgebraicClosure F),
      (∀ g : MatG n (AlgebraicClosure F), eval (fun i => test (R.p i) g) p = 0) → eval z p = 0) →
      ∃ g : MatG n (AlgebraicClosure F), (fun i => test (R.p i) g) = z) :
    R.steps.Smooth (Locus (R.tests sep)) := by
  let q (g : MatG n (AlgebraicClosure F)) (i : I) := test (R.p i) g
  let P (i : I) := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (R.p i)
  have he (g : MatG n (AlgebraicClosure F)) (i : I) : eval (coord g) (P i) = q g i := by
    unfold P
    rw [← MvPolynomial.eval₂_eq_eval_map]
    rfl
  have hinv (x : MatG n (AlgebraicClosure F)) (h : H.geom) : q (x*h.val) = q x :=
    funext fun i => R.invariant i (AlgebraicClosure F) x h.val h.property
  have st : Tangent.Stable q := Tangent.stable_of_linear R.stable
  have hl : Locus (R.tests sep) = extPoint (AlgebraicClosure F) ⁻¹' Set.range q := by
    ext x
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨g,funext fun j => (hg j).symm⟩
    rintro ⟨g,hg⟩
    exact ⟨g,fun j => (congrFun hg j).symm⟩
  rw [hl]
  apply GRSingle.Root.Descent.smooth
  intro z v ht
  obtain ⟨g,rfl⟩ := hclosed z (fun p hp => (ht p (fun _ ⟨x,hx⟩ => hx ▸ hp x)).1)
  obtain ⟨c,hc⟩ := Tangent.surjective hi hc P he hinv hgen st g v ht
  refine ⟨fun a => c a.val,fun j hj => ?_⟩
  let b (a : Fin n × Fin n) := c a * dtest (P j) g a
  have hdiag : ∑ a : {a : Fin n × Fin n // ¬ a.1 ≠ a.2}, b a.val = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    obtain ⟨⟨i,k⟩,h⟩ := a
    have h' : i = k := not_not.mp h
    subst k
    change c (i,i) * dtest (P j) g (i,i) = 0
    exact (congrArg (c (i,i) * ·) (R.dtest_diag g i j hj)).trans (mul_zero _)
  rw [hc]
  change ∑ a, b a = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => a.1 ≠ a.2) b,hdiag,add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (c a.val * ·) (R.dtest_tr g a j)

end PIIntegral100.CQ
end

end CQTang

section CQBaseSpan

/-! When all ground-field contractions of a polynomial belong to a given coordinate
space, the original polynomial belongs to its scalar extension. The degree bound is
preserved, even if the extension is infinite or inseparable. -/
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure
open scoped Classical
open MvPolynomial

namespace PIIntegral100.CQ
variable {F K : Type} [Field F] [Field K] {n : ℕ} {I : Type} [Fintype I]
variable {H : GroupModel F n} {d : ℕ}

section Reconstruction

variable [Algebra F K]

theorem reconstruct {J : Type} (p : MvPolynomial J K)
    (V : Submodule K (MvPolynomial J K))
    (h : ∀ L : K →ₗ[F] F, ∃ q : MvPolynomial J F,
      (∀ m, q.coeff m = L (p.coeff m)) ∧ MvPolynomial.map (algebraMap F K) q ∈ V) :
    p ∈ V := by
  choose q hq hv using h
  let B := Module.Basis.ofVectorSpace F K
  let s := p.support.biUnion fun m => (B.repr (p.coeff m)).support
  have hs (m : J →₀ ℕ) : (B.repr (p.coeff m)).support ⊆ s := by
    by_cases hm : m ∈ p.support
    · exact fun _ hi => Finset.mem_biUnion.mpr ⟨m,hm,hi⟩
    have hz : p.coeff m = 0 := not_ne_iff.mp (fun h0 => hm (mem_support_iff.mpr h0))
    simp [hz]
  have he : p = ∑ i ∈ s, B i • MvPolynomial.map (algebraMap F K) (q (B.coord i)) := by
    apply MvPolynomial.ext
    intro m
    have hb := B.linearCombination_repr (p.coeff m)
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at hb
    simp only [coeff_sum,coeff_smul,coeff_map,hq,B.coord_apply,smul_eq_mul]
    refine hb.symm.trans ?_
    rw [Finset.sum_subset (hs m) (fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi,zero_smul])]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def,mul_comm]
  rw [he]
  exact Submodule.sum_mem V fun i _ => V.smul_mem _ (hv _)

theorem Rep.spans_contractions (R : Rep H d I) (p : Reg n K) (hd : p.totalDegree ≤ d)
    (h : ∀ L : K →ₗ[F] F, ∃ q : Reg n F, (∀ m, q.coeff m = L (p.coeff m)) ∧ Universal H q) :
    p ∈ Submodule.span K (Set.range fun i => MvPolynomial.map (algebraMap F K) (R.p i)) := by
  apply reconstruct (F := F)
  intro L
  obtain ⟨q,hq,hi⟩ := h L
  refine ⟨q,hq,R.map_spans K q hi (le_trans ?_ hd)⟩
  have hh : q.support ⊆ p.support := by
    intro m hm
    rw [mem_support_iff,hq] at hm
    exact mem_support_iff.mpr fun h0 => hm (by rw [h0,map_zero])
  exact Finset.sup_mono hh

theorem Rep.polynomial_of_span (R : Rep H d I) (p : Reg n K)
    (hp : p ∈ Submodule.span K
      (Set.range fun i => MvPolynomial.map (algebraMap F K) (R.p i))) :
    ∃ P : MvPolynomial I K, ∀ g : MatG n K,
      eval (coord g) p = eval (fun i => test (R.p i) g) P := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hp
  refine ⟨∑ i, C (c i) * X i,fun g => ?_⟩
  rw [← hc]
  simp only [map_sum,smul_eval,map_mul,eval_C,eval_X]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (c i * ·) (eval₂_eq_eval_map (algebraMap F K) (coord g) (R.p i)).symm

end Reconstruction
end PIIntegral100.CQ
end

end CQBaseSpan

section CQContractCore

/-!
# Descent by coefficientwise contraction

A linear form on the coefficient field need not respect multiplication.
It does commute with substitution over the ground field, and sends
the extension of any ideal of ground-field polynomials back into it.
This suffices for right invariance at every left ground-field point
and every right point over an arbitrary field extension.
-/

noncomputable section
namespace PIIntegral100.CQ
open MvPolynomial
open ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure
open scoped Classical

variable {F K : Type} [Field F] [Field K] {n : ℕ}

def contract (L : (AlgebraicClosure F) →ₗ[F] F) (p : Reg n (AlgebraicClosure F)) : Reg n F :=
  ∑ m ∈ p.support, monomial m (L (p.coeff m))

theorem coeff_contract (L : (AlgebraicClosure F) →ₗ[F] F) (p : Reg n (AlgebraicClosure F)) (m : Slot n →₀ ℕ) :
    (contract L p).coeff m = L (p.coeff m) := by
  simp only [contract, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split
  · rfl
  next h => rw [notMem_support_iff.mp h, map_zero]

namespace Contraction

theorem zero (L : AlgebraicClosure F →ₗ[F] F) : contract L (0 : Reg n (AlgebraicClosure F)) = 0 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_contract]
  exact map_zero L

theorem add (L : AlgebraicClosure F →ₗ[F] F) (p q : Reg n (AlgebraicClosure F)) : contract L (p + q) = contract L p + contract L q := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_contract]
  change L (p.coeff m + q.coeff m) = (contract L p).coeff m + (contract L q).coeff m
  rw [map_add, coeff_contract, coeff_contract]

theorem sub (L : AlgebraicClosure F →ₗ[F] F) (p q : Reg n (AlgebraicClosure F)) : contract L (p - q) = contract L p - contract L q := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_contract, coeff_sub, map_sub]

theorem constant (L : AlgebraicClosure F →ₗ[F] F) (a : (AlgebraicClosure F)) : contract L (C a : Reg n (AlgebraicClosure F)) = C (L a) := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_contract, coeff_C, coeff_C]
  split
  · rfl
  exact map_zero L

theorem mul_ground (L : AlgebraicClosure F →ₗ[F] F) (p : Reg n (AlgebraicClosure F)) (q : Reg n F) :
    contract L (p * MvPolynomial.map (algebraMap F (AlgebraicClosure F)) q) = contract L p * q := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_contract, coeff_mul, coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [coeff_map, coeff_contract, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem mul_X (L : AlgebraicClosure F →ₗ[F] F) (p : Reg n (AlgebraicClosure F)) (i : Slot n) :
    contract L (p * X i) = contract L p * X i := by
  simpa only [map_X] using mul_ground L p (X i)

theorem subst (L : AlgebraicClosure F →ₗ[F] F) (s : Slot n → Reg n F) (p : Reg n (AlgebraicClosure F)) :
    contract L (eval₂ C (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) ∘ s) p) =
      eval₂ C s (contract L p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, constant, eval₂_C]
  | add p q hp hq =>
    rw [eval₂_add, add, add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_X, Function.comp_apply, mul_ground, hp, mul_X, eval₂_mul, eval₂_X]

theorem mem_span (L : AlgebraicClosure F →ₗ[F] F) {S : Set (Reg n F)} {p : Reg n (AlgebraicClosure F)}
    (hp : p ∈ Ideal.span (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) '' S)) :
    contract L p ∈ Ideal.span S := by
  suffices hc : ∀ q : Reg n (AlgebraicClosure F), contract L (q * p) ∈ Ideal.span S by
    simpa only [one_mul] using hc 1
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨r,hr,rfl⟩ := hp
    intro q
    rw [mul_ground]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hr)
  | zero =>
    intro q
    rw [mul_zero, zero]
    exact Ideal.zero_mem _
  | add p r _ _ hp hr =>
    intro q
    rw [mul_add, add]
    exact Ideal.add_mem _ (hp q) (hr q)
  | smul a p _ hp =>
    intro q
    rw [smul_eq_mul, ← mul_assoc]
    exact hp (q*a)

/-- Slots of left multiplication by a fixed F-point. -/
def left (g : MatG n F) (i : Slot n) : Reg n F :=
  if i.1 then ∑ k, C (g.val i.2.1 k) * X (true,k,i.2.2)
  else ∑ k, X (false,i.2.1,k) * C ((g⁻¹).val k i.2.2)

def fixed (g : MatG n F) (i : Slot n) : Reg n F := C (coord g i)

theorem eval_left (φ : F →+* K) (g : MatG n F) (y : MatG n K) (i : Slot n) :
    eval₂ φ (coord y) (left g i) =
      coord (Matrix.GeneralLinearGroup.map φ g * y) i := by
  rcases i with ⟨b,i,j⟩
  cases b
  · change eval₂Hom φ (coord y) (∑ k, X (false,i,k) * C ((g⁻¹).val k j)) =
      ((Matrix.GeneralLinearGroup.map φ g * y)⁻¹).val i j
    rw [mul_inv_rev, ← map_inv, Units.val_mul, Matrix.mul_apply]
    simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
    rfl
  · change eval₂Hom φ (coord y) (∑ k, C (g.val i k) * X (true,k,j)) =
      (Matrix.GeneralLinearGroup.map φ g * y).val i j
    rw [Units.val_mul, Matrix.mul_apply]
    simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
    rfl

theorem eval_fixed (φ : F →+* K) (g : MatG n F) (y : MatG n K) (i : Slot n) :
    eval₂ φ (coord y) (fixed g i) =
      coord (Matrix.GeneralLinearGroup.map φ g) i := by
  rw [fixed, eval₂_C]
  unfold coord
  rw [← map_inv]
  split <;> rfl

theorem subst_eval (s : Slot n → Reg n F) (φ : F →+* K) (p : Reg n K)
    (y z : MatG n K) (hs : ∀ i, eval₂ φ (coord y) (s i) = coord z i) :
    eval (coord y) (eval₂ C (MvPolynomial.map φ ∘ s) p) = eval (coord z) p := by
  rw [← eval_assoc]
  have he : eval (coord y) ∘ (MvPolynomial.map φ ∘ s) = coord z := by
    funext i
    rw [Function.comp_apply, Function.comp_apply, ← eval₂_eq_eval_map, hs]
  rw [he]

end Contraction
open Contraction

theorem contract_invariant (H : GroupModel F n) (p : Reg n (AlgebraicClosure F))
    (hp : ∀ g (h : H.geom), eval (coord (g*h.val)) p = eval (coord g) p)
    (L : (AlgebraicClosure F) →ₗ[F] F) (K : Type) [Field K] [Algebra F K] (g : MatG n F) (y : MatG n K)
    (hy : y ∈ H.points K) :
    test (contract L p) (Matrix.GeneralLinearGroup.map (algebraMap F K) g * y) =
      test (contract L p) (Matrix.GeneralLinearGroup.map (algebraMap F K) g) := by
  let a := algebraMap F (AlgebraicClosure F)
  let r := eval₂ C (MvPolynomial.map a ∘ left g) p - eval₂ C (MvPolynomial.map a ∘ fixed g) p
  have hr : r ∈ Ideal.span (MvPolynomial.map a '' H.equations) := by
    apply H.geometricIdeal
    intro x hx
    change eval (coord x) r = 0
    unfold r
    rw [map_sub,
        subst_eval _ a p x _ (eval_left a g x),
        subst_eval _ a p x _ (eval_fixed a g x), sub_eq_zero]
    exact hp _ ⟨x,hx⟩
  let φ := algebraMap F K
  have hle : Ideal.span H.equations ≤ RingHom.ker (eval₂Hom φ (coord y)) := by
    apply Ideal.span_le.mpr
    intro q hq
    exact (H.cut K y).mp hy q hq
  have he : eval₂ φ (coord y) (contract L r) = 0 := hle (Contraction.mem_span L hr)
  unfold r a at he
  rw [Contraction.sub, Contraction.subst, Contraction.subst, eval₂_sub,
      ← eval₂_assoc, ← eval₂_assoc,
      show (fun i => eval₂ φ (coord y) (left g i)) = _ from funext (eval_left φ g y),
      show (fun i => eval₂ φ (coord y) (fixed g i)) = _ from funext (eval_fixed φ g y)] at he
  exact sub_eq_zero.mp he

end PIIntegral100.CQ
end

end CQContractCore

section CQBaseDensity

/-! Descent from rational left translates to all left translates. For the torus we
use independence of characters, for root groups polynomial interpolation. No
separability or algebraic closedness of the ground field is required. -/
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction
open scoped Classical
open MvPolynomial

namespace PIIntegral100.CQ
variable {F K : Type} [Field F] [Field K] {n : ℕ}

namespace Density

theorem translate (u : MatG n K) (p : Reg n K) :
    ∃ q : Reg n K, ∀ x : MatG n K, eval (coord x) q = eval (coord (u*x)) p := by
  let A : Slot n → Reg n K := fun i =>
    if i.1 then ∑ j, C (u.val i.2.1 j) * X (true,j,i.2.2)
    else ∑ j, X (false,i.2.1,j) * C ((u⁻¹).val j i.2.2)
  refine ⟨bind₁ A p,fun x => ?_⟩
  have he : (fun i => eval (coord x) (A i)) = coord (u*x) := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b <;> simp [A,coord,mul_inv_rev,Matrix.mul_apply]
  have hh : eval (coord x) (bind₁ A p) = eval (fun i => eval (coord x) (A i)) p := by
    simpa only [aeval_eq_eval] using aeval_bind₁ (coord x) A p
  rw [hh,he]

variable [Infinite F] [Algebra F K]

theorem independent :
    LinearIndependent K (fun (e : Fin n → ℤ) (t : Fin n → Fˣ) =>
      algebraMap F K (character e t).val) := by
  let f := fun e : Fin n → ℤ => (algebraMap F K).toMonoidHom.comp (charHom F e)
  have hf : Function.Injective f := by
    intro a b h
    exact character_unique (K := F) fun t => (algebraMap F K).injective
      (DFunLike.congr_fun h t)
  exact (linearIndependent_monoidHom (Fin n → Fˣ) K).comp f hf

def Extends (F : Type) [Field F] [Algebra F K] (u : MatG n K) : Prop :=
  ∀ (p : Reg n K) (x y : MatG n K), (∀ g : MatG n F,
    eval (coord (Matrix.GeneralLinearGroup.map (algebraMap F K) g * x)) p =
    eval (coord (Matrix.GeneralLinearGroup.map (algebraMap F K) g * y)) p) →
    eval (coord (u*x)) p = eval (coord (u*y)) p

set_option maxHeartbeats 800000 in
theorem diagonal (t : Fin n → Kˣ) :
    Extends F ((torus t)⁻¹) := by
  intro p x y h
  obtain ⟨s,q,he,hw⟩ := weighs_decomp p
  have hz (v : Fin n → Kˣ) (z : MatG n K) :
      eval (coord ((torus v)⁻¹*z)) p =
        ∑ e ∈ s, (character e v).val * eval (coord z) (q e) := by
    rw [he,map_sum]
    exact Finset.sum_congr rfl fun e _ => (hw e).1.hom v z
  let c := fun e => eval (coord x) (q e) - eval (coord y) (q e)
  have hc : ∑ e ∈ s, c e • (fun b : Fin n → Fˣ => algebraMap F K (character e b).val) = 0 := by
    funext b
    have hb := h ((torus b)⁻¹)
    rw [map_inv,torus_map,hz,hz,← sub_eq_zero,← Finset.sum_sub_distrib] at hb
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,c]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) hb
    rw [character_map,← mul_sub,mul_comm]
    rfl
  rw [hz,hz]
  refine Finset.sum_congr rfl fun e he' => ?_
  rw [show eval (coord x) (q e) = eval (coord y) (q e) from sub_eq_zero.mp
    (linearIndependent_iff'.mp independent s c hc e he')]

theorem elementary (a : Root n) (s : K) : Extends F (tr a s) := by
  intro p x y h
  let f (z : MatG n K) := (rootSeries a p).map (aeval (coord z)).toRingHom
  have hv (z : MatG n K) (b : K) : (f z).eval b = eval (coord (tr a b * z)) p :=
    rootSeries_test a p z b
  have he : f x = f y := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (algebraMap F K).injective).mono
    rintro _ ⟨b,rfl⟩
    change (f x).eval _ = (f y).eval _
    rw [hv,hv,← tr_map]
    exact h _
  rw [← hv,← hv,he]

omit [Infinite F] in
theorem product {u v : MatG n K} (hu : Extends F u) (hv : Extends F v) :
    Extends F (u*v) := by
  intro p x y h
  rw [mul_assoc,mul_assoc]
  apply hu
  intro g
  obtain ⟨q,hq⟩ := translate (Matrix.GeneralLinearGroup.map (algebraMap F K) g) p
  rw [← hq,← hq]
  apply hv
  intro l
  rw [hq,hq,← mul_assoc,← mul_assoc,← map_mul]
  exact h _

theorem all (g : MatG n K) : Extends F g := by
  let P (M : Matrix (Fin n) (Fin n) K) := ∃ u : MatG n K, u.val = M ∧ Extends F u
  suffices h : P g.val by
    obtain ⟨u,hu,he⟩ := h
    rwa [show g = u from Units.ext hu.symm]
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero P g.val g.det_ne_zero
  · intro D hD
    rw [Matrix.det_diagonal,Finset.prod_ne_zero_iff] at hD
    let t := fun i => Units.mk0 (D i) (hD i (Finset.mem_univ i))
    refine ⟨torus t,rfl,?_⟩
    have hh := diagonal (F := F) (fun i => (t i)⁻¹)
    rwa [← torus_inv,inv_inv] at hh
  · intro b
    let a : Root n := ⟨(b.i,b.j),b.hij⟩
    exact ⟨tr a b.c,rfl,elementary _ _⟩
  intro A B _ _ hA hB
  obtain ⟨u,hu,ha⟩ := hA
  obtain ⟨v,hv,hb⟩ := hB
  exact ⟨u*v,by rw [Units.val_mul,hu,hv],product ha hb⟩

end Density

theorem universal_of_ground [Infinite F] (H : GroupModel F n) (p : Reg n F)
    (h : ∀ (K : Type) [Field K] [Algebra F K] (g : MatG n F) (y : MatG n K),
      y ∈ H.points K → test p (Matrix.GeneralLinearGroup.map (algebraMap F K) g * y) =
        test p (Matrix.GeneralLinearGroup.map (algebraMap F K) g)) : Universal H p := by
  intro K _ _ x y hy
  let q := MvPolynomial.map (algebraMap F K) p
  have he (z : MatG n K) : test p z = eval (coord z) q := eval₂_eq_eval_map ..
  rw [he,he]
  suffices hh : eval (coord (x*y)) q = eval (coord (x*1)) q by rwa [mul_one] at hh
  apply Density.all (F := F)
  intro g
  rw [mul_one,← he,← he]
  exact h K g y hy

end PIIntegral100.CQ
end

end CQBaseDensity

section CQContract

/-! Every coefficientwise contraction of a geometric right invariant
is a right invariant after arbitrary extension of the ground field. -/
noncomputable section
namespace PIIntegral100.CQ
open MvPolynomial ResearchSupport.Defs.Ramanujan.C3Integral100

variable {F : Type} [Field F] {n : ℕ}

theorem universal_contract [Infinite F] (H : GroupModel F n) (p : Reg n (AlgebraicClosure F))
    (hp : ∀ g (h : H.geom), eval (coord (g*h.val)) p = eval (coord g) p)
    (L : (AlgebraicClosure F) →ₗ[F] F) : Universal H (contract L p) :=
  universal_of_ground H (contract L p) (contract_invariant H p hp L)

end PIIntegral100.CQ
end

end CQContract

section CQBaseChange

/-! The degree-bounded invariant family spans every right-invariant polynomial over
the algebraic closure of the same degree. Each resulting coordinate is linear. -/
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure
open MvPolynomial

namespace PIIntegral100.CQ
variable {F : Type} [Field F] [Infinite F] {n : ℕ}

theorem geometric_span_degree (H : GroupModel F n) (p : Reg n (AlgebraicClosure F))
    (hi : ∀ g (h : H.geom), eval (coord (g*h.val)) p = eval (coord g) p)
    {d : ℕ} (hd : p.totalDegree ≤ d) {I : Type} [Fintype I] (R : Rep H d I) :
    p ∈ Submodule.span (AlgebraicClosure F) (Set.range fun i => MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (R.p i)) :=
  R.spans_contractions p hd fun L =>
    ⟨contract L p,coeff_contract L p,universal_contract H p hi L⟩

theorem geometric_spans (H : GroupModel F n) (p : Reg n (AlgebraicClosure F))
    (hi : ∀ g (h : H.geom), eval (coord (g*h.val)) p = eval (coord g) p) :
    ∃ d : ℕ, ∀ d' : ℕ, d ≤ d' → ∀ (I : Type) [Fintype I] (R : Rep H d' I),
      ∃ P : MvPolynomial I (AlgebraicClosure F), ∀ g : MatG n (AlgebraicClosure F),
        eval (coord g) p = eval (fun i => test (R.p i) g) P :=
  ⟨p.totalDegree,fun _ hd _ _ R => R.polynomial_of_span p (geometric_span_degree H p hi hd R)⟩

theorem geometric_family (H : GroupModel F n) {J : Type} [Finite J] (p : J → Reg n (AlgebraicClosure F))
    (hi : ∀ j g (h : H.geom), eval (coord (g*h.val)) (p j) = eval (coord g) (p j)) :
    ∃ d : ℕ, ∀ d' : ℕ, d ≤ d' → ∀ (I : Type) [Fintype I] (R : Rep H d' I),
      ∃ P : J → MvPolynomial I (AlgebraicClosure F), ∀ j (g : MatG n (AlgebraicClosure F)),
        eval (coord g) (p j) = eval (fun i => test (R.p i) g) (P j) := by
  obtain ⟨d,hd⟩ := (Set.finite_range fun j => (p j).totalDegree).bddAbove
  refine ⟨d,fun _ h _ _ R => ?_⟩
  choose P hP using fun j => R.polynomial_of_span (p j)
    (geometric_span_degree H (p j) (hi j) ((hd (Set.mem_range_self j)).trans h) R)
  exact ⟨P,hP⟩

end PIIntegral100.CQ
end

end CQBaseChange
