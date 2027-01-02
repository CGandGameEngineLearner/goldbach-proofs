import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.ClosedOrbits
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Reduction

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/LanglandsBridges/V4OnePlaceSiegelCover/BoundedReduction.lean 93fc2cbbea367e063d96d2ab5c92e44ee09947aef8c7c87bcf309c5a20ae04a1
Modifications for this proof: renamed the overlapping C3, PI or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
/-!
Bounded one-place reduction for a reductive matrix model.
We use the invariant families and lattice theorem from the registered
GeneralizedRamanujan.PureInnerClassFiniteness modules. In the leading term
argument the right inverse for each weight block is chosen once, at the
constant point. Thus the conjugated root parameters are evaluations of a
finite list of regular functions on the current compact level. Counting
the distinct weights bounds the number of enlargement steps.
-/

section
/- The following refinement of PIIntegral100.CQ.BasisFamily.realize and PIIntegral100.CQ.Seal.extend_family
   retains the root displacements; the underlying invariant families, fibers and
   smoothness results are those of PureInnerClassFiniteness. -/
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction
open scoped Classical
open MvPolynomial
namespace PIIntegral100.CQ
variable {F : Type} [Field F] {n : ℕ}
variable {H : GroupModel F n} {d : ℕ} {I : Type} [Fintype I]

def ExactWeights (R : Rep H d I) : Prop :=
  ∀ t : Fin n → ℤ, R.steps.Compatible (fun j => weight (R.exponent j) t)
    (fun a => t a.val.2 - t a.val.1)

theorem exactBasis [Infinite F] (B : BasisFamily H d I) :
    ∃ R : Rep H d I, ExactWeights R := by
  have expansions (a : Root n) (m : ℕ) (j : I) :
      ∃ c : I → F, (rootSeries a (B.p j)).coeff (m+1) = ∑ i, c i • B.p i :=
    B.spans _ (rootSeries_invariant a _ (B.invariant j) _)
      ((rootSeries_degree a _ _).trans (B.bounded j))
  choose c hc using expansions
  obtain ⟨D,hD⟩ := (Set.finite_range (fun b : Root n × I =>
    (rootSeries b.1 (B.p b.2)).natDegree)).bddAbove
  let R : GRSingle.Root.Steps F I (Root n) := ⟨D,c⟩
  refine ⟨⟨B.p,B.invariant,B.bounded,B.spans,B.e,fun K _ _ j t x => (B.weighs j).hom t x,
    R,?_,?_⟩,fun t a m j i hi => B.displacement a j m _ (hc a m j) i hi t⟩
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

namespace Seal
theorem exact_family [Infinite F] (p : ℕ) [Fact p.Prime] [CharP (AlgebraicClosure F) p]
    (hl : PLift (fun h : H.geom => coord h.val))
    (hc : ZClosed H.geom) (R : Rep H d I) (hg : FiberGenerated H.geom (values R)) :
    ∃ (e : ℕ) (_ : d ≤ e) (J : Type) (_ : Fintype J) (S : Rep H e J),
      ExactWeights S ∧ ∀ z, InClosure (values S) z → ∃ g, values S g = z := by
  have sep := distinguish hc hg R.stable
  obtain ⟨m,P,Q,hQ,hunit,hcover⟩ :=
    orbit_cover H.geom hl (values R) (values_regular R) (values_fixed R) R.stable
  obtain ⟨D,hD⟩ := geometric_family H Q hQ
  let e := max d D
  obtain ⟨J,fi,⟨B⟩⟩ := exists_basis H e
  obtain ⟨S,hS⟩ := exactBasis B
  obtain ⟨A,hA⟩ := hD e (le_max_right d D) J S
  have cov : Covered (values R) (values S) := by
    refine ⟨m,P,A,fun g => ?_,hcover⟩
    have h := hunit g
    simp only [hA] at h
    exact h
  refine ⟨e,le_max_left d D,J,fi,S,hS,close p (values_nested R S (le_max_left d D)) cov ?_⟩
  intro j a
  refine at_denominator p (values R) (values_regular R) R.stable _
    (values_regular S j) ?_ a
  intro x y h
  have hm := sep x y (congrFun h)
  have hval := values_fixed S x ⟨x⁻¹*y,hm⟩
  change values S (x*(x⁻¹*y)) = values S x at hval
  rw [mul_inv_cancel_left] at hval
  exact congrFun hval.symm j

theorem exact_rep [Infinite F] (p : ℕ) [Fact p.Prime] [CharP (AlgebraicClosure F) p]
    (H : GroupModel F n) (hr : GeomReductive H.geom) :
    ∃ (e : ℕ) (J : Type) (_ : Fintype J) (R : Rep H e J),
      ExactWeights R ∧ ∃ sep : ∀ x y : MatG n (AlgebraicClosure F),
        (∀ i, test (R.p i) x = test (R.p i) y) → x⁻¹*y ∈ H.geom,
        R.steps.Smooth (Locus (R.tests sep)) := by
  have hl := SS.plift p H.geom hr
  obtain ⟨d,hd⟩ := family_generates H hl
  obtain ⟨J,fj,⟨T⟩⟩ := exists_rep H d
  obtain ⟨e,he,I,fi,R,hR,hclosed⟩ := exact_family p hl hr.1 T (hd d le_rfl J T)
  have hg := hd e he I R
  have hs := distinguish hr.1 hg R.stable
  have sm := R.smooth hr.2.1 hr.1 hs hg hclosed
  exact ⟨e,I,fi,R,hR,hs,sm⟩

end Seal
end PIIntegral100.CQ
end
end

section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction PIIntegral100.CQ
open scoped Classical Pointwise
namespace ULevel
variable {k F : Type} [Field k] [Field F] {n : ℕ}

theorem tr_cont {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (a : PIIntegral100.CQ.Root n) : Continuous (tr (K := K) a) := by
  rw [Units.continuous_iff]
  constructor
  · apply continuous_matrix
    intro i j
    simp only [Function.comp_apply,tr_val,Matrix.transvection,Matrix.add_apply,Matrix.single_apply]
    split <;> fun_prop
  · apply continuous_matrix
    intro i j
    simp only [tr_inv_val,Matrix.transvection,Matrix.add_apply,Matrix.single_apply]
    split <;> fun_prop

theorem tr_integral {K : Type} [Field K] (O : ValuationSubring K)
    (a : PIIntegral100.CQ.Root n) (s : K) (hs : s ∈ O) : tr a s ∈ integralGL O n := by
  constructor <;> intro i j <;>
    simp only [tr_inv_val,tr_val,Matrix.transvection,Matrix.add_apply,Matrix.single_apply,Matrix.one_apply] <;>
    apply add_mem <;> split <;> simp [hs]

variable {ρ : Type} [Finite ρ]

def grow (hf : IntegralAway F) (p : ρ → Reg n F)
    (C : CompactLevel F n) : CompactLevel F n where
  C v := C.C v ∪ C.C v * (⋃ a : PIIntegral100.CQ.Root n, ⋃ j : ρ,
      (fun b => tr a (localValue (p j) v b)) '' C.C v)
  compact v := (C.compact v).union ((C.compact v).mul (isCompact_iUnion (fun a =>
    isCompact_iUnion fun j => (C.compact v).image ((tr_cont a).comp
      (localValue_continuous (p j) v)))))
  integral := by
    have hi : ∀ᶠ v : ResearchSupport.Defs.Ramanujan.Place F in cofinite, ∀ j : ρ,
        ∀ b ∈ integralGL (LocalIntegers v) n, localValue (p j) v b ∈ LocalIntegers v :=
      eventually_all.mpr fun j => localValue_integral hf (p j)
    filter_upwards [C.integral,hi] with v hv hw
    rintro b (hb|hb)
    · exact hv hb
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hb
    obtain ⟨a,hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨j,z,hz,rfl⟩ := Set.mem_iUnion.mp hy
    exact Subgroup.mul_mem _ (hv hx) (tr_integral _ _ _ (hw _ _ (hv hz)))

def levels (hf : IntegralAway F) (p : ρ → Reg n F) (C : CompactLevel F n) :
    ℕ → CompactLevel F n
  | 0 => C
  | m+1 => grow hf p (levels hf p C m)

theorem levels_le (hf : IntegralAway F) (p : ρ → Reg n F) (C : CompactLevel F n)
    {m l : ℕ} (h : m ≤ l) (v : ResearchSupport.Defs.Ramanujan.Place F) : (levels hf p C m).C v ⊆ (levels hf p C l).C v := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro x hx
    rw [levels]
    exact Or.inl (ih hx)

theorem levels_mul (hf : IntegralAway F) (p : ρ → Reg n F) (C : CompactLevel F n)
    {m : ℕ} {v : ResearchSupport.Defs.Ramanujan.Place F} {x y : MatGroup n (LocalField v)}
    (hx : x ∈ (levels hf p C m).C v) (hy : y ∈ (levels hf p C m).C v)
    (a : PIIntegral100.CQ.Root n) (j : ρ) :
    x * tr a (localValue (p j) v y) ∈ (levels hf p C (m+1)).C v := by
  rw [levels]
  exact Or.inr (Set.mul_mem_mul hx (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨j,y,hy,rfl⟩⟩))

theorem torus_mul (s t : Fin n → Fˣ) : torus s * torus t = torus (fun i => s i * t i) := by
  apply Units.ext
  rw [Units.val_mul,torus_val,torus_val,Matrix.diagonal_mul_diagonal,torus_val]
  rfl

theorem torus_tr (t : Fin n → Fˣ) (a : PIIntegral100.CQ.Root n) (s : F) :
    tr a s * torus t = torus t * tr a ((t a.val.2 * (t a.val.1)⁻¹).val * s) := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,tr_val,tr_val,torus_val]
  simp only [Matrix.transvection,add_mul,mul_add,one_mul,mul_one]
  congr 1
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.single_apply,Matrix.single_apply]
  split
  · rename_i h
    rcases h with ⟨h₁,h₂⟩
    subst i
    subst j
    rw [Units.val_mul,Units.val_inv_eq_inv_val]
    field_simp
  simp

def power (s : Fˣ) (d : Fin n → ℤ) := fun i => s ^ d i

theorem tr_scale (w v : ResearchSupport.Defs.Ramanujan.Place F) (s : Fˣ) (d : Fin n → ℤ)
    (a : PIIntegral100.CQ.Root n) (x : F) :
    atLocal v (tr a x) * scaled w (power s d) v =
    scaled w (power s d) v * tr a (embedLocal v
      (if v = w then (s ^ (d a.val.2 - d a.val.1)).val * x else x)) := by
  by_cases h : v = w
  · rw [scaled,ite_eq_left h,ite_eq_left h,← map_mul,torus_tr,map_mul]
    unfold atLocal power
    rw [tr_map,zpow_sub]
  rw [scaled,ite_eq_right h,ite_eq_right h,mul_one,one_mul]
  exact tr_map _ _ _

end ULevel
end
end

section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction PIIntegral100.CQ
open scoped Classical Pointwise
namespace ULevel
variable {k F : Type} [Field k] [Field F] {n : ℕ}

variable {H : GroupModel F n} {m : ℕ} {I : Type} [Fintype I] (R : Rep H m I)

def coord (T : MatGroup n F) : I → F := fun j => test (R.p j) T⁻¹

theorem coord_base (T : MatGroup n F) (j : I) :
    algebraMap F (AlgebraicClosure F) (coord R T j) =
    test (R.p j) ((base T)⁻¹) := by
  rw [← map_inv]
  exact map_test _ (Algebra.ofId _ _) T⁻¹

theorem coord_shift (T : MatGroup n F) (a : PIIntegral100.CQ.Root n) (x : F) :
    coord R (T * tr a x) = R.steps.step a (-x) (coord R T) := by
  have ht : (tr a x)⁻¹ = tr a (-x) := Units.ext rfl
  funext j
  rw [coord,mul_inv_rev,ht,R.action]
  rfl

theorem coord_local (v : ResearchSupport.Defs.Ramanujan.Place F) (b : MatGroup n (LocalField v)) (hb : b ∈ H.localPoints v)
    (T : MatGroup n F) (j : I) :
    localValue (R.p j) v (b * atLocal v T) = embedLocal v (coord R T j) := by
  let K := LocalField v
  let : Algebra F K := (embedLocal v).toAlgebra
  have hi : b⁻¹ ∈ H.points K := (H.localPoints v).inv_mem hb
  change test (R.p j) (b * atLocal v T)⁻¹ = _
  rw [mul_inv_rev,R.invariant j K _ _ hi,← map_inv]
  exact (map_test _ (Algebra.ofId F K) T⁻¹).symm

theorem coord_full (w v : ResearchSupport.Defs.Ramanujan.Place F) (b : MatGroup n (LocalField v)) (hb : b ∈ H.localPoints v)
    (T : MatGroup n F) (t : Fin n → Fˣ) (j : I) :
    localValue (R.p j) v (b * atLocal v T * scaled w t v) =
    embedLocal v (if v = w then (character (R.exponent j) t).val * coord R T j else coord R T j) := by
  by_cases h : v = w
  · rw [scaled,ite_eq_left h,ite_eq_left h,map_mul]
    let K := LocalField v
    let : Algebra F K := (embedLocal v).toAlgebra
    change test (R.p j) (b * atLocal v T * atLocal v (torus t))⁻¹ = _
    rw [mul_inv_rev,atLocal,torus_map,R.hom,character_map]
    exact congrArg (embedLocal v (character (R.exponent j) t).val * ·)
      (coord_local R v b hb T j)
  rw [scaled,ite_eq_right h,ite_eq_right h,mul_one,coord_local R v b hb T j]

def lin (J : Finset I) (f : I → F) : Reg n F :=
  ∑ j ∈ J, MvPolynomial.C (f j) * R.p j

theorem lin_local (w v : ResearchSupport.Defs.Ramanujan.Place F) (b : MatGroup n (LocalField v)) (hb : b ∈ H.localPoints v)
    (T : MatGroup n F) (s : Fˣ) (e : Fin n → ℤ) (r : ℤ)
    (J : Finset I) (hJ : ∀ i ∈ J, weight (R.exponent i) e = r)
    (f : I → F) :
    localValue (lin R J f) v (b * atLocal v T * scaled w (power s e) v) =
    embedLocal v (if v = w then (s ^ r).val * (∑ j ∈ J, f j * coord R T j)
        else ∑ j ∈ J, f j * coord R T j) := by
  unfold lin
  have hv : ∀ M : MatGroup n (LocalField v),
      localValue (∑ j ∈ J, MvPolynomial.C (f j) * R.p j) v M =
      ∑ j ∈ J, embedLocal v (f j) * localValue (R.p j) v M := by
    intro M
    simp only [localValue,MvPolynomial.eval₂_sum,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C]
  rw [hv]
  by_cases h : v = w
  · rw [ite_eq_left h,Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [coord_full R w v b hb T _ i,ite_eq_left h]
    unfold power
    rw [char_pow,hJ i hi,← map_mul,mul_left_comm]
  rw [ite_eq_right h,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coord_full R w v b hb T _ i,ite_eq_right h,map_mul]

theorem same_coord (sep : ∀ x y : MatGroup n (AlgebraicClosure F),
    (∀ i, test (R.p i) x = test (R.p i) y) → x⁻¹*y ∈ H.geom)
    (T U : MatGroup n F) (h : coord R T = coord R U) : T * U⁻¹ ∈ H.points F := by
  apply (modelBaseChange H (Algebra.ofId F (AlgebraicClosure F)) _).mp
  change base (T * U⁻¹) ∈ H.geom
  rw [map_mul,map_inv,← inv_inv (base T)]
  exact sep _ _ (fun i => by rw [← coord_base,← coord_base,h])

theorem fixed_coord (sep : ∀ x y : MatGroup n (AlgebraicClosure F),
    (∀ i, test (R.p i) x = test (R.p i) y) → x⁻¹*y ∈ H.geom)
    (T : MatGroup n F) (e : Fin n → ℤ)
    (h : ∀ j, weight (R.exponent j) e ≠ 0 → coord R T j = 0)
    (t : (AlgebraicClosure F)ˣ) :
    base T * torus (power t e) * (base T)⁻¹ ∈ H.geom := by
  have hg := sep ((torus (power t e))⁻¹ * (base T)⁻¹) (base T)⁻¹ (by
    intro j
    rw [R.hom]
    unfold power
    rw [char_pow]
    by_cases hz : weight (R.exponent j) e = 0
    · rw [hz,zpow_zero,Units.val_one,one_mul]
    rw [← coord_base,h j hz,map_zero,mul_zero])
  rwa [mul_inv_rev,inv_inv,inv_inv] at hg

end ULevel
end
end

section
noncomputable section
open scoped Classical

namespace GRSingle.Root.Steps

variable {F I A : Type} [Field F] [Fintype I] [Fintype A] (R : Steps F I A)

/-- One round, at a fixed positive weight. Coefficients are fixed at the
start of the round. Each index occurs at most once, in arbitrary order. -/
inductive Sweep (R : Steps F I A) (x : I → F) (d : A → ℤ) (r : ℤ) (c : A → F) :
    Finset A → (I → F) → Prop
  | empty : Sweep R x d r c ∅ x
  | insert {a : A} {S : Finset A} {y : I → F} :
      a ∉ S → d a = r → Sweep R x d r c S y →
      Sweep R x d r c (Insert.insert a S) (R.step a (-c a) y)

/-- The linear system on a block of coordinates at the constant term. -/
def sweepMap (z : I → F) (J : Finset I) : (A → F) →ₗ[F] (I → F) where
  toFun c j := if j ∈ J then ∑ a, c a * R.piece a 0 z j else 0
  map_add' c b := by
    funext j
    by_cases hj : j ∈ J <;> simp [hj, add_mul, Finset.sum_add_distrib]
  map_smul' t c := by
    funext j
    by_cases hj : j ∈ J <;> simp [hj, Finset.mul_sum, mul_assoc]

omit [Fintype I] in
private theorem sweep_inverse_exists (f : (A → F) →ₗ[F] (I → F)) :
    ∃ g : (I → F) →ₗ[F] (A → F), ∀ y ∈ f.range, f (g y) = y := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨g, fun y hy => ?_⟩
  have hgy : g y = s ⟨y, hy⟩ := LinearMap.congr_fun hg ⟨y, hy⟩
  rw [hgy]
  exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨y, hy⟩)

/-- A fixed solution operator, linear on the whole ambient space. -/
def sweepSolve (z : I → F) (J : Finset I) : (I → F) →ₗ[F] (A → F) :=
  (sweep_inverse_exists (R.sweepMap z J)).choose

theorem sweepSolve_spec (z : I → F) (J : Finset I) (y : I → F)
    (hy : y ∈ (R.sweepMap z J).range) :
    R.sweepMap z J (R.sweepSolve z J y) = y :=
  (sweep_inverse_exists (R.sweepMap z J)).choose_spec y hy

def sweepMatrix (z : I → F) (J : Finset I) : A → I → F :=
  LinearMap.toMatrix' (R.sweepSolve z J)

def sweepCoeff (z : I → F) (J : Finset I) (x : I → F) (a : A) : F :=
  ∑ j ∈ J, R.sweepMatrix z J a j * x j

end GRSingle.Root.Steps
end
end

section
noncomputable section
open scoped Classical

namespace GRSingle.Root.Steps

variable {F I A : Type} [Field F] [Fintype I] [Fintype A] (R : Steps F I A)
    {X : Set (I → F)} {w : I → ℤ} {d : A → ℤ} {x : I → F} {r : ℤ}

theorem sweepCoeff_eq (z : I → F) (J : Finset I) (u : I → F) :
    R.sweepCoeff z J u = R.sweepSolve z J (fun j => if j ∈ J then u j else 0) := by
  rw [← LinearMap.toMatrix'_mulVec]
  funext a
  simp [sweepCoeff, sweepMatrix, Matrix.mulVec, dotProduct, mul_ite]

/-- This choice solves the leading-term equations using only directions
of weight exactly r. It depends on the old vector only through its block
of weight r once the constant term has been fixed. -/
theorem sweepCoeff_spec (h : R.Compatible w d) (ht : R.Lift X)
    (hd : ∀ t : F, t ≠ 0 → dilate w t x ∈ X)
    (hx : gap w x r) (hr : 0 < r) (j : I) (hj : w j = r) :
    x j = ∑ a ∈ Finset.univ.filter (fun a => d a = r),
      R.sweepCoeff (constant w x) (Finset.univ.filter fun i => w i = r) x a *
      R.piece a 0 (constant w x) j := by
  let J := Finset.univ.filter fun i => w i = r
  let v : I → F := fun i => if i ∈ J then x i else 0
  obtain ⟨c, hc⟩ := R.leading ht hd hx hr
  have hv : v ∈ (R.sweepMap (constant w x) J).range := by
    refine ⟨c, ?_⟩
    funext i
    by_cases hi : i ∈ J
    · simp [v, sweepMap, hi, hc i (Finset.mem_filter.mp hi).2]
    · simp [v, sweepMap, hi]
  rw [Finset.sum_filter_of_ne, R.sweepCoeff_eq]
  · have hm : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have hj' := congrFun (R.sweepSolve_spec (constant w x) J v hv) j
    simpa only [sweepMap, LinearMap.coe_mk, AddHom.coe_mk, v, ite_eq_left hm] using hj'.symm
  · intro a _ ha
    by_contra he
    exact ha (by rw [R.piece_wrong h a j (by omega), mul_zero])

omit [Fintype A] in
theorem sweepRound (h : R.Compatible w d) (hs : R.Stable X) (hy : x ∈ X)
    (hx : gap w x r) (hr : 0 < r) (c : A → F) (S : Finset A)
    (hS : ∀ a ∈ S, d a = r) :
    ∃ y ∈ X, R.Sweep x d r c S y ∧ (∀ j, w j < r → y j = x j) ∧
      ∀ j, w j = r → y j = x j - ∑ a ∈ S, c a * R.piece a 0 (constant w x) j := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨x, hy, .empty, fun _ _ => rfl, fun _ _ => by rw [Finset.sum_empty, sub_zero]⟩
  | @insert a S ha ih =>
    have hd := hS a (Finset.mem_insert_self _ _)
    obtain ⟨z, hz, hz₀, hz₁, hz₂⟩ := ih fun b hb => hS b (Finset.mem_insert_of_mem hb)
    have hg : gap w z r := fun j hj hn => (hz₁ j hj).trans (hx j hj hn)
    have he : constant w z = constant w x := by
      funext j
      unfold constant
      split
      · exact hz₁ j (by omega)
      rfl
    refine ⟨_, hs z hz a (-c a), .insert ha hd hz₀,
      fun j hj => (R.step_lt h hg hr a hd _ j hj).trans (hz₁ j hj), fun j hj => ?_⟩
    rw [R.step_le h hg hr a hd _ j hj.le, hz₂ j hj, he, Finset.sum_insert ha]
    ring

theorem removeRound (h : R.Compatible w d) (ht : R.Lift X) (hs : R.Stable X)
    (hy : x ∈ X) (hd : ∀ t : F, t ≠ 0 → dilate w t x ∈ X)
    (hx : gap w x r) (hr : 0 < r) :
    ∃ y ∈ X,
      R.Sweep x d r (R.sweepCoeff (constant w x) (Finset.univ.filter fun i => w i = r) x)
        (Finset.univ.filter fun a => d a = r) y ∧
      constant w y = constant w x ∧ gap w y (r+1) := by
  obtain ⟨y, hy', hs', hlo, he⟩ := R.sweepRound h hs hy hx hr
    (R.sweepCoeff (constant w x) (Finset.univ.filter fun i => w i = r) x)
    (Finset.univ.filter fun a => d a = r) fun _ ha => (Finset.mem_filter.mp ha).2
  refine ⟨y, hy', hs', ?_, fun j hj hn => ?_⟩
  · funext j
    unfold constant
    split
    · exact hlo j (by omega)
    rfl
  by_cases heq : w j = r
  · rw [he j heq, ← R.sweepCoeff_spec h ht hd hx hr j heq, sub_self]
  exact (hlo j (by omega)).trans (hx j (by omega) hn)

/-- Projection by at most card I rounds. Each round applies the fixed
linear coefficients of the current weight block, with no repetition. -/
theorem projectionCounted (h : R.Compatible w d) (ht : R.Lift X) (hs : R.Stable X)
    (hd : ∀ y ∈ X, (∀ i, y i ≠ 0 → 0 ≤ w i) → ∀ t : F, t ≠ 0 → dilate w t y ∈ X)
    (hy : x ∈ X) (hx : ∀ i, x i ≠ 0 → 0 ≤ w i)
    {Y : ℕ → Set (I → F)} (h0 : x ∈ Y 0) (hm : Monotone Y)
    (hstep : ∀ k u, u ∈ Y k → ∀ r : ℤ, 0 < r → ∀ v,
      R.Sweep u d r (R.sweepCoeff (constant w x) (Finset.univ.filter fun j => w j = r) u)
        (Finset.univ.filter fun a => d a = r) v → v ∈ Y (k+1)) :
    constant w x ∈ Y (Fintype.card I) := by
  have aux (S : Finset I) : ∀ (k : ℕ) (u : I → F), u ∈ X → u ∈ Y k →
      constant w u = constant w x → (∀ i ∈ S, 0 < w i) →
      (∀ i ∈ S, ∀ j, w i < w j → j ∈ S) →
      (∀ i, w i ≠ 0 → u i ≠ 0 → i ∈ S) → constant w x ∈ Y (k + S.card) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro k u hu huk hconst hpos hup hsupp
      by_cases hS : S.Nonempty
      · obtain ⟨i, hi, hmin⟩ := S.exists_min_image w hS
        have hr := hpos i hi
        have hg : gap w u (w i) := by
          intro j hj hne
          by_contra hnj
          exact hj.not_ge (hmin j (hsupp j hne hnj))
        have hlo (j : I) (hj : u j ≠ 0) : 0 ≤ w j := by
          by_contra! hneg
          exact hj (hg j (by omega) hneg.ne)
        obtain ⟨v, hv, hsw, hc, hg'⟩ := R.removeRound h ht hs hu (hd u hu hlo) hg hr
        rw [hconst] at hsw
        have hvk := hstep k u huk (w i) hr v hsw
        have hsup' (j : I) (hne : w j ≠ 0) (hnj : v j ≠ 0) : j ∈ S.erase i := by
          have hj : w i < w j := by
            by_contra! he
            exact hnj (hg' j (by omega) hne)
          refine Finset.mem_erase.mpr ⟨ne_of_apply_ne w hj.ne', ?_⟩
          exact hup i hi j hj
        have hup' (j : I) (hj : j ∈ S.erase i) (l : I) (hl : w j < w l) : l ∈ S.erase i := by
          have hj' := Finset.mem_of_mem_erase hj
          have hlt := lt_of_le_of_lt (hmin j hj') hl
          exact Finset.mem_erase.mpr ⟨ne_of_apply_ne w hlt.ne', hup j hj' l hl⟩
        have hcard := Finset.card_erase_add_one hi
        rw [show k + S.card = k + 1 + (S.erase i).card by omega]
        exact ih _ (Finset.erase_ssubset hi) (k+1) v hv hvk (hc.trans hconst)
          (fun j hj => hpos j (Finset.mem_of_mem_erase hj)) hup' hsup'
      have hu' : constant w u = u := by
        funext i
        by_cases hi : w i = 0
        · simp [constant, hi]
        have hzero : u i = 0 := by
          by_contra hn
          exact hS ⟨i, hsupp i hi hn⟩
        simp [constant, hi, hzero]
      rw [← hconst, hu']
      exact hm (Nat.le_add_right k _) huk
  let S := Finset.univ.filter fun i => 0 < w i
  refine hm (show 0 + S.card ≤ Fintype.card I by simpa using S.card_le_univ)
    (aux S 0 x hy h0 rfl (fun _ hi => (Finset.mem_filter.mp hi).2) ?_ ?_)
  · intro i hi j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hi).2 hj⟩
  exact fun i hi hni => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hx i hni) hi.symm⟩

end GRSingle.Root.Steps
end
end

section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction PIIntegral100.CQ
open scoped Classical Pointwise
namespace ULevel
variable {k F : Type} [Field k] [Field F] {n : ℕ}

variable {H : GroupModel F n} {m : ℕ} {I : Type} [Fintype I] (R : Rep H m I)

def fits (b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v)) (w : ResearchSupport.Defs.Ramanujan.Place F)
    (s : Fˣ) (e : Fin n → ℤ) (C : CompactLevel F n) (T : MatGroup n F) : Prop :=
  ∀ v, b v * atLocal v T * scaled w (power s e) v ∈ C.C v

def realizable (b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v)) (w : ResearchSupport.Defs.Ramanujan.Place F)
    (s : Fˣ) (e : Fin n → ℤ) (C : CompactLevel F n) : Set (I → F) :=
  {x | ∃ T, fits b w s e C T ∧ coord R T = x}

def moves (Z : Set (I → F)) (i : ↥Z × Finset I × PIIntegral100.CQ.Root n) : Reg n F :=
  lin R i.2.1 (R.steps.sweepMatrix i.1.val i.2.1 i.2.2)

variable {b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v)} {w : ResearchSupport.Defs.Ramanujan.Place F}
  {s : Fˣ} {e : Fin n → ℤ} {Z : Set (I → F)} [Finite ↥Z]
  {C : CompactLevel F n} {hf : IntegralAway F}

theorem fits_le {T : MatGroup n F} {k l : ℕ}
    (h : k ≤ l) (ht : fits b w s e (levels hf (moves R Z) C k) T) :
    fits b w s e (levels hf (moves R Z) C l) T :=
  fun v => levels_le _ _ _ h v (ht v)

theorem real_le {k l : ℕ} (h : k ≤ l) :
    realizable R b w s e (levels hf (moves R Z) C k) ⊆
    realizable R b w s e (levels hf (moves R Z) C l) := by
  rintro x ⟨T,ht,hx⟩
  exact ⟨T,fits_le R h ht,hx⟩

theorem run_round (hb : ∀ v, b v ∈ H.localPoints v)
    (z : ↥Z) (J : Finset I) (r : ℤ)
    (hJ : ∀ i ∈ J, weight (R.exponent i) e = r)
    {k : ℕ} {x : I → F} (hx : x ∈ realizable R b w s e (levels hf (moves R Z) C k))
    {S : Finset (PIIntegral100.CQ.Root n)} {y : I → F}
    (hS : R.steps.Sweep x (fun a => e a.val.2 - e a.val.1) r
      (R.steps.sweepCoeff z.val J x) S y) :
    y ∈ realizable R b w s e (levels hf (moves R Z) C (k+S.card)) := by
  induction hS with
  | empty => simpa using hx
  | @insert a S y ha hd _ ih =>
    obtain ⟨U,hU,hu⟩ := ih
    obtain ⟨T,hT,ht⟩ := hx
    let c := R.steps.sweepCoeff z.val J x a
    refine ⟨U * tr a c,?_,by rw [coord_shift,hu]⟩
    intro v
    rw [@Finset.card_insert_of_notMem _ _ _ (fun u v => Classical.propDecidable (u=v)) ha,← Nat.add_assoc]
    rw [map_mul,← mul_assoc,mul_assoc (b v * atLocal v U),
      tr_scale,← mul_assoc,hd]
    have hv := fits_le R (Nat.le_add_right k S.card) hT v
    have he : localValue (moves R Z (z,J,a)) v (b v * atLocal v T * scaled w (power s e) v) =
        embedLocal v (if v = w then (s ^ r).val * c else c) := by
      unfold moves
      rw [lin_local R w v (b v) (hb v) T s e r J hJ _,ht]
      rfl
    rw [← he]
    exact levels_mul hf _ C (hU v) hv a (z,J,a)

def tier (hf : IntegralAway F) (Z : Set (I → F)) [Finite ↥Z]
    (C : CompactLevel F n) (k : ℕ) :=
  levels hf (moves R Z) C (k * Fintype.card (PIIntegral100.CQ.Root n))

theorem tier_step (hb : ∀ v, b v ∈ H.localPoints v)
    (z : ↥Z) (r : ℤ) (J : Finset I)
    (hJ : ∀ i ∈ J, weight (R.exponent i) e = r)
    {k : ℕ} {x : I → F} (hx : x ∈ realizable R b w s e (tier R hf Z C k))
    {S : Finset (PIIntegral100.CQ.Root n)} {y : I → F}
    (hS : R.steps.Sweep x (fun a => e a.val.2 - e a.val.1) r
      (R.steps.sweepCoeff z.val J x) S y) :
    y ∈ realizable R b w s e (tier R hf Z C (k+1)) := by
  unfold tier at hx ⊢
  rw [Nat.succ_mul]
  exact real_le R (Nat.add_le_add_left (Finset.card_le_univ S) _)
    (run_round R hb z J r hJ hx hS)

end ULevel
end
end

section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction PIIntegral100.CQ
open scoped Classical Pointwise
namespace ULevel
variable {k F : Type} [Field k] [Field F] {n : ℕ}

variable {H : GroupModel F n} {m : ℕ} {I : Type} [Fintype I] (R : Rep H m I)

def piece (e : Fin n → ℤ) (T : MatGroup n F) :=
  GRSingle.Root.Steps.constant (fun i => weight (R.exponent i) e) (coord R T)

theorem project [Infinite F] (hR : ExactWeights R)
    (sep : ∀ x y : MatGroup n (AlgebraicClosure F),
      (∀ i, test (R.p i) x = test (R.p i) y) → x⁻¹*y ∈ H.geom)
    (hsm : R.steps.Smooth (Locus (R.tests sep)))
    {b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v)} (hb : ∀ v, b v ∈ H.localPoints v)
    {w : ResearchSupport.Defs.Ramanujan.Place F} {s : Fˣ} {e : Fin n → ℤ} {C : CompactLevel F n} (hf : IntegralAway F)
    {Z : Set (I → F)} [Finite ↥Z] (T : MatGroup n F)
    (hT : fits b w s e C T)
    (hn : ∀ i, coord R T i ≠ 0 → 0 ≤ weight (R.exponent i) e)
    (hz : piece R e T ∈ Z) :
    piece R e T ∈ realizable R b w s e (tier R hf Z C (Fintype.card I)) := by
  let X := Locus (R.tests sep)
  let Y (k : ℕ) := realizable R b w s e (tier R hf Z C k)
  let A := R.representation sep hsm
  have hs : R.steps.Stable X := by
    rintro x ⟨u,hu⟩ a t
    obtain ⟨c,hc⟩ := A.move a t
    exact ⟨_,hc _ _ hu⟩
  have hm : Monotone Y := by
    intro k l hkl
    exact real_le R (Nat.mul_le_mul_right _ hkl)
  have hx : coord R T ∈ X := ⟨(base T)⁻¹,coord_base R T⟩
  have h0 : coord R T ∈ Y 0 := by
    unfold Y tier
    rw [Nat.zero_mul,levels]
    exact ⟨T,hT,rfl⟩
  apply R.steps.projectionCounted (hR e) (R.steps.lift_of_smooth hsm) hs
    (fun x h n => A.curve x h e n) hx hn h0 hm
  intro k u hu r _ y hy
  exact tier_step R hb ⟨piece R e T,hz⟩ r
    (Finset.univ.filter fun j => weight (R.exponent j) e = r)
    (fun i hi => (Finset.mem_filter.mp hi).2) hu hy

theorem reduce_coord [Infinite F] (hR : ExactWeights R)
    (sep : ∀ x y : MatGroup n (AlgebraicClosure F),
      (∀ i, test (R.p i) x = test (R.p i) y) → x⁻¹*y ∈ H.geom)
    (hsm : R.steps.Smooth (Locus (R.tests sep)))
    (w : ResearchSupport.Defs.Ramanujan.Place F) (s : Fˣ) (C : CompactLevel F n) (hf : IntegralAway F)
    (Z : Set (I → F)) (hZ : Z.Finite) :
    ∃ C' : CompactLevel F n, ∃ L : Set (MatGroup n F), L.Finite ∧
    ∀ (b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v)), (∀ v, b v ∈ H.localPoints v) →
    ∀ e : Fin n → ℤ, ∀ T : MatGroup n F, fits b w s e C T →
    (∀ i, coord R T i ≠ 0 → 0 ≤ weight (R.exponent i) e) →
    piece R e T ∈ Z →
    ∃ U ∈ L, ∃ a ∈ H.points F,
    (∀ t : (AlgebraicClosure F)ˣ, base U * torus (power t e) * (base U)⁻¹ ∈ H.geom) ∧
    fits b w s e C' (a*U) := by
  let : Finite ↥Z := hZ
  let V := {z : I → F | z ∈ Z ∧ ∃ U, coord R U = z}
  have hv : V.Finite := hZ.subset (fun _ h => h.1)
  choose U hu using fun z : V => z.property.2
  let : Finite ↥V := hv
  refine ⟨tier R hf Z C (Fintype.card I),Set.range U,Set.finite_range U,?_⟩
  intro b hb e T hT hn hz
  obtain ⟨T',hT',ht⟩ := project R hR sep hsm hb hf T hT hn hz
  let z : V := ⟨piece R e T,hz,T',ht⟩
  have huu : coord R (U z) = piece R e T := hu z
  refine ⟨U z,Set.mem_range_self z,T' * (U z)⁻¹,
    same_coord R sep T' (U z) (ht.trans huu.symm),fixed_coord R sep (U z) e ?_,?_⟩
  · intro i h
    rw [huu,piece,GRSingle.Root.Steps.constant,ite_eq_right h]
  rwa [inv_mul_cancel_right]
end ULevel
end
end

section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction PIIntegral100.CQ
open scoped Classical Pointwise
namespace ULevel
variable {k F : Type} [Field k] [Field F] {n : ℕ}

/-- Dickson's lemma with a bounded set of actual shifts, not just their cost vectors. -/
theorem shifts {I D : Type} [Finite I] [AddGroup D] (b : I → ℤ) (w : I → D →+ ℤ) :
    ∃ L : Set D, L.Finite ∧ ∀ d : D, ∃ r ∈ L, ∀ i, 0 ≤ b i + w i d →
      0 ≤ w i (d-r) := by
  let f : D → I → ℕ := fun d i => (b i + w i d).toNat
  let M := {m | Minimal (· ∈ Set.range f) m}
  have hm : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain
    (setOfPred_minimal_antichain (· ∈ Set.range f))
  choose g hg using fun m : M => m.property.1
  have : Finite ↥M := hm
  refine ⟨Set.range g,Set.finite_range g,fun d => ?_⟩
  obtain ⟨m,hmd,hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE (Set.range f)).exists_le_minimal
    (Set.mem_range_self d)
  let u : M := ⟨m,hmin⟩
  refine ⟨g u,Set.mem_range_self u,fun i hi => ?_⟩
  have he : f (g u) i ≤ f d i := by rw [hg]; exact hmd i
  unfold f at he
  rw [map_sub]
  omega

theorem level_correction {w : ResearchSupport.Defs.Ramanujan.Place F} (C : CompactLevel F n)
    (hc : IsCompact (LocalIntegers w : Set (LocalField w)))
    (s : Fˣ) (L : Set (Fin n → ℤ)) (hL : L.Finite) :
    ∃ C' : CompactLevel F n, ∀ (b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v))
      (T : MatGroup n F) (t : Fin n → Fˣ),
      (∀ v, b v * atLocal v T * scaled w t v ∈ C.C v) →
      ∀ (e : Fin n → ℤ) (r : Fin n → ℤ), r ∈ L →
      let u := fun i => (t i)⁻¹ * s ^ (e i + r i)
      (atLocal w (torus u) ∈ integralGL (LocalIntegers w) n) → fits b w s e C' T := by
  have : Finite ↥L := hL
  let P (v : ResearchSupport.Defs.Ramanujan.Place F) : Set (MatGroup n (LocalField v)) :=
    ⋃ r : ↥L, {atLocal v (torus (power s (-r.val)))}
  have hp (v) : IsCompact (P v) := isCompact_iUnion fun _ => isCompact_singleton
  let W (v : ResearchSupport.Defs.Ramanujan.Place F) : Set (MatGroup n (LocalField v)) :=
    if v = w then C.C v * (integralGL (LocalIntegers v) n : Set _) * P v else C.C v
  have hw (v) : IsCompact (W v) := by
    unfold W
    split
    · subst v
      rw [← box_one]
      exact ((C.compact w).mul (compact_box _ hc _ one_ne_zero _)).mul (hp w)
    exact C.compact v
  have hi : ∀ᶠ v in cofinite, W v ⊆ integralGL (LocalIntegers v) n := by
    filter_upwards [C.integral,(Set.finite_singleton w).eventually_cofinite_notMem] with v h hv
    unfold W
    rw [ite_eq_right (show v ≠ w from hv)]
    exact h
  refine ⟨⟨W,hw,hi⟩,?_⟩
  intro b T t ht e r hr u hu v
  change _ ∈ W v
  by_cases h : v = w
  · subst v
    have h1 := ht w
    rw [scaled,ite_eq_left rfl] at h1
    have h2 : atLocal w (torus (power s (-r))) ∈ P w :=
      Set.mem_iUnion.mpr ⟨⟨r,hr⟩,rfl⟩
    have h3 := Set.mul_mem_mul (Set.mul_mem_mul h1 hu) h2
    have he : torus t * torus u * torus (power s (-r)) = torus (power s e) := by
      rw [torus_mul,torus_mul]
      apply congrArg torus
      funext i
      simp only [u,power,Pi.neg_apply,mul_inv_cancel_left,← zpow_add,add_neg_cancel_right]
    unfold W
    rw [ite_eq_left rfl,scaled,ite_eq_left rfl]
    rw [mul_assoc (b w * atLocal w T),mul_assoc (b w * atLocal w T),
      ← map_mul,← map_mul,he] at h3
    exact h3
  have h1 := ht v
  rw [scaled,ite_eq_right h] at h1
  unfold W
  rw [ite_eq_right h,scaled,ite_eq_right h]
  exact h1

variable (k) [Finite k] [Algebra k F]

def degrees (w : ResearchSupport.Defs.Ramanujan.Place F) (t : Fin n → Fˣ) := fun i => (Order.curve w k).ord (t i).val

theorem uniform (w : ResearchSupport.Defs.Ramanujan.Place F) : ∃ s : Fˣ, (Order.curve w k).ord s.val = 1 ∧
    (s⁻¹).val ∉ w.val := by
  obtain ⟨x,hx⟩ := (Order.curve w k).exists_ord_eq_one
  have hn : x ≠ 0 := by
    intro he
    rw [he,(Order.curve w k).ord_zero] at hx
    omega
  refine ⟨Units.mk0 x hn,hx,?_⟩
  intro h
  have h' : 0 ≤ (Order.curve w k).ord x⁻¹ := (Order.curve w k).ord_nonneg_of_mem h
  rw [AlgebraicCurve.Place.ord_inv,hx] at h'
  omega

theorem torus_integral (w : ResearchSupport.Defs.Ramanujan.Place F) (u : Fin n → Fˣ) (hu : ∀ i, (Order.curve w k).ord (u i).val = 0) :
    atLocal w (torus u) ∈ integralGL (LocalIntegers w) n := by
  have h (t : Fin n → Fˣ) (ht : ∀ i, (Order.curve w k).ord (t i).val = 0) :
      ∀ i j, (atLocal w (torus t)).val i j ∈ LocalIntegers w := by
    intro i j
    change embedLocal w ((torus t).val i j) ∈ _
    rw [torus_val,Matrix.diagonal_apply]
    apply embed_mem
    split
    · exact (Order.curve w k).mem_toValuationSubring_of_ord_nonneg (ht i).ge
    exact zero_mem _
  refine ⟨h u hu,?_⟩
  rw [← map_inv,torus_inv]
  exact h _ (fun i => by rw [Units.val_inv_eq_inv_val,AlgebraicCurve.Place.ord_inv,hu,neg_zero])

theorem diagonal_adjust (w : ResearchSupport.Defs.Ramanujan.Place F) (t : Fin n → Fˣ) (s : Fˣ)
    (hs : (Order.curve w k).ord s.val = 1) (r : Fin n → ℤ) :
    atLocal w (torus (fun i => (t i)⁻¹ * s ^ ((degrees k w t - r) i + r i))) ∈
    integralGL (LocalIntegers w) n := by
  apply torus_integral k
  intro i
  rw [Pi.sub_apply,sub_add_cancel,Units.val_mul,AlgebraicCurve.Place.ord_mul
    (Order.curve w k) ((t i)⁻¹).ne_zero (s ^ degrees k w t i).ne_zero,
    Units.val_inv_eq_inv_val,AlgebraicCurve.Place.ord_inv,
    Units.val_zpow_eq_zpow_val,AlgebraicCurve.Place.ord_zpow,hs,mul_one]
  exact neg_add_cancel _

end ULevel
end
end

section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction PIIntegral100.CQ
open scoped Classical Pointwise
namespace ULevel
variable {k F : Type} [Field k] [Field F] {n : ℕ}

variable {H : GroupModel F n} {m : ℕ} {I : Type} [Fintype I] (R : Rep H m I)
variable (k) [Finite k] [Algebra k F] [AlgebraicCurve.IsCurveOver k F]

theorem initial_cover (hg : AlgebraicCurve.StichtenothGenusExists k F)
    (hc : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, IsCompact (LocalIntegers v : Set (LocalField v)))
    (w : ResearchSupport.Defs.Ramanujan.Place F) (s : Fˣ) (hs : (Order.curve w k).ord s.val = 1) :
    ∃ C' : CompactLevel F n, ∃ Z : Set (I → F), Z.Finite ∧
    ∀ b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v), (∀ v, b v ∈ H.localPoints v) →
      (∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) n) →
      ∃ (e : Fin n → ℤ) (T : MatGroup n F), fits b w s e C' T ∧
        (∀ i, coord R T i ≠ 0 → 0 ≤ weight (R.exponent i) e) ∧ piece R e T ∈ Z := by
  obtain ⟨C,hC⟩ := reduce hg hc w n
  let A (j : I) (v : ResearchSupport.Defs.Ramanujan.Place F) := localValue (R.p j) v '' C.C v
  have hA (j v) : IsCompact (A j v) := (C.compact v).image (localValue_continuous _ _)
  have hI (j) : ∀ᶠ v in cofinite, A j v ⊆ LocalIntegers v := by
    filter_upwards [C.integral,localValue_integral (Scalar.almost k) (R.p j)] with v hv hw
    rintro _ ⟨x,hx,rfl⟩
    exact hw x (hv hx)
  choose budget W hW hbound using fun j => Scalar.windows k hg w (A j) (hA j) (hI j)
  obtain ⟨L,hL,hmin⟩ := shifts budget (fun i => weight (R.exponent i))
  obtain ⟨C',hC'⟩ := level_correction C (hc w) s L hL
  have : Finite ↥L := hL
  let B (i : I) := insert (0 : F) (⋃ r : ↥L,
    W i (budget i + weight (R.exponent i) r.val).toNat)
  have hB (i) : (B i).Finite :=
    (Set.finite_iUnion (fun _ => hW i _)).insert _
  refine ⟨C',{z | ∀ i, z i ∈ B i},Set.Finite.pi' hB,?_⟩
  intro b hb hb'
  obtain ⟨T,t,ht⟩ := hC b hb'
  have bound (i : I) (hn : coord R T i ≠ 0) :
      0 ≤ budget i + weight (R.exponent i) (degrees k w t) ∧
      coord R T i ∈ W i (budget i + weight (R.exponent i) (degrees k w t)).toNat := by
    have ha (v : ResearchSupport.Defs.Ramanujan.Place F) (h : v ≠ w) : embedLocal v (coord R T i) ∈ A i v := by
      refine ⟨_,ht v,?_⟩
      rw [coord_full R w v _ (hb v),ite_eq_right h]
    let z : (LocalField w)ˣ := Units.map (Order.emb w) (character (R.exponent i) t)
    have hz : z.val * embedLocal w (coord R T i) ∈ A i w := by
      refine ⟨_,ht w,?_⟩
      rw [coord_full R w w _ (hb w),ite_eq_left rfl,map_mul]
      rfl
    have h := hbound i _ hn ha z hz
    unfold z at h
    rw [char_order] at h
    exact h
  obtain ⟨r,hr,hm⟩ := hmin (degrees k w t)
  refine ⟨degrees k w t-r,T,hC' b T t ht _ r hr (diagonal_adjust k w t s hs r),
    fun i hn => hm _ (bound i hn).1,?_⟩
  intro i
  rw [piece,GRSingle.Root.Steps.constant]
  split
  · rename_i he
    by_cases hn : coord R T i = 0
    · rw [hn]; exact Set.mem_insert _ _
    have h := (bound i hn).2
    rw [map_sub,sub_eq_zero] at he
    rw [he] at h
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨r,hr⟩,h⟩)
  exact Set.mem_insert _ _

def boundedCosets (G : GroupModel F n) (w : ResearchSupport.Defs.Ramanujan.Place F) (s : Fˣ) : Prop :=
  ∃ C : CompactLevel F n, ∃ L : Set (MatGroup n F), L.Finite ∧
    ∀ b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v), (∀ v, b v ∈ G.localPoints v) →
      (∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) n) →
      ∃ U ∈ L, ∃ a ∈ G.points F, ∃ e : Fin n → ℤ,
      (∀ t : (AlgebraicClosure F)ˣ, base U * torus (power t e) * (base U)⁻¹ ∈ G.geom) ∧
      fits b w s e C (a*U)

theorem from_family [Infinite F] (hR : ExactWeights R)
    (sep : ∀ x y : MatGroup n (AlgebraicClosure F),
      (∀ i, test (R.p i) x = test (R.p i) y) → x⁻¹*y ∈ H.geom)
    (hsm : R.steps.Smooth (Locus (R.tests sep)))
    (hg : AlgebraicCurve.StichtenothGenusExists k F)
    (hc : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, IsCompact (LocalIntegers v : Set (LocalField v)))
    (w : ResearchSupport.Defs.Ramanujan.Place F) (s : Fˣ) (hs : (Order.curve w k).ord s.val = 1) :
    boundedCosets H w s := by
  obtain ⟨C,Z,hZ,hC⟩ := initial_cover k R hg hc w s hs
  obtain ⟨C',L,hL,h⟩ := reduce_coord R hR sep hsm w s C (Scalar.almost k) Z hZ
  refine ⟨C',L,hL,fun b hb hb' => ?_⟩
  obtain ⟨e,T,hT,hn,hz⟩ := hC b hb hb'
  obtain ⟨U,hU,a,ha,hf,hfit⟩ := h b hb e T hT hn hz
  exact ⟨U,hU,a,ha,e,hf,hfit⟩

end ULevel
end

noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction PIIntegral100.CQ
open scoped Classical
namespace ULevel
set_option maxHeartbeats 1100000 in
theorem field_cover (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] {n : ℕ}
    (H : GroupModel F n) (hr : GeomReductive H.geom) :
    ∃ w : ResearchSupport.Defs.Ramanujan.Place F, ∃ s : Fˣ, (s⁻¹).val ∉ w.val ∧ boundedCosets H w s := by
  let i := (algebraMap F (AlgebraicClosure F)).comp
    ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k)))
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have : CharP (AlgebraicClosure F) (ringChar k) :=
    charP_of_injective_ringHom i.injective _
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Infinite (RatFunc k) := Infinite.of_injective _ (RatFunc.algebraMap_injective k)
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc k) F).injective
  obtain ⟨t,ht,hf,hs⟩ := Parameter.coordinate k F
  obtain ⟨w⟩ := Parameter.exists_place_of_coordinate k F t ht hf hs
  have := AlgebraicCurve.isCurveOver_of_transcendental ht hf hs
  have hg := genusFromParameter (Order.curve w k) t ht hf hs
  obtain ⟨s,hs',hs₀⟩ := uniform k w
  obtain ⟨m,I,fi,R,hR,sep,hsm⟩ := PIIntegral100.CQ.Seal.exact_rep (ringChar k) H hr
  exact ⟨w,s,hs₀,from_family k R hR sep hsm hg (InnerFormsIntegral100.integers_compact k) w s hs'⟩

end ULevel
end
end
