import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Representations
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.InvariantCoordinates
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.ReductiveGroups
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Reduction

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/GeneralizedRamanujan/PureInnerClassFiniteness/ClosedOrbits.lean 45959f546c843424f74e7ba03a9698f7c2a7322f93c6f6ef7cde54ea39408689
Modifications for this proof: renamed the overlapping C3, PI or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
section PISeal

/-!
A finite closed embedding from regular functions on the group.

Start with a finite left-stable separating family q. Cover the orbit by
translates of a basic open and include coefficients of an invariant
partition of unity in a larger family u. A point of the closure of u
therefore maps to a genuine q-value. Each new coordinate on the fibre is
determined by a rational relation for a Frobenius power with denominator
nonzero at that q-value. Thus the enlarged orbit is closed.
-/
noncomputable section
open MvPolynomial ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction

namespace PIIntegral100.CQ.Seal
variable {K : Type} [Field K] {n : ℕ} {I J : Type}

def InClosure (q : MatG n K → I → K) (z : I → K) : Prop :=
  ∀ f : MvPolynomial I K, (∀ g, eval (q g) f = 0) → eval z f = 0

def Records (q : MatG n K → I → K) (f : MatG n K → K) : Prop :=
  ∃ P : MvPolynomial I K, ∀ g, f g = eval (q g) P

def Covered (q : MatG n K → I → K) (u : MatG n K → J → K) : Prop :=
  ∃ (m : ℕ) (P : Fin m → MvPolynomial I K) (Q : Fin m → MvPolynomial J K),
    (∀ g : MatG n K, ∑ i, eval (u g) (Q i) * eval (q g) (P i) = 1) ∧
    ∀ z : I → K, InClosure q z → (∃ i, eval z (P i) ≠ 0) → ∃ g, q g = z

def LocalRelation (p : ℕ) (q : MatG n K → I → K) (u : MatG n K → J → K) : Prop :=
  ∀ (j : J) (a : MatG n K), ∃ (r : ℕ) (R S : MvPolynomial I K),
    eval (q a) S ≠ 0 ∧ ∀ g, u g j ^ (p ^ r) * eval (q g) S = eval (q g) R

theorem project {q : MatG n K → I → K} {u : MatG n K → J → K}
    (hqu : ∀ i, Records u (fun g => q g i))
    (hc : Covered q u) (z : J → K) (hz : InClosure u z) :
    ∃ (a : MatG n K) (T : I → MvPolynomial J K),
      (∀ g i, q g i = eval (u g) (T i)) ∧ ∀ i, q a i = eval z (T i) := by
  choose T hT using hqu
  let π (x : J → K) (i : I) := eval x (T i)
  have hπ (g) : π (u g) = q g := funext fun i => (hT i g).symm
  have hz' : InClosure q (π z) := by
    intro f hf
    have h := hz (bind₁ T f)
    simp only [Norm.bind_eval] at h
    apply h
    intro g
    change eval (π (u g)) f = 0
    rw [hπ,hf]
  obtain ⟨m,P,Q,h1,h2⟩ := hc
  have hone : ∑ i, eval z (Q i) * eval (π z) (P i) = 1 := by
    let f := (∑ i, Q i * bind₁ T (P i)) - 1
    have h (x) : eval x f = (∑ i, eval x (Q i) * eval (π x) (P i)) - 1 := by
      simp only [f,map_sub,map_one,map_sum,map_mul,Norm.bind_eval,π]
    apply sub_eq_zero.mp
    rw [← h]
    apply hz
    intro g
    rw [h,hπ,h1,sub_self]
  have hn : ∃ i, eval (π z) (P i) ≠ 0 := by
    by_contra! he
    simp [he] at hone
  obtain ⟨a,ha⟩ := h2 (π z) hz' hn
  exact ⟨a,T,fun g i => hT i g,fun i => congrFun ha i⟩

theorem close (p : ℕ) [Fact p.Prime] [CharP K p]
    {q : MatG n K → I → K} {u : MatG n K → J → K}
    (hqu : ∀ i, Records u (fun g => q g i)) (hc : Covered q u)
    (hr : LocalRelation p q u) :
    ∀ z : J → K, InClosure u z → ∃ g, u g = z := by
  intro z hz
  obtain ⟨a,T,hT,ha⟩ := project hqu hc z hz
  refine ⟨a,funext fun j => ?_⟩
  obtain ⟨r,R,S,hS,h⟩ := hr j a
  have he : z j ^ (p ^ r) * eval (q a) S = eval (q a) R := by
    have hzero := hz (X j ^ (p ^ r) * bind₁ T S - bind₁ T R)
    have ht (g) : (fun i => eval (u g) (T i)) = q g := funext fun i => (hT g i).symm
    have ha' : (fun i => eval z (T i)) = q a := funext fun i => (ha i).symm
    simp only [map_sub,map_mul,map_pow,eval_X,Norm.bind_eval,ht,ha',sub_eq_zero] at hzero
    exact hzero h
  have hpow := mul_right_cancel₀ hS ((h a).trans he.symm)
  apply (iterateFrobenius K p r).injective
  simpa only [iterateFrobenius_def] using hpow

theorem distinguish [Fintype I] {H : Subgroup (MatG n K)} (hc : ZClosed H)
    {q : MatG n K → I → K} (hgen : FiberGenerated H q)
    (hst : ∀ a : MatG n K, ∀ i, ∃ c : I → K, ∀ g, q (a*g) i = ∑ j, c j * q g j)
    (x y : MatG n K) (h : ∀ i, q x i = q y i) : x⁻¹*y ∈ H := by
  have he : q (x⁻¹*y) = q 1 := by
    funext i
    obtain ⟨c,hc'⟩ := hst x⁻¹ i
    have e := hc' x
    rw [inv_mul_cancel] at e
    rw [hc',e]
    exact Finset.sum_congr rfl fun j _ => by rw [h]
  apply hc
  intro f hf
  obtain ⟨m,Q,P,hP,hQ⟩ := hgen f (fun h => hf h.val h.property)
  change eval (coord (x⁻¹*y)) f = 0
  rw [hQ,he]
  simp [hP]

end PIIntegral100.CQ.Seal
end

end PISeal

section PICombine

/-!
Pure inner finiteness for arbitrary quasi-split models over function fields.
Only geometric reductivity of the given matrix group is used at the
representation step. In particular, no chosen splitting field is needed.
-/
noncomputable section
open MvPolynomial ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction

namespace PIIntegral100.CQ.Seal
variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n}

variable {d : ℕ} {I : Type} [Fintype I]
def values (R : Rep H d I) (g : MatG n (AlgebraicClosure F)) (i : I) : (AlgebraicClosure F) := test (R.p i) g

theorem values_regular (R : Rep H d I) (i : I) :
    RegOn coord (fun g => values R g i) := by
  refine ⟨MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (R.p i), fun x => ?_⟩
  rw [← MvPolynomial.eval₂_eq_eval_map]
  rfl

theorem values_fixed (R : Rep H d I) (g : MatG n (AlgebraicClosure F)) (h : H.geom) :
    values R (g*h.val) = values R g :=
  funext fun i => R.invariant i (AlgebraicClosure F) g h.val h.property

theorem values_nested {e : ℕ} {J : Type} [Fintype J] (R : Rep H d I)
    (S : Rep H e J) (he : d ≤ e) (i : I) :
    Records (values S) (fun g => values R g i) := by
  obtain ⟨c,hc⟩ := S.test_spans (AlgebraicClosure F) _ (R.invariant i) ((R.bounded i).trans he)
  refine ⟨∑ j, C (c j) * X j, fun g => ?_⟩
  simpa only [map_sum,map_mul,eval_C,eval_X,values] using hc g

theorem family_generates [Infinite F] (H : GroupModel F n)
    (hl : PLift (fun h : H.geom => coord h.val)) :
    ∃ d : ℕ, ∀ e, d ≤ e → ∀ (I : Type) [Fintype I] (R : Rep H e I),
      FiberGenerated H.geom (values R) := by
  obtain ⟨m,P,hP,hzero,hgen⟩ := invariant_span H.geom hl
  obtain ⟨D,hD⟩ := geometric_family H P hP
  refine ⟨D,?_⟩
  intro e he I _ R
  obtain ⟨A,hA⟩ := hD e he I R
  intro p hp
  obtain ⟨Q,hQ⟩ := hgen p hp
  refine ⟨m,Q,A,fun i => (hA i 1).symm.trans (hzero i),fun g => ?_⟩
  rw [hQ]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (hA i g)

theorem extend_family [Infinite F] (p : ℕ) [Fact p.Prime] [CharP (AlgebraicClosure F) p]
    (hl : PLift (fun h : H.geom => coord h.val))
    (hc : ZClosed H.geom) (R : Rep H d I) (hg : FiberGenerated H.geom (values R)) :
    ∃ (e : ℕ) (_ : d ≤ e) (J : Type) (_ : Fintype J) (S : Rep H e J),
      ∀ z, InClosure (values S) z → ∃ g, values S g = z := by
  have sep := distinguish hc hg R.stable
  obtain ⟨m,P,Q,hQ,hunit,hcover⟩ :=
    orbit_cover H.geom hl (values R) (values_regular R) (values_fixed R) R.stable
  obtain ⟨D,hD⟩ := geometric_family H Q hQ
  let e := max d D
  obtain ⟨J,fi,⟨S⟩⟩ := exists_rep H e
  obtain ⟨A,hA⟩ := hD e (le_max_right d D) J S
  have cov : Covered (values R) (values S) := by
    refine ⟨m,P,A,fun g => ?_,hcover⟩
    have h := hunit g
    simp only [hA] at h
    exact h
  refine ⟨e,le_max_left d D,J,fi,S,close p (values_nested R S (le_max_left d D)) cov ?_⟩
  intro j a
  refine at_denominator p (values R) (values_regular R) R.stable _
    (values_regular S j) ?_ a
  intro x y h
  have hm := sep x y (congrFun h)
  have hval := values_fixed S x ⟨x⁻¹*y,hm⟩
  change values S (x*(x⁻¹*y)) = values S x at hval
  rw [mul_inv_cancel_left] at hval
  exact congrFun hval.symm j

theorem has_representation [Infinite F] (p : ℕ) [Fact p.Prime] [CharP (AlgebraicClosure F) p]
    (H : GroupModel F n) (hr : GeomReductive H.geom) : HasRepresentation H := by
  have hl := SS.plift p H.geom hr
  obtain ⟨d,hd⟩ := family_generates H hl
  obtain ⟨J,fj,⟨T⟩⟩ := exists_rep H d
  obtain ⟨e,he,I,fi,R,hclosed⟩ := extend_family p hl hr.1 T (hd d le_rfl J T)
  have hg := hd e he I R
  have hs := distinguish hr.1 hg R.stable
  have sm := R.smooth hr.2.1 hr.1 hs hg hclosed
  exact ⟨I,PIIntegral100.CQ.Root n,fi,inferInstance,R.tests hs,⟨R.representation hs sm⟩⟩

end PIIntegral100.CQ.Seal
end

end PICombine
