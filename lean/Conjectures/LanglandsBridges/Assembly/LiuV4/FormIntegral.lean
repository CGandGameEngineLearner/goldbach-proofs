import Conjectures.LanglandsBridges.Assembly.LiuV4.FormChart
namespace LiuGlobalTransfer.Form
open TMA Filter MvPolynomial
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 4000000
variable {F E I J : Type} [Field F] [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

def Integral (e : B F →+* E) (O : ValuationSubring E) (f : Code I J (B F)) :=
  ∀ z m, m ∈ (f z).support → e ((f z).coeff m) ∈ O

theorem integralAlmost (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (V : Place F → ValuationSubring (B F)) (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    (f : Code I J (B F)) : ∀ᶠ v in cofinite, Integral (coeV (V v)) (O (V v)) f := by
  unfold Integral
  refine eventually_all.mpr fun z => (eventually_all_finite (f z).support.finite_toSet).mpr fun m _ => ?_
  let A : M (Fin 1) (B F) := Matrix.of fun _ _ => (f z).coeff m
  filter_upwards [eReg k V hv A] with v h
  exact h 0 0

theorem pairCoord (W : ValuationSubring E) (x : U I E) :
    intPair W x ↔ ∀ i, ICv.coord x i ∈ W := by
  constructor
  · rintro ⟨h,k⟩ ⟨s,i,j⟩
    cases s
    · exact k i j
    · exact h i j
  · intro h
    exact ⟨fun i j => h (true,i,j),fun i j => h (false,i,j)⟩

theorem integralImage (e : B F →+* E) (W : ValuationSubring E) (f : Code I J (B F))
    (hf : Integral e W f) (x : U I E) (y : U J E)
    (he : ICv.coord y = run e f x) (hx : intPair W x) : intPair W y := by
  apply (pairCoord W y).mpr
  intro i
  rw [he,run,coe_eval₂Hom,eval₂_eq]
  exact sum_mem fun m hm => mul_mem (hf i m hm)
    (prod_mem fun z _ => pow_mem ((pairCoord W x).mp hx z) _)

theorem intConj (W : ValuationSubring E) (j x : U I E) (hj : intPair W j) :
    intPair W (j*x*j⁻¹) ↔ intPair W x := by
  have h {a b : U I E} (ha : intPair W a) (hb : intPair W b) : intPair W (a*b) :=
    by
      have m {x y : M I E} (hx : reg W x) (hy : reg W y) : reg W (x*y) := by
        intro i j
        rw [Matrix.mul_apply]
        exact sum_mem fun t _ => mul_mem (hx i t) (hy t j)
      exact ⟨m ha.1 hb.1,m hb.2 ha.2⟩
  have hi : intPair W j⁻¹ := ⟨hj.2,hj.1⟩
  refine ⟨fun hx => ?_,fun hx => h (h hj hx) hi⟩
  simpa [mul_assoc] using h hi (h hx hj)
end LiuGlobalTransfer.Form
