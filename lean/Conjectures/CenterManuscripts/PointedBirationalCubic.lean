import Mathlib
import Conjectures.CenterManuscripts.PlaneHighDecision.ModelMap

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
Finitely Generated Subrings, §4, GFRIEND-Eunha-Yuju @ 53bd725dcc.
OurProof L-center-manuscripts-pointed-birational-cubic.

References in CGandGameEngineLearner/goldbach-proofs:
* @yuukiyuri-code, PlaneHighDecision, commit
  37e20861c068f83707d14ab8ba7bf8b13e16d30b. We use clear_denom and
  SimplePole.double_root and retain the isomorphism in the method of
  PlaneHighDecision.ModelMap.inverse_model.
* @carl-joseph-lee, FieldPoleCubicEmbedding, commit
  db762cb543b7040bd37c846a2612417d66cd2760. We use the singular slope
  idea of CubicOver.short. The smooth case uses the original curve.
  For a singular model we compute an integral change of variables using
  b₂, c₄ and c₆, and recover both original coordinates from one slope. -/

namespace BiCubic
open Conjectures.CenterManuscripts.PlaneHighAux
open WeierstrassCurve Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F]

lemma model (E : Affine K) (x y : F) (hx : Transcendental K x)
    (he : E.polynomial.eval₂ (aeval (R := K) x).toRingHom y = 0)
    (span : ∀ z : F, ∃ p q r : K[X], aeval x r ≠ 0 ∧
      z * aeval x r = aeval x p + aeval x q * y) :
    Nonempty (F ≃ₐ[K] E.FunctionField) := by
  let ev : E.CoordinateRing →ₐ[K] F := AdjoinRoot.liftAlgHom E.polynomial (aeval x) y he
  have evP (p : K[X]) : ev (algebraMap K[X] E.CoordinateRing p) = aeval x p :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have inj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero ev).mpr
    intro b hb
    by_contra hn
    obtain ⟨d,hd,r,hr⟩ := clear_denom E b hn
    exact hx ⟨d,hd,by rw [← evP,hr,map_mul,hb,zero_mul]⟩
  let evF : E.FunctionField →ₐ[K] F := IsFractionRing.liftAlgHom inj
  have lift (b : E.CoordinateRing) :
      evF (algebraMap E.CoordinateRing E.FunctionField b) = ev b :=
    IsFractionRing.lift_algebraMap (g := ev.toRingHom) inj b
  have mem (p : K[X]) : aeval x p ∈ evF.fieldRange :=
    ⟨_, (lift (algebraMap K[X] E.CoordinateRing p)).trans (evP p)⟩
  have my : y ∈ evF.fieldRange :=
    ⟨_, (lift (AdjoinRoot.root E.polynomial)).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)⟩
  have onto : evF.fieldRange = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨p,q,r,hr,hz⟩ := span z
    rw [(eq_div_iff hr).mpr hz]
    exact evF.fieldRange.div_mem
      (evF.fieldRange.add_mem (mem p) (evF.fieldRange.mul_mem (mem q) my)) (mem r)
  exact ⟨(AlgEquiv.ofBijective evF ⟨evF.injective,AlgHom.fieldRange_eq_top.mp onto⟩).symm⟩
end BiCubic

open Conjectures.CenterManuscripts.PlaneHighAux
open WeierstrassCurve Polynomial

theorem Conjectures.CenterManuscripts.PointedBirationalCubic : (by
  classical
  exact ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], ∀ x y : F, (Transcendental K x ∧ (∀ z : F, ∃ p q r : Polynomial K, Polynomial.aeval x r ≠ 0 ∧ z * Polynomial.aeval x r = Polynomial.aeval x p + Polynomial.aeval x q * y) ∧ ∃ a b c d e : K, y^2 + algebraMap K F a*x*y + algebraMap K F b*y = x^3 + algebraMap K F c*x^2 + algebraMap K F d*x + algebraMap K F e) → (Nonempty (F ≃ₐ[K] RatFunc K) ∨ ∃ E : WeierstrassCurve K, E.IsElliptic ∧ Nonempty (F ≃ₐ[K] E.toAffine.FunctionField))) := by
  intro K F _ _ _ _ _ _ _ x y h
  obtain ⟨hx,span,a,b,c,d,e,hxy⟩ := h
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let E : WeierstrassCurve K := ⟨a,c,b,d,e⟩
  by_cases hd : E.Δ = 0
  · left
    let f := algebraMap K F
    let u := 36*x + f (3*E.b₂)
    let v := 108*(2*y + f a*x + f b)
    let p := -27*E.c₄
    let q := -54*E.c₆
    have discr : 4*p^3 + 27*q^2 = 0 := by
      have e0 := E.c_relation
      rw [hd,mul_zero] at e0
      unfold p q
      linear_combination 78732 * e0
    have rel : v^2 = u^3 + f p * u + f q := by
      simp only [u,v,p,q,E,c₄,c₆,b₂,b₄,b₆,f,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
      linear_combination 46656 * hxy
    obtain ⟨r,pr,qr⟩ := SimplePole.double_root p q discr
    rw [pr,qr,map_mul,map_mul,map_neg,map_pow,map_pow,map_ofNat,map_ofNat] at rel
    have xform : x = (u - f (3*E.b₂))/f 36 := by
      simp only [u,map_ofNat]
      apply (eq_div_iff (by norm_num : (36 : F) ≠ 0)).mpr
      ring
    have nz : u - f r ≠ 0 := by
      intro h0
      have hux := sub_eq_zero.mp h0
      apply hx
      rw [xform,hux,div_eq_mul_inv,← map_inv₀]
      exact ((isAlgebraic_algebraMap r).sub (isAlgebraic_algebraMap _)).mul
        (isAlgebraic_algebraMap _)
    let t := v / (u - f r)
    have ut : u = t^2 - f (2*r) := by
      dsimp only [t]
      rw [map_mul,map_ofNat]
      field_simp
      linear_combination -rel
    have ht : Transcendental K t := by
      intro h
      apply hx
      rw [xform,ut,div_eq_mul_inv,← map_inv₀]
      exact (((h.pow 2).sub (isAlgebraic_algebraMap _)).sub
        (isAlgebraic_algebraMap _)).mul (isAlgebraic_algebraMap _)
    let S := IntermediateField.adjoin K ({t} : Set F)
    have mt : t ∈ S := IntermediateField.mem_adjoin_simple_self K t
    have mu : u ∈ S := by rw [ut]; exact S.sub_mem (pow_mem mt 2) (S.algebraMap_mem _)
    have mx : x ∈ S := by
      rw [xform]
      exact S.div_mem (S.sub_mem mu (S.algebraMap_mem _)) (S.algebraMap_mem _)
    have mv : v ∈ S := by
      rw [show v = t * (u - f r) from (div_mul_cancel₀ _ nz).symm]
      exact S.mul_mem mt (S.sub_mem mu (S.algebraMap_mem _))
    have my : y ∈ S := by
      have ey : y = (v / f 108 - f a * x - f b) / f 2 := by
        simp only [v,map_ofNat]
        ring
      rw [ey]
      exact S.div_mem (S.sub_mem (S.sub_mem (S.div_mem mv (S.algebraMap_mem _))
        (S.mul_mem (S.algebraMap_mem _) mx)) (S.algebraMap_mem _)) (S.algebraMap_mem _)
    have ms (s : K[X]) : aeval x s ∈ S := by
      have le : Algebra.adjoin K ({x} : Set F) ≤ S.toSubalgebra :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr mx)
      rw [Algebra.adjoin_singleton_eq_range_aeval] at le
      exact le ⟨s,rfl⟩
    have top : S = ⊤ := by
      apply top_unique
      intro z _
      obtain ⟨l,m,n,hn,hz⟩ := span z
      rw [(eq_div_iff hn).mpr hz]
      exact S.div_mem (S.add_mem (ms l) (S.mul_mem (ms m) my)) (ms n)
    exact ⟨((RatFunc.algEquivOfTranscendental t ht).trans
      ((IntermediateField.equivOfEq top).trans IntermediateField.topEquiv)).symm⟩
  · right
    refine ⟨E, ⟨isUnit_iff_ne_zero.mpr hd⟩, BiCubic.model E.toAffine x y hx ?_ span⟩
    simp only [E,Affine.polynomial,eval₂_sub,eval₂_add,eval₂_pow,eval₂_mul,
      eval₂_C,eval₂_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_add,map_mul,
      map_pow,aeval_X,aeval_C]
    linear_combination hxy
