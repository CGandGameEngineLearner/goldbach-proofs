import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation

/- Polynomial numerators in the basis of powers of the second coordinate.
The clearing of denominators is adapted from CurveData.genYZ_minpoly_deg_L
in ModelProjectionEquation.GenericBirational, Apache 2.0. -/

open MvPolynomial IntermediateField
open Conjectures.CenterManuscripts.ModelProjectionEquation

noncomputable section
namespace Nodal

variable {L M : Type} [Field L] [Field M] [Algebra L M]
variable {y z h : M} {n : ℕ}

abbrev plane (p : Polynomial (Polynomial L)) := Polynomial.Bivariate.equivMvPolynomial L p

set_option maxHeartbeats 1000000 in
lemma exists_numerator [FiniteDimensional L⟮y⟯ M] (hy : Transcendental L y)
    (hn : Module.finrank L⟮y⟯ M = n) (top : L⟮y,z⟯ = ⊤) (h : M) :
    ∃ (d : Polynomial L) (p : Polynomial (Polynomial L)), d ≠ 0 ∧
      p.natDegree < n ∧ aeval ![y,z] (plane p) = Polynomial.aeval y d * h := by
  let E := L⟮y⟯
  have hi : IsIntegral E z := (Algebra.IsIntegral.of_finite E M).isIntegral z
  have hgen : E⟮z⟯ = ⊤ := by
    rw [eq_top_iff]
    intro w _
    exact mem_adjoin_of_mem_adjoin_pair y z w (top.symm ▸ IntermediateField.mem_top)
  let B := PowerBasis.ofAdjoinSimpleEqTop hi hgen
  obtain ⟨q, hq, eq⟩ := B.exists_eq_aeval h
  rw [← B.finrank] at hq
  change q.natDegree < Module.finrank L⟮y⟯ M at hq
  rw [hn] at hq
  rw [show B.gen = z from PowerBasis.ofAdjoinSimpleEqTop_gen hi hgen] at eq
  let e : RatFunc L ≃ₐ[L] E := RatFunc.algEquivOfTranscendental y hy
  let r := q.map e.symm.toRingHom
  let p := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial L)) r
  obtain ⟨d, hd, he⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial L)) r
  change p.map (algebraMap (Polynomial L) (RatFunc L)) = d • r at he
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at he
  refine ⟨d,p,mem_nonZeroDivisors_iff_ne_zero.mp hd,?_,?_⟩
  · have h1 := Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective (Polynomial L) (RatFunc L)) p
    rw [he,Polynomial.natDegree_C_mul
      (IsLocalization.map_units (RatFunc L) ⟨d,hd⟩).ne_zero] at h1
    rw [← h1]
    exact lt_of_le_of_lt Polynomial.natDegree_map_le hq
  · have back : r.map e.toRingHom = q := by
      simp only [r, Polynomial.map_map]
      have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id E := by ext x; simp
      rw [hid,Polynomial.map_id]
    rw [plane,bv_aeval,ratFunc_aeval_comp y hy,← Polynomial.map_map,← Polynomial.map_map,
      he,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_C,back,
      Polynomial.aeval_mul,Polynomial.aeval_C,Polynomial.aeval_map_algebraMap,← eq]
    exact congrArg (· * h) (DFunLike.congr_fun (ratFunc_aeval_comp y hy).symm d)

def onLine (p : Polynomial (Polynomial L)) (a : L) := p.map (Polynomial.evalRingHom a)

def vert (q : Polynomial L) := q.map (Polynomial.C : L →+* Polynomial L)

lemma line_factor (p : Polynomial (Polynomial L)) (a : L) :
    Polynomial.C (Polynomial.X - Polynomial.C a) ∣ p - vert (onLine p a) := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.coeff_sub, Polynomial.eval_sub,
    vert, Polynomial.coeff_map, Polynomial.eval_C, onLine, Polynomial.coeff_map]
  exact sub_self _

lemma vert_eval (q : Polynomial L) (y z : M) :
    aeval ![y,z] (plane (vert q)) = Polynomial.aeval z q := by
  rw [plane,bv_aeval,vert,Polynomial.map_map]
  have he : (Polynomial.aeval y : Polynomial L →ₐ[L] M).toRingHom.comp Polynomial.C =
      algebraMap L M := by ext a; exact Polynomial.aeval_C y a
  rw [he,Polynomial.aeval_map_algebraMap]

lemma line_eval (p : Polynomial (Polynomial L)) (a b : L) :
    aeval ![a,b] (plane p) = (onLine p a).eval b := by
  rw [plane,bv_aeval,Polynomial.coe_aeval_eq_eval,AlgHom.toRingHom_eq_coe,Polynomial.coe_aeval_eq_evalRingHom]
  rfl

lemma line_deriv (p : Polynomial (Polynomial L)) (a b : L) :
    aeval ![a,b] (pderiv 1 (plane p)) = (onLine p a).derivative.eval b := by
  induction p using Polynomial.induction_on with
  | C c =>
    have hp : pderiv 1 (plane (Polynomial.C c)) = 0 := by
      induction c using Polynomial.induction_on with
      | C c => simp [plane]
      | add p q h₁ h₂ => simp only [map_add,plane] at *; rw [h₁,h₂,add_zero]
      | monomial n c hp =>
        rw [pow_succ,← mul_assoc,plane,map_mul,map_mul,Polynomial.Bivariate.equivMvPolynomial_C_X,pderiv_mul,
          pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),hp]
        simp
    simp [hp,onLine]
  | add p q h₁ h₂ =>
    simp only [plane,onLine,map_add,Polynomial.map_add,Polynomial.eval_add] at *
    rw [h₁,h₂]
  | monomial n c hp =>
    rw [pow_succ,← mul_assoc]
    generalize Polynomial.C c * Polynomial.X ^ n = r at *
    simp only [plane,onLine,map_mul,Polynomial.Bivariate.equivMvPolynomial_X,pderiv_mul,
      pderiv_X_self, map_add, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_one, Polynomial.map_mul, Polynomial.map_X, Polynomial.derivative_mul,
      Polynomial.derivative_X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X] at *
    rw [hp, line_eval]; rfl

lemma remove_factor {p : Polynomial (Polynomial L)} {d : Polynomial L} {a : L} (hd : d ≠ 0)
    (hy : Transcendental L y) (hp : p.natDegree < n)
    (he : aeval ![y,z] (plane p) = Polynomial.aeval y d * h)
    (ha : d.eval a = 0) (hz : onLine p a = 0) :
    ∃ (d' : Polynomial L) (p' : Polynomial (Polynomial L)), d' ≠ 0 ∧
      p'.natDegree < n ∧ aeval ![y,z] (plane p') = Polynomial.aeval y d' * h ∧
      d'.natDegree < d.natDegree := by
  obtain ⟨d',hd'⟩ := Polynomial.dvd_iff_isRoot.mpr (show d.IsRoot a from ha)
  have hne : d' ≠ 0 := fun e => hd (by rw [hd',e,mul_zero])
  have hr := line_factor p a
  rw [hz,vert,Polynomial.map_zero,sub_zero] at hr
  obtain ⟨p',hp'⟩ := hr
  refine ⟨d',p',hne,?_,?_,?_⟩
  · rwa [hp',Polynomial.natDegree_C_mul (Polynomial.X_sub_C_ne_zero a)] at hp
  · rw [hd',hp',plane,map_mul,map_mul,bv_aeval,Polynomial.map_C,Polynomial.aeval_C,
      Polynomial.aeval_mul, mul_assoc] at he
    have hny : Polynomial.aeval y (Polynomial.X - Polynomial.C a) ≠ 0 := by
      rw [Polynomial.aeval_sub,Polynomial.aeval_X,Polynomial.aeval_C]
      exact sub_ne_zero.mpr fun e => hy (e ▸ isAlgebraic_algebraMap a)
    exact mul_left_cancel₀ hny he
  · rw [hd',Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hne,Polynomial.natDegree_X_sub_C]
    omega

theorem clear_roots [IsAlgClosed L] [FiniteDimensional L⟮y⟯ M] (hy : Transcendental L y)
    (hn : Module.finrank L⟮y⟯ M = n) (top : L⟮y,z⟯ = ⊤)
    (vanish : ∀ (p : Polynomial (Polynomial L)) (d : Polynomial L) (a : L),
      p.natDegree < n → d.eval a = 0 → aeval ![y,z] (plane p) = Polynomial.aeval y d * h →
      onLine p a = 0) :
    ∃ p : MvPolynomial (Fin 2) L, p.degreeOf 1 < n ∧ aeval ![y,z] p = h := by
  obtain ⟨d,p,hd,hp,he⟩ := exists_numerator hy hn top h
  induction d using WellFounded.induction (measure (fun d : Polynomial L => d.natDegree)).wf
      generalizing p with
  | h d ih =>
    by_cases hz : d.natDegree = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hz
      have hc := Polynomial.C_ne_zero.mp hd
      refine ⟨plane (Polynomial.C (Polynomial.C c⁻¹) * p),
        lt_of_le_of_lt (bv_degreeOf_1_le _) ?_, ?_⟩
      · rwa [Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hc))]
      · rw [plane,map_mul,Polynomial.Bivariate.equivMvPolynomial_C_C,map_mul,aeval_C,he,
          Polynomial.aeval_C,map_inv₀,inv_mul_cancel_left₀ ((map_ne_zero_iff _ (algebraMap L M).injective).mpr hc)]
    · obtain ⟨a,ha⟩ := IsAlgClosed.exists_root d
        (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hz)).ne'
      obtain ⟨d',p',hd',hp',he',hlt⟩ := remove_factor hd hy hp he ha (vanish p d a hp ha he)
      exact ih d' hlt p' hd' hp' he'

end Nodal
