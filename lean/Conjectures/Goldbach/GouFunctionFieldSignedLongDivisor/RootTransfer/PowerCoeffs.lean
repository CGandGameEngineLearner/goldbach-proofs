import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.Rotation
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.Enlarged
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.RootAction

/-!
# The coefficient map for the p-th powers of roots

A product of p rotated copies gives an explicit integral polynomial.
In the coefficient of X^(ip) the weight is invariant under translation
of the p labels. The constant word is the term v_i^p.
-/

noncomputable section
open scoped Classical BigOperators
open Finset Polynomial

namespace RootTransfer

variable {p n : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def countDeg (u : ZMod p → Fin (n+1)) : ℕ := ∑ a, (u a).val

def phase (z : R) (u : ZMod p → Fin (n+1)) : R := ∏ a, rho z a ^ (u a).val

def summand (z : R) (v : Fin n → R) (i : Fin n) (u : ZMod p → Fin (n+1)) : R :=
  if countDeg u = i.val * p then phase z u * ∏ a, fullCoeff v (u a).val else 0

def phi (p : ℕ) [Fact p.Prime] (z : R) (v : Fin n → R) (i : Fin n) : R :=
  ∑ u : ZMod p → Fin (n+1), summand z v i u

theorem map_phi (f : R →+* S) (z : R) (v : Fin n → R) (i : Fin n) :
    f (phi p z v i) = phi p (f z) (f ∘ v) i := by
  simp [phi,summand,apply_ite f,phase,rho,map_fullCoeff]

theorem phase_turn {z : R} (hz : IsPrimitiveRoot z p)
    (u : ZMod p → Fin (n+1)) {r : ℕ} (hu : countDeg u = r*p) (a : ZMod p) :
    phase z (turn u a) = phase z u := by
  have hde : countDeg (turn u a) = countDeg u :=
    Equiv.sum_comp (Equiv.addLeft a) (fun b => (u b).val)
  have hp : rho z a ^ countDeg (turn u a) = 1 := by
    rw [hde,hu,mul_comm,pow_mul,rho_pow hz,one_pow]
  calc
    _ = rho z a ^ countDeg (turn u a) * phase z (turn u a) := by rw [hp,one_mul]
    _ = ∏ b, rho z (a+b) ^ (u (a+b)).val := by
      rw [countDeg,← Finset.prod_pow_eq_pow_sum,phase,← prod_mul_distrib]
      exact prod_congr rfl fun b _ => by rw [rho_add hz,mul_pow]; rfl
    _ = _ := Equiv.prod_comp (Equiv.addLeft a) (fun b => rho z b ^ (u b).val)

theorem summand_turn {z : R} (hz : IsPrimitiveRoot z p)
    (v : Fin n → R) (i : Fin n) (u : ZMod p → Fin (n+1)) (a : ZMod p) :
    summand z v i (turn u a) = summand z v i u := by
  have hde : countDeg (turn u a) = countDeg u :=
    Equiv.sum_comp (Equiv.addLeft a) (fun b => (u b).val)
  rw [summand,summand,hde]
  split
  · rename_i h
    rw [phase_turn hz u h]
    exact congrArg (_ * ·) (Equiv.prod_comp (Equiv.addLeft a) (fun b => fullCoeff v (u b).val))
  · rfl

theorem phi_decompose {z : R} (hz : IsPrimitiveRoot z p) (ho : p ≠ 2)
    (v : Fin n → R) (i : Fin n) :
    ∃ T : Finset (ZMod p → Fin (n+1)),
      phi p z v i = v i ^ p + (p:R) * ∑ u ∈ T, summand z v i u := by
  obtain ⟨T,hT⟩ := split_words p (Fin (n+1)) R
  refine ⟨T,?_⟩
  rw [phi,hT _ (summand_turn hz v i),Finset.sum_eq_single_of_mem i.castSucc (mem_univ _)]
  · simp [summand,countDeg,phase,Finset.prod_pow,rho_prod hz ho,ZMod.card,
      fullCoeff,i.isLt,mul_comm p]
  · intro j _ hj
    have hne : p * j.val ≠ i.val * p := by
      rw [mul_comm i.val]
      exact fun he => hj (Fin.ext (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos he))
    simp [summand,countDeg,ZMod.card,hne]

variable {K : Type} [Field K]

theorem rho_factor {z : K} (hz : IsPrimitiveRoot z p) (y : K) :
    (∏ a : ZMod p, (X - C (rho z a * y))) = X ^ p - C (y ^ p) := by
  have hp := (Fact.out : p.Prime).pos
  by_cases h : y = 0
  · simp [h,ZMod.card,hp.ne']
  have hin : Function.Injective (fun a : ZMod p => rho z a * y) := by
    intro a b he
    exact ZMod.val_injective p (hz.pow_inj a.val_lt b.val_lt (mul_right_cancel₀ h he))
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (monic_X_pow_sub_C _ hp.ne')
  · apply Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hin).set_pairwise _)
    intro a _
    rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_C,eval_pow,eval_X,mul_pow,rho_pow hz,one_mul,sub_self]
  · rw [natDegree_X_pow_sub_C,natDegree_prod_of_monic _ _ (by intros; exact monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,Finset.sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one,le_refl]

theorem rho_one {z : K} (hz : IsPrimitiveRoot z p) (ho : p ≠ 2) (y : K) :
    (∏ a : ZMod p, (C (rho z a) * X - C y)) = X ^ p - C (y ^ p) := by
  have he (a : ZMod p) : C (rho z a) * X - C y =
      C (rho z a) * (X - C (rho z (-a) * y)) := by
    rw [mul_sub,← map_mul,← mul_assoc,← rho_add hz,add_neg_cancel,rho_zero,one_mul]
  simp_rw [he]
  rw [prod_mul_distrib,← map_prod,rho_prod hz ho,map_one,one_mul]
  exact (Equiv.prod_comp (Equiv.neg (ZMod p)) (fun a => X - C (rho z a * y))).trans
    (rho_factor hz y)

theorem rho_roots {z : K} (hz : IsPrimitiveRoot z p) (ho : p ≠ 2) (v : Fin n → K) :
    (∏ a : ZMod p, (rootPoly v).comp (C (rho z a) * X)) =
      (rootPoly (fun i => v i ^ p)).comp (X ^ p) := by
  simp only [rootPoly,Polynomial.prod_comp,sub_comp,X_comp,C_comp]
  rw [Finset.prod_comm]
  exact prod_congr rfl fun i _ => rho_one hz ho _

theorem monic_rotate (v : Fin n → K) (y : K) :
    (monicPoly v).comp (C y * X) =
      ∑ i : Fin (n+1), C (y^i.val * fullCoeff v i.val) * X^i.val := by
  have ha : monicPoly v = ∑ i : Fin (n+1), C (fullCoeff v i.val) * X^i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i => C (fullCoeff v i) * X^i)]
    simp_rw [← fullCoeff_monicPoly]
    exact as_sum_range_C_mul_X_pow' _ (by rw [(monicPoly_deg v).natDegree_eq]; omega)
  rw [ha,Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,← mul_assoc,← map_mul,mul_comm (fullCoeff v i.val)]

theorem phi_rotate (z : K) (v : Fin n → K) (i : Fin n) :
    phi p z v i =
      (∏ a : ZMod p, (monicPoly v).comp (C (rho z a) * X)).coeff (i.val * p) := by
  simp_rw [monic_rotate]
  rw [Fintype.prod_sum,finsetSum_coeff,phi]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_mul_distrib,← map_prod,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    coeff_C_mul_X_pow,summand,phase,countDeg]
  simp only [eq_comm]

theorem phi_roots {z : K} (hz : IsPrimitiveRoot z p) (ho : p ≠ 2) (v : Fin n → K) :
    phi p z (vecOf n (rootPoly v)) = vecOf n (rootPoly (fun i => v i ^ p)) := by
  funext i
  rw [phi_rotate,monicPoly_vecOf (rootPoly_deg v),rho_roots hz ho,
    ← expand_eq_comp_X_pow,coeff_expand_mul (Fact.out : p.Prime).pos]
  rfl

end RootTransfer
