import Conjectures.LanglandsBridges.Assembly.LeviPeriodLaw
namespace LiuEisenstein
set_option maxHeartbeats 1800000

theorem uniformShift {S R T W Y : Type}
    [CommRing R] [Algebra ℂ R] [Algebra (MvPolynomial S ℂ) R]
    [IsScalarTower ℂ (MvPolynomial S ℂ) R]
    [CommRing T] [Algebra (MvPolynomial S ℂ) T] [Group W] [Finite W] [MulSemiringAction W T]
    [SMulCommClass W (MvPolynomial S ℂ) T] [Algebra.IsInvariant (MvPolynomial S ℂ) T W]
    (inc : R →ₐ[MvPolynomial S ℂ] T) (hi : Function.Injective inc)
    (ρ : R →ₐ[ℂ] Module.End ℂ (Y → ℂ)) (r : R) :
    ∃ (n : ℕ) (a : Fin n → MvPolynomial S ℂ), 0 < n ∧
      ∀ (c : S → ℂ) (g : Y → ℂ),
      (∀ j, ρ (algebraMap (MvPolynomial S ℂ) R (MvPolynomial.X j)) g = c j • g) →
      ρ (r^n) g = ∑ i, MvPolynomial.aeval c (a i) • ρ (r^i.val) g := by
  classical
  have hr : IsIntegral (MvPolynomial S ℂ) r :=
    (isIntegral_algHom_iff inc hi).mp
      (Algebra.IsInvariant.isIntegral (MvPolynomial S ℂ) T W |>.isIntegral _)
  let n := (minpoly (MvPolynomial S ℂ) r).natDegree + 1
  have mem : r^n ∈ Submodule.span (MvPolynomial S ℂ) (Set.range fun i : Fin n => r ^ i.val) := by
    have h := hr.mem_span_pow (y := r ^ n) ⟨Polynomial.X ^ n, by simp⟩
    refine Submodule.span_mono ?_ h
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castSucc,rfl⟩
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp mem
  refine ⟨n,a,Nat.succ_pos _,?_⟩
  intro c g he
  have eval (p : MvPolynomial S ℂ) :
      ρ (algebraMap (MvPolynomial S ℂ) R p) g = MvPolynomial.aeval c p • g := by
    induction p using MvPolynomial.induction_on with
    | C t =>
      have eq : algebraMap (MvPolynomial S ℂ) R (MvPolynomial.C t) = algebraMap ℂ R t :=
        (IsScalarTower.algebraMap_apply ℂ (MvPolynomial S ℂ) R t).symm
      rw [eq,AlgHom.commutes,MvPolynomial.aeval_C]
      rfl
    | add p q hp hq => rw [map_add,map_add,map_add,LinearMap.add_apply,hp,hq,add_smul]
    | mul_X p j hp =>
      rw [map_mul,map_mul,map_mul,mul_apply_eq_comp,he,map_smul,hp,smul_smul,
        MvPolynomial.aeval_X,mul_comm (c j)]
  rw [← ha,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def,mul_comm,map_mul,mul_apply_eq_comp,eval,map_smul]

#print axioms uniformShift
end LiuEisenstein
