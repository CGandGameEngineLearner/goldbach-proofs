import Mathlib
namespace V1Assembly
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

theorem separateExponents (d : I → ℤ) (e : J → ℤ)
    (hd : Function.Injective d) (he : Function.Injective e) :
    ∃ N : ℤ, Function.Injective (fun a : I × J => d a.1 + N * e a.2) := by
  let bad := fun a b : I × J => {N : ℤ | a ≠ b ∧ d a.1 + N * e a.2 = d b.1 + N * e b.2}
  have hf (a b : I × J) : (bad a b).Finite := by
    apply Set.Subsingleton.finite
    rintro m ⟨hne,hm⟩ n ⟨_,hn⟩
    by_cases h : e a.2 = e b.2
    · rw [h] at hm
      exact (hne (Prod.ext (hd (add_right_cancel hm)) (he h))).elim
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [mul_sub,mul_sub]
    linarith
  obtain ⟨N,hN⟩ := (Set.finite_iUnion fun a => Set.finite_iUnion (hf a)).exists_notMem
  refine ⟨N,fun a b hab => ?_⟩
  by_contra h
  exact hN (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,h,hab⟩⟩)

def powerChar (n : ℤ) : ℂˣ →* ℂ := (Units.coeHom ℂ).comp (zpowGroupHom n)

theorem powerChar_injective : Function.Injective powerChar := by
  intro m n h
  let a : ℂˣ := Units.mk0 2 (by norm_num)
  have eq : ((a^m : ℂˣ) : ℂ) = ((a^n : ℂˣ) : ℂ) := DFunLike.congr_fun h a
  rw [Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val] at eq
  have h1 : 1 < ‖(a : ℂ)‖ := by change 1 < ‖(2 : ℂ)‖; norm_num
  apply (zpow_right_strictMono₀ h1).injective
  simpa only [norm_zpow] using congrArg norm eq

theorem separateMatrices {n : ℕ} (d : I → ℤ) (hd : Function.Injective d)
    (C : I → Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (hc : ∀ x : ℂˣ, (∑ i, powerChar (d i) x • C i) * B = B * (∑ i, powerChar (d i) x • C i)) :
    ∀ i, C i * B = B * C i := by
  have li := (linearIndependent_monoidHom ℂˣ ℂ).comp (powerChar ∘ d) (powerChar_injective.comp hd)
  intro i
  ext r s
  let c := fun j => (C j * B) r s - (B * C j) r s
  have he : ∑ j, c j • (powerChar (d j) : ℂˣ → ℂ) = 0 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M r s) (hc x)
    simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul] at h
    simp only [c,sub_mul,Finset.sum_sub_distrib]
    simpa only [mul_comm,sub_eq_zero] using h
  exact sub_eq_zero.mp ((linearIndependent_iff'.mp li) Finset.univ c he i (Finset.mem_univ i))
#print axioms separateExponents
#print axioms separateMatrices
end
end V1Assembly
