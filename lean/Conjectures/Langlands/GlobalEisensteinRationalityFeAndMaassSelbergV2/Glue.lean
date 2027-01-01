import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Shift

namespace Packet.Model
open Function GlobalEis
open scoped Classical
noncomputable section
variable {D G I : Type} [AddCommGroup D] [Module ℂ D] {J : G → Type}
  {h : G → ℤ} {w : G → ℂ} {U : Bool → Submodule ℂ (G → ℂ)}
  (A : Model D G h w U) {Q : Polynomial ℂ} {f : G → ℂ} {e : Bool}
  {lift : I → G → G} {tw : Family G} {move : ∀ g, J g → G}

lemma coeff_clean (hm : A.Matches lift tw move) (hf : f ∈ U e)
    (g : G) (n : ℤ) :
    defect Q h lift tw f g n = A.E (A.clean Q f n) g := by
  simp only [defect,convolve,clean,conv,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,hm.1 e f hf]

lemma to_pairing (hm : A.Matches lift tw move) (hq : A.smooth Q) (hf : f ∈ U e) :
    pairing Q h lift tw w move (U (!e)) f := by
  let S := (A.finite_mirror hq hf).toFinset
  have off : ∀ i ∉ S, A.mirror Q f i = 0 := by
    intro i hi
    by_contra hn
    exact hi ((A.finite_mirror hq hf).mem_toFinset.mpr hn)
  refine ⟨S,A.mirror Q f,fun i _ => A.mirror_mem hf Q i,?_,?_⟩
  · intro x n
    rw [A.coeff_clean hm hf,A.link_sum hq hf S off,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hm.1 (!e) _ (A.mirror_mem hf Q i) _ _
  intro x n
  simp only [A.coeff_clean hm hf,hm.2.2,mul_add]
  congr 1
  · simp only [clean,conv,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,convolve,Finset.mul_sum,A.cut e _ hf]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [pulse,eq_comm (a := h x),mul_ite,mul_zero]
    split <;> ring
  · rw [Finset.sum_eq_single (n + h x)]
    · simp only [pulse,add_sub_cancel_right,ite_true,mirror]
    · intro i _ hi
      exact ite_eq_right (by omega : n ≠ i-h x)
    · intro hi
      simp [off _ hi,pulse]
end
end Packet.Model

namespace GlobalEis
open scoped ComplexConjugate
open GlobalSeries AdelicHN

lemma unitary {q : ℕ} (hq : 0 < q) {s : ℂ} (hs : s.re = 0) :
    conj ((q : ℂ) ^ (-s)) = ((q : ℂ) ^ (-s))⁻¹ := by
  have h : ‖(q : ℂ) ^ (-s)‖ = 1 := by
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hq),
      Complex.neg_re,hs,neg_zero,Real.rpow_zero]
  exact eq_inv_of_mul_eq_one_left (by rw [Complex.conj_mul',h]; simp)

end GlobalEis