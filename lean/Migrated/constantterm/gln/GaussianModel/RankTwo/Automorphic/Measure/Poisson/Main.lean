-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Automorphic.Measure.Poisson.BasicFunctions
import GaussianModel.RankTwo.Automorphic.Measure.AdelicPlane

noncomputable section
namespace Automorphic.Tate
open NumberField GaussianFoundations.Ideles Matrix RankTwoForms.Statement
open MeasureTheory hiding integral
open Matrix.GeneralLinearGroup (upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped Classical SchwartzMap FourierTransform
variable {F : Type} [Field F] [NumberField F] {Φ : (Fin 2 → Adele F) → ℂ}
set_option maxHeartbeats 500000 in
theorem symplectic_eq (Φ : (Fin 2 → Adele F) → ℂ) (y) : symplectic Φ y = transform Φ ![-y 1, y 0] :=
  by unfold symplectic transform; refine integral_congr_ae (.of_forall fun x => ?_); beta_reduce; apply congrArg (Φ x * ·); apply congrArg (fun z : Adele F => (psi z : ℂ)); simp [dotProduct]; ring

theorem symplectic_zero (Φ : (Fin 2 → Adele F) → ℂ) : symplectic Φ 0 = ∫ y, Φ y := by simp [symplectic]

theorem symplectic_vecMul (Φ : (Fin 2 → Adele F) → ℂ) (g : GA F) (y) :
    symplectic (fun x => Φ (x ᵥ* g.1)) y = (inorm g.det : ℂ)⁻¹ * symplectic Φ (g.det⁻¹.1 • y ᵥ* g.1) := by
  have e : Function.LeftInverse (· ᵥ* g⁻¹.1) (· ᵥ* g.1) := fun y => by simp only [vecMul_vecMul, g.mul_inv, vecMul_one]
  rw [← Complex.ofReal_inv, ← Complex.real_smul, symplectic, symplectic, ← ENNReal.toReal_ofReal (inv_pos.2 (inorm_pos g.det)).le,
    ← integral_smul_measure, ← map_vecMul, (e.isClosedEmbedding (by fun_prop) (by fun_prop)).integral_map]
  refine congrArg _ (funext fun x => congr(Φ (x ᵥ* g.1) * psi $(?_)))
  have : g.det⁻¹.1 * g.1.det = 1 := g.det.inv_mul
  simp only [det_fin_two, Pi.smul_apply, vecMul, dotProduct, Fin.sum_univ_two, smul_eq_mul] at this ⊢
  linear_combination (x 1 * y 0 - x 0 * y 1) * this

theorem symplectic_translate (Φ : (Fin 2 → Adele F) → ℂ) (z y) :
    symplectic (fun x => Φ (x + z)) y = symplectic Φ y * psi (z 1 * y 0 - z 0 * y 1) := by
  simp [symplectic_eq, transform_translate, dotProduct, neg_add_eq_sub]

theorem Bruhat.of_symplectic (r : Rapid Φ) (s : Rapid (symplectic Φ)) : Bruhat Φ :=
  of_eq r (s.vecMul weylGL) fun ξ => by rw [symplectic_eq]; congr; ext1 i; fin_cases i <;> simp [vecHead, vecTail]

theorem symplectic_weyl (Φ : (Fin 2 → Adele F) → ℂ) : symplectic Φ = fun y => transform Φ (y ᵥ* (weylGL⁻¹ : GA F).1) := by
  ext y; rw [symplectic_eq]; congr; ext1 i; fin_cases i <;> simp [weylGL, vecHead, vecTail]

theorem Bruhat.vecMul (b : Bruhat Φ) (g : GA F) : Bruhat fun y => Φ (y ᵥ* g.1) :=
  have r : Rapid (symplectic Φ) := symplectic_weyl Φ ▸ b.2.vecMul _
  of_symplectic (b.1.vecMul g) (funext (symplectic_vecMul Φ g) ▸ ((r.dilate _).vecMul g).const_mul _)

protected theorem Bruhat.symplectic (b : Bruhat Φ) : Bruhat (symplectic Φ) := symplectic_weyl Φ ▸ b.fourier.vecMul _

theorem Bruhat.involution (b : Bruhat Φ) : symplectic (symplectic Φ) = Φ := by
  ext y
  rw [symplectic_weyl Φ, symplectic_vecMul, symplectic_eq, b.inversion]
  simp only [map_inv, det_weylGL, inv_one, map_one, Complex.ofReal_one, one_mul]
  congr; ext1 i; fin_cases i <;> simp [weylGL, vecHead, vecTail]

theorem symplectic_basic₂ (f : (Fin 2 → mixedSpace F) → ℂ) (y) : symplectic (basic₂ f) y =
    basic₂ (fun η => (covol F : ℂ)⁻¹ ^ 2 * ∫ u, f u * 𝐞 (tr (u 0 * η 1 - u 1 * η 0))) ((different F).1 • y) := by
  rw [symplectic_eq, transform_basic₂]
  simp [basic₂, dotProduct, and_comm, mul_comm (arch _), neg_add_eq_sub]

theorem Rapid.summable_vec (r : Rapid Φ) (g : GA F) : Summable fun v => Φ (vec v g) := (r.vecMul g).summable

theorem Rapid.continuous_theta (r : Rapid Φ) : Continuous fun g : GA F => ∑' v, Φ (vec v g) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨Ω, c, m⟩ := exists_compact_mem_nhds g
  obtain ⟨N, n, h⟩ := r.le_envelope c
  obtain ⟨C, -, l⟩ := h (Module.finrank ℚ F + 1)
  exact (continuousOn_tsum (fun v => (r.1.comp (continuous_vec v)).continuousOn) ((summable_envelope n (lt_add_one _)).mul_left C)
    fun v g m => l g m (rat v)).continuousAt m

theorem Bruhat.theta_eq (b : Bruhat Φ) (g : GA F) : ∑' v, Φ (vec v g) = (inorm g.det : ℂ)⁻¹ * ∑' v, symplectic Φ (g.det⁻¹.1 • vec v g) := by
  let e : Equiv.Perm (Fin 2 → F) := ⟨fun v => ![-v 1, v 0], fun v => ![v 1, -v 0], fun _ => by simp [funext_iff], fun _ => by simp [funext_iff]⟩
  rw [← tsum_mul_left]
  refine (b.vecMul g).sum_rat.trans ((e.tsum_eq _).symm.trans (tsum_congr fun v => ?_))
  rw [Automorphic.vec, ← symplectic_vecMul, symplectic_eq]
  congr; simp [funext_iff, e]

variable (F) in
theorem exists_poisson_pair : ∃ Φ Ψ : (Fin 2 → Adele F) → ℂ, Continuous Φ ∧ Continuous Ψ ∧ Integrable Φ ∧ Integrable Ψ ∧ ∫ y, Φ y = Ψ 0 ∧
    ∫ y, Ψ y = Φ 0 ∧ Φ 0 ≠ Ψ 0 ∧ ∀ g : GA F, g.det = 1 → ∃ s, HasSum (fun v => Φ (vec v g)) s ∧ HasSum (fun v => Ψ (vec v g)) s := by
  obtain ⟨Φ, b, n⟩ : ∃ Φ : (Fin 2 → Adele F) → ℂ, Bruhat Φ ∧ Φ 0 ≠ symplectic Φ 0 := by
    let f : ContDiffBump (0 : Fin 2 → mixedSpace F) := default
    obtain ⟨Φ, b, e⟩ : ∃ Φ : (Fin 2 → Adele F) → ℂ, Bruhat Φ ∧ Φ 0 = 1 :=
      ⟨_, bruhat_basic₂ ((f.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp f.contDiff)),
        by simpa [basic₂, ← Pi.zero_def, -Complex.ofReal_eq_one] using! congrArg Complex.ofReal (f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le))⟩
    by_contra! h
    have := h _ (b.vecMul (diagonalGL (realIdele F 1) 1))
    rw [symplectic_vecMul, zero_vecMul, smul_zero, ← h _ b, e] at this
    simp [-Complex.ofReal_exp] at this
  exact ⟨Φ, _, b.1.1, b.symplectic.1.1, b.integrable, b.symplectic.integrable, (symplectic_zero Φ).symm, by rw [← symplectic_zero, b.involution], n,
    fun g d => ⟨_, (b.summable_vec g).hasSum, (b.symplectic.summable_vec g).hasSum_iff.2 (by simp [b.theta_eq, d])⟩⟩

end Automorphic.Tate
