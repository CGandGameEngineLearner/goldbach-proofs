
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.Unramified
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.Ramified


noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Classical

namespace LFInfra.TateFourier

variable {F : Type*} [Field F] [TopologicalSpace F] [MeasurableSpace F]

namespace Datum
variable (D : Datum F) {f g : F → ℂ}

/-- Dilation by an arbitrary nonzero field element translates the shell index. -/
theorem scale_shell {a : F} (ha : a ≠ 0) (k : ℤ) (x : F) :
    a * x ∈ D.shell (k + D.v a) ↔ x ∈ D.shell k := by
  by_cases hx : x = 0
  · simp [hx, D.shell_iff]
  rw [D.shell_iff, D.shell_iff, D.mul_v ha hx, and_iff_right (mul_ne_zero ha hx),
    and_iff_right hx]
  omega

theorem scale_basic {a : F} (ha : a ≠ 0) (b : F) (n : ℤ) :
    (fun x => D.basic b n (a*x)) = D.basic (a⁻¹*b) (n - D.v a) := by
  funext x
  have he : a*x-b = a * (x-a⁻¹*b) := by rw [mul_sub, mul_inv_cancel_left₀ ha]
  rw [D.basic_apply, D.basic_apply, he]
  by_cases hx : x - a⁻¹*b = 0
  · simp [hx]
  rw [D.mem, D.mem, or_iff_right (mul_ne_zero ha hx), or_iff_right hx, D.mul_v ha hx,
    show n ≤ D.v a + D.v (x-a⁻¹*b) ↔ n-D.v a ≤ D.v (x-a⁻¹*b) by omega]

variable [T2Space F] [IsTopologicalRing F] [BorelSpace F]

theorem integral_dilate {a : F} (ha : a ≠ 0) (hf : Test f) :
    (∫ x, f (a*x) ∂D.μ) = D.Q ^ D.v a * ∫ x, f x ∂D.μ := by
  let := D.haar
  obtain ⟨n,s,h⟩ := D.decompose hf
  have aux (b x : F) : D.basic b n (a*x) = D.basic (a⁻¹*b) (n-D.v a) x :=
    congrFun (D.scale_basic ha b n) x
  rw [h]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux]
  rw [integral_finsetSum _ (fun b _ =>
    ((D.basic_test _ _).integrable.const_mul (f b))),
    integral_finsetSum _ (fun b _ =>
    ((D.basic_test _ _).integrable.const_mul (f b))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, integral_const_mul, D.integral_basic, D.integral_basic,
    show -(n-D.v a) = D.v a + -n by omega, zpow_add₀ D.Q_ne]
  ring

/-- Haar invariance for the shell integral, allowing an integrand that is
only a test function after restriction to the target shell. -/
theorem mulIntegral_dilate {a : F} (ha : a ≠ 0) (k : ℤ)
    (hf : Test ((D.shell (k + D.v a)).indicator f)) :
    D.mulIntegral (fun x => f (a*x)) k = D.mulIntegral f (k + D.v a) := by
  have hs (i : ℤ) : MeasurableSet (D.shell i) :=
    (D.opened _).measurableSet.diff (D.opened _).measurableSet
  have he : (D.shell k).indicator (fun x => f (a*x)) =
      fun x => (D.shell (k + D.v a)).indicator f (a*x) := by
    funext x
    simp only [indicator_apply, D.scale_shell ha]
  rw [mulIntegral, mulIntegral, ← integral_indicator (hs _), ← integral_indicator (hs _),
    he, D.integral_dilate ha hf, zpow_add₀ D.Q_ne]
  ring

theorem wave_card {R : Finset F} {c : ℤ} (hc : 1 ≤ c) (hr : Residues D.B D.U c R) :
    (R.card : ℂ) = D.Q ^ c * D.mass := by
  let := D.haar
  have he : D.U.indicator (fun _ => (1 : ℂ)) = ∑ a ∈ R, D.basic a c := by
    funext x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ D.U
    · obtain ⟨a,ha,ha'⟩ := hr.cover _ hx
      rw [indicator_of_mem hx, Finset.sum_eq_single_of_mem a ha]
      · simp [D.basic_apply,ha']
      · intro b hb hne
        have hn : x-b ∉ D.B c := fun h => hne
          (hr.uniq _ hb _ ha (by simpa using (D.B c).sub_mem ha' h))
        simp [D.basic_apply,hn]
    · rw [indicator_of_notMem hx]
      symm
      refine Finset.sum_eq_zero fun a ha => ?_
      have hn : x-a ∉ D.B c := fun h => hx
        (D.scaled_congr (k := 0) (hr.unit _ ha) hc (by simpa using h))
      simp [D.basic_apply,hn]
  have hs : MeasurableSet D.U := (D.opened _).measurableSet.diff (D.opened _).measurableSet
  have hv := D.shell_volume 0
  change (∫ _ in D.U, (1 : ℂ) ∂D.μ) = _ at hv
  rw [← integral_indicator hs, he] at hv
  simp only [Finset.sum_apply] at hv
  rw [integral_finsetSum _ (fun _ _ => (D.basic_test _ _).integrable)] at hv
  simp only [D.integral_basic, Finset.sum_const, nsmul_eq_mul, neg_zero, zpow_zero,
    one_mul, zpow_neg] at hv
  rw [← hv, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero c D.Q_ne), mul_one]

theorem zeta_newvector_card {χ : F →*₀ ℂ} {R : Finset F} {c : ℤ}
    (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R) (u : ℂ) :
    D.zeta χ (D.basic 1 c) u = (R.card : ℂ)⁻¹ := by
  rw [D.zeta_newvector hχ, D.wave_card hχ.pos hr, zpow_neg, div_eq_mul_inv, mul_inv_rev,
    mul_comm]

end Datum

end LFInfra.TateFourier
