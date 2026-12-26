import Conjectures.Collatz.DriftWeightedArcs.Weights
import Conjectures.Collatz.DriftWeightedArcs.Peak.Separation
import Conjectures.Collatz.DriftWeightedBoundary.Bound

noncomputable section
open Finset Filter
open scoped Topology
namespace DWA
open DWB CollatzDriftPairs

variable {S : Finset ℕ} {f : ℕ → ℝ}

def signal (S : Finset ℕ) (f : ℕ → ℝ) (h : ℕ) : ℂ :=
  ∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * atom x ^ h

def K : ℝ := Real.sqrt (16 + 36 * (DWB.scale * DWB.R)^2)

theorem K_nonneg : 0 ≤ K := Real.sqrt_nonneg _

private theorem mode_bound (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1)
    {h : ℕ} (hh : 0 < h) :
    DSP.D h * ‖signal S f h‖ ≤ K * h * (1 + boundary S f) := by
  have h1 : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hB := boundary_nonneg S f
  have hp : (h:ℝ)^(39/20:ℝ) ≤ (h:ℝ)^2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (39/20:ℝ) ≤ (↑(2:ℕ) : ℝ))
  have he : (h:ℝ)^(39/20:ℝ) + h * boundary S f ^ 2 ≤
      (h:ℝ)^2 * (1 + boundary S f)^2 := by
    have h2 : (h:ℝ) ≤ (h:ℝ)^2 := by nlinarith
    nlinarith only [hp,mul_le_mul_of_nonneg_right h2 (sq_nonneg (boundary S f)),
      mul_nonneg (sq_nonneg (h:ℝ)) hB]
  have hk := K_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, K, Real.sq_sqrt (by positivity), mul_assoc]
  have hmem : h ∈ Icc 1 (2*h) := mem_Icc.mpr ⟨hh,by omega⟩
  refine (Finset.single_le_sum
    (f:=fun n => (DSP.D n)^2 * ‖signal S f n‖^2) (fun _ _ => by positivity) hmem).trans ?_
  exact (final_bound hf hh).trans (mul_le_mul_of_nonneg_left he (by positivity))

private theorem shifted (a : ℝ) (h : ℕ) :
    ‖∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * wave h (phase x - a)‖ =
      ‖signal S f h‖ := by
  have he (x : ℕ) : wave h (phase x - a) = atom x ^ h * wave h (-a) := by
    unfold wave atom
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hn : ‖wave h (-a)‖ = 1 := by
    simp [wave,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  simp only [he, ← mul_assoc, ← sum_mul, norm_mul, hn, mul_one]
  rfl

theorem fourier (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1)
    (a : ℝ) (H : ℕ) :
    (∑ h ∈ Icc 1 H, (1 / (h:ℝ)) *
      ‖∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * wave h (phase x - a)‖) ≤
      (H:ℝ) * (K * (1 + boundary S f) * 3^H) := by
  have hB := boundary_nonneg S f
  have hK := K_nonneg
  calc
    _ ≤ ∑ _ ∈ Icc 1 H, K * (1 + boundary S f) * 3^H := by
      refine sum_le_sum fun h hm => ?_
      obtain ⟨hp,hu⟩ := mem_Icc.mp hm
      have hpos : 0 < h := hp
      rw [shifted, one_div, inv_mul_le_iff₀ (by positivity : (0:ℝ) < h)]
      calc
        _ ≤ (3:ℝ)^h * DSP.D h * ‖signal S f h‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (DSP.d_lower hpos)
        _ ≤ (3:ℝ)^h * (K * h * (1 + boundary S f)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mode_bound hf hpos) (by positivity)
        _ ≤ (3:ℝ)^H * (K * h * (1 + boundary S f)) := by gcongr; norm_num
        _ = _ := by ring
    _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

end DWA
end
