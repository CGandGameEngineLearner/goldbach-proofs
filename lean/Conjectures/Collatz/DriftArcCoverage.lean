import Conjectures.Collatz.DriftArcCoverage.Mass
import Conjectures.Collatz.DriftArcCoverage.Identity

noncomputable section
open Finset CollatzDriftPairs DWB MeasureTheory
namespace DAC

variable {S : Finset ℕ}

theorem exponential_average (hs : Good S) :
    (∫ a in (0:ℝ)..1, Real.exp (read (odds S) a / 100)) ≤ 1 + 6*C := by
  let n := stopLevel S
  have hi : IntervalIntegrable (charge n (layer S)) volume 0 1 :=
    charge_int n _ (layer_int S)
  have h1 : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
  calc
    _ ≤ ∫ a in (0:ℝ)..1, 1 + charge n (layer S) a := by
      apply intervalIntegral.integral_mono zero_le_one (exp_int (odds S)) (h1.add hi)
      intro a
      have hu : Real.exp (read (odds S) a / 50) - 1 ≤ charge n (layer S) a := by
        rw [decompose hs (le_refl (stopLevel S))]
        exact exp_sum (fun j => layer S j a) n
          (fun j _ => ⟨read_nonneg _ _, layer_le _ _ _⟩)
      have he : Real.exp (read (odds S) a / 100) ≤ Real.exp (read (odds S) a / 50) :=
        Real.exp_le_exp.mpr (by linarith [read_nonneg (odds S) a])
      change Real.exp (read (odds S) a / 100) ≤ 1 + charge n (layer S) a
      linarith
    _ ≤ _ := by
      rw [intervalIntegral.integral_add h1 hi, intervalIntegral.integral_const]
      simp only [sub_zero,one_smul]
      exact add_le_add_right (charge_bound n _ (layer_int S) (by norm_num : (0:ℝ) ≤ 6)
        (fun j _ => by simpa using layer_mass hs j 0)) _

theorem shift_average (hs : Good S) (b : ℝ) (hb : |b| ≤ 1/2) :
    (∫ a in (0:ℝ)..1, Real.exp (|read (odds S) (a+b) - read (odds S) a| / 100) - 1) ≤
      (24 * C * r^2) * |b|^(1/20:ℝ) := by
  have hc := C_pos
  have hr := r_pos
  by_cases hz : b = 0
  · simp only [hz,add_zero,sub_self,abs_zero,zero_div,Real.exp_zero,intervalIntegral.integral_zero]
    positivity
  obtain ⟨m,hm,hcut⟩ := cutoff (abs_pos.mpr hz) (by linarith)
  let n := stopLevel S
  have il (j : ℕ) : IntervalIntegrable (below S b m j) volume 0 1 := change_int _ _ _
  have iu (j : ℕ) : IntervalIntegrable (above S b m j) volume 0 1 := change_int _ _ _
  have ha : (0:ℝ) ≤ 12/(r^m)^2 := by positivity
  calc
    _ ≤ ∫ a in (0:ℝ)..1, charge m (below S b m) a + charge n (above S b m) a := by
      apply intervalIntegral.integral_mono zero_le_one (delta_int (odds S) b)
        ((charge_int _ _ il).add (charge_int _ _ iu))
      exact fun a => diff_bound hs b a m
    _ ≤ 12 / (r^m)^2 * C + 12 / (r^m)^2 * C := by
      rw [intervalIntegral.integral_add (charge_int m _ il) (charge_int n _ iu)]
      exact add_le_add (charge_bound m _ il ha (low_mass hs hb hm))
        (charge_bound n _ iu ha (fun j _ => high_mass hs b m j))
    _ = 24 * C * (1/(r^m)^2) := by ring
    _ ≤ _ := by
      rw [mul_assoc (24 * C)]
      exact mul_le_mul_of_nonneg_left hcut (by positivity)

theorem shift_visits (hs : Good S) (b : ℝ) (hb : |b| ≤ 1/2) :
    (∫ a in (0:ℝ)..1, Real.exp (|visits (odds S) (a+b) - visits (odds S) a| / 100) - 1) ≤
      (24 * C * r^2) * |b|^(1/20:ℝ) := by
  have hh (a : ℝ) : |visits (odds S) (a+b) - visits (odds S) a| =
      |read (odds S) (a+b) - read (odds S) a| := by
    rw [abs_sub_comm (read _ _)]
    exact congrArg abs (by linarith only [identity hs (a+b), identity hs a])
  simp_rw [hh]
  exact shift_average hs b hb

end DAC
end

open DWB DAC in
theorem Conjectures.Collatz.DriftArcCoverage : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let L : ℕ → ℝ := fun x => Real.log (x : ℝ) / Real.log 2; let W : Finset ℕ → ℝ → ℝ := fun O a => ((O.filter (fun x => Int.fract (a - L (3 * x)) < L (3 * x + 1) - L (3 * x))).card : ℝ); ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) → S.image T = S → (let O := S.filter (fun x => x % 2 = 1); let V : ℝ → ℝ := fun a => ((O.filter (fun x => Int.fract (a - L x) < L 3 - 1)).card : ℝ); (∀ a : ℝ, V a + W O a = (S.card : ℝ) - (O.card : ℝ)) ∧ (∫ a in (0 : ℝ)..1, Real.exp (W O a / 100)) ≤ C ∧ (∀ b : ℝ, |b| ≤ 1 / 2 → (∫ a in (0 : ℝ)..1, (Real.exp (|V (a + b) - V a| / 100) - 1)) ≤ C * |b| ^ (1 / 20 : ℝ))))) := by
  classical
  have hc := C_pos
  have hr := r_pos
  refine ⟨1 + 6*C + 24*C*r^2, by positivity, ?_⟩
  intro S hp he
  have hs : Good S := ⟨hp,he⟩
  change (∀ a : ℝ, visits (odds S) a +
    (((odds S).filter (fun x => Int.fract (a - CollatzDriftPairs.phase (3*x)) <
      CollatzDriftPairs.slope x)).card:ℝ) = (S.card:ℝ) - ((odds S).card:ℝ)) ∧ _ ∧ _
  refine ⟨fun a => ?_, ?_, fun b hb => ?_⟩
  · rw [← read_card]
    exact DAC.identity hs a
  · have hh := (exponential_average hs).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ 24*C*r^2))
    simp_rw [read_card] at hh
    exact hh
  · exact (shift_visits hs b hb).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 1 + 6*C))
        (by positivity))
