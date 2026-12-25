import Mathlib
import Conjectures.Bsd.ClosureShaAvSfRestV1

open MeasureTheory
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvSfRestV1.TermAsm

private lemma sfatd_nonempty_paramV : Nonempty ParamV := by
  let Y : ℕ := ⌈Real.exp 1e100⌉₊ + stepsAux 1
  have hY_big : Real.exp 1e100 ≤ (Y : ℝ) := by
    calc Real.exp 1e100 ≤ (⌈Real.exp 1e100⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (Y : ℝ) := by exact_mod_cast Nat.le_add_right _ _
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := le_trans (Real.one_le_exp (by norm_num)) hY_big
  let t : ℕ := Y ^ (100000000 : ℕ)
  have hY_le_t : (Y : ℝ) ≤ (t : ℝ) := by
    have hY1 : 1 ≤ Y := by exact_mod_cast hY_ge1
    have hnat : Y ≤ Y ^ (100000000 : ℕ) := Nat.le_self_pow (by decide) Y
    exact_mod_cast hnat
  have ht_big : Real.exp 1e100 ≤ (t : ℝ) := hY_big.trans hY_le_t
  have hY_small : (Y : ℝ) ≤ (t : ℝ) ^ (1e-8 : ℝ) := by
    have hcast : (t : ℝ) = (Y : ℝ) ^ (100000000 : ℕ) := by push_cast [t]; rfl
    rw [hcast, ← Real.rpow_natCast (Y : ℝ) 100000000, ← Real.rpow_mul (by linarith)]
    have hexp : (100000000 : ℝ) * (1e-8 : ℝ) = 1 := by norm_num
    rw [show ((100000000 : ℕ) : ℝ) = (100000000 : ℝ) by norm_num, hexp, Real.rpow_one]
  exact ⟨{
    base := { t := t, t_big := ht_big }
    dim := 1
    Y := Y
    i := t
    dim_pos := Nat.zero_lt_one
    t_eq' := (Nat.mul_one t).symm
    y_big := hY_big
    y_small := hY_small
    steps_bound := Nat.le_add_left _ _
  }⟩

theorem Conjectures.Cuts.Refutea63f1f5c17364e2292b0ff12 : ¬ (Conjectures.Bsd.ShaAvSfRestV1.TermAsm.SfAssemblyThresholdDisc) := by
  intro h
  obtain ⟨_, _, hahead, _⟩ := h
  obtain ⟨u⟩ := sfatd_nonempty_paramV
  have hY_pos : (0 : ℝ) < (u.Y : ℝ) := lt_of_lt_of_le (Real.exp_pos _) u.y_big
  have hY7_pos : (0 : ℝ) < (u.Y : ℝ) ^ 7 := pow_pos hY_pos 7
  let I : Set ℝ := Set.Icc (0 : ℝ) 2
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hI_vol : volume.real I = 2 := by
    simp [I, Measure.real, Real.volume_Icc]
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by simp [I, Real.volume_Icc]⟩
  let z : ℝ → ℝ := fun _ => 1 / (2 * (u.Y : ℝ) ^ 7)
  let c : Conjectures.Bsd.ShaAvImpossibleV1.Terminal.Step 1 0 → Bool → ℝ → ℝ :=
    fun st => Fin.elim0 st.2
  have hz_int : IntegrableOn z I volume := integrableOn_const (by simp [I, Real.volume_Icc])
  have hz_val : ∫ t in I, z t = 1 / (u.Y : ℝ) ^ 7 := by
    rw [setIntegral_const, hI_vol, smul_eq_mul]
    field_simp [hY7_pos.ne']
  have hres := hahead (I := I) (n := 1) (k := 0) u
    (s := 1) (v := 3 / (4 * (u.Y : ℝ) ^ 7)) (z := z) (c := c)
    hI_meas (by rw [hI_vol]; norm_num) zero_lt_one Nat.zero_lt_one
    hz_int (by rw [hz_val])
    (fun st _ => Fin.elim0 st.2)
    (by
      simp only [Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, add_zero, one_mul, mul_one]
      have : (3 : ℝ) / (4 * (u.Y : ℝ) ^ 7) < 4 / (4 * (u.Y : ℝ) ^ 7) := by
        exact div_lt_div_of_pos_right (by norm_num) (by positivity)
      calc 3 / (4 * (u.Y : ℝ) ^ 7) < 4 / (4 * (u.Y : ℝ) ^ 7) := this
        _ = 1 / (u.Y : ℝ) ^ 7 := by field_simp [hY7_pos.ne'])
  obtain ⟨t, _, hA⟩ := hres
  unfold AheadV at hA
  have hsum_zero : ∑ i : Conjectures.Bsd.ShaAvImpossibleV1.Terminal.Step 1 0,
      ∑ b : Bool, c i b t = 0 :=
    Finset.sum_eq_zero fun st _ => Fin.elim0 st.2
  rw [hsum_zero, mul_zero, sub_zero] at hA
  simp only [Nat.cast_one, one_mul, mul_one, z] at hA
  have hlt : (1 : ℝ) / (2 * (u.Y : ℝ) ^ 7) < 3 / (4 * (u.Y : ℝ) ^ 7) := by
    have heq : (1 : ℝ) / (2 * (u.Y : ℝ) ^ 7) = 2 / (4 * (u.Y : ℝ) ^ 7) := by
      field_simp [hY7_pos.ne']; ring
    rw [heq]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith
