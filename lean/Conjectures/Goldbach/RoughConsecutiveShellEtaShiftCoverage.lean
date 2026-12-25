import Mathlib

import Conjectures.Goldbach.RoughLowConductorPeriodicTransfer

open Finset
namespace ShiftShell

private lemma weights (a : ℝ) (ha : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
    ∑ e ∈ Icc 1 Q, (e:ℝ)^a / (e.totient : ℝ)^2 ≤ C := by
  let t := (1-a)/4
  let K := 2 * (1+1/t)
  have ht0 : 0 < t := by unfold t; linarith
  have hp : 0 < K := by unfold K; positivity
  let f := fun n : ℕ => 1 / (n:ℝ)^(1+2*t)
  have hf : Summable f := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have pos : ∀ n, 0 ≤ f n := fun n => by unfold f; positivity
  refine ⟨K^2 * (∑' n, f n) + 1, by have : 0 ≤ ∑' n, f n := tsum_nonneg pos; positivity, fun Q _ => ?_⟩
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf.sum_le_tsum (Icc 1 Q) (fun i _ => pos i)) (sq_nonneg K))
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  have h1 := (mem_Icc.mp he).1
  have ht : (0:ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr h1
  have he1 : (1:ℝ) ≤ e := by exact_mod_cast h1
  have he0 : (0:ℝ) < e := by linarith
  have hu := Real.log_le_rpow_div he0.le ht0
  have hh := Real.one_le_rpow he1 ht0.le
  have hb : (e:ℝ) ≤ K * (e:ℝ)^t * e.totient := by
    apply (Low.phi e h1).trans
    apply mul_le_mul_of_nonneg_right _ ht.le
    unfold K
    rw [div_eq_mul_inv] at hu ⊢
    linarith only [hu,hh]
  have heq : (e:ℝ)^a * (e:ℝ)^(1+2*t) * ((e:ℝ)^t)^2 = (e:ℝ)^2 := by
    rw [← Real.rpow_add he0, ← Real.rpow_mul_natCast he0.le, ← Real.rpow_add he0,
      show a + (1 + 2*t) + t*((2:ℕ):ℝ) = 2 by unfold t; push_cast; ring,Real.rpow_two]
  unfold f
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((e:ℝ)^t)^2)
  rw [heq]
  convert pow_le_pow_left₀ he0.le hb 2 using 1
  ring

private lemma peel (B M : Finset ℕ) (K : ℕ → ℝ) (G : ℕ → ℕ → ℂ)
    (p : ℕ) (C T : ℝ) (hk : ∀ i ∈ B, 0 ≤ K i)
    (hk0 : 0 < ∑ i ∈ B, K i) (hc : ∑ i ∈ B, K i ≤ C)
    (ht : 0 ≤ T) (hG : ∀ i ∈ B, ∑ m ∈ M, ‖G i m‖ ^ p ≤ T) :
    ∑ m ∈ M, ‖∑ b ∈ B, (K b : ℂ) * G b m‖ ^ p ≤ C ^ p * T := by
  let L := ∑ i ∈ B, K i
  have hl : 0 < L := hk0
  have hb (m) : ‖∑ b ∈ B, (K b : ℂ) * G b m‖ ^ p / L^p ≤
      (∑ i ∈ B, K i * ‖G i m‖ ^ p) / L := by
    have hw : ‖∑ b ∈ B, (K b : ℂ) * G b m‖ ≤ ∑ b ∈ B, K b * ‖G b m‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun b h => ?_)
      rw [norm_mul, Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (hk b h)]
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw p)
      (pow_nonneg hl.le p)).trans ?_
    have hj := (convexOn_pow (𝕜 := ℝ) p).map_centerMass_le (p := fun b => ‖G b m‖)
      hk hk0 (fun _ _ => norm_nonneg _)
    simp only [centerMass, smul_eq_mul, Function.comp_apply,mul_pow,inv_pow] at hj
    simpa only [L,div_eq_inv_mul] using hj
  have hh := sum_le_sum (s := M) (fun i _ => hb i)
  rw [← sum_div,← sum_div,sum_comm (s := M)] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hc p) ht)
  rw [mul_comm,← div_le_iff₀ (by positivity : 0 < L^p)]
  refine hh.trans ((div_le_iff₀ hl).mpr ?_)
  rw [mul_comm T,show L = ∑ i ∈ B, K i from rfl,sum_mul]
  exact sum_le_sum fun i hi => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hG i hi) (hk i hi)

end ShiftShell
open ShiftShell

theorem Conjectures.Goldbach.RoughConsecutiveShellEtaShiftCoverage : (by
  classical
  exact
    (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 / 2 →
      let J : ℕ := max 2 (Nat.ceil (2 / ε₀))
      let η : ℝ := 1 / (20 * (J : ℝ) ^ 2)
      let K : ℕ := 2 * J - 1
      (∀ j : ℕ, 2 ≤ j → j < J →
        1 / (4 * (j : ℝ)) + η < 1 / (2 * ((j + 1 : ℕ) : ℝ))) ∧
      (2 * (K : ℝ) * (1 / (4 * (J : ℝ)) + η) < 1) ∧
      ((1 / 2 : ℝ) - (2 * (K : ℝ) - 1) * ε₀ < -4)) ∧
    (∀ (j : ℕ) (η : ℝ), 2 ≤ j → 0 < η → η ≤ 1 / (8 * (j : ℝ)) →
      ∃ C_e : ℝ, 0 < C_e ∧
        (∀ Q : ℕ, 1 ≤ Q →
          ∑ e ∈ Finset.Icc 1 Q,
            ((e : ℝ) ^ (1 - 1 / (4 * (j : ℝ)) + η) / ((Nat.totient e : ℝ) ^ 2)) ≤ C_e) ∧
        (∀ (Q : ℕ) (H : ℝ) (M : Finset ℕ) (b : ℕ → ℕ → ℂ),
          1 ≤ Q → 0 < H →
          (∀ e ∈ Finset.Icc 1 Q,
            ∑ m ∈ M.filter (fun m => e ∣ m), ‖b e m‖ ^ (2 * j) ≤
              H ^ (2 * (j : ℝ) + 1 / 2 - 2 * (j : ℝ) * η) *
                ((e : ℝ) ^ (-(1 / 2 : ℝ) + 2 * (j : ℝ) * η))) →
          ∑ m ∈ M,
            ‖∑ e ∈ (Finset.Icc 1 Q).filter (fun e => e ∣ m),
              (((e : ℝ) / ((Nat.totient e : ℝ) ^ 2) : ℝ) : ℂ) * b e m‖ ^ (2 * j) ≤
            C_e ^ (2 * j) * H ^ (2 * (j : ℝ) + 1 / 2 - 2 * (j : ℝ) * η)))) := by
  classical
  constructor
  · intro ε hε hεu J η K
    have hj : 2 ≤ J := le_max_left _ _
    have hj0 : (2:ℝ) ≤ J := by exact_mod_cast hj
    have hjp : (0:ℝ) < J := by linarith
    have hk : (K:ℝ) = 2*(J:ℝ)-1 := by unfold K; rw [Nat.cast_sub (by omega)];push_cast;rfl
    refine ⟨?_,?_,?_⟩
    · intro j h2 hlt
      have ha : (2:ℝ) ≤ j := by exact_mod_cast h2
      have hb : (j:ℝ)+1 ≤ J := by exact_mod_cast hlt
      have hp : (0:ℝ) < j := by linarith
      unfold η
      push_cast
      have hy : 1 / (20*(J:ℝ)^2) ≤ 1 / (20*((j:ℝ)+1)^2) := by gcongr
      apply lt_of_le_of_lt (add_le_add le_rfl hy)
      field_simp
      nlinarith
    · rw [hk]
      unfold η
      field_simp
      linarith
    · rw [hk]
      have he : 2 / ε ≤ (J:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      linarith [(div_le_iff₀ hε).mp he]
  · intro j η hj hη hu
    have hj0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    let a := 1 - 1/(4*(j:ℝ)) + η
    let z := 1/(4*(j:ℝ)) - η
    have ha : a < 1 := by
      unfold a
      have hs : 1/(8*(j:ℝ)) < 1/(4*(j:ℝ)) := by gcongr; linarith
      linarith
    obtain ⟨C,hC,hK⟩ := weights a ha
    refine ⟨C,hC,hK,?_⟩
    intro Q H M b hQ hH hb
    let K : ℕ → ℝ := fun e => (e:ℝ)^a / (e.totient : ℝ)^2
    let G : ℕ → ℕ → ℂ := fun e m =>
      if e ∣ m then (((e:ℝ)^z : ℝ) : ℂ) * b e m else 0
    have hk (i : ℕ) (_ : i ∈ Icc 1 Q) : 0 ≤ K i := by unfold K; positivity
    have hid (m : ℕ) :
        (∑ e ∈ (Icc 1 Q).filter (fun e => e ∣ m),
            (((e : ℝ) / ((Nat.totient e : ℝ) ^ 2) : ℝ) : ℂ) * b e m) =
        ∑ e ∈ Icc 1 Q, (K e : ℂ) * G e m := by
      rw [sum_filter]
      refine sum_congr rfl fun e he => ?_
      have h : (0:ℝ) < e := by exact_mod_cast (mem_Icc.mp he).1
      unfold G
      split
      · rw [← mul_assoc, ← Complex.ofReal_mul]
        congr 2
        unfold K
        rw [div_mul_eq_mul_div, ← Real.rpow_add h,show a+z = 1 by unfold a z;ring,Real.rpow_one]
      · rw [mul_zero]
    simp_rw [hid]
    refine peel _ _ K G _ _ _ hk ?_ (hK Q hQ) (by positivity) ?_
    · exact sum_pos' hk ⟨1,mem_Icc.mpr ⟨le_rfl,hQ⟩,by simp [K]⟩
    intro e he
    have h : (0:ℝ) < e := by exact_mod_cast (mem_Icc.mp he).1
    have hp : 0 < 2*j := by omega
    have eq : (∑ m ∈ M, ‖G e m‖ ^ (2*j)) =
        ((e:ℝ)^z)^(2*j) * ∑ m ∈ M.filter (fun m => e ∣ m), ‖b e m‖ ^ (2*j) := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun m hm => ?_
      by_cases hd : e ∣ m
      · simp only [G, if_pos hd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg h.le _), mul_pow]
      · simp [G,hd,zero_pow hp.ne']
    rw [eq]
    apply (mul_le_mul_of_nonneg_left (hb e he) (by positivity : 0 ≤ ((e:ℝ)^z)^(2*j))).trans
    rw [mul_left_comm,← Real.rpow_mul_natCast h.le, ← Real.rpow_add h,
      show z*((2*j:ℕ):ℝ)+ (-(1/2:ℝ)+2*j*η) = 0 by unfold z;push_cast;field_simp;ring,
      Real.rpow_zero,mul_one]
