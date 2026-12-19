import Conjectures.Goldbach.PoleLong.PoleWindow

/-! A sharp obstruction for arguments using only integer heights. The
comparison sequence has numerator 2 at every prime. It is not a modular form. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter Jacobi

def flat (p : ℕ) := 1 / (p:ℝ)^(11/2:ℝ)

theorem flat_data {n : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) :
    Data flat (samples n a) := by
  have hn (p : ℕ) (hp : p ∈ samples n a) : 1 ≤ (p:ℝ) :=
    by exact_mod_cast ((sample_proper ha).1 _ hp).pos
  constructor
  · intro p hp
    rw [flat,abs_of_nonneg (by positivity)]
    exact div_le_self (by norm_num) (Real.one_le_rpow (hn p hp) (by norm_num))
  intro p hp
  have := hn p hp
  refine ⟨2,by norm_num,?_⟩
  rw [flat,abs_of_nonneg (by positivity)]
  norm_num
  field_simp

theorem even_recurrence (m : ℕ) (x : ℝ) :
    EvenKernel.wave (m+1) x + EvenKernel.wave m x =
      2 * Real.cos ((2*m+1)*x) * Real.cos x := by
  unfold EvenKernel.wave
  push_cast
  rw [show 2*((m:ℝ)+1)*x = (2*m+1)*x+x by ring,
    show 2*(m:ℝ)*x = (2*m+1)*x-x by ring,Real.cos_add,Real.cos_sub]
  ring

theorem near_zero_phase (m : ℕ) (x : ℝ) :
    |EvenKernel.wave m x - (-1:ℝ)^m| ≤ 2*m*|Real.cos x| := by
  induction m with
  | zero => simp [EvenKernel.wave]
  | succ m ih =>
    have h : |EvenKernel.wave (m+1) x + EvenKernel.wave m x| ≤ 2*|Real.cos x| := by
      rw [even_recurrence,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
        (Real.abs_cos_le_one _)) (abs_nonneg _)
    rw [pow_succ,Nat.cast_succ,show EvenKernel.wave (m+1) x - (-1:ℝ)^m * (-1) =
      (EvenKernel.wave (m+1) x + EvenKernel.wave m x) -
      (EvenKernel.wave m x - (-1:ℝ)^m) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [h,ih]

theorem flat_signal {n m : ℕ} {a : Fin 30} (ha : a.val.Coprime 30)
    (hs : 0 < (samples n a).card) (hm : 8*(m:ℝ) ≤ ((n:ℝ)/3)^(11/2:ℝ)) :
    3/4 ≤ |signal flat (samples n a) m| := by
  let S := samples n a
  have hb (p : ℕ) (hp : p ∈ S) :
      |EvenKernel.wave m (phase flat p) - (-1:ℝ)^m| ≤ 1/4 := by
    have h := (flat_data ha).bound p hp
    have hx : Real.cos (phase flat p) = flat p := Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2
    obtain ⟨hl,_,hp',_,_⟩ := sample_info ha hp
    have hh : (n:ℝ)/3 ≤ p := (div_le_iff₀ (by norm_num)).mpr
      (by exact_mod_cast (show n ≤ p*3 by omega))
    have := hp'.pos
    refine (near_zero_phase m _).trans ?_
    rw [hx,flat,abs_of_nonneg (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hm,Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 11/2)]
  have hN : 0 < (S.card:ℝ) := by exact_mod_cast hs
  have hc : |signal flat S m - (-1:ℝ)^m| ≤ 1/4 := by
    rw [signal,raw,div_sub' hN.ne',abs_div,abs_of_pos hN,div_le_iff₀ hN]
    have h := (abs_sum_le_sum_abs (fun p => EvenKernel.wave m (phase flat p) - (-1:ℝ)^m) S).trans
      (sum_le_sum hb)
    rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
    simpa [mul_comm] using h
  have h := (abs_abs_sub_abs_le _ _).trans hc
  rw [abs_pow,abs_neg,abs_one,one_pow,abs_le] at h
  exact show 3/4 ≤ |signal flat S m| by linarith only [h.1]

theorem flat_mass {n M d : ℕ} {a : Fin 30} (ha : a.val.Coprime 30)
    (hs : 0 < (samples n a).card) (hm : 5 ≤ M)
    (hd : 32*(d:ℝ) ≤ ((n:ℝ)/3)^(11/2:ℝ)) :
    9/4 ≤ bandMass flat (samples n a) M d := by
  calc
    (9:ℝ)/4 = ∑ _k ∈ Ico 1 5, (3/4:ℝ)^2 := by rw [sum_const,Nat.card_Ico]; norm_num
    _ ≤ ∑ k ∈ Ico 1 5, (signal flat (samples n a) (k*d))^2 := by
      refine sum_le_sum fun k hk => ?_
      have hl : (k:ℝ) ≤ 4 := by
        have := (mem_Ico.mp hk).2
        exact_mod_cast (show k ≤ 4 by omega)
      apply sq_le_sq.mpr
      rw [abs_of_pos (by norm_num : (0:ℝ)<3/4)]
      apply flat_signal ha hs
      rw [Nat.cast_mul]
      linarith only [hd,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) d)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hm)
      (fun _ _ _ => sq_nonneg _)

theorem flat_short {n M H : ℕ} {a : Fin 30} (ha : a.val.Coprime 30)
    (hs : 0 < (samples n a).card) (hm : 5 ≤ M) (hh : 0 < H)
    (h : 64*(H:ℝ) ≤ ((n:ℝ)/3)^(11/2:ℝ)) :
    9/4 ≤ bandMean flat (samples n a) M H := by
  rw [bandMean,le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _d ∈ Ioc H (2*H), (9/4:ℝ) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*H-H=H by omega,mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun d hd => flat_mass ha hs hm ?_
      have hu : (d:ℝ) ≤ 2*H := by exact_mod_cast (mem_Ioc.mp hd).2
      linarith

theorem model_separation : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    bandMean flat (samples n a) (length n) (n^6) ≤ 1/(n:ℝ)^(1/5400:ℝ) ∧
    usable n (length n) ∧
    ∀ H, usable n H → ∀ d ≤ 2*H, 9/4 ≤ bandMass flat (samples n a) (length n) d := by
  have ht : (0:ℝ) < 1/5400 := by norm_num
  filter_upwards [data_long ht le_rfl,scale_eventually ht le_rfl,usable_self,
    usable_small,length_ok,sample_degree,eventually_ge_atTop 576] with n hl hs hw hu hm hn hN
  intro a ha
  refine ⟨hl a ha flat (flat_data ha) _ _ hs.2.2.2.2 (by norm_num),hw,?_⟩
  intro H hh d hd
  have h₁ : 5 ≤ length n := by
    have := hm.1
    unfold length at this ⊢
    omega
  apply flat_mass ha ((Nat.zero_le _).trans_lt (hn a ha)) h₁
  have hl' : (d:ℝ) ≤ 2*H := by exact_mod_cast hd
  have hy : 576 ≤ (n:ℝ) := by exact_mod_cast hN
  have ht' : (H:ℝ) < n := lt_of_le_of_lt
    (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) H) (hu H hh)
  have he : ((n:ℝ)/3)^2 ≤ ((n:ℝ)/3)^(11/2:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  linarith only [ht',hl',he,mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α:=ℝ) n)]

end HeckeShadow.Pole
