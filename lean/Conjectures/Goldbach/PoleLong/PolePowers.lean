import Conjectures.Goldbach.PoleLong.PoleScale
import Conjectures.Goldbach.PoleLong.PoleStride

/-! Failure on one class forces large power differences for every step.
The top step uses no fixed list of small powers. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter HeckeSparseMoments Jacobi

theorem length_ok : ∀ᶠ n : ℕ in atTop,
    4 ≤ length n ∧ 256*((length n * length n:ℕ):ℝ)^2 ≤ cutoff n := by
  have ht : Tendsto (fun n : ℕ => (Real.log n)^(1/8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop 10000000000000)] with n hn
  let t := (Real.log n)^(1/8:ℝ)
  change 10000000000000 ≤ t at hn
  have ht₁ : 1 ≤ t := by linarith
  have ht₀ : 0 ≤ t := by linarith
  have hw : (length n:ℝ) ≤ 128 * t := by
    unfold length deg
    push_cast
    linarith [Nat.floor_le ht₀]
  have he : t^7 = (Real.log n)^(7/8:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (Real.log_natCast_nonneg _)]
    norm_num
  have h₃ : 32 * 256 * (128:ℝ)^4 ≤ t^3 := by
    have he' : t^1 ≤ t^3 := pow_le_pow_right₀ ht₁ (by decide)
    rw [pow_one] at he'
    linarith
  constructor
  · have hh : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht₁)
    change 4 ≤ 64 * (2 * ⌊t⌋₊)
    omega
  · unfold cutoff
    rw [← he]
    rw [Nat.cast_mul]
    calc
      _ ≤ 256 * (128*t * (128*t))^2 := by gcongr
      _ ≤ t^7/32 := by linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ t^4 by positivity)]
      _ ≤ _ := by linarith [Real.add_one_le_exp (t^7/32)]

def atPower (p j : ℕ) := (coeffTau (p^j):ℝ) / ((p^j:ℕ):ℝ)^(11/2:ℝ)

def powerGap (S : Finset ℕ) (m : ℕ) : ℝ :=
  (∑ p ∈ S, (atPower p (2*m) - atPower p (2*m-2))) / (2*S.card)

theorem powerGap_eq {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {m : ℕ} (hm : 0 < m) : powerGap S m = coeff S m / S.card := by
  have h (p : ℕ) (hp : p ∈ S) :
      atPower p (2*m) - atPower p (2*m-2) = 2 * EvenKernel.wave m (angle p) := by
    have he (j : ℕ) : atPower p j = DeltaMean.a (p^j) := by
      rw [atPower,coeffTau_eq (pow_pos (hs p hp).pos _)]
      rfl
    rw [he,he,EvenKernel.wave,← arithCos_eq (hs p hp)]
    obtain ⟨k,hk⟩ : ∃ k, 2*m = k+2 := ⟨2*m-2,by omega⟩
    rw [hk,arithCos,Nat.add_sub_cancel]
    ring
  rw [powerGap,sum_congr rfl h,← mul_sum,coeff]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)

def mass (S : Finset ℕ) (M d : ℕ) :=
  ∑ k ∈ Ico 1 M, (powerGap S (k*d))^2

theorem mass_large {n d : ℕ} {a : Fin 30} (ha : a.val.Coprime 30)
    (hn : 4032 ≤ n) (hm : 0 < length n) (hd : 0 < d)
    (hM : 256*((length n*d:ℕ):ℝ)^2 ≤ cutoff n) (hp : 0 < (samples n a).card)
    (hc : ((samples n a).card:ℝ)^2 ≤ 4*deg n * near n (samples n a)) :
    2 ≤ mass (samples n a) (length n) d := by
  let S := samples n a
  have hs : S ⊆ central n :=
    fun _ hi => (mem_filter.mp (in_left ha hi).1).1
  have hz : 0 < (S.card:ℝ) := by exact_mod_cast hp
  calc
    (2:ℝ) ≤ (∑ k ∈ Ico 1 (length n), (coeff S (k*d))^2) / (S.card:ℝ)^2 :=
      (le_div_iff₀ (pow_pos hz _)).mpr (stride_large hn hm hd hM hs hc)
    _ = mass S (length n) d := by
      rw [sum_div,mass]
      refine sum_congr rfl fun k hk => ?_
      rw [powerGap_eq (sample_proper ha).1 (Nat.mul_pos (mem_Ico.mp hk).1 hd),div_pow]

theorem failure_powers : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    ∃ a : Fin 30, a.val.Coprime 30 ∧ ∀ d : ℕ, 0 < d → d ≤ length n →
      2 ≤ mass (samples n a) (length n) d := by
  filter_upwards [obstruction,length_ok,eventually_ge_atTop 4032] with n hf hw hn
  intro he hfail
  obtain ⟨a,ha,hp,_,hc⟩ := hf he hfail
  refine ⟨a,ha,?_⟩
  intro d hd hu
  exact mass_large ha hn (by have := hw.1; omega) hd
    (le_trans (by gcongr) hw.2) hp hc

def Sparse : Prop := ∀ᶠ n : ℕ in atTop, Even n →
  ∀ a : Fin 30, a.val.Coprime 30 → ∃ d : ℕ, 4 ≤ d ∧ d ≤ length n ∧
    mass (samples n a) (length n) d < 2

theorem from_sparse (h : Sparse) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [failure_powers,h] with n hf hs
  intro he
  by_contra hn
  obtain ⟨a,ha,hb⟩ := hf he hn
  obtain ⟨d,hd,hu,ht⟩ := hs he a ha
  exact ht.not_ge (hb d (by omega) hu)

end HeckeShadow.Pole
