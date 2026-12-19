import Conjectures.Goldbach.PoleLong.PoleLong

/-! Windows where averaging suffices for the original statement. Prime steps
above the grid width make the frequency map injective. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter HeckeSparseMoments Jacobi

def usable (n H : ℕ) : Prop :=
  length n ≤ H ∧ 256 * ((length n*(2*H):ℕ):ℝ)^2 ≤ cutoff n

theorem usable_self : ∀ᶠ n : ℕ in atTop, usable n (length n) := by
  have ht : Tendsto (fun n : ℕ => (Real.log n)^(1/8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop 100000)] with n hn
  let t := (Real.log n)^(1/8:ℝ)
  change 100000 ≤ t at hn
  have ht₀ : 0 ≤ t := by linarith
  have hw : (length n:ℝ) ≤ 128 * t := by
    unfold length deg
    push_cast
    linarith [Nat.floor_le ht₀]
  have he : t^7 = (Real.log n)^(7/8:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (Real.log_natCast_nonneg _)]
    norm_num
  have hh : 32 * 1024 * (128:ℝ)^4 ≤ t^3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn 3)
  refine ⟨le_rfl,?_⟩
  unfold cutoff
  rw [← he]
  push_cast
  calc
    _ ≤ 256*(128*t*(2*(128*t)))^2 := by gcongr
    _ ≤ t^7/32 := by linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ t^4 by positivity)]
    _ ≤ _ := by linarith [Real.add_one_le_exp (t^7/32)]

theorem usable_small : ∀ᶠ n : ℕ in atTop, ∀ H, usable n H → (H:ℝ)^2 < n := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [length_ok,h,eventually_ge_atTop 1] with n hw hl hn
  change 1 ≤ Real.log n at hl
  intro H hu
  have hc : cutoff n ≤ (n:ℝ) := by
    rw [cutoff,← Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.rpow_le_self_of_one_le hl (by norm_num : (7/8:ℝ) ≤ 1)]
  have hm : 1 ≤ length n := by have := hw.1; omega
  have ht : H ≤ length n*(2*H) :=
    le_trans (by omega : H ≤ 2*H) (Nat.le_mul_of_pos_left _ hm)
  have hb : 0 < H := hm.trans hu.1
  calc
    _ < 256*(H:ℝ)^2 := by linarith only [sq_pos_of_pos (show 0 < (H:ℝ) by positivity)]
    _ ≤ 256*((length n*(2*H):ℕ):ℝ)^2 := by gcongr
    _ ≤ _ := hu.2.trans hc

def primeSteps (H : ℕ) := (Ioc H (2*H)).filter Nat.Prime
def products (M H : ℕ) := (grid M (primeSteps H)).image fun z => z.2*z.1

theorem primes_present {H : ℕ} (hh : 0 < H) : (primeSteps H).Nonempty := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul H hh.ne'
  exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,hp⟩⟩

theorem prime_injective {M H : ℕ} (hm : M ≤ H) :
    Set.InjOn (fun z : ℕ × ℕ => z.2*z.1) ↑(grid M (primeSteps H)) := by
  intro x hx y hy he
  have hh (d : ℕ) (hd : d ∈ primeSteps H) : d.Prime ∧ M ≤ d :=
    ⟨(mem_filter.mp hd).2,hm.trans (mem_Ioc.mp (mem_filter.mp hd).1).1.le⟩
  exact card_le_one.mp (prime_hits hh (y.2*y.1)) x (mem_filter.mpr ⟨hx,he⟩)
    y (mem_filter.mpr ⟨hy,rfl⟩)

theorem distinct_sum (S : Finset ℕ) {M H : ℕ} (hm : M ≤ H) :
    ∑ m ∈ products M H, (powerGap S m)^2 = ∑ d ∈ primeSteps H, mass S M d := by
  rw [products,sum_image (prime_injective hm),grid,sum_product]
  rfl

theorem distinct_count {M H : ℕ} (hm : M ≤ H) :
    (products M H).card = (primeSteps H).card * (M-1) := by
  rw [products,card_image_of_injOn (prime_injective hm),grid,card_product,Nat.card_Ico]

theorem failure_windows : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    ∃ a : Fin 30, a.val.Coprime 30 ∧ ∀ H, usable n H →
      ∀ d ∈ Ioc H (2*H), 2 ≤ mass (samples n a) (length n) d := by
  filter_upwards [obstruction,length_ok,eventually_ge_atTop 4032] with n hf hw hn
  intro he hfail
  obtain ⟨a,ha,hp,_,hc⟩ := hf he hfail
  refine ⟨a,ha,?_⟩
  intro H hu d hd
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hd
  exact mass_large ha hn (by have := hw.1; omega) (by omega)
    (le_trans (by gcongr) hu.2) hp hc

def Distinct : Prop := ∀ᶠ n : ℕ in atTop, Even n →
  ∀ a : Fin 30, a.val.Coprime 30 → ∃ H, usable n H ∧
    ∑ m ∈ products (length n) H, (powerGap (samples n a) m)^2 < 2 * ((primeSteps H).card:ℝ)

theorem from_distinct (h : Distinct) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [failure_windows,h] with n hf hs
  intro he
  by_contra hn
  obtain ⟨a,ha,hb⟩ := hf he hn
  obtain ⟨H,hu,ht⟩ := hs he a ha
  rw [distinct_sum _ hu.1] at ht
  apply ht.not_ge
  calc
    _ = ∑ _d ∈ primeSteps H, (2:ℝ) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun d hd => hb H hu d (mem_filter.mp hd).1

end HeckeShadow.Pole
