import Conjectures.TriangleLogSaving.Gi03.Weights
import Conjectures.TriangleLogSaving.Gi03.MoveRows
import Conjectures.TriangleLogSaving.Fb11.BridgeParseval

noncomputable section
open Finset Filter FB11
open scoped Classical
namespace GIB

theorem log_grows : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem window_pos : ∀ᶠ X : ℕ in atTop, 1 ≤ H X := by
  filter_upwards [log_grows.eventually (eventually_ge_atTop 1)] with X h
  have hx : (1:ℝ) ≤ (H X:ℝ) := (one_le_pow₀ h).trans
    (show L X ^ 10 ≤ (H X:ℝ) from Nat.le_ceil _)
  exact_mod_cast hx

theorem small_wt (a : ℝ) (ha : 0 < a) : ∀ᶠ X : ℕ in atTop,
    (∑ p ∈ FB.packet (K X), ‖FB.wt p.1‖^2) ≤ a * L X ^ 2 := by
  filter_upwards [floor_kgrows 1, log_grows.eventually (eventually_ge_atTop 2),
      log_grows.eventually (eventually_ge_atTop (8^4/a^4))] with X hk hL hb
  have hl : 1 ≤ L X := by linarith
  have hpos : 0 < L X := by linarith
  have hu : (H X:ℝ) < (L X)^10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk' : (K X:ℝ) ≤ L X ^ 6 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    have hsq : (K X:ℝ)^2 ≤ H X := by exact_mod_cast Nat.sqrt_le' (H X)
    calc
      _ ≤ 2 * L X ^ 10 := by linarith only [hsq,hu,one_le_pow₀ (n := 10) hl]
      _ ≤ L X * L X ^ 10 := by gcongr
      _ = L X ^ 11 := by ring
      _ ≤ (L X ^ 6) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hl (by decide)
  refine (wt_energy _ hk).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), show (1:ℝ)/4*(4:ℕ) = 1 by norm_num,
    Real.rpow_one]
  have ht : 8^4 ≤ L X * a^4 := (div_le_iff₀ (by positivity)).mp hb
  calc
    _ ≤ (L X * a^4) * L X ^ 6 := mul_le_mul ht hk' (by positivity) (by positivity)
    _ = a^4 * L X^7 := by ring
    _ ≤ a^4 * L X^8 := by gcongr; norm_num
    _ = _ := by ring

theorem packet_cost (a : ℝ) (ha : 0 < a) : ∀ᶠ X : ℕ in atTop,
    ∀ Y : ℕ, valid X Y → ∀ B : Finset ℕ, B ⊆ J X Y →
    (∑ p ∈ FB.packet (K X), ‖FB.wt p.1‖ * ‖osc B (FB.freq p)‖) ≤
      a * L X * H X := by
  filter_upwards [packet_bound, small_wt (a^2/2) (by positivity),
    log_grows.eventually (eventually_ge_atTop 1)] with X hs hw hl
  intro Y hv B hb
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact (mul_le_mul hw (hs Y hv B hb) (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq (by ring)

def Mean (f : ℕ → ℕ → ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y →
    ∀ B : Finset ℕ, B ⊆ J X Y → ‖∑ n ∈ B, f X Y n‖ ≤ δ * H X * X / L X

def signal (R : Rows) (a : ℝ) := ∑ r ∈ R, PF.phase a (r.1*r.2)
def gs (Y : ℕ) (a : ℝ) := ∑ p ∈ primes Y, PF.phase a p
def pred (R : Rows) (X n : ℕ) := ∑ r ∈ R, FB.ram (K X) (n-r.1*r.2)
def Tracks (s : ℕ → Rows) (d : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y → ∀ p ∈ FB.packet (K X),
    ‖signal (s (anchor Y)) (FB.freq p) - (d:ℂ) * gs (anchor Y) (FB.freq p)‖ ≤ C*X/L X^2

theorem family_sub {s : ℕ → Rows} (hs : family s) (n : ℕ) : s n ⊆ rows n := by
  rcases hs with rfl|rfl|rfl
  · exact filter_subset _ _
  · exact filter_subset _ _
  · exact (filter_subset _ _).trans (filter_subset _ _)

private lemma p_sub {n x : ℕ} (h : x ≤ n) (a : ℝ) :
    PF.phase (-a) (n-x) = PF.phase a x * PF.phase (-a) n := by
  unfold PF.phase
  rw [← Complex.exp_add,Nat.cast_sub h]
  congr 1
  push_cast
  ring

private theorem model_expr {ι : Type} (f : ι → ℕ) (S : Finset ι) (X n : ℕ)
    (hs : ∀ i ∈ S, f i ≤ n) :
    (∑ i ∈ S, FB.ram (K X) (n-f i)) =
      ∑ p ∈ FB.packet (K X), FB.wt p.1 *
        (∑ i ∈ S, PF.phase (FB.freq p) (f i)) * PF.phase (-FB.freq p) n := by
  unfold FB.ram
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun i hi => by rw [p_sub (hs i hi),mul_assoc]

theorem model_diff {s : ℕ → Rows} (hs : family s) {X Y : ℕ} (hv : valid X Y)
    (B : Finset ℕ) (hb : B ⊆ J X Y) (d : ℝ) :
    (∑ n ∈ B, (pred (s (anchor Y)) X n - (d:ℂ) * proxy X Y n)) =
      ∑ p ∈ FB.packet (K X), FB.wt p.1 *
        (signal (s (anchor Y)) (FB.freq p) - (d:ℂ) * gs (anchor Y) (FB.freq p)) *
          osc B (FB.freq p) := by
  unfold osc
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have h := (Move.from_window hv (hb hn)).2.1
  unfold proxy pred
  rw [model_expr (fun r : ℕ × ℕ => r.1*r.2) _ X n (fun r hr => by
      have := (Move.row_info (family_sub hs _ hr)).2.2.2.2
      omega),model_expr (fun p : ℕ => p) (primes (anchor Y)) X n (fun p hp => by
        have := (mem_filter.mp hp).2.2.1
        change p ≤ n
        omega),mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold signal gs
  ring

theorem model_mean {s : ℕ → Rows} {d : ℝ} (hs : family s) (h : Tracks s d) :
    Mean fun X Y n => pred (s (anchor Y)) X n - (d:ℂ) * proxy X Y n := by
  obtain ⟨C,hC,htr⟩ := h
  intro δ hδ
  filter_upwards [htr, packet_cost (δ/C) (by positivity),
    log_grows.eventually (eventually_ge_atTop 1)] with X ht hp hl
  intro Y hv B hb
  have hL : 0 < L X := by linarith
  rw [model_diff hs hv B hb d]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ FB.packet (K X), C*X/L X^2 * (‖FB.wt p.1‖ * ‖osc B (FB.freq p)‖) := by
      refine sum_le_sum fun p hmem => ?_
      rw [norm_mul,norm_mul,mul_left_comm (C*X/L X^2),← mul_assoc]
      gcongr
      exact ht Y hv p hmem
    _ ≤ C*X/L X^2 * (δ/C * L X * H X) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hp Y hv B hb) (by positivity)
    _ = _ := by field_simp
end GIB
end
