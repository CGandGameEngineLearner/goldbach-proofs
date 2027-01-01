import Conjectures.TriangleLogSaving.Gi03.Base
import Conjectures.TriangleLogSaving.Fb13.Gaps
import Conjectures.Goldbach.SelbergSharpLargeSieve

noncomputable section
namespace GIB
open Finset Filter FB11
open scoped Classical
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann

theorem floor_kgrows (b : ℕ) : ∀ᶠ X : ℕ in atTop, b ≤ K X := by
  have h : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (b:ℝ)),
    h.eventually (eventually_ge_atTop 1)] with X hb hx
  rw [K, Nat.le_sqrt]
  have hq : (b:ℝ)^2 ≤ (H X:ℝ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg b) hb 2).trans
      ((pow_le_pow_right₀ hx (by decide : 2 ≤ 10)).trans (Nat.le_ceil _))
  rw [sq] at hq
  exact_mod_cast hq

private theorem ps_gap {X : ℕ} (hk : 1 ≤ K X)
    {s : Finset FB.Frac} (hs : s ⊆ FB.packet (K X)) :
    CircleSeparated (fun p : ↥s => -FB.freq p.val) (1 / (K X:ℝ)^2) := by
  intro p r hne m
  have hK : (0 : ℝ) < K X := Nat.cast_pos.mpr hk
  rw [neg_sub_neg, div_le_iff₀ (sq_pos_of_pos hK), mul_comm]
  exact FB.gap (K X) _ (hs r.property) _ (hs p.property)
    (fun h => hne (Subtype.ext h.symm)) m

private theorem ps_scalar (X : ℕ) :
    (H X:ℝ) + 1 / (1 / (K X:ℝ)^2) ≤ 2 * (H X:ℝ) := by
  rw [one_div, one_div, inv_inv, two_mul]
  exact add_le_add_right (by exact_mod_cast Nat.sqrt_le' (H X)) _

private theorem ps_exp (Y j : ℕ) (x : ℝ) :
    sieveHalfPhase (2 * ((Y:ℝ) + j) * x) = PF.phase x (Y+j) := by
  unfold sieveHalfPhase PF.phase
  congr 1
  push_cast
  ring

private theorem ps_shift {X Y : ℕ} {B : Finset ℕ} (hB : B ⊆ J X Y) (x : ℝ) :
    ∑ j : Fin (H X), ((if Y+j.val ∈ B then 1 else 0 : ℂ) *
      sieveHalfPhase (2 * ((Y:ℝ) + j.val) * (-x))) = osc B x := by
  have he : (Ico Y (Y + H X)).filter (fun n => n ∈ B) = B := by
    ext n
    exact ⟨fun hn => (mem_filter.mp hn).2, fun hn =>
      mem_filter.mpr ⟨(mem_filter.mp (hB hn)).1,hn⟩⟩
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    (if Y+j ∈ B then 1 else 0 : ℂ) * sieveHalfPhase (2*((Y:ℝ)+j)*(-x)))]
  unfold osc
  conv_rhs => rw [← he, sum_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun j _ => ?_
  rw [ps_exp]
  split <;> simp

theorem packet_bound : PacketBound := by
  filter_upwards [floor_kgrows 1] with X hk
  intro Y _ B hB
  have hK : (0 : ℝ) < K X := Nat.cast_pos.mpr hk
  let a (i : Fin (H X)) : ℂ := if Y+i.val ∈ B then 1 else 0
  have ha : ∑ i, ‖a i‖^2 ≤ (H X:ℝ) := by
    calc
      _ ≤ ∑ _i : Fin (H X), (1:ℝ) := by
        refine sum_le_sum fun i _ => ?_
        unfold a
        split <;> simp
      _ = _ := by simp
  have h := separated_additive_sieve _ _ (by positivity)
    (ps_gap hk (Subset.refl (FB.packet (K X)))) (H X) Y a
  have h' : (∑ p : ↥(FB.packet (K X)), ‖osc B (FB.freq p.val)‖^2) ≤
      2*(H X:ℝ)^2 := by
    simp only [a, ps_shift hB] at h
    refine h.trans ?_
    rw [sq (H X:ℝ), ← mul_assoc]
    exact mul_le_mul (ps_scalar X) ha (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  rw [sum_coe_sort _ (fun p => ‖osc B (FB.freq p)‖^2)] at h'
  exact h'

theorem floor_dual {X : ℕ} (Y : ℕ) (hk : 1 ≤ K X)
    (s : Finset FB.Frac) (hs : s ⊆ FB.packet (K X)) (b : FB.Frac → ℂ) :
    (∑ n ∈ Ico Y (Y + H X), ‖∑ p ∈ s, b p * PF.phase (-FB.freq p) n‖^2) ≤
      (2 * (H X:ℝ)) * ∑ p ∈ s, ‖b p‖^2 := by
  have hK : (0 : ℝ) < K X := Nat.cast_pos.mpr hk
  have h := sieve_dual_energy_bound _ _ (by positivity)
    (ps_gap hk hs) (fun p => b p.val) (H X) Y
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have inner (n : ℕ) :
      (∑ p : ↥s, b p.val * PF.phase (-FB.freq p.val) n) =
        ∑ p ∈ s, b p * PF.phase (-FB.freq p) n :=
    sum_coe_sort s (fun p => b p * PF.phase (-FB.freq p) n)
  simp only [ps_exp, inner, sum_coe_sort s (fun p => ‖b p‖^2)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (ps_scalar X)
    (sum_nonneg fun _ _ => sq_nonneg _))

end GIB
end
