import Conjectures.Collatz.InverseGridSplit.Asymptotic

/- The radius estimate is uniform in the endpoint and in the size of
the cut. In this application m=k² and n=m+2k. -/
noncomputable section
namespace IGRID
open Finset Real IRAD

def Y (k y : ℕ) : Prop := 3^k < y ∧ y < 2*3^k ∧ y % 3 ≠ 0
def level (k H : ℕ) := min (2*k) (Nat.log 2 H)
def mass (k : ℕ) (S : Finset ℕ) := ((q k * S.card:ℕ):ℝ) / ((k^2).choose k:ℝ)
def ball (k y H : ℕ) := hits (k^2+2*k) (k^2) k y H
def value (k H : ℕ) := exp ((level k H:ℝ)/k)

variable {k y H D : ℕ}

theorem levels (hk : 3^10 ≤ k) :
    ∃ L : ℕ, 4 ≤ L ∧ k ≤ 3^(L*(L+1)/2) ∧ 3^(L+4)*k ≤ k^2 := by
  let L := Nat.log 3 k - 4
  have hlog := Nat.le_log_of_pow_le (by decide) hk
  have hh : 6 ≤ L := by unfold L; omega
  have he : L+4 = Nat.log 3 k := by unfold L; omega
  have hp := Nat.pow_log_le_self 3 (show k ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 3) k
  rw [← he] at hp hu
  refine ⟨L,by omega,hu.le.trans (Nat.pow_le_pow_right (by decide) ?_),?_⟩
  · have h : 2*(L+4+1) ≤ L*(L+1) := by nlinarith
    omega
  · rw [sq]
    exact Nat.mul_le_mul_right _ hp

theorem mass_mono (k : ℕ) {S T : Finset ℕ} (h : S ⊆ T) : mass k S ≤ mass k T :=
  div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left (q k) (card_le_card h))
    (base_pos k).le

theorem ball_approx (hk : 3^10 ≤ k) (hy : Y k y) (hH : 0 < H) :
    |mass k (ball k y H) - value k H| ≤ 124*scale k := by
  obtain ⟨L,hl,hc,hn⟩ := levels hk
  have hkp : 0 < k := by omega
  have he := radius hkp hH (Nat.le_add_right (k^2) (2*k)) hl hc hn hy.1 hy.2.1 hy.2.2
  let d := level k H
  have hm : min (k^2+2*k) (k^2+Nat.log 2 H) = k^2+d := by unfold d level; omega
  dsimp only at he
  rw [hm] at he
  have hv : 120*(k:ℝ)/((k^2+d:ℕ):ℝ) ≤ 120/(k:ℝ) := by
    rw [Nat.cast_add,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨hu,ha⟩ := ratio_approx (show 2 ≤ k by omega) (show d ≤ 2*k from min_le_left _ _)
  have hs := mul_le_mul (he.trans hv) hu (ratio_pos _ _).le (by positivity)
  rw [← abs_of_pos (ratio_pos k d),← abs_mul] at hs
  have eq : (((q k * (ball k y H).card:ℕ):ℝ) / ((k^2+d).choose k:ℝ) - 1) * ratio k d =
      mass k (ball k y H) - ratio k d := by
    unfold ratio mass
    rw [sub_mul,one_mul,← mul_div_assoc,div_mul_cancel₀ _ (shift_pos k d).ne']
  change |(((q k * (ball k y H).card:ℕ):ℝ) / ((k^2+d).choose k:ℝ) - 1) * ratio k d| ≤ _ at hs
  rw [eq] at hs
  change |mass k (ball k y H) - exp ((d:ℝ)/k)| ≤ _
  refine (abs_sub_le _ (ratio k d) _).trans ?_
  unfold scale at *
  rw [show 120 / (k:ℝ) * exp 4 = 120 * (exp 4 / k) by ring] at hs
  linarith only [ha,hs]

theorem level_mono (k : ℕ) (h : H ≤ D) : level k H ≤ level k D :=
  min_le_min le_rfl (Nat.log_mono_right h)

theorem level_twice (k : ℕ) (hH : 0 < H) : level k (2*H) ≤ level k H + 1 := by
  unfold level
  rw [mul_comm 2 H,Nat.log_mul_base (by decide) hH.ne']
  omega

theorem value_gap (hk : 0 < k) (h : H ≤ D) (hu : D ≤ 2*H) (hH : 0 < H) :
    |value k D - value k H| ≤ scale k := by
  have h4 (t : ℕ) : (level k t:ℝ)/k ≤ 4 := by
    rw [div_le_iff₀ (by positivity : 0 < (k:ℝ))]
    exact_mod_cast (show level k t ≤ 4*k from (min_le_left _ _).trans (by omega))
  have h1 : (level k H:ℝ) ≤ level k D := by exact_mod_cast level_mono k h
  have h2 : (level k D:ℝ) ≤ (level k H:ℝ) + 1 := by
    exact_mod_cast (level_mono k hu).trans (level_twice k hH)
  refine (exp_lip (h4 D) (h4 H)).trans ?_
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<k),
    abs_of_nonneg (sub_nonneg.mpr h1),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (exp_pos _).le (by linarith))
    (by positivity)

end IGRID
end
