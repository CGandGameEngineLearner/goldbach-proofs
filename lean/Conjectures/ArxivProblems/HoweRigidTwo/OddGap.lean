import Conjectures.ArxivProblems.HoweRigidTwo.Band07

/-! Bounds for the odd repetition count. Sixteen times the count pays
for the larger conditional marginals. Three times the count pays for the
loss in the lower bound on the mass. -/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.OldGap
open NeighbourClass OldProjection NeighbourPhysical RoughSize

variable {d Q R E L : ℕ} [NeZero d] [NeZero Q] [NeZero R] {p q e : ℝ}

private theorem cube_bound {G H : ℝ} (hg : 1 ≤ G) (hh : 1 ≤ H) (l : ℕ) :
    (1/G/H/2)^(3*l) ≤ (1/G/H/8)^l := by
  have hg' : 0 < G := by linarith
  have hh' : 0 < H := by linarith
  have hb : 1/G/H ≤ 1 := by
    rw [div_div]
    exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hg hh) (by positivity)
  have hc := pow_le_of_le_one (by positivity : (0:ℝ) ≤ 1/G/H) hb (by decide : 3 ≠ 0)
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_pow]
  simpa only [show (2:ℝ)^3 = 8 by norm_num] using div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 2^3)

theorem old_card (K : Subgroup (ZMod Q)ˣ) (E : ℕ) :
    Fintype.card (oldGroup (ZMod d)ˣ K E) ≤ d * Q := by
  rw [Fintype.card_prod]
  refine Nat.mul_le_mul (unit_card d) (le_trans ?_ (unit_card Q))
  exact Fintype.card_le_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

theorem gap_of_bounds (B : Finset ℕ) (K : Subgroup (ZMod Q)ˣ)
    (hwide : 16 * oddPart E ≤ L)
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1/2) (he : 0 ≤ e)
    (hs : 0 < B.card) (hes : e ≤ B.card)
    (hcoll : 64 * L * (B.card : ℝ) *
      (p * Fintype.card (lateGroup (ZMod R)ˣ (oddPart E)))^2 ≤ 1)
    (hlog : ((L : ℝ) + 1) * Real.log (2 * Fintype.card (V d Q R)) < p*e/4) :
    Gap B p q e E R K d := by
  let G := oldGroup (ZMod d)ˣ K E
  let H := lateGroup (ZMod R)ˣ (oddPart E)
  have hg : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  have hh : (1:ℝ) ≤ Fintype.card H := by exact_mod_cast (show 1 ≤ Fintype.card H from Fintype.card_pos)
  constructor
  · refine ⟨4 * (B.card : ℝ) * (8*p*Fintype.card H), by positivity, ?_, ?_⟩
    · exact le_of_eq (by ring)
    · change 64 * L * (B.card : ℝ) * (p * Fintype.card H)^2 ≤ 1 at hcoll
      have hl : 16 * (oddPart E : ℝ) ≤ L := by exact_mod_cast hwide
      have hc : 64 * (16 * (oddPart E : ℝ)) * B.card * (p * Fintype.card H)^2 ≤ 1 := by
        refine le_trans ?_ hcoll
        gcongr
      linarith only [hc]
  · have hc : Fintype.card G * Fintype.card H ≤ Fintype.card (V d Q R) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_le_of_surjective (dualProject K E) (dualProject_surj K E)
    have hl : ((↑(3*oddPart E : ℕ) : ℝ) + 1) * Real.log (2 * Fintype.card (V d Q R)) < p*e/4 := by
      refine lt_of_le_of_lt ?_ hlog
      have hv : (1:ℝ) ≤ Fintype.card (V d Q R) := by
        exact_mod_cast (show 1 ≤ Fintype.card (V d Q R) from Fintype.card_pos)
      exact mul_le_mul_of_nonneg_right
        (add_le_add (by exact_mod_cast (show 3 * oddPart E ≤ L by omega)) le_rfl)
        (Real.log_nonneg (by linarith))
    have h := fourier_gap B.card (3*oddPart E) 0
      (G := Fintype.card G) (H := Fintype.card H) hp.le hpq hq he hes
      (by simpa using hg) hh (by exact_mod_cast hc) hl
    rw [pow_zero,one_mul] at h
    rw [Fintype.card_prod (α := G) (β := H),Nat.cast_mul]
    exact h.trans_le (mul_le_mul_of_nonneg_left (cube_bound hg hh _) (by positivity))

end RigidTwo.OldGap
