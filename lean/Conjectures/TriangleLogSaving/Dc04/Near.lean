import Conjectures.TriangleLogSaving.Dc04.Scale

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

private theorem nearData {M K j : ℕ} (hM : 0 < M) (hj : j < M)
    (ha : near M ((j:ℝ)/M) K) :
    ∃ b : ℕ, ∃ z : ℤ, b ∈ Icc 1 K ∧ z ∈ Icc (-(K:ℤ)) (2*K) ∧
      (j:ℤ)*b-z*M ∈ Icc (-(K:ℤ)) (K:ℤ) := by
  obtain ⟨b, hb, hk, z, hz⟩ := ha
  have hm : (0:ℝ) < M := by positivity
  rw [← abs_of_pos hm, ← abs_mul] at hz
  simp only [abs_of_pos hm] at hz
  rw [show ((j:ℝ) / M * b - z) * M = j * (b:ℝ) - z * M by field_simp] at hz
  have hd : |(j:ℤ)*b-z*M| ≤ K := by exact_mod_cast hz
  obtain ⟨l, u⟩ := abs_le.mp hd
  refine ⟨b,z,mem_Icc.mpr ⟨hb,hk⟩,mem_Icc.mpr ⟨?_,?_⟩,mem_Icc.mpr ⟨l,u⟩⟩
  · by_contra! hc
    have hun : (1:ℤ) ≤ M := by omega
    nlinarith [mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg b)]
  · by_contra! hc
    have hun : (1:ℤ) ≤ M := by omega
    have hle : (j:ℤ)*b ≤ (M:ℤ)*K := by gcongr
    nlinarith

private theorem nearCount {M K : ℕ} (hM : 0 < M) (hK : 1 ≤ K) :
    ((range M).filter fun (j : ℕ) => near M ((j:ℝ)/M) K).card ≤ 12 * K^3 := by
  let S := (range M).filter fun (j : ℕ) => near M ((j:ℝ)/M) K
  have ex (j : ℕ) (hj : j ∈ S) :=
    nearData hM (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2
  choose! b z hb hz hd using ex
  let P := Icc 1 K ×ˢ (Icc (-(K:ℤ)) (2*K) ×ˢ Icc (-(K:ℤ)) (K:ℤ))
  refine le_trans (b := P.card) ?_ ?_
  · apply card_le_card_of_injOn (fun j => (b j, z j, (j:ℤ)*b j-z j*M))
    · intro j hj
      exact mem_product.mpr ⟨hb j hj,mem_product.mpr ⟨hz j hj,hd j hj⟩⟩
    intro i hi j _ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨a,c,d⟩ := e
    rw [← a, ← c] at d
    have hp := (mem_Icc.mp (hb i hi)).1
    exact_mod_cast mul_right_cancel₀ (by omega : (b i:ℤ) ≠ 0) (sub_left_inj.mp d)
  simp only [P, card_product, Nat.card_Icc, Nat.add_sub_cancel, Int.card_Icc]
  calc
    _ ≤ K * ((4*K)*(3*K)) := by gcongr <;> omega
    _ = _ := by ring

theorem near_card {T M : ℕ} (h : Scale T M) :
    (((range M).filter fun (j : ℕ) => near M ((j:ℝ)/M) (T^400)).card:ℝ) ≤ (T:ℝ)^1300 := by
  have ht := h.pos
  have hk : 1 ≤ T^400 := Nat.succ_le_of_lt (pow_pos ht _)
  have hcast := Nat.cast_le (α := ℝ) |>.mpr (nearCount h.xpos hk)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow] at hcast
  refine hcast.trans ?_
  rw [← pow_mul, show 1300 = 100 + 400 * 3 by decide, pow_add]
  exact mul_le_mul_of_nonneg_right
    ((show (12:ℝ) ≤ T by linarith [h.huge]).trans
      (le_self_pow₀ h.one (by decide))) (by positivity)

end DR
