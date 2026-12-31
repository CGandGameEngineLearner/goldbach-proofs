import Conjectures.TriangleLogSaving.Gv04.Defs
import Conjectures.TriangleLogSaving.Gv04.Mean

-- Adapted from kamyururi's Gu03: use a shorter progression in the row sum.
open SiftU3 Finset Filter
namespace LiftM

theorem near (ε : ℝ) (he : 0 < ε) : ∃ α : ℝ, 0 < α ∧
    ∀ᶠ n : ℕ in atTop, 1024 ≤ n → ∀ m : ℕ, 0 < m → (∃ j : ℕ, m = 2^j) →
    ((close n m ⌈α * Real.sqrt (Real.log n)⌉₊).card : ℝ) ≤ ε/4 * Y n := by
  obtain ⟨K,hK,N,hN⟩ := SiftU3.scales
  obtain ⟨J,hJ,avg⟩ := mean
  let α := ε/(16*K*J)
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨M,hM⟩ := avg α hα
  refine ⟨α,hα,?_⟩
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,lim.eventually_ge_atTop 16] with n hn hm hl
  intro hb m mp mj
  let L := Real.log n
  let H := ⌈α * Real.sqrt L⌉₊
  let ℓ := Real.sqrt L
  let v := Y n
  have hv : 0 ≤ v := by unfold v Y; positivity
  change 16 ≤ L at hl
  have hl0 : 0 < ℓ := Real.sqrt_pos.mpr (by linarith)
  have hl2 : 4*ℓ ≤ L := by
    have hr : ℓ^2 = L := Real.sq_sqrt (by linarith)
    nlinarith
  obtain ⟨y,t,hy,hy4,ht,hu⟩ := hN n hn hb ℓ le_rfl hl2
  have hit (σ : ℤ) (hs : σ = 1 ∨ σ = -1) :
      SiftU3.hits n m H ℓ σ * ℓ ≤ 2*(K*v)*(J*α*ℓ) := by
    let δ := fun j : ℕ => σ * (j:ℤ) * (2*(m:ℤ))
    unfold SiftU3.hits
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ j ∈ SiftU3.idx n m H σ, 2*(K*v)*SiftU3.penalty (SiftU3.disc n (δ j)) ^ 3 := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hj
        have ne : δ j ≠ 0 := by
          have hm0 : 0 < m := mp
          have hj0 : 0 < j := (Finset.mem_Icc.mp hi).1
          have hs0 : σ ≠ 0 := by omega
          unfold δ
          exact mul_ne_zero (mul_ne_zero hs0 (by positivity)) (by positivity)
        change (δ j).natAbs < n at hd
        have hd0 : 0 < SiftU3.disc n (δ j) :=
          Nat.mul_pos (Int.natAbs_pos.mpr ne) (Int.natAbs_pos.mpr (by omega))
        refine (mul_le_mul_of_nonneg_right
          (SiftU3.rowBound n y t ℓ (δ j) hy hy4 ht) hl0.le).trans ?_
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hu _ hd0) (by norm_num)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hM n hm hb m mp mj σ hs) (by positivity)

  have cov : ((close n m H).card : ℝ) ≤ hits n m H ℓ 1 + hits n m H ℓ (-1) := by
    let D := fun σ => (idx n m H σ).biUnion fun j => rows n ℓ (σ * (j:ℤ) * (2*(m:ℤ)))
    have bound (σ : ℤ) : ((D σ).card:ℝ) ≤ hits n m H ℓ σ := by
      unfold hits
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    have eq : close n m H = D 1 ∪ D (-1) := by
      unfold close D
      rw [biUnion_insert, singleton_biUnion]
    rw [eq]
    exact (show ((D 1 ∪ D (-1)).card:ℝ) ≤ ((D 1).card:ℝ)+(D (-1)).card by
      exact_mod_cast card_union_le (D 1) (D (-1))).trans (add_le_add (bound 1) (bound (-1)))
  apply le_of_mul_le_mul_right _ hl0
  apply (mul_le_mul_of_nonneg_right cov hl0.le).trans
  rw [add_mul]
  refine (add_le_add (hit 1 (Or.inl rfl)) (hit (-1) (Or.inr rfl))).trans_eq ?_
  unfold v α
  field_simp
  ring
end LiftM
