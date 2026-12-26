import Conjectures.SampleCompression.UniformToWeightedCover.Tensor
import Conjectures.SampleCompression.UniformToWeightedCover.Types
import Conjectures.SampleCompression.UniformToWeightedCover.Bounds
namespace SC32
open Finset
open scoped Classical
noncomputable section

-- The type partition and product argument follow the hint in the public task.
-- Only the per-key optimum factors. The joint decoder A is arbitrary.
theorem weighted {C : ℕ} (hc : 0 < C) (hp : partialR C)
    (X : Type) [Fintype X] (H : Set (X → Bool)) (d m : ℕ)
    (hd : 0 < d) (hv : vc H d) (hm : 16*(C*d) ≤ m)
    (w : Sample X → ℝ) (hw : ∀ S, 0 ≤ w S) (hs : ∀ S, ¬valid H m S → w S = 0) :
    let x := (m : ℝ) / (C*d : ℕ)
    ∃ D : Table X, (1 / (Real.exp 1 * x^3))^(C*d) * (∑ S, w S) ≤
      ∑ S, w S * ∑ T ∈ S.powerset, if fits (D T) S then (1/x^2)^T.card else 0 := by
  intro x
  let k := C*d
  have hk : 0 < k := Nat.mul_pos hc hd
  have hm0 : 0 < m := lt_of_lt_of_le (Nat.mul_pos (by decide) hk) hm
  have hx : 0 < x := div_pos (by exact_mod_cast hm0) (by exact_mod_cast hk)
  let z := 1/x^2
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨D,hD⟩ := best w z
  have hr := revenue_pos hw hz.le D
  refine ⟨D,?_⟩
  rw [← unpack_score]
  change (1 / (Real.exp 1 * x^3))^k * (∑ S, w S) ≤ revenue w z D
  rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity)]
  apply root_bound (sum_nonneg fun S _ => hw S) (by positivity) (Fintype.card (Sample X))
  intro n hn
  refine group_bound n hw _ (by positivity) ?_
  intro F v hv0 he hvp
  have hf (s : Fin n → Sample X) (hs' : s ∈ F) (i : Fin n) : valid H m (s i) := by
    by_contra bad
    have h0 : (∏ j, w (s j)) = 0 := prod_eq_zero (mem_univ i) (hs _ bad)
    exact hvp.ne' ((he s hs').symm.trans h0)
  obtain ⟨A,hA⟩ := recover hp hn hd hv (by omega : 2*(C*d) ≤ m) F hf
  let E := F.filter fun s => served A (n*k) (assemble s)
  have hcount : (F.card : ℝ) ≤ ((n*m).choose (n*k) : ℝ) * (E.card : ℝ) := by
    exact_mod_cast hA
  have hpay : (E.card : ℝ) * (v * z^(n*k)) ≤ (revenue w z D)^n := by
    calc
      _ = ∑ _s ∈ E, v * z^(n*k) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ s ∈ E, ∑ t, pay w z A s t := by
        apply sum_le_sum
        intro s h
        obtain ⟨hf',ha'⟩ := mem_filter.mp h
        rw [← he s hf']
        exact payment hw hz.le A s ha'
      _ ≤ _ := tensor hw hz.le hD A E
  apply le_of_mul_le_mul_right _ (pow_pos hz (n*k))
  calc
    _ = (F.card : ℝ) * (v * z^(n*k)) := by ring
    _ ≤ (((n*m).choose (n*k) : ℝ) * (E.card : ℝ)) * (v * z^(n*k)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ((n*m).choose (n*k) : ℝ) * (E.card * (v * z^(n*k))) := by ring
    _ ≤ (Real.exp 1*x)^(n*k) * (revenue w z D)^n :=
      mul_le_mul (choose_bound n m k hn hk) hpay (by positivity) (by positivity)
    _ = _ := by
      have eq : Real.exp 1 * x = (Real.exp 1 * x^3) * z := by
        unfold z
        field_simp
      rw [eq,mul_pow,mul_pow ((Real.exp 1 * x^3)^k),← pow_mul,Nat.mul_comm k n]
      ring

end
end SC32
