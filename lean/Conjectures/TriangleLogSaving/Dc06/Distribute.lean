import Conjectures.TriangleLogSaving.Dc06.Proto

open Finset
namespace Spill

variable {m b r C J : ℕ}
variable {M : ℕ → ℕ → ℕ} {L R : ℕ → ℕ × ℕ} {x y : ℕ → ℕ}

private theorem sum_range_mul (F : ℕ → ℕ) (C k : ℕ) (hk : 0 < k) :
    (∑ a ∈ range (C*k), F (a/k)) = (∑ c ∈ range C, F c)*k := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, add_mul]
    congr 1
    calc
      _ = ∑ _a ∈ range k, F C := by
        refine sum_congr rfl fun a ha => ?_
        rw [Nat.mul_comm C k, Nat.mul_add_div hk, Nat.div_eq_of_lt (mem_range.mp ha), add_zero]
      _ = _ := by simp [Nat.mul_comm]

theorem distribute (f : Plan b r m C J M L R x y) (k E : ℕ) (ε : ℝ)
    (he : 0 < E) (ht : 0 < C*k) (h : |2*((C*k:ℕ):ℝ)/E - 1| ≤ ε/(b:ℝ)^2) :
    (1-ε)*E ≤ 2*((C*k:ℕ):ℝ) ∧
    ∀ i < b, ∀ j < b,
      let n := ((range (C*k)).filter fun a => x (a/k) = i ∧ y (a/k) = j).card
      |2*(n:ℝ)/E - (M i j:ℝ)/(b*r:ℕ)| ≤ ε/(b:ℝ)^2 := by
  have hb : (1:ℝ) ≤ b := by exact_mod_cast f.bp
  have hr : (1:ℝ) ≤ r := by exact_mod_cast f.rp
  have hjp := f.pos
  have hk := Nat.pos_of_mul_pos_left ht
  have he' : 0 < (E:ℝ) := by positivity
  constructor
  · have hε : 0 ≤ ε := by
      simpa using (le_div_iff₀ (show 0 < (b:ℝ)^2 by positivity)).mp ((abs_nonneg _).trans h)
    have hle := div_le_self hε (one_le_pow₀ hb (n := 2))
    apply (le_div_iff₀ he').mp
    linarith [(abs_le.mp h).1]
  intro i hi j hj
  dsimp only
  have hmass := f.mass i hi j hj
  have hm : M i j ≤ b*r := by
    apply le_of_mul_le_mul_left _ (show 0 < J from hjp)
    rw [← hmass, Nat.mul_comm J, ← f.size]
    exact (card_filter_le _ _).trans_eq (card_range C)
  have hc : ((range (C*k)).filter fun a => x (a/k) = i ∧ y (a/k) = j).card = J*M i j*k := by
    rw [← hmass, card_filter, card_filter]
    exact sum_range_mul (fun c => if x c = i ∧ y c = j then 1 else 0) C k hk
  have hb' : 0 < ((b*r:ℕ):ℝ) := by push_cast; positivity
  have hm' : (M i j:ℝ)/((b*r:ℕ):ℝ) ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast hm)
  rw [hc, show 2*((J*M i j*k:ℕ):ℝ)/E - (M i j:ℝ)/(b*r:ℕ) =
      (2*((C*k:ℕ):ℝ)/E - 1)*((M i j:ℝ)/(b*r:ℕ)) by
        rw [f.size]
        push_cast
        field_simp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M i j:ℝ)/(b*r:ℕ))]
  exact (mul_le_of_le_one_right (abs_nonneg _) hm').trans h

end Spill
