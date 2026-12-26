import Conjectures.TriangleLogSaving.Is5.Z03Mangoldt

section PartExcess
noncomputable section
namespace Swing
open Shape Extend Finset Filter
open scoped Classical
variable {C : ℝ} {R : ℕ → Bool} {N m j : ℕ}

def ratio (R : ℕ → Bool) (N : ℕ) := |change R N| / ((N:ℝ)*Real.log N^2)
lemma excess (hc : 1 ≤ C) (hN : 4 ≤ N) (he : 2^m + 2^m = N)
    (ho : ∀ t ≤ N, |∑ n ∈ Icc 1 t, center n| ≤ C * Real.sqrt N * (Real.log N)^2)
    (ha : (∑ n ∈ sectionAt R N, increase n) ≤ reserve)
    (hd : ((sectionAt R N).card:ℝ) ≤ 4*size R m)
    (hk : charge C j * Real.sqrt N * (Real.log N)^3 < size R m) :
    (j:ℝ) < ratio R N := by
  have hl := log_big hN
  have hp : 0 < Real.log N := zero_lt_one.trans_le hl
  have hs : 0 < Real.sqrt N := by positivity
  have hx := (mass_upper R N).trans (mul_le_mul_of_nonneg_right hd hp.le)
  have hy := (mass_upper (added R) N).trans (mul_le_mul_of_nonneg_right (few ha) hp.le)
  have hu : size R m / 2 ≤ mass R (2^m) := by
    apply le_trans _ (mass_lower R (2^m))
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
  have hh := margin hc (Nat.cast_nonneg j) hs hl hk hx hy (mass_nn _ _) hu
  rw [Real.sq_sqrt (Nat.cast_nonneg _),mul_assoc] at hh
  rw [ratio,lt_div_iff₀ (by positivity)]
  exact hh.trans_le ((lower R he.le ho).trans (le_abs_self _))

theorem swings (hn : value (quotient R) < 0)
    (ha : ∀ N, (∑ n ∈ sectionAt R N, increase n) ≤ reserve) (j : ℕ) :
    ∃ m : ℕ, j+2 ≤ m ∧ (j:ℝ) < ratio R (2^m) := by
  obtain ⟨C,hC,ho⟩ := ordinary
  have hh := late (zero_lt_one.trans_le (charge_big hC (Nat.cast_nonneg j)))
  obtain ⟨k,hk⟩ := eventually_atTop.1 hh
  obtain ⟨m,hm,hs,hd⟩ := often hn (max k (j+1))
  have h1 : j+2 ≤ m+1 := by omega
  have h2 : 4 ≤ 2^(m+1) := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2 ≤ m+1)
  exact ⟨m+1,h1,excess hC h2 (by rw [pow_succ];omega) (ho _ h2) (ha _) hd
    ((hk m (by omega)).trans hs)⟩
end Swing
end
end PartExcess

section PartWitness
noncomputable section
namespace Swing
open Shape Shape.Fill Extend Finset BH04
open scoped Classical

theorem witness (hRH : RiemannHypothesis) :
    ∃ (S : ℕ → Bool) (D : ℝ), Law S D ∧ value (quotient S) < 0 ∧
    ∀ j : ℕ, ∃ m : ℕ, j+2 ≤ m ∧ (j:ℝ) < ratio S (2^m) := by
  obtain ⟨K,hK⟩ := (ready_event hRH).exists
  obtain ⟨R,h⟩ := stack_exists hK
  have ⟨hs,ht⟩ := slope_bounds _ (quotient_one R) h.small_one
  have hm := (h.test.control (capital_pos K) h.summable (by linarith)).delete_seven
  have hf : value (muAF 7 * quotient R) < 0 := by
    rw [h.slow.remove (by decide : 2 ≤ 7)]
    exact mul_neg_of_pos_of_neg (factor_pos (by decide : 2 ≤ 7)) h.negative
  have hn := normalized_neg h.valid hm hf
  exact ⟨_,_,⟨mul_pos (hm.pos.trans_le hm.le) (Real.exp_pos _),
    bound_limit h.valid (by linarith) (by linarith) hm⟩,hn,swings hn (spent h _)⟩
end Swing
end
end PartWitness
