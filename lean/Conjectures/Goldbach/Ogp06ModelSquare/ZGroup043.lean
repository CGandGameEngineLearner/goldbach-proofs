import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup042

-- JointMoment
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

lemma term_le (hx : 1 ≤ x) (hh : 0 ≤ y) (ht : 0 ≤ T)
    (hu : u ≤ T*y/x + 1) (hk : 0 < κ) (hs : x^(1-κ) ≤ T) :
    u * x^(1-2*κ) ≤ T*(y+1)*(1/x^κ) := by
  have hx0 := zero_lt_one.trans_le hx
  rw [mul_one_div,le_div_iff₀ (by positivity),mul_assoc,← Real.rpow_add hx0,
    show 1-2*κ+κ = 1-κ by ring]
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ x^(1-κ))).trans ?_
  rw [add_mul,one_mul,mul_add,mul_one]
  refine add_le_add ?_ hs
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hx (by linarith : 1-κ ≤ 1))
    (by positivity : 0 ≤ T*y/x)).trans_eq (div_mul_cancel₀ _ hx0.ne')

lemma cell_term (hp : primes P) (hl : l ≠ 0) (hs : S ⊆ Ioc 0 H)
    (ht : ∀ n ∈ S, 0 < (n:ℤ)+l) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < κ) (hc : ∀ n ∈ Ioc 0 H, (jointPart P l n) ^ (1-κ) ≤ H) :
    ((cell P l S a b).card:ℝ) * ((a:ℝ)*b)^(1-2*κ) ≤
      H*((l.natAbs:ℝ)+1)*((1/(a:ℝ)^κ)*(1/(b:ℝ)^κ)) := by
  rcases (cell P l S a b).eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero,zero_mul]; positivity
  obtain ⟨n,hn⟩ := he
  have hx := hc n (hs (mem_filter.mp hn).1)
  rw [jointPart,(mem_filter.mp hn).2.1,(mem_filter.mp hn).2.2] at hx
  rw [div_mul_div_comm,one_mul,← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact term_le (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast ha) (by exact_mod_cast hb)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (cell_count hp hl hs ht ha hb) hk hx

theorem joint_moment (h : Places.Apart l κ) (hp : primes P)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hl : l ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Ioc 0 H →
      (∀ n ∈ S, 0 < (n:ℤ)+l) → (∀ n ∈ S, move l n ≤ H) →
      ∑ n ∈ S, (jointPart P l n)^(1-2*κ) ≤ C*H := by
  obtain ⟨C,hC,hb⟩ := smooth_bound hp hk
  refine ⟨(l.natAbs+1:ℝ)*(C*C),by positivity,?_⟩
  filter_upwards [joint_event h hp hk hk'] with H hc S hs ht hu
  have h1 (n) (hn : n ∈ S) : part P n ∈ sm H P :=
    part_mem hp (mem_Ioc.mp (hs hn)).1 (mem_Ioc.mp (hs hn)).2
  have h2 (n) (hn : n ∈ S) : part P (move l n) ∈ sm H P :=
    part_mem hp (by have := ht n hn;unfold move;omega) (hu n hn)
  refine le_trans (le_of_eq (grouped (part P) (fun n => part P (move l n))
    h1 h2 (fun a b => ((a:ℝ)*b)^(1-2*κ)))) ?_
  refine (sum_le_sum fun a ha => sum_le_sum fun b hb =>
    cell_term hp hl hs ht (sm_pos ha) (sm_pos hb) hk hc).trans ?_
  simp only [← mul_sum,← sum_mul]
  rw [mul_comm _ (H:ℝ)]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hb H) (hb H)
    (sum_nonneg fun _ _ => by positivity) hC.le) (by positivity)
end Twin

end DM
end
