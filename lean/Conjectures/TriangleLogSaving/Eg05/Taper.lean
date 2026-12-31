import Conjectures.TriangleLogSaving.Eg05.CutReplace

open Finset OGPLongProof.High
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

def marks (A : ℕ) := (range (2*A)).filter (mark A)

variable {K A B N s m n : ℕ} [NeZero N]

def rowNorm (m s a : ℕ) (g : ZMod N → ℂ) (β : ℕ → ℂ) :=
  ‖∑ b ∈ range m, β b * dual s g ((a:ZMod N)*b)‖

def Rect (A B s D : ℕ) (g : ZMod N → ℂ) :=
  ∀ β : ℕ → ℂ, (∀ b, ‖β b‖ ≤ 1) →
    (∑ a ∈ marks A, rowNorm B s a g β) ≤ (2:ℝ)*A*B/D

lemma bi_total (B s : ℕ) (g : ZMod N → ℂ) (β : ℕ → ℂ) :
    (∑ a ∈ marks A, rowNorm B s a g β) = (2:ℝ)*A*B * bi A B s (fun _ => g) β := by
  have hb : (B:ℝ) * bi A B s (fun _ => g) β =
      𝔼 a ∈ range (2*A), if mark A a then rowNorm B s a g β else 0 := by
    rw [bi,meanA,mul_expect]
    refine expect_congr rfl fun a _ => ?_
    split_ifs
    · rw [rowNorm,←card_mul_expect,card_range,norm_mul,Complex.norm_natCast] <;> rfl
    · rw [mul_zero]
  rw [mul_assoc _ (B:ℝ),hb,show (2:ℝ)*A = ↑(range (2*A)).card by simp,
    card_mul_expect,marks,sum_filter]

lemma norm_part {F : ℕ → ℂ} (hF : ∀ b, ‖F b‖ ≤ 1) (h : m ≤ n) :
    ‖∑ b ∈ range n, F b‖ ≤ ‖∑ b ∈ range m, F b‖ + ((n-m:ℕ):ℝ) := by
  nth_rw 1 [show n = m+(n-m) by omega]
  rw [sum_range_add]
  exact (norm_add_le ..).trans (add_le_add_right ((norm_sum_le ..).trans
    ((sum_le_card_nsmul _ _ 1 (fun _ _ => hF _)).trans_eq (by simp))) _)

def trunc (n : ℕ) (β : ℕ → ℂ) (b : ℕ) := if b < n then β b else 0

lemma trunc_row (h : m ≤ B) (s a : ℕ) (g : ZMod N → ℂ) (β : ℕ → ℂ) :
    rowNorm B s a g (trunc m β) = rowNorm m s a g β := by
  have ht : (range B).filter (fun b => b < m) = range m := by
    ext b; simp only [mem_filter,mem_range]; omega
  rw [rowNorm,rowNorm,←ht,sum_filter]
  simp only [trunc,ite_mul,zero_mul]

variable {g : ZMod N → ℂ} {β : ℕ → ℂ}

lemma taper_one (hg : ∀ x, ‖g x‖ ≤ 1) (hb : ∀ b, ‖β b‖ ≤ 1)
    (hk : 0 < K) (hm : m ≤ B) (a s : ℕ) :
    rowNorm m s a g β ≤
      (∑ i ∈ range K, rowNorm B s a g (trunc (i*(B/K+1)) β)) + ↑(B/K+1:ℕ) := by
  let L := B/K+1
  have hp : 0 < L := Nat.succ_pos _
  have hl : B < K*L := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
    |>.trans_eq (Nat.mul_comm L K)
  let i := m/L
  have hi : i ∈ range K := mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (hm.trans_lt hl))
  have hh : i*L ≤ m := Nat.div_mul_le_self _ _
  have hu : m-i*L ≤ L := by
    have hu := Nat.div_add_mod m L
    rw [Nat.mul_comm L] at hu
    have := Nat.mod_lt m hp
    unfold i
    omega
  apply (norm_part (F:=fun b => β b * dual s g ((a:ZMod N)*b))
    (fun b => by rw [norm_mul]; exact mul_le_one₀ (hb _) (norm_nonneg _) (dual_one hg _ _)) hh).trans
  apply add_le_add _ (Nat.cast_le.mpr hu)
  have hs := single_le_sum (f:=fun i => rowNorm B s a g (trunc (i*L) β))
    (fun _ _ => norm_nonneg _) hi
  rw [trunc_row (hh.trans hm)] at hs
  exact hs

lemma Rect.taper (h : Rect A B s (K^2) g)
    (hg : ∀ x, ‖g x‖ ≤ 1) (hb : ∀ b, ‖β b‖ ≤ 1)
    (hk : 0 < K) (hK : K ≤ B)
    {S : Finset ℕ} (hs : S ⊆ marks A) (m : ℕ → ℕ) (hm : ∀ a ∈ S, m a ≤ B) :
    (∑ a ∈ S, rowNorm (m a) s a g β) ≤ (6:ℝ)*A*B/K := by
  have he := sum_le_sum fun a ha => taper_one hg hb hk (hm a ha) a s
  rw [sum_add_distrib,sum_comm,sum_const,nsmul_eq_mul] at he
  have h₁ (i : ℕ) : (∑ a ∈ S, rowNorm B s a g (trunc (i*(B/K+1)) β)) ≤
      (2:ℝ)*A*B/↑(K^2:ℕ) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)).trans
      (h _ (fun b => by unfold trunc; split_ifs; exact hb _; simp))
  have h₂ : S.card ≤ 2*A :=
    (card_le_card (hs.trans (filter_subset ..))).trans_eq (card_range _)
  have h₃ : (K:ℝ)*↑(B/K+1:ℕ) ≤ 2*(B:ℝ) := by
    have hh : K*(B/K+1) ≤ 2*B := by rw [Nat.mul_add,Nat.mul_one]; have := Nat.mul_div_le B K; omega
    exact_mod_cast hh
  have h₄ : ↑S.card * (↑(B/K+1:ℕ):ℝ) ≤ 4*(A:ℝ)*B/K := by
    rw [le_div_iff₀ (by positivity)]
    have hh := mul_le_mul (show (S.card:ℝ) ≤ 2*A by exact_mod_cast h₂) h₃
      (by positivity) (by positivity)
    exact le_trans (le_of_eq (by ring)) (hh.trans_eq (by ring))
  refine he.trans ((add_le_add (sum_le_card_nsmul _ _ _ (fun i _ => h₁ i)) h₄).trans_eq ?_)
  rw [card_range,nsmul_eq_mul,Nat.cast_pow]
  field_simp
  ring

end EG05.Uniform
end
