import Conjectures.EdgePublic.FerroDisjointBlockDeficit.UpperCharge

noncomputable section
namespace FTOD.EndWindow.Upper
open Finset NormedSpace Patch Axis
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {B G : Finset (X l)} {b : ℕ} {z c : ℝ}

def order (G : Finset (X l)) (z : ℝ) := ⌈G.card*z⌉₊

theorem cost_pos (N : ℕ) : 0 < cost N := by
  unfold cost
  positivity

theorem count_cost (B G : Finset (X l)) (b : ℕ) (z : ℝ) :
    24*(b:ℝ)+(36*B.card*(b:ℝ)+9*B.card*G.card*z) ≤
    cost B.card * ↑(b+order G z+1) := by
  have he : (G.card:ℝ)*z ≤ order G z := Nat.le_ceil _
  unfold cost
  push_cast
  have hb : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  have hh : 0 ≤ (B.card:ℝ) := Nat.cast_nonneg _
  have ho : 0 ≤ (order G z:ℝ) := Nat.cast_nonneg _
  linarith only [hb,hh,ho,mul_nonneg hb hh,mul_nonneg hh ho,
    mul_le_mul_of_nonneg_left he hh]

theorem Bounded.step {f : Fib G →ₗ[ℝ] ℝ} (hf : Bounded f z c (b+1)) (hG : Tiling B G)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hc : 0 ≤ c) :
    Bounded (f.comp (gen B G)) z (cost B.card * ↑(b+order G z+1) * c) b := by
  intro A S Y ha hS hy
  rw [LinearMap.comp_apply,gen_atom A hy,map_sub,map_neg]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add (hf.hit_total hz hc ha hS hy) (hf.cut_total hG hz hz' hc ha hS hy)).trans ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right (count_cost B G b z) (by positivity)).trans_eq (by ring)

def major (B G : Finset (X l)) (z c : ℝ) (b n : ℕ) :=
  (cost B.card)^n * ((b+order G z+1).ascFactorial n : ℝ) * c

theorem major_step (B G : Finset (X l)) (z c : ℝ) (b n : ℕ) :
    major B G z c b (n+1) =
    cost B.card * ↑(b+order G z+1) * major B G z c (b+1) n := by
  have ha (k : ℕ) : k.ascFactorial (n+1) = k*(k+1).ascFactorial n := by
    have ht := Nat.ascFactorial_mul_ascFactorial k 1 n
    rw [Nat.ascFactorial_succ,Nat.ascFactorial_zero,add_zero,mul_one,Nat.add_comm 1 n] at ht
    exact ht.symm
  rw [major,major,ha,show b+1+order G z+1 = b+order G z+1+1 by omega,Nat.cast_mul,pow_succ]
  ring

theorem iterate (hG : Tiling B G) {f : Fib G →ₗ[ℝ] ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hc : 0 ≤ c) (hf : ∀ b, Bounded f z c b) (b n : ℕ) :
    Bounded (f.comp (gen B G ^ n)) z (major B G z c b n) b := by
  induction n generalizing b with
  | zero =>
    rw [major,pow_zero,pow_zero,Nat.ascFactorial_zero,Nat.cast_one,one_mul,one_mul]
    exact hf b
  | succ n ih =>
    have hn : 0 ≤ major B G z c (b+1) n := by
      have := cost_pos B.card
      unfold major
      positivity
    rw [major_step,pow_succ]
    exact (ih (b+1)).step hG hz hz' hn

theorem entry_bound (hG : Tiling B G) {β s : ℝ} {q : ℕ} (hb : 0 < β)
    (hs : 0 ≤ s) (hs' : 2*s ≤ 1) (hq : 1 ≤ q) (m : ℝ) (n : ℕ) :
    |test B G β q s ((gen B G ^ n) (fun _ => 1))| ≤
      major B G (2*s) (budget B G β q s m) 0 n := by
  have hf (b : ℕ) : Bounded (test B G β q s) (2*s) (budget B G β q s m) b := by
    intro A S Y _ _ _
    rw [test_atom]
    exact trace_packet hG hb hs hs' hq m A Y
  have ht := iterate hG (by positivity : 0 ≤ 2*s) hs' (budget_nn _ _ _ _ _ _) hf 0 n
  have hu := ht ∅ ∅ 1 (by simp) (by simp) (Supported.one _)
  have he : atom (∅ : Finset ↥G) (1 : M l) = fun _ => 1 := by
    funext I
    simp [atom]
  rwa [LinearMap.comp_apply,he,card_empty,pow_zero,norm_one,one_mul,one_mul] at hu

theorem major_term (B G : Finset (X l)) (z c τ : ℝ) (n : ℕ) :
    τ^n * (n.factorial:ℝ)⁻¹ * major B G z c 0 n =
      ((n+order G z).choose (order G z) : ℝ) * (cost B.card*τ)^n * c := by
  rw [major,zero_add,Nat.ascFactorial_eq_factorial_mul_choose,Nat.add_comm (order G z),
    Nat.choose_symm_add,Nat.cast_mul,mul_pow]
  have h : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp

end FTOD.EndWindow.Upper
