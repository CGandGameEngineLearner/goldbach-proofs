import Conjectures.TriangleLogSaving.Eg05.Biaffine
import Mathlib.Tactic.FinCases

open Finset Conjectures.Goldbach.Ogp07.Peluse
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

lemma shifted_mean {H M : ℕ} (h : H ≤ M) {f : ℤ → ℝ} (hf : ∀ x, 0 ≤ f x)
    {X : ℝ} (hb : ∀ t, (𝔼 x ∈ sym H, f (t+x)) ≤ X) :
    (𝔼 x ∈ sym M, f x) ≤ 2*X := by
  have hs (a : ℤ) (ha : a ∈ sym H) :
      (∑ x ∈ sym M, f x) ≤ ∑ t ∈ sym (2*M), f (t+a) := by
    have hi : (sym M).image (fun x => x-a) ⊆ sym (2*M) := by
      rintro _ hx
      obtain ⟨x,hx0,rfl⟩ := mem_image.mp hx
      have := mem_Icc.mp hx0
      have := mem_Icc.mp ha
      exact mem_Icc.mpr (by omega)
    have hl := sum_le_sum_of_subset_of_nonneg (f:=fun t => f (t+a)) hi
      (fun _ _ _ => hf _)
    rwa [sum_image (fun _ _ _ _ e => sub_left_inj.mp e),
      show (fun x : ℤ => f (x-a+a)) = f by simp] at hl
  have hl := expect_le_expect hs
  rw [expect_const sym_ne] at hl
  have hu : (𝔼 a ∈ sym H, ∑ t ∈ sym (2*M), f (t+a)) ≤
      (↑(sym (2*M)).card:ℝ) * X := by
    simp only [expect_eq_sum_div_card, sum_comm (s:=sym H),sum_div]
    rw [←nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun t _ => by simpa only [expect_eq_sum_div_card,sum_div] using hb t
  have hn : 0 ≤ X := (expect_nonneg (s:=sym H) (fun x _ => hf (0+x))).trans (hb 0)
  rw [expect_eq_sum_div_card,div_le_iff₀ (by exact_mod_cast card_pos.mpr sym_ne)]
  apply (hl.trans hu).trans
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hn
  rw [sym_card,sym_card]
  exact_mod_cast (show 2*(2*M)+1 ≤ 2*(2*M+1) by omega)

lemma shift_both {H M : ℕ} (h : H ≤ M) {f : ℤ → ℤ → ℝ}
    (hf : ∀ x y, 0 ≤ f x y) {X : ℝ}
    (hb : ∀ t u, (𝔼 y ∈ sym H, 𝔼 x ∈ sym H, f (t+x) (u+y)) ≤ X) :
    (𝔼 y ∈ sym M, 𝔼 x ∈ sym M, f x y) ≤ 4*X := by
  rw [show (4:ℝ)*X = 2*(2*X) by ring]
  refine shifted_mean h (fun _ => expect_nonneg fun _ _ => hf _ _) (fun u => ?_)
  rw [expect_comm]
  refine shifted_mean h (fun _ => expect_nonneg fun _ _ => hf _ _) (fun t => ?_)
  rw [expect_comm]; exact hb t u

def quad (x y r t : ℤ) : Fin 4 → ℤ
  | 0 => x*y
  | 1 => r*y
  | 2 => x*t
  | 3 => r*t

def dirs (x y r t : ℤ) := linBoxDir (Nat.succ_pos 3) (quad x y r t)

def subAt (j : Fin 4) (t u : ℤ) : Fin 4 → ℤ := fun i => if i = j then t-u else t

lemma split_dirs (x y r t u v : ℤ) :
    dirs (u+x) (v+y) r t =
      fun j => x*y+subAt 2 v t j*x+subAt 1 u r j*y+dirs u v r t j := by
  funext j
  fin_cases j <;> norm_num [dirs,linBoxDir,quad,subAt] <;> ring

lemma Plane.average {d E T N H L D M : ℕ} (pl : Plane 4 d E T)
    (hn : 1 ≤ N) (ht : T ≤ D) (hd : D^E ≤ H) (hl : 2*H ≤ L)
    (hm : H ≤ M) {f : ℤ → ℂ} (hf : SuppTriple N 4 f)
    (hb : normBox N (6*H*(6*H*L)) (fun _ : Fin d => 1) f ≤ ((D:ℝ)^E)⁻¹)
    (r t : ℤ) :
    (𝔼 y ∈ sym M, 𝔼 x ∈ sym M, normBox N L (dirs x y r t) f) ≤ 4*(D:ℝ)⁻¹ := by
  refine shift_both hm (fun x y => normBox_nonneg (by decide) _ (plain hf)) (fun u v => ?_)
  simp only [split_dirs]
  exact pl hn ht hd hl _ _ _ hf hb

end EG05.Uniform
end
