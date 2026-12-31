import Conjectures.TriangleLogSaving.Dc09.Frame

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Dike

open scoped Topology

open Wdg Lanes
variable {K Z N D : ℕ} {X V d δ u : ℝ}

theorem at_prod (g : Region K Z N D X V d δ u) (i : ℕ) (a b : ℝ) :
    atH V d i a * atH V d (i+1) b = wt i * X * exp (if i % 2=0 then a-b else b-a) := by
  have hd : 0 < d := by linarith [g.gap, g.wide]
  unfold atH wt
  split_ifs with h h' h'
  · omega
  · rw [show (i+1)/2 = i/2 by omega, sub_eq_add_neg, exp_add, ← g.prod]
    field_simp
  · rw [show (i+1)/2 = i/2+1 by omega, pow_succ, sub_eq_neg_add, exp_add, ← g.prod]
    field_simp
  · omega

theorem tips (V d : ℝ) (i : ℕ) (s h : ℝ) :
    (1+spanH h) * lo V d i s h = atH V d i (if i % 2=0 then s+h else s) := by
  unfold spanH lo atH
  rw [add_sub_cancel]
  split_ifs
  · rw [exp_add]; ring
  · rw [neg_add,exp_add,exp_neg h]
    field_simp

theorem wt_bd (i : ℕ) : 1/2 ≤ wt i ∧ wt i ≤ 1 := by
  unfold wt
  split <;> norm_num

theorem expStep {x : ℝ} (hu : 0 < u) (hs : u ≤ 1/100000) (hx : |x| ≤ 3*u) :
    1-10*u ≤ exp x ∧ exp x ≤ 1+10*u := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have hx' := Real.abs_exp_sub_one_sub_id_le (show |x| ≤ 1 by linarith)
  constructor
  · linarith [Real.add_one_le_exp x]
  · nlinarith [(abs_le.mp hx').2, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]


theorem Region.posX (g : Region K Z N D X V d δ u) : 0 < X := by
  rw [← g.prod]
  exact mul_pos g.vp (by linarith [g.gap, g.vp])

theorem Region.posZ (g : Region K Z N D X V d δ u) : 0 < (Z:ℝ) := by
  have := g.k
  rw [g.base, Nat.cast_pow, Nat.cast_ofNat]
  positivity

theorem rectNear (g : Region K Z N D X V d δ u) (i : ℕ) {s t h : ℝ}
    (hh : 0 ≤ h) (hh' : h ≤ u) (hst : |s-t| ≤ 2*u) :
    (Z:ℝ)/8 ≤ lo V d i s h * lo V d (i+1) t h ∧
    ((1+spanH h)*lo V d i s h)*((1+spanH h)*lo V d (i+1) t h) ≤ 2*(Z:ℝ)/3 ∧
    lo V d i s h * lo V d (i+1) t h ≤ (1+10*u)*wt i*X := by
  have xp := g.posX
  have hz : (Z:ℝ) ≤ N := by exact_mod_cast g.nz
  have hz' : 8*(N:ℝ) ≤ 9*Z := by exact_mod_cast g.zn
  have hn := g.half
  obtain ⟨ha,hb⟩ := wt_bd i
  have aux (a b : ℝ) (h1 : s ≤ a ∧ a ≤ s+h) (h2 : t ≤ b ∧ b ≤ t+h) :
      (Z:ℝ)/8 ≤ atH V d i a * atH V d (i+1) b ∧
      atH V d i a * atH V d (i+1) b ≤ (1+10*u)*wt i*X ∧
      atH V d i a * atH V d (i+1) b ≤ 2*(Z:ℝ)/3 := by
    have e := expStep g.up g.us (x := if i % 2=0 then a-b else b-a)
      (by obtain ⟨ht,ht'⟩ := abs_le.mp hst
          split <;> rw [abs_le] <;> constructor <;> linarith)
    rw [at_prod g]
    have el : 1/2 ≤ exp (if i % 2=0 then a-b else b-a) := by linarith [g.us]
    have e1 : (1+10*u)*wt i ≤ 11/10 := by nlinarith [g.us,g.up]
    have e2 := mul_le_mul_of_nonneg_left e.2 (by nlinarith : 0 ≤ wt i*X)
    refine ⟨?_,by linarith,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left (show 1/4 ≤ wt i * exp (if i % 2=0 then a-b else b-a) by
        nlinarith) xp.le]
    · linarith [mul_le_mul_of_nonneg_right e1 xp.le]
  have hlo : ∀ j : ℕ, ∀ x : ℝ, x ≤ (if j % 2=0 then x else x+h) ∧
      (if j % 2=0 then x else x+h) ≤ x+h := by
    intro j x
    split <;> constructor <;> linarith
  have hhi : ∀ j : ℕ, ∀ x : ℝ, x ≤ (if j % 2=0 then x+h else x) ∧
      (if j % 2=0 then x+h else x) ≤ x+h := by
    intro j x
    split <;> constructor <;> linarith
  rw [tips,tips]
  exact ⟨(aux _ _ (hlo i s) (hlo _ t)).1, (aux _ _ (hhi i s) (hhi _ t)).2.2,
    (aux _ _ (hlo i s) (hlo _ t)).2.1⟩

end Dike
