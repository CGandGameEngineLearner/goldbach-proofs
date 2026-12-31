import Conjectures.TriangleLogSaving.Lc13.Cone

namespace LeafD
open Filter Finset
open scoped Topology

theorem ap_many (a l u : ℕ) (ha : a.Coprime 3) (hl : 0 < l) (hu : l < u) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ 8 * (ap a l u x).card * Real.log x := by
  let F := fun n : ℕ => (Ioc 0 n).filter fun p => p.Prime ∧ p ≡ a [MOD 3]
  have scaled (c : ℕ) (hc : 0 < c) :
      Tendsto (fun x : ℕ => ((F (c*x)).card : ℝ) * Real.log x / x)
        atTop (𝓝 ((c : ℝ) / 2)) := by
    have cp : (0 : ℝ) < c := by exact_mod_cast hc
    have tt : Tendsto (fun x : ℕ => (c : ℝ) * x) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop cp
    have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp tt
    have t : Tendsto (fun x : ℕ => 1 - Real.log c / Real.log ((c : ℝ) * x))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds (x := Real.log c) |>.div_atTop (Real.tendsto_log_atTop.comp tt))
    have h3 : Nat.totient 3 = 2 := by decide
    have m := (h.mul t).const_mul (c : ℝ)
    rw [h3] at m
    norm_num [← div_eq_mul_inv] at m
    rw [← mul_div_assoc, mul_one] at m
    refine m.congr' ?_
    filter_upwards [eventually_gt_atTop 0, tt.eventually (eventually_gt_atTop 1)] with x hx hcx
    have hp : (0 : ℝ) < x := by exact_mod_cast hx
    have hn := (Real.log_pos hcx).ne'
    simp only [← Nat.cast_mul, Nat.floor_natCast, F]
    rw [Nat.cast_mul]
    field_simp
    rw [Real.log_mul cp.ne' hp.ne']
    ring
  have h := (scaled u (hl.trans hu)).sub (scaled l hl)
  have hh : (1 : ℝ) / 8 < (u : ℝ) / 2 - (l : ℝ) / 2 := by
    have h1 : (l : ℝ) + 1 ≤ u := by exact_mod_cast hu
    linarith
  filter_upwards [h.eventually (lt_mem_nhds hh), eventually_gt_atTop 0] with x hlt hx
  have he : F (u*x) = F (l*x) ∪ ap a l u x := by
    have hle := Nat.mul_le_mul_right x hu.le
    ext p
    simp only [F, ap, mem_union, mem_filter, mem_Ioc]
    grind
  have hd : Disjoint (F (l*x)) (ap a l u x) := by
    simp only [disjoint_left, F, ap, mem_filter, mem_Ioc]
    grind
  change (1:ℝ)/8 < ((F (u*x)).card : ℝ) * Real.log x / x - ((F (l*x)).card : ℝ) * Real.log x / x at hlt
  rw [he, card_union_of_disjoint hd, Nat.cast_add, ← sub_div, lt_div_iff₀
    (show (0 : ℝ) < x by exact_mod_cast hx)] at hlt
  linarith

end LeafD
