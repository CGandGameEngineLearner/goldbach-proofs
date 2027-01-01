import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Common
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Many

namespace TS

theorem normZ (q : ℕ) (hq : 0 < q) :
    ∃ z : Fin 2 → ℂˣ, ∀ e : Fin 2 → ℤ,
      (1:ℂ) = (∏ i, (z i).val ^ e i) * (Real.sqrt (q : ℝ) : ℂ) ^
        (-(∑ a ∈ D.filter (fun d => 0 < ∑ i, d.1 i * h i), ∑ i, a.1 i * e i)) := by
  classical
  let x : ℂ := Real.sqrt (q : ℝ)
  have hx : x ≠ 0 := by
    dsimp only [x]
    exact_mod_cast (Real.sqrt_pos.mpr (show 0 < (q : ℝ) by exact_mod_cast hq)).ne'
  let u := Units.mk0 x hx
  refine ⟨![u,u⁻¹],?_⟩
  intro e
  have hp : D.filter (fun d => 0 < ∑ i, d.1 i * h i) = {(d,d)} := by
    ext a
    rw [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨ha,hpos⟩
      rw [D,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with he | rfl
      · exact he
      · norm_num [Fin.sum_univ_two,d,h] at hpos
    · rintro rfl
      exact ⟨Finset.mem_insert_self _ _,by norm_num [Fin.sum_univ_two,d,h]⟩
  rw [hp,Finset.sum_singleton,Fin.prod_univ_two,Fin.sum_univ_two]
  change 1 = x ^ e 0 * (x⁻¹) ^ e 1 * x ^ (-(1 * e 0 + (-1) * e 1))
  rw [one_mul,neg_one_mul,← sub_eq_add_neg,inv_zpow,← div_eq_mul_inv,← zpow_sub₀ hx,
    zpow_neg,mul_inv_cancel₀ (zpow_ne_zero _ hx)]

theorem contradiction {G : Type} [Group G] (K : Subgroup G) (b : G) (R : Finset G)
    (hr : reps K b R) (hn : 1 < R.card) (χ : G → ℂ)
    (hi : ∀ b x y, x ∈ K → y ∈ K → χ (x*b*y) = χ b) (hu : χ 1 = 1)
    (hval : (∑ _y ∈ R, (1:ℂ)) = χ b * 1)
    (hm : (∑ y ∈ R, χ (1*y)) = χ 1 * χ b) : False := by
  have he : (∑ y ∈ R, χ (1*y)) = ∑ _y ∈ R, χ b := by
    apply Finset.sum_congr rfl
    intro y hy
    obtain ⟨a,ha,c,hc,hac⟩ := DoubleCoset.mem_doubleCoset.mp (hr.1 y hy)
    rw [one_mul,hac]
    exact hi b a c ha hc
  have hv : (R.card : ℂ) = χ b := by simpa using hval
  rw [he,hu,one_mul,Finset.sum_const,nsmul_eq_mul,← hv] at hm
  have hnz : (R.card : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn))
  have h1 : (R.card : ℂ) = 1 := mul_right_cancel₀ hnz (hm.trans (one_mul _).symm)
  exact hn.ne' (by exact_mod_cast h1)

end TS
