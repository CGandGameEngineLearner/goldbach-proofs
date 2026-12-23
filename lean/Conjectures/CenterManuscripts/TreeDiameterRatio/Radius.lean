import Conjectures.CenterManuscripts.TreeDiameterRatio.Short
import Conjectures.CenterManuscripts.TreeDiameterRatio.Transfer
import Mathlib.Topology.Order.Compact

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Filter Topology Finset

namespace TreeRatio
noncomputable section

theorem value_stable (N : ℕ) (x : ℝ) : value rn N x = value (low N) N x := by
  apply sum_congr rfl
  intro i hi
  rw [low,small_stable (by have := mem_range.mp hi; omega)]

private theorem low_vs_moment (N h : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    2 * value (low h) N x ≤ x + moment (low h) N x := by
  have h1 : (∑ i ∈ range N, if i = 1 then x else 0) ≤ x := by
    rw [sum_ite_eq']
    split <;> trivial
  refine le_trans ?_ (add_le_add_left h1 _)
  rw [value,moment,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h0 : i = 0
  · subst i; simp [low,small_zero]
  by_cases he : i = 1
  · subst i; simp [low,small_one]; linarith
  simp only [ite_eq_right he]
  have hi : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
  linarith only [mul_le_mul_of_nonneg_right hi
    (show 0 ≤ (low h i : ℝ)*x^i by positivity)]

theorem initial_value (N : ℕ) : value rn N (1/32) ≤ 1 := by
  let x : ℝ := 1/32
  have hx : 0 ≤ x := by unfold x; norm_num
  have hd (h : ℕ) : moment (low h) N x ≤ 1/8 := by
    induction h with
    | zero => exact (initial_moment N hx).trans (by unfold x; norm_num)
    | succ h ih =>
      have hsum : (∑ d ∈ range N, (d : ℝ)*low h d*copies d N x) ≤
          2*moment (low h) N x := by
        rw [moment,mul_sum]
        apply sum_le_sum
        intro d _
        by_cases hz : d = 0
        · subst d; simp
        have hx' : x ≤ 1/2 := by unfold x; norm_num
        have hh := copies_bound hx hx' d N (by omega)
        have hp : x^d ≤ 1/2 := (pow_le_of_le_one hx (by unfold x; norm_num) hz).trans hx'
        have hpp := pow_nonneg hx d
        have he : copies d N x ≤ 2*x^d := by nlinarith
        rw [mul_left_comm 2]
        exact mul_le_mul_of_nonneg_left he (by positivity)
      have hu := (first_moment h N hx).trans (mul_le_mul_of_nonneg_left
        (show 1+(∑ d ∈ range N, (d : ℝ)*low h d*copies d N x) ≤ 5/4 by linarith)
        (value_nonneg _ _ hx))
      have hv := low_vs_moment N (h+1) hx
      unfold x at hu hv ⊢
      linarith only [hu,hv]
  rw [value_stable]
  change value (low N) N x ≤ 1
  have h1 := low_vs_moment N N hx
  have h2 := hd N
  unfold x at h1 h2 ⊢
  linarith only [h1,h2]

theorem above_half : 1 < value rn 5 (1/2) := by
  classical
  let b := sprout leaf leaf
  let c := sprout b leaf
  let d := sprout leaf b
  have hb : order b = 2 := by simp [b,sprout_order,leaf_order]
  have hc : order c = 3 := by simp [c,sprout_order,hb,leaf_order]
  have hd : order d = 3 := by simp [d,sprout_order,hb,leaf_order]
  have ne : c ≠ d := by
    intro he
    have h := congrArg height he
    simp [c,d,b,sprout_height,leaf_height] at h
  have sub : ({c,d} : Finset Root) ⊆ bucket 3 3 := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    have ho : order p = 3 := by rcases hp with rfl | rfl <;> assumption
    exact in_bucket.mpr ⟨ho,(height_lt_order p).le.trans ho.le⟩
  have h3 := card_le_card sub
  rw [card_pair ne,bucket_card,small_stable (by omega)] at h3
  have h1 := rn_pos_of_tree leaf
  have h2 := rn_pos_of_tree b
  have h4 := rn_pos_of_tree (sprout leaf c)
  rw [leaf_order] at h1
  rw [hb] at h2
  rw [sprout_order,leaf_order,hc] at h4
  have e1 : (1:ℝ) ≤ rn 1 := by exact_mod_cast h1
  have e2 : (1:ℝ) ≤ rn 2 := by exact_mod_cast h2
  have e3 : (2:ℝ) ≤ rn 3 := by exact_mod_cast h3
  have e4 : (1:ℝ) ≤ rn 4 := by exact_mod_cast h4
  norm_num [value,sum_range_succ,rn_zero]
  linarith

theorem shifted_general {N : ℕ} {x ρ δ a : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (eq : x = ρ*(1+δ))
    (hR : value rn N ρ ≤ a) (h : ℕ) :
    value (low h) N x ≤ a + δ * moment (low h) N x := by
  have hv : value (low h) N ρ ≤ a := by
    refine le_trans (sum_le_sum ?_) hR
    intro n _
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (small_le n h)) (pow_nonneg hρ _)
  refine le_trans ?_ (add_le_add_left hv _)
  rw [value,value,moment,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n _
  linarith only [mul_le_mul_of_nonneg_left (growth_step hρ hδ eq n)
    (Nat.cast_nonneg (α := ℝ) (low h n))]

private theorem improve {ρ a : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) (ha : a < 1)
    (hu : ∀ N, value rn N ρ ≤ a) :
    ∃ x, ρ < x ∧ x ≤ 1/2 ∧ ∀ N, value rn N x ≤ 1 := by
  let B := 6/(1-a)
  have hB : 0 < B := by unfold B; exact div_pos (by norm_num) (by linarith)
  have he : B*(1-a) = 6 := div_mul_cancel₀ _ (by linarith)
  have hb : 6 ≤ B := by
    have h0 := (value_nonneg rn 0 hp.le).trans (hu 0)
    nlinarith
  have hs : 2*ρ^2 < ρ := by nlinarith
  have hg : ∀ᶠ d : ℝ in 𝓝 0, ρ*(1+d) < 1/2 ∧ 2*(ρ*(1+d))^2 < ρ ∧ d*(3+B) < (1-a)/2 := by
    have h1 : Continuous (fun d : ℝ => ρ*(1+d)) := by fun_prop
    have h2 : Continuous (fun d : ℝ => 2*(ρ*(1+d))^2) := by fun_prop
    have h3 : Continuous (fun d : ℝ => d*(3+B)) := by fun_prop
    exact (h1.continuousAt.eventually (gt_mem_nhds (by simpa using hr))).and
      ((h2.continuousAt.eventually (gt_mem_nhds (by simpa using hs))).and
        (h3.continuousAt.eventually (gt_mem_nhds (by simp; linarith))))
  have hd0 : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,h1,h2,h3⟩ := (hd0.and (hg.filter_mono nhdsWithin_le_nhds)).exists
  let x := ρ*(1+d)
  have hx : 0 < x := by unfold x; positivity
  refine ⟨x,by unfold x; nlinarith,h1.le,fun N => ?_⟩
  have hm (h : ℕ) : moment (low h) N x ≤ B := by
    induction h with
    | zero => exact (initial_moment N hx.le).trans (by change x < 1/2 at h1; linarith)
    | succ h ih =>
      have h4 := moment_bound hx.le h1.le h2.le ((hu N).trans ha.le) h
      have h5 := (shifted_general hp.le hd.le (show x = ρ*(1+d) from rfl) (hu N) (h+1))
      have h6 := h4.trans (mul_le_mul_of_nonneg_left (add_le_add_right ih _) (value_nonneg _ _ hx.le))
      have h7 : moment (low (h+1)) N x ≤ (a+d*moment (low (h+1)) N x)*(3+B) :=
        h6.trans (mul_le_mul_of_nonneg_right h5 (by positivity))
      have h8 : 0 < 1-d*(3+B) := by
        have h0 := (value_nonneg rn 0 hp.le).trans (hu 0)
        linarith
      apply le_of_mul_le_mul_right _ h8
      linarith only [h7,he,ha,mul_le_mul_of_nonneg_left h3.le hB.le]
  rw [value_stable]
  refine (shifted_general hp.le hd.le rfl (hu N) N).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hm N) hd.le]

theorem critical : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/2 ∧ (∀ N, value rn N ρ ≤ 1) ∧
    Tendsto (fun N => value rn N ρ) atTop (𝓝 1) := by
  let S := {x : ℝ | ∀ N, value rn N x ≤ 1}
  have closed : IsClosed S := by
    have he : S = ⋂ N, {x : ℝ | value rn N x ≤ 1} := by ext; simp [S]
    rw [he]
    apply isClosed_iInter
    intro N
    have hc : Continuous (fun x : ℝ => value rn N x) := by
      unfold value
      exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_id.pow _)
    exact isClosed_le hc continuous_const
  have hn : (Set.Icc (1/32 : ℝ) (1/2) ∩ S).Nonempty :=
    ⟨1/32,⟨le_rfl,by norm_num⟩,initial_value⟩
  obtain ⟨ρ,⟨⟨h1,h2⟩,hu⟩,hm⟩ := (isCompact_Icc.inter_right closed).exists_isGreatest hn
  have hp : 0 < ρ := by linarith
  have hr : ρ < 1/2 := h2.lt_of_ne (by
    intro eq
    have h := hu 5
    rw [eq] at h
    exact above_half.not_ge h)
  refine ⟨ρ,hp,hr,hu,?_⟩
  let f := fun N => value rn N ρ
  have mono : Monotone f := fun _ _ h => sum_le_sum_of_subset_of_nonneg
    (range_mono h) (fun _ _ _ => by positivity)
  have bdd : BddAbove (Set.range f) := ⟨1,by rintro _ ⟨i,rfl⟩; exact hu i⟩
  have he : (⨆ i, f i) = 1 := by
    refine le_antisymm (ciSup_le hu) (by_contra fun he => ?_)
    obtain ⟨x,hx,hx',hh⟩ := improve hp hr (lt_of_not_ge he) (le_ciSup bdd)
    exact hx.not_ge (hm ⟨⟨h1.trans hx.le,hx'⟩,hh⟩)
  exact he ▸ tendsto_atTop_ciSup mono bdd

theorem weight_mass {ρ : ℝ} (hm : Tendsto (fun N => value rn N ρ) atTop (𝓝 1)) :
    Tendsto (fun K => ∑ i ∈ range K, weight ρ i) atTop (𝓝 1) := by
  have h := hm.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def,value,weight,sum_range_succ',rn_zero] using h

end
end TreeRatio
