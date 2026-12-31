import ResearchSupport.DeltaGln.DBounds
/-! The two exact displacement problems and a bound for the full upper triangle. -/
set_option autoImplicit false
open Finset Filter
noncomputable section
namespace GoldbachGL

theorem band {n : ℕ} (hg : Good n) {S : Finset ℕ} (hs : S ⊆ J n) :
    |∑ q ∈ Ioc (Q n) (2*Q n), ∑ h ∈ S, disp w n q h| ≤
      16 * (n:ℝ) * (Q n : ℝ) / (Real.log n)^5 := by
  have hn := hg.four
  have hn' : 0 < n := by omega
  have hn'' : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hl := hg.log
  have hl' : 0 < Real.log n := by linarith
  have hb := block w_support hn' hg.cut S (fun _ => cap n)
    (fun _ hj => (mem_Icc.mp (hs hj)).1) (fun _ _ => by unfold cap; positivity)
    (fun _ hj => hg.pref _ (hs hj))
  refine hb.trans ?_
  have hc := prefix_budget hg S hs
  have hw := w_sum hn'
  calc
    _ ≤ (2 * (n:ℝ) * Real.log n) * (8 * (Q n:ℝ)/n) * ((n:ℝ)/(Real.log n)^6) := by
      have hf : 0 ≤ ∑ _h ∈ S, cap n := sum_nonneg (fun _ _ => by unfold cap; positivity)
      gcongr
    _ = _ := by field_simp; ring

theorem moduli {n q : ℕ} (h : 2 ≤ n) (hq : Q n < q) :
    n/q ≤ L n ^ 8 := by
  have hp : 0 < L n := Nat.log_pos (by decide) h
  have ht : n < q*L n^8 := (Nat.div_lt_iff_lt_mul (pow_pos hp 8)).mp hq
  have hq' : 0 < q := Nat.zero_lt_of_lt hq
  exact ((Nat.div_lt_iff_lt_mul hq').mpr (by rw [Nat.mul_comm]; exact ht :
    n < L n ^ 8 * q)).le

theorem disp_zero (f : ℕ → ℝ) {n q h : ℕ} (hq : 0 < q) (hl : n/q < h) :
    disp f n q h = 0 := by
  have ht := (Nat.div_lt_iff_lt_mul hq).mp hl
  unfold disp
  apply sum_eq_zero
  intro k hk
  have := (mem_filter.mp hk).2
  omega

theorem enlarge (f : ℕ → ℝ) {n q : ℕ} (_h : 2 ≤ n)
    (hq : Q n < q) (S T : Finset ℕ) (hs : S ⊆ T)
    (ht : ∀ i ∈ T, i ∉ S → n/q < i) :
    (∑ i ∈ S, disp f n q i) = ∑ i ∈ T, disp f n q i := by
  exact sum_subset hs (fun i hi hn => disp_zero f (Nat.zero_lt_of_lt hq) (ht i hi hn))

theorem long_reindex {n q : ℕ} (hn : 2 ≤ n) (hq : Q n < q) :
    (∑ h ∈ Ioc (L n ^ 5) (n/q), disp w n q h) =
      ∑ h ∈ Ioc (L n ^ 5) (L n ^ 8), disp w n q h := by
  apply enlarge _ hn hq
  · intro i hi
    obtain ⟨hi,hq'⟩ := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨hi,hq'.trans (moduli hn hq)⟩
  · intro i hi hh
    exact lt_of_not_ge fun h => hh (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,h⟩)

theorem all_reindex {n q : ℕ} (hn : 2 ≤ n) (hq : Q n < q) :
    (∑ h ∈ Icc 1 (n/q), disp w n q h) = ∑ h ∈ J n, disp w n q h := by
  apply enlarge _ hn hq
  · intro i hi
    obtain ⟨hi,hq'⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨hi,hq'.trans (moduli hn hq)⟩
  · intro i hi hh
    exact lt_of_not_ge fun h => hh (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,h⟩)

theorem short_of_input (hyp : AnalyticInput) : TH8007 := by
  obtain ⟨n₀, hh⟩ := eventually_atTop.1 (good_eventually hyp)
  refine ⟨16, by norm_num, n₀, (hh n₀ le_rfl).four, ?_⟩
  intro n hn _
  have hg := hh n hn
  have h2 : 2 ≤ n := le_trans (by decide : 2 ≤ 4) hg.four
  have hl : 0 < L n := Nat.log_pos (by decide) h2
  have hs : Icc 1 (L n ^ 5) ⊆ J n := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨hi, hi'.trans (Nat.pow_le_pow_right hl (by decide))⟩
  exact band hg hs

theorem long_bound {n : ℕ} (hg : Good n) :
    |∑ q ∈ Ioc (Q n) (2*Q n), ∑ h ∈ Ioc (L n^5) (n/q), disp w n q h| ≤
      16 * (n:ℝ) * (Q n:ℝ) / (Real.log n)^4 := by
  have h2 : 2 ≤ n := le_trans (by decide : 2 ≤ 4) hg.four
  have hs : Ioc (L n ^ 5) (L n ^ 8) ⊆ J n := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
    exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt hi,hi'⟩
  rw [sum_congr rfl (fun q hq => long_reindex h2 (mem_Ioc.mp hq).1)]
  refine (band hg hs).trans ?_
  have hl := hg.log
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hl (by decide : 4 ≤ 5))

theorem long_of_input (hyp : AnalyticInput) : TH8008 := by
  obtain ⟨n₀, hh⟩ := eventually_atTop.1 (good_eventually hyp)
  refine ⟨16, by norm_num, n₀, (hh n₀ le_rfl).four, ?_⟩
  intro n hn _
  exact long_bound (hh n hn)

end GoldbachGL
