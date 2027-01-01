import Conjectures.TriangleLogSaving.Mv04.MassAbel
open Filter Finset
open scoped Classical
noncomputable section
namespace MVFour
open MvPairEight Mv01Sum1

variable {n k q m : ℕ}
def mass (n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ mods n, f i * dens n i
def middle (n m : ℕ) : ℝ := if low n < m ∧ m ≤ U n then mu m else 0
def extra (n m : ℕ) : ℝ := F (low n) m - F (U n) m - middle n m * Real.log m

lemma mod_subset (h : Large n) (hk : k ≤ U n) : Icc 1 k ⊆ mods n := by
  intro i hi
  obtain ⟨hi1,hik⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi1,hik.trans (hk.trans h.uy)⟩,
    fun _ _ hd => (Nat.le_of_dvd hi1 hd).trans (hik.trans hk)⟩

lemma middle_sum (h : Large n) (f : ℕ → ℝ) :
    (∑ i ∈ mods n, middle n i * f i) =
    ∑ i ∈ Ioc (low n) (U n), mu i * f i := by
  have he : (mods n).filter (fun i => low n < i ∧ i ≤ U n) = Ioc (low n) (U n) := by
    ext i
    rw [mem_filter,mem_Ioc,and_iff_right_iff_imp]
    intro h'
    exact mod_subset h le_rfl (mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.zero_lt_of_lt h'.1),h'.2⟩)
  rw [← he,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [middle,ite_mul,zero_mul]

lemma mass_middle (h : Large n) : |mass n (middle n)| ≤ 4 / Real.log n ^ 8 := by
  rw [mass,middle_sum h]
  exact mu_strip h h.hi

lemma mass_full (h : Large n) (hlo : low n ≤ k) (hhi : k ≤ U n)
    {C : ℝ} (hC : ∀ k : ℕ, 2 ≤ k →
    ∑ e ∈ Icc 1 k, ArithmeticFunction.vonMangoldt e / (e.totient:ℝ) ≤ C * Real.log k)
    (hc : C ≤ Real.log n) :
    |mass n (F k)| ≤ 6 / Real.log n ^ 6 := by
  have hk := h.lo.trans hlo
  have hl := h.lp
  rw [mass,mass_pair_eq n k hhi]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ e ∈ Icc 1 k, 6/Real.log n^8 * (vm e / (e.totient:ℝ)) := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨he1,hek⟩ := mem_Icc.mp he
      have hs : low n ≤ min k (Y n/e) :=
        le_min hlo ((Nat.le_div_iff_mul_le he1).mpr
          ((Nat.mul_le_mul_left _ (hek.trans hhi)).trans h.band))
      exact inner_mass h.mob (le_trans (by decide) h.big)
        (h.c12.trans (Nat.pow_le_pow_left hs _)) he1 (hek.trans (hhi.trans h.un))
    _ ≤ 6/Real.log n^8 * (Real.log n * Real.log n) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((hC k hk).trans ?_) (by positivity)
      exact mul_le_mul hc (Real.log_le_log (by positivity) (by exact_mod_cast hhi.trans h.un))
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))) hl.le
    _ = _ := by field_simp

lemma mass_extra (h : Large n)
    {C : ℝ} (hC : ∀ k : ℕ, 2 ≤ k →
    ∑ e ∈ Icc 1 k, ArithmeticFunction.vonMangoldt e / (e.totient:ℝ) ≤ C * Real.log k)
    (hc : C ≤ Real.log n) :
    |mass n (extra n)| ≤ 20 / Real.log n ^ 6 := by
  have he : mass n (extra n) = mass n (F (low n)) - mass n (F (U n)) -
      ∑ i ∈ Ioc (low n) (U n), mu i * Real.log i * dens n i := by
    have aux := middle_sum h (fun i => Real.log i * dens n i)
    simp only [mass,extra,sub_mul,sum_sub_distrib,mul_assoc]
    rw [aux]
  rw [he]
  have hl := h.lp
  have ht : 8 / Real.log n ^ 7 ≤ 8 / Real.log n ^ 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by linarith [h.log]) (by decide))
  apply (abs_sub _ _).trans
  refine (add_le_add ((abs_sub _ _).trans
    (add_le_add (mass_full h le_rfl h.hi hC hc) (mass_full h h.hi le_rfl hC hc)))
    ((mu_strip_log h).trans ht)).trans_eq ?_
  ring

lemma log_sub (h : Large n) (hm : m ∈ mods n) :
    0 ≤ Real.log m ∧ Real.log m ≤ Real.log n := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hm).1
  exact ⟨Real.log_nonneg (by exact_mod_cast h1),
    Real.log_le_log (by positivity) (by exact_mod_cast h2.trans h.ym)⟩

lemma middle_abs (n m : ℕ) : |middle n m| ≤ 1 := by
  unfold middle
  split
  · exact mu_abs _
  simp

lemma extra_abs (h : Large n) (hm : m ∈ mods n) : |extra n m| ≤ 3*Real.log n := by
  obtain ⟨hl,hn⟩ := log_sub h hm
  unfold extra
  have ht := mul_le_mul (middle_abs n m) hn hl (by norm_num)
  rw [← abs_of_nonneg hl, ← abs_mul] at ht
  exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_F_le _ _).trans hn) ((abs_F_le _ _).trans hn))) ht)).trans_eq (by ring)

end MVFour
