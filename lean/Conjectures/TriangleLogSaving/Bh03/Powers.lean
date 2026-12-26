import Conjectures.TriangleLogSaving.Bh03.Base

noncomputable section
open Finset
namespace BH26.PowTail

lemma wt_nn (s : ℝ) (n : ℕ) : 0 ≤ wt s n :=
  (Real.exp_pos _).le

lemma wt_add (r s : ℝ) (n : ℕ) : wt (r+s) n = wt r n * wt s n := by
  simp only [wt, neg_add, add_mul, Real.exp_add]

private lemma wt_pow (s : ℝ) (m k : ℕ) : wt s (m^k) = (wt s m)^k := by
  unfold wt
  rw [Nat.cast_pow, Real.log_pow, ← Real.exp_nat_mul]
  congr 1
  ring

private lemma wt_step (s : ℝ) (m k : ℕ) :
    wt s (m^(2+k)) = wt (2*s) m * (wt s m)^k := by
  rw [wt_pow, pow_add, two_mul, wt_add, pow_two]

private lemma wt_le_two {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 2 ≤ m) :
    wt s m ≤ wt s 2 := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hs.le)
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)

private lemma wt_geom {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ => (wt s 2)^k) := by
  apply summable_geometric_of_lt_one (wt_nn _ _)
  apply Real.exp_lt_one_iff.mpr
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (Real.log_pos (by norm_num))

lemma b_bound (P : ℕ → Bool) (m : ℕ) : |b P m| ≤ Real.log m := by
  have hm := Real.log_natCast_nonneg m
  unfold b gen
  split_ifs <;> simp [abs_of_nonneg hm, hm]

lemma b_growth (P : ℕ → Bool) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    |b P m| * wt r m ≤ r⁻¹ := by
  have h : r * |b P m| ≤ Real.exp (r * Real.log m) := by
    have he := Real.add_one_le_exp (r * Real.log m)
    exact (mul_le_mul_of_nonneg_left (b_bound P m) hr.le).trans (by linarith)
  rw [← one_div, le_div_iff₀ hr]
  unfold wt
  rw [neg_mul, Real.exp_neg]
  calc
    _ = (r * |b P m|) * (Real.exp (r * Real.log m))⁻¹ := by ring
    _ ≤ Real.exp (r * Real.log m) * (Real.exp (r * Real.log m))⁻¹ :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'

/-- Removing the first powers leaves exactly the proper powers. -/
private lemma proper (P : ℕ → Bool) (n : ℕ) :
    e P n = ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 2 n, if m^k = n then b P m else 0 := by
  by_cases hn : 2 ≤ n
  · have hi : Icc 1 n = insert 1 (Icc 2 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have he : 1 ∉ Icc 2 n := by simp
    unfold e a primePowers
    simp only [hi, sum_insert he, pow_one, sum_add_distrib, sum_ite_eq', mem_Icc,
      hn, le_refl, and_self, ite_true, add_sub_cancel_left]
  · interval_cases n <;> simp [e, a, primePowers, b, gen]

private def atom (P : ℕ → Bool) (s : ℝ) (n m k : ℕ) : ℝ :=
  if m^k = n then |b P m| * wt s (m^k) else 0

private lemma atom_nn (P : ℕ → Bool) (s : ℝ) (n m k : ℕ) :
    0 ≤ atom P s n m k := by
  unfold atom
  split
  · exact mul_nonneg (abs_nonneg _) (wt_nn _ _)
  · exact le_rfl

private lemma majorize (P : ℕ → Bool) (s : ℝ) {n M : ℕ} (hn : n ≤ M) :
    |e P n| * wt s n ≤ ∑ m ∈ Icc 2 M, ∑ k ∈ Icc 2 M, atom P s n m k := by
  rw [proper]
  have sub : Icc 2 n ⊆ Icc 2 M := Icc_subset_Icc le_rfl hn
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (wt_nn _ _)).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun m _ _ => sum_nonneg fun k _ => atom_nn P s n m k))
  refine sum_le_sum fun m _ => ?_
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (wt_nn _ _)).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => atom_nn P s n m k))
  refine sum_le_sum fun k _ => ?_
  by_cases h : m^k = n <;> simp [atom, h]

private lemma atom_sum (P : ℕ → Bool) (s : ℝ) (M m k : ℕ) :
    ∑ n ∈ range M, atom P s n m k ≤ |b P m| * wt s (m^k) := by
  unfold atom
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact mul_nonneg (abs_nonneg _) (wt_nn _ _)

private lemma geom_upper (P : ℕ → Bool) {s : ℝ} (hs : 0 < s)
    {m : ℕ} (hm : 2 ≤ m) (M : ℕ) :
    ∑ k ∈ Icc 2 M, |b P m| * wt s (m^k) ≤
      |b P m| * wt (2*s) m * ∑' k : ℕ, (wt s 2)^k := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  calc
    _ ≤ ∑ k ∈ range (M+1-2), |b P m| * wt (2*s) m * (wt s 2)^k := by
      refine sum_le_sum fun k _ => ?_
      rw [wt_step, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_nn _ _) (wt_le_two hs hm) k)
        (mul_nonneg (abs_nonneg _) (wt_nn _ _))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((wt_geom hs).sum_le_tsum _ fun i _ => pow_nonneg (wt_nn _ _) i)
        (mul_nonneg (abs_nonneg _) (wt_nn _ _))

lemma e_abs (P : ℕ → Bool) {s : ℝ} (hs : 0 < s) (hb : Abs (b P) (2*s)) :
    Abs (e P) s := by
  let G := ∑' k : ℕ, (wt s 2)^k
  have g0 : 0 ≤ G := tsum_nonneg fun k => pow_nonneg (wt_nn _ _) k
  unfold Abs at hb ⊢
  refine summable_of_sum_range_le (c := (∑' m : ℕ, |b P m| * wt (2*s) m) * G)
    (fun n => mul_nonneg (abs_nonneg _) (wt_nn _ _)) fun M => ?_
  calc
    _ ≤ ∑ n ∈ range M, ∑ m ∈ Icc 2 M, ∑ k ∈ Icc 2 M, atom P s n m k :=
      sum_le_sum fun _ hn => majorize P s (mem_range.mp hn).le
    _ ≤ ∑ m ∈ Icc 2 M, |b P m| * wt (2*s) m * G := by
      rw [sum_comm]
      refine sum_le_sum fun m hm => ?_
      rw [sum_comm]
      exact (sum_le_sum fun k _ => atom_sum P s M m k).trans
        (geom_upper P hs (mem_Icc.mp hm).1 M)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (hb.sum_le_tsum _ fun _ _ => mul_nonneg (abs_nonneg _) (wt_nn _ _)) g0

private lemma b_power_bound (P : ℕ → Bool) {r : ℝ} (hr : 0 < r)
    {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    |b P m| * wt (r+r) (m^k) ≤ r⁻¹ * (wt r 2)^k := by
  have h : wt r (m^k) ≤ wt r m := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hr.le)
    have h0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    exact Real.log_le_log h0 (by exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) m)
  rw [wt_add, ← mul_assoc]
  refine mul_le_mul ((mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (b_growth P hr m))
    ?_ (wt_nn _ _) (by positivity)
  rw [wt_pow]
  exact pow_le_pow_left₀ (wt_nn _ _) (wt_le_two hr hm) k

/-- For any fixed positive power of the index, the coefficients divided by
that power are bounded. For each exponent there is at most one possible base. -/
lemma e_growth (P : ℕ → Bool) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, ∀ n : ℕ, |e P n| * wt d n ≤ C := by
  let r := d / 2
  have hr : 0 < r := half_pos hd
  refine ⟨r⁻¹ * ∑' k : ℕ, (wt r 2)^k, fun n => ?_⟩
  have hr2 : d = r+r := (add_halves d).symm
  rw [hr2]
  refine (majorize P (r+r) (le_refl n)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ k ∈ Icc 2 n, r⁻¹ * (wt r 2)^k := by
      refine sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hk).1
      by_cases h : ∃ m ∈ Icc 2 n, m^k = n
      · obtain ⟨m,hm,he⟩ := h
        rw [sum_eq_single_of_mem m hm]
        · unfold atom
          rw [ite_eq_left he]
          exact b_power_bound P hr (mem_Icc.mp hm).1 hk1
        · intro m' _ hne
          have hpow : m'^k ≠ n :=
            fun h' => hne (Nat.pow_left_injective (by omega : k ≠ 0) (h'.trans he.symm))
          exact ite_eq_right hpow
      · rw [sum_eq_zero fun m hm => show atom P (r+r) n m k = 0 from
          ite_eq_right (fun he => h ⟨m,hm,he⟩)]
        exact mul_nonneg (by positivity) (pow_nonneg (wt_nn _ _) _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((wt_geom hr).sum_le_tsum _ fun i _ => pow_nonneg (wt_nn _ _) i) (by positivity)

lemma sq_of_growth {f : ℕ → ℝ} {r s : ℝ} (h : Abs f r)
    (g : ∃ C : ℝ, ∀ n : ℕ, |f n| * wt (s-r) n ≤ C) : Sq f s := by
  obtain ⟨C,hC⟩ := g
  unfold Abs at h
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (wt_nn _ _))
    (fun n => ?_) (h.mul_left C)
  calc
    _ = (|f n| * wt (s-r) n) * (|f n| * wt r n) := by
      rw [mul_mul_mul_comm, ← sq, sq_abs, ← wt_add, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC n) (mul_nonneg (abs_nonneg _) (wt_nn _ _))

end BH26.PowTail
