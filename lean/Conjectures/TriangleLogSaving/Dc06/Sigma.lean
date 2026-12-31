import Conjectures.TriangleLogSaving.Dc06.Defs

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
open Finset Real
open scoped Classical
noncomputable section
namespace Lanes
open Wdg
variable {K Z N D : ℕ} {X V d δ : ℝ}

-- Adapted divisorSum from our prior LongE.Sigma proof.
private theorem divisorSum {N : ℕ} (hn : 0 < N) (s : Finset ℕ) (hs : s ⊆ N.primeFactors) :
    (∏ p ∈ s, (1 + (p : ℝ)⁻¹)) ≤ 1 + log N := by
  let f (t : Finset ℕ) := ∏ p ∈ t, p
  have sub (t : Finset ℕ) (ht : t ∈ s.powerset) : t ⊆ N.primeFactors :=
    (mem_powerset.mp ht).trans hs
  have inv (t : Finset ℕ) (ht : t ∈ s.powerset) : (f t).primeFactors = t :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (sub t ht hp)
  have inj : Set.InjOn f s.powerset := by
    intro t ht u hu h
    exact (inv t ht).symm.trans ((congrArg Nat.primeFactors h).trans (inv u hu))
  have inc : s.powerset.image f ⊆ Icc 1 N := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    have hdv : f t ∣ N :=
      (prod_dvd_prod_of_subset _ _ (fun i => i) (sub t ht)).trans (Nat.prod_primeFactors_dvd N)
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdv hn, Nat.le_of_dvd hn hdv⟩
  rw [prod_one_add]
  calc
    _ = ∑ d ∈ s.powerset.image f, (d : ℝ)⁻¹ := by
      rw [sum_image inj]
      simp only [f, Nat.cast_prod, prod_inv_distrib]
    _ ≤ ∑ d ∈ Icc 1 N, (d : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg inc (by intros; positivity)
    _ ≤ 1 + log N := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log N

private def corr (p : ℕ) : ℝ := (p : ℝ)^2 / (((p:ℝ)-1)*(p+1))

private theorem corr_ge {p : ℕ} (hp : 2 ≤ p) : 1 ≤ corr p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold corr
  rw [le_div_iff₀ (mul_pos (by linarith) (by positivity))]
  nlinarith

private theorem telescope (N : ℕ) (hn : 1 ≤ N) :
    (∏ p ∈ Icc 2 N, corr p) = 2*(N:ℝ)/(N+1) := by
  induction N, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have he : Icc 2 (n+1) = insert (n+1) (Icc 2 n) := by
      ext p
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, prod_insert (by simp), ih, corr, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp

theorem sup_sg (g : Site K Z N D X V d δ) : sg N ≤ 100*log Z := by
  have hn : 0 < N := by have := g.lowD; omega
  have hz : 0 < Z := by have := g.zn; omega
  have hl : log N ≤ log 2 + log Z := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast (show N ≤ 2*Z by have := g.zn; omega))
  let P := (Icc 3 N).filter Nat.Prime
  have h3 (p : ℕ) (hp : p ∈ P) : 3 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hc : (∏ p ∈ P, corr p) ≤ 2 := by
    have sub : P ⊆ Icc 2 N := fun p hp =>
      mem_Icc.mpr ⟨by have := h3 p hp; omega, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
    refine (prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (corr_ge (mem_Icc.mp (sub hp)).1))
      (fun p hp _ => corr_ge (mem_Icc.mp hp).1)).trans ?_
    rw [telescope N hn, div_le_iff₀ (by positivity)]
    linarith
  have hd : (∏ p ∈ P, if p ∣ N then 1 + (p:ℝ)⁻¹ else 1) ≤ 1 + log N := by
    rw [← prod_filter]
    apply divisorSum hn
    intro p hp
    obtain ⟨hp,hdiv⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hdiv,hn.ne'⟩
  unfold sg
  calc
    _ ≤ 2 * ∏ p ∈ P, (corr p * (if p ∣ N then 1 + (p:ℝ)⁻¹ else 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply prod_le_prod₀
      · intro p hp
        have h : (3:ℝ) ≤ p := by exact_mod_cast h3 p hp
        have h1 : 0 < (p:ℝ)-1 := by linarith
        have h2 : 0 < (p:ℝ)-2 := by linarith
        apply mul_nonneg
        · rw [sub_nonneg, div_le_iff₀ (by positivity)]
          nlinarith
        · split <;> positivity
      · intro p hp
        have h : (3:ℝ) ≤ p := by exact_mod_cast h3 p hp
        have h1 : 0 < (p:ℝ)-1 := by linarith
        have h2 : 0 < (p:ℝ)-2 := by linarith
        have h0 : 0 < (p:ℝ) := by linarith
        split
        · apply le_of_eq
          unfold corr
          field_simp
          ring
        · rw [mul_one, mul_one]
          exact (sub_le_self _ (by positivity)).trans (corr_ge (by have := h3 p hp; omega))
    _ ≤ 2 * (2 * (1 + log N)) := by
      rw [prod_mul_distrib]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hc hd (prod_nonneg fun p _ => by split <;> positivity) (by norm_num)
    _ ≤ _ := by linarith [g.large, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Lanes
