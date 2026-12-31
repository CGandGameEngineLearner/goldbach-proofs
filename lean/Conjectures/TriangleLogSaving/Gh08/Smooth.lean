import Mathlib

open Finset MeasureTheory

namespace AreaH

private theorem chain {A B h c d : ℝ} (hh : 0 < h)
    (S : Finset ℕ) (u f : ℕ → ℝ) (F : ℝ → ℝ) (hf : ContinuousOn F (Set.Icc A B))
    (hs : ∀ a b, A ≤ a → a ≤ b → b ≤ B → b - a ≤ h →
      |(∑ i ∈ S.filter (fun i => a < u i ∧ u i ≤ b), f i) - ∫ t in a..b, F t| ≤
        c * (b - a) + d) (n : ℕ) :
    ∀ a b, A ≤ a → a ≤ b → b ≤ B → b - a ≤ n * h →
      |(∑ i ∈ S.filter (fun i => a < u i ∧ u i ≤ b), f i) - ∫ t in a..b, F t| ≤
        c * (b - a) + n * d := by
  induction n with
  | zero =>
    intro a b _ hab _ hl
    simp only [Nat.cast_zero, zero_mul] at hl
    obtain rfl : a = b := by linarith
    simp [show ∀ i, ¬(a < u i ∧ u i ≤ a) from fun _ h => h.1.not_ge h.2]
  | succ n ih =>
    intro a b ha hab hb hl
    rw [Nat.cast_succ, add_mul, one_mul] at hl
    let m := min (a + h) b
    have ham : a ≤ m := le_min (by linarith) hab
    have hmb : m ≤ b := min_le_right _ _
    have hm : m - a ≤ h := by linarith [show m ≤ a + h from min_le_left _ _]
    have hn : b - m ≤ n * h := by
      rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
      exact le_min (by linarith) (by nlinarith [(Nat.cast_nonneg (α := ℝ) n)])
    have hspl : (∑ i ∈ S.filter (fun i => a < u i ∧ u i ≤ b), f i) =
        (∑ i ∈ S.filter (fun i => a < u i ∧ u i ≤ m), f i) +
        ∑ i ∈ S.filter (fun i => m < u i ∧ u i ≤ b), f i := by
      simp only [sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split_ifs <;> grind
    rw [hspl, ← intervalIntegral.integral_add_adjacent_intervals
      ((hf.mono (Set.Icc_subset_Icc ha (hmb.trans hb))).intervalIntegrable_of_Icc ham)
      ((hf.mono (Set.Icc_subset_Icc (ha.trans ham) hb)).intervalIntegrable_of_Icc hmb), add_sub_add_comm]
    rw [Nat.cast_succ]
    refine (abs_add_le _ _).trans ((add_le_add (hs a m ha ham (hmb.trans hb) hm)
      (ih m b (ha.trans ham) hmb hb hn)).trans ?_)
    exact le_of_eq (by ring)

private theorem smallBound {a b η δ K : ℝ} (hab : a ≤ b) (he : 0 < η)
    (S : Finset ℕ) (u w : ℕ → ℝ) (ρ g : ℝ → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ContinuousOn ρ (Set.Icc a b))
    (hr : ∀ x ∈ Set.Icc a b, 0 ≤ ρ x ∧ ρ x ≤ 10)
    (hg : ContinuousOn g (Set.Icc a b))
    (hk : |g a| ≤ K) (ho : ∀ x ∈ Set.Icc a b, |g x - g a| ≤ η)
    (hd : |(∑ i ∈ S.filter (fun i => a < u i ∧ u i ≤ b), w i) -
      ∫ t in a..b, ρ t| ≤ δ) :
    |(∑ i ∈ S.filter (fun i => a < u i ∧ u i ≤ b), w i * g (u i)) -
      ∫ t in a..b, ρ t * g t| ≤ 20 * η * (b - a) + (K + η) * δ := by
  let T := S.filter (fun i => a < u i ∧ u i ≤ b)
  have hu (t : ℝ) (ht : t ∈ Set.uIoc a b) : t ∈ Set.Icc a b := by
    rw [Set.uIoc_of_le hab] at ht
    exact ⟨ht.1.le, ht.2⟩
  have hb : |∫ t in a..b, ρ t| ≤ 10 * (b - a) := by
    rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    obtain ⟨hp, hl⟩ := hr t (hu t ht)
    rwa [Real.norm_eq_abs, abs_of_nonneg hp]
  have ht : (∑ i ∈ T, w i) ≤ 10 * (b - a) + δ := by
    dsimp [T]
    linarith [(abs_le.mp hd).2, (abs_le.mp hb).2]
  have hwg : |(∑ i ∈ T, w i * g (u i)) - (∑ i ∈ T, w i) * g a| ≤
      (10 * (b - a) + δ) * η := by
    rw [sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ht he.le))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi, h1, h2⟩ := mem_filter.mp hi
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (ho _ ⟨h1.le,h2⟩) (hw i hi)
  have hi : |(∫ t in a..b, ρ t * g t) - (∫ t in a..b, ρ t) * g a| ≤
      10 * η * (b - a) := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub (f := fun t => ρ t * g t) (g := fun t => ρ t * g a)
      ((hc.mul hg).intervalIntegrable_of_Icc hab)
      ((hc.mul continuousOn_const).intervalIntegrable_of_Icc hab),
      ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht'
    obtain ⟨hp, hl⟩ := hr t (hu t ht')
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul hl (ho t (hu t ht')) (abs_nonneg _) (by norm_num)
  have hm : |(∑ i ∈ T, w i) * g a - (∫ t in a..b, ρ t) * g a| ≤ δ * K := by
    rw [← sub_mul, abs_mul]
    exact mul_le_mul hd hk (abs_nonneg _) ((abs_nonneg _).trans hd)
  dsimp [T] at hwg hm
  rw [abs_le] at hwg hm hi ⊢
  constructor <;> linarith

theorem smooth {A B C D : ℝ} (hab : A < B) (hcd : C ≤ D)
    (g : ℝ → ℝ → ℝ) (hg : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2)
      (Set.Icc C D ×ˢ Set.Icc A B))
    (ε : ℝ) (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : Finset ℕ) (u w : ℕ → ℝ) (ρ : ℝ → ℝ),
    (∀ i ∈ S, 0 ≤ w i) → ContinuousOn ρ (Set.Icc A B) →
    (∀ x ∈ Set.Icc A B, 0 ≤ ρ x ∧ ρ x ≤ 10) →
    (∀ a b, A ≤ a → a ≤ b → b ≤ B →
      |(∑ i ∈ S.filter (fun i => a < u i ∧ u i ≤ b), w i) - ∫ t in a..b, ρ t| ≤ δ) →
    ∀ a b, A ≤ a → a ≤ b → b ≤ B → ∀ z ∈ Set.Icc C D,
    |(∑ i ∈ S.filter (fun i => a < u i ∧ u i ≤ b), w i * g z (u i)) -
      ∫ t in a..b, ρ t * g z t| ≤ ε := by
  have hc : IsCompact (Set.Icc C D ×ˢ Set.Icc A B) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn hg
  have hk : 0 ≤ K := (norm_nonneg _).trans (hK (C,A) ⟨⟨le_rfl,hcd⟩,⟨le_rfl,hab.le⟩⟩)
  let η := ε / (40 * (B - A))
  have hp : 0 < B - A := sub_pos.mpr hab
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨h, hh, hu⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hc.uniformContinuousOn_of_continuous hg) η hη
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - A) / h)
  have hn' := (div_lt_iff₀ hh).mp hn
  have hnp : 0 < (n : ℝ) := lt_trans (div_pos hp hh) hn
  let δ := ε / (2 * n * (K + η))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, ?_⟩
  intro S u w ρ hw hr hr' hs a b ha hab' hb z hz
  have hgz : ContinuousOn (g z) (Set.Icc A B) :=
    hg.comp (f := fun x : ℝ => (z,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨hz,hx⟩)
  refine (chain (c := 20 * η) (d := (K + η) * δ) hh S u (fun i => w i * g z (u i))
    (fun t => ρ t * g z t) (hr.mul hgz) ?_ n a b ha hab' hb (by linarith)).trans ?_
  swap
  · calc
      _ ≤ 20 * η * (B - A) + n * ((K + η) * δ) := by
        gcongr
      _ = ε := by
        have h₁ : η * (40 * (B - A)) = ε := div_mul_cancel₀ _ (by positivity)
        have h₂ : δ * (2 * n * (K + η)) = ε := div_mul_cancel₀ _ (by positivity)
        linarith
  · intro s t h₁ h₂ h₃ h₄
    have hsub := Set.Icc_subset_Icc h₁ h₃
    have hsz : (z,s) ∈ Set.Icc C D ×ˢ Set.Icc A B := ⟨hz,h₁,h₂.trans h₃⟩
    refine smallBound h₂ hη S u w ρ (g z) hw (hr.mono hsub)
      (fun x hx => hr' x (hsub hx)) (hgz.mono hsub) ?_ ?_ (hs s t h₁ h₂ h₃)
    · simpa only [Real.norm_eq_abs] using hK (z,s) hsz
    · intro x hx
      rw [← Real.dist_eq]
      apply hu (z,x) ⟨hz,hsub hx⟩ (z,s) hsz
      rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact max_le hh.le (by linarith [hx.2])

end AreaH
