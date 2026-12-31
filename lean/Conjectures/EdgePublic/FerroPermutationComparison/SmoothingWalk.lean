import Conjectures.EdgePublic.FerroPermutationComparison.WordSpaceAndFourier

namespace FerroPermCmp

open Finset BigOperators

section SmoothingAndWalk

noncomputable def muKernel (l l0 : ℕ) (u : Torus l) : ℝ :=
  ((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
    if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then 1 else 0

lemma muKernel_nonneg (l l0 : ℕ) (u : Torus l) : 0 ≤ muKernel l l0 u := by
  unfold muKernel
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma muKernel_sum_one {l l0 : ℕ} (hl0 : 1 ≤ l0) :
    ∑ u : Torus l, muKernel l l0 u = 1 := by
  unfold muKernel
  rw [← Finset.mul_sum]
  have hswap : ∑ u : Torus l, ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
      (if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) =
      ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0, (1 : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_ite_eq Finset.univ (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b)]
    simp
  rw [hswap]
  simp only [Finset.sum_const, Finset.card_univ, BoxPt, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hl0_pos : (0 : ℝ) < (l0 : ℝ) := by exact_mod_cast hl0
  push_cast
  field_simp

lemma muKernel_symm (l l0 : ℕ) (u : Torus l) : muKernel l l0 (-u) = muKernel l l0 u := by
  unfold muKernel
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  have hiff : (boxEmb (0 : Torus l) b - boxEmb (0 : Torus l) a = -u) ↔
      (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u) := by
    constructor <;> intro h
    · calc boxEmb 0 a - boxEmb 0 b = -(boxEmb 0 b - boxEmb 0 a) := by abel
        _ = -(-u) := by rw [h]
        _ = u := neg_neg u
    · calc boxEmb 0 b - boxEmb 0 a = -(boxEmb 0 a - boxEmb 0 b) := by abel
        _ = -u := by rw [h]
  simp [hiff]

lemma muKernel_le {l l0 : ℕ} (hl0 : 1 ≤ l0) (hl0R : l0 ≤ l + 3) (u : Torus l) :
    muKernel l l0 u ≤ ((l0 : ℝ) ^ 3)⁻¹ := by
  unfold muKernel
  have hinj := boxEmb_injective (0 : Torus l) hl0R hl0R hl0R
  have hinner : ∀ a : BoxPt l0 l0 l0,
      ∑ b : BoxPt l0 l0 l0, (if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) ≤ 1 := by
    intro a
    by_cases hex : ∃ b : BoxPt l0 l0 l0, boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u
    · obtain ⟨b₀, hb₀⟩ := hex
      rw [Finset.sum_eq_single b₀]
      · simp [hb₀]
      · intro b _ hne
        have hne' : boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b ≠ u := by
          intro heq
          apply hne; apply hinj
          have h1 : boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b =
              boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b₀ := heq.trans hb₀.symm
          have h2 : -(boxEmb (0 : Torus l) b) = -(boxEmb (0 : Torus l) b₀) := by
            exact add_left_cancel (a := boxEmb (0 : Torus l) a) (by simpa [sub_eq_add_neg] using h1)
          exact neg_injective h2
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ b₀) h
    · push Not at hex
      have h0 : ∑ b : BoxPt l0 l0 l0,
          (if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [hex b]
      linarith
  have hsum : ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
      (if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) ≤ (l0 : ℝ) ^ 3 := by
    calc
      ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
          (if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0)
          ≤ ∑ _a : BoxPt l0 l0 l0, (1 : ℝ) := Finset.sum_le_sum fun a _ => hinner a
      _ = (l0 : ℝ) ^ 3 := by
        simp [BoxPt, Fintype.card_prod, Fintype.card_fin]; ring
  have hl0_pos : (0 : ℝ) < (l0 : ℝ) := by exact_mod_cast hl0
  calc
    ((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
        (if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0)
        ≤ ((l0 : ℝ) ^ 6)⁻¹ * (l0 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((l0 : ℝ) ^ 3)⁻¹ := by field_simp

lemma muKernel_zero {l l0 : ℕ} (hl0 : 1 ≤ l0) (hl0R : l0 ≤ l + 3) :
    muKernel l l0 0 = ((l0 : ℝ) ^ 3)⁻¹ := by
  unfold muKernel
  have hinj := boxEmb_injective (0 : Torus l) hl0R hl0R hl0R
  have hinner : ∀ a : BoxPt l0 l0 l0,
      ∑ b : BoxPt l0 l0 l0, (if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = 0 then (1 : ℝ) else 0) = 1 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne
      have hne' : boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b ≠ 0 :=
        fun h => hne (hinj (sub_eq_zero.mp h)).symm
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, BoxPt, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hl0_pos : (0 : ℝ) < (l0 : ℝ) := by exact_mod_cast hl0
  push_cast
  field_simp

noncomputable def hatMu (l l0 : ℕ) (k : Torus l) : ℝ :=
  ∑ u : Torus l, muKernel l l0 u * Real.cos (2 * Real.pi * torusDot k u / ((l : ℝ) + 3))

lemma hatMu_nonneg (l l0 : ℕ) (k : Torus l) : 0 ≤ hatMu l l0 k := by
  unfold hatMu muKernel
  have hrew : ∑ u : Torus l, (((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
      if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) *
        Real.cos (2 * Real.pi * torusDot k u / ((l : ℝ) + 3)) =
      ((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
        Real.cos (2 * Real.pi * torusDot k (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b) / ((l : ℝ) + 3)) := by
    have hpull : ∀ u : Torus l, (((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
        if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) *
          Real.cos (2 * Real.pi * torusDot k u / ((l : ℝ) + 3)) =
        ((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
          (if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) *
            Real.cos (2 * Real.pi * torusDot k u / ((l : ℝ) + 3)) := by
      intro u; rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_mul]
    simp_rw [hpull, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b)]
    · simp
    · intro u _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrew]
  have hsq : ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
      Real.cos (2 * Real.pi * torusDot k (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b) / ((l : ℝ) + 3)) =
      (∑ a : BoxPt l0 l0 l0, Real.cos (2 * Real.pi * torusDot k (boxEmb (0 : Torus l) a) / ((l : ℝ) + 3))) ^ 2 +
      (∑ a : BoxPt l0 l0 l0, Real.sin (2 * Real.pi * torusDot k (boxEmb (0 : Torus l) a) / ((l : ℝ) + 3))) ^ 2 := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    rw [sub_eq_add_neg, (torusDot_angle_add k _ _).1]
    have harg : 2 * Real.pi * (torusDot k (boxEmb (0 : Torus l) a) + torusDot k (-(boxEmb (0 : Torus l) b))) / ((l : ℝ) + 3) =
        2 * Real.pi * torusDot k (boxEmb (0 : Torus l) a) / ((l : ℝ) + 3) +
        2 * Real.pi * torusDot k (-(boxEmb (0 : Torus l) b)) / ((l : ℝ) + 3) := by ring
    rw [harg, Real.cos_add, (torusDot_angle_neg k _).1, (torusDot_angle_neg k _).2]; ring
  rw [hsq]
  positivity

lemma hatMu_zero {l l0 : ℕ} (hl0 : 1 ≤ l0) : hatMu l l0 0 = 1 := by
  unfold hatMu
  have h0 : ∀ u : Torus l, Real.cos (2 * Real.pi * torusDot (0 : Torus l) u / ((l : ℝ) + 3)) = 1 :=
    fun u => by simp [torusDot]
  simp_rw [h0, mul_one]
  exact muKernel_sum_one hl0

lemma muKernel_conv_cos (l l0 : ℕ) (k z : Torus l) :
    ∑ u : Torus l, muKernel l l0 u * Real.cos (2 * Real.pi * torusDot k (z + u) / ((l : ℝ) + 3)) =
      hatMu l l0 k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) := by
  have hsin0 : ∑ u : Torus l, muKernel l l0 u * Real.sin (2 * Real.pi * torusDot k u / ((l : ℝ) + 3)) = 0 := by
    have hneg : ∑ u : Torus l, muKernel l l0 u * Real.sin (2 * Real.pi * torusDot k u / ((l : ℝ) + 3)) =
        - ∑ u : Torus l, muKernel l l0 u * Real.sin (2 * Real.pi * torusDot k u / ((l : ℝ) + 3)) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.neg (Torus l)) _ _ fun u => ?_
      simp only [Equiv.neg_apply, muKernel_symm, (torusDot_angle_neg k u).2]
      ring
    linarith
  have hpt : ∀ u : Torus l,
      muKernel l l0 u * Real.cos (2 * Real.pi * torusDot k (z + u) / ((l : ℝ) + 3)) =
      (muKernel l l0 u * Real.cos (2 * Real.pi * torusDot k u / ((l : ℝ) + 3))) *
        Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) -
      (muKernel l l0 u * Real.sin (2 * Real.pi * torusDot k u / ((l : ℝ) + 3))) *
        Real.sin (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) := by
    intro u
    rw [(torusDot_angle_add k z u).1]
    have harg : 2 * Real.pi * (torusDot k z + torusDot k u) / ((l : ℝ) + 3) =
        2 * Real.pi * torusDot k z / ((l : ℝ) + 3) + 2 * Real.pi * torusDot k u / ((l : ℝ) + 3) := by ring
    rw [harg, Real.cos_add]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, hsin0, zero_mul, sub_zero]
  rfl

noncomputable def walkProb : ℕ → ℤ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | t + 1, n => (1 / 2 : ℝ) * walkProb t n + (1 / 4 : ℝ) * walkProb t (n - 1) +
      (1 / 4 : ℝ) * walkProb t (n + 1)

lemma walkProb_nonneg : ∀ (t : ℕ) (n : ℤ), 0 ≤ walkProb t n := by
  intro t
  induction t with
  | zero => intro n; unfold walkProb; split_ifs <;> norm_num
  | succ t' ih =>
    intro n; unfold walkProb
    have h1 := ih n; have h2 := ih (n - 1); have h3 := ih (n + 1)
    linarith

lemma walkProb_eq_zero_of_abs_gt : ∀ (t : ℕ) (n : ℤ), (t : ℤ) < |n| → walkProb t n = 0 := by
  intro t
  induction t with
  | zero =>
    intro n hn; unfold walkProb
    have hne : n ≠ 0 := by intro h; rw [h] at hn; simp at hn
    simp [hne]
  | succ t' ih =>
    intro n hn; unfold walkProb
    have h1 : (t' : ℤ) < |n| := by omega
    have h2 : (t' : ℤ) < |n - 1| := by
      have : |n| ≤ |n - 1| + 1 := by
        have := abs_add_le (n - 1) 1; simp at this; linarith
      omega
    have h3 : (t' : ℤ) < |n + 1| := by
      have : |n| ≤ |n + 1| + 1 := by
        have := abs_add_le (n + 1) (-1); simp at this; linarith
      omega
    rw [ih n h1, ih (n - 1) h2, ih (n + 1) h3]; ring

private lemma walkProb_sum_shift (t : ℕ) (f : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ), walkProb (t + 1) n * f n =
      ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ),
        walkProb t n * ((1 / 2 : ℝ) * f n + (1 / 4 : ℝ) * f (n + 1) + (1 / 4 : ℝ) * f (n - 1)) := by
  have hzero : ∀ (a b : ℤ) (g : ℤ → ℝ),
      (∀ n, (t : ℤ) < |n| → g n = 0) → (t : ℤ) ≤ b → a ≤ -(t : ℤ) →
      ∑ n ∈ Finset.Icc a b, g n = ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), g n := by
    intro a b g hg hb ha
    symm
    apply Finset.sum_subset
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro n hn hnot
      apply hg n
      simp only [Finset.mem_Icc] at hn hnot
      rw [lt_abs]
      omega
  have hstep : ∑ n ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ), walkProb (t + 1) n * f n =
      (1 / 2 : ℝ) * (∑ n ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ), walkProb t n * f n) +
      (1 / 4 : ℝ) * (∑ n ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ), walkProb t (n - 1) * f n) +
      (1 / 4 : ℝ) * (∑ n ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ), walkProb t (n + 1) * f n) := by
    simp only [walkProb]
    have hpt : ∀ n : ℤ, ((1 / 2 : ℝ) * walkProb t n + (1 / 4 : ℝ) * walkProb t (n - 1) +
        (1 / 4 : ℝ) * walkProb t (n + 1)) * f n =
        (1 / 2 : ℝ) * (walkProb t n * f n) + (1 / 4 : ℝ) * (walkProb t (n - 1) * f n) +
        (1 / 4 : ℝ) * (walkProb t (n + 1) * f n) := fun n => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hstep]
  have hA : ∑ n ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ), walkProb t n * f n =
      ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), walkProb t n * f n :=
    hzero _ _ _ (fun n hn => by rw [walkProb_eq_zero_of_abs_gt t n hn, zero_mul]) (by omega) (by omega)
  have hB : ∑ n ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ), walkProb t (n - 1) * f n =
      ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), walkProb t n * f (n + 1) := by
    have hbij : ∑ n ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ), walkProb t (n - 1) * f n =
        ∑ m ∈ Finset.Icc (-((t + 2 : ℕ) : ℤ)) (t : ℤ), walkProb t m * f (m + 1) := by
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro _ _ _ _ h; omega
      · intro m hm; exact ⟨m + 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by omega⟩
      · intro n _; congr 2; omega
    rw [hbij]
    exact hzero _ _ _ (fun n hn => by rw [walkProb_eq_zero_of_abs_gt t n hn, zero_mul]) le_rfl (by omega)
  have hC : ∑ n ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ), walkProb t (n + 1) * f n =
      ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), walkProb t n * f (n - 1) := by
    have hbij : ∑ n ∈ Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ), walkProb t (n + 1) * f n =
        ∑ m ∈ Finset.Icc (-(t : ℤ)) ((t + 2 : ℕ) : ℤ), walkProb t m * f (m - 1) := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro _ _ _ _ h; omega
      · intro m hm; exact ⟨m - 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by omega⟩
      · intro n _; congr 2; omega
    rw [hbij]
    exact hzero _ _ _ (fun n hn => by rw [walkProb_eq_zero_of_abs_gt t n hn, zero_mul]) (by omega) le_rfl
  rw [hA, hB, hC]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro n _; ring

lemma walkProb_sum_one : ∀ t : ℕ, ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), walkProb t n = 1 := by
  intro t
  induction t with
  | zero => simp [walkProb]
  | succ t' ih =>
    have h := walkProb_sum_shift t' (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    have h1 : ((1 / 2 : ℝ) + 1 / 4 + 1 / 4) = 1 := by norm_num
    rw [h]
    simp_rw [show ∀ n : ℤ, walkProb t' n * ((1 / 2 : ℝ) + 1 / 4 + 1 / 4) = walkProb t' n from fun n => by rw [h1, mul_one]]
    exact ih

lemma walkProb_cos (θ : ℝ) : ∀ t : ℕ,
    ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), walkProb t n * Real.cos (θ * (n : ℝ)) =
      ((1 + Real.cos θ) / 2) ^ t := by
  intro t
  induction t with
  | zero => simp [walkProb]
  | succ t' ih =>
    rw [walkProb_sum_shift t' (fun n => Real.cos (θ * (n : ℝ)))]
    have htrig : ∀ n : ℤ,
        (1 / 2 : ℝ) * Real.cos (θ * (n : ℝ)) +
        (1 / 4 : ℝ) * Real.cos (θ * ((n + 1 : ℤ) : ℝ)) +
        (1 / 4 : ℝ) * Real.cos (θ * ((n - 1 : ℤ) : ℝ)) =
        ((1 + Real.cos θ) / 2) * Real.cos (θ * (n : ℝ)) := by
      intro n
      have h1 : θ * ((n + 1 : ℤ) : ℝ) = θ * (n : ℝ) + θ := by push_cast; ring
      have h2 : θ * ((n - 1 : ℤ) : ℝ) = θ * (n : ℝ) - θ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring
    simp_rw [htrig, ← mul_assoc, mul_comm (walkProb t' _) ((1 + Real.cos θ) / 2), mul_assoc,
      ← Finset.mul_sum, ih]
    ring

lemma walkProb_second_moment : ∀ t : ℕ,
    ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), walkProb t n * ((n : ℝ) ^ 2) = (t : ℝ) / 2 := by
  intro t
  induction t with
  | zero => simp [walkProb]
  | succ t' ih =>
    rw [walkProb_sum_shift t' (fun n => (n : ℝ) ^ 2)]
    have hpt : ∀ n : ℤ,
        walkProb t' n * ((1 / 2 : ℝ) * (n : ℝ) ^ 2 + (1 / 4 : ℝ) * ((n + 1 : ℤ) : ℝ) ^ 2 +
          (1 / 4 : ℝ) * ((n - 1 : ℤ) : ℝ) ^ 2) =
        walkProb t' n * (n : ℝ) ^ 2 + (1 / 2 : ℝ) * walkProb t' n := by
      intro n; push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ih, walkProb_sum_one]
    push_cast; ring

lemma walkProb_first_moment (t : ℕ) :
    ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), walkProb t n * |(n : ℝ)| ≤ Real.sqrt ((t : ℝ) / 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (-(t : ℤ)) (t : ℤ))
    (fun n => Real.sqrt (walkProb t n)) (fun n => Real.sqrt (walkProb t n) * |(n : ℝ)|)
  have hL : ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ),
      Real.sqrt (walkProb t n) * (Real.sqrt (walkProb t n) * |(n : ℝ)|) =
      ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), walkProb t n * |(n : ℝ)| := by
    apply Finset.sum_congr rfl; intro n _
    rw [← mul_assoc, Real.mul_self_sqrt (walkProb_nonneg t n)]
  have hR1 : ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), (Real.sqrt (walkProb t n)) ^ 2 = 1 := by
    have hc : ∀ n : ℤ, (Real.sqrt (walkProb t n)) ^ 2 = walkProb t n :=
      fun n => Real.sq_sqrt (walkProb_nonneg t n)
    simp_rw [hc]; exact walkProb_sum_one t
  have hR2 : ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), (Real.sqrt (walkProb t n) * |(n : ℝ)|) ^ 2 = (t : ℝ) / 2 := by
    have hc : ∀ n : ℤ, (Real.sqrt (walkProb t n) * |(n : ℝ)|) ^ 2 = walkProb t n * (n : ℝ) ^ 2 :=
      fun n => by rw [mul_pow, Real.sq_sqrt (walkProb_nonneg t n), sq_abs]
    simp_rw [hc]; exact walkProb_second_moment t
  rw [hL, hR1, hR2, one_mul] at hcs
  have hnn : 0 ≤ ∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), walkProb t n * |(n : ℝ)| :=
    Finset.sum_nonneg fun n _ => mul_nonneg (walkProb_nonneg t n) (abs_nonneg _)
  have hsq : (∑ n ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), walkProb t n * |(n : ℝ)|) ^ 2 ≤
      (Real.sqrt ((t : ℝ) / 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; exact hcs
  nlinarith [Real.sqrt_nonneg ((t : ℝ) / 2)]

lemma cos_nonzero_freq_le {l : ℕ} {a : ZMod (l + 3)} (ha : a ≠ 0) :
    Real.cos (2 * Real.pi * (a.val : ℝ) / ((l : ℝ) + 3)) ≤
      Real.cos (2 * Real.pi / ((l : ℝ) + 3)) := by
  let R := l + 3
  have hRc : (R : ℝ) = (l : ℝ) + 3 := by dsimp [R]; push_cast; rfl
  have ha1 : 1 ≤ a.val := Nat.pos_of_ne_zero fun h0 => ha (ZMod.val_injective R (h0.trans ZMod.val_zero.symm))
  have haR : a.val ≤ R - 1 := by have := ZMod.val_lt a; omega
  have hθ0 : 0 ≤ 2 * Real.pi / ((l : ℝ) + 3) := by positivity
  have hθ1 : 2 * Real.pi / ((l : ℝ) + 3) ≤ 2 * Real.pi * (a.val : ℝ) / ((l : ℝ) + 3) := by
    have : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast ha1
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [Real.pi_pos]
  have hθ2 : 2 * Real.pi * (a.val : ℝ) / ((l : ℝ) + 3) ≤ 2 * Real.pi - 2 * Real.pi / ((l : ℝ) + 3) := by
    have hle : (a.val : ℝ) + 1 ≤ (l : ℝ) + 3 := by
      have : a.val + 1 ≤ R := by omega
      have : ((a.val + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast this
      rw [hRc] at this; push_cast at this; linarith
    have hRpos' : (0 : ℝ) < (l : ℝ) + 3 := by positivity
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hRpos']
    nlinarith [Real.pi_pos]
  have hpi_le : 2 * Real.pi / ((l : ℝ) + 3) ≤ Real.pi := by
    have hR3 : (3 : ℝ) ≤ (l : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) l]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  by_cases hle_pi : 2 * Real.pi * (a.val : ℝ) / ((l : ℝ) + 3) ≤ Real.pi
  · exact Real.strictAntiOn_cos.antitoneOn
      ⟨hθ0, hpi_le⟩ ⟨by linarith, hle_pi⟩ hθ1
  · have hsym : Real.cos (2 * Real.pi * (a.val : ℝ) / ((l : ℝ) + 3)) =
        Real.cos (2 * Real.pi - 2 * Real.pi * (a.val : ℝ) / ((l : ℝ) + 3)) := by
      rw [Real.cos_two_pi_sub]
    rw [hsym]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨hθ0, hpi_le⟩ ⟨by linarith, by linarith⟩ (by linarith)

private lemma torus_cos_zsmul {l : ℕ} (k : Torus l) (d : Fin 3) (n : ℤ) :
    Real.cos (2 * Real.pi * torusDot k (n • unitVec l d) / ((l : ℝ) + 3)) =
      Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (n : ℝ)) := by
  have hstep_pos : ∀ m : ℕ,
      Real.cos (2 * Real.pi * torusDot k (m • unitVec l d) / ((l : ℝ) + 3)) =
        Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (m : ℝ)) ∧
      Real.sin (2 * Real.pi * torusDot k (m • unitVec l d) / ((l : ℝ) + 3)) =
        Real.sin (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (m : ℝ)) := by
    intro m
    induction m with
    | zero => simp [torusDot]
    | succ m' ih =>
      rw [succ_nsmul, (torusDot_angle_add k _ _).1, (torusDot_angle_add k _ _).2]
      have hu : torusDot k (unitVec l d) = ((k d).val : ℝ) := by
        have hR3 : 1 < l + 3 := by omega
        have h1val : ((1 : ZMod (l + 3)).val : ℕ) = 1 := by
          simpa using ZMod.val_natCast_of_lt hR3
        fin_cases d <;> simp [torusDot, unitVec, h1val]
      have harg : 2 * Real.pi * (torusDot k (m' • unitVec l d) + torusDot k (unitVec l d)) / ((l : ℝ) + 3) =
          2 * Real.pi * torusDot k (m' • unitVec l d) / ((l : ℝ) + 3) +
          2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) := by rw [hu]; ring
      have hargR : 2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * ((m' + 1 : ℕ) : ℝ) =
          2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (m' : ℝ) +
          2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) := by push_cast; ring
      rw [harg, hargR, Real.cos_add, Real.sin_add, Real.cos_add, Real.sin_add, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  cases n with
  | ofNat m => exact (hstep_pos m).1
  | negSucc m =>
    have hneg : (Int.negSucc m) • unitVec l d = - (((m + 1 : ℕ) : ℤ) • unitVec l d) := by
      rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl
    rw [hneg, natCast_zsmul, (torusDot_angle_neg k _).1, (hstep_pos (m + 1)).1]
    have hcast : 2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * ((Int.negSucc m : ℤ) : ℝ) =
        - (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * ((m + 1 : ℕ) : ℝ)) := by
      rw [Int.cast_negSucc]; push_cast; ring
    rw [hcast, Real.cos_neg]

private lemma ty7_Hmu_shift_ub (l l0 : ℕ) (hl0 : 1 ≤ l0)
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) (d : Fin 3) (n : ℤ) :
    let e : ℝ := torusEnergy l v / (((l + 3) ^ 3 : ℕ) : ℝ)
    ∑ u : Torus l, muKernel l l0 u * hAvg (wordAction (Torus l) ((l + 3) ^ 3)) (n • unitVec l d + u) v.ofLp ≤
      (|(n : ℝ)| + 3 * (l0 : ℝ)) *
        ((|(n : ℝ)| + (l0 : ℝ)) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp +
         (l0 : ℝ) * (e - dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp)) := by
  intro e
  have hE_sum : dDir (wordAction (Torus l) ((l + 3) ^ 3)) 0 v.ofLp +
      dDir (wordAction (Torus l) ((l + 3) ^ 3)) 1 v.ofLp +
      dDir (wordAction (Torus l) ((l + 3) ^ 3)) 2 v.ofLp = e := by
    dsimp only [e, torusEnergy, dDir, hAvg]
    rw [Fintype.sum_prod_type]
    have hswap : ∑ x : Torus l, ∑ j : Fin 3, hForm (wordAction (Torus l) ((l + 3) ^ 3)) x (edgeTip x j) v.ofLp =
        ∑ j : Fin 3, ∑ x : Torus l, hForm (wordAction (Torus l) ((l + 3) ^ 3)) x (x + unitVec l j) v.ofLp := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro x _
      have htip : edgeTip x j = x + unitVec l j := by funext i; simp [edgeTip, unitVec]
      rw [htip]
    rw [hswap, Fin.sum_univ_three]
    ring
  have hbox_bd : ∀ a b : BoxPt l0 l0 l0,
      hAvg (wordAction (Torus l) ((l + 3) ^ 3))
        (n • unitVec l d + (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b)) v.ofLp ≤
      (|(n : ℝ)| + 3 * (l0 : ℝ)) *
        ((|(n : ℝ)| + (l0 : ℝ)) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp +
         (l0 : ℝ) * (e - dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp)) := by
    intro a b
    let k : Fin 3 → ℤ := fun j =>
      (if j = d then n else 0) + match j with
        | 0 => (a.1.1 : ℤ) - (b.1.1 : ℤ)
        | 1 => (a.2.1.1 : ℤ) - (b.2.1.1 : ℤ)
        | 2 => (a.2.2.1 : ℤ) - (b.2.2.1 : ℤ)
    have hdisp : n • unitVec l d + (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b) = dispOfInt l k := by
      funext j
      fin_cases j <;> fin_cases d <;> simp [unitVec, boxEmb, dispOfInt, k, zsmul_eq_mul]
    rw [hdisp]
    have htd := torus_disp_bound (wordAction (Torus l) ((l + 3) ^ 3)) k v.ofLp
    have hdiff : ∀ (u w : Fin l0), |(u.1 : ℝ) - (w.1 : ℝ)| ≤ (l0 : ℝ) := by
      intro u w
      have hu : (u.1 : ℝ) < (l0 : ℝ) := by exact_mod_cast u.2
      have hw : (w.1 : ℝ) < (l0 : ℝ) := by exact_mod_cast w.2
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) u.1, Nat.cast_nonneg (α := ℝ) w.1]
    have hkj : ∀ j : Fin 3, ((k j).natAbs : ℝ) ≤ (if j = d then |(n : ℝ)| else 0) + (l0 : ℝ) := by
      intro j
      have hcast : ((k j).natAbs : ℝ) = |(k j : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hcast]
      fin_cases j
      · dsimp only [k]; push_cast
        calc |(if (0 : Fin 3) = d then (n : ℝ) else 0) + ((a.1.1 : ℝ) - (b.1.1 : ℝ))|
            ≤ |if (0 : Fin 3) = d then (n : ℝ) else 0| + |(a.1.1 : ℝ) - (b.1.1 : ℝ)| := abs_add_le _ _
          _ ≤ (if (0 : Fin 3) = d then |(n : ℝ)| else 0) + (l0 : ℝ) := by
            have h1 := hdiff a.1 b.1; split_ifs <;> simp [h1]
      · dsimp only [k]; push_cast
        calc |(if (1 : Fin 3) = d then (n : ℝ) else 0) + ((a.2.1.1 : ℝ) - (b.2.1.1 : ℝ))|
            ≤ |if (1 : Fin 3) = d then (n : ℝ) else 0| + |(a.2.1.1 : ℝ) - (b.2.1.1 : ℝ)| := abs_add_le _ _
          _ ≤ (if (1 : Fin 3) = d then |(n : ℝ)| else 0) + (l0 : ℝ) := by
            have h1 := hdiff a.2.1 b.2.1; split_ifs <;> simp [h1]
      · dsimp only [k]; push_cast
        calc |(if (2 : Fin 3) = d then (n : ℝ) else 0) + ((a.2.2.1 : ℝ) - (b.2.2.1 : ℝ))|
            ≤ |if (2 : Fin 3) = d then (n : ℝ) else 0| + |(a.2.2.1 : ℝ) - (b.2.2.1 : ℝ)| := abs_add_le _ _
          _ ≤ (if (2 : Fin 3) = d then |(n : ℝ)| else 0) + (l0 : ℝ) := by
            have h1 := hdiff a.2.2 b.2.2; split_ifs <;> simp [h1]
    have hk0 := hkj 0; have hk1 := hkj 1; have hk2 := hkj 2
    have hd0 : 0 ≤ dDir (wordAction (Torus l) ((l + 3) ^ 3)) 0 v.ofLp := hAvg_nonneg _ _ _
    have hd1 : 0 ≤ dDir (wordAction (Torus l) ((l + 3) ^ 3)) 1 v.ofLp := hAvg_nonneg _ _ _
    have hd2 : 0 ≤ dDir (wordAction (Torus l) ((l + 3) ^ 3)) 2 v.ofLp := hAvg_nonneg _ _ _
    have hsum_k : (((k 0).natAbs + (k 1).natAbs + (k 2).natAbs : ℕ) : ℝ) ≤ |(n : ℝ)| + 3 * (l0 : ℝ) := by
      push_cast
      fin_cases d <;> simp at hk0 hk1 hk2 ⊢ <;> linarith
    have hlin : ((k 0).natAbs : ℝ) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) 0 v.ofLp +
        ((k 1).natAbs : ℝ) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) 1 v.ofLp +
        ((k 2).natAbs : ℝ) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) 2 v.ofLp ≤
        (|(n : ℝ)| + (l0 : ℝ)) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp +
          (l0 : ℝ) * (e - dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp) := by
      rw [← hE_sum]
      fin_cases d <;> simp at hk0 hk1 hk2 ⊢ <;> nlinarith
    exact le_trans htd (mul_le_mul hsum_k hlin (by positivity) (by positivity))
  simp only [muKernel]
  have h1 : ∑ u : Torus l, (((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
      if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) *
        hAvg (wordAction (Torus l) ((l + 3) ^ 3)) (n • unitVec l d + u) v.ofLp =
      ((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
        hAvg (wordAction (Torus l) ((l + 3) ^ 3))
          (n • unitVec l d + (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b)) v.ofLp := by
    have hpull : ∀ u : Torus l, (((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
        if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) *
          hAvg (wordAction (Torus l) ((l + 3) ^ 3)) (n • unitVec l d + u) v.ofLp =
        ((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
          if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then
            hAvg (wordAction (Torus l) ((l + 3) ^ 3)) (n • unitVec l d + u) v.ofLp else 0 := by
      intro u; rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _; split_ifs <;> ring
    simp_rw [hpull, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_ite_eq Finset.univ (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b)]
    simp
  rw [h1]
  have hle := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hbox_bd a b
  have hl0_pos : (0 : ℝ) < (l0 : ℝ) := by exact_mod_cast hl0
  have hconst : ∑ _a : BoxPt l0 l0 l0, ∑ _b : BoxPt l0 l0 l0,
      ((|(n : ℝ)| + 3 * (l0 : ℝ)) *
        ((|(n : ℝ)| + (l0 : ℝ)) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp +
         (l0 : ℝ) * (e - dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp))) =
      (l0 : ℝ) ^ 6 * ((|(n : ℝ)| + 3 * (l0 : ℝ)) *
        ((|(n : ℝ)| + (l0 : ℝ)) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp +
         (l0 : ℝ) * (e - dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp))) := by
    simp [BoxPt, Fintype.card_prod, Fintype.card_fin]; ring
  rw [hconst] at hle
  calc
    ((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
        hAvg (wordAction (Torus l) ((l + 3) ^ 3))
          (n • unitVec l d + (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b)) v.ofLp
        ≤ ((l0 : ℝ) ^ 6)⁻¹ * ((l0 : ℝ) ^ 6 * ((|(n : ℝ)| + 3 * (l0 : ℝ)) *
          ((|(n : ℝ)| + (l0 : ℝ)) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp +
           (l0 : ℝ) * (e - dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp)))) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (|(n : ℝ)| + 3 * (l0 : ℝ)) *
          ((|(n : ℝ)| + (l0 : ℝ)) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp +
           (l0 : ℝ) * (e - dDir (wordAction (Torus l) ((l + 3) ^ 3)) d v.ofLp)) := by field_simp

private lemma ty7_walk_ub (l l0 M : ℕ) (hl0 : 1 ≤ l0)
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    ∑ d : Fin 3, ∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        walkProb (2 * M) n *
          (∑ u : Torus l, muKernel l l0 u *
            hAvg (wordAction (Torus l) ((l + 3) ^ 3)) (n • unitVec l d + u) v.ofLp) ≤
      ((M : ℝ) + 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) + 9 * (l0 : ℝ) ^ 2) *
        (torusEnergy l v / (((l + 3) ^ 3 : ℕ) : ℝ)) := by
  let N : ℝ := (((l + 3) ^ 3 : ℕ) : ℝ)
  let e : ℝ := torusEnergy l v / N
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hE_sum : dDir (wordAction (Torus l) ((l + 3) ^ 3)) 0 v.ofLp +
      dDir (wordAction (Torus l) ((l + 3) ^ 3)) 1 v.ofLp +
      dDir (wordAction (Torus l) ((l + 3) ^ 3)) 2 v.ofLp = e := by
    dsimp only [e, torusEnergy, dDir, hAvg, N]
    rw [Fintype.sum_prod_type]
    have hswap : ∑ x : Torus l, ∑ d : Fin 3, hForm (wordAction (Torus l) ((l + 3) ^ 3)) x (edgeTip x d) v.ofLp =
        ∑ d : Fin 3, ∑ x : Torus l, hForm (wordAction (Torus l) ((l + 3) ^ 3)) x (x + unitVec l d) v.ofLp := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro x _
      have htip : edgeTip x d = x + unitVec l d := by funext j; simp [edgeTip, unitVec]
      rw [htip]
    rw [hswap, Fin.sum_univ_three]
    ring
  have hsum_bd :
      ∑ d : Fin 3, ∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        walkProb (2 * M) n *
          (∑ u : Torus l, muKernel l l0 u *
            hAvg (wordAction (Torus l) ((l + 3) ^ 3)) (n • unitVec l d + u) v.ofLp) ≤
      ∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        walkProb (2 * M) n * (((n : ℝ) ^ 2 + 6 * (l0 : ℝ) * |(n : ℝ)| + 9 * (l0 : ℝ) ^ 2) * e) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro n _
    have h3 := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (ty7_Hmu_shift_ub l l0 hl0 v d n) (walkProb_nonneg (2 * M) n)
    refine le_trans h3 (le_of_eq ?_)
    rw [← Finset.mul_sum, Fin.sum_univ_three]
    congr 1
    have habs2 : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
    change (|(n : ℝ)| + 3 * (l0 : ℝ)) *
        ((|(n : ℝ)| + (l0 : ℝ)) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) 0 v.ofLp +
         (l0 : ℝ) * (e - dDir (wordAction (Torus l) ((l + 3) ^ 3)) 0 v.ofLp)) +
      (|(n : ℝ)| + 3 * (l0 : ℝ)) *
        ((|(n : ℝ)| + (l0 : ℝ)) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) 1 v.ofLp +
         (l0 : ℝ) * (e - dDir (wordAction (Torus l) ((l + 3) ^ 3)) 1 v.ofLp)) +
      (|(n : ℝ)| + 3 * (l0 : ℝ)) *
        ((|(n : ℝ)| + (l0 : ℝ)) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) 2 v.ofLp +
         (l0 : ℝ) * (e - dDir (wordAction (Torus l) ((l + 3) ^ 3)) 2 v.ofLp)) = _
    linear_combination (|(n : ℝ)| ^ 2 + 3 * (l0 : ℝ) * |(n : ℝ)|) * hE_sum + e * habs2
  refine le_trans hsum_bd ?_
  have hexpand : ∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
      walkProb (2 * M) n * (((n : ℝ) ^ 2 + 6 * (l0 : ℝ) * |(n : ℝ)| + 9 * (l0 : ℝ) ^ 2) * e) =
      ((∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ), walkProb (2 * M) n * (n : ℝ) ^ 2) +
       6 * (l0 : ℝ) * (∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ), walkProb (2 * M) n * |(n : ℝ)|) +
       9 * (l0 : ℝ) ^ 2 * (∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ), walkProb (2 * M) n)) * e := by
    have h1 : ∀ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        walkProb (2 * M) n * (((n : ℝ) ^ 2 + 6 * (l0 : ℝ) * |(n : ℝ)| + 9 * (l0 : ℝ) ^ 2) * e) =
        (walkProb (2 * M) n * (n : ℝ) ^ 2 + 6 * (l0 : ℝ) * (walkProb (2 * M) n * |(n : ℝ)|) +
         9 * (l0 : ℝ) ^ 2 * walkProb (2 * M) n) * e := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    congr 1
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand, walkProb_second_moment (2 * M), walkProb_sum_one (2 * M)]
  have hm1 := walkProb_first_moment (2 * M)
  have h2M : ((2 * M : ℕ) : ℝ) / 2 = (M : ℝ) := by push_cast; ring
  rw [h2M] at hm1 ⊢
  have he_nn : 0 ≤ e := div_nonneg (torusEnergy_nonneg l v) hN_pos.le
  have hcoeff : (M : ℝ) +
      6 * (l0 : ℝ) * (∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ), walkProb (2 * M) n * |(n : ℝ)|) +
      9 * (l0 : ℝ) ^ 2 * 1 ≤
      (M : ℝ) + 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) + 9 * (l0 : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) l0]
  exact mul_le_mul_of_nonneg_right hcoeff he_nn

private lemma ty7_pointwise_k_lb (l l0 M : ℕ) {c : Torus l → ℝ} (hc_nn : ∀ k, 0 ≤ c k)
    {k : Torus l} (hk : k ∈ Finset.univ.erase (0 : Torus l)) :
    (1 - Real.exp (- (M : ℝ) * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))))) * (c k * hatMu l l0 k) ≤
      ∑ d : Fin 3, c k * hatMu l l0 k *
        (1 - ((1 + Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3))) / 2) ^ (2 * M)) := by
  let lam : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
  have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
  have hex_d : ∃ d₀ : Fin 3, k d₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hk_ne (funext h0)
  obtain ⟨d₀, hd₀⟩ := hex_d
  have hterm_nn : ∀ d : Fin 3, 0 ≤ c k * hatMu l l0 k *
      (1 - ((1 + Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3))) / 2) ^ (2 * M)) := by
    intro d
    apply mul_nonneg (mul_nonneg (hc_nn k) (hatMu_nonneg l l0 k))
    have hle1 : (1 + Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3))) / 2 ≤ 1 := by
      linarith [Real.cos_le_one (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3))]
    have hge0 : 0 ≤ (1 + Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3))) / 2 := by
      linarith [Real.neg_one_le_cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3))]
    have hpow : ((1 + Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3))) / 2) ^ (2 * M) ≤ 1 :=
      pow_le_one₀ hge0 hle1
    linarith
  have hsingle : c k * hatMu l l0 k *
      (1 - ((1 + Real.cos (2 * Real.pi * ((k d₀).val : ℝ) / ((l : ℝ) + 3))) / 2) ^ (2 * M)) ≤
      ∑ d : Fin 3, c k * hatMu l l0 k *
        (1 - ((1 + Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3))) / 2) ^ (2 * M)) :=
    Finset.single_le_sum (fun d _ => hterm_nn d) (Finset.mem_univ d₀)
  refine le_trans ?_ hsingle
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hc_nn k) (hatMu_nonneg l l0 k))
  have hcos_le := cos_nonzero_freq_le hd₀
  have hbase_le : (1 + Real.cos (2 * Real.pi * ((k d₀).val : ℝ) / ((l : ℝ) + 3))) / 2 ≤
      Real.exp (- lam / 2) := by
    have h1 : (1 + Real.cos (2 * Real.pi * ((k d₀).val : ℝ) / ((l : ℝ) + 3))) / 2 ≤ 1 - lam / 2 := by
      dsimp only [lam]; linarith
    have h2 : - lam / 2 + 1 ≤ Real.exp (- lam / 2) := Real.add_one_le_exp (- lam / 2)
    linarith
  have hbase_nn : 0 ≤ (1 + Real.cos (2 * Real.pi * ((k d₀).val : ℝ) / ((l : ℝ) + 3))) / 2 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * ((k d₀).val : ℝ) / ((l : ℝ) + 3))]
  have hpow_le : ((1 + Real.cos (2 * Real.pi * ((k d₀).val : ℝ) / ((l : ℝ) + 3))) / 2) ^ (2 * M) ≤
      Real.exp (- (M : ℝ) * lam) := by
    calc
      ((1 + Real.cos (2 * Real.pi * ((k d₀).val : ℝ) / ((l : ℝ) + 3))) / 2) ^ (2 * M)
          ≤ (Real.exp (- lam / 2)) ^ (2 * M) := pow_le_pow_left₀ hbase_nn hbase_le (2 * M)
      _ = Real.exp (((2 * M : ℕ) : ℝ) * (- lam / 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (- (M : ℝ) * lam) := by congr 1; push_cast; ring
  linarith

private lemma ty7_diff_eval (l l0 M : ℕ) (hl0 : 1 ≤ l0) (hl0R : l0 ≤ l + 3)
    {c : Torus l → ℝ} {m0 d0 : ℝ} (hd0_nn : 0 ≤ d0)
    {Hmu : Torus l → ℝ}
    (hHmu_eq : ∀ z : Torus l,
      Hmu z = m0 - (∑ k : Torus l, c k * hatMu l l0 k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3))) +
        d0 * muKernel l l0 (-z)) (d : Fin 3) :
    (∑ k ∈ Finset.univ.erase (0 : Torus l),
        c k * hatMu l l0 k * (1 - ((1 + Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3))) / 2) ^ (2 * M))) -
      d0 * ((l0 : ℝ) ^ 3)⁻¹ ≤
    ∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
      walkProb (2 * M) n * (Hmu (n • unitVec l d) - Hmu 0) := by
  have hterm : ∀ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
      (∑ k ∈ Finset.univ.erase (0 : Torus l),
        c k * hatMu l l0 k * (1 - Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (n : ℝ)))) -
      d0 * ((l0 : ℝ) ^ 3)⁻¹ ≤ Hmu (n • unitVec l d) - Hmu 0 := by
    intro n _
    rw [hHmu_eq (n • unitVec l d), hHmu_eq 0]
    simp_rw [torus_cos_zsmul]
    have hcos0 : ∀ k : Torus l, Real.cos (2 * Real.pi * torusDot k 0 / ((l : ℝ) + 3)) = 1 :=
      fun k => by simp [torusDot]
    simp_rw [hcos0, mul_one]
    have hsub_sum :
        (∑ k : Torus l, c k * hatMu l l0 k) -
        (∑ k : Torus l, c k * hatMu l l0 k * Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (n : ℝ))) =
        ∑ k ∈ Finset.univ.erase (0 : Torus l),
          c k * hatMu l l0 k * (1 - Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (n : ℝ))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Torus l))]
      have h0term : c 0 * hatMu l l0 0 - c 0 * hatMu l l0 0 *
          Real.cos (2 * Real.pi * (((0 : Torus l) d).val : ℝ) / ((l : ℝ) + 3) * (n : ℝ)) = 0 := by
        have hv0 : ((0 : Torus l) d).val = 0 := ZMod.val_zero
        rw [hv0]; simp
      rw [h0term, zero_add]
      apply Finset.sum_congr rfl; intro k _; ring
    have hmu_nn : 0 ≤ d0 * muKernel l l0 (-(n • unitVec l d)) :=
      mul_nonneg hd0_nn (muKernel_nonneg l l0 _)
    have hmu_0 : d0 * muKernel l l0 (-0) ≤ d0 * ((l0 : ℝ) ^ 3)⁻¹ := by
      rw [neg_zero, muKernel_zero hl0 hl0R]
    linarith
  have hsum := Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hterm n hn) (walkProb_nonneg (2 * M) n)
  refine le_trans ?_ hsum
  have heval : ∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ), walkProb (2 * M) n *
      ((∑ k ∈ Finset.univ.erase (0 : Torus l),
        c k * hatMu l l0 k * (1 - Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (n : ℝ)))) -
      d0 * ((l0 : ℝ) ^ 3)⁻¹) =
      (∑ k ∈ Finset.univ.erase (0 : Torus l),
        c k * hatMu l l0 k * (1 - ((1 + Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3))) / 2) ^ (2 * M))) -
      d0 * ((l0 : ℝ) ^ 3)⁻¹ := by
    rw [Finset.sum_congr rfl (fun n _ => mul_sub _ _ _), Finset.sum_sub_distrib, ← Finset.sum_mul,
      walkProb_sum_one (2 * M), one_mul]
    congr 1
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    have h1 : ∀ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        walkProb (2 * M) n * (c k * hatMu l l0 k *
          (1 - Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (n : ℝ)))) =
        (c k * hatMu l l0 k) * (walkProb (2 * M) n -
          walkProb (2 * M) n * Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (n : ℝ))) :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib,
      walkProb_sum_one (2 * M), walkProb_cos _ (2 * M)]
  exact le_of_eq heval.symm

private lemma ty7_Hmu_eq (l l0 : ℕ) (hl0 : 1 ≤ l0)
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3)))
    {c : Torus l → ℝ} {m0 d0 : ℝ}
    (hty6 : ∀ z : Torus l,
      hAvg (wordAction (Torus l) ((l + 3) ^ 3)) z v.ofLp =
        m0 - (∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3))) +
        if z = 0 then d0 else 0) (z : Torus l) :
    ∑ u : Torus l, muKernel l l0 u * hAvg (wordAction (Torus l) ((l + 3) ^ 3)) (z + u) v.ofLp =
      m0 - (∑ k : Torus l, c k * hatMu l l0 k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3))) +
      d0 * muKernel l l0 (-z) := by
  have hpt : ∀ u : Torus l,
      muKernel l l0 u * hAvg (wordAction (Torus l) ((l + 3) ^ 3)) (z + u) v.ofLp =
      muKernel l l0 u * m0 -
      muKernel l l0 u * (∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k (z + u) / ((l : ℝ) + 3))) +
      muKernel l l0 u * (if z + u = 0 then d0 else 0) := by
    intro u; rw [hty6 (z + u)]; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    muKernel_sum_one hl0, one_mul]
  congr 1
  · congr 1
    have hconv : ∑ u : Torus l, muKernel l l0 u *
        (∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k (z + u) / ((l : ℝ) + 3))) =
        ∑ k : Torus l, c k * hatMu l l0 k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      have h1 : ∀ u : Torus l, muKernel l l0 u * (c k * Real.cos (2 * Real.pi * torusDot k (z + u) / ((l : ℝ) + 3))) =
          c k * (muKernel l l0 u * Real.cos (2 * Real.pi * torusDot k (z + u) / ((l : ℝ) + 3))) := fun _ => by ring
      simp_rw [h1, ← Finset.mul_sum, muKernel_conv_cos]; ring
    rw [hconv]
  · rw [Finset.sum_eq_single (-z)]
    · simp [mul_comm]
    · intro u _ hne
      have hne0 : z + u ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_right h)
      simp [hne0]
    · intro h; exact absurd (Finset.mem_univ (-z)) h

private lemma ty7_m0_sub_c0 (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3)))
    {c : Torus l → ℝ} {m0 d0 : ℝ}
    (hty6 : ∀ z : Torus l,
      hAvg (wordAction (Torus l) ((l + 3) ^ 3)) z v.ofLp =
        m0 - (∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3))) +
        if z = 0 then d0 else 0) :
    let N : ℝ := (((l + 3) ^ 3 : ℕ) : ℝ)
    m0 - c 0 = inner ℝ v (KFullOp l v) / (N ^ 2) - d0 / N := by
  intro N
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have ha_raw_eq : inner ℝ v (KFullOp l v) / (N ^ 2) =
      N⁻¹ * ∑ z : Torus l, hAvg (wordAction (Torus l) ((l + 3) ^ 3)) z v.ofLp := by
    rw [inner_KFullOp_eq_sum_hForm]
    have hsum_z : ∑ z : Torus l, ∑ x : Torus l, hForm (wordAction (Torus l) ((l + 3) ^ 3)) x (x + z) v.ofLp =
        ∑ x : Torus l, ∑ y : Torus l, hForm (wordAction (Torus l) ((l + 3) ^ 3)) x y v.ofLp := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
    unfold hAvg
    rw [← Finset.mul_sum, hsum_z]
    dsimp only [N]
    field_simp
  have hsum_ty6 : ∑ z : Torus l, hAvg (wordAction (Torus l) ((l + 3) ^ 3)) z v.ofLp =
      N * m0 - N * c 0 + d0 := by
    simp_rw [hty6]
    have h1 : ∑ z : Torus l, (m0 - (∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3))) +
        if z = 0 then d0 else 0) =
        (∑ _z : Torus l, m0) -
        (∑ k : Torus l, c k * ∑ z : Torus l, Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3))) +
        (∑ z : Torus l, if z = 0 then d0 else 0) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1; congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
    rw [h1]
    have hcardT : ((Finset.univ : Finset (Torus l)).card : ℝ) = N := by simp [Torus, N]
    have hsum_m0 : ∑ _z : Torus l, m0 = N * m0 := by rw [Finset.sum_const, nsmul_eq_mul, hcardT]
    have hsum_c : ∑ k : Torus l, c k * ∑ z : Torus l, Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
        N * c 0 := by
      have hsym : ∀ k z : Torus l, torusDot k z = torusDot z k := fun k z => by
        unfold torusDot; congr 1; ring
      have hterm : ∀ k : Torus l, ∑ z : Torus l, Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
          if k = 0 then N else 0 := fun k => by simp_rw [hsym k]; exact torus_cos_orth l k
      simp_rw [hterm]
      rw [Finset.sum_eq_single (0 : Torus l)]
      · simp [mul_comm]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_d : ∑ z : Torus l, (if z = 0 then d0 else 0) = d0 := by
      rw [Finset.sum_eq_single (0 : Torus l)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_m0, hsum_c, hsum_d]
  rw [ha_raw_eq, hsum_ty6]
  field_simp
  ring

private lemma ty7_walk_lb_abstract (l l0 M : ℕ) (hl0 : 1 ≤ l0) (hl0R : l0 ≤ l + 3)
    {c : Torus l → ℝ} (hc_nn : ∀ k, 0 ≤ c k)
    {e a_raw m0 d0 : ℝ} (hd0_nn : 0 ≤ d0)
    {Hmu : Torus l → ℝ}
    (hHmu_nn : ∀ z : Torus l, 0 ≤ Hmu z)
    (hHmu_eq : ∀ z : Torus l,
      Hmu z = m0 - (∑ k : Torus l, c k * hatMu l l0 k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3))) +
        d0 * muKernel l l0 (-z))
    (hm0_sub_c0 : m0 - c 0 = a_raw - d0 / (((l + 3) ^ 3 : ℕ) : ℝ))
    (hHmu0_le : Hmu 0 ≤ 3 * (l0 : ℝ) ^ 2 * e) :
    (1 - Real.exp (- (M : ℝ) * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))))) *
        (a_raw - 3 * (l0 : ℝ) ^ 2 * e) -
      3 * d0 * ((l0 : ℝ) ^ 3)⁻¹ ≤
    ∑ d : Fin 3, ∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
      walkProb (2 * M) n * Hmu (n • unitVec l d) := by
  set lam : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
  have hfreq_sum : a_raw - Hmu 0 ≤ ∑ k ∈ Finset.univ.erase (0 : Torus l), c k * hatMu l l0 k := by
    have h0 := hHmu_eq 0
    have hcos0 : ∀ k : Torus l, Real.cos (2 * Real.pi * torusDot k 0 / ((l : ℝ) + 3)) = 1 :=
      fun k => by simp [torusDot]
    simp_rw [hcos0, mul_one, neg_zero] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Torus l)), hatMu_zero hl0, mul_one] at h0
    have hmu0_ge : 1 / (((l + 3) ^ 3 : ℕ) : ℝ) ≤ muKernel l l0 0 := by
      rw [muKernel_zero hl0 hl0R, one_div]
      apply inv_anti₀ (by positivity)
      exact_mod_cast (show l0 ^ 3 ≤ (l + 3) ^ 3 from Nat.pow_le_pow_left hl0R 3)
    have hd_term : d0 / (((l + 3) ^ 3 : ℕ) : ℝ) ≤ d0 * muKernel l l0 0 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hmu0_ge hd0_nn
    linarith only [hm0_sub_c0, h0, hd_term]
  have hge_diff : ∑ d : Fin 3, ∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        walkProb (2 * M) n * (Hmu (n • unitVec l d) - Hmu 0) ≤
      ∑ d : Fin 3, ∑ n ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        walkProb (2 * M) n * Hmu (n • unitVec l d) := by
    apply Finset.sum_le_sum; intro d _
    apply Finset.sum_le_sum; intro n _
    exact mul_le_mul_of_nonneg_left (by linarith only [hHmu_nn 0]) (walkProb_nonneg _ _)
  refine le_trans ?_ hge_diff
  have hsum3 := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) =>
    ty7_diff_eval l l0 M hl0 hl0R hd0_nn hHmu_eq d
  refine le_trans ?_ hsum3
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm]
  have hsum_k : (1 - Real.exp (- (M : ℝ) * lam)) *
      ∑ k ∈ Finset.univ.erase (0 : Torus l), c k * hatMu l l0 k ≤
      ∑ k ∈ Finset.univ.erase (0 : Torus l), ∑ d : Fin 3, c k * hatMu l l0 k *
        (1 - ((1 + Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3))) / 2) ^ (2 * M)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => ty7_pointwise_k_lb l l0 M hc_nn hk
  have hlam_nn : 0 ≤ lam := by linarith only [Real.cos_le_one (2 * Real.pi / ((l : ℝ) + 3))]
  have hexp_le : Real.exp (- (M : ℝ) * lam) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hsub_le : a_raw - 3 * (l0 : ℝ) ^ 2 * e ≤
      ∑ k ∈ Finset.univ.erase (0 : Torus l), c k * hatMu l l0 k := by
    linarith only [hfreq_sum, hHmu0_le]
  have h1 := mul_le_mul_of_nonneg_left hsub_le (show 0 ≤ 1 - Real.exp (- (M : ℝ) * lam) by linarith only [hexp_le])
  have h3d : (((3 : ℕ) : ℝ) * (d0 * ((l0 : ℝ) ^ 3)⁻¹)) = 3 * d0 * ((l0 : ℝ) ^ 3)⁻¹ := by
    push_cast; ring
  rw [h3d]
  exact sub_le_sub_right (le_trans h1 hsum_k) _

theorem topVec_ty7 (l l0 M : ℕ) (hl0 : 1 ≤ l0) (hl0R : l0 ≤ l + 3)
    {v : ESpace (Word (Torus l) ((l + 3) ^ 3))} {nu : Fin ((l + 3) ^ 3) → ℕ}
    (hv_W : v ∈ WeightSpace (Torus l) ((l + 3) ^ 3) nu) :
    let N : ℝ := (((l + 3) ^ 3 : ℕ) : ℝ)
    let lam : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    let e : ℝ := torusEnergy l v / N
    let a_raw : ℝ := inner ℝ v (KFullOp l v) / (N ^ 2)
    (1 - Real.exp (- (M : ℝ) * lam)) * (a_raw - 3 * (l0 : ℝ) ^ 2 * e) -
      3 * (d_weight nu / N) * ‖v‖ ^ 2 * ((l0 : ℝ) ^ 3)⁻¹ ≤
      ((M : ℝ) + 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) + 9 * (l0 : ℝ) ^ 2) * e := by
  intro N lam e a_raw
  have hN_pos : 0 < N := by dsimp [N]; positivity
  obtain ⟨c, hc_nn, hty6⟩ := ty6_fourier_decomp l hv_W
  have hd0_nn : 0 ≤ (d_weight nu / N) * ‖v‖ ^ 2 := by
    dsimp [d_weight]
    exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN_pos.le) (sq_nonneg _)
  have hHmu_nn : ∀ z : Torus l,
      0 ≤ ∑ u : Torus l, muKernel l l0 u * hAvg (wordAction (Torus l) ((l + 3) ^ 3)) (z + u) v.ofLp :=
    fun z => Finset.sum_nonneg fun u _ => mul_nonneg (muKernel_nonneg l l0 u) (hAvg_nonneg _ _ _)
  have hHmu_eq := fun z => ty7_Hmu_eq l l0 hl0 v hty6 z
  have hm0_sub_c0 := ty7_m0_sub_c0 l v hty6
  have hHmu0_le :
      (∑ u : Torus l, muKernel l l0 u * hAvg (wordAction (Torus l) ((l + 3) ^ 3)) (0 + u) v.ofLp) ≤
        3 * (l0 : ℝ) ^ 2 * e := by
    have h := ty7_Hmu_shift_ub l l0 hl0 v 0 0
    simp only [zero_zsmul, Int.cast_zero, abs_zero, zero_add] at h ⊢
    have hsimp : (3 * (l0 : ℝ)) * ((l0 : ℝ) * dDir (wordAction (Torus l) ((l + 3) ^ 3)) 0 v.ofLp +
        (l0 : ℝ) * (e - dDir (wordAction (Torus l) ((l + 3) ^ 3)) 0 v.ofLp)) = 3 * (l0 : ℝ) ^ 2 * e := by ring
    exact le_trans h (le_of_eq hsimp)
  have hlb := ty7_walk_lb_abstract l l0 M hl0 hl0R hc_nn hd0_nn hHmu_nn hHmu_eq hm0_sub_c0 hHmu0_le
  have hub := ty7_walk_ub l l0 M hl0 v
  have hrew : 3 * (d_weight nu / N) * ‖v‖ ^ 2 * ((l0 : ℝ) ^ 3)⁻¹ =
      3 * ((d_weight nu / N) * ‖v‖ ^ 2) * ((l0 : ℝ) ^ 3)⁻¹ := by ring
  rw [hrew]
  exact le_trans hlb hub

end SmoothingAndWalk

end FerroPermCmp
