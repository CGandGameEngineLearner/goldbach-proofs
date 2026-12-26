import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- OAI.NumberTheory.EgyptianFractions.SeparatedIntervalCount
section FileSeparatedIntervalCount
section
namespace OAI
noncomputable section
open scoped BigOperators
open Classical
namespace Problem337

theorem separated_interval_card (s : Finset ℤ) (f : ℤ → ℝ)
    (lam u v : ℝ) (hlam : 0 < lam) (huv : u ≤ v)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → lam * ((j : ℝ) - i) ≤ f j - f i)
    (hrange : ∀ i ∈ s, u ≤ f i ∧ f i ≤ v) :
    (s.card : ℝ) ≤ (v - u) / lam + 1 := by
  classical
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha : a ∈ s := s.min'_mem hs
    have hb : b ∈ s := s.max'_mem hs
    have hab : a ≤ b := s.min'_le b hb
    have hsub : s ⊆ Finset.Icc a b := by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨s.min'_le i hi, s.le_max' i hi⟩
    have hcard : (s.card : ℝ) ≤ (b : ℝ) - a + 1 := by
      calc
        (s.card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        _ = (b : ℝ) - a + 1 := by
          have h := Int.card_Icc_of_le a b (by omega)
          exact_mod_cast (show ((Finset.Icc a b).card : ℤ) = b - a + 1 by omega)
    have hg := hsep a ha b hb hab
    have ha' := (hrange a ha).1
    have hb' := (hrange b hb).2
    have hdiff : (b : ℝ) - a ≤ (v - u) / lam := by
      apply (le_div_iff₀ hlam).mpr
      nlinarith
    linarith
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

theorem separated_near_integer_card (s : Finset ℤ) (f : ℤ → ℝ)
    (lam β L U : ℝ) (hlam : 0 < lam) (hβ : 0 ≤ β) (hLU : L ≤ U)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → lam * ((j : ℝ) - i) ≤ f j - f i)
    (hrange : ∀ i ∈ s, L ≤ f i ∧ f i ≤ U) :
    ((s.filter fun i => ∃ q : ℤ, |f i - q| ≤ β).card : ℝ) ≤
      (U - L + 2 * β + 1) * (2 * β / lam + 1) := by
  classical
  let centers : Finset ℤ := Finset.Icc ⌈L - β⌉ ⌊U + β⌋
  let fiber (q : ℤ) : Finset ℤ := s.filter fun i => |f i - q| ≤ β
  have hcover : (s.filter fun i => ∃ q : ℤ, |f i - q| ≤ β) ⊆ centers.biUnion fiber := by
    intro i hi
    obtain ⟨his, q, hq⟩ := Finset.mem_filter.mp hi
    have hq' := abs_le.mp hq
    have hi' := hrange i his
    apply Finset.mem_biUnion.mpr
    refine ⟨q, ?_, Finset.mem_filter.mpr ⟨his, hq⟩⟩
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      linarith
    · apply Int.le_floor.mpr
      linarith
  have hfiber (q : ℤ) : ((fiber q).card : ℝ) ≤ 2 * β / lam + 1 := by
    have h := separated_interval_card (fiber q) f lam ((q : ℝ) - β) ((q : ℝ) + β)
      hlam (by linarith)
      (fun i hi j hj hij => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
      (fun i hi => by
        have h := abs_le.mp (Finset.mem_filter.mp hi).2
        constructor <;> linarith)
    convert h using 1; ring
  have hcenters : (centers.card : ℝ) ≤ U - L + 2 * β + 1 := by
    have h := separated_interval_card centers (fun q => (q : ℝ)) 1 (L - β) (U + β)
      (by norm_num) (by linarith) (fun i _ j _ _ => by ring_nf; exact le_rfl)
      (fun q hq => by
        have hq' := Finset.mem_Icc.mp hq
        exact ⟨Int.ceil_le.mp hq'.1, Int.le_floor.mp hq'.2⟩)
    convert h using 1; ring
  calc
    ((s.filter fun i => ∃ q : ℤ, |f i - q| ≤ β).card : ℝ) ≤
        ((centers.biUnion fiber).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ q ∈ centers, ((fiber q).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := centers) (t := fiber))
    _ ≤ ∑ _q ∈ centers, (2 * β / lam + 1) :=
      Finset.sum_le_sum (fun q _ => hfiber q)
    _ = (centers.card : ℝ) * (2 * β / lam + 1) := by
      simp
      ring
    _ ≤ (U - L + 2 * β + 1) * (2 * β / lam + 1) :=
      mul_le_mul_of_nonneg_right hcenters (by positivity)

theorem separated_near_integer_card_nat (s : Finset ℕ) (f : ℕ → ℝ)
    (lam β L U : ℝ) (hlam : 0 < lam) (hβ : 0 ≤ β) (hLU : L ≤ U)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → lam * ((j : ℝ) - i) ≤ f j - f i)
    (hrange : ∀ i ∈ s, L ≤ f i ∧ f i ≤ U) :
    ((s.filter fun i : ℕ => ∃ q : ℤ, |f i - q| ≤ β).card : ℝ) ≤
      (U - L + 2 * β + 1) * (2 * β / lam + 1) := by
  let t : Finset ℤ := s.image (fun i : ℕ => (i : ℤ))
  have h := separated_near_integer_card t (fun z => f z.toNat) lam β L U hlam hβ hLU
    (by
      intro i hi j hj hij
      obtain ⟨ii, hii, rfl⟩ := Finset.mem_image.mp (show i ∈ s.image (fun i : ℕ => (i : ℤ)) from hi)
      obtain ⟨jj, hjj, rfl⟩ := Finset.mem_image.mp (show j ∈ s.image (fun i : ℕ => (i : ℤ)) from hj)
      simpa using hsep ii hii jj hjj (by exact_mod_cast hij))
    (by
      intro i hi
      obtain ⟨ii, hii, rfl⟩ := Finset.mem_image.mp (show i ∈ s.image (fun i : ℕ => (i : ℤ)) from hi)
      simpa using hrange ii hii)
  simpa only [t, Finset.filter_image, Int.toNat_natCast,
    Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ))] using h

theorem slope_bounds_of_adjacent (f : ℕ → ℝ) (N : ℕ) (lam B : ℝ)
    (hstep : ∀ j < N, lam ≤ f (j + 1) - f j ∧ f (j + 1) - f j ≤ B) :
    ∀ j ≤ N, ∀ i ≤ j,
      lam * ((j : ℝ) - i) ≤ f j - f i ∧
      f j - f i ≤ B * ((j : ℝ) - i) := by
  intro j
  induction j with
  | zero =>
    intro hj i hi
    have : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    intro hj i hi
    by_cases hij : i = j + 1
    · subst i
      simp
    · have hi' : i ≤ j := by omega
      obtain ⟨hl, hu⟩ := ih (by omega) i hi'
      obtain ⟨hsl, hsu⟩ := hstep j (by omega)
      push_cast
      constructor <;> nlinarith

theorem adjacent_near_integer_card (f : ℕ → ℝ) (N : ℕ) (lam B β : ℝ)
    (hlam : 0 < lam) (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (hstep : ∀ j < N, lam ≤ f (j + 1) - f j ∧ f (j + 1) - f j ≤ B) :
    (((Finset.range N).filter fun i => ∃ q : ℤ, |f i - q| ≤ β).card : ℝ) ≤
      (B * N + 2 * β + 1) * (2 * β / lam + 1) := by
  have hslope := slope_bounds_of_adjacent f N lam B hstep
  have h := separated_near_integer_card_nat (Finset.range N) f lam β (f 0) (f 0 + B * N)
    hlam hβ (by
      have hBN : 0 ≤ B * (N : ℝ) := by positivity
      linarith)
    (fun i hi j hj hij => (hslope j (by simpa using (Finset.mem_range.mp hj).le) i hij).1)
    (by
      intro i hi
      have hi' : i ≤ N := (Finset.mem_range.mp hi).le
      obtain ⟨hl, hu⟩ := hslope i hi' 0 (Nat.zero_le i)
      have hmul : B * (i : ℝ) ≤ B * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hi') hB
      have hnonneg : 0 ≤ lam * (i : ℝ) := by positivity
      norm_num at hl hu
      constructor <;> linarith)
  convert h using 1; ring

theorem derivative_near_integer_card (s : Finset ℤ) (g : ℝ → ℝ)
    (a b lam B β : ℝ) (hab : a ≤ b) (hlam : 0 < lam) (hβ : 0 ≤ β)
    (hg : ContinuousOn g (Set.Icc a b))
    (hg' : DifferentiableOn ℝ g (interior (Set.Icc a b)))
    (hderiv : ∀ x ∈ interior (Set.Icc a b), lam ≤ deriv g x ∧ deriv g x ≤ B)
    (hs : ∀ i ∈ s, (i : ℝ) ∈ Set.Icc a b) :
    ((s.filter fun i : ℤ => ∃ q : ℤ, |g (i : ℝ) - q| ≤ β).card : ℝ) ≤
      (B * (b - a) + 2 * β + 1) * (2 * β / lam + 1) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hlow (x : ℝ) (hx : x ∈ Set.Icc a b) (y : ℝ) (hy : y ∈ Set.Icc a b)
      (hxy : x ≤ y) : lam * (y - x) ≤ g y - g x :=
    (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hg hg'
      (fun x hx => (hderiv x hx).1) x hx y hy hxy
  have hmono : MonotoneOn g (Set.Icc a b) := by
    intro x hx y hy hxy
    have h := hlow x hx y hy hxy
    have hp : 0 ≤ lam * (y - x) := mul_nonneg hlam.le (sub_nonneg.mpr hxy)
    linarith
  have hu := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hg hg'
    (fun x hx => (hderiv x hx).2) a ha b hb hab
  have h := separated_near_integer_card s (fun i => g i) lam β (g a) (g b)
    hlam hβ (hmono ha hb hab)
    (fun i hi j hj hij => hlow i (hs i hi) j (hs j hj) (by exact_mod_cast hij))
    (fun i hi => ⟨hmono ha (hs i hi) (hs i hi).1, hmono (hs i hi) hb (hs i hi).2⟩)
  calc
    _ ≤ (g b - g a + 2 * β + 1) * (2 * β / lam + 1) := h
    _ ≤ (B * (b - a) + 2 * β + 1) * (2 * β / lam + 1) := by
      apply mul_le_mul_of_nonneg_right
      · linarith
      · positivity

theorem near_integer_sqrt_budget (A T lam : ℝ) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    (A * lam * T + 2 * Real.sqrt lam + 1) * (2 * Real.sqrt lam / lam + 1) ≤
      3 * A * T * Real.sqrt lam + 2 / Real.sqrt lam + 7 := by
  have hx : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hx1 : Real.sqrt lam ≤ 1 := by simpa using Real.sqrt_le_sqrt hlam1
  have hsq := Real.sq_sqrt hlam.le
  have hlamx : lam ≤ Real.sqrt lam := by nlinarith
  have hal : A * T * lam ≤ A * T * Real.sqrt lam :=
    mul_le_mul_of_nonneg_left hlamx (mul_nonneg hA hT)
  have heq : (A * lam * T + 2 * Real.sqrt lam + 1) * (2 * Real.sqrt lam / lam + 1) =
      2 * A * T * Real.sqrt lam + A * T * lam + 5 + 2 * Real.sqrt lam + 2 / Real.sqrt lam := by
    field_simp
    nlinarith [hsq]
  rw [heq]
  linarith

end Problem337

end

end OAI
end
end FileSeparatedIntervalCount

-- OAI.NumberTheory.EgyptianFractions.SecondDifference
section FileSecondDifference
section
namespace OAI
open Set

namespace Problem337

theorem second_difference_eq_deriv (f f' f'' : ℝ → ℝ) (x h : ℝ) (hh : 0 < h)
    (hf : ∀ y ∈ Icc x (x + 2 * h), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc x (x + 2 * h), HasDerivAt f' (f'' y) y) :
    ∃ c ∈ Ioo x (x + 2 * h),
      f (x + 2 * h) - 2 * f (x + h) + f x = h ^ 2 * f'' c := by
  let g : ℝ → ℝ := fun y => f (y + h) - f y
  let g' : ℝ → ℝ := fun y => f' (y + h) - f' y
  have hg : ∀ y ∈ Icc x (x + h), HasDerivAt g (g' y) y := by
    intro y hy
    have hy1 : y ∈ Icc x (x + 2 * h) := ⟨hy.1, by linarith [hy.2]⟩
    have hy2 : y + h ∈ Icc x (x + 2 * h) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have htrans := (hf (y + h) hy2).comp_add_const y h
    exact htrans.fun_sub (hf y hy1)
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : x < x + h)
    (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
    (fun y hy => hg y ⟨hy.1.le, hy.2.le⟩)
  have hinterval : Icc c (c + h) ⊆ Icc x (x + 2 * h) := by
    intro y hy
    constructor <;> linarith [hc.1, hc.2, hy.1, hy.2]
  obtain ⟨d, hd, hdeq⟩ := exists_hasDerivAt_eq_slope f' f'' (by linarith : c < c + h)
    (fun y hy => (hf' y (hinterval hy)).continuousAt.continuousWithinAt)
    (fun y hy => hf' y (hinterval ⟨hy.1.le, hy.2.le⟩))
  refine ⟨d, ⟨by linarith [hc.1, hd.1], by linarith [hc.2, hd.2]⟩, ?_⟩
  have heq' : g (x + h) - g x = h * g' c := by
    have : x + h - x = h := by ring
    rw [this] at heq
    exact (eq_div_iff (ne_of_gt hh)).mp heq |> (fun H => by nlinarith [H])
  have hdeq' : f' (c + h) - f' c = h * f'' d := by
    have : c + h - c = h := by ring
    rw [this] at hdeq
    have := (eq_div_iff (ne_of_gt hh)).mp hdeq
    nlinarith
  dsimp [g, g'] at heq'
  have hx : x + h + h = x + 2 * h := by ring
  rw [hx, hdeq'] at heq'
  nlinarith

theorem second_difference_bounds (f f' f'' : ℝ → ℝ) (x h L U : ℝ) (hh : 0 < h)
    (hf : ∀ y ∈ Icc x (x + 2 * h), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc x (x + 2 * h), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc x (x + 2 * h), L ≤ f'' y ∧ f'' y ≤ U) :
    h ^ 2 * L ≤ f (x + 2 * h) - 2 * f (x + h) + f x ∧
      f (x + 2 * h) - 2 * f (x + h) + f x ≤ h ^ 2 * U := by
  obtain ⟨c, hc, heq⟩ := second_difference_eq_deriv f f' f'' x h hh hf hf'
  rw [heq]
  have hb := hbound c ⟨hc.1.le, hc.2.le⟩
  exact ⟨mul_le_mul_of_nonneg_left hb.1 (sq_nonneg h),
    mul_le_mul_of_nonneg_left hb.2 (sq_nonneg h)⟩

theorem discrete_increment_bounds (d : ℕ → ℝ) (a b : ℕ) (L U : ℝ)
    (hab : a ≤ b)
    (hstep : ∀ j ∈ Finset.Ico a b, L ≤ d (j + 1) - d j ∧ d (j + 1) - d j ≤ U) :
    L * ((b : ℝ) - a) ≤ d b - d a ∧ d b - d a ≤ U * ((b : ℝ) - a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hprev : ∀ j ∈ Finset.Ico a b, L ≤ d (j + 1) - d j ∧ d (j + 1) - d j ≤ U := by
      intro j hj
      exact hstep j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
        (Finset.mem_Ico.mp hj).2.trans (Nat.lt_succ_self b)⟩)
    have hlast := hstep b (Finset.mem_Ico.mpr ⟨hab, by omega⟩)
    have hprior := ih hprev
    push_cast
    constructor <;> nlinarith [hprior.1, hprior.2, hlast.1, hlast.2]

theorem sampled_increment_bounds (f f' f'' : ℝ → ℝ) (a b : ℕ) (L U : ℝ)
    (hab : a ≤ b)
    (hf : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), L ≤ f'' y ∧ f'' y ≤ U) :
    L * ((b : ℝ) - a) ≤
        (f ((b : ℝ) + 1) - f b) - (f ((a : ℝ) + 1) - f a) ∧
      (f ((b : ℝ) + 1) - f b) - (f ((a : ℝ) + 1) - f a) ≤ U * ((b : ℝ) - a) := by
  apply discrete_increment_bounds (fun n => f ((n : ℝ) + 1) - f n) a b L U hab
  intro n hn
  have hna : (a : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hnb : (n : ℝ) + 1 ≤ b := by exact_mod_cast (Finset.mem_Ico.mp hn).2
  have hsub : Icc (n : ℝ) ((n : ℝ) + 2 * 1) ⊆ Icc (a : ℝ) ((b : ℝ) + 1) := by
    intro y hy
    constructor <;> linarith [hy.1, hy.2]
  have hh := second_difference_bounds f f' f'' (n : ℝ) 1 L U (by norm_num)
    (fun y hy => hf y (hsub hy)) (fun y hy => hf' y (hsub hy))
    (fun y hy => hbound y (hsub hy))
  norm_num only [one_pow, one_mul, mul_one] at hh
  push_cast
  have heq : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  rw [heq]
  constructor <;> linarith [hh.1, hh.2]

theorem second_derivative_signed_bounds (f' f'' : ℝ → ℝ) (s : Set ℝ)
    (hs : Convex ℝ s) (L U : ℝ) (hL : 0 < L)
    (hf' : ∀ x ∈ s, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ s, L ≤ |f'' x| ∧ |f'' x| ≤ U) :
    (∀ x ∈ s, L ≤ f'' x ∧ f'' x ≤ U) ∨
      (∀ x ∈ s, -U ≤ f'' x ∧ f'' x ≤ -L) := by
  have hn : ∀ x ∈ s, f'' x ≠ 0 := by
    intro x hx heq
    have := (hbound x hx).1
    rw [heq, abs_zero] at this
    linarith
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hs
      (fun x hx => (hf' x hx).hasDerivWithinAt) hn with hneg | hpos
  · right
    intro x hx
    have hb := hbound x hx
    rw [abs_of_neg (hneg x hx)] at hb
    constructor <;> linarith [hb.1, hb.2]
  · left
    intro x hx
    simpa only [abs_of_pos (hpos x hx)] using hbound x hx

theorem sampled_increment_abs_bounds (f f' f'' : ℝ → ℝ) (a b : ℕ) (L U : ℝ)
    (hab : a ≤ b) (hL : 0 < L)
    (hf : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), L ≤ |f'' y| ∧ |f'' y| ≤ U) :
    L * ((b : ℝ) - a) ≤
        |(f ((b : ℝ) + 1) - f b) - (f ((a : ℝ) + 1) - f a)| ∧
      |(f ((b : ℝ) + 1) - f b) - (f ((a : ℝ) + 1) - f a)| ≤
        U * ((b : ℝ) - a) := by
  have hba : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast hab)
  rcases second_derivative_signed_bounds f' f'' _ (convex_Icc _ _) L U hL hf' hbound
      with hpos | hneg
  · have hb := sampled_increment_bounds f f' f'' a b L U hab hf hf' hpos
    rw [abs_of_nonneg (mul_nonneg hL.le hba |>.trans hb.1)]
    exact hb
  · have hb := sampled_increment_bounds f f' f'' a b (-U) (-L) hab hf hf' hneg
    have hn : (f ((b : ℝ) + 1) - f b) - (f ((a : ℝ) + 1) - f a) ≤ 0 := by
      exact hb.2.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) hba)
    rw [abs_of_nonpos hn]
    constructor <;> nlinarith [hb.1, hb.2]

theorem sampled_increment_strictMono_or_strictAnti (f f' f'' : ℝ → ℝ)
    (a b : ℕ) (L U : ℝ) (hL : 0 < L)
    (hf : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), L ≤ |f'' y| ∧ |f'' y| ≤ U) :
    StrictMonoOn (fun n : ℕ => f ((n : ℝ) + 1) - f n) (Icc a b) ∨
      StrictAntiOn (fun n : ℕ => f ((n : ℝ) + 1) - f n) (Icc a b) := by
  have hsub : ∀ i ∈ Icc a b, ∀ j ∈ Icc a b,
      Icc (i : ℝ) ((j : ℝ) + 1) ⊆ Icc (a : ℝ) ((b : ℝ) + 1) := by
    intro i hi j hj y hy
    have hai : (a : ℝ) ≤ i := by exact_mod_cast hi.1
    have hjb : (j : ℝ) ≤ b := by exact_mod_cast hj.2
    exact ⟨hai.trans hy.1, by linarith [hy.2]⟩
  rcases second_derivative_signed_bounds f' f'' _ (convex_Icc _ _) L U hL hf' hbound
      with hpos | hneg
  · left
    intro i hi j hj hij
    have hb := sampled_increment_bounds f f' f'' i j L U hij.le
      (fun y hy => hf y (hsub i hi j hj hy))
      (fun y hy => hf' y (hsub i hi j hj hy))
      (fun y hy => hpos y (hsub i hi j hj hy))
    have hr : 0 < (j : ℝ) - i := sub_pos.mpr (by exact_mod_cast hij)
    have := mul_pos hL hr
    linarith [hb.1]
  · right
    intro i hi j hj hij
    have hb := sampled_increment_bounds f f' f'' i j (-U) (-L) hij.le
      (fun y hy => hf y (hsub i hi j hj hy))
      (fun y hy => hf' y (hsub i hi j hj hy))
      (fun y hy => hneg y (hsub i hi j hj hy))
    have hr : 0 < (j : ℝ) - i := sub_pos.mpr (by exact_mod_cast hij)
    have := mul_pos hL hr
    nlinarith [hb.2]

end Problem337

end OAI
end
end FileSecondDifference
