import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.NNReal.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Quot
import Mathlib.Order.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

namespace OAI.LinearAlgebra.MatrixExponent.Prices

structure Padding {S T : Type*} [CommSemiring S] [CommSemiring T]
    [PartialOrder S] [PartialOrder T] (pad : S → T) : Prop where
  zero : pad 0 = 0
  one : pad 1 = 1
  le_iff (s t) : pad s ≤ pad t ↔ s ≤ t
  mul (s t) : pad (s * t) = pad s * pad t
  pad_add_le (s t) : pad (s + t) ≤ pad s + pad t
  split {s x y} : pad s ≤ x + y → ∃ a b, pad a ≤ x ∧ pad b ≤ y ∧ s ≤ a + b
  factor {s a x} : pad s ≤ pad a * x → ∃ b, pad b ≤ x ∧ s ≤ a * b

end OAI.LinearAlgebra.MatrixExponent.Prices
end

section

noncomputable section

namespace OAI.LinearAlgebra.TensorSpectrum.MultiplicativeGrowth

open Set

def weightedSum (a : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k / s ^ k

theorem weightedSum_zero (a : ℕ → ℝ) (s : ℝ) :
    weightedSum a s 0 = a 0 := by
  simp [weightedSum]

theorem weightedSum_succ (a : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    weightedSum a s (n + 1) = weightedSum a s n + a (n + 1) / s ^ (n + 1) := by
  simp only [weightedSum, Finset.sum_range_succ]

theorem weightedSum_mono (a : ℕ → ℝ) (s : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hs : 0 < s) : Monotone (weightedSum a s) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [weightedSum_succ]
  exact le_add_of_nonneg_right (div_nonneg (ha _) (pow_nonneg hs.le _))

theorem weightedSum_term_le (a : ℕ → ℝ) (s : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hs : 0 < s) (n : ℕ) :
    a n / s ^ n ≤ weightedSum a s n := by
  apply Finset.single_le_sum (fun k _ => div_nonneg (ha k) (pow_nonneg hs.le k))
  exact Finset.mem_range.mpr (Nat.lt_succ_self n)

theorem one_le_weightedSum (a : ℕ → ℝ) (s : ℝ)
    (ha : ∀ n, 1 ≤ a n) (hs : 0 < s) (n : ℕ) :
    1 ≤ weightedSum a s n := by
  have hm := weightedSum_mono a s (fun k => (ha k).trans' zero_le_one) hs
  calc
    1 ≤ a 0 := ha 0
    _ = weightedSum a s 0 := (weightedSum_zero a s).symm
    _ ≤ weightedSum a s n := hm (Nat.zero_le n)

private theorem exists_pow_gt (q : ℝ) (hq : 1 < q) (C : ℝ) :
    ∃ n : ℕ, C < q ^ n := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (q - 1) ≤ q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hextra : 0 ≤ (n : ℝ) * (q - 1) ^ 2 := mul_nonneg hn (sq_nonneg _)
        calc
          1 + ((n + 1 : ℕ) : ℝ) * (q - 1) ≤
              (1 + (n : ℝ) * (q - 1)) * q := by
            push_cast
            nlinarith
          _ ≤ q ^ n * q := mul_le_mul_of_nonneg_right ih hq0.le
          _ = q ^ (n + 1) := (pow_succ q n).symm
  obtain ⟨n, hn⟩ := exists_nat_gt ((C - 1) / (q - 1))
  have hden : 0 < q - 1 := by linarith
  have hlarge := (div_lt_iff₀ hden).mp hn
  exact ⟨n, (by linarith : C < 1 + (n : ℝ) * (q - 1)).trans_le (hbern n)⟩

private theorem not_geometric_domination (u v A B : ℝ)
    (hv : 0 < v) (hvu : v < u) (hA : 0 < A) :
    ¬ (∀ n : ℕ, A * u ^ n ≤ B * v ^ n) := by
  intro h
  have hratio : 1 < u / v := (lt_div_iff₀ hv).mpr (by simpa using hvu)
  obtain ⟨n, hn⟩ := exists_pow_gt (u / v) hratio (B / A)
  rw [div_pow] at hn
  have hcross := (div_lt_div_iff₀ hA (pow_pos hv n)).mp hn
  have hbad := h n
  nlinarith

private def geometricRates (a : ℕ → ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, a n ≤ C * t ^ n}

private theorem geometricRates_upward (a : ℕ → ℝ) {t u : ℝ}
    (ht : t ∈ geometricRates a) (htu : t ≤ u) : u ∈ geometricRates a := by
  obtain ⟨ht0, C, hC, hbound⟩ := ht
  refine ⟨ht0.trans_le htu, C, hC, ?_⟩
  intro n
  exact (hbound n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htu n) hC.le)

private theorem geometricRates_one_le (a : ℕ → ℝ)
    (ha : ∀ n, 1 ≤ a n) {t : ℝ} (ht : t ∈ geometricRates a) : 1 ≤ t := by
  by_contra hnot
  have ht1 : t < 1 := lt_of_not_ge hnot
  obtain ⟨ht0, C, hC, hbound⟩ := ht
  apply not_geometric_domination 1 t 1 C ht0 ht1 zero_lt_one
  intro n
  simpa only [one_pow, one_mul] using (ha n).trans (hbound n)

private theorem above_inf_mem_geometricRates (a : ℕ → ℝ)
    (hne : (geometricRates a).Nonempty) {t : ℝ}
    (ht : sInf (geometricRates a) < t) : t ∈ geometricRates a := by
  by_contra hnot
  have hlow : t ≤ sInf (geometricRates a) := by
    apply le_csInf hne
    intro q hq
    by_contra hqt
    have hqt' : q < t := lt_of_not_ge hqt
    exact hnot (geometricRates_upward a hq hqt'.le)
  exact (not_le_of_gt ht) hlow

private theorem weightedSum_unbounded (a : ℕ → ℝ)
    (ha : ∀ n, 1 ≤ a n) (hbelow : BddBelow (geometricRates a))
    {s : ℝ} (hs : 0 < s) (hsr : s < sInf (geometricRates a)) (L : ℝ) :
    ∃ n : ℕ, L < weightedSum a s n := by
  by_contra hnot
  have hbound : ∀ n : ℕ, weightedSum a s n ≤ L := by
    intro n
    exact le_of_not_gt (fun hn => hnot ⟨n, hn⟩)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one
    ((one_le_weightedSum a s ha hs 0).trans (hbound 0))
  have hrate : s ∈ geometricRates a := by
    refine ⟨hs, L, hL, ?_⟩
    intro n
    apply (div_le_iff₀ (pow_pos hs n)).mp
    exact (weightedSum_term_le a s (fun k => (ha k).trans' zero_le_one) hs n).trans
      (hbound n)
  exact (not_le_of_gt hsr) (csInf_le hbelow hrate)

private theorem near_rate_weights (a : ℕ → ℝ)
    (ha : ∀ n, 1 ≤ a n) (hne : (geometricRates a).Nonempty)
    (hbelow : BddBelow (geometricRates a))
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hsr : s < sInf (geometricRates a))
    (hgap : sInf (geometricRates a) < s * (1 + ε)) (L : ℝ) :
    ∃ n : ℕ, L < weightedSum a s n ∧
      a (n + 1) / s ^ (n + 1) < ε * weightedSum a s n := by
  by_contra hnot
  let r : ℝ := sInf (geometricRates a)
  let u : ℝ := s * (1 + ε)
  let t : ℝ := (r + u) / 2
  have hrt : r < t := by dsimp [r, t, u]; linarith
  have htu : t < u := by dsimp [r, t, u]; linarith
  obtain ⟨ht0, C, hC, hCbound⟩ := above_inf_mem_geometricRates a hne hrt
  obtain ⟨N, hN⟩ := weightedSum_unbounded a ha hbelow hs hsr L
  have hmono := weightedSum_mono a s (fun k => (ha k).trans' zero_le_one) hs
  have hmass : 0 < weightedSum a s N :=
    zero_lt_one.trans_le (one_le_weightedSum a s ha hs N)
  have hterminal : ∀ k : ℕ,
      ε * weightedSum a s (N + k) ≤ a (N + k + 1) / s ^ (N + k + 1) := by
    intro k
    have hlarge : L < weightedSum a s (N + k) :=
      hN.trans_le (hmono (Nat.le_add_right N k))
    exact le_of_not_gt (fun hsmall => hnot ⟨N + k, hlarge, hsmall⟩)
  have hstep : ∀ k : ℕ,
      (1 + ε) * weightedSum a s (N + k) ≤ weightedSum a s (N + (k + 1)) := by
    intro k
    rw [show N + (k + 1) = (N + k) + 1 by omega, weightedSum_succ]
    have hterm := hterminal k
    nlinarith
  have hgrowth : ∀ k : ℕ,
      weightedSum a s N * (1 + ε) ^ k ≤ weightedSum a s (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          weightedSum a s N * (1 + ε) ^ (k + 1) =
              (1 + ε) * (weightedSum a s N * (1 + ε) ^ k) := by
            rw [pow_succ]
            ring
          _ ≤ (1 + ε) * weightedSum a s (N + k) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ weightedSum a s (N + (k + 1)) := hstep k
  let A : ℝ := ε * weightedSum a s N * s ^ (N + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  apply not_geometric_domination u t A (C * t ^ (N + 1)) ht0 htu hA
  intro k
  calc
    A * u ^ k = (ε * (weightedSum a s N * (1 + ε) ^ k)) *
        s ^ (N + k + 1) := by
      dsimp [A, u]
      rw [mul_pow, show N + k + 1 = (N + 1) + k by omega, pow_add]
      ring
    _ ≤ (ε * weightedSum a s (N + k)) * s ^ (N + k + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgrowth k) hε.le) (pow_nonneg hs.le _)
    _ ≤ a (N + k + 1) := (le_div_iff₀ (pow_pos hs _)).mp (hterminal k)
    _ ≤ C * t ^ (N + k + 1) := hCbound _
    _ = (C * t ^ (N + 1)) * t ^ k := by
      rw [show N + k + 1 = (N + 1) + k by omega, pow_add]
      ring

theorem exists_approximate_weights (a : ℕ → ℝ) (M : ℝ)
    (ha : ∀ n, 1 ≤ a n) (hM : 1 ≤ M) (haM : ∀ n, a n ≤ M ^ n) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ M ∧
      ∀ ε : ℝ, 0 < ε → ∀ L : ℝ,
        ∃ s : ℝ, ∃ n : ℕ, 0 < s ∧ s < r ∧ r - s < ε ∧
          L < weightedSum a s n ∧
          a (n + 1) / s ^ (n + 1) < ε * weightedSum a s n := by
  have hMmem : M ∈ geometricRates a := by
    refine ⟨zero_lt_one.trans_le hM, 1, zero_lt_one, ?_⟩
    intro n
    simpa only [one_mul] using haM n
  have hne : (geometricRates a).Nonempty := ⟨M, hMmem⟩
  have hbelow : BddBelow (geometricRates a) :=
    ⟨1, fun _ ht => geometricRates_one_le a ha ht⟩
  let r : ℝ := sInf (geometricRates a)
  have hr1 : 1 ≤ r := le_csInf hne (fun _ ht => geometricRates_one_le a ha ht)
  have hrM : r ≤ M := csInf_le hbelow hMmem
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  refine ⟨r, hr1, hrM, ?_⟩
  intro ε hε L
  let e : ℝ := min (ε / (2 * r)) (ε / 2)
  have he0 : 0 < e := by dsimp [e]; positivity
  have heε : e < ε := (min_le_right _ _).trans_lt (by linarith)
  have hre : r * e ≤ ε / 2 := by
    have he := (le_div_iff₀ (show 0 < 2 * r by positivity)).mp
      (show e ≤ ε / (2 * r) from min_le_left _ _)
    nlinarith
  let s : ℝ := r / (1 + e)
  have hs : 0 < s := by dsimp [s]; positivity
  have hseq : s * (1 + e) = r := by
    dsimp [s]
    exact div_mul_cancel₀ r (by positivity)
  have hsr : s < r := by nlinarith
  have hclose : r - s < ε := by
    have hse := mul_le_mul_of_nonneg_right hsr.le he0.le
    nlinarith
  have hgap : r < s * (1 + ε) := by nlinarith
  obtain ⟨n, hlarge, hsmall⟩ := near_rate_weights a ha hne hbelow hs hε hsr hgap L
  exact ⟨s, n, hs, hsr, hclose, hlarge, hsmall⟩

end OAI.LinearAlgebra.TensorSpectrum.MultiplicativeGrowth
end
end

section

noncomputable section

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommMonoidWithZero S]

def projective (z : S) (f : S → ℝ) : S → ℝ :=
  fun x => f (z * x) / f z

def eigenSlice (z : S) (c : ℝ) : Set (S → ℝ) :=
  {f | ∀ x, f (z * x) = c * f x}

def multiplicativeSet (z : S) : Set (S → ℝ) :=
  {f | ∀ x, f (z * x) = f z * f x}

theorem projective_one (z : S) (f : S → ℝ) (hz : f z ≠ 0) :
    projective z f 1 = 1 := by
  simp [projective, hz]

theorem projective_zero (z : S) (f : S → ℝ) (hzero : f 0 = 0) :
    projective z f 0 = 0 := by
  simp [projective, hzero]

theorem projective_fixed_iff (z : S) (f : S → ℝ) (hz : f z ≠ 0) :
    projective z f = f ↔ f ∈ multiplicativeSet z := by
  constructor
  · intro h x
    have hx := congrFun h x
    change f (z * x) / f z = f x at hx
    exact (div_eq_iff hz).mp hx |>.trans (mul_comm _ _)
  · intro h
    funext x
    change f (z * x) / f z = f x
    rw [h x, mul_div_cancel_left₀ _ hz]

theorem continuousOn_projective (z : S) (K : Set (S → ℝ))
    (hz : ∀ f ∈ K, f z ≠ 0) : ContinuousOn (projective z) K := by
  apply continuousOn_pi.2
  intro x
  exact (continuous_apply (z * x)).continuousOn.div
    (continuous_apply z).continuousOn hz

theorem eigenSlice_isClosed (z : S) (c : ℝ) : IsClosed (eigenSlice z c) := by
  have h : eigenSlice z c = ⋂ x : S, {f : S → ℝ | f (z * x) = c * f x} := by
    ext f
    simp only [eigenSlice, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_apply (z * x)) (continuous_const.mul (continuous_apply x))

theorem eigenSlice_convex (z : S) (c : ℝ) : Convex ℝ (eigenSlice z c) := by
  intro f hf g hg a b _ _ _ x
  change a * f (z * x) + b * g (z * x) = c * (a * f x + b * g x)
  rw [hf x, hg x]
  ring

theorem multiplicativeSet_isClosed (z : S) : IsClosed (multiplicativeSet z) := by
  have h : multiplicativeSet z =
      ⋂ x : S, {f : S → ℝ | f (z * x) = f z * f x} := by
    ext f
    simp only [multiplicativeSet, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isClosed_iInter fun x => isClosed_eq (continuous_apply (z * x))
    ((continuous_apply z).mul (continuous_apply x))

theorem projective_mem_eigenSlice (z w : S) (c : ℝ) (f : S → ℝ)
    (hf : f ∈ eigenSlice z c) : projective w f ∈ eigenSlice z c := by
  intro x
  change f (w * (z * x)) / f w = c * (f (w * x) / f w)
  rw [show w * (z * x) = z * (w * x) by ac_rfl, hf (w * x)]
  ring

theorem eigenSlice_eigenvalue (z : S) (c : ℝ) (f : S → ℝ)
    (hf : f ∈ eigenSlice z c) (hunit : f 1 = 1) : f z = c := by
  simpa only [mul_one, hunit] using hf 1

theorem eigenSlice_mem_multiplicativeSet (z : S) (c : ℝ) (f : S → ℝ)
    (hf : f ∈ eigenSlice z c) (hunit : f 1 = 1) :
    f ∈ multiplicativeSet z := by
  intro x
  rw [hf x, eigenSlice_eigenvalue z c f hf hunit]

theorem freeze_fixedPoint (K : Set (S → ℝ)) (z : S) (f : S → ℝ)
    (hcompact : IsCompact K) (hconvex : Convex ℝ K) (hf : f ∈ K)
    (hfixed : projective z f = f) (hz : f z ≠ 0)
    (hinvariant : ∀ w, w ≠ 0 → MapsTo (projective w) K K) :
    let L := K ∩ eigenSlice z (f z)
    f ∈ L ∧ IsCompact L ∧ Convex ℝ L ∧
      (∀ w, w ≠ 0 → MapsTo (projective w) L L) := by
  dsimp only
  refine ⟨⟨hf, (projective_fixed_iff z f hz).mp hfixed⟩,
    hcompact.inter_right (eigenSlice_isClosed z (f z)),
    hconvex.inter (eigenSlice_convex z (f z)), ?_⟩
  intro w hw g hg
  exact ⟨hinvariant w hw hg.1, projective_mem_eigenSlice z w (f z) g hg.2⟩

theorem multiplicative_of_finite_common_points
    (K : Set (S → ℝ)) (hcompact : IsCompact K)
    (hzero : ∀ f ∈ K, f 0 = 0)
    (hfinite : ∀ F : Finset {z : S // z ≠ 0},
      ∃ f ∈ K, ∀ z ∈ F, f ∈ multiplicativeSet z.val) :
    ∃ f ∈ K, ∀ z x, f (z * x) = f z * f x := by
  have hnonempty : (K ∩ ⋂ z : {z : S // z ≠ 0}, multiplicativeSet z.val).Nonempty := by
    apply hcompact.inter_iInter_nonempty
      (fun z : {z : S // z ≠ 0} => multiplicativeSet z.val)
      (fun z => multiplicativeSet_isClosed z.val)
    intro F
    obtain ⟨f, hf, hF⟩ := hfinite F
    refine ⟨f, hf, ?_⟩
    simp only [mem_iInter]
    exact hF
  obtain ⟨f, hf, hall⟩ := hnonempty
  refine ⟨f, hf, ?_⟩
  intro z x
  by_cases hz : z = 0
  · simp [hz, hzero f hf]
  · exact (mem_iInter.mp hall ⟨z, hz⟩) x

end OAI.LinearAlgebra.TensorSpectrum
end
end

section

noncomputable section

namespace OAI.LinearAlgebra.TensorSpectrum

open scoped BigOperators
open Set

variable {S : Type*} [CommMonoidWithZero S]

def projectiveOrbit (z : S) (f₀ : S → ℝ) : ℕ → S → ℝ
  | 0 => f₀
  | n + 1 => projective z (projectiveOrbit z f₀ n)

def projectiveMass (z : S) (f₀ : S → ℝ) (n : ℕ) : ℝ := f₀ (z ^ n)

theorem projectiveOrbit_mem (K : Set (S → ℝ)) (z : S) (f₀ : S → ℝ)
    (hf₀ : f₀ ∈ K) (hinvariant : MapsTo (projective z) K K) (n : ℕ) :
    projectiveOrbit z f₀ n ∈ K := by
  induction n with
  | zero => exact hf₀
  | succ n ih => exact hinvariant ih

theorem projectiveOrbit_normalized (z : S) (f₀ : S → ℝ)
    (hunit : f₀ 1 = 1)
    (hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0) (n : ℕ) (x : S) :
    f₀ (z ^ n * x) = projectiveMass z f₀ n * projectiveOrbit z f₀ n x := by
  induction n generalizing x with
  | zero => simp [projectiveMass, projectiveOrbit, hunit]
  | succ n ih =>
    have hm : projectiveMass z f₀ (n + 1) =
        projectiveMass z f₀ n * projectiveOrbit z f₀ n z := by
      simpa only [projectiveMass, pow_succ] using ih z
    calc
      f₀ (z ^ (n + 1) * x) = f₀ (z ^ n * (z * x)) := by
        rw [pow_succ, mul_assoc]
      _ = projectiveMass z f₀ n * projectiveOrbit z f₀ n (z * x) := ih (z * x)
      _ = projectiveMass z f₀ (n + 1) *
          (projectiveOrbit z f₀ n (z * x) / projectiveOrbit z f₀ n z) := by
        rw [hm]
        field_simp [hz n]
      _ = projectiveMass z f₀ (n + 1) * projectiveOrbit z f₀ (n + 1) x := rfl

theorem projectiveMass_succ (z : S) (f₀ : S → ℝ) (hunit : f₀ 1 = 1)
    (hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0) (n : ℕ) :
    projectiveMass z f₀ (n + 1) =
      projectiveMass z f₀ n * projectiveOrbit z f₀ n z := by
  simpa only [projectiveMass, pow_succ] using
    projectiveOrbit_normalized z f₀ hunit hz n z

theorem projectiveMass_one_le (K : Set (S → ℝ)) (z : S) (f₀ : S → ℝ)
    (hf₀ : f₀ ∈ K) (hunit : f₀ 1 = 1)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K) (n : ℕ) :
    1 ≤ projectiveMass z f₀ n := by
  have ho : ∀ k, 1 ≤ projectiveOrbit z f₀ k z := fun k =>
    hlower _ (projectiveOrbit_mem K z f₀ hf₀ hinvariant k)
  have hz : ∀ k, projectiveOrbit z f₀ k z ≠ 0 := fun k =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (ho k))
  induction n with
  | zero => simp [projectiveMass, hunit]
  | succ n ih =>
    rw [projectiveMass_succ z f₀ hunit hz n]
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ projectiveMass z f₀ n * projectiveOrbit z f₀ n z :=
        mul_le_mul ih (ho n) zero_le_one (le_trans zero_le_one ih)

theorem projectiveMass_le_pow (K : Set (S → ℝ)) (z : S) (f₀ : S → ℝ)
    (hf₀ : f₀ ∈ K) (hunit : f₀ 1 = 1)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K)
    (M : ℝ) (hupper : ∀ f ∈ K, f z ≤ M) (n : ℕ) :
    projectiveMass z f₀ n ≤ M ^ n := by
  have ho : ∀ k, 1 ≤ projectiveOrbit z f₀ k z := fun k =>
    hlower _ (projectiveOrbit_mem K z f₀ hf₀ hinvariant k)
  have hz : ∀ k, projectiveOrbit z f₀ k z ≠ 0 := fun k =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (ho k))
  have hM : 0 ≤ M := le_trans zero_le_one (le_trans (hlower f₀ hf₀) (hupper f₀ hf₀))
  induction n with
  | zero => simp [projectiveMass, hunit]
  | succ n ih =>
    rw [projectiveMass_succ z f₀ hunit hz n, pow_succ]
    exact mul_le_mul ih
      (hupper _ (projectiveOrbit_mem K z f₀ hf₀ hinvariant n))
      (le_trans zero_le_one (ho n)) (pow_nonneg hM n)

def positiveWeightedMean (w : ℕ → ℝ) (u : ℕ → S → ℝ) (n : ℕ) : S → ℝ :=
  fun x => (∑ k ∈ Finset.range (n + 1), w k * u k x) /
    (∑ k ∈ Finset.range (n + 1), w k)

theorem positive_weight_sum (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) (n : ℕ) :
    0 < ∑ k ∈ Finset.range (n + 1), w k := by
  induction n with
  | zero => simpa using hw 0
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact add_pos ih (hw (n + 1))

omit [CommMonoidWithZero S] in

theorem positiveWeightedMean_mem (K : Set (S → ℝ)) (hconvex : Convex ℝ K)
    (w : ℕ → ℝ) (u : ℕ → S → ℝ)
    (hw : ∀ k, 0 < w k) (hu : ∀ k, u k ∈ K) (n : ℕ) :
    positiveWeightedMean w u n ∈ K := by
  induction n with
  | zero =>
    have heq : positiveWeightedMean w u 0 = u 0 := by
      funext x
      simp [positiveWeightedMean, ne_of_gt (hw 0)]
    rw [heq]
    exact hu 0
  | succ n ih =>
    let W : ℝ := ∑ k ∈ Finset.range (n + 1), w k
    have hW : 0 < W := positive_weight_sum w hw n
    have hden : 0 < W + w (n + 1) := add_pos hW (hw (n + 1))
    have ha : 0 ≤ W / (W + w (n + 1)) := div_nonneg hW.le hden.le
    have hb : 0 ≤ w (n + 1) / (W + w (n + 1)) :=
      div_nonneg (hw (n + 1)).le hden.le
    have hab : W / (W + w (n + 1)) + w (n + 1) / (W + w (n + 1)) = 1 := by
      rw [← add_div, div_self hden.ne']
    have hmem := hconvex ih (hu (n + 1)) ha hb hab
    have heq : positiveWeightedMean w u (n + 1) =
        (W / (W + w (n + 1))) • positiveWeightedMean w u n +
          (w (n + 1) / (W + w (n + 1))) • u (n + 1) := by
      funext x
      simp only [positiveWeightedMean, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_range_succ (fun k => w k * u k x) (n + 1),
        Finset.sum_range_succ w (n + 1)]
      change ((∑ k ∈ Finset.range (n + 1), w k * u k x) + w (n + 1) * u (n + 1) x) /
          (W + w (n + 1)) =
        (W / (W + w (n + 1))) *
            ((∑ k ∈ Finset.range (n + 1), w k * u k x) / W) +
          (w (n + 1) / (W + w (n + 1))) * u (n + 1) x
      field_simp [hW.ne', hden.ne']
    rw [heq]
    exact hmem

def projectiveSum (z : S) (f₀ : S → ℝ) (s : ℝ) (n : ℕ) (x : S) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), f₀ (z ^ k * x) / s ^ k

def projectiveAverage (z : S) (f₀ : S → ℝ) (s : ℝ) (n : ℕ) : S → ℝ :=
  fun x => projectiveSum z f₀ s n x /
    MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n

theorem projective_weightedSum_pos (K : Set (S → ℝ)) (z : S) (f₀ : S → ℝ)
    (hf₀ : f₀ ∈ K) (hunit : f₀ 1 = 1)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K) (s : ℝ) (hs : 0 < s) (n : ℕ) :
    0 < MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n := by
  apply positive_weight_sum
  intro k
  exact div_pos
    (lt_of_lt_of_le zero_lt_one (projectiveMass_one_le K z f₀ hf₀ hunit hlower hinvariant k))
    (pow_pos hs k)

theorem projectiveAverage_eq_weightedMean (z : S) (f₀ : S → ℝ)
    (hunit : f₀ 1 = 1) (hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0)
    (s : ℝ) (n : ℕ) :
    projectiveAverage z f₀ s n =
      positiveWeightedMean (fun k => projectiveMass z f₀ k / s ^ k)
        (projectiveOrbit z f₀) n := by
  funext x
  simp only [projectiveAverage, projectiveSum, positiveWeightedMean,
    MultiplicativeGrowth.weightedSum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [projectiveOrbit_normalized z f₀ hunit hz k x]
  ring

theorem projectiveAverage_mem (K : Set (S → ℝ)) (hconvex : Convex ℝ K)
    (z : S) (f₀ : S → ℝ) (hf₀ : f₀ ∈ K) (hunit : f₀ 1 = 1)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K) (s : ℝ) (hs : 0 < s) (n : ℕ) :
    projectiveAverage z f₀ s n ∈ K := by
  have hz : ∀ k, projectiveOrbit z f₀ k z ≠ 0 := fun k =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one
      (hlower _ (projectiveOrbit_mem K z f₀ hf₀ hinvariant k)))
  rw [projectiveAverage_eq_weightedMean z f₀ hunit hz s n]
  apply positiveWeightedMean_mem K hconvex
  · intro k
    exact div_pos
      (lt_of_lt_of_le zero_lt_one
        (projectiveMass_one_le K z f₀ hf₀ hunit hlower hinvariant k))
      (pow_pos hs k)
  · exact projectiveOrbit_mem K z f₀ hf₀ hinvariant

theorem projectiveSum_succ (z : S) (f₀ : S → ℝ) (s : ℝ) (n : ℕ) (x : S) :
    projectiveSum z f₀ s (n + 1) x =
      projectiveSum z f₀ s n x + f₀ (z ^ (n + 1) * x) / s ^ (n + 1) := by
  exact Finset.sum_range_succ _ _

theorem projectiveSum_residual (z : S) (f₀ : S → ℝ) (s : ℝ) (hs : 0 < s)
    (n : ℕ) (x : S) :
    projectiveSum z f₀ s n (z * x) - s * projectiveSum z f₀ s n x =
      s * (f₀ (z ^ (n + 1) * x) / s ^ (n + 1) - f₀ x) := by
  have hshift (k : ℕ) :
      f₀ (z ^ k * (z * x)) / s ^ k =
        s * (f₀ (z ^ (k + 1) * x) / s ^ (k + 1)) := by
    rw [show z ^ (k + 1) * x = z ^ k * (z * x) by rw [pow_succ, mul_assoc]]
    rw [pow_succ]
    field_simp [hs.ne']
  induction n with
  | zero =>
    simp only [projectiveSum, Finset.sum_range_one, pow_zero, one_mul, div_one,
      zero_add, pow_one]
    field_simp [hs.ne']
  | succ n ih =>
    rw [projectiveSum_succ, projectiveSum_succ]
    have h := hshift (n + 1)
    linarith

theorem projectiveAverage_residual (z : S) (f₀ : S → ℝ)
    (hunit : f₀ 1 = 1) (hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0)
    (s : ℝ) (hs : 0 < s) (n : ℕ) (x : S) :
    projectiveAverage z f₀ s n (z * x) - s * projectiveAverage z f₀ s n x =
      s * ((projectiveMass z f₀ (n + 1) / s ^ (n + 1) /
          MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n) *
          projectiveOrbit z f₀ (n + 1) x -
        f₀ x / MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n) := by
  unfold projectiveAverage
  calc
    projectiveSum z f₀ s n (z * x) /
          MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n -
        s * (projectiveSum z f₀ s n x /
          MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n) =
      (projectiveSum z f₀ s n (z * x) - s * projectiveSum z f₀ s n x) /
        MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n := by ring
    _ = _ := by
      rw [projectiveSum_residual z f₀ s hs n x,
        projectiveOrbit_normalized z f₀ hunit hz (n + 1) x]
      ring

end OAI.LinearAlgebra.TensorSpectrum
end
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommMonoidWithZero S]

private theorem finite_positive_lower_bound (F : Finset {ε : ℝ // 0 < ε}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ F, δ ≤ ε.val := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert ε F _ ih =>
    obtain ⟨δ, hδ, hF⟩ := ih
    refine ⟨min ε.val δ, lt_min ε.property hδ, ?_⟩
    intro η hη
    rcases Finset.mem_insert.mp hη with rfl | hη
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hF η hη)

theorem eigenstate_of_approximate (K : Set (S → ℝ)) (z : S) (r : ℝ)
    (B : S → ℝ) (hB : ∀ x, 0 ≤ B x) (hcompact : IsCompact K)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ f ∈ K, ∀ x, |f (z * x) - r * f x| ≤ ε * B x) :
    ∃ f ∈ K, f ∈ eigenSlice z r := by
  let A : {ε : ℝ // 0 < ε} → Set (S → ℝ) :=
    fun ε => {f | ∀ x, |f (z * x) - r * f x| ≤ ε.val * B x}
  have hclosed : ∀ ε, IsClosed (A ε) := by
    intro ε
    have heq : A ε = ⋂ x : S,
        {f : S → ℝ | |f (z * x) - r * f x| ≤ ε.val * B x} := by
      ext f
      simp only [A, mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun x => isClosed_le
      (((continuous_apply (z * x)).sub (continuous_const.mul (continuous_apply x))).abs)
      continuous_const
  have hfinite : ∀ F : Finset {ε : ℝ // 0 < ε},
      (K ∩ ⋂ ε ∈ F, A ε).Nonempty := by
    intro F
    obtain ⟨δ, hδ, hF⟩ := finite_positive_lower_bound F
    obtain ⟨f, hf, hres⟩ := happrox δ hδ
    refine ⟨f, hf, ?_⟩
    simp only [mem_iInter, A, mem_ofPred_eq]
    intro ε hε x
    exact (hres x).trans (mul_le_mul_of_nonneg_right (hF ε hε) (hB x))
  obtain ⟨f, hf, hall⟩ := hcompact.inter_iInter_nonempty A hclosed hfinite
  refine ⟨f, hf, ?_⟩
  intro x
  have hres : ∀ ε : ℝ, 0 < ε → |f (z * x) - r * f x| ≤ ε * B x := by
    intro ε hε
    exact (mem_iInter.mp hall ⟨ε, hε⟩) x
  have habs : |f (z * x) - r * f x| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    by_contra hnot
    have hp : 0 < |f (z * x) - r * f x| := lt_of_not_ge hnot
    have hden : 0 < B x + 1 := by linarith [hB x]
    let ε := |f (z * x) - r * f x| / (B x + 1)
    have hε : 0 < ε := div_pos hp hden
    have heq : ε * (B x + 1) = |f (z * x) - r * f x| :=
      div_mul_cancel₀ _ hden.ne'
    have hbound := hres ε hε
    nlinarith
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

end OAI.LinearAlgebra.TensorSpectrum
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommMonoidWithZero S]

theorem finite_common_points_of_slice_fixedPoints
    (K : Set (S → ℝ)) (hK : K.Nonempty) (hcompact : IsCompact K)
    (hconvex : Convex ℝ K) (hunit : ∀ f ∈ K, f 1 = 1)
    (hpos : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hinvariant : ∀ z : S, z ≠ 0 → MapsTo (projective z) K K)
    (hfixed : ∀ L : Set (S → ℝ), L ⊆ K → L.Nonempty → IsCompact L →
      Convex ℝ L → (∀ z : S, z ≠ 0 → MapsTo (projective z) L L) →
      ∀ z : S, z ≠ 0 → ∃ f ∈ L, projective z f = f) :
    ∀ F : Finset {z : S // z ≠ 0},
      ∃ f ∈ K, ∀ z ∈ F, f ∈ multiplicativeSet z.val := by
  classical
  have hslices : ∀ F : Finset {z : S // z ≠ 0},
      ∃ L : Set (S → ℝ), L ⊆ K ∧ L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧
        (∀ z : S, z ≠ 0 → MapsTo (projective z) L L) ∧
        (∀ f ∈ L, ∀ z ∈ F, f ∈ multiplicativeSet z.val) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨K, subset_rfl, hK, hcompact, hconvex, hinvariant, by simp⟩
    | @insert z F _ ih =>
      obtain ⟨L, hLK, hL, hLc, hLv, hLi, hLF⟩ := ih
      obtain ⟨f, hf, hfx⟩ := hfixed L hLK hL hLc hLv hLi z.val z.property
      let L' := L ∩ eigenSlice z.val (f z.val)
      have hfrozen := freeze_fixedPoint L z.val f hLc hLv hf hfx
        (hpos f (hLK hf) z.val z.property) hLi
      change f ∈ L' ∧ IsCompact L' ∧ Convex ℝ L' ∧
        (∀ w, w ≠ 0 → MapsTo (projective w) L' L') at hfrozen
      refine ⟨L', fun g hg => hLK hg.1, ⟨f, hfrozen.1⟩,
        hfrozen.2.1, hfrozen.2.2.1, hfrozen.2.2.2, ?_⟩
      intro g hg w hw
      rcases Finset.mem_insert.mp hw with hw | hw
      · rw [hw]
        exact eigenSlice_mem_multiplicativeSet z.val (f z.val) g hg.2
          (hunit g (hLK hg.1))
      · exact hLF g hg.1 w hw
  intro F
  obtain ⟨L, hLK, ⟨f, hf⟩, _, _, _, hLF⟩ := hslices F
  exact ⟨f, hLK hf, hLF f hf⟩

end OAI.LinearAlgebra.TensorSpectrum
end

section
namespace OAI.LinearAlgebra.TensorSpectrum

theorem projective_residual_error_bound
    (t u v w q d s r M B η : ℝ)
    (hu : 0 ≤ u ∧ u ≤ B) (hv : 0 ≤ v ∧ v ≤ B) (hw : 0 ≤ w ∧ w ≤ B)
    (hq : 0 ≤ q ∧ q ≤ η) (hd : 0 ≤ d ∧ d ≤ η)
    (hs : 0 ≤ s ∧ s ≤ M) (hr : 0 ≤ r - s ∧ r - s ≤ η)
    (hres : t - s * u = s * (q * v - d * w)) :
    |t - r * u| ≤ (2 * M + 1) * η * B := by
  have hB : 0 ≤ B := hu.1.trans hu.2
  have hη : 0 ≤ η := hq.1.trans hq.2
  have hqv : 0 ≤ q * v := mul_nonneg hq.1 hv.1
  have hdw : 0 ≤ d * w := mul_nonneg hd.1 hw.1
  have hqv_le : q * v ≤ η * B := mul_le_mul hq.2 hv.2 hv.1 hη
  have hdw_le : d * w ≤ η * B := mul_le_mul hd.2 hw.2 hw.1 hη
  have hsqv : s * (q * v) ≤ M * (η * B) :=
    mul_le_mul hs.2 hqv_le hqv (hs.1.trans hs.2)
  have hsdw : s * (d * w) ≤ M * (η * B) :=
    mul_le_mul hs.2 hdw_le hdw (hs.1.trans hs.2)
  have hru : (r - s) * u ≤ η * B := mul_le_mul hr.2 hu.2 hu.1 hη
  have hs_qv : 0 ≤ s * (q * v) := mul_nonneg hs.1 hqv
  have hs_dw : 0 ≤ s * (d * w) := mul_nonneg hs.1 hdw
  have hr_u : 0 ≤ (r - s) * u := mul_nonneg hr.1 hu.1
  have hmain : t - r * u = s * (q * v) - s * (d * w) - (r - s) * u := by
    nlinarith [hres]
  apply abs_le.mpr
  constructor <;> nlinarith

end OAI.LinearAlgebra.TensorSpectrum
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommMonoidWithZero S]

theorem projective_fixedPoint_of_compact_convex
    (K : Set (S → ℝ)) (z : S) (B : S → ℝ)
    (hK : K.Nonempty) (hcompact : IsCompact K) (hconvex : Convex ℝ K)
    (hunit : ∀ f ∈ K, f 1 = 1)
    (hbound : ∀ f ∈ K, ∀ x, 0 ≤ f x ∧ f x ≤ B x)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K) :
    ∃ f ∈ K, projective z f = f := by
  obtain ⟨f₀, hf₀⟩ := hK
  have hunit₀ : f₀ 1 = 1 := hunit f₀ hf₀
  have hB : ∀ x, 0 ≤ B x := fun x => (hbound f₀ hf₀ x).1.trans (hbound f₀ hf₀ x).2
  have hM : 1 ≤ B z := (hlower f₀ hf₀).trans (hbound f₀ hf₀ z).2
  have ha : ∀ n, 1 ≤ projectiveMass z f₀ n :=
    projectiveMass_one_le K z f₀ hf₀ hunit₀ hlower hinvariant
  have haM : ∀ n, projectiveMass z f₀ n ≤ (B z) ^ n :=
    projectiveMass_le_pow K z f₀ hf₀ hunit₀ hlower hinvariant (B z)
      (fun f hf => (hbound f hf z).2)
  have ho : ∀ n, projectiveOrbit z f₀ n ∈ K :=
    projectiveOrbit_mem K z f₀ hf₀ hinvariant
  have hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0 := fun n =>
    (zero_lt_one.trans_le (hlower _ (ho n))).ne'
  obtain ⟨r, hr1, hrM, hweights⟩ :=
    MultiplicativeGrowth.exists_approximate_weights (projectiveMass z f₀) (B z)
      ha hM haM
  have happrox : ∀ ε : ℝ, 0 < ε →
      ∃ f ∈ K, ∀ x, |f (z * x) - r * f x| ≤ ε * B x := by
    intro ε hε
    let η : ℝ := ε / (2 * B z + 1)
    have hden : 0 < 2 * B z + 1 := by linarith
    have hη : 0 < η := div_pos hε hden
    have hηeq : (2 * B z + 1) * η = ε := by
      dsimp [η]
      field_simp [hden.ne']
    obtain ⟨s, n, hs, hsr, hclose, hlarge, hterminal⟩ := hweights η hη (1 / η)
    let A : ℝ := MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n
    have hA : 0 < A :=
      projective_weightedSum_pos K z f₀ hf₀ hunit₀ hlower hinvariant s hs n
    let q : ℝ := projectiveMass z f₀ (n + 1) / s ^ (n + 1) / A
    let d : ℝ := 1 / A
    have hq0 : 0 ≤ q :=
      div_nonneg (div_nonneg (zero_le_one.trans (ha (n + 1))) (pow_nonneg hs.le _)) hA.le
    have hqη : q ≤ η := ((div_lt_iff₀ hA).mpr hterminal).le
    have hd0 : 0 ≤ d := div_nonneg zero_le_one hA.le
    have hdη : d ≤ η := by
      apply (div_le_iff₀ hA).mpr
      have h := (div_lt_iff₀ hη).mp hlarge
      nlinarith
    let f := projectiveAverage z f₀ s n
    have hf : f ∈ K := projectiveAverage_mem K hconvex z f₀ hf₀ hunit₀ hlower
      hinvariant s hs n
    refine ⟨f, hf, ?_⟩
    intro x
    have hres : f (z * x) - s * f x =
        s * (q * projectiveOrbit z f₀ (n + 1) x - d * f₀ x) := by
      calc
        f (z * x) - s * f x =
            s * (q * projectiveOrbit z f₀ (n + 1) x - f₀ x / A) :=
          projectiveAverage_residual z f₀ hunit₀ hz s hs n x
        _ = s * (q * projectiveOrbit z f₀ (n + 1) x - d * f₀ x) := by
          dsimp [d]
          ring
    have herr := projective_residual_error_bound
      (f (z * x)) (f x) (projectiveOrbit z f₀ (n + 1) x) (f₀ x)
      q d s r (B z) (B x) η (hbound f hf x)
      (hbound _ (ho (n + 1)) x) (hbound f₀ hf₀ x)
      ⟨hq0, hqη⟩ ⟨hd0, hdη⟩ ⟨hs.le, hsr.le.trans hrM⟩
      ⟨sub_nonneg.mpr hsr.le, hclose.le⟩ hres
    calc
      |f (z * x) - r * f x| ≤ (2 * B z + 1) * η * B x := herr
      _ = ε * B x := by rw [hηeq]
  obtain ⟨f, hf, heigen⟩ := eigenstate_of_approximate K z r B hB hcompact happrox
  refine ⟨f, hf, ?_⟩
  exact (projective_fixed_iff z f (zero_lt_one.trans_le (hlower f hf)).ne').mpr
    (eigenSlice_mem_multiplicativeSet z r f heigen (hunit f hf))

end OAI.LinearAlgebra.TensorSpectrum
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

private theorem positiveNat_map_pow
    (f : ℕ → ℝ) (hone : f 1 = 1)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : f (n ^ k) = f n ^ k := by
  induction k with
  | zero => simpa using hone
  | succ k ih =>
      rw [pow_succ, hmul (n ^ k) n (Nat.one_le_pow k n (by omega)) hn,
        ih, pow_succ]

theorem monotone_multiplicative_log_cross_le
    (f : ℕ → ℝ) (hone : f 1 = 1)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n)
    (hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → f m ≤ f n)
    (hlower : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 < m) :
    Real.log (f n) * Real.log (m : ℝ) ≤
      Real.log (f m) * Real.log (n : ℝ) := by
  have hm1 : 1 ≤ m := hm.le
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfn : 0 < f n := lt_of_lt_of_le zero_lt_one (hlower n hn)
  have hlogm : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast hm)
  have hlogfm : 0 ≤ Real.log (f m) := Real.log_nonneg (hlower m hm1)
  have hbounded (k : ℕ) :
      (k : ℝ) * (Real.log (f n) * Real.log (m : ℝ) -
        Real.log (f m) * Real.log (n : ℝ)) ≤
      Real.log (f m) * Real.log (m : ℝ) := by
    obtain ⟨j, hjlower, hjupper⟩ :=
      exists_nat_pow_near (Nat.one_le_pow k n (by omega)) hm
    have hpower_lower : (m : ℝ) ^ j ≤ (n : ℝ) ^ k := by
      exact_mod_cast hjlower
    have hlogs_lower : (j : ℝ) * Real.log (m : ℝ) ≤
        (k : ℝ) * Real.log (n : ℝ) := by
      simpa only [Real.log_pow] using
        Real.log_le_log (pow_pos hmR j) hpower_lower
    have hvalues : f n ^ k ≤ f m ^ (j + 1) := by
      rw [← positiveNat_map_pow f hone hmul n hn k,
        ← positiveNat_map_pow f hone hmul m hm1 (j + 1)]
      exact hmono (n ^ k) (m ^ (j + 1))
        (Nat.one_le_pow k n (by omega)) hjupper.le
    have hlogs_upper : (k : ℝ) * Real.log (f n) ≤
        ((j : ℝ) + 1) * Real.log (f m) := by
      simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using
        Real.log_le_log (pow_pos hfn k) hvalues
    have h₁ := mul_le_mul_of_nonneg_right hlogs_upper hlogm.le
    have h₂ := mul_le_mul_of_nonneg_right hlogs_lower hlogfm
    nlinarith
  by_contra hnot
  have hpositive : 0 < Real.log (f n) * Real.log (m : ℝ) -
      Real.log (f m) * Real.log (n : ℝ) := sub_pos.mpr (lt_of_not_ge hnot)
  obtain ⟨k, hk⟩ := exists_lt_nsmul hpositive
    (Real.log (f m) * Real.log (m : ℝ))
  rw [nsmul_eq_mul] at hk
  exact (not_lt_of_ge (hbounded k)) hk

theorem exists_power_of_monotone_multiplicative
    (f : ℕ → ℝ)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n)
    (hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → f m ≤ f n)
    (hbound : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n ∧ f n ≤ (n : ℝ)) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ n : ℕ, 1 ≤ n → f n = (n : ℝ) ^ p := by
  have hone : f 1 = 1 := by
    have h := hbound 1 le_rfl
    exact le_antisymm (by simpa using h.2) h.1
  have hlower : ∀ n : ℕ, 1 ≤ n → 1 ≤ f n := fun n hn => (hbound n hn).1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hf2pos : 0 < f 2 := lt_of_lt_of_le zero_lt_one (hlower 2 (by omega))
  have hf2log : 0 ≤ Real.log (f 2) := Real.log_nonneg (hlower 2 (by omega))
  have hf2upper : Real.log (f 2) ≤ Real.log (2 : ℝ) :=
    Real.log_le_log hf2pos (by simpa using (hbound 2 (by omega)).2)
  refine ⟨Real.log (f 2) / Real.log (2 : ℝ), div_nonneg hf2log hlog2.le,
    (div_le_one hlog2).2 hf2upper, ?_⟩
  intro n hn
  by_cases hn1 : n = 1
  · subst n
    simp only [Nat.cast_one, Real.one_rpow, hone]
  have hn2 : 1 < n := by omega
  have hleft := monotone_multiplicative_log_cross_le f hone hmul hmono hlower
    n 2 hn (by omega)
  have hright := monotone_multiplicative_log_cross_le f hone hmul hmono hlower
    2 n (by omega) hn2
  have hcross : Real.log (f n) * Real.log (2 : ℝ) =
      Real.log (f 2) * Real.log (n : ℝ) := by
    exact le_antisymm (by simpa using hleft) (by simpa using hright)
  have hlog : Real.log (f n) =
      Real.log (n : ℝ) * (Real.log (f 2) / Real.log (2 : ℝ)) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff hlog2.ne').2
    simpa only [mul_comm] using hcross
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hfn : 0 < f n := lt_of_lt_of_le zero_lt_one (hlower n hn)
  rw [Real.rpow_def_of_pos hnR, ← hlog, Real.exp_log hfn]

end OAI.LinearAlgebra.TensorSpectrum
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

open Filter Asymptotics

theorem le_of_pow_le_polynomial_mul_pow
    (A B C q : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hC : 0 < C) (_hq : 0 ≤ q)
    (h : ∀ N : ℕ, 1 ≤ N →
      B ^ N ≤ C * ((N : ℝ) + 1) ^ q * A ^ N) : B ≤ A := by
  by_contra hnot
  have hAB : A < B := lt_of_not_ge hnot
  have hBpos : 0 < B := hA.trans_lt hAB
  obtain ⟨k, hqk⟩ := exists_nat_ge q
  have hnorm : ‖A‖ < B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hA] using hAB
  have hsmall : ∀ᶠ N : ℕ in atTop,
      ‖(C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N)‖ ≤
        (1 / 2 : ℝ) * ‖B ^ N‖ :=
    ((isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt k hnorm).const_mul_left
      (C * (2 : ℝ) ^ k)).def (by norm_num)
  obtain ⟨N, hN, hsmallN⟩ := ((eventually_ge_atTop (1 : ℕ)).and hsmall).exists
  have hNreal : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hpoly : ((N : ℝ) + 1) ^ q ≤ (2 : ℝ) ^ k * (N : ℝ) ^ k := by
    calc
      ((N : ℝ) + 1) ^ q ≤ ((N : ℝ) + 1) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hqk
      _ = ((N : ℝ) + 1) ^ k := Real.rpow_natCast _ _
      _ ≤ (2 * (N : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = (2 : ℝ) ^ k * (N : ℝ) ^ k := mul_pow _ _ _
  have hlarge : B ^ N ≤ (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) := by
    calc
      B ^ N ≤ C * ((N : ℝ) + 1) ^ q * A ^ N := h N hN
      _ ≤ C * ((2 : ℝ) ^ k * (N : ℝ) ^ k) * A ^ N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC.le)
          (pow_nonneg hA N)
      _ = (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) := by ring
  have hnonneg : 0 ≤ (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) := by
    positivity
  have hsmall' : (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) ≤
      (1 / 2 : ℝ) * B ^ N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg,
      abs_of_nonneg (pow_nonneg hBpos.le N)] using hsmallN
  have hBN : 0 < B ^ N := pow_pos hBpos N
  linarith

end OAI.LinearAlgebra.TensorSpectrum
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

open scoped BigOperators

private theorem fin_nonempty_of_probability_sum {s : ℕ} (q : Fin s → ℝ)
    (hqsum : ∑ i, q i = 1) : Nonempty (Fin s) := by
  cases s with
  | zero => simp at hqsum
  | succ s => exact ⟨0⟩

theorem weighted_log_le_log_of_sum_le {s : ℕ}
    (q a : Fin s → ℝ) (B : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1)
    (ha : ∀ i, 0 < a i) (hB : 0 < B)
    (hmean : ∑ i, q i * a i ≤ B) :
    ∑ i, q i * Real.log (a i) ≤ Real.log B := by
  have hterm (i : Fin s) :
      q i * (Real.log (a i) - Real.log B) ≤ q i * (a i / B - 1) := by
    simpa only [Real.log_div (ha i).ne' hB.ne'] using
      mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (ha i) hB)) (hq i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin s))) =>
    hterm i)
  have hsum' :
      (∑ i, q i * Real.log (a i)) - Real.log B ≤
        (∑ i, q i * a i) / B - 1 := by
    simpa only [mul_sub, ← mul_div_assoc, mul_one, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hqsum, one_mul, ← Finset.sum_div] using hsum
  have hdiv : (∑ i, q i * a i) / B ≤ 1 :=
    (div_le_iff₀ hB).2 (by simpa only [one_mul] using hmean)
  linarith

theorem weighted_geometric_mean_le_of_sum_le {s : ℕ}
    (q a : Fin s → ℝ) (B : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1)
    (ha : ∀ i, 0 < a i) (hB : 0 < B)
    (hmean : ∑ i, q i * a i ≤ B) :
    ∏ i, (a i) ^ (q i) ≤ B := by
  apply (Real.log_le_log_iff
    (Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (ha i) (q i))) hB).1
  calc
    Real.log (∏ i, (a i) ^ (q i)) = ∑ i, q i * Real.log (a i) := by
      rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (ha i) (q i)).ne')]
      exact Finset.sum_congr rfl (fun i _ => Real.log_rpow (ha i) (q i))
    _ ≤ Real.log B := weighted_log_le_log_of_sum_le q a B hq hqsum ha hB hmean

theorem tag_entropy_product_le {s : ℕ}
    (p : ℝ) (c q : Fin s → ℝ)
    (hp : 0 < p) (hc : ∀ i, 0 < c i)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) :
    (∏ i, (c i / (q i) ^ p) ^ (q i)) ≤
      (∑ i, (c i) ^ (1 / p)) ^ p := by
  classical
  let a : Fin s → ℝ := fun i => if q i = 0 then 1 else (c i) ^ (1 / p) / q i
  let B : ℝ := ∑ i, (c i) ^ (1 / p)
  have ha : ∀ i, 0 < a i := by
    intro i
    by_cases hi : q i = 0
    · simp [a, hi]
    · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
      simpa only [a, ite_eq_right hi] using
        div_pos (Real.rpow_pos_of_pos (hc i) (1 / p)) hqi
  have : Nonempty (Fin s) := fin_nonempty_of_probability_sum q hqsum
  have hB : 0 < B :=
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hc i) (1 / p))
      Finset.univ_nonempty
  have hmean : ∑ i, q i * a i ≤ B := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : q i = 0
    · simpa only [hi, zero_mul] using (Real.rpow_pos_of_pos (hc i) (1 / p)).le
    · have hcancel : q i * a i = (c i) ^ (1 / p) := by
        simp only [a, ite_eq_right hi]
        field_simp [hi]
      exact hcancel.le
  have hlog := weighted_log_le_log_of_sum_le q a B hq hqsum ha hB hmean
  have hfactor_pos (i : Fin s) : 0 < (c i / (q i) ^ p) ^ (q i) := by
    by_cases hi : q i = 0
    · simp only [hi, Real.rpow_zero, zero_lt_one]
    · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
      exact Real.rpow_pos_of_pos
        (div_pos (hc i) (Real.rpow_pos_of_pos hqi p)) (q i)
  have hfactor_log (i : Fin s) :
      Real.log ((c i / (q i) ^ p) ^ (q i)) = p * (q i * Real.log (a i)) := by
    by_cases hi : q i = 0
    · simp [hi]
    · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
      rw [Real.log_rpow (div_pos (hc i) (Real.rpow_pos_of_pos hqi p)),
        Real.log_div (hc i).ne' (Real.rpow_pos_of_pos hqi p).ne',
        Real.log_rpow hqi p]
      simp only [a, ite_eq_right hi]
      rw [Real.log_div (Real.rpow_pos_of_pos (hc i) (1 / p)).ne' hqi.ne',
        Real.log_rpow (hc i) (1 / p)]
      field_simp [hp.ne']
  apply (Real.log_le_log_iff
    (Finset.prod_pos (fun i _ => hfactor_pos i)) (Real.rpow_pos_of_pos hB p)).1
  change Real.log (∏ i, (c i / (q i) ^ p) ^ (q i)) ≤ Real.log (B ^ p)
  rw [Real.log_prod (fun i _ => (hfactor_pos i).ne'), Real.log_rpow hB p]
  calc
    (∑ i, Real.log ((c i / (q i) ^ p) ^ (q i))) =
        p * (∑ i, q i * Real.log (a i)) := by
      simp_rw [hfactor_log]
      exact (Finset.mul_sum _ _ _).symm
    _ ≤ p * Real.log B := mul_le_mul_of_nonneg_left hlog hp.le

theorem tag_entropy_product_le_of_bound {s : ℕ}
    (p x : ℝ) (c q : Fin s → ℝ)
    (hp : 0 < p) (hc : ∀ i, 0 < c i)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1)
    (hbound : (∑ i, (c i) ^ (1 / p)) ^ p ≤ x) :
    (∏ i, (c i / (q i) ^ p) ^ (q i)) ≤ x :=
  (tag_entropy_product_le p c q hp hc hq hqsum).trans hbound

theorem weighted_geometric_mean_le_of_pointwise {s : ℕ}
    (c q : Fin s → ℝ) (x : ℝ)
    (hc : ∀ i, 0 < c i) (hq : ∀ i, 0 ≤ q i)
    (hqsum : ∑ i, q i = 1) (hcx : ∀ i, c i ≤ x) :
    (∏ i, (c i) ^ (q i)) ≤ x := by
  have : Nonempty (Fin s) := fin_nonempty_of_probability_sum q hqsum
  obtain ⟨i⟩ := ‹Nonempty (Fin s)›
  have hx : 0 < x := (hc i).trans_le (hcx i)
  apply weighted_geometric_mean_le_of_sum_le q c x hq hqsum hc hx
  calc
    (∑ i, q i * c i) ≤ ∑ i, q i * x :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hcx i) (hq i))
    _ = x := by rw [← Finset.sum_mul, hqsum, one_mul]

theorem tag_entropy_product_zero_le {s : ℕ}
    (c q : Fin s → ℝ) (x : ℝ)
    (hc : ∀ i, 0 < c i) (hq : ∀ i, 0 ≤ q i)
    (hqsum : ∑ i, q i = 1) (hcx : ∀ i, c i ≤ x) :
    (∏ i, (c i / (q i) ^ (0 : ℝ)) ^ (q i)) ≤ x := by
  simpa only [Real.rpow_zero, div_one] using
    weighted_geometric_mean_le_of_pointwise c q x hc hq hqsum hcx

theorem tag_entropy_product_eq_exp {s : ℕ}
    (p : ℝ) (c q : Fin s → ℝ)
    (hc : ∀ i, 0 < c i) (hq : ∀ i, 0 ≤ q i) :
    (∏ i, (c i / (q i) ^ p) ^ (q i)) =
      Real.exp (p * (-(∑ i, q i * Real.log (q i)))) *
        (∏ i, (c i) ^ (q i)) := by
  have hfactor_pos (i : Fin s) : 0 < (c i / (q i) ^ p) ^ (q i) := by
    by_cases hi : q i = 0
    · simp only [hi, Real.rpow_zero, zero_lt_one]
    · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
      exact Real.rpow_pos_of_pos
        (div_pos (hc i) (Real.rpow_pos_of_pos hqi p)) (q i)
  have hfactor_log (i : Fin s) :
      Real.log ((c i / (q i) ^ p) ^ (q i)) =
        q i * Real.log (c i) - p * (q i * Real.log (q i)) := by
    by_cases hi : q i = 0
    · simp [hi]
    · have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
      rw [Real.log_rpow (div_pos (hc i) (Real.rpow_pos_of_pos hqi p)),
        Real.log_div (hc i).ne' (Real.rpow_pos_of_pos hqi p).ne',
        Real.log_rpow hqi p]
      ring
  have hcprod : 0 < ∏ i, (c i) ^ (q i) :=
    Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (hc i) (q i))
  refine Real.log_injOn_pos ?_ ?_ ?_
  · apply Set.mem_Ioi.mpr
    exact Finset.prod_pos (fun i _ => hfactor_pos i)
  · exact mul_pos (Real.exp_pos _) hcprod
  calc
    Real.log (∏ i, (c i / (q i) ^ p) ^ (q i)) =
        ∑ i, (q i * Real.log (c i) - p * (q i * Real.log (q i))) := by
      rw [Real.log_prod (fun i _ => (hfactor_pos i).ne')]
      exact Finset.sum_congr rfl (fun i _ => hfactor_log i)
    _ = p * (-(∑ i, q i * Real.log (q i))) +
        ∑ i, q i * Real.log (c i) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    _ = Real.log (Real.exp (p * (-(∑ i, q i * Real.log (q i)))) *
        (∏ i, (c i) ^ (q i))) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hcprod.ne', Real.log_exp,
        Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hc i) (q i)).ne')]
      congr 1
      exact (Finset.sum_congr rfl (fun i _ => Real.log_rpow (hc i) (q i))).symm

theorem tag_entropy_exp_le {s : ℕ}
    (p : ℝ) (c q : Fin s → ℝ)
    (hp : 0 < p) (hc : ∀ i, 0 < c i)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) :
    Real.exp (p * (-(∑ i, q i * Real.log (q i)))) *
        (∏ i, (c i) ^ (q i)) ≤ (∑ i, (c i) ^ (1 / p)) ^ p := by
  rw [← tag_entropy_product_eq_exp p c q hc hq]
  exact tag_entropy_product_le p c q hp hc hq hqsum

theorem tag_entropy_exp_le_of_bound {s : ℕ}
    (p x : ℝ) (c q : Fin s → ℝ)
    (hp : 0 < p) (hc : ∀ i, 0 < c i)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1)
    (hbound : (∑ i, (c i) ^ (1 / p)) ^ p ≤ x) :
    Real.exp (p * (-(∑ i, q i * Real.log (q i)))) *
        (∏ i, (c i) ^ (q i)) ≤ x :=
  (tag_entropy_exp_le p c q hp hc hq hqsum).trans hbound

theorem tag_entropy_exp_zero_le {s : ℕ}
    (c q : Fin s → ℝ) (x : ℝ)
    (hc : ∀ i, 0 < c i) (hq : ∀ i, 0 ≤ q i)
    (hqsum : ∑ i, q i = 1) (hcx : ∀ i, c i ≤ x) :
    Real.exp ((0 : ℝ) * (-(∑ i, q i * Real.log (q i)))) *
        (∏ i, (c i) ^ (q i)) ≤ x := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using
    weighted_geometric_mean_le_of_pointwise c q x hc hq hqsum hcx

end OAI.LinearAlgebra.TensorSpectrum
end

section

noncomputable section

open scoped BigOperators

namespace OAI.LinearAlgebra.TensorSpectrum.TagWords

abbrev Word (s N : ℕ) := Fin N → Fin s

abbrev CountVector (s N : ℕ) := Fin s → Fin (N + 1)

def occurrences {s N : ℕ} (w : Word s N) (i : Fin s) : ℕ :=
  (Finset.univ.filter (fun j => w j = i)).card

theorem occurrences_le {s N : ℕ} (w : Word s N) (i : Fin s) :
    occurrences w i ≤ N := by
  simpa [occurrences] using
    (Finset.card_le_card (Finset.filter_subset (fun j => w j = i) Finset.univ))

def countVector {s N : ℕ} (w : Word s N) : CountVector s N :=
  fun i => ⟨occurrences w i, Nat.lt_succ_of_le (occurrences_le w i)⟩

@[simp] theorem countVector_val {s N : ℕ} (w : Word s N) (i : Fin s) :
    (countVector w i).val = occurrences w i := rfl

@[simp] theorem card_countVector (s N : ℕ) :
    Fintype.card (CountVector s N) = (N + 1) ^ s := by
  simp [CountVector]

theorem sum_occurrences {s N : ℕ} (w : Word s N) :
    ∑ i, occurrences w i = N := by
  simpa [occurrences] using
    (Finset.sum_fiberwise' Finset.univ w (fun _ : Fin s => (1 : ℕ)))

def fiber {s N : ℕ} (c : CountVector s N) : Finset (Word s N) :=
  Finset.univ.filter (fun w => countVector w = c)

@[simp] theorem mem_fiber {s N : ℕ} (w : Word s N) (c : CountVector s N) :
    w ∈ fiber c ↔ countVector w = c := by
  simp [fiber]

theorem disjoint_fiber {s N : ℕ} {c d : CountVector s N} (h : c ≠ d) :
    Disjoint (fiber c) (fiber d) := by
  apply Finset.disjoint_left.mpr
  intro w hc hd
  exact h (((mem_fiber w c).mp hc).symm.trans ((mem_fiber w d).mp hd))

section Weights

variable {R : Type*} [CommMonoid R] {s N : ℕ}

def wordWeight (a : Fin s → R) (w : Word s N) : R :=
  ∏ j, a (w j)

def countWeight (a : Fin s → R) (c : CountVector s N) : R :=
  ∏ i, a i ^ (c i).val

theorem wordWeight_eq_countWeight (a : Fin s → R) (w : Word s N) :
    wordWeight a w = countWeight a (countVector w) := by
  classical
  simpa [wordWeight, countWeight, countVector, occurrences] using
    (Finset.prod_fiberwise' Finset.univ w a).symm

theorem wordWeight_eq_of_mem_fiber (a : Fin s → R)
    {c : CountVector s N} {w : Word s N} (hw : w ∈ fiber c) :
    wordWeight a w = countWeight a c := by
  rw [wordWeight_eq_countWeight, (mem_fiber w c).mp hw]

end Weights

section Mass

variable {R : Type*} [CommSemiring R] {s N : ℕ}

def fiberMass (a : Fin s → R) (c : CountVector s N) : R :=
  (fiber c).card * countWeight a c

theorem sum_fiber_wordWeight (a : Fin s → R) (c : CountVector s N) :
    ∑ w ∈ fiber c, wordWeight a w = fiberMass a c := by
  calc
    ∑ w ∈ fiber c, wordWeight a w = ∑ _w ∈ fiber c, countWeight a c := by
      apply Finset.sum_congr rfl
      intro w hw
      exact wordWeight_eq_of_mem_fiber a hw
    _ = fiberMass a c := by simp [fiberMass]

theorem sum_wordWeight (a : Fin s → R) :
    ∑ w : Word s N, wordWeight a w = (∑ i, a i) ^ N := by
  exact (Fintype.sum_pow a N).symm

theorem sum_fiberMass (a : Fin s → R) :
    ∑ c : CountVector s N, fiberMass a c = (∑ i, a i) ^ N := by
  calc
    ∑ c : CountVector s N, fiberMass a c =
        ∑ c : CountVector s N, ∑ w ∈ fiber c, wordWeight a w := by
      apply Finset.sum_congr rfl
      intro c hc
      exact (sum_fiber_wordWeight a c).symm
    _ = ∑ w : Word s N, wordWeight a w := by
      exact Finset.sum_fiberwise Finset.univ countVector (wordWeight a)
    _ = (∑ i, a i) ^ N := sum_wordWeight a

end Mass

theorem exists_fiberMass_ge_average {s N : ℕ} (a : Fin s → ℝ) :
    ∃ c : CountVector s N,
      (∑ i, a i) ^ N / ((N : ℝ) + 1) ^ s ≤ fiberMass a c := by
  classical
  have hd : ((N : ℝ) + 1) ^ s ≠ 0 := by positivity
  have hsum :
      (∑ _c : CountVector s N, (∑ i, a i) ^ N / ((N : ℝ) + 1) ^ s) =
        (∑ i, a i) ^ N := by
    simp only [Finset.sum_const, Finset.card_univ, card_countVector, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel₀ _ hd
  obtain ⟨c, hc, hbound⟩ := Finset.exists_le_of_sum_le
    (s := Finset.univ) Finset.univ_nonempty
    (f := fun _c : CountVector s N => (∑ i, a i) ^ N / ((N : ℝ) + 1) ^ s)
    (g := fiberMass a) (by rw [hsum, sum_fiberMass])
  exact ⟨c, hbound⟩

theorem exists_nonempty_fiberMass_ge_average {s N : ℕ} (a : Fin s → ℝ)
    (ha : 0 < ∑ i, a i) :
    ∃ c : CountVector s N, (fiber c).Nonempty ∧
      (∑ i, a i) ^ N / ((N : ℝ) + 1) ^ s ≤ fiberMass a c := by
  obtain ⟨c, hc⟩ := exists_fiberMass_ge_average (N := N) a
  have hmass : 0 < fiberMass a c :=
    lt_of_lt_of_le (div_pos (pow_pos ha N) (by positivity)) hc
  have hcard : (fiber c).card ≠ 0 := by
    intro hzero
    simp [fiberMass, hzero] at hmass
  exact ⟨c, Finset.card_pos.mp (Nat.pos_of_ne_zero hcard), hc⟩

end OAI.LinearAlgebra.TensorSpectrum.TagWords
end
end

section

noncomputable section

open scoped BigOperators

namespace OAI.LinearAlgebra.TensorSpectrum

theorem finset_prod_rpow_nonneg {ι : Type*} (t : Finset ι) (a : ι → ℝ)
    (p : ℝ) (ha : ∀ i ∈ t, 0 ≤ a i) :
    (∏ i ∈ t, a i) ^ p = ∏ i ∈ t, (a i) ^ p := by
  classical
  revert ha
  induction t using Finset.induction_on with
  | empty => intro ha; simp
  | @insert i t hi ih =>
      intro ha
      have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i t)
      have hat : ∀ j ∈ t, 0 ≤ a j :=
        fun j hj => ha j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        Real.mul_rpow hai (Finset.prod_nonneg hat), ih hat]

theorem countWeight_rpow {s N : ℕ} (a : Fin s → ℝ)
    (ha : ∀ i, 0 ≤ a i) (v : TagWords.CountVector s N) (p : ℝ) :
    (TagWords.countWeight a v) ^ p =
      TagWords.countWeight (fun i => (a i) ^ p) v := by
  classical
  unfold TagWords.countWeight
  rw [finset_prod_rpow_nonneg Finset.univ _ p
    (fun i _ => pow_nonneg (ha i) (v i).val)]
  apply Finset.prod_congr rfl
  intro i _
  exact (Real.rpow_pow_comm (ha i) p (v i).val).symm

theorem tag_optimized_of_fiber_bounds
    {s : ℕ} (hs : 0 < s) (p : ℝ) (hp : 0 < p)
    (c : Fin s → ℝ) (hc : ∀ i, 0 < c i) (x : ℝ) (hx : 0 ≤ x)
    (hfinite : ∀ N : ℕ, 1 ≤ N → ∀ v : TagWords.CountVector s N,
      0 < (TagWords.fiber v).card →
      ((TagWords.fiber v).card : ℝ) ^ p * TagWords.countWeight c v ≤
        5 * x ^ N) :
    (∑ i, (c i) ^ (1 / p)) ^ p ≤ x := by
  classical
  let a : Fin s → ℝ := fun i => (c i) ^ (1 / p)
  have ha : ∀ i, 0 < a i := fun i => Real.rpow_pos_of_pos (hc i) _
  have haroot : ∀ i, (a i) ^ p = c i := by
    intro i
    simpa only [a, one_div] using Real.rpow_inv_rpow (hc i).le hp.ne'
  have hasum : 0 < ∑ i, a i := by
    let i₀ : Fin s := ⟨0, hs⟩
    exact (ha i₀).trans_le
      (Finset.single_le_sum (fun i _ => (ha i).le) (Finset.mem_univ i₀))
  apply le_of_pow_le_polynomial_mul_pow x ((∑ i, a i) ^ p) 5 ((s : ℝ) * p)
    hx (Real.rpow_nonneg hasum.le _) (by norm_num) (by positivity)
  intro N hN
  obtain ⟨v, hv, havg⟩ :=
    TagWords.exists_nonempty_fiberMass_ge_average (N := N) a hasum
  have hcount : 0 ≤ TagWords.countWeight a v :=
    Finset.prod_nonneg (fun i _ => pow_nonneg (ha i).le (v i).val)
  have hmass : 0 ≤ TagWords.fiberMass a v :=
    mul_nonneg (Nat.cast_nonneg _) hcount
  have hraw : (∑ i, a i) ^ N ≤
      ((N : ℝ) + 1) ^ s * TagWords.fiberMass a v := by
    have hden : 0 < ((N : ℝ) + 1) ^ s := by positivity
    simpa only [mul_comm] using (div_le_iff₀ hden).mp havg
  have hmasspow : (TagWords.fiberMass a v) ^ p =
      ((TagWords.fiber v).card : ℝ) ^ p * TagWords.countWeight c v := by
    unfold TagWords.fiberMass
    rw [Real.mul_rpow (Nat.cast_nonneg _) hcount,
      countWeight_rpow a (fun i => (ha i).le) v p]
    simp_rw [haroot]
  have hbound : (TagWords.fiberMass a v) ^ p ≤ 5 * x ^ N := by
    rw [hmasspow]
    exact hfinite N hN v (Finset.card_pos.mpr hv)
  have hraise := Real.rpow_le_rpow (pow_nonneg hasum.le N) hraw hp.le
  have hdenpow : (((N : ℝ) + 1) ^ s) ^ p =
      ((N : ℝ) + 1) ^ ((s : ℝ) * p) :=
    (Real.rpow_natCast_mul (by positivity) s p).symm
  calc
    ((∑ i, a i) ^ p) ^ N = ((∑ i, a i) ^ N) ^ p :=
      Real.rpow_pow_comm hasum.le p N
    _ ≤ (((N : ℝ) + 1) ^ s * TagWords.fiberMass a v) ^ p := hraise
    _ = ((N : ℝ) + 1) ^ ((s : ℝ) * p) * (TagWords.fiberMass a v) ^ p := by
      rw [Real.mul_rpow (by positivity) hmass, hdenpow]
    _ ≤ ((N : ℝ) + 1) ^ ((s : ℝ) * p) * (5 * x ^ N) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (by positivity) _)
    _ = 5 * ((N : ℝ) + 1) ^ ((s : ℝ) * p) * x ^ N := by ring

end OAI.LinearAlgebra.TensorSpectrum
end
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

noncomputable def growthFactor : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 + 1 / (3 * ((n : ℝ) + 1))) * growthFactor n

theorem growthFactor_pos (n : ℕ) : 0 < growthFactor n := by
  induction n with
  | zero => norm_num [growthFactor]
  | succ n ih =>
      rw [growthFactor]
      positivity

theorem growthFactor_cube (n : ℕ) : (n : ℝ) + 1 ≤ growthFactor n ^ 3 := by
  induction n with
  | zero => norm_num [growthFactor]
  | succ n ih =>
      let a : ℝ := (n : ℝ) + 1
      let u : ℝ := 1 / (3 * a)
      have ha : 0 < a := by dsimp [a]; positivity
      have hu : 0 ≤ u := by dsimp [u]; positivity
      have hau : 3 * a * u = 1 := by
        dsimp [u]
        field_simp
      have hstep : a + 1 ≤ (1 + u) ^ 3 * a := by
        have h₂ : 0 ≤ a * u ^ 2 := mul_nonneg ha.le (sq_nonneg u)
        have h₃ : 0 ≤ a * u ^ 3 := mul_nonneg ha.le (pow_nonneg hu 3)
        nlinarith
      have ih' : a ≤ growthFactor n ^ 3 := ih
      have hfactor : 0 ≤ (1 + u) ^ 3 := by positivity
      have hmul := mul_le_mul_of_nonneg_left ih' hfactor
      change ((n + 1 : ℕ) : ℝ) + 1 ≤
        ((1 + 1 / (3 * ((n : ℝ) + 1))) * growthFactor n) ^ 3
      rw [mul_pow]
      push_cast
      exact hstep.trans hmul

theorem diagonal_lower_bounds
    (D g : ℕ → ℝ)
    (hD : D 1 = 1) (hg : g 1 = 1)
    (hupper : ∀ a : ℕ, 1 ≤ a →
      D a ≤ ((3 * (a : ℝ) - 1) / 2) * g a)
    (hstep : ∀ a : ℕ, 1 ≤ a →
      D a + g a + g (a + 1) ≤ D (a + 1))
    (n : ℕ) :
    growthFactor n ≤ g (n + 1) ∧
      ((3 * ((n : ℝ) + 1) - 1) / 2) * growthFactor n ≤ D (n + 1) := by
  induction n with
  | zero => norm_num [growthFactor, hD, hg]
  | succ n ih =>
      let a : ℝ := (n : ℝ) + 1
      let u : ℝ := 1 / (3 * a)
      let G : ℝ := growthFactor n
      have ha : 0 < a := by dsimp [a]; positivity
      have hden : 3 * a ≠ 0 := ne_of_gt (by positivity)
      have hupper' := hupper (n + 1 + 1) (by omega)
      have hstep' := hstep (n + 1) (by omega)
      have hgprev : G ≤ g (n + 1) := ih.1
      have hDprev : ((3 * a - 1) / 2) * G ≤ D (n + 1) := ih.2
      have hupper'' : D (n + 1 + 1) ≤
          ((3 * (a + 1) - 1) / 2) * g (n + 1 + 1) := by
        simpa [a, Nat.cast_add, Nat.cast_one] using hupper'
      have hidentity : 3 * a * ((1 + u) * G) = (3 * a + 1) * G := by
        dsimp [u]
        field_simp
      have hgnext : (1 + u) * G ≤ g (n + 1 + 1) := by
        apply (mul_le_mul_iff_right₀ (show 0 < 3 * a by positivity)).mp
        rw [hidentity]
        nlinarith [hupper'', hstep', hgprev, hDprev]
      have hDidentity :
          ((3 * (a + 1) - 1) / 2) * ((1 + u) * G) =
            ((3 * a - 1) / 2) * G + G + (1 + u) * G := by
        dsimp [u]
        field_simp; ring
      have hDnext : ((3 * (a + 1) - 1) / 2) * ((1 + u) * G) ≤
          D (n + 1 + 1) := by
        rw [hDidentity]
        exact (add_le_add (add_le_add hDprev hgprev) hgnext).trans hstep'
      constructor
      · simpa [growthFactor, a, u, G] using hgnext
      · simpa [growthFactor, a, u, G, Nat.cast_add, Nat.cast_one] using hDnext

theorem diagonalCubicGrowth
    (D g : ℕ → ℝ)
    (hD : D 1 = 1) (hg : g 1 = 1)
    (_hgnonneg : ∀ a : ℕ, 1 ≤ a → 0 ≤ g a)
    (hupper : ∀ a : ℕ, 1 ≤ a →
      D a ≤ ((3 * (a : ℝ) - 1) / 2) * g a)
    (hstep : ∀ a : ℕ, 1 ≤ a →
      D a + g a + g (a + 1) ≤ D (a + 1)) :
    ∀ a : ℕ, 1 ≤ a → (a : ℝ) ^ 4 ≤ (D a) ^ 3 := by
  intro a ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hlow := (diagonal_lower_bounds D g hD hg hupper hstep n).2
  have hG : 0 ≤ growthFactor n := (growthFactor_pos n).le
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcoef : (n : ℝ) + 1 ≤ (3 * ((n : ℝ) + 1) - 1) / 2 := by
    linarith
  have hprod : ((n : ℝ) + 1) * growthFactor n ≤ D (n + 1) :=
    (mul_le_mul_of_nonneg_right hcoef hG).trans hlow
  have hprodnonneg : 0 ≤ ((n : ℝ) + 1) * growthFactor n := by positivity
  have hcube := pow_le_pow_left₀ hprodnonneg hprod 3
  have hGc := growthFactor_cube n
  have hmult := mul_le_mul_of_nonneg_left hGc
    (show 0 ≤ ((n : ℝ) + 1) ^ 3 by positivity)
  push_cast
  calc
    ((n : ℝ) + 1) ^ 4 = ((n : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) := by ring
    _ ≤ ((n : ℝ) + 1) ^ 3 * growthFactor n ^ 3 := hmult
    _ = (((n : ℝ) + 1) * growthFactor n) ^ 3 := (mul_pow _ _ _).symm
    _ ≤ (D (n + 1)) ^ 3 := hcube

end OAI.LinearAlgebra.TensorSpectrum
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

def rowDifference (x : ℕ → ℝ) (n : ℕ) : ℝ := x (n + 1) - x n

theorem row_secant_bounds
    (x : ℕ → ℝ) (hdec : Antitone (rowDifference x)) (n k : ℕ) :
    x (n + k) ≤ x n + (k : ℝ) * rowDifference x n ∧
      x n + (k : ℝ) * rowDifference x (n + k) ≤ x (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hdn := hdec (show n ≤ n + k by omega)
      have hdk := hdec (show n + k ≤ n + (k + 1) by omega)
      have hscaled := mul_le_mul_of_nonneg_left hdk (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      have hdelta : x (n + (k + 1)) = x (n + k) + rowDifference x (n + k) := by
        dsimp [rowDifference]
        simp only [Nat.add_assoc]
        ring
      constructor
      · push_cast
        linarith [ih.1]
      · push_cast
        linarith [ih.2]

theorem row_local_bound
    (x : ℕ → ℝ) (a : ℕ)
    (hdec : Antitone (rowDifference x))
    (htrip : ∀ n : ℕ, 3 * x n ≤ x (3 * n + a + 1))
    (n : ℕ) :
    x n ≤ ((n : ℝ) + ((a : ℝ) + 1) / 2) * rowDifference x n := by
  have hsec := (row_secant_bounds x hdec n (2 * n + a + 1)).1
  have hindex : n + (2 * n + a + 1) = 3 * n + a + 1 := by omega
  rw [hindex] at hsec
  push_cast at hsec
  have ht := htrip n
  nlinarith

theorem row_bound_by_every_increment
    (x : ℕ → ℝ) (a : ℕ)
    (hdec : Antitone (rowDifference x))
    (htrip : ∀ n : ℕ, 3 * x n ≤ x (3 * n + a + 1))
    (n m : ℕ) :
    x n ≤ ((n : ℝ) + ((a : ℝ) + 1) / 2) * rowDifference x m := by
  rcases le_total n m with hnm | hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hlo := (row_secant_bounds x hdec n k).2
    have hup := row_local_bound x a hdec htrip (n + k)
    push_cast at hup
    linarith
  · have hd := hdec hmn
    have hc : 0 ≤ (n : ℝ) + ((a : ℝ) + 1) / 2 := by positivity
    exact (row_local_bound x a hdec htrip n).trans
      (mul_le_mul_of_nonneg_left hd hc)

noncomputable def rowSlope (x : ℕ → ℝ) : ℝ := sInf (Set.range (rowDifference x))

theorem row_slope_properties
    (x : ℕ → ℝ) (a : ℕ)
    (hpos : ∀ n : ℕ, 0 < x n)
    (hdec : Antitone (rowDifference x))
    (htrip : ∀ n : ℕ, 3 * x n ≤ x (3 * n + a + 1)) :
    0 ≤ rowSlope x ∧
      (∀ n : ℕ, rowSlope x ≤ rowDifference x n) ∧
      (∀ n : ℕ, x n ≤ ((n : ℝ) + ((a : ℝ) + 1) / 2) * rowSlope x) := by
  have hdnonneg : ∀ n : ℕ, 0 ≤ rowDifference x n := by
    intro n
    have hlocal := row_local_bound x a hdec htrip n
    have hc : 0 ≤ (n : ℝ) + ((a : ℝ) + 1) / 2 := by positivity
    by_contra! hneg
    have hm := mul_nonpos_of_nonneg_of_nonpos hc hneg.le
    linarith [hpos n]
  have hne : (Set.range (rowDifference x)).Nonempty := ⟨rowDifference x 0, 0, rfl⟩
  have hbounded : BddBelow (Set.range (rowDifference x)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨n, rfl⟩
    exact hdnonneg n
  refine ⟨?_, ?_, ?_⟩
  · apply le_csInf hne
    rintro y ⟨n, rfl⟩
    exact hdnonneg n
  · intro n
    exact csInf_le hbounded ⟨n, rfl⟩
  · intro n
    have hc : 0 < (n : ℝ) + ((a : ℝ) + 1) / 2 := by positivity
    have hratio : x n / ((n : ℝ) + ((a : ℝ) + 1) / 2) ≤ rowSlope x := by
      apply le_csInf hne
      rintro y ⟨m, rfl⟩
      apply (div_le_iff₀ hc).mpr
      simpa [mul_comm] using row_bound_by_every_increment x a hdec htrip n m
    have hout := (div_le_iff₀ hc).mp hratio
    simpa [mul_comm] using hout

end OAI.LinearAlgebra.TensorSpectrum
end

section

namespace OAI.LinearAlgebra.TensorSpectrum.Separation

theorem dvd_iff_eq_zero_of_bounds (N x : ℤ) (hN : 0 < N)
    (hlo : -N < x) (hhi : x < N) : (N ∣ x ↔ x = 0) := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hzero : k = 0
    · simp [hzero] at hk
      exact hk
    · rcases lt_or_gt_of_ne hzero with hneg | hpos
      · have hmul := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hN.le
        nlinarith
      · have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hN.le
        nlinarith
  · rintro rfl
    exact dvd_zero N

theorem projection_does_not_wrap
    (M h g u v : ℤ)
    (hM : 1 ≤ M) (hh0 : 1 ≤ h) (hhM : h ≤ M)
    (hg0 : 1 ≤ g) (hgM : g ≤ M)
    (hu0 : 1 ≤ u) (huM : u ≤ M)
    (hv0 : 1 ≤ v) (hvM : v ≤ M) :
    ((5 * M ∣ u - v + 2 * (g - h)) ↔ u - v + 2 * (g - h) = 0) := by
  exact dvd_iff_eq_zero_of_bounds (5 * M) (u - v + 2 * (g - h))
    (by omega) (by omega) (by omega)

theorem projection_does_not_wrap_fin {M : ℕ} (h g u v : Fin M) :
    ((5 * (M : ℤ) ∣ (u.val : ℤ) - v.val + 2 * ((g.val : ℤ) - h.val)) ↔
      (u.val : ℤ) - v.val + 2 * ((g.val : ℤ) - h.val) = 0) := by
  have hh := h.isLt
  have hg := g.isLt
  have hu := u.isLt
  have hv := v.isLt
  exact dvd_iff_eq_zero_of_bounds (5 * (M : ℤ))
    ((u.val : ℤ) - v.val + 2 * ((g.val : ℤ) - h.val))
    (by omega) (by omega) (by omega)

theorem projected_square_weight
    (h g u v : ℤ) (hphase : u - v + 2 * (g - h) = 0) :
    g ^ 2 + h * u - h ^ 2 - h * v = (g - h) ^ 2 ∧
    0 ≤ g ^ 2 + h * u - h ^ 2 - h * v ∧
    (g ^ 2 + h * u - h ^ 2 - h * v = 0 ↔ g = h ∧ u = v) := by
  have hweight : g ^ 2 + h * u - h ^ 2 - h * v = (g - h) ^ 2 := by
    calc
      g ^ 2 + h * u - h ^ 2 - h * v =
          (g - h) ^ 2 + h * (u - v + 2 * (g - h)) := by ring
      _ = (g - h) ^ 2 := by rw [hphase]; ring
  refine ⟨hweight, ?_, ?_⟩
  · rw [hweight]
    exact sq_nonneg _
  · rw [hweight]
    constructor
    · intro hz
      have hdiff : g - h = 0 := sq_eq_zero_iff.mp hz
      constructor <;> omega
    · rintro ⟨rfl, rfl⟩
      simp

def squareExponent {M : ℕ} (g h : Fin M) : ℕ :=
  Int.toNat (((g.val : ℤ) - h.val) ^ 2)

theorem squareExponent_eq_zero_iff {M : ℕ} (g h : Fin M) :
    squareExponent g h = 0 ↔ g = h := by
  constructor
  · intro he
    have hnonneg : 0 ≤ ((g.val : ℤ) - h.val) ^ 2 := sq_nonneg _
    have hz : ((g.val : ℤ) - h.val) ^ 2 = 0 := by
      unfold squareExponent at he
      omega
    have hdiff : (g.val : ℤ) - h.val = 0 := sq_eq_zero_iff.mp hz
    apply Fin.ext
    omega
  · rintro rfl
    simp [squareExponent]

theorem squareExponent_le {M : ℕ} (g h : Fin M) :
    squareExponent g h ≤ (M - 1) ^ 2 := by
  have hg := g.isLt
  have hh := h.isLt
  have hlow : -((M - 1 : ℕ) : ℤ) ≤ (g.val : ℤ) - h.val := by omega
  have hhigh : (g.val : ℤ) - h.val ≤ ((M - 1 : ℕ) : ℤ) := by omega
  have hprod :
      0 ≤ (((M - 1 : ℕ) : ℤ) - ((g.val : ℤ) - h.val)) *
        (((M - 1 : ℕ) : ℤ) + ((g.val : ℤ) - h.val)) :=
    mul_nonneg (by omega) (by omega)
  have hsq : ((g.val : ℤ) - h.val) ^ 2 ≤ (((M - 1 : ℕ) : ℤ)) ^ 2 := by
    nlinarith
  have hcast : ((g.val : ℤ) - h.val) ^ 2 ≤ (((M - 1) ^ 2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow] using hsq
  unfold squareExponent
  omega

end OAI.LinearAlgebra.TensorSpectrum.Separation
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

variable {S : Type*} [CommSemiring S] [PartialOrder S]

def StableEquality (a b : S) : Prop := ∃ c : S, a + c = b + c

omit [PartialOrder S] in
theorem StableEquality.refl (a : S) : StableEquality a a := ⟨0, rfl⟩

omit [PartialOrder S] in
theorem StableEquality.symm {a b : S} (h : StableEquality a b) :
    StableEquality b a := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

omit [PartialOrder S] in
theorem StableEquality.trans {a b c : S}
    (hab : StableEquality a b) (hbc : StableEquality b c) :
    StableEquality a c := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hbc
  refine ⟨u + v, ?_⟩
  calc
    a + (u + v) = (a + u) + v := by ring
    _ = (b + u) + v := by rw [hu]
    _ = (b + v) + u := by ring
    _ = (c + v) + u := by rw [hv]
    _ = c + (u + v) := by ring

omit [PartialOrder S] in
theorem StableEquality.add {a b c d : S}
    (hab : StableEquality a b) (hcd : StableEquality c d) :
    StableEquality (a + c) (b + d) := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hcd
  refine ⟨u + v, ?_⟩
  calc
    a + c + (u + v) = (a + u) + (c + v) := by ring
    _ = (b + u) + (d + v) := by rw [hu, hv]
    _ = b + d + (u + v) := by ring

theorem stable_certificate_to_catalyst
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    {m k : ℕ} {T s x y : S} (hxy : x ≤ y)
    (hstable : StableEquality ((m : S) + y + T * s) (x + (k : S) * s)) :
    ∃ D : S, D + (m : S) + T * s ≤ D + (k : S) * s := by
  obtain ⟨c, hc⟩ := hstable
  refine ⟨y + c, ?_⟩
  calc
    y + c + (m : S) + T * s = ((m : S) + y + T * s) + c := by ring
    _ = (x + (k : S) * s) + c := hc
    _ = x + ((k : S) * s + c) := by ring
    _ ≤ y + ((k : S) * s + c) := hadd _ _ _ hxy
    _ = y + c + (k : S) * s := by ring

omit [PartialOrder S] in
theorem additiveMap_natCast (F : S →+ ℕ) (hF : F 1 = 1) (n : ℕ) :
    F (n : S) = n := by
  induction n with
  | zero => simp only [Nat.cast_zero, F.map_zero]
  | succ n ih => rw [Nat.cast_succ, F.map_add, ih, hF]

theorem catalyst_nonzero (F : S →+ ℕ) (hF : F 1 = 1) (hmono : Monotone F)
    {D T s : S} {m k : ℕ} (hm : 0 < m)
    (h : D + (m : S) + T * s ≤ D + (k : S) * s) : s ≠ 0 := by
  intro hs
  subst s
  have h' := hmono h
  simp only [mul_zero, add_zero, F.map_add, additiveMap_natCast F hF] at h'
  omega

theorem catalyst_additive_iteration
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    {D T s : S} {m k : ℕ}
    (h : D + (m : S) + T * s ≤ D + (k : S) * s) (n : ℕ) :
    D + (n : S) * (m : S) + (n : S) * (T * s) ≤
      D + (n : S) * ((k : S) * s) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ n ih =>
    rw [Nat.cast_succ]
    calc
      D + ((n : S) + 1) * (m : S) + ((n : S) + 1) * (T * s) =
          (D + (m : S) + T * s) + ((n : S) * (m : S) + (n : S) * (T * s)) := by ring
      _ ≤ (D + (k : S) * s) + ((n : S) * (m : S) + (n : S) * (T * s)) :=
        hadd _ _ _ h
      _ = (D + (n : S) * (m : S) + (n : S) * (T * s)) + (k : S) * s := by ring
      _ ≤ (D + (n : S) * ((k : S) * s)) + (k : S) * s := hadd _ _ _ ih
      _ = D + ((n : S) + 1) * ((k : S) * s) := by ring

theorem catalyst_absorbed_comparison
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : S, 0 ≤ a)
    {D T s : S} {m k r : ℕ} (hD : D ≤ (r : S)) (hs : 1 ≤ s)
    (h : D + (m : S) + T * s ≤ D + (k : S) * s) (n : ℕ) :
    (n : S) * T * s ≤ ((n * k + r : ℕ) : S) * s := by
  have hDs : D ≤ (r : S) * s :=
    hD.trans (by simpa only [mul_one] using hmul 1 s (r : S) hs)
  calc
    (n : S) * T * s = 0 + ((n : S) * (T * s)) := by ring
    _ ≤ (D + (n : S) * (m : S)) + ((n : S) * (T * s)) :=
      hadd _ _ _ (hzero _)
    _ ≤ D + (n : S) * ((k : S) * s) := catalyst_additive_iteration hadd h n
    _ ≤ (r : S) * s + (n : S) * ((k : S) * s) := hadd _ _ _ hDs
    _ = ((n * k + r : ℕ) : S) * s := by rw [Nat.cast_add, Nat.cast_mul]; ring

theorem catalytic_power_iteration
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    {a b s : S} (h : b * s ≤ a * s) (j : ℕ) :
    b ^ j * s ≤ a ^ j * s := by
  induction j with
  | zero => simp only [pow_zero, one_mul, le_refl]
  | succ j ih =>
    calc
      b ^ (j + 1) * s = b ^ j * (b * s) := by ring
      _ ≤ b ^ j * (a * s) := hmul _ _ _ h
      _ = a * (b ^ j * s) := by ring
      _ ≤ a * (a ^ j * s) := hmul _ _ _ ih
      _ = a ^ (j + 1) * s := by ring

end OAI.LinearAlgebra.TensorSpectrum
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommSemiring S] [PartialOrder S]

def stateSet (T : S) (k : ℕ) : Set (S → ℝ) :=
  {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
    Monotone f ∧ ∀ s, (k : ℝ) * f s ≤ f (T * s)}

inductive StateConstraint (S : Type*) [CommSemiring S] [PartialOrder S] where
  | zero
  | one
  | add (x y : S)
  | order (x y : S) (h : x ≤ y)
  | detect (s : S)

def StateConstraint.Holds (T : S) (k : ℕ) (f : S → ℝ) :
    StateConstraint S → Prop
  | .zero => f 0 = 0
  | .one => f 1 = 1
  | .add x y => f (x + y) = f x + f y
  | .order x y _ => f x ≤ f y
  | .detect s => (k : ℝ) * f s ≤ f (T * s)

theorem mem_stateSet_iff (T : S) (k : ℕ) (f : S → ℝ) :
    f ∈ stateSet T k ↔ ∀ c : StateConstraint S, c.Holds T k f := by
  constructor
  · rintro ⟨hzero, hone, hadd, hmono, hdetect⟩ c
    cases c with
    | zero => exact hzero
    | one => exact hone
    | add x y => exact hadd x y
    | order x y h => exact hmono h
    | detect s => exact hdetect s
  · intro h
    exact ⟨h .zero, h .one, fun x y => h (.add x y),
      fun _ _ hxy => h (.order _ _ hxy), fun s => h (.detect s)⟩

theorem StateConstraint.isClosed (T : S) (k : ℕ) (c : StateConstraint S) :
    IsClosed {f : S → ℝ | c.Holds T k f} := by
  cases c with
  | zero => exact isClosed_eq (continuous_apply 0) continuous_const
  | one => exact isClosed_eq (continuous_apply 1) continuous_const
  | add x y =>
    exact isClosed_eq (continuous_apply (x + y))
      ((continuous_apply x).add (continuous_apply y))
  | order x y _ => exact isClosed_le (continuous_apply x) (continuous_apply y)
  | detect s =>
    exact isClosed_le (continuous_const.mul (continuous_apply s))
      (continuous_apply (T * s))

theorem stateSet_isClosed (T : S) (k : ℕ) : IsClosed (stateSet T k) := by
  have heq : stateSet T k = ⋂ c : StateConstraint S, {f | c.Holds T k f} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq, mem_stateSet_iff]
  rw [heq]
  exact isClosed_iInter fun c => c.isClosed T k

theorem state_natCast {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (n : ℕ) : f (n : S) = (n : ℝ) := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using hf.1
  | succ n ih =>
    rw [Nat.cast_succ, hf.2.2.1, ih, hf.2.1, Nat.cast_succ]

def coordinateBox (R : S → ℕ) : Set (S → ℝ) :=
  {f | ∀ s, f s ∈ Icc 0 (R s : ℝ)}

omit [CommSemiring S] [PartialOrder S] in
theorem coordinateBox_isCompact (R : S → ℕ) : IsCompact (coordinateBox R) :=
  isCompact_pi_infinite fun _ => isCompact_Icc

theorem stateSet_subset_coordinateBox (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S)) :
    stateSet T k ⊆ coordinateBox R := by
  intro f hf s
  constructor
  · simpa only [hf.1] using hf.2.2.2.1 (hzero s)
  · simpa only [state_natCast hf] using hf.2.2.2.1 (hR s)

theorem stateSet_isCompact (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S)) :
    IsCompact (stateSet T k) :=
  (coordinateBox_isCompact R).of_isClosed_subset (stateSet_isClosed T k)
    (stateSet_subset_coordinateBox T k R hzero hR)

theorem stateSet_convex (T : S) (k : ℕ) : Convex ℝ (stateSet T k) := by
  intro f hf g hg a b ha hb hab
  change a * f 0 + b * g 0 = 0 ∧ a * f 1 + b * g 1 = 1 ∧
    (∀ x y, a * f (x + y) + b * g (x + y) =
      (a * f x + b * g x) + (a * f y + b * g y)) ∧
    Monotone (fun x => a * f x + b * g x) ∧
    ∀ s, (k : ℝ) * (a * f s + b * g s) ≤
      a * f (T * s) + b * g (T * s)
  refine ⟨by rw [hf.1, hg.1]; ring, by simpa [hf.2.1, hg.2.1] using hab, ?_, ?_, ?_⟩
  · intro x y
    rw [hf.2.2.1, hg.2.2.1]
    ring
  · intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.1 hxy) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.1 hxy) hb)
  · intro s
    have h := add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.2 s) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.2 s) hb)
    nlinarith

theorem finite_inconsistent_subsystem (T : S) (k : ℕ) (R : S → ℕ)
    (hnone : stateSet T k = ∅) :
    ∃ F : Finset (StateConstraint S),
      ¬ ∃ f ∈ coordinateBox R, ∀ c ∈ F, c.Holds T k f := by
  have hempty : (coordinateBox R ∩
      ⋂ c : StateConstraint S, {f | c.Holds T k f}) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro f ⟨_, hf⟩
    have hstate : f ∈ stateSet T k := (mem_stateSet_iff T k f).mpr
      (by simpa only [mem_iInter, mem_ofPred_eq] using hf)
    rw [hnone] at hstate
    exact hstate
  obtain ⟨F, hF⟩ := (coordinateBox_isCompact R).elim_finite_subfamily_closed
    (fun c : StateConstraint S => {f | c.Holds T k f})
    (fun c => c.isClosed T k) (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  refine ⟨F, ?_⟩
  rintro ⟨f, hf, hconstraints⟩
  have hmem : f ∈ coordinateBox R ∩
      ⋂ c ∈ F, {f | c.Holds T k f} :=
    ⟨hf, by simpa only [mem_iInter, mem_ofPred_eq] using hconstraints⟩
  exact Set.disjoint_left.mp hF hmem.1 hmem.2

end OAI.LinearAlgebra.TensorSpectrum
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommSemiring S] [PartialOrder S]

theorem state_one_le {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {z : S} (hz : z ≠ 0) : 1 ≤ f z := by
  simpa only [hf.2.1] using hf.2.2.2.1 (hunit z hz)

theorem state_pos {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {z : S} (hz : z ≠ 0) : 0 < f z :=
  lt_of_lt_of_le zero_lt_one (state_one_le hf hunit hz)

theorem projective_mem_stateSet {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmul : ∀ z : S, Monotone (fun x : S => z * x))
    {z : S} (hz : z ≠ 0) : projective z f ∈ stateSet T k := by
  have hpos : 0 < f z := state_pos hf hunit hz
  refine ⟨projective_zero z f hf.1, projective_one z f hpos.ne', ?_, ?_, ?_⟩
  · intro x y
    change f (z * (x + y)) / f z = f (z * x) / f z + f (z * y) / f z
    rw [mul_add, hf.2.2.1, add_div]
  · intro x y hxy
    exact div_le_div_of_nonneg_right (hf.2.2.2.1 (hmul z hxy)) hpos.le
  · intro s
    change (k : ℝ) * (f (z * s) / f z) ≤ f (z * (T * s)) / f z
    rw [show z * (T * s) = T * (z * s) by ac_rfl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hf.2.2.2.2 (z * s)) hpos.le

theorem projective_mapsTo_stateSet (T : S) (k : ℕ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmul : ∀ z : S, Monotone (fun x : S => z * x))
    {z : S} (hz : z ≠ 0) :
    MapsTo (projective z) (stateSet T k) (stateSet T k) :=
  fun _ hf => projective_mem_stateSet hf hunit hmul hz

theorem projective_continuousOn_stateSet (T : S) (k : ℕ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {z : S} (hz : z ≠ 0) : ContinuousOn (projective z) (stateSet T k) :=
  continuousOn_projective z (stateSet T k) fun _ hf => (state_pos hf hunit hz).ne'

theorem character_of_common_fixedPoint (T : S) (k : ℕ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (f : S → ℝ) (hf : f ∈ stateSet T k)
    (hfixed : ∀ z : S, z ≠ 0 → projective z f = f) :
    ∃ χ : S →+* ℝ, Monotone χ ∧ (k : ℝ) ≤ χ T ∧ ∀ x, χ x = f x := by
  have hmul : ∀ x y : S, f (x * y) = f x * f y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx, hf.1]
    · exact (projective_fixed_iff x f (state_pos hf hunit hx).ne').mp (hfixed x hx) y
  let χ : S →+* ℝ :=
    { toFun := f
      map_zero' := hf.1
      map_one' := hf.2.1
      map_add' := hf.2.2.1
      map_mul' := hmul }
  refine ⟨χ, hf.2.2.2.1, ?_, fun _ => rfl⟩
  change (k : ℝ) ≤ f T
  simpa only [mul_one, hf.2.1] using hf.2.2.2.2 1

end OAI.LinearAlgebra.TensorSpectrum
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

open Set
open scoped NNReal

section Monoid

variable {S : Type*} [CommMonoidWithZero S]

theorem multiplicative_point_of_compact_convex
    (K : Set (S → ℝ)) (B : S → ℝ)
    (hK : K.Nonempty) (hcompact : IsCompact K) (hconvex : Convex ℝ K)
    (hzero : ∀ f ∈ K, f 0 = 0) (hunit : ∀ f ∈ K, f 1 = 1)
    (hbound : ∀ f ∈ K, ∀ x, 0 ≤ f x ∧ f x ≤ B x)
    (hlower : ∀ f ∈ K, ∀ z : S, z ≠ 0 → 1 ≤ f z)
    (hinvariant : ∀ z : S, z ≠ 0 → MapsTo (projective z) K K) :
    ∃ f ∈ K, ∀ z x, f (z * x) = f z * f x := by
  apply multiplicative_of_finite_common_points K hcompact hzero
  apply finite_common_points_of_slice_fixedPoints K hK hcompact hconvex hunit
    (fun f hf z hz => (zero_lt_one.trans_le (hlower f hf z hz)).ne') hinvariant
  intro L hLK hL hLc hLv hLi z hz
  exact projective_fixedPoint_of_compact_convex L z B hL hLc hLv
    (fun f hf => hunit f (hLK hf))
    (fun f hf => hbound f (hLK hf))
    (fun f hf => hlower f (hLK hf) z hz) (hLi z hz)

end Monoid

section Semiring

variable {S : Type*} [CommSemiring S] [PartialOrder S]

theorem exists_character_of_nonempty_stateSet
    (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ x : S, 0 ≤ x)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hR : ∀ x : S, x ≤ (R x : S))
    (hmul : ∀ z : S, Monotone (fun x : S => z * x))
    (hnonempty : (stateSet T k).Nonempty) :
    ∃ χ : S →+* ℝ, Monotone χ ∧ (k : ℝ) ≤ χ T := by
  have hbound : ∀ f ∈ stateSet T k, ∀ x, 0 ≤ f x ∧ f x ≤ (R x : ℝ) :=
    fun f hf => stateSet_subset_coordinateBox T k R hzero hR hf
  obtain ⟨f, hf, hfmul⟩ := multiplicative_point_of_compact_convex (stateSet T k)
    (fun x => (R x : ℝ)) hnonempty (stateSet_isCompact T k R hzero hR)
    (stateSet_convex T k) (fun _ hf => hf.1) (fun _ hf => hf.2.1) hbound
    (fun f hf z hz => state_one_le hf hunit hz)
    (fun z hz => projective_mapsTo_stateSet T k hunit hmul hz)
  have hfixed : ∀ z : S, z ≠ 0 → projective z f = f := by
    intro z hz
    exact (projective_fixed_iff z f (state_pos hf hunit hz).ne').mpr (hfmul z)
  obtain ⟨χ, hmono, hdetect, _⟩ := character_of_common_fixedPoint T k hunit f hf hfixed
  exact ⟨χ, hmono, hdetect⟩

theorem exists_nnreal_character_of_nonempty_stateSet
    (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ x : S, 0 ≤ x)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hR : ∀ x : S, x ≤ (R x : S))
    (hmul : ∀ z : S, Monotone (fun x : S => z * x))
    (hnonempty : (stateSet T k).Nonempty) :
    ∃ χ : S →+* ℝ≥0, Monotone χ ∧ (k : ℝ≥0) ≤ χ T := by
  obtain ⟨χ, hmono, hk⟩ := exists_character_of_nonempty_stateSet T k R
    hzero hunit hR hmul hnonempty
  have hnonneg : ∀ x, 0 ≤ χ x := by
    intro x
    simpa only [map_zero] using hmono (hzero x)
  let ψ : S →+* ℝ≥0 :=
    { toFun := fun x => ⟨χ x, hnonneg x⟩
      map_zero' := by apply Subtype.ext; exact map_zero χ
      map_one' := by apply Subtype.ext; exact map_one χ
      map_add' := by intro x y; apply Subtype.ext; exact map_add χ x y
      map_mul' := by intro x y; apply Subtype.ext; exact map_mul χ x y }
  refine ⟨ψ, fun _ _ h => hmono h, ?_⟩
  change ((k : ℝ≥0) : ℝ) ≤ χ T
  simpa only [NNReal.coe_natCast] using hk

end Semiring

end OAI.LinearAlgebra.TensorSpectrum
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommSemiring S] [PartialOrder S]

noncomputable def StateConstraint.coordinates (T : S) : StateConstraint S → Finset S := by
  classical
  exact fun c => match c with
    | .zero => {0}
    | .one => {1}
    | .add x y => {x + y, x, y}
    | .order x y _ => {x, y}
    | .detect s => {T * s, s}

theorem StateConstraint.holds_congr (T : S) (k : ℕ) (c : StateConstraint S)
    {f g : S → ℝ} (h : ∀ x ∈ c.coordinates T, f x = g x) :
    c.Holds T k f ↔ c.Holds T k g := by
  classical
  cases c with
  | zero => simp only [StateConstraint.Holds, h 0 (by simp [StateConstraint.coordinates])]
  | one => simp only [StateConstraint.Holds, h 1 (by simp [StateConstraint.coordinates])]
  | add x y =>
    simp only [StateConstraint.Holds, h (x + y) (by simp [StateConstraint.coordinates]),
      h x (by simp [StateConstraint.coordinates]), h y (by simp [StateConstraint.coordinates])]
  | order x y hxy =>
    simp only [StateConstraint.Holds, h x (by simp [StateConstraint.coordinates]),
      h y (by simp [StateConstraint.coordinates])]
  | detect s =>
    simp only [StateConstraint.Holds, h (T * s) (by simp [StateConstraint.coordinates]),
      h s (by simp [StateConstraint.coordinates])]

theorem finite_coordinate_obstruction (T : S) (k : ℕ) (R : S → ℕ)
    (hnone : stateSet T k = ∅) :
    ∃ (F : Finset (StateConstraint S)) (U : Finset S),
      0 ∈ U ∧ 1 ∈ U ∧
      (∀ c ∈ F, c.coordinates T ⊆ U) ∧
      ¬ ∃ f : S → ℝ, (∀ s ∈ U, f s ∈ Icc 0 (R s : ℝ)) ∧
        ∀ c ∈ F, c.Holds T k f := by
  classical
  obtain ⟨F, hF⟩ := finite_inconsistent_subsystem T k R hnone
  let U : Finset S := {0, 1} ∪ F.biUnion (fun c => c.coordinates T)
  have hsub : ∀ c ∈ F, c.coordinates T ⊆ U := by
    intro c hc x hx
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩))
  refine ⟨F, U, by simp [U], by simp [U], hsub, ?_⟩
  rintro ⟨f, hbox, hconstraints⟩
  let g : S → ℝ := fun s => if s ∈ U then f s else 0
  apply hF
  refine ⟨g, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ U
    · simpa only [g, ite_eq_left hs] using hbox s hs
    · simp only [g, ite_eq_right hs, mem_Icc, le_refl, true_and]
      positivity
  · intro c hc
    apply (c.holds_congr T k (f := f) (g := g) ?_).mp (hconstraints c hc)
    intro x hx
    simp only [g, ite_eq_left (hsub c hc hx)]

end OAI.LinearAlgebra.TensorSpectrum
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

variable {S : Type*} [CommSemiring S]

private def stablePairRel (p q : S × S) : Prop :=
  ∃ c : S, p.1 + q.2 + c = q.1 + p.2 + c

private theorem stablePairRel_refl (p : S × S) : stablePairRel p p :=
  ⟨0, rfl⟩

private theorem stablePairRel_symm {p q : S × S}
    (h : stablePairRel p q) : stablePairRel q p := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

private theorem stablePairRel_trans {p q r : S × S}
    (hpq : stablePairRel p q) (hqr : stablePairRel q r) :
    stablePairRel p r := by
  obtain ⟨c, hc⟩ := hpq
  obtain ⟨d, hd⟩ := hqr
  refine ⟨q.2 + c + d, ?_⟩
  calc
    p.1 + r.2 + (q.2 + c + d) = (p.1 + q.2 + c) + (r.2 + d) := by ring
    _ = (q.1 + p.2 + c) + (r.2 + d) := by rw [hc]
    _ = (q.1 + r.2 + d) + (p.2 + c) := by ring
    _ = (r.1 + q.2 + d) + (p.2 + c) := by rw [hd]
    _ = r.1 + p.2 + (q.2 + c + d) := by ring

private def stablePairSetoid (S : Type*) [CommSemiring S] : Setoid (S × S) where
  r := stablePairRel
  iseqv := ⟨stablePairRel_refl, stablePairRel_symm, stablePairRel_trans⟩

def StableGroup (S : Type*) [CommSemiring S] := Quotient (stablePairSetoid S)

namespace StableGroup

def mk (a b : S) : StableGroup S := Quotient.mk _ (a, b)

@[simp]
theorem mk_eq_mk_iff (a b c d : S) :
    mk a b = mk c d ↔ ∃ u : S, a + d + u = c + b + u :=
  Quotient.eq

private theorem stablePairRel_add {p p' q q' : S × S}
    (hp : stablePairRel p p') (hq : stablePairRel q q') :
    stablePairRel (p.1 + q.1, p.2 + q.2) (p'.1 + q'.1, p'.2 + q'.2) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨c + d, ?_⟩
  change (p.1 + q.1) + (p'.2 + q'.2) + (c + d) =
    (p'.1 + q'.1) + (p.2 + q.2) + (c + d)
  calc
    (p.1 + q.1) + (p'.2 + q'.2) + (c + d) =
        (p.1 + p'.2 + c) + (q.1 + q'.2 + d) := by ring
    _ = (p'.1 + p.2 + c) + (q'.1 + q.2 + d) := by rw [hc, hd]
    _ = (p'.1 + q'.1) + (p.2 + q.2) + (c + d) := by ring

private theorem stablePairRel_swap {p q : S × S}
    (h : stablePairRel p q) : stablePairRel (p.2, p.1) (q.2, q.1) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  change p.2 + q.1 + c = q.2 + p.1 + c
  simpa only [add_comm] using hc.symm

instance : Zero (StableGroup S) := ⟨mk 0 0⟩

instance : Add (StableGroup S) :=
  ⟨Quotient.map₂ (fun p q : S × S => (p.1 + q.1, p.2 + q.2))
    (fun _ _ hp _ _ hq => stablePairRel_add hp hq)⟩

instance : Neg (StableGroup S) :=
  ⟨Quotient.map (fun p : S × S => (p.2, p.1))
    (fun _ _ h => stablePairRel_swap h)⟩

@[simp]
theorem mk_zero_zero : mk (0 : S) 0 = 0 := rfl

@[simp]
theorem mk_add (a b c d : S) : mk a b + mk c d = mk (a + c) (b + d) := rfl

@[simp]
theorem mk_neg (a b : S) : -mk a b = mk b a := rfl

instance : AddCommGroup (StableGroup S) where
  zero := 0
  add := (· + ·)
  neg := Neg.neg; add_assoc x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro p q r
    change mk ((p.1 + q.1) + r.1) ((p.2 + q.2) + r.2) =
      mk (p.1 + (q.1 + r.1)) (p.2 + (q.2 + r.2))
    simp only [add_assoc]
  zero_add x := (by
    refine Quotient.inductionOn x ?_
    intro p
    change mk (0 + p.1) (0 + p.2) = mk p.1 p.2
    simp only [zero_add]); add_zero x := (by
    refine Quotient.inductionOn x ?_
    intro p
    change mk (p.1 + 0) (p.2 + 0) = mk p.1 p.2
    simp only [add_zero]); add_comm x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro p q
    change mk (p.1 + q.1) (p.2 + q.2) = mk (q.1 + p.1) (q.2 + p.2)
    simp only [add_comm]
  neg_add_cancel x := by
    refine Quotient.inductionOn x ?_
    intro p
    change mk (p.2 + p.1) (p.1 + p.2) = mk 0 0
    apply Quotient.sound
    exact ⟨0, by change (p.2 + p.1) + 0 + 0 = 0 + (p.1 + p.2) + 0; ring⟩
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem exists_mk (x : StableGroup S) : ∃ a b : S, x = mk a b := by
  refine Quotient.inductionOn x ?_
  intro p
  exact ⟨p.1, p.2, rfl⟩

def embed : S →+ StableGroup S where
  toFun a := mk a 0
  map_zero' := rfl
  map_add' a b := by
    change mk (a + b) 0 = mk (a + b) (0 + 0)
    rw [zero_add]

@[simp]
theorem embed_apply (a : S) : embed a = mk a 0 := rfl

theorem embed_eq_embed_iff (a b : S) :
    embed a = embed b ↔ StableEquality a b := by
  change mk a 0 = mk b 0 ↔ ∃ c : S, a + c = b + c
  rw [mk_eq_mk_iff]
  simp only [add_zero]

theorem mk_eq_zero_iff (a b : S) : mk a b = 0 ↔ StableEquality a b := by
  change mk a b = mk 0 0 ↔ ∃ c : S, a + c = b + c
  rw [mk_eq_mk_iff]
  simp only [zero_add, add_zero]

theorem mk_eq_sub_embed (a b : S) : mk a b = embed a - embed b := by
  rw [sub_eq_add_neg]
  change mk a b = mk (a + 0) (0 + b)
  simp only [add_zero, zero_add]

end StableGroup

end OAI.LinearAlgebra.TensorSpectrum
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Set

def vary (L : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) (e : Fin 3) (t : ℝ) : ℝ :=
  ![L (a + t) b c, L a (b + t) c, L a b (c + t)] e

def partialRight (L : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) (e : Fin 3) : ℝ :=
  derivWithin (vary L a b c e) (Ici 0) 0

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end
