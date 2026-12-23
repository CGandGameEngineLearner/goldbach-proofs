import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book087
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Tactic.LinearCombination
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral Finset

variable {ι : Type} [Fintype ι] (F : Type) [Field F] (m q : ℕ) (L : ι → ℕ)

private abbrev blockFromCubes (s : Option ι) := Deg m q × (Fin m → Profile.leg L s)

private def join (s : Option ι) (x : blockFromCubes m q L s) : leg m (fun i => (q + m) * L i) s := by
  refine ⟨fun l => x.1.val l * Profile.length L s + (x.2 l).val, ?_⟩
  have he : Profile.length (fun i => (q + m) * L i) s = (q + m) * Profile.length L s := by
    cases s <;> simp [Profile.length, mul_sum]
  rw [he, sum_add_distrib, ← sum_mul, add_mul]
  apply Nat.add_le_add (Nat.mul_le_mul_right _ x.1.property)
  simpa using sum_le_sum (s := univ) (fun l _ => (x.2 l).isLt.le)

private def bigFromCubes (x : ∀ s, blockFromCubes m q L s) :=
  entry F m (fun i => (q + m) * L i) (fun s => join m q L s (x s))

private def score (l : Fin m) (s : Option ι) (p : blockFromCubes m q L s) : ℤ :=
  if s.isNone then -Profile.weight (p.1.val l) (Profile.length L s) (p.2 l).val (Fintype.card ι)
  else Profile.weight (p.1.val l) (Profile.length L s) (p.2 l).val 1

private def gradingFromCubes (s : Option ι) (p : blockFromCubes m q L s) : ℤ := ∑ l, score m q L l s p

private theorem grading_ruleFromCubes (x : ∀ s, blockFromCubes m q L s) (hx : bigFromCubes F m q L x ≠ 0) :
    0 ≤ ∑ s, gradingFromCubes m q L s (x s) ∧
      ((∑ s, gradingFromCubes m q L s (x s)) = 0 ↔ ∀ i, (x (some i)).1 = (x none).1) := by
  have he : ∑ i, (join m q L (some i) (x (some i))).val = (join m q L none (x none)).val := by
    simpa [bigFromCubes, entry] using hx
  have hs (l : Fin m) : 0 ≤ ∑ s, score m q L l s (x s) ∧
      ((∑ s, score m q L l s (x s)) = 0 ↔ ∀ i, (x (some i)).1.val l = (x none).1.val l) := by
    have hh : ∑ i, ((x (some i)).1.val l * L i + ((x (some i)).2 l).val) =
        (x none).1.val l * (∑ i, L i) + ((x none).2 l).val := by
      simpa only [Finset.sum_apply, join, Profile.length] using congrFun he l
    have hw := Profile.weights (fun i => ((x (some i)).1.val l : ℤ)) (fun i => (L i : ℤ))
      (fun i => (((x (some i)).2 l).val : ℤ)) ((x none).1.val l) ((x none).2 l).val
      (fun _ => by positivity) (fun i => by exact_mod_cast ((x (some i)).2 l).isLt)
      (by exact_mod_cast hh)
    simpa [Fintype.sum_option, score, Profile.length] using hw
  unfold gradingFromCubes
  rw [sum_comm]
  refine ⟨sum_nonneg (fun l _ => (hs l).1), ?_⟩
  simp only [sum_eq_zero_iff_of_nonneg (fun l _ => (hs l).1), mem_univ, forall_true_left, (hs _).2]
  exact ⟨fun h i => Subtype.ext (funext fun l => h l i), fun h l i => by rw [h i]⟩

open Classical in
private theorem aligned (x : ∀ s, blockFromCubes m q L s)
    (h : ∀ i, (x (some i)).1 = (x none).1) :
    bigFromCubes F m q L x = copyTable (Profile.entry F L) m (fun s => (x s).2) := by
  unfold bigFromCubes entry copyTable Profile.entry
  rw [Fintype.prod_ite_zero, prod_const_one]
  congr 1
  apply propext
  rw [funext_iff]
  simp only [Finset.sum_apply, join, Profile.length, h, sum_add_distrib, ← mul_sum, add_right_inj]

private theorem table_cubes :
    Profile.array (Profile.grade (gradingFromCubes m q L) (bigFromCubes F m q L)) =
      (Fintype.card (Deg m q) : Tensor F (Option ι)) * Profile.polynomial F L ^ m := by
  rw [Profile.polynomial, ← table_pow]
  exact Profile.grade_labels (gradingFromCubes m q L) (bigFromCubes F m q L) (copyTable (Profile.entry F L) m)
    (fun x hx => (grading_ruleFromCubes F m q L x hx).2) (aligned F m q L)

theorem cubes_le [Infinite F] [DecidableEq ι] (f : Tensor F (Option ι) →+* NNReal) (hf : Monotone f) :
    ((q : ℝ) * f (Profile.polynomial F L)) ^ m ≤
      m.factorial * (f (simplex F m (fun i => (q + m) * L i)) : ℝ) := by
  have hb : Profile.array (bigFromCubes F m q L) ≤ simplex F m (fun i => (q + m) * L i) := by
    refine Raw.Restricts.pullback (join m q L) fun x => ?_
    change (∀ s, blockFromCubes m q L s) at x
    exact (Raw.coeff_ofTable _ _ x).trans
      (Raw.coeff_ofTable _ (entry F m (fun i => (q + m) * L i)) (fun s => join m q L s (x s))).symm
  have h := Profile.grade_price f hf (bigFromCubes F m q L) (gradingFromCubes m q L)
    (fun x hx => (grading_ruleFromCubes F m q L x hx).1)
  rw [table_cubes, map_mul, map_natCast, map_pow] at h
  have he := NNReal.coe_le_coe.mpr (h.trans (hf hb))
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow] at he
  have hc : (q : ℝ) ^ m ≤ m.factorial * (Fintype.card (Deg m q) : ℝ) := by exact_mod_cast count_lower m q
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral Finset

variable {m : ℕ} {ι : Type} [Fintype ι]

private def cum (x : Fin m → ℕ) (t : Fin m) := ∑ u ∈ Iic t, x u

private theorem cum_inj : Function.Injective (cum (m := m)) := by
  intro x y h
  funext t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    have he := congrFun h t
    have h' : ∑ u ∈ Iio t, x u = ∑ u ∈ Iio t, y u := sum_congr rfl fun u hu => ih u (mem_Iio.mp hu)
    unfold cum at he
    rw [← Finset.insert_Iio, sum_insert (by simp), sum_insert (by simp), h'] at he
    exact Nat.add_right_cancel he

private theorem cum_sum (x : ι → Fin m → ℕ) (t : Fin m) :
    cum (∑ i, x i) t = ∑ i, cum (x i) t := by
  simp only [cum, Finset.sum_apply]
  exact sum_comm

private def shifted (x : Fin m → ℕ) (d : ℕ) (t : Fin m) := cum x t + d * t.val

private theorem shifted_mono (x : Fin m → ℕ) {d : ℕ} (hd : 0 < d) : StrictMono (shifted x d) := by
  intro u v huv
  exact add_lt_add_of_le_of_lt (sum_le_sum_of_subset (Iic_subset_Iic.mpr huv.le))
    (Nat.mul_lt_mul_of_pos_left huv hd)

variable (m) (L : ι → ℕ)

private abbrev blockFromOrdered (s : Option ι) := Equiv.Perm (Fin m) × leg m L s

private def offset : Option ι → ℕ
  | none => Fintype.card ι
  | some _ => 1

private theorem offset_pos [Nonempty ι] (s : Option ι) : 0 < offset s := by
  cases s <;> simp [offset, Fintype.card_pos]

private def degreeFromOrdered (s : Option ι) (x : blockFromOrdered m L s) (t : Fin m) :=
  shifted x.2.val (offset s) (x.1 t)

private def embed [Nonempty ι] (s : Option ι) (x : blockFromOrdered m L s) (t : Fin m) :
    Profile.leg (fun i => L i + m) s := by
  refine ⟨degreeFromOrdered m L s x t, ?_⟩
  rw [show Profile.length (fun i => L i + m) s = Profile.length L s + offset s * m by
    cases s <;> simp [Profile.length, offset, sum_add_distrib]]
  exact add_lt_add_of_le_of_lt ((sum_le_sum_of_subset (subset_univ _)).trans x.2.property)
    (Nat.mul_lt_mul_of_pos_left (x.1 t).isLt (offset_pos s))

private theorem agree (x : ∀ s, blockFromOrdered m L s) (hp : ∀ i, (x (some i)).1 = (x none).1) :
    (∀ t, ∑ i, degreeFromOrdered m L (some i) (x (some i)) t = degreeFromOrdered m L none (x none) t) ↔
      ∑ i, (x (some i)).2.val = (x none).2.val := by
  simp only [degreeFromOrdered, shifted, hp, offset, one_mul, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul, add_left_inj, ← cum_sum]
  constructor
  · intro h
    apply cum_inj
    funext t
    simpa using h ((x none).1.symm t)
  · intro h t
    rw [h]

variable (F : Type) [Field F] [Nonempty ι]

private def bigFromOrdered (x : ∀ s, blockFromOrdered m L s) :=
  if ∀ t, ∑ i, degreeFromOrdered m L (some i) (x (some i)) t = degreeFromOrdered m L none (x none) t
    then (1 : F) else 0

private def gradingFromOrdered (s : Option ι) (x : blockFromOrdered m L s) :=
  let w := variation (fun t => degreeFromOrdered m L s x t)
  if s.isNone then -w else w

private theorem grading_ruleFromOrdered (x : ∀ s, blockFromOrdered m L s) (hx : bigFromOrdered m L F x ≠ 0) :
    0 ≤ ∑ s, gradingFromOrdered m L s (x s) ∧
      ((∑ s, gradingFromOrdered m L s (x s)) = 0 ↔ ∀ i, (x (some i)).1 = (x none).1) := by
  have he : ∀ t, ∑ i, degreeFromOrdered m L (some i) (x (some i)) t = degreeFromOrdered m L none (x none) t := by
    simpa [bigFromOrdered] using hx
  let d (s) (t) : ℤ := degreeFromOrdered m L s (x s) t
  have hd s u v : d s u < d s v ↔ (x s).1 u < (x s).1 v := by
    simp only [d, Nat.cast_lt, degreeFromOrdered, (shifted_mono _ (offset_pos s)).lt_iff_lt]
  have hw := variation_rule (fun s => (x s).1) d hd (fun t => by
    unfold d; exact_mod_cast he t)
  simpa [Fintype.sum_option, gradingFromOrdered, d, neg_add_eq_zero, le_add_iff_nonneg_left] using hw

private theorem big_le : Profile.array (bigFromOrdered m L F) ≤ (Profile.polynomial F (fun i => L i + m)) ^ m := by
  rw [Profile.polynomial, ← table_pow]
  refine Raw.Restricts.pullback (embed m L) fun x => ?_
  change (∀ s, blockFromOrdered m L s) at x
  erw [Raw.coeff_ofTable, Raw.coeff_ofTable]
  unfold copyTable Profile.entry
  rw [Fintype.prod_ite_zero, prod_const_one]
  unfold bigFromOrdered
  congr

private theorem graded_simplex :
    Profile.array (Profile.grade (gradingFromOrdered m L) (bigFromOrdered m L F)) =
      (m.factorial : Tensor F (Option ι)) * simplex F m L := by
  have he := Profile.grade_labels (gradingFromOrdered m L) (bigFromOrdered m L F) (entry F m L)
    (fun x hx => (grading_ruleFromOrdered m L F x hx).2) (by
      intro x hp
      simp only [bigFromOrdered, entry, agree m L x hp])
  rw [Fintype.card_perm, Fintype.card_fin] at he
  exact he

variable {F m}

theorem simplex_le [Infinite F] [DecidableEq ι] (L : ι → ℕ)
    (f : Tensor F (Option ι) →+* NNReal) (hf : Monotone f) :
    m.factorial * f (simplex F m L) ≤ f (Profile.polynomial F (fun i => L i + m)) ^ m := by
  have h := Profile.grade_price f hf (bigFromOrdered m L F) (gradingFromOrdered m L)
    (fun x hx => (grading_ruleFromOrdered m L F x hx).1)
  rw [graded_simplex, map_mul, map_natCast] at h
  rw [← map_pow]
  exact h.trans (hf (big_le m L F))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral Finset

variable {ι : Type} [Fintype ι] (K : Type) [Field K]

theorem simplex_ne_zero (m : ℕ) (L : ι → ℕ) : simplex K m L ≠ 0 := by
  intro h
  let x (s : Option ι) : leg m L s := ⟨0, by simp⟩
  have he := (Tensor.ofRaw_eq_zero _).mp h x
  rw [Raw.coeff_ofTable] at he
  simp [entry, x] at he

theorem simplex_pos (m : ℕ) (L : ι → ℕ) (f : Tensor K (Option ι) →+* NNReal) (hf : Monotone f) :
    0 < (f (simplex K m L) : ℝ) := by
  have hh := hf (Tensor.one_le _ (simplex_ne_zero K m L))
  rw [map_one] at hh
  exact_mod_cast zero_lt_one.trans_le hh

private def concat (n m : ℕ) (L : ι → ℕ) (s : Option ι) (x : Fin n → leg m L s) :
    leg (n * m) (fun i => n * L i) s := by
  refine ⟨fun i => (x (finProdFinEquiv.symm i).1).val (finProdFinEquiv.symm i).2, ?_⟩
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  have h := sum_le_sum (s := univ) (fun i _ => (x i).property)
  have he : Profile.length (fun i => n * L i) s = n * Profile.length L s := by
    cases s <;> simp [Profile.length, mul_sum]
  simpa [he] using h

theorem simplex_pow (m n : ℕ) (L : ι → ℕ) :
    (simplex K m L) ^ n ≤ simplex K (n * m) (fun i => n * L i) := by
  classical
  unfold simplex
  rw [← table_pow]
  refine Raw.Restricts.pullback (concat n m L) fun x => ?_
  change (∀ s, Fin n → leg m L s) at x
  erw [Raw.coeff_ofTable, Raw.coeff_ofTable]
  unfold copyTable entry
  rw [Fintype.prod_ite_zero, prod_const_one]
  congr 1
  apply propext
  simp only [funext_iff, Finset.sum_apply, concat]
  constructor
  · intro h i; exact h _ _
  · intro h i j
    simpa only [Equiv.symm_apply_apply] using h (finProdFinEquiv (i, j))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral Energy Set Finset
open scoped Topology

variable {ι K : Type} [Fintype ι] [Field K]

def penalty (s : ι → ℝ) (L : ι → ℕ) := ∑ i, s i * L i

def scores (H : ℕ → (ι → ℕ) → ℝ) (s : ι → ℝ) : Set ℝ :=
  {a | ∃ m : ℕ, 0 < m ∧ ∃ L, a = (H m L - penalty s L) / m}

def degree (H : ℕ → (ι → ℕ) → ℝ) (s : ι → ℝ) := sSup (scores H s)

theorem scores_nonempty (H : ℕ → (ι → ℕ) → ℝ) (s : ι → ℝ) : (scores H s).Nonempty :=
  ⟨_, 1, by decide, 0, rfl⟩

variable [Nonempty ι] [DecidableEq ι] [Infinite K]

def degrees (f : Tensor K (Option ι) →+* NNReal) (d : ℝ) (m : ℕ) (L : ι → ℕ) :=
  d * Real.log (f (simplex K m L))

def widths (f : Tensor K (Option ι) →+* NNReal) (d : ℝ) (x : ι → ℝ) :=
  d * Real.log (Profile.profile f x)

variable {f : Tensor K (Option ι) →+* NNReal} (hf : Monotone f) {d N : ℝ}
    (hd : 0 < d) {s : ι → ℝ} (hs : ∀ i, 0 < s i)
include hf hd hs

theorem widths_le {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    d + widths f d x - cost s x ≤ variational (widths f d) d s := by
  refine le_csSup ?_ ⟨x, hx, rfl⟩
  obtain ⟨j, _, hm⟩ := Finset.exists_min_image univ s univ_nonempty
  refine ⟨d * Real.log (d / s j), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hc : s j * ∑ i, y i ≤ cost s y := by
    rw [cost, Finset.mul_sum]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hm _ (mem_univ i)) (hy i).le)
  have hp : 0 < ∑ i, y i := sum_pos (fun i _ => hy i) univ_nonempty
  have hh := Real.log_le_log (Profile.profile_pos hf hy) ((Profile.scaling_polynomial f hf).scale_bound hy)
  change d + d * Real.log (Profile.profile f y) - _ ≤ _
  linarith only [hc, mul_le_mul_of_nonneg_left hh hd.le, log_max hd (hs j) hp]

theorem scores_upper (hN : 0 < N) :
    d * Real.log N + variational (widths f d) d s + 2 * (∑ i, s i) / N ∈
      upperBounds (scores (degrees f d) (fun i => s i / N)) := by
  rintro _ ⟨m, hm, L, rfl⟩
  have hm' : 0 < (m : ℝ) := by positivity
  let M := fun i => L i + m
  let x := fun i => ((L i : ℝ) + 2 * m) / (m * N)
  have hx (i) : 0 < x i := by unfold x; positivity
  let y := Profile.profile f x
  have hy : 0 < y := Profile.profile_pos hf hx
  have hscale : (f (Profile.polynomial K M) : ℝ) ≤ (m * N) * y := by
    apply (inv_mul_le_iff₀ (mul_pos hm' hN)).mp
    apply (Profile.scaling_polynomial f hf).le_scale (by positivity)
    intro i
    unfold x M
    rw [inv_mul_eq_div, Nat.cast_add, div_lt_div_iff_of_pos_right (mul_pos hm' hN)]
    linarith
  have ht := simplex_le (m := m) L f hf
  have hfac : 0 < (m.factorial : ℝ) := by positivity
  have hp := simplex_pos K m L f hf
  have hh : (m.factorial : ℝ) * f (simplex K m L) ≤ ((m * N) * y) ^ m := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hscale _)
    exact_mod_cast ht
  have he := Real.log_le_log (mul_pos hfac hp) hh
  rw [Real.log_mul hfac.ne' hp.ne', Real.log_pow, Real.log_mul (by positivity) hy.ne',
    Real.log_mul hm'.ne' hN.ne'] at he
  have hc : Real.log m - Real.log m.factorial / m ≤ 1 := correction_le m
  have hv : degrees f d m L / m ≤ d * (Real.log N + Real.log y + 1) := by
    unfold degrees
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    have hh := (div_le_iff₀ hm').mpr (he.trans_eq (mul_comm _ _))
    rw [add_div] at hh
    linarith only [hh, hc]
  have hpen : penalty (fun i => s i / N) L / m + 2 * (∑ i, s i) / N = cost s x := by
    unfold penalty cost x
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  have hu := widths_le hf hd hs hx
  change d + d * Real.log y - cost s x ≤ _ at hu
  rw [sub_div]
  linarith only [hu, hpen, hv]

theorem bounded_scores : BddAbove (scores (degrees f d) s) := by
  have hh := scores_upper hf hd hs zero_lt_one
  simp only [div_one] at hh
  exact ⟨_, hh⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral Energy Filter Set
open scoped Topology

variable {ι K : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Field K] [Infinite K]
    {f : Tensor K (Option ι) →+* NNReal} (hf : Monotone f)
    {d : ℝ} (hd : 0 < d) {s : ι → ℝ} (hs : ∀ i, 0 < s i)

include hf hd hs in
private theorem lower_cube {x : ι → ℝ} {c : ℝ} {L : ι → ℕ}
    (hc : 0 < c) (hc' : 0 < c * f (Profile.polynomial K L))
    (hx : ∀ i, c * L i < x i) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ N : ℝ in atTop,
      d * (Real.log (c * f (Profile.polynomial K L)) + correction m) - cost s x ≤
        degree (degrees f d) (fun i => s i / N) - d * Real.log N := by
  have hm' : 0 < (m : ℝ) := by positivity
  let q (N : ℝ) := ⌈m * N * c⌉₊
  have hlarge : ∀ᶠ N : ℝ in atTop, ∀ i, ((q N : ℝ) + m) * L i ≤ (m * N) * x i := by
    apply eventually_all.mpr
    intro i
    have hi := sub_pos.mpr (hx i)
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (((1 + m) * L i) / (m * (x i - c * L i)))]
      with N hN hN'
    have hq : (q N : ℝ) ≤ m * N * c + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (L i)),
      (div_le_iff₀ (mul_pos hm' hi)).mp hN']
  filter_upwards [eventually_gt_atTop 0, hlarge] with N hN hsize
  let A := fun i => (q N + m) * L i
  let y := c * (f (Profile.polynomial K L) : ℝ)
  have hy : 0 < y := hc'
  have hw : ((m * N) * y) ^ m ≤ m.factorial * (f (simplex K m A) : ℝ) := by
    refine le_trans ?_ (cubes_le K m (q N) L f hf)
    apply pow_le_pow_left₀ (by positivity)
    unfold y
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have hv := Real.log_le_log (by positivity) hw
  rw [Real.log_pow, Real.log_mul (by positivity) hy.ne', Real.log_mul hm'.ne' hN.ne',
    Real.log_mul (by positivity) (simplex_pos K m A f hf).ne'] at hv
  have he : d * (Real.log N + Real.log y + correction m) ≤ degrees f d m A / m := by
    rw [degrees, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    have he := (le_div_iff₀ hm').mpr ((mul_comm _ _).trans_le hv)
    rw [add_div] at he
    unfold correction
    linarith only [he]
  have hcost : penalty (fun i => s i / N) A / m ≤ cost s x := by
    unfold penalty cost
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    change s i / N * ((q N + m) * L i : ℕ) / m ≤ _
    rw [Nat.cast_mul, Nat.cast_add, div_mul_eq_mul_div, div_div, div_le_iff₀ (mul_pos hN hm')]
    linarith only [mul_le_mul_of_nonneg_left (hsize i) (hs i).le]
  have hb := bounded_scores hf hd (s := fun i => s i / N) (fun i => div_pos (hs i) hN)
  have hh : (degrees f d m A - penalty (fun i => s i / N) A) / m ≤
      degree (degrees f d) (fun i => s i / N) := le_csSup hb ⟨m, hm, A, rfl⟩
  rw [sub_div] at hh
  change d * (Real.log y + correction m) - _ ≤ _
  linarith only [he, hcost, hh]

include hf hd hs in
theorem degree_limit :
    Tendsto (fun N : ℝ => degree (degrees f d) (fun i => s i / N) - d * Real.log N) atTop
      (𝓝 (variational (widths f d) d s)) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := exists_lt_of_lt_csSup
      (show ((fun x => d + widths f d x - cost s x) '' {x | ∀ i, 0 < x i}).Nonempty from
        ⟨_, fun _ => 1, fun _ => zero_lt_one, rfl⟩) ht
    have hc : Tendsto (fun m => d * (Real.log (Profile.profile f x) + correction m) - cost s x)
        atTop (𝓝 (d + widths f d x - cost s x)) := by
      convert ((correction_limit.const_add _).const_mul d).sub_const (cost s x) using 1
      unfold widths
      ring_nf
    obtain ⟨m, hm, hval⟩ := ((eventually_gt_atTop 0).and (hc.eventually_const_lt hx')).exists
    let y := (t + cost s x) / d - correction m
    have hy : Real.exp y < Profile.profile f x := by
      apply (Real.lt_log_iff_exp_lt (Profile.profile_pos hf hx)).mp
      unfold y
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]
      linarith only [hval]
    unfold Profile.profile Profile.scale at hy
    obtain ⟨_, ⟨L, c, hc', hL, rfl⟩, hhigh⟩ :=
      exists_lt_of_lt_csSup (by exact ⟨_, 0, 1, zero_lt_one, by simpa using hx, rfl⟩) hy
    have h' := (Real.exp_pos _).trans hhigh
    have hh := (Real.lt_log_iff_exp_lt h').mpr hhigh
    unfold y at hh
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd] at hh
    filter_upwards [lower_cube hf hd hs hc' h' hL hm] with N hN
    linarith only [hh, hN]
  · intro t ht
    have hc : Tendsto (fun N : ℝ => 2 * (∑ i, s i) / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop 0, hc.eventually_lt_const (sub_pos.mpr ht)] with N hN hN'
    have he := csSup_le (scores_nonempty _ _) (scores_upper hf hd hs hN)
    unfold degree
    linarith only [he, hN']

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral Filter
open scoped Topology

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]
    {X : Type*} [PseudoMetricSpace X] (A : MatrixExponent.Prices.Atlas K X) (o : X) (x : ι → X)

theorem H_eq : H A o x = degrees (Profile.point A (sites o x)) (A.price (sites o x) 2) := by
  funext m L
  exact Profile.price_eq A _ _

theorem H_pow (n m : ℕ) (L : ι → ℕ) :
    n * H A o x m L ≤ H A o x (n * m) (fun i => n * L i) := by
  let f := Profile.point A (sites o x)
  have hf := Profile.point_mono A (sites o x)
  have h := hf (simplex_pow K m n L)
  rw [map_pow] at h
  have hp : (f (simplex K m L) : ℝ) ^ n ≤ f (simplex K (n * m) (fun i => n * L i)) := by
    exact_mod_cast h
  have h' := Real.log_le_log (pow_pos (simplex_pos K m L f hf) _) hp
  rw [Real.log_pow] at h'
  rw [H_eq, degrees, degrees, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h' (A.nonnegative _ _)

def Q (s : ι → ℝ) :=
  let d := A.price (sites o x) 2
  Energy.variational (widths (Profile.point A (sites o x)) d) d s

theorem H_limit [Infinite K] (hd : 0 < A.price (sites o x) 2)
    (s : ι → ℝ) (hs : ∀ i, 0 < s i) :
    Tendsto (fun N : ℝ => degree (H A o x) (fun i => s i / N) - A.price (sites o x) 2 * Real.log N)
      atTop (𝓝 (Q A o x s)) := by
  rw [H_eq]
  exact degree_limit (Profile.point_mono A _) hd hs

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Finset

variable {ι : Type} [Fintype ι] {H : ℕ → (ι → ℕ) → ℝ}
    {f : ι → ℝ} {s a b C : ℝ} {L R : ι → ℕ}

theorem penalty_mul (f : ι → ℝ) (L : ι → ℕ) (n : ℕ) :
    penalty f (fun i => n * L i) = n * penalty f L := by
  simp only [penalty, Nat.cast_mul, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem penalty_add (L R : ι → ℕ) (f : ι → ℝ) (s : ℝ) :
    penalty f L + penalty (fun i => f i + s) R = penalty f (L + R) + s * (∑ i, R i : ℕ) := by
  simp only [penalty, Pi.add_apply, Nat.cast_add, Nat.cast_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem absorb_log {A B C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ n : ℕ, 0 < n → n * A ≤ n * B + C * Real.log (1 + n * D)) : A ≤ B := by
  apply Real.exp_le_exp.mp
  apply TensorSpectrum.le_of_pow_le_polynomial_mul_pow _ _ ((1 + D) ^ C) C
    (by positivity) (by positivity) (by positivity) hC
  intro n hn
  rw [← Real.mul_rpow (by positivity) (by positivity), Real.rpow_def_of_pos (by positivity),
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have he := Real.log_le_log (by positivity : 0 < 1 + (n : ℝ) * D)
    (show 1 + (n : ℝ) * D ≤ (1 + D) * (n + 1) by linarith)
  linarith only [h n hn, mul_le_mul_of_nonneg_left he hC]

def Sectors (H : ℕ → (ι → ℕ) → ℝ) (S : Finset ι) (C : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ L R : ι → ℕ, (∀ i ∈ S, L i = 0) →
    ∃ U V : ι → ℕ, U + V = L + R ∧ (∀ i ∈ S, V i = 0) ∧ (∑ i, V i) ≤ ∑ i, R i ∧
      H m L + H m R ≤ H m U + H m V + C * Real.log (1 + (∑ i, (L i + R i) : ℕ))

theorem increase {S : Finset ι} (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hpow : ∀ n m L, (n : ℕ) * H m L ≤ H (n * m) (fun i => n * L i))
    (hsec : Sectors H S C)
    (ha : ∀ m : ℕ, 0 < m → ∀ L, H m L - penalty f L ≤ m * a)
    (hb : ∀ m : ℕ, 0 < m → ∀ R, (∀ i ∈ S, R i = 0) → H m R - penalty (fun i => f i + s) R ≤ m * b)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hL : ∀ i ∈ S, L i = 0) :
    (H m L - penalty f L) / m + (H n R - penalty (fun i => f i + s) R) / n ≤ a + b := by
  let g i := f i + s
  have same (m : ℕ) (hm : 0 < m) (L R : ι → ℕ) (hL : ∀ i ∈ S, L i = 0) :
      H m L - penalty f L + (H m R - penalty g R) ≤ m * (a + b) := by
    apply absorb_log (D := (∑ i, (L i + R i) : ℕ)) hC (by positivity)
    intro t ht
    let U i := t * L i
    let V i := t * R i
    have h₀ : ∀ i ∈ S, U i = 0 := by intro i hi; simp [U, hL i hi]
    obtain ⟨X, Y, he, hY, hv, hh⟩ := hsec (t * m) (Nat.mul_pos ht hm) U V h₀
    have hp : penalty f X + penalty g Y ≤ penalty f U + penalty g V := by
      unfold g
      rw [penalty_add, penalty_add, he]
      gcongr
    have hmass : ∑ i, (U i + V i) = t * ∑ i, (L i + R i) := by simp [U, V, mul_sum, mul_add]
    rw [hmass, Nat.cast_mul] at hh
    rw [show penalty f U = t * penalty f L from penalty_mul _ _ _,
      show penalty g V = t * penalty g R from penalty_mul _ _ _] at hp
    have ha' := ha (t * m) (Nat.mul_pos ht hm) X
    have hb' := hb (t * m) (Nat.mul_pos ht hm) Y hY
    rw [Nat.cast_mul] at ha' hb'
    have hu : (t : ℝ) * H m L ≤ H (t * m) U := hpow _ _ _
    have hv : (t : ℝ) * H m R ≤ H (t * m) V := hpow _ _ _
    change H (t * m) Y - penalty g Y ≤ _ at hb'
    linarith only [hh, hp, ha', hb', hu, hv]
  have he := same (n * m) (Nat.mul_pos hn hm) (fun i => n * L i) (fun i => m * R i)
    (by intro i hi; simp [hL i hi])
  have hr := hpow m n R
  rw [Nat.mul_comm m n] at hr
  rw [penalty_mul, penalty_mul, Nat.cast_mul] at he
  change _ + (H n R - penalty g R) / n ≤ a + b
  field_simp
  linarith only [he, hpow n m L, hr]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Spectral

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]
    {X : Type*} [PseudoMetricSpace X] (A : MatrixExponent.Prices.Atlas K X) (o : X) (x : ι → X)

theorem H_sectors (S : Finset ι) :
    ∃ C : ℝ, 0 ≤ C ∧ Sectors (H A o x) S C := by
  let d := A.price (sites o x) 2
  let f := Profile.point A (sites o x)
  have hf : Monotone f := Profile.point_mono A _
  have hd : 0 ≤ d := A.nonnegative _ _
  refine ⟨d * Fintype.card ι, by positivity, ?_⟩
  intro m _ L R hL
  obtain ⟨U, V, he, hv, ht, h⟩ := sector (m := m) L R S hL f hf
  refine ⟨U, V, he, hv, ht, ?_⟩
  let y (L : ι → ℕ) : ℝ := f (simplex K m L)
  let t : ℕ := 1 + ∑ i, (L i + R i)
  have hp L : 0 < y L := simplex_pos K m L f hf
  have ht : 0 < (t : ℝ) := by unfold t; positivity
  have he : y L * y R ≤ (t : ℝ) ^ Fintype.card ι * y U * y V := by
    exact_mod_cast h
  have hl := Real.log_le_log (mul_pos (hp _) (hp _)) he
  rw [Real.log_mul (hp _).ne' (hp _).ne', Real.log_mul (mul_pos (pow_pos ht _) (hp _)).ne'
    (hp _).ne', Real.log_mul (pow_pos ht _).ne' (hp _).ne', Real.log_pow] at hl
  rw [H_eq, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  change d * Real.log (y L) + d * Real.log (y R) ≤ d * Real.log (y U) + d * Real.log (y V) +
    d * Fintype.card ι * Real.log t
  linarith only [mul_le_mul_of_nonneg_left hl hd]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Finset

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : Type*} [PseudoMetricSpace X] (A : MatrixExponent.Prices.Atlas K X) (o : X)

private theorem test_le_degree [Infinite K] (x : ι → X) (f : ι → ℝ)
    (hd : 0 < A.price (sites o x) 2) (hf : ∀ i, 0 < f i) (m : ℕ) (hm : 0 < m) (L : ι → ℕ) :
    H A o x m L - penalty f L ≤ m * degree (H A o x) f := by
  have hb : BddAbove (scores (H A o x) f) := by
    rw [H_eq]
    exact bounded_scores (Profile.point_mono _ _) hd hf
  rw [mul_comm, ← div_le_iff₀ (by positivity : (0 : ℝ) < m)]
  exact le_csSup hb ⟨m, hm, L, rfl⟩

private theorem add_sups {s t : Set ℝ} {C : ℝ} (hs : s.Nonempty) (ht : t.Nonempty)
    (h : ∀ a ∈ s, ∀ b ∈ t, a + b ≤ C) : sSup s + sSup t ≤ C := by
  rw [← le_sub_iff_add_le]
  apply csSup_le hs
  intro a ha
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  exact csSup_le ht (fun b hb => le_sub_iff_add_le'.mpr (h a ha b hb))

theorem degree_contract [Infinite K] (x y : ι → X) (f g t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (h₁ : ∀ i, Dist.dist o (y i) = t i * Dist.dist o (x i))
    (h₂ : ∀ i, Dist.dist (y i) (x i) = (1 - t i) * Dist.dist o (x i))
    (hg : ∀ i, t i * f i ≤ g i) (hf₀ : ∀ i, 0 < f i) (hg₀ : ∀ i, 0 < g i)
    (hx : 0 < A.price (sites o x) 2) (hy : 0 < A.price (sites o y) 2) {s : ℝ} (hs : 0 ≤ s) :
    degree (H A o y) g - degree (H A o y) (fun i => g i + s) ≤
      degree (H A o x) f - degree (H A o x) (fun i => f i + s) := by
  let M := H A o (Sum.elim x y)
  let S : Finset (ι ⊕ ι) := univ.image Sum.inl
  obtain ⟨C, hC, hsec⟩ := H_sectors A o (Sum.elim x y) S
  have hpow := H_pow A o (Sum.elim x y)
  let c := Sum.elim f g
  let a := degree (H A o x) f
  let b := degree (H A o y) (fun i => g i + s)
  have ha (m : ℕ) (hm : 0 < m) (L : ι ⊕ ι → ℕ) : M m L - penalty c L ≤ m * a := by
    obtain ⟨R, hR⟩ := contract A o x y f g t ht ht' h₁ h₂ hg m L
    exact hR.trans (test_le_degree A o x f hx hf₀ m hm R)
  have hb (m : ℕ) (hm : 0 < m) (R : ι ⊕ ι → ℕ) (hR : ∀ i ∈ S, R i = 0) :
      M m R - penalty (fun i => c i + s) R ≤ m * b := by
    let V i := R (.inr i)
    have he : R = Sum.elim (0 : ι → ℕ) V := by
      funext i
      rcases i with i | i
      · exact hR (.inl i) (by simp [S])
      · rfl
    rw [he, show M m (Sum.elim 0 V) = H A o y m V from right_H m V A o x y]
    have hh := test_le_degree A o y (fun i => g i + s) hy (fun i => add_pos_of_pos_of_nonneg (hg₀ i) hs) m hm V
    simpa [penalty, c, b, Fintype.sum_sum_type] using hh
  have he : degree (H A o y) g + degree (H A o x) (fun i => f i + s) ≤ a + b := by
    apply add_sups (scores_nonempty _ _) (scores_nonempty _ _)
    rintro _ ⟨m, hm, L, rfl⟩ _ ⟨n, hn, R, rfl⟩
    have hL : ∀ i ∈ S, Sum.elim (0 : ι → ℕ) L i = 0 := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      rfl
    have hh := increase hC hs hpow hsec ha hb (R := Sum.elim R 0) hm hn hL
    simpa [M, right_H, left_H, penalty, c, Fintype.sum_sum_type] using hh
  unfold a b at he
  linarith

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
open Filter
open scoped Topology

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K] [Infinite K]
    {X : Type*} [PseudoMetricSpace X] (A : MatrixExponent.Prices.Atlas K X) (o : X)

theorem Q_contract (x y : ι → X) (f g t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (h₁ : ∀ i, Dist.dist o (y i) = t i * Dist.dist o (x i))
    (h₂ : ∀ i, Dist.dist (y i) (x i) = (1 - t i) * Dist.dist o (x i))
    (hg : ∀ i, t i * f i ≤ g i) (hf₀ : ∀ i, 0 < f i) (hg₀ : ∀ i, 0 < g i)
    (hx : 0 < A.price (sites o x) 2) (hy : 0 < A.price (sites o y) 2) {s : ℝ} (hs : 0 ≤ s) :
    Q A o y g - Q A o y (fun i => g i + s) ≤ Q A o x f - Q A o x (fun i => f i + s) := by
  have hl := (H_limit A o y hy g hg₀).sub
    (H_limit A o y hy _ (fun i => add_pos_of_pos_of_nonneg (hg₀ i) hs))
  have hu := (H_limit A o x hx f hf₀).sub
    (H_limit A o x hx _ (fun i => add_pos_of_pos_of_nonneg (hf₀ i) hs))
  refine le_of_tendsto_of_tendsto hl hu ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hp (i) : t i * (f i / N) ≤ g i / N := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hg i) hN.le
  have h := degree_contract A o x y _ _ t ht ht' h₁ h₂ hp (fun i => div_pos (hf₀ i) hN)
    (fun i => div_pos (hg₀ i) hN) hx hy (div_nonneg hs hN.le)
  simp only [← add_div] at h
  linarith only [h]

theorem Q_scale (x : ι → X) (f : ι → ℝ) (hf : ∀ i, 0 < f i)
    (hx : 0 < A.price (sites o x) 2) {r : ℝ} (hr : 0 < r) :
    Q A o x (fun i => r * f i) = Q A o x f - A.price (sites o x) 2 * Real.log r := by
  have he := H_limit A o x hx _ (fun i => mul_pos hr (hf i))
  have h := (H_limit A o x hx f hf).comp (tendsto_id.atTop_div_const hr)
  refine tendsto_nhds_unique he ((h.sub_const _).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply, id_eq]
  rw [Real.log_div hN.ne' hr.ne', show (fun i => f i / (N / r)) = (fun i => r * f i / N) by
    ext i; field_simp]
  ring

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Multi
end
end

section
universe u

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial

variable {K J : Type*} [Field K] {W : J → Type*}

def productIdeal (P : ∀ j, Ideal (MvPolynomial (W j) K)) : Ideal (MvPolynomial (Sigma W) K) :=
  ⨆ j, (P j).map (rename (Sigma.mk j))

namespace BlockProduct
variable {Z R : Type*} [CommRing R] [Algebra K R]

private theorem point [IsAlgClosed K] [Finite Z] (P : Ideal (MvPolynomial Z K)) [P.IsPrime]
    (p : MvPolynomial Z K) (hp : p ∉ P) : ∃ x ∈ zeroLocus K P, aeval x p ≠ 0 := by
  by_contra! h
  apply hp
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P]
  exact h

private def specialize (x : Z → K) : MvPolynomial Z K →ₐ[K] R :=
  (Algebra.ofId K R).comp (aeval x)

private theorem eliminate [IsAlgClosed K] [Finite Z] (P : Ideal (MvPolynomial Z K)) [P.IsPrime]
    (φ : MvPolynomial Z K →ₐ[K] R) (hφ : ∀ u ∈ P, φ u = 0)
    (n : ℕ) (u : Fin n → MvPolynomial Z K) (w : Fin n → R)
    (h : ∀ x ∈ zeroLocus K P, ∑ i, specialize x (u i) * w i = 0) :
    ∑ i, φ (u i) * w i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hm : u 0 ∈ P
    · rw [Fin.sum_univ_succ, hφ _ hm, zero_mul, zero_add]
      apply ih
      intro x hx
      have he : specialize (R := R) x (u 0) = 0 := by
        change algebraMap K R (aeval x (u 0)) = 0
        rw [hx _ hm, map_zero]
      simpa only [Fin.sum_univ_succ, he, zero_mul, zero_add] using h x hx
    obtain ⟨x, hx, hn⟩ := point P _ hm
    let c (i : Fin n) := -(aeval x (u 0))⁻¹ * aeval x (u i.succ)
    have e : w 0 = ∑ i : Fin n, algebraMap K R (c i) * w i.succ := by
      have H := h x hx
      rw [Fin.sum_univ_succ] at H
      simp only [c, map_mul, map_neg, mul_assoc, ← Finset.mul_sum]
      change w 0 = -algebraMap K R (aeval x (u 0))⁻¹ * ∑ i : Fin n, specialize x (u i.succ) * w i.succ
      rw [eq_neg_of_add_eq_zero_right H, neg_mul_neg, ← mul_assoc]
      change w 0 = (algebraMap K R (aeval x (u 0))⁻¹ * algebraMap K R (aeval x (u 0))) * w 0
      rw [← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
    let u' (i : Fin n) := u 0 * C (c i) + u i.succ
    have H (ψ : MvPolynomial Z K →ₐ[K] R) :
        (∑ i, ψ (u i) * w i) = ∑ i, ψ (u' i) * w i.succ := by
      rw [Fin.sum_univ_succ, e, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [show u' i = _ from rfl, map_add ψ, map_mul ψ, ← algebraMap_eq, ψ.commutes, add_mul, mul_assoc]
    rw [H]
    exact ih _ _ fun z hz => (H _).symm.trans (h z hz)

private def total (x : ∀ j, W j → R) : MvPolynomial (Sigma W) K →ₐ[K] R :=
  aeval (fun i => x i.1 i.2)

variable [DecidableEq J]

private def plug (x : ∀ j, W j → R) (j : J) (φ : MvPolynomial (W j) K →ₐ[K] R) :=
  total (K := K) (Function.update x j (fun v => φ (X v)))

private theorem expand (x : ∀ j, W j → R) (j : J) (p : MvPolynomial (Sigma W) K) :
    ∃ (n : ℕ) (u : Fin n → MvPolynomial (W j) K) (w : Fin n → R),
      ∀ φ : MvPolynomial (W j) K →ₐ[K] R, plug x j φ p = ∑ i, φ (u i) * w i := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨1, fun _ => 1, fun _ => algebraMap K R a, fun _ => by simp [plug, total]⟩
  | add a b ha hb =>
    obtain ⟨n, u, w, hu⟩ := ha
    obtain ⟨m, v, t, hv⟩ := hb
    refine ⟨n + m, Fin.append u v, Fin.append w t, fun φ => ?_⟩
    rw [map_add, hu, hv, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  | mul_X a i ha =>
    obtain ⟨n, u, w, hu⟩ := ha
    obtain ⟨i, v⟩ := i
    by_cases h : i = j
    · subst i
      refine ⟨n, fun i => u i * X v, w, fun φ => ?_⟩
      rw [map_mul, hu, Finset.sum_mul]
      simp only [plug, total, aeval_X, Function.update_self, map_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
    · refine ⟨n, u, fun t => w t * x i v, fun φ => ?_⟩
      rw [map_mul, hu, Finset.sum_mul]
      simp only [plug, total, aeval_X, Function.update_of_ne h, mul_assoc]

variable (P : ∀ j, Ideal (MvPolynomial (W j) K))

private abbrev Points := ∀ j, ↥(zeroLocus K (P j))

private def ev (x : Points P) : MvPolynomial (Sigma W) K →ₐ[K] K :=
  total (fun j => (x j).val)

omit [DecidableEq J] in
private theorem ev_rename (x : Points P) (j : J) (f : MvPolynomial (W j) K) :
    ev P x (rename (Sigma.mk j) f) = aeval (x j).val f := aeval_rename _ _ _

omit [DecidableEq J] in
private theorem ev_zero (x : Points P) {p : MvPolynomial (Sigma W) K} (hp : p ∈ productIdeal P) :
    ev P x p = 0 := by
  have h : productIdeal P ≤ RingHom.ker (ev P x) := by
    refine iSup_le fun j => Ideal.map_le_iff_le_comap.mpr fun f hf => ?_
    exact (ev_rename P x j f).trans ((x j).property f hf)
  exact h hp

variable [IsAlgClosed K] [∀ j, Finite (W j)] (hP : ∀ j, (P j).IsPrime)
include hP

omit [DecidableEq J] in
private theorem inhabited : Nonempty (Points P) := by
  have h (j : J) : (zeroLocus K (P j)).Nonempty := by
    let _ := hP j
    obtain ⟨x, hx, _⟩ := point (P j) 1 (hP j).one_notMem
    exact ⟨x, hx⟩
  exact ⟨fun j => ⟨(h j).choose, (h j).choose_spec⟩⟩

variable [Fintype J]

private theorem vanishes (p : MvPolynomial (Sigma W) K) (hp : ∀ x, ev P x p = 0) :
    p ∈ productIdeal P := by
  let R := MvPolynomial (Sigma W) K ⧸ productIdeal P
  let f := Ideal.Quotient.mkₐ K (productIdeal P)
  let φ (j : J) := f.comp (rename (Sigma.mk j))
  have hφ (j : J) (p : MvPolynomial (W j) K) (h : p ∈ P j) : φ j p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_iSup (fun j => (P j).map (rename (Sigma.mk j))) j) (Ideal.mem_map_of_mem _ h))
  let X' (s : Finset J) (x : Points P) (j : J) (t : W j) : R :=
    if j ∈ s then φ j (X t) else algebraMap K R ((x j).val t)
  have H (s : Finset J) (x : Points P) : total (X' s x) p = 0 := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have e : total (X' ∅ x) = (Algebra.ofId K R).comp (ev P x) := by
        apply algHom_ext
        rintro ⟨j, t⟩
        simp [total, ev, X']
      rw [e, AlgHom.comp_apply, hp, map_zero]
    | @insert j s hj ih =>
      let _ := hP j
      obtain ⟨n, u, w, he⟩ := expand (X' s x) j p
      have e : total (X' (insert j s) x) = plug (X' s x) j (φ j) := by
        unfold plug
        apply congrArg
        funext k t
        by_cases h : k = j
        · subst k; simp [X']
        · simp [X', h]
      rw [e, he]
      refine eliminate (P j) (φ j) (hφ j) n u w fun y hy => ?_
      rw [← he]
      let z := Function.update x j (⟨y, hy⟩ : zeroLocus K (P j))
      have h : plug (X' s x) j (specialize y) = total (X' s z) := by
        unfold plug
        apply congrArg
        funext k t
        by_cases h : k = j
        · subst k; simp [X', z, hj, specialize]
        · simp [X', z, h]
      rw [h, ih]
  obtain ⟨x⟩ := inhabited P hP
  have e : total (X' Finset.univ x) = f := by
    apply algHom_ext
    rintro ⟨j, t⟩
    simp [X', total, φ]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f p = 0
  rw [← e, H]

omit [IsAlgClosed K] [∀ j, Finite (W j)] [Fintype J] hP in
private theorem section_eval (x : Points P) (j : J) (p : MvPolynomial (Sigma W) K) :
    ∃ q : MvPolynomial (W j) K, ∀ y : zeroLocus K (P j),
      ev P (Function.update x j y) p = aeval y.val q := by
  obtain ⟨n, u, w, he⟩ := expand (fun i => (x i).val) j p
  refine ⟨∑ i, u i * C (w i), fun y => ?_⟩
  have e : ev P (Function.update x j y) = plug (fun i => (x i).val) j (aeval y.val) := by
    unfold ev plug
    apply congrArg
    funext k t
    by_cases h : k = j
    · subst k; simp
    · simp [h]
  rw [e, he]
  simp

private theorem common (p q : MvPolynomial (Sigma W) K) (x y : Points P)
    (hx : ev P x p ≠ 0) (hy : ev P y q ≠ 0) : ∃ z, ev P z (p * q) ≠ 0 := by
  have H (s : Finset J) : ∃ x y : Points P,
      ev P x p ≠ 0 ∧ ev P y q ≠ 0 ∧ ∀ i ∈ s, x i = y i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, y, hx, hy, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨x, y, hx, hy, e⟩ := ih
      obtain ⟨u, hu⟩ := section_eval P x j p
      obtain ⟨w, hw⟩ := section_eval P y j q
      have h₁ : u ∉ P j := by
        intro h
        apply hx
        simpa using (hu (x j)).trans ((x j).property _ h)
      have h₂ : w ∉ P j := by
        intro h
        apply hy
        simpa using (hw (y j)).trans ((y j).property _ h)
      let _ := hP j
      obtain ⟨z, hz, he⟩ := point (P j) (u * w) (fun h => ((hP j).mem_or_mem h).elim h₁ h₂)
      let a : zeroLocus K (P j) := ⟨z, hz⟩
      rw [map_mul] at he
      refine ⟨Function.update x j a, Function.update y j a, ?_, ?_, ?_⟩
      · rw [hu]; exact left_ne_zero_of_mul he
      · rw [hw]; exact right_ne_zero_of_mul he
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simp
        · have h : i ≠ j := fun he => hj (he ▸ hi)
          simpa [h] using e i hi
  obtain ⟨x, y, hx, hy, e⟩ := H Finset.univ
  have h : x = y := funext fun i => e i (Finset.mem_univ _)
  subst y
  exact ⟨x, by rw [map_mul]; exact mul_ne_zero hx hy⟩

end BlockProduct
open BlockProduct
variable [IsAlgClosed K] [∀ j, Finite (W j)] (P : ∀ j, Ideal (MvPolynomial (W j) K))
  (hP : ∀ j, (P j).IsPrime)

include hP

theorem productIdeal_prime [Finite J] : (productIdeal P).IsPrime := by
  classical
  let _ := Fintype.ofFinite J
  obtain ⟨x⟩ := inhabited P hP
  constructor
  · intro h
    have hh := ev_zero P x (show 1 ∈ productIdeal P by rw [h]; trivial)
    simp at hh
  · intro p q h
    by_contra! hn
    obtain ⟨x, hx⟩ := not_forall.mp (mt (vanishes P hP p) hn.1)
    obtain ⟨y, hy⟩ := not_forall.mp (mt (vanishes P hP q) hn.2)
    obtain ⟨z, hz⟩ := common P hP p q x y hx hy
    exact hz (ev_zero P z h)

theorem productIdeal_comap (j : J) : (productIdeal P).comap (rename (Sigma.mk j)) = P j := by
  classical
  let _ := hP j
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp (le_iSup (fun j => (P j).map (rename (Sigma.mk j))) j))
  intro p hp
  by_contra h
  obtain ⟨z, hz, hn⟩ := point (P j) p h
  obtain ⟨x⟩ := inhabited P hP
  let y := Function.update x j (⟨z, hz⟩ : zeroLocus K (P j))
  have he := ev_zero P y (show rename (Sigma.mk j) p ∈ productIdeal P from hp)
  rw [ev_rename] at he
  apply hn
  simpa [y] using he

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {J Z : Type} {W : J → Type}

private theorem mono_product : Monotone (productIdeal (K := K) (W := W)) := by
  intro p q h
  exact iSup_mono fun i => Ideal.map_mono (h i)

private theorem point_product (w : ∀ j, W j → K) :
    productIdeal (fun j => maxPoint (w j)) ≤ maxPoint (fun t : Sigma W => w t.1 t.2) := by
  refine iSup_le fun j => Ideal.map_le_iff_le_comap.mpr fun p hp => ?_
  change eval (fun t : Sigma W => w t.1 t.2) (rename (Sigma.mk j) p) = 0
  rw [eval_rename]
  exact hp

private theorem lengths [IsAlgClosed K] [Fintype J] [∀ j, Fintype (W j)]
    (I : ∀ j, Ideal (MvPolynomial (W j) K)) (w : ∀ j, W j → K) {B : Type} [Fintype B]
    (y : B → MvPolynomial (Sigma W) K)
    (h : Isolated (fun t : Sigma W => w t.1 t.2) (productIdeal I ⊔ Ideal.span (Set.range y)))
    {n : ℕ} (hc : ∀ j, ∃ p, I j ≤ p ∧ Chain p (maxPoint (w j)) n) :
    Fintype.card J * n ≤ Fintype.card B := by
  choose p hp hchain using hc
  have he (u v : ∀ j, Ideal (MvPolynomial (W j) K))
      (hu : ∀ j, (u j).IsPrime) (hv : ∀ j, (v j).IsPrime) (he : productIdeal u = productIdeal v) : u = v := by
    funext j
    rw [← productIdeal_comap u hu j, ← productIdeal_comap v hv j, he]
  have chain := Chain.product productIdeal mono_product (fun u hu => productIdeal_prime u hu) he
    (fun j => RingHom.ker_isPrime (eval (w j))) hchain
  exact (chain.weaken (point_product w)).equations y h (mono_product hp)

private theorem threshold (L N : ℕ) (h : 0 < L) :
    ∃ d ≤ N, N ≤ L * (N - d) ∧ (L - 1) * N < L * (d + 1) := by
  let A := (L - 1) * N
  let d := A / L
  have hd : L * d ≤ A := Nat.mul_div_le A L
  have ht : A < (d + 1) * L := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self d)
  have ha : A + N = L * N := by
    unfold A
    rw [← Nat.succ_mul, show (L - 1).succ = L by omega]
  refine ⟨d, Nat.le_of_mul_le_mul_left (hd.trans (by omega)) h, ?_, ?_⟩
  · rw [Nat.mul_sub_left_distrib]; omega
  · rwa [mul_comm L]

theorem local_cut [CharZero K] [IsAlgClosed K] [Fintype J] [Fintype Z]
    [∀ j, Fintype (W j)] [Nonempty J]
    (I : ∀ j, Ideal (MvPolynomial (Z ⊕ W j) K)) (β : Z → K) (w : ∀ j, W j → K)
    (joint : Isolated (Sum.elim β (fun x => w x.1 x.2)) (diagonalIdeal I))
    (fiber : ∀ j, Isolated (Sum.elim β (w j)) (I j ⊔ Ideal.span (Set.range (offset β)))) :
    ∃ (j : J) (d : ℕ), d ≤ Fintype.card Z ∧ Fintype.card Z ≤ Fintype.card J * (Fintype.card Z - d) ∧
      ∃ A : Fin d → Z → ℚ, Isolated (Sum.elim β (w j))
        (I j ⊔ Ideal.span (Set.range (fun t => comb (offset β) (A t)))) := by
  obtain ⟨d, hd, hsize, hmax⟩ := threshold (Fintype.card J) (Fintype.card Z) Fintype.card_pos
  have ex : ∃ j, ∀ p, I j ≤ p → ¬Chain p (maxPoint (Sum.elim β (w j))) (d + 1) := by
    by_contra! hh
    let k := Classical.arbitrary J
    have hc := lengths I (fun j => Sum.elim β (w j)) (difference k) (joint.separate k) hh
    have he : Fintype.card {j // j ≠ k} = Fintype.card J - 1 := by simp
    rw [Fintype.card_prod, he] at hc
    exact hmax.not_ge hc
  obtain ⟨j, hj⟩ := ex
  exact ⟨j, d, hd, hsize, cut _ _ (fiber j) hj⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open PrimeSpectrum Topology
variable {K W : Type*} [Field K]

private def polyPoint (x : K) : PrimeSpectrum (Polynomial K) :=
  ⟨RingHom.ker (Polynomial.evalRingHom x), RingHom.ker_isPrime _⟩

private def coord (i : W) : Polynomial K →+* MvPolynomial W K :=
  (Polynomial.aeval (MvPolynomial.X i)).toRingHom

private theorem presented [Finite W] (i : W) : (coord (K := K) i).FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K (Polynomial K))
  have he : (coord i).comp (algebraMap K (Polynomial K)) = algebraMap K (MvPolynomial W K) := by
    ext1 t
    exact AlgHom.commutes (Polynomial.aeval (MvPolynomial.X i : MvPolynomial W K)) t
  rw [he, RingHom.finiteType_algebraMap]
  infer_instance

private theorem eval_coord (i : W) (x : W → K) (f : Polynomial K) :
    MvPolynomial.eval x (coord i f) = f.eval (x i) := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) (MvPolynomial.X i) f
  simpa [coord, MvPolynomial.aeval_eq_eval] using h.symm

private theorem projected [Finite W] [IsAlgClosed K] (P : Set (MvPolynomial W K)) (i : W) (t : K) :
    polyPoint t ∈ comap (coord i) '' zeroLocus P ↔
      ∃ x : W → K, (∀ p ∈ P, MvPolynomial.eval x p = 0) ∧ x i = t := by
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hm
    have h (p) (hp : p ∈ q.asIdeal) : MvPolynomial.eval x p = 0 := by
      have h := hle hp
      rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_eq_eval] at h
      exact h
    refine ⟨x, fun p hp => h p (hq hp), ?_⟩
    let f := Polynomial.X - Polynomial.C t
    have hf : f ∈ (comap (coord i) q).asIdeal := by
      rw [he]
      change f.eval t = 0
      simp [f]
    have hh := h (coord i f) hf
    simpa [eval_coord, f, sub_eq_zero] using hh
  · rintro ⟨x, hx, rfl⟩
    let q : PrimeSpectrum (MvPolynomial W K) :=
      ⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime _⟩
    refine ⟨q, fun p hp => hx p hp, PrimeSpectrum.ext ?_⟩
    ext f
    change MvPolynomial.eval x (coord i f) = 0 ↔ f.eval (x i) = 0
    rw [eval_coord]

private theorem constructible_projection [Finite W] (P : Set (MvPolynomial W K)) (i : W) :
    IsConstructible (comap (coord i) '' zeroLocus P) := by
  apply isConstructible_comap_image (presented i)
  have hc := (isClosed_zeroLocus P).isOpen_compl
  have h : IsRetrocompact (zeroLocus P)ᶜ := fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _
  simpa using (h.isConstructible hc).compl

private theorem basic_thin (s : BasicConstructibleSetData (Polynomial K)) (T : Set K)
    (ht : T.Infinite) (h : ∀ x ∈ T, polyPoint x ∉ s.toSet) :
    (polyPoint ⁻¹' s.toSet).Finite := by
  classical
  by_cases hx : ∃ j, s.g j ≠ 0
  · obtain ⟨j, hj⟩ := hx
    apply (Polynomial.finite_setOfPred_isRoot hj).subset
    intro y hy
    exact hy.1 ⟨j, rfl⟩
  push Not at hx
  have hf : s.f = 0 := by
    by_contra he
    apply ht
    refine (Polynomial.finite_setOfPred_isRoot he).subset (fun x hxt => ?_)
    by_contra hn
    apply h x hxt
    constructor
    · rintro _ ⟨j, rfl⟩
      rw [hx]
      exact (polyPoint x).asIdeal.zero_mem
    · exact fun hh => hn (hh (Set.mem_singleton _))
  apply Set.finite_empty.subset
  intro x h
  apply h.2
  rintro _ rfl
  rw [hf]
  exact (polyPoint x).asIdeal.zero_mem

theorem finite_projection [Finite W] [IsAlgClosed K] (P : Set (MvPolynomial W K)) (i : W)
    (T : Set K) (ht : T.Infinite) (ha : ∀ x, (∀ p ∈ P, MvPolynomial.eval x p = 0) → x i ∉ T) :
    {t | ∃ x : W → K, (∀ p ∈ P, MvPolynomial.eval x p = 0) ∧ x i = t}.Finite := by
  obtain ⟨D, hD⟩ := exists_constructibleSetData_iff.mpr (constructible_projection P i)
  have hs : (polyPoint ⁻¹' D.toSet).Finite := by
    simp only [ConstructibleSetData.toSet, Set.preimage_iUnion]
    apply D.finite_toSet.biUnion
    intro s hs
    apply basic_thin s T ht
    intro t ht' he
    have hz : polyPoint t ∈ D.toSet := Set.mem_iUnion₂.mpr ⟨s, hs, he⟩
    rw [hD, projected] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ha x hx ht'
  rw [hD] at hs
  exact hs.subset (fun t hx => (projected P i t).mpr hx)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
variable {K L E : Type u} [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
  {σ : Type} {c : σ → L} (hc : AlgebraicIndependent K c)
  {t : E} (ht : Transcendental L t) {a : σ → E} {G : σ → MvPolynomial σ K}
  (h : ∀ i, aeval a (G i) = t * algebraMap L E (c i))

include hc ht h in
theorem independent_ray : AlgebraicIndependent K (fun i => aeval a (G i)) := by
  let P := aeval (R := K) (fun i => Polynomial.X * Polynomial.C (c i))
  have param : ((Polynomial.aeval t).restrictScalars K).comp P =
      aeval (fun i => aeval a (G i)) := by
    ext i
    simp [P, h]
    exact mul_comm _ _
  have one : ((Polynomial.aeval (1 : L)).restrictScalars K).comp P = aeval c := by
    ext i
    simp [P]
  rw [algebraicIndependent_iff_injective_aeval, ← param]
  intro x y he
  have he' : P x = P y := (transcendental_iff_injective.mp ht) he
  apply algebraicIndependent_iff_injective_aeval.mp hc
  rw [← one]
  exact congrArg (Polynomial.aeval (1 : L)) he'

include hc ht h in
theorem algebraic_ray [Fintype σ] [CharZero E]
    (ha : IntermediateField.adjoin L (insert t (Set.range a)) = ⊤) :
    Algebra.IsAlgebraic (IntermediateField.adjoin L {t}) E := by
  classical
  let M := IntermediateField.adjoin L {t}
  have unit := isUnit_jacobian G a (independent_ray hc ht h)
  constructor
  intro z
  by_contra hz
  have ind : AlgebraicIndependent M (fun _ : Unit => z) := algebraicIndependent_unique_type_iff.mpr hz
  obtain ⟨d, hd⟩ := derivation_of_independent ind (fun _ => 1)
  let D := d.restrictScalars L
  have hdt : D t = 0 := d.map_algebraMap (⟨t, IntermediateField.subset_adjoin L _ (by simp)⟩ : M)
  have eval (i : σ) : D (aeval a (G i)) = 0 := by
    rw [h, D.leibniz, hdt, D.map_algebraMap, smul_zero, smul_zero, add_zero]
  have killed : (fun i => D (a i)) = 0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr unit
    rw [Matrix.mulVec_zero]
    funext i
    exact (derivation_aeval (D.restrictScalars K) a (G i)).symm.trans (eval i)
  have zero (z : E) (hm : z ∈ IntermediateField.adjoin L (insert t (Set.range a))) : D z = 0 := by
    induction hm using IntermediateField.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | ⟨j, rfl⟩
      · exact hdt
      · exact congrFun killed j
    | algebraMap z => exact D.map_algebraMap z
    | add z w _ _ hz hw => rw [map_add, hz, hw, add_zero]
    | inv z _ hz => rw [D.leibniz_inv, hz, smul_zero]
    | mul z w _ _ hz hw => rw [D.leibniz, hz, hw, smul_zero, smul_zero, add_zero]
  exact one_ne_zero ((hd ()).symm.trans (zero z (by rw [ha]; trivial)))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open scoped Classical
variable {F K W : Type*} [Field F] [Field K] [Algebra F K]

def slice (P : Set (MvPolynomial W K)) (b : W → Option F) : Set (W → K) :=
  {x | (∀ p ∈ P, MvPolynomial.eval x p = 0) ∧ ∀ j t, b j = some t → x j = algebraMap F K t}

private def equations (P : Set (MvPolynomial W K)) (b : W → Option F) :=
  P ∪ {p | ∃ j t, b j = some t ∧ p = MvPolynomial.X j - MvPolynomial.C (algebraMap F K t)}

private theorem equations_iff (P : Set (MvPolynomial W K)) (b : W → Option F) (x : W → K) :
    (∀ p ∈ equations P b, MvPolynomial.eval x p = 0) ↔ x ∈ slice P b := by
  constructor
  · intro h
    refine ⟨fun p hp => h _ (.inl hp), fun j t ht => ?_⟩
    simpa [sub_eq_zero] using h _ (.inr ⟨j, t, ht, rfl⟩)
  · rintro ⟨h, h'⟩ p (hp|⟨j, t, ht, rfl⟩)
    · exact h _ hp
    · simp [h' j t ht]

private theorem single_slice [Finite W] [Infinite F] [IsAlgClosed K]
    (P : Set (MvPolynomial W K)) (b : W → Option F) (hb : (slice P b).Nonempty) (i : W) :
    ∃ b' : W → Option F, (slice P b').Nonempty ∧ slice P b' ⊆ slice P b ∧
      ((fun x => x i) '' slice P b').Finite := by
  by_cases hh : ∃ x ∈ slice P b, ∃ t, x i = algebraMap F K t
  · obtain ⟨x, hx, t, ht⟩ := hh
    let b' := Function.update b i (some t)
    have he (y : W → K) (hy : y ∈ slice P b') : y i = x i :=
      (hy.2 i t (by simp [b'])).trans ht.symm
    refine ⟨b', ⟨x, hx.1, ?_⟩, ?_, ?_⟩
    · intro j s hs
      by_cases hj : j = i
      · subst j
        have : t = s := by simpa [b'] using hs
        rwa [← this]
      · exact hx.2 j s (by simpa [b', hj] using hs)
    · intro y hy
      refine ⟨hy.1, fun j s hs => ?_⟩
      by_cases hj : j = i
      · subst j; exact (he y hy).trans (hx.2 i s hs)
      · exact hy.2 j s (by simpa [b', hj] using hs)
    · apply (Set.finite_singleton (x i)).subset
      rintro _ ⟨y, hy, rfl⟩
      exact he y hy
  · refine ⟨b, hb, Set.Subset.rfl, ?_⟩
    have hp := finite_projection (equations P b) i (Set.range (algebraMap F K))
      (Set.infinite_range_of_injective (algebraMap F K).injective) (by
        rintro x hx ⟨t, ht⟩
        exact hh ⟨x, (equations_iff P b x).mp hx, t, ht.symm⟩)
    refine hp.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, (equations_iff P b x).mpr hx, rfl⟩

theorem finite_slice (F : Type*) [Field F] [Infinite F] {K W : Type*}
    [Field K] [Algebra F K] [IsAlgClosed K] [Finite W] (P : Set (MvPolynomial W K))
    (h : ∃ x, ∀ p ∈ P, MvPolynomial.eval x p = 0) :
    ∃ b : W → Option F, (slice P b).Nonempty ∧ (slice P b).Finite := by
  let _ := Fintype.ofFinite W
  have step (s : Finset W) : ∃ b : W → Option F, (slice P b).Nonempty ∧
      ∀ i ∈ s, ((fun x => x i) '' slice P b).Finite := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x, hx⟩ := h
      exact ⟨fun _ => none, ⟨x, hx, by simp⟩, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨b, hb, hs⟩ := ih
      obtain ⟨b', hb', hle, hi⟩ := single_slice P b hb i
      refine ⟨b', hb', fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi
      · exact (hs j hj).subset (Set.image_mono hle)
  obtain ⟨b, hb, hs⟩ := step Finset.univ
  exact ⟨b, hb, (Set.Finite.pi' (fun j => hs j (Finset.mem_univ _))).subset
    (fun x hx _ => ⟨x, hx, rfl⟩)⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
open Minimum Profile

variable {D : Vec → ℝ} {P : PairPrices} {v : Vec} {R : Vec → ℝ} {i j k : Fin 3}

private theorem Root.upper (h : Root D v R P) (hv : Positive v) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (x : Vec) (hx : Positive x) :
    R x ≤ intercept P (opposite v) (criticalWidth v) i +
      Profile.residual D v i * Real.log (x i / criticalWidth v i) +
      (v j)⁻¹ * Real.log (x j + x i) + (v k)⁻¹ * Real.log (x k + x i) := by
  have hu := critical_pos hv
  have hd := opposite_pos hv
  have h₁ := (h.family.envelope hu hd hij (hx i) (hx j)).2
  have h₂ := (h.family.envelope hu hd hik (hx i) (hx k)).2
  apply le_of_mul_le_mul_left _ (hd i)
  refine (h.chord _ _ _ hij hik hjk x hx).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr (hv j)).le)
    (mul_le_mul_of_nonneg_left h₂ (inv_pos.mpr (hv k)).le)).trans_eq ?_
  unfold model Profile.residual
  rw [opposite_eq v hij hik hjk]
  ring

private theorem near_cost (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (r : ℝ) (x : Vec) :
    cost (near i r / v) x = (v i)⁻¹ * x i + r * (v j)⁻¹ * x j + r * (v k)⁻¹ * x k := by
  change mass _ = _
  rw [mass_eq _ hij hik hjk]
  simp only [Pi.div_apply, near, ite_true, ite_eq_right hij.symm, ite_eq_right hik.symm, div_eq_mul_inv, one_mul]

private theorem scaled_max {u a b x : ℝ} (hu : 0 < u) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    b * Real.log (x / u) - a * x ≤ b * Real.log (b / (a * u)) - b := by
  rw [Real.log_div hx.ne' hu.ne', ← div_div, Real.log_div (div_pos hb ha).ne' hu.ne']
  linarith only [log_max hb ha hx]

private theorem unit_max {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    Real.log x - r * x ≤ -Real.log r - 1 := by
  simpa only [one_mul, one_div, Real.log_inv] using log_max zero_lt_one hr hx

theorem Root.axis_upper (h : Root D v R P) (hv : Positive v) (i : Fin 3)
    (hb : 0 < Profile.residual D v i) {r : ℝ} (hr : 0 < r) (ha : 0 < (v i)⁻¹ - r * opposite v i) :
    variational R (D v⁻¹) (near i r / v) + opposite v i * Real.log r ≤
      intercept P (opposite v) (criticalWidth v) i + Profile.residual D v i *
        Real.log (Profile.residual D v i / (((v i)⁻¹ - r * opposite v i) * criticalWidth v i)) := by
  let j := i + 1
  let k := i + 2
  have hij : i ≠ j := by unfold j; omega
  have hik : i ≠ k := by unfold k; omega
  have hjk : j ≠ k := by unfold j k; omega
  apply le_sub_iff_add_le.mp
  apply variational_le
  intro x hx
  have h₁ := scaled_max (critical_pos hv i) ha hb (hx i)
  have h₂ := mul_le_mul_of_nonneg_left (unit_max hr (add_pos (hx j) (hx i))) (inv_pos.mpr (hv j)).le
  have h₃ := mul_le_mul_of_nonneg_left (unit_max hr (add_pos (hx k) (hx i))) (inv_pos.mpr (hv k)).le
  have hu := h.upper hv hij hik hjk x hx
  rw [near_cost hij hik hjk]
  simp only [Profile.residual, opposite_eq v hij hik hjk] at hu h₁ ⊢
  linarith only [hu, h₁, h₂, h₃]

theorem Root.axis_lower (h : Root D v R P) (hv : Positive v) (i : Fin 3)
    (hb : 0 < Profile.residual D v i) {r : ℝ} (hr : 0 < r) :
    axisValue D v P i - r * (v (i + 2))⁻¹ * (Profile.residual D v i * v i) ≤
      variational R (D v⁻¹) (near i r / v) + opposite v i * Real.log r := by
  let j := i + 1
  let k := i + 2
  have hij : i ≠ j := by unfold j; omega
  have hik : i ≠ k := by unfold k; omega
  have hjk : j ≠ k := by unfold j k; omega
  let X := Profile.residual D v i * v i
  have hX : 0 < X := mul_pos hb (hv i)
  let x : Vec := fun l => if l = i then X else if l = j then r⁻¹ else X + r⁻¹
  have hx : Positive x := by intro l; unfold x; split_ifs <;> positivity
  have hxi : x i = X := by simp [x]
  have hxj : x j = r⁻¹ := by simp [x, hij.symm]
  have hxk : x k = X + r⁻¹ := by simp [x, hik.symm, hjk.symm]
  have hu := (h.family.envelope (critical_pos hv) (opposite_pos hv) hij (hx i) (hx j)).1
  have hp := h.pairing _ _ _ hij hik hjk x hx (by rw [hxi, hxj, hxk])
  have hs : Positive (near i r / v) := by
    intro l
    apply div_pos _ (hv l)
    unfold near
    split <;> positivity
  have he := h.growth.lower hs hx
  have hcost : cost (near i r / v) x = D v⁻¹ + r * (v k)⁻¹ * X := by
    rw [near_cost hij hik hjk, hxi, hxj, hxk]
    have hi : (v i)⁻¹ * X = Profile.residual D v i := by
      unfold X; rw [mul_left_comm, inv_mul_cancel₀ (hv i).ne', mul_one]
    have ht (a : ℝ) : r * a * r⁻¹ = a := by rw [mul_right_comm, mul_inv_cancel₀ hr.ne', one_mul]
    rw [hi, mul_add, ht, ht, Profile.residual, opposite_eq v hij hik hjk]
    ring
  rw [hcost] at he
  have hlo := hu.trans hp
  rw [model, hxi, hxj, Real.log_inv] at hlo
  have heq : X / criticalWidth v i = Profile.residual D v i / ((v i)⁻¹ * criticalWidth v i) := by
    simp [X, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]
  rw [heq] at hlo
  change axisValue D v P i - r * (v k)⁻¹ * X ≤ _
  unfold axisValue Profile.residual at *
  linarith only [hlo, he]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
open Profile Minimum Set Filter
open scoped Topology

variable {F : Type} [Field F] {D : Vec → ℝ} {R : Vec → Vec → ℝ}
  {P : PairPrices} {v : Vec}

private theorem near_potential (i : Fin 3) (r : ℝ) :
    potential (adjusted D R) v (near i r) =
      variational (R v⁻¹) (D v⁻¹) (near i r / v) + opposite v i * Real.log r -
        (mass v)⁻¹ * Real.log (1 + 2 * r) := by
  unfold potential adjusted opposite mass
  fin_cases i <;> simp [near, Fin.sum_univ_three] <;> ring_nf

theorem Root.axis_limit (h : Root D v (R v⁻¹) P) (hd : StarTripod F D)
    (hv : Positive v) (i : Fin 3) :
    Tendsto (fun r => potential (adjusted D R) v (near i r)) (𝓝[>] 0)
      (𝓝 (axisValue D v P i)) := by
  let a := (v i)⁻¹
  let d := opposite v i
  let B := Profile.residual D v i
  let u := criticalWidth v i
  let C := intercept P (opposite v) (criticalWidth v) i
  have ha : 0 < a := inv_pos.mpr (hv i)
  have hB : 0 < B := (residual_bounds hd hv i).1
  have hu : 0 < u := critical_pos hv i
  let lo (r : ℝ) := axisValue D v P i - r * (v (i + 2))⁻¹ * (B * v i)
  let hi (r : ℝ) := C + B * Real.log (B / ((a - r * d) * u))
  let g (r : ℝ) := variational (R v⁻¹) (D v⁻¹) (near i r / v) + d * Real.log r
  have hlo : ContinuousAt lo 0 := by unfold lo; fun_prop
  have hhi : ContinuousAt hi 0 := by
    unfold hi
    fun_prop (disch := simp [ha.ne', hu.ne', hB.ne'])
  have hl₀ : lo 0 = axisValue D v P i := by simp [lo]
  have hh₀ : hi 0 = axisValue D v P i := by simp [hi, axisValue, C, B, a, u]
  have hn : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < a - r * d := by
    have he : ContinuousAt (fun r : ℝ => a - r * d) 0 := by fun_prop
    exact he.continuousWithinAt.eventually_const_lt (by simpa using ha)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (axisValue D v P i)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hl₀ ▸ hlo.continuousWithinAt.tendsto) (hh₀ ▸ hhi.continuousWithinAt.tendsto) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact h.axis_lower hv i hB hr
    · filter_upwards [self_mem_nhdsWithin, hn] with r hr ha'
      exact h.axis_upper hv i hB hr ha'
  have hx : ContinuousAt (fun r : ℝ => (mass v)⁻¹ * Real.log (1 + 2 * r)) 0 := by
    fun_prop (disch := norm_num)
  simp_rw [near_potential]
  simpa only [mul_zero, add_zero, Real.log_one, sub_zero, g] using hg.sub hx.continuousWithinAt

def Contracts (D : Vec → ℝ) (R : Vec → Vec → ℝ) : Prop :=
  ∀ v w s, Positive v → Positive w → Positive s → v ≤ w → ∀ t : ℝ, 0 < t →
    adjusted D R w s - adjusted D R w (s + t • w) ≤
      adjusted D R v s - adjusted D R v (s + t • v)

theorem uniform_of_contraction (hd : StarTripod F D)
    (h : ∀ v, Positive v → ∃ P, Root D v (R v⁻¹) P) (hc : Contracts D R) :
    Face.Uniform (defect D) := by
  have hp {v s : Vec} (hv : Positive v) (hs : Positive s) : Positive (s / v) :=
    fun i => div_pos (hs i) (hv i)
  have hr : Radial D (adjusted D R) := by
    refine ⟨?_, ?_, hc⟩
    · intro v hv
      obtain ⟨P, hP⟩ := h v hv
      exact hP.growth.continuous.comp (by fun_prop (disch := exact (hv _).ne'))
        (fun _ hs => hp hv hs)
    · intro v s hv hs t ht
      obtain ⟨P, hP⟩ := h v hv
      unfold adjusted
      rw [show (t • s) / v = t • (s / v) by ext i; simp [mul_div_assoc]]
      exact hP.growth.log_scale (hp hv hs) ht
  apply hr.uniform hd
  apply axisLimits hd
  intro v hv
  obtain ⟨P, hP⟩ := h v hv
  exact ⟨P, hP.family, hP.axis_limit hd hv⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Energy
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Twig
open Energy Minimum Profile

variable {K : Type} [Field K] {A : MatrixExponent.Prices.Atlas K Twig}

private theorem adjusted_eq {v : Vec} (hv : Positive v) (s : Vec) :
    adjusted (label A) (rootPrices A) v s = Multi.Q A origin (mark v⁻¹) (s / v) := by
  unfold Multi.Q
  rw [← rootPlacement,
    root_label A (a := v⁻¹) (fun i => inv_pos.mpr (hv i))]
  rfl

variable [Infinite K]

private theorem Homogeneous.contracts (hA : Homogeneous A) : Contracts (label A) (rootPrices A) := by
  intro v w s hv hw hs hvw t ht
  have hp (z : Vec) (hz : Positive z) : Positive z⁻¹ := fun i => inv_pos.mpr (hz i)
  have hl (z : Vec) (hz : Positive z) : 0 < A.price (Multi.sites origin (mark z⁻¹)) 2 := by
    rw [← rootPlacement, root_label A (hp z hz)]
    exact hA.star.pos _ (hp z hz)
  have hm (z : Vec) (hz : Positive z) (i) : Dist.dist origin (mark z⁻¹ i) = (z i)⁻¹ := by
    simp [mark, radius, (hz i).le]
  have hd (z : Vec) (hz : Positive z) :
      (s + t • z) / z = (fun i => (s / z) i + t) := by
    funext i
    simp [add_div, (hz i).ne']
  rw [adjusted_eq hw, adjusted_eq hw, adjusted_eq hv, adjusted_eq hv, hd w hw, hd v hv]
  refine Multi.Q_contract A origin (mark v⁻¹) (mark w⁻¹) (s / v) (s / w) (v / w)
    (fun i => (div_pos (hv i) (hw i)).le) (fun i => (div_le_one (hw i)).mpr (hvw i))
    ?_ ?_ ?_ (fun i => div_pos (hs i) (hv i)) (fun i => div_pos (hs i) (hw i))
    (hl v hv) (hl w hw) ht.le
  · intro i
    rw [hm v hv, hm w hw, Pi.div_apply]
    field_simp [(hv i).ne', (hw i).ne']
  · intro i
    rw [hm v hv, mark_dist (hp w hw) (hp v hv), ite_eq_left rfl]
    simp only [Pi.inv_apply, Pi.div_apply]
    rw [abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ (hv i) (hvw i)))]
    field_simp [(hv i).ne', (hw i).ne']; ring
  · intro i
    apply le_of_eq
    simp only [Pi.div_apply]
    field_simp [(hv i).ne', (hw i).ne']

theorem Homogeneous.uniform (hA : Homogeneous A) : Face.Uniform (defect (label A)) := by
  apply uniform_of_contraction hA.star _ hA.contracts
  intro v hv
  refine ⟨_, root A hA hv ?_⟩
  apply family A (mark v⁻¹) _ _ (critical_pos hv) (opposite_pos hv)
  intro i j k hij hik hjk
  have ha : Positive v⁻¹ := fun l => inv_pos.mpr (hv l)
  rw [mark_dist ha ha, ite_eq_right hjk, opposite_eq v hij hik hjk]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Twig
end
end

section
universe u

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open scoped Classical

abbrev Affine (I : Type) (F : Type*) := F × (I → F)

structure Equation (I : Type) (F : Type*) where
  left : Affine I F
  right : Affine I F
  value : Affine I F

variable {I : Type} [Fintype I] {F K : Type*} [Field F] [Field K] [Algebra F K]

namespace Affine

def eval (a : Affine I F) (x : I → K) : K :=
  algebraMap F K a.1 + ∑ i, algebraMap F K (a.2 i) * x i

def const (x : F) : Affine I F := (x, 0)
def coord (i : I) : Affine I F := (0, fun j => if j = i then 1 else 0)

@[simp] theorem eval_const (z : F) (x : I → K) : (const z).eval x = algebraMap F K z := by
  simp [eval, const]

@[simp] theorem eval_coord (i : I) (x : I → K) : (coord (F:=F) i).eval x = x i := by
  simp [eval, coord, apply_ite]

@[simp] theorem eval_add (a b : Affine I F) (x : I → K) :
    eval (a + b) x = a.eval x + b.eval x := by
  simp [eval, add_mul, Finset.sum_add_distrib, add_add_add_comm]

@[simp] theorem eval_sub (a b : Affine I F) (x : I → K) :
    eval (a - b) x = a.eval x - b.eval x := by
  simp only [eval, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  abel

def poly (a : Affine I F) : MvPolynomial I F :=
  MvPolynomial.C a.1 + ∑ i, MvPolynomial.C (a.2 i) * MvPolynomial.X i

@[simp] theorem aeval_poly (a : Affine I F) (x : I → K) :
    MvPolynomial.aeval x a.poly = a.eval x := by
  simp [poly, eval]

end Affine

def Equation.holds (a : Equation I F) (x : I → K) := a.left.eval x * a.right.eval x = a.value.eval x

def Equation.poly (a : Equation I F) : MvPolynomial I F :=
  a.left.poly * a.right.poly - a.value.poly

theorem Equation.zero (a : Equation I F) (x : I → K) :
    MvPolynomial.aeval x a.poly = 0 ↔ a.holds x := by
  simp only [Equation.poly, map_sub, map_mul, Affine.aeval_poly, sub_eq_zero, holds]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset
open scoped Classical

theorem packet_cover {F : Type*} [Field F] {n : ℕ} (hn : 0 < n)
    {ι : Type*} {w : ι → ℝ} {S : Finset ι} {A : ι → Verifier F n} {c : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ i ∈ S, (A i).cost c)
    (gap : Gap w (fun i => (A i).accept) Correct S) :
    ∃ B : Finset (Finset (Path F n)),
      (∀ t ∈ B, 0 < t.card ∧ t.card ≤ S.card ∧ (∀ p ∈ t, (p.code.length : ℝ) ≤ c) ∧
        ∀ y, (∀ p ∈ t, p.accept y) → Correct y) ∧
      ∀ x, Correct x → ∃ t ∈ B, ∀ p ∈ t, p.accept x := by
  let paths := S.biUnion fun i => (A i).toFinset
  let sound (t : Finset (Path F n)) := ∀ y, (∀ p ∈ t, p.accept y) → Correct y
  refine ⟨paths.powerset.filter (fun t => t.card ≤ S.card ∧ sound t), ?_, ?_⟩
  · intro t ht
    obtain ⟨ht, hs, hy⟩ := mem_filter.mp ht
    refine ⟨?_, hs, ?_, hy⟩
    · by_contra! he
      have hempty : t = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
      let y : Index n → F := fun i => if i.1 = 2 then 1 else 0
      have h := hy y (by simp [hempty]) ⟨0, hn⟩ ⟨0, hn⟩
      simp [y] at h
    · intro p hp
      obtain ⟨i, hi, hp⟩ := mem_biUnion.mp (mem_powerset.mp ht hp)
      exact hc i hi p (List.mem_toFinset.mp hp)
  · intro x hx
    let I := S.filter (fun i => (A i).accept x)
    have ex (i : ↥I) : ∃ p ∈ A i.val, p.accept x := (mem_filter.mp i.property).2
    choose f hf ha using ex
    let t := I.attach.image f
    refine ⟨t, mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact mem_biUnion.mpr ⟨i.val, (mem_filter.mp i.property).1, List.mem_toFinset.mpr (hf i)⟩
    · exact card_image_le.trans (card_attach.le.trans (card_filter_le ..))
    · intro y hy
      by_contra hn
      refine (gap x y hx hn).not_ge (sum_le_sum fun i hi => ?_)
      by_cases he : (A i).accept x
      · let j : ↥I := ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
        have h : (A i).accept y := ⟨f j, hf j, hy _ (mem_image.mpr ⟨j, mem_attach _ _, rfl⟩)⟩
        simp [he, h]
      · by_cases h : (A i).accept y <;> simp [he, h, hw i hi]
    · intro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact ha i

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open scoped Classical

namespace Instruction
variable {I : Type} [Fintype I] {n t : ℕ} {F : Type*} [Field F]

def needs : Instruction F n t → Prop
  | .ne .. | .div .. => True
  | _ => False

def denominator (x : Index n → F) (w : Fin t → F) : Instruction F n t → F
  | .ne a b => a.eval x w - b.eval x w
  | .div _ b _ => b.eval x w
  | _ => 1

variable (r : Operand F n t → Affine I F) (s : Affine I F)

def emit : Instruction F n t → List (Equation I F)
  | .eq a b => [⟨r a, Affine.const 1, r b⟩]
  | .ne a b => [⟨r a - r b, s, Affine.const 1⟩]
  | .op .add a b c => [⟨r a + r b, Affine.const 1, r c⟩]
  | .op .sub a b c => [⟨r a - r b, Affine.const 1, r c⟩]
  | .op .mul a b c => [⟨r a, r b, r c⟩]
  | .div a b c => [⟨r c, r b, r a⟩, ⟨r b, s, Affine.const 1⟩]

omit [Fintype I] in
theorem emit_length (i : Instruction F n t) : (i.emit r s).length ≤ 2 := by
  cases i <;> first | exact le_rfl | exact Nat.one_le_ofNat | rename_i f a b c; cases f <;> exact one_le_two

theorem nonzero {x : Index n → F} {w : Fin t → F} (i : Instruction F n t) (hi : i.holds x w) :
    i.denominator x w ≠ 0 := by
  cases i with
  | eq | op => exact one_ne_zero
  | ne => exact sub_ne_zero.mpr hi
  | div => exact hi.1

theorem emit_iff (i : Instruction F n t) (x : Index n → F) (w : Fin t → F) (y : I → F)
    (hr : ∀ a, (r a).eval y = a.eval x w) :
    (∀ a ∈ i.emit r s, a.holds y) ↔
      i.holds x w ∧ (i.needs → i.denominator x w * s.eval y = 1) := by
  have nz (a : F) (ha : a * s.eval y = 1) : a ≠ 0 := fun h => by simp [h] at ha
  cases i with
  | eq a b => simp [emit, holds, Equation.holds, needs, hr]
  | op f a b c => cases f <;> simp [emit, holds, Op.eval, Equation.holds, needs, hr]
  | ne a b =>
    simp only [emit, List.mem_singleton, forall_eq, Equation.holds, Affine.eval_sub, Affine.eval_const,
      map_one, hr, holds, needs, true_implies, denominator]
    exact ⟨fun he => ⟨sub_ne_zero.mp (nz _ he), he⟩, And.right⟩
  | div a b c =>
    simp only [emit, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      Equation.holds, Affine.eval_const, map_one, hr, holds, needs, true_implies, denominator]
    exact ⟨fun ⟨he, hq⟩ => ⟨⟨nz _ hq, (div_eq_iff (nz _ hq)).mpr he.symm⟩, hq⟩,
      fun ⟨⟨hn, he⟩, hq⟩ => ⟨((div_eq_iff hn).mp he).symm, hq⟩⟩

end Instruction
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open scoped Classical

namespace Path

variable {F K : Type*} {n : ℕ} (p : Path F n)

abbrev Inv := {j : Fin p.code.length // (p.code.get j).needs}
def extra := Fintype.card p.Inv
abbrev Witness := Fin p.vars ⊕ Fin p.extra
abbrev Var := Index n ⊕ p.Witness

theorem extra_le : p.extra ≤ p.code.length :=
  (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

variable [Field F]

private def name : Operand F n p.vars → Affine p.Var F
  | .scalar c => Affine.const c
  | .input i => Affine.coord (.inl i)
  | .aux j => Affine.coord (.inr (.inl j))

private def invName (j : Fin p.code.length) : Affine p.Var F :=
  if h : (p.code.get j).needs then
    Affine.coord (.inr (.inr (Fintype.equivFin p.Inv ⟨j, h⟩))) else Affine.const 0

def equations : List (Equation p.Var F) :=
  (List.finRange p.code.length).flatMap fun j => (p.code.get j).emit p.name (p.invName j)

theorem equations_length : p.equations.length ≤ 2 * p.code.length := by
  let f := fun j => (p.code.get j).emit p.name (p.invName j)
  have size (l : List (Fin p.code.length)) : (l.flatMap f).length ≤ 2 * l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha : (f a).length ≤ 2 := Instruction.emit_length _ _ _
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  simpa only [equations, List.length_finRange] using size (List.finRange p.code.length)

def Solves [Field K] [Algebra F K] (x : Index n → K) :=
  ∃ v : p.Witness → K, ∀ e ∈ p.equations, e.holds (Sum.elim x v)

private theorem name_eq (x : Index n → F) (w : Fin p.vars → F) (v : Fin p.extra → F)
    (a : Operand F n p.vars) : (p.name a).eval (Sum.elim x (Sum.elim w v)) = a.eval x w := by
  cases a <;> simp [name, Operand.eval]

theorem project (x : Index n → F) (w : Fin p.vars → F) :
    (∃ v : Fin p.extra → F, ∀ e ∈ p.equations, e.holds (Sum.elim x (Sum.elim w v))) ↔
      ∀ i ∈ p.code, i.holds x w := by
  constructor
  · rintro ⟨v, hv⟩ i hi
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
    exact ((Instruction.emit_iff p.name (p.invName j) (p.code.get j) x w _ (p.name_eq x w v)).mp
      (fun e he => hv e (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, he⟩))).1
  · intro hx
    let v (t : Fin p.extra) :=
      ((p.code.get ((Fintype.equivFin p.Inv).symm t).val).denominator x w)⁻¹
    refine ⟨v, ?_⟩
    intro e he
    obtain ⟨j, _, he⟩ := List.mem_flatMap.mp he
    have hj := hx (p.code.get j) (List.get_mem _ _)
    refine (Instruction.emit_iff p.name (p.invName j) (p.code.get j) x w _ (p.name_eq x w v)).mpr
      ⟨hj, ?_⟩ e he
    intro h
    simp only [invName, dite_eq_left h, Affine.eval_coord, Sum.elim_inr]
    change _ * v ((Fintype.equivFin p.Inv) ⟨j, h⟩) = 1
    simp only [v, Equiv.symm_apply_apply]
    exact mul_inv_cancel₀ ((p.code.get j).nonzero hj)

theorem solves_iff (x : Index n → F) : p.Solves x ↔ p.accept x := by
  constructor
  · rintro ⟨v, hv⟩
    have h : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
    exact ⟨_, (p.project x _).mp ⟨v ∘ Sum.inr, h.symm ▸ hv⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv⟩ := (p.project x w).mpr hw
    exact ⟨_, hv⟩

end Path
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open scoped Classical

abbrev PairIndex (n : ℕ) := Fin 2 × Pos n n

variable {F : Type*} {n : ℕ}

def join (x : PairIndex n → F) (y : Pos n n → F) (i : Index n) : F :=
  ![x (0, i.2), x (1, i.2), y i.2] i.1

def beta [CommRing F] (x : PairIndex n → F) (i : Pos n n) : F :=
  ∑ j, x (0, i.1, j) * x (1, j, i.2)

theorem correct_join [Field F] (x : PairIndex n → F) (y : Pos n n → F) :
    Correct (join x y) ↔ y = beta x :=
  ⟨fun h => funext fun z => (h z.1 z.2).symm, fun h i j => (congrFun h (i, j)).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial

structure Jet (F : Type*) (τ σ : Type) (q d : ℕ) where
  affine : σ → Affine (τ ⊕ σ) F
  left : Fin q → Affine (τ ⊕ σ) F
  right : Fin q → Affine (τ ⊕ σ) F
  c : Matrix σ (Fin q) F
  f : Matrix σ (Fin d) F

variable {F K E : Type*} [Field F] [Field K] [Algebra F K]
  {τ σ : Type} [Fintype τ] [Fintype σ] {q d : ℕ}

def Affine.specialize (a : Affine (τ ⊕ σ) F) (x : τ → K) : MvPolynomial σ K :=
  aeval (Sum.elim (C ∘ x) X) a.poly

def Jet.system (J : Jet F τ σ q d) (x : τ → K) (m : Fin d → K) (i : σ) : MvPolynomial σ K :=
  (J.affine i).specialize x + ∑ j, C (algebraMap F K (J.c i j)) *
    ((J.left j).specialize x * (J.right j).specialize x) - C (∑ j, algebraMap F K (J.f i j) * m j)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial

section
variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra K L]
  [Algebra F L] [IsScalarTower F K L] {τ σ : Type} [Fintype τ] [Fintype σ] {q d : ℕ}

private theorem Affine.map_specialize (a : Affine (τ ⊕ σ) F) (x : τ → K) :
    MvPolynomial.map (algebraMap K L) (a.specialize x) = a.specialize (algebraMap K L ∘ x) := by
  have hc : (MvPolynomial.map (σ := σ) (algebraMap K L)).comp (algebraMap F (MvPolynomial σ K)) =
      algebraMap F (MvPolynomial σ L) := by
    apply RingHom.ext
    intro c
    change MvPolynomial.map (algebraMap K L) (C (algebraMap F K c)) = C (algebraMap F L c)
    rw [map_C, ← IsScalarTower.algebraMap_apply F K L]
  rw [Affine.specialize, map_aeval, hc]
  have hv : (fun i : τ ⊕ σ => MvPolynomial.map (algebraMap K L) (Sum.elim (C ∘ x) X i)) =
      Sum.elim (C ∘ (algebraMap K L ∘ x)) X := by
    funext i
    cases i <;> simp
  rw [hv]
  rfl

theorem Jet.map_system (J : Jet F τ σ q d) (x : τ → K) (m : Fin d → K) (i : σ) :
    MvPolynomial.map (algebraMap K L) (J.system x m i) =
      J.system (algebraMap K L ∘ x) (algebraMap K L ∘ m) i := by
  simp only [system, map_sub, map_add, map_sum, map_mul, map_C, Affine.map_specialize,
    ← IsScalarTower.algebraMap_apply F K L, Function.comp_apply]

end

theorem map_jacobian {K L E : Type u} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    {σ : Type} (G : σ → MvPolynomial σ K) (a : σ → E) :
    jacobian (fun i => MvPolynomial.map (algebraMap K L) (G i)) a = jacobian G a := by
  ext i j
  rw [jacobian, pderiv_map, jacobian, aeval_def, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K L E]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {σ : Type}

private theorem map_isolated {G : σ → MvPolynomial σ K} {x : σ → K}
    (h : Isolated x (Ideal.span (Set.range G))) :
    Isolated (algebraMap K L ∘ x) (Ideal.span (Set.range (MvPolynomial.map (algebraMap K L) ∘ G))) := by
  rw [Set.range_comp, ← Ideal.map_span]
  exact h.map (algebraMap K L)

theorem simple_lift [Fintype σ] [DecidableEq σ] [CharZero L] [IsAlgClosed L]
    (G : σ → MvPolynomial σ K) (x : σ → K) (h : Isolated x (Ideal.span (Set.range G)))
    (c : σ → L) (hc : AlgebraicIndependent K c) :
    let g := MvPolynomial.map (algebraMap K L) ∘ G
    ∃ (E : Type u) (_ : Field E) (_ : Algebra L E) (t : E) (b : Branch L E t) (y : σ → b.ring),
      Transcendental L t ∧ (∀ i, b.res (y i) = algebraMap K L (x i)) ∧
      (∀ i, aeval (fun j => (y j : E)) (g i) = t * algebraMap L E (c i)) ∧
      IsUnit (jacobian g (fun j => (y j : E))) := by
  intro g
  obtain ⟨d⟩ := exists_deformation g c (algebraMap K L ∘ x) (map_isolated h)
  let E := d.E
  let _ : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  let a (j : σ) : E := d.y j
  have ht := transcendental_of_residue d.ring d.res d.t d.nonzero d.zero
  have eqn (i : σ) : aeval a (G i) = (d.t : E) * algebraMap L E (c i) := by
    have eq := d.ray i
    simp only [g, Function.comp_apply, aeval_def, eval₂_map] at eq
    exact eq
  have hi := isUnit_jacobian G a (independent_ray hc ht eqn)
  have alg := algebraic_ray hc ht eqn d.generates
  obtain ⟨b, hb, hs⟩ := exists_branch d.ring d.fg d.res d.t d.nonzero d.zero alg
  let y i : b.ring := ⟨a i, hb (d.y i).property⟩
  refine ⟨E, inferInstance, inferInstance, d.t, b, y, ht, fun i => (hs _).trans (d.point i), d.ray, ?_⟩
  change IsUnit (jacobian (fun i => MvPolynomial.map (algebraMap K L) (G i)) a)
  rw [map_jacobian]
  exact hi

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset MvPolynomial
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {F K : Type*} [Field F] [Field K] [Algebra F K]

namespace Affine

def evalₗ (x : I → K) : Affine I F →ₗ[F] K where
  toFun a := a.eval x
  map_add' _ _ := eval_add _ _ _
  map_smul' c a := by
    simp [eval, Algebra.smul_def, mul_assoc, mul_add, mul_sum]

theorem eval_specialize (a : Affine (I ⊕ J) F) (x : I → K) (y : J → K) :
    MvPolynomial.eval y (a.specialize x) = a.eval (Sum.elim x y) := by
  simp [specialize, poly, eval]

def relabel (f : I → J) (a : Affine I F) : Affine J F :=
  const a.1 + ∑ i, a.2 i • coord (f i)

theorem eval_relabel (f : I → J) (a : Affine I F) (x : J → K) :
    (a.relabel f).eval x = a.eval (x ∘ f) := by
  change evalₗ x (_ + _) = _
  rw [map_add, map_sum]
  simp_rw [map_smul]
  simp only [evalₗ, LinearMap.coe_mk, AddHom.coe_mk, eval_const, eval_coord, Algebra.smul_def]
  rfl

end Affine

namespace Path
variable {n : ℕ} (p : Path F n)

abbrev Unk := Pos n n ⊕ p.Witness

def split : p.Var → PairIndex n ⊕ p.Unk :=
  Sum.elim (join Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)

omit [Field F] [Field K] [Algebra F K] in
theorem eval_split (x : PairIndex n → K) (β : Pos n n → K) (y : p.Witness → K) :
    Sum.elim x (Sum.elim β y) ∘ p.split = Sum.elim (join x β) y := by
  funext t
  rcases t with ⟨i, u⟩ | j
  · fin_cases i <;> rfl
  · rfl

def fixedEq (fixed : p.Witness → Option F) (i : p.Witness) : Affine (PairIndex n ⊕ p.Unk) F :=
  match fixed i with
  | none => Affine.const 0
  | some a => Affine.coord (.inr (.inr i)) - Affine.const a

def generators (x : PairIndex n → K) (fixed : p.Witness → Option F) :
    Fin p.equations.length ⊕ p.Witness → MvPolynomial p.Unk K :=
  Sum.elim (fun i =>
    let e := p.equations.get i
    (e.left.relabel p.split).specialize x * (e.right.relabel p.split).specialize x -
      (e.value.relabel p.split).specialize x) (fun i => (p.fixedEq fixed i).specialize x)

def ideal (x : PairIndex n → K) (fixed : p.Witness → Option F) :=
  Ideal.span (Set.range (p.generators x fixed))

theorem ideal_iff (x : PairIndex n → K) (fixed : p.Witness → Option F) (β : Pos n n → K)
    (y : p.Witness → K) : p.ideal x fixed ≤ maxPoint (Sum.elim β y) ↔
    (∀ e ∈ p.equations, e.holds (Sum.elim (join x β) y)) ∧
      (∀ i a, fixed i = some a → y i = algebraMap F K a) := by
  have he (i : Fin p.equations.length) :
      p.generators x fixed (.inl i) ∈ maxPoint (Sum.elim β y) ↔
        (p.equations.get i).holds (Sum.elim (join x β) y) := by
    simp only [maxPoint, RingHom.mem_ker, generators, Sum.elim_inl, map_sub, map_mul, Affine.eval_specialize,
      Affine.eval_relabel, eval_split, sub_eq_zero, Equation.holds]
  have hf (i : p.Witness) :
      p.generators x fixed (.inr i) ∈ maxPoint (Sum.elim β y) ↔
        (∀ a, fixed i = some a → y i = algebraMap F K a) := by
    simp only [maxPoint, RingHom.mem_ker, generators, Sum.elim_inr, Affine.eval_specialize, fixedEq]
    cases fixed i <;> simp [sub_eq_zero]
  rw [ideal, Ideal.span_le, Set.range_subset_iff]
  constructor
  · intro h
    refine ⟨fun e he' => ?_, fun i => (hf i).mp (h _)⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he'
    exact (he i).mp (h _)
  · rintro ⟨h, h'⟩ (i|i)
    · exact (he i).mpr (h _ (List.get_mem _ _))
    · exact (hf i).mpr (h' i)

end Path
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial

variable {F K E : Type u} [Field F] [Field K] [Field E] [Algebra K E] [Algebra F E]
  {τ σ : Type} [Fintype τ] [Fintype σ]
  {q d : ℕ}

variable (Y : σ → E) (D D' : Derivation F E E)

private def remMixed : MvPolynomial σ K →+ E where
  toFun p := D' (D (aeval Y p)) - ∑ j, aeval Y (pderiv j p) * D' (D (Y j))
  map_zero' := by simp
  map_add' p p' := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    abel

private theorem rem_C (k : K) :
    remMixed Y D D' (C k) = D' (D (algebraMap K E k)) := by
  simp [remMixed]

private theorem rem_X (j : σ) :
    remMixed Y D D' (X j : MvPolynomial σ K) = 0 := by
  classical
  simp [remMixed, Pi.single_apply, apply_ite]

private theorem rem_mul (p r : MvPolynomial σ K) :
    remMixed Y D D' (p * r) =
      aeval Y p * remMixed Y D D' r + aeval Y r * remMixed Y D D' p +
      (D (aeval Y p) * D' (aeval Y r) + D (aeval Y r) * D' (aeval Y p)) := by
  simp only [remMixed, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, Derivation.leibniz,
    smul_eq_mul, map_add, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

variable [Algebra F K] [IsScalarTower F K E]

private theorem rem_const_mul (z : F) (p : MvPolynomial σ K) :
    remMixed Y D D' (C (algebraMap F K z) * p) = algebraMap F E z * remMixed Y D D' p := by
  simp [rem_mul, rem_C, ← IsScalarTower.algebraMap_apply F K E]

private theorem rem_affine (a : Affine (τ ⊕ σ) F) (x : τ → K)
    (hx : ∀ k, D' (D (algebraMap K E (x k))) = 0) :
    remMixed Y D D' (a.specialize x) = 0 := by
  simp [Affine.specialize, Affine.poly, rem_const_mul, rem_C, rem_X, hx,
    ← IsScalarTower.algebraMap_apply F K E]

theorem Jet.mixed (J : Jet F τ σ q d) (x : τ → K) (m : Fin d → K)
    (Y : σ → E) (D D' : Derivation F E E) (i : σ)
    (hi : D' (D (aeval Y (J.system x m i))) = 0)
    (hx : ∀ k, D' (D (algebraMap K E (x k))) = 0) :
    (∑ j, jacobian (J.system x m) Y i j * D' (D (Y j))) +
      (∑ j, algebraMap F E (J.c i j) *
        (D (aeval Y ((J.left j).specialize x)) * D' (aeval Y ((J.right j).specialize x)) +
         D (aeval Y ((J.right j).specialize x)) * D' (aeval Y ((J.left j).specialize x)))) =
      ∑ j, algebraMap F E (J.f i j) * D' (D (algebraMap K E (m j))) := by
  have h := show remMixed Y D D' (J.system x m i) =
    D' (D (aeval Y (J.system x m i))) - ∑ j, jacobian (J.system x m) Y i j * D' (D (Y j)) from rfl
  conv at h =>
    lhs
    simp only [Jet.system, map_sub, map_add, map_sum, map_mul, rem_const_mul]
    simp only [rem_mul, rem_affine Y D D' _ x hx, rem_C, mul_zero, zero_add]
  linear_combination hi + h

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open scoped Classical

namespace Packet
open MvPolynomial
variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}
    (T : Finset (Path F n))

abbrev Extra := Pos n n ⊕ (Σ i : ↥T, i.val.Witness) ⊕ Unit
abbrev Name := PairIndex n ⊕ Extra T

def locate (i : ↥T) : i.val.Var → Name T :=
  Sum.elim (join Sum.inl (fun j => .inr (.inl j))) (fun j => .inr (.inr (.inl ⟨i, j⟩)))

def equations : Set (MvPolynomial (Name T) F) :=
  {f | ∃ i : ↥T, ∃ e ∈ i.val.equations, f = rename (locate T i) e.poly}

def output (w : Extra T → K) : Pos n n → K := w ∘ Sum.inl

private def registers (w : Extra T → K) (i : ↥T) (j : i.val.Witness) : K :=
  w (.inr (.inl ⟨i, j⟩))

def inverse : Extra T := .inr (.inr ())

omit [Field F] [Field K] [Algebra F K] in
private theorem locate_eq (x : PairIndex n → K) (w : Extra T → K) (i : ↥T) :
    Sum.elim x w ∘ locate T i = Sum.elim (join x (output T w)) (registers T w i) := by
  funext j
  rcases j with ⟨a, b⟩ | j
  · fin_cases a <;> rfl
  · rfl

variable (x : PairIndex n → K) (w : Extra T → K)

theorem solves (hz : ∀ f ∈ equations T, aeval (Sum.elim x w) f = 0) :
    ∀ p ∈ T, p.Solves (join x (output T w)) := by
  intro p hp
  let i : ↥T := ⟨p, hp⟩
  refine ⟨registers T w i, fun e he => ?_⟩
  have h := hz _ ⟨i, e, he, rfl⟩
  rw [aeval_rename, locate_eq, Equation.zero] at h
  exact h

theorem pack (z : Pos n n → K) (a : K) (hs : ∀ p ∈ T, p.Solves (join x z)) :
    ∃ w : Extra T → K, output T w = z ∧ w (inverse T) = a ∧
      ∀ f ∈ equations T, aeval (Sum.elim x w) f = 0 := by
  choose v hv using fun i : ↥T => hs i.val i.property
  let w : Extra T → K := Sum.elim z (Sum.elim (fun j => v j.1 j.2) (fun _ => a))
  refine ⟨w, rfl, rfl, ?_⟩
  rintro _ ⟨i, e, he, rfl⟩
  rw [aeval_rename, locate_eq, Equation.zero]
  exact hv i e he

def discrepancy (i : Pos n n) : MvPolynomial (Name T) F :=
  (X (.inr (.inl i)) - beta (fun v => X (.inl v)) i) * X (.inr (inverse T)) - 1

theorem discrepancy_zero (i : Pos n n) :
    aeval (Sum.elim x w) (discrepancy T i) = 0 ↔ (output T w i - beta x i) * w (inverse T) = 1 := by
  simp only [discrepancy, beta, output, Function.comp_apply, map_sub, map_mul, map_sum, map_one,
    aeval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]

end Packet
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open scoped Classical
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed F] {n : ℕ}

private theorem Packet.sound (T : Finset (Path F n))
    (h : ∀ y, (∀ p ∈ T, p.accept y) → Correct y) {x : PairIndex n → K} {z : Pos n n → K}
    (hz : ∀ p ∈ T, p.Solves (join x z)) : z = beta x := by
  funext i
  by_contra hi
  obtain ⟨w, ho, ha, he⟩ := Packet.pack T x z (z i - beta x i)⁻¹ hz
  let B := insert (Packet.discrepancy T i) (Packet.equations T)
  have bad : ∀ e ∈ B, MvPolynomial.aeval (Sum.elim x w) e = 0 := by
    rintro e (rfl|he')
    · rw [Packet.discrepancy_zero, ho, ha]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr hi)
    · exact he _ he'
  obtain ⟨y, hy⟩ := descend_point B _ bad
  let x' := y ∘ Sum.inl
  let w' := y ∘ Sum.inr
  have eq : Sum.elim x' w' = y := by funext v; cases v <;> rfl
  rw [← eq] at hy
  have hs := Packet.solves T x' w' (fun e he => hy e (Set.mem_insert_of_mem _ he))
  have ok := h _ (fun p hp => (p.solves_iff _).mp (hs p hp))
  have he := (Packet.discrepancy_zero T x' w' i).mp (hy _ (Set.mem_insert _ _))
  rw [(correct_join ..).mp ok, sub_self, zero_mul] at he
  exact zero_ne_one he

theorem specialization [IsAlgClosed K] (hn : 0 < n)
    {ι : Type*} {w : ι → ℝ} {S : Finset ι} {A : ι → Verifier F n} {c : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ i ∈ S, (A i).cost c)
    (gap : Gap w (fun i => (A i).accept) Correct S)
    {X : PairIndex n → K} (hx : AlgebraicIndependent F X) :
    ∃ l : ℕ, 0 < l ∧ l ≤ S.card ∧ ∃ p : Fin l → Path F n,
      (∀ i, ((p i).code.length : ℝ) ≤ c) ∧ ∀ Z, (∀ i, (p i).Solves (join X Z)) ↔ Z = beta X := by
  obtain ⟨B, sound, live⟩ := packet_cover hn hw hc gap
  have lift (x : PairIndex n → F) : ∃ i : ↥B, ∃ w : Packet.Extra i.val → F,
      ∀ e ∈ Packet.equations i.val, MvPolynomial.eval (Sum.elim x w) e = 0 := by
    obtain ⟨t, ht, hp⟩ := live _ ((correct_join x (beta x)).mpr rfl)
    obtain ⟨v, _, _, hv⟩ := Packet.pack t x (beta x) 0 (fun p h => (p.solves_iff _).mpr (hp p h))
    exact ⟨⟨t, ht⟩, v, hv⟩
  obtain ⟨⟨t, ht⟩, v, hv⟩ := generic_point hx (fun i : ↥B => Packet.Extra i.val)
    (fun i => Packet.equations i.val) lift
  obtain ⟨hl, hcard, hcost, hs⟩ := sound t ht
  have good := Packet.solves t X v hv
  have correct := Packet.sound t hs good
  let E : Fin t.card ≃ ↥t := (Fintype.equivOfCardEq (by simp))
  refine ⟨t.card, hl, hcard, fun i => (E i).val, fun i => hcost _ (E i).property, fun Z => ?_⟩
  constructor
  · intro h
    apply Packet.sound t hs
    intro p hp
    simpa only [Equiv.apply_symm_apply] using h (E.symm ⟨p, hp⟩)
  · intro he i
    rw [he, ← correct]
    exact good _ (E i).property

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open scoped Classical
variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}

namespace Path
variable (p : Path F n) (x : PairIndex n → K) (z : Pos n n → K)

private def atOutput (e : Equation p.Var F) : MvPolynomial p.Witness K :=
  e.left.specialize (join x z) * e.right.specialize (join x z) - e.value.specialize (join x z)

private theorem eval_output (e : Equation p.Var F) (y : p.Witness → K) :
    MvPolynomial.eval y (p.atOutput x z e) = 0 ↔ e.holds (Sum.elim (join x z) y) := by
  simp only [atOutput, map_sub, map_mul, Affine.eval_specialize, sub_eq_zero, Equation.holds]

theorem finite_fiber [Infinite F] [IsAlgClosed K] (h : p.Solves (join x z)) :
    ∃ b : p.Witness → Option F, ∃ y : p.Witness → K,
      p.ideal x b ≤ maxPoint (Sum.elim z y) ∧
      Set.Finite {v : p.Witness → K | p.ideal x b ≤ maxPoint (Sum.elim z v)} := by
  let B := p.atOutput x z '' {e | e ∈ p.equations}
  have he (y : p.Witness → K) : (∀ q ∈ B, MvPolynomial.eval y q = 0) ↔
      ∀ e ∈ p.equations, e.holds (Sum.elim (join x z) y) := by
    simp only [B, Set.forall_mem_image, Set.mem_ofPred_eq, eval_output]
  obtain ⟨y, hy⟩ := h
  obtain ⟨b, ⟨w, hw⟩, hb⟩ := finite_slice F B ⟨y, (he y).mpr hy⟩
  have eq (v : p.Witness → K) : v ∈ slice B b ↔ p.ideal x b ≤ maxPoint (Sum.elim z v) := by
    simp only [slice, Set.mem_ofPred_eq, he, ideal_iff]
  exact ⟨b, w, (eq w).mp hw, hb.subset (fun v hv => (eq v).mpr hv)⟩

end Path

theorem path_cut [Infinite F] [CharZero K] [IsAlgClosed K] {l : ℕ} (hl : 0 < l)
    (p : Fin l → Path F n) (x : PairIndex n → K) (z : Pos n n → K)
    (h : ∀ y, (∀ i, (p i).Solves (join x y)) ↔ y = z) :
    ∃ (i : Fin l) (d : ℕ), d ≤ n * n ∧ n * n ≤ l * (n * n - d) ∧
      ∃ (b : (p i).Witness → Option F) (y : (p i).Witness → K) (H : Fin d → Pos n n → ℚ),
        Isolated (Sum.elim z y) ((p i).ideal x b ⊔ Ideal.span (Set.range (fun t => comb (offset z) (H t)))) := by
  let _ : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  choose b w hw hf using fun i => (p i).finite_fiber x z ((h z).mpr rfl i)
  let I i := (p i).ideal x (b i)
  have hu (y : Pos n n → K) (hy : ∀ i, ∃ v, I i ≤ maxPoint (Sum.elim y v)) : y = z := by
    apply (h y).mp
    intro i
    obtain ⟨v, hv⟩ := hy i
    exact ⟨v, ((p i).ideal_iff x (b i) y v).mp hv |>.1⟩
  obtain ⟨joint, fiber⟩ := isolate_family I z w hw hf hu
  obtain ⟨i, d, hd, hl, H, hH⟩ := local_cut I z w joint fiber
  simp only [Pos, Fintype.card_prod, Fintype.card_fin] at hd hl
  exact ⟨i, d, hd, hl, b i, w i, H, hH⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset MvPolynomial
open scoped Classical

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

namespace Affine
variable {I L : Type} [Fintype I] [Fintype L]

private def blend (b : L → ℚ) (a : L → Affine I F) : Affine I F := ∑ i, (b i : F) • a i

private theorem eval_blend (b : L → ℚ) (a : L → Affine I F) (x : I → K) :
    (blend b a).eval x = ∑ i, (b i : K) * (a i).eval x := by
  change evalₗ x (∑ i, (b i : F) • a i) = _
  rw [map_sum]
  simp_rw [map_smul, Algebra.smul_def, map_ratCast]
  rfl

end Affine

namespace Path

variable {n : ℕ} (p : Path F n)

theorem jet [CharZero K] (x : PairIndex n → K) (fixed : p.Witness → Option F)
    (β : Pos n n → K) (y : p.Witness → K) {d : ℕ} (H : Fin d → Pos n n → ℚ)
    (h : Isolated (Sum.elim β y) (p.ideal x fixed ⊔ Ideal.span (Set.range fun t => comb (offset β) (H t)))) :
    ∃ J : Jet F (PairIndex n) p.Unk p.equations.length d, ∃ m : Fin d → K,
      Isolated (Sum.elim β y) (Ideal.span (Set.range (J.system x m))) := by
  let G := Sum.elim (p.generators x fixed) (fun t => comb (offset β) (H t))
  have hg : Isolated (Sum.elim β y) (Ideal.span (Set.range G)) := by
    rw [show Set.range G = _ from Set.Sum.elim_range _ _, Ideal.span_union]
    exact h
  obtain ⟨A, hA⟩ := square_system (Sum.elim β y) G hg
  let a i j := A i (.inl (.inl j))
  let b i j := A i (.inl (.inr j))
  let c i j := A i (.inr j)
  let M (j : Fin d) : Affine (PairIndex n ⊕ p.Unk) F :=
    Affine.blend (H j) (fun z => Affine.coord (.inr (.inl z)))
  let m (j : Fin d) := ∑ z, (H j z : K) * β z
  let e := p.equations.get
  let J : Jet F (PairIndex n) p.Unk p.equations.length d :=
    { affine := fun i => Affine.blend (b i) (p.fixedEq fixed) + Affine.blend (c i) M -
        Affine.blend (a i) (fun j => (e j).value.relabel p.split)
      left := fun j => (e j).left.relabel p.split
      right := fun j => (e j).right.relabel p.split
      c := fun i j => a i j
      f := fun i j => c i j }
  refine ⟨J, m, ?_⟩
  suffices he : J.system x m = (fun i => comb G (A i)) by rwa [he]
  funext i
  have : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  apply MvPolynomial.funext
  intro z
  have hm (j) : MvPolynomial.eval z (comb (offset β) (H j)) = (M j).eval (Sum.elim x z) - m j := by
    simp only [comb, offset, map_sum, map_mul, eval_C, map_sub, eval_X, M, Affine.eval_blend,
      Affine.eval_coord, Sum.elim_inr, m, mul_sub, sum_sub_distrib]
  rw [Jet.system, comb]
  simp only [map_sub, map_add, map_mul, map_sum, eval_C, Affine.eval_specialize]
  rw [Fintype.sum_sum_type (α₁ := Fin p.equations.length ⊕ p.Witness),
    Fintype.sum_sum_type (α₁ := Fin p.equations.length)]
  simp only [G, generators, Sum.elim_inl, Sum.elim_inr, map_mul, map_sub, Affine.eval_specialize, hm,
    J, Affine.eval_sub, Affine.eval_add, Affine.eval_blend, map_ratCast, a, b, c, e, mul_sub, sum_sub_distrib]
  abel

end Path
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end
end
