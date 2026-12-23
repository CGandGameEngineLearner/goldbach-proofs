import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book084
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Nat.Sqrt
import Mathlib.Topology.Order.Monotone
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
private noncomputable abbrev secantValue94 (f : ℝ → ℝ) (x : ℝ) := slope f x
section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {i j k i' j' r s : ℕ}

variable {w : Fin i → Fin j → Fin k → F}

private theorem WeightedRankLE.mono (h : WeightedRankLE w r) (hrs : r ≤ s) :
    WeightedRankLE w s := by
  induction s, hrs using Nat.le_induction with
  | base => exact h
  | succ s _ ih =>
    obtain ⟨a, b, c, hc⟩ := ih
    refine ⟨Fin.cons 0 a, Fin.cons 0 b, Fin.cons 0 c, fun x y z => ?_⟩
    simpa [Fin.sum_univ_succ] using hc x y z

private def products (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F) :
    Matrix (Pos i k × Pos k j) (Fin r) F := fun p l => a l p.1 * b l p.2

private theorem compress_products (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F)
    (c : Fin r → Pos i j → F) :
    let d := (products a b).rank
    ∃ (e : Fin d → Fin r) (c' : Fin d → Pos i j → F), ∀ x y z,
      ∑ l, a (e l) x * b (e l) y * c' l z = ∑ l, a l x * b l y * c l z := by
  classical
  let M := products a b
  rw [Matrix.rank_eq_finrank_span_cols]
  obtain ⟨v, hv, heq, _⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range M.col)
  choose e he using hv
  have hmem (z : Pos i j) : ∑ l, c l z • M.col l ∈ Submodule.span F (Set.range v) := by
    rw [heq]
    exact (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨fun l => c l z, rfl⟩
  choose c' hc' using fun z => (Submodule.mem_span_range_iff_exists_fun _).mp (hmem z)
  refine ⟨e, fun l z => c' z l, fun x y z => ?_⟩
  have hz := congrFun (hc' z) (x, y)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← he] at hz
  simpa only [Matrix.col_apply, M, products, mul_comm] using hz

theorem WeightedRankLE.delete (h : WeightedRankLE w r) (hw : ∀ x y z, w x y z ≠ 0)
    (hk : 0 < k) (hi : i' ≤ i) (hj : j' ≤ j) :
    i * j ≤ r ∧ WeightedRankLE (fun x y z => w (Fin.castLE hi x) (Fin.castLE hj y) z)
      (r - (i * j - i' * j')) := by
  classical
  obtain ⟨a, b, c, hc⟩ := h
  let v : Fin k := ⟨0, hk⟩
  let B {α : Type} (z : α → Pos i j) : Matrix (Fin r) α F := fun l t => c l (z t)
  have hind {α : Type} [Fintype α] (z : α → Pos i j) (hinj : Function.Injective z) :
      Fintype.card α ≤ (B z).rank := by
    let A : Matrix α (Fin r) F := fun t l =>
      (w (z t).1 (z t).2 v)⁻¹ * (a l ((z t).1, v) * b l (v, (z t).2))
    have he : A * B z = 1 := by
      ext t u
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [A, B, mul_assoc ((w _ _ _)⁻¹), ← Finset.mul_sum, hc,
        true_and, ← Prod.ext_iff, hinj.eq_iff, mul_ite, mul_zero, inv_mul_cancel₀ (hw _ _ _)]
    simpa only [he, Matrix.rank_one] using Matrix.rank_mul_le_right A (B z)
  constructor
  · simpa [Pos] using (hind id Function.injective_id).trans (B id).rank_le_card_height
  let X (x : Pos i' k) : Pos i k := (Fin.castLE hi x.1, x.2)
  let Y (y : Pos k j') : Pos k j := (y.1, Fin.castLE hj y.2)
  let Z (z : Pos i' j') : Pos i j := (Fin.castLE hi z.1, Fin.castLE hj z.2)
  let a' l x := a l (X x)
  let b' l y := b l (Y y)
  let M := products a' b'
  let D := (Set.range Z)ᶜ
  let z : D → Pos i j := Subtype.val
  have hzero : M * B z = 0 := by
    ext p t
    rw [Matrix.mul_apply, Matrix.zero_apply]
    change ∑ l, a l (X p.1) * b l (Y p.2) * c l (z t) = 0
    rw [hc, ite_eq_right]
    rintro ⟨h₁, _, h₂⟩
    exact t.property ⟨(p.1.1, p.2.2), Prod.ext h₁ h₂⟩
  have hcard : i * j - i' * j' ≤ Fintype.card D := by
    unfold D
    rw [Fintype.card_compl_set]
    simpa [Pos] using Nat.sub_le_sub_left (Fintype.card_range_le Z) (i * j)
  have hbound : M.rank ≤ r - (i * j - i' * j') := by
    have := Matrix.rank_add_rank_le_card_of_mul_eq_zero hzero
    rw [Fintype.card_fin] at this
    have := hind z Subtype.val_injective
    omega
  apply WeightedRankLE.mono _ hbound
  obtain ⟨e, c', he⟩ := compress_products a' b' (fun l p => c l (Z p))
  refine ⟨fun l => a' (e l), fun l => b' (e l), c', fun x y z => ?_⟩
  refine (he x y z).trans ?_
  simpa [a', b', X, Y, Z, Fin.ext_iff] using hc (X x) (Y y) (Z z)

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {a b c : ℝ}

theorem positive_shapes (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : exponent F a b c = U a b c := by
  rcases hr with h | h
  · exact h a b c ha hb hc
  · have h' := h 1 1 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [U, benchmark])
    rw [square, hs] at h'
    norm_num [U, benchmark] at h'

theorem U_plane (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a = 0 ∨ b = 0 ∨ c = 0) : U a b c = a + b + c := by
  unfold U
  split_ifs with h₁ h₂
  · have : c = 0 := by
      rw [le_min_iff] at h₁
      rcases h with h | h | h <;> linarith [h₁.1, h₁.2]
    simp [this, benchmark]
  · rw [min_eq_left h₂] at h₁
    have : a = 0 := by rcases h with h | h | h <;> linarith
    simp [this, benchmark]
  · rw [min_eq_right (le_of_not_ge h₂)] at h₁
    have : b = 0 := by rcases h with h | h | h <;> linarith
    simp [this, benchmark, add_comm]

theorem all_shapes (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : exponent F a b c = U a b c := by
  by_cases h : a = 0 ∨ b = 0 ∨ c = 0
  · rw [coordinate_plane F ha hb hc h, U_plane ha hb hc h]
  push Not at h
  exact positive_shapes hr hs (ha.lt_of_ne' h.1) (hb.lt_of_ne' h.2.1) (hc.lt_of_ne' h.2.2)

theorem ordered_formula (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    (hc : 0 < c) (h : c ≤ min a b) :
    exponent F a b c = a + b + (max ((a + b) * c - a * b) 0) ^ 2 / (4 * a * b * c) := by
  rw [positive_shapes hr hs (hc.trans_le (le_min_iff.mp h).1) (hc.trans_le (le_min_iff.mp h).2) hc,
    U, ite_eq_left h, benchmark]

theorem threshold (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hc' : c ≤ min a b) :
    exponent F a b c = a + b ↔ c ≤ a * b / (a + b) := by
  rcases eq_or_lt_of_le hc with rfl | hc
  · rw [coordinate_plane F ha.le hb.le le_rfl (Or.inr (Or.inr rfl)), add_zero]
    simp [le_of_lt (div_pos (mul_pos ha hb) (add_pos ha hb))]
  rw [ordered_formula hr hs hc hc', add_eq_left, div_eq_zero_iff, sq_eq_zero_iff,
    or_iff_left (by positivity : 4 * a * b * c ≠ 0), max_eq_right_iff, sub_nonpos,
    le_div_iff₀ (add_pos ha hb), mul_comm c]

theorem greatest (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    (ha : 0 < a) (hb : 0 < b) :
    IsGreatest {c ∈ Set.Icc 0 (min a b) | exponent F a b c = a + b} (a * b / (a + b)) := by
  have h : 0 ≤ a * b / (a + b) := by positivity
  have h' : a * b / (a + b) ≤ min a b := by
    apply le_min <;> rw [div_le_iff₀ (add_pos ha hb)] <;> nlinarith
  exact ⟨⟨⟨h, h'⟩, (threshold hr hs ha hb h h').mpr le_rfl⟩,
    fun _ hc => (threshold hr hs ha hb hc.1.1 hc.1.2).mp hc.2⟩

theorem dual_eq (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    (ha : 0 < a) (hb : 0 < b) : dual F a b = a * b / (a + b) :=
  (greatest hr hs ha hb).csSup_eq

theorem dual_square (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4) : dual F 1 1 = 1 / 2 := by
  rw [dual_eq hr hs zero_lt_one zero_lt_one]
  norm_num

theorem square_output (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    exponent F 1 1 c = if c ≤ 1 / 2 then 2 else 2 + (c - 1 / 2) ^ 2 / c := by
  split_ifs with h
  · have := (threshold hr hs zero_lt_one zero_lt_one hc (le_min hc' hc')).mpr (by linarith)
    linarith
  · rw [ordered_formula hr hs (by linarith) (le_min hc' hc'), max_eq_left (by linarith)]
    ring

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {i j k r : ℕ} {a b c : ℝ}

theorem RankLE.volume_lower (hr : RankLE F i j k r) (hω : 9 / 4 ≤ omega F) :
    ((i : ℝ) * j * k) ^ (3 / 4 : ℝ) ≤ r := by
  have hs := hr.symmetrize
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  let N := i * j * k
  change MatrixExponent.RankLE F N (r ^ 3) at hs
  change (N : ℝ) ^ (3 / 4 : ℝ) ≤ r
  by_cases hN : 2 ≤ N
  · by_contra! hlt
    apply hω.not_gt
    apply omega_lt_of_rank hN hs
    rw [Nat.cast_pow]
    calc
      (r : ℝ) ^ 3 < ((N : ℝ) ^ (3 / 4 : ℝ)) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hlt (by positivity) (by decide)
      _ = (N : ℝ) ^ (9 / 4 : ℝ) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
        norm_num
  · have hl := rank_lower hs
    rcases (show N = 0 ∨ N = 1 by omega) with h | h
    · norm_num [h]
    · have hr0 : r ≠ 0 := by rintro rfl; simp [h] at hl
      simpa [h] using (show 1 ≤ (r : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0)

theorem volume_lower (hω : 9 / 4 ≤ omega F) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 / 4 * (a + b + c) ≤ exponent F a b c := by
  refine le_csInf ⟨_, volume_admissible F ha hb hc⟩ fun s hs => ?_
  apply le_admissible_of_cost hs
  intro n m hn hm
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr := (bilinearize hm).volume_lower (by rw [omega_extension F]; exact hω)
  calc
    (n : ℝ) ^ (3 / 4 * (a + b + c)) =
        ((n : ℝ) ^ a * (n : ℝ) ^ b * (n : ℝ) ^ c) ^ (3 / 4 : ℝ) := by
      rw [mul_comm, Real.rpow_mul hn₀.le, Real.rpow_add hn₀, Real.rpow_add hn₀]
    _ ≤ ((side n a : ℝ) * side n b * side n c) ^ (3 / 4 : ℝ) := by
      gcongr <;> exact Nat.le_ceil _
    _ ≤ 2 * m := by simpa using hr

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

private theorem pad_fixed {n p q i : ℕ} (hn : 2 ≤ n) (hi : 0 < i)
    (hp : (p : ℝ) ≤ q * Real.log n) : i ^ p ≤ (side n (Real.log i)) ^ q := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hi' : 1 ≤ (i : ℝ) := by exact_mod_cast hi
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp (Real.log_nonneg hi'))
  rw [mul_assoc, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by positivity),
    ← Real.rpow_def_of_pos hn'] at h
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg hn'.le (Real.log i))
    (Nat.le_ceil ((n : ℝ) ^ Real.log i)) q
  exact_mod_cast h.trans h'

theorem fixed_rank {F : Type*} [Field F] {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    {s : ℝ} (h : exponent F (Real.log i) (Real.log j) (Real.log k) < s) :
    ∃ p r : ℕ, 0 < p ∧ RankLE F (i ^ p) (j ^ p) (k ^ p) r ∧ Real.log r / p < s := by
  have hlog {i : ℕ} (hi : 0 < i) : 0 ≤ Real.log (i : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hi)
  obtain ⟨t, ht, ht'⟩ := exists_between h
  obtain ⟨n, r, hn, hr, hrs⟩ := (exponent_lt_iff_rank (hlog hi) (hlog hj) (hlog hk)).mp ht
  have hn₀ : 0 < n := by omega
  have hr₀ : 0 < r := (Nat.mul_pos (side_pos hn₀ _) (side_pos hn₀ _)).trans_le
    (hr.area (side_pos hn₀ _))
  have hnlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hprice : Real.log r < t * Real.log n := by
    simpa only [Real.log_rpow (by positivity : 0 < (n : ℝ))] using
      Real.log_lt_log (by positivity) hrs
  have ht₀ : 0 < t := pos_of_mul_pos_left ((hlog hr₀).trans_lt hprice) hnlog.le
  obtain ⟨p, hp⟩ := exists_nat_gt (t * Real.log n / (s - t))
  have hp' : 0 < (p : ℝ) := (by positivity : 0 < t * Real.log n / (s - t)).trans hp
  let q := ⌈(p : ℝ) / Real.log n⌉₊
  have hlo : (p : ℝ) ≤ q * Real.log n := (div_le_iff₀ hnlog).mp (Nat.le_ceil _)
  have hhi : (q : ℝ) * Real.log n < p + Real.log n := by
    apply (lt_div_iff₀ hnlog).mp
    rw [add_div, div_self hnlog.ne']
    exact Nat.ceil_lt_add_one (by positivity)
  refine ⟨p, r ^ q, by exact_mod_cast hp', (hr.pow q).cut (pad_fixed hn hi hlo)
    (pad_fixed hn hj hlo) (pad_fixed hn hk hlo), ?_⟩
  rw [Nat.cast_pow, Real.log_pow, div_lt_iff₀ hp']
  linarith only [(div_lt_iff₀ (sub_pos.mpr ht')).mp hp,
    mul_lt_mul_of_pos_left hhi ht₀, mul_le_mul_of_nonneg_left hprice.le (Nat.cast_nonneg q)]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter

theorem density_bound (F : Type*) [Field F] : DensityBound F :=
  density_of_closed (fun K _ _ => (closed_fulfills K).density) F

variable {F : Type*} [Field F] {i j k r : ℕ} {w : Fin i → Fin j → Fin k → F}

theorem full_size (hw : ∀ a b c, w a b c ≠ 0) : supportSize w = i * j * k := by
  simp [supportSize, hw, mul_comm, mul_left_comm]

theorem WeightedRankLE.full (h : WeightedRankLE w r) (hw : ∀ a b c, w a b c ≠ 0)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    Real.exp (exponent F (Real.log i) (Real.log j) (Real.log k)) ≤ r := by
  have he := density_bound F i j k r hi hj hk w h
  rw [full_size hw, Nat.cast_mul, Nat.cast_mul] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem WeightedRankLE.surplus (h : WeightedRankLE w r) (hw : ∀ a b c, w a b c ≠ 0)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hi : a ≤ i) (hj : b ≤ j) :
    Real.exp (exponent F (Real.log a) (Real.log b) (Real.log k)) - (a : ℝ) * b ≤
      (r : ℝ) - (i : ℝ) * j := by
  obtain ⟨harea, hcut⟩ := h.delete hw hk hi hj
  have he := hcut.full (fun _ _ _ => hw _ _ _) ha hb hk
  rw [Nat.cast_sub ((Nat.sub_le _ _).trans harea), Nat.cast_sub (Nat.mul_le_mul hi hj),
    Nat.cast_mul, Nat.cast_mul] at he
  linarith

private theorem exact_shift {K : ℕ → Type*} [∀ n, Field (K n)] {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    (hrig : ∀ n, Rigidity (K n)) (hsq : ∀ n, MatrixExponent.omega (K n) = 9 / 4)
    {b : ℝ} {a : ℕ → ℕ} (ha : ∀ n, 0 < n → 0 < a n)
    (hlog : Tendsto (fun n => Real.log (a n) - x * y * Real.log n) atTop (nhds (b * (x * y))))
    (w : ∀ n, Fin (side n x) → Fin (side n y) → Fin (a n) → K n)
    (hw : ∀ n a b c, w n a b c ≠ 0) (r : ℕ → ℕ) (hr : ∀ n, WeightedRankLE (w n) (r n))
    {L : ℝ} (hL : L < Threshold.optimum b (max (x / y) (y / x))) :
    ∀ᶠ n in atTop, L < normalized x y r n := by
  have hl (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
      (h : L < Real.exp (-s - t) * (max (b + (y / x) * s + (x / y) * t) 0) ^ 2 / 4) :
      ∀ᶠ n in atTop, L < normalized x y r n := by
    filter_upwards [eventually_gt_atTop 0, (trimmed_shifted_surplus_limit hx hy hxy hlog s t).eventually
      (lt_mem_nhds h)] with n hn hn'
    have hi := trimmed_pos hn x s
    have hj := trimmed_pos hn y t
    have hk := ha n hn
    have hd := (hr n).surplus (hw n) hi hj hk (trimmed_le n x hs) (trimmed_le n y ht)
    have hlog {i : ℕ} (h : 0 < i) : 0 ≤ Real.log (i : ℝ) :=
      Real.log_nonneg (by exact_mod_cast h)
    rw [all_shapes (hrig n) (hsq n) (hlog hi) (hlog hj) (hlog hk)] at hd
    have hA : 1 ≤ (side n x : ℝ) * side n y := by
      exact_mod_cast Nat.mul_pos (side_pos hn x) (side_pos hn y)
    exact hn'.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd
      (Real.log_nonneg hA)) (by positivity))
  let C := max (x / y) (y / x)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨u, hu, he⟩ := (Threshold.maximum b hC).2.1
  have hbound : L < Threshold.gain b C u := he.symm ▸ hL
  unfold Threshold.gain C at hbound
  rcases le_total (x / y) (y / x) with h | h
  · apply hl u 0 hu le_rfl
    simpa [max_eq_right h] using hbound
  · apply hl 0 u le_rfl hu
    simpa [max_eq_left h] using hbound

theorem scaled_exact_surplus {K : ℕ → Type*} [∀ n, Field (K n)] {x y a : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1) (ha : 0 < a)
    (hrig : ∀ n, Rigidity (K n)) (hsq : ∀ n, MatrixExponent.omega (K n) = 9 / 4)
    (w : ∀ n, Fin (side n x) → Fin (side n y) → Fin (Threshold.width n x y a) → K n)
    (hw : ∀ n a b c, w n a b c ≠ 0) (r : ℕ → ℕ) (hr : ∀ n, WeightedRankLE (w n) (r n))
    {L : ℝ} (hL : L < Threshold.optimum (Real.log a / (x * y)) (max (x / y) (y / x))) :
    ∀ᶠ n in atTop, L < normalized x y r n := by
  apply exact_shift hx hy hxy hrig hsq _ (Threshold.log_width hx hy ha) w hw r hr hL
  intro n hn
  exact Nat.ceil_pos.mpr (by positivity)

theorem exact_surplus {K : ℕ → Type*} [∀ n, Field (K n)] {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    (hrig : ∀ n, Rigidity (K n)) (hsq : ∀ n, MatrixExponent.omega (K n) = 9 / 4)
    (w : ∀ n, Fin (side n x) → Fin (side n y) → Fin (side n (x * y)) → K n)
    (hw : ∀ n a b c, w n a b c ≠ 0) (r : ℕ → ℕ) (hr : ∀ n, WeightedRankLE (w n) (r n))
    {L : ℝ} (hL : L < Real.exp (-2) * max ((x / y) ^ 2) ((y / x) ^ 2)) :
    ∀ᶠ n in atTop, L < normalized x y r n := by
  refine exact_shift hx hy hxy hrig hsq (b := 0) (fun n hn => side_pos hn (x * y))
    (by simpa using log_side (mul_pos hx hy)) w hw r hr ?_
  rw [Threshold.optimum, ite_eq_left (by positivity), zero_div, zero_sub, mul_comm]
  rcases le_total (x / y) (y / x) with h | h
  · simpa only [max_eq_right h, max_eq_right (pow_le_pow_left₀ (by positivity) h 2)] using hL
  · simpa only [max_eq_left h, max_eq_left (pow_le_pow_left₀ (by positivity) h 2)] using hL

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

theorem homogeneous (F : Type*) [Field F] {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    exponent F (s * a) (s * b) (s * c) = s * exponent F a b c := by
  obtain ⟨K, _, ⟨alg⟩⟩ := small_field F
  have ha' := mul_nonneg hs ha
  have hb' := mul_nonneg hs hb
  have hc' := mul_nonneg hs hc
  rw [exponent_extension K F ha hb hc, exponent_extension K F ha' hb' hc']
  have he (x y z : ℝ) : load (s * a) (s * b) (s * c) x y z = s * load a b c x y z := by
    unfold load
    ring
  have hp := support K
  apply le_antisymm
  · obtain ⟨x, y, z, h, heq⟩ := hp.attains ha' hb' hc'
    rw [← heq, he]
    exact mul_le_mul_of_nonneg_left (hp.bound ha hb hc h) hs
  · obtain ⟨x, y, z, h, heq⟩ := hp.attains ha hb hc
    rw [← heq, ← he]
    exact hp.bound ha' hb' hc' h

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter
open scoped Topology

variable {F : Type*} [Field F] {i j k : ℕ}

theorem rank_rate {r : ℕ → ℕ} (hr : ∀ n, 0 < r n)
    (hadd : ∀ n m, r (n + m) ≤ r n * r m) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => (r n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 L) ∧
      ∀ n : ℕ, 0 < n → L ≤ Real.exp (Real.log (r n) / n) := by
  have hp (n) : 0 < (r n : ℝ) := Nat.cast_pos.mpr (hr n)
  let u n := Real.log (r n : ℝ)
  have hs : Subadditive u := by
    intro n m
    unfold u
    rw [← Real.log_mul (hp n).ne' (hp m).ne']
    exact Real.log_le_log (hp _) (by exact_mod_cast hadd n m)
  have hb : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hr n)) (by positivity)
  refine ⟨Real.exp hs.lim, ?_, fun n hn => Real.exp_le_exp.mpr (hs.lim_le_div hb hn.ne')⟩
  simpa only [u, Real.rpow_def_of_pos (hp _), div_eq_mul_inv] using (hs.tendsto_lim hb).rexp

variable {w : Fin i → Fin j → Fin k → F}

private theorem full_density (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hw : ∀ a b c, w a b c ≠ 0) : density w = 1 := by
  rw [density, full_size hw, Nat.cast_mul, Nat.cast_mul, div_self (by positivity)]

theorem density_power_lower (w : Fin i → Fin j → Fin k → F)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (n : ℕ) :
    (density w * Real.exp (exponent F (Real.log i) (Real.log j) (Real.log k))) ^ n ≤
      rankW (WPower w n) := by
  have hd := density_bound F _ _ _ _ (pow_pos hi n) (pow_pos hj n) (pow_pos hk n) _
    (rankW_spec (WPower w n))
  have hlog {i : ℕ} (hi : 0 < i) : 0 ≤ Real.log (i : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hi)
  rw [supportSize_power] at hd
  simp only [Nat.cast_pow, Real.log_pow] at hd
  rw [homogeneous F (hlog hi) (hlog hj) (hlog hk) (Nat.cast_nonneg _), Real.exp_nat_mul] at hd
  rw [density, mul_pow, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    mul_pow, mul_pow, mul_comm (rankW _ : ℝ)]
  exact hd

private theorem rate_spec (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hw : 0 < density w) :
    Tendsto (fun n : ℕ => (rankW (WPower w n) : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 (asymptoticRank w)) ∧
    ∀ n : ℕ, 0 < n → asymptoticRank w ≤ Real.exp (Real.log (rankW (WPower w n)) / n) := by
  have hp (n : ℕ) : 0 < rankW (WPower w n) :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (density_power_lower w hi hj hk n))
  obtain ⟨L, hl, hb⟩ := rank_rate hp (rankW_add w)
  rw [asymptoticRank, hl.limUnder_eq]
  exact ⟨hl, hb⟩

theorem tendsto_asymptoticRank (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hw : 0 < density w) :
    Tendsto (fun n : ℕ => (rankW (WPower w n) : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 (asymptoticRank w)) :=
  (rate_spec hi hj hk hw).1

private theorem zero_limit (hs : supportSize w = 0) :
    Tendsto (fun n : ℕ => (rankW (WPower w n) : ℝ) ^ (n : ℝ)⁻¹) atTop (nhds 0) := by
  classical
  have hw : ∀ b a c, w a b c = 0 := by
    simpa [supportSize, Finset.sum_eq_zero_iff] using hs
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : WeightedRankLE (WPower w n) 0 := by
    refine ⟨0, 0, 0, fun x y z => ?_⟩
    simp [WPower, hw, hn.ne']
  rw [Nat.eq_zero_of_le_zero (rankW_le h), Nat.cast_zero, Real.zero_rpow (by positivity)]

theorem asymptotic_zero (hs : supportSize w = 0) : asymptoticRank w = 0 :=
  (zero_limit hs).limUnder_eq

theorem asymptotic_converges (w : Fin i → Fin j → Fin k → F) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (rankW (WPower w n) : ℝ) ^ (n : ℝ)⁻¹) atTop (nhds (asymptoticRank w)) := by
  rcases (supportSize w).eq_zero_or_pos with h | h
  · rw [asymptotic_zero h]
    exact zero_limit h
  exact tendsto_asymptoticRank hi hj hk (by unfold density; positivity)

theorem asymptotic_density (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hw : 0 < density w) :
    density w * Real.exp (exponent F (Real.log i) (Real.log j) (Real.log k)) ≤ asymptoticRank w := by
  apply ge_of_tendsto (tendsto_asymptoticRank hi hj hk hw)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := Real.rpow_le_rpow (by positivity) (density_power_lower w hi hj hk n)
    (by positivity : 0 ≤ (n : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (by positivity) hn.ne'] at h

theorem asymptotic_le_power (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hw : 0 < density w)
    {n : ℕ} (hn : 0 < n) : asymptoticRank w ^ n ≤ (rankW (WPower w n) : ℝ) := by
  have h := (rate_spec hi hj hk hw).2 n hn
  have hp : 0 < (rankW (WPower w n) : ℝ) :=
    lt_of_lt_of_le (by positivity) (density_power_lower w hi hj hk n)
  have hpos : 0 < asymptoticRank w := lt_of_lt_of_le (by positivity) (asymptotic_density hi hj hk hw)
  rw [div_eq_mul_inv, ← Real.rpow_def_of_pos hp] at h
  have hh := pow_le_pow_left₀ hpos.le h n
  rwa [Real.rpow_inv_natCast_pow hp.le hn.ne'] at hh

theorem ordinary_rank (F : Type*) [Field F] (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    asymptoticRank (ordinary F i j k) =
      Real.exp (exponent F (Real.log i) (Real.log j) (Real.log k)) := by
  let w := ordinary F i j k
  have hd : density w = 1 := full_density hi hj hk (fun _ _ _ => one_ne_zero)
  have hw : 0 < density w := hd.symm ▸ zero_lt_one
  have hlo := asymptotic_density hi hj hk hw
  rw [hd, one_mul] at hlo
  refine le_antisymm ?_ hlo
  by_contra! hlt
  have hpos : 0 < asymptoticRank w := (Real.exp_pos _).trans_le hlo
  obtain ⟨n, r, hn, hr, he⟩ := fixed_rank hi hj hk ((Real.lt_log_iff_exp_lt hpos).mpr hlt)
  have hR : rankW (WPower w n) ≤ r := by
    apply rankW_le
    rw [show WPower w n = (fun _ _ _ => 1) from WPower_one n]
    exact hr
  have hp : 0 < (rankW (WPower w n) : ℝ) :=
    lt_of_lt_of_le (by positivity) (density_power_lower w hi hj hk n)
  have hh := (rate_spec hi hj hk hw).2 n hn
  apply (lt_irrefl (asymptoticRank w))
  calc
    _ ≤ Real.exp (Real.log (rankW (WPower w n)) / n) := hh
    _ ≤ Real.exp (Real.log r / n) := by gcongr
    _ < _ := (Real.lt_log_iff_exp_lt hpos).mp he

theorem minimum_rank (F : Type*) [Field F] (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    IsLeast {s | ∃ w : Fin i → Fin j → Fin k → F,
        (∀ a b c, w a b c ≠ 0) ∧ asymptoticRank w = s}
      (Real.exp (exponent F (Real.log i) (Real.log j) (Real.log k))) := by
  refine ⟨⟨ordinary F i j k, fun _ _ _ => one_ne_zero, ordinary_rank F hi hj hk⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hd := full_density hi hj hk hw
  have h := asymptotic_density (w := w) hi hj hk (hd.symm ▸ zero_lt_one)
  rwa [hd, one_mul] at h

theorem minimum_eq_benchmark (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    asymptoticRank (ordinary F i j k) = Real.exp (U (Real.log i) (Real.log j) (Real.log k)) ∧
    IsLeast {s | ∃ w : Fin i → Fin j → Fin k → F,
        (∀ a b c, w a b c ≠ 0) ∧ asymptoticRank w = s}
      (Real.exp (U (Real.log i) (Real.log j) (Real.log k))) := by
  rw [← all_shapes hr hs (Real.log_nonneg (by exact_mod_cast hi))
    (Real.log_nonneg (by exact_mod_cast hj)) (Real.log_nonneg (by exact_mod_cast hk))]
  exact ⟨ordinary_rank F hi hj hk, minimum_rank F hi hj hk⟩

theorem ordinary_square (F : Type*) [Field F] (hi : 0 < i) :
    asymptoticRank (ordinary F i i i) = (i : ℝ) ^ MatrixExponent.omega F := by
  have h := homogeneous F zero_le_one zero_le_one zero_le_one
    (Real.log_nonneg (by exact_mod_cast hi : 1 ≤ (i : ℝ)))
  rw [mul_one, square] at h
  rw [ordinary_rank F hi hi hi, h, Real.rpow_def_of_pos (by positivity)]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
    {i j k r n : ℕ} {w : Fin i → Fin j → Fin k → F}

def extend (K : Type*) [Field K] [Algebra F K] (w : Fin i → Fin j → Fin k → F)
    (x : Fin i) (y : Fin j) (z : Fin k) := algebraMap F K (w x y z)

theorem WPower_extend (w : Fin i → Fin j → Fin k → F) (n : ℕ) :
    WPower (extend K w) n = extend K (WPower w n) := by
  funext x y z
  simp only [WPower, extend, map_prod]

theorem density_extend (w : Fin i → Fin j → Fin k → F) : density (extend K w) = density w := by
  unfold density extend
  rw [supportSize_map]

theorem extension_lower (h : WeightedRankLE (WPower (extend K w) n) r)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hw : 0 < density w) (hn : 0 < n) :
    asymptoticRank w ^ n ≤ r := by
  rw [WPower_extend] at h
  obtain ⟨L, _, _, _, hL⟩ := finiteTypeWeighted (algebraMap F K) (WPower w n) h
  have : Module.Finite F L := finite_of_finite_type_of_isJacobsonRing F L
  change WeightedRankLE (extend L (WPower w n)) r at hL
  rw [← WPower_extend] at hL
  let D := Module.finrank F L ^ 2
  have hp : 0 < asymptoticRank w := lt_of_lt_of_le (by positivity) (asymptotic_density hi hj hk hw)
  apply TensorSpectrum.le_of_pow_le_polynomial_mul_pow _ _ (D + 1) 0
    (by positivity) (by positivity) (by positivity) le_rfl
  intro m hm
  let t := rankW (WPower (extend L w) (n * m))
  have ht : t ≤ r ^ m := (rankW_mul (extend L w) n m hm).trans (Nat.pow_le_pow_left (rankW_le hL) _)
  have ht' : WeightedRankLE (extend L (WPower w (n * m))) t := by
    rw [← WPower_extend]
    exact rankW_spec _
  have hd := rankW_le (descendWeighted (F := F) ht')
  rw [← pow_mul, Real.rpow_zero, mul_one]
  calc
    _ ≤ (rankW (WPower w (n * m)) : ℝ) := asymptotic_le_power hi hj hk hw (Nat.mul_pos hn hm)
    _ ≤ (t : ℝ) * D := by exact_mod_cast hd
    _ ≤ (r : ℝ) ^ m * (D + 1) := by gcongr; exact_mod_cast ht; linarith
    _ = _ := mul_comm _ _

theorem asymptotic_extension (K : Type*) [Field K] [Algebra F K]
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    asymptoticRank (extend K w) = asymptoticRank w := by
  rcases (supportSize w).eq_zero_or_pos with h | h
  · have he : supportSize (extend K w) = 0 := (supportSize_map _ _).trans h
    rw [asymptotic_zero he, asymptotic_zero h]
  have hw : 0 < density w := by unfold density; positivity
  have h := tendsto_asymptoticRank hi hj hk hw
  have hw' : 0 < density (extend K w) := by rwa [density_extend]
  have h' := tendsto_asymptoticRank hi hj hk hw'
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto h' h
    filter_upwards [] with n
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [WPower_extend]
    exact_mod_cast rankW_le ((rankW_spec (WPower w n)).map (algebraMap F K))
  · have hp : 0 < asymptoticRank w := lt_of_lt_of_le (by positivity) (asymptotic_density hi hj hk hw)
    apply ge_of_tendsto h'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← Real.pow_rpow_inv_natCast hp.le hn.ne']
    exact Real.rpow_le_rpow (by positivity)
      (extension_lower (rankW_spec (WPower (extend K w) n)) hi hj hk hw hn) (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

theorem rank_of_dual {F : Type*} [Field F] (h : 1 / 2 < dual F 1 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, ∃ s j r : ℕ, n ≤ s ∧
      (s : ℝ) ^ (1 / 2 + ε) ≤ j ∧ (r : ℝ) ≤ (s : ℝ) ^ (2 + δ) ∧ RankLE F s s j r := by
  have hz := coordinate_plane F zero_le_one zero_le_one (le_rfl : (0 : ℝ) ≤ 0)
    (Or.inr (Or.inr rfl))
  obtain ⟨c, ⟨⟨hc, _⟩, he⟩, hlt⟩ := exists_lt_of_lt_csSup
    (show {c ∈ Set.Icc 0 (min 1 1) | exponent F 1 1 c = 1 + 1}.Nonempty from
      ⟨0, by simp [hz]⟩) h
  refine ⟨c - 1 / 2, by linarith, ?_⟩
  intro δ hδ n
  obtain ⟨m, r, hm, hr, hrs⟩ := (exponent_lt_iff_rank zero_le_one zero_le_one hc).mp
    (show exponent F 1 1 c < 2 + δ by linarith)
  rw [side_one] at hr
  refine ⟨m ^ n, (side m c) ^ n, r ^ n, (Nat.lt_pow_self (by omega : 1 < m)).le, ?_, ?_, hr.pow n⟩
  · rw [show 1 / 2 + (c - 1 / 2) = c by ring]
    exact Nat.ceil_le.mp (side_pow (le_rfl : side m c ≤ _) n)
  · rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
      mul_comm (n : ℝ), Real.rpow_mul_natCast (by positivity)]
    exact pow_le_pow_left₀ (by positivity) hrs.le _

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {i j k r : ℕ}

variable {w : Fin i → Fin j → Fin k → F}

theorem WeightedRankLE.border (hr : WeightedRankLE w r) : BorderRankLE w r :=
  fun _ h => h _ (hr.map (algebraMap F (AlgebraicClosure F)))

open Border in
private theorem closure_pow (h : ZClosure (rankSet F i j k r) (coefficients w)) (n : ℕ) :
    rankW (WPower w n) ≤ (n + 1) ^ Fintype.card (Coordinates i j k) * r ^ n := by
  obtain ⟨d, hd, y, c, hy, he⟩ := h.power n
  choose A B C hABC using fun t => rankSet_power (hy t) n
  have hr : WeightedRankLE (WPower w n) (d * r ^ n) := by
    let e : Fin (d * r ^ n) ≃ Fin d × Fin (r ^ n) := finProdFinEquiv.symm
    refine ⟨fun t x => c (e t).1 * A (e t).1 (e t).2 x,
      fun t y => B (e t).1 (e t).2 y, fun t z => C (e t).1 (e t).2 z, ?_⟩
    intro x y' z
    change _ = coefficients (WPower w n) (x, y', z)
    rw [← coefficients_pow, he, ← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    apply Finset.sum_congr rfl
    intro t _
    change _ = c t * powerTable (y t) n (x, y', z)
    rw [← hABC, Finset.mul_sum]
    simp only [mul_assoc]
  exact (rankW_le hr).trans (Nat.mul_le_mul_right _ hd)

theorem BorderRankLE.asymptotic (h : BorderRankLE w r) (hi : 0 < i) (hj : 0 < j)
    (hk : 0 < k) : asymptoticRank w ≤ r := by
  rcases (supportSize w).eq_zero_or_pos with he | he
  · rw [asymptotic_zero he]; positivity
  have hw : 0 < Rectangle.density w := by unfold Rectangle.density; positivity
  have hp : 0 < asymptoticRank w := lt_of_lt_of_le (by positivity) (asymptotic_density hi hj hk hw)
  apply TensorSpectrum.le_of_pow_le_polynomial_mul_pow _ _ 1 (Fintype.card (Coordinates i j k))
    (by positivity) hp.le (by norm_num) (by positivity)
  intro n hn
  have hr := rankW_spec (WPower (extend (AlgebraicClosure F) w) n)
  rw [one_mul, Real.rpow_natCast]
  exact (extension_lower hr hi hj hk hw hn).trans (by exact_mod_cast closure_pow h n)

theorem BorderRankLE.density (h : BorderRankLE w r) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    Rectangle.density w * Real.exp (exponent F (Real.log i) (Real.log j) (Real.log k)) ≤ r := by
  rcases le_or_gt (Rectangle.density w) 0 with hw | hw
  · exact (mul_nonpos_of_nonpos_of_nonneg hw (Real.exp_nonneg _)).trans (by positivity)
  · exact (asymptotic_density hi hj hk hw).trans (h.asymptotic hi hj hk)

theorem BorderRankLE.full (h : BorderRankLE w r) (hw : ∀ a b c, w a b c ≠ 0)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    Real.exp (exponent F (Real.log i) (Real.log j) (Real.log k)) ≤ r := by
  have hd := h.density hi hj hk
  rwa [Rectangle.density, full_size hw, Nat.cast_mul, Nat.cast_mul,
    div_self (by positivity), one_mul] at hd

theorem cell_bound (F : Type*) [Field F] : CellBound F :=
  cells_of_closed (fun K _ _ => (closed_fulfills K).cells) F

theorem ZClosure.cells (h : ZClosure (rankSet F i j k r) (coefficients w)) {u : Finset (Pos i j)}
    (hu : u.Nonempty) (hw : ∀ x y z, w x y z ≠ 0 ↔ (x, y) ∈ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    Real.exp (exponent F (short i j u.card) (Real.log u.card - short i j u.card)
      (Real.log k)) ≤ r := by
  obtain ⟨ha, hb⟩ := short_bounds hi hj hu.card_pos
  have hc : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  apply TensorSpectrum.le_of_pow_le_polynomial_mul_pow _ _ 1 (Fintype.card (Coordinates i j k))
    (by positivity) (by positivity) (by norm_num) (by positivity)
  intro n _
  obtain ⟨s, hs, hs'⟩ := power_cells hw hk n
  have hs₀ : s.Nonempty := Finset.card_pos.mp (hs.symm ▸ pow_pos hu.card_pos n)
  have hh := cell_bound F _ _ _ _ (pow_pos hi n) (pow_pos hj n) (pow_pos hk n) _ s hs₀ hs'
    (rankW_spec (WPower w n))
  simp only [hs, short_pow, Nat.cast_pow, Real.log_pow, ← mul_sub] at hh
  rw [homogeneous F ha (sub_nonneg.mpr hb) hc (Nat.cast_nonneg _), Real.exp_nat_mul] at hh
  rw [one_mul, Real.rpow_natCast]
  exact hh.trans (by exact_mod_cast closure_pow h n)

theorem BorderRankLE.cells (h : BorderRankLE w r) {u : Finset (Pos i j)}
    (hu : u.Nonempty) (hw : ∀ x y z, w x y z ≠ 0 ↔ (x, y) ∈ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    Real.exp (exponent F (short i j u.card) (Real.log u.card - short i j u.card)
      (Real.log k)) ≤ r := by
  let K := AlgebraicClosure F
  let v x y z := algebraMap F K (w x y z)
  have hv (x y z) : v x y z ≠ 0 ↔ (x, y) ∈ u := by simpa [v] using hw x y z
  obtain ⟨ha, hb⟩ := short_bounds hi hj hu.card_pos
  have hc : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  rw [← exponent_extension F K ha (sub_nonneg.mpr hb) hc]
  exact ZClosure.cells h hu hv hi hj hk

theorem BorderRankLE.surplus (h : BorderRankLE w r) (hw : ∀ a b c, w a b c ≠ 0)
    {q : ℕ} (hq : 0 < q) (hk : 0 < k) (hq' : q ≤ i * j) :
    Real.exp (exponent F (short i j q) (Real.log q - short i j q) (Real.log k)) - q ≤
      (r : ℝ) - (i : ℝ) * j := by
  have hi : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at hq'; omega)
  have hj : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hq'; omega)
  obtain ⟨harea, u, he, hcut⟩ := h.delete hw hk hq'
  have hu : u.Nonempty := Finset.card_pos.mp (he.symm ▸ hq)
  have hm (x y z) : mask w u x y z ≠ 0 ↔ (x, y) ∈ u := by simp [mask, hw]
  have hl := hcut.cells hu hm hi hj hk
  rw [he, Nat.cast_sub ((Nat.sub_le _ _).trans harea), Nat.cast_sub hq', Nat.cast_mul] at hl
  linarith

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter

private theorem short_left {i j a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hi : a ≤ i) (hj : b ≤ j)
    (he : a = i ∨ a = b) : short i j (a * b) = Real.log a := by
  have hb := ha.trans_le hab
  have hlog {s t : ℕ} (hs : 0 < s) (h : s ≤ t) : Real.log s ≤ Real.log t :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [short, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  apply le_antisymm _ (le_min (le_min (hlog ha hi) (hlog ha (hab.trans hj)))
    (by linarith [hlog ha hab]))
  rcases he with he | he
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans_eq (by rw [he]))
  · exact (min_le_right _ _).trans_eq (by rw [he]; ring)

private theorem trim_longer (u : ℝ) {x y : ℝ} (hxy : x < y) :
    ∀ᶠ n : ℕ in atTop, side n x ≤ trimmed n y u := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hxy)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, h.eventually_ge_atTop (Real.exp u)] with n hn he
  apply Nat.ceil_mono
  rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
  change Real.exp u ≤ (n : ℝ) ^ (y - x) at he
  rwa [Real.rpow_sub (by positivity), le_div_iff₀ (by positivity)] at he

private theorem exponent_short (F : Type*) [Field F] {i j a b k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (h : short i j (a * b) = Real.log a ∨ short i j (a * b) = Real.log b) :
    exponent F (short i j (a * b)) (Real.log (a * b : ℕ) - short i j (a * b)) (Real.log k) =
      exponent F (Real.log a) (Real.log b) (Real.log k) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  rcases h with h | h
  · rw [h, add_sub_cancel_left]
  · rw [h, add_sub_cancel_right]
    exact transpose _ (Real.log_nonneg (by exact_mod_cast hb))
      (Real.log_nonneg (by exact_mod_cast ha)) (Real.log_nonneg (by exact_mod_cast hk))

private theorem border_shift {K : ℕ → Type*} [∀ n, Field (K n)] {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    (hrig : ∀ n, Rigidity (K n)) (hsq : ∀ n, MatrixExponent.omega (K n) = 9 / 4)
    {b : ℝ} {a : ℕ → ℕ} (ha : ∀ n, 0 < n → 0 < a n)
    (hlog : Tendsto (fun n => Real.log (a n) - x * y * Real.log n) atTop (nhds (b * (x * y))))
    (w : ∀ n, Fin (side n x) → Fin (side n y) → Fin (a n) → K n)
    (hw : ∀ n a b c, w n a b c ≠ 0) (r : ℕ → ℕ) (hr : ∀ n, BorderRankLE (w n) (r n))
    {L : ℝ} (hL : L < Threshold.optimum b (min (x / y) (y / x))) :
    ∀ᶠ n in atTop, L < normalized x y r n := by
  have hl (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
      (h : L < Real.exp (-s - t) * (max (b + (y / x) * s + (x / y) * t) 0) ^ 2 / 4)
      (hfit : ∀ᶠ n : ℕ in atTop,
        let a := trimmed n x s
        let b := trimmed n y t
        let z := short (side n x) (side n y) (a * b)
        z = Real.log a ∨ z = Real.log b) :
      ∀ᶠ n in atTop, L < normalized x y r n := by
    filter_upwards [eventually_gt_atTop 0, (trimmed_shifted_surplus_limit hx hy hxy hlog s t).eventually
      (lt_mem_nhds h), hfit] with n hn hn' hfit'
    have hi := trimmed_pos hn x s
    have hj := trimmed_pos hn y t
    have hk := ha n hn
    have hd := (hr n).surplus (hw n) (Nat.mul_pos hi hj) hk
      (Nat.mul_le_mul (trimmed_le n x hs) (trimmed_le n y ht))
    have hlog {i : ℕ} (h : 0 < i) : 0 ≤ Real.log (i : ℝ) :=
      Real.log_nonneg (by exact_mod_cast h)
    rw [exponent_short _ hi hj hk hfit', Nat.cast_mul,
      all_shapes (hrig n) (hsq n) (hlog hi) (hlog hj) (hlog hk)] at hd
    have hA : 1 ≤ (side n x : ℝ) * side n y := by
      exact_mod_cast Nat.mul_pos (side_pos hn x) (side_pos hn y)
    exact hn'.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd
      (Real.log_nonneg hA)) (by positivity))
  let C := min (x / y) (y / x)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨u, hu, he⟩ := (Threshold.maximum b hC).2.1
  have hbound : L < Threshold.gain b C u := he.symm ▸ hL
  unfold Threshold.gain C at hbound
  rcases lt_trichotomy x y with h | rfl | h
  · apply hl 0 u le_rfl hu
    · have hh : x / y ≤ y / x := by gcongr
      simpa [min_eq_left hh] using hbound
    · filter_upwards [eventually_gt_atTop 0, trim_longer u h] with n hn he
      left
      rw [trimmed_zero]
      exact short_left (side_pos hn x) he le_rfl (trimmed_le n y hu) (.inl rfl)
  · apply hl (u / 2) (u / 2) (by positivity) (by positivity)
    · simpa [show -(u / 2) - u / 2 = -u by ring, div_self hx.ne', add_assoc] using hbound
    · filter_upwards [eventually_gt_atTop 0] with n hn
      left
      have h' := trimmed_le n x (show 0 ≤ u / 2 by positivity)
      exact short_left (trimmed_pos hn x _) le_rfl h' h' (.inr rfl)
  · apply hl u 0 hu le_rfl
    · have hh : y / x ≤ x / y := by gcongr
      simpa [min_eq_right hh] using hbound
    · filter_upwards [eventually_gt_atTop 0, trim_longer u h] with n hn he
      right
      rw [trimmed_zero]
      rw [show short (side n x) (side n y) (trimmed n x u * side n y) =
        short (side n y) (side n x) (side n y * trimmed n x u) by simp [short, min_comm, mul_comm]]
      exact short_left (side_pos hn y) he le_rfl (trimmed_le n x hu) (.inl rfl)

theorem scaled_border_surplus {K : ℕ → Type*} [∀ n, Field (K n)] {x y a : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1) (ha : 0 < a)
    (hrig : ∀ n, Rigidity (K n)) (hsq : ∀ n, MatrixExponent.omega (K n) = 9 / 4)
    (w : ∀ n, Fin (side n x) → Fin (side n y) → Fin (Threshold.width n x y a) → K n)
    (hw : ∀ n a b c, w n a b c ≠ 0) (r : ℕ → ℕ) (hr : ∀ n, BorderRankLE (w n) (r n))
    {L : ℝ} (hL : L < Threshold.optimum (Real.log a / (x * y)) (min (x / y) (y / x))) :
    ∀ᶠ n in atTop, L < normalized x y r n := by
  apply border_shift hx hy hxy hrig hsq _ (Threshold.log_width hx hy ha) w hw r hr hL
  intro n hn
  exact Nat.ceil_pos.mpr (by positivity)

theorem border_surplus {K : ℕ → Type*} [∀ n, Field (K n)] {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1)
    (hrig : ∀ n, Rigidity (K n)) (hsq : ∀ n, MatrixExponent.omega (K n) = 9 / 4)
    (w : ∀ n, Fin (side n x) → Fin (side n y) → Fin (side n (x * y)) → K n)
    (hw : ∀ n a b c, w n a b c ≠ 0) (r : ℕ → ℕ) (hr : ∀ n, BorderRankLE (w n) (r n))
    {L : ℝ} (hL : L < Real.exp (-2) * min ((x / y) ^ 2) ((y / x) ^ 2)) :
    ∀ᶠ n in atTop, L < normalized x y r n := by
  refine border_shift hx hy hxy hrig hsq (b := 0) (fun n hn => side_pos hn (x * y))
    (by simpa using log_side (mul_pos hx hy)) w hw r hr ?_
  rw [Threshold.optimum, ite_eq_left (by positivity), zero_div, zero_sub, mul_comm]
  rcases le_total (x / y) (y / x) with h | h
  · simpa only [min_eq_left h, min_eq_left (pow_le_pow_left₀ (by positivity) h 2)] using hL
  · simpa only [min_eq_right h, min_eq_right (pow_le_pow_left₀ (by positivity) h 2)] using hL

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end

section
universe u

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup

private theorem remainder_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (t : ℝ) :
    Real.exp (a * t) - 1 - a * t ≤ Real.exp (b * t) - 1 - b * t := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((b - a) * t)) (Real.exp_pos (a * t)).le
  rw [← Real.exp_add, show a * t + (b - a) * t = b * t by ring] at h
  have hh : 0 ≤ (Real.exp (a * t) - 1) * ((b - a) * t) := by
    rcases le_total 0 t with ht | ht
    · exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha ht)))
        (mul_nonneg (sub_nonneg.mpr hab) ht)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha ht)))
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) ht)
  linarith only [h, hh]

theorem gain_tangent {d b x : ℝ} (hd : 1 ≤ d) (hdb : d ≤ b) (hx : 0 ≤ x) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ y : ℝ, b ^ x - d ^ x + t * (y - x) ≤ b ^ y - d ^ y := by
  have hd₀ := zero_lt_one.trans_le hd
  have hb₀ := hd₀.trans_le hdb
  have ha := Real.log_nonneg hd
  have hab := Real.log_le_log hd₀ hdb
  have hpow := Real.rpow_le_rpow hd₀.le hdb hx
  refine ⟨b ^ x * Real.log b - d ^ x * Real.log d, sub_nonneg.mpr
    (mul_le_mul hpow hab ha (by positivity)), ?_⟩
  intro y
  have h := remainder_mono ha hab (y - x)
  have h₀ : 0 ≤ Real.exp (Real.log d * (y - x)) - 1 - Real.log d * (y - x) := by
    linarith only [Real.add_one_le_exp (Real.log d * (y - x))]
  have he := mul_le_mul hpow h h₀ (by positivity)
  have hr (a : ℝ) (ha : 0 < a) : a ^ x * Real.exp (Real.log a * (y - x)) = a ^ y := by
    rw [← Real.rpow_def_of_pos ha, ← Real.rpow_add ha, add_sub_cancel]
  linarith only [he, hr d hd₀, hr b hb₀]

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x + x * (Real.log y - Real.log x) ≤ y := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne', mul_sub x (y / x), mul_div_cancel₀ _ hx.ne'] at h
  linarith

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral Speedup

namespace Speedup

variable {K : Type} [Field K] [Infinite K] {X : Leg → Type} [∀ s, Fintype (X s)]
    {d m : ℕ} {a b : Leg} {f : Tensor K Leg →+* NNReal}

private theorem one_group (P : Family K X d) (A : Family K X m) (hm : 0 < m)
    (hd : ∀ s, Fintype.card (X s) ≤ d) (hf : Monotone f) (hab : a ≠ b) :
    (f (table (form P + form A)) : ℝ) ≤
      (d : ℝ) + m + f (Tensor.wire K a b d) - f (Tensor.wire K a b m) := by
  have hw : (f (Tensor.wire K a b m) : ℝ) ≤ m := by
    have h := hf (Tensor.le_term_count (Raw.wire K a b m))
    change f (Tensor.wire K a b m) ≤ f (Fintype.card (Fin m) : Tensor K Leg) at h
    rw [Fintype.card_fin, map_natCast] at h
    exact_mod_cast h
  apply (spanning_dense P A hd).price f hf
    (by linarith [show 0 ≤ (f (Tensor.wire K a b d) : ℝ) by positivity])
  rintro _ ⟨B, hB, rfl⟩
  let M := (d : Tensor K Leg) + (m : Tensor K Leg) + Tensor.wire K a b d
  have hpath := degeneration (extend m B) (extend m A) (extra X a b m)
    hm hab hB.extend (extra_const a b)
  have h := hpath.price f hf (B := (f M : ℝ)) (by positivity)
    (fun _ hx => NNReal.coe_le_coe.mpr (hf hx))
  change (f (table _) : ℝ) ≤ _ at h
  rw [table_extra] at h
  unfold M at h
  rw [map_add, map_add, map_add, map_natCast, map_natCast] at h
  exact le_sub_iff_add_le.mpr h

omit [Infinite K] [∀ s, Fintype (X s)] in
private theorem split_form (A : Family K X (d + m)) :
    ∃ P : Family K X d, ∃ B : Family K X m, form A = form P + form B := by
  exact ⟨fun l => A (Fin.castAdd m l), fun l => A (Fin.natAdd d l),
    funext fun _ => Fin.sum_univ_add _⟩

theorem groups (hf : Monotone f) (hab : a ≠ b) (hd : ∀ s, Fintype.card (X s) ≤ d) (hm : 0 < m)
    (h : ℕ) {r : ℕ} (hr : (d + m) * h ≤ r) (A : Family K X r) :
    (f (table (form A)) : ℝ) + h * ((f (Tensor.wire K a b m) : ℝ) - f (Tensor.wire K a b d)) ≤ r := by
  induction h generalizing r with
  | zero =>
    have h := hf (form_le A)
    rw [map_natCast] at h
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact_mod_cast h
  | succ h ih =>
    rw [Nat.mul_succ] at hr
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show d + m ≤ r by omega)
    obtain ⟨P, B, hA⟩ := split_form A
    obtain ⟨P₁, P₂, hP⟩ := split_form P
    have h₁ := one_group P₁ P₂ hm hd hf hab
    have h₂ := ih (by omega : (d + m) * h ≤ l) B
    have h₃ := NNReal.coe_le_coe.mpr (hf (table_add_le (form P) (form B)))
    rw [← hA, map_add, NNReal.coe_add, hP] at h₃
    rw [Nat.cast_succ, Nat.cast_add, Nat.cast_add]
    linarith only [h₁, h₂, h₃]

end Speedup

theorem grouped_price {K : Type} [Field K] [Infinite K]
    (X : Fin 3 → Type) [∀ s, Fintype (X s)] (T : (∀ s, X s) → K) {d g r : ℕ}
    (hd : ∀ s, Fintype.card (X s) ≤ d) (hg : d < g)
    (hr : Tensor.ofRaw (Raw.ofTable X T) ≤ (r : Tensor K (Fin 3)))
    (f : Tensor K (Fin 3) →+* NNReal) (hf : Monotone f) (a b : Fin 3) (hab : a ≠ b) :
    (f (Tensor.ofRaw (Raw.ofTable X T)) : ℝ) + (r / g : ℕ) *
      ((f (Tensor.wire K a b (g - d)) : ℝ) - (f (Tensor.wire K a b d) : ℝ)) ≤ (r : ℝ) := by
  obtain ⟨A, rfl⟩ := exists_form hr
  apply groups hf hab hd (Nat.sub_pos_of_lt hg) (r / g) _ A
  rw [Nat.add_sub_of_le hg.le]
  exact Nat.mul_div_le _ _

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
open Set Filter
open scoped Topology

private def profile (v : ℝ) := ((v - 1) ^ (3 / 4 : ℝ) - 1) / v

private theorem sample : profile 17 = 7 / 17 := by
  have h : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  unfold profile
  rw [show (17 : ℝ) - 1 = 16 by norm_num, h]
  norm_num

theorem cStar_greatest : IsGreatest {y | ∃ v : ℝ, 2 < v ∧ y = ((v - 1) ^ (3 / 4 : ℝ) - 1) / v} cStar := by
  have ht : ∀ᶠ v : ℝ in atTop, profile v ≤ 7 / 17 := by
    have h := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [eventually_ge_atTop (2 : ℝ), h.eventually_lt_const (by norm_num : (0 : ℝ) < 7 / 17)]
      with v hv h'
    have hv' : 0 < v := by linarith
    calc
      profile v ≤ v ^ (3 / 4 : ℝ) / v := by
        unfold profile
        gcongr
        exact (sub_le_self _ zero_le_one).trans (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
      _ = v ^ (-(1 / 4) : ℝ) := by rw [show (-(1 / 4) : ℝ) = 3 / 4 - 1 by norm_num, Real.rpow_sub hv', Real.rpow_one]
      _ ≤ _ := h'.le
  obtain ⟨V, hV⟩ := eventually_atTop.mp ht
  let I := Icc (2 : ℝ) (max 17 V)
  have hi : (17 : ℝ) ∈ I := ⟨by norm_num, le_max_left _ _⟩
  have hc : ContinuousOn profile I := by
    unfold profile
    exact (((continuousOn_id.sub continuousOn_const).rpow_const (fun _ _ => Or.inr (by norm_num))).sub
      continuousOn_const).div continuousOn_id (fun v hv => by change v ≠ 0; linarith [hv.1])
  obtain ⟨v, hv, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_, hi⟩ hc
  have hmax : 7 / 17 ≤ profile v := sample.symm.trans_le (hm hi)
  have hlt : 2 < v := lt_of_le_of_ne hv.1 (by rintro rfl; norm_num [profile] at hmax)
  have h : IsGreatest {y | ∃ v : ℝ, 2 < v ∧ y = ((v - 1) ^ (3 / 4 : ℝ) - 1) / v} (profile v) := by
    refine ⟨⟨v, hlt, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    by_cases h' : w ≤ max 17 V
    · exact hm ⟨hw.le, h'⟩
    · exact (hV _ ((le_max_right _ _).trans (le_of_not_ge h'))).trans hmax
  rwa [cStar, h.csSup_eq]

theorem cStar_lower : 7 / 17 ≤ cStar :=
  cStar_greatest.2 ⟨17, by norm_num, sample.symm⟩

theorem square_limit {r : ℕ → ℕ}
    (h : ∀ s g : ℕ, 2 ≤ s → 2 * s ^ 2 < g →
      (s : ℝ) ^ (9 / 4 : ℝ) + (⌊(s : ℝ) ^ (9 / 4 : ℝ) / g⌋₊ : ℝ) *
        (((g : ℝ) - (s : ℝ) ^ 2) ^ (3 / 4 : ℝ) - ((s : ℝ) ^ 2) ^ (3 / 4 : ℝ)) ≤ r s)
    {c : ℝ} (hc : c < cStar) :
    ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ (9 / 4 : ℝ) + c * (s : ℝ) ^ (7 / 4 : ℝ) ≤ r s := by
  obtain ⟨v, hv, he⟩ := cStar_greatest.1
  have hv₀ : 0 < v := by linarith
  let g (s : ℕ) := ⌈v * (s : ℝ) ^ 2⌉₊
  let b (s : ℕ) := (g s : ℝ) / (s : ℝ) ^ 2
  let w (s : ℕ) := (s : ℝ) ^ (1 / 4 : ℝ)
  have hs : Tendsto (fun s : ℕ => (s : ℝ) ^ 2) atTop atTop := by
    simpa only [Function.comp_def, Real.rpow_two] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hb : Tendsto b atTop (𝓝 v) := (tendsto_nat_ceil_mul_div_atTop hv₀.le).comp hs
  have hw : Tendsto w atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun s => w s / b s) atTop atTop :=
    hw.atTop_mul_pos (inv_pos.mpr hv₀) (hb.inv₀ hv₀.ne')
  have hfloor := tendsto_nat_floor_div_atTop.comp hratio
  have hterm := ((hb.sub_const 1).rpow_const (p := (3 / 4 : ℝ)) (Or.inr (by norm_num))).sub_const 1
  have hlim := (hfloor.mul hterm).div hb hv₀.ne'
  rw [one_mul, ← he] at hlim
  filter_upwards [eventually_ge_atTop 2, hlim.eventually_const_lt hc] with s hs hlt
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hg : 2 * s ^ 2 < g s := by
    apply Nat.lt_ceil.mpr
    push_cast
    exact mul_lt_mul_of_pos_right hv (by positivity)
  have hgs : (s : ℝ) ^ 2 < g s := by exact_mod_cast (show s ^ 2 < g s by omega)
  have hg₀ : 0 < (g s : ℝ) := (sq_nonneg _).trans_lt hgs
  have hw₀ : 0 < w s := by unfold w; positivity
  have hb₀ : 1 < b s := (one_lt_div (by positivity)).mpr hgs
  have h9 : (s : ℝ) ^ (9 / 4 : ℝ) / g s = w s / b s := by
    rw [show (9 / 4 : ℝ) = 1 / 4 + 2 by norm_num, Real.rpow_add hs₀, Real.rpow_two]
    unfold w b
    field_simp
  have h7 : (s : ℝ) ^ (7 / 4 : ℝ) = w s * ((s : ℝ) ^ 2) ^ (3 / 4 : ℝ) := by
    unfold w
    rw [← Real.rpow_natCast_mul hs₀.le, ← Real.rpow_add hs₀]
    norm_num
  have heq : ((g s : ℝ) - (s : ℝ) ^ 2) ^ (3 / 4 : ℝ) =
      (b s - 1) ^ (3 / 4 : ℝ) * ((s : ℝ) ^ 2) ^ (3 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by linarith) (by positivity)]
    unfold b
    congr 1
    field_simp
  refine le_trans ?_ (h s (g s) hs hg)
  apply add_le_add_right
  rw [h9, heq, h7]
  change c < (⌊w s / b s⌋₊ : ℝ) / (w s / b s) * ((b s - 1) ^ (3 / 4 : ℝ) - 1) / b s at hlt
  have h' : c * w s ≤ (⌊w s / b s⌋₊ : ℝ) * ((b s - 1) ^ (3 / 4 : ℝ) - 1) := by
    apply (le_div_iff₀ hw₀).mp
    convert hlt.le using 1
    field_simp
  linarith only [mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ ((s : ℝ) ^ 2) ^ (3 / 4 : ℝ))]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral

theorem value_pow (F : Type*) [Field F] {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (n : ℕ) : value F (i ^ n) (j ^ n) (k ^ n) = (value F i j k) ^ n := by
  have hlog {m : ℕ} (hm : 0 < m) := Real.log_nonneg (by exact_mod_cast hm : 1 ≤ (m : ℝ))
  simp only [value, Nat.cast_pow, Real.log_pow]
  rw [homogeneous F (hlog hi) (hlog hj) (hlog hk) (Nat.cast_nonneg _), Real.exp_nat_mul]

variable {F : Type} [Field F] {i j k : ℕ}

theorem tensor_price {f : Point F} (hf : Monotone f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    (f (tensor F i j k) : ℝ) = Real.exp (score f (Real.log i) (Real.log j) (Real.log k)) := by
  have h (a b : Fin 3) {n : ℕ} (hn : 0 < n) :
      (f (Tensor.wire F a b n) : ℝ) = Real.exp (Real.log n * dist f a b) :=
    (Tensor.price_wire _ (mono_real hf) a b hn).trans (Real.rpow_def_of_pos (by positivity) _)
  rw [tensor, f.map_mul, f.map_mul, NNReal.coe_mul, NNReal.coe_mul, h _ _ hi, h _ _ hj,
    h _ _ hk, score, Real.exp_add, Real.exp_add]

def Covers (i j k : ℕ) (A : Tensor F (Fin 3)) : Prop :=
  ∃ w : Fin i → Fin j → Fin k → F, (∀ a b c, w a b c ≠ 0) ∧ weightedTensor w ≤ A

theorem Covers.mul {i' j' k' I J K : ℕ} {A B : Tensor F (Fin 3)}
    (h : Covers i j k A) (h' : Covers i' j' k' B)
    (hi : I = i * i') (hj : J = j * j') (hk : K = k * k') : Covers I J K (A * B) := by
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨y, hy, hy'⟩ := h'
  obtain ⟨z, hz, hz'⟩ := tensor_full hx hy hi hj hk
  refine ⟨z, hz, hz'.trans ((Tensor.mul_le_mul_left _ _ _ hy').trans ?_)⟩
  rw [mul_comm, mul_comm A]
  exact Tensor.mul_le_mul_left _ _ _ hx'

theorem Covers.pow {A : Tensor F (Fin 3)} (h : Covers i j k A) (n : ℕ) :
    Covers (i ^ n) (j ^ n) (k ^ n) (A ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    refine ⟨fun _ _ _ => 1, fun _ _ _ => one_ne_zero, ?_⟩
    have h₁ := ordinary_le_tensor F (i := 1) (j := 1) (k := 1) (by decide) (by decide) (by decide)
    simpa [tensor, Tensor.wire, Tensor.shared_one] using h₁
  | succ n ih =>
    rw [pow_succ A]
    exact ih.mul h (pow_succ _ _) (pow_succ _ _) (pow_succ _ _)

theorem weighted_maximizer {w : Fin i → Fin j → Fin k → F} (hw : ∀ a b c, w a b c ≠ 0)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    ∃ f : Point F, Monotone f ∧ value F i j k ≤ (f (weightedTensor w) : ℝ) ∧
      (f (tensor F i j k) : ℝ) = value F i j k := by
  have hρ : 0 < value F i j k := Real.exp_pos _
  refine simultaneous hρ hρ ?_ ?_
  · intro f hf
    rw [tensor_price hf hi hj hk, value, Real.exp_le_exp]
    exact score_le_exponent hf (Real.log_nonneg (by exact_mod_cast hi))
      (Real.log_nonneg (by exact_mod_cast hj)) (Real.log_nonneg (by exact_mod_cast hk))
  intro m n r hr
  have h₁ : Covers i j k (weightedTensor w) := ⟨w, hw, le_rfl⟩
  have h₂ : Covers i j k (tensor F i j k) :=
    ⟨_, fun _ _ _ => one_ne_zero, ordinary_le_tensor F hi hj hk⟩
  have hm := h₁.mul (h₂.pow m) (pow_succ' i m) (pow_succ' j m) (pow_succ' k m)
  obtain ⟨v, hv, hv'⟩ := hm.pow n
  have hR : WeightedRankLE v r := (wtensor_le_iff (coefficients v)).mp (hv'.trans hr)
  have hh := hR.full hv (pow_pos (pow_pos hi _) _) (pow_pos (pow_pos hj _) _)
    (pow_pos (pow_pos hk _) _)
  change value F _ _ _ ≤ r at hh
  rwa [value_pow F (pow_pos hi _) (pow_pos hj _) (pow_pos hk _),
    value_pow F hi hj hk, pow_succ'] at hh

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral Filter
open scoped Topology

variable {F : Type} [Field F] {A B : Tensor F (Fin 3)}

def Dominates (A B : Tensor F (Fin 3)) : Prop :=
  ∃ i j k, 0 < i ∧ 0 < j ∧ 0 < k ∧ Covers i j k A ∧ B = tensor F i j k

theorem Dominates.mul {A' B' : Tensor F (Fin 3)} (h : Dominates A B) (h' : Dominates A' B') :
    Dominates (A * A') (B * B') := by
  obtain ⟨i, j, k, hi, hj, hk, h, rfl⟩ := h
  obtain ⟨i', j', k', hi', hj', hk', h', rfl⟩ := h'
  refine ⟨i * i', j * j', k * k', by positivity, by positivity, by positivity, h.mul h' rfl rfl rfl, ?_⟩
  simp only [tensor, Tensor.wire, Tensor.shared_mul]
  exact (mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (mul_mul_mul_comm _ _ _ _))

theorem Dominates.pow (h : Dominates A B) (m : ℕ) : Dominates (A ^ m) (B ^ m) := by
  obtain ⟨i, j, k, hi, hj, hk, h, rfl⟩ := h
  exact ⟨_, _, _, pow_pos hi _, pow_pos hj _, pow_pos hk _, h.pow m, (tensor_power _ _ _ _ _).symm⟩

theorem Dominates.price (h : Dominates A B) {f : Point F} (hf : Monotone f) :
    ∃ g : Point F, Monotone g ∧ (f B : ℝ) ≤ g A := by
  obtain ⟨i, j, k, hi, hj, hk, ⟨w, hw, hw'⟩, rfl⟩ := h
  obtain ⟨g, hg, hg', _⟩ := weighted_maximizer hw hi hj hk
  refine ⟨g, hg, le_trans ?_ (hg'.trans (NNReal.coe_le_coe.mpr (hg hw')))⟩
  rw [tensor_price hf hi hj hk, value, Real.exp_le_exp]
  exact score_le_exponent hf (Real.log_nonneg (by exact_mod_cast hi))
    (Real.log_nonneg (by exact_mod_cast hj)) (Real.log_nonneg (by exact_mod_cast hk))

theorem Dominates.pos {f : Point F} (h : Dominates A B) (hf : Monotone f) :
    0 < (f B : ℝ) := by
  obtain ⟨i, j, k, hi, hj, hk, _, rfl⟩ := h
  rw [tensor_price hf hi hj hk]
  exact Real.exp_pos _

theorem Dominates.one_le {f : Point F} (h : Dominates A B) (hf : Monotone f) :
    1 ≤ (f A : ℝ) := by
  obtain ⟨g, _, hg⟩ := h.price hf
  have hA : A ≠ 0 := by
    intro he
    have hp := (h.pos hf).trans_le hg
    simp [he] at hp
  have he := hf (Tensor.one_le A hA)
  rw [map_one] at he
  exact_mod_cast he

theorem Dominates.line {C D : Tensor F (Fin 3)} (h : Dominates A B) (h' : Dominates C D)
    {t b : ℝ} (ht : 0 ≤ t)
    (hu : ∀ f : Point F, Monotone f → Real.log (f A) + t * Real.log (f C) ≤ b)
    {g : Point F} (hg : Monotone g) :
    Real.log (g B) + t * Real.log (g D) ≤ b := by
  have hp : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop
  apply le_of_tendsto ((hp.mul_const (Real.log (g D))).const_add (Real.log (g B)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  let m := ⌊t * n⌋₊
  obtain ⟨f, hf, hf'⟩ := ((h.pow n).mul (h'.pow m)).price hg
  simp only [g.map_mul, f.map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow] at hf'
  have hgB := h.pos hg
  have hgD := h'.pos hg
  have hfA := h.one_le hf
  have hfC := h'.one_le hf
  have he := Real.log_le_log (by positivity) hf'
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at he
  simp only [Real.log_pow] at he
  have hn' : 0 < (n : ℝ) := by positivity
  have hh : (m : ℝ) ≤ t * n := Nat.floor_le (by positivity)
  have hh' := mul_le_mul_of_nonneg_right hh (Real.log_nonneg hfC)
  have hf' := mul_le_mul_of_nonneg_left (hu f hf) hn'.le
  change Real.log (g B) + (m : ℝ) / n * Real.log (g D) ≤ b
  field_simp
  linarith only [he, hh', hf']

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter Set Spectral
open scoped Topology

@[simp] theorem vary_zero (L : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) (e : Fin 3) :
    vary L a b c e 0 = L a b c := by
  fin_cases e <;> simp [vary]

variable {F : Type} [Field F] {a b c t : ℝ}

private theorem maximizing (F : Type) [Field F] (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ f : Point F, Monotone f ∧ score f a b c = exponent F a b c := by
  obtain ⟨x, y, z, h, he⟩ := (support F).attains ha hb hc
  obtain ⟨f, hf, hf'⟩ := h.score (a := a) (b := b) (c := c)
  exact ⟨f, hf, hf'.symm.trans he⟩

def edge (e : Fin 3) : Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)] e

theorem edge_ne (e : Fin 3) : (edge e).1 ≠ (edge e).2 := by fin_cases e <;> decide

theorem vary_score (f : Point F) (e : Fin 3) (a b c t : ℝ) :
    vary (score f) a b c e t = score f a b c + t * dist f (edge e).1 (edge e).2 := by
  fin_cases e <;> simp [vary, score, edge] <;> ring

theorem vary_max (F : Type) [Field F] (e : Fin 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) :
    ∃ f : Point F, Monotone f ∧ vary (score f) a b c e t = vary (exponent F) a b c e t := by
  fin_cases e
  · exact maximizing F (add_nonneg ha ht) hb hc
  · exact maximizing F ha (add_nonneg hb ht) hc
  · exact maximizing F ha hb (add_nonneg hc ht)

private theorem vary_le {f : Point F} (hf : Monotone f) (e : Fin 3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    vary (score f) a b c e t ≤ vary (exponent F) a b c e t := by
  fin_cases e
  · exact score_le_exponent hf (add_nonneg ha ht) hb hc
  · exact score_le_exponent hf ha (add_nonneg hb ht) hc
  · exact score_le_exponent hf ha hb (add_nonneg hc ht)

theorem partialRight_spec (F : Type) [Field F] (e : Fin 3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let X := vary (exponent F) a b c e
    let d := partialRight (exponent F) a b c e
    HasDerivWithinAt X d (Ici 0) 0 ∧ 0 ≤ d ∧ ∀ t, 0 ≤ t → X 0 + t * d ≤ X t := by
  intro X d
  let Q t := (X t - X 0) / t
  have hnon (t : ℝ) (ht : 0 < t) : 0 ≤ Q t := by
    obtain ⟨f, hf, he⟩ := vary_max F e ha hb hc (le_rfl : (0 : ℝ) ≤ 0)
    have hu := vary_le hf e ha hb hc ht.le
    rw [vary_score, zero_mul, add_zero] at he
    rw [vary_score, he] at hu
    exact div_nonneg (sub_nonneg.mpr ((le_add_of_nonneg_right
      (mul_nonneg ht.le (dist_bounds hf _ _).1)).trans hu)) ht.le
  have hm : MonotoneOn Q (Ioi 0) := by
    intro s hs t ht hst
    obtain ⟨f, hf, he⟩ := vary_max F e ha hb hc hs.le
    have h₀ := vary_le hf e ha hb hc (le_rfl : (0 : ℝ) ≤ 0)
    have h₁ := vary_le hf e ha hb hc ht.le
    rw [vary_score, zero_mul, add_zero] at h₀
    rw [vary_score] at he h₁
    unfold Q X
    rw [div_le_div_iff₀ hs ht, ← he]
    linarith only [mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hst),
      mul_le_mul_of_nonneg_right h₁ hs.le]
  have hbdd : BddBelow (Q '' Ioi 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hnon t ht⟩
  let b := sInf (Q '' Ioi 0)
  have hd : HasDerivWithinAt X b (Ici 0) 0 := by
    apply HasDerivWithinAt.Ici_of_Ioi
    apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr
    have he : secantValue94 X 0 = Q := by ext t; rw [secantValue94, slope_def_field, sub_zero]
    unfold secantValue94 at he
    rw [he]
    exact hm.tendsto_nhdsGT hbdd
  have he : d = b := hd.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [he]
  refine ⟨hd, le_csInf ⟨_, 1, by norm_num, rfl⟩ ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hnon t ht
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht
    · simp
    have he : b ≤ Q t := csInf_le hbdd ⟨t, ht, rfl⟩
    linarith only [(le_div_iff₀ ht).mp he]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral

private theorem ZClosure.ungroup {F : Type} [Field F] {i j k : ℕ}
    {A : Set (Coordinates i j k → F)} {T : Coordinates i j k → F}
    (h : ZClosure A T) : ZClosure ((fun v => v ∘ ungroup) '' A) (T ∘ ungroup) := by
  intro p hp
  rw [← MvPolynomial.eval_rename]
  apply h
  intro t ht
  rw [MvPolynomial.eval_rename]
  exact hp _ ⟨t, ht, rfl⟩

private theorem best_wire {F : Type} [Field F] {i j k : ℕ} {f : Point F}
    (hf : Monotone f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hvol : 1 < i * j * k)
    (h : (f (tensor F i j k) : ℝ) = value F i j k) :
    ∃ a b : Fin 3, a ≠ b ∧ slope F i j k ≤ dist f a b := by
  let d := max (dist f 0 1) (max (dist f 0 2) (dist f 1 2))
  have h₁ : dist f 0 1 ≤ d := le_max_left _ _
  have h₂ : dist f 0 2 ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : dist f 1 2 ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have he : slope F i j k ≤ d := by
    unfold slope
    apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast hvol))).2
    rw [← h, tensor_price hf hi hj hk, Real.log_exp, score, Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity)]
    have hlog {m : ℕ} (hm : 0 < m) := Real.log_nonneg (by exact_mod_cast hm : 1 ≤ (m : ℝ))
    linarith only [mul_le_mul_of_nonneg_left h₁ (hlog hi), mul_le_mul_of_nonneg_left h₂ (hlog hj),
      mul_le_mul_of_nonneg_left h₃ (hlog hk)]
  rcases le_max_iff.mp he with h | h
  · exact ⟨0, 1, by decide, h⟩
  rcases le_max_iff.mp h with h | h
  · exact ⟨0, 2, by decide, h⟩
  · exact ⟨1, 2, by decide, h⟩

theorem slope_nonneg (F : Type*) [Field F] {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hvol : 1 < i * j * k) : 0 ≤ slope F i j k := by
  have hlog {m : ℕ} (hm : 0 < m) := Real.log_nonneg (by exact_mod_cast hm : 1 ≤ (m : ℝ))
  have h := (bounds F (hlog hi) (hlog hj) (hlog hk)).1
  rw [slope, value, Real.log_exp]
  exact div_nonneg ((add_nonneg (hlog hi) (hlog hj)).trans ((le_max_left _ _).trans h))
    (Real.log_pos (by exact_mod_cast hvol)).le

private theorem gain_mono {x d a b : ℝ} (hd : 1 ≤ d) (hx : d ≤ x)
    (ha : 0 ≤ a) (hab : a ≤ b) : x ^ a - d ^ a ≤ x ^ b - d ^ b := by
  have hgap : 0 ≤ b - a := sub_nonneg.mpr hab
  have hd' := zero_lt_one.trans_le hd
  have hx' := hd'.trans_le hx
  have he (y : ℝ) (hy : 0 < y) : y ^ b - y ^ a = y ^ a * (y ^ (b - a) - 1) := by
    rw [mul_sub, ← Real.rpow_add hy, add_sub_cancel, mul_one]
  have h : d ^ b - d ^ a ≤ x ^ b - x ^ a := by
    rw [he d hd', he x hx']
    exact mul_le_mul (Real.rpow_le_rpow hd'.le hx ha)
      (sub_le_sub_right (Real.rpow_le_rpow hd'.le hx hgap) 1)
      (sub_nonneg.mpr (Real.one_le_rpow hd hgap)) (by positivity)
  linarith

theorem closure_grouped {K : Type} [Field K] [Infinite K] {i j k r d g : ℕ}
    {u : Fin i → Fin j → Fin k → K} (hu : ZClosure (rankSet K i j k r) (coefficients u))
    (hmax : largest i j k ≤ d) (hd : 0 < d) (hg' : d < g)
    (f : Point K) (hf : Monotone f) {x y : Fin 3} (hxy : x ≠ y) :
    (f (weightedTensor u) : ℝ) + (r / g : ℕ) *
      (((g : ℝ) - d) ^ dist f x y - (d : ℝ) ^ dist f x y) ≤ r := by
  let gain := (f (Tensor.wire K x y (g - d)) : ℝ) - (f (Tensor.wire K x y d) : ℝ)
  let B := (r : ℝ) - (r / g : ℕ) * gain
  have hp (v) (hv : v ∈ rankSet K i j k r) : (f (wtensor v) : ℝ) ≤ B := by
    exact le_sub_iff_add_le.mpr (grouped_price _ _ (fun s => (legs_card i j k s).trans hmax) hg'
      ((wtensor_le_iff v).mpr hv) f hf x y hxy)
  have hB : 0 ≤ B := by
    have h₀ : (0 : Coordinates i j k → K) ∈ rankSet K i j k r := ⟨0, 0, 0, by simp⟩
    exact (NNReal.coe_nonneg _).trans (hp 0 h₀)
  have hprice : (f (weightedTensor u) : ℝ) ≤ B :=
    hu.ungroup.price f hf hB (by rintro _ ⟨v, hv, rfl⟩; exact hp v hv)
  have he : gain = ((g : ℝ) - d) ^ dist f x y - (d : ℝ) ^ dist f x y := by
    have hw' {n : ℕ} (hn : 0 < n) : (f (Tensor.wire K x y n) : ℝ) = (n : ℝ) ^ dist f x y :=
      Tensor.price_wire _ (mono_real hf) _ _ hn
    unfold gain
    rw [hw' (Nat.sub_pos_of_lt hg'), hw' hd, Nat.cast_sub hg'.le]
  rw [← he]
  exact le_sub_iff_add_le.mp hprice

theorem group_count {ρ : ℝ} {r g : ℕ} (hρ : 0 < ρ) (hr : ρ ≤ r) (hg : 0 < g) :
    ⌊ρ / g⌋₊ ≤ r / g := by
  apply (Nat.le_div_iff_mul_le hg).mpr
  have hg₀ : 0 < (g : ℝ) := by positivity
  exact_mod_cast ((le_div_iff₀ hg₀).mp (Nat.floor_le (div_nonneg hρ.le hg₀.le))).trans hr

variable {F : Type*} [Field F] {i j k r : ℕ} {w : Fin i → Fin j → Fin k → F}

theorem BorderRankLE.grouped (h : BorderRankLE w r) (hw : ∀ a b c, w a b c ≠ 0)
    (hvol : 1 < i * j * k) {g : ℕ} (hg : 2 * largest i j k < g) :
    let d := largest i j k
    let ρ := value F i j k
    let a := slope F i j k
    ρ + (⌊ρ / g⌋₊ : ℝ) * (((g : ℝ) - d) ^ a - (d : ℝ) ^ a) ≤ r := by
  intro d ρ a
  have hi : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at hvol)
  have hj : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hvol)
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hvol)
  have hd : 0 < d := (Nat.mul_pos hi hj).trans_le (le_max_left _ _)
  have hg' : d < g := by omega
  have hr : ρ ≤ r := h.full hw hi hj hk
  have hρ : 0 < ρ := Real.exp_pos _
  have ha : 0 ≤ a := slope_nonneg F hi hj hk hvol
  obtain ⟨K, _, _, alg, u, hs, hu⟩ := h.small
  have hu' (x y z) : u x y z ≠ 0 := fun he => hw x y z ((hs x y z).mp he)
  have hlog {m : ℕ} (hm : 0 < m) := Real.log_nonneg (by exact_mod_cast hm : 1 ≤ (m : ℝ))
  have he : value K i j k = ρ := by
    rw [value, ← exponent_extension K (AlgebraicClosure F) (hlog hi) (hlog hj) (hlog hk),
      exponent_extension F (AlgebraicClosure F) (hlog hi) (hlog hj) (hlog hk)]
    rfl
  have he' : slope K i j k = a := by rw [slope, he]; rfl
  obtain ⟨f, hf, hf', heq⟩ := weighted_maximizer hu' hi hj hk
  obtain ⟨x, y, hxy, hθ⟩ := best_wire hf hi hj hk hvol heq
  rw [he'] at hθ
  rw [he] at hf'
  have hprice := closure_grouped hu le_rfl hd hg' f hf hxy
  have hcount := group_count hρ hr (hd.trans hg')
  have hgd : (d : ℝ) ≤ g - d := by
    have hh : 2 * (d : ℝ) < g := by exact_mod_cast hg
    linarith
  have hgain := gain_mono (by exact_mod_cast hd) hgd ha hθ
  have h₀ := sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _) hgd ha)
  have hh := mul_le_mul (Nat.cast_le.mpr hcount) hgain h₀ (Nat.cast_nonneg _)
  exact (add_le_add hf' hh).trans hprice

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral Set

private theorem ordinary_dominates (F : Type) [Field F] (i j k : ℕ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    Dominates (tensor F i j k) (tensor F i j k) :=
  ⟨i, j, k, hi, hj, hk, ⟨_, fun _ _ _ => one_ne_zero, ordinary_le_tensor F hi hj hk⟩, rfl⟩

private theorem wire_dominates (F : Type) [Field F] (e : Fin 3) :
    let W := Tensor.wire F (edge e).1 (edge e).2 2
    Dominates W W := by
  fin_cases e
  · simpa [edge, tensor, Tensor.wire, Tensor.shared_one] using
      ordinary_dominates F 2 1 1 (by decide) (by decide) (by decide)
  · simpa [edge, tensor, Tensor.wire, Tensor.shared_one] using
      ordinary_dominates F 1 2 1 (by decide) (by decide) (by decide)
  · simpa [edge, tensor, Tensor.wire, Tensor.shared_one] using
      ordinary_dominates F 1 1 2 (by decide) (by decide) (by decide)

private theorem closure_directional {F : Type} [Field F] [Infinite F] {i j k r g : ℕ}
    {w : Fin i → Fin j → Fin k → F} (h : ZClosure (rankSet F i j k r) (coefficients w))
    (hw : ∀ a b c, w a b c ≠ 0) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hg : 2 * largest i j k < g) (e : Fin 3) :
    let d := largest i j k
    let θ := partialRight (exponent F) (Real.log i) (Real.log j) (Real.log k) e
    value F i j k + (r / g : ℕ) * (((g : ℝ) - d) ^ θ - (d : ℝ) ^ θ) ≤ r := by
  intro d θ
  let ρ := value F i j k
  let q : ℝ := (r / g : ℕ)
  let B := ((g : ℝ) - d) ^ θ - (d : ℝ) ^ θ
  let W := Tensor.wire F (edge e).1 (edge e).2 2
  let A := weightedTensor w
  have hA : Dominates A (tensor F i j k) := ⟨i, j, k, hi, hj, hk, ⟨w, hw, le_rfl⟩, rfl⟩
  have hW : Dominates W W := wire_dominates F e
  have hl {m : ℕ} (hm : 0 < m) := Real.log_nonneg (by exact_mod_cast hm : 1 ≤ (m : ℝ))
  obtain ⟨_, hθ, hvar⟩ := partialRight_spec F e (hl hi) (hl hj) (hl hk)
  have hd : 0 < d := (Nat.mul_pos hi hj).trans_le (le_max_left _ _)
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hg' : (d : ℝ) ≤ g - d := by
    have : 2 * (d : ℝ) ≤ g := by exact_mod_cast hg.le
    linarith
  obtain ⟨t, ht, hline⟩ := Speedup.gain_tangent hd' hg' hθ
  have hρ : 0 < ρ := Real.exp_pos _
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let s := q * t / ρ
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hq ht) hρ.le
  have he : ρ * s = q * t := mul_div_cancel₀ _ hρ.ne'
  let b := ((r : ℝ) - ρ - q * B) / ρ + Real.log ρ + s * θ
  have hwlog (f : Point F) : s / Real.log 2 * Real.log (f W) = s * dist f (edge e).1 (edge e).2 := by
    change _ = s * (Real.log (f W) / Real.log 2)
    ring
  have hu (f : Point F) (hf : Monotone f) : Real.log (f A) + s / Real.log 2 * Real.log (f W) ≤ b := by
    let z := dist f (edge e).1 (edge e).2
    have h₁ := closure_grouped h le_rfl hd (show d < g by omega) f hf (edge_ne e)
    have h₂ := mul_le_mul_of_nonneg_left (hline z) hq
    have h₃ := Speedup.log_tangent hρ (zero_lt_one.trans_le (hA.one_le hf))
    change (f A : ℝ) + q * (((g : ℝ) - d) ^ z - (d : ℝ) ^ z) ≤ r at h₁
    change q * (B + t * (z - θ)) ≤ q * (((g : ℝ) - d) ^ z - (d : ℝ) ^ z) at h₂
    rw [hwlog]
    change Real.log (f A) + s * z ≤ b
    apply le_of_mul_le_mul_left _ hρ
    unfold b
    rw [mul_add, mul_add, mul_add, mul_div_cancel₀ _ hρ.ne', ← mul_assoc, ← mul_assoc, he]
    linarith only [h₁, h₂, h₃]
  obtain ⟨f, hf, hscore⟩ := vary_max F e (hl hi) (hl hj) (hl hk) hs
  have hb := hA.line hW (div_nonneg hs htwo.le) hu hf
  rw [tensor_price hf hi hj hk, Real.log_exp, hwlog, ← vary_score, hscore] at hb
  have hh := (hvar _ hs).trans hb
  rw [vary_zero] at hh
  have hval : exponent F (Real.log i) (Real.log j) (Real.log k) = Real.log ρ :=
    (Real.log_exp _).symm
  rw [hval] at hh
  change Real.log ρ + s * θ ≤ ((r : ℝ) - ρ - q * B) / ρ + Real.log ρ + s * θ at hh
  have h₀ : 0 ≤ ((r : ℝ) - ρ - q * B) / ρ := by linarith only [hh]
  change ρ + q * B ≤ r
  linarith only [(le_div_iff₀ hρ).mp h₀]

theorem vary_congr {X Y : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ} (e : Fin 3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → X x y z = Y x y z) :
    EqOn (vary X a b c e) (vary Y a b c e) (Ici 0) := by
  intro t ht
  fin_cases e
  · exact he _ _ _ (add_nonneg ha ht) hb hc
  · exact he _ _ _ ha (add_nonneg hb ht) hc
  · exact he _ _ _ ha hb (add_nonneg hc ht)

theorem BorderRankLE.directional {F : Type*} [Field F] {i j k r g : ℕ}
    {w : Fin i → Fin j → Fin k → F} (h : BorderRankLE w r) (hw : ∀ a b c, w a b c ≠ 0)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hg : 2 * largest i j k < g) (e : Fin 3) :
    let d := largest i j k
    let ρ := value F i j k
    let θ := partialRight (exponent F) (Real.log i) (Real.log j) (Real.log k) e
    HasDerivWithinAt (vary (exponent F) (Real.log i) (Real.log j) (Real.log k) e) θ (Ici 0) 0 ∧
      ρ + (⌊ρ / g⌋₊ : ℝ) * (((g : ℝ) - d) ^ θ - (d : ℝ) ^ θ) ≤ r := by
  intro d ρ θ
  obtain ⟨K, _, _, alg, u, hs, hu⟩ := h.small
  have hw' (a b c) : u a b c ≠ 0 := fun he => hw a b c ((hs a b c).mp he)
  have hl {m : ℕ} (hm : 0 < m) := Real.log_nonneg (by exact_mod_cast hm : 1 ≤ (m : ℝ))
  have he (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      exponent K a b c = exponent F a b c := by
    rw [← exponent_extension K (AlgebraicClosure F) ha hb hc,
      exponent_extension F (AlgebraicClosure F) ha hb hc]
  have hv : value K i j k = ρ := congrArg Real.exp (he _ _ _ (hl hi) (hl hj) (hl hk))
  have heq := vary_congr e (hl hi) (hl hj) (hl hk) he
  have hθ : partialRight (exponent K) (Real.log i) (Real.log j) (Real.log k) e = θ :=
    derivWithin_congr heq (heq (mem_Ici.mpr le_rfl))
  obtain ⟨hd, hpos, _⟩ := partialRight_spec K e (hl hi) (hl hj) (hl hk)
  rw [hθ] at hd hpos
  refine ⟨hd.congr_of_mem heq.symm (mem_Ici.mpr le_rfl), ?_⟩
  have hb := closure_directional hu hw' hi hj hk hg e
  rw [hv, hθ] at hb
  have hgd : (d : ℝ) ≤ g - d := by
    have : 2 * (d : ℝ) ≤ g := by exact_mod_cast hg.le
    linarith
  have hcount := group_count (show 0 < ρ from Real.exp_pos _) (h.full hw hi hj hk) (by omega : 0 < g)
  have hgain := sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _) hgd hpos)
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) hgain) ρ) hb

theorem BorderRankLE.directional_benchmark {F : Type*} [Field F] {i j k r g : ℕ}
    {w : Fin i → Fin j → Fin k → F} (h : BorderRankLE w r) (hw : ∀ a b c, w a b c ≠ 0)
    (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hg : 2 * largest i j k < g) (e : Fin 3) :
    let d := largest i j k
    let ρ := Real.exp (U (Real.log i) (Real.log j) (Real.log k))
    let θ := partialRight U (Real.log i) (Real.log j) (Real.log k) e
    HasDerivWithinAt (vary U (Real.log i) (Real.log j) (Real.log k) e) θ (Ici 0) 0 ∧
      ρ + (⌊ρ / g⌋₊ : ℝ) * (((g : ℝ) - d) ^ θ - (d : ℝ) ^ θ) ≤ r := by
  have hl {m : ℕ} (hm : 0 < m) := Real.log_nonneg (by exact_mod_cast hm : 1 ≤ (m : ℝ))
  have he := vary_congr e (hl hi) (hl hj) (hl hk) (fun _ _ _ => all_shapes hr hs)
  obtain ⟨hd, hb⟩ := h.directional hw hi hj hk hg e
  have hθ : partialRight (exponent F) (Real.log i) (Real.log j) (Real.log k) e =
      partialRight U (Real.log i) (Real.log j) (Real.log k) e :=
    derivWithin_congr he (he (mem_Ici.mpr le_rfl))
  rw [hθ] at hd hb
  rw [value, all_shapes hr hs (hl hi) (hl hj) (hl hk)] at hb
  exact ⟨hd.congr_of_mem he.symm (mem_Ici.mpr le_rfl), hb⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter

variable {F : Type u} [Field F] {i j k r : ℕ} {w : Fin i → Fin j → Fin k → F}

private theorem largest_power (i j k n : ℕ) :
    largest (i ^ n) (j ^ n) (k ^ n) ≤ (largest i j k) ^ n := by
  simp only [largest, ← mul_pow]
  refine max_le ?_ (max_le ?_ ?_) <;> gcongr <;> omega

theorem BorderRankLE.strict (h : BorderRankLE w r) (hw : ∀ a b c, w a b c ≠ 0)
    (hvol : 1 < i * j * k) (hgap : (largest i j k : ℝ) < value F i j k) :
    value F i j k < (r : ℝ) := by
  have hi : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at hvol)
  have hj : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hvol)
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hvol)
  have hd : 0 < (largest i j k : ℝ) := by unfold largest; positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (3 : ℝ) ((one_lt_div hd).mpr hgap)
  have hn₀ : n ≠ 0 := by rintro rfl; norm_num at hn
  rw [div_pow, lt_div_iff₀ (pow_pos hd n), ← value_pow F hi hj hk] at hn
  let d := largest (i ^ n) (j ^ n) (k ^ n)
  let ρ := value F (i ^ n) (j ^ n) (k ^ n)
  let a := slope F (i ^ n) (j ^ n) (k ^ n)
  have hvol' : 1 < i ^ n * j ^ n * k ^ n := by rw [← mul_pow, ← mul_pow]; exact one_lt_pow₀ hvol hn₀
  have hd' : 0 < d := by unfold d largest; positivity
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hd'
  have hρ : 3 * (d : ℝ) < ρ := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by exact_mod_cast largest_power i j k n) (by norm_num)) hn
  have ha : 0 < a := by
    apply div_pos (Real.log_pos (by linarith : 1 < ρ))
    exact Real.log_pos (by exact_mod_cast hvol')
  have hw' : ∀ x y z, WPower w n x y z ≠ 0 := by
    intro x y z
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hw _ _ _)
  have he := BorderRankLE.grouped (h.pow n) hw' hvol' (show 2 * d < 3 * d by omega)
  change ρ + (⌊ρ / (3 * d : ℕ)⌋₊ : ℝ) *
    ((((3 * d : ℕ) : ℝ) - d) ^ a - (d : ℝ) ^ a) ≤ ((r ^ n : ℕ) : ℝ) at he
  push_cast at he
  have hfloor : 0 < ⌊ρ / (3 * (d : ℝ))⌋₊ :=
    (Nat.one_le_floor_iff _).mpr ((one_le_div (by positivity)).mpr hρ.le)
  have hg : (d : ℝ) ^ a < (3 * d - (d : ℝ)) ^ a :=
    Real.rpow_lt_rpow (by positivity) (by linarith) ha
  have hl : ρ < (r : ℝ) ^ n := (lt_add_of_pos_right _ (mul_pos (by positivity) (sub_pos.mpr hg))).trans_le he
  unfold ρ at hl
  rw [value_pow F hi hj hk] at hl
  exact (pow_lt_pow_iff_left₀ (hd.trans hgap).le (Nat.cast_nonneg _) hn₀).mp hl

theorem square_value (F : Type*) [Field F] {s : ℕ} (hs : 0 < s) :
    value F s s s = (s : ℝ) ^ MatrixExponent.omega F :=
  (ordinary_rank F hs hs hs).symm.trans (ordinary_square F hs)

theorem square_slope (F : Type*) [Field F] {s : ℕ} (hs : 2 ≤ s)
    (hω : MatrixExponent.omega F = 9 / 4) : slope F s s s = 3 / 4 := by
  have hs' : 1 < (s : ℝ) := by exact_mod_cast hs
  have hlog := Real.log_pos hs'
  rw [slope, square_value F (by omega), hω, Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  field_simp
  ring

theorem square_border_surplus {K : ℕ → Type u} [∀ n, Field (K n)]
    (hsq : ∀ n, MatrixExponent.omega (K n) = 9 / 4)
    (w : ∀ n, Fin n → Fin n → Fin n → K n) (hw : ∀ n a b c, w n a b c ≠ 0)
    (r : ℕ → ℕ) (hr : ∀ n, BorderRankLE (w n) (r n)) {c : ℝ} (hc : c < Speedup.cStar) :
    ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ (9 / 4 : ℝ) + c * (s : ℝ) ^ (7 / 4 : ℝ) ≤ r s := by
  apply Speedup.square_limit _ hc
  intro s g hs hg
  have hd : largest s s s = s ^ 2 := by simp [largest, pow_two]
  have hvol : 1 < s * s * s := by
    rw [show s * s * s = s ^ 3 by ring]
    exact one_lt_pow₀ (by omega) (by decide)
  have he := BorderRankLE.grouped (hr s) (hw s) hvol (g := g) (by rwa [hd])
  simpa only [hd, Nat.cast_pow, square_value (K s) (by omega : 0 < s),
    square_slope (K s) hs (hsq s), hsq s] using he

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
open OAI.LinearAlgebra.TensorSpectrum.TagWords

theorem degree_bound (F : Type*) [Field F] : DegreeBound F :=
  degrees_of_closed (fun K _ _ => (closed_fulfills K).degrees) F

private theorem average (F : Type*) [Field F] {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    omega F / 3 * (a + b + c) ≤ exponent F a b c := by
  obtain ⟨K, _, ⟨alg⟩⟩ := small_field F
  rw [exponent_extension K F ha hb hc, omega_extension K F]
  have h := Rectangle.support K
  obtain ⟨x, y, z, hp, he⟩ := h.attains zero_le_one zero_le_one zero_le_one
  rw [square] at he
  have h₁ := h.bound ha hb hc hp
  have h₂ := h.bound hb hc ha hp
  have h₃ := h.bound hc ha hb hp
  rw [← cycle K ha hb hc] at h₂
  rw [cycle K hc ha hb] at h₃
  rw [← he]
  unfold load at *
  linarith only [h₁, h₂, h₃]

private theorem scalar {I J K : ℕ} {q r a : ℝ} (hi : 0 < I) (hj : 0 < J) (hk : 0 < K)
    (h : q * Real.exp (a * (Real.log I + Real.log J + Real.log K)) ≤ 432 * (I : ℝ) * J * K * r) :
    q * unitWeight (a - 1) I J K ≤ 432 * r := by
  unfold unitWeight
  rw [sub_mul, one_mul, Real.exp_sub, Real.exp_add, Real.exp_add,
    Real.exp_log (by positivity), Real.exp_log (by positivity), Real.exp_log (by positivity),
    ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [h]

variable {F : Type*} [Field F] {i j k : ℕ} (w : Fin i → Fin j → Fin k → F)
  (e : Fin (support w).card ≃ support w)

private theorem counted (n : ℕ) :
    (∑ b, weight (support w) e (omega F / 3 - 1) b) ^ n ≤
      432 * ((n : ℝ) + 1) ^ (support w).card * rankW (WPower w n) := by
  let S := support w
  let p := omega F / 3
  let a := weight S e (p - 1)
  obtain ⟨t, ht⟩ := exists_fiberMass_ge_average (N := n) a
  obtain ⟨U, hU, he, h⟩ := Sparse.fiber w e n t
  let I := countWeight (rCount S e) t
  let J := countWeight (cCount S e) t
  let K := countWeight (kCount S e) t
  have hi : 0 < I := Finset.prod_pos (fun l _ => pow_pos (rCount_pos S e l) _)
  have hj : 0 < J := Finset.prod_pos (fun l _ => pow_pos (cCount_pos S e l) _)
  have hk : 0 < K := Finset.prod_pos (fun l _ => pow_pos (kCount_pos S e l) _)
  have hb := degree_bound F _ _ _ I J K _ hi hj hk (WPower w n) U hU
    (fun t ht => (h t ht).1.le) (fun t ht => (h t ht).2.1.le) (fun t ht => (h t ht).2.2.le)
    (rankW_spec (WPower w n))
  have hl {m : ℕ} (hm : 0 < m) := Real.log_nonneg (by exact_mod_cast hm : 1 ≤ (m : ℝ))
  have hp := Real.exp_le_exp.mpr (average F (hl hi) (hl hj) (hl hk))
  have hh := scalar hi hj hk ((mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg U.card)).trans hb)
  have hc : countWeight a t = unitWeight (p - 1) I J K :=
    unit_count _ _ _ _ (rCount_pos S e) (cCount_pos S e) (kCount_pos S e) t
  rw [fiberMass, ← he, hc] at ht
  have hg := (div_le_iff₀ (by positivity)).mp (ht.trans hh)
  exact hg.trans_eq (mul_right_comm _ _ _)

theorem mass_bound (n : ℕ) :
    (∑ b, weight (support w) e (omega F / 3 - 1) b) ^ n ≤ rankW (WPower w n) := by
  have hnon : 0 ≤ ∑ b, weight (support w) e (omega F / 3 - 1) b :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  apply TensorSpectrum.le_of_pow_le_polynomial_mul_pow _ _ (432 * ((n : ℝ) + 1) ^ (support w).card)
    (support w).card (by positivity) (by positivity) (by positivity) (by positivity)
  intro m hm
  rw [← pow_mul, Real.rpow_natCast]
  refine (counted w e (n * m)).trans ?_
  have hr : (rankW (WPower w (n * m)) : ℝ) ≤ (rankW (WPower w n) : ℝ) ^ m := by
    exact_mod_cast rankW_mul w n m hm
  rw [mul_assoc 432 (((n : ℝ) + 1) ^ (support w).card), ← mul_pow, Nat.cast_mul]
  gcongr
  linarith

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
open Filter

variable {F : Type*} [Field F] {i j k : ℕ} (w : Fin i → Fin j → Fin k → F)

theorem entropy_lower (hw : (support w).Nonempty) :
    (support w).card * Real.exp ((omega F / 3 - 1) * conditional (support w)) ≤ asymptoticRank w := by
  obtain ⟨t, ht⟩ := hw
  have hw : (support w).Nonempty := ⟨t, ht⟩
  have hi := Nat.zero_lt_of_lt t.1.isLt
  have hj := Nat.zero_lt_of_lt t.2.1.isLt
  have hk := Nat.zero_lt_of_lt t.2.2.isLt
  have hd : 0 < density w := by
    rw [density, ← card_support]
    exact div_pos (by exact_mod_cast hw.card_pos) (by positivity)
  let S := support w
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine (exp_conditional S e hw _).trans ?_
  apply ge_of_tendsto (tendsto_asymptoticRank hi hj hk hd)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : 0 ≤ ∑ b, weight S e (omega F / 3 - 1) b := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  rw [← Real.pow_rpow_inv_natCast h hn.ne']
  exact Real.rpow_le_rpow (pow_nonneg h _) (mass_bound w e n) (by positivity)

theorem support_exponent (hω : omega F = 9 / 4) (hw : (support w).Nonempty) :
    (supportSize w : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (premium (support w) / 4) ≤ asymptoticRank w := by
  let S := support w
  have hm : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hw.card_pos
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := entropy_lower w hw
  rw [hω] at he
  rw [← card_support]
  refine le_trans ?_ he
  change (S.card : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (premium S / 4) ≤
    S.card * Real.exp ((9 / 4 / 3 - 1) * conditional S)
  apply le_of_eq
  rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_add, premium]
  have hlog : Real.log (S.card : ℝ) * (3 / 4) +
      Real.log 2 * ((Real.log S.card - conditional S) / Real.log 2 / 4) =
      Real.log S.card + (9 / 4 / 3 - 1) * conditional S := by field_simp; ring
  rw [hlog, Real.exp_add, Real.exp_log hm]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
open Filter

variable (F : Type*) [Field F] {a b c : ℝ}

private theorem rounded_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ exponent F a b c ≤
      Real.exp (exponent F (Real.log (side n a)) (Real.log (side n b)) (Real.log (side n c))) := by
  have h (x : ℝ) : Real.log n * x ≤ Real.log (side n x) := by
    rw [mul_comm, ← Real.log_rpow (by positivity)]
    exact Real.log_le_log (by positivity) (Nat.le_ceil _)
  have h₀ (x : ℝ) : 0 ≤ Real.log (side n x) := Real.log_nonneg (by exact_mod_cast side_pos hn x)
  have hn' : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  obtain ⟨K, _, ⟨alg⟩⟩ := small_field F
  rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp,
    exponent_extension K F ha hb hc, exponent_extension K F (h₀ a) (h₀ b) (h₀ c),
    ← homogeneous K ha hb hc hn']
  obtain ⟨x, y, z, hp, he⟩ := (Rectangle.support K).attains (mul_nonneg hn' ha)
    (mul_nonneg hn' hb) (mul_nonneg hn' hc)
  obtain ⟨hx, hy, hz⟩ := hp.nonneg
  rw [← he]
  refine le_trans ?_ ((Rectangle.support K).bound (h₀ a) (h₀ b) (h₀ c) hp)
  unfold load
  gcongr <;> apply h

theorem preservation (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (w : ∀ n, Fin (side n a) → Fin (side n b) → Fin (side n c) → F)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ε) ≤ density (w n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (exponent F a b c - ε) ≤ asymptoticRank (w n) ∧
      ∀ r, BorderRankLE (w n) r → (n : ℝ) ^ (exponent F a b c - ε) ≤ r := by
  filter_upwards [eventually_gt_atTop 0, h ε hε] with n hn hd
  have hi := side_pos hn a
  have hj := side_pos hn b
  have hk := side_pos hn c
  have hw : 0 < density (w n) := lt_of_lt_of_le (by positivity) hd
  rw [sub_eq_add_neg, add_comm, Real.rpow_add (by positivity)]
  have hl := mul_le_mul hd (rounded_lower F ha hb hc hn) (by positivity) hw.le
  exact ⟨hl.trans (asymptotic_density hi hj hk hw), fun _ hr => hl.trans (hr.density hi hj hk)⟩

theorem ordinary_bounds (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let w := ordinary F (side n a) (side n b) (side n c)
      density w = 1 ∧ (n : ℝ) ^ exponent F a b c ≤ asymptoticRank w ∧
        asymptoticRank w ≤ rankW w ∧ (rankW w : ℝ) ≤ (n : ℝ) ^ (exponent F a b c + ε) := by
  let t := exponent F a b c + ε / 2
  have ht : 0 ≤ t := by
    have := (le_max_left _ _).trans (bounds F ha hb hc).1
    unfold t; linarith
  obtain ⟨d, r, hd, hr, hr'⟩ := (exponent_lt_iff_rank ha hb hc).mp
    (show exponent F a b c < t by unfold t; linarith)
  have hlim := (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_ge_atTop (r : ℝ)] with n hn hbig
  intro w
  have hi := side_pos hn a
  have hj := side_pos hn b
  have hk := side_pos hn c
  have hw : ∀ x y z, w x y z ≠ 0 := fun _ _ _ => one_ne_zero
  refine ⟨?_, ?_⟩
  · rw [density, full_size hw, Nat.cast_mul, Nat.cast_mul, div_self (by positivity)]
  rw [ordinary_rank F hi hj hk]
  refine ⟨rounded_lower F ha hb hc hn, (rankW_spec w).full hw hi hj hk, ?_⟩
  obtain ⟨p, hlo, hup⟩ := exists_nat_pow_near (by exact_mod_cast hn : 1 ≤ (n : ℝ))
    (by exact_mod_cast hd : 1 < (d : ℝ))
  have hp {x : ℝ} (hx : 0 ≤ x) : side n x ≤ (side d x) ^ (p + 1) :=
    (Nat.ceil_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hup.le) hx)).trans
      (side_pow le_rfl (p + 1))
  have hh : rankW w ≤ r ^ (p + 1) := rankW_le ((hr.pow (p + 1)).cut (hp ha) (hp hb) (hp hc))
  calc
    _ ≤ (r : ℝ) ^ (p + 1) := by exact_mod_cast hh
    _ ≤ ((d : ℝ) ^ t) ^ p * r := by rw [pow_succ]; gcongr
    _ = ((d : ℝ) ^ p) ^ t * r := by rw [Real.rpow_pow_comm (by positivity)]
    _ ≤ (n : ℝ) ^ t * (n : ℝ) ^ (ε / 2) :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) hlo ht) hbig (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity), show t + ε / 2 = exponent F a b c + ε by unfold t; ring]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter

private theorem half_side (s : ℕ) : side (s * s) (1 / 2) = s := by
  rw [side, Nat.cast_mul, ← Real.sqrt_eq_rpow, Real.sqrt_mul_self (by positivity), Nat.ceil_natCast]

private theorem half_width (s : ℕ) (a : ℝ) :
    Threshold.width (s * s) (1 / 2) (1 / 2) a = ⌈a * Real.sqrt s⌉₊ := by
  rw [Threshold.width, Nat.cast_mul, Real.rpow_mul (by positivity),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul_self (by positivity)]

theorem square_threshold {K : ℕ → Type*} [∀ n, Field (K n)] {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ Real.sqrt (Real.exp 1))
    (hrig : ∀ n, Rigidity (K n)) (hsq : ∀ n, MatrixExponent.omega (K n) = 9 / 4)
    (w : ∀ s, Fin s → Fin s → Fin ⌈a * Real.sqrt s⌉₊ → K s)
    (hw : ∀ s i j k, w s i j k ≠ 0) (r : ℕ → ℕ) (hr : ∀ s, BorderRankLE (w s) (r s))
    {L : ℝ} (hL : L < Real.exp (-2) * a ^ 4) :
    ∀ᶠ s : ℕ in atTop, L < ((r s : ℝ) - (s : ℝ) ^ 2) * Real.log ((s : ℝ) ^ 2) / (s : ℝ) ^ 2 := by
  have he (n : ℕ) : ∃ (v : Fin (side n (1 / 2)) → Fin (side n (1 / 2)) →
      Fin (Threshold.width n (1 / 2) (1 / 2) a) → K (Nat.sqrt n)) (p : ℕ),
      (∀ i j k, v i j k ≠ 0) ∧ BorderRankLE v p ∧ (∀ s : ℕ, n = s * s → p = r s) := by
    by_cases hn : ∃ s, n = s * s
    · obtain ⟨s, rfl⟩ := hn
      rw [half_side, half_width, Nat.sqrt_eq]
      refine ⟨w s, r s, hw s, hr s, fun t ht => ?_⟩
      simpa using congrArg (fun n => r (Nat.sqrt n)) ht
    · let v := ordinary (K (Nat.sqrt n)) (side n (1 / 2)) (side n (1 / 2)) (Threshold.width n (1 / 2) (1 / 2) a)
      exact ⟨v, rankW v, fun _ _ _ => one_ne_zero, (rankW_spec v).border, fun s h => (hn ⟨s, h⟩).elim⟩
  choose v p hv hp heq using he
  have hopt := Threshold.square_optimum ha ha'
  have hh := scaled_border_surplus (by norm_num) (by norm_num) (by norm_num) ha
    (fun n => hrig (Nat.sqrt n)) (fun n => hsq (Nat.sqrt n)) v hv p hp (L := L) (by
      rw [show (Real.log a) / ((1 / 2 : ℝ) * (1 / 2)) = 4 * Real.log a by ring, min_self,
        div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), hopt]
      exact hL)
  obtain ⟨n, hn⟩ := eventually_atTop.mp hh
  filter_upwards [eventually_ge_atTop n] with s hs
  simpa only [normalized, half_side, heq _ s rfl, pow_two] using hn (s * s) (hs.trans (Nat.le_mul_self s))

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end
