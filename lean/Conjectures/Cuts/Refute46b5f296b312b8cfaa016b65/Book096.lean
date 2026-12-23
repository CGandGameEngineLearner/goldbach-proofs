import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book070
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book075
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book091
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book093
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book094
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Algebraic.Cardinality
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section
section

namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Real Filter

private theorem natpower (x : ℝ) (hx : 0 < x) (k : ℕ) :
    x ^ k = exp (log x * k) := by rw [← rpow_natCast, rpow_def_of_pos hx]

theorem private_at_rate {F : Type} [Field F] (h : SparseApprox F)
    {x ε : ℝ} (he : 0 < ε)
    (hrank : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, ∃ s j r : ℕ, n ≤ s ∧
      (s : ℝ) ^ (x + ε) ≤ j ∧ (r : ℝ) ≤ (s : ℝ) ^ (2 + δ) ∧ Rectangle.RankLE F s s j r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∃ s j r p : ℕ, m ≤ s ∧ 0 < r ∧ 0 < p ∧
      (s : ℝ) ^ (x + δ) * p ≤ j ∧ (r : ℝ) ≤ (s : ℝ) ^ (2 - δ) ∧ j ≤ s ^ 3 ∧
        Decodes F s j r p := by
  obtain ⟨n, hn⟩ := exists_nat_gt (12 / ε)
  obtain ⟨c, C, hc, hc', hC, happrox⟩ := h n
  let k := (n : ℝ) + 1
  have hk : 1 ≤ k := by unfold k; simp
  have hek : 12 ≤ k * ε := by unfold k; rw [div_lt_iff₀ he] at hn; linarith
  let δ := min (ε / 2) (c / (4 * k))
  have hd : 0 < δ := lt_min (half_pos he) (by positivity)
  have hd' : δ ≤ ε / 2 := min_le_left _ _
  have hdc : δ * (4 * k) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hd₁ : δ ≤ 1 / 4 := by nlinarith
  have hcost : δ + (k - c) * (2 + 2 * δ) ≤ k * (2 - δ) := by nlinarith
  have hshort : k * (x + δ) + 2 * (2 + 2 * δ) ≤ k * (x + ε) := by nlinarith
  have hlog₂ : 0 < log 2 := by positivity
  obtain ⟨S, hS⟩ := eventually_atTop.mp ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    |>.eventually_ge_atTop ((max (log C) (log 2)) / δ))
  refine ⟨δ, hd, fun m => ?_⟩
  obtain ⟨s, j, r, hs, hj, hr, hdec⟩ := hrank δ hd (max 2 (max S m))
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs₀ : 0 < (s : ℝ) := zero_lt_one.trans_le hs'
  let L := log s
  have hL : 0 ≤ L := log_nonneg hs'
  have hbig : max (log C) (log 2) ≤ L * δ := (div_le_iff₀ hd).mp (hS s (by omega))
  let b := ⌈L * (2 + δ) / log 2⌉₊
  have hb₁ : L * (2 + δ) ≤ b * log 2 := (div_le_iff₀ hlog₂).mp (Nat.le_ceil _)
  have hb₂ : (b : ℝ) * log 2 ≤ L * (2 + 2 * δ) := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ L * (2 + δ) / log 2 by positivity)
    have ht' := mul_lt_mul_of_pos_right ht hlog₂
    rw [add_mul, div_mul_cancel₀ _ hlog₂.ne', one_mul] at ht'
    exact ht'.le.trans (by linarith [le_max_right (log C) (log 2)])
  have hcap : (s : ℝ) ^ (2 + δ) ≤ (2 : ℝ) ^ b := by
    rw [rpow_def_of_pos hs₀, natpower _ (by norm_num), exp_le_exp, mul_comm (log 2)]
    exact hb₁
  have hsq : (s : ℝ) * s ≤ (s : ℝ) ^ (2 + δ) := by
    rw [← pow_two, ← rpow_two]
    exact rpow_le_rpow_of_exponent_le hs' (by linarith)
  obtain ⟨t, ht, hbound, hdecode⟩ := happrox s j r b (by exact_mod_cast hr.trans hcap)
    (by exact_mod_cast hsq.trans hcap) hdec
  refine ⟨s ^ (n + 1), j ^ (n + 1), t, 2 ^ (2 * b), (show m ≤ s by omega).trans (Nat.le_self_pow (by omega) _),
    ht, by positivity, ?_, ?_, ?_, hdecode⟩
  · push_cast
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hj (n + 1))
    rw [← rpow_natCast_mul hs₀.le, ← rpow_mul_natCast hs₀.le, rpow_def_of_pos hs₀,
      rpow_def_of_pos hs₀, natpower _ (by norm_num), ← exp_add, exp_le_exp]
    push_cast
    unfold L at hb₂ hL
    unfold k at hshort
    linarith only [hb₂, mul_le_mul_of_nonneg_left hshort hL]
  · have hC' : C ≤ exp (L * δ) := le_exp_of_log_le ((le_max_left _ _).trans hbig)
    refine hbound.trans ((mul_le_mul_of_nonneg_right hC' (by positivity)).trans ?_)
    rw [Nat.cast_pow, ← rpow_natCast_mul hs₀.le, rpow_def_of_pos hs₀,
      rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← exp_add, exp_le_exp]
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left hcost hL
    have h₂ := mul_le_mul_of_nonneg_left hb₂ (by linarith : 0 ≤ k - c)
    unfold k L at h₁ h₂
    unfold L
    linarith only [h₁, h₂]
  · have hpos : 0 < s := by omega
    have harea := hdec.cycle.area hpos
    have hj' : j ≤ r := le_trans (by simpa using Nat.mul_le_mul_right j hpos) harea
    have hpow : (r : ℝ) ≤ (s : ℝ) ^ (3 : ℕ) := by
      rw [← rpow_natCast]
      exact hr.trans (rpow_le_rpow_of_exponent_le hs' (by norm_num; linarith))
    rw [← pow_mul, mul_comm (n + 1), pow_mul]
    exact Nat.pow_le_pow_left (hj'.trans (by exact_mod_cast hpow)) _

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Finset
open scoped Classical

variable {F X Y I : Type} [Field F] [Fintype I] {s j p : ℕ}

private theorem pad_sum (L : I → X → F) (R : I → Y → F) (h : Fintype.card I ≤ p) :
    ∃ (U : Fin p → X → F) (V : Fin p → Y → F), ∀ x y,
      ∑ i, L i x * R i y = ∑ t, U t x * V t y := by
  let e : Fin p ≃ I ⊕ Fin (p - Fintype.card I) := Fintype.equivOfCardEq (by simp; omega)
  let u := Sum.elim L (fun _ : Fin (p - Fintype.card I) => 0)
  let v := Sum.elim R (fun _ : Fin (p - Fintype.card I) => 0)
  refine ⟨u ∘ e, v ∘ e, fun x y => ?_⟩
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun i => u i x * v i y), Fintype.sum_sum_type]
  simp [u, v]

private theorem decode {R : ℝ} (M D : Matrix I I F) (hl : Low (M - D) R)
    (hs : ∀ x, #{y | D x y ≠ 0} ≤ p)
    (row : Out s → I) (u v : I → Leg s j → F)
    (he : ∀ e x y, entry F e x y = ∑ t, M (row e) t * (u t x * v t y)) :
    ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ R + 1 ∧ Decodes F s j t p := by
  let T (e : Out s) : Finset I := {t | D (row e) t ≠ 0}
  have hshort (e : Out s) :
      ∃ a b : Fin p → Leg s j → F, ∀ x y, ∑ t, D (row e) t * (u t x * v t y) =
        ∑ l, a l x * b l y := by
    obtain ⟨a, b, h⟩ := pad_sum (fun (t : T e) x => D (row e) t * u t x) (fun (t : T e) => v t)
      (show Fintype.card ↥(T e) ≤ p by rw [Fintype.card_coe]; exact hs _)
    refine ⟨a, b, fun x y => ?_⟩
    rw [← h x y]
    simp_rw [mul_assoc]
    rw [sum_coe_sort (T e) (fun t => D (row e) t * (u t x * v t y))]
    symm
    apply sum_subset (subset_univ _)
    intro k _ hk
    have hz : D (row e) k = 0 := by simpa [T] using hk
    simp [hz]
  choose a b hab using hshort
  obtain ⟨J, _, hJ, L, U, hLU⟩ := hl
  let E (t : J) (x : Leg s j × Leg s j) := ∑ l, U t l * (u l x.1 * v l x.2)
  obtain ⟨c, d, hcd⟩ := pad_sum (fun t e => L (row e) t) E (Nat.le_succ _)
  refine ⟨Fintype.card J + 1, by omega, by simpa using add_le_add_left hJ 1, a, b,
    fun e t => c t e, fun t x y => d t (x, y), fun e x y => ?_⟩
  have eqn (t : I) : M (row e) t = D (row e) t + ∑ k, L (row e) k * U k t := by
    have h := congrArg (fun P : Matrix I I F => P (row e) t) hLU
    exact sub_eq_iff_eq_add'.mp h
  rw [he, short, ← hab, ← hcd e (x, y)]
  simp only [eqn, add_mul, sum_add_distrib, sum_mul, E, mul_sum, mul_assoc]
  rw [sum_comm]

theorem sparseApprox (F : Type) [Field F] : SparseApprox F := by
  intro n
  obtain ⟨c, C, hc, hc', hC, h⟩ := sparse_power (F := F) n
  refine ⟨c, C + 1, hc, hc', by linarith, fun s j r m hr hs hk => ?_⟩
  obtain ⟨M, row, u, v, he⟩ := padded_power n hr hs hk
  obtain ⟨D, hl, hD⟩ := h m M
  obtain ⟨t, ht, hbound, hdec⟩ := decode _ D hl hD row u v he
  refine ⟨t, ht, hbound.trans ?_, hdec⟩
  rw [add_mul, one_mul]
  exact add_le_add_right (Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (by positivity))) _

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

private theorem threshold_rank (F : Type) [Field F] {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ s j r : ℕ, n ≤ s ∧ (s : ℝ) ^ (1 / 2 : ℝ) ≤ j ∧
      (r : ℝ) ≤ (s : ℝ) ^ (2 + δ) ∧ Rectangle.RankLE F s s j r := by
  have h := Rectangle.upper_of_diagonal (Rectangle.support F) (Rectangle.diagonal F)
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  norm_num [Rectangle.U, Rectangle.benchmark] at h
  obtain ⟨m, r, hm, hr, hs⟩ :=
    (Rectangle.exponent_lt_iff_rank zero_le_one zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      (h.trans_lt (lt_add_of_pos_right 2 hδ))
  rw [Rectangle.side_one] at hr
  refine ⟨m ^ n, (Rectangle.side m (1 / 2)) ^ n, r ^ n, (Nat.lt_pow_self (by omega : 1 < m)).le,
    Nat.ceil_le.mp (Rectangle.side_pow (le_rfl : Rectangle.side m (1 / 2) ≤ _) n), ?_, hr.pow n⟩
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    mul_comm (n : ℝ), Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by positivity) hs.le _

theorem weak_private (F : Type) [Field F] (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ s j r p : ℕ, n ≤ s ∧ 0 < r ∧ 0 < p ∧
      (s : ℝ) ^ (1 / 2 - ε) * p ≤ j ∧ (r : ℝ) ≤ (s : ℝ) ^ (2 - δ) ∧ j ≤ s ^ 3 ∧ Decodes F s j r p := by
  obtain ⟨δ, hd, h⟩ := private_at_rate (x := 1 / 2 - ε) (sparseApprox F) hε
    (fun δ hδ n => by rw [sub_add_cancel]; exact threshold_rank F hδ n)
  refine ⟨δ, hd, fun n => ?_⟩
  obtain ⟨s, j, r, p, hs, hr, hp, he, hb, hj, hdec⟩ := h (max 1 n)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (le_max_left 1 n).trans hs
  refine ⟨s, j, r, p, (le_max_right _ _).trans hs, hr, hp, ?_, hb, hj, hdec⟩
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hs' (le_add_of_nonneg_right hd.le))
    (Nat.cast_nonneg _)).trans he

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Spectral

variable {F E X : Type} [Field F] [Field E] [PseudoMetricSpace X]

def indices (i : Fin 4) : Fin 3 → Fin 4 := ![i, 0, 1]

theorem label_eq (A : Atlas F X) (x : Fin 4 → X) (i : Fin 4) :
    A.price x (label F i 2) = A.price (x ∘ indices i) 2 := by
  rw [A.place]
  have h : Tensor.place (indices i) (2 : Tensor F (Fin 3)) = label F i 2 := by
    rw [← (show Tensor.shared F (Finset.univ : Finset (Fin 3)) 2 = 2 from Tensor.shared_all F 2),
      Tensor.place_shared, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    simp [indices, label]
  simp only [Function.comp_apply, h]

private theorem lower (A : Atlas F X) (x : Fin 3 → X) {a h : ℝ} (hh : 0 < h) (ha : h ≤ a)
    (h₁ : dist (x 0) (x 1) = a) (h₂ : dist (x 0) (x 2) = a) (h₃ : dist (x 1) (x 2) = h) :
    a + h / 4 ≤ A.price x 2 := by
  let d := A.price x 2
  obtain ⟨D, hD⟩ := A.valid x
  let u := a - h / 2
  let v := h / 2
  have hu : 0 < u := by unfold u; linarith
  have hv : 0 < v := by unfold v; linarith
  obtain ⟨hd, hp⟩ := Rectangle.prices_of_ordinary (x := u) (y := v) (z := v) hD
    (by rw [A.wire, h₁]; unfold u v; ring) (by rw [A.wire, h₂]; unfold u v; ring)
    (by rw [A.wire, h₃]; unfold v; ring) (by positivity)
  have hb := Rectangle.diagonal F _ _ _ hp
  change 0 < d at hd
  change Rectangle.dStar (u / d) (v / d) (v / d) ≤ 1 at hb
  have he : Rectangle.dStar (u / d) (v / d) (v / d) = (u + 2 * v - u * v / (2 * u + v)) / d := by
    unfold Rectangle.dStar
    field_simp
    ring
  rw [he, div_le_one hd] at hb
  have hc : u * v / (2 * u + v) ≤ v / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg v]
  have hh : a + h / 4 = u + 2 * v - v / 2 := by unfold u v; ring
  rw [hh]
  exact (sub_le_sub_left hc _).trans hb

namespace K0.Leaves

variable (M : Leaves F E X) (B : Branches E)

def tripodMarks (a b : ℚ) : Fin 3 → X :=
  fun i => M.pt (B.pos (indices 2 i)) (if i = 0 then a else b)

theorem three_rays (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l h : ℚ, l ∈ Set.Ioc 0 (1 / 2) → h ∈ Set.Ioc 0 (2 * l) →
      7 * (h : ℝ) < 2 * l * δ → B.X M.tree l ≤ 3 / 2 + ε →
      M.A.price (M.tripodMarks B (2 * l - h / 2) (h / 2)) 2 ≤ 2 * (l : ℝ) + (1 / 4 + 3 * ε) * h := by
  obtain ⟨δ, hδ, hpriv⟩ := weak_private F ε hε
  refine ⟨δ, hδ, fun l h hl hh hgap hx => ?_⟩
  obtain ⟨z, h₀, h₁, h₂, hu⟩ := B.collision_point M.tree hl hh
  let a := 2 * l - h / 2
  let b := h / 2
  have ha : 0 ≤ a := by unfold a; linarith [hl.1, hh.2]
  have hb : 0 ≤ b := by unfold b; linarith [hh.1]
  have ha' : a ≤ 1 := by unfold a; linarith [hl.2, hh.1]
  have hb' : b ≤ 1 := by unfold b; linarith [hl.2, hh.2]
  let x : Fin 4 → X := ![M.pt (B.pos 0) b, M.pt (B.pos 1) b, M.pt (B.pos 2) a, M.pt z a]
  have he : (fun i => M.pt (B.pts z i) (Branches.depth 2 l (2 * l - h) i)) = x := by
    funext i
    fin_cases i <;> simp [Branches.pts, Branches.depth, x, a, b] <;> congr 1 <;> ring
  change M.A.price _ 2 ≤ _ at hu
  rw [he] at hu
  have cross (t w : K0 E) (hw : val E (t - w) = 0) : dist (M.pt t b) (M.pt w a) = 2 * (l : ℝ) := by
    rw [M.metric t w hb' ha', gap_branch hb ha hw]
    simp [a, b]
  have h₀₂ : dist (x 0) (x 2) = 2 * (l : ℝ) := cross _ _ (B.separate 0 2 (by decide))
  have h₁₂ : dist (x 1) (x 2) = 2 * (l : ℝ) := cross _ _ (B.separate 1 2 (by decide))
  have h₀₃ : dist (x 0) (x 3) = 2 * (l : ℝ) := cross _ _ h₀
  have h₁₃ : dist (x 1) (x 3) = 2 * (l : ℝ) := cross _ _ h₁
  have h₀₁ : dist (x 0) (x 1) = (h : ℝ) := by
    change dist (M.pt _ b) (M.pt _ b) = _
    rw [M.metric _ _ hb' hb', gap_branch hb hb (B.separate 0 1 (by decide))]
    congr 1
    unfold b; ring
  have h₂₃ : dist (x 2) (x 3) = (h : ℝ) := by
    change dist (M.pt _ a) (M.pt _ a) = _
    have hc : 2 * l - h ≤ a := by unfold a; linarith [hh.1]
    rw [M.metric _ _ ha' ha', gap_branch hc hc h₂]
    congr 1
    unfold a; ring
  have hp : (0 : ℝ) < h := Rat.cast_pos.mpr hh.1
  have hle : (h : ℝ) ≤ 2 * l := by exact_mod_cast hh.2
  have lo (i : Fin 4) (h₀ : dist (x 0) (x i) = 2 * (l : ℝ))
      (h₁ : dist (x 1) (x i) = 2 * (l : ℝ)) :
      2 * (l : ℝ) + h / 4 ≤ M.A.price x (label F i 2) := by
    rw [label_eq]
    exact lower _ _ hp hle ((dist_comm _ _).trans h₀) ((dist_comm _ _).trans h₁) h₀₁
  have ha₂ := lo 2 h₀₂ h₁₂
  have ha₃ := lo 3 h₀₃ h₁₃
  obtain ⟨D, hD⟩ := M.A.valid x
  have hr := one_rate hpriv hD ((M.A.wire x _ _).trans h₀₂) ((M.A.wire x _ _).trans h₀₁)
    ((M.A.wire x _ _).trans h₂₃) (hp.le.trans hle) hp.le hgap (by linarith only [ha₂, ha₃, hp])
  rw [label_eq M.A x 2, show x ∘ indices 2 = M.tripodMarks B a b by
    funext i; fin_cases i <;> rfl] at hr
  change M.A.price (M.tripodMarks B a b) 2 ≤ _
  linarith only [hu, hr, ha₃, mul_le_mul_of_nonneg_left hx hp.le]

end K0.Leaves
end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Leaves

open Filter
open scoped Topology

variable {F E X : Type} [Field F] [Field E] [PseudoMetricSpace X]
variable (M : Leaves F E X) (B : Branches E)

def zoom (n : ℕ) : ℚ := n + 1

theorem zoom_pos (n : ℕ) : 0 < zoom n := by unfold zoom; positivity

theorem zoom_pos' (n : ℕ) : (0 : ℝ) < zoom n := Rat.cast_pos.mpr (zoom_pos n)

private def approx (r : ℝ) (n : ℕ) : ℚ := ⌊(zoom n : ℝ) * r⌋₊ / zoom n

private theorem approx_nat (i n : ℕ) : approx (i : ℝ) n = i := by
  unfold approx
  rw [show (zoom n : ℝ) * i = ((n + 1) * i : ℕ) by simp [zoom], Nat.floor_natCast]
  push_cast
  exact mul_div_cancel_left₀ _ (zoom_pos n).ne'

private theorem approx_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => (approx r n : ℝ)) atTop (𝓝 r) := by
  have hl : Tendsto (fun n => r - 1 / (zoom n : ℝ)) atTop (𝓝 r) := by
    simpa [zoom] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · have h := Nat.lt_floor_add_one ((zoom n : ℝ) * r)
    simp only [approx, Rat.cast_div, Rat.cast_natCast]
    rw [le_div_iff₀ (zoom_pos' n), sub_mul, div_mul_cancel₀ _ (zoom_pos' n).ne']
    linarith
  · simp only [approx, Rat.cast_div, Rat.cast_natCast]
    rw [div_le_iff₀ (zoom_pos' n), mul_comm r]
    exact Nat.floor_le (mul_nonneg (zoom_pos' n).le hr)

private theorem approx_fits (x : Rectangle.Twig) :
    ∀ᶠ n in atTop, approx x.radius n / zoom n ∈ Set.Icc 0 1 := by
  have h : Tendsto (fun n => (zoom n : ℝ)) atTop atTop := by
    simpa [zoom] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  filter_upwards [h.eventually_ge_atTop (x.radius + 1),
    (approx_limit x.radius_nonneg).eventually_le_const (lt_add_one _)] with n hn hh
  have hf := zoom_pos n
  exact ⟨by unfold approx; positivity, (div_le_one hf).mpr (Rat.cast_le.mp (hh.trans hn))⟩

def toRay (n : ℕ) (x : Rectangle.Twig) :=
  M.pt (B.pos (indices 2 x.arm)) (approx x.radius n / zoom n)

private theorem ray_limit (a b : Rectangle.Twig) :
    Tendsto (fun n => (zoom n : ℝ) * dist (M.toRay B n a) (M.toRay B n b)) atTop (𝓝 (dist a b)) := by
  have ha := approx_limit a.radius_nonneg
  have hb := approx_limit b.radius_nonneg
  rw [Rectangle.Twig.dist_eq]
  by_cases h : a.arm = b.arm
  · rw [ite_eq_left h]
    refine (ha.sub hb).abs.congr' ?_
    filter_upwards [approx_fits a, approx_fits b] with n hn hm
    unfold toRay
    rw [h, M.metric _ _ hn.2 hm.2]
    have eq (z : K0 E) (t s : ℚ) (ht : t ≤ 1) (hs : s ≤ 1) : diskGap z z t s = |t - s| := by
      rcases le_total t s with h|h
      · rw [gap_same _ h ht, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      · rw [gap_symm, gap_same _ h hs, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [eq _ _ _ hn.2 hm.2, ← sub_div, abs_div, abs_of_pos (zoom_pos n)]
    push_cast
    rw [mul_div_cancel₀ _ (zoom_pos' n).ne']
  · rw [ite_eq_right h]
    refine (ha.add hb).congr' ?_
    filter_upwards [approx_fits a, approx_fits b] with n hn hm
    have hi : Function.Injective (indices 2) := by decide
    unfold toRay
    rw [M.metric _ _ hn.2 hm.2, gap_branch hn.1 hm.1 (B.separate _ _ (hi.ne h)),
      mul_zero, sub_zero, ← add_div]
    push_cast
    rw [mul_div_cancel₀ _ (zoom_pos' n).ne']

theorem ray_integer (i n : ℕ) :
    M.toRay B n ∘ Rectangle.Twig.mark ![(i : ℝ), 1, 1] =
      M.tripodMarks B (i / zoom n) (1 / zoom n) := by
  have he : approx 1 n = 1 := by simpa using approx_nat 1 n
  funext j
  fin_cases j <;> simp [toRay, tripodMarks, Rectangle.Twig.mark, Rectangle.Twig.radius,
    approx_nat, he]

theorem ray_atlas : ∃ A : Atlas F Rectangle.Twig, Rectangle.Twig.Homogeneous A ∧
    ∀ (i : ℕ) (v : ℝ),
      (∀ᶠ n in atTop, (zoom n : ℝ) * M.A.price (M.tripodMarks B (i / zoom n) (1 / zoom n)) 2 ≤ v) →
      Rectangle.Twig.label A ![(i : ℝ), 1, 1] ≤ v := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨A, hA⟩ := Atlas.scaled_limit l (fun _ => X) (fun _ => M.A) (M.toRay B)
    (fun n => zoom n) (fun n => (zoom_pos' n).le) (fun a b => (M.ray_limit B a b).mono_left hl)
  obtain ⟨Q, hQ, hQA⟩ := Rectangle.Twig.tangent A
  refine ⟨Q, hQ, fun i v h => (hQA _ _).trans (le_of_tendsto (hA _ _) ?_)⟩
  filter_upwards [h.filter_mono hl] with n hn
  rw [← M.ray_integer B] at hn
  exact hn

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Leaves
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Leaves

open Filter
open scoped Topology
variable {F E X : Type} [Field F] [Field E] [PseudoMetricSpace X]
variable (M : Leaves F E X) (B : Branches E)

private theorem estimate (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (zoom n : ℝ) * M.A.price (M.tripodMarks B (i / zoom n) (1 / zoom n)) 2 ≤ i + 3 / 2 + 6 * ε := by
  obtain ⟨δ, hδ, ht⟩ := M.three_rays B ε hε
  obtain ⟨L, hL, hg⟩ := B.small_X M.tree hε
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (14 / δ)] with i hi hi'
  have hi'' : (14 : ℝ) < (i + 1) * δ := by
    rw [div_lt_iff₀ hδ] at hi'
    linarith only [hi', hδ]
  let scale := ((i : ℚ) + 1) / (2 * L)
  obtain ⟨k, hk⟩ := exists_nat_ge scale
  filter_upwards [eventually_ge_atTop k] with n hn
  let l := ((i : ℚ) + 1) / (2 * zoom n)
  let h := 2 / zoom n
  have hz := zoom_pos n
  have hz' := zoom_pos' n
  have he : l ≤ L := by
    have hkn : (k : ℚ) ≤ zoom n := by unfold zoom; exact_mod_cast (show k ≤ n + 1 by omega)
    have hs : (i : ℚ) + 1 ≤ zoom n * (2 * L) :=
      (div_le_iff₀ (mul_pos (by norm_num) hL.1)).mp (hk.trans hkn)
    unfold l
    rw [div_le_iff₀ (by positivity)]
    linarith only [hs]
  have hl : l ∈ Set.Ioc 0 (1 / 2) := ⟨by unfold l; positivity, he.trans hL.2⟩
  have hh : h ∈ Set.Ioc 0 (2 * l) := by
    have hq : (1 : ℚ) ≤ i := by exact_mod_cast hi
    refine ⟨by unfold h; positivity, ?_⟩
    unfold l h
    field_simp
    linarith
  have hm : B.X M.tree l ≤ 3 / 2 + ε :=
    (B.monotone_X M.tree ⟨hl.1, by linarith [hl.2]⟩ ⟨hL.1, by linarith [hL.2]⟩ he).trans hg
  have hgap : 7 * (h : ℝ) < 2 * l * δ := by
    unfold h l
    push_cast
    field_simp
    linarith only [hi'']
  have hc := ht l h hl hh hgap hm
  rw [show 2 * l - h / 2 = (i : ℚ) / zoom n by unfold h l; ring,
    show h / 2 = 1 / zoom n by unfold h; ring] at hc
  refine (mul_le_mul_of_nonneg_left hc hz'.le).trans_eq ?_
  unfold h l
  push_cast
  field_simp
  ring

private theorem zero_of_integer {D : Rectangle.Minimum.Vec → ℝ} (h : Rectangle.StarTripod F D)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, D ![(n : ℝ), 1, 1] ≤ n + 3 / 2 + ε) :
    Rectangle.Face.limit D 1 1 = 0 := by
  have ht := Rectangle.Face.tends h zero_lt_one zero_lt_one
  have hp : 0 ≤ Rectangle.Face.limit D 1 1 := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h.toTripod.regular.nonneg _ (Rectangle.Face.positive hr zero_lt_one zero_lt_one)
  apply le_antisymm _ hp
  have hr : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    · filter_upwards [eventually_gt_atTop 0] with n hn
      change 0 < (n : ℝ)⁻¹
      positivity
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto (ht.comp hr) ?_
  filter_upwards [hu ε hε] with n hn
  change Rectangle.defect D ![(n : ℝ)⁻¹, 1, 1] ≤ _
  have he : (![(n : ℝ)⁻¹, 1, 1] : Rectangle.Minimum.Vec)⁻¹ = ![(n : ℝ), 1, 1] := by
    ext i
    fin_cases i <;> simp
  rw [Rectangle.defect, he]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inv_one, inv_inv, zero_add]
  have h₀ : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have h₁ : ((n : ℝ)⁻¹ + 1 + 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  linarith only [hn, h₁]

theorem tripod [Infinite E] (M : Leaves F E X) :
    ∃ A : Atlas F Rectangle.Twig, Rectangle.Twig.Homogeneous A ∧
      Rectangle.Face.limit (Rectangle.Twig.label A) 1 1 = 0 := by
  let B := Classical.arbitrary (Branches E)
  obtain ⟨A, hA, h⟩ := M.ray_atlas B
  refine ⟨A, hA, zero_of_integer hA.star (fun ε hε => ?_)⟩
  filter_upwards [M.estimate B (ε / 6) (by positivity)] with n hn
  exact (h n _ hn).trans_eq (by ring)

theorem contact [Infinite F] [Infinite E] (M : Leaves F E X) :
    omega F = 9 / 4 ∧ Rectangle.Rigidity F := by
  obtain ⟨A, h, hz⟩ := M.tripod
  exact ⟨h.star.square_of_limit h.uniform hz, h.star.rigidity_of_limit h.uniform hz⟩

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Leaves
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral

variable {E K S : Type} [Field E] [Field K] [Algebra E K] [Infinite E]
  [Fintype S] [Nonempty S] {O : Subring K} (v : AddValuation K (WithTop ℚ))

theorem ITensor.scalar_pow (x : K) (n : ℕ) :
    ITensor.scalar O S (x ^ n) = ITensor.scalar O S x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ITensor.scalar_one]
  | succ n ih => rw [pow_succ, ITensor.scalar_mul, ih, pow_succ]

private theorem scalar_values (g : ITensor O S →+* ℝ) (hg : Monotone g) (b : ℝ)
    (h : ∀ (c : K) (m : ℤ), (↑(m : ℚ) : WithTop ℚ) ≤ v c →
      g (ITensor.scalar _ _ c) ≤ Real.exp (-(m : ℝ) * b)) (c : K) (q : ℚ) (hq : v c = ↑q) :
    g (ITensor.scalar _ _ c) = Real.exp (-(q : ℝ) * b) := by
  have integer (x : K) (m : ℤ) (hm : v x = ↑(m : ℚ)) :
      g (ITensor.scalar _ _ x) = Real.exp (-(m : ℝ) * b) := by
    have hx : x ≠ 0 := by rintro rfl; simp at hm
    have hi : v x⁻¹ = ↑((-m : ℤ) : ℚ) := by rw [v.map_inv, hm, Int.cast_neg]; rfl
    apply le_antisymm (h _ _ hm.ge)
    have he := h _ _ hi.ge
    have e : g (ITensor.scalar O S x) * g (ITensor.scalar O S x⁻¹) = 1 := by
      rw [← g.map_mul, ← ITensor.scalar_mul, mul_inv_cancel₀ hx, ITensor.scalar_one, map_one]
    have H := mul_le_mul_of_nonneg_left he (ITensor.positive_scalar g hg x hx).le
    rw [e, Int.cast_neg, neg_neg] at H
    rw [neg_mul, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    exact H
  have hn : v (c ^ q.den) = ↑(q.num : ℚ) := by
    rw [v.map_pow, hq, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]
  have eq := integer _ _ hn
  rw [ITensor.scalar_pow, map_pow] at eq
  have hz : 0 ≤ g (ITensor.scalar O S c) := by simpa using hg (ITensor.zero_le (ITensor.scalar O S c))
  apply (pow_left_inj₀ hz (Real.exp_pos _).le q.den_pos.ne').mp
  rw [eq, ← Real.exp_nat_mul]
  have he : (q : ℝ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
  rw [← he]
  congr 1
  ring

theorem exists_lift (hv : constants E K ≤ integralRing v) (f : Tensor E S →+* ℝ)
    (hf : Monotone f) (b : ℝ) (hb : 0 < b) :
    ∃ g : ITensor (integralRing v) S →+* ℝ, Monotone g ∧
      (∀ A, g (ITensor.fromBase hv A) = f A) ∧
      ∀ (c : K) (q : ℚ), v c = ↑q → g (ITensor.scalar _ _ c) = Real.exp (-(q : ℝ) * b) := by
  obtain ⟨g, hg, he, hb⟩ := weighted_character v hv f hf b hb
  have hp (c : K) (hc : c ∈ integralRing v) : g (ITensor.scalar _ _ c) ≤ 1 := by
    simpa using hb c 0 hc
  let φ (A : Raw K S) := g (ITensor.ofRaw A)
  have hm {A B : Raw K S} (h : Restricts (integralRing v) A B) : φ B ≤ φ A :=
    ITensor.integral_mono g hg hv hp h
  let p : ITensor (integralRing v) S →+* ℝ :=
    { toFun := Quotient.lift φ (fun _ _ h => le_antisymm (hm h.2) (hm h.1))
      map_zero' := map_zero g
      map_one' := map_one g
      map_add' := fun x y => Quotient.inductionOn₂ x y fun a b => g.map_add (ITensor.ofRaw a) (ITensor.ofRaw b)
      map_mul' := fun x y => Quotient.inductionOn₂ x y fun a b => g.map_mul (ITensor.ofRaw a) (ITensor.ofRaw b) }
  refine ⟨p, fun x y => Quotient.inductionOn₂ x y fun _ _ h => hm h, ?_, ?_⟩
  · intro A
    exact Quotient.inductionOn A fun a => he (Tensor.ofRaw a)
  · exact fun c q hq => scalar_values v g hg b hb c q hq

end OAI.LinearAlgebra.MatrixExponent.Valued
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Prices Motion K0

variable {E S : Type} [Field E] [Fintype S] [Nonempty S]

def DiskSync (f : ITensor (integralRing (val E)) S →+* ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (A : I → K0 E → ITensor (integralRing (val E)) (S ⊕ Unit)),
    (∀ i, ∃ d, ITensor.Family (A i) d) →
    ∀ (p q : I → ℝ), (∀ i, p i < q i) →
    (∀ z ∈ (integralRing (val E)), ∃ g : ITensor (integralRing (val E)) (S ⊕ Unit) →+* ℝ,
      Monotone g ∧ (∀ T, g (ITensor.pad Unit T) = f T) ∧ (∀ i, g (A i z) ≤ p i)) →
    ∃ g : ITensor (integralRing (val E)) (S ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (ITensor.pad Unit T) = f T) ∧
      ∀ i z, 0 < val E z → g (A i z) ≤ q i

end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
open Prices Motion K0

variable {E S : Type} [Field E] [Infinite E] [Fintype S] [Nonempty S]

omit [Infinite E] in
private theorem scale_basis {K : Type} [Field K] (V : Subring K) (φ : E →+* K)
    (hc : ∀ a, φ a ∈ V) {s : K} (hs : s ∈ V) (hn : s ≠ 0) {k : ℕ} (u : Fin (k + 1) → E)
    (x : K) (hx : x ∈ V) (i : Fin (k + 1)) :
    s ^ (k + 1) * (Lagrange.basis Finset.univ (fun j => s * φ (u j)) i).eval x ∈ V := by
  let v (i : Fin (k + 1)) := s * φ (u i)
  have hv (j) : v j ∈ V := V.mul_mem hs (hc _)
  have h (j : Fin (k + 1)) : s * (Lagrange.basisDivisor (v i) (v j)).eval x ∈ V := by
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    rw [← mul_assoc]
    apply V.mul_mem _ (V.sub_mem hx (hv j))
    unfold v
    rw [← mul_sub, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hn, mul_one, ← map_sub, ← map_inv₀]
    exact hc _
  have hp := V.prod_mem (t := Finset.univ.erase i) (fun j _ => h j)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hp
  rw [pow_succ', mul_assoc, Lagrange.basis, Polynomial.eval_prod]
  exact V.mul_mem hs hp

private theorem small_nodes (k : ℕ) (x : K0 E) (hx : x ∈ (integralRing (val E))) :
    ∃ v : Fin (k + 1) → K0 E, Function.Injective v ∧ (∀ i, 0 < val E (v i)) ∧
      ∀ i, t (E := E) 1 * (Lagrange.basis Finset.univ v i).eval x ∈ (integralRing (val E)) := by
  let s := t (E := E) (((k + 1 : ℕ) : ℚ)⁻¹)
  have hs : 0 < val E s := by rw [show val E s = _ from val_t _]; exact WithTop.coe_pos.mpr (by positivity)
  have hn : s ≠ 0 := t_ne_zero _
  have he : s ^ (k + 1) = t (E := E) 1 := by
    unfold s
    rw [t_pow, mul_inv_cancel₀ (by positivity)]
  let u : Fin (k + 1) ↪ E := Fin.valEmbedding.trans (Infinite.natEmbedding E)
  let v i := s * C (u i)
  have hi : Function.Injective v := by
    intro i j h
    change s * C (u i) = s * C (u j) at h
    have hh : C (u i) = C (u j) := mul_left_cancel₀ hn h
    have hh' : u i = u j := (C (E := E)).injective hh
    exact u.injective hh'
  have hc (a : E) : C a ∈ (integralRing (val E)) := by
    change 0 ≤ val E (C a)
    by_cases e : a = 0 <;> simp [e]
  have hv (i) : 0 < val E (v i) := by
    change 0 < val E (s * C (u i))
    rw [AddValuation.map_mul]
    exact hs.trans_le (le_add_of_nonneg_right (show 0 ≤ val E (C (u i)) from hc (u i)))
  refine ⟨v, hi, hv, fun i => ?_⟩
  rw [← he]
  exact scale_basis (integralRing (val E)) C hc (show s ∈ (integralRing (val E)) from hs.le) hn u x hx i

theorem Family.bound_disk {A : K0 E → ITensor (integralRing (val E)) S} {d : ℕ} (h : Family A d)
    (f : ITensor (integralRing (val E)) S →+* ℝ) (hf : Monotone f) {r : ℝ}
    (hr : ∀ x, 0 < val E x → f (A x) ≤ r) (x : K0 E) (hx : x ∈ (integralRing (val E))) : f (A x) ≤ r := by
  have pos := positive_scalar f hf (t 1) (t_ne_zero _)
  let H := 1 / f (scalar (integralRing (val E)) S (t 1))
  have hH : 0 < H := one_div_pos.mpr pos
  have hb (a : K0 E) (ha : t (E := E) 1 * a ∈ (integralRing (val E))) : f (scalar (integralRing (val E)) S a) ≤ H := by
    have he := hf (scalar_le_one (integralRing (val E)) _ ha)
    rw [scalar_mul, map_mul, map_one, mul_comm] at he
    exact (le_div_iff₀ pos).mpr he
  have hz (A : ITensor (integralRing (val E)) S) : 0 ≤ f A := by simpa using hf (zero_le A)
  have hr0 := (hz _).trans (hr 0 (by simp))
  refine TensorSpectrum.le_of_pow_le_polynomial_mul_pow r (f (A x)) (H * (d + 1)) 1 hr0 (hz _)
    (by positivity) zero_le_one fun n _ => ?_
  obtain ⟨v, hi, hv, hw⟩ := small_nodes (n * d) x hx
  have he := hf ((h.pow n).weighted (by simp) v hi x)
  rw [map_sum, map_pow] at he
  refine he.trans ?_
  rw [Real.rpow_one]
  calc
    _ ≤ ∑ _i : Fin (n * d + 1), H * r ^ n := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_mul, map_pow]
      exact mul_le_mul (hb _ (hw i)) (pow_le_pow_left₀ (hz _) (hr _ (hv i)) _)
        (pow_nonneg (hz _) _) hH.le
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_comm _ H, mul_assoc H (↑d + 1)]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 n)
      apply mul_le_mul_of_nonneg_left _ hH.le
      push_cast
      linarith

end OAI.LinearAlgebra.MatrixExponent.Valued.ITensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral Prices Motion K0 Filter Topology

variable {E F : Type} [Field E] [Field F] [Infinite E] [Infinite F]

omit [Infinite F] in

private theorem finite_slack {S I J : Type} [Fintype S] [Nonempty S]
    (f : Tensor F S →+* ℝ) (hf : Monotone f)
    (A : I → J → Tensor F (S ⊕ Unit)) (p : I → ℝ)
    (h : ∀ (L : Finset I) (ε : ℝ), 0 < ε →
      ∃ g : Tensor F (S ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
        ∀ i ∈ L, ∀ j, g (A i j) ≤ p i + ε) :
    ∃ g : Tensor F (S ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
      ∀ i j, g (A i j) ≤ p i := by
  classical
  let X (i : I × J) := A i.1 i.2
  let P (i : I × J) := p i.1
  have test (w : List (I × J)) (T : Tensor F S) (ht : Tensor.pad Unit T ≤ (w.map X).prod) :
      f T ≤ (w.map P).prod := by
    let L := (w.map Prod.fst).toFinset
    let q (ε : ℝ) := (w.map (fun i => P i + ε)).prod
    have hm (ε : ℝ) (hε : 0 < ε) : f T ≤ q ε := by
      obtain ⟨g, hg, he, hb⟩ := h L ε hε
      have hw (u : List (I × J)) (hu : ∀ i ∈ u, i.1 ∈ L) :
          g (u.map X).prod ≤ (u.map (fun i => P i + ε)).prod := by
        induction u with
        | nil => simp
        | cons i u ih =>
          simp only [List.map_cons, List.prod_cons]
          rw [g.map_mul]
          have hn (B : Tensor F (S ⊕ Unit)) : 0 ≤ g B := by simpa using hg (Tensor.zero_le B)
          have hl := hb i.1 (hu i (by simp)) i.2
          exact mul_le_mul hl (ih (fun a ha => hu a (by simp [ha]))) (hn _) ((hn _).trans hl)
      exact ((he _).symm.trans_le (hg ht)).trans
        (hw w fun i hi => List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩))
    have hc : Continuous q := by
      unfold q
      fun_prop
    have hh : f T ≤ q 0 := ge_of_tendsto (hc.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) (eventually_mem_nhdsWithin.mono hm)
    simpa only [q, add_zero] using hh
  obtain ⟨g, hg, he, hb⟩ := (Tensor.extension_iff f hf X P).mpr test
  exact ⟨g, hg, he, fun i j => hb (i, j)⟩

theorem sharedPrice_of_disk [Algebra F (K0 E)] (hv : constants F (K0 E) ≤ (integralRing (val E)))
    (hs : ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (f : ITensor (integralRing (val E)) S →+* ℝ),
      Monotone f →
      (∀ (c : K0 E) (q : ℚ), val E c = ↑q → f (ITensor.scalar (integralRing (val E)) S c) = Real.exp (-(q : ℝ))) →
      DiskSync f) : SharedPrice F := by
  intro S I _ _ _ f hf B X _ P p h
  obtain ⟨g, hg, he, hval⟩ := exists_lift (val E) hv f hf 1 zero_lt_one
  simp only [mul_one] at hval
  let A i : K0 E → ITensor (integralRing (val E)) (S ⊕ Unit) := ITensor.liftFamily (X i) (P i)
  have hA i : ∃ d, ITensor.Family (A i) d := ITensor.of_polynomial _ _
  have hb (L : Finset I) (ε : ℝ) (hε : 0 < ε) :
      ∃ k : Tensor F (S ⊕ Unit) →+* ℝ, Monotone k ∧ (∀ T, k (Tensor.pad Unit T) = f T) ∧
        ∀ i ∈ L, ∀ j, k (evalFamily (X i) (P i) j) ≤ p i + ε := by
    obtain ⟨k, hk, hp, hl⟩ := hs S g hg hval L (fun i => A i.val) (fun i => hA i.val)
      (fun i => p i.val) (fun i => p i.val + ε) (fun _ => lt_add_of_pos_right _ hε)
      (fun z hz => by
        obtain ⟨k, hk, hp, hl⟩ := ITensor.lift_shared hv f hf g hg he B X P p h z hz
        exact ⟨k, hk, hp, fun i => hl i.val⟩)
    refine ⟨k.comp (ITensor.fromBase hv), hk.comp (ITensor.fromBase_mono hv), ?_, ?_⟩
    · intro T
      rw [RingHom.comp_apply, ITensor.fromBase_pad, hp, he]
    · intro i hi z
      rw [RingHom.comp_apply, ← ITensor.liftFamily_constant]
      exact (hA i).choose_spec.bound_disk k hk (hl ⟨i, hi⟩) _ (hv ⟨z, rfl⟩)
  obtain ⟨k, hk, hp, hl⟩ := finite_slack f hf (fun i => evalFamily (X i) (P i)) p hb
  exact ⟨k, hk, hp, fun i z _ => hl i z⟩

theorem uncountable_extension (F : Type) [Field F] :
    ∃ (E : Type) (_ : Field E) (_ : Uncountable E) (_ : Algebra F (K0 E)),
      constants F (K0 E) ≤ integralRing (val E) := by
  let R := MvPolynomial ℝ F
  let E := FractionRing R
  have hu : Uncountable E := ((IsFractionRing.injective R E).comp MvPolynomial.X_injective).uncountable
  let _ : Algebra F (K0 E) := (C.comp (algebraMap F E)).toAlgebra
  refine ⟨E, inferInstance, hu, inferInstance, ?_⟩
  rintro _ ⟨x, rfl⟩
  change 0 ≤ val E (C (algebraMap F E x))
  by_cases h : algebraMap F E x = 0 <;> simp [h]

end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.Problem
open Spectral Prices Motion K0 Filter

variable {F E S I U V : Type} [Field F] [Field E] [Algebra F (K0 E)]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype I] [Countable F] [Uncountable E]
    (H : Problem F E S I) [Fintype U] [DecidableEq U]

def spectral (p : U → G E) := H.price (idx ∘ p)

omit [Fintype I] [Countable F] [Uncountable E] in
theorem spectral_mono (p : U → G E) : Monotone (H.spectral p) :=
  (H.model _).point_mono H.inc

theorem spectral_pull [Fintype V] [DecidableEq V] (p : U → G E) (x : V → U)
    (B : Tensor F (S ⊕ V)) : H.spectral (p ∘ x) B = H.spectral p (Tensor.place (Sum.map id x) B) :=
  H.price_pull (idx ∘ p) (fun i => (idx_pos (p i)).le) x B

theorem spectral_shift (p : U → G E) (g : G E) :
    H.spectral (fun i => g * p i) = H.spectral p := by
  unfold spectral
  rw [show idx ∘ (fun i => g * p i) = translate (idx ∘ p) (idx g) by
    funext i; exact (idx_mul _ _).trans (add_comm _ _)]
  exact H.price_shift _ (fun i => (idx_pos (p i)).le) (idx_pos g).le

def gap (x y : G E) : ℝ :=
  Tensor.dist (H.spectral (fun i : Bool => if i then x else y)) (.inr true) (.inr false)

theorem gap_eq (p : U → G E) (i j : U) :
    H.gap (p i) (p j) = Tensor.dist (H.spectral p) (.inr i) (.inr j) := by
  let x (t : Bool) := if t then i else j
  unfold gap Tensor.dist
  rw [show (fun t : Bool => if t then p i else p j) = p ∘ x by funext t; cases t <;> rfl,
    spectral_pull, Tensor.place_wire]
  rfl

abbrev metric : PseudoMetricSpace (G E) where
  dist := H.gap
  dist_self x := (H.gap_eq (fun _ : Unit => x) () ()).trans (Tensor.dist_self _ _)
  dist_comm x y := by
    let p := ![x, y]
    change H.gap (p 0) (p 1) = H.gap (p 1) (p 0)
    rw [gap_eq, gap_eq, Tensor.dist_comm]
  dist_triangle x y z := by
    let p := ![x, y, z]
    change H.gap (p 0) (p 2) ≤ H.gap (p 0) (p 1) + H.gap (p 1) (p 2)
    rw [gap_eq, gap_eq, gap_eq]
    exact Tensor.dist_triangle _ (H.spectral_mono p) _ _ _

omit [Fintype I] [Countable F] [Uncountable E] in
theorem gap_bound (x y : G E) : H.gap x y ≤ 1 := Tensor.dist_le_one _ (H.spectral_mono _) _ _

def values (p : U → G E) : Tensor F U → ℝ :=
  Tensor.values 1 (H.spectral p) ∘ Tensor.place Sum.inr

theorem value_wire (p : U → G E) (i j) : H.values p (Tensor.wire F i j 2) = H.gap (p i) (p j) := by
  rw [values, Function.comp_apply, Tensor.place_wire, gap_eq]
  exact one_mul _

theorem value_shift (p : U → G E) (g : G E) : H.values (fun i => g * p i) = H.values p := by
  unfold values
  rw [spectral_shift]

def atlas : @Atlas F (G E) _ H.metric := by
  let _ := H.metric
  refine ⟨fun p => H.values p, ?_, fun p => H.value_wire p, ?_⟩
  · intro B _ _ _ p
    have h : Tensor.values 1 (H.spectral p) ∈ Tensor.ordinary F (S ⊕ B) 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, _, H.spectral_mono p, rfl⟩
    refine ⟨1 * Fintype.card B, Tensor.ordinary_restrict h Sum.inr fun i j => ?_⟩
    exact (one_mul _).le.trans (Tensor.dist_le_one _ (H.spectral_mono p) _ _)
  · intro B C _ _ _ _ _ _ p x
    funext A
    simp only [values, Function.comp_apply, Tensor.values, spectral_pull, ← Tensor.place_comp]
    rfl

theorem value_star (a b : U → K0 E) (x : K0 E) (hx : 0 ≤ val E x) {n : ℕ}
    (c : Fin n → K0 E) (r : Option (Fin n) → ℚ)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (hr : ∀ j, 0 < r j) (ha : ∀ i, 0 < val E (a i)) (hb : ∀ i, 0 < val E (b i))
    (ho : ∀ i, 0 < val E (t (-r none) * b i)) :
    ∀ᶠ u : E in cocountable, ∀ A : Tensor F U,
      H.values (fun i => shift (aff a b x i)) A ≤ ∑ j, weight r j *
        H.values (fun i => shift (aff a b (armEnd c r (C u) j) i)) A := by
  have prod {v y : K0 E} (hv : 0 < val E v) (hy : 0 ≤ val E y) : 0 < val E (v * y) := by
    rw [(val E).map_mul]
    exact hv.trans_le (le_add_of_nonneg_right hy)
  have hm (i) := (val E).map_lt_add (ha i) (prod (hb i) hx)
  have he (j y) (hy : 0 ≤ val E y) (i) : 0 < val E (aff a b (armEnd c r y j) i) := by
    apply (val E).map_lt_add (ha i)
    cases j with
    | none =>
      rw [armEnd, ← mul_assoc, mul_comm (b i)]
      exact prod (ho i) hy
    | some j =>
      apply prod (hb i) ((val E).map_le_add (hc j) ?_)
      rw [(val E).map_mul, val_t]
      exact add_nonneg (WithTop.coe_nonneg.mpr (hr _).le) hy
  have h := H.star a b x hx c r hc hd hr (fun i => (hm i).le) (fun j y hy i => (he j y hy i).le)
  refine h.mono fun u hu A => ?_
  have eq (p : U → K0 E) (hp : ∀ i, 0 < val E (p i)) :
      H.values (fun i => shift (p i)) A = Real.log (H.price p (Tensor.place Sum.inr A)) / Real.log 2 := by
    have e : idx ∘ (fun i => shift (p i)) = p := funext fun i => idx_shift (hp i)
    simp only [values, spectral, e, Function.comp_apply, Tensor.values, one_mul]
  have h' j := eq _ (he j _ (integral_C u))
  rw [eq (aff a b x) hm]
  simp only [h', ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hu _) (Real.log_nonneg (by norm_num))

end OAI.LinearAlgebra.MatrixExponent.Valued.Problem
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral ITensor Prices Motion K0 Assignment

variable {F E S I : Type} [Field F] [Field E] [Algebra F (K0 E)]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype I] [Countable F] [Uncountable E]

namespace Problem
variable (H : Problem F E S I)

private theorem joint_collapse {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
    (h : ∀ x y, H.gap x y = 0) (x : U → G E) :
    ∃ g : Assignment H.f Unit, ∀ i u, g.val (H.A i (idx (x u))) ≤ H.q i := by
  obtain ⟨g, hg, hb⟩ := H.price_controls (idx ∘ x) (fun i => (idx_pos _).le) (RingOf E).zero_mem
  have hv (i j : U) : Assignment.dist H.inc g (.inr i) (.inr j) = 0 := by
    have hw := hb (Tensor.wire F (.inr i) (.inr j) 2)
    change g.point H.inc _ ≤ H.spectral x _ at hw
    rw [Tensor.price_wire _ (g.point_mono H.inc) _ _ (by decide),
      Tensor.price_wire _ (H.spectral_mono x) _ _ (by decide), ← H.gap_eq x, h] at hw
    exact le_antisymm ((Real.rpow_le_rpow_left_iff (by norm_num)).mp hw)
      (Assignment.dist_nonneg _ _ _ _)
  let j := Classical.arbitrary U
  refine ⟨g.atSite j, fun i u => ?_⟩
  rw [show g.atSite j = g.atSite u from pull_eq H.inc g _ _ (fun _ => hv j u)]
  have e := hg u (some i)
  change (g.atSite u).val (H.A i (idx (x u) + 0)) ≤ H.q i at e
  simpa only [add_zero] using e

theorem collapse (h : ∀ x y, H.gap x y = 0) :
    ∃ g : Assignment H.f Unit, ∀ i z, 0 < val E z → g.val (H.A i z) ≤ H.q i := by
  classical
  let A (j : I × G E) := H.A j.1 (idx j.2)
  let p (j : I × G E) := H.q j.1
  have ht (w : List (I × G E)) : assisted (pad Unit) H.f (w.map A).prod ≤ (w.map p).prod := by
    let L := insert 1 (w.map Prod.snd).toFinset
    let _ : Nonempty ↥L := ⟨⟨1, Finset.mem_insert_self _ _⟩⟩
    obtain ⟨g, hg⟩ := H.joint_collapse h (fun x : L => x.val)
    refine ((assisted_minimum H.f H.mono _).2 ⟨g.val, g.mono, g.old, rfl⟩).trans ?_
    have aux (v : List (I × G E)) (hv : ∀ j ∈ v, j.2 ∈ L) :
        g.val (v.map A).prod ≤ (v.map p).prod := by
      induction v with
      | nil => simp
      | cons j v ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [g.val.map_mul]
        have hj := hg j.1 ⟨j.2, hv j (by simp)⟩
        exact mul_le_mul hj (ih (fun j h => hv _ (by simp [h]))) (g.nonneg _) ((g.nonneg _).trans hj)
    exact aux w fun j hj => Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hj, rfl⟩))
  obtain ⟨g, hg⟩ := (Assignment.exists_iff H.mono A p).mpr ht
  exact ⟨g, fun i z hz => by simpa only [A, p, idx_shift hz] using hg (i, shift z)⟩

end Problem

theorem diskSync_of_collapse (inc : constants F (K0 E) ≤ RingOf E)
    (f : ITensor (RingOf E) S →+* ℝ) (hf : Monotone f)
    (hs : ∀ c (q : ℚ), val E c = ↑q → f (scalar _ _ c) = Real.exp (-(q : ℝ)))
    (h : ∀ (I : Type) [Fintype I] (H : Problem F E S I), ∀ x y, H.gap x y = 0) :
    DiskSync f := by
  intro I _ A ha p q hp feas
  have hh x (hx : x ∈ RingOf E) : ∃ g : Assignment f Unit, g.Supports (fun i => A i x) p := by
    obtain ⟨g, hg, he, hp⟩ := feas x hx
    exact ⟨⟨g, hg, he⟩, hp⟩
  let o := Classical.arbitrary S
  obtain ⟨r, hr, hmin⟩ := pin_exists inc o hf (fun (x : RingOf E) i => A i x.val) q (fun x => by
    obtain ⟨g, hg⟩ := hh x.val x.property
    exact ⟨g, fun i => (hg i).trans (hp i).le⟩)
  let H : Problem F E S I :=
    { inc := inc, f := f, mono := hf, scal := hs, o := o, A := A, poly := ha, p := p, q := q
      slack := hp, feasible := hh, r := r, bound := hr
      least := ⟨fun x hx => hmin.1 ⟨x, hx⟩, fun _ hv => hmin.2 (fun x => hv x.val x.property)⟩ }
  obtain ⟨g, hg⟩ := H.collapse (h I H)
  exact ⟨g.val, g.mono, g.old, hg⟩

end OAI.LinearAlgebra.MatrixExponent.Valued
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued.Problem
open Spectral Prices Motion K0 Filter

variable {F E S I : Type} [Field F] [Field E] [Algebra F (K0 E)]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype I] [Countable F] [Uncountable E]
    (H : Problem F E S I)

private theorem gap_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℚ, 0 < N ∧ ∀ g : G E, ↑N ≤ val E (idx g) → H.gap g 1 ≤ ε := by
  obtain ⟨N, hN, h⟩ := H.continuity ε hε
  refine ⟨N, hN, fun g hg => ?_⟩
  let z := idx ∘ (fun i : Bool => if i then g else 1)
  have hz (i : Bool) : z i ∈ RingOf E := (idx_pos _).le
  obtain ⟨x, hx, hp, hj⟩ := H.model_peak z hz
  exact h (translate z x) (H.model z) (fun i => (RingOf E).add_mem (hz i) hx)
    (by simpa [translate, z] using hg) hp.1 hj

theorem gap_eq_zero (hF : ∀ (Y : Type) [PseudoMetricSpace Y], Leaves F E Y → False) (x y : G E) : H.gap x y = 0 := by
  let _ := H.metric
  obtain ⟨Y, _, _, _, _, C, B, o, hd, hp, hm⟩ :=
    H.atlas.action_hull H.gap_bound (fun _ _ _ _ p g => H.value_shift p g)
  have he (p q : G E) : Dist.dist (p • o) (q • o) = H.gap p q := by
    have h := congrFun (hp _ ![p, q]) (Tensor.wire F 0 1 2)
    rw [B.wire, H.atlas.wire] at h
    exact h
  have mov : MovingAt E B o := by
    intro S _ _ _ a b v hv n c r hc he hr ha hb ho
    filter_upwards [H.value_star a b v hv c r hc he hr ha hb ho] with u hu T
    simp only [hp]
    exact hu T
  have hs (ε : ℝ) (hε : 0 < ε) : ∃ b, 0 < b ∧ profile E o b < ε := by
    obtain ⟨N, hN, h⟩ := H.gap_small _ (half_pos hε)
    refine ⟨N, Rat.cast_pos.mpr hN, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    apply displacement_le
    intro g hg
    rw [dist_comm]
    simpa using (he g 1).le.trans (h g ((mem_level _ _).mp hg))
  have hf := (Moving.of_dense mov C hd).constant C hm o hs hF
  rw [← he, hf, hf, dist_self]

end OAI.LinearAlgebra.MatrixExponent.Valued.Problem
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Valued

theorem contact_of_not_shared {F : Type} [Field F] [Infinite F] [Countable F]
    (h : ¬ Prices.SharedPrice F) : omega F = 9 / 4 ∧ Rectangle.Rigidity F := by
  by_contra bad
  apply h
  obtain ⟨E, _, _, _, he⟩ := uncountable_extension F
  refine sharedPrice_of_disk he fun S _ _ _ f hf hs => diskSync_of_collapse he f hf hs ?_
  exact fun I _ H => H.gap_eq_zero (fun _ _ t => bad t.contact)

theorem shared_of_dual {F : Type} [Field F] [Infinite F] [Countable F]
    (h : 1 / 2 < Rectangle.dual F 1 1) : Prices.SharedPrice F := by
  by_contra bad
  obtain ⟨hs, hr⟩ := contact_of_not_shared bad
  exact h.ne' (Rectangle.dual_square hr hs)

end OAI.LinearAlgebra.MatrixExponent.Valued

namespace OAI.LinearAlgebra.MatrixExponent

theorem contact_of_not_shared {F : Type} [Field F] [Finite F]
    (h : ¬ Prices.SharedPrice (AlgebraicClosure F)) : omega F = 9 / 4 ∧ Rectangle.Rigidity F := by
  let K := AlgebraicClosure F
  have : Countable K := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max F K).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨hs, hr⟩ := Valued.contact_of_not_shared h
  refine ⟨(omega_extension F K).symm.trans hs, Or.inl fun a b c ha hb hc => ?_⟩
  exact (Rectangle.exponent_extension F K ha.le hb.le hc.le).symm.trans
    (Rectangle.positive_shapes hr hs ha hb hc)

theorem shared_of_saving {F : Type} [Field F] [Finite F] (h : omega F < 9 / 4) :
    Prices.SharedPrice (AlgebraicClosure F) := by
  by_contra bad
  exact h.ne (contact_of_not_shared bad).1

end OAI.LinearAlgebra.MatrixExponent
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Classical Topology
open Filter

variable {Y E L P D A B G : Type*} [MetricSpace Y]

private theorem expect_fiber [Fintype E] [Fintype L]
    (l : E → L) (f g : E → ℝ)
    (h : ∀ i, (𝔼 e : {e // l e = i}, f e.val) ≤ (𝔼 e : {e // l e = i}, g e.val)) :
    (𝔼 e, f e) ≤ (𝔼 e, g e) := by
  simp only [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Fintype.sum_fiberwise l f, ← Fintype.sum_fiberwise l g]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Fintype.card_mul_expect] using
    mul_le_mul_of_nonneg_left (h i) (show 0 ≤ (Fintype.card {e // l e = i} : ℝ) by positivity)

variable [Group G] [MulAction G Y] [IsIsometricSMul G Y]
  [Fintype P] [Nonempty P] [Fintype L] [Nonempty L] [Fintype D] [Nonempty D]

private def NearPlanes (K : P → Subgroup G) (x : Y) (R : ℝ) : Prop :=
  ∃ z : P → Y, (∀ p, Fixes (K p) (z p)) ∧ (𝔼 p, dist x (z p) ^ 2) ≤ R

private theorem contract [CompleteSpace Y] (C : Comparison Y) (l : P × D → L)
    (hs : Function.Surjective l) (hi : Incidence Y l Prod.fst)
    (H : Subgroup G) (S : L → Subgroup G) (K : P → Subgroup G)
    (h₀ : ∀ i, H ≤ S i) (h₁ : ∀ e, S (l e) ≤ K e.1)
    (hp : ∀ (p : P) (b : Y) (y : L → Y), Fixes H b → (∀ i, Fixes (S i) (y i)) →
      ∃ z, Fixes (K p) z ∧ 9 * dist b z ^ 2 ≤ 160 * (𝔼 d, dist b (y (l (p, d))) ^ 2))
    {x : Y} {R : ℝ} (hx : NearPlanes K x R) :
    ∃ b, NearPlanes K b (80 / 81 * R) ∧ dist x b ^ 2 ≤ 9 * R := by
  obtain ⟨z, hz, hr⟩ := hx
  let u (i : L) := {e : P × D // l e = i}
  have (i : L) : Nonempty (u i) := by
    obtain ⟨e, he⟩ := hs i
    exact ⟨⟨e, he⟩⟩
  choose y hy using (fun i => C.bary (fun e : u i => z e.val.1))
  have hf (i : L) : Fixes (S i) (y i) := by
    intro g hg
    apply (hy i).fixed
    intro e
    exact hz _ g (h₁ e.val (by rwa [e.property]))
  obtain ⟨b, hb⟩ := C.bary y
  have hb' : Fixes H b := fun g hg => hb.fixed (fun i => hf i g (h₀ i hg))
  let E := 𝔼 e : P × D, dist (y (l e)) (z e.1) ^ 2
  let X := fun a : Y => 𝔼 e : P × D, dist a (y (l e)) ^ 2
  let Z := fun a : Y => 𝔼 p : P, dist a (z p) ^ 2
  have hZ (a : Y) : (𝔼 e : P × D, dist a (z e.1) ^ 2) = Z a := by
    rw [expect_pair]
    simp only [Fintype.expect_const, Z]
  have hv (a : Y) : E + X a ≤ Z a := by
    rw [← hZ]
    unfold E X
    rw [← Finset.expect_add_distrib]
    apply expect_fiber l
    intro i
    have he (e : u i) : l e.val = i := e.property
    simp only [he, Finset.expect_add_distrib, Fintype.expect_const]
    rw [dist_comm a (y i)]
    exact hy i a
  have hX (a : Y) : 0 ≤ X a := Finset.expect_nonneg (fun _ _ => sq_nonneg _)
  have hh : 9 * (X b + Z b) ≤ 10 * E := by
    rw [← hZ]
    exact hi.estimate z hb
  change Z x ≤ R at hr
  have hE : E ≤ R := by linarith [hv x, hX x]
  have hxb : 18 * X b ≤ R := by linarith [hv b]
  choose w hw hw' using fun p => hp p b y hb' hf
  refine ⟨b, ⟨w, hw, ?_⟩, ?_⟩
  · have hv' := Finset.expect_le_expect (s := Finset.univ) fun p _ => hw' p
    simp only [← Finset.mul_expect] at hv'
    unfold X at hxb
    rw [expect_pair] at hxb
    linarith only [hxb, hv']
  · have hh' (p : P) : dist x b ^ 2 ≤ 2 * dist x (z p) ^ 2 + 2 * dist b (z p) ^ 2 := by
      rw [dist_comm b]
      exact dist_sq_triangle _ _ _
    have ht := Finset.expect_le_expect (s := Finset.univ) fun p _ => hh' p
    simp only [Fintype.expect_const, Finset.expect_add_distrib, ← Finset.mul_expect] at ht
    change dist x b ^ 2 ≤ 2 * Z x + 2 * Z b at ht
    have hR : 0 ≤ R := (Finset.expect_nonneg (fun _ _ => sq_nonneg _)).trans hr
    linarith [hX b]

private theorem NearPlanes.bound {K : P → Subgroup G} {x : Y} {R : ℝ}
    (h : NearPlanes K x R) (i : P) {g : G} (hg : g ∈ K i) :
    dist x (g • x) ^ 2 ≤ 4 * Fintype.card P * R := by
  obtain ⟨z, hz, hr⟩ := h
  have hb := mul_le_mul_of_nonneg_left hr (show 0 ≤ (Fintype.card P : ℝ) by positivity)
  rw [Fintype.card_mul_expect] at hb
  have hd : dist x (z i) ^ 2 ≤ ∑ p, dist x (z p) ^ 2 :=
    Finset.single_le_sum (fun p _ => sq_nonneg (dist x (z p))) (Finset.mem_univ i)
  have ht := dist_sq_triangle x (z i) (g • x)
  have he : dist (z i) (g • x) = dist x (z i) := by
    rw [← hz i g hg, dist_smul, dist_comm, hz i g hg]
  rw [he] at ht
  linarith

private theorem common_fixed [CompleteSpace Y] (K : P → Subgroup G)
    (hgen : iSup K = ⊤) (x : Y) (hx : NearPlanes K x 1)
    (hc : ∀ (x : Y) (R : ℝ), NearPlanes K x R →
      ∃ b, NearPlanes K b (80 / 81 * R) ∧ dist x b ^ 2 ≤ 9 * R) :
    ∃ b, (∀ g : G, g • b = b) ∧ dist x b ≤ 600 := by
  let r : ℝ := 80 / 81
  let s : ℝ := 199 / 200
  have hr : 0 ≤ r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  have hs : 0 ≤ s := by norm_num [s]
  have hs' : s < 1 := by norm_num [s]
  have hrs : r ≤ s ^ 2 := by norm_num [r, s]
  let S (n : ℕ) := {y : Y // NearPlanes K y (r ^ n)}
  have hnext (n : ℕ) (a : S n) : ∃ b : S (n + 1), dist a.val b.val ≤ 3 * s ^ n := by
    obtain ⟨b, hb, hd⟩ := hc _ _ a.property
    refine ⟨⟨b, by rwa [pow_succ']⟩, ?_⟩
    have hh : r ^ n ≤ (s ^ n) ^ 2 := by
      rw [pow_right_comm]
      exact pow_le_pow_left₀ hr hrs n
    change dist a.val b ≤ _
    nlinarith [pow_nonneg hs n]
  choose next hn using hnext
  let u : ∀ n, S n := Nat.rec ⟨x, by rwa [pow_zero]⟩ next
  let y n := (u n).val
  have hm (n : ℕ) : dist (y n) (y (n + 1)) ≤ 3 * s ^ n := hn n (u n)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric s 3 hs' hm)
  have hfix : iSup K ≤ MulAction.stabilizer G b := by
    apply iSup_le
    intro i g hg
    have hl : Tendsto (fun n => dist (y n) (g • y n) ^ 2) atTop (𝓝 (dist b (g • b) ^ 2)) :=
      (hb.dist (hb.const_smul g)).pow 2
    have hu : Tendsto (fun n => 4 * (Fintype.card P : ℝ) * r ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (4 * Fintype.card P : ℝ)
    have hle := le_of_tendsto_of_tendsto' hl hu (fun n => (u n).property.bound i hg)
    exact (dist_eq_zero.mp (by nlinarith : dist b (g • b) = 0)).symm
  rw [hgen] at hfix
  refine ⟨b, fun g => hfix (Subgroup.mem_top g), ?_⟩
  have hd := dist_le_of_le_geometric_of_tendsto₀ s 3 hs' hm hb
  change dist x b ≤ 3 / (1 - s) at hd
  norm_num [s] at hd
  exact hd

theorem uniform_displacement [Fintype A] [Nonempty A] [CompleteSpace Y]
    (C : Comparison Y) (l : P × D → L) (hs : Function.Surjective l)
    (a : A × D → B) (hi : Incidence Y l Prod.fst) (ha : Incidence Y Prod.fst a)
    (H : Subgroup G) (S : L → Subgroup G) (K : P → Subgroup G)
    (h₀ : ∀ i, H ≤ S i) (h₁ : ∀ e, S (l e) ≤ K e.1) (hgen : iSup K = ⊤)
    (hplane : ∀ p, ∃ σ, PlaneAction H (K p) (fun d => S (l (p, d))) a σ)
    (x : Y) (hx : ∀ p g, g ∈ K p → dist x (g • x) ≤ 1) :
    (∃ b, (∀ g : G, g • b = b) ∧ dist x b ≤ 600) ∧
      ∀ g : G, dist x (g • x) ≤ 1200 := by
  have hstart : NearPlanes K x 1 := by
    have hz (p : P) : ∃ z, Fixes (K p) z ∧ dist x z ^ 2 ≤ 1 := by
      obtain ⟨z, hf, hd⟩ := C.orbit (K p) x 1 (fun g hg => by
        simpa using pow_le_pow_left₀ dist_nonneg (hx p g hg) 2)
      exact ⟨z, hf, by linarith⟩
    choose z hf hd using hz
    exact ⟨z, hf, Finset.expect_le Finset.univ_nonempty (fun p _ => hd p)⟩
  obtain ⟨b, hb, hd⟩ := common_fixed K hgen x hstart (by
    intro x R hr
    refine contract C l hs hi H S K h₀ h₁ ?_ hr
    intro p b y hb hy
    obtain ⟨σ, hσ⟩ := hplane p
    exact hσ.fixed C ha hb (fun d => y (l (p, d))) (fun d => hy _))
  refine ⟨⟨b, hb, hd⟩, ?_⟩
  intro g
  have ht := dist_triangle x b (g • x)
  have he : dist b (g • x) = dist x b := by rw [← hb g, dist_smul, dist_comm, hb]
  linarith

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped BigOperators Classical
variable {F A Y Z : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]
  [MetricSpace Y] [MetricSpace Z]

omit [DecidableEq A] in
theorem Bary.mem_closure {x : A → Y} {o : Y} (ho : Bary x o) (C : Comparison Y) :
    o ∈ closure (Set.range (Term.eval C x)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((𝔼 i, dist o (x i) ^ 2) / ε ^ 2)
  rw [div_lt_iff₀ (by positivity)] at hn
  by_contra! bad
  have h (u : Fin (n + 1) → A) : ε ^ 2 ≤ dist (sampleMean C.seg n (x ∘ u)) o ^ 2 := by
    apply pow_le_pow_left₀ hε.le
    rw [dist_comm]
    apply bad
    exact ⟨sampleMean Term.seg n (Term.mark ∘ u),
      sampleMean_map Term.seg C.seg (Term.eval C x) (fun _ _ _ => rfl) n _⟩
  have he := Finset.expect_le_expect (s := Finset.univ) (fun u _ => h u)
  rw [Fintype.expect_const] at he
  linarith only [sampleMean_error C ho n, hn, sq_nonneg ε,
    mul_le_mul_of_nonneg_left he (show 0 ≤ (n : ℝ) + 1 by positivity)]

private theorem ExtendsAt.eq_terms {x : A → Y} {y : A → Z} {P : Tensor F A → ℝ}
    (hx : ExtendsAt P x) (hy : ExtendsAt P y) (C : Comparison Y) (C' : Comparison Z)
    (s t : Term A) : dist (s.eval C x) (t.eval C x) ^ 2 = dist (s.eval C' y) (t.eval C' y) ^ 2 := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i : A × A =>
    max (dist (x i.1) (x i.2)) (dist (y i.1) (y i.2)))).bddAbove
  let D := max B 1
  have hd : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  have h (i j : A) : max (dist (x i) (x j)) (dist (y i) (y j)) ≤ D :=
    (hB ⟨(i, j), rfl⟩).trans (le_max_left _ _)
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨T, δ, hδ, hT⟩ := finite_terms_tests F {s, t} D hε
  rw [zero_add]
  exact hT C C' (hx D hd (fun i j => (le_max_left _ _).trans (h i j)))
    (hy D hd (fun i j => (le_max_right _ _).trans (h i j))) (by simp [hδ.le])
    s (by simp) t (by simp)

omit [Nonempty A] [DecidableEq A] in
private theorem Bary.le_sum {x : A → Y} {o : Y} (h : Bary x o) (z : Y) :
    (∑ i, dist o (x i) ^ 2) ≤ ∑ i, dist z (x i) ^ 2 := by
  have he := le_trans (le_add_of_nonneg_right (sq_nonneg _)) (h z)
  simpa only [Fintype.card_mul_expect] using
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Fintype.card A))

theorem ExtendsAt.variance [CompleteSpace Z] {x : A → Y} {y : A → Z}
    {P : Tensor F A → ℝ} (hx : ExtendsAt P x) (hy : ExtendsAt P y)
    (C : Comparison Y) (C' : Comparison Z) {o : Y} (ho : Bary x o) (z : Z) :
    (∑ i, dist o (x i) ^ 2) ≤ ∑ i, dist z (y i) ^ 2 := by
  obtain ⟨b, hb⟩ := C'.bary y
  let T := {w : Z | (∑ i, dist o (x i) ^ 2) ≤ ∑ i, dist w (y i) ^ 2}
  have hc : IsClosed T := isClosed_le continuous_const (by fun_prop)
  have hs : Set.range (Term.eval C' y) ⊆ T := by
    rintro _ ⟨a, rfl⟩
    exact (ho.le_sum (a.eval C x)).trans_eq (Finset.sum_congr rfl fun i _ =>
      hx.eq_terms hy C C' a (.mark i))
  exact (closure_minimal hs hc (hb.mem_closure C')).trans (hb.le_sum z)

private theorem ExtendsAt.ordinary [Nontrivial A] {x : A → Y} {P : Tensor F A → ℝ}
    (h : ExtendsAt P x) : ∃ D, P ∈ Tensor.ordinary F A D := by
  obtain ⟨d, hd, f, hf, he, _⟩ := h.prices x
  let Q := Tensor.values d f
  have heq : P = Q ∘ Tensor.place Sum.inl := by
    funext a
    apply mul_right_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    unfold Q
    rw [he, Function.comp_apply, Tensor.place_inl, Tensor.values, mul_assoc,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  have hh : Q ∈ Tensor.ordinary F (A ⊕ A) d := ⟨d, ⟨hd, le_rfl⟩, f, hf, rfl⟩
  rw [heq]
  refine ⟨d * Fintype.card A, Tensor.ordinary_restrict hh Sum.inl (fun a b => ?_)⟩
  exact (mul_le_mul_of_nonneg_left (Tensor.dist_le_one _ hf _ _) hd).trans_eq (mul_one d)

theorem SpectralSpace.variance_test (S : SpectralSpace F Y) (C : Comparison Y) : VarianceTest F Y := by
  intro A _ _ _ x o ho
  obtain ⟨P, _, hP⟩ := S A x
  change ExtendsAt P x at hP
  obtain ⟨_, d, ⟨hd, _⟩, f, hf, rfl⟩ := hP.ordinary
  refine ⟨d, hd, f, hf, hP, ?_⟩
  intro g hg he
  have hh : Tensor.values d g ∈ Tensor.ordinary F (A ⊕ Unit) d := ⟨d, ⟨hd, le_rfl⟩, g, hg, rfl⟩
  obtain ⟨Z, _, _, y, C', _, hy⟩ := realize (spectralComparison F) hh
  have heq : Tensor.values d g ∘ Tensor.place (Sum.inl : A → A ⊕ Unit) = Tensor.values d f := by
    funext a
    simp only [Function.comp_apply, Tensor.place_inl, Tensor.values, he]
  have hx : ExtendsAt (Tensor.values d f) (y ∘ Sum.inl) := by
    rw [← heq]
    exact hy.2 A Sum.inl
  refine (hP.variance hx C C' ho (y (.inr ()))).trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  rw [Function.comp_apply, dist_comm, ← hy.1]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {k V J : Type} [Field k] [AddCommGroup V] [Module k V]

private def sumChart (S T : Submodule k V) (h : Disjoint S T) :
    S × T ≃ ↥(S ⊔ T) :=
  Equiv.ofBijective (fun p => ⟨p.1 + p.2, Submodule.add_mem_sup p.1.2 p.2.2⟩) (by
    constructor
    · intro x y he
      have eqn : (x.1 : V) + x.2 = (y.1 : V) + y.2 := congrArg Subtype.val he
      have hx : (x.1 : V) - y.1 = (y.2 : V) - x.2 := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (y.2 : V)]
        exact eqn
      have hz := Submodule.disjoint_def.mp h _ (S.sub_mem x.1.2 y.1.2)
        (hx.symm ▸ T.sub_mem y.2.2 x.2.2)
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp hz))
        (Subtype.ext (sub_eq_zero.mp (hx.symm.trans hz)).symm)
    · intro z
      obtain ⟨s, t, he⟩ := Submodule.mem_sup'.mp z.2
      exact ⟨(s, t), Subtype.ext he⟩)

variable [Fintype V] (I A : J → Type) [∀ j, Fintype (I j)] [∀ j, Fintype (A j)]

variable {G : Type} [Group G] (M : PermSystem (Labels V I A) G)

private lemma motion_sup (S T : Submodule k V) (h : Disjoint S T) :
    M.pull (motion I A (S ⊔ T)) ≤ M.pull (motion I A S) ⊔ M.pull (motion I A T) := by
  classical
  obtain ⟨D, hd⟩ := (S ⊔ T).exists_isCompl
  let e := (D.prodEquivOfIsCompl (S ⊔ T) hd.symm).symm
  let f := e.toEquiv.trans ((Equiv.refl D).prodCongr (sumChart S T h).symm)
  let c (j : J) : Labels V I A j ≃ (I j → D) × ((I j → S) × ((I j → T) × A j)) :=
    { toFun := fun x => (fun i => (f (x.1 i)).1, fun i => (f (x.1 i)).2.1,
        fun i => (f (x.1 i)).2.2, x.2)
      invFun := fun y => (fun i => f.symm (y.1 i, y.2.1 i, y.2.2.1 i), y.2.2.2)
      left_inv := by intro x; simp
      right_inv := by intro y; simp }
  have read (j : J) (x : Labels V I A j) (i : I j) :
      x.1 i = ((c j x).1 i : V) + (((c j x).2.1 i : V) + ((c j x).2.2.1 i : V)) :=
    (f.symm_apply_apply (x.1 i)).symm
  intro g hg
  have fixed (t : M.World) (j : J) (x : Labels V I A j) :
      (c j (M.read t g j x)).1 = (c j x).1 := by
    funext i
    change (e ((M.read t g j x).1 i)).1 = (e (x.1 i)).1
    have hz : (e ((M.read t g j x).1 i - x.1 i)).1 = 0 :=
      (Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero _ _ hd.symm).mpr (hg t j x i)
    simpa only [map_sub, Prod.fst_sub, sub_eq_zero] using hz
  obtain ⟨u, v, w, he, hu, hv, hw⟩ := M.factor c g fixed
  have outer (z : G)
      (hz : ∀ t j x, (c j (M.read t z j x)).1 = (c j x).1 ∧ (c j (M.read t z j x)).2.1 = (c j x).2.1) :
      z ∈ M.pull (motion I A T) := by
    intro t j x i
    rw [read j (M.read t z j x) i, read j x i, (hz t j x).1, (hz t j x).2, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    exact T.sub_mem ((c j (M.read t z j x)).2.2.1 i).2 ((c j x).2.2.1 i).2
  have middle : v ∈ M.pull (motion I A S) := by
    intro t j x i
    rw [read j (M.read t v j x) i, read j x i, (hv t j x).1, (hv t j x).2, add_sub_add_left_eq_sub, add_sub_add_right_eq_sub]
    exact S.sub_mem ((c j (M.read t v j x)).2.1 i).2 ((c j x).2.1 i).2
  rw [he]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_right (outer u hu))
    (Subgroup.mem_sup_left middle)) (Subgroup.mem_sup_right (outer w hw))

theorem PermSystem.motion_generate (h : 2 ≤ Module.finrank k V) :
    (⨆ P : VPlane k V, M.pull (motion I A P.1)) = ⊤ := by
  classical
  let H := ⨆ P : VPlane k V, M.pull (motion I A P.1)
  have plane (P : VPlane k V) : M.pull (motion I A P.1) ≤ H := le_iSup (fun P => M.pull (motion I A P.1)) P
  have spans (s : Finset V) : M.pull (motion I A (Submodule.span k (s : Set V))) ≤ H := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨P⟩ := flat_nonempty h
      rw [Finset.coe_empty, Submodule.span_empty]
      exact (M.pull_mono (motion_mono I A bot_le)).trans (plane P)
    | @insert x s _ ih =>
      rw [Finset.coe_insert, Submodule.span_insert]
      by_cases hx : x ∈ Submodule.span k (s : Set V)
      · rwa [sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)]
      · have hn : x ≠ 0 := fun he => hx (he.symm ▸ Submodule.zero_mem _)
        let p : VPoint k V := ⟨_, finrank_span_singleton hn⟩
        obtain ⟨⟨P, d⟩, hd⟩ := surjective_flagPoint h p
        have hl : p.1 ≤ P.1 := by rw [← hd]; exact dir_le P d
        exact (motion_sup I A M _ _ (Submodule.disjoint_span_singleton_of_notMem hx).symm).trans
          (sup_le ((M.pull_mono (motion_mono I A hl)).trans (plane P)) ih)
  have ht := spans Finset.univ
  rw [Finset.coe_univ, Submodule.span_univ] at ht
  exact top_unique fun g _ => ht (fun _ _ _ _ => Submodule.mem_top)

theorem motion_generate (h : 2 ≤ Module.finrank k V) :
    (⨆ P : VPlane k V, motion I A P.1) = ⊤ := by
  simpa only [PermSystem.full_pull] using
    PermSystem.motion_generate I A (PermSystem.full (Labels V I A)) h

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Motion

open Finset Sphere Spectral
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] (a : A → Fin 2 → F)

theorem regular_parameter [Infinite F] (ha : Function.Injective a) :
    ∃ s : F, denominator (directions a) s 1 ≠ 0 ∧
      Function.Injective (fun i => position (a i) s 1) := by
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ((directions a).eraseNone)
  have hd : denominator (directions a) (-v) 1 ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun d hd => ?_
    cases d with
    | none => exact one_ne_zero
    | some t =>
      have ht : t ≠ v := fun he => hv (by simpa [he] using hd)
      simpa [linearFactor, sub_eq_add_neg, add_comm] using sub_ne_zero.mpr ht
  refine ⟨-v, hd, fun i j h => ?_⟩
  by_contra hi
  have he : projection (a i) (some v) = projection (a j) (some v) := by
    simpa [projection, position, mul_comm, sub_eq_add_neg, add_comm] using h
  have e := eq_through (k := (some v, projection (a j) (some v))) (ha.ne hi) he rfl
  have he' : some v = pole (a i) (a j) := congrArg Prod.fst e
  exact hv (by simpa [← he'] using pole_mem a i j)

theorem degree_le (e : A → ℕ) :
    2 * degree a e ≤ ((directions a).card - 1) * ∑ i, e i := by
  unfold degree
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

def countBound (e : A → ℕ) := ((directions a).card + 1) * (2 * degree a e + 2) ^ Fintype.card A

variable [DecidableEq A] [Nonempty A] {Y : Type*} [MetricSpace Y]
variable {P : Tensor F A → ℝ} {x : A → Y}

theorem finite_transport (hx : ExtendsAt P x) (s : F) (hs : denominator (directions a) s 1 ≠ 0) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ e : A → ℕ, ∃ b : Option F × F → ℕ,
      (∑ k ∈ blocks a, b k) ≤ 2 * degree a e ∧
      ∀ k ∈ blocks a, ∀ m o : Y,
        spherePrice P (fun i => position (a i) s 1) e ≤
          d * Real.log (countBound a e) + dist o m * width (b k) +
            ∑ i, dist (if i ∈ pointsOn a k then m else o) (x i) * width (e i) := by
  obtain ⟨d, hd, hspan⟩ := hx.span
  refine ⟨d, hd, fun e => ?_⟩
  let X := fun i => Level 1 (e i)
  let p := tablePrice X P
  let T := form a e s
  let M := 2 * degree a e + 1
  let C := countBound a e
  change ∃ b : Option F × F → ℕ, _ ∧ ∀ k ∈ blocks a, ∀ m o : Y, p T ≤ _
  by_cases hp : 0 < p T
  swap
  · refine ⟨fun _ => 0, by simp, fun k _ m o => (le_of_not_gt hp).trans ?_⟩
    unfold width
    have := entropy_pos
    positivity
  let bad := (menu a e M).filter fun v => p v + d * Real.log C < p T
  have hbad : bad.card ≤ C := calc
    _ ≤ (menu a e M).card := card_filter_le _ _
    _ ≤ _ := (menu_size a e M).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  let W := Submodule.span F (bad : Set (States 1 e → F))
  have hn : T ∉ W := by
    intro ht
    obtain ⟨v, hv, h⟩ := hspan X T bad hp ht
    have hl : Real.log bad.card ≤ Real.log C :=
      Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨v, hv⟩)) (Nat.cast_le.mpr hbad)
    exact (mem_filter.mp hv).2.not_ge (h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hl hd) _))
  obtain ⟨b, hb, hcuts⟩ := select_cuts a e (M := M) (by omega) W s hs hn
  refine ⟨b, hb, fun k hk m o => ?_⟩
  obtain ⟨v, hv, hw, L, R, he, hl, hr⟩ := hcuts k hk
  have h₁ : p T ≤ p v + d * Real.log C := by
    by_contra! hh
    exact hw (Submodule.subset_span (mem_filter.mpr ⟨hv, hh⟩))
  have h₂ : p v ≤ dist o m * width (b k) +
      ∑ i, dist (if i ∈ pointsOn a k then m else o) (x i) * width (e i) :=
    (hx.cut X v (pointsOn a k) L R he hl hr m o).trans
      (add_le_add (mul_le_mul_of_nonneg_left (entropy_bound _) dist_nonneg)
        (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (entropy_bound _) dist_nonneg))
  exact h₁.trans (by linarith only [h₂])

end OAI.LinearAlgebra.MatrixExponent.Routing.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset Filter
open scoped Classical Topology

variable {F A : Type} [Field F] [Fintype A]

theorem width_budget {I J : Type*} (s : Finset I) (t : Finset J)
    (b : I → ℕ) (e : J → ℕ) (D : ℕ) (n : ℝ)
    (h : (∑ i ∈ s, b i) ≤ D * ∑ j ∈ t, e j) :
    (∑ i ∈ s, (width (b i) / n) ^ 2) ≤ D * ∑ j ∈ t, (width (e j) / n) ^ 2 := by
  have he : (∑ i ∈ s, (b i : ℝ)) ≤ D * ∑ j ∈ t, (e j : ℝ) := by exact_mod_cast h
  simp only [div_pow, width_sq, ← sum_div, ← mul_sum]
  rw [← mul_div_assoc, mul_left_comm (D : ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (sq_nonneg _)

private theorem log_limit {f : ℕ → ℕ} {k : ℕ} (h : ∀ᶠ n in atTop, f n ≤ n ^ k) :
    Tendsto (fun n => Real.log (f n) / (n : ℝ)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hk : Tendsto (fun n : ℕ => Real.log ((n : ℝ) ^ k) / n) atTop (𝓝 0) := by
    simpa only [Real.log_pow, mul_div_assoc, mul_zero] using hl.const_mul (k : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [h] with n hn
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  by_cases hf : f n = 0
  · simp only [hf, Nat.cast_zero, Real.log_zero, Real.log_pow]
    positivity
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hf) (by exact_mod_cast hn)

theorem Motion.countBound_limit (a : A → Fin 2 → F) (e : ℕ → A → ℕ) {R : ℝ}
    (he : Tendsto (fun n => ∑ i, (width (e n i) / (n : ℝ)) ^ 2) atTop (𝓝 R)) :
    Tendsto (fun n => Real.log (Motion.countBound a (e n)) / (n : ℝ)) atTop (𝓝 0) := by
  have hc := sq_pos_of_pos Sphere.entropy_pos
  let D := (directions a).card
  obtain ⟨K, hK⟩ := exists_nat_gt ((R + 1) / Sphere.entropy ^ 2)
  have he' : ∀ᶠ n in atTop, (∑ i, e n i) ≤ K * n ^ 2 := by
    filter_upwards [he.eventually_le_const (lt_add_one _), eventually_gt_atTop 0] with n h hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    simp only [div_pow, width_sq, ← sum_div, ← mul_sum] at h
    rw [div_le_iff₀ hn'] at h
    have h' := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hK).le hn'.le
    have h'' : (∑ i, (e n i : ℝ)) ≤ K * (n : ℝ) ^ 2 :=
      le_of_mul_le_mul_left (by linarith only [h, h']) hc
    exact_mod_cast h''
  apply log_limit (k := 3 * Fintype.card A + 1)
  filter_upwards [he', eventually_ge_atTop (D + 1), eventually_ge_atTop (D * K + 2)] with n hn hD hK
  have hdeg : 2 * Motion.degree a (e n) + 2 ≤ n ^ 3 := calc
    _ ≤ D * (K * n ^ 2) + 2 := Nat.add_le_add_right
      ((Motion.degree_le a _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hn)) _
    _ ≤ (D * K + 2) * n ^ 2 := by nlinarith [show 1 ≤ n ^ 2 from Nat.one_le_pow 2 n (by omega)]
    _ ≤ n ^ 3 := by rw [pow_succ' n 2]; exact Nat.mul_le_mul_right _ hK
  rw [pow_succ', pow_mul]
  exact Nat.mul_le_mul hD (Nat.pow_le_pow_left hdeg _)

private theorem budget_limit {I : Type*} (s : Finset I) (u : ℕ → I → ℝ) (r : ℕ → ℝ) {R : ℝ}
    (hu : ∀ n i, 0 ≤ u n i) (hb : ∀ n, ∑ i ∈ s, (u n i) ^ 2 ≤ r n)
    (hr : Tendsto r atTop (𝓝 R)) :
    ∃ b : I → ℝ, (∑ i ∈ s, (b i) ^ 2) ≤ R ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, Tendsto (fun n => u (φ n) i) atTop (𝓝 (b i)) := by
  let f (n : ℕ) (i : ↥s) := u n i.1
  have hh : ∀ᶠ n in atTop, f n ∈ Set.Icc 0 (fun _ => R + 2) := by
    filter_upwards [hr.eventually_le_const (lt_add_one _)] with n hn
    refine ⟨fun i => hu _ _, fun i => ?_⟩
    have hi : (f n i) ^ 2 ≤ R + 1 :=
      ((single_le_sum (fun j _ => sq_nonneg (u n j)) i.2).trans (hb n)).trans hn
    nlinarith only [hi, sq_nonneg (f n i - 1)]
  obtain ⟨v, _, φ, hφ, hv⟩ := isCompact_Icc.tendsto_subseq' hh.frequently
  let b (i : I) := if h : i ∈ s then v ⟨i, h⟩ else 0
  have he (i : I) (hi : i ∈ s) : Tendsto (fun n => u (φ n) i) atTop (𝓝 (b i)) := by
    simpa [b, hi, f] using tendsto_pi_nhds.mp hv ⟨i, hi⟩
  refine ⟨b, ?_, φ, hφ, he⟩
  exact le_of_tendsto_of_tendsto' (tendsto_finsetSum s (fun i hi => (he i hi).pow 2))
    (hr.comp hφ.tendsto_atTop) (fun n => hb (φ n))

theorem Saturation.collisions {Y : Type*} [MetricSpace Y] [Infinite F]
    (h : Saturation F Y) : CollisionBound F Y := by
  intro A _ a ha hcard x o ho
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨s, hs, hz⟩ := Motion.regular_parameter a ha
  let z i := position (a i) s 1
  obtain ⟨P, hP, e, he, hp⟩ := h x o ho z hz
  obtain ⟨d, hd, hf⟩ := Motion.finite_transport a hP s hs
  choose b hb ht using fun n => hf (e n)
  let D := (directions a).card - 1
  let v n i := width (e n i) / (n : ℝ)
  let u n k := width (b n k) / (n : ℝ)
  let r i := dist o (x i)
  have hr : Tendsto (fun n => ∑ i, (v n i) ^ 2) atTop (𝓝 (∑ i, (r i) ^ 2)) :=
    tendsto_finsetSum _ fun i _ => (he i).pow 2
  have hbudget (n) : ∑ k ∈ blocks a, (u n k) ^ 2 ≤ D * ∑ i, (v n i) ^ 2 :=
    width_budget _ _ _ _ _ _ ((hb n).trans (Motion.degree_le a _))
  obtain ⟨w, hw, φ, hφ, hl⟩ := budget_limit (blocks a) u _
    (fun n k => div_nonneg (width_nonneg _) (Nat.cast_nonneg n)) hbudget (hr.const_mul _)
  refine ⟨w, ?_, fun k hk m => ?_⟩
  · have hD : 1 ≤ (directions a).card := card_pos.mpr ⟨none, mem_insert_self _ _⟩
    simpa only [D, Nat.cast_sub hD, Nat.cast_one] using hw
  let p i := dist (if i ∈ pointsOn a k then m else o) (x i)
  have hsum : Tendsto (fun n => ∑ i, p i * v (φ n) i) atTop (𝓝 (∑ i, p i * r i)) :=
    tendsto_finsetSum _ fun i _ => ((he i).comp hφ.tendsto_atTop).const_mul _
  have hcost := ((Motion.countBound_limit a e hr).comp hφ.tendsto_atTop).const_mul d
  have hineq : ∑ i, r i ^ 2 ≤ (d * 0 + dist o m * w k) + ∑ i, p i * r i := by
    refine le_of_tendsto_of_tendsto' (hp.comp hφ.tendsto_atTop)
      ((hcost.add ((hl k hk).const_mul _)).add hsum) fun n => ?_
    have hn := div_le_div_of_nonneg_right (ht (φ n) k hk m o) ((show (0 : ℝ) ≤ φ n from Nat.cast_nonneg _))
    simpa only [Function.comp_apply, add_div, sum_div, mul_div_assoc] using hn
  have heq : ∑ i, p i * r i = (∑ i ∈ pointsOn a k, r i * dist m (x i)) +
      ∑ i ∈ univ \ pointsOn a k, r i ^ 2 := by
    rw [← sum_sdiff (subset_univ (pointsOn a k)), add_comm]
    congr 1
    · exact sum_congr rfl (fun i hi => by simp [p, hi, mul_comm])
    · exact sum_congr rfl (fun i hi => by simp [p, (mem_sdiff.mp hi).2, r, pow_two])
  rw [heq, ← sum_sdiff (subset_univ (pointsOn a k))] at hineq
  change (∑ i ∈ pointsOn a k, r i ^ 2) ≤ _ + ∑ i ∈ pointsOn a k, r i * dist m (x i)
  linarith only [hineq]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {k V W J : Type} [Field k] [Fintype k] [AddCommGroup V] [Module k V]
  [Fintype V] [AddCommGroup W] [Module k W] [Fintype W]
  (I R : J → Type) [∀ j, Fintype (I j)] [∀ j, Fintype (R j)]

variable (k V W) in
abbrev PermFamilies := ∀ j, Equiv.Perm (Labels V I (Aux k W I R) j)

theorem permutation_displacement {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [MulAction (PermFamilies k V W I R) Y] [IsIsometricSMul (PermFamilies k V W I R) Y] (C : Comparison Y)
    (hV : 2 ≤ Module.finrank k V) (hW : 4 < Module.finrank k W)
    (hi : Incidence Y (flagPoint (K := k) (V := V)) Prod.fst)
    (ha : Incidence Y Prod.fst (affineGraph (K := k) (V := W)))
    (x : Y) (hx : ∀ (p : VPlane k V) (g : (PermFamilies k V W I R)),
      g ∈ motion I (Aux k W I R) p.1 → dist x (g • x) ≤ 1) :
    (∃ b, (∀ g : (PermFamilies k V W I R), g • b = b) ∧ dist x b ≤ 600) ∧
      ∀ g : (PermFamilies k V W I R), dist x (g • x) ≤ 1200 := by
  have : Nonempty (VPlane k V) := flat_nonempty hV
  have : Nonempty (VPoint k V) := flat_nonempty (le_trans (by decide) hV)
  let M := motion (k := k) (V := V) I (Aux k W I R)
  exact uniform_displacement C flagPoint (surjective_flagPoint hV) affineGraph hi ha
    (M ⊥) (fun i => M i.val) (fun p => M p.val)
    (fun _ => motion_mono I _ bot_le) (fun e => motion_mono I _ (dir_le e.1 e.2))
    (motion_generate I _ hV) (fun p => motion_plane_action I R p hW) x hx

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral

variable {k V W : Type} [Field k] [Fintype k]
  [AddCommGroup V] [Module k V] [Fintype V]

theorem models_of_shared_price {F L : Type} [Field F] [Field L] [Infinite L] [Algebra F L]
    [Field W] [Fintype W] [Algebra k W] [Algebra k L] [Algebra W L]
    (hsync : Prices.SharedPrice L) (hq : 100 ≤ Fintype.card k) :
    HasModels F (flagPoint (K := k) (V := V)) Prod.fst Prod.fst (affineGraph (K := k) (V := W)) := by
  intro S _ _ _ P hp
  have hm : ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (x : S → Y),
      Comparison Y ∧ SpectralSpace F Y ∧ Represents F P x := by
    rcases hp with rfl | ⟨D, hp⟩
    · exact realize_zero F S
    · exact realize (spectralComparison F) hp
  obtain ⟨Y, _, _, x, C, hY, hr⟩ := hm
  have hs := hY.extend_field L
  have he := (bounded_forms L).extension hsync
  have hh : Saturation L Y :=
    saturation_of_controlled (controlled_of_probes (hs.variance_test C) he (wireProbe L) hs)
  have ht : Secants L Y := CollisionBound.secants (Saturation.collisions hh)
  exact ⟨⟨Y, C, x⟩, hr, Secants.projective ht C hq, Secants.affine ht C hq⟩

variable [AddCommGroup W] [Module k W] [Fintype W] {G J : Type} [Group G]
  (I R : J → Type) [∀ j, Fintype (I j)] [∀ j, Fintype (R j)]
  (M : PermSystem (Labels V I (Aux k W I R)) G)

def PermSystem.planes (p : VPlane k V) : Subgroup G := M.pull (motion I (Aux k W I R) p.val)

theorem PermSystem.rigid (hV : 2 ≤ Module.finrank k V) (hW : 4 < Module.finrank k W) :
    Rigid (hops (M.planes I R)) (flagPoint (K := k) (V := V)) Prod.fst
      Prod.fst (affineGraph (K := k) (V := W)) := by
  intro Y _ _ _ _ C hi ha x hx
  have : Nonempty (VPlane k V) := flat_nonempty hV
  have : Nonempty (VPoint k V) := flat_nonempty (le_trans (by decide) hV)
  let f := fun s : Submodule k V => M.pull (motion I (Aux k W I R) s)
  exact (uniform_displacement C flagPoint (surjective_flagPoint hV) affineGraph hi ha
    (f ⊥) (fun i => f i.val) (M.planes I R)
    (fun _ => M.pull_mono (motion_mono I _ bot_le))
    (fun e => M.pull_mono (motion_mono I _ (dir_le e.1 e.2)))
    (M.motion_generate I _ hV) (fun p => M.motion_plane_action I R p hW) x
    (fun p g hg => hx g (Set.mem_iUnion.mpr ⟨p, hg⟩))).2

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset
open scoped BigOperators Classical

variable {Y A B E : Type} [MetricSpace Y] [Fintype A] [Fintype B] [Fintype E]

def SharpIncidence (Y : Type) [MetricSpace Y] (q : ℕ) (p : E → A) (l : E → B) : Prop :=
  ∀ (x : A → Y) (y : B → Y) (o : Y), Bary x o →
    (1 - 1 / Real.sqrt q) * ((𝔼 a, dist o (x a) ^ 2) + (𝔼 b, dist o (y b) ^ 2)) ≤
      𝔼 e, dist (x (p e)) (y (l e)) ^ 2

private theorem uniform_expect [DecidableEq A] [Nonempty E] (p : E → A) {j : ℕ}
    (hp : ∀ a, #{i | p i = a} = j) (f : A → ℝ) : (𝔼 e, f (p e)) = 𝔼 a, f a := by
  have hc : (Fintype.card E : ℝ) = j * Fintype.card A := by
    simpa using uniform_sum p hp (fun _ => 1)
  have hj : (j : ℝ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hc
    exact (by positivity : (Fintype.card E : ℝ) ≠ 0) hc
  simp only [Fintype.expect_eq_sum_div_card, uniform_sum p hp f, hc, mul_div_mul_left _ _ hj]

private theorem sharp [DecidableEq A] [DecidableEq B] [Nonempty E]
    (C : Comparison Y) (p : E → A) (l : E → B) {j s n q : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hp : ∀ a, #{i | p i = a} = j) (hl : ∀ k, #{i | l i = k} = s) (hd : q * n ≤ j * s)
    (h : ∀ (x : A → Y) o, Bary x o → SecantBound p l x o n) : SharpIncidence Y q p l := by
  intro x y o ho
  rw [← uniform_expect p hp (fun a => dist o (x a) ^ 2),
    ← uniform_expect l hl (fun b => dist o (y b) ^ 2), ← expect_add_distrib]
  simp only [Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hr : 0 < Real.sqrt q := by positivity
  rw [show 1 - 1 / Real.sqrt q = (Real.sqrt q - 1) / Real.sqrt q by field_simp, div_mul_eq_mul_div,
    div_le_iff₀ hr, mul_comm _ (Real.sqrt q)]
  exact regular_incidence C p l x y o hs hp hl hd (h x o ho)

variable {F K : Type} [Field F] [Finite F] [Field K] [Fintype K]

private theorem common_field (hc : ringChar K = ringChar F) : Nonempty (Algebra K (AlgebraicClosure F)) := by
  let p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP K p := by unfold p; rw [← hc]; infer_instance
  let _ := ZMod.algebra K p
  let _ := ZMod.algebra (AlgebraicClosure F) p
  exact ⟨(IsAlgClosed.lift : K →ₐ[ZMod p] AlgebraicClosure F).toRingHom.toAlgebra⟩

private theorem secants_of_saving [CompleteSpace Y] (h : omega F < 9 / 4)
    (S : SpectralSpace F Y) (C : Comparison Y) : Secants (AlgebraicClosure F) Y := by
  let L := AlgebraicClosure F
  have hs := S.extend_field L
  have he := (bounded_forms L).extension (shared_of_saving h)
  have hh : Saturation L Y := saturation_of_controlled (controlled_of_probes (hs.variance_test C) he (wireProbe L) hs)
  have ht : Secants L Y := CollisionBound.secants (Saturation.collisions hh)
  exact @ht

theorem projective_of_saving [CompleteSpace Y] (h : omega F < 9 / 4)
    (S : SpectralSpace F Y) (C : Comparison Y) (hc : ringChar K = ringChar F)
    {V : Type} [AddCommGroup V] [Module K V] [Finite V] (hV : 2 ≤ Module.finrank K V) :
    SharpIncidence Y (Fintype.card K) (flagPoint (K := K) (V := V)) Prod.fst := by
  let _ := (common_field hc).some
  have : Nonempty (VPlane K V) := flat_nonempty hV
  have hs : Secants (AlgebraicClosure F) Y := secants_of_saving h S C
  refine sharp C flagPoint Prod.fst Fintype.card_pos (Nat.succ_pos _)
    projective_point_degree projective_plane_degree ?_ (Secants.projective_widths hs)
  rw [Nat.mul_comm (Fintype.card K)]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ _)

theorem affine_of_saving [CompleteSpace Y] (h : omega F < 9 / 4)
    (S : SpectralSpace F Y) (C : Comparison Y) (hc : ringChar K = ringChar F)
    {W : Type} [Field W] [Fintype W] [Algebra K W] :
    SharpIncidence Y (Fintype.card K) Prod.fst (affineGraph (K := K) (V := W)) := by
  let _ := (common_field hc).some
  let _ : Algebra W (AlgebraicClosure F) :=
    (IsAlgClosed.lift : W →ₐ[K] AlgebraicClosure F).toRingHom.toAlgebra
  have hs : Secants (AlgebraicClosure F) Y := secants_of_saving h S C
  refine sharp C Prod.fst affineGraph Fintype.card_pos Fintype.card_pos
    affine_point_degree affine_line_degree ?_ (Secants.affine_widths hs)
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped Classical

private theorem sizes (q v w m : ℕ) (hq : 2 ≤ q) (hm : 0 < m) (hv : m * (2 + w) ≤ v + w) :
    ∃ K : ℕ, ∀ h : ℕ, ∃ r c : ℕ, 0 < c ∧
      2 ^ h ≤ q ^ ((v + w) * r) * c ∧ q ^ ((v + w) * r) * c < 2 ^ (h + 1) ∧
      q ^ ((2 + w) * r) * c ≤ 2 ^ (h / m + K) := by
  let b := q ^ (v + w)
  have hb : 1 < b := one_lt_pow₀ (by omega) (by nlinarith)
  refine ⟨1 + Nat.clog 2 b, fun h => ?_⟩
  let n := 2 ^ h
  have hn : 0 < n := by unfold n; positivity
  let r := Nat.log b n
  let a := b ^ r
  let c := (n - 1) / a + 1
  have ha : 0 < a := by unfold a; positivity
  have heq : q ^ ((v + w) * r) = a := pow_mul _ _ _
  have hlo : a ≤ n := Nat.pow_log_le_self b hn.ne'
  have hhi : n < a * b := by
    rw [show a * b = b ^ (r + 1) by rw [pow_succ]]
    exact Nat.lt_pow_succ_log_self hb n
  have hc : c ≤ b := (Nat.div_lt_iff_lt_mul ha).mpr (by rw [mul_comm]; omega)
  have hc' : n - 1 < a * c := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul ha).mp (by unfold c; omega)
  have hc'' : a * c ≤ n - 1 + a := by
    unfold c
    rw [mul_add, mul_one, mul_comm a]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hsize : q ^ ((2 + w) * r) ≤ 2 ^ (h / m + 1) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hm.ne').mp
    rw [← pow_mul, ← pow_mul]
    calc
      q ^ ((2 + w) * r * m) = q ^ ((m * (2 + w)) * r) := by ring
      _ ≤ q ^ ((v + w) * r) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right r hv)
      _ ≤ 2 ^ h := heq.le.trans hlo
      _ ≤ 2 ^ ((h / m + 1) * m) := Nat.pow_le_pow_right (by decide)
        ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)).le
  refine ⟨r, c, Nat.succ_pos _, ?_, ?_, ?_⟩
  · rw [heq]; change n ≤ _; omega
  · rw [heq, pow_succ]; change _ < n * 2; omega
  · rw [← Nat.add_assoc, pow_add]
    exact Nat.mul_le_mul hsize (hc.trans (Nat.le_pow_clog (by decide) b))

variable {k V W : Type} [Field k] [Fintype k]
  [AddCommGroup V] [Module k V] [Fintype V] [AddCommGroup W] [Module k W] [Fintype W]

private theorem card_labels (I R : ℕ → Type) [∀ j, Fintype (I j)] [∀ j, Fintype (R j)] (j : ℕ) :
    Fintype.card (Labels V I (Aux k W I R) j) =
      (Fintype.card k) ^ ((Module.finrank k V + Module.finrank k W) * Fintype.card (I j)) *
        Fintype.card (R j) := by
  have : Finite (W →ₗ[k] I j → k) :=
    Finite.of_injective (fun f : W →ₗ[k] I j → k => (f : W → I j → k)) DFunLike.coe_injective
  let : Fintype (W →ₗ[k] I j → k) := Fintype.ofFinite _
  rw [← Nat.card_eq_fintype_card]
  unfold Labels Aux
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fun,
    Module.card_eq_pow_finrank (K := k) (V := V), Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := k) (V := W →ₗ[k] I j → k),
    Module.finrank_linearMap, Module.finrank_pi, Nat.card_eq_fintype_card]
  ring

theorem address_sizes (m : ℕ) (hm : 0 < m)
    (hv : m * (2 + Module.finrank k W) ≤ Module.finrank k V + Module.finrank k W) :
    ∃ (I R : ℕ → Type) (_ : ∀ h, Fintype (I h)) (_ : ∀ h, Fintype (R h))
      (_ : ∀ h, Nonempty (R h)) (K : ℕ), ∀ h,
      2 ^ h ≤ Fintype.card (Labels V I (Aux k W I R) h) ∧
      Fintype.card (Labels V I (Aux k W I R) h) < 2 ^ (h + 1) ∧
      ∀ P : VPlane k V, Fintype.card (Labels P.1 I (Aux k W I R) h) ≤ 2 ^ (h / m + K) := by
  obtain ⟨K, hK⟩ := sizes (Fintype.card k) _ _ m Fintype.one_lt_card hm hv
  choose r c hc hl hu hd using hK
  refine ⟨fun h => Fin (r h), fun h => Fin (c h), inferInstance, inferInstance,
    fun h => ⟨⟨0, hc h⟩⟩, K, fun h => ?_⟩
  simp only [card_labels, Fintype.card_fin]
  exact ⟨hl h, hu h, fun P => by rw [P.2]; exact hd h⟩

omit [Fintype k] [Fintype V] in

theorem plane_partition {J : Type} (I R : J → Type) (P : VPlane k V) :
    ∃ (D : Submodule k V) (f : ∀ j, Labels V I R j ≃ (I j → D) × Labels P.1 I R j),
      ∀ g ∈ motion I R P.1, ∀ j x, (f j (g j x)).1 = (f j x).1 := by
  obtain ⟨D, hD⟩ := P.1.exists_isCompl
  let e := (D.prodEquivOfIsCompl P.1 hD.symm).symm
  let f (j : J) : Labels V I R j ≃ (I j → D) × Labels P.1 I R j :=
    { toFun := fun x => (fun i => (e (x.1 i)).1, (fun i => (e (x.1 i)).2), x.2)
      invFun := fun y => (fun i => e.symm (y.1 i, y.2.1 i), y.2.2)
      left_inv := by intro x; simp
      right_inv := by intro y; simp }
  refine ⟨D, f, fun g hg j x => ?_⟩
  funext i
  change (e ((g j x).1 i)).1 = (e (x.1 i)).1
  have hz : (e ((g j x).1 i - x.1 i)).1 = 0 :=
    (Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero _ _ hD.symm).mpr (hg j x i)
  simpa only [map_sub, Prod.fst_sub, sub_eq_zero] using hz

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped Classical
open Coloring

variable {F k V W L : Type} [Field F]

private theorem make_routes [Field k] [Fintype k] [AddCommGroup V] [Module k V] [Fintype V]
    [AddCommGroup W] [Module k W] [Fintype W] {c : ℕ} (hf : Factors F c)
    (hmod : HasModels F (flagPoint (K := k) (V := V)) Prod.fst Prod.fst
      (affineGraph (K := k) (V := W))) (hV : 2 ≤ Module.finrank k V) (hW : 4 < Module.finrank k W)
    (m : ℕ) (hm : 0 < m) (hd : m * (2 + Module.finrank k W) ≤ Module.finrank k V + Module.finrank k W) :
    Nonempty (Routes F m) := by
  obtain ⟨I, R, _, _, _, K, hK⟩ := address_sizes m hm hd
  let X := Labels V I (Aux k W I R)
  let x (h : ℕ) := Fintype.equivFin (X h)
  let e (h : ℕ) : X h ↪ B (h + 1) := (x h).toEmbedding.trans (Fin.castLEEmb (hK h).2.1.le)
  let b (h : ℕ) : B h ↪ X h := (Fin.castLEEmb (hK h).1).trans (x h).symm.toEmbedding
  have hi (h : ℕ) (i : B h) : (e h (b h i)).val = i.val := by simp [e, b]
  have : Nonempty (VPlane k V) := flat_nonempty hV
  have : Nonempty (VPoint k V) := flat_nonempty (le_trans (by decide) hV)
  let M := Coloring.system F e hf
  let G := M.planes I R
  have gen : iSup G = ⊤ := M.motion_generate I _ hV
  obtain ⟨params⟩ := Rigid.parameters gen (M.rigid I R hV hW) hmod (Coloring.target F e)⁻¹
  refine ⟨⟨X, fun h => ⟨(hK h).1, (hK h).2.1⟩, e, b, hi, VPlane k V, G, params, K, ?_⟩⟩
  intro g hg h
  obtain ⟨P, hp⟩ := Set.mem_iUnion.mp (params.hop hg)
  obtain ⟨D, f, he⟩ := plane_partition I (Aux k W I R) P
  refine ⟨_, _, inferInstance, inferInstance, f h, (hK h).2.2 P, ?_⟩
  intro σ i
  let t := Function.update (fun j => (1 : Equiv.Perm (X j))) h σ
  have hh := he _ (hp t) h i
  change (f h (g.val h (t h) i)).1 = (f h i).1 at hh
  simpa [t] using hh

theorem routes_of_shared_price [Finite F]
    (hs : Prices.SharedPrice (AlgebraicClosure F))
    (m : ℕ) (hm : 0 < m) : Nonempty (Routes F m) := by
  let p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F _⟩
  let k := FiniteField.Extension F p 7
  have : CharP k p := charP_of_injective_algebraMap' F p
  let W := FiniteField.Extension k p 5
  let V := Fin (7 * m) → k
  let L := AlgebraicClosure F
  let : Algebra k L := (IsAlgClosed.lift : k →ₐ[F] L).toRingHom.toAlgebra
  let : Algebra W L := (IsAlgClosed.lift : W →ₐ[k] L).toRingHom.toAlgebra
  let : Fintype k := Fintype.ofFinite k
  let : Fintype W := Fintype.ofFinite W
  have hq : 100 ≤ Fintype.card k := by
    rw [Fintype.card_eq_nat_card, show Nat.card k = Nat.card F ^ 7 from
      FiniteField.natCard_extension F p 7]
    exact le_trans (show 100 ≤ 2 ^ 7 by decide) (Nat.pow_le_pow_left Finite.one_lt_card _)
  have hw : Module.finrank k W = 5 := FiniteField.finrank_extension k p 5
  have hv : Module.finrank k V = 7 * m := by simp [V]
  exact make_routes (V := V) (W := W) (Coloring.factors F) (models_of_shared_price hs hq)
    (by omega) (by omega) m hm (by rw [hv, hw]; omega)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {F : Type} [Field F] {h w k W m : ℕ}

private theorem key_net (F : Type) [Field F] (e : slots (word k) ↪ slots (word w)) :
    DNet F (word w) (word k) (key e) w := by
  classical
  let R : Set (slots (word w)) := Set.range e
  let _ : Fintype (↥(Rᶜ)) := Fintype.ofFinite _
  let b : Wire := word (Fintype.card ↥(Rᶜ))
  let z : slots b ≃ ↥(Rᶜ) := @Fintype.equivOfCardEq (slots b) ↥(Rᶜ) (slotsFintype b) _
    (by rw [card_slots]; exact wd_word _)
  let r : slots (.pair (word k) b) ≃ slots (word w) :=
    ((Equiv.ofInjective e e.injective).sumCongr z).trans (Equiv.Set.sumCompl R)
  have hw : wd (.pair (word k) b) = w := by
    exact (card_slots _).symm.trans ((@Fintype.card_congr _ _ (slotsFintype _) (slotsFintype _) r).trans
      ((card_slots _).trans (wd_word _)))
  have he : (fun x : Val (word w) => (reindex r x).1) = key e := by
    funext x
    apply (bits (word k)).injective
    funext i
    rw [key, Equiv.apply_symm_apply]
    exact bits_reindex r x (.inl i)
  rw [← he]
  exact ((DNet.fst F (word k) b).pre (rewire_reindex r)).mono hw.le

private theorem stable_unique {α : Type} {d : α → Val (word k)} {xs ys zs : List α}
    (hy : Radix.Stable d xs ys) (hz : Radix.Stable d xs zs) : ys = zs := by
  have h := hy.1.trans hz.1.symm
  have h₁ := hy.2.1
  have h₂ := hz.2.1
  have h₃ i := (hy.2.2 i).trans (hz.2.2 i).symm
  clear hy hz xs
  induction ys generalizing zs with
  | nil => exact h.symm.eq_nil.symm
  | cons y ys ih =>
    cases zs with
    | nil => simp at h
    | cons z zs =>
      have min₁ : d y ≤ d z := by
        rcases List.mem_cons.mp (h.mem_iff.mpr (List.mem_cons_self ..)) with eq | mem
        · exact eq ▸ le_rfl
        · exact (List.pairwise_cons.mp h₁).1 _ mem
      have min₂ : d z ≤ d y := by
        rcases List.mem_cons.mp (h.mem_iff.mp (List.mem_cons_self ..)) with eq | mem
        · exact eq ▸ le_rfl
        · exact (List.pairwise_cons.mp h₂).1 _ mem
      have eq := le_antisymm min₁ min₂
      have same : y = z := by
        have ht := h₃ (d z)
        simp [eq] at ht
        exact ht.1
      subst z
      congr 1
      apply ih h.cons_inv (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2
      intro i
      have he := h₃ i
      by_cases hj : d y = i <;> simpa [hj] using he

theorem sorting_bound (ht : Radix.Tag F h W m) (hu : 1 + h + 2 * w ≤ W) :
    SortingBound F h w ((4 * m + 3000000 * 2 ^ h * W : ℕ) : ℝ) := by
  constructor
  · obtain ⟨v, hv, hnet⟩ := Tagged.tag_shrink (b := word w) (Tagged.Batch.of_net ht 1)
      (by simp only [wd_word]; omega)
    refine ⟨v, ?_, ?_⟩
    · simpa only [power, mul_one] using (hnet.pre (.unit' _)).post (.unit' _)
    · simp only [wd_word, one_mul] at hv
      apply Nat.cast_le.mpr
      have hb : 2 ^ h * (h + 2 * w) ≤ 2 ^ h * W := Nat.mul_le_mul_left _ (by omega)
      have hc : 2 ^ h * (h + 2 * W) ≤ 2 ^ h * (3 * W) := Nat.mul_le_mul_left _ (by omega)
      linarith [Nat.zero_le (2 ^ h * W)]
  · intro k e
    have hw : k ≤ w := by simpa using Fintype.card_le_of_injective _ e.injective
    obtain ⟨f, ⟨v, hv, hnet⟩, hs⟩ := Radix.stable_net (key_net F e) (by simp only [wd_word]; omega) ht
    have he (x y : Val (tree h (word w))) :
        Radix.Stable (key e) (flatten h x) (flatten h y) ↔ f x = y :=
      ⟨fun hy => Tagged.flatten_inj h (stable_unique (hs x) hy), fun h => h ▸ hs x⟩
    refine ⟨v, ?_, ?_⟩
    · unfold stableTensor
      simp only [he]
      exact hnet
    · apply Nat.cast_le.mpr
      have hh : 2 ^ h * w ≤ 2 ^ h * W := Nat.mul_le_mul_left _ (by omega)
      linarith [Nat.zero_le (2 ^ h * W)]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

variable {F : Type} [Field F] [Finite F]

theorem wide_of_shared_price (hs : Prices.SharedPrice (AlgebraicClosure F)) : Radix.WideTag F := by
  apply Radix.wide_of_protocol
  apply Install.protocol_of_open
  apply Install.open_of_groups
  apply Transport.groups_of_local
  apply local_of_routes
  intro m hm
  obtain ⟨t⟩ := routes_of_shared_price (F := F) hs m hm
  obtain ⟨r⟩ := t.params.rig
  exact ⟨t, r, Rig.compatible t r⟩

theorem sorting_of_shared_price (hs : Prices.SharedPrice (AlgebraicClosure F)) :
    ∃ p : ℝ, 1 < p ∧ p < 2 ∧ Lookup.Sorting F p := by
  obtain ⟨p, hl, hu, h⟩ := Radix.short_of_wide (wide_of_shared_price hs)
  exact ⟨p, hl, hu, Lookup.sorting_of_tag hl.le h⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent

theorem Rectangle.dual_extension (F K : Type*) [Field F] [Field K] [Algebra F K]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : dual K a b = dual F a b := by
  unfold dual
  apply congrArg sSup
  ext c
  simp only [Set.mem_ofPred_eq]
  by_cases hc : c ∈ Set.Icc 0 (min a b)
  · rw [exponent_extension F K ha hb hc.1]
  · simp only [hc, false_and]

variable {F : Type} [Field F] [Finite F]

theorem shared_of_dual (h : 1 / 2 < Rectangle.dual F 1 1) :
    Prices.SharedPrice (AlgebraicClosure F) := by
  by_contra bad
  obtain ⟨hs, hr⟩ := contact_of_not_shared bad
  exact h.ne' (Rectangle.dual_square hr hs)

theorem wide_of_dual (h : 1 / 2 < Rectangle.dual F 1 1) : Radix.WideTag F :=
  Routing.wide_of_shared_price (shared_of_dual h)

theorem local_of_dual (h : 1 / 2 < Rectangle.dual F 1 1) (ℓ : ℕ) : Rounds.LocalLaw F ℓ :=
  Rounds.local_law (shared_of_dual h) ℓ

theorem local_of_saving (h : omega F < 9 / 4) (ℓ : ℕ) : Rounds.LocalLaw F ℓ :=
  Rounds.local_law (shared_of_saving h) ℓ

end OAI.LinearAlgebra.MatrixExponent
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent

variable {F : Type} [Field F] [Finite F]

theorem wide_of_saving (h : omega F < 9 / 4) : Radix.WideTag F :=
  Routing.wide_of_shared_price (shared_of_saving h)

theorem short_of_saving (h : omega F < 9 / 4) :
    ∃ p : ℝ, 1 < p ∧ p < 2 ∧ Lookup.ShortTag F p :=
  Radix.short_of_wide (wide_of_saving h)

theorem sorting_of_saving (h : omega F < 9 / 4) :
    ∃ p : ℝ, 1 < p ∧ p < 2 ∧ Lookup.Sorting F p :=
  Routing.sorting_of_shared_price (shared_of_saving h)

namespace Routing

omit [Finite F] in
private theorem SortingBound.mono {h w : ℕ} {a b : ℝ}
    (ha : SortingBound F h w a) (hab : a ≤ b) : SortingBound F h w b := by
  obtain ⟨⟨m, ht, hm⟩, h⟩ := ha
  refine ⟨⟨m, ht, hm.trans hab⟩, fun k e => ?_⟩
  obtain ⟨n, hs, hn⟩ := h k e
  exact ⟨n, hs, hn.trans hab⟩

theorem conditional_sorting (F : Type) [Field F] [Finite F] (hs : omega F < 9 / 4) :
    (∃ p : ℝ, 1 < p ∧ p < 2 ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ h w : ℕ, 1 ≤ h → w ≤ k * h → SortingBound F h w (C * (2 : ℝ) ^ h * (h : ℝ) ^ p)) ∧
    (∀ ζ : ℝ, 0 < ζ → ∃ A : ℕ, 1 < A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ h w : ℕ, 1 ≤ h → h ^ A ≤ w → SortingBound F h w (C * (2 : ℝ) ^ h * w * (h : ℝ) ^ ζ)) := by
  constructor
  · obtain ⟨p, hp, hp', C, ht⟩ := short_of_saving hs
    refine ⟨p, hp, hp', fun k => ?_⟩
    let K := 2 + 2 * k
    have hk : 1 ≤ K := by unfold K; omega
    refine ⟨(8*|C|+3000400) * K, by positivity, fun h w hh hw => ?_⟩
    obtain ⟨m, hm, hcost⟩ := ht h hh
    obtain ⟨n, hn, hb⟩ := Radix.widen hh le_rfl (show h ≤ K * h by nlinarith) hm
    have hW : 1 + h + 2 * w ≤ K * h := by unfold K; linarith
    have hN : n ≤ 2 * K * m + 100 * 2 ^ h * (K * h) := by
      refine Nat.le_of_mul_le_mul_right ?_ hh
      convert hb using 1
      ring
    have hn' : (n : ℝ) ≤ 2 * K * m + 100 * (2 : ℝ) ^ h * (K * h) := by exact_mod_cast hN
    have hh' : (h : ℝ) ≤ (h : ℝ) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh : 1 ≤ (h : ℝ)) hp.le
    have hcost' : (m : ℝ) ≤ |C| * (2 : ℝ) ^ h * (h : ℝ) ^ p := by
      refine hcost.trans ?_
      gcongr
      exact le_abs_self _
    refine (sorting_bound hn hW).mono ?_
    push_cast
    linarith only [hn', mul_le_mul_of_nonneg_left hcost' (Nat.cast_nonneg K),
      mul_le_mul_of_nonneg_left hh' (show 0 ≤ (K : ℝ) * (2 : ℝ) ^ h by positivity)]
  · intro ζ hζ
    obtain ⟨A, hA, C, ht⟩ := wide_of_saving hs ζ hζ
    refine ⟨A, hA, 16*|C|+12000000, by positivity, fun h w hh hw => ?_⟩
    have hl := (Nat.le_self_pow (by omega : A ≠ 0) h).trans hw
    obtain ⟨m, hm, hcost⟩ := ht h (4 * w) hh (by omega)
    refine (sorting_bound hm (by omega : 1 + h + 2 * w ≤ 4 * w)).mono ?_
    have hh' : 1 ≤ (h : ℝ) ^ ζ := Real.one_le_rpow (by exact_mod_cast hh) hζ.le
    have hcost' : (m : ℝ) ≤ |C| * (2 : ℝ) ^ h * (4 * w) * (h : ℝ) ^ ζ := by
      push_cast at hcost
      refine hcost.trans ?_
      gcongr
      exact le_abs_self _
    push_cast
    linarith only [hcost', mul_le_mul_of_nonneg_left hh' (show 0 ≤ (2 : ℝ) ^ h * w by positivity)]

end Routing
end OAI.LinearAlgebra.MatrixExponent
end
