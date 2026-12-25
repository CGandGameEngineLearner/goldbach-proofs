import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M10PktWorld
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.AdelicN
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met2
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.SecN
import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M03PoincareDescent
import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M04PoincareDescent
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.M04SecRam

/-!
SPDX-License-Identifier: Apache-2.0
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2

Port of ShaAV/Seed/Volume/{Arith,DetEstimate,Avoid,Probe,Factor,Bound,Setup,Height,Cost,Theory}
to supply Volume.Theory for BlockS3VolMajSpan.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.VolMod

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
open Finset Real Module

abbrev SFWFinite :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite
abbrev SFasum :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum

private lemma asum_winf' (r : ℝ) : SFasum (winf r) = r :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_winf r

private lemma asum_winf_v1 (r : ℝ) : asum (winf r) = r :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_winf r

/-! ## Arithmetic bounds (Volume.Arith) -/

lemma total_arith {U N D H r E l t : ℝ}
    (hu : 1 ≤ U) (hn : 0 ≤ N) (hd : 0 ≤ D) (hd' : D ≤ U * N)
    (hh : 1 ≤ H) (hr : 1 + r ≤ U) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hlog : log D ≤ U * (1 + t)) (he : E ≤ log D + l * U) :
    D * (log D + (H + r * H + E)) + N * E ≤
      N * (1000 * U ^ 2 * (H + l + t)) := by
  have u0 : 0 ≤ U := zero_le_one.trans hu
  have h0 : 0 ≤ H := zero_le_one.trans hh
  let W := H + l + t
  let B := U * W
  have w0 : 0 ≤ W := by unfold W; positivity
  have b0 : 0 ≤ B := by unfold B; positivity
  have e : E ≤ B := by
    unfold B W
    linarith only [he, hlog, mul_le_mul_of_nonneg_left hh u0]
  have m : H + r * H ≤ B := by
    rw [← one_add_mul]
    exact mul_le_mul hr (by unfold W; linarith) h0 u0
  have o : log D ≤ B := hlog.trans
    (mul_le_mul_of_nonneg_left (by unfold W; linarith) u0)
  calc
    _ ≤ D * (3 * B) + N * B := add_le_add
      (mul_le_mul_of_nonneg_left (by linarith only [o, m, e]) hd)
      (mul_le_mul_of_nonneg_left e hn)
    _ ≤ U * N * (3 * B) + U * N * B := add_le_add
      (mul_le_mul_of_nonneg_right hd' (by positivity))
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hn hu) b0)
    _ = N * (4 * U ^ 2 * W) := by unfold B; ring
    _ ≤ N * (1000 * U ^ 2 * W) := by gcongr; norm_num

private lemma sq_estimate (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  linarith only [sq_nonneg (a - b)]

lemma cost_arith {U H r y j k a t : ℝ}
    (hu : 1 ≤ U) (hh : 1 ≤ H) (hr : 1 + r ≤ U) (hy : 0 ≤ y)
    (hj : 0 ≤ j) (ha : 100 * (1 + k) ^ 2 ≤ a)
    (hjk : j ≤ U * (1 + t) + k) :
    100 * (1 + j) ^ 2 + 2 * (r * H + r * y + (a + 1) + j) ≤
      1000 * U ^ 2 * (a + H + y + t ^ 2) := by
  have u0 : U ≤ U ^ 2 := le_self_pow₀ hu (by decide)
  have h0 : 0 ≤ H := zero_le_one.trans hh
  have a0 : 0 ≤ a := le_trans (by positivity) ha
  let W := a + H + y + t ^ 2
  let B := U ^ 2 * W
  have w0 : 0 ≤ W := by unfold W; positivity
  have wb : W ≤ B := le_mul_of_one_le_left w0 (hu.trans u0)
  have e : r * H + r * y ≤ B := by
    rw [← mul_add]
    exact mul_le_mul ((by linarith : r ≤ U).trans u0)
      (by unfold W; linarith [sq_nonneg t]) (by positivity) (sq_nonneg _)
  have c : a + 1 ≤ B := le_trans (by unfold W; linarith [sq_nonneg t]) wb
  have q := calc
    (1 + j) ^ 2 ≤ (U * (1 + t) + (1 + k)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hjk]) _
    _ ≤ 2 * ((U * (1 + t)) ^ 2 + (1 + k) ^ 2) := sq_estimate ..
    _ ≤ 2 * (U ^ 2 * (2 * W) + B) := by
      rw [mul_pow]
      gcongr
      · unfold W
        linarith [sq_estimate 1 t]
      · linarith
    _ = 6 * B := by unfold B; ring
  rw [mul_assoc 1000]
  change _ ≤ 1000 * B
  linarith only [q, e, c, hj, sq_nonneg j]

/-! ## Determinant estimate (Volume.DetEstimate) -/

private lemma loss_eq (w : World) {x : ℝ} (hx : 0 < x) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.EC.World.loss w x =
      exp (winf (log x) w) := by
  cases w
  · exact (exp_log hx).symm
  · exact exp_zero.symm

lemma sum_estimate {ι : Type*} [Fintype ι] [Nonempty ι] (w : World) {t : ℝ}
    {f : ι → ℂ} (h : ∀ i, w.v (f i) ≤ exp t) :
    w.v (∑ i, f i) ≤ exp (winf (log (Fintype.card ι)) w + t) := by
  have := Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.EC.World.v_sum
    w univ f (exp_pos _).le fun i _ => h i
  rwa [card_univ, loss_eq _ (by positivity), ← exp_add] at this

lemma winf_mono {x y : ℝ} (h : x ≤ y) (w : World) : winf x w ≤ winf y w := by
  cases w
  · exact h
  · exact le_rfl

lemma det_estimate {ι : Type*} [Fintype ι] [DecidableEq ι] (w : World) {t : ι → ℝ}
    {A : Matrix ι ι ℂ} (h : ∀ i j, w.v (A i j) ≤ exp (t i)) :
    w.v A.det ≤ exp (winf (Fintype.card ι * log (Fintype.card ι)) w + ∑ i, t i) := by
  have hl : log (Fintype.card (Equiv.Perm ι)) ≤ Fintype.card ι * log (Fintype.card ι) := by
    rw [Fintype.card_perm, ← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow _)
  apply le_trans _ (exp_le_exp.mpr (add_le_add_left (winf_mono hl w) _))
  rw [Matrix.det_apply]
  apply sum_estimate
  intro σ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    simp only [hσ, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul,
      map_neg_eq_map, map_prod] <;>
    rw [← Equiv.sum_comp σ t, exp_sum] <;>
    exact prod_le_prod₀ (fun _ _ => w.v.nonneg _) (fun _ _ => h _ _)

/-! ## Quantitative avoidance and probe (Volume.Avoid & Volume.Probe) -/

private lemma avoid_event {ι Z B : Type*} [Fintype ι] [Fintype Z] [Fintype B]
    (h : Fintype.card Z < Fintype.card B) (i : Z → ι)
    (bad : Z → (ι → B) → Prop)
    (unique : ∀ z f g, bad z f → bad z g → (∀ j, j ≠ i z → f j = g j) → f = g) :
    ∃ f, ∀ z, ¬ bad z f := by
  classical
  by_contra! hbad
  choose z hz using hbad
  let φ : B × (ι → B) → Z × (ι → B) :=
    fun (b, f) => (z f, Function.update f (i (z f)) b)
  have inj : Function.Injective φ := by
    rintro ⟨b, f⟩ ⟨c, g⟩ heq
    simp only [φ, Prod.mk.injEq] at heq
    obtain ⟨he, hu⟩ := heq
    rw [← he] at hu
    refine Prod.ext ?_ (unique _ _ _ (hz f) (he.symm ▸ hz g) (fun j hj => ?_))
    · simpa only [Function.update_self] using congrFun hu (i (z f))
    · simpa only [Function.update_of_ne hj] using congrFun hu j
  haveI : Nonempty B := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt h)
  have hc := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, Fintype.card_prod] at hc
  exact (mul_lt_mul_of_pos_right h (Fintype.card_pos (α := ι → B))).not_ge hc

private lemma archSample (g : ℂ ≃+* ℂ) (n : ℕ) (hn : 0 < n) :
    ∃ t : Fin n → ℂ, (∀ i, t i ∈ alg ∧ (World.inf g).v (t i) ≤ 1) ∧
      ∀ i j, i ≠ j → 1 ≤ n * (World.inf g).v (t i - t j) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun i => (i.val : ℂ) / n, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact alg.div_mem (natCast_mem _ _) (natCast_mem _ _)
  · rw [map_div₀]
    change ‖g (i.val : ℂ)‖ / ‖g (n : ℂ)‖ ≤ 1
    rw [map_natCast, map_natCast, Complex.norm_natCast, Complex.norm_natCast]
    exact (div_le_one hn').mpr (by exact_mod_cast i.isLt.le)
  intro i j hne
  rw [← sub_div, ← Int.cast_natCast (R := ℂ) i.val, ← Int.cast_natCast (R := ℂ) j.val,
    ← Int.cast_sub, map_div₀]
  change 1 ≤ n * (‖g (((i.val : ℤ) - j.val : ℤ) : ℂ)‖ / ‖g (n : ℂ)‖)
  rw [map_natCast, Complex.norm_natCast, mul_div_cancel₀ _ hn'.ne', map_intCast, Complex.norm_intCast]
  exact_mod_cast (show (1 : ℤ) ≤ |(i.val : ℤ) - j.val| by rw [le_abs]; omega)

private lemma avoid_of_sample {ι Z : Type*} [Fintype ι] [Fintype Z] (w : World)
    (x : Z → ι → ℂ) (i : Z → ι) {n : ℕ} (hn : Fintype.card Z < n)
    (t : Fin n → ℂ) (ht : ∀ k, t k ∈ alg ∧ w.v (t k) ≤ 1)
    (sep : ∀ k l, k ≠ l →
      1 ≤ Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.EC.World.loss w n *
        w.v (t k - t l)) :
    ∃ a : ι → ℂ, (∀ j, a j ∈ alg ∧ w.v (a j) ≤ 1) ∧
      ∀ z, w.v (x z (i z)) ≤ exp (winf (log (2 * n)) w) * w.v (∑ j, a j * x z j) := by
  classical
  have hn' : 0 < n := (Nat.zero_le _).trans_lt hn
  let loss := Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.EC.World.loss w
  have loss_pos (r : ℝ) (hr : 0 < r) : 0 < loss r := by
    cases w
    · exact hr
    · exact zero_lt_one
  have en : exp (winf (log (2 * n)) w) = loss n * loss 2 := by
    cases w
    · exact (exp_log (by positivity : 0 < 2 * (n : ℝ))).trans (mul_comm ..)
    · exact exp_zero.trans (one_mul _).symm
  rw [en]
  let v (z) (f : ι → Fin n) := ∑ j, t (f j) * x z j
  let bad z f := loss n * loss 2 * w.v (v z f) < w.v (x z (i z))
  obtain ⟨f, hf⟩ := avoid_event (by simpa using hn) i bad (by
    intro z f g hf hg he
    funext j
    by_cases hj : j = i z
    · subst j
      by_contra hne
      have eq : v z f - v z g = (t (f (i z)) - t (g (i z))) * x z (i z) := by
        unfold v
        rw [← sum_sub_distrib, sum_eq_single (i z), sub_mul]
        · intro k _ hk
          rw [he k hk, sub_self]
        · simp
      have contra := calc
        w.v (x z (i z)) ≤ loss n * w.v (t (f (i z)) - t (g (i z))) * w.v (x z (i z)) :=
          le_mul_of_one_le_left (w.v.nonneg _) (sep _ _ hne)
        _ ≤ loss n * (loss 2 * max (w.v (v z f)) (w.v (v z g))) := by
          rw [mul_assoc, ← map_mul, ← eq]
          exact mul_le_mul_of_nonneg_left
            (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.EC.World.v_sub
              w _ _)
            (loss_pos _ (by positivity)).le
        _ < w.v (x z (i z)) := by
          rw [← mul_assoc]
          rcases max_choice (w.v (v z f)) (w.v (v z g)) with h | h <;> rw [h]
          · exact hf
          · exact hg
      exact lt_irrefl _ contra
    · exact he j hj)
  exact ⟨t ∘ f, fun j => ht _, fun z => le_of_not_gt (hf z)⟩

lemma avoid [Pads] {ι Z : Type*} [Fintype ι] [Fintype Z] (w : World)
    (x : Z → ι → ℂ) (i : Z → ι) :
    ∃ a : ι → ℂ, (∀ j, a j ∈ alg ∧ w.v (a j) ≤ 1) ∧
      ∀ z, w.v (x z (i z)) ≤
        exp (winf (log (2 * (Fintype.card Z + 1))) w) * w.v (∑ j, a j * x z j) := by
  rw [← Nat.cast_add_one]
  cases w with
  | inf g =>
    obtain ⟨_, ht, hs⟩ := archSample g (Fintype.card Z + 1) (Nat.succ_pos _)
    exact avoid_of_sample _ x i (Nat.lt_succ_self _) _ ht hs
  | @fin q e =>
    haveI : NumberField (⊥ : Amb) := Met.numberField_bot
    obtain ⟨_, _, h⟩ := SecRam.enlargeResidue ⊥ ∅
    obtain ⟨L, _, _, _, _, hr⟩ := h (Fintype.card Z + 1) (Nat.succ_pos _) q
    obtain ⟨_, ht, hs⟩ := SecRam.residueWide_mono (hr q (mem_insert_self ..)).2 (Tr.le_alg L) le_rfl e
    exact avoid_of_sample _ x i (Nat.lt_succ_self _) _ ht fun k l h => by
      change 1 ≤ (1 : ℝ) * _
      rw [one_mul]
      exact (hs k l h).ge

lemma probe [Pads] [SAV.MetricKit] (X : SAV.AV) [X.Standard] [X.Algebraic]
    {Z : Type*} [Fintype Z] (root : Z → X.pts) (n l : ℕ) (w : World) {L R : ℝ}
    (hL : log (Fintype.card X.ι) ≤ L) (hZ : log (2 * (Fintype.card Z + 1)) ≤ L)
    (hR : winf L w + l * log (X.slack.toFun w) ≤ R) :
    ∃ p ∈ sec X n l, (∀ x, X.toPV.Rat alg x → p x ∈ alg) ∧
      (∀ x, fee X n l w p x ≤ exp R) ∧
      ∀ z, exp (-R) ≤ fee X n l w p (root z) := by
  letI := X.add
  haveI : Nonempty X.ι := ⟨X.toPV.lead 0⟩
  let q (i : X.ι) (x : X.pts) := X.coord (n • x) i ^ l
  choose peak hp using fun z =>
    Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.exists_peak X.toPV w (n • root z)
  obtain ⟨a, ha, hl⟩ := avoid w (fun z i => q i (root z)) peak
  let p := ∑ i, a i • q i
  have ep x : p x = ∑ i, a i * q i x := Finset.sum_apply _ _ _
  have es : exp (l * log (X.slack.toFun w)) = (X.slack.toFun w) ^ l := by
    rw [exp_nat_mul, exp_log (zero_lt_one.trans_le (X.slack.one_le' _))]
  refine ⟨p, (sec X n l).sum_mem fun i _ => (sec X n l).smul_mem _ (SecRam.sec_coord X n l i),
    ?_, ?_, ?_⟩
  · intro x hx
    have hnx : X.toPV.Rat alg (n • x) := Met.Defined.rat_nsmul (Met.defined_alg X) n hx
    rw [ep]
    exact sum_mem fun i _ => mul_mem (ha i).1 (pow_mem (hnx i) _)
  · intro x
    have t := Adelic.AV.meter_pos X n l w x
    have hi (i) : w.v (a i * q i x) ≤
        exp (l * log (X.slack.toFun w) - log (meter X n l w x)) := by
      rw [map_mul]
      refine (mul_le_of_le_one_left (w.v.nonneg _) (ha i).2).trans ?_
      rw [exp_sub, exp_log t, es, le_div_iff₀' t]
      unfold meter q
      rw [map_pow, ← mul_pow]
      have hwc : X.weight w (n • x) * w.v (X.coord (n • x) i) ≤ X.slack.toFun w := by
        have h1 : w.v (X.coord (n • x) i) ≤ X.toPV.size w (n • x) :=
          Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.le_size X.toPV w _ i
        exact (mul_le_mul_of_nonneg_left h1 (Met.weight_pos X w _).le).trans (Met.weight_upper X w _)
      exact pow_le_pow_left₀ (mul_nonneg (Met.weight_pos X _ _).le (w.v.nonneg _)) hwc _
    have := sum_estimate w hi
    rw [← ep, ← add_sub_assoc, exp_sub, exp_log t, le_div_iff₀ t] at this
    exact this.trans (exp_le_exp.mpr
      ((add_le_add_left (winf_mono hL w) _).trans hR))
  · intro z
    let B := log (2 * (Fintype.card Z + 1))
    have h := mul_le_mul_of_nonneg_left (hl z) (Adelic.AV.meter_pos X n l w (root z)).le
    have low : exp (-(l * log (X.slack.toFun w))) ≤
        exp (winf B w) * fee X n l w p (root z) := by
      rw [fee, ep, ← mul_assoc, mul_comm _ (meter ..)]
      apply le_trans _ h
      rw [exp_neg, es, ← inv_pow]
      unfold meter q
      rw [map_pow, hp z, ← mul_pow]
      exact pow_le_pow_left₀
        (inv_nonneg.mpr (zero_lt_one.trans_le (X.slack.one_le' _)).le)
        (Met.weight_lower X w _) _
    rw [← div_le_iff₀' (exp_pos _), ← exp_sub] at low
    exact le_trans (exp_le_exp.mpr (by
      rw [sub_eq_add_neg, ← neg_add_rev]
      exact neg_le_neg ((add_le_add_left (winf_mono hZ w) _).trans hR))) low

/-! ## Determinant factorization and global bound (Volume.Factor & Volume.Bound) -/

section Factor

variable {X Z ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z]

private lemma sample_det {s : Set X} {v : X → ι → ℂ}
    (h : Submodule.span ℂ (v '' s) = ⊤) :
    ∃ f : ι → X, (∀ j, f j ∈ s) ∧ (Matrix.of fun i j => v (f j) i).det ≠ 0 := by
  obtain ⟨b, hb⟩ := Adelic.exists_basis_subset' (Pi.basisFun ℂ ι) h
  choose f hf hfb using hb
  refine ⟨f, hf, ?_⟩
  simp_rw [hfb]
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact b.linearIndependent

private lemma test_det {E : Submodule ℂ (X → ℂ)} {T : Set X} {v : ι → X → ℂ}
    (detect : ∀ g ∈ E, (∀ x ∈ T, g x = 0) → g = 0)
    (hv : ∀ j, v j ∈ E) (hli : LinearIndependent ℂ v) :
    ∃ row : ι → X, (∀ j, row j ∈ T) ∧ (Matrix.of fun i j => v j (row i)).det ≠ 0 := by
  suffices Submodule.span ℂ ((fun x i => v i x) '' T) = ⊤ by
    obtain ⟨row, hr, hd⟩ := sample_det this
    exact ⟨row, hr, by rw [← Matrix.det_transpose]; exact hd⟩
  by_contra h
  obtain ⟨c, hc, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let d (i) := c (Pi.single i 1)
  have eq (y) : c y = ∑ i, d i * y i := by
    conv_lhs =>
      rw [show y = ∑ i, y i • Pi.single i 1 by ext; simp [Pi.single_apply]]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have : ∀ i, d i = 0 := Fintype.linearIndependent_iff.mp hli _ (by
    apply detect _ (E.sum_mem fun i _ => E.smul_mem _ (hv i))
    intro x hx
    rw [Finset.sum_apply]
    exact (eq (fun i => v i x)).symm.trans (LinearMap.mem_ker.mp
      (hle (Submodule.subset_span ⟨x, hx, rfl⟩))))
  exact hc (LinearMap.ext fun y => by simp only [eq, this, zero_mul, sum_const_zero]; rfl)

def volume (row : ι ⊕ Z → X) (k : ι → X → ℂ) (v : Z → X → ℂ) : ℂ :=
  (Matrix.of fun i j => (Sum.elim k v j) (row i)).det

private def table (root : Z → X) (v : Z → X → ℂ) : Matrix Z Z ℂ :=
  Matrix.of fun i j => v j (root i)

private lemma join_li (root : Z → X) (k : ι → X → ℂ) (v : Z → X → ℂ)
    (hk : LinearIndependent ℂ k) (hk0 : ∀ i z, k i (root z) = 0)
    (hv : (table root v).det ≠ 0) : LinearIndependent ℂ (Sum.elim k v) := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit] at hv
  refine Fintype.linearIndependent_iff.mpr fun a ha => ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at ha
  have ha' : ∀ z, a (.inr z) = 0 := Fintype.linearIndependent_iff.mp hv _ (by
    ext z
    simpa [hk0, table, Matrix.col] using congrFun ha (root z))
  simp only [ha', zero_smul, sum_const_zero, add_zero] at ha
  exact Sum.forall.mpr ⟨Fintype.linearIndependent_iff.mp hk _ ha, ha'⟩

private lemma change (row : ι ⊕ Z → X) (root : Z → X) (k : ι → X → ℂ)
    (E : Submodule ℂ (X → ℂ))
    (kernel : ∀ g ∈ E, (∀ z, g (root z) = 0) → g ∈ Submodule.span ℂ (Set.range k))
    (v u : Z → X → ℂ) (hv : ∀ z, v z ∈ E) (hu : ∀ z, u z ∈ E)
    (hnd : (table root v).det ≠ 0) :
    volume row k u * (table root v).det = volume row k v * (table root u).det := by
  let D := (table root v)⁻¹ * table root u
  have he : table root v * D = table root u := by
    unfold D
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hnd), one_mul]
  have diff j : u j - ∑ i, D i j • v i ∈ Submodule.span ℂ (Set.range k) := by
    apply kernel _ (E.sub_mem (hu j) (E.sum_mem fun i _ => E.smul_mem _ (hv i)))
    intro z
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
    calc
      u j (root z) = (table root v * D) z j := by rw [he]; rfl
      _ = _ := sum_congr rfl fun i _ => mul_comm _ _
  choose c hc using fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (diff j)
  let C : Matrix ι Z ℂ := Matrix.of fun i j => c j i
  let M (f : Z → X → ℂ) : Matrix (ι ⊕ Z) (ι ⊕ Z) ℂ :=
    Matrix.of fun i j => (Sum.elim k f j) (row i)
  have mat : M u = M v * Matrix.fromBlocks 1 C 0 D := by
    ext i j
    rcases j with j | j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, M]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, M, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
    have := congrFun (sub_eq_iff_eq_add.mp (hc j).symm) (row i)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.trans (congrArg₂ (· + ·)
      (sum_congr rfl fun a _ => mul_comm ..) (sum_congr rfl fun a _ => mul_comm ..))
  change (M u).det * _ = (M v).det * _
  rw [mat, ← he, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    one_mul, Matrix.det_mul _ D]
  ring

private lemma table_prod (root : Z → X) (p : X → ℂ) (b : Z → X → ℂ) :
    (table root (fun z => p * b z)).det =
      (∏ z, p (root z)) * (table root b).det := by
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.diagonal_mul]
  rfl

lemma volume_factor (E : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ E]
    (T : Set X) (detect : ∀ g ∈ E, (∀ x ∈ T, g x = 0) → g = 0)
    (root : Z → X) (K B : Set (X → ℂ))
    (kernel : ∀ g, g ∈ Submodule.span ℂ K ↔ g ∈ E ∧ ∀ z, g (root z) = 0)
    (interp : Submodule.span ℂ ((fun g => g ∘ root) '' B) = ⊤)
    (p₀ : X → ℂ) (hp₀ : ∀ g ∈ B, p₀ * g ∈ E) (hne : ∀ z, p₀ (root z) ≠ 0) :
    ∃ (m : ℕ) (row : Fin m ⊕ Z → X) (k : Fin m → X → ℂ) (b : Z → X → ℂ),
      Fintype.card (Fin m ⊕ Z) ≤ finrank ℂ E ∧
      (∀ i, row i ∈ T) ∧ (∀ i, k i ∈ K) ∧ (∀ i, b i ∈ B) ∧
      volume row k (fun z => p₀ * b z) ≠ 0 ∧
      ∀ p : X → ℂ, (∀ g ∈ B, p * g ∈ E) →
        volume row k (fun z => p * b z) * (∏ z, p₀ (root z)) =
          volume row k (fun z => p₀ * b z) * (∏ z, p (root z)) := by
  let L := Submodule.span ℂ K
  have hL : L ≤ E := fun _ hg => ((kernel _).mp hg).1
  haveI := Submodule.finiteDimensional_of_le hL
  obtain ⟨a, ha⟩ := Adelic.subspace_basis_subset L rfl
  let m := finrank ℂ L
  let k := L.subtype ∘ a
  have hk : LinearIndependent ℂ k :=
    a.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hk0 (i) := ((kernel (k i)).mp (a i).property).2
  have hks : Submodule.span ℂ (Set.range k) = L := by
    rw [show Set.range k = _ from Set.range_comp _ _, ← Submodule.map_span,
      a.span_eq, Submodule.map_subtype_top]
  obtain ⟨b, hb, hbdet⟩ := sample_det interp
  change (table root b).det ≠ 0 at hbdet
  have he : (table root (fun z => p₀ * b z)).det ≠ 0 := by
    rw [table_prod]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => hne _) hbdet
  have li := join_li _ _ _ hk hk0 he
  have mem : ∀ i, Sum.elim k (fun z => p₀ * b z) i ∈ E
    | .inl i => hL (a i).property
    | .inr z => hp₀ _ (hb z)
  obtain ⟨row, ht, hd⟩ := test_det detect mem li
  refine ⟨m, row, k, b, ?_, ht, ha, hb, hd, ?_⟩
  · exact (show LinearIndependent ℂ (fun i => (⟨_, mem i⟩ : E)) from
      LinearIndependent.of_comp E.subtype li).fintype_card_le_finrank
  intro p hp
  have aux := change row root k E
    (fun g hg h0 => hks.symm ▸ (kernel _).mpr ⟨hg, h0⟩)
    _ _ (fun z => hp₀ _ (hb z)) (fun z => hp _ (hb z)) he
  rw [table_prod, table_prod, ← mul_assoc, ← mul_assoc] at aux
  exact mul_right_cancel₀ hbdet aux

end Factor

private lemma alg_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (h : ∀ i j, M i j ∈ alg) : M.det ∈ alg := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => zsmul_mem (prod_mem fun i _ => h _ i) _

private lemma global_bound {ι Z : Type*} [Fintype ι] [Nonempty ι] [Fintype Z]
    {D A : ℝ} (hD : (Fintype.card ι : ℝ) ≤ D) (hA : 0 ≤ A)
    (a : ι → World → ℝ) (b : Z → World → ℝ)
    (ha : ∀ i, SFWFinite (a i) ∧ SFasum (a i) ≤ A) (hb : ∀ z, SFWFinite (b z))
    {c : ℂ} (hc : c ∈ alg) (hne : c ≠ 0)
    (h : ∀ w : World, w.v c * exp (∑ z, b z w) ≤
      exp (winf (Fintype.card ι * log (Fintype.card ι)) w + ∑ i, a i w)) :
    ∑ z, SFasum (b z) ≤ D * (log D + A) := by
  have hin : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  let H : ℝ := Fintype.card ι * log (Fintype.card ι)
  calc
    _ = SFasum (fun w => log (w.v c) + ∑ z, b z w) := by
      rw [Met.asum_add', Met.asum_log_v' hc, zero_add,
        Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_sum]
    _ ≤ SFasum (fun w => winf H w + ∑ i, a i w) :=
      Met.asum_mono'
        ((Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite.log_v hc).add
          (.sum fun z _ => hb z))
        ((Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite.winf _).add (.sum fun i _ => (ha i).1)) (fun w => by
          rw [← exp_le_exp, exp_add, exp_log (w.v.pos hne)]
          exact h w)
    _ = H + ∑ i, SFasum (a i) := by
      rw [Met.asum_add',
        asum_winf_v1,
        Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_sum]
    _ ≤ H + ∑ _ : ι, A := by gcongr; exact (ha _).2
    _ = Fintype.card ι * (log (Fintype.card ι) + A) := by simp [H, mul_add]
    _ ≤ _ := mul_le_mul hD
      (add_le_add_left (log_le_log (by positivity) hD) _)
      (add_nonneg (log_nonneg hin) hA) (le_trans (by positivity) hD)

lemma volume_bound {X Z : Type*} [Fintype Z] [Nonempty Z]
    (E : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ E]
    {D A : ℝ} (hD : ↑(finrank ℂ E) ≤ D) (hA : 0 ≤ A)
    (T : Set X) (detect : ∀ g ∈ E, (∀ x ∈ T, g x = 0) → g = 0)
    (root : Z → X) (K B : Set (X → ℂ))
    (kernel : ∀ g, g ∈ Submodule.span ℂ K ↔ g ∈ E ∧ ∀ z, g (root z) = 0)
    (interp : Submodule.span ℂ ((fun g => g ∘ root) '' B) = ⊤)
    (a : X → World → ℝ) (b : Z → World → ℝ)
    (ha : ∀ x ∈ T, SFWFinite (a x) ∧ SFasum (a x) ≤ A) (hb : ∀ z, SFWFinite (b z))
    (upper : ∀ (w : World), ∀ g ∈ K, ∀ x ∈ T, g x ∈ alg ∧ w.v (g x) ≤ exp (a x w))
    (multiplier : ∀ (w : World), ∃ p : X → ℂ,
      (∀ g ∈ B, p * g ∈ E) ∧
      (∀ g ∈ B, ∀ x ∈ T, (p * g) x ∈ alg ∧ w.v ((p * g) x) ≤ exp (a x w)) ∧
      ∀ z, p (root z) ∈ alg ∧ exp (b z w) ≤ w.v (p (root z))) :
    ∑ z, SFasum (b z) ≤ D * (log D + A) := by
  classical
  let u := World.inf (RingEquiv.refl ℂ)
  obtain ⟨p₀, hp₀, hu₀, hl₀⟩ := multiplier u
  have nonzero z : p₀ (root z) ≠ 0 := by
    intro h
    exact ((exp_pos _).trans_le (hl₀ z).2).ne' (by rw [h, map_zero])
  obtain ⟨m, row, k, f, hdim, hr, hk, hf, hv, factor⟩ :=
    volume_factor E T detect root K B kernel interp p₀ hp₀ nonzero
  have hn : (∏ z, p₀ (root z)) ≠ 0 := prod_ne_zero_iff.mpr fun z _ => nonzero z
  let c := volume row k (fun z => p₀ * f z) / (∏ z, p₀ (root z))
  have hc : c ∈ alg := by
    refine alg.div_mem (alg_det _ ?_) (prod_mem fun z _ => (hl₀ z).1)
    rintro i (j | z)
    · exact (upper u _ (hk j) _ (hr i)).1
    · exact (hu₀ _ (hf z) _ (hr i)).1
  refine global_bound (le_trans (by exact_mod_cast hdim) hD) hA (a ∘ row) b
    (fun i => ha _ (hr i)) hb hc (div_ne_zero hv hn) ?_
  intro w
  obtain ⟨p, hp, hu, hl⟩ := multiplier w
  calc
    _ ≤ w.v c * w.v (∏ z, p (root z)) :=
      mul_le_mul_of_nonneg_left (by
        rw [exp_sum, map_prod]
        exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun z _ => (hl z).2))
        (w.v.nonneg _)
    _ = w.v (volume row k fun z => p * f z) := by
      rw [← map_mul]
      unfold c
      rw [div_mul_eq_mul_div, ← factor p hp, mul_div_cancel_right₀ _ hn]
    _ ≤ _ := det_estimate w (by
      rintro i (j | z)
      · exact (upper w _ (hk j) _ (hr i)).2
      · exact (hu _ (hf z) _ (hr i)).2)

/-! ## Setup, Height, Cost, and Theory (Volume.Setup, Height, Cost, Theory) -/

section Theory

variable [NNData]

structure Parameters (X : SAV.AV) where
  r : ℕ
  U : ℝ
  ci : CI.Bound X.toPV r
  hr : 1 + r ≤ U
  slack : SFasum (fun w => log (X.slack.toFun w)) ≤ U
  he : 4 * avE X ≤ U
  hg : SAV.AV.g X ≤ U
  coords : Fintype.card X.ι ≤ U
  dim (n l : ℕ) : 0 < n → 0 < l →
    (finrank ℂ (sec X n (l + l * r)) : ℝ) ≤ U * ((n ^ 2 * l : ℕ) : ℝ) ^ SAV.AV.g X

lemma Parameters.one_le {X : SAV.AV} (p : Parameters X) : 1 ≤ p.U :=
  le_trans (le_add_of_nonneg_right (by positivity)) p.hr

structure Data (X : SAV.AV) extends Parameters X where
  F : Amb
  [nfF : NumberField F]
  A : SAV.Action F X.pts
  K : Amb
  [nfK : NumberField K]
  le : F ≤ K
  modest : ActionH.Modest A
  smooth_iff (x) : A.Smooth x ↔ X.toPV.Rat alg x
  act : AutC → X.pts → X.pts
  act_eq (g : fixer F) : act g.val = A.act g
  n : ℕ
  l : ℕ
  H : ℝ
  f : Fin (SAV.AV.g X) → X.pts → ℂ
  hn : 0 < n
  hl : 0 < l
  hH : 1 ≤ H
  sp : sec X n l ≤ Submodule.span ℂ {g | SmallSec X n l act K H g}
  hf (i) : SmallSec X n l act K H (f i)
  tr : Transverse X.toPV (n ^ 2 * l) (fun i => geo X n l (f i))

instance instDataNfF {X : SAV.AV} (s : Data X) : NumberField s.F := s.nfF
instance instDataNfK {X : SAV.AV} (s : Data X) : NumberField s.K := s.nfK

namespace Data

variable {X : SAV.AV} (s : Data X)

def d : ℕ := s.n ^ 2 * s.l

def D : ℝ := s.U * (s.d : ℝ) ^ SAV.AV.g X

def B : Set (X.pts → ℂ) :=
  {g | SmallSec X s.n (s.l * s.r) s.act s.K (s.r * s.H) g}

lemma hd : 0 < s.d := mul_pos (pow_pos s.hn _) s.hl

lemma one_le_d : (1 : ℝ) ≤ s.d := by exact_mod_cast s.hd

lemma d_pow : (1 : ℝ) ≤ (s.d : ℝ) ^ SAV.AV.g X := one_le_pow₀ s.one_le_d

lemma U_pos : 0 < s.U := zero_lt_one.trans_le s.one_le

lemma U_le : s.U ≤ s.D := le_mul_of_one_le_right s.U_pos.le s.d_pow

lemma D_one : 1 ≤ s.D := s.one_le.trans s.U_le

lemma D_pos : 0 < s.D := s.U_pos.trans_le s.U_le

lemma log_D : log s.D ≤ s.U * (1 + log s.d) := by
  rw [D, log_mul s.U_pos.ne' (zero_lt_one.trans_le s.d_pow).ne',
    log_pow, mul_add, mul_one]
  exact add_le_add (log_le_self s.U_pos.le) (mul_le_mul_of_nonneg_right s.hg
    (log_nonneg s.one_le_d))

lemma sections (i) : s.f i ∈ sec X s.n s.l := (s.hf i).mem

lemma cov {l h f} (hf : SmallSec X s.n l s.act s.K h f)
    (g : fixer s.F) (hg : Fixes g.val s.K) (x : X.pts) :
    f (s.A.act g x) = g.val (f x) := by
  rw [← s.act_eq]
  exact hf.cov _ hg x

lemma alg_value {l h f} (hf : SmallSec X s.n l s.act s.K h f)
    {x} (hx : X.toPV.Rat alg x) : f x ∈ alg := by
  refine Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.mem_iff_fixed.mpr
    fun g hg => ?_
  let g' : fixer s.F := ⟨g, Tr.Fixes.mono hg (Tr.le_alg _)⟩
  change g'.val (f x) = f x
  rw [← s.cov hf g' (Tr.Fixes.mono hg (Tr.le_alg _)),
    Tr.Action.Smooth.alg ((s.smooth_iff x).mpr hx) g' hg]

lemma orbit {x} (hx : x ∈ zeros s.f) : ActionH.orbit s.A s.K x ⊆ zeros s.f := by
  rintro _ ⟨g, hg, rfl⟩ i
  rw [s.cov (s.hf i) g hg, hx i, map_zero]

lemma finite [X.Standard] : (zeros s.f).Finite :=
  SecRam.finite_sec s.ci s.hn s.hl s.sections s.tr

lemma smooth [X.Standard] {x} (hx : x ∈ zeros s.f) : s.A.Smooth x :=
  Tr.Action.Modest.smooth s.modest (s.finite.subset (s.orbit hx))

lemma rat [X.Standard] {x} (hx : x ∈ zeros s.f) : X.toPV.Rat alg x :=
  (s.smooth_iff x).mp (s.smooth hx)

lemma card [X.Standard] [CI.Theory] : (zeros s.f).ncard = avE X * s.d ^ SAV.AV.g X := by
  rw [← SecRam.zeros_geo X s.n s.l]
  exact CI.Theory.card X s.hd s.sections s.tr

lemma card_pos [X.Standard] [CI.Theory] : 0 < (zeros s.f).ncard := by
  rw [s.card]
  exact mul_pos (NNData.data X).e_pos (pow_pos s.hd _)

lemma nonempty [X.Standard] [CI.Theory] : (zeros s.f).Nonempty :=
  (Set.ncard_pos s.finite).mp s.card_pos

lemma card_le [X.Standard] [CI.Theory] : 4 * (zeros s.f).ncard ≤ s.D := by
  rw [s.card, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right s.he (by positivity)

lemma D_le [X.Standard] [CI.Theory] : s.D ≤ s.U * (zeros s.f).ncard := by
  rw [s.card, Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (NNData.data X).e_pos)) s.U_pos.le

lemma span_B [X.Standard] [SAV.MetricKit] [X.Algebraic] :
    sec X s.n (s.l * s.r) ≤ Submodule.span ℂ s.B :=
  SecRam.span_small_pow X s.sp s.r

lemma interp [X.Standard] [SAV.MetricKit] [X.Algebraic] :
    Submodule.span ℂ ((fun p (x : zeros s.f) => p x.val) '' s.B) = ⊤ :=
  SecRam.span_eval_sec s.ci s.hn s.hl s.sections s.tr (mul_comm ..).le s.span_B

private def error (w : World) : ℝ :=
  winf (log s.D) w + s.l * log (X.slack.toFun w)

private def row (x : X.pts) (w : World) : ℝ :=
  winf (s.H + s.r * s.H) w + s.error w -
    log (meter X s.n (s.l + s.l * s.r) w x)

private def low (x : X.pts) (w : World) : ℝ :=
  -s.error w - log (meter X s.n s.l w x)

private def vanishing : Set (X.pts → ℂ) :=
  {g | SmallSec X s.n (s.l + s.l * s.r) s.act s.K (s.H + s.r * s.H) g ∧
    ∀ x ∈ zeros s.f, g x = 0}

private lemma error_finite : SFWFinite s.error :=
  (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite.winf _).add (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite.const_mul (Met.slack_wFinite_log X.slack) _)

private lemma error_nonneg (w : World) : 0 ≤ s.error w := by
  refine add_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (X.slack.one_le' w)))
  cases w
  · exact log_nonneg s.D_one
  · exact le_rfl

private lemma error_le : SFasum s.error ≤ log s.D + s.l * s.U := by
  unfold error
  rw [Met.asum_add',
    asum_winf_v1,
    Met.asum_const_mul']
  exact add_le_add_right (mul_le_mul_of_nonneg_left s.slack (Nat.cast_nonneg _)) _

private lemma low_spec [X.Standard] [SAV.MetricKit] [X.Algebraic] {x : X.pts} (hx : x ∈ zeros s.f) :
    SFWFinite (s.low x) ∧ SFasum (s.low x) = s.d * X.height x - SFasum s.error := by
  refine ⟨s.error_finite.neg.sub (SecRam.wFinite_log_meter X _ _ (s.rat hx)), ?_⟩
  unfold low
  rw [Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_sub,
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_neg,
    SecRam.asum_log_meter X _ _ (s.rat hx), sub_neg_eq_add, add_comm, sub_eq_add_neg]
  rfl

private lemma kernel [X.Standard] [SAV.MetricKit] [X.Algebraic] (g : X.pts → ℂ) :
    g ∈ Submodule.span ℂ s.vanishing ↔
      g ∈ sec X s.n (s.l + s.l * s.r) ∧ ∀ z : zeros s.f, g z.val = 0 := by
  constructor
  · intro hg
    induction hg using Submodule.span_induction with
    | mem _ h => exact ⟨h.1.mem, fun z => h.2 _ z.property⟩
    | zero => exact ⟨zero_mem _, fun _ => rfl⟩
    | add _ _ _ _ hi hj =>
      exact ⟨add_mem hi.1 hj.1, fun z => by rw [Pi.add_apply, hi.2 z, hj.2 z, add_zero]⟩
    | smul _ _ _ hi =>
      exact ⟨Submodule.smul_mem _ _ hi.1, fun z => by rw [Pi.smul_apply, hi.2 z, smul_zero]⟩
  · rintro ⟨hg, hz⟩
    have hk : s.r * s.l ≤ s.l + s.l * s.r := by rw [mul_comm]; exact Nat.le_add_left ..
    refine SecRam.span_kernel_sec s.ci s.hn s.hl s.sections s.tr hk s.span_B ?_
      hg (fun x hx => hz ⟨x, hx⟩)
    exact fun i _ h => ⟨SecRam.smallSec_mul (s.hf i) h,
      fun x hx => by rw [Pi.mul_apply, hx i, zero_mul]⟩

private lemma row_spec [X.Standard] [SAV.MetricKit] [X.Algebraic] [SAV.TorusKit]
    {x : X.pts} (hx : letI := X.add; IsOfFinAddOrder x) :
    SFWFinite (s.row x) ∧ SFasum (s.row x) ≤ s.H + s.r * s.H + SFasum s.error := by
  have hx' := SecRam.alg_of_finOrder X hx
  refine ⟨((Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite.winf _).add s.error_finite).sub (SecRam.wFinite_log_meter X _ _ hx'), ?_⟩
  unfold row
  rw [Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_sub,
    Met.asum_add',
    asum_winf_v1,
    SecRam.asum_log_meter X _ _ hx', SecRam.height_tors X hx' hx,
    mul_zero, neg_zero, sub_zero]

private lemma upper [X.Standard] [SAV.MetricKit] [X.Algebraic] [SAV.TorusKit]
    (w : World) {g} (hg : g ∈ s.vanishing) {x} (hx : letI := X.add; IsOfFinAddOrder x) :
    g x ∈ alg ∧ w.v (g x) ≤ exp (s.row x w) :=
  ⟨s.alg_value hg.1 (SecRam.alg_of_finOrder X hx),
    (SecRam.fee_le_exp_iff X).mp ((hg.1.bound w x).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (s.error_nonneg w))))⟩

private lemma multiplier [Pads] [X.Standard] [SAV.MetricKit] [X.Algebraic] [SAV.TorusKit]
    [CI.Theory] [Fintype (zeros s.f)] (w : World) :
    letI := X.add
    ∃ p : X.pts → ℂ,
      (∀ g ∈ s.B, p * g ∈ sec X s.n (s.l + s.l * s.r)) ∧
      (∀ g ∈ s.B, ∀ x, IsOfFinAddOrder x →
        (p * g) x ∈ alg ∧ w.v ((p * g) x) ≤ exp (s.row x w)) ∧
      ∀ z : zeros s.f, p z ∈ alg ∧ exp (s.low z w) ≤ w.v (p z) := by
  letI := X.add
  haveI : Nonempty X.ι := ⟨X.toPV.lead 0⟩
  have hZ : 2 * (Fintype.card (zeros s.f) + 1) ≤ s.D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    linarith only [s.card_le, show (1 : ℝ) ≤ (zeros s.f).ncard by exact_mod_cast s.card_pos]
  obtain ⟨p, hp, ha, hu, hl⟩ := probe X (fun z : zeros s.f => z.val) s.n s.l w
    (log_le_log (by positivity) (s.coords.trans s.U_le))
    (log_le_log (by positivity) hZ) (le_refl (s.error w))
  refine ⟨p, fun _ h => SecRam.sec_mul X hp h.mem, ?_,
    fun z => ⟨ha _ (s.rat z.property), (SecRam.exp_le_fee_iff X).mp (hl z)⟩⟩
  intro g hg x hx
  have hx' := SecRam.alg_of_finOrder X hx
  refine ⟨mul_mem (ha x hx') (s.alg_value hg hx'), (SecRam.fee_le_exp_iff X).mp ?_⟩
  rw [SecRam.fee_mul, exp_add, mul_comm (exp _)]
  refine mul_le_mul (hu x) ((hg.bound w x).trans ?_)
    (Adelic.AV.fee_nonneg X ..) (exp_pos _).le
  exact exp_le_exp.mpr (winf_mono (le_add_of_nonneg_left (zero_le_one.trans s.hH)) w)

private lemma determinant [Pads] [X.Standard] [SAV.MetricKit] [X.Algebraic] [SAV.TorusKit]
    [CI.Theory] [Fintype (zeros s.f)] :
    ∑ z : zeros s.f, SFasum (s.low z) ≤
      s.D * (log s.D + (s.H + s.r * s.H + SFasum s.error)) := by
  letI := X.add
  haveI : Nonempty (zeros s.f) := s.nonempty.coe_sort
  have h0 : 0 ≤ s.H := zero_le_one.trans s.hH
  have he := Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_nonneg
    s.error_finite s.error_nonneg
  refine volume_bound (sec X s.n (s.l + s.l * s.r)) (s.dim _ _ s.hn s.hl) (by positivity)
    {x | IsOfFinAddOrder x} ?_ (fun z : zeros s.f => z.val)
    s.vanishing s.B s.kernel s.interp s.row _
    (fun _ hx => s.row_spec hx) (fun z => (s.low_spec z.property).1)
    (fun w _ hg _ hx => s.upper w hg hx) s.multiplier
  intro g hg hz
  have h := SecRam.dense_torsion' X ((Adelic.AV.mem_sec X).mp hg)
    (fun x hx => (SecRam.geo_eq_zero X ..).mpr (hz x hx))
  exact funext fun x => (SecRam.geo_eq_zero X ..).mp (congrFun h x)

lemma height [Pads] [X.Standard] [SAV.MetricKit] [X.Algebraic] [SAV.TorusKit] [CI.Theory] :
    (∑ x ∈ s.finite.toFinset, s.d * X.height x) ≤
      (zeros s.f).ncard * (1000 * s.U ^ 2 * (s.H + s.l + log s.d)) := by
  letI := s.finite.fintype
  rw [sum_subtype (p := (· ∈ zeros s.f)) _ (by simp)]
  have h := s.determinant
  simp_rw [fun z : zeros s.f => (s.low_spec z.property).2] at h
  rw [sum_sub_distrib, sum_const, card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, nsmul_eq_mul, sub_le_iff_le_add] at h
  exact h.trans (total_arith s.one_le (Nat.cast_nonneg _) s.D_pos.le s.D_le
    s.hH s.hr (Nat.cast_nonneg _) (log_nonneg s.one_le_d) s.log_D s.error_le)

private lemma span_subset {Y : Type*} {S T : Set Y} (h : S ⊆ T) {B : Set (Y → ℂ)}
    (hT : Submodule.span ℂ ((fun f (x : T) => f x.val) '' B) = ⊤) :
    Submodule.span ℂ ((fun f (x : S) => f x.val) '' B) = ⊤ := by
  let φ : (T → ℂ) →ₗ[ℂ] (S → ℂ) :=
    ⟨⟨fun f => f ∘ Set.inclusion h, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change Submodule.span ℂ ((φ ∘ fun f (x : T) => f x.val) '' B) = ⊤
  rw [Set.image_comp, ← Submodule.map_span, hT]
  exact top_unique fun g _ => ⟨Function.extend (Set.inclusion h) g 0, trivial,
    funext fun x => (Set.inclusion_injective h).extend_apply _ _ _⟩

private lemma field_rank [X.Standard] [CI.Theory] {x : X.pts} (hx : x ∈ zeros s.f)
    [NumberField (ActionH.field s.A s.K x)] :
    log (finrank ℚ (ActionH.field s.A s.K x)) ≤
      s.U * (1 + log s.d) + log (finrank ℚ s.K) := by
  have hk : 0 < (finrank ℚ s.K : ℝ) := Nat.cast_pos.mpr finrank_pos
  apply le_trans _ (add_le_add_left s.log_D _)
  rw [← log_mul s.D_pos.ne' hk.ne']
  apply log_le_log (Nat.cast_pos.mpr finrank_pos)
  rw [Tr.Action.Smooth.finrank_field (s.smooth hx) s.le, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ hk.le
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard (s.orbit hx) s.finite)).trans ?_
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1 : ℝ) ≤ 4)).trans s.card_le

private lemma field_rd [X.Standard] [SAV.MetricKit] [X.Algebraic]
    {x : X.pts} (hx : x ∈ zeros s.f) [NumberField (ActionH.field s.A s.K x)] :
    rdLog (ActionH.field s.A s.K x) ≤
      2 * (s.r * s.H + s.r * (s.d * X.height x) +
        (adelicCost s.K + 1) + log (finrank ℚ (ActionH.field s.A s.K x))) := by
  have hx' := s.rat hx
  have h := SecRam.orbit_discr_eval s.A s.le (s.smooth hx) s.B
    (span_subset (s.orbit hx) s.interp)
    (fun _ hf _ hg => s.cov hf _ hg x)
    ((Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.WFinite.winf
      (s.r * s.H)).sub (SecRam.wFinite_log_meter X s.n (s.l * s.r) hx'))
    (fun _ hf w => (SecRam.fee_le_exp_iff X).mp (hf.bound w x))
  rw [Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_sub,
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_winf,
    SecRam.asum_log_meter X _ _ hx', sub_neg_eq_add,
    ← mul_assoc (s.n ^ 2), Nat.cast_mul, mul_comm _ (s.r : ℝ), mul_assoc] at h
  exact h

lemma cost [X.Standard] [SAV.MetricKit] [X.Algebraic] [CI.Theory]
    {x : X.pts} (hx : x ∈ zeros s.f) [NumberField (ActionH.field s.A s.K x)] :
    adelicCost (ActionH.field s.A s.K x) ≤
      1000 * s.U ^ 2 * (adelicCost s.K + s.H + s.d * X.height x + (log s.d) ^ 2) := by
  rw [adelicCost]
  refine (add_le_add_right (s.field_rd hx) _).trans ?_
  apply cost_arith s.one_le s.hH s.hr
    (mul_nonneg (Nat.cast_nonneg _) (Met.height_nonneg X (s.rat hx))) _ _ (s.field_rank hx)
  · exact log_nonneg (by exact_mod_cast (finrank_pos (R := ℚ) (M := ActionH.field s.A s.K x)))
  · exact le_add_of_nonneg_right
      (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.rdLog_nonneg _)

end Data

private lemma parameters [NNTheory] [CI.Theory] (X : SAV.AV) [X.Standard] :
    Nonempty (Parameters X) := by
  obtain ⟨r, _, hci⟩ := CI.Theory.bound X.toPV
  obtain ⟨C, _, hc⟩ := SecRam.finrank_sec_bounds X
  let t : Set ℝ := {(1 + r : ℝ), SFasum (fun w => Real.log (X.slack.toFun w)),
    (4 * avE X : ℝ), (SAV.AV.g X : ℝ), (Fintype.card X.ι : ℝ), C * (1 + r) ^ SAV.AV.g X}
  have ht : t.Finite := by simp [t]
  obtain ⟨U, hu⟩ := ht.bddAbove
  refine ⟨⟨r, U, hci, hu (by simp [t]), hu (by simp [t]), hu (by simp [t]),
    hu (by simp [t]), hu (by simp [t]), ?_⟩⟩
  intro n l hn hl
  apply (hc n (l + l * r) hn (by positivity)).2.trans
  rw [show n ^ 2 * (l + l * r) = (1 + r) * (n ^ 2 * l) by ring,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu (by simp [t])) (by positivity)

theorem volumeTheory_proof [NNTheory] [SAV.MetricKit] [SAV.TorusKit] [Pads] [CI.Theory] :
    Volume.Theory where
  exists_bound X _ _ := by
    obtain ⟨p⟩ := parameters X
    refine ⟨1000 * p.U ^ 2,
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ p.one_le), ?_⟩
    intro F nfF A K nfK le modest smooth act act_eq n l H f hn hl hH sp hf tr
    let s : Data X :=
      ⟨p, F, A, K, le, modest, smooth, act, act_eq, n, l, H, f, hn, hl, hH, sp, hf, tr⟩
    exact ⟨s.finite, s.nonempty, s.card, fun hx => s.orbit hx, fun hx => s.smooth hx,
      fun hx => s.rat hx, s.height, fun hx _ => s.cost hx⟩

end Theory

end Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.VolMod
