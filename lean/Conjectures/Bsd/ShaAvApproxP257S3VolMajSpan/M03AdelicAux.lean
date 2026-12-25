import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.PlaceApprox
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.AdelicN
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met2

/-!
SPDX-License-Identifier: Apache-2.0
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2

Port of ShaFiniteness/Adelic/{Small,Discriminant,Round,World,Entropy,Conjugate},
ShaFiniteness/Section/Descent (archLift), and ShaAV/Seed/Trace.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.AdelicAux

open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
open Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits
open Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.EC
open Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic
open Real Module Filter NumberField


/-! ## Small spanning algebraic integers (Adelic.Small) -/

theorem round_integer {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ y : K, IsIntegral ℤ y ∧ ∀ σ : Arch K, ‖σ (y - x)‖ ≤ exp (adelicCost K) := by
  let b : Place K → K := fun
    | .arch _ => x
    | .fin _ => 0
  have hb : ∀ᶠ v in cofinite, b v = 0 :=
    (cofinite_place _).mpr (Eventually.of_forall fun _ => rfl)
  have hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w := by
    rintro (σ | v) (τ | w) h
    · rfl
    · exact (Divisor.arch_fin_ne _ _ h).elim
    · exact (Divisor.arch_fin_ne _ _ h.symm).elim
    · rfl
  obtain ⟨y, -, hy⟩ := Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.placeApprox
    (Divisor.arch (adelicCost K)) (by simp) b hb hb'
  refine ⟨y, ?_, fun σ => hy (.arch σ)⟩
  exact integral_of_fin fun p v => by
    have h := hy (.fin ⟨p, v⟩)
    change ‖v (y - 0)‖ ≤ exp ((Divisor.arch (adelicCost K)) (.fin ⟨p, v⟩)) at h
    simpa [Divisor.arch_fin] using h

theorem small_span (K : Type) [Field K] [NumberField K] :
    Submodule.span ℚ {x : K | (Divisor.arch (adelicCost K + 1)).Cost x} = ⊤ := by
  let B := exp (adelicCost K)
  have hB : 0 < B := exp_pos _
  let V := Submodule.span ℚ {x : K | (Divisor.arch (adelicCost K + 1)).Cost x}
  have mem (n : ℕ) (x : K) (hi : IsIntegral ℤ x)
      (hx : ∀ σ : Arch K, ‖σ x‖ ≤ B * ((5 + n) / 2)) : x ∈ V := by
    induction n generalizing x with
    | zero =>
      apply Submodule.subset_span
      refine Divisor.cost_arch.mpr ⟨hi, fun σ => (hx σ).trans ?_⟩
      rw [exp_add]
      refine mul_le_mul_of_nonneg_left ?_ hB.le
      push_cast
      linarith [quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)]
    | succ n ih =>
      obtain ⟨y, hy, h⟩ := round_integer (x / 2)
      have step (z : K) (hz : IsIntegral ℤ z)
          (h : ∀ σ : Arch K, ‖σ (z - x / 2)‖ ≤ B) : z ∈ V := by
        refine ih z hz (fun σ => ?_)
        nth_rw 1 [← sub_add_cancel z (x / 2)]
        rw [map_add]
        apply (norm_add_le ..).trans
        conv_lhs => rhs; rw [map_div₀, map_ofNat, norm_div, Complex.norm_ofNat]
        specialize hx σ
        push_cast at hx
        linarith [h σ, mul_nonneg hB.le (Nat.cast_nonneg (α := ℝ) n)]
      rw [← sub_add_cancel x y]
      refine V.add_mem (step _ (hi.sub hy) (fun σ => ?_)) (step y hy h)
      rw [show x - y - x / 2 = -(y - x / 2) by ring, map_neg, norm_neg]
      exact h σ
  change V = ⊤
  apply top_unique
  rw [← (integralBasis K).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨M, hM⟩ := Finite.exists_le (fun σ : Arch K => ‖σ (integralBasis K i)‖)
  obtain ⟨n, hn⟩ := exists_nat_gt (M * 2 / B)
  refine mem n _ ?_ (fun σ => (hM σ).trans ?_)
  · rw [integralBasis_apply]
    exact (RingOfIntegers.basis K i).prop
  · linarith [(div_lt_iff₀ hB).mp hn]

/-! ## Root discriminant via projective height (Adelic.Discriminant & World) -/

private theorem det_fin_bound {K : Type} [Field K] [NumberField K]
    (p : Nat.Primes) (b : Basis (PadTrace.Index K) ℚ K)
    (D : Divisor K) (h : ∀ i, D.Cost (b i)) :
    log ‖((integralBasis K).det b : Cp p)‖ ≤ ∑ v, D (.fin ⟨p, v⟩) := by
  obtain ⟨x, -, hx, hxv⟩ :=
    Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.OAI.NumberTheory.RankCircuits.AdFrame.realizes (-D) p
  have hi (i : PadTrace.Index K) (v : FinEmb K p) : ‖v (x * b i)‖ ≤ 1 := by
    rw [map_mul, norm_mul, hxv, Divisor.neg_apply]
    calc
      _ ≤ _ * exp (D (.fin ⟨p, v⟩)) :=
        mul_le_mul_of_nonneg_left (h i (.fin ⟨p, v⟩)) (exp_pos _).le
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have det_le : ‖(((integralBasis K).toMatrix (x • (b : PadTrace.Index K → K))).det : Cp p)‖ ≤ 1 :=
    PadTrace.det_le _ (fun i j => PadTrace.coord_le (hi j) i)
  rw [Basis.toMatrix_smul, Matrix.det_mul, ← Algebra.norm_eq_matrix_det,
    ← Basis.det_apply, Rat.cast_mul, norm_mul] at det_le
  have t := log_nonpos (by positivity) det_le
  have hn : Algebra.norm ℚ x ≠ 0 := by simpa using hx
  rw [log_mul, ← sum_log_norm_embeddings] at t
  · simp only [hxv, Divisor.neg_apply, log_exp, Finset.sum_neg_distrib] at t
    convert neg_add_nonpos_iff.mp t using 1; exact Finset.sum_congr (by congr! 1) fun _ _ => rfl
  · simpa using hn
  · simpa using ((integralBasis K).isUnit_det b).ne_zero

private theorem det_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (a : ι → ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ exp (a j)) :
    ‖M.det‖ ≤ (Fintype.card ι : ℝ) ^ (Fintype.card ι) * exp (∑ j, a j) := by
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, exp (∑ j, a j) := by
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum
      intro σ _
      have unit (u : ℤˣ) (z : ℂ) : ‖u • z‖ = ‖z‖ := by
        rcases Int.units_eq_one_or u with h | h <;> simp [h]
      rw [unit, norm_prod, exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h ..)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact_mod_cast Nat.factorial_le_pow _

private theorem det_arch_bound {K : Type} [Field K] [NumberField K]
    (b : Basis (PadTrace.Index K) ℚ K)
    (D : Divisor K) (h : ∀ i, D.Cost (b i)) :
    2 * log |((integralBasis K).det b : ℝ)| + log |(discr K : ℝ)| ≤
      2 * ((finrank ℚ K : ℝ) * log (finrank ℚ K) + ∑ σ, D (.arch σ)) := by
  let e : PadTrace.Index K ≃ Arch K :=
    Fintype.equivOfCardEq (by rw [← finrank_eq_card_basis b, Embeddings.card])
  let M := Algebra.embeddingsMatrixReindex ℚ ℂ b (e.trans (RingHom.equivRatAlgHom _ _))
  have hd := det_complex M (fun j => D (.arch (e j))) (fun i j => h i (.arch (e j)))
  rw [← finrank_eq_card_basis b, e.sum_comp (fun σ => D (.arch σ))] at hd
  have hdp : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  have heq : M.det ^ 2 = (((integralBasis K).det b : ℂ)) ^ 2 * (discr K : ℂ) := by
    have t := Algebra.discr_of_matrix_vecMul (integralBasis K) ((integralBasis K).toMatrix b)
    rw [Basis.toMatrix_map_vecMul, ← coe_discr, ← Basis.det_apply] at t
    unfold M
    rw [← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two, t]
    simp
  have exp_two_mul (x : ℝ) : exp (2 * x) = exp x ^ 2 := by rw [two_mul, exp_add, sq]
  apply exp_le_exp.mp
  rw [exp_add, exp_log, exp_two_mul, exp_log, exp_two_mul, exp_add, exp_nat_mul, exp_log hdp]
  · have hn := congrArg (fun z => ‖z‖) heq
    change ‖M.det ^ 2‖ = ‖_ * _‖ at hn
    rw [norm_pow, norm_mul, norm_pow, Complex.norm_ratCast, Complex.norm_intCast] at hn
    rw [← hn]
    exact pow_le_pow_left₀ (norm_nonneg _) hd _
  · exact abs_pos.mpr (by exact_mod_cast ((integralBasis K).isUnit_det b).ne_zero)
  · exact abs_pos.mpr (by exact_mod_cast discr_ne_zero K)

theorem discr_tuple {K : Type} [Field K] [NumberField K]
    (D : Divisor K) (h : Submodule.span ℚ {x | D.Cost x} = ⊤) :
    rdLog K ≤ 2 * (D.deg + log (finrank ℚ K)) := by
  obtain ⟨b, hb⟩ := Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic.exists_basis_subset' (integralBasis K) h
  have ht : (∑ᶠ p : Nat.Primes, log ‖((integralBasis K).det b : Cp p)‖) ≤
      ∑ᶠ p : Nat.Primes, ∑ v, D (.fin ⟨p, v⟩) := by
    have hf : ∀ᶠ p in cofinite, (∑ v, D (.fin ⟨p, v⟩)) = 0 := by
      have hs := D.cofinite
      rw [cofinite_place, cofinite_finPlace] at hs
      filter_upwards [hs] with p hp
      exact Finset.sum_eq_zero fun v _ => hp v
    exact finsum_le_finsum (cofinite_rat_log _) hf (fun p => det_fin_bound p b D hb)
  rw [rdLog, Divisor.deg_def, psum_split D.cofinite]
  have hr : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  rw [div_le_iff₀ hr, mul_assoc, add_mul, div_mul_cancel₀ _ hr.ne']
  have hda := det_arch_bound b D hb
  have hrp := rat_product_formula ((integralBasis K).det b)
  have h1 : log |(discr K : ℝ)| ≤
      2 * (∑ σ, D (.arch σ) + ∑ᶠ p : Nat.Primes, log ‖((integralBasis K).det b : Cp p)‖ +
        log (finrank ℚ K : ℝ) * (finrank ℚ K : ℝ)) := by
    rw [mul_comm (log (finrank ℚ K : ℝ))]
    linarith only [hda, hrp]
  apply le_trans h1
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply add_le_add _ le_rfl
  apply add_le_add
  · exact le_of_eq (Finset.sum_congr (by congr! 1) fun _ _ => rfl)
  · exact ht.trans_eq (finsum_congr fun p => Finset.sum_congr (by congr! 1) fun _ _ => rfl)

theorem discr_bound (K : Amb) [NumberField K] (f : World → ℝ) (hf : WFinite f)
    (h : Submodule.span ℚ {x : K | ∀ w : World, w.v x ≤ exp (f w)} = ⊤) :
    rdLog K ≤ 2 * (asum f + log (finrank ℚ K)) := by
  obtain ⟨b, hb⟩ := Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic.exists_basis_subset' (finBasis ℚ K) h
  haveI : NeZero (finrank ℚ K) := ⟨finrank_pos.ne'⟩
  let D := Finset.univ.sup' Finset.univ_nonempty (fun i => Divisor.prin (b i))
  have hD : Submodule.span ℚ {x | D.Cost x} = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact (Divisor.cost_prin _).mono (Finset.le_sup' (fun i => Divisor.prin (b i)) (Finset.mem_univ i))
  apply (discr_tuple D hD).trans
  gcongr
  rw [Divisor.deg_def, ← asum_spec K _ D.cofinite]
  apply asum_mono (WFinite.place D.cofinite) hf
  intro w
  change (Divisor.eval (place K w)) D ≤ f w
  dsimp only [D]
  rw [Finset.apply_sup'_eq_sup'_comp _ (Divisor.eval (place K w)) (fun _ _ => rfl),
    Finset.sup'_le_iff]
  intro i _
  apply (log_le_iff_le_exp ((place K w).abs.pos (b.ne_zero i))).mpr
  rw [place_abs]
  exact hb i w

/-! ## Scaling to a real-valued budget (Adelic.Round & World) -/

theorem exists_budget_divisor {K : Type} [Field K] [NumberField K]
    (f : Place K → ℝ)
    (hf : ∀ᶠ v in cofinite, f v = 0)
    (hc : ∀ v w : Place K, v.abs = w.abs → f v = f w)
    (S : Finset Nat.Primes)
    (hr : ∀ p ∉ S, ∀ e : FinEmb K p, ∃ x : K, ‖e x‖ = exp (f (.fin ⟨p, e⟩))) :
    ∃ D : Divisor K, (∀ v, f v ≤ D v) ∧ D.deg ≤ psum f + ∑ p ∈ S, log p.val := by
  let R (p : Nat.Primes) (t : ℝ) : ℝ :=
    if p ∈ S then (⌈t / log p.val⌉ : ℤ) * log p.val else t
  let g : Place K → ℝ := fun
    | .arch σ => f (.arch σ)
    | .fin ⟨p, e⟩ => R p (f (.fin ⟨p, e⟩))
  have hp (p : Nat.Primes) : 0 < log p.val := log_pos (by exact_mod_cast p.property.one_lt)
  have hg : ∀ᶠ v in cofinite, g v = 0 := by
    filter_upwards [hf] with v hv
    rcases v with σ | ⟨p, e⟩
    · exact hv
    · simp [g, R, hv]
  have hgc : ∀ {v w : Place K}, v.abs = w.abs → g v = g w := by
    rintro (σ | ⟨p, e⟩) (τ | ⟨q, d⟩) h
    · exact hc _ _ h
    · exact (Divisor.arch_fin_ne _ _ h).elim
    · exact (Divisor.arch_fin_ne _ _ h.symm).elim
    · have he : p = q := FinPlace.prime_eq (v := ⟨p, e⟩) (w := ⟨q, d⟩) (by
        rw [show FinPlace.av ⟨p, e⟩ = FinPlace.av ⟨q, d⟩ from h]; exact fun _ _ => Iff.rfl)
      subst q
      exact congrArg (R p) (hc _ _ h)
  have hgr : ∀ v : FinPlace K, ∃ x : K, ‖v.2 x‖ = exp (g (.fin v)) := by
    rintro ⟨p, e⟩
    by_cases h : p ∈ S
    · let z := ⌈f (.fin ⟨p, e⟩) / log p.val⌉
      refine ⟨(p.val : K)⁻¹ ^ z, ?_⟩
      simp only [g, R, ite_eq_left h]
      rw [map_zpow₀, map_inv₀, map_natCast, norm_zpow, norm_inv, cp_norm_p, inv_inv,
        ← log_zpow, exp_log (zpow_pos (Nat.cast_pos.mpr p.property.pos) _)]
    · simpa only [g, R, ite_eq_right h] using hr p h e
  refine ⟨⟨g, hg, hgc, hgr⟩, ?_, ?_⟩
  · rintro (σ | ⟨p, e⟩)
    · exact le_rfl
    · simp only [g, R]
      split
      · exact (div_le_iff₀ (hp p)).mp (Int.le_ceil _)
      · exact le_rfl
  · let M := Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic.modulus K S (fun _ => 1)
    have he : psum M = ∑ p ∈ S, log p.val := by
      simp [← Divisor.deg_def, M, Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic.modulus_deg]
    rw [← he, ← psum_add hf M.cofinite]
    apply psum_mono hg
    · filter_upwards [hf, M.cofinite] with v hv hv'
      simp [hv, hv']
    rintro (σ | ⟨p, e⟩)
    · simp [g, M, Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic.modulus_arch]
    · simp [g, R, M, Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic.modulus_fin]
      split
      · have h := mul_le_mul_of_nonneg_right
          (Int.ceil_lt_add_one (f (.fin ⟨p, e⟩) / log p.val)).le (hp p).le
        rw [add_mul, div_mul_cancel₀ _ (hp p).ne', one_mul] at h
        exact h
      · simp

theorem exists_budget_scaling {K : Type} [Field K] [NumberField K]
    (f : Place K → ℝ)
    (hf : ∀ᶠ v in cofinite, f v = 0)
    (hc : ∀ v w : Place K, v.abs = w.abs → f v = f w)
    (S : Finset Nat.Primes)
    (hr : ∀ p ∉ S, ∀ e : FinEmb K p, ∃ x : K, ‖e x‖ = exp (f (.fin ⟨p, e⟩))) :
    ∃ x : K, x ≠ 0 ∧
      (∀ p (e : FinEmb K p), ‖e x‖ * exp (f (.fin ⟨p, e⟩)) ≤ 1) ∧
      ∀ σ : Arch K, ‖σ x‖ * exp (f (.arch σ)) ≤
        exp (adelicCost K + psum f + ∑ p ∈ S, log p.val) := by
  obtain ⟨D, hD, hdeg⟩ := exists_budget_divisor f hf hc S hr
  let B := Divisor.arch (K := K) (adelicCost K + psum f + ∑ p ∈ S, log p.val)
  have hDB : adelicCost K ≤ (B - D).deg := by
    rw [Divisor.deg_sub,
      show B.deg = adelicCost K + psum f + ∑ p ∈ S, log p.val from Divisor.deg_arch _]
    linarith
  obtain ⟨x, hx, h⟩ := Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.placeApprox
    (B - D) hDB (fun _ => 0) (by simp) (by simp)
  simp only [sub_zero] at h
  have ht (v : Place K) : v.abs x * exp (f v) ≤ exp (B v) := by
    refine (mul_le_mul (h v) (exp_le_exp.mpr (hD v)) (exp_pos _).le (exp_pos _).le).trans ?_
    rw [← exp_add, Divisor.sub_apply, sub_add_cancel]
  refine ⟨x, hx, fun p e => ?_, fun σ => ht (.arch σ)⟩
  have h1 := ht (.fin ⟨p, e⟩)
  change ‖e x‖ * exp (f (.fin ⟨p, e⟩)) ≤ exp (B (.fin ⟨p, e⟩)) at h1
  rwa [show B.val (.fin ⟨p, e⟩) = 0 from Divisor.arch_fin _ ⟨p, e⟩, exp_zero] at h1

theorem exists_scaling (K : Amb) [NumberField K] (f : World → ℝ) (hf : WFinite f)
    (hc : ∀ w w', (place K w).abs = (place K w').abs → f w = f w')
    (S : Finset Nat.Primes)
    (hr : ∀ p ∉ S, ∀ e : ℂ ≃+* Cp p, ∃ x : K, ‖e x‖ = exp (f (.fin e))) :
    ∃ x : K, x ≠ 0 ∧ ∀ w : World, w.v x ≤
      exp (Conjectures.Bsd.ShaAvApproxBaseV1.winf (adelicCost K + asum f + ∑ p ∈ S, log p.val) w - f w) := by
  have hK : Over K f := fun _ _ h => hc _ _ (congrArg _ h)
  let g (v : Place K) := f (liftWorld v)
  have hgc : ∀ v w : Place K, v.abs = w.abs → g v = g w :=
    fun v w h => hc _ _ (by simpa only [place_liftWorld])
  have hgr : ∀ p ∉ S, ∀ e : FinEmb K p, ∃ x : K, ‖e x‖ = exp (g (.fin ⟨p, e⟩)) := by
    intro p hp e
    haveI : Countable K := (finBasis ℚ K).equivFun.injective.countable
    obtain ⟨d, hd⟩ := extend_pair_Cp K.val.toRingHom e
    have he : d.toRingHom.comp K.val.toRingHom = e := RingHom.ext hd
    subst e
    change ∃ x : K, ‖d x‖ = exp (f (liftWorld (place K (.fin d))))
    rw [hK.lift_place]
    exact hr _ hp d
  obtain ⟨x, hx, hfin, hinf⟩ := exists_budget_scaling g (hf.lift_cofinite hK) hgc S hgr
  refine ⟨x, hx, fun w => ?_⟩
  rw [asum_lift hf hK, ← hK.lift_place w, exp_sub, le_div_iff₀ (exp_pos _)]
  cases w with
  | inf e => exact hinf (e.toRingHom.comp K.val.toRingHom)
  | fin e =>
    change _ ≤ exp 0
    rw [exp_zero]
    exact hfin _ (e.toRingHom.comp K.val.toRingHom)

/-! ## Pigeonhole colength estimate (Adelic.Entropy) -/

theorem approx_int {p : Nat.Primes} (K : Amb) [NumberField K] (f : Pad p → ℂ)
    (hf : ∀ e, IsRep K e → f e ∈ K ⊔ padQ e)
    (hf' : ∀ e, IsRep K e → ‖e (f e)‖ ≤ 1)
    (r : ℝ) (hr : 0 < r) :
    ∃ x : 𝓞 K, ∀ e, IsRep K e → ‖e ((x : K) - f e)‖ < r := by
  have hac (v : AbsoluteValue K ℝ) :
      ∃ y : K, v y ≤ 1 ∧ ∀ e : Pad p, IsRep K e → padV K e = v →
        ‖e (y - f e)‖ < r := by
    by_cases hv : ∃ e : Pad p, IsRep K e ∧ padV K e = v
    · obtain ⟨e, he, rfl⟩ := hv
      obtain ⟨y, hy⟩ := Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic.padApprox K e (hf e he) (show 0 < min r 1 from lt_min hr zero_lt_one)
      refine ⟨y, ?_, fun d hd hdv => ?_⟩
      · change ‖e (y : ℂ)‖ ≤ 1
        rw [← sub_add_cancel (y : ℂ) (f e), map_add]
        exact (IsUltrametricDist.norm_add_le_max ..).trans
          (max_le ((lt_min_iff.mp hy).2.le) (hf' e he))
      · rw [hd.unique he hdv]
        exact (lt_min_iff.mp hy).1
    · exact ⟨0, by simp, fun e he hev => (hv ⟨e, he, hev⟩).elim⟩
  choose y hy hyv using hac
  obtain ⟨x, hx⟩ := weak_int (fun v : FinEmb K p => y (padAV v))
    (fun _ _ h => congrArg y h) (fun v => hy (padAV v)) (fun _ => r) (fun _ => hr)
  refine ⟨x, fun e he => ?_⟩
  rw [← sub_add_sub_cancel _ (y (padV K e) : ℂ) (f e), map_add]
  apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
  refine max_lt ?_ (hyv _ e he rfl)
  rw [map_sub]
  exact hx (padRes K e)

private theorem norm_int_sub_le {p : Nat.Primes} (K : Amb) [NumberField K] (k : ℕ) (e : Pad p)
    (x y : 𝓞 K)
    (h : ∀ i,
      ((RingOfIntegers.basis K).equivFun x i : ZMod (p.val ^ k)) =
      ((RingOfIntegers.basis K).equivFun y i : ZMod (p.val ^ k))) :
    ‖e ((x : K) - (y : K))‖ ≤ (p.val : ℝ)⁻¹ ^ k := by
  let b := (RingOfIntegers.basis K).equivFun
  have hz : ∀ i, ∃ z, b x i - b y i = ((p.val ^ k : ℕ) : ℤ) * z := fun i =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (h i).symm
  choose z hz using hz
  have he : x - y = ((p.val ^ k : ℕ) : ℤ) • b.symm z := by
    apply b.injective
    rw [map_sub, map_smul, b.apply_symm_apply]
    exact funext hz
  change ‖padRes K e (algebraMap (𝓞 K) K (x - y))‖ ≤ _
  rw [he, zsmul_eq_mul, Int.cast_natCast, map_mul, map_mul, map_natCast, map_natCast,
    Nat.cast_pow, norm_mul, norm_pow, cp_norm_p]
  exact mul_le_of_le_one_right (by positivity) (finEmb_norm_le_one ..)

theorem local_collision {p : Nat.Primes} (K : Amb) [NumberField K] (k : ℕ)
    {α ι : Type*} [Fintype α] [Fintype ι] (f : α → ι → Pad p → ℂ)
    (hf : ∀ a i e, IsRep K e → f a i e ∈ K ⊔ padQ e)
    (hf' : ∀ a i e, IsRep K e → ‖e (f a i e)‖ ≤ 1)
    (hc : p.val ^ (k * finrank ℚ K * Fintype.card ι) < Fintype.card α) :
    ∃ a b, a ≠ b ∧ ∀ i e, IsRep K e →
      ‖e (f a i e - f b i e)‖ ≤ (p.val : ℝ)⁻¹ ^ k := by
  classical
  have hp : 0 < p.val := p.property.pos
  haveI : NeZero (p.val ^ k) := ⟨by positivity⟩
  choose x hx using fun a i => approx_int K (f a i) (hf a i) (hf' a i)
    ((p.val : ℝ)⁻¹ ^ k) (by positivity)
  obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a i j =>
    ((RingOfIntegers.basis K).equivFun (x a i) j : ZMod (p.val ^ k))) (by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card,
        ← finrank_eq_card_basis (integralBasis K), ← pow_mul, ← pow_mul, ← mul_assoc]
      exact hc)
  refine ⟨a, b, hab, fun i e he => ?_⟩
  rw [← sub_add_sub_cancel _ ((x a i : K) : ℂ) (f b i e),
    ← sub_add_sub_cancel ((x a i : K) : ℂ) ((x b i : K) : ℂ) (f b i e), map_add, map_add]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_
    ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ (hx b i e he).le)))
  · rw [← neg_sub, map_neg, norm_neg]
    exact (hx a i e he).le
  · exact norm_int_sub_le K k e _ _ (fun j => congrFun (congrFun h i) j)

theorem coefficient_box (K : Type) [Field K] [NumberField K] (M : ℕ) (hM : 0 < M) :
    ∃ x : (Fin (finrank ℚ K) → Fin M) → K,
      Function.Injective x ∧ ∀ v,
        (Divisor.arch (log M + (adelicCost K + 1) + log (finrank ℚ K))).Cost (x v) := by
  obtain ⟨b, hb⟩ := Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic.exists_basis_subset' (Module.finBasis ℚ K) (small_span K)
  change ∀ i, (Divisor.arch _).Cost (b i) at hb
  refine ⟨fun v => b.equivFun.symm fun i => ↑(v i).val, ?_, fun v => ?_⟩
  · intro v w h
    funext i
    exact Fin.ext (Nat.cast_inj (R := ℚ) |>.mp (congrFun (b.equivFun.symm.injective h) i))
  · beta_reduce
    rw [Basis.equivFun_symm_apply, map_add, map_add]
    have hc (i : Fin (finrank ℚ K)) : (Divisor.arch (log M)).Cost ((v i).val : K) := by
      refine Divisor.cost_arch.mpr ⟨isIntegral_natCast _, fun σ => ?_⟩
      rw [map_natCast, Complex.norm_natCast, exp_log (Nat.cast_pos.mpr hM)]
      exact Nat.cast_le.mpr (v i).isLt.le
    have hv := Divisor.cost_sum Finset.univ _ (fun i _ => (hc i).mul (hb i))
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using hv

theorem local_samples {p : Nat.Primes} (K : Amb) [NumberField K] (k m : ℕ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : (κ → K) → ι → Pad p → ℂ)
    (hsub : ∀ a b i e, f (a - b) i e = f a i e - f b i e)
    (hf : ∀ a i e, IsRep K e → f a i e ∈ K ⊔ padQ e)
    (hf' : ∀ a i e, IsRep K e → (∀ j, ‖e (a j)‖ ≤ 1) → ‖e (f a i e)‖ ≤ 1)
    (hm : k * Fintype.card ι < m * Fintype.card κ) :
    ∃ a : κ → K, a ≠ 0 ∧
      (∀ j, (Divisor.arch (m * log p.val + (adelicCost K + 1) + log (finrank ℚ K) + log 2)).Cost (a j)) ∧
      ∀ i e, IsRep K e → ‖e (f a i e)‖ ≤ (p.val : ℝ)⁻¹ ^ k := by
  classical
  obtain ⟨x, xi, hx⟩ := coefficient_box K (p.val ^ m) (pow_pos p.property.pos m)
  rw [Nat.cast_pow, log_pow] at hx
  obtain ⟨v, w, hvw, h⟩ := local_collision K k
    (fun v : κ → Fin (finrank ℚ K) → Fin (p.val ^ m) => f (x ∘ v))
    (fun v => hf _) (fun v i e he => hf' _ i e he (fun j => by
      have t := hx (v j) (.fin ⟨_, padRes K e⟩)
      rw [Divisor.arch_fin, exp_zero] at t
      exact t)) (by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul, ← pow_mul, ← mul_assoc, mul_right_comm k, mul_right_comm m]
        exact pow_lt_pow_right₀ p.property.one_lt
          (Nat.mul_lt_mul_of_pos_right hm finrank_pos))
  refine ⟨x ∘ v - x ∘ w, ?_, fun j => ?_, fun i e he => ?_⟩
  · intro ht
    exact hvw (funext fun j => xi (congrFun (sub_eq_zero.mp ht) j))
  · rw [map_add, Pi.sub_apply, sub_eq_add_neg]
    exact (hx _).add (by intro u; rw [map_neg_eq_map]; exact hx _ u)
  · rw [hsub]
    exact h i e he

/-! ## Conjugating sections and relative trace (Adelic.Conjugate & Seed.Trace) -/

def conjFn {X : Type*} (act : AutC → X → X) (g : AutC) (f : X → ℂ) : X → ℂ :=
  fun x => g (f (act g⁻¹ x))

theorem conjFn_smul {X : Type*} (act : AutC → X → X) (g : AutC) (a : ℂ) (f : X → ℂ) :
    conjFn act g (a • f) = g a • conjFn act g f := by
  ext; simp [conjFn]

theorem conjFn_sum {X : Type*} (act : AutC → X → X) {ι : Type*} (g : AutC)
    (s : Finset ι) (f : ι → X → ℂ) :
    conjFn act g (∑ i ∈ s, f i) = ∑ i ∈ s, conjFn act g (f i) := by
  ext; simp [conjFn, Finset.sum_apply]

theorem covariant_iff_conj {X : Type*} {act : AutC → X → X} {K : Amb} {f : X → ℂ} :
    Conjectures.Bsd.ShaAvApproxBaseV1.Covariant act K f ↔ ∀ g, Fixes g K → conjFn act g f = f := by
  constructor
  · intro h g hg
    ext x
    exact (congrArg g (h _ (Tr.Fixes.inv hg) x)).trans (g.apply_symm_apply _)
  · intro h g hg x
    have t := congrFun (h _ (Tr.Fixes.inv hg)) x
    rw [conjFn, inv_inv] at t
    exact (g.apply_symm_apply _).symm.trans (congrArg g t)

theorem covariant_conj {X : Type*} {act : AutC → X → X} {K : Amb} {f : X → ℂ}
    {g : AutC} (h : Conjectures.Bsd.ShaAvApproxBaseV1.Covariant act K f) (hg : Fixes g K) : conjFn act g f = f :=
  covariant_iff_conj.mp h g hg

def archLift {K : Amb} [NumberField K] (σ : Arch K) : AutC :=
  (embC_surjective K σ.toRatAlgHom).choose

lemma archLift_apply {K : Amb} [NumberField K] (σ : Arch K) (x : K) :
    archLift σ x = σ x :=
  DFunLike.congr_fun (embC_surjective K σ.toRatAlgHom).choose_spec x

def SmallW {X : Type*} (ω : World → X → ℝ) (B : ℝ) (f : X → ℂ) : Prop :=
  ∀ w x, w.v (f x) * ω w x ≤ exp (Conjectures.Bsd.ShaAvApproxBaseV1.winf B w)

namespace SmallW

variable {X : Type*} {ω ω' : World → X → ℝ} {A B : ℝ} {f : X → ℂ}

lemma mono (h : SmallW ω A f) (hab : A ≤ B) : SmallW ω B f := by
  intro w x
  exact (h w x).trans (exp_le_exp.mpr (by cases w; exact hab; exact le_rfl))

lemma zero : SmallW ω A (0 : X → ℂ) := by
  intro w x
  rw [Pi.zero_apply, map_zero, zero_mul]
  exact (exp_pos _).le

lemma smul (h : SmallW ω B f) {a : ℂ} (ha : ∀ w : World, w.v a ≤ exp (Conjectures.Bsd.ShaAvApproxBaseV1.winf A w)) :
    SmallW ω (A + B) (a • f) := by
  intro w x
  rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
    show Conjectures.Bsd.ShaAvApproxBaseV1.winf (A + B) w = Conjectures.Bsd.ShaAvApproxBaseV1.winf A w + Conjectures.Bsd.ShaAvApproxBaseV1.winf B w by cases w; rfl; exact (zero_add 0).symm, exp_add]
  exact le_trans (mul_le_mul_of_nonneg_left (h w x) (w.v.nonneg _))
    (mul_le_mul_of_nonneg_right (ha w) (exp_pos _).le)

lemma sum {ι : Type*} {s : Finset ι} {u : ι → X → ℂ}
    (h : ∀ i ∈ s, SmallW ω B (u i)) :
    SmallW ω (log (s.card : ℝ) + B) (∑ i ∈ s, u i) := by
  intro w x
  by_cases hw : 0 < ω w x
  swap
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (w.v.nonneg _) (not_lt.mp hw))
      (exp_pos _).le
  rw [Finset.sum_apply, ← le_div_iff₀ hw]
  refine (w.v_sum _ _ (div_nonneg (exp_pos _).le hw.le)
    (fun i hi => (le_div_iff₀ hw).mpr (h i hi w x))).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hw.le
  cases w with
  | fin =>
    change (1 : ℝ) * exp 0 ≤ exp 0
    rw [one_mul]
  | inf =>
    change s.card * exp B ≤ exp (log ↑s.card + B)
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) (exp_pos _).le

end SmallW

section RelativeTrace

variable {X : Type*} {act : AutC → X → X} {F K : Amb} [NumberField K]

private lemma conj_mul_local
    (hm : ∀ g h, Fixes g F → Fixes h F → ∀ x, act (g * h) x = act g (act h x))
    {g h : AutC} (hg : Fixes g F) (hh : Fixes h F) (f : X → ℂ) :
    conjFn act (g * h) f = conjFn act g (conjFn act h f) := by
  funext x
  rw [conjFn, mul_inv_rev, hm _ _ (Tr.Fixes.inv hh) (Tr.Fixes.inv hg), conjFn, conjFn]
  rfl

open Classical in
private def summand (act : AutC → X → X) (F : Amb) (f : X → ℂ)
    (σ : Arch K) : X → ℂ :=
  if Fixes (archLift σ) F then conjFn act (archLift σ) f else 0

private lemma term_local
    (hm : ∀ g h, Fixes g F → Fixes h F → ∀ x, act (g * h) x = act g (act h x))
    (le : F ≤ K) {f : X → ℂ} (hf : Conjectures.Bsd.ShaAvApproxBaseV1.Covariant act K f) (g : AutC) (hg : Fixes g F)
    (σ τ : Arch K) (ht : ∀ x, τ x = g (σ x)) :
    conjFn act g (summand act F f σ) = summand act F f τ := by
  let u := (g * archLift σ)⁻¹ * archLift τ
  have hu : Fixes u K := by
    intro x hx
    have e : (g * archLift σ) x = archLift τ x := by
      change g (archLift σ x) = _
      lift x to K using hx
      rw [archLift_apply, archLift_apply]
      exact (ht x).symm
    change (g * archLift σ).symm (archLift τ x) = x
    rw [← e, RingEquiv.symm_apply_apply]
  have huF := Tr.Fixes.mono hu le
  have left : g * archLift σ * u = archLift τ := mul_inv_cancel_left ..
  have right : g⁻¹ * (archLift τ * u⁻¹) = archLift σ := by
    rw [← left, mul_inv_cancel_right, inv_mul_cancel_left]
  have iff' : Fixes (archLift τ) F ↔ Fixes (archLift σ) F :=
    ⟨fun h => right ▸ Tr.Fixes.mul (Tr.Fixes.inv hg) (Tr.Fixes.mul h (Tr.Fixes.inv huF)),
     fun h => left ▸ Tr.Fixes.mul (Tr.Fixes.mul hg h) huF⟩
  unfold summand
  split
  next h =>
    rw [if_pos (iff'.mpr h), ← left, conj_mul_local hm (Tr.Fixes.mul hg h) huF,
      covariant_conj hf hu, conj_mul_local hm hg h]
  next h =>
    rw [if_neg (mt iff'.mp h)]
    funext
    exact map_zero g

private def trFn (act : AutC → X → X) (F : Amb) (f : X → ℂ) (x : K) : X → ℂ :=
  ∑ σ : Arch K, σ x • summand act F f σ

private lemma cov_local
    (hm : ∀ g h, Fixes g F → Fixes h F → ∀ x, act (g * h) x = act g (act h x))
    (le : F ≤ K) {f : X → ℂ} (hf : Conjectures.Bsd.ShaAvApproxBaseV1.Covariant act K f) (x : K) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Covariant act F (trFn act F f x) := by
  refine covariant_iff_conj.mpr (fun g hg => ?_)
  let e : Arch K ≃ Arch K :=
    { toFun := g.toRingHom.comp
      invFun := g.symm.toRingHom.comp
      left_inv := fun _ => RingHom.ext fun _ => g.symm_apply_apply _
      right_inv := fun _ => RingHom.ext fun _ => g.apply_symm_apply _ }
  rw [trFn, conjFn_sum]
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  rw [conjFn_smul, term_local hm le hf g hg σ (e σ) (fun _ => rfl)]
  rfl

private lemma recover_local
    (le : F ≤ K) {f : X → ℂ} (hf : Conjectures.Bsd.ShaAvApproxBaseV1.Covariant act K f)
    {S : Set K} (hS : Submodule.span ℚ S = ⊤)
    {V : Submodule ℂ (X → ℂ)}
    (h : ∀ x ∈ S, trFn act F f x ∈ V) :
    f ∈ V := by
  classical
  let σ₀ : Arch K := K.val.toRingHom
  let L : (Arch K → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun a => ∑ σ, a σ • summand act F f σ
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [smul_smul, Finset.smul_sum] }
  have t : ⊤ ≤ V.comap L := by
    let W := (V.comap L).restrictScalars ℚ
    let φ := (canonicalEmbedding K).toRatAlgHom.toLinearMap
    have hw : ⊤ ≤ W.comap φ := by
      rw [← hS, Submodule.span_le]
      exact fun x hx => h x hx
    rw [← (canonicalEmbedding.latticeBasis K).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [canonicalEmbedding.latticeBasis_apply]
    exact hw Submodule.mem_top
  have hz : summand act F f σ₀ = f := by
    have hg : Fixes (archLift σ₀) K := fun x hx => archLift_apply σ₀ ⟨x, hx⟩
    rw [summand, if_pos (Tr.Fixes.mono hg le), covariant_conj hf hg]
  have := t (Submodule.mem_top (x := (Pi.single σ₀ 1)))
  simpa [L, Pi.single_apply, hz] using this

theorem mem_span_smallW_of_conj
    {F K : Amb} [NumberField K] (le : F ≤ K)
    {act : AutC → X → X} {f : X → ℂ}
    {B H : ℝ} {ω : World → X → ℝ} {V : Submodule ℂ (X → ℂ)}
    (hm : ∀ g h, Fixes g F → Fixes h F → ∀ x, act (g * h) x = act g (act h x))
    (hf : Conjectures.Bsd.ShaAvApproxBaseV1.Covariant act K f)
    (hconj : ∀ g, Fixes g F → conjFn act g f ∈ V ∧ SmallW ω B (conjFn act g f))
    (hb : log (finrank ℚ K) + (adelicCost K + 1 + B) ≤ H) :
    f ∈ Submodule.span ℂ {s | s ∈ V ∧ Conjectures.Bsd.ShaAvApproxBaseV1.Covariant act F s ∧ SmallW ω H s} := by
  refine recover_local le hf (small_span K) fun x hx => ?_
  have hs (σ : Arch K) :
      summand act F f σ ∈ V ∧ SmallW ω B (summand act F f σ) := by
    unfold summand
    split
    next h => exact hconj _ h
    next => exact ⟨V.zero_mem, SmallW.zero⟩
  refine Submodule.subset_span ⟨?_, cov_local hm le hf x, ?_⟩
  · exact V.sum_mem fun σ _ => V.smul_mem _ (hs σ).1
  · refine SmallW.mono (SmallW.sum (fun σ _ =>
      (hs σ).2.smul (A := adelicCost K + 1) ?_)) ?_
    · intro w
      have v := hx (place K (wact w (archLift σ)))
      rw [← archLift_apply σ]
      cases w <;> exact v
    · rwa [Finset.card_univ, NumberField.Embeddings.card]

end RelativeTrace

end Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.AdelicAux
