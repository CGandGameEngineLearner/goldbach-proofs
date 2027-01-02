import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.SectorSpectral

/-
Complete proof of Conjunct 2 (`conjunct2_bo5`, Eq. (Bo5)):
- Uniform particle-number shift & operator-norm bounds for multi-time Heisenberg words
- Single-step `eMode` and finite-Fourier-truncation approximations (`stepMat_psi_approx`)
- Backward induction on word length `q` (`wordMat_psi_approx`)
- Fixed-sector trace convergence using `rhoSec_spectral`, `tendsto_vVec_rhoSec_vVec`,
  and `sector_proj_residual_tendsto` from `Bo3`
- Uniform high-particle tail bound via `trace_rho_sector_tail` and `summable_norm_free_term`
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Matrix Classical

namespace FerroDQSTL

/-! ### Small local helpers -/

private lemma integrable_finset_sum_b5 {ι : Type*} (μ : MeasureTheory.Measure Tor3)
    (s : Finset ι) (f : ι → Tor3 → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_b5 {ι : Type*} (μ : MeasureTheory.Measure Tor3)
    (s : Finset ι) (f : ι → Tor3 → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    have hint_s := integrable_finset_sum_b5 μ s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hsum, MeasureTheory.integral_add (hf a (Finset.mem_insert_self _ _)) hint_s,
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_sqrt_atTop_b5 : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨(max b 0) ^ 2, fun x hx => ?_⟩
  exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)

private lemma tendsto_R_atTop_b5 : Filter.Tendsto R Filter.atTop Filter.atTop := by
  unfold R
  exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private lemma tendsto_V_atTop_b5 : Filter.Tendsto (fun l : ℕ => (V l : ℝ)) Filter.atTop Filter.atTop := by
  simp_rw [V_eq_R_pow]
  exact (Filter.tendsto_pow_atTop (by omega : 3 ≠ 0)).comp tendsto_R_atTop_b5

private lemma unitU_apply_of_card_ne {l : ℕ} (s : ℝ) {A B : Q l} (h : A.card ≠ B.card) :
    unitU l s A B = 0 := by
  unfold unitU
  rw [ex_apply]
  have hz : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹) *
      (((Complex.I * ((s * R l ^ 2 : ℝ) : ℂ)) • H l) ^ n) A B = 0 := fun n => by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul, H_pow_card_eq_zero h, mul_zero, mul_zero]
  simp_rw [hz]
  exact tsum_zero

private lemma unitU_apply_block {l p : ℕ} (s : ℝ) (A B : FerroSpinGap.HSec l p) :
    unitU l s A.1 B.1 = unitSec l p s A B := rfl

private lemma op_zero_apply_of_card_ne {l : ℕ} (g : Tor3 → ℂ) {A B : Q l} (h : A.card ≠ B.card + 1) :
    op l 0 g A B = 0 := by
  unfold op; rw [ite_eq_left rfl]; exact create_zero_of_card_ne g h

private lemma op_one_apply_of_card_ne {l : ℕ} (g : Tor3 → ℂ) {A B : Q l} (h : A.card + 1 ≠ B.card) :
    op l 1 g A B = 0 := by
  unfold op; rw [ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_left rfl]
  exact ann_zero_of_card_ne g h

private lemma op_two_apply_of_card_ne {l : ℕ} (g : Tor3 → ℂ) {A B : Q l} (h : A.card ≠ B.card) :
    op l 2 g A B = 0 := by
  unfold op; rw [ite_eq_right (by decide : (2 : Fin 3) ≠ 0), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
  exact dens_zero_of_card_ne g h

private lemma op_zero_apply_block {l p : ℕ} (g : Tor3 → ℂ)
    (A : FerroSpinGap.HSec l (p + 1)) (B : FerroSpinGap.HSec l p) :
    op l 0 g A.1 B.1 = createSec l p g A B := by
  unfold op; rw [ite_eq_left rfl]; exact create_block_eq g A B

private lemma op_one_apply_block {l p : ℕ} (g : Tor3 → ℂ)
    (A : FerroSpinGap.HSec l p) (B : FerroSpinGap.HSec l (p + 1)) :
    op l 1 g A.1 B.1 = annSec l p g A B := by
  unfold op; rw [ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_left rfl]
  exact ann_block_eq g A B

private lemma op_two_apply_block {l p : ℕ} (g : Tor3 → ℂ)
    (A B : FerroSpinGap.HSec l p) :
    op l 2 g A.1 B.1 = densSec l p g A B := by
  unfold op; rw [ite_eq_right (by decide : (2 : Fin 3) ≠ 0), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
  exact dens_block_eq g A B

/-! ### Exact `freeOp` action of `eMode m` and `hat` of `gS` -/

lemma hat_eMode (m k : K) : hat (eMode m) k = if k = m then 1 else 0 := by
  unfold hat
  have hrew : ∀ x : Tor3,
      Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * eMode m x =
      eMode (m - k) x := fun x => by
    unfold eMode; rw [← Complex.exp_add]; congr 1; push_cast
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply]; push_cast; ring
  simp_rw [hrew, integral_eMode_unit_cube, sub_eq_zero, eq_comm (b := m)]

lemma freeOp_linear_comb (j : Fin 3) (S : Finset K) (c : K → ℂ) (a d : O) :
    freeOp j (fun x => ∑ m ∈ S, c m * eMode m x) a d =
    ∑ m ∈ S, (if j = 1 then star (c m) else c m) * freeOp j (eMode m) a d := by
  have hhat : ∀ k : K, hat (fun x => ∑ m ∈ S, c m * eMode m x) k =
      ∑ m ∈ S, c m * hat (eMode m) k := fun k => by
    unfold hat
    have hint : ∀ m ∈ S, MeasureTheory.IntegrableOn (fun x : Tor3 =>
        Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * (c m * eMode m x))
        (Set.Icc (0 : Tor3) (fun _ => 1)) := fun m _ => by
      have hc : IsCompact (Set.Icc (0 : Tor3) (fun _ => 1)) := by
        rw [show Set.Icc (0 : Tor3) (fun _ => 1) = Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 by
          ext y; simp [Pi.le_def]]
        exact isCompact_univ_pi fun _ => isCompact_Icc
      have hce : ∀ q : K, Continuous (fun x : Tor3 =>
          Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (q i : ℝ) * x i : ℝ) : ℂ))) := fun q => by
        refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul ?_)))
        have hs : ∀ s : Finset (Fin 3), Continuous (fun x : Tor3 => ∑ i ∈ s, (q i : ℝ) * x i) := fun s => by
          induction s using Finset.induction with
          | empty => simpa using continuous_const
          | insert i s hi ih =>
            rw [show (fun x : Tor3 => ∑ r ∈ insert i s, (q r : ℝ) * x r) =
              fun x => (q i : ℝ) * x i + ∑ r ∈ s, (q r : ℝ) * x r from funext fun _ => Finset.sum_insert hi]
            exact (continuous_const.mul (continuous_apply i)).add ih
        exact hs Finset.univ
      have hce' : Continuous (fun x : Tor3 =>
          Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ))) :=
        (hce (-k)).congr fun x => by
          congr 1; push_cast; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Pi.neg_apply]; push_cast; ring
      exact (hce'.mul (continuous_const.mul (hce m))).continuousOn.integrableOn_compact hc
    rw [show (fun x : Tor3 => Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) *
        ∑ m ∈ S, c m * eMode m x) =
      fun x : Tor3 => ∑ m ∈ S, Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) *
        (c m * eMode m x) from funext fun _ => Finset.mul_sum _ _ _]
    rw [integral_finset_sum_b5 _ S _ hint]
    refine Finset.sum_congr rfl fun m _ => by
      simp_rw [show ∀ x : Tor3,
        Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * (c m * eMode m x) =
        c m * (Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * eMode m x)
        from fun _ => by ring]
      exact MeasureTheory.integral_const_mul _ _
  match j with
  | 0 =>
    unfold freeOp ac; simp only [↓reduceIte, hhat]
    have hrw : ∀ k ∈ a.support,
        (if a = d + Finsupp.single k 1 then (∑ m ∈ S, c m * hat (eMode m) k) * (Real.sqrt ((d k : ℝ) + 1) : ℂ) else 0) =
        ∑ m ∈ S, c m * (if a = d + Finsupp.single k 1 then hat (eMode m) k * (Real.sqrt ((d k : ℝ) + 1) : ℂ) else 0) :=
      fun k _ => by split_ifs <;> simp [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
  | 1 =>
    unfold freeOp ac; simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hhat]
    have hrw : ∀ k ∈ d.support,
        star (if d = a + Finsupp.single k 1 then (∑ m ∈ S, c m * hat (eMode m) k) * (Real.sqrt ((a k : ℝ) + 1) : ℂ) else 0) =
        ∑ m ∈ S, star (c m) * star (if d = a + Finsupp.single k 1 then hat (eMode m) k * (Real.sqrt ((a k : ℝ) + 1) : ℂ) else 0) :=
      fun k _ => by
        by_cases h : d = a + Finsupp.single k 1
        · simp only [h, ↓reduceIte, Complex.star_def, map_mul, map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ => by ring
        · simp [h]
    rw [star_sum, Finset.sum_congr rfl hrw, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => by rw [star_sum, Finset.mul_sum]
  | 2 =>
    unfold freeOp
    simp only [Fin.isValue, hhat]
    have h2 : ¬ ((2 : Fin 3) = 0) := by decide
    simp only [h2, ↓reduceIte]
    have hrw : ∀ k ∈ a.support, ∀ h ∈ d.support,
        (if a = d - Finsupp.single h 1 + Finsupp.single k 1 then
          (∑ m ∈ S, c m * hat (eMode m) (k - h)) * (Real.sqrt (d h : ℝ) : ℂ) *
            (Real.sqrt (((d - Finsupp.single h 1 : O) k : ℝ) + 1) : ℂ) else 0) =
        ∑ m ∈ S, c m * (if a = d - Finsupp.single h 1 + Finsupp.single k 1 then
          hat (eMode m) (k - h) * (Real.sqrt (d h : ℝ) : ℂ) *
            (Real.sqrt (((d - Finsupp.single h 1 : O) k : ℝ) + 1) : ℂ) else 0) :=
      fun k _ h _ => by split_ifs <;> simp [Finset.sum_mul, mul_assoc]
    calc ∑ k ∈ a.support, ∑ h ∈ d.support, _
        = ∑ k ∈ a.support, ∑ h ∈ d.support, ∑ m ∈ S, c m * _ :=
          Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun h hh => hrw k hk h hh
      _ = ∑ k ∈ a.support, ∑ m ∈ S, ∑ h ∈ d.support, c m * _ :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ m ∈ S, ∑ k ∈ a.support, ∑ h ∈ d.support, c m * _ := Finset.sum_comm
      _ = ∑ m ∈ S, c m * ∑ k ∈ a.support, ∑ h ∈ d.support, _ :=
          Finset.sum_congr rfl fun m _ => by simp_rw [Finset.mul_sum]

/-! ### Uniform norm limit of `psi` and sector-indexed `Q l → ℂ` vectors -/

lemma tendsto_secNorm_psi (p : ℕ) (a : O) (ha : number a = p) :
    Filter.Tendsto (fun l : ℕ => secNorm (psi l a ha)) Filter.atTop (nhds 1) := by
  let M : ℕ := a.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs
  have hsq : Filter.Tendsto (fun l : ℕ => secNormSq (psi l a ha)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun l : ℕ => ‖secInner (psi l a ha) (psi l a ha) - 1‖) Filter.atTop (nhds 0) :=
      squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨2 * M, fun l hl => by
          simpa using psi_inner_eq l a a ha ha fun k1 hk1 k2 hk2 i => by
            have h1 : (k1 i).natAbs ≤ M :=
              (Finset.le_sup (f := fun i : Fin 3 => (k1 i).natAbs) (Finset.mem_univ i)).trans
                (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk1)
            have h2 : (k2 i).natAbs ≤ M :=
              (Finset.le_sup (f := fun i : Fin 3 => (k2 i).natAbs) (Finset.mem_univ i)).trans
                (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk2)
            have hsub : (k1 i - k2 i).natAbs ≤ (k1 i).natAbs + (k2 i).natAbs := by
              rw [sub_eq_add_neg]; exact (Int.natAbs_add_le _ _).trans_eq (by simp)
            omega⟩)
        (tendsto_const_nhds.div_atTop tendsto_V_atTop_b5)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) h0)
    have hs : secInner (psi l a ha) (psi l a ha) = (secNormSq (psi l a ha) : ℂ) := by
      unfold secInner secNormSq; rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun A _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hs, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  have hcomp : Filter.Tendsto (fun l : ℕ => Real.sqrt (secNormSq (psi l a ha))) Filter.atTop (nhds (Real.sqrt 1)) :=
    (Real.continuous_sqrt.tendsto 1).comp hsq
  simpa [secNorm] using hcomp

/-! ### Sector-indexed `Q l → ℂ` vectors for `Bo5` -/

def embedSec (l p : ℕ) (v : FerroSpinGap.HSec l p → ℂ) : Q l → ℂ :=
  fun A => if h : A.card = p then v ⟨A, h⟩ else 0

def fullNormSq {l : ℕ} (v : Q l → ℂ) : ℝ := ∑ A : Q l, ‖v A‖ ^ 2
def fullNorm {l : ℕ} (v : Q l → ℂ) : ℝ := Real.sqrt (fullNormSq v)

lemma fullNorm_nonneg {l : ℕ} (v : Q l → ℂ) : 0 ≤ fullNorm v := Real.sqrt_nonneg _

private lemma sum_embedSec_mul {l p : ℕ} (f : Q l → ℂ) (v : FerroSpinGap.HSec l p → ℂ) :
    ∑ B : Q l, f B * embedSec l p v B = ∑ B : FerroSpinGap.HSec l p, f B.1 * v B := by
  have hrw : ∀ B : Q l, f B * embedSec l p v B =
      if B.card = p then (if h : B.card = p then f B * v ⟨B, h⟩ else 0) else 0 := fun B => by
    unfold embedSec
    by_cases h : B.card = p
    · rw [dite_eq_left h, ite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, ite_eq_right h, mul_zero]
  simp_rw [hrw]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun B : Q l => B.card = p)]
  exact Finset.sum_bij (fun B hB => ⟨B, (Finset.mem_filter.mp hB).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun B _ => ⟨B.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩, rfl⟩)
    (fun B hB => by rw [dite_eq_left (Finset.mem_filter.mp hB).2])

lemma fullNorm_embedSec {l p : ℕ} (v : FerroSpinGap.HSec l p → ℂ) :
    fullNorm (embedSec l p v) = secNorm v := by
  unfold fullNorm fullNormSq secNorm secNormSq
  congr 1
  have hrw : ∀ A : Q l, ‖embedSec l p v A‖ ^ 2 =
      if A.card = p then (if h : A.card = p then ‖v ⟨A, h⟩‖ ^ 2 else 0) else 0 := fun A => by
    unfold embedSec
    by_cases h : A.card = p
    · rw [dite_eq_left h, ite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, ite_eq_right h, norm_zero]; norm_num
  simp_rw [hrw]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun A : Q l => A.card = p)]
  exact Finset.sum_bij (fun A hA => ⟨A, (Finset.mem_filter.mp hA).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩)
    (fun A hA => by rw [dite_eq_left (Finset.mem_filter.mp hA).2])

lemma fullNorm_add_le {l : ℕ} (u v : Q l → ℂ) :
    fullNorm (u + v) ≤ fullNorm u + fullNorm v := by
  unfold fullNorm
  have hu0 : 0 ≤ fullNormSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv0 : 0 ≤ fullNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hu0, Real.sq_sqrt hv0]
  have h1 : fullNormSq (u + v) ≤ fullNormSq u + fullNormSq v + 2 * ∑ A : Q l, ‖u A‖ * ‖v A‖ := by
    unfold fullNormSq; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => ?_
    have htri : ‖(u + v) A‖ ≤ ‖u A‖ + ‖v A‖ := norm_add_le (u A) (v A)
    nlinarith [norm_nonneg (u A), norm_nonneg (v A), norm_nonneg ((u + v) A)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun A : Q l => ‖u A‖) (fun A : Q l => ‖v A‖)
  have h2 : ∑ A : Q l, ‖u A‖ * ‖v A‖ ≤ Real.sqrt (fullNormSq u) * Real.sqrt (fullNormSq v) :=
    (Real.le_sqrt_of_sq_le hcs).trans_eq (Real.sqrt_mul hu0 _)
  linarith

lemma fullNorm_smul {l : ℕ} (c : ℂ) (v : Q l → ℂ) :
    fullNorm (c • v) = ‖c‖ * fullNorm v := by
  unfold fullNorm fullNormSq
  simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma fullNorm_sum_le {l : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Q l → ℂ)) :
    fullNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, fullNorm (f i) := by
  induction s using Finset.induction with
  | empty => simp [fullNorm, fullNormSq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (fullNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma fullNorm_unitU_block_le {l p : ℕ} (s : ℝ) (v : Q l → ℂ) :
    ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), ‖(unitU l s *ᵥ v) A‖ ^ 2 ≤
    ∑ B ∈ Finset.univ.filter (fun B : Q l => B.card = p), ‖v B‖ ^ 2 := by
  let vP : FerroSpinGap.HSec l p → ℂ := fun B => v B.1
  have hre : (Complex.I * ((s * R l ^ 2 : ℝ) : ℂ)).re ≤ 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; norm_num
  have hsec : secNorm (unitSec l p s *ᵥ vP) ≤ secNorm vP :=
    secMat_mulVec_norm_le_of_re_nonpos hre vP
  have hsq := pow_le_pow_left₀ (secNorm_nonneg _) hsec 2
  rw [secNorm_sq, secNorm_sq] at hsq
  have hl : ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), ‖(unitU l s *ᵥ v) A‖ ^ 2 =
      secNormSq (unitSec l p s *ᵥ vP) := by
    unfold secNormSq
    refine Finset.sum_bij (fun A hA => ⟨A, (Finset.mem_filter.mp hA).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩) fun A hA => ?_
    have hAp : A.card = p := (Finset.mem_filter.mp hA).2
    have hval : (unitU l s *ᵥ v) A = (unitSec l p s *ᵥ vP) ⟨A, hAp⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      have hzero : ∀ B : Q l, B.card ≠ p → unitU l s A B * v B = 0 := fun B hB => by
        rw [unitU_apply_of_card_ne s (by rw [hAp]; exact hB.symm), zero_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B : Q l => B.card = p)]
      rw [Finset.sum_eq_zero fun B hB => hzero B (Finset.mem_filter.mp hB).2, add_zero]
      exact Finset.sum_bij (fun B hB => ⟨B, (Finset.mem_filter.mp hB).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun B _ => ⟨B.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩, rfl⟩)
        fun B hB => congrArg (· * v B) (unitU_apply_block s ⟨A, hAp⟩ ⟨B, (Finset.mem_filter.mp hB).2⟩)
    rw [hval]
  have hr : ∑ B ∈ Finset.univ.filter (fun B : Q l => B.card = p), ‖v B‖ ^ 2 = secNormSq vP := by
    unfold secNormSq
    exact Finset.sum_bij (fun B hB => ⟨B, (Finset.mem_filter.mp hB).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun B _ => ⟨B.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩, rfl⟩) (fun _ _ => rfl)
  rw [hl, hr]; exact hsq

lemma fullNorm_unitU_mulVec {l : ℕ} (s : ℝ) (v : Q l → ℂ) :
    fullNorm (unitU l s *ᵥ v) ≤ fullNorm v := by
  unfold fullNorm; refine Real.sqrt_le_sqrt ?_; unfold fullNormSq
  have hmem : ∀ A : Q l, A.card ∈ Finset.range (V l + 1) := fun A =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by have := Finset.card_le_univ A; rwa [card_X] at this))
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (V l + 1))
    (g := fun A : Q l => A.card) (fun A _ => hmem A),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (V l + 1))
    (g := fun B : Q l => B.card) (fun B _ => hmem B)]
  exact Finset.sum_le_sum fun p _ => fullNorm_unitU_block_le s v

private lemma op_zero_mulVec_embedSec {l p : ℕ} (g : Tor3 → ℂ) (v : FerroSpinGap.HSec l p → ℂ) :
    op l 0 g *ᵥ embedSec l p v = embedSec l (p + 1) (createSec l p g *ᵥ v) := by
  funext A; simp only [Matrix.mulVec, dotProduct]
  rw [sum_embedSec_mul]
  unfold embedSec
  by_cases hA : A.card = p + 1
  · rw [dite_eq_left hA]
    exact Finset.sum_congr rfl fun B _ => by rw [op_zero_apply_block g ⟨A, hA⟩ B]
  · rw [dite_eq_right hA]
    exact Finset.sum_eq_zero fun B _ => by rw [op_zero_apply_of_card_ne g (by rw [B.2]; exact hA), zero_mul]

private lemma op_one_zero_mulVec_embedSec {l : ℕ} (g : Tor3 → ℂ) (v : FerroSpinGap.HSec l 0 → ℂ) :
    op l 1 g *ᵥ embedSec l 0 v = 0 := by
  funext A; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [sum_embedSec_mul]
  exact Finset.sum_eq_zero fun B _ => by
    rw [op_one_apply_of_card_ne g (by rw [B.2]; omega), zero_mul]

private lemma op_one_succ_mulVec_embedSec {l q : ℕ} (g : Tor3 → ℂ) (v : FerroSpinGap.HSec l (q + 1) → ℂ) :
    op l 1 g *ᵥ embedSec l (q + 1) v = embedSec l q (annSec l q g *ᵥ v) := by
  funext A; simp only [Matrix.mulVec, dotProduct]
  rw [sum_embedSec_mul]
  unfold embedSec
  by_cases hA : A.card = q
  · rw [dite_eq_left hA]
    exact Finset.sum_congr rfl fun B _ => by rw [op_one_apply_block g ⟨A, hA⟩ B]
  · rw [dite_eq_right hA]
    exact Finset.sum_eq_zero fun B _ => by
      rw [op_one_apply_of_card_ne g (by rw [B.2]; omega), zero_mul]

private lemma op_two_mulVec_embedSec {l p : ℕ} (g : Tor3 → ℂ) (v : FerroSpinGap.HSec l p → ℂ) :
    op l 2 g *ᵥ embedSec l p v = embedSec l p (densSec l p g *ᵥ v) := by
  funext A; simp only [Matrix.mulVec, dotProduct]
  rw [sum_embedSec_mul]
  unfold embedSec
  by_cases hA : A.card = p
  · rw [dite_eq_left hA]
    exact Finset.sum_congr rfl fun B _ => by rw [op_two_apply_block g ⟨A, hA⟩ B]
  · rw [dite_eq_right hA]
    exact Finset.sum_eq_zero fun B _ => by
      rw [op_two_apply_of_card_ne g (by rw [B.2]; exact hA), zero_mul]

lemma unitU_mulVec_embedSec {l p : ℕ} (s : ℝ) (v : FerroSpinGap.HSec l p → ℂ) :
    unitU l s *ᵥ embedSec l p v = embedSec l p (unitSec l p s *ᵥ v) := by
  funext A; simp only [Matrix.mulVec, dotProduct]
  rw [sum_embedSec_mul]
  unfold embedSec
  by_cases hA : A.card = p
  · rw [dite_eq_left hA]
    exact Finset.sum_congr rfl fun B _ => by rw [unitU_apply_block s ⟨A, hA⟩ B]
  · rw [dite_eq_right hA]
    exact Finset.sum_eq_zero fun B _ => by
      rw [unitU_apply_of_card_ne s (by rw [B.2]; exact hA), zero_mul]

lemma op_mulVec_embedSec_norm_le {l p : ℕ} (j : Fin 3) {g : Tor3 → ℂ} {Mg : ℝ}
    (hMg : 0 ≤ Mg) (hg : ∀ x : Tor3, ‖g x‖ ≤ Mg) (v : FerroSpinGap.HSec l p → ℂ) :
    fullNorm (op l j g *ᵥ embedSec l p v) ≤ Mg * (1 + (p : ℝ)) * secNorm v := by
  match j with
  | 0 =>
    rw [op_zero_mulVec_embedSec, fullNorm_embedSec]
    refine (createSec_norm_le hMg hg v).trans ?_
    have hsq : Real.sqrt ((p : ℝ) + 1) ≤ 1 + (p : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) p]⟩
    calc Real.sqrt ((p : ℝ) + 1) * Mg * secNorm v
        ≤ (1 + (p : ℝ)) * Mg * secNorm v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hMg) (secNorm_nonneg v)
      _ = Mg * (1 + (p : ℝ)) * secNorm v := by ring
  | 1 =>
    cases p with
    | zero =>
      rw [op_one_zero_mulVec_embedSec]
      have h0 : fullNorm (0 : Q l → ℂ) = 0 := by simp [fullNorm, fullNormSq]
      rw [h0]
      exact mul_nonneg (mul_nonneg hMg (by positivity)) (secNorm_nonneg v)
    | succ q =>
      rw [op_one_succ_mulVec_embedSec, fullNorm_embedSec]
      refine (annSec_norm_le hMg hg v).trans ?_
      have hsq : Real.sqrt ((q : ℝ) + 1) ≤ 1 + ((q + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]⟩
      calc Real.sqrt ((q : ℝ) + 1) * Mg * secNorm v
          ≤ (1 + ((q + 1 : ℕ) : ℝ)) * Mg * secNorm v :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hMg) (secNorm_nonneg v)
        _ = Mg * (1 + ((q + 1 : ℕ) : ℝ)) * secNorm v := by ring
  | 2 =>
    rw [op_two_mulVec_embedSec, fullNorm_embedSec]
    refine (densSec_norm_le hMg hg v).trans ?_
    calc (p : ℝ) * Mg * secNorm v
        ≤ (1 + (p : ℝ)) * Mg * secNorm v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hMg) (secNorm_nonneg v)
      _ = Mg * (1 + (p : ℝ)) * secNorm v := by ring

lemma op_mulVec_embedSec_card {l p : ℕ} (j : Fin 3) (g : Tor3 → ℂ) (v : FerroSpinGap.HSec l p → ℂ) :
    ∃ p' : ℕ, p' ≤ p + 1 ∧ ∃ w : FerroSpinGap.HSec l p' → ℂ,
      op l j g *ᵥ embedSec l p v = embedSec l p' w := by
  match j with
  | 0 => exact ⟨p + 1, le_rfl, createSec l p g *ᵥ v, op_zero_mulVec_embedSec g v⟩
  | 1 =>
    cases p with
    | zero =>
      refine ⟨0, by omega, 0, ?_⟩
      rw [op_one_zero_mulVec_embedSec]
      funext A; simp [embedSec]
    | succ q => exact ⟨q, by omega, annSec l q g *ᵥ v, op_one_succ_mulVec_embedSec g v⟩
  | 2 => exact ⟨p, by omega, densSec l p g *ᵥ v, op_two_mulVec_embedSec g v⟩

def stepMat (l : ℕ) (j : Fin 3) (g : Tor3 → ℂ) (s : ℝ) : M l :=
  unitU l s * op l j g * unitU l (-s)

def wordMat (l : ℕ) {q : ℕ} (kind : Fin q → Fin 3) (f : Fin q → Tor3 → ℂ) (time : Fin q → ℝ) : M l :=
  (List.ofFn fun j : Fin q => stepMat l (kind j) (f j) (time j)).prod

lemma op_mulVec_embedSec_sub {l p : ℕ} (j : Fin 3) (g : Tor3 → ℂ)
    (u v : FerroSpinGap.HSec l p → ℂ) :
    op l j g *ᵥ embedSec l p (u - v) =
      op l j g *ᵥ embedSec l p u - op l j g *ᵥ embedSec l p v := by
  funext A; simp only [Matrix.mulVec, dotProduct, embedSec, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases h : B.card = p
  · simp only [dite_eq_left h]; ring
  · simp only [dite_eq_right h, mul_zero, sub_zero]

lemma op_sub_mulVec_embedSec {l p : ℕ} (j : Fin 3) (g1 g2 : Tor3 → ℂ)
    (v : FerroSpinGap.HSec l p → ℂ) :
    op l j g1 *ᵥ embedSec l p v - op l j g2 *ᵥ embedSec l p v =
      (if j = 1 then op l 1 (g1 - g2) else op l j (g1 - g2)) *ᵥ embedSec l p v := by
  match j with
  | 0 =>
    funext A; simp only [ite_false, show (0 : Fin 3) ≠ 1 by decide, Matrix.mulVec, dotProduct, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun B _ => ?_
    rw [← sub_mul]; congr 1; unfold op create; simp only [↓reduceIte, Matrix.of_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  | 1 =>
    funext A; simp only [↓reduceIte, Matrix.mulVec, dotProduct, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun B _ => ?_
    rw [← sub_mul]; congr 1; unfold op create
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp [map_sub]
  | 2 =>
    have h20 : ¬ ((2 : Fin 3) = 0) := by decide
    have h21 : ¬ ((2 : Fin 3) = 1) := by decide
    funext A; simp only [h21, ↓reduceIte, Matrix.mulVec, dotProduct, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun B _ => ?_
    rw [← sub_mul]; congr 1; unfold op
    simp only [h20, h21, ↓reduceIte, dens, Matrix.of_apply]
    split_ifs <;> simp [Finset.sum_sub_distrib]

lemma stepMat_sub_mulVec_embedSec {l p : ℕ} (j : Fin 3) (g1 g2 : Tor3 → ℂ) (s : ℝ)
    (v : FerroSpinGap.HSec l p → ℂ) :
    stepMat l j g1 s *ᵥ embedSec l p v - stepMat l j g2 s *ᵥ embedSec l p v =
      stepMat l j (g1 - g2) s *ᵥ embedSec l p v := by
  unfold stepMat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub, unitU_mulVec_embedSec]
  have h := op_sub_mulVec_embedSec j g1 g2 (unitSec l p (-s) *ᵥ v)
  have h' : (if j = 1 then op l 1 (g1 - g2) else op l j (g1 - g2)) = op l j (g1 - g2) := by
    by_cases hj : j = 1 <;> simp [hj]
  rw [h'] at h; rw [h]

lemma stepMat_linear_comb (l : ℕ) (j : Fin 3) (S : Finset K) (c : K → ℂ) (s : ℝ) :
    stepMat l j (fun x => ∑ m ∈ S, c m * eMode m x) s =
      ∑ m ∈ S, (if j = 1 then star (c m) else c m) • stepMat l j (eMode m) s := by
  have hop : op l j (fun x => ∑ m ∈ S, c m * eMode m x) =
      ∑ m ∈ S, (if j = 1 then star (c m) else c m) • op l j (eMode m) := by
    ext A B; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    match j with
    | 0 =>
      unfold op create; simp only [↓reduceIte, Matrix.of_apply]
      have hswap : ∑ x : X l, (if x ∉ B ∧ A = insert x B then ∑ m ∈ S, c m * eMode m (sample x) else 0) =
          ∑ m ∈ S, c m * ∑ x : X l, (if x ∉ B ∧ A = insert x B then eMode m (sample x) else 0) := by
        calc _ = ∑ x : X l, ∑ m ∈ S, c m * (if x ∉ B ∧ A = insert x B then eMode m (sample x) else 0) :=
              Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          _ = ∑ m ∈ S, ∑ x : X l, c m * (if x ∉ B ∧ A = insert x B then eMode m (sample x) else 0) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      rw [hswap, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by
        simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte]; ring
    | 1 =>
      unfold op create; simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.conjTranspose_apply, Matrix.of_apply,
        Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
      have hswap : ∑ x : X l, (starRingEnd ℂ) (if x ∉ A ∧ B = insert x A then ∑ m ∈ S, c m * eMode m (sample x) else 0) =
          ∑ m ∈ S, (starRingEnd ℂ) (c m) * ∑ x : X l, (starRingEnd ℂ) (if x ∉ A ∧ B = insert x A then eMode m (sample x) else 0) := by
        calc _ = ∑ x : X l, ∑ m ∈ S, (starRingEnd ℂ) (c m) * (starRingEnd ℂ) (if x ∉ A ∧ B = insert x A then eMode m (sample x) else 0) :=
              Finset.sum_congr rfl fun x _ => by split_ifs <;> simp [map_sum, map_mul]
          _ = ∑ m ∈ S, ∑ x : X l, (starRingEnd ℂ) (c m) * (starRingEnd ℂ) (if x ∉ A ∧ B = insert x A then eMode m (sample x) else 0) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      rw [hswap, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    | 2 =>
      have h20 : ¬ ((2 : Fin 3) = 0) := by decide
      have h21 : ¬ ((2 : Fin 3) = 1) := by decide
      unfold op; simp only [h20, h21, ↓reduceIte, dens, Matrix.of_apply]
      by_cases hAB : A = B
      · simp only [hAB, ↓reduceIte]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      · simp [hAB]
  unfold stepMat; rw [hop, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => by simp only [Matrix.mul_smul, Matrix.smul_mul]

lemma wordMat_norm_le : ∀ (q : ℕ) (l : ℕ) (kind : Fin q → Fin 3) (f : Fin q → Tor3 → ℂ)
    (Mg : Fin q → ℝ) (_hMg : ∀ j, 0 ≤ Mg j) (_hf : ∀ j x, ‖f j x‖ ≤ Mg j)
    (time : Fin q → ℝ) (p : ℕ) (v : FerroSpinGap.HSec l p → ℂ),
    ∃ (p' : ℕ) (w : FerroSpinGap.HSec l p' → ℂ),
      p' ≤ p + q ∧
      wordMat l kind f time *ᵥ embedSec l p v = embedSec l p' w ∧
      fullNorm (wordMat l kind f time *ᵥ embedSec l p v) ≤
        (∏ j : Fin q, Mg j) * ((1 + (p : ℝ) + (q : ℝ)) ^ q) * secNorm v := by
  intro q
  induction q with
  | zero =>
    intro l kind f Mg hMg hf time p v
    refine ⟨p, v, by omega, by simp [wordMat], by simp [wordMat, fullNorm_embedSec]⟩
  | succ q ih =>
    intro l kind f Mg hMg hf time p v
    obtain ⟨p1, w1, hp1, he1, hbd1⟩ := ih l (kind ∘ Fin.succ) (f ∘ Fin.succ) (Mg ∘ Fin.succ)
      (fun j => hMg j.succ) (fun j => hf j.succ) (time ∘ Fin.succ) p v
    obtain ⟨p2, hp2, w2, he2⟩ := op_mulVec_embedSec_card (kind 0) (f 0) (unitSec l p1 (-time 0) *ᵥ w1)
    have hsplit : wordMat l kind f time =
        stepMat l (kind 0) (f 0) (time 0) * wordMat l (kind ∘ Fin.succ) (f ∘ Fin.succ) (time ∘ Fin.succ) := by
      unfold wordMat; rw [List.ofFn_succ, List.prod_cons]; rfl
    refine ⟨p2, unitSec l p2 (time 0) *ᵥ w2, by omega, ?_, ?_⟩
    · rw [hsplit, ← Matrix.mulVec_mulVec, he1]; unfold stepMat
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec, he2, unitU_mulVec_embedSec]
    · rw [hsplit, ← Matrix.mulVec_mulVec, he1]; unfold stepMat
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec]
      have h1 := fullNorm_unitU_mulVec (time 0) (op l (kind 0) (f 0) *ᵥ embedSec l p1 (unitSec l p1 (-time 0) *ᵥ w1))
      have h2 := op_mulVec_embedSec_norm_le (kind 0) (hMg 0) (hf 0) (unitSec l p1 (-time 0) *ᵥ w1)
      have hre : (Complex.I * ((-time 0 * R l ^ 2 : ℝ) : ℂ)).re ≤ 0 := by
        rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; norm_num
      have h3 : secNorm (unitSec l p1 (-time 0) *ᵥ w1) ≤ secNorm w1 :=
        secMat_mulVec_norm_le_of_re_nonpos hre w1
      rw [← fullNorm_embedSec w1, ← he1] at h3
      have hmul : (1 + (p1 : ℝ)) * ((1 + (p : ℝ) + (q : ℝ)) ^ q) ≤ (1 + (p : ℝ) + ((q + 1 : ℕ) : ℝ)) ^ (q + 1) := by
        rw [pow_succ']
        refine mul_le_mul (by push_cast; linarith [show (p1 : ℝ) ≤ (p : ℝ) + (q : ℝ) by exact_mod_cast hp1])
          (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) q) (by positivity) (by positivity)
      rw [Fin.prod_univ_succ]
      calc fullNorm _
          ≤ Mg 0 * (1 + (p1 : ℝ)) * secNorm (unitSec l p1 (-time 0) *ᵥ w1) := h1.trans h2
        _ ≤ Mg 0 * (1 + (p1 : ℝ)) * ((∏ j : Fin q, Mg j.succ) * ((1 + (p : ℝ) + (q : ℝ)) ^ q) * secNorm v) :=
            mul_le_mul_of_nonneg_left (h3.trans hbd1) (by have := hMg 0; positivity)
        _ = Mg 0 * (∏ j : Fin q, Mg j.succ) * ((1 + (p1 : ℝ)) * (1 + (p : ℝ) + (q : ℝ)) ^ q) * secNorm v := by ring
        _ ≤ Mg 0 * (∏ j : Fin q, Mg j.succ) * (1 + (p : ℝ) + ((q + 1 : ℕ) : ℝ)) ^ (q + 1) * secNorm v :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul
              (mul_nonneg (hMg 0) (Finset.prod_nonneg fun j _ => hMg j.succ))) (secNorm_nonneg v)

/-! ### Single-step `eMode` asymptotic action -/

private lemma freeOp_eMode_eq (j : Fin 3) (m : K) (a d' : O) :
    freeOp j (eMode m) a d' =
      match j with
      | 0 => if a = d' + Finsupp.single m 1 then (Real.sqrt ((d' m : ℝ) + 1) : ℂ) else 0
      | 1 => if d' = a + Finsupp.single m 1 then (Real.sqrt ((a m : ℝ) + 1) : ℂ) else 0
      | 2 => ∑ h ∈ d'.support, if a = d' - Finsupp.single h 1 + Finsupp.single (h + m) 1 then
          (Real.sqrt (d' h : ℝ) : ℂ) * (Real.sqrt (((d' - Finsupp.single h 1 : O) (h + m) : ℝ) + 1) : ℂ) else 0 := by
  match j with
  | 0 =>
    unfold freeOp ac; simp only [↓reduceIte, hat_eMode]
    by_cases h : a = d' + Finsupp.single m 1
    · subst h; rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (by rw [Finsupp.mem_support_iff]; simp) hm
    · rw [ite_eq_right h]; exact Finset.sum_eq_zero fun k _ => by
        by_cases hk : k = m
        · subst hk; simp [h]
        · simp [hk]
  | 1 =>
    unfold freeOp ac; simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hat_eMode, star_sum]
    by_cases h : d' = a + Finsupp.single m 1
    · subst h; rw [Finset.sum_eq_single m]
      · simp [Complex.conj_ofReal]
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (by rw [Finsupp.mem_support_iff]; simp) hm
    · rw [ite_eq_right h]; exact Finset.sum_eq_zero fun k _ => by
        by_cases hk : k = m
        · subst hk; simp [h]
        · simp [hk]
  | 2 =>
    have h20 : ¬ ((2 : Fin 3) = 0) := by decide
    have h21 : ¬ ((2 : Fin 3) = 1) := by decide
    unfold freeOp; simp only [h20, h21, ↓reduceIte, hat_eMode]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hmem : h + m ∈ a.support
    · rw [Finset.sum_eq_single (h + m)]
      · simp [show h + m - h = m by abel]
      · intro k _ hk
        have hne : k - h ≠ m := fun heq => hk (by
          have := congrArg (· + h) heq; simp only [sub_add_cancel] at this; rw [this, add_comm])
        simp [hne]
      · intro hc; exact absurd hmem hc
    · rw [Finset.sum_eq_zero fun k hk => by
        have hne : k - h ≠ m := fun heq => hmem (by
          have : k = h + m := by have := congrArg (· + h) heq; simp only [sub_add_cancel] at this; rw [this, add_comm]
          rwa [← this])
        simp [hne]]
      symm; exact ite_eq_right fun heq => hmem (by rw [heq, Finsupp.mem_support_iff]; simp)

private lemma norm_embedSec_psi_eventually_le (q' : ℕ) (a : O) (ha : number a = q') :
    ∀ᶠ l : ℕ in Filter.atTop, fullNorm (embedSec l (number a) (psi l a rfl)) ≤ 2 := by
  have h1 := tendsto_secNorm_psi q' a ha
  exact (h1.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun l hl => by
    rw [fullNorm_embedSec]
    have heq : secNorm (psi l a rfl) = secNorm (psi l a ha) := by cases ha; rfl
    rw [heq]; exact hl.le

private lemma op_mulVec_embedSec_smul {l p : ℕ} (j : Fin 3) (g : Tor3 → ℂ) (c : ℂ)
    (v : FerroSpinGap.HSec l p → ℂ) :
    op l j g *ᵥ embedSec l p (c • v) = c • (op l j g *ᵥ embedSec l p v) := by
  funext A; simp only [Matrix.mulVec, dotProduct, embedSec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by
    by_cases h : B.card = p
    · simp only [dite_eq_left h]; ring
    · simp only [dite_eq_right h, mul_zero]

private lemma embedSec_psi_eq {l p : ℕ} (a : O) (ha : number a = p) :
    embedSec l p (psi l a ha) = embedSec l (number a) (psi l a rfl) := by
  subst ha; rfl

private lemma embedSec_psi_congr {l : ℕ} {a b : O} (h : a = b) :
    embedSec l (number a) (psi l a rfl) = embedSec l (number b) (psi l b rfl) := by
  subst h; rfl

private lemma secNorm_unitSec_psi_eq {l p : ℕ} (a : O) (ha : number a = p) (s : ℝ) (e : ℂ) :
    secNorm (unitSec l (number a) s *ᵥ psi l a rfl - e • psi l a rfl) =
    secNorm (secMat l p (Complex.I * ((s * R l ^ 2 : ℝ) : ℂ)) *ᵥ psi l a ha - e • psi l a ha) := by
  subst ha; rfl

private lemma fullNorm_unitU_op_eMode_psi_err_le (l : ℕ) (j : Fin 3) (m : K) (s : ℝ)
    {p : ℕ} (d : O) (hd : number d = p) :
    fullNorm (unitU l s *ᵥ (op l j (eMode m) *ᵥ embedSec l p
      (unitSec l p (-s) *ᵥ psi l d hd -
        Complex.exp (Complex.I * ((-s * enLat l d : ℝ) : ℂ)) • psi l d hd))) ≤
    |s| * defectBound p d / Real.sqrt (R l) * (1 + (p : ℝ)) := by
  let u := unitSec l p (-s) *ᵥ psi l d hd -
    Complex.exp (Complex.I * ((-s * enLat l d : ℝ) : ℂ)) • psi l d hd
  have h1' : fullNorm (unitU l s *ᵥ (op l j (eMode m) *ᵥ embedSec l p u)) ≤
      1 * (1 + (p : ℝ)) * secNorm u :=
    (fullNorm_unitU_mulVec s (op l j (eMode m) *ᵥ embedSec l p u)).trans
      (op_mulVec_embedSec_norm_le j zero_le_one (fun x => (norm_eMode m x).le) u)
  rw [one_mul] at h1'
  have h2' : secNorm u ≤ |s| * defectBound p d / Real.sqrt (R l) := by
    simpa [u, unitSec, abs_neg] using unitUSec_psi_approx l d hd (-s)
  exact h1'.trans ((mul_le_mul_of_nonneg_left h2' (by positivity)).trans_eq (by ring))

private lemma tendsto_phase_diff (s : ℝ) {time : ℕ → ℝ} (htime : Filter.Tendsto time Filter.atTop (nhds s))
    (a d : O) (c : ℝ) :
    Filter.Tendsto (fun l : ℕ =>
      ‖Complex.exp (Complex.I * ((time l * (enLat l a - enLat l d) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((s * (energy a - energy d) : ℝ) : ℂ))‖ * c * 2)
      Filter.atTop (nhds 0) := by
  have he1 : Filter.Tendsto (fun l : ℕ => ((time l * (enLat l a - enLat l d) : ℝ) : ℂ))
      Filter.atTop (nhds ((s * (energy a - energy d) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (htime.mul ((tendsto_enLat a).sub (tendsto_enLat d)))
  have he2 : Filter.Tendsto (fun l : ℕ => Complex.I * ((time l * (enLat l a - enLat l d) : ℝ) : ℂ))
      Filter.atTop (nhds (Complex.I * ((s * (energy a - energy d) : ℝ) : ℂ))) :=
    (tendsto_const_nhds (x := Complex.I)).mul he1
  have he := (Complex.continuous_exp.tendsto _).comp he2
  have hn := ((tendsto_iff_norm_sub_tendsto_zero.mp he).mul_const c).mul_const 2
  simpa using hn

private lemma stepMat_eMode_psi_approx_0 (m : K) (s : ℝ) {time : ℕ → ℝ}
    (htime : Filter.Tendsto time Filter.atTop (nhds s))
    {p : ℕ} (d : O) (hd : number d = p) :
    ∃ T : Finset {a : O // number a ≤ p + 1},
      (∀ a : O, (∀ x ∈ T, x.1 ≠ a) → freeOp 0 (eMode m) a d = 0) ∧
      Filter.Tendsto (fun l : ℕ =>
        fullNorm (stepMat l 0 (eMode m) (time l) *ᵥ embedSec l p (psi l d hd) -
          ∑ a ∈ T, (Complex.exp (Complex.I * ((s * (energy a.1 - energy d) : ℝ) : ℂ)) *
            freeOp 0 (eMode m) a.1 d) • embedSec l (number a.1) (psi l a.1 rfl)))
        Filter.atTop (nhds 0) := by
  let a0 : O := d + Finsupp.single m 1
  have ha0_eq : number a0 = p + 1 := by dsimp [a0]; rw [number_add, number_single, hd]
  have ha0 : number a0 ≤ p + 1 := le_of_eq ha0_eq
  refine ⟨{⟨a0, ha0⟩}, fun a ha => by
    have hne : a ≠ a0 := fun h => ha ⟨a0, ha0⟩ (Finset.mem_singleton_self _) h.symm
    rw [freeOp_eMode_eq]; simp [a0, hne], ?_⟩
  simp only [Finset.sum_singleton]
  have hcoeff : freeOp 0 (eMode m) a0 d = (Real.sqrt ((d m : ℝ) + 1) : ℂ) := by
    rw [freeOp_eMode_eq]; simp [a0]
  rw [hcoeff]
  have hlim_bd : Filter.Tendsto (fun l : ℕ =>
      |time l| * defectBound p d / Real.sqrt (R l) * (1 + (p : ℝ)) +
      |time l| * defectBound (p + 1) a0 / Real.sqrt (R l) * Real.sqrt ((d m : ℝ) + 1) +
      ‖Complex.exp (Complex.I * ((time l * (enLat l a0 - enLat l d) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((s * (energy a0 - energy d) : ℝ) : ℂ))‖ *
        Real.sqrt ((d m : ℝ) + 1) * 2) Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun l => |time l| * defectBound p d / Real.sqrt (R l) * (1 + (p : ℝ))) Filter.atTop (nhds 0) := by
      simpa using ((htime.abs.mul_const (defectBound p d)).div_atTop
        (tendsto_sqrt_atTop_b5.comp tendsto_R_atTop_b5)).mul_const (1 + (p : ℝ))
    have ht2 : Filter.Tendsto (fun l => |time l| * defectBound (p + 1) a0 / Real.sqrt (R l) * Real.sqrt ((d m : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa using ((htime.abs.mul_const (defectBound (p + 1) a0)).div_atTop
        (tendsto_sqrt_atTop_b5.comp tendsto_R_atTop_b5)).mul_const (Real.sqrt ((d m : ℝ) + 1))
    simpa using (ht1.add ht2).add (tendsto_phase_diff s htime a0 d (Real.sqrt ((d m : ℝ) + 1)))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => fullNorm_nonneg _)
    ((norm_embedSec_psi_eventually_le (p + 1) a0 ha0_eq).mono fun l hl2 => ?_) hlim_bd
  have h1 : stepMat l 0 (eMode m) (time l) *ᵥ embedSec l p (psi l d hd) =
      unitU l (time l) *ᵥ (op l 0 (eMode m) *ᵥ embedSec l p (unitSec l p (-time l) *ᵥ psi l d hd)) := by
    unfold stepMat; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec]
  rw [h1]
  let e_d := Complex.exp (Complex.I * ((-time l * enLat l d : ℝ) : ℂ))
  let e_a := Complex.exp (Complex.I * ((time l * enLat l a0 : ℝ) : ℂ))
  have he_mul : e_a * e_d = Complex.exp (Complex.I * ((time l * (enLat l a0 - enLat l d) : ℝ) : ℂ)) := by
    dsimp [e_a, e_d]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he_d_n : ‖e_d‖ = 1 := by dsimp [e_d]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hcr : op l 0 (eMode m) *ᵥ embedSec l p (psi l d hd) =
      (Real.sqrt ((d m : ℝ) + 1) : ℂ) • embedSec l (number a0) (psi l a0 rfl) := by
    rw [op_zero_mulVec_embedSec, createSec_eMode_psi l d hd m]
    have hsm : embedSec l (p + 1) ((Real.sqrt ((d m : ℝ) + 1) : ℂ) • psi l a0 ha0_eq) =
        (Real.sqrt ((d m : ℝ) + 1) : ℂ) • embedSec l (p + 1) (psi l a0 ha0_eq) := by
      funext A; simp only [embedSec, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    rw [hsm, embedSec_psi_eq a0 ha0_eq]
  have hsplit_err :
      unitU l (time l) *ᵥ (op l 0 (eMode m) *ᵥ embedSec l p (unitSec l p (-time l) *ᵥ psi l d hd)) -
      (Complex.exp (Complex.I * ((s * (energy a0 - energy d) : ℝ) : ℂ)) * (Real.sqrt ((d m : ℝ) + 1) : ℂ)) •
        embedSec l (number a0) (psi l a0 rfl) =
      unitU l (time l) *ᵥ (op l 0 (eMode m) *ᵥ embedSec l p (unitSec l p (-time l) *ᵥ psi l d hd - e_d • psi l d hd)) +
      (e_d * (Real.sqrt ((d m : ℝ) + 1) : ℂ)) •
        embedSec l (number a0) (unitSec l (number a0) (time l) *ᵥ psi l a0 rfl - e_a • psi l a0 rfl) +
      ((Complex.exp (Complex.I * ((time l * (enLat l a0 - enLat l d) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((s * (energy a0 - energy d) : ℝ) : ℂ))) *
        (Real.sqrt ((d m : ℝ) + 1) : ℂ)) • embedSec l (number a0) (psi l a0 rfl) := by
    have hterm1 : unitU l (time l) *ᵥ (op l 0 (eMode m) *ᵥ embedSec l p (unitSec l p (-time l) *ᵥ psi l d hd - e_d • psi l d hd)) =
        unitU l (time l) *ᵥ (op l 0 (eMode m) *ᵥ embedSec l p (unitSec l p (-time l) *ᵥ psi l d hd)) -
        (e_d * (Real.sqrt ((d m : ℝ) + 1) : ℂ)) •
          embedSec l (number a0) (unitSec l (number a0) (time l) *ᵥ psi l a0 rfl) := by
      rw [op_mulVec_embedSec_sub, op_mulVec_embedSec_smul, hcr, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_smul, unitU_mulVec_embedSec, smul_smul]
    have hterm2 : embedSec l (number a0) (unitSec l (number a0) (time l) *ᵥ psi l a0 rfl - e_a • psi l a0 rfl) =
        embedSec l (number a0) (unitSec l (number a0) (time l) *ᵥ psi l a0 rfl) -
        e_a • embedSec l (number a0) (psi l a0 rfl) := by
      funext A; simp only [embedSec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    rw [hterm1, hterm2]
    funext A; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← he_mul]; ring
  rw [hsplit_err]
  have ht1 : fullNorm (unitU l (time l) *ᵥ (op l 0 (eMode m) *ᵥ embedSec l p (unitSec l p (-time l) *ᵥ psi l d hd - e_d • psi l d hd))) ≤
      |time l| * defectBound p d / Real.sqrt (R l) * (1 + (p : ℝ)) :=
    fullNorm_unitU_op_eMode_psi_err_le l 0 m (time l) d hd
  have ht2 : fullNorm ((e_d * (Real.sqrt ((d m : ℝ) + 1) : ℂ)) •
      embedSec l (number a0) (unitSec l (number a0) (time l) *ᵥ psi l a0 rfl - e_a • psi l a0 rfl)) ≤
      |time l| * defectBound (p + 1) a0 / Real.sqrt (R l) * Real.sqrt ((d m : ℝ) + 1) := by
    rw [fullNorm_smul, fullNorm_embedSec, norm_mul, he_d_n, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      secNorm_unitSec_psi_eq a0 ha0_eq (time l) e_a]
    have hstep2 := unitUSec_psi_approx l a0 ha0_eq (time l)
    exact (mul_le_mul_of_nonneg_left hstep2 (Real.sqrt_nonneg _)).trans_eq (by ring)
  have ht3 : fullNorm (((Complex.exp (Complex.I * ((time l * (enLat l a0 - enLat l d) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((s * (energy a0 - energy d) : ℝ) : ℂ))) *
      (Real.sqrt ((d m : ℝ) + 1) : ℂ)) • embedSec l (number a0) (psi l a0 rfl)) ≤
      ‖Complex.exp (Complex.I * ((time l * (enLat l a0 - enLat l d) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((s * (energy a0 - energy d) : ℝ) : ℂ))‖ *
        Real.sqrt ((d m : ℝ) + 1) * 2 := by
    rw [fullNorm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hl2 (by positivity)
  exact (fullNorm_add_le _ _).trans (add_le_add ((fullNorm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)

private lemma stepMat_eMode_psi_approx_1 (m : K) (s : ℝ) {time : ℕ → ℝ}
    (htime : Filter.Tendsto time Filter.atTop (nhds s))
    {p : ℕ} (d : O) (hd : number d = p) :
    ∃ T : Finset {a : O // number a ≤ p + 1},
      (∀ a : O, (∀ x ∈ T, x.1 ≠ a) → freeOp 1 (eMode m) a d = 0) ∧
      Filter.Tendsto (fun l : ℕ =>
        fullNorm (stepMat l 1 (eMode m) (time l) *ᵥ embedSec l p (psi l d hd) -
          ∑ a ∈ T, (Complex.exp (Complex.I * ((s * (energy a.1 - energy d) : ℝ) : ℂ)) *
            freeOp 1 (eMode m) a.1 d) • embedSec l (number a.1) (psi l a.1 rfl)))
        Filter.atTop (nhds 0) := by
  by_cases hdm : d m = 0
  · refine ⟨∅, fun a _ => by
      rw [freeOp_eMode_eq]; apply ite_eq_right; intro heq
      have hval := congrArg (fun f : O => f m) heq
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hval; omega, ?_⟩
    simp only [Finset.sum_empty, sub_zero]
    cases p with
    | zero =>
      have hz : ∀ l, stepMat l 1 (eMode m) (time l) *ᵥ embedSec l 0 (psi l d hd) = 0 := fun l => by
        unfold stepMat; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec,
          op_one_zero_mulVec_embedSec, Matrix.mulVec_zero]
      simp_rw [hz]; simp [fullNorm, fullNormSq]
    | succ q =>
      let M : ℕ := d.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i - m i).natAbs
      have hlim_bd : Filter.Tendsto (fun l : ℕ =>
          |time l| * defectBound (q + 1) d / Real.sqrt (R l) * (1 + ((q + 1 : ℕ) : ℝ)) +
          ((q : ℝ) + 1) ^ 2 * (q.factorial : ℝ) / (V l : ℝ)) Filter.atTop (nhds 0) := by
        have ht1 := ((htime.abs.mul_const (defectBound (q + 1) d)).div_atTop
          (tendsto_sqrt_atTop_b5.comp tendsto_R_atTop_b5)).mul_const (1 + ((q + 1 : ℕ) : ℝ))
        have ht2 := (tendsto_const_nhds (x := ((q : ℝ) + 1) ^ 2 * (q.factorial : ℝ))).div_atTop tendsto_V_atTop_b5
        simpa using ht1.add ht2
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => fullNorm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨M, fun l hl => ?_⟩) hlim_bd
      have hhl : ∀ k ∈ d.support, ∀ i : Fin 3, (k i - m i).natAbs < l + 3 := fun k hk i => by
        have := (Finset.le_sup (f := fun i : Fin 3 => (k i - m i).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i - m i).natAbs) hk)
        omega
      let e_d := Complex.exp (Complex.I * ((-time l * enLat l d : ℝ) : ℂ))
      have he_d_n : ‖e_d‖ = 1 := by dsimp [e_d]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hsplit : stepMat l 1 (eMode m) (time l) *ᵥ embedSec l (q + 1) (psi l d hd) =
          unitU l (time l) *ᵥ (op l 1 (eMode m) *ᵥ embedSec l (q + 1) (unitSec l (q + 1) (-time l) *ᵥ psi l d hd - e_d • psi l d hd)) +
          e_d • (unitU l (time l) *ᵥ embedSec l q (annSec l q (eMode m) *ᵥ psi l d hd)) := by
        symm
        rw [op_mulVec_embedSec_sub, op_mulVec_embedSec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
          ← op_one_succ_mulVec_embedSec (eMode m) (psi l d hd), sub_add_cancel]
        unfold stepMat
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec]
      rw [hsplit]
      have ht1 : fullNorm (unitU l (time l) *ᵥ (op l 1 (eMode m) *ᵥ embedSec l (q + 1)
          (unitSec l (q + 1) (-time l) *ᵥ psi l d hd - e_d • psi l d hd))) ≤
          |time l| * defectBound (q + 1) d / Real.sqrt (R l) * (1 + ((q + 1 : ℕ) : ℝ)) :=
        fullNorm_unitU_op_eMode_psi_err_le l 1 m (time l) d hd
      have ht2 : fullNorm (e_d • (unitU l (time l) *ᵥ embedSec l q (annSec l q (eMode m) *ᵥ psi l d hd))) ≤
          ((q : ℝ) + 1) ^ 2 * (q.factorial : ℝ) / (V l : ℝ) := by
        rw [fullNorm_smul, he_d_n, one_mul]
        refine (fullNorm_unitU_mulVec (time l) _).trans ?_
        rw [fullNorm_embedSec]
        simpa [hdm] using annSec_eMode_psi_approx l d hd m hhl
      exact (fullNorm_add_le _ _).trans (add_le_add ht1 ht2)
  · let a0 : O := d - Finsupp.single m 1
    have ha0_add : d = a0 + Finsupp.single m 1 := by
      ext k; by_cases hk : k = m
      · subst hk; dsimp [a0]; simp; omega
      · dsimp [a0]; simp [hk]
    have hp_pos : 0 < p := by
      have := congrArg number ha0_add; rw [number_add, number_single] at this; omega
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have ha0_eq : number a0 = q := by
      have := congrArg number ha0_add; rw [number_add, number_single, hd] at this; omega
    have ha0_le : number a0 ≤ q + 1 + 1 := by rw [ha0_eq]; omega
    refine ⟨{⟨a0, ha0_le⟩}, fun a ha => by
      rw [freeOp_eMode_eq]; apply ite_eq_right; intro heq
      apply ha ⟨a0, ha0_le⟩ (Finset.mem_singleton_self _)
      ext k
      have h1 := Finsupp.ext_iff.mp heq k
      have h2 := Finsupp.ext_iff.mp ha0_add k
      simp only [Finsupp.add_apply] at h1 h2
      change a0 k = a k; omega, ?_⟩
    simp only [Finset.sum_singleton]
    have hcoeff : freeOp 1 (eMode m) a0 d = (Real.sqrt (d m : ℝ) : ℂ) := by
      rw [freeOp_eMode_eq, ite_eq_left ha0_add]
      have : (a0 m : ℝ) + 1 = (d m : ℝ) := by
        have := congrArg (fun f : O => f m) ha0_add
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
        exact_mod_cast this.symm
      rw [this]
    rw [hcoeff]
    let M : ℕ := d.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i - m i).natAbs
    have hlim_bd : Filter.Tendsto (fun l : ℕ =>
        |time l| * defectBound (q + 1) d / Real.sqrt (R l) * (1 + ((q + 1 : ℕ) : ℝ)) +
        ((q : ℝ) + 1) ^ 2 * (q.factorial : ℝ) / (V l : ℝ) +
        |time l| * defectBound q a0 / Real.sqrt (R l) * Real.sqrt (d m : ℝ) +
        ‖Complex.exp (Complex.I * ((time l * (enLat l a0 - enLat l d) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((s * (energy a0 - energy d) : ℝ) : ℂ))‖ *
          Real.sqrt (d m : ℝ) * 2) Filter.atTop (nhds 0) := by
      have ht1 := ((htime.abs.mul_const (defectBound (q + 1) d)).div_atTop
        (tendsto_sqrt_atTop_b5.comp tendsto_R_atTop_b5)).mul_const (1 + ((q + 1 : ℕ) : ℝ))
      have ht2 := (tendsto_const_nhds (x := ((q : ℝ) + 1) ^ 2 * (q.factorial : ℝ))).div_atTop tendsto_V_atTop_b5
      have ht3 := ((htime.abs.mul_const (defectBound q a0)).div_atTop
        (tendsto_sqrt_atTop_b5.comp tendsto_R_atTop_b5)).mul_const (Real.sqrt (d m : ℝ))
      simpa using ((ht1.add ht2).add ht3).add (tendsto_phase_diff s htime a0 d (Real.sqrt (d m : ℝ)))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => fullNorm_nonneg _)
      (((Filter.eventually_atTop.mpr ⟨M, fun l hl => hl⟩).and (norm_embedSec_psi_eventually_le q a0 ha0_eq)).mono
        fun l ⟨hl, hl2⟩ => ?_) hlim_bd
    have hhl : ∀ k ∈ d.support, ∀ i : Fin 3, (k i - m i).natAbs < l + 3 := fun k hk i => by
      have := (Finset.le_sup (f := fun i : Fin 3 => (k i - m i).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i - m i).natAbs) hk)
      omega
    let e_d := Complex.exp (Complex.I * ((-time l * enLat l d : ℝ) : ℂ))
    let e_a := Complex.exp (Complex.I * ((time l * enLat l a0 : ℝ) : ℂ))
    have he_mul : e_a * e_d = Complex.exp (Complex.I * ((time l * (enLat l a0 - enLat l d) : ℝ) : ℂ)) := by
      dsimp [e_a, e_d]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he_d_n : ‖e_d‖ = 1 := by dsimp [e_d]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hemb_a0 : embedSec l q (psi l a0 ha0_eq) = embedSec l (number a0) (psi l a0 rfl) :=
      embedSec_psi_eq a0 ha0_eq
    let errAnn : FerroSpinGap.HSec l q → ℂ :=
      annSec l q (eMode m) *ᵥ psi l d hd - (Real.sqrt (d m : ℝ) : ℂ) • psi l a0 ha0_eq
    have hsplit : stepMat l 1 (eMode m) (time l) *ᵥ embedSec l (q + 1) (psi l d hd) -
        (Complex.exp (Complex.I * ((s * (energy a0 - energy d) : ℝ) : ℂ)) * (Real.sqrt (d m : ℝ) : ℂ)) •
          embedSec l (number a0) (psi l a0 rfl) =
        unitU l (time l) *ᵥ (op l 1 (eMode m) *ᵥ embedSec l (q + 1)
          (unitSec l (q + 1) (-time l) *ᵥ psi l d hd - e_d • psi l d hd)) +
        e_d • (unitU l (time l) *ᵥ embedSec l q errAnn) +
        (e_d * (Real.sqrt (d m : ℝ) : ℂ)) •
          embedSec l (number a0) (unitSec l (number a0) (time l) *ᵥ psi l a0 rfl - e_a • psi l a0 rfl) +
        ((Complex.exp (Complex.I * ((time l * (enLat l a0 - enLat l d) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((s * (energy a0 - energy d) : ℝ) : ℂ))) *
          (Real.sqrt (d m : ℝ) : ℂ)) • embedSec l (number a0) (psi l a0 rfl) := by
      have hterm1 : unitU l (time l) *ᵥ (op l 1 (eMode m) *ᵥ embedSec l (q + 1)
          (unitSec l (q + 1) (-time l) *ᵥ psi l d hd - e_d • psi l d hd)) =
          stepMat l 1 (eMode m) (time l) *ᵥ embedSec l (q + 1) (psi l d hd) -
          e_d • (unitU l (time l) *ᵥ embedSec l q errAnn) -
          (e_d * (Real.sqrt (d m : ℝ) : ℂ)) •
            embedSec l (number a0) (unitSec l (number a0) (time l) *ᵥ psi l a0 rfl) := by
        unfold stepMat; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec,
          op_mulVec_embedSec_sub, op_mulVec_embedSec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
          op_one_succ_mulVec_embedSec (eMode m) (psi l d hd),
          op_one_succ_mulVec_embedSec (eMode m) (unitSec l (q + 1) (-time l) *ᵥ psi l d hd)]
        have hann_sp : embedSec l q (annSec l q (eMode m) *ᵥ psi l d hd) =
            embedSec l q errAnn + (Real.sqrt (d m : ℝ) : ℂ) • embedSec l q (psi l a0 ha0_eq) := by
          funext A; simp only [errAnn, embedSec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring
        rw [hann_sp, Matrix.mulVec_add, Matrix.mulVec_smul, hemb_a0,
          unitU_mulVec_embedSec (time l) (psi l a0 rfl), smul_add, smul_smul, sub_add_eq_sub_sub]
      have hterm2 : embedSec l (number a0) (unitSec l (number a0) (time l) *ᵥ psi l a0 rfl - e_a • psi l a0 rfl) =
          embedSec l (number a0) (unitSec l (number a0) (time l) *ᵥ psi l a0 rfl) -
          e_a • embedSec l (number a0) (psi l a0 rfl) := by
        funext A; simp only [embedSec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
      rw [hterm1, hterm2]
      funext A; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [← he_mul]; ring
    rw [hsplit]
    have ht1 : fullNorm (unitU l (time l) *ᵥ (op l 1 (eMode m) *ᵥ embedSec l (q + 1)
        (unitSec l (q + 1) (-time l) *ᵥ psi l d hd - e_d • psi l d hd))) ≤
        |time l| * defectBound (q + 1) d / Real.sqrt (R l) * (1 + ((q + 1 : ℕ) : ℝ)) :=
      fullNorm_unitU_op_eMode_psi_err_le l 1 m (time l) d hd
    have ht2 : fullNorm (e_d • (unitU l (time l) *ᵥ embedSec l q errAnn)) ≤
        ((q : ℝ) + 1) ^ 2 * (q.factorial : ℝ) / (V l : ℝ) := by
      rw [fullNorm_smul, he_d_n, one_mul]
      refine (fullNorm_unitU_mulVec (time l) _).trans ?_
      rw [fullNorm_embedSec]
      simpa [errAnn, hdm, a0] using annSec_eMode_psi_approx l d hd m hhl
    have ht3 : fullNorm ((e_d * (Real.sqrt (d m : ℝ) : ℂ)) •
        embedSec l (number a0) (unitSec l (number a0) (time l) *ᵥ psi l a0 rfl - e_a • psi l a0 rfl)) ≤
        |time l| * defectBound q a0 / Real.sqrt (R l) * Real.sqrt (d m : ℝ) := by
      rw [fullNorm_smul, fullNorm_embedSec, norm_mul, he_d_n, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        secNorm_unitSec_psi_eq a0 ha0_eq (time l) e_a]
      exact (mul_le_mul_of_nonneg_left (unitUSec_psi_approx l a0 ha0_eq (time l)) (Real.sqrt_nonneg _)).trans_eq (by ring)
    have ht4 : fullNorm (((Complex.exp (Complex.I * ((time l * (enLat l a0 - enLat l d) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((s * (energy a0 - energy d) : ℝ) : ℂ))) *
        (Real.sqrt (d m : ℝ) : ℂ)) • embedSec l (number a0) (psi l a0 rfl)) ≤
        ‖Complex.exp (Complex.I * ((time l * (enLat l a0 - enLat l d) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((s * (energy a0 - energy d) : ℝ) : ℂ))‖ *
          Real.sqrt (d m : ℝ) * 2 := by
      rw [fullNorm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left hl2 (by positivity)
    exact (fullNorm_add_le _ _).trans (add_le_add ((fullNorm_add_le _ _).trans
      (add_le_add ((fullNorm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)

private lemma stepMat_eMode_psi_approx_2 (m : K) (s : ℝ) {time : ℕ → ℝ}
    (htime : Filter.Tendsto time Filter.atTop (nhds s))
    {p : ℕ} (d : O) (hd : number d = p) :
    ∃ T : Finset {a : O // number a ≤ p + 1},
      (∀ a : O, (∀ x ∈ T, x.1 ≠ a) → freeOp 2 (eMode m) a d = 0) ∧
      Filter.Tendsto (fun l : ℕ =>
        fullNorm (stepMat l 2 (eMode m) (time l) *ᵥ embedSec l p (psi l d hd) -
          ∑ a ∈ T, (Complex.exp (Complex.I * ((s * (energy a.1 - energy d) : ℝ) : ℂ)) *
            freeOp 2 (eMode m) a.1 d) • embedSec l (number a.1) (psi l a.1 rfl)))
        Filter.atTop (nhds 0) := by
  let tgt : K → O := fun h => d - Finsupp.single h 1 + Finsupp.single (h + m) 1
  have htgt_num : ∀ h ∈ d.support, number (tgt h) = p := fun h hh => by
    have hpos : 1 ≤ d h := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hh)
    have ha : d = (d - Finsupp.single h 1) + Finsupp.single h 1 := by
      ext k; by_cases hk : k = h <;> simp [hk]; omega
    have hsub := congrArg number ha; rw [number_add, number_single, hd] at hsub
    dsimp [tgt]; rw [number_add, number_single]; omega
  let coeff : K → ℂ := fun h =>
    (Real.sqrt (d h : ℝ) : ℂ) * (Real.sqrt (((d - Finsupp.single h 1 : O) (h + m) : ℝ) + 1) : ℂ)
  let T : Finset {a : O // number a ≤ p + 1} :=
    d.support.attach.image fun h => ⟨tgt h.1, by rw [htgt_num h.1 h.2]; omega⟩
  refine ⟨T, fun a ha => by
    rw [freeOp_eMode_eq]; refine Finset.sum_eq_zero fun h hh => ?_
    apply ite_eq_right; intro heq
    exact ha ⟨tgt h, by rw [htgt_num h hh]; omega⟩
      (Finset.mem_image.mpr ⟨⟨h, hh⟩, Finset.mem_attach _ _, rfl⟩) heq.symm, ?_⟩
  have hsum_eq : ∀ l : ℕ,
      ∑ a ∈ T, (Complex.exp (Complex.I * ((s * (energy a.1 - energy d) : ℝ) : ℂ)) *
        freeOp 2 (eMode m) a.1 d) • embedSec l (number a.1) (psi l a.1 rfl) =
      ∑ h ∈ d.support, (Complex.exp (Complex.I * ((s * (energy (tgt h) - energy d) : ℝ) : ℂ)) *
        coeff h) • embedSec l (number (tgt h)) (psi l (tgt h) rfl) := fun l => by
    have hrew_f : ∀ a ∈ T,
        (Complex.exp (Complex.I * ((s * (energy a.1 - energy d) : ℝ) : ℂ)) *
          freeOp 2 (eMode m) a.1 d) • embedSec l (number a.1) (psi l a.1 rfl) =
        ∑ h ∈ d.support.filter (fun h => tgt h = a.1),
          (Complex.exp (Complex.I * ((s * (energy (tgt h) - energy d) : ℝ) : ℂ)) *
            coeff h) • embedSec l (number (tgt h)) (psi l (tgt h) rfl) := fun a _ => by
      rw [freeOp_eMode_eq, Finset.mul_sum, Finset.sum_smul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases he : tgt h = a.1
      · rw [ite_eq_left he.symm, ite_eq_left he, embedSec_psi_congr he]
        exact congrArg (· • embedSec l (number a.1) (psi l a.1 rfl)) (by rw [he])
      · rw [ite_eq_right (Ne.symm he), ite_eq_right he, mul_zero, zero_smul]
    rw [Finset.sum_congr rfl hrew_f]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (s := d.support) (t := T.image Subtype.val)
      (g := tgt) (fun h hh => Finset.mem_image.mpr ⟨⟨tgt h, by rw [htgt_num h hh]; omega⟩,
        Finset.mem_image.mpr ⟨⟨h, hh⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩)]
    exact (Finset.sum_bij (fun a _ => a.1) (fun a ha => Finset.mem_image_of_mem _ ha)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun b hb => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb; exact ⟨a, ha, rfl⟩)
      (fun _ _ => rfl)).symm
  have hnorm_all : ∀ᶠ l : ℕ in Filter.atTop, ∀ h ∈ d.support,
      fullNorm (embedSec l (number (tgt h)) (psi l (tgt h) rfl)) ≤ 2 :=
    (Filter.eventually_all_finset d.support).mpr fun h hh => norm_embedSec_psi_eventually_le p (tgt h) (htgt_num h hh)
  let errTerm : ℕ → K → ℝ := fun l h =>
    |time l| * defectBound p (tgt h) / Real.sqrt (R l) * ‖coeff h‖ +
    ‖Complex.exp (Complex.I * ((time l * (enLat l (tgt h) - enLat l d) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((s * (energy (tgt h) - energy d) : ℝ) : ℂ))‖ * ‖coeff h‖ * 2
  have hlim_bd : Filter.Tendsto (fun l : ℕ =>
      |time l| * defectBound p d / Real.sqrt (R l) * (1 + (p : ℝ)) +
      ∑ h ∈ d.support, errTerm l h) Filter.atTop (nhds 0) := by
    have ht1 := ((htime.abs.mul_const (defectBound p d)).div_atTop
      (tendsto_sqrt_atTop_b5.comp tendsto_R_atTop_b5)).mul_const (1 + (p : ℝ))
    have hterm : ∀ h ∈ d.support, Filter.Tendsto (fun l : ℕ => errTerm l h) Filter.atTop (nhds 0) := fun h _ => by
      have ha := ((htime.abs.mul_const (defectBound p (tgt h))).div_atTop
        (tendsto_sqrt_atTop_b5.comp tendsto_R_atTop_b5)).mul_const ‖coeff h‖
      simpa [errTerm] using ha.add (tendsto_phase_diff s htime (tgt h) d ‖coeff h‖)
    have hts : ∀ S : Finset K, (∀ h ∈ S, Filter.Tendsto (fun l : ℕ => errTerm l h) Filter.atTop (nhds 0)) →
        Filter.Tendsto (fun l : ℕ => ∑ h ∈ S, errTerm l h) Filter.atTop (nhds 0) := fun S hS => by
      induction S using Finset.induction with
      | empty => simp
      | insert a S ha ih =>
        have h1 : (fun l => ∑ h ∈ insert a S, errTerm l h) = fun l => errTerm l a + ∑ h ∈ S, errTerm l h :=
          funext fun l => Finset.sum_insert ha
        rw [h1]
        simpa using (hS a (Finset.mem_insert_self _ _)).add
          (ih fun h hh => hS h (Finset.mem_insert_of_mem hh))
    simpa using ht1.add (hts d.support hterm)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => fullNorm_nonneg _)
    (hnorm_all.mono fun l hl2 => ?_) hlim_bd
  rw [hsum_eq l]
  let e_d := Complex.exp (Complex.I * ((-time l * enLat l d : ℝ) : ℂ))
  have he_d_n : ‖e_d‖ = 1 := by dsimp [e_d]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hdn_eq : op l 2 (eMode m) *ᵥ embedSec l p (psi l d hd) =
      ∑ h ∈ d.support, coeff h • embedSec l (number (tgt h)) (psi l (tgt h) rfl) := by
    rw [op_two_mulVec_embedSec, densSec_eMode_psi l d hd m]
    funext A; simp only [embedSec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hA : A.card = p
    · rw [dite_eq_left hA]
      rw [← Finset.sum_attach d.support (fun h => coeff h *
        (if h' : A.card = number (tgt h) then psi l (tgt h) rfl ⟨A, h'⟩ else 0))]
      refine Finset.sum_congr rfl fun h _ => ?_
      have heq_t : number (tgt h.1) = p := htgt_num h.1 h.2
      have hcast := congrFun (embedSec_psi_eq (tgt h.1) heq_t) A
      dsimp only [embedSec] at hcast
      rw [dite_eq_left hA] at hcast
      exact congrArg (coeff h.1 * ·) hcast
    · rw [dite_eq_right hA]; symm
      refine Finset.sum_eq_zero fun h hh => ?_
      have hA' : A.card ≠ number (tgt h) := by rw [htgt_num h hh]; exact hA
      rw [dite_eq_right hA', mul_zero]
  let errVec : K → Q l → ℂ := fun h =>
    (e_d * coeff h) •
      embedSec l (number (tgt h)) (unitSec l (number (tgt h)) (time l) *ᵥ psi l (tgt h) rfl -
        Complex.exp (Complex.I * ((time l * enLat l (tgt h) : ℝ) : ℂ)) • psi l (tgt h) rfl) +
    ((Complex.exp (Complex.I * ((time l * (enLat l (tgt h) - enLat l d) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((s * (energy (tgt h) - energy d) : ℝ) : ℂ))) * coeff h) •
      embedSec l (number (tgt h)) (psi l (tgt h) rfl)
  have hsplit : stepMat l 2 (eMode m) (time l) *ᵥ embedSec l p (psi l d hd) -
      ∑ h ∈ d.support, (Complex.exp (Complex.I * ((s * (energy (tgt h) - energy d) : ℝ) : ℂ)) * coeff h) •
        embedSec l (number (tgt h)) (psi l (tgt h) rfl) =
      unitU l (time l) *ᵥ (op l 2 (eMode m) *ᵥ embedSec l p (unitSec l p (-time l) *ᵥ psi l d hd - e_d • psi l d hd)) +
      ∑ h ∈ d.support, errVec h := by
    unfold stepMat; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitU_mulVec_embedSec,
      op_mulVec_embedSec_sub, op_mulVec_embedSec_smul, hdn_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, unitU_mulVec_embedSec, Finset.smul_sum, smul_smul]
    have hsum_step :
        (unitU l (time l) *ᵥ (op l 2 (eMode m) *ᵥ embedSec l p (unitSec l p (-time l) *ᵥ psi l d hd)) -
          ∑ h ∈ d.support, (e_d * coeff h) • embedSec l (number (tgt h)) (unitSec l (number (tgt h)) (time l) *ᵥ psi l (tgt h) rfl)) +
        ∑ h ∈ d.support, ((e_d * coeff h) • embedSec l (number (tgt h)) (unitSec l (number (tgt h)) (time l) *ᵥ psi l (tgt h) rfl) -
          (Complex.exp (Complex.I * ((s * (energy (tgt h) - energy d) : ℝ) : ℂ)) * coeff h) • embedSec l (number (tgt h)) (psi l (tgt h) rfl)) =
        unitU l (time l) *ᵥ (op l 2 (eMode m) *ᵥ embedSec l p (unitSec l p (-time l) *ᵥ psi l d hd)) -
        ∑ h ∈ d.support, (Complex.exp (Complex.I * ((s * (energy (tgt h) - energy d) : ℝ) : ℂ)) * coeff h) •
          embedSec l (number (tgt h)) (psi l (tgt h) rfl) := by
      rw [Finset.sum_sub_distrib]; abel
    rw [← hsum_step]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun h _ => ?_)
    have he_mul : Complex.exp (Complex.I * ((time l * enLat l (tgt h) : ℝ) : ℂ)) * e_d =
        Complex.exp (Complex.I * ((time l * (enLat l (tgt h) - enLat l d) : ℝ) : ℂ)) := by
      dsimp [e_d]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp [errVec]
    funext A; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, embedSec]
    by_cases hA : A.card = number (tgt h)
    · simp only [dite_eq_left hA]
      rw [← he_mul]; ring
    · simp only [dite_eq_right hA]; ring
  rw [hsplit]
  have ht1 : fullNorm (unitU l (time l) *ᵥ (op l 2 (eMode m) *ᵥ embedSec l p
      (unitSec l p (-time l) *ᵥ psi l d hd - e_d • psi l d hd))) ≤
      |time l| * defectBound p d / Real.sqrt (R l) * (1 + (p : ℝ)) :=
    fullNorm_unitU_op_eMode_psi_err_le l 2 m (time l) d hd
  have htsum_bd : fullNorm (∑ h ∈ d.support, errVec h) ≤ ∑ h ∈ d.support, errTerm l h := by
    refine (fullNorm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => (fullNorm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [fullNorm_smul, fullNorm_embedSec, norm_mul, he_d_n, one_mul,
        secNorm_unitSec_psi_eq (tgt h) (htgt_num h hh) (time l)
          (Complex.exp (Complex.I * ((time l * enLat l (tgt h) : ℝ) : ℂ)))]
      exact (mul_le_mul_of_nonneg_left (unitUSec_psi_approx l (tgt h) (htgt_num h hh) (time l)) (norm_nonneg _)).trans_eq (by ring)
    · rw [fullNorm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hl2 h hh) (by positivity)
  exact (fullNorm_add_le _ _).trans (add_le_add ht1 htsum_bd)

lemma stepMat_eMode_psi_approx (j : Fin 3) (m : K) (s : ℝ) {time : ℕ → ℝ}
    (htime : Filter.Tendsto time Filter.atTop (nhds s))
    {p : ℕ} (d : O) (hd : number d = p) :
    ∃ T : Finset {a : O // number a ≤ p + 1},
      (∀ a : O, (∀ x ∈ T, x.1 ≠ a) → freeOp j (eMode m) a d = 0) ∧
      Filter.Tendsto (fun l : ℕ =>
        fullNorm (stepMat l j (eMode m) (time l) *ᵥ embedSec l p (psi l d hd) -
          ∑ a ∈ T, (Complex.exp (Complex.I * ((s * (energy a.1 - energy d) : ℝ) : ℂ)) *
            freeOp j (eMode m) a.1 d) • embedSec l (number a.1) (psi l a.1 rfl)))
        Filter.atTop (nhds 0) :=
  match j with
  | 0 => stepMat_eMode_psi_approx_0 m s htime d hd
  | 1 => stepMat_eMode_psi_approx_1 m s htime d hd
  | 2 => stepMat_eMode_psi_approx_2 m s htime d hd

end FerroDQSTL
