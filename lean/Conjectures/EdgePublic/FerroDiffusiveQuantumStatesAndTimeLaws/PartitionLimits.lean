import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.GridEmbed
import Conjectures.EdgePublic.FerroWholePartitionDensityL2.FreeHeatLimit
import Conjectures.EdgePublic.FerroWholePartitionDensityL2.SpectralTail

/-
Partition-function and sector-trace limits:
- `Zcont_true_eq_exp_A` (Mercator + Tonelli linking `FerroWPD.htTheta` to `Zcont true`)
- `tendsto_part_true` (directly reusing `FerroWholePartitionDensityL2`)
- `tendsto_W_eq` (Fatou via almost-orthonormal Bessel + `tendsto_part_true`)
- `tendsto_trace_heatSec_eq` (telescoping `bg_fix_eq_sum_W` + `eps 0 = 0` bijection)
- `tendsto_part_false` (uniform tail from `trace_heatSec_uniform_bound`)
- `tendsto_trace_rho_sector`
- `free_kernel_eq_tsum_Phi` (exact continuum kernel expansion)
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Matrix Classical

namespace FerroDQSTL

/-! ### Auxiliary: `ewensM 2 n = n + 1` and Mercator identity for `Zcont true` -/

private lemma summable_finset_sum_r {α β : Type*} (s : Finset α) (f : α → β → ℝ)
    (hf : ∀ a ∈ s, Summable (f a)) :
    Summable (fun b : β => ∑ a ∈ s, f a b) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))).congr fun b => by
      rw [Finset.sum_insert ha]

private lemma tsum_finset_sum_r {α β : Type*} (s : Finset α) (f : α → β → ℝ)
    (hf : ∀ a ∈ s, Summable (f a)) :
    (∑ a ∈ s, ∑' b : β, f a b) = ∑' b : β, ∑ a ∈ s, f a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Summable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, Summable (f x) := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hsum_s : Summable (fun b : β => ∑ x ∈ s, f x b) := summable_finset_sum_r s f hfs
    rw [Finset.sum_insert ha, ih hfs, ← hfa.tsum_add hsum_s]
    exact tsum_congr fun b => (Finset.sum_insert ha).symm

private lemma secNorm_sub_comm {l p : ℕ} (x y : FerroSpinGap.HSec l p → ℂ) :
    secNorm (x - y) = secNorm (y - x) := by
  unfold secNorm secNormSq; congr 1
  exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; rw [norm_sub_rev]

private lemma tendsto_sqrt_atTop : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun c => Filter.eventually_atTop.mpr
    ⟨max c 0 ^ 2, fun _ hx =>
      (le_max_left c 0).trans ((Real.sqrt_sq (le_max_right c 0)).symm.trans_le (Real.sqrt_le_sqrt hx))⟩

private lemma tendsto_finset_sum_r {α β : Type*} {l : Filter β} (s : Finset α)
    (f : α → β → ℝ) (g : α → ℝ) (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (g a))) :
    Filter.Tendsto (fun b => ∑ a ∈ s, f a b) l (nhds (∑ a ∈ s, g a)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma ewensM_two (n : ℕ) : FerroWPD.ewensM 2 n = n + 1 := by
  unfold FerroWPD.ewensM; simp [Nat.choose_one_right]

private lemma mercator_hasSum {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    HasSum (fun j : ℕ => u ^ (j + 1) / ((j : ℝ) + 1)) (-Real.log (1 - u)) := by
  have habs : |u| < 1 := by rw [abs_of_nonneg h0]; exact h1
  exact Real.hasSum_pow_div_log_of_abs_lt_one habs

lemma Zcont_true_eq_exp_A {t b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    Real.exp (∑' j : ℕ, (FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1)) = Zcont true t b := by
  unfold Zcont
  congr 1
  let F : K → ℕ → ℝ := fun k j =>
    if k ≠ 0 then Real.exp (-t * ((j + 1 : ℕ) : ℝ) * eps k) / ((j : ℝ) + 1) else 0
  have hF_nn : ∀ k j, 0 ≤ F k j := fun k j => by
    dsimp [F]; split_ifs <;> positivity
  have hrow : ∀ k : K, HasSum (F k) (if keepMode true k then -Real.log (1 - Real.exp (-modeCost true t b k)) else 0) :=
    fun k => by
      by_cases hk : k = 0
      · subst hk; simp [F, keepMode, hasSum_zero]
      · have hkp : keepMode true k := Or.inr hk
        have hmc : modeCost true t b k = t * eps k := by unfold modeCost eps; simp
        have hpos : 0 < t * eps k := mul_pos ht (eps_pos_of_ne_zero hk)
        have hlt : Real.exp (-t * eps k) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hm := mercator_hasSum (Real.exp_pos (-t * eps k)).le hlt
        have hrew : (fun j : ℕ => (Real.exp (-t * eps k)) ^ (j + 1) / ((j : ℝ) + 1)) = F k := by
          ext j; dsimp [F]; rw [ite_eq_left hk, ← Real.exp_nat_mul]; congr 2; ring
        rw [hrew] at hm
        simpa [hkp, hmc] using hm
  have hcol : ∀ j : ℕ, HasSum (fun k : K => F k j) ((FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1)) :=
    fun j => by
      have hsK : Summable (fun k : K => Real.exp (-t * ((j + 1 : ℕ) : ℝ) * FerroWPD.htEnergy k)) := by
        have h1 := summable_exp_neg_mul_kSq (c := t * ((j + 1 : ℕ) : ℝ) * (2 * Real.pi ^ 2)) (by positivity)
        exact h1.congr fun k => by unfold FerroWPD.htEnergy kSq; ring_nf
      have h0 : Real.exp (-t * ((j + 1 : ℕ) : ℝ) * FerroWPD.htEnergy 0) = 1 := by
        unfold FerroWPD.htEnergy; simp
      have hs_nz : HasSum (fun k : K => if k ≠ 0 then Real.exp (-t * ((j + 1 : ℕ) : ℝ) * eps k) else 0)
          (FerroWPD.htTheta t (j + 1) - 1) := by
        have hsub : HasSum (fun k : K => Real.exp (-t * ((j + 1 : ℕ) : ℝ) * FerroWPD.htEnergy k) -
            if k = 0 then Real.exp (-t * ((j + 1 : ℕ) : ℝ) * FerroWPD.htEnergy 0) else 0)
            (FerroWPD.htTheta t (j + 1) - 1) := by
          have hs0 : HasSum (fun k : K => if k = 0 then Real.exp (-t * ((j + 1 : ℕ) : ℝ) * FerroWPD.htEnergy 0) else 0) 1 := by
            rw [← h0]; exact hasSum_ite_eq 0 _
          exact hsK.hasSum.sub hs0
        refine hsub.congr_fun fun k => ?_
        by_cases hk : k = 0
        · subst hk; simp
        · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte, sub_zero]; rfl
      simpa [F, div_eq_mul_inv, ite_mul] using hs_nz.div_const ((j : ℝ) + 1)
  have hs_col : Summable (fun j : ℕ => (FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1)) := by
    have hs0 := FerroWPD.htTheta_summable_bound ht (η := 0) (by positivity)
    obtain ⟨Cw, _, hCw⟩ := FerroWPD.htTheta_sub_one_exp_bound ht
    refine hs0.of_nonneg_of_le (fun j => div_nonneg (hCw (j + 1) (Nat.succ_le_succ (Nat.zero_le j))).1.le (by positivity)) fun j => ?_
    rw [zero_mul, Real.exp_zero, one_mul]
    exact div_le_self (hCw (j + 1) (Nat.succ_le_succ (Nat.zero_le j))).1.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hF_sum : Summable (Function.uncurry F) := by
    refine summable_of_sum_le (c := ∑' j : ℕ, (FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1))
      (fun p => hF_nn p.1 p.2) fun S => ?_
    let SK := S.image Prod.fst
    let SJ := S.image Prod.snd
    calc ∑ p ∈ S, F p.1 p.2
        ≤ ∑ p ∈ SK ×ˢ SJ, F p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩) fun p _ _ => hF_nn p.1 p.2
      _ = ∑ j ∈ SJ, ∑ k ∈ SK, F k j := by rw [Finset.sum_product_right]
      _ ≤ ∑ j ∈ SJ, (FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1) :=
          Finset.sum_le_sum fun j _ => (hcol j).summable.sum_le_tsum SK (fun k _ => hF_nn k j) |>.trans_eq (hcol j).tsum_eq
      _ ≤ ∑' j : ℕ, (FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1) :=
          hs_col.sum_le_tsum SJ fun j _ => (hcol j).tsum_eq ▸ tsum_nonneg fun k => hF_nn k j
  have hcomm := hF_sum.tsum_comm
  symm
  calc ∑' k : K, (if keepMode true k then -Real.log (1 - Real.exp (-modeCost true t b k)) else 0)
      = ∑' k : K, ∑' j : ℕ, F k j := tsum_congr fun k => (hrow k).tsum_eq.symm
    _ = ∑' j : ℕ, ∑' k : K, F k j := hcomm.symm
    _ = ∑' j : ℕ, (FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1) := tsum_congr fun j => (hcol j).tsum_eq

/-! ### `part true → Zcont true` reusing `FerroWholePartitionDensityL2` -/

private lemma isClassFun_ewensWt {X' : Type*} [Fintype X'] [DecidableEq X'] (q : ℕ) (hq : 1 ≤ q) :
    FerroWPD.isClassFun (FerroWPD.ewensWt (X := X') q) := fun τ σ => by
  rw [FerroWPD.ewensWt_eq_pow hq, FerroWPD.ewensWt_eq_pow hq]; congr 1
  have hR : (FerroWPD.cycCount (τ * σ * τ⁻¹) : ℝ) = (FerroWPD.cycCount σ : ℝ) := by
    rw [FerroWPD.cycCount_eq_sum_inv_len, FerroWPD.cycCount_eq_sum_inv_len]
    refine Fintype.sum_equiv τ⁻¹ _ _ fun x => ?_
    have hmp := FerroWPD.minPer_conj τ σ x
    simpa [Equiv.permCongr_apply] using congrArg (fun n : ℕ => (1 : ℝ) / (n : ℝ)) hmp
  exact_mod_cast hR

private lemma isClassFun_charlierK (K' : ℕ) (a : Fin K' → ℕ) :
    ∀ l : ℕ, FerroWPD.isClassFun (fun σ : Equiv.Perm (FerroWPD.Torus l) => FerroWPD.charlierK a σ) :=
  fun _ τ σ => by
    unfold FerroWPD.charlierK
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; unfold FerroWPD.cycNum
    by_cases hj : i.1 + 1 = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte]; congr 1
      refine Finset.card_bij (fun x _ => τ⁻¹ x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hmp := FerroWPD.minPer_conj τ σ x
          have h1 : Function.minimalPeriod (τ * σ * τ⁻¹) x = Function.minimalPeriod σ (τ⁻¹ x) := by
            simpa [Equiv.permCongr_apply] using hmp
          rw [← h1, (Finset.mem_filter.mp hx).2]⟩)
        (fun _ _ _ _ h => τ⁻¹.injective h)
        (fun y hy => ⟨τ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hmp := FerroWPD.minPer_conj τ σ (τ y)
          have h1 : Function.minimalPeriod (τ * σ * τ⁻¹) (τ y) = Function.minimalPeriod σ y := by
            simpa [Equiv.permCongr_apply] using hmp
          rw [h1, (Finset.mem_filter.mp hy).2]⟩, by simp⟩)

private lemma secInner_smul_real {l p : ℕ} (c : ℝ) (u : FerroSpinGap.HSec l p → ℂ) :
    secInner u ((c : ℂ) • u) = ((c * secNormSq u : ℝ) : ℂ) := by
  unfold secInner secNormSq
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  calc star (u A) * ((c : ℂ) * u A)
      = (c : ℂ) * (u A * star (u A)) := by ring
    _ = (c : ℂ) * ((‖u A‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma secInner_sub_right {l p : ℕ} (u v w : FerroSpinGap.HSec l p → ℂ) :
    secInner u (v - w) = secInner u v - secInner u w := by
  unfold secInner; simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private def partBeta (t : ℝ) (l : ℕ) : ℝ := t * R l ^ 2

private def partRaw (t : ℝ) (l : ℕ) (σ : Equiv.Perm (FerroWPD.Torus l)) : ℝ :=
  ((FerroWPD.vol l).factorial : ℝ) * Real.exp (-3 * (FerroWPD.vol l : ℝ) * partBeta t l / 2) *
    ∑' n : ℕ, (partBeta t l / 2) ^ n / (n.factorial : ℝ) *
      ∑ e : Fin n → FerroWPD.Torus l × Fin 3, if FerroBridge.net e = σ then (1 : ℝ) else 0

private def partL (t : ℝ) (l : ℕ) : Equiv.Perm (FerroWPD.Torus l) → ℝ :=
  FerroWPD.symmAvg (partRaw t l)

private lemma part_true_L2 {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun l : ℕ =>
      FerroWPD.ewensE 2 (fun σ : Equiv.Perm (FerroWPD.Torus l) => (partL t l σ - FerroWPD.G1 t σ) ^ 2))
      Filter.atTop (nhds 0) := by
  have hβ : ∀ l, 0 < partBeta t l := fun l => by unfold partBeta; have := R_pos l; positivity
  have hlim : Filter.Tendsto (fun l : ℕ => partBeta t l / ((l : ℝ) + 3) ^ 2) Filter.atTop (nhds t) := by
    have heq : (fun l : ℕ => partBeta t l / ((l : ℝ) + 3) ^ 2) = fun _ => t := funext fun l => by
      unfold partBeta R; have hne : ((l : ℝ) + 3) ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    rw [heq]; exact tendsto_const_nhds
  rw [Metric.tendsto_atTop]; intro ε hε
  have hε9 : 0 < ε / 10 := by linarith
  obtain ⟨K1, hK1⟩ := FerroWPD.spectral_tail_L2 (q := 2) (by omega) hβ ht hlim (ε / 10) hε9
  obtain ⟨K2, hK2⟩ := FerroWPD.ewensE_G1_sub_charlierTrunc_unif (q := 2) (by omega) ht (ε / 10) hε9
  let Kc := max K1 K2
  have hK1' := hK1 Kc (le_max_left K1 K2)
  have hproj_lim := FerroWPD.tendsto_ewensE_projK_sub_charlierTrunc_sq (q := 2) (K := Kc) (by omega) ht (partL t)
    fun a => by
      have heq : ∀ l : ℕ, FerroWPD.ewensE 1 (fun σ : Equiv.Perm (FerroWPD.Torus l) =>
          partL t l σ * FerroWPD.charlierK (fun i => (a.1 i).1) σ) =
          Real.exp (-3 * (FerroWPD.vol l : ℝ) * partBeta t l / 2) *
            ∑' n : ℕ, (partBeta t l / 2) ^ n / (n.factorial : ℝ) *
              ∑ e : Fin n → FerroWPD.Torus l × Fin 3,
                FerroWPD.charlierK (fun i => (a.1 i).1) (FerroPermCmp.netEdge e) :=
        fun l => by
          unfold partL partRaw
          exact FerroWPD.ewensE_one_symmAvg_mul (partBeta t l) (isClassFun_charlierK Kc (fun i => (a.1 i).1) l)
      simp_rw [heq]
      exact FerroWPD.tendsto_bg_charlierK (fun i => (a.1 i).1) hβ ht hlim
  have hK3 := (hproj_lim.eventually (gt_mem_nhds hε9)).mono fun _ h => h.le
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (hK1'.and (hK3.and (Filter.eventually_ge_atTop Kc)))
  refine ⟨L₀, fun l hl => ?_⟩
  have ⟨h1, h3, hlK⟩ := hL₀ l hl
  have hvol : Kc ≤ FerroWPD.vol l := hlK.trans (by
    unfold FerroWPD.vol; exact (Nat.le_add_right l 3).trans (Nat.le_self_pow (by omega) _))
  have h2 := hK2 Kc (le_max_right K1 K2) l hvol
  have hwt_nn : ∀ σ : Equiv.Perm (FerroWPD.Torus l), 0 ≤ FerroWPD.ewensWt 2 σ :=
    fun σ => by rw [FerroWPD.ewensWt_eq_pow (by omega)]; positivity
  have hden_pos : 0 < ∑ σ : Equiv.Perm (FerroWPD.Torus l), FerroWPD.ewensWt 2 σ := by
    rw [FerroWPD.sum_ewensWt_eq (by omega)]; exact mul_pos (by positivity) (by exact_mod_cast FerroWPD.ewensM_pos (by omega) _)
  have htri : FerroWPD.ewensE 2 (fun σ : Equiv.Perm (FerroWPD.Torus l) => (partL t l σ - FerroWPD.G1 t σ) ^ 2) ≤
      3 * FerroWPD.ewensE 2 (fun σ : Equiv.Perm (FerroWPD.Torus l) => (partL t l σ - FerroWPD.projK l Kc (partL t l) σ) ^ 2) +
      3 * FerroWPD.ewensE 2 (fun σ : Equiv.Perm (FerroWPD.Torus l) => (FerroWPD.projK l Kc (partL t l) σ - FerroWPD.charlierTrunc t Kc σ) ^ 2) +
      3 * FerroWPD.ewensE 2 (fun σ : Equiv.Perm (FerroWPD.Torus l) => (FerroWPD.G1 t σ - FerroWPD.charlierTrunc t Kc σ) ^ 2) := by
    unfold FerroWPD.ewensE
    have hpt : ∀ σ : Equiv.Perm (FerroWPD.Torus l),
        (partL t l σ - FerroWPD.G1 t σ) ^ 2 ≤
        3 * (partL t l σ - FerroWPD.projK l Kc (partL t l) σ) ^ 2 +
        3 * (FerroWPD.projK l Kc (partL t l) σ - FerroWPD.charlierTrunc t Kc σ) ^ 2 +
        3 * (FerroWPD.G1 t σ - FerroWPD.charlierTrunc t Kc σ) ^ 2 := fun σ => by
      nlinarith [sq_nonneg ((partL t l σ - FerroWPD.projK l Kc (partL t l) σ) - (FerroWPD.projK l Kc (partL t l) σ - FerroWPD.charlierTrunc t Kc σ)),
        sq_nonneg ((partL t l σ - FerroWPD.projK l Kc (partL t l) σ) + (FerroWPD.G1 t σ - FerroWPD.charlierTrunc t Kc σ)),
        sq_nonneg ((FerroWPD.projK l Kc (partL t l) σ - FerroWPD.charlierTrunc t Kc σ) + (FerroWPD.G1 t σ - FerroWPD.charlierTrunc t Kc σ))]
    calc (∑ σ, FerroWPD.ewensWt 2 σ * _) / ∑ σ, FerroWPD.ewensWt 2 σ
        ≤ (∑ σ, FerroWPD.ewensWt 2 σ * (3 * _ + 3 * _ + 3 * _)) / ∑ σ, FerroWPD.ewensWt 2 σ :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hwt_nn σ)) hden_pos.le
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, add_div, mul_left_comm (FerroWPD.ewensWt 2 _), ← Finset.mul_sum, mul_div_assoc]
  have h1' : FerroWPD.ewensE 2 (fun σ : Equiv.Perm (FerroWPD.Torus l) => (partL t l σ - FerroWPD.projK l Kc (partL t l) σ) ^ 2) ≤ ε / 10 := by
    exact h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold FerroWPD.ewensE; exact div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (hwt_nn σ) (sq_nonneg _)) hden_pos.le)]
  linarith

private lemma part_true_hmean {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun l : ℕ => FerroWPD.ewensE 2 (partL t l))
      Filter.atTop (nhds (Real.exp (∑' j : ℕ, (FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1)))) := by
  have hL1 := part_true_L2 ht
  let A : ℝ := ∑' j : ℕ, (FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1)
  have hG1_mean : Filter.Tendsto (fun l : ℕ => FerroWPD.ewensE 2 (fun σ : Equiv.Perm (FerroWPD.Torus l) => FerroWPD.G1 t σ))
      Filter.atTop (nhds (Real.exp A)) := by
    have h := FerroWPD.tendsto_ewensE_G1 (q := 2) (by omega) ht
    simpa [A, show (2 : ℝ) - 1 = 1 by norm_num] using h
  have hdiff0 : Filter.Tendsto (fun l : ℕ =>
      FerroWPD.ewensE 2 (partL t l) - FerroWPD.ewensE 2 (fun σ : Equiv.Perm (FerroWPD.Torus l) => FerroWPD.G1 t σ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun l => ?_)
      (by simpa using (Real.continuous_sqrt.tendsto 0).comp hL1)
    rw [Real.norm_eq_abs]
    have hwt_nn : ∀ σ : Equiv.Perm (FerroWPD.Torus l), 0 ≤ FerroWPD.ewensWt 2 σ :=
      fun σ => by rw [FerroWPD.ewensWt_eq_pow (by omega)]; positivity
    have hden_pos : 0 < ∑ σ : Equiv.Perm (FerroWPD.Torus l), FerroWPD.ewensWt 2 σ := by
      rw [FerroWPD.sum_ewensWt_eq (by omega)]; exact mul_pos (by positivity) (by exact_mod_cast FerroWPD.ewensM_pos (by omega) _)
    have hsub : FerroWPD.ewensE 2 (partL t l) - FerroWPD.ewensE 2 (fun σ : Equiv.Perm (FerroWPD.Torus l) => FerroWPD.G1 t σ) =
        FerroWPD.ewensE 2 (fun σ : Equiv.Perm (FerroWPD.Torus l) => partL t l σ - FerroWPD.G1 t σ) := by
      unfold FerroWPD.ewensE; simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]
    rw [hsub]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun σ : Equiv.Perm (FerroWPD.Torus l) => Real.sqrt (FerroWPD.ewensWt 2 σ))
      (fun σ : Equiv.Perm (FerroWPD.Torus l) => Real.sqrt (FerroWPD.ewensWt 2 σ) * (partL t l σ - FerroWPD.G1 t σ))
    have hl : ∑ σ : Equiv.Perm (FerroWPD.Torus l),
        Real.sqrt (FerroWPD.ewensWt 2 σ) * (Real.sqrt (FerroWPD.ewensWt 2 σ) * (partL t l σ - FerroWPD.G1 t σ)) =
        ∑ σ, FerroWPD.ewensWt 2 σ * (partL t l σ - FerroWPD.G1 t σ) :=
      Finset.sum_congr rfl fun σ _ => by rw [← mul_assoc, Real.mul_self_sqrt (hwt_nn σ)]
    have hr1 : ∑ σ : Equiv.Perm (FerroWPD.Torus l), Real.sqrt (FerroWPD.ewensWt 2 σ) ^ 2 =
        ∑ σ, FerroWPD.ewensWt 2 σ := Finset.sum_congr rfl fun σ _ => Real.sq_sqrt (hwt_nn σ)
    have hr2 : ∑ σ : Equiv.Perm (FerroWPD.Torus l), (Real.sqrt (FerroWPD.ewensWt 2 σ) * (partL t l σ - FerroWPD.G1 t σ)) ^ 2 =
        ∑ σ, FerroWPD.ewensWt 2 σ * (partL t l σ - FerroWPD.G1 t σ) ^ 2 :=
      Finset.sum_congr rfl fun σ _ => by rw [mul_pow, Real.sq_sqrt (hwt_nn σ)]
    rw [hl, hr1, hr2] at hcs
    refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    dsimp only [Function.comp_apply]
    rw [Real.sq_sqrt (by unfold FerroWPD.ewensE; exact div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (hwt_nn σ) (sq_nonneg _)) hden_pos.le)]
    unfold FerroWPD.ewensE; rw [div_pow]
    calc _ ≤ ((∑ σ, FerroWPD.ewensWt 2 σ) * ∑ σ, FerroWPD.ewensWt 2 σ * (partL t l σ - FerroWPD.G1 t σ) ^ 2) /
            (∑ σ, FerroWPD.ewensWt 2 σ) ^ 2 := div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = _ := by field_simp [hden_pos.ne']
  simpa using hdiff0.add hG1_mean

private lemma part_true_eq_term (t : ℝ) (l : ℕ) :
    FerroWPD.ewensE 2 (partL t l) = (Matrix.trace (heat l t)).re / ((V l : ℝ) + 1) := by
  rw [trace_heat_eq_ferroZ, Complex.ofReal_re]
  have hvol_eq : FerroWPD.vol l = V l := by
    have hR : ((FerroWPD.vol l : ℕ) : ℝ) = (V l : ℝ) := by
      rw [V_eq_R_pow]; unfold FerroWPD.vol R; push_cast; rfl
    exact_mod_cast hR
  have hden2 : ∑ σ : Equiv.Perm (FerroWPD.Torus l), FerroWPD.ewensWt 2 σ =
      ((V l).factorial : ℝ) * ((V l : ℝ) + 1) := by
    rw [FerroWPD.sum_ewensWt_eq (by omega), FerroWPD.card_torus, ewensM_two, hvol_eq]; push_cast; rfl
  have hden1 : ∑ σ : Equiv.Perm (FerroWPD.Torus l), FerroWPD.ewensWt 1 σ = ((V l).factorial : ℝ) := by
    rw [FerroWPD.sum_ewensWt_eq le_rfl, FerroWPD.card_torus, hvol_eq]; simp [FerroWPD.ewensM]
  have hrel : FerroWPD.ewensE 2 (partL t l) =
      FerroWPD.ewensE 1 (fun σ : Equiv.Perm (FerroWPD.Torus l) => partL t l σ * FerroWPD.ewensWt 2 σ) / ((V l : ℝ) + 1) := by
    unfold FerroWPD.ewensE; rw [hden2, hden1]
    have hwt1 : ∀ σ : Equiv.Perm (FerroWPD.Torus l), FerroWPD.ewensWt 1 σ = 1 :=
      fun σ => by rw [FerroWPD.ewensWt_eq_pow le_rfl]; simp
    simp_rw [hwt1, one_mul, mul_comm (partL t l _) (FerroWPD.ewensWt 2 _)]
    rw [div_div]
  rw [hrel]
  unfold partL partRaw
  have hnet_eq : ∀ {n : ℕ} (e : Fin n → FerroWPD.Torus l × Fin 3), FerroBridge.net e = FerroPermCmp.netEdge e := fun _ => rfl
  simp_rw [hnet_eq]
  rw [FerroWPD.ewensE_one_symmAvg_mul (partBeta t l) (isClassFun_ewensWt 2 (by omega))]
  unfold partBeta
  have hfv : Conjectures.EdgePublic.FerroThermalTraceUniformBound.ferroV l = FerroWPD.vol l := rfl
  have hvol_r : (FerroWPD.vol l : ℝ) = (V l : ℝ) := by exact_mod_cast hvol_eq
  rw [show Conjectures.EdgePublic.FerroThermalTraceUniformBound.ferroZ l (t * R l ^ 2) =
    Real.exp (-3 * (FerroWPD.vol l : ℝ) * (t * R l ^ 2) / 2) *
      ∑' n : ℕ, (t * R l ^ 2 / 2) ^ n / (n.factorial : ℝ) *
        ∑ e : Fin n → FerroWPD.Torus l × Fin 3, FerroWPD.ewensWt 2 (FerroPermCmp.netEdge e) by
    unfold Conjectures.EdgePublic.FerroThermalTraceUniformBound.ferroZ
      Conjectures.EdgePublic.FerroThermalTraceUniformBound.ferroBg
      Conjectures.EdgePublic.FerroThermalTraceUniformBound.ferroTot
      Conjectures.EdgePublic.FerroThermalTraceUniformBound.ferroWt
    refine congrArg₂ (· * ·) (by rw [hfv]) (tsum_congr fun n => ?_)
    refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun e _ => ?_)
    unfold FerroWPD.ewensWt FerroWPD.cycLen
      Conjectures.EdgePublic.FerroThermalTraceUniformBound.ferroLen
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [zero_mul, zero_div, Real.cosh_zero, mul_one, Nat.cast_ofNat]
    congr 2; congr 1
    have hfl : Conjectures.EdgePublic.FerroThermalTraceUniformBound.ferroV l =
        Fintype.card (FerroPermCmp.Torus l) := by
      rw [hfv, FerroWPD.card_torus]
    rw [hfl]
    refine congrArg (fun lst : List ℕ => lst.headD 0) (List.filter_congr fun j _ => ?_)
    simp only [decide_eq_decide]
    rfl]

lemma tendsto_part_true {t b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    Filter.Tendsto (fun l : ℕ => (Matrix.trace (heat l t)).re / ((V l : ℝ) + 1))
      Filter.atTop (nhds (Zcont true t b)) := by
  have hmean := part_true_hmean ht
  rw [Zcont_true_eq_exp_A ht hb] at hmean
  exact hmean.congr (part_true_eq_term t)

/-! ### Free sector weights and exact `W_r → Wfree r`, `Tr_p → Tfree p`, `part_false → Zcont false` -/

def Wfree (t : ℝ) (r : ℕ) : ℝ :=
  ∑' a : O, if number a = r ∧ a 0 = 0 then Real.exp (-t * energy a) else 0

def Tfree (t : ℝ) (p : ℕ) : ℝ :=
  ∑' a : O, if number a = p then Real.exp (-t * energy a) else 0

lemma summable_Wfree_term {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (r : ℕ) :
    Summable (fun a : O => if number a = r ∧ a 0 = 0 then Real.exp (-t * energy a) else 0) :=
  (summable_w_and_z_eq true ht hb).1.of_nonneg_of_le
    (fun a => by split_ifs <;> positivity)
    (fun a => by unfold w; simp only [↓reduceIte]; split_ifs with h1 h2 <;> simp_all [(Real.exp_pos _).le])

lemma summable_Tfree_term {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (p : ℕ) :
    Summable (fun a : O => if number a = p then Real.exp (-t * energy a) else 0) := by
  have hs := (summable_w_and_z_eq false ht hb).1.mul_left (Real.exp (b * (p : ℝ)))
  refine hs.of_nonneg_of_le (fun a => by split_ifs <;> positivity) fun a => ?_
  unfold w; simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hp
  · rw [hp, ← Real.exp_add]; exact le_of_eq (congrArg Real.exp (by ring))
  · positivity

private lemma hasSum_fiber_aux {α : Type*} (g : α → ℕ) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hs : Summable f) :
    HasSum (fun r : ℕ => ∑' a : α, if g a = r then f a else 0) (∑' a : α, f a) := by
  let G : ℕ → α → ℝ := fun r a => if g a = r then f a else 0
  have hG_nn : ∀ r a, 0 ≤ G r a := fun r a => by dsimp [G]; split_ifs <;> [exact hf a; exact le_rfl]
  have hG_row : ∀ a : α, HasSum (fun r : ℕ => G r a) (f a) :=
    fun a => (hasSum_ite_eq (g a) (f a)).congr_fun fun r => by dsimp [G]; split_ifs <;> simp_all
  have hG_sum : Summable (Function.uncurry G) := by
    refine summable_of_sum_le (c := ∑' a : α, f a) (fun p => hG_nn p.1 p.2) fun S => ?_
    let SA := S.image Prod.snd; let SR := S.image Prod.fst
    calc ∑ p ∈ S, G p.1 p.2
        ≤ ∑ p ∈ SR ×ˢ SA, G p.1 p.2 := Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩)
          fun p _ _ => hG_nn p.1 p.2
      _ = ∑ a ∈ SA, ∑ r ∈ SR, G r a := by rw [Finset.sum_product_right]
      _ ≤ ∑ a ∈ SA, f a := Finset.sum_le_sum fun a _ =>
          ((hG_row a).summable.sum_le_tsum SR (fun r _ => hG_nn r a)).trans_eq (hG_row a).tsum_eq
      _ ≤ ∑' a : α, f a := hs.sum_le_tsum SA fun a _ => hf a
  have hG_col_s : ∀ r : ℕ, Summable (G r) :=
    fun r => hG_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  have hts : ∑' r : ℕ, ∑' a : α, G r a = ∑' a : α, f a :=
    hG_sum.tsum_comm.symm.trans (tsum_congr fun a => (hG_row a).tsum_eq)
  rw [← hts]
  exact (summable_of_sum_le (c := ∑' a : α, f a)
    (fun r => tsum_nonneg fun a => hG_nn r a) fun F => by
      rw [tsum_finset_sum_r F G fun r _ => hG_col_s r]
      exact Summable.tsum_le_tsum
        (fun a => ((hG_row a).summable.sum_le_tsum F (fun r _ => hG_nn r a)).trans_eq (hG_row a).tsum_eq)
        (summable_finset_sum_r F G fun r _ => hG_col_s r) hs).hasSum

lemma sum_Wfree_eq_Zcont_true {t b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    HasSum (Wfree t) (Zcont true t b) := by
  obtain ⟨hs, hz, _⟩ := summable_w_and_z_eq true ht hb
  rw [← hz]; unfold z
  have hfib := hasSum_fiber_aux number (w true t b) (fun a => by unfold w; split_ifs <;> positivity) hs
  refine hfib.congr_fun fun r => tsum_congr fun a => ?_
  unfold w; simp only [↓reduceIte]
  by_cases h1 : number a = r <;> by_cases h2 : a 0 = 0 <;> simp [h1, h2]

lemma sum_Wfree_eq_Tfree {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (p : ℕ) :
    ∑ r ∈ Finset.range (p + 1), Wfree t r = Tfree t p := by
  unfold Wfree Tfree
  rw [tsum_finset_sum_r (Finset.range (p + 1)) (fun r a => if number a = r ∧ a 0 = 0 then Real.exp (-t * energy a) else 0)
    fun r _ => summable_Wfree_term ht hb r]
  have hbij : ∀ a : O, a 0 ≤ p →
      ∑ r ∈ Finset.range (p + 1), (if number a = r ∧ a 0 = 0 then Real.exp (-t * energy a) else 0) =
      if a 0 = 0 ∧ number a ≤ p then Real.exp (-t * energy a) else 0 := fun a _ => by
    by_cases h0 : a 0 = 0
    · by_cases hle : number a ≤ p
      · rw [Finset.sum_eq_single (number a)]
        · simp [h0, hle]
        · intro r _ hr; simp [hr.symm]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) h
      · simp only [h0, hle, and_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun r hr => by simp [show number a ≠ r by have := Finset.mem_range.mp hr; omega]
    · simp [h0]
  have hrew : ∑' a : O, ∑ r ∈ Finset.range (p + 1),
      (if number a = r ∧ a 0 = 0 then Real.exp (-t * energy a) else 0) =
      ∑' a : O, if a 0 = 0 ∧ number a ≤ p then Real.exp (-t * energy a) else 0 :=
    tsum_congr fun a => by
      by_cases h0 : a 0 = 0
      · exact hbij a (by omega)
      · simp [h0]
  rw [hrew]
  let φ : {a : O // number a = p} → {a : O // a 0 = 0 ∧ number a ≤ p} :=
    fun a => ⟨a.1 - Finsupp.single 0 (a.1 0), by
      have hsub : (a.1 - Finsupp.single 0 (a.1 0)) + Finsupp.single 0 (a.1 0) = a.1 := by
        ext k; by_cases hk : k = 0 <;> simp [hk]
      have hn := congrArg number hsub
      rw [number_add, number_single, a.2] at hn
      exact ⟨by simp, by omega⟩⟩
  let ψ : {a : O // a 0 = 0 ∧ number a ≤ p} → {a : O // number a = p} :=
    fun a => ⟨a.1 + Finsupp.single 0 (p - number a.1), by
      rw [number_add, number_single]; have := a.2.2; omega⟩
  let e : {a : O // number a = p} ≃ {a : O // a 0 = 0 ∧ number a ≤ p} :=
    { toFun := φ
      invFun := ψ
      left_inv := fun ⟨a, ha⟩ => Subtype.ext (by
        have hsub : (a - Finsupp.single 0 (a 0)) + Finsupp.single 0 (a 0) = a := by
          ext k; by_cases hk : k = 0 <;> simp [hk]
        have hn := congrArg number hsub; rw [number_add, number_single, ha] at hn
        dsimp [φ, ψ]; rw [show p - number (a - Finsupp.single 0 (a 0)) = a 0 by omega, hsub])
      right_inv := fun ⟨a, h0, hle⟩ => Subtype.ext (by
        dsimp [φ, ψ]; ext k; by_cases hk : k = 0
        · subst hk; simp [h0]
        · simp [hk]) }
  have h1 : ∑' a : O, (if a 0 = 0 ∧ number a ≤ p then Real.exp (-t * energy a) else 0) =
      ∑' a : {a : O // a 0 = 0 ∧ number a ≤ p}, Real.exp (-t * energy a.1) := by
    rw [← tsum_subtype_eq_of_support_subset (f := fun a : O => if a 0 = 0 ∧ number a ≤ p then Real.exp (-t * energy a) else 0)
      (s := {a : O | a 0 = 0 ∧ number a ≤ p}) fun a ha => by by_contra h; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_imp] at ha; exact h ha.1]
    exact tsum_congr fun a => ite_eq_left a.2
  have h2 : ∑' a : O, (if number a = p then Real.exp (-t * energy a) else 0) =
      ∑' a : {a : O // number a = p}, Real.exp (-t * energy a.1) := by
    rw [← tsum_subtype_eq_of_support_subset (f := fun a : O => if number a = p then Real.exp (-t * energy a) else 0)
      (s := {a : O | number a = p}) fun a ha => by by_contra h; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_imp] at ha; exact h ha.1]
    exact tsum_congr fun a => ite_eq_left a.2
  rw [h1, h2, ← e.tsum_eq]
  refine tsum_congr fun ⟨a, ha⟩ => ?_
  have hsub : (a - Finsupp.single 0 (a 0)) + Finsupp.single 0 (a 0) = a := by
    ext k; by_cases hk : k = 0 <;> simp [hk]
  have he : energy (a - Finsupp.single 0 (a 0)) = energy a := by
    have := congrArg energy hsub
    rw [energy_add, energy_single, show eps 0 = 0 by unfold eps; simp, mul_zero, add_zero] at this
    exact this
  simp [e, φ, he]

lemma sum_exp_neg_b_Tfree_eq_Zcont_false {t b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    HasSum (fun p : ℕ => Real.exp (-b * (p : ℝ)) * Tfree t p) (Zcont false t b) := by
  obtain ⟨hs, hz, _⟩ := summable_w_and_z_eq false ht hb
  rw [← hz]; unfold z
  have hfib := hasSum_fiber_aux number (w false t b) (fun a => by unfold w; split_ifs <;> positivity) hs
  refine hfib.congr_fun fun p => ?_
  unfold Tfree; rw [← tsum_mul_left]; refine tsum_congr fun a => ?_
  unfold w; simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hp
  · rw [hp, ← Real.exp_add]; congr 1; ring
  · simp

/-- Almost-orthonormal Bessel inequality: if `|⟨v_a, v_b⟩ - δ_{a,b}| ≤ δ` on a finite set `S`,
    then `∑_{a ∈ S} ‖⟨u, v_a⟩‖² ≤ (1 + |S| δ) ‖u‖²`. -/
lemma bessel_almost_ortho {l p : ℕ} {α : Type*} (S : Finset α)
    (v : α → FerroSpinGap.HSec l p → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgram : ∀ a ∈ S, ∀ b ∈ S, ‖secInner (v a) (v b) - if a = b then 1 else 0‖ ≤ δ)
    (u : FerroSpinGap.HSec l p → ℂ) :
    ∑ a ∈ S, ‖secInner u (v a)‖ ^ 2 ≤ (1 + (S.card : ℝ) * δ) * secNormSq u := by
  let c : α → ℂ := fun a => secInner (v a) u
  let w : FerroSpinGap.HSec l p → ℂ := fun A => ∑ a ∈ S, c a * v a A
  let T : ℝ := ∑ a ∈ S, ‖c a‖ ^ 2
  have hT_eq : ∑ a ∈ S, ‖secInner u (v a)‖ ^ 2 = T := Finset.sum_congr rfl fun a _ => by
    have hconj : secInner u (v a) = star (secInner (v a) u) := by
      unfold secInner; rw [star_sum]; exact Finset.sum_congr rfl fun A _ => by rw [star_mul, star_star, mul_comm]
    rw [hconj, norm_star]
  rw [hT_eq]
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner_eq : secInner w u = (T : ℂ) := by
    unfold secInner; dsimp [w]
    calc ∑ A : FerroSpinGap.HSec l p, star (∑ a ∈ S, c a * v a A) * u A
        = ∑ A : FerroSpinGap.HSec l p, ∑ a ∈ S, star (c a * v a A) * u A :=
          Finset.sum_congr rfl fun A _ => by rw [star_sum, Finset.sum_mul]
      _ = ∑ a ∈ S, ∑ A : FerroSpinGap.HSec l p, star (c a * v a A) * u A := Finset.sum_comm
      _ = (T : ℂ) := by
        dsimp [T]; rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        calc ∑ A : FerroSpinGap.HSec l p, star (c a * v a A) * u A
            = star (c a) * ∑ A : FerroSpinGap.HSec l p, star (v a A) * u A := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ => by rw [star_mul, mul_comm (star (v a A)) _, mul_assoc]
          _ = star (c a) * c a := rfl
          _ = ((‖c a‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hw_sq : secNormSq w ≤ (1 + (S.card : ℝ) * δ) * T := by
    have h1 : (secNormSq w : ℂ) = ∑ a ∈ S, ∑ b ∈ S, star (c a) * c b * secInner (v a) (v b) := by
      unfold secNormSq secInner; dsimp [w]
      calc ((∑ A, ‖∑ a ∈ S, c a * v a A‖ ^ 2 : ℝ) : ℂ)
          = ∑ A, star (∑ a ∈ S, c a * v a A) * (∑ b ∈ S, c b * v b A) := by
            rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun A _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        _ = ∑ A, ∑ a ∈ S, ∑ b ∈ S, star (c a) * c b * (star (v a A) * v b A) :=
            Finset.sum_congr rfl fun A _ => by
              rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [star_mul]; ring
        _ = ∑ a ∈ S, ∑ b ∈ S, ∑ A, star (c a) * c b * (star (v a A) * v b A) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [← Finset.mul_sum]; simp only [Complex.star_def]
    have hsplit : (secNormSq w : ℂ) - (T : ℂ) =
        ∑ a ∈ S, ∑ b ∈ S, star (c a) * c b * (secInner (v a) (v b) - if a = b then 1 else 0) := by
      rw [h1]; dsimp [T]; rw [Complex.ofReal_sum]
      simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, mul_one]
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      · intro b _ hba; simp [hba.symm]
      · intro h; exact absurd ha h
    have hbd : |secNormSq w - T| ≤ (S.card : ℝ) * δ * T := by
      have : |secNormSq w - T| = ‖(secNormSq w : ℂ) - (T : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [this, hsplit]
      calc ‖∑ a ∈ S, ∑ b ∈ S, star (c a) * c b * (secInner (v a) (v b) - if a = b then 1 else 0)‖
          ≤ ∑ a ∈ S, ∑ b ∈ S, ‖c a‖ * ‖c b‖ * δ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => by
                rw [norm_mul, norm_mul, norm_star]
                exact mul_le_mul_of_nonneg_left (hgram a ha b hb) (by positivity)))
        _ = δ * (∑ a ∈ S, ‖c a‖) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by
              rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        _ ≤ δ * ((S.card : ℝ) * ∑ a ∈ S, ‖c a‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun a => ‖c a‖)
              simpa using hcs) hδ
        _ = (S.card : ℝ) * δ * T := by dsimp [T]; ring
    linarith [(abs_le.mp hbd).2]
  have hcs : T ^ 2 ≤ secNormSq w * secNormSq u := by
    have h1 := secInner_norm_le w u
    rw [hinner_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT_nn] at h1
    have h2 := pow_le_pow_left₀ hT_nn h1 2
    rwa [mul_pow, secNorm_sq, secNorm_sq] at h2
  by_cases hT0 : T = 0
  · rw [hT0]; exact mul_nonneg (by positivity) (secNormSq_nonneg u)
  · have hTpos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
    have hmul : T * T ≤ ((1 + (S.card : ℝ) * δ) * secNormSq u) * T :=
      calc T * T = T ^ 2 := (sq T).symm
        _ ≤ secNormSq w * secNormSq u := hcs
        _ ≤ ((1 + (S.card : ℝ) * δ) * T) * secNormSq u := mul_le_mul_of_nonneg_right hw_sq (secNormSq_nonneg u)
        _ = ((1 + (S.card : ℝ) * δ) * secNormSq u) * T := by ring
    exact le_of_mul_le_mul_right hmul hTpos

private lemma sec_heat_k (l r : ℕ) (t : ℝ) (i : Fin (FerroSpinGap.kDim l r)) :
    heatSec l r t *ᵥ (fun A => (((FerroSpinGap.kBasis l r i).1.ofLp A) : ℂ)) =
    (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) : ℂ) •
      (fun A => (((FerroSpinGap.kBasis l r i).1.ofLp A) : ℂ)) := by
  let kb := FerroSpinGap.kBasis l r
  let hH := FerroSpinGap.HMat_isHermitian l r
  let bH := hH.eigenvectorBasis
  let lamH := hH.eigenvalues
  have hzero : ∀ (j : FerroSpinGap.HSec l r),
      lamH j ≠ FerroSpinGap.kEval l r i → inner ℝ (kb i).1 (bH j) = 0 := fun j hne => by
    have hsym := FerroSpinGap.HEuc_isSymmetric l r (kb i).1 (bH j)
    have h1 : FerroSpinGap.HEuc l r (kb i).1 = FerroSpinGap.kEval l r i • (kb i).1 := by
      ext A; exact congrFun (FerroSpinGap.HK_kBasis l r i) A
    have h2 : FerroSpinGap.HEuc l r (bH j) = lamH j • bH j := by
      ext A; exact congrFun (hH.mulVec_eigenvectorBasis j) A
    rw [h1, h2, inner_smul_left, inner_smul_right] at hsym; simp only [conj_trivial] at hsym
    exact (mul_eq_zero.mp (by linarith : (FerroSpinGap.kEval l r i - lamH j) * inner ℝ (kb i).1 (bH j) = 0)).resolve_left
      (sub_ne_zero.mpr hne.symm)
  funext A; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp_rw [heatSec_apply_eigen bH lamH t (fun j => hH.mulVec_eigenvectorBasis j) A]
  rw [← Complex.ofReal_mul]
  have : ∑ B : FerroSpinGap.HSec l r, (∑ j, Real.exp (-t * R l ^ 2 * lamH j) * (bH j).ofLp A * (bH j).ofLp B) * (kb i).1.ofLp B =
      Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) * (kb i).1.ofLp A := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have heq_j : ∀ j : FerroSpinGap.HSec l r,
        ∑ B, Real.exp (-t * R l ^ 2 * lamH j) * (bH j).ofLp A * (bH j).ofLp B * (kb i).1.ofLp B =
        Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) * (inner ℝ (bH j) (kb i).1 * (bH j).ofLp A) := fun j => by
      have hin : inner ℝ (bH j) (kb i).1 = ∑ B, (bH j).ofLp B * (kb i).1.ofLp B := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
      rw [hin, Finset.sum_mul, Finset.mul_sum]
      by_cases he : lamH j = FerroSpinGap.kEval l r i
      · exact Finset.sum_congr rfl fun B _ => by rw [he]; ring
      · have hz := hzero j he; rw [real_inner_comm] at hz
        have hsum0 : ∑ B, (bH j).ofLp B * (kb i).1.ofLp B = 0 := by rw [← hin, hz]
        have hl0 : ∑ B, Real.exp (-t * R l ^ 2 * lamH j) * (bH j).ofLp A * (bH j).ofLp B * (kb i).1.ofLp B = 0 := by
          simp_rw [show ∀ B,
            Real.exp (-t * R l ^ 2 * lamH j) * (bH j).ofLp A * (bH j).ofLp B * (kb i).1.ofLp B =
            (Real.exp (-t * R l ^ 2 * lamH j) * (bH j).ofLp A) * ((bH j).ofLp B * (kb i).1.ofLp B) from fun _ => by ring]
          rw [← Finset.mul_sum, hsum0, mul_zero]
        have hr0 : ∑ B, Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) * ((bH j).ofLp B * (kb i).1.ofLp B * (bH j).ofLp A) = 0 := by
          simp_rw [show ∀ B,
            Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) * ((bH j).ofLp B * (kb i).1.ofLp B * (bH j).ofLp A) =
            (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) * (bH j).ofLp A) * ((bH j).ofLp B * (kb i).1.ofLp B) from fun _ => by ring]
          rw [← Finset.mul_sum, hsum0, mul_zero]
        rw [hl0, hr0]
    simp_rw [heq_j, ← Finset.mul_sum]; congr 1
    have hrepr := congrArg (fun x : FerroSpinGap.Vec l r => x.ofLp A) (bH.sum_repr (kb i).1)
    simpa [bH.repr_apply_apply] using hrepr
  rw [← this, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun B _ => by push_cast; rfl

private lemma sec_kBasis_orth (l r : ℕ) (i j : Fin (FerroSpinGap.kDim l r)) :
    secInner (fun A => (((FerroSpinGap.kBasis l r i).1.ofLp A) : ℂ))
      (fun A => (((FerroSpinGap.kBasis l r j).1.ofLp A) : ℂ)) = if i = j then 1 else 0 := by
  let kb := FerroSpinGap.kBasis l r
  have hreal : inner ℝ (kb i).1 (kb j).1 = if i = j then 1 else 0 := by
    change inner ℝ (kb i) (kb j) = _
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, kb.orthonormal.1 i, one_pow]
    · rw [ite_eq_right h, kb.orthonormal.2 h]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hreal
  unfold secInner
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hreal
  simp only [star_trivial, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul] at hc
  convert hc using 1
  · exact Finset.sum_congr rfl fun A _ => by rw [Complex.star_def, Complex.conj_ofReal, mul_comm]
  · by_cases h : i = j <;> simp [h]

private lemma sec_parseval (l r : ℕ) (t : ℝ) (u : FerroSpinGap.HSec l r → ℂ)
    (hre_ex : ∃ φ : FerroSpinGap.HSec l r → ℝ, φ ∈ FerroSpinGap.KSub l r ∧ ∀ A, (u A).re = φ A)
    (him_ex : ∃ ψ : FerroSpinGap.HSec l r → ℝ, ψ ∈ FerroSpinGap.KSub l r ∧ ∀ A, (u A).im = ψ A) :
    (secInner u (heatSec l r t *ᵥ u)).re =
    ∑ i : Fin (FerroSpinGap.kDim l r),
      Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) *
        ‖secInner (fun A => (((FerroSpinGap.kBasis l r i).1.ofLp A) : ℂ)) u‖ ^ 2 := by
  obtain ⟨φ, hφ, hre⟩ := hre_ex
  obtain ⟨ψ, hψ, him⟩ := him_ex
  let kb := FerroSpinGap.kBasis l r
  let uR : FerroSpinGap.KEuc l r := ⟨FerroSpinGap.toEuc l r φ, ⟨φ, hφ, rfl⟩⟩
  let uI : FerroSpinGap.KEuc l r := ⟨FerroSpinGap.toEuc l r ψ, ⟨ψ, hψ, rfl⟩⟩
  have hreal_coord : ∀ (w : FerroSpinGap.KEuc l r) (f : FerroSpinGap.HSec l r → ℝ)
      (_ : ∀ B, w.1.ofLp B = f B) (i : Fin (FerroSpinGap.kDim l r)),
      ((kb.repr w i : ℝ) : ℂ) = ∑ B, ((kb i).1.ofLp B : ℂ) * (f B : ℂ) := fun w f hw i => by
    have h0 : kb.repr w i = inner ℝ (kb i).1 w.1 := kb.repr_apply_apply w i
    rw [h0, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun B _ => by rw [hw B, mul_comm]
  have hc : ∀ i, secInner (fun B => ((kb i).1.ofLp B : ℂ)) u =
      ((kb.repr uR i : ℝ) : ℂ) + Complex.I * ((kb.repr uI i : ℝ) : ℂ) := fun i => by
    rw [hreal_coord uR (fun B => (u B).re) (fun B => (hre B).symm) i,
        hreal_coord uI (fun B => (u B).im) (fun B => (him B).symm) i,
        Finset.mul_sum, ← Finset.sum_add_distrib]
    unfold secInner
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal]
    have : u B = ((u B).re : ℂ) + ((u B).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
    conv_lhs => rw [this]
    ring
  have hexp : u = ∑ i : Fin (FerroSpinGap.kDim l r),
      secInner (fun A => ((kb i).1.ofLp A : ℂ)) u • (fun A => ((kb i).1.ofLp A : ℂ)) := by
    funext A; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hr := congrArg (fun x : FerroSpinGap.KEuc l r => x.1.ofLp A) (kb.sum_repr uR).symm
    have hi := congrArg (fun x : FerroSpinGap.KEuc l r => x.1.ofLp A) (kb.sum_repr uI).symm
    simp only [Submodule.coe_sum] at hr hi
    have hr' : φ A = ∑ i : Fin (FerroSpinGap.kDim l r), kb.repr uR i * (kb i).1.ofLp A := by
      simpa [uR, FerroSpinGap.toEuc_ofLp] using hr
    have hi' : ψ A = ∑ i : Fin (FerroSpinGap.kDim l r), kb.repr uI i * (kb i).1.ofLp A := by
      simpa [uI, FerroSpinGap.toEuc_ofLp] using hi
    have hu : u A = (φ A : ℂ) + Complex.I * (ψ A : ℂ) := by
      rw [← hre A, ← him A, mul_comm Complex.I, Complex.re_add_im]
    rw [hu, hr', hi', Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i]; push_cast; ring
  let c : Fin (FerroSpinGap.kDim l r) → ℂ := fun i => secInner (fun A => ((kb i).1.ofLp A : ℂ)) u
  let e : Fin (FerroSpinGap.kDim l r) → FerroSpinGap.HSec l r → ℂ := fun i A => ((kb i).1.ofLp A : ℂ)
  have hcalc : secInner (∑ i, c i • e i)
      (∑ j, (c j * (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r j) : ℂ)) • e j) =
      ((∑ i, Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    change ∑ A, star ((∑ i, c i • e i) A) * ((∑ j, (c j * (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r j) : ℂ)) • e j) A) = _
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]; rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have heq_j : ∀ j, ∑ A, star (c i * e i A) *
        ((c j * (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r j) : ℂ)) * e j A) =
        star (c i) * (c j * (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r j) : ℂ)) * secInner (e i) (e j) := fun j => by
      unfold secInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => by rw [star_mul]; ring
    rw [Finset.sum_congr rfl fun j _ => (heq_j j).trans (by rw [show secInner (e i) (e j) = if i = j then 1 else 0 from sec_kBasis_orth l r i j])]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [show star (c i) * (c i * (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) : ℂ)) =
        (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) : ℂ) * (c i * star (c i)) by ring,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hrhs : heatSec l r t *ᵥ (∑ i, c i • e i) =
      ∑ j, (c j * (Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r j) : ℂ)) • e j := by
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.mulVec_smul, show heatSec l r t *ᵥ e j = _ from sec_heat_k l r t j, smul_smul]
  conv_lhs => rw [show u = ∑ i, c i • e i from hexp, hrhs]
  rw [hcalc, Complex.ofReal_re]

private lemma sec_sum_heat_le_W {l r : ℕ} {α : Type*} (S : Finset α)
    (v : α → FerroSpinGap.HSec l r → ℂ) (δ t : ℝ) (hδ : 0 ≤ δ) (h2r : 2 * r ≤ V l)
    (hgr : ∀ a ∈ S, ∀ b' ∈ S, ‖secInner (v a) (v b') - if a = b' then 1 else 0‖ ≤ δ)
    (hmem_v : ∀ a ∈ S,
      (∃ φ, φ ∈ FerroSpinGap.KSub l r ∧ ∀ A, (v a A).re = φ A) ∧
      (∃ ψ, ψ ∈ FerroSpinGap.KSub l r ∧ ∀ A, (v a A).im = ψ A)) :
    ∑ a ∈ S, (secInner (v a) (heatSec l r t *ᵥ v a)).re ≤
      (1 + (S.card : ℝ) * δ) * FerroSpinGap.W l (t * R l ^ 2) r := by
  let kb := FerroSpinGap.kBasis l r
  calc ∑ a ∈ S, (secInner (v a) (heatSec l r t *ᵥ v a)).re
      = ∑ a ∈ S, ∑ i : Fin (FerroSpinGap.kDim l r),
          Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) *
            ‖secInner (fun A => ((kb i).1.ofLp A : ℂ)) (v a)‖ ^ 2 :=
        Finset.sum_congr rfl fun a ha => sec_parseval l r t (v a) (hmem_v a ha).1 (hmem_v a ha).2
    _ = ∑ i : Fin (FerroSpinGap.kDim l r),
          Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) *
            ∑ a ∈ S, ‖secInner (fun A => ((kb i).1.ofLp A : ℂ)) (v a)‖ ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i : Fin (FerroSpinGap.kDim l r),
          Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) *
            ((1 + (S.card : ℝ) * δ) * secNormSq (fun A => ((kb i).1.ofLp A : ℂ))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (bessel_almost_ortho S v δ hδ hgr _) (Real.exp_pos _).le
    _ = (1 + (S.card : ℝ) * δ) * ∑ i : Fin (FerroSpinGap.kDim l r),
          Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l r i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        have hkn : secNormSq (fun A => ((kb i).1.ofLp A : ℂ)) = 1 := by
          have h1 : ‖(kb i).1‖ = 1 := kb.orthonormal.1 i
          have h2 : ∑ A : FerroSpinGap.HSec l r, ((kb i).1.ofLp A) ^ 2 = 1 := by
            have := congrArg (· ^ 2) h1
            rw [one_pow, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
            simpa [Real.norm_eq_abs, sq_abs] using this
          unfold secNormSq; simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h2
        rw [hkn, mul_one]; ring
    _ = (1 + (S.card : ℝ) * δ) * FerroSpinGap.W l (t * R l ^ 2) r := by
        rw [FerroSpinGap.W_eq_sum_kEval l r h2r (t * R l ^ 2)]

private lemma liminf_W_quad_lim {t : ℝ} (ht : 0 < t) {r : ℕ}
    (a : {a : O // number a = r ∧ a 0 = 0})
    (v : (l : ℕ) → FerroSpinGap.HSec l r → ℂ)
    (htop : Filter.Tendsto (fun l : ℕ => secNorm (v l - psi l a.1 a.2.1))
      Filter.atTop (nhds 0))
    (hvn : Filter.Tendsto (fun l : ℕ => secNorm (v l))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun l : ℕ =>
      (secInner (v l) (heatSec l r t *ᵥ v l)).re)
      Filter.atTop (nhds (Real.exp (-t * energy a.1))) := by
  have hR_at : Filter.Tendsto R Filter.atTop Filter.atTop := by
    unfold R; exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hheat_norm : ∀ l : ℕ, ∀ u : FerroSpinGap.HSec l r → ℂ,
      secNorm (heatSec l r t *ᵥ u) ≤ secNorm u := fun l u => by
    have hc : (((-t * R l ^ 2 : ℝ) : ℂ)).re ≤ 0 := by rw [Complex.ofReal_re]; nlinarith [sq_nonneg (R l)]
    exact secMat_mulVec_norm_le_of_re_nonpos hc u
  have hheat_app : Filter.Tendsto (fun l : ℕ =>
      secNorm (heatSec l r t *ᵥ v l - (Real.exp (-t * enLat l a.1) : ℂ) • v l)) Filter.atTop (nhds 0) := by
    have hdu : Filter.Tendsto (fun l : ℕ => t * defectBound r a.1 / Real.sqrt (R l)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hR_at)
    have hbd : Filter.Tendsto (fun l : ℕ =>
        2 * secNorm (v l - psi l a.1 a.2.1) + t * defectBound r a.1 / Real.sqrt (R l)) Filter.atTop (nhds 0) := by
      simpa using (htop.const_mul 2).add hdu
    refine squeeze_zero (fun _ => secNorm_nonneg _) (fun l => ?_) hbd
    have hid : heatSec l r t *ᵥ v l - (Real.exp (-t * enLat l a.1) : ℂ) • v l =
        heatSec l r t *ᵥ (v l - psi l a.1 a.2.1) +
        (heatSec l r t *ᵥ psi l a.1 a.2.1 - (Real.exp (-t * enLat l a.1) : ℂ) • psi l a.1 a.2.1) +
        (Real.exp (-t * enLat l a.1) : ℂ) • (psi l a.1 a.2.1 - v l) := by
      funext A; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub]; ring
    rw [hid]
    have h1 := secNorm_add_le (heatSec l r t *ᵥ (v l - psi l a.1 a.2.1) +
      (heatSec l r t *ᵥ psi l a.1 a.2.1 - (Real.exp (-t * enLat l a.1) : ℂ) • psi l a.1 a.2.1))
      ((Real.exp (-t * enLat l a.1) : ℂ) • (psi l a.1 a.2.1 - v l))
    have h2 := secNorm_add_le (heatSec l r t *ᵥ (v l - psi l a.1 a.2.1))
      (heatSec l r t *ᵥ psi l a.1 a.2.1 - (Real.exp (-t * enLat l a.1) : ℂ) • psi l a.1 a.2.1)
    have h3 : secNorm ((Real.exp (-t * enLat l a.1) : ℂ) • (psi l a.1 a.2.1 - v l)) ≤
        secNorm (v l - psi l a.1 a.2.1) := by
      rw [secNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hle1 : Real.exp (-t * enLat l a.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [enLat_nonneg l a.1])
      have hrev : secNorm (psi l a.1 a.2.1 - v l) = secNorm (v l - psi l a.1 a.2.1) := secNorm_sub_comm _ _
      rw [hrev]; exact mul_le_of_le_one_left (secNorm_nonneg _) hle1
    linarith [hheat_norm l (v l - psi l a.1 a.2.1), heatSec_psi_approx l a.1 a.2.1 ht.le]
  have hmain_lim : Filter.Tendsto (fun l : ℕ => Real.exp (-t * enLat l a.1) * secNormSq (v l))
      Filter.atTop (nhds (Real.exp (-t * energy a.1))) := by
    have h1 := ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds (x := -t)).mul (tendsto_enLat a.1)))
    have h2 := hvn.pow 2
    simpa [secNorm_sq] using h1.mul h2
  have herr_bd : ∀ l : ℕ,
      |(secInner (v l) (heatSec l r t *ᵥ v l)).re - Real.exp (-t * enLat l a.1) * secNormSq (v l)| ≤
      secNorm (v l) * secNorm (heatSec l r t *ᵥ v l - (Real.exp (-t * enLat l a.1) : ℂ) • v l) := fun l => by
    have hsub : (secInner (v l) (heatSec l r t *ᵥ v l)).re - Real.exp (-t * enLat l a.1) * secNormSq (v l) =
        (secInner (v l) (heatSec l r t *ᵥ v l - (Real.exp (-t * enLat l a.1) : ℂ) • v l)).re := by
      rw [secInner_sub_right, Complex.sub_re, secInner_smul_real, Complex.ofReal_re]
    rw [hsub]
    exact (Complex.abs_re_le_norm _).trans (secInner_norm_le _ _)
  have herr_lim : Filter.Tendsto (fun l : ℕ =>
      |(secInner (v l) (heatSec l r t *ᵥ v l)).re - Real.exp (-t * enLat l a.1) * secNormSq (v l)|)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ => abs_nonneg _) herr_bd (by simpa using hvn.mul hheat_app)
  have h0 : Filter.Tendsto (fun l : ℕ =>
      (secInner (v l) (heatSec l r t *ᵥ v l)).re - Real.exp (-t * enLat l a.1) * secNormSq (v l))
      Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using herr_lim)
  simpa using h0.add hmain_lim

private lemma liminf_W_gram_ev {r : ℕ} (a b' : {a : O // number a = r ∧ a 0 = 0})
    (va vb : (l : ℕ) → FerroSpinGap.HSec l r → ℂ)
    (htopa : Filter.Tendsto (fun l : ℕ => secNorm (va l - psi l a.1 a.2.1)) Filter.atTop (nhds 0))
    (htopb : Filter.Tendsto (fun l : ℕ => secNorm (vb l - psi l b'.1 b'.2.1)) Filter.atTop (nhds 0))
    (hpsina : Filter.Tendsto (fun l : ℕ => secNorm (psi l a.1 a.2.1)) Filter.atTop (nhds 1))
    (hvnb : Filter.Tendsto (fun l : ℕ => secNorm (vb l)) Filter.atTop (nhds 1))
    (hV_at : Filter.Tendsto (fun l : ℕ => (V l : ℝ)) Filter.atTop Filter.atTop)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    ∀ᶠ l : ℕ in Filter.atTop, ‖secInner (va l) (vb l) - if a = b' then 1 else 0‖ ≤ δ := by
  have hpsi : Filter.Tendsto (fun l : ℕ =>
      ‖secInner (psi l a.1 a.2.1) (psi l b'.1 b'.2.1) - if a = b' then 1 else 0‖) Filter.atTop (nhds 0) := by
    let M1 : ℕ := a.1.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs
    let M2 : ℕ := b'.1.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs
    let M : ℕ := max M1 M2
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨2 * M, fun l hl => by
        have h := psi_inner_eq l a.1 b'.1 a.2.1 b'.2.1 fun k1 hk1 k2 hk2 i => by
          have h1 : (k1 i).natAbs ≤ M1 := (Finset.le_sup (f := fun i : Fin 3 => (k1 i).natAbs) (Finset.mem_univ i)).trans
            (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk1)
          have h2 : (k2 i).natAbs ≤ M2 := (Finset.le_sup (f := fun i : Fin 3 => (k2 i).natAbs) (Finset.mem_univ i)).trans
            (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk2)
          have hM1 : M1 ≤ M := le_max_left M1 M2
          have hM2 : M2 ≤ M := le_max_right M1 M2
          omega
        have heq : (if a = b' then (1 : ℂ) else 0) = if a.1 = b'.1 then 1 else 0 := by
          by_cases h1 : a = b'
          · simp [h1]
          · simp [h1, show a.1 ≠ b'.1 from fun h => h1 (Subtype.ext h)]
        rwa [heq]⟩)
      (tendsto_const_nhds.div_atTop hV_at)
  have hdiff : Filter.Tendsto (fun l : ℕ =>
      secNorm (va l - psi l a.1 a.2.1) * secNorm (vb l) +
      secNorm (psi l a.1 a.2.1) * secNorm (vb l - psi l b'.1 b'.2.1)) Filter.atTop (nhds 0) := by
    simpa using (htopa.mul hvnb).add (hpsina.mul htopb)
  have htot_bd : ∀ l : ℕ, ‖secInner (va l) (vb l) - if a = b' then 1 else 0‖ ≤
      (secNorm (va l - psi l a.1 a.2.1) * secNorm (vb l) +
        secNorm (psi l a.1 a.2.1) * secNorm (vb l - psi l b'.1 b'.2.1)) +
      ‖secInner (psi l a.1 a.2.1) (psi l b'.1 b'.2.1) - if a = b' then 1 else 0‖ := fun l => by
    have htri : secInner (va l) (vb l) - (if a = b' then 1 else 0) =
        secInner (va l - psi l a.1 a.2.1) (vb l) +
        secInner (psi l a.1 a.2.1) (vb l - psi l b'.1 b'.2.1) +
        (secInner (psi l a.1 a.2.1) (psi l b'.1 b'.2.1) - if a = b' then 1 else 0) := by
      unfold secInner; simp_rw [Pi.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [htri]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (secInner_norm_le _ _) (secInner_norm_le _ _))) le_rfl)
  have htot : Filter.Tendsto (fun l : ℕ =>
      ‖secInner (va l) (vb l) - if a = b' then 1 else 0‖) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ => norm_nonneg _) htot_bd (by simpa using hdiff.add hpsi)
  exact (htot.eventually (gt_mem_nhds hδ_pos)).mono fun _ h => h.le

private lemma liminf_W_top_lim {r : ℕ} (a : {a : O // number a = r ∧ a 0 = 0})
    (hV_at : Filter.Tendsto (fun l : ℕ => (V l : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun l : ℕ => secNorm (topSec l r *ᵥ psi l a.1 a.2.1 - psi l a.1 a.2.1))
      Filter.atTop (nhds 0) := by
  have hden_at : Filter.Tendsto (fun l : ℕ => Real.sqrt ((V l : ℝ) * ((V l : ℝ) - 2 * (r : ℝ) + 2)))
      Filter.atTop Filter.atTop :=
    tendsto_sqrt_atTop.comp (Filter.tendsto_atTop.mpr fun c => by
      filter_upwards [hV_at.eventually_ge_atTop (max c 0), hV_at.eventually_ge_atTop (2 * (r : ℝ))] with l h1 h2
      nlinarith [le_max_left c 0, le_max_right c 0])
  let M : ℕ := a.1.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => secNorm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨max (2 * r) (M + 1), fun l hl => by
      have h2r : 2 * r ≤ V l := ((le_max_left _ _).trans hl).trans (by
        unfold V; exact (Nat.le_add_right l 3).trans (Nat.le_self_pow (by omega) _))
      have hsup : ∀ k ∈ a.1.support, ∀ i : Fin 3, (k i).natAbs < l + 3 := fun k hk i => by
        have := (Finset.le_sup (f := fun i : Fin 3 => (k i).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk)
        have := (le_max_right _ _).trans hl; omega
      exact topSec_psi_approx_of_zero_eq h2r a.1 a.2.1 a.2.2 hsup⟩)
    (tendsto_const_nhds.div_atTop hden_at)

private lemma liminf_W_psi_norm {r : ℕ} (a : {a : O // number a = r ∧ a 0 = 0})
    (hV_at : Filter.Tendsto (fun l : ℕ => (V l : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun l : ℕ => secNorm (psi l a.1 a.2.1)) Filter.atTop (nhds 1) := by
  let M : ℕ := a.1.support.sup fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs
  have hsq : Filter.Tendsto (fun l : ℕ => secNormSq (psi l a.1 a.2.1)) Filter.atTop (nhds 1) := by
    have hd : Filter.Tendsto (fun l : ℕ => ‖secInner (psi l a.1 a.2.1) (psi l a.1 a.2.1) - 1‖) Filter.atTop (nhds 0) :=
      squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨2 * M, fun l hl => by
          have h := psi_inner_eq l a.1 a.1 a.2.1 a.2.1 fun k1 hk1 k2 hk2 i => by
            have h1 := (Finset.le_sup (f := fun i : Fin 3 => (k1 i).natAbs) (Finset.mem_univ i)).trans
              (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk1)
            have h2 := (Finset.le_sup (f := fun i : Fin 3 => (k2 i).natAbs) (Finset.mem_univ i)).trans
              (Finset.le_sup (f := fun k => Finset.univ.sup fun i : Fin 3 => (k i).natAbs) hk2)
            omega
          simpa using h⟩)
        (tendsto_const_nhds.div_atTop hV_at)
    have hre : Filter.Tendsto (fun l : ℕ => |secNormSq (psi l a.1 a.2.1) - 1|) Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ => abs_nonneg _) (fun l => by
        have hs : secInner (psi l a.1 a.2.1) (psi l a.1 a.2.1) = (secNormSq (psi l a.1 a.2.1) : ℂ) := by
          unfold secInner secNormSq; rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun A _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hs, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]) hd
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hre)
  have h := (Real.continuous_sqrt.tendsto 1).comp hsq
  rw [Real.sqrt_one] at h
  exact h

private def topPsi (l r : ℕ) (a : {a : O // number a = r ∧ a 0 = 0}) :
    FerroSpinGap.HSec l r → ℂ := topSec l r *ᵥ psi l a.1 a.2.1

private lemma topPsi_mem_KSub {l r : ℕ} (h2r : 2 * r ≤ V l)
    (a : {a : O // number a = r ∧ a 0 = 0}) :
    (∃ φ, φ ∈ FerroSpinGap.KSub l r ∧ ∀ A, (topPsi l r a A).re = φ A) ∧
    (∃ ψ, ψ ∈ FerroSpinGap.KSub l r ∧ ∀ A, (topPsi l r a A).im = ψ A) :=
  ⟨⟨topMat l r *ᵥ fun B => (psi l a.1 a.2.1 B).re, topMat_mulVec_mem_KSub h2r _,
      fun A => by simp [topPsi, Matrix.mulVec, dotProduct, topSec, Complex.re_sum]⟩,
   ⟨topMat l r *ᵥ fun B => (psi l a.1 a.2.1 B).im, topMat_mulVec_mem_KSub h2r _,
      fun A => by simp [topPsi, Matrix.mulVec, dotProduct, topSec, Complex.im_sum]⟩⟩

private lemma liminf_W_v_norm {r : ℕ} (a : {a : O // number a = r ∧ a 0 = 0})
    (v : (l : ℕ) → FerroSpinGap.HSec l r → ℂ)
    (htop : Filter.Tendsto (fun l : ℕ => secNorm (v l - psi l a.1 a.2.1)) Filter.atTop (nhds 0))
    (hpsina : Filter.Tendsto (fun l : ℕ => secNorm (psi l a.1 a.2.1)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun l : ℕ => secNorm (v l)) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun l : ℕ => |secNorm (v l) - secNorm (psi l a.1 a.2.1)|) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun l => abs_le.mpr ⟨by
      have h := secNorm_add_le (v l) (psi l a.1 a.2.1 - v l)
      have hrev : secNorm (psi l a.1 a.2.1 - v l) = secNorm (v l - psi l a.1 a.2.1) :=
        secNorm_sub_comm _ _
      rw [show v l + (psi l a.1 a.2.1 - v l) = psi l a.1 a.2.1 by funext A; simp, hrev] at h; linarith,
      by
      have h := secNorm_add_le (v l - psi l a.1 a.2.1) (psi l a.1 a.2.1)
      rw [show (v l - psi l a.1 a.2.1) + psi l a.1 a.2.1 = v l by funext A; simp] at h; linarith⟩) htop
  have h1 : Filter.Tendsto (fun l : ℕ => secNorm (v l) - secNorm (psi l a.1 a.2.1)) Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0)
  simpa using h1.add hpsina

private lemma exists_finset_Wfree_ge {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (r : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset {a : O // number a = r ∧ a 0 = 0},
      Wfree t r - ε / 2 ≤ ∑ a ∈ S, Real.exp (-t * energy a.1) ∧
      ∑ a ∈ S, Real.exp (-t * energy a.1) ≤ Wfree t r := by
  have hsub_s : Summable (fun a : {a : O // number a = r ∧ a 0 = 0} => Real.exp (-t * energy a.1)) :=
    ((summable_Wfree_term ht hb r).subtype (fun a : O => number a = r ∧ a 0 = 0)).congr fun a => ite_eq_left a.2
  have hts_sub : Wfree t r = ∑' a : {a : O // number a = r ∧ a 0 = 0}, Real.exp (-t * energy a.1) := by
    unfold Wfree
    rw [← tsum_subtype_eq_of_support_subset (f := fun a : O => if number a = r ∧ a 0 = 0 then Real.exp (-t * energy a) else 0)
      (s := {a : O | number a = r ∧ a 0 = 0}) fun a ha => by by_contra h; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_imp] at ha; exact h ha.1]
    exact tsum_congr fun a => ite_eq_left a.2
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (hsub_s.hasSum.eventually (Ioi_mem_nhds (by linarith [hts_sub] : Wfree t r - ε / 2 < _)))
  exact ⟨S, (hS S le_rfl).le, by rw [hts_sub]; exact hsub_s.sum_le_tsum S fun _ _ => (Real.exp_pos _).le⟩

private lemma arith_W_lb {Wf W sd ε : ℝ} (hW : 0 ≤ W) (hWf : 0 ≤ Wf) (hε : 0 < ε)
    (h1d : sd ≤ ε / (8 * (Wf + 1))) (hlow : Wf - 3 * ε / 4 ≤ (1 + sd) * W) : Wf - ε ≤ W := by
  by_contra hlt; push Not at hlt
  have hW_le : W < Wf := by linarith
  have hprod : sd * W ≤ ε / 8 :=
    calc sd * W ≤ (ε / (8 * (Wf + 1))) * (Wf + 1) := mul_le_mul h1d (by linarith) hW (by positivity)
      _ = ε / 8 := by field_simp [show (Wf + 1) ≠ 0 by positivity]
  linarith

private lemma liminf_W_from_S {t Wf : ℝ} (ht : 0 < t) {r : ℕ}
    (S : Finset {a : O // number a = r ∧ a 0 = 0})
    (v : (l : ℕ) → {a : O // number a = r ∧ a 0 = 0} → FerroSpinGap.HSec l r → ℂ)
    (hWf_nn : 0 ≤ Wf) {ε : ℝ} (hε : 0 < ε)
    (hS : Wf - ε / 2 ≤ ∑ a ∈ S, Real.exp (-t * energy a.1))
    (hsum_free_le : ∑ a ∈ S, Real.exp (-t * energy a.1) ≤ Wf)
    (hV_at : Filter.Tendsto (fun l : ℕ => (V l : ℝ)) Filter.atTop Filter.atTop)
    (htop_lim : ∀ a ∈ S, Filter.Tendsto (fun l : ℕ => secNorm (v l a - psi l a.1 a.2.1)) Filter.atTop (nhds 0))
    (hpsi_norm_lim : ∀ a ∈ S, Filter.Tendsto (fun l : ℕ => secNorm (psi l a.1 a.2.1)) Filter.atTop (nhds 1))
    (hmem_v : ∀ l, 2 * r ≤ V l → ∀ a ∈ S,
      (∃ φ, φ ∈ FerroSpinGap.KSub l r ∧ ∀ A, (v l a A).re = φ A) ∧
      (∃ ψ, ψ ∈ FerroSpinGap.KSub l r ∧ ∀ A, (v l a A).im = ψ A)) :
    ∃ L : ℕ, ∀ l ≥ L, Wf - ε ≤ FerroSpinGap.W l (t * R l ^ 2) r := by
  let δ : ℝ := ε / (8 * (S.card + 1 : ℝ) * (Wf + 1))
  have hδ_pos : 0 < δ := by positivity
  have hv_norm_lim : ∀ a ∈ S, Filter.Tendsto (fun l : ℕ => secNorm (v l a)) Filter.atTop (nhds 1) :=
    fun a ha => liminf_W_v_norm a (fun l => v l a) (htop_lim a ha) (hpsi_norm_lim a ha)
  have hgram_lim : ∀ a ∈ S, ∀ b' ∈ S, ∀ᶠ l : ℕ in Filter.atTop,
      ‖secInner (v l a) (v l b') - if a = b' then 1 else 0‖ ≤ δ :=
    fun a ha b' hb' => liminf_W_gram_ev a b' (fun l => v l a) (fun l => v l b')
      (htop_lim a ha) (htop_lim b' hb') (hpsi_norm_lim a ha) (hv_norm_lim b' hb') hV_at hδ_pos
  have hquad_lim : ∀ a ∈ S, Filter.Tendsto (fun l : ℕ =>
      (secInner (v l a) (heatSec l r t *ᵥ v l a)).re) Filter.atTop (nhds (Real.exp (-t * energy a.1))) :=
    fun a ha => liminf_W_quad_lim ht a (fun l => v l a) (htop_lim a ha) (hv_norm_lim a ha)
  have hsum_quad : Filter.Tendsto (fun l : ℕ =>
      ∑ a ∈ S, (secInner (v l a) (heatSec l r t *ᵥ v l a)).re)
      Filter.atTop (nhds (∑ a ∈ S, Real.exp (-t * energy a.1))) :=
    tendsto_finset_sum_r S _ _ hquad_lim
  have hev_gram : ∀ᶠ l : ℕ in Filter.atTop,
      ∀ a ∈ S, ∀ b' ∈ S, ‖secInner (v l a) (v l b') - if a = b' then 1 else 0‖ ≤ δ :=
    (Filter.eventually_all_finset S).mpr fun a ha => (Filter.eventually_all_finset S).mpr fun b' hb' =>
      hgram_lim a ha b' hb'
  have hev_2r : ∀ᶠ l : ℕ in Filter.atTop, 2 * r ≤ V l :=
    Filter.eventually_atTop.mpr ⟨2 * r, fun l hl => hl.trans (by
      unfold V; exact (Nat.le_add_right l 3).trans (Nat.le_self_pow (by omega) _))⟩
  have hev_low : ∀ᶠ l : ℕ in Filter.atTop,
      (∑ a ∈ S, Real.exp (-t * energy a.1)) - ε / 4 ≤
      ∑ a ∈ S, (secInner (v l a) (heatSec l r t *ᵥ v l a)).re :=
    (hsum_quad.eventually (Ioi_mem_nhds (by linarith))).mono fun _ h => h.le
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hev_gram.and (hev_2r.and hev_low))
  refine ⟨L, fun l hl => ?_⟩
  obtain ⟨hgr, h2r, hlo⟩ := hL l hl
  have hsum_le_W : ∑ a ∈ S, (secInner (v l a) (heatSec l r t *ᵥ v l a)).re ≤
      (1 + (S.card : ℝ) * δ) * FerroSpinGap.W l (t * R l ^ 2) r :=
    @sec_sum_heat_le_W l r {a : O // number a = r ∧ a 0 = 0} S (v l) δ t hδ_pos.le h2r
      (fun a ha b' hb' => by
        have h := hgr a ha b' hb'
        by_cases he : a = b' <;> simpa [he] using h)
      (hmem_v l h2r)
  have h1d : (S.card : ℝ) * δ ≤ ε / (8 * (Wf + 1)) := by
    dsimp [δ]
    calc (S.card : ℝ) * (ε / (8 * ((S.card : ℝ) + 1) * (Wf + 1)))
        ≤ ((S.card : ℝ) + 1) * (ε / (8 * ((S.card : ℝ) + 1) * (Wf + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
      _ = ε / (8 * (Wf + 1)) := by field_simp [show ((S.card : ℝ) + 1) ≠ 0 by positivity, show (Wf + 1) ≠ 0 by positivity]
  have hlow : Wf - 3 * ε / 4 ≤ (1 + (S.card : ℝ) * δ) * FerroSpinGap.W l (t * R l ^ 2) r :=
    (show Wf - 3 * ε / 4 ≤ (∑ a ∈ S, Real.exp (-t * energy a.1)) - ε / 4 by linarith only [hS, hε]).trans
      (hlo.trans hsum_le_W)
  exact arith_W_lb (W_nonneg l r h2r _) hWf_nn hε h1d hlow

lemma liminf_W_ge_Wfree {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (r : ℕ) :
    ∀ ε > 0, ∃ L : ℕ, ∀ l ≥ L, Wfree t r - ε ≤ FerroSpinGap.W l (t * R l ^ 2) r := by
  intro ε hε
  obtain ⟨S, hS, hsum_free_le⟩ := exists_finset_Wfree_ge ht hb r hε
  have hW_nn_free : 0 ≤ Wfree t r := tsum_nonneg fun _ => by split_ifs <;> positivity
  have hR_at : Filter.Tendsto R Filter.atTop Filter.atTop := by
    unfold R; exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hV_at : Filter.Tendsto (fun l : ℕ => (V l : ℝ)) Filter.atTop Filter.atTop := by
    simp_rw [V_eq_R_pow]; exact (Filter.tendsto_pow_atTop (by omega : 3 ≠ 0)).comp hR_at
  exact liminf_W_from_S ht S (fun l => topPsi l r) hW_nn_free hε hS hsum_free_le hV_at
    (fun a _ => liminf_W_top_lim a hV_at)
    (fun a _ => liminf_W_psi_norm a hV_at)
    (fun _ h2r a _ => topPsi_mem_KSub h2r a)

lemma tendsto_W_eq {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (r₀ : ℕ) :
    Filter.Tendsto (fun l : ℕ => FerroSpinGap.W l (t * R l ^ 2) r₀)
      Filter.atTop (nhds (Wfree t r₀)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hpart := tendsto_part_true ht hb
  have hZsum := sum_Wfree_eq_Zcont_true ht hb
  have hZ_pos : 0 < Zcont true t b := Real.exp_pos _
  let δ : ℝ := ε / (16 * (Zcont true t b + ε + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_half : δ ≤ 1 / 2 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨R1, hR1⟩ := Filter.eventually_atTop.mp (hZsum.eventually (Ioi_mem_nhds (by linarith : Zcont true t b - ε / 16 < _)))
  let R0 : ℕ := max r₀ (R1.sup id)
  have hW_free_nn : ∀ r, 0 ≤ Wfree t r := fun r => tsum_nonneg fun _ => by split_ifs <;> positivity
  have hR0_sum : Zcont true t b - ε / 16 ≤ ∑ r ∈ Finset.range (R0 + 1), Wfree t r :=
    (hR1 (Finset.range (R0 + 1)) fun x hx =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hx).trans (le_max_right _ _)))).le
  have hlow_all : ∀ᶠ l : ℕ in Filter.atTop, ∀ r ∈ Finset.range (R0 + 1),
      Wfree t r - ε / (16 * (R0 + 1 : ℝ)) ≤ FerroSpinGap.W l (t * R l ^ 2) r :=
    (Filter.eventually_all_finset (Finset.range (R0 + 1))).mpr fun r _ =>
      Filter.eventually_atTop.mpr (liminf_W_ge_Wfree ht hb r (ε / (16 * (R0 + 1 : ℝ))) (by positivity))
  have hlow_r0 : ∀ᶠ l : ℕ in Filter.atTop,
      Wfree t r₀ - ε / 2 ≤ FerroSpinGap.W l (t * R l ^ 2) r₀ :=
    Filter.eventually_atTop.mpr (liminf_W_ge_Wfree ht hb r₀ (ε / 2) (by linarith))
  have hpart_hi : ∀ᶠ l : ℕ in Filter.atTop,
      (Matrix.trace (heat l t)).re / ((V l : ℝ) + 1) ≤ Zcont true t b + ε / 16 :=
    (hpart.eventually (Iio_mem_nhds (by linarith))).mono fun _ h => h.le
  have hV_at : Filter.Tendsto (fun l : ℕ => (V l : ℝ)) Filter.atTop Filter.atTop := by
    simp_rw [V_eq_R_pow]
    exact (Filter.tendsto_pow_atTop (by omega : 3 ≠ 0)).comp
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hcoeff_ev : ∀ᶠ l : ℕ in Filter.atTop,
      R0 ≤ V l / 2 ∧
      ∀ r ∈ Finset.range (R0 + 1), 1 - δ ≤ ((V l : ℝ) - 2 * r + 1) / ((V l : ℝ) + 1) := by
    refine Filter.eventually_atTop.mpr ?_
    obtain ⟨L1, hL1⟩ := Filter.eventually_atTop.mp
      (hV_at.eventually_ge_atTop (max (2 * (R0 : ℝ) + 2) (2 * (R0 : ℝ) / δ)))
    refine ⟨L1, fun l hl => ⟨?_, fun r hr => ?_⟩⟩
    · have := (le_max_left _ _).trans (hL1 l hl)
      have hv : 2 * R0 ≤ V l := by exact_mod_cast (by linarith : (2 * R0 : ℝ) ≤ V l)
      omega
    · have hrle : (r : ℝ) ≤ R0 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hvb : 2 * (R0 : ℝ) / δ ≤ (V l : ℝ) := (le_max_right _ _).trans (hL1 l hl)
      have h1 : 2 * (r : ℝ) / ((V l : ℝ) + 1) ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        have : 2 * (R0 : ℝ) ≤ (V l : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hvb
        nlinarith
      have hrew : ((V l : ℝ) - 2 * r + 1) / ((V l : ℝ) + 1) = 1 - 2 * (r : ℝ) / ((V l : ℝ) + 1) := by
        have hne : (V l : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [hrew]; linarith
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hlow_all.and (hlow_r0.and (hpart_hi.and hcoeff_ev)))
  refine ⟨L, fun l hl => ?_⟩
  obtain ⟨hlo_all, hlo0, hhi, hR0V, hcf⟩ := hL l hl
  have hpart_eq : (Matrix.trace (heat l t)).re / ((V l : ℝ) + 1) =
      ∑ r ∈ Finset.range (V l / 2 + 1),
        (((V l : ℝ) - 2 * r + 1) / ((V l : ℝ) + 1)) * FerroSpinGap.W l (t * R l ^ 2) r := by
    rw [trace_heat_eq_sum_sectors, Complex.re_sum]
    simp_rw [Complex.ofReal_re]
    rw [← sum_W_eq_sum_bg_fix, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by rw [mul_div_right_comm]
  have htrunc : ∑ r ∈ Finset.range (R0 + 1),
      (((V l : ℝ) - 2 * r + 1) / ((V l : ℝ) + 1)) * FerroSpinGap.W l (t * R l ^ 2) r ≤
      (Matrix.trace (heat l t)).re / ((V l : ℝ) + 1) := by
    rw [hpart_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun r hr _ => ?_
    have h2r : 2 * r ≤ V l := by have := Finset.mem_range.mp hr; omega
    exact mul_nonneg (div_nonneg (by linarith [show (2 : ℝ) * r ≤ V l by exact_mod_cast h2r]) (by positivity))
      (W_nonneg l r h2r _)
  have hdrop : (1 - δ) * ∑ r ∈ Finset.range (R0 + 1), FerroSpinGap.W l (t * R l ^ 2) r ≤
      Zcont true t b + ε / 16 :=
    calc _ = ∑ r ∈ Finset.range (R0 + 1), (1 - δ) * FerroSpinGap.W l (t * R l ^ 2) r := Finset.mul_sum _ _ _
      _ ≤ ∑ r ∈ Finset.range (R0 + 1), (((V l : ℝ) - 2 * r + 1) / ((V l : ℝ) + 1)) * FerroSpinGap.W l (t * R l ^ 2) r :=
          Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (hcf r hr)
            (W_nonneg l r (by have := Finset.mem_range.mp hr; omega) _)
      _ ≤ Zcont true t b + ε / 16 := htrunc.trans hhi
  have hsum_ub : ∑ r ∈ Finset.range (R0 + 1), FerroSpinGap.W l (t * R l ^ 2) r ≤
      Zcont true t b + ε / 4 := by
    have h1 : (1 - δ) * (Zcont true t b + ε / 4) ≥ Zcont true t b + ε / 16 := by
      have hmul : δ * (Zcont true t b + ε / 4) ≤ ε / 16 := by
        dsimp [δ]
        calc (ε / (16 * (Zcont true t b + ε + 1))) * (Zcont true t b + ε / 4)
            ≤ (ε / (16 * (Zcont true t b + ε + 1))) * (Zcont true t b + ε + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε / 16 := by field_simp [show (Zcont true t b + ε + 1) ≠ 0 by positivity]
      linarith
    nlinarith
  have hr0_mem : r₀ ∈ Finset.range (R0 + 1) := Finset.mem_range.mpr (by omega)
  have hrest_lb : (∑ r ∈ Finset.range (R0 + 1), Wfree t r) - Wfree t r₀ - ε / 16 ≤
      (∑ r ∈ Finset.range (R0 + 1), FerroSpinGap.W l (t * R l ^ 2) r) - FerroSpinGap.W l (t * R l ^ 2) r₀ := by
    rw [← Finset.sum_erase_add _ _ hr0_mem, ← Finset.sum_erase_add _ _ hr0_mem, add_sub_cancel_right, add_sub_cancel_right]
    have h1 := Finset.sum_le_sum (s := (Finset.range (R0 + 1)).erase r₀) fun r hr => hlo_all r (Finset.mem_of_mem_erase hr)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : (((Finset.range (R0 + 1)).erase r₀).card : ℝ) ≤ (R0 : ℝ) + 1 := by
      have : ((Finset.range (R0 + 1)).erase r₀).card ≤ R0 + 1 :=
        (Finset.card_erase_le).trans_eq (Finset.card_range (R0 + 1))
      exact_mod_cast this
    have hterm : (((Finset.range (R0 + 1)).erase r₀).card : ℝ) * (ε / (16 * ((R0 : ℝ) + 1))) ≤ ε / 16 := by
      calc _ ≤ ((R0 : ℝ) + 1) * (ε / (16 * ((R0 : ℝ) + 1))) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ε / 16 := by field_simp [show ((R0 : ℝ) + 1) ≠ 0 by positivity]
    linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

lemma tendsto_trace_heatSec_eq {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (p : ℕ) :
    Filter.Tendsto (fun l : ℕ => (Matrix.trace (heatSec l p t)).re)
      Filter.atTop (nhds (Tfree t p)) := by
  have heq : (fun l : ℕ => (Matrix.trace (heatSec l p t)).re) =
      fun l : ℕ => ∑ r ∈ Finset.range (p + 1), FerroSpinGap.W l (t * R l ^ 2) r := funext fun l => by
    rw [trace_heatSec_eq_bg, Complex.ofReal_re, bg_fix_eq_sum_W]
  rw [heq, ← sum_Wfree_eq_Tfree ht hb p]
  exact tendsto_finset_sum_r _ _ _ fun r _ => tendsto_W_eq ht hb r

lemma tendsto_part_false {t b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    Filter.Tendsto (fun l : ℕ => ∑ A : Q l, Real.exp (-b * A.card) * (heat l t A A).re)
      Filter.atTop (nhds (Zcont false t b)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨CT, hCT, L0, hL0⟩ := trace_heatSec_uniform_bound ht
  have hZ := sum_exp_neg_b_Tfree_eq_Zcont_false ht hb
  have hgeom : Summable (fun p : ℕ => CT * Real.exp (-b * (p : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_pos (-b)).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left CT |>.congr
      fun p => by rw [← Real.exp_nat_mul]; congr 2; ring
  have htail_g : Filter.Tendsto (fun P : ℕ => ∑' p : ℕ, CT * Real.exp (-b * ((p + P : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun P : ℕ => (∑' p : ℕ, CT * Real.exp (-b * (p : ℝ))) -
        ∑ p ∈ Finset.range P, CT * Real.exp (-b * (p : ℝ))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := ∑' p : ℕ, CT * Real.exp (-b * (p : ℝ)))).sub hgeom.hasSum.tendsto_sum_nat
    exact h0.congr fun P => by
      have := hgeom.sum_add_tsum_nat_add P
      linarith
  obtain ⟨P1, hP1⟩ := Filter.eventually_atTop.mp (hZ.eventually (Ioi_mem_nhds (by linarith : Zcont false t b - ε / 3 < _)))
  obtain ⟨P2, hP2⟩ := Filter.eventually_atTop.mp (htail_g.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3)))
  let P : ℕ := max (P1.sup id + 1) P2
  have hZ_lo : Zcont false t b - ε / 3 ≤ ∑ p ∈ Finset.range P, Real.exp (-b * (p : ℝ)) * Tfree t p :=
    (hP1 (Finset.range P) fun x hx =>
      Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hx) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)))).le
  have hZ_hi : ∑ p ∈ Finset.range P, Real.exp (-b * (p : ℝ)) * Tfree t p ≤ Zcont false t b := by
    rw [← hZ.tsum_eq]
    exact hZ.summable.sum_le_tsum _ fun _ _ => mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => by split_ifs <;> positivity)
  have htail_bd : ∑' p : ℕ, CT * Real.exp (-b * ((p + P : ℕ) : ℝ)) ≤ ε / 3 := (hP2 P (le_max_right _ _)).le
  have hfin_lim : Filter.Tendsto (fun l : ℕ =>
      ∑ p ∈ Finset.range P, Real.exp (-b * (p : ℝ)) * (Matrix.trace (heatSec l p t)).re)
      Filter.atTop (nhds (∑ p ∈ Finset.range P, Real.exp (-b * (p : ℝ)) * Tfree t p)) :=
    tendsto_finset_sum_r _ _ _ fun p _ => tendsto_const_nhds.mul (tendsto_trace_heatSec_eq ht hb p)
  have hev_fin : ∀ᶠ l : ℕ in Filter.atTop,
      |∑ p ∈ Finset.range P, Real.exp (-b * (p : ℝ)) * (Matrix.trace (heatSec l p t)).re -
        ∑ p ∈ Finset.range P, Real.exp (-b * (p : ℝ)) * Tfree t p| < ε / 3 :=
    hfin_lim.eventually (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < ε / 3)) |>.mono fun _ h => by
      simpa [Metric.mem_ball, Real.dist_eq] using h
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hev_fin.and (Filter.eventually_ge_atTop (max L0 P)))
  refine ⟨L, fun l hl => ?_⟩
  obtain ⟨hfl, hlge⟩ := hL l hl
  have hl0 : L0 ≤ l := (le_max_left _ _).trans hlge
  have hPV : P ≤ V l + 1 := ((le_max_right _ _).trans hlge).trans (by
    unfold V; exact (Nat.le_add_right l 3).trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_succ _)))
  have hsplit : ∑ A : Q l, Real.exp (-b * A.card) * (heat l t A A).re =
      ∑ p ∈ Finset.range (V l + 1), Real.exp (-b * (p : ℝ)) * (Matrix.trace (heatSec l p t)).re := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (V l + 1))
      (g := fun A : Q l => A.card) (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have := Finset.card_le_univ A; rwa [card_X] at this)))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), Real.exp (-b * A.card) * (heat l t A A).re =
      Real.exp (-b * (p : ℝ)) * ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (heat l t A A).re by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]]
    congr 1; simp only [Matrix.trace, Matrix.diag, heatSec, secMat, Complex.re_sum]
    exact Finset.sum_bij (fun A hA => ⟨A, (Finset.mem_filter.mp hA).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩) (fun _ _ => rfl)
  rw [Real.dist_eq, hsplit, ← Finset.sum_range_add_sum_Ico _ hPV]
  have htail_nn : 0 ≤ ∑ p ∈ Finset.Ico P (V l + 1), Real.exp (-b * (p : ℝ)) * (Matrix.trace (heatSec l p t)).re :=
    Finset.sum_nonneg fun p _ => mul_nonneg (Real.exp_pos _).le (by
      simp only [Matrix.trace, Matrix.diag, heatSec, secMat, Complex.re_sum]
      exact Finset.sum_nonneg fun A _ => (heat_diag_pos l t A.1).le)
  have htail_le : ∑ p ∈ Finset.Ico P (V l + 1), Real.exp (-b * (p : ℝ)) * (Matrix.trace (heatSec l p t)).re ≤ ε / 3 := by
    calc _ ≤ ∑ p ∈ Finset.Ico P (V l + 1), CT * Real.exp (-b * (p : ℝ)) :=
          Finset.sum_le_sum fun p hp => by
            have := hL0 l hl0 p (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hp).2)
            rw [mul_comm CT]; exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ ≤ ∑' p : ℕ, CT * Real.exp (-b * ((p + P : ℕ) : ℝ)) := by
          have hsh : Summable (fun p : ℕ => CT * Real.exp (-b * ((p + P : ℕ) : ℝ))) :=
            (summable_nat_add_iff P).mpr hgeom
          have heq : ∑ p ∈ Finset.Ico P (V l + 1), CT * Real.exp (-b * (p : ℝ)) =
              ∑ p ∈ Finset.range (V l + 1 - P), CT * Real.exp (-b * ((p + P : ℕ) : ℝ)) := by
            refine Finset.sum_bij (fun p _ => p - P)
              (fun p hp => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hp; omega))
              (fun p1 hp1 p2 hp2 h => by have := Finset.mem_Ico.mp hp1; have := Finset.mem_Ico.mp hp2; omega)
              (fun k hk => ⟨k + P, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
              (fun p hp => by
                have hp' := (Finset.mem_Ico.mp hp).1
                exact congrArg (fun m : ℕ => CT * Real.exp (-b * (m : ℝ))) (Nat.sub_add_cancel hp').symm)
          rw [heq]; exact hsh.sum_le_tsum _ fun _ _ => by positivity
      _ ≤ ε / 3 := htail_bd
  rw [abs_lt] at hfl ⊢; constructor <;> linarith

end FerroDQSTL
