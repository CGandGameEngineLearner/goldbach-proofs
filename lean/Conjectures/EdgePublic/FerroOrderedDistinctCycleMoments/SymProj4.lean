import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.SymProj3

/-
Uniform k-site symmetrizer on a finite set B, approximation by
(k+1) * ak(k, 2 * L / |B|), and L^2 concentration for single cubes.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology MeasureTheory intervalIntegral
open scoped Classical BigOperators Matrix

section SymOpConcentration

private lemma cont_prod4 {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfn : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [hfn]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma cont_nVec (a : Fin 3) :
    Continuous (fun p : ℝ × ℝ => nVec p.1 p.2 a) := by
  fin_cases a
  · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
      (Real.continuous_cos.comp continuous_snd)
  · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
      (Real.continuous_sin.comp continuous_snd)
  · exact continuous_fst

def injTuples {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ) (B : Finset X) :
    Finset (Fin k → B) :=
  univ.filter Function.Injective

lemma card_injTuples {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ) (B : Finset X) :
    (injTuples k B).card = Nat.descFactorial B.card k := by
  have heq : (injTuples k B).card = Fintype.card (Fin k ↪ B) := by
    unfold injTuples
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨f, hf⟩ => ⟨f, hf⟩
        invFun := fun e => ⟨e.toFun, e.injective⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]

lemma card_noninj_le {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ) (B : Finset X) :
    (B.card ^ k - (injTuples k B).card : ℝ) ≤ (k : ℝ) ^ 2 * (B.card : ℝ) ^ (k - 1) := by
  have hsub : (univ \ injTuples k B) ⊆
      (univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).biUnion
        (fun p => univ.filter fun f : Fin k → B => f p.1 = f p.2) := by
    intro f hf
    have hni : ¬Function.Injective f := by
      simp only [injTuples, Finset.mem_sdiff, mem_univ, true_and, mem_filter] at hf
      exact hf
    rw [Function.Injective] at hni; push Not at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hne⟩,
      mem_filter.mpr ⟨mem_univ _, hij⟩⟩
  have hcard_pair : ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
      (univ.filter fun f : Fin k → B => f p.1 = f p.2).card ≤ B.card ^ (k - 1) := by
    intro p hne
    have hbij : (univ.filter fun f : Fin k → B => f p.1 = f p.2).card =
        Fintype.card ({i : Fin k // i ≠ p.2} → B) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun ⟨f, _⟩ i => f i.1
          invFun := fun g => ⟨fun i => if h : i = p.2 then g ⟨p.1, hne⟩ else g ⟨i, h⟩,
            by simp [hne]⟩
          left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun i => by
            by_cases h : i = p.2
            · subst h; simp [hf]
            · simp [h])
          right_inv := fun g => funext fun ⟨i, h⟩ => by simp [h] }
    rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl,
      Fintype.card_fin]
    have hc1 : Fintype.card {x : Fin k // x = p.2} = 1 := by
      rw [Fintype.card_unique]
    rw [hc1]
  have hnat : B.card ^ k - (injTuples k B).card ≤ k * k * B.card ^ (k - 1) := by
    have hle : (injTuples k B).card ≤ B.card ^ k := by
      have := Finset.card_le_univ (injTuples k B)
      simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using this
    have hc : (univ \ injTuples k B).card = B.card ^ k - (injTuples k B).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ,
        Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [← hc]
    calc (univ \ injTuples k B).card
        ≤ ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
            (univ.filter fun f : Fin k → B => f p.1 = f p.2).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2), B.card ^ (k - 1) :=
          Finset.sum_le_sum fun p hp => hcard_pair p (mem_filter.mp hp).2
      _ ≤ (k * k) * B.card ^ (k - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ?_
          exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fin])
  have hle : (injTuples k B).card ≤ B.card ^ k := by
    have := Finset.card_le_univ (injTuples k B)
    simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using this
  have hcast : ((B.card ^ k - (injTuples k B).card : ℕ) : ℝ) =
      (B.card : ℝ) ^ k - ((injTuples k B).card : ℝ) := by
    rw [Nat.cast_sub hle]; push_cast; rfl
  rw [← hcast]
  have hr : ((B.card ^ k - (injTuples k B).card : ℕ) : ℝ) ≤
      ((k * k * B.card ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hr; nlinarith

def symOp {X : Type*} [Fintype X] [DecidableEq X] (B : Finset X) (k : ℕ) :
    Matrix (X → Bool) (X → Bool) ℝ :=
  ((injTuples k B).card : ℝ)⁻¹ •
    ∑ f ∈ (injTuples k B).attach, symWord (fun i => (f.1 i).1)
      (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h))

lemma symOp_opLe {X : Type*} [Fintype X] [DecidableEq X] (B : Finset X) (k : ℕ)
    (hk : k ≤ B.card) : opLe ((symOp B k).map Complex.ofReal) 1 := by
  have hpos : 0 < (injTuples k B).card := by
    rw [card_injTuples]; exact Nat.descFactorial_pos.mpr hk
  have he : (symOp B k).map Complex.ofReal =
      ((((injTuples k B).card : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ f ∈ (injTuples k B).attach,
          (symWord (fun i => (f.1 i).1) (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h))).map Complex.ofReal := by
    ext w v; simp [symOp]
  rw [he]
  have hs := opLe_sum (injTuples k B).attach
    (fun f => (symWord (fun i => (f.1 i).1) (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h))).map Complex.ofReal)
    (fun _ => 1) fun f _ => symWord_opLe _ _
  simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one] at hs
  have h := opLe_smul ((((injTuples k B).card : ℝ)⁻¹ : ℝ) : ℂ) hs
  have hc : ‖((((injTuples k B).card : ℝ)⁻¹ : ℝ) : ℂ)‖ * ((injTuples k B).card : ℝ) = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (by exact_mod_cast hpos.ne')
  rwa [hc] at h

/-- Polynomial `P_k(x) = (k+1) * 2^{-k} * ∑_{t=0}^{k/2} C(k, 2t) / (2t+1) * x^t`
    satisfying `P_k(η^2) = (k+1) * ak k η`. -/
def akPoly (k : ℕ) (x : ℝ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k * ∑ t ∈ Finset.range (k / 2 + 1),
    (k.choose (2 * t) : ℝ) / ((2 * t + 1 : ℕ) : ℝ) * x ^ t

lemma akPoly_sq (k : ℕ) (η : ℝ) : akPoly k (η ^ 2) = ((k + 1 : ℕ) : ℝ) * ak k η := by
  unfold akPoly ak
  simp_rw [← pow_mul]; ring

def akPolyMat {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ) :
    Matrix (X → Bool) (X → Bool) ℝ :=
  (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k) •
    ∑ t ∈ Finset.range (k / 2 + 1),
      ((k.choose (2 * t) : ℝ) / ((2 * t + 1 : ℕ) : ℝ)) •
      (((4 / (Fintype.card X : ℝ) ^ 2 : ℝ) • Lsq X) ^ t)

lemma akPolyMat_mul_spinQ {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ)
    (j : Fin (Fintype.card X + 1)) :
    akPolyMat k * spinQ X j =
    akPoly k (((j.val : ℝ) * (j.val + 2)) / (Fintype.card X : ℝ) ^ 2) • spinQ X j := by
  have hpow : ∀ t : ℕ, (((4 / (Fintype.card X : ℝ) ^ 2 : ℝ) • Lsq X) ^ t) * spinQ X j =
      (((j.val : ℝ) * (j.val + 2)) / (Fintype.card X : ℝ) ^ 2) ^ t • spinQ X j := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, Matrix.smul_mul, Lsq_mul_spinQ,
        smul_smul, smul_smul, pow_succ']
      congr 1; ring
  unfold akPolyMat akPoly
  rw [Matrix.smul_mul, Finset.sum_mul]
  simp_rw [Matrix.smul_mul, hpow, smul_smul, ← Finset.sum_smul, smul_smul]

private def sphM {X : Type*} (F : ℝ → ℝ → Matrix (X → Bool) (X → Bool) ℂ) :
    Matrix (X → Bool) (X → Bool) ℂ :=
  Matrix.of fun w v => sphAvgC (fun z θ => F z θ w v)

private lemma sphM_opLe {X : Type*} [Fintype X] [DecidableEq X]
    (F : ℝ → ℝ → Matrix (X → Bool) (X → Bool) ℂ) (C : ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hbd : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), opLe (F z θ) C) :
    opLe (sphM F) C := by
  have hθ_bd : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      opLe (Matrix.of fun w v => ∫ θ in (0 : ℝ)..(2 * Real.pi), F z θ w v) (2 * Real.pi * C) := by
    intro z hz
    simpa using opLe_integral (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (fun θ => F z θ)
      (hF.comp (continuous_const.prodMk continuous_id)) (fun θ hθ => hbd z hz θ hθ)
  have hcont_z : Continuous (fun z : ℝ =>
      Matrix.of fun w v => ∫ θ in (0 : ℝ)..(2 * Real.pi), F z θ w v) := by
    refine continuous_pi fun w => continuous_pi fun v => ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z θ => F z θ w v)
      ((continuous_apply v).comp ((continuous_apply w).comp hF)) 0 (2 * Real.pi)
  have hz_bd := opLe_integral (by norm_num : (-1 : ℝ) ≤ 1) _ hcont_z hθ_bd
  have heq : sphM F = (4 * Real.pi : ℂ)⁻¹ •
      Matrix.of (fun w v => ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), F z θ w v) := by
    ext w v; simp [sphM, sphAvgC]
  rw [heq]
  have hsm := opLe_smul (4 * Real.pi : ℂ)⁻¹ hz_bd
  have hc : ‖(4 * Real.pi : ℂ)⁻¹‖ * ((1 - (-1 : ℝ)) * (2 * Real.pi * C)) = C := by
    rw [norm_inv, show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  rwa [hc] at hsm

private lemma sphM_siteA_pow_odd {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (hm : Odd m) :
    sphM (fun z θ => (∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ m) = 0 := by
  have hpow : ∀ (n : ℕ) (z θ : ℝ),
      (∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ n =
      ∑ f : Fin n → Fin 3, ((∏ i, nVec z θ (f i) : ℝ) : ℂ) •
        (((List.finRange n).map f).map (siteA (univ : Finset X))).prod := by
    intro n z θ; induction n with
    | zero => simp [List.finRange_zero]
    | succ n ih =>
      rw [pow_succ', ih, Finset.sum_mul]
      let e : (Fin 3 × (Fin n → Fin 3)) ≃ (Fin (n + 1) → Fin 3) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)
      rw [← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.prod_univ_succ]
      simp [e, List.finRange_succ, List.map_cons, List.prod_cons, Complex.ofReal_mul]
  ext w v; simp only [sphM, Matrix.of_apply, Matrix.zero_apply]
  have hcf : ∀ f : Fin m → Fin 3,
      Continuous (fun p : ℝ × ℝ => ((∏ i, nVec p.1 p.2 (f i) : ℝ) : ℂ)) := fun f => by
    have hr : Continuous (fun p : ℝ × ℝ => ∏ i : Fin m, nVec p.1 p.2 (f i)) :=
      cont_prod4 (univ : Finset (Fin m)) (fun i (p : ℝ × ℝ) => nVec p.1 p.2 (f i))
        fun i _ => cont_nVec (f i)
    exact Complex.continuous_ofReal.comp hr
  simp_rw [hpow m, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  unfold sphAvgC
  have hθ : ∀ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ f : Fin m → Fin 3, ((∏ i, nVec z θ (f i) : ℝ) : ℂ) *
        ((((List.finRange m).map f).map (siteA (univ : Finset X))).prod w v) =
      ∑ f : Fin m → Fin 3, (∫ θ in (0 : ℝ)..(2 * Real.pi), ((∏ i, nVec z θ (f i) : ℝ) : ℂ)) *
        ((((List.finRange m).map f).map (siteA (univ : Finset X))).prod w v) := fun z => by
    rw [ii_finset_sum (s := univ) (f := fun f θ => ((∏ i, nVec z θ (f i) : ℝ) : ℂ) *
        ((((List.finRange m).map f).map (siteA (univ : Finset X))).prod w v)) fun f _ =>
      (((hcf f).comp (continuous_const.prodMk continuous_id)).mul_const _).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun f _ => intervalIntegral.integral_mul_const _ _
  simp_rw [hθ]
  rw [ii_finset_sum (s := univ) (f := fun f z =>
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((∏ i, nVec z θ (f i) : ℝ) : ℂ)) *
        ((((List.finRange m).map f).map (siteA (univ : Finset X))).prod w v)) fun f _ =>
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z θ => ((∏ i, nVec z θ (f i) : ℝ) : ℂ)) (hcf f) 0 (2 * Real.pi)).mul_const _).intervalIntegrable _ _]
  rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun f _ => ?_
  rw [intervalIntegral.integral_mul_const, ← mul_assoc]
  rw [show (4 * Real.pi : ℂ)⁻¹ * ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((∏ i, nVec z θ (f i) : ℝ) : ℂ) = sphAvgC (fun z θ => ((∏ i, nVec z θ (f i) : ℝ) : ℂ)) from rfl,
    sphAvgC_ofReal, sphAvgR_nVec_odd m hm f]; simp

private lemma choose_even_sum_le (k : ℕ) :
    ∑ t ∈ Finset.range (k / 2 + 1), (k.choose (2 * t) : ℝ) ≤ (2 : ℝ) ^ k := by
  have hle : ∑ t ∈ Finset.range (k / 2 + 1), k.choose (2 * t) ≤
      ∑ m ∈ Finset.range (k + 1), k.choose m := by
    rw [show (∑ t ∈ Finset.range (k / 2 + 1), k.choose (2 * t)) =
        ∑ m ∈ (Finset.range (k + 1)).filter Even, k.choose m by
      refine Finset.sum_bij (fun t _ => 2 * t)
        (fun t ht => mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega),
          ⟨t, by ring⟩⟩)
        (fun _ _ _ _ h => by omega)
        (fun m hm => by
          obtain ⟨h1, t, rfl⟩ := mem_filter.mp hm
          exact ⟨t, Finset.mem_range.mpr (by have := Finset.mem_range.mp h1; omega), by ring⟩)
        (fun _ _ => rfl)]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [Nat.sum_range_choose] at hle; exact_mod_cast hle

private lemma cont_M_site_prod {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (f : Fin k → X) :
    Continuous (fun p : ℝ × ℝ => ((List.finRange k).map (fun i => M_site (f i) (nVec p.1 p.2))).prod) := by
  have hc_site : ∀ x : X, Continuous (fun p : ℝ × ℝ => M_site x (nVec p.1 p.2)) := fun x => by
    refine continuous_pi fun w => continuous_pi fun v => ?_
    have hfn : (fun p : ℝ × ℝ => M_site x (nVec p.1 p.2) w v) =
        fun p => (1 / 2 : ℂ) * ((1 : Matrix (X → Bool) (X → Bool) ℂ) w v +
          ∑ a : Fin 3, (nVec p.1 p.2 a : ℂ) * pauliSite x a w v) :=
      funext fun p => by
        have hm := M_site_eq_avg x (nVec p.1 p.2)
        have h := congrFun (congrFun hm w) v
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sum_apply] at h
        rw [h]; congr 2; convert rfl
    rw [hfn]
    refine continuous_const.mul (continuous_const.add ?_)
    exact cont_sum (univ : Finset (Fin 3))
      (fun a (p : ℝ × ℝ) => (nVec p.1 p.2 a : ℂ) * pauliSite x a w v)
      fun a _ => (Complex.continuous_ofReal.comp (cont_nVec a)).mul continuous_const
  have hgen : ∀ l : List (Fin k),
      Continuous (fun p : ℝ × ℝ => (l.map (fun i => M_site (f i) (nVec p.1 p.2))).prod) := by
    intro l; induction l with
    | nil => exact continuous_const
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (hc_site (f a)).mul ih
  exact hgen (List.finRange k)

private def symY {X : Type*} [Fintype X] [DecidableEq X] (z θ : ℝ) :
    Matrix (X → Bool) (X → Bool) ℂ :=
  (((Fintype.card X : ℝ) : ℂ)⁻¹) • ∑ x : X, M_site x (nVec z θ)

private def symRk {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ) :
    Matrix (X → Bool) (X → Bool) ℂ :=
  Matrix.of fun w v => ((k + 1 : ℕ) : ℂ) * sphAvgC (fun z θ => ((symY (X := X) z θ ^ k) w v))

private lemma symOp_diff1 {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ)
    (hk : k ≤ Fintype.card X) (hNpos : 0 < Fintype.card X) :
    opLe ((symOp (univ : Finset X) k).map Complex.ofReal - symRk (X := X) k)
      (((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) ^ 2 / (Fintype.card X : ℝ))) := by
  have hNr : (0 : ℝ) < Fintype.card X := by exact_mod_cast hNpos
  have hY_pow : ∀ z θ : ℝ, symY (X := X) z θ ^ k =
      (((Fintype.card X : ℝ) ^ k : ℝ) : ℂ)⁻¹ •
        ∑ f : Fin k → X, ((List.finRange k).map (fun i => M_site (f i) (nVec z θ))).prod := by
    intro z θ
    have hgen : ∀ n : ℕ, symY (X := X) z θ ^ n =
        (((Fintype.card X : ℝ) ^ n : ℝ) : ℂ)⁻¹ •
          ∑ f : Fin n → X, ((List.finRange n).map (fun i => M_site (f i) (nVec z θ))).prod := by
      intro n; induction n with
      | zero => simp [List.finRange_zero]
      | succ n ih =>
        rw [pow_succ', ih, Matrix.mul_smul]
        rw [show symY (X := X) z θ = (((Fintype.card X : ℝ) : ℂ)⁻¹) • ∑ x : X, M_site x (nVec z θ) from rfl,
          Matrix.smul_mul, smul_smul, Finset.sum_mul]
        congr 1
        · rw [← mul_inv]; congr 1; push_cast; rw [pow_succ']; ring
        · let e : (X × (Fin n → X)) ≃ (Fin (n + 1) → X) :=
            Fin.consEquiv (fun _ : Fin (n + 1) => X)
          rw [← e.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          simp [e, List.finRange_succ, List.map_cons, List.prod_cons, Function.comp_def]
    exact hgen k
  let injX : Finset (Fin k → X) := univ.filter Function.Injective
  have hcard_inj : injX.card = (injTuples k (univ : Finset X)).card :=
    Finset.card_bij (fun f _ i => (⟨f i, mem_univ _⟩ : (univ : Finset X)))
      (fun f hf => mem_filter.mpr ⟨mem_univ _, fun i j h =>
        (mem_filter.mp hf).2 (congrArg Subtype.val h)⟩)
      (fun _ _ _ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
      (fun g hg => ⟨fun i => (g i).1, mem_filter.mpr ⟨mem_univ _, fun i j h =>
        (mem_filter.mp hg).2 (Subtype.ext h)⟩, rfl⟩)
  have hcard_pos : 0 < injX.card := by
    rw [hcard_inj, card_injTuples, card_univ]; exact Nat.descFactorial_pos.mpr hk
  let sM : (Fin k → X) → Matrix (X → Bool) (X → Bool) ℂ :=
    fun f => sphM (fun z θ => ((List.finRange k).map (fun i => M_site (f i) (nVec z θ))).prod)
  have hRk_split : symRk (X := X) k = ((k + 1 : ℕ) : ℂ) •
      ((((Fintype.card X : ℝ) ^ k : ℝ) : ℂ)⁻¹ • ∑ f ∈ injX, sM f +
       (((Fintype.card X : ℝ) ^ k : ℝ) : ℂ)⁻¹ • ∑ f ∈ univ \ injX, sM f) := by
    ext w v
    simp only [symRk, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.sum_apply, sM, sphM, sphAvgC, hY_pow]
    have hsum_int : ∀ (s : Finset (Fin k → X)),
        (∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ f ∈ s, ((List.finRange k).map (fun i => M_site (f i) (nVec z θ))).prod w v) =
        ∑ f ∈ s, ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((List.finRange k).map (fun i => M_site (f i) (nVec z θ))).prod w v := fun s => by
      have hθs : ∀ z : ℝ, (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ f ∈ s, ((List.finRange k).map (fun i => M_site (f i) (nVec z θ))).prod w v) =
          ∑ f ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((List.finRange k).map (fun i => M_site (f i) (nVec z θ))).prod w v := fun z =>
        ii_finset_sum fun f _ =>
          ((continuous_apply v).comp ((continuous_apply w).comp
            ((cont_M_site_prod f).comp (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      simp_rw [hθs]
      exact ii_finset_sum fun f _ =>
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun z θ => ((List.finRange k).map (fun i => M_site (f i) (nVec z θ))).prod w v)
          ((continuous_apply v).comp ((continuous_apply w).comp (cont_M_site_prod f))) 0 (2 * Real.pi)).intervalIntegrable _ _
    simp_rw [intervalIntegral.integral_const_mul, hsum_int]
    have hunion := Finset.sum_union (Finset.disjoint_sdiff (s := injX) (t := univ))
      (f := fun f : Fin k → X => ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((List.finRange k).map (fun i => M_site (f i) (nVec z θ))).prod w v)
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ injX)] at hunion
    rw [hunion]
    simp only [mul_add, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun f _ => by ring
  have hsym_eq : (symOp (univ : Finset X) k).map Complex.ofReal =
      ((k + 1 : ℕ) : ℂ) • (((injX.card : ℝ) : ℂ)⁻¹ • ∑ f ∈ injX, sM f) := by
    ext w v
    simp only [symOp, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, sM, sphM,
      sphAvgC, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
      hcard_inj]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun f hf => (⟨fun i => ⟨f i, mem_univ _⟩,
        mem_filter.mpr ⟨mem_univ _, fun i j h => (mem_filter.mp hf).2 (congrArg Subtype.val h)⟩⟩ :
        {g // g ∈ injTuples k (univ : Finset X)}))
      (fun _ _ => mem_attach _ _)
      (fun _ _ _ _ h => funext fun i => congrArg Subtype.val (congrFun (congrArg Subtype.val h) i))
      (fun ⟨g, hg⟩ _ => ⟨fun i => (g i).1, mem_filter.mpr ⟨mem_univ _, fun i j h =>
        (mem_filter.mp hg).2 (Subtype.ext h)⟩, rfl⟩)
      (fun f hf => by
        have hb := beta_integral_symWord f (mem_filter.mp hf).2 w v
        simp only [Matrix.of_apply]
        have hmul : ((k + 1 : ℕ) : ℂ) * (((injTuples k (univ : Finset X)).card : ℂ)⁻¹ *
            ((4 * Real.pi : ℂ)⁻¹ * ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((List.finRange k).map (fun i => M_site (f i) (nVec z θ))).prod w v)) =
            ((injTuples k (univ : Finset X)).card : ℂ)⁻¹ *
              (((k + 1 : ℕ) : ℂ) * (4 * Real.pi : ℂ)⁻¹ * ∫ z in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ((List.finRange k).map (fun i => M_site (f i) (nVec z θ))).prod w v) := by ring
        rw [hmul, hb])
  rw [hsym_eq, hRk_split, ← smul_sub]
  have hsub_eq : (((injX.card : ℝ) : ℂ)⁻¹ • ∑ f ∈ injX, sM f) -
      ((((Fintype.card X : ℝ) ^ k : ℝ) : ℂ)⁻¹ • ∑ f ∈ injX, sM f +
       (((Fintype.card X : ℝ) ^ k : ℝ) : ℂ)⁻¹ • ∑ f ∈ univ \ injX, sM f) =
      (((injX.card : ℝ) : ℂ)⁻¹ - (((Fintype.card X : ℝ) ^ k : ℝ) : ℂ)⁻¹) • ∑ f ∈ injX, sM f -
      (((Fintype.card X : ℝ) ^ k : ℝ) : ℂ)⁻¹ • ∑ f ∈ univ \ injX, sM f := by
    rw [sub_smul]; abel
  rw [hsub_eq]
  have hbd_each : ∀ f : Fin k → X, opLe (sM f) 1 := fun f =>
    sphM_opLe _ 1 (cont_M_site_prod f) fun z hz θ _ =>
      opLe_list_prod _ fun M hM => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hM; exact M_site_opLe (f i) hz
  have hs1 := opLe_sum injX sM (fun _ => 1) fun f _ => hbd_each f
  have hs2 := opLe_sum (univ \ injX) sM (fun _ => 1) fun f _ => hbd_each f
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs1 hs2
  have hle_tot : injX.card ≤ Fintype.card X ^ k := by
    rw [hcard_inj]; have := Finset.card_le_univ (injTuples k (univ : Finset X))
    simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using this
  have hc_non : (univ \ injX).card = Fintype.card X ^ k - injX.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ,
      Fintype.card_fun, Fintype.card_fin]
  have hni_bd : ((Fintype.card X ^ k - injX.card : ℕ) : ℝ) / (Fintype.card X : ℝ) ^ k ≤
      (k : ℝ) ^ 2 / (Fintype.card X : ℝ) := by
    have h1 := card_noninj_le k (univ : Finset X)
    simp only [card_univ, ← hcard_inj] at h1
    rw [Nat.cast_sub hle_tot, div_le_div_iff₀ (pow_pos hNr k) hNr]
    cases k with
    | zero =>
      have h0 : injX.card = 1 := by rw [hcard_inj, card_injTuples]; simp
      simp [h0]
    | succ k' =>
      simp only [Nat.add_sub_cancel] at h1
      rw [Nat.cast_pow, pow_succ (Fintype.card X : ℝ) k']
      calc ((Fintype.card X : ℝ) ^ (k' + 1) - (injX.card : ℝ)) * (Fintype.card X : ℝ)
          ≤ ((k' + 1 : ℕ) : ℝ) ^ 2 * (Fintype.card X : ℝ) ^ k' * (Fintype.card X : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hNr.le
        _ = ((k' + 1 : ℕ) : ℝ) ^ 2 * ((Fintype.card X : ℝ) ^ k' * (Fintype.card X : ℝ)) := by ring
  have ht1 : ‖(((injX.card : ℝ) : ℂ)⁻¹ - (((Fintype.card X : ℝ) ^ k : ℝ) : ℂ)⁻¹)‖ * (injX.card : ℝ) =
      ((Fintype.card X ^ k - injX.card : ℕ) : ℝ) / (Fintype.card X : ℝ) ^ k := by
    rw [Nat.cast_sub hle_tot, Nat.cast_pow,
      show (((injX.card : ℝ) : ℂ)⁻¹ - (((Fintype.card X : ℝ) ^ k : ℝ) : ℂ)⁻¹) =
        (((injX.card : ℝ)⁻¹ - ((Fintype.card X : ℝ) ^ k)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (by
        exact inv_anti₀ (by exact_mod_cast hcard_pos) (by exact_mod_cast hle_tot)))]
    have hc1 : (injX.card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
    have hc2 : (Fintype.card X : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  have ht2 : ‖(((Fintype.card X : ℝ) ^ k : ℝ) : ℂ)⁻¹‖ * ((univ \ injX).card : ℝ) =
      ((Fintype.card X ^ k - injX.card : ℕ) : ℝ) / (Fintype.card X : ℝ) ^ k := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hc_non]
    ring
  have hsub_op := opLe_sub
    (opLe_smul (((injX.card : ℝ) : ℂ)⁻¹ - (((Fintype.card X : ℝ) ^ k : ℝ) : ℂ)⁻¹) hs1)
    (opLe_smul (((Fintype.card X : ℝ) ^ k : ℝ) : ℂ)⁻¹ hs2)
  rw [ht1, ht2] at hsub_op
  have hsm := opLe_smul ((k + 1 : ℕ) : ℂ) hsub_op
  refine opLe_mono hsm ?_
  rw [Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    ((add_le_add hni_bd hni_bd).trans_eq (by ring)) (Nat.cast_nonneg _)

private lemma symOp_diff2 {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ)
    (hk : k ≤ Fintype.card X) (hNpos : 0 < Fintype.card X) :
    opLe (symRk (X := X) k - (akPolyMat k).map Complex.ofReal)
      (((k + 1 : ℕ) : ℝ) * (4 * (3 : ℝ) ^ k * (k : ℝ) ^ 2 / (Fintype.card X : ℝ))) := by
  have hNr : (0 : ℝ) < Fintype.card X := by exact_mod_cast hNpos
  have hY_eq : ∀ z θ : ℝ, symY (X := X) z θ =
      (1 / 2 : ℂ) • (1 + ∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) := by
    intro z θ
    have hNc : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have hinv : (((Fintype.card X : ℝ) : ℂ)⁻¹) * (Fintype.card X : ℂ) = 1 := by
      push_cast; exact inv_mul_cancel₀ hNc
    have hsum1 : ∑ x : X, M_site x (nVec z θ) =
        (1 / 2 : ℂ) • ((Fintype.card X : ℂ) • (1 : Matrix (X → Bool) (X → Bool) ℂ) +
          ∑ a : Fin 3, (nVec z θ a : ℂ) • ∑ x : X, pauliSite x a) := by
      simp_rw [M_site_eq_avg, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const,
        card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
      apply congrArg ((1 / 2 : ℂ) • ·)
      refine congrArg₂ (· + ·) (by convert rfl) ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => (Finset.smul_sum).symm
    change (((Fintype.card X : ℝ) : ℂ)⁻¹) • ∑ x : X, M_site x (nVec z θ) = _
    rw [hsum1, smul_comm, smul_add, smul_smul, hinv, one_smul]
    congr 2; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [siteA, card_univ, smul_comm (((Fintype.card X : ℝ) : ℂ)⁻¹) (nVec z θ a : ℂ)]
  have hbin : ∀ z θ : ℝ, symY (X := X) z θ ^ k = ((2 : ℂ)⁻¹ ^ k) •
      ∑ m ∈ Finset.range (k + 1), ((k.choose m : ℕ) : ℂ) •
        (∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ m := fun z θ => by
    rw [hY_eq z θ, smul_pow, show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num]
    congr 1
    rw [add_comm 1 _]
    rw [(Commute.one_right (∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a)).add_pow k]
    refine Finset.sum_congr rfl fun m _ => by
      rw [one_pow, mul_one]; ext w v
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [show (((k.choose m : ℕ) : Matrix (X → Bool) (X → Bool) ℂ)) =
          ((k.choose m : ℕ) : ℂ) • (1 : Matrix (X → Bool) (X → Bool) ℂ) by
        ext i j; simp [Matrix.natCast_apply, Matrix.one_apply]]
      rw [Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul]
  have hRk_exp : symRk (X := X) k = (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k : ℂ) •
      ∑ m ∈ Finset.range (k + 1), ((k.choose m : ℕ) : ℂ) •
        sphM (fun z θ => (∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ m) := by
    have hcont_lin : Continuous (fun p : ℝ × ℝ =>
        ∑ a : Fin 3, (nVec p.1 p.2 a : ℂ) • siteA (univ : Finset X) a) := by
      refine continuous_pi fun w => continuous_pi fun v => ?_
      have hfn : (fun p : ℝ × ℝ => (∑ a : Fin 3, (nVec p.1 p.2 a : ℂ) • siteA (univ : Finset X) a) w v) =
          fun p => (nVec p.1 p.2 0 : ℂ) * siteA (univ : Finset X) 0 w v +
            (nVec p.1 p.2 1 : ℂ) * siteA (univ : Finset X) 1 w v +
            (nVec p.1 p.2 2 : ℂ) * siteA (univ : Finset X) 2 w v := funext fun p => by
        simp [Matrix.sum_apply, Fin.sum_univ_three]
      rw [hfn]
      exact (((Complex.continuous_ofReal.comp (cont_nVec 0)).mul continuous_const).add
        ((Complex.continuous_ofReal.comp (cont_nVec 1)).mul continuous_const)).add
        ((Complex.continuous_ofReal.comp (cont_nVec 2)).mul continuous_const)
    have hcont_m : ∀ m : ℕ, Continuous (fun p : ℝ × ℝ =>
        (∑ a : Fin 3, (nVec p.1 p.2 a : ℂ) • siteA (univ : Finset X) a) ^ m) := fun m => hcont_lin.pow m
    ext w v; simp only [symRk, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      sphM, sphAvgC, hbin]
    simp_rw [intervalIntegral.integral_const_mul]
    have hθ : ∀ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ m ∈ Finset.range (k + 1), ((k.choose m : ℕ) : ℂ) *
          (((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ m) w v) =
        ∑ m ∈ Finset.range (k + 1), ((k.choose m : ℕ) : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ m) w v) := fun z => by
      rw [ii_finset_sum (s := Finset.range (k + 1)) (f := fun m θ => ((k.choose m : ℕ) : ℂ) *
          (((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ m) w v)) fun m _ =>
        (((continuous_apply v).comp ((continuous_apply w).comp
          ((hcont_m m).comp (continuous_const.prodMk continuous_id)))).const_mul _).intervalIntegrable _ _]
      exact Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _
    simp_rw [hθ]
    rw [ii_finset_sum (s := Finset.range (k + 1)) (f := fun m z => ((k.choose m : ℕ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ m) w v)) fun m _ =>
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun z θ => (((∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ m) w v))
        ((continuous_apply v).comp ((continuous_apply w).comp (hcont_m m))) 0 (2 * Real.pi)).const_mul _).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by push_cast; ring
  have hsum_even : ∑ m ∈ Finset.range (k + 1), ((k.choose m : ℕ) : ℂ) •
        sphM (fun z θ => (∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ m) =
      ∑ t ∈ Finset.range (k / 2 + 1), ((k.choose (2 * t) : ℕ) : ℂ) •
        sphM (fun z θ => (∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ (2 * t)) := by
    rw [show (∑ m ∈ Finset.range (k + 1), ((k.choose m : ℕ) : ℂ) •
          sphM (fun z θ => (∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ m)) =
        ∑ m ∈ (Finset.range (k + 1)).filter Even, ((k.choose m : ℕ) : ℂ) •
          sphM (fun z θ => (∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ m) by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ => ?_
      by_cases he : Even m
      · rw [ite_eq_left he]
      · rw [ite_eq_right he, sphM_siteA_pow_odd m (Nat.not_even_iff_odd.mp he), smul_zero]]
    symm
    refine Finset.sum_bij (fun t _ => 2 * t)
      (fun t ht => mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega),
        ⟨t, by ring⟩⟩)
      (fun _ _ _ _ h => by omega)
      (fun m hm => by
        obtain ⟨h1, t, rfl⟩ := mem_filter.mp hm
        exact ⟨t, Finset.mem_range.mpr (by have := Finset.mem_range.mp h1; omega), by ring⟩)
      (fun _ _ => rfl)
  have hak_eq : (akPolyMat k).map Complex.ofReal =
      (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k : ℂ) •
        ∑ t ∈ Finset.range (k / 2 + 1), ((k.choose (2 * t) : ℕ) : ℂ) •
          ((((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
            ((∑ a : Fin 3, siteA (univ : Finset X) a * siteA (univ : Finset X) a) ^ t)) := by
    have hsq := siteA_sq_sum_eq_Lsq (X := X)
    rw [hsq]
    ext w v
    simp only [akPolyMat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hmap_mul : ∀ A B : Matrix (X → Bool) (X → Bool) ℝ,
        (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := fun A B => by
      ext i j; simp [Matrix.mul_apply]
    have hmap_pow : ∀ (M : Matrix (X → Bool) (X → Bool) ℝ) (n : ℕ),
        (M ^ n).map Complex.ofReal = (M.map Complex.ofReal) ^ n := by
      intro M n; induction n with
      | zero => ext i j; simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      | succ n ih => rw [pow_succ, pow_succ, hmap_mul, ih]
    have hvt := congrFun (congrFun (hmap_pow ((4 / (Fintype.card X : ℝ) ^ 2 : ℝ) • Lsq X) t) w) v
    simp only [Matrix.map_apply] at hvt
    rw [hvt]
    have hmap_sm : (((4 / (Fintype.card X : ℝ) ^ 2 : ℝ) • Lsq X).map Complex.ofReal) =
        (((4 / (Fintype.card X : ℝ) ^ 2 : ℝ) : ℂ) • (Lsq X).map Complex.ofReal) := by
      ext i j; simp
    rw [hmap_sm]
    have hsc : (((4 / (Fintype.card X : ℝ) ^ 2 : ℝ) : ℂ) • (Lsq X).map Complex.ofReal) =
        ((4 : ℂ) / (Fintype.card X : ℂ) ^ 2) • (Lsq X).map Complex.ofReal := by
      congr 1; push_cast; rfl
    rw [hsc]; ring_nf
  rw [hRk_exp, hsum_even, hak_eq, ← smul_sub, ← Finset.sum_sub_distrib]
  have hts := opLe_sum (Finset.range (k / 2 + 1))
    (fun t => ((k.choose (2 * t) : ℕ) : ℂ) •
        sphM (fun z θ => (∑ a : Fin 3, (nVec z θ a : ℂ) • siteA (univ : Finset X) a) ^ (2 * t)) -
      ((k.choose (2 * t) : ℕ) : ℂ) •
        ((((1 / ((2 * t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
          ((∑ a : Fin 3, siteA (univ : Finset X) a * siteA (univ : Finset X) a) ^ t)))
    (fun t => (k.choose (2 * t) : ℝ) * (2 * (3 : ℝ) ^ (2 * t) * ((2 * t : ℕ) : ℝ) ^ 2 * (2 / (Fintype.card X : ℝ))))
    fun t _ => by
      rw [← smul_sub]
      have hposB : 0 < (univ : Finset X).card := by rwa [card_univ]
      have hcommB : ∀ a b : Fin 3,
          opLe (siteA (univ : Finset X) a * siteA (univ : Finset X) b -
                siteA (univ : Finset X) b * siteA (univ : Finset X) a)
               (2 / (Fintype.card X : ℝ)) := fun a b => by
        have hc := siteA_comm_opLe (univ : Finset X) hposB a b
        rwa [card_univ] at hc
      have hbd := sphAvg_dot_pow_approx (siteA (univ : Finset X))
        (fun a => siteA_opLe univ hposB a) (δ := 2 / (Fintype.card X : ℝ)) (by positivity) hcommB t
      have hs := opLe_smul ((k.choose (2 * t) : ℕ) : ℂ) hbd
      rw [Complex.norm_natCast] at hs
      exact hs
  have hsum_le : ∑ t ∈ Finset.range (k / 2 + 1),
      (k.choose (2 * t) : ℝ) * (2 * (3 : ℝ) ^ (2 * t) * ((2 * t : ℕ) : ℝ) ^ 2 * (2 / (Fintype.card X : ℝ))) ≤
      (2 : ℝ) ^ k * (4 * (3 : ℝ) ^ k * (k : ℝ) ^ 2 / (Fintype.card X : ℝ)) := by
    calc ∑ t ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * t) : ℝ) * (2 * (3 : ℝ) ^ (2 * t) * ((2 * t : ℕ) : ℝ) ^ 2 * (2 / (Fintype.card X : ℝ)))
        ≤ ∑ t ∈ Finset.range (k / 2 + 1),
            (k.choose (2 * t) : ℝ) * (4 * (3 : ℝ) ^ k * (k : ℝ) ^ 2 / (Fintype.card X : ℝ)) :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (by
            have h2t : 2 * t ≤ k := by have := Finset.mem_range.mp ht; omega
            have h3 : (3 : ℝ) ^ (2 * t) ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) h2t
            have hk2 : ((2 * t : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2t) 2
            have : 2 * (3 : ℝ) ^ (2 * t) * ((2 * t : ℕ) : ℝ) ^ 2 * (2 / (Fintype.card X : ℝ)) =
                4 * (3 : ℝ) ^ (2 * t) * ((2 * t : ℕ) : ℝ) ^ 2 / (Fintype.card X : ℝ) := by ring
            rw [this]; exact div_le_div_of_nonneg_right
              (by have h := mul_le_mul h3 hk2 (by positivity) (by positivity); linarith) hNr.le) (Nat.cast_nonneg _)
      _ = (∑ t ∈ Finset.range (k / 2 + 1), (k.choose (2 * t) : ℝ)) *
            (4 * (3 : ℝ) ^ k * (k : ℝ) ^ 2 / (Fintype.card X : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ k * (4 * (3 : ℝ) ^ k * (k : ℝ) ^ 2 / (Fintype.card X : ℝ)) :=
          mul_le_mul_of_nonneg_right (choose_even_sum_le k) (by positivity)
  have hsm := opLe_smul (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k : ℂ) (opLe_mono hts hsum_le)
  refine opLe_mono hsm ?_
  rw [show (((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k : ℂ) = ((((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have heq : ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k *
      ((2 : ℝ) ^ k * (4 * (3 : ℝ) ^ k * (k : ℝ) ^ 2 / (Fintype.card X : ℝ))) =
      ((k + 1 : ℕ) : ℝ) * (4 * (3 : ℝ) ^ k * (k : ℝ) ^ 2 / (Fintype.card X : ℝ)) := by
    rw [← mul_assoc, mul_assoc ((k + 1 : ℕ) : ℝ), h2, mul_one]
  exact heq.le

/-- Operator-norm approximation of `symOp univ k` by `akPolyMat k` on any finite set `X`. -/
lemma symOp_approx_akPolyMat {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ)
    (hk : k ≤ Fintype.card X) :
    let Ck : ℝ := ((k + 1 : ℕ) : ℝ) *
      (2 * (k : ℝ) ^ 2 + 4 * (3 : ℝ) ^ k * (k : ℝ) ^ 2)
    opLe (((symOp (univ : Finset X) k) - akPolyMat k).map Complex.ofReal)
      (Ck / (Fintype.card X : ℝ)) := by
  intro Ck
  by_cases hN0 : Fintype.card X = 0
  · have hk0 : k = 0 := by omega
    subst hk0
    have hzero : symOp (univ : Finset X) 0 - akPolyMat 0 = 0 := by
      have hcard : (injTuples 0 (univ : Finset X)).card = 1 := by rw [card_injTuples]; simp
      have hmem : ∀ f ∈ injTuples 0 (univ : Finset X), f = Fin.elim0 := fun f _ =>
        funext fun i => i.elim0
      have hs : symOp (univ : Finset X) 0 = 1 := by
        unfold symOp; rw [hcard]
        simp only [Nat.cast_one, inv_one, one_smul]
        rw [Finset.sum_eq_single ⟨Fin.elim0, mem_filter.mpr ⟨mem_univ _, fun i => i.elim0⟩⟩]
        · have hsw : ∀ (f : Fin 0 → X) (hf : Function.Injective f), symWord f hf = 1 := fun f hf => by
            unfold symWord
            have he : ∀ τ : Perm (Fin 0), embPerm f hf τ = 1 := fun τ =>
              Equiv.ext fun x => (Fintype.card_eq_zero_iff.mp hN0).elim x
            simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
            rw [Finset.sum_eq_single (1 : Perm (Fin 0))]
            · rw [he 1]; ext w v; simp [permMat, Matrix.one_apply]
            · intro τ _ hτ; exact False.elim (hτ (Equiv.ext fun i => i.elim0))
            · intro h; exact False.elim (h (mem_univ 1))
          exact hsw _ _
        · intro g _ hg; exact False.elim (hg (Subtype.ext (hmem g.1 g.2)))
        · intro h; exact False.elim (h (mem_attach _ _))
      have ha : akPolyMat (X := X) 0 = 1 := by simp [akPolyMat]
      rw [hs, ha, sub_self]
    rw [hzero]; simp only [Ck, hN0]; norm_num; exact opLe_zero
  · have hNpos : 0 < Fintype.card X := Nat.pos_of_ne_zero hN0
    have hmap_sub : (symOp (univ : Finset X) k - akPolyMat k).map Complex.ofReal =
        (symOp (univ : Finset X) k).map Complex.ofReal - (akPolyMat k).map Complex.ofReal := by
      ext w v; simp
    rw [hmap_sub]
    have htot := opLe_add (symOp_diff1 (X := X) k hk hNpos) (symOp_diff2 (X := X) k hk hNpos)
    rw [sub_add_sub_cancel] at htot
    exact opLe_mono htot (le_of_eq (by dsimp only [Ck]; ring))

private lemma pow_sub_pow_abs_le3 (t : ℕ) (x y : ℝ)
    (hx0 : 0 ≤ x) (hx3 : x ≤ 3) (hy0 : 0 ≤ y) (hy3 : y ≤ 3) :
    |x ^ t - y ^ t| ≤ (t : ℝ) * (3 : ℝ) ^ t * |x - y| := by
  induction t with
  | zero => simp
  | succ t iht =>
    have hfac : x ^ (t + 1) - y ^ (t + 1) = x * (x ^ t - y ^ t) + y ^ t * (x - y) := by ring
    rw [hfac]
    calc |x * (x ^ t - y ^ t) + y ^ t * (x - y)|
        ≤ |x| * |x ^ t - y ^ t| + |y| ^ t * |x - y| := by
          simpa [abs_mul, abs_pow] using abs_add_le (x * (x ^ t - y ^ t)) (y ^ t * (x - y))
      _ ≤ 3 * ((t : ℝ) * (3 : ℝ) ^ t * |x - y|) + (3 : ℝ) ^ t * |x - y| := add_le_add
            (mul_le_mul (by rwa [abs_of_nonneg hx0]) iht (abs_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
              (by rwa [abs_of_nonneg hy0]) t) (abs_nonneg _))
      _ ≤ ((t + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (t + 1) * |x - y| := by
          rw [pow_succ]; push_cast
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) t, abs_nonneg (x - y)]

private lemma akPoly_bounds (k : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx3 : x ≤ 3) :
    0 ≤ akPoly k x ∧ akPoly k x ≤ ((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k := by
  constructor
  · unfold akPoly; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => by positivity)
  · unfold akPoly
    have hsum_c := choose_even_sum_le k
    have h2 : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hs_le : ∑ t ∈ Finset.range (k / 2 + 1),
        (k.choose (2 * t) : ℝ) / ((2 * t + 1 : ℕ) : ℝ) * x ^ t ≤
        (∑ t ∈ Finset.range (k / 2 + 1), (k.choose (2 * t) : ℝ)) * (3 : ℝ) ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t ht => mul_le_mul
        (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_pos (2 * t)))
        ((pow_le_pow_left₀ hx0 hx3 t).trans (pow_le_pow_right₀ (by norm_num)
          (by have := Finset.mem_range.mp ht; omega))) (by positivity) (Nat.cast_nonneg _)
    calc ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k * _
        ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * (3 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (hs_le.trans (mul_le_mul_of_nonneg_right hsum_c (by positivity))) (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k := by
          rw [← mul_assoc, mul_assoc ((k + 1 : ℕ) : ℝ), h2, mul_one]

private lemma akPoly_lip (k : ℕ) (x y : ℝ)
    (hx0 : 0 ≤ x) (hx3 : x ≤ 3) (hy0 : 0 ≤ y) (hy3 : y ≤ 3) :
    |akPoly k x - akPoly k y| ≤ ((k + 1 : ℕ) : ℝ) * (k : ℝ) * (3 : ℝ) ^ k * |x - y| := by
  unfold akPoly
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  have h1 : ∑ t ∈ Finset.range (k / 2 + 1),
      (k.choose (2 * t) : ℝ) * ((t : ℝ) * (3 : ℝ) ^ t * |x - y|) ≤
      (∑ t ∈ Finset.range (k / 2 + 1), (k.choose (2 * t) : ℝ)) *
      ((k : ℝ) * (3 : ℝ) ^ k * |x - y|) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have htk : t ≤ k := by have := Finset.mem_range.mp ht; omega
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast htk)
      (pow_le_pow_right₀ (by norm_num) htk) (by positivity) (Nat.cast_nonneg _)) (abs_nonneg _)
  have hsum_c := choose_even_sum_le k
  have h2 : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k *
        |∑ t ∈ Finset.range (k / 2 + 1),
          ((k.choose (2 * t) : ℝ) / ((2 * t + 1 : ℕ) : ℝ) * x ^ t -
           (k.choose (2 * t) : ℝ) / ((2 * t + 1 : ℕ) : ℝ) * y ^ t)|
      ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k *
          ∑ t ∈ Finset.range (k / 2 + 1),
            (k.choose (2 * t) : ℝ) * ((t : ℝ) * (3 : ℝ) ^ t * |x - y|) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
        refine Finset.sum_le_sum fun t _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_pos (2 * t)))
          (pow_sub_pow_abs_le3 t x y hx0 hx3 hy0 hy3) (abs_nonneg _) (Nat.cast_nonneg _)
    _ ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * ((k : ℝ) * (3 : ℝ) ^ k * |x - y|)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hsum_c (by positivity))) (by positivity)
    _ = ((k + 1 : ℕ) : ℝ) * (k : ℝ) * (3 : ℝ) ^ k * |x - y| := by
        calc ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * ((k : ℝ) * (3 : ℝ) ^ k * |x - y|))
            = ((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k) * ((k : ℝ) * (3 : ℝ) ^ k * |x - y|) := by ring
          _ = ((k + 1 : ℕ) : ℝ) * (k : ℝ) * (3 : ℝ) ^ k * |x - y| := by rw [h2]; ring

private lemma akPolyMat_trace_bd {r k : ℕ} {ρ : Matrix (Cube r → Bool) (Cube r → Bool) ℝ}
    (hρ_p : ∀ s : Fin (Fintype.card (Cube r) + 1), 0 ≤ (spinQ (Cube r) s * ρ).trace)
    (hρ_sum : ∑ s : Fin (Fintype.card (Cube r) + 1), (spinQ (Cube r) s * ρ).trace = 1)
    {η δ γ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hδ0 : 0 ≤ δ) (hγ0 : 0 ≤ γ)
    (hN1 : (1 : ℝ) ≤ Fintype.card (Cube r))
    (h2N : 2 / (Fintype.card (Cube r) : ℝ) < γ)
    (hγ1 : γ ≤ δ / (4 * (((k + 1 : ℕ) : ℝ) * (k : ℝ) * (3 : ℝ) ^ k + 1)))
    (hγ2 : γ ≤ δ ^ 2 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (2 * k) + 1))
    (hbad : ∑ s ∈ univ.filter (fun s : Fin (Fintype.card (Cube r) + 1) =>
      γ < |(s.val : ℝ) / (Fintype.card (Cube r) : ℝ) - η|), (spinQ (Cube r) s * ρ).trace < γ) :
    let c := ((k + 1 : ℕ) : ℝ) * ak k η
    let B := akPolyMat (X := Cube r) k - c • (1 : Matrix (Cube r → Bool) (Cube r → Bool) ℝ)
    (ρ * (Bᵀ * B)).trace ≤ (2 * δ) ^ 2 := by
  intro c B
  set N : ℝ := (Fintype.card (Cube r) : ℝ)
  set Lk : ℝ := ((k + 1 : ℕ) : ℝ) * (k : ℝ) * (3 : ℝ) ^ k
  have hBT : Bᵀ = B := by
    have hLsqT : (Lsq (Cube r))ᵀ = Lsq (Cube r) := Lsq_symm
    simp only [B, transpose_sub, transpose_smul, transpose_one, akPolyMat]
    congr 2; rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun t _ => by
      rw [transpose_smul, transpose_pow, transpose_smul, hLsqT]
  have hB_eig : ∀ s : Fin (Fintype.card (Cube r) + 1),
      B * spinQ (Cube r) s =
      (akPoly k (((s.val : ℝ) * (s.val + 2)) / N ^ 2) - c) • spinQ (Cube r) s := fun s => by
    dsimp only [B]; rw [sub_mul, akPolyMat_mul_spinQ, Matrix.smul_mul, one_mul, sub_smul]
  have hB_sq : Bᵀ * B = ∑ s : Fin (Fintype.card (Cube r) + 1),
      (akPoly k (((s.val : ℝ) * (s.val + 2)) / N ^ 2) - c) ^ 2 • spinQ (Cube r) s := by
    rw [hBT]
    calc B * B = B * (B * ∑ s : Fin (Fintype.card (Cube r) + 1), spinQ (Cube r) s) := by
          rw [spinQ_sum, mul_one]
      _ = ∑ s, B * (B * spinQ (Cube r) s) := by simp_rw [Finset.mul_sum]
      _ = ∑ s, (akPoly k (((s.val : ℝ) * (s.val + 2)) / N ^ 2) - c) ^ 2 • spinQ (Cube r) s :=
          Finset.sum_congr rfl fun s _ => by rw [hB_eig s, Matrix.mul_smul, hB_eig s, smul_smul, ← sq]
  rw [hB_sq, Finset.mul_sum, Matrix.trace_sum]
  set p : Fin (Fintype.card (Cube r) + 1) → ℝ := fun s => (spinQ (Cube r) s * ρ).trace
  have hsum_eq : ∑ s, (ρ * ((akPoly k (((s.val : ℝ) * (s.val + 2)) / N ^ 2) - c) ^ 2 • spinQ (Cube r) s)).trace =
      ∑ s, (akPoly k (((s.val : ℝ) * (s.val + 2)) / N ^ 2) - c) ^ 2 * p s :=
    Finset.sum_congr rfl fun s _ => by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
  rw [hsum_eq]
  set Bbad := univ.filter fun s : Fin (Fintype.card (Cube r) + 1) => γ < |(s.val : ℝ) / N - η|
  have hpt : ∀ s : Fin (Fintype.card (Cube r) + 1),
      (akPoly k (((s.val : ℝ) * (s.val + 2)) / N ^ 2) - c) ^ 2 * p s ≤
      (2 * δ ^ 2) * p s +
      (if s ∈ Bbad then (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (2 * k)) * p s else 0) := by
    intro s
    set y := (s.val : ℝ) / N
    have hNpos : 0 < N := by linarith
    have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hNpos.le
    have hle_card : s.val ≤ Fintype.card (Cube r) := Nat.lt_succ_iff.mp s.isLt
    have hy1 : y ≤ 1 := (div_le_one hNpos).mpr (by dsimp only [N]; exact_mod_cast hle_card)
    have hx_eq : ((s.val : ℝ) * (s.val + 2)) / N ^ 2 = y ^ 2 + 2 * y / N := by
      dsimp only [y]; field_simp
    have hx0 : 0 ≤ y ^ 2 + 2 * y / N := by positivity
    have hx3 : y ^ 2 + 2 * y / N ≤ 3 := by
      have h21 : 2 / N ≤ 2 := (div_le_iff₀ hNpos).mpr (by linarith)
      have h2y : 2 * y / N ≤ 2 / N := div_le_div_of_nonneg_right (by linarith) hNpos.le
      nlinarith
    have hη2_3 : η ^ 2 ≤ 3 := by nlinarith
    rw [hx_eq]
    by_cases hs : s ∈ Bbad
    · simp only [hs, ite_true]
      have hb1 := akPoly_bounds k (y ^ 2 + 2 * y / N) hx0 hx3
      have hb2 : 0 ≤ c ∧ c ≤ ((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k := by
        rw [show c = akPoly k (η ^ 2) from (akPoly_sq k η).symm]
        exact akPoly_bounds k (η ^ 2) (sq_nonneg η) hη2_3
      have habs : |akPoly k (y ^ 2 + 2 * y / N) - c| ≤ ((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : (akPoly k (y ^ 2 + 2 * y / N) - c) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (2 * k) := by
        have := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rwa [sq_abs, mul_pow, ← pow_mul, mul_comm k 2] at this
      nlinarith [hρ_p s, sq_nonneg δ]
    · simp only [hs, ite_false, add_zero]
      have hyη : |y - η| ≤ γ := by
        by_contra hgt; push Not at hgt; exact hs (mem_filter.mpr ⟨mem_univ s, hgt⟩)
      have hdx : |(y ^ 2 + 2 * y / N) - η ^ 2| ≤ 4 * γ := by
        have h1 : |y ^ 2 - η ^ 2| ≤ 2 * γ := by
          rw [show y ^ 2 - η ^ 2 = (y - η) * (y + η) by ring, abs_mul]
          have hsum_nn : 0 ≤ y + η := add_nonneg hy0 hη0
          rw [abs_of_nonneg hsum_nn]
          calc |y - η| * (y + η) ≤ γ * 2 :=
                mul_le_mul hyη (by linarith) hsum_nn hγ0
            _ = 2 * γ := by ring
        have h2 : |2 * y / N| ≤ 2 * γ := by
          rw [abs_of_nonneg (by positivity)]
          have : 2 * y / N ≤ 2 / N := div_le_div_of_nonneg_right (by linarith) hNpos.le
          linarith
        have := abs_add_le (y ^ 2 - η ^ 2) (2 * y / N)
        rw [show (y ^ 2 - η ^ 2) + 2 * y / N = (y ^ 2 + 2 * y / N) - η ^ 2 by ring] at this
        linarith
      have hlip := akPoly_lip k (y ^ 2 + 2 * y / N) (η ^ 2) hx0 hx3 (sq_nonneg η) hη2_3
      rw [akPoly_sq] at hlip
      have hval : |akPoly k (y ^ 2 + 2 * y / N) - c| ≤ δ := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Lk + 1))).mp hγ1
        have hLk0 : 0 ≤ Lk := by positivity
        nlinarith
      have hsq : (akPoly k (y ^ 2 + 2 * y / N) - c) ^ 2 ≤ δ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hval 2; rwa [sq_abs] at this
      nlinarith [hρ_p s, sq_nonneg δ]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ univ) => hpt s
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hρ_sum, mul_one, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum] at hsum
  have hmul : (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (2 * k)) * (∑ s ∈ Bbad, p s) ≤ δ ^ 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (2 * k) + 1)).mp hγ2
    nlinarith [hbad, show 0 ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (2 * k) by positivity]
  nlinarith

/-- Single-cube L^2 concentration of `symOp univ k` around `(k+1) * ak k (2*m)`. -/
theorem symOp_L2_one {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    (k : ℕ) :
    let η := 2 * m
    let c := ((k + 1 : ℕ) : ℝ) * ak k η
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      ∀ (hr : r ≤ l + 2),
      let ρ := cubeState l r hr β 0
      let M := symOp (univ : Finset (Cube r)) k - c • (1 : Matrix (Cube r → Bool) (Cube r → Bool) ℝ)
      (ρ * (Mᵀ * M)).trace < ε := by
  intro η c ε hε
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := eta_le_one hβ hm
  set Lk : ℝ := ((k + 1 : ℕ) : ℝ) * (k : ℝ) * (3 : ℝ) ^ k
  set δ := Real.sqrt ε / 4
  have hδ_pos : 0 < δ := by positivity
  set Ck : ℝ := ((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) ^ 2 + 4 * (3 : ℝ) ^ k * (k : ℝ) ^ 2)
  set γ := min (δ / (4 * (Lk + 1))) (δ ^ 2 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (2 * k) + 1))
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  obtain ⟨hconc, _⟩ := block_spin_conc hβ hm hm_pos hsat
  obtain ⟨r1, hr1⟩ := hconc γ hγ_pos
  set r₀ := max (max r1 k) (Nat.ceil (max (Ck / δ) (2 / γ)) + 1)
  refine ⟨r₀, fun r hr => ?_⟩
  obtain ⟨j₀, hj₀⟩ := hr1 r (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr)
  refine ⟨j₀, fun j hj => ?_⟩
  dsimp only
  intro hr_le
  set l := 2 * j + 1
  set ρ := cubeState l r hr_le β 0
  set N : ℝ := (Fintype.card (Cube r) : ℝ)
  have hN_eq : N = (r + 1 : ℝ) ^ 3 := by dsimp only [N]; rw [card_cube]; push_cast; rfl
  have hN_ge : (r + 1 : ℝ) ≤ N := by
    rw [hN_eq]; nlinarith [sq_nonneg (r + 1 : ℝ), show (1 : ℝ) ≤ r + 1 by linarith]
  have hN1 : (1 : ℝ) ≤ N := by linarith [show (0 : ℝ) ≤ r by positivity]
  have hCk_lt : Ck / N < δ := by
    have h1 : Ck / δ < (r + 1 : ℝ) := by
      have ha : Nat.ceil (max (Ck / δ) (2 / γ)) + 1 ≤ r := le_trans (le_max_right _ _) hr
      have hb := Nat.le_ceil (max (Ck / δ) (2 / γ))
      have hc : (Nat.ceil (max (Ck / δ) (2 / γ)) : ℝ) + 1 ≤ r := by exact_mod_cast ha
      linarith [le_max_left (Ck / δ) (2 / γ)]
    rw [div_lt_iff₀ (by linarith)]
    have := (div_lt_iff₀ hδ_pos).mp h1; nlinarith
  have h2N_lt : 2 / N < γ := by
    have h1 : 2 / γ < (r + 1 : ℝ) := by
      have ha : Nat.ceil (max (Ck / δ) (2 / γ)) + 1 ≤ r := le_trans (le_max_right _ _) hr
      have hb := Nat.le_ceil (max (Ck / δ) (2 / γ))
      have hc : (Nat.ceil (max (Ck / δ) (2 / γ)) : ℝ) + 1 ≤ r := by exact_mod_cast ha
      linarith [le_max_right (Ck / δ) (2 / γ)]
    rw [div_lt_iff₀ (by linarith)]
    have := (div_lt_iff₀ hγ_pos).mp h1; nlinarith
  have hk_le_card : k ≤ Fintype.card (Cube r) := by
    have h1 : k ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
    rw [card_cube]; nlinarith [sq_nonneg (r + 1)]
  set A := symOp (univ : Finset (Cube r)) k - akPolyMat k
  set B := akPolyMat k - c • (1 : Matrix (Cube r → Bool) (Cube r → Bool) ℝ)
  have hM_eq : symOp (univ : Finset (Cube r)) k - c • 1 = A + B := by dsimp only [A, B]; abel
  have hρ_h := cubeState_isHermitian hr_le β 0
  have hρ_nn := cubeState_pos hr_le β 0
  have hmink : Real.sqrt (ρ * ((A + B)ᵀ * (A + B))).trace ≤
      Real.sqrt (ρ * (Aᵀ * A)).trace + Real.sqrt (ρ * (Bᵀ * B)).trace := by
    have hρT : ρᵀ = ρ := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hρ_h
    have hsym : (ρ * (Bᵀ * A)).trace = (ρ * (Aᵀ * B)).trace := by
      have ht := Matrix.trace_transpose (ρ * (Bᵀ * A))
      rw [transpose_mul, transpose_mul, transpose_transpose, hρT, Matrix.trace_mul_cycle,
        Matrix.mul_assoc] at ht
      simpa [Matrix.mul_assoc] using ht.symm
    have hcs := qCauchySchwarz ρ hρ_h hρ_nn A B
    have ha := trace_rho_mul_gram_nonneg ρ hρ_h hρ_nn A
    have hb := trace_rho_mul_gram_nonneg ρ hρ_h hρ_nn B
    have hcross : (ρ * (Aᵀ * B)).trace ≤
        Real.sqrt (ρ * (Aᵀ * A)).trace * Real.sqrt (ρ * (Bᵀ * B)).trace :=
      le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]) (by positivity)
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simp only [transpose_add, add_mul, mul_add, Matrix.trace_add, hsym, add_sq,
      Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  have hA_bd : (ρ * (Aᵀ * A)).trace ≤ δ ^ 2 :=
    (opLe_trace_rho_le ρ hρ_h hρ_nn (cubeState_trace hr_le hβ.le 0)
      (symOp_approx_akPolyMat (X := Cube r) k hk_le_card)).trans
      (pow_le_pow_left₀ (by positivity) hCk_lt.le 2)
  have hbm := block_mag_tail_gibbs ρ (cubeHam r) hρ_h hρ_nn
    (cubeState_trace hr_le hβ.le 0) (cubeHam_isHermitian r)
    (cubeState_comm_magMat hr_le hβ.le 0) (cubeState_comm_Lsq hr_le hβ.le 0)
    (cubeState_comm_Lp hr_le hβ.le 0) (cubeState_comm_Lm hr_le hβ.le 0)
    (cubeHam_comm_magMat r) (cubeHam_comm_Lsq r)
    (cubeHam_comm_Lp r) (cubeHam_comm_Lm r)
    (η := η) (δ := γ) hβ (by norm_num : (0 : ℝ) < 1) hγ_pos
  have hB_bd : (ρ * (Bᵀ * B)).trace ≤ (2 * δ) ^ 2 :=
    akPolyMat_trace_bd hbm.1 hbm.2.1 hη_pos.le hη_le1 hδ_pos.le hγ_pos.le
      hN1 h2N_lt (min_le_left _ _) (min_le_right _ _) (hj₀ j hj hr_le)
  rw [hM_eq]
  have h1 : Real.sqrt (ρ * (Aᵀ * A)).trace ≤ δ := Real.sqrt_le_iff.mpr ⟨hδ_pos.le, hA_bd⟩
  have h2 : Real.sqrt (ρ * (Bᵀ * B)).trace ≤ 2 * δ := Real.sqrt_le_iff.mpr ⟨by positivity, hB_bd⟩
  have h3 : Real.sqrt (ρ * ((A + B)ᵀ * (A + B))).trace ≤ 3 * δ := by linarith
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rw [Real.sq_sqrt (trace_rho_mul_gram_nonneg ρ hρ_h hρ_nn (A + B))] at h4
  have h5 : (3 * δ) ^ 2 = 9 * ε / 16 := by dsimp only [δ]; rw [mul_pow, div_pow, Real.sq_sqrt hε.le]; ring
  linarith

end SymOpConcentration

end FerroODCM
end
