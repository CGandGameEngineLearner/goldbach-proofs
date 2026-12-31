import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.BlockSpin3

/-
Free-vs-periodic cube comparison, global total-spin saturation, and
block-magnetization concentration (Z9) for the 3D spin-1/2 Heisenberg
ferromagnet.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section PressAndKron

lemma press_eq_log_trace_exp {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    press β h l =
    Real.log (NormedSpace.exp ((-β) • spinHam (fun e : Edge l => edgeSwap e) + h • magMat)).trace /
      (Vol l : ℝ) := by
  have hcomm : Commute ((-β) • spinHam (fun e : Edge l => edgeSwap e)) (h • magMat) := by
    change ((-β) • spinHam (fun e : Edge l => edgeSwap e)) * (h • magMat) =
      (h • magMat) * ((-β) • spinHam (fun e : Edge l => edgeSwap e))
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      spinHam_comm_magMat (fun e : Edge l => edgeSwap e), smul_comm]
  rw [Matrix.exp_add_of_commute _ _ hcomm, exp_spinHam_eq_sum β]
  have hexp_mag : NormedSpace.exp (h • magMat (X := Tor l)) =
      Matrix.diagonal (fun w : Tor l → Bool => Real.exp (h * magZ w)) := by
    unfold magMat; rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1; funext w
    rw [Real.exp_eq_exp_ℝ]
    have hL : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (h * magZ w) ^ k)
        (NormedSpace.exp (h * magZ w)) := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (h * magZ w)).hasSum
    have hR : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (h * magZ w) ^ k)
        (NormedSpace.exp (h • fun u : Tor l → Bool => magZ u) w) := by
      have h0 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (h • fun u : Tor l → Bool => magZ u) ^ k)
          (NormedSpace.exp (h • fun u : Tor l → Bool => magZ u)) := by
        rw [NormedSpace.exp_eq_tsum ℝ]
        exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) _).hasSum
      exact Pi.hasSum.mp h0 w
    exact hR.unique hL
  rw [hexp_mag, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
  have htr : ∑ σ : Perm (Tor l), (ww l β σ • permMat σ *
      Matrix.diagonal (fun w : Tor l → Bool => Real.exp (h * magZ w))).trace =
      tot l β (wt h) := by
    rw [tot_eq_sum_ww]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, wt_eq_color_sum]
    congr 1
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, permMat]
  rw [htr, Real.log_mul (Real.exp_pos _).ne' (tot_wt_pos hβ h).ne', Real.log_exp, add_div]
  have hv : (Vol l : ℝ) ≠ 0 := by exact_mod_cast (vol_pos l).ne'
  unfold press
  have : -3 * (Vol l : ℝ) * β / 2 / (Vol l : ℝ) = -(3 * β / 2) := by field_simp
  linarith

open scoped Matrix.Norms.L2Operator in
lemma exp_matKron_left {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (M : Matrix (A → Bool) (A → Bool) ℝ) :
    NormedSpace.exp (matKron A M 1) = matKron A (NormedSpace.exp M) 1 := by
  have hpow : ∀ k : ℕ, (matKron A M 1) ^ k = matKron A (M ^ k) 1 := by
    intro k; induction k with
    | zero => simp [matKron_one]
    | succ k ih => rw [pow_succ, ih, matKron_mul, one_mul, ← pow_succ]
  have hhs1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (matKron A M 1) ^ k)
      (NormedSpace.exp (matKron A M 1)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) _).hasSum
  have hhs2 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • M ^ k) (NormedSpace.exp M) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) M).hasSum
  let φ : Matrix (A → Bool) (A → Bool) ℝ →+ Matrix (X → Bool) (X → Bool) ℝ :=
    AddMonoidHom.mk' (fun N => matKron A N 1) (fun N₁ N₂ => by
      ext w v; simp [matKron, add_mul])
  have hcont : Continuous (fun N : Matrix (A → Bool) (A → Bool) ℝ => matKron A N 1) := by
    refine continuous_pi fun w => continuous_pi fun v => ?_
    exact ((continuous_apply (fun x : A => v x.1)).comp
      (continuous_apply (fun x : A => w x.1) : Continuous fun N : Matrix (A → Bool) (A → Bool) ℝ => N _)).mul
      continuous_const
  have hhs3 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (matKron A M 1) ^ k)
      (matKron A (NormedSpace.exp M) 1) := by
    refine (hhs2.map φ hcont).congr_fun fun k => ?_
    ext w v; simp [φ, matKron, hpow k]; ring
  exact hhs1.unique hhs3

open scoped Matrix.Norms.L2Operator in
lemma exp_matKron_right {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (N : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ) :
    NormedSpace.exp (matKron A 1 N) = matKron A 1 (NormedSpace.exp N) := by
  have hpow : ∀ k : ℕ, (matKron A 1 N) ^ k = matKron A 1 (N ^ k) := by
    intro k; induction k with
    | zero => simp [matKron_one]
    | succ k ih => rw [pow_succ, ih, matKron_mul, one_mul, ← pow_succ]
  have hhs1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (matKron A 1 N) ^ k)
      (NormedSpace.exp (matKron A 1 N)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) _).hasSum
  have hhs2 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • N ^ k) (NormedSpace.exp N) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) N).hasSum
  let φ : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ →+
      Matrix (X → Bool) (X → Bool) ℝ :=
    AddMonoidHom.mk' (fun K => matKron A 1 K) (fun K₁ K₂ => by
      ext w v; simp [matKron, mul_add])
  have hcont : Continuous (fun K : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ =>
      matKron A 1 K) := by
    refine continuous_pi fun w => continuous_pi fun v => ?_
    exact continuous_const.mul
      ((continuous_apply (fun x : {x : X // x ∉ A} => v x.1)).comp
       (continuous_apply (fun x : {x : X // x ∉ A} => w x.1) :
         Continuous fun K : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ => K _))
  have hhs3 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (matKron A 1 N) ^ k)
      (matKron A 1 (NormedSpace.exp N)) := by
    refine (hhs2.map φ hcont).congr_fun fun k => ?_
    ext w v; simp [φ, matKron, hpow k]; ring
  exact hhs1.unique hhs3

lemma matKron_comm {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (M : Matrix (A → Bool) (A → Bool) ℝ)
    (N : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ) :
    Commute (matKron A M 1) (matKron A 1 N) := by
  change matKron A M 1 * matKron A 1 N = matKron A 1 N * matKron A M 1
  rw [matKron_mul, matKron_mul, mul_one, one_mul, one_mul, mul_one]

lemma exp_matKron_add {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (M : Matrix (A → Bool) (A → Bool) ℝ)
    (N : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ) :
    (NormedSpace.exp (matKron A M 1 + matKron A 1 N)).trace =
    (NormedSpace.exp M).trace * (NormedSpace.exp N).trace := by
  rw [Matrix.exp_add_of_commute _ _ (matKron_comm A M N),
    exp_matKron_left, exp_matKron_right, matKron_mul, mul_one, one_mul, matKron_trace]

lemma ptr_comp_subset {X : Type*} [Fintype X] [DecidableEq X] {A B : Finset X} (hAB : A ⊆ B)
    (ρ : Matrix (X → Bool) (X → Bool) ℝ) :
    let AB : Finset B := univ.filter fun x : B => x.1 ∈ A
    let e : (AB → Bool) ≃ (A → Bool) :=
      Equiv.arrowCongr
        { toFun := fun x => ⟨x.1.1, (mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨⟨x.1, hAB x.2⟩, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } (Equiv.refl Bool)
    ∀ u v : A → Bool, ptr AB (ptr B ρ) (e.symm u) (e.symm v) = ptr A ρ u v := by
  intro AB e u v
  simp only [ptr]
  let er : ({x : B // x ∉ AB} → Bool) × ({x : X // x ∉ B} → Bool) ≃ ({x : X // x ∉ A} → Bool) := {
    toFun := fun ⟨r₁, r₂⟩ x =>
      if hx : x.1 ∈ B then r₁ ⟨⟨x.1, hx⟩, fun hm => x.2 (mem_filter.mp hm).2⟩ else r₂ ⟨x.1, hx⟩
    invFun := fun r =>
      (fun x => r ⟨x.1.1, fun hm => x.2 (mem_filter.mpr ⟨mem_univ _, hm⟩)⟩,
       fun x => r ⟨x.1, fun hm => x.2 (hAB hm)⟩)
    left_inv := fun ⟨r₁, r₂⟩ => Prod.ext
      (funext fun ⟨⟨x, hxB⟩, hx⟩ => by simp [hxB])
      (funext fun ⟨x, hx⟩ => by simp [hx])
    right_inv := fun r => funext fun ⟨x, hx⟩ => by
      by_cases hxB : x ∈ B <;> simp [hxB]
  }
  rw [← er.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  congr 1 <;> funext x
  · by_cases hxB : x ∈ B
    · by_cases hxA : x ∈ A
      · have hxAB : (⟨x, hxB⟩ : B) ∈ AB := mem_filter.mpr ⟨mem_univ _, hxA⟩
        simp [hxB, hxA, hxAB, e]
      · have hxAB : (⟨x, hxB⟩ : B) ∉ AB := fun h => hxA (mem_filter.mp h).2
        simp [hxB, hxA, hxAB, er]
    · have hxA : x ∉ A := fun h => hxB (hAB h)
      simp [hxB, hxA, er]
  · by_cases hxB : x ∈ B
    · by_cases hxA : x ∈ A
      · have hxAB : (⟨x, hxB⟩ : B) ∈ AB := mem_filter.mpr ⟨mem_univ _, hxA⟩
        simp [hxB, hxA, hxAB, e]
      · have hxAB : (⟨x, hxB⟩ : B) ∉ AB := fun h => hxA (mem_filter.mp h).2
        simp [hxB, hxA, hxAB, er]
    · have hxA : x ∉ A := fun h => hxB (hAB h)
      simp [hxB, hxA, er]

lemma negEnt_partition_subadd {X ι : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι]
    (s : Finset ι) (S : ι → Finset X)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (ρ : Matrix (X → Bool) (X → Bool) ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (htr : ρ.trace = 1) :
    (∑ i ∈ s, negEnt (ptr (S i) ρ) (ptr_isHermitian (S i) ρ hρ)) +
    negEnt (ptr (univ \ s.biUnion S) ρ) (ptr_isHermitian _ ρ hρ) ≤ negEnt ρ hρ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_add, Finset.biUnion_empty]
    let eU : X ≃ ↥(univ \ (∅ : Finset X)) :=
      { toFun := fun x => ⟨x, by simp⟩, invFun := Subtype.val,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let e : (X → Bool) ≃ (↥(univ \ (∅ : Finset X)) → Bool) :=
      Equiv.arrowCongr eU (Equiv.refl Bool)
    obtain ⟨_, _, _, heq⟩ := negEnt_reindex e ρ hρ hnn htr (ptr (univ \ ∅) ρ) (fun u v => by
      simp only [ptr]; rw [Finset.sum_eq_single (fun x => (False.elim (x.2 (by simp))))]
      · congr 1 <;> funext x <;> simp [e, eU]
      · intro r _ hne; exact (hne (funext fun x => (x.2 (by simp)).elim)).elim
      · intro hn; exact (hn (mem_univ _)).elim)
    exact heq.le
  | @insert a s ha ih =>
    have hds : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j) :=
      fun i hi j hj hne => hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hne
    have hih := ih hds
    set C : Finset X := univ \ s.biUnion S
    have hSaC : S a ⊆ C := fun x hx => by
      rw [Finset.mem_sdiff]; refine ⟨mem_univ x, ?_⟩
      intro hm; obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hm
      exact Finset.disjoint_left.mp
        (hdisj a (mem_insert_self a s) j (mem_insert_of_mem hj) (fun h => ha (h ▸ hj))) hx hxj
    let SaC : Finset C := univ.filter fun x : C => x.1 ∈ S a
    have hsub := negEnt_subadd SaC (ptr C ρ) (ptr_isHermitian C ρ hρ)
      (ptr_posSemidef C ρ hρ hnn) ((ptr_trace C ρ).trans htr)
    let eA : (SaC → Bool) ≃ (S a → Bool) :=
      Equiv.arrowCongr
        { toFun := fun x => ⟨x.1.1, (mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨⟨x.1, hSaC x.2⟩, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } (Equiv.refl Bool)
    have hptA : ∀ u v : ↥(S a) → Bool,
        ptr (S a) ρ u v = ptr SaC (ptr C ρ) (eA.symm u) (eA.symm v) :=
      fun u v => (ptr_comp_subset hSaC ρ u v).symm
    obtain ⟨_, _, _, heqA⟩ := negEnt_reindex eA (ptr SaC (ptr C ρ))
      (ptr_isHermitian SaC _ (ptr_isHermitian C ρ hρ))
      (ptr_posSemidef SaC _ (ptr_isHermitian C ρ hρ) (ptr_posSemidef C ρ hρ hnn))
      ((ptr_trace SaC _).trans ((ptr_trace C ρ).trans htr))
      (ptr (S a) ρ) hptA
    set D : Finset X := univ \ (insert a s).biUnion S
    have hDC : D ⊆ C := fun x hx => by
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hx.1, fun hm => hx.2 (by
        rw [Finset.biUnion_insert]; exact mem_union_right _ hm)⟩
    have hDc : ∀ x : C, x ∈ SaCᶜ ↔ x.1 ∈ D := fun ⟨x, hxC⟩ => by
      simp only [SaC, D, C, Finset.mem_compl, Finset.mem_filter, Finset.mem_sdiff,
        Finset.biUnion_insert, mem_union, mem_univ, true_and] at hxC ⊢
      tauto
    let eD : (↥(SaCᶜ) → Bool) ≃ (↥D → Bool) :=
      Equiv.arrowCongr
        { toFun := fun x => ⟨x.1.1, (hDc x.1).mp x.2⟩
          invFun := fun x => ⟨⟨x.1, hDC x.2⟩, (hDc ⟨x.1, hDC x.2⟩).mpr x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } (Equiv.refl Bool)
    have hptD : ∀ u v : ↥D → Bool,
        ptr D ρ u v = ptr SaCᶜ (ptr C ρ) (eD.symm u) (eD.symm v) := by
      intro u v
      have h := ptr_comp_subset hDC ρ u v
      set SD : Finset C := univ.filter fun x : C => x.1 ∈ D
      have hset : SD = SaCᶜ := by ext x; simp [SD, hDc x]
      rw [← h]
      simp only [ptr]
      let eSub : {x : C // x ∉ SaCᶜ} ≃ {x : C // x ∉ SD} :=
        { toFun := fun x => ⟨x.1, by rw [hset]; exact x.2⟩
          invFun := fun x => ⟨x.1, by rw [← hset]; exact x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let e1 : ({x : C // x ∉ SaCᶜ} → Bool) ≃ ({x : C // x ∉ SD} → Bool) :=
        Equiv.arrowCongr eSub (Equiv.refl Bool)
      rw [← e1.sum_comp]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun rc _ => ?_
      congr 1 <;> funext x_1
      · by_cases h1 : x_1 ∈ C
        · by_cases h2 : (⟨x_1, h1⟩ : C) ∈ SaC
          · have h3 : (⟨x_1, h1⟩ : C) ∉ (univ.filter fun x : C => x.1 ∈ D) := by
              change (⟨x_1, h1⟩ : C) ∉ SD; rw [hset, Finset.mem_compl]; exact not_not.mpr h2
            simp only [h1, dite_true]
            rw [dite_eq_right (by simpa [SD] using h3), dite_eq_right (by simpa using Finset.notMem_compl.mpr h2)]
            rfl
          · have h3 : (⟨x_1, h1⟩ : C) ∈ (univ.filter fun x : C => x.1 ∈ D) := by
              change (⟨x_1, h1⟩ : C) ∈ SD; rw [hset]; exact Finset.mem_compl.mpr h2
            simp only [h1, dite_true]
            rw [dite_eq_left (by simpa [SD] using h3), dite_eq_left (Finset.mem_compl.mpr h2)]
            rfl
        · simp [h1]
      · by_cases h1 : x_1 ∈ C
        · by_cases h2 : (⟨x_1, h1⟩ : C) ∈ SaC
          · have h3 : (⟨x_1, h1⟩ : C) ∉ (univ.filter fun x : C => x.1 ∈ D) := by
              change (⟨x_1, h1⟩ : C) ∉ SD; rw [hset, Finset.mem_compl]; exact not_not.mpr h2
            simp only [h1, dite_true]
            rw [dite_eq_right (by simpa [SD] using h3), dite_eq_right (by simpa using Finset.notMem_compl.mpr h2)]
            rfl
          · have h3 : (⟨x_1, h1⟩ : C) ∈ (univ.filter fun x : C => x.1 ∈ D) := by
              change (⟨x_1, h1⟩ : C) ∈ SD; rw [hset]; exact Finset.mem_compl.mpr h2
            simp only [h1, dite_true]
            rw [dite_eq_left (by simpa [SD] using h3), dite_eq_left (Finset.mem_compl.mpr h2)]
            rfl
        · simp [h1]
    obtain ⟨_, _, _, heqD⟩ := negEnt_reindex eD (ptr SaCᶜ (ptr C ρ))
      (ptr_isHermitian SaCᶜ _ (ptr_isHermitian C ρ hρ))
      (ptr_posSemidef SaCᶜ _ (ptr_isHermitian C ρ hρ) (ptr_posSemidef C ρ hρ hnn))
      ((ptr_trace SaCᶜ _).trans ((ptr_trace C ρ).trans htr))
      (ptr D ρ) hptD
    rw [Finset.sum_insert ha]
    linarith

lemma ptr_comm_right {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (ρ : Matrix (X → Bool) (X → Bool) ℝ)
    (K : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ) :
    ptr A (ρ * matKron A 1 K) = ptr A (matKron A 1 K * ρ) := by
  let e : (X → Bool) ≃ (A → Bool) × ({x : X // x ∉ A} → Bool) := {
    toFun := fun w => (fun x => w x.1, fun x => w x.1)
    invFun := fun ⟨u, r⟩ x => if hx : x ∈ A then u ⟨x, hx⟩ else r ⟨x, hx⟩
    left_inv := fun w => by funext x; by_cases hx : x ∈ A <;> simp [hx]
    right_inv := fun ⟨u, r⟩ => by
      ext1
      · funext ⟨x, hx⟩; simp [hx]
      · funext ⟨x, hx⟩; simp [hx]
  }
  ext u v
  simp only [ptr, Matrix.mul_apply, matKron, Matrix.one_apply]
  have hL : ∑ r : {x : X // x ∉ A} → Bool, ∑ w : X → Bool,
      ρ (e.symm (u, r)) w *
        ((if (fun x : A => w x.1) = (fun x => e.symm (v, r) x.1) then (1 : ℝ) else 0) *
         K (fun x => w x.1) (fun x => e.symm (v, r) x.1)) =
      ∑ r : {x : X // x ∉ A} → Bool, ∑ r' : {x : X // x ∉ A} → Bool,
        ρ (e.symm (u, r)) (e.symm (v, r')) * K r' r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single v]
    · refine Finset.sum_congr rfl fun r' _ => ?_
      have h1 : (fun x : A => e.symm (v, r') x.1) = v := by funext ⟨x, hx⟩; simp [e, hx]
      have h2 : (fun x : A => e.symm (v, r) x.1) = v := by funext ⟨x, hx⟩; simp [e, hx]
      have h3 : (fun x : {x : X // x ∉ A} => e.symm (v, r') x.1) = r' := by funext ⟨x, hx⟩; simp [e, hx]
      have h4 : (fun x : {x : X // x ∉ A} => e.symm (v, r) x.1) = r := by funext ⟨x, hx⟩; simp [e, hx]
      rw [h1, h2, h3, h4]; simp
    · intro v' _ hne
      refine Finset.sum_eq_zero fun r' _ => ?_
      have h1 : (fun x : A => e.symm (v', r') x.1) = v' := by funext ⟨x, hx⟩; simp [e, hx]
      have h2 : (fun x : A => e.symm (v, r) x.1) = v := by funext ⟨x, hx⟩; simp [e, hx]
      rw [h1, h2]; simp [hne]
    · intro hn; exact (hn (mem_univ v)).elim
  have hR : ∑ r : {x : X // x ∉ A} → Bool, ∑ w : X → Bool,
      ((if (fun x : A => e.symm (u, r) x.1) = (fun x => w x.1) then (1 : ℝ) else 0) *
       K (fun x => e.symm (u, r) x.1) (fun x => w x.1)) *
      ρ w (e.symm (v, r)) =
      ∑ r : {x : X // x ∉ A} → Bool, ∑ r' : {x : X // x ∉ A} → Bool,
        K r r' * ρ (e.symm (u, r')) (e.symm (v, r)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · refine Finset.sum_congr rfl fun r' _ => ?_
      have h1 : (fun x : A => e.symm (u, r') x.1) = u := by funext ⟨x, hx⟩; simp [e, hx]
      have h2 : (fun x : A => e.symm (u, r) x.1) = u := by funext ⟨x, hx⟩; simp [e, hx]
      have h3 : (fun x : {x : X // x ∉ A} => e.symm (u, r') x.1) = r' := by funext ⟨x, hx⟩; simp [e, hx]
      have h4 : (fun x : {x : X // x ∉ A} => e.symm (u, r) x.1) = r := by funext ⟨x, hx⟩; simp [e, hx]
      rw [h1, h2, h3, h4]; simp
    · intro u' _ hne
      refine Finset.sum_eq_zero fun r' _ => ?_
      have h1 : (fun x : A => e.symm (u', r') x.1) = u' := by funext ⟨x, hx⟩; simp [e, hx]
      have h2 : (fun x : A => e.symm (u, r) x.1) = u := by funext ⟨x, hx⟩; simp [e, hx]
      rw [h1, h2]; simp [hne.symm]
    · intro hn; exact (hn (mem_univ u)).elim
  change (∑ r : {x : X // x ∉ A} → Bool, ∑ w : X → Bool,
      ρ (e.symm (u, r)) w *
        ((if (fun x : A => w x.1) = (fun x => e.symm (v, r) x.1) then (1 : ℝ) else 0) *
         K (fun x => w x.1) (fun x => e.symm (v, r) x.1))) =
    (∑ r : {x : X // x ∉ A} → Bool, ∑ w : X → Bool,
      ((if (fun x : A => e.symm (u, r) x.1) = (fun x => w x.1) then (1 : ℝ) else 0) *
       K (fun x => e.symm (u, r) x.1) (fun x => w x.1)) *
      ρ w (e.symm (v, r)))
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring

end PressAndKron

end FerroODCM
end
