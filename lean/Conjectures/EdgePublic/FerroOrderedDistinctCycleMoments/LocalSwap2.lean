import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.LocalSwap

/-
Local reconnection theorem (Z10) and its two-swap unweighted consequence
for cycle-collision variance preservation.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section LocalSwapZ10

lemma numCyc_mul_embPerm_le {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (π : Perm X) (f : Fin k → X) (hf : Function.Injective f) (τ : Perm (Fin k)) :
    (numCyc (π * embPerm f hf τ) : ℤ) - (numCyc π : ℤ) ≤ (k : ℤ) ∧
    -(k : ℤ) ≤ (numCyc (π * embPerm f hf τ) : ℤ) - (numCyc π : ℤ) := by
  have hstep : ∀ (ρ : Perm X) (a b : X),
      (numCyc (ρ * Equiv.swap a b) : ℤ) - (numCyc ρ : ℤ) ≤ 1 ∧
      -1 ≤ (numCyc (ρ * Equiv.swap a b) : ℤ) - (numCyc ρ : ℤ) := by
    intro ρ a b
    have ht1 := trace_permMat_swap_mul ρ a b
    have ht2 := trace_permMat_eq (ρ * Equiv.swap a b)
    have ht3 : (permMat (ρ * Equiv.swap a b)).trace = (permMat (Equiv.swap a b * ρ)).trace := by
      rw [← permMat_mul, ← permMat_mul, Matrix.trace_mul_comm]
    rw [permMat_mul] at ht1
    rw [ht2] at ht1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ numCyc ρ := by positivity
    by_cases hab : a = b
    · subst hab; simp [show ρ * Equiv.refl X = ρ from Equiv.trans_refl ρ]
    · by_cases hs : ρ.SameCycle a b
      · simp only [hab, hs, ite_false, ite_true] at ht1
        have heq : (2 : ℝ) ^ numCyc (ρ * Equiv.swap a b) = (2 : ℝ) ^ (numCyc ρ + 1) := by
          rw [pow_succ]; linarith
        have hn : numCyc (ρ * Equiv.swap a b) = numCyc ρ + 1 :=
          Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by exact_mod_cast heq)
        omega
      · simp only [hab, hs, ite_false] at ht1
        have heq : (2 : ℝ) ^ (numCyc (ρ * Equiv.swap a b) + 1) = (2 : ℝ) ^ numCyc ρ := by
          rw [pow_succ]; linarith
        have hn : numCyc (ρ * Equiv.swap a b) + 1 = numCyc ρ :=
          Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by exact_mod_cast heq)
        omega
  have hgen : ∀ (S : Finset (Fin k)) (σ : Perm (Fin k)), (∀ i, i ∉ S → σ i = i) →
      ∀ ρ : Perm X,
        (numCyc (ρ * embPerm f hf σ) : ℤ) - (numCyc ρ : ℤ) ≤ (S.card : ℤ) ∧
        -(S.card : ℤ) ≤ (numCyc (ρ * embPerm f hf σ) : ℤ) - (numCyc ρ : ℤ) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro σ hσ ρ
      have h1 : embPerm f hf σ = 1 := by
        ext x; by_cases hx : ∃ i, f i = x
        · obtain ⟨i, rfl⟩ := hx; simp [embPerm_apply_mem, hσ i (by simp)]
        · push Not at hx; exact embPerm_apply_notMem hf σ hx
      simp [h1]
    | @insert a S ha ih =>
      intro σ hσ ρ
      set σ' := (Equiv.swap a (σ.symm a)).trans σ
      have hσ'_fix : ∀ i, i ∉ S → σ' i = i := fun i hi => by
        by_cases hia : i = a
        · subst hia; simp [σ', Equiv.trans_apply]
        · have hσi : σ i = i := hσ i (by simp [hia, hi])
          have hne2 : i ≠ σ.symm a := fun h => hia (by have := congrArg σ h; rwa [σ.apply_symm_apply, hσi] at this)
          simp [σ', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hia hne2, hσi]
      have hmul : embPerm f hf σ = embPerm f hf σ' * Equiv.swap (f a) (f (σ.symm a)) := by
        ext x
        by_cases hx : ∃ i, f i = x
        · obtain ⟨i, rfl⟩ := hx
          simp only [Perm.mul_apply, embPerm_apply_mem]
          by_cases h1 : i = a
          · subst h1; simp [σ', Equiv.trans_apply, embPerm_apply_mem]
          · by_cases h2 : i = σ.symm a
            · subst h2; simp [σ', Equiv.trans_apply, embPerm_apply_mem]
            · have h1' : f i ≠ f a := fun h => h1 (hf h)
              have h2' : f i ≠ f (σ.symm a) := fun h => h2 (hf h)
              simp [σ', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1' h2',
                embPerm_apply_mem, Equiv.swap_apply_of_ne_of_ne h1 h2]
        · push Not at hx
          have h1 : x ≠ f a := fun h => hx a h.symm
          have h2 : x ≠ f (σ.symm a) := fun h => hx (σ.symm a) h.symm
          simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
            embPerm_apply_notMem hf _ hx]
      rw [hmul, ← mul_assoc]
      have h1 := ih σ' hσ'_fix ρ
      have h2 := hstep (ρ * embPerm f hf σ') (f a) (f (σ.symm a))
      rw [Finset.card_insert_of_notMem ha]; omega
  simpa [Fintype.card_fin] using hgen univ τ (fun i hi => (hi (mem_univ i)).elim) π

private lemma trace_torState_mul (l : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (A : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) :
    (torState l β * A).trace =
      ∑ π : Perm (Tor l), (ww l β π / tot l β (wt 0)) * (permMat π * A).trace := by
  rw [torState_eq_sum_prob l hβ, Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun π _ => by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private lemma trace_permMat_mul_symWord {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (π : Perm X) (f : Fin k → X) (hf : Function.Injective f) :
    (permMat π * symWord f hf).trace =
      (2 : ℝ) ^ numCyc π * ((k.factorial : ℝ)⁻¹ *
        ∑ τ : Perm (Fin k), (2 : ℝ) ^ ((numCyc (π * embPerm f hf τ) : ℤ) - (numCyc π : ℤ))) := by
  rw [symWord, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum,
    ← mul_assoc, mul_comm ((2 : ℝ) ^ numCyc π), mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [permMat_mul, trace_permMat_eq, ← zpow_natCast (2 : ℝ) (numCyc π),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_sub_cancel, zpow_natCast]

private lemma trace_permMat_mul_symWord_mul {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (π : Perm X) (f₁ f₂ : Fin k → X) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    (permMat π * (symWord f₁ hf₁ * symWord f₂ hf₂)).trace =
      (2 : ℝ) ^ numCyc π * ((k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
        ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
          (2 : ℝ) ^ ((numCyc (π * embPerm f₁ hf₁ τ₁ * embPerm f₂ hf₂ τ₂) : ℤ) - (numCyc π : ℤ))) := by
  rw [symWord, symWord, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  have h1 : (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ)⁻¹ *
      ∑ τ₁ : Perm (Fin k), (permMat π * (permMat (embPerm f₁ hf₁ τ₁) *
        ∑ τ₂ : Perm (Fin k), permMat (embPerm f₂ hf₂ τ₂))).trace) =
      (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
      ∑ τ₁ : Perm (Fin k), (permMat π * (permMat (embPerm f₁ hf₁ τ₁) *
        ∑ τ₂ : Perm (Fin k), permMat (embPerm f₂ hf₂ τ₂))).trace := by ring
  rw [h1]
  have h2 : ∑ τ₁ : Perm (Fin k), (permMat π * (permMat (embPerm f₁ hf₁ τ₁) *
        ∑ τ₂ : Perm (Fin k), permMat (embPerm f₂ hf₂ τ₂))).trace =
      (2 : ℝ) ^ numCyc π * ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
        (2 : ℝ) ^ ((numCyc (π * embPerm f₁ hf₁ τ₁ * embPerm f₂ hf₂ τ₂) : ℤ) - (numCyc π : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₁ _ => ?_
    rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₂ _ => ?_
    rw [← Matrix.mul_assoc, permMat_mul, permMat_mul, trace_permMat_eq,
      ← zpow_natCast (2 : ℝ) (numCyc π), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_sub_cancel, zpow_natCast]
  rw [h2]; ring

lemma torState_mul_symBox_trace (l r : ℕ) {β : ℝ} (hβ : 0 ≤ β) (z : Tor l) (k : ℕ) :
    (torState l β * symBox l r z k).trace =
    av l β 0 (fun π => ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
      ∑ f ∈ (injTuples k (boxSet l r z)).attach, (k.factorial : ℝ)⁻¹ *
        ∑ τ : Perm (Fin k),
          (2 : ℝ) ^ ((numCyc (π * embPerm (fun i => (f.1 i).1)
            (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) : ℤ) - (numCyc π : ℤ))) := by
  rw [trace_torState_mul l hβ, av_eq_sum_prob]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [symBox, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  have hsum : ∑ f ∈ (injTuples k (boxSet l r z)).attach,
      (permMat π * symWord (fun i => (f.1 i).1)
        (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h))).trace =
      (2 : ℝ) ^ numCyc π * ∑ f ∈ (injTuples k (boxSet l r z)).attach, (k.factorial : ℝ)⁻¹ *
        ∑ τ : Perm (Fin k), (2 : ℝ) ^ ((numCyc (π * embPerm (fun i => (f.1 i).1)
          (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) : ℤ) - (numCyc π : ℤ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => trace_permMat_mul_symWord π _ _
  have hsum' : ∑ f ∈ (injTuples k (boxSet l r z)).attach,
      (permMat π * symWord (fun i => (f.1 i).1)
        (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h))).trace = _ := hsum
  calc _ = (ww l β π / tot l β (wt 0)) * (((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
        ((2 : ℝ) ^ numCyc π * ∑ f ∈ (injTuples k (boxSet l r z)).attach, (k.factorial : ℝ)⁻¹ *
          ∑ τ : Perm (Fin k), (2 : ℝ) ^ ((numCyc (π * embPerm (fun i => (f.1 i).1)
            (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) : ℤ) - (numCyc π : ℤ)))) := by
        rw [hsum']
    _ = _ := by
        have hp : prob l β π = ww l β π * (2 : ℝ) ^ numCyc π / tot l β (wt 0) := by
          unfold prob; rw [wt_zero_eq_pow]
        rw [hp]; ring

lemma torState_mul_symBox_two_trace (l r : ℕ) {β : ℝ} (hβ : 0 ≤ β) (z₁ z₂ : Tor l) (k : ℕ) :
    (torState l β * (symBox l r z₁ k * symBox l r z₂ k)).trace =
    av l β 0 (fun π =>
      ((injTuples k (boxSet l r z₁)).card : ℝ)⁻¹ *
      ((injTuples k (boxSet l r z₂)).card : ℝ)⁻¹ *
      ∑ f₁ ∈ (injTuples k (boxSet l r z₁)).attach,
      ∑ f₂ ∈ (injTuples k (boxSet l r z₂)).attach,
        (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
        ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
          (2 : ℝ) ^ ((numCyc (π *
            embPerm (fun i => (f₁.1 i).1) (fun i j h => (mem_filter.mp f₁.2).2 (Subtype.ext h)) τ₁ *
            embPerm (fun i => (f₂.1 i).1) (fun i j h => (mem_filter.mp f₂.2).2 (Subtype.ext h)) τ₂) : ℤ) -
            (numCyc π : ℤ))) := by
  rw [trace_torState_mul l hβ, av_eq_sum_prob]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [symBox, symBox, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  have hsum : ∑ f₁ ∈ (injTuples k (boxSet l r z₁)).attach,
      (permMat π * (symWord (fun i => (f₁.1 i).1)
        (fun i j h => (mem_filter.mp f₁.2).2 (Subtype.ext h)) *
        ∑ f₂ ∈ (injTuples k (boxSet l r z₂)).attach, symWord (fun i => (f₂.1 i).1)
          (fun i j h => (mem_filter.mp f₂.2).2 (Subtype.ext h)))).trace =
      (2 : ℝ) ^ numCyc π * ∑ f₁ ∈ (injTuples k (boxSet l r z₁)).attach,
        ∑ f₂ ∈ (injTuples k (boxSet l r z₂)).attach,
          (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
          ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
            (2 : ℝ) ^ ((numCyc (π *
              embPerm (fun i => (f₁.1 i).1) (fun i j h => (mem_filter.mp f₁.2).2 (Subtype.ext h)) τ₁ *
              embPerm (fun i => (f₂.1 i).1) (fun i j h => (mem_filter.mp f₂.2).2 (Subtype.ext h)) τ₂) : ℤ) -
              (numCyc π : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₁ _ => ?_
    rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f₂ _ => trace_permMat_mul_symWord_mul π _ _ _ _
  calc _ = (ww l β π / tot l β (wt 0)) *
        (((injTuples k (boxSet l r z₁)).card : ℝ)⁻¹ *
        (((injTuples k (boxSet l r z₂)).card : ℝ)⁻¹ *
          ((2 : ℝ) ^ numCyc π * ∑ f₁ ∈ (injTuples k (boxSet l r z₁)).attach,
            ∑ f₂ ∈ (injTuples k (boxSet l r z₂)).attach,
              (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
              ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
                (2 : ℝ) ^ ((numCyc (π *
                  embPerm (fun i => (f₁.1 i).1) (fun i j h => (mem_filter.mp f₁.2).2 (Subtype.ext h)) τ₁ *
                  embPerm (fun i => (f₂.1 i).1) (fun i j h => (mem_filter.mp f₂.2).2 (Subtype.ext h)) τ₂) : ℤ) -
                  (numCyc π : ℤ))))) := by rw [hsum]
    _ = _ := by
        have hp : prob l β π = ww l β π * (2 : ℝ) ^ numCyc π / tot l β (wt 0) := by
          unfold prob; rw [wt_zero_eq_pow]
        rw [hp]; ring

/-- The local reconnection operator `K_{l, r, k}(z, F)(π)`. -/
def swapAvg (l r k : ℕ) (z : Tor l) (F : Perm (Tor l) → ℝ) (π : Perm (Tor l)) : ℝ :=
  ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
    ∑ f ∈ (injTuples k (boxSet l r z)).attach, (k.factorial : ℝ)⁻¹ *
      ∑ τ : Perm (Fin k),
        (2 : ℝ) ^ ((numCyc (π * embPerm (fun i => (f.1 i).1)
          (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ) : ℤ) - (numCyc π : ℤ)) *
        F (π * embPerm (fun i => (f.1 i).1)
          (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ)

/-- Exact local reconnection theorem (Z10) boundary-edge tail bound. -/

private lemma numCyc_drop_non_NB {l : ℕ} (NB : Finset (Edge l))
    (π₀ : Perm (Tor l)) (xs : List (Edge l)) :
    numCyc (π₀.trans (xs.foldl (fun a e => a.trans (edgeSwap e)) 1)) ≤
    numCyc (π₀.trans ((xs.filter (fun e => decide (e ∈ NB))).foldl (fun a e => a.trans (edgeSwap e)) 1)) +
    (xs.filter (fun e => decide (e ∉ NB))).length := by
  have hstep_mid : ∀ (ρ τ : Perm (Tor l)) (a : Edge l),
      numCyc ((ρ.trans (edgeSwap a)).trans τ) ≤ numCyc (ρ.trans τ) + 1 := by
    intro ρ τ a
    have hconj : (ρ.trans (edgeSwap a)).trans τ =
        Equiv.swap (τ a.1) (τ (tip a)) * (ρ.trans τ) := by
      apply Equiv.ext; intro x
      simp only [Equiv.trans_apply, Perm.mul_apply, edgeSwap]
      by_cases h1 : ρ x = a.1
      · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases h2 : ρ x = tip a
        · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · have h1' : τ (ρ x) ≠ τ a.1 := fun h => h1 (τ.injective h)
          have h2' : τ (ρ x) ≠ τ (tip a) := fun h => h2 (τ.injective h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
    have ht1 := trace_permMat_swap_mul (ρ.trans τ) (τ a.1) (τ (tip a))
    have ht2 := trace_permMat_eq (Equiv.swap (τ a.1) (τ (tip a)) * (ρ.trans τ))
    have ht3 : (permMat ((ρ.trans τ) * Equiv.swap (τ a.1) (τ (tip a)))).trace =
        (permMat (Equiv.swap (τ a.1) (τ (tip a)) * (ρ.trans τ))).trace := by
      rw [← permMat_mul, ← permMat_mul, Matrix.trace_mul_comm]
    rw [permMat_mul] at ht1
    rw [ht3, ht2] at ht1
    have hp : (0 : ℝ) < (2 : ℝ) ^ numCyc (ρ.trans τ) := by positivity
    have hle : (2 : ℝ) ^ numCyc (Equiv.swap (τ a.1) (τ (tip a)) * (ρ.trans τ)) ≤
        (2 : ℝ) ^ (numCyc (ρ.trans τ) + 1) := by
      rw [pow_succ]; rw [ht1]; split_ifs <;> linarith
    rw [hconj]
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by exact_mod_cast hle)
  induction xs generalizing π₀ with
  | nil => simp
  | cons a xs ih =>
    have hfold_step : ∀ (ys : List (Edge l)) (p : Perm (Tor l)),
        ys.foldl (fun a e => a.trans (edgeSwap e)) p =
        p.trans (ys.foldl (fun a e => a.trans (edgeSwap e)) 1) := by
      intro ys; induction ys with
      | nil => intro p; apply Equiv.ext; intro x; rfl
      | cons y ys ihy =>
        intro p; simp only [List.foldl_cons]; rw [ihy, ihy ((1 : Perm (Tor l)).trans _)]
        apply Equiv.ext; intro x; rfl
    simp only [List.foldl_cons, List.filter_cons]
    rw [hfold_step xs ((1 : Perm (Tor l)).trans (edgeSwap a))]
    by_cases ha : a ∈ NB
    · simp only [ha, decide_true, ↓reduceIte, not_true_eq_false, decide_false,
        Bool.false_eq_true, List.foldl_cons]
      rw [hfold_step _ ((1 : Perm (Tor l)).trans (edgeSwap a))]
      have hassoc : ∀ q : Perm (Tor l), π₀.trans (((1 : Perm (Tor l)).trans (edgeSwap a)).trans q) =
          (π₀.trans (edgeSwap a)).trans q := fun q => by apply Equiv.ext; intro x; rfl
      rw [hassoc, hassoc]; exact ih (π₀.trans (edgeSwap a))
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, not_false_eq_true,
        decide_true, List.length_cons]
      have hassoc : π₀.trans (((1 : Perm (Tor l)).trans (edgeSwap a)).trans
          (xs.foldl (fun a e => a.trans (edgeSwap e)) 1)) =
          (π₀.trans (edgeSwap a)).trans (xs.foldl (fun a e => a.trans (edgeSwap e)) 1) := by
        apply Equiv.ext; intro x; rfl
      rw [hassoc]
      have h1 : numCyc ((π₀.trans (edgeSwap a)).trans (xs.foldl (fun a e => a.trans (edgeSwap e)) 1)) ≤
          numCyc (π₀.trans (xs.foldl (fun a e => a.trans (edgeSwap e)) 1)) + 1 :=
        hstep_mid π₀ (xs.foldl (fun a e => a.trans (edgeSwap e)) 1) a
      have h2 := ih π₀
      exact (h1.trans (Nat.add_le_add_right h2 1)).trans_eq (by omega)

private lemma local_swap_Wbad_tau0 {l r : ℕ} {t : ℝ} (ht_pos : 0 < t) (z : Tor l) (τ₀ : Perm (Tor l)) :
    let NB := intEdges l r z ∪ extEdges l r z
    (∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
      ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
        (2 : ℝ) ^ numCyc (τ₀.trans (net e))) ≤
    (Real.exp (t * (bdryEdges l r z).card) - 1) *
      ∑ τ₂ : Perm (Tor l), edgeWt l NB t τ₂ * (2 : ℝ) ^ numCyc (τ₀.trans τ₂) := by
  intro NB
  have hterm_n : ∀ n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
      (∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
        (2 : ℝ) ^ numCyc (τ₀.trans (net e))) ≤
      ∑ m ∈ Finset.Icc 1 n,
        ((t * (bdryEdges l r z).card) ^ m / (m.factorial : ℝ)) *
        ((t / 2) ^ (n - m) / ((n - m).factorial : ℝ) *
          ∑ e₂ : Fin (n - m) → NB, (2 : ℝ) ^ numCyc (τ₀.trans (net (fun i => (e₂ i).1)))) := by
    intro n
    have hpart_I : ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
        (2 : ℝ) ^ numCyc (τ₀.trans (net e)) =
        ∑ I ∈ (univ : Finset (Fin n)).powerset.filter (fun I => 1 ≤ I.card),
          ∑ e ∈ univ.filter (fun e : Fin n → Edge l => (univ.filter fun i => e i ∈ bdryEdges l r z) = I),
            (2 : ℝ) ^ numCyc (τ₀.trans (net e)) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e; simp only [mem_filter, mem_univ, true_and, mem_biUnion, Finset.mem_powerset,
          Finset.subset_univ, exists_eq_right, Nat.one_le_iff_ne_zero, ne_eq,
          Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, not_forall, not_not]
        exact ⟨fun ⟨i, hi⟩ => ⟨univ.filter fun j => e j ∈ bdryEdges l r z, ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, rfl⟩,
          fun ⟨a, ⟨x, hx⟩, ha⟩ => ⟨x, by rw [← ha] at hx; exact (mem_filter.mp hx).2⟩⟩
      · intro I1 _ I2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hI_le : ∀ I : Finset (Fin n),
        (∑ e ∈ univ.filter (fun e : Fin n → Edge l => (univ.filter fun i => e i ∈ bdryEdges l r z) = I),
          (2 : ℝ) ^ numCyc (τ₀.trans (net e))) ≤
        ((2 * (bdryEdges l r z).card : ℝ) ^ I.card) *
          ∑ e₂ : Fin (n - I.card) → NB, (2 : ℝ) ^ numCyc (τ₀.trans (net (fun i => (e₂ i).1))) := by
      intro I
      have hIc : (Iᶜ : Finset (Fin n)).card = n - I.card := by rw [Finset.card_compl, Fintype.card_fin]
      let ordB : Fin (n - I.card) ≃o (Iᶜ : Finset (Fin n)) := (Iᶜ : Finset (Fin n)).orderIsoOfFin hIc
      let ordA : Fin I.card ≃o I := I.orderIsoOfFin rfl
      let eI : {e : Fin n → Edge l // (univ.filter fun i => e i ∈ bdryEdges l r z) = I} ≃
          (Fin I.card → bdryEdges l r z) × (Fin (n - I.card) → NB) := {
        toFun := fun ⟨e, he⟩ =>
          (fun i => ⟨e (ordA i).1, (mem_filter.mp (by rw [he]; exact (ordA i).2 :
              (ordA i).1 ∈ univ.filter fun j => e j ∈ bdryEdges l r z)).2⟩,
           fun j => ⟨e (ordB j).1, by
            have hnot : (ordB j).1 ∉ univ.filter fun i => e i ∈ bdryEdges l r z := by
              rw [he]; exact Finset.mem_compl.mp (ordB j).2
            simp only [mem_filter, mem_univ, true_and, bdryEdges, NB, Finset.mem_sdiff,
              not_not] at hnot
            exact hnot⟩)
        invFun := fun ⟨e₁, e₂⟩ =>
          ⟨fun x => if hx : x ∈ I then (e₁ (ordA.symm ⟨x, hx⟩)).1
            else (e₂ (ordB.symm ⟨x, Finset.mem_compl.mpr hx⟩)).1,
           by ext x; simp only [mem_filter, mem_univ, true_and]
              by_cases hx : x ∈ I
              · simp [hx, (e₁ _).2]
              · simp only [hx, dite_false, iff_false]
                have hm := (e₂ (ordB.symm ⟨x, Finset.mem_compl.mpr hx⟩)).2
                simp only [bdryEdges, Finset.mem_sdiff, not_and, not_not]
                exact fun _ => hm⟩
        left_inv := fun ⟨e, _⟩ => Subtype.ext (funext fun x => by by_cases hx : x ∈ I <;> simp [hx])
        right_inv := fun ⟨e₁, e₂⟩ => Prod.ext
          (funext fun i => Subtype.ext (by simp [(ordA i).2]))
          (funext fun j => Subtype.ext (by simp [Finset.mem_compl.mp (ordB j).2]))
      }
      have hsub_s : (∑ e ∈ univ.filter (fun e : Fin n → Edge l => (univ.filter fun i => e i ∈ bdryEdges l r z) = I),
          (2 : ℝ) ^ numCyc (τ₀.trans (net e))) =
          ∑ e : {e : Fin n → Edge l // (univ.filter fun i => e i ∈ bdryEdges l r z) = I},
            (2 : ℝ) ^ numCyc (τ₀.trans (net e.1)) :=
        Finset.sum_bij (fun e he => ⟨e, (mem_filter.mp he).2⟩)
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨e, he⟩ _ => ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub_s, ← eI.symm.sum_comp, Fintype.sum_prod_type]
      have heq_pw : ∀ {l₁ l₂ : List (Fin n)},
          l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
        intro l₁; induction l₁ with
        | nil => intro l₂ _ _ h; cases l₂ with | nil => rfl | cons b bs => nomatch (h b).mpr (by simp)
        | cons a as ih =>
          intro l₂ h1 h2 hm; cases l₂ with
          | nil => nomatch (hm a).mp (by simp)
          | cons b bs =>
            have hab : a = b := le_antisymm
              (by rcases List.mem_cons.mp ((hm b).mpr (by simp)) with rfl | hbas
                  · exact le_rfl
                  · exact le_of_lt ((List.pairwise_cons.mp h1).1 b hbas))
              (by rcases List.mem_cons.mp ((hm a).mp (by simp)) with rfl | habs
                  · exact le_rfl
                  · exact le_of_lt ((List.pairwise_cons.mp h2).1 a habs))
            subst hab; congr 1
            refine ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 fun x => ?_
            constructor
            · intro hxa; rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem _ hxa)) with rfl | hxb
              · exact (lt_irrefl x ((List.pairwise_cons.mp h1).1 x hxa)).elim
              · exact hxb
            · intro hxb; rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem _ hxb)) with rfl | hxa
              · exact (lt_irrefl x ((List.pairwise_cons.mp h2).1 x hxb)).elim
              · exact hxa
      have hbd_e : ∀ e₁ e₂, (2 : ℝ) ^ numCyc (τ₀.trans (net (eI.symm (e₁, e₂)).1)) ≤
          (2 : ℝ) ^ I.card * (2 : ℝ) ^ numCyc (τ₀.trans (net (fun i => (e₂ i).1))) := by
        intro e₁ e₂
        set e := (eI.symm (e₁, e₂)).1
        have hsub_eq := (eI.symm (e₁, e₂)).2
        have hd := numCyc_drop_non_NB NB τ₀ ((List.finRange n).map e)
        have hbi : ∀ i : Fin n, e i ∈ bdryEdges l r z ↔ i ∈ I := fun i => by
          have := congrArg (i ∈ ·) hsub_eq
          simpa only [mem_filter, mem_univ, true_and, eq_iff_iff] using this
        have hnbi : ∀ i : Fin n, e i ∈ NB ↔ i ∉ I := fun i => by
          rw [← hbi i]; simp only [bdryEdges, NB, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact not_not.symm
        have hlen_bd : (((List.finRange n).map e).filter (fun a => decide (a ∉ NB))).length = I.card := by
          rw [List.filter_map, List.length_map]
          change (List.filter (fun i => decide (e i ∉ NB)) (List.finRange n)).length = I.card
          have h1 : (List.finRange n).filter (fun i => decide (e i ∉ NB)) =
              (List.finRange n).filter (fun i => decide (i ∈ I)) :=
            List.filter_congr fun i _ => decide_eq_decide.mpr (by rw [hnbi i, not_not])
          rw [h1]
          have hpw := (List.pairwise_lt_finRange n).filter (fun i => decide (i ∈ I))
          rw [← List.toFinset_card_of_nodup hpw.nodup]
          congr 1; ext i; simp
        have hfilt_nb : (((List.finRange n).map e).filter (fun a => decide (a ∈ NB))).foldl
            (fun acc a => acc.trans (edgeSwap a)) 1 = net (fun i => (e₂ i).1) := by
          rw [List.filter_map, List.foldl_map]
          change List.foldl (fun x y => Equiv.trans x (edgeSwap (e y))) (1 : Perm (Tor l))
            (List.filter (fun i => decide (e i ∈ NB)) (List.finRange n)) = net (fun i => (e₂ i).1)
          have h1 : (List.finRange n).filter (fun i => decide (e i ∈ NB)) =
              (List.finRange (n - I.card)).map (fun j => (ordB j).1) := by
            have hf : (List.finRange n).filter (fun i => decide (e i ∈ NB)) =
                (List.finRange n).filter (fun i => decide (i ∈ Iᶜ)) :=
              List.filter_congr fun i _ => decide_eq_decide.mpr (by rw [hnbi i, Finset.mem_compl])
            rw [hf]
            have hpw1 := (List.pairwise_lt_finRange n).filter (fun i => decide (i ∈ Iᶜ))
            have hpw2 : ((List.finRange (n - I.card)).map (fun j => (ordB j).1)).Pairwise (· < ·) := by
              rw [List.pairwise_map]; exact (List.pairwise_lt_finRange (n - I.card)).imp fun h => ordB.strictMono h
            exact heq_pw hpw1 hpw2 fun x => by
              simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
              exact ⟨fun hx => ⟨ordB.symm ⟨x, hx⟩, by simp⟩, fun ⟨j, hj⟩ => hj ▸ (ordB j).2⟩
          rw [h1, List.foldl_map]; unfold net
          exact congrArg (fun f : Perm (Tor l) → Fin (n - I.card) → Perm (Tor l) =>
              List.foldl f 1 (List.finRange (n - I.card)))
            (funext fun acc => funext fun j => by simp [e, eI, Finset.mem_compl.mp (ordB j).2])
        have hnet_m : ((List.finRange n).map e).foldl (fun acc a => acc.trans (edgeSwap a)) 1 = net e := by
          rw [List.foldl_map]; rfl
        rw [hnet_m, hfilt_nb, hlen_bd] at hd
        calc (2 : ℝ) ^ numCyc (τ₀.trans (net e))
            ≤ (2 : ℝ) ^ (numCyc (τ₀.trans (net (fun i => (e₂ i).1))) + I.card) :=
              pow_le_pow_right₀ (by norm_num) hd
          _ = _ := by rw [pow_add, mul_comm]
      calc ∑ e₁, ∑ e₂, (2 : ℝ) ^ numCyc (τ₀.trans (net (eI.symm (e₁, e₂)).1))
          ≤ ∑ _e₁ : Fin I.card → bdryEdges l r z, ∑ e₂ : Fin (n - I.card) → NB,
              (2 : ℝ) ^ I.card * (2 : ℝ) ^ numCyc (τ₀.trans (net (fun i => (e₂ i).1))) :=
            Finset.sum_le_sum fun e₁ _ => Finset.sum_le_sum fun e₂ _ => hbd_e e₁ e₂
        _ = ((2 * (bdryEdges l r z).card : ℝ) ^ I.card) * _ := by
            simp_rw [← Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_fun,
              Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow]
            ring
    rw [hpart_I]
    have hsum_I := Finset.sum_le_sum fun I (_ : I ∈ (univ : Finset (Fin n)).powerset.filter (fun I => 1 ≤ I.card)) => hI_le I
    have hsum_eq : ∑ I ∈ (univ : Finset (Fin n)).powerset.filter (fun I => 1 ≤ I.card),
          ((2 * (bdryEdges l r z).card : ℝ) ^ I.card) *
            ∑ e₂ : Fin (n - I.card) → NB, (2 : ℝ) ^ numCyc (τ₀.trans (net (fun i => (e₂ i).1))) =
        ∑ m ∈ Finset.Icc 1 n, (n.choose m : ℝ) * ((2 * (bdryEdges l r z).card : ℝ) ^ m) *
          ∑ e₂ : Fin (n - m) → NB, (2 : ℝ) ^ numCyc (τ₀.trans (net (fun i => (e₂ i).1))) := by
      have hb : (univ : Finset (Fin n)).powerset.filter (fun I => 1 ≤ I.card) =
          (Finset.Icc 1 n).biUnion (fun m => Finset.powersetCard m (univ : Finset (Fin n))) := by
        ext I; simp only [mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨I.card, ⟨h, (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)⟩, rfl⟩,
          fun ⟨m, ⟨hm, _⟩, hc⟩ => hc ▸ hm⟩
      rw [hb, Finset.sum_biUnion (fun m1 _ m2 _ hne => Finset.disjoint_left.mpr fun I h1 h2 =>
        hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_powersetCard.mp hI).2],
        Finset.sum_const, Finset.card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    refine (mul_le_mul_of_nonneg_left (hsum_I.trans_eq hsum_eq) (by positivity)).trans_eq ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hcb := Nat.choose_mul_factorial_mul_factorial hmn
    have hcr : (n.choose m : ℝ) * ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) = (n.factorial : ℝ) := by
      exact_mod_cast (by linarith : n.choose m * (m.factorial * (n - m).factorial) = n.factorial)
    have ht_p : (t / 2) ^ n = (t / 2) ^ m * (t / 2) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hmn]
    have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((n - m).factorial : ℝ) ≠ 0 := by positivity
    have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [ht_p, show (t * (bdryEdges l r z).card : ℝ) ^ m = t ^ m * ((bdryEdges l r z).card : ℝ) ^ m by rw [mul_pow],
      show (2 * (bdryEdges l r z).card : ℝ) ^ m = (2 : ℝ) ^ m * ((bdryEdges l r z).card : ℝ) ^ m by rw [mul_pow]]
    have h2m : (t / 2) ^ m * (2 : ℝ) ^ m = t ^ m := by rw [← mul_pow]; congr 1; ring
    field_simp; rw [← hcr, ← h2m]; ring
  -- Sum hterm_n over n via Cauchy product!
  let fA : ℕ → ℝ := fun m => if 1 ≤ m then (t * (bdryEdges l r z).card) ^ m / (m.factorial : ℝ) else 0
  let fB : ℕ → ℝ := fun k => (t / 2) ^ k / (k.factorial : ℝ) *
    ∑ e₂ : Fin k → NB, (2 : ℝ) ^ numCyc (τ₀.trans (net (fun i => (e₂ i).1)))
  have hfA_sum : Summable fA :=
    (Real.summable_pow_div_factorial _).of_nonneg_of_le
      (fun m => by dsimp only [fA]; split_ifs <;> positivity)
      (fun m => by dsimp only [fA]; split_ifs; exact le_rfl; positivity)
  have hcyc_le : ∀ σ : Perm (Tor l), numCyc σ ≤ Vol l := fun σ =>
    (Finset.card_image_le (s := univ) (f := cycSet σ)).trans_eq (by rw [card_univ, card_tor])
  have hfB_sum : Summable fB :=
    ((Real.summable_pow_div_factorial (t / 2 * (NB.card : ℝ))).mul_right ((2 : ℝ) ^ Vol l)).of_nonneg_of_le
      (fun k => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
      (fun k => by
        dsimp only [fB]
        have hsum_le : ∑ e₂ : Fin k → NB, (2 : ℝ) ^ numCyc (τ₀.trans (net (fun i => (e₂ i).1))) ≤
            (NB.card : ℝ) ^ k * (2 : ℝ) ^ Vol l := by
          calc ∑ e₂ : Fin k → NB, (2 : ℝ) ^ numCyc (τ₀.trans (net (fun i => (e₂ i).1)))
              ≤ ∑ _e₂ : Fin k → NB, (2 : ℝ) ^ Vol l := Finset.sum_le_sum fun e₂ _ =>
                pow_le_pow_right₀ (by norm_num) (hcyc_le _)
            _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        calc (t / 2) ^ k / (k.factorial : ℝ) * ∑ e₂ : Fin k → NB, (2 : ℝ) ^ numCyc _
            ≤ (t / 2) ^ k / (k.factorial : ℝ) * ((NB.card : ℝ) ^ k * (2 : ℝ) ^ Vol l) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = _ := by rw [mul_pow]; ring)
  have hts_A : ∑' m, fA m = Real.exp (t * (bdryEdges l r z).card) - 1 := by
    have hexp : Real.exp (t * (bdryEdges l r z).card) =
        ∑' b : ℕ, (t * (bdryEdges l r z).card) ^ b / (b.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have h0 := (Real.summable_pow_div_factorial (t * (bdryEdges l r z).card)).tsum_eq_zero_add
    have h1 : ∑' m, fA m = ∑' m, (t * (bdryEdges l r z).card) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [hfA_sum.tsum_eq_zero_add]; simp [fA]
    rw [h1, hexp, h0]; simp
  have hts_B : ∑' k, fB k = ∑ τ₂ : Perm (Tor l), edgeWt l NB t τ₂ * (2 : ℝ) ^ numCyc (τ₀.trans τ₂) := by
    simp_rw [edgeWt, ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun τ₂ _ => (edgeWt_summable l NB t τ₂).mul_right _]
    refine tsum_congr fun k => ?_
    dsimp only [fB]
    trans (t / 2) ^ k / (k.factorial : ℝ) * ∑ τ₂ : Perm (Tor l),
        (∑ e : Fin k → NB, if net (fun i => (e i).1) = τ₂ then (1 : ℝ) else 0) *
          (2 : ℝ) ^ numCyc (τ₀.trans τ₂)
    · congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      rw [Finset.sum_eq_single (net (fun i => (e₂ i).1)) (fun _ _ hne => by simp [hne.symm])
        (fun hn => (hn (mem_univ _)).elim)]
      simp
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hlhs_sum : Summable (fun n : ℕ => (t / 2) ^ n / (n.factorial : ℝ) *
      ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
        (2 : ℝ) ^ numCyc (τ₀.trans (net e))) :=
    ((Real.summable_pow_div_factorial (t / 2 * (Fintype.card (Edge l) : ℝ))).mul_right ((2 : ℝ) ^ Vol l)).of_nonneg_of_le
      (fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
      (fun n => by
        have hsum_le : ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
            (2 : ℝ) ^ numCyc (τ₀.trans (net e)) ≤
            (Fintype.card (Edge l) : ℝ) ^ n * (2 : ℝ) ^ Vol l :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity).trans
            ((Finset.sum_le_sum fun e (_ : e ∈ univ) =>
              pow_le_pow_right₀ (by norm_num) (hcyc_le (τ₀.trans (net e)))).trans_eq
              (by simp [Fintype.card_fin]))
        calc (t / 2) ^ n / (n.factorial : ℝ) *
              ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
                (2 : ℝ) ^ numCyc (τ₀.trans (net e))
            ≤ (t / 2) ^ n / (n.factorial : ℝ) * ((Fintype.card (Edge l) : ℝ) ^ n * (2 : ℝ) ^ Vol l) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = _ := by rw [mul_pow]; ring)
  rw [← hts_A, ← hts_B,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfA_sum.norm hfB_sum.norm]
  refine Summable.tsum_le_tsum (fun n => (hterm_n n).trans_eq ?_) hlhs_sum
    (summable_sum_mul_antidiagonal_of_summable_mul
      (summable_mul_of_summable_norm hfA_sum.norm hfB_sum.norm))
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => fA a * fB b)]
  symm
  rw [show (∑ m ∈ Finset.range (n + 1), fA m * fB (n - m)) =
      ∑ m ∈ (Finset.range (n + 1)).filter (1 ≤ ·), fA m * fB (n - m) by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ => by dsimp only [fA]; split_ifs <;> simp]
  refine Finset.sum_congr (by ext m; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega) fun m hm => by
    have h1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    dsimp only [fA, fB]; rw [if_pos h1]

lemma local_swap_Wbad_sum {l r : ℕ} {β t : ℝ} (hβ : 0 < β) (ht_pos : 0 < t)
    (ht_ltβ : t < β) (hr_pos : 1 ≤ r) (hr_le : r ≤ l + 2) (ht3_lt : t * (3 * (r + 1 : ℝ) ^ 3) < 1)
    (z : Tor l) (Wgood : Perm (Tor l) → ℝ)
    (hWgood_eq : ∀ π, Wgood π = ∑ τ₀ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
      if τ₀.trans τ₂ = π then edgeWt l univ (β - t) τ₀ * edgeWt l (intEdges l r z ∪ extEdges l r z) t τ₂ else 0)
    (hWgood_le : ∀ π, Wgood π ≤ ww l β π) :
    ∑ π : Perm (Tor l), (ww l β π - Wgood π) * (2 : ℝ) ^ numCyc π ≤
      (12 * ((r + 1 : ℝ) ^ 2)) * t * tot l β (wt 0) := by
  let preW : Perm (Tor l) → ℝ := edgeWt l univ (β - t)
  let noBdryW : Tor l → Perm (Tor l) → ℝ := fun z => edgeWt l (intEdges l r z ∪ extEdges l r z) t
  let bdry_bd : ℝ := 12 * ((r + 1 : ℝ) ^ 2)
  let Z : ℝ := tot l β (wt 0)
  have hβt_nn : 0 ≤ β - t := by linarith
  have hpre_nn : ∀ π, 0 ≤ preW π := fun π => edgeWt_nonneg univ hβt_nn π
  have hww_eq_edgeWt : ∀ π, ww l β π = edgeWt l univ β π := fun π => by
    unfold ww edgeWt
    refine tsum_congr fun n => ?_; congr 1
    let eU : (Fin n → (univ : Finset (Edge l))) ≃ (Fin n → Edge l) :=
      { toFun := fun f i => (f i).1, invFun := fun f i => ⟨f i, mem_univ _⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact (eU.sum_comp (fun e : Fin n → Edge l => if net e = π then (1 : ℝ) else 0)).symm
  have hWgood_eq_z : ∀ π, Wgood π = ∑ τ₀ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
      if τ₀.trans τ₂ = π then preW τ₀ * noBdryW z τ₂ else 0 := hWgood_eq
  have hWgood_le_z : ∀ π, Wgood π ≤ ww l β π := hWgood_le
  set NB := intEdges l r z ∪ extEdges l r z
  have hnb_c : (bdryEdges l r z).card ≤ 6 * (r + 1) ^ 2 := card_bdryEdges_le hr_le z
  have hsplit : ∑ π : Perm (Tor l), (ww l β π - Wgood π) * (2 : ℝ) ^ numCyc π =
      ∑ τ₀ : Perm (Tor l), preW τ₀ *
        ∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
          ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
            (2 : ℝ) ^ numCyc (τ₀.trans (net e)) := by
    have hww_c : ∀ π, ww l β π = ∑ τ₀ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
        if τ₀.trans τ₂ = π then preW τ₀ * edgeWt l univ t τ₂ else 0 := fun π => by
      rw [hww_eq_edgeWt π]
      have hconv := edgeWt_conv (l := l) univ (β - t) t π
      rw [show (β - t) + t = β by ring] at hconv
      exact hconv
    simp_rw [hWgood_eq_z, hww_c]
    trans ∑ π : Perm (Tor l), ∑ τ₀ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
        ((if τ₀.trans τ₂ = π then preW τ₀ * edgeWt l univ t τ₂ else 0) -
         (if τ₀.trans τ₂ = π then preW τ₀ * noBdryW z τ₂ else 0)) * (2 : ℝ) ^ numCyc π
    · refine Finset.sum_congr rfl fun π _ => by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ₀ _ => by rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ₀ _ => ?_
    rw [Finset.sum_comm]
    have hmid : ∑ τ₂ : Perm (Tor l), ∑ π : Perm (Tor l),
        ((if τ₀.trans τ₂ = π then preW τ₀ * edgeWt l univ t τ₂ else 0) -
         (if τ₀.trans τ₂ = π then preW τ₀ * noBdryW z τ₂ else 0)) *
        (2 : ℝ) ^ numCyc π =
        preW τ₀ * ∑ τ₂ : Perm (Tor l), (edgeWt l univ t τ₂ - noBdryW z τ₂) *
          (2 : ℝ) ^ numCyc (τ₀.trans τ₂) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ₂ _ => ?_
      rw [Finset.sum_eq_single (τ₀.trans τ₂) (fun π _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
      simp; ring
    have hmid' : ∑ y : Perm (Tor l), ∑ x : Perm (Tor l),
        ((if τ₀.trans y = x then preW τ₀ * edgeWt l univ t y else 0) -
         (if τ₀.trans y = x then preW τ₀ * noBdryW z y else 0)) *
        (2 : ℝ) ^ numCyc x =
        preW τ₀ * ∑ τ₂ : Perm (Tor l), (edgeWt l univ t τ₂ - noBdryW z τ₂) *
          (2 : ℝ) ^ numCyc (τ₀.trans τ₂) := hmid
    rw [hmid']; congr 1
    have hdiff_τ : ∀ τ₂ : Perm (Tor l), edgeWt l univ t τ₂ - noBdryW z τ₂ =
        ∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
          ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
            if net e = τ₂ then (1 : ℝ) else 0 := by
      intro τ₂; unfold noBdryW edgeWt
      rw [← (edgeWt_summable l univ t τ₂).tsum_sub (edgeWt_summable l NB t τ₂)]
      refine tsum_congr fun n => ?_; rw [← mul_sub]; congr 1
      let incl : (Fin n → NB) → (Fin n → Edge l) := fun e i => (e i).1
      have hnb_eq : (∑ e : Fin n → NB, if net (fun i => (e i).1) = τ₂ then (1 : ℝ) else 0) =
          ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∀ i, e i ∈ NB),
            if net e = τ₂ then (1 : ℝ) else 0 := by
        refine Finset.sum_bij (fun e _ => incl e)
          (fun e _ => mem_filter.mpr ⟨mem_univ _, fun i => (e i).2⟩)
          (fun e1 _ e2 _ h => funext fun i => Subtype.ext (congrFun h i))
          (fun e he => ⟨fun i => ⟨e i, (mem_filter.mp he).2 i⟩, mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      let eU : (Fin n → (univ : Finset (Edge l))) ≃ (Fin n → Edge l) :=
        { toFun := fun f i => (f i).1, invFun := fun f i => ⟨f i, mem_univ _⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have heq_u : (∑ e : Fin n → (univ : Finset (Edge l)), if net (fun i => (e i).1) = τ₂ then (1 : ℝ) else 0) =
          ∑ e : Fin n → Edge l, if net e = τ₂ then (1 : ℝ) else 0 :=
        eU.sum_comp (fun e : Fin n → Edge l => if net e = τ₂ then (1 : ℝ) else 0)
      rw [heq_u, hnb_eq]
      have hcomp : (univ.filter fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z) =
          univ \ (univ.filter fun e : Fin n → Edge l => ∀ i, e i ∈ NB) := by
        ext e; simp [bdryEdges, NB]
      rw [hcomp, ← Finset.sum_sdiff (Finset.subset_univ _)]; ring
    have hsm_b : ∀ τ₂ : Perm (Tor l), Summable (fun n : ℕ => (t / 2) ^ n / (n.factorial : ℝ) *
        ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
          if net e = τ₂ then (1 : ℝ) else 0) := fun τ₂ =>
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
        (fun n => mul_le_mul_of_nonneg_left (by
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
            (univ.filter fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z))
            (f := fun e : Fin n → Edge l => if net e = τ₂ then (1 : ℝ) else 0)
            (fun _ _ _ => by split_ifs <;> norm_num)
          let eU : (Fin n → Edge l) ≃ (Fin n → (univ : Finset (Edge l))) :=
            { toFun := fun f i => ⟨f i, mem_univ _⟩, invFun := fun f i => (f i).1,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          rwa [← eU.symm.sum_comp] at h1) (by positivity))
        (edgeWt_summable l univ t τ₂)
    simp_rw [hdiff_τ, ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun τ₂ _ => (hsm_b τ₂).mul_right _]
    refine tsum_congr fun n => ?_
    trans (t / 2) ^ n / (n.factorial : ℝ) * ∑ τ₂ : Perm (Tor l),
        (∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
          if net e = τ₂ then (1 : ℝ) else 0) * (2 : ℝ) ^ numCyc (τ₀.trans τ₂)
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (net e) (fun τ₂ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
    simp
  have hbound_τ₀ : ∀ τ₀ : Perm (Tor l),
      (∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
        ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
          (2 : ℝ) ^ numCyc (τ₀.trans (net e))) ≤
      (Real.exp (t * (bdryEdges l r z).card) - 1) *
        ∑ τ₂ : Perm (Tor l), noBdryW z τ₂ * (2 : ℝ) ^ numCyc (τ₀.trans τ₂) :=
    fun τ₀ => local_swap_Wbad_tau0 ht_pos z τ₀
  rw [hsplit]
  have hexp_bd : Real.exp (t * (bdryEdges l r z).card) - 1 ≤ bdry_bd * t := by
    have hx_le : t * ((bdryEdges l r z).card : ℝ) ≤ 1 := by
      have hc : ((bdryEdges l r z).card : ℝ) ≤ 6 * (r + 1 : ℝ) ^ 2 := by exact_mod_cast hnb_c
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      have h63 : 6 * (r + 1 : ℝ) ^ 2 ≤ 3 * (r + 1 : ℝ) ^ 3 := by nlinarith
      have h2 : t * (3 * (r + 1 : ℝ) ^ 3) < 1 := ht3_lt
      nlinarith
    have h1 := Real.exp_bound (x := t * ((bdryEdges l r z).card : ℝ)) (n := 2)
      (by rw [abs_of_nonneg (by positivity)]; exact hx_le) (by norm_num)
    have hsum2 : ∑ m ∈ Finset.range 2, (t * ((bdryEdges l r z).card : ℝ)) ^ m / (m.factorial : ℝ) =
        1 + t * ((bdryEdges l r z).card : ℝ) := by simp [Finset.sum_range_succ]
    rw [hsum2] at h1
    have h2 := (abs_le.mp h1).2
    have h3 : |(t * ((bdryEdges l r z).card : ℝ))| ^ 2 * ((Nat.succ 2 : ℕ) / ((Nat.factorial 2 : ℕ) * (2 : ℕ))) ≤
        t * ((bdryEdges l r z).card : ℝ) := by
      rw [abs_of_nonneg (by positivity)]; push_cast; norm_num
      nlinarith [show 0 ≤ t * (bdryEdges l r z).card by positivity]
    have hc : ((bdryEdges l r z).card : ℝ) ≤ 6 * (r + 1 : ℝ) ^ 2 := by exact_mod_cast hnb_c
    dsimp only [bdry_bd]; nlinarith
  have hZgood : ∑ τ₀ : Perm (Tor l), preW τ₀ *
      ∑ τ₂ : Perm (Tor l), noBdryW z τ₂ * (2 : ℝ) ^ numCyc (τ₀.trans τ₂) ≤ Z := by
    have : ∑ τ₀, preW τ₀ * ∑ τ₂, noBdryW z τ₂ * (2 : ℝ) ^ numCyc (τ₀.trans τ₂) =
        ∑ π : Perm (Tor l), Wgood π * (2 : ℝ) ^ numCyc π := by
      simp_rw [hWgood_eq_z, Finset.sum_mul]
      trans ∑ τ₀, ∑ τ₂, preW τ₀ * noBdryW z τ₂ * (2 : ℝ) ^ numCyc (τ₀.trans τ₂)
      · refine Finset.sum_congr rfl fun τ₀ _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ₂ _ => by ring
      · symm
        trans ∑ π : Perm (Tor l), ∑ τ₀ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
            (if τ₀.trans τ₂ = π then preW τ₀ * noBdryW z τ₂ else 0) * (2 : ℝ) ^ numCyc π
        · exact Finset.sum_congr rfl fun _ _ => rfl
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ₀ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ₂ _ => ?_
        rw [Finset.sum_eq_single (τ₀.trans τ₂) (fun _ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
        simp
    rw [this, show Z = ∑ π : Perm (Tor l), ww l β π * (2 : ℝ) ^ numCyc π by
      dsimp only [Z]; rw [tot_eq_sum_ww]; exact Finset.sum_congr rfl fun π _ => by rw [wt_zero_eq_pow]]
    exact Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_right (hWgood_le_z π) (by positivity)
  calc _ ≤ ∑ τ₀, preW τ₀ * ((Real.exp (t * (bdryEdges l r z).card) - 1) *
          ∑ τ₂, noBdryW z τ₂ * (2 : ℝ) ^ numCyc (τ₀.trans τ₂)) :=
        Finset.sum_le_sum fun τ₀ _ => mul_le_mul_of_nonneg_left (hbound_τ₀ τ₀) (hpre_nn τ₀)
    _ = (Real.exp (t * (bdryEdges l r z).card) - 1) *
          ∑ τ₀, preW τ₀ * ∑ τ₂, noBdryW z τ₂ * (2 : ℝ) ^ numCyc (τ₀.trans τ₂) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (bdry_bd * t) * Z := mul_le_mul hexp_bd hZgood
        (Finset.sum_nonneg fun τ₀ _ => mul_nonneg (hpre_nn τ₀)
          (Finset.sum_nonneg fun τ₂ _ => mul_nonneg (edgeWt_nonneg _ ht_pos.le τ₂) (by positivity)))
        (by positivity)

lemma z10_fInj {l r k : ℕ} {z : Tor l} (f : {g // g ∈ injTuples k (boxSet l r z)}) :
    Function.Injective (fun i => (f.1 i).1) :=
  fun _ _ h => (mem_filter.mp f.2).2 (Subtype.ext h)

lemma z10_hc1 (m : ℝ) (hm_pos : 0 < m) (hη_le1 : 2 * m ≤ 1) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * ak k (2 * m) ≤ 1 := by
  rw [ak_eq_integral]
  have hconv : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ((1 + (2 * m) * z) / 2) ^ k ≤
      ((1 + 2 * m) / 2) * ((1 + z) / 2) ^ k + ((1 - 2 * m) / 2) * ((1 - z) / 2) ^ k :=
    fun z hz => by
      rw [show (1 + (2 * m) * z) / 2 =
        ((1 + 2 * m) / 2) * ((1 + z) / 2) + ((1 - 2 * m) / 2) * ((1 - z) / 2) by ring]
      exact convexOn_pow k |>.2 (Set.mem_Ici.mpr (by linarith [hz.1]))
        (Set.mem_Ici.mpr (by linarith [hz.2])) (by linarith) (by linarith) (by ring)
  have h1 : ∫ z in (-1 : ℝ)..1, ((1 + z) / 2) ^ k = 2 / ((k + 1 : ℕ) : ℝ) := by
    have hbi := beta_integral_sym k 0
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, add_zero, Nat.factorial_succ,
      Nat.cast_mul, pow_zero] at hbi
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1f : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hbi' : 2⁻¹ * ∫ z in (-1 : ℝ)..1, ((1 + z) / 2) ^ k = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [hbi]; field_simp
    have hbi2 := congrArg (fun x : ℝ => 2 * ((k + 1 : ℕ) : ℝ) * x) hbi'
    field_simp at hbi2
    rw [eq_div_iff hk1f]; linarith
  have h2 : ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ k = 2 / ((k + 1 : ℕ) : ℝ) := by
    have hbi := beta_integral_sym 0 k
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, Nat.factorial_succ,
      Nat.cast_mul, pow_zero] at hbi
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1f : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hbi' : 2⁻¹ * ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ k = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [hbi]; field_simp
    have hbi2 := congrArg (fun x : ℝ => 2 * ((k + 1 : ℕ) : ℝ) * x) hbi'
    field_simp at hbi2
    rw [eq_div_iff hk1f]; linarith
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (-1 : ℝ) ≤ 1)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    hconv
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2] at hmono
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hint : (2 : ℝ)⁻¹ * ∫ z in (-1 : ℝ)..1, ((1 + (2 * m) * z) / 2) ^ k ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    have hr : (1 + 2 * m) / 2 * (2 / ((k + 1 : ℕ) : ℝ)) + (1 - 2 * m) / 2 * (2 / ((k + 1 : ℕ) : ℝ)) =
        2 / ((k + 1 : ℕ) : ℝ) := by ring
    rw [hr] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    have h2r : (2 : ℝ)⁻¹ * (2 / ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) := by ring
    linarith
  calc ((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ * ∫ z in (-1 : ℝ)..1, ((1 + (2 * m) * z) / 2) ^ k)
      ≤ ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hint hk1.le
    _ = 1 := by field_simp

lemma z10_hov_lim {β : ℝ} (hβ : 0 < β) (d : ℕ) (hd_pos : 0 < d) (overlap_c : ℝ)
    (hoc_nn : 0 ≤ overlap_c) :
    Tendsto (fun j : ℕ =>
      overlap_c / (Vol (2 * j + 1) : ℝ) *
        ((d.factorial : ℝ) * (2 / min (β / 2) (1 / Real.log ((Vol (2 * j + 1) : ℝ) + 2))) ^ d) ^ 2)
      atTop (nhds 0) := by
  have hV : Tendsto (fun j : ℕ => (Vol (2 * j + 1) : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp
      (StrictMono.tendsto_atTop fun a b hab => by
        unfold Vol; exact Nat.pow_lt_pow_left (by omega) (by norm_num)))
  have hpow_lim : Tendsto (fun x : ℝ => (Real.log x) ^ (2 * d) / x) atTop (nhds 0) := by
    have h := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / (2 * (d : ℝ) + 1) by positivity)
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / (2 * (d : ℝ) + 1))) atTop (nhds 0) :=
      h.tendsto_div_nhds_zero
    have h2 := h1.pow (2 * d)
    have h2' : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / (2 * (d : ℝ) + 1))) ^ (2 * d)) atTop (nhds 0) := by
      have hz : (0 : ℝ) ^ (2 * d) = 0 := zero_pow (by omega)
      rwa [hz] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2'
      (eventually_atTop.mpr ⟨1, fun x hx => div_nonneg (pow_nonneg (Real.log_nonneg hx) _) (by linarith)⟩)
      (eventually_atTop.mpr ⟨1, fun x hx => by
        rw [div_pow, ← Real.rpow_natCast (x ^ _) (2 * d), ← Real.rpow_mul (by linarith)]
        refine div_le_div_of_nonneg_left (pow_nonneg (Real.log_nonneg hx) _)
          (Real.rpow_pos_of_pos (by linarith) _) ?_
        have hexp : 1 / (2 * (d : ℝ) + 1) * (2 * d : ℕ) ≤ 1 := by
          push_cast; rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
        calc x ^ (1 / (2 * (d : ℝ) + 1) * (2 * d : ℕ)) ≤ x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx hexp
          _ = x := Real.rpow_one x⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun j : ℕ =>
      overlap_c * 2 * (d.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (2 * d) *
        ((Real.log ((Vol (2 * j + 1) : ℝ) + 2)) ^ (2 * d) / ((Vol (2 * j + 1) : ℝ) + 2)))
      atTop (nhds 0) by simpa using (hpow_lim.comp hV).const_mul _)
    (Eventually.of_forall fun j => by positivity)
    (eventually_atTop.mpr ⟨Nat.ceil (Real.exp (2 / β)), fun j hj => by
      have hVpos : (0 : ℝ) < Vol (2 * j + 1) := by exact_mod_cast vol_pos _
      have hVge2 : (2 : ℝ) ≤ Vol (2 * j + 1) := by
        have : 2 ≤ (2 * j + 1 + 3) ^ 3 :=
          calc 2 ≤ 4 ^ 3 := by norm_num
            _ ≤ (2 * j + 1 + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        unfold Vol; exact_mod_cast this
      have hlog_ge : 2 / β ≤ Real.log ((Vol (2 * j + 1) : ℝ) + 2) := by
        have h1 : Real.exp (2 / β) ≤ (Vol (2 * j + 1) : ℝ) + 2 := by
          have ha : Real.exp (2 / β) ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
          have hb : (j : ℝ) ≤ (Vol (2 * j + 1) : ℝ) := by
            unfold Vol; push_cast; nlinarith [sq_nonneg (j : ℝ)]
          linarith
        calc 2 / β = Real.log (Real.exp (2 / β)) := (Real.log_exp _).symm
          _ ≤ Real.log ((Vol (2 * j + 1) : ℝ) + 2) := Real.log_le_log (Real.exp_pos _) h1
      have hmin_eq : min (β / 2) (1 / Real.log ((Vol (2 * j + 1) : ℝ) + 2)) =
          1 / Real.log ((Vol (2 * j + 1) : ℝ) + 2) := by
        refine min_eq_right ?_
        rw [div_le_div_iff₀ (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hβ]) (by norm_num)]
        have := (div_le_iff₀ hβ).mp hlog_ge; linarith
      rw [hmin_eq, show (2 : ℝ) / (1 / Real.log ((Vol (2 * j + 1) : ℝ) + 2)) =
        2 * Real.log ((Vol (2 * j + 1) : ℝ) + 2) by field_simp, mul_pow, mul_pow, mul_pow,
        ← pow_mul, ← pow_mul, mul_comm d 2]
      have hfrac : (1 : ℝ) / (Vol (2 * j + 1) : ℝ) ≤ 2 / ((Vol (2 * j + 1) : ℝ) + 2) := by
        rw [div_le_div_iff₀ hVpos (by linarith)]; linarith
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d) := one_le_pow₀ (by norm_num)
      have hlog_nn : 0 ≤ Real.log ((Vol (2 * j + 1) : ℝ) + 2) := by
        linarith [div_pos (by norm_num : (0 : ℝ) < 2) hβ]
      have hnn : 0 ≤ overlap_c * (d.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * d) *
          Real.log ((Vol (2 * j + 1) : ℝ) + 2) ^ (2 * d) := by positivity
      have hstep : overlap_c / (Vol (2 * j + 1) : ℝ) *
          ((d.factorial : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * d) * Real.log ((Vol (2 * j + 1) : ℝ) + 2) ^ (2 * d))) ≤
          overlap_c * 2 * (d.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * d) *
            (Real.log ((Vol (2 * j + 1) : ℝ) + 2) ^ (2 * d) / ((Vol (2 * j + 1) : ℝ) + 2)) := by
        have := mul_le_mul_of_nonneg_right hfrac hnn
        ring_nf at this ⊢; linarith
      have hge : 0 ≤ overlap_c * 2 * (d.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * d) *
          (Real.log ((Vol (2 * j + 1) : ℝ) + 2) ^ (2 * d) / ((Vol (2 * j + 1) : ℝ) + 2)) := by positivity
      have h2mul : overlap_c * 2 * (d.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * d) *
          (Real.log ((Vol (2 * j + 1) : ℝ) + 2) ^ (2 * d) / ((Vol (2 * j + 1) : ℝ) + 2)) ≤
          overlap_c * 2 * (d.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (2 * d) *
            (Real.log ((Vol (2 * j + 1) : ℝ) + 2) ^ (2 * d) / ((Vol (2 * j + 1) : ℝ) + 2)) := by
        have he : overlap_c * 2 * (d.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (2 * d) *
            (Real.log ((Vol (2 * j + 1) : ℝ) + 2) ^ (2 * d) / ((Vol (2 * j + 1) : ℝ) + 2)) =
            (2 : ℝ) ^ (2 * d) * (overlap_c * 2 * (d.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * d) *
            (Real.log ((Vol (2 * j + 1) : ℝ) + 2) ^ (2 * d) / ((Vol (2 * j + 1) : ℝ) + 2))) := by ring
        rw [he]; exact le_mul_of_one_le_left hge h2pow
      exact hstep.trans h2mul⟩)

lemma z10_supp_int {l r : ℕ} {t : ℝ} (z : Tor l) (σ : Perm (Tor l))
    (hpos : 0 < edgeWt l (intEdges l r z) t σ) (x : Tor l) (hx : x ∉ boxSet l r z) : σ x = x := by
  by_contra hne
  have h0 : edgeWt l (intEdges l r z) t σ = 0 := by
    unfold edgeWt
    refine (tsum_congr fun n => ?_).trans tsum_zero
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => ite_eq_right fun he => ?_)
    have hfix : ∀ (m : ℕ) (f : Fin m → intEdges l r z), net (fun i => (f i).1) x = x := by
      intro m; induction m with
      | zero => intro _; simp [net]
      | succ m ihm =>
        intro f; have hf : (fun i => (f i).1) = Fin.snoc (Fin.init (fun i => (f i).1)) (f (Fin.last m)).1 :=
          (Fin.snoc_init_self _).symm
        rw [hf, net_snoc, Equiv.trans_apply,
          show Fin.init (fun i => (f i).1) = fun i => (f i.castSucc).1 from rfl,
          ihm (fun i => f i.castSucc)]
        have hmem := (mem_filter.mp (f (Fin.last m)).2).2
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hmem.1)) (fun h => hx (h ▸ hmem.2))
    exact hne (he ▸ hfix n e)
  linarith

lemma z10_supp_ext {l r : ℕ} {t : ℝ} (z : Tor l) (σ : Perm (Tor l))
    (hpos : 0 < edgeWt l (extEdges l r z) t σ) (x : Tor l) (hx : x ∈ boxSet l r z) : σ x = x := by
  by_contra hne
  have h0 : edgeWt l (extEdges l r z) t σ = 0 := by
    unfold edgeWt
    refine (tsum_congr fun n => ?_).trans tsum_zero
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => ite_eq_right fun he => ?_)
    have hfix : ∀ (m : ℕ) (f : Fin m → extEdges l r z), net (fun i => (f i).1) x = x := by
      intro m; induction m with
      | zero => intro _; simp [net]
      | succ m ihm =>
        intro f; have hf : (fun i => (f i).1) = Fin.snoc (Fin.init (fun i => (f i).1)) (f (Fin.last m)).1 :=
          (Fin.snoc_init_self _).symm
        rw [hf, net_snoc, Equiv.trans_apply,
          show Fin.init (fun i => (f i).1) = fun i => (f i.castSucc).1 from rfl,
          ihm (fun i => f i.castSucc)]
        have hmem := (mem_filter.mp (f (Fin.last m)).2).2
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hmem.1 (h ▸ hx)) (fun h => hmem.2 (h ▸ hx))
    exact hne (he ▸ hfix n e)
  linarith

lemma z10_comm_ie {l r : ℕ} (z : Tor l) {a b : Edge l}
    (ha : a ∈ intEdges l r z) (hb : b ∈ extEdges l r z) :
    Commute (edgeSwap a) (edgeSwap b) := by
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  apply Equiv.ext; intro x; simp only [Perm.mul_apply, edgeSwap]
  by_cases h1 : x = b.1
  · subst h1
    have n1 : b.1 ≠ a.1 := fun h => hb'.1 (h ▸ ha'.1)
    have n2 : b.1 ≠ tip a := fun h => hb'.1 (h ▸ ha'.2)
    have n3 : tip b ≠ a.1 := fun h => hb'.2 (h ▸ ha'.1)
    have n4 : tip b ≠ tip a := fun h => hb'.2 (h ▸ ha'.2)
    simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne n1 n2, Equiv.swap_apply_of_ne_of_ne n3 n4]
  · by_cases h2 : x = tip b
    · subst h2
      have n1 : tip b ≠ a.1 := fun h => hb'.2 (h ▸ ha'.1)
      have n2 : tip b ≠ tip a := fun h => hb'.2 (h ▸ ha'.2)
      have n3 : b.1 ≠ a.1 := fun h => hb'.1 (h ▸ ha'.1)
      have n4 : b.1 ≠ tip a := fun h => hb'.1 (h ▸ ha'.2)
      simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne n1 n2, Equiv.swap_apply_of_ne_of_ne n3 n4]
    · simp only [Equiv.swap_apply_of_ne_of_ne h1 h2]
      by_cases h3 : x = a.1
      · subst h3
        have n1 : tip a ≠ b.1 := fun h => hb'.1 (h ▸ ha'.2)
        have n2 : tip a ≠ tip b := fun h => hb'.2 (h ▸ ha'.2)
        simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne n1 n2]
      · by_cases h4 : x = tip a
        · subst h4
          have n1 : a.1 ≠ b.1 := fun h => hb'.1 (h ▸ ha'.1)
          have n2 : a.1 ≠ tip b := fun h => hb'.2 (h ▸ ha'.1)
          simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne n1 n2]
        · simp [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma z10_disj_ie {l r : ℕ} (z : Tor l) : Disjoint (intEdges l r z) (extEdges l r z) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1

def z10_restrictBox {l r : ℕ} (z : Tor l) (σ : Perm (Tor l)) : Perm (Tor l) :=
  if h : ∀ x, x ∈ boxSet l r z ↔ σ x ∈ boxSet l r z then
    { toFun := fun x => if x ∈ boxSet l r z then σ x else x
      invFun := fun x => if x ∈ boxSet l r z then σ.symm x else x
      left_inv := fun x => by
        by_cases hx : x ∈ boxSet l r z
        · simp [hx, (h x).mp hx]
        · simp [hx]
      right_inv := fun x => by
        by_cases hx : x ∈ boxSet l r z
        · have hsym : σ.symm x ∈ boxSet l r z := (h (σ.symm x)).mpr (by simpa using hx)
          simp [hx, hsym]
        · simp [hx] }
  else 1

lemma z10_restrictBox_supp {l r : ℕ} (z : Tor l) (σ : Perm (Tor l)) (x : Tor l)
    (hx : x ∉ boxSet l r z) : z10_restrictBox (r := r) z σ x = x := by
  dsimp only [z10_restrictBox]; split_ifs
  · simp [hx]
  · rfl

lemma z10_restrictBox_eq {l r : ℕ} (z : Tor l) (σ₁ σ₂ : Perm (Tor l))
    (hs1 : ∀ x, x ∉ boxSet l r z → σ₁ x = x) (hs2 : ∀ x, x ∈ boxSet l r z → σ₂ x = x) :
    z10_restrictBox (r := r) z (σ₁.trans σ₂) = σ₁ := by
  have hpres : ∀ x, x ∈ boxSet l r z ↔ (σ₁.trans σ₂) x ∈ boxSet l r z := fun x => by
    simp only [Equiv.trans_apply]; constructor
    · intro hx
      have h1 : σ₁ x ∈ boxSet l r z := by
        by_contra hn; have he : σ₁ x = x := σ₁.injective (hs1 (σ₁ x) hn); exact hn (he.symm ▸ hx)
      rwa [hs2 (σ₁ x) h1]
    · intro hx
      by_contra hn; rw [hs1 x hn] at hx
      exact hn ((σ₂.injective (hs2 (σ₂ x) hx)) ▸ hx)
  apply Equiv.ext; intro x; dsimp only [z10_restrictBox]; rw [dite_eq_left hpres]; dsimp only [Equiv.coe_fn_mk]
  by_cases hx : x ∈ boxSet l r z
  · have h1 : σ₁ x ∈ boxSet l r z := by
      by_contra hn; have he : σ₁ x = x := σ₁.injective (hs1 (σ₁ x) hn); exact hn (he.symm ▸ hx)
    simp [hx, Equiv.trans_apply, hs2 (σ₁ x) h1]
  · simp [hx, hs1 x hx]

lemma z10_restrictBox_two {l r : ℕ} (z₁ z₂ : Tor l) (σ₁ σ₂ σ₃ : Perm (Tor l))
    (hd : Disjoint (boxSet l r z₁) (boxSet l r z₂))
    (hs1 : ∀ x, x ∉ boxSet l r z₁ → σ₁ x = x) (hs2 : ∀ x, x ∉ boxSet l r z₂ → σ₂ x = x)
    (hs31 : ∀ x ∈ boxSet l r z₁, σ₃ x = x) (hs32 : ∀ x ∈ boxSet l r z₂, σ₃ x = x) :
    z10_restrictBox (r := r) z₁ (σ₁.trans (σ₂.trans σ₃)) = σ₁ ∧
    z10_restrictBox (r := r) z₂ (σ₁.trans (σ₂.trans σ₃)) = σ₂ := by
  have h1 : ∀ x, x ∉ boxSet l r z₁ → (σ₂.trans σ₃) x ∉ boxSet l r z₁ := by
    intro x hx; simp only [Equiv.trans_apply]; by_cases hx2 : x ∈ boxSet l r z₂
    · have h2 : σ₂ x ∈ boxSet l r z₂ := by
        by_contra hn; have he : σ₂ x = x := σ₂.injective (hs2 (σ₂ x) hn); exact hn (he.symm ▸ hx2)
      rw [hs32 (σ₂ x) h2]; exact Finset.disjoint_right.mp hd h2
    · rw [hs2 x hx2]; intro hm; exact hx ((σ₃.injective (hs31 (σ₃ x) hm)) ▸ hm)
  have ha : z10_restrictBox (r := r) z₁ (σ₁.trans (σ₂.trans σ₃)) = σ₁ := by
    have hpres : ∀ x, x ∈ boxSet l r z₁ ↔ (σ₁.trans (σ₂.trans σ₃)) x ∈ boxSet l r z₁ := fun x => by
      simp only [Equiv.trans_apply]; constructor
      · intro hx
        have h1x : σ₁ x ∈ boxSet l r z₁ := by
          by_contra hn; have he : σ₁ x = x := σ₁.injective (hs1 (σ₁ x) hn); exact hn (he.symm ▸ hx)
        rw [hs2 (σ₁ x) (Finset.disjoint_left.mp hd h1x), hs31 (σ₁ x) h1x]; exact h1x
      · intro hx; by_contra hn; rw [hs1 x hn] at hx; exact h1 x hn hx
    apply Equiv.ext; intro x; dsimp only [z10_restrictBox]; rw [dite_eq_left hpres]; dsimp only [Equiv.coe_fn_mk]
    by_cases hx : x ∈ boxSet l r z₁
    · have h1x : σ₁ x ∈ boxSet l r z₁ := by
        by_contra hn; have he : σ₁ x = x := σ₁.injective (hs1 (σ₁ x) hn); exact hn (he.symm ▸ hx)
      simp [hx, Equiv.trans_apply, hs2 (σ₁ x) (Finset.disjoint_left.mp hd h1x), hs31 (σ₁ x) h1x]
    · simp [hx, hs1 x hx]
  have hb : z10_restrictBox (r := r) z₂ (σ₁.trans (σ₂.trans σ₃)) = σ₂ := by
    have hpres : ∀ x, x ∈ boxSet l r z₂ ↔ (σ₁.trans (σ₂.trans σ₃)) x ∈ boxSet l r z₂ := fun x => by
      simp only [Equiv.trans_apply]; constructor
      · intro hx
        rw [hs1 x (Finset.disjoint_right.mp hd hx)]
        have h2x : σ₂ x ∈ boxSet l r z₂ := by
          by_contra hn; have he : σ₂ x = x := σ₂.injective (hs2 (σ₂ x) hn); exact hn (he.symm ▸ hx)
        rwa [hs32 (σ₂ x) h2x]
      · intro hx; by_contra hn
        by_cases hx1 : x ∈ boxSet l r z₁
        · have h1x : σ₁ x ∈ boxSet l r z₁ := by
            by_contra h'; have he : σ₁ x = x := σ₁.injective (hs1 (σ₁ x) h'); exact h' (he.symm ▸ hx1)
          rw [hs2 (σ₁ x) (Finset.disjoint_left.mp hd h1x), hs31 (σ₁ x) h1x] at hx
          exact Finset.disjoint_left.mp hd h1x hx
        · rw [hs1 x hx1, hs2 x hn] at hx; exact hn ((σ₃.injective (hs32 (σ₃ x) hx)) ▸ hx)
    apply Equiv.ext; intro x; dsimp only [z10_restrictBox]; rw [dite_eq_left hpres]; dsimp only [Equiv.coe_fn_mk]
    by_cases hx : x ∈ boxSet l r z₂
    · have h2x : σ₂ x ∈ boxSet l r z₂ := by
        by_contra hn; have he : σ₂ x = x := σ₂.injective (hs2 (σ₂ x) hn); exact hn (he.symm ▸ hx)
      simp [hx, Equiv.trans_apply, hs1 x (Finset.disjoint_right.mp hd hx), hs32 (σ₂ x) h2x]
    · simp [hx, hs2 x hx]
  exact ⟨ha, hb⟩

def z10_Eω (l : ℕ) (β t : ℝ) (G : Perm (Tor l) → (∀ n : ℕ, (Fin n → Edge l) → ℝ)) : ℝ :=
  (tot l β (wt 0))⁻¹ * ∑ π₀ : Perm (Tor l), edgeWt l univ (β - t) π₀ *
    ∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
      ∑ e : Fin n → Edge l, G π₀ n e * (2 : ℝ) ^ numCyc ((net e).trans π₀)

lemma z10_Eω_sum {l : ℕ} {t : ℝ} (ht_pos : 0 < t)
    (G : Perm (Tor l) → (∀ n : ℕ, (Fin n → Edge l) → ℝ)) (B : ℝ)
    (hG : ∀ π₀ n e, |G π₀ n e| ≤ B) (π₀ : Perm (Tor l)) :
    Summable (fun n : ℕ => (t / 2) ^ n / (n.factorial : ℝ) *
      ∑ e : Fin n → Edge l, G π₀ n e * (2 : ℝ) ^ numCyc ((net e).trans π₀)) := by
  have hcyc_le : ∀ σ : Perm (Tor l), numCyc σ ≤ Vol l := fun σ =>
    (Finset.card_image_le (s := univ) (f := cycSet σ)).trans_eq (by rw [card_univ, card_tor])
  refine Summable.of_norm_bounded
    (g := fun n : ℕ => (max B 0 * (2 : ℝ) ^ Vol l) *
      ((t / 2 * (Fintype.card (Edge l) : ℝ)) ^ n / (n.factorial : ℝ)))
    ((Real.summable_pow_div_factorial (t / 2 * (Fintype.card (Edge l) : ℝ))).mul_left
      (max B 0 * (2 : ℝ) ^ Vol l)) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))]
  have hsum_bd : |∑ e : Fin n → Edge l, G π₀ n e * (2 : ℝ) ^ numCyc ((net e).trans π₀)| ≤
      (Fintype.card (Edge l) : ℝ) ^ n * (max B 0 * (2 : ℝ) ^ Vol l) := by
    calc |∑ e : Fin n → Edge l, G π₀ n e * (2 : ℝ) ^ numCyc ((net e).trans π₀)|
        ≤ ∑ e : Fin n → Edge l, |G π₀ n e * (2 : ℝ) ^ numCyc ((net e).trans π₀)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin n → Edge l, (max B 0 * (2 : ℝ) ^ Vol l) :=
          Finset.sum_le_sum fun e _ => by
            rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
            have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ numCyc ((net e).trans π₀) := pow_nonneg (by norm_num) _
            calc |G π₀ n e| * (2 : ℝ) ^ numCyc ((net e).trans π₀)
                ≤ max B 0 * (2 : ℝ) ^ numCyc ((net e).trans π₀) :=
                  mul_le_mul_of_nonneg_right ((hG π₀ n e).trans (le_max_left B 0)) h2nn
              _ ≤ max B 0 * (2 : ℝ) ^ Vol l :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hcyc_le ((net e).trans π₀)))
                    (le_max_right B 0)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  calc (t / 2) ^ n / (n.factorial : ℝ) *
        |∑ e : Fin n → Edge l, G π₀ n e * (2 : ℝ) ^ numCyc ((net e).trans π₀)|
      ≤ (t / 2) ^ n / (n.factorial : ℝ) * ((Fintype.card (Edge l) : ℝ) ^ n * (max B 0 * (2 : ℝ) ^ Vol l)) :=
        mul_le_mul_of_nonneg_left hsum_bd (div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))
    _ = _ := by rw [mul_pow]; ring

lemma z10_Eω_of_perm {l : ℕ} {β t : ℝ} (hww_eq_edgeWt : ∀ π, ww l β π = edgeWt l univ β π)
    (g : Perm (Tor l) → ℝ) :
    z10_Eω l β t (fun π₀ _ e => g ((net e).trans π₀)) = av l β 0 g := by
  dsimp only [z10_Eω]; rw [av_eq_sum_prob]
  have hinner : ∀ π₀, (∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
      ∑ e : Fin n → Edge l, g ((net e).trans π₀) * (2 : ℝ) ^ numCyc ((net e).trans π₀)) =
      ∑ τ₂ : Perm (Tor l), edgeWt l univ t τ₂ * (g (τ₂.trans π₀) * (2 : ℝ) ^ numCyc (τ₂.trans π₀)) := by
    intro π₀; simp_rw [edgeWt, ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun τ₂ _ => (edgeWt_summable l univ t τ₂).mul_right _]
    refine tsum_congr fun n => ?_
    let eU : (Fin n → (univ : Finset (Edge l))) ≃ (Fin n → Edge l) :=
      { toFun := fun f i => (f i).1, invFun := fun f i => ⟨f i, mem_univ _⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have heq_s : ∀ τ₂, (∑ e : Fin n → (univ : Finset (Edge l)),
        if net (fun i => (e i).1) = τ₂ then (1 : ℝ) else 0) =
        ∑ e : Fin n → Edge l, if net e = τ₂ then (1 : ℝ) else 0 :=
      fun τ₂ => eU.sum_comp (fun e : Fin n → Edge l => if net e = τ₂ then (1 : ℝ) else 0)
    trans (t / 2) ^ n / (n.factorial : ℝ) * ∑ τ₂ : Perm (Tor l),
        (∑ e : Fin n → Edge l, if net e = τ₂ then (1 : ℝ) else 0) *
          (g (τ₂.trans π₀) * (2 : ℝ) ^ numCyc (τ₂.trans π₀))
    · congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (net e) (fun _ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
      simp
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ₂ _ => ?_
      rw [heq_s τ₂]; ring
  simp_rw [hinner, Finset.mul_sum]
  have hww_c' : ∀ π, ww l β π = ∑ τ₂ : Perm (Tor l), ∑ π₀ : Perm (Tor l),
      if τ₂.trans π₀ = π then edgeWt l univ t τ₂ * edgeWt l univ (β - t) π₀ else 0 := fun π => by
    rw [hww_eq_edgeWt π]
    have hconv := edgeWt_conv (l := l) univ t (β - t) π
    rw [show t + (β - t) = β by ring] at hconv
    exact hconv
  have hZ_eq : (∑ π, prob l β π * g π) = (tot l β (wt 0))⁻¹ * ∑ π, ww l β π * (2 : ℝ) ^ numCyc π * g π := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => ?_
    unfold prob; rw [wt_zero_eq_pow]; ring
  rw [hZ_eq]
  have hswap : ∑ π : Perm (Tor l), ww l β π * (2 : ℝ) ^ numCyc π * g π =
      ∑ π₀ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
        edgeWt l univ (β - t) π₀ * (edgeWt l univ t τ₂ * (g (τ₂.trans π₀) * (2 : ℝ) ^ numCyc (τ₂.trans π₀))) := by
    trans ∑ π : Perm (Tor l), ∑ τ₂ : Perm (Tor l), ∑ π₀ : Perm (Tor l),
        (if τ₂.trans π₀ = π then edgeWt l univ t τ₂ * edgeWt l univ (β - t) π₀ else 0) *
          (2 : ℝ) ^ numCyc π * g π
    · refine Finset.sum_congr rfl fun π _ => ?_
      rw [hww_c' π, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun τ₂ _ => by rw [Finset.sum_mul, Finset.sum_mul]
    · conv_lhs => arg 2; ext π; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π₀ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ₂ _ => ?_
      trans ∑ π : Perm (Tor l), if τ₂.trans π₀ = π then edgeWt l univ t τ₂ * edgeWt l univ (β - t) π₀ * (2 : ℝ) ^ numCyc π * g π else 0
      · exact Finset.sum_congr rfl fun π _ => by split_ifs <;> ring
      · rw [Finset.sum_eq_single (τ₂.trans π₀) (fun _ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
        simp; ring
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π₀ _ => ?_
  rw [Finset.mul_sum]

lemma z10_Eω_linear {l : ℕ} {β t : ℝ} (ht_pos : 0 < t)
    (G₁ G₂ : Perm (Tor l) → (∀ n, (Fin n → Edge l) → ℝ)) (B₁ B₂ : ℝ)
    (h1 : ∀ π₀ n e, |G₁ π₀ n e| ≤ B₁) (h2 : ∀ π₀ n e, |G₂ π₀ n e| ≤ B₂) :
    z10_Eω l β t (fun π₀ n e => G₁ π₀ n e + G₂ π₀ n e) = z10_Eω l β t G₁ + z10_Eω l β t G₂ ∧
    z10_Eω l β t (fun π₀ n e => G₁ π₀ n e - G₂ π₀ n e) = z10_Eω l β t G₁ - z10_Eω l β t G₂ := by
  constructor
  · dsimp only [z10_Eω]; rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun π₀ _ => ?_)
    rw [← mul_add, ← (z10_Eω_sum ht_pos G₁ B₁ h1 π₀).tsum_add (z10_Eω_sum ht_pos G₂ B₂ h2 π₀)]
    exact congrArg _ (tsum_congr fun n => by rw [← mul_add, ← Finset.sum_add_distrib]; exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring))
  · dsimp only [z10_Eω]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun π₀ _ => ?_)
    rw [← mul_sub, ← (z10_Eω_sum ht_pos G₁ B₁ h1 π₀).tsum_sub (z10_Eω_sum ht_pos G₂ B₂ h2 π₀)]
    exact congrArg _ (tsum_congr fun n => by rw [← mul_sub, ← Finset.sum_sub_distrib]; exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring))

lemma z10_Eω_abs_le {l : ℕ} {β t : ℝ} (hβ : 0 < β) (ht_pos : 0 < t) (hβt_nn : 0 ≤ β - t)
    (G₁ G₂ : Perm (Tor l) → (∀ n, (Fin n → Edge l) → ℝ)) (B₁ B₂ : ℝ)
    (h1 : ∀ π₀ n e, |G₁ π₀ n e| ≤ B₁) (h2 : ∀ π₀ n e, |G₂ π₀ n e| ≤ B₂)
    (hle : ∀ π₀ n e, |G₁ π₀ n e| ≤ G₂ π₀ n e) : |z10_Eω l β t G₁| ≤ z10_Eω l β t G₂ := by
  have hZpos : 0 < tot l β (wt 0) := tot_pos hβ.le
  dsimp only [z10_Eω]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hZpos.le)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π₀ _ => ?_))
    (inv_nonneg.mpr hZpos.le)
  have hpre_nn : 0 ≤ edgeWt l univ (β - t) π₀ := edgeWt_nonneg univ hβt_nn π₀
  rw [abs_mul, abs_of_nonneg hpre_nn]
  refine mul_le_mul_of_nonneg_left ?_ hpre_nn
  have hs1 := z10_Eω_sum ht_pos G₁ B₁ h1 π₀
  have hs2 := z10_Eω_sum ht_pos G₂ B₂ h2 π₀
  refine (norm_tsum_le_tsum_norm hs1.norm).trans (Summable.tsum_le_tsum (fun n => ?_) hs1.norm hs2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
    exact mul_le_mul_of_nonneg_right (hle π₀ n e) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)))
    (div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))

lemma z10_Eω_smul {l : ℕ} {β t : ℝ} (a : ℝ) (G : Perm (Tor l) → (∀ n, (Fin n → Edge l) → ℝ)) :
    z10_Eω l β t (fun π₀ n e => a * G π₀ n e) = a * z10_Eω l β t G := by
  dsimp only [z10_Eω]
  have hts : ∀ π₀ : Perm (Tor l),
      (∑' n, (t / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → Edge l, (a * G π₀ n e) * (2 : ℝ) ^ numCyc ((net e).trans π₀)) =
      a * ∑' n, (t / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → Edge l, G π₀ n e * (2 : ℝ) ^ numCyc ((net e).trans π₀) :=
    fun π₀ => by
      rw [← tsum_mul_left]; refine tsum_congr fun n => ?_
      trans (t / 2) ^ n / (n.factorial : ℝ) * (a * ∑ e : Fin n → Edge l, G π₀ n e * (2 : ℝ) ^ numCyc ((net e).trans π₀))
      · congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      · ring
  rw [← mul_assoc, mul_comm a, mul_assoc]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π₀ _ => ?_
  rw [hts π₀]; ring

def z10_Lω (l r k : ℕ) (t : ℝ) (z : Tor l) (n : ℕ) (e : Fin n → Edge l) : ℝ :=
  if ∀ i, e i ∉ bdryEdges l r z then
    ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
      ∑ f ∈ (injTuples k (boxSet l r z)).attach, (k.factorial : ℝ)⁻¹ *
        ∑ τ : Perm (Fin k),
          edgeWt l (intEdges l r z) t (z10_restrictBox (r := r) z (net e) *
            (embPerm (fun i => (f.1 i).1) (fun i j h => (mem_filter.mp f.2).2 (Subtype.ext h)) τ)⁻¹) /
          edgeWt l (intEdges l r z) t (z10_restrictBox (r := r) z (net e))
  else 0

lemma z10_nb_one {l r : ℕ} {β t : ℝ} (ht_pos : 0 < t)
    (z : Tor l) (H : Perm (Tor l) → Perm (Tor l) → ℝ) :
    z10_Eω l β t (fun π₀ _ e => if ∀ i, e i ∉ bdryEdges l r z then H π₀ (net e) else 0) =
    (tot l β (wt 0))⁻¹ * ∑ π₀, edgeWt l univ (β - t) π₀ * ∑ σ₁, ∑ σ₂,
      edgeWt l (intEdges l r z) t σ₁ * edgeWt l (extEdges l r z) t σ₂ *
        H π₀ (σ₁.trans σ₂) * (2 : ℝ) ^ numCyc ((σ₁.trans σ₂).trans π₀) := by
  dsimp only [z10_Eω]; congr 1; refine Finset.sum_congr rfl fun π₀ _ => congrArg _ ?_
  have hnb_sum : ∀ n, ∑ e : Fin n → Edge l, (if ∀ i, e i ∉ bdryEdges l r z then H π₀ (net e) else 0) *
      (2 : ℝ) ^ numCyc ((net e).trans π₀) =
      ∑ τ₂ : Perm (Tor l), (∑ e : Fin n → ↑(intEdges l r z ∪ extEdges l r z),
        if net (fun i => (e i).1) = τ₂ then (1 : ℝ) else 0) *
        (H π₀ τ₂ * (2 : ℝ) ^ numCyc (τ₂.trans π₀)) := fun n => by
    trans ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∀ i, e i ∉ bdryEdges l r z),
        H π₀ (net e) * (2 : ℝ) ^ numCyc ((net e).trans π₀)
    · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    · have hbij : (∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∀ i, e i ∉ bdryEdges l r z),
          H π₀ (net e) * (2 : ℝ) ^ numCyc ((net e).trans π₀)) =
          ∑ e' : Fin n → ↑(intEdges l r z ∪ extEdges l r z),
            H π₀ (net (fun i => (e' i).1)) * (2 : ℝ) ^ numCyc ((net (fun i => (e' i).1)).trans π₀) :=
        Finset.sum_bij (fun e he => fun i => (⟨e i, by
            have := (mem_filter.mp he).2 i; simp only [bdryEdges, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at this; exact this⟩ : ↑(intEdges l r z ∪ extEdges l r z)))
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
          (fun e' _ => ⟨fun i => (e' i).1, mem_filter.mpr ⟨mem_univ _, fun i => by
            have := (e' i).2; simp [bdryEdges, this]⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e' _ => by
        rw [Finset.sum_eq_single (net (fun i => (e' i).1)) (fun _ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
        simp
  simp_rw [hnb_sum]
  calc ∑' n, (t / 2) ^ n / (n.factorial : ℝ) * ∑ τ₂, _
      = ∑ τ₂, edgeWt l (intEdges l r z ∪ extEdges l r z) t τ₂ * (H π₀ τ₂ * (2 : ℝ) ^ numCyc (τ₂.trans π₀)) := by
        simp_rw [edgeWt, ← tsum_mul_right]
        rw [← Summable.tsum_finsetSum fun τ₂ _ => (edgeWt_summable l _ t τ₂).mul_right _]
        exact tsum_congr fun n => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ₂ _ => by ring
    _ = _ := by
        simp_rw [edgeWt_union_comm (z10_disj_ie z) (fun _ ha _ hb => z10_comm_ie z ha hb) t]
        trans ∑ τ₂ : Perm (Tor l), ∑ σ₁ : Perm (Tor l), ∑ σ₂ : Perm (Tor l),
            (if σ₁.trans σ₂ = τ₂ then edgeWt l (intEdges l r z) t σ₁ * edgeWt l (extEdges l r z) t σ₂ else 0) *
              (H π₀ τ₂ * (2 : ℝ) ^ numCyc (τ₂.trans π₀))
        · refine Finset.sum_congr rfl fun τ₂ _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun σ₁ _ => Finset.sum_mul _ _ _
        · conv_lhs => arg 2; ext τ₂; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext σ₂; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
          rw [Finset.sum_eq_single (σ₁.trans σ₂) (fun _ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
          simp; ring

private lemma z10_cov_one_inner {l r k : ℕ} {t : ℝ} (ht_pos : 0 < t)
    (z : Tor l) (hint_pos : ∀ σ : Perm (Tor l), (∀ x, x ∉ boxSet l r z → σ x = x) → 0 < edgeWt l (intEdges l r z) t σ)
    (g : Perm (Tor l) → ℝ) (π₀ : Perm (Tor l)) :
    (∑ σ₁ : Perm (Tor l), ∑ σ₂ : Perm (Tor l),
      edgeWt l (intEdges l r z) t σ₁ * edgeWt l (extEdges l r z) t σ₂ *
        (((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
          ∑ f ∈ (injTuples k (boxSet l r z)).attach, (k.factorial : ℝ)⁻¹ *
            ∑ τ' : Perm (Fin k),
              edgeWt l (intEdges l r z) t (z10_restrictBox (r := r) z (σ₁.trans σ₂) * (embPerm (fun i => (f.1 i).1) (z10_fInj f) τ')⁻¹) /
              edgeWt l (intEdges l r z) t (z10_restrictBox (r := r) z (σ₁.trans σ₂)) * g ((σ₁.trans σ₂).trans π₀)) *
        (2 : ℝ) ^ numCyc ((σ₁.trans σ₂).trans π₀)) =
    ∑ σ₁ : Perm (Tor l), ∑ σ₂ : Perm (Tor l),
      edgeWt l (intEdges l r z) t σ₁ * edgeWt l (extEdges l r z) t σ₂ *
        swapAvg l r k z g ((σ₁.trans σ₂).trans π₀) *
        (2 : ℝ) ^ numCyc ((σ₁.trans σ₂).trans π₀) := by
  have hreind : ∀ (f : {g // g ∈ injTuples k (boxSet l r z)}) (τ : Perm (Fin k)) (σ₂ : Perm (Tor l)),
      ∑ σ₁ : Perm (Tor l), edgeWt l (intEdges l r z) t (σ₁ * (embPerm (fun i => (f.1 i).1) (z10_fInj f) τ)⁻¹) *
        g ((σ₁.trans σ₂).trans π₀) * (2 : ℝ) ^ numCyc ((σ₁.trans σ₂).trans π₀) =
      ∑ σ₁' : Perm (Tor l), edgeWt l (intEdges l r z) t σ₁' *
        g (((σ₁'.trans σ₂).trans π₀) * embPerm (fun i => (f.1 i).1) (z10_fInj f) τ) *
        (2 : ℝ) ^ numCyc (((σ₁'.trans σ₂).trans π₀) * embPerm (fun i => (f.1 i).1) (z10_fInj f) τ) := by
    intro f τ σ₂
    set ρ := embPerm (fun i => (f.1 i).1) (z10_fInj f) τ
    let bij : Perm (Tor l) ≃ Perm (Tor l) :=
      { toFun := fun σ₁' => σ₁' * ρ, invFun := fun σ₁ => σ₁ * ρ⁻¹
        left_inv := fun σ₁' => by group, right_inv := fun σ₁ => by group }
    rw [← bij.sum_comp]
    refine Finset.sum_congr rfl fun σ₁' _ => ?_
    change edgeWt l (intEdges l r z) t ((σ₁' * ρ) * ρ⁻¹) *
      g (((σ₁' * ρ).trans σ₂).trans π₀) * (2 : ℝ) ^ numCyc (((σ₁' * ρ).trans σ₂).trans π₀) = _
    have hrfl : ((σ₁' * ρ).trans σ₂).trans π₀ = ((σ₁'.trans σ₂).trans π₀) * ρ := by
      apply Equiv.ext; intro x; rfl
    rw [hrfl, mul_inv_cancel_right]
  trans ∑ f ∈ (injTuples k (boxSet l r z)).attach, ∑ τ : Perm (Fin k), ∑ σ₂ : Perm (Tor l), ∑ σ₁ : Perm (Tor l),
      ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * edgeWt l (extEdges l r z) t σ₂ *
      (edgeWt l (intEdges l r z) t (σ₁ * (embPerm (fun i => (f.1 i).1) (z10_fInj f) τ)⁻¹) *
        g ((σ₁.trans σ₂).trans π₀) * (2 : ℝ) ^ numCyc ((σ₁.trans σ₂).trans π₀))
  · trans ∑ σ₁, ∑ σ₂, ∑ f ∈ (injTuples k (boxSet l r z)).attach, ∑ τ : Perm (Fin k),
        ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * edgeWt l (extEdges l r z) t σ₂ *
        (edgeWt l (intEdges l r z) t (σ₁ * (embPerm (fun i => (f.1 i).1) (z10_fInj f) τ)⁻¹) *
          g ((σ₁.trans σ₂).trans π₀) * (2 : ℝ) ^ numCyc ((σ₁.trans σ₂).trans π₀))
    · refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
      by_cases hs : ∀ x, x ∉ boxSet l r z → σ₁ x = x
      · have h1 : edgeWt l (intEdges l r z) t σ₁ ≠ 0 := (hint_pos σ₁ hs).ne'
        by_cases h2 : edgeWt l (extEdges l r z) t σ₂ = 0
        · simp [h2]
        · rw [z10_restrictBox_eq z σ₁ σ₂ hs
            (z10_supp_ext z σ₂ (lt_of_le_of_ne (edgeWt_nonneg (extEdges l r z) ht_pos.le σ₂) (Ne.symm h2)))]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp
      · push Not at hs; obtain ⟨x, hx, hne⟩ := hs
        have h1 : edgeWt l (intEdges l r z) t σ₁ = 0 := by
          by_contra hn
          exact hne (z10_supp_int z σ₁ (lt_of_le_of_ne (edgeWt_nonneg (intEdges l r z) ht_pos.le σ₁) (Ne.symm hn)) x hx)
        rw [h1, zero_mul, zero_mul, zero_mul]
        symm
        refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun τ _ => ?_
        have hρx : (embPerm (fun i => (f.1 i).1) (z10_fInj f) τ)⁻¹ x = x := by
          have hfx : embPerm (fun i => (f.1 i).1) (z10_fInj f) τ x = x :=
            embPerm_apply_notMem (z10_fInj f) τ (fun i he => hx (he ▸ (f.1 i).2))
          exact (embPerm (fun i => (f.1 i).1) (z10_fInj f) τ).symm_apply_eq.mpr hfx.symm
        have h1' : edgeWt l (intEdges l r z) t (σ₁ * (embPerm (fun i => (f.1 i).1) (z10_fInj f) τ)⁻¹) = 0 := by
          by_contra hn
          have hfx := z10_supp_int z _ (lt_of_le_of_ne (edgeWt_nonneg (intEdges l r z) ht_pos.le _) (Ne.symm hn)) x hx
          simp only [Perm.mul_apply, hρx] at hfx
          exact hne hfx
        simp [h1']
    · conv_lhs => arg 2; ext σ₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      conv_lhs => arg 2; ext σ₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_comm
  · trans ∑ f ∈ (injTuples k (boxSet l r z)).attach, ∑ τ : Perm (Fin k), ∑ σ₂, ∑ σ₁',
        ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * edgeWt l (extEdges l r z) t σ₂ * edgeWt l (intEdges l r z) t σ₁' *
        ((2 : ℝ) ^ numCyc (((σ₁'.trans σ₂).trans π₀) * embPerm (fun i => (f.1 i).1) (z10_fInj f) τ) *
         g (((σ₁'.trans σ₂).trans π₀) * embPerm (fun i => (f.1 i).1) (z10_fInj f) τ))
    · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun τ _ =>
        Finset.sum_congr rfl fun σ₂ _ => ?_
      calc ∑ σ₁, ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * edgeWt l (extEdges l r z) t σ₂ *
            (edgeWt l (intEdges l r z) t (σ₁ * (embPerm (fun i => (f.1 i).1) (z10_fInj f) τ)⁻¹) *
              g ((σ₁.trans σ₂).trans π₀) * (2 : ℝ) ^ numCyc ((σ₁.trans σ₂).trans π₀))
          = ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * edgeWt l (extEdges l r z) t σ₂ *
            ∑ σ₁, edgeWt l (intEdges l r z) t (σ₁ * (embPerm (fun i => (f.1 i).1) (z10_fInj f) τ)⁻¹) *
              g ((σ₁.trans σ₂).trans π₀) * (2 : ℝ) ^ numCyc ((σ₁.trans σ₂).trans π₀) := (Finset.mul_sum _ _ _).symm
        _ = _ := by
            rw [hreind f τ σ₂, Finset.mul_sum]
            exact Finset.sum_congr rfl fun σ₁' _ => by ring
    · conv_lhs => arg 2; ext f; arg 2; ext τ; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ₁' _ => ?_
      conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ₂ _ => ?_
      unfold swapAvg; simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun τ _ => ?_
      have h2 : (2 : ℝ) ^ numCyc (((σ₁'.trans σ₂).trans π₀) * embPerm (fun i => (f.1 i).1) (z10_fInj f) τ) =
          (2 : ℝ) ^ numCyc ((σ₁'.trans σ₂).trans π₀) *
          (2 : ℝ) ^ ((numCyc (((σ₁'.trans σ₂).trans π₀) * embPerm (fun i => (f.1 i).1) (z10_fInj f) τ) : ℤ) -
            (numCyc ((σ₁'.trans σ₂).trans π₀) : ℤ)) := by
        rw [← zpow_natCast (2 : ℝ) (numCyc _), ← zpow_natCast (2 : ℝ) (numCyc ((σ₁'.trans σ₂).trans π₀)),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      rw [h2]; ring

lemma z10_cov_one {l r k : ℕ} {β t : ℝ} (ht_pos : 0 < t)
    (z : Tor l) (hint_pos : ∀ σ : Perm (Tor l), (∀ x, x ∉ boxSet l r z → σ x = x) → 0 < edgeWt l (intEdges l r z) t σ)
    (g : Perm (Tor l) → ℝ) :
    z10_Eω l β t (fun π₀ n e => z10_Lω l r k t z n e * g ((net e).trans π₀)) =
    z10_Eω l β t (fun π₀ _ e => (if ∀ i, e i ∉ bdryEdges l r z then 1 else 0) * swapAvg l r k z g ((net e).trans π₀)) := by
  let H1 : Perm (Tor l) → Perm (Tor l) → ℝ := fun π₀ τ =>
    ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
      ∑ f ∈ (injTuples k (boxSet l r z)).attach, (k.factorial : ℝ)⁻¹ *
        ∑ τ' : Perm (Fin k),
          edgeWt l (intEdges l r z) t (z10_restrictBox (r := r) z τ * (embPerm (fun i => (f.1 i).1) (z10_fInj f) τ')⁻¹) /
          edgeWt l (intEdges l r z) t (z10_restrictBox (r := r) z τ) * g (τ.trans π₀)
  let H2 : Perm (Tor l) → Perm (Tor l) → ℝ := fun π₀ τ => swapAvg l r k z g (τ.trans π₀)
  have hlhs : z10_Eω l β t (fun π₀ n e => z10_Lω l r k t z n e * g ((net e).trans π₀)) =
      z10_Eω l β t (fun π₀ _ e => if ∀ i, e i ∉ bdryEdges l r z then H1 π₀ (net e) else 0) := by
    congr 1; funext π₀ n e; dsimp only [z10_Lω, H1]
    by_cases h : ∀ i, e i ∉ bdryEdges l r z
    · rw [ite_eq_left h, ite_eq_left h, mul_assoc, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
      rw [mul_assoc, Finset.sum_mul]
    · simp [h]
  have hrhs : z10_Eω l β t (fun π₀ _ e => (if ∀ i, e i ∉ bdryEdges l r z then (1 : ℝ) else 0) *
        swapAvg l r k z g ((net e).trans π₀)) =
      z10_Eω l β t (fun π₀ _ e => if ∀ i, e i ∉ bdryEdges l r z then H2 π₀ (net e) else 0) := by
    congr 1; funext π₀ n e; dsimp only [H2]; split_ifs <;> simp
  rw [hlhs, hrhs, z10_nb_one (r := r) (β := β) ht_pos z H1, z10_nb_one (r := r) (β := β) ht_pos z H2]
  exact congrArg _ (Finset.sum_congr rfl fun π₀ _ => congrArg _ (z10_cov_one_inner ht_pos z hint_pos g π₀))


end LocalSwapZ10

end FerroODCM
end
