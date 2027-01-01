import Mathlib
import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.Common

/-
Exact Ewens(k, 2) normalization, two-cycle coincidence probability,
arc-length moment approximation, and first-return permutation identities
for Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function
open scoped Classical BigOperators

section Ewens

lemma perm_zpow_succ_apply {X : Type*} (σ : Perm X) (k : ℤ) (x : X) :
    (σ ^ (k + 1)) x = σ ((σ ^ k) x) := by
  rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]

lemma perm_zpow_pred_apply {X : Type*} (σ : Perm X) (k : ℤ) (x : X) :
    (σ ^ (k - 1)) x = σ⁻¹ ((σ ^ k) x) := by
  rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]

lemma sameCycle_exists_nat {X : Type*} [Fintype X] (σ : Perm X) (x y : X)
    (h : σ.SameCycle x y) : ∃ m : ℕ, (σ ^ m) x = y := by
  have ho := (isOfFinOrder_of_finite σ).orderOf_pos
  obtain ⟨k, hk⟩ := h
  let m : ℕ := (k % (orderOf σ : ℤ)).toNat
  have hm : (m : ℤ) = k % (orderOf σ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast ho.ne'))
  refine ⟨m, ?_⟩
  rw [← hk, ← zpow_natCast, hm]
  have hd := Int.emod_add_mul_ediv k (orderOf σ : ℤ)
  have he : σ ^ (k % (orderOf σ : ℤ)) = σ ^ k := by
    calc σ ^ (k % (orderOf σ : ℤ))
        = σ ^ (k % (orderOf σ : ℤ)) * (σ ^ orderOf σ) ^ (k / (orderOf σ : ℤ)) := by
            rw [pow_orderOf_eq_one, g_one_zpow, mul_one]
      _ = σ ^ (k % (orderOf σ : ℤ) + (orderOf σ : ℤ) * (k / (orderOf σ : ℤ))) := by
            rw [← zpow_natCast, ← g_zpow_mul, ← g_zpow_add]
      _ = σ ^ k := by rw [hd]
  rw [he]

lemma sameCycle_one_step {X : Type*} (σ : Perm X) (x : X) :
    σ.SameCycle x (σ x) := ⟨1, by simp⟩

lemma permCongr_zpow {X Y : Type*} (e : X ≃ Y) (σ : Perm X) (k : ℤ) :
    (e.permCongr σ) ^ k = e.permCongr (σ ^ k) :=
  (map_zpow e.permCongrHom σ k).symm

lemma sumCongr_zpow {A B : Type*} (σ₁ : Perm A) (σ₂ : Perm B) (m : ℤ) :
    (Equiv.Perm.sumCongr σ₁ σ₂) ^ m = Equiv.Perm.sumCongr (σ₁ ^ m) (σ₂ ^ m) := by
  induction m using Int.induction_on with
  | zero => ext x; cases x <;> rfl
  | succ m ih =>
    ext x
    rw [perm_zpow_succ_apply, ih]
    cases x <;> simp [perm_zpow_succ_apply]
  | pred m ih =>
    ext x
    rw [perm_zpow_pred_apply, ih]
    cases x with
    | inl a =>
      have : (Equiv.Perm.sumCongr σ₁ σ₂)⁻¹ (Sum.inl ((σ₁ ^ (-(m : ℤ))) a)) =
          Sum.inl (σ₁⁻¹ ((σ₁ ^ (-(m : ℤ))) a)) := by
        apply (Equiv.Perm.sumCongr σ₁ σ₂).injective; simp
      change (Equiv.Perm.sumCongr σ₁ σ₂)⁻¹ (Sum.inl ((σ₁ ^ (-(m : ℤ))) a)) =
        Sum.inl ((σ₁ ^ (-(m : ℤ) - 1)) a)
      rw [this, ← perm_zpow_pred_apply]
    | inr b =>
      have : (Equiv.Perm.sumCongr σ₁ σ₂)⁻¹ (Sum.inr ((σ₂ ^ (-(m : ℤ))) b)) =
          Sum.inr (σ₂⁻¹ ((σ₂ ^ (-(m : ℤ))) b)) := by
        apply (Equiv.Perm.sumCongr σ₁ σ₂).injective; simp
      change (Equiv.Perm.sumCongr σ₁ σ₂)⁻¹ (Sum.inr ((σ₂ ^ (-(m : ℤ))) b)) =
        Sum.inr ((σ₂ ^ (-(m : ℤ) - 1)) b)
      rw [this, ← perm_zpow_pred_apply]

lemma sameCycle_conj {X Y : Type*} (e : X ≃ Y) (σ : Perm X) (x y : X) :
    (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, e.injective (by rw [permCongr_zpow, Equiv.permCongr_apply, e.symm_apply_apply] at hk; exact hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [permCongr_zpow, Equiv.permCongr_apply, e.symm_apply_apply, hk]⟩

lemma numCyc_conj {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (σ : Perm X) :
    numCyc (e.permCongr σ) = numCyc σ := by
  unfold numCyc cycRep
  refine Finset.card_bij (fun C _ => C.map e.symm.toEmbedding) ?_ ?_ ?_
  · intro C hC
    obtain ⟨y, -, rfl⟩ := mem_image.mp hC
    refine mem_image.mpr ⟨e.symm y, mem_univ _, ?_⟩
    ext x
    simp only [mem_cycSet, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hx
      refine ⟨e x, ?_, by simp⟩
      simpa [e.apply_symm_apply] using (sameCycle_conj e σ (e.symm y) x).mpr hx
    · rintro ⟨z, hz, rfl⟩
      exact (sameCycle_conj e σ (e.symm y) (e.symm z)).mp (by simpa [e.apply_symm_apply] using hz)
  · intro C₁ _ C₂ _ h
    ext y
    simpa [mem_map] using Finset.ext_iff.mp h (e.symm y)
  · intro C hC
    obtain ⟨x, -, rfl⟩ := mem_image.mp hC
    refine ⟨cycSet (e.permCongr σ) (e x), mem_image_of_mem _ (mem_univ _), ?_⟩
    ext z
    simp only [mem_map, Equiv.coe_toEmbedding, mem_cycSet]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (sameCycle_conj e σ x (e.symm y)).mp (by simpa [e.apply_symm_apply] using hy)
    · intro hz
      exact ⟨e z, (sameCycle_conj e σ x z).mpr hz, by simp⟩

def liftPerm {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ)

lemma liftPerm_zero {n : ℕ} (σ : Perm (Fin n)) : liftPerm σ 0 = 0 := by
  simp [liftPerm, Equiv.Perm.decomposeFin_symm_apply_zero]

lemma liftPerm_succ {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    liftPerm σ i.succ = (σ i).succ := by
  simp [liftPerm, Equiv.Perm.decomposeFin_symm_apply_succ]

lemma decomposeFin_symm_eq {n : ℕ} (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    Equiv.Perm.decomposeFin.symm (p, σ) = Equiv.swap 0 p * liftPerm σ := by
  ext x
  cases x using Fin.cases with
  | zero => simp [Equiv.Perm.decomposeFin_symm_apply_zero, liftPerm_zero]
  | succ i =>
    simp [Equiv.Perm.decomposeFin_symm_apply_succ, liftPerm_succ, Equiv.swap_apply_def]

lemma liftPerm_zpow_zero {n : ℕ} (σ : Perm (Fin n)) (m : ℤ) :
    ((liftPerm σ) ^ m) 0 = 0 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [perm_zpow_succ_apply, ih, liftPerm_zero]
  | pred m ih =>
    rw [perm_zpow_pred_apply, ih]
    apply (liftPerm σ).injective; simp [liftPerm_zero]

lemma liftPerm_zpow_succ {n : ℕ} (σ : Perm (Fin n)) (m : ℤ) (i : Fin n) :
    ((liftPerm σ) ^ m) i.succ = ((σ ^ m) i).succ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [perm_zpow_succ_apply, ih, liftPerm_succ, perm_zpow_succ_apply]
  | pred m ih =>
    rw [perm_zpow_pred_apply, ih, perm_zpow_pred_apply]
    apply (liftPerm σ).injective; simp [liftPerm_succ]

lemma sameCycle_liftPerm_succ {n : ℕ} (σ : Perm (Fin n)) (i j : Fin n) :
    (liftPerm σ).SameCycle i.succ j.succ ↔ σ.SameCycle i j := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, Fin.succ_injective _ ((liftPerm_zpow_succ σ k i).symm.trans hk)⟩
  · rintro ⟨k, hk⟩; exact ⟨k, (liftPerm_zpow_succ σ k i).trans (congrArg Fin.succ hk)⟩

lemma not_sameCycle_liftPerm_zero_succ {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    ¬ (liftPerm σ).SameCycle 0 i.succ := by
  rintro ⟨k, hk⟩
  exact Fin.succ_ne_zero i (hk.symm.trans (liftPerm_zpow_zero σ k))

lemma numCyc_liftPerm {n : ℕ} (σ : Perm (Fin n)) :
    numCyc (liftPerm σ) = numCyc σ + 1 := by
  have h0 : cycSet (liftPerm σ) 0 = {0} := by
    ext x; simp only [mem_cycSet, mem_singleton]
    cases x using Fin.cases with
    | zero => exact ⟨fun _ => rfl, fun _ => SameCycle.rfl⟩
    | succ i => exact ⟨fun h => (not_sameCycle_liftPerm_zero_succ σ i h).elim,
        fun h => (Fin.succ_ne_zero i h).elim⟩
  have hsc : ∀ i : Fin n, cycSet (liftPerm σ) i.succ = (cycSet σ i).map (Fin.succEmb n) := by
    intro i; ext x; simp only [mem_cycSet, mem_map, Fin.coe_succEmb]
    cases x using Fin.cases with
    | zero =>
      exact ⟨fun h => (not_sameCycle_liftPerm_zero_succ σ i h.symm).elim,
        fun ⟨a, _, ha⟩ => (Fin.succ_ne_zero a ha).elim⟩
    | succ j =>
      simp [Fin.succ_inj, sameCycle_liftPerm_succ]
  have heq : cycRep (liftPerm σ) = insert {0} ((cycRep σ).image fun C => C.map (Fin.succEmb n)) := by
    ext C; simp only [cycRep, mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨x, rfl⟩
      cases x using Fin.cases with
      | zero => left; exact h0
      | succ i => right; exact ⟨cycSet σ i, ⟨i, rfl⟩, (hsc i).symm⟩
    · rintro (rfl | ⟨D, ⟨i, rfl⟩, rfl⟩)
      · exact ⟨0, h0⟩
      · exact ⟨i.succ, hsc i⟩
  unfold numCyc
  rw [heq, card_insert_of_notMem]
  · rw [card_image_of_injective]
    intro C₁ C₂ h; ext i
    simpa [mem_map] using Finset.ext_iff.mp h i.succ
  · intro hmem
    obtain ⟨D, -, hDeq⟩ := mem_image.mp hmem
    have : (0 : Fin (n + 1)) ∈ D.map (Fin.succEmb n) := by rw [hDeq]; simp
    obtain ⟨i, -, hi⟩ := mem_map.mp this
    exact Fin.succ_ne_zero i hi

lemma sameCycle_swap_mul_of_ne {n : ℕ} (σ : Perm (Fin n)) (p : Fin (n + 1)) (hp : p ≠ 0)
    (i j : Fin n) :
    (Equiv.swap 0 p * liftPerm σ).SameCycle i.succ j.succ ↔ σ.SameCycle i j := by
  set τ := Equiv.swap 0 p * liftPerm σ
  have h0τ : τ 0 = p := by simp [τ, liftPerm_zero]
  have hstep : ∀ x : Fin n,
      (σ x).succ = if τ x.succ = 0 then τ (τ x.succ) else τ x.succ := by
    intro x
    by_cases hx : (σ x).succ = p
    · have ht : τ x.succ = 0 := by simp [τ, liftPerm_succ, hx]
      rw [ite_eq_left ht, ht, h0τ, hx]
    · have ht : τ x.succ = (σ x).succ := by
        simp [τ, liftPerm_succ, Equiv.swap_apply_def, hx]
      rw [ite_eq_right (by rw [ht]; exact Fin.succ_ne_zero _), ht]
  constructor
  · intro hxy
    have hstr : ∀ (m : ℕ) (a b : Fin n), (τ ^ m) a.succ = b.succ → σ.SameCycle a b := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
        intro a b hm
        cases m with
        | zero => simp only [pow_zero, Perm.one_apply] at hm; rw [Fin.succ_injective _ hm]
        | succ m =>
          by_cases ha : τ a.succ = 0
          · cases m with
            | zero =>
              rw [pow_one, ha] at hm
              exact (Fin.succ_ne_zero b hm.symm).elim
            | succ m' =>
              have hs1 : (τ ^ 2) a.succ = (σ a).succ := by
                have hh := hstep a; rw [ite_eq_left ha] at hh
                simpa [pow_two, Perm.mul_apply, ha] using hh.symm
              have hm' : (τ ^ m') (σ a).succ = b.succ := by
                rw [← hs1, ← Perm.mul_apply, ← pow_add]
                simpa [show m' + 2 = m' + 1 + 1 by omega] using hm
              exact (sameCycle_one_step σ a).trans (ih m' (by omega) (σ a) b hm')
          · have hs1 : τ a.succ = (σ a).succ := by
              have hh := hstep a; rw [ite_eq_right ha] at hh; exact hh.symm
            have hm' : (τ ^ m) (σ a).succ = b.succ := by
              rw [← hs1, ← Perm.mul_apply, ← pow_succ]; exact hm
            exact (sameCycle_one_step σ a).trans (ih m (by omega) (σ a) b hm')
    obtain ⟨m, hm⟩ := sameCycle_exists_nat τ i.succ j.succ hxy
    exact hstr m i j hm
  · intro hxy
    have h1 : ∀ a : Fin n, τ.SameCycle a.succ (σ a).succ := by
      intro a
      by_cases ha : τ a.succ = 0
      · have hs : (σ a).succ = τ (τ a.succ) := by have := hstep a; rwa [ite_eq_left ha] at this
        rw [hs]; exact ⟨2, by simp [pow_two, Perm.mul_apply]⟩
      · have hs : (σ a).succ = τ a.succ := by have := hstep a; rwa [ite_eq_right ha] at this
        rw [hs]; exact sameCycle_one_step τ a.succ
    have hnat : ∀ (m : ℕ) (a : Fin n), τ.SameCycle a.succ ((σ ^ m) a).succ := by
      intro m; induction m with
      | zero => intro a; simpa using SameCycle.rfl
      | succ m ih => intro a; rw [pow_succ', Perm.mul_apply]; exact (ih a).trans (h1 _)
    obtain ⟨m, rfl⟩ := sameCycle_exists_nat σ i j hxy
    exact hnat m i

lemma numCyc_swap_mul_of_ne {n : ℕ} (σ : Perm (Fin n)) (p : Fin (n + 1)) (hp : p ≠ 0) :
    numCyc (Equiv.swap 0 p * liftPerm σ) = numCyc σ := by
  set τ := Equiv.swap 0 p * liftPerm σ
  have h0τ : τ 0 = p := by simp [τ, liftPerm_zero]
  obtain ⟨q, hq⟩ := Fin.exists_succ_eq.mpr hp
  have hmap : ∀ i : Fin n,
      cycSet σ i = (cycSet τ i.succ).preimage Fin.succ (Fin.succ_injective n).injOn := by
    intro i; ext j; rw [Finset.mem_preimage, mem_cycSet, mem_cycSet]
    exact (sameCycle_swap_mul_of_ne σ p hp i j).symm
  unfold numCyc cycRep
  refine Finset.card_bij (s := univ.image (cycSet τ)) (t := univ.image (cycSet σ))
    (fun (C : Finset (Fin (n + 1))) _ => C.preimage Fin.succ (Fin.succ_injective n).injOn) ?_ ?_ ?_
  · intro C hC
    obtain ⟨x, -, rfl⟩ := mem_image.mp hC
    cases x using Fin.cases with
    | zero =>
      refine mem_image.mpr ⟨q, mem_univ _, ?_⟩
      rw [hmap q]; congr 1
      have hsc : τ.SameCycle 0 q.succ := by rw [hq]; exact ⟨1, by simp [h0τ]⟩
      exact (cycSet_eq_of_sameCycle hsc).symm
    | succ i => exact mem_image.mpr ⟨i, mem_univ _, hmap i⟩
  · intro C₁ h1 C₂ h2 heq
    obtain ⟨x₁, -, rfl⟩ := mem_image.mp h1
    obtain ⟨x₂, -, rfl⟩ := mem_image.mp h2
    have pick : ∀ x : Fin (n + 1), ∃ i : Fin n, i.succ ∈ cycSet τ x := fun x =>
      match x with
      | ⟨0, _⟩ => ⟨q, by rw [mem_cycSet, hq]; exact ⟨1, by simp [h0τ]⟩⟩
      | ⟨k + 1, hk⟩ => ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
    obtain ⟨i₁, hi₁⟩ := pick x₁
    have hi₁' : i₁ ∈ (cycSet τ x₁).preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective n h) :=
      mem_preimage.mpr hi₁
    rw [heq] at hi₁'
    exact cycSet_eq_of_sameCycle
      (((mem_cycSet _ _ _).mp hi₁).trans ((mem_cycSet _ _ _).mp (mem_preimage.mp hi₁')).symm)
  · intro C hC
    obtain ⟨i, -, rfl⟩ := mem_image.mp hC
    exact ⟨cycSet τ i.succ, mem_image_of_mem _ (mem_univ _), (hmap i).symm⟩

lemma sum_weight_fin (m : ℕ) :
    ∑ p : Fin (m + 1), (if p = 0 then (2 : ℝ) else 1) = (m : ℝ) + 2 := by
  have h : (∑ p : Fin (m + 1), (if p = 0 then (2 : ℝ) else 1)) =
      ∑ p : Fin (m + 1), ((1 : ℝ) + if p = 0 then 1 else 0) :=
    Finset.sum_congr rfl fun p _ => by split_ifs <;> norm_num
  rw [h, Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', ite_eq_left (mem_univ (0 : Fin (m + 1)))]
  simp; ring

lemma ewens_sum_two (k : ℕ) :
    ∑ τ : Perm (Fin k), (2 : ℝ) ^ numCyc τ = ((k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp [numCyc, cycRep, Finset.univ_unique]
  | succ k ih =>
    rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ p : Fin (k + 1),
        ∑ σ : Perm (Fin k), (2 : ℝ) ^ numCyc (Equiv.Perm.decomposeFin.symm (p, σ)) =
        (if p = 0 then (2 : ℝ) else 1) * ((k + 1).factorial : ℝ) := by
      intro p
      by_cases hp : p = 0
      · subst hp
        rw [ite_eq_left rfl, ← ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [decomposeFin_symm_eq, Equiv.swap_self, show Equiv.refl (Fin (k + 1)) = 1 from rfl, one_mul,
          numCyc_liftPerm, pow_succ']
      · rw [ite_eq_right hp, one_mul, ← ih]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [decomposeFin_symm_eq, numCyc_swap_mul_of_ne σ p hp]
    simp_rw [hsplit]
    rw [← Finset.sum_mul, sum_weight_fin k, Nat.factorial_succ (k + 1), Nat.cast_mul]
    push_cast; ring

def isTwoCyc {k p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (τ : Perm (Fin k))
    (f : Fin (p + q) ↪ Fin k) : Prop :=
  (∀ i j : Fin p, τ.SameCycle (f (Fin.castAdd q i)) (f (Fin.castAdd q j))) ∧
  (∀ i j : Fin q, τ.SameCycle (f (Fin.natAdd p i)) (f (Fin.natAdd p j))) ∧
  ¬ τ.SameCycle (f (Fin.castAdd q ⟨0, hp⟩)) (f (Fin.natAdd p ⟨0, hq⟩))

lemma isTwoCyc_conj {k p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (e : Perm (Fin k))
    (τ : Perm (Fin k)) (f : Fin (p + q) ↪ Fin k) :
    isTwoCyc hp hq (e.permCongr τ) (f.trans e.toEmbedding) ↔ isTwoCyc hp hq τ f := by
  simp only [isTwoCyc, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, sameCycle_conj]

lemma sum_perm_cycle_card (n : ℕ) (hn : 1 ≤ n) :
    ((univ.filter fun τ : Perm (Fin n) => ∀ i j : Fin n, τ.SameCycle i j).card : ℝ) =
      ((n - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hcast : ∀ r : ℕ,
      (univ.filter fun τ : Perm (Fin (r + 1)) => ∀ i j : Fin (r + 1), τ.SameCycle i j).card =
      r.factorial := by
    intro r; induction r with
    | zero =>
      have : (univ.filter fun τ : Perm (Fin 1) => ∀ i j : Fin 1, τ.SameCycle i j) = {1} := by
        ext τ; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun _ => Subsingleton.elim τ 1, fun _ i j => by rw [Subsingleton.elim i j]⟩
      rw [this]; simp
    | succ r ih =>
      have hbij : (univ.filter fun τ : Perm (Fin (r + 2)) =>
            ∀ i j : Fin (r + 2), τ.SameCycle i j).card =
          ((univ.erase (0 : Fin (r + 2))) ×ˢ
            (univ.filter fun σ : Perm (Fin (r + 1)) => ∀ i j : Fin (r + 1), σ.SameCycle i j)).card := by
        refine Finset.card_bij (fun τ _ => Equiv.Perm.decomposeFin τ) ?_ ?_ ?_
        · intro τ hτ
          have hsc := (mem_filter.mp hτ).2
          have heq := Equiv.Perm.decomposeFin.symm_apply_apply τ
          set p := (Equiv.Perm.decomposeFin τ).1
          set σ := (Equiv.Perm.decomposeFin τ).2
          have hp : p ≠ 0 := by
            intro h0
            have hτeq : τ = liftPerm σ := by
              rw [← heq, decomposeFin_symm_eq]
              change Equiv.swap 0 p * liftPerm σ = liftPerm σ
              rw [h0, Equiv.swap_self, show Equiv.refl (Fin (r + 2)) = 1 from rfl, one_mul]
            exact not_sameCycle_liftPerm_zero_succ σ 0 (hτeq ▸ hsc 0 1)
          refine mem_product.mpr ⟨mem_erase.mpr ⟨hp, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          intro i j
          rw [← heq, decomposeFin_symm_eq] at hsc
          exact (sameCycle_swap_mul_of_ne σ p hp i j).mp (hsc i.succ j.succ)
        · intro τ₁ _ τ₂ _ h; exact Equiv.Perm.decomposeFin.injective h
        · rintro ⟨p, σ⟩ hps
          have hp : p ≠ 0 := (mem_erase.mp (mem_product.mp hps).1).1
          have hσ := (mem_filter.mp (mem_product.mp hps).2).2
          refine ⟨Equiv.Perm.decomposeFin.symm (p, σ), mem_filter.mpr ⟨mem_univ _, ?_⟩,
            Equiv.Perm.decomposeFin.apply_symm_apply _⟩
          rw [decomposeFin_symm_eq]
          set τ := Equiv.swap 0 p * liftPerm σ
          have h0p : τ.SameCycle 0 p := ⟨1, by simp [τ, liftPerm_zero]⟩
          obtain ⟨q, hq⟩ := Fin.exists_succ_eq.mpr hp
          have hto0 : ∀ z : Fin (r + 2), τ.SameCycle z 0 := fun z =>
            match z with
            | ⟨0, _⟩ => SameCycle.rfl
            | ⟨k + 1, hk⟩ => by
              have h := (sameCycle_swap_mul_of_ne σ p hp ⟨k, Nat.lt_of_succ_lt_succ hk⟩ q).mpr
                (hσ _ q)
              exact (hq ▸ h).trans h0p.symm
          exact fun x y => (hto0 x).trans (hto0 y).symm
      rw [hbij, card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, ih]
      simp [Nat.factorial_succ]
  exact_mod_cast hcast m

lemma ewens_two_cycles_base {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∑ τ : Perm (Fin (p + q)),
      (if isTwoCyc hp hq τ (Function.Embedding.refl _) then (2 : ℝ) ^ numCyc τ else 0) =
    4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) := by
  let S₁ := univ.filter fun σ₁ : Perm (Fin p) => ∀ i j : Fin p, σ₁.SameCycle i j
  let S₂ := univ.filter fun σ₂ : Perm (Fin q) => ∀ i j : Fin q, σ₂.SameCycle i j
  let e : (Fin p ⊕ Fin q) ≃ Fin (p + q) := finSumFinEquiv
  have hsum : ∑ τ : Perm (Fin (p + q)),
      (if isTwoCyc hp hq τ (Function.Embedding.refl _) then (2 : ℝ) ^ numCyc τ else 0) =
      ∑ _pσ ∈ S₁ ×ˢ S₂, (4 : ℝ) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun pσ _ => e.permCongr (Equiv.Perm.sumCongr pσ.1 pσ.2)) ?_ ?_ ?_ ?_
    · rintro ⟨σ₁, σ₂⟩ hmem
      have hs1 := (mem_filter.mp (mem_product.mp hmem).1).2
      have hs2 := (mem_filter.mp (mem_product.mp hmem).2).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
      · intro i j
        change (e.permCongr _).SameCycle (e (Sum.inl i)) (e (Sum.inl j))
        rw [sameCycle_conj]
        obtain ⟨m, hm⟩ := hs1 i j
        exact ⟨m, by rw [sumCongr_zpow]; simp [hm]⟩
      · intro i j
        change (e.permCongr _).SameCycle (e (Sum.inr i)) (e (Sum.inr j))
        rw [sameCycle_conj]
        obtain ⟨m, hm⟩ := hs2 i j
        exact ⟨m, by rw [sumCongr_zpow]; simp [hm]⟩
      · change ¬ (e.permCongr _).SameCycle (e (Sum.inl ⟨0, hp⟩)) (e (Sum.inr ⟨0, hq⟩))
        rw [sameCycle_conj]
        rintro ⟨m, hm⟩
        rw [sumCongr_zpow] at hm
        simp at hm
    · rintro ⟨σ₁, σ₂⟩ _ ⟨τ₁, τ₂⟩ _ h
      have h' := e.permCongr.injective h
      exact Prod.ext
        (Equiv.ext fun i => Sum.inl.inj (Equiv.congr_fun h' (Sum.inl i)))
        (Equiv.ext fun j => Sum.inr.inj (Equiv.congr_fun h' (Sum.inr j)))
    · intro τ hτ
      have ⟨h1, h2, hdisj⟩ := (mem_filter.mp hτ).2
      have hpres1 : ∀ i : Fin p, ∃ j : Fin p, τ (e (Sum.inl i)) = e (Sum.inl j) := by
        intro i
        obtain ⟨x, hx⟩ := e.surjective (τ (e (Sum.inl i)))
        cases x with
        | inl j => exact ⟨j, hx.symm⟩
        | inr j =>
          have hstep : τ.SameCycle (e (Sum.inl i)) (e (Sum.inr j)) := ⟨1, by simpa using hx.symm⟩
          exact (hdisj ((h1 ⟨0, hp⟩ i).trans (hstep.trans (h2 j ⟨0, hq⟩)))).elim
      have hpres2 : ∀ j : Fin q, ∃ j' : Fin q, τ (e (Sum.inr j)) = e (Sum.inr j') := by
        intro j
        obtain ⟨x, hx⟩ := e.surjective (τ (e (Sum.inr j)))
        cases x with
        | inr j' => exact ⟨j', hx.symm⟩
        | inl i =>
          have hstep : τ.SameCycle (e (Sum.inr j)) (e (Sum.inl i)) := ⟨1, by simpa using hx.symm⟩
          exact (hdisj ((h1 ⟨0, hp⟩ i).trans (hstep.symm.trans (h2 j ⟨0, hq⟩)))).elim
      let f1 : Fin p → Fin p := fun i => Classical.choose (hpres1 i)
      let f2 : Fin q → Fin q := fun j => Classical.choose (hpres2 j)
      have hf1 : ∀ i, τ (e (Sum.inl i)) = e (Sum.inl (f1 i)) := fun i => Classical.choose_spec (hpres1 i)
      have hf2 : ∀ j, τ (e (Sum.inr j)) = e (Sum.inr (f2 j)) := fun j => Classical.choose_spec (hpres2 j)
      let σ₁ : Perm (Fin p) := Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp fun i₁ i₂ h =>
        Sum.inl.inj (e.injective (τ.injective (by rw [hf1, hf1, h]))))
      let σ₂ : Perm (Fin q) := Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp fun j₁ j₂ h =>
        Sum.inr.inj (e.injective (τ.injective (by rw [hf2, hf2, h]))))
      have hτeq : e.permCongr (Equiv.Perm.sumCongr σ₁ σ₂) = τ := by
        ext x; obtain ⟨s, rfl⟩ := e.surjective x
        cases s with
        | inl i => simp [Equiv.permCongr_apply, hf1, σ₁]
        | inr j => simp [Equiv.permCongr_apply, hf2, σ₂]
      refine ⟨(σ₁, σ₂), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, hτeq⟩
      · intro i j
        obtain ⟨m, hm⟩ := (sameCycle_conj e _ (Sum.inl i) (Sum.inl j)).mp (hτeq.symm ▸ h1 i j)
        rw [sumCongr_zpow] at hm
        exact ⟨m, Sum.inl.inj hm⟩
      · intro i j
        obtain ⟨m, hm⟩ := (sameCycle_conj e _ (Sum.inr i) (Sum.inr j)).mp (hτeq.symm ▸ h2 i j)
        rw [sumCongr_zpow] at hm
        exact ⟨m, Sum.inr.inj hm⟩
    · rintro ⟨σ₁, σ₂⟩ hmem
      have hs1 := (mem_filter.mp (mem_product.mp hmem).1).2
      have hs2 := (mem_filter.mp (mem_product.mp hmem).2).2
      rw [numCyc_conj]
      let C₁ : Finset (Fin p ⊕ Fin q) := univ.image Sum.inl
      let C₂ : Finset (Fin p ⊕ Fin q) := univ.image Sum.inr
      have hrep : cycRep (Equiv.Perm.sumCongr σ₁ σ₂) = {C₁, C₂} := by
        have hscL : ∀ i j : Fin p, (Equiv.Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inl i) (Sum.inl j) := by
          intro i j; obtain ⟨m, hm⟩ := hs1 i j; exact ⟨m, by rw [sumCongr_zpow]; simp [hm]⟩
        have hscR : ∀ i j : Fin q, (Equiv.Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inr i) (Sum.inr j) := by
          intro i j; obtain ⟨m, hm⟩ := hs2 i j; exact ⟨m, by rw [sumCongr_zpow]; simp [hm]⟩
        have hns : ∀ (i : Fin p) (j : Fin q),
            ¬ (Equiv.Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inl i) (Sum.inr j) := by
          rintro i j ⟨m, hm⟩; rw [sumCongr_zpow] at hm; simp at hm
        have hsetL : ∀ i : Fin p, cycSet (Equiv.Perm.sumCongr σ₁ σ₂) (Sum.inl i) = C₁ := by
          intro i; ext y; simp only [mem_cycSet, C₁, mem_image, mem_univ, true_and]
          cases y with
          | inl j => exact ⟨fun _ => ⟨j, rfl⟩, fun _ => hscL i j⟩
          | inr j => exact ⟨fun h => (hns i j h).elim, fun ⟨_, ha⟩ => by cases ha⟩
        have hsetR : ∀ i : Fin q, cycSet (Equiv.Perm.sumCongr σ₁ σ₂) (Sum.inr i) = C₂ := by
          intro i; ext y; simp only [mem_cycSet, C₂, mem_image, mem_univ, true_and]
          cases y with
          | inl j => exact ⟨fun h => (hns j i h.symm).elim, fun ⟨_, ha⟩ => by cases ha⟩
          | inr j => exact ⟨fun _ => ⟨j, rfl⟩, fun _ => hscR i j⟩
        ext C; simp only [cycRep, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨x, rfl⟩; cases x with | inl i => exact Or.inl (hsetL i) | inr j => exact Or.inr (hsetR j)
        · rintro (rfl | rfl)
          · exact ⟨Sum.inl ⟨0, hp⟩, hsetL _⟩
          · exact ⟨Sum.inr ⟨0, hq⟩, hsetR _⟩
      have hnc : numCyc (Equiv.Perm.sumCongr σ₁ σ₂) = 2 := by
        unfold numCyc; rw [hrep, card_pair]
        intro hne
        have : (Sum.inl ⟨0, hp⟩ : Fin p ⊕ Fin q) ∈ C₂ := by rw [← hne]; simp [C₁]
        simp [C₂] at this
      rw [hnc]; norm_num
  rw [hsum, Finset.sum_const, card_product, nsmul_eq_mul, Nat.cast_mul,
    show (S₁.card : ℝ) = ((p - 1).factorial : ℝ) from sum_perm_cycle_card p hp,
    show (S₂.card : ℝ) = ((q - 1).factorial : ℝ) from sum_perm_cycle_card q hq]
  ring

lemma ewens_two_cycles {k p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hkpq : p + q ≤ k)
    (f : Fin (p + q) ↪ Fin k) :
    ∑ τ : Perm (Fin k),
      (if isTwoCyc hp hq τ f then (2 : ℝ) ^ numCyc τ else 0) =
    4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ) *
      ((k + 1).factorial : ℝ) := by
  have aux : ∀ d k : ℕ, k = p + q + d → ∀ f : Fin (p + q) ↪ Fin k,
      ∑ τ : Perm (Fin k),
        (if isTwoCyc hp hq τ f then (2 : ℝ) ^ numCyc τ else 0) =
      4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ) *
        ((k + 1).factorial : ℝ) := by
    intro d; induction d with
    | zero =>
      intro k hk f
      have hkeq : k = p + q := by omega
      subst hkeq
      let e : Perm (Fin (p + q)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
      have he : f = (Function.Embedding.refl _).trans e.toEmbedding := by ext i; rfl
      rw [he, ← e.permCongr.sum_comp]
      have hc : ∑ τ : Perm (Fin (p + q)),
          (if isTwoCyc hp hq (e.permCongr τ) ((Function.Embedding.refl _).trans e.toEmbedding)
            then (2 : ℝ) ^ numCyc (e.permCongr τ) else 0) =
          ∑ τ : Perm (Fin (p + q)),
            (if isTwoCyc hp hq τ (Function.Embedding.refl _) then (2 : ℝ) ^ numCyc τ else 0) :=
        Finset.sum_congr rfl fun τ _ => by rw [isTwoCyc_conj, numCyc_conj]
      rw [hc, ewens_two_cycles_base hp hq]
      have hpos : ((p + q + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    | succ d ih =>
      intro k hk f
      set m := p + q + d
      have hkm : k = m + 1 := by omega
      subst hkm
      have hlt : (univ.image f).card < (univ : Finset (Fin (m + 1))).card := by
        rw [card_image_of_injective _ f.injective, card_univ, card_univ, Fintype.card_fin,
          Fintype.card_fin]; omega
      obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      let e : Perm (Fin (m + 1)) := Equiv.swap x₀ 0
      let f' : Fin (p + q) ↪ Fin (m + 1) := f.trans e.toEmbedding
      have h0f' : ∀ i : Fin (p + q), f' i ≠ 0 := fun i hi =>
        hx₀ (mem_image.mpr ⟨i, mem_univ i, e.injective (by simpa [f', e] using hi)⟩)
      have hconj : ∑ τ : Perm (Fin (m + 1)),
          (if isTwoCyc hp hq τ f then (2 : ℝ) ^ numCyc τ else 0) =
          ∑ τ : Perm (Fin (m + 1)),
            (if isTwoCyc hp hq τ f' then (2 : ℝ) ^ numCyc τ else 0) := by
        conv_rhs => rw [← e.permCongr.sum_comp]
        exact Finset.sum_congr rfl fun τ _ => by rw [isTwoCyc_conj, numCyc_conj]
      rw [hconj]
      let g : Fin (p + q) ↪ Fin m :=
        ⟨fun i => Fin.pred (f' i) (h0f' i), fun i j hij =>
          f'.injective (by have := congrArg Fin.succ hij; simpa [Fin.succ_pred] using this)⟩
      have hgf : ∀ i, (g i).succ = f' i := fun i => Fin.succ_pred (f' i) (h0f' i)
      rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
      have hsplit : ∀ r : Fin (m + 1),
          ∑ σ : Perm (Fin m),
            (if isTwoCyc hp hq (Equiv.Perm.decomposeFin.symm (r, σ)) f'
              then (2 : ℝ) ^ numCyc (Equiv.Perm.decomposeFin.symm (r, σ)) else 0) =
          (if r = 0 then (2 : ℝ) else 1) *
            ∑ σ : Perm (Fin m), (if isTwoCyc hp hq σ g then (2 : ℝ) ^ numCyc σ else 0) := by
        intro r
        by_cases hr : r = 0
        · subst hr; rw [ite_eq_left rfl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [decomposeFin_symm_eq, Equiv.swap_self, show Equiv.refl (Fin (m + 1)) = 1 from rfl, one_mul]
          have hiff : isTwoCyc hp hq (liftPerm σ) f' ↔ isTwoCyc hp hq σ g := by
            simp only [isTwoCyc, ← hgf, sameCycle_liftPerm_succ]
          rw [hiff]; split_ifs
          · rw [numCyc_liftPerm, pow_succ']
          · simp
        · rw [ite_eq_right hr, one_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [decomposeFin_symm_eq]
          have hiff : isTwoCyc hp hq (Equiv.swap 0 r * liftPerm σ) f' ↔ isTwoCyc hp hq σ g := by
            simp only [isTwoCyc, ← hgf, sameCycle_swap_mul_of_ne σ r hr]
          rw [hiff]; split_ifs
          · rw [numCyc_swap_mul_of_ne σ r hr]
          · simp
      simp_rw [hsplit]
      rw [← Finset.sum_mul, sum_weight_fin m, ih m rfl g,
        Nat.factorial_succ (m + 1), Nat.cast_mul]
      push_cast; ring
  exact aux (k - (p + q)) k (by omega) f

def pairMom {k : ℕ} (τ : Perm (Fin k)) (s : Fin k → ℝ) (p q : ℕ) : ℝ :=
  ∑ C₁ ∈ cycRep τ, ∑ C₂ ∈ cycRep τ,
    if C₁ = C₂ then 0 else (∑ a ∈ C₁, s a) ^ p * (∑ b ∈ C₂, s b) ^ q

lemma pairMom_expand {k : ℕ} (τ : Perm (Fin k)) (s : Fin k → ℝ) (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    pairMom τ s p q =
    ∑ f : Fin (p + q) → Fin k,
      (if (∀ i j : Fin p, τ.SameCycle (f (Fin.castAdd q i)) (f (Fin.castAdd q j))) ∧
          (∀ i j : Fin q, τ.SameCycle (f (Fin.natAdd p i)) (f (Fin.natAdd p j))) ∧
          ¬ τ.SameCycle (f (Fin.castAdd q ⟨0, hp⟩)) (f (Fin.natAdd p ⟨0, hq⟩))
        then ∏ i : Fin (p + q), s (f i) else 0) := by
  have pow_sum : ∀ (m : ℕ) (C : Finset (Fin k)),
      (∑ a ∈ C, s a) ^ m = ∑ u : Fin m → Fin k, if ∀ i, u i ∈ C then ∏ i, s (u i) else 0 := by
    intro m C
    rw [show (∑ u : Fin m → Fin k, if ∀ i, u i ∈ C then ∏ i, s (u i) else 0) =
        ∑ u ∈ univ.filter (fun u : Fin m → Fin k => ∀ i, u i ∈ C), ∏ i, s (u i)
        by rw [Finset.sum_filter]]
    calc (∑ a ∈ C, s a) ^ m
        = ∏ _i : Fin m, ∑ a ∈ C, s a := by rw [Finset.prod_const, card_univ, Fintype.card_fin]
      _ = ∑ u : Fin m → C, ∏ i : Fin m, s (u i).1 := by
          have : (∑ a ∈ C, s a) = ∑ a : C, s a.1 := (Finset.sum_coe_sort C s).symm
          rw [this, Fintype.prod_sum]
      _ = _ := Finset.sum_bij (s := univ) (t := univ.filter (fun u : Fin m → Fin k => ∀ i, u i ∈ C))
          (fun (u : Fin m → C) _ => fun i => (u i).1)
          (fun u _ => mem_filter.mpr ⟨mem_univ _, fun i => (u i).2⟩)
          (fun _ _ _ _ h => funext fun i => Subtype.ext (congrFun h i))
          (fun u hu => ⟨fun i => ⟨u i, (mem_filter.mp hu).2 i⟩, mem_univ _, rfl⟩)
          (fun _ _ => rfl)
  have heq_sum : ∀ C₁ C₂ : Finset (Fin k),
      (∑ a ∈ C₁, s a) ^ p * (∑ b ∈ C₂, s b) ^ q =
      ∑ f : Fin (p + q) → Fin k,
        if (∀ i : Fin p, f (Fin.castAdd q i) ∈ C₁) ∧ (∀ j : Fin q, f (Fin.natAdd p j) ∈ C₂)
        then ∏ i : Fin (p + q), s (f i) else 0 := by
    intro C₁ C₂
    rw [pow_sum p C₁, pow_sum q C₂, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun (uv : (Fin p → Fin k) × (Fin q → Fin k)) _ => Fin.addCases uv.1 uv.2)
      (fun _ _ => mem_univ _)
      (fun uv₁ _ uv₂ _ h => Prod.ext
        (funext fun i => by simpa using congrFun h (Fin.castAdd q i))
        (funext fun j => by simpa using congrFun h (Fin.natAdd p j)))
      (fun f _ => ⟨(fun i => f (Fin.castAdd q i), fun j => f (Fin.natAdd p j)), mem_univ _,
        funext fun x => by cases x using Fin.addCases <;> simp⟩)
      (fun uv _ => by
        simp only [Fin.addCases_left, Fin.addCases_right]
        by_cases ha : ∀ i, uv.1 i ∈ C₁ <;> by_cases hb : ∀ j, uv.2 j ∈ C₂
        · simp only [ha, hb]; rw [Fin.prod_univ_add]; simp
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb])
  unfold pairMom
  have hr : ∀ C₁ C₂ : Finset (Fin k),
      (if C₁ = C₂ then (0 : ℝ) else (∑ a ∈ C₁, s a) ^ p * (∑ b ∈ C₂, s b) ^ q) =
      ∑ f : Fin (p + q) → Fin k,
        if C₁ ≠ C₂ ∧ (∀ i : Fin p, f (Fin.castAdd q i) ∈ C₁) ∧
           (∀ j : Fin q, f (Fin.natAdd p j) ∈ C₂)
        then ∏ i : Fin (p + q), s (f i) else 0 := by
    intro C₁ C₂
    by_cases h : C₁ = C₂
    · simp [h]
    · simp only [h, ne_eq, not_false_eq_true, true_and, ite_false]; exact heq_sum C₁ C₂
  simp_rw [hr]
  rw [Finset.sum_congr rfl fun C₁ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hunique : ∀ C₁ ∈ cycRep τ, ∀ C₂ ∈ cycRep τ,
      (C₁ ≠ C₂ ∧ (∀ i : Fin p, f (Fin.castAdd q i) ∈ C₁) ∧ (∀ j : Fin q, f (Fin.natAdd p j) ∈ C₂)) ↔
      (C₁ = cycSet τ (f (Fin.castAdd q ⟨0, hp⟩)) ∧ C₂ = cycSet τ (f (Fin.natAdd p ⟨0, hq⟩)) ∧
        (∀ i j : Fin p, τ.SameCycle (f (Fin.castAdd q i)) (f (Fin.castAdd q j))) ∧
        (∀ i j : Fin q, τ.SameCycle (f (Fin.natAdd p i)) (f (Fin.natAdd p j))) ∧
        ¬ τ.SameCycle (f (Fin.castAdd q ⟨0, hp⟩)) (f (Fin.natAdd p ⟨0, hq⟩))) := by
    intro C₁ h1 C₂ h2
    obtain ⟨x₁, -, rfl⟩ := mem_image.mp h1
    obtain ⟨x₂, -, rfl⟩ := mem_image.mp h2
    constructor
    · rintro ⟨hne, hC1, hC2⟩
      have ha0 := (mem_cycSet _ _ _).mp (hC1 ⟨0, hp⟩)
      have hb0 := (mem_cycSet _ _ _).mp (hC2 ⟨0, hq⟩)
      exact ⟨cycSet_eq_of_sameCycle ha0, cycSet_eq_of_sameCycle hb0,
        fun i j => ((mem_cycSet _ _ _).mp (hC1 i)).symm.trans ((mem_cycSet _ _ _).mp (hC1 j)),
        fun i j => ((mem_cycSet _ _ _).mp (hC2 i)).symm.trans ((mem_cycSet _ _ _).mp (hC2 j)),
        fun hab => hne (cycSet_eq_of_sameCycle (ha0.trans (hab.trans hb0.symm)))⟩
    · rintro ⟨e1, e2, hA, hB, hdisj⟩
      refine ⟨fun heq => hdisj ?_, fun i => by rw [e1, mem_cycSet]; exact hA _ i,
        fun j => by rw [e2, mem_cycSet]; exact hB _ j⟩
      rw [e1, e2] at heq
      have : f (Fin.natAdd p ⟨0, hq⟩) ∈ cycSet τ (f (Fin.castAdd q ⟨0, hp⟩)) := by
        rw [heq]; exact (mem_cycSet _ _ _).mpr SameCycle.rfl
      exact (mem_cycSet _ _ _).mp this
  rw [Finset.sum_congr rfl fun C₁ h1 => Finset.sum_congr rfl fun C₂ h2 =>
    if_congr (hunique C₁ h1 C₂ h2) rfl rfl]
  by_cases hc :
      (∀ i j : Fin p, τ.SameCycle (f (Fin.castAdd q i)) (f (Fin.castAdd q j))) ∧
      (∀ i j : Fin q, τ.SameCycle (f (Fin.natAdd p i)) (f (Fin.natAdd p j))) ∧
      ¬ τ.SameCycle (f (Fin.castAdd q ⟨0, hp⟩)) (f (Fin.natAdd p ⟨0, hq⟩))
  · rw [ite_eq_left hc, Finset.sum_eq_single (cycSet τ (f (Fin.castAdd q ⟨0, hp⟩)))]
    · rw [Finset.sum_eq_single (cycSet τ (f (Fin.natAdd p ⟨0, hq⟩)))]
      · rw [ite_eq_left ⟨rfl, rfl, hc.1, hc.2.1, hc.2.2⟩]
      · intro C₂ _ hne; exact ite_eq_right fun h => hne h.2.1
      · intro hn; exact (hn (mem_image_of_mem _ (mem_univ _))).elim
    · intro C₁ _ hne; exact Finset.sum_eq_zero fun C₂ _ => ite_eq_right fun h => hne h.1
    · intro hn; exact (hn (mem_image_of_mem _ (mem_univ _))).elim
  · rw [ite_eq_right hc]
    exact Finset.sum_eq_zero fun C₁ _ => Finset.sum_eq_zero fun C₂ _ =>
      ite_eq_right fun h => hc ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

lemma sum_non_injective_bound {k m : ℕ} (s : Fin k → ℝ) (ε S : ℝ)
    (h0 : ∀ a, 0 ≤ s a) (hε0 : 0 ≤ ε) (hε : ∀ a, s a ≤ ε) (hS : ∑ a, s a = S) (hm : 2 ≤ m) :
    ∑ f : Fin m → Fin k, (if Function.Injective f then (0 : ℝ) else ∏ i, s (f i)) ≤
      (m : ℝ) ^ 2 * ε * S ^ (m - 1) := by
  have hS0 : 0 ≤ S := by rw [← hS]; exact Finset.sum_nonneg fun a _ => h0 a
  have hcov : ∀ f : Fin m → Fin k,
      (if Function.Injective f then (0 : ℝ) else ∏ i, s (f i)) ≤
      ∑ i : Fin m, ∑ j : Fin m, if i ≠ j ∧ f i = f j then ∏ t, s (f t) else 0 := by
    intro f
    by_cases hinj : Function.Injective f
    · rw [ite_eq_left hinj]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs; · exact Finset.prod_nonneg fun _ _ => h0 _
        · exact le_rfl
    · rw [ite_eq_right hinj]
      unfold Function.Injective at hinj; push Not at hinj
      obtain ⟨i, j, hij, hne⟩ := hinj
      calc ∏ t, s (f t)
          = (if i ≠ j ∧ f i = f j then ∏ t, s (f t) else 0) := by simp [hne, hij]
        _ ≤ ∑ j' : Fin m, if i ≠ j' ∧ f i = f j' then ∏ t, s (f t) else 0 :=
            Finset.single_le_sum (f := fun j' => if i ≠ j' ∧ f i = f j' then ∏ t, s (f t) else 0)
              (fun j' _ => by
                by_cases hc : i ≠ j' ∧ f i = f j'
                · rw [ite_eq_left hc]; exact Finset.prod_nonneg fun _ _ => h0 _
                · rw [ite_eq_right hc]) (mem_univ j)
        _ ≤ ∑ i' : Fin m, ∑ j' : Fin m, if i' ≠ j' ∧ f i' = f j' then ∏ t, s (f t) else 0 :=
            Finset.single_le_sum
              (f := fun i' => ∑ j' : Fin m, if i' ≠ j' ∧ f i' = f j' then ∏ t, s (f t) else 0)
              (fun i' _ => Finset.sum_nonneg fun j' _ => by
                by_cases hc : i' ≠ j' ∧ f i' = f j'
                · rw [ite_eq_left hc]; exact Finset.prod_nonneg fun _ _ => h0 _
                · rw [ite_eq_right hc]) (mem_univ i)
  have hpair : ∀ i j : Fin m, i ≠ j →
      ∑ f : Fin m → Fin k, (if f i = f j then ∏ t, s (f t) else 0) ≤ ε * S ^ (m - 1) := by
    intro i j hne
    let e : (Fin m → Fin k) ≃ Fin k × Fin k × ({t : Fin m // t ≠ i ∧ t ≠ j} → Fin k) := {
      toFun := fun f => (f i, f j, fun t => f t.1)
      invFun := fun abg t => if h1 : t = i then abg.1 else if h2 : t = j then abg.2.1 else abg.2.2 ⟨t, h1, h2⟩
      left_inv := fun f => funext fun t => by by_cases h1 : t = i <;> by_cases h2 : t = j <;> simp [h1, h2, hne.symm]
      right_inv := fun ⟨a, b, g⟩ => Prod.ext (by simp)
        (Prod.ext (by simp [hne.symm]) (funext fun ⟨t, h1, h2⟩ => by simp [h1, h2]))
    }
    have hsplit : ∑ f : Fin m → Fin k, (if f i = f j then ∏ t, s (f t) else 0) =
        ∑ a : Fin k, s a * s a * ∑ g : ({t : Fin m // t ≠ i ∧ t ≠ j} → Fin k), ∏ t, s (g t) := by
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        have hif : e.symm (a, a, g) i = e.symm (a, a, g) j := by simp [e, hne.symm]
        rw [ite_eq_left hif]
        have hset : (univ : Finset (Fin m)) = insert i (insert j (univ.filter fun t => t ≠ i ∧ t ≠ j)) := by
          ext t; simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff]; tauto
        rw [hset, Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp),
          show e.symm (a, a, g) i = a by simp [e],
          show e.symm (a, a, g) j = a by simp [e, hne.symm], ← mul_assoc]
        congr 1
        refine Finset.prod_bij (fun (t : Fin m) ht => ⟨t, (mem_filter.mp ht).2⟩)
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨t, ht⟩ _ => ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩)
          (fun t ht => by have := (mem_filter.mp ht).2; simp [e, this.1, this.2])
      · intro b _ hba; refine Finset.sum_eq_zero fun g _ =>
          ite_eq_right (by simp [e, hne.symm, hba.symm])
      · intro hn; exact (hn (mem_univ a)).elim
    have hrest : ∑ g : ({t : Fin m // t ≠ i ∧ t ≠ j} → Fin k), ∏ t, s (g t) = S ^ (m - 2) := by
      rw [← Fintype.prod_sum, Finset.prod_const, card_univ, hS, Fintype.card_subtype]
      have he : (univ.filter fun t : Fin m => t ≠ i ∧ t ≠ j) = (univ.erase i).erase j := by
        ext t; simp [mem_erase, and_comm]
      rw [he, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ j⟩),
        card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      rfl
    rw [hsplit, hrest]
    calc ∑ a : Fin k, s a * s a * S ^ (m - 2)
        ≤ ∑ a : Fin k, ε * s a * S ^ (m - 2) :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hε a) (h0 a)) (pow_nonneg hS0 _)
      _ = ε * (∑ a : Fin k, s a) * S ^ (m - 2) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = ε * S ^ (m - 1) := by rw [hS, mul_assoc, ← pow_succ']; congr 2; omega
  calc ∑ f : Fin m → Fin k, (if Function.Injective f then (0 : ℝ) else ∏ i, s (f i))
      ≤ ∑ f : Fin m → Fin k, ∑ i : Fin m, ∑ j : Fin m,
          if i ≠ j ∧ f i = f j then ∏ t, s (f t) else 0 := Finset.sum_le_sum fun f _ => hcov f
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ f : Fin m → Fin k,
          if i ≠ j ∧ f i = f j then ∏ t, s (f t) else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (ε * S ^ (m - 1)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          by_cases h : i = j
          · simp [h]; positivity
          · simp only [h, ne_eq, not_false_eq_true, true_and]; exact hpair i j h
    _ = (m : ℝ) ^ 2 * ε * S ^ (m - 1) := by simp [Finset.sum_const, nsmul_eq_mul]; ring

lemma ewens_arc_moment {k p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (s : Fin k → ℝ) (ε S : ℝ) (h0 : ∀ a, 0 ≤ s a) (hε0 : 0 ≤ ε) (hε : ∀ a, s a ≤ ε)
    (hS : ∑ a, s a = S) :
    |(∑ τ : Perm (Fin k), (2 : ℝ) ^ numCyc τ * pairMom τ s p q) / ((k + 1).factorial : ℝ) -
      S ^ (p + q) * (4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ))| ≤
    2 * ((p + q : ℕ) : ℝ) ^ 2 * ε * S ^ (p + q - 1) := by
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  set c := 4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    unfold c; rw [div_le_one (by positivity)]
    have h1 : (p - 1).factorial * (q - 1).factorial ≤ (p + q - 2).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ p + q - 2 by omega)
      rw [show p + q - 2 - (p - 1) = q - 1 by omega] at this
      have hcpos : 1 ≤ (p + q - 2).choose (p - 1) := Nat.choose_pos (by omega)
      nlinarith
    have h2 : 4 * (p + q - 2).factorial ≤ (p + q + 1).factorial := by
      set m := p + q - 2
      have hm2 : 2 ≤ m := by omega
      have h1' : p + q + 1 = m + 3 := by omega
      rw [h1', Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      have hc : 4 ≤ (m + 3) * (m + 2) * (m + 1) :=
        calc 4 ≤ 5 * 4 * 3 := by omega
          _ ≤ (m + 3) * (m + 2) * (m + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      calc 4 * m.factorial ≤ (m + 3) * (m + 2) * (m + 1) * m.factorial := Nat.mul_le_mul_right _ hc
        _ = (m + 3) * ((m + 2) * ((m + 1) * m.factorial)) := by ring
    exact_mod_cast (show 4 * (p - 1).factorial * (q - 1).factorial ≤ (p + q + 1).factorial by nlinarith)
  have hsum_all : ∑ f : Fin (p + q) → Fin k, ∏ i, s (f i) = S ^ (p + q) := by
    rw [← Fintype.prod_sum, Finset.prod_const, card_univ, Fintype.card_fin, hS]
  have hfac_pos : (0 : ℝ) < (k + 1).factorial := by positivity
  let ind (τ : Perm (Fin k)) (f : Fin (p + q) → Fin k) : Prop :=
    (∀ i j : Fin p, τ.SameCycle (f (Fin.castAdd q i)) (f (Fin.castAdd q j))) ∧
    (∀ i j : Fin q, τ.SameCycle (f (Fin.natAdd p i)) (f (Fin.natAdd p j))) ∧
    ¬ τ.SameCycle (f (Fin.castAdd q ⟨0, hp1⟩)) (f (Fin.natAdd p ⟨0, hq1⟩))
  have hrew : (∑ τ : Perm (Fin k), (2 : ℝ) ^ numCyc τ * pairMom τ s p q) / ((k + 1).factorial : ℝ) =
      ∑ f : Fin (p + q) → Fin k, (∏ i, s (f i)) *
        ((∑ τ : Perm (Fin k), if ind τ f then (2 : ℝ) ^ numCyc τ else 0) / ((k + 1).factorial : ℝ)) := by
    simp_rw [pairMom_expand _ s p q hp1 hq1, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    by_cases h : ind τ f
    · rw [ite_eq_left h, mul_comm]; congr 1; rw [ite_eq_left h]
    · rw [ite_eq_right h, mul_zero]; symm
      rw [show (if ind τ f then (2 : ℝ) ^ numCyc τ else 0) = 0 from ite_eq_right h, mul_zero]
  rw [hrew, ← hsum_all, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ f : Fin (p + q) → Fin k,
      |(∏ i, s (f i)) * ((∑ τ : Perm (Fin k), if ind τ f then (2 : ℝ) ^ numCyc τ else 0) / ((k + 1).factorial : ℝ)) -
        (∏ i, s (f i)) * c| ≤ 2 * (if Function.Injective f then (0 : ℝ) else ∏ i, s (f i)) := by
    intro f
    by_cases hinj : Function.Injective f
    · have hkpq : p + q ≤ k := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
      let fe : Fin (p + q) ↪ Fin k := ⟨f, hinj⟩
      have hev := ewens_two_cycles hp1 hq1 hkpq fe
      have heq_i : (∑ τ : Perm (Fin k), if ind τ f then (2 : ℝ) ^ numCyc τ else 0) =
          ∑ τ : Perm (Fin k), if isTwoCyc hp1 hq1 τ fe then (2 : ℝ) ^ numCyc τ else 0 :=
        Finset.sum_congr rfl fun τ _ => if_congr Iff.rfl rfl rfl
      rw [heq_i, hev, show 4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ) *
        ((k + 1).factorial : ℝ) / ((k + 1).factorial : ℝ) = c by unfold c; field_simp]
      rw [sub_self, abs_zero, ite_eq_left hinj, mul_zero]
    · rw [ite_eq_right hinj, ← mul_sub, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => h0 _)]
      set pval := (∑ τ : Perm (Fin k), if ind τ f then (2 : ℝ) ^ numCyc τ else 0) / ((k + 1).factorial : ℝ)
      have hp0 : 0 ≤ pval := div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) hfac_pos.le
      have hp1' : pval ≤ 1 := by
        rw [div_le_one hfac_pos, ← ewens_sum_two k]
        exact Finset.sum_le_sum fun τ _ => by
          by_cases h : ind τ f
          · rw [ite_eq_left h]
          · rw [ite_eq_right h]; positivity
      calc (∏ i, s (f i)) * |pval - c| ≤ (∏ i, s (f i)) * 2 :=
            mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
              (Finset.prod_nonneg fun _ _ => h0 _)
        _ = 2 * ∏ i, s (f i) := mul_comm _ _
  calc ∑ f : Fin (p + q) → Fin k, _
      ≤ ∑ f : Fin (p + q) → Fin k, 2 * (if Function.Injective f then (0 : ℝ) else ∏ i, s (f i)) :=
        Finset.sum_le_sum fun f _ => hterm f
    _ = 2 * ∑ f : Fin (p + q) → Fin k, (if Function.Injective f then (0 : ℝ) else ∏ i, s (f i)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (((p + q : ℕ) : ℝ) ^ 2 * ε * S ^ (p + q - 1)) :=
        mul_le_mul_of_nonneg_left (sum_non_injective_bound s ε S h0 hε0 hε hS (by omega)) (by norm_num)
    _ = 2 * ((p + q : ℕ) : ℝ) ^ 2 * ε * S ^ (p + q - 1) := by ring

end Ewens

section FirstReturn

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma exists_return (π : Perm X) (S : Finset X) {x : X} (hx : x ∈ S) :
    ∃ d : ℕ, 0 < d ∧ (π ^ d) x ∈ S := by
  refine ⟨Function.minimalPeriod π x, (minimalPeriod_pos_le π x).1, ?_⟩
  have hper := Function.isPeriodicPt_minimalPeriod π x
  rw [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow] at hper
  rwa [hper]

def retTime (π : Perm X) (S : Finset X) (x : S) : ℕ :=
  Nat.find (exists_return π S x.2)

lemma retTime_pos (π : Perm X) (S : Finset X) (x : S) : 0 < retTime π S x :=
  (Nat.find_spec (exists_return π S x.2)).1

lemma retTime_mem (π : Perm X) (S : Finset X) (x : S) : (π ^ retTime π S x) x.1 ∈ S :=
  (Nat.find_spec (exists_return π S x.2)).2

lemma retTime_min (π : Perm X) (S : Finset X) (x : S) {j : ℕ} (hj0 : 0 < j) (hjt : j < retTime π S x) :
    (π ^ j) x.1 ∉ S :=
  fun hm => Nat.find_min (exists_return π S x.2) hjt ⟨hj0, hm⟩

def retFun (π : Perm X) (S : Finset X) (x : S) : S :=
  ⟨(π ^ retTime π S x) x.1, retTime_mem π S x⟩

lemma retFun_injective (π : Perm X) (S : Finset X) : Function.Injective (retFun π S) := by
  intro x y hxy
  have heq : (π ^ retTime π S x) x.1 = (π ^ retTime π S y) y.1 := congrArg Subtype.val hxy
  have hxpos := retTime_pos π S x
  have hypos := retTime_pos π S y
  rcases lt_trichotomy (retTime π S x) (retTime π S y) with h | h | h
  · have hm : (π ^ (retTime π S y - retTime π S x)) y.1 = x.1 := by
      apply (π ^ retTime π S x).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le, heq]
    exact (retTime_min π S y (by omega) (by omega) (hm.symm ▸ x.2)).elim
  · exact Subtype.ext ((π ^ retTime π S y).injective (by rwa [h] at heq))
  · have hm : (π ^ (retTime π S x - retTime π S y)) x.1 = y.1 := by
      apply (π ^ retTime π S y).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le, heq]
    exact (retTime_min π S x (by omega) (by omega) (hm.symm ▸ y.2)).elim

def retPerm (π : Perm X) (S : Finset X) : Perm S :=
  Equiv.ofBijective (retFun π S) (Finite.injective_iff_bijective.mp (retFun_injective π S))

lemma retPerm_apply (π : Perm X) (S : Finset X) (x : S) :
    (retPerm π S x).1 = (π ^ retTime π S x) x.1 := rfl

def extendPerm (S : Finset X) (σ : Perm S) : Perm X := {
  toFun := fun x => if hx : x ∈ S then (σ ⟨x, hx⟩).1 else x
  invFun := fun x => if hx : x ∈ S then (σ.symm ⟨x, hx⟩).1 else x
  left_inv := fun x => by
    by_cases hx : x ∈ S
    · simp [hx, (σ ⟨x, hx⟩).2]
    · simp [hx]
  right_inv := fun x => by
    by_cases hx : x ∈ S
    · simp [hx, (σ.symm ⟨x, hx⟩).2]
    · simp [hx]
}

omit [Fintype X] in
lemma extendPerm_mem (S : Finset X) (σ : Perm S) (x : S) :
    extendPerm S σ x.1 = (σ x).1 := by simp [extendPerm, x.2]

omit [Fintype X] in
lemma extendPerm_notMem (S : Finset X) (σ : Perm S) {x : X} (hx : x ∉ S) :
    extendPerm S σ x = x := by simp [extendPerm, hx]

omit [Fintype X] in
lemma pow_mul_extend_eq (π : Perm X) (S : Finset X) (σ : Perm S) (x : S) :
    ∀ j : ℕ, 0 < j → (∀ r : ℕ, 0 < r → r < j → (π ^ r) (σ x).1 ∉ S) →
      ((π * extendPerm S σ) ^ j) x.1 = (π ^ j) (σ x).1 := by
  intro j; induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hmin
    cases j with
    | zero => simp [Perm.mul_apply, extendPerm_mem]
    | succ j =>
      rw [pow_succ', Perm.mul_apply, ih (by omega) (fun r hr1 hr2 => hmin r hr1 (by omega)),
        Perm.mul_apply, extendPerm_notMem S σ (hmin (j + 1) (by omega) (by omega)),
        ← Perm.mul_apply, ← pow_succ']

lemma retTime_mul_extend (π : Perm X) (S : Finset X) (σ : Perm S) (x : S) :
    retTime (π * extendPerm S σ) S x = retTime π S (σ x) := by
  apply Nat.le_antisymm
  · refine Nat.find_min' (exists_return (π * extendPerm S σ) S x.2) ⟨retTime_pos π S (σ x), ?_⟩
    rw [pow_mul_extend_eq π S σ x _ (retTime_pos π S (σ x))
      (fun r hr1 hr2 => retTime_min π S (σ x) hr1 hr2)]
    exact retTime_mem π S (σ x)
  · by_contra hlt; push Not at hlt
    set d := retTime (π * extendPerm S σ) S x
    have hd := pow_mul_extend_eq π S σ x d (retTime_pos _ S x)
      (fun r hr1 hr2 => retTime_min π S (σ x) hr1 (hr2.trans hlt))
    exact retTime_min π S (σ x) (retTime_pos _ S x) hlt (hd ▸ retTime_mem _ S x)

lemma retPerm_mul_extend (π : Perm X) (S : Finset X) (σ : Perm S) :
    retPerm (π * extendPerm S σ) S = retPerm π S * σ := by
  ext x
  change ((π * extendPerm S σ) ^ retTime (π * extendPerm S σ) S x) x.1 =
    (π ^ retTime π S (σ x)) (σ x).1
  rw [retTime_mul_extend,
    pow_mul_extend_eq π S σ x _ (retTime_pos π S (σ x))
      (fun r hr1 hr2 => retTime_min π S (σ x) hr1 hr2)]

lemma arc_partition (π : Perm X) (S : Finset X) :
    ∀ y : X, (∃ x : S, π.SameCycle x.1 y) →
      ∃! p : Σ x : S, Fin (retTime π S x), (π ^ p.2.val) p.1.1 = y := by
  intro y ⟨x₀, hx₀⟩
  obtain ⟨m, hm⟩ := sameCycle_exists_nat π x₀.1 y hx₀
  have hback : ∃ j : ℕ, (π⁻¹ ^ j) y ∈ S := ⟨m, by
    rw [← hm, inv_pow, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]; exact x₀.2⟩
  set j₀ := Nat.find hback
  set x₁ : S := ⟨(π⁻¹ ^ j₀) y, Nat.find_spec hback⟩
  have hx1y : (π ^ j₀) x₁.1 = y := by
    show (π ^ j₀) ((π⁻¹ ^ j₀) y) = y
    rw [inv_pow, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hlt : j₀ < retTime π S x₁ := by
    by_contra hge; push Not at hge
    set d := retTime π S x₁
    have hmem : (π⁻¹ ^ (j₀ - d)) y = (π ^ d) x₁.1 := by
      apply (π ^ (j₀ - d)).injective
      rw [inv_pow, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply,
        ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hge, hx1y]
    exact Nat.find_min hback (by have := retTime_pos π S x₁; omega) (hmem ▸ retTime_mem π S x₁)
  refine ⟨⟨x₁, ⟨j₀, hlt⟩⟩, hx1y, ?_⟩
  rintro ⟨x₂, ⟨j₂, hj₂⟩⟩ heq
  rcases lt_trichotomy j₂ j₀ with h | h | h
  · have hm' : (π⁻¹ ^ j₂) y = x₂.1 := by
      rw [← heq, inv_pow, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    exact (Nat.find_min hback h (hm' ▸ x₂.2)).elim
  · have hx : x₂ = x₁ := Subtype.ext ((π ^ j₂).injective (by rw [heq, h, hx1y]))
    subst hx; subst h; rfl
  · have hm' : (π ^ (j₂ - j₀)) x₂.1 = x₁.1 := by
      apply (π ^ j₀).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le, heq, hx1y]
    exact (retTime_min π S x₂ (by omega) (by omega) (hm' ▸ x₁.2)).elim

lemma sameCycle_retPerm_iff (π : Perm X) (S : Finset X) (x y : S) :
    (retPerm π S).SameCycle x y ↔ π.SameCycle x.1 y.1 := by
  have hfwd : ∀ (m : ℕ) (a : S), π.SameCycle a.1 ((retPerm π S ^ m) a).1 := by
    intro m; induction m with
    | zero => intro a; simpa using SameCycle.rfl
    | succ m ih =>
      intro a; rw [pow_succ', Perm.mul_apply]
      exact (ih a).trans ⟨(retTime π S ((retPerm π S ^ m) a) : ℤ), by rw [zpow_natCast]; rfl⟩
  constructor
  · intro h; obtain ⟨m, hm⟩ := sameCycle_exists_nat (retPerm π S) x y h
    rw [← hm]; exact hfwd m x
  · intro h
    have hstr : ∀ (m : ℕ) (a b : S), (π ^ m) a.1 = b.1 → (retPerm π S).SameCycle a b := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
        intro a b hm
        cases m with
        | zero => simp only [pow_zero, Perm.one_apply] at hm; rw [Subtype.ext hm]
        | succ m =>
          have hle : retTime π S a ≤ m + 1 := by
            by_contra hgt; push Not at hgt
            exact retTime_min π S a (by omega) hgt (hm.symm ▸ b.2)
          set a' := retPerm π S a
          have hm' : (π ^ (m + 1 - retTime π S a)) a'.1 = b.1 := by
            change (π ^ (m + 1 - retTime π S a)) ((π ^ retTime π S a) a.1) = b.1
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hm]
          exact (sameCycle_one_step (retPerm π S) a).trans
            (ih (m + 1 - retTime π S a) (by have := retTime_pos π S a; omega) a' b hm')
    obtain ⟨m, hm⟩ := sameCycle_exists_nat π x.1 y.1 h
    exact hstr m x y hm

lemma numCyc_mul_extend (π : Perm X) (S : Finset X) (σ : Perm S) :
    (numCyc (π * extendPerm S σ) : ℤ) - (numCyc π : ℤ) =
    (numCyc (retPerm π S * σ) : ℤ) - (numCyc (retPerm π S) : ℤ) := by
  have hsplit : ∀ ρ : Perm X,
      numCyc ρ = numCyc (retPerm ρ S) + ((cycRep ρ).filter fun C => Disjoint C S).card := by
    intro ρ; unfold numCyc
    have hp : (cycRep ρ).card =
        ((cycRep ρ).filter fun C => ¬ Disjoint C S).card +
        ((cycRep ρ).filter fun C => Disjoint C S).card := by
      rw [add_comm]
      exact (Finset.card_filter_add_card_filter_not (s := cycRep ρ) (p := fun C => Disjoint C S)).symm
    rw [hp]; congr 1
    refine Finset.card_bij
      (fun (C : Finset X) _ => C.preimage Subtype.val Subtype.val_injective.injOn) ?_ ?_ ?_
    · intro C hC
      obtain ⟨hCr, hnd⟩ := mem_filter.mp hC
      obtain ⟨x, -, rfl⟩ := mem_image.mp hCr
      obtain ⟨y, hyC, hyS⟩ := Finset.not_disjoint_iff.mp hnd
      refine mem_image.mpr ⟨⟨y, hyS⟩, mem_univ _, ?_⟩
      ext z; simp only [mem_cycSet, mem_preimage, sameCycle_retPerm_iff]
      have hxy := (mem_cycSet ρ x y).mp hyC
      exact ⟨fun h => hxy.trans h, fun h => hxy.symm.trans h⟩
    · intro C₁ h1 C₂ h2 heq
      obtain ⟨h1r, h1n⟩ := mem_filter.mp h1
      obtain ⟨h2r, _⟩ := mem_filter.mp h2
      obtain ⟨y, hy1, hyS⟩ := Finset.not_disjoint_iff.mp h1n
      have hy1' : (⟨y, hyS⟩ : S) ∈ C₁.preimage Subtype.val (fun _ _ _ _ h => Subtype.ext h) :=
        mem_preimage.mpr hy1
      rw [heq] at hy1'
      obtain ⟨x₁, -, rfl⟩ := mem_image.mp h1r
      obtain ⟨x₂, -, rfl⟩ := mem_image.mp h2r
      exact cycSet_eq_of_sameCycle
        (((mem_cycSet _ _ _).mp hy1).trans ((mem_cycSet _ _ _).mp (mem_preimage.mp hy1')).symm)
    · intro D hD
      obtain ⟨x, -, rfl⟩ := mem_image.mp hD
      refine ⟨cycSet ρ x.1, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),
        Finset.not_disjoint_iff.mpr ⟨x.1, (mem_cycSet _ _ _).mpr SameCycle.rfl, x.2⟩⟩, ?_⟩
      ext z; simp only [mem_cycSet, mem_preimage]; exact (sameCycle_retPerm_iff ρ S x z).symm
  have hpow_eq : ∀ x : X, (∀ k : ℤ, (π ^ k) x ∉ S) →
      ∀ k : ℤ, ((π * extendPerm S σ) ^ k) x = (π ^ k) x := by
    intro x h k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [perm_zpow_succ_apply, ih, Perm.mul_apply, extendPerm_notMem S σ (h k),
        ← perm_zpow_succ_apply]
    | pred k ih =>
      rw [perm_zpow_pred_apply, ih, perm_zpow_pred_apply]
      apply (π * extendPerm S σ).injective
      rw [show (π * extendPerm S σ) ((π * extendPerm S σ)⁻¹ ((π ^ (-(k : ℤ))) x)) = (π ^ (-(k : ℤ))) x
          from (π * extendPerm S σ).apply_symm_apply _,
        Perm.mul_apply,
        extendPerm_notMem S σ (by rw [← perm_zpow_pred_apply]; exact h (-(k : ℤ) - 1)),
        show π (π⁻¹ ((π ^ (-(k : ℤ))) x)) = (π ^ (-(k : ℤ))) x from π.apply_symm_apply _]
  have hdisj_iff : ∀ x : X,
      (∀ k : ℤ, ((π * extendPerm S σ) ^ k) x ∉ S) ↔ (∀ k : ℤ, (π ^ k) x ∉ S) := by
    intro x; constructor
    · intro h
      have hp : ∀ k : ℤ, ((π * extendPerm S σ) ^ k) x = (π ^ k) x := by
        intro k; induction k using Int.induction_on with
        | zero => simp
        | succ k ih =>
          rw [perm_zpow_succ_apply, ih, Perm.mul_apply,
            extendPerm_notMem S σ (by rw [← ih]; exact h k), ← perm_zpow_succ_apply]
        | pred k ih =>
          rw [perm_zpow_pred_apply, ih, perm_zpow_pred_apply]
          have hpr : (π * extendPerm S σ)⁻¹ ((π ^ (-(k : ℤ))) x) ∉ S := by
            rw [← ih, ← perm_zpow_pred_apply]; exact h (-(k : ℤ) - 1)
          apply π.injective
          rw [show π (π⁻¹ ((π ^ (-(k : ℤ))) x)) = (π ^ (-(k : ℤ))) x from π.apply_symm_apply _]
          have h2 : (π * extendPerm S σ) ((π * extendPerm S σ)⁻¹ ((π ^ (-(k : ℤ))) x)) =
              (π ^ (-(k : ℤ))) x := (π * extendPerm S σ).apply_symm_apply _
          rwa [Perm.mul_apply, extendPerm_notMem S σ hpr] at h2
      exact fun k => hp k ▸ h k
    · intro h k; rw [hpow_eq x h k]; exact h k
  have hdisj_eq : ((cycRep (π * extendPerm S σ)).filter fun C => Disjoint C S) =
      ((cycRep π).filter fun C => Disjoint C S) := by
    ext C; simp only [mem_filter, cycRep, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, hd⟩
      have h2 := (hdisj_iff x).mp fun k hk =>
        Finset.disjoint_left.mp hd ((mem_cycSet _ _ _).mpr ⟨k, rfl⟩) hk
      refine ⟨⟨x, ?_⟩, Finset.disjoint_left.mpr fun y hy => by
        obtain ⟨k, rfl⟩ := (mem_cycSet _ _ _).mp hy; rw [hpow_eq x h2 k]; exact h2 k⟩
      ext y; simp only [mem_cycSet]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, hpow_eq x h2 k ▸ hk⟩, fun ⟨k, hk⟩ => ⟨k, (hpow_eq x h2 k).symm ▸ hk⟩⟩
    · rintro ⟨⟨x, rfl⟩, hd⟩
      have h2 : ∀ k : ℤ, (π ^ k) x ∉ S := fun k hk =>
        Finset.disjoint_left.mp hd ((mem_cycSet _ _ _).mpr ⟨k, rfl⟩) hk
      refine ⟨⟨x, ?_⟩, Finset.disjoint_left.mpr fun y hy => by
        obtain ⟨k, rfl⟩ := (mem_cycSet _ _ _).mp hy; exact h2 k⟩
      ext y; simp only [mem_cycSet]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, (hpow_eq x h2 k).symm ▸ hk⟩, fun ⟨k, hk⟩ => ⟨k, hpow_eq x h2 k ▸ hk⟩⟩
  rw [hsplit (π * extendPerm S σ), hsplit π, hdisj_eq, retPerm_mul_extend]
  omega

lemma card_cycSet_eq_sum_retTime (ρ : Perm X) (S : Finset X) (a : S) :
    (cycSet ρ a.1).card = ∑ x ∈ cycSet (retPerm ρ S) a, retTime ρ S x := by
  let T := (cycSet (retPerm ρ S) a).sigma fun x => (univ : Finset (Fin (retTime ρ S x)))
  have hcardT : T.card = ∑ x ∈ cycSet (retPerm ρ S) a, retTime ρ S x := by
    simp [T, Finset.card_sigma]
  rw [← hcardT]; symm
  refine Finset.card_bij (fun p _ => (ρ ^ p.2.val) p.1.1) ?_ ?_ ?_
  · rintro ⟨x, j⟩ hp
    have hsc := (sameCycle_retPerm_iff ρ S a x).mp ((mem_cycSet _ _ _).mp (mem_sigma.mp hp).1)
    exact (mem_cycSet _ _ _).mpr (hsc.trans ⟨j.val, by rw [zpow_natCast]⟩)
  · rintro ⟨x₁, j₁⟩ _ ⟨x₂, j₂⟩ _ heq
    obtain ⟨_, _, hu⟩ := arc_partition ρ S ((ρ ^ j₁.val) x₁.1) ⟨x₁, ⟨j₁.val, by rw [zpow_natCast]⟩⟩
    exact (hu ⟨x₁, j₁⟩ rfl).trans (hu ⟨x₂, j₂⟩ heq.symm).symm
  · intro z hz
    have hsc := (mem_cycSet _ _ _).mp hz
    obtain ⟨p, hp, _⟩ := arc_partition ρ S z ⟨a, hsc⟩
    refine ⟨p, mem_sigma.mpr ⟨?_, mem_univ _⟩, hp⟩
    rw [mem_cycSet, sameCycle_retPerm_iff]
    exact hsc.trans ⟨-(p.2.val : ℤ), by
      rw [← hp, zpow_neg, zpow_natCast, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]⟩

lemma pairMom_mul_extend_meeting (π : Perm X) (S : Finset X) (σ : Perm S) (p q : ℕ) :
    (∑ C₁ ∈ (cycRep (π * extendPerm S σ)).filter (fun C => ¬ Disjoint C S),
     ∑ C₂ ∈ (cycRep (π * extendPerm S σ)).filter (fun C => ¬ Disjoint C S),
       if C₁ = C₂ then (0 : ℝ) else (C₁.card : ℝ) ^ p * (C₂.card : ℝ) ^ q) =
    ∑ D₁ ∈ cycRep (σ * retPerm π S), ∑ D₂ ∈ cycRep (σ * retPerm π S),
      if D₁ = D₂ then (0 : ℝ)
      else (∑ y ∈ D₁, (retTime π S y : ℝ)) ^ p * (∑ y ∈ D₂, (retTime π S y : ℝ)) ^ q := by
  let ρ := π * extendPerm S σ
  have hconj : σ.permCongr (retPerm π S * σ) = σ * retPerm π S := by
    ext z; simp [Perm.mul_apply]
  have hmem : ∀ (D : Finset S), D ∈ cycRep (σ * retPerm π S) →
      ∃ C ∈ (cycRep ρ).filter (fun C => ¬ Disjoint C S),
        C.card = ∑ y ∈ D, retTime π S y := by
    intro D hD
    obtain ⟨y₀, -, rfl⟩ := mem_image.mp hD
    refine ⟨cycSet ρ (σ⁻¹ y₀).1, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),
      Finset.not_disjoint_iff.mpr ⟨(σ⁻¹ y₀).1, (mem_cycSet _ _ _).mpr SameCycle.rfl, (σ⁻¹ y₀).2⟩⟩, ?_⟩
    rw [card_cycSet_eq_sum_retTime ρ S (σ⁻¹ y₀)]
    refine Finset.sum_bij (fun x _ => σ x) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      (fun x _ => retTime_mul_extend π S σ x)
    · intro x hx
      rw [mem_cycSet] at hx ⊢
      have := (sameCycle_conj σ (retPerm π S * σ) (σ⁻¹ y₀) x).mpr
        ((retPerm_mul_extend π S σ) ▸ hx)
      rw [hconj] at this
      simpa using this
    · intro y hy
      refine ⟨σ⁻¹ y, ?_, by simp⟩
      rw [mem_cycSet] at hy ⊢
      have h' : (σ.permCongr (retPerm π S * σ)).SameCycle (σ (σ⁻¹ y₀)) (σ (σ⁻¹ y)) := by
        rw [hconj]; simpa using hy
      exact (retPerm_mul_extend π S σ) ▸ (sameCycle_conj σ _ _ _).mp h'
  -- Exact bijection between cycles of ρ meeting S and cycles of σ * retPerm π S!
  let φ : Finset S → Finset X := fun D =>
    (D.image fun y => (σ⁻¹ y).1).biUnion fun x => cycSet ρ x
  have hbij : ∀ D ∈ cycRep (σ * retPerm π S),
      ∃ y₀ : S, D = cycSet (σ * retPerm π S) y₀ ∧ φ D = cycSet ρ (σ⁻¹ y₀).1 := by
    intro D hD
    obtain ⟨y₀, -, rfl⟩ := mem_image.mp hD
    refine ⟨y₀, rfl, ?_⟩
    ext z; simp only [φ, mem_biUnion, mem_image, mem_cycSet]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hsc⟩
      have h' : (σ.permCongr (retPerm π S * σ)).SameCycle (σ (σ⁻¹ y₀)) (σ (σ⁻¹ y)) := by
        rw [hconj]; simpa using hy
      have h1 : ρ.SameCycle (σ⁻¹ y₀).1 (σ⁻¹ y).1 := by
        rw [← sameCycle_retPerm_iff, retPerm_mul_extend]
        exact (sameCycle_conj σ _ _ _).mp h'
      exact h1.trans hsc
    · intro hsc
      exact ⟨(σ⁻¹ y₀).1, ⟨y₀, SameCycle.rfl, rfl⟩, hsc⟩
  have hcard : ∀ D ∈ cycRep (σ * retPerm π S), (φ D).card = ∑ y ∈ D, retTime π S y := by
    intro D hD
    obtain ⟨y₀, rfl, hφ⟩ := hbij D hD
    obtain ⟨C, hC, hCc⟩ := hmem _ hD
    rw [hφ, card_cycSet_eq_sum_retTime ρ S (σ⁻¹ y₀)]
    refine Finset.sum_bij (fun x _ => σ x) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      (fun x _ => retTime_mul_extend π S σ x)
    · intro x hx
      rw [mem_cycSet] at hx ⊢
      have := (sameCycle_conj σ (retPerm π S * σ) (σ⁻¹ y₀) x).mpr
        ((retPerm_mul_extend π S σ) ▸ hx)
      rw [hconj] at this; simpa using this
    · intro y hy
      refine ⟨σ⁻¹ y, ?_, by simp⟩
      rw [mem_cycSet] at hy ⊢
      have h' : (σ.permCongr (retPerm π S * σ)).SameCycle (σ (σ⁻¹ y₀)) (σ (σ⁻¹ y)) := by
        rw [hconj]; simpa using hy
      exact (retPerm_mul_extend π S σ) ▸ (sameCycle_conj σ _ _ _).mp h'
  have hinj : Set.InjOn φ (cycRep (σ * retPerm π S)) := by
    intro D₁ h1 D₂ h2 heq
    obtain ⟨y₁, rfl, hφ₁⟩ := hbij D₁ h1
    obtain ⟨y₂, rfl, hφ₂⟩ := hbij D₂ h2
    rw [hφ₁, hφ₂] at heq
    have hsc : ρ.SameCycle (σ⁻¹ y₁).1 (σ⁻¹ y₂).1 := by
      have : (σ⁻¹ y₂).1 ∈ cycSet ρ (σ⁻¹ y₁).1 := by rw [heq]; exact (mem_cycSet _ _ _).mpr SameCycle.rfl
      exact (mem_cycSet _ _ _).mp this
    rw [← sameCycle_retPerm_iff, retPerm_mul_extend] at hsc
    have := (sameCycle_conj σ (retPerm π S * σ) (σ⁻¹ y₁) (σ⁻¹ y₂)).mpr hsc
    rw [hconj] at this
    exact cycSet_eq_of_sameCycle (by simpa using this)
  have hmem_φ : ∀ D ∈ cycRep (σ * retPerm π S), φ D ∈ (cycRep ρ).filter (fun C => ¬ Disjoint C S) := by
    intro D hD; obtain ⟨y₀, rfl, hφ⟩ := hbij D hD
    rw [hφ]
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),
      Finset.not_disjoint_iff.mpr ⟨(σ⁻¹ y₀).1, (mem_cycSet _ _ _).mpr SameCycle.rfl, (σ⁻¹ y₀).2⟩⟩
  have hsurj : ∀ C ∈ (cycRep ρ).filter (fun C => ¬ Disjoint C S),
      ∃ D, ∃ _ : D ∈ cycRep (σ * retPerm π S), φ D = C := by
    intro C hC
    obtain ⟨hCr, hnd⟩ := mem_filter.mp hC
    obtain ⟨x, -, rfl⟩ := mem_image.mp hCr
    obtain ⟨y, hyC, hyS⟩ := Finset.not_disjoint_iff.mp hnd
    refine ⟨cycSet (σ * retPerm π S) (σ ⟨y, hyS⟩), mem_image_of_mem _ (mem_univ _), ?_⟩
    obtain ⟨w, hw, hφ⟩ := hbij _ (mem_image_of_mem (cycSet (σ * retPerm π S)) (mem_univ (σ ⟨y, hyS⟩)))
    rw [hφ]
    have hsc_w : (σ * retPerm π S).SameCycle (σ ⟨y, hyS⟩) w :=
      (mem_cycSet _ _ _).mp (by rw [hw]; exact (mem_cycSet _ _ _).mpr SameCycle.rfl)
    rw [← hconj] at hsc_w
    have hsc_ρ : ρ.SameCycle (⟨y, hyS⟩ : S).1 (σ⁻¹ w).1 := by
      rw [← sameCycle_retPerm_iff ρ S ⟨y, hyS⟩ (σ⁻¹ w), retPerm_mul_extend]
      exact (sameCycle_conj σ _ ⟨y, hyS⟩ (σ⁻¹ w)).mp (by simpa using hsc_w)
    exact (cycSet_eq_of_sameCycle hsc_ρ).symm.trans (cycSet_eq_of_sameCycle ((mem_cycSet ρ x y).mp hyC)).symm
  symm
  refine Finset.sum_bij (fun D _ => φ D) hmem_φ hinj hsurj fun D₁ hD₁ => ?_
  refine Finset.sum_bij (fun D _ => φ D) hmem_φ hinj hsurj fun D₂ hD₂ => ?_
  by_cases h : D₁ = D₂
  · simp [h]
  · have hne : φ D₁ ≠ φ D₂ := fun he => h (hinj hD₁ hD₂ he)
    rw [ite_eq_right h, ite_eq_right hne, hcard D₁ hD₁, hcard D₂ hD₂]
    push_cast; rfl

end FirstReturn

end FerroODCM
end
