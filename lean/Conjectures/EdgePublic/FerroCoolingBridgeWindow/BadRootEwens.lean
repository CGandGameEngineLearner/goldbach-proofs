import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs

/-
Elementary asymptotics for truncated Ewens(2) permutations with all cycles of length > M,
and the short-cycle/long-cycle fiber decomposition on Equiv.Perm (X l).
Proves ewensPSame M n -> 1/3 uniformly as M / n -> 0 and n -> infinity without complex analysis.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology
open scoped Classical

/-! ### Cycle counts, permutation conjugation, and invariant-subset gluing -/

def cycCountP {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ℕ :=
  (Finset.univ.image (fun x : α => Finset.univ.filter (fun y : α => σ.SameCycle x y))).card

lemma cycCountP_eq_cycCount {l : ℕ} (σ : Equiv.Perm (X l)) :
    cycCountP σ = cycCount σ := rfl

lemma perm_sameCycle_card {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    (Finset.univ.filter (fun y : α => σ.SameCycle x y)).card = Function.minimalPeriod σ x := by
  have h1 : Finset.univ.filter (fun y : α => σ.SameCycle x y) = Cooling.orbit σ x := by
    ext y
    simp [Cooling.mem_orbit]
  rw [h1]
  exact Cooling.orbit_card σ x

lemma perm_minimalPeriod_pos {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) : 0 < Function.minimalPeriod σ x := by
  rw [← perm_sameCycle_card]
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl σ x⟩⟩

lemma perm_minimalPeriod_le_card {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) : Function.minimalPeriod σ x ≤ Fintype.card α := by
  rw [← perm_sameCycle_card]
  exact Finset.card_le_univ _

lemma perm_minimalPeriod_of_sameCycle {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {x y : α} (h : σ.SameCycle x y) :
    Function.minimalPeriod σ x = Function.minimalPeriod σ y := by
  rw [← perm_sameCycle_card, ← perm_sameCycle_card]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hxz => h.symm.trans hxz, fun hyz => h.trans hyz⟩

lemma permCongr_pow_apply {α β : Type} (e : α ≃ β) (σ : Equiv.Perm α) (n : ℕ) (x : α) :
    ((e.permCongr σ) ^ n) (e x) = e ((σ ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      pow_succ', Equiv.Perm.mul_apply]

lemma permCongr_zpow_apply {α β : Type} (e : α ≃ β) (σ : Equiv.Perm α) (k : ℤ) (x : α) :
    ((e.permCongr σ) ^ k) (e x) = e ((σ ^ k) x) := by
  have hinv : (e.permCongr σ)⁻¹ = e.permCongr σ⁻¹ := by
    apply Equiv.ext; intro y; rfl
  cases k with
  | ofNat n => simpa using permCongr_pow_apply e σ n x
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, hinv]
    simpa [zpow_negSucc, ← inv_pow] using permCongr_pow_apply e σ⁻¹ (n + 1) x

lemma permCongr_sameCycle {α β : Type} (e : α ≃ β) (σ : Equiv.Perm α) (x y : α) :
    (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, e.injective ?_⟩
    rw [← permCongr_zpow_apply, hk]
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [permCongr_zpow_apply, hk]⟩

lemma permCongr_minimalPeriod {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) (x : α) :
    Function.minimalPeriod (e.permCongr σ) (e x) = Function.minimalPeriod σ x := by
  rw [← perm_sameCycle_card, ← perm_sameCycle_card]
  refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
  · intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 := (Finset.mem_filter.mp hy).2
    rw [← permCongr_sameCycle e]
    simpa using h1
  · intro y₁ _ y₂ _ h
    exact e.symm.injective h
  · intro y hy
    refine ⟨e y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (permCongr_sameCycle e σ x y).mpr
      (Finset.mem_filter.mp hy).2⟩, by simp⟩

lemma permCongr_cycCountP {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
    cycCountP (e.permCongr σ) = cycCountP σ := by
  unfold cycCountP
  refine Finset.card_bij (fun C _ => C.image e.symm) ?_ ?_ ?_
  · intro C hC
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hC
    refine Finset.mem_image.mpr ⟨e.symm y, Finset.mem_univ _, ?_⟩
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz
      refine ⟨e z, ?_, Equiv.symm_apply_apply e z⟩
      have hsc := (permCongr_sameCycle e σ (e.symm y) z).mpr hz
      simpa only [Equiv.apply_symm_apply] using hsc
    · rintro ⟨w, hw, rfl⟩
      have hsc := (permCongr_sameCycle e σ (e.symm y) (e.symm w)).mp
      exact hsc (by simpa only [Equiv.apply_symm_apply] using hw)
  · intro C₁ _ C₂ _ h
    ext y
    have hmem : e.symm y ∈ C₁.image e.symm ↔ e.symm y ∈ C₂.image e.symm := by rw [h]
    simp only [Finset.mem_image] at hmem
    constructor
    · intro hy
      obtain ⟨w, hw, hw'⟩ := hmem.mp ⟨y, hy, rfl⟩
      rwa [e.symm.injective hw'] at hw
    · intro hy
      obtain ⟨w, hw, hw'⟩ := hmem.mpr ⟨y, hy, rfl⟩
      rwa [e.symm.injective hw'] at hw
  · intro D hD
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD
    refine ⟨Finset.univ.filter (fun w => (e.permCongr σ).SameCycle (e x) w),
      Finset.mem_image.mpr ⟨e x, Finset.mem_univ _, rfl⟩, ?_⟩
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hsc := (permCongr_sameCycle e σ x (e.symm w)).mp
      exact hsc (by simpa only [Equiv.apply_symm_apply] using hw)
    · intro hz
      exact ⟨e z, (permCongr_sameCycle e σ x z).mpr hz, Equiv.symm_apply_apply e z⟩

/-- Glue permutations on a subset S and its complement into a permutation on α. -/
def gluePerm {α : Type} [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S}) :
    Equiv.Perm α where
  toFun x := if hx : x ∈ S then (τ₁ ⟨x, hx⟩).1 else (τ₂ ⟨x, hx⟩).1
  invFun x := if hx : x ∈ S then (τ₁.symm ⟨x, hx⟩).1 else (τ₂.symm ⟨x, hx⟩).1
  left_inv x := by
    by_cases hx : x ∈ S
    · simp [hx, (τ₁ ⟨x, hx⟩).2]
    · simp [hx, (τ₂ ⟨x, hx⟩).2]
  right_inv x := by
    by_cases hx : x ∈ S
    · simp [hx, (τ₁.symm ⟨x, hx⟩).2]
    · simp [hx, (τ₂.symm ⟨x, hx⟩).2]

lemma gluePerm_apply_mem {α : Type} [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S})
    {x : α} (hx : x ∈ S) :
    gluePerm S τ₁ τ₂ x = (τ₁ ⟨x, hx⟩).1 := by
  simp [gluePerm, hx]

lemma gluePerm_apply_notMem {α : Type} [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S})
    {x : α} (hx : x ∉ S) :
    gluePerm S τ₁ τ₂ x = (τ₂ ⟨x, hx⟩).1 := by
  simp [gluePerm, hx]

lemma gluePerm_pow_mem {α : Type} [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S})
    (n : ℕ) {x : α} (hx : x ∈ S) :
    ((gluePerm S τ₁ τ₂) ^ n) x = ((τ₁ ^ n) ⟨x, hx⟩).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, gluePerm_apply_mem S τ₁ τ₂ ((τ₁ ^ n) ⟨x, hx⟩).2,
      pow_succ', Equiv.Perm.mul_apply]

lemma gluePerm_pow_notMem {α : Type} [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S})
    (n : ℕ) {x : α} (hx : x ∉ S) :
    ((gluePerm S τ₁ τ₂) ^ n) x = ((τ₂ ^ n) ⟨x, hx⟩).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, gluePerm_apply_notMem S τ₁ τ₂ ((τ₂ ^ n) ⟨x, hx⟩).2,
      pow_succ', Equiv.Perm.mul_apply]

lemma gluePerm_inv {α : Type} [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S}) :
    (gluePerm S τ₁ τ₂)⁻¹ = gluePerm S τ₁⁻¹ τ₂⁻¹ := by
  ext x
  by_cases hx : x ∈ S <;> simp [gluePerm, hx, Equiv.Perm.inv_def]

lemma gluePerm_zpow_mem {α : Type} [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S})
    (k : ℤ) {x : α} (hx : x ∈ S) :
    ((gluePerm S τ₁ τ₂) ^ k) x = ((τ₁ ^ k) ⟨x, hx⟩).1 := by
  cases k with
  | ofNat n => simpa using gluePerm_pow_mem S τ₁ τ₂ n hx
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, gluePerm_inv]
    simpa [zpow_negSucc, ← inv_pow] using gluePerm_pow_mem S τ₁⁻¹ τ₂⁻¹ (n + 1) hx

lemma gluePerm_zpow_notMem {α : Type} [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S})
    (k : ℤ) {x : α} (hx : x ∉ S) :
    ((gluePerm S τ₁ τ₂) ^ k) x = ((τ₂ ^ k) ⟨x, hx⟩).1 := by
  cases k with
  | ofNat n => simpa using gluePerm_pow_notMem S τ₁ τ₂ n hx
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, gluePerm_inv]
    simpa [zpow_negSucc, ← inv_pow] using gluePerm_pow_notMem S τ₁⁻¹ τ₂⁻¹ (n + 1) hx

lemma gluePerm_not_sameCycle_cross {α : Type} [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S})
    {x y : α} (hx : x ∈ S) (hy : y ∉ S) :
    ¬ (gluePerm S τ₁ τ₂).SameCycle x y := by
  rintro ⟨k, hk⟩
  rw [gluePerm_zpow_mem S τ₁ τ₂ k hx] at hk
  exact hy (hk ▸ ((τ₁ ^ k) ⟨x, hx⟩).2)

lemma gluePerm_sameCycle_mem {α : Type} [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S})
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    (gluePerm S τ₁ τ₂).SameCycle x y ↔ τ₁.SameCycle ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Subtype.ext ?_⟩
    rw [← gluePerm_zpow_mem S τ₁ τ₂ k hx, hk]
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [gluePerm_zpow_mem S τ₁ τ₂ k hx, hk]⟩

lemma gluePerm_sameCycle_notMem {α : Type} [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S})
    {x y : α} (hx : x ∉ S) (hy : y ∉ S) :
    (gluePerm S τ₁ τ₂).SameCycle x y ↔ τ₂.SameCycle ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Subtype.ext ?_⟩
    rw [← gluePerm_zpow_notMem S τ₁ τ₂ k hx, hk]
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [gluePerm_zpow_notMem S τ₁ τ₂ k hx, hk]⟩

lemma gluePerm_minimalPeriod_mem {α : Type} [Fintype α] [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S})
    {x : α} (hx : x ∈ S) :
    Function.minimalPeriod (gluePerm S τ₁ τ₂) x = Function.minimalPeriod τ₁ ⟨x, hx⟩ := by
  rw [← perm_sameCycle_card, ← perm_sameCycle_card]
  refine Finset.card_bij (fun y hy => ⟨y, by
    by_contra hy'
    exact gluePerm_not_sameCycle_cross S τ₁ τ₂ hx hy' (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_
  · intro y hy
    have hsc := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (gluePerm_sameCycle_mem S τ₁ τ₂ hx _).mp hsc
  · intro y₁ _ y₂ _ h
    exact congrArg Subtype.val h
  · intro y hy
    refine ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (gluePerm_sameCycle_mem S τ₁ τ₂ hx y.2).mpr (Finset.mem_filter.mp hy).2⟩, Subtype.ext rfl⟩

lemma gluePerm_minimalPeriod_notMem {α : Type} [Fintype α] [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S})
    {x : α} (hx : x ∉ S) :
    Function.minimalPeriod (gluePerm S τ₁ τ₂) x = Function.minimalPeriod τ₂ ⟨x, hx⟩ := by
  rw [← perm_sameCycle_card, ← perm_sameCycle_card]
  refine Finset.card_bij (fun y hy => ⟨y, by
    intro hy'
    exact gluePerm_not_sameCycle_cross S τ₁ τ₂ hy' hx (Finset.mem_filter.mp hy).2.symm⟩) ?_ ?_ ?_
  · intro y hy
    have hsc := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (gluePerm_sameCycle_notMem S τ₁ τ₂ hx _).mp hsc
  · intro y₁ _ y₂ _ h
    exact congrArg Subtype.val h
  · intro y hy
    refine ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (gluePerm_sameCycle_notMem S τ₁ τ₂ hx y.2).mpr (Finset.mem_filter.mp hy).2⟩, Subtype.ext rfl⟩

lemma gluePerm_cycCountP {α : Type} [Fintype α] [DecidableEq α] (S : Finset α)
    (τ₁ : Equiv.Perm {x : α // x ∈ S}) (τ₂ : Equiv.Perm {x : α // x ∉ S}) :
    cycCountP (gluePerm S τ₁ τ₂) = cycCountP τ₁ + cycCountP τ₂ := by
  let σ := gluePerm S τ₁ τ₂
  let orb : α → Finset α := fun x => Finset.univ.filter (fun y => σ.SameCycle x y)
  let O1 := S.image orb
  let O2 := Sᶜ.image orb
  have hunion : Finset.univ.image orb = O1 ∪ O2 := by
    rw [← Finset.image_union, Finset.union_compl]
  have hdisj : Disjoint O1 O2 := by
    rw [Finset.disjoint_left]
    intro C hC1 hC2
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨y, hySc, hEq⟩ := Finset.mem_image.mp hC2
    have hyS : y ∈ orb x := by
      rw [← hEq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl σ y⟩
    exact gluePerm_not_sameCycle_cross S τ₁ τ₂ hxS (Finset.mem_compl.mp hySc)
      (Finset.mem_filter.mp hyS).2
  have hcard1 : O1.card = cycCountP τ₁ := by
    unfold cycCountP
    refine Finset.card_bij (fun C _ => Finset.univ.filter (fun y : {x // x ∈ S} => y.1 ∈ C)) ?_ ?_ ?_
    · intro C hC
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hC
      refine Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_univ _, ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, orb]
      exact (gluePerm_sameCycle_mem S τ₁ τ₂ hxS y.2).symm
    · intro C₁ hC₁ C₂ hC₂ h
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hC₂
      ext z
      by_cases hz : z ∈ S
      · have hmem : (⟨z, hz⟩ : {x // x ∈ S}) ∈ Finset.univ.filter (fun y : {x // x ∈ S} => y.1 ∈ orb x₁) ↔
            (⟨z, hz⟩ : {x // x ∈ S}) ∈ Finset.univ.filter (fun y : {x // x ∈ S} => y.1 ∈ orb x₂) := by
          rw [h]
        simpa using hmem
      · simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h1 => absurd h1 (gluePerm_not_sameCycle_cross S τ₁ τ₂ hx₁ hz),
          fun h2 => absurd h2 (gluePerm_not_sameCycle_cross S τ₁ τ₂ hx₂ hz)⟩
    · intro D hD
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD
      refine ⟨orb x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩, ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, orb]
      exact gluePerm_sameCycle_mem S τ₁ τ₂ x.2 y.2
  have hcard2 : O2.card = cycCountP τ₂ := by
    unfold cycCountP
    refine Finset.card_bij (fun C _ => Finset.univ.filter (fun y : {x // x ∉ S} => y.1 ∈ C)) ?_ ?_ ?_
    · intro C hC
      obtain ⟨x, hxSc, rfl⟩ := Finset.mem_image.mp hC
      have hx : x ∉ S := Finset.mem_compl.mp hxSc
      refine Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, orb]
      exact (gluePerm_sameCycle_notMem S τ₁ τ₂ hx y.2).symm
    · intro C₁ hC₁ C₂ hC₂ h
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hC₂
      have hx₁' : x₁ ∉ S := Finset.mem_compl.mp hx₁
      have hx₂' : x₂ ∉ S := Finset.mem_compl.mp hx₂
      ext z
      by_cases hz : z ∈ S
      · simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h1 => absurd h1.symm (gluePerm_not_sameCycle_cross S τ₁ τ₂ hz hx₁'),
          fun h2 => absurd h2.symm (gluePerm_not_sameCycle_cross S τ₁ τ₂ hz hx₂')⟩
      · have hmem : (⟨z, hz⟩ : {x // x ∉ S}) ∈ Finset.univ.filter (fun y : {x // x ∉ S} => y.1 ∈ orb x₁) ↔
            (⟨z, hz⟩ : {x // x ∉ S}) ∈ Finset.univ.filter (fun y : {x // x ∉ S} => y.1 ∈ orb x₂) := by
          rw [h]
        simpa using hmem
    · intro D hD
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD
      refine ⟨orb x.1, Finset.mem_image.mpr ⟨x.1, Finset.mem_compl.mpr x.2, rfl⟩, ?_⟩
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, orb]
      exact gluePerm_sameCycle_notMem S τ₁ τ₂ x.2 y.2
  change (Finset.univ.image orb).card = _
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]

/-! ### Truncated Ewens(2) partition numbers a(M, n) and recurrence -/

def longPermSet (M n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ x : Fin n, M < Function.minimalPeriod σ x)

def ewensA (M n : ℕ) : ℝ :=
  (1 / (n.factorial : ℝ)) * ∑ σ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP σ)

lemma ewensA_nonneg (M n : ℕ) : 0 ≤ ewensA M n := by
  unfold ewensA
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

lemma ewensA_zero (M : ℕ) : ewensA M 0 = 1 := by
  unfold ewensA longPermSet
  have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 0) =>
      ∀ x : Fin 0, M < Function.minimalPeriod σ x)) = Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro x
    exact Fin.elim0 x
  rw [hcard]
  have h1 : ∀ σ : Equiv.Perm (Fin 0), cycCountP σ = 0 := by
    intro σ
    unfold cycCountP
    simp
  simp [h1]

lemma ewensA_eq_zero_of_le (M n : ℕ) (hn : 1 ≤ n) (hle : n ≤ M) : ewensA M n = 0 := by
  unfold ewensA longPermSet
  have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ∀ x : Fin n, M < Function.minimalPeriod σ x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro σ _ h
    have h1 := h ⟨0, by omega⟩
    have h2 := perm_minimalPeriod_le_card σ ⟨0, by omega⟩
    rw [Fintype.card_fin] at h2
    omega
  rw [hemp, Finset.sum_empty, mul_zero]

/-- Standard cyclic shift on Fin k for k > 0. -/
def shiftFin (k : ℕ) (hk : 0 < k) : Equiv.Perm (Fin k) where
  toFun i := ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
  invFun i := ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hi : i.val < k := i.isLt
    by_cases h : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + k - 1 = i.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.val + 1 = k := by omega
      rw [heq, Nat.mod_self, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hi : i.val < k := i.isLt
    by_cases h : i.val = 0
    · have h1 : (0 + k - 1) % k = k - 1 := by
        rw [show 0 + k - 1 = k - 1 by omega]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h, h1, show k - 1 + 1 = k by omega, Nat.mod_self]
    · have h1 : (i.val + k - 1) % k = i.val - 1 := by
        rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

lemma shiftFin_pow (k : ℕ) (hk : 0 < k) (j : ℕ) (i : Fin k) :
    ((shiftFin k hk ^ j) i).val = (i.val + j) % k := by
  induction j with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((shiftFin k hk ^ j) i).val + 1) % k = _
    rw [ih, Nat.mod_add_mod, add_assoc]

lemma shiftFin_sameCycle_all (k : ℕ) (hk : 0 < k) (i j : Fin k) :
    (shiftFin k hk).SameCycle i j := by
  refine ⟨((j.val + k - i.val : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast]
  apply Fin.ext
  rw [shiftFin_pow]
  have hi : i.val < k := i.isLt
  have hj : j.val < k := j.isLt
  rw [show i.val + (j.val + k - i.val) = j.val + k by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hj]

lemma shiftFin_minimalPeriod (k : ℕ) (hk : 0 < k) (i : Fin k) :
    Function.minimalPeriod (shiftFin k hk) i = k := by
  rw [← perm_sameCycle_card]
  have h1 : Finset.univ.filter (fun j : Fin k => (shiftFin k hk).SameCycle i j) = Finset.univ := by
    ext j
    simp [shiftFin_sameCycle_all k hk i j]
  rw [h1, Finset.card_univ, Fintype.card_fin]

lemma shiftFin_cycCountP (k : ℕ) (hk : 0 < k) :
    cycCountP (shiftFin k hk) = 1 := by
  unfold cycCountP
  have h1 : (Finset.univ.image (fun i : Fin k =>
      Finset.univ.filter (fun j : Fin k => (shiftFin k hk).SameCycle i j))) = {Finset.univ} := by
    ext C
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      ext j
      simp [shiftFin_sameCycle_all k hk i j]
    · rintro rfl
      refine ⟨⟨0, hk⟩, ?_⟩
      ext j
      simp [shiftFin_sameCycle_all k hk ⟨0, hk⟩ j]
  rw [h1, Finset.card_singleton]

/-- Master cycle-of-zero bijection: weighted sum over permutations in longPermSet M n
whose 0-cycle has length k. -/
lemma ewens_cycle_len_sum (M n k : ℕ) (hn : 0 < n) (hk1 : M < k) (hk2 : k ≤ n) :
    (∑ σ ∈ (longPermSet M n).filter
        (fun σ : Equiv.Perm (Fin n) => Function.minimalPeriod (⇑σ) ⟨0, hn⟩ = k),
      (2 : ℝ) ^ (cycCountP σ)) =
    2 * ((n - 1).factorial : ℝ) * ewensA M (n - k) := by
  have hk : 0 < k := by omega
  let x0 : Fin n := ⟨0, hn⟩
  let Emb := {u : Fin k ↪ Fin n // u ⟨0, hk⟩ = x0}
  let Su : Emb → Finset (Fin n) := fun u => Finset.univ.image u.1
  let eu : ∀ u : Emb, Fin k ≃ {z : Fin n // z ∈ Su u} := fun u =>
    Equiv.ofBijective (fun j => ⟨u.1 j, Finset.mem_image_of_mem u.1 (Finset.mem_univ j)⟩)
      ⟨fun j₁ j₂ h => u.1.injective (congrArg Subtype.val h),
       fun ⟨z, hz⟩ => by
         obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
         exact ⟨j, rfl⟩⟩
  let cycU : ∀ u : Emb, Equiv.Perm {z : Fin n // z ∈ Su u} := fun u =>
    (eu u).permCongr (shiftFin k hk)
  let Tset : ∀ u : Emb, Finset (Equiv.Perm {z : Fin n // z ∉ Su u}) := fun u =>
    Finset.univ.filter (fun τ : Equiv.Perm {z : Fin n // z ∉ Su u} =>
      ∀ z, M < Function.minimalPeriod (⇑τ) z)
  let LHS : Finset (Equiv.Perm (Fin n)) :=
    (longPermSet M n).filter (fun σ : Equiv.Perm (Fin n) => Function.minimalPeriod (⇑σ) x0 = k)
  let RHS := (Finset.univ : Finset Emb).sigma Tset
  have hmem_x0 : ∀ u : Emb, x0 ∈ Su u := fun u =>
    Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, u.2⟩
  have heu_apply : ∀ (u : Emb) (j : Fin k), (eu u j).1 = u.1 j := fun _ _ => rfl
  have hcyc_pow : ∀ (u : Emb) (j : ℕ),
      (((cycU u) ^ j) ⟨x0, hmem_x0 u⟩).1 = u.1 ⟨j % k, Nat.mod_lt _ hk⟩ := by
    intro u j
    have hx0_eq : (⟨x0, hmem_x0 u⟩ : {z : Fin n // z ∈ Su u}) = eu u ⟨0, hk⟩ :=
      Subtype.ext u.2.symm
    rw [hx0_eq, permCongr_pow_apply, heu_apply]
    congr 1
    apply Fin.ext
    simpa using shiftFin_pow k hk j ⟨0, hk⟩
  let build : (p : Σ u : Emb, Equiv.Perm {z : Fin n // z ∉ Su u}) → Equiv.Perm (Fin n) :=
    fun p => gluePerm (Su p.1) (cycU p.1) p.2
  have hbuild_mem : ∀ p ∈ RHS, build p ∈ LHS := by
    intro p hp
    obtain ⟨_, hτ⟩ := Finset.mem_sigma.mp hp
    have hτ' : ∀ z, M < Function.minimalPeriod (⇑p.2) z := (Finset.mem_filter.mp hτ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro z
      by_cases hz : z ∈ Su p.1
      · rw [gluePerm_minimalPeriod_mem (Su p.1) (cycU p.1) p.2 hz]
        have hper : Function.minimalPeriod (⇑(cycU p.1)) ⟨z, hz⟩ = k := by
          have hz' : (⟨z, hz⟩ : {y // y ∈ Su p.1}) = eu p.1 ((eu p.1).symm ⟨z, hz⟩) := by simp
          rw [hz', permCongr_minimalPeriod, shiftFin_minimalPeriod]
        omega
      · rw [gluePerm_minimalPeriod_notMem (Su p.1) (cycU p.1) p.2 hz]
        exact hτ' ⟨z, hz⟩
    · rw [gluePerm_minimalPeriod_mem (Su p.1) (cycU p.1) p.2 (hmem_x0 p.1)]
      have hx0_eq : (⟨x0, hmem_x0 p.1⟩ : {y // y ∈ Su p.1}) = eu p.1 ⟨0, hk⟩ :=
        Subtype.ext p.1.2.symm
      rw [hx0_eq, permCongr_minimalPeriod, shiftFin_minimalPeriod]
  have hbuild_inj : ∀ p₁ ∈ RHS, ∀ p₂ ∈ RHS, build p₁ = build p₂ → p₁ = p₂ := by
    intro p₁ _ p₂ _ heq
    have hu_eq : p₁.1 = p₂.1 := by
      apply Subtype.ext
      apply Function.Embedding.ext
      intro j
      have h1 := gluePerm_pow_mem (Su p₁.1) (cycU p₁.1) p₁.2 j.val (hmem_x0 p₁.1)
      have h2 := gluePerm_pow_mem (Su p₂.1) (cycU p₂.1) p₂.2 j.val (hmem_x0 p₂.1)
      have hpow : (build p₁ ^ j.val) x0 = (build p₂ ^ j.val) x0 := by rw [heq]
      change ((gluePerm (Su p₁.1) (cycU p₁.1) p₁.2) ^ j.val) x0 =
        ((gluePerm (Su p₂.1) (cycU p₂.1) p₂.2) ^ j.val) x0 at hpow
      rw [h1, h2, hcyc_pow, hcyc_pow] at hpow
      simpa [Nat.mod_eq_of_lt j.isLt] using hpow
    cases p₁ with | mk u₁ τ₁ =>
    cases p₂ with | mk u₂ τ₂ =>
    dsimp only at hu_eq
    subst hu_eq
    congr 1
    apply Equiv.ext
    rintro ⟨z, hz⟩
    apply Subtype.ext
    have h1 := congrArg (fun (f : Equiv.Perm (Fin n)) => f z) heq
    dsimp only [build] at h1
    rwa [gluePerm_apply_notMem (Su u₁) (cycU u₁) τ₁ hz,
      gluePerm_apply_notMem (Su u₁) (cycU u₁) τ₂ hz] at h1
  have hbuild_surj : ∀ σ ∈ LHS, ∃ p ∈ RHS, build p = σ := by
    intro σ hσ
    obtain ⟨hσ_long, hσ_per⟩ := Finset.mem_filter.mp hσ
    have hσ_gt : ∀ z : Fin n, M < Function.minimalPeriod (⇑σ) z := (Finset.mem_filter.mp hσ_long).2
    have hu_inj : Function.Injective (fun j : Fin k => (σ ^ j.val) x0) := by
      intro j₁ j₂ hj
      dsimp only at hj
      by_contra hne
      have hlt_case : ∀ a b : Fin k, (σ ^ a.val) x0 = (σ ^ b.val) x0 → a.val < b.val → False := by
        intro a b hab hlt
        have hdiff : (σ ^ (b.val - a.val)) x0 = x0 := by
          have h1 : (σ ^ a.val) ((σ ^ (b.val - a.val)) x0) = (σ ^ a.val) x0 := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega), hab.symm]
          exact (σ ^ a.val).injective h1
        have hper_pt : Function.IsPeriodicPt (⇑σ) (b.val - a.val) x0 := by
          change (⇑σ)^[b.val - a.val] x0 = x0
          rwa [← Equiv.Perm.coe_pow]
        have hdvd : Function.minimalPeriod (⇑σ) x0 ∣ b.val - a.val :=
          hper_pt.minimalPeriod_dvd
        rw [hσ_per] at hdvd
        have hle : k ≤ b.val - a.val := Nat.le_of_dvd (by omega) hdvd
        have h2 := b.isLt
        omega
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · exact hlt_case j₁ j₂ hj hlt
      · exact hne (Fin.ext heq)
      · exact hlt_case j₂ j₁ hj.symm hgt
    let u : Emb := ⟨⟨fun j : Fin k => (σ ^ j.val) x0, hu_inj⟩, by simp⟩
    have hSu_orb : Su u = Finset.univ.filter (fun y => σ.SameCycle x0 y) := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(j.val : ℤ), by simp [u]⟩⟩
      · rw [perm_sameCycle_card, hσ_per, Finset.card_image_of_injective _ u.1.injective,
          Finset.card_univ, Fintype.card_fin]
    have hSu_inv : ∀ z : Fin n, σ z ∈ Su u ↔ z ∈ Su u := by
      intro z
      rw [hSu_orb, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact ⟨fun h => h.trans (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩),
        fun h => h.trans ⟨1, by simp⟩⟩
    let τ : Equiv.Perm {z : Fin n // z ∉ Su u} :=
      Equiv.Perm.subtypePerm σ fun z => not_congr (hSu_inv z)
    have hbuild_eq : build ⟨u, τ⟩ = σ := by
      apply Equiv.ext
      intro z
      by_cases hz : z ∈ Su u
      · rw [show build ⟨u, τ⟩ z = (cycU u ⟨z, hz⟩).1 from gluePerm_apply_mem (Su u) (cycU u) τ hz]
        obtain ⟨j, _, hjz⟩ := Finset.mem_image.mp hz
        have hzj : (⟨z, hz⟩ : {y // y ∈ Su u}) = eu u j := Subtype.ext hjz.symm
        rw [hzj, show cycU u (eu u j) = eu u (shiftFin k hk j) by simp [cycU], heu_apply]
        rw [← hjz]
        change (σ ^ ((j.val + 1) % k)) x0 = σ ((σ ^ j.val) x0)
        by_cases hj1 : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hj1, pow_succ', Equiv.Perm.mul_apply]
        · have heqk : j.val + 1 = k := by have := j.isLt; omega
          rw [heqk, Nat.mod_self, pow_zero, Equiv.Perm.one_apply]
          have hper : (σ ^ k) x0 = x0 := by
            rw [← hσ_per, Equiv.Perm.coe_pow]
            exact Function.iterate_minimalPeriod (f := ⇑σ) (x := x0)
          conv_lhs => rw [← hper, ← heqk, pow_succ', Equiv.Perm.mul_apply]
      · rw [show build ⟨u, τ⟩ z = (τ ⟨z, hz⟩).1 from gluePerm_apply_notMem (Su u) (cycU u) τ hz]
        rfl
    have hτ_mem : τ ∈ Tset u := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z => ?_⟩
      have hper : Function.minimalPeriod (⇑σ) z.1 = Function.minimalPeriod (⇑τ) z := by
        rw [← hbuild_eq]
        exact gluePerm_minimalPeriod_notMem (Su u) (cycU u) τ z.2
      rw [← hper]
      exact hσ_gt z.1
    exact ⟨⟨u, τ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hτ_mem⟩, hbuild_eq⟩
  have hbij : (∑ σ ∈ LHS, (2 : ℝ) ^ (cycCountP σ)) =
      ∑ p ∈ RHS, (2 : ℝ) ^ (cycCountP (build p)) := by
    symm
    refine Finset.sum_nbij (fun p => build p) hbuild_mem ?_ ?_ (fun _ _ => rfl)
    · intro p₁ hp₁ p₂ hp₂ h
      exact hbuild_inj p₁ hp₁ p₂ hp₂ h
    · intro σ hσ
      obtain ⟨p, hp, rfl⟩ := hbuild_surj σ hσ
      exact ⟨p, hp, rfl⟩
  rw [hbij, Finset.sum_sigma]
  have hinner : ∀ u : Emb,
      (∑ τ ∈ Tset u, (2 : ℝ) ^ (cycCountP (build ⟨u, τ⟩))) =
      2 * ((n - k).factorial : ℝ) * ewensA M (n - k) := by
    intro u
    have hcyc : ∀ τ : Equiv.Perm {z : Fin n // z ∉ Su u},
        (2 : ℝ) ^ (cycCountP (build ⟨u, τ⟩)) = 2 * (2 : ℝ) ^ (cycCountP τ) := by
      intro τ
      change (2 : ℝ) ^ (cycCountP (gluePerm (Su u) (cycU u) τ)) = _
      rw [gluePerm_cycCountP, permCongr_cycCountP, shiftFin_cycCountP, pow_add, pow_one]
    simp_rw [hcyc, ← Finset.mul_sum]
    have hcard_compl : Fintype.card {z : Fin n // z ∉ Su u} = n - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have hcardS : (Su u).card = k := by
        rw [Finset.card_image_of_injective _ u.1.injective, Finset.card_univ, Fintype.card_fin]
      rw [Fintype.card_coe, hcardS]
    let eC : {z : Fin n // z ∉ Su u} ≃ Fin (n - k) :=
      (Fintype.equivFin _).trans (finCongr hcard_compl)
    have htr : (∑ τ ∈ Tset u, (2 : ℝ) ^ (cycCountP τ)) =
        ∑ τ' ∈ longPermSet M (n - k), (2 : ℝ) ^ (cycCountP τ') := by
      refine Finset.sum_nbij (fun τ => eC.permCongr τ) ?_ ?_ ?_ ?_
      · intro τ hτ
        have hτ' := (Finset.mem_filter.mp hτ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y => ?_⟩
        rw [← Equiv.apply_symm_apply eC y, permCongr_minimalPeriod]
        exact hτ' (eC.symm y)
      · intro τ₁ _ τ₂ _ h
        exact eC.permCongr.injective h
      · intro τ' hτ'
        have hτ'' := (Finset.mem_filter.mp hτ').2
        refine ⟨eC.symm.permCongr τ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z => ?_⟩, ?_⟩
        · rw [← Equiv.symm_apply_apply eC z, permCongr_minimalPeriod]
          exact hτ'' (eC z)
        · apply Equiv.ext; intro y; simp
      · intro τ _
        rw [permCongr_cycCountP]
    rw [htr]
    unfold ewensA
    have hfac : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_Emb : Fintype.card Emb = (n - 1).descFactorial (k - 1) := by
    let eqv : Emb ≃ (Fin (k - 1) ↪ {y : Fin n // y ≠ x0}) :=
      { toFun := fun u =>
          ⟨fun j => ⟨u.1 ⟨j.val + 1, by omega⟩, fun h => by
            have hinj := u.1.injective (h.trans u.2.symm)
            have hval := congrArg Fin.val hinj
            dsimp only at hval
            omega⟩,
           fun j₁ j₂ h => by
            have hinj := u.1.injective (congrArg Subtype.val h)
            have hval := congrArg Fin.val hinj
            apply Fin.ext; dsimp only at hval; omega⟩
        invFun := fun v =>
          ⟨⟨fun j => if hj : j.val = 0 then x0 else (v ⟨j.val - 1, by omega⟩).1,
            fun j₁ j₂ h => by
              by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0
              · apply Fin.ext; omega
              · simp only [h1, h2, dite_true, dite_false] at h
                exact absurd h.symm (v ⟨j₂.val - 1, by omega⟩).2
              · simp only [h1, h2, dite_true, dite_false] at h
                exact absurd h (v ⟨j₁.val - 1, by omega⟩).2
              · simp only [h1, h2, dite_false] at h
                have hv := v.injective (Subtype.ext h)
                have hval := congrArg Fin.val hv
                apply Fin.ext; dsimp only at hval; omega⟩,
           by simp⟩
        left_inv := fun u => by
          apply Subtype.ext
          apply Function.Embedding.ext
          intro j
          by_cases hj : j.val = 0
          · have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
            subst hj0
            simp [u.2]
          · simp only [Function.Embedding.coeFn_mk, hj, dite_false]
            change u.1 ⟨j.val - 1 + 1, _⟩ = u.1 j
            congr 1
            apply Fin.ext
            dsimp only
            omega
        right_inv := fun v => by
          apply Function.Embedding.ext
          intro j
          apply Subtype.ext
          simp }
    rw [Fintype.card_congr eqv, Fintype.card_embedding_eq, Fintype.card_fin]
    have hcard_ne : Fintype.card {y : Fin n // y ≠ x0} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card {y : Fin n // y = x0} = 1 := Fintype.card_unique
      rw [h1]
    rw [hcard_ne]
  rw [hcard_Emb]
  have hfac_id : ((n - 1).descFactorial (k - 1)) * (n - k).factorial = (n - 1).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have hsub : (n - 1) - (k - 1) = n - k := by omega
    rw [← hsub, mul_comm (k - 1).factorial, Nat.choose_mul_factorial_mul_factorial (by omega)]
  have hfac_real : (((n - 1).descFactorial (k - 1) : ℕ) : ℝ) * ((n - k).factorial : ℝ) =
      ((n - 1).factorial : ℝ) := by exact_mod_cast hfac_id
  calc (((n - 1).descFactorial (k - 1) : ℕ) : ℝ) * (2 * ((n - k).factorial : ℝ) * ewensA M (n - k))
      = 2 * ((((n - 1).descFactorial (k - 1) : ℕ) : ℝ) * ((n - k).factorial : ℝ)) * ewensA M (n - k) := by ring
    _ = 2 * ((n - 1).factorial : ℝ) * ewensA M (n - k) := by rw [hfac_real]

lemma ewensA_recurrence (M n : ℕ) (hn : 0 < n) :
    (n : ℝ) * ewensA M n = 2 * ∑ j ∈ Finset.range (n - M), ewensA M j := by
  let x0 : Fin n := ⟨0, hn⟩
  have hpart : (∑ σ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP σ)) =
      ∑ k ∈ Finset.Icc (M + 1) n,
        ∑ σ ∈ (longPermSet M n).filter
            (fun σ : Equiv.Perm (Fin n) => Function.minimalPeriod (⇑σ) x0 = k),
          (2 : ℝ) ^ (cycCountP σ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun σ : Equiv.Perm (Fin n) => Function.minimalPeriod (⇑σ) x0)
      (t := Finset.Icc (M + 1) n)]
    intro σ hσ
    have hgt := (Finset.mem_filter.mp hσ).2 x0
    have hle := perm_minimalPeriod_le_card σ x0
    rw [Fintype.card_fin] at hle
    exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  have hsum_val : (∑ σ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP σ)) =
      2 * ((n - 1).factorial : ℝ) * ∑ j ∈ Finset.range (n - M), ewensA M j := by
    rw [hpart]
    have hterm : ∀ k ∈ Finset.Icc (M + 1) n,
        (∑ σ ∈ (longPermSet M n).filter
            (fun σ : Equiv.Perm (Fin n) => Function.minimalPeriod (⇑σ) x0 = k),
          (2 : ℝ) ^ (cycCountP σ)) =
        2 * ((n - 1).factorial : ℝ) * ewensA M (n - k) := fun k hk =>
      ewens_cycle_len_sum M n k hn (by have := (Finset.mem_Icc.mp hk).1; omega)
        (Finset.mem_Icc.mp hk).2
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij (fun k => n - k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      have h1 := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := Finset.mem_Icc.mp hk₁
      have h2 := Finset.mem_Icc.mp hk₂
      dsimp only at h
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only
      omega
  conv_lhs => unfold ewensA
  rw [hsum_val]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn.ne').symm
  rw [hfac]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hf0 : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn0, hf0]

lemma ewensA_diff (M n : ℕ) (hMn : M + 1 ≤ n) :
    (n : ℝ) * ewensA M n - ((n - 1 : ℕ) : ℝ) * ewensA M (n - 1) =
      2 * ewensA M (n - M - 1) := by
  have hn : 0 < n := by omega
  rw [ewensA_recurrence M n hn]
  by_cases hn1 : n = 1
  · subst hn1
    have hM0 : M = 0 := by omega
    subst hM0
    simp [ewensA_zero]
  · have hnm1 : 0 < n - 1 := by omega
    rw [ewensA_recurrence M (n - 1) hnm1]
    have hsub : n - M = (n - 1 - M) + 1 := by omega
    have hidx : n - 1 - M = n - M - 1 := by omega
    conv_lhs => rw [hsub, Finset.sum_range_succ]
    rw [hidx]
    ring

/-! ### Convex-combination normalization c(M, n) = a(M, n) / (n + 2*M + 1) -/

def ewensC (M n : ℕ) : ℝ :=
  ewensA M n / ((n + 2 * M + 1 : ℕ) : ℝ)

lemma ewensC_nonneg (M n : ℕ) : 0 ≤ ewensC M n :=
  div_nonneg (ewensA_nonneg M n) (by positivity)

lemma ewensA_eq_mul_ewensC (M n : ℕ) :
    ewensA M n = ((n + 2 * M + 1 : ℕ) : ℝ) * ewensC M n := by
  unfold ewensC
  have hpos : ((n + 2 * M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

lemma ewensC_convex (M n : ℕ) (hMn : M + 1 ≤ n) :
    let α := (2 * ((n + M : ℕ) : ℝ)) / ((n : ℝ) * ((n + 2 * M + 1 : ℕ) : ℝ))
    0 < α ∧ α ≤ 1 ∧ α ≤ 2 / (n : ℝ) ∧
      ewensC M n = (1 - α) * ewensC M (n - 1) + α * ewensC M (n - M - 1) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm_pos : (0 : ℝ) < ((n + M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2m_pos : (0 : ℝ) < ((n + 2 * M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n + 2 * M + 1 : ℕ) : ℝ) := mul_pos hn_pos hn2m_pos
  have hα_pos : 0 < (2 * ((n + M : ℕ) : ℝ)) / ((n : ℝ) * ((n + 2 * M + 1 : ℕ) : ℝ)) :=
    div_pos (mul_pos (by norm_num) hnm_pos) hden_pos
  have hα_le1 : (2 * ((n + M : ℕ) : ℝ)) / ((n : ℝ) * ((n + 2 * M + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one hden_pos]
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    push_cast
    nlinarith
  have hα_le2n : (2 * ((n + M : ℕ) : ℝ)) / ((n : ℝ) * ((n + 2 * M + 1 : ℕ) : ℝ)) ≤ 2 / (n : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hn_pos]
    push_cast
    nlinarith
  refine ⟨hα_pos, hα_le1, hα_le2n, ?_⟩
  have hdiff := ewensA_diff M n hMn
  rw [ewensA_eq_mul_ewensC M n, ewensA_eq_mul_ewensC M (n - 1),
    ewensA_eq_mul_ewensC M (n - M - 1)] at hdiff
  have h1 : ((n - 1 + 2 * M + 1 : ℕ) : ℝ) = ((n + 2 * M : ℕ) : ℝ) := by
    congr 1; omega
  have h2 : ((n - M - 1 + 2 * M + 1 : ℕ) : ℝ) = ((n + M : ℕ) : ℝ) := by
    congr 1; omega
  have h3 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
  rw [h1, h2, h3] at hdiff
  have hsum_coeff :
      ((n : ℝ) - 1) * ((n + 2 * M : ℕ) : ℝ) + 2 * ((n + M : ℕ) : ℝ) =
      (n : ℝ) * ((n + 2 * M + 1 : ℕ) : ℝ) := by
    push_cast; ring
  have hmain : (n : ℝ) * ((n + 2 * M + 1 : ℕ) : ℝ) * ewensC M n =
      ((n : ℝ) - 1) * ((n + 2 * M : ℕ) : ℝ) * ewensC M (n - 1) +
      2 * ((n + M : ℕ) : ℝ) * ewensC M (n - M - 1) := by
    linarith [hdiff]
  have h1m : 1 - (2 * ((n + M : ℕ) : ℝ)) / ((n : ℝ) * ((n + 2 * M + 1 : ℕ) : ℝ)) =
      (((n : ℝ) - 1) * ((n + 2 * M : ℕ) : ℝ)) / ((n : ℝ) * ((n + 2 * M + 1 : ℕ) : ℝ)) := by
    field_simp [hden_pos.ne']
    linarith [hsum_coeff]
  rw [h1m]
  field_simp [hden_pos.ne']
  linarith [hmain]

lemma ewensC_M0 (n : ℕ) : ewensC 0 n = 1 := by
  induction n with
  | zero =>
    unfold ewensC
    simp [ewensA_zero]
  | succ n ih =>
    have h := (ewensC_convex 0 (n + 1) (by omega)).2.2.2
    simp only [Nat.add_sub_cancel, Nat.sub_zero] at h
    rw [h, ih]
    ring

lemma ewensA_init_range (M j : ℕ) (hj1 : M + 1 ≤ j) (hj2 : j ≤ 2 * M + 1) :
    ewensA M j = 2 / (j : ℝ) := by
  have hrec := ewensA_recurrence M j (by omega)
  have hsum : (∑ i ∈ Finset.range (j - M), ewensA M i) = 1 := by
    rw [Finset.sum_eq_single 0]
    · exact ewensA_zero M
    · intro i hi hi0
      have hilt : i < j - M := Finset.mem_range.mp hi
      exact ewensA_eq_zero_of_le M i (by omega) (by omega)
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega)) h0
  rw [hsum, mul_one] at hrec
  have hjpos : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  field_simp [hjpos]
  linarith

def winMin (M k : ℕ) : ℝ :=
  (Finset.Icc k (k + M)).inf' (Finset.nonempty_Icc.mpr (Nat.le_add_right k M)) (ewensC M)

def winMax (M k : ℕ) : ℝ :=
  (Finset.Icc k (k + M)).sup' (Finset.nonempty_Icc.mpr (Nat.le_add_right k M)) (ewensC M)

lemma winMin_le_ewensC (M k j : ℕ) (hj1 : k ≤ j) (hj2 : j ≤ k + M) :
    winMin M k ≤ ewensC M j :=
  Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)

lemma ewensC_le_winMax (M k j : ℕ) (hj1 : k ≤ j) (hj2 : j ≤ k + M) :
    ewensC M j ≤ winMax M k :=
  Finset.le_sup' _ (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)

lemma winMin_mono_step (M k : ℕ) (hk : 1 ≤ k) :
    winMin M k ≤ winMin M (k + 1) := by
  change winMin M k ≤ (Finset.Icc (k + 1) (k + 1 + M)).inf' _ (ewensC M)
  rw [Finset.le_inf'_iff]
  intro j hj
  have h1 := (Finset.mem_Icc.mp hj).1
  have h2 := (Finset.mem_Icc.mp hj).2
  by_cases hlt : j ≤ k + M
  · exact winMin_le_ewensC M k j (by omega) hlt
  · have hjeq : j = k + M + 1 := by omega
    subst hjeq
    obtain ⟨hα0, hα1, _, hconv⟩ := ewensC_convex M (k + M + 1) (by omega)
    have ha : winMin M k ≤ ewensC M (k + M) := winMin_le_ewensC M k (k + M) (by omega) le_rfl
    have hb : winMin M k ≤ ewensC M k := winMin_le_ewensC M k k le_rfl (by omega)
    have hsub1 : k + M + 1 - 1 = k + M := by omega
    have hsub2 : k + M + 1 - M - 1 = k := by omega
    rw [hsub1, hsub2] at hconv
    rw [hconv]
    nlinarith

lemma winMax_anti_step (M k : ℕ) (hk : 1 ≤ k) :
    winMax M (k + 1) ≤ winMax M k := by
  change (Finset.Icc (k + 1) (k + 1 + M)).sup' _ (ewensC M) ≤ winMax M k
  rw [Finset.sup'_le_iff]
  intro j hj
  have h1 := (Finset.mem_Icc.mp hj).1
  have h2 := (Finset.mem_Icc.mp hj).2
  by_cases hlt : j ≤ k + M
  · exact ewensC_le_winMax M k j (by omega) hlt
  · have hjeq : j = k + M + 1 := by omega
    subst hjeq
    obtain ⟨hα0, hα1, _, hconv⟩ := ewensC_convex M (k + M + 1) (by omega)
    have ha : ewensC M (k + M) ≤ winMax M k := ewensC_le_winMax M k (k + M) (by omega) le_rfl
    have hb : ewensC M k ≤ winMax M k := ewensC_le_winMax M k k le_rfl (by omega)
    have hsub1 : k + M + 1 - 1 = k + M := by omega
    have hsub2 : k + M + 1 - M - 1 = k := by omega
    rw [hsub1, hsub2] at hconv
    rw [hconv]
    nlinarith

lemma winMin_mono (M k₁ k₂ : ℕ) (hk : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    winMin M k₁ ≤ winMin M k₂ := by
  induction k₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih => exact ih.trans (winMin_mono_step M m (by omega))

lemma winMax_anti (M k₁ k₂ : ℕ) (hk : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    winMax M k₂ ≤ winMax M k₁ := by
  induction k₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih => exact (winMax_anti_step M m (by omega)).trans ih

lemma ewensC_in_window (M k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    winMin M k ≤ ewensC M n ∧ ewensC M n ≤ winMax M k :=
  ⟨(winMin_mono M k n hk hkn).trans (winMin_le_ewensC M n n le_rfl (Nat.le_add_right _ _)),
   (ewensC_le_winMax M n n le_rfl (Nat.le_add_right _ _)).trans (winMax_anti M k n hk hkn)⟩

lemma winMin_init_pos (M : ℕ) : 0 < winMin M (M + 1) := by
  unfold winMin
  rw [Finset.lt_inf'_iff]
  intro j hj
  have h1 := (Finset.mem_Icc.mp hj).1
  have h2 := (Finset.mem_Icc.mp hj).2
  by_cases hM : M = 0
  · subst hM
    rw [ewensC_M0]
    norm_num
  · unfold ewensC
    rw [ewensA_init_range M j h1 (by omega)]
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity

lemma winMax_init_le_three_winMin (M : ℕ) :
    winMax M (M + 1) ≤ 3 * winMin M (M + 1) := by
  by_cases hM : M = 0
  · subst hM
    have hmin : winMin 0 1 = 1 := by unfold winMin; simp [ewensC_M0]
    have hmax : winMax 0 1 = 1 := by unfold winMax; simp [ewensC_M0]
    rw [hmin, hmax]
    norm_num
  · have hmax_le : winMax M (M + 1) ≤ 2 / (((M + 1 : ℕ) : ℝ) * ((3 * M + 2 : ℕ) : ℝ)) := by
      unfold winMax
      rw [Finset.sup'_le_iff]
      intro j hj
      have h1 := (Finset.mem_Icc.mp hj).1
      have h2 := (Finset.mem_Icc.mp hj).2
      unfold ewensC
      rw [ewensA_init_range M j h1 (by omega), div_div]
      have hd1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) * ((3 * M + 2 : ℕ) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      refine div_le_div_of_nonneg_left (by norm_num) hd1 ?_
      have hj1 : ((M + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h1
      have hj2 : ((3 * M + 2 : ℕ) : ℝ) ≤ ((j + 2 * M + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 3 * M + 2 ≤ j + 2 * M + 1 by omega)
      exact mul_le_mul hj1 hj2 (by positivity) (by positivity)
    have hmin_ge : 2 / (((2 * M + 1 : ℕ) : ℝ) * ((4 * M + 2 : ℕ) : ℝ)) ≤ winMin M (M + 1) := by
      unfold winMin
      rw [Finset.le_inf'_iff]
      intro j hj
      have h1 := (Finset.mem_Icc.mp hj).1
      have h2 := (Finset.mem_Icc.mp hj).2
      unfold ewensC
      rw [ewensA_init_range M j h1 (by omega), div_div]
      have hdj : (0 : ℝ) < (j : ℝ) * ((j + 2 * M + 1 : ℕ) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      refine div_le_div_of_nonneg_left (by norm_num) hdj ?_
      have hj1 : (j : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by exact_mod_cast (show j ≤ 2 * M + 1 by omega)
      have hj2 : ((j + 2 * M + 1 : ℕ) : ℝ) ≤ ((4 * M + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show j + 2 * M + 1 ≤ 4 * M + 2 by omega)
      exact mul_le_mul hj1 hj2 (by positivity) (by positivity)
    have hd1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) * ((3 * M + 2 : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hd2 : (0 : ℝ) < ((2 * M + 1 : ℕ) : ℝ) * ((4 * M + 2 : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hratio : 2 / (((M + 1 : ℕ) : ℝ) * ((3 * M + 2 : ℕ) : ℝ)) ≤
        3 * (2 / (((2 * M + 1 : ℕ) : ℝ) * ((4 * M + 2 : ℕ) : ℝ))) := by
      rw [mul_div_assoc', div_le_div_iff₀ hd1 hd2]
      push_cast
      nlinarith
    linarith

lemma winMax_sub_winMin_le (M r : ℕ) (hr : 2 * M + 2 ≤ r) :
    winMax M r - winMin M r ≤ (6 * (M : ℝ) / (r : ℝ)) * winMin M r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmax_nn : 0 ≤ winMax M (M + 1) :=
    le_trans (ewensC_nonneg M (M + 1)) (ewensC_le_winMax M (M + 1) (M + 1) le_rfl (Nat.le_add_right _ _))
  have hstep : ∀ t : ℕ, r + 1 ≤ t → t ≤ r + M →
      |ewensC M t - ewensC M (t - 1)| ≤ (2 / (r : ℝ)) * winMax M (M + 1) := by
    intro t ht1 ht2
    obtain ⟨hα0, _, hα2, hconv⟩ := ewensC_convex M t (by omega)
    have hsub : ewensC M t - ewensC M (t - 1) =
        ((2 * ((t + M : ℕ) : ℝ)) / ((t : ℝ) * ((t + 2 * M + 1 : ℕ) : ℝ))) *
          (ewensC M (t - M - 1) - ewensC M (t - 1)) := by
      linarith [hconv]
    rw [hsub, abs_mul, abs_of_pos hα0]
    have hc1 := ewensC_in_window M (M + 1) (t - M - 1) (by omega) (by omega)
    have hc2 := ewensC_in_window M (M + 1) (t - 1) (by omega) (by omega)
    have hmin_nn : 0 ≤ winMin M (M + 1) := (winMin_init_pos M).le
    have habs : |ewensC M (t - M - 1) - ewensC M (t - 1)| ≤ winMax M (M + 1) := by
      rw [abs_le]
      constructor <;> linarith
    have ht_ge : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show r ≤ t by omega)
    have h2t : (2 : ℝ) / (t : ℝ) ≤ 2 / (r : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hr_pos ht_ge
    calc ((2 * ((t + M : ℕ) : ℝ)) / ((t : ℝ) * ((t + 2 * M + 1 : ℕ) : ℝ))) *
            |ewensC M (t - M - 1) - ewensC M (t - 1)|
        ≤ (2 / (t : ℝ)) * winMax M (M + 1) :=
          mul_le_mul hα2 habs (abs_nonneg _) (by positivity)
      _ ≤ (2 / (r : ℝ)) * winMax M (M + 1) :=
          mul_le_mul_of_nonneg_right h2t hmax_nn
  have hdiff_win : ∀ a b : ℕ, r ≤ a → a ≤ b → b ≤ r + M →
      |ewensC M b - ewensC M a| ≤ (2 * (M : ℝ) / (r : ℝ)) * winMax M (M + 1) := by
    intro a b ha hab hb
    have hind : ∀ d : ℕ, a + d ≤ r + M →
        |ewensC M (a + d) - ewensC M a| ≤ (d : ℝ) * ((2 / (r : ℝ)) * winMax M (M + 1)) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        intro hd
        have htri : |ewensC M (a + (d + 1)) - ewensC M a| ≤
            |ewensC M (a + d + 1) - ewensC M (a + d)| + |ewensC M (a + d) - ewensC M a| := by
          have := abs_add_le (ewensC M (a + d + 1) - ewensC M (a + d)) (ewensC M (a + d) - ewensC M a)
          simpa [add_assoc] using this
        have hs := hstep (a + d + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        have ih' := ih (by omega)
        push_cast
        linarith
    have h1 := hind (b - a) (by omega)
    rw [Nat.add_sub_cancel' hab] at h1
    have hba : ((b - a : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show b - a ≤ M by omega)
    have hfac_nn : 0 ≤ (2 / (r : ℝ)) * winMax M (M + 1) := mul_nonneg (by positivity) hmax_nn
    calc |ewensC M b - ewensC M a|
        ≤ ((b - a : ℕ) : ℝ) * ((2 / (r : ℝ)) * winMax M (M + 1)) := h1
      _ ≤ (M : ℝ) * ((2 / (r : ℝ)) * winMax M (M + 1)) := mul_le_mul_of_nonneg_right hba hfac_nn
      _ = (2 * (M : ℝ) / (r : ℝ)) * winMax M (M + 1) := by ring
  obtain ⟨jmax, hjmax, hmax_eq⟩ := Finset.exists_mem_eq_sup'
    (Finset.nonempty_Icc.mpr (Nat.le_add_right r M)) (ewensC M)
  obtain ⟨jmin, hjmin, hmin_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_Icc.mpr (Nat.le_add_right r M)) (ewensC M)
  have hjmax' := Finset.mem_Icc.mp hjmax
  have hjmin' := Finset.mem_Icc.mp hjmin
  have hosc : winMax M r - winMin M r ≤ (2 * (M : ℝ) / (r : ℝ)) * winMax M (M + 1) := by
    change (Finset.Icc r (r + M)).sup' _ (ewensC M) - (Finset.Icc r (r + M)).inf' _ (ewensC M) ≤ _
    rw [hmax_eq, hmin_eq]
    rcases le_total jmin jmax with hle | hle
    · exact (le_abs_self _).trans (hdiff_win jmin jmax hjmin'.1 hle hjmax'.2)
    · have h := hdiff_win jmax jmin hjmax'.1 hle hjmin'.2
      rw [abs_sub_comm] at h
      exact (le_abs_self _).trans h
  have hmono : winMin M (M + 1) ≤ winMin M r := winMin_mono M (M + 1) r (by omega) (by omega)
  have h3 := winMax_init_le_three_winMin M
  calc winMax M r - winMin M r
      ≤ (2 * (M : ℝ) / (r : ℝ)) * winMax M (M + 1) := hosc
    _ ≤ (2 * (M : ℝ) / (r : ℝ)) * (3 * winMin M r) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (6 * (M : ℝ) / (r : ℝ)) * winMin M r := by ring

lemma ewensA_bounds (M r n : ℕ) (hr : 2 * M + 2 ≤ r) (hrn : r ≤ n) :
    winMin M r * ((n + 2 * M + 1 : ℕ) : ℝ) ≤ ewensA M n ∧
    ewensA M n ≤ (1 + 6 * (M : ℝ) / (r : ℝ)) * winMin M r * ((n + 2 * M + 1 : ℕ) : ℝ) := by
  have hin := ewensC_in_window M r n (by omega) hrn
  have hosc := winMax_sub_winMin_le M r hr
  rw [ewensA_eq_mul_ewensC M n]
  have hpos : (0 : ℝ) ≤ ((n + 2 * M + 1 : ℕ) : ℝ) := by positivity
  constructor
  · nlinarith [hin.1]
  · nlinarith [hin.2, hosc]

/-! ### Same-cycle probability under truncated Ewens(2) and uniform convergence to 1/3 -/

def ewensPSame (M n : ℕ) : ℝ :=
  1 - (2 * ∑ j ∈ Finset.range (n - M), (j : ℝ) * ewensA M j) /
    ((n : ℝ) * ((n : ℝ) - 1) * ewensA M n)

lemma ewensA_pos_of_gt (M n : ℕ) (hMn : M < n) : 0 < ewensA M n := by
  rw [ewensA_eq_mul_ewensC]
  have hc := (ewensC_in_window M (M + 1) n (by omega) (by omega)).1
  have hpos := winMin_init_pos M
  exact mul_pos (by positivity) (lt_of_lt_of_le hpos hc)

lemma ewens_sameCycle_pair_sum (M n : ℕ) (hn : 2 ≤ n) (hMn : M < n) :
    (∑ σ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP σ) *
      (∑ x : Fin n, ∑ y ∈ Finset.univ.erase x, if σ.SameCycle x y then (1 : ℝ) else 0)) =
    ((n.factorial : ℝ) * ewensA M n) * ((n : ℝ) * ((n : ℝ) - 1)) * ewensPSame M n := by
  have hn0 : 0 < n := by omega
  let x0 : Fin n := ⟨0, hn0⟩
  have hinner_x : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n),
      (∑ y ∈ Finset.univ.erase x, if σ.SameCycle x y then (1 : ℝ) else 0) =
      (Function.minimalPeriod (⇑σ) x : ℝ) - 1 := by
    intro σ x
    have htot : (∑ y : Fin n, if σ.SameCycle x y then (1 : ℝ) else 0) =
        (Function.minimalPeriod (⇑σ) x : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, perm_sameCycle_card]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)] at htot
    simp only [Equiv.Perm.SameCycle.refl, ite_true] at htot
    linarith
  simp_rw [hinner_x, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsymm : ∀ x : Fin n,
      (∑ σ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP σ) * ((Function.minimalPeriod (⇑σ) x : ℝ) - 1)) =
      ∑ σ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP σ) * ((Function.minimalPeriod (⇑σ) x0 : ℝ) - 1) := by
    intro x
    let sw : Fin n ≃ Fin n := Equiv.swap x x0
    refine Finset.sum_nbij (fun σ => sw.permCongr σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y => ?_⟩
      rw [← Equiv.apply_symm_apply sw y, permCongr_minimalPeriod]
      exact hσ' (sw.symm y)
    · intro σ₁ _ σ₂ _ h
      exact sw.permCongr.injective h
    · intro σ' hσ'
      have hσ'' := (Finset.mem_filter.mp hσ').2
      refine ⟨sw.symm.permCongr σ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y => ?_⟩, ?_⟩
      · rw [← Equiv.symm_apply_apply sw y, permCongr_minimalPeriod]
        exact hσ'' (sw y)
      · apply Equiv.ext; intro y; simp
    · intro σ _
      rw [permCongr_cycCountP]
      have hper := permCongr_minimalPeriod sw σ x
      have hswx : sw x = x0 := Equiv.swap_apply_left x x0
      rw [hswx] at hper
      rw [hper]
  simp_rw [hsymm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpart : (∑ σ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP σ) * ((Function.minimalPeriod (⇑σ) x0 : ℝ) - 1)) =
      ∑ k ∈ Finset.Icc (M + 1) n,
        ((k : ℝ) - 1) *
          ∑ σ ∈ (longPermSet M n).filter
              (fun σ : Equiv.Perm (Fin n) => Function.minimalPeriod (⇑σ) x0 = k),
            (2 : ℝ) ^ (cycCountP σ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun σ : Equiv.Perm (Fin n) => Function.minimalPeriod (⇑σ) x0)
      (t := Finset.Icc (M + 1) n)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [(Finset.mem_filter.mp hσ).2, mul_comm]
    · intro σ hσ
      have hgt := (Finset.mem_filter.mp hσ).2 x0
      have hle := perm_minimalPeriod_le_card σ x0
      rw [Fintype.card_fin] at hle
      exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  rw [hpart]
  have hterm : ∀ k ∈ Finset.Icc (M + 1) n,
      ((k : ℝ) - 1) *
        (∑ σ ∈ (longPermSet M n).filter
            (fun σ : Equiv.Perm (Fin n) => Function.minimalPeriod (⇑σ) x0 = k),
          (2 : ℝ) ^ (cycCountP σ)) =
      2 * ((n - 1).factorial : ℝ) * (((k : ℝ) - 1) * ewensA M (n - k)) := by
    intro k hk
    rw [ewens_cycle_len_sum M n k hn0 (by have := (Finset.mem_Icc.mp hk).1; omega)
      (Finset.mem_Icc.mp hk).2]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hreindex : (∑ k ∈ Finset.Icc (M + 1) n, ((k : ℝ) - 1) * ewensA M (n - k)) =
      ∑ j ∈ Finset.range (n - M), (((n : ℝ) - 1) - (j : ℝ)) * ewensA M j := by
    refine Finset.sum_nbij (fun k => n - k) ?_ ?_ ?_ ?_
    · intro k hk
      have h1 := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := Finset.mem_Icc.mp hk₁
      have h2 := Finset.mem_Icc.mp hk₂
      dsimp only at h
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only
      omega
    · intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
      rw [hcast]
      ring
  rw [hreindex]
  have hsplit : (∑ j ∈ Finset.range (n - M), (((n : ℝ) - 1) - (j : ℝ)) * ewensA M j) =
      ((n : ℝ) - 1) * (∑ j ∈ Finset.range (n - M), ewensA M j) -
        ∑ j ∈ Finset.range (n - M), (j : ℝ) * ewensA M j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have hrec := ewensA_recurrence M n hn0
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn0.ne').symm
  have ha_pos : ewensA M n ≠ 0 := (ewensA_pos_of_gt M n hMn).ne'
  have hn_pos : (n : ℝ) ≠ 0 := by positivity
  have hn1_pos : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  unfold ewensPSame
  rw [hfac]
  field_simp [ha_pos, hn_pos, hn1_pos]
  nlinarith [hrec]

private lemma sum_range_nat_sq (N : ℕ) :
    6 * ∑ j ∈ Finset.range N, (j : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_range_nat (N : ℕ) :
    2 * ∑ j ∈ Finset.range N, (j : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma ewensS_lower_aux (M r n : ℕ) (h2M2 : 2 * M + 2 ≤ r) (hrn : r ≤ n - M) :
    winMin M r * (2 * ((n - M : ℕ) : ℝ) ^ 3 - 3 * ((n - M : ℕ) : ℝ) ^ 2 - 2 * (r : ℝ) ^ 3) / 6 ≤
    ∑ j ∈ Finset.range (n - M), (j : ℝ) * ewensA M j := by
  have hwin_pos : 0 < winMin M r :=
    lt_of_lt_of_le (winMin_init_pos M) (winMin_mono M (M + 1) r (by omega) (by omega))
  have hsub : Finset.Ico r (n - M) ⊆ Finset.range (n - M) := fun j hj =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have h1 : (∑ j ∈ Finset.Ico r (n - M), (j : ℝ) * ewensA M j) ≤
      ∑ j ∈ Finset.range (n - M), (j : ℝ) * ewensA M j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
      mul_nonneg (Nat.cast_nonneg j) (ewensA_nonneg M j)
  have h2 : (∑ j ∈ Finset.Ico r (n - M), winMin M r * (j : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.Ico r (n - M), (j : ℝ) * ewensA M j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjr : r ≤ j := (Finset.mem_Ico.mp hj).1
    have hbd := (ewensA_bounds M r j h2M2 hjr).1
    have hjj : (j : ℝ) ≤ ((j + 2 * M + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show j ≤ j + 2 * M + 1 by omega)
    calc winMin M r * (j : ℝ) ^ 2
        = (j : ℝ) * (winMin M r * (j : ℝ)) := by ring
      _ ≤ (j : ℝ) * (winMin M r * ((j + 2 * M + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjj hwin_pos.le) (Nat.cast_nonneg j)
      _ ≤ (j : ℝ) * ewensA M j := mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg j)
  have hsum_Ico : (∑ j ∈ Finset.Ico r (n - M), (j : ℝ) ^ 2) =
      (∑ j ∈ Finset.range (n - M), (j : ℝ) ^ 2) - ∑ j ∈ Finset.range r, (j : ℝ) ^ 2 := by
    have h := Finset.sum_range_add_sum_Ico (fun j : ℕ => (j : ℝ) ^ 2) hrn
    linarith
  have hsq_lo : 2 * ((n - M : ℕ) : ℝ) ^ 3 - 3 * ((n - M : ℕ) : ℝ) ^ 2 ≤
      6 * ∑ j ∈ Finset.range (n - M), (j : ℝ) ^ 2 := by
    rw [sum_range_nat_sq]
    have hnn : (0 : ℝ) ≤ ((n - M : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsq_hi : 6 * ∑ j ∈ Finset.range r, (j : ℝ) ^ 2 ≤ 2 * (r : ℝ) ^ 3 := by
    rw [sum_range_nat_sq]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    nlinarith
  rw [← Finset.mul_sum, hsum_Ico] at h2
  have h3 : (2 * ((n - M : ℕ) : ℝ) ^ 3 - 3 * ((n - M : ℕ) : ℝ) ^ 2 - 2 * (r : ℝ) ^ 3) / 6 ≤
      (∑ j ∈ Finset.range (n - M), (j : ℝ) ^ 2) - ∑ j ∈ Finset.range r, (j : ℝ) ^ 2 := by
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hwin_pos.le
  linarith [h1, h2, h4]

private lemma ewensS_upper_aux (M r n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (h2M2 : 2 * M + 2 ≤ r) (hrn : r ≤ n - M) (h6Mr : 6 * (M : ℝ) / (r : ℝ) ≤ 6 * θ) :
    (∑ j ∈ Finset.range (n - M), (j : ℝ) * ewensA M j) ≤
    (1 + 6 * θ) * winMin M r *
      ((r : ℝ) * ((r + M : ℕ) : ℝ) * ((r + 3 * M + 1 : ℕ) : ℝ) / 2 +
       (n : ℝ) ^ 3 / 3 + ((2 * M + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / 2) := by
  have hwin_pos : 0 < winMin M r :=
    lt_of_lt_of_le (winMin_init_pos M) (winMin_mono M (M + 1) r (by omega) (by omega))
  have hsplit : (∑ j ∈ Finset.range (n - M), (j : ℝ) * ewensA M j) =
      (∑ j ∈ Finset.range r, (j : ℝ) * ewensA M j) +
      ∑ j ∈ Finset.Ico r (n - M), (j : ℝ) * ewensA M j :=
    (Finset.sum_range_add_sum_Ico (fun j : ℕ => (j : ℝ) * ewensA M j) hrn).symm
  have hpart1 : (∑ j ∈ Finset.range r, (j : ℝ) * ewensA M j) ≤
      (1 + 6 * θ) * winMin M r * ((r : ℝ) * ((r + M : ℕ) : ℝ) * ((r + 3 * M + 1 : ℕ) : ℝ) / 2) := by
    have hle_r : (∑ j ∈ Finset.range r, (j : ℝ) * ewensA M j) ≤
        (r : ℝ) * ∑ j ∈ Finset.range r, ewensA M j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hlt : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      exact mul_le_mul_of_nonneg_right hlt (ewensA_nonneg M j)
    have hrec := ewensA_recurrence M (r + M) (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    have hbd := (ewensA_bounds M r (r + M) h2M2 (Nat.le_add_right r M)).2
    have hcast : ((r + M + 2 * M + 1 : ℕ) : ℝ) = ((r + 3 * M + 1 : ℕ) : ℝ) := by
      congr 1; omega
    rw [hcast] at hbd
    have hsum_eq : ∑ j ∈ Finset.range r, ewensA M j = ((r + M : ℕ) : ℝ) * ewensA M (r + M) / 2 := by
      linarith [hrec]
    rw [hsum_eq] at hle_r
    have hstep1 : ewensA M (r + M) ≤ (1 + 6 * θ) * winMin M r * ((r + 3 * M + 1 : ℕ) : ℝ) := by
      refine hbd.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hwin_pos.le) (Nat.cast_nonneg _)
    calc (∑ j ∈ Finset.range r, (j : ℝ) * ewensA M j)
        ≤ ((r : ℝ) * ((r + M : ℕ) : ℝ) / 2) * ewensA M (r + M) := by linarith
      _ ≤ ((r : ℝ) * ((r + M : ℕ) : ℝ) / 2) *
          ((1 + 6 * θ) * winMin M r * ((r + 3 * M + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = _ := by ring
  have hpart2 : (∑ j ∈ Finset.Ico r (n - M), (j : ℝ) * ewensA M j) ≤
      (1 + 6 * θ) * winMin M r * ((n : ℝ) ^ 3 / 3 + ((2 * M + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / 2) := by
    have h1 : (∑ j ∈ Finset.Ico r (n - M), (j : ℝ) * ewensA M j) ≤
        ∑ j ∈ Finset.Ico r (n - M),
          (1 + 6 * θ) * winMin M r * ((j : ℝ) ^ 2 + ((2 * M + 1 : ℕ) : ℝ) * (j : ℝ)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjr : r ≤ j := (Finset.mem_Ico.mp hj).1
      have hbd := (ewensA_bounds M r j h2M2 hjr).2
      have hbd' : ewensA M j ≤ (1 + 6 * θ) * winMin M r * ((j + 2 * M + 1 : ℕ) : ℝ) :=
        hbd.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hwin_pos.le) (Nat.cast_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left hbd' (Nat.cast_nonneg (α := ℝ) j)
      have hring : (j : ℝ) * ((1 + 6 * θ) * winMin M r * ((j + 2 * M + 1 : ℕ) : ℝ)) =
          (1 + 6 * θ) * winMin M r * ((j : ℝ) ^ 2 + ((2 * M + 1 : ℕ) : ℝ) * (j : ℝ)) := by
        push_cast; ring
      linarith
    rw [← Finset.mul_sum] at h1
    have hsub : Finset.Ico r (n - M) ⊆ Finset.range n := fun j hj =>
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (Nat.sub_le n M))
    have h2 : (∑ j ∈ Finset.Ico r (n - M), ((j : ℝ) ^ 2 + ((2 * M + 1 : ℕ) : ℝ) * (j : ℝ))) ≤
        (∑ j ∈ Finset.range n, (j : ℝ) ^ 2) + ((2 * M + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range n, (j : ℝ) := by
      have h0 : (∑ j ∈ Finset.Ico r (n - M), ((j : ℝ) ^ 2 + ((2 * M + 1 : ℕ) : ℝ) * (j : ℝ))) ≤
          ∑ j ∈ Finset.range n, ((j : ℝ) ^ 2 + ((2 * M + 1 : ℕ) : ℝ) * (j : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      conv_rhs at h0 => rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact h0
    have hsq_le : ∑ j ∈ Finset.range n, (j : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
      have h0 := sum_range_nat_sq n
      have h1' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hle : (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) ≤ 2 * (n : ℝ) ^ 3 := by
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          nlinarith
      linarith
    have hlin_le : ∑ j ∈ Finset.range n, (j : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have h0 := sum_range_nat n
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have h3 : (∑ j ∈ Finset.Ico r (n - M), ((j : ℝ) ^ 2 + ((2 * M + 1 : ℕ) : ℝ) * (j : ℝ))) ≤
        (n : ℝ) ^ 3 / 3 + ((2 * M + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hlin_le (Nat.cast_nonneg (α := ℝ) (2 * M + 1))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [hsplit]
  linarith [hpart1, hpart2]

private lemma ewensR_upper_aux {θ ε S w : ℝ} {n M r : ℕ}
    (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1 / 20) (hθ_le2 : θ ≤ ε / 100)
    (hn100 : (100 : ℝ) ≤ (n : ℝ)) (h1n_le_θ : (1 : ℝ) ≤ θ * (n : ℝ))
    (hM_le_θn : (M : ℝ) ≤ θ * (n : ℝ)) (hr_le2θn : (r : ℝ) ≤ 2 * θ * (n : ℝ))
    (hw_pos : 0 < w)
    (hS_hi : S ≤ (1 + 6 * θ) * w *
      ((r : ℝ) * ((r + M : ℕ) : ℝ) * ((r + 3 * M + 1 : ℕ) : ℝ) / 2 +
       (n : ℝ) ^ 3 / 3 + ((2 * M + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / 2))
    (han_lo : w * ((n + 2 * M + 1 : ℕ) : ℝ) ≤ ewensA M n) :
    2 * S / ((n : ℝ) * ((n : ℝ) - 1) * ewensA M n) < 2 / 3 + ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) * ewensA M n := by
    have ha_pos : 0 < ewensA M n := lt_of_lt_of_le (mul_pos hw_pos (Nat.cast_pos.mpr (by omega))) han_lo
    exact mul_pos (mul_pos hn_pos (by linarith)) ha_pos
  have hr_term : (r : ℝ) * ((r + M : ℕ) : ℝ) * ((r + 3 * M + 1 : ℕ) : ℝ) ≤ θ * (n : ℝ) ^ 3 := by
    have h2 : ((r + M : ℕ) : ℝ) ≤ 3 * θ * (n : ℝ) := by push_cast; linarith
    have h3 : ((r + 3 * M + 1 : ℕ) : ℝ) ≤ 6 * θ * (n : ℝ) := by push_cast; linarith
    have h12 := mul_le_mul hr_le2θn h2 (by positivity) (by positivity)
    have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
    have h36 : 36 * θ ^ 2 ≤ 1 := by nlinarith
    calc (r : ℝ) * ((r + M : ℕ) : ℝ) * ((r + 3 * M + 1 : ℕ) : ℝ)
        ≤ (2 * θ * (n : ℝ)) * (3 * θ * (n : ℝ)) * (6 * θ * (n : ℝ)) := h123
      _ = (36 * θ ^ 2) * (θ * (n : ℝ) ^ 3) := by ring
      _ ≤ 1 * (θ * (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h36 (by positivity)
      _ = θ * (n : ℝ) ^ 3 := one_mul _
  have hm_term : ((2 * M + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤ 3 * θ * (n : ℝ) ^ 3 := by
    have h1 : ((2 * M + 1 : ℕ) : ℝ) ≤ 3 * θ * (n : ℝ) := by push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (n : ℝ))
    linarith
  have hnum_hi : 2 * S ≤ (1 + 6 * θ) * w * ((2 / 3 + 4 * θ) * (n : ℝ) ^ 3) := by
    have hcomb : (r : ℝ) * ((r + M : ℕ) : ℝ) * ((r + 3 * M + 1 : ℕ) : ℝ) / 2 +
        (n : ℝ) ^ 3 / 3 + ((2 * M + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / 2 ≤
        (1 / 3 + 2 * θ) * (n : ℝ) ^ 3 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ (1 + 6 * θ) * w by positivity)
    linarith
  have hden_ge : w * ((1 - θ) * (n : ℝ) ^ 3) ≤ (n : ℝ) * ((n : ℝ) - 1) * ewensA M n := by
    have hn1 : (1 - θ) * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have hn2 : (n : ℝ) ≤ ((n + 2 * M + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hprod1 : (1 - θ) * (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have := mul_le_mul_of_nonneg_left hn1 hn_pos.le; linarith
    have hprod2 : (1 - θ) * (n : ℝ) ^ 3 ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n + 2 * M + 1 : ℕ) : ℝ) := by
      have := mul_le_mul hprod1 hn2 hn_pos.le (by nlinarith)
      linarith
    calc w * ((1 - θ) * (n : ℝ) ^ 3)
        ≤ w * ((n : ℝ) * ((n : ℝ) - 1) * ((n + 2 * M + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod2 hw_pos.le
      _ = (n : ℝ) * ((n : ℝ) - 1) * (w * ((n + 2 * M + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (n : ℝ) * ((n : ℝ) - 1) * ewensA M n :=
          mul_le_mul_of_nonneg_left han_lo (by nlinarith)
  have hR_le : 2 * S / ((n : ℝ) * ((n : ℝ) - 1) * ewensA M n) ≤
      (1 + 6 * θ) * (2 / 3 + 4 * θ) / (1 - θ) := by
    rw [div_le_div_iff₀ hden_pos (by linarith : 0 < 1 - θ)]
    have h1 := mul_le_mul_of_nonneg_left hnum_hi (show 0 ≤ 1 - θ by linarith)
    have h2 := mul_le_mul_of_nonneg_left hden_ge (show 0 ≤ (1 + 6 * θ) * (2 / 3 + 4 * θ) by positivity)
    linarith
  have hfinal : (1 + 6 * θ) * (2 / 3 + 4 * θ) / (1 - θ) < 2 / 3 + ε := by
    rw [div_lt_iff₀ (by linarith : 0 < 1 - θ)]
    nlinarith
  linarith

private lemma ewensR_lower_aux {θ ε S w : ℝ} {n M r : ℕ}
    (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1 / 20) (hθ_le2 : θ ≤ ε / 100)
    (hn100 : (100 : ℝ) ≤ (n : ℝ)) (h1n_le_θ : (1 : ℝ) ≤ θ * (n : ℝ))
    (hM_le_θn : (M : ℝ) ≤ θ * (n : ℝ)) (hMn : M < n) (hr_le2θn : (r : ℝ) ≤ 2 * θ * (n : ℝ))
    (hw_pos : 0 < w)
    (hS_lo : w * (2 * ((n - M : ℕ) : ℝ) ^ 3 - 3 * ((n - M : ℕ) : ℝ) ^ 2 - 2 * (r : ℝ) ^ 3) / 6 ≤ S)
    (han_hi : ewensA M n ≤ (1 + 6 * θ) * w * ((n + 2 * M + 1 : ℕ) : ℝ)) :
    2 / 3 - ε < 2 * S / ((n : ℝ) * ((n : ℝ) - 1) * ewensA M n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) * ewensA M n :=
    mul_pos (mul_pos hn_pos (by linarith)) (ewensA_pos_of_gt M n hMn)
  have hnm_cast : ((n - M : ℕ) : ℝ) = (n : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
  have hnm_ge : (1 - θ) * (n : ℝ) ≤ ((n - M : ℕ) : ℝ) := by rw [hnm_cast]; linarith
  have hnm_le : ((n - M : ℕ) : ℝ) ≤ (n : ℝ) := by rw [hnm_cast]; linarith
  have hcube_nm : (1 - 3 * θ) * (n : ℝ) ^ 3 ≤ ((n - M : ℕ) : ℝ) ^ 3 := by
    have h2 : 1 - 3 * θ ≤ (1 - θ) ^ 3 := by nlinarith [sq_nonneg θ]
    have h3 : ((1 - θ) * (n : ℝ)) ^ 3 ≤ ((n - M : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by nlinarith) hnm_ge 3
    calc (1 - 3 * θ) * (n : ℝ) ^ 3
        ≤ (1 - θ) ^ 3 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hn_pos.le 3)
      _ = ((1 - θ) * (n : ℝ)) ^ 3 := by ring
      _ ≤ ((n - M : ℕ) : ℝ) ^ 3 := h3
  have hsq_nm : 3 * ((n - M : ℕ) : ℝ) ^ 2 ≤ 3 * θ * (n : ℝ) ^ 3 := by
    have h1 : ((n - M : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hnm_le 2
    have h2 : (n : ℝ) ^ 2 ≤ θ * (n : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right h1n_le_θ (sq_nonneg (n : ℝ)); linarith
    linarith
  have hcube_r : 2 * (r : ℝ) ^ 3 ≤ θ * (n : ℝ) ^ 3 := by
    have h1 : (r : ℝ) ^ 3 ≤ (2 * θ * (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le2θn 3
    have h16 : 16 * θ ^ 2 ≤ 1 := by nlinarith
    calc 2 * (r : ℝ) ^ 3
        ≤ 2 * (2 * θ * (n : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (16 * θ ^ 2) * (θ * (n : ℝ) ^ 3) := by ring
      _ ≤ 1 * (θ * (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = θ * (n : ℝ) ^ 3 := one_mul _
  have hnum_lo : w * ((2 / 3 - 5 * θ) * (n : ℝ) ^ 3) ≤ 2 * S := by
    have hθn3 : 0 ≤ θ * (n : ℝ) ^ 3 := by positivity
    have hinner : (2 - 15 * θ) * (n : ℝ) ^ 3 ≤
        2 * ((n - M : ℕ) : ℝ) ^ 3 - 3 * ((n - M : ℕ) : ℝ) ^ 2 - 2 * (r : ℝ) ^ 3 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hinner hw_pos.le
    linarith
  have hden_hi : (n : ℝ) * ((n : ℝ) - 1) * ewensA M n ≤
      (1 + 6 * θ) * w * ((1 + 3 * θ) * (n : ℝ) ^ 3) := by
    have hprod : (n : ℝ) * ((n : ℝ) - 1) * ((n + 2 * M + 1 : ℕ) : ℝ) ≤ (1 + 3 * θ) * (n : ℝ) ^ 3 := by
      have h1 : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h2 : ((n + 2 * M + 1 : ℕ) : ℝ) ≤ (1 + 3 * θ) * (n : ℝ) := by push_cast; linarith
      have h3 := mul_le_mul h1 h2 (by positivity) (sq_nonneg (n : ℝ))
      linarith
    calc (n : ℝ) * ((n : ℝ) - 1) * ewensA M n
        ≤ (n : ℝ) * ((n : ℝ) - 1) * ((1 + 6 * θ) * w * ((n + 2 * M + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left han_hi (by nlinarith)
      _ = (1 + 6 * θ) * w * ((n : ℝ) * ((n : ℝ) - 1) * ((n + 2 * M + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (1 + 6 * θ) * w * ((1 + 3 * θ) * (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
  have hR_ge : (2 / 3 - 5 * θ) / ((1 + 6 * θ) * (1 + 3 * θ)) ≤
      2 * S / ((n : ℝ) * ((n : ℝ) - 1) * ewensA M n) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have h1 := mul_le_mul_of_nonneg_left hden_hi (show 0 ≤ 2 / 3 - 5 * θ by linarith)
    have h2 := mul_le_mul_of_nonneg_left hnum_lo (show 0 ≤ (1 + 6 * θ) * (1 + 3 * θ) by positivity)
    linarith
  have hfinal : 2 / 3 - ε < (2 / 3 - 5 * θ) / ((1 + 6 * θ) * (1 + 3 * θ)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hprod_ge1 : 1 ≤ (1 + 6 * θ) * (1 + 3 * θ) := by nlinarith
    have hε_prod : ε ≤ ε * ((1 + 6 * θ) * (1 + 3 * θ)) := by
      have := mul_le_mul_of_nonneg_left hprod_ge1 (show 0 ≤ ε by linarith)
      linarith
    nlinarith
  linarith

/-- Uniform convergence ewensPSame M n -> 1/3 whenever n -> infinity and M / n -> 0. -/
theorem ewensPSame_close_to_one_third :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ n M : ℕ,
      N0 ≤ n → (M : ℝ) ≤ δ * (n : ℝ) → |ewensPSame M n - 1 / 3| < ε := by
  intro ε hε
  let θ : ℝ := min (1 / 20) (ε / 100)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le1 : θ ≤ 1 / 20 := min_le_left _ _
  have hθ_le2 : θ ≤ ε / 100 := min_le_right _ _
  let δ : ℝ := θ ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos hθ_pos
  have hδ_le_θ : δ ≤ θ / 20 := by
    have : θ * θ ≤ θ * (1 / 20) := mul_le_mul_of_nonneg_left hθ_le1 hθ_pos.le
    simpa [δ, sq, div_eq_mul_inv] using this
  let N0 : ℕ := Nat.ceil (1000 / (θ ^ 2)) + 100
  refine ⟨δ, hδ_pos, N0, fun n M hn hM => ?_⟩
  have hn_real : (1000 / (θ ^ 2)) + 100 ≤ (n : ℝ) := by
    have h1 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : 1000 / (θ ^ 2) ≤ (Nat.ceil (1000 / (θ ^ 2)) : ℝ) := Nat.le_ceil _
    have h3 : (N0 : ℝ) = (Nat.ceil (1000 / (θ ^ 2)) : ℝ) + 100 := by
      dsimp only [N0]; push_cast; ring
    linarith
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by
    have : (0 : ℝ) < 1000 / θ ^ 2 := by positivity
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hθn_ge : 50 ≤ θ * (n : ℝ) := by
    have h1 : 1000 / θ ≤ θ * (n : ℝ) := by
      have : (1000 / θ ^ 2) * θ ≤ (n : ℝ) * θ :=
        mul_le_mul_of_nonneg_right (by linarith) hθ_pos.le
      have hsimp : (1000 / θ ^ 2) * θ = 1000 / θ := by field_simp [hθ_pos.ne']
      linarith
    have h2 : 50 ≤ 1000 / θ := by
      rw [le_div_iff₀ hθ_pos]
      linarith
    linarith
  let r : ℕ := Nat.ceil (θ * (n : ℝ))
  have hr_ge : θ * (n : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_lt : (r : ℝ) < θ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr_le2θn : (r : ℝ) ≤ 2 * θ * (n : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hM_le_θ20 : (M : ℝ) ≤ (θ / 20) * (n : ℝ) :=
    hM.trans (mul_le_mul_of_nonneg_right hδ_le_θ hn_pos.le)
  have hM_le_θn : (M : ℝ) ≤ θ * (n : ℝ) := by linarith
  have h2M2_le_r : 2 * M + 2 ≤ r := by
    have h1 : 2 * (M : ℝ) + 2 ≤ (r : ℝ) := by linarith
    exact_mod_cast h1
  have hr_le_nM : r ≤ n - M := by
    have h1 : (r : ℝ) + (M : ℝ) ≤ (n : ℝ) := by nlinarith
    have h2 : r + M ≤ n := by exact_mod_cast h1
    omega
  have hr_le_n : r ≤ n := le_trans hr_le_nM (Nat.sub_le n M)
  have hMn_lt : M < n := by omega
  have h6Mr : 6 * (M : ℝ) / (r : ℝ) ≤ 6 * θ := by
    rw [div_le_iff₀ hr_pos]
    have : (M : ℝ) ≤ θ * (θ * (n : ℝ)) := by simpa [δ, sq, mul_assoc] using hM
    nlinarith
  have hwin_pos : 0 < winMin M r :=
    lt_of_lt_of_le (winMin_init_pos M) (winMin_mono M (M + 1) r (by omega) (by omega))
  have han_bd := ewensA_bounds M r n h2M2_le_r hr_le_n
  have han_hi : ewensA M n ≤ (1 + 6 * θ) * winMin M r * ((n + 2 * M + 1 : ℕ) : ℝ) :=
    han_bd.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hwin_pos.le) (Nat.cast_nonneg _))
  have hS_lo := ewensS_lower_aux M r n h2M2_le_r hr_le_nM
  have hS_hi := ewensS_upper_aux M r n θ hθ_pos h2M2_le_r hr_le_nM h6Mr
  have h1n_le_θ : (1 : ℝ) ≤ θ * (n : ℝ) := by linarith
  have hps : ewensPSame M n - 1 / 3 =
      2 / 3 - 2 * (∑ j ∈ Finset.range (n - M), (j : ℝ) * ewensA M j) /
        ((n : ℝ) * ((n : ℝ) - 1) * ewensA M n) := by
    unfold ewensPSame; ring
  rw [hps, abs_lt]
  constructor
  · linarith [ewensR_upper_aux hθ_pos hθ_le1 hθ_le2 hn100 h1n_le_θ hM_le_θn hr_le2θn hwin_pos hS_hi han_bd.1]
  · linarith [ewensR_lower_aux hθ_pos hθ_le1 hθ_le2 hn100 h1n_le_θ hM_le_θn hMn_lt hr_le2θn hwin_pos hS_lo han_hi]

/-! ### Short-cycle / long-cycle fiber decomposition on Equiv.Perm (X l) -/

/-- Fraction of vertex pairs in X l lying in the same cycle of π. -/
def qSame (l : ℕ) (π : Equiv.Perm (X l)) : ℝ :=
  (1 / (V l : ℝ) ^ 2) * ∑ r : Fin 2 → X l, if π.SameCycle (r 0) (r 1) then (1 : ℝ) else 0

lemma qSame_nonneg (l : ℕ) (π : Equiv.Perm (X l)) : 0 ≤ qSame l π := by
  unfold qSame
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

lemma qSame_le_one (l : ℕ) (π : Equiv.Perm (X l)) : qSame l π ≤ 1 := by
  unfold qSame
  have hsum : (∑ r : Fin 2 → X l, if π.SameCycle (r 0) (r 1) then (1 : ℝ) else 0) ≤ (V l : ℝ) ^ 2 := by
    calc (∑ r : Fin 2 → X l, if π.SameCycle (r 0) (r 1) then (1 : ℝ) else 0)
        ≤ ∑ _r : Fin 2 → X l, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (V l : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_X l, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hV : (0 : ℝ) < (V l : ℝ) ^ 2 := by have := V_pos l; positivity
  rw [one_div, inv_mul_le_iff₀ hV]
  linarith

lemma qSame_eq_pair_sum (l : ℕ) (π : Equiv.Perm (X l)) :
    qSame l π = (1 / (V l : ℝ) ^ 2) *
      ∑ x : X l, ∑ y : X l, if π.SameCycle x y then (1 : ℝ) else 0 := by
  unfold qSame
  congr 1
  let eqv : (X l × X l) ≃ (Fin 2 → X l) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun r => (r 0, r 1)
      left_inv := fun _ => rfl
      right_inv := fun r => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rfl

/-- Non-dependent short-cycle signature: set of vertices in cycles of length <= M,
and the permutation agreeing with π on those vertices and acting as id outside. -/
private def shortSet (l M : ℕ) (π : Equiv.Perm (X l)) : Finset (X l) :=
  Finset.univ.filter (fun x : X l => len π x ≤ M)

private lemma shortSet_inv (l M : ℕ) (π : Equiv.Perm (X l)) (x : X l) :
    π x ∈ shortSet l M π ↔ x ∈ shortSet l M π := by
  simp only [shortSet, Finset.mem_filter, Finset.mem_univ, true_and, len_eq_minimalPeriod]
  have hsc : π.SameCycle x (π x) := ⟨1, by simp⟩
  rw [perm_minimalPeriod_of_sameCycle π hsc]

private def shortPerm (l M : ℕ) (π : Equiv.Perm (X l)) : Equiv.Perm (X l) :=
  gluePerm (shortSet l M π) (Equiv.Perm.subtypePerm π (shortSet_inv l M π)) 1

private def shortKey (l M : ℕ) (π : Equiv.Perm (X l)) : Finset (X l) × Equiv.Perm (X l) :=
  (shortSet l M π, shortPerm l M π)

private lemma shortKey_eq_shortCycleCount (l M : ℕ) {π₁ π₂ : Equiv.Perm (X l)}
    (hkey : shortKey l M π₁ = shortKey l M π₂) (k : ℕ) (hk : k ≤ M) :
    shortCycleCount l k π₁ = shortCycleCount l k π₂ := by
  have hS : shortSet l M π₁ = shortSet l M π₂ := congrArg Prod.fst hkey
  have hP : shortPerm l M π₁ = shortPerm l M π₂ := congrArg Prod.snd hkey
  have hlen_on_S : ∀ x, x ∈ shortSet l M π₁ → len π₁ x = len π₂ x := by
    intro x hx1
    have hx2 : x ∈ shortSet l M π₂ := hS ▸ hx1
    have hpow1 : ∀ d : ℕ, (π₁ ^ d) x = ((shortPerm l M π₁) ^ d) x := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hmem : (π₁ ^ d) x ∈ shortSet l M π₁ := by
          simp only [shortSet, Finset.mem_filter, Finset.mem_univ, true_and, len_eq_minimalPeriod] at hx1 ⊢
          have hsc : π₁.SameCycle x ((π₁ ^ d) x) := ⟨(d : ℤ), by simp⟩
          rw [← perm_minimalPeriod_of_sameCycle π₁ hsc]
          exact hx1
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
        symm
        exact gluePerm_apply_mem (shortSet l M π₁) _ 1 hmem
    have hpow2 : ∀ d : ℕ, (π₂ ^ d) x = ((shortPerm l M π₂) ^ d) x := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hmem : (π₂ ^ d) x ∈ shortSet l M π₂ := by
          simp only [shortSet, Finset.mem_filter, Finset.mem_univ, true_and, len_eq_minimalPeriod] at hx2 ⊢
          have hsc : π₂.SameCycle x ((π₂ ^ d) x) := ⟨(d : ℤ), by simp⟩
          rw [← perm_minimalPeriod_of_sameCycle π₂ hsc]
          exact hx2
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
        symm
        exact gluePerm_apply_mem (shortSet l M π₂) _ 1 hmem
    unfold len
    simp_rw [hpow1, hpow2, hP]
  unfold shortCycleCount
  by_cases hk0 : k = 0
  · simp [hk0]
  · simp only [hk0, ite_false]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h1
      have hx1 : x ∈ shortSet l M π₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [← hlen_on_S x hx1, h1]
    · intro h2
      have hx2 : x ∈ shortSet l M π₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hx1 : x ∈ shortSet l M π₁ := hS.symm ▸ hx2
      rw [hlen_on_S x hx1, h2]

private lemma ewens_fiber_core_bound (l M n : ℕ) (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hn2 : 2 ≤ n) (hMn : M < n) (hn_ge : (1 - δ) * (V l : ℝ) ≤ (n : ℝ)) (hn_le : n ≤ V l)
    (hps_err : |ewensPSame M n - 1 / 3| ≤ ε)
    (qVal : Equiv.Perm (Fin n) → ℝ)
    (hq_decomp : ∀ τ : Equiv.Perm (Fin n),
      let mainQ := (1 / (V l : ℝ) ^ 2) *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, if τ.SameCycle i j then (1 : ℝ) else 0
      0 ≤ qVal τ - mainQ ∧ qVal τ - mainQ ≤ 1 / (V l : ℝ) + δ) :
    |∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * (qVal τ - 1 / 3)| ≤
      (ε + 4 * δ + 2 / (V l : ℝ)) * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) := by
  have hV_pos : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
  let mainQ : Equiv.Perm (Fin n) → ℝ := fun τ =>
    (1 / (V l : ℝ) ^ 2) *
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, if τ.SameCycle i j then (1 : ℝ) else 0
  have hZ_eq : (∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ)) =
      (n.factorial : ℝ) * ewensA M n := by
    unfold ewensA
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac]
  have hZ_nn : 0 ≤ ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hsplit2 :
      (∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * (qVal τ - 1 / 3)) =
      (∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * (mainQ τ - 1 / 3)) +
      (∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * (qVal τ - mainQ τ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => by ring
  rw [hsplit2]
  refine (abs_add_le _ _).trans ?_
  have hrem_bd :
      |∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * (qVal τ - mainQ τ)| ≤
      (1 / (V l : ℝ) + δ) * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun τ _ =>
      mul_nonneg (by positivity) (hq_decomp τ).1), Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [mul_comm ((2 : ℝ) ^ (cycCountP τ))]
    exact mul_le_mul_of_nonneg_right (hq_decomp τ).2 (by positivity)
  have hmain_sum :
      (∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * (mainQ τ - 1 / 3)) =
      (((n : ℝ) * ((n : ℝ) - 1) / (V l : ℝ) ^ 2) * ewensPSame M n - 1 / 3) *
        ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) := by
    have h1 : (∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * mainQ τ) =
        ((n : ℝ) * ((n : ℝ) - 1) / (V l : ℝ) ^ 2) * ewensPSame M n *
          ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) := by
      have hpull : (∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * mainQ τ) =
          (1 / (V l : ℝ) ^ 2) * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) *
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, if τ.SameCycle i j then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by dsimp only [mainQ]; ring
      rw [hpull, ewens_sameCycle_pair_sum M n hn2 hMn, ← hZ_eq]
      ring
    have h2 : (∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * (mainQ τ - 1 / 3)) =
        (∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * mainQ τ) -
        (1 / 3 : ℝ) * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => by ring
    rw [h2, h1]
    ring
  rw [hmain_sum, abs_mul, abs_of_nonneg hZ_nn]
  let α : ℝ := (n : ℝ) * ((n : ℝ) - 1) / (V l : ℝ) ^ 2
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one (sq_pos_of_pos hV_pos)]
    have hnV : (n : ℝ) ≤ (V l : ℝ) := by exact_mod_cast hn_le
    have h1 : (n : ℝ) - 1 ≤ (V l : ℝ) := by linarith
    have h2 := mul_le_mul hnV h1 (by linarith) hV_pos.le
    linarith
  have hα_ge : 1 - 2 * δ - 1 / (V l : ℝ) ≤ α := by
    dsimp only [α]
    rw [le_div_iff₀ (sq_pos_of_pos hV_pos)]
    have h1pos : 0 ≤ (1 - δ) * (V l : ℝ) := mul_nonneg (by linarith) hV_pos.le
    have h2 : (1 - δ) * (V l : ℝ) - 1 ≤ (n : ℝ) - 1 := by linarith
    have h3 : ((1 - δ) * (V l : ℝ)) * ((1 - δ) * (V l : ℝ) - 1) ≤ (n : ℝ) * ((n : ℝ) - 1) :=
      (mul_le_mul_of_nonneg_left h2 h1pos).trans (mul_le_mul_of_nonneg_right hn_ge (by linarith))
    have h4 : (1 - 2 * δ - 1 / (V l : ℝ)) * (V l : ℝ) ^ 2 =
        (1 - 2 * δ) * (V l : ℝ) ^ 2 - (V l : ℝ) := by
      field_simp [hV_pos.ne']
    have h5 : (1 - 2 * δ) * (V l : ℝ) ^ 2 - (V l : ℝ) ≤
        ((1 - δ) * (V l : ℝ)) * ((1 - δ) * (V l : ℝ) - 1) := by
      have hsq : 0 ≤ δ ^ 2 * (V l : ℝ) ^ 2 := by positivity
      have hdv : 0 ≤ δ * (V l : ℝ) := mul_nonneg hδ0.le hV_pos.le
      linarith [show ((1 - δ) * (V l : ℝ)) * ((1 - δ) * (V l : ℝ) - 1) -
          ((1 - 2 * δ) * (V l : ℝ) ^ 2 - (V l : ℝ)) =
          δ ^ 2 * (V l : ℝ) ^ 2 + δ * (V l : ℝ) by ring]
    linarith
  have hα_nn : 0 ≤ α := by
    dsimp only [α]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hα_err : |α * ewensPSame M n - 1 / 3| ≤ ε + δ + 1 / (V l : ℝ) := by
    have hrew : α * ewensPSame M n - 1 / 3 =
        α * (ewensPSame M n - 1 / 3) - (1 - α) * (1 / 3) := by ring
    rw [hrew]
    have h1 := abs_sub (α * (ewensPSame M n - 1 / 3)) ((1 - α) * (1 / 3))
    rw [abs_mul, abs_of_nonneg hα_nn, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα_le1),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h1
    have h2 : α * |ewensPSame M n - 1 / 3| ≤ 1 * ε :=
      mul_le_mul hα_le1 hps_err (abs_nonneg _) zero_le_one
    have hinvV_nn : 0 ≤ 1 / (V l : ℝ) := by positivity
    linarith
  have hmul_err := mul_le_mul_of_nonneg_right hα_err hZ_nn
  have hZ_delta : 0 ≤ 2 * δ * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) :=
    mul_nonneg (by positivity) hZ_nn
  change |α * ewensPSame M n - 1 / 3| * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) +
      |∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * (qVal τ - mainQ τ)| ≤
    (ε + 4 * δ + 2 / (V l : ℝ)) * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ)
  have hcomb : (ε + δ + 1 / (V l : ℝ)) * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) +
      (1 / (V l : ℝ) + δ) * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) +
      2 * δ * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) =
      (ε + 4 * δ + 2 / (V l : ℝ)) * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) := by ring
  linarith [hrem_bd, hmul_err, hZ_delta, hcomb]

private lemma short_cycle_single_fiber_bound (l M : ℕ) (f : Equiv.Perm (X l) → ℝ)
    (hf_nonneg : ∀ π, 0 ≤ f π)
    (hf_short : ∀ π₁ π₂, (∀ k ≤ M, shortCycleCount l k π₁ = shortCycleCount l k π₂) →
      f π₁ = f π₂)
    (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (_hε : 0 < ε)
    (π0 : Equiv.Perm (X l)) (hπ0_mass : shortCycleMass l M π0 ≤ δ)
    (hM_big : ∀ n : ℕ, ((1 - δ) * (V l : ℝ) ≤ (n : ℝ)) → n ≤ V l →
      2 ≤ n ∧ M < n ∧ |ewensPSame M n - 1 / 3| ≤ ε) :
    let GoodM := (Finset.univ : Finset (Equiv.Perm (X l))).filter (fun π => shortCycleMass l M π ≤ δ)
    let Fib := GoodM.filter (fun π => shortKey l M π = shortKey l M π0)
    |∑ π ∈ Fib, f π * Q2_prob l π * (qSame l π - 1 / 3)| ≤
      (ε + 4 * δ + 2 / (V l : ℝ)) * ∑ π ∈ Fib, f π * Q2_prob l π := by
  dsimp only
  have hV_pos : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
  let S := shortSet l M π0
  let σS : Equiv.Perm {x : X l // x ∈ S} := Equiv.Perm.subtypePerm π0 (shortSet_inv l M π0)
  let GoodM := (Finset.univ : Finset (Equiv.Perm (X l))).filter (fun π => shortCycleMass l M π ≤ δ)
  let Fib := GoodM.filter (fun π => shortKey l M π = shortKey l M π0)
  have hS_mass : (S.card : ℝ) / (V l : ℝ) ≤ δ := by
    have hm := hπ0_mass
    unfold shortCycleMass at hm
    have hcard : (∑ x : X l, if len π0 x ≤ M then (1 : ℝ) else 0) = (S.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [hcard, one_div, inv_mul_eq_div] at hm
    exact hm
  let n : ℕ := V l - S.card
  have hS_le_V : S.card ≤ V l := by rw [← card_X l]; exact Finset.card_le_univ S
  have hn_ge : (1 - δ) * (V l : ℝ) ≤ (n : ℝ) := by
    have hcast : (n : ℝ) = (V l : ℝ) - (S.card : ℝ) := Nat.cast_sub hS_le_V
    rw [hcast]
    have h1 : (S.card : ℝ) ≤ δ * (V l : ℝ) := (div_le_iff₀ hV_pos).mp hS_mass
    linarith
  have hn_le : n ≤ V l := Nat.sub_le (V l) S.card
  obtain ⟨hn2, hMn, hps_err⟩ := hM_big n hn_ge hn_le
  have hf_const : ∀ π ∈ Fib, f π = f π0 := fun π hπ =>
    hf_short π π0 (shortKey_eq_shortCycleCount l M (Finset.mem_filter.mp hπ).2)
  have hcard_compl : Fintype.card {x : X l // x ∉ S} = n := by
    rw [Fintype.card_subtype_compl, card_X l, Fintype.card_coe]
  let eC : {x : X l // x ∉ S} ≃ Fin n :=
    (Fintype.equivFin _).trans (finCongr hcard_compl)
  let lift : Equiv.Perm (Fin n) → Equiv.Perm (X l) :=
    fun τ => gluePerm S σS (eC.symm.permCongr τ)
  have hσS_short : ∀ x : {y : X l // y ∈ S}, Function.minimalPeriod (⇑σS) x ≤ M := by
    intro x
    have hglue := gluePerm_minimalPeriod_mem S σS
      (Equiv.Perm.subtypePerm π0 (fun y => not_congr (shortSet_inv l M π0 y))) x.2
    have heq_p : gluePerm S σS
        (Equiv.Perm.subtypePerm π0 (fun y => not_congr (shortSet_inv l M π0 y))) = π0 := by
      apply Equiv.ext; intro y
      by_cases hy : y ∈ S
      · exact gluePerm_apply_mem S σS _ hy
      · exact gluePerm_apply_notMem S σS _ hy
    rw [heq_p] at hglue
    rw [← hglue, ← len_eq_minimalPeriod]
    exact (Finset.mem_filter.mp x.2).2
  have hlift_mem : ∀ τ ∈ longPermSet M n, lift τ ∈ Fib := by
    intro τ hτ
    have hτ' := (Finset.mem_filter.mp hτ).2
    have hS_lift : shortSet l M (lift τ) = S := by
      ext x
      simp only [shortSet, Finset.mem_filter, Finset.mem_univ, true_and, len_eq_minimalPeriod]
      by_cases hx : x ∈ S
      · simp only [hx, iff_true]
        rw [gluePerm_minimalPeriod_mem S σS _ hx]
        exact hσS_short ⟨x, hx⟩
      · simp only [hx, iff_false, not_le]
        rw [gluePerm_minimalPeriod_notMem S σS _ hx]
        rw [← Equiv.symm_apply_apply eC ⟨x, hx⟩, permCongr_minimalPeriod]
        exact hτ' (eC ⟨x, hx⟩)
    have hmass_lift : shortCycleMass l M (lift τ) ≤ δ := by
      unfold shortCycleMass
      have hcard : (∑ x : X l, if len (lift τ) x ≤ M then (1 : ℝ) else 0) = (S.card : ℝ) := by
        rw [← Finset.sum_filter,
          show Finset.univ.filter (fun x : X l => len (lift τ) x ≤ M) = S from hS_lift,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard, one_div, inv_mul_eq_div]
      exact hS_mass
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmass_lift⟩, ?_⟩
    apply Prod.ext hS_lift
    apply Equiv.ext; intro x
    change shortPerm l M (lift τ) x = shortPerm l M π0 x
    unfold shortPerm
    by_cases hx : x ∈ S
    · have hx' : x ∈ shortSet l M (lift τ) := hS_lift.symm ▸ hx
      rw [gluePerm_apply_mem (shortSet l M (lift τ)) _ 1 hx',
        gluePerm_apply_mem S _ 1 hx]
      change lift τ x = π0 x
      exact gluePerm_apply_mem S σS _ hx
    · have hx' : x ∉ shortSet l M (lift τ) := by rwa [hS_lift]
      rw [gluePerm_apply_notMem (shortSet l M (lift τ)) _ 1 hx',
        gluePerm_apply_notMem S _ 1 hx]
      rfl
  have hlift_inj : ∀ τ₁ ∈ longPermSet M n, ∀ τ₂ ∈ longPermSet M n,
      lift τ₁ = lift τ₂ → τ₁ = τ₂ := by
    intro τ₁ _ τ₂ _ h
    apply eC.symm.permCongr.injective
    apply Equiv.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    have hx1 := congrArg (fun (g : Equiv.Perm (X l)) => g x) h
    dsimp only [lift] at hx1
    rwa [gluePerm_apply_notMem S σS _ hx, gluePerm_apply_notMem S σS _ hx] at hx1
  have hlift_surj : ∀ π ∈ Fib, ∃ τ ∈ longPermSet M n, lift τ = π := by
    intro π hπ
    have hkey : shortKey l M π = shortKey l M π0 := (Finset.mem_filter.mp hπ).2
    have hS_eq : shortSet l M π = S := congrArg Prod.fst hkey
    have hP_eq : shortPerm l M π = shortPerm l M π0 := congrArg Prod.snd hkey
    have hS_inv : ∀ x : X l, π x ∈ S ↔ x ∈ S := by
      rw [← hS_eq]; exact shortSet_inv l M π
    let πL : Equiv.Perm {x : X l // x ∉ S} :=
      Equiv.Perm.subtypePerm π fun x => not_congr (hS_inv x)
    let τ : Equiv.Perm (Fin n) := eC.permCongr πL
    have hτe : eC.symm.permCongr τ = πL := by
      apply Equiv.ext; intro y; simp [τ]
    have hlift_eq : lift τ = π := by
      apply Equiv.ext; intro x
      by_cases hx : x ∈ S
      · rw [show lift τ x = (σS ⟨x, hx⟩).1 from gluePerm_apply_mem S σS _ hx]
        have hx' : x ∈ shortSet l M π := hS_eq.symm ▸ hx
        have hp1 : shortPerm l M π x = π x := gluePerm_apply_mem (shortSet l M π) _ 1 hx'
        have hp2 : shortPerm l M π0 x = π0 x := gluePerm_apply_mem S _ 1 hx
        have hpx : shortPerm l M π x = shortPerm l M π0 x := by rw [hP_eq]
        change π0 x = π x
        exact hp2.symm.trans (hpx.symm.trans hp1)
      · rw [show lift τ x = ((eC.symm.permCongr τ) ⟨x, hx⟩).1 from gluePerm_apply_notMem S σS _ hx,
          hτe]
        rfl
    have hτ_mem : τ ∈ longPermSet M n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      have hj : (eC.symm j).1 ∉ S := (eC.symm j).2
      have hper : Function.minimalPeriod (⇑τ) j = Function.minimalPeriod (⇑π) (eC.symm j).1 := by
        have h1 := permCongr_minimalPeriod eC πL (eC.symm j)
        simp only [Equiv.apply_symm_apply] at h1
        rw [show τ = eC.permCongr πL from rfl, h1]
        have h2 := gluePerm_minimalPeriod_notMem S σS (eC.symm.permCongr τ) hj
        rw [hτe] at h2
        rw [show gluePerm S σS πL = π by rw [← hτe]; exact hlift_eq] at h2
        exact h2.symm
      rw [hper, ← len_eq_minimalPeriod]
      by_contra hle
      have hle' : len π (eC.symm j).1 ≤ M := Nat.le_of_not_lt hle
      have hmem : (eC.symm j).1 ∈ shortSet l M π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩
      rw [hS_eq] at hmem
      exact hj hmem
    exact ⟨τ, hτ_mem, hlift_eq⟩
  let cQ : ℝ := (2 : ℝ) ^ (cycCountP σS) /
    ((Fintype.card (Equiv.Perm (X l)) : ℝ) * ((V l : ℝ) + 1))
  have hcQ_pos : 0 < cQ := by positivity
  have hQ2_lift : ∀ τ : Equiv.Perm (Fin n),
      Q2_prob l (lift τ) = cQ * (2 : ℝ) ^ (cycCountP τ) := by
    intro τ
    unfold Q2_prob
    rw [wt0_eq_two_pow_cyc, ← cycCountP_eq_cycCount,
      show cycCountP (lift τ) = cycCountP σS + cycCountP τ by
        dsimp only [lift]
        rw [gluePerm_cycCountP, permCongr_cycCountP],
      pow_add]
    dsimp only [cQ]
    ring
  let mainQ : Equiv.Perm (Fin n) → ℝ := fun τ =>
    (1 / (V l : ℝ) ^ 2) *
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, if τ.SameCycle i j then (1 : ℝ) else 0
  have hqSame_decomp : ∀ τ : Equiv.Perm (Fin n),
      0 ≤ qSame l (lift τ) - mainQ τ ∧ qSame l (lift τ) - mainQ τ ≤ 1 / (V l : ℝ) + δ := by
    intro τ
    rw [qSame_eq_pair_sum]
    have hmain_eq : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, if τ.SameCycle i j then (1 : ℝ) else 0) =
        ∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ.erase x, if (lift τ).SameCycle x y then (1 : ℝ) else 0 := by
      have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, if τ.SameCycle i j then (1 : ℝ) else 0) =
          ∑ x : {z : X l // z ∉ S}, ∑ y ∈ Finset.univ.erase x,
            if (eC.symm.permCongr τ).SameCycle x y then (1 : ℝ) else 0 := by
        symm
        refine Fintype.sum_equiv eC _ _ fun x => ?_
        refine Finset.sum_nbij (fun y => eC y) ?_ ?_ ?_ ?_
        · intro y hy
          exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hy).1 (eC.injective h),
            Finset.mem_univ _⟩
        · intro y₁ _ y₂ _ h; exact eC.injective h
        · intro j hj
          refine ⟨eC.symm j, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (by
            simpa using congrArg eC h), Finset.mem_univ _⟩, by simp⟩
        · intro y _
          have hsc : (eC.symm.permCongr τ).SameCycle x y ↔ τ.SameCycle (eC x) (eC y) := by
            have h0 := permCongr_sameCycle eC.symm τ (eC x) (eC y)
            simpa only [Equiv.symm_apply_apply] using h0
          exact ite_congr (propext hsc) (fun _ => rfl) (fun _ => rfl)
      rw [h1]
      refine Finset.sum_nbij (fun x : {z : X l // z ∉ S} => x.1) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_compl.mpr x.2
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, Finset.mem_compl.mp hx⟩, Finset.mem_univ _, rfl⟩
      · intro x _
        refine Finset.sum_nbij (fun y : {z : X l // z ∉ S} => y.1) ?_ ?_ ?_ ?_
        · intro y hy
          exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h),
            Finset.mem_compl.mpr y.2⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro y hy
          obtain ⟨hyx, hyc⟩ := Finset.mem_erase.mp hy
          exact ⟨⟨y, Finset.mem_compl.mp hyc⟩, Finset.mem_erase.mpr
            ⟨fun h => hyx (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
        · intro y _
          have hsc := gluePerm_sameCycle_notMem S σS (eC.symm.permCongr τ) x.2 y.2
          exact ite_congr (propext hsc.symm) (fun _ => rfl) (fun _ => rfl)
    have hdiff_sum :
        (∑ x : X l, ∑ y : X l, if (lift τ).SameCycle x y then (1 : ℝ) else 0) -
          (∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ.erase x, if (lift τ).SameCycle x y then (1 : ℝ) else 0) =
        (∑ x ∈ S, ∑ y : X l, if (lift τ).SameCycle x y then (1 : ℝ) else 0) +
          (∑ _x ∈ Sᶜ, (1 : ℝ)) := by
      rw [← Finset.sum_add_sum_compl S (fun x => ∑ y : X l, if (lift τ).SameCycle x y then (1 : ℝ) else 0)]
      have hSc : ∀ x ∈ Sᶜ,
          (∑ y : X l, if (lift τ).SameCycle x y then (1 : ℝ) else 0) =
          (∑ y ∈ Sᶜ.erase x, if (lift τ).SameCycle x y then (1 : ℝ) else 0) + 1 := by
        intro x hx
        rw [← Finset.sum_add_sum_compl S (fun y => if (lift τ).SameCycle x y then (1 : ℝ) else 0)]
        have hcross : (∑ y ∈ S, if (lift τ).SameCycle x y then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          have hns := gluePerm_not_sameCycle_cross S σS (eC.symm.permCongr τ) hy
            (Finset.mem_compl.mp hx)
          rw [ite_eq_right_iff]
          intro h; exact absurd h.symm hns
        rw [hcross, zero_add, ← Finset.add_sum_erase Sᶜ _ hx]
        simp only [Equiv.Perm.SameCycle.refl, ite_true, add_comm]
      rw [Finset.sum_congr rfl hSc, Finset.sum_add_distrib]
      ring
    dsimp only [mainQ]
    rw [hmain_eq, ← mul_sub, hdiff_sum]
    constructor
    · refine mul_nonneg (by positivity) (add_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        (Finset.sum_nonneg fun _ _ => zero_le_one))
    · have h1 : (∑ x ∈ S, ∑ y : X l, if (lift τ).SameCycle x y then (1 : ℝ) else 0) ≤
          (S.card : ℝ) * (V l : ℝ) := by
        calc _ ≤ ∑ _x ∈ S, ∑ _y : X l, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = (S.card : ℝ) * (V l : ℝ) := by simp [card_X l]
      have h2 : (∑ _x ∈ Sᶜ, (1 : ℝ)) ≤ (V l : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (show Sᶜ.card ≤ V l by rw [← card_X l]; exact Finset.card_le_univ _)
      calc (1 / (V l : ℝ) ^ 2) *
            ((∑ x ∈ S, ∑ y : X l, if (lift τ).SameCycle x y then (1 : ℝ) else 0) +
              ∑ _x ∈ Sᶜ, (1 : ℝ))
          ≤ (1 / (V l : ℝ) ^ 2) * ((S.card : ℝ) * (V l : ℝ) + (V l : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 / (V l : ℝ) + (S.card : ℝ) / (V l : ℝ) := by
            field_simp [hV_pos.ne']; ring
        _ ≤ 1 / (V l : ℝ) + δ := by linarith
  have hfib_num :
      (∑ π ∈ Fib, f π * Q2_prob l π * (qSame l π - 1 / 3)) =
      f π0 * cQ * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * (qSame l (lift τ) - 1 / 3) := by
    have h1 : (∑ π ∈ Fib, f π * Q2_prob l π * (qSame l π - 1 / 3)) =
        ∑ τ ∈ longPermSet M n, f (lift τ) * Q2_prob l (lift τ) * (qSame l (lift τ) - 1 / 3) := by
      symm
      refine Finset.sum_nbij lift hlift_mem ?_ ?_ (fun _ _ => rfl)
      · intro τ₁ h₁ τ₂ h₂ h; exact hlift_inj τ₁ h₁ τ₂ h₂ h
      · intro π hπ; obtain ⟨τ, hτ, rfl⟩ := hlift_surj π hπ; exact ⟨τ, hτ, rfl⟩
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [hf_const (lift τ) (hlift_mem τ hτ), hQ2_lift τ]
    ring
  have hfib_mass :
      (∑ π ∈ Fib, f π * Q2_prob l π) =
      f π0 * cQ * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) := by
    have h1 : (∑ π ∈ Fib, f π * Q2_prob l π) =
        ∑ τ ∈ longPermSet M n, f (lift τ) * Q2_prob l (lift τ) := by
      symm
      refine Finset.sum_nbij lift hlift_mem ?_ ?_ (fun _ _ => rfl)
      · intro τ₁ h₁ τ₂ h₂ h; exact hlift_inj τ₁ h₁ τ₂ h₂ h
      · intro π hπ; obtain ⟨τ, hτ, rfl⟩ := hlift_surj π hπ; exact ⟨τ, hτ, rfl⟩
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [hf_const (lift τ) (hlift_mem τ hτ), hQ2_lift τ]
    ring
  rw [hfib_num, hfib_mass, abs_mul, abs_of_nonneg (mul_nonneg (hf_nonneg π0) hcQ_pos.le)]
  have hcore := ewens_fiber_core_bound l M n δ ε hδ0 hδ1 hn2 hMn hn_ge hn_le hps_err
    (fun τ => qSame l (lift τ)) hqSame_decomp
  calc f π0 * cQ * |∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ) * (qSame l (lift τ) - 1 / 3)|
      ≤ f π0 * cQ * ((ε + 4 * δ + 2 / (V l : ℝ)) * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ)) :=
        mul_le_mul_of_nonneg_left hcore (mul_nonneg (hf_nonneg π0) hcQ_pos.le)
    _ = (ε + 4 * δ + 2 / (V l : ℝ)) * (f π0 * cQ * ∑ τ ∈ longPermSet M n, (2 : ℝ) ^ (cycCountP τ)) := by
        ring

/-- Master fiberwise conditional expectation bound for qSame under any nonnegative function
of (C_1, ..., C_M) times Q2_prob. -/
theorem short_cycle_fiber_qSame_bound (l M : ℕ) (f : Equiv.Perm (X l) → ℝ)
    (hf_nonneg : ∀ π, 0 ≤ f π)
    (hf_short : ∀ π₁ π₂, (∀ k ≤ M, shortCycleCount l k π₁ = shortCycleCount l k π₂) →
      f π₁ = f π₂)
    (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε)
    (hM_big : ∀ n : ℕ, ((1 - δ) * (V l : ℝ) ≤ (n : ℝ)) → n ≤ V l →
      2 ≤ n ∧ M < n ∧ |ewensPSame M n - 1 / 3| ≤ ε) :
    |∑ π : Equiv.Perm (X l), f π * Q2_prob l π * (qSame l π - 1 / 3)| ≤
      (ε + 4 * δ + 2 / (V l : ℝ)) * (∑ π : Equiv.Perm (X l), f π * Q2_prob l π) +
      (1 / δ) * (∑ π : Equiv.Perm (X l), f π * Q2_prob l π * shortCycleMass l M π) := by
  let GoodM := (Finset.univ : Finset (Equiv.Perm (X l))).filter (fun π => shortCycleMass l M π ≤ δ)
  let BadM := (Finset.univ : Finset (Equiv.Perm (X l))).filter (fun π => ¬ shortCycleMass l M π ≤ δ)
  have hsplit_sum :
      (∑ π : Equiv.Perm (X l), f π * Q2_prob l π * (qSame l π - 1 / 3)) =
      (∑ π ∈ GoodM, f π * Q2_prob l π * (qSame l π - 1 / 3)) +
      (∑ π ∈ BadM, f π * Q2_prob l π * (qSame l π - 1 / 3)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun π => shortCycleMass l M π ≤ δ) _).symm
  rw [hsplit_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · let Keys := GoodM.image (shortKey l M)
    rw [← Finset.sum_fiberwise_of_maps_to (g := shortKey l M) (t := Keys)
      (fun π hπ => Finset.mem_image_of_mem (shortKey l M) hπ)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hfib_bound : ∀ K ∈ Keys,
        |∑ π ∈ GoodM.filter (fun π => shortKey l M π = K), f π * Q2_prob l π * (qSame l π - 1 / 3)| ≤
        (ε + 4 * δ + 2 / (V l : ℝ)) *
          ∑ π ∈ GoodM.filter (fun π => shortKey l M π = K), f π * Q2_prob l π := by
      intro K hK
      obtain ⟨π0, hπ0_mem, rfl⟩ := Finset.mem_image.mp hK
      exact short_cycle_single_fiber_bound l M f hf_nonneg hf_short δ ε hδ0 hδ1 hε π0
        (Finset.mem_filter.mp hπ0_mem).2 hM_big
    calc (∑ K ∈ Keys, |∑ π ∈ GoodM.filter (fun π => shortKey l M π = K),
            f π * Q2_prob l π * (qSame l π - 1 / 3)|)
        ≤ ∑ K ∈ Keys, (ε + 4 * δ + 2 / (V l : ℝ)) *
            ∑ π ∈ GoodM.filter (fun π => shortKey l M π = K), f π * Q2_prob l π :=
          Finset.sum_le_sum hfib_bound
      _ = (ε + 4 * δ + 2 / (V l : ℝ)) * ∑ π ∈ GoodM, f π * Q2_prob l π := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (g := shortKey l M) (t := Keys)
            (fun π hπ => Finset.mem_image_of_mem (shortKey l M) hπ)]
      _ ≤ (ε + 4 * δ + 2 / (V l : ℝ)) * ∑ π : Equiv.Perm (X l), f π * Q2_prob l π := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun π _ _ => mul_nonneg (hf_nonneg π) (Q2_prob_nonneg l π)
  · calc |∑ π ∈ BadM, f π * Q2_prob l π * (qSame l π - 1 / 3)|
        ≤ ∑ π ∈ BadM, |f π * Q2_prob l π * (qSame l π - 1 / 3)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ π ∈ BadM, (1 / δ) * (f π * Q2_prob l π * shortCycleMass l M π) := by
          refine Finset.sum_le_sum fun π hπ => ?_
          have hgt : δ < shortCycleMass l M π := lt_of_not_ge (Finset.mem_filter.mp hπ).2
          have hfq : 0 ≤ f π * Q2_prob l π := mul_nonneg (hf_nonneg π) (Q2_prob_nonneg l π)
          rw [abs_mul, abs_of_nonneg hfq]
          have hqabs : |qSame l π - 1 / 3| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [qSame_nonneg l π, qSame_le_one l π]
          have h1le : 1 ≤ (1 / δ) * shortCycleMass l M π := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ0]
            linarith
          calc f π * Q2_prob l π * |qSame l π - 1 / 3|
              ≤ f π * Q2_prob l π * 1 := mul_le_mul_of_nonneg_left hqabs hfq
            _ ≤ f π * Q2_prob l π * ((1 / δ) * shortCycleMass l M π) :=
                mul_le_mul_of_nonneg_left h1le hfq
            _ = (1 / δ) * (f π * Q2_prob l π * shortCycleMass l M π) := by ring
      _ = (1 / δ) * ∑ π ∈ BadM, f π * Q2_prob l π * shortCycleMass l M π := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / δ) * ∑ π : Equiv.Perm (X l), f π * Q2_prob l π * shortCycleMass l M π := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun π _ _ => ?_
          refine mul_nonneg (mul_nonneg (hf_nonneg π) (Q2_prob_nonneg l π)) ?_
          unfold shortCycleMass
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

end FerroBridge
