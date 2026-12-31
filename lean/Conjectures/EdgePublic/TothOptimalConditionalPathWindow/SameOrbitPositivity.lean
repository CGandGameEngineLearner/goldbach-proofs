import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ClockCoupling
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TwoPointCoupling

/-!
# Strict Positivity `0 < same x y` from `0 < sep x y`

This module proves `same_pos_of_sep_pos`: `0 < sep x y → 0 < same x y` via a palindrome swap
sequence along a simple lattice path from `x` to `v = (π β)⁻¹ y` and finite-clock independence
from `hcount_law`.
-/

namespace TothOCW

open scoped BigOperators
open MeasureTheory
open Classical

noncomputable section

lemma segPerm_add {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (a k₁ k₂ : ℕ) (h : a + (k₁ + k₂) ≤ numLayers d N) :
    segPerm hL hd ω a (k₁ + k₂) h =
      segPerm hL hd ω (a + k₁) k₂ (by omega) * segPerm hL hd ω a k₁ (by omega) := by
  induction k₂ with
  | zero =>
    simp [segPerm]
  | succ k₂ ih =>
    have hidx : (⟨a + (k₁ + k₂), by omega⟩ : Fin (numLayers d N)) =
        ⟨a + k₁ + k₂, by omega⟩ := Fin.ext (by dsimp; omega)
    change layerPerm hL hd ω ⟨a + (k₁ + k₂), by omega⟩ * segPerm hL hd ω a (k₁ + k₂) (by omega) =
      (layerPerm hL hd ω ⟨a + k₁ + k₂, by omega⟩ * segPerm hL hd ω (a + k₁) k₂ (by omega)) *
        segPerm hL hd ω a k₁ (by omega)
    rw [ih (by omega), hidx, mul_assoc]


/-! ## Section 3: Strict Positivity `0 < sep x y → 0 < same x y` -/

/-- Simple nearest-neighbor path in `ℤ^d` from `x` to `v` when `x ≠ v`. -/
private lemma exists_simple_lattice_path {d : ℕ} (x v : Fin d → ℤ) (hxv : x ≠ v) :
    ∃ (r : ℕ) (_hr : 1 ≤ r) (z : Fin (r + 1) → (Fin d → ℤ)) (e : Fin r → ((Fin d → ℤ) × Fin d)),
      z 0 = x ∧ z ⟨r, Nat.lt_succ_self r⟩ = v ∧ Function.Injective z ∧
      ∀ i : Fin r,
        (z i.castSucc = (e i).1 ∧ z i.succ = tipZ (e i)) ∨
        (z i.castSucc = tipZ (e i) ∧ z i.succ = (e i).1) := by
  let L1 : (Fin d → ℤ) → (Fin d → ℤ) → ℕ := fun a b => ∑ i : Fin d, (b i - a i).natAbs
  have hL1_eq0 : ∀ a b, L1 a b = 0 ↔ a = b := by
    intro a b; dsimp only [L1]; rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h; ext i; have := h i (Finset.mem_univ i); omega
    · intro h i _; rw [h, sub_self, Int.natAbs_zero]
  have aux : ∀ n : ℕ, 1 ≤ n → ∀ a : Fin d → ℤ, L1 a v = n →
      ∃ (z : Fin (n + 1) → (Fin d → ℤ)) (e : Fin n → ((Fin d → ℤ) × Fin d)),
        z 0 = a ∧ z ⟨n, Nat.lt_succ_self n⟩ = v ∧
        (∀ k : Fin (n + 1), L1 (z k) v = n - k.val) ∧
        ∀ i : Fin n,
          (z i.castSucc = (e i).1 ∧ z i.succ = tipZ (e i)) ∨
          (z i.castSucc = tipZ (e i) ∧ z i.succ = (e i).1) := by
    intro n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _ a ha
      have hne : a ≠ v := by intro h; rw [h, (hL1_eq0 v v).mpr rfl] at ha; omega
      have hex : ∃ j : Fin d, a j ≠ v j := by by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨j, hj⟩ := hex
      let a' : Fin d → ℤ := if a j < v j then tipZ (a, j) else prevZ a j
      let e0 : (Fin d → ℤ) × Fin d := if a j < v j then (a, j) else (prevZ a j, j)
      have ha'_edge : (a = e0.1 ∧ a' = tipZ e0) ∨ (a = tipZ e0 ∧ a' = e0.1) := by
        dsimp only [a', e0]; split_ifs
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨(tipZ_prevZ a j).symm, rfl⟩
      have hL1_step : L1 a' v = n := by
        have hdiff : ∀ i : Fin d, (v i - a' i).natAbs =
            if i = j then (v j - a j).natAbs - 1 else (v i - a i).natAbs := by
          intro i; dsimp only [a']
          by_cases hlt : a j < v j
          · simp only [hlt, ite_true, tipZ]
            by_cases heq : i = j
            · subst heq; simp only [ite_true]; omega
            · simp only [heq, ite_false, add_zero]
          · simp only [hlt, ite_false, prevZ]
            by_cases heq : i = j
            · subst heq; simp only [ite_true]; omega
            · simp only [heq, ite_false, sub_zero]
        have hsum_eq : L1 a' v + 1 = L1 a v := by
          dsimp only [L1]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ (fun i => (v i - a i).natAbs) (Finset.mem_univ j)]
          have hrest : ∑ i ∈ Finset.univ.erase j, (v i - a' i).natAbs =
              ∑ i ∈ Finset.univ.erase j, (v i - a i).natAbs := by
            apply Finset.sum_congr rfl; intro i hi
            rw [hdiff i, ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_erase.mp hi).1)]
          rw [hrest, hdiff j]; simp only [ite_true]
          have hpos : 1 ≤ (v j - a j).natAbs := by omega
          omega
        omega
      by_cases hn0 : n = 0
      · subst hn0
        have ha'v : a' = v := (hL1_eq0 a' v).mp hL1_step
        refine ⟨fun k => if k.val = 0 then a else v, fun _ => e0, by simp, by simp, ?_, ?_⟩
        · intro k; fin_cases k
          · simpa using ha
          · simp [(hL1_eq0 v v).mpr rfl]
        · intro i; fin_cases i; simpa [ha'v] using ha'_edge
      · obtain ⟨z', e', hz'0, hz'n, hz'dist, hz'e⟩ := ih (by omega) a' hL1_step
        refine ⟨Fin.cons a z', Fin.cons e0 e', by simp, ?_, ?_, ?_⟩
        · have : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ := rfl
          rw [this, Fin.cons_succ]; exact hz'n
        · intro k; refine Fin.cases ?_ ?_ k
          · simpa using ha
          · intro j; rw [Fin.cons_succ, Fin.val_succ, hz'dist j]; omega
        · intro i; refine Fin.cases ?_ ?_ i
          · simpa [Fin.cons_zero, Fin.cons_succ, hz'0] using ha'_edge
          · intro j; simpa [Fin.cons_succ] using hz'e j
  have hL1_pos : 1 ≤ L1 x v := by
    by_contra h0; exact hxv ((hL1_eq0 x v).mp (by omega))
  obtain ⟨z, e, hz0, hzr, hzdist, hze⟩ := aux (L1 x v) hL1_pos x rfl
  refine ⟨L1 x v, hL1_pos, z, e, hz0, hzr, ?_, hze⟩
  intro a b hab
  have hda := hzdist a
  have hdb := hzdist b
  rw [hab] at hda
  have ha_le : a.val ≤ L1 x v := by omega
  have hb_le : b.val ≤ L1 x v := by omega
  exact Fin.ext (by omega)

/-- Product of permutations in chronological order `0, 1, ..., m-1` (right-to-left composition). -/
private def prodChron {α : Type*} {m : ℕ} (f : Fin m → Equiv.Perm α) : Equiv.Perm α :=
  Fin.foldl m (fun acc i => f i * acc) 1

private lemma prodChron_succ {α : Type*} {m : ℕ} (f : Fin (m + 1) → Equiv.Perm α) :
    prodChron f = f (Fin.last m) * prodChron (fun i : Fin m => f i.castSucc) := by
  unfold prodChron; exact Fin.foldl_succ_last _ _

private lemma prodChron_congr {α : Type*} {m n : ℕ} (h : m = n)
    (f : Fin m → Equiv.Perm α) (g : Fin n → Equiv.Perm α)
    (hfg : ∀ i : Fin m, f i = g ⟨i.val, h ▸ i.isLt⟩) :
    prodChron f = prodChron g := by
  subst h; congr 1; funext i; exact hfg i

private lemma prodChron_cons {α : Type*} {m : ℕ} (g : Equiv.Perm α) (f : Fin m → Equiv.Perm α) :
    prodChron (Fin.cons g f) = prodChron f * g := by
  induction m with
  | zero =>
    unfold prodChron; simp [Fin.foldl_succ]
  | succ m ih =>
    conv_lhs => rw [prodChron_succ]
    conv_rhs => rw [prodChron_succ]
    have h1 : (Fin.cons (α := fun _ => Equiv.Perm α) g f) (Fin.last (m + 1)) = f (Fin.last m) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have h2 : (fun i : Fin (m + 1) => Fin.cons (α := fun _ => Equiv.Perm α) g f i.castSucc) =
        Fin.cons (α := fun _ => Equiv.Perm α) g (fun i : Fin m => f i.castSucc) := by
      funext i; refine Fin.cases (by simp) (fun j => by simp) i
    rw [h1, h2, ih (fun i : Fin m => f i.castSucc), mul_assoc]

/-- Palindrome swap product along an injective path `z : Fin (r + 1) → α` equals `Equiv.swap (z 0) (z r)`! -/
private lemma palindrome_swap {α : Type*} [DecidableEq α] :
    ∀ (r : ℕ) (_hr : 1 ≤ r) (z : Fin (r + 1) → α), Function.Injective z →
      prodChron (fun j : Fin (2 * r - 1) =>
        let idx : Fin r := if h : j.val < r then ⟨j.val, h⟩ else ⟨2 * r - 2 - j.val, by omega⟩
        Equiv.swap (z idx.castSucc) (z idx.succ)) =
      Equiv.swap (z 0) (z ⟨r, Nat.lt_succ_self r⟩) := by
  intro r; induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _ z hz
    by_cases hr0 : r = 0
    · subst hr0
      unfold prodChron; simp [Fin.foldl_succ]
    · let z' : Fin (r + 1) → α := fun k => z k.succ
      have hz' : Function.Injective z' := fun a b h => Fin.succ_injective _ (hz h)
      have hmid := ih (by omega) z' hz'
      let f : Fin (2 * (r + 1) - 1) → Equiv.Perm α := fun j =>
        let idx : Fin (r + 1) := if h : j.val < r + 1 then ⟨j.val, h⟩ else ⟨2 * (r + 1) - 2 - j.val, by omega⟩
        Equiv.swap (z idx.castSucc) (z idx.succ)
      let f_mid : Fin (2 * r - 1) → Equiv.Perm α := fun j =>
        let idx : Fin r := if h : j.val < r then ⟨j.val, h⟩ else ⟨2 * r - 2 - j.val, by omega⟩
        Equiv.swap (z' idx.castSucc) (z' idx.succ)
      have hlen : 2 * (r + 1) - 1 = (2 * r - 1) + 1 + 1 := by omega
      have hprod_eq : prodChron f = Equiv.swap (z 0) (z 1) * (prodChron f_mid * Equiv.swap (z 0) (z 1)) := by
        let g : Fin ((2 * r - 1) + 1 + 1) → Equiv.Perm α := fun j => f ⟨j.val, by omega⟩
        have hfg : prodChron f = prodChron g :=
          prodChron_congr hlen f g (fun i => rfl)
        rw [hfg, prodChron_succ]
        have hlast : g (Fin.last ((2 * r - 1) + 1)) = Equiv.swap (z 0) (z 1) := by
          dsimp only [g, f, Fin.last]
          have hnlt : ¬ ((2 * r - 1) + 1 < r + 1) := by omega
          simp only [hnlt, dite_false]
          have h0 : (⟨2 * (r + 1) - 2 - ((2 * r - 1) + 1), by omega⟩ : Fin (r + 1)) = 0 :=
            Fin.ext (by dsimp; omega)
          rw [h0]; rfl
        rw [hlast]; congr 1
        have hcons : (fun i : Fin ((2 * r - 1) + 1) => g i.castSucc) = Fin.cons (Equiv.swap (z 0) (z 1)) f_mid := by
          funext i; refine Fin.cases ?_ ?_ i
          · dsimp only [g, f, Fin.cons_zero]
            have hlt : 0 < r + 1 := by omega
            simp only [Fin.val_castSucc, Fin.val_zero, hlt]; rfl
          · intro j
            rw [Fin.cons_succ]; dsimp only [g, f, f_mid, z']
            by_cases hj : j.val < r
            · have hj1 : j.val + 1 < r + 1 := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, hj, hj1, dite_true]
              congr 1
            · have hj1 : ¬ (j.val + 1 < r + 1) := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, hj, hj1, dite_false]
              congr 1 <;> apply congrArg z <;> exact Fin.ext (by dsimp; omega)
        rw [hcons, prodChron_cons]
      rw [hprod_eq, hmid]
      -- Conjugate `Equiv.swap (z 1) (z (r+1))` by `τ = Equiv.swap (z 0) (z 1)`:
      have hne0 : z 0 ≠ z ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := fun h => by
        have := congrArg Fin.val (hz h); simp at this
      have hne1 : z 1 ≠ z ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := fun h => by
        have := congrArg Fin.val (hz h); simp at this; omega
      have hconj : Equiv.swap (z 0) (z 1) * (Equiv.swap (z 1) (z ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) *
          Equiv.swap (z 0) (z 1)) = Equiv.swap (z 0) (z ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) := by
        ext a
        simp only [Equiv.Perm.mul_apply]
        by_cases ha0 : a = z 0
        · subst ha0; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne0.symm hne1.symm]
        · by_cases ha1 : a = z 1
          · subst ha1
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha0) hne0,
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha0 hne1]
          · by_cases har : a = z ⟨r + 1, Nat.lt_succ_self (r + 1)⟩
            · subst har; simp [Equiv.swap_apply_of_ne_of_ne hne0.symm hne1.symm, Equiv.swap_apply_right]
            · simp [Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_of_ne_of_ne ha1 har,
                Equiv.swap_apply_of_ne_of_ne ha0 har]
      exact hconj

/-- Independence of an exact-count event on a finite family of rectangles `I₁` from a boolean-indicator
event on a disjoint finite family of rectangles `I₂`, directly from `hcount_law`! -/
private lemma prob_exact_inter_bool_eq_mul {d : ℕ} {β : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (S₁ : Finset ι₁) (e₁ : ι₁ → ((Fin d → ℤ) × Fin d)) (a₁ b₁ : ι₁ → ℝ) (k₁ : ι₁ → ℕ)
    (S₂ : Finset ι₂) (e₂ : ι₂ → ((Fin d → ℤ) × Fin d)) (a₂ b₂ : ι₂ → ℝ) (h_len : ℝ)
    (h1_ran : ∀ i ∈ S₁, 0 ≤ a₁ i ∧ a₁ i < b₁ i ∧ b₁ i ≤ β)
    (h2_ran : ∀ j ∈ S₂, 0 ≤ a₂ j ∧ a₂ j < b₂ j ∧ b₂ j ≤ β ∧ b₂ j - a₂ j = h_len)
    (h1_disj : ∀ i ∈ S₁, ∀ i' ∈ S₁, i ≠ i' → e₁ i = e₁ i' → b₁ i ≤ a₁ i' ∨ b₁ i' ≤ a₁ i)
    (h2_disj : ∀ j ∈ S₂, ∀ j' ∈ S₂, j ≠ j' → e₂ j = e₂ j' → b₂ j ≤ a₂ j' ∨ b₂ j' ≤ a₂ j)
    (h12_disj : ∀ i ∈ S₁, ∀ j ∈ S₂, e₁ i = e₂ j → b₁ i ≤ a₂ j ∨ b₂ j ≤ a₁ i)
    (flag : ι₂ → Bool) :
    let count := fun e s t ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
    let E₁ : Set Ω := {ω | ∀ i ∈ S₁, count (e₁ i) (a₁ i) (b₁ i) ω = k₁ i}
    let E₂ : Set Ω := {ω | ∀ j ∈ S₂, (0 < count (e₂ j) (a₂ j) (b₂ j) ω) ↔ flag j = true}
    (μ (E₁ ∩ E₂)).toReal =
      (∏ i ∈ S₁, Real.exp (-(b₁ i - a₁ i)) * (b₁ i - a₁ i) ^ k₁ i / (Nat.factorial (k₁ i) : ℝ)) *
      (∏ j ∈ S₂, if flag j = true then 1 - Real.exp (-h_len) else Real.exp (-h_len)) := by
  intro count E₁ E₂
  -- Induct on the number of `true` flags in `S₂`:
  suffices hmain : ∀ (m : ℕ) (S₂' : Finset ι₂) (fl : ι₂ → Bool),
      S₂' ⊆ S₂ → (S₂'.filter (fun j => fl j = true)).card = m →
      (μ (E₁ ∩ {ω | ∀ j ∈ S₂', (0 < count (e₂ j) (a₂ j) (b₂ j) ω) ↔ fl j = true})).toReal =
        (∏ i ∈ S₁, Real.exp (-(b₁ i - a₁ i)) * (b₁ i - a₁ i) ^ k₁ i / (Nat.factorial (k₁ i) : ℝ)) *
        (∏ j ∈ S₂', if fl j = true then 1 - Real.exp (-h_len) else Real.exp (-h_len)) from
    hmain (S₂.filter (fun j => flag j = true)).card S₂ flag Finset.Subset.rfl rfl
  intro m; induction m with
  | zero =>
    intro S₂' fl hsub hcard0
    have hall_f : ∀ j ∈ S₂', fl j = false := by
      intro j hj; by_contra hne
      have ht : fl j = true := Bool.eq_true_of_not_eq_false hne
      have hpos : 0 < (S₂'.filter (fun j => fl j = true)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ht⟩⟩
      omega
    -- Single call to `hcount_law` on `S₁ ⊕ S₂'`!
    let eqv : Fin (S₁.card + S₂'.card) ≃ (S₁ ⊕ S₂') :=
      ((Fintype.equivFin (S₁ ⊕ S₂')).trans (finCongr (by simp))).symm
    let edgeAll : Fin (S₁.card + S₂'.card) → ((Fin d → ℤ) × Fin d) := fun idx =>
      match eqv idx with | Sum.inl i => e₁ i.1 | Sum.inr j => e₂ j.1
    let aAll : Fin (S₁.card + S₂'.card) → ℝ := fun idx =>
      match eqv idx with | Sum.inl i => a₁ i.1 | Sum.inr j => a₂ j.1
    let bAll : Fin (S₁.card + S₂'.card) → ℝ := fun idx =>
      match eqv idx with | Sum.inl i => b₁ i.1 | Sum.inr j => b₂ j.1
    let kAll : Fin (S₁.card + S₂'.card) → ℕ := fun idx =>
      match eqv idx with | Sum.inl i => k₁ i.1 | Sum.inr _ => 0
    have hset_eq : E₁ ∩ {ω | ∀ j ∈ S₂', (0 < count (e₂ j) (a₂ j) (b₂ j) ω) ↔ fl j = true} =
        {ω | ∀ idx : Fin (S₁.card + S₂'.card), count (edgeAll idx) (aAll idx) (bAll idx) ω = kAll idx} := by
      ext ω; simp only [Set.mem_inter_iff, E₁, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ idx
        cases hq : eqv idx with
        | inl i => simpa [edgeAll, aAll, bAll, kAll, hq] using h1 i.1 i.2
        | inr j =>
          have hj := h2 j.1 j.2; rw [hall_f j.1 j.2] at hj
          have h0 : count (e₂ j.1) (a₂ j.1) (b₂ j.1) ω = 0 := by
            by_contra hne; exact (hj.mp (Nat.pos_of_ne_zero hne)) |> Bool.noConfusion
          simpa [edgeAll, aAll, bAll, kAll, hq] using h0
      · intro hall; constructor
        · intro i hi
          have h := hall (eqv.symm (Sum.inl ⟨i, hi⟩))
          simpa [edgeAll, aAll, bAll, kAll] using h
        · intro j hj
          have h := hall (eqv.symm (Sum.inr ⟨j, hj⟩))
          have h0 : count (e₂ j) (a₂ j) (b₂ j) ω = 0 := by simpa [edgeAll, aAll, bAll, kAll] using h
          simp [h0, hall_f j hj]
    rw [hset_eq, hcount_law _ edgeAll aAll bAll kAll]
    · let F : S₁ ⊕ S₂' → ℝ := fun s =>
        match s with
        | Sum.inl i => Real.exp (-(b₁ i.1 - a₁ i.1)) * (b₁ i.1 - a₁ i.1) ^ k₁ i.1 / (Nat.factorial (k₁ i.1) : ℝ)
        | Sum.inr j => Real.exp (-(b₂ j.1 - a₂ j.1)) * (b₂ j.1 - a₂ j.1) ^ 0 / (Nat.factorial 0 : ℝ)
      trans ∏ idx : Fin (S₁.card + S₂'.card), F (eqv idx)
      · apply Finset.prod_congr rfl; intro idx _; cases hq : eqv idx <;> simp [F, aAll, bAll, kAll, hq]
      · refine (Equiv.prod_comp eqv F).trans ?_
        rw [Fintype.prod_sum_type]
        congr 1
        · dsimp only [F]
          exact Finset.prod_coe_sort S₁
            (fun i => Real.exp (-(b₁ i - a₁ i)) * (b₁ i - a₁ i) ^ k₁ i / (Nat.factorial (k₁ i) : ℝ))
        · dsimp only [F]
          rw [Finset.prod_coe_sort S₂'
            (fun j => Real.exp (-(b₂ j - a₂ j)) * (b₂ j - a₂ j) ^ 0 / (Nat.factorial 0 : ℝ))]
          apply Finset.prod_congr rfl; intro j hj
          rw [hall_f j hj, (h2_ran j (hsub hj)).2.2.2]; simp
    · intro idx; cases hq : eqv idx with
      | inl i => simpa [aAll, bAll, hq] using h1_ran i.1 i.2
      | inr j =>
        have hr := h2_ran j.1 (hsub j.2)
        simpa [aAll, bAll, hq] using ⟨hr.1, hr.2.1, hr.2.2.1⟩
    · intro idx₁ idx₂ hne heq
      have hne' : eqv idx₁ ≠ eqv idx₂ := fun h => hne (eqv.injective h)
      cases hq1 : eqv idx₁ with
      | inl i₁ =>
        cases hq2 : eqv idx₂ with
        | inl i₂ =>
          have hne_i : i₁.1 ≠ i₂.1 := fun h => hne' (by rw [hq1, hq2]; exact congrArg Sum.inl (Subtype.ext h))
          simpa [aAll, bAll, hq1, hq2] using h1_disj i₁.1 i₁.2 i₂.1 i₂.2 hne_i (by simpa [edgeAll, hq1, hq2] using heq)
        | inr j₂ =>
          simpa [aAll, bAll, hq1, hq2] using h12_disj i₁.1 i₁.2 j₂.1 (hsub j₂.2) (by simpa [edgeAll, hq1, hq2] using heq)
      | inr j₁ =>
        cases hq2 : eqv idx₂ with
        | inl i₂ =>
          have h := h12_disj i₂.1 i₂.2 j₁.1 (hsub j₁.2) (by simpa [edgeAll, hq1, hq2] using heq.symm)
          simpa [aAll, bAll, hq1, hq2] using h.symm
        | inr j₂ =>
          have hne_j : j₁.1 ≠ j₂.1 := fun h => hne' (by rw [hq1, hq2]; exact congrArg Sum.inr (Subtype.ext h))
          simpa [aAll, bAll, hq1, hq2] using h2_disj j₁.1 (hsub j₁.2) j₂.1 (hsub j₂.2) hne_j (by simpa [edgeAll, hq1, hq2] using heq)
  | succ m ih =>
    intro S₂' fl hsub hcard
    have hne_f : (S₂'.filter (fun j => fl j = true)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀f⟩ := hne_f
    have hj₀S : j₀ ∈ S₂' := (Finset.mem_filter.mp hj₀f).1
    have hj₀t : fl j₀ = true := (Finset.mem_filter.mp hj₀f).2
    let S₂'' := S₂'.erase j₀
    let fl₀ : ι₂ → Bool := Function.update fl j₀ false
    have hsub'' : S₂'' ⊆ S₂ := (Finset.erase_subset j₀ S₂').trans hsub
    have hcard'' : (S₂''.filter (fun j => fl j = true)).card = m := by
      have h1 : S₂''.filter (fun j => fl j = true) = (S₂'.filter (fun j => fl j = true)).erase j₀ := by
        ext j; simp only [S₂'', Finset.mem_filter, Finset.mem_erase]; tauto
      rw [h1, Finset.card_erase_of_mem hj₀f, hcard]; omega
    have hcard0 : (S₂'.filter (fun j => fl₀ j = true)).card = m := by
      have h1 : S₂'.filter (fun j => fl₀ j = true) = S₂''.filter (fun j => fl j = true) := by
        ext j; by_cases hj : j = j₀
        · subst hj; simp [S₂'', fl₀]
        · simp [S₂'', fl₀, hj]
      rw [h1, hcard'']
    let A := E₁ ∩ {ω | ∀ j ∈ S₂'', (0 < count (e₂ j) (a₂ j) (b₂ j) ω) ↔ fl j = true}
    let A_pos := E₁ ∩ {ω | ∀ j ∈ S₂', (0 < count (e₂ j) (a₂ j) (b₂ j) ω) ↔ fl j = true}
    let A_zero := E₁ ∩ {ω | ∀ j ∈ S₂', (0 < count (e₂ j) (a₂ j) (b₂ j) ω) ↔ fl₀ j = true}
    have hA_union : A = A_pos ∪ A_zero := by
      ext ω; simp only [A, A_pos, A_zero, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hpos : 0 < count (e₂ j₀) (a₂ j₀) (b₂ j₀) ω
        · left; refine ⟨h1, fun j hj => ?_⟩
          by_cases he : j = j₀
          · subst he; simp [hpos, hj₀t]
          · exact h2 j (Finset.mem_erase.mpr ⟨he, hj⟩)
        · right; refine ⟨h1, fun j hj => ?_⟩
          by_cases he : j = j₀
          · subst he; simp [hpos, fl₀]
          · simp only [fl₀, Function.update_of_ne he]; exact h2 j (Finset.mem_erase.mpr ⟨he, hj⟩)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, fun j hj => h2 j (Finset.mem_of_mem_erase hj)⟩
        · exact ⟨h1, fun j hj => by have := h2 j (Finset.mem_of_mem_erase hj); simpa [fl₀, (Finset.mem_erase.mp hj).1] using this⟩
    have hA_disj : Disjoint A_pos A_zero := by
      rw [Set.disjoint_left]; intro ω hp hz
      have h1 := (hp.2 j₀ hj₀S).mpr hj₀t
      have h2 := (hz.2 j₀ hj₀S).mp h1
      simp [fl₀] at h2
    have hAzero_meas : MeasurableSet A_zero := by
      have hE1_m : MeasurableSet E₁ := by
        have heq : E₁ = ⋂ i ∈ S₁, (fun ω => count (e₁ i) (a₁ i) (b₁ i) ω) ⁻¹' {k₁ i} := by ext ω; simp [E₁]
        rw [heq]; exact Finset.measurableSet_biInter _ (fun i _ => hcount_m _ _ _ MeasurableSet.of_discrete)
      have hE2_m : MeasurableSet {ω | ∀ j ∈ S₂', (0 < count (e₂ j) (a₂ j) (b₂ j) ω) ↔ fl₀ j = true} := by
        have heq : {ω | ∀ j ∈ S₂', (0 < count (e₂ j) (a₂ j) (b₂ j) ω) ↔ fl₀ j = true} =
            ⋂ j ∈ S₂', if fl₀ j = true then (fun ω => count (e₂ j) (a₂ j) (b₂ j) ω) ⁻¹' {k | 0 < k}
              else (fun ω => count (e₂ j) (a₂ j) (b₂ j) ω) ⁻¹' {0} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          refine forall₂_congr (fun j _ => ?_); cases fl₀ j <;> simp [Nat.pos_iff_ne_zero]
        rw [heq]; exact Finset.measurableSet_biInter _ (fun j _ => by
          split_ifs <;> exact hcount_m _ _ _ MeasurableSet.of_discrete)
      exact hE1_m.inter hE2_m
    have hadd : (μ A).toReal = (μ A_pos).toReal + (μ A_zero).toReal := by
      rw [hA_union, measure_union hA_disj hAzero_meas,
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    have hA_val := ih S₂'' fl hsub'' hcard''
    have hA0_val := ih S₂' fl₀ hsub hcard0
    have hprod_S2 : (∏ j ∈ S₂', if fl j = true then 1 - Real.exp (-h_len) else Real.exp (-h_len)) =
        (1 - Real.exp (-h_len)) * (∏ j ∈ S₂'', if fl j = true then 1 - Real.exp (-h_len) else Real.exp (-h_len)) := by
      rw [← Finset.mul_prod_erase S₂' _ hj₀S, hj₀t]; simp [S₂'']
    have hprod_fl0 : (∏ j ∈ S₂', if fl₀ j = true then 1 - Real.exp (-h_len) else Real.exp (-h_len)) =
        Real.exp (-h_len) * (∏ j ∈ S₂'', if fl j = true then 1 - Real.exp (-h_len) else Real.exp (-h_len)) := by
      rw [← Finset.mul_prod_erase S₂' _ hj₀S]
      have hj0f : fl₀ j₀ = false := by simp [fl₀]
      rw [hj0f]; simp only [Bool.false_eq_true, ite_false]; congr 1
      apply Finset.prod_congr rfl; intro j hj
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp [fl₀, hne]
    rw [hprod_S2]; rw [hprod_fl0] at hA0_val
    linarith only [hadd, hA_val, hA0_val]

private lemma segPerm_eq_of_eq_pos {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) {a₁ a₂ k₁ k₂ : ℕ} (ha : a₁ = a₂) (hk : k₁ = k₂)
    (h₁ : a₁ + k₁ ≤ numLayers d N) (h₂ : a₂ + k₂ ≤ numLayers d N) :
    segPerm hL hd ω a₁ k₁ h₁ = segPerm hL hd ω a₂ k₂ h₂ := by
  subst ha; subst hk; rfl

private lemma segPerm_eq_of_layerPerm_eq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω₁ ω₂ : SwCfg d L N hd) (a k : ℕ) (hk : a + k ≤ numLayers d N)
    (hl : ∀ (i : ℕ) (hi : i < k),
      layerPerm hL hd ω₁ ⟨a + i, by omega⟩ = layerPerm hL hd ω₂ ⟨a + i, by omega⟩) :
    segPerm hL hd ω₁ a k hk = segPerm hL hd ω₂ a k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change layerPerm hL hd ω₁ ⟨a + k, by omega⟩ * segPerm hL hd ω₁ a k (by omega) =
      layerPerm hL hd ω₂ ⟨a + k, by omega⟩ * segPerm hL hd ω₂ a k (by omega)
    rw [hl k (Nat.lt_succ_self k), ih (by omega) (fun i hi => hl i (by omega))]

private lemma segPerm_eq_one_of_layerPerm_one {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (a k : ℕ) (hk : a + k ≤ numLayers d N)
    (hl : ∀ (i : ℕ) (hi : i < k), layerPerm hL hd ω ⟨a + i, by omega⟩ = 1) :
    segPerm hL hd ω a k hk = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change layerPerm hL hd ω ⟨a + k, by omega⟩ * segPerm hL hd ω a k (by omega) = 1
    rw [hl k (Nat.lt_succ_self k), ih (by omega) (fun i hi => hl i (by omega)), mul_one]

private lemma segPerm_split_disjoint_support {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωS ωQ ωI : SwCfg d L N hd) (S_set : Finset (Tor d L)) (k : ℕ) (hk : 0 + k ≤ numLayers d N)
    (hQ : ∀ (i : ℕ) (hi : i < k), ∀ u ∈ S_set, layerPerm hL hd ωQ ⟨i, by omega⟩ u = u)
    (hI : ∀ (i : ℕ) (hi : i < k), ∀ u ∉ S_set, layerPerm hL hd ωI ⟨i, by omega⟩ u = u)
    (hsplit : ∀ (i : ℕ) (hi : i < k),
      layerPerm hL hd ωS ⟨i, by omega⟩ = layerPerm hL hd ωQ ⟨i, by omega⟩ * layerPerm hL hd ωI ⟨i, by omega⟩) :
    segPerm hL hd ωS 0 k hk = segPerm hL hd ωQ 0 k hk * segPerm hL hd ωI 0 k hk := by
  have hcomm : ∀ (P_Q P_I : Equiv.Perm (Tor d L)),
      (∀ u ∈ S_set, P_Q u = u) → (∀ u ∉ S_set, P_I u = u) → P_I * P_Q = P_Q * P_I := by
    intro P_Q P_I h1 h2; apply Equiv.ext; intro u; simp only [Equiv.Perm.mul_apply]
    by_cases hu : u ∈ S_set
    · have hIu : P_I u ∈ S_set := by by_contra hn; exact hn ((P_I.injective (h2 _ hn)).symm ▸ hu)
      rw [h1 u hu, h1 _ hIu]
    · have hQu : P_Q u ∉ S_set := fun hin => hu (P_Q.injective (h1 _ hin) ▸ hin)
      rw [h2 u hu, h2 _ hQu]
  suffices h : (∀ u ∈ S_set, segPerm hL hd ωQ 0 k hk u = u) ∧
      (∀ u ∉ S_set, segPerm hL hd ωI 0 k hk u = u) ∧
      segPerm hL hd ωS 0 k hk = segPerm hL hd ωQ 0 k hk * segPerm hL hd ωI 0 k hk from h.2.2
  induction k with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl, by simp [segPerm]⟩
  | succ k ih =>
    obtain ⟨ihQ, ihI, ihS⟩ := ih (by omega) (fun i hi => hQ i (by omega))
      (fun i hi => hI i (by omega)) (fun i hi => hsplit i (by omega))
    have hidx : (⟨0 + k, by omega⟩ : Fin (numLayers d N)) = ⟨k, by omega⟩ := Fin.ext (zero_add k)
    refine ⟨fun u hu => ?_, fun u hu => ?_, ?_⟩
    · change layerPerm hL hd ωQ ⟨0 + k, by omega⟩ (segPerm hL hd ωQ 0 k (by omega) u) = u
      rw [hidx, ihQ u hu, hQ k (Nat.lt_succ_self k) u hu]
    · change layerPerm hL hd ωI ⟨0 + k, by omega⟩ (segPerm hL hd ωI 0 k (by omega) u) = u
      rw [hidx, ihI u hu, hI k (Nat.lt_succ_self k) u hu]
    · change layerPerm hL hd ωS ⟨0 + k, by omega⟩ * segPerm hL hd ωS 0 k (by omega) =
        (layerPerm hL hd ωQ ⟨0 + k, by omega⟩ * segPerm hL hd ωQ 0 k (by omega)) *
        (layerPerm hL hd ωI ⟨0 + k, by omega⟩ * segPerm hL hd ωI 0 k (by omega))
      rw [hidx, hsplit k (Nat.lt_succ_self k), ihS, mul_assoc,
        ← mul_assoc (layerPerm hL hd ωI ⟨k, by omega⟩),
        hcomm _ _ ihQ (hI k (Nat.lt_succ_self k)), mul_assoc, mul_assoc]

set_option maxHeartbeats 600000 in
private lemma det_swap_torus_perm {d L N R_path R_box r k_N N_init : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (hr1 : 1 ≤ r) (hkN_pos : 0 < k_N)
    (hR_le : R_path ≤ R_box) (hRL_strict : 2 * (R_box + 2) < L)
    (hNinit_mul : N_init = k_N * (2 * r - 1)) (hNinit_le : N_init ≤ N)
    {β δ_0 : ℝ} (hβ : 0 < β) (hNinit_time : (N_init : ℝ) * (β / (N : ℝ)) = δ_0)
    (x v : Fin d → ℤ) (z : Fin (r + 1) → Fin d → ℤ) (e_path : Fin r → ((Fin d → ℤ) × Fin d))
    (hz0 : z 0 = x) (hzr : z ⟨r, Nat.lt_succ_self r⟩ = v) (hz_inj : Function.Injective z)
    (hz_cube : ∀ i : Fin (r + 1), z i ∈ cubeZ (0 : Fin d → ℤ) R_path)
    (he_end : ∀ i : Fin r,
      (z i.castSucc = (e_path i).1 ∧ z i.succ = tipZ (e_path i)) ∨
      (z i.castSucc = tipZ (e_path i) ∧ z i.succ = (e_path i).1))
    (bells : ((Fin d → ℤ) × Fin d) → Finset ℝ) :
    let M_p : ℕ := 2 * r - 1
    let palIdx : Fin M_p → Fin r := fun j =>
      if h : j.val < r then ⟨j.val, h⟩ else ⟨2 * r - 2 - j.val, by dsimp only [M_p] at j; omega⟩
    let seq : Fin M_p → ((Fin d → ℤ) × Fin d) := fun j => e_path (palIdx j)
    let E_box : Finset ((Fin d → ℤ) × Fin d) :=
      (cubeZ (0 : Fin d → ℤ) (R_path + 1)).biUnion (fun w => Finset.univ.image (incEdge hd w))
    let subA : Fin M_p → ℝ := fun j => (j.val : ℝ) * (δ_0 / (M_p : ℝ))
    let subB : Fin M_p → ℝ := fun j => ((j.val + 1 : ℕ) : ℝ) * (δ_0 / (M_p : ℝ))
    let count : ((Fin d → ℤ) × Fin d) → ℝ → ℝ → ℕ :=
      fun e s t => ((bells e).filter (fun u => s < u ∧ u ≤ t)).card
    let discCfg : EdgeCfg d L N hd := fun e =>
      decide (0 < count (edgeOfSw e) ((roundOf e.1.1 : ℝ) * (β / (N : ℝ)))
        (((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))))
    let Sw_rest : Finset (EdgeSw d L N hd) :=
      Finset.univ.filter (fun sw => ¬ (roundOf sw.1.1 < N_init ∧ edgeOfSw sw ∈ E_box))
    let zeroInit : EdgeCfg d L N hd → EdgeCfg d L N hd :=
      fun ωe sw => if sw ∈ Sw_rest then ωe sw else false
    (∀ j : Fin M_p, ∀ e ∈ E_box, count e (subA j) (subB j) = if e = seq j then 1 else 0) →
    edgeTorusPerm hL hd discCfg = edgeTorusPerm hL hd (zeroInit discCfg) * Equiv.swap (redT x) (redT v) := by
  intro M_p palIdx seq E_box subA subB count discCfg Sw_rest zeroInit hSwap
  have hMp_pos : 0 < M_p := by dsimp only [M_p]; omega
  let Sw_init : Finset (EdgeSw d L N hd) :=
    Finset.univ.filter (fun sw => roundOf sw.1.1 < N_init ∧ edgeOfSw sw ∈ E_box)
  have he_mem_Ebox : ∀ i : Fin r, e_path i ∈ E_box := by
    intro i
    have htouch : touchesZ (e_path i) (z i.castSucc) := by
      rcases he_end i with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    obtain ⟨k, hk⟩ := (touchesZ_iff_incEdge hd (z i.castSucc) (e_path i)).mp htouch
    have hzc : z i.castSucc ∈ cubeZ (0 : Fin d → ℤ) (R_path + 1) := by
      have h1 := hz_cube i.castSucc; rw [mem_cubeZ_zero_iff] at h1 ⊢; intro c; have ⟨a, b⟩ := h1 c; omega
    exact Finset.mem_biUnion.mpr ⟨z i.castSucc, hzc, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩⟩
  let ωS := mkSwCfg (discCfg) (fun _ => false)
  let ωQ := mkSwCfg (zeroInit (discCfg)) (fun _ => false)
  -- Split `edgeTorusPerm` at `2 * d * N_init`:
  have hsum_N : N_init + (N - N_init) = N := by omega
  have hlen_N : 2 * d * N_init + 2 * d * (N - N_init) = numLayers d N := by
    unfold numLayers; nlinarith
  have hsplitS : edgeTorusPerm hL hd (discCfg) =
      segPerm hL hd ωS (2 * d * N_init) (2 * d * (N - N_init)) (by unfold numLayers; nlinarith) *
      segPerm hL hd ωS 0 (2 * d * N_init) (by unfold numLayers; nlinarith) := by
    have h := segPerm_add hL hd ωS 0 (2 * d * N_init) (2 * d * (N - N_init))
      (by unfold numLayers; nlinarith)
    calc edgeTorusPerm hL hd (discCfg)
        = segPerm hL hd ωS 0 (2 * d * N_init + 2 * d * (N - N_init)) _ :=
          segPerm_eq_of_eq_pos hL hd ωS rfl hlen_N.symm _ _
      _ = segPerm hL hd ωS (0 + 2 * d * N_init) (2 * d * (N - N_init)) _ *
          segPerm hL hd ωS 0 (2 * d * N_init) _ := h
      _ = _ := by
          congr 1; exact segPerm_eq_of_eq_pos hL hd ωS (zero_add _) rfl _ _
  have hsplitQ : edgeTorusPerm hL hd (zeroInit (discCfg)) =
      segPerm hL hd ωQ (2 * d * N_init) (2 * d * (N - N_init)) (by unfold numLayers; nlinarith) *
      segPerm hL hd ωQ 0 (2 * d * N_init) (by unfold numLayers; nlinarith) := by
    have h := segPerm_add hL hd ωQ 0 (2 * d * N_init) (2 * d * (N - N_init))
      (by unfold numLayers; nlinarith)
    calc edgeTorusPerm hL hd (zeroInit (discCfg))
        = segPerm hL hd ωQ 0 (2 * d * N_init + 2 * d * (N - N_init)) _ :=
          segPerm_eq_of_eq_pos hL hd ωQ rfl hlen_N.symm _ _
      _ = segPerm hL hd ωQ (0 + 2 * d * N_init) (2 * d * (N - N_init)) _ *
          segPerm hL hd ωQ 0 (2 * d * N_init) _ := h
      _ = _ := by
          congr 1; exact segPerm_eq_of_eq_pos hL hd ωQ (zero_add _) rfl _ _
  -- Tail segments `(N_init .. N)` are IDENTICAL since every `sw` there has `roundOf ≥ N_init`, hence `∈ Sw_rest`!
  have htail_eq : segPerm hL hd ωS (2 * d * N_init) (2 * d * (N - N_init)) (by unfold numLayers; nlinarith) =
      segPerm hL hd ωQ (2 * d * N_init) (2 * d * (N - N_init)) (by unfold numLayers; nlinarith) := by
    apply segPerm_eq_of_layerPerm_eq hL hd ωS ωQ
    intro k hk
    apply Equiv.ext; intro u
    have hmemR : edgeSwOf hL hd (⟨2 * d * N_init + k, by unfold numLayers; nlinarith⟩ : Fin (numLayers d N)) u ∈ Sw_rest := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun ⟨hlt, _⟩ => ?_⟩
      have hro : roundOf (edgeSwOf hL hd (⟨2 * d * N_init + k, by unfold numLayers; nlinarith⟩ : Fin (numLayers d N)) u).1.1 =
          (2 * d * N_init + k) / (2 * d) := by
        unfold roundOf edgeSwOf; split_ifs <;> rfl
      rw [hro, Nat.mul_add_div (by omega : 0 < 2 * d)] at hlt
      exact absurd hlt (not_lt.mpr (Nat.le_add_right _ _))
    simp only [layerPerm, Equiv.coe_fn_mk, ωS, ωQ, mkSwCfg, Sum.elim_inl, zeroInit, hmemR, ite_true]
  -- On the initial segment `0 .. 2 * d * N_init`, decompose every `layerPerm ωS s = layerPerm ωQ s * initPerm s`
  -- where `layerPerm ωQ s` fixes `S_path := (cubeZ 0 R_path).image redT` and `initPerm s` fixes `S_pathᶜ`!
  let S_path : Finset (Tor d L) := (cubeZ (0 : Fin d → ℤ) R_path).image (redT (L := L))
  let initCfg : EdgeCfg d L N hd := fun sw => if sw ∈ Sw_init then discCfg sw else false
  let ωI := mkSwCfg initCfg (fun _ => false)
  have hsw_in_of_mem : ∀ (s : Fin (numLayers d N)), roundOf s < N_init →
      ∀ w ∈ cubeZ (0 : Fin d → ℤ) R_path, edgeSwOf hL hd s (redT w) ∈ Sw_init := by
    intro s hs w hw
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have h1 : (edgeSwOf hL hd s (redT w)).1.1 = s := by unfold edgeSwOf; split_ifs <;> rfl
      rw [h1]; exact hs
    · have hw_box : w ∈ cubeZ (0 : Fin d → ℤ) R_box := by
        have hle : R_path ≤ R_box := hR_le
        rw [mem_cubeZ_zero_iff] at hw ⊢; intro c; have ⟨a, b⟩ := hw c; omega
      have hedge := edgeOfSw_edgeSwOf_of_mem_cubeZ hL hd (show 2 * (R_box + 1) < L by omega) hw_box s
      have htouch : touchesZ (edgeOfSw (edgeSwOf hL hd s (redT w))) w := by
        by_cases ha : isAnchor (layerM hd s) (redT (L := L) w) = true
        · simp only [ha, ite_true] at hedge; rw [hedge.1]; exact Or.inl rfl
        · simp only [ha] at hedge; rw [hedge.1]; exact Or.inr (tipZ_prevZ w _).symm
      obtain ⟨k, hk⟩ := (touchesZ_iff_incEdge hd w _).mp htouch
      have hw1 : w ∈ cubeZ (0 : Fin d → ℤ) (R_path + 1) := by
        rw [mem_cubeZ_zero_iff] at hw ⊢; intro c; have ⟨a, b⟩ := hw c; omega
      exact Finset.mem_biUnion.mpr ⟨w, hw1, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩⟩
  have hQ_fix_path : ∀ (s : Fin (numLayers d N)), roundOf s < N_init →
      ∀ u ∈ S_path, layerPerm hL hd ωQ s u = u := by
    intro s hs u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    have hsw_in := hsw_in_of_mem s hs w hw
    have hnotR : edgeSwOf hL hd s (redT w) ∉ Sw_rest := by
      simp only [Sw_init, Sw_rest, Finset.mem_filter, Finset.mem_univ, true_and] at hsw_in ⊢; exact not_not.mpr hsw_in
    simp [layerPerm, ωQ, mkSwCfg, zeroInit, hnotR]
  -- Conversely, `layerPerm ωI s` fixes every vertex outside `S_path`, because on `Swap_m` the ONLY
  -- active switches in `Sw_init` have `edgeOfSw sw = seq j` (both endpoints in `cubeZ 0 R_path`)!
  have hI_active_path : ∀ sw ∈ Sw_init, discCfg sw = true →
      ∃ j : Fin M_p, j.val * k_N ≤ roundOf sw.1.1 ∧ roundOf sw.1.1 < (j.val + 1) * k_N ∧
        edgeOfSw sw = seq j := by
    intro sw hsw hact
    have ⟨hro_lt, he_in⟩ := (Finset.mem_filter.mp hsw).2
    have hj_lt : roundOf sw.1.1 / k_N < M_p := Nat.div_lt_of_lt_mul (by rw [hNinit_mul] at hro_lt; linarith)
    let j : Fin M_p := ⟨roundOf sw.1.1 / k_N, hj_lt⟩
    have hj1 : j.val * k_N ≤ roundOf sw.1.1 := by
      dsimp only [j]; rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
    have hj2 : roundOf sw.1.1 < (j.val + 1) * k_N := by
      dsimp only [j]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      have := Nat.div_add_mod (roundOf sw.1.1) k_N
      have := Nat.mod_lt (roundOf sw.1.1) hkN_pos; omega
    have hstep_eq : δ_0 / (M_p : ℝ) = (k_N : ℝ) * (β / (N : ℝ)) := by
      have hMp_ne : (M_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMp_pos.ne'
      rw [← hNinit_time, hNinit_mul]; dsimp only [M_p] at hMp_ne ⊢; push_cast
      field_simp
    have hsub_le_a : subA j ≤ (roundOf sw.1.1 : ℝ) * (β / (N : ℝ)) := by
      dsimp only [subA]; rw [hstep_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj1) (by positivity)
    have hb_le_sub : ((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ)) ≤ subB j := by
      dsimp only [subB]; rw [hstep_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj2) (by positivity)
    have hcnt_pos : 0 < count (edgeOfSw sw) (subA j) (subB j) := by
      have h1 : 0 < count (edgeOfSw sw) ((roundOf sw.1.1 : ℝ) * (β / (N : ℝ)))
          (((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))) := by
        simpa [discCfg] using hact
      have hsub_f : (bells (edgeOfSw sw)).filter (fun u =>
          (roundOf sw.1.1 : ℝ) * (β / (N : ℝ)) < u ∧ u ≤ ((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))) ⊆
          (bells (edgeOfSw sw)).filter (fun u => subA j < u ∧ u ≤ subB j) := by
        intro u hu; simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, lt_of_le_of_lt hsub_le_a hu.2.1, hu.2.2.trans hb_le_sub⟩
      exact lt_of_lt_of_le h1 (Finset.card_le_card hsub_f)
    have hS1_eq := hSwap j (edgeOfSw sw) he_in
    have heq_seq : edgeOfSw sw = seq j := by
      by_contra hne; simp only [hne, ite_false] at hS1_eq; omega
    exact ⟨j, hj1, hj2, heq_seq⟩
  have hI_fix_outside : ∀ (s : Fin (numLayers d N)), roundOf s < N_init →
      ∀ u ∉ S_path, layerPerm hL hd ωI s u = u := by
    intro s hs u hu
    by_cases hact : initCfg (edgeSwOf hL hd s u) = true
    · exfalso
      have hmemI : edgeSwOf hL hd s u ∈ Sw_init := by
        by_contra hn; simp [initCfg, hn] at hact
      have hdisc_t : discCfg (edgeSwOf hL hd s u) = true := by simpa [initCfg, hmemI] using hact
      obtain ⟨j, _, _, heq_seq⟩ := hI_active_path _ hmemI hdisc_t
      -- `u` is one of the two endpoints of `edgeSwOf s u` on `Tor d L`:
      have hend : u = redT (edgeOfSw (edgeSwOf hL hd s u)).1 ∨
          u = redT (tipZ (edgeOfSw (edgeSwOf hL hd s u))) := by
        by_cases hanc : isAnchor (layerM hd s) u = true
        · left; unfold edgeOfSw edgeSwOf; simp only [hanc, dite_true]; exact (redT_liftT 0 u).symm
        · right; unfold edgeOfSw edgeSwOf; simp only [hanc, redT_tipZ, redT_liftT]
          exact (stepT_prevT u _).symm
      rw [heq_seq] at hend
      have hseq_path : seq j = e_path (palIdx j) := rfl
      rw [hseq_path] at hend
      rcases he_end (palIdx j) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hend with hu1 | hu2
      · exact hu (Finset.mem_image.mpr ⟨z (palIdx j).castSucc, hz_cube _, by rw [h1, hu1]⟩)
      · exact hu (Finset.mem_image.mpr ⟨z (palIdx j).succ, hz_cube _, by rw [h2, hu2]⟩)
      · exact hu (Finset.mem_image.mpr ⟨z (palIdx j).succ, hz_cube _, by rw [h2, hu1]⟩)
      · exact hu (Finset.mem_image.mpr ⟨z (palIdx j).castSucc, hz_cube _, by rw [h1, hu2]⟩)
    · have hf : initCfg (edgeSwOf hL hd s u) = false := Bool.eq_false_iff.mpr hact
      simp [layerPerm, ωI, mkSwCfg, hf]
  have hlayer_split : ∀ (s : Fin (numLayers d N)), roundOf s < N_init →
      layerPerm hL hd ωS s = layerPerm hL hd ωQ s * layerPerm hL hd ωI s := by
    intro s hs; apply Equiv.ext; intro u; simp only [Equiv.Perm.mul_apply]
    by_cases hu : u ∈ S_path
    · have hIu_in : layerPerm hL hd ωI s u ∈ S_path := by
        by_contra hnot
        have h1 := hI_fix_outside s hs _ hnot
        have h2 := (layerPerm hL hd ωI s).injective h1
        exact hnot (h2.symm ▸ hu)
      rw [hQ_fix_path s hs _ hIu_in]
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      have hsw_in := hsw_in_of_mem s hs w hw
      simp [layerPerm, ωS, ωI, mkSwCfg, initCfg, hsw_in]
    · rw [hI_fix_outside s hs u hu]
      by_cases hsw : edgeSwOf hL hd s u ∈ Sw_init
      · have hnotR : edgeSwOf hL hd s u ∉ Sw_rest := by
          simp only [Sw_init, Sw_rest, Finset.mem_filter, Finset.mem_univ, true_and] at hsw ⊢; exact not_not.mpr hsw
        have hdisc_f : discCfg (edgeSwOf hL hd s u) = false := by
          by_contra hne; have ht := Bool.eq_true_of_not_eq_false hne
          have h1 : initCfg (edgeSwOf hL hd s u) = true := by simp [initCfg, hsw, ht]
          have hmv := hI_fix_outside s hs u hu
          simp only [layerPerm, Equiv.coe_fn_mk, ωI, mkSwCfg, Sum.elim_inl, h1, ite_true] at hmv
          exact mate_ne hL _ u hmv
        simp [layerPerm, ωS, ωQ, mkSwCfg, zeroInit, hnotR, hdisc_f]
      · have hmemR : edgeSwOf hL hd s u ∈ Sw_rest := by
          simp only [Sw_init, Sw_rest, Finset.mem_filter, Finset.mem_univ, true_and] at hsw ⊢; exact hsw
        simp [layerPerm, ωS, ωQ, mkSwCfg, zeroInit, hmemR]
  have hinit_split : segPerm hL hd ωS 0 (2 * d * N_init) (by unfold numLayers; nlinarith) =
      segPerm hL hd ωQ 0 (2 * d * N_init) (by unfold numLayers; nlinarith) *
      segPerm hL hd ωI 0 (2 * d * N_init) (by unfold numLayers; nlinarith) := by
    apply segPerm_split_disjoint_support hL hd ωS ωQ ωI S_path
    · intro i hi; exact hQ_fix_path ⟨i, by unfold numLayers; nlinarith⟩ (Nat.div_lt_of_lt_mul (by linarith))
    · intro i hi; exact hI_fix_outside ⟨i, by unfold numLayers; nlinarith⟩ (Nat.div_lt_of_lt_mul (by linarith))
    · intro i hi; exact hlayer_split ⟨i, by unfold numLayers; nlinarith⟩ (Nat.div_lt_of_lt_mul (by linarith))
  -- Finally evaluate `segPerm ωI 0 (2 * d * N_init) = Equiv.swap (redT x) (redT v)`!
  have hI_eval : segPerm hL hd ωI 0 (2 * d * N_init) (by unfold numLayers; nlinarith only [hNinit_le]) =
      Equiv.swap (redT x) (redT v) := by
    have hblk_le : ∀ j : Fin M_p, 2 * d * (j.val * k_N) + 2 * d * k_N ≤ numLayers d N := by
      intro j
      have h1 : (j.val + 1) * k_N ≤ M_p * k_N := Nat.mul_le_mul_right k_N j.isLt
      have h2 : M_p * k_N = N_init := by rw [hNinit_mul]; ring
      have h3 : 2 * d * (j.val * k_N) + 2 * d * k_N = 2 * d * ((j.val + 1) * k_N) := by ring
      unfold numLayers; rw [h3]; exact Nat.mul_le_mul_left (2 * d) (h1.trans (h2.le.trans hNinit_le))
    -- For each block `j : Fin M_p`, `segPerm ωI (2 * d * (j * k_N)) (2 * d * k_N)` equals
    -- `Equiv.swap (redT (z (palIdx j).castSucc)) (redT (z (palIdx j).succ))`!
    have hblock : ∀ j : Fin M_p,
        segPerm hL hd ωI (2 * d * (j.val * k_N)) (2 * d * k_N) (hblk_le j) =
        Equiv.swap (redT (z (palIdx j).castSucc)) (redT (z (palIdx j).succ)) := by
      intro j
      -- On `Swap_m`, `count (seq j) (subA j) (subB j) ω = 1`, so there is a UNIQUE bell time `u₀ ∈ (subA j, subB j]`,
      -- hence a UNIQUE round `r₀ ∈ [j*k_N, (j+1)*k_N)` and UNIQUE layer `s₀` in block `j` where `ωI` has a true switch!
      have hS1_j := hSwap j (seq j) (he_mem_Ebox (palIdx j))
      simp only [ite_true] at hS1_j
      obtain ⟨u₀, hu₀_mem⟩ := Finset.card_eq_one.mp hS1_j
      have hu₀_in : u₀ ∈ (bells (seq j)).filter (fun u => subA j < u ∧ u ≤ subB j) := by
        rw [hu₀_mem]; exact Finset.mem_singleton_self u₀
      have hu₀_ran := (Finset.mem_filter.mp hu₀_in).2
      have hstep_eq : δ_0 / (M_p : ℝ) = (k_N : ℝ) * (β / (N : ℝ)) := by
        have hMp_ne : (M_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMp_pos.ne'
        rw [← hNinit_time, hNinit_mul]; dsimp only [M_p] at hMp_ne ⊢; push_cast
        field_simp
      have hdt_pos : 0 < β / (N : ℝ) := div_pos hβ (Nat.cast_pos.mpr hN)
      have hu₀_a : ((j.val * k_N : ℕ) : ℝ) * (β / (N : ℝ)) < u₀ := by
        have := hu₀_ran.1; dsimp only [subA] at this; rw [hstep_eq] at this; push_cast; linarith
      have hu₀_b : u₀ ≤ (((j.val + 1) * k_N : ℕ) : ℝ) * (β / (N : ℝ)) := by
        have := hu₀_ran.2; dsimp only [subB] at this; rw [hstep_eq] at this; push_cast at this ⊢; linarith
      -- Unique round `r₀` in `[j * k_N, (j + 1) * k_N)` containing `u₀`:
      have hex_r0 : ∃ r₀ : ℕ, j.val * k_N ≤ r₀ ∧ r₀ < (j.val + 1) * k_N ∧
          (r₀ : ℝ) * (β / (N : ℝ)) < u₀ ∧ u₀ ≤ ((r₀ + 1 : ℕ) : ℝ) * (β / (N : ℝ)) := by
        have hfin : ∃ t : ℕ, t < k_N ∧ u₀ ≤ (((j.val * k_N + t + 1 : ℕ) : ℝ)) * (β / (N : ℝ)) := by
          refine ⟨k_N - 1, by omega, ?_⟩
          have heq : j.val * k_N + (k_N - 1) + 1 = (j.val + 1) * k_N := by
            have hk1 : k_N - 1 + 1 = k_N := by omega
            calc j.val * k_N + (k_N - 1) + 1 = j.val * k_N + (k_N - 1 + 1) := by omega
              _ = j.val * k_N + k_N := by rw [hk1]
              _ = (j.val + 1) * k_N := by ring
          rw [heq]; exact hu₀_b
        let t₀ := Nat.find hfin
        have ht₀ := Nat.find_spec hfin
        have hadd_lt : j.val * k_N + t₀ < (j.val + 1) * k_N := by
          have h1 : (j.val + 1) * k_N = j.val * k_N + k_N := by ring
          omega
        refine ⟨j.val * k_N + t₀, by omega, hadd_lt, ?_, ht₀.2⟩
        by_cases ht0 : t₀ = 0
        · simpa [ht0] using hu₀_a
        · have hprev := Nat.find_min hfin (show t₀ - 1 < t₀ by omega)
          push Not at hprev
          have hlt := hprev (by omega)
          have heq : j.val * k_N + (t₀ - 1) + 1 = j.val * k_N + t₀ := by omega
          rw [heq] at hlt; exact hlt
      obtain ⟨r₀, hr0_lo, hr0_hi, hu0_r0a, hu0_r0b⟩ := hex_r0
      have hr0_lt_Ninit : r₀ < N_init := by
        have h1 : (j.val + 1) * k_N ≤ M_p * k_N := Nat.mul_le_mul_right k_N j.isLt
        have h2 : M_p * k_N = N_init := by rw [hNinit_mul]; ring
        omega
      -- Unique matching `m₀` covering `seq j` in round `r₀`:
      have hseq_base_cube : (seq j).1 ∈ cubeZ (0 : Fin d → ℤ) R_box := by
        have hle : R_path ≤ R_box := hR_le
        have h1 : (seq j).1 ∈ cubeZ (0 : Fin d → ℤ) R_path := by
          rcases he_end (palIdx j) with ⟨h, _⟩ | ⟨_, h⟩
          · exact h ▸ hz_cube (palIdx j).castSucc
          · exact h ▸ hz_cube (palIdx j).succ
        rw [mem_cubeZ_zero_iff] at h1 ⊢; intro c; have ⟨a, b⟩ := h1 c; omega
      let par₀ : ℕ := ((redT (L := L) (seq j).1 (seq j).2).val) % 2
      let m₀ : Fin (2 * d) := ⟨2 * (seq j).2.val + par₀, by have := (seq j).2.isLt; dsimp only [par₀]; omega⟩
      let s₀ : Fin (numLayers d N) := ⟨2 * d * r₀ + m₀.val, by
        have h1 : r₀ + 1 ≤ N := Nat.lt_of_lt_of_le hr0_lt_Ninit hNinit_le
        have h2 : 2 * d * r₀ + 2 * d = 2 * d * (r₀ + 1) := by ring
        have h3 : 2 * d * (r₀ + 1) ≤ 2 * d * N := Nat.mul_le_mul_left (2 * d) h1
        unfold numLayers; omega⟩
      have hanc₀ : isAnchor (layerM hd s₀) (redT (L := L) (seq j).1) = true := by
        have hmod : s₀.val % (2 * d) = m₀.val := by
          dsimp only [s₀]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt m₀.isLt]
        have hdir : mdir (layerM hd s₀) = (seq j).2 := by
          apply Fin.ext; simp only [mdir, layerM, hmod, m₀]
          have : par₀ < 2 := Nat.mod_lt _ (by omega); omega
        have hpar : mpar (layerM hd s₀) = par₀ := by
          simp only [mpar, layerM, hmod, m₀]
          have : par₀ < 2 := Nat.mod_lt _ (by omega); omega
        simp [isAnchor, hdir, hpar, par₀]
      let sw₀ : EdgeSw d L N hd := ⟨(s₀, redT (seq j).1), hanc₀⟩
      have hsw0_edge : edgeOfSw sw₀ = seq j := by
        have h1 := edgeOfSw_edgeSwOf_of_mem_cubeZ hL hd (show 2 * (R_box + 1) < L by omega) hseq_base_cube s₀
        have hsw_eq : edgeSwOf hL hd s₀ (redT (seq j).1) = sw₀ := by
          apply Subtype.ext; simp [edgeSwOf, hanc₀, sw₀]
        rw [hsw_eq] at h1
        have hdir : mdir (layerM hd s₀) = (seq j).2 := by
          apply Fin.ext; simp only [mdir, layerM, s₀, Nat.mul_add_mod, Nat.mod_eq_of_lt m₀.isLt, m₀]
          have : par₀ < 2 := Nat.mod_lt _ (by omega); omega
        simp only [hanc₀, ite_true, hdir] at h1; exact h1.1
      have hsw0_in : sw₀ ∈ Sw_init := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, hsw0_edge.symm ▸ he_mem_Ebox (palIdx j)⟩
        have hro : roundOf s₀ = r₀ := by
          dsimp only [roundOf, s₀]; rw [Nat.mul_add_div (by omega : 0 < 2 * d), Nat.div_eq_of_lt m₀.isLt, add_zero]
        change roundOf s₀ < N_init; rw [hro]; exact hr0_lt_Ninit
      have hsw0_true : initCfg sw₀ = true := by
        simp only [initCfg, hsw0_in, ite_true, discCfg, hsw0_edge]
        have hro : roundOf sw₀.1.1 = r₀ := by
          dsimp only [sw₀, roundOf, s₀]; rw [Nat.mul_add_div (by omega : 0 < 2 * d), Nat.div_eq_of_lt m₀.isLt, add_zero]
        rw [hro]; simp only [decide_eq_true_eq]
        exact Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu₀_in).1, hu0_r0a, hu0_r0b⟩⟩
      -- Prove EVERY other switch `sw` in block `j` has `initCfg sw = false`!
      have huniq_sw : ∀ sw : EdgeSw d L N hd,
          j.val * k_N ≤ roundOf sw.1.1 → roundOf sw.1.1 < (j.val + 1) * k_N →
          initCfg sw = true → sw = sw₀ := by
        intro sw h1 h2 ht
        have hmemI : sw ∈ Sw_init := by by_contra hn; simp [initCfg, hn] at ht
        have hdt : discCfg sw = true := by simpa [initCfg, hmemI] using ht
        obtain ⟨j', hj'1, hj'2, heq'⟩ := hI_active_path sw hmemI hdt
        have hjj' : j' = j := by
          apply Fin.ext
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : (j'.val + 1) * k_N ≤ j.val * k_N := Nat.mul_le_mul_right k_N hlt
            omega
          · have hle : (j.val + 1) * k_N ≤ j'.val * k_N := Nat.mul_le_mul_right k_N hgt
            omega
        rw [hjj'] at heq'
        -- Round of `sw` MUST equal `r₀` since `u₀` is the UNIQUE bell of `seq j` in `(subA j, subB j]`:
        have hcnt_sw : 0 < count (seq j) ((roundOf sw.1.1 : ℝ) * (β / (N : ℝ)))
            (((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))) := by
          rw [← heq']; simpa [discCfg] using hdt
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hcnt_sw
        have hu₁_in : u₁ ∈ (bells (seq j)).filter (fun u => subA j < u ∧ u ≤ subB j) := by
          have hsub_a : subA j ≤ (roundOf sw.1.1 : ℝ) * (β / (N : ℝ)) := by
            dsimp only [subA]; rw [hstep_eq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hdt_pos.le
          have hsub_b : ((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ)) ≤ subB j := by
            dsimp only [subB]; rw [hstep_eq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hdt_pos.le
          have hf := Finset.mem_filter.mp hu₁
          exact Finset.mem_filter.mpr ⟨hf.1, lt_of_le_of_lt hsub_a hf.2.1, hf.2.2.trans hsub_b⟩
        rw [hu₀_mem, Finset.mem_singleton] at hu₁_in; subst hu₁_in
        have hro_eq : roundOf sw.1.1 = r₀ := by
          have hf := (Finset.mem_filter.mp hu₁).2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : ((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ)) ≤ (r₀ : ℝ) * (β / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hdt_pos.le
            linarith only [hf.2, hle, hu0_r0a]
          · have hle : ((r₀ + 1 : ℕ) : ℝ) * (β / (N : ℝ)) ≤ (roundOf sw.1.1 : ℝ) * (β / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hdt_pos.le
            linarith only [hu0_r0b, hle, hf.1]
        -- And `sw.1.2 = redT (seq j).1` and `sw.1.1 = s₀`!
        have hbase_eq : sw.1.2 = redT (seq j).1 := by
          have h1 := congrArg Prod.fst heq'
          dsimp only [edgeOfSw] at h1
          have hred : redT (L := L) (liftT (L := L) 0 sw.1.2) = sw.1.2 := redT_liftT 0 sw.1.2
          rw [← hred, h1]
        have hdir_eq : mdir (layerM hd sw.1.1) = (seq j).2 := by
          have h1 := congrArg Prod.snd heq'; exact h1
        have hpar_eq : mpar (layerM hd sw.1.1) = par₀ := by
          have ha := sw.2; unfold isAnchor at ha
          rw [hbase_eq, hdir_eq] at ha; symm; simpa [par₀] using ha
        have hlayer_eq : sw.1.1 = s₀ := by
          apply Fin.ext; dsimp only [s₀, m₀]
          have hdiv := Nat.div_add_mod sw.1.1.val (2 * d)
          have hdm : sw.1.1.val % (2 * d) = 2 * (seq j).2.val + par₀ := by
            have hm := Nat.div_add_mod (sw.1.1.val % (2 * d)) 2
            have h1 : (sw.1.1.val % (2 * d)) / 2 = (seq j).2.val := congrArg Fin.val hdir_eq
            have h2 : (sw.1.1.val % (2 * d)) % 2 = par₀ := hpar_eq
            linarith
          change sw.1.1.val / (2 * d) = r₀ at hro_eq
          rw [← hdiv, hro_eq, hdm]
        exact Subtype.ext (Prod.ext hlayer_eq hbase_eq)
      -- Hence in block `j`, EVERY layer `s ≠ s₀` acts as `1`, and layer `s₀` acts as `Equiv.swap (redT (z (palIdx j).castSucc)) (redT (z (palIdx j).succ))`!
      have hlayer_other : ∀ s : Fin (numLayers d N),
          j.val * k_N ≤ roundOf s → roundOf s < (j.val + 1) * k_N → s ≠ s₀ →
          layerPerm hL hd ωI s = 1 := by
        intro s h1 h2 hne; apply Equiv.ext; intro u; simp only [layerPerm, Equiv.coe_fn_mk, Equiv.Perm.one_apply, ωI, mkSwCfg, Sum.elim_inl]
        have hf : initCfg (edgeSwOf hL hd s u) = false := by
          by_contra hnt; have ht := Bool.eq_true_of_not_eq_false hnt
          have hs_eq : (edgeSwOf hL hd s u).1.1 = s := by unfold edgeSwOf; split_ifs <;> rfl
          have hsw_eq := huniq_sw _ (hs_eq.symm ▸ h1) (hs_eq.symm ▸ h2) ht
          exact hne (hs_eq ▸ congrArg (fun e : EdgeSw d L N hd => e.1.1) hsw_eq)
        simp [hf]
      have hlayer_s0 : layerPerm hL hd ωI s₀ =
          Equiv.swap (redT (z (palIdx j).castSucc)) (redT (z (palIdx j).succ)) := by
        have hdir : mdir (layerM hd s₀) = (seq j).2 := by
          apply Fin.ext; simp only [mdir, layerM, s₀, Nat.mul_add_mod, Nat.mod_eq_of_lt m₀.isLt, m₀]
          have : par₀ < 2 := Nat.mod_lt _ (by omega); omega
        have hmate_base : mate (layerM hd s₀) (redT (L := L) (seq j).1) = redT (L := L) (tipZ (seq j)) := by
          unfold mate; simp only [hanc₀, ↓reduceIte, hdir]; rw [redT_tipZ]
        have hmate_tip : mate (layerM hd s₀) (redT (L := L) (tipZ (seq j))) = redT (L := L) (seq j).1 := by
          rw [← hmate_base, mate_invol hL]
        have hswap_eq : Equiv.swap (redT (L := L) (seq j).1) (redT (L := L) (tipZ (seq j))) =
            Equiv.swap (redT (L := L) (z (palIdx j).castSucc)) (redT (L := L) (z (palIdx j).succ)) := by
          have hseq : seq j = e_path (palIdx j) := rfl
          rw [hseq]
          rcases he_end (palIdx j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, Equiv.swap_comm]
        rw [← hswap_eq]; apply Equiv.ext; intro u
        by_cases hu1 : u = redT (seq j).1
        · subst hu1
          have hsw_eq : edgeSwOf hL hd s₀ (redT (seq j).1) = sw₀ := by
            apply Subtype.ext; simp [edgeSwOf, hanc₀, sw₀]
          simp [layerPerm, ωI, mkSwCfg, hsw_eq, hsw0_true, hmate_base, Equiv.swap_apply_left]
        · by_cases hu2 : u = redT (tipZ (seq j))
          · subst hu2
            have hsw_eq : edgeSwOf hL hd s₀ (redT (tipZ (seq j))) = sw₀ := by
              rw [← hmate_base, edgeSwOf_mate]; apply Subtype.ext; simp [edgeSwOf, hanc₀, sw₀]
            simp [layerPerm, ωI, mkSwCfg, hsw_eq, hsw0_true, hmate_tip, Equiv.swap_apply_right]
          · have hf : initCfg (edgeSwOf hL hd s₀ u) = false := by
              by_contra hnt; have ht := Bool.eq_true_of_not_eq_false hnt
              have hs_eq : (edgeSwOf hL hd s₀ u).1.1 = s₀ := by unfold edgeSwOf; split_ifs <;> rfl
              have hro0 : roundOf s₀ = r₀ := by
                dsimp only [roundOf, s₀]; rw [Nat.mul_add_div (by omega : 0 < 2 * d), Nat.div_eq_of_lt m₀.isLt, add_zero]
              have hsw_eq := huniq_sw _ (by rw [hs_eq, hro0]; exact hr0_lo) (by rw [hs_eq, hro0]; exact hr0_hi) ht
              have h2 := congrArg (fun e : EdgeSw d L N hd => e.1.2) hsw_eq
              unfold edgeSwOf at h2; split_ifs at h2 with ha
              · exact hu1 h2
              · apply hu2; change prevT u (mdir (layerM hd s₀)) = redT (seq j).1 at h2
                rw [← hmate_base]; unfold mate; rw [hanc₀]; simp [← h2, stepT_prevT]
            simp [layerPerm, ωI, mkSwCfg, hf, Equiv.swap_apply_of_ne_of_ne hu1 hu2]
      -- Collapse `segPerm ωI` over block `j` to `layerPerm ωI s₀`!
      let off : ℕ := s₀.val - 2 * d * (j.val * k_N)
      have hs0_ge : 2 * d * (j.val * k_N) ≤ s₀.val := by
        have h1 : 2 * d * (j.val * k_N) ≤ 2 * d * r₀ := Nat.mul_le_mul_left (2 * d) hr0_lo
        dsimp only [s₀]; omega
      have hoff_lt : off < 2 * d * k_N := by
        have h1 : r₀ + 1 ≤ (j.val + 1) * k_N := hr0_hi
        have h2 : 2 * d * r₀ + m₀.val < 2 * d * (r₀ + 1) := by
          have : 2 * d * (r₀ + 1) = 2 * d * r₀ + 2 * d := by ring
          omega
        have h3 : 2 * d * (r₀ + 1) ≤ 2 * d * ((j.val + 1) * k_N) := Nat.mul_le_mul_left (2 * d) h1
        have h4 : 2 * d * ((j.val + 1) * k_N) = 2 * d * (j.val * k_N) + 2 * d * k_N := by ring
        dsimp only [off, s₀] at hs0_ge ⊢; omega
      have hseg1 : ∀ (a l : ℕ) (hl : a + l ≤ numLayers d N),
          2 * d * (j.val * k_N) ≤ a → a + l ≤ 2 * d * ((j.val + 1) * k_N) →
          (∀ t, a ≤ t → t < a + l → t ≠ s₀.val) →
          segPerm hL hd ωI a l hl = 1 := by
        intro a l hl ha1 ha2 hne
        apply segPerm_eq_one_of_layerPerm_one hL hd ωI a l hl
        intro i hi
        apply hlayer_other ⟨a + i, by omega⟩
        · change j.val * k_N ≤ (a + i) / (2 * d)
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        · change (a + i) / (2 * d) < (j.val + 1) * k_N
          exact Nat.div_lt_of_lt_mul (by linarith)
        · intro heq; exact hne (a + i) (by omega) (by omega) (congrArg Fin.val heq)
      have hlen_blk : 2 * d * k_N = (off + 1) + (2 * d * k_N - (off + 1)) := by omega
      have hsp := segPerm_add hL hd ωI (2 * d * (j.val * k_N)) (off + 1) (2 * d * k_N - (off + 1))
        (by have := hblk_le j; omega)
      have hsp' : segPerm hL hd ωI (2 * d * (j.val * k_N)) (2 * d * k_N) (hblk_le j) =
          segPerm hL hd ωI (2 * d * (j.val * k_N) + (off + 1)) (2 * d * k_N - (off + 1)) (by have := hblk_le j; omega) *
          segPerm hL hd ωI (2 * d * (j.val * k_N)) (off + 1) (by have := hblk_le j; omega) :=
        (segPerm_eq_of_eq_pos hL hd ωI rfl hlen_blk (hblk_le j) (by have := hblk_le j; omega)).trans hsp
      rw [hsp']
      have hblk_sum : 2 * d * ((j.val + 1) * k_N) = 2 * d * (j.val * k_N) + 2 * d * k_N := by ring
      have hpart_hi : segPerm hL hd ωI (2 * d * (j.val * k_N) + (off + 1)) (2 * d * k_N - (off + 1))
          (by have := hblk_le j; omega) = 1 :=
        hseg1 _ _ _ (by omega) (by omega) (fun t ht1 _ => by omega)
      have hpart_lo : segPerm hL hd ωI (2 * d * (j.val * k_N)) off (by have := hblk_le j; omega) = 1 :=
        hseg1 _ _ _ le_rfl (by omega) (fun t _ ht2 => by omega)
      rw [hpart_hi, one_mul]
      change layerPerm hL hd ωI ⟨2 * d * (j.val * k_N) + off, _⟩ *
        segPerm hL hd ωI (2 * d * (j.val * k_N)) off _ = _
      rw [hpart_lo, mul_one]
      have hidx_s0 : (⟨2 * d * (j.val * k_N) + off, by have := hblk_le j; omega⟩ : Fin (numLayers d N)) = s₀ :=
        Fin.ext (by dsimp; omega)
      rw [hidx_s0, hlayer_s0]
    -- Combine the `M_p` blocks into `prodChron` and apply `palindrome_swap`!
    have hblocks_all : ∀ (t : ℕ) (ht : t ≤ M_p),
        segPerm hL hd ωI 0 (2 * d * (t * k_N)) (by
          have h1 : t * k_N ≤ M_p * k_N := Nat.mul_le_mul_right k_N ht
          have h2 : M_p * k_N = N_init := by rw [hNinit_mul]; ring
          unfold numLayers; rw [zero_add]
          exact Nat.mul_le_mul_left (2 * d) (h1.trans (h2.le.trans hNinit_le))) =
        prodChron (fun j : Fin t =>
          Equiv.swap (redT (L := L) (z (palIdx ⟨j.val, by omega⟩).castSucc))
            (redT (L := L) (z (palIdx ⟨j.val, by omega⟩).succ))) := by
      intro t; induction t with
      | zero => intro _; unfold prodChron; simp [segPerm]
      | succ t ih =>
        intro ht
        have h1 : (t + 1) * k_N ≤ N := by
          have h1a : (t + 1) * k_N ≤ M_p * k_N := Nat.mul_le_mul_right k_N ht
          have h2 : M_p * k_N = N_init := by rw [hNinit_mul]; ring
          exact h1a.trans (h2.le.trans hNinit_le)
        have hlen : 2 * d * ((t + 1) * k_N) = 2 * d * (t * k_N) + 2 * d * k_N := by ring
        have hbd : 0 + (2 * d * (t * k_N) + 2 * d * k_N) ≤ numLayers d N := by
          unfold numLayers; rw [zero_add, ← hlen]; exact Nat.mul_le_mul_left (2 * d) h1
        have hadd := segPerm_add hL hd ωI 0 (2 * d * (t * k_N)) (2 * d * k_N) hbd
        have hsp : segPerm hL hd ωI 0 (2 * d * ((t + 1) * k_N)) (by omega) =
            segPerm hL hd ωI (2 * d * (t * k_N)) (2 * d * k_N) (by omega) *
            segPerm hL hd ωI 0 (2 * d * (t * k_N)) (by omega) := by
          calc segPerm hL hd ωI 0 (2 * d * ((t + 1) * k_N)) _
              = segPerm hL hd ωI 0 (2 * d * (t * k_N) + 2 * d * k_N) hbd :=
                segPerm_eq_of_eq_pos hL hd ωI rfl hlen _ hbd
            _ = segPerm hL hd ωI (0 + 2 * d * (t * k_N)) (2 * d * k_N) _ *
                segPerm hL hd ωI 0 (2 * d * (t * k_N)) _ := hadd
            _ = _ := by
                congr 1; exact segPerm_eq_of_eq_pos hL hd ωI (zero_add _) rfl _ _
        rw [hsp, ih (by omega), hblock ⟨t, by omega⟩, prodChron_succ]; rfl
    have hfin := hblocks_all M_p le_rfl
    have hNinit_comm : 2 * d * N_init = 2 * d * (M_p * k_N) := by rw [hNinit_mul]; ring
    have hfin' : segPerm hL hd ωI 0 (2 * d * N_init) (by unfold numLayers; nlinarith) =
        prodChron (fun j : Fin M_p =>
          Equiv.swap (redT (L := L) (z (palIdx j).castSucc))
            (redT (L := L) (z (palIdx j).succ))) :=
      (segPerm_eq_of_eq_pos hL hd ωI rfl hNinit_comm _ _).trans hfin
    rw [hfin']
    have hred_z_inj : Function.Injective (fun i : Fin (r + 1) => redT (L := L) (z i)) := by
      intro a b hab
      have hRLp : 2 * R_path < L := by omega
      exact hz_inj (redT_inj_on_cubeZ hRLp (hz_cube a) (hz_cube b) hab)
    have hpal := palindrome_swap r hr1 (fun i => redT (L := L) (z i)) hred_z_inj
    simpa [M_p, palIdx, hz0, hzr] using hpal
  rw [hsplitS, hsplitQ, htail_eq, hinit_split, hI_eval]
  exact (mul_assoc _ _ _).symm

set_option maxHeartbeats 600000 in
/-- Strict positivity `0 < same x y` whenever `0 < sep x y` and `x ≠ y`. -/
theorem same_pos_of_sep_pos {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπm : ∀ t z, Measurable (fun ω => π t ω z))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ u v, π t ω u = v ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, u) (a, v) ∧
          ∀ e, touchesZ e v → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    {x y : Fin d → ℤ} (_hxy : x ≠ y)
    (hsep : 0 < (μ {ω | (∀ k : ℕ, 0 < k → Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k x ≠ x) ∧
        (∀ k : ℕ, 0 < k → Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k y ≠ y) ∧
        ∀ n k : ℕ, Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) n x ≠
          Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k y}).toReal) :
    let orbit := fun ω k z => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k z
    let free := fun ω z => ∀ k : ℕ, 0 < k → orbit ω k z ≠ z
    0 < (μ {ω | free ω x ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n x = y}).toReal := by
  intro orbit free
  let count : ((Fin d → ℤ) × Fin d) → ℝ → ℝ → Ω → ℕ :=
    fun e s t ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
  let E_sep : Set Ω := {ω | free ω x ∧ free ω y ∧ ∀ n k : ℕ, orbit ω n x ≠ orbit ω k y}
  have horb_m : ∀ k z, Measurable (fun ω => orbit ω k z) := by
    intro k z; induction k with
    | zero => exact measurable_const
    | succ k ih =>
      intro S hS
      have heq : (fun ω => orbit ω (k + 1) z) ⁻¹' S =
          ⋃ w : Fin d → ℤ, ((fun ω => orbit ω k z) ⁻¹' {w} ∩ (fun ω => π β ω w) ⁻¹' S) := by
        ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · intro h; refine ⟨orbit ω k z, rfl, ?_⟩; simpa [orbit, Function.iterate_succ_apply'] using h
        · rintro ⟨w, hw, hπ⟩; simpa [orbit, Function.iterate_succ_apply', hw] using hπ
      rw [heq]; exact MeasurableSet.iUnion (fun w => (ih (MeasurableSet.singleton w)).inter (hπm β w hS))
  -- Step 1: Countable pigeonhole to find `v : Fin d → ℤ` with `μ(E_sep ∩ {π β v = y}) > 0` (and `v ≠ x`):
  have hv_ex : ∃ v : Fin d → ℤ, 0 < (μ (E_sep ∩ {ω | π β ω v = y})).toReal := by
    by_contra hall; push Not at hall
    have hzero : ∀ v : Fin d → ℤ, μ (E_sep ∩ {ω | π β ω v = y}) = 0 := by
      intro v
      have h0 : (μ (E_sep ∩ {ω | π β ω v = y})).toReal = 0 := le_antisymm (hall v) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ _)
    have hcov : E_sep ⊆ ⋃ v : Fin d → ℤ, (E_sep ∩ {ω | π β ω v = y}) := by
      intro ω hω; rw [Set.mem_iUnion]; exact ⟨(π β ω)⁻¹ y, hω, by simp⟩
    have hle : μ E_sep ≤ 0 := (measure_mono hcov).trans (by
      calc μ (⋃ v : Fin d → ℤ, (E_sep ∩ {ω | π β ω v = y}))
          ≤ ∑' v : Fin d → ℤ, μ (E_sep ∩ {ω | π β ω v = y}) := measure_iUnion_le _
        _ = 0 := by simp [hzero])
    have heq0 : μ E_sep = 0 := le_antisymm hle bot_le
    rw [heq0, ENNReal.toReal_zero] at hsep; exact lt_irrefl 0 hsep
  obtain ⟨v, hv_pos⟩ := hv_ex
  let A_good : Set Ω := E_sep ∩ {ω | π β ω v = y}
  have hxv : x ≠ v := by
    intro hxv_eq; subst hxv_eq
    have hne : A_good.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      dsimp only [A_good] at hempty
      rw [hempty, measure_empty, ENNReal.toReal_zero] at hv_pos; exact lt_irrefl 0 hv_pos
    obtain ⟨ω, ⟨_, _, hdisj⟩, hπx⟩ := hne
    exact hdisj 1 0 (by simpa [orbit] using hπx)
  -- Step 2: Build simple lattice path `x = z 0, ..., z r = v` and quiet box `E_box`:
  obtain ⟨r, hr1, z, e_path, hz0, hzr, hz_inj, he_end⟩ := exists_simple_lattice_path x v hxv
  let M_p : ℕ := 2 * r - 1
  have hMp_pos : 0 < M_p := by dsimp only [M_p]; omega
  let palIdx : Fin M_p → Fin r := fun j =>
    if h : j.val < r then ⟨j.val, h⟩ else ⟨2 * r - 2 - j.val, by dsimp only [M_p] at j; omega⟩
  let seq : Fin M_p → ((Fin d → ℤ) × Fin d) := fun j => e_path (palIdx j)
  let R_path : ℕ := max (Finset.univ.sup (fun i : Fin (r + 1) => Finset.univ.sup (fun c : Fin d => (z i c).natAbs)))
    (Finset.univ.sup (fun c : Fin d => max (x c).natAbs (max (y c).natAbs (v c).natAbs)))
  have hz_cube : ∀ i : Fin (r + 1), z i ∈ cubeZ (0 : Fin d → ℤ) R_path := by
    intro i; rw [mem_cubeZ_zero_iff]; intro c
    have h1 : (z i c).natAbs ≤ R_path :=
      le_trans (Finset.le_sup (f := fun c' : Fin d => (z i c').natAbs) (Finset.mem_univ c))
        (le_trans (Finset.le_sup (f := fun i' : Fin (r + 1) => Finset.univ.sup (fun c' : Fin d => (z i' c').natAbs))
          (Finset.mem_univ i)) (le_max_left _ _))
    omega
  have hx_cube : x ∈ cubeZ (0 : Fin d → ℤ) R_path := hz0 ▸ hz_cube 0
  have hv_cube : v ∈ cubeZ (0 : Fin d → ℤ) R_path := hzr ▸ hz_cube ⟨r, Nat.lt_succ_self r⟩
  have hy_cube : y ∈ cubeZ (0 : Fin d → ℤ) R_path := by
    rw [mem_cubeZ_zero_iff]; intro c
    have h1 : (y c).natAbs ≤ R_path :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (Finset.le_sup (f := fun c' : Fin d => max (x c').natAbs (max (y c').natAbs (v c').natAbs))
          (Finset.mem_univ c)) (le_max_right _ _))
    omega
  let E_box : Finset ((Fin d → ℤ) × Fin d) :=
    (cubeZ (0 : Fin d → ℤ) (R_path + 1)).biUnion (fun w => Finset.univ.image (incEdge hd w))
  have he_mem_Ebox : ∀ i : Fin r, e_path i ∈ E_box := by
    intro i
    have htouch : touchesZ (e_path i) (z i.castSucc) := by
      rcases he_end i with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    obtain ⟨k, hk⟩ := (touchesZ_iff_incEdge hd (z i.castSucc) (e_path i)).mp htouch
    have hzc : z i.castSucc ∈ cubeZ (0 : Fin d → ℤ) (R_path + 1) := by
      have h1 := hz_cube i.castSucc; rw [mem_cubeZ_zero_iff] at h1 ⊢; intro c; have ⟨a, b⟩ := h1 c; omega
    exact Finset.mem_biUnion.mpr ⟨z i.castSucc, hzc, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩⟩
  -- Step 3: Pick `m` so `p_0 := (μ (A_good ∩ Q_m)).toReal > 0`, where `δ = β / (m + 2)`!
  let Q_set : ℕ → Set Ω := fun m =>
    {ω | ∀ e ∈ E_box, count e 0 (β / ((m + 2 : ℕ) : ℝ)) ω = 0}
  have hQm_compl : ∀ m : ℕ, (μ (Q_set m)ᶜ).toReal ≤ (E_box.card : ℝ) * (β / ((m + 2 : ℕ) : ℝ)) := by
    intro m
    let δ_m : ℝ := β / ((m + 2 : ℕ) : ℝ)
    have hδm_pos : 0 < δ_m := by dsimp only [δ_m]; positivity
    have hδm_le : δ_m ≤ β := by
      dsimp only [δ_m]; exact div_le_self hβ.le (by exact_mod_cast (by omega : 1 ≤ m + 2))
    have hsub : (Q_set m)ᶜ ⊆ ⋃ e ∈ E_box, {ω | 0 < count e 0 δ_m ω} := by
      intro ω hω; simp only [Set.mem_compl_iff, Q_set, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨e, he, hne⟩ := hω
      exact Set.mem_iUnion₂.mpr ⟨e, he, Nat.pos_of_ne_zero hne⟩
    have h1 := (measure_mono (μ := μ) hsub).trans (measure_biUnion_finset_le (μ := μ) E_box (fun e => {ω | 0 < count e 0 δ_m ω}))
    have hreal : (μ (Q_set m)ᶜ).toReal ≤ ∑ e ∈ E_box, (μ {ω | 0 < count e 0 δ_m ω}).toReal := by
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top μ _)) h1
    refine hreal.trans ?_
    have he_bd : ∀ e ∈ E_box, (μ {ω | 0 < count e 0 δ_m ω}).toReal ≤ δ_m := by
      intro e _
      have hlaw := prob_count_bool_eq_prod μ bells hcount_m hcount_law
        ({(0 : Fin 1)} : Finset (Fin 1)) (fun _ => e) (fun _ => 0) (fun _ => δ_m) δ_m
        (fun _ _ => ⟨le_rfl, hδm_pos, hδm_le, by ring⟩) (fun i _ j _ hne => absurd (Subsingleton.elim i j) hne)
        (fun _ => true)
      have hset : {ω | ∀ i ∈ ({(0 : Fin 1)} : Finset (Fin 1)), (0 < count e 0 δ_m ω) ↔ true = true} =
          {ω | 0 < count e 0 δ_m ω} := by ext ω; simp
      rw [hset] at hlaw; simp only [Finset.prod_singleton, ite_true] at hlaw
      rw [hlaw]; linarith [Real.add_one_le_exp (-δ_m)]
    calc ∑ e ∈ E_box, (μ {ω | 0 < count e 0 δ_m ω}).toReal
        ≤ ∑ _e ∈ E_box, δ_m := Finset.sum_le_sum he_bd
      _ = (E_box.card : ℝ) * δ_m := by simp
  obtain ⟨m, hm_pos⟩ : ∃ m : ℕ, 0 < (μ (A_good ∩ Q_set m)).toReal := by
    let m := Nat.ceil (2 * (E_box.card : ℝ) * β / (μ A_good).toReal)
    refine ⟨m, ?_⟩
    have hQm_lt : (μ (Q_set m)ᶜ).toReal < (μ A_good).toReal := by
      refine (hQm_compl m).trans_lt ?_
      have hm_ge : 2 * (E_box.card : ℝ) * β / (μ A_good).toReal < ((m + 2 : ℕ) : ℝ) := by
        have h1 : 2 * (E_box.card : ℝ) * β / (μ A_good).toReal ≤ (m : ℝ) := Nat.le_ceil _
        push_cast; linarith
      have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ hm2_pos]
      have hmul := (div_lt_iff₀ hv_pos).mp hm_ge
      have hEB_nn : 0 ≤ (E_box.card : ℝ) * β := by positivity
      linarith only [hmul, hEB_nn]
    have hcov : A_good ⊆ (A_good ∩ Q_set m) ∪ (Q_set m)ᶜ := fun ω hω => by
      by_cases hq : ω ∈ Q_set m
      · exact Or.inl ⟨hω, hq⟩
      · exact Or.inr hq
    have hle := (measure_mono (μ := μ) hcov).trans (measure_union_le (μ := μ) _ _)
    have hreal : (μ A_good).toReal ≤ (μ (A_good ∩ Q_set m)).toReal + (μ (Q_set m)ᶜ).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hle
    linarith
  set δ_0 : ℝ := β / ((m + 2 : ℕ) : ℝ)
  set p_0 : ℝ := (μ (A_good ∩ Q_set m)).toReal
  -- Step 4: Define `Swap_m` on `(0, δ_0] × E_box` and prove `p_swap > 0`:
  let subA : Fin M_p → ℝ := fun j => (j.val : ℝ) * (δ_0 / (M_p : ℝ))
  let subB : Fin M_p → ℝ := fun j => ((j.val + 1 : ℕ) : ℝ) * (δ_0 / (M_p : ℝ))
  let S₁ : Finset (Fin M_p × ((Fin d → ℤ) × Fin d)) := Finset.univ ×ˢ E_box
  let k₁ : (Fin M_p × ((Fin d → ℤ) × Fin d)) → ℕ := fun je => if je.2 = seq je.1 then 1 else 0
  let Swap_m : Set Ω := {ω | ∀ je ∈ S₁, count je.2 (subA je.1) (subB je.1) ω = k₁ je}
  have hδ0_pos : 0 < δ_0 := by dsimp only [δ_0]; positivity
  have hδ0_le : δ_0 ≤ β := by dsimp only [δ_0]; exact div_le_self hβ.le (by exact_mod_cast (by omega : 1 ≤ m + 2))
  have hstep_pos : 0 < δ_0 / (M_p : ℝ) := div_pos hδ0_pos (Nat.cast_pos.mpr hMp_pos)
  have hS1_ran : ∀ je ∈ S₁, 0 ≤ subA je.1 ∧ subA je.1 < subB je.1 ∧ subB je.1 ≤ δ_0 := by
    intro je _; refine ⟨by dsimp only [subA]; positivity, ?_, ?_⟩
    · dsimp only [subA, subB]; push_cast; nlinarith
    · dsimp only [subB]
      have hj1 : ((je.1.val + 1 : ℕ) : ℝ) ≤ (M_p : ℝ) := by exact_mod_cast je.1.isLt
      calc ((je.1.val + 1 : ℕ) : ℝ) * (δ_0 / (M_p : ℝ)) ≤ (M_p : ℝ) * (δ_0 / (M_p : ℝ)) :=
            mul_le_mul_of_nonneg_right hj1 hstep_pos.le
        _ = δ_0 := mul_div_cancel₀ δ_0 (Nat.cast_ne_zero.mpr hMp_pos.ne')
  have hS1_disj : ∀ je₁ ∈ S₁, ∀ je₂ ∈ S₁, je₁ ≠ je₂ → je₁.2 = je₂.2 →
      subB je₁.1 ≤ subA je₂.1 ∨ subB je₂.1 ≤ subA je₁.1 := by
    intro je₁ _ je₂ _ hne heq
    have hjne : je₁.1.val ≠ je₂.1.val := fun h => hne (Prod.ext (Fin.ext h) heq)
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · left; dsimp only [subA, subB]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hstep_pos.le
    · right; dsimp only [subA, subB]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hstep_pos.le
  let p_swap : ℝ := ∏ je ∈ S₁,
    Real.exp (-(subB je.1 - subA je.1)) * (subB je.1 - subA je.1) ^ k₁ je / (Nat.factorial (k₁ je) : ℝ)
  have hp_swap_pos : 0 < p_swap := by
    apply Finset.prod_pos; intro je hje
    have hr := hS1_ran je hje
    have hdiff_pos : 0 < subB je.1 - subA je.1 := by linarith
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k₁ je) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  -- Step 5: For EVERY `K ≥ 1`, show `(μ E_target K).toReal ≥ p_swap * p_0`!
  let E_target : ℕ → Set Ω := fun K =>
    {ω | orbit ω 1 x = y ∧ ∀ k, 1 ≤ k → k ≤ K → orbit ω k x ≠ x}
  have hEtarget_meas : ∀ K, MeasurableSet (E_target K) := by
    intro K
    have heq : E_target K = ((fun ω => orbit ω 1 x) ⁻¹' {y}) ∩
        ⋂ k ∈ Finset.Icc 1 K, ((fun ω => orbit ω k x) ⁻¹' {x})ᶜ := by
      ext ω; simp [E_target]
    rw [heq]; exact (horb_m 1 x (MeasurableSet.singleton y)).inter
      (Finset.measurableSet_biInter _ (fun k _ => (horb_m k x (MeasurableSet.singleton x)).compl))
  have hEtarget_ge : ∀ K : ℕ, 1 ≤ K → p_swap * p_0 ≤ (μ (E_target K)).toReal := by
    intro K hK1
    -- Prove `p_swap * p_0 - 2 * ε ≤ (μ (E_target K)).toReal` for every `ε > 0`!
    apply le_of_forall_pos_le_add; intro ε hε
    let ε₀ : ℝ := min (ε / 2) (ε / (2 * (p_swap + 1)))
    have hε0_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
    obtain ⟨T_sub, R_sub, _, _, hBox⟩ :=
      exists_box_orbit_coupling hd hβ Ω μ bells hbells_ran hcount_m hcount_law π hπdef R_path K hε0_pos
    let R_box : ℕ := R_path + K * T_sub * R_sub
    let L_val : ℕ := 2 * (R_box + 4)
    have hL_even : Even L_val := ⟨R_box + 4, by dsimp only [L_val]; ring⟩
    have hL_pos : 0 < L_val := by dsimp only [L_val]; omega
    have : NeZero L_val := ⟨hL_pos.ne'⟩
    have hRL_strict : 2 * (R_box + 2) < L_val := by dsimp only [L_val]; omega
    have hRL_box : 2 * R_box < L_val := by omega
    obtain ⟨N_coup, _, hBoxN⟩ := hBox hL_even hRL_strict
    let k_N : ℕ := max 1 (Nat.ceil N_coup)
    let N_val : ℕ := k_N * (m + 2) * M_p
    have hN_pos : 0 < N_val := Nat.mul_pos (Nat.mul_pos (by dsimp only [k_N]; omega) (by omega)) hMp_pos
    have hN_ge : N_coup ≤ (N_val : ℝ) := by
      have h1 : Nat.ceil N_coup ≤ N_val := by
        have hk : Nat.ceil N_coup ≤ k_N := le_max_right _ _
        have hmul : 1 ≤ (m + 2) * M_p := Nat.mul_pos (by omega) hMp_pos
        calc Nat.ceil N_coup ≤ k_N := hk
          _ = k_N * 1 := (Nat.mul_one _).symm
          _ ≤ k_N * ((m + 2) * M_p) := Nat.mul_le_mul_left k_N hmul
          _ = N_val := by dsimp only [N_val]; ring
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    let N_init : ℕ := k_N * M_p
    have hN_init_eq : (N_init : ℝ) * (β / (N_val : ℝ)) = δ_0 := by
      dsimp only [N_init, N_val, δ_0]
      have hk_ne : (k_N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [k_N]; omega)
      have hm_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hMp_ne : (M_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMp_pos.ne'
      push_cast; field_simp
    obtain ⟨hdisc_all, G_pi, BadMeas, hGpi_zero, hBad_meas, hBad_prob, horb_agree⟩ := hBoxN hN_pos hN_ge
    let disc : Ω → EdgeCfg d L_val N_val hd := fun ω e =>
      decide (0 < count (edgeOfSw e) ((roundOf e.1.1 : ℝ) * (β / (N_val : ℝ)))
        (((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ))) ω)
    let Sw_init : Finset (EdgeSw d L_val N_val hd) :=
      Finset.univ.filter (fun sw => roundOf sw.1.1 < N_init ∧ edgeOfSw sw ∈ E_box)
    let Sw_rest : Finset (EdgeSw d L_val N_val hd) :=
      Finset.univ.filter (fun sw => ¬ (roundOf sw.1.1 < N_init ∧ edgeOfSw sw ∈ E_box))
    -- Deterministic core: if `ω ∈ Swap_m` and `ωe_Q` agrees with `disc ω` on `Sw_rest` and is `false` on `Sw_init`,
    -- then `edgeTorusPerm (disc ω) = edgeTorusPerm ωe_Q * Equiv.swap (redT x) (redT v)`!
    let zeroInit : EdgeCfg d L_val N_val hd → EdgeCfg d L_val N_val hd :=
      fun ωe sw => if sw ∈ Sw_rest then ωe sw else false
    have hperm_swap : ∀ ω ∈ Swap_m,
        edgeTorusPerm hL_even hd (disc ω) =
          edgeTorusPerm hL_even hd (zeroInit (disc ω)) * Equiv.swap (redT x) (redT v) := by
      intro ω hωS
      have hkN_pos : 0 < k_N := by dsimp only [k_N]; omega
      have hNinit_le : N_init ≤ N_val := by
        dsimp only [N_init, N_val]
        calc k_N * M_p = k_N * 1 * M_p := by ring
          _ ≤ k_N * (m + 2) * M_p := Nat.mul_le_mul_right M_p (Nat.mul_le_mul_left k_N (by omega))
      exact det_swap_torus_perm hL_even hd hN_pos hr1 hkN_pos (Nat.le_add_right _ _) hRL_strict
        rfl hNinit_le hβ hN_init_eq x v z e_path hz0 hzr hz_inj hz_cube he_end (fun e => bells e ω)
        (fun j e he => hωS (j, e) (Finset.mem_product.mpr ⟨Finset.mem_univ j, he⟩))
    -- Define `GoodRest` on `EdgeCfg` (depending ONLY on `Sw_rest`, via `zeroInit`!):
    let GoodRest : EdgeCfg d L_val N_val hd → Prop := fun ωe =>
      let σ := edgeTorusPerm hL_even hd (zeroInit ωe)
      σ (redT v) = redT y ∧
      (∀ k, 1 ≤ k → k ≤ K → ((σ : Tor d L_val → Tor d L_val)^[k]) (redT y) ≠ redT y) ∧
      (∀ k, k ≤ K → ((σ : Tor d L_val → Tor d L_val)^[k]) (redT y) ≠ redT x)
    -- Key implication 1: `A_good ∩ Q_set m ∩ G_pi ∩ BadMeasᶜ ⊆ {ω | GoodRest (disc ω)}`!
    have himp1 : ∀ ω, ω ∈ A_good → ω ∈ Q_set m → ω ∈ G_pi → ω ∉ BadMeas → GoodRest (disc ω) := by
      intro ω ⟨⟨hfx, hfy, hdisj⟩, hπv⟩ hQm hGpi hnotBad
      -- On `Q_set m`, every `sw ∈ Sw_init` has `disc ω sw = false`, so `zeroInit (disc ω) = disc ω`!
      have hzero_eq : zeroInit (disc ω) = disc ω := by
        funext sw; dsimp only [zeroInit]
        by_cases hR : sw ∈ Sw_rest
        · simp [hR]
        · simp only [hR, ite_false]
          have hI : sw ∈ Sw_init := by
            simp only [Sw_init, Sw_rest, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
            exact not_not.mp hR
          have ⟨hro_lt, he_in⟩ := (Finset.mem_filter.mp hI).2
          have hcnt0 : count (edgeOfSw sw) ((roundOf sw.1.1 : ℝ) * (β / (N_val : ℝ)))
              (((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ))) ω = 0 := by
            have htot0 : count (edgeOfSw sw) 0 δ_0 ω = 0 := hQm (edgeOfSw sw) he_in
            have hle_tot : count (edgeOfSw sw) ((roundOf sw.1.1 : ℝ) * (β / (N_val : ℝ)))
                (((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ))) ω ≤ count (edgeOfSw sw) 0 δ_0 ω := by
              apply Finset.card_le_card; intro u hu; simp only [Finset.mem_filter] at hu ⊢
              have hb_le : ((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ)) ≤ δ_0 := by
                rw [← hN_init_eq]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hro_lt) (by positivity)
              exact ⟨hu.1, lt_of_le_of_lt (by positivity) hu.2.1, hu.2.2.trans hb_le⟩
            omega
          have hd0 : disc ω sw = false := by dsimp only [disc]; rw [hcnt0]; rfl
          exact hd0.symm
      dsimp only [GoodRest]; rw [hzero_eq]
      have hbox_w : ∀ (w : Fin d → ℤ), w ∈ cubeZ (0 : Fin d → ℤ) R_path → ∀ k ≤ K,
          orbit ω k w ∈ cubeZ (0 : Fin d → ℤ) R_box ∧
          redT (L := L_val) (orbit ω k w) = ((edgeTorusPerm hL_even hd (disc ω) : Tor d L_val → Tor d L_val)^[k]) (redT w) := by
        intro w hw k hk
        obtain ⟨h1, h2, _⟩ := horb_agree ω hGpi hnotBad w hw k hk
        refine ⟨?_, h2⟩
        dsimp only [orbit] at h1 ⊢
        rw [mem_cubeZ_zero_iff] at h1 ⊢; intro c; have ⟨a, b⟩ := h1 c
        have hle : R_path + k * T_sub * R_sub ≤ R_box :=
          sum_mono_pair le_rfl (Nat.mul_le_mul_right R_sub (Nat.mul_le_mul_right T_sub hk))
        omega
      have hx_box : x ∈ cubeZ (0 : Fin d → ℤ) R_box := by
        have hle : R_path ≤ R_box := Nat.le_add_right _ _
        rw [mem_cubeZ_zero_iff] at hx_cube ⊢; intro c; have ⟨a, b⟩ := hx_cube c; omega
      have hy_box : y ∈ cubeZ (0 : Fin d → ℤ) R_box := by
        have hle : R_path ≤ R_box := Nat.le_add_right _ _
        rw [mem_cubeZ_zero_iff] at hy_cube ⊢; intro c; have ⟨a, b⟩ := hy_cube c; omega
      refine ⟨?_, ?_, ?_⟩
      · have h1 := (hbox_w v hv_cube 1 hK1).2
        simp only [orbit, Function.iterate_one] at h1; rw [← h1, hπv]
      · intro k hk1 hkK heq
        obtain ⟨hmem, hred⟩ := hbox_w y hy_cube k hkK
        rw [← hred] at heq
        exact hfy k hk1 (redT_inj_on_cubeZ hRL_box hmem hy_box heq)
      · intro k hkK heq
        obtain ⟨hmem, hred⟩ := hbox_w y hy_cube k hkK
        rw [← hred] at heq
        exact hdisj 0 k (redT_inj_on_cubeZ hRL_box hmem hx_box heq).symm
    -- Key implication 2: `Swap_m ∩ {GoodRest (disc ω)} ∩ G_pi ∩ BadMeasᶜ ⊆ E_target K`!
    have himp2 : ∀ ω, ω ∈ Swap_m → GoodRest (disc ω) → ω ∈ G_pi → ω ∉ BadMeas → ω ∈ E_target K := by
      intro ω hωS ⟨hσv, hσy_free, hσy_nx⟩ hGpi hnotBad
      set σQ := edgeTorusPerm hL_even hd (zeroInit (disc ω))
      set σS := edgeTorusPerm hL_even hd (disc ω)
      have hσ_eq : σS = σQ * Equiv.swap (redT x) (redT v) := hperm_swap ω hωS
      -- Step 1: `σS (redT x) = redT y`, and for all `k ≤ K`, `σS^[k] (redT y) = σQ^[k] (redT y)`!
      have hσS_x : σS (redT x) = redT y := by
        rw [hσ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact hσv
      have hσS_y : ∀ k, k ≤ K → ((σS : Tor d L_val → Tor d L_val)^[k]) (redT y) =
          ((σQ : Tor d L_val → Tor d L_val)^[k]) (redT y) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), hσ_eq, Equiv.Perm.mul_apply]
          have hne_x : ((σQ : Tor d L_val → Tor d L_val)^[k]) (redT y) ≠ redT x := hσy_nx k (by omega)
          have hne_v : ((σQ : Tor d L_val → Tor d L_val)^[k]) (redT y) ≠ redT v := by
            intro heq
            have h1 : ((σQ : Tor d L_val → Tor d L_val)^[k + 1]) (redT y) = redT y := by
              rw [Function.iterate_succ_apply', heq, hσv]
            exact hσy_free (k + 1) (by omega) hk h1
          rw [Equiv.swap_apply_of_ne_of_ne hne_x hne_v]
      have hbox_x : ∀ k ≤ K, orbit ω k x ∈ cubeZ (0 : Fin d → ℤ) R_box ∧
          redT (L := L_val) (orbit ω k x) = ((σS : Tor d L_val → Tor d L_val)^[k]) (redT x) := by
        intro k hk
        obtain ⟨h1, h2, _⟩ := horb_agree ω hGpi hnotBad x hx_cube k hk
        refine ⟨?_, h2⟩
        dsimp only [orbit] at h1 ⊢
        rw [mem_cubeZ_zero_iff] at h1 ⊢; intro c; have ⟨a, b⟩ := h1 c
        have hle : R_path + k * T_sub * R_sub ≤ R_box :=
          sum_mono_pair le_rfl (Nat.mul_le_mul_right R_sub (Nat.mul_le_mul_right T_sub hk))
        omega
      have hy_box : y ∈ cubeZ (0 : Fin d → ℤ) R_box := by
        have hle : R_path ≤ R_box := Nat.le_add_right _ _
        rw [mem_cubeZ_zero_iff] at hy_cube ⊢; intro c; have ⟨a, b⟩ := hy_cube c; omega
      refine ⟨?_, ?_⟩
      · obtain ⟨hmem1, hred1⟩ := hbox_x 1 hK1
        simp only [orbit, Function.iterate_one] at hred1
        exact redT_inj_on_cubeZ hRL_box hmem1 hy_box (hred1.trans hσS_x)
      · intro k hk1 hkK heq
        have hredk := (hbox_x k hkK).2
        rw [heq] at hredk
        have hstep : ((σS : Tor d L_val → Tor d L_val)^[k]) (redT x) =
            ((σS : Tor d L_val → Tor d L_val)^[k - 1]) (redT y) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [Function.iterate_succ_apply, hσS_x]
        rw [hstep, hσS_y (k - 1) (by omega)] at hredk
        exact hσy_nx (k - 1) (by omega) hredk.symm
    -- Step 6: Compute `(μ (Swap_m ∩ {GoodRest (disc ω)})).toReal = p_swap * (μ {GoodRest (disc ω)}).toReal`
    -- by summing over `ω_rest : Sw_rest → Bool` and applying `prob_exact_inter_bool_eq_mul`!
    let extCfg : (Sw_rest → Bool) → EdgeCfg d L_val N_val hd :=
      fun f sw => if h : sw ∈ Sw_rest then f ⟨sw, h⟩ else false
    have hzero_ext : ∀ ω, zeroInit (disc ω) = extCfg (fun sw => disc ω sw.1) := by
      intro ω; funext sw; dsimp only [zeroInit, extCfg]; split_ifs <;> rfl
    let GoodF : Finset (Sw_rest → Bool) := Finset.univ.filter (fun f => GoodRest (extCfg f))
    let fibSet : (Sw_rest → Bool) → Set Ω := fun f => {ω | ∀ sw : Sw_rest, disc ω sw.1 = f sw}
    have hGR_eq : {ω | GoodRest (disc ω)} = ⋃ f ∈ GoodF, fibSet f := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, GoodF, fibSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hG : GoodRest (extCfg (fun sw => disc ω sw.1)) := by
          dsimp only [GoodRest] at h ⊢; rw [hzero_ext ω] at h
          have hze : zeroInit (extCfg (fun sw => disc ω sw.1)) = extCfg (fun sw => disc ω sw.1) := by
            funext sw; dsimp only [zeroInit, extCfg]; split_ifs <;> rfl
          rwa [hze]
        exact ⟨fun sw => disc ω sw.1, hG, fun _ => rfl⟩
      · rintro ⟨f, hf, hmatch⟩
        have heq_z : zeroInit (disc ω) = zeroInit (extCfg f) := by
          funext sw; dsimp only [zeroInit, extCfg]
          split_ifs with hs
          · exact hmatch ⟨sw, hs⟩
          · rfl
        dsimp only [GoodRest] at hf ⊢; rwa [heq_z]
    have hGR_disj : Set.PairwiseDisjoint (GoodF : Set (Sw_rest → Bool)) fibSet := by
      intro f₁ _ f₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
      apply hne; funext sw; rw [← h1 sw, h2 sw]
    have hfib_meas : ∀ f : Sw_rest → Bool, MeasurableSet (fibSet f) := by
      intro f
      have heq : fibSet f =
          ⋂ sw : Sw_rest, if f sw = true then
            (fun ω => count (edgeOfSw sw.1) ((roundOf sw.1.1.1 : ℝ) * (β / (N_val : ℝ)))
              (((roundOf sw.1.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ))) ω) ⁻¹' {k | 0 < k}
          else (fun ω => count (edgeOfSw sw.1) ((roundOf sw.1.1.1 : ℝ) * (β / (N_val : ℝ)))
              (((roundOf sw.1.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ))) ω) ⁻¹' {0} := by
        ext ω; simp only [fibSet, Set.mem_ofPred_eq, Set.mem_iInter, disc]
        refine forall_congr' (fun sw => ?_)
        cases hf : f sw <;> simp [Nat.pos_iff_ne_zero]
      rw [heq]; exact MeasurableSet.iInter (fun sw => by split_ifs <;> exact hcount_m _ _ _ MeasurableSet.of_discrete)
    have hSwap_meas : MeasurableSet Swap_m := by
      have heq : Swap_m = ⋂ je ∈ S₁, (fun ω => count je.2 (subA je.1) (subB je.1) ω) ⁻¹' {k₁ je} := by
        ext ω; simp [Swap_m]
      rw [heq]; exact Finset.measurableSet_biInter _ (fun _ _ => hcount_m _ _ _ MeasurableSet.of_discrete)
    have hfib_indep : ∀ f : Sw_rest → Bool,
        (μ (Swap_m ∩ fibSet f)).toReal = p_swap * (μ (fibSet f)).toReal := by
      intro f
      let flag : EdgeSw d L_val N_val hd → Bool := fun sw => if h : sw ∈ Sw_rest then f ⟨sw, h⟩ else false
      have hset : fibSet f =
          {ω | ∀ sw ∈ Sw_rest, (0 < count (edgeOfSw sw) ((roundOf sw.1.1 : ℝ) * (β / (N_val : ℝ)))
            (((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ))) ω) ↔ flag sw = true} := by
        ext ω; simp only [fibSet, Set.mem_ofPred_eq, disc, flag]
        constructor
        · intro h sw hsw; simp only [hsw, dite_true]
          have h1 := h ⟨sw, hsw⟩; rw [← h1, decide_eq_true_eq]
        · intro h sw; have h1 := h sw.1 sw.2; simp only [sw.2, dite_true] at h1
          exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact h1)
      have hNpos : (0 : ℝ) < (N_val : ℝ) := Nat.cast_pos.mpr hN_pos
      have hstepN : 0 < β / (N_val : ℝ) := div_pos hβ hNpos
      have h2_ran : ∀ sw ∈ Sw_rest, 0 ≤ (roundOf sw.1.1 : ℝ) * (β / (N_val : ℝ)) ∧
          (roundOf sw.1.1 : ℝ) * (β / (N_val : ℝ)) < ((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ)) ∧
          ((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ)) ≤ β ∧
          ((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ)) - (roundOf sw.1.1 : ℝ) * (β / (N_val : ℝ)) = β / (N_val : ℝ) := by
        intro sw _; have hr_lt := roundOf_lt hd sw.1.1
        refine ⟨by positivity, by push_cast; nlinarith, ?_, by push_cast; ring⟩
        calc ((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ))
            ≤ (N_val : ℝ) * (β / (N_val : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hr_lt) hstepN.le
          _ = β := mul_div_cancel₀ β hNpos.ne'
      have h2_disj : ∀ sw₁ ∈ Sw_rest, ∀ sw₂ ∈ Sw_rest, sw₁ ≠ sw₂ → edgeOfSw sw₁ = edgeOfSw sw₂ →
          ((roundOf sw₁.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ)) ≤ (roundOf sw₂.1.1 : ℝ) * (β / (N_val : ℝ)) ∨
          ((roundOf sw₂.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ)) ≤ (roundOf sw₁.1.1 : ℝ) * (β / (N_val : ℝ)) := by
        intro sw₁ _ sw₂ _ hne heq
        have hrne := edgeOfSw_roundOf_ne hne heq
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · left; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hstepN.le
        · right; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hstepN.le
      have h12_disj : ∀ je ∈ S₁, ∀ sw ∈ Sw_rest, je.2 = edgeOfSw sw →
          subB je.1 ≤ (roundOf sw.1.1 : ℝ) * (β / (N_val : ℝ)) ∨
          ((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ)) ≤ subA je.1 := by
        intro je hje sw hsw heq
        have he_in : edgeOfSw sw ∈ E_box := heq ▸ (Finset.mem_product.mp hje).2
        have hnot_lt : ¬ roundOf sw.1.1 < N_init := fun hlt => (Finset.mem_filter.mp hsw).2 ⟨hlt, he_in⟩
        have hge : N_init ≤ roundOf sw.1.1 := Nat.le_of_not_lt hnot_lt
        left
        calc subB je.1 ≤ δ_0 := (hS1_ran je hje).2.2
          _ = (N_init : ℝ) * (β / (N_val : ℝ)) := hN_init_eq.symm
          _ ≤ (roundOf sw.1.1 : ℝ) * (β / (N_val : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hstepN.le
      rw [hset]
      have hprod1 := prob_exact_inter_bool_eq_mul μ bells hcount_m hcount_law
        S₁ Prod.snd (fun je => subA je.1) (fun je => subB je.1) k₁
        Sw_rest edgeOfSw (fun sw => (roundOf sw.1.1 : ℝ) * (β / (N_val : ℝ)))
        (fun sw => ((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ))) (β / (N_val : ℝ))
        (fun je hje => let hr := hS1_ran je hje; ⟨hr.1, hr.2.1, hr.2.2.trans hδ0_le⟩)
        h2_ran hS1_disj h2_disj h12_disj flag
      have hprod2 := prob_count_bool_eq_prod μ bells hcount_m hcount_law
        Sw_rest edgeOfSw (fun sw => (roundOf sw.1.1 : ℝ) * (β / (N_val : ℝ)))
        (fun sw => ((roundOf sw.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ))) (β / (N_val : ℝ))
        h2_ran h2_disj flag
      rw [hprod1, hprod2]
    have hSwap_inter_GR : (μ (Swap_m ∩ {ω | GoodRest (disc ω)})).toReal =
        p_swap * (μ {ω | GoodRest (disc ω)}).toReal := by
      rw [hGR_eq, Set.inter_iUnion₂]
      rw [measure_biUnion_finset (fun a ha b hb hne => (hGR_disj ha hb hne).mono Set.inter_subset_right Set.inter_subset_right)
            (fun f _ => hSwap_meas.inter (hfib_meas f)),
          measure_biUnion_finset hGR_disj (fun f _ => hfib_meas f),
          ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _),
          ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun f _ => hfib_indep f)
    -- Step 7: Combine `himp1`, `himp2`, and `hSwap_inter_GR`!
    have hGR_ge : p_0 - ε₀ ≤ (μ {ω | GoodRest (disc ω)}).toReal := by
      have hsub1 : A_good ∩ Q_set m ⊆ {ω | GoodRest (disc ω)} ∪ BadMeas ∪ G_piᶜ := by
        intro ω ⟨hA, hQ⟩
        by_cases hG : ω ∈ G_pi
        · by_cases hB : ω ∈ BadMeas
          · exact Or.inl (Or.inr hB)
          · exact Or.inl (Or.inl (himp1 ω hA hQ hG hB))
        · exact Or.inr hG
      have hle := (measure_mono (μ := μ) hsub1).trans
        ((measure_union_le (μ := μ) _ _).trans (sum_mono_pair (measure_union_le (μ := μ) _ _) le_rfl))
      rw [hGpi_zero, add_zero] at hle
      have hreal : p_0 ≤ (μ {ω | GoodRest (disc ω)}).toReal + (μ BadMeas).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hle
      linarith only [hreal, hBad_prob]
    have hEt_ge : (μ (Swap_m ∩ {ω | GoodRest (disc ω)})).toReal - ε₀ ≤ (μ (E_target K)).toReal := by
      have hsub2 : Swap_m ∩ {ω | GoodRest (disc ω)} ⊆ E_target K ∪ BadMeas ∪ G_piᶜ := by
        intro ω ⟨hS, hGR⟩
        by_cases hG : ω ∈ G_pi
        · by_cases hB : ω ∈ BadMeas
          · exact Or.inl (Or.inr hB)
          · exact Or.inl (Or.inl (himp2 ω hS hGR hG hB))
        · exact Or.inr hG
      have hle := (measure_mono (μ := μ) hsub2).trans
        ((measure_union_le (μ := μ) _ _).trans (sum_mono_pair (measure_union_le (μ := μ) _ _) le_rfl))
      rw [hGpi_zero, add_zero] at hle
      have hreal : (μ (Swap_m ∩ {ω | GoodRest (disc ω)})).toReal ≤ (μ (E_target K)).toReal + (μ BadMeas).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hle
      linarith only [hreal, hBad_prob]
    have hε_bd : p_swap * ε₀ + ε₀ ≤ ε := by
      have h1 : ε₀ ≤ ε / 2 := min_le_left _ _
      have h2 : ε₀ ≤ ε / (2 * (p_swap + 1)) := min_le_right _ _
      have h3 : (p_swap + 1) * ε₀ ≤ ε / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * (p_swap + 1))).mp h2; linarith
      nlinarith only [h1, h3, hε0_pos, hp_swap_pos]
    rw [hSwap_inter_GR] at hEt_ge
    nlinarith only [hGR_ge, hEt_ge, hε_bd, hp_swap_pos]
  -- Step 8: Let `K → ∞` (`E_target (K + 1) ↓ {orbit 1 x = y ∧ free x} ⊆ E_same`)!
  have hanti : Antitone (fun K : ℕ => E_target (K + 1)) := by
    intro a b hab ω ⟨h1, h2⟩; exact ⟨h1, fun k hk1 hk2 => h2 k hk1 (hk2.trans (Nat.succ_le_succ hab))⟩
  have hinter : (⋂ K : ℕ, E_target (K + 1)) = {ω | orbit ω 1 x = y ∧ free ω x} := by
    ext ω; simp only [Set.mem_iInter, E_target, Set.mem_ofPred_eq, free]
    constructor
    · intro h; refine ⟨(h 0).1, fun k hk => (h k).2 k hk (by omega)⟩
    · rintro ⟨h1, h2⟩ K; exact ⟨h1, fun k hk _ => h2 k hk⟩
  have htend : Filter.Tendsto (fun K : ℕ => (μ (E_target (K + 1))).toReal) Filter.atTop
      (nhds (μ {ω | orbit ω 1 x = y ∧ free ω x}).toReal) := by
    rw [← hinter]
    have h1 := tendsto_measure_iInter_atTop (μ := μ)
      (fun K => (hEtarget_meas (K + 1)).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h1
  have hlim_ge : p_swap * p_0 ≤ (μ {ω | orbit ω 1 x = y ∧ free ω x}).toReal :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun K _ => hEtarget_ge (K + 1) (by omega)⟩)
  have hsub_same : {ω | orbit ω 1 x = y ∧ free ω x} ⊆ {ω | free ω x ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n x = y} :=
    fun ω ⟨h1, h2⟩ => ⟨h2, 1, by omega, h1⟩
  have hle_same : (μ {ω | orbit ω 1 x = y ∧ free ω x}).toReal ≤
      (μ {ω | free ω x ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n x = y}).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_same)
  have hpos_prod : 0 < p_swap * p_0 := mul_pos hp_swap_pos hm_pos
  linarith only [hpos_prod, hlim_ge, hle_same]

end
end TothOCW
