import Mathlib
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ColorLaw

noncomputable section
namespace FCCC.CB

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock
open scoped Classical Topology

abbrev X' (l : ℕ) := Fin 3 → ZMod (l + 3)
abbrev E' (l : ℕ) := X' l × Fin 3
abbrev V' (l : ℕ) := (l + 3) ^ 3
abbrev W' (l : ℕ) := E' l → Finset ℝ
abbrev EI' := Z × Fin 3

def tip' {l : ℕ} (e : E' l) : X' l := fun i => e.1 i + if i = e.2 then 1 else 0

def perm' {l : ℕ} (w : W' l) : Equiv.Perm (X' l) :=
  let A := (Finset.univ : Finset (E' l)).biUnion (fun e => (w e).image (fun t => (e, t)))
  (A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2))).foldl
    (fun (p : Equiv.Perm (X' l)) z => p.trans (Equiv.swap z.1.1 (tip' z.1))) 1

def len' {l : ℕ} (w : W' l) (x : X' l) : ℕ :=
  ((List.range (V' l + 1)).filter (fun n => decide (0 < n ∧ (perm' w ^ n) x = x))).headD 0

def wt' {l : ℕ} (b : ℝ) (w : W' l) : ℝ :=
  ∏ x : X' l, (2 * Real.cosh (b * (len' w x : ℝ) / 2)) ^ ((1 : ℝ) / len' w x)

def clock' {l n : ℕ} (e : Fin n → E' l) (t : Fin n → ℝ) : W' l :=
  fun a : E' l => ((Finset.univ : Finset (Fin n)).filter (fun i => e i = a)).image t

def raw' (l : ℕ) (a b : ℝ) (F : W' l → ℝ) : ℝ :=
  ∑' n : ℕ, (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
    ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' b (clock' e t) * F (clock' e t)

def av' (l : ℕ) (a b : ℝ) (F : W' l → ℝ) : ℝ :=
  raw' l a b F / raw' l a b (fun _ => 1)

def cyl (S : Finset EI') := {e : EI' // e ∈ S} → Finset ℝ

def measCyl (S : Finset EI') : MeasurableSpace (cyl S) :=
  MeasurableSpace.comap
    (fun w : cyl S => fun z : {e : EI' // e ∈ S} × ℚ =>
      ((w z.1).filter (fun t => t ≤ (z.2 : ℝ))).card) inferInstance

def view' (S : Finset EI') {l : ℕ} (x : X' l) (w : W' l) : cyl S :=
  fun e : {e : EI' // e ∈ S} => w ((fun i => x i + (e.1.1 i : ZMod (l + 3))), e.1.2)

def read' (S : Finset EI') (o : Option ℕ) (F : cyl S → ℝ) (l : ℕ) (x : X' l) (w : W' l) : ℝ :=
  match o with
  | none => F (view' S x w)
  | some k => if k < len' w x then 1 else 0

-- ============================================================================
-- Section 1: Uniform single-swap weight ratio: 1/4 ≤ wt(σ * swap) / wt(σ) ≤ 4
-- ============================================================================

lemma len'_eq_period {l : ℕ} (w : W' l) (x : X' l) :
    len' w x = Function.minimalPeriod (perm' w) x :=
  FTOD.head_period l (perm' w) x

lemma wt'_eq_weight {l : ℕ} (b : ℝ) (w : W' l) :
    wt' b w = FTOD.weight b (perm' w) :=
  FTOD.raw_weight l b (perm' w)

lemma cosh_two_bounds (b : ℝ) (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (|b| * u / 2) ≤ 2 * Real.cosh (b * u / 2) ∧
    2 * Real.cosh (b * u / 2) ≤ 2 * Real.exp (|b| * u / 2) := by
  have heq : 2 * Real.cosh (b * u / 2) = Real.exp (b * u / 2) + Real.exp (-(b * u / 2)) := by
    rw [Real.cosh_eq]; ring
  rw [heq]
  by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg hb]
    have h1 : Real.exp (-(b * u / 2)) ≤ Real.exp (b * u / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact ⟨by linarith [Real.exp_pos (-(b * u / 2))], by linarith⟩
  · push Not at hb
    rw [abs_of_neg hb, neg_mul, neg_div]
    have h1 : Real.exp (b * u / 2) ≤ Real.exp (-(b * u / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact ⟨by linarith [Real.exp_pos (b * u / 2)], by linarith⟩

private lemma period_pos_fin {α : Type} [Fintype α] (σ : Equiv.Perm α) (x : α) :
    0 < Function.minimalPeriod σ x := by
  have ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (σ ^ n) x)
  have hper : x ∈ Function.periodicPts σ := by
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm he.symm (by omega)
    refine ⟨j - i, by omega, ?_⟩
    change (σ ^ (j - i)) x = x
    have : (σ ^ i) ((σ ^ (j - i)) x) = (σ ^ i) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega, he]
    exact (σ ^ i).injective this
  exact Function.minimalPeriod_pos_of_mem_periodicPts hper

private lemma pow_mod_period {α : Type} [Fintype α] (σ : Equiv.Perm α) (x : α) (k : ℕ) :
    (σ ^ k) x = (σ ^ (Nat.mod k (Function.minimalPeriod σ x))) x := by
  set L := Function.minimalPeriod σ x
  have hdiv := Nat.div_add_mod k L
  conv_lhs => rw [← hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, pow_mul]
  have hfix (d : ℕ) : ((σ ^ L) ^ d) x = x := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      exact Function.isPeriodicPt_minimalPeriod σ x
  rw [hfix]; rfl

private lemma minimalPeriod_pow_eq {α : Type} [Fintype α] (σ : Equiv.Perm α) (x : α) (k : ℕ) :
    Function.minimalPeriod σ ((σ ^ k) x) = Function.minimalPeriod σ x := by
  have hiff (n : ℕ) : Function.IsPeriodicPt σ n ((σ ^ k) x) ↔ Function.IsPeriodicPt σ n x := by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow]
    change (σ ^ n) ((σ ^ k) x) = (σ ^ k) x ↔ (σ ^ n) x = x
    rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm n k, pow_add, Equiv.Perm.mul_apply]
    exact (σ ^ k).injective.eq_iff
  exact le_antisymm
    (Function.IsPeriodicPt.minimalPeriod_le (period_pos_fin σ x)
      ((hiff _).mpr (Function.isPeriodicPt_minimalPeriod σ x)))
    (Function.IsPeriodicPt.minimalPeriod_le (period_pos_fin σ ((σ ^ k) x))
      ((hiff _).mp (Function.isPeriodicPt_minimalPeriod σ ((σ ^ k) x))))

lemma prod_orbit_weight {α : Type} [Fintype α] [DecidableEq α] (b : ℝ) (σ : Equiv.Perm α)
    (x : α) (S : Finset α)
    (hS : S = (Finset.range (Function.minimalPeriod σ x)).image (fun k => (σ ^ k) x)) :
    ∏ y ∈ S, (2 * Real.cosh (b * (Function.minimalPeriod σ y : ℝ) / 2)) ^
        ((1 : ℝ) / Function.minimalPeriod σ y) =
      2 * Real.cosh (b * (Function.minimalPeriod σ x : ℝ) / 2) := by
  set L := Function.minimalPeriod σ x
  have hL : 0 < L := period_pos_fin σ x
  have hinj : Set.InjOn (fun k => (σ ^ k) x) (Finset.range L : Set ℕ) := by
    have hlt_ne : ∀ i j, i < j → j < L → (σ ^ i) x ≠ (σ ^ j) x := by
      intro i j hlt hj he
      have hp : Function.IsPeriodicPt σ (j - i) x := by
        change (σ ^ (j - i)) x = x
        have : (σ ^ i) ((σ ^ (j - i)) x) = (σ ^ i) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega, he]
        exact (σ ^ i).injective this
      have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < j - i) hp
      omega
    intro i hi j hj he
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    change (σ ^ i) x = (σ ^ j) x at he
    rcases lt_trichotomy i j with h | h | h
    · exact (hlt_ne i j h hj he).elim
    · exact h
    · exact (hlt_ne j i h hi he.symm).elim
  rw [hS, Finset.prod_image hinj]
  have hconst : ∀ k ∈ Finset.range L,
      (2 * Real.cosh (b * (Function.minimalPeriod σ ((σ ^ k) x) : ℝ) / 2)) ^
        ((1 : ℝ) / Function.minimalPeriod σ ((σ ^ k) x)) =
      (2 * Real.cosh (b * (L : ℝ) / 2)) ^ ((1 : ℝ) / (L : ℝ)) := fun k _ => by
    rw [minimalPeriod_pow_eq σ x k]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_range,
    ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [Real.one_le_cosh (b * (L : ℝ) / 2)])]
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  simp [hLne]

lemma weight_swap_same_cycle {α : Type} [Fintype α] [DecidableEq α] (b : ℝ)
    (σ : Equiv.Perm α) {x y : α} (hne : x ≠ y)
    (hsame : ∃ k : ℕ, (σ ^ k) x = y) :
    (1 / 2 : ℝ) * FTOD.weight b σ ≤ FTOD.weight b (σ * Equiv.swap x y) ∧
    FTOD.weight b (σ * Equiv.swap x y) ≤ 4 * FTOD.weight b σ := by
  set σ' := σ * Equiv.swap x y
  set L := Function.minimalPeriod σ x
  have hL : 0 < L := period_pos_fin σ x
  obtain ⟨k0, hk0⟩ := hsame
  set m := Nat.mod k0 L
  have hm_lt : m < L := Nat.mod_lt k0 hL
  have hm_eq : (σ ^ m) x = y := (pow_mod_period σ x k0).symm.trans hk0
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, pow_zero, Equiv.Perm.one_apply] at hm_eq
    exact hne hm_eq
  let ox : Finset α := (Finset.range L).image fun j => (σ ^ j) x
  let o1 : Finset α := (Finset.range (L - m)).image fun j => (σ ^ j) (σ y)
  let o2 : Finset α := (Finset.range m).image fun j => (σ ^ j) (σ x)
  have hmem_ox (z : α) : z ∈ ox ↔ ∃ j : ℕ, (σ ^ j) x = z := by
    constructor
    · intro hz; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact Finset.mem_image.mpr ⟨Nat.mod j L, Finset.mem_range.mpr (Nat.mod_lt j hL),
        (pow_mod_period σ x j).symm⟩
  have hpow_o1 (j : ℕ) (hj : j < L - m) : (σ' ^ j) (σ y) = (σ ^ j) (σ y) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hne_x : (σ ^ j) (σ y) ≠ x := by
        intro he
        have : (σ ^ (m + j + 1)) x = x := by
          rw [show m + j + 1 = j + 1 + m by omega, pow_add, Equiv.Perm.mul_apply, hm_eq,
            pow_succ, Equiv.Perm.mul_apply, he]
        have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < m + j + 1) this
        omega
      have hne_y : (σ ^ j) (σ y) ≠ y := by
        intro he
        have : (σ ^ (j + 1)) x = x := by
          have h1 : (σ ^ (j + 1 + m)) x = (σ ^ m) x := by
            rw [pow_add, Equiv.Perm.mul_apply, hm_eq, pow_succ, Equiv.Perm.mul_apply, he]
          rw [show j + 1 + m = m + (j + 1) by omega, pow_add, Equiv.Perm.mul_apply] at h1
          exact (σ ^ m).injective h1
        have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < j + 1) this
        omega
      dsimp only [σ']
      change σ (Equiv.swap x y ((σ ^ j) (σ y))) = (σ ^ (j + 1)) (σ y)
      rw [Equiv.swap_apply_of_ne_of_ne hne_x hne_y, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hper_o1 : Function.minimalPeriod σ' (σ y) = L - m := by
    have hpt : Function.IsPeriodicPt σ' (L - m) (σ y) := by
      change (σ' ^ (L - m)) (σ y) = σ y
      rw [show L - m = (L - m - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
        hpow_o1 (L - m - 1) (by omega)]
      have he : (σ ^ (L - m - 1)) (σ y) = x := by
        have h1 : (σ ^ (L - m - 1 + 1 + m)) x = x := by
          rw [show L - m - 1 + 1 + m = L by omega]
          exact Function.isPeriodicPt_minimalPeriod σ x
        rwa [pow_add, Equiv.Perm.mul_apply, hm_eq, pow_succ, Equiv.Perm.mul_apply] at h1
      rw [he]; change σ (Equiv.swap x y x) = σ y; rw [Equiv.swap_apply_left]
    refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le (by omega) hpt) ?_
    by_contra! hlt
    have hpos : 0 < Function.minimalPeriod σ' (σ y) := period_pos_fin σ' (σ y)
    have hp := Function.isPeriodicPt_minimalPeriod σ' (σ y)
    change (σ' ^ Function.minimalPeriod σ' (σ y)) (σ y) = σ y at hp
    rw [hpow_o1 _ hlt] at hp
    have h1 : (σ ^ Function.minimalPeriod σ' (σ y)) y = y :=
      σ.injective (by simpa [← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ] using hp)
    have h2 : (σ ^ Function.minimalPeriod σ' (σ y)) x = x := by
      have : (σ ^ (Function.minimalPeriod σ' (σ y) + m)) x = (σ ^ m) x := by
        rw [pow_add, Equiv.Perm.mul_apply, hm_eq, h1]
      rw [show Function.minimalPeriod σ' (σ y) + m = m + Function.minimalPeriod σ' (σ y) by omega,
        pow_add, Equiv.Perm.mul_apply] at this
      exact (σ ^ m).injective this
    have := Function.IsPeriodicPt.minimalPeriod_le hpos h2
    omega
  have hpow_o2 (j : ℕ) (hj : j < m) : (σ' ^ j) (σ x) = (σ ^ j) (σ x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hne_x : (σ ^ j) (σ x) ≠ x := by
        intro he
        have : (σ ^ (j + 1)) x = x := by simpa [pow_succ] using he
        have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < j + 1) this
        omega
      have hne_y : (σ ^ j) (σ x) ≠ y := by
        intro he
        have h1 : (σ ^ (j + 1)) x = (σ ^ m) x := by
          rw [pow_succ, Equiv.Perm.mul_apply, he, hm_eq]
        have h2 : (σ ^ (m - (j + 1))) x = x := by
          have : (σ ^ (j + 1)) ((σ ^ (m - (j + 1))) x) = (σ ^ (j + 1)) x := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, show j + 1 + (m - (j + 1)) = m by omega, h1]
          exact (σ ^ (j + 1)).injective this
        have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < m - (j + 1)) h2
        omega
      dsimp only [σ']
      change σ (Equiv.swap x y ((σ ^ j) (σ x))) = (σ ^ (j + 1)) (σ x)
      rw [Equiv.swap_apply_of_ne_of_ne hne_x hne_y, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hper_o2 : Function.minimalPeriod σ' (σ x) = m := by
    have hpt : Function.IsPeriodicPt σ' m (σ x) := by
      change (σ' ^ m) (σ x) = σ x
      rw [show m = (m - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
        hpow_o2 (m - 1) (by omega)]
      have he : (σ ^ (m - 1)) (σ x) = y := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, show m - 1 + 1 = m by omega, hm_eq]
      rw [he]; change σ (Equiv.swap x y y) = σ x; rw [Equiv.swap_apply_right]
    refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le hm_pos hpt) ?_
    by_contra! hlt
    have hpos : 0 < Function.minimalPeriod σ' (σ x) := period_pos_fin σ' (σ x)
    have hp := Function.isPeriodicPt_minimalPeriod σ' (σ x)
    change (σ' ^ Function.minimalPeriod σ' (σ x)) (σ x) = σ x at hp
    rw [hpow_o2 _ hlt] at hp
    have h1 : (σ ^ Function.minimalPeriod σ' (σ x)) x = x :=
      σ.injective (by simpa [← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ] using hp)
    have := Function.IsPeriodicPt.minimalPeriod_le hpos h1
    omega
  have hdisj : Disjoint o1 o2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨j2, hj2, he⟩ := Finset.mem_image.mp hz2
    rw [Finset.mem_range] at hj1 hj2
    have h1 : (σ ^ (j1 + 1 + m)) x = (σ ^ (j2 + 1)) x := by
      rw [pow_add, Equiv.Perm.mul_apply, hm_eq, pow_succ, Equiv.Perm.mul_apply, ← he,
        pow_succ, Equiv.Perm.mul_apply]
    have h2 : (σ ^ (j1 + 1 + m - (j2 + 1))) x = x := by
      have : (σ ^ (j2 + 1)) ((σ ^ (j1 + 1 + m - (j2 + 1))) x) = (σ ^ (j2 + 1)) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add,
          show j2 + 1 + (j1 + 1 + m - (j2 + 1)) = j1 + 1 + m by omega, h1]
      exact (σ ^ (j2 + 1)).injective this
    have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < j1 + 1 + m - (j2 + 1)) h2
    have : j1 + 1 + m - (j2 + 1) < L := by omega
    omega
  have hunion : o1 ∪ o2 = ox := by
    ext z; rw [Finset.mem_union, hmem_ox]
    constructor
    · rintro (hz | hz)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨j + 1 + m, by rw [pow_add, Equiv.Perm.mul_apply, hm_eq, pow_succ, Equiv.Perm.mul_apply]⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨j + 1, by rw [pow_succ, Equiv.Perm.mul_apply]⟩
    · rintro ⟨j, rfl⟩
      set r := Nat.mod j L
      have hr_lt : r < L := Nat.mod_lt j hL
      have hr_eq : (σ ^ r) x = (σ ^ j) x := (pow_mod_period σ x j).symm
      rw [← hr_eq]
      by_cases h0 : r = 0
      · left; refine Finset.mem_image.mpr ⟨L - m - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [h0, pow_zero, Equiv.Perm.one_apply]
        have h1 : (σ ^ (L - m - 1 + 1 + m)) x = x := by
          rw [show L - m - 1 + 1 + m = L by omega]
          exact Function.isPeriodicPt_minimalPeriod σ x
        rwa [pow_add, Equiv.Perm.mul_apply, hm_eq, pow_succ, Equiv.Perm.mul_apply] at h1
      by_cases hle : r ≤ m
      · right; refine Finset.mem_image.mpr ⟨r - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_succ, show r - 1 + 1 = r by omega]
      · left; refine Finset.mem_image.mpr ⟨r - m - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_succ, ← hm_eq, ← Equiv.Perm.mul_apply, ← pow_add,
          show r - m - 1 + 1 + m = r by omega]
  have ho1_eq : o1 = (Finset.range (Function.minimalPeriod σ' (σ y))).image fun j => (σ' ^ j) (σ y) := by
    rw [hper_o1]; exact Finset.image_congr fun j hj => (hpow_o1 j (Finset.mem_range.mp hj)).symm
  have ho2_eq : o2 = (Finset.range (Function.minimalPeriod σ' (σ x))).image fun j => (σ' ^ j) (σ x) := by
    rw [hper_o2]; exact Finset.image_congr fun j hj => (hpow_o2 j (Finset.mem_range.mp hj)).symm
  have houtside (z : α) (hz : z ∉ ox) : Function.minimalPeriod σ' z = Function.minimalPeriod σ z := by
    have hpow (j : ℕ) : (σ' ^ j) z = (σ ^ j) z := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have hnx : (σ ^ j) z ≠ x := fun he => hz ((hmem_ox z).mpr (by
          refine ⟨L - Nat.mod j L, ?_⟩
          have h1 : (σ ^ j) ((σ ^ (L - Nat.mod j L)) x) = (σ ^ j) z := by
            rw [he, ← Equiv.Perm.mul_apply, ← pow_add,
              show j + (L - Nat.mod j L) = (j / L + 1) * L by
                have hdm : L * (j / L) + Nat.mod j L = j := Nat.div_add_mod j L; have hml : Nat.mod j L < L := Nat.mod_lt j hL
                rw [add_mul, one_mul, mul_comm (j / L) L]; omega,
              mul_comm, pow_mul]
            have hfix (d : ℕ) : ((σ ^ L) ^ d) x = x := by
              induction d with
              | zero => simp
              | succ d ihd =>
                rw [pow_succ', Equiv.Perm.mul_apply, ihd]
                exact Function.isPeriodicPt_minimalPeriod σ x
            rw [hfix]
          exact (σ ^ j).injective h1))
        have hny : (σ ^ j) z ≠ y := fun he => hz ((hmem_ox z).mpr (by
          refine ⟨L - Nat.mod j L + m, ?_⟩
          have h2 : (σ ^ j) ((σ ^ (L - Nat.mod j L + m)) x) = (σ ^ j) z := by
            rw [he, ← hm_eq, ← Equiv.Perm.mul_apply, ← pow_add,
              show j + (L - Nat.mod j L + m) = m + (j / L + 1) * L by
                have hdm : L * (j / L) + Nat.mod j L = j := Nat.div_add_mod j L; have hml : Nat.mod j L < L := Nat.mod_lt j hL
                rw [add_mul, one_mul, mul_comm (j / L) L]; omega,
              pow_add, Equiv.Perm.mul_apply, mul_comm _ L, pow_mul]
            have hfix (d : ℕ) : ((σ ^ L) ^ d) x = x := by
              induction d with
              | zero => simp
              | succ d ihd =>
                rw [pow_succ', Equiv.Perm.mul_apply, ihd]
                exact Function.isPeriodicPt_minimalPeriod σ x
            rw [hfix]
          exact (σ ^ j).injective h2))
        change σ (Equiv.swap x y ((σ ^ j) z)) = (σ ^ (j + 1)) z
        rw [Equiv.swap_apply_of_ne_of_ne hnx hny, ← Equiv.Perm.mul_apply, ← pow_succ']
    have hpt (n : ℕ) : Function.IsPeriodicPt σ' n z ↔ Function.IsPeriodicPt σ n z := by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt]
      change (σ' ^ n) z = z ↔ (σ ^ n) z = z
      rw [hpow n]
    exact le_antisymm
      (Function.IsPeriodicPt.minimalPeriod_le (period_pos_fin σ z)
        ((hpt _).mpr (Function.isPeriodicPt_minimalPeriod σ z)))
      (Function.IsPeriodicPt.minimalPeriod_le (period_pos_fin σ' z)
        ((hpt _).mp (Function.isPeriodicPt_minimalPeriod σ' z)))
  have hprod_split (τ : Equiv.Perm α) : FTOD.weight b τ =
      (∏ z ∈ ox, (2 * Real.cosh (b * (Function.minimalPeriod τ z : ℝ) / 2)) ^
          ((1 : ℝ) / Function.minimalPeriod τ z)) *
      (∏ z ∈ Finset.univ \ ox, (2 * Real.cosh (b * (Function.minimalPeriod τ z : ℝ) / 2)) ^
          ((1 : ℝ) / Function.minimalPeriod τ z)) := by
    rw [FTOD.weight, ← Finset.prod_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  rw [hprod_split σ, hprod_split σ']
  have hrest_eq : ∏ z ∈ Finset.univ \ ox, (2 * Real.cosh (b * (Function.minimalPeriod σ' z : ℝ) / 2)) ^
      ((1 : ℝ) / Function.minimalPeriod σ' z) =
    ∏ z ∈ Finset.univ \ ox, (2 * Real.cosh (b * (Function.minimalPeriod σ z : ℝ) / 2)) ^
      ((1 : ℝ) / Function.minimalPeriod σ z) :=
    Finset.prod_congr rfl fun z hz => by rw [houtside z (Finset.mem_sdiff.mp hz).2]
  have hrest_nn : 0 ≤ ∏ z ∈ Finset.univ \ ox, (2 * Real.cosh (b * (Function.minimalPeriod σ z : ℝ) / 2)) ^
      ((1 : ℝ) / Function.minimalPeriod σ z) :=
    Finset.prod_nonneg fun z _ => Real.rpow_nonneg (by linarith [Real.one_le_cosh (b * (Function.minimalPeriod σ z : ℝ) / 2)]) _
  rw [hrest_eq]
  have hL_prod : ∏ z ∈ ox, (2 * Real.cosh (b * (Function.minimalPeriod σ z : ℝ) / 2)) ^
      ((1 : ℝ) / Function.minimalPeriod σ z) = 2 * Real.cosh (b * (L : ℝ) / 2) :=
    prod_orbit_weight b σ x ox rfl
  have hR_prod : ∏ z ∈ ox, (2 * Real.cosh (b * (Function.minimalPeriod σ' z : ℝ) / 2)) ^
      ((1 : ℝ) / Function.minimalPeriod σ' z) =
    2 * Real.cosh (b * ((L - m : ℕ) : ℝ) / 2) * (2 * Real.cosh (b * (m : ℝ) / 2)) := by
    rw [← hunion, Finset.prod_union hdisj,
      prod_orbit_weight b σ' (σ y) o1 ho1_eq,
      prod_orbit_weight b σ' (σ x) o2 ho2_eq, hper_o1, hper_o2]
  rw [hL_prod, hR_prod]
  have h0 := cosh_two_bounds b (L : ℝ) (Nat.cast_nonneg _)
  have h1 := cosh_two_bounds b ((L - m : ℕ) : ℝ) (Nat.cast_nonneg _)
  have h2 := cosh_two_bounds b (m : ℝ) (Nat.cast_nonneg _)
  have hadd : Real.exp (|b| * ((L - m : ℕ) : ℝ) / 2) * Real.exp (|b| * (m : ℝ) / 2) =
      Real.exp (|b| * (L : ℝ) / 2) := by
    rw [← Real.exp_add]; congr 1
    push_cast [Nat.cast_sub hm_lt.le]; ring
  constructor
  · have hlow : (1 / 2 : ℝ) * (2 * Real.cosh (b * (L : ℝ) / 2)) ≤
        2 * Real.cosh (b * ((L - m : ℕ) : ℝ) / 2) * (2 * Real.cosh (b * (m : ℝ) / 2)) := by
      have hm1 := mul_le_mul h1.1 h2.1 (Real.exp_pos _).le (by linarith [Real.one_le_cosh (b * ((L - m : ℕ) : ℝ) / 2)])
      rw [hadd] at hm1
      linarith [h0.2]
    have := mul_le_mul_of_nonneg_right hlow hrest_nn
    linarith
  · have hhi : 2 * Real.cosh (b * ((L - m : ℕ) : ℝ) / 2) * (2 * Real.cosh (b * (m : ℝ) / 2)) ≤
        4 * (2 * Real.cosh (b * (L : ℝ) / 2)) := by
      have hm2 := mul_le_mul h1.2 h2.2 (by linarith [Real.one_le_cosh (b * (m : ℝ) / 2)])
        (by positivity)
      rw [show 2 * Real.exp (|b| * ((L - m : ℕ) : ℝ) / 2) * (2 * Real.exp (|b| * (m : ℝ) / 2)) =
          4 * (Real.exp (|b| * ((L - m : ℕ) : ℝ) / 2) * Real.exp (|b| * (m : ℝ) / 2)) by ring, hadd] at hm2
      linarith [h0.1]
    have := mul_le_mul_of_nonneg_right hhi hrest_nn
    linarith

lemma weight_swap_ratio {α : Type} [Fintype α] [DecidableEq α] (b : ℝ)
    (σ : Equiv.Perm α) (x y : α) :
    (1 / 4 : ℝ) * FTOD.weight b σ ≤ FTOD.weight b (σ * Equiv.swap x y) ∧
    FTOD.weight b (σ * Equiv.swap x y) ≤ 4 * FTOD.weight b σ := by
  by_cases hxy : x = y
  · subst hxy
    have hp := (FTOD.weight_pos b σ).le
    rw [Equiv.swap_self, show σ * Equiv.refl α = σ by ext z; simp]
    constructor <;> linarith
  by_cases hsame : ∃ k : ℕ, (σ ^ k) x = y
  · obtain ⟨h1, h2⟩ := weight_swap_same_cycle b σ hxy hsame
    exact ⟨by linarith [FTOD.weight_pos b σ], h2⟩
  · -- Distinct cycles: in σ' = σ * swap x y, x and y lie in the SAME cycle!
    set σ' := σ * Equiv.swap x y
    have hback : σ' * Equiv.swap x y = σ := by simp [σ', mul_assoc]
    have hsame' : ∃ k : ℕ, (σ' ^ k) x = y := by
      set L := Function.minimalPeriod σ y
      have hL : 0 < L := period_pos_fin σ y
      have hpow (j : ℕ) (hj : j < L) : (σ' ^ j) (σ y) = (σ ^ j) (σ y) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
          have hny : (σ ^ j) (σ y) ≠ y := by
            intro he
            have : (σ ^ (j + 1)) y = y := by simpa [pow_succ] using he
            have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < j + 1) this
            omega
          have hnx : (σ ^ j) (σ y) ≠ x := by
            intro he
            have h1 : (σ ^ (j + 1)) y = x := by simpa [pow_succ] using he
            have h2 : (σ ^ (L - (j + 1))) x = y := by
              have : (σ ^ (j + 1)) ((σ ^ (L - (j + 1))) x) = (σ ^ (j + 1)) y := by
                have hL' : (σ ^ L) y = y := Function.isPeriodicPt_minimalPeriod σ y
                rw [← h1]
                exact congrArg (σ ^ (j + 1)) (by
                  rw [← Equiv.Perm.mul_apply, ← pow_add, show L - (j + 1) + (j + 1) = L by omega, hL'])
              exact (σ ^ (j + 1)).injective this
            exact hsame ⟨L - (j + 1), h2⟩
          change σ (Equiv.swap x y ((σ ^ j) (σ y))) = (σ ^ (j + 1)) (σ y)
          rw [Equiv.swap_apply_of_ne_of_ne hnx hny, ← Equiv.Perm.mul_apply, ← pow_succ']
      refine ⟨L, ?_⟩
      rw [show L = (L - 1) + 1 by omega, pow_succ, Equiv.Perm.mul_apply]
      have hx' : σ' x = σ y := by change σ (Equiv.swap x y x) = σ y; rw [Equiv.swap_apply_left]
      rw [hx', hpow (L - 1) (by omega), ← Equiv.Perm.mul_apply, ← pow_succ,
        show L - 1 + 1 = L by omega]
      exact Function.isPeriodicPt_minimalPeriod σ y
    obtain ⟨h1, h2⟩ := weight_swap_same_cycle b σ' hxy hsame'
    rw [hback] at h1 h2
    exact ⟨by linarith, by linarith⟩

lemma wt'_pos {l : ℕ} (b : ℝ) (w : W' l) : 0 < wt' b w := by
  rw [wt'_eq_weight]; exact FTOD.weight_pos b _

lemma wt'_ge_wt'_zero {l : ℕ} (b : ℝ) (w : W' l) : wt' 0 w ≤ wt' b w := by
  rw [wt'_eq_weight, wt'_eq_weight, FTOD.weight, FTOD.weight]
  gcongr with x
  simp only [zero_mul, zero_div, Real.cosh_zero]
  exact Real.one_le_cosh _

lemma wt'_le_bound {l : ℕ} (b : ℝ) (w : W' l) :
    wt' b w ≤ (2 * Real.exp (|b| / 2)) ^ V' l := by
  rw [wt'_eq_weight, FTOD.weight]
  calc ∏ x : X' l, (2 * Real.cosh (b * (Function.minimalPeriod (perm' w) x : ℝ) / 2)) ^
          ((1 : ℝ) / Function.minimalPeriod (perm' w) x)
      ≤ ∏ _x : X' l, (2 * Real.exp (|b| / 2)) := by
        gcongr with x
        set L := Function.minimalPeriod (perm' w) x
        have hL : 0 < L := period_pos_fin (perm' w) x
        have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have hcb := (cosh_two_bounds b (L : ℝ) (Nat.cast_nonneg _)).2
        calc (2 * Real.cosh (b * (L : ℝ) / 2)) ^ ((1 : ℝ) / (L : ℝ))
            ≤ (2 * Real.exp (|b| * (L : ℝ) / 2)) ^ ((1 : ℝ) / (L : ℝ)) :=
              Real.rpow_le_rpow (by linarith [Real.one_le_cosh (b * (L : ℝ) / 2)]) hcb (by positivity)
          _ = (2 : ℝ) ^ ((1 : ℝ) / (L : ℝ)) * Real.exp (|b| / 2) := by
              rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
              congr 2; field_simp [show (L : ℝ) ≠ 0 by linarith]
          _ ≤ 2 * Real.exp (|b| / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              calc (2 : ℝ) ^ ((1 : ℝ) / (L : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num)
                      ((div_le_one (by linarith)).mpr hLr)
                _ = 2 := Real.rpow_one 2
    _ = (2 * Real.exp (|b| / 2)) ^ V' l := by simp

lemma wt'_swap_ratio_mid {l : ℕ} (b : ℝ) (p q : Equiv.Perm (X' l)) (x y : X' l) :
    (1 / 4 : ℝ) * FTOD.weight b (p * q) ≤ FTOD.weight b (p * Equiv.swap x y * q) ∧
    FTOD.weight b (p * Equiv.swap x y * q) ≤ 4 * FTOD.weight b (p * q) := by
  have hsq : Equiv.swap x y * q = q * Equiv.swap (q⁻¹ x) (q⁻¹ y) := by
    ext z
    simp only [Equiv.Perm.mul_apply]
    have hinv_l (a : X' l) : q⁻¹ (q a) = a := by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    have hinv_r (a : X' l) : q (q⁻¹ a) = a := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    by_cases h1 : q z = x
    · have hz : z = q⁻¹ x := by rw [← h1, hinv_l]
      rw [h1, Equiv.swap_apply_left, hz, Equiv.swap_apply_left, hinv_r]
    by_cases h2 : q z = y
    · have hz : z = q⁻¹ y := by rw [← h2, hinv_l]
      rw [h2, Equiv.swap_apply_right, hz, Equiv.swap_apply_right, hinv_r]
    have hz1 : z ≠ q⁻¹ x := fun h => h1 (by rw [h, hinv_r])
    have hz2 : z ≠ q⁻¹ y := fun h => h2 (by rw [h, hinv_r])
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hz1 hz2]
  rw [show p * Equiv.swap x y * q = (p * q) * Equiv.swap (q⁻¹ x) (q⁻¹ y) by
    rw [mul_assoc p, hsq, ← mul_assoc]]
  exact weight_swap_ratio b (p * q) (q⁻¹ x) (q⁻¹ y)

-- ============================================================================
-- Section 2: Measurability, summability, chronological permutation identity
-- ============================================================================

lemma measurable_view_clock (S : Finset EI') {l n : ℕ} (x : X' l) (e : Fin n → E' l) :
    @Measurable (Fin n → ℝ) (cyl S) inferInstance (measCyl S)
      (fun t => view' S x (clock' e t)) := by
  let _ : MeasurableSpace (cyl S) := measCyl S
  rw [show measCyl S = MeasurableSpace.comap _ _ from rfl, measurable_iff_comap_le,
    MeasurableSpace.comap_comp]
  rw [← measurable_iff_comap_le, measurable_pi_iff]
  intro z
  have heq : (fun t : Fin n → ℝ =>
      (((view' S x (clock' e t)) z.1).filter (fun s => s ≤ (z.2 : ℝ))).card) =
    fun t : Fin n → ℝ =>
      (((Finset.univ : Finset (Fin n)).filter fun i =>
        e i = ((fun j => x j + (z.1.1.1 j : ZMod (l + 3))), z.1.1.2)).image t).filter
        (fun s => s ≤ (z.2 : ℝ)) |>.card := rfl
  -- Note: outside the null set of collisions t i = t j, card = ∑_i 1_{e i = a ∧ t i ≤ q};
  -- even WITH collisions, for each finite subset T of {i | e i = a ∧ t i ≤ q}, card is measurable!
  have hmeas_card (I : Finset (Fin n)) :
      Measurable (fun t : Fin n → ℝ => ((I.image t).filter fun s => s ≤ (z.2 : ℝ)).card) := by
    induction I using Finset.induction_on with
    | empty => simp [measurable_const]
    | @insert i I hi ih =>
      have hstep (t : Fin n → ℝ) :
          (((insert i I).image t).filter fun s => s ≤ (z.2 : ℝ)).card =
          ((I.image t).filter fun s => s ≤ (z.2 : ℝ)).card +
            if t i ≤ (z.2 : ℝ) ∧ ∀ j ∈ I, t i ≠ t j then 1 else 0 := by
        rw [Finset.image_insert, Finset.filter_insert]
        by_cases h1 : t i ≤ (z.2 : ℝ)
        · rw [ite_eq_left h1]
          by_cases h2 : ∀ j ∈ I, t i ≠ t j
          · rw [ite_eq_left ⟨h1, h2⟩, Finset.card_insert_of_notMem]
            intro hm
            obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
            exact h2 j hj he.symm
          · push Not at h2
            obtain ⟨j, hj, he⟩ := h2
            rw [ite_eq_right (by intro h; exact h.2 j hj he), add_zero, Finset.insert_eq_of_mem]
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, hj, he.symm⟩, h1⟩
        · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1), add_zero]
      simp_rw [hstep]
      have hsm : MeasurableSet {t : Fin n → ℝ | t i ≤ (z.2 : ℝ) ∧ ∀ j ∈ I, t i ≠ t j} := by
        have heq : {t : Fin n → ℝ | t i ≤ (z.2 : ℝ) ∧ ∀ j ∈ I, t i ≠ t j} =
            {t : Fin n → ℝ | t i ≤ (z.2 : ℝ)} ∩ ⋂ j ∈ I, {t : Fin n → ℝ | t i = t j}ᶜ := by
          ext t; simp
        rw [heq]
        exact (measurableSet_le (measurable_pi_apply i : Measurable fun t : Fin n → ℝ => t i)
          measurable_const).inter (Finset.measurableSet_biInter I fun j _ =>
            (measurableSet_eq_fun (measurable_pi_apply i : Measurable fun t : Fin n → ℝ => t i)
              (measurable_pi_apply j : Measurable fun t : Fin n → ℝ => t j)).compl)
      exact ih.add (Measurable.ite hsm measurable_const measurable_const)
  exact hmeas_card _

lemma raw'_term_summable (l : ℕ) (a b : ℝ) (ha : 0 ≤ a) {F : W' l → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hF : ∀ w, |F w| ≤ M) :
    Summable fun n : ℕ => (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' b (clock' e t) * F (clock' e t) := by
  let B : ℝ := (2 * Real.exp (|b| / 2)) ^ V' l * M
  refine Summable.of_norm_bounded (g := fun n : ℕ => B * (a / 2 * (3 * (V' l : ℝ))) ^ n / (n.factorial : ℝ)) ?_ ?_
  · have := Real.summable_pow_div_factorial (a / 2 * (3 * (V' l : ℝ)))
    simpa [mul_div_assoc] using this.mul_left B
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a / 2) ^ n / (n.factorial : ℝ))]
    have hsum : |∑ e : Fin n → E' l,
        ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' b (clock' e t) * F (clock' e t)| ≤
        ((3 * (V' l : ℝ)) ^ n) * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hcard : (Fintype.card (Fin n → E' l) : ℝ) = (3 * (V' l : ℝ)) ^ n := by
        simp [E', V', mul_comm]
      calc ∑ e : Fin n → E' l,
              |∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' b (clock' e t) * F (clock' e t)|
          ≤ ∑ _e : Fin n → E' l, B := Finset.sum_le_sum fun e _ => by
            refine (MeasureTheory.norm_integral_le_integral_norm (f := fun t : Fin n → ℝ =>
              wt' b (clock' e t) * F (clock' e t))).trans ?_
            have hle : ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1),
                ‖wt' b (clock' e t) * F (clock' e t)‖ ≤
                ∫ _t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), B := by
              by_cases hi : IntegrableOn (fun t : Fin n → ℝ =>
                  ‖wt' b (clock' e t) * F (clock' e t)‖) (Set.Icc 0 fun _ => 1)
              · refine MeasureTheory.setIntegral_mono_on hi ?_ measurableSet_Icc fun t _ => ?_
                · exact integrableOn_const (by
                    rw [Real.volume_Icc_pi]
                    exact (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top).ne)
                · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt'_pos b _)]
                  exact mul_le_mul (wt'_le_bound b _) (hF _) (abs_nonneg _)
                    (by positivity)
              · rw [MeasureTheory.integral_undef hi]
                exact MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity
            refine hle.trans_eq ?_
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
              Real.volume_Icc_pi]
            simp
        _ = (3 * (V' l : ℝ)) ^ n * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    calc (a / 2) ^ n / (n.factorial : ℝ) *
          |∑ e : Fin n → E' l,
            ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' b (clock' e t) * F (clock' e t)|
        ≤ (a / 2) ^ n / (n.factorial : ℝ) * ((3 * (V' l : ℝ)) ^ n * B) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B * (a / 2 * (3 * (V' l : ℝ))) ^ n / (n.factorial : ℝ) := by
          rw [mul_pow, mul_pow, div_pow]; ring

lemma raw'_pos (l : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) : 0 < raw' l a b (fun _ => 1) := by
  have hsum := raw'_term_summable l a b ha.le zero_le_one (F := fun _ => 1) (fun _ => by norm_num)
  have h0 : 0 < (a / 2) ^ 0 / ((0 : ℕ).factorial : ℝ) * ∑ e : Fin 0 → E' l,
      ∫ t in Set.Icc (0 : Fin 0 → ℝ) (fun _ => 1), wt' b (clock' e t) * 1 := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one]
    have hc : ∑ e : Fin 0 → E' l,
        ∫ t in Set.Icc (0 : Fin 0 → ℝ) (fun _ => 1), wt' b (clock' e t) =
        ∫ t in Set.Icc (0 : Fin 0 → ℝ) (fun _ => 1), wt' (l := l) b (clock' (l := l) Fin.elim0 t) := by
      rw [Fintype.sum_unique]
      exact congrArg (fun f : Fin 0 → E' l =>
        ∫ t in Set.Icc (0 : Fin 0 → ℝ) (fun _ => 1), wt' (l := l) b (clock' (l := l) f t))
        (Subsingleton.elim _ _)
    rw [hc]
    have hconst : (fun t : Fin 0 → ℝ => wt' (l := l) b (clock' (l := l) Fin.elim0 t)) =
        fun _ => wt' (l := l) b (fun _ => ∅) := by
      funext t; congr 1
    rw [hconst, MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      Real.volume_Icc_pi]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.toReal_one, one_mul]
    exact wt'_pos b _
  have hnn (n : ℕ) : 0 ≤ (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => 1), wt' b (clock' e t) * 1 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => ?_)
    exact MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t _ => by
      simpa using (wt'_pos b _).le
  exact lt_of_lt_of_le h0 (hsum.le_tsum 0 fun n _ => hnn n)

end FCCC.CB
end
