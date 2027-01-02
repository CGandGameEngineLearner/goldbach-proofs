import Mathlib
import Conjectures.EdgePublic.FerroCoolingRankedLaw
import Conjectures.EdgePublic.TothStationaryMixingOrder.KernelL1

/-
Core definitions and foundational algebraic identities for
Conjectures.EdgePublic.FerroCoolingBridgeWindow.
All definitions match the target statement verbatim and connect cleanly to
FerroCoolingRankedLaw (including FerroPermutationComparison and
FerroThermalTraceUniformBound) and TothStationaryMixingOrder.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology MeasureTheory
open scoped Classical Matrix

abbrev X (l : ℕ) := Fin 3 → ZMod (l + 3)
abbrev E (l : ℕ) := X l × Fin 3

def V (l : ℕ) : ℕ := (l + 3) ^ 3

def R (l : ℕ) : ℝ := (l : ℝ) + 3

def tip {l : ℕ} (e : E l) : X l :=
  fun i : Fin 3 => e.1 i + if i = e.2 then 1 else 0

def step {l : ℕ} (e : E l) : Equiv.Perm (X l) :=
  Equiv.swap e.1 (tip e)

def net {l n : ℕ} (e : Fin n → E l) : Equiv.Perm (X l) :=
  (List.finRange n).foldl
    (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1

def len {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) : ℕ :=
  ((List.range (V l + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x))).headD 0

def wt {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) : ℝ :=
  ∏ x : X l, (2 * Real.cosh (h * (len σ x : ℝ) / 2)) ^ ((1 : ℝ) / len σ x)

def wt0 {l : ℕ} (σ : Equiv.Perm (X l)) : ℝ :=
  ∏ x : X l, (2 : ℝ) ^ ((1 : ℝ) / len σ x)

def tot (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) : ℝ :=
  ∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) * (∑ e : Fin n → E l, f (net e))

def bg (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) : ℝ :=
  Real.exp (-3 * (V l : ℝ) * t / 2) * tot l t f

def av (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) : ℝ :=
  tot l β (fun σ => wt h σ * f σ) / tot l β (wt h)

def av0 (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) : ℝ :=
  bg l β (fun σ => wt0 σ * f σ) / bg l β wt0

def Ar (β : ℕ → ℝ) : Prop :=
  Tendsto
    (fun l => (min 1 (β l / R l ^ 2)) ^ (-(11 : ℝ) / 2) * (Real.log (V l)) ^ 8 / V l)
    atTop (nhds 0)

def uScale (β : ℕ → ℝ) (l : ℕ) : ℝ :=
  min 1 (β l / R l ^ 2)

abbrev Y := ℕ → ℝ

def ranks (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) : ℝ :=
  let above := fun k : ℕ => ∑ x : X l, if k ≤ len σ x then (1 : ℝ) / len σ x else 0
  ((((Finset.range (V l + 1)).filter (fun k => (i : ℝ) < above k)).sup id : ℕ) : ℝ) / V l

def sort (x : Y) (n : ℕ) : ℝ :=
  sSup {t : ℝ | 0 < t ∧ ∃ e : Fin (n + 1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}

def aRate (α : ℝ) : ℝ :=
  2 * ((2 : ℝ) ^ (-α) + (2 : ℝ) ^ (α - 1)) * (1 : ℝ)

def kernel (f : Y → ℝ) (x : Y) : ℝ :=
  f x + ∑' i : ℕ, ∑' j : ℕ, x i * x j * (if i = j then
    (∫ t in (0 : ℝ)..1,
      f (sort (fun k => if k = 0 then t * x i else if k - 1 = i then (1 - t) * x i else x (k - 1)))) - f x
    else (f (sort (fun k => if k = i then x i + x j else if k = j then 0 else x k)) - f x) / 2)

def path (n : ℕ) (t : Fin n → ℝ) (z : List Y) : ℝ → Y :=
  fun u : ℝ => (z[((Finset.univ.filter (fun i => t i ≤ u)).card)]?).getD 0

def box (T : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc (0 : Fin n → ℝ) (fun _ => T)

def ideal (α T : ℝ) (F : (ℝ → Y) → ℝ) (x : Y) : ℝ :=
  Real.exp (-aRate α * T) * ∑' n : ℕ, (aRate α ^ n / (n.factorial : ℝ)) *
    ∫ t in box T n,
      let go := fun (h : List Y → Y → ℝ) (p : List Y) (z : Y) => kernel (h (p ++ [z])) z
      (go^[n] (fun p z => F (path n t (p ++ [z])))) [] x

def Dval (B : ℕ → ℝ) (l : ℕ) : ℝ := 3 * B l * V l / 2

abbrev Z (l : ℕ) := List (E l × ℝ)

def sorted {l : ℕ} (w : Z l) : Z l :=
  List.insertionSort (fun a b => decide (a.2 ≤ b.2)) w

def perm (l : ℕ) (w : Z l) : Equiv.Perm (X l) :=
  ((sorted w).map (fun a => Equiv.swap a.1.1 (tip a.1))).reverse.prod

def rank (l : ℕ) (w : Z l) (i : ℕ) : ℝ :=
  ranks l (perm l w) i / (1 : ℝ)

def cnt (l : ℕ) (w : Z l) : ℝ :=
  ∑ x : X l, (1 : ℝ) / len (perm l w) x

def start (B : ℕ → ℝ) (l : ℕ) (f : Z l → ℝ) : ℝ :=
  (∑' n : ℕ, (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E l,
    ∫ t in Set.Icc (0 : Fin n → ℝ) (fun _ => B l),
      let w := List.ofFn (fun i => (e i, t i))
      wt 0 (perm l w) * f w) / tot l (B l) (wt 0)

def jump (B : ℕ → ℝ) (α : ℝ) (l : ℕ) (v : Z l) (next : Z l → ℝ) : ℝ :=
  ((∑ e : E l, ∫ b in (0 : ℝ)..B l, let z := (e, b) :: v
      (if cnt l v < cnt l z then (2 : ℝ) ^ α else (2 : ℝ) ^ (-α)) * next z) / 2 +
   (∑ i : Fin v.length, let z := v.eraseIdx i.val
      (if cnt l v < cnt l z then (2 : ℝ) ^ (1 - α) else (2 : ℝ) ^ (α - 1)) * next z)) / Dval B l

def rate (B : ℕ → ℝ) (α : ℝ) (l : ℕ) (v : Z l) : ℝ :=
  jump B α l v (fun _ => 1)

def act (B : ℕ → ℝ) (α T : ℝ) (F : (ℝ → Y) → ℝ) (l : ℕ) (w : Z l) : ℝ :=
  let base := fun (u : ℝ) (v : Z l) (q : ℝ → Y) => Real.exp (-(T - u) * rate B α l v) * F q
  let go := fun (h : ℝ → Z l → (ℝ → Y) → ℝ) (u : ℝ) (v : Z l) (q : ℝ → Y) =>
    ∫ t in u..T, Real.exp (-(t - u) * rate B α l v) *
      jump B α l v (fun z => h t z (fun s => if s < t then q s else rank l z))
  ∑' n : ℕ, (go^[n] base) 0 w (fun _ => rank l w)

/-! ### Cycle counts, heat kernel, and finite-root probability laws -/

def cycCount {l : ℕ} (σ : Equiv.Perm (X l)) : ℕ :=
  (Finset.univ.image (fun x : X l => Finset.univ.filter (fun y : X l => σ.SameCycle x y))).card

def shortCycleCount (l k : ℕ) (σ : Equiv.Perm (X l)) : ℕ :=
  if k = 0 then 0 else (Finset.univ.filter (fun x : X l => len σ x = k)).card / k

def shortCycleMass (l K : ℕ) (σ : Equiv.Perm (X l)) : ℝ :=
  (1 / (V l : ℝ)) * ∑ x : X l, if len σ x ≤ K then (1 : ℝ) else 0

def p0 (l : ℕ) (t : ℝ) (σ : Equiv.Perm (X l)) : ℝ :=
  bg l t (fun τ => if τ = σ then 1 else 0)

def L_heat (l : ℕ) (v : ℝ) (σ : Equiv.Perm (X l)) : ℝ :=
  (Fintype.card (Equiv.Perm (X l)) : ℝ) * p0 l v σ

def Q2_prob (l : ℕ) (σ : Equiv.Perm (X l)) : ℝ :=
  wt0 σ / ((Fintype.card (Equiv.Perm (X l)) : ℝ) * ((V l : ℝ) + 1))

def Ferro_prob (l : ℕ) (β : ℝ) (σ : Equiv.Perm (X l)) : ℝ :=
  p0 l β σ * wt0 σ / bg l β wt0

def Ferro_conj (l : ℕ) (β : ℝ) (σ : Equiv.Perm (X l)) : ℝ :=
  (1 / (Fintype.card (Equiv.Perm (X l)) : ℝ)) *
    ∑ γ : Equiv.Perm (X l), Ferro_prob l β (γ⁻¹ * σ * γ)

def stab {l b : ℕ} (r : Fin b → X l) : Subgroup (Equiv.Perm (X l)) where
  carrier := {γ | ∀ i : Fin b, γ (r i) = r i}
  mul_mem' := fun h1 h2 i => by simp [h1 i, h2 i]
  one_mem' := fun _ => rfl
  inv_mem' := fun {γ} h i => by
    have hi : γ⁻¹ (γ (r i)) = γ⁻¹ (r i) := congrArg (⇑γ⁻¹) (h i)
    simpa using hi.symm

def conjAvg {l b : ℕ} (r : Fin b → X l) (f : Equiv.Perm (X l) → ℝ)
    (π : Equiv.Perm (X l)) : ℝ :=
  (1 / (Fintype.card (stab r) : ℝ)) * ∑ γ : stab r, f (γ.1 * π * γ.1⁻¹)

def goodRoots {l b : ℕ} (K : ℕ) (π : Equiv.Perm (X l)) (r : Fin b → X l) : Prop :=
  Function.Injective r ∧ ∀ (i j : Fin b) (d : ℕ), 1 ≤ d → d ≤ 2 * K → (π ^ d) (r i) ≠ r j

/-- Space of functions on Perm (X l) spanned by functions depending on at most k images. -/
def VPerm (l k : ℕ) : Submodule ℝ (Equiv.Perm (X l) → ℝ) :=
  Submodule.span ℝ {f : Equiv.Perm (X l) → ℝ |
    ∃ S : Finset (X l), S.card ≤ k ∧
      ∀ π₁ π₂ : Equiv.Perm (X l), (∀ y ∈ S, π₁ y = π₂ y) → f π₁ = f π₂}

def unforcedLaw1 (l : ℕ) (B : ℝ) (π : Equiv.Perm (X l)) (r : Fin 2 → X l) : ℝ :=
  (wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) * (Fintype.card (E l) : ℝ))) *
    ∑ e : E l, ∑ γ : Equiv.Perm (X l),
      if γ e.1 = r 0 ∧ γ (tip e) = r 1 then p0 l B (γ⁻¹ * π * γ) else 0

def unforcedLaw2_gap (l : ℕ) (B Δ : ℝ) (π : Equiv.Perm (X l)) (r : Fin 4 → X l) : ℝ :=
  (wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) * ((Fintype.card (E l) : ℝ) ^ 2))) *
    ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
      if γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3
      then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹)
      else 0

def unforcedLaw2 (l : ℕ) (B : ℝ) (π : Equiv.Perm (X l)) (r : Fin 4 → X l) : ℝ :=
  (2 / B ^ 2) * ∫ Δ in (0 : ℝ)..B, (B - Δ) * unforcedLaw2_gap l B Δ π r

def goodMarg1 (K l : ℕ) (B : ℝ) (π : Equiv.Perm (X l)) : ℝ :=
  ∑ r : Fin 2 → X l, if goodRoots K π r then unforcedLaw1 l B π r else 0

def goodMarg2_gap (K l : ℕ) (B Δ : ℝ) (π : Equiv.Perm (X l)) : ℝ :=
  ∑ r : Fin 4 → X l, if goodRoots K π r then unforcedLaw2_gap l B Δ π r else 0

def prodRef1 (l : ℕ) (B : ℝ) (π : Equiv.Perm (X l)) (_r : Fin 2 → X l) : ℝ :=
  Ferro_conj l B π / (V l : ℝ) ^ 2

def prodRef2 (l : ℕ) (B : ℝ) (π : Equiv.Perm (X l)) (_r : Fin 4 → X l) : ℝ :=
  Ferro_conj l B π / (V l : ℝ) ^ 4

def forcedLaw1 (l : ℕ) (B : ℝ) (π : Equiv.Perm (X l)) (r : Fin 2 → X l) : ℝ :=
  let π0 := π * Equiv.swap (r 0) (r 1)
  (2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount π0 : ℤ)) * unforcedLaw1 l B π0 r

def forcedLaw2 (l : ℕ) (B : ℝ) (π : Equiv.Perm (X l)) (r : Fin 4 → X l) : ℝ :=
  let π0 := π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3)
  (2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount π0 : ℤ)) * unforcedLaw2 l B π0 r

/-! ### Foundational identities (complete) -/

lemma card_X (l : ℕ) : Fintype.card (X l) = V l := by
  simp [X, V, ZMod.card]

lemma card_E (l : ℕ) : Fintype.card (E l) = 3 * V l := by
  change Fintype.card (X l × Fin 3) = 3 * V l
  rw [Fintype.card_prod, card_X, Fintype.card_fin, mul_comm]

lemma V_pos (l : ℕ) : 0 < V l := by
  unfold V; positivity

lemma R_pos (l : ℕ) : 0 < R l := by
  unfold R; positivity

lemma card_E_pos (l : ℕ) : (0 : ℝ) < (Fintype.card (E l) : ℝ) := by
  rw [card_E]
  have hv : (0 : ℝ) < (V l : ℝ) := by exact_mod_cast V_pos l
  push_cast
  positivity

lemma tip_ne_fst {l : ℕ} (e : E l) : tip e ≠ e.1 := by
  intro h
  have hi := congrFun h e.2
  simp only [tip, ite_true] at hi
  have h1 : (1 : ZMod (l + 3)) = 0 := by
    have := sub_eq_zero.mpr hi
    simpa using this
  have h2 : (1 : ZMod (l + 3)) ≠ 0 := by
    have : Fact (1 < l + 3) := ⟨by omega⟩
    exact one_ne_zero
  exact h2 h1

lemma len_eq_minimalPeriod {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) :
    len σ x = Function.minimalPeriod σ x := by
  change ((List.range (V l + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x))).headD 0 = _
  rw [← card_X l]
  exact FSM.period σ x

lemma sameCycle_card_eq_len {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) :
    (Finset.univ.filter (fun y : X l => σ.SameCycle x y)).card = len σ x := by
  rw [len_eq_minimalPeriod]
  have h1 : Finset.univ.filter (fun y : X l => σ.SameCycle x y) = Cooling.orbit σ x := by
    ext y
    simp [Cooling.mem_orbit]
  rw [h1]
  exact Cooling.orbit_card σ x

lemma len_pos {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) : 0 < len σ x := by
  rw [← sameCycle_card_eq_len]
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl σ x⟩⟩

lemma wt_zero_eq_wt0 {l : ℕ} (σ : Equiv.Perm (X l)) : wt 0 σ = wt0 σ := by
  unfold wt wt0
  refine Finset.prod_congr rfl fun x _ => ?_
  simp

lemma wt0_eq_tilt {l : ℕ} (σ : Equiv.Perm (X l)) : wt0 σ = Cooling.tilt 1 σ := by
  unfold wt0 Cooling.tilt
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [len_eq_minimalPeriod]
  norm_num

lemma wt0_pos {l : ℕ} (σ : Equiv.Perm (X l)) : 0 < wt0 σ := by
  unfold wt0
  exact Finset.prod_pos fun x _ => Real.rpow_pos_of_pos (by norm_num) _

lemma sum_inv_len_eq_cycCount {l : ℕ} (σ : Equiv.Perm (X l)) :
    (∑ x : X l, (1 : ℝ) / len σ x) = (cycCount σ : ℝ) := by
  let orb : X l → Finset (X l) := fun x => Finset.univ.filter (fun y : X l => σ.SameCycle x y)
  have horb_eq : ∀ x y : X l, orb x = orb y ↔ σ.SameCycle x y := by
    intro x y
    constructor
    · intro h
      have hy : y ∈ orb y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl σ y⟩
      rw [← h] at hy
      exact (Finset.mem_filter.mp hy).2
    · intro h
      ext z
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hxz => h.symm.trans hxz, fun hyz => h.trans hyz⟩
  have hfib : ∀ C ∈ Finset.univ.image orb,
      ∑ x ∈ Finset.univ.filter (fun x : X l => orb x = C), (1 : ℝ) / len σ x = 1 := by
    intro C hC
    obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hC
    have hfilt : Finset.univ.filter (fun x : X l => orb x = orb x0) = orb x0 := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, horb_eq]
      change σ.SameCycle y x0 ↔ y ∈ Finset.univ.filter (fun z : X l => σ.SameCycle x0 z)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hfilt]
    have hconst : ∀ x ∈ orb x0, (1 : ℝ) / len σ x = (1 : ℝ) / (orb x0).card := by
      intro x hx
      have hsc : σ.SameCycle x0 x := (Finset.mem_filter.mp hx).2
      have hcx : orb x = orb x0 := (horb_eq x x0).mpr hsc.symm
      rw [← sameCycle_card_eq_len σ x]
      change (1 : ℝ) / (orb x).card = _
      rw [hcx]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (orb x0).card := by
      rw [sameCycle_card_eq_len]
      exact_mod_cast len_pos σ x0
    field_simp [hpos.ne']
  rw [← Finset.sum_fiberwise_of_maps_to (g := orb) (fun x _ => Finset.mem_image_of_mem orb (Finset.mem_univ x))]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

lemma cnt_eq_cycCount {l : ℕ} (w : Z l) : cnt l w = (cycCount (perm l w) : ℝ) :=
  sum_inv_len_eq_cycCount (perm l w)

lemma wt0_eq_two_pow_cyc {l : ℕ} (σ : Equiv.Perm (X l)) :
    wt0 σ = (2 : ℝ) ^ (cycCount σ) := by
  unfold wt0
  rw [← Real.rpow_natCast, ← sum_inv_len_eq_cycCount σ]
  rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma len_conj {l : ℕ} (γ σ : Equiv.Perm (X l)) (x : X l) :
    len (γ * σ * γ⁻¹) (γ x) = len σ x := by
  rw [← sameCycle_card_eq_len, ← sameCycle_card_eq_len]
  have hsc : ∀ y : X l, (γ * σ * γ⁻¹).SameCycle (γ x) (γ y) ↔ σ.SameCycle x y := by
    intro y
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hconj : (γ * σ * γ⁻¹) ^ k = γ * σ ^ k * γ⁻¹ := conj_zpow
      rw [hconj, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hk
      change γ ((σ ^ k) (γ.symm (γ x))) = γ y at hk
      rw [Equiv.symm_apply_apply] at hk
      exact γ.injective hk
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hconj : (γ * σ * γ⁻¹) ^ k = γ * σ ^ k * γ⁻¹ := conj_zpow
      rw [hconj, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change γ ((σ ^ k) (γ.symm (γ x))) = γ y
      rw [Equiv.symm_apply_apply, hk]
  refine Finset.card_bij (fun y _ => γ⁻¹ y) ?_ ?_ ?_
  · intro y hy
    have h1 := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hsc (γ⁻¹ y)]
    simpa using h1
  · intro y₁ _ y₂ _ h
    exact γ⁻¹.injective h
  · intro y hy
    refine ⟨γ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsc y).mpr (Finset.mem_filter.mp hy).2⟩, by simp⟩

lemma cycCount_conj {l : ℕ} (γ σ : Equiv.Perm (X l)) :
    cycCount (γ * σ * γ⁻¹) = cycCount σ := by
  have h : (cycCount (γ * σ * γ⁻¹) : ℝ) = (cycCount σ : ℝ) := by
    rw [← sum_inv_len_eq_cycCount, ← sum_inv_len_eq_cycCount]
    refine Fintype.sum_equiv γ.symm _ _ fun y => ?_
    have h1 := len_conj γ σ (γ.symm y)
    simp only [Equiv.apply_symm_apply] at h1
    rw [h1]
  exact_mod_cast h

lemma wt0_conj {l : ℕ} (γ σ : Equiv.Perm (X l)) :
    wt0 (γ * σ * γ⁻¹) = wt0 σ := by
  rw [wt0_eq_two_pow_cyc, wt0_eq_two_pow_cyc, cycCount_conj]

def permAdj (l : ℕ) : Matrix (Equiv.Perm (X l)) (Equiv.Perm (X l)) ℝ :=
  fun π σ => ∑ e : E l, if π.trans (step e) = σ then (1 : ℝ) else 0

lemma permAdj_transpose (l : ℕ) : (permAdj l)ᵀ = permAdj l := by
  ext π σ
  simp only [Matrix.transpose_apply, permAdj]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hiff : σ.trans (step e) = π ↔ π.trans (step e) = σ := by
    constructor
    · rintro rfl; ext x; simp [step, Equiv.trans_apply]
    · rintro rfl; ext x; simp [step, Equiv.trans_apply]
  by_cases h : π.trans (step e) = σ
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

lemma permAdj_pow_apply (l n : ℕ) (π σ : Equiv.Perm (X l)) :
    (permAdj l ^ n) π σ = ∑ e : Fin n → E l, if π.trans (net e) = σ then (1 : ℝ) else 0 := by
  induction n generalizing π with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, net, List.finRange_zero, List.foldl_nil,
      Fintype.sum_unique]
    have h1 : π.trans (1 : Equiv.Perm (X l)) = π := Equiv.ext fun _ => rfl
    rw [h1]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have hsplit : (∑ e : Fin (n + 1) → E l, if π.trans (net e) = σ then (1 : ℝ) else 0) =
        ∑ p : E l × (Fin n → E l),
          if (π.trans (step p.1)).trans (net p.2) = σ then (1 : ℝ) else 0 := by
      let eqv : (E l × (Fin n → E l)) ≃ (Fin (n + 1) → E l) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => E l)
      rw [← Fintype.sum_equiv eqv.symm _ _ (fun e => ?_)]
      have hnet : net e = (step (e 0)).trans (net (Fin.tail e)) := by
        unfold net
        rw [List.finRange_succ, List.foldl_cons]
        have hfold : ∀ (a : Equiv.Perm (X l)) (L : List (Fin n)),
            L.foldl (fun b i => b.trans (step (e i.succ))) a =
              a.trans (L.foldl (fun b i => b.trans (step (e i.succ))) 1) := by
          intro a L
          induction L generalizing a with
          | nil =>
            simp only [List.foldl_nil]
            exact (Equiv.ext fun _ => rfl).symm
          | cons hd tl ihL =>
            simp only [List.foldl_cons]
            have h1 : (1 : Equiv.Perm (X l)).trans (step (e hd.succ)) = step (e hd.succ) :=
              Equiv.ext fun _ => rfl
            rw [ihL (a.trans (step (e hd.succ))), h1, ihL (step (e hd.succ))]
            ext x; simp [Equiv.trans_apply]
        rw [List.foldl_map]
        have h1 := hfold ((1 : Equiv.Perm (X l)).trans (step (e 0))) (List.finRange n)
        have h2 : (1 : Equiv.Perm (X l)).trans (step (e 0)) = step (e 0) := Equiv.ext fun _ => rfl
        rw [h2] at h1
        exact h1
      have hpair : eqv.symm e = (e 0, Fin.tail e) := rfl
      rw [hpair, hnet]
      have hassoc : π.trans ((step (e 0)).trans (net (Fin.tail e))) =
          (π.trans (step (e 0))).trans (net (Fin.tail e)) := Equiv.ext fun _ => rfl
      rw [hassoc]
    rw [hsplit, Fintype.sum_prod_type]
    unfold permAdj
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e0 _ => ?_
    rw [Finset.sum_ite_eq]
    simp

lemma p0_eq_hk (l : ℕ) (t : ℝ) (σ : Equiv.Perm (X l)) :
    p0 l t σ =
      Real.exp (-3 * (V l : ℝ) * t / 2) * FDD.hk (permAdj l) (-(t / 2)) 1 σ := by
  unfold p0 bg tot
  congr 1
  rw [← (FDD.hk_hasSum (permAdj l) (-(t / 2)) 1 σ).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [neg_neg, smul_pow, Matrix.smul_apply, smul_eq_mul, permAdj_pow_apply]
  have h1 : ∀ e : Fin n → E l, ((1 : Equiv.Perm (X l)).trans (net e) = σ) ↔ (net e = σ) := by
    intro e
    have htr : (1 : Equiv.Perm (X l)).trans (net e) = net e := Equiv.ext fun _ => rfl
    rw [htr]
  simp_rw [h1]
  ring

lemma hk_permAdj_right_inv (l : ℕ) (t : ℝ) (ρ π σ : Equiv.Perm (X l)) :
    FDD.hk (permAdj l) t (ρ.trans π) (ρ.trans σ) = FDD.hk (permAdj l) t π σ := by
  have hpow : ∀ n : ℕ, (permAdj l ^ n) (ρ.trans π) (ρ.trans σ) = (permAdj l ^ n) π σ := by
    intro n
    rw [permAdj_pow_apply, permAdj_pow_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hiff : (ρ.trans π).trans (net e) = ρ.trans σ ↔ π.trans (net e) = σ := by
      constructor
      · intro h
        refine Equiv.ext fun x => ?_
        have hx := congrArg (fun g : Equiv.Perm (X l) => g (ρ.symm x)) h
        simpa [Equiv.trans_apply] using hx
      · intro h
        refine Equiv.ext fun x => ?_
        have hx := congrArg (fun g : Equiv.Perm (X l) => g (ρ x)) h
        simpa [Equiv.trans_apply] using hx
    by_cases h : π.trans (net e) = σ
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  rw [← (FDD.hk_hasSum (permAdj l) t (ρ.trans π) (ρ.trans σ)).tsum_eq,
      ← (FDD.hk_hasSum (permAdj l) t π σ).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, hpow n]

lemma p0_nonneg (l : ℕ) {t : ℝ} (ht : 0 ≤ t) (σ : Equiv.Perm (X l)) : 0 ≤ p0 l t σ := by
  unfold p0 bg tot
  refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n => ?_)
  refine mul_nonneg (div_nonneg (pow_nonneg (by linarith) n) (Nat.cast_nonneg _)) ?_
  refine Finset.sum_nonneg fun e _ => ?_
  dsimp only
  split_ifs <;> norm_num

lemma bg_eq_sum_p0 (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) :
    bg l t f = ∑ σ : Equiv.Perm (X l), p0 l t σ * f σ := by
  have hsum : ∀ σ : Equiv.Perm (X l),
      Summable (fun n : ℕ => (t / 2) ^ n / (n.factorial : ℝ) *
        (∑ e : Fin n → E l, if net e = σ then (1 : ℝ) else 0) * f σ) := by
    intro σ
    have hbd : Summable (fun n : ℕ => (|t| / 2 * (3 * (V l : ℝ))) ^ n / (n.factorial : ℝ) * |f σ|) :=
      (Real.summable_pow_div_factorial (|t| / 2 * (3 * (V l : ℝ)))).mul_right |f σ|
    refine Summable.of_norm_bounded hbd fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [mul_pow, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg (pow_nonneg (div_nonneg (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 2)) n)
        (Nat.cast_nonneg _))
    calc |∑ e : Fin n → E l, if net e = σ then (1 : ℝ) else 0|
        ≤ ∑ _e : Fin n → E l, (1 : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
          split_ifs <;> norm_num
      _ = (3 * (V l : ℝ)) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_E l, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  unfold p0 bg tot
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  have h1 : ∀ σ : Equiv.Perm (X l),
      (∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
        (∑ e : Fin n → E l, if net e = σ then (1 : ℝ) else 0)) * f σ =
      ∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
        (∑ e : Fin n → E l, if net e = σ then (1 : ℝ) else 0) * f σ :=
    fun σ => (tsum_mul_right).symm
  simp_rw [h1]
  rw [← Summable.tsum_finsetSum (fun σ _ => hsum σ)]
  refine tsum_congr fun n => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_ite_eq]
  simp

lemma p0_sum_eq_one (l : ℕ) (t : ℝ) : ∑ σ : Equiv.Perm (X l), p0 l t σ = 1 := by
  have h1 : bg l t (fun _ => 1) = ∑ σ : Equiv.Perm (X l), p0 l t σ := by
    simpa only [mul_one] using bg_eq_sum_p0 l t (fun _ => 1)
  rw [← h1]
  unfold bg tot
  have hcard : ∀ n : ℕ, (∑ _e : Fin n → E l, (1 : ℝ)) = (3 * (V l : ℝ)) ^ n := by
    intro n
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_E l, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  simp_rw [hcard]
  have hts : (∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) * (3 * (V l : ℝ)) ^ n) =
      Real.exp (3 * (V l : ℝ) * t / 2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun n => ?_
    rw [div_mul_eq_mul_div, ← mul_pow]
    congr 2
    ring
  rw [hts, ← Real.exp_add]
  have hz : -3 * (V l : ℝ) * t / 2 + 3 * (V l : ℝ) * t / 2 = 0 := by ring
  rw [hz, Real.exp_zero]

lemma p0_inv (l : ℕ) (t : ℝ) (σ : Equiv.Perm (X l)) : p0 l t σ⁻¹ = p0 l t σ := by
  rw [p0_eq_hk, p0_eq_hk]
  congr 1
  have htr : (FDD.hk (permAdj l) (-(t / 2)))ᵀ = FDD.hk (permAdj l) (-(t / 2)) := by
    unfold FDD.hk
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, permAdj_transpose]
  have h1 : FDD.hk (permAdj l) (-(t / 2)) 1 σ⁻¹ = FDD.hk (permAdj l) (-(t / 2)) σ⁻¹ 1 := by
    have := congrFun (congrFun htr 1) σ⁻¹
    simpa [Matrix.transpose_apply] using this.symm
  rw [h1]
  have hr := hk_permAdj_right_inv l (-(t / 2)) σ σ⁻¹ 1
  have h2 : σ.trans σ⁻¹ = (1 : Equiv.Perm (X l)) := Equiv.ext fun x => by simp [Equiv.trans_apply]
  have h3 : σ.trans (1 : Equiv.Perm (X l)) = σ := Equiv.ext fun _ => rfl
  rw [h2, h3] at hr
  exact hr.symm

lemma p0_add_left (l : ℕ) (s t : ℝ) (σ : Equiv.Perm (X l)) :
    p0 l (s + t) σ = ∑ A : Equiv.Perm (X l), p0 l s A * p0 l t (σ * A⁻¹) := by
  rw [p0_eq_hk]
  have hmul : FDD.hk (permAdj l) (-((s + t) / 2)) =
      FDD.hk (permAdj l) (-(s / 2)) * FDD.hk (permAdj l) (-(t / 2)) := by
    unfold FDD.hk
    have hadd : -(-((s + t) / 2)) • permAdj l =
        (-( -(s / 2))) • permAdj l + (-(-(t / 2))) • permAdj l := by
      simp only [neg_neg, add_div, add_smul]
    have hcomm : Commute (-(-(s / 2)) • permAdj l) (-(-(t / 2)) • permAdj l) :=
      (Commute.refl (permAdj l)).smul_left _ |>.smul_right _
    rw [hadd, Matrix.exp_add_of_commute _ _ hcomm]
  rw [hmul, Matrix.mul_apply,
    show -3 * (V l : ℝ) * (s + t) / 2 = -3 * (V l : ℝ) * s / 2 + -3 * (V l : ℝ) * t / 2 by ring,
    Real.exp_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [p0_eq_hk, p0_eq_hk]
  have hr := hk_permAdj_right_inv l (-(t / 2)) A⁻¹ A σ
  have h1 : A⁻¹.trans A = (1 : Equiv.Perm (X l)) := Equiv.ext fun x => by simp [Equiv.trans_apply]
  have h2 : A⁻¹.trans σ = σ * A⁻¹ := Equiv.ext fun _ => rfl
  rw [h1, h2] at hr
  rw [← hr]
  ring

lemma p0_add_right (l : ℕ) (s t : ℝ) (σ : Equiv.Perm (X l)) :
    p0 l (s + t) σ = ∑ A : Equiv.Perm (X l), p0 l s A * p0 l t (A⁻¹ * σ) := by
  rw [add_comm s t, p0_add_left]
  let e : Equiv.Perm (X l) ≃ Equiv.Perm (X l) :=
    { toFun := fun B => σ * B⁻¹
      invFun := fun A => A⁻¹ * σ
      left_inv := fun B => by
        dsimp only
        rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      right_inv := fun A => by
        dsimp only
        rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] }
  refine Fintype.sum_equiv e _ _ fun B => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have h1 : (σ * B⁻¹)⁻¹ * σ = B := by
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  rw [h1, mul_comm]

lemma bg_wt0_ge_one (l : ℕ) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ bg l t wt0 := by
  rw [bg_eq_sum_p0, ← p0_sum_eq_one l t]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hge : (1 : ℝ) ≤ wt0 σ := by
    rw [wt0_eq_two_pow_cyc]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  exact le_mul_of_one_le_right (p0_nonneg l ht σ) hge

lemma bg_wt0_pos (l : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < bg l t wt0 :=
  lt_of_lt_of_le zero_lt_one (bg_wt0_ge_one l ht)

lemma sum_wt0_eq (l : ℕ) :
    (∑ σ : Equiv.Perm (X l), wt0 σ) =
      (Fintype.card (Equiv.Perm (X l)) : ℝ) * ((V l : ℝ) + 1) := by
  have h1 : ∀ σ : Equiv.Perm (X l), wt0 σ =
      ∑ w : X l → Fin 2, if w ∘ σ = w then (1 : ℝ) else 0 := by
    intro σ
    rw [wt0_eq_tilt, Cooling.tilt_eq]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hcnt : ∀ w : X l → Fin 2,
      (∑ σ : Equiv.Perm (X l), if w ∘ σ = w then (1 : ℝ) else 0) =
        ((Cooling.cnt w 0).factorial : ℝ) * ((V l - Cooling.cnt w 0).factorial : ℝ) := by
    intro w
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    let S0 := Finset.univ.filter (fun x : X l => w x = 0)
    let S1 := Finset.univ.filter (fun x : X l => w x = 1)
    have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext x
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      match w x with
      | ⟨0, _⟩ => left; rfl
      | ⟨1, _⟩ => right; rfl
    have hcard0 : S0.card = Cooling.cnt w 0 := rfl
    have hcard1 : S1.card = V l - Cooling.cnt w 0 := by
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, card_X l, hcard0] at htot
      omega
    have heqv : {σ : Equiv.Perm (X l) // w ∘ σ = w} ≃
        Equiv.Perm {x : X l // x ∈ S0} × Equiv.Perm {x : X l // x ∈ S1} :=
      { toFun := fun ⟨σ, hσ⟩ =>
          (Equiv.Perm.subtypePerm σ fun x => by
            simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
            have hx := congrFun hσ x
            simp only [Function.comp_apply] at hx
            rw [hx],
           Equiv.Perm.subtypePerm σ fun x => by
            simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
            have hx := congrFun hσ x
            simp only [Function.comp_apply] at hx
            rw [hx])
        invFun := fun ⟨σ0, σ1⟩ =>
          ⟨{ toFun := fun x => if hx : x ∈ S0 then (σ0 ⟨x, hx⟩).1 else
               (σ1 ⟨x, by
                 have := Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)
                 exact this.resolve_left hx⟩).1
             invFun := fun x => if hx : x ∈ S0 then (σ0.symm ⟨x, hx⟩).1 else
               (σ1.symm ⟨x, by
                 have := Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)
                 exact this.resolve_left hx⟩).1
             left_inv := fun x => by
               by_cases hx : x ∈ S0
               · simp [hx, (σ0 ⟨x, hx⟩).2]
               · have hx1 : x ∈ S1 := (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)).resolve_left hx
                 have hnot : (σ1 ⟨x, hx1⟩).1 ∉ S0 := Finset.disjoint_right.mp hdisj (σ1 ⟨x, hx1⟩).2
                 simp [hx, hnot]
             right_inv := fun x => by
               by_cases hx : x ∈ S0
               · simp [hx, (σ0.symm ⟨x, hx⟩).2]
               · have hx1 : x ∈ S1 := (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)).resolve_left hx
                 have hnot : (σ1.symm ⟨x, hx1⟩).1 ∉ S0 :=
                   Finset.disjoint_right.mp hdisj (σ1.symm ⟨x, hx1⟩).2
                 simp [hx, hnot] },
           by
             funext x
             dsimp only [Function.comp_apply, Equiv.coe_fn_mk]
             by_cases hx : x ∈ S0
             · simp only [hx, dite_true]
               have h1 := (Finset.mem_filter.mp hx).2
               have h2 := (Finset.mem_filter.mp (σ0 ⟨x, hx⟩).2).2
               rw [h1, h2]
             · simp only [hx, dite_false]
               have hx1 : x ∈ S1 := (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)).resolve_left hx
               have h1 := (Finset.mem_filter.mp hx1).2
               have h2 := (Finset.mem_filter.mp (σ1 ⟨x, hx1⟩).2).2
               rw [h1, h2]⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          apply Subtype.ext; ext x
          by_cases hx : x ∈ S0 <;> simp
        right_inv := fun ⟨σ0, σ1⟩ => by
          apply Prod.ext
          · ext ⟨x, hx⟩; simp [hx]
          · ext ⟨x, hx⟩; simp [Finset.disjoint_right.mp hdisj hx] }
    have hcard_filt : (Finset.univ.filter (fun σ : Equiv.Perm (X l) => w ∘ σ = w)).card =
        (Cooling.cnt w 0).factorial * (V l - Cooling.cnt w 0).factorial := by
      rw [← Fintype.card_subtype, Fintype.card_congr heqv, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe, hcard0, hcard1]
    exact_mod_cast hcard_filt
  simp_rw [hcnt]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (V l + 1))
    (g := fun w : X l → Fin 2 => Cooling.cnt w 0) (fun w _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Cooling.cnt_le w 0).trans_eq (card_X l))))]
  have hfib : ∀ k ∈ Finset.range (V l + 1),
      (∑ w ∈ Finset.univ.filter (fun w : X l → Fin 2 => Cooling.cnt w 0 = k),
        ((Cooling.cnt w 0).factorial : ℝ) * ((V l - Cooling.cnt w 0).factorial : ℝ)) =
      ((V l).factorial : ℝ) := by
    intro k hk
    have hk_le : k ≤ V l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hconst : ∀ w ∈ Finset.univ.filter (fun w : X l → Fin 2 => Cooling.cnt w 0 = k),
        ((Cooling.cnt w 0).factorial : ℝ) * ((V l - Cooling.cnt w 0).factorial : ℝ) =
        (k.factorial : ℝ) * ((V l - k).factorial : ℝ) := fun w hw => by
      rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hchoose : (Finset.univ.filter (fun w : X l → Fin 2 => Cooling.cnt w 0 = k)).card =
        (V l).choose k := by
      have heq : Finset.univ.filter (fun w : X l → Fin 2 => Cooling.cnt w 0 = k) =
          (Finset.powersetCard k (Finset.univ : Finset (X l))).image
            (fun S => fun x : X l => if x ∈ S then (0 : Fin 2) else 1) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · intro h
          refine ⟨Finset.univ.filter (fun x : X l => w x = 0), h, ?_⟩
          funext x
          by_cases hx : w x = 0
          · simp [hx]
          · have hx1 : w x = 1 := by
              match hw : w x with
              | ⟨0, _⟩ => exact absurd hw hx
              | ⟨1, _⟩ => rfl
            simp [hx1]
        · rintro ⟨S, hSc, rfl⟩
          unfold Cooling.cnt
          have : (Finset.univ.filter fun x : X l => (if x ∈ S then (0 : Fin 2) else 1) = 0) = S := by
            ext x; simp
          rw [this, hSc]
      rw [heq, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_univ, card_X l]
      intro S₁ _ S₂ _ h
      ext x
      have hx := congrFun h x
      by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;> simp_all
    rw [hchoose]
    have hnat := Nat.choose_mul_factorial_mul_factorial hk_le
    have hreal : ((V l).choose k : ℝ) * (k.factorial : ℝ) * ((V l - k).factorial : ℝ) =
        ((V l).factorial : ℝ) := by exact_mod_cast hnat
    linarith [hreal]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hperm : Fintype.card (Equiv.Perm (X l)) = (V l).factorial := by
    rw [Fintype.card_perm, card_X l]
  rw [hperm, Nat.cast_add, Nat.cast_one, mul_comm]

lemma Q2_prob_nonneg (l : ℕ) (σ : Equiv.Perm (X l)) : 0 ≤ Q2_prob l σ := by
  unfold Q2_prob
  exact div_nonneg (wt0_pos σ).le (by positivity)

lemma Q2_prob_sum_eq_one (l : ℕ) : ∑ σ : Equiv.Perm (X l), Q2_prob l σ = 1 := by
  unfold Q2_prob
  rw [← Finset.sum_div, sum_wt0_eq l]
  have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) * ((V l : ℝ) + 1) := by positivity
  exact div_self hpos.ne'

lemma Ferro_prob_nonneg (l : ℕ) {β : ℝ} (hβ : 0 ≤ β) (σ : Equiv.Perm (X l)) :
    0 ≤ Ferro_prob l β σ := by
  unfold Ferro_prob
  exact div_nonneg (mul_nonneg (p0_nonneg l hβ σ) (wt0_pos σ).le) (bg_wt0_pos l hβ).le

lemma Ferro_prob_sum_eq_one (l : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∑ σ : Equiv.Perm (X l), Ferro_prob l β σ = 1 := by
  unfold Ferro_prob
  rw [← Finset.sum_div, ← bg_eq_sum_p0 l β wt0]
  exact div_self (bg_wt0_pos l hβ).ne'

lemma Ferro_conj_nonneg (l : ℕ) {β : ℝ} (hβ : 0 ≤ β) (σ : Equiv.Perm (X l)) :
    0 ≤ Ferro_conj l β σ := by
  unfold Ferro_conj
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Ferro_prob_nonneg l hβ _)

lemma Ferro_conj_sum_eq_one (l : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∑ σ : Equiv.Perm (X l), Ferro_conj l β σ = 1 := by
  unfold Ferro_conj
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ γ : Equiv.Perm (X l),
      (∑ σ : Equiv.Perm (X l), Ferro_prob l β (γ⁻¹ * σ * γ)) = 1 := by
    intro γ
    let e : Equiv.Perm (X l) ≃ Equiv.Perm (X l) :=
      { toFun := fun σ => γ⁻¹ * σ * γ
        invFun := fun σ => γ * σ * γ⁻¹
        left_inv := fun σ => by
          dsimp only
          simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
        right_inv := fun σ => by
          dsimp only
          simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] }
    have h1 : (∑ σ : Equiv.Perm (X l), Ferro_prob l β (γ⁻¹ * σ * γ)) =
        ∑ τ : Equiv.Perm (X l), Ferro_prob l β τ :=
      Fintype.sum_equiv e (fun σ => Ferro_prob l β (γ⁻¹ * σ * γ)) (Ferro_prob l β) (fun _ => rfl)
    rw [h1]
    exact Ferro_prob_sum_eq_one l hβ
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) := by positivity
  field_simp [hpos.ne']

lemma Ferro_conj_avg_eq (l : ℕ) {β : ℝ} (f : Equiv.Perm (X l) → ℝ)
    (hconj : ∀ γ σ : Equiv.Perm (X l), f (γ * σ * γ⁻¹) = f σ) :
    (∑ σ : Equiv.Perm (X l), Ferro_conj l β σ * f σ) = av0 l β f := by
  unfold Ferro_conj av0
  have hrearr :
      (∑ σ : Equiv.Perm (X l),
        ((1 / (Fintype.card (Equiv.Perm (X l)) : ℝ)) *
          ∑ γ : Equiv.Perm (X l), Ferro_prob l β (γ⁻¹ * σ * γ)) * f σ) =
      (1 / (Fintype.card (Equiv.Perm (X l)) : ℝ)) *
        ∑ γ : Equiv.Perm (X l), ∑ σ : Equiv.Perm (X l), Ferro_prob l β (γ⁻¹ * σ * γ) * f σ := by
    simp_rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hrearr]
  have hinner : ∀ γ : Equiv.Perm (X l),
      (∑ σ : Equiv.Perm (X l), Ferro_prob l β (γ⁻¹ * σ * γ) * f σ) =
        bg l β (fun σ => wt0 σ * f σ) / bg l β wt0 := by
    intro γ
    let e : Equiv.Perm (X l) ≃ Equiv.Perm (X l) :=
      { toFun := fun σ => γ⁻¹ * σ * γ
        invFun := fun σ => γ * σ * γ⁻¹
        left_inv := fun σ => by
          dsimp only
          simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
        right_inv := fun σ => by
          dsimp only
          simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] }
    have h1 : (∑ σ : Equiv.Perm (X l), Ferro_prob l β (γ⁻¹ * σ * γ) * f σ) =
        ∑ τ : Equiv.Perm (X l), Ferro_prob l β τ * f τ := by
      refine Fintype.sum_equiv e _ _ fun σ => ?_
      dsimp only [e, Equiv.coe_fn_mk]
      have hf : f (γ⁻¹ * σ * γ) = f σ := by
        simpa only [inv_inv] using hconj γ⁻¹ σ
      rw [hf]
    rw [h1]
    unfold Ferro_prob
    simp_rw [div_mul_eq_mul_div, mul_assoc]
    rw [← Finset.sum_div, ← bg_eq_sum_p0]
  rw [Finset.sum_congr rfl fun γ _ => hinner γ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) := by positivity
  field_simp [hpos.ne']

private lemma grp_symm_ids {G : Type*} [Group G] (π A₂ γ : G) :
    (γ * A₂⁻¹)⁻¹ * π * (γ * A₂⁻¹) * (γ⁻¹ * π * γ * A₂⁻¹)⁻¹ = A₂ ∧
    (γ * A₂⁻¹) * (γ⁻¹ * π * γ * A₂⁻¹)⁻¹ = π⁻¹ * γ := by
  constructor <;> group

private lemma grp_symm_ids' {G : Type*} [Group G] (π A_w γ' : G) :
    (γ' * (γ'⁻¹ * π * γ' * A_w⁻¹))⁻¹ * π * (γ' * (γ'⁻¹ * π * γ' * A_w⁻¹)) *
      (γ'⁻¹ * π * γ' * A_w⁻¹)⁻¹ = A_w ∧
    (γ' * (γ'⁻¹ * π * γ' * A_w⁻¹)) * (γ'⁻¹ * π * γ' * A_w⁻¹)⁻¹ = γ' := by
  constructor <;> group

lemma unforcedLaw2_gap_symm (l : ℕ) (B Δ : ℝ) (π : Equiv.Perm (X l)) (r : Fin 4 → X l) :
    unforcedLaw2_gap l B Δ π r =
      unforcedLaw2_gap l B (B - Δ) π ![r 2, r 3, π⁻¹ (r 0), π⁻¹ (r 1)] := by
  unfold unforcedLaw2_gap
  apply congrArg (fun x =>
    (wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
      ((Fintype.card (E l) : ℝ) ^ 2))) * x)
  rw [Finset.sum_comm (s := (Finset.univ : Finset (E l))) (t := (Finset.univ : Finset (E l)))]
  refine Finset.sum_congr rfl fun e₂ _ => Finset.sum_congr rfl fun e₁ _ => ?_
  let e : (Equiv.Perm (X l) × Equiv.Perm (X l)) ≃ (Equiv.Perm (X l) × Equiv.Perm (X l)) :=
    { toFun := fun p => (p.2⁻¹ * π * p.2 * p.1⁻¹, p.2 * p.1⁻¹)
      invFun := fun q => (q.2⁻¹ * π * q.2 * q.1⁻¹, q.2 * (q.2⁻¹ * π * q.2 * q.1⁻¹))
      left_inv := fun ⟨A₂, γ⟩ => by
        apply Prod.ext
        · exact (grp_symm_ids π A₂ γ).1
        · dsimp only
          rw [(grp_symm_ids π A₂ γ).1, mul_assoc, inv_mul_cancel, mul_one]
      right_inv := fun ⟨A_w, γ'⟩ => by
        apply Prod.ext
        · exact (grp_symm_ids' π A_w γ').1
        · exact (grp_symm_ids' π A_w γ').2 }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun ⟨A₂, γ⟩ => ?_
  dsimp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hB : B - (B - Δ) = Δ := by ring
  rw [hB, (grp_symm_ids π A₂ γ).1]
  have hcond :
      (γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3) ↔
      ((γ * A₂⁻¹) e₂.1 = r 2 ∧ (γ * A₂⁻¹) (tip e₂) = r 3 ∧
       (γ * A₂⁻¹) ((γ⁻¹ * π * γ * A₂⁻¹)⁻¹ e₁.1) = π⁻¹ (r 0) ∧
       (γ * A₂⁻¹) ((γ⁻¹ * π * γ * A₂⁻¹)⁻¹ (tip e₁)) = π⁻¹ (r 1)) := by
    have hact : ∀ x : X l, (γ * A₂⁻¹) ((γ⁻¹ * π * γ * A₂⁻¹)⁻¹ x) = π⁻¹ (γ x) := fun x => by
      simpa only [Equiv.Perm.mul_apply] using congrFun (congrArg DFunLike.coe (grp_symm_ids π A₂ γ).2) x
    rw [hact e₁.1, hact (tip e₁)]
    simp only [Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨h2, h3, by rw [h0], by rw [h1]⟩
    · rintro ⟨h2, h3, h0, h1⟩
      exact ⟨by simpa using congrArg π h0, by simpa using congrArg π h1, h2, h3⟩
  exact ite_congr (propext hcond) (fun _ => mul_comm _ _) (fun _ => rfl)

lemma unforcedLaw1_nonneg (l : ℕ) {B : ℝ} (hB : 0 ≤ B) (π : Equiv.Perm (X l)) (r : Fin 2 → X l) :
    0 ≤ unforcedLaw1 l B π r := by
  unfold unforcedLaw1
  refine mul_nonneg (div_nonneg (wt0_pos π).le (mul_nonneg (mul_nonneg (bg_wt0_pos l hB).le
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) ?_
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs
  · exact p0_nonneg l hB _
  · exact le_rfl

lemma unforcedLaw1_pi_marg (l : ℕ) (B : ℝ) (π : Equiv.Perm (X l)) :
    (∑ r : Fin 2 → X l, unforcedLaw1 l B π r) = Ferro_conj l B π := by
  unfold unforcedLaw1
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h1 : ∀ e : E l,
      (∑ r : Fin 2 → X l, ∑ γ : Equiv.Perm (X l),
        if γ e.1 = r 0 ∧ γ (tip e) = r 1 then p0 l B (γ⁻¹ * π * γ) else 0) =
      ∑ γ : Equiv.Perm (X l), p0 l B (γ⁻¹ * π * γ) := by
    intro e
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single ![γ e.1, γ (tip e)]]
    · simp
    · intro r _ hr
      rw [ite_eq_right_iff]
      rintro ⟨h0, h1⟩
      exfalso
      apply hr
      funext i
      match i with
      | ⟨0, _⟩ => exact h0.symm
      | ⟨1, _⟩ => exact h1.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold Ferro_conj Ferro_prob
  have hE : (0 : ℝ) < (Fintype.card (E l) : ℝ) := card_E_pos l
  have hS : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) := by positivity
  have hwt : ∀ γ : Equiv.Perm (X l), wt0 (γ⁻¹ * π * γ) = wt0 π := fun γ => by
    simpa only [inv_inv] using wt0_conj γ⁻¹ π
  simp_rw [hwt, div_eq_mul_inv, ← Finset.sum_mul]
  field_simp [hE.ne', hS.ne']

lemma unforcedLaw1_sum (l : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, unforcedLaw1 l B π r) = 1 := by
  simp_rw [unforcedLaw1_pi_marg]
  exact Ferro_conj_sum_eq_one l hB

lemma unforcedLaw2_gap_nonneg (l : ℕ) {B Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔB : Δ ≤ B)
    (π : Equiv.Perm (X l)) (r : Fin 4 → X l) :
    0 ≤ unforcedLaw2_gap l B Δ π r := by
  unfold unforcedLaw2_gap
  have hB : 0 ≤ B := hΔ0.trans hΔB
  refine mul_nonneg (div_nonneg (wt0_pos π).le (mul_nonneg (mul_nonneg (bg_wt0_pos l hB).le
    (Nat.cast_nonneg _)) (sq_nonneg _))) ?_
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs
  · exact mul_nonneg (p0_nonneg l hΔ0 _) (p0_nonneg l (sub_nonneg.mpr hΔB) _)
  · exact le_rfl

lemma unforcedLaw2_gap_marg_first (l : ℕ) (B Δ : ℝ) (π : Equiv.Perm (X l)) (r01 : Fin 2 → X l) :
    (∑ r23 : Fin 2 → X l, unforcedLaw2_gap l B Δ π ![r01 0, r01 1, r23 0, r23 1]) =
      unforcedLaw1 l B π r01 := by
  unfold unforcedLaw2_gap unforcedLaw1
  rw [← Finset.mul_sum]
  have h1 : ∀ e₁ : E l,
      (∑ r23 : Fin 2 → X l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
        if γ e₁.1 = r01 0 ∧ γ (tip e₁) = r01 1 ∧ γ (A₂⁻¹ e₂.1) = r23 0 ∧ γ (A₂⁻¹ (tip e₂)) = r23 1
        then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) else 0) =
      (Fintype.card (E l) : ℝ) * ∑ γ : Equiv.Perm (X l),
        if γ e₁.1 = r01 0 ∧ γ (tip e₁) = r01 1 then p0 l B (γ⁻¹ * π * γ) else 0 := by
    intro e₁
    rw [Finset.sum_comm]
    have h2 : ∀ e₂ : E l,
        (∑ r23 : Fin 2 → X l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
          if γ e₁.1 = r01 0 ∧ γ (tip e₁) = r01 1 ∧ γ (A₂⁻¹ e₂.1) = r23 0 ∧ γ (A₂⁻¹ (tip e₂)) = r23 1
          then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) else 0) =
        ∑ γ : Equiv.Perm (X l),
          if γ e₁.1 = r01 0 ∧ γ (tip e₁) = r01 1 then p0 l B (γ⁻¹ * π * γ) else 0 := by
      intro e₂
      rw [Finset.sum_comm]
      have h3 : ∀ A₂ : Equiv.Perm (X l),
          (∑ r23 : Fin 2 → X l, ∑ γ : Equiv.Perm (X l),
            if γ e₁.1 = r01 0 ∧ γ (tip e₁) = r01 1 ∧ γ (A₂⁻¹ e₂.1) = r23 0 ∧ γ (A₂⁻¹ (tip e₂)) = r23 1
            then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) else 0) =
          ∑ γ : Equiv.Perm (X l),
            if γ e₁.1 = r01 0 ∧ γ (tip e₁) = r01 1
            then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) else 0 := by
        intro A₂
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.sum_eq_single ![γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))]]
        · simp
        · intro r23 _ hr
          rw [ite_eq_right_iff]
          rintro ⟨_, _, h2', h3'⟩
          exfalso; apply hr; funext i
          match i with
          | ⟨0, _⟩ => exact h2'.symm
          | ⟨1, _⟩ => exact h3'.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h3]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      by_cases hγ : γ e₁.1 = r01 0 ∧ γ (tip e₁) = r01 1
      · simp only [hγ]
        have hp := p0_add_left l Δ (B - Δ) (γ⁻¹ * π * γ)
        rw [show Δ + (B - Δ) = B by ring] at hp
        exact hp.symm
      · simp [hγ]
    simp_rw [h2]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hclean : (∑ r23 : Fin 2 → X l, ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l),
      ∑ γ : Equiv.Perm (X l),
      if γ e₁.1 = ![r01 0, r01 1, r23 0, r23 1] 0 ∧ γ (tip e₁) = ![r01 0, r01 1, r23 0, r23 1] 1 ∧
         γ (A₂⁻¹ e₂.1) = ![r01 0, r01 1, r23 0, r23 1] 2 ∧ γ (A₂⁻¹ (tip e₂)) = ![r01 0, r01 1, r23 0, r23 1] 3
      then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) else 0) =
    ∑ e₁ : E l, ∑ r23 : Fin 2 → X l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
      if γ e₁.1 = r01 0 ∧ γ (tip e₁) = r01 1 ∧ γ (A₂⁻¹ e₂.1) = r23 0 ∧ γ (A₂⁻¹ (tip e₂)) = r23 1
      then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) else 0 := by
    rw [Finset.sum_comm]
    rfl
  rw [hclean]
  simp_rw [h1, ← Finset.mul_sum]
  have hE : (0 : ℝ) < (Fintype.card (E l) : ℝ) := card_E_pos l
  field_simp [hE.ne']

lemma unforcedLaw2_gap_marg_second (l : ℕ) (B Δ : ℝ) (π : Equiv.Perm (X l)) (r23 : Fin 2 → X l) :
    (∑ r01 : Fin 2 → X l, unforcedLaw2_gap l B Δ π ![r01 0, r01 1, r23 0, r23 1]) =
      unforcedLaw1 l B π r23 := by
  have hrew : ∀ r01 : Fin 2 → X l,
      unforcedLaw2_gap l B Δ π ![r01 0, r01 1, r23 0, r23 1] =
        unforcedLaw2_gap l B (B - Δ) π ![r23 0, r23 1, π⁻¹ (r01 0), π⁻¹ (r01 1)] := fun r01 =>
    unforcedLaw2_gap_symm l B Δ π ![r01 0, r01 1, r23 0, r23 1]
  simp_rw [hrew]
  let e : (Fin 2 → X l) ≃ (Fin 2 → X l) := Equiv.arrowCongr (Equiv.refl (Fin 2)) π⁻¹
  have hsum : (∑ r01 : Fin 2 → X l,
      unforcedLaw2_gap l B (B - Δ) π ![r23 0, r23 1, π⁻¹ (r01 0), π⁻¹ (r01 1)]) =
      ∑ s : Fin 2 → X l, unforcedLaw2_gap l B (B - Δ) π ![r23 0, r23 1, s 0, s 1] :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum]
  exact unforcedLaw2_gap_marg_first l B (B - Δ) π r23

lemma unforcedLaw2_gap_pi_marg (l : ℕ) (B Δ : ℝ) (π : Equiv.Perm (X l)) :
    (∑ r : Fin 4 → X l, unforcedLaw2_gap l B Δ π r) = Ferro_conj l B π := by
  let e : ((Fin 2 → X l) × (Fin 2 → X l)) ≃ (Fin 4 → X l) :=
    { toFun := fun p => ![p.1 0, p.1 1, p.2 0, p.2 1]
      invFun := fun r => (![r 0, r 1], ![r 2, r 3])
      left_inv := fun ⟨p, q⟩ => by
        apply Prod.ext
        · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      right_inv := fun r => by
        funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
        | ⟨3, _⟩ => rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  dsimp only [e, Equiv.coe_fn_mk]
  simp_rw [unforcedLaw2_gap_marg_first]
  exact unforcedLaw1_pi_marg l B π

lemma unforcedLaw2_gap_sum (l : ℕ) {B Δ : ℝ} (hB : 0 ≤ B) :
    (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, unforcedLaw2_gap l B Δ π r) = 1 := by
  simp_rw [unforcedLaw2_gap_pi_marg]
  exact Ferro_conj_sum_eq_one l hB

lemma goodRoots_conj {l b : ℕ} (K : ℕ) (γ π : Equiv.Perm (X l)) (r : Fin b → X l) :
    goodRoots K (γ * π * γ⁻¹) (γ ∘ r) ↔ goodRoots K π r := by
  unfold goodRoots
  have hpow : ∀ (d : ℕ) (x : X l), ((γ * π * γ⁻¹ : Equiv.Perm (X l)) ^ d) (γ x) = γ ((π ^ d) x) := by
    intro d x
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      simp [Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨hinj, horb⟩
    refine ⟨fun i j h => hinj (congrArg γ h), fun i j d hd1 hd2 h => ?_⟩
    exact horb i j d hd1 hd2 (by simpa [Function.comp_apply, hpow] using congrArg γ h)
  · rintro ⟨hinj, horb⟩
    refine ⟨γ.injective.comp hinj, fun i j d hd1 hd2 h => ?_⟩
    simp only [Function.comp_apply, hpow] at h
    exact horb i j d hd1 hd2 (γ.injective h)

private lemma sameCycle_nat_pow {l : ℕ} (σ : Equiv.Perm (X l)) {x y : X l}
    (hsc : σ.SameCycle x y) : ∃ m : ℕ, (σ ^ m) x = y := by
  obtain ⟨k, hk⟩ := hsc
  let p := Function.minimalPeriod σ x
  have hp : 0 < p := by
    change 0 < Function.minimalPeriod σ x
    rw [← len_eq_minimalPeriod]
    exact len_pos σ x
  have hmod := MulAction.zpow_mod_period_smul (g := σ) (a := x) k
  have h0 : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by omega)
  refine ⟨(k % (p : ℤ)).toNat, ?_⟩
  have h1 : (σ ^ (k % (p : ℤ)).toNat) x = (σ ^ (k % (p : ℤ))) x := by
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]
  have hp_eq : MulAction.period σ x = p := rfl
  rw [h1, ← hp_eq]
  exact hmod.trans hk

private lemma not_sameCycle_mul_swap_of_sameCycle {l : ℕ} (σ : Equiv.Perm (X l))
    {x y : X l} (hxy : x ≠ y) (hsc : σ.SameCycle x y) :
    ¬ (σ * Equiv.swap x y).SameCycle x y := by
  obtain ⟨k, hk⟩ := sameCycle_nat_pow σ hsc
  have hex : ∃ m : ℕ, 0 < m ∧ (σ ^ m) x = y := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hk; exact absurd hk hxy
    · exact ⟨k, Nat.pos_of_ne_zero hk0, hk⟩
  let m := Nat.find hex
  have hm_spec : 0 < m ∧ (σ ^ m) x = y := Nat.find_spec hex
  have hm_min : ∀ j : ℕ, 0 < j → j < m → (σ ^ j) x ≠ y := fun j hj1 hj2 => by
    intro h; exact Nat.find_min hex hj2 ⟨hj1, h⟩
  let C : Finset (X l) := (Finset.range m).image (fun j => (σ ^ (j + 1)) x)
  have hyC : y ∈ C := by
    refine Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hm_spec.1]
    exact hm_spec.2
  have hxnotC : x ∉ C := by
    intro hxC
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hxC
    have hjlt : j < m := Finset.mem_range.mp hj
    have h1 : (σ ^ (m - (j + 1))) x = y := by
      have hmul : (σ ^ (m - (j + 1))) ((σ ^ (j + 1)) x) = (σ ^ m) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hjx] at hmul
      exact hmul.trans hm_spec.2
    by_cases hjm : j + 1 = m
    · rw [hjm] at hjx
      exact hxy (hjx.symm.trans hm_spec.2)
    · exact hm_min (m - (j + 1)) (by omega) (by omega) h1
  have hclosed : ∀ z ∈ C, (σ * Equiv.swap x y) z ∈ C := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have hjlt : j < m := Finset.mem_range.mp hj
    have hne_x : (σ ^ (j + 1)) x ≠ x := fun h =>
      hxnotC (Finset.mem_image.mpr ⟨j, hj, h⟩)
    by_cases hjm : j + 1 = m
    · have hzy : (σ ^ (j + 1)) x = y := by rw [hjm]; exact hm_spec.2
      rw [hzy, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_spec.1, by simp⟩
    · have hne_y : (σ ^ (j + 1)) x ≠ y := hm_min (j + 1) (by omega) (by omega)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_x hne_y]
      refine Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply]
  have hpowC : ∀ n : ℕ, ((σ * Equiv.swap x y) ^ n) y ∈ C := by
    intro n
    induction n with
    | zero => simpa using hyC
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hclosed _ ih
  intro hsc'
  obtain ⟨n, hn⟩ := sameCycle_nat_pow (σ * Equiv.swap x y) hsc'.symm
  exact hxnotC (hn ▸ hpowC n)

private lemma cycCount_mul_swap_of_not_sameCycle {l : ℕ} (σ : Equiv.Perm (X l))
    {x y : X l} (hns : ¬ σ.SameCycle x y) :
    cycCount (σ * Equiv.swap x y) + 1 = cycCount σ := by
  let τ := σ * Equiv.swap x y
  let A := Finset.univ.filter (fun w : X l → Fin 2 => w ∘ σ = w)
  let B := Finset.univ.filter (fun w : X l → Fin 2 => w ∘ τ = w)
  let Aeq := A.filter (fun w => w x = w y)
  let Ane := A.filter (fun w => w x ≠ w y)
  have hBAeq : B = Aeq := by
    ext w
    simp only [B, Aeq, A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      have hsame_xy : w x = w y := by
        have hstep : ∀ k : ℕ, w ((σ ^ (k + 1)) y) = w x := by
          intro k
          induction k with
          | zero =>
            have h1 := congrFun hw x
            simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h1
            simpa using h1
          | succ k ih =>
            have hne_x : (σ ^ (k + 1)) y ≠ x := fun h =>
              hns (Equiv.Perm.SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩)
            by_cases hzy : (σ ^ (k + 1)) y = y
            · rw [pow_succ', Equiv.Perm.mul_apply, hzy]
              have h1 := congrFun hw x
              simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h1
              simpa using h1
            · have h1 := congrFun hw ((σ ^ (k + 1)) y)
              simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne hne_x hzy] at h1
              rw [pow_succ', Equiv.Perm.mul_apply]
              exact h1.trans ih
        have hper := Function.iterate_minimalPeriod (f := ⇑σ) (x := y)
        have hpos : 0 < Function.minimalPeriod σ y := by
          rw [← len_eq_minimalPeriod]; exact len_pos σ y
        have h2 := hstep (Function.minimalPeriod σ y - 1)
        rw [Nat.sub_add_cancel hpos] at h2
        change w ((⇑σ)^[Function.minimalPeriod σ y] y) = w x at h2
        rw [hper] at h2
        exact h2.symm
      refine ⟨?_, hsame_xy⟩
      funext z
      by_cases hzx : z = x
      · subst hzx
        have h1 := congrFun hw y
        simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at h1
        exact h1.trans hsame_xy.symm
      · by_cases hzy : z = y
        · subst hzy
          have h1 := congrFun hw x
          simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h1
          exact h1.trans hsame_xy
        · have h1 := congrFun hw z
          simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hzx hzy] at h1
          exact h1
    · rintro ⟨hw, hxy⟩
      funext z
      simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply]
      by_cases hzx : z = x
      · subst hzx
        rw [Equiv.swap_apply_left]
        exact (congrFun hw y).trans hxy.symm
      · by_cases hzy : z = y
        · subst hzy
          rw [Equiv.swap_apply_right]
          exact (congrFun hw x).trans hxy
        · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
          exact congrFun hw z
  have hfin2_ne : ∀ a : Fin 2, (1 - a : Fin 2) ≠ a := by decide
  have hfin2_sub : ∀ a : Fin 2, (1 - (1 - a) : Fin 2) = a := by decide
  have hfin2_eq : ∀ a b : Fin 2, a ≠ b → (1 - a : Fin 2) = b := by decide
  have hcard_eq_ne : Aeq.card = Ane.card := by
    let flip : (X l → Fin 2) → (X l → Fin 2) := fun w z =>
      if σ.SameCycle x z then 1 - w z else w z
    have hflip_fix : ∀ w : X l → Fin 2, w ∘ σ = w → flip w ∘ σ = flip w := by
      intro w hwfix
      funext z
      simp only [Function.comp_apply, flip]
      have hiff : σ.SameCycle x (σ z) ↔ σ.SameCycle x z :=
        ⟨fun h => h.trans (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩),
         fun h => h.trans ⟨1, by simp⟩⟩
      have hfz : w (σ z) = w z := congrFun hwfix z
      simp only [hiff, hfz]
    refine Finset.card_bij (fun w _ => flip w) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hwA, hxy⟩ := Finset.mem_filter.mp hw
      have hwfix : w ∘ σ = w := (Finset.mem_filter.mp hwA).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip_fix w hwfix⟩, ?_⟩
      simp only [flip, Equiv.Perm.SameCycle.refl, ite_true, hns, ite_false, hxy]
      exact hfin2_ne (w y)
    · intro w₁ _ w₂ _ h
      funext z
      have hz := congrFun h z
      simp only [flip] at hz
      split_ifs at hz
      · have h2 := congrArg (fun a : Fin 2 => (1 - a : Fin 2)) hz
        rwa [hfin2_sub, hfin2_sub] at h2
      · exact hz
    · intro w hw
      obtain ⟨hwA, hxy⟩ := Finset.mem_filter.mp hw
      have hwfix : w ∘ σ = w := (Finset.mem_filter.mp hwA).2
      refine ⟨flip w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip_fix w hwfix⟩, ?_⟩, ?_⟩
      · simp only [flip, Equiv.Perm.SameCycle.refl, ite_true, hns, ite_false]
        exact hfin2_eq (w x) (w y) hxy
      · funext z
        simp only [flip]
        split_ifs
        · exact hfin2_sub (w z)
        · rfl
  have hsum_card : Aeq.card + Ane.card = A.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hB_eq : 2 * B.card = A.card := by
    rw [hBAeq]; omega
  have hA_val : (A.card : ℝ) = (2 : ℝ) ^ (cycCount σ) := by
    rw [← wt0_eq_two_pow_cyc, wt0_eq_tilt, Cooling.tilt_eq]
    simp [A]
  have hB_val : (B.card : ℝ) = (2 : ℝ) ^ (cycCount τ) := by
    rw [← wt0_eq_two_pow_cyc, wt0_eq_tilt, Cooling.tilt_eq]
    simp [B]
  have hpow_eq : (2 : ℝ) ^ (cycCount τ + 1) = (2 : ℝ) ^ (cycCount σ) := by
    rw [pow_succ', ← hB_val, ← hA_val]
    exact_mod_cast hB_eq
  exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast hpow_eq)

lemma cycCount_mul_swap {l : ℕ} (σ : Equiv.Perm (X l)) {x y : X l} (hxy : x ≠ y) :
    (σ.SameCycle x y → cycCount (σ * Equiv.swap x y) = cycCount σ + 1) ∧
    (¬ σ.SameCycle x y → cycCount (σ * Equiv.swap x y) + 1 = cycCount σ) := by
  refine ⟨fun hsc => ?_, fun hns => cycCount_mul_swap_of_not_sameCycle σ hns⟩
  have hns' := not_sameCycle_mul_swap_of_sameCycle σ hxy hsc
  have h := cycCount_mul_swap_of_not_sameCycle (σ * Equiv.swap x y) hns'
  rw [mul_assoc, Equiv.swap_mul_self, mul_one] at h
  exact h.symm

end FerroBridge
