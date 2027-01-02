import Mathlib
import Conjectures.EdgePublic.FerroWholePartitionDensityL2.CharlierLimits

/-
Class functions inside `VPerm l K`, sub-injection cycle reduction,
and `Q_1`-orthogonal projection `projK` onto `cycSpan` (Charlier basis).
-/

noncomputable section
open Finset BigOperators Filter Topology Matrix
open scoped Classical

namespace FerroWPD

private def finPredNe {w' : ℕ} (u a : Fin (w' + 1)) (h : a ≠ u) : Fin w' :=
  Classical.choose (Fin.exists_succAbove_eq h)

private lemma succAbove_finPredNe {w' : ℕ} (u a : Fin (w' + 1)) (h : a ≠ u) :
    u.succAbove (finPredNe u a h) = a :=
  Classical.choose_spec (Fin.exists_succAbove_eq h)

private lemma finPredNe_succAbove {w' : ℕ} (u : Fin (w' + 1)) (x : Fin w') :
    finPredNe u (u.succAbove x) (Fin.succAbove_ne u x) = x :=
  Fin.succAbove_right_injective (succAbove_finPredNe u (u.succAbove x) (Fin.succAbove_ne u x))

/-- Exact copy of `FerroCoolingBridgeWindow.BridgeDefs.VPerm` on `Torus l`. -/
def VPerm (l k : ℕ) : Submodule ℝ (Equiv.Perm (Torus l) → ℝ) :=
  Submodule.span ℝ {f : Equiv.Perm (Torus l) → ℝ |
    ∃ S : Finset (Torus l), S.card ≤ k ∧
      ∀ π₁ π₂ : Equiv.Perm (Torus l), (∀ y ∈ S, π₁ y = π₂ y) → f π₁ = f π₂}

/-- Conjugation average of `f : Equiv.Perm X → ℝ`. -/
def symmAvg {X : Type*} [Fintype X] [DecidableEq X]
    (f : Equiv.Perm X → ℝ) (σ : Equiv.Perm X) : ℝ :=
  (∑ τ : Equiv.Perm X, f (τ * σ * τ⁻¹)) / ((Fintype.card X).factorial : ℝ)

def isClassFun {X : Type*} [Group X] (f : X → ℝ) : Prop :=
  ∀ τ σ : X, f (τ * σ * τ⁻¹) = f σ

lemma symmAvg_eq_self {X : Type*} [Fintype X] [DecidableEq X]
    {f : Equiv.Perm X → ℝ} (hf : isClassFun f) : symmAvg f = f := by
  funext σ; unfold symmAvg
  simp_rw [hf _ σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma symmAvg_isClassFun {X : Type*} [Fintype X] [DecidableEq X]
    (f : Equiv.Perm X → ℝ) : isClassFun (symmAvg f) := by
  intro γ σ; unfold symmAvg; congr 1
  exact Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun τ => by
    dsimp only [Equiv.coe_mulRight]
    exact congrArg f (Equiv.ext fun x => rfl)

lemma VPerm_left_mul_mem {l k : ℕ} (h : Equiv.Perm (Torus l))
    {f : Equiv.Perm (Torus l) → ℝ} (hf : f ∈ VPerm l k) :
    (fun π => f (h * π)) ∈ VPerm l k := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, hdep⟩ := hg
    refine Submodule.subset_span ⟨S, hS, fun π₁ π₂ he => hdep _ _ fun y hy => ?_⟩
    simp only [Equiv.Perm.mul_apply]; exact congrArg h (he y hy)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => exact Submodule.smul_mem _ c ih

lemma VPerm_right_mul_mem {l k : ℕ} (h : Equiv.Perm (Torus l))
    {f : Equiv.Perm (Torus l) → ℝ} (hf : f ∈ VPerm l k) :
    (fun π => f (π * h)) ∈ VPerm l k := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, hdep⟩ := hg
    refine Submodule.subset_span ⟨S.image h, (Finset.card_image_le).trans hS, fun π₁ π₂ he => hdep _ _ fun y hy => ?_⟩
    simp only [Equiv.Perm.mul_apply]; exact he (h y) (Finset.mem_image_of_mem h hy)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => exact Submodule.smul_mem _ c ih

lemma symmAvg_mem_VPerm {l k : ℕ} {f : Equiv.Perm (Torus l) → ℝ} (hf : f ∈ VPerm l k) :
    symmAvg f ∈ VPerm l k := by
  unfold symmAvg
  have heq : (fun σ => (∑ τ : Equiv.Perm (Torus l), f (τ * σ * τ⁻¹)) / ((Fintype.card (Torus l)).factorial : ℝ)) =
      (((Fintype.card (Torus l)).factorial : ℝ)⁻¹) •
        ∑ τ : Equiv.Perm (Torus l), (fun σ => f (τ * σ * τ⁻¹)) := by
    funext σ; simp [div_eq_inv_mul, Finset.sum_apply]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun τ _ =>
    VPerm_right_mul_mem τ⁻¹ (VPerm_left_mul_mem τ hf))

/-- Weighted-degree `≤ K` cycle-count polynomial span. -/
def cycSpan (X : Type*) [Fintype X] [DecidableEq X] (K : ℕ) : Submodule ℝ (Equiv.Perm X → ℝ) :=
  Submodule.span ℝ {f : Equiv.Perm X → ℝ |
    ∃ a : Fin K → ℕ, wdeg a ≤ K ∧
      f = fun σ => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ)}

/-- Finite index set of exponent vectors `a : Fin K → Fin (K+1)` with weighted degree `≤ K`. -/
def MIdx (K : ℕ) : Finset (Fin K → Fin (K + 1)) :=
  (Finset.univ : Finset (Fin K → Fin (K + 1))).filter (fun a => wdeg (fun i => (a i).1) ≤ K)

lemma charlierK_mem_cycSpan {X : Type*} [Fintype X] [DecidableEq X]
    {K : ℕ} {a : Fin K → ℕ} (ha : wdeg a ≤ K) :
    (fun σ : Equiv.Perm X => charlierK a σ) ∈ cycSpan X K := by
  have hexp : (fun σ : Equiv.Perm X => charlierK a σ) =
      ∑ r : (i : Fin K) → Fin (a i + 1),
        (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) •
          (fun σ => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (r i).1 : ℝ)) := by
    funext σ; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    unfold charlierK charlier1
    have h1 : ∏ i : Fin K, ∑ r ∈ Finset.range (a i + 1),
        (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r) * ((a i).choose r : ℝ) * ((cycNum σ (i.1 + 1)).descFactorial r : ℝ) =
        ∏ i : Fin K, ∑ r : Fin (a i + 1),
          (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r.1) * ((a i).choose r.1 : ℝ) * ((cycNum σ (i.1 + 1)).descFactorial r.1 : ℝ) :=
      Finset.prod_congr rfl fun i _ =>
        (Fin.sum_univ_eq_sum_range (fun r =>
          (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r) * ((a i).choose r : ℝ) * ((cycNum σ (i.1 + 1)).descFactorial r : ℝ)) (a i + 1)).symm
    rw [h1, Fintype.prod_sum (fun (i : Fin K) (r : Fin (a i + 1)) =>
      (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r.1) * ((a i).choose r.1 : ℝ) * ((cycNum σ (i.1 + 1)).descFactorial r.1 : ℝ))]
    exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib
  rw [hexp]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => (r i).1, ?_, rfl⟩)
  refine (Finset.sum_le_sum fun i _ => ?_).trans ha
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (r i).2)

lemma descProd_mem_charlierSpan {X : Type*} [Fintype X] [DecidableEq X] {K : ℕ} :
    ∀ n : ℕ, ∀ a : Fin K → ℕ, (∑ i : Fin K, a i) = n → wdeg a ≤ K →
      (fun σ : Equiv.Perm X => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ)) ∈
        Submodule.span ℝ {f : Equiv.Perm X → ℝ |
          ∃ b ∈ MIdx K, f = fun σ => charlierK (fun i => (b i).1) σ} := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hsum hwd
    have ha_lt : ∀ i : Fin K, a i < K + 1 := fun i => by
      have h1 : a i ≤ (i.1 + 1) * a i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have h2 : (i.1 + 1) * a i ≤ wdeg a :=
        Finset.single_le_sum (f := fun k : Fin K => (k.1 + 1) * a k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    let b0 : Fin K → Fin (K + 1) := fun i => ⟨a i, ha_lt i⟩
    have hb0 : b0 ∈ MIdx K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwd⟩
    let top : (i : Fin K) → Fin (a i + 1) := fun i => ⟨a i, Nat.lt_succ_self _⟩
    have hexp : (fun σ : Equiv.Perm X => charlierK a σ) =
        (fun σ => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ)) +
        ∑ r ∈ Finset.univ.erase top,
          (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) •
            (fun σ => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (r i).1 : ℝ)) := by
      funext σ; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsum_all : charlierK a σ =
          ∑ r : (i : Fin K) → Fin (a i + 1),
            (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) *
              ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (r i).1 : ℝ) := by
        unfold charlierK charlier1
        have h1 : ∏ i : Fin K, ∑ r ∈ Finset.range (a i + 1),
            (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r) * ((a i).choose r : ℝ) * ((cycNum σ (i.1 + 1)).descFactorial r : ℝ) =
            ∏ i : Fin K, ∑ r : Fin (a i + 1),
              (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r.1) * ((a i).choose r.1 : ℝ) * ((cycNum σ (i.1 + 1)).descFactorial r.1 : ℝ) :=
          Finset.prod_congr rfl fun i _ =>
            (Fin.sum_univ_eq_sum_range (fun r =>
              (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r) * ((a i).choose r : ℝ) * ((cycNum σ (i.1 + 1)).descFactorial r : ℝ)) (a i + 1)).symm
        rw [h1, Fintype.prod_sum (fun (i : Fin K) (r : Fin (a i + 1)) =>
          (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r.1) * ((a i).choose r.1 : ℝ) * ((cycNum σ (i.1 + 1)).descFactorial r.1 : ℝ))]
        exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib
      rw [hsum_all, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ top)]
      simp [top]
    have hrew : (fun σ : Equiv.Perm X => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ)) =
        (fun σ => charlierK (fun i => (b0 i).1) σ) -
        ∑ r ∈ Finset.univ.erase top,
          (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) •
            (fun σ => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (r i).1 : ℝ)) := by
      funext σ; have h := congrFun hexp σ; simp only [Pi.add_apply, Pi.sub_apply] at h ⊢; linarith
    rw [hrew]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨b0, hb0, rfl⟩) (Submodule.sum_mem _ fun r hr => ?_)
    refine Submodule.smul_mem _ _ (ih (∑ i : Fin K, (r i).1) ?_ (fun i => (r i).1) rfl ?_)
    · have hne : r ≠ top := (Finset.mem_erase.mp hr).1
      have ⟨i0, hi0⟩ : ∃ i0 : Fin K, (r i0).1 < a i0 := by
        by_contra h; push Not at h; apply hne; funext i
        exact Fin.ext (le_antisymm (Nat.le_of_lt_succ (r i).2) (h i))
      calc ∑ i : Fin K, (r i).1
          < ∑ i : Fin K, a i := Finset.sum_lt_sum (fun i _ => Nat.le_of_lt_succ (r i).2) ⟨i0, Finset.mem_univ _, hi0⟩
        _ = n := hsum
    · exact (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (r i).2)).trans hwd

lemma cycSpan_eq_charlierSpan (X : Type*) [Fintype X] [DecidableEq X] (K : ℕ) :
    cycSpan X K = Submodule.span ℝ {f : Equiv.Perm X → ℝ |
      ∃ b ∈ MIdx K, f = fun σ => charlierK (fun i => (b i).1) σ} := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨a, ha, rfl⟩
    exact descProd_mem_charlierSpan (∑ i : Fin K, a i) a rfl ha
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨b, hb, rfl⟩
    exact charlierK_mem_cycSpan (Finset.mem_filter.mp hb).2

/-- A finite-domain injection on `Fin w`. -/
structure PartInj (w : ℕ) where
  fn : Fin w → Option (Fin w)
  inj : ∀ u₁ u₂ v : Fin w, fn u₁ = some v → fn u₂ = some v → u₁ = u₂

def pEdges {w : ℕ} (p : PartInj w) : ℕ :=
  (Finset.univ.filter fun u : Fin w => (p.fn u).isSome).card

def embSum (X : Type*) [Fintype X] [DecidableEq X] {w : ℕ} (p : PartInj w) (σ : Equiv.Perm X) : ℝ :=
  ∑ φ : Fin w ↪ X, if ∀ u v : Fin w, p.fn u = some v → σ (φ u) = φ v then (1 : ℝ) else 0

lemma embSum_perm_mem_cycSpan {X : Type*} [Fintype X] [DecidableEq X]
    {K w : ℕ} (hw : w ≤ K) (τ : Equiv.Perm (Fin w)) :
    (fun σ : Equiv.Perm X =>
      ∑ φ : Fin w ↪ X, if ∀ u : Fin w, σ (φ u) = φ (τ u) then (1 : ℝ) else 0) ∈ cycSpan X K := by
  let a : Fin K → ℕ := fun i => cycNum τ (i.1 + 1)
  have hwd : wdeg a = w := by
    unfold wdeg
    have h1 : ∀ i : Fin K, (i.1 + 1) * cycNum τ (i.1 + 1) =
        (Finset.univ.filter fun u : Fin w => Function.minimalPeriod τ u = i.1 + 1).card :=
      fun i => mul_cycNum_eq_card τ (Nat.succ_pos _)
    simp_rw [a, h1]
    have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin w)))
      (t := (Finset.univ : Finset (Fin K))) (g := fun u => ⟨Function.minimalPeriod τ u - 1, by
        have hp_pos : 0 < Function.minimalPeriod τ u :=
          Function.minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts u)
        have hp_le : Function.minimalPeriod τ u ≤ w := by
          have hinj : Function.Injective fun i : Fin (Function.minimalPeriod τ u) => (τ ^ i.1) u := by
            intro i j he; by_contra hne
            have hlt : ∀ s t : Fin (Function.minimalPeriod τ u), s.1 < t.1 → (τ ^ s.1) u = (τ ^ t.1) u → False :=
              fun s t hst h => by
                have hfp' : (τ ^ (t.1 - s.1)) u = u := (τ ^ s.1).injective (by
                  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hst.le]; exact h.symm)
                have hpt : Function.IsPeriodicPt τ (t.1 - s.1) u := by
                  change (τ^[t.1 - s.1]) u = u; rwa [← Equiv.Perm.coe_pow]
                exact absurd (Nat.le_of_dvd (by omega) hpt.minimalPeriod_dvd) (by omega)
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
            · exact hlt i j h he
            · exact hlt j i h he.symm
          exact (Fintype.card_le_of_injective _ hinj).trans_eq' (Fintype.card_fin _) |>.trans_eq (Fintype.card_fin w)
        omega⟩) (f := fun _ => (1 : ℕ)) (fun _ _ => Finset.mem_univ _)
    have hcard : ∑ i : Fin K, (Finset.univ.filter fun u : Fin w => Function.minimalPeriod τ u = i.1 + 1).card =
        (Finset.univ : Finset (Fin w)).card := by
      have hsum_eq : ∑ i : Fin K, (Finset.univ.filter fun u : Fin w => Function.minimalPeriod τ u = i.1 + 1).card =
          ∑ j : Fin K, ∑ u ∈ (Finset.univ : Finset (Fin w)).filter (fun u => (⟨Function.minimalPeriod τ u - 1, by
            have hp_pos : 0 < Function.minimalPeriod τ u :=
              Function.minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts u)
            have hp_le : Function.minimalPeriod τ u ≤ w := by
              have hinj : Function.Injective fun i : Fin (Function.minimalPeriod τ u) => (τ ^ i.1) u := by
                intro i j he; by_contra hne
                have hlt : ∀ s t : Fin (Function.minimalPeriod τ u), s.1 < t.1 → (τ ^ s.1) u = (τ ^ t.1) u → False :=
                  fun s t hst h => by
                    have hfp' : (τ ^ (t.1 - s.1)) u = u := (τ ^ s.1).injective (by
                      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hst.le]; exact h.symm)
                    have hpt : Function.IsPeriodicPt τ (t.1 - s.1) u := by
                      change (τ^[t.1 - s.1]) u = u; rwa [← Equiv.Perm.coe_pow]
                    exact absurd (Nat.le_of_dvd (by omega) hpt.minimalPeriod_dvd) (by omega)
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
                · exact hlt i j h he
                · exact hlt j i h he.symm
              exact (Fintype.card_le_of_injective _ hinj).trans_eq' (Fintype.card_fin _) |>.trans_eq (Fintype.card_fin w)
            omega⟩ : Fin K) = j), 1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        have hp_pos : 0 < Function.minimalPeriod τ u :=
          Function.minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts u)
        omega
      rw [hsum_eq, hpart, Finset.sum_const, smul_eq_mul, mul_one]
    simpa using hcard
  -- Build an explicit equivalence `eD : Fin w ≃ Σ i : Fin K, Fin (a i) × Fin (i.1 + 1)` conjugating `τ` to `blockPerm a`!
  let orbOf (u : Fin w) : Finset (Fin w) := Finset.univ.filter fun v : Fin w => ∃ m : ℕ, (τ ^ m) u = v
  let Cycs (i : Fin K) : Finset (Finset (Fin w)) :=
    (Finset.univ.filter fun u : Fin w => Function.minimalPeriod τ u = i.1 + 1).image orbOf
  have hper_eq : ∀ u v : Fin w, v ∈ orbOf u →
      Function.minimalPeriod τ v = Function.minimalPeriod τ u ∧ orbOf v = orbOf u := by
    intro u v hv; obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hv).2
    let p := Function.minimalPeriod τ u
    have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts u)
    have hfp : ∀ q', (τ ^ (p * q')) u = u := fun q' => by
      induction q' with | zero => simp | succ q' ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply,
          show (τ ^ p) u = u by rw [Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod τ u, ih]
    have hr : (τ ^ (m % p)) u = v := by
      have hdiv : m = m % p + p * (m / p) := by have := Nat.div_add_mod m p; omega
      rw [← hm, congrArg (fun k => (τ ^ k) u) hdiv, pow_add, Equiv.Perm.mul_apply, hfp]
    have hback : (τ ^ (p - m % p)) v = u := by
      rw [← hr, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt _ hp).le,
        Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod τ u
    have hpd : ∀ (x y : Fin w) (d : ℕ), (τ ^ d) x = y →
        Function.minimalPeriod τ y ∣ Function.minimalPeriod τ x := fun x y d hd =>
      (show Function.IsPeriodicPt τ (Function.minimalPeriod τ x) y by
        change (τ^[Function.minimalPeriod τ x]) y = y
        have hfx : (τ ^ Function.minimalPeriod τ x) x = x := by
          rw [Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod τ x
        rw [← Equiv.Perm.coe_pow, ← hd, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add,
          Equiv.Perm.mul_apply, hfx]).minimalPeriod_dvd
    refine ⟨Nat.dvd_antisymm (hpd u v m hm) (hpd v u (p - m % p) hback), ?_⟩
    ext z; simp only [orbOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ => ⟨k + m, by rw [pow_add, Equiv.Perm.mul_apply, hm, hk]⟩,
      fun ⟨k, hk⟩ => ⟨k + (p - m % p), by rw [pow_add, Equiv.Perm.mul_apply, hback, hk]⟩⟩
  have horb_card : ∀ u : Fin w, (orbOf u).card = Function.minimalPeriod τ u := fun u => by
    let p := Function.minimalPeriod τ u
    have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts u)
    have hfp : ∀ q', (τ ^ (p * q')) u = u := fun q' => by
      induction q' with | zero => simp | succ q' ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply,
          show (τ ^ p) u = u by rw [Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod τ u, ih]
    have hdist : ∀ s t : Fin p, (τ ^ s.1) u = (τ ^ t.1) u → s = t := fun s t he => by
      by_contra hne
      have hlt : ∀ x y : Fin p, x.1 < y.1 → (τ ^ x.1) u = (τ ^ y.1) u → False := fun x y hxy h => by
        have hfp' : (τ ^ (y.1 - x.1)) u = u := (τ ^ x.1).injective (by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hxy.le]; exact h.symm)
        have hpt : Function.IsPeriodicPt τ (y.1 - x.1) u := by change (τ^[y.1 - x.1]) u = u; rwa [← Equiv.Perm.coe_pow]
        exact absurd (Nat.le_of_dvd (by omega) hpt.minimalPeriod_dvd) (by omega)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hlt s t h he
      · exact hlt t s h he.symm
    have heq : orbOf u = Finset.univ.image fun s : Fin p => (τ ^ s.1) u := by
      ext v; simp only [orbOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨m, hm⟩; refine ⟨⟨m % p, Nat.mod_lt m hp⟩, ?_⟩
        have hdiv : m = m % p + p * (m / p) := by have := Nat.div_add_mod m p; omega
        rw [← hm, congrArg (fun k => (τ ^ k) u) hdiv, pow_add, Equiv.Perm.mul_apply, hfp]
      · rintro ⟨s, rfl⟩; exact ⟨s.1, rfl⟩
    rw [heq, Finset.card_image_of_injective _ hdist, Finset.card_univ, Fintype.card_fin]
  have hCycs_card : ∀ i : Fin K, (Cycs i).card = a i := fun i => by
    have hsum := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun u : Fin w => Function.minimalPeriod τ u = i.1 + 1)
      (t := Cycs i) (g := orbOf) (f := fun _ => (1 : ℕ)) (fun u hu => Finset.mem_image_of_mem orbOf hu)
    have hfib : ∀ O ∈ Cycs i, ((Finset.univ.filter fun u : Fin w => Function.minimalPeriod τ u = i.1 + 1).filter
        fun v => orbOf v = O).card = i.1 + 1 := fun O hO => by
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hO
      have heq : ((Finset.univ.filter fun u : Fin w => Function.minimalPeriod τ u = i.1 + 1).filter
          fun v => orbOf v = orbOf u0) = orbOf u0 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ => by rw [← h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp⟩,
          fun hv => ⟨(hper_eq u0 v hv).1.trans (Finset.mem_filter.mp hu0).2, (hper_eq u0 v hv).2⟩⟩
      rw [heq, horb_card u0, (Finset.mem_filter.mp hu0).2]
    have htot : (Finset.univ.filter fun u : Fin w => Function.minimalPeriod τ u = i.1 + 1).card = (Cycs i).card * (i.1 + 1) := by
      have h1 := hsum; simp_rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
      rw [← h1, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have h2 := mul_cycNum_eq_card τ (Nat.succ_pos i.1)
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos i.1) (htot.symm.trans (by dsimp [a]; rw [mul_comm]; exact h2.symm))
  let D := Σ i : Fin K, Fin (a i) × Fin (i.1 + 1)
  let eC (i : Fin K) : Fin (a i) ≃ ↥(Cycs i) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCycs_card i])).symm
  let rep (i : Fin K) (r : Fin (a i)) : Fin w :=
    Classical.choose (Finset.mem_image.mp (eC i r).2)
  have hrep_spec : ∀ (i : Fin K) (r : Fin (a i)),
      Function.minimalPeriod τ (rep i r) = i.1 + 1 ∧
      orbOf (rep i r) = (eC i r).1 := fun i r => by
    have hs := Classical.choose_spec (Finset.mem_image.mp (eC i r).2)
    exact ⟨(Finset.mem_filter.mp hs.1).2, hs.2⟩
  let φD (d : D) : Fin w := (τ ^ d.2.2.1) (rep d.1 d.2.1)
  have hφD_inj : Function.Injective φD := fun ⟨i₁, r₁, p₁⟩ ⟨i₂, r₂, p₂⟩ he => by
    have h1 := hper_eq (rep i₁ r₁) (φD ⟨i₁, r₁, p₁⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₁.1, rfl⟩)
    have h2 := hper_eq (rep i₂ r₂) (φD ⟨i₂, r₂, p₂⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₂.1, rfl⟩)
    rw [he] at h1
    have hi : i₁ = i₂ := Fin.ext (by
      have := h1.1.symm.trans h2.1
      rw [(hrep_spec i₁ r₁).1, (hrep_spec i₂ r₂).1] at this; omega)
    subst hi
    have hr : r₁ = r₂ := (eC i₁).injective
      (Subtype.ext (by rw [← (hrep_spec i₁ r₁).2, ← (hrep_spec i₁ r₂).2, ← h1.2, h2.2]))
    subst hr
    have hp : p₁ = p₂ := by
      by_contra hne
      have hlt : ∀ x y : Fin (i₁.1 + 1), x.1 < y.1 → (τ ^ x.1) (rep i₁ r₁) = (τ ^ y.1) (rep i₁ r₁) → False :=
        fun x y hxy h => by
          have hfp' : (τ ^ (y.1 - x.1)) (rep i₁ r₁) = rep i₁ r₁ := (τ ^ x.1).injective (by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hxy.le]; exact h.symm)
          have hpt : Function.IsPeriodicPt τ (y.1 - x.1) (rep i₁ r₁) := by change (τ^[y.1 - x.1]) _ = _; rwa [← Equiv.Perm.coe_pow]
          have := Nat.le_of_dvd (by omega) hpt.minimalPeriod_dvd; rw [(hrep_spec i₁ r₁).1] at this; omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hlt p₁ p₂ h he
      · exact hlt p₂ p₁ h he.symm
    subst hp; rfl
  have hD_card : Fintype.card D = w := by
    rw [← hwd]; unfold wdeg; simp [D, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, mul_comm]
  let eD : D ≃ Fin w := Equiv.ofBijective φD ((Fintype.bijective_iff_injective_and_card φD).mpr
    ⟨hφD_inj, by rw [hD_card, Fintype.card_fin]⟩)
  have hconj : ∀ d : D, eD (blockPerm a d) = τ (eD d) := fun ⟨i, r, p⟩ => by
    change (τ ^ ((p.1 + 1) % (i.1 + 1))) (rep i r) = τ ((τ ^ p.1) (rep i r))
    rw [show τ ((τ ^ p.1) (rep i r)) = (τ ^ (p.1 + 1)) (rep i r) from by simp [pow_succ', Equiv.Perm.mul_apply]]
    by_cases h : p.1 + 1 < i.1 + 1
    · rw [Nat.mod_eq_of_lt h]
    · have : p.1 + 1 = i.1 + 1 := by omega
      rw [this, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, ← (hrep_spec i r).1, Equiv.Perm.coe_pow,
        Function.isPeriodicPt_minimalPeriod]
  have heq : (fun σ : Equiv.Perm X => ∑ φ : Fin w ↪ X, if ∀ u : Fin w, σ (φ u) = φ (τ u) then (1 : ℝ) else 0) =
      (∏ i : Fin K, ((i.1 + 1 : ℕ) : ℝ) ^ (a i)) •
        (fun σ : Equiv.Perm X => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ)) := by
    funext σ; simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbij : (Finset.univ.filter fun φ : Fin w ↪ X => ∀ u : Fin w, σ (φ u) = φ (τ u)).card =
        (Finset.univ.filter fun ψ : D ↪ X => ∀ d : D, σ (ψ d) = ψ (blockPerm a d)).card :=
      Finset.card_bij (fun φ _ => eD.toEmbedding.trans φ)
        (fun φ hφ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d => by
          have := (Finset.mem_filter.mp hφ).2 (eD d); rwa [← hconj d] at this⟩)
        (fun φ₁ _ φ₂ _ he => Function.Embedding.ext fun u => by
          simpa using congrArg (fun f : D ↪ X => f (eD.symm u)) he)
        (fun ψ hψ => ⟨eD.symm.toEmbedding.trans ψ,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => by
            have h1 := (Finset.mem_filter.mp hψ).2 (eD.symm u)
            have h2 := congrArg eD.symm (hconj (eD.symm u))
            simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h2
            change σ (ψ (eD.symm u)) = ψ (eD.symm (τ u))
            rwa [← h2]⟩,
          Function.Embedding.ext fun d => by simp⟩)
    rw [hbij, card_emb_realizing_blockPerm a σ, ← Finset.prod_mul_distrib]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, hwd.le.trans hw, rfl⟩)

lemma embSum_mem_cycSpan {X : Type*} [Fintype X] [DecidableEq X] {K : ℕ} :
    ∀ e w : ℕ, e ≤ K → ∀ p : PartInj w, pEdges p = e →
      (fun σ : Equiv.Perm X => embSum X p σ) ∈ cycSpan X K := by
  intro e; induction e using Nat.strong_induction_on with
  | _ e ihE =>
    intro w; induction w using Nat.strong_induction_on with
    | _ w ihW =>
      intro he p hp
      by_cases hw0 : w = 0
      · subst hw0
        have heq : (fun σ : Equiv.Perm X => embSum X p σ) =
            (fun σ : Equiv.Perm X => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial 0 : ℝ)) := by
          funext σ; unfold embSum; simp
        rw [heq]; exact Submodule.subset_span ⟨fun _ => 0, by simp [wdeg], rfl⟩
      -- Case 1: there exists an isolated vertex `u` (`p.fn u = none` and `∀ x, p.fn x ≠ some u`)
      by_cases hiso : ∃ u : Fin w, p.fn u = none ∧ ∀ x : Fin w, p.fn x ≠ some u
      · obtain ⟨u, hu_none, hu_nin⟩ := hiso
        cases w with
        | zero => omega
        | succ w' =>
          let p' : PartInj w' :=
            { fn := fun x => (p.fn (u.succAbove x)).bind fun v =>
                if hv : v = u then none else some (finPredNe u v hv)
              inj := fun x₁ x₂ v h₁ h₂ => by
                cases hp1 : p.fn (u.succAbove x₁) with
                | none => simp [hp1] at h₁
                | some v₁ =>
                  cases hp2 : p.fn (u.succAbove x₂) with
                  | none => simp [hp2] at h₂
                  | some v₂ =>
                    have hne1 : v₁ ≠ u := hu_nin _ ∘ (· ▸ hp1)
                    have hne2 : v₂ ≠ u := hu_nin _ ∘ (· ▸ hp2)
                    simp only [hp1, hp2, Option.bind_some, dif_neg hne1, dif_neg hne2, Option.some.injEq] at h₁ h₂
                    have hv12 : v₁ = v₂ := by
                      have := congrArg u.succAbove (h₁.trans h₂.symm)
                      rwa [succAbove_finPredNe u v₁ hne1, succAbove_finPredNe u v₂ hne2] at this
                    exact Fin.succAbove_right_injective (p.inj _ _ v₁ hp1 (hv12 ▸ hp2)) }
          have hpe : pEdges p' = e := by
            rw [← hp]; unfold pEdges
            refine Finset.card_bij (fun x _ => u.succAbove x)
              (fun x hx => by
                have := (Finset.mem_filter.mp hx).2
                cases hpx : p.fn (u.succAbove x) with
                | none => simp [p', hpx] at this
                | some _ => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpx]⟩)
              (fun _ _ _ _ h => Fin.succAbove_right_injective h)
              (fun y hy => by
                have hyn : y ≠ u := fun h => by
                  have := (Finset.mem_filter.mp hy).2; simp [h, hu_none] at this
                obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hyn
                refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                have := (Finset.mem_filter.mp hy).2
                cases hpx : p.fn (u.succAbove x) with
                | none => simp [hpx] at this
                | some v =>
                  have hvn : v ≠ u := hu_nin _ ∘ (· ▸ hpx)
                  simp [p', hpx, hvn])
          have hrel : (fun σ : Equiv.Perm X => embSum X p σ) =
              ((Fintype.card X - w' : ℕ) : ℝ) • (fun σ : Equiv.Perm X => embSum X p' σ) := by
            funext σ; simp only [Pi.smul_apply, smul_eq_mul]; unfold embSum
            let res (φ : Fin (w' + 1) ↪ X) : Fin w' ↪ X := ⟨fun x => φ (u.succAbove x), φ.injective.comp Fin.succAbove_right_injective⟩
            have hcond : ∀ φ : Fin (w' + 1) ↪ X,
                (∀ a b : Fin (w' + 1), p.fn a = some b → σ (φ a) = φ b) ↔
                (∀ x y : Fin w', p'.fn x = some y → σ (res φ x) = res φ y) := fun φ => by
              constructor
              · intro h x y hxy
                cases hpx : p.fn (u.succAbove x) with
                | none => simp [p', hpx] at hxy
                | some v =>
                  have hvn : v ≠ u := hu_nin _ ∘ (· ▸ hpx)
                  simp only [p', hpx, Option.bind_some, dif_neg hvn, Option.some.injEq] at hxy
                  subst hxy; simp only [res, Function.Embedding.coeFn_mk, succAbove_finPredNe u v hvn]
                  exact h _ _ hpx
              · intro h a b hab
                have han : a ≠ u := fun h' => by simp [h', hu_none] at hab
                have hbn : b ≠ u := hu_nin a ∘ (· ▸ hab)
                obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq han
                obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hbn
                have hxy : p'.fn x = some y := by
                  simp [p', hab, hbn, finPredNe_succAbove]
                exact h x y hxy
            rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
            -- Fiber over `res`: each valid `ψ : Fin w' ↪ X` has `|X| - w'` choices for `φ u ∉ range ψ`!
            have hfib : (Finset.univ.filter fun φ : Fin (w' + 1) ↪ X =>
                ∀ a b, p.fn a = some b → σ (φ a) = φ b).card =
                (Fintype.card X - w') * (Finset.univ.filter fun ψ : Fin w' ↪ X =>
                  ∀ x y, p'.fn x = some y → σ (ψ x) = ψ y).card := by
              rw [Finset.card_eq_sum_card_fiberwise (f := res)
                (s := Finset.univ.filter fun φ : Fin (w' + 1) ↪ X => ∀ a b, p.fn a = some b → σ (φ a) = φ b)
                (t := Finset.univ.filter fun ψ : Fin w' ↪ X => ∀ x y, p'.fn x = some y → σ (ψ x) = ψ y)
                (fun φ hφ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond φ).mp (Finset.mem_filter.mp hφ).2⟩)]
              have hconst : ∀ ψ ∈ Finset.univ.filter (fun ψ : Fin w' ↪ X => ∀ x y, p'.fn x = some y → σ (ψ x) = ψ y),
                  ((Finset.univ.filter fun φ : Fin (w' + 1) ↪ X => ∀ a b, p.fn a = some b → σ (φ a) = φ b).filter
                    fun φ => res φ = ψ).card = Fintype.card X - w' := fun ψ hψ => by
                have hS : (Finset.univ.image ψ)ᶜ.card = Fintype.card X - w' := by
                  rw [Finset.card_compl, Finset.card_image_of_injective _ ψ.injective, Finset.card_univ, Fintype.card_fin]
                rw [← hS]
                refine Finset.card_bij (fun φ _ => φ u)
                  (fun φ hφ => by
                    rw [Finset.mem_compl]; intro hm; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
                    have hres := (Finset.mem_filter.mp hφ).2
                    have : φ (u.succAbove x) = φ u := by
                      have := congrArg (fun f : Fin w' ↪ X => f x) hres; exact this.trans hx
                    exact Fin.succAbove_ne u x (φ.injective this))
                  (fun φ₁ hφ₁ φ₂ hφ₂ he => Function.Embedding.ext fun a => by
                    by_cases ha : a = u
                    · subst ha; exact he
                    · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq ha
                      have h1 := congrArg (fun f : Fin w' ↪ X => f x) (Finset.mem_filter.mp hφ₁).2
                      have h2 := congrArg (fun f : Fin w' ↪ X => f x) (Finset.mem_filter.mp hφ₂).2
                      exact h1.trans h2.symm)
                  (fun z hz => by
                    have hzn : ∀ x : Fin w', ψ x ≠ z := fun x hx =>
                      Finset.mem_compl.mp hz (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
                    let φ : Fin (w' + 1) ↪ X := ⟨fun a => if ha : a = u then z else ψ (finPredNe u a ha), fun a b hab => by
                      by_cases ha : a = u <;> by_cases hb : b = u
                      · rw [ha, hb]
                      · simp only [dif_pos ha, dif_neg hb] at hab; exact absurd hab.symm (hzn _)
                      · simp only [dif_neg ha, dif_pos hb] at hab; exact absurd hab (hzn _)
                      · simp only [dif_neg ha, dif_neg hb] at hab
                        have := congrArg u.succAbove (ψ.injective hab)
                        rwa [succAbove_finPredNe u a ha, succAbove_finPredNe u b hb] at this⟩
                    have hres : res φ = ψ := Function.Embedding.ext fun x => by
                      change (if h : u.succAbove x = u then z else ψ (finPredNe u (u.succAbove x) h)) = ψ x
                      rw [dif_neg (Fin.succAbove_ne u x), finPredNe_succAbove]
                    refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      (hcond φ).mpr (hres.symm ▸ (Finset.mem_filter.mp hψ).2)⟩, hres⟩,
                      by change (if h : u = u then z else _) = z; rw [dif_pos rfl]⟩)
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
            have hcast := congrArg (fun m : ℕ => (m : ℝ)) hfib
            simpa [Nat.cast_mul] using hcast
          rw [hrel]; exact Submodule.smul_mem _ _ (ihW w' (Nat.lt_succ_self w') he p' hpe)
      -- Case 2: there exists a sink `v` (`p.fn v = none`), with predecessor `u` (`p.fn u = some v`)
      by_cases hsink : ∃ v : Fin w, p.fn v = none
      · obtain ⟨v, hv_none⟩ := hsink
        have ⟨u, hu_eq⟩ : ∃ u : Fin w, p.fn u = some v := by
          by_contra h; push Not at h; exact hiso ⟨v, hv_none, h⟩
        have huv : u ≠ v := fun h => by subst h; simp [hv_none] at hu_eq
        cases w with
        | zero => omega
        | succ w' =>
          obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq huv
          let p' : PartInj w' :=
            { fn := fun x => if x = u' then none else
                (p.fn (v.succAbove x)).bind fun y =>
                  if hy : y = v then none else some (finPredNe v y hy)
              inj := fun x₁ x₂ y h₁ h₂ => by
                have hx1 : x₁ ≠ u' := fun h => by simp [h] at h₁
                have hx2 : x₂ ≠ u' := fun h => by simp [h] at h₂
                simp only [if_neg hx1, if_neg hx2] at h₁ h₂
                cases hp1 : p.fn (v.succAbove x₁) with
                | none => simp [hp1] at h₁
                | some y₁ =>
                  cases hp2 : p.fn (v.succAbove x₂) with
                  | none => simp [hp2] at h₂
                  | some y₂ =>
                    have hne1 : y₁ ≠ v := fun h => by simp [hp1, h] at h₁
                    have hne2 : y₂ ≠ v := fun h => by simp [hp2, h] at h₂
                    simp only [hp1, hp2, Option.bind_some, dif_neg hne1, dif_neg hne2, Option.some.injEq] at h₁ h₂
                    have hy12 : y₁ = y₂ := by
                      have := congrArg v.succAbove (h₁.trans h₂.symm)
                      rwa [succAbove_finPredNe v y₁ hne1, succAbove_finPredNe v y₂ hne2] at this
                    exact Fin.succAbove_right_injective (p.inj _ _ y₁ hp1 (hy12 ▸ hp2)) }
          let srcs : Finset (Fin w') := Finset.univ.filter fun z : Fin w' => ∀ x : Fin w', p'.fn x ≠ some z
          let p'' (z : Fin w') (hz : z ∈ srcs) : PartInj w' :=
            { fn := fun x => if x = u' then some z else p'.fn x
              inj := fun x₁ x₂ y h₁ h₂ => by
                by_cases hx1 : x₁ = u' <;> by_cases hx2 : x₂ = u'
                · rw [hx1, hx2]
                · simp only [if_pos hx1, if_neg hx2, Option.some.injEq] at h₁ h₂
                  exact absurd (h₁ ▸ h₂) ((Finset.mem_filter.mp hz).2 x₂)
                · simp only [if_neg hx1, if_pos hx2, Option.some.injEq] at h₁ h₂
                  exact absurd (h₂ ▸ h₁) ((Finset.mem_filter.mp hz).2 x₁)
                · simp only [if_neg hx1, if_neg hx2] at h₁ h₂; exact p'.inj x₁ x₂ y h₁ h₂ }
          have hpe' : pEdges p' = e - 1 := by
            have hbi : pEdges p' + 1 = pEdges p := by
              unfold pEdges
              have hmap : (Finset.univ.filter fun x : Fin w' => (p'.fn x).isSome).card =
                  ((Finset.univ.filter fun a : Fin (w' + 1) => (p.fn a).isSome).erase u).card :=
                Finset.card_bij (fun x _ => v.succAbove x)
                  (fun x hx => by
                    have h1 := (Finset.mem_filter.mp hx).2
                    have hxu : x ≠ u' := fun h => by simp [p', h] at h1
                    simp only [p', if_neg hxu] at h1
                    cases hpx : p.fn (v.succAbove x) with
                    | none => simp [hpx] at h1
                    | some y =>
                      exact Finset.mem_erase.mpr ⟨fun h => hxu (Fin.succAbove_right_injective (h.trans hu'.symm)),
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpx]⟩⟩)
                  (fun _ _ _ _ h => Fin.succAbove_right_injective h)
                  (fun a ha => by
                    have hau : a ≠ u := (Finset.mem_erase.mp ha).1
                    have hsa := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
                    have hav : a ≠ v := fun h => by simp [h, hv_none] at hsa
                    obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hav
                    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                    have hxu : x ≠ u' := fun h => hau (by rw [h, hu'])
                    cases hpx : p.fn (v.succAbove x) with
                    | none => simp [hpx] at hsa
                    | some y =>
                      have hyv : y ≠ v := fun h => hau (p.inj _ _ v (h ▸ hpx) hu_eq)
                      simp [p', hxu, hpx, hyv])
              rw [hmap, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu_eq]⟩)]
            omega
          have hpe'' : ∀ z (hz : z ∈ srcs), pEdges (p'' z hz) = e := fun z hz => by
            unfold pEdges
            have hu'_none : p'.fn u' = none := by simp [p']
            have hbi : (Finset.univ.filter fun x : Fin w' => ((p'' z hz).fn x).isSome) =
                insert u' (Finset.univ.filter fun x : Fin w' => (p'.fn x).isSome) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, p'']
              by_cases hx : x = u' <;> simp [hx]
            rw [hbi, Finset.card_insert_of_notMem (by simp [hu'_none])]
            change pEdges p' + 1 = e
            have hpos : 0 < e := by
              rw [← hp]; exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu_eq]⟩⟩
            omega
          have hrel : (fun σ : Equiv.Perm X => embSum X p σ) =
              (fun σ => embSum X p' σ) - ∑ z ∈ srcs.attach, (fun σ => embSum X (p'' z.1 z.2) σ) := by
            funext σ; simp only [Pi.sub_apply, Finset.sum_apply]; unfold embSum
            let S_good (ψ : Fin w' ↪ X) : Prop := ∀ x y : Fin w', p'.fn x = some y → σ (ψ x) = ψ y
            have hbij_p : (∑ φ : Fin (w' + 1) ↪ X, if ∀ a b, p.fn a = some b → σ (φ a) = φ b then (1 : ℝ) else 0) =
                ∑ ψ : Fin w' ↪ X, if S_good ψ ∧ ∀ z : Fin w', σ (ψ u') ≠ ψ z then (1 : ℝ) else 0 := by
              simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              exact congrArg (fun m : ℕ => (m : ℝ)) <| Finset.card_bij
                (fun φ _ => ⟨fun x => φ (v.succAbove x), φ.injective.comp Fin.succAbove_right_injective⟩)
                (fun φ hφ => by
                  have hc := (Finset.mem_filter.mp hφ).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x y hxy => ?_, fun z he => ?_⟩
                  · have hxu : x ≠ u' := fun h => by simp [p', h] at hxy
                    simp only [p', if_neg hxu] at hxy
                    cases hpx : p.fn (v.succAbove x) with
                    | none => simp [hpx] at hxy
                    | some w0 =>
                      have hwn : w0 ≠ v := fun h => by simp [hpx, h] at hxy
                      simp only [hpx, Option.bind_some, dif_neg hwn, Option.some.injEq] at hxy
                      subst hxy; simpa [succAbove_finPredNe v w0 hwn] using hc _ _ hpx
                  · have h1 := hc u v hu_eq; rw [← hu'] at h1
                    exact Fin.succAbove_ne v z (φ.injective (he.symm.trans h1)))
                (fun φ₁ hφ₁ φ₂ hφ₂ he => Function.Embedding.ext fun a => by
                  by_cases ha : a = v
                  · subst ha
                    have h1 := (Finset.mem_filter.mp hφ₁).2 u a hu_eq
                    have h2 := (Finset.mem_filter.mp hφ₂).2 u a hu_eq
                    rw [← h1, ← h2, ← hu']
                    exact congrArg σ (congrArg (fun f : Fin w' ↪ X => f u') he)
                  · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq ha
                    exact congrArg (fun f : Fin w' ↪ X => f x) he)
                (fun ψ hψ => by
                  have ⟨hgood, hne⟩ := (Finset.mem_filter.mp hψ).2
                  let φ : Fin (w' + 1) ↪ X := ⟨fun a => if ha : a = v then σ (ψ u') else ψ (finPredNe v a ha), fun a b hab => by
                    by_cases ha : a = v <;> by_cases hb : b = v
                    · rw [ha, hb]
                    · simp only [dif_pos ha, dif_neg hb] at hab; exact absurd hab (hne _)
                    · simp only [dif_neg ha, dif_pos hb] at hab; exact absurd hab.symm (hne _)
                    · simp only [dif_neg ha, dif_neg hb] at hab
                      have := congrArg v.succAbove (ψ.injective hab)
                      rwa [succAbove_finPredNe v a ha, succAbove_finPredNe v b hb] at this⟩
                  refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩,
                    Function.Embedding.ext fun x => by change (if h : v.succAbove x = v then _ else _) = _; rw [dif_neg (Fin.succAbove_ne v x), finPredNe_succAbove]⟩
                  by_cases hau : a = u
                  · subst hau; have hbv : b = v := Option.some.inj (hab.symm.trans hu_eq); subst hbv
                    rw [← hu']
                    change σ (if h : b.succAbove u' = b then σ (ψ u') else ψ (finPredNe b (b.succAbove u') h)) =
                      (if h : b = b then σ (ψ u') else _)
                    rw [dif_neg (Fin.succAbove_ne b u'), dif_pos rfl, finPredNe_succAbove]
                  · have hav : a ≠ v := fun h => by simp [h, hv_none] at hab
                    have hbv : b ≠ v := fun h => hau (p.inj _ _ v (h ▸ hab) hu_eq)
                    obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hav
                    obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hbv
                    have hxu : x ≠ u' := fun h => hau (by rw [h, hu'])
                    have hxy : p'.fn x = some y := by simp [p', hxu, hab, hbv, finPredNe_succAbove]
                    change σ (if h : v.succAbove x = v then σ (ψ u') else ψ (finPredNe v (v.succAbove x) h)) =
                      (if h : v.succAbove y = v then σ (ψ u') else ψ (finPredNe v (v.succAbove y) h))
                    rw [dif_neg (Fin.succAbove_ne v x), dif_neg (Fin.succAbove_ne v y),
                      finPredNe_succAbove, finPredNe_succAbove]
                    exact hgood x y hxy)
            rw [hbij_p]
            have hpt : ∀ ψ : Fin w' ↪ X,
                (if S_good ψ ∧ ∀ z : Fin w', σ (ψ u') ≠ ψ z then (1 : ℝ) else 0) =
                (if S_good ψ then (1 : ℝ) else 0) -
                  ∑ z ∈ srcs.attach, if ∀ x y : Fin w', (p'' z.1 z.2).fn x = some y → σ (ψ x) = ψ y then (1 : ℝ) else 0 := by
              intro ψ
              by_cases hg : S_good ψ
              · rw [if_pos hg]
                by_cases hall : ∀ z : Fin w', σ (ψ u') ≠ ψ z
                · rw [if_pos ⟨hg, hall⟩]
                  have h0 : ∑ z ∈ srcs.attach, (if ∀ x y, (p'' z.1 z.2).fn x = some y → σ (ψ x) = ψ y then (1 : ℝ) else 0) = 0 :=
                    Finset.sum_eq_zero fun z _ => if_neg fun hc => hall z.1 (hc u' z.1 (by simp [p'']))
                  linarith
                · push Not at hall; obtain ⟨z0, hz0⟩ := hall
                  rw [if_neg (fun h => h.2 z0 hz0)]
                  have hz0_src : z0 ∈ srcs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by
                    have := hg x z0 hx; rw [← hz0] at this
                    have hxu : x = u' := ψ.injective (σ.injective this)
                    simp [p', hxu] at hx⟩
                  rw [Finset.sum_eq_single ⟨z0, hz0_src⟩]
                  · rw [if_pos fun x y hxy => by
                      by_cases hx : x = u'
                      · simp only [p'', if_pos hx, Option.some.injEq] at hxy; subst hx; subst hxy; exact hz0
                      · simp only [p'', if_neg hx] at hxy; exact hg x y hxy]; ring
                  · intro z _ hne
                    exact if_neg fun hc => hne (Subtype.ext (ψ.injective ((hc u' z.1 (by simp [p''])).symm.trans hz0)))
                  · intro h; exact absurd (Finset.mem_attach srcs ⟨z0, hz0_src⟩) h
              · rw [if_neg (fun h => hg h.1), if_neg hg]
                have h0 : ∑ z ∈ srcs.attach, (if ∀ x y, (p'' z.1 z.2).fn x = some y → σ (ψ x) = ψ y then (1 : ℝ) else 0) = 0 :=
                  Finset.sum_eq_zero fun z _ => if_neg fun hc => hg fun x y hxy => by
                    have hxu : x ≠ u' := fun h => by simp [p', h] at hxy
                    exact hc x y (by simp [p'', if_neg hxu, hxy])
                linarith
            simp_rw [hpt, Finset.sum_sub_distrib]; rw [Finset.sum_comm]
          rw [hrel]
          refine Submodule.sub_mem _ (ihE (e - 1) ?_ w' (by omega) p' hpe') (Submodule.sum_mem _ fun z _ =>
            ihW w' (Nat.lt_succ_self w') he (p'' z.1 z.2) (hpe'' z.1 z.2))
          have hpos : 0 < e := by
            rw [← hp]; exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu_eq]⟩⟩
          omega
      -- Case 3: every vertex has `p.fn v = some y`, so `p` is a total injection = permutation `τ : Perm (Fin w)` with `w = e ≤ K`!
      push Not at hsink
      let τf (v : Fin w) : Fin w := Option.get _ (Option.isSome_iff_ne_none.mpr (hsink v))
      have hτf : ∀ v : Fin w, p.fn v = some (τf v) := fun v => (Option.some_get _).symm
      let τ : Equiv.Perm (Fin w) := Equiv.ofBijective τf
        ((Fintype.bijective_iff_injective_and_card τf).mpr ⟨fun u₁ u₂ h => p.inj u₁ u₂ _ (hτf u₁) (h ▸ hτf u₂), rfl⟩)
      have hw_eq : w = e := by
        rw [← hp]; unfold pEdges
        have : (Finset.univ.filter fun u : Fin w => (p.fn u).isSome) = Finset.univ :=
          Finset.filter_eq_self.mpr fun u _ => Option.isSome_iff_ne_none.mpr (hsink u)
        rw [this, Finset.card_univ, Fintype.card_fin]
      have heq : (fun σ : Equiv.Perm X => embSum X p σ) =
          (fun σ : Equiv.Perm X => ∑ φ : Fin w ↪ X, if ∀ u : Fin w, σ (φ u) = φ (τ u) then (1 : ℝ) else 0) := by
        funext σ; unfold embSum; refine Finset.sum_congr rfl fun φ _ => ?_
        have hiff : (∀ u v : Fin w, p.fn u = some v → σ (φ u) = φ v) ↔ (∀ u : Fin w, σ (φ u) = φ (τ u)) :=
          ⟨fun h u => h u (τf u) (hτf u), fun h u v huv => by
            have : v = τf u := Option.some.inj (huv.symm.trans (hτf u)); subst this; exact h u⟩
        rw [if_congr hiff rfl rfl]
      rw [heq]; exact embSum_perm_mem_cycSpan (hw_eq ▸ he) τ

/-- Every `f ∈ VPerm l K` has conjugation average inside `cycSpan (Torus l) K`. -/
theorem symmAvg_mem_cycSpan_of_mem_VPerm {l K : ℕ}
    {f : Equiv.Perm (Torus l) → ℝ} (hf : f ∈ VPerm l K) :
    symmAvg f ∈ cycSpan (Torus l) K := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, hdep⟩ := hg
    -- Decompose `g` over restricted injections `y : ↥S ↪ Torus l`!
    let ind (y : ↥S ↪ Torus l) (π : Equiv.Perm (Torus l)) : ℝ :=
      if ∀ x : ↥S, π x.1 = y x then 1 else 0
    have hcoeff : ∀ y : ↥S ↪ Torus l, ∃ c : ℝ,
        ∀ π : Equiv.Perm (Torus l), (∀ x : ↥S, π x.1 = y x) → g π = c := fun y => by
      by_cases h : ∃ π : Equiv.Perm (Torus l), ∀ x : ↥S, π x.1 = y x
      · obtain ⟨π0, hπ0⟩ := h
        exact ⟨g π0, fun π hπ => hdep π π0 fun x hx => (hπ ⟨x, hx⟩).trans (hπ0 ⟨x, hx⟩).symm⟩
      · exact ⟨0, fun π hπ => absurd ⟨π, hπ⟩ h⟩
    let c (y : ↥S ↪ Torus l) : ℝ := Classical.choose (hcoeff y)
    have hc : ∀ (y : ↥S ↪ Torus l) (π : Equiv.Perm (Torus l)), (∀ x : ↥S, π x.1 = y x) → g π = c y :=
      fun y => Classical.choose_spec (hcoeff y)
    have hg_eq : g = ∑ y : ↥S ↪ Torus l, c y • ind y := by
      funext π; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind]
      let y0 : ↥S ↪ Torus l := ⟨fun x => π x.1, fun a b h => Subtype.ext (π.injective h)⟩
      rw [Finset.sum_eq_single y0]
      · have hy0 : ∀ x : ↥S, π x.1 = y0 x := fun _ => rfl
        rw [if_pos hy0, mul_one]; exact hc y0 π hy0
      · intro y _ hne; rw [if_neg fun h => hne (Function.Embedding.ext fun x => (h x).symm), mul_zero]
      · intro h; simp at h
    have hs_eq : symmAvg g = ∑ y : ↥S ↪ Torus l, c y • symmAvg (ind y) := by
      funext σ; rw [hg_eq]; unfold symmAvg
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, mul_div_assoc]
    rw [hs_eq]; refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
    let W : Finset (Torus l) := S ∪ Finset.univ.image y
    let w := W.card
    let eW : Fin w ≃ ↥W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
    let p : PartInj w :=
      { fn := fun i => if hi : (eW i).1 ∈ S then
          some (eW.symm ⟨y ⟨(eW i).1, hi⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ _))⟩)
          else none
        inj := fun i₁ i₂ j h₁ h₂ => by
          by_cases h1 : (eW i₁).1 ∈ S <;> by_cases h2 : (eW i₂).1 ∈ S
          · simp only [dif_pos h1, dif_pos h2, Option.some.injEq] at h₁ h₂
            have hy : y ⟨(eW i₁).1, h1⟩ = y ⟨(eW i₂).1, h2⟩ :=
              congrArg (Subtype.val : ↥W → Torus l) (eW.symm.injective (h₁.trans h₂.symm))
            have hst : (⟨(eW i₁).1, h1⟩ : ↥S) = ⟨(eW i₂).1, h2⟩ := y.injective hy
            exact eW.injective (Subtype.ext (congrArg (Subtype.val : ↥S → Torus l) hst))
          · simp [dif_neg h2] at h₂
          · simp [dif_neg h1] at h₁
          · simp [dif_neg h1] at h₁ }
    have hpe : pEdges p ≤ K := by
      unfold pEdges
      have hcard : (Finset.univ.filter fun i : Fin w => (p.fn i).isSome).card = S.card :=
        Finset.card_bij (fun i _ => (eW i).1)
          (fun i hi => by
            have := (Finset.mem_filter.mp hi).2
            by_contra hn; simp [p, dif_neg hn] at this)
          (fun _ _ _ _ h => eW.injective (Subtype.ext h))
          (fun x hx => ⟨eW.symm ⟨x, Finset.mem_union_left _ hx⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p, hx]⟩, by simp⟩)
      omega
    have hind_eq : symmAvg (ind y) =
        (((Fintype.card (Torus l) - w).factorial : ℝ) / ((Fintype.card (Torus l)).factorial : ℝ)) •
          (fun σ => embSum (Torus l) p σ) := by
      funext σ; simp only [Pi.smul_apply, smul_eq_mul]; unfold symmAvg ind embSum
      simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfib : (Finset.univ.filter fun τ : Equiv.Perm (Torus l) => ∀ x : ↥S, (τ * σ * τ⁻¹) x.1 = y x).card =
          (Fintype.card (Torus l) - w).factorial *
          (Finset.univ.filter fun φ : Fin w ↪ Torus l => ∀ i j : Fin w, p.fn i = some j → σ (φ i) = φ j).card := by
        let res (τ : Equiv.Perm (Torus l)) : Fin w ↪ Torus l :=
          ⟨fun i => τ⁻¹ (eW i).1, fun a b h => eW.injective (Subtype.ext (τ⁻¹.injective h))⟩
        have hiff : ∀ τ : Equiv.Perm (Torus l),
            (∀ x : ↥S, (τ * σ * τ⁻¹) x.1 = y x) ↔ (∀ i j : Fin w, p.fn i = some j → σ (res τ i) = res τ j) := fun τ => by
          constructor
          · intro h i j hij
            by_cases hi : (eW i).1 ∈ S
            · simp only [p, dif_pos hi, Option.some.injEq] at hij; subst hij
              have h1 : τ (σ (τ⁻¹ (eW i).1)) = y ⟨(eW i).1, hi⟩ := by
                simpa [Equiv.Perm.mul_apply] using h ⟨(eW i).1, hi⟩
              exact τ.injective (by simpa [res, Equiv.apply_symm_apply] using h1)
            · simp [p, dif_neg hi] at hij
          · intro h ⟨x, hx⟩
            let i := eW.symm ⟨x, Finset.mem_union_left _ hx⟩
            let j := eW.symm ⟨y ⟨x, hx⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ _))⟩
            have hpij : p.fn i = some j := by simp [p, i, j, hx]
            have := congrArg τ (h i j hpij)
            simpa [res, i, j, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using this
        rw [Finset.card_eq_sum_card_fiberwise (f := res)
          (s := Finset.univ.filter fun τ : Equiv.Perm (Torus l) => ∀ x : ↥S, (τ * σ * τ⁻¹) x.1 = y x)
          (t := Finset.univ.filter fun φ : Fin w ↪ Torus l => ∀ i j : Fin w, p.fn i = some j → σ (φ i) = φ j)
          (fun τ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff τ).mp (Finset.mem_filter.mp hτ).2⟩)]
        have hconst : ∀ φ ∈ Finset.univ.filter (fun φ : Fin w ↪ Torus l => ∀ i j, p.fn i = some j → σ (φ i) = φ j),
            ((Finset.univ.filter fun τ : Equiv.Perm (Torus l) => ∀ x : ↥S, (τ * σ * τ⁻¹) x.1 = y x).filter
              fun τ => res τ = φ).card = (Fintype.card (Torus l) - w).factorial := fun φ hφ => by
          have hcard_c : Fintype.card ↥(Wᶜ) = Fintype.card (Torus l) - w := by
            rw [Fintype.card_coe, Finset.card_compl]
          have hcard_r : Fintype.card ↥((Finset.univ.image φ)ᶜ) = Fintype.card (Torus l) - w := by
            rw [Fintype.card_coe, Finset.card_compl, Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]
          let e1 : Fin (Fintype.card (Torus l) - w) ≃ ↥(Wᶜ) := (Fintype.equivFinOfCardEq hcard_c).symm
          let e2 : Fin (Fintype.card (Torus l) - w) ≃ ↥((Finset.univ.image φ)ᶜ) := (Fintype.equivFinOfCardEq hcard_r).symm
          have hp_card : (Fintype.card (Torus l) - w).factorial =
              Fintype.card (Equiv.Perm (Fin (Fintype.card (Torus l) - w))) := by
            rw [Fintype.card_perm, Fintype.card_fin]
          rw [hp_card, ← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun ⟨τ, hτ⟩ =>
                let f (a : Fin (Fintype.card (Torus l) - w)) : Fin (Fintype.card (Torus l) - w) :=
                  e2.symm ⟨τ⁻¹ (e1 a).1, Finset.mem_compl.mpr fun hm => by
                    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
                    have hres := (Finset.mem_filter.mp hτ).2
                    have he : τ⁻¹ (eW i).1 = τ⁻¹ (e1 a).1 := by
                      have := congrArg (fun g : Fin w ↪ Torus l => g i) hres; exact this.trans hi
                    exact Finset.mem_compl.mp (e1 a).2 (τ⁻¹.injective he ▸ (eW i).2)⟩
                Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
                  ⟨fun _ _ h => e1.injective (Subtype.ext (τ⁻¹.injective (congrArg Subtype.val (e2.symm.injective h)))), rfl⟩)
              invFun := fun ρ =>
                let inv_fn (z : Torus l) : Torus l :=
                  if hz : z ∈ W then φ (eW.symm ⟨z, hz⟩) else (e2 (ρ (e1.symm ⟨z, Finset.mem_compl.mpr hz⟩))).1
                let τinv : Equiv.Perm (Torus l) := Equiv.ofBijective inv_fn
                  ((Fintype.bijective_iff_injective_and_card inv_fn).mpr ⟨fun a b hab => by
                    by_cases ha : a ∈ W <;> by_cases hb : b ∈ W
                    · simp only [inv_fn, dif_pos ha, dif_pos hb] at hab
                      exact congrArg Subtype.val (eW.symm.injective (φ.injective hab))
                    · simp only [inv_fn, dif_pos ha, dif_neg hb] at hab
                      exact absurd (Finset.mem_image_of_mem φ (Finset.mem_univ _)) (hab ▸ Finset.mem_compl.mp (e2 _).2)
                    · simp only [inv_fn, dif_neg ha, dif_pos hb] at hab
                      exact absurd (Finset.mem_image_of_mem φ (Finset.mem_univ _)) (hab.symm ▸ Finset.mem_compl.mp (e2 _).2)
                    · simp only [inv_fn, dif_neg ha, dif_neg hb] at hab
                      exact congrArg Subtype.val (e1.symm.injective (ρ.injective (e2.injective (Subtype.ext hab)))), rfl⟩)
                let τ : Equiv.Perm (Torus l) := τinv⁻¹
                have hres : res τ = φ := Function.Embedding.ext fun i => by
                  change inv_fn (eW i).1 = φ i; simp [inv_fn, (eW i).2]
                ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (hiff τ).mpr (hres.symm ▸ (Finset.mem_filter.mp hφ).2)⟩, hres⟩⟩
              left_inv := fun ⟨τ, hτ⟩ => Subtype.ext (by
                have hres := (Finset.mem_filter.mp hτ).2
                apply inv_injective; refine Equiv.ext fun z => ?_
                change (if hz : z ∈ W then φ (eW.symm ⟨z, hz⟩) else _) = τ⁻¹ z
                by_cases hz : z ∈ W
                · rw [dif_pos hz]; have := congrArg (fun g : Fin w ↪ Torus l => g (eW.symm ⟨z, hz⟩)) hres
                  simpa [res] using this.symm
                · rw [dif_neg hz]; simp [Equiv.apply_symm_apply])
              right_inv := fun ρ => Equiv.ext fun a => by
                apply e2.injective; apply Subtype.ext
                have hnm : (e1 a).1 ∉ W := Finset.mem_compl.mp (e1 a).2
                simp [hnm, Equiv.symm_apply_apply] }
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      have hcast := congrArg (fun m : ℕ => (m : ℝ)) hfib
      rw [hcast, Nat.cast_mul]; ring
    rw [hind_eq]
    exact Submodule.smul_mem _ _ (embSum_mem_cycSpan (pEdges p) w hpe p rfl)
  | zero =>
    have : symmAvg (0 : Equiv.Perm (Torus l) → ℝ) = 0 := by funext σ; simp [symmAvg]
    rw [this]; exact Submodule.zero_mem _
  | add f₁ f₂ _ _ ih1 ih2 =>
    have : symmAvg (f₁ + f₂) = symmAvg f₁ + symmAvg f₂ := by
      funext σ; simp [symmAvg, Finset.sum_add_distrib, add_div]
    rw [this]; exact Submodule.add_mem _ ih1 ih2
  | smul c f _ ih =>
    have : symmAvg (c • f) = c • symmAvg f := by
      funext σ; simp [symmAvg, ← Finset.mul_sum, mul_div_assoc]
    rw [this]; exact Submodule.smul_mem _ c ih

/-- `Q_q`-Gram matrix of the Charlier basis `{charlierK a | a ∈ MIdx K}`. -/
def charlierGram (l K q : ℕ) : Matrix (↥(MIdx K)) (↥(MIdx K)) ℝ :=
  fun a b => ewensE q (fun σ : Equiv.Perm (Torus l) => charlierK (fun i => (a.1 i).1) σ * charlierK (fun i => (b.1 i).1) σ)

/-- Limiting `Q_1`-Gram matrix (diagonal, strictly positive!). -/
def charlierDiag (K : ℕ) : Matrix (↥(MIdx K)) (↥(MIdx K)) ℝ :=
  Matrix.diagonal fun a => ∏ i : Fin K, ((a.1 i).1.factorial : ℝ) / ((i.1 + 1 : ℕ) : ℝ) ^ (a.1 i).1

lemma charlierDiag_isUnit_det (K : ℕ) : IsUnit (charlierDiag K).det := by
  unfold charlierDiag; rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ =>
    Finset.prod_ne_zero_iff.mpr fun i _ => by positivity)

lemma tendsto_charlierGram_one (K : ℕ) :
    ∀ a b : ↥(MIdx K), Tendsto (fun l : ℕ => charlierGram l K 1 a b) atTop (nhds (charlierDiag K a b)) := by
  intro a b
  have h := tendsto_ewensE_charlierK_mul_one (fun i => (a.1 i).1) (fun i => (b.1 i).1)
  have hlim : (if (fun i : Fin K => (a.1 i).1) = (fun i : Fin K => (b.1 i).1)
      then ∏ i : Fin K, ((a.1 i).1.factorial : ℝ) / ((i.1 + 1 : ℕ) : ℝ) ^ (a.1 i).1 else 0) =
      charlierDiag K a b := by
    unfold charlierDiag Matrix.diagonal
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (fun h => hab (Subtype.ext (funext fun i => Fin.ext (congrFun h i))))]
      change 0 = if a = b then _ else 0
      rw [if_neg hab]
  rwa [hlim] at h

/-- Explicit `Q_1`-orthogonal projection onto `cycSpan (Torus l) K`. -/
def projK (l K : ℕ) (f : Equiv.Perm (Torus l) → ℝ) (σ : Equiv.Perm (Torus l)) : ℝ :=
  let b : ↥(MIdx K) → ℝ := fun a => ewensE 1 (fun π => f π * charlierK (fun i => (a.1 i).1) π)
  let c : ↥(MIdx K) → ℝ := (charlierGram l K 1)⁻¹.mulVec b
  ∑ a : ↥(MIdx K), c a * charlierK (fun i => (a.1 i).1) σ

lemma projK_eq_self_of_mem_cycSpan {l K : ℕ} (hdet : IsUnit (charlierGram l K 1).det)
    {f : Equiv.Perm (Torus l) → ℝ} (hf : f ∈ cycSpan (Torus l) K) :
    projK l K f = f := by
  rw [cycSpan_eq_charlierSpan] at hf
  have hspan : ∃ d : ↥(MIdx K) → ℝ, f = fun σ => ∑ a : ↥(MIdx K), d a * charlierK (fun i => (a.1 i).1) σ := by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨a0, ha0, rfl⟩ := hg
      refine ⟨fun a => if a = ⟨a0, ha0⟩ then 1 else 0, funext fun σ => ?_⟩
      simp
    | zero => exact ⟨0, funext fun _ => by simp⟩
    | add _ _ _ _ ih1 ih2 =>
      obtain ⟨d1, hd1⟩ := ih1; obtain ⟨d2, hd2⟩ := ih2
      exact ⟨d1 + d2, funext fun σ => by simp [hd1, hd2, add_mul, Finset.sum_add_distrib]⟩
    | smul c _ _ ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨c • d, funext fun σ => by simp [hd, Finset.mul_sum, mul_assoc]⟩
  obtain ⟨d, rfl⟩ := hspan
  have hb : (fun a : ↥(MIdx K) => ewensE 1 (fun π : Equiv.Perm (Torus l) =>
      (∑ a' : ↥(MIdx K), d a' * charlierK (fun i => (a'.1 i).1) π) * charlierK (fun i => (a.1 i).1) π)) =
      (charlierGram l K 1).mulVec d := by
    funext a; unfold ewensE Matrix.mulVec dotProduct charlierGram
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have hmul : ∑ π : Equiv.Perm (Torus l),
        ewensWt 1 π * (d a' * charlierK (fun i => (a'.1 i).1) π * charlierK (fun i => (a.1 i).1) π) =
        d a' * ∑ π : Equiv.Perm (Torus l),
          ewensWt 1 π * (charlierK (fun i => (a.1 i).1) π * charlierK (fun i => (a'.1 i).1) π) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun π _ => by ring
    rw [hmul, mul_div_assoc]; unfold ewensE; rw [mul_comm _ (d a')]
  funext σ; unfold projK
  change ∑ a : ↥(MIdx K), ((charlierGram l K 1)⁻¹.mulVec _) a * _ = _
  rw [hb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

lemma projK_eq_zero_of_ortho {l K : ℕ} {f : Equiv.Perm (Torus l) → ℝ}
    (hortho : ∀ g ∈ VPerm l K, ewensE 1 (fun π => f π * g π) = 0) :
    projK l K f = 0 := by
  have hsub : ∀ a : ↥(MIdx K), (fun π : Equiv.Perm (Torus l) => charlierK (fun i => (a.1 i).1) π) ∈ VPerm l K := by
    intro a
    have hmem : (fun π : Equiv.Perm (Torus l) => charlierK (fun i => (a.1 i).1) π) ∈ cycSpan (Torus l) K :=
      charlierK_mem_cycSpan (Finset.mem_filter.mp a.2).2
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨b, hb, rfl⟩
    let D := Σ i : Fin K, Fin (b i) × Fin (i.1 + 1)
    have hD_card : Fintype.card D = wdeg b := by
      unfold wdeg; simp [D, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, mul_comm]
    by_cases hle : wdeg b ≤ Fintype.card (Torus l)
    · have hfunc : (fun π : Equiv.Perm (Torus l) => ∏ i : Fin K, ((cycNum π (i.1 + 1)).descFactorial (b i) : ℝ)) =
          (∏ i : Fin K, (((i.1 + 1 : ℕ) : ℝ) ^ (b i))⁻¹) •
            ∑ φ : D ↪ Torus l, (fun π : Equiv.Perm (Torus l) =>
              if ∀ d : D, π (φ d) = φ (blockPerm b d) then (1 : ℝ) else 0) := by
        funext π; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [card_emb_realizing_blockPerm b π, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by field_simp [show ((i.1 + 1 : ℕ) : ℝ) ^ (b i) ≠ 0 by positivity]
      rw [hfunc]; refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun φ _ => Submodule.subset_span ?_)
      refine ⟨Finset.univ.image φ, ?_, fun π₁ π₂ he => by
        have hiff : (∀ d : D, π₁ (φ d) = φ (blockPerm b d)) ↔ (∀ d : D, π₂ (φ d) = φ (blockPerm b d)) :=
          ⟨fun h d => (he _ (Finset.mem_image_of_mem φ (Finset.mem_univ d))).symm.trans (h d),
           fun h d => (he _ (Finset.mem_image_of_mem φ (Finset.mem_univ d))).trans (h d)⟩
        dsimp only; rw [if_congr hiff rfl rfl]⟩
      rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, hD_card]; exact hb
    · have h0 : (fun π : Equiv.Perm (Torus l) => ∏ i : Fin K, ((cycNum π (i.1 + 1)).descFactorial (b i) : ℝ)) = 0 := by
        funext π; simp only [Pi.zero_apply]
        have ⟨i, hi⟩ : ∃ i : Fin K, cycNum π (i.1 + 1) < b i := by
          by_contra h; push Not at h
          have : wdeg b ≤ Fintype.card (Torus l) := by
            calc wdeg b ≤ ∑ i : Fin K, (i.1 + 1) * cycNum π (i.1 + 1) :=
                    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)
              _ = ∑ i : Fin K, (Finset.univ.filter fun x : Torus l => Function.minimalPeriod π x = i.1 + 1).card :=
                    Finset.sum_congr rfl fun i _ => mul_cycNum_eq_card π (Nat.succ_pos _)
              _ ≤ Fintype.card (Torus l) := by
                    rw [← Finset.card_biUnion]
                    · exact Finset.card_le_univ _
                    · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
                      have h1 := (Finset.mem_filter.mp hx1).2
                      have h2 := (Finset.mem_filter.mp hx2).2
                      exact hij (Fin.ext (by omega))
          exact hle this
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hi])
      rw [h0]; exact Submodule.zero_mem _
  funext σ; unfold projK
  have hb0 : (fun a : ↥(MIdx K) => ewensE 1 (fun π => f π * charlierK (fun i => (a.1 i).1) π)) = 0 :=
    funext fun a => hortho _ (hsub a)
  simp [hb0]

private lemma tendsto_finset_sum_cb {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ} {L : ι → ℝ}
    (hs : ∀ i ∈ s, Tendsto (g i) atTop (nhds (L i))) :
    Tendsto (fun l => ∑ i ∈ s, g i l) atTop (nhds (∑ i ∈ s, L i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hs a (Finset.mem_insert_self a s)).add (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))

private lemma tendsto_matrix_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ → Matrix ι ι ℝ} {M0 : Matrix ι ι ℝ} {v : ℕ → ι → ℝ} {v0 : ι → ℝ}
    (hdet : IsUnit M0.det)
    (hM : ∀ i j, Tendsto (fun l => M l i j) atTop (nhds (M0 i j)))
    (hv : ∀ j, Tendsto (fun l => v l j) atTop (nhds (v0 j))) :
    ∀ i, Tendsto (fun l => ((M l)⁻¹.mulVec (v l)) i) atTop (nhds ((M0⁻¹.mulVec v0) i)) := by
  have hGt : Tendsto M atTop (nhds M0) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => hM a b
  have hdt : Tendsto (fun l => (M l).det) atTop (nhds M0.det) :=
    (Continuous.tendsto continuous_id.matrix_det M0).comp hGt
  have hinv : Tendsto (fun l => (M l)⁻¹) atTop (nhds M0⁻¹) := by
    have hrew : ∀ A : Matrix ι ι ℝ, A⁻¹ = A.det⁻¹ • A.adjugate := fun A => by
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    simp_rw [hrew]
    exact (hdt.inv₀ (isUnit_iff_ne_zero.mp hdet)).smul
      ((Continuous.tendsto continuous_id.matrix_adjugate M0).comp hGt)
  intro i
  exact tendsto_finset_sum_cb Finset.univ fun j _ =>
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv i) j).mul (hv j))

/-- Finite-dimensional Gram convergence gives `‖projK f - charlierTrunc‖_{L²(Q_q)} → 0` for fixed `K`. -/
theorem tendsto_ewensE_projK_sub_charlierTrunc_sq {q K : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t)
    (f : (l : ℕ) → Equiv.Perm (Torus l) → ℝ)
    (hmom : ∀ a : ↥(MIdx K),
      Tendsto (fun l : ℕ => ewensE 1 (fun π : Equiv.Perm (Torus l) => f l π * charlierK (fun i => (a.1 i).1) π))
        atTop (nhds (∏ i : Fin K, ((htTheta t (i.1 + 1) - 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a.1 i).1))) :
    Tendsto (fun l : ℕ => ewensE q (fun σ : Equiv.Perm (Torus l) => (projK l K (f l) σ - charlierTrunc t K σ) ^ 2))
      atTop (nhds 0) := by
  let cStar : ↥(MIdx K) → ℝ :=
    fun a => ∏ i : Fin K, (htTheta t (i.1 + 1) - 1) ^ (a.1 i).1 / ((a.1 i).1.factorial : ℝ)
  let bStar : ↥(MIdx K) → ℝ :=
    fun a => ∏ i : Fin K, ((htTheta t (i.1 + 1) - 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a.1 i).1
  have hb_eq : (charlierDiag K).mulVec cStar = bStar := by
    funext a; simp only [Matrix.mulVec, dotProduct, charlierDiag, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, cStar, bStar, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hfac : ((a.1 i).1.factorial : ℝ) ≠ 0 := by positivity
    rw [div_pow]; field_simp [hfac]
  have hcStar : (charlierDiag K)⁻¹.mulVec bStar = cStar := by
    rw [← hb_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (charlierDiag_isUnit_det K), Matrix.one_mulVec]
  let cL (l : ℕ) (a : ↥(MIdx K)) : ℝ :=
    ((charlierGram l K 1)⁻¹.mulVec fun a' =>
      ewensE 1 (fun π => f l π * charlierK (fun i => (a'.1 i).1) π)) a
  have hc_tend : ∀ a : ↥(MIdx K), Tendsto (fun l : ℕ => cL l a) atTop (nhds (cStar a)) := fun a => by
    have h := tendsto_matrix_inv_mulVec (M := fun l => charlierGram l K 1) (M0 := charlierDiag K)
      (v := fun l a' => ewensE 1 (fun π => f l π * charlierK (fun i => (a'.1 i).1) π)) (v0 := bStar)
      (charlierDiag_isUnit_det K) (tendsto_charlierGram_one K) hmom a
    rwa [congrFun hcStar a] at h
  have hsq_eq : ∀ l : ℕ,
      ewensE q (fun σ : Equiv.Perm (Torus l) => (projK l K (f l) σ - charlierTrunc t K σ) ^ 2) =
      ∑ a : ↥(MIdx K), ∑ b : ↥(MIdx K),
        (cL l a - cStar a) * (cL l b - cStar b) * charlierGram l K q a b := by
    intro l
    have hdiff : ∀ σ : Equiv.Perm (Torus l),
        projK l K (f l) σ - charlierTrunc t K σ =
        ∑ a : ↥(MIdx K), (cL l a - cStar a) * charlierK (fun i => (a.1 i).1) σ := fun σ => by
      unfold projK charlierTrunc
      have hct : ∑ a ∈ (Finset.univ : Finset (Fin K → Fin (K + 1))).filter
          (fun a => wdeg (fun i => (a i).1) ≤ K),
          (∏ i : Fin K, (htTheta t (i.1 + 1) - 1) ^ (a i).1 / ((a i).1.factorial : ℝ)) *
            charlierK (fun i => (a i).1) σ =
          ∑ a : ↥(MIdx K), cStar a * charlierK (fun i => (a.1 i).1) σ :=
        (Finset.sum_coe_sort (MIdx K) (fun a =>
          (∏ i : Fin K, (htTheta t (i.1 + 1) - 1) ^ (a i).1 / ((a i).1.factorial : ℝ)) *
            charlierK (fun i => (a i).1) σ)).symm
      rw [hct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by dsimp [cL]; ring
    unfold ewensE charlierGram
    simp_rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun b _ => ?_
    have hmul : ∑ σ : Equiv.Perm (Torus l),
        ewensWt q σ * ((cL l a - cStar a) * charlierK (fun i => (a.1 i).1) σ *
          ((cL l b - cStar b) * charlierK (fun i => (b.1 i).1) σ)) =
        (cL l a - cStar a) * (cL l b - cStar b) *
          ∑ σ : Equiv.Perm (Torus l),
            ewensWt q σ * (charlierK (fun i => (a.1 i).1) σ * charlierK (fun i => (b.1 i).1) σ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
    rw [hmul, mul_div_assoc]; rfl
  refine (tendsto_congr hsq_eq).mpr ?_
  have h0 : ∑ a : ↥(MIdx K), ∑ b : ↥(MIdx K),
      (cStar a - cStar a) * (cStar b - cStar b) *
        ∏ i : Fin K, charlierPairLim q (i.1 + 1) (a.1 i).1 (b.1 i).1 = 0 := by simp
  rw [← h0]
  refine tendsto_finset_sum_cb Finset.univ fun a _ => tendsto_finset_sum_cb Finset.univ fun b _ => ?_
  exact (((hc_tend a).sub tendsto_const_nhds).mul ((hc_tend b).sub tendsto_const_nhds)).mul
    (tendsto_ewensE_charlierK_mul hq (fun i => (a.1 i).1) (fun i => (b.1 i).1))

end FerroWPD
