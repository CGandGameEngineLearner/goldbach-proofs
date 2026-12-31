import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.OrderBounds
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothSpatialWeightAndCollisions

/-!
# Green Kernel Two-Sided Bounds, Independent RW Increments, and Paley-Zygmund Lower Bounds

Establishes:
1. General independent-increment laws for the continuous-time simple symmetric random walk on `ℤ^d`,
   including Chapman-Kolmogorov and joint count-tuple factorization across pairwise disjoint intervals.
2. Weighted heat-kernel upper bound `kernel t z ≤ C_P * t^(-s) * (1 + radius z / √t)^(-P)`,
   Gaussian lower bound `kernel t z ≥ c₀ * t^(-s)` for `radius z ^ 2 ≤ t`, and sharp two-sided
   Green-function bounds `c_G * β^(-s) * J^(1-s) ≤ G x y ≤ C_G * β^(-s) * J^(1-s)` (plus `0 < G x y`).
3. The measurable forbidden same-slice self-collision event `forbiddenEvent d ⊆ ℕ × (ℚ → Fin d → ℤ)`,
   which has ZERO real path mass `M F = 0` for both `flag : Bool`.
4. Bridge Paley-Zygmund lower bound on `refM x y F` for every lap `j ≥ ⌈4 * J⌉₊`, yielding:
   - Optimal window lower bound `c * err ≤ H F / G x y` for `J ≤ D` (via `TothSpatialWeightAndCollisions`);
   - Far-distance failure `c ≤ H F / G x y` for `a * β^(d/4) ≤ R`.
-/

private theorem top_tsum_subtype {α : Type*} (s : Set α) (f : α → ℝ) :
    (∑' x : s, f x) = ∑' x, s.indicator f x := tsum_subtype s f

namespace TothOCW

open MeasureTheory Finset Filter Topology Real
open scoped Real BigOperators Classical

noncomputable section

/-! ## Section 1: Multi-Interval Independent Increments & Chapman-Kolmogorov -/

/-- Increment of the continuous-time RW on `(a, b]`, i.e., `rw 0 ξ b - rw 0 ξ a`. -/
def rwInc {d : ℕ} {Ξ : Type} (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ) (a b : ℝ) (ξ : Ξ) : Fin d → ℤ :=
  fun i => ((Nproc (i, true) b ξ - Nproc (i, true) a ξ : ℕ) : ℤ) -
           ((Nproc (i, false) b ξ - Nproc (i, false) a ξ : ℕ) : ℤ)

/-- Count tuple of directional jumps on `(a, b]`. -/
def dirCnt {d : ℕ} {Ξ : Type} (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ) (a b : ℝ) (ξ : Ξ) :
    (Fin d × Bool) → ℕ :=
  fun dir => Nproc dir b ξ - Nproc dir a ξ

/-- Algebraic increment from a count tuple. -/
def incOfCnt {d : ℕ} (k : (Fin d × Bool) → ℕ) : Fin d → ℤ :=
  fun i => (k (i, true) : ℤ) - (k (i, false) : ℤ)

lemma rwInc_eq_incOfCnt {d : ℕ} {Ξ : Type} (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (a b : ℝ) (ξ : Ξ) : rwInc Nproc a b ξ = incOfCnt (dirCnt Nproc a b ξ) := rfl

lemma rwInc_add {d : ℕ} {Ξ : Type} (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hMono : ∀ dir ξ, Monotone (fun t => Nproc dir t ξ))
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (ξ : Ξ) :
    rwInc Nproc a b ξ + rwInc Nproc b c ξ = rwInc Nproc a c ξ := by
  funext i
  simp only [Pi.add_apply, rwInc]
  have ht1 : Nproc (i, true) a ξ ≤ Nproc (i, true) b ξ := hMono (i, true) ξ hab
  have ht2 : Nproc (i, true) b ξ ≤ Nproc (i, true) c ξ := hMono (i, true) ξ hbc
  have hf1 : Nproc (i, false) a ξ ≤ Nproc (i, false) b ξ := hMono (i, false) ξ hab
  have hf2 : Nproc (i, false) b ξ ≤ Nproc (i, false) c ξ := hMono (i, false) ξ hbc
  omega

lemma rwInc_zero_eq_sub {d : ℕ} {Ξ : Type} (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hN0 : ∀ dir ξ, Nproc dir 0 ξ = 0) (x : Fin d → ℤ) (t : ℝ) (ξ : Ξ) :
    (fun i : Fin d => x i + (Nproc (i, true) t ξ : ℤ) - (Nproc (i, false) t ξ : ℤ)) =
      x + rwInc Nproc 0 t ξ := by
  funext i; simp only [Pi.add_apply, rwInc, hN0, Nat.sub_zero]; ring

lemma rw_sub_eq_rwInc {d : ℕ} {Ξ : Type} (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hMono : ∀ dir ξ, Monotone (fun t => Nproc dir t ξ))
    (x : Fin d → ℤ) {a b : ℝ} (hab : a ≤ b) (ξ : Ξ) :
    (fun i : Fin d => (x i + (Nproc (i, true) b ξ : ℤ) - (Nproc (i, false) b ξ : ℤ)) -
      (x i + (Nproc (i, true) a ξ : ℤ) - (Nproc (i, false) a ξ : ℤ))) = rwInc Nproc a b ξ := by
  funext i; simp only [rwInc]
  have ht : Nproc (i, true) a ξ ≤ Nproc (i, true) b ξ := hMono (i, true) ξ hab
  have hf : Nproc (i, false) a ξ ≤ Nproc (i, false) b ξ := hMono (i, false) ξ hab
  omega

lemma measurableSet_rwInc_eq {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ) (hNm : ∀ dir t, Measurable (Nproc dir t))
    (a b : ℝ) (v : Fin d → ℤ) :
    MeasurableSet {ξ | rwInc Nproc a b ξ = v} := by
  have heq : {ξ | rwInc Nproc a b ξ = v} =
      ⋂ i : Fin d, (fun ξ => ((Nproc (i, true) b ξ - Nproc (i, true) a ξ : ℕ) : ℤ) -
        ((Nproc (i, false) b ξ - Nproc (i, false) a ξ : ℕ) : ℤ)) ⁻¹' {v i} := by
    ext ξ; simp [rwInc, funext_iff]
  rw [heq]
  exact MeasurableSet.iInter (fun i =>
    ((measurable_from_top.comp ((hNm (i, true) b).sub (hNm (i, true) a))).sub
      (measurable_from_top.comp ((hNm (i, false) b).sub (hNm (i, false) a)))) (MeasurableSet.singleton _))

/-- Single-direction Poisson weight `e^{-t} t^k / k!`. -/
def poisP (t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-t) * t ^ k / (Nat.factorial k : ℝ)

lemma poisP_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ poisP t k := by
  unfold poisP; positivity

lemma summable_poisP (t : ℝ) : Summable (poisP t) := by
  have h := (Real.summable_pow_div_factorial t).mul_left (Real.exp (-t))
  exact h.congr (fun k => by unfold poisP; ring)

lemma tsum_poisP (t : ℝ) : ∑' k : ℕ, poisP t k = 1 := by
  have h : (fun k : ℕ => poisP t k) = fun k => Real.exp (-t) * (t ^ k / (Nat.factorial k : ℝ)) := by
    funext k; unfold poisP; ring
  rw [h, tsum_mul_left]
  have hexp : ∑' k : ℕ, t ^ k / (Nat.factorial k : ℝ) = Real.exp t := by
    rw [Real.exp_eq_exp_ℝ]; simp [NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

lemma tsum_fintype_prod {ι : Type*} [Fintype ι] {α : Type*} [Countable α]
    {f : ι → α → ℝ} (hf0 : ∀ i a, 0 ≤ f i a) (hfs : ∀ i, Summable (f i)) :
    Summable (fun k : ι → α => ∏ i : ι, f i (k i)) ∧
    (∑' k : ι → α, ∏ i : ι, f i (k i)) = ∏ i : ι, ∑' a : α, f i a := by
  have h := Fintype.equivFin ι
  let e : (Fin (Fintype.card ι) → α) ≃ (ι → α) := Equiv.arrowCongr h.symm (Equiv.refl α)
  suffices hs : ∀ (n : ℕ) (g : Fin n → α → ℝ), (∀ i a, 0 ≤ g i a) → (∀ i, Summable (g i)) →
      Summable (fun k : Fin n → α => ∏ i : Fin n, g i (k i)) ∧
      (∑' k : Fin n → α, ∏ i : Fin n, g i (k i)) = ∏ i : Fin n, ∑' a : α, g i a by
    have hfin := hs (Fintype.card ι) (fun i => f (h.symm i)) (fun i a => hf0 _ a) (fun i => hfs _)
    have hcomp : (fun k : ι → α => ∏ i : ι, f i (k i)) ∘ e =
        fun k : Fin (Fintype.card ι) → α => ∏ i : Fin (Fintype.card ι), f (h.symm i) (k i) := by
      funext k; simp only [Function.comp_def, e, Equiv.arrowCongr_apply, Equiv.refl_apply]
      exact (Equiv.prod_comp h.symm (fun i => f i (k (h i)))).symm.trans (by
        apply Finset.prod_congr rfl; intro i _; simp)
    have hsum : Summable (fun k : ι → α => ∏ i : ι, f i (k i)) := by
      have h1 : Summable (((fun k : ι → α => ∏ i : ι, f i (k i)) ∘ e) ∘ e.symm) :=
        (hcomp.symm ▸ hfin.1).comp_injective e.symm.injective
      exact h1.congr (fun k => by simp)
    refine ⟨hsum, ?_⟩
    rw [← Equiv.tsum_eq e]
    change ∑' c, ((fun k => ∏ i, f i (k i)) ∘ e) c = ∏ i, ∑' a, f i a
    rw [hcomp, hfin.2, Equiv.prod_comp h.symm (fun i => ∑' a : α, f i a)]
  intro n; induction n with
  | zero =>
    intro g _ _
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]; simp
  | succ n ih =>
    intro g hg0 hgs
    let e' : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun k => (k 0, fun j => k j.succ)
        left_inv := fun p => by rcases p with ⟨a, b⟩; apply Prod.ext <;> [simp; (funext j; simp)]
        right_inv := fun k => by funext i; refine Fin.cases ?_ ?_ i <;> [simp; (intro j; simp)] }
    have ih' := ih (fun j => g j.succ) (fun j a => hg0 j.succ a) (fun j => hgs j.succ)
    have hcomp : (fun k : Fin (n + 1) → α => ∏ i : Fin (n + 1), g i (k i)) ∘ e' =
        fun p : α × (Fin n → α) => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) := by
      funext p; dsimp only [Function.comp_def, e', Equiv.coe_fn_mk]
      rw [Fin.prod_univ_succ]; simp
    have hsum_prod : Summable (fun p : α × (Fin n → α) => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j)) :=
      (summable_prod_of_nonneg
        (fun p : α × (Fin n → α) => mul_nonneg (hg0 0 p.1) (Finset.prod_nonneg (fun j _ => hg0 j.succ (p.2 j))))).mpr
        ⟨fun a => ih'.1.mul_left (g 0 a), by simp_rw [tsum_mul_left]; exact (hgs 0).mul_right _⟩
    have hsum_fin : Summable (fun k : Fin (n + 1) → α => ∏ i : Fin (n + 1), g i (k i)) := by
      have h1 := (hcomp.symm ▸ hsum_prod).comp_injective e'.symm.injective
      exact h1.congr (fun k => by simp)
    refine ⟨hsum_fin, ?_⟩
    calc ∑' k : Fin (n + 1) → α, ∏ i : Fin (n + 1), g i (k i)
        = ∑' p : α × (Fin n → α), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) := by
            rw [← Equiv.tsum_eq e']
            change ∑' p, ((fun k => ∏ i, g i (k i)) ∘ e') p = _
            rw [hcomp]
      _ = ∑' a : α, ∑' k : Fin n → α, g 0 a * ∏ j : Fin n, g j.succ (k j) := hsum_prod.tsum_prod
      _ = (∑' a : α, g 0 a) * ∑' k : Fin n → α, ∏ j : Fin n, g j.succ (k j) := by
            simp_rw [tsum_mul_left]; rw [tsum_mul_right]
      _ = (∑' a : α, g 0 a) * ∏ j : Fin n, ∑' a : α, g j.succ a := by rw [ih'.2]
      _ = ∏ i : Fin (n + 1), ∑' a : α, g i a :=
            (Fin.prod_univ_succ (fun i : Fin (n + 1) => ∑' a : α, g i a)).symm

/-- Exact joint law of `dirCnt` tuples across `m` pairwise disjoint time intervals. -/
lemma dirCnt_multi_exact {d m : ℕ}
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (a b : Fin m → ℝ) (hab : ∀ r, 0 ≤ a r ∧ a r < b r)
    (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → b r₁ ≤ a r₂ ∨ b r₂ ≤ a r₁)
    (k : Fin m → (Fin d × Bool) → ℕ) :
    (ν {ξ | ∀ r : Fin m, dirCnt Nproc (a r) (b r) ξ = k r}).toReal =
      ∏ r : Fin m, ∏ dir : Fin d × Bool, poisP (b r - a r) (k r dir) := by
  let idx := Fin m × (Fin d × Bool)
  let eIdx : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  have hset : {ξ | ∀ r : Fin m, dirCnt Nproc (a r) (b r) ξ = k r} =
      {ξ | ∀ j : Fin (Fintype.card idx),
        Nproc (eIdx.symm j).2 (b (eIdx.symm j).1) ξ -
          Nproc (eIdx.symm j).2 (a (eIdx.symm j).1) ξ = k (eIdx.symm j).1 (eIdx.symm j).2} := by
    ext ξ; simp only [Set.mem_ofPred_eq, funext_iff, dirCnt]
    constructor
    · intro h j; exact h (eIdx.symm j).1 (eIdx.symm j).2
    · intro h r dir; simpa using h (eIdx (r, dir))
  rw [hset]
  have hlaw := hNlaw (Fintype.card idx) (fun j => (eIdx.symm j).2)
    (fun j => a (eIdx.symm j).1) (fun j => b (eIdx.symm j).1)
    (fun j => k (eIdx.symm j).1 (eIdx.symm j).2)
    (fun j => hab (eIdx.symm j).1)
    (fun j₁ j₂ hne heq => by
      have hr : (eIdx.symm j₁).1 ≠ (eIdx.symm j₂).1 := by
        intro h1; apply hne; apply eIdx.symm.injective; exact Prod.ext h1 heq
      exact hdisj _ _ hr)
  rw [hlaw]
  change ∏ i, poisP (b (eIdx.symm i).1 - a (eIdx.symm i).1) (k (eIdx.symm i).1 (eIdx.symm i).2) = _
  rw [Equiv.prod_comp eIdx.symm (fun p : idx => poisP (b p.1 - a p.1) (k p.1 p.2)),
    Fintype.prod_prod_type]

/-- Independence of arbitrary count-tuple predicates across `m` pairwise disjoint intervals. -/
theorem dirCnt_disjoint_indep {d m : ℕ}
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ dir t, Measurable (Nproc dir t))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (a b : Fin m → ℝ) (hab : ∀ r, 0 ≤ a r ∧ a r < b r)
    (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → b r₁ ≤ a r₂ ∨ b r₂ ≤ a r₁)
    (P : Fin m → ((Fin d × Bool) → ℕ) → Prop) :
    (ν {ξ | ∀ r : Fin m, P r (dirCnt Nproc (a r) (b r) ξ)}).toReal =
      ∏ r : Fin m, (ν {ξ | P r (dirCnt Nproc (a r) (b r) ξ)}).toReal := by
  have hcnt_m : ∀ r : Fin m, ∀ k : (Fin d × Bool) → ℕ,
      MeasurableSet {ξ | dirCnt Nproc (a r) (b r) ξ = k} := by
    intro r k
    have heq : {ξ | dirCnt Nproc (a r) (b r) ξ = k} =
        ⋂ dir : Fin d × Bool, (fun ξ => Nproc dir (b r) ξ - Nproc dir (a r) ξ) ⁻¹' {k dir} := by
      ext ξ; simp [dirCnt, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter (fun dir =>
      ((hNm dir (b r)).sub (hNm dir (a r))) (MeasurableSet.singleton _))
  have hsingle : ∀ r : Fin m, ∀ k : (Fin d × Bool) → ℕ,
      (ν {ξ | dirCnt Nproc (a r) (b r) ξ = k}).toReal =
        ∏ dir : Fin d × Bool, poisP (b r - a r) (k dir) := by
    intro r k
    have h1 := dirCnt_multi_exact (m := 1) Ξ ν Nproc hNlaw (fun _ => a r) (fun _ => b r)
      (fun _ => hab r) (fun i j hne => (hne (Subsingleton.elim i j)).elim) (fun _ => k)
    simpa using h1
  have hmarg : ∀ r : Fin m,
      (ν {ξ | P r (dirCnt Nproc (a r) (b r) ξ)}).toReal =
        ∑' k : (Fin d × Bool) → ℕ, if P r k then ∏ dir, poisP (b r - a r) (k dir) else 0 := by
    intro r
    let S : ((Fin d × Bool) → ℕ) → Set Ξ := fun k =>
      if P r k then {ξ | dirCnt Nproc (a r) (b r) ξ = k} else ∅
    have hunion : {ξ | P r (dirCnt Nproc (a r) (b r) ξ)} = ⋃ k, S k := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
      constructor
      · intro h; exact ⟨dirCnt Nproc (a r) (b r) ξ, by simp [h]⟩
      · rintro ⟨k, hk⟩; by_cases hp : P r k
        · simp only [hp, ite_true, Set.mem_ofPred_eq] at hk; rwa [hk]
        · simp [hp] at hk
    have hdisjS : Pairwise (Function.onFun Disjoint S) := by
      intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
      by_cases hp1 : P r k₁ <;> by_cases hp2 : P r k₂ <;> simp [S, hp1, hp2] at h1 h2
      exact hne (h1.symm.trans h2)
    have hmeasS : ∀ k, MeasurableSet (S k) := fun k => by
      dsimp only [S]; split_ifs <;> [exact hcnt_m r k; exact MeasurableSet.empty]
    rw [hunion, MeasureTheory.measure_iUnion hdisjS hmeasS,
      ENNReal.tsum_toReal_eq (fun k => MeasureTheory.measure_ne_top ν _)]
    apply tsum_congr; intro k; dsimp only [S]
    split_ifs <;> [exact hsingle r k; simp]
  let S : (Fin m → (Fin d × Bool) → ℕ) → Set Ξ := fun k =>
    if (∀ r, P r (k r)) then {ξ | ∀ r, dirCnt Nproc (a r) (b r) ξ = k r} else ∅
  have hunion : {ξ | ∀ r, P r (dirCnt Nproc (a r) (b r) ξ)} = ⋃ k, S k := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · intro h; exact ⟨fun r => dirCnt Nproc (a r) (b r) ξ, by simp [h]⟩
    · rintro ⟨k, hk⟩; by_cases hp : ∀ r, P r (k r)
      · rw [ite_eq_left_iff.mpr (fun h => (h hp).elim)] at hk
        intro r; rw [hk r]; exact hp r
      · rw [ite_eq_right_iff.mpr (fun h => (hp h).elim)] at hk; exact hk.elim
  have hdisjS : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
    by_cases hp1 : ∀ r, P r (k₁ r) <;> by_cases hp2 : ∀ r, P r (k₂ r) <;>
      simp [S, hp1, hp2] at h1 h2
    exact hne (funext fun r => (h1 r).symm.trans (h2 r))
  have hmeasS : ∀ k, MeasurableSet (S k) := fun k => by
    dsimp only [S]; split_ifs
    · have heq : {ξ | ∀ r, dirCnt Nproc (a r) (b r) ξ = k r} =
          ⋂ r, {ξ | dirCnt Nproc (a r) (b r) ξ = k r} := by ext ξ; simp
      rw [heq]; exact MeasurableSet.iInter (fun r => hcnt_m r (k r))
    · exact MeasurableSet.empty
  rw [hunion, MeasureTheory.measure_iUnion hdisjS hmeasS,
    ENNReal.tsum_toReal_eq (fun k => MeasureTheory.measure_ne_top ν _)]
  simp_rw [hmarg]
  let f : Fin m → ((Fin d × Bool) → ℕ) → ℝ := fun r k =>
    if P r k then ∏ dir, poisP (b r - a r) (k dir) else 0
  have hf0 : ∀ r k, 0 ≤ f r k := fun r k => by
    dsimp only [f]; split_ifs
    · exact Finset.prod_nonneg (fun dir _ => poisP_nonneg (by linarith [(hab r).2]) _)
    · exact le_rfl
  have hfs : ∀ r, Summable (f r) := by
    intro r
    have hdom := (tsum_fintype_prod (ι := Fin d × Bool) (α := ℕ)
      (f := fun _ => poisP (b r - a r))
      (fun _ n => poisP_nonneg (by linarith [(hab r).2]) n)
      (fun _ => summable_poisP _)).1
    exact hdom.of_nonneg_of_le (hf0 r) (fun k => by
      dsimp only [f]; split_ifs
      · exact le_rfl
      · exact Finset.prod_nonneg (fun dir _ => poisP_nonneg (by linarith [(hab r).2]) _))
  have hterm : ∀ k : Fin m → (Fin d × Bool) → ℕ, (ν (S k)).toReal = ∏ r : Fin m, f r (k r) := by
    intro k; dsimp only [S]
    by_cases hp : ∀ r, P r (k r)
    · rw [ite_eq_left_iff.mpr (fun h => (h hp).elim)]
      have hf_eq : ∀ r : Fin m, f r (k r) = ∏ dir : Fin d × Bool, poisP (b r - a r) (k r dir) :=
        fun r => by dsimp only [f]; rw [ite_eq_left_iff.mpr (fun h => (h (hp r)).elim)]
      simp_rw [hf_eq]
      exact dirCnt_multi_exact Ξ ν Nproc hNlaw a b hab hdisj k
    · rw [ite_eq_right_iff.mpr (fun h => (hp h).elim), measure_empty, ENNReal.toReal_zero]
      push Not at hp; obtain ⟨r₀, hr₀⟩ := hp
      exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h => (hr₀ h).elim)])).symm
  simp_rw [hterm]
  exact (tsum_fintype_prod hf0 hfs).2

/-- Exact single-interval RW increment probability `(ν {ξ | rwInc a b ξ = z}).toReal = kernel (b - a) z`. -/
theorem rwInc_prob_eq_kernel {d : ℕ}
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ dir t, Measurable (Nproc dir t))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (z : Fin d → ℤ) :
    (ν {ξ | rwInc Nproc a b ξ = z}).toReal = TothGreen.kernel (b - a) z := by
  let t : ℝ := b - a
  have ht : 0 < t := sub_pos.mpr hab
  let kTrue : (Fin d → ℕ) → Fin d → ℕ := fun k i => if 0 ≤ z i then k i + (z i).natAbs else k i
  let kFalse : (Fin d → ℕ) → Fin d → ℕ := fun k i => if 0 ≤ z i then k i else k i + (z i).natAbs
  let mkCnt : (Fin d → ℕ) → (Fin d × Bool) → ℕ := fun k p => if p.2 then kTrue k p.1 else kFalse k p.1
  let S : (Fin d → ℕ) → Set Ξ := fun k => {ξ | dirCnt Nproc a b ξ = mkCnt k}
  have hS_meas : ∀ k, MeasurableSet (S k) := by
    intro k
    have heq : S k = ⋂ dir : Fin d × Bool,
        (fun ξ => Nproc dir b ξ - Nproc dir a ξ) ⁻¹' {mkCnt k dir} := by
      ext ξ; simp [S, dirCnt, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter (fun dir => ((hNm dir b).sub (hNm dir a)) (MeasurableSet.singleton _))
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
    apply hne; funext i
    have h := h1.symm.trans h2
    have ht1 := congrFun h (i, true); have hf1 := congrFun h (i, false)
    dsimp only [mkCnt, kTrue, kFalse] at ht1 hf1
    by_cases h0 : 0 ≤ z i <;> simp only [h0, ite_true, ite_false] at ht1 hf1 <;> omega
  have hunion : {ξ | rwInc Nproc a b ξ = z} = ⋃ k : Fin d → ℕ, S k := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, funext_iff, rwInc, dirCnt]
    constructor
    · intro h
      refine ⟨fun i => if 0 ≤ z i then Nproc (i, false) b ξ - Nproc (i, false) a ξ
          else Nproc (i, true) b ξ - Nproc (i, true) a ξ, ?_⟩
      rintro ⟨i, dir⟩; have hi := h i
      dsimp only [mkCnt, kTrue, kFalse]
      cases dir with
      | false =>
        by_cases h0 : 0 ≤ z i
        · simp only [h0, ite_true, Bool.false_eq_true, ite_false]
        · simp only [h0, ite_false, Bool.false_eq_true]
          have : ((z i).natAbs : ℤ) = -(z i) := Int.ofNat_natAbs_of_nonpos (by omega); omega
      | true =>
        by_cases h0 : 0 ≤ z i
        · simp only [h0, ite_true]
          have : ((z i).natAbs : ℤ) = z i := Int.natAbs_of_nonneg h0; omega
        · simp only [h0, ite_false, ite_true]
    · rintro ⟨k, hk⟩ i
      have h1 := hk (i, true); have h2 := hk (i, false)
      dsimp only [mkCnt, kTrue, kFalse] at h1 h2
      by_cases h0 : 0 ≤ z i <;> simp only [h0, ite_true, ite_false, Bool.false_eq_true] at h1 h2
      · have : ((z i).natAbs : ℤ) = z i := Int.natAbs_of_nonneg h0; omega
      · have : ((z i).natAbs : ℤ) = -(z i) := Int.ofNat_natAbs_of_nonpos (by omega); omega
  have hS_prob : ∀ k : Fin d → ℕ,
      (ν (S k)).toReal = ∏ i : Fin d,
        (Real.exp (-2 * t) * (t ^ (2 * k i + (z i).natAbs) /
          ((Nat.factorial (k i) : ℝ) * (Nat.factorial (k i + (z i).natAbs) : ℝ)))) := by
    intro k
    have h1 := dirCnt_multi_exact (m := 1) Ξ ν Nproc hNlaw (fun _ => a) (fun _ => b)
      (fun _ => ⟨ha, hab⟩) (fun i j hne => (hne (Subsingleton.elim i j)).elim) (fun _ => mkCnt k)
    have h1' : (ν (S k)).toReal = ∏ dir : Fin d × Bool, poisP t (mkCnt k dir) := by simpa [S, t] using h1
    rw [h1', Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro i _
    simp only [Fintype.prod_bool, mkCnt, kTrue, kFalse, poisP, ite_true, Bool.false_eq_true, ite_false]
    by_cases h0 : 0 ≤ z i <;> simp only [h0, ite_true, ite_false]
    · rw [show -2 * t = -t + -t by ring, Real.exp_add,
        show 2 * k i + (z i).natAbs = (k i + (z i).natAbs) + k i by omega, pow_add]; ring
    · rw [show -2 * t = -t + -t by ring, Real.exp_add,
        show 2 * k i + (z i).natAbs = k i + (k i + (z i).natAbs) by omega, pow_add]; ring
  rw [hunion, MeasureTheory.measure_iUnion hS_disj hS_meas,
    ENNReal.tsum_toReal_eq (fun k => MeasureTheory.measure_ne_top ν (S k))]
  simp_rw [hS_prob]
  let f : Fin d → ℕ → ℝ := fun i m =>
    Real.exp (-2 * t) * (t ^ (2 * m + (z i).natAbs) /
      ((Nat.factorial m : ℝ) * (Nat.factorial (m + (z i).natAbs) : ℝ)))
  have hf0 : ∀ i m, 0 ≤ f i m := fun i m => by unfold f; positivity
  have hfs : ∀ i, Summable (f i) := by
    intro i
    have hdom : Summable (fun m : ℕ => Real.exp (-2 * t) * (|t| ^ (z i).natAbs * ((t ^ 2) ^ m / (Nat.factorial m : ℝ)))) :=
      ((Real.summable_pow_div_factorial (t ^ 2)).mul_left _).mul_left _
    refine Summable.of_norm_bounded hdom (fun m => ?_)
    rw [Real.norm_of_nonneg (hf0 i m)]; unfold f
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have h1 : (1 : ℝ) ≤ (Nat.factorial (m + (z i).natAbs) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hpow : t ^ (2 * m + (z i).natAbs) = |t| ^ (z i).natAbs * (t ^ 2) ^ m := by
      rw [abs_of_pos ht, pow_add, pow_mul, mul_comm]
    rw [hpow, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  rw [(tsum_fintype_prod hf0 hfs).2]
  unfold TothGreen.kernel TothHeatLine.q
  apply Finset.prod_congr rfl; intro i _; unfold f; rw [tsum_mul_left]

lemma kernel_symm {d : ℕ} (t : ℝ) (z : Fin d → ℤ) :
    TothGreen.kernel t (-z) = TothGreen.kernel t z := by
  unfold TothGreen.kernel
  apply Finset.prod_congr rfl; intro i _; simp [Int.natAbs_neg]

lemma q_eq_tsum_pW {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    TothHeatLine.q t n.natAbs =
      ∑' ab : ℕ × ℕ, if (ab.1 : ℤ) - (ab.2 : ℤ) = n then poisP t ab.1 * poisP t ab.2 else 0 := by
  have hpW_nn : ∀ ab : ℕ × ℕ, 0 ≤ poisP t ab.1 * poisP t ab.2 :=
    fun ab => mul_nonneg (poisP_nonneg ht _) (poisP_nonneg ht _)
  have hpW_sum : Summable (fun ab : ℕ × ℕ => poisP t ab.1 * poisP t ab.2) :=
    (summable_poisP t).mul_of_nonneg (summable_poisP t) (poisP_nonneg ht) (poisP_nonneg ht)
  have hsum : Summable (fun ab : ℕ × ℕ => if (ab.1 : ℤ) - (ab.2 : ℤ) = n then poisP t ab.1 * poisP t ab.2 else 0) :=
    hpW_sum.of_nonneg_of_le (fun ab => by split_ifs <;> [exact hpW_nn ab; exact le_rfl])
      (fun ab => by split_ifs <;> [exact le_rfl; exact hpW_nn ab])
  rcases le_or_gt 0 n with hnn | hneg
  · unfold TothHeatLine.q; rw [← tsum_mul_left]
    let ι : ℕ → ℕ × ℕ := fun k => (k + n.natAbs, k)
    have hι : Function.Injective ι := fun _ _ h => congrArg Prod.snd h
    have hsupp : Function.support (fun ab : ℕ × ℕ => if (ab.1 : ℤ) - (ab.2 : ℤ) = n then poisP t ab.1 * poisP t ab.2 else 0) ⊆
        Set.range ι := by
      intro ab hab; simp only [Function.mem_support, ne_eq] at hab
      have heq : (ab.1 : ℤ) - (ab.2 : ℤ) = n := by by_contra h; exact hab (by simp [h])
      exact ⟨ab.2, by dsimp only [ι]; exact Prod.ext (by omega) rfl⟩
    rw [← hι.tsum_eq hsupp]; apply tsum_congr; intro k
    have heq : ((k + n.natAbs : ℕ) : ℤ) - (k : ℤ) = n := by omega
    simp only [ι, heq, ite_true, poisP]
    rw [show -2 * t = -t + -t by ring, Real.exp_add,
      show 2 * k + n.natAbs = (k + n.natAbs) + k by omega, pow_add]; ring
  · rw [hsum.tsum_prod]
    have hrow : ∀ k : ℕ, (∑' b : ℕ, if (k : ℤ) - (b : ℤ) = n then poisP t k * poisP t b else 0) =
        poisP t k * poisP t (k + n.natAbs) := by
      intro k
      have hiff : ∀ b : ℕ, ((k : ℤ) - (b : ℤ) = n) ↔ b = k + n.natAbs := fun b => by omega
      simp_rw [hiff]; rw [tsum_eq_single (k + n.natAbs) (fun b hb => by simp [hb])]; simp
    simp_rw [hrow]; unfold TothHeatLine.q; rw [← tsum_mul_left]
    apply tsum_congr; intro k; simp only [poisP]
    rw [show -2 * t = -t + -t by ring, Real.exp_add,
      show 2 * k + n.natAbs = k + (k + n.natAbs) by omega, pow_add]; ring

private lemma tsum_fiberwise_nonneg {ι' ι'' : Type*} {f : ι' → ℝ} (_hf0 : ∀ i, 0 ≤ f i)
    (hfs : Summable f) (g : ι' → ι'') :
    Summable (fun x : ι'' => ∑' b : (g ⁻¹' {x}), f b.1) ∧
    (∑' x : ι'', ∑' b : (g ⁻¹' {x}), f b.1) = ∑' i : ι', f i := by
  let e : (Σ x : ι'', (g ⁻¹' {x})) ≃ ι' := Equiv.sigmaFiberEquiv g
  have hsum_sig : Summable (fun p : (Σ x : ι'', (g ⁻¹' {x})) => f (e p)) :=
    hfs.comp_injective e.injective
  have h1 := hsum_sig.hasSum.sigma (fun x => (hfs.comp_injective Subtype.val_injective).hasSum)
  exact ⟨h1.summable, h1.tsum_eq.trans (Equiv.tsum_eq e f)⟩

lemma summable_kernel {d : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun u : Fin d → ℤ => TothGreen.kernel t u) ∧
    (∑' u : Fin d → ℤ, TothGreen.kernel t u) = 1 := by
  have h1D : Summable (fun k : ℤ => TothHeatLine.q t k.natAbs) ∧
      (∑' k : ℤ, TothHeatLine.q t k.natAbs) = 1 := by
    have hpW : Summable (fun ab : ℕ × ℕ => poisP t ab.1 * poisP t ab.2) :=
      (summable_poisP t).mul_of_nonneg (summable_poisP t) (poisP_nonneg ht) (poisP_nonneg ht)
    have htsum : ∑' ab : ℕ × ℕ, poisP t ab.1 * poisP t ab.2 = 1 := by
      rw [← tsum_mul_tsum_of_summable_norm (summable_poisP t).norm (summable_poisP t).norm,
        tsum_poisP, mul_one]
    have hfib := tsum_fiberwise_nonneg (fun ab : ℕ × ℕ => mul_nonneg (poisP_nonneg ht ab.1) (poisP_nonneg ht ab.2))
      hpW (fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ))
    have hfib_eq : ∀ k : ℤ, (∑' ab : ((fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ)) ⁻¹' {k}),
        poisP t ab.1.1 * poisP t ab.1.2) = TothHeatLine.q t k.natAbs := by
      intro k
      rw [top_tsum_subtype _ (fun ab : ℕ × ℕ => poisP t ab.1 * poisP t ab.2), q_eq_tsum_pW ht k]
      apply tsum_congr; intro ab
      by_cases h : (ab.1 : ℤ) - (ab.2 : ℤ) = k <;> simp [Set.indicator, h]
    simp_rw [hfib_eq] at hfib
    exact ⟨hfib.1, hfib.2.trans htsum⟩
  have hres := tsum_fintype_prod (ι := Fin d) (α := ℤ)
    (f := fun _ k => TothHeatLine.q t k.natAbs) (fun _ _ => TothHeatLine.q_nonneg ht _)
    (fun _ => h1D.1)
  refine ⟨hres.1, hres.2.trans (by simp [h1D.2])⟩

lemma kernel_le_one {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (z : Fin d → ℤ) :
    TothGreen.kernel t z ≤ 1 := by
  have h := summable_kernel (d := d) ht
  calc TothGreen.kernel t z ≤ ∑' u : Fin d → ℤ, TothGreen.kernel t u :=
        Summable.le_tsum h.1 z (fun u _ => TothGreen.kernel_nn ht u)
    _ = 1 := h.2

/-- Exact Chapman-Kolmogorov convolution identity for `TothGreen.kernel`. -/
lemma kernel_conv_eq {d : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (z : Fin d → ℤ) :
    Summable (fun u : Fin d → ℤ => TothGreen.kernel t₁ u * TothGreen.kernel t₂ (z - u)) ∧
    (∑' u : Fin d → ℤ, TothGreen.kernel t₁ u * TothGreen.kernel t₂ (z - u)) =
      TothGreen.kernel (t₁ + t₂) z := by
  have h1D : ∀ (m : ℤ),
      Summable (fun k : ℤ => TothHeatLine.q t₁ k.natAbs * TothHeatLine.q t₂ (m - k).natAbs) ∧
      (∑' k : ℤ, TothHeatLine.q t₁ k.natAbs * TothHeatLine.q t₂ (m - k).natAbs) =
        TothHeatLine.q (t₁ + t₂) m.natAbs := by
    intro m
    let pW : ℝ → ℕ × ℕ → ℝ := fun t ab => poisP t ab.1 * poisP t ab.2
    have hpW_nn : ∀ {t : ℝ}, 0 ≤ t → ∀ ab, 0 ≤ pW t ab :=
      fun ht ab => mul_nonneg (poisP_nonneg ht _) (poisP_nonneg ht _)
    have hpW_sum : ∀ {t : ℝ}, 0 ≤ t → Summable (pW t) := fun {t} ht =>
      (summable_poisP t).mul_of_nonneg (summable_poisP t) (poisP_nonneg ht) (poisP_nonneg ht)
    have hpois_conv : ∀ a : ℕ, ∑' p : ℕ × ℕ, (if p.1 + p.2 = a then poisP t₁ p.1 * poisP t₂ p.2 else 0) =
        poisP (t₁ + t₂) a := by
      intro a
      let Sfin : Finset (ℕ × ℕ) := (Finset.range (a + 1)).image (fun i => (i, a - i))
      rw [tsum_eq_sum (s := Sfin) (fun p hp => by
        by_cases h : p.1 + p.2 = a
        · exfalso; apply hp
          exact Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
        · simp [h])]
      rw [Finset.sum_image (fun i _ j _ h => congrArg Prod.fst h)]
      have hterm : ∀ i ∈ Finset.range (a + 1),
          (if i + (a - i) = a then poisP t₁ i * poisP t₂ (a - i) else 0) =
          Real.exp (-(t₁ + t₂)) / (Nat.factorial a : ℝ) * ((a.choose i : ℝ) * t₁ ^ i * t₂ ^ (a - i)) := by
        intro i hi
        have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ite_eq_left_iff.mpr (fun h => (h (Nat.add_sub_cancel' hia)).elim)]
        have hch : (a.choose i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (a - i) : ℝ) =
            (Nat.factorial a : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hia
        unfold poisP
        rw [show -(t₁ + t₂) = -t₁ + -t₂ by ring, Real.exp_add]
        have hf1 : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hf2 : (Nat.factorial (a - i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfa : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
        have hch_ne : (a.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hia).ne'
        rw [← hch]; field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum_eq : ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * t₁ ^ i * t₂ ^ (a - i) = (t₁ + t₂) ^ a := by
        rw [add_pow]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum_eq]; unfold poisP; ring
    let F : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun q =>
      if ((q.1.1 : ℤ) - (q.1.2 : ℤ)) + ((q.2.1 : ℤ) - (q.2.2 : ℤ)) = m then pW t₁ q.1 * pW t₂ q.2 else 0
    have hF_nn : ∀ q, 0 ≤ F q := fun q => by
      dsimp only [F]; split_ifs <;> [exact mul_nonneg (hpW_nn ht₁ _) (hpW_nn ht₂ _); exact le_rfl]
    have hF_sum : Summable F :=
      ((hpW_sum ht₁).mul_of_nonneg (hpW_sum ht₂) (hpW_nn ht₁) (hpW_nn ht₂)).of_nonneg_of_le hF_nn
        (fun q => by dsimp only [F]; split_ifs <;> [exact le_rfl; exact mul_nonneg (hpW_nn ht₁ _) (hpW_nn ht₂ _)])
    have hgroup1 : Summable (fun k : ℤ => TothHeatLine.q t₁ k.natAbs * TothHeatLine.q t₂ (m - k).natAbs) ∧
        (∑' k : ℤ, TothHeatLine.q t₁ k.natAbs * TothHeatLine.q t₂ (m - k).natAbs) = ∑' q, F q := by
      have hfib_sum : ∀ k : ℤ,
          (∑' q : ((fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 : ℤ) - (q.1.2 : ℤ)) ⁻¹' {k}), F q.1) =
          TothHeatLine.q t₁ k.natAbs * TothHeatLine.q t₂ (m - k).natAbs := by
        intro k
        rw [q_eq_tsum_pW ht₁ k, q_eq_tsum_pW ht₂ (m - k)]
        have hs1 : Summable (fun ab : ℕ × ℕ => if (ab.1 : ℤ) - (ab.2 : ℤ) = k then pW t₁ ab else 0) :=
          (hpW_sum ht₁).of_nonneg_of_le (fun ab => by split_ifs <;> [exact hpW_nn ht₁ _; exact le_rfl])
            (fun ab => by split_ifs <;> [exact le_rfl; exact hpW_nn ht₁ _])
        have hs2 : Summable (fun ab : ℕ × ℕ => if (ab.1 : ℤ) - (ab.2 : ℤ) = m - k then pW t₂ ab else 0) :=
          (hpW_sum ht₂).of_nonneg_of_le (fun ab => by split_ifs <;> [exact hpW_nn ht₂ _; exact le_rfl])
            (fun ab => by split_ifs <;> [exact le_rfl; exact hpW_nn ht₂ _])
        change _ = (∑' ab : ℕ × ℕ, if (ab.1 : ℤ) - (ab.2 : ℤ) = k then pW t₁ ab else 0) *
                   (∑' ab : ℕ × ℕ, if (ab.1 : ℤ) - (ab.2 : ℤ) = m - k then pW t₂ ab else 0)
        rw [tsum_mul_tsum_of_summable_norm hs1.norm hs2.norm,
          top_tsum_subtype _ F]
        apply tsum_congr; intro q
        by_cases h1 : (q.1.1 : ℤ) - (q.1.2 : ℤ) = k
        · have hmem : q ∈ ((fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 : ℤ) - (q.1.2 : ℤ)) ⁻¹' {k}) := h1
          simp only [Set.indicator_of_mem hmem, F, h1, ite_true]
          have hiff : (k + ((q.2.1 : ℤ) - (q.2.2 : ℤ)) = m) ↔ (q.2.1 : ℤ) - (q.2.2 : ℤ) = m - k := by omega
          by_cases h2 : (q.2.1 : ℤ) - (q.2.2 : ℤ) = m - k
          · simp [h2]
          · simp [show ¬(k + ((q.2.1 : ℤ) - (q.2.2 : ℤ)) = m) from fun hh => h2 (hiff.mp hh), h2]
        · simp [h1]
      have hpart := tsum_fiberwise_nonneg hF_nn hF_sum (fun q => (q.1.1 : ℤ) - (q.1.2 : ℤ))
      simp_rw [hfib_sum] at hpart
      exact hpart
    have hgroup2 : ∑' q, F q = TothHeatLine.q (t₁ + t₂) m.natAbs := by
      have hpart := (tsum_fiberwise_nonneg hF_nn hF_sum (fun q => (q.1.1 + q.2.1, q.1.2 + q.2.2))).2
      rw [← hpart, q_eq_tsum_pW (add_nonneg ht₁ ht₂) m]
      apply tsum_congr; intro ab
      rw [top_tsum_subtype _ F]
      let e4 : (ℕ × ℕ) × (ℕ × ℕ) ≃ (ℕ × ℕ) × (ℕ × ℕ) :=
        { toFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
          invFun := fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [← Equiv.tsum_eq e4.symm]
      by_cases hm : (ab.1 : ℤ) - (ab.2 : ℤ) = m
      · rw [ite_eq_left_iff.mpr (fun h => (h hm).elim)]
        have hrew : (fun r : (ℕ × ℕ) × (ℕ × ℕ) =>
            Set.indicator ((fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 + q.2.1, q.1.2 + q.2.2)) ⁻¹' {ab}) F (e4.symm r)) =
            fun r => (if r.1.1 + r.1.2 = ab.1 then poisP t₁ r.1.1 * poisP t₂ r.1.2 else 0) *
                     (if r.2.1 + r.2.2 = ab.2 then poisP t₁ r.2.1 * poisP t₂ r.2.2 else 0) := by
          funext r
          by_cases h1 : r.1.1 + r.1.2 = ab.1 <;> by_cases h2 : r.2.1 + r.2.2 = ab.2
          · have hmem : e4.symm r ∈ ((fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 + q.2.1, q.1.2 + q.2.2)) ⁻¹' {ab}) :=
              Prod.ext h1 h2
            have heq : ((r.1.1 : ℤ) - (r.2.1 : ℤ)) + ((r.1.2 : ℤ) - (r.2.2 : ℤ)) = m := by omega
            rw [Set.indicator_of_mem hmem]
            simp only [F, e4, Equiv.coe_fn_symm_mk, heq, h1, h2, ite_true, pW]
            ring
          · have hn : e4.symm r ∉ ((fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 + q.2.1, q.1.2 + q.2.2)) ⁻¹' {ab}) :=
              fun h => h2 (congrArg Prod.snd h)
            simp [Set.indicator_of_notMem hn, h2]
          · have hn : e4.symm r ∉ ((fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 + q.2.1, q.1.2 + q.2.2)) ⁻¹' {ab}) :=
              fun h => h1 (congrArg Prod.fst h)
            simp [Set.indicator_of_notMem hn, h1]
          · have hn : e4.symm r ∉ ((fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 + q.2.1, q.1.2 + q.2.2)) ⁻¹' {ab}) :=
              fun h => h1 (congrArg Prod.fst h)
            simp [Set.indicator_of_notMem hn, h1]
        rw [hrew]
        have hs1 : Summable (fun p : ℕ × ℕ => if p.1 + p.2 = ab.1 then poisP t₁ p.1 * poisP t₂ p.2 else 0) :=
          ((summable_poisP t₁).mul_of_nonneg (summable_poisP t₂) (poisP_nonneg ht₁) (poisP_nonneg ht₂)).of_nonneg_of_le
            (fun p => by split_ifs <;> [exact mul_nonneg (poisP_nonneg ht₁ _) (poisP_nonneg ht₂ _); exact le_rfl])
            (fun p => by split_ifs <;> [exact le_rfl; exact mul_nonneg (poisP_nonneg ht₁ _) (poisP_nonneg ht₂ _)])
        have hs2 : Summable (fun p : ℕ × ℕ => if p.1 + p.2 = ab.2 then poisP t₁ p.1 * poisP t₂ p.2 else 0) :=
          ((summable_poisP t₁).mul_of_nonneg (summable_poisP t₂) (poisP_nonneg ht₁) (poisP_nonneg ht₂)).of_nonneg_of_le
            (fun p => by split_ifs <;> [exact mul_nonneg (poisP_nonneg ht₁ _) (poisP_nonneg ht₂ _); exact le_rfl])
            (fun p => by split_ifs <;> [exact le_rfl; exact mul_nonneg (poisP_nonneg ht₁ _) (poisP_nonneg ht₂ _)])
        rw [← tsum_mul_tsum_of_summable_norm hs1.norm hs2.norm, hpois_conv ab.1, hpois_conv ab.2]
      · rw [ite_eq_right_iff.mpr (fun h => (hm h).elim)]
        calc ∑' r : (ℕ × ℕ) × (ℕ × ℕ), Set.indicator ((fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 + q.2.1, q.1.2 + q.2.2)) ⁻¹' {ab}) F (e4.symm r)
            = ∑' _r : (ℕ × ℕ) × (ℕ × ℕ), (0 : ℝ) := by
              apply tsum_congr; intro r
              by_cases hmem : e4.symm r ∈ ((fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 + q.2.1, q.1.2 + q.2.2)) ⁻¹' {ab})
              · have hmem' : (r.1.1 + r.1.2, r.2.1 + r.2.2) = ab := hmem
                have h1 := congrArg Prod.fst hmem'; have h2 := congrArg Prod.snd hmem'
                have hne : ((r.1.1 : ℤ) - (r.2.1 : ℤ)) + ((r.1.2 : ℤ) - (r.2.2 : ℤ)) ≠ m := by omega
                rw [Set.indicator_of_mem hmem]; simp [F, e4, hne]
              · simp [Set.indicator_of_notMem hmem]
          _ = 0 := tsum_zero
    exact ⟨hgroup1.1, hgroup1.2.trans hgroup2⟩
  have hprod : (fun u : Fin d → ℤ => TothGreen.kernel t₁ u * TothGreen.kernel t₂ (z - u)) =
      fun u => ∏ i : Fin d, (TothHeatLine.q t₁ (u i).natAbs * TothHeatLine.q t₂ (z i - u i).natAbs) := by
    funext u; unfold TothGreen.kernel; rw [Finset.prod_mul_distrib]; rfl
  rw [hprod]
  have hres := tsum_fintype_prod (ι := Fin d) (α := ℤ)
    (f := fun i k => TothHeatLine.q t₁ k.natAbs * TothHeatLine.q t₂ (z i - k).natAbs)
    (fun i k => mul_nonneg (TothHeatLine.q_nonneg ht₁ _) (TothHeatLine.q_nonneg ht₂ _))
    (fun i => (h1D (z i)).1)
  refine ⟨hres.1, hres.2.trans ?_⟩
  unfold TothGreen.kernel
  exact Finset.prod_congr rfl (fun i _ => (h1D (z i)).2)

lemma rwInc_disjoint_sum_eq_kernel {d : ℕ}
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ dir t, Measurable (Nproc dir t))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁a₂ : b₁ ≤ a₂) (hab₂ : a₂ < b₂)
    (z : Fin d → ℤ) :
    (ν {ξ | rwInc Nproc a₁ b₁ ξ + rwInc Nproc a₂ b₂ ξ = z}).toReal =
      TothGreen.kernel ((b₁ - a₁) + (b₂ - a₂)) z := by
  let S : (Fin d → ℤ) → Set Ξ := fun u => {ξ | rwInc Nproc a₁ b₁ ξ = u ∧ rwInc Nproc a₂ b₂ ξ = z - u}
  have hS_meas : ∀ u, MeasurableSet (S u) := fun u =>
    (measurableSet_rwInc_eq Nproc hNm a₁ b₁ u).inter (measurableSet_rwInc_eq Nproc hNm a₂ b₂ (z - u))
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro u₁ u₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hunion : {ξ | rwInc Nproc a₁ b₁ ξ + rwInc Nproc a₂ b₂ ξ = z} = ⋃ u, S u := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · intro h; exact ⟨rwInc Nproc a₁ b₁ ξ, rfl, by rw [← h]; abel⟩
    · rintro ⟨u, h1, h2⟩; rw [h1, h2]; abel
  rw [hunion, MeasureTheory.measure_iUnion hS_disj hS_meas,
    ENNReal.tsum_toReal_eq (fun u => MeasureTheory.measure_ne_top ν _)]
  have hterm : ∀ u : Fin d → ℤ, (ν (S u)).toReal =
      TothGreen.kernel (b₁ - a₁) u * TothGreen.kernel (b₂ - a₂) (z - u) := by
    intro u
    have hind := dirCnt_disjoint_indep (m := 2) Ξ ν Nproc hNm hNlaw
      ![a₁, a₂] ![b₁, b₂]
      (fun r => by fin_cases r <;> dsimp <;> [exact ⟨ha₁, hab₁⟩; exact ⟨by linarith, hab₂⟩])
      (fun r₁ r₂ hne => by fin_cases r₁ <;> fin_cases r₂ <;> simp_all)
      ![fun c => incOfCnt c = u, fun c => incOfCnt c = z - u]
    have hset : S u = {ξ | ∀ r : Fin 2, (![fun c => incOfCnt c = u, fun c => incOfCnt c = z - u] r)
        (dirCnt Nproc (![a₁, a₂] r) (![b₁, b₂] r) ξ)} := by
      ext ξ; simp only [S, Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, rwInc_eq_incOfCnt]
    rw [hset, hind, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← rwInc_eq_incOfCnt]
    rw [rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw ha₁ hab₁ u,
        rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw (by linarith) hab₂ (z - u)]
  simp_rw [hterm]
  exact (kernel_conv_eq (by linarith) (by linarith) z).2

/-! ## Section 2: Strict Positivity, Weighted Heat Kernel Tail, and Two-Sided Green Bounds -/

lemma q_pos {t : ℝ} (ht : 0 < t) (m : ℕ) : 0 < TothHeatLine.q t m := by
  unfold TothHeatLine.q
  have hsum : Summable (fun k : ℕ => t ^ (2 * k + m) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + m) : ℝ))) := by
    have hdom : Summable (fun k : ℕ => |t| ^ m * ((t ^ 2) ^ k / (Nat.factorial k : ℝ))) :=
      (Real.summable_pow_div_factorial (t ^ 2)).mul_left _
    refine Summable.of_norm_bounded hdom (fun k => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 : ℝ) ≤ (Nat.factorial (k + m) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hpow : t ^ (2 * k + m) = |t| ^ m * (t ^ 2) ^ k := by
      rw [abs_of_pos ht, pow_add, pow_mul, mul_comm]
    rw [hpow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)) (by positivity)
  have h0 : 0 < t ^ (2 * 0 + m) / ((Nat.factorial 0 : ℝ) * (Nat.factorial (0 + m) : ℝ)) := by positivity
  exact mul_pos (Real.exp_pos _) (hsum.tsum_pos (fun _ => by positivity) 0 h0)

lemma kernel_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (z : Fin d → ℤ) : 0 < TothGreen.kernel t z :=
  Finset.prod_pos (fun i _ => q_pos ht (z i).natAbs)

/-- Weighted pointwise heat-kernel upper bound for any integer power `P : ℕ` and `t ≥ 1`. -/
lemma kernel_weighted_le {d : ℕ} (P : ℕ) {t : ℝ} (ht : 1 ≤ t) (z : Fin d → ℤ) :
    TothGreen.kernel t z ≤
      Real.exp (d + 1 / 2) * (2 ^ P * (Nat.factorial P : ℝ)) * t ^ (-(d : ℝ) / 2) *
        (1 + TothGreen.radius z / Real.sqrt t) ^ (-(P : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hr_nn : 0 ≤ TothGreen.radius z := Real.sqrt_nonneg _
  set x : ℝ := TothGreen.radius z / Real.sqrt t
  have hx_nn : 0 ≤ x := by positivity
  have h1x : 0 < 1 + x := by linarith
  have hexp_bound : (1 + x) ^ P * Real.exp (-x / 2) ≤ Real.exp (1 / 2) * (2 ^ P * (Nat.factorial P : ℝ)) := by
    have h1 := Real.pow_div_factorial_le_exp ((1 + x) / 2) (by positivity) P
    have h2 : ((1 + x) / 2) ^ P ≤ Real.exp ((1 + x) / 2) * (Nat.factorial P : ℝ) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial P : ℝ))).mp h1
    rw [div_pow] at h2
    have h3 : (1 + x) ^ P ≤ 2 ^ P * (Nat.factorial P : ℝ) * Real.exp ((1 + x) / 2) := by
      have h4 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ P)).mp h2
      linarith
    calc (1 + x) ^ P * Real.exp (-x / 2)
        ≤ (2 ^ P * (Nat.factorial P : ℝ) * Real.exp ((1 + x) / 2)) * Real.exp (-x / 2) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = 2 ^ P * (Nat.factorial P : ℝ) * (Real.exp ((1 + x) / 2) * Real.exp (-x / 2)) := by ring
      _ = 2 ^ P * (Nat.factorial P : ℝ) * Real.exp (1 / 2) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (1 / 2) * (2 ^ P * (Nat.factorial P : ℝ)) := by ring
  have htail := TothGreen.tail ht z
  have hneg : -TothGreen.radius z / (2 * Real.sqrt t) = -x / 2 := by dsimp only [x]; ring
  rw [hneg] at htail
  have hinv : Real.exp (-x / 2) ≤ Real.exp (1 / 2) * (2 ^ P * (Nat.factorial P : ℝ)) * (1 + x) ^ (-(P : ℝ)) := by
    rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x P)]
    linarith only [hexp_bound]
  calc TothGreen.kernel t z
      ≤ Real.exp d * t ^ (-(d : ℝ) / 2) * Real.exp (-x / 2) := htail
    _ ≤ Real.exp d * t ^ (-(d : ℝ) / 2) *
        (Real.exp (1 / 2) * (2 ^ P * (Nat.factorial P : ℝ)) * (1 + x) ^ (-(P : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (Real.exp d * Real.exp (1 / 2)) * (2 ^ P * (Nat.factorial P : ℝ)) * t ^ (-(d : ℝ) / 2) *
        (1 + x) ^ (-(P : ℝ)) := by ring
    _ = Real.exp (d + 1 / 2) * (2 ^ P * (Nat.factorial P : ℝ)) * t ^ (-(d : ℝ) / 2) *
        (1 + x) ^ (-(P : ℝ)) := by rw [← Real.exp_add]

/-- Gaussian lower bound `c₀ * t^(-s) ≤ kernel t z` whenever `t ≥ b₀` and `radius z ^ 2 ≤ t`. -/
lemma kernel_lower_of_ratio {d : ℕ} (_hd3 : 3 ≤ d) :
    ∃ b₀ c₀ : ℝ, 1 < b₀ ∧ 0 < c₀ ∧
      ∀ {t : ℝ}, b₀ ≤ t → ∀ z : Fin d → ℤ, TothGreen.radius z ^ 2 ≤ t →
        c₀ * t ^ (-(d : ℝ) / 2) ≤ TothGreen.kernel t z := by
  let c₀ : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 : ℝ) / 4) / 2
  have hc0 : 0 < c₀ := by dsimp only [c₀]; positivity
  let b₀ : ℝ := max 2 (11 * (d : ℝ) / c₀ + 1)
  have hb0 : 1 < b₀ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  refine ⟨b₀, c₀, hb0, hc0, ?_⟩
  intro t ht z hrat
  have ht1 : 1 ≤ t := hb0.le.trans ht
  have ht0 : 0 < t := by linarith
  have happ := (abs_le.mp (TothGreen.approx ht1 z)).1
  have hexp_ge : Real.exp (-(1 : ℝ) / 4) ≤ Real.exp (-(TothGreen.radius z) ^ 2 / (4 * t)) := by
    apply Real.exp_le_exp.mpr
    have h1 : -(1 : ℝ) / 4 = -t / (4 * t) := by field_simp
    rw [h1]; exact div_le_div_of_nonneg_right (neg_le_neg hrat) (by positivity)
  have hmain : 2 * c₀ * t ^ (-(d : ℝ) / 2) ≤
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(TothGreen.radius z) ^ 2 / (4 * t)) := by
    rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) ht0.le]
    have hc2 : 2 * c₀ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 : ℝ) / 4) := by dsimp only [c₀]; ring
    rw [hc2]
    calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 : ℝ) / 4) * t ^ (-(d : ℝ) / 2)
        = (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * Real.exp (-(1 : ℝ) / 4) := by ring
      _ ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
          Real.exp (-(TothGreen.radius z) ^ 2 / (4 * t)) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  have herr : 11 * (d : ℝ) * t ^ (-(d : ℝ) / 2 - 1) ≤ c₀ * t ^ (-(d : ℝ) / 2) := by
    rw [Real.rpow_sub ht0, Real.rpow_one, ← mul_div_assoc]
    have hbt : 11 * (d : ℝ) / c₀ ≤ t := by
      have := (le_max_right 2 (11 * (d : ℝ) / c₀ + 1)).trans ht; linarith
    have hdiv : 11 * (d : ℝ) / t ≤ c₀ := by
      rw [div_le_iff₀ ht0]
      have := (div_le_iff₀ hc0).mp hbt; linarith
    calc 11 * (d : ℝ) * t ^ (-(d : ℝ) / 2) / t
        = (11 * (d : ℝ) / t) * t ^ (-(d : ℝ) / 2) := by ring
      _ ≤ c₀ * t ^ (-(d : ℝ) / 2) := mul_le_mul_of_nonneg_right hdiv (by positivity)
  linarith only [happ, hmain, herr]

/-- Elementary integral upper bound `∑'_{j ≥ M} (j + 1)^(-s) ≤ C_s * M^(1 - s)` for `s > 1`, `M ≥ 1`. -/
lemma pseries_tail_from_le {s : ℝ} (hs : 1 < s) {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun j : ℕ => ((M + j : ℕ) : ℝ) ^ (-s)) ∧
    (∑' j : ℕ, ((M + j : ℕ) : ℝ) ^ (-s)) ≤ (1 + 1 / (s - 1)) * (M : ℝ) ^ (1 - s) := by
  have hsum : Summable (fun j : ℕ => ((M + j : ℕ) : ℝ) ^ (-s)) := by
    have h := (Real.summable_nat_rpow.mpr (by linarith : -s < -1))
    exact ((summable_nat_add_iff M).mpr h).congr (fun j => by rw [Nat.add_comm])
  refine ⟨hsum, ?_⟩
  have h0 := hsum.tsum_eq_zero_add
  rw [h0, Nat.add_zero]
  have hrest_sum : Summable (fun j : ℕ => ((M + (j + 1) : ℕ) : ℝ) ^ (-s)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hstep : ∀ j : ℕ, ((M + (j + 1) : ℕ) : ℝ) ^ (-s) ≤
      (1 / (s - 1)) * (((M + j : ℕ) : ℝ) ^ (1 - s) - ((M + (j + 1) : ℕ) : ℝ) ^ (1 - s)) := by
    intro j
    have ha : (0 : ℝ) < ((M + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb : ((M + j : ℕ) : ℝ) < ((M + (j + 1) : ℕ) : ℝ) := by exact_mod_cast (show M + j < M + (j + 1) by omega)
    have hderiv : ∀ x ∈ Set.Icc ((M + j : ℕ) : ℝ) ((M + (j + 1) : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => -t ^ (1 - s) / (s - 1)) (x ^ (-s)) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      have hd1 := (Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hx0.ne')).neg.div_const (s - 1)
      have hsimp : -((1 - s) * x ^ (1 - s - 1)) / (s - 1) = x ^ (-s) := by
        have hne : s - 1 ≠ 0 := by linarith
        rw [show 1 - s - 1 = -s by ring, show -((1 - s) * x ^ (-s)) = (s - 1) * x ^ (-s) by ring,
          mul_div_cancel_left₀ _ hne]
      exact hsimp ▸ hd1
    have hcont : ContinuousOn (fun t : ℝ => -t ^ (1 - s) / (s - 1))
        (Set.Icc ((M + j : ℕ) : ℝ) ((M + (j + 1) : ℕ) : ℝ)) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => -t ^ (1 - s) / (s - 1))
      (fun t => t ^ (-s)) hb hcont (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩)
    have hdiff : ((M + (j + 1) : ℕ) : ℝ) - ((M + j : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hdiff, div_one] at hmv
    have hle : ((M + (j + 1) : ℕ) : ℝ) ^ (-s) ≤ ξ ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (lt_trans ha hξ.1) hξ.2.le (by linarith)
    rw [hmv] at hle; refine hle.trans_eq ?_; ring
  have htel : ∀ n : ℕ, ∑ j ∈ Finset.range n,
      (1 / (s - 1)) * (((M + j : ℕ) : ℝ) ^ (1 - s) - ((M + (j + 1) : ℕ) : ℝ) ^ (1 - s)) ≤
      (1 / (s - 1)) * (M : ℝ) ^ (1 - s) := by
    intro n
    rw [← Finset.mul_sum]
    have hsum_t : ∑ j ∈ Finset.range n, (((M + j : ℕ) : ℝ) ^ (1 - s) - ((M + (j + 1) : ℕ) : ℝ) ^ (1 - s)) =
        (M : ℝ) ^ (1 - s) - ((M + n : ℕ) : ℝ) ^ (1 - s) := by
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hsum_t]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  have hrest_le : ∑' j : ℕ, ((M + (j + 1) : ℕ) : ℝ) ^ (-s) ≤ (1 / (s - 1)) * (M : ℝ) ^ (1 - s) := by
    refine hrest_sum.tsum_le_of_sum_range_le (fun n => ?_)
    exact (Finset.sum_le_sum (fun j _ => hstep j)).trans (htel n)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hfirst : (M : ℝ) ^ (-s) ≤ (M : ℝ) ^ (1 - s) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  linarith only [hfirst, hrest_le]

/-- Sharp two-sided Green-kernel bounds `c_G * β^(-s) * J^(1 - s) ≤ G(β, z) ≤ C_G * β^(-s) * J^(1 - s)`
and strict positivity `0 < G(β, z)`, valid for ALL `β ≥ b₀` and ALL `z : Fin d → ℤ`! -/
private lemma green_upper_bound {d : ℕ} (hd3 : 3 ≤ d) {β : ℝ} (hβ1 : 1 ≤ β) (z : Fin d → ℤ) :
    let s : ℝ := (d : ℝ) / 2
    let J : ℝ := 1 + TothGreen.radius z ^ 2 / β
    let C_G : ℝ := 2 ^ (s - 1) * (1 + 1 / (s - 1)) +
      Real.exp (d + 1 / 2) * (2 ^ (d + 2) * (Nat.factorial (d + 2) : ℝ)) * 4 * 2 ^ (s - 1)
    (∑' j : ℕ, TothGreen.kernel (((j : ℝ) + 1) * β) z) ≤ C_G * β ^ (-s) * J ^ (1 - s) := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  intro s J C_G
  have hs1 : 1 < s := by dsimp only [s]; linarith
  have hβ0 : 0 < β := by linarith
  have hJ1 : 1 ≤ J := by dsimp only [J]; linarith [show 0 ≤ TothGreen.radius z ^ 2 / β by positivity]
  have hJ0 : 0 < J := by linarith
  let C_tail1 : ℝ := 2 ^ (s - 1) * (1 + 1 / (s - 1))
  let C_near : ℝ := Real.exp (d + 1 / 2) * (2 ^ (d + 2) * (Nat.factorial (d + 2) : ℝ)) * 4 * 2 ^ (s - 1)
  have hGsum : Summable (fun j : ℕ => TothGreen.kernel (((j : ℝ) + 1) * β) z) := by
    have hp : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s) * β ^ (-s)) :=
      ((TothGreen.powers (by linarith : -s < -1))).mul_right _
    refine hp.of_nonneg_of_le (fun j => TothGreen.kernel_nn (by positivity) z) (fun j => ?_)
    have h1 := TothGreen.kernel_le (TothGreen.mesh_lower hβ1 j) z
    rw [Real.mul_rpow (by positivity) hβ0.le] at h1
    simpa [s, neg_div] using h1
  let M : ℕ := Nat.floor J
  have hM1 : 1 ≤ M := Nat.le_floor hJ1
  have hM_le : (M : ℝ) ≤ J := Nat.floor_le hJ0.le
  have hM_ge : J / 2 ≤ (M : ℝ) := by
    have h1 : J - 1 < (M : ℝ) := Nat.sub_one_lt_floor J
    have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith
  have hsplit := (hGsum.sum_add_tsum_nat_add (M - 1)).symm
  have htail_G : (∑' j : ℕ, TothGreen.kernel (((((j + (M - 1) : ℕ) : ℝ) + 1) * β)) z) ≤
      C_tail1 * β ^ (-s) * J ^ (1 - s) := by
    have htsum_tail := pseries_tail_from_le hs1 hM1
    have hle_pt : ∀ j : ℕ, TothGreen.kernel (((((j + (M - 1) : ℕ) : ℝ) + 1) * β)) z ≤
        β ^ (-s) * ((M + j : ℕ) : ℝ) ^ (-s) := by
      intro j
      have heq : ((j + (M - 1) : ℕ) : ℝ) + 1 = ((M + j : ℕ) : ℝ) := by
        have : j + (M - 1) + 1 = M + j := by omega
        exact_mod_cast this
      rw [heq]
      have h1 := TothGreen.kernel_le (one_le_mul_of_one_le_of_one_le
        (show (1 : ℝ) ≤ ((M + j : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ M + j by omega)) hβ1) z
      rw [Real.mul_rpow (by positivity) hβ0.le, show -(d : ℝ) / 2 = -s by dsimp only [s]; ring] at h1
      linarith only [h1]
    have hsum_rhs : Summable (fun j : ℕ => β ^ (-s) * ((M + j : ℕ) : ℝ) ^ (-s)) :=
      htsum_tail.1.mul_left _
    have hGsum_shift : Summable (fun j : ℕ => TothGreen.kernel (((((j + (M - 1) : ℕ) : ℝ) + 1) * β)) z) :=
      (summable_nat_add_iff (M - 1)).mpr hGsum
    calc ∑' j : ℕ, TothGreen.kernel (((((j + (M - 1) : ℕ) : ℝ) + 1) * β)) z
        ≤ ∑' j : ℕ, β ^ (-s) * ((M + j : ℕ) : ℝ) ^ (-s) := hGsum_shift.tsum_le_tsum hle_pt hsum_rhs
      _ = β ^ (-s) * ∑' j : ℕ, ((M + j : ℕ) : ℝ) ^ (-s) := tsum_mul_left
      _ ≤ β ^ (-s) * ((1 + 1 / (s - 1)) * (M : ℝ) ^ (1 - s)) :=
          mul_le_mul_of_nonneg_left htsum_tail.2 (by positivity)
      _ ≤ β ^ (-s) * ((1 + 1 / (s - 1)) * (J / 2) ^ (1 - s)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge (by linarith)) (by positivity)
      _ = C_tail1 * β ^ (-s) * J ^ (1 - s) := by
          rw [Real.div_rpow hJ0.le (by norm_num : (0 : ℝ) ≤ 2),
            show (2 : ℝ) ^ (1 - s) = ((2 : ℝ) ^ (s - 1))⁻¹ by
              rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring,
            div_inv_eq_mul]
          dsimp only [C_tail1]; ring
  have hnear_G : ∑ j ∈ Finset.range (M - 1), TothGreen.kernel (((j : ℝ) + 1) * β) z ≤
      C_near * β ^ (-s) * J ^ (1 - s) := by
    by_cases hM2 : M ≤ 1
    · have h0 : M - 1 = 0 := by omega
      rw [h0, Finset.range_zero, Finset.sum_empty]
      positivity
    · push Not at hM2
      have hR2_ge : β ≤ TothGreen.radius z ^ 2 := by
        have h2J : (2 : ℝ) ≤ J := (by exact_mod_cast hM2 : (2 : ℝ) ≤ (M : ℝ)).trans hM_le
        have : 1 ≤ TothGreen.radius z ^ 2 / β := by dsimp only [J] at h2J; linarith
        exact (one_le_div hβ0).mp this
      have hR_pos : 0 < TothGreen.radius z := by
        have : 0 < TothGreen.radius z ^ 2 := lt_of_lt_of_le hβ0 hR2_ge
        exact lt_of_le_of_ne (Real.sqrt_nonneg _) (fun h => by rw [← h] at this; norm_num at this)
      have hJ_le2R : J ≤ 2 * (TothGreen.radius z ^ 2 / β) := by
        have h1 : 1 ≤ TothGreen.radius z ^ 2 / β := (one_le_div hβ0).mpr hR2_ge
        dsimp only [J]; linarith
      have hterm : ∀ j ∈ Finset.range (M - 1),
          TothGreen.kernel (((j : ℝ) + 1) * β) z ≤
            Real.exp (d + 1 / 2) * (2 ^ (d + 2) * (Nat.factorial (d + 2) : ℝ)) *
              (((j : ℝ) + 1) * β) / TothGreen.radius z ^ (d + 2) := by
        intro j _
        have ht : 1 ≤ ((j : ℝ) + 1) * β := TothGreen.mesh_lower hβ1 j
        have ht0 : 0 < ((j : ℝ) + 1) * β := by linarith
        have hw := kernel_weighted_le (d + 2) ht z
        have h1le : TothGreen.radius z / Real.sqrt (((j : ℝ) + 1) * β) ≤
            1 + TothGreen.radius z / Real.sqrt (((j : ℝ) + 1) * β) := le_add_of_nonneg_left zero_le_one
        have hpow_le : (1 + TothGreen.radius z / Real.sqrt (((j : ℝ) + 1) * β)) ^ (-((d + 2 : ℕ) : ℝ)) ≤
            (TothGreen.radius z / Real.sqrt (((j : ℝ) + 1) * β)) ^ (-((d + 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1le (by linarith [Nat.cast_nonneg (α := ℝ) (d + 2)])
        have hsqrt_pow : Real.sqrt (((j : ℝ) + 1) * β) ^ (d + 2) = (((j : ℝ) + 1) * β) ^ (((d : ℝ) + 2) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht0.le]
          congr 1; push_cast; ring
        have hrew : (((j : ℝ) + 1) * β) ^ (-(d : ℝ) / 2) *
            (TothGreen.radius z / Real.sqrt (((j : ℝ) + 1) * β)) ^ (-((d + 2 : ℕ) : ℝ)) =
            (((j : ℝ) + 1) * β) / TothGreen.radius z ^ (d + 2) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div, hsqrt_pow,
            mul_div_assoc', ← Real.rpow_add ht0, show -(d : ℝ) / 2 + ((d : ℝ) + 2) / 2 = 1 by ring,
            Real.rpow_one]
        calc TothGreen.kernel (((j : ℝ) + 1) * β) z
            ≤ Real.exp (d + 1 / 2) * (2 ^ (d + 2) * (Nat.factorial (d + 2) : ℝ)) *
              ((((j : ℝ) + 1) * β) ^ (-(d : ℝ) / 2) *
                (1 + TothGreen.radius z / Real.sqrt (((j : ℝ) + 1) * β)) ^ (-((d + 2 : ℕ) : ℝ))) := by
                linarith only [hw]
          _ ≤ Real.exp (d + 1 / 2) * (2 ^ (d + 2) * (Nat.factorial (d + 2) : ℝ)) *
              ((((j : ℝ) + 1) * β) ^ (-(d : ℝ) / 2) *
                (TothGreen.radius z / Real.sqrt (((j : ℝ) + 1) * β)) ^ (-((d + 2 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
          _ = Real.exp (d + 1 / 2) * (2 ^ (d + 2) * (Nat.factorial (d + 2) : ℝ)) *
                (((j : ℝ) + 1) * β) / TothGreen.radius z ^ (d + 2) := by rw [hrew]; ring
      have hsum_j : ∑ j ∈ Finset.range (M - 1), (((j : ℝ) + 1) * β) ≤ J ^ 2 * β := by
        have h1 : ∀ j ∈ Finset.range (M - 1), ((j : ℝ) + 1) * β ≤ J * β := by
          intro j hj
          have hjl : j + 1 ≤ M := by have := Finset.mem_range.mp hj; omega
          have hjr : ((j : ℝ) + 1) ≤ J := (by exact_mod_cast hjl : ((j : ℝ) + 1) ≤ (M : ℝ)).trans hM_le
          exact mul_le_mul_of_nonneg_right hjr hβ0.le
        calc ∑ j ∈ Finset.range (M - 1), (((j : ℝ) + 1) * β)
            ≤ ∑ _j ∈ Finset.range (M - 1), (J * β) := Finset.sum_le_sum h1
          _ = ((M - 1 : ℕ) : ℝ) * (J * β) := by simp
          _ ≤ J * (J * β) := mul_le_mul_of_nonneg_right
              ((by exact_mod_cast Nat.sub_le M 1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ)).trans hM_le) (by positivity)
          _ = J ^ 2 * β := by ring
      have hR_conv : J ^ 2 * β / TothGreen.radius z ^ (d + 2) ≤ 4 * 2 ^ (s - 1) * β ^ (-s) * J ^ (1 - s) := by
        have hJ2 : J ^ 2 ≤ 4 * (TothGreen.radius z ^ 2 / β) ^ 2 := by
          calc J ^ 2 ≤ (2 * (TothGreen.radius z ^ 2 / β)) ^ 2 := pow_le_pow_left₀ hJ0.le hJ_le2R 2
            _ = 4 * (TothGreen.radius z ^ 2 / β) ^ 2 := by ring
        have hR_pow : (TothGreen.radius z ^ 2 / β) ^ (1 - s) =
            TothGreen.radius z ^ (2 - (d : ℝ)) * β ^ (s - 1) := by
          rw [Real.div_rpow (sq_nonneg _) hβ0.le, ← Real.rpow_natCast_mul hR_pos.le,
            Nat.cast_ofNat, show (2 : ℝ) * (1 - s) = 2 - (d : ℝ) by dsimp only [s]; ring,
            div_eq_mul_inv, ← Real.rpow_neg hβ0.le, show -(1 - s) = s - 1 by ring]
        have hcmp : (TothGreen.radius z ^ 2 / β) ^ (1 - s) ≤ (J / 2) ^ (1 - s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        have hcmp2 : (TothGreen.radius z ^ 2 / β) ^ (1 - s) ≤ 2 ^ (s - 1) * J ^ (1 - s) := by
          refine hcmp.trans_eq ?_
          rw [Real.div_rpow hJ0.le (by norm_num : (0 : ℝ) ≤ 2),
            show (2 : ℝ) ^ (1 - s) = ((2 : ℝ) ^ (s - 1))⁻¹ by
              rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring,
            div_inv_eq_mul]; ring
        have hR_alg : 4 * (TothGreen.radius z ^ 2 / β) ^ 2 * β / TothGreen.radius z ^ (d + 2) =
            4 * β ^ (-s) * (TothGreen.radius z ^ 2 / β) ^ (1 - s) := by
          rw [hR_pow, div_pow, show TothGreen.radius z ^ (d + 2) = TothGreen.radius z ^ (d : ℝ) * TothGreen.radius z ^ 2 by
              rw [Real.rpow_natCast, pow_add]]
          have hR24 : (TothGreen.radius z ^ 2) ^ 2 / (TothGreen.radius z ^ (d : ℝ) * TothGreen.radius z ^ 2) =
              TothGreen.radius z ^ (2 - (d : ℝ)) := by
            rw [Real.rpow_sub hR_pos, Real.rpow_two]
            have hne1 : TothGreen.radius z ^ 2 ≠ 0 := by positivity
            have hne2 : TothGreen.radius z ^ (d : ℝ) ≠ 0 := by positivity
            field_simp
          have hβ_eq : β ^ (-s) * β ^ (s - 1) = β⁻¹ := by
            rw [← Real.rpow_add hβ0, show -s + (s - 1) = -1 by ring, Real.rpow_neg_one]
          calc 4 * ((TothGreen.radius z ^ 2) ^ 2 / β ^ 2) * β / (TothGreen.radius z ^ (d : ℝ) * TothGreen.radius z ^ 2)
              = 4 * β⁻¹ * ((TothGreen.radius z ^ 2) ^ 2 / (TothGreen.radius z ^ (d : ℝ) * TothGreen.radius z ^ 2)) := by
                  have : β ≠ 0 := hβ0.ne'; field_simp
            _ = 4 * (β ^ (-s) * β ^ (s - 1)) * TothGreen.radius z ^ (2 - (d : ℝ)) := by rw [hβ_eq, hR24]
            _ = 4 * β ^ (-s) * (TothGreen.radius z ^ (2 - (d : ℝ)) * β ^ (s - 1)) := by ring
        calc J ^ 2 * β / TothGreen.radius z ^ (d + 2)
            ≤ 4 * (TothGreen.radius z ^ 2 / β) ^ 2 * β / TothGreen.radius z ^ (d + 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJ2 hβ0.le) (by positivity)
          _ = 4 * β ^ (-s) * (TothGreen.radius z ^ 2 / β) ^ (1 - s) := hR_alg
          _ ≤ 4 * β ^ (-s) * (2 ^ (s - 1) * J ^ (1 - s)) :=
              mul_le_mul_of_nonneg_left hcmp2 (by positivity)
          _ = 4 * 2 ^ (s - 1) * β ^ (-s) * J ^ (1 - s) := by ring
      calc ∑ j ∈ Finset.range (M - 1), TothGreen.kernel (((j : ℝ) + 1) * β) z
          ≤ ∑ j ∈ Finset.range (M - 1),
              (Real.exp (d + 1 / 2) * (2 ^ (d + 2) * (Nat.factorial (d + 2) : ℝ)) *
                (((j : ℝ) + 1) * β) / TothGreen.radius z ^ (d + 2)) := Finset.sum_le_sum hterm
        _ = (Real.exp (d + 1 / 2) * (2 ^ (d + 2) * (Nat.factorial (d + 2) : ℝ)) /
              TothGreen.radius z ^ (d + 2)) * ∑ j ∈ Finset.range (M - 1), (((j : ℝ) + 1) * β) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ (Real.exp (d + 1 / 2) * (2 ^ (d + 2) * (Nat.factorial (d + 2) : ℝ)) /
              TothGreen.radius z ^ (d + 2)) * (J ^ 2 * β) :=
              mul_le_mul_of_nonneg_left hsum_j (by positivity)
        _ = Real.exp (d + 1 / 2) * (2 ^ (d + 2) * (Nat.factorial (d + 2) : ℝ)) *
              (J ^ 2 * β / TothGreen.radius z ^ (d + 2)) := by ring
        _ ≤ Real.exp (d + 1 / 2) * (2 ^ (d + 2) * (Nat.factorial (d + 2) : ℝ)) *
              (4 * 2 ^ (s - 1) * β ^ (-s) * J ^ (1 - s)) :=
              mul_le_mul_of_nonneg_left hR_conv (by positivity)
        _ = C_near * β ^ (-s) * J ^ (1 - s) := by dsimp only [C_near]; ring
  rw [hsplit]
  have hcomb := sum_mono_pair hnear_G htail_G
  dsimp only [C_G, C_tail1, C_near] at hcomb ⊢; linarith only [hcomb]

theorem green_two_sided_bounds {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ b₀ c_G C_G : ℝ, 1 < b₀ ∧ 0 < c_G ∧ 0 < C_G ∧
      ∀ {β : ℝ}, b₀ ≤ β → ∀ z : Fin d → ℤ,
        let s : ℝ := (d : ℝ) / 2
        let J : ℝ := 1 + TothGreen.radius z ^ 2 / β
        let Gz : ℝ := ∑' j : ℕ, TothGreen.kernel (((j : ℝ) + 1) * β) z
        0 < Gz ∧
        c_G * β ^ (-s) * J ^ (1 - s) ≤ Gz ∧
        Gz ≤ C_G * β ^ (-s) * J ^ (1 - s) := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  let s : ℝ := (d : ℝ) / 2
  have hs1 : 1 < s := by dsimp only [s]; linarith
  obtain ⟨b₀, c₀, hb0, hc0, hlow⟩ := kernel_lower_of_ratio hd3
  let c_G : ℝ := c₀ * 3 * (8 : ℝ) ^ (-s)
  have hcG : 0 < c_G := by dsimp only [c_G]; positivity
  let C_G : ℝ := 2 ^ (s - 1) * (1 + 1 / (s - 1)) +
    Real.exp (d + 1 / 2) * (2 ^ (d + 2) * (Nat.factorial (d + 2) : ℝ)) * 4 * 2 ^ (s - 1)
  have hCG : 0 < C_G := by dsimp only [C_G]; positivity
  refine ⟨b₀, c_G, C_G, hb0, hcG, hCG, ?_⟩
  intro β hβ z _s J Gz
  have hβ1 : 1 ≤ β := hb0.le.trans hβ
  have hβ0 : 0 < β := by linarith
  have hJ1 : 1 ≤ J := by
    dsimp only [J]; linarith [show 0 ≤ TothGreen.radius z ^ 2 / β by positivity]
  have hJ0 : 0 < J := by linarith
  have hGsum : Summable (fun j : ℕ => TothGreen.kernel (((j : ℝ) + 1) * β) z) := by
    have hp : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s) * β ^ (-s)) :=
      ((TothGreen.powers (by linarith : -s < -1))).mul_right _
    refine hp.of_nonneg_of_le (fun j => TothGreen.kernel_nn (by positivity) z) (fun j => ?_)
    have h1 := TothGreen.kernel_le (TothGreen.mesh_lower hβ1 j) z
    rw [Real.mul_rpow (by positivity) hβ0.le] at h1
    simpa [s, neg_div] using h1
  have hlo_G : c_G * β ^ (-s) * J ^ (1 - s) ≤ Gz := by
    let lo : ℕ := Nat.ceil (4 * J)
    let hi : ℕ := Nat.floor (8 * J)
    have hlo_ge4 : 4 ≤ lo := by
      have : (4 : ℝ) ≤ (lo : ℝ) := by linarith [Nat.le_ceil (4 * J), hJ1]
      exact_mod_cast this
    have hlo_le : (lo : ℝ) < 4 * J + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhi_ge : 8 * J - 1 < (hi : ℝ) := Nat.sub_one_lt_floor (8 * J)
    have hhi_le : (hi : ℝ) ≤ 8 * J := Nat.floor_le (by positivity)
    have hcard_ge : 3 * J ≤ ((Finset.Icc lo hi).card : ℝ) := by
      have hlo_le_hi : lo ≤ hi := by
        have : (lo : ℝ) ≤ (hi : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.card_Icc]
      have heq : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
        rw [Nat.cast_sub (by omega : lo ≤ hi + 1)]; push_cast; ring
      linarith
    have hterm_lo : ∀ k ∈ Finset.Icc lo hi,
        c₀ * (8 : ℝ) ^ (-s) * β ^ (-s) * J ^ (-s) ≤ TothGreen.kernel ((k : ℝ) * β) z := by
      intro k hk
      have hk1 : lo ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ hi := (Finset.mem_Icc.mp hk).2
      have hk_ge4J : 4 * J ≤ (k : ℝ) := (Nat.le_ceil (4 * J)).trans (by exact_mod_cast hk1)
      have hk_le8J : (k : ℝ) ≤ 8 * J := (by exact_mod_cast hk2 : (k : ℝ) ≤ (hi : ℝ)).trans hhi_le
      have ht_ge : b₀ ≤ (k : ℝ) * β := by
        calc b₀ ≤ β := hβ
          _ = 1 * β := (one_mul β).symm
          _ ≤ (k : ℝ) * β := mul_le_mul_of_nonneg_right (by linarith) hβ0.le
      have hrat : TothGreen.radius z ^ 2 ≤ (k : ℝ) * β := by
        have h1 : TothGreen.radius z ^ 2 / β ≤ J := by dsimp only [J]; linarith
        have h2 : TothGreen.radius z ^ 2 ≤ J * β := (div_le_iff₀ hβ0).mp h1
        nlinarith
      have h1 := hlow ht_ge z hrat
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
      have h2 : (8 * J * β) ^ (-s) ≤ ((k : ℝ) * β) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul_of_nonneg_right hk_le8J hβ0.le) (by linarith)
      rw [Real.mul_rpow (by positivity) hβ0.le, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 8) hJ0.le] at h2
      have hneg : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
      rw [hneg] at h1
      calc c₀ * (8 : ℝ) ^ (-s) * β ^ (-s) * J ^ (-s)
          = c₀ * ((8 : ℝ) ^ (-s) * J ^ (-s) * β ^ (-s)) := by ring
        _ ≤ c₀ * ((k : ℝ) * β) ^ (-s) := mul_le_mul_of_nonneg_left h2 hc0.le
        _ ≤ TothGreen.kernel ((k : ℝ) * β) z := h1
    let Sfin : Finset ℕ := (Finset.Icc lo hi).image (fun k => k - 1)
    have hsum_le : ∑ j ∈ Sfin, TothGreen.kernel (((j : ℝ) + 1) * β) z ≤ Gz :=
      hGsum.sum_le_tsum Sfin (fun j _ => TothGreen.kernel_nn (by positivity) z)
    have hsum_rew : ∑ j ∈ Sfin, TothGreen.kernel (((j : ℝ) + 1) * β) z =
        ∑ k ∈ Finset.Icc lo hi, TothGreen.kernel ((k : ℝ) * β) z := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro k hk
        have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        have heq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk1]; push_cast; ring
        rw [heq]
      · intro a ha b hb hab
        have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
        have hb1 : 1 ≤ b := by have := (Finset.mem_Icc.mp hb).1; omega
        dsimp only at hab; omega
    calc c_G * β ^ (-s) * J ^ (1 - s)
        = (c₀ * (8 : ℝ) ^ (-s) * β ^ (-s) * J ^ (-s)) * (3 * J) := by
            dsimp only [c_G]
            rw [show (1 : ℝ) - s = -s + 1 by ring, Real.rpow_add hJ0, Real.rpow_one]; ring
      _ ≤ (c₀ * (8 : ℝ) ^ (-s) * β ^ (-s) * J ^ (-s)) * ((Finset.Icc lo hi).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard_ge (by positivity)
      _ = ∑ _k ∈ Finset.Icc lo hi, (c₀ * (8 : ℝ) ^ (-s) * β ^ (-s) * J ^ (-s)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ Finset.Icc lo hi, TothGreen.kernel ((k : ℝ) * β) z := Finset.sum_le_sum hterm_lo
      _ = ∑ j ∈ Sfin, TothGreen.kernel (((j : ℝ) + 1) * β) z := hsum_rew.symm
      _ ≤ Gz := hsum_le
  exact ⟨lt_of_lt_of_le (by positivity) hlo_G, hlo_G, green_upper_bound hd3 hβ1 z⟩


end
end TothOCW
