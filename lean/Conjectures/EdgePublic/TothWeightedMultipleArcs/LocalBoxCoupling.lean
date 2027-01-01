import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
import Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
import Conjectures.EdgePublic.TothWeightedMultipleArcs.TimeSplitRewire

/-!
  Step 4a for `TothWeightedMultipleArcs` (`LocalBoxCoupling`):
  1. Finite lattice boxes `boxVerts d R`, `boxEdges d R`, injective torus embeddings `shiftLat`,
     `shiftEdge` when `2 * R + 4 < l + 3`.
  2. Universal Poisson π-λ law-uniqueness theorem `measure_map_counts_eq` on `α → ℚ → ℕ`
     (for any `Fintype α`), which in ONE stroke yields:
     - translation invariance `Measure.map (Φ_ρ z) ρ = Measure.map (Φ_ρ 0) ρ`,
     - disjoint-box independence `Measure.map (Φ_ρ z₁, Φ_ρ z₂) ρ = (Measure.map (Φ_ρ z₁) ρ).prod (Measure.map (Φ_ρ z₂) ρ)`,
     - exact torus-to-infinite-volume law equality `Measure.map (Φ_ρ 0) ρ = Measure.map Φ_μ μ` when `t_end = β`!
  3. Diffuse-weight variance bound `var_local_sum_le`:
     `∫ w, (∑ z, u z * (g (Φ_ρ z w) - E))^2 ∂ρ ≤ M^2 * (4 * R + 1)^d * u_max`.
  4. Single-round nearest-neighbor path probability bound `seqAvg_path_prob_le` (`≤ (2 * d * t)^L / L!`)
     and finite-box TV continuity bound `seqAvg_subseq_tv_le` (`≤ M * S.card * |t₁ - t₂|`).
-/

namespace TothWeightedMultipleArcs.LocalBoxCoupling

open Finset MeasureTheory
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder
open TothWeightedMultipleArcs.TimeSplitLaw
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open scoped BigOperators Classical

noncomputable section

section BoxGeometry

abbrev LatV (d : ℕ) := Fin d → ℤ
abbrev LatE (d : ℕ) := LatV d × Fin d

def latTip {d : ℕ} (e : LatE d) : LatV d :=
  fun j => e.1 j + (if j = e.2 then 1 else 0)

def latTouches {d : ℕ} (e : LatE d) (x : LatV d) : Prop :=
  x = e.1 ∨ x = latTip e

def latSwap {d : ℕ} (e : LatE d) : Equiv.Perm (LatV d) :=
  Equiv.swap e.1 (latTip e)

/-- Lattice cube `[-R, R]^d ⊆ ℤ^d`. -/
def boxVerts (d R : ℕ) : Finset (LatV d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ))

/-- Directed edges anchored in `boxVerts d R`. -/
def boxEdges (d R : ℕ) : Finset (LatE d) :=
  boxVerts d R ×ˢ Finset.univ

lemma mem_boxVerts_iff {d R : ℕ} {x : LatV d} :
    x ∈ boxVerts d R ↔ ∀ c : Fin d, -(R : ℤ) ≤ x c ∧ x c ≤ (R : ℤ) := by
  simp [boxVerts, Fintype.mem_piFinset, Finset.mem_Icc]

lemma card_boxVerts (d R : ℕ) : (boxVerts d R).card = (2 * R + 1) ^ d := by
  unfold boxVerts
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

lemma card_boxEdges (d R : ℕ) : (boxEdges d R).card = (2 * R + 1) ^ d * d := by
  unfold boxEdges
  rw [Finset.card_product, card_boxVerts, Finset.card_univ, Fintype.card_fin]

lemma mem_boxEdges_of_touches_inner {d R : ℕ} {e : LatE d} {x : LatV d}
    (hx : x ∈ boxVerts d R) (ht : latTouches e x) : e ∈ boxEdges d (R + 1) := by
  rw [boxEdges, Finset.mem_product]
  refine ⟨?_, Finset.mem_univ _⟩
  rw [mem_boxVerts_iff] at hx ⊢
  intro c
  rcases ht with rfl | htip
  · have := hx c; omega
  · have hxc := hx c
    have hc : x c = e.1 c + (if c = e.2 then 1 else 0) := congrFun htip c
    split_ifs at hc <;> omega

/-- Torus shift of a lattice vertex by `z : X d l`. -/
def shiftLat {d l : ℕ} (z : TorusModel.X d l) (x : LatV d) : TorusModel.X d l :=
  fun i => z i + (x i : ZMod (l + 3))

/-- Torus shift of a lattice edge by `z : X d l`. -/
def shiftEdge {d l : ℕ} (z : TorusModel.X d l) (e : LatE d) : TorusModel.E d l :=
  (shiftLat z e.1, e.2)

lemma intCast_zmod_inj_of_abs_lt {L : ℕ} {a b : ℤ}
    (ha : -(L : ℤ) < 2 * a ∧ 2 * a < (L : ℤ))
    (hb : -(L : ℤ) < 2 * b ∧ 2 * b < (L : ℤ))
    (heq : (a : ZMod L) = (b : ZMod L)) : a = b := by
  have hsub : ((a - b : ℤ) : ZMod L) = 0 := by push_cast; exact sub_eq_zero.mpr heq
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  rcases hsub with ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst hk0; omega
  · have h1 : (L : ℤ) ≤ |(L : ℤ) * k| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg L)]
      have hk1 : (1 : ℤ) ≤ |k| := by
        rcases lt_or_gt_of_ne hk0 with hlt | hgt
        · rw [abs_of_neg hlt]; omega
        · rw [abs_of_pos hgt]; omega
      nlinarith
    have h2 : |a - b| < (L : ℤ) := by rw [abs_lt]; omega
    rw [← hk] at h1
    omega

lemma shiftLat_injOn_boxVerts {d l R : ℕ} (hR : 2 * R + 1 ≤ l + 2) (z : TorusModel.X d l) :
    Set.InjOn (shiftLat (d := d) (l := l) z) (boxVerts d R) := by
  intro x hx y hy heq
  rw [Finset.mem_coe, mem_boxVerts_iff] at hx hy
  funext c
  have hc : (x c : ZMod (l + 3)) = (y c : ZMod (l + 3)) := add_left_cancel (congrFun heq c)
  exact intCast_zmod_inj_of_abs_lt (L := l + 3)
    ⟨by have := (hx c).1; omega, by have := (hx c).2; omega⟩
    ⟨by have := (hy c).1; omega, by have := (hy c).2; omega⟩ hc

lemma shiftEdge_injOn_boxEdges {d l R : ℕ} (hR : 2 * R + 1 ≤ l + 2) (z : TorusModel.X d l) :
    Set.InjOn (shiftEdge (d := d) (l := l) z) (boxEdges d R) := by
  intro e₁ he₁ e₂ he₂ heq
  simp only [Finset.mem_coe, boxEdges, Finset.mem_product] at he₁ he₂
  have h1 : shiftLat z e₁.1 = shiftLat z e₂.1 := congrArg (fun p : TorusModel.E d l => p.1) heq
  have h2 : e₁.2 = e₂.2 := congrArg (fun p : TorusModel.E d l => p.2) heq
  exact Prod.ext (shiftLat_injOn_boxVerts hR z he₁.1 he₂.1 h1) h2

lemma shiftLat_latTip {d l : ℕ} (z : TorusModel.X d l) (e : LatE d) :
    shiftLat z (latTip e) = fun i => shiftLat z e.1 i + (if i = e.2 then 1 else 0) := by
  funext i
  dsimp only [shiftLat, latTip]
  split_ifs <;> simp [add_assoc]

lemma step_shiftEdge_apply {d l R : ℕ} (hR : 2 * (R + 1) + 1 ≤ l + 2)
    (z : TorusModel.X d l) {e : LatE d} (he : e ∈ boxEdges d R)
    {x : LatV d} (hx : x ∈ boxVerts d (R + 1)) :
    TorusModel.step d l (shiftEdge z e) (shiftLat z x) = shiftLat z (latSwap e x) := by
  have he1 : e.1 ∈ boxVerts d (R + 1) := by
    rw [boxEdges, Finset.mem_product] at he
    rw [mem_boxVerts_iff] at he ⊢
    intro c; have := he.1 c; omega
  have hetip : latTip e ∈ boxVerts d (R + 1) := by
    rw [boxEdges, Finset.mem_product] at he
    rw [mem_boxVerts_iff] at he ⊢
    intro c; dsimp only [latTip]; have := he.1 c; split_ifs <;> omega
  have hinj := shiftLat_injOn_boxVerts hR z
  dsimp only [TorusModel.step, shiftEdge, latSwap]
  rw [← shiftLat_latTip]
  by_cases h1 : x = e.1
  · subst h1; simp
  · by_cases h2 : x = latTip e
    · subst h2; simp
    · have h1' : shiftLat z x ≠ shiftLat z e.1 := fun h => h1 (hinj hx he1 h)
      have h2' : shiftLat z x ≠ shiftLat z (latTip e) := fun h => h2 (hinj hx hetip h)
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Number of `z₂ : X d l` whose shifted `R`-edge box overlaps `z₁`'s shifted `R`-edge box
is at most `(4 * R + 1)^d`. -/
lemma card_overlapping_boxEdges_le {d l R : ℕ} (z₁ : TorusModel.X d l) :
    (Finset.univ.filter (fun z₂ : TorusModel.X d l =>
      ¬ Disjoint ((boxEdges d R).image (shiftEdge z₁)) ((boxEdges d R).image (shiftEdge z₂)))).card ≤
      (4 * R + 1) ^ d := by
  let S := Finset.univ.filter (fun z₂ : TorusModel.X d l =>
    ¬ Disjoint ((boxEdges d R).image (shiftEdge z₁)) ((boxEdges d R).image (shiftEdge z₂)))
  have hsub : S ⊆ (boxVerts d (2 * R)).image (shiftLat z₁) := by
    intro z₂ hz₂
    have hnd := (Finset.mem_filter.mp hz₂).2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨u, hu1, hu2⟩
    rcases Finset.mem_image.mp hu1 with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨e₂, he₂, heq⟩
    have hv1 : e₁.1 ∈ boxVerts d R := (Finset.mem_product.mp he₁).1
    have hv2 : e₂.1 ∈ boxVerts d R := (Finset.mem_product.mp he₂).1
    rw [mem_boxVerts_iff] at hv1 hv2
    refine Finset.mem_image.mpr ⟨fun c => e₁.1 c - e₂.1 c, ?_, ?_⟩
    · rw [mem_boxVerts_iff]; intro c; have := hv1 c; have := hv2 c; omega
    · funext c
      have hc : z₂ c + (e₂.1 c : ZMod (l + 3)) = z₁ c + (e₁.1 c : ZMod (l + 3)) :=
        congrFun (congrArg Prod.fst heq) c
      dsimp only [shiftLat]
      push_cast
      linear_combination -hc
  calc S.card ≤ ((boxVerts d (2 * R)).image (shiftLat z₁)).card := Finset.card_le_card hsub
    _ ≤ (boxVerts d (2 * R)).card := Finset.card_image_le
    _ = (4 * R + 1) ^ d := by rw [card_boxVerts]; ring_nf

end BoxGeometry

section PoissonLawMatch

/-- **Universal Poisson π-λ Law-Uniqueness Lemma** on `α → ℚ → ℕ` (for finite `α`):
if two probability spaces carry rate-1 independent Poisson counting processes on `α × (0, t_end]`,
their induced laws on `α → ℚ → ℕ` (via `q ↦ count(0, q]`) are IDENTICAL! -/
theorem measure_map_counts_eq {α : Type} [Fintype α] [DecidableEq α]
    {t_end : ℝ} (ht_pos : 0 < t_end)
    {W₁ : Type} [MeasurableSpace W₁] (ρ₁ : Measure W₁) [IsProbabilityMeasure ρ₁]
    (C₁ : α → ℝ → ℝ → W₁ → ℕ)
    (hC₁_meas : ∀ a s t, Measurable (C₁ a s t))
    (hC₁_zero : ∀ a q w, q ≤ 0 → C₁ a 0 q w = 0)
    (hC₁_top : ∀ a q w, t_end ≤ q → C₁ a 0 q w = C₁ a 0 t_end w)
    (hC₁_add : ∀ a s m t w, s ≤ m → m ≤ t → C₁ a s t w = C₁ a s m w + C₁ a m t w)
    (hC₁_poiss : ∀ (n : ℕ) (e : Fin n → α) (s t : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ s i ∧ s i < t i ∧ t i ≤ t_end) →
      (∀ i j, i ≠ j → e i = e j → t i ≤ s j ∨ t j ≤ s i) →
      (ρ₁ {w | ∀ i, C₁ (e i) (s i) (t i) w = k i}).toReal =
        ∏ i, (Real.exp (-(t i - s i)) * (t i - s i) ^ k i / ((k i).factorial : ℝ)))
    {W₂ : Type} [MeasurableSpace W₂] (ρ₂ : Measure W₂) [IsProbabilityMeasure ρ₂]
    (C₂ : α → ℝ → ℝ → W₂ → ℕ)
    (hC₂_meas : ∀ a s t, Measurable (C₂ a s t))
    (hC₂_zero : ∀ a q w, q ≤ 0 → C₂ a 0 q w = 0)
    (hC₂_top : ∀ a q w, t_end ≤ q → C₂ a 0 q w = C₂ a 0 t_end w)
    (hC₂_add : ∀ a s m t w, s ≤ m → m ≤ t → C₂ a s t w = C₂ a s m w + C₂ a m t w)
    (hC₂_poiss : ∀ (n : ℕ) (e : Fin n → α) (s t : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ s i ∧ s i < t i ∧ t i ≤ t_end) →
      (∀ i j, i ≠ j → e i = e j → t i ≤ s j ∨ t j ≤ s i) →
      (ρ₂ {w | ∀ i, C₂ (e i) (s i) (t i) w = k i}).toReal =
        ∏ i, (Real.exp (-(t i - s i)) * (t i - s i) ^ k i / ((k i).factorial : ℝ))) :
    Measure.map (fun w (a : α) (q : ℚ) => C₁ a 0 (q : ℝ) w) ρ₁ =
      Measure.map (fun w (a : α) (q : ℚ) => C₂ a 0 (q : ℝ) w) ρ₂ := by
  let Φ₁ : W₁ → (α → ℚ → ℕ) := fun w a q => C₁ a 0 (q : ℝ) w
  let Φ₂ : W₂ → (α → ℚ → ℕ) := fun w a q => C₂ a 0 (q : ℝ) w
  have hΦ₁_m : Measurable Φ₁ :=
    measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun q => hC₁_meas a 0 (q : ℝ)
  have hΦ₂_m : Measurable Φ₂ :=
    measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun q => hC₂_meas a 0 (q : ℝ)
  -- Generating π-system on `α → ℚ → ℕ`: finite intersections of `{f | f a q = k}`!
  let Gen : Set (Set (α → ℚ → ℕ)) :=
    {S | ∃ (I : Finset (α × ℚ)) (v : α × ℚ → ℕ), S = {f | ∀ p ∈ I, f p.1 p.2 = v p}}
  have hpi : IsPiSystem Gen := by
    rintro _ ⟨I₁, v₁, rfl⟩ _ ⟨I₂, v₂, rfl⟩ hne
    rcases hne with ⟨f₀, hf₀1, hf₀2⟩
    refine ⟨I₁ ∪ I₂, fun p => f₀ p.1 p.2, ?_⟩
    ext f
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ p (hp1 | hp2)
      · exact (h1 p hp1).trans (hf₀1 p hp1).symm
      · exact (h2 p hp2).trans (hf₀2 p hp2).symm
    · intro h
      exact ⟨fun p hp1 => (h p (Or.inl hp1)).trans (hf₀1 p hp1),
        fun p hp2 => (h p (Or.inr hp2)).trans (hf₀2 p hp2)⟩
  have hgen : (inferInstance : MeasurableSpace (α → ℚ → ℕ)) = MeasurableSpace.generateFrom Gen := by
    apply le_antisymm
    · -- Every coordinate projection `f ↦ f a q` is `generateFrom Gen`-measurable:
      rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro S ⟨a, T, hT, rfl⟩
      -- `T` is a measurable set in `ℚ → ℕ`, whose σ-algebra is generated by coordinate sets `{g | g q = k}`:
      have hcoord : ∀ (q : ℚ) (k : ℕ), MeasurableSet[MeasurableSpace.generateFrom Gen]
          {f : α → ℚ → ℕ | f a q = k} := fun q k => by
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨{(a, q)}, fun _ => k, by ext f; simp⟩
      have hmap_m : Measurable[MeasurableSpace.generateFrom Gen] (fun (f : α → ℚ → ℕ) => f a) := by
        refine @measurable_pi_lambda _ _ _ (MeasurableSpace.generateFrom Gen) _ _ fun q => ?_
        intro U _
        have hpre : (fun f : α → ℚ → ℕ => f a q) ⁻¹' U = ⋃ k : {k : ℕ // k ∈ U}, {f | f a q = k.1} := by
          ext f; simp
        rw [hpre]
        exact @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom Gen) _ _ fun k => hcoord q k.1
      exact hmap_m hT
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨I, v, rfl⟩
      have heq : {f : α → ℚ → ℕ | ∀ p ∈ I, f p.1 p.2 = v p} =
          ⋂ p : I, {f : α → ℚ → ℕ | f p.1.1 p.1.2 = v p.1} := by ext f; simp
      rw [heq]
      exact MeasurableSet.iInter fun p =>
        ((measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)) (measurableSet_singleton _)
  have : IsProbabilityMeasure (Measure.map Φ₁ ρ₁) :=
    (Measure.isProbabilityMeasure_map_iff hΦ₁_m.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Measure.map Φ₂ ρ₂) :=
    (Measure.isProbabilityMeasure_map_iff hΦ₂_m.aemeasurable).mpr inferInstance
  refine Measure.ext_of_generateFrom_of_iUnion Gen (fun _ : ℕ => Set.univ) hgen hpi
    (Set.eq_univ_of_forall fun _ => Set.mem_iUnion.mpr ⟨0, Set.mem_univ _⟩)
    (fun _ => ⟨∅, fun _ => 0, by ext f; simp⟩) (fun _ => measure_ne_top _ _) fun S hS => ?_
  rcases hS with ⟨I, v, rfl⟩
  have hS_m : MeasurableSet {f : α → ℚ → ℕ | ∀ p ∈ I, f p.1 p.2 = v p} := by
    have heq : {f : α → ℚ → ℕ | ∀ p ∈ I, f p.1 p.2 = v p} =
        ⋂ p : I, {f : α → ℚ → ℕ | f p.1.1 p.1.2 = v p.1} := by ext f; simp
    rw [heq]
    exact MeasurableSet.iInter fun p =>
      ((measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)) (measurableSet_singleton _)
  rw [Measure.map_apply hΦ₁_m hS_m, Measure.map_apply hΦ₂_m hS_m]
  -- Collect all clamped times `min (max 0 (q : ℝ)) t_end` appearing in `I`, together with `0` and `t_end`:
  let clamp : ℚ → ℝ := fun q => min (max 0 (q : ℝ)) t_end
  let pts : Finset ℝ := ({0, t_end} : Finset ℝ) ∪ I.image (fun p => clamp p.2)
  have hpts_pos : 2 ≤ pts.card := by
    have hsub : ({0, t_end} : Finset ℝ) ⊆ pts := Finset.subset_union_left
    have hc : ({0, t_end} : Finset ℝ).card = 2 := Finset.card_pair ht_pos.ne
    exact hc ▸ Finset.card_le_card hsub
  set m := pts.card - 1
  have hm_pos : 0 < m := by omega
  have hpts_eq : pts.card = m + 1 := by omega
  let emb : Fin (m + 1) ↪o ℝ := pts.orderEmbOfFin hpts_eq
  have hemb_mem : ∀ r : Fin (m + 1), emb r ∈ pts := fun r => Finset.orderEmbOfFin_mem pts hpts_eq r
  have hpts_bounds : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ t_end := by
    intro x hx
    rcases Finset.mem_union.mp hx with h01 | himg
    · rcases Finset.mem_insert.mp h01 with rfl | ht
      · exact ⟨le_rfl, ht_pos.le⟩
      · rw [Finset.mem_singleton.mp ht]; exact ⟨ht_pos.le, le_rfl⟩
    · rcases Finset.mem_image.mp himg with ⟨p, _, rfl⟩
      exact ⟨le_min (le_max_left _ _) ht_pos.le, min_le_right _ _⟩
  have hemb_zero : emb ⟨0, Nat.succ_pos m⟩ = 0 := by
    have h0_mem : (0 : ℝ) ∈ pts := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    obtain ⟨r, hr⟩ : ∃ r, emb r = 0 := Set.mem_range.mp (by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr h0_mem)
    have hle1 : emb ⟨0, Nat.succ_pos m⟩ ≤ emb r := emb.monotone (Fin.zero_le r)
    have hle2 : 0 ≤ emb ⟨0, Nat.succ_pos m⟩ := (hpts_bounds _ (hemb_mem _)).1
    linarith
  have hemb_last : emb ⟨m, Nat.lt_succ_self m⟩ = t_end := by
    have ht_mem : t_end ∈ pts := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨r, hr⟩ : ∃ r, emb r = t_end := Set.mem_range.mp (by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr ht_mem)
    have hle1 : emb r ≤ emb ⟨m, Nat.lt_succ_self m⟩ := emb.monotone (Nat.le_of_lt_succ r.isLt)
    have hle2 : emb ⟨m, Nat.lt_succ_self m⟩ ≤ t_end := (hpts_bounds _ (hemb_mem _)).2
    linarith
  -- Index `idx(p) : Fin (m + 1)` of `clamp p.2` for each `p ∈ I`:
  have hclamp_ex : ∀ p ∈ I, ∃ r : Fin (m + 1), emb r = clamp p.2 := fun p hp => by
    have hmem : clamp p.2 ∈ pts := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    exact Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hmem)
  -- Telescoping sum helper for both `C₁` and `C₂`:
  have htele : ∀ {W : Type} (C : α → ℝ → ℝ → W → ℕ)
      (hzero : ∀ a q w, q ≤ 0 → C a 0 q w = 0)
      (htop : ∀ a q w, t_end ≤ q → C a 0 q w = C a 0 t_end w)
      (hadd : ∀ a s u t w, s ≤ u → u ≤ t → C a s t w = C a s u w + C a u t w)
      (a : α) (r : Fin (m + 1)) (w : W),
      C a 0 (emb r) w = ∑ k : Fin m, if k.val < r.val then C a (emb k.castSucc) (emb k.succ) w else 0 := by
    intro W C hzero _ hadd a r w
    rcases r with ⟨rv, hrv⟩
    induction rv with
    | zero =>
      have h0 : emb ⟨0, hrv⟩ = 0 := hemb_zero
      rw [h0, hzero a 0 w le_rfl]
      simp
    | succ rv ih =>
      have hprev : C a 0 (emb ⟨rv, by omega⟩) w =
          ∑ k : Fin m, if k.val < rv then C a (emb k.castSucc) (emb k.succ) w else 0 := ih (by omega)
      have hstep : C a 0 (emb ⟨rv + 1, hrv⟩) w =
          C a 0 (emb ⟨rv, by omega⟩) w + C a (emb ⟨rv, by omega⟩) (emb ⟨rv + 1, hrv⟩) w :=
        hadd a 0 (emb ⟨rv, by omega⟩) (emb ⟨rv + 1, hrv⟩) w
          (hpts_bounds _ (hemb_mem _)).1 (emb.monotone (by show rv ≤ rv + 1; omega))
      rw [hstep, hprev]
      let k₀ : Fin m := ⟨rv, by omega⟩
      have hsum_split : (∑ k : Fin m, if k.val < rv + 1 then C a (emb k.castSucc) (emb k.succ) w else 0) =
          (∑ k : Fin m, if k.val < rv then C a (emb k.castSucc) (emb k.succ) w else 0) +
          C a (emb k₀.castSucc) (emb k₀.succ) w := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k₀),
          ite_eq_left (show k₀.val < rv + 1 by dsimp only [k₀]; omega)]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k₀),
          ite_eq_right (show ¬ k₀.val < rv by dsimp only [k₀]; omega), add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k.val ≠ rv := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        by_cases hlt : k.val < rv
        · rw [ite_eq_left (by omega : k.val < rv + 1), ite_eq_left hlt]
        · rw [ite_eq_right (by omega : ¬ k.val < rv + 1), ite_eq_right hlt]
      exact hsum_split.symm
  -- Express `C a 0 (q : ℝ) w = C a 0 (clamp q) w` for both `C₁` and `C₂`:
  have hclamp_eq : ∀ {W : Type} (C : α → ℝ → ℝ → W → ℕ)
      (hzero : ∀ a q w, q ≤ 0 → C a 0 q w = 0)
      (htop : ∀ a q w, t_end ≤ q → C a 0 q w = C a 0 t_end w)
      (a : α) (q : ℚ) (w : W), C a 0 (q : ℝ) w = C a 0 (clamp q) w := by
    intro W C hzero htop a q w
    dsimp only [clamp]
    by_cases hq0 : (q : ℝ) ≤ 0
    · rw [max_eq_left hq0, min_eq_left ht_pos.le, hzero a _ w hq0, hzero a 0 w le_rfl]
    · rw [max_eq_right (le_of_not_ge hq0)]
      by_cases hqt : t_end ≤ (q : ℝ)
      · rw [min_eq_right hqt, htop a _ w hqt]
      · rw [min_eq_left (le_of_not_ge hqt)]
  -- Decompose the cylinder event over all valid increment arrays `Δ : α × Fin m → ℕ`:
  let Good (Δ : α × Fin m → ℕ) : Prop :=
    ∀ p : I, (∑ k : Fin m, if k.val < (hclamp_ex p.1 p.2).choose.val then Δ (p.1.1, k) else 0) = v p.1
  let evt1 (Δ : α × Fin m → ℕ) : Set W₁ :=
    {w | ∀ x : α × Fin m, C₁ x.1 (emb x.2.castSucc) (emb x.2.succ) w = Δ x}
  let evt2 (Δ : α × Fin m → ℕ) : Set W₂ :=
    {w | ∀ x : α × Fin m, C₂ x.1 (emb x.2.castSucc) (emb x.2.succ) w = Δ x}
  have hevt_eq : ∀ Δ : α × Fin m → ℕ, ρ₁ (evt1 Δ) = ρ₂ (evt2 Δ) := by
    intro Δ
    let n := Fintype.card (α × Fin m)
    let eN : Fin n ≃ α × Fin m := (Fintype.equivFin (α × Fin m)).symm
    have h1 := hC₁_poiss n (fun i => (eN i).1) (fun i => emb (eN i).2.castSucc)
      (fun i => emb (eN i).2.succ) (fun i => Δ (eN i))
      (fun i => ⟨(hpts_bounds _ (hemb_mem _)).1, emb.strictMono (by show (eN i).2.val < (eN i).2.val + 1; omega),
        (hpts_bounds _ (hemb_mem _)).2⟩)
      (fun i j hij heq => by
        have hne : (eN i).2 ≠ (eN j).2 := fun h => hij (eN.injective (Prod.ext heq h))
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · left; exact emb.monotone (show (eN i).2.val + 1 ≤ (eN j).2.val by omega)
        · right; exact emb.monotone (show (eN j).2.val + 1 ≤ (eN i).2.val by omega))
    have h2 := hC₂_poiss n (fun i => (eN i).1) (fun i => emb (eN i).2.castSucc)
      (fun i => emb (eN i).2.succ) (fun i => Δ (eN i))
      (fun i => ⟨(hpts_bounds _ (hemb_mem _)).1, emb.strictMono (by show (eN i).2.val < (eN i).2.val + 1; omega),
        (hpts_bounds _ (hemb_mem _)).2⟩)
      (fun i j hij heq => by
        have hne : (eN i).2 ≠ (eN j).2 := fun h => hij (eN.injective (Prod.ext heq h))
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · left; exact emb.monotone (show (eN i).2.val + 1 ≤ (eN j).2.val by omega)
        · right; exact emb.monotone (show (eN j).2.val + 1 ≤ (eN i).2.val by omega))
    have hs1 : {w | ∀ i : Fin n, C₁ (eN i).1 (emb (eN i).2.castSucc) (emb (eN i).2.succ) w = Δ (eN i)} = evt1 Δ := by
      ext w; simp only [evt1, Set.mem_setOf_eq]
      exact ⟨fun h x => by simpa using h (eN.symm x), fun h i => h (eN i)⟩
    have hs2 : {w | ∀ i : Fin n, C₂ (eN i).1 (emb (eN i).2.castSucc) (emb (eN i).2.succ) w = Δ (eN i)} = evt2 Δ := by
      ext w; simp only [evt2, Set.mem_setOf_eq]
      exact ⟨fun h x => by simpa using h (eN.symm x), fun h i => h (eN i)⟩
    rw [hs1] at h1; rw [hs2] at h2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ₁ _) (measure_ne_top ρ₂ _)).mp (h1.trans h2.symm)
  have hpre1 : Φ₁ ⁻¹' {f | ∀ p ∈ I, f p.1 p.2 = v p} = ⋃ Δ : {Δ : α × Fin m → ℕ // Good Δ}, evt1 Δ.1 := by
    ext w
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_iUnion, Φ₁, evt1, Good]
    constructor
    · intro hw
      refine ⟨⟨fun x => C₁ x.1 (emb x.2.castSucc) (emb x.2.succ) w, fun p => ?_⟩, fun _ => rfl⟩
      rw [← htele C₁ hC₁_zero hC₁_top hC₁_add p.1.1 (hclamp_ex p.1 p.2).choose w,
        (hclamp_ex p.1 p.2).choose_spec, ← hclamp_eq C₁ hC₁_zero hC₁_top p.1.1 p.1.2 w]
      exact hw p.1 p.2
    · rintro ⟨⟨Δ, hΔ⟩, hw⟩ p hp
      rw [hclamp_eq C₁ hC₁_zero hC₁_top p.1 p.2 w, ← (hclamp_ex p hp).choose_spec,
        htele C₁ hC₁_zero hC₁_top hC₁_add p.1 (hclamp_ex p hp).choose w]
      have hsum : (∑ k : Fin m, if k.val < (hclamp_ex p hp).choose.val then
            C₁ p.1 (emb k.castSucc) (emb k.succ) w else 0) =
          ∑ k : Fin m, if k.val < (hclamp_ex p hp).choose.val then Δ (p.1, k) else 0 :=
        Finset.sum_congr rfl fun k _ => by split_ifs; exact hw (p.1, k); rfl
      rw [hsum]; exact hΔ ⟨p, hp⟩
  have hpre2 : Φ₂ ⁻¹' {f | ∀ p ∈ I, f p.1 p.2 = v p} = ⋃ Δ : {Δ : α × Fin m → ℕ // Good Δ}, evt2 Δ.1 := by
    ext w
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_iUnion, Φ₂, evt2, Good]
    constructor
    · intro hw
      refine ⟨⟨fun x => C₂ x.1 (emb x.2.castSucc) (emb x.2.succ) w, fun p => ?_⟩, fun _ => rfl⟩
      rw [← htele C₂ hC₂_zero hC₂_top hC₂_add p.1.1 (hclamp_ex p.1 p.2).choose w,
        (hclamp_ex p.1 p.2).choose_spec, ← hclamp_eq C₂ hC₂_zero hC₂_top p.1.1 p.1.2 w]
      exact hw p.1 p.2
    · rintro ⟨⟨Δ, hΔ⟩, hw⟩ p hp
      rw [hclamp_eq C₂ hC₂_zero hC₂_top p.1 p.2 w, ← (hclamp_ex p hp).choose_spec,
        htele C₂ hC₂_zero hC₂_top hC₂_add p.1 (hclamp_ex p hp).choose w]
      have hsum : (∑ k : Fin m, if k.val < (hclamp_ex p hp).choose.val then
            C₂ p.1 (emb k.castSucc) (emb k.succ) w else 0) =
          ∑ k : Fin m, if k.val < (hclamp_ex p hp).choose.val then Δ (p.1, k) else 0 :=
        Finset.sum_congr rfl fun k _ => by split_ifs; exact hw (p.1, k); rfl
      rw [hsum]; exact hΔ ⟨p, hp⟩
  have hm1 : ∀ Δ, MeasurableSet (evt1 Δ) := fun Δ => by
    have : evt1 Δ = ⋂ x : α × Fin m, {w | C₁ x.1 (emb x.2.castSucc) (emb x.2.succ) w = Δ x} := by ext w; simp [evt1]
    rw [this]; exact MeasurableSet.iInter fun x => hC₁_meas x.1 _ _ (measurableSet_singleton _)
  have hm2 : ∀ Δ, MeasurableSet (evt2 Δ) := fun Δ => by
    have : evt2 Δ = ⋂ x : α × Fin m, {w | C₂ x.1 (emb x.2.castSucc) (emb x.2.succ) w = Δ x} := by ext w; simp [evt2]
    rw [this]; exact MeasurableSet.iInter fun x => hC₂_meas x.1 _ _ (measurableSet_singleton _)
  have hd1 : Pairwise (Function.onFun Disjoint fun Δ : {Δ : α × Fin m → ℕ // Good Δ} => evt1 Δ.1) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro w ha hb
    apply hab; apply Subtype.ext; funext x; exact (ha x).symm.trans (hb x)
  have hd2 : Pairwise (Function.onFun Disjoint fun Δ : {Δ : α × Fin m → ℕ // Good Δ} => evt2 Δ.1) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro w ha hb
    apply hab; apply Subtype.ext; funext x; exact (ha x).symm.trans (hb x)
  rw [hpre1, hpre2, measure_iUnion hd1 (fun Δ => hm1 Δ.1), measure_iUnion hd2 (fun Δ => hm2 Δ.1)]
  exact tsum_congr fun Δ => hevt_eq Δ.1

set_option maxHeartbeats 600000 in
/-- Diffuse-weight variance bound + translation invariance for ANY measurable local observable
`g : (boxEdges d R → ℚ → ℕ) → ℝ` bounded in `[0, M]` when `2 * R + 1 ≤ l + 2`. -/
theorem local_sum_mean_and_var {d l R : ℕ} (hR : 2 * R + 1 ≤ l + 2)
    {t_end : ℝ} (ht_pos : 0 < t_end)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ t_end ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 t_end) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    (g : (boxEdges d R → ℚ → ℕ) → ℝ) (hg_meas : Measurable g)
    {M : ℝ} (hg_nn : ∀ f, 0 ≤ g f) (hg_le : ∀ f, g f ≤ M)
    (u : TorusModel.X d l → ℝ) (hu_nn : ∀ z, 0 ≤ u z) (hu_sum : ∑ z : TorusModel.X d l, u z = 1)
    {u_max : ℝ} (hu_max : ∀ z, u z ≤ u_max) :
    let Φ : TorusModel.X d l → W0 → (boxEdges d R → ℚ → ℕ) := fun z w ed q =>
      ((Finset.range (N w)).filter (fun k => e w k = shiftEdge z ed.1 ∧ t w k ∈ Set.Ioc 0 (q : ℝ))).card
    let E0 : ℝ := ∫ w, g (Φ 0 w) ∂ρ
    (∀ z, Integrable (fun w => g (Φ z w)) ρ) ∧
    (∀ z, ∫ w, g (Φ z w) ∂ρ = E0) ∧
    Integrable (fun w => (∑ z : TorusModel.X d l, u z * g (Φ z w) - E0) ^ 2) ρ ∧
    ∫ w, (∑ z : TorusModel.X d l, u z * g (Φ z w) - E0) ^ 2 ∂ρ ≤ M ^ 2 * ((4 * R + 1 : ℝ) ^ d) * u_max := by
  intro Φ E0
  have hM_nn : 0 ≤ M := le_trans (hg_nn (fun _ _ => 0)) (hg_le (fun _ _ => 0))
  let C_z : TorusModel.X d l → boxEdges d R → ℝ → ℝ → W0 → ℕ := fun z ed a b w =>
    ((Finset.range (N w)).filter (fun k => e w k = shiftEdge z ed.1 ∧ t w k ∈ Set.Ioc a b)).card
  have hC_meas : ∀ z ed a b, Measurable (C_z z ed a b) := fun z ed a b => by
    have hm := hMeas (shiftEdge z ed.1) (Set.Ioc a b) measurableSet_Ioc
    convert hm using 1; funext w; dsimp only [C_z]; congr 1; ext k; simp
  have hC_zero : ∀ z ed q w, q ≤ 0 → C_z z ed 0 q w = 0 := fun z ed q w hq => by
    dsimp only [C_z]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ ⟨_, h1, h2⟩; linarith
  have hC_top : ∀ z ed q w, t_end ≤ q → C_z z ed 0 q w = C_z z ed 0 t_end w := fun z ed q w hq => by
    dsimp only [C_z]; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Ioc]
    constructor
    · rintro ⟨hkN, hke, hk0, _⟩; exact ⟨hkN, hke, hk0, (hOrd w k hkN).2.1⟩
    · rintro ⟨hkN, hke, hk0, hkt⟩; exact ⟨hkN, hke, hk0, le_trans hkt hq⟩
  have hC_add : ∀ z ed s m t' w, s ≤ m → m ≤ t' → C_z z ed s t' w = C_z z ed s m w + C_z z ed m t' w :=
    fun z ed s m t' w hsm hmt => by
      dsimp only [C_z]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_union, Set.mem_Ioc]
        constructor
        · rintro ⟨hk, hke, hks, hkt⟩
          by_cases hkm : t w k ≤ m
          · exact Or.inl ⟨hk, hke, hks, hkm⟩
          · exact Or.inr ⟨hk, hke, not_le.mp hkm, hkt⟩
        · rintro (⟨hk, hke, hks, hkm⟩ | ⟨hk, hke, hkm, hkt⟩)
          · exact ⟨hk, hke, hks, le_trans hkm hmt⟩
          · exact ⟨hk, hke, lt_of_le_of_lt hsm hkm, hkt⟩
      · rw [Finset.disjoint_left]; intro k h1 h2
        have a := (Finset.mem_filter.mp h1).2.2.2
        have b := (Finset.mem_filter.mp h2).2.2.1
        linarith
  have hC_poiss : ∀ z (n : ℕ) (ed : Fin n → boxEdges d R) (s t' : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ s i ∧ s i < t' i ∧ t' i ≤ t_end) →
      (∀ i j, i ≠ j → ed i = ed j → t' i ≤ s j ∨ t' j ≤ s i) →
      (ρ {w | ∀ i, C_z z (ed i) (s i) (t' i) w = k i}).toReal =
        ∏ i, (Real.exp (-(t' i - s i)) * (t' i - s i) ^ k i / ((k i).factorial : ℝ)) := by
    intro z n ed s t' k hst hdisj
    have h1 := hPoiss n (fun i => shiftEdge z (ed i).1) (fun i => Set.Ioc (s i) (t' i)) k
      (fun i => ⟨measurableSet_Ioc, fun x hx => ⟨lt_of_le_of_lt (hst i).1 hx.1, le_trans hx.2 (hst i).2.2⟩⟩)
      (fun i j hij heq => by
        have hed : ed i = ed j := Subtype.ext (shiftEdge_injOn_boxEdges hR z (ed i).2 (ed j).2 heq)
        rw [Set.disjoint_left]
        intro x hx1 hx2
        rcases hdisj i j hij hed with h | h <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2])
    have h1' : (ρ {w | ∀ i, C_z z (ed i) (s i) (t' i) w = k i}).toReal =
        ∏ i, let v := (volume (Set.Ioc (s i) (t' i))).toReal; Real.exp (-v) * v ^ k i / ((k i).factorial : ℝ) := by
      convert h1 using 3
      ext w; simp only [Set.mem_setOf_eq, C_z]
      exact forall_congr' fun i => iff_of_eq (by congr 2; ext r; simp)
    refine h1'.trans (Finset.prod_congr rfl fun i _ => ?_)
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hst i).2.1.le)]
  have hΦ_eq : ∀ z, Φ z = fun w ed (q : ℚ) => C_z z ed 0 (q : ℝ) w := fun _ => rfl
  have hΦ_m : ∀ z, Measurable (Φ z) := fun z => by
    rw [hΦ_eq z]
    exact measurable_pi_iff.mpr fun ed => measurable_pi_iff.mpr fun q => hC_meas z ed 0 (q : ℝ)
  have hg_int : ∀ z, Integrable (fun w => g (Φ z w)) ρ := fun z =>
    Integrable.of_bound (hg_meas.comp (hΦ_m z)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hg_nn _)]; exact hg_le _)
  -- Translation invariance of `Measure.map (Φ z) ρ`:
  have hmap_eq : ∀ z : TorusModel.X d l, Measure.map (Φ z) ρ = Measure.map (Φ 0) ρ := fun z => by
    rw [hΦ_eq z, hΦ_eq 0]
    exact measure_map_counts_eq ht_pos ρ (C_z z) (hC_meas z) (hC_zero z) (hC_top z) (hC_add z) (hC_poiss z)
      ρ (C_z 0) (hC_meas 0) (hC_zero 0) (hC_top 0) (hC_add 0) (hC_poiss 0)
  have hmean_eq : ∀ z : TorusModel.X d l, ∫ w, g (Φ z w) ∂ρ = E0 := by
    intro z
    have h1 : ∫ y, g y ∂(Measure.map (Φ z) ρ) = ∫ w, g (Φ z w) ∂ρ :=
      integral_map (hΦ_m z).aemeasurable hg_meas.aestronglyMeasurable
    have h2 : ∫ y, g y ∂(Measure.map (Φ 0) ρ) = ∫ w, g (Φ 0 w) ∂ρ :=
      integral_map (hΦ_m 0).aemeasurable hg_meas.aestronglyMeasurable
    change ∫ w, g (Φ z w) ∂ρ = ∫ w, g (Φ 0 w) ∂ρ
    rw [← h1, hmap_eq z, h2]
  -- Disjoint-box independence via `measure_map_counts_eq` on `boxEdges d R ⊕ boxEdges d R`:
  have hindep : ∀ z₁ z₂ : TorusModel.X d l,
      Disjoint ((boxEdges d R).image (shiftEdge z₁)) ((boxEdges d R).image (shiftEdge z₂)) →
      ∫ w, (g (Φ z₁ w) - E0) * (g (Φ z₂ w) - E0) ∂ρ = 0 := by
    intro z₁ z₂ hdisj_box
    let C_sum : boxEdges d R ⊕ boxEdges d R → ℝ → ℝ → W0 → ℕ := fun x a b w =>
      Sum.elim (fun e1 => C_z z₁ e1 a b w) (fun e2 => C_z z₂ e2 a b w) x
    let C_prod : boxEdges d R ⊕ boxEdges d R → ℝ → ℝ → W0 × W0 → ℕ := fun x a b ww =>
      Sum.elim (fun e1 => C_z z₁ e1 a b ww.1) (fun e2 => C_z z₂ e2 a b ww.2) x
    have hCp_poiss : ∀ (n : ℕ) (ed : Fin n → boxEdges d R ⊕ boxEdges d R)
        (s t' : Fin n → ℝ) (k : Fin n → ℕ),
        (∀ i, 0 ≤ s i ∧ s i < t' i ∧ t' i ≤ t_end) →
        (∀ i j, i ≠ j → ed i = ed j → t' i ≤ s j ∨ t' j ≤ s i) →
        ((ρ.prod ρ) {ww | ∀ i, C_prod (ed i) (s i) (t' i) ww = k i}).toReal =
          ∏ i, (Real.exp (-(t' i - s i)) * (t' i - s i) ^ k i / ((k i).factorial : ℝ)) := by
      intro n ed s t' k hst hdisj
      let I₁ : Finset (Fin n) := Finset.univ.filter (fun i => (ed i).isLeft)
      let I₂ : Finset (Fin n) := Finset.univ.filter (fun i => !(ed i).isLeft)
      let A₁ : Set W0 := {w | ∀ i : I₁, match ed i.1 with | Sum.inl e1 => C_z z₁ e1 (s i.1) (t' i.1) w = k i.1 | Sum.inr _ => True}
      let A₂ : Set W0 := {w | ∀ i : I₂, match ed i.1 with | Sum.inl _ => True | Sum.inr e2 => C_z z₂ e2 (s i.1) (t' i.1) w = k i.1}
      have hset : {ww : W0 × W0 | ∀ i, C_prod (ed i) (s i) (t' i) ww = k i} = A₁ ×ˢ A₂ := by
        ext ⟨w₁, w₂⟩
        simp only [Set.mem_setOf_eq, Set.mem_prod, A₁, A₂, C_prod]
        constructor
        · intro h
          refine ⟨fun i => ?_, fun i => ?_⟩
          · have hi := h i.1; cases he : ed i.1 with | inl e1 => simpa [he] using hi | inr e2 => trivial
          · have hi := h i.1; cases he : ed i.1 with | inl e1 => trivial | inr e2 => simpa [he] using hi
        · rintro ⟨h1, h2⟩ i
          cases he : ed i with
          | inl e1 =>
            have := h1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [he]⟩⟩
            simpa [he] using this
          | inr e2 =>
            have := h2 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [he]⟩⟩
            simpa [he] using this
      rw [hset, Measure.prod_prod, ENNReal.toReal_mul]
      let e1Equiv : Fin I₁.card ≃ I₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₁)).symm
      let e2Equiv : Fin I₂.card ≃ I₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₂)).symm
      have hA1 : (ρ A₁).toReal = ∏ i ∈ I₁, (Real.exp (-(t' i - s i)) * (t' i - s i) ^ k i / ((k i).factorial : ℝ)) := by
        have hleft : ∀ i : I₁, ∃ x : boxEdges d R, ed i.1 = Sum.inl x := fun i => by
          have hi := (Finset.mem_filter.mp i.2).2
          cases h : ed i.1 with
          | inl x => exact ⟨x, rfl⟩
          | inr _ => simp [h] at hi
        let ed1 : Fin I₁.card → boxEdges d R := fun r => (hleft (e1Equiv r)).choose
        have hed1_spec : ∀ r, ed (e1Equiv r).1 = Sum.inl (ed1 r) := fun r => (hleft (e1Equiv r)).choose_spec
        have hEq1 : A₁ = {w | ∀ r : Fin I₁.card, C_z z₁ (ed1 r) (s (e1Equiv r).1) (t' (e1Equiv r).1) w = k (e1Equiv r).1} := by
          ext w; simp only [A₁, Set.mem_setOf_eq]
          constructor
          · intro h r; have := h (e1Equiv r); simpa [hed1_spec r] using this
          · intro h i
            have := h (e1Equiv.symm i)
            have hspec := hed1_spec (e1Equiv.symm i)
            rw [e1Equiv.apply_symm_apply] at hspec this
            simpa [hspec] using this
        rw [hEq1, hC_poiss z₁ I₁.card ed1 (fun r => s (e1Equiv r).1) (fun r => t' (e1Equiv r).1)
          (fun r => k (e1Equiv r).1) (fun r => hst (e1Equiv r).1) (fun r₁ r₂ hr heq =>
            hdisj _ _ (fun h => hr (e1Equiv.injective (Subtype.ext h)))
              (by rw [hed1_spec r₁, hed1_spec r₂, heq]))]
        rw [← Finset.prod_attach I₁]
        exact Fintype.prod_equiv e1Equiv _ _ (fun _ => rfl)
      have hA2 : (ρ A₂).toReal = ∏ i ∈ I₂, (Real.exp (-(t' i - s i)) * (t' i - s i) ^ k i / ((k i).factorial : ℝ)) := by
        have hright : ∀ i : I₂, ∃ x : boxEdges d R, ed i.1 = Sum.inr x := fun i => by
          have hi := (Finset.mem_filter.mp i.2).2
          cases h : ed i.1 with
          | inl _ => simp [h] at hi
          | inr x => exact ⟨x, rfl⟩
        let ed2 : Fin I₂.card → boxEdges d R := fun r => (hright (e2Equiv r)).choose
        have hed2_spec : ∀ r, ed (e2Equiv r).1 = Sum.inr (ed2 r) := fun r => (hright (e2Equiv r)).choose_spec
        have hEq2 : A₂ = {w | ∀ r : Fin I₂.card, C_z z₂ (ed2 r) (s (e2Equiv r).1) (t' (e2Equiv r).1) w = k (e2Equiv r).1} := by
          ext w; simp only [A₂, Set.mem_setOf_eq]
          constructor
          · intro h r; have := h (e2Equiv r); simpa [hed2_spec r] using this
          · intro h i
            have := h (e2Equiv.symm i)
            have hspec := hed2_spec (e2Equiv.symm i)
            rw [e2Equiv.apply_symm_apply] at hspec this
            simpa [hspec] using this
        rw [hEq2, hC_poiss z₂ I₂.card ed2 (fun r => s (e2Equiv r).1) (fun r => t' (e2Equiv r).1)
          (fun r => k (e2Equiv r).1) (fun r => hst (e2Equiv r).1) (fun r₁ r₂ hr heq =>
            hdisj _ _ (fun h => hr (e2Equiv.injective (Subtype.ext h)))
              (by rw [hed2_spec r₁, hed2_spec r₂, heq]))]
        rw [← Finset.prod_attach I₂]
        exact Fintype.prod_equiv e2Equiv _ _ (fun _ => rfl)
      rw [hA1, hA2, ← Finset.prod_union]
      · have hunion : I₁ ∪ I₂ = Finset.univ := by ext i; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; cases (ed i).isLeft <;> simp
        rw [hunion]
      · rw [Finset.disjoint_left]; intro i h1 h2
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        simp [a] at b
    have hCs_poiss : ∀ (n : ℕ) (ed : Fin n → boxEdges d R ⊕ boxEdges d R)
        (s t' : Fin n → ℝ) (k : Fin n → ℕ),
        (∀ i, 0 ≤ s i ∧ s i < t' i ∧ t' i ≤ t_end) →
        (∀ i j, i ≠ j → ed i = ed j → t' i ≤ s j ∨ t' j ≤ s i) →
        (ρ {w | ∀ i, C_sum (ed i) (s i) (t' i) w = k i}).toReal =
          ∏ i, (Real.exp (-(t' i - s i)) * (t' i - s i) ^ k i / ((k i).factorial : ℝ)) := by
      intro n ed s t' k hst hdisj
      let uEd : Fin n → TorusModel.E d l := fun i =>
        Sum.elim (fun e1 => shiftEdge z₁ e1.1) (fun e2 => shiftEdge z₂ e2.1) (ed i)
      have h1 := hPoiss n uEd (fun i => Set.Ioc (s i) (t' i)) k
        (fun i => ⟨measurableSet_Ioc, fun x hx => ⟨lt_of_le_of_lt (hst i).1 hx.1, le_trans hx.2 (hst i).2.2⟩⟩)
        (fun i j hij heq => by
          have hed : ed i = ed j := by
            cases h1 : ed i with
            | inl e1 =>
              cases h2 : ed j with
              | inl e1' =>
                dsimp only [uEd] at heq; rw [h1, h2] at heq; dsimp only [Sum.elim] at heq
                exact congrArg Sum.inl (Subtype.ext (shiftEdge_injOn_boxEdges hR z₁ e1.2 e1'.2 heq))
              | inr e2' =>
                dsimp only [uEd] at heq; rw [h1, h2] at heq; dsimp only [Sum.elim] at heq
                exfalso
                exact Finset.disjoint_left.mp hdisj_box (Finset.mem_image_of_mem _ e1.2)
                  (heq ▸ Finset.mem_image_of_mem _ e2'.2)
            | inr e2 =>
              cases h2 : ed j with
              | inl e1' =>
                dsimp only [uEd] at heq; rw [h1, h2] at heq; dsimp only [Sum.elim] at heq
                exfalso
                exact Finset.disjoint_left.mp hdisj_box (Finset.mem_image_of_mem _ e1'.2)
                  (heq.symm ▸ Finset.mem_image_of_mem _ e2.2)
              | inr e2' =>
                dsimp only [uEd] at heq; rw [h1, h2] at heq; dsimp only [Sum.elim] at heq
                exact congrArg Sum.inr (Subtype.ext (shiftEdge_injOn_boxEdges hR z₂ e2.2 e2'.2 heq))
          rw [Set.disjoint_left]; intro x hx1 hx2
          rcases hdisj i j hij hed with h | h <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2])
      have h1' : (ρ {w | ∀ i, C_sum (ed i) (s i) (t' i) w = k i}).toReal =
          ∏ i, let v := (volume (Set.Ioc (s i) (t' i))).toReal; Real.exp (-v) * v ^ k i / ((k i).factorial : ℝ) := by
        convert h1 using 3
        ext w; simp only [Set.mem_setOf_eq, C_sum, uEd]
        exact forall_congr' fun i => by cases ed i <;> exact iff_of_eq (by simp only [Sum.elim, C_z]; congr 2)
      refine h1'.trans (Finset.prod_congr rfl fun i _ => ?_)
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hst i).2.1.le)]
    have hlaw := measure_map_counts_eq ht_pos ρ C_sum
      (fun x a b => by cases x with | inl e1 => exact hC_meas z₁ e1 a b | inr e2 => exact hC_meas z₂ e2 a b)
      (fun x q w hq => by cases x with | inl e1 => exact hC_zero z₁ e1 q w hq | inr e2 => exact hC_zero z₂ e2 q w hq)
      (fun x q w hq => by cases x with | inl e1 => exact hC_top z₁ e1 q w hq | inr e2 => exact hC_top z₂ e2 q w hq)
      (fun x a m b w h1 h2 => by cases x with | inl e1 => exact hC_add z₁ e1 a m b w h1 h2 | inr e2 => exact hC_add z₂ e2 a m b w h1 h2)
      hCs_poiss (ρ.prod ρ) C_prod
      (fun x a b => by cases x with
        | inl e1 => exact (hC_meas z₁ e1 a b).comp measurable_fst
        | inr e2 => exact (hC_meas z₂ e2 a b).comp measurable_snd)
      (fun x q ww hq => by cases x with | inl e1 => exact hC_zero z₁ e1 q ww.1 hq | inr e2 => exact hC_zero z₂ e2 q ww.2 hq)
      (fun x q ww hq => by cases x with | inl e1 => exact hC_top z₁ e1 q ww.1 hq | inr e2 => exact hC_top z₂ e2 q ww.2 hq)
      (fun x a m b ww h1 h2 => by cases x with | inl e1 => exact hC_add z₁ e1 a m b ww.1 h1 h2 | inr e2 => exact hC_add z₂ e2 a m b ww.2 h1 h2)
      hCp_poiss
    let G : ((boxEdges d R ⊕ boxEdges d R) → ℚ → ℕ) → ℝ := fun f =>
      (g (fun e1 q => f (Sum.inl e1) q) - E0) * (g (fun e2 q => f (Sum.inr e2) q) - E0)
    have hG_m : Measurable G :=
      ((hg_meas.comp (measurable_pi_iff.mpr fun e1 => measurable_pi_iff.mpr fun q =>
        (measurable_pi_apply q).comp (measurable_pi_apply (Sum.inl e1)))).sub measurable_const).mul
      ((hg_meas.comp (measurable_pi_iff.mpr fun e2 => measurable_pi_iff.mpr fun q =>
        (measurable_pi_apply q).comp (measurable_pi_apply (Sum.inr e2)))).sub measurable_const)
    have hmap1 : Measurable (fun w (x : boxEdges d R ⊕ boxEdges d R) (q : ℚ) => C_sum x 0 (q : ℝ) w) :=
      measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun q => by
        cases x with | inl e1 => exact hC_meas z₁ e1 0 (q : ℝ) | inr e2 => exact hC_meas z₂ e2 0 (q : ℝ)
    have hmap2 : Measurable (fun ww (x : boxEdges d R ⊕ boxEdges d R) (q : ℚ) => C_prod x 0 (q : ℝ) ww) :=
      measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun q => by
        cases x with
        | inl e1 => exact (hC_meas z₁ e1 0 (q : ℝ)).comp measurable_fst
        | inr e2 => exact (hC_meas z₂ e2 0 (q : ℝ)).comp measurable_snd
    have h1 : ∫ y, G y ∂(Measure.map (fun w (x : boxEdges d R ⊕ boxEdges d R) (q : ℚ) => C_sum x 0 (q : ℝ) w) ρ) =
        ∫ w, G (fun x q => C_sum x 0 (q : ℝ) w) ∂ρ :=
      integral_map hmap1.aemeasurable hG_m.aestronglyMeasurable
    have h2 : ∫ y, G y ∂(Measure.map (fun ww (x : boxEdges d R ⊕ boxEdges d R) (q : ℚ) => C_prod x 0 (q : ℝ) ww) (ρ.prod ρ)) =
        ∫ ww, G (fun x q => C_prod x 0 (q : ℝ) ww) ∂(ρ.prod ρ) :=
      integral_map hmap2.aemeasurable hG_m.aestronglyMeasurable
    have heq_int : ∫ w, (g (Φ z₁ w) - E0) * (g (Φ z₂ w) - E0) ∂ρ =
        ∫ ww, (g (Φ z₁ ww.1) - E0) * (g (Φ z₂ ww.2) - E0) ∂(ρ.prod ρ) := by
      rw [hΦ_eq z₁, hΦ_eq z₂]
      change ∫ w, G (fun x q => C_sum x 0 (q : ℝ) w) ∂ρ =
          ∫ ww, G (fun x q => C_prod x 0 (q : ℝ) ww) ∂(ρ.prod ρ)
      exact h1.symm.trans (by rw [hlaw]; exact h2)
    rw [heq_int, integral_prod_mul (fun w => g (Φ z₁ w) - E0) (fun w => g (Φ z₂ w) - E0)]
    rw [integral_sub (hg_int z₁) (integrable_const E0), integral_const, probReal_univ, one_smul,
      hmean_eq z₁, sub_self, zero_mul]
  -- Assemble the variance bound!
  have hE0_bounds : 0 ≤ E0 ∧ E0 ≤ M := by
    refine ⟨integral_nonneg fun w => hg_nn _, ?_⟩
    calc E0 ≤ ∫ _w, M ∂ρ := integral_mono (hg_int 0) (integrable_const M) fun w => hg_le _
      _ = M := by rw [integral_const, probReal_univ, one_smul]
  have hsub_le_M : ∀ z w, |g (Φ z w) - E0| ≤ M := fun z w => by
    rw [abs_le]; constructor <;> linarith [hg_nn (Φ z w), hg_le (Φ z w), hE0_bounds.1, hE0_bounds.2]
  have hpair_int : ∀ z₁ z₂, Integrable (fun w => (g (Φ z₁ w) - E0) * (g (Φ z₂ w) - E0)) ρ := fun z₁ z₂ =>
    Integrable.of_bound
      ((((hg_meas.comp (hΦ_m z₁)).sub measurable_const).mul
        ((hg_meas.comp (hΦ_m z₂)).sub measurable_const)).aestronglyMeasurable) (M ^ 2)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hsub_le_M z₁ w) (hsub_le_M z₂ w) (abs_nonneg _) hM_nn)
  have hexp : ∀ w, (∑ z : TorusModel.X d l, u z * g (Φ z w) - E0) ^ 2 =
      ∑ z₁ : TorusModel.X d l, ∑ z₂ : TorusModel.X d l,
        (u z₁ * u z₂) * ((g (Φ z₁ w) - E0) * (g (Φ z₂ w) - E0)) := by
    intro w
    have hdiff : (∑ z : TorusModel.X d l, u z * g (Φ z w)) - E0 =
        ∑ z : TorusModel.X d l, u z * (g (Φ z w) - E0) := by
      have hE0_sum : E0 = ∑ z : TorusModel.X d l, u z * E0 := by rw [← Finset.sum_mul, hu_sum, one_mul]
      conv_lhs => rw [hE0_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hdiff, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => by ring
  have hvar_int : Integrable (fun w => (∑ z : TorusModel.X d l, u z * g (Φ z w) - E0) ^ 2) ρ := by
    simp_rw [hexp]
    exact integrable_finset_sum _ fun z₁ _ => integrable_finset_sum _ fun z₂ _ =>
      (hpair_int z₁ z₂).const_mul _
  refine ⟨hg_int, hmean_eq, hvar_int, ?_⟩
  simp_rw [hexp]
  rw [integral_finset_sum _ fun z₁ _ => integrable_finset_sum _ fun z₂ _ => (hpair_int z₁ z₂).const_mul _]
  have hper_z1 : ∀ z₁ : TorusModel.X d l,
      ∫ w, (∑ z₂ : TorusModel.X d l, (u z₁ * u z₂) * ((g (Φ z₁ w) - E0) * (g (Φ z₂ w) - E0))) ∂ρ ≤
        u z₁ * (M ^ 2 * ((4 * R + 1 : ℝ) ^ d) * u_max) := by
    intro z₁
    rw [integral_finset_sum _ fun z₂ _ => (hpair_int z₁ z₂).const_mul _]
    simp_rw [integral_const_mul]
    let Ov := Finset.univ.filter (fun z₂ : TorusModel.X d l =>
      ¬ Disjoint ((boxEdges d R).image (shiftEdge z₁)) ((boxEdges d R).image (shiftEdge z₂)))
    have hle_ov : ∑ z₂ : TorusModel.X d l,
          u z₁ * u z₂ * ∫ w, (g (Φ z₁ w) - E0) * (g (Φ z₂ w) - E0) ∂ρ ≤
        ∑ z₂ ∈ Ov, u z₁ * u_max * M ^ 2 := by
      have hzero_out : ∑ z₂ : TorusModel.X d l,
            u z₁ * u z₂ * ∫ w, (g (Φ z₁ w) - E0) * (g (Φ z₂ w) - E0) ∂ρ =
          ∑ z₂ ∈ Ov, u z₁ * u z₂ * ∫ w, (g (Φ z₁ w) - E0) * (g (Φ z₂ w) - E0) ∂ρ := by
        dsimp only [Ov]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        by_cases hnd : ¬ Disjoint ((boxEdges d R).image (shiftEdge z₁)) ((boxEdges d R).image (shiftEdge z₂))
        · rw [ite_eq_left hnd]
        · rw [ite_eq_right hnd, hindep z₁ z₂ (not_not.mp hnd), mul_zero]
      rw [hzero_out]
      refine Finset.sum_le_sum fun z₂ _ => ?_
      have hint_le : ∫ w, (g (Φ z₁ w) - E0) * (g (Φ z₂ w) - E0) ∂ρ ≤ M ^ 2 := by
        calc _ ≤ ∫ _w, M ^ 2 ∂ρ := integral_mono (hpair_int z₁ z₂) (integrable_const _) fun w => by
              calc (g (Φ z₁ w) - E0) * (g (Φ z₂ w) - E0)
                  ≤ |(g (Φ z₁ w) - E0) * (g (Φ z₂ w) - E0)| := le_abs_self _
                _ = |g (Φ z₁ w) - E0| * |g (Φ z₂ w) - E0| := abs_mul _ _
                _ ≤ M * M := mul_le_mul (hsub_le_M z₁ w) (hsub_le_M z₂ w) (abs_nonneg _) hM_nn
                _ = M ^ 2 := (sq M).symm
          _ = M ^ 2 := by rw [integral_const, probReal_univ, one_smul]
      have hu_le : u z₁ * u z₂ ≤ u z₁ * u_max := mul_le_mul_of_nonneg_left (hu_max z₂) (hu_nn z₁)
      have hu_max_nn : 0 ≤ u_max := le_trans (hu_nn 0) (hu_max 0)
      calc u z₁ * u z₂ * ∫ w, (g (Φ z₁ w) - E0) * (g (Φ z₂ w) - E0) ∂ρ
          ≤ u z₁ * u z₂ * M ^ 2 := mul_le_mul_of_nonneg_left hint_le (mul_nonneg (hu_nn z₁) (hu_nn z₂))
        _ ≤ u z₁ * u_max * M ^ 2 := mul_le_mul_of_nonneg_right hu_le (sq_nonneg M)
    refine hle_ov.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Ov.card : ℝ) ≤ (4 * R + 1 : ℝ) ^ d := by
      have := card_overlapping_boxEdges_le (d := d) (l := l) (R := R) z₁
      exact_mod_cast this
    have hu_max_nn : 0 ≤ u_max := le_trans (hu_nn 0) (hu_max 0)
    calc (Ov.card : ℝ) * (u z₁ * u_max * M ^ 2)
        ≤ (4 * R + 1 : ℝ) ^ d * (u z₁ * u_max * M ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg (hu_nn z₁) hu_max_nn) (sq_nonneg M))
      _ = u z₁ * (M ^ 2 * (4 * R + 1 : ℝ) ^ d * u_max) := by ring
  calc _ ≤ ∑ z₁ : TorusModel.X d l, u z₁ * (M ^ 2 * (4 * R + 1 : ℝ) ^ d * u_max) :=
        Finset.sum_le_sum fun z₁ _ => hper_z1 z₁
    _ = M ^ 2 * (4 * R + 1 : ℝ) ^ d * u_max := by rw [← Finset.sum_mul, hu_sum, one_mul]

end PoissonLawMatch

section PathAndTVBounds

/-- Torus edge touching predicate: `x` is either endpoint of `e : E d l`. -/
def torTouches {d l : ℕ} (e : TorusModel.E d l) (x : TorusModel.X d l) : Prop :=
  x = e.1 ∨ x = fun i => e.1 i + (if i = e.2 then 1 else 0)

/-- The finite set of torus edges touching a vertex `x` has cardinality at most `2 * d`. -/
lemma card_torTouches_le {d l : ℕ} (x : TorusModel.X d l) :
    (Finset.univ.filter (fun e : TorusModel.E d l => torTouches e x)).card ≤ 2 * d := by
  have hsub : Finset.univ.filter (fun e : TorusModel.E d l => torTouches e x) ⊆
      (Finset.univ.image (fun c : Fin d => ((x, c) : TorusModel.E d l))) ∪
      (Finset.univ.image (fun c : Fin d => ((fun i => x i - (if i = c then 1 else 0), c) : TorusModel.E d l))) := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with h1 | h2
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, Prod.ext h1 rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, Prod.ext ?_ rfl⟩)
      funext i; have hi := congrFun h2 i; simp [hi]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have c1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin d))) (f := fun c : Fin d => ((x, c) : TorusModel.E d l))
  have c2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin d)))
    (f := fun c : Fin d => ((fun i => x i - (if i = c then 1 else 0), c) : TorusModel.E d l))
  rw [Finset.card_univ, Fintype.card_fin] at c1 c2
  omega

/-- A word `f : Fin n → E d l` contains a monotone nearest-neighbor step path of length `L` starting at `v₀`. -/
def hasBellPath {d l : ℕ} (v₀ : TorusModel.X d l) (L : ℕ) {n : ℕ} (f : Fin n → TorusModel.E d l) : Prop :=
  ∃ (idx : Fin L → Fin n) (pos : Fin (L + 1) → TorusModel.X d l),
    StrictMono idx ∧ pos 0 = v₀ ∧
    ∀ r : Fin L, torTouches (f (idx r)) (pos r.castSucc) ∧
      pos r.succ = TorusModel.step d l (f (idx r)) (pos r.castSucc)

private def bellPathStepEdge {d l : ℕ} (x : TorusModel.X d l) (dir : Fin d × Bool) : TorusModel.E d l :=
  if dir.2 then (x, dir.1) else (fun i => x i - (if i = dir.1 then 1 else 0), dir.1)

private def bellPathVerts {d l L : ℕ} (v₀ : TorusModel.X d l) (dirs : Fin L → Fin d × Bool) :
    ∀ r : ℕ, r ≤ L → TorusModel.X d l
  | 0, _ => v₀
  | r + 1, hr =>
      let prev := bellPathVerts v₀ dirs r (by omega)
      TorusModel.step d l (bellPathStepEdge prev (dirs ⟨r, by omega⟩)) prev

/-- Probability under `PoissonInsertion.seqAvg d l t` that a word has a bell path of length `L`
starting at `v₀` is at most `(2 * d * t)^L / L!`. -/
theorem seqAvg_hasBellPath_le {d l : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t)
    (v₀ : TorusModel.X d l) (L : ℕ) :
    PoissonInsertion.seqAvg d l t (fun n f => if hasBellPath v₀ L f then (1 : ℝ) else 0) ≤
      (2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ) := by
  have hE_card : Fintype.card (TorusModel.E d l) = d * TorusModel.V d l := by
    simp [TorusModel.E, TorusModel.X, TorusModel.V, ZMod.card, mul_comm]
  -- Count words `f : Fin n → E d l` with `hasBellPath v₀ L f` by bounding by `n.choose L * (2*d)^L * (d*V)^(n-L)`:
  have hcnt : ∀ n : ℕ,
      ((Finset.univ.filter (fun f : Fin n → TorusModel.E d l => hasBellPath v₀ L f)).card : ℝ) ≤
        if L ≤ n then (n.choose L : ℝ) * (2 * (d : ℝ)) ^ L * ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ (n - L) else 0 := by
    intro n
    by_cases hLn : L ≤ n
    · rw [ite_eq_left hLn]
      have htouch_ex : ∀ (x : TorusModel.X d l) (ed : TorusModel.E d l),
          torTouches ed x → ∃ dir : Fin d × Bool, bellPathStepEdge x dir = ed := by
        intro x ed h
        rcases h with rfl | htip
        · exact ⟨(ed.2, true), rfl⟩
        · refine ⟨(ed.2, false), Prod.ext ?_ rfl⟩
          funext i; have := congrFun htip i; simp [bellPathStepEdge, this]
      let mkEdges (dirs : Fin L → Fin d × Bool) (r : Fin L) : TorusModel.E d l :=
        bellPathStepEdge (bellPathVerts v₀ dirs r.val r.isLt.le) (dirs r)
      let SubL := {S : Finset (Fin n) // S.card = L}
      let rebuild' (S : SubL) (dirs : Fin L → Fin d × Bool) (rest : {i : Fin n // i ∉ S.1} → TorusModel.E d l) :
          Fin n → TorusModel.E d l := fun i =>
        if hi : i ∈ S.1 then
          mkEdges dirs ((S.1.orderIsoOfFin S.2).symm ⟨i, hi⟩)
        else rest ⟨i, hi⟩
      have hsurj : ∀ f : Fin n → TorusModel.E d l, hasBellPath v₀ L f →
          ∃ (S : SubL) (dirs : Fin L → Fin d × Bool) (rest : {i : Fin n // i ∉ S.1} → TorusModel.E d l),
            rebuild' S dirs rest = f := by
        rintro f ⟨idx, pos, hmono, hpos0, hstep⟩
        let S : Finset (Fin n) := Finset.univ.image idx
        have hScard : S.card = L := by
          rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
        have hord : ∀ r : Fin L, (S.orderIsoOfFin hScard r).1 = idx r := by
          have heq : S.orderEmbOfFin hScard = OrderEmbedding.ofStrictMono idx hmono :=
            (Finset.orderEmbOfFin_unique' hScard (fun r => Finset.mem_image_of_mem idx (Finset.mem_univ r))).symm
          intro r; exact congrArg (fun φ => φ r) heq
        let dirs : Fin L → Fin d × Bool := fun r => (htouch_ex (pos r.castSucc) (f (idx r)) (hstep r).1).choose
        have hdirs : ∀ r : Fin L, bellPathStepEdge (pos r.castSucc) (dirs r) = f (idx r) := fun r =>
          (htouch_ex (pos r.castSucc) (f (idx r)) (hstep r).1).choose_spec
        have hmkV : ∀ (r : ℕ) (hr : r ≤ L), bellPathVerts v₀ dirs r hr = pos ⟨r, by omega⟩ := by
          intro r
          induction r with
          | zero => intro _; exact hpos0.symm
          | succ r ih =>
            intro hr
            simp only [bellPathVerts]
            rw [ih (by omega)]
            have hd' : bellPathStepEdge (pos ⟨r, by omega⟩) (dirs ⟨r, by omega⟩) = f (idx ⟨r, by omega⟩) :=
              hdirs ⟨r, by omega⟩
            rw [hd']
            exact (hstep ⟨r, by omega⟩).2.symm
        refine ⟨⟨S, hScard⟩, dirs, fun i => f i.1, funext fun i => ?_⟩
        dsimp only [rebuild']
        split_ifs with hi
        · set r := (S.orderIsoOfFin hScard).symm ⟨i, hi⟩
          have hr_eq : idx r = i := by
            rw [← hord r]
            exact congrArg Subtype.val ((S.orderIsoOfFin hScard).apply_symm_apply ⟨i, hi⟩)
          dsimp only [mkEdges]
          rw [hmkV r.val r.isLt.le]
          change bellPathStepEdge (pos r.castSucc) (dirs r) = f i
          rw [hdirs r, hr_eq]
        · rfl
      -- Bound cardinality via the Sigma type `(S : SubL) × (Fin L → Fin d × Bool) × ({i // i ∉ S.1} → E d l)`:
      let Dom := Σ S : SubL, (Fin L → Fin d × Bool) × ({i : Fin n // i ∉ S.1} → TorusModel.E d l)
      have hcard_dom : Fintype.card Dom = n.choose L * (2 * d) ^ L * (d * TorusModel.V d l) ^ (n - L) := by
        dsimp only [Dom]
        rw [Fintype.card_sigma]
        have heach : ∀ S : SubL,
            Fintype.card ((Fin L → Fin d × Bool) × ({i : Fin n // i ∉ S.1} → TorusModel.E d l)) =
              (2 * d) ^ L * (d * TorusModel.V d l) ^ (n - L) := by
          intro S
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
            Fintype.card_fun, hE_card, Fintype.card_fin]
          have hcompl : Fintype.card {i : Fin n // i ∉ S.1} = n - L := by
            rw [show Fintype.card {i : Fin n // i ∉ S.1} = S.1ᶜ.card by
              rw [Fintype.card_subtype]; congr 1; ext i; simp]
            rw [Finset.card_compl, Fintype.card_fin, S.2]
          rw [hcompl, mul_comm d 2]
        simp_rw [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        have hSubL : Fintype.card SubL = n.choose L := by
          dsimp only [SubL]
          rw [Fintype.card_subtype]
          have hpc : (Finset.univ.filter fun x : Finset (Fin n) => x.card = L) =
              (Finset.univ : Finset (Fin n)).powersetCard L := by
            ext x; simp [Finset.mem_powersetCard]
          rw [hpc, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [hSubL, ← mul_assoc]
      have hsub_img : Finset.univ.filter (fun f : Fin n → TorusModel.E d l => hasBellPath v₀ L f) ⊆
          Finset.univ.image (fun p : Dom => rebuild' p.1 p.2.1 p.2.2) := by
        intro f hf
        rcases hsurj f (Finset.mem_filter.mp hf).2 with ⟨S, dirs, rest, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨S, dirs, rest⟩, Finset.mem_univ _, rfl⟩
      have hle_nat : (Finset.univ.filter (fun f : Fin n → TorusModel.E d l => hasBellPath v₀ L f)).card ≤
          n.choose L * (2 * d) ^ L * (d * TorusModel.V d l) ^ (n - L) :=
        (Finset.card_le_card hsub_img).trans (Finset.card_image_le.trans (by rw [Finset.card_univ, hcard_dom]))
      exact_mod_cast hle_nat
    · rw [ite_eq_right hLn]
      have hempty : Finset.univ.filter (fun f : Fin n → TorusModel.E d l => hasBellPath v₀ L f) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro f _ ⟨idx, _, hmono, _, _⟩
        have h1 : L ≤ n := by
          have := Fintype.card_le_of_injective idx hmono.injective
          simpa using this
        exact hLn h1
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  -- Sum over `n : ℕ` in `seqAvg`!
  unfold PoissonInsertion.seqAvg
  have hterm_le : ∀ n : ℕ,
      t ^ n / (n.factorial : ℝ) * (∑ f : Fin n → TorusModel.E d l, if hasBellPath v₀ L f then (1 : ℝ) else 0) ≤
      if L ≤ n then
        ((2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ)) *
          (((d : ℝ) * (TorusModel.V d l : ℝ) * t) ^ (n - L) / ((n - L).factorial : ℝ))
      else 0 := by
    intro n
    have hsum_card : (∑ f : Fin n → TorusModel.E d l, if hasBellPath v₀ L f then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun f : Fin n → TorusModel.E d l => hasBellPath v₀ L f)).card : ℝ) := by
      simp [Finset.sum_boole]
    rw [hsum_card]
    have h1 := mul_le_mul_of_nonneg_left (hcnt n) (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg n.factorial))
    by_cases hLn : L ≤ n
    · rw [ite_eq_left hLn] at h1 ⊢
      refine h1.trans_eq ?_
      have hch : (n.choose L : ℝ) * (L.factorial : ℝ) * ((n - L).factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hLn
      have hLfac : (L.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
      have hnfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hsubfac : ((n - L).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - L))
      have hpow : t ^ n = t ^ L * t ^ (n - L) := by rw [← pow_add, Nat.add_sub_of_le hLn]
      rw [hpow, mul_pow, mul_pow]
      field_simp [hLfac, hnfac, hsubfac]
      rw [← hch]; ring
    · rw [ite_eq_right hLn] at h1 ⊢; simpa using h1
  have hs_rhs : Summable (fun n : ℕ =>
      if L ≤ n then
        ((2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ)) *
          (((d : ℝ) * (TorusModel.V d l : ℝ) * t) ^ (n - L) / ((n - L).factorial : ℝ))
      else 0) := by
    rw [← summable_nat_add_iff L]
    have heq : (fun m : ℕ =>
        if L ≤ m + L then
          ((2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ)) *
            (((d : ℝ) * (TorusModel.V d l : ℝ) * t) ^ (m + L - L) / ((m + L - L).factorial : ℝ))
        else 0) =
        fun m : ℕ => ((2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ)) *
          (((d : ℝ) * (TorusModel.V d l : ℝ) * t) ^ m / (m.factorial : ℝ)) := by
      funext m; rw [ite_eq_left (Nat.le_add_left L m), Nat.add_sub_cancel]
    rw [heq]
    exact (Real.summable_pow_div_factorial ((d : ℝ) * (TorusModel.V d l : ℝ) * t)).mul_left _
  have hs_lhs : Summable (fun n : ℕ =>
      t ^ n / (n.factorial : ℝ) * (∑ f : Fin n → TorusModel.E d l, if hasBellPath v₀ L f then (1 : ℝ) else 0)) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)) hterm_le hs_rhs
  have htsum_rhs : ∑' n : ℕ, (if L ≤ n then
        ((2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ)) *
          (((d : ℝ) * (TorusModel.V d l : ℝ) * t) ^ (n - L) / ((n - L).factorial : ℝ))
      else 0) =
      ((2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ)) * Real.exp ((d : ℝ) * (TorusModel.V d l : ℝ) * t) := by
    rw [← hs_rhs.sum_add_tsum_nat_add L]
    have hfin0 : ∑ n ∈ Finset.range L, (if L ≤ n then
          ((2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ)) *
            (((d : ℝ) * (TorusModel.V d l : ℝ) * t) ^ (n - L) / ((n - L).factorial : ℝ))
        else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => ite_eq_right (by have := Finset.mem_range.mp hn; omega)
    rw [hfin0, zero_add]
    have heq : (fun m : ℕ =>
        if L ≤ m + L then
          ((2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ)) *
            (((d : ℝ) * (TorusModel.V d l : ℝ) * t) ^ (m + L - L) / ((m + L - L).factorial : ℝ))
        else 0) =
        fun m : ℕ => ((2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ)) *
          (((d : ℝ) * (TorusModel.V d l : ℝ) * t) ^ m / (m.factorial : ℝ)) := by
      funext m; rw [ite_eq_left (Nat.le_add_left L m), Nat.add_sub_cancel]
    rw [heq, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * t) *
        ∑' n : ℕ, t ^ n / (n.factorial : ℝ) * (∑ f : Fin n → TorusModel.E d l, if hasBellPath v₀ L f then (1 : ℝ) else 0)
      ≤ Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * t) *
        (((2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ)) * Real.exp ((d : ℝ) * (TorusModel.V d l : ℝ) * t)) := by
          rw [← htsum_rhs]
          exact mul_le_mul_of_nonneg_left (hs_lhs.tsum_le_tsum hterm_le hs_rhs) (Real.exp_pos _).le
    _ = (2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ) := by
          have hexp : Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * t) *
              Real.exp ((d : ℝ) * (TorusModel.V d l : ℝ) * t) = 1 := by
            rw [← Real.exp_add]; convert Real.exp_zero; ring
          calc _ = ((2 * (d : ℝ) * t) ^ L / (L.factorial : ℝ)) *
                (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * t) *
                  Real.exp ((d : ℝ) * (TorusModel.V d l : ℝ) * t)) := by ring
            _ = _ := by rw [hexp, mul_one]

/-- Finite-rate Poisson TV continuity: if `F(t) = exp(-c * t) * ∑' m, (c * t)^m / m! * a m`
with `0 ≤ a m ≤ 1` and `c ≥ 0`, then `|F t₁ - F t₂| ≤ c * |t₁ - t₂|` for all `t₁, t₂ ≥ 0`. -/
lemma poisson_series_lipschitz {c : ℝ} (hc : 0 ≤ c) (a : ℕ → ℝ)
    (ha_nn : ∀ m, 0 ≤ a m) (ha_le : ∀ m, a m ≤ 1) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |Real.exp (-c * t₁) * (∑' m : ℕ, (c * t₁) ^ m / (m.factorial : ℝ) * a m) -
     Real.exp (-c * t₂) * (∑' m : ℕ, (c * t₂) ^ m / (m.factorial : ℝ) * a m)| ≤ c * |t₁ - t₂| := by
  let F : ℝ → ℝ := fun t => Real.exp (-c * t) * ∑' m : ℕ, (c * t) ^ m / (m.factorial : ℝ) * a m
  have hordered : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → |F t - F s| ≤ c * (t - s) := by
    intro s t hs hst
    have hδ : 0 ≤ t - s := sub_nonneg.mpr hst
    set δ := t - s
    have ht_eq : t = s + δ := by dsimp only [δ]; ring
    have hsum_s : Summable (fun m : ℕ => (c * s) ^ m / (m.factorial : ℝ) * a m) :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hc hs) m) (Nat.cast_nonneg m.factorial)) (ha_nn m))
        (fun m => mul_le_of_le_one_right (div_nonneg (pow_nonneg (mul_nonneg hc hs) m) (Nat.cast_nonneg m.factorial)) (ha_le m))
        (Real.summable_pow_div_factorial (c * s))
    have hsum_t : Summable (fun m : ℕ => (c * t) ^ m / (m.factorial : ℝ) * a m) :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hc (le_trans hs hst)) m) (Nat.cast_nonneg m.factorial)) (ha_nn m))
        (fun m => mul_le_of_le_one_right (div_nonneg (pow_nonneg (mul_nonneg hc (le_trans hs hst)) m) (Nat.cast_nonneg m.factorial)) (ha_le m))
        (Real.summable_pow_div_factorial (c * t))
    -- Termwise: `(c*t)^m / m! = (c*s)^m / m! + ((c*t)^m - (c*s)^m) / m!` with `0 ≤ (c*t)^m - (c*s)^m`!
    have hpow_le : ∀ m : ℕ, (c * s) ^ m ≤ (c * t) ^ m := fun m =>
      pow_le_pow_left₀ (mul_nonneg hc hs) (mul_le_mul_of_nonneg_left hst hc) m
    have htsum_lo : ∑' m : ℕ, (c * s) ^ m / (m.factorial : ℝ) * a m ≤
        ∑' m : ℕ, (c * t) ^ m / (m.factorial : ℝ) * a m :=
      hsum_s.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hpow_le m) (Nat.cast_nonneg m.factorial)) (ha_nn m)) hsum_t
    have htsum_hi : (∑' m : ℕ, (c * t) ^ m / (m.factorial : ℝ) * a m) -
        (∑' m : ℕ, (c * s) ^ m / (m.factorial : ℝ) * a m) ≤
        Real.exp (c * t) - Real.exp (c * s) := by
      rw [← hsum_t.tsum_sub hsum_s, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      dsimp only
      rw [← (Real.summable_pow_div_factorial (c * t)).tsum_sub (Real.summable_pow_div_factorial (c * s))]
      refine (hsum_t.sub hsum_s).tsum_le_tsum (fun m => ?_)
        ((Real.summable_pow_div_factorial (c * t)).sub (Real.summable_pow_div_factorial (c * s)))
      have hdiff_nn : 0 ≤ (c * t) ^ m / (m.factorial : ℝ) - (c * s) ^ m / (m.factorial : ℝ) :=
        sub_nonneg.mpr (div_le_div_of_nonneg_right (hpow_le m) (Nat.cast_nonneg m.factorial))
      calc (c * t) ^ m / (m.factorial : ℝ) * a m - (c * s) ^ m / (m.factorial : ℝ) * a m
          = ((c * t) ^ m / (m.factorial : ℝ) - (c * s) ^ m / (m.factorial : ℝ)) * a m := by ring
        _ ≤ ((c * t) ^ m / (m.factorial : ℝ) - (c * s) ^ m / (m.factorial : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (ha_le m) hdiff_nn
        _ = (c * t) ^ m / (m.factorial : ℝ) - (c * s) ^ m / (m.factorial : ℝ) := mul_one _
    have hFs_le1 : F s ≤ 1 := by
      dsimp only [F]
      have hle : ∑' m : ℕ, (c * s) ^ m / (m.factorial : ℝ) * a m ≤ Real.exp (c * s) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        refine hsum_s.tsum_le_tsum (fun m => ?_) (Real.summable_pow_div_factorial (c * s))
        exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (mul_nonneg hc hs) m) (Nat.cast_nonneg m.factorial)) (ha_le m)
      calc _ ≤ Real.exp (-c * s) * Real.exp (c * s) := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; convert Real.exp_zero; ring
    have hFs_nn : 0 ≤ F s := mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun m =>
      mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hc hs) m) (Nat.cast_nonneg m.factorial)) (ha_nn m))
    have hexp_split : Real.exp (-c * t) = Real.exp (-c * δ) * Real.exp (-c * s) := by
      rw [← Real.exp_add, ht_eq]; congr 1; ring
    have h1_sub_exp : 1 - Real.exp (-c * δ) ≤ c * δ := by
      have := Real.add_one_le_exp (-c * δ); linarith
    have hexp_le1 : Real.exp (-c * δ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    -- Lower bound: `F t ≥ exp(-c δ) * F s`, so `F t - F s ≥ -(1 - exp(-c δ)) * F s ≥ -c * δ`!
    have hlo : -(c * δ) ≤ F t - F s := by
      have h1 : Real.exp (-c * δ) * F s ≤ F t := by
        dsimp only [F]; rw [hexp_split, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htsum_lo (Real.exp_pos _).le) (Real.exp_pos _).le
      nlinarith
    -- Upper bound: `F t - F s ≤ exp(-c t) * (exp(c t) - exp(c s)) = 1 - exp(-c δ) ≤ c * δ`!
    have hhi : F t - F s ≤ c * δ := by
      have h1 : F t - Real.exp (-c * δ) * F s ≤ 1 - Real.exp (-c * δ) := by
        dsimp only [F]
        have hfact : Real.exp (-c * t) * (∑' m, (c * t) ^ m / (m.factorial : ℝ) * a m) -
            Real.exp (-c * δ) * (Real.exp (-c * s) * ∑' m, (c * s) ^ m / (m.factorial : ℝ) * a m) =
            Real.exp (-c * t) * ((∑' m, (c * t) ^ m / (m.factorial : ℝ) * a m) -
              (∑' m, (c * s) ^ m / (m.factorial : ℝ) * a m)) := by
          rw [hexp_split]; ring
        rw [hfact]
        calc _ ≤ Real.exp (-c * t) * (Real.exp (c * t) - Real.exp (c * s)) :=
              mul_le_mul_of_nonneg_left htsum_hi (Real.exp_pos _).le
          _ = 1 - Real.exp (-c * δ) := by
              rw [mul_sub, ← Real.exp_add, ← Real.exp_add, ht_eq]
              have h0 : -c * (s + δ) + c * (s + δ) = 0 := by ring
              have h2 : -c * (s + δ) + c * s = -c * δ := by ring
              rw [h0, h2, Real.exp_zero]
      nlinarith
    exact abs_le.mpr ⟨hlo, hhi⟩
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    simpa [F, abs_sub_comm] using hordered ht₁ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hordered ht₂ hle

end PathAndTVBounds

end

end TothWeightedMultipleArcs.LocalBoxCoupling
