import Mathlib
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.Common
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.BarCocycle
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.SphereSpace

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-! ### Section 5: Normalized affine realization & iterated 1D reflected grid prism `[Sigma_fix]` -/

/-- Normalized affine singular simplex on `TargetSphere` from vertex map `emb`. -/
def sphereAffRealize {p α k s d m : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (t : OrdTuple V m) :
    SingSimplex m (TargetSphere p α k s d) :=
  if hnd : ∀ w : StdSimplex m,
      (∑ i : Fin (m + 1), w.val i • (emb (t i)).val) ≠ (0 : TargetE p α k s d) then
    { toFun := fun w =>
        let v : TargetE p α k s d := ∑ i : Fin (m + 1), w.val i • (emb (t i)).val
        ⟨‖v‖⁻¹ • v, by
          change ‖‖v‖⁻¹ • v.val‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          have hpos : ‖v.val‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => hnd w (Subtype.ext h)
          exact inv_mul_cancel₀ hpos⟩
      continuous_toFun := by
        have hv : Continuous (fun w : StdSimplex m =>
            ∑ i : Fin (m + 1), w.val i • (emb (t i)).val) := by
          refine continuous_finsetSum _ fun i _ => ?_
          exact ((continuous_apply (A := fun _ : Fin (m + 1) => ℝ) i).comp
            continuous_subtype_val).smul continuous_const
        refine Continuous.subtype_mk ?_ _
        exact (Continuous.inv₀ (continuous_norm.comp hv) fun w =>
          norm_ne_zero_iff.mpr (hnd w)).smul hv }
  else
    ContinuousMap.const _ (emb (t 0))

lemma sphereAff_sum_sub_le {p α k s d m : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (t : OrdTuple V m) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ i j : Fin (m + 1), dist (emb (t i)) (emb (t j)) < δ)
    (i0 : Fin (m + 1)) (w : StdSimplex m) :
    ‖(∑ i : Fin (m + 1), w.val i • (emb (t i)).val) - (emb (t i0)).val‖ < δ := by
  have h1 : (∑ i : Fin (m + 1), w.val i • (emb (t i)).val) - (emb (t i0)).val =
      ∑ i : Fin (m + 1), w.val i • ((emb (t i)).val - (emb (t i0)).val) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, w.property.2, one_smul]
  rw [h1]
  have hle : ‖∑ i : Fin (m + 1), w.val i • ((emb (t i)).val - (emb (t i0)).val)‖ ≤
      ∑ i : Fin (m + 1), w.val i * ‖(emb (t i)).val - (emb (t i0)).val‖ := by
    calc
      ‖∑ i : Fin (m + 1), w.val i • ((emb (t i)).val - (emb (t i0)).val)‖
        ≤ ∑ i : Fin (m + 1), ‖w.val i • ((emb (t i)).val - (emb (t i0)).val)‖ := norm_sum_le _ _
      _ = ∑ i : Fin (m + 1), w.val i * ‖(emb (t i)).val - (emb (t i0)).val‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (w.property.1 i)]
  have hpos_idx : ∃ i1 : Fin (m + 1), 0 < w.val i1 := by
    by_contra h0
    push_neg at h0
    have hs : ∑ i : Fin (m + 1), w.val i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (w.property.1 i)
    linarith [w.property.2]
  obtain ⟨i1, hi1⟩ := hpos_idx
  have hlt : ∑ i : Fin (m + 1), w.val i * ‖(emb (t i)).val - (emb (t i0)).val‖ <
      ∑ i : Fin (m + 1), w.val i * δ := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i1, Finset.mem_univ i1, ?_⟩
    · exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa [Subtype.dist_eq, dist_eq_norm] using hdist i i0))
        (w.property.1 i)
    · exact mul_lt_mul_of_pos_left (by simpa [Subtype.dist_eq, dist_eq_norm] using hdist i1 i0) hi1
  rw [← Finset.sum_mul, w.property.2, one_mul] at hlt
  exact hle.trans_lt hlt

lemma sphereAff_sum_ne_zero {p α k s d m : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (t : OrdTuple V m)
    (hdist : ∀ i j : Fin (m + 1), dist (emb (t i)) (emb (t j)) < 1)
    (w : StdSimplex m) :
    (∑ i : Fin (m + 1), w.val i • (emb (t i)).val) ≠ (0 : TargetE p α k s d) := by
  intro h0
  have hlt := sphereAff_sum_sub_le emb t zero_lt_one hdist 0 w
  rw [h0, zero_sub, norm_neg] at hlt
  have hn : ‖(emb (t 0)).val‖ = 1 := (emb (t 0)).property
  linarith

lemma sphereAffRealize_vertex {p α k s d m : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (t : OrdTuple V m)
    (hdist : ∀ i j : Fin (m + 1), dist (emb (t i)) (emb (t j)) < 1) (i : Fin (m + 1)) :
    sphereAffRealize emb t (stdVertex i) = emb (t i) := by
  unfold sphereAffRealize
  rw [dif_pos (sphereAff_sum_ne_zero emb t hdist)]
  apply Subtype.ext
  have hsum : (∑ j : Fin (m + 1), (stdVertex i).val j • (emb (t j)).val) = (emb (t i)).val := by
    simp [stdVertex, Pi.single_apply]
  change ‖∑ j : Fin (m + 1), (stdVertex i).val j • (emb (t j)).val‖⁻¹ •
      (∑ j : Fin (m + 1), (stdVertex i).val j • (emb (t j)).val) = (emb (t i)).val
  rw [hsum]
  have hn : ‖(emb (t i)).val‖ = 1 := (emb (t i)).property
  rw [hn, inv_one, one_smul]

lemma sphereAffRealize_face {p α k s d m : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (t : OrdTuple V (m + 1))
    (hdist : ∀ i j : Fin (m + 2), dist (emb (t i)) (emb (t j)) < 1) (j : Fin (m + 2)) :
    singFace j (sphereAffRealize emb t) = sphereAffRealize emb (ordFace j t) := by
  have hdist' : ∀ i1 i2 : Fin (m + 1), dist (emb (ordFace j t i1)) (emb (ordFace j t i2)) < 1 :=
    fun i1 i2 => hdist (j.succAbove i1) (j.succAbove i2)
  apply ContinuousMap.ext; intro w; apply Subtype.ext
  simp only [singFace, ContinuousMap.comp_apply, sphereAffRealize,
    dif_pos (sphereAff_sum_ne_zero emb t hdist),
    dif_pos (sphereAff_sum_ne_zero emb (ordFace j t) hdist'), ContinuousMap.coe_mk]
  have hsum : (∑ i : Fin (m + 2), (stdFaceMap j w).val i • (emb (t i)).val) =
      ∑ i : Fin (m + 1), w.val i • (emb (ordFace j t i)).val := by
    rw [Fin.sum_univ_succAbove _ j]
    simp [stdFaceMap, ordFace, faceTuple]
  exact congrArg (fun v : TargetE p α k s d => ‖v‖⁻¹ • v) hsum

lemma sphereAffRealize_mem_fixed {p α k s d m : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (t : OrdTuple V m)
    (hdist : ∀ i j : Fin (m + 1), dist (emb (t i)) (emb (t j)) < 1)
    (hfix : ∀ i, (emb (t i)).val ∈ FixedSubspace p α k s d) :
    SingSimplexIn { y : TargetSphere p α k s d | y.val ∈ FixedSubspace p α k s d }
      (sphereAffRealize emb t) := by
  rintro _ ⟨w, rfl⟩
  simp only [sphereAffRealize, dif_pos (sphereAff_sum_ne_zero emb t hdist),
    ContinuousMap.coe_mk, Set.mem_setOf_eq]
  exact (FixedSubspace p α k s d).smul_mem _
    ((FixedSubspace p α k s d).sum_mem fun i _ => (FixedSubspace p α k s d).smul_mem _ (hfix i))

lemma sphereAffRealize_small {p α k s d m : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (t : OrdTuple V m) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdist : ∀ i j : Fin (m + 1), dist (emb (t i)) (emb (t j)) < δ) :
    SingSimplexSmall (4 * δ) (sphereAffRealize emb t) := by
  have hdist1 : ∀ i j, dist (emb (t i)) (emb (t j)) < 1 := fun i j => (hdist i j).trans_le hδ1
  have hball : ∀ w : StdSimplex m, dist (sphereAffRealize emb t w) (emb (t 0)) < 2 * δ := by
    intro w
    let v : TargetE p α k s d := ∑ i : Fin (m + 1), w.val i • (emb (t i)).val
    have hv_sub : ‖v - (emb (t 0)).val‖ < δ := sphereAff_sum_sub_le emb t hδ hdist 0 w
    have hv_ne : v ≠ 0 := sphereAff_sum_ne_zero emb t hdist1 w
    have hv_norm : |‖v‖ - 1| < δ := by
      have h1 : |‖v‖ - ‖(emb (t 0)).val‖| ≤ ‖v - (emb (t 0)).val‖ := abs_norm_sub_norm_le v _
      have hn : ‖(emb (t 0)).val‖ = 1 := (emb (t 0)).property
      rw [hn] at h1
      exact h1.trans_lt hv_sub
    have hnorm_diff : ‖‖v‖⁻¹ • v - v‖ = |‖v‖ - 1| := by
      have heq : ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v := by rw [sub_smul, one_smul]
      have hpos : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
      have hm : (‖v‖⁻¹ - 1) * ‖v‖ = -(‖v‖ - 1) := by field_simp [hpos]; ring
      calc
        ‖‖v‖⁻¹ • v - v‖ = ‖(‖v‖⁻¹ - 1) • v‖ := by rw [heq]
        _ = |‖v‖⁻¹ - 1| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = |‖v‖⁻¹ - 1| * |‖v‖| := by rw [abs_of_nonneg (norm_nonneg v)]
        _ = |(‖v‖⁻¹ - 1) * ‖v‖| := (abs_mul _ _).symm
        _ = |-(‖v‖ - 1)| := by rw [hm]
        _ = |‖v‖ - 1| := abs_neg _
    simp only [Subtype.dist_eq, dist_eq_norm, sphereAffRealize,
      dif_pos (sphereAff_sum_ne_zero emb t hdist1), ContinuousMap.coe_mk]
    calc
      ‖‖v‖⁻¹ • v - (emb (t 0)).val‖
        = ‖(‖v‖⁻¹ • v - v) + (v - (emb (t 0)).val)‖ := by abel_nf
      _ ≤ ‖‖v‖⁻¹ • v - v‖ + ‖v - (emb (t 0)).val‖ := norm_add_le _ _
      _ < δ + δ := by rw [hnorm_diff]; linarith
      _ = 2 * δ := by ring
  intro w1 w2
  calc
    dist (sphereAffRealize emb t w1) (sphereAffRealize emb t w2)
      ≤ dist (sphereAffRealize emb t w1) (emb (t 0)) +
          dist (emb (t 0)) (sphereAffRealize emb t w2) := dist_triangle _ _ _
    _ = dist (sphereAffRealize emb t w1) (emb (t 0)) +
          dist (sphereAffRealize emb t w2) (emb (t 0)) := by rw [dist_comm (emb (t 0))]
    _ < 2 * δ + 2 * δ := add_lt_add (hball w1) (hball w2)
    _ = 4 * δ := by ring

lemma sphereAffRealize_inner_pos {p α k s d m : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (t : OrdTuple V m)
    (hdist : ∀ i j : Fin (m + 1), dist (emb (t i)) (emb (t j)) < 1)
    (i0 : Fin (m + 1)) (w : StdSimplex m) :
    0 < inner ℝ (emb (t i0)).val.val (sphereAffRealize emb t w).val.val := by
  let v : TargetE p α k s d := ∑ i : Fin (m + 1), w.val i • (emb (t i)).val
  have hv_ne : v ≠ 0 := sphereAff_sum_ne_zero emb t hdist w
  have hv_sub : ‖v.val - (emb (t i0)).val.val‖ < 1 := sphereAff_sum_sub_le emb t zero_lt_one hdist i0 w
  have hu_norm : ‖(emb (t i0)).val.val‖ = 1 := (emb (t i0)).property
  have hcs : |inner ℝ (emb (t i0)).val.val (v.val - (emb (t i0)).val.val)| ≤
      ‖(emb (t i0)).val.val‖ * ‖v.val - (emb (t i0)).val.val‖ := abs_real_inner_le_norm _ _
  have hinner_v : 0 < inner ℝ (emb (t i0)).val.val v.val := by
    have hsplit : inner ℝ (emb (t i0)).val.val v.val =
        inner ℝ (emb (t i0)).val.val (emb (t i0)).val.val +
        inner ℝ (emb (t i0)).val.val (v.val - (emb (t i0)).val.val) := by
      rw [← inner_add_right, add_sub_cancel]
    have hself : inner ℝ (emb (t i0)).val.val (emb (t i0)).val.val = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hneg : -(‖(emb (t i0)).val.val‖ * ‖v.val - (emb (t i0)).val.val‖) ≤
        inner ℝ (emb (t i0)).val.val (v.val - (emb (t i0)).val.val) :=
      (abs_le.mp hcs).1
    rw [hu_norm, one_mul] at hneg
    linarith
  simp only [sphereAffRealize, dif_pos (sphereAff_sum_ne_zero emb t hdist), ContinuousMap.coe_mk]
  change 0 < inner ℝ (emb (t i0)).val.val (‖v‖⁻¹ • v.val)
  rw [inner_smul_right]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne)) hinner_v

/-- Linear map lifting `OrdChain` to `SingChain` on `TargetSphere` via `sphereAffRealize`. -/
def ordToSingSphere {p α k s d : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (m : ℕ) :
    OrdChain p V m →ₗ[ZMod p] SingChain p (TargetSphere p α k s d) m :=
  Finsupp.linearCombination (ZMod p) fun t => Finsupp.single (sphereAffRealize emb t) 1

lemma ordToSingSphere_diff {p α k s d m : ℕ} [NeZero p] {V : Type*}
    (K : SimpComplex V) (emb : V → TargetSphere p α k s d)
    (hdist : ∀ F, K.IsFace F → ∀ u ∈ F, ∀ v ∈ F, dist (emb u) (emb v) < 1)
    (c : OrdChain p V (m + 1)) (hc : OrdChainIn K c) :
    singDiff p (TargetSphere p α k s d) m (ordToSingSphere emb (m + 1) c) =
      ordToSingSphere emb m (ordDiff p V m c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hFt : K.IsFace (Finset.univ.image t) := hc t ht
  have hdt : ∀ i j : Fin (m + 2), dist (emb (t i)) (emb (t j)) < 1 := fun i j =>
    hdist _ hFt _ (Finset.mem_image_of_mem t (Finset.mem_univ i))
      _ (Finset.mem_image_of_mem t (Finset.mem_univ j))
  rw [← mul_one (c t), ← smul_eq_mul, ← Finsupp.smul_single]
  simp only [map_smul, ordToSingSphere, Finsupp.linearCombination_single, one_smul,
    singDiff, ordDiff, simpDiff_single, map_sum, sphereAffRealize_face emb t hdt]

/-! Iterated 1D reflected grid prism `gridPrism` on `OrdChain` and 1-line Stokes evaluation. -/

private def ordChainMap (p : ℕ) {V W : Type*} (f : V → W) (m : ℕ) :
    OrdChain p V m →ₗ[ZMod p] OrdChain p W m :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) fun t i => f (t i)

private lemma ordChainMap_comp (p : ℕ) {U V W : Type*} (g : V → W) (f : U → V) (m : ℕ) :
    (ordChainMap p g m).comp (ordChainMap p f m) = ordChainMap p (g ∘ f) m := by
  apply Finsupp.lhom_ext'
  intro t; apply LinearMap.ext_ring
  simp [ordChainMap, Function.comp]

private lemma ordChainMap_diff (p : ℕ) {V W : Type*} (f : V → W) (m : ℕ) :
    (ordChainMap p f m).comp (ordDiff p V m) = (ordDiff p W m).comp (ordChainMap p f (m + 1)) := by
  apply Finsupp.lhom_ext'
  intro t; apply LinearMap.ext_ring
  simp [ordChainMap, ordDiff, simpDiff_single, map_sum, map_smul, ordFace, faceTuple]
  rfl

/-- Staircase `j`-th prism simplex of `t : OrdTuple V m` times `Fin 2`. -/
private def prismVertex {V : Type*} {m : ℕ} (t : OrdTuple V m) (j : Fin (m + 1)) :
    OrdTuple (V × Fin 2) (m + 1) :=
  fun r => if h : r.val ≤ j.val then (t ⟨r.val, by omega⟩, 0) else (t ⟨r.val - 1, by omega⟩, 1)

/-- Elementary `Fin 2` interval prism operator `OrdChain V m -> OrdChain (V x Fin 2) (m + 1)`. -/
private def unitPrism (p : ℕ) (V : Type*) (m : ℕ) :
    OrdChain p V m →ₗ[ZMod p] OrdChain p (V × Fin 2) (m + 1) :=
  Finsupp.linearCombination (ZMod p) fun t =>
    ∑ j : Fin (m + 1), ((-1 : ZMod p) ^ j.val) • Finsupp.single (prismVertex t j) (1 : ZMod p)

private lemma unitPrism_natural (p : ℕ) {V W : Type*} (f : V → W) (m : ℕ) :
    (ordChainMap p (Prod.map f id) (m + 1)).comp (unitPrism p V m) =
      (unitPrism p W m).comp (ordChainMap p f m) := by
  apply Finsupp.lhom_ext'
  intro t; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, unitPrism, ordChainMap,
    Finsupp.linearCombination_single, one_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  funext r
  simp only [prismVertex, Prod.map]
  split_ifs <;> rfl

/-- Exact boundary formula for `unitPrism`: `d(P t) + P(d t) = i_1(t) - i_0(t)` (for `m >= 1`),
    and `d(P t) = i_1(t) - i_0(t)` for `m = 0`. -/
private lemma unitPrism_diff_zero (p : ℕ) (V : Type*) (c : OrdChain p V 0) :
    ordDiff p (V × Fin 2) 0 (unitPrism p V 0 c) =
      ordChainMap p (fun v => (v, (1 : Fin 2))) 0 c -
      ordChainMap p (fun v => (v, (0 : Fin 2))) 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single t a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, ← smul_sub]
    congr 1
    simp only [unitPrism, Finsupp.linearCombination_single, one_smul]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, ordDiff, simpDiff_single]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      ordChainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have h0 : ordFace (0 : Fin 2) (prismVertex t 0) = fun i => (t i, (1 : Fin 2)) := by
      funext i; fin_cases i; simp [ordFace, faceTuple, prismVertex]
    have h1 : ordFace (1 : Fin 2) (prismVertex t 0) = fun i => (t i, (0 : Fin 2)) := by
      funext i; fin_cases i; simp [ordFace, faceTuple, prismVertex]
    rw [h0, h1]
    simp [sub_eq_add_neg]

private lemma unitPrism_diff_succ (p : ℕ) (V : Type*) (m : ℕ) (c : OrdChain p V (m + 1)) :
    ordDiff p (V × Fin 2) (m + 1) (unitPrism p V (m + 1) c) +
      unitPrism p V m (ordDiff p V m c) =
      ordChainMap p (fun v => (v, (1 : Fin 2))) (m + 1) c -
      ordChainMap p (fun v => (v, (0 : Fin 2))) (m + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    have hx' := eq_sub_of_add_eq hx
    have hy' := eq_sub_of_add_eq hy
    rw [hx', hy']; abel
  | single t a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, ← smul_add, ← smul_sub]
    congr 1
    simp only [unitPrism, ordDiff, simpDiff_single, Finsupp.linearCombination_single, one_smul,
      map_sum, map_smul, Finset.smul_sum, smul_smul, ordChainMap, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    -- Split double sum `(j, i)` into `i < j`, `i = j`, `i = j + 1`, `i > j + 1`:
    -- Notice:
    -- 1. `i = j` and `i = j + 1` telescope across `j : Fin (m + 2)` to `i_1(t) - i_0(t)`!
    -- 2. `i < j` and `i > j + 1` cancel `unitPrism (ordDiff t)` term by term!
    have hface_lt : ∀ (j : Fin (m + 2)) (i : Fin (m + 3)) (hij : i.val < j.val),
        ordFace i (prismVertex t j) =
          prismVertex (ordFace ⟨i.val, by have := j.isLt; omega⟩ t) ⟨j.val - 1, by have := j.isLt; omega⟩ := by
      intro j i hij
      have hjlt : j.val < m + 2 := j.isLt
      funext r
      have hrlt : r.val < m + 2 := r.isLt
      simp only [ordFace, faceTuple, prismVertex, Function.comp_apply]
      by_cases hr : r.val < i.val
      · have h1 : r.castSucc < i := by simp [Fin.lt_def, hr]
        have hval : (i.succAbove r).val = r.val := by rw [Fin.succAbove_of_castSucc_lt _ _ h1]; rfl
        have hle1 : (i.succAbove r).val ≤ j.val := by omega
        have hle2 : r.val ≤ j.val - 1 := by omega
        rw [dif_pos hle1, dif_pos hle2]
        congr 1; congr 1
        have h2 : (⟨r.val, by omega⟩ : Fin (m + 1)).castSucc < ⟨i.val, by omega⟩ := by simp [Fin.lt_def, hr]
        ext; rw [Fin.succAbove_of_castSucc_lt _ _ h2]; simp [hval]
      · have h1 : i ≤ r.castSucc := by simp [Fin.le_def]; omega
        have hval : (i.succAbove r).val = r.val + 1 := by rw [Fin.succAbove_of_le_castSucc _ _ h1]; rfl
        by_cases hrj : r.val ≤ j.val - 1
        · have hle1 : (i.succAbove r).val ≤ j.val := by omega
          rw [dif_pos hle1, dif_pos hrj]
          congr 1; congr 1
          have h2 : (⟨i.val, by omega⟩ : Fin (m + 2)) ≤ (⟨r.val, by omega⟩ : Fin (m + 1)).castSucc := by
            simp [Fin.le_def]; omega
          ext; rw [Fin.succAbove_of_le_castSucc _ _ h2]; simp [hval]
        · have hgt1 : ¬ ((i.succAbove r).val ≤ j.val) := by omega
          rw [dif_neg hgt1, dif_neg hrj]
          congr 1; congr 1
          have h2 : (⟨i.val, by omega⟩ : Fin (m + 2)) ≤ (⟨r.val - 1, by omega⟩ : Fin (m + 1)).castSucc := by
            simp [Fin.le_def]; omega
          ext; rw [Fin.succAbove_of_le_castSucc _ _ h2]; simp [hval]; omega
    have hface_gt : ∀ (j : Fin (m + 2)) (i : Fin (m + 3)) (hij : j.val + 1 < i.val),
        ordFace i (prismVertex t j) =
          prismVertex (ordFace ⟨i.val - 1, by have := i.isLt; omega⟩ t)
            ⟨j.val, by have := i.isLt; omega⟩ := by
      intro j i hij
      have hilt : i.val < m + 3 := i.isLt
      have hjlt : j.val < m + 2 := j.isLt
      funext r
      have hrlt : r.val < m + 2 := r.isLt
      simp only [ordFace, faceTuple, prismVertex, Function.comp_apply]
      by_cases hr : r.val ≤ j.val
      · have h1 : r.castSucc < i := by simp [Fin.lt_def]; omega
        have hval : (i.succAbove r).val = r.val := by rw [Fin.succAbove_of_castSucc_lt _ _ h1]; rfl
        rw [dif_pos (by omega), dif_pos hr]
        congr 1; congr 1
        have h2 : (⟨r.val, by omega⟩ : Fin (m + 1)).castSucc < ⟨i.val - 1, by omega⟩ := by
          simp [Fin.lt_def]; omega
        ext; rw [Fin.succAbove_of_castSucc_lt _ _ h2]; simp [hval]
      · by_cases hri : r.val < i.val
        · have h1 : r.castSucc < i := by simp [Fin.lt_def, hri]
          have hval : (i.succAbove r).val = r.val := by rw [Fin.succAbove_of_castSucc_lt _ _ h1]; rfl
          rw [dif_neg (by omega), dif_neg hr]
          congr 1; congr 1
          have h2 : (⟨r.val - 1, by omega⟩ : Fin (m + 1)).castSucc < ⟨i.val - 1, by omega⟩ := by
            simp [Fin.lt_def]; omega
          ext; rw [Fin.succAbove_of_castSucc_lt _ _ h2]; simp [hval]
        · have h1 : i ≤ r.castSucc := by simp [Fin.le_def]; omega
          have hval : (i.succAbove r).val = r.val + 1 := by rw [Fin.succAbove_of_le_castSucc _ _ h1]; rfl
          rw [dif_neg (by omega), dif_neg hr]
          congr 1; congr 1
          have h2 : (⟨i.val - 1, by omega⟩ : Fin (m + 2)) ≤ (⟨r.val - 1, by omega⟩ : Fin (m + 1)).castSucc := by
            simp [Fin.le_def]; omega
          ext; rw [Fin.succAbove_of_le_castSucc _ _ h2]; simp [hval]; omega
    have hdiag_mid : ∀ (j : Fin (m + 1)),
        ordFace ⟨j.val + 1, by omega⟩ (prismVertex t j.castSucc) =
          ordFace ⟨j.val + 1, by omega⟩ (prismVertex t j.succ) := by
      intro j
      funext r
      simp only [ordFace, faceTuple, prismVertex, Function.comp_apply]
      by_cases hr : r.val < j.val + 1
      · have h1 : r.castSucc < ⟨j.val + 1, by omega⟩ := by simp [Fin.lt_def, hr]
        have hval : ((⟨j.val + 1, by omega⟩ : Fin (m + 3)).succAbove r).val = r.val := by
          rw [Fin.succAbove_of_castSucc_lt _ _ h1]; rfl
        rw [dif_pos (by simp; omega), dif_pos (by simp; omega)]
      · have h1 : (⟨j.val + 1, by omega⟩ : Fin (m + 3)) ≤ r.castSucc := by simp [Fin.le_def]; omega
        have hval : ((⟨j.val + 1, by omega⟩ : Fin (m + 3)).succAbove r).val = r.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ h1]; rfl
        rw [dif_neg (by simp; omega), dif_neg (by simp; omega)]
    have hdiag0 : ordFace (0 : Fin (m + 3)) (prismVertex t 0) = fun r => (t r, (1 : Fin 2)) := by
      funext r
      simp only [ordFace, faceTuple, prismVertex, Function.comp_apply, Fin.succAbove_zero]
      have hnot : ¬ (r.succ.val ≤ (0 : Fin (m + 2)).val) := by simp
      rw [dif_neg hnot]
      simp
    have hdiagLast : ordFace (Fin.last (m + 2)) (prismVertex t (Fin.last (m + 1))) =
        fun r => (t r, (0 : Fin 2)) := by
      funext r
      simp only [ordFace, faceTuple, prismVertex, Function.comp_apply, Fin.succAbove_last]
      have hle : r.castSucc.val ≤ (Fin.last (m + 1)).val := by
        simp only [Fin.val_castSucc, Fin.val_last]; exact Nat.le_of_lt_succ r.isLt
      rw [dif_pos hle]
      simp
    -- Partition `Fin (m + 2) x Fin (m + 3)` into 4 disjoint sets:
    -- `S_lt (i < j)`, `S_eq (i = j)`, `S_s (i = j + 1)`, `S_gt (j + 1 < i)`.
    rw [← Finset.sum_product', ← Finset.sum_product']
    let F : Fin (m + 2) × Fin (m + 3) → OrdChain p (V × Fin 2) (m + 1) :=
      fun x => (((-1 : ZMod p) ^ x.1.val) * ((-1 : ZMod p) ^ x.2.val)) •
        Finsupp.single (ordFace x.2 (prismVertex t x.1)) (1 : ZMod p)
    let S_lt := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 3))).filter fun x => x.2.val < x.1.val
    let S_eq := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 3))).filter fun x => x.2.val = x.1.val
    let S_s  := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 3))).filter fun x => x.2.val = x.1.val + 1
    let S_gt := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 3))).filter fun x => x.1.val + 1 < x.2.val
    have hpart : ∑ x : Fin (m + 2) × Fin (m + 3), F x =
        (∑ x ∈ S_lt, F x) + (∑ x ∈ S_eq, F x) + (∑ x ∈ S_s, F x) + (∑ x ∈ S_gt, F x) := by
      have hunion : (Finset.univ : Finset (Fin (m + 2) × Fin (m + 3))) =
          ((S_lt ∪ S_eq) ∪ S_s) ∪ S_gt := by
        ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
          S_lt, S_eq, S_s, S_gt, true_iff]; omega
      rw [hunion, Finset.sum_union, Finset.sum_union, Finset.sum_union]
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [S_lt, S_eq, S_s, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx1 hx2; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [S_lt, S_eq, S_s, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx1 hx2; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [S_lt, S_eq, S_s, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx1 hx2; omega
    -- Compute `S_eq + S_s = i_1(t) - i_0(t)`:
    have hdiag_sum : (∑ x ∈ S_eq, F x) + (∑ x ∈ S_s, F x) =
        Finsupp.single (fun r => (t r, (1 : Fin 2))) 1 -
        Finsupp.single (fun r => (t r, (0 : Fin 2))) 1 := by
      have hSeq : ∑ x ∈ S_eq, F x =
          ∑ j : Fin (m + 2), Finsupp.single (ordFace j.castSucc (prismVertex t j)) (1 : ZMod p) := by
        refine Finset.sum_nbij (fun x => x.1) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro x hx y hy hxy
          dsimp only at hxy
          have h1 := (Finset.mem_filter.mp hx).2
          have h2 := (Finset.mem_filter.mp hy).2
          have hv : x.1.val = y.1.val := congrArg Fin.val hxy
          exact Prod.ext hxy (Fin.ext (by omega))
        · intro j _
          refine ⟨(j, j.castSucc), ?_, rfl⟩
          simp [S_eq]
        · intro x hx
          have heq : x.2 = x.1.castSucc := Fin.ext (Finset.mem_filter.mp hx).2
          simp only [F, heq, Fin.val_castSucc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
            one_smul]
      have hSs : ∑ x ∈ S_s, F x =
          ∑ j : Fin (m + 2), -(Finsupp.single (ordFace j.succ (prismVertex t j)) (1 : ZMod p)) := by
        refine Finset.sum_nbij (fun x => x.1) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro x hx y hy hxy
          dsimp only at hxy
          have h1 := (Finset.mem_filter.mp hx).2
          have h2 := (Finset.mem_filter.mp hy).2
          have hv : x.1.val = y.1.val := congrArg Fin.val hxy
          exact Prod.ext hxy (Fin.ext (by omega))
        · intro j _
          refine ⟨(j, j.succ), ?_, rfl⟩
          simp [S_s]
        · intro x hx
          have heq : x.2 = x.1.succ := Fin.ext (Finset.mem_filter.mp hx).2
          simp only [F, heq, Fin.val_succ]
          have hs : (-1 : ZMod p) ^ x.1.val * (-1 : ZMod p) ^ (x.1.val + 1) = -1 := by
            rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
          rw [hs, neg_one_smul]
      rw [hSeq, hSs]
      conv_lhs => arg 1; rw [Fin.sum_univ_succ]
      conv_lhs => arg 2; rw [Fin.sum_univ_castSucc]
      rw [Fin.castSucc_zero, Fin.succ_last, hdiag0, hdiagLast]
      have hmid : ∑ j : Fin (m + 1), Finsupp.single (ordFace j.succ.castSucc (prismVertex t j.succ)) (1 : ZMod p) +
          ∑ j : Fin (m + 1), -(Finsupp.single (ordFace j.castSucc.succ (prismVertex t j.castSucc)) (1 : ZMod p)) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        have h1 : j.succ.castSucc = (⟨j.val + 1, by omega⟩ : Fin (m + 3)) := Fin.ext (by simp)
        have h2 : j.castSucc.succ = (⟨j.val + 1, by omega⟩ : Fin (m + 3)) := Fin.ext (by simp)
        rw [h1, h2, hdiag_mid j, add_neg_cancel]
      abel_nf at hmid ⊢
      rw [← add_assoc, hmid, zero_add]
    -- Split second double sum `(i, j) : Fin (m + 2) x Fin (m + 1)` into `i <= j` and `j < i`:
    let G : Fin (m + 2) × Fin (m + 1) → OrdChain p (V × Fin 2) (m + 1) :=
      fun y => (((-1 : ZMod p) ^ y.1.val) * ((-1 : ZMod p) ^ y.2.val)) •
        Finsupp.single (prismVertex (ordFace y.1 t) y.2) (1 : ZMod p)
    let T_le := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 1))).filter fun y => y.1.val ≤ y.2.val
    let T_gt := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 1))).filter fun y => y.2.val < y.1.val
    have hpartG : ∑ y : Fin (m + 2) × Fin (m + 1), G y =
        (∑ y ∈ T_le, G y) + (∑ y ∈ T_gt, G y) := by
      have hu : (Finset.univ : Finset (Fin (m + 2) × Fin (m + 1))) = T_le ∪ T_gt := by
        ext y; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, T_le, T_gt,
          true_iff]; omega
      rw [hu, Finset.sum_union]
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_filter, T_le, T_gt] at h1 h2; omega
    have hcancel_lt : (∑ x ∈ S_lt, F x) + (∑ y ∈ T_le, G y) = 0 := by
      have hbij : ∑ x ∈ S_lt, F x = ∑ y ∈ T_le, -(G y) := by
        refine Finset.sum_bij
          (fun x hx => (⟨x.2.val, by
              have hlt := (Finset.mem_filter.mp hx).2; have := x.1.isLt; omega⟩,
            ⟨x.1.val - 1, by have := x.1.isLt; omega⟩))
          ?_ ?_ ?_ ?_
        · intro x hx
          have hlt := (Finset.mem_filter.mp hx).2
          simp only [T_le, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro x hx y hy hxy
          have h1 := (Finset.mem_filter.mp hx).2
          have h2 := (Finset.mem_filter.mp hy).2
          have ha := congrArg (fun p' : Fin (m + 2) × Fin (m + 1) => p'.1.val) hxy
          have hb := congrArg (fun p' : Fin (m + 2) × Fin (m + 1) => p'.2.val) hxy
          dsimp only at ha hb
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext ha)
        · intro y hy
          have hle := (Finset.mem_filter.mp hy).2
          refine ⟨(y.2.succ, ⟨y.1.val, by have := y.1.isLt; omega⟩), ?_, ?_⟩
          · simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_mk]; omega
          · ext <;> simp
        · intro x hx
          have hlt := (Finset.mem_filter.mp hx).2
          simp only [F, G, hface_lt x.1 x.2 hlt, ← neg_smul]
          congr 1
          have hx1 : x.1.val = (x.1.val - 1) + 1 := by omega
          conv_lhs => rw [hx1, pow_succ]
          ring
      rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
    have hcancel_gt : (∑ x ∈ S_gt, F x) + (∑ y ∈ T_gt, G y) = 0 := by
      have hbij : ∑ x ∈ S_gt, F x = ∑ y ∈ T_gt, -(G y) := by
        refine Finset.sum_bij
          (fun x hx => (⟨x.2.val - 1, by have := x.2.isLt; omega⟩,
            ⟨x.1.val, by
              have hgt := (Finset.mem_filter.mp hx).2; have := x.2.isLt; omega⟩))
          ?_ ?_ ?_ ?_
        · intro x hx
          have hgt := (Finset.mem_filter.mp hx).2
          simp only [T_gt, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro x hx y hy hxy
          have h1 := (Finset.mem_filter.mp hx).2
          have h2 := (Finset.mem_filter.mp hy).2
          have ha := congrArg (fun p' : Fin (m + 2) × Fin (m + 1) => p'.1.val) hxy
          have hb := congrArg (fun p' : Fin (m + 2) × Fin (m + 1) => p'.2.val) hxy
          dsimp only at ha hb
          exact Prod.ext (Fin.ext hb) (Fin.ext (by omega))
        · intro y hy
          have hgt := (Finset.mem_filter.mp hy).2
          refine ⟨(y.2.castSucc, ⟨y.1.val + 1, by have := y.1.isLt; omega⟩), ?_, ?_⟩
          · simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_mk]; omega
          · ext <;> simp
        · intro x hx
          have hgt := (Finset.mem_filter.mp hx).2
          simp only [F, G, hface_gt x.1 x.2 hgt, ← neg_smul]
          congr 1
          have hx2 : x.2.val = (x.2.val - 1) + 1 := by omega
          conv_lhs => rw [hx2, pow_succ]
          ring
      rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
    simp only [one_mul, Finset.univ_product_univ]
    have hF_eq : ∑ x : Fin (m + 2) × Fin (m + 3),
        (((-1 : ZMod p) ^ x.1.val) * ((-1 : ZMod p) ^ x.2.val)) •
          Finsupp.single (ordFace x.2 (prismVertex t x.1)) (1 : ZMod p) =
        ∑ x : Fin (m + 2) × Fin (m + 3), F x := rfl
    have hG_eq : ∑ y : Fin (m + 2) × Fin (m + 1),
        (((-1 : ZMod p) ^ y.1.val) * ((-1 : ZMod p) ^ y.2.val)) •
          Finsupp.single (prismVertex (ordFace y.1 t) y.2) (1 : ZMod p) =
        ∑ y : Fin (m + 2) × Fin (m + 1), G y := rfl
    rw [hF_eq, hG_eq, hpart, hpartG]
    calc
      (∑ x ∈ S_lt, F x) + (∑ x ∈ S_eq, F x) + (∑ x ∈ S_s, F x) + (∑ x ∈ S_gt, F x) +
          ((∑ y ∈ T_le, G y) + (∑ y ∈ T_gt, G y))
        = ((∑ x ∈ S_lt, F x) + (∑ y ∈ T_le, G y)) +
          ((∑ x ∈ S_gt, F x) + (∑ y ∈ T_gt, G y)) +
          ((∑ x ∈ S_eq, F x) + (∑ x ∈ S_s, F x)) := by abel
      _ = 0 + 0 + (Finsupp.single (fun r => (t r, (1 : Fin 2))) 1 -
          Finsupp.single (fun r => (t r, (0 : Fin 2))) 1) := by
          rw [hcancel_lt, hcancel_gt, hdiag_sum]
      _ = _ := by simp

/-! 1D reflected `L`-grid interval prism `gridPrism` and iterated `Q`-cube `cubeChain`. -/

private def gridEdgeSign (p : ℕ) {L : ℕ} (i : Fin L) : ZMod p :=
  if i.val % 2 = 0 then 1 else -1

private def gridEvenEnd {L : ℕ} (i : Fin L) : Fin (L + 1) :=
  if i.val % 2 = 0 then i.castSucc else i.succ

private def gridOddEnd {L : ℕ} (i : Fin L) : Fin (L + 1) :=
  if i.val % 2 = 0 then i.succ else i.castSucc

private def gridEdgeMap {L : ℕ} (i : Fin L) (b : Fin 2) : Fin (L + 1) :=
  if b = 0 then gridEvenEnd i else gridOddEnd i

private lemma gridEdge_telescope {p : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    {L : ℕ} (u : Fin (L + 1) → M) :
    ∑ i : Fin L, gridEdgeSign p i • (u (gridOddEnd i) - u (gridEvenEnd i)) =
      u (Fin.last L) - u 0 := by
  have hstep : ∀ i : Fin L,
      gridEdgeSign p i • (u (gridOddEnd i) - u (gridEvenEnd i)) = u i.succ - u i.castSucc := by
    intro i
    by_cases h : i.val % 2 = 0
    · simp [gridEdgeSign, gridOddEnd, gridEvenEnd, h]
    · simp [gridEdgeSign, gridOddEnd, gridEvenEnd, h, neg_sub]
  simp_rw [hstep]
  clear hstep
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [ih (fun i => u i.castSucc)]
    change (u (Fin.last L).castSucc - u 0) + (u (Fin.last (L + 1)) - u (Fin.last L).castSucc) =
      u (Fin.last (L + 1)) - u 0
    abel

/-- Reflected `L`-segment interval prism `OrdChain V m -> OrdChain (V x Fin (L + 1)) (m + 1)`. -/
private def gridPrism (p : ℕ) (L : ℕ) (V : Type*) (m : ℕ) :
    OrdChain p V m →ₗ[ZMod p] OrdChain p (V × Fin (L + 1)) (m + 1) :=
  ∑ i : Fin L, gridEdgeSign p i •
    (ordChainMap p (Prod.map id (gridEdgeMap i)) (m + 1)).comp (unitPrism p V m)

private lemma gridPrism_diff_zero (p L : ℕ) (V : Type*) (c : OrdChain p V 0) :
    ordDiff p (V × Fin (L + 1)) 0 (gridPrism p L V 0 c) =
      ordChainMap p (fun v => (v, Fin.last L)) 0 c -
      ordChainMap p (fun v => (v, (0 : Fin (L + 1)))) 0 c := by
  simp only [gridPrism, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul]
  have h1 : ∀ i : Fin L, ordDiff p (V × Fin (L + 1)) 0
      (ordChainMap p (Prod.map id (gridEdgeMap i)) 1 (unitPrism p V 0 c)) =
      ordChainMap p (fun v => (v, gridOddEnd i)) 0 c -
      ordChainMap p (fun v => (v, gridEvenEnd i)) 0 c := by
    intro i
    have hcomm := congrFun (congrArg DFunLike.coe
      (ordChainMap_diff p (Prod.map (id : V → V) (gridEdgeMap i)) 0)) (unitPrism p V 0 c)
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm, unitPrism_diff_zero, map_sub]
    have hc1 := congrFun (congrArg DFunLike.coe
      (ordChainMap_comp p (Prod.map (id : V → V) (gridEdgeMap i)) (fun v => (v, (1 : Fin 2))) 0)) c
    have hc0 := congrFun (congrArg DFunLike.coe
      (ordChainMap_comp p (Prod.map (id : V → V) (gridEdgeMap i)) (fun v => (v, (0 : Fin 2))) 0)) c
    simp only [LinearMap.comp_apply] at hc1 hc0
    rw [hc1, hc0]
    rfl
  simp_rw [h1]
  exact gridEdge_telescope (p := p) (fun j : Fin (L + 1) => ordChainMap p (fun v => (v, j)) 0 c)

private lemma gridPrism_diff_succ (p L : ℕ) (V : Type*) (m : ℕ) (c : OrdChain p V (m + 1)) :
    ordDiff p (V × Fin (L + 1)) (m + 1) (gridPrism p L V (m + 1) c) +
      gridPrism p L V m (ordDiff p V m c) =
      ordChainMap p (fun v => (v, Fin.last L)) (m + 1) c -
      ordChainMap p (fun v => (v, (0 : Fin (L + 1)))) (m + 1) c := by
  simp only [gridPrism, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
  have h1 : ∀ i : Fin L,
      ordDiff p (V × Fin (L + 1)) (m + 1)
        (ordChainMap p (Prod.map id (gridEdgeMap i)) (m + 2) (unitPrism p V (m + 1) c)) +
      ordChainMap p (Prod.map id (gridEdgeMap i)) (m + 1) (unitPrism p V m (ordDiff p V m c)) =
      ordChainMap p (fun v => (v, gridOddEnd i)) (m + 1) c -
      ordChainMap p (fun v => (v, gridEvenEnd i)) (m + 1) c := by
    intro i
    have hcomm := congrFun (congrArg DFunLike.coe
      (ordChainMap_diff p (Prod.map (id : V → V) (gridEdgeMap i)) (m + 1))) (unitPrism p V (m + 1) c)
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm, ← map_add, unitPrism_diff_succ, map_sub]
    have hc1 := congrFun (congrArg DFunLike.coe
      (ordChainMap_comp p (Prod.map (id : V → V) (gridEdgeMap i)) (fun v => (v, (1 : Fin 2))) (m + 1))) c
    have hc0 := congrFun (congrArg DFunLike.coe
      (ordChainMap_comp p (Prod.map (id : V → V) (gridEdgeMap i)) (fun v => (v, (0 : Fin 2))) (m + 1))) c
    simp only [LinearMap.comp_apply] at hc1 hc0
    rw [hc1, hc0]
    rfl
  simp_rw [h1]
  exact gridEdge_telescope (p := p) (fun j : Fin (L + 1) => ordChainMap p (fun v => (v, j)) (m + 1) c)

/-- Suspension evaluation of `gridPrism`: integrating `u(front) * (b(last) - b(prev))` over `gridPrism`
    equals `(-1)^m * (b(L) - b(0)) * eval u c`! -/
private lemma gridPrism_integrate {p L m : ℕ} {V : Type*}
    (u : OrdTuple V m → ZMod p) (b : Fin (L + 1) → ZMod p) (c : OrdChain p V m) :
    Finsupp.linearCombination (ZMod p)
      (fun t : OrdTuple (V × Fin (L + 1)) (m + 1) =>
        u (fun r => (t r.castSucc).1) * (b (t (Fin.last (m + 1))).2 - b (t (Fin.last m).castSucc).2))
      (gridPrism p L V m c) =
    ((-1 : ZMod p) ^ m * (b (Fin.last L) - b 0)) *
      Finsupp.linearCombination (ZMod p) u c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | single t a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, smul_eq_mul]
    rw [mul_left_comm]
    congr 1
    simp only [gridPrism, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      unitPrism, ordChainMap, Finsupp.linearCombination_single, one_smul, map_sum, map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, smul_eq_mul]
    have hinner : ∀ (i : Fin L) (j : Fin (m + 1)),
        u (fun r => (Prod.map id (gridEdgeMap i) (prismVertex t j r.castSucc)).1) *
          (b (Prod.map id (gridEdgeMap i) (prismVertex t j (Fin.last (m + 1)))).2 -
           b (Prod.map id (gridEdgeMap i) (prismVertex t j (Fin.last m).castSucc)).2) =
        if j = Fin.last m then u t * (b (gridOddEnd i) - b (gridEvenEnd i)) else 0 := by
      intro i j
      by_cases hj : j = Fin.last m
      · subst hj
        rw [if_pos rfl]
        have hfront : (fun r : Fin (m + 1) =>
            (Prod.map id (gridEdgeMap i) (prismVertex t (Fin.last m) r.castSucc)).1) = t := by
          funext r
          simp only [prismVertex, Prod.map, id_eq, Fin.val_castSucc, Fin.val_last]
          rw [dif_pos (Nat.le_of_lt_succ r.isLt)]
        rw [hfront]
        simp [prismVertex, gridEdgeMap]
      · rw [if_neg hj]
        have hjlt : j.val < m := by
          have hne : j.val ≠ m := fun h => hj (Fin.ext h)
          have := j.isLt; omega
        have h1 : ¬ (m < j.val) := by omega
        have h2 : ¬ (m ≤ j.val) := by omega
        simp [prismVertex, h1, h2]
    simp_rw [hinner]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_last,
      one_mul]
    have hpull : (∑ i : Fin L, gridEdgeSign p i *
        (((-1 : ZMod p) ^ m) * (u t * (b (gridOddEnd i) - b (gridEvenEnd i))))) =
        ((-1 : ZMod p) ^ m * u t) *
        ∑ i : Fin L, gridEdgeSign p i * (b (gridOddEnd i) - b (gridEvenEnd i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull]
    have htel : (∑ i : Fin L, gridEdgeSign p i * (b (gridOddEnd i) - b (gridEvenEnd i))) =
        b (Fin.last L) - b 0 := gridEdge_telescope (p := p) b
    rw [htel]
    ring

private lemma mem_support_finset_sum {ι α M : Type*} [AddCommMonoid M]
    {s : Finset ι} {f : ι → α →₀ M} {a : α} (h : a ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, a ∈ (f i).support := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert i s hi ih =>
    rw [Finset.sum_insert hi] at h
    rcases Finset.mem_union.mp (Finsupp.support_add h) with h1 | h2
    · exact ⟨i, Finset.mem_insert_self i s, h1⟩
    · obtain ⟨j, hj, hja⟩ := ih h2
      exact ⟨j, Finset.mem_insert_of_mem hj, hja⟩

private def snocGrid {L Q : ℕ} (v : Fin Q → Fin (L + 1)) (a : Fin (L + 1)) :
    Fin (Q + 1) → Fin (L + 1) :=
  Fin.snoc (α := fun _ => Fin (L + 1)) v a

/-- Solid `L`-grid `Q`-cube chain `cubeChain p L Q : OrdChain p (Fin Q -> Fin (L + 1)) Q`. -/
private def cubeChain (p L : ℕ) : (Q : ℕ) → OrdChain p (Fin Q → Fin (L + 1)) Q
  | 0 => Finsupp.single (fun _ => Fin.elim0) 1
  | Q + 1 =>
      ordChainMap p (fun x : (Fin Q → Fin (L + 1)) × Fin (L + 1) => snocGrid x.1 x.2) (Q + 1)
        (gridPrism p L (Fin Q → Fin (L + 1)) Q (cubeChain p L Q))

private def isUnitCellFace {L Q : ℕ} {m : ℕ} (t : OrdTuple (Fin Q → Fin (L + 1)) m) : Prop :=
  ∀ r1 r2 : Fin (m + 1), ∀ i : Fin Q,
    ((t r1 i).val : ℤ) - ((t r2 i).val : ℤ) ≤ 1

private def isBoundaryTuple {L Q : ℕ} {m : ℕ} (t : OrdTuple (Fin Q → Fin (L + 1)) m) : Prop :=
  ∃ i : Fin Q, (∀ r : Fin (m + 1), t r i = 0) ∨ (∀ r : Fin (m + 1), t r i = Fin.last L)

private lemma cubeChain_unitCell (p L : ℕ) :
    ∀ (Q : ℕ), ∀ t ∈ (cubeChain p L Q).support, isUnitCellFace t := by
  intro Q
  induction Q with
  | zero =>
    intro t _ _ _ i
    exact Fin.elim0 i
  | succ Q ih =>
    intro t ht
    -- Trace support of `cubeChain (Q + 1)` through `ordChainMap snoc ∘ gridPrism`:
    have hsupp : ∃ t0 ∈ (cubeChain p L Q).support, ∃ (i : Fin L) (j : Fin (Q + 1)),
        t = fun r => snocGrid (prismVertex t0 j r).1 (gridEdgeMap i (prismVertex t0 j r).2) := by
      have h0 : cubeChain p L (Q + 1) =
          ∑ t0 ∈ (cubeChain p L Q).support, ∑ i : Fin L, ∑ j : Fin (Q + 1),
            ((cubeChain p L Q t0) * gridEdgeSign p i * ((-1 : ZMod p) ^ j.val)) •
              Finsupp.single (fun r => snocGrid (prismVertex t0 j r).1
                (gridEdgeMap i (prismVertex t0 j r).2)) (1 : ZMod p) := by
        change ordChainMap p (fun x : (Fin Q → Fin (L + 1)) × Fin (L + 1) => snocGrid x.1 x.2) (Q + 1)
            (gridPrism p L (Fin Q → Fin (L + 1)) Q (cubeChain p L Q)) = _
        conv_lhs => rw [← Finsupp.sum_single (cubeChain p L Q), Finsupp.sum]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun t0 _ => ?_
        rw [← mul_one (cubeChain p L Q t0), ← smul_eq_mul, ← Finsupp.smul_single]
        simp only [map_smul, gridPrism, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, unitPrism, ordChainMap, Finsupp.linearCombination_single, one_smul,
          map_sum, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1; ring
      rw [h0] at ht
      obtain ⟨t0, ht0, ht1⟩ := mem_support_finset_sum ht
      obtain ⟨i, _, ht2⟩ := mem_support_finset_sum ht1
      obtain ⟨j, _, ht3⟩ := mem_support_finset_sum ht2
      have ht4 := Finsupp.support_smul ht3
      exact ⟨t0, ht0, i, j, Finset.mem_singleton.mp (Finsupp.support_single_subset ht4)⟩
    obtain ⟨t0, ht0, i, j, rfl⟩ := hsupp
    intro r1 r2 coord
    refine Fin.lastCases ?_ ?_ coord
    · simp only [snocGrid, Fin.snoc_last]
      have hval : ∀ b : Fin 2, (gridEdgeMap i b).val = i.val ∨ (gridEdgeMap i b).val = i.val + 1 := by
        intro b; unfold gridEdgeMap gridEvenEnd gridOddEnd
        split_ifs <;> simp
      rcases hval (prismVertex t0 j r1).2 with h1 | h1 <;>
        rcases hval (prismVertex t0 j r2).2 with h2 | h2 <;> omega
    · intro c
      simp only [snocGrid, Fin.snoc_castSucc]
      have hfirst : ∀ r : Fin (Q + 2), ∃ r' : Fin (Q + 1), (prismVertex t0 j r).1 = t0 r' := by
        intro r; unfold prismVertex; split_ifs <;> exact ⟨_, rfl⟩
      obtain ⟨r1', hr1⟩ := hfirst r1
      obtain ⟨r2', hr2⟩ := hfirst r2
      rw [hr1, hr2]
      exact ih t0 ht0 r1' r2' c

private lemma cubeChain_diff_boundary (p L : ℕ) :
    ∀ (Q : ℕ), ∀ t ∈ (ordDiff p (Fin (Q + 1) → Fin (L + 1)) Q (cubeChain p L (Q + 1))).support,
      isBoundaryTuple t := by
  intro Q
  induction Q with
  | zero =>
    intro t ht
    unfold cubeChain at ht
    have hcomm := congrFun (congrArg DFunLike.coe
      (ordChainMap_diff p (fun x : (Fin 0 → Fin (L + 1)) × Fin (L + 1) => snocGrid x.1 x.2) 0))
      (gridPrism p L (Fin 0 → Fin (L + 1)) 0 (cubeChain p L 0))
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm, gridPrism_diff_zero, map_sub] at ht
    simp only [cubeChain, ordChainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at ht
    have hsub : t ∈ (Finsupp.single (fun _ : Fin 1 =>
          snocGrid Fin.elim0 (Fin.last L)) (1 : ZMod p)).support ∪
        (Finsupp.single (fun _ : Fin 1 =>
          snocGrid Fin.elim0 (0 : Fin (L + 1))) (1 : ZMod p)).support :=
      Finsupp.support_sub ht
    rcases Finset.mem_union.mp hsub with h | h
    · have rfl' := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
      subst rfl'
      exact ⟨0, Or.inr fun _ => Fin.snoc_last _ _⟩
    · have rfl' := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
      subst rfl'
      exact ⟨0, Or.inl fun _ => Fin.snoc_last _ _⟩
  | succ Q ih =>
    intro t ht
    unfold cubeChain at ht
    have hcomm := congrFun (congrArg DFunLike.coe
      (ordChainMap_diff p (fun x : (Fin (Q + 1) → Fin (L + 1)) × Fin (L + 1) => snocGrid x.1 x.2) (Q + 1)))
      (gridPrism p L (Fin (Q + 1) → Fin (L + 1)) (Q + 1) (cubeChain p L (Q + 1)))
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm] at ht
    have hpr := eq_sub_of_add_eq (gridPrism_diff_succ p L (Fin (Q + 1) → Fin (L + 1)) Q (cubeChain p L (Q + 1)))
    rw [hpr, map_sub, map_sub] at ht
    have h1 := Finsupp.support_sub ht
    rcases Finset.mem_union.mp h1 with h12 | h3
    · have h2 := Finsupp.support_sub h12
      rcases Finset.mem_union.mp h2 with hL | h0
      · -- Supported on `last = L`:
        have hc := congrFun (congrArg DFunLike.coe
          (ordChainMap_comp p (fun x : (Fin (Q + 1) → Fin (L + 1)) × Fin (L + 1) => snocGrid x.1 x.2)
            (fun v => (v, Fin.last L)) (Q + 1))) (cubeChain p L (Q + 1))
        simp only [LinearMap.comp_apply] at hc
        rw [hc] at hL
        obtain ⟨t0, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hL)
        exact ⟨Fin.last (Q + 1), Or.inr fun r => by simp [snocGrid]⟩
      · -- Supported on `last = 0`:
        have hc := congrFun (congrArg DFunLike.coe
          (ordChainMap_comp p (fun x : (Fin (Q + 1) → Fin (L + 1)) × Fin (L + 1) => snocGrid x.1 x.2)
            (fun v => (v, (0 : Fin (L + 1)))) (Q + 1))) (cubeChain p L (Q + 1))
        simp only [LinearMap.comp_apply] at hc
        rw [hc] at h0
        obtain ⟨t0, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h0)
        exact ⟨Fin.last (Q + 1), Or.inl fun r => by simp [snocGrid]⟩
    · -- Supported on `snoc ∘ gridPrism (ordDiff (cubeChain (Q + 1)))`:
      have hsupp : ∃ t0 ∈ (ordDiff p (Fin (Q + 1) → Fin (L + 1)) Q (cubeChain p L (Q + 1))).support,
          ∃ (i : Fin L) (j : Fin (Q + 1)),
            t = fun r => snocGrid (prismVertex t0 j r).1 (gridEdgeMap i (prismVertex t0 j r).2) := by
        let dC := ordDiff p (Fin (Q + 1) → Fin (L + 1)) Q (cubeChain p L (Q + 1))
        have h0 : ordChainMap p (fun x : (Fin (Q + 1) → Fin (L + 1)) × Fin (L + 1) => snocGrid x.1 x.2) (Q + 1)
            (gridPrism p L (Fin (Q + 1) → Fin (L + 1)) Q dC) =
            ∑ t0 ∈ dC.support, ∑ i : Fin L, ∑ j : Fin (Q + 1),
              ((dC t0) * gridEdgeSign p i * ((-1 : ZMod p) ^ j.val)) •
                Finsupp.single (fun r => snocGrid (prismVertex t0 j r).1
                  (gridEdgeMap i (prismVertex t0 j r).2)) (1 : ZMod p) := by
          conv_lhs => rw [← Finsupp.sum_single dC, Finsupp.sum]
          simp only [map_sum]
          refine Finset.sum_congr rfl fun t0 _ => ?_
          rw [← mul_one (dC t0), ← smul_eq_mul, ← Finsupp.smul_single]
          simp only [map_smul, gridPrism, LinearMap.sum_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, unitPrism, ordChainMap, Finsupp.linearCombination_single, one_smul,
            map_sum, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          congr 1; ring
        rw [h0] at h3
        obtain ⟨t0, ht0, ht1⟩ := mem_support_finset_sum h3
        obtain ⟨i, _, ht2⟩ := mem_support_finset_sum ht1
        obtain ⟨j, _, ht3⟩ := mem_support_finset_sum ht2
        exact ⟨t0, ht0, i, j, Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul ht3))⟩
      obtain ⟨t0, ht0, i, j, rfl⟩ := hsupp
      obtain ⟨c, hc0 | hcL⟩ := ih t0 ht0
      · refine ⟨c.castSucc, Or.inl fun r => ?_⟩
        simp only [snocGrid, Fin.snoc_castSucc, prismVertex]
        split_ifs <;> exact hc0 _
      · refine ⟨c.castSucc, Or.inr fun r => ?_⟩
        simp only [snocGrid, Fin.snoc_castSucc, prismVertex]
        split_ifs <;> exact hcL _

/-- Evaluation of `prod_{i=0}^{Q-1} (b_i(t (i+1)) - b_i(t i))` on `cubeChain p L Q` is `+- 1`! -/
private lemma cubeChain_eval_coordCup {p L : ℕ}
    (Q : ℕ) (b : Fin Q → Fin (L + 1) → ZMod p)
    (hb : ∀ i : Fin Q, b i (Fin.last L) - b i 0 = 1) :
    Finsupp.linearCombination (ZMod p)
      (fun t : OrdTuple (Fin Q → Fin (L + 1)) Q =>
        ∏ i : Fin Q, (b i (t i.succ i) - b i (t i.castSucc i)))
      (cubeChain p L Q) =
    (-1 : ZMod p) ^ (Q * (Q - 1) / 2) := by
  induction Q with
  | zero => simp [cubeChain]
  | succ Q ih =>
    unfold cubeChain
    have hcomp : Finsupp.linearCombination (ZMod p)
        (fun t : OrdTuple (Fin (Q + 1) → Fin (L + 1)) (Q + 1) =>
          ∏ i : Fin (Q + 1), (b i (t i.succ i) - b i (t i.castSucc i)))
        (ordChainMap p (fun x : (Fin Q → Fin (L + 1)) × Fin (L + 1) => snocGrid x.1 x.2) (Q + 1)
          (gridPrism p L (Fin Q → Fin (L + 1)) Q (cubeChain p L Q))) =
        Finsupp.linearCombination (ZMod p)
          (fun t : OrdTuple ((Fin Q → Fin (L + 1)) × Fin (L + 1)) (Q + 1) =>
            (∏ i : Fin Q, (b i.castSucc ((t i.castSucc.succ).1 i) -
              b i.castSucc ((t i.castSucc.castSucc).1 i))) *
            (b (Fin.last Q) (t (Fin.last (Q + 1))).2 - b (Fin.last Q) (t (Fin.last Q).castSucc).2))
          (gridPrism p L (Fin Q → Fin (L + 1)) Q (cubeChain p L Q)) := by
      have hlin : ∀ c : OrdChain p ((Fin Q → Fin (L + 1)) × Fin (L + 1)) (Q + 1),
          Finsupp.linearCombination (ZMod p)
            (fun t : OrdTuple (Fin (Q + 1) → Fin (L + 1)) (Q + 1) =>
              ∏ i : Fin (Q + 1), (b i (t i.succ i) - b i (t i.castSucc i)))
            (ordChainMap p (fun x => snocGrid x.1 x.2) (Q + 1) c) =
          Finsupp.linearCombination (ZMod p)
            (fun t : OrdTuple ((Fin Q → Fin (L + 1)) × Fin (L + 1)) (Q + 1) =>
              (∏ i : Fin Q, (b i.castSucc ((t i.castSucc.succ).1 i) -
                b i.castSucc ((t i.castSucc.castSucc).1 i))) *
              (b (Fin.last Q) (t (Fin.last (Q + 1))).2 - b (Fin.last Q) (t (Fin.last Q).castSucc).2))
            c := by
        intro c
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp [hx, hy]
        | single t a =>
          rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single]
          simp only [map_smul, ordChainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
            Finsupp.linearCombination_single, smul_eq_mul, one_mul]
          congr 1
          rw [Fin.prod_univ_castSucc]
          simp only [snocGrid, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last]
      exact hlin _
    rw [hcomp]
    have hcast_eq : ∀ t : OrdTuple ((Fin Q → Fin (L + 1)) × Fin (L + 1)) (Q + 1),
        (∏ i : Fin Q, (b i.castSucc ((t i.castSucc.succ).1 i) -
          b i.castSucc ((t i.castSucc.castSucc).1 i))) =
        ∏ i : Fin Q, (b i.castSucc ((t i.succ.castSucc).1 i) -
          b i.castSucc ((t i.castSucc.castSucc).1 i)) := by
      intro t
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.succ_castSucc]
    simp_rw [hcast_eq]
    rw [gridPrism_integrate
      (fun t : OrdTuple (Fin Q → Fin (L + 1)) Q =>
        ∏ i : Fin Q, (b i.castSucc (t i.succ i) - b i.castSucc (t i.castSucc i)))
      (b (Fin.last Q)) (cubeChain p L Q)]
    rw [hb (Fin.last Q), mul_one, ih (fun i => b i.castSucc) (fun i => hb i.castSucc)]
    rw [← pow_add]
    congr 1
    have htri : Q + Q * (Q - 1) / 2 = (Q + 1) * Q / 2 := by
      cases Q with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel]
        have hmul : (n + 1 + 1) * (n + 1) = 2 * (n + 1) + (n + 1) * n := by ring
        rw [hmul, Nat.mul_add_div (by decide : 0 < 2)]
    simpa [Nat.add_sub_cancel] using htri

/-- Stokes evaluation of `ordVFix` on `ordDiff (cubeChain p L (Q + 1))` is `+- 1`! -/
private lemma cubeChain_diff_eval_vfix {p L : ℕ}
    (Q : ℕ) (b : Fin (Q + 1) → Fin (L + 1) → ZMod p)
    (hb : ∀ i : Fin (Q + 1), b i (Fin.last L) - b i 0 = 1) :
    Finsupp.linearCombination (ZMod p)
      (fun t : OrdTuple (Fin (Q + 1) → Fin (L + 1)) Q =>
        b 0 (t 0 0) * ∏ j : Fin Q, (b j.succ (t j.succ j.succ) - b j.succ (t j.castSucc j.succ)))
      (ordDiff p (Fin (Q + 1) → Fin (L + 1)) Q (cubeChain p L (Q + 1))) =
    (-1 : ZMod p) ^ ((Q + 1) * Q / 2) := by
  let V := Fin (Q + 1) → Fin (L + 1)
  let s0 : Fin (Q + 1) → DCochain p V Unit 0 := fun i σ => b i (σ.1 0 i)
  let tail : DCochain p V Unit Q := cupDeg1 Q fun j => dCobdry (s0 j.succ)
  let vfix : DCochain p V Unit Q := dCup (by omega : 0 + Q = Q) (s0 0) tail
  let embD : ∀ m, OrdChain p V m →ₗ[ZMod p] DChain p V Unit m := fun m =>
    Finsupp.lmapDomain (ZMod p) (ZMod p) fun t => (t, ContinuousMap.const _ ())
  have hemb_diff : ∀ m (c : OrdChain p V (m + 1)),
      dDiff p V Unit m (embD (m + 1) c) = embD m (ordDiff p V m c) := by
    intro m c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single t a =>
      rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, embD, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        dDiff, ordDiff, simpDiff_single, map_sum]
      congr 1
  have hcup_eval : ∀ (m : ℕ) (f : Fin m → V → ZMod p) (σ : DSimplex V Unit m),
      cupDeg1 m (fun i => dCobdry (fun τ : DSimplex V Unit 0 => f i (τ.1 0))) σ =
        ∏ i : Fin m, (f i (σ.1 i.succ) - f i (σ.1 i.castSucc)) := by
    intro m f σ
    induction m with
    | zero => simp [cupDeg1]
    | succ m ih =>
      simp only [cupDeg1, dCup]
      rw [Fin.prod_univ_succ]
      congr 1
      · change (∑ i : Fin 2, ((-1 : ZMod p) ^ i.val) *
            f 0 ((dFace i (dFront 1 (by omega) σ)).1 0)) = _
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
          dFace, barFace, faceTuple, dFront, barFront, Function.comp_apply]
        have h0 : (0 : Fin 2).succAbove 0 = 1 := by decide
        have h1 : (1 : Fin 2).succAbove 0 = 0 := by decide
        rw [h0, h1]
        have he1 : (⟨(1 : Fin 2).val, by omega⟩ : Fin (m + 1 + 1)) = (0 : Fin (m + 1)).succ := by
          ext; simp
        have he0 : (⟨(0 : Fin 2).val, by omega⟩ : Fin (m + 1 + 1)) = (0 : Fin (m + 1)).castSucc := by
          ext; simp
        rw [he1, he0]
        ring
      · rw [ih (fun i => f i.succ) (dBack 1 m (by omega) σ)]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [dBack, barBack]
        have h1 : (⟨1 + i.succ.val, by omega⟩ : Fin (m + 1 + 1)) = i.succ.succ := by
          ext; simp; omega
        have h2 : (⟨1 + i.castSucc.val, by omega⟩ : Fin (m + 1 + 1)) = i.succ.castSucc := by
          ext; simp; omega
        rw [h1, h2]
  have hvfix_eval : ∀ t : OrdTuple V Q,
      vfix (t, ContinuousMap.const _ ()) =
        b 0 (t 0 0) * ∏ j : Fin Q, (b j.succ (t j.succ j.succ) - b j.succ (t j.castSucc j.succ)) := by
    intro t
    simp only [vfix, dCup, s0, tail]
    congr 1
    rw [hcup_eval Q (fun j v => b j.succ (v j.succ))
      (dBack 0 Q (by omega) (t, ContinuousMap.const _ ()))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [dBack, barBack]
    have h1 : (⟨0 + j.succ.val, by omega⟩ : Fin (Q + 1)) = j.succ := by ext; simp
    have h2 : (⟨0 + j.castSucc.val, by omega⟩ : Fin (Q + 1)) = j.castSucc := by ext; simp
    rw [h1, h2]
  have hcob_eval : ∀ t : OrdTuple V (Q + 1),
      dCobdry vfix (t, ContinuousMap.const _ ()) =
        ∏ i : Fin (Q + 1), (b i (t i.succ i) - b i (t i.castSucc i)) := by
    intro t
    simp only [vfix]
    rw [dCobdry_dCup, cupDeg1_closed Q _ (fun _ => dCobdry_comp _)]
    simp only [Pi.add_apply, Pi.smul_apply, dCup, Pi.zero_apply, mul_zero, smul_zero, add_zero]
    have hprod :
        dCobdry (s0 0) (dFront 1 (by omega) (t, ContinuousMap.const _ ())) *
          tail (dBack 1 Q (by omega) (t, ContinuousMap.const _ ())) =
        cupDeg1 (Q + 1) (fun i => dCobdry (s0 i)) (t, ContinuousMap.const _ ()) := rfl
    rw [hprod]
    exact hcup_eval (Q + 1) (fun i v => b i (v i)) (t, ContinuousMap.const _ ())
  have hemb_eval : ∀ (m : ℕ) (φ : DCochain p V Unit m) (c : OrdChain p V m),
      Finsupp.linearCombination (ZMod p) (fun t : OrdTuple V m => φ (t, ContinuousMap.const _ ())) c =
        dEval φ (embD m c) := by
    intro m φ c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single t a => simp [embD, dEval]
  have hstokes : ∀ (c : OrdChain p V (Q + 1)),
      Finsupp.linearCombination (ZMod p)
        (fun t : OrdTuple V Q =>
          b 0 (t 0 0) * ∏ j : Fin Q, (b j.succ (t j.succ j.succ) - b j.succ (t j.castSucc j.succ)))
        (ordDiff p V Q c) =
      Finsupp.linearCombination (ZMod p)
        (fun t : OrdTuple V (Q + 1) =>
          ∏ i : Fin (Q + 1), (b i (t i.succ i) - b i (t i.castSucc i))) c := by
    intro c
    have h1 : (fun t : OrdTuple V Q =>
        b 0 (t 0 0) * ∏ j : Fin Q, (b j.succ (t j.succ j.succ) - b j.succ (t j.castSucc j.succ))) =
        fun t => vfix (t, ContinuousMap.const _ ()) := funext fun t => (hvfix_eval t).symm
    have h2 : (fun t : OrdTuple V (Q + 1) =>
        ∏ i : Fin (Q + 1), (b i (t i.succ i) - b i (t i.castSucc i))) =
        fun t => dCobdry vfix (t, ContinuousMap.const _ ()) := funext fun t => (hcob_eval t).symm
    rw [h1, h2, hemb_eval Q vfix (ordDiff p V Q c), hemb_eval (Q + 1) (dCobdry vfix) c,
      ← hemb_diff Q c, ← dEval_dCobdry]
  rw [hstokes]
  exact cubeChain_eval_coordCup (Q + 1) b hb

/-- Grid coordinates in `[-1, 1]^Q` from `Fin Q -> Fin (L + 1)`. -/
private def gridCoords (L Q : ℕ) (v : Fin Q → Fin (L + 1)) (i : Fin Q) : ℝ :=
  -1 + 2 * ((v i).val : ℝ) / (L : ℝ)

private lemma gridCoords_boundary_norm {L Q : ℕ} (hL : 0 < L)
    (v : Fin Q → Fin (L + 1)) (hv : ∃ i : Fin Q, v i = 0 ∨ v i = Fin.last L) :
    ‖gridCoords L Q v‖ = 1 := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  rw [Pi.norm_def]
  have hle : ∀ i : Fin Q, ‖gridCoords L Q v i‖ ≤ 1 := by
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have hvi : ((v i).val : ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ (v i).isLt
    have hv0 : (0 : ℝ) ≤ (v i).val := Nat.cast_nonneg _
    have hdiv1 : (0 : ℝ) ≤ 2 * (v i).val / L := by positivity
    have hdiv2 : 2 * ((v i).val : ℝ) / L ≤ 2 := by
      rw [div_le_iff₀ hLpos]; linarith
    unfold gridCoords; constructor <;> linarith
  obtain ⟨i0, hi0 | hi0⟩ := hv
  · have heq : ‖gridCoords L Q v i0‖ = 1 := by
      simp [gridCoords, hi0]
    have hle' : (Finset.univ.sup fun i => ‖gridCoords L Q v i‖₊) ≤ 1 :=
      Finset.sup_le fun i _ => by exact_mod_cast hle i
    have hge' : (1 : NNReal) ≤ Finset.univ.sup fun i => ‖gridCoords L Q v i‖₊ := by
      have : (‖gridCoords L Q v i0‖₊) ≤ Finset.univ.sup fun i => ‖gridCoords L Q v i‖₊ :=
        Finset.le_sup (f := fun i => ‖gridCoords L Q v i‖₊) (Finset.mem_univ i0)
      have h1 : ‖gridCoords L Q v i0‖₊ = 1 := NNReal.eq (by simpa using heq)
      rwa [h1] at this
    exact_mod_cast le_antisymm hle' hge'
  · have heq : ‖gridCoords L Q v i0‖ = 1 := by
      unfold gridCoords
      rw [hi0, Fin.val_last]
      have : -1 + 2 * (L : ℝ) / (L : ℝ) = 1 := by field_simp [hLpos.ne']; ring
      rw [this]; norm_num
    have hle' : (Finset.univ.sup fun i => ‖gridCoords L Q v i‖₊) ≤ 1 :=
      Finset.sup_le fun i _ => by exact_mod_cast hle i
    have hge' : (1 : NNReal) ≤ Finset.univ.sup fun i => ‖gridCoords L Q v i‖₊ := by
      have : (‖gridCoords L Q v i0‖₊) ≤ Finset.univ.sup fun i => ‖gridCoords L Q v i‖₊ :=
        Finset.le_sup (f := fun i => ‖gridCoords L Q v i‖₊) (Finset.mem_univ i0)
      have h1 : ‖gridCoords L Q v i0‖₊ = 1 := NNReal.eq (by simpa using heq)
      rwa [h1] at this
    exact_mod_cast le_antisymm hle' hge'

private lemma continuous_fixedCoordEquiv_val {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s) :
    Continuous (fun v : Fin (fixedDim k s d) → ℝ =>
      (fixedCoordEquiv p α k s d hks v).val) := by
  let L : (Fin (fixedDim k s d) → ℝ) →ₗ[ℝ] TargetE p α k s d :=
    (FixedSubspace p α k s d).subtype.comp (fixedCoordEquiv p α k s d hks).toLinearMap
  have heq : (fun v : Fin (fixedDim k s d) → ℝ => (fixedCoordEquiv p α k s d hks v).val) =
      fun v => ∑ i : Fin (fixedDim k s d), v i • L (Pi.single i 1) := by
    funext v
    have hv : v = ∑ i : Fin (fixedDim k s d), v i • Pi.single (M := fun _ => ℝ) i (1 : ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    change L v = _
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul L (v i) _
  rw [heq]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_apply (A := fun _ : Fin (fixedDim k s d) => ℝ) i).smul continuous_const

private lemma fixedSphereEmbed_uniformContinuous {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (u v : Fin (fixedDim k s d) → ℝ) (hu : u ≠ 0) (hv : v ≠ 0),
        ‖u‖ = 1 → ‖v‖ = 1 → dist u v < δ →
        dist (fixedSphereEmbed p α k s d hks u hu) (fixedSphereEmbed p α k s d hks v hv) < ε := by
  let S : Set (Fin (fixedDim k s d) → ℝ) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let g : (Fin (fixedDim k s d) → ℝ) → TargetE p α k s d := fun v =>
    ‖(fixedCoordEquiv p α k s d hks v).val‖⁻¹ • (fixedCoordEquiv p α k s d hks v).val
  have hlin : Continuous (fun v : Fin (fixedDim k s d) → ℝ =>
      (fixedCoordEquiv p α k s d hks v).val) :=
    continuous_fixedCoordEquiv_val hks
  have hg_cont : ContinuousOn g S := by
    refine ContinuousOn.inv₀ (continuous_norm.comp hlin).continuousOn (fun v hv => ?_) |>.smul hlin.continuousOn
    have hv0 : v ≠ 0 := by
      intro h0; dsimp only [S] at hv; rw [Metric.mem_sphere, h0, dist_self] at hv; norm_num at hv
    exact norm_ne_zero_iff.mpr fun h => hv0
      ((fixedCoordEquiv p α k s d hks).map_eq_zero_iff.mp (Subtype.ext h))
  have huc := hS_comp.uniformContinuousOn_of_continuous hg_cont
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨δ, hδ, fun u v hu hv hnu hnv hduv => ?_⟩
  have huS : u ∈ S := by dsimp only [S]; rw [Metric.mem_sphere, dist_zero_right]; exact hnu
  have hvS : v ∈ S := by dsimp only [S]; rw [Metric.mem_sphere, dist_zero_right]; exact hnv
  have hdist : dist (fixedSphereEmbed p α k s d hks u hu) (fixedSphereEmbed p α k s d hks v hv) =
      dist (g u) (g v) := Subtype.dist_eq _ _
  rw [hdist]
  exact hδ_unif u huS v hvS hduv

private lemma ordDiff_eq_zero_of_push {p : ℕ} {V W : Type*} (f : V → W)
    (hf : Function.Injective f) (n : ℕ)
    (x : OrdChain p V (n + 1)) (y : OrdChain p W (n + 2))
    (hxy : ordChainMap p f (n + 1) x = ordDiff p W (n + 1) y) :
    ordDiff p V n x = 0 := by
  have hinj : Function.Injective (ordChainMap p f n) := by
    intro u v huv; ext t
    have h' := congrFun (congrArg DFunLike.coe huv) (fun r => f (t r))
    have hl : Function.Injective (fun s : OrdTuple V n => fun r => f (s r)) :=
      fun s1 s2 hs => funext fun r => hf (congrFun hs r)
    simp only [ordChainMap, Finsupp.lmapDomain_apply] at h'
    rwa [Finsupp.mapDomain_apply_of_injective hl u t,
      Finsupp.mapDomain_apply_of_injective hl v t] at h'
  apply hinj
  rw [map_zero]
  have hc := congrFun (congrArg DFunLike.coe (ordChainMap_diff p f n)) x
  simp only [LinearMap.comp_apply] at hc
  rw [hc, hxy]
  exact congrFun (congrArg DFunLike.coe (ordDiff_comp p W n)) y

private abbrev GridBdryV (L Q : ℕ) :=
  { v : Fin Q → Fin (L + 1) // ∃ i : Fin Q, v i = 0 ∨ v i = Fin.last L }

private def gridBdryComplex (L Q : ℕ) : SimpComplex (GridBdryV L Q) where
  IsFace F := F.Nonempty ∧
    ∀ u ∈ F, ∀ v ∈ F, ∀ i : Fin Q, ((u.val i).val : ℤ) - ((v.val i).val : ℤ) ≤ 1
  nonempty_of_isFace h := h.1
  down_closed ht hst hs := ⟨hs, fun u hu v hv i => ht.2 u (hst hu) v (hst hv) i⟩

private def gridBdrySolid (p L Q : ℕ) (hQ : 1 ≤ Q) :
    OrdChain p (Fin Q → Fin (L + 1)) (Q - 1 + 1) :=
  ordChainMap p (fun v : Fin (Q - 1 + 1) → Fin (L + 1) =>
      v ∘ finCongr (show Q = Q - 1 + 1 by omega)) (Q - 1 + 1)
    (cubeChain p L (Q - 1 + 1))

private def gridBdryRaw (p L Q : ℕ) (hQ : 1 ≤ Q) :
    OrdChain p (Fin Q → Fin (L + 1)) (Q - 1) :=
  ordDiff p (Fin Q → Fin (L + 1)) (Q - 1) (gridBdrySolid p L Q hQ)

private lemma gridBdryRaw_bdry (p L Q : ℕ) (hQ : 1 ≤ Q) :
    ∀ t ∈ (gridBdryRaw p L Q hQ).support, isBoundaryTuple t ∧ isUnitCellFace t := by
  intro t ht
  have hQeq : Q - 1 + 1 = Q := by omega
  have hcomm := congrFun (congrArg DFunLike.coe
    (ordChainMap_diff p (fun v : Fin (Q - 1 + 1) → Fin (L + 1) => v ∘ finCongr hQeq.symm) (Q - 1)))
    (cubeChain p L (Q - 1 + 1))
  simp only [LinearMap.comp_apply] at hcomm
  dsimp only [gridBdryRaw, gridBdrySolid] at ht
  rw [← hcomm] at ht
  obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  constructor
  · obtain ⟨i, hi | hi⟩ := cubeChain_diff_boundary p L (Q - 1) t0 ht0
    · exact ⟨finCongr hQeq i, Or.inl fun r => by simpa using hi r⟩
    · exact ⟨finCongr hQeq i, Or.inr fun r => by simpa using hi r⟩
  · have hsub : ∃ s ∈ (cubeChain p L (Q - 1 + 1)).support, ∃ j : Fin (Q - 1 + 2), t0 = ordFace j s := by
      have h0 : ordDiff p (Fin (Q - 1 + 1) → Fin (L + 1)) (Q - 1) (cubeChain p L (Q - 1 + 1)) =
          ∑ s ∈ (cubeChain p L (Q - 1 + 1)).support, ∑ j : Fin (Q - 1 + 2),
            ((cubeChain p L (Q - 1 + 1) s) * ((-1 : ZMod p) ^ j.val)) •
              Finsupp.single (ordFace j s) (1 : ZMod p) := by
        conv_lhs => rw [← Finsupp.sum_single (cubeChain p L (Q - 1 + 1)), Finsupp.sum]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_one (cubeChain p L (Q - 1 + 1) s), ← smul_eq_mul, ← Finsupp.smul_single]
        simp only [map_smul, ordDiff, simpDiff_single, Finset.smul_sum, smul_smul,
          smul_eq_mul, mul_one]
      rw [h0] at ht0
      obtain ⟨s, hs, ht1⟩ := mem_support_finset_sum ht0
      obtain ⟨j, _, ht2⟩ := mem_support_finset_sum ht1
      exact ⟨s, hs, j, Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul ht2))⟩
    obtain ⟨s, hs, j, rfl⟩ := hsub
    intro r1 r2 i
    exact cubeChain_unitCell p L (Q - 1 + 1) s hs (j.succAbove r1) (j.succAbove r2) (finCongr hQeq.symm i)

private def gridBdryLiftTuple {L Q : ℕ} (t : OrdTuple (GridBdryV L Q) (Q - 1)) :
    OrdTuple (Fin Q → Fin (L + 1)) (Q - 1) :=
  fun r => (t r).val

private lemma gridBdryLiftTuple_injective {L Q : ℕ} :
    Function.Injective (gridBdryLiftTuple (L := L) (Q := Q)) :=
  fun _ _ h => funext fun r => Subtype.ext (congrFun h r)

private def gridBdryChain (p L Q : ℕ) (hQ : 1 ≤ Q) : OrdChain p (GridBdryV L Q) (Q - 1) :=
  Finsupp.comapDomain gridBdryLiftTuple (gridBdryRaw p L Q hQ)
    (gridBdryLiftTuple_injective (L := L) (Q := Q)).injOn

private lemma gridBdryChain_push (p L Q : ℕ) (hQ : 1 ≤ Q) :
    ordChainMap p (Subtype.val : GridBdryV L Q → Fin Q → Fin (L + 1)) (Q - 1)
      (gridBdryChain p L Q hQ) = gridBdryRaw p L Q hQ := by
  ext t
  change (Finsupp.mapDomain gridBdryLiftTuple (gridBdryChain p L Q hQ)) t = gridBdryRaw p L Q hQ t
  by_cases ht : t ∈ (gridBdryRaw p L Q hQ).support
  · obtain ⟨⟨i, hi⟩, _⟩ := gridBdryRaw_bdry p L Q hQ t ht
    let tV : OrdTuple (GridBdryV L Q) (Q - 1) := fun r => ⟨t r, ⟨i, by
      rcases hi with h0 | hL
      · exact Or.inl (h0 r)
      · exact Or.inr (hL r)⟩⟩
    have hlt : gridBdryLiftTuple tV = t := rfl
    rw [← hlt, Finsupp.mapDomain_apply_of_injective gridBdryLiftTuple_injective,
      gridBdryChain, Finsupp.comapDomain_apply]
  · have h0 : gridBdryRaw p L Q hQ t = 0 := Finsupp.notMem_support_iff.mp ht
    rw [h0]
    by_cases hex : ∃ tV : OrdTuple (GridBdryV L Q) (Q - 1), gridBdryLiftTuple tV = t
    · obtain ⟨tV, rfl⟩ := hex
      rw [Finsupp.mapDomain_apply_of_injective gridBdryLiftTuple_injective,
        gridBdryChain, Finsupp.comapDomain_apply, h0]
    · exact Finsupp.mapDomain_of_notMem_range _ _ hex

private lemma gridBdryChain_in (p L Q : ℕ) (hQ : 1 ≤ Q) :
    OrdChainIn (gridBdryComplex L Q) (gridBdryChain p L Q hQ) := by
  intro t ht
  have ht_raw : gridBdryLiftTuple t ∈ (gridBdryRaw p L Q hQ).support := by
    rw [Finsupp.mem_support_iff] at ht ⊢
    simpa [gridBdryChain, Finsupp.comapDomain_apply] using ht
  obtain ⟨_, hcell⟩ := gridBdryRaw_bdry p L Q hQ (gridBdryLiftTuple t) ht_raw
  refine ⟨⟨t 0, (@Finset.mem_image _ _ (Classical.decEq (GridBdryV L Q))).mpr
    ⟨0, Finset.mem_univ 0, rfl⟩⟩, ?_⟩
  intro u hu v hv i
  obtain ⟨r1, _, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq (GridBdryV L Q))).mp hu
  obtain ⟨r2, _, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq (GridBdryV L Q))).mp hv
  exact hcell r1 r2 i

private lemma gridBdryChain_cycle (p L Q : ℕ) (hQ : 1 ≤ Q) (hpos : 0 < Q - 1) :
    ordDiff p (GridBdryV L Q) (Q - 1 - 1)
      ((show Q - 1 - 1 + 1 = Q - 1 by omega) ▸ gridBdryChain p L Q hQ) = 0 := by
  rcases Q with _ | _ | n
  · omega
  · omega
  · exact ordDiff_eq_zero_of_push (Subtype.val : GridBdryV L (n + 2) → Fin (n + 2) → Fin (L + 1))
      Subtype.val_injective n (gridBdryChain p L (n + 2) hQ) (gridBdrySolid p L (n + 2) hQ)
      (gridBdryChain_push p L (n + 2) hQ)

private lemma gridBdryChain_eval {p L Q : ℕ} (hQ : 1 ≤ Q)
    (bCoord : Fin Q → Fin (L + 1) → ZMod p)
    (hbCoord : ∀ i : Fin Q, bCoord i (Fin.last L) - bCoord i 0 = 1) :
    Finsupp.linearCombination (ZMod p)
      (fun t : OrdTuple (GridBdryV L Q) (Q - 1) =>
        bCoord ⟨0, hQ⟩ ((t 0).val ⟨0, hQ⟩) *
          ∏ j : Fin (Q - 1),
            (bCoord ⟨j.val + 1, by omega⟩ ((t j.succ).val ⟨j.val + 1, by omega⟩) -
             bCoord ⟨j.val + 1, by omega⟩ ((t j.castSucc).val ⟨j.val + 1, by omega⟩)))
      (gridBdryChain p L Q hQ) =
    (-1 : ZMod p) ^ ((Q - 1 + 1) * (Q - 1) / 2) := by
  have hQeq : Q - 1 + 1 = Q := by omega
  have hmap_sum : ∀ (φ : OrdTuple (Fin Q → Fin (L + 1)) (Q - 1) → ZMod p)
      (c : OrdChain p (GridBdryV L Q) (Q - 1)),
      Finsupp.linearCombination (ZMod p) φ
        (ordChainMap p (Subtype.val : GridBdryV L Q → Fin Q → Fin (L + 1)) (Q - 1) c) =
        Finsupp.linearCombination (ZMod p) (fun t => φ (gridBdryLiftTuple t)) c := by
    intro φ c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single t a =>
      simp only [ordChainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        Finsupp.linearCombination_single, smul_eq_mul]
      rfl
  have h1 := (hmap_sum
    (fun t : OrdTuple (Fin Q → Fin (L + 1)) (Q - 1) =>
      bCoord ⟨0, hQ⟩ (t 0 ⟨0, hQ⟩) *
        ∏ j : Fin (Q - 1),
          (bCoord ⟨j.val + 1, by omega⟩ (t j.succ ⟨j.val + 1, by omega⟩) -
           bCoord ⟨j.val + 1, by omega⟩ (t j.castSucc ⟨j.val + 1, by omega⟩)))
    (gridBdryChain p L Q hQ)).symm
  rw [gridBdryChain_push p L Q hQ] at h1
  change Finsupp.linearCombination (ZMod p)
      (fun t : OrdTuple (GridBdryV L Q) (Q - 1) =>
        bCoord ⟨0, hQ⟩ (gridBdryLiftTuple t 0 ⟨0, hQ⟩) *
          ∏ j : Fin (Q - 1),
            (bCoord ⟨j.val + 1, by omega⟩ (gridBdryLiftTuple t j.succ ⟨j.val + 1, by omega⟩) -
             bCoord ⟨j.val + 1, by omega⟩ (gridBdryLiftTuple t j.castSucc ⟨j.val + 1, by omega⟩)))
      (gridBdryChain p L Q hQ) = _
  rw [h1]
  have hcomm := congrFun (congrArg DFunLike.coe
    (ordChainMap_diff p (fun v : Fin (Q - 1 + 1) → Fin (L + 1) => v ∘ finCongr hQeq.symm) (Q - 1)))
    (cubeChain p L (Q - 1 + 1))
  simp only [LinearMap.comp_apply] at hcomm
  have hraw_eq : gridBdryRaw p L Q hQ =
      ordChainMap p (fun v : Fin (Q - 1 + 1) → Fin (L + 1) => v ∘ finCongr hQeq.symm) (Q - 1)
        (ordDiff p (Fin (Q - 1 + 1) → Fin (L + 1)) (Q - 1) (cubeChain p L (Q - 1 + 1))) :=
    hcomm.symm
  rw [hraw_eq]
  have hpull : ∀ c : OrdChain p (Fin (Q - 1 + 1) → Fin (L + 1)) (Q - 1),
      Finsupp.linearCombination (ZMod p)
        (fun t : OrdTuple (Fin Q → Fin (L + 1)) (Q - 1) =>
          bCoord ⟨0, hQ⟩ (t 0 ⟨0, hQ⟩) *
            ∏ j : Fin (Q - 1),
              (bCoord ⟨j.val + 1, by omega⟩ (t j.succ ⟨j.val + 1, by omega⟩) -
               bCoord ⟨j.val + 1, by omega⟩ (t j.castSucc ⟨j.val + 1, by omega⟩)))
        (ordChainMap p (fun v => v ∘ finCongr hQeq.symm) (Q - 1) c) =
      Finsupp.linearCombination (ZMod p)
        (fun t : OrdTuple (Fin (Q - 1 + 1) → Fin (L + 1)) (Q - 1) =>
          bCoord (finCongr hQeq 0) (t 0 0) *
            ∏ j : Fin (Q - 1),
              (bCoord (finCongr hQeq j.succ) (t j.succ j.succ) -
               bCoord (finCongr hQeq j.succ) (t j.castSucc j.succ))) c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single t a =>
      simp only [ordChainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        Finsupp.linearCombination_single]
      congr 1
  rw [hpull]
  exact cubeChain_diff_eval_vfix (Q - 1) (fun i => bCoord (finCongr hQeq i))
    (fun i => hbCoord (finCongr hQeq i))

/-- Main Theorem 2 of `SphereCocycle`: fine grid boundary cycle `[Sigma_fix]` on `S(E^G)`
    pairing nontrivially with `fixedDCochain`. -/
theorem exists_fixed_sphere_cycle {p α k s d : ℕ} [Fact p.Prime]
    (hks : 2 ≤ k + s) (ε : ℝ) (hε : 0 < ε) :
    ∃ (V_fix : Type) (_ : Fintype V_fix) (_ : DecidableEq V_fix)
      (K_fix : SimpComplex V_fix)
      (emb : V_fix → TargetSphere p α k s d)
      (c_fix : OrdChain p V_fix (fixedDim k s d - 1)),
      (∀ v, (emb v).val ∈ FixedSubspace p α k s d) ∧
      (∀ F, K_fix.IsFace F → ∀ u ∈ F, ∀ v ∈ F, dist (emb u) (emb v) < min ε (1 / 4)) ∧
      OrdChainIn K_fix c_fix ∧
      (∀ hpos : 0 < fixedDim k s d - 1,
        ordDiff p V_fix (fixedDim k s d - 1 - 1)
          ((show fixedDim k s d - 1 - 1 + 1 = fixedDim k s d - 1 by omega) ▸ c_fix) = 0) ∧
      (Finsupp.linearCombination (ZMod p)
        (fun t : OrdTuple V_fix (fixedDim k s d - 1) =>
          fixedDCochain (p := p) (α := α) (k := k) (s := s) (d := d) hks
            (fun _ => 0, sphereAffRealize emb t)) c_fix ≠ 0) := by
  let Q := fixedDim k s d
  have hQ : 1 ≤ Q := fixedDim_pos hks
  have hε' : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  obtain ⟨δ, hδ, hδ_unif⟩ := fixedSphereEmbed_uniformContinuous (p := p) (α := α) (k := k) (s := s)
    (d := d) hks hε'
  obtain ⟨L0, hL0⟩ := exists_nat_gt (2 / δ)
  let L : ℕ := max L0 1
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have h2L_lt : 2 / (L : ℝ) < δ := by
    have hLgt : 2 / δ < L := lt_of_lt_of_le hL0 (by exact_mod_cast le_max_left L0 1)
    have hLposR : (0 : ℝ) < L := by exact_mod_cast hL_pos
    rw [div_lt_iff₀ hLposR]
    have h1 := (div_lt_iff₀ hδ).mp hLgt
    linarith
  let emb : GridBdryV L Q → TargetSphere p α k s d := fun v =>
    fixedSphereEmbed p α k s d hks (gridCoords L Q v.val) (by
      intro h0
      have hn := gridCoords_boundary_norm hL_pos v.val v.property
      rw [h0, norm_zero] at hn; norm_num at hn)
  have hface_dist : ∀ F, (gridBdryComplex L Q).IsFace F →
      ∀ u ∈ F, ∀ v ∈ F, dist (emb u) (emb v) < min ε (1 / 4) := by
    intro F hF u hu v hv
    have hdist_uv : dist (gridCoords L Q u.val) (gridCoords L Q v.val) < δ := by
      have hle : dist (gridCoords L Q u.val) (gridCoords L Q v.val) ≤ 2 / (L : ℝ) := by
        rw [dist_eq_norm, Pi.norm_def]
        have hcoord : ∀ i : Fin Q, ‖gridCoords L Q u.val i - gridCoords L Q v.val i‖ ≤ 2 / (L : ℝ) := by
          intro i
          rw [Real.norm_eq_abs]
          have h1 : ((u.val i).val : ℤ) - ((v.val i).val : ℤ) ≤ 1 := hF.2 u hu v hv i
          have h2 : -1 ≤ ((u.val i).val : ℤ) - ((v.val i).val : ℤ) := by linarith [hF.2 v hv u hu i]
          have hdiff : gridCoords L Q u.val i - gridCoords L Q v.val i =
              (((u.val i).val : ℤ) - ((v.val i).val : ℤ) : ℝ) * (2 / (L : ℝ)) := by
            unfold gridCoords; push_cast; ring
          rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (L : ℝ))]
          have habs : |(((u.val i).val : ℤ) - ((v.val i).val : ℤ) : ℝ)| ≤ 1 :=
            abs_le.mpr ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
          nlinarith [show (0 : ℝ) ≤ 2 / (L : ℝ) by positivity]
        have hsup : (Finset.univ.sup fun i => ‖gridCoords L Q u.val i - gridCoords L Q v.val i‖₊) ≤
            ⟨2 / (L : ℝ), by positivity⟩ :=
          Finset.sup_le fun i _ => by exact_mod_cast hcoord i
        exact_mod_cast hsup
      exact hle.trans_lt h2L_lt
    exact hδ_unif (gridCoords L Q u.val) (gridCoords L Q v.val) _ _
      (gridCoords_boundary_norm hL_pos u.val u.property)
      (gridCoords_boundary_norm hL_pos v.val v.property) hdist_uv
  let instF : Fintype (GridBdryV L Q) := @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  let instD : DecidableEq (GridBdryV L Q) := Classical.decEq (GridBdryV L Q)
  refine ⟨GridBdryV L Q, instF, instD, gridBdryComplex L Q, emb, gridBdryChain p L Q hQ,
    fun v => fixedSphereEmbed_mem_fixed hks _ _, hface_dist, gridBdryChain_in p L Q hQ,
    fun hpos => gridBdryChain_cycle p L Q hQ hpos, ?_⟩
  let bCoord : Fin Q → Fin (L + 1) → ZMod p :=
    fun _ x => if 0 < -1 + 2 * (x.val : ℝ) / (L : ℝ) then 1 else 0
  have hbCoord : ∀ i : Fin Q, bCoord i (Fin.last L) - bCoord i 0 = 1 := by
    intro i
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL_pos
    have h1 : 0 < -1 + 2 * ((Fin.last L).val : ℝ) / (L : ℝ) := by
      rw [Fin.val_last]; field_simp [hLpos.ne']; linarith
    have h0 : ¬ (0 < -1 + 2 * ((0 : Fin (L + 1)).val : ℝ) / (L : ℝ)) := by simp
    dsimp only [bCoord]
    rw [if_pos h1, if_neg h0, sub_zero]
  have hval_on_supp : ∀ t ∈ (gridBdryChain p L Q hQ).support,
      fixedDCochain (p := p) (α := α) (k := k) (s := s) (d := d) hks
        (fun _ => 0, sphereAffRealize emb t) =
      bCoord ⟨0, hQ⟩ ((t 0).val ⟨0, hQ⟩) *
        ∏ j : Fin (Q - 1),
          (bCoord ⟨j.val + 1, by omega⟩ ((t j.succ).val ⟨j.val + 1, by omega⟩) -
           bCoord ⟨j.val + 1, by omega⟩ ((t j.castSucc).val ⟨j.val + 1, by omega⟩)) := by
    intro t ht
    have hdist_t : ∀ r1 r2 : Fin (Q - 1 + 1), dist (emb (t r1)) (emb (t r2)) < 1 := fun r1 r2 =>
      (hface_dist _ (gridBdryChain_in p L Q hQ t ht) _
        ((@Finset.mem_image _ _ (Classical.decEq (GridBdryV L Q))).mpr ⟨r1, Finset.mem_univ r1, rfl⟩)
        _ ((@Finset.mem_image _ _ (Classical.decEq (GridBdryV L Q))).mpr ⟨r2, Finset.mem_univ r2, rfl⟩)).trans_le
        ((min_le_right _ _).trans (by norm_num))
    rw [fixedDCochain_eval_formula hks]
    have hsign : ∀ (r : Fin (Q - 1 + 1)) (i : Fin Q),
        (if 0 < fixedCoord p α k s d hks (sphereAffRealize emb t (stdVertex r)) i then (1 : ZMod p) else 0) =
          bCoord i ((t r).val i) := by
      intro r i
      rw [sphereAffRealize_vertex emb t hdist_t r]
      have hne_g : gridCoords L Q (t r).val ≠ 0 := by
        intro h0
        have hn := gridCoords_boundary_norm hL_pos (t r).val (t r).property
        rw [h0, norm_zero] at hn; norm_num at hn
      obtain ⟨sc, hsc_pos, hsc_eq⟩ :=
        fixedCoord_fixedSphereEmbed (p := p) (α := α) hks (gridCoords L Q (t r).val) hne_g
      change (if 0 < fixedCoord p α k s d hks (fixedSphereEmbed p α k s d hks (gridCoords L Q (t r).val) hne_g) i
          then (1 : ZMod p) else 0) = _
      simp only [hsc_eq, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hsc_pos]
      rfl
    rw [hsign 0 ⟨0, hQ⟩]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hsign j.succ ⟨j.val + 1, by omega⟩, hsign j.castSucc ⟨j.val + 1, by omega⟩]
  have hsum_eq :
      Finsupp.linearCombination (ZMod p)
        (fun t : OrdTuple (GridBdryV L Q) (Q - 1) =>
          fixedDCochain (p := p) (α := α) (k := k) (s := s) (d := d) hks
            (fun _ => 0, sphereAffRealize emb t)) (gridBdryChain p L Q hQ) =
      Finsupp.linearCombination (ZMod p)
        (fun t : OrdTuple (GridBdryV L Q) (Q - 1) =>
          bCoord ⟨0, hQ⟩ ((t 0).val ⟨0, hQ⟩) *
            ∏ j : Fin (Q - 1),
              (bCoord ⟨j.val + 1, by omega⟩ ((t j.succ).val ⟨j.val + 1, by omega⟩) -
               bCoord ⟨j.val + 1, by omega⟩ ((t j.castSucc).val ⟨j.val + 1, by omega⟩)))
        (gridBdryChain p L Q hQ) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hval_on_supp t ht]
  rw [hsum_eq, gridBdryChain_eval hQ bCoord hbCoord]
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).ne_one
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

end BlagojevicTverberg
end
