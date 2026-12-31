import Mathlib
import Conjectures.EdgePublic.TothAdditiveCorrelation.Pd1Bridge2
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P3dDensity
open MeasureTheory Set
open scoped BigOperators Classical ENNReal Topology
noncomputable section
namespace Spacing485
abbrev V (m : ℕ) := Fin m → ℝ
def cube (m : ℕ) := Set.Icc (0 : V m) (fun _ => 1)
def u {m : ℕ} (t : V m) (n : ℕ) :=
  ((0::(List.ofFn t).mergeSort (fun x y => decide (x ≤ y)))[n]?).getD 1
def q {m : ℕ} (t : V m) (i : Fin m) := u t (i.val+1)-u t i.val
def gap {m : ℕ} (t : V m) (i j : Fin m) := t j - t i + (if t i < t j then 0 else 1)
def follows {m : ℕ} (τ : Equiv.Perm (Fin m)) (a : Fin m → ℕ) (t : V m) :=
  ∀ i, a i = a (τ i) ∧ ∀ j, a i = a j → gap t i (τ i) ≤ gap t i j
def grouped {m r : ℕ} (c : Fin m → Fin r) (a : Fin m → ℕ) :=
  ∀ i j, a i = a j ↔ c i = c j
def weights {m r : ℕ} (c : Fin m → Fin r) (w : Fin m → ℕ) (j : Fin r) :=
  ∑ i : Fin m with c i = j, (w i + 1)
def numer {m : ℕ} (w : Fin m → ℕ) := ∏ i, ((w i).factorial : ℝ)
def denom {r : ℕ} (s : Fin r → ℕ) := ∏ j, ((s j - 1).factorial : ℝ)
def leftOver {r : ℕ} (g : Fin r → ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ∈ Set.range g then 0 else x n
def pw {l : ℕ} (b : Fin l → ℕ) (x : ℕ → ℝ) := ∏ j, ∑' n, x n ^ b j

open TothAddCorrProof RefreshPath TothP3

abbrev Z (m : ℕ) := ↥(cube m) × ↥simplex
abbrev Obs (m : ℕ) := C(Z m, ℝ)
def mon {m l : ℕ} (w : Fin m → ℕ) (b : Fin l → ℕ) (hb : ∀ i, 2 ≤ b i) : Obs m :=
  ⟨fun z => (∏ i, z.1.val i ^ w i) * pw b z.2.val, by
    exact (continuous_finsetProd Finset.univ (fun (i : Fin m) _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_fst : Continuous (Prod.fst : Z m → ↥(cube m))))).pow (w i))).mul
        (continuous_finsetProd Finset.univ (fun (i : Fin l) _ =>
          (powSumY_continuous_simplex (hb i)).comp (continuous_snd : Continuous
            (Prod.snd : Z m → ↥simplex))))⟩
def smallOp {m : ℕ} (L : Obs m →ₗ[ℝ] ℝ) :=
  ∀ (g : Obs m) (C : ℝ), 0 ≤ C → (∀ z, |g z| ≤ C) → |L g| ≤ C
def stoneOrtho {m : ℕ} (L R : Obs m →ₗ[ℝ] ℝ) (g : Obs m) : Prop :=
  ∀ {l : ℕ} (w : Fin m → ℕ) (b : Fin l → ℕ) (hb : ∀ i, 2 ≤ b i),
    L (g * mon w b hb) = R (g * mon w b hb)

def stoneAlg {m : ℕ} (L R : Obs m →ₗ[ℝ] ℝ) : Subalgebra ℝ (Obs m) :=
  Subalgebra.mk (Subsemiring.mk
    { carrier := {f | ∀ g, stoneOrtho L R g → stoneOrtho L R (f * g)}
      one_mem' := by
        intro g hg
        rwa [one_mul]
      mul_mem' := by
        intro f p hf hp g hg
        rw [mul_assoc]
        exact hf _ (hp _ hg) }
    (by
      intro f p hf hp g hg l w b hb
      rw [add_mul, add_mul, map_add, map_add, hf g hg w b hb, hp g hg w b hb])
    (by
      intro g hg l w b hb
      simp))
    (by
      intro r g hg l w b hb
      rw [mul_assoc, ← Algebra.smul_def, map_smul, map_smul, hg w b hb])

def stoneCoord {m : ℕ} (i : Fin m) : Obs m :=
  ⟨fun z => z.1.val i, (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)⟩

def stonePower (m : ℕ) (d : ℕ) (hd : 2 ≤ d) : Obs m :=
  ⟨fun z => powSumY d z.2.val, (powSumY_continuous_simplex hd).comp continuous_snd⟩

theorem stoneCoord_mem {m : ℕ} (L R : Obs m →ₗ[ℝ] ℝ) (i : Fin m) :
    stoneCoord i ∈ stoneAlg L R := by
  intro g hg l w b hb
  let v := fun j => w j + if i = j then 1 else 0
  have h : stoneCoord i * mon w b hb = mon v b hb := by
    ext z
    simp only [stoneCoord, mon, v, ContinuousMap.mul_apply, ContinuousMap.coe_mk, pow_add,
      Finset.prod_mul_distrib]
    have hh : (∏ j : Fin m, z.1.val j ^ (if i = j then 1 else 0 : ℕ)) = z.1.val i := by
      rw [Fintype.prod_eq_single i]
      · simp
      · intro j hji
        simp [Ne.symm hji]
    rw [hh]
    ring
  rw [mul_comm (stoneCoord i) g, mul_assoc, h]
  exact hg v b hb

theorem stonePower_mem {m : ℕ} (L R : Obs m →ₗ[ℝ] ℝ) (d : ℕ) (hd : 2 ≤ d) :
    stonePower m d hd ∈ stoneAlg L R := by
  intro g hg l w b hb
  let c : Fin (l+1) → ℕ := Fin.cons d b
  have hc : ∀ i, 2 ≤ c i := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [c] using hd
    | succ j => simpa [c] using hb j
  have h : stonePower m d hd * mon w b hb = mon w c hc := by
    ext z
    simp only [ContinuousMap.mul_apply, stonePower, mon, ContinuousMap.coe_mk, pw, powSumY]
    rw [Fin.prod_univ_succ]
    simp only [c, Fin.cons_zero, Fin.cons_succ]
    ring
  rw [mul_comm (stonePower m d hd) g, mul_assoc, h]
  exact hg w c hc

theorem stoneSep {m : ℕ} (L R : Obs m →ₗ[ℝ] ℝ) : (stoneAlg L R).SeparatesPoints := by
  intro x y hxy
  by_cases h : x.1 = y.1
  · have hex : ∃ d : ℕ, 2 ≤ d ∧ powSumY d x.2.val ≠ powSumY d y.2.val := by
      by_contra hh
      push Not at hh
      exact hxy (Prod.ext h (powSumY_separatesPoints _ _ hh))
    obtain ⟨d, hd, hne⟩ := hex
    exact ⟨stonePower m d hd, ⟨_, stonePower_mem L R d hd, rfl⟩, hne⟩
  · have hex : ∃ i, x.1.val i ≠ y.1.val i := by
      by_contra hh
      push Not at hh
      exact h (Subtype.ext (funext hh))
    obtain ⟨i, hi⟩ := hex
    exact ⟨stoneCoord i, ⟨_, stoneCoord_mem L R i, rfl⟩, hi⟩

theorem stoneExact {m : ℕ} (L R : Obs m →ₗ[ℝ] ℝ) (h : stoneOrtho L R 1)
    (f : Obs m) (hf : f ∈ stoneAlg L R) : L f = R f := by
  have ho : stoneOrtho L R (f * 1) := hf 1 h
  have hm : mon (m := m) (fun _ => 0) (l := 0) Fin.elim0 (fun i => Fin.elim0 i) = 1 := by
    ext z
    simp [mon, pw]
  simpa only [hm, mul_one] using
    ho (fun _ => 0) (l := 0) Fin.elim0 (fun i => Fin.elim0 i)

theorem stone485 {m : ℕ} (L R : Obs m →ₗ[ℝ] ℝ) (hL : smallOp L) (hR : smallOp R)
    (hm : ∀ {l : ℕ} (w : Fin m → ℕ) (b : Fin l → ℕ) (hb : ∀ i, 2 ≤ b i),
      L (mon w b hb) = R (mon w b hb)) (g : Obs m) : L g = R g := by
  let : CompactSpace ↥(cube m) := isCompact_iff_compactSpace.mp (show IsCompact (cube m) from isCompact_Icc)
  let : CompactSpace ↥simplex := compactSpace_simplex
  have h : stoneOrtho L R 1 := by
    intro l w b hb
    rw [one_mul, hm]
  by_contra hne
  let ε := |L g - R g| / 3
  have he : 0 < |L g - R g| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨f, hf⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (stoneAlg L R) (stoneSep L R) g g.continuous ε hε
  have hfr := stoneExact L R h f.val f.property
  have hfg : ∀ z, |(f.val - g) z| ≤ ε := by
    intro z
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using (hf z).le
  have h₁ := hL _ _ hε.le hfg
  have h₂ := hR _ _ hε.le hfg
  rw [map_sub, hfr] at h₁
  rw [map_sub] at h₂
  rw [abs_sub_comm] at h₁
  have hu := (abs_sub_le (L g) (R f.val) (R g)).trans
    (add_le_add h₁ h₂)
  unfold ε at hu
  linarith
def validMean {m : ℕ} {A : Type} [MeasurableSpace A] (H : Obs m →ₗ[ℝ] (A → ℝ)) :=
  (∀ g, Measurable (H g)) ∧
  ∀ (g : Obs m) (C : ℝ), 0 ≤ C → (∀ z, |g z| ≤ C) → ∀ a, |H g a| ≤ C

theorem meansBound {m : ℕ} (g : Obs m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |g z| ≤ C := by
  let _ : CompactSpace ↥(cube m) := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : CompactSpace ↥simplex := compactSpace_simplex
  exact ⟨‖g‖, norm_nonneg _, fun z => by
    rw [← Real.norm_eq_abs]
    exact g.norm_coe_le_norm z⟩

theorem meansAbsInt {A : Type} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {f : A → ℝ} {C : ℝ} (h : ∀ a, |f a| ≤ C) :
    |∫ a, f a ∂μ| ≤ C := by
  have hn (a : A) : ‖f a‖ ≤ C := by simpa only [Real.norm_eq_abs] using h a
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := f) (Filter.Eventually.of_forall hn))

theorem meanMask {m : ℕ} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure B) [IsProbabilityMeasure μ] (p : B → Prop)
    (hp : MeasurableSet {b | p b}) (f : A × B → Z m) (hf : Measurable f) :
    ∃ H : Obs m →ₗ[ℝ] (A → ℝ), validMean H ∧
      ∀ g a, H g a = ∫ b, if p b then g (f (a,b)) else 0 ∂μ := by
  let Y := fun (g : Obs m) (a : A) (b : B) => if p b then g (f (a,b)) else 0
  have hm (g : Obs m) : Measurable (Function.uncurry (Y g)) := by
    exact Measurable.ite (p := fun ab : A × B => p ab.2) (measurable_snd hp)
      (g.continuous.measurable.comp hf) measurable_const
  have hle (g : Obs m) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ z, |g z| ≤ C) (a : A) (b : B) :
      |Y g a b| ≤ C := by
    unfold Y
    split
    · exact hg _
    · rwa [abs_zero]
  have hi (g : Obs m) (a : A) : Integrable (Y g a) μ := by
    obtain ⟨C,hC,hg⟩ := meansBound g
    have hma : Measurable (Y g a) := (hm g).comp measurable_prodMk_left
    exact Integrable.of_bound hma.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs]
        exact hle g C hC hg a b)
  let H : Obs m →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun g a => ∫ b, Y g a b ∂μ
      map_add' := by
        intro g k
        funext a
        change (∫ b, Y (g+k) a b ∂μ) = (∫ b, Y g a b ∂μ) + ∫ b, Y k a b ∂μ
        rw [← integral_add (hi g a) (hi k a)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
        by_cases hb : p b <;> simp [Y, hb]
      map_smul' := by
        intro c g
        funext a
        change (∫ b, Y (c • g) a b ∂μ) = c * ∫ b, Y g a b ∂μ
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
        by_cases hb : p b <;> simp [Y, hb] }
  refine ⟨H, ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro g
    exact (StronglyMeasurable.integral_prod_right (ν := μ) (f := Y g)
      (hm g).stronglyMeasurable).measurable
  · intro g C hC hg a
    exact meansAbsInt μ (hle g C hC hg a)

theorem meanMix {m : ℕ} {A I : Type} [MeasurableSpace A] [Countable I]
    (W : A → I → ℝ) (hw : ∀ i, Measurable fun a => W a i) (hn : ∀ a i, 0 ≤ W a i)
    (hs : ∀ a, Summable (W a) ∧ ∑' i, W a i ≤ 1)
    (F : I → Obs m →ₗ[ℝ] (A → ℝ)) (hf : ∀ i, validMean (F i)) :
    ∃ H : Obs m →ₗ[ℝ] (A → ℝ), validMean H ∧
      ∀ g a, H g a = ∑' i, W a i * F i g a := by
  let Y := fun (g : Obs m) (a : A) (i : I) => W a i * F i g a
  have hle (g : Obs m) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ z, |g z| ≤ C) (a : A) (i : I) :
      ‖Y g a i‖ ≤ W a i * C := by
    rw [Real.norm_eq_abs, show Y g a i = W a i * F i g a from rfl, abs_mul,
      abs_of_nonneg (hn a i)]
    exact mul_le_mul_of_nonneg_left ((hf i).2 g C hC hg a) (hn a i)
  have hsum (g : Obs m) (a : A) : Summable (Y g a) := by
    obtain ⟨C,hC,hg⟩ := meansBound g
    exact Summable.of_norm_bounded ((hs a).1.mul_right C) (hle g C hC hg a)
  let H : Obs m →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun g a => ∑' i, Y g a i
      map_add' := by
        intro g k
        funext a
        change (∑' i, Y (g+k) a i) = (∑' i, Y g a i) + ∑' i, Y k a i
        rw [← (hsum g a).tsum_add (hsum k a)]
        refine tsum_congr fun i => ?_
        simp only [Y, map_add, Pi.add_apply, mul_add]
      map_smul' := by
        intro c g
        funext a
        change (∑' i, Y (c • g) a i) = c * ∑' i, Y g a i
        rw [← tsum_mul_left]
        refine tsum_congr fun i => ?_
        simp only [Y, map_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_left_comm _ _ _ }
  refine ⟨H, ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro g
    exact Measurable.tsum (f := fun i a => W a i * F i g a)
      (fun i => (hw i).mul ((hf i).1 g))
  · intro g C hC hg a
    change |∑' i, Y g a i| ≤ C
    rw [← Real.norm_eq_abs]
    have hnorm := (hsum g a).norm
    calc
      ‖∑' i, Y g a i‖ ≤ ∑' i, ‖Y g a i‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' i, W a i * C := hnorm.tsum_le_tsum (hle g C hC hg a) ((hs a).1.mul_right C)
      _ = (∑' i, W a i) * C := tsum_mul_right
      _ ≤ 1 * C := mul_le_mul_of_nonneg_right (hs a).2 hC
      _ = C := one_mul _

theorem meanOuter {m : ℕ} {A : Type} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (H : Obs m →ₗ[ℝ] (A → ℝ)) (hh : validMean H)
    (d : ℝ) (hd : 1 ≤ d) :
    ∃ L : Obs m →ₗ[ℝ] ℝ, smallOp L ∧ ∀ g, L g = (∫ a, H g a ∂μ) / d := by
  have hi (g : Obs m) : Integrable (H g) μ := by
    obtain ⟨C,hC,hg⟩ := meansBound g
    exact Integrable.of_bound (hh.1 g).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs]
        exact hh.2 g C hC hg a)
  let L : Obs m →ₗ[ℝ] ℝ :=
    { toFun := fun g => (∫ a, H g a ∂μ) / d
      map_add' := by
        intro g k
        simp only [map_add, Pi.add_apply]
        rw [integral_add (hi g) (hi k), add_div]
      map_smul' := by
        intro c g
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [integral_const_mul, mul_div_assoc] }
  refine ⟨L, ?_, fun _ => rfl⟩
  intro g C hC hg
  have hpos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  change |(∫ a, H g a ∂μ) / d| ≤ C
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact (meansAbsInt μ (hh.2 g C hC hg)).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd hC)
def idlAt {m : ℕ} (t : V m) (n : ℕ) := ((0 :: List.ofFn t)[n]?).getD 1

theorem idlAtZero {m : ℕ} (t : V m) : idlAt t 0 = 0 := by simp [idlAt]

theorem idlAtSucc {m n : ℕ} (t : V m) (hn : n < m) :
    idlAt t (n + 1) = t ⟨n, hn⟩ := by
  simp [idlAt, hn]

theorem idlAtCont (m n : ℕ) : Continuous (fun t : V m => idlAt t n) := by
  cases n with
  | zero => simp only [idlAtZero]; exact continuous_const
  | succ n =>
    by_cases h : n < m
    · simp only [idlAtSucc _ h]
      exact continuous_apply _
    · simp [idlAt, h, continuous_const]

theorem idlSort {m : ℕ} (t : V m) (σ : Equiv.Perm (Fin m)) (hs : Monotone (t ∘ σ)) (n : ℕ) :
    u t n = idlAt (t ∘ σ) n := by
  have hl : (List.ofFn t).mergeSort (fun x y => decide (x ≤ y)) = List.ofFn (t ∘ σ) :=
    ((List.mergeSort_perm _ _).trans (σ.ofFn_comp_perm t).symm).eq_of_pairwise'
      List.sortedLE_mergeSort.pairwise hs.sortedLE_ofFn.pairwise
  rw [u, hl, idlAt]

theorem quantMeas (m : ℕ) (n : ℕ) : Measurable (fun t : V m => u t n) := by
  intro s hs
  have h : (fun t : V m => u t n) ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin m), (fun t : V m => t ∘ σ) ⁻¹'
        ({t | Monotone t} ∩ (fun t : V m => idlAt t n) ⁻¹' s) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro ht
      exact ⟨Tuple.sort t, Tuple.monotone_sort t, by rwa [← idlSort _ _ (Tuple.monotone_sort t)]⟩
    · rintro ⟨σ, hσ, ht⟩
      rwa [idlSort t σ hσ]
  rw [h]
  refine MeasurableSet.iUnion (fun σ => ?_)
  exact (isClosed_monotone.measurableSet.inter ((idlAtCont m n).measurable hs)).preimage
    (Measurable.of_eval fun i => measurable_pi_apply (σ i))

theorem idlAt_mem {m : ℕ} {t : V m} (ht : t ∈ cube m) (n : ℕ) (hn : n ≤ m) :
    idlAt t n ∈ Icc (0 : ℝ) 1 := by
  cases n with
  | zero => simp [idlAtZero]
  | succ n =>
    rw [idlAtSucc t hn]
    exact ⟨ht.1 _, ht.2 _⟩

theorem quantRange {m : ℕ} {t : V m} (ht : t ∈ cube m) :
    q t ∈ cube m ∧ 1 - u t m ∈ Set.Icc (0 : ℝ) 1 := by
  let v : V m := t ∘ Tuple.sort t
  have hv : v ∈ cube m := ⟨fun i => ht.1 _, fun i => ht.2 _⟩
  have hs : Monotone v := Tuple.monotone_sort t
  have hu := idlSort t (Tuple.sort t) hs
  have hg (i : Fin m) : q t i = v i - idlAt v i.val := by
    rw [q, hu, hu, idlAtSucc _ i.isLt]
  have hl (i : Fin m) : idlAt v i.val ≤ v i := by
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => rw [Fin.val_mk, idlAtZero]; exact hv.1 _
    | succ i =>
      rw [Fin.val_mk, idlAtSucc _ (show i < m by omega)]
      exact hs (Fin.mk_le_mk.mpr (Nat.le_succ i))
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [hg]
    exact sub_nonneg.mpr (hl i)
  · rw [hg]
    exact (sub_le_self _ (idlAt_mem hv i.val i.isLt.le).1).trans (hv.2 _)
  · rw [hu]
    exact ⟨sub_nonneg.mpr (idlAt_mem hv m le_rfl).2, sub_le_self _ (idlAt_mem hv m le_rfl).1⟩

def idlCh (m : ℕ) (z : ℝ) := Set.Icc (0 : V m) (fun _ => z) ∩ {t | Monotone t}

def idlPoly {m : ℕ} (z : ℝ) (w : Fin m → ℕ) (l : ℕ) (t : V m) :=
  (∏ i, (t i - idlAt t i.val) ^ w i) * (z - idlAt t m) ^ l

def idlFn {m : ℕ} (z : ℝ) (w : Fin m → ℕ) (l : ℕ) := (idlCh m z).indicator (idlPoly z w l)

theorem idlInt {m : ℕ} (z : ℝ) (w : Fin m → ℕ) (l : ℕ) : Integrable (idlFn z w l) := by
  have h : Continuous (idlPoly z w l) := by
    unfold idlPoly
    exact (continuous_finsetProd _ (fun i _ =>
      ((continuous_apply i).sub (idlAtCont _ i.val)).pow _)).mul
        ((continuous_const.sub (idlAtCont _ m)).pow _)
  have hc : IsCompact (idlCh m z) := isCompact_Icc.inter_right isClosed_monotone
  exact (integrable_indicator_iff hc.measurableSet).mpr (h.continuousOn.integrableOn_compact hc)

abbrev idlSnoc {m : ℕ} (t : V m) (x : ℝ) : V (m + 1) := Fin.snoc (α := fun _ => ℝ) t x

theorem idlChSnoc {m : ℕ} (t : V m) (x z : ℝ) :
    idlSnoc t x ∈ idlCh (m+1) z ↔ x ∈ Set.Icc 0 z ∧ t ∈ idlCh m x := by
  constructor
  · rintro ⟨⟨h0, hz⟩, hs⟩
    change Monotone (idlSnoc t x) at hs
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simpa [idlSnoc] using h0 (Fin.last m)
    · simpa [idlSnoc] using hz (Fin.last m)
    · intro i
      simpa [idlSnoc] using h0 i.castSucc
    · intro i
      simpa [idlSnoc] using hs (Fin.le_last i.castSucc)
    · intro i j hij
      simpa [idlSnoc] using hs (Fin.castSucc_le_castSucc_iff.mpr hij)
  · rintro ⟨⟨hx, hxz⟩, ⟨h0, ht⟩, hs⟩
    change Monotone t at hs
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [idlSnoc] using hx
      | cast i => simpa [idlSnoc] using h0 i
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [idlSnoc] using hxz
      | cast i => simpa [idlSnoc] using (ht i).trans hxz
    · intro i j hij
      cases j using Fin.lastCases with
      | last =>
        cases i using Fin.lastCases with
        | last => exact le_rfl
        | cast i => simpa [idlSnoc] using ht i
      | cast j =>
        cases i using Fin.lastCases with
        | last => exact ((Fin.castSucc_lt_last j).not_ge hij).elim
        | cast i => simpa [idlSnoc] using hs (Fin.castSucc_le_castSucc_iff.mp hij)

theorem idlSnocAt {m n : ℕ} (t : V m) (x : ℝ) (h : n ≤ m) :
    idlAt (idlSnoc t x) n = idlAt t n := by
  cases n with
  | zero => rw [idlAtZero, idlAtZero]
  | succ n =>
    rw [idlAtSucc _ h, idlAtSucc _ (show n < m + 1 by omega)]
    exact Fin.snoc_castSucc (α := fun _ => ℝ) x t ⟨n,h⟩

theorem idlPolySnoc {m : ℕ} (t : V m) (x z : ℝ) (w : Fin (m+1) → ℕ) (l : ℕ) :
    idlPoly z w l (idlSnoc t x) =
      idlPoly x (fun i : Fin m => w i.castSucc) (w (Fin.last m)) t * (z - x)^l := by
  have h : idlAt (idlSnoc t x) (m+1) = x := by
    rw [idlAtSucc _ (Nat.lt_succ_self m)]
    exact Fin.snoc_last (α := fun _ => ℝ) x t
  unfold idlPoly
  rw [Fin.prod_univ_castSucc, h, Fin.val_last, idlSnocAt t x le_rfl]
  simp only [idlSnoc, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc]
  congr 2
  exact Finset.prod_congr rfl (fun i _ => by rw [idlSnocAt t x i.isLt.le])

theorem idlSlice {m : ℕ} (z : ℝ) (w : Fin (m+1) → ℕ) (l : ℕ) :
    (∫ t, idlFn z w l t) = ∫ x in Icc 0 z,
      (∫ t, idlFn x (fun i : Fin m => w i.castSucc) (w (Fin.last m)) t) * (z-x)^l := by
  let e : (ℝ × V m) ≃ᵐ V (m+1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)).symm
  have he : MeasurePreserving e ((volume : Measure ℝ).prod (volume : Measure (V m))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)).symm
  have heq (x : ℝ) (t : V m) : e (x,t) = idlSnoc t x := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_last,
      Fin.snocEquiv_apply, idlSnoc]
  have hint : Integrable (fun p : ℝ × V m => idlFn z w l (e p))
      ((volume : Measure ℝ).prod (volume : Measure (V m))) :=
    (he.integrable_comp (idlInt z w l).aestronglyMeasurable).mpr (idlInt z w l)
  rw [← he.integral_comp' (idlFn z w l), integral_prod _ hint, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun x => ?_)
  by_cases hx : x ∈ Icc 0 z
  · rw [Set.indicator_of_mem hx, ← integral_mul_const]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun t => ?_)
    simp only [heq, idlFn, Set.indicator, idlChSnoc, hx, true_and, idlPolySnoc]
    split <;> simp
  · rw [Set.indicator_of_notMem hx]
    simp [heq, idlFn, Set.indicator, idlChSnoc, hx]

theorem idlBeta (a b : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ x in Icc 0 z, x ^ a * (z-x)^b) =
      ((a.factorial : ℝ) * b.factorial / (a+b+1).factorial) * z^(a+b+1) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun x : ℝ => x^a * (z-x)^b) z
  rw [mul_zero, mul_one, smul_eq_mul] at h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hz, ← h]
  have hfun : (fun x : ℝ => (z*x)^a * (z-z*x)^b) =
      fun x => z^(a+b) * (x^a * (1-x)^b) := by
    ext x
    rw [show z - z*x = z*(1-x) by ring, mul_pow, mul_pow, pow_add]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, TothAddCorrProof.pb_beta_integral, pow_succ]
  ring

theorem idlSimplex {m : ℕ} (w : Fin m → ℕ) (l : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ t, idlFn z w l t) =
      (numer w * l.factorial / (m + (∑ i, w i) + l).factorial) * z^(m + (∑ i, w i) + l) := by
  induction m generalizing l z with
  | zero =>
    have hvol : (volume : Measure (V 0)) = Measure.dirac 0 :=
      Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)) 0
    have hc : (0 : V 0) ∈ idlCh 0 z :=
      ⟨⟨le_rfl, fun i => Fin.elim0 i⟩, fun {i} => Fin.elim0 i⟩
    rw [hvol, integral_dirac, idlFn, Set.indicator_of_mem hc]
    simp [idlPoly, idlAtZero, numer, Nat.factorial_ne_zero]
  | succ m ih =>
    let v : Fin m → ℕ := fun i => w i.castSucc
    let b := w (Fin.last m)
    let a := m + (∑ i, v i) + b
    have he : m + 1 + (∑ i, w i) + l = a + l + 1 := by
      rw [Fin.sum_univ_castSucc]
      dsimp [a, v, b]
      omega
    have hn : numer w = numer v * b.factorial := by
      unfold numer
      rw [Fin.prod_univ_castSucc]
    rw [idlSlice, hn, he]
    have hr : (∫ x in Icc 0 z, (∫ t, idlFn x v b t) * (z - x)^l) =
        (numer v * b.factorial / a.factorial) * ∫ x in Icc 0 z, x ^ a * (z-x)^l := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      dsimp only
      rw [ih v b hx.1, mul_assoc]
    rw [hr, idlBeta a l hz]
    have ha : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp

theorem idlAeInj (m : ℕ) : ∀ᵐ t : V m, Function.Injective t := by
  change ∀ᵐ t : V m, ∀ i j, t i = t j → i = j
  refine ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ?_))
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall (fun _ _ => hij)
  let f : V m →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j
  have hne : f.ker ≠ ⊤ := by
    intro he
    have h := LinearMap.congr_fun (LinearMap.ker_eq_top.mp he) (fun k => if k = i then 1 else 0)
    simp [f, Ne.symm hij] at h
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume f.ker hne)
  intro t ht
  change ¬(t i = t j → i = j) at ht
  have h : t i = t j := Classical.byContradiction (fun h => ht (fun h' => (h h').elim))
  change t ∈ f.ker
  rw [LinearMap.mem_ker]
  exact sub_eq_zero.mpr h

theorem idlPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) (g : V m → ℝ) (hg : Integrable g) :
    Integrable (fun t => g (t ∘ σ)) ∧ (∫ t, g (t ∘ σ)) = ∫ t, g t := by
  let e : V m ≃ᵐ V m := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  have hf : (fun t => g (t ∘ σ)) = g ∘ e := by
    funext t
    apply congrArg g
    ext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [hf]
  exact ⟨(he.integrable_comp hg.aestronglyMeasurable).mpr hg, he.integral_comp' g⟩

theorem idlPermCube {m : ℕ} (t : V m) (σ : Equiv.Perm (Fin m)) :
    (t ∘ σ) ∈ cube m ↔ t ∈ cube m := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i => by simpa using h₁ (σ.symm i), fun i => by simpa using h₂ (σ.symm i)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i => h₁ (σ i), fun i => h₂ (σ i)⟩

theorem idlSum {m : ℕ} (t : V m) (ht : Function.Injective t) (w : Fin m → ℕ) (l : ℕ) :
    (cube m).indicator (fun v => (∏ i, q v i ^ w i) * (1 - u v m)^l) t =
      ∑ σ : Equiv.Perm (Fin m), idlFn 1 w l (t ∘ σ) := by
  rw [Fintype.sum_eq_single (Tuple.sort t)]
  · by_cases hc : t ∈ cube m
    · have hs : t ∘ (Tuple.sort t) ∈ idlCh m 1 :=
        ⟨(idlPermCube t _).mpr hc, Tuple.monotone_sort t⟩
      rw [Set.indicator_of_mem hc, idlFn, Set.indicator_of_mem hs, idlPoly]
      have hu := idlSort t (Tuple.sort t) (Tuple.monotone_sort t)
      have hq (i : Fin m) :
          q t i = (t ∘ (Tuple.sort t)) i - idlAt (t ∘ (Tuple.sort t)) i.val := by
        rw [q, hu, hu, idlAtSucc _ i.isLt]
      simp only [hq, hu]
    · have hs : t ∘ (Tuple.sort t) ∉ idlCh m 1 :=
        fun h => hc ((idlPermCube _ _).mp h.1)
      rw [Set.indicator_of_notMem hc, idlFn, Set.indicator_of_notMem hs]
  · intro σ hσ
    apply Set.indicator_of_notMem
    intro h
    have he : t ∘ σ = t ∘ Tuple.sort t := Tuple.comp_sort_eq_comp_iff_monotone.mpr h.2
    exact hσ (Equiv.ext (fun i => ht (congrFun he i)))

theorem idealMoment {m : ℕ} (w : Fin m → ℕ) (l : ℕ) :
    (∫ t in cube m, (∏ i, q t i ^ w i) * (1 - u t m) ^ l) =
      ((m.factorial : ℝ) * numer w * l.factorial) / ((m + ∑ i, w i) + l).factorial := by
  have hm : MeasurableSet (cube m) := measurableSet_Icc
  rw [← integral_indicator hm]
  have hp := fun σ : Equiv.Perm (Fin m) => idlPerm σ _ (idlInt 1 w l)
  calc
    _ = ∫ t : V m, ∑ σ : Equiv.Perm (Fin m), idlFn 1 w l (t ∘ σ) := by
      apply integral_congr_ae
      filter_upwards [idlAeInj m] with t ht using idlSum t ht w l
    _ = ∑ _ : Equiv.Perm (Fin m), ∫ t, idlFn 1 w l t := by
      rw [integral_finsetSum _ (fun σ _ => (hp σ).1)]
      exact Finset.sum_congr rfl (fun σ _ => (hp σ).2)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        idlSimplex w l zero_le_one, one_pow]
      ring
abbrev gemInj (r : ℕ) := {f : Fin r → ℕ // Function.Injective f}
abbrev gemSurj (l j : ℕ) := {π : Fin l → Fin j // Function.Surjective π}

def gemGood (x : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ x n) ∧ (∀ n, x n ≤ 1) ∧ Summable x

def gemTerm {r : ℕ} (s : Fin r → ℕ) (x : ℕ → ℝ) (g : gemInj r) : ℝ :=
  ∏ i, x (g.val i) ^ s i

def gemMoment {r : ℕ} (s : Fin r → ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑' g, gemTerm s x g

def gemBlock {l j : ℕ} (b : Fin l → ℕ) (π : gemSurj l j) (u : Fin j) : ℕ :=
  ∑ i with π.val i = u, b i

theorem gemBlockPos {l j : ℕ} {b : Fin l → ℕ} (hb : ∀ i, 2 ≤ b i)
    (π : gemSurj l j) (u : Fin j) : 1 ≤ gemBlock b π u := by
  obtain ⟨i, h⟩ := π.property u
  exact le_trans (by have := hb i; omega : 1 ≤ b i)
    (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
      (show i ∈ Finset.univ.filter (fun i => π.val i = u) by simp [h]))

theorem gemAppendPos {r j : ℕ} {s : Fin r → ℕ} {d : Fin j → ℕ}
    (hs : ∀ i, 1 ≤ s i) (hd : ∀ i, 1 ≤ d i) :
    ∀ i, 1 ≤ Fin.append s d i := by
  intro i
  refine Fin.addCases (m := r) (n := j) ?_ ?_ i
  · intro i
    rw [Fin.append_left]
    exact hs i
  · intro i
    rw [Fin.append_right]
    exact hd i

theorem gemGoodLeft {r : ℕ} (g : Fin r → ℕ) {x : ℕ → ℝ} (hx : gemGood x) :
    gemGood (leftOver g x) := by
  have hn (n : ℕ) : 0 ≤ leftOver g x n := by
    unfold leftOver
    split
    · exact le_rfl
    · exact hx.1 n
  have hl (n : ℕ) : leftOver g x n ≤ x n := by
    unfold leftOver
    split
    · exact hx.1 n
    · exact le_rfl
  exact ⟨hn, fun n => (hl n).trans (hx.2.1 n), Summable.of_nonneg_of_le hn hl hx.2.2⟩

theorem gemGoodPow {x : ℕ → ℝ} (hx : gemGood x) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n => x n ^ k) :=
  Summable.of_nonneg_of_le (fun n => pow_nonneg (hx.1 n) _)
    (fun n => pow_le_of_le_one (hx.1 n) (hx.2.1 n) (by omega : k ≠ 0)) hx.2.2

theorem gemHasSum {r : ℕ} {x : ℕ → ℝ} (hx : gemGood x)
    {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i) :
    HasSum (gemTerm s x) (gemMoment s x) := by
  have h := pb_tsum_pi_prod_gen (fun i n => x n ^ s i)
    (fun i n => pow_nonneg (hx.1 n) _) (fun i => gemGoodPow hx (hs i))
  exact (h.1.comp_injective (i := fun g : gemInj r => g.val) Subtype.val_injective).hasSum

def gemSplit (r j : ℕ) (f : gemInj (r+j)) : gemInj r × gemInj j :=
  (⟨fun i => f.val (Fin.castAdd j i), f.property.comp (Fin.castAdd_injective r j)⟩,
   ⟨fun i => f.val (Fin.natAdd r i), f.property.comp (Fin.natAdd_injective j r)⟩)

theorem gemSplitJoin {r j : ℕ} (f : gemInj (r+j)) :
    Fin.append (gemSplit r j f).1.val (gemSplit r j f).2.val = f.val :=
  Fin.append_castAdd_natAdd

theorem gemSplitInj (r j : ℕ) : Function.Injective (gemSplit r j) := by
  intro f g h
  apply Subtype.ext
  rw [← gemSplitJoin f, ← gemSplitJoin g, h]

theorem gemSplitOut {r j : ℕ} (g : gemInj r) (h : gemInj j)
    (hn : (g, h) ∉ Set.range (gemSplit r j)) :
    ∃ i k, g.val i = h.val k := by
  by_contra! H
  apply hn
  refine ⟨⟨Fin.append g.val h.val, Fin.append_injective_iff.mpr
    ⟨g.property, h.property, H⟩⟩, ?_⟩
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · funext i
    exact Fin.append_left _ _ _
  · funext i
    exact Fin.append_right _ _ _

-- In a pair of injections the product vanishes at every collision.
-- Its support consists of pairs that come from splitting one injection.
theorem gemMerge {r j : ℕ} {x : ℕ → ℝ} (hx : gemGood x) {s : Fin r → ℕ}
    {d : Fin j → ℕ} (hs : ∀ i, 1 ≤ s i) (hd : ∀ i, 1 ≤ d i) :
    HasSum (fun g => gemTerm s x g * gemMoment d (leftOver g.val x))
      (gemMoment (Fin.append s d) x) := by
  let F : gemInj r × gemInj j → ℝ :=
    fun p => gemTerm s x p.1 * gemTerm d (leftOver p.1.val x) p.2
  have hoff (p) (hn : p ∉ Set.range (gemSplit r j)) : F p = 0 := by
    obtain ⟨g,h⟩ := p
    obtain ⟨i,k,he⟩ := gemSplitOut g h hn
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by
      change leftOver g.val x (h.val k) ^ d k = 0
      rw [leftOver, ite_eq_left (show h.val k ∈ Set.range g.val from ⟨i,he⟩),
        zero_pow (show d k ≠ 0 by have := hd k; omega)])
  have hpair : HasSum F (gemMoment (Fin.append s d) x) := by
    refine ((gemSplitInj r j).hasSum_iff hoff).mp ?_
    refine (gemHasSum hx (gemAppendPos hs hd)).congr_fun fun f => ?_
    have hdis := (Fin.append_injective_iff.mp
      (show Function.Injective (Fin.append (gemSplit r j f).1.val (gemSplit r j f).2.val)
        from (gemSplitJoin f).symm ▸ f.property)).2.2
    have hn (k : Fin j) :
        (gemSplit r j f).2.val k ∉ Set.range (gemSplit r j f).1.val := by
      rintro ⟨i,h⟩
      exact hdis i k h
    change gemTerm s x (gemSplit r j f).1 *
      gemTerm d (leftOver (gemSplit r j f).1.val x) (gemSplit r j f).2 =
      ∏ i, x (f.val i) ^ (Fin.append s d i)
    rw [Fin.prod_univ_add]
    simp only [gemTerm, leftOver, hn, ite_false, Fin.append_left, Fin.append_right]
    rfl
  refine hpair.prod_fiberwise (fun g => ?_)
  exact (gemHasSum (gemGoodLeft g.val hx) hd).mul_left _

theorem gemPw {l : ℕ} {b : Fin l → ℕ} (hb : ∀ i, 2 ≤ b i) {x : ℕ → ℝ}
    (hx : gemGood x) :
    pw b x = ∑ j ∈ Finset.range (l+1), (1 / (j.factorial : ℝ)) *
      ∑ π : gemSurj l j, gemMoment (gemBlock b π) x :=
  (pb_prod_tsum_surj b x hx.1 fun i => gemGoodPow hx
    (show 1 ≤ b i by have := hb i; omega)).2

-- Apply the finite surjection expansion with the marked coordinates set to zero.
theorem gemMarkedExpand {r l : ℕ} {s : Fin r → ℕ} {b : Fin l → ℕ}
    (hs : ∀ i, 1 ≤ s i) (hb : ∀ i, 2 ≤ b i) {x : ℕ → ℝ} (hx : gemGood x) :
    (∑' g, gemTerm s x g * pw b (leftOver g.val x)) =
      ∑ j ∈ Finset.range (l+1), (1 / (j.factorial : ℝ)) *
        ∑ π : gemSurj l j, gemMoment (Fin.append s (gemBlock b π)) x := by
  let f := fun j (π : gemSurj l j) (g : gemInj r) =>
    gemTerm s x g * gemMoment (gemBlock b π) (leftOver g.val x)
  let M := fun j (π : gemSurj l j) => gemMoment (Fin.append s (gemBlock b π)) x
  have hf (j : ℕ) (π : gemSurj l j) : HasSum (f j π) (M j π) :=
    gemMerge hx hs (gemBlockPos hb π)
  have htotal : HasSum
      (fun g => ∑ j ∈ Finset.range (l+1), (1 / (j.factorial : ℝ)) * ∑ π, f j π g)
      (∑ j ∈ Finset.range (l+1), (1 / (j.factorial : ℝ)) * ∑ π, M j π) :=
    hasSum_sum (s := Finset.range (l+1)) fun j _ =>
      (hasSum_sum (s := Finset.univ) (f := f j) (a := M j) fun π _ => hf j π).mul_left _
  refine (htotal.congr_fun ?_).tsum_eq
  intro g
  rw [gemPw hb (gemGoodLeft g.val hx), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, Finset.mul_sum]

def gemPerm (r : ℕ) (e : Equiv.Perm ℕ) : Equiv.Perm (gemInj r) where
  toFun g := ⟨e ∘ g.val, e.injective.comp g.property⟩
  invFun g := ⟨e.symm ∘ g.val, e.symm.injective.comp g.property⟩
  left_inv g := Subtype.ext (funext fun i => e.symm_apply_apply (g.val i))
  right_inv g := Subtype.ext (funext fun i => e.apply_symm_apply (g.val i))

theorem gemReindex {r : ℕ} (s : Fin r → ℕ) (x : ℕ → ℝ) (e : Equiv.Perm ℕ) :
    gemMoment s (x ∘ e) = gemMoment s x :=
  (gemPerm r e).tsum_eq (gemTerm s x)

theorem gemFromStick {Θ : Type} {U : Θ → ℕ → ℝ}
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1) (θ : Θ) (e : Equiv.Perm ℕ) :
    gemGood (pb_gemW U θ ∘ e) := by
  have hp (n : ℕ) := (pb_gemW_pos U hu θ n).le
  have hsum := pb_gemW_summable U hu θ
  refine ⟨fun n => hp _, fun n => ?_, e.summable_iff.mpr hsum⟩
  exact (hsum.le_tsum (e n) (fun i _ => hp i)).trans (pb_gemW_tsum_le_one U hu θ)

theorem gemLinear {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) {l : ℕ}
    (f : ∀ j, gemSurj l j → Θ → ℝ) (hf : ∀ j π, Integrable (f j π) ν) :
    (∫ θ, ∑ j ∈ Finset.range (l+1), (1 / (j.factorial : ℝ)) *
      ∑ π, f j π θ ∂ν) =
      ∑ j ∈ Finset.range (l+1), (1 / (j.factorial : ℝ)) *
        ∑ π, ∫ θ, f j π θ ∂ν := by
  rw [integral_finsetSum _ (f := fun j θ => (1 / (j.factorial : ℝ)) * ∑ π, f j π θ)
    (fun j _ => (integrable_finsetSum _ (f := f j) (fun π _ => hf j π)).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_finsetSum _ (f := f j) (fun π _ => hf j π)]

theorem gemFactor {r l j : ℕ} (s : Fin r → ℕ) (b : Fin l → ℕ) (π : gemSurj l j) :
    denom (Fin.append s (gemBlock b π)) /
        ((∑ i, Fin.append s (gemBlock b π) i).factorial : ℝ) =
      (denom s * ((∑ i, b i).factorial : ℝ) / (((∑ i, s i) + ∑ i, b i).factorial : ℝ)) *
        (denom (gemBlock b π) / ((∑ i, gemBlock b π i).factorial : ℝ)) := by
  have hsum : ∑ i, gemBlock b π i = ∑ i, b i :=
    Finset.sum_fiberwise Finset.univ π.val b
  have hprod : denom (Fin.append s (gemBlock b π)) = denom s * denom (gemBlock b π) := by
    unfold denom
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  rw [hprod, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hsum]
  have hne : ((∑ i, b i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
theorem markedMoment {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hGem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {r l : ℕ} (s : Fin r → ℕ) (hs : ∀ i, 1 ≤ s i)
    (b : Fin l → ℕ) (hb : ∀ i, 2 ≤ b i) :
    (∫ θ, (∑' g : {f : Fin r → ℕ // Function.Injective f},
      (∏ i, P θ (g.val i) ^ s i) * pw b (leftOver g.val (P θ))) ∂ν) =
      (denom s * ((∑ i, b i).factorial : ℝ) / (((∑ i, s i) + ∑ i, b i).factorial : ℝ)) *
        ∫ θ, pw b (P θ) ∂ν := by

  -- The value is invariant under each pointwise sorting permutation.
  have _ : Measurable P := hP
  have he (θ : Θ) : ∃ e : Equiv.Perm ℕ, P θ = pb_gemW U θ ∘ e := by
    obtain ⟨e,he⟩ := (hGem θ).2
    exact ⟨e,funext he⟩
  have hgood (θ : Θ) : gemGood (P θ) := by
    obtain ⟨e,h⟩ := he θ
    rw [h]
    exact gemFromStick hu θ e
  have hmoment {j : ℕ} (d : Fin j → ℕ) (hd : ∀ i, 1 ≤ d i) :
      (∫ θ, gemMoment d (P θ) ∂ν) = denom d / ((∑ i, d i).factorial : ℝ) := by
    have hperm (θ : Θ) : gemMoment d (P θ) = gemMoment d (pb_gemW U θ) := by
      obtain ⟨e,h⟩ := he θ
      rw [h, gemReindex]
    simp_rw [hperm]
    exact pb_integral_inj_gemW ν U hU hu hcdf d hd
  -- The explicit strictly positive integral also guarantees integrability.
  have hint {j : ℕ} (d : Fin j → ℕ) (hd : ∀ i, 1 ≤ d i) :
      Integrable (fun θ => gemMoment d (P θ)) ν := by
    apply Integrable.of_integral_ne_zero
    rw [hmoment d hd]
    apply div_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change (∫ θ, (∑' g, gemTerm s (P θ) g * pw b (leftOver g.val (P θ))) ∂ν) = _
  simp_rw [fun θ => gemMarkedExpand hs hb (hgood θ), fun θ => gemPw hb (hgood θ)]
  rw [gemLinear ν (l := l)
        (fun _ π θ => gemMoment (Fin.append s (gemBlock b π)) (P θ))
        (fun _ π => hint _ (gemAppendPos hs (gemBlockPos hb π))),
      gemLinear ν (l := l) (fun _ π θ => gemMoment (gemBlock b π) (P θ))
        (fun _ π => hint _ (gemBlockPos hb π)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [hmoment _ (gemAppendPos hs (gemBlockPos hb π)), hmoment _ (gemBlockPos hb π)]
  exact gemFactor s b π
def phaseμ : Measure ℝ := volume.restrict (Icc 0 1)

theorem phaseProb : IsProbabilityMeasure phaseμ := by
  constructor
  simp [phaseμ, Real.volume_Icc]

abbrev phaseCube (m : ℕ) : Measure (V m) := Measure.pi (fun _ => phaseμ)

lemma phaseCube_eq (m : ℕ) : (volume : Measure (V m)).restrict (cube m) = phaseCube m := by
  rw [volume_pi, cube, ← pi_univ_Icc, Measure.restrict_pi_pi]
  rfl

lemma phaseResample {m : ℕ} (i : Fin m) :
    MeasurePreserving (fun z : V m × ℝ => Function.update z.1 i z.2)
      ((phaseCube m).prod phaseμ) (phaseCube m) := by
  let _ := phaseProb
  let f : V m × ℝ → V m := fun z => Function.update z.1 i z.2
  have hf : Measurable f := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · subst j
      simpa only [f, Function.update_self] using
        (show Measurable (fun z : V m × ℝ => z.2) from measurable_snd)
    · simpa only [f, Function.update_of_ne h] using
        (show Measurable (fun z : V m × ℝ => z.1 j) from (measurable_pi_apply j).comp measurable_fst)
  refine ⟨hf, (Measure.pi_eq fun s hs => ?_).symm⟩
  have he : f ⁻¹' (univ.pi s) = (univ.pi (Function.update s i univ)) ×ˢ (s i) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod, f]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · simp [hj]
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h, hi⟩ j
      by_cases hj : j = i
      · simpa [hj] using hi
      · simpa [Function.update_of_ne hj] using h j
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), he, Measure.prod_prod, phaseCube,
    Measure.pi_pi]
  have hi : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  rw [← Finset.prod_erase_mul _ (fun j => phaseμ (Function.update s i univ j)) hi,
    Function.update_self, measure_univ, mul_one, ← Finset.prod_erase_mul _ (fun j => phaseμ (s j)) hi]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma phaseIntegralResample {m : ℕ} (i : Fin m) (F : V m → ℝ) (hF : Integrable F (phaseCube m)) :
    (∫ t, F t ∂phaseCube m) =
      ∫ t, ∫ y, F (Function.update t i y) ∂phaseμ ∂phaseCube m := by
  let _ := phaseProb
  have h := phaseResample i
  have h' := (h.integrable_comp hF.aestronglyMeasurable).mpr hF
  calc
    _ = ∫ z, F (Function.update z.1 i z.2) ∂(phaseCube m).prod phaseμ := by
      have hm := integral_map h.measurable.aemeasurable
        (f := F) (by rw [h.map_eq]; exact hF.aestronglyMeasurable)
      rw [h.map_eq] at hm
      exact hm
    _ = _ := integral_prod _ h'

def phaseGood {m : ℕ} (t : V m) : Prop :=
  (∀ i, t i ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective t

lemma phaseSingleAE : ∀ᵐ y ∂phaseμ, y ∈ Ioo (0 : ℝ) 1 := by
  unfold phaseμ
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

lemma phaseNe (x : ℝ) : ∀ᵐ y ∂phaseμ, y ≠ x := by
  apply ae_restrict_of_ae
  simp [ae_iff]

lemma phaseGoodAE (m : ℕ) : ∀ᵐ t ∂phaseCube m, phaseGood t := by
  let _ := phaseProb
  have ha : ∀ᵐ t ∂phaseCube m, ∀ i, t i ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin m => phaseμ) i).quasiMeasurePreserving.ae phaseSingleAE
  have hb : ∀ᵐ t ∂phaseCube m, ∀ i j, i ≠ j → t i ≠ t j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact Filter.Eventually.of_forall fun _ hn => (hn h).elim
    refine Filter.Eventually.mono (p := fun t : V m => t i ≠ t j) ?_ (fun _ hij _ => hij)
    have hmp := phaseResample i
    have hm : MeasurableSet {t : V m | t i ≠ t j} :=
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hm]
    apply (Measure.ae_prod_iff_ae_ae _).mpr
    swap
    · exact hmp.measurable hm
    exact Filter.Eventually.of_forall fun t => by
      simpa only [Function.update_self, Function.update_of_ne (Ne.symm h)] using phaseNe (t j)
  filter_upwards [ha, hb] with t h1 h2
  exact ⟨h1, fun {i j} hij => Classical.byContradiction fun h => h2 i j h hij⟩

def phaseD (x y : ℝ) : ℝ := y - x + if x < y then 0 else 1

def phaseBeta (a b : ℕ) : ℝ :=
  ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a+b+1).factorial : ℝ)

lemma phaseScaled {d : ℝ} (hd : 0 < d) (a b : ℕ) :
    (∫ x in (0 : ℝ)..d, x ^ a * (d-x) ^ b) = phaseBeta a b * d ^ (a+b+1) := by
  have h := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun x => x ^ a * (d-x) ^ b) hd.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at h
  have hfac : (fun x : ℝ => (d*x)^a * (d-d*x)^b) =
      (fun x : ℝ => d^(a+b) * (x^a * (1-x)^b)) := by
    ext x
    rw [show d-d*x = d*(1-x) by ring, mul_pow, mul_pow, pow_add]
    ring
  rw [hfac, intervalIntegral.integral_const_mul, TothAddCorrProof.pb_beta_integral] at h
  unfold phaseBeta
  have h' := congrArg (fun r : ℝ => d*r) h
  rw [← mul_assoc d d⁻¹, mul_inv_cancel₀ hd.ne', one_mul] at h'
  rw [← h', pow_succ]
  ring

lemma phaseRotate {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (F : ℝ → ℝ)
    (hF : ∀ c u v : ℝ, IntervalIntegrable (fun x => F (x+c)) volume u v) :
    (∫ x, F (phaseD z x) ∂phaseμ) = ∫ y in (0:ℝ)..1, F y := by
  have hl : EqOn (fun x => F (x+(1-z))) (fun x => F (phaseD z x)) (uIoc 0 z) := by
    rw [uIoc_of_le hz.1.le]
    intro x hx
    simp only [phaseD, ite_eq_right (not_lt.mpr hx.2)]
    congr 1
    ring
  have hr : EqOn (fun x => F (x + -z)) (fun x => F (phaseD z x)) (uIoc z 1) := by
    rw [uIoc_of_le hz.2.le]
    intro x hx
    simp only [phaseD, ite_eq_left hx.1, add_zero, sub_eq_add_neg]
  have hI (u v : ℝ) : IntervalIntegrable F volume u v := by simpa using hF 0 u v
  rw [phaseμ, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (IntervalIntegrable.congr hl (hF _ _ _)) (IntervalIntegrable.congr hr (hF _ _ _)),
    ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun x h => hl h)),
    ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun x h => hr h)),
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right,
    zero_add, add_neg_cancel, show z + (1-z) = 1 by ring, ← sub_eq_add_neg, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)

lemma phaseArc {z d : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioc (0 : ℝ) 1) (a b : ℕ) :
    (∫ y, if phaseD z y < d then (phaseD z y)^a * (d - phaseD z y)^b else 0 ∂phaseμ) =
      phaseBeta a b * d^(a+b+1) := by
  let F : ℝ → ℝ := (Iio d).indicator (fun x => x^a * (d-x)^b)
  have hF (c u v : ℝ) : IntervalIntegrable (fun x => F (x+c)) volume u v := by
    rw [intervalIntegrable_iff]
    have hcont : Continuous (fun x : ℝ => (x+c)^a * (d-(x+c))^b) := by fun_prop
    exact (intervalIntegrable_iff.mp (hcont.intervalIntegrable (μ := volume) u v)).indicator
      (t := {x | x+c < d}) (measurableSet_lt (by fun_prop) measurable_const)
  have hset : Ioc (0 : ℝ) 1 ∩ Iio d = Ioo 0 d := by
    ext x
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hd.2⟩, h.2⟩⟩
  change (∫ y, F (phaseD z y) ∂phaseμ) = _
  rw [phaseRotate hz F hF, intervalIntegral.integral_of_le zero_le_one]
  unfold F
  rw [setIntegral_indicator measurableSet_Iio, hset, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hd.1.le, phaseScaled hd.1]

lemma phaseD_bound {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    phaseD x y ∈ Ioc (0:ℝ) 1 := by
  rcases hx with ⟨hx, hx'⟩
  rcases hy with ⟨hy, hy'⟩
  unfold phaseD
  split_ifs <;> constructor <;> linarith

lemma phaseD_small {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (h : x ≠ y) : phaseD x y < 1 := by
  unfold phaseD
  split_ifs with hxy
  · linarith [hx.1, hy.2]
  · linarith [(not_lt.mp hxy).lt_of_ne (Ne.symm h)]

lemma phaseD_inj {x y z : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) 1)
    (h : phaseD x y = phaseD x z) : y = z := by
  rcases hy with ⟨hy, hy'⟩
  rcases hz with ⟨hz, hz'⟩
  unfold phaseD at h
  split_ifs at h <;> linarith

lemma phaseD_split {x y z : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) 1)
    (h : phaseD x y < phaseD x z) : phaseD x z = phaseD x y + phaseD y z := by
  rcases hy with ⟨hy, hy'⟩
  rcases hz with ⟨hz, hz'⟩
  unfold phaseD at *
  split_ifs at * <;> linarith

lemma phaseD_reverse {x y : ℝ} (h : x ≠ y) : phaseD x y + phaseD y x = 1 := by
  unfold phaseD
  rcases lt_or_gt_of_ne h with h|h
  · rw [ite_eq_left h, ite_eq_right h.not_gt]
    ring
  · rw [ite_eq_right h.not_gt, ite_eq_left h]
    ring

lemma phaseD_turn {x y z : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) 1) (hxz : x ≠ z)
    (h : phaseD x y < phaseD x z) : phaseD z x < phaseD z y := by
  have hyz : y ≠ z := by rintro rfl; exact lt_irrefl _ h
  linarith only [phaseD_split hy hz h, phaseD_reverse hxz, phaseD_reverse hyz,
    (phaseD_bound hx hy).1]

def phaseNext {m : ℕ} (s : Finset (Fin m)) (f : Fin m → Fin m) (a : Fin m → ℕ) (t : V m) :=
  ∀ i ∈ s, ∀ j ∈ s, a i = a j → phaseD (t i) (t (f i)) ≤ phaseD (t i) (t j)

def phaseTerm {m : ℕ} (s : Finset (Fin m)) (f : Fin m → Fin m) (a w : Fin m → ℕ)
    (t : V m) : ℝ :=
  if phaseNext s f a t then ∏ i ∈ s, phaseD (t i) (t (f i)) ^ w i else 0

lemma phaseMeas {m : ℕ} (s : Finset (Fin m)) (f : Fin m → Fin m) (a w : Fin m → ℕ) :
    Measurable (phaseTerm s f a w) := by
  have hD (i j : Fin m) : Measurable (fun t : V m => phaseD (t i) (t j)) := by
    exact ((measurable_pi_apply j).sub (measurable_pi_apply i)).add
      (Measurable.ite (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
        measurable_const measurable_const)
  have hs : MeasurableSet {t : V m | phaseNext s f a t} := by
    simp only [phaseNext, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_le (hD i (f i)) (hD i j)
  apply Measurable.ite hs _ measurable_const
  exact Finset.measurable_prod _ fun i _ => (hD i (f i)).pow_const (w i)

lemma phaseInt {m : ℕ} (s : Finset (Fin m)) (f : Fin m → Fin m) (a w : Fin m → ℕ) :
    Integrable (phaseTerm s f a w) (phaseCube m) := by
  let _ := phaseProb
  refine (integrable_const (μ := phaseCube m) (1:ℝ)).mono'
    (phaseMeas s f a w).aestronglyMeasurable ?_
  filter_upwards [phaseGoodAE m] with t ht
  unfold phaseTerm
  split_ifs
  · have h0 (i : Fin m) (_ : i ∈ s) := pow_nonneg
      (phaseD_bound (ht.1 i) (ht.1 (f i))).1.le (w i)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg h0)]
    exact Finset.prod_le_one₀ h0 fun i _ =>
      pow_le_one₀ (phaseD_bound (ht.1 i) (ht.1 (f i))).1.le
        (phaseD_bound (ht.1 i) (ht.1 (f i))).2
  · simp

lemma phaseInsertNext {m : ℕ} {s : Finset (Fin m)} {p x : Fin m} {f g : Fin m → Fin m}
    {a : Fin m → ℕ} {t : V m} (ht : phaseGood t)
    (hp : p ∈ s) (hx : x ∉ s) (hpx : f p = x) (hq : f x ∈ s)
    (hgp : g p = f x) (hrest : ∀ i ∈ s, i ≠ p → g i = f i)
    (hap : a p = a x) (haq : a x = a (f x)) :
    phaseNext (insert x s) f a t ↔
      phaseNext s g a t ∧ phaseD (t p) (t x) < phaseD (t p) (t (f x)) := by
  have h1 (i : Fin m) (hi : i ∈ s) : i ∈ insert x s := Finset.mem_insert_of_mem hi
  have h2 : x ∈ insert x s := Finset.mem_insert_self x s
  constructor
  · intro h
    have hlt (j) (hj : j ∈ s) (haj : a p = a j) :
        phaseD (t p) (t x) < phaseD (t p) (t j) := by
      have hle := h p (h1 p hp) j (h1 j hj) haj
      rw [hpx] at hle
      exact hle.lt_of_ne fun he => hx ((ht.2 (phaseD_inj (ht.1 x) (ht.1 j) he)).symm ▸ hj)
    have hq' := hlt (f x) hq (hap.trans haq)
    refine ⟨?_, hq'⟩
    intro i hi j hj hij
    by_cases hip : i = p
    · subst i
      rw [hgp, phaseD_split (ht.1 x) (ht.1 (f x)) hq',
        phaseD_split (ht.1 x) (ht.1 j) (hlt j hj hij)]
      exact add_le_add_right (h x h2 j (h1 j hj) (hap.symm.trans hij)) _
    · rw [hrest i hi hip]
      exact h i (h1 i hi) j (h1 j hj) hij
  · rintro ⟨h, hlt⟩
    have hmin (j) (hj : j ∈ s) (haj : a p = a j) :
        phaseD (t p) (t (f x)) ≤ phaseD (t p) (t j) := by
      rw [← hgp]
      exact h p hp j hj haj
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with hi'|hi'
    · subst i
      rcases Finset.mem_insert.mp hj with hj'|hj'
      · subst j
        exact (phaseD_bound (ht.1 x) (ht.1 (f x))).2.trans_eq (by simp [phaseD])
      · have hle := hmin j hj' (hap.trans hij)
        have hjlt := hlt.trans_le hle
        rw [phaseD_split (ht.1 x) (ht.1 (f x)) hlt,
          phaseD_split (ht.1 x) (ht.1 j) hjlt] at hle
        exact le_of_add_le_add_left hle
    by_cases hip : i = p
    · subst i
      rw [hpx]
      rcases Finset.mem_insert.mp hj with hj'|hj'
      · rw [hj']
      · exact hlt.le.trans (hmin j hj' hij)
    rw [← hrest i hi' hip]
    rcases Finset.mem_insert.mp hj with hj'|hj'
    · subst j
      by_contra! hb
      have hip' := h i hi' p hp (hij.trans hap.symm)
      have ht' := phaseD_turn (ht.1 i) (ht.1 x) (ht.1 p) (ht.2.ne hip) (hb.trans_le hip')
      exact (hlt.trans_le (hmin i hi' (hap.trans hij.symm))).not_ge ht'.le
    exact h i hi' j hj' hij

lemma phaseUpdateGood {m : ℕ} {t : V m} (ht : phaseGood t) (x : Fin m) :
    ∀ᵐ y ∂phaseμ, phaseGood (Function.update t x y) := by
  have h : ∀ᵐ y ∂phaseμ, ∀ i, y ≠ t i := ae_all_iff.mpr fun i => phaseNe (t i)
  filter_upwards [h, phaseSingleAE] with y hy hy'
  constructor
  · intro i
    by_cases hi : i = x
    · simpa [hi] using hy'
    · simpa [Function.update_of_ne hi] using ht.1 i
  · intro i j hij
    by_cases hi : i = x <;> by_cases hj : j = x
    · exact hi.trans hj.symm
    · rw [hi, Function.update_self, Function.update_of_ne hj] at hij
      exact (hy j hij).elim
    · rw [hj, Function.update_self, Function.update_of_ne hi] at hij
      exact (hy i hij.symm).elim
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
      exact ht.2 hij

lemma phaseStableNext {m : ℕ} {s : Finset (Fin m)} {g : Fin m → Fin m} {a : Fin m → ℕ}
    {t t' : V m} (hg : ∀ i ∈ s, g i ∈ s) (ht : ∀ i ∈ s, t' i = t i) :
    phaseNext s g a t' ↔ phaseNext s g a t := by
  unfold phaseNext
  constructor
  · intro h i hi j hj hij
    simpa only [ht i hi, ht j hj, ht _ (hg i hi)] using h i hi j hj hij
  · intro h i hi j hj hij
    rw [ht i hi, ht j hj, ht _ (hg i hi)]
    exact h i hi j hj hij

def phaseTail {m : ℕ} (s : Finset (Fin m)) (p : Fin m) (g : Fin m → Fin m)
    (a w : Fin m → ℕ) (t : V m) :=
  if phaseNext s g a t then ∏ i ∈ s.erase p, phaseD (t i) (t (g i)) ^ w i else 0

lemma phaseFactor {m : ℕ} {s : Finset (Fin m)} {p x : Fin m} {f g : Fin m → Fin m}
    {a w : Fin m → ℕ} {t : V m} {y : ℝ} (hu : phaseGood (Function.update t x y))
    (hp : p ∈ s) (hx : x ∉ s) (hpx : f p = x) (hq : f x ∈ s)
    (hgp : g p = f x) (hrest : ∀ i ∈ s, i ≠ p → g i = f i) (hg : ∀ i ∈ s, g i ∈ s)
    (hap : a p = a x) (haq : a x = a (f x)) :
    phaseTerm (insert x s) f a w (Function.update t x y) =
      (if phaseD (t p) y < phaseD (t p) (t (f x)) then
        phaseD (t p) y ^ w p * (phaseD (t p) (t (f x)) - phaseD (t p) y) ^ w x else 0) *
        phaseTail s p g a w t := by
  let u := Function.update t x y
  have he (i) (hi : i ∈ s) : u i = t i :=
    Function.update_of_ne (show i ≠ x from fun h => hx (h ▸ hi)) y t
  have hey : u x = y := Function.update_self _ _ _
  have hiff : phaseNext (insert x s) f a u ↔
      phaseNext s g a t ∧ phaseD (t p) y < phaseD (t p) (t (f x)) := by
    rw [phaseInsertNext (t := u) hu hp hx hpx hq hgp hrest hap haq, phaseStableNext hg he,
      he p hp, hey, he _ hq]
  have htail : (∏ i ∈ s.erase p, phaseD (u i) (u (f i)) ^ w i) =
      ∏ i ∈ s.erase p, phaseD (t i) (t (g i)) ^ w i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
    rw [← hrest i his hne, he i his, he _ (hg i his)]
  change (if phaseNext (insert x s) f a u then
    ∏ i ∈ insert x s, phaseD (u i) (u (f i)) ^ w i else 0) = _
  unfold phaseTail
  by_cases hn : phaseNext s g a t
  · by_cases hlt : phaseD (t p) y < phaseD (t p) (t (f x))
    · have hxy : y ∈ Ioo (0:ℝ) 1 := hey ▸ hu.1 x
      have hqy : t (f x) ∈ Ioo (0:ℝ) 1 := he _ hq ▸ hu.1 (f x)
      have heq : phaseD y (t (f x)) = phaseD (t p) (t (f x)) - phaseD (t p) y := by
        rw [phaseD_split hxy hqy hlt, add_sub_cancel_left]
      rw [ite_eq_left (hiff.mpr ⟨hn, hlt⟩), ite_eq_left hn, ite_eq_left hlt,
        Finset.prod_insert hx, ← Finset.mul_prod_erase s _ hp, htail, hpx, he p hp, hey, he _ hq, heq]
      ring
    · rw [ite_eq_right (fun h => hlt (hiff.mp h).2), ite_eq_right hlt, zero_mul]
  · rw [ite_eq_right (fun h => hn (hiff.mp h).1), ite_eq_right hn, mul_zero]

lemma phaseFactorReduced {m : ℕ} {s : Finset (Fin m)} {p x : Fin m} {g : Fin m → Fin m}
    {a w : Fin m → ℕ} {t : V m} (hp : p ∈ s) :
    phaseTerm s g a (Function.update w p (w p + w x + 1)) t =
      phaseD (t p) (t (g p)) ^ (w p + w x + 1) * phaseTail s p g a w t := by
  unfold phaseTerm phaseTail
  split_ifs
  · rw [← Finset.mul_prod_erase s _ hp, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  · rw [mul_zero]

lemma phaseIntegrate {m : ℕ} {s : Finset (Fin m)} {p x : Fin m} {f g : Fin m → Fin m}
    {a : Fin m → ℕ} (w : Fin m → ℕ)
    (hp : p ∈ s) (hx : x ∉ s) (hpx : f p = x) (hq : f x ∈ s)
    (hgp : g p = f x) (hrest : ∀ i ∈ s, i ≠ p → g i = f i) (hg : ∀ i ∈ s, g i ∈ s)
    (hap : a p = a x) (haq : a x = a (f x)) :
    (∫ t, phaseTerm (insert x s) f a w t ∂phaseCube m) = phaseBeta (w p) (w x) *
      ∫ t, phaseTerm s g a (Function.update w p (w p + w x + 1)) t ∂phaseCube m := by
  rw [phaseIntegralResample x _ (phaseInt _ _ _ _), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [phaseGoodAE m] with t ht
  have hz := phaseD_bound (ht.1 p) (ht.1 (f x))
  calc
    _ = ∫ y, (if phaseD (t p) y < phaseD (t p) (t (f x)) then
        phaseD (t p) y ^ w p * (phaseD (t p) (t (f x)) - phaseD (t p) y) ^ w x else 0) *
        phaseTail s p g a w t ∂phaseμ :=
      integral_congr_ae <| (phaseUpdateGood ht x).mono fun _ hy =>
        phaseFactor hy hp hx hpx hq hgp hrest hg hap haq
    _ = _ := by
      rw [integral_mul_const, phaseArc (ht.1 p) hz, phaseFactorReduced hp, hgp, mul_assoc]

def phaseW {m r : ℕ} (s : Finset (Fin m)) (c : Fin m → Fin r) (w : Fin m → ℕ) (j : Fin r) :=
  ∑ i ∈ s, if c i = j then w i + 1 else 0

lemma phaseWReduce {m r : ℕ} {s : Finset (Fin m)} {p x : Fin m} {c : Fin m → Fin r}
    (w : Fin m → ℕ) (hp : p ∈ s) (hx : x ∉ s) (hc : c p = c x) :
    phaseW (insert x s) c w = phaseW s c (Function.update w p (w p + w x + 1)) := by
  funext j
  unfold phaseW
  rw [Finset.sum_insert hx,
    ← Finset.add_sum_erase s (fun i => if c i = j then w i + 1 else 0) hp,
    ← Finset.add_sum_erase s
      (fun i => if c i = j then Function.update w p (w p + w x + 1) i + 1 else 0) hp,
    Function.update_self, hc, ← add_assoc]
  congr 1
  · split_ifs <;> omega
  · exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

lemma phaseNumReduce {m : ℕ} {s : Finset (Fin m)} {p x : Fin m}
    (w : Fin m → ℕ) (hp : p ∈ s) (hx : x ∉ s) :
    (∏ i ∈ insert x s, ((w i).factorial : ℝ)) =
      phaseBeta (w p) (w x) *
      ∏ i ∈ s, ((Function.update w p (w p + w x + 1) i).factorial : ℝ) := by
  let w' := Function.update w p (w p + w x + 1)
  have ht : (∏ i ∈ s.erase p, ((w' i).factorial : ℝ)) =
      ∏ i ∈ s.erase p, ((w i).factorial : ℝ) := by
    unfold w'
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [Finset.prod_insert hx, ← Finset.mul_prod_erase s (fun i => ((w i).factorial : ℝ)) hp,
    ← Finset.mul_prod_erase s (fun i => ((w' i).factorial : ℝ)) hp, ht]
  unfold w' phaseBeta
  rw [Function.update_self, ← mul_assoc (_ / _), div_mul_cancel₀ _ (by positivity)]
  ring

def phaseConn {m r : ℕ} (s : Finset (Fin m)) (f : Fin m → Fin m) (c : Fin m → Fin r) :=
  ∀ d : Fin m → ℕ, (∀ i ∈ s, d i = d (f i)) →
    ∀ i ∈ s, ∀ j ∈ s, c i = c j → d i = d j

lemma phaseConnStart {m r : ℕ} (τ : Equiv.Perm (Fin m)) (c : Fin m → Fin r)
    (he : ∀ i j, c i = c j ↔ τ.SameCycle i j) :
    phaseConn Finset.univ τ c := by
  intro d hd i _ j _ hij
  obtain ⟨k, hk⟩ := (TothAddCorrProof.pb_sameCycle_iff_exists_lt_minimalPeriod τ i j).mp
    ((he i j).mp hij)
  have hp (n : ℕ) : d i = d ((τ ^ n) i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hd _ (Finset.mem_univ _))
  exact hk ▸ hp k.val

lemma phaseConnReduce {m r : ℕ} {s : Finset (Fin m)} {p x : Fin m} {f g : Fin m → Fin m}
    {c : Fin m → Fin r} (h : phaseConn (insert x s) f c)
    (hp : p ∈ s) (hx : x ∉ s) (hpx : f p = x) (hq : f x ∈ s)
    (hgp : g p = f x) (hrest : ∀ i ∈ s, i ≠ p → g i = f i) (hg : ∀ i ∈ s, g i ∈ s) :
    phaseConn s g c := by
  intro d hd i hi j hj hij
  let e := Function.update d x (d p)
  have he (k) (hk : k ∈ s) : e k = d k :=
    Function.update_of_ne (show k ≠ x from fun h => hx (h ▸ hk)) _ _
  have hex : e x = d p := Function.update_self _ _ _
  have hf (k) (hk : k ∈ insert x s) : e k = e (f k) := by
    rcases Finset.mem_insert.mp hk with hk'|hk'
    · subst k
      rw [hex, he _ hq, ← hgp]
      exact hd p hp
    rw [he _ hk']
    by_cases hkp : k = p
    · subst k
      rw [hpx, hex]
    rw [← hrest k hk' hkp, he _ (hg k hk')]
    exact hd k hk'
  rw [← he i hi, ← he j hj]
  exact h e hf i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

lemma phaseFixed {m r : ℕ} {s : Finset (Fin m)} {f : Fin m → Fin m}
    {a : Fin m → ℕ} {c : Fin m → Fin r} (w : Fin m → ℕ)
    (hsurj : ∀ j, ∃ i ∈ s, c i = j)
    (hconn : phaseConn s f c) (hca : ∀ i j, c i = c j → a i = a j)
    (hfix : ∀ i ∈ s, f i = i) :
    (∫ t, phaseTerm s f a w t ∂phaseCube m) =
      if grouped c a then (∏ i ∈ s, ((w i).factorial : ℝ)) / denom (phaseW s c w) else 0 := by
  let _ := phaseProb
  have hinj (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hij : c i = c j) : i = j := by
    exact Fin.ext (hconn Fin.val (fun k hk => by rw [hfix k hk]) i hi j hj hij)
  have hprod : (∏ i ∈ s, ((w i).factorial : ℝ)) = denom (phaseW s c w) := by
    unfold denom
    refine Finset.prod_bij (fun i _ => c i) (fun _ _ => Finset.mem_univ _) hinj
      (fun j _ => by obtain ⟨i, hi, h⟩ := hsurj j; exact ⟨i, hi, h⟩) ?_
    intro i hi
    have hs : phaseW s c w (c i) = w i + 1 := by
      unfold phaseW
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp
      · exact fun j hj hne => ite_eq_right (fun h => hne (hinj j hj i hi h))
    rw [hs, Nat.add_sub_cancel]
  have hnz : denom (phaseW s c w) ≠ 0 := by
    unfold denom
    positivity
  rw [hprod, div_self hnz]
  have heq : ∀ᵐ t ∂phaseCube m, phaseTerm s f a w t = if grouped c a then 1 else 0 := by
    filter_upwards [phaseGoodAE m] with t ht
    have hf : phaseNext s f a t ↔ grouped c a := by
      constructor
      · intro h i j
        refine ⟨?_, hca i j⟩
        intro hij
        obtain ⟨k, hk, hki⟩ := hsurj (c i)
        obtain ⟨l, hl, hlj⟩ := hsurj (c j)
        have ha := (hca k i hki).trans (hij.trans (hca l j hlj).symm)
        have hsame : k = l := by
          by_contra hn
          have hlt := phaseD_small (ht.1 k) (ht.1 l) (ht.2.ne hn)
          have hle := h k hk l hl ha
          rw [hfix k hk, show phaseD (t k) (t k) = 1 by simp [phaseD]] at hle
          exact hlt.not_ge hle
        exact hki.symm.trans ((congrArg c hsame).trans hlj)
      · intro h i hi j hj hij
        rw [hfix i hi, hinj i hi j hj ((h i j).mp hij)]
    unfold phaseTerm
    rw [show (∏ i ∈ s, phaseD (t i) (t (f i)) ^ w i) = 1 from
      Finset.prod_eq_one (fun i hi => by simp [hfix i hi, phaseD])]
    simp only [hf]
  rw [integral_congr_ae heq, integral_const]
  simp [measureReal_def]

lemma phaseInduction {m r : ℕ} (s : Finset (Fin m)) (f : Fin m → Fin m)
    (c : Fin m → Fin r) (a w : Fin m → ℕ)
    (hsurj : ∀ j, ∃ i ∈ s, c i = j)
    (hconn : phaseConn s f c) (hca : ∀ i j, c i = c j → a i = a j)
    (hmap : ∀ i ∈ s, f i ∈ s) (hcell : ∀ i ∈ s, c i = c (f i))
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) :
    (∫ t, phaseTerm s f a w t ∂phaseCube m) =
      if grouped c a then (∏ i ∈ s, ((w i).factorial : ℝ)) / denom (phaseW s c w) else 0 := by
  induction s using Finset.strongInductionOn generalizing f w with
  | _ s ih =>
    by_cases hfix : ∀ i ∈ s, f i = i
    · exact phaseFixed w hsurj hconn hca hfix
    push Not at hfix
    obtain ⟨p, hp, hne⟩ := hfix
    let x := f p
    let b := s.erase x
    have hpx : f p = x := rfl
    have hxs : x ∈ s := hmap p hp
    have hbs : b ⊂ s := Finset.erase_ssubset hxs
    have hpb : p ∈ b := Finset.mem_erase.mpr ⟨Ne.symm hne, hp⟩
    have hxb : x ∉ b := Finset.notMem_erase _ _
    have heq : insert x b = s := Finset.insert_erase hxs
    have hcpx : c p = c x := hcell p hp
    have hcq : c x = c (f x) := hcell x hxs
    have hfx (i) (his : i ∈ s) (hip : i ≠ p) : f i ∈ b :=
      Finset.mem_erase.mpr ⟨fun h => hip (hinj i his p hp h), hmap i his⟩
    have hq : f x ∈ b := hfx x hxs hne
    let g := Function.update f p (f x)
    have hgp : g p = f x := Function.update_self _ _ _
    have hrest (i) (_ : i ∈ b) (hip : i ≠ p) : g i = f i := Function.update_of_ne hip _ _
    have hg (i) (hi : i ∈ b) : g i ∈ b := by
      by_cases hip : i = p
      · rw [hip, hgp]
        exact hq
      rw [hrest i hi hip]
      exact hfx i (hbs.1 hi) hip
    have hgc (i) (hi : i ∈ b) : c i = c (g i) := by
      by_cases hip : i = p
      · rw [hip, hgp]
        exact hcpx.trans hcq
      rw [hrest i hi hip]
      exact hcell i (hbs.1 hi)
    have hgi (i) (hi : i ∈ b) (j) (hj : j ∈ b) (hij : g i = g j) : i = j := by
      by_cases hip : i = p <;> by_cases hjp : j = p
      · exact hip.trans hjp.symm
      · rw [hip, hgp, hrest j hj hjp] at hij
        have h := hinj x hxs j (hbs.1 hj) hij
        exact ((Finset.mem_erase.mp hj).1 h.symm).elim
      · rw [hjp, hgp, hrest i hi hip] at hij
        exact ((Finset.mem_erase.mp hi).1 (hinj i (hbs.1 hi) x hxs hij)).elim
      · rw [hrest i hi hip, hrest j hj hjp] at hij
        exact hinj i (hbs.1 hi) j (hbs.1 hj) hij
    have hsurj' (j) : ∃ i ∈ b, c i = j := by
      obtain ⟨i, hi, hc⟩ := hsurj j
      by_cases hix : i = x
      · exact ⟨p, hpb, hcpx.trans ((congrArg c hix).symm.trans hc)⟩
      exact ⟨i, Finset.mem_erase.mpr ⟨hix, hi⟩, hc⟩
    have hconn' := phaseConnReduce (c := c) (by rw [heq]; exact hconn)
      hpb hxb hpx hq hgp hrest hg
    have hr := ih b hbs g (Function.update w p (w p + w x + 1)) hsurj' hconn' hg hgc hgi
    rw [← heq, phaseIntegrate w hpb hxb hpx hq hgp hrest hg
      (hca _ _ hcpx) (hca _ _ hcq), hr, phaseWReduce w hpb hxb hcpx,
      phaseNumReduce w hpb hxb]
    split_ifs <;> ring


theorem phaseMoment {m r : ℕ} (τ : Equiv.Perm (Fin m)) (c : Fin m → Fin r)
    (hc : Function.Surjective c) (he : ∀ i j, c i = c j ↔ τ.SameCycle i j)
    (a : Fin m → ℕ) (w : Fin m → ℕ) :
    (∫ t in cube m, if follows τ a t then ∏ i, gap t i (τ i) ^ w i else (0 : ℝ)) =
      if grouped c a then numer w / denom (weights c w) else 0 := by

  have hcell (i) : c i = c (τ i) :=
    (he i (τ i)).mpr (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl τ i))
  by_cases ha : ∀ i, a i = a (τ i)
  · have hconn := phaseConnStart τ c he
    have hca (i j) : c i = c j → a i = a j :=
      hconn a (fun k _ => ha k) i (Finset.mem_univ _) j (Finset.mem_univ _)
    have hsurj (j) : ∃ i ∈ (Finset.univ : Finset (Fin m)), c i = j := by
      obtain ⟨i, hi⟩ := hc j
      exact ⟨i, Finset.mem_univ _, hi⟩
    have hw : weights c w = phaseW Finset.univ c w := by
      funext j
      exact Finset.sum_filter _ _
    have hnext (t) : follows τ a t ↔ phaseNext Finset.univ τ a t := by
      exact ⟨fun h i _ j _ hj => (h i).2 j hj,
        fun h i => ⟨ha i, fun j => h i (Finset.mem_univ _) j (Finset.mem_univ _)⟩⟩
    rw [hw, phaseCube_eq]
    simp_rw [hnext]
    exact phaseInduction Finset.univ τ c a w hsurj hconn hca
      (fun _ _ => Finset.mem_univ _) (fun i _ => hcell i)
      (fun _ _ _ _ h => τ.injective h)
  · have hgr : ¬ grouped c a := fun h => ha fun i => (h i _).mpr (hcell i)
    have hn (t) : ¬ follows τ a t := fun h => ha fun i => (h i).1
    simp [hn, hgr]

variable {m l r : ℕ}

theorem cubeVol (m : ℕ) : volume (cube m) = 1 := by
  have eq : cube m = Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
    ext t
    rw [cube, Set.mem_Icc, Set.mem_univ_pi]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [eq, volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

theorem cubeProb (m : ℕ) : IsProbabilityMeasure (volume.restrict (cube m)) :=
  ⟨by rw [Measure.restrict_apply_univ, cubeVol]⟩

theorem pGood {Θ : Type} (U P : Θ → Y) (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hGem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) (θ : Θ) :
    P θ ∈ simplex := by
  obtain ⟨h,e,he⟩ := hGem θ
  have H : P θ = pb_gemW U θ ∘ e := funext he
  refine ⟨h, fun i => ?_, fun s => ?_⟩
  · rw [H]
    exact (pb_gemW_pos U hu θ _).le
  · rw [H]
    exact ((pb_gemW_summable U hu θ).comp_injective e.injective |>.sum_le_tsum s
      (fun i _ => (pb_gemW_pos U hu θ _).le)).trans
        ((e.tsum_eq (pb_gemW U θ)).le.trans (pb_gemW_tsum_le_one U hu θ))

theorem scaledGood {x : Y} (hx : x ∈ simplex) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (fun j => s * x j) ∈ simplex := by
  refine ⟨fun _ _ h => mul_le_mul_of_nonneg_left (hx.1 h) hs.1,
    fun i => mul_nonneg hs.1 (hx.2.1 i), fun t => ?_⟩
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hx.2.2 t) hs.1).trans (by simpa using hs.2)

theorem leftBounds {x : Y} (hx : x ∈ simplex) (a : Fin m → ℕ) (i : ℕ) :
    leftOver a x i ∈ Set.Icc (0 : ℝ) (x i) := by
  unfold leftOver
  split <;> simp [hx.2.1 i]

theorem leftSum {x : Y} (hx : x ∈ simplex) (a : Fin m → ℕ) :
    Summable (leftOver a x) :=
  Summable.of_nonneg_of_le (fun i => (leftBounds hx a i).1)
    (fun i => (leftBounds hx a i).2) (simplex_summable hx)

theorem leftGood {x : Y} (hx : x ∈ simplex) (a : Fin m → ℕ) :
    rank (leftOver a x) ∈ simplex := by
  have hnn := fun i => (leftBounds hx a i).1
  have hs := leftSum hx a
  have hm := (pb_sortSeq_tsum_eq hnn hs).2 id rfl (fun _ h => h) hs
  refine ⟨rank_anti (fun i => (leftBounds hx a i).2.trans (unit hx i)), rank_nonneg _, fun t => ?_⟩
  exact (hm.1.sum_le_tsum t (fun i _ => rank_nonneg _ _)).trans <|
    hm.2.le.trans <| (hs.tsum_le_tsum (fun i => (leftBounds hx a i).2)
      (simplex_summable hx)).trans (simplex_tsum_le_one hx)

theorem powerLeft {x : Y} (hx : x ∈ simplex) (a : Fin m → ℕ) (b : Fin l → ℕ)
    (hb : ∀ i, 2 ≤ b i) : pw b (rank (leftOver a x)) = pw b (leftOver a x) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  have hnn := fun i => (leftBounds hx a i).1
  have hs := leftSum hx a
  refine ((pb_sortSeq_tsum_eq hnn hs).2 (fun v => v ^ b j)
    (zero_pow (by have := hb j; omega)) (fun _ h => pow_nonneg h _) ?_).2
  exact Summable.of_nonneg_of_le (fun i => pow_nonneg (hnn i) _)
    (fun i => pow_le_of_le_one (hnn i) ((leftBounds hx a i).2.trans (unit hx i))
      (by have := hb j; omega)) hs

theorem powerRange {x : Y} (hx : x ∈ simplex) {b : Fin l → ℕ}
    (hb : ∀ i, 2 ≤ b i) : pw b x ∈ Set.Icc (0 : ℝ) 1 := by
  have hn (j : Fin l) (i : ℕ) := pow_nonneg (hx.2.1 i) (b j)
  refine ⟨Finset.prod_nonneg (fun j _ => tsum_nonneg (hn j)), ?_⟩
  unfold pw
  refine (Finset.prod_le_prod₀ (g := fun _ => (1 : ℝ)) (fun j _ => tsum_nonneg (hn j)) ?_).trans (by simp)
  intro j _
  have hle (i : ℕ) : x i ^ b j ≤ x i :=
    pow_le_of_le_one (hx.2.1 i) (unit hx i) (by have := hb j; omega)
  exact ((Summable.of_nonneg_of_le (hn j) hle (simplex_summable hx)).tsum_le_tsum hle
    (simplex_summable hx)).trans (simplex_tsum_le_one hx)

theorem restCont (a : Fin m → ℕ) : Continuous (fun x : simplex => rank (leftOver a x.val)) := by
  apply rank_continuous (fun x : simplex => leftOver a x.val)
  · apply continuous_pi
    intro n
    by_cases hn : n ∈ Set.range a
    · simp [leftOver, hn, continuous_const]
    · simp only [leftOver, ite_eq_right hn]
      exact (continuous_apply n).comp continuous_subtype_val
  · exact fun x i => (leftBounds x.property a i).2.trans (unit x.property i)
  · intro ε he
    obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
    refine ⟨N, fun x n h => ⟨(leftBounds x.property a n).1,
      (leftBounds x.property a n).2.trans ((simplex_coord_le_inv x.property N n h).trans ?_)⟩⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ he] at hN
    linarith only [hN,he]

theorem restMeasured {Θ : Type} [MeasurableSpace Θ] {P : Θ → Y} (hm : Measurable P)
    (hx : ∀ θ, P θ ∈ simplex) (a : Fin m → ℕ) :
    Measurable (fun θ => rank (leftOver a (P θ))) := by
  have hv : Measurable (fun θ => (⟨P θ,hx θ⟩ : simplex)) := hm.subtype_mk
  have hr := (restCont a).measurable.comp hv
  simp only [Function.comp_def] at hr
  exact hr

def arcs (τ : Equiv.Perm (Fin m)) (x : Y) (a : Fin m → ℕ) (t : V m) (i : Fin m) :=
  x (a i) * gap t i (τ i)

theorem arcsRange {x : Y} (hx : x ∈ simplex) (τ : Equiv.Perm (Fin m))
    (a : Fin m → ℕ) {t : V m} (ht : t ∈ cube m) : arcs τ x a t ∈ cube m := by
  have hg (i j : Fin m) : gap t i j ∈ Set.Icc (0:ℝ) 1 := by
    have hi : t i ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1 i, ht.2 i⟩
    have hj : t j ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1 j, ht.2 j⟩
    simp only [gap, Set.mem_Icc] at *
    split <;> constructor <;> linarith
  exact ⟨fun i => mul_nonneg (hx.2.1 _) (hg i (τ i)).1, fun i =>
    (mul_le_of_le_one_left (hg i (τ i)).1 (unit hx (a i))).trans (hg i (τ i)).2⟩

theorem gapMeasured (i j : Fin m) : Measurable (fun t : V m => gap t i j) :=
  ((measurable_pi_apply j).sub (measurable_pi_apply i)).add
    (Measurable.ite (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
      measurable_const measurable_const)

theorem followsMeas (τ : Equiv.Perm (Fin m)) (a : Fin m → ℕ) :
    MeasurableSet {t | follows τ a t} := by
  simp only [follows, Set.ofPred_forall, Set.ofPred_and]
  refine MeasurableSet.iInter fun i => (MeasurableSet.const _).inter
    (MeasurableSet.iInter fun j => ?_)
  exact MeasurableSet.iInter fun _ => measurableSet_le (gapMeasured i (τ i)) (gapMeasured i j)

def toCube (x : V m) : ↥(cube m) :=
  if h : x ∈ cube m then ⟨x,h⟩ else ⟨0,le_rfl,fun _ => zero_le_one⟩

theorem measuredCube (m : ℕ) : Measurable (toCube (m := m)) := by
  have he : (fun x : V m => (toCube x).val) = fun x => if x ∈ cube m then x else 0 := by
    ext x; unfold toCube; split <;> simp_all
  have h : Measurable fun x : V m => (toCube x).val := by
    rw [he]
    exact Measurable.ite measurableSet_Icc measurable_id measurable_const
  exact h.subtype_mk

def liftZ (x : V m) (y : Y) : Z m := (toCube x, toSimplex y)

theorem onZ {x : V m} {y : Y} (hx : x ∈ cube m) (hy : y ∈ simplex) :
    (liftZ x y).1.val = x ∧ (liftZ x y).2.val = y :=
  ⟨by simp [liftZ,toCube,hx], toSimplex_val_of_mem hy⟩

def leftObs (τ : Equiv.Perm (Fin m)) (x : Y) (a : Fin m → ℕ) (t : V m) :=
  liftZ (arcs τ x a t) (rank (leftOver a x))

def rightObs (t : V m) (x : Y) :=
  liftZ (q t) (fun j => (1-u t m)*x j)

variable {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
  (P : Θ → Y)

def Lval (τ : Equiv.Perm (Fin m)) (G : Obs m) : ℝ :=
  ∫ θ, (∑' a : Fin m → ℕ, (∏ i, P θ (a i)) *
    ∫ t in cube m, if follows τ a t then G (leftObs τ (P θ) a t) else 0) ∂ν

def Rval (G : Obs m) : ℝ :=
  (∫ t in cube m, ∫ θ, G (rightObs t (P θ)) ∂ν) / (m.factorial : ℝ)

theorem leftOp (hP : Measurable P) (hx : ∀ θ, P θ ∈ simplex) (τ : Equiv.Perm (Fin m)) :
    ∃ L : Obs m →ₗ[ℝ] ℝ, smallOp L ∧ ∀ G, L G = Lval ν P τ G := by
  let _ := cubeProb m
  let W : Θ → (Fin m → ℕ) → ℝ := fun θ a => ∏ i, P θ (a i)
  have hw (a : Fin m → ℕ) : Measurable (fun θ => W θ a) :=
    Finset.measurable_prod _ fun i _ => (measurable_pi_apply (a i)).comp hP
  have hn (θ a) : 0 ≤ W θ a := Finset.prod_nonneg fun i _ => (hx θ).2.1 (a i)
  have hs (θ) : Summable (W θ) ∧ ∑' a, W θ a ≤ 1 := by
    obtain ⟨hs,he⟩ := pb_tsum_pi_prod_gen (fun _ : Fin m => P θ)
      (fun _ => (hx θ).2.1) (fun _ => simplex_summable (hx θ))
    exact ⟨hs, he.le.trans (Finset.prod_le_one₀ (fun _ _ => tsum_nonneg (hx θ).2.1)
      (fun _ _ => simplex_tsum_le_one (hx θ)))⟩
  have hk (a : Fin m → ℕ) : Measurable (fun z : Θ × V m => leftObs τ (P z.1) a z.2) := by
    apply Measurable.prodMk
    · apply (measuredCube m).comp
      exact Measurable.of_eval fun i =>
        ((measurable_pi_apply (a i)).comp (hP.comp measurable_fst)).mul
          ((gapMeasured i (τ i)).comp measurable_snd)
    · exact measurable_toSimplex.comp ((restMeasured hP hx a).comp measurable_fst)
  choose F hf hf' using fun a => meanMask (volume.restrict (cube m)) (follows τ a)
    (followsMeas τ a) _ (hk a)
  obtain ⟨H, hh, he⟩ := meanMix W hw hn hs F hf
  obtain ⟨L, hL, hl⟩ := meanOuter ν H hh 1 le_rfl
  refine ⟨L, hL, fun G => ?_⟩
  rw [hl, div_one]
  unfold Lval
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun θ => by
    rw [he]
    exact tsum_congr fun a => by rw [hf']

theorem rightOp (hP : Measurable P) (m : ℕ) :
    ∃ R : Obs m →ₗ[ℝ] ℝ, smallOp R ∧ ∀ G, R G = Rval ν P G := by
  let _ := cubeProb m
  have hk : Measurable (fun z : V m × Θ => rightObs z.1 (P z.2)) := by
    apply Measurable.prodMk
    · exact (measuredCube m).comp ((Measurable.of_eval (f := q (m := m)) fun i =>
        (quantMeas m (i.val+1)).sub (quantMeas m i.val)).comp measurable_fst)
    · apply measurable_toSimplex.comp
      exact Measurable.of_eval fun i =>
        (measurable_const.sub ((quantMeas m m).comp measurable_fst)).mul
          ((measurable_pi_apply i).comp (hP.comp measurable_snd))
  obtain ⟨H,hh,he⟩ := meanMask ν (fun _ => True) (MeasurableSet.const _) _ hk
  have hd : 1 ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  obtain ⟨R,hR,hr⟩ := meanOuter (volume.restrict (cube m)) H hh _ hd
  refine ⟨R, hR, fun G => ?_⟩
  rw [hr, Rval]
  simp_rw [he, ite_true]

theorem leftSingle {x : Y} (hx : x ∈ simplex) (τ : Equiv.Perm (Fin m))
    (c : Fin m → Fin r) (hc : Function.Surjective c) (he : ∀ i j, c i = c j ↔ τ.SameCycle i j)
    (w : Fin m → ℕ) (b : Fin l → ℕ) (hb : ∀ i, 2 ≤ b i) (a : Fin m → ℕ) :
    (∏ i, x (a i)) * (∫ t in cube m,
      if follows τ a t then mon w b hb (leftObs τ x a t) else 0) =
    (numer w / denom (weights c w)) * (if grouped c a then
      (∏ i, x (a i) ^ (w i + 1)) * pw b (leftOver a x) else 0) := by
  let d := (∏ i, x (a i) ^ w i) * pw b (leftOver a x)
  have hi : (∫ t in cube m, if follows τ a t then mon w b hb (leftObs τ x a t) else 0) =
      ∫ t in cube m, d * (if follows τ a t then ∏ i, gap t i (τ i) ^ w i else 0) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    split
    · obtain ⟨h₁,h₂⟩ := onZ (arcsRange hx τ a ht) (leftGood hx a)
      change (∏ i, (liftZ _ _).1.val i ^ w i) * pw b (liftZ _ _).2.val = _
      rw [h₁,h₂,powerLeft hx a b hb]
      simp only [arcs,mul_pow,Finset.prod_mul_distrib,d]
      ring
    · simp
  rw [hi, integral_const_mul, phaseMoment τ c hc he a w]
  split
  · simp only [pow_succ, Finset.prod_mul_distrib,d]
    ring
  · simp

theorem scalePower (b : Fin l → ℕ) (s : ℝ) (x : Y) :
    pw b (fun j => s * x j) = s ^ (∑ i, b i) * pw b x := by
  unfold pw
  simp_rw [mul_pow, tsum_mul_left, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

omit [IsProbabilityMeasure ν] in
theorem rightMoment (hx : ∀ θ, P θ ∈ simplex)
    (w : Fin m → ℕ) (b : Fin l → ℕ) (hb : ∀ i, 2 ≤ b i) :
    Rval ν P (mon w b hb) =
      numer w * ((∑ j, b j).factorial : ℝ) / (((m + ∑ i, w i) + ∑ j, b j).factorial : ℝ) *
        ∫ θ, pw b (P θ) ∂ν := by
  have hi : (∫ t in cube m, ∫ θ, mon w b hb (rightObs t (P θ)) ∂ν) =
      ∫ t in cube m, ((∏ i, q t i ^ w i) * (1 - u t m) ^ (∑ j, b j)) *
        ∫ θ, pw b (P θ) ∂ν := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    obtain ⟨h₁,h₂⟩ := onZ (quantRange ht).1 (scaledGood (hx θ) (quantRange ht).2)
    change (∏ i, (liftZ _ _).1.val i ^ w i) * pw b (liftZ _ _).2.val = _
    rw [h₁,h₂,scalePower,← mul_assoc]
  have hmf : (m.factorial:ℝ) ≠ 0 := by positivity
  rw [Rval, hi, integral_mul_const, idealMoment]
  field_simp

theorem fiberQuot {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    ∃ (r : ℕ) (c : Fin m → Fin r), Function.Surjective c ∧ ∀ i j, c i = c j ↔ τ.SameCycle i j := by
  let s := Equiv.Perm.SameCycle.setoid τ
  let _ := Fintype.ofFinite (Quotient s)
  let e := Fintype.equivFin (Quotient s)
  refine ⟨_, e ∘ Quotient.mk s, e.surjective.comp Quotient.mk_surjective, ?_⟩
  intro i j
  exact e.injective.eq_iff.trans (Quotient.eq (r := s))

theorem fiberWeight {m r : ℕ} (c : Fin m → Fin r) (hc : Function.Surjective c)
    (w : Fin m → ℕ) : (∀ j, 1 ≤ weights c w j) ∧
      ∑ j, weights c w j = m + ∑ i, w i := by
  constructor
  · intro j
    obtain ⟨i, hi⟩ := hc j
    unfold weights
    exact Finset.sum_pos (fun k _ => Nat.succ_pos (w k))
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · unfold weights
    rw [Finset.sum_fiberwise, Finset.sum_add_distrib]
    simp [add_comm]

theorem fiberReindex {m r l : ℕ} (c : Fin m → Fin r) (hc : Function.Surjective c)
    (w : Fin m → ℕ) (b : Fin l → ℕ) (x : ℕ → ℝ) :
    (∑' a : Fin m → ℕ, if grouped c a then
      (∏ i, x (a i) ^ (w i + 1)) * pw b (leftOver a x) else 0) =
    ∑' g : {f : Fin r → ℕ // Function.Injective f},
      (∏ j, x (g.val j) ^ weights c w j) * pw b (leftOver g.val x) := by
  let E := {g : Fin r → ℕ // Function.Injective g}
  let p : E → (Fin m → ℕ) := fun g => g.val ∘ c
  let f : (Fin m → ℕ) → ℝ := fun a => if grouped c a then
    (∏ i, x (a i) ^ (w i + 1)) * pw b (leftOver a x) else 0
  have hp : Function.Injective p := fun g h e =>
    Subtype.ext (hc.injective_comp_right (γ := ℕ) e)
  have hs : Function.support f ⊆ Set.range p := by
    intro a ha
    have h : grouped c a := by
      by_contra hn
      exact ha (by simp [f, hn])
    obtain ⟨v, hv⟩ := hc.hasRightInverse
    have hi : Function.Injective (a ∘ v) := by
      intro i j hij
      exact (hv i).symm.trans (((h (v i) (v j)).mp hij).trans (hv j))
    refine ⟨⟨a ∘ v, hi⟩, ?_⟩
    funext i
    exact (h _ _).mpr (hv (c i))
  refine (hp.tsum_eq hs).symm.trans (tsum_congr (fun g => ?_))
  have h : grouped c (p g) := fun i j => g.property.eq_iff
  have hr : leftOver (p g) x = leftOver g.val x := by
    funext n
    simp only [leftOver, p, hc.range_comp]
  dsimp only [f]
  rw [ite_eq_left h, hr]
  apply congrArg (fun v => v * pw b (leftOver g.val x))
  rw [← Finset.prod_fiberwise Finset.univ c]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  unfold weights
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  simp only [p, Function.comp_apply, (Finset.mem_filter.mp hi).2]
theorem moments485 (U : Θ → Y) (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hcdf : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hGem : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    (τ : Equiv.Perm (Fin m)) (w : Fin m → ℕ) (b : Fin l → ℕ) (hb : ∀ i, 2 ≤ b i) :
    Lval ν P τ (mon w b hb) = Rval ν P (mon w b hb) := by
  have hx := pGood U P hu hGem
  obtain ⟨r,c,hc,he⟩ := fiberQuot τ
  obtain ⟨hs, hsum⟩ := fiberWeight c hc w
  have hi : Lval ν P τ (mon w b hb) =
      (numer w / denom (weights c w)) * ∫ θ, (∑' g : {f : Fin r → ℕ // Function.Injective f},
      (∏ j, P θ (g.val j) ^ weights c w j) * pw b (leftOver g.val (P θ))) ∂ν := by
    rw [Lval, ← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun θ => ?_
    dsimp only
    rw [← fiberReindex c hc w b (P θ), ← tsum_mul_left]
    exact tsum_congr (leftSingle (hx θ) τ c hc he w b hb)
  have hd : denom (weights c w) ≠ 0 := by
    unfold denom
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
  rw [hi, markedMoment ν U P hU hP hu hcdf hGem _ hs b hb, hsum, rightMoment ν P hx]
  field_simp

theorem restEval (x : Y) (a : Fin m → ℕ) :
    rank (leftOver a x) = fun n => sSup {v : ℝ | 0 < v ∧
      ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, e i ∉ Set.range a ∧ v ≤ x (e i)} := by
  funext n
  apply congrArg sSup
  ext v
  simp only [levels, Set.mem_ofPred_eq]
  refine and_congr_right fun hv => exists_congr fun e => and_congr_right fun _ => ?_
  refine forall_congr' fun i => ?_
  by_cases h : e i ∈ Set.range a
  · simp [leftOver, h, not_le.mpr hv]
  · simp [leftOver, h]

end Spacing485

open Spacing485 in
theorem Conjectures.EdgePublic.TothOrientedCircleSpacingLaw : (by
  classical
  exact (∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

let η := (1:ℝ)
∀ m : ℕ,
∀ (τ : Equiv.Perm (Fin m)) (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ),
 Continuous (Function.uncurry f) → (∀ x y, |f x y| ≤ 1) →
let cube := Set.Icc (0:Fin m → ℝ) (fun _ => 1)
let u := fun (t : Fin m → ℝ) (n : ℕ) =>
 ((0::(List.ofFn t).mergeSort (fun x y => decide (x ≤ y)))[n]?).getD 1
let q := fun t (i : Fin m) => u t (i.val+1)-u t i.val
let ideal := (∫ t in cube, ∫ θ, f (fun i => η*q t i)
 (fun j => η*(1-u t m)*P θ j) ∂ν)/(m.factorial:ℝ)
let dist := fun (t : Fin m → ℝ) i j => t j-t i+(if t i < t j then 0 else 1)
let next := fun (a : Fin m → ℕ) t => ∀ i, a i = a (τ i) ∧
 ∀ j, a i = a j → dist t i (τ i) ≤ dist t i j
let rest := fun θ (a : Fin m → ℕ) n => sSup {v : ℝ | 0 < v ∧
 ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, e i ∉ Set.range a ∧ v ≤ P θ (e i)}
(∫ θ, (∑' a : Fin m → ℕ, (∏ i, P θ (a i)) * ∫ t in cube,
 if next a t then f (fun i => P θ (a i)*dist t i (τ i)) (rest θ a) else 0) ∂ν) = ideal)) := by
  classical
  intro Θ _ ν _ U P hU hP hu hc hGem η m τ f hf _ cube' u' q' ideal' dist' next' rest'
  have hx := pGood U P hu hGem
  let G : Obs m := ⟨fun z => f z.1.val z.2.val, hf.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  obtain ⟨L,hL,eL⟩ := leftOp ν P hP hx τ
  obtain ⟨R,hR,eR⟩ := rightOp ν P hP m
  have h := stone485 L R hL hR (fun w b hb => by
    rw [eL,eR]
    exact moments485 ν P U hU hP hu hc hGem τ w b hb) G
  rw [eL, eR] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    refine Filter.Eventually.of_forall fun θ => tsum_congr fun a => ?_
    apply congrArg (fun d : ℝ => (∏ i, P θ (a i)) * d)
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have hr : RefreshPath.rank (leftOver a (P θ)) = rest' θ a := restEval _ _
    obtain ⟨h₁,h₂⟩ := onZ (arcsRange (hx θ) τ a ht) (leftGood (hx θ) a)
    dsimp only
    by_cases hnext : follows τ a t
    · have hnext' : next' a t := hnext
      rw [ite_eq_left hnext',ite_eq_left hnext]
      change f (arcs τ (P θ) a t) (rest' θ a) =
        f (liftZ (arcs τ (P θ) a t) (RefreshPath.rank (leftOver a (P θ)))).1.val
          (liftZ (arcs τ (P θ) a t) (RefreshPath.rank (leftOver a (P θ)))).2.val
      rw [h₁,h₂,hr]
    · have hnext' : ¬ next' a t := hnext
      simp only [ite_eq_right hnext',ite_eq_right hnext]
  · unfold Rval ideal'
    apply congrArg (fun d : ℝ => d / m.factorial)
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    obtain ⟨h₁,h₂⟩ := onZ (quantRange ht).1 (scaledGood (hx θ) (quantRange ht).2)
    change f (liftZ _ _).1.val (liftZ _ _).2.val = _
    rw [h₁,h₂]
    simp only [η, one_mul]
    rfl
