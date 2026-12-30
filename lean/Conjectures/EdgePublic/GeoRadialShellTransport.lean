import Mathlib

/-
L-edge-public-geo-radial-shell-transport

Independent proof of a two-width shell estimate by common marginals
and comparison of two smoothings. The sampling law may be singular.

Motivation: Wen, weixiang, EDGE-Public, C1, section 11 and (C8)–(C9).
https://github.com/LUOLINGc325/EDGE-Public/blob/31ec557648be74e08b66dc5161cf6b9b536c6875/papers/spherical-energy-and-magnetic-vortices/C1/paper.md?plain=1#L230-L260
https://github.com/LUOLINGc325/EDGE-Public/blob/31ec557648be74e08b66dc5161cf6b9b536c6875/papers/spherical-energy-and-magnetic-vortices/C1/paper.md?plain=1#L749-L786
We drew on the passage from smooth counting to neighborhoods. The
manuscript treats allocation in specific geometric settings.

For comparison we consulted Bence Borda and Jean-Claude Cuenin,
Smoothing inequalities for transport metrics in compact spaces,
Lemmas 12–13, https://arxiv.org/abs/2510.21380v1 .
No assertion from these papers is assumed.

Mathlib contributors, Apache-2.0
https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842
We use product measures, measure-preserving maps, Bochner integration,
continuity under the integral, and finite sums.
-/

/-!
Local oscillations and mass in a metric collar.
All support and normalization conditions are imposed on actual distances.
-/

noncomputable section

open Set MeasureTheory

namespace ShellFlow

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]

/-- The open neighborhood, also valid for an empty set. -/
def grow (E : Set X) (b : ℝ) : Set X := {x | ∃ y ∈ E, dist x y < b}

/-- Mass smoothed at a radial profile. -/
def smooth (μ : Measure X) (K : ℝ → ℝ) (x : X) : ℝ :=
  ∫ y, K (dist x y) ∂μ

/-- Markov averaging with respect to the reference law. -/
def avg (σ : Measure X) (K : ℝ → ℝ) (g : X → ℝ) (x : X) : ℝ :=
  ∫ y, K (dist x y) * g y ∂σ

/-- Length cost for one smoothing. -/
def cost (L r s : ℝ) : ℝ := max 1 (L * r / (2 * s))

/-- The oriented crossing, counted once. -/
def outflow (σ : Measure X) (K : ℝ → ℝ) (A : Set X) : ℝ :=
  ∫ p : X × X, (A ×ˢ Aᶜ).indicator (fun q ↦ K (dist q.1 q.2)) p ∂(σ.prod σ)

/-- A stochastic radial profile with controlled range. -/
structure Profile (σ : Measure X) (K : ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  cont : Continuous K
  nonneg : ∀ t, 0 ≤ K t
  vanish : ∀ x y : X, r < dist x y → K (dist x y) = 0
  norm : ∀ x : X, (∫ y, K (dist x y) ∂σ) = 1

/-- Every point has the reference law after the same random motion. -/
structure Motion (σ : Measure X) (ν : Measure Ω) (F : Ω → X → X) : Prop where
  joint : Measurable (fun p : Ω × X ↦ F p.1 p.2)
  iso : ∀ ω x y, dist (F ω x) (F ω y) = dist x y
  pres : ∀ ω, MeasurePreserving (F ω) σ σ
  law : ∀ x, MeasurePreserving (fun ω ↦ F ω x) ν σ
  swap : ∀ x y, ∃ ω, F ω x = y ∧ F ω y = x

/-- Existence of short paths, without a joint choice of paths. -/
def ShortPaths (Y : Type*) [MetricSpace Y] (L : ℝ) : Prop :=
  ∀ x y : Y, ∃ p : ℝ → Y, p 0 = x ∧ p 1 = y ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      dist (p t) (p u) ≤ L * dist x y * |t - u|

end ShellFlow

end

/-! Metric neighborhoods and shell volumes. -/

noncomputable section

open Set MeasureTheory

namespace ShellFlow

variable {X : Type*} [MetricSpace X] {b s : ℝ} {E : Set X}

theorem grow_open (E : Set X) (b : ℝ) : IsOpen (grow E b) := by
  have h : grow E b = ⋃ y ∈ E, Metric.ball y b := by
    ext x
    simp [grow, Metric.mem_ball]
  rw [h]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

theorem grow_mono (E : Set X) {a b : ℝ} (h : a ≤ b) : grow E a ⊆ grow E b := by
  rintro x ⟨y, hy, hxy⟩
  exact ⟨y, hy, hxy.trans_le h⟩

theorem grow_step {x y : X} {h : ℝ} (hxy : dist x y ≤ h) (hx : x ∈ grow E b) :
    y ∈ grow E (b + h) := by
  obtain ⟨z, hz, hxz⟩ := hx
  refine ⟨z, hz, (dist_triangle y x z).trans_lt ?_⟩
  rw [dist_comm y, add_comm b]
  exact add_lt_add_of_le_of_lt hxy hxz

theorem volume_growth [MeasurableSpace X] (σ : Measure X) [IsFiniteMeasure σ] (E : Set X) (b : ℝ)
    (hs : 0 ≤ s) : 0 ≤ σ.real (grow E (b + s)) - σ.real (grow E b) :=
  sub_nonneg.mpr (measureReal_mono (grow_mono E (le_add_of_nonneg_right hs)))

end ShellFlow

end

section

namespace ShellFlow

variable {X : Type*} [MetricSpace X] {x y : X} {r s L : ℝ}

private theorem subdivide_path (hp : ShortPaths X L) (k : ℕ) (hk : 0 < k) :
    ∃ z : ℕ → X, z 0 = x ∧ z k = y ∧
      ∀ i < k, dist (z i) (z (i + 1)) ≤ L * dist x y / (k : ℝ) := by
  obtain ⟨p, hp0, hp1, hd⟩ := hp x y
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmem (i : ℕ) (hi : i ≤ k) : (i : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hk'.le, ?_⟩
    rw [div_le_iff₀ hk', one_mul]
    exact Nat.cast_le.mpr hi
  refine ⟨fun i ↦ p ((i : ℝ) / k), ?_, ?_, ?_⟩
  · simp only [Nat.cast_zero, zero_div, hp0]
  · simp only [div_self hk'.ne', hp1]
  intro i hi
  have hgap : |(i : ℝ) / k - ((i + 1 : ℕ) : ℝ) / k| = 1 / (k : ℝ) := by
    rw [abs_sub_comm, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
      abs_of_pos (by positivity)]
  have h := hd _ (hmem i hi.le) _ (hmem (i + 1) hi)
  rw [hgap, ← mul_div_assoc, mul_one] at h
  exact h

/-- Sample a short path in twice the allotted number of steps. -/
theorem path_grid (hp : ShortPaths X L) (hL : 1 ≤ L) (hs : 0 < s) (hxy : dist x y ≤ r)
    (N M : ℕ) (hN : 0 < N) (hM : N ≤ M) (hstep : (N : ℝ) * cost L r s ≤ M) :
    ∃ z : ℕ → X, z 0 = x ∧ z (2 * M) = y ∧
      ∀ i < 2 * M, dist (z i) (z (i + 1)) ≤ s / (N : ℝ) := by
  have hk : 0 < 2 * M := Nat.mul_pos (by decide) (hN.trans_le hM)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hL' : 0 ≤ L := zero_le_one.trans hL
  have hc : (N : ℝ) * (L * r) ≤ (M : ℝ) * (2 * s) := by
    rw [← div_le_iff₀ (by positivity : 0 < 2 * s), mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 (L * r / (2 * s))) hN'.le).trans hstep
  obtain ⟨z, h0, hend, hinc⟩ := subdivide_path (x := x) (y := y) hp (2 * M) hk
  refine ⟨z, h0, hend, fun i hi ↦ (hinc i hi).trans ?_⟩
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hk) hN', Nat.cast_mul, Nat.cast_ofNat]
  calc
    L * dist x y * (N : ℝ) ≤ L * r * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hL') hN'.le
    _ = (N : ℝ) * (L * r) := mul_comm _ _
    _ ≤ (M : ℝ) * (2 * s) := hc
    _ = s * (2 * (M : ℝ)) := by ring

end ShellFlow

end

section

open Set MeasureTheory

namespace ShellFlow

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

private theorem segment_triangle (ν : Measure Ω) [IsProbabilityMeasure ν] (U V W : Set Ω) :
    ν.real (U \ W) ≤ ν.real (U \ V) + ν.real (V \ W) := by
  have h : U \ W ⊆ (U \ V) ∪ (V \ W) := by
    rintro ω ⟨hu, hw⟩
    by_cases hv : ω ∈ V
    · exact Or.inr ⟨hv, hw⟩
    · exact Or.inl ⟨hu, hv⟩
  exact (measureReal_mono (μ := ν) h).trans (measureReal_union_le _ _)

/-- Bound an endpoint crossing by the terminal shell and the exits on pairs of steps. -/
theorem segment_bound {ν : Measure Ω} {σ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (Z : ℕ → Ω → X) (A : ℕ → Set X) (M k : ℕ) (hk : k < M)
    (hZ : ∀ i, MeasurePreserving (Z i) ν σ) (hA : ∀ i, MeasurableSet (A i))
    (hs : ∀ i < 2 * M, ∀ j, ∀ ω, Z i ω ∈ A j → Z (i+1) ω ∈ A (j+1))
    (ht : ∀ i < 2 * M, ∀ j, ∀ ω, Z (i+1) ω ∈ A j → Z i ω ∈ A (j+1)) :
    ν.real {ω | Z 0 ω ∈ A 0 ∧ Z (2 * M) ω ∉ A 0} ≤
      (σ.real (A k) - σ.real (A 0)) + ((M : ℝ) - k) * (σ.real (A (k+1)) - σ.real (A k)) := by
  let B (i j : ℕ) := Z i ⁻¹' A j
  have hB (i j : ℕ) : MeasurableSet (B i j) := (hA j).preimage (hZ i).measurable
  have mass (i j : ℕ) : ν.real (B i j) = σ.real (A j) := by
    unfold B
    rw [← map_measureReal_apply (hZ i).measurable (hA j), (hZ i).map_eq]
  have ends : ∀ j ≤ M, B 0 0 ⊆ B j j ∧ B (2 * M) 0 ⊆ B (2 * M - j) j := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨Subset.rfl, Subset.rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨hl, hr⟩ := ih (by omega)
      rw [show 2 * M - j = 2 * M - (j+1) + 1 by omega] at hr
      exact ⟨fun ω h ↦ hs j (by omega) j ω (hl h),
        fun ω h ↦ ht (2 * M - (j+1)) (by omega) j ω (hr h)⟩
  obtain ⟨hstart, hfinish⟩ := ends k hk.le
  -- Both outer events on a pair of steps lie in the enlarged middle event.
  have pair (q : ℕ) (hq : q+2 ≤ 2 * M) :
      ν.real (B q k \ B (q+2) k) ≤ σ.real (A (k+1)) - σ.real (A k) := by
    have hmid : B (q+2) k ⊆ B (q+1) (k+1) := fun ω h ↦ ht (q+1) (by omega) k ω h
    have hexit : B q k \ B (q+2) k ⊆ B (q+1) (k+1) \ B (q+2) k :=
      fun ω h ↦ ⟨hs q (by omega) k ω h.1, h.2⟩
    calc
      _ ≤ ν.real (B (q+1) (k+1) \ B (q+2) k) := measureReal_mono hexit
      _ = _ := by rw [measureReal_sdiff hmid (hB _ _), mass, mass]
  have chain : ∀ t : ℕ, t ≤ M - k →
      ν.real (B 0 0 \ B (k + 2 * t) k) ≤ t * (σ.real (A (k+1)) - σ.real (A k)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have he : B 0 0 \ B k k = ∅ := eq_empty_of_forall_notMem fun _ h ↦ h.2 (hstart h.1)
      simp [he]
    | succ t ih =>
      intro ht'
      rw [show k + 2 * t.succ = k + 2 * t + 2 by omega, Nat.cast_succ, add_mul, one_mul]
      refine (segment_triangle ν (B 0 0) (B (k + 2 * t) k) _).trans ?_
      exact add_le_add (ih (by omega)) (pair (k + 2 * t) (by omega))
  have hchain := chain (M - k) le_rfl
  rw [show k + 2 * (M - k) = 2 * M - k by omega, Nat.cast_sub hk.le] at hchain
  have hlast : ν.real (B (2 * M - k) k \ B (2 * M) 0) = σ.real (A k) - σ.real (A 0) := by
    rw [measureReal_sdiff hfinish (hB _ _), mass, mass]
  change ν.real (B 0 0 \ B (2 * M) 0) ≤ _
  rw [add_comm]
  exact (segment_triangle ν _ (B (2 * M - k) k) _).trans (add_le_add hchain hlast.le)

end ShellFlow

end

section

namespace ShellFlow

/-- The midpoint recurrence gives the exact real cost even when the mesh is rounded up. -/
theorem chain_interpolate {H α δ : ℝ} (hH : 1 ≤ H) (hδ : 0 ≤ δ)
    (h : ∀ N M : ℕ, 0 < N → N ≤ M → (N : ℝ) * H ≤ M →
      ∃ D : ℕ → ℝ, D 0 = 0 ∧ D N = δ ∧
        ∀ k < N, α ≤ D k + ((M : ℝ) - k) * (D (k + 1) - D k)) :
    α ≤ H * δ := by
  by_contra! hlt
  have hg := sub_pos.mpr hlt
  -- A strict gap would exceed the rounding loss on a sufficiently fine mesh.
  obtain ⟨N, hN⟩ := exists_nat_gt (δ / (α - H * δ))
  have hNp : 0 < (N : ℝ) := (div_nonneg hδ hg.le).trans_lt hN
  let M := ⌈(N : ℝ) * H⌉₊
  have hM : (N : ℝ) * H ≤ M := Nat.le_ceil _
  have hNM : N ≤ M := by exact_mod_cast (le_mul_of_one_le_right hNp.le hH).trans hM
  obtain ⟨D, h0, hDN, hstep⟩ := h N M (by exact_mod_cast hNp) hNM hM
  have hi : ∀ k ≤ N, (k : ℝ) * α ≤ (M : ℝ) * D k := by
    intro k hk
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hkM : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk.trans hNM
      have hc : 0 < (M : ℝ) - k := by linarith only [hkM]
      have hd : 0 ≤ (M : ℝ) - k - 1 := by linarith only [hkM]
      rw [Nat.cast_succ]
      apply le_of_mul_le_mul_left _ hc
      linarith only [mul_le_mul_of_nonneg_left (hstep k hk) (Nat.cast_nonneg M),
        mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) hd]
  have hbound := hi N le_rfl
  rw [hDN] at hbound
  have hup : (M : ℝ) ≤ N * H + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hNp.le (zero_le_one.trans hH))).le
  linarith only [(div_lt_iff₀ hg).mp hN, hbound.trans (mul_le_mul_of_nonneg_right hup hδ)]

end ShellFlow

end

/-! A collar bound using one path at a time, with no measurable selection. -/

noncomputable section

open Set MeasureTheory

namespace ShellFlow

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] {σ μ : Measure X} {ν : Measure Ω}
  [IsProbabilityMeasure σ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {F : Ω → X → X} {L b r s : ℝ} {E : Set X}

/-- Move a fixed short path and interpolate volumes of successive collars. -/
theorem exit_bound (hp : ShortPaths X L) (hL : 1 ≤ L) (hF : Motion σ ν F)
    (E : Set X) (b : ℝ) (hs : 0 < s) (x y : X) (hxy : dist x y ≤ r) :
    ν.real {ω | F ω x ∈ grow E b ∧ F ω y ∉ grow E b} ≤
      cost L r s * (σ.real (grow E (b + s)) - σ.real (grow E b)) := by
  apply chain_interpolate (le_max_left _ _) (volume_growth σ E b hs.le)
  intro N M hN hM hstep
  obtain ⟨z, h0, h1, hz⟩ := path_grid hp hL hs hxy N M hN hM hstep
  let w := s / (N : ℝ)
  let A (k : ℕ) := grow E (b + k * w)
  let Z (i : ℕ) (ω : Ω) := F ω (z i)
  have a0 : A 0 = grow E b := by simp [A]
  have aN : A N = grow E (b + s) := by
    have h : (N : ℝ) * w = s := by
      have hn : (N : ℝ) ≠ 0 := by positivity
      unfold w
      field_simp
    dsimp only [A]
    rw [h]
  have step (k : ℕ) {p q : X} (hd : dist p q ≤ w) (hm : p ∈ A k) :
      q ∈ A (k + 1) := by
    have a : b + ((k + 1 : ℕ) : ℝ) * w = b + k * w + w := by
      push_cast
      ring
    dsimp only [A]
    rw [a]
    exact grow_step hd hm
  have zm (i : ℕ) (hi : i < 2*M) (ω : Ω) : dist (Z i ω) (Z (i+1) ω) ≤ w := by
    dsimp only [Z]
    rw [hF.iso]
    exact hz i hi
  refine ⟨fun i ↦ σ.real (A i) - σ.real (A 0), sub_self _, by simp only [aN, a0], ?_⟩
  intro k hk
  have h := segment_bound Z A M k (lt_of_lt_of_le hk hM)
    (fun i ↦ hF.law (z i)) (fun i ↦ (grow_open E _).measurableSet)
    (fun i hi j ω ↦ step j (zm i hi ω))
    (fun i hi j ω ↦ step j ((dist_comm _ _).trans_le (zm i hi ω)))
  simpa only [Z, h0, h1, a0, sub_sub_sub_cancel_right] using h

end ShellFlow

end

section

open MeasureTheory

namespace ShellFlow

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem continuous_kernel_integral (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → X → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x ↦ ∫ y, f x y ∂μ) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ

theorem smooth_continuous (μ : Measure X) [IsFiniteMeasure μ] {K : ℝ → ℝ}
    (hK : Continuous K) : Continuous (smooth μ K) :=
  continuous_kernel_integral μ (f := fun x y ↦ K (dist x y)) (hK.comp continuous_dist)

theorem avg_continuous (σ : Measure X) [IsFiniteMeasure σ] {K : ℝ → ℝ} {g : X → ℝ}
    (hK : Continuous K) (hg : Continuous g) : Continuous (avg σ K g) :=
  continuous_kernel_integral σ (f := fun x y ↦ K (dist x y) * g y)
    ((hK.comp continuous_dist).mul (hg.comp continuous_snd))

end ShellFlow

end

section

open Set MeasureTheory

namespace ShellFlow

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
  {σ : Measure X} {ν : Measure Ω} [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
  {F : Ω → X → X}

private theorem rotatedPair_preserving (hF : Motion σ ν F) :
    MeasurePreserving (fun p : Ω × X × X ↦ (F p.1 p.2.1, F p.1 p.2.2))
      (ν.prod (σ.prod σ)) (σ.prod σ) := by
  let T (ω : Ω) := Prod.map (F ω) (F ω)
  have hT : Measurable (Function.uncurry T) := by
    have hx : Measurable (fun p : Ω × X × X ↦ F p.1 p.2.1) :=
      hF.joint.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hy : Measurable (fun p : Ω × X × X ↦ F p.1 p.2.2) :=
      hF.joint.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact hx.prodMk hy
  have hp : MeasurePreserving (fun p : Ω × X × X ↦ (p.1, T p.1 p.2))
      (ν.prod (σ.prod σ)) (ν.prod (σ.prod σ)) :=
    (MeasurePreserving.id ν).skew_product hT
      (ae_of_all _ fun ω ↦ ((hF.pres ω).prod (hF.pres ω)).map_eq)
  exact measurePreserving_snd.comp hp

variable [CompactSpace X] [BorelSpace X] {K : ℝ → ℝ} {r B : ℝ} {A : Set X}

/-- Average a directed crossing bound over the normalized radial kernel. -/
theorem outflow_le (hF : Motion σ ν F) (hK : Profile σ K r) (hA : MeasurableSet A)
    (hB : 0 ≤ B) (h : ∀ x y : X, dist x y ≤ r → ν.real {ω | F ω x ∈ A ∧ F ω y ∉ A} ≤ B) :
    outflow σ K A ≤ B := by
  let W : X × X → ℝ := fun z ↦ K (dist z.1 z.2)
  have hc : Continuous W := hK.cont.comp (continuous_fst.dist continuous_snd)
  have hW : Integrable W (σ.prod σ) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace W)
  have hnorm : (∫ z, W z ∂(σ.prod σ)) = 1 := by
    rw [integral_prod W hW]
    exact integral_eq_const (ae_of_all _ fun x ↦ hK.norm x)
  let G : Ω × X × X → X × X := fun p ↦ (F p.1 p.2.1, F p.1 p.2.2)
  have hG : MeasurePreserving G (ν.prod (σ.prod σ)) (σ.prod σ) := rotatedPair_preserving hF
  let C := A ×ˢ Aᶜ
  have hC : MeasurableSet C := hA.prod hA.compl
  let D := G ⁻¹' C
  have hD : MeasurableSet D := hG.measurable hC
  let I := D.indicator (fun p ↦ W p.2)
  have hI : Integrable I (ν.prod (σ.prod σ)) := (hW.comp_snd ν).indicator hD
  have hinv : outflow σ K A = ∫ p, I p ∂(ν.prod (σ.prod σ)) := by
    have e := setIntegral_map hC hc.aestronglyMeasurable hG.aemeasurable
    rw [hG.map_eq] at e
    change (∫ z, C.indicator W z ∂(σ.prod σ)) =
      ∫ p, D.indicator (fun q ↦ W q.2) p ∂(ν.prod (σ.prod σ))
    rw [integral_indicator hC, e, integral_indicator hD]
    exact integral_congr_ae (ae_of_all _ fun p ↦ congrArg K (hF.iso p.1 p.2.1 p.2.2))
  rw [hinv, integral_prod_symm I hI]
  calc
    _ ≤ ∫ z, B * W z ∂(σ.prod σ) := by
      apply integral_mono hI.integral_prod_right (hW.const_mul B)
      intro z
      let S := {ω | F ω z.1 ∈ A ∧ F ω z.2 ∉ A}
      have hS : MeasurableSet S := measurable_prodMk_right (y := z) hD
      change (∫ ω, S.indicator (fun _ ↦ W z) ω ∂ν) ≤ B * W z
      rw [integral_indicator_const _ hS, smul_eq_mul]
      rcases le_or_gt (dist z.1 z.2) r with hd | hd
      · exact mul_le_mul_of_nonneg_right (h z.1 z.2 hd) (hK.nonneg _)
      · refine le_trans ?_ (mul_nonneg hB (hK.nonneg (dist z.1 z.2)))
        simp [W, hK.vanish _ _ hd]
    _ = B := by rw [integral_const_mul, hnorm, mul_one]

end ShellFlow

end

section

open MeasureTheory

namespace ShellFlow

variable {X Ω : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] {σ : Measure X} [IsProbabilityMeasure σ] {K J : ℝ → ℝ}

private theorem avg_smooth_integral (hK : Continuous K) (hJ : Continuous J)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) :
    avg σ K (smooth μ J) x = ∫ y, (∫ z, K (dist x z) * J (dist z y) ∂σ) ∂μ := by
  have hc : Continuous (fun p : X × X ↦ K (dist x p.1) * J (dist p.1 p.2)) :=
    (hK.comp (continuous_const.dist continuous_fst)).mul (hJ.comp continuous_dist)
  calc
    avg σ K (smooth μ J) x =
        ∫ z, (∫ y, K (dist x z) * J (dist z y) ∂μ) ∂σ := by
      simp only [avg, smooth, integral_const_mul]
    _ = _ := integral_integral_swap_of_hasCompactSupport
      (f := fun z y ↦ K (dist x z) * J (dist z y)) hc (HasCompactSupport.of_compactSpace _)

/-- Interchanging the endpoints in the reference integral leaves the sampling law arbitrary. -/
theorem commute {ν : Measure Ω} [IsProbabilityMeasure ν] {F : Ω → X → X} {r t : ℝ}
    (hF : Motion σ ν F) (hK : Profile σ K r) (hJ : Profile σ J t)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) :
    avg σ K (smooth μ J) x = avg σ J (smooth μ K) x := by
  rw [avg_smooth_integral hK.cont hJ.cont, avg_smooth_integral hJ.cont hK.cont]
  refine integral_congr_ae (ae_of_all μ fun y ↦ ?_)
  obtain ⟨ω, hxy, hyx⟩ := hF.swap x y
  have hT : Isometry (F ω) := Isometry.of_dist_eq (hF.iso ω)
  refine ((hF.pres ω).integral_comp hT.isClosedEmbedding.measurableEmbedding
    (fun z ↦ K (dist x z) * J (dist z y))).symm.trans ?_
  refine integral_congr_ae (ae_of_all σ fun z ↦ ?_)
  have h₁ := hF.iso ω y z
  have h₂ := hF.iso ω z x
  rw [hyx, dist_comm y z] at h₁
  rw [hxy, dist_comm z x] at h₂
  exact (congrArg₂ (fun a b ↦ K a * J b) h₁ h₂).trans (mul_comm _ _)

end ShellFlow

end

section

open Set MeasureTheory

namespace ShellFlow

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {σ : Measure X} [IsProbabilityMeasure σ]
variable {K : ℝ → ℝ} {r c : ℝ} {A : Set X} {g : X → ℝ}

/-- Symmetry cancels the contribution of the inner square, leaving one oriented crossing. -/
theorem abs_integral_sub_avg_le (hK : Profile σ K r) (hA : MeasurableSet A)
    (hg : Continuous g) (hc : 0 ≤ c) (hv : ∀ x y, dist x y ≤ r → |g x - g y| ≤ c) :
    |∫ x in A, g x - avg σ K g x ∂σ| ≤ c * outflow σ K A := by
  let W : X × X → ℝ := fun p ↦ K (dist p.1 p.2)
  let F : X × X → ℝ := fun p ↦ W p * (g p.1 - g p.2)
  have hw : Continuous W := hK.cont.comp continuous_dist
  have hf : Continuous F := hw.mul ((hg.comp continuous_fst).sub (hg.comp continuous_snd))
  have hi : Integrable F (σ.prod σ) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrow (x : X) : (∫ y, F (x, y) ∂σ) = g x - avg σ K g x := by
    have hx : Continuous (fun y : X ↦ K (dist x y)) :=
      hK.cont.comp (continuous_const.dist continuous_id)
    have h₁ : Integrable (fun y ↦ K (dist x y)) σ :=
      hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h₂ : Integrable (fun y ↦ K (dist x y) * g y) σ :=
      (hx.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ y, K (dist x y) * (g x - g y) ∂σ) = g x - ∫ y, K (dist x y) * g y ∂σ
    simp only [mul_sub]
    rw [integral_sub (h₁.mul_const (g x)) h₂, integral_mul_const, hK.norm, one_mul]
  have hsquare : (∫ p in A ×ˢ A, F p ∂(σ.prod σ)) = 0 := by
    have hanti (p : X × X) : F p.swap = -F p := by
      change K (dist p.2 p.1) * (g p.2 - g p.1) = -(K (dist p.1 p.2) * (g p.1 - g p.2))
      rw [dist_comm p.2 p.1, ← mul_neg, neg_sub]
    have h := setIntegral_prod_swap (μ := σ) (ν := σ) A A F
    simp only [hanti, integral_neg] at h
    exact CharZero.neg_eq_self_iff.mp h
  have hcut : (∫ x in A, g x - avg σ K g x ∂σ) =
      ∫ p in A ×ˢ Aᶜ, F p ∂(σ.prod σ) := by
    calc
      _ = ∫ p in A ×ˢ (univ : Set X), F p ∂(σ.prod σ) := by
        rw [setIntegral_prod F (s := A) (t := univ) hi.integrableOn]
        simp only [setIntegral_univ, hrow]
      _ = _ := by
        have hu : A ×ˢ (univ : Set X) = A ×ˢ A ∪ A ×ˢ Aᶜ := by
          rw [← Set.prod_union, union_compl_self]
        have hd : Disjoint (A ×ˢ A) (A ×ˢ Aᶜ) :=
          Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)
        rw [hu, setIntegral_union hd (hA.prod hA.compl) hi.integrableOn hi.integrableOn,
          hsquare, zero_add]
  have hmaj (p : X × X) : ‖F p‖ ≤ c * W p := by
    have hp : 0 ≤ W p := hK.nonneg _
    rw [Real.norm_eq_abs]
    rcases le_or_gt (dist p.1 p.2) r with hd | hd
    · change |W p * (g p.1 - g p.2)| ≤ c * W p
      rw [abs_mul, abs_of_nonneg hp, mul_comm c]
      exact mul_le_mul_of_nonneg_left (hv _ _ hd) hp
    · have hz : F p = 0 := by simp [F, W, hK.vanish _ _ hd]
      rw [hz, abs_zero]
      exact mul_nonneg hc hp
  have hiW : Integrable W ((σ.prod σ).restrict (A ×ˢ Aᶜ)) :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := norm_integral_le_of_norm_le (f := F) (hiW.const_mul c) (Filter.Eventually.of_forall hmaj)
  rw [Real.norm_eq_abs, integral_const_mul] at h
  rw [hcut, outflow, integral_indicator (hA.prod hA.compl)]
  exact h

end ShellFlow

end

/-! An integral comparison between two resolutions on any measurable region. -/

noncomputable section

open Set MeasureTheory

namespace ShellFlow

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] {σ μ : Measure X} {ν : Measure Ω}
  [IsProbabilityMeasure σ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {F : Ω → X → X} {L b r s : ℝ} {E : Set X}

variable [CompactSpace X] {K J : ℝ → ℝ} {t u v : ℝ} {A : Set X}

/-- The two radial averages have the same mixed smoothing. Estimate each
deviation from it on the same cut, at the radius of the other kernel. -/
theorem increment (hF : Motion σ ν F) (hK : Profile σ K r) (hJ : Profile σ J t)
    (hA : MeasurableSet A) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : ∀ x y, dist x y ≤ r → |smooth μ J x - smooth μ J y| ≤ u)
    (hv' : ∀ x y, dist x y ≤ t → |smooth μ K x - smooth μ K y| ≤ v) :
    (∫ x in A, smooth μ J x ∂σ) - (∫ x in A, smooth μ K x ∂σ) ≤
      u * outflow σ K A + v * outflow σ J A := by
  have f := smooth_continuous μ hJ.cont
  have g := smooth_continuous μ hK.cont
  have hf := abs_integral_sub_avg_le hK hA f hu hu'
  have hg := abs_integral_sub_avg_le hJ hA g hv hv'
  have hi {a : X → ℝ} (ha : Continuous a) : Integrable a (σ.restrict A) :=
    ha.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmix := hi (avg_continuous σ hK.cont f)
  have heq := funext (commute hF hK hJ μ)
  rw [integral_sub (hi f) hmix] at hf
  rw [← heq, integral_sub (hi g) hmix] at hg
  linarith only [(abs_le.mp hf).2, (abs_le.mp hg).1]

end ShellFlow

end

section

open MeasureTheory

namespace ShellFlow

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {σ μ : Measure X} [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
  {K : ℝ → ℝ} {r b : ℝ} {E : Set X}

/-- The neighborhood captures the whole smoothed mass from each point of the set. -/
theorem capture (hK : Profile σ K r) (hE : MeasurableSet E) (hb : r < b) :
    μ.real E ≤ ∫ x in grow E b, smooth μ K x ∂σ := by
  let W (x y : X) := K (dist x y)
  let g (y : X) := ∫ x in grow E b, W x y ∂σ
  have hc : Continuous (Function.uncurry W) := hK.cont.comp continuous_dist
  have hi : Integrable (Function.uncurry W) ((σ.restrict (grow E b)).prod μ) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg : Integrable g μ := hi.integral_prod_right
  have hg0 (y : X) : 0 ≤ g y := integral_nonneg fun x ↦ hK.nonneg (dist x y)
  have hg1 (y : X) (hy : y ∈ E) : g y = 1 := by
    calc
      g y = ∫ x, W x y ∂σ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        exact hK.vanish x y (hb.trans_le (le_of_not_gt fun h ↦ hx ⟨y, hy, h⟩))
      _ = 1 := by simpa only [W, dist_comm y] using hK.norm y
  calc
    μ.real E = ∫ _ in E, (1 : ℝ) ∂μ := setIntegral_one_eq_measureReal.symm
    _ = ∫ y in E, g y ∂μ := setIntegral_congr_fun hE fun y hy ↦ (hg1 y hy).symm
    _ ≤ ∫ y, g y ∂μ := setIntegral_le_integral hg (Filter.Eventually.of_forall hg0)
    _ = ∫ x in grow E b, smooth μ K x ∂σ := (integral_integral_swap hi).symm

end ShellFlow

end

/-! Pass from the constant profile to the last scale by summing directed flows. -/

noncomputable section

open Set MeasureTheory

namespace ShellFlow

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] {σ μ : Measure X} {ν : Measure Ω}
  [IsProbabilityMeasure σ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {F : Ω → X → X} {b : ℝ} {E : Set X}

variable [CompactSpace X] {m : ℕ} {K : ℕ → ℝ → ℝ} {r u v : ℕ → ℝ}

/-- A flow form independent of any path or regularity of the boundary. -/
theorem by_outflow (hF : Motion σ ν F)
    (hK : ∀ i ≤ m, Profile σ (K i) (r i))
    (h0 : ∀ x y : X, K 0 (dist x y) = 1)
    (hu : ∀ i < m, 0 ≤ u i) (hv : ∀ i < m, 0 ≤ v i)
    (hu' : ∀ i < m, ∀ x y, dist x y ≤ r i →
      |smooth μ (K (i+1)) x - smooth μ (K (i+1)) y| ≤ u i)
    (hv' : ∀ i < m, ∀ x y, dist x y ≤ r (i+1) →
      |smooth μ (K i) x - smooth μ (K i) y| ≤ v i)
    (hE : MeasurableSet E) (hb : r m < b) :
    μ.real E ≤ σ.real (grow E b) +
      ∑ i ∈ Finset.range m, (u i * outflow σ (K i) (grow E b) +
        v i * outflow σ (K (i+1)) (grow E b)) := by
  let A := grow E b
  let T (i : ℕ) := ∫ x in A, smooth μ (K i) x ∂σ
  have start : T 0 = σ.real A := by
    simp [T, smooth, h0]
  have advance : T m - T 0 ≤ ∑ i ∈ Finset.range m,
      (u i * outflow σ (K i) A + v i * outflow σ (K (i+1)) A) := by
    rw [← Finset.sum_range_sub T m]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have him := Finset.mem_range.mp hi
    exact increment hF (hK i him.le) (hK (i+1) him) (grow_open E b).measurableSet
      (hu i him) (hv i him) (hu' i him) (hv' i him)
  rw [start] at advance
  exact (capture (hK m le_rfl) hE hb).trans (sub_le_iff_le_add'.mp advance)

end ShellFlow

end

/-! An arbitrary positive sample, including a singular law, costs mass only
in the selected outer collar. Neither the scale order nor their spacing matters. -/

noncomputable section

open Set MeasureTheory

namespace ShellFlow

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] {σ μ : Measure X} {ν : Measure Ω}
  [IsProbabilityMeasure σ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {F : Ω → X → X} {L b s : ℝ} {E : Set X}

variable [CompactSpace X] {m : ℕ} {K : ℕ → ℝ → ℝ} {r u v : ℕ → ℝ}

/-- The radial smoothing estimate with independent inner and outer widths. -/
theorem radial_shell (hp : ShortPaths X L) (hL : 1 ≤ L) (hF : Motion σ ν F)
    (hK : ∀ i ≤ m, Profile σ (K i) (r i))
    (h0 : ∀ x y : X, K 0 (dist x y) = 1)
    (hu : ∀ i < m, 0 ≤ u i) (hv : ∀ i < m, 0 ≤ v i)
    (hu' : ∀ i < m, ∀ x y, dist x y ≤ r i →
      |smooth μ (K (i+1)) x - smooth μ (K (i+1)) y| ≤ u i)
    (hv' : ∀ i < m, ∀ x y, dist x y ≤ r (i+1) →
      |smooth μ (K i) x - smooth μ (K i) y| ≤ v i)
    (hE : MeasurableSet E) (hb : r m < b) (hs : 0 < s) :
    μ.real E ≤ σ.real (grow E b) +
      (∑ i ∈ Finset.range m, (u i * cost L (r i) s + v i * cost L (r (i+1)) s)) *
        (σ.real (grow E (b+s)) - σ.real (grow E b)) := by
  let δ := σ.real (grow E (b+s)) - σ.real (grow E b)
  have limit (i : ℕ) (hi : i ≤ m) : outflow σ (K i) (grow E b) ≤ cost L (r i) s * δ := by
    have hc : 0 ≤ cost L (r i) s := le_trans zero_le_one (le_max_left _ _)
    exact outflow_le hF (hK i hi) (grow_open E b).measurableSet
      (mul_nonneg hc (volume_growth σ E b hs.le)) (exit_bound hp hL hF E b hs)
  refine (by_outflow hF hK h0 hu hv hu' hv' hE hb).trans (add_le_add le_rfl ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have him := Finset.mem_range.mp hi
  rw [add_mul, mul_assoc, mul_assoc (v i)]
  exact add_le_add (mul_le_mul_of_nonneg_left (limit i him.le) (hu i him))
    (mul_le_mul_of_nonneg_left (limit (i+1) him) (hv i him))

end ShellFlow

end

theorem Conjectures.EdgePublic.GeoRadialShellTransport :
  (by
  classical
  exact ∀ {X Ω : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      [MeasurableSpace Ω] (σ μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure σ] [MeasureTheory.IsProbabilityMeasure μ]
      [MeasureTheory.IsProbabilityMeasure ν] (L : ℝ) (F : Ω → X → X) (m : ℕ)
      (r u v : ℕ → ℝ) (K : ℕ → ℝ → ℝ),
    1 ≤ L →
    (∀ x y : X, ∃ p : ℝ → X, p 0 = x ∧ p 1 = y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
        dist (p t) (p w) ≤ L * dist x y * |t - w|) →
    Measurable (fun z : Ω × X ↦ F z.1 z.2) →
    (∀ ω x y, dist (F ω x) (F ω y) = dist x y) →
    (∀ ω, MeasureTheory.MeasurePreserving (F ω) σ σ) →
    (∀ x, MeasureTheory.MeasurePreserving (fun ω ↦ F ω x) ν σ) →
    (∀ x y, ∃ ω, F ω x = y ∧ F ω y = x) →
    (∀ i ≤ m, 0 < r i ∧ Continuous (K i) ∧ (∀ t, 0 ≤ K i t) ∧
      (∀ x y : X, r i < dist x y → K i (dist x y) = 0) ∧
      ∀ x : X, MeasureTheory.integral σ (fun y ↦ K i (dist x y)) = 1) →
    (∀ x y : X, K 0 (dist x y) = 1) →
    let f := fun (i : ℕ) (x : X) ↦ MeasureTheory.integral μ (fun y ↦ K i (dist x y))
    (∀ i < m, 0 ≤ u i) → (∀ i < m, 0 ≤ v i) →
    (∀ i < m, ∀ x y, dist x y ≤ r i → |f (i+1) x - f (i+1) y| ≤ u i) →
    (∀ i < m, ∀ x y, dist x y ≤ r (i+1) → |f i x - f i y| ≤ v i) →
    ∀ (E : Set X) (b s : ℝ), MeasurableSet E → r m < b → 0 < s →
    let U := fun t : ℝ ↦ {x | ∃ y ∈ E, dist x y < t}
    let H := fun i ↦ max 1 (L * r i / (2*s))
    μ.real E ≤ σ.real (U b) +
      (∑ i ∈ Finset.range m, (u i * H i + v i * H (i+1))) *
        (σ.real (U (b+s)) - σ.real (U b))) := by
  intro X Ω _ _ _ _ _ σ μ ν _ _ _ L F m r u v K hL hp hj hd hi hf hw hk h0
    f hu hv hu' hv' E b s hE hb hs
  have hF : ShellFlow.Motion σ ν F := ⟨hj, hd, hi, hf, hw⟩
  have hK : ∀ i ≤ m, ShellFlow.Profile σ (K i) (r i) := by
    intro i him
    obtain ⟨hpos, hcont, hnn, hrad, hnorm⟩ := hk i him
    exact ⟨hpos, hcont, hnn, hrad, hnorm⟩
  exact ShellFlow.radial_shell (μ := μ) (u := u) (v := v)
    hp hL hF hK h0 hu hv hu' hv' hE hb hs
