import Mathlib

open scoped Pointwise in
set_option maxHeartbeats 900000 in
lemma geom411 : (by
  classical
  exact
    ∀ (G N X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
      [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
      [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
      [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ZeroDimensionalSpace X]
      [MulAction G X] [ContinuousSMul G X]
      (U K : Subgroup G) (p : U →* N) (z : N → X)
      (χ : N →* ℂˣ) (μ : MeasureTheory.Measure N) [MeasureTheory.Measure.IsHaarMeasure μ],
    let B := p '' {u : U | (u : G) ∈ K}
    let UK := {g : G | ∃ u : U, ∃ k : K, g = (u : G) * (k : G)}
    let phase := fun y : N => ((χ y)⁻¹ : ℂˣ).val
    IsClosed (U : Set G) → IsCompact (K : Set G) → IsOpen (K : Set G) →
    Continuous p → Function.Surjective p → Continuous χ →
    Continuous z → Function.Injective z →
    IsLocallyClosed (MulAction.orbit G (z 1)) →
    (∀ u : U, (u : G) • z 1 = z (p u)) →
    (∀ g : G, g • z 1 = z 1 → g ∈ U) →
    (∀ u : U, (u : G) ∈ K → χ (p u) = 1) →
    ∃ D : Set X, IsCompact D ∧ IsOpen D ∧
      (∀ k : K, ∀ x : X, (k : G) • x ∈ D ↔ x ∈ D) ∧
      D ∩ MulAction.orbit G (z 1) = (fun g : G => g • z 1) '' (K : Set G)) := by
  classical
  intro G N X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U K p z χ μ _ B UK phase _ hKc hKo _ _ _ _ _ hl _ _ _
  let O := MulAction.orbit G (z 1)
  let y : O := ⟨z 1, MulAction.mem_orbit_self _⟩
  have : LocallyCompactSpace O := hl.locallyCompactSpace
  have : ContinuousSMul G O := by
    constructor
    apply continuous_induced_rng.mpr
    exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  have hop : IsOpen ((fun g : G => g • y) '' (K : Set G)) :=
    isOpenMap_smul_of_sigmaCompact y _ hKo
  obtain ⟨W,hW,hWe⟩ := isOpen_induced_iff.mp hop
  have hx : z 1 ∈ W := by
    change y ∈ Subtype.val ⁻¹' W
    rw [hWe]
    exact ⟨1,K.one_mem,one_smul _ _⟩
  obtain ⟨T,hT,hxT,hTW⟩ := exists_compact_subset hW hx
  obtain ⟨V,hV,hxV,hVT⟩ := exists_isClopen_mem_of_isOpen isOpen_interior hxT
  have hVc := hT.of_isClosed_subset hV.isClosed (hVT.trans interior_subset)
  let D := (K : Set G) • V
  have hinv (k : G) (hk : k ∈ K) (x : X) (hx : x ∈ D) : k • x ∈ D := by
    obtain ⟨g,hg,w,hw,rfl⟩ := Set.mem_smul.mp hx
    exact Set.mem_smul.mpr ⟨k*g,K.mul_mem hk hg,w,hw,mul_smul _ _ _⟩
  refine ⟨D,hKc.smul_set hVc,hV.isOpen.smul_left,?_,?_⟩
  · intro k x
    exact ⟨fun h => by simpa using hinv _ (K.inv_mem k.property) _ h, hinv _ k.property _⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hxd,hxo⟩
    obtain ⟨k,hk,w,hw,rfl⟩ := Set.mem_smul.mp hxd
    have hwo : w ∈ O := by
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp hxo
      exact MulAction.mem_orbit_iff.mpr ⟨k⁻¹*g,by rw [mul_smul,hg,inv_smul_smul]⟩
    have hwW : (⟨w,hwo⟩ : O) ∈ Subtype.val ⁻¹' W := hTW (interior_subset (hVT hw))
    rw [hWe] at hwW
    obtain ⟨g,hg,he⟩ := hwW
    have hgw : g • z 1 = w := congrArg Subtype.val he
    exact ⟨k*g,K.mul_mem hk hg,by dsimp; rw [mul_smul,hgw]⟩
  · rintro x ⟨k,hk,rfl⟩
    exact ⟨Set.mem_smul.mpr ⟨k,hk,z 1,hxV,rfl⟩,MulAction.mem_orbit_iff.mpr ⟨k,rfl⟩⟩

lemma alg411 :
    ∀ (G N X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
      [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
      [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
      [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ZeroDimensionalSpace X]
      [MulAction G X] [ContinuousSMul G X]
      (U K : Subgroup G) (p : U →* N) (z : N → X)
      (χ : N →* ℂˣ) (μ : MeasureTheory.Measure N) [MeasureTheory.Measure.IsHaarMeasure μ],
    let B := p '' {u : U | (u : G) ∈ K}
    let UK := {g : G | ∃ u : U, ∃ k : K, g = (u : G) * (k : G)}
    let phase := fun y : N => ((χ y)⁻¹ : ℂˣ).val
    IsClosed (U : Set G) → IsCompact (K : Set G) → IsOpen (K : Set G) →
    Continuous p → Function.Surjective p → Continuous χ →
    Continuous z → Function.Injective z →
    IsLocallyClosed (MulAction.orbit G (z 1)) →
    (∀ u : U, (u : G) • z 1 = z (p u)) →
    (∀ g : G, g • z 1 = z 1 → g ∈ U) →
    (∀ u : U, (u : G) ∈ K → χ (p u) = 1) →
    ∀ D : Set X, D ∩ MulAction.orbit G (z 1) = (fun g : G => g • z 1) '' (K : Set G) →
      (∀ (g : G) (y : N), g⁻¹ • z y ∈ D → g ∈ UK) ∧
      (∀ (u : U) (k : K) (y : N), (((u:G)*(k:G))⁻¹ • z y ∈ D ↔ (p u)⁻¹*y ∈ B)) ∧
      (∀ (u : U) (y : N), (p u)⁻¹*y ∈ B → phase y = phase (p u)) := by
  intro G N X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U K p z χ μ _
    B UK phase _ _ _ _ hsur _ _ hz _ hact hstab hχ D hD
  have mem (g : G) : g • z 1 ∈ D ↔ ∃ k : G, k ∈ K ∧ k • z 1 = g • z 1 := by
    have ho : g • z 1 ∈ MulAction.orbit G (z 1) := ⟨g,rfl⟩
    refine (and_iff_left ho).symm.trans ?_
    rw [← Set.mem_inter_iff, hD]
    rfl
  have liftU (v : U) (k : G) (h : k • z 1 = (v:G) • z 1) : k ∈ U := by
    have he : (v:G)⁻¹ * k ∈ U := hstab _ (by rw [mul_smul,h,inv_smul_smul])
    simpa using U.mul_mem v.property he
  refine ⟨?_,?_,?_⟩
  · intro g y h
    obtain ⟨v,rfl⟩ := hsur y
    rw [← hact, ← mul_smul] at h
    obtain ⟨k,hk,he⟩ := (mem _).mp h
    have hg : g*k ∈ U := liftU v _ (by rw [mul_smul, he, mul_smul, smul_inv_smul])
    exact ⟨⟨g*k,hg⟩,⟨k⁻¹,K.inv_mem hk⟩, by change g = g*k*k⁻¹; group⟩
  · intro u k y
    obtain ⟨v,rfl⟩ := hsur y
    have he : ((u:G)*(k:G))⁻¹ • z (p v) = (k:G)⁻¹ • z (p (u⁻¹*v)) := by
      rw [← hact, ← hact, mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, mul_smul]
    rw [he, ← map_inv, ← map_mul]
    constructor
    · intro h
      rw [← hact, ← mul_smul] at h
      obtain ⟨l,hl,he'⟩ := (mem _).mp h
      have ha : ((k:G)*l) • z 1 = ((u⁻¹*v : U):G) • z 1 := by
        rw [mul_smul, he', mul_smul, smul_inv_smul]
      let w : U := ⟨(k:G)*l,liftU _ _ ha⟩
      exact ⟨w,K.mul_mem k.property hl,hz (by rw [← hact, ← hact]; exact ha)⟩
    · rintro ⟨w,hw,he'⟩
      rw [← he', ← hact, ← mul_smul]
      exact (mem _).mpr ⟨_,K.mul_mem (K.inv_mem k.property) hw,rfl⟩
  · rintro u y ⟨w,hw,he⟩
    have hy : y = p u * p w := by rw [he, mul_inv_cancel_left]
    unfold phase
    rw [hy, map_mul, hχ w hw, mul_one]

open Classical MeasureTheory in
lemma int411 {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N]
    [BorelSpace N] (μ : MeasureTheory.Measure N) [MeasureTheory.Measure.IsHaarMeasure μ]
    (B : Set N) (hc : IsCompact B) (ho : IsOpen B) (hp : 0 < (μ B).toReal)
    (f : N → ℂ) (p : N) (z : ℂ)
    (he : ∀ y, f y = if p⁻¹*y ∈ B then ((μ B).toReal : ℂ)⁻¹ * z else 0) :
    MeasureTheory.Integrable f μ ∧ (∫ y, f y ∂μ) = z := by
  let S := (fun y => p⁻¹ * y) ⁻¹' B
  have hm : MeasurableSet S :=
    (measurePreserving_mul_left μ p⁻¹).measurable ho.measurableSet
  have hv : μ S = μ B :=
    (measurePreserving_mul_left μ p⁻¹).measure_preimage ho.measurableSet.nullMeasurableSet
  have hf : f = S.indicator (fun _ => ((μ B).toReal : ℂ)⁻¹ * z) := by
    funext y
    rw [he, Set.indicator_apply]
    simp [S]
  rw [hf]
  constructor
  · exact (integrable_indicator_iff hm).mpr
      (integrableOn_const (by rw [hv]; exact hc.measure_lt_top.ne))
  · have hn : ((μ B).toReal : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [integral_indicator hm, setIntegral_const, Measure.real, hv,
      Complex.real_smul, mul_inv_cancel_left₀ hn]

open MeasureTheory
set_option maxHeartbeats 1400000 in

theorem Conjectures.LanglandsBridges.V4SpRamifiedFrameSchwartzLift : (by
  classical
  exact
    ∀ (G N X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
      [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
      [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
      [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ZeroDimensionalSpace X]
      [MulAction G X] [ContinuousSMul G X]
      (U K : Subgroup G) (p : U →* N) (z : N → X)
      (χ : N →* ℂˣ) (μ : MeasureTheory.Measure N) [MeasureTheory.Measure.IsHaarMeasure μ],
    let B := p '' {u : U | (u : G) ∈ K}
    let UK := {g : G | ∃ u : U, ∃ k : K, g = (u : G) * (k : G)}
    let phase := fun y : N => ((χ y)⁻¹ : ℂˣ).val
    IsClosed (U : Set G) → IsCompact (K : Set G) → IsOpen (K : Set G) →
    Continuous p → Function.Surjective p → Continuous χ →
    Continuous z → Function.Injective z →
    IsLocallyClosed (MulAction.orbit G (z 1)) →
    (∀ u : U, (u : G) • z 1 = z (p u)) →
    (∀ g : G, g • z 1 = z 1 → g ∈ U) →
    (∀ u : U, (u : G) ∈ K → χ (p u) = 1) →
    IsCompact B ∧ IsOpen B ∧ 0 < (μ B).toReal ∧
    ∃ D : Set X, IsCompact D ∧ IsOpen D ∧
      (∀ k : K, ∀ x : X, (k : G) • x ∈ D ↔ x ∈ D) ∧
      D ∩ MulAction.orbit G (z 1) = (fun g : G => g • z 1) '' (K : Set G) ∧
      let φ := D.indicator (fun _ => (((μ B).toReal : ℂ)⁻¹))
      let kernel := fun (g : G) (y : N) => φ (g⁻¹ • z y) * phase y
      let sharp := fun g => ∫ y, kernel g y ∂μ
      IsLocallyConstant φ ∧ HasCompactSupport φ ∧
      (∀ g : G, MeasureTheory.Integrable (kernel g) μ) ∧
      (∀ u : U, ∀ k : K, sharp ((u : G) * (k : G)) = phase (p u)) ∧
      Function.support sharp = UK) := by
  classical
  intro G N X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U K p z χ μ _ B UK phase
    hU hK ho hp hs hχ hz hi hor he hstab htr
  haveI : SigmaCompactSpace U := hU.sigmaCompactSpace
  have hbc : IsCompact B :=
    (hU.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hK).image hp
  have hbo : IsOpen B := p.isOpenMap_of_sigmaCompact hs hp _ (ho.preimage continuous_subtype_val)
  have hbp : 0 < (μ B).toReal := ENNReal.toReal_pos
    (hbo.measure_pos μ ⟨p 1,1,K.one_mem,rfl⟩).ne' hbc.measure_lt_top.ne
  obtain ⟨D,hc,hop,hk,hd⟩ := geom411 G N X U K p z χ μ hU hK ho hp hs hχ hz hi hor he hstab htr
  obtain ⟨h1,h2,h3⟩ := alg411 G N X U K p z χ μ hU hK ho hp hs hχ hz hi hor he hstab htr D hd
  refine ⟨hbc,hbo,hbp,D,hc,hop,hk,hd,?_⟩
  intro φ kernel sharp
  have hiuk (u : U) (k : K) : Integrable (kernel ((u:G)*(k:G))) μ ∧ sharp ((u:G)*(k:G)) = phase (p u) := by
    apply int411 μ B hbc hbo hbp _ (p u)
    intro y
    by_cases hy : (p u)⁻¹*y ∈ B
    · rw [ite_eq_left hy]
      simp only [kernel,φ,Set.indicator_of_mem ((h2 u k y).mpr hy)]
      exact congrArg (((μ B).toReal : ℂ)⁻¹ * ·) (h3 u y hy)
    · rw [ite_eq_right hy]
      simp only [kernel,φ,Set.indicator_of_notMem (mt (h2 u k y).mp hy),zero_mul]
  have hzero (g : G) (hg : g ∉ UK) : kernel g = 0 := by
    funext y
    simp only [kernel,φ,Set.indicator_of_notMem (mt (h1 g y) hg),zero_mul,Pi.zero_apply]
  refine ⟨?_,HasCompactSupport.intro hc (fun x hx => Set.indicator_of_notMem hx _),?_,fun u k => (hiuk u k).2,?_⟩
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    by_cases h : x ∈ D
    · exact ⟨D,hop,h,fun y hy => by simp [φ,h,hy]⟩
    · exact ⟨Dᶜ,hc.isClosed.isOpen_compl,h,fun y hy => by simp [φ,h,show y ∉ D from hy]⟩
  · intro g
    by_cases hg : g ∈ UK
    · obtain ⟨u,k,rfl⟩ := hg
      exact (hiuk u k).1
    · rw [hzero g hg]; exact integrable_zero _ _ _
  · ext g
    rw [Function.mem_support]
    constructor
    · intro h
      by_contra hg
      exact h (by simp [sharp,hzero g hg])
    · rintro ⟨u,k,rfl⟩
      rw [(hiuk u k).2]
      exact Units.ne_zero _
