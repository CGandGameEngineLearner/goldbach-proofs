import Lib.CM.Colmez.IntegralTangentGluing
import Lib.CM.Colmez.FullLattice

/-!
# The Lie lattice from a cover by charts

Let `A` be a commutative group scheme over `Spec 𝓞 K` and `z` a chart at the origin of its
generic fibre. A **chart cover** (`IsChartCover`) is a family of elements `g_j` of `𝓞 K`
generating the unit ideal, localisations `S_j = 𝓞 K[1/g_j]` with their maps `ρ_j` to `K`, and
charts `w_j` at the origin of the generic fibre such that the zero section over `S_j` lies in
the domain of `w_j`. For such a cover:

* a vector `c` of `K^ι` lies in the Lie lattice in the chart `z` if and only if, for every `j`,
  its image under the change of chart to `w_j` has coordinates in `S_j`
  (`mem_lieLattice_iff_of_isChartCover`): tangent vectors over `S_j` are the coordinate vectors
  in the chart `w_j`, and tangent vectors over the `S_j` glue
  (`exists_isIntegralTangent_of_local`);
* if the cover is finite, the Lie lattice is finitely generated and each of its frames has `#ι`
  vectors (`lieLattice_fg_of_isChartCover`, `card_eq_of_isFrame_lieLattice`): with `d` clearing
  the denominators of the matrices of the changes of chart and of their inverses,
  `d 𝓞^ι ⊆ L ⊆ d⁻¹ 𝓞^ι`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] (A : Over (Spec (of (𝓞 K)))) [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A]
  {J : Type} (g : J → 𝓞 K) (S : J → Type) [∀ j, CommRing (S j)] [∀ j, Algebra (𝓞 K) (S j)]
  (ρ : ∀ j, S j →+* K) {κ : J → Type} [∀ j, Fintype (κ j)] (W : J → A.left.Opens)
  (w : ∀ j, κ j → Γ(A.left, W j)) (m' : ∀ j, O → Matrix (κ j) (κ j) (of K))

/-- The dual numbers over an `𝓞 K`-algebra `C`, as a scheme over `Spec 𝓞 K`. -/
abbrev algDualBase (K : Type) [Field K] [NumberField K] (C : Type) [CommRing C]
    [Algebra (𝓞 K) C] : Spec (of (TrivSqZeroExt C C)) ⟶ Spec (of (𝓞 K)) :=
  Spec.map (ofHom (dualMap (algebraMap (𝓞 K) C))) ≫ intDualBase K

/-- **A cover of `Spec 𝓞 K` by charts of `A` at the zero section**: the `g_j` generate the unit
ideal, `ρ_j : S_j → K` is the inclusion of the localisation `S_j = 𝓞 K[1/g_j]`, `w_j` is a
chart at the origin of the generic fibre, and the zero section over `S_j` lies in its
domain. -/
structure IsChartCover : Prop where
  /-- The `g_j` generate the unit ideal. -/
  span_eq_top : Ideal.span (Set.range g) = ⊤
  /-- `ρ_j` is a homomorphism of `𝓞 K`-algebras. -/
  comp_algebraMap : ∀ j, (ρ j).comp (algebraMap (𝓞 K) (S j)) = algebraMap (𝓞 K) K
  /-- `w_j` is a chart at the origin of the generic fibre. -/
  isLieChart : ∀ j, IsLieChart A (genericBase K) (W j) (w j) (m' j)
  /-- The zero section over `S_j` lies in the domain of `w_j`. -/
  zero_landsIn : ∀ j, LandsIn (0 : Over.mk (algDualBase K (S j)) ⟶ A).left (W j)

variable {A g S ρ W w m'} [∀ j, IsLocalization.Away (g j) (S j)]
  {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}

omit [∀ j, IsLocalization.Away (g j) (S j)] in
lemma IsChartCover.algDualBase_comp (hc : IsChartCover A g S ρ W w m') (j : J) :
    Spec.map (ofHom (dualMap (ρ j))) ≫ algDualBase K (S j) = genDualBase K := by
  rw [algDualBase, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← dualMap_comp,
    hc.comp_algebraMap j]
  rfl

/-- **The Lie lattice through a cover by charts**: `c` lies in the Lie lattice in the chart `z`
if and only if, for every `j`, the coordinates in the chart `w_j` of the tangent vector with
coordinates `c` lie in `S_j`. -/
theorem mem_lieLattice_iff_of_isChartCover (hc : IsChartCover A g S ρ W w m')
    (hz : IsLieChart A (genericBase K) V z m) {c : ι → K} :
    c ∈ lieLattice A z ↔
      ∀ j k, chartChange (w j) hz (genDualBase_eq K) c k ∈ Set.range (ρ j) := by
  rw [mem_lieLattice_iff A z hz]
  constructor
  · rintro ⟨y, hy, rfl⟩ j k
    -- the restriction of `y` to `S_j[ε]` and its coordinates in the chart `w_j`
    have hyj : IsInfinitesimal (dualFst (S j))
        (dualRestrict (algebraMap (𝓞 K) (S j)) (rfl : _ = algDualBase K (S j)) y) :=
      isInfinitesimal_dualRestrict _ _ hy
    have h_gen : genericTangent A y = dualRestrict (ρ j) (hc.algDualBase_comp j)
        (dualRestrict (algebraMap (𝓞 K) (S j)) (rfl : _ = algDualBase K (S j)) y) := by
      have h1 : Spec.map (ofHom (dualMap ((ρ j).comp (algebraMap (𝓞 K) (S j))))) ≫
          intDualBase K = genDualBase K := by
        rw [hc.comp_algebraMap j]
        rfl
      rw [dualRestrict_dualRestrict _ _ rfl (hc.algDualBase_comp j) h1]
      exact dualRestrict_eq_of_eq (hc.comp_algebraMap j).symm rfl h1 y
    have h_coords := congrFun (tangentCoords_dualRestrict (z := w j) (ρ j)
      (hc.algDualBase_comp j) (hc.zero_landsIn j) hyj) k
    rw [← lieCoords_eq_chartChange (w j) hz hy]
    refine ⟨(tangentCoords (w j)
      (dualRestrict (algebraMap (𝓞 K) (S j)) (rfl : _ = algDualBase K (S j)) y) k).snd, ?_⟩
    simp only [lieCoords]
    rw [h_gen, h_coords, Function.comp_apply, snd_dualMap]
  · intro h
    choose d hd using h
    -- the tangent vector over `K` and the tangent vectors over the `S_j`
    let τ : Over.mk (genDualBase K) ⟶ A := tangentOf hz (genDualBase_eq K) c
    have hex (j : J) := IsEtaleChart.existsUnique_tangentCoords_eq (hc.isLieChart j).isEtaleChart
      (hc.zero_landsIn j) (isSqZeroExt_fstHom (R := S j) (M := S j))
      (fun k ↦ (inr (d j k) : TrivSqZeroExt (S j) (S j))) (fun k ↦ fst_inr (S j) (d j k))
    choose y hy using fun j ↦ (hex j).exists
    have hyτ (j : J) (h : Spec.map (ofHom (dualMap (ρ j))) ≫ algDualBase K (S j) =
        genDualBase K) : dualRestrict (ρ j) h (y j) = τ := by
      refine (existsUnique_tangent (hc.isLieChart j) (genDualBase_eq K)
        (chartChange (w j) hz (genDualBase_eq K) c)).unique
        ⟨isInfinitesimal_dualRestrict _ _ (hy j).1, fun k ↦ ?_⟩
        ⟨isInfinitesimal_tangentOf hz (genDualBase_eq K) c, fun k ↦ rfl⟩
      rw [tangentCoords_dualRestrict (z := w j) (ρ j) h (hc.zero_landsIn j) (hy j).1,
        Function.comp_apply, (hy j).2, snd_dualMap, snd_inr, hd j k]
    obtain ⟨Y, hY, hYτ⟩ := exists_isIntegralTangent_of_local g hc.span_eq_top S ρ
      hc.comp_algebraMap W w (fun j ↦ (hc.isLieChart j).isEtaleChart)
      (fun j ↦ algDualBase K (S j)) (fun _ ↦ rfl) hc.zero_landsIn τ y (fun j ↦ (hy j).1) hyτ
    refine ⟨Y, hY, funext fun i ↦ ?_⟩
    simp only [lieCoords]
    rw [hYτ]
    exact snd_tangentCoords_tangentOf hz (genDualBase_eq K) c i

section Full

variable [Finite J] [DecidableEq ι] [∀ j, DecidableEq (κ j)]

omit [∀ j, IsLocalization.Away (g j) (S j)] in
/-- The common denominator of the matrices of the changes of chart of a finite chart cover and
of their inverses. -/
lemma IsChartCover.exists_denominator (hc : IsChartCover A g S ρ W w m')
    (hz : IsLieChart A (genericBase K) V z m) :
    ∃ d : 𝓞 K, d ≠ 0 ∧
      (∀ j i k, (d : K) * chartChangeEquiv (w j) hz (hc.isLieChart j) (genDualBase_eq K)
        (Pi.single i 1) k ∈ Set.range (algebraMap (𝓞 K) K)) ∧
      ∀ j k i, (d : K) * (chartChangeEquiv (w j) hz (hc.isLieChart j) (genDualBase_eq K)).symm
        (Pi.single k 1) i ∈ Set.range (algebraMap (𝓞 K) K) := by
  obtain ⟨b₁, hb₁⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K))
    (fun p : Σ j : J, ι × κ j ↦ chartChangeEquiv (w p.1) hz (hc.isLieChart p.1)
      (genDualBase_eq K) (Pi.single p.2.1 1) p.2.2)
  obtain ⟨b₂, hb₂⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K))
    (fun p : Σ j : J, κ j × ι ↦ (chartChangeEquiv (w p.1) hz (hc.isLieChart p.1)
      (genDualBase_eq K)).symm (Pi.single p.2.1 1) p.2.2)
  refine ⟨b₁ * b₂, mul_ne_zero (nonZeroDivisors.ne_zero b₁.2) (nonZeroDivisors.ne_zero b₂.2),
    fun j i k ↦ ?_, fun j k i ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hb₁ ⟨j, i, k⟩
    refine ⟨b₂ * a, ?_⟩
    rw [map_mul, ha, Algebra.smul_def]
    simp only [map_mul]
    change _ = algebraMap (𝓞 K) K (b₁ * b₂) * _
    rw [map_mul]
    ring
  · obtain ⟨a, ha⟩ := hb₂ ⟨j, k, i⟩
    refine ⟨b₁ * a, ?_⟩
    rw [map_mul, ha, Algebra.smul_def]
    change _ = algebraMap (𝓞 K) K (b₁ * b₂) * _
    rw [map_mul]
    ring

/-- **Every frame of the Lie lattice has `#ι` vectors**, for a finite cover by charts. -/
theorem card_eq_of_isFrame_lieLattice (hc : IsChartCover A g S ρ W w m')
    (hz : IsLieChart A (genericBase K) V z m) {r : ℕ} (v : Fin r → ι → K)
    (hv : IsFrame K (lieLattice A z) v) : r = Fintype.card ι := by
  obtain ⟨d, hd, hd₁, -⟩ := hc.exists_denominator hz
  refine card_eq_of_isFrame_of_single_mem _ hd (fun i ↦ ?_) v hv
  rw [mem_lieLattice_iff_of_isChartCover hc hz]
  intro j k
  obtain ⟨a, ha⟩ := hd₁ j i k
  have h_lin : chartChange (w j) hz (genDualBase_eq K) (Pi.single i (d : K)) =
      (d : K) • chartChangeEquiv (w j) hz (hc.isLieChart j) (genDualBase_eq K)
        (Pi.single i 1) := by
    rw [← map_smul]
    congr 1
    funext l
    by_cases hl : l = i
    · subst hl
      simp
    · simp [hl]
  refine ⟨algebraMap (𝓞 K) (S j) a, ?_⟩
  rw [h_lin, Pi.smul_apply, smul_eq_mul, ← ha]
  exact congrFun (congrArg DFunLike.coe (hc.comp_algebraMap j)) a

/-- **The Lie lattice is finitely generated**, for a finite cover by charts. -/
theorem lieLattice_fg_of_isChartCover (hc : IsChartCover A g S ρ W w m')
    (hz : IsLieChart A (genericBase K) V z m) : (lieLattice A z).FG := by
  obtain ⟨d, hd, -, hd₂⟩ := hc.exists_denominator hz
  refine fg_of_smul_integral _ hd fun c hc' i ↦ ?_
  have h_mem : (d : K) * c i ∈ LinearMap.range (Algebra.linearMap (𝓞 K) K) := by
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ (Set.range g) hc.span_eq_top _ ?_
    rintro ⟨_, j, rfl⟩
    -- the coordinates of `c` in the chart `w_j` lie in `S_j`
    choose s hs using fun k ↦ (mem_lieLattice_iff_of_isChartCover hc hz).1 hc' j k
    choose a ha using fun k ↦ hd₂ j k i
    let G := chartChangeEquiv (w j) hz (hc.isLieChart j) (genDualBase_eq K)
    have h_c : c = ∑ k, G c k • G.symm (Pi.single k 1) := by
      have h1 : G c = ∑ k, G c k • (Pi.single k 1 : κ j → K) := by
        funext l
        simp [Finset.sum_apply, Pi.single_apply]
      have h2 := congrArg G.symm h1
      rw [LinearEquiv.symm_apply_apply, map_sum] at h2
      simpa only [map_smul] using h2
    have h_ρ : (d : K) * c i = ρ j (∑ k, s k * algebraMap (𝓞 K) (S j) (a k)) := by
      have h_alg (x : 𝓞 K) : ρ j (algebraMap (𝓞 K) (S j) x) = algebraMap (𝓞 K) K x :=
        congrFun (congrArg DFunLike.coe (hc.comp_algebraMap j)) x
      conv_lhs => rw [h_c]
      rw [Finset.sum_apply, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, h_alg, ha k, hs k, Pi.smul_apply, smul_eq_mul]
      change _ = G c k * _
      ring
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (g j)
      (∑ k, s k * algebraMap (𝓞 K) (S j) (a k))
    refine ⟨n, b, ?_⟩
    have h_alg (x : 𝓞 K) : ρ j (algebraMap (𝓞 K) (S j) x) = algebraMap (𝓞 K) K x :=
      congrFun (congrArg DFunLike.coe (hc.comp_algebraMap j)) x
    have := congrArg (ρ j) hb
    rw [map_mul, map_pow, h_alg, h_alg, ← h_ρ] at this
    rw [Algebra.linearMap_apply, ← this, Algebra.smul_def, map_pow]
    ring
  obtain ⟨b, hb⟩ := h_mem
  exact ⟨b, hb⟩

end Full

end New.Arakelov
