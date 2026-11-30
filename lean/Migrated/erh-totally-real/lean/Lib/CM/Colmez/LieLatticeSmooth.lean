import Lib.CM.Colmez.LieLatticeCover

/-!
# The Lie lattice of a smooth group scheme is a full lattice

Let `A` be a commutative group scheme over `Spec 𝓞 K`, smooth of relative dimension `n`.

* `exists_isChartCover`: there is a finite cover of `Spec 𝓞 K` by charts of `A` at the zero
  section (`IsChartCover`). At each prime `𝔭` a chart exists over the local ring
  (`New.exists_isLieChart`); the zero section lies in its domain over a basic open `D(g) ∋ 𝔭`;
  finitely many of the `D(g)` cover `Spec 𝓞 K`.
* `lieLattice_fg`, `card_eq_of_isFrame_lieLattice_of_smooth`: the Lie lattice of `A` in a chart
  at the origin of the generic fibre is finitely generated, and each of its frames has as many
  vectors as the chart has coordinates.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField IsLocalRing

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A]

/-- The zero section of `A`. -/
abbrev zeroSection (A : Over (Spec (of (𝓞 K)))) [AddObj A] : Spec (of (𝓞 K)) ⟶ A.left :=
  (0 : Over.mk (𝟙 (Spec (of (𝓞 K)))) ⟶ A).left

omit [NumberField K] in
lemma comp_zeroSection {X : Scheme} (s : X ⟶ Spec (of (𝓞 K))) :
    s ≫ zeroSection A = (0 : Over.mk s ⟶ A).left :=
  comp_zero_left (A := A) s (Category.comp_id s)

/-- **A chart at a prime.** For a prime `x` of `𝓞 K` there are `g ∉ x`, an algebra map
`ρ : 𝓞 K[1/g] → K` and a chart `w` of `A` at the origin of the generic fibre, such that the zero
section over `𝓞 K[1/g]` lies in the domain of `w`. -/
lemma exists_chart_at_prime {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    (x : PrimeSpectrum (𝓞 K)) :
    ∃ (g : 𝓞 K) (ρ : Localization.Away g →+* K) (W : A.left.Opens) (w : Fin n → Γ(A.left, W))
      (m' : O → Matrix (Fin n) (Fin n) (of K)), g ∉ x.asIdeal ∧
      ρ.comp (algebraMap (𝓞 K) (Localization.Away g)) = algebraMap (𝓞 K) K ∧
      IsLieChart A (genericBase K) W w m' ∧
      LandsIn (0 : Over.mk (algDualBase K (Localization.Away g)) ⟶ A).left W := by
  -- the chart over the local ring at `x`
  let B : CommRingCat := of (Localization.AtPrime x.asIdeal)
  let s : Spec B ⟶ Spec (of (𝓞 K)) :=
    Spec.map (ofHom (algebraMap (𝓞 K) (Localization.AtPrime x.asIdeal)))
  obtain ⟨W, w, mB, hW⟩ := exists_isLieChart (O := O) hsm s
  -- the generic point factors through the local ring
  have h_units (y : x.asIdeal.primeCompl) : IsUnit (algebraMap (𝓞 K) K y) := by
    refine IsUnit.mk0 _ fun h0 ↦ y.2 ?_
    have : (y : 𝓞 K) = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by rw [h0, map_zero])
    rw [this]
    exact zero_mem _
  let φK : B ⟶ of K := ofHom (IsLocalization.lift (M := x.asIdeal.primeCompl) h_units)
  have hφK : Spec.map φK ≫ s = genericBase K := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.lift_comp]
  have h_gen := hW hφK
  -- the zero section at `x` lies in `W`
  have h_loc : LandsIn (0 : Over.mk s ⟶ A).left W :=
    (hW (φ := 𝟙 B) (by rw [Spec.map_id, Category.id_comp])).zero_landsIn
      (φ := 𝟙 B) (by rw [Spec.map_id, Category.id_comp])
  rw [← comp_zeroSection] at h_loc
  have h_x : s (closedPoint B) ∈ zeroSection A ⁻¹ᵁ W := landsIn_iff_mem.1 h_loc
  have h_sx : s (closedPoint B) = x := by
    refine PrimeSpectrum.ext ?_
    exact IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime x.asIdeal) x.asIdeal
  rw [h_sx] at h_x
  -- a basic open neighbourhood of `x` in the preimage of `W`
  obtain ⟨_, ⟨g, rfl⟩, hxg, hgU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      h_x (zeroSection A ⁻¹ᵁ W).isOpen
  have hg : g ∉ x.asIdeal := hxg
  have hgK : IsUnit (algebraMap (𝓞 K) K g) := by
    refine IsUnit.mk0 _ fun h0 ↦ hg ?_
    have : g = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by rw [h0, map_zero])
    rw [this]
    exact zero_mem _
  refine ⟨g, IsLocalization.Away.lift g hgK, W, w, _, hg, IsLocalization.Away.lift_comp g hgK,
    h_gen, ?_⟩
  -- the zero section over `𝓞 K[1/g][ε]` lies in `W`
  rw [← comp_zeroSection]
  intro q _
  refine hgU ?_
  change g ∉ ((algDualBase K (Localization.Away g)) q).asIdeal
  intro hq
  have h_eq : algDualBase K (Localization.Away g) =
      Spec.map (ofHom ((dualMap (algebraMap (𝓞 K) (Localization.Away g))).comp
        (inlHom (𝓞 K) (𝓞 K)))) := by
    rw [algDualBase, intDualBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [h_eq] at hq
  have hq' : (dualMap (algebraMap (𝓞 K) (Localization.Away g))).comp (inlHom (𝓞 K) (𝓞 K)) g ∈
      q.asIdeal := hq
  have h_val : (dualMap (algebraMap (𝓞 K) (Localization.Away g))).comp (inlHom (𝓞 K) (𝓞 K)) g =
      inl (algebraMap (𝓞 K) (Localization.Away g) g) := by
    change dualMap (algebraMap (𝓞 K) (Localization.Away g)) (inl g) = _
    ext <;> simp [dualMap]
  rw [h_val] at hq'
  have h_unit : IsUnit ((inl (algebraMap (𝓞 K) (Localization.Away g) g) :
      TrivSqZeroExt (Localization.Away g) (Localization.Away g))) :=
    isUnit_inl_iff.2 (IsLocalization.Away.algebraMap_isUnit g)
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq' h_unit)

/-- **A finite cover of `Spec 𝓞 K` by charts of `A` at the zero section exists**, for `A`
smooth of relative dimension `n`. -/
theorem exists_isChartCover {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom) :
    ∃ (J : Type) (_ : Finite J) (g : J → 𝓞 K) (ρ : ∀ j, Localization.Away (g j) →+* K)
      (W : J → A.left.Opens) (w : ∀ j, Fin n → Γ(A.left, W j))
      (m' : ∀ _ : J, O → Matrix (Fin n) (Fin n) (of K)),
      IsChartCover A g (fun j ↦ Localization.Away (g j)) ρ W w m' := by
  choose g ρ W w m' hg hρ hw h0 using exists_chart_at_prime (O := O) hsm
  -- the `g x` generate the unit ideal
  have h_span : Ideal.span (Set.range g) = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    exact hg ⟨M, hM.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  -- a finite subfamily does
  obtain ⟨T, hT, h1⟩ := Submodule.mem_span_finite_of_mem_span
    ((Ideal.eq_top_iff_one _).1 h_span)
  choose x hx using fun r : T ↦ hT r.2
  refine ⟨T, inferInstance, fun r ↦ g (x r), fun r ↦ ρ (x r), fun r ↦ W (x r), fun r ↦ w (x r),
    fun r ↦ m' (x r), ?_, fun r ↦ hρ (x r), fun r ↦ hw (x r), fun r ↦ h0 (x r)⟩
  rw [Ideal.eq_top_iff_one]
  refine Ideal.span_mono ?_ h1
  intro r hr
  exact ⟨⟨r, hr⟩, hx ⟨r, hr⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {m : O → Matrix ι ι (of K)}

/-- **The Lie lattice of a smooth commutative group scheme over `Spec 𝓞 K` is finitely
generated.** -/
theorem lieLattice_fg {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    (hz : IsLieChart A (genericBase K) V z m) : (lieLattice A z).FG := by
  obtain ⟨J, _, g, ρ, W, w, m', hc⟩ := exists_isChartCover (O := O) hsm
  exact lieLattice_fg_of_isChartCover hc hz

/-- **The Lie lattice of a smooth commutative group scheme over `Spec 𝓞 K` has full rank**:
each of its frames has as many vectors as the chart has coordinates. -/
theorem card_eq_of_isFrame_lieLattice_of_smooth {n : ℕ}
    (hsm : SmoothOfRelativeDimension n A.hom) (hz : IsLieChart A (genericBase K) V z m) {r : ℕ}
    (v : Fin r → ι → K) (hv : IsFrame K (lieLattice A z) v) : r = Fintype.card ι := by
  obtain ⟨J, _, g, ρ, W, w, m', hc⟩ := exists_isChartCover (O := O) hsm
  exact card_eq_of_isFrame_lieLattice hc hz v hv

end New.Arakelov
