import Lib.CM.Colmez.LieLatticeSmooth

/-!
# The Lie lattice of a smooth group scheme at a prime

Let `A` be a commutative group scheme over `Spec 𝓞 K`, smooth of relative dimension `n`, `z` a
chart at the origin of its generic fibre and `Q` a prime of `𝓞 K`.

* `exists_local_chart`: a chart `w` of `A` that is a chart at the origin over **every** algebra
  of the local ring `𝓞 K_Q` (`New.exists_isLieChart`), with matrices over `𝓞 K_Q`, and whose
  domain contains the zero section over `𝓞 K[1/g]` for some `g ∉ Q`.
* `chartChange_mem_range_of_tangent`: if the tangent vector with coordinates `x` in the chart `z`
  is the restriction of a tangent vector over an `𝓞 K`-algebra `R ⊆ K`, its coordinates in a
  chart whose domain contains the zero section over `R` lie in `R`.
* `exists_pow_smul_mem_lieLattice` (spreading out): if the tangent vector with coordinates `x`
  is the restriction of a tangent vector over `𝓞 K[1/g₀]`, then `g₀ ^ N • x` lies in the Lie
  lattice for some `N`.
* `mem_smul_lieLattice_of_coords_mem_maximalIdeal`: for `Q` maximal, an element of the Lie
  lattice whose coordinates in the local chart lie in the maximal ideal of `𝓞 K_Q` lies in
  `Q • lieLattice`. So the reduction of the Lie lattice modulo `Q` injects into the tangent space
  of the fibre at `Q` read in the local chart.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField IsLocalRing

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A]

/-- The local ring of `𝓞 K` at a prime, as a scheme over `Spec 𝓞 K`. -/
abbrev localBase (K : Type) [Field K] [NumberField K] (Q : Ideal (𝓞 K)) [Q.IsPrime] :
    Spec (of (Localization.AtPrime Q)) ⟶ Spec (of (𝓞 K)) :=
  Spec.map (ofHom (algebraMap (𝓞 K) (Localization.AtPrime Q)))

/-- **A chart at a prime, valid over every algebra of the local ring.** -/
lemma exists_local_chart {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom) (Q : Ideal (𝓞 K))
    [Q.IsPrime] :
    ∃ (g : 𝓞 K) (W : A.left.Opens) (w : Fin n → Γ(A.left, W))
      (mB : O → Matrix (Fin n) (Fin n) (of (Localization.AtPrime Q))), g ∉ Q ∧
      (∀ {C : CommRingCat} {t : Spec C ⟶ Spec (of (𝓞 K))} {φ : of (Localization.AtPrime Q) ⟶ C},
        Spec.map φ ≫ localBase K Q = t → IsLieChart A t W w fun a : O ↦ (mB a).map φ) ∧
      LandsIn (0 : Over.mk (algDualBase K (Localization.Away g)) ⟶ A).left W := by
  let x : PrimeSpectrum (𝓞 K) := ⟨Q, inferInstance⟩
  let B : CommRingCat := of (Localization.AtPrime Q)
  obtain ⟨W, w, mB, hW⟩ := exists_isLieChart (O := O) hsm (localBase K Q)
  -- the zero section at `Q` lies in `W`
  have h_loc : LandsIn (0 : Over.mk (localBase K Q) ⟶ A).left W :=
    (hW (φ := 𝟙 B) (by rw [Spec.map_id, Category.id_comp])).zero_landsIn
      (φ := 𝟙 B) (by rw [Spec.map_id, Category.id_comp])
  rw [← comp_zeroSection] at h_loc
  have h_x : (localBase K Q) (closedPoint B) ∈ zeroSection A ⁻¹ᵁ W := landsIn_iff_mem.1 h_loc
  have h_sx : (localBase K Q) (closedPoint B) = x := by
    refine PrimeSpectrum.ext ?_
    exact IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime Q) Q
  rw [h_sx] at h_x
  -- a basic open neighbourhood of `Q` in the preimage of `W`
  obtain ⟨_, ⟨g, rfl⟩, hxg, hgU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      h_x (zeroSection A ⁻¹ᵁ W).isOpen
  have hg : g ∉ Q := hxg
  refine ⟨g, W, w, mB, hg, fun h ↦ hW h, ?_⟩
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

/-! ### Tangent vectors over a subring of `K` -/

section Restriction

variable {R R' : Type} [CommRing R] [Algebra (𝓞 K) R] [CommRing R'] [Algebra (𝓞 K) R']

/-- The dual numbers over `K` over those of an `𝓞 K`-algebra `R` with a map to `K`. -/
lemma algDualBase_comp_of (ρ : R →+* K) (hρ : ρ.comp (algebraMap (𝓞 K) R) = algebraMap (𝓞 K) K) :
    Spec.map (ofHom (dualMap ρ)) ≫ algDualBase K R = genDualBase K := by
  rw [algDualBase, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← dualMap_comp, hρ]
  rfl

/-- The dual numbers of an `𝓞 K`-algebra over those of another. -/
lemma algDualBase_comp_algHom (χ : R →+* R')
    (hχ : χ.comp (algebraMap (𝓞 K) R) = algebraMap (𝓞 K) R') :
    Spec.map (ofHom (dualMap χ)) ≫ algDualBase K R = algDualBase K R' := by
  rw [algDualBase, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← dualMap_comp, hχ]

variable {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {m : O → Matrix ι ι (of K)} {κ : Type} [Fintype κ] {W : A.left.Opens} {w : κ → Γ(A.left, W)}

omit [Fintype κ] in
/-- **Coordinates of a tangent vector over a subring.** If the tangent vector with coordinates `x`
in the chart `z` is the restriction of a tangent vector over `R`, and the zero section over `R`
lies in the domain of `w`, then its coordinates in the chart `w` lie in `R`. -/
lemma chartChange_mem_range_of_tangent (ρ : R →+* K)
    (hρ : ρ.comp (algebraMap (𝓞 K) R) = algebraMap (𝓞 K) K)
    (h0 : LandsIn (0 : Over.mk (algDualBase K R) ⟶ A).left W)
    (hz : IsLieChart A (genericBase K) V z m) {x : ι → K}
    {y : Over.mk (algDualBase K R) ⟶ A} (hy : IsInfinitesimal (dualFst R) y)
    (hyx : dualRestrict ρ (algDualBase_comp_of ρ hρ) y = tangentOf hz (genDualBase_eq K) x)
    (k : κ) : chartChange w hz (genDualBase_eq K) x k ∈ Set.range ρ := by
  refine ⟨(tangentCoords w y k).snd, ?_⟩
  have h := congrFun (tangentCoords_dualRestrict (z := w) ρ (algDualBase_comp_of ρ hρ) h0 hy) k
  simp only [chartChange]
  rw [← hyx, h, Function.comp_apply, snd_dualMap]

/-- The restriction to `K`, through `R`, of an integral tangent vector is the tangent vector
with its coordinates. -/
lemma dualRestrict_eq_tangentOf_of_isIntegralTangent (ρ : R →+* K)
    (hρ : ρ.comp (algebraMap (𝓞 K) R) = algebraMap (𝓞 K) K)
    (hz : IsLieChart A (genericBase K) V z m) {Y : Over.mk (intDualBase K) ⟶ A}
    (hY : IsIntegralTangent A Y) :
    dualRestrict ρ (algDualBase_comp_of ρ hρ)
        (dualRestrict (algebraMap (𝓞 K) R) (rfl : _ = algDualBase K R) Y) =
      tangentOf hz (genDualBase_eq K) (lieCoords A z Y) := by
  have h1 : Spec.map (ofHom (dualMap (ρ.comp (algebraMap (𝓞 K) R)))) ≫ intDualBase K =
      genDualBase K := by
    rw [hρ]
    rfl
  have h2 : genericTangent A Y = tangentOf hz (genDualBase_eq K) (lieCoords A z Y) :=
    eq_tangentOf hz (genDualBase_eq K) hY.isInfinitesimal_genericTangent
  rw [dualRestrict_dualRestrict _ _ rfl (algDualBase_comp_of ρ hρ) h1, ← h2]
  exact (dualRestrict_eq_of_eq hρ.symm rfl h1 Y).symm

end Restriction

/-! ### Spreading out -/

section Spread

variable {J : Type} [Finite J] {g : J → 𝓞 K} {S : J → Type} [∀ j, CommRing (S j)]
  [∀ j, Algebra (𝓞 K) (S j)] [∀ j, IsLocalization.Away (g j) (S j)] {ρ : ∀ j, S j →+* K}
  {κ : J → Type} [∀ j, Fintype (κ j)] {W : J → A.left.Opens}
  {w : ∀ j, κ j → Γ(A.left, W j)} {m' : ∀ j, O → Matrix (κ j) (κ j) (of K)}
  {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}

/-- **Spreading out a tangent vector.** If the tangent vector with coordinates `x` is the
restriction of a tangent vector over `𝓞 K[1/g₀]`, then `g₀ ^ N • x` lies in the Lie lattice for
some `N`. -/
theorem exists_pow_smul_mem_lieLattice (hc : IsChartCover A g S ρ W w m')
    (hz : IsLieChart A (genericBase K) V z m) (g₀ : 𝓞 K) (ρ₀ : Localization.Away g₀ →+* K)
    (hρ₀ : ρ₀.comp (algebraMap (𝓞 K) (Localization.Away g₀)) = algebraMap (𝓞 K) K)
    {x : ι → K} {y₀ : Over.mk (algDualBase K (Localization.Away g₀)) ⟶ A}
    (hy₀ : IsInfinitesimal (dualFst (Localization.Away g₀)) y₀)
    (hy₀x : dualRestrict ρ₀ (algDualBase_comp_of ρ₀ hρ₀) y₀ =
      tangentOf hz (genDualBase_eq K) x) :
    ∃ N : ℕ, (algebraMap (𝓞 K) K (g₀ ^ N)) • x ∈ lieLattice A z := by
  classical
  -- `g₀` and the `g j` are nonzero in `K`
  have hg₀K : algebraMap (𝓞 K) K g₀ ≠ 0 := by
    have h1 : IsUnit (algebraMap (𝓞 K) K g₀) := by
      rw [← hρ₀]
      exact (IsLocalization.Away.algebraMap_isUnit g₀).map ρ₀
    exact h1.ne_zero
  have hgK (j : J) : algebraMap (𝓞 K) K (g j) ≠ 0 := by
    have h1 : IsUnit (algebraMap (𝓞 K) K (g j)) := by
      rw [← hc.comp_algebraMap j]
      exact (IsLocalization.Away.algebraMap_isUnit (g j)).map (ρ j)
    exact h1.ne_zero
  -- for each chart of the cover and each coordinate, a power of `g₀` makes it integral
  have h_key (j : J) (k : κ j) : ∃ N : ℕ, ∀ N', N ≤ N' →
      algebraMap (𝓞 K) K (g₀ ^ N') * chartChange (w j) hz (genDualBase_eq K) x k ∈
        Set.range (ρ j) := by
    have hu : IsUnit (algebraMap (𝓞 K) (Localization.Away (g₀ * g j)) (g₀ * g j)) :=
      IsLocalization.Away.algebraMap_isUnit _
    have hu₀ : IsUnit (algebraMap (𝓞 K) (Localization.Away (g₀ * g j)) g₀) := by
      rw [map_mul] at hu
      exact isUnit_of_mul_isUnit_left hu
    have huj : IsUnit (algebraMap (𝓞 K) (Localization.Away (g₀ * g j)) (g j)) := by
      rw [map_mul] at hu
      exact isUnit_of_mul_isUnit_right hu
    let χ₀ : Localization.Away g₀ →+* Localization.Away (g₀ * g j) :=
      IsLocalization.Away.lift g₀ hu₀
    have hχ₀ : χ₀.comp (algebraMap (𝓞 K) (Localization.Away g₀)) =
        algebraMap (𝓞 K) (Localization.Away (g₀ * g j)) := IsLocalization.Away.lift_comp g₀ hu₀
    let χj : S j →+* Localization.Away (g₀ * g j) := IsLocalization.Away.lift (g j) huj
    have hχj : χj.comp (algebraMap (𝓞 K) (S j)) =
        algebraMap (𝓞 K) (Localization.Away (g₀ * g j)) := IsLocalization.Away.lift_comp (g j) huj
    have huK : IsUnit (algebraMap (𝓞 K) K (g₀ * g j)) := by
      rw [map_mul]
      exact (IsUnit.mk0 _ hg₀K).mul (IsUnit.mk0 _ (hgK j))
    let ρR : Localization.Away (g₀ * g j) →+* K := IsLocalization.Away.lift (g₀ * g j) huK
    have hρR : ρR.comp (algebraMap (𝓞 K) (Localization.Away (g₀ * g j))) = algebraMap (𝓞 K) K :=
      IsLocalization.Away.lift_comp _ huK
    have hρRχ : ρR.comp χ₀ = ρ₀ := by
      refine IsLocalization.ringHom_ext (Submonoid.powers g₀) ?_
      rw [RingHom.comp_assoc, hχ₀, hρR, hρ₀]
    -- the restriction of the tangent vector to `𝓞 K[1/(g₀ g j)]`
    have hyR : IsInfinitesimal (dualFst (Localization.Away (g₀ * g j)))
        (dualRestrict χ₀ (algDualBase_comp_algHom χ₀ hχ₀) y₀) :=
      isInfinitesimal_dualRestrict _ _ hy₀
    have h0R : LandsIn (0 : Over.mk (algDualBase K (Localization.Away (g₀ * g j))) ⟶ A).left
        (W j) :=
      zero_landsIn_of_dualMap χj (algDualBase_comp_algHom χj hχj) (hc.zero_landsIn j)
    have hyRx : dualRestrict ρR (algDualBase_comp_of ρR hρR)
        (dualRestrict χ₀ (algDualBase_comp_algHom χ₀ hχ₀) y₀) =
        tangentOf hz (genDualBase_eq K) x := by
      rw [← hy₀x]
      have h1 : Spec.map (ofHom (dualMap (ρR.comp χ₀))) ≫
          algDualBase K (Localization.Away g₀) = genDualBase K := by
        rw [hρRχ]
        exact algDualBase_comp_of ρ₀ hρ₀
      rw [dualRestrict_dualRestrict _ _ (algDualBase_comp_algHom χ₀ hχ₀)
        (algDualBase_comp_of ρR hρR) h1]
      exact dualRestrict_eq_of_eq hρRχ h1 (algDualBase_comp_of ρ₀ hρ₀) y₀
    obtain ⟨r, hr⟩ := chartChange_mem_range_of_tangent (w := w j) ρR hρR h0R hz hyR hyRx k
    obtain ⟨⟨a, ⟨_, N, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (g₀ * g j)) r
    have hρR' (b : 𝓞 K) : ρR (algebraMap (𝓞 K) (Localization.Away (g₀ * g j)) b) =
        algebraMap (𝓞 K) K b := RingHom.congr_fun hρR b
    have haK : chartChange (w j) hz (genDualBase_eq K) x k *
        (algebraMap (𝓞 K) K g₀ ^ N * algebraMap (𝓞 K) K (g j) ^ N) = algebraMap (𝓞 K) K a := by
      have h := congrArg ρR ha
      rw [map_mul, hr, hρR', hρR', map_pow, map_mul, mul_pow] at h
      exact h
    have hρj (b : 𝓞 K) : ρ j (algebraMap (𝓞 K) (S j) b) = algebraMap (𝓞 K) K b :=
      RingHom.congr_fun (hc.comp_algebraMap j) b
    have h_mk : ρ j (IsLocalization.mk' (S j) a (⟨g j ^ N, N, rfl⟩ : Submonoid.powers (g j))) *
        algebraMap (𝓞 K) K (g j) ^ N = algebraMap (𝓞 K) K a := by
      have h := congrArg (ρ j)
        (IsLocalization.mk'_spec (S j) a (⟨g j ^ N, N, rfl⟩ : Submonoid.powers (g j)))
      rw [map_mul, hρj, hρj, map_pow] at h
      exact h
    refine ⟨N, fun N' hN' ↦ ⟨algebraMap (𝓞 K) (S j) (g₀ ^ (N' - N)) *
      IsLocalization.mk' (S j) a (⟨g j ^ N, N, rfl⟩ : Submonoid.powers (g j)), ?_⟩⟩
    have hgN : algebraMap (𝓞 K) K (g j) ^ N ≠ 0 := pow_ne_zero _ (hgK j)
    rw [map_mul, hρj]
    apply mul_right_cancel₀ hgN
    rw [mul_assoc, h_mk, ← haK, map_pow, map_pow]
    have h_split : algebraMap (𝓞 K) K g₀ ^ N' =
        algebraMap (𝓞 K) K g₀ ^ (N' - N) * algebraMap (𝓞 K) K g₀ ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hN']
    rw [h_split]
    ring
  choose Nf hNf using h_key
  have := Fintype.ofFinite J
  refine ⟨∑ j, ∑ k, Nf j k, ?_⟩
  rw [mem_lieLattice_iff_of_isChartCover hc hz]
  intro j k
  rw [chartChange_smul (w j) hz (hc.isLieChart j) (genDualBase_eq K), Pi.smul_apply, smul_eq_mul]
  exact hNf j k _ ((Finset.single_le_sum (f := fun k ↦ Nf j k) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun j ↦ ∑ k, Nf j k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)))

end Spread

/-! ### The reduction of the Lie lattice in the local chart -/

/-- The inclusion of the local ring of `𝓞 K` at a prime into `K`. -/
def localToField (K : Type) [Field K] [NumberField K] (Q : Ideal (𝓞 K)) [Q.IsPrime] :
    Localization.AtPrime Q →+* K :=
  IsLocalization.lift (M := Q.primeCompl) (g := algebraMap (𝓞 K) K) fun y ↦
    IsUnit.mk0 _ fun h0 ↦ y.2 (by
      have h : (y : 𝓞 K) = 0 :=
        FaithfulSMul.algebraMap_injective (𝓞 K) K (by rw [h0, map_zero])
      rw [h]
      exact zero_mem _)

lemma localToField_comp (Q : Ideal (𝓞 K)) [Q.IsPrime] :
    (localToField K Q).comp (algebraMap (𝓞 K) (Localization.AtPrime Q)) = algebraMap (𝓞 K) K :=
  IsLocalization.lift_comp _

lemma localToField_algebraMap (Q : Ideal (𝓞 K)) [Q.IsPrime] (b : 𝓞 K) :
    localToField K Q (algebraMap (𝓞 K) (Localization.AtPrime Q) b) = algebraMap (𝓞 K) K b :=
  RingHom.congr_fun (localToField_comp Q) b

lemma localToField_injective (Q : Ideal (𝓞 K)) [Q.IsPrime] :
    Function.Injective (localToField K Q) := by
  refine (IsLocalization.lift_injective_iff _).2 fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← localToField_algebraMap Q, ← localToField_algebraMap Q, h]
  · rw [FaithfulSMul.algebraMap_injective (𝓞 K) K h]

/-- The generic point of `Spec 𝓞 K` through the local ring at `Q`. -/
lemma localToField_comp_localBase (Q : Ideal (𝓞 K)) [Q.IsPrime] :
    Spec.map (ofHom (localToField K Q)) ≫ localBase K Q = genericBase K := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, localToField_comp]

section Reduction

variable {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {m : O → Matrix ι ι (of K)} {n : ℕ} {W₀ : A.left.Opens} {w₀ : Fin n → Γ(A.left, W₀)}
  {m₀ : O → Matrix (Fin n) (Fin n) (of K)}

/-- **The reduction of the Lie lattice in the local chart is injective.** Let `w₀` be a chart at
the origin of the generic fibre whose domain contains the zero section over `𝓞 K[1/g₀]`,
`g₀ ∉ Q`. An element of the Lie lattice whose coordinates in the chart `w₀` lie in the maximal
ideal of the local ring at `Q` lies in `Q • lieLattice`. -/
theorem mem_smul_lieLattice_of_coords_mem_maximalIdeal
    (hsm : SmoothOfRelativeDimension n A.hom) (Q : Ideal (𝓞 K)) [hQ : Q.IsMaximal]
    (hz : IsLieChart A (genericBase K) V z m) (hw₀ : IsLieChart A (genericBase K) W₀ w₀ m₀)
    {g₀ : 𝓞 K} (hg₀ : g₀ ∉ Q)
    (h0 : LandsIn (0 : Over.mk (algDualBase K (Localization.Away g₀)) ⟶ A).left W₀)
    {c : ι → K} (hc : c ∈ lieLattice A z) (d : Fin n → Localization.AtPrime Q)
    (hd : ∀ k, localToField K Q (d k) = chartChange w₀ hz (genDualBase_eq K) c k)
    (hdm : ∀ k, d k ∈ maximalIdeal (Localization.AtPrime Q)) :
    c ∈ Q • lieLattice A z := by
  classical
  obtain ⟨J, _, g, ρ, W, w, m', hcov⟩ := exists_isChartCover (O := O) hsm
  -- `𝓞 K[1/g₀]` in `K`
  have hg₀K : IsUnit (algebraMap (𝓞 K) K g₀) := IsUnit.mk0 _ fun h ↦ hg₀ (by
    have h' : g₀ = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by rw [h, map_zero])
    rw [h']
    exact zero_mem _)
  let ρ₀ : Localization.Away g₀ →+* K := IsLocalization.Away.lift g₀ hg₀K
  have hρ₀ : ρ₀.comp (algebraMap (𝓞 K) (Localization.Away g₀)) = algebraMap (𝓞 K) K :=
    IsLocalization.Away.lift_comp g₀ hg₀K
  -- the coordinates are `a k / s k` with `a k ∈ Q`, `s k ∉ Q`
  have h_frac (k : Fin n) : ∃ (a : 𝓞 K) (s : Q.primeCompl), a ∈ Q ∧
      chartChange w₀ hz (genDualBase_eq K) c k * algebraMap (𝓞 K) K s = algebraMap (𝓞 K) K a := by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj Q.primeCompl (d k)
    refine ⟨a, s, ?_, ?_⟩
    · have h_mem : algebraMap (𝓞 K) (Localization.AtPrime Q) a ∈
          maximalIdeal (Localization.AtPrime Q) := by
        rw [← h]
        exact Ideal.mul_mem_right _ _ (hdm k)
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q a).1 h_mem
    · have h' := congrArg (localToField K Q) h
      rw [map_mul, hd k, localToField_algebraMap, localToField_algebraMap] at h'
      exact h'
  choose a s ha has using h_frac
  -- the vectors with coordinates the basis vectors in the chart `w₀`
  let E : (ι → K) ≃ₗ[K] (Fin n → K) := chartChangeEquiv w₀ hz hw₀ (genDualBase_eq K)
  have hE (v : ι → K) : E v = chartChange w₀ hz (genDualBase_eq K) v := rfl
  have h_x (k : Fin n) : ∃ N : ℕ,
      (algebraMap (𝓞 K) K (g₀ ^ N)) • E.symm (Pi.single k 1) ∈ lieLattice A z := by
    obtain ⟨y, hy, hy'⟩ := (IsEtaleChart.existsUnique_tangentCoords_eq hw₀.isEtaleChart h0
      (isSqZeroExt_fstHom (R := Localization.Away g₀) (M := Localization.Away g₀))
      (fun k' ↦ (inr ((Pi.single k 1 : Fin n → Localization.Away g₀) k') :
        TrivSqZeroExt (Localization.Away g₀) (Localization.Away g₀)))
      (fun k' ↦ fst_inr (Localization.Away g₀)
        ((Pi.single k 1 : Fin n → Localization.Away g₀) k'))).exists
    refine exists_pow_smul_mem_lieLattice hcov hz g₀ ρ₀ hρ₀ hy ?_
    refine (existsUnique_tangent hw₀ (genDualBase_eq K)
      (chartChange w₀ hz (genDualBase_eq K) (E.symm (Pi.single k 1)))).unique
      ⟨isInfinitesimal_dualRestrict _ _ hy, fun k' ↦ ?_⟩
      ⟨isInfinitesimal_tangentOf hz (genDualBase_eq K) _, fun _ ↦ rfl⟩
    rw [tangentCoords_dualRestrict (z := w₀) ρ₀ (algDualBase_comp_of ρ₀ hρ₀) h0 hy,
      Function.comp_apply, hy', snd_dualMap, snd_inr, ← hE, E.apply_symm_apply,
      Pi.single_apply, Pi.single_apply]
    split_ifs
    · exact map_one ρ₀
    · exact map_zero ρ₀
  choose N hN using h_x
  have h_x' (k : Fin n) :
      (algebraMap (𝓞 K) K (g₀ ^ ∑ k, N k)) • E.symm (Pi.single k 1) ∈ lieLattice A z := by
    have h1 := Submodule.smul_mem _ (g₀ ^ (∑ k, N k - N k)) (hN k)
    rw [← algebraMap_smul K (g₀ ^ (∑ k, N k - N k)), smul_smul, ← map_mul, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ k))] at h1
    exact h1
  -- clear the denominators
  let a' : Fin n → 𝓞 K := fun k ↦ a k * ∏ k' ∈ Finset.univ.erase k, (s k' : 𝓞 K)
  have ha' (k : Fin n) : a' k ∈ Q := Ideal.mul_mem_right _ _ (ha k)
  have h_coord (k : Fin n) : algebraMap (𝓞 K) K (∏ k', (s k' : 𝓞 K)) *
      chartChange w₀ hz (genDualBase_eq K) c k = algebraMap (𝓞 K) K (a' k) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k' ↦ (s k' : 𝓞 K)) (Finset.mem_univ k), map_mul,
      map_mul, ← has k]
    ring
  have h_sum : (algebraMap (𝓞 K) K (∏ k', (s k' : 𝓞 K))) • c =
      ∑ k, (algebraMap (𝓞 K) K (a' k)) • E.symm (Pi.single k 1) := by
    apply E.injective
    rw [map_smul, map_sum]
    funext k
    rw [Pi.smul_apply, smul_eq_mul, hE, h_coord k, Finset.sum_apply,
      Finset.sum_eq_single k]
    · rw [map_smul, E.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro k' _ hk'
      rw [map_smul, E.apply_symm_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hk'),
        smul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  -- `u • c ∈ Q • lieLattice` for some `u ∉ Q`
  have hu : g₀ ^ (∑ k, N k) * ∏ k', (s k' : 𝓞 K) ∉ Q :=
    Q.primeCompl.mul_mem (Q.primeCompl.pow_mem hg₀ _)
      (Submonoid.prod_mem Q.primeCompl fun k _ ↦ (s k).2)
  have h_uc : (g₀ ^ (∑ k, N k) * ∏ k', (s k' : 𝓞 K)) • c ∈ Q • lieLattice A z := by
    have h_eq : (g₀ ^ (∑ k, N k) * ∏ k', (s k' : 𝓞 K)) • c =
        ∑ k, a' k • ((algebraMap (𝓞 K) K (g₀ ^ ∑ k, N k)) • E.symm (Pi.single k 1)) := by
      rw [← algebraMap_smul K, map_mul, ← smul_smul, h_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← algebraMap_smul K (a' k), smul_comm]
    rw [h_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem_smul (ha' k) (h_x' k)
  obtain ⟨r, q, hq, hrq⟩ := hQ.exists_inv hu
  have h_c : c = r • ((g₀ ^ (∑ k, N k) * ∏ k', (s k' : 𝓞 K)) • c) + q • c := by
    rw [smul_smul, ← add_smul, hrq, one_smul]
  rw [h_c]
  exact Submodule.add_mem _ (Submodule.smul_mem _ r h_uc) (Submodule.smul_mem_smul hq hc)

end Reduction

end New.Arakelov
