import New.Derivatives.Vacuum.TraceOneThetaLine

/-! # Theta coordinates of a projective presentation of a signed line -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Variety New.Space New.ThetaTori Filter Topology

namespace ERH.VacuumDescent.AppellHumbertLine.CoverFrame

/-- A linear system on a line with signed frames gives global theta coordinates.
On the chart through a point they are the frame times the regular coordinate ratios. -/
theorem exists_thetaCoords_reading {V : Type} [FinComplexSpace V] {X : Scheme} {ι : Type}
    {e : V → (Spec (CommRingCat.of ℂ) ⟶ X)} {L : LineBundle X ι}
    {Λ : Submodule ℤ V} {H : LatticeForm Λ} {χ : V → ℂ}
    (A : CoverFrame e L) (lin : L.IsLinearSystem) (hol : ∀ z, HolomorphicAt e z)
    (hχ : IsAppellHumbert (L := Λ) H χ)
    (per : ∀ l ∈ Λ, ∀ z, e (z + l) = e z)
    (aut : ∀ l ∈ Λ, ∀ z i, LandsIn (e z) (L.opens i) →
      A.value (z+l) i = factor H χ l z * A.value z i) :
    ∃ θ : V → ι → ℂ, Nonempty (HasThetaCoords Λ e L H χ θ) ∧
      ∀ z i, LandsIn (e z) (L.opens i) → θ z i = A.value z i := by
  classical
  choose J hJ using fun t : Spec (CommRingCat.of ℂ) ⟶ X ↦ L.exists_landsIn t
  let θ (z : V) (j : ι) := A.value z (J (e z)) * L.transition (J (e z)) j _ (e z)
  have eqn (z i j) (hi : LandsIn (e z) (L.opens i)) :
      θ z j = A.value z i * L.transition i j _ (e z) := by
    simp only [θ, (lin.isSection j).2 (J (e z)) i _ _ (hJ _) hi, ← mul_assoc,
      A.transition z _ i (hJ _) hi]
  refine ⟨θ, ⟨⟨lin, hχ, fun j ↦ ⟨?_, ?_⟩, ?_⟩⟩,?_⟩
  · intro z
    let i := J (e z)
    obtain ⟨near, reg⟩ := hol z (lin.isRegularOn_transition i j) (hJ _)
    apply ((A.analytic z i (hJ _)).mul reg).differentiableAt.congr_of_eventuallyEq
    filter_upwards [near] with w hw using eqn w i j hw
  · intro l hl z
    simp only [θ, per l hl z, aut l hl z _ (hJ _), mul_assoc]
    simp only [factor, mul_assoc]
  · intro z
    exact (lin.isHomogeneousCoords_transition (hJ (e z))).smul (A.nonzero z _ (hJ _)).isUnit

  · intro z i hi
    simpa only [L.transition_self i _ _ hi,mul_one] using eqn z i i hi

/-- A linear system on a line with signed frames gives global theta coordinates.
On the chart through a point they are the frame times the regular coordinate ratios. -/
theorem exists_thetaCoords {V : Type} [FinComplexSpace V] {X : Scheme} {ι : Type}
    {e : V → (Spec (CommRingCat.of ℂ) ⟶ X)} {L : LineBundle X ι}
    {Λ : Submodule ℤ V} {H : LatticeForm Λ} {χ : V → ℂ}
    (A : CoverFrame e L) (lin : L.IsLinearSystem) (hol : ∀ z, HolomorphicAt e z)
    (hχ : IsAppellHumbert (L := Λ) H χ)
    (per : ∀ l ∈ Λ, ∀ z, e (z + l) = e z)
    (aut : ∀ l ∈ Λ, ∀ z i, LandsIn (e z) (L.opens i) →
      A.value (z+l) i = factor H χ l z * A.value z i) :
    ∃ θ : V → ι → ℂ, Nonempty (HasThetaCoords Λ e L H χ θ) := by
  obtain ⟨θ,H,_⟩ := A.exists_thetaCoords_reading lin hol hχ per aut
  exact ⟨θ,H⟩

/-- The pullback by multiplication has its exact prescribed characteristic on
the original marked lattice, for any projective system of that Picard class. -/
theorem exists_markedThetaCoords_comparison {O E ι κ : Type} [CommRing O] [ValuativeArc O]
    [Field E] [CMType E] [WeilData E] {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A]
    (U : Uniformisation A (InfinitePlace E × Unit → ℂ)) (lat : U.lattice = realLattice E Unit)
    {L : LineBundle A.left κ} (F : CoverFrame (atGeneric U.expMap) L)
    (aut : ∀ γ ∈ idealLattice E Unit, ∀ z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      F.value (z + realImage γ) i = ahMultiplier γ z * F.value z i)
    {N : LineBundle A.left ι} (lin : N.IsLinearSystem) (q : ℕ)
    (cls : N.picClass = (L.pull (q • 𝟙 A).left).picClass) :
    ∃ (θ : (InfinitePlace E × Unit → ℂ) → ι → ℂ) (χ : (InfinitePlace E × Unit → ℂ) → ℂ)
      (w : κ × ι → PointFn A.left),
      (∀ γ ∈ idealLattice E Unit, χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹) ∧
      Nonempty (HasThetaCoords U.lattice (atGeneric U.expMap) N
        (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ) ∧
      ((L.pull (q • 𝟙 A).left).mul N.inv).IsFrame w ∧
      ∀ z i j, LandsIn (atGeneric U.expMap (q • z)) (L.opens i) → LandsIn (atGeneric U.expMap z) (N.opens j) →
        θ z j = F.value (q • z) i * w (i,j) (.of ℂ) (atGeneric U.expMap z) := by
  let V := InfinitePlace E × Unit → ℂ
  let m : V →L[ℂ] V := q • ContinuousLinearMap.id ℂ V
  let H := fockForm (InfinitePlace E × Unit)
  let χ := canonicalMultiplier H (cmActionFock E Unit (traceOneStarInt E))
  have law : IsAppellHumbert (L := U.lattice) H χ := lat ▸
    isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
  have mq (v : V) : m v = q • v := rfl
  have stable (l : V) (hl : l ∈ U.lattice) : m l ∈ U.lattice := nsmul_mem hl q
  have law' : IsAppellHumbert (L := U.lattice) (pullForm m H) (χ ∘ m) := {
    re_symm := fun v w ↦ by simpa using law.re_symm (m v) (m w)
    norm_eq_one := fun l hl ↦ law.norm_eq_one _ (stable l hl)
    semicharacter := fun l hl l' hl' ↦ by
      simpa [riemannForm_def] using law.semicharacter _ (stable l hl) _ (stable l' hl') }
  have mult (z : V) : atGeneric U.expMap z ≫ (q • 𝟙 A).left = atGeneric U.expMap (m z) := by
    simp only [atGeneric, mq, map_nsmul, ← Over.comp_left, comp_nsmul, Category.comp_id]
  have signed (l : V) (hl : l ∈ U.lattice) (z i) (hi : LandsIn (atGeneric U.expMap z) (L.opens i)) :
      F.value (z + l) i = factor H χ l z * F.value z i := by
    obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp (lat ▸ hl)
    simpa only [factor, χ, H, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit), ahMultiplier]
      using aut γ hγ z i hi
  let G := F.pull (q • 𝟙 A).left m mult
  obtain ⟨w,hw⟩ := LineBundle.picClass_eq_iff.mp cls.symm
  obtain ⟨B,hb,cmp⟩ := G.exists_of_comparison hw U.holomorphicAt
    (fun l : U.lattice ↦ (l : V)) (fun l z ↦ factor (pullForm m H) (χ ∘ m) l.val z)
    (fun l z ↦ U.atGeneric_add_of_mem l l.property z) (by
      intro l z i hi
      change F.value (m (z + ↑l)) i = _ * F.value (m z) i
      rw [map_add, signed _ (stable _ l.property) _ _ (mult z ▸ landsIn_preimage.mp hi)]
      rfl)
  obtain ⟨θ,hθ,reading⟩ := B.exists_thetaCoords_reading lin U.holomorphicAt law' U.atGeneric_add_of_mem
    (fun l hl ↦ hb ⟨l,hl⟩)
  refine ⟨θ,χ ∘ m,w,?_,hθ,hw,?_⟩
  · intro γ _
    have eqn : m (realImage γ) = realImage (q • γ) := (map_nsmul realImageHom q γ).symm
    exact (congrArg χ eqn).trans (canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit) _)
  · intro z i j hi hj
    exact (reading z j hj).trans (cmp z i j (landsIn_preimage.mpr ((mult z).symm ▸ hi)) hj)

/-- The pullback by multiplication has its exact prescribed characteristic on
the original marked lattice, for any projective system of that Picard class. -/
theorem exists_markedThetaCoords {O E ι κ : Type} [CommRing O] [ValuativeArc O]
    [Field E] [CMType E] [WeilData E] {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A]
    (U : Uniformisation A (InfinitePlace E × Unit → ℂ)) (lat : U.lattice = realLattice E Unit)
    {L : LineBundle A.left κ} (F : CoverFrame (atGeneric U.expMap) L)
    (aut : ∀ γ ∈ idealLattice E Unit, ∀ z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      F.value (z + realImage γ) i = ahMultiplier γ z * F.value z i)
    {N : LineBundle A.left ι} (lin : N.IsLinearSystem) (q : ℕ)
    (cls : N.picClass = (L.pull (q • 𝟙 A).left).picClass) :
    ∃ (θ : (InfinitePlace E × Unit → ℂ) → ι → ℂ) (χ : (InfinitePlace E × Unit → ℂ) → ℂ),
      Nonempty (HasThetaCoords U.lattice (atGeneric U.expMap) N
        (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ) ∧
      ∀ γ ∈ idealLattice E Unit, χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹ := by
  obtain ⟨θ,χ,_,h,H,_⟩ := F.exists_markedThetaCoords_comparison U lat aut lin q cls
  exact ⟨θ,χ,H,h⟩

end ERH.VacuumDescent.AppellHumbertLine.CoverFrame

namespace New.HasThetaCoords

variable {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V} {H : LatticeForm Λ}
    {X : Scheme} {J : Type} {N : LineBundle X J} {e : V → (Spec (.of ℂ) ⟶ X)}
    {χ ψ : V → ℂ} {θ η : V → J → ℂ}

/-- A nonzero entry at the origin fixes the scalar of an analytic projective
presentation, even when the characteristic was specified only on the lattice. -/
theorem eq_of_normalizedAt [IsFullRankLattice Λ] (a : HasThetaCoords Λ e N H χ θ)
    (b : HasThetaCoords Λ e N H ψ η) (hol : ∀ z, HolomorphicAt e z)
    (period : ∀ l ∈ Λ, ∀ z, e (z+l) = e z) {i : J} (ha : θ 0 i = 1) (hb : η 0 i = 1) :
    θ = η := by
  obtain ⟨w, hw⟩ := LineBundle.IsIsomorphic.refl N
  obtain ⟨_, _, c, hc⟩ := a.riemannForm_eq_of_isFrame b hw hol period
  obtain ⟨_, _, d, hd⟩ := b.riemannForm_eq_of_isFrame b hw hol period
  have hη : η 0 i ≠ 0 := hb ▸ one_ne_zero
  have hθ : θ 0 i ≠ 0 := ha ▸ one_ne_zero
  have cd : c = d := by
    simpa [ha, hb] using (hc i i 0 hθ hη).symm.trans (hd i i 0 hη hη)
  have hi := ((b.hasFieldCoords 0).landsIn_iff_isUnit i).mpr hη.isUnit
  have hd0 : d ≠ 0 := by
    have hu := (hw.2 (i,i) (.of ℂ) (e 0) (landsIn_inf.mpr ⟨hi,hi⟩)).ne_zero
    simpa [hd i i 0 hη hη, hb] using hu
  funext z j
  by_cases hn : η z j = 0
  · have equiv := ((a.hasFieldCoords z).landsIn_iff_isUnit j).symm.trans
      ((b.hasFieldCoords z).landsIn_iff_isUnit j)
    simpa [hn] using (not_congr equiv).mpr (by simp [hn])
  · have valid := ((b.hasFieldCoords z).landsIn_iff_isUnit j).mpr (Ne.isUnit hn)
    have hθ' := (((a.hasFieldCoords z).landsIn_iff_isUnit j).mp valid).ne_zero
    have eqn := (hc j j z hθ' hn).symm.trans (hd j j z hn hn)
    simp [cd, hn] at eqn
    field_simp [hθ', hn, hd0] at eqn
    exact eqn.symm

/-- Divide each coordinate by the value of an occupied coordinate at zero. -/
theorem normalizedAt (a : HasThetaCoords Λ e N H χ θ) {i : J}
    (hi : LandsIn (e 0) (N.opens i)) :
    HasThetaCoords Λ e N H χ (fun z j ↦ (θ 0 i)⁻¹ * θ z j) where
  isLinearSystem := a.isLinearSystem
  isAppellHumbert := a.isAppellHumbert
  mem_thetaSpace j := (H.thetaSpace χ).smul_mem _ (a.mem_thetaSpace j)
  hasFieldCoords z := (a.hasFieldCoords z).smul
    (inv_ne_zero (((a.hasFieldCoords 0).landsIn_iff_isUnit i).mp hi).ne_zero).isUnit

/-- Fix the coordinate on any chosen chart through zero, preserving all
homogeneous readings and the prescribed multiplier. -/
theorem exists_normalizedAt (a : HasThetaCoords Λ e N H χ θ) {i : J}
    (hi : LandsIn (e 0) (N.opens i)) :
    ∃ η : V → J → ℂ, Nonempty (HasThetaCoords Λ e N H χ η) ∧ η 0 i = 1 :=
  ⟨_, ⟨a.normalizedAt hi⟩, inv_mul_cancel₀ (((a.hasFieldCoords 0).landsIn_iff_isUnit i).mp hi).ne_zero⟩

/-- The fixed Appell–Humbert datum has precisely one reading in the chart
normalization used for the marked étale presentation. -/
theorem existsUnique_normalizedAt [IsFullRankLattice Λ] (a : HasThetaCoords Λ e N H χ θ)
    (hol : ∀ z, HolomorphicAt e z) (period : ∀ l ∈ Λ, ∀ z, e (z+l) = e z)
    {i : J} (hi : LandsIn (e 0) (N.opens i)) :
    ∃! η : V → J → ℂ, Nonempty (HasThetaCoords Λ e N H χ η) ∧ η 0 i = 1 := by
  obtain ⟨η, ⟨b⟩, normalized⟩ := a.exists_normalizedAt hi
  exact ⟨η, ⟨⟨b⟩, normalized⟩, fun _ ⟨⟨b'⟩, one⟩ ↦ b'.eq_of_normalizedAt b hol period one normalized⟩

end New.HasThetaCoords

namespace ERH.VacuumDescent.AppellHumbertLine.CoverFrame

/-- All presentations of the same projective system have the marked
characteristic. A single integral comparison frame gives their normalized
values, allowing the chart at the point to differ from the one at zero. -/
theorem exists_commonMarkedComparison {O E ι κ : Type} [CommRing O] [ValuativeArc O]
    [Field E] [CMType E] [WeilData E] {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A]
    (U : Uniformisation A (InfinitePlace E × Unit → ℂ)) (lat : U.lattice = realLattice E Unit)
    {L : LineBundle A.left κ} (F : CoverFrame (atGeneric U.expMap) L)
    (aut : ∀ γ ∈ idealLattice E Unit, ∀ z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      F.value (z + realImage γ) i = ahMultiplier γ z * F.value z i)
    {N : LineBundle A.left ι} {q : ℕ} (cls : N.picClass = (L.pull (q • 𝟙 A).left).picClass)
    (lin : N.IsLinearSystem) :
    ∃ w : κ × ι → PointFn A.left, ((L.pull (q • 𝟙 A).left).mul N.inv).IsFrame w ∧
      ∀ {θ χ}, HasThetaCoords U.lattice (atGeneric U.expMap) N
        (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ →
      (∀ γ ∈ idealLattice E Unit, χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹) ∧
      ∀ z i j i₀ j₀, LandsIn (atGeneric U.expMap (q • z)) (L.opens i) →
        LandsIn (atGeneric U.expMap z) (N.opens j) →
        LandsIn (atGeneric U.expMap 0) (L.opens i₀) → LandsIn (atGeneric U.expMap 0) (N.opens j₀) →
        (θ 0 j₀)⁻¹ * θ z j = ((F.value 0 i₀)⁻¹ * F.value (q • z) i) *
          ((w (i₀,j₀) (.of ℂ) (atGeneric U.expMap 0))⁻¹ * w (i,j) (.of ℂ) (atGeneric U.expMap z)) := by
  obtain ⟨η,ψ,w,char,⟨G⟩,hw,read⟩ := F.exists_markedThetaCoords_comparison U lat aut lin q cls
  refine ⟨w,hw,?_⟩
  intro θ χ H
  let : IsFullRankLattice U.lattice := lat ▸ inferInstanceAs (IsFullRankLattice (realLattice E Unit))
  refine ⟨?_,?_⟩
  · obtain ⟨w₀, h₀⟩ := LineBundle.IsIsomorphic.refl N
    have agree := (H.riemannForm_eq_of_isFrame G h₀ U.holomorphicAt U.atGeneric_add_of_mem).2.1
    intro γ hγ
    exact (agree _ (lat ▸ mem_realLattice.mpr ⟨γ,hγ,rfl⟩)).trans (char γ hγ)
  · intro z i j i₀ j₀ hzi hzj hi₀ hj₀
    have ha := (((H.hasFieldCoords 0).landsIn_iff_isUnit j₀).mp hj₀).ne_zero
    have hb := (((G.hasFieldCoords 0).landsIn_iff_isUnit j₀).mp hj₀).ne_zero
    have eqn := (H.normalizedAt hj₀).eq_of_normalizedAt (G.normalizedAt hj₀) U.holomorphicAt
      U.atGeneric_add_of_mem (inv_mul_cancel₀ ha) (inv_mul_cancel₀ hb)
    have origin : η 0 j₀ = F.value 0 i₀ * w (i₀,j₀) (.of ℂ) (atGeneric U.expMap 0) := by
      simpa only [smul_zero] using read 0 i₀ j₀ (by simpa only [smul_zero] using hi₀) hj₀
    calc
      _ = (η 0 j₀)⁻¹ * η z j := congrFun (congrFun eqn z) j
      _ = _ := by rw [origin, read z i j hzi hzj, mul_inv_rev]; ring

/-- The germ of any projective theta presentation normalized at an occupied
index is the normalized signed basis after multiplication times the normalized
reading of one integral isomorphism of line bundles. -/
theorem exists_normalizedMarkedComparison {O E ι κ : Type} [CommRing O] [ValuativeArc O]
    [Field E] [CMType E] [WeilData E] {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A]
    (U : Uniformisation A (InfinitePlace E × Unit → ℂ)) (lat : U.lattice = realLattice E Unit)
    {L : LineBundle A.left κ} (F : CoverFrame (atGeneric U.expMap) L)
    (aut : ∀ γ ∈ idealLattice E Unit, ∀ z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      F.value (z + realImage γ) i = ahMultiplier γ z * F.value z i)
    {N : LineBundle A.left ι} {q : ℕ} (cls : N.picClass = (L.pull (q • 𝟙 A).left).picClass)
    {θ : (InfinitePlace E × Unit → ℂ) → ι → ℂ} {χ : (InfinitePlace E × Unit → ℂ) → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ) :
    ∃ w : κ × ι → PointFn A.left, ((L.pull (q • 𝟙 A).left).mul N.inv).IsFrame w ∧
      ∀ i j, LandsIn (atGeneric U.expMap 0) (L.opens i) → LandsIn (atGeneric U.expMap 0) (N.opens j) →
      ∀ z, LandsIn (atGeneric U.expMap (q • z)) (L.opens i) → LandsIn (atGeneric U.expMap z) (N.opens j) →
        (θ 0 j)⁻¹ * θ z j = ((F.value 0 i)⁻¹ * F.value (q • z) i) *
        ((w (i,j) (.of ℂ) (atGeneric U.expMap 0))⁻¹ * w (i,j) (.of ℂ) (atGeneric U.expMap z)) := by
  obtain ⟨w,hw,all⟩ := F.exists_commonMarkedComparison U lat aut cls H.isLinearSystem
  exact ⟨w,hw,fun i j hi hj z hzi hzj ↦ (all H).2 z i j i j hzi hzj hi hj⟩

end ERH.VacuumDescent.AppellHumbertLine.CoverFrame
