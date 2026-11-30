import New.Derivatives.Vacuum.MarkedEtalePresentation
import New.Derivatives.Vacuum.MarkedTorsionPairing
import New.Derivatives.Vacuum.FormalPointEvaluation
import New.Derivatives.Vacuum.TorsionPairingNondegenerate

/-!
# The Weil pairing of two formal torsion points as a value of the integral Rosati unit

Let `A` be an abelian scheme over a valuation ring `O` of `ℂ` with multiplication by `𝓞 E`,
uniformised by `InfinitePlace E × n → ℂ`, with theta coordinates for a line `N` of type `q² B₀`,
and let `M₁` be a matched formal point of `A` whose integral point is the formal point of an étale
chart `z` at the zero section. On the square `M₂ = M₁.square` the Rosati quotient of multiplication
by the prime `p` is the pullback of an integral unit series `W` in the two blocks of formal
parameters (`New.MarkedFrame.torsion_pairing_value`).

This file evaluates `W` at pairs of points of the formal group. If `u`, `v` are lifts of
`p`-torsion points whose sections have the reduction of the zero section, their chart coordinates
`ξu`, `ξv` have norm `< 1` (`New.MarkedFrame.exists_eval_of_reduces_to_zero`), and the value of `W`
at `(ξu, ξv)` is `ιₚ` of the Weil pairing `exp (B (p • u) v - B (p • v) u)`.

## Main definitions and results

* `New.MarkedFrame.ReducesToZero`: the section `exp u` has the reduction of the zero section modulo
  the maximal ideal of the integers of `ℂ_p`.
* `New.MarkedFrame.evalInt_rename`: evaluation of an integral series after renaming its variables.
* `New.MarkedFrame.specMap_comp_atGeneric_square`: a pair of complex points, each a value of the
  formal point of `A`, is a value of the square formal point.
* `New.MarkedFrame.exists_formal_torsion_pairing`: the value of `W` at `(ξu, ξv)` is the Weil
  pairing of `u` and `v`.
* `New.MarkedFrame.exists_formal_torsion_pairing_ne_one`: on the lattice `realLattice E n`, for
  `p` prime to `q`, a formal `p`-torsion point `v` that is not zero has value `≠ 1` against some
  formal `p`-torsion point `u` killed by a CM multiplication `π`.
* `New.MarkedFrame.exists_matchedFormalPoint_of_chart`: the matched formal point of an étale chart
  (`New.MarkedFrame.exists_matchedFormalPoint`), with the properties of its integral point that the
  theorems above take as hypotheses.

## Relation to the literature

Known. The Weil pairing `e_p` of two `p`-torsion points is the constant by which the two
trivialisations of a line pulled back under multiplication by `p` differ; over `ℂ` it is
`exp (B (p • u) v - B (p • v) u)` in terms of the Hermitian form (Mumford, *Abelian varieties*,
§20 and §24). The statement here reads the same constant as a value of an integral unit series on
the formal group; the references are cited from memory and their section numbers are not checked.
-/

noncomputable section

namespace New.MarkedFrame

/-! ### Evaluation and renaming of variables -/

section Evaluation

open MvPowerSeries

variable {Y Z : Type} [Fintype Y] [Fintype Z] {p : ℕ} [Fact p.Prime]

/-- Evaluation of an integral series after renaming its variables along `g` is evaluation at the
point composed with `g`. -/
theorem evalInt_rename (g : Z → Y) (ξ : Y → valRingCp p) (hξ : ∀ y, ‖(ξ y : ℂ_[p])‖ < 1)
    (ξ' : Z → valRingCp p) (hξ' : ∀ y, ‖(ξ' y : ℂ_[p])‖ < 1) (h : ∀ y, ξ' y = ξ (g y))
    (F : MvPowerSeries Z (valRingCp p)) :
    evalInt ξ hξ (rename g F) = evalInt ξ' hξ' F := by
  classical
  apply Subtype.ext
  rw [coe_evalInt, coe_evalInt, ← rename_map, rename_eq_subst]
  have hX : ∀ (t : Z) (a : Y →₀ ℕ),
      ‖coeff a ((MvPowerSeries.X ∘ g : Z → MvPowerSeries Y ℂ_[p]) t)‖ ≤ 1 := by
    intro t a
    rw [Function.comp_apply, coeff_X]
    split_ifs <;> simp
  have hX0 : ∀ t : Z, constantCoeff ((MvPowerSeries.X ∘ g : Z → MvPowerSeries Y ℂ_[p]) t) = 0 :=
    fun t ↦ by simp
  rw [Tate.Evaluation.eval_subst hX hX0 (norm_coeff_map_subtype_le_one F) hξ]
  refine Tate.Evaluation.eval_congr_point (fun y ↦ ?_) _
  rw [Function.comp_apply, Tate.Evaluation.eval_X, h]

end Evaluation

/-! ### Points over `ℂ` and over `ℂ_p` -/

section Points

open CategoryTheory AlgebraicGeometry

/-- A complex point lands in an open as soon as its base change to `ℂ_p` does. -/
theorem landsIn_of_specMap_padicPlace {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : Scheme.{0}}
    {e : Spec (CommRingCat.of ℂ) ⟶ S} {W : S.Opens}
    (h : LandsIn (specMap (ιₚ (p := p)) ≫ e) W) : LandsIn e W := by
  rw [landsIn_iff_mem] at h ⊢
  have h_pt : (specMap (ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p]) =
      IsLocalRing.closedPoint ℂ := by
    apply PrimeSpectrum.ext
    change Ideal.comap (ιₚ (p := p)) (IsLocalRing.maximalIdeal ℂ_[p]) = IsLocalRing.maximalIdeal ℂ
    rw [IsLocalRing.maximalIdeal_eq_bot, IsLocalRing.maximalIdeal_eq_bot]
    exact Ideal.comap_bot_of_injective _ (ιₚ (p := p)).injective
  change e ((specMap (ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p])) ∈ W at h
  rwa [h_pt] at h

end Points

/-! ### The square formal point at a pair of points -/

section Square

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MvPowerSeries

variable {O X Y ι : Type} [CommRing O] [ValuativeArc O] [Fintype X] [Fintype Y] [Finite ι]
  {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] {N : LineBundle A.left ι}
  {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- **A pair of values of the formal point is a value of the square formal point.** If the complex
points of `u` and of `v` are, over `ℂ_p`, the integral point of `M₁` evaluated at `ξu` and at `ξv`,
then the complex point of the pair `(u, v)` on `A ⊗ A` is the integral point of the square
`M₁.square` evaluated at the pair `(ξu, ξv)`. -/
theorem specMap_comp_atGeneric_square (hemb : N.IsProjEmbedding A.hom)
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc₁ : CenteredAtIdentity M₁.complexPoint) (β : O →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom = specMap ((MvPowerSeries.C (σ := Y)).comp β))
    (u v : X → ℂ) (ξu ξv : Y → valRingCp p) (hξu : ∀ y, ‖(ξu y : ℂ_[p])‖ < 1)
    (hξv : ∀ y, ‖(ξv y : ℂ_[p])‖ < 1)
    (hξ : ∀ k : Fin 2 × Y, ‖((if k.1 = 0 then ξu k.2 else ξv k.2 : valRingCp p) : ℂ_[p])‖ < 1)
    (hu : specMap (ιₚ (p := p)) ≫ atGeneric U.expMap u =
      specMap ((valRingCp p).subtype.comp (evalInt ξu hξu)) ≫ M₁.integralPoint)
    (hv : specMap (ιₚ (p := p)) ≫ atGeneric U.expMap v =
      specMap ((valRingCp p).subtype.comp (evalInt ξv hξv)) ≫ M₁.integralPoint) :
    specMap (ιₚ (p := p)) ≫ atGeneric (U.square hemb).expMap
        (fun k : Fin 2 × X ↦ if k.1 = 0 then u k.2 else v k.2) =
      specMap ((valRingCp p).subtype.comp
        (evalInt (fun k : Fin 2 × Y ↦ if k.1 = 0 then ξu k.2 else ξv k.2) hξ)) ≫
        (M₁.square hemb hc₁ β h_base_int).integralPoint := by
  let zz : Fin 2 × X → ℂ := fun k ↦ if k.1 = 0 then u k.2 else v k.2
  let φ₂ : MvPowerSeries (Fin 2 × Y) (valRingCp p) →+* ℂ_[p] := (valRingCp p).subtype.comp
    (evalInt (fun k : Fin 2 × Y ↦ if k.1 = 0 then ξu k.2 else ξv k.2) hξ)
  let ren (b : Fin 2) : MvPowerSeries Y (valRingCp p) →+* MvPowerSeries (Fin 2 × Y) (valRingCp p) :=
    (MvPowerSeries.rename (R := valRingCp p) (fun y : Y ↦ (b, y))).toRingHom
  have h_at_fst : atGeneric (U.square hemb).expMap zz ≫ (fst A A).left = atGeneric U.expMap u := by
    have e : (fun x ↦ zz (0, x)) = u := funext fun x ↦ by simp [zz]
    change (toUnit (Over.mk ValuativeArc.genericPt) ≫ ((U.square hemb).expMap zz ≫ fst A A)).left = _
    rw [U.square_expMap_fst hemb zz, e]
    rfl
  have h_at_snd : atGeneric (U.square hemb).expMap zz ≫ (snd A A).left = atGeneric U.expMap v := by
    have e : (fun x ↦ zz (1, x)) = v := funext fun x ↦ by simp [zz]
    change (toUnit (Over.mk ValuativeArc.genericPt) ≫ ((U.square hemb).expMap zz ≫ snd A A)).left = _
    rw [U.square_expMap_snd hemb zz, e]
    rfl
  have h_int_fst : (M₁.square hemb hc₁ β h_base_int).integralPoint ≫ (fst A A).left =
      specMap (ren 0) ≫ M₁.integralPoint := pullback.lift_fst _ _ _
  have h_int_snd : (M₁.square hemb hc₁ β h_base_int).integralPoint ≫ (snd A A).left =
      specMap (ren 1) ≫ M₁.integralPoint := pullback.lift_snd _ _ _
  have h_ring0 : φ₂.comp (ren 0) = (valRingCp p).subtype.comp (evalInt ξu hξu) :=
    RingHom.ext fun G ↦ congrArg Subtype.val
      (evalInt_rename (fun y : Y ↦ ((0 : Fin 2), y)) _ hξ ξu hξu (fun y ↦ by simp) G)
  have h_ring1 : φ₂.comp (ren 1) = (valRingCp p).subtype.comp (evalInt ξv hξv) :=
    RingHom.ext fun G ↦ congrArg Subtype.val
      (evalInt_rename (fun y : Y ↦ ((1 : Fin 2), y)) _ hξ ξv hξv (fun y ↦ by simp) G)
  have e0 : specMap φ₂ ≫ specMap (ren 0) =
      specMap ((valRingCp p).subtype.comp (evalInt ξu hξu)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h_ring0]
  have e1 : specMap φ₂ ≫ specMap (ren 1) =
      specMap ((valRingCp p).subtype.comp (evalInt ξv hξv)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h_ring1]
  apply pullback.hom_ext
  · calc (specMap (ιₚ (p := p)) ≫ atGeneric (U.square hemb).expMap zz) ≫ (fst A A).left
        = specMap (ιₚ (p := p)) ≫ atGeneric U.expMap u := by rw [Category.assoc, h_at_fst]
      _ = (specMap φ₂ ≫ specMap (ren 0)) ≫ M₁.integralPoint := by rw [e0, hu]
      _ = (specMap φ₂ ≫ (M₁.square hemb hc₁ β h_base_int).integralPoint) ≫ (fst A A).left := by
          rw [Category.assoc, Category.assoc, h_int_fst]
  · calc (specMap (ιₚ (p := p)) ≫ atGeneric (U.square hemb).expMap zz) ≫ (snd A A).left
        = specMap (ιₚ (p := p)) ≫ atGeneric U.expMap v := by rw [Category.assoc, h_at_snd]
      _ = (specMap φ₂ ≫ specMap (ren 1)) ≫ M₁.integralPoint := by rw [e1, hv]
      _ = (specMap φ₂ ≫ (M₁.square hemb hc₁ β h_base_int).integralPoint) ≫ (snd A A).left := by
          rw [Category.assoc, Category.assoc, h_int_snd]

end Square

/-! ### The Weil pairing of two formal torsion points -/

section Pairing

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory NumberField MvPowerSeries Space Variety PointFn

variable {E n O ι Y : Type} [Field E] [CMType E] [Fintype n] [Fintype Y] [Finite ι]
  [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
  {p : ℕ} [Fact p.Prime] [PadicPlace p] {U : Uniformisation A (InfinitePlace E × n → ℂ)}
  {N : LineBundle A.left ι} {χ : (InfinitePlace E × n → ℂ) → ℂ}
  {θ : (InfinitePlace E × n → ℂ) → ι → ℂ} {q : ℕ} {t : InfinitePlace E × n → ℂ}

/-- The section `exp u` of `A` has the reduction of the zero section modulo the maximal ideal of
the integers of `ℂ_p`: the two points of `A` with values in the residue field agree. -/
def ReducesToZero {X O : Type} [Fintype X] [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)}
    [IsAbelianScheme A] {p : ℕ} [Fact p.Prime] (U : Uniformisation A (X → ℂ))
    (β : O →+* valRingCp p) (u : X → ℂ) : Prop :=
  specMap (IsLocalRing.residue (valRingCp p)) ≫ specMap β ≫ (U.expMap u).left =
    specMap (IsLocalRing.residue (valRingCp p)) ≫ integralZero (A := A) β

/-- **The Weil pairing of two formal torsion points.** Let `M₁` be a matched formal point of `A`
whose integral point is the formal point of the étale chart `z` at the zero section, and `M₂` its
square. There is an integral unit series `W` in the two blocks of formal parameters whose pullback
is the Rosati quotient of multiplication by `p`, such that for all lifts `u`, `v` of `p`-torsion
points whose sections reduce to the zero section, the chart coordinates `ξu`, `ξv` of the two
sections have norm `< 1` and the value of `W` at `(ξu, ξv)` is `ιₚ` of the Weil pairing
`exp (B (p • u) v - B (p • v) u)`. -/
theorem exists_formal_torsion_pairing
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hpar : N.picClass.ParallelogramLaw) (hemb : N.IsProjEmbedding A.hom)
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E n b z) = b • U.expMap z)
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc₁ : CenteredAtIdentity M₁.complexPoint)
    (β : O →+* valRingCp p) (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    (h_base_int : M₁.integralPoint ≫ A.hom = specMap ((MvPowerSeries.C (σ := Y)).comp β))
    {V : A.left.Opens} {z : Y → Γ(A.left, V)} (hV : IsAffineOpen V)
    (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left V)
    (hI_V : LandsIn M₁.integralPoint V)
    (hI_coords : ∀ y, ofSection (z y) _ M₁.integralPoint =
      MvPowerSeries.C (ofSection (z y) _ (integralZero (A := A) β)) + MvPowerSeries.X y)
    (hI_const : specMap (constantCoeff (σ := Y) (R := valRingCp p)) ≫ M₁.integralPoint =
      integralZero β)
    (i : ι) (hi₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left (N.opens i))
    (F : (MvPowerSeries (InfinitePlace E × n) ℂ)ˣ)
    (hF : ReadsNormalizedCoord (fun z ↦ θ z i) t F) :
    let f := Units.map (MvPowerSeries.map (σ := InfinitePlace E × n) ιₚ) F
    let M₂ := M₁.square hemb hc₁ β h_base_int
    let B : ThetaTori.LatticeForm U.lattice :=
      pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E × n → ℂ))
        (fockForm (InfinitePlace E × n))
    ∃ W : (MvPowerSeries (Fin 2 × Y) (valRingCp p))ˣ,
      coordinatePullback M₂.param M₂.centered (W : MvPowerSeries (Fin 2 × Y) (valRingCp p)) =
        ((poincare f (fun _ ↦ (p : ℂ_[p])) 1 / poincare f 1 (fun _ ↦ (p : ℂ_[p])) :
          (MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ_[p])ˣ) :
          MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ_[p]) ∧
      ∀ u v : InfinitePlace E × n → ℂ, p • u ∈ U.lattice → p • v ∈ U.lattice →
        ReducesToZero U β u → ReducesToZero U β v →
        ∃ (ξu ξv : Y → valRingCp p) (hξ : ∀ k : Fin 2 × Y,
            ‖((if k.1 = 0 then ξu k.2 else ξv k.2 : valRingCp p) : ℂ_[p])‖ < 1),
          (∀ y, ξu y = ofSection (z y) _ (specMap β ≫ (U.expMap u).left) -
            ofSection (z y) _ (integralZero (A := A) β)) ∧
          (∀ y, ξv y = ofSection (z y) _ (specMap β ≫ (U.expMap v).left) -
            ofSection (z y) _ (integralZero (A := A) β)) ∧
          ((evalInt (fun k : Fin 2 × Y ↦ if k.1 = 0 then ξu k.2 else ξv k.2) hξ
            (W : MvPowerSeries (Fin 2 × Y) (valRingCp p)) : valRingCp p) : ℂ_[p]) =
            ιₚ (Complex.exp (B (p • u) v - B (p • v) u)) := by
  intro f M₂ B
  let : IsAbelianScheme (A ⊗ A) := IsAbelianScheme.prod
  have hθ : θ 0 i ≠ 0 := by
    refine ((H.hasFieldCoords 0 i).1.mp ?_).ne_zero
    rw [atGeneric_expMap_zero]
    exact hi₀.comp _
  have hc₂ : CenteredAtIdentity M₂.complexPoint :=
    CenteredAtIdentity.square_complexPoint M₁ hemb hc₁ β h_base_int
  have hi₂ : CenteredAtIdentity M₂.integralPoint :=
    CenteredAtIdentity.square_integralPoint M₁ hemb hc₁ β h_base_int hI_const
  have hx₀ : (0 : 𝟙_ _ ⟶ A ⊗ A) ≫ fst A A = 0 := AddMonObj.zero_comp (fst A A)
  have hy₀ : (0 : 𝟙_ _ ⟶ A ⊗ A) ≫ snd A A = 0 := AddMonObj.zero_comp (snd A A)
  have hz₀ (a b : 𝓞 E) : (0 : 𝟙_ _ ⟶ A ⊗ A) ≫ (a • fst A A + b • snd A A) = 0 := by
    simp [comp_add, ModuleObj.comp_smul, hx₀, hy₀]
  have hclass : N.picClass.pairing ((p : 𝓞 E) • fst A A) (snd A A) =
      N.picClass.pairing (fst A A) ((p : 𝓞 E) • snd A A) := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hpar.pairing_nsmul_left,
      pairing_comm (x := fst A A) (y := p • snd A A), hpar.pairing_nsmul_left,
      pairing_comm (x := fst A A) (y := snd A A)]
  obtain ⟨W, hW, hval⟩ := torsion_pairing_value (q := q) (t := t) H M₂ (fst A A) (snd A A)
    (U.square_expMap_fst hemb) (U.square_expMap_snd hemb) he p hclass i hθ
    (fun a c ↦ hc₂.landsIn_of_comp_zero _ (hz₀ a c) hi₀)
    (fun a c ↦ hi₂.landsIn_of_comp_zero _ (hz₀ a c) hi₀) F hF
  refine ⟨W, hW, fun u v hu hv hru hrv ↦ ?_⟩
  obtain ⟨ξu, hξu, hξu_eq, hu_fac⟩ := exists_eval_of_reduces_to_zero U hV hz h₀ hβ h_base_int hI_V
    hI_coords hI_const u hru
  obtain ⟨ξv, hξv, hξv_eq, hv_fac⟩ := exists_eval_of_reduces_to_zero U hV hz h₀ hβ h_base_int hI_V
    hI_coords hI_const v hrv
  have hξ : ∀ k : Fin 2 × Y,
      ‖((if k.1 = 0 then ξu k.2 else ξv k.2 : valRingCp p) : ℂ_[p])‖ < 1 := by
    intro k
    split_ifs
    exacts [hξu _, hξv _]
  refine ⟨ξu, ξv, hξ, hξu_eq, hξv_eq, ?_⟩
  have hfac := specMap_comp_atGeneric_square hemb M₁ hc₁ β h_base_int u v ξu ξv hξu hξv hξ
    hu_fac hv_fac
  -- the theta coordinate `i` does not vanish at a point that reduces to zero
  have hθ_ne (w : InfinitePlace E × n → ℂ) (hw : ReducesToZero U β w) : θ w i ≠ 0 := by
    have hw' : specMap (IsLocalRing.residue (valRingCp p)) ≫ specMap β ≫ (U.expMap w).left =
        specMap (IsLocalRing.residue (valRingCp p)) ≫ integralZero (A := A) β := hw
    have hz_i : LandsIn (integralZero (A := A) β) (N.opens i) := hi₀.comp _
    have hQ : LandsIn (specMap β ≫ (U.expMap w).left) (N.opens i) :=
      landsIn_of_residue (by rw [hw']; exact hz_i.comp _)
    have hc : LandsIn (atGeneric U.expMap w) (N.opens i) :=
      landsIn_of_specMap_padicPlace (p := p) (by
        rw [specMap_comp_atGeneric U hβ w]
        exact hQ.comp _)
    exact ((H.hasFieldCoords w i).1.mp hc).ne_zero
  exact hval u v _ (fun c ↦ congrArg Subtype.val (evalInt_C _ hξ c)) hu hv hfac
    (hθ_ne u hru) (hθ_ne v hrv)

variable [WeilData E] [DecidableEq n]

/-- **Non-degeneracy of the pairing of formal torsion points.** In the setting of
`New.MarkedFrame.exists_formal_torsion_pairing`, let the lattice be `realLattice E n` and `p` be
prime to `q`. Let `v` be a lift of a `p`-torsion point that is not in the lattice and reduces to
zero, and `π e : 𝓞 E` such that the conjugate of `e` fixes the class of `v` modulo the lattice and
`p` divides `π * e`. If every lift `u` of a `p`-torsion point killed by `π` reduces to zero, there
is such a `u` for which the value of `W` at the chart coordinates `(ξu, ξv)` is not `1`. -/
theorem exists_formal_torsion_pairing_ne_one
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hpar : N.picClass.ParallelogramLaw) (hemb : N.IsProjEmbedding A.hom)
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E n b z) = b • U.expMap z)
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc₁ : CenteredAtIdentity M₁.complexPoint)
    (β : O →+* valRingCp p) (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    (h_base_int : M₁.integralPoint ≫ A.hom = specMap ((MvPowerSeries.C (σ := Y)).comp β))
    {V : A.left.Opens} {z : Y → Γ(A.left, V)} (hV : IsAffineOpen V)
    (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left V)
    (hI_V : LandsIn M₁.integralPoint V)
    (hI_coords : ∀ y, ofSection (z y) _ M₁.integralPoint =
      MvPowerSeries.C (ofSection (z y) _ (integralZero (A := A) β)) + MvPowerSeries.X y)
    (hI_const : specMap (constantCoeff (σ := Y) (R := valRingCp p)) ≫ M₁.integralPoint =
      integralZero β)
    (i : ι) (hi₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left (N.opens i))
    (F : (MvPowerSeries (InfinitePlace E × n) ℂ)ˣ)
    (hF : ReadsNormalizedCoord (fun z ↦ θ z i) t F)
    (hΛ : U.lattice = realLattice E n) (hq : p.Coprime q) :
    let f := Units.map (MvPowerSeries.map (σ := InfinitePlace E × n) ιₚ) F
    let M₂ := M₁.square hemb hc₁ β h_base_int
    ∃ W : (MvPowerSeries (Fin 2 × Y) (valRingCp p))ˣ,
      coordinatePullback M₂.param M₂.centered (W : MvPowerSeries (Fin 2 × Y) (valRingCp p)) =
        ((poincare f (fun _ ↦ (p : ℂ_[p])) 1 / poincare f 1 (fun _ ↦ (p : ℂ_[p])) :
          (MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ_[p])ˣ) :
          MvPowerSeries (Fin 2 × (InfinitePlace E × n)) ℂ_[p]) ∧
      ∀ v : InfinitePlace E × n → ℂ, p • v ∈ realLattice E n → v ∉ realLattice E n →
        ReducesToZero U β v →
        ∀ π e : 𝓞 E, cmActionFock E n (star e - 1) v ∈ realLattice E n →
        (∃ c : 𝓞 E, π * e = (p : 𝓞 E) * c) →
        (∀ u, p • u ∈ realLattice E n → cmActionFock E n π u ∈ realLattice E n →
          ReducesToZero U β u) →
        ∃ (u : InfinitePlace E × n → ℂ) (ξu ξv : Y → valRingCp p) (hξ : ∀ k : Fin 2 × Y,
            ‖((if k.1 = 0 then ξu k.2 else ξv k.2 : valRingCp p) : ℂ_[p])‖ < 1),
          p • u ∈ realLattice E n ∧ cmActionFock E n π u ∈ realLattice E n ∧
          (∀ y, ξu y = ofSection (z y) _ (specMap β ≫ (U.expMap u).left) -
            ofSection (z y) _ (integralZero (A := A) β)) ∧
          (∀ y, ξv y = ofSection (z y) _ (specMap β ≫ (U.expMap v).left) -
            ofSection (z y) _ (integralZero (A := A) β)) ∧
          ((evalInt (fun k : Fin 2 × Y ↦ if k.1 = 0 then ξu k.2 else ξv k.2) hξ
            (W : MvPowerSeries (Fin 2 × Y) (valRingCp p)) : valRingCp p) : ℂ_[p]) ≠ 1 := by
  intro f M₂
  obtain ⟨W, hW, hval⟩ := exists_formal_torsion_pairing H hpar hemb he M₁ hc₁ β hβ h_base_int hV
    hz h₀ hI_V hI_coords hI_const i hi₀ F hF
  refine ⟨W, hW, fun v hv hv' hrv π e he' hπ hred ↦ ?_⟩
  obtain ⟨u, hu, hπu, hne⟩ := exists_torsion_phase_ne_one_of_cm hq hv hv' he' hπ
  obtain ⟨ξu, ξv, hξ, hξu, hξv, hvalue⟩ := hval u v (by rw [hΛ]; exact hu) (by rw [hΛ]; exact hv)
    (hred u hu hπu) hrv
  exact ⟨u, ξu, ξv, hξ, hu, hπu, hξu, hξv,
    fun h1 ↦ padicPlace_ne_one (p := p) hne (hvalue.symm.trans h1)⟩

end Pairing

/-! ### The matched formal point of an étale chart, with its integral point -/

section Matched

open CategoryTheory AlgebraicGeometry MvPowerSeries CommRingCat PointFn
open scoped MonoidalCategory
open CartesianMonoidalCategory

variable {X Y O : Type} [Fintype X] [Fintype Y] [CommRing O] [ValuativeArc O]
  {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (U : Uniformisation A (X → ℂ)) (t : X → ℂ)
  {V : A.left.Opens} {z : Y → Γ(A.left, V)} {β : O →+* valRingCp p}

/-- **The matched formal point of an étale chart, with its integral point.** The matched formal
point of `New.MarkedFrame.exists_matchedFormalPoint`, together with the properties of its integral
point: it lies over the constants through `β`, lands in the chart, has coordinates `z_y(0) + Y_y`
and constant term the integral zero point; and its complex point is centred at the identity. -/
theorem exists_matchedFormalPoint_of_chart (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    (htan : ∀ x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left,
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x →
        ∀ i y, ‖constantCoeff (pderiv i (chartParam z β x y))‖ ≤ 1) :
    ∃ M : MatchedFormalPoint (atGeneric U.expMap) t p Y,
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) M.complexPoint ∧
        M.param = chartParam z β M.complexPoint ∧
        M.integralPoint ≫ A.hom = specMap ((C (σ := Y) (R := valRingCp p)).comp β) ∧
        LandsIn M.integralPoint V ∧
        (∀ y, ofSection (z y) _ M.integralPoint =
          C (ofSection (z y) _ (integralZero (A := A) β)) + MvPowerSeries.X y) ∧
        specMap (constantCoeff (σ := Y) (R := valRingCp p)) ≫ M.integralPoint = integralZero β ∧
        CenteredAtIdentity M.complexPoint := by
  classical
  obtain ⟨x, hx⟩ := exists_isTaylorPoint _ (holomorphicAt_expMap_mul U t)
  have h_zero : (fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0 = atGeneric U.expMap 0 := by simp
  have hV0 : LandsIn ((fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0) V := by
    rw [h_zero, atGeneric_expMap_zero]
    exact h₀.comp _
  have hx_V : LandsIn x V := (hx hV0).1
  have hx_f : x ≫ A.hom = specMap ((C (σ := X) (R := ℂ)).comp (algebraMap O ℂ)) := by
    rw [hx.comp_eq_of_forall (f := A.hom) (b := ValuativeArc.genericPt) fun w ↦ Over.w _,
      ValuativeArc.genericPt_eq, ← Spec.map_comp]
    rfl
  -- the integral formal point along the chart
  have hz_f : integralZero (A := A) β ≫ A.hom = Spec.map (ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]
    exact Category.comp_id _
  have hz_V : LandsIn (integralZero (A := A) β) V := h₀.comp _
  obtain ⟨I, ⟨hI_f, hI_V, hI_coords, hI_const⟩, -⟩ :=
    existsUnique_formalPoint (ι := Y) hV hz hz_f hz_V
  have hI_f' : I ≫ A.hom = specMap ((C (σ := Y) (R := valRingCp p)).comp β) := hI_f
  obtain ⟨centered, hcmp⟩ :=
    exists_compare_chartParam hV hz h₀ hβ hx hI_f' hI_V hI_coords hI_const
  -- the two copies of the complex and of the integral point, and the integral sum
  let aC (k : Fin 2) : Fin 2 → X → ℂ := fun k' _ ↦ if k' = k then 1 else 0
  let aV (k : Fin 2) : Fin 2 → Y → valRingCp p := fun k' _ ↦ if k' = k then 1 else 0
  let bC : Spec (of (MvPowerSeries (Fin 2 × X) ℂ)) ⟶ Spec ⟨O⟩ :=
    specMap ((C (σ := Fin 2 × X) (R := ℂ)).comp (algebraMap O ℂ))
  let bV : Spec (of (MvPowerSeries (Fin 2 × Y) (valRingCp p))) ⟶ Spec ⟨O⟩ :=
    specMap ((C (σ := Fin 2 × Y) (R := valRingCp p)).comp β)
  have hxk (k : Fin 2) : (specMap (pull (aC k)).toRingHom ≫ x) ≫ A.hom = bC := by
    rw [Category.assoc, hx_f, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ pull_C _ _))
  let x' (k : Fin 2) : Over.mk bC ⟶ A := Over.homMk (specMap (pull (aC k)).toRingHom ≫ x) (hxk k)
  have hIk (k : Fin 2) : (specMap (pull (aV k)).toRingHom ≫ I) ≫ A.hom = bV := by
    rw [Category.assoc, hI_f', ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ pull_C _ _))
  let I' (k : Fin 2) : Over.mk bV ⟶ A := Over.homMk (specMap (pull (aV k)).toRingHom ≫ I) (hIk k)
  let sumI : Spec (of (MvPowerSeries (Fin 2 × Y) (valRingCp p))) ⟶ A.left := (I' 0 + I' 1).left
  let T := chartParam z β x
  let cz (y : Y) : valRingCp p := ofSection (z y) _ (integralZero (A := A) β)
  let law (y : Y) : MvPowerSeries (Fin 2 × Y) (valRingCp p) := ofSection (z y) _ sumI - C (cz y)
  have hblock (v : Fin 2 × Y) : constantCoeff (block T v) = 0 :=
    (origin_pull _ _).trans (centered v.2)
  let ρ₂ := coordinatePullback (block T) hblock
  have h_const₀ : specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x = atGeneric U.expMap 0 :=
    hx.constantCoeff_comp.trans h_zero
  have h_const : specMap (ιₚ (p := p)) ≫ specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x =
      specMap (valRingCp p).subtype ≫ specMap (constantCoeff (σ := Y) (R := valRingCp p)) ≫ I := by
    rw [h_const₀, specMap_comp_atGeneric_zero U hβ, hI_const]
  -- (i) each copy of the complex point is the corresponding copy of the integral point
  have h_i (k : Fin 2) :
      specMap (MvPowerSeries.map (σ := Fin 2 × X) (ιₚ (p := p))) ≫ (x' k).left =
        specMap (ρ₂.comp (pull (aV k)).toRingHom) ≫ I := by
    refine comp_eq_comp_of_coords hV hz (Over.w (x' k)) (hx_V.comp _) hβ hI_f' hI_V ?_ _
      (fun c ↦ ?_) (fun F ↦ ?_) fun y ↦ ?_
    · have h1 : specMap (constantCoeff (σ := Fin 2 × X) (R := ℂ)) ≫ (x' k).left =
          specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x := by
        change specMap _ ≫ specMap _ ≫ x = _
        rw [← Category.assoc, ← Spec.map_comp]
        exact congrArg (· ≫ x) (congrArg Spec.map
          (CommRingCat.hom_ext (RingHom.ext fun F ↦ origin_pull _ F)))
      rw [h1]
      exact h_const
    · change ρ₂ (pull (aV k) (C c)) = _
      rw [pull_C]
      exact coordinatePullback_C _ _ c
    · change constantCoeff (ρ₂ (pull (aV k) F)) = _
      rw [constantCoeff_coordinatePullback, origin_pull]
    · change ρ₂ (pull (aV k) (ofSection (z y) _ I)) =
        MvPowerSeries.map ιₚ (ofSection (z y) _ (specMap (pull (aC k)).toRingHom ≫ x))
      rw [hI_coords, map_add, pull_C, pull_X_single, map_add, coordinatePullback_C,
        coordinatePullback_X, isRegularOn_ofSection (z y) (ofHom (pull (aC k)).toRingHom) x hx_V]
      change _ = MvPowerSeries.map ιₚ (pull (aC k) (ofSection (z y) _ x))
      rw [map_pull]
      have h_a : (fun (k' : Fin 2) (i : X) ↦ ιₚ (aC k k' i)) =
          fun (k' : Fin 2) (_ : X) ↦ if k' = k then (1 : ℂ_[p]) else 0 := by
        funext k' i
        simp [aC, apply_ite]
      rw [h_a]
      change C (cz y : ℂ_[p]) + pull (fun k' _ ↦ if k' = k then 1 else 0) (T y) = _
      rw [show T y = MvPowerSeries.map ιₚ (ofSection (z y) _ x) - C (cz y : ℂ_[p]) from rfl,
        map_sub, pull_C]
      ring
  -- (ii) hence the sum of the complex copies is the sum of the integral copies
  let bP : Spec (of (MvPowerSeries (Fin 2 × X) ℂ_[p])) ⟶ Spec ⟨O⟩ :=
    specMap ((C (σ := Fin 2 × X) (R := ℂ_[p])).comp ((ιₚ (p := p)).comp (algebraMap O ℂ)))
  let G : Over.mk bP ⟶ Over.mk bC :=
    Over.homMk (specMap (MvPowerSeries.map (σ := Fin 2 × X) (ιₚ (p := p)))) (by
      change specMap _ ≫ specMap _ = specMap _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp)))
  let H' : Over.mk bP ⟶ Over.mk bV :=
    Over.homMk (specMap ρ₂) (by
      change specMap _ ≫ specMap _ = specMap _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦
        (coordinatePullback_C (block T) hblock (β a)).trans (congrArg C (hβ a)))))
  have h_ii (k : Fin 2) : G ≫ x' k = H' ≫ I' k := by
    ext
    change specMap _ ≫ (x' k).left = specMap ρ₂ ≫ specMap (pull (aV k)).toRingHom ≫ I
    rw [h_i k, ← Category.assoc, ← Spec.map_comp]
    rfl
  have h_add : specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x =
      (x' 0 + x' 1).left := taylorPoint_add U t hx (x' 0) (x' 1) rfl rfl
  have h_star : specMap (MvPowerSeries.map (σ := Fin 2 × X) (ιₚ (p := p))) ≫
      (specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x) = specMap ρ₂ ≫ sumI := by
    rw [h_add]
    change (G ≫ (x' 0 + x' 1)).left = (H' ≫ (I' 0 + I' 1)).left
    rw [comp_add, comp_add, h_ii 0, h_ii 1]
  -- (iii) the integral sum lands in the chart: its constant term is zero
  have hsum_V : LandsIn sumI V := by
    refine landsIn_of_constantCoeff ?_
    let K : Over.mk (specMap β) ⟶ Over.mk bV :=
      Over.homMk (specMap (constantCoeff (σ := Fin 2 × Y) (R := valRingCp p))) (by
        change specMap _ ≫ specMap _ = specMap _
        rw [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp)))
    have h0left : (0 : Over.mk (specMap β) ⟶ A).left = integralZero (A := A) β := by
      have h := congrArg (fun k ↦ k.left) (comp_zero (toUnit (Over.mk (specMap β))) :
        toUnit _ ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A) = 0)
      exact h.symm
    have hK (k : Fin 2) : K ≫ I' k = 0 := by
      ext
      change specMap _ ≫ specMap (pull (aV k)).toRingHom ≫ I = (0 : Over.mk (specMap β) ⟶ A).left
      rw [← Category.assoc, ← Spec.map_comp, h0left, ← hI_const]
      exact congrArg (· ≫ I) (congrArg Spec.map
        (CommRingCat.hom_ext (RingHom.ext fun F ↦ origin_pull _ F)))
    change LandsIn (K ≫ (I' 0 + I' 1)).left V
    rw [comp_add, hK, hK, add_zero, h0left]
    exact hz_V
  -- (iv) the addition formula
  have h_addition (y : Y) : pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (T y) =
      (seriesToCp (law y)).subst (block T) := by
    have hx_s_V : LandsIn (specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x) V :=
      hx_V.comp _
    have e1 : (seriesToCp (law y)).subst (block T) = ρ₂ (law y) :=
      (substAlgHom_apply (hasSubst_of_constantCoeff_zero hblock) _).symm
    have e2 : ρ₂ (ofSection (z y) _ sumI) = MvPowerSeries.map ιₚ
        (pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)) (ofSection (z y) _ x)) :=
      ((isRegularOn_ofSection (z y) (ofHom ρ₂) sumI hsum_V).symm.trans
        (congrArg (ofSection (z y) _) h_star.symm)).trans
        ((isRegularOn_ofSection (z y)
          (ofHom (MvPowerSeries.map (σ := Fin 2 × X) (ιₚ (p := p)))) _ hx_s_V).trans
          (congrArg (MvPowerSeries.map ιₚ) (isRegularOn_ofSection (z y)
            (ofHom (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom) x hx_V)))
    rw [e1]
    change _ = ρ₂ (ofSection (z y) _ sumI - C (cz y))
    rw [map_sub, e2, map_pull, coordinatePullback_C]
    have h_one : (fun (k : Fin 2) (i : X) ↦ ιₚ ((fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)) k i)) =
        fun _ _ ↦ (1 : ℂ_[p]) := by
      funext k i
      simp
    rw [h_one, show T y = MvPowerSeries.map ιₚ (ofSection (z y) _ x) - C (cz y : ℂ_[p]) from rfl,
      map_sub, pull_C]
  exact ⟨{ complexPoint := x
           reads := hx.readsMarkedGerms t
           integralPoint := I
           param := T
           centered := centered
           law := law
           addition := h_addition
           tangent := htan x hx
           compare := hcmp }, hx, rfl, hI_f', hI_V, hI_coords, hI_const,
    CenteredAtIdentity.of_isTaylorPoint hx⟩

end Matched

end New.MarkedFrame
