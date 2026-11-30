import New.Derivatives.Vacuum.RosatiSinglePoint
import New.Derivatives.Vacuum.AdjointUnitOfRosati
import New.Derivatives.Vacuum.TorsionPairingNondegenerate

/-! # The pairing of the two kernels on the stage, from a single matched point

This file composes three finished results.

* `SignedCharts.exists_rosati_torsion_value_of_singlePoint`: from a single matched point of the
  signed charts, an integral unit `G` in three blocks of variables which reads over `ℂ_p` as the
  Rosati quotient of the chart germ, and whose value at `(ξ₀, ξ₁, 0)` is the Weil pairing
  `ιₚ (exp (B (p • w₀) w₁ - B (p • w₁) w₀))` of two lifts of `p`-torsion points.
* `New.MarkedFrame.exists_torsion_phase_ne_one_of_cm`: for a vector `v` with `p • v` in the
  lattice and `v` not, a vector `w` with `p • w` and `π w` in the lattice whose phase against `v`
  is not `1`.
* `New.MarkedFrame.eval_ne_swap_of_rosati_unit`: if the value of `G` at `(a, c, 0)` is not `1`,
  the two-variable unit `Vu` of a Poincaré series takes different values at `(a, c)` and `(c, a)`.

The result, `SignedCharts.exists_kernel_point_eval_ne_swap`, is: for a point `v` of exact order
`p` read on the integral point at `ξv`, there is a point `w` of the kernel of `π`, read on the
integral point at `ξw`, with `Vu(ξw, ξv) ≠ Vu(ξv, ξw)`. -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry New New.Space New.Variety
  New.MarkedFrame NumberField
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.Over
open MvPowerSeries

namespace ERH.VacuumDescent.CubicalFibreModel

variable {X : Type} [Fintype X] [DecidableEq X] {p : ℕ} [Fact p.Prime] [PadicPlace p]

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))} (C : SignedCharts σ M E)

local notation "V₁" => InfinitePlace E × Unit → ℂ

/-- **The pairing of the two kernels on the stage.** Let `q`, `t` be a single matched point of
the signed charts `C`, with chart logarithm `Z`, and let `(P, Vu)` be a Poincaré series of the
chart germ `u` over `ℂ_p` in formal parameters `Xe` inverse to `Z`. Let `v` be a vector with
`p • v` in the lattice and `v` not, whose complex point is the value of `t` at the point `ξv` of
the open unit polydisc. Let `π e : 𝓞 E` be such that the conjugate of `e` fixes the class of `v`
modulo the lattice and `p` divides `π * e`, and suppose that every `w` with `p • w` and `π w` in
the lattice has its complex point read on `t` at a point of the open unit polydisc. Then there is
such a `w`, read at `ξw`, with `Vu(ξw, ξv) ≠ Vu(ξv, ξw)`. -/
theorem SignedCharts.exists_kernel_point_eval_ne_swap
    (hol : ∀ z : Fin 3 → V₁, HolomorphicAt (fun w ↦ (C.lift₃ w).left) z)
    (par : M.line.picClass.ParallelogramLaw)
    (Z : X → MvPowerSeries X ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)
    (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i)) (A : (X → ℂ) →L[ℂ] V₁)
    (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (q : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ M.X)
    (hq : IsTaylorPoint (fun w ↦ C.point (A w)) q)
    (β : Spec (CommRingCat.of (valRingCp p)) ⟶ Spec (CommRingCat.of (𝓞 K)))
    (hβ : specMap (valRingCp p).subtype ≫ β = specMap ιₚ ≫ complexBase σ)
    (t : Over.mk (specMap (MvPowerSeries.C (σ := X)) ≫ β) ⟶ M.group)
    (hzero : specMap (constantCoeff (σ := X)) ≫ t.left = (0 : Over.mk β ⟶ M.group).left)
    (hopen : LandsIn (0 : Over.mk β ⟶ M.group).left (M.line.opens i))
    (hmatch : specMap ((substAlgHom (hasSubst_of_constantCoeff_zero hZ)).toRingHom.comp
      (MvPowerSeries.map ιₚ)) ≫ q = specMap seriesToCp ≫ t.left)
    {Xe Sp : X → MvPowerSeries X ℂ_[p]} {P Vu : MvPowerSeries (X ⊕ X) ℂ_[p]}
    (hIs : Tate.LogDerivativeUnitOfCube.IsPoincare p (MvPowerSeries.map ιₚ u.val) Xe Sp P Vu)
    (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (hinv : ∃ y : X → MvPowerSeries X ℂ_[p], (∀ τ, constantCoeff (y τ) = 0) ∧
      (∀ τ, (Xe τ).subst y = MvPowerSeries.X τ) ∧ ∀ τ, (y τ).subst Xe = MvPowerSeries.X τ)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : X ↦ (p : ℂ_[p])) (Xe i))
    (hZX : ∀ i, (Z i).subst Xe = MvPowerSeries.X i)
    (v : V₁) (hv : p • v ∈ realLattice E Unit) (hv' : v ∉ realLattice E Unit)
    (ξv : X → valRingCp p) (hξv : ∀ x, ‖(ξv x : ℂ_[p])‖ < 1)
    (hfv : specMap ιₚ ≫ C.point v = specMap ((valRingCp p).subtype.comp (evalInt ξv hξv)) ≫ t.left)
    (π e : 𝓞 E) (he : cmActionFock E Unit (star e - 1) v ∈ realLattice E Unit)
    (hπ : ∃ c : 𝓞 E, π * e = (p : 𝓞 E) * c)
    (hker : ∀ w : V₁, p • w ∈ realLattice E Unit → cmActionFock E Unit π w ∈ realLattice E Unit →
      ∃ (ξ : X → valRingCp p) (hξ : ∀ x, ‖(ξ x : ℂ_[p])‖ < 1),
        specMap ιₚ ≫ C.point w = specMap ((valRingCp p).subtype.comp (evalInt ξ hξ)) ≫ t.left) :
    ∃ (w : V₁) (ξw : X → valRingCp p) (hξw : ∀ x, ‖(ξw x : ℂ_[p])‖ < 1),
      p • w ∈ realLattice E Unit ∧ cmActionFock E Unit π w ∈ realLattice E Unit ∧
      specMap ιₚ ≫ C.point w = specMap ((valRingCp p).subtype.comp (evalInt ξw hξw)) ≫ t.left ∧
      Tate.Evaluation.eval (Sum.elim (fun x ↦ (ξw x : ℂ_[p])) fun x ↦ (ξv x : ℂ_[p])) Vu ≠
        Tate.Evaluation.eval (Sum.elim (fun x ↦ (ξv x : ℂ_[p])) fun x ↦ (ξw x : ℂ_[p])) Vu := by
  obtain ⟨w, hw, hπw, hne⟩ :=
    exists_torsion_phase_ne_one_of_cm (q := 1) (Nat.coprime_one_right p) hv hv' he hπ
  rw [pullForm_nsmul_id_fockForm_apply, pullForm_nsmul_id_fockForm_apply, Nat.cast_one, one_pow,
    one_mul, one_mul] at hne
  obtain ⟨ξw, hξw, hfw⟩ := hker w hw hπw
  obtain ⟨G, hG, hval⟩ := C.exists_rosati_torsion_value_of_singlePoint hol par p Z hZ i hi A u hu q hq
    β hβ t hzero hopen hmatch
  obtain ⟨lw, hlw, hlw'⟩ := mem_realLattice.1 hw
  obtain ⟨lv, hlv, hlv'⟩ := mem_realLattice.1 hv
  have hξ : ∀ k : Fin 3 × X, ‖((if k.1 = 0 then ξw k.2 else if k.1 = 1 then ξv k.2 else 0 :
      valRingCp p) : ℂ_[p])‖ < 1 := by
    intro k
    split_ifs
    · exact hξw _
    · exact hξv _
    · simp
  have hvalue := hval w v lw lv hlw hlv hlw'.symm hlv'.symm ξw ξv hξ hξw hξv hfw hfv
  have hc : constantCoeff u.val = 1 := by
    have he := congrArg PowerSeries.constantCoeff (hu 0)
    simp [alongLine, C.nonzero 0 i hi] at he
    exact (constantCoeff_C _).symm.trans he
  have hθ : constantCoeff (MvPowerSeries.map ιₚ u.val) = 1 := by
    rw [constantCoeff_map, hc, map_one]
  refine ⟨w, ξw, hξw, hw, hπw, hfw, ?_⟩
  refine eval_ne_swap_of_rosati_unit hIs hθ hXe0 hinv hSp0 hXp Z hZ hZX
    (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u) rfl G.val hG hξ ?_
  rw [hvalue]
  exact padicPlace_ne_one hne

end ERH.VacuumDescent.CubicalFibreModel
