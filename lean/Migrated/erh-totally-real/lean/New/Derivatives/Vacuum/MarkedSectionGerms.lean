import New.Derivatives.Vacuum.MarkedSmoothGroupChart
import New.Derivatives.Vacuum.MarkedFrameSupplier
import Lib.General.Geometry.LineBundles

/-! # Integral section germs and prime-to-p clearing of the displacement

An integral formal point reads local sections and comparison frames in the
smooth coordinate ring. A prime-to-p multiple used to clear one displacement
can be removed on the Lie variables before taking the marked derivatives.
-/

noncomputable section
namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {X Y : Type} [Fintype X] [Fintype Y]
    (T : Y → MvPowerSeries X ℂ_[p]) (hT : ∀ y, constantCoeff (T y) = 0)
    (F : Y → MvPowerSeries (Fin 2 × Y) (valRingCp p))
    (hadd : ∀ y, pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (T y) = (seriesToCp (F y)).subst (block T))
    (htan : ∀ i y, ‖constantCoeff (pderiv i (T y))‖ ≤ 1)
    {S : Scheme.{0}} (x : Spec (CommRingCat.of (MvPowerSeries Y (valRingCp p))) ⟶ S)

/-- Naturality of a regular function supplies the integral germ in marked
coordinates. In particular this applies to every chart representative of an
integral section, including one vanishing at the identity. -/
theorem SmoothChart.regular_value_mem {U : S.Opens} {g : PointFn S}
    (hg : g.IsRegularOn U) (hx : LandsIn x U) :
    g _ (specMap (coordinatePullback T hT) ≫ x) ∈ (ofGroupLaw T hT F hadd htan).ring := by
  rw [hg (CommRingCat.ofHom (coordinatePullback T hT)) x hx]
  exact ofGroupLaw_mem T hT F hadd htan _

/-- Reading a comparison isomorphism on an integral formal point puts both
representatives of its unit in the differential ring. -/
theorem SmoothChart.frame_value_unitMem {ι : Type} {L : LineBundle S ι} {w : ι → PointFn S}
    (hw : L.IsFrame w) {i : ι} (hx : LandsIn x (L.opens i))
    (v : (MvPowerSeries X ℂ_[p])ˣ)
    (hv : (v : MvPowerSeries X ℂ_[p]) = w i _ (specMap (coordinatePullback T hT) ≫ x)) :
    (ofGroupLaw T hT F hadd htan).unitMem v := by
  let e := (hw.2 i _ x hx).unit
  have he : v = Units.map (coordinatePullback T hT) e := by
    apply Units.ext
    exact hv.trans (hw.1.1 i (CommRingCat.ofHom (coordinatePullback T hT)) x hx)
  exact he ▸ ofGroupLaw_unitMem T hT F hadd htan e

/-- The largest differential ring with integral values at the origin. Taking
a finite sum or product of germs uses the join of their two smooth rings. -/
def SmoothChart.maximal (p : ℕ) [Fact p.Prime] (X : Type) : SmoothChart p X := by
  let φ := (C (σ := X)).comp (valRingCp p).subtype
  let A : SmoothChart p X := {
    ring := φ.range
    const_mem c hc := ⟨⟨c,hc⟩,rfl⟩
    eval_integral := by
      rintro _ ⟨c,rfl⟩
      rw [RingHom.comp_apply, constantCoeff_C]
      exact c.property
    deriv_mem := by rintro _ ⟨c,rfl⟩ i; exact ⟨0, by simp [φ]⟩ }
  let R : Subring (MvPowerSeries X ℂ_[p]) :=
    { carrier := {g | ∃ B : SmoothChart p X, g ∈ B.ring}
      zero_mem' := ⟨A,A.ring.zero_mem⟩
      one_mem' := ⟨A,A.ring.one_mem⟩
      neg_mem' := by rintro _ ⟨B,h⟩; exact ⟨B,B.ring.neg_mem h⟩
      add_mem' := by
        rintro _ _ ⟨B,h⟩ ⟨D,k⟩
        exact ⟨B.sup D, (B.sup D).ring.add_mem ((show B.ring ≤ B.ring ⊔ D.ring from le_sup_left) h)
          ((show D.ring ≤ B.ring ⊔ D.ring from le_sup_right) k)⟩
      mul_mem' := by
        rintro _ _ ⟨B,h⟩ ⟨D,k⟩
        exact ⟨B.sup D, (B.sup D).ring.mul_mem ((show B.ring ≤ B.ring ⊔ D.ring from le_sup_left) h)
          ((show D.ring ≤ B.ring ⊔ D.ring from le_sup_right) k)⟩ }
  exact ⟨R, fun c hc ↦ ⟨A,A.const_mem c hc⟩, by rintro g ⟨B,h⟩; exact B.eval_integral g h,
    by rintro g ⟨B,h⟩ i; exact ⟨B,B.deriv_mem g h i⟩⟩

/-- Descent of a section factorization from a diagonal dilation by local
units. The smooth factor can lie in a different chart for each translate. -/
theorem SmoothChart.exists_factor_of_rescale (A : SmoothChart p X) (u : X → ℂ_[p])
    (hu : ∀ i, ‖u i‖ = 1) {J f H : MvPowerSeries X ℂ_[p]} (hH : H ∈ A.ring)
    (heq : rescale u J = rescale u f * H) :
    ∃ H' ∈ (maximal p X).ring, J = f * H' := by
  have hi (i) : ‖(u i)⁻¹‖ ≤ 1 := by simp [hu]
  have hinv : u * (fun i ↦ (u i)⁻¹) = 1 := by
    funext i
    simp [norm_ne_zero_iff.mp ((hu i).trans_ne one_ne_zero)]
  exact ⟨rescale (fun i ↦ (u i)⁻¹) H, ⟨A.rescaled _ hi, H,hH,rfl⟩, by
    simpa only [map_mul, rescale_rescale, hinv, rescale_one, RingHom.id_apply] using
      congrArg (rescale fun i ↦ (u i)⁻¹) heq⟩

end New.MarkedFrame

namespace New.Parameters

open MvPowerSeries NumberField MarkedFrame

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s p : ℕ} [Fact p.Prime] [PadicPlace p] {n : Type} [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} (W : Space (P.E s) n ε)

/-- A section comparison after clearing the rational displacement by mδ
suffices. Each rational section can use its own smooth chart. The auxiliary
integer m disappears before the discriminant scaling or any differentiation. -/
theorem hasSmoothMarkedTranslates_of_cleared_rational {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)}
    {f : (MvPowerSeries (P.Φ s × n) ℂ_[p])ˣ}
    (hsec : ∀ (γ : n → P.E s) (m : ℕ), p.Coprime m →
      (∀ i : n, finiteImage id (m * ((δ : P.E s) * γ i)) ∈ Ô (P.E s)) →
      ∃ (A : SmoothChart p (P.Φ s × n)), ∃ H ∈ A.ring,
        (W.jetSeriesPi (fun τ ↦ (m : ℂ) * (Φ τ (star (δ : P.E s)) * t τ))
          (W.finHeisenbergOp (finiteImage γ) (intVacuum W))).map ιₚ =
          rescale (fun z : P.Φ s × n ↦ (m : ℂ_[p]) * ιₚ (Φ z.1 (star (δ : P.E s)))) (f : _) * H) :
    HasSmoothMarkedTranslates W t δ f (SmoothChart.maximal p _) := by
  apply hasSmoothMarkedTranslates_of_rational
  intro γ m hm hγ
  obtain ⟨A,H,hH,heq⟩ := hsec γ m hm hγ
  let u (_ : P.Φ s × n) : ℂ_[p] := m
  have hu (i) : ‖u i‖ = 1 := hm.norm_natCast_eq_one ℂ_[p]
  apply A.exists_factor_of_rescale u hu hH
  rw [W.jetSeriesPi_mul_eq_rescale (fun _ ↦ (m : ℂ)), map_rescale] at heq
  rw [rescale_rescale]
  simpa only [u, Pi.mul_def, Function.comp_def, map_natCast, mul_comm (m : ℂ_[p])] using heq

end New.Parameters
