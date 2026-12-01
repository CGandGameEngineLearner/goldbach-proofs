import Lib.Shimura.AbelianScheme.TangentCoordinates
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Integral jets of sections at a smooth point

The degree-`d` neighbourhood in chosen étale parameters is evaluated on
`R[X]/(X)^(d+1)`. Its coefficients commute with change of the ground ring.
-/

noncomputable section

namespace New.IntegralSectionJets

open CategoryTheory AlgebraicGeometry MvPolynomial

abbrev JetRing (σ R : Type) [CommRing R] (d : ℕ) :=
  MvPolynomial σ R ⧸ (idealOfVars σ R) ^ (d + 1)

variable {σ R S : Type} [CommRing R] [CommRing S] {d : ℕ}

/-- The coefficient of a retained monomial, independent of the representative. -/
def coeff (α : σ →₀ ℕ) (hα : α.degree ≤ d) : JetRing σ R d →ₗ[R] R :=
  (((idealOfVars σ R) ^ (d + 1)).restrictScalars R).liftQ (lcoeff R α) fun f hf ↦
    (mem_pow_idealOfVars_iff' _ _).1 hf α (by omega)

/-- Change of the coefficient ring on the infinitesimal neighbourhood. -/
def changeBase (f : R →+* S) (d : ℕ) : JetRing σ R d →+* JetRing σ S d :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPolynomial.map f)) fun g hg ↦ by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (mem_pow_idealOfVars_iff' _ _).2
    intro α hα
    rw [coeff_map, (mem_pow_idealOfVars_iff' _ _).1 hg α hα, map_zero]

theorem coeff_changeBase (f : R →+* S) (v : JetRing σ R d) (α : σ →₀ ℕ) (hα : α.degree ≤ d) :
    coeff α hα (changeBase f d v) = f (coeff α hα v) := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact coeff_map f g α

/-- Reduction to the origin of the parameter space. -/
def augment (σ R : Type) [CommRing R] (d : ℕ) : JetRing σ R d →+* R :=
  Ideal.Quotient.lift _ MvPolynomial.constantCoeff fun g hg ↦
    (mem_pow_idealOfVars_iff' _ _).1 hg 0 (by simp)

section Point

variable {X : Scheme} {ι : Type} {A : Over (Spec (CommRingCat.of R))}
  (V W : A.left.Opens) (z : σ → Γ(A.left, V))
  (origin : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A)

private theorem squareZeroStep (n : ℕ) :
    IsSqZeroExt (CommRingCat.ofHom (Ideal.Quotient.factorPowSucc (idealOfVars σ R) (n + 1))) where
  coe_surjective := Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
  mul_eq_zero := by
    rintro a b ha hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have ha' : a ∈ (idealOfVars σ R) ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.mp ha
    have hb' : b ∈ (idealOfVars σ R) ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.mp hb
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.pow_le_pow_right (show n + 1 + 1 ≤ (n + 1) + (n + 1) by omega)
    rw [pow_add]
    exact Ideal.mul_mem_mul ha' hb'

/-- All points of a compatible tower have the same underlying image.
A trivialization at order zero therefore works at every order. -/
theorem landsIn_jetTower (t : (d : ℕ) → Spec (CommRingCat.of (JetRing σ R d)) ⟶ X)
    (step : ∀ d, specMap (Ideal.Quotient.factorPowSucc (idealOfVars σ R) (d+1)) ≫
      t (d+1) = t d) (U : X.Opens) (hU : LandsIn (t 0) U) (d : ℕ) : LandsIn (t d) U := by
  induction d with
  | zero => exact hU
  | succ d ih => exact (squareZeroStep d).landsIn_of_comp ((step d).symm ▸ ih)

/-- The value of a chart coordinate on the universal jet is its value at the
origin plus the corresponding nilpotent variable. -/
def coordinate (d : ℕ) (i : σ) : JetRing σ R d :=
  Ideal.Quotient.mk _ (C (PointFn.ofSection (z i) _ origin.left) + MvPolynomial.X i)

private theorem step_coordinate (d : ℕ) (i : σ) :
    Ideal.Quotient.factorPowSucc (idealOfVars σ R) (d + 1) (coordinate V z origin (d + 1) i) =
      coordinate V z origin d i := rfl

private abbrev ChartJet (d : ℕ) :=
  {y : Over.mk (specMap (algebraMap R (JetRing σ R d))) ⟶ A //
    LandsIn y.left V ∧ LandsIn y.left W ∧
      specMap (augment σ R d) ≫ y.left = origin.left ∧
      ∀ i, PointFn.ofSection (z i) _ y.left = coordinate V z origin d i}

private theorem initialChartJet (hV : LandsIn origin.left V) (hW : LandsIn origin.left W) :
    Nonempty (ChartJet V W z origin 0) := by
  let π := specMap (algebraMap R (JetRing σ R 0))
  let t : Over.mk π ⟶ A := Over.homMk (π ≫ origin.left) (by simp [Category.assoc])
  have base : specMap (augment σ R 0) ≫ π = 𝟙 _ := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact MvPolynomial.constantCoeff_C σ a
  refine ⟨⟨t, hV.comp _, hW.comp _, ?_, fun i ↦ ?_⟩⟩
  · change specMap _ ≫ π ≫ origin.left = _
    rw [← Category.assoc, base, Category.id_comp]
  have h := PointFn.isRegularOn_ofSection (z i) (CommRingCat.ofHom
    (algebraMap R (JetRing σ R 0))) origin.left hV
  change PointFn.ofSection (z i) _ (π ≫ origin.left) = _
  rw [h]
  have x0 : Ideal.Quotient.mk ((idealOfVars σ R) ^ (0 + 1)) (MvPolynomial.X i) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact Ideal.subset_span ⟨i, rfl⟩
  simp only [coordinate, map_add, x0, add_zero]
  rfl

private theorem extendChartJet (chart : IsEtaleChart A.hom V z) {d : ℕ}
    (x : ChartJet V W z origin d) :
    ∃ x' : ChartJet V W z origin (d + 1),
      specMap (Ideal.Quotient.factorPowSucc (idealOfVars σ R) (d + 1)) ≫ x'.1.left = x.1.left := by
  rcases x with ⟨y, hyV, hyW, hy0, hcoords⟩
  let ψ := CommRingCat.ofHom (Ideal.Quotient.factorPowSucc (idealOfVars σ R) (d + 1))
  have : IsSqZeroExt ψ := squareZeroStep d
  let t := specMap (algebraMap R (JetRing σ R (d + 1)))
  have hbase : y.left ≫ A.hom = Spec.map ψ ≫ t := by
    rw [y.w]
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext1 r
    rfl
  have hl : ψ ∘ coordinate V z origin (d + 1) =
      (fun s ↦ PointFn.ofSection s _ y.left) ∘ z := by
    funext i
    exact (step_coordinate V z origin d i).trans (hcoords i).symm
  obtain ⟨y', ⟨hred, hx⟩, _⟩ := chart (ψ := ψ) (t := t) y.left _ hyV hbase hl
  have aug : specMap (augment σ R (d + 1)) = specMap (augment σ R d) ≫ Spec.map ψ := by
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  refine ⟨⟨y', (squareZeroStep d).landsIn_of_comp (hred ▸ hyV),
    (squareZeroStep d).landsIn_of_comp (hred ▸ hyW), ?_, congrFun hx⟩, hred⟩
  rw [aug, Category.assoc, hred, hy0]

/-- One system of points in the chosen étale coordinates, compatible at all
orders and staying inside the prescribed trivializing open. -/
theorem exists_jetTower (chart : IsEtaleChart A.hom V z)
    (hV : LandsIn origin.left V) (hW : LandsIn origin.left W) :
    ∃ y : (d : ℕ) → Over.mk (specMap (algebraMap R (JetRing σ R d))) ⟶ A,
      (∀ d, LandsIn (y d).left V ∧ LandsIn (y d).left W ∧
        specMap (augment σ R d) ≫ (y d).left = origin.left ∧
        ∀ i, PointFn.ofSection (z i) _ (y d).left = coordinate V z origin d i) ∧
      ∀ d, specMap (Ideal.Quotient.factorPowSucc (idealOfVars σ R) (d + 1)) ≫
        (y (d+1)).left = (y d).left := by
  let x : (d : ℕ) → ChartJet V W z origin d := Nat.rec
    (Classical.choice (initialChartJet V W z origin hV hW))
    (fun _ a ↦ (extendChartJet V W z origin chart a).choose)
  exact ⟨fun d ↦ (x d).1, fun d ↦ (x d).2,
    fun d ↦ (extendChartJet V W z origin chart (x d)).choose_spec⟩

/-- Construct a point of the actual scheme over each finite jet ring, by lifting
the origin through the successive square-zero quotients in its étale chart.
The point remains in any prescribed trivializing open `W` of the origin. -/
theorem exists_jetPoint (chart : IsEtaleChart A.hom V z)
    (hV : LandsIn origin.left V) (hW : LandsIn origin.left W) (d : ℕ) :
    ∃ y : Over.mk (specMap (algebraMap R (JetRing σ R d))) ⟶ A,
      LandsIn y.left V ∧ LandsIn y.left W ∧
      specMap (augment σ R d) ≫ y.left = origin.left ∧
      ∀ i, PointFn.ofSection (z i) _ y.left = coordinate V z origin d i := by
  obtain ⟨y, hy, _⟩ := exists_jetTower V W z origin chart hV hW
  exact ⟨y d, hy d⟩


/-- A finite neighbourhood whose chart reads all the variables is embedded in
the level scheme; the coordinate readings and the structural map distinguish
every pair of ring-valued points. -/
theorem mono_jetPoint_of_coordinates
    (y : Over.mk (specMap (algebraMap R (JetRing σ R d))) ⟶ A) (hy : LandsIn y.left V)
    (hz : ∀ i, PointFn.ofSection (z i) _ y.left = coordinate V z origin d i) : Mono y.left := by
  constructor
  intro Z f g heq
  apply hom_ext_of_points
  intro B t
  let φ := Spec.preimage (t ≫ f)
  let ψ := Spec.preimage (t ≫ g)
  have eqn : Spec.map φ ≫ y.left = Spec.map ψ ≫ y.left := by
    simpa only [φ, ψ, Spec.map_preimage, Category.assoc] using congrArg (t ≫ ·) heq
  have bases : CommRingCat.ofHom (algebraMap R (JetRing σ R d)) ≫ φ =
      CommRingCat.ofHom (algebraMap R (JetRing σ R d)) ≫ ψ := by
    apply Spec.map_injective
    simpa only [Spec.map_comp, Category.assoc, y.w, Over.mk_hom, specMap] using congrArg (· ≫ A.hom) eqn
  have scal (r : R) : φ (algebraMap R (JetRing σ R d) r) = ψ (algebraMap R (JetRing σ R d) r) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom bases) r
  have coords (i : σ) := congrArg (PointFn.ofSection (z i) B) eqn
  have polys : φ.hom.comp (Ideal.Quotient.mk _) = ψ.hom.comp (Ideal.Quotient.mk _) := by
    apply MvPolynomial.ringHom_ext scal
    intro i
    have h := coords i
    rw [PointFn.isRegularOn_ofSection (z i) φ y.left hy, PointFn.isRegularOn_ofSection (z i) ψ y.left hy,
      hz i] at h
    let C₀ := algebraMap R (JetRing σ R d) (PointFn.ofSection (z i) _ origin.left)
    let ξ := Ideal.Quotient.mk ((idealOfVars σ R) ^ (d+1)) (MvPolynomial.X i)
    have read : coordinate V z origin d i = C₀ + ξ :=
      map_add (Ideal.Quotient.mk _) _ _
    rw [read] at h
    change φ.hom (C₀ + ξ) = ψ.hom (C₀ + ξ) at h
    have sum := (φ.hom.map_add' C₀ ξ).symm.trans (h.trans (ψ.hom.map_add' C₀ ξ))
    exact add_left_cancel ((congrArg (· + φ ξ) (scal _)).symm.trans sum)
  have maps : φ = ψ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun polys v
  simpa only [φ, ψ, Spec.map_preimage] using congrArg Spec.map maps

end Point

end New.IntegralSectionJets

end
