import New.Congruences.FirstOrder.RitterWeissRealCharacter
import New.Congruences.FirstOrder.RitterWeissArithmeticUnits
import New.Congruences.FirstOrder.RitterWeissUnitPlaceEquiv

/-! # Galois-equivariant real character of the arithmetic differential kernel -/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField LinearMap
open scoped NumberField.AdeleRing Classical DiscreteCoefficients MonoidAlgebra TensorProduct

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (B : Finset (FinPlace K)) (T : Set (FinPlace K))
variable (i₀ : B ⊕ (Finset.univ : Finset (InfinitePlace K)))
  (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
  (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
  (hBT : Disjoint (B : Set (FinPlace K)) T)
local notation "arch" => (Finset.univ : Finset (InfinitePlace K))
local notation "G" => K ≃ₐ[F] K
private abbrev allArch (g : G) (w : InfinitePlace K) (_ : w ∈ arch) : g • w ∈ arch := Finset.mem_univ _
private abbrev offArch (w : InfinitePlace K) (h : w ∉ arch) : w.IsComplex := (h (Finset.mem_univ _)).elim

local notation "S" => orbitDecomposition (F := F) B arch i₀
local notation "emb" => orbitEmbedding (F := F) B arch i₀
local notation "residual" => localizedResidualCoefficient B arch T hB (allArch (F := F)) hT offArch
local notation "divs" => exceptionalDegreeZeroEquiv (F := F) B arch i₀ hB (allArch (F := F))
local notation "roster" => exceptionalCosetEquiv (F := F) B arch i₀ hB (allArch (F := F))
local notation "dg" => ker (totalPlaceDegree S)
local notation "sg(" g ")" => MonoidAlgebra.of ℤ G g

/-- The actual place coordinates of the realified augmentation kernel. -/
def arithmeticPlaceValues : (ℝ ⊗[ℤ] dg) →ₗ[ℝ] (B ⊕ arch → ℝ) :=
  realPlaceValues.comp (LinearEquiv.baseChange ℤ ℝ _ _ (divs)).toLinearMap

theorem arithmeticPlaceValues_injective : Function.Injective (arithmeticPlaceValues (F := F) B i₀ hB) := by
  exact (realPlaceValues_injective i₀).comp
    (LinearEquiv.baseChange ℤ ℝ _ _ (exceptionalDegreeZeroEquiv (F := F) B _ i₀ hB (allArch (F := F)))).injective


theorem arithmeticPlaceValues_translate (g : G) (x : ℝ ⊗[ℤ] dg) (v : B ⊕ arch) :
    arithmeticPlaceValues (F := F) B i₀ hB ((Algebra.lsmul ℤ ℤ dg sg(g)).baseChange ℝ x) (unitPlacePerm B hB g v) =
      arithmeticPlaceValues (F := F) B i₀ hB x v := by
  induction x with
  | tmul a x =>
    obtain ⟨⟨j,v⟩,rfl⟩ := (roster).surjective v
    have he : unitPlacePerm B hB g (roster ⟨j,v⟩) = roster ⟨j,g • v⟩ := by
      apply indexedPlace_injective B arch
      rw [indexedPlace_unitPlacePerm, exceptionalCosetEquiv_smul]
    rw [he, baseChange_tmul, Algebra.lsmul_apply]
    change a * ((exceptionalDivisors B arch i₀ hB (allArch (F := F)) (sg(g) • x.val) (roster ⟨j,g • v⟩) : ℤ) : ℝ) = _
    rw [exceptionalDivisors_translate, inv_smul_smul]
    rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

variable (z : New.Z2 (galoisClassRep F K))
  (p : ∀ j, New.Z2 (orbitLocalRep (F := F) B Finset.univ i₀ j))
  (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (orbitDecomposition (F := F) B Finset.univ i₀ j))
    (orbitEmbedding (F := F) B Finset.univ i₀ j))
private abbrev localUp (j : exceptionalOrbits (F := F) B arch) := (Rep.ind ((S) j).subtype (Rep.of (action (p j)))).ρ.asModule
private abbrev localDown (j : exceptionalOrbits (F := F) B arch) := (Rep.ind ((S) j).subtype (Rep.of (Representation.leftRegular ℤ ((S) j)))).ρ.asModule
local instance : ∀ j, AddCommGroup (localUp B i₀ p j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[G] (localUp B i₀ p j) := fun _ ↦ inferInstance
local instance : ∀ j, AddCommGroup (localDown (F := F) B i₀ j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[G] (localDown (F := F) B i₀ j) := fun _ ↦ inferInstance
local notation "old" => localGlobalSquare z S p emb h residual
local notation "units" => arithmeticUnitKernelEquiv (F := F) B T i₀ hB hT hBT z p h
variable (hfin : T.Finite) (hfree : Module.Free ℤ (New.BrumerStark.sUnits K B T))

/-- The regulator of the actual idèlic kernel, with the place quotient
of the same comparison square as codomain. -/
def arithmeticKernelRegulator : (ℝ ⊗[ℤ] ker (kernelDifferential old)) ≃ₗ[ℝ] (ℝ ⊗[ℤ] dg) :=
  ((LinearEquiv.baseChange ℤ ℝ _ _ (units)).trans (smoothedUnitPlaceEquiv B T hBT hfin hfree)).trans
    (LinearEquiv.baseChange ℤ ℝ _ _ (divs)).symm


local notation "reg" => arithmeticKernelRegulator (F := F) B T i₀ hB hT hBT z p h hfin hfree

private theorem regulator_read (x : ker (kernelDifferential old)) :
    arithmeticPlaceValues (F := F) B i₀ hB (reg (1 ⊗ₜ[ℤ] x)) = unitPlaceReading B ((units) x).val.toMul.val := by
  change realPlaceValues ((LinearEquiv.baseChange ℤ ℝ _ _ (divs))
    ((LinearEquiv.baseChange ℤ ℝ _ _ (divs)).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact smoothedUnitPlaceEquiv_read B T hBT hfin hfree _

private theorem intertwines_of_generators {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (e : (ℝ ⊗[ℤ] M) ≃ₗ[ℝ] (ℝ ⊗[ℤ] N)) (p : M →ₗ[ℤ] M) (q : N →ₗ[ℤ] N)
    (he : ∀ u, e (1 ⊗ₜ[ℤ] p u) = q.baseChange ℝ (e (1 ⊗ₜ[ℤ] u))) (x : ℝ ⊗[ℤ] M) :
    e (p.baseChange ℝ x) = q.baseChange ℝ (e x) := by
  induction x with
  | tmul a u =>
    rw [baseChange_tmul, TensorProduct.tmul_eq_smul_one_tmul,
      show a ⊗ₜ[ℤ] u = a • ((1 : ℝ) ⊗ₜ[ℤ] u) from TensorProduct.tmul_eq_smul_one_tmul a u]
    simp only [map_smul, he]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The real comparison commutes with each actual field automorphism. -/
theorem arithmeticKernelRegulator_galois (g : G) (x : ℝ ⊗[ℤ] ker (kernelDifferential old)) :
    reg ((Algebra.lsmul ℤ ℤ _ sg(g)).baseChange ℝ x) =
      (Algebra.lsmul ℤ ℤ dg sg(g)).baseChange ℝ (reg x) := by
  apply intertwines_of_generators reg (Algebra.lsmul ℤ ℤ _ sg(g)) (Algebra.lsmul ℤ ℤ dg sg(g)) _ x
  intro y
  apply arithmeticPlaceValues_injective (F := F) B i₀ hB
  funext v
  obtain ⟨v,rfl⟩ := (unitPlacePerm B hB g).surjective v
  let t := unitPlacePerm B hB g v
  have readAt (u : ker (kernelDifferential old)) (a : B ⊕ arch) :=
    congrFun (regulator_read (F := F) B T i₀ hB hT hBT z p h hfin hfree u) a
  have hu := arithmeticUnitKernelEquiv_galois (F := F) B T i₀ hB hT hBT z p h g y
  exact (readAt (sg(g) • y) t).trans
    ((congrArg (fun a : Kˣ ↦ unitPlaceReading B a t) hu).trans
      ((unitPlaceReading_galois B hB g ((units) y).val.toMul.val v).trans
        ((readAt y v).symm.trans
          (arithmeticPlaceValues_translate (F := F) B i₀ hB g (reg (1 ⊗ₜ[ℤ] y)) v).symm)))


include hBT hfin hfree in
/-- The real character of the integral differential kernel is the character
of degree-zero divisors on exactly the exceptional places. -/
theorem arithmeticKernel_place_character :
    SameRealCharacter G (ker (kernelDifferential old)) dg :=
  ⟨reg, fun g ↦ LinearMap.ext (arithmeticKernelRegulator_galois
    (F := F) B T i₀ hB hT hBT z p h hfin hfree g)⟩

end New.OddPart.RitterWeiss.Tate
