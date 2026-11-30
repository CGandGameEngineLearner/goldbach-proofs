import Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
import New.Congruences.BrumerStark.HilbertOrdinaryQuotient
import New.Congruences.BrumerStark.RibetLossReadings

/-! # Arithmetic comparisons on the frame constructed by ordinary Ribet theory -/

namespace ERH.DKRibet

open New Matrix Submodule LinearMap New.OddPart.RitterWeiss
open scoped MonoidAlgebra

variable (F f v : Type) [Field F] [Algebra F Ω] (p : ℕ) [Fact p.Prime]

/-- A choice of the representations (110), a separating element, its eigenbasis and
the local ratios. All subsequent maps are evaluated on this one choice. -/
structure OrdinaryRibetFrame where
  rep : f → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)
  tau : Gal(Ω/F)
  basis : GL (Fin 2) (f → PadicAlgCl p)
  ratio : v → (f → PadicAlgCl p)ˣ

variable {F f v p}
variable {T R W : Type} [CommRing T] [CommRing R] [CommRing W] [Algebra R T]
  [Algebra T (f → PadicAlgCl p)] [Algebra R (f → PadicAlgCl p)] [IsScalarTower R T (f → PadicAlgCl p)]

namespace OrdinaryRibetFrame

variable (X : OrdinaryRibetFrame F f v p)

noncomputable abbrev matrix := inGlobalBasis (hilbertFamilyMatrix X.rep) X.basis

abbrev ratios (j : v) : f → PadicAlgCl p := X.ratio j

noncomputable abbrev lattice := ordinaryLattice (T := T) X.matrix X.ratios

/-- The actual upper-right entries lie in a finite p-adic lattice even after
changing to the separating basis. A finite product of integral matrix lattices
maps linearly onto a module containing every such entry. Adjoining the finitely
many ordinary ratios and extending scalars gives finiteness over the Hecke order. -/
theorem finite_lattice [NumberField F] [Finite f] [Finite v] [Algebra ℤ_[p] T] [IsScalarTower ℤ_[p] T (f → PadicAlgCl p)]
    (hc : ∀ i, Continuous (X.rep i)) : Module.Finite T (X.lattice (T := T)) := by
  classical
  let := Fintype.ofFinite f
  let : ThePrime p := ⟨⟩
  obtain ⟨O, ho⟩ := (Filter.eventually_all.mpr fun i ↦ eventually_exists_isLatticeIn (hc i)).exists
  choose u P hP using ho
  let A i := Matrix.piRingEquiv (X.basis⁻¹).val i * (P i).val
  let B i := ((P i)⁻¹).val * Matrix.piRingEquiv X.basis.val i
  let read : (f → Matrix (Fin 2) (Fin 2) O) →ₗ[ℤ_[p]] (f → PadicAlgCl p) :=
    { toFun := fun m i ↦ (A i * (m i).map O.val.val * B i) 0 1
      map_add' := fun m n ↦ by
        ext i
        simp [Matrix.map_add, mul_add, add_mul]
      map_smul' := fun t m ↦ by
        ext i
        change (A i * ((t • m i).map O.val.val) * B i) 0 1 = t • _
        have hmap : (t • m i).map O.val.val = t • (m i).map O.val.val := by ext; rfl
        rw [hmap, Matrix.mul_smul, Matrix.smul_mul]
        rfl }
  have hentry (g) : X.matrix g 0 1 ∈ LinearMap.range read := by
    use fun i ↦ u i g
    funext i
    have heq : ((u i g).map O.val.val) = ((P i)⁻¹).val * (X.rep i g).val * (P i).val := (hP i g).symm
    change (A i * (u i g).map O.val.val * B i) 0 1 =
      (Matrix.piRingEquiv ((X.basis⁻¹).val * hilbertFamilyMatrix X.rep g * X.basis.val) i) 0 1
    rw [heq, map_mul, map_mul]
    simp [A, B, Pi.mul_apply, Matrix.mul_assoc, hilbertFamilyMatrix]
    rfl
  have hfg : (span ℤ_[p] (Set.range (fun g ↦ X.matrix g 0 1) ∪ Set.range X.ratios)).FG := by
    rw [span_union]
    exact ((Module.Finite.fg_top.map read).of_le (by
      rw [Submodule.map_top, span_le]
      rintro _ ⟨g,rfl⟩
      exact hentry g)).sup (fg_span (Set.finite_range _))
  obtain ⟨s, hs⟩ := hfg
  apply Module.Finite.of_fg
  refine ⟨s, ?_⟩
  change span T _ = span T _
  rw [← span_span_of_tower ℤ_[p] T, hs, span_span_of_tower]

noncomputable abbrev loss (φ : T →+* W) (I : Set Gal(Ω/F)) (d : ℕ) :=
  ordinaryLoss X.matrix X.ratios φ I ((p:T)^d)

noncomputable abbrev cocycle (φ : T →+* W) (I : Set Gal(Ω/F)) (d : ℕ)
    (δ : Gal(Ω/F) →* Tˣ) (g : Gal(Ω/F)) :=
  (↑(δ g)⁻¹ : T) • (X.loss φ I d).mkQ (ordinaryEntry X.matrix X.ratios g)

noncomputable abbrev localClass (φ : T →+* W) (I : Set Gal(Ω/F)) (d : ℕ) (j : v) :=
  (X.loss φ I d).mkQ (ordinaryRatio X.matrix X.ratios j)

/-- The identities and generation obtained by the construction of the Ribet class.
They are available when verifying the arithmetic reciprocity and ordinary readings. -/
structure IsClass [NumberField F] {Q : Type} [Group Q] (weight : ℕ)
    (bad : Finset (FinPlace F)) (ψ : f → Gal(Ω/F) →* (PadicAlgCl p)ˣ)
    (a : f → FinPlace F → PadicAlgCl p) (π : Gal(Ω/F) →* Q) (q : Q)
    (A : v → ClosurePlace) (φ : T →+* W) (I : Set Gal(Ω/F)) (d : ℕ) (δ : Gal(Ω/F) →* Tˣ) : Prop where
  attached : ∀ i, IsOrdinaryHilbertRepresentation F p weight bad (ψ i) (a i) (X.rep i)
  above : π X.tau = q
  continuous : Continuous (X.cocycle φ I d δ)
  at_tau : X.cocycle φ I d δ X.tau = 0
  cocycle_law : ∀ g h, X.cocycle φ I d δ (g*h) =
    X.cocycle φ I d δ g + (↑(δ g)⁻¹ : T) • X.cocycle φ I d δ h
  unramified : ∀ g ∈ I, X.cocycle φ I d δ g = 0
  local_eq : ∀ j (g : decompGroup Gal(Ω/F) (A j)), X.cocycle φ I d δ g.val =
    (↑(δ g.val)⁻¹ : T) • (-X.localClass φ I d j) - (-X.localClass φ I d j)
  generates : span R (Set.range (X.cocycle φ I d δ) ∪ Set.range (X.localClass φ I d)) = ⊤

variable {S Δ L₀ L₁ G₀ G₁ : Type} [CommRing S] [Algebra S R] [CommGroup Δ]
  [Algebra ℤ[Δ] S] [Algebra.IsEpi ℤ[Δ] S] [Fintype v] [DecidableEq v]
  [AddCommGroup L₀] [Module S L₀] [AddCommGroup L₁] [Module S L₁]
  [AddCommGroup G₀] [Module S G₀] [AddCommGroup G₁] [Module S G₁]

/-- Reciprocity and the place lifts on the specified arithmetic Tate square. Its kernel
test uses the very cocycle constructed from the chosen Hilbert family. -/
structure TateComparison (P : TateSquare S L₀ L₁ G₀ G₁) (ray : Gal(Ω/F) →* Δ)
    (χ : Gal(Ω/F) →* Sˣ) (A : v → ClosurePlace)
    (φ : T →+* W) (I : Set Gal(Ω/F)) (d : ℕ) (δ : Gal(Ω/F) →* Tˣ) where
  gap : Sˣ
  gap_eq : (χ X.tau : S) - 1 = gap
  places : ker (onCokernels P) ≃ₗ[S] (∀ j, S ⧸ placeIdeal χ (fun j ↦ decompGroup Gal(Ω/F) (A j)) j)
  artin : ray.ker →* Multiplicative (ker P.glob ⧸ range (onKernels P))
  surjective : Function.Surjective artin
  equivariant : ∀ g z, (artin (kernelConjugate ray g z)).toAdd = (χ g : S) • (artin z).toAdd
  unramified : ∀ z ∈ artin.ker, X.cocycle φ I d δ z.val = 0
  lift : v → Nabla P
  projection : ∀ j, places (placeProjection P (lift j)) = Pi.single j 1
  snake : ∀ j (g : decompGroup Gal(Ω/F) (A j)),
    classInclusion P (artin (kernelCommutator ray X.tau g.val)⁻¹).toAdd =
      (-(gap : S)) • (((χ g.val : S) - 1) • lift j)

/-- Arithmetic maps on a single Tate square, before specializing any Hecke
family. Choose the local lifts at one representative of the separating fibre. -/
structure SquareReciprocity (P : TateSquare S L₀ L₁ G₀ G₁) (ray : Gal(Ω/F) →* Δ)
    (χ : Gal(Ω/F) →* Sˣ) (A : v → ClosurePlace) (q : Δ) (w : Sˣ) where
  places : ker (onCokernels P) ≃ₗ[S] (∀ j, S ⧸ placeIdeal χ (fun j ↦ decompGroup Gal(Ω/F) (A j)) j)
  artin : ray.ker →* Multiplicative (ker P.glob ⧸ range (onKernels P))
  onto : Function.Surjective artin
  conjugate : ∀ g z, (artin (kernelConjugate ray g z)).toAdd = (χ g : S) • (artin z).toAdd
  base : Gal(Ω/F)
  base_above : ray base = q
  lift : v → Nabla P
  projection : ∀ j, places (placeProjection P (lift j)) = Pi.single j 1
  snake : ∀ j (g : decompGroup Gal(Ω/F) (A j)),
    classInclusion P (artin (kernelCommutator ray base g.val)⁻¹).toAdd =
      (-(w : S)) • (((χ g.val : S) - 1) • lift j)

variable {P : TateSquare S L₀ L₁ G₀ G₁} {ray : Gal(Ω/F) →* Δ}
  {χ : Gal(Ω/F) →* Sˣ} {A : v → ClosurePlace} {q : Δ} {w : Sˣ}

omit [Algebra ℤ[Δ] S] [Algebra.IsEpi ℤ[Δ] S] [Fintype v]

/-- Changing the conjugation lift by a kernel element changes the Artin
commutator by the coboundary of that kernel element. -/
theorem SquareReciprocity.change_commutator (C : SquareReciprocity P ray χ A q w)
    (z : ray.ker) (t g : Gal(Ω/F)) :
    (C.artin (kernelCommutator ray (z.val*t) g)⁻¹).toAdd =
      (C.artin (kernelCommutator ray t g)⁻¹).toAdd + ((χ g : S)-1) • (C.artin z).toAdd := by
  have eq : kernelCommutator ray (z.val*t) g =
      z * kernelCommutator ray t g * (kernelConjugate ray g z)⁻¹ := by
    apply Subtype.ext
    change ((z.val*t)*g)*(g*(z.val*t))⁻¹ =
      (z.val*((t*g)*(g*t)⁻¹))*(g*z.val*g⁻¹)⁻¹
    group
  simp only [eq,map_mul,map_inv]
  change -((C.artin z).toAdd + (C.artin (kernelCommutator ray t g)).toAdd +
    -(C.artin (kernelConjugate ray g z)).toAdd) = _
  rw [C.conjugate,sub_smul,one_smul]
  change _ = -(C.artin (kernelCommutator ray t g)).toAdd + _
  abel

/-- Keeping a single commutator value at all lifts would force the local
element to act trivially on the whole class term. -/
theorem SquareReciprocity.trivial_action_of_constant_commutator
    (C : SquareReciprocity P ray χ A q w) (g : Gal(Ω/F))
    (constant : ∀ t, ray t = q →
      classInclusion P (C.artin (kernelCommutator ray t g)⁻¹).toAdd =
        classInclusion P (C.artin (kernelCommutator ray C.base g)⁻¹).toAdd)
    (y : ker P.glob ⧸ range (onKernels P)) : ((χ g : S)-1) • y = 0 := by
  obtain ⟨z,hz⟩ := C.onto (Multiplicative.ofAdd y)
  have ht : ray (z.val*C.base) = q := by rw [map_mul,z.property,one_mul,C.base_above]
  have eq := classInclusion_injective P (constant _ ht)
  rw [C.change_commutator, hz] at eq
  exact add_eq_left.mp eq

private noncomputable def SquareReciprocity.difference (C : SquareReciprocity P ray χ A q w)
    (t : Gal(Ω/F)) (ht : ray t = q) : ray.ker :=
  ⟨t*C.base⁻¹, by change ray (t*C.base⁻¹) = 1; rw [map_mul,map_inv,ht,C.base_above,mul_inv_cancel]⟩

/-- Correct the lift of each place by the same global class when the Hilbert
frame chooses a different representative above the separator. -/
noncomputable def SquareReciprocity.liftAt (C : SquareReciprocity P ray χ A q w)
    (t : Gal(Ω/F)) (ht : ray t = q) (j : v) : Nabla P :=
  C.lift j - (w⁻¹ : Sˣ) • classInclusion P (C.artin (C.difference t ht)).toAdd

theorem SquareReciprocity.projection_liftAt (C : SquareReciprocity P ray χ A q w)
    (t : Gal(Ω/F)) (ht : ray t = q) (j : v) :
    C.places (placeProjection P (C.liftAt t ht j)) = Pi.single j 1 := by
  let x := (C.artin (C.difference t ht)).toAdd
  have zero : classInclusion P x ∈ ker (placeProjection P) := by
    rw [← range_classInclusion]
    exact LinearMap.mem_range_self _ _
  change placeProjection P (classInclusion P x) = 0 at zero
  change C.places (placeProjection P (C.lift j - (↑w⁻¹ : S) • classInclusion P x)) = _
  rw [map_sub,map_smul,zero,smul_zero,sub_zero,C.projection]

theorem SquareReciprocity.snake_liftAt (C : SquareReciprocity P ray χ A q w)
    (t : Gal(Ω/F)) (ht : ray t = q) (j : v) (g : decompGroup Gal(Ω/F) (A j)) :
    classInclusion P (C.artin (kernelCommutator ray t g.val)⁻¹).toAdd =
      (-(w : S)) • (((χ g.val : S)-1) • C.liftAt t ht j) := by
  let z := C.difference t ht
  have eq : z.val * C.base = t := by change (t*C.base⁻¹)*C.base = t; simp [mul_assoc]
  have formula := C.change_commutator z C.base g.val
  rw [eq] at formula
  rw [formula,map_add,map_smul,C.snake]
  change _ = (-(w : S)) • (((χ g.val : S)-1) • (C.lift j - (↑w⁻¹ : S) • classInclusion P (C.artin z).toAdd))
  simp only [smul_sub,neg_smul,smul_comm ((χ g.val : S)-1) (↑w⁻¹ : S),
    ← mul_smul (w : S) (↑w⁻¹ : S),Units.mul_inv,one_smul,sub_neg_eq_add]

/-- Only the Artin kernel test depends on the ordinary cocycle of this frame. -/
noncomputable def SquareReciprocity.atFrame {P : TateSquare S L₀ L₁ G₀ G₁} {ray : Gal(Ω/F) →* Δ}
    {χ : Gal(Ω/F) →* Sˣ} {A : v → ClosurePlace} {q : Δ} {w : Sˣ}
    (C : SquareReciprocity P ray χ A q w) (above : ray X.tau = q)
    (gap : (χ X.tau : S) - 1 = w)
    {φ : T →+* W} {I : Set Gal(Ω/F)} {d : ℕ} {δ : Gal(Ω/F) →* Tˣ}
    (unram : ∀ z ∈ C.artin.ker, X.cocycle φ I d δ z.val = 0) :
    X.TateComparison P ray χ A φ I d δ :=
  ⟨w,gap,C.places,C.artin,C.onto,C.conjugate,unram,C.liftAt X.tau above,C.projection_liftAt X.tau above,C.snake_liftAt X.tau above⟩

end OrdinaryRibetFrame
end ERH.DKRibet
