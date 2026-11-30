import Lib.GroupScheme.Raynaud.IntegralCartierCharacter
import Lib.GroupScheme.Raynaud.AffineVector
import Lib.GroupScheme.Raynaud.PrimeKernel
import Lib.CM.Integrality.RaynaudKernelCharacters
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Compatible Cartier characters on finite flat torsion subgroups -/

noncomputable section

namespace New.Raynaud

open CategoryTheory AlgebraicGeometry Module MonoidalCategory New.Variety
open scoped Classical TensorProduct

/-- Complex-valued multiplicative characters extend through an embedding of
abelian groups. The roots of complex units give the required divisibility. -/
theorem extend_complex_character {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (inc : X →+ Y) (inj : Function.Injective inc) (χ : AddChar X ℂ) :
    ∃ ψ : AddChar Y ℂ, ∀ x, ψ (inc x) = χ x := by
  let : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a ↦ by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have nz : z ≠ 0 := by
      intro h
      exact a.toMul.ne_zero (by simpa [h,hn] using hz.symm)
    exact ⟨Additive.ofMul (Units.mk0 z nz), congrArg Additive.ofMul (Units.ext hz)⟩
  let := AddGroup.divisibleByIntOfDivisibleByNat (Additive ℂˣ)
  let φ := χ.toMonoidHom.toHomUnits.toAdditiveRight
  obtain ⟨F,extend⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).injective.out
    inc.toIntLinearMap inj φ.toIntLinearMap
  let ψ := AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp F.toAddMonoidHom.toMultiplicativeLeft)
  exact ⟨ψ,fun x ↦ congrArg (fun z : Additive ℂˣ ↦ (z.toMul : ℂ)) (extend x)⟩

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (O : ValuationSubring K)
  (B : CommAlgCat O) [AddObj (specOver O B)] [Module.Finite O B] [Module.Flat O B]

/-- A character on the characteristic-zero points of the actual finite flat
group extends, uniquely, to its coordinate ring over the valuation ring. -/
theorem existsUnique_affine_character (χ : AddChar (specOver O K ⟶ specOver O B) K) :
    ∃! y : B, (affineCounit O B y = 1 ∧ affineComul O B y = y ⊗ₜ[O] y) ∧
      ∀ f : B →ₐ[O] K, f y = χ (specOver.map f) := by
  let := affineHopfAlgebra O B
  let G := Multiplicative (specOver O K ⟶ specOver O B)
  let e := affinePointEquiv O B K
  let := Fintype.ofFinite (B →ₐ[O] K)
  let : Fintype G := Fintype.ofEquiv _ (e.toEquiv.trans (WithConv.equiv _)).symm
  have card := finrank_eq_card_geometric_points (K := K) O (inferInstance : Mono (𝟙 (specOver O B)))
    (fun a b d ↦ ⟨a-b+d,by simp⟩)
  have rank : finrank O B = Fintype.card G :=
    card.trans ((Nat.card_congr (e.toEquiv.trans (WithConv.equiv _))).symm.trans Nat.card_eq_fintype_card)
  obtain ⟨y,⟨group,read⟩,unique⟩ := existsUnique_integral_groupLike O e.toMonoidHom e.injective rank χ.toMonoidHom
  refine ⟨y,⟨⟨group.1,group.2⟩,fun f ↦ ?_⟩,fun v hv ↦ unique v ⟨⟨hv.1.1,hv.1.2⟩,?_⟩⟩
  · have h := read (e.symm (WithConv.toConv f))
    change (e (e.symm (WithConv.toConv f))).ofConv y = χ (specOver.map f) at h
    rwa [e.apply_symm_apply] at h
  · intro g
    have eq : specOver.map (e g).ofConv = g.toAdd := congrArg Multiplicative.toAdd (e.symm_apply_apply g)
    exact (hv.2 _).trans (congrArg χ eq)

variable {A : Over (Spec (CommRingCat.of O))} [AddObj A]
  (i : specOver O B ⟶ A) [IsAdditive i] (Ψ : AddChar (specOver O K ⟶ A) K)

/-- The integral character induced by a single character of the ambient
generic points on each of its finite flat subgroup schemes. -/
def integralRestriction : B :=
  (existsUnique_affine_character O B (Ψ.compAddMonoidHom (IsAddMonHom.addMonoidHom i _))).choose

theorem integralRestriction_groupLike : affineCounit O B (integralRestriction O B i Ψ) = 1 ∧
    affineComul O B (integralRestriction O B i Ψ) =
      integralRestriction O B i Ψ ⊗ₜ[O] integralRestriction O B i Ψ :=
  (existsUnique_affine_character O B (Ψ.compAddMonoidHom (IsAddMonHom.addMonoidHom i _))).choose_spec.1.1

theorem integralRestriction_read (f : B →ₐ[O] K) :
    f (integralRestriction O B i Ψ) = Ψ (specOver.map f ≫ i) :=
  (existsUnique_affine_character O B (Ψ.compAddMonoidHom (IsAddMonHom.addMonoidHom i _))).choose_spec.1.2 f

/-- Restriction is compatible with every inclusion in the torsion tower.
The two functions agree on all generic points of the smaller subgroup. -/
theorem integralRestriction_natural (C : CommAlgCat O) [AddObj (specOver O C)] [Module.Finite O C]
    [Module.Flat O C] (j : specOver O C ⟶ A) [IsAdditive j] (t : B →ₐ[O] C)
    (square : specOver.map t ≫ i = j) :
    t (integralRestriction O B i Ψ) = integralRestriction O C j Ψ := by
  by_contra ne
  obtain ⟨f,detect⟩ := New.Variety.cartier K (inferInstance : Mono (𝟙 (specOver O C)))
    (fun a b d ↦ ⟨a-b+d,by simp⟩) (sub_ne_zero.mpr ne)
  apply detect
  rw [map_sub,sub_eq_zero,← AlgHom.comp_apply,integralRestriction_read,integralRestriction_read,
    ← specOver.map_comp, Category.assoc, square]

/-- The restrictions of one ambient character on the actual scalar kernels.
The transition map is the pullback of the inclusion A[pⁿ] → A[pⁿ⁺¹]. -/
structure CartierTorsionTower {S : Type} [CommRing S]
    (A : Over (Spec (CommRingCat.of O))) [AddObj A] [ModuleObj S A] (p : ℕ)
    (Ψ : AddChar (specOver O K ⟶ A) K) where
  ring : ℕ → CommAlgCat O
  inclusion (n : ℕ) : specOver O (ring n) ⟶ A
  group (n : ℕ) : AddObj (specOver O (ring n))
  kernel (n : ℕ) : New.Variety.IsFiniteKernelRing (((p : S) ^ n) • 𝟙 A) (ring n) (inclusion n)
  finite (n : ℕ) : Module.Finite O (ring n)
  flat (n : ℕ) : Module.Flat O (ring n)
  additive (n : ℕ) : letI := group n; IsAdditive (inclusion n)
  transition (n : ℕ) : ring (n+1) →ₐ[O] ring n
  inclusion_comp (n : ℕ) : specOver.map (transition n) ≫ inclusion (n+1) = inclusion n
  character (n : ℕ) : ring n
  groupLike (n : ℕ) : letI := group n
    affineCounit O (ring n) (character n) = 1 ∧
      affineComul O (ring n) (character n) = character n ⊗ₜ[O] character n
  restriction (n : ℕ) : transition n (character (n+1)) = character n
  read (n : ℕ) (f : ring n →ₐ[O] K) : f (character n) = Ψ (specOver.map f ≫ inclusion n)
  root (n : ℕ) : character n ^ (p ^ n) = 1

/-- The isogenies give finite flat kernel rings at every level. The inclusion
and the transition on characters are constructed from the two universal
properties, with no prior choice of compatible levels or roots. -/
theorem nonempty_cartierTorsionTower {S : Type} [CommRing S]
    (A : Over (Spec (CommRingCat.of O))) [AddObj A] [ModuleObj S A] [IsSeparated A.hom] (p : ℕ)
    (isog : ∀ n : ℕ, IsIsogeny (((p : S) ^ n) • 𝟙 A))
    (Ψ : AddChar (specOver O K ⟶ A) K) : Nonempty (CartierTorsionTower (S := S) O A p Ψ) := by
  have levels (n : ℕ) : ∃ (C : CommAlgCat O) (j : specOver O C ⟶ A) (_ : AddObj (specOver O C)),
      IsFiniteKernelRing (((p : S) ^ n) • 𝟙 A) C j ∧ Module.Finite O C ∧ Module.Flat O C ∧ IsAdditive j := by
    have := isog n
    obtain ⟨C,j,ker⟩ := exists_finite_kernel_ring (f := ((p : S) ^ n) • 𝟙 A) inferInstance
    have := ker.isClosedImmersion
    have := Over.mono_of_mono_left j
    let I := Ideal.span ({(p : S) ^ n} : Set S)
    have represents : RepresentsIdealKernel I j := represents_span _ ker
    let group := idealKernelAddObj I represents
    obtain ⟨_,linear,_⟩ := idealKernel_residueAction I represents
    exact ⟨C,j,group,ker,ker.finite,ker.flat,linear⟩
  choose C j group ker fin flat linear using levels
  let (n : ℕ) : AddObj (specOver O (C n)) := group n
  let (n : ℕ) : Module.Finite O (C n) := fin n
  let (n : ℕ) : Module.Flat O (C n) := flat n
  let (n : ℕ) : IsAdditive (j n) := linear n
  have transitions (n : ℕ) : ∃ t : C (n+1) →ₐ[O] C n, specOver.map t ≫ j (n+1) = j n := by
    have kill : (p : S) ^ n • j n = 0 := by simpa using (ker n).comp_eq_zero
    obtain ⟨t,ht⟩ := (ker (n+1)).exists_comp_eq (j n) (by simp [pow_succ',mul_smul,kill])
    obtain ⟨f,rfl⟩ := specOver.map_bijective.surjective t
    exact ⟨f,ht⟩
  choose t ht using transitions
  refine ⟨⟨C,j,group,ker,fin,flat,linear,t,ht,fun n ↦ integralRestriction O (C n) (j n) Ψ,
    fun n ↦ integralRestriction_groupLike O (C n) (j n) Ψ,
    fun n ↦ integralRestriction_natural O (C (n+1)) (j (n+1)) Ψ (C n) (j n) (t n) (ht n),
    fun n ↦ integralRestriction_read O (C n) (j n) Ψ,?_⟩⟩
  intro n
  by_contra ne
  obtain ⟨f,detect⟩ := New.Variety.cartier K (inferInstance : Mono (𝟙 (specOver O (C n))))
    (fun a b d ↦ ⟨a-b+d,by simp⟩) (sub_ne_zero.mpr ne)
  apply detect
  rw [map_sub, map_pow, map_one, integralRestriction_read, ← Ψ.map_nsmul_eq_pow]
  have kill : (p : S) ^ n • j n = 0 := by simpa using (ker n).comp_eq_zero
  have hz : p ^ n • (specOver.map f ≫ j n) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul S, Nat.cast_pow, ← ModuleObj.comp_smul, kill]
    simp
  rw [hz, Ψ.map_zero_eq_one, sub_self]

end New.Raynaud
