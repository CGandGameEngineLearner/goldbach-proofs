import Lib.Shimura.HeckeTower.Model
import New.Derivatives.Sharpness.TameCubicalPullback

/-! # The signed finite displacements in the conjugate ideal kernel -/

noncomputable section
namespace New.LevelPrimeJetImage
open NumberField Space stdLattice Variety
open scoped Classical
variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {ε : n → ℤˣ} {ε' : n' → ℤˣ} (V : Space E n ε) (V' : Space E n' ε')
  (𝔪 : Modulus E)

/-- The displacement of a residue label is additive modulo the integral finite
period lattice, including when the chosen lift of zero is nonzero. -/
def tameResidueClass {N : Type} (𝔪 : Modulus E) : (N → 𝔪.ResidueRing) →+ AdelicTorsion E N :=
  AddMonoidHom.mk' (fun a ↦ torsionClass (tameVacuumShift 𝔪 a)) (by
    intro a b
    rw [← map_add]
    refine torsionClass_eq_iff.mpr fun i ↦ ?_
    let u (x : N → 𝔪.ResidueRing) := (𝔪.reduction_surjective (x i)).choose
    have hu (x) : 𝔪.reduction (u x) = x i := (𝔪.reduction_surjective (x i)).choose_spec
    have modzero : 𝔪.reduction (u (a+b) - (u a + u b)) = 0 := by
      simp only [map_sub, map_add, hu, Pi.add_apply, sub_self]
    have mem := star_mem_Ô (mul_mem (idem_mem_Ô 𝔪.places)
      ((𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).mp modzero))
    change star (idem 𝔪.places * (𝔪.generator⁻¹.val * (u (a+b) : 𝔸f E))) -
      (star (idem 𝔪.places * (𝔪.generator⁻¹.val * (u a : 𝔸f E))) +
       star (idem 𝔪.places * (𝔪.generator⁻¹.val * (u b : 𝔸f E)))) ∈ _
    simpa only [AddSubgroupClass.coe_sub, (show ((u a + u b : Ô E) : 𝔸f E) = (u a : 𝔸f E) + u b from rfl), mul_sub, mul_add,
      star_sub, star_add] using mem)

omit [WeilData E] in
/-- Distinct labels have distinct adelic displacements even when their
particular rational or integral representatives were chosen independently. -/
theorem tameResidueClass_injective {N : Type} :
    Function.Injective (tameResidueClass (N := N) 𝔪) := by
  apply (injective_iff_map_eq_zero _).2
  intro a eqn
  have mem := torsionClass_eq_zero.mp eqn
  ext i
  let u := (𝔪.reduction_surjective (a i)).choose
  have hi := star_mem_Ô (mem i)
  change star (star (idem 𝔪.places * (𝔪.generator⁻¹.val * (u : 𝔸f E)))) ∈ Ô E at hi
  rw [star_star, mul_left_comm] at hi
  let e : Ô E := ⟨idem 𝔪.places, idem_mem_Ô _⟩
  have zero := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem (e * u)).mpr hi
  rw [𝔪.reduction_idem_mul] at zero
  exact (𝔪.reduction_surjective (a i)).choose_spec.symm.trans zero

/-- The actual rational representative for the Weil translate reads the
same additive, marked finite class. -/
theorem tameRepresentative_class (a : n' × n → 𝔪.ResidueRing) :
    torsionClass (finiteImage (tameRepresentative V V' 𝔪 a)) = tameResidueClass 𝔪 a :=
  torsionClass_eq_iff.mpr
    (exists_finiteImage_approx (V.hom V').vacElem_mem_finitePart (tameVacuumShift 𝔪 a)).choose_spec.1

omit [WeilData E] in
/-- Any integral lift gives the same half-supported displacement. -/
theorem tameResidueClass_of_lift {N : Type} (a : N → 𝔪.ResidueRing)
    (u : N → Ô E) (lift : ∀ i, 𝔪.reduction (u i) = a i) :
    tameResidueClass 𝔪 a =
      torsionClass (fun i ↦ star (idem 𝔪.places * (𝔪.generator⁻¹.val * (u i : 𝔸f E)))) := by
  apply torsionClass_eq_iff.mpr
  intro i
  let x := (𝔪.reduction_surjective (a i)).choose
  have hz : 𝔪.reduction (x - u i) = 0 := by
    rw [map_sub, lift, (𝔪.reduction_surjective (a i)).choose_spec, sub_self]
  have hi := star_mem_Ô (mul_mem (idem_mem_Ô 𝔪.places)
    ((𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).mp hz))
  change star (idem 𝔪.places * (𝔪.generator⁻¹.val * (x : 𝔸f E))) -
    star (idem 𝔪.places * (𝔪.generator⁻¹.val * (u i : 𝔸f E))) ∈ Ô E
  simpa only [AddSubgroupClass.coe_sub, mul_sub, star_sub] using hi

omit [WeilData E] in
/-- Multiplication by a global integer on labels is the conjugate CM action
on the actual tame Weil displacement. -/
theorem tameResidueClass_mul {N : Type} (a : 𝓞 E) (b : N → 𝔪.ResidueRing) :
    tameResidueClass 𝔪 (fun i ↦ Ideal.Quotient.mk 𝔪.ideal a * b i) =
      star a • tameResidueClass 𝔪 b := by
  let u i := (𝔪.reduction_surjective (b i)).choose
  let r := algebraMap (𝓞 E) (Ô E) a
  have lift i : 𝔪.reduction (r * u i) = Ideal.Quotient.mk 𝔪.ideal a * b i := by
    rw [map_mul, Modulus.reduction_algebraMap, (𝔪.reduction_surjective (b i)).choose_spec]
  rw [tameResidueClass_of_lift 𝔪 _ _ lift]
  change _ = star a • torsionClass (tameVacuumShift 𝔪 b)
  rw [← map_smul]
  apply congrArg torsionClass
  funext i
  change star (idem 𝔪.places * (𝔪.generator⁻¹.val * ((r : 𝔸f E) * (u i : 𝔸f E)))) =
    algebraMap E (𝔸f E) (star (a : E)) * star (idem 𝔪.places * (𝔪.generator⁻¹.val * (u i : 𝔸f E)))
  rw [← star_algebraMap_finAdele]
  change star _ = star (r : 𝔸f E) * star _
  rw [← star_mul']
  congr 1
  ring

omit [WeilData E] in
/-- The actual Weil displacements of rank-one residue characters enumerate
the entire conjugate ideal kernel, with their prescribed signs. -/
theorem exists_tameAdjointEquiv :
    ∃ e : 𝔪.ResidueRing ≃+ Submodule.torsionBySet (𝓞 E) (AdelicTorsion E Unit) (starIdeal 𝔪.ideal),
      (∀ x, (e x).val = -tameResidueClass 𝔪 (fun _ ↦ x)) ∧
      ∀ a x, e (Ideal.Quotient.mk 𝔪.ideal a * x) = star a • e x := by
  let T := Submodule.torsionBySet (𝓞 E) (AdelicTorsion E Unit) (starIdeal 𝔪.ideal)
  let f := -(tameResidueClass (N := Unit) 𝔪).comp (AddMonoidHom.pi fun _ ↦ AddMonoidHom.id 𝔪.ResidueRing)
  have act (a : 𝓞 E) (x : 𝔪.ResidueRing) : f (Ideal.Quotient.mk 𝔪.ideal a * x) = star a • f x := by
    change -tameResidueClass 𝔪 (fun _ ↦ Ideal.Quotient.mk 𝔪.ideal a * x) = star a • -tameResidueClass 𝔪 (fun _ ↦ x)
    rw [tameResidueClass_mul 𝔪 a (fun _ ↦ x), smul_neg]
  have mem (x) : f x ∈ T := by
    apply (Submodule.mem_torsionBySet_iff _ _).mpr
    intro a
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_starIdeal_iff.mp a.property)
    simpa [hz] using (act (star a.val) x).symm
  let z := f.codRestrict T.toAddSubgroup mem
  have card : Nat.card T = 𝔪.ideal.absNorm := by
    simpa [T, absNorm_starIdeal] using New.card_torsionBySet_adelicTorsion (n := Unit) (starIdeal_ne_bot 𝔪.ne_bot)
  have : Finite 𝔪.ResidueRing := Ideal.finiteQuotientOfFreeOfNeBot _ 𝔪.ne_bot
  have : Finite T := Nat.finite_of_card_ne_zero (card.trans_ne (by simpa using 𝔪.ne_bot))
  have inj : Function.Injective z := by
    intro a b h
    have e : -tameResidueClass 𝔪 (fun _ : Unit ↦ a) = -tameResidueClass 𝔪 (fun _ ↦ b) := congrArg Subtype.val h
    exact congrFun (tameResidueClass_injective 𝔪 (neg_injective e)) ()
  let e := AddEquiv.ofBijective z ((Nat.bijective_iff_injective_and_card z).mpr
    ⟨inj, (Ideal.absNorm_eq_natCard _).symm.trans card.symm⟩)
  exact ⟨e, fun _ ↦ rfl, fun a x ↦ Subtype.ext (act a x)⟩

end New.LevelPrimeJetImage
