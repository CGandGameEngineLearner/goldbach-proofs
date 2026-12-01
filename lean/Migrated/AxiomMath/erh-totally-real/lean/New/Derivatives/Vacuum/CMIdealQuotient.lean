import New.Derivatives.Vacuum.CMIdealPeriodMaps
import New.Derivatives.Vacuum.AbelianPower
import Lib.Shimura.AbelianScheme.GlobalCMScalarIsogeny

/-! # Quotients of an abelian scheme by the torsion of an arbitrary nonzero CM ideal -/

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry NumberField New New.Variety
open scoped nonZeroDivisors

namespace ERH.VacuumDescent.CubicalFibreModel

variable {E : Type} [Field E] [NumberField E]

/-- The two generators of the ideal give an integral idempotent, a column for the
quotient, and a row for the reverse isogeny. -/
private theorem ideal_quotient_matrix (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) :
    ∃ (a c : Fin 2 → 𝓞 E) (d : Matrix (Fin 2) (Fin 2) (𝓞 E)),
      (∀ j, a j ∈ I) ∧ (∀ z ∈ I, ∃ u : Fin 2 → 𝓞 E, ∑ j, u j * a j = z) ∧
      d * d = d ∧ (∀ i, ∑ j, d i j * a j = a i) ∧ ∑ j, c j * a j = I.absNorm ∧
      ∀ i j, a i * c j = I.absNorm * d i j := by
  obtain ⟨a, b, ha, hb, one⟩ := ideal_dual_pair I hI
  let J : FractionalIdeal (𝓞 E)⁰ E := I
  have hn : J ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hI
  have integral (j : Fin 2) (z : I) : ∃ t : 𝓞 E, (t : E) = b j * z.val :=
    (FractionalIdeal.mem_one_iff _).mp ((FractionalIdeal.mem_inv_iff hn).mp (hb j) _
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨z.val, z.property, rfl⟩))
  choose t ht using integral
  let c (j : Fin 2) := t j ⟨I.absNorm, I.absNorm_mem⟩
  let d : Matrix (Fin 2) (Fin 2) (𝓞 E) := Matrix.of fun i j ↦ t j ⟨a i, ha i⟩
  have hd (i j) : (d i j : E) = b j * a i := ht j _
  have hc (j) : (c j : E) = b j * I.absNorm := by simpa [c] using ht j ⟨I.absNorm, I.absNorm_mem⟩
  rw [Fin.sum_univ_two] at one
  refine ⟨a, c, d, ha, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨fun j ↦ t j ⟨z, hz⟩, RingOfIntegers.coe_injective ?_⟩
    simp only [Fin.sum_univ_two, map_add, map_mul, ht]
    linear_combination (z : E) * one
  · ext i j
    change ((∑ l, d i l * d l j : 𝓞 E) : E) = d i j
    simp only [Fin.sum_univ_two, map_add, map_mul, hd]
    linear_combination (a i : E) * b j * one
  · intro i
    apply RingOfIntegers.coe_injective
    simp only [Fin.sum_univ_two, map_add, map_mul, hd]
    linear_combination (a i : E) * one
  · apply RingOfIntegers.coe_injective
    simp only [Fin.sum_univ_two, map_add, map_mul, hc, map_natCast]
    linear_combination (I.absNorm : E) * one
  · intro i j
    apply RingOfIntegers.coe_injective
    simp only [map_mul, hd, hc, map_natCast]
    ring

/-- For every nonzero integral ideal the Serre construction gives an order-linear
isogeny with precisely the ideal torsion as its scheme-theoretic kernel. Its reverse
isogeny composes with it in either order to multiplication by the absolute norm. -/
theorem exists_integralIdealQuotient {S : Scheme} [IsLocallyNoetherian S]
    (A : Over S) [IsAbelianScheme A] [ModuleObj (𝓞 E) A] (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) :
    ∃ (B : Over S) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 E) B) (q : A ⟶ B) (r : B ⟶ A),
      IsLinear (R := 𝓞 E) q ∧ IsLinear (R := 𝓞 E) r ∧ IsIsogeny q ∧ IsIsogeny r ∧
      q ≫ r = I.absNorm • 𝟙 A ∧ r ≫ q = I.absNorm • 𝟙 B ∧
      ∀ {T : Over S} (x : T ⟶ A), x ≫ q = 0 ↔ x ∈ Submodule.torsionBySet (𝓞 E) (T ⟶ A) I := by
  classical
  obtain ⟨a, c, d, ha, gen, dsq, da, ca, ac⟩ := ideal_quotient_matrix I hI
  let φ (z : 𝓞 E) := matEnd (X := A) (z • d)
  have add (x y : 𝓞 E) : φ (x + y) = φ x + φ y := by simp only [φ, add_smul, matEnd_add]
  have mul (x y : 𝓞 E) : φ (x * y) = φ y ≫ φ x := by
    change matEnd _ = matEnd _ ≫ matEnd _
    rw [← matEnd_mul, Matrix.smul_mul, Matrix.mul_smul, dsq, smul_smul, mul_comm]
  obtain ⟨B, ab, ord, i, p, closed, li, lp, pi', ip, act⟩ := exists_idempotentKernel_action φ add mul
  have pi : p ≫ i = matEnd d := pi'.trans (congrArg (matEnd (X := A)) (one_smul (𝓞 E) d))
  let v := powTuple (X := A) 1 fun j ↦ a j • 𝟙 A
  let q := v ≫ p
  let u (j : Fin 2) := i ≫ powProj 1 j
  have lu (j : Fin 2) : IsAdditive (u j) := inferInstanceAs (IsAdditive (i ≫ powProj 1 j))
  let r := ∑ j, c j • u j
  have split : i ≫ matEnd d = i := by rw [← pi, ← Category.assoc, ip, Category.id_comp]
  have fixed {T : Over S} (x : T ⟶ B) (j : Fin 2) :
      ∑ l, d j l • (x ≫ u l) = x ≫ u j := by
    have row := congrArg (· ≫ powProj 1 j) (show (x ≫ i) ≫ matEnd d = x ≫ i by rw [Category.assoc, split])
    rw [comp_matEnd_proj] at row
    simpa only [Category.assoc, u] using row
  have sc {T : Over S} (x : T ⟶ B) (z : 𝓞 E) (j : Fin 2) : (z • x) ≫ u j = z • (x ≫ u j) := by
    rw [show u j = i ≫ powProj 1 j from rfl, ← Category.assoc, act, ← Category.assoc, comp_matEnd_proj]
    change (∑ l, (z * d j l) • ((x ≫ i) ≫ powProj 1 l)) = _
    simpa only [mul_smul, ← Finset.smul_sum, Category.assoc, u] using congrArg (z • ·) (fixed x j)
  have extB {T : Over S} {x y : T ⟶ B} (h : ∀ j, x ≫ u j = y ≫ u j) : x = y := by
    have eqn : x ≫ i = y ≫ i := pow_hom_ext 1 fun j ↦ by simpa only [Category.assoc, u] using h j
    simpa only [Category.assoc, ip, Category.comp_id] using congrArg (· ≫ p) eqn
  have qu (j : Fin 2) : q ≫ u j = a j • 𝟙 A := by
    change (v ≫ p) ≫ i ≫ powProj 1 j = _
    rw [Category.assoc, ← Category.assoc p, pi, ← Category.assoc, comp_matEnd_proj]
    simp only [v, powTuple_proj, smul_smul, ← Finset.sum_smul, da]
  have readq {T : Over S} (x : T ⟶ A) (j : Fin 2) : (x ≫ q) ≫ u j = a j • x := by
    rw [Category.assoc, qu, ModuleObj.comp_smul, Category.comp_id]
  have : IsAdditive q := by
    apply isAdditive_of_universal
    apply extB
    intro j
    simp only [readq, smul_add, add_comp]
  have lq : IsLinear (R := 𝓞 E) q := ⟨fun z ↦ extB fun j ↦ by
    rw [readq, sc, qu, smul_comm]⟩
  have readr {T : Over S} (x : T ⟶ B) : x ≫ r = ∑ j, c j • (x ≫ u j) := by simp only [r, comp_finsetSum, ModuleObj.comp_smul]
  have : IsAdditive r := by
    apply isAdditive_of_universal
    simp only [readr, add_comp, smul_add, Finset.sum_add_distrib]
  have lr : IsLinear (R := 𝓞 E) r := ⟨fun z ↦ by
    simp only [readr, sc, Category.id_comp, r, Finset.smul_sum, smul_comm z]⟩
  have qr : q ≫ r = I.absNorm • 𝟙 A := by
    rw [readr]
    simp only [qu, smul_smul, ← Finset.sum_smul, ca, Nat.cast_smul_eq_nsmul]
  have rq : r ≫ q = I.absNorm • 𝟙 B := by
    apply extB
    intro j
    rw [readq, nsmul_comp, Category.id_comp]
    have h := fixed (𝟙 B) j
    simp only [Category.id_comp] at h
    change a j • (∑ l, c l • u l) = I.absNorm • u j
    rw [Finset.smul_sum, ← Nat.cast_smul_eq_nsmul (R := 𝓞 E), ← h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul, ac, mul_smul]
  have nz : I.absNorm ≠ 0 := by simpa using hI
  have isog {X Y : Over S} [IsAbelianScheme X] [IsAbelianScheme Y] (f : X ⟶ Y) [IsAdditive f] (g : Y ⟶ X)
      (fg : f ≫ g = I.absNorm • 𝟙 X) (gf : g ≫ f = I.absNorm • 𝟙 Y) : IsIsogeny f := by
    have := isFinite_nsmul_id X nz
    have quasi : LocallyQuasiFinite (I.absNorm • 𝟙 X).left := inferInstance
    have onto := IsAbelianScheme.nsmul_surjective (A := Y) I.absNorm nz
    rw [← fg, Over.comp_left] at quasi
    rw [← gf, Over.comp_left] at onto
    exact isIsogeny_of_globalQuasiFinite f (.of_comp _ g.left) (.of_comp g.left _)
  refine ⟨B, ab, ord, q, r, lq, lr, isog q r qr rq, isog r q rq qr, qr, rq, ?_⟩
  intro T x
  rw [Submodule.mem_torsionBySet_iff]
  constructor
  · intro hx z
    obtain ⟨w, hw⟩ := gen z z.property
    rw [← hw, Finset.sum_smul]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [mul_smul, ← readq, hx, AddMonObj.zero_comp, smul_zero]
  · intro hx
    exact extB fun j ↦ by rw [readq, AddMonObj.zero_comp]; exact hx ⟨a j, ha j⟩

/-- An integral ideal quotient stays an order-linear isogeny with the same ideal
kernel after arbitrary base change, including at geometric residue fields. -/
theorem idealQuotient_pullback {S U : Scheme} {O : Type} [CommRing O]
    {A Y : Over S} [IsAbelianScheme A] [IsAbelianScheme Y] [ModuleObj O A] [ModuleObj O Y]
    (q : A ⟶ Y) [IsLinear (R := O) q] [IsIsogeny q] {I : Ideal O}
    (ker : ∀ {T : Over S} (x : T ⟶ A), x ≫ q = 0 ↔ x ∈ Submodule.torsionBySet O (T ⟶ A) I)
    (b : U ⟶ S) :
    let q' := (Over.pullback b).map q
    IsLinear (R := O) q' ∧ IsIsogeny q' ∧ ∀ {T : Over U} (x : T ⟶ (Over.pullback b).obj A),
      x ≫ q' = 0 ↔ x ∈ Submodule.torsionBySet O _ I := by
  let q' := (Over.pullback b).map q
  have hA := isGroupBaseChange_counit (O := O) (A := A) b
  have hY := isGroupBaseChange_counit (O := O) (A := Y) b
  have eqn {T : Over U} (x : T ⟶ (Over.pullback b).obj A) :
      hY.pointEquiv (x ≫ q') = hA.pointEquiv x ≫ q := pointEquiv_pullback_map b q x
  have : IsAdditive q' := by
    apply isAdditive_of_universal
    apply hY.pointEquiv.injective
    rw [hY.pointEquiv.map_add, eqn, eqn, eqn, hA.pointEquiv.map_add, add_comp]
  have lin : IsLinear (R := O) q' := ⟨fun a ↦ hY.pointEquiv.injective (by
    rw [hY.pointEquiv.map_smul, eqn, ← Category.id_comp q', eqn, hA.pointEquiv.map_smul, IsLinear.smul_comp])⟩
  have : IsFinite q'.left := MorphismProperty.overPullbackMap b q inferInstance
  have : Flat q'.left := MorphismProperty.overPullbackMap b q inferInstance
  have : Surjective q'.left := MorphismProperty.overPullbackMap b q inferInstance
  refine ⟨lin, .mk, fun x ↦ ?_⟩
  rw [← hY.pointEquiv.injective.eq_iff, map_zero, eqn, ker]
  simp only [Submodule.mem_torsionBySet_iff]
  constructor
  · intro h a
    exact hA.pointEquiv.injective (by rw [map_smul, map_zero, h a])
  · intro h a
    rw [← map_smul, h a, map_zero]

end ERH.VacuumDescent.CubicalFibreModel
