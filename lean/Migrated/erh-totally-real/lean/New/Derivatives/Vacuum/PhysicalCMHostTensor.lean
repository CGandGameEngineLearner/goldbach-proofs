import New.Derivatives.Vacuum.PhysicalCMVarietyTensor
import New.Derivatives.Vacuum.SerreTensorVariety
import New.Derivatives.Vacuum.CubicalSteinitz
import New.Derivatives.Vacuum.StableProductKernel
import New.Derivatives.Vacuum.IterProdPower

/-!
# Models of the physical CM varieties from a model of the host variety

The host `P.F = k(√−δ)` of the cyclotomic tower has the CM type `P.vacuumBottomCMType` (the
embeddings at which `r_F` has positive imaginary part), and the CM type of every stage `P.E s` is
its inverse image. Let `A_F` be an abelian variety over `ℂ` with complex torus `ℂ^Φ_F / Φ_F(𝓞 F)`:
an action of the integers of `P.F`, a projective embedding whose class satisfies the
parallelogram law, and a uniformisation by `ℂ^Φ_F` with lattice the image of the integers.

This file proves that a model of `A_F` over a locally noetherian base, with the action of the
integers of `P.F`, gives for every stage `s` a model of `P.cmVariety s` over the same base with
the action of the integers of `P.E s`: the kernel of an idempotent matrix over the integers of
`P.F` on a power of the model. So one arithmetic object over the host field supplies the models
of all stages.

The proof is the tensor construction over an arbitrary bottom
(`New.exists_serreTensor_abelianVariety`), the identification of two projective CM varieties with
the same marked periods (`New.Parameters.existsUnique_cmVarietyIso_of_periods`), and the base
change of the kernel of an idempotent matrix (`New.exists_idempotentKernel_baseChange`).

The same matrices give the stable product isomorphisms (the Serre tensor identity of heights):
the half-ideal lattice `M` of `P.E s`, as a module over the integers of `P.F`, satisfies
`M^h ≅ 𝓞_F^{d h}` for the class number `h` of `P.F` and `d = [P.E s : P.F]`
(`ERH.VacuumDescent.halfIdeal_stableProduct`), so the `h`-th power of the stage variety is
isomorphic to the `d h`-th power of the host variety — over `ℂ` for `P.cmVariety s` and `A_F`,
and over the base for the model `B` and the model `A` — by homomorphisms.

## Main definitions and statements

* `New.Parameters.hostRes P s`: the restriction of the stage CM type to the host.
* `New.Parameters.exists_hostTensor`: the stage variety as a kernel in a power of the host
  variety, with the matrices of the stable freeness of the half-ideal lattice.
* `New.Parameters.exists_complex_powObj_stableProductIso`,
  `New.Parameters.exists_complex_stableProductIso`: the additive isomorphism
  `(P.cmVariety s)^h ≅ A_F^{d h}` over `ℂ`, on the powers `powObj` and on the iterated products.
* `New.Parameters.exists_stageModel_of_hostModel`: the model `B, e` of every stage from a model of
  the host variety, with the stable product isomorphism `B^h ≅ A^{d h}` over the base.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField New New.Space New.ThetaTori
  New.Variety New.PointFn
open scoped nonZeroDivisors

namespace New

/-- An isomorphism of abelian schemes that is a homomorphism induces an isomorphism of the powers,
which is a homomorphism in both directions. -/
theorem exists_powObj_congr {S : Scheme} {A B : Over S} [IsAbelianScheme A] [IsAbelianScheme B]
    (j : A ≅ B) [IsAdditive j.hom] (n : ℕ) :
    ∃ e : powObj A n ≅ powObj B n, IsAdditive e.hom ∧ IsAdditive e.inv := by
  have hj : IsAdditive j.inv := isAdditive_inv j
  have h_add {A B : Over S} [IsAbelianScheme A] [IsAbelianScheme B] (f : A ⟶ B) [IsAdditive f] :
      IsAdditive (powTuple n fun k ↦ powProj n k ≫ f) := by
    refine isAdditive_of_universal (pow_hom_ext n fun k ↦ ?_)
    rw [Category.assoc, powTuple_proj, AddMonObj.add_comp, AddMonObj.add_comp, Category.assoc,
      Category.assoc, powTuple_proj]
  refine ⟨{ hom := powTuple n fun k ↦ powProj n k ≫ j.hom
            inv := powTuple n fun k ↦ powProj n k ≫ j.inv
            hom_inv_id := pow_hom_ext n fun k ↦ ?_
            inv_hom_id := pow_hom_ext n fun k ↦ ?_ }, h_add j.hom, h_add j.inv⟩
  · rw [Category.assoc, powTuple_proj, ← Category.assoc, powTuple_proj, Category.assoc,
      j.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, powTuple_proj, ← Category.assoc, powTuple_proj, Category.assoc,
      j.inv_hom_id, Category.comp_id, Category.id_comp]

end New

namespace New.Parameters

local notation "ℂS" => Spec (CommRingCat.of ℂ)

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)
  (s : ℕ)

/-- The embedding of the host `P.F` in the CM type `P.vacuumBottomCMType` that the embedding of
the stage `P.E s` at the place `w` restricts to. -/
def hostRes (w : InfinitePlace (P.E s)) : P.vacuumBottomCMType.1 :=
  ⟨(Φ w).toRatAlgHom.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)),
    (P.mem_vacuumBottomCMType_iff s _).2 ⟨w, rfl⟩⟩

/-- The CM type of the stage `P.E s` restricts on the host to `P.vacuumBottomCMType`. -/
lemma phi_algebraMap_host (w : InfinitePlace (P.E s)) (x : P.F) :
    Φ w (algebraMap P.F (P.E s) x) = (P.hostRes s w).val x := rfl

/-- The half-ideal module of the stage `P.E s` over the integers of the host has the elements of
the dictionary lattice. -/
lemma mem_halfIdealModule_iff (x : P.E s) :
    x ∈ ERH.VacuumDescent.halfIdealModule P s ↔ (fun _ : Unit ↦ x) ∈ idealLattice (P.E s) Unit :=
  (mem_idealLattice_iff_mem_halfIdeal x).symm

/-- **The stage variety as a tensor product of the host variety, with its stable freeness.** Let
`A_F` be an abelian scheme over `ℂ` with an action of the integers of the host `P.F`, a projective
embedding whose class satisfies the parallelogram law, and a uniformisation `u₀` by `ℂ^Φ_F`
compatible with the action and with lattice the image of the integers of `P.F`. Then there are a
size `m + 1`, an additive and multiplicative map `r` from the integers of `P.E s` to the matrices
over the integers of `P.F`, an abelian scheme `K` over `ℂ` with a linear isomorphism
`j : P.cmVariety s ≅ K`, homomorphisms `i : K ⟶ A_F^(m+1)` and `ρ` back with
`ρ ≫ i = matEnd (r 1)`, `i ≫ ρ = 𝟙`, the integers of `P.E s` acting on `K` through `matEnd (r c)`;
and, with `h' + 1` the class number of `P.F` and `b' + 1 = [P.E s : P.F] · (h' + 1)`, matrices
`U k`, `W k` over the integers of `P.F` with `∑ k, W k * U k = 1` and `U k * W l = r 1` for
`k = l`, `0` otherwise. -/
theorem exists_hostTensor {A_F : Over ℂS} [IsAbelianScheme A_F]
    [ModuleObj (𝓞 P.F) A_F] {κ : Type} [Finite κ] {N : LineBundle A_F.left κ}
    (hN : N.IsProjEmbedding A_F.hom) (hN_par : N.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z) :
    ∃ (m : ℕ) (r : 𝓞 (P.E s) → Matrix (Fin (m + 1)) (Fin (m + 1)) (𝓞 P.F)) (K : Over ℂS)
      (_ : IsAbelianScheme K) (_ : ModuleObj (𝓞 (P.E s)) K) (j : P.cmVariety s ≅ K)
      (i : K ⟶ powObj A_F m) (ρ : powObj A_F m ⟶ K) (h' b' : ℕ)
      (U : Fin (h' + 1) → Matrix (Fin (m + 1)) (Fin (b' + 1)) (𝓞 P.F))
      (W : Fin (h' + 1) → Matrix (Fin (b' + 1)) (Fin (m + 1)) (𝓞 P.F)),
      (∀ c c', r (c + c') = r c + r c') ∧ (∀ c c', r (c * c') = r c * r c') ∧
      IsLinear (R := 𝓞 (P.E s)) j.hom ∧ IsAdditive i ∧ IsAdditive ρ ∧ ρ ≫ i = matEnd (r 1) ∧
      i ≫ ρ = 𝟙 K ∧
      (∀ {T' : Over ℂS} (c : 𝓞 (P.E s)) (x : T' ⟶ K), (c • x) ≫ i = x ≫ i ≫ matEnd (r c)) ∧
      classNumber P.F = h' + 1 ∧ Module.finrank P.F (P.E s) * classNumber P.F = b' + 1 ∧
      ∑ k, W k * U k = 1 ∧ ∀ k l, U k * W l = if k = l then r 1 else 0 := by
  -- the stage variety as a tensor product of the host variety
  obtain ⟨m, r, K, hK, hRK, ι', hι', M, u, i, ρ, hr_add, hr_mul, hM, hM_par, -, hu_smul, hu_L, -,
      hi_add, hρ_add, hρi, hiρ, h_act, i', p', hpi', hr_one⟩ :=
    exists_serreTensor_abelianVariety_presentation (E₀ := P.F) (E := P.E s)
      (fun σ : P.vacuumBottomCMType.1 ↦ σ.val.toRingHom) (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
      (P.hostRes s) (P.phi_algebraMap_host s) (P.smul_mem_idealLattice_unit s)
      (ERH.VacuumDescent.halfIdealModule P s) (P.mem_halfIdealModule_iff s) hN hN_par u₀
      (fun d z ↦ hu₀_smul d z) fun z ↦ by simpa using hu₀_L z
  -- it is the named variety: the same marked periods
  obtain ⟨j, ⟨hj_lin, -⟩, -⟩ := P.existsUnique_cmVarietyIso_of_periods s (X := K) u
    (ContinuousLinearEquiv.refl ℂ _) (fun z ↦ by rw [hu_L]; rfl) (fun d z ↦ hu_smul d z) hM hM_par
  -- the stable freeness of the half-ideal module, as a linear isomorphism with a free module
  obtain ⟨h', hh'⟩ := Nat.exists_eq_succ_of_ne_zero (classNumber_pos P.F).ne'
  have hd : 0 < Module.finrank P.F (P.E s) := Module.finrank_pos
  obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos hd (classNumber_pos P.F)).ne'
  obtain ⟨φ₀⟩ := ERH.VacuumDescent.halfIdeal_stableProduct P s 1 one_ne_zero
  have h_one : ((1 : FractionalIdeal (𝓞 P.F)⁰ P.F) : Submodule (𝓞 P.F) P.F) =
      LinearMap.range (Algebra.linearMap (𝓞 P.F) P.F) := by
    rw [FractionalIdeal.coeToSubmodule_one, Submodule.one_eq_range]
  let e₂ : ↥((1 : FractionalIdeal (𝓞 P.F)⁰ P.F) : Submodule (𝓞 P.F) P.F) ≃ₗ[𝓞 P.F] 𝓞 P.F :=
    (LinearEquiv.ofEq _ _ h_one).trans (LinearEquiv.ofInjective (Algebra.linearMap (𝓞 P.F) P.F)
      (FaithfulSMul.algebraMap_injective (𝓞 P.F) P.F)).symm
  let e_idx : Fin (b' + 1) ≃ Fin (classNumber P.F) × Fin (Module.finrank P.F (P.E s)) :=
    (finCongr (hb'.symm.trans (Nat.mul_comm _ _))).trans finProdFinEquiv.symm
  let φ : (Fin (h' + 1) → ERH.VacuumDescent.halfIdealModule P s) ≃ₗ[𝓞 P.F]
      (Fin (b' + 1) → 𝓞 P.F) :=
    (LinearEquiv.funCongrLeft (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)
        (finCongr hh')).trans <|
      φ₀.trans <|
        (LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.piCongrRight fun _ ↦ e₂).trans <|
          (LinearEquiv.curry (𝓞 P.F) (𝓞 P.F) (Fin (classNumber P.F))
              (Fin (Module.finrank P.F (P.E s)))).symm.trans <|
            LinearEquiv.funCongrLeft (𝓞 P.F) (𝓞 P.F) e_idx
  obtain ⟨U, W, hWU, hUW⟩ := exists_stableMatrices i' p' hpi' φ
  exact ⟨m, r, K, hK, hRK, j, i, ρ, h', b', U, W, hr_add, hr_mul, hj_lin, hi_add, hρ_add, hρi,
    hiρ, fun c x ↦ h_act c x, hh', hb', hWU, fun k l ↦ by rw [hUW, hr_one]⟩

/-- **The stable product isomorphism over `ℂ`, on powers.** For the host variety `A_F` as in
`New.Parameters.exists_hostTensor`, the class number `h` of `P.F` and `d = [P.E s : P.F]`, the
`h`-th power of the physical CM variety `P.cmVariety s` is isomorphic, by a homomorphism, to the
`d h`-th power of `A_F`. -/
theorem exists_complex_powObj_stableProductIso {A_F : Over ℂS} [IsAbelianScheme A_F]
    [ModuleObj (𝓞 P.F) A_F] {κ : Type} [Finite κ] {N : LineBundle A_F.left κ}
    (hN : N.IsProjEmbedding A_F.hom) (hN_par : N.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z) :
    ∃ e : powObj (P.cmVariety s) (classNumber P.F - 1) ≅
        powObj A_F (Module.finrank P.F (P.E s) * classNumber P.F - 1),
      IsAdditive e.hom := by
  obtain ⟨m, r, K, hK, hRK, j, i, ρ, h', b', U, W, -, -, hj_lin, hi_add, hρ_add, hρi, hiρ, -, hh',
    hb', hWU, hUW⟩ := P.exists_hostTensor s hN hN_par u₀ hu₀_smul hu₀_L
  have hj_add : IsAdditive j.hom := hj_lin.toIsAddMonHom
  obtain ⟨eK, heK⟩ := exists_powObj_kernel_iso i ρ hρi hiρ U W hWU hUW
  obtain ⟨c₁, hc₁, -⟩ := exists_powObj_congr j h'
  have e₁ : classNumber P.F - 1 = h' := by omega
  have e₂ : Module.finrank P.F (P.E s) * classNumber P.F - 1 = b' := by omega
  rw [e₁, e₂]
  exact ⟨c₁ ≪≫ eK, inferInstanceAs (IsAdditive (c₁.hom ≫ eK.hom))⟩

/-- **The stable product isomorphism over `ℂ`.** For the host variety `A_F` as in
`New.Parameters.exists_hostTensor`, the class number `h` of `P.F` and `d = [P.E s : P.F]`, the
iterated product of `h` copies of the physical CM variety `P.cmVariety s` is isomorphic, by a
homomorphism, to the iterated product of `d h` copies of `A_F`. -/
theorem exists_complex_stableProductIso {A_F : Over ℂS} [IsAbelianScheme A_F]
    [ModuleObj (𝓞 P.F) A_F] {κ : Type} [Finite κ] {N : LineBundle A_F.left κ}
    (hN : N.IsProjEmbedding A_F.hom) (hN_par : N.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z) :
    ∃ e : Arakelov.iterProd (P.cmVariety s) (classNumber P.F - 1) ≅
        Arakelov.iterProd A_F (Module.finrank P.F (P.E s) * classNumber P.F - 1),
      IsAdditive e.hom := by
  obtain ⟨e, he⟩ := P.exists_complex_powObj_stableProductIso s hN hN_par u₀ hu₀_smul hu₀_L
  obtain ⟨c₂, -, hc₂⟩ := exists_powObj_iso_iterProd (P.cmVariety s) (classNumber P.F - 1)
  obtain ⟨c₃, hc₃, -⟩ := exists_powObj_iso_iterProd A_F
    (Module.finrank P.F (P.E s) * classNumber P.F - 1)
  exact ⟨c₂.symm ≪≫ e ≪≫ c₃, inferInstanceAs (IsAdditive (c₂.inv ≫ e.hom ≫ c₃.hom))⟩

/-- **A model of the host variety gives a model of every stage variety.** Let `A_F` be an abelian
scheme over `ℂ` with an action of the integers of the host `P.F`, a projective embedding whose
class satisfies the parallelogram law, and a uniformisation `u₀` by `ℂ^Φ_F`, `Φ_F` the CM type
`P.vacuumBottomCMType`, compatible with the action and with lattice the image of the integers of
`P.F`. Let `S` be a locally noetherian scheme with a complex point `b`, and `A` an abelian scheme
over `S` with an action of the integers of `P.F` whose complex fibre is identified with `A_F`,
compatibly with that action. Then for every stage `s` there are a size `m + 1`, an additive and
multiplicative map `r` from the integers of `P.E s` to the matrices over the integers of `P.F`,
and the kernel `B` of the idempotent `matEnd (r 1)` of `A^(m+1)`: an abelian scheme over `S` with
an action of the integers of `P.E s`, its inclusion `ι` (a closed immersion) and retraction `π`,
an isomorphism `e` of `P.cmVariety s` with the complex fibre of `B`, linear over the integers
of `P.E s`, and an isomorphism over `S`, by a homomorphism, of the iterated product of `h` copies
of `B` with the iterated product of `d h` copies of `A` (`h` the class number of `P.F`,
`d = [P.E s : P.F]`). -/
theorem exists_stageModel_of_hostModel {A_F : Over ℂS} [IsAbelianScheme A_F]
    [ModuleObj (𝓞 P.F) A_F] {κ : Type} [Finite κ] {N : LineBundle A_F.left κ}
    (hN : N.IsProjEmbedding A_F.hom) (hN_par : N.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    {S : Scheme} [IsLocallyNoetherian S] (b : ℂS ⟶ S) (A : Over S) [IsAbelianScheme A]
    [ModuleObj (𝓞 P.F) A] (e_F : A_F ≅ (Over.pullback b).obj A)
    [IsLinear (R := 𝓞 P.F) e_F.hom] :
    ∃ (m : ℕ) (r : 𝓞 (P.E s) → Matrix (Fin (m + 1)) (Fin (m + 1)) (𝓞 P.F)) (B : Over S)
      (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B) (ι : B ⟶ powObj A m)
      (π : powObj A m ⟶ B) (e : P.cmVariety s ≅ (Over.pullback b).obj B),
      (∀ c c', r (c + c') = r c + r c') ∧ (∀ c c', r (c * c') = r c * r c') ∧
      IsClosedImmersion ι.left ∧ IsAdditive ι ∧ IsAdditive π ∧ π ≫ ι = matEnd (r 1) ∧
      ι ≫ π = 𝟙 B ∧
      (∀ {T : Over S} (c : 𝓞 (P.E s)) (x : T ⟶ B), (c • x) ≫ ι = x ≫ ι ≫ matEnd (r c)) ∧
      IsLinear (R := 𝓞 (P.E s)) e.hom ∧
      ∃ e' : Arakelov.iterProd B (classNumber P.F - 1) ≅
          Arakelov.iterProd A (Module.finrank P.F (P.E s) * classNumber P.F - 1),
        IsAdditive e'.hom := by
  obtain ⟨m, r, K, hK, hRK, j, i, ρ, h', b', U, W, hr_add, hr_mul, hj_lin, hi_add, hρ_add, hρi,
    hiρ, h_act, hh', hb', hWU, hUW⟩ := P.exists_hostTensor s hN hN_par u₀ hu₀_smul hu₀_L
  -- the model of the kernel
  obtain ⟨B, hB, hRB, ι, π, e, hι, hι_add, hπ_add, hπι, hιπ, h_actB, he_lin, -⟩ :=
    exists_idempotentKernel_baseChange b A e_F r hr_add hr_mul i ρ hρi hiρ fun c x ↦ h_act c x
  -- the stable product isomorphism over the base
  obtain ⟨eB, heB⟩ := exists_powObj_kernel_iso ι π hπι hιπ U W hWU hUW
  obtain ⟨c₂, -, hc₂⟩ := exists_powObj_iso_iterProd B h'
  obtain ⟨c₃, hc₃, -⟩ := exists_powObj_iso_iterProd A b'
  have e₁ : classNumber P.F - 1 = h' := by omega
  have e₂ : Module.finrank P.F (P.E s) * classNumber P.F - 1 = b' := by omega
  rw [e₁, e₂]
  refine ⟨m, r, B, hB, hRB, ι, π, j ≪≫ e, hr_add, hr_mul, hι, hι_add, hπ_add, hπι, hιπ,
    fun c x ↦ h_actB c x, ?_, c₂.symm ≪≫ eB ≪≫ c₃,
    inferInstanceAs (IsAdditive (c₂.inv ≫ eB.hom ≫ c₃.hom))⟩
  have h_add : IsAdditive (j ≪≫ e).hom := inferInstanceAs (IsAdditive (j.hom ≫ e.hom))
  exact { h_add with
    smul_id_comp := fun c ↦ by
      rw [Iso.trans_hom, ← Category.assoc, IsLinear.smul_id_comp (f := j.hom),
        IsLinear.smul_comp] }

end New.Parameters
