import Mathlib

/-!
# Annihilators, adjoint characters and a joint eigenfunctional

These are algebraic statements about a given commutative operator algebra.
The covering family need not contain its own union. The finite generation
hypothesis applies over the operator algebra, only in the determinant step.

The functional corresponding to an eigenvector in the adjoint module has
the character twisted by the involution. We keep that twist explicit.
-/

namespace Liuxiv.HeckeAdjointAnnihilator

universe u v w w' uI
variable {k : Type u} {D : Type v} {E : Type w} {F : Type w'} {I : Type uI}
  [Field k] [CommRing D] [Algebra k D]

/-- A right nondegenerate pairing suffices. Symmetry is unnecessary. -/
theorem annihilator_involution_stable [AddCommGroup E] [Module D E] [Module k E]
    (ι : D ≃ₐ[k] D) (P : E →ₗ[k] E →ₗ[k] k)
    (hP_adj : ∀ (d : D) (e₁ e₂ : E), P (d • e₁) e₂ = P e₁ (ι d • e₂))
    (hP_right : ∀ e₂ : E, (∀ e₁ : E, P e₁ e₂ = 0) → e₂ = 0) :
    ∀ d ∈ Module.annihilator D E, ι d ∈ Module.annihilator D E := by
  intro d hd
  apply Module.mem_annihilator.mpr
  intro y
  apply hP_right
  intro x
  rw [← hP_adj, Module.mem_annihilator.mp hd x, map_zero, LinearMap.zero_apply]

theorem mem_annihilator_involution_iff [AddCommGroup E] [Module D E]
    (ι : D ≃ₐ[k] D) (hι : ∀ d : D, ι (ι d) = d)
    (hAnn : ∀ d ∈ Module.annihilator D E, ι d ∈ Module.annihilator D E) (d : D) :
    ι d ∈ Module.annihilator D E ↔ d ∈ Module.annihilator D E :=
  ⟨fun h => hι d ▸ hAnn _ h, hAnn d⟩

theorem annihilator_le_of_adjoint_pairing [AddCommGroup E] [Module D E] [Module k E]
    [AddCommGroup F] [Module k F] [Module D F]
    (ι : D ≃ₐ[k] D) (hι : ∀ d : D, ι (ι d) = d)
    (hAnn : ∀ d ∈ Module.annihilator D E, ι d ∈ Module.annihilator D E)
    (B : E →ₗ[k] F →ₗ[k] k)
    (hB_adj : ∀ (d : D) (e : E) (f : F), B (d • e) f = B e (ι d • f))
    (hB_right : ∀ f : F, (∀ e : E, B e f = 0) → f = 0) :
    Module.annihilator D E ≤ Module.annihilator D F := by
  intro d hd
  apply Module.mem_annihilator.mpr
  intro f
  apply hB_right
  intro e
  have h := hB_adj (ι d) e f
  rw [hι, Module.mem_annihilator.mp (hAnn d hd) e, map_zero, LinearMap.zero_apply] at h
  exact h.symm

theorem annihilator_eq_of_nondegenerate_adjoint_pairing
    [AddCommGroup E] [Module D E] [Module k E] [AddCommGroup F] [Module k F] [Module D F]
    (ι : D ≃ₐ[k] D) (hι : ∀ d : D, ι (ι d) = d)
    (hAnn : ∀ d ∈ Module.annihilator D E, ι d ∈ Module.annihilator D E)
    (B : E →ₗ[k] F →ₗ[k] k)
    (hB_adj : ∀ (d : D) (e : E) (f : F), B (d • e) f = B e (ι d • f))
    (hB_left : ∀ e : E, (∀ f : F, B e f = 0) → e = 0)
    (hB_right : ∀ f : F, (∀ e : E, B e f = 0) → f = 0) :
    Module.annihilator D E = Module.annihilator D F := by
  refine le_antisymm (annihilator_le_of_adjoint_pairing ι hι hAnn B hB_adj hB_right) ?_
  intro d hd
  apply (mem_annihilator_involution_iff ι hι hAnn d).mp
  apply Module.mem_annihilator.mpr
  intro e
  apply hB_left
  intro f
  rw [hB_adj, hι, Module.mem_annihilator.mp hd f, map_zero]

theorem annihilator_le_ker_comp_involution_iff [AddCommGroup E] [Module D E]
    (ι : D ≃ₐ[k] D) (hι : ∀ d : D, ι (ι d) = d)
    (hAnn : ∀ d ∈ Module.annihilator D E, ι d ∈ Module.annihilator D E) (χ : D →ₐ[k] k) :
    Module.annihilator D E ≤ RingHom.ker χ.toRingHom ↔
      Module.annihilator D E ≤ RingHom.ker (χ.comp ι.toAlgHom).toRingHom := by
  constructor
  · exact fun h d hd => h (hAnn d hd)
  intro h d hd
  have eq : χ (ι (ι d)) = 0 := RingHom.mem_ker.mp (h (hAnn d hd))
  rw [hι] at eq
  exact RingHom.mem_ker.mpr eq

/-- An element congruent to 1 modulo the character kernel cannot annihilate E. -/
theorem ker_smul_top_ne_top_of_annihilator_le_ker
    [AddCommGroup E] [Module D E] [Module.Finite D E] (ψ : D →ₐ[k] k)
    (hAnn : Module.annihilator D E ≤ RingHom.ker ψ.toRingHom) :
    RingHom.ker ψ.toRingHom • (⊤ : Submodule D E) ≠ ⊤ := by
  intro he
  obtain ⟨r, hr, kill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    _ _ Module.Finite.fg_top he.ge
  have h0 : ψ r = 0 := RingHom.mem_ker.mp
    (hAnn (Module.mem_annihilator.mpr fun e => kill e Submodule.mem_top))
  have h1 : ψ (r - 1) = 0 := RingHom.mem_ker.mp hr
  rw [map_sub, h0, map_one, sub_eq_zero] at h1
  exact zero_ne_one h1

/-- All the eigenrelations hold modulo the same submodule. -/
theorem character_relation [AddCommGroup E] [Module D E] [Module k E]
    [IsScalarTower k D E] (ψ : D →ₐ[k] k) (d : D) (e : E) :
    d • e - ψ d • e ∈ RingHom.ker ψ.toRingHom • (⊤ : Submodule D E) := by
  have h : d - algebraMap k D (ψ d) ∈ RingHom.ker ψ.toRingHom := by
    apply RingHom.mem_ker.mpr
    change ψ (d - algebraMap k D (ψ d)) = 0
    rw [map_sub, ψ.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [← IsScalarTower.algebraMap_smul D (ψ d) e, ← sub_smul]
  exact Submodule.smul_mem_smul h Submodule.mem_top

/-- Separate the proper subspace by a linear functional over the base field. -/
theorem exists_nonzero_eigenfunctional_of_ker_smul_ne_top
    [AddCommGroup E] [Module D E] [Module k E] [IsScalarTower k D E] (ψ : D →ₐ[k] k)
    (hne : RingHom.ker ψ.toRingHom • (⊤ : Submodule D E) ≠ ⊤) :
    ∃ ℓ : E →ₗ[k] k, ℓ ≠ 0 ∧ ∀ (d : D) (e : E), ℓ (d • e) = ψ d * ℓ e := by
  let N := RingHom.ker ψ.toRingHom • (⊤ : Submodule D E)
  have small : N.restrictScalars k < ⊤ :=
    lt_top_iff_ne_top.mpr (fun eq => hne ((Submodule.restrictScalars_eq_top_iff k D E).mp eq))
  obtain ⟨ℓ, hn, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top small inferInstance
  refine ⟨ℓ, hn, fun d e => ?_⟩
  have h : d • e - ψ d • e ∈ N.restrictScalars k := character_relation ψ d e
  have u : ℓ (d • e - ψ d • e) ∈ (N.restrictScalars k).map ℓ := Submodule.mem_map_of_mem h
  rw [hzero, Submodule.mem_bot, map_sub, ℓ.map_smul (ψ d), smul_eq_mul, sub_eq_zero] at u
  exact u

theorem annihilator_le_ker_of_nonzero_eigenfunctional
    [AddCommGroup E] [Module D E] [Module k E] (ψ : D →ₐ[k] k)
    (ℓ : E →ₗ[k] k) (hℓ : ℓ ≠ 0) (heig : ∀ (d : D) (e : E), ℓ (d • e) = ψ d * ℓ e) :
    Module.annihilator D E ≤ RingHom.ker ψ.toRingHom := by
  intro d hd
  apply RingHom.mem_ker.mpr
  change ψ d = 0
  by_contra hn
  apply hℓ
  ext e
  have h := heig d e
  rw [Module.mem_annihilator.mp hd, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hn

theorem annihilator_le_ker_of_subquotient_eigenvector [AddCommGroup E] [Module D E]
    {W : Type*} [AddCommGroup W] [Module k W] [Module D W] [IsScalarTower k D W]
    (χ : D →ₐ[k] k) (hAnnW : Module.annihilator D E ≤ Module.annihilator D W)
    (M N : Submodule D W) (x : W) (_hxM : x ∈ M) (hxN : x ∉ N)
    (heig : ∀ d : D, d • x - χ d • x ∈ N) :
    Module.annihilator D E ≤ RingHom.ker χ.toRingHom := by
  intro d hd
  apply RingHom.mem_ker.mpr
  change χ d = 0
  by_contra hn
  have h := heig d
  rw [Module.mem_annihilator.mp (hAnnW hd), zero_sub] at h
  have kx := N.smul_of_tower_mem (χ d)⁻¹ (N.neg_mem_iff.mp h)
  rw [inv_smul_smul₀ hn] at kx
  exact hxN kx

/-- A character of the given operator algebra can be detected by
subquotients on any cover by subalgebras, or by one simultaneous eigenvector
in the adjoint module. The witnesses in the cover can vary with T. -/
theorem annihilator_character_tfae
    [AddCommGroup E] [Module k E] [Module D E] [IsScalarTower k D E]
    [AddCommGroup F] [Module k F] [Module D F] [Module.Finite D E]
    (ι : D ≃ₐ[k] D) (hι : ∀ d : D, ι (ι d) = d)
    (hAnn : ∀ d ∈ Module.annihilator D E, ι d ∈ Module.annihilator D E)
    (Φ : F ≃ₗ[k] Module.Dual k E) (hΦ : ∀ (d : D) (f : F) (e : E), Φ (d • f) e = Φ f (ι d • e))
    (DT : I → Subalgebra k D) (hcov : ∀ d : D, ∃ T : I, d ∈ DT T) (χ : D →ₐ[k] k) :
    List.TFAE [
      Module.annihilator D E ≤ RingHom.ker χ.toRingHom,
      ∀ T : I, ∃ (M N : Submodule (DT T) E), N ≤ M ∧ ∃ x ∈ M, x ∉ N ∧
        ∀ d : DT T, (d : D) • x - χ (d : D) • x ∈ N,
      RingHom.ker χ.toRingHom • (⊤ : Submodule D E) ≠ ⊤,
      ∃ f : F, f ≠ 0 ∧ ∀ d : D, d • f = χ d • f] := by
  tfae_have 1 → 3 := ker_smul_top_ne_top_of_annihilator_le_ker χ
  tfae_have 3 → 2 := by
    intro h T
    let N := RingHom.ker χ.toRingHom • (⊤ : Submodule D E)
    obtain ⟨x, hx⟩ : ∃ x : E, x ∉ N := by
      by_contra! all
      exact h (top_unique fun x _ => all x)
    exact ⟨⊤, N.restrictScalars (DT T), le_top, x, Submodule.mem_top, hx,
      fun d => character_relation χ d.val x⟩
  tfae_have 2 → 1 := by
    intro all d hd
    obtain ⟨T, hT⟩ := hcov d
    obtain ⟨M, N, _, x, hm, hn, hx⟩ := all T
    have ha : (⟨d, hT⟩ : DT T) ∈ Module.annihilator (DT T) E :=
      Module.mem_annihilator.mpr fun e => Module.mem_annihilator.mp hd e
    exact annihilator_le_ker_of_subquotient_eigenvector (E := E) (χ.comp (DT T).val)
      le_rfl M N x hm hn hx ha
  tfae_have 1 → 4 := by
    intro h
    have twist := (annihilator_le_ker_comp_involution_iff ι hι hAnn χ).mp h
    obtain ⟨ℓ, hn, he⟩ := exists_nonzero_eigenfunctional_of_ker_smul_ne_top _
      (ker_smul_top_ne_top_of_annihilator_le_ker _ twist)
    obtain ⟨f, rfl⟩ := Φ.surjective ℓ
    refine ⟨f, (Φ.map_eq_zero_iff.not).mp hn, fun d => Φ.injective ?_⟩
    ext e
    rw [hΦ, he, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hι, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  tfae_have 4 → 1 := by
    rintro ⟨f, hn, he⟩
    apply (annihilator_le_ker_comp_involution_iff ι hι hAnn χ).mpr
    refine annihilator_le_ker_of_nonzero_eigenfunctional _ (Φ f) (Φ.map_eq_zero_iff.not.mpr hn) ?_
    intro d e
    have h := hΦ (ι d) f e
    rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul, hι] at h
    exact h.symm
  tfae_finish

section Laurent

open AddMonoidAlgebra

/-- The involution sending a monomial of degree n to one of degree -n. -/
noncomputable def laurentInvolution : AddMonoidAlgebra ℚ ℤ ≃ₐ[ℚ] AddMonoidAlgebra ℚ ℤ :=
  AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)

theorem laurentInvolution_single (n : ℤ) (r : ℚ) :
    laurentInvolution (single n r) = single (-n) r :=
  AddMonoidAlgebra.domCongr_single _ _ _

theorem laurentInvolution_involutive (d : AddMonoidAlgebra ℚ ℤ) :
    laurentInvolution (laurentInvolution d) = d := by
  have h : laurentInvolution.toAlgHom.comp laurentInvolution.toAlgHom =
      AlgHom.id ℚ (AddMonoidAlgebra ℚ ℤ) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro n
      change laurentInvolution (laurentInvolution (single n (1 : ℚ))) = single n 1
      rw [laurentInvolution_single, laurentInvolution_single, neg_neg]
    · ext
  exact DFunLike.congr_fun h d

/-- Evaluation of a Laurent polynomial at 2 over the rational numbers. -/
noncomputable def laurentCharTwo : AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] ℚ :=
  AddMonoidAlgebra.lift ℚ ℚ ℤ
    { toFun := fun n => (2 : ℚ) ^ n.toAdd
      map_one' := zpow_zero _
      map_mul' := fun x y => zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0) x.toAdd y.toAdd }

theorem laurentCharTwo_single (n : ℤ) (r : ℚ) :
    laurentCharTwo (single n r) = r * 2^n :=
  AddMonoidAlgebra.lift_single _ _ _

/-- The twisted functional is evaluation at 1/2. It sees every monomial,
including all negative degrees. -/
theorem laurent_example_non_compact_eigenvector :
    ∃ (ℓ : Module.Dual ℚ (AddMonoidAlgebra ℚ ℤ)),
      (∀ n : ℤ, ℓ (single n (1 : ℚ)) ≠ 0) ∧
      (∀ (d e : AddMonoidAlgebra ℚ ℤ),
        ℓ (laurentInvolution d * e) = laurentCharTwo d * ℓ e) := by
  refine ⟨(laurentCharTwo.comp laurentInvolution.toAlgHom).toLinearMap, ?_, ?_⟩
  · intro n
    change laurentCharTwo (laurentInvolution (single n (1 : ℚ))) ≠ 0
    rw [laurentInvolution_single, laurentCharTwo_single, one_mul]
    exact zpow_ne_zero _ (by norm_num)
  intro d e
  change laurentCharTwo (laurentInvolution (laurentInvolution d * e)) =
    laurentCharTwo d * laurentCharTwo (laurentInvolution e)
  rw [map_mul, laurentInvolution_involutive, map_mul]

end Laurent

end Liuxiv.HeckeAdjointAnnihilator
