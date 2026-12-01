import Lib.General.Algebra.FittingIdealExact
import New.Congruences.BrumerStark.RibetComponentPresentation
import New.Congruences.FirstOrder.FittingRelationsOf
import New.Congruences.FirstOrder.StickelbergerDepletion

/-! # The signed polynomial from the transposed integral Ribet presentation

The ring is the group ring of the cyclic layer. Its inversion and the polynomial
map sending X to the chosen generator fix both action conventions. A change of
depletion may multiply the analytic generator by an Euler factor, including zero.
-/

namespace New.OddPart

open Polynomial Matrix Submodule New.Selmer TensorProduct
open scoped MonoidAlgebra

variable {O Γ : Type} [CommRing O] [CommGroup Γ] {m : ℕ} {g : Γ}

local notation "I" => Ideal.span {(X ^ m - 1 : O[X])}
local notation "Q" => O[X] ⧸ I

/-- Read a group-ring relation in the polynomial quotient for this generator. -/
noncomputable def cyclicPresentationEquiv (hm : 0 < m) (hgen : ∀ x : Γ, ∃ i : ℕ, x = g ^ i)
    (hord : ∀ i : ℕ, g ^ i = 1 ↔ m ∣ i) : Q ≃+* O[Γ] :=
  (Ideal.quotEquivOfEq (ker_evalGen hm hord).symm).trans
    (RingHom.quotientKerEquivOfSurjective (evalGen_surjective hgen))

theorem cyclicPresentationEquiv_mk (hm : 0 < m) (hgen : ∀ x : Γ, ∃ i : ℕ, x = g ^ i)
    (hord : ∀ i : ℕ, g ^ i = 1 ↔ m ∣ i) (y : O[X]) :
    cyclicPresentationEquiv hm hgen hord (Ideal.Quotient.mk I y) = evalGen O g y := rfl

/-- The finite data comparing the arithmetic cone with the layer Selmer module.
Enlarging the depleted set can contribute a submodule of local generators to Selmer.
Each is killed by its Euler factor. The old dual rows are evaluated in the quotient
by this submodule. The signed polynomial is compared in the integral group ring. -/
structure RibetLayerPresentation (hm : 0 < m) (hgen : ∀ x : Γ, ∃ i : ℕ, x = g ^ i)
    (hord : ∀ i : ℕ, g ^ i = 1 ↔ m ∣ i) (N : Type) [AddCommGroup N] [Module O[X] N]
    (target : O[Γ]) where
  size : ℕ
  matrix : Matrix (Fin size) (Fin size) O[Γ]
  theta : O[Γ]
  count : ℕ
  euler : Fin count → O[Γ]
  smoothing : O[Γ]
  analytic : target = smoothing * ((∏ i, euler i) * groupRingInvolution O Γ theta)
  places : Submodule Q (Q ⊗[O[X]] N)
  placeGen : Fin count → places
  span_places : span Q (Set.range placeGen) = ⊤
  local_relation : ∀ i, (cyclicPresentationEquiv hm hgen hord).symm (euler i) • placeGen i = 0
  generators : Fin size → (Q ⊗[O[X]] N) ⧸ places
  span_generators : span Q (Set.range generators) = ⊤
  dual_rows : ∀ i, (((cyclicPresentationEquiv hm hgen hord).symm.toRingHom.comp
    (groupRingInvolution O Γ).toRingHom).mapMatrix matrix).transpose i ∈ relations Q generators

/-- The signed polynomial belongs to the intrinsic Fitting ideal modulo the order
relation. The sole input from the Ribet and index calculation is the determinant
ideal of the same matrix whose dual rows were checked on the Selmer generators. -/
theorem RibetLayerPresentation.mem_fitt {hm : 0 < m} {hgen : ∀ x : Γ, ∃ i : ℕ, x = g ^ i}
    {hord : ∀ i : ℕ, g ^ i = 1 ↔ m ∣ i} {N : Type} [AddCommGroup N] [Module O[X] N]
    [Module.Finite O[X] N] {target : O[Γ]} (D : RibetLayerPresentation hm hgen hord N target)
    (y : O[X]) (hy : evalGen O g y = target)
    (hdet : Ideal.span {D.matrix.det} = Ideal.span {D.theta}) :
    y ∈ fitt O[X] N ⊔ I := by
  classical
  let e := cyclicPresentationEquiv (O := O) hm hgen hord
  let σ := e.symm.toRingHom.comp (groupRingInvolution O Γ).toRingHom
  let : Module.Finite Q D.places := Module.Finite.of_fg_top
    ⟨Finset.univ.image D.placeGen, by simpa using D.span_places⟩
  let : Module.Finite Q ((Q ⊗[O[X]] N) ⧸ D.places) := Module.Finite.of_fg_top
    ⟨Finset.univ.image D.generators, by simpa using D.span_generators⟩
  obtain ⟨r, φ, hφ⟩ := Module.Finite.exists_fin (R := O[X]) (M := N)
  let : Module.Finite Q (Q ⊗[O[X]] N) := Module.Finite.of_fg_top
    ⟨Finset.univ.image (fun i ↦ (1 : Q) ⊗ₜ[O[X]] φ i), by simpa using span_one_tmul_eq_top (R' := Q) φ hφ⟩
  have hrow : σ D.matrix.det ∈ fitt Q ((Q ⊗[O[X]] N) ⧸ D.places) := by
    rw [fitt_eq D.generators D.span_generators, RingHom.map_det, ← Matrix.det_transpose]
    exact fittingIdeal.det_mem D.dual_rows
  let factors := fun i ↦ e.symm (D.euler i)
  have hp : ∏ i, factors i ∈ fitt Q D.places := by
    rw [fitt_eq D.placeGen D.span_places, ← Matrix.det_diagonal]
    apply fittingIdeal.det_mem
    intro i
    apply mem_relations.2
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Matrix.diagonal_apply_eq]
      exact D.local_relation i
    · intro j _ hji
      rw [Matrix.diagonal_apply_ne _ hji.symm, zero_smul]
  have hprod := fitt_mul_le_of_exact D.places.subtype D.places.mkQ D.places.mkQ_surjective
    (LinearMap.exact_subtype_mkQ D.places) (Ideal.mul_mem_mul hp hrow)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1
    (hdet.symm ▸ Ideal.mem_span_singleton_self D.theta : D.theta ∈ Ideal.span {D.matrix.det})
  have hv : Ideal.Quotient.mk I y = (e.symm D.smoothing * σ u) * ((∏ i, factors i) * σ D.matrix.det) := by
    apply e.injective
    rw [cyclicPresentationEquiv_mk, hy.trans D.analytic, ← hu]
    simp [σ, e, factors, mul_assoc, mul_left_comm]
  have hmem : Ideal.Quotient.mk I y ∈ (fitt O[X] N).map (Ideal.Quotient.mk I) := by
    rw [← fitt_quotient_tensor, hv]
    exact Ideal.mul_mem_left _ _ hprod
  change y ∈ Ideal.comap (Ideal.Quotient.mk I) ((fitt O[X] N).map (Ideal.Quotient.mk I)) at hmem
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
  change y ∈ fitt O[X] N ⊔ RingHom.ker (Ideal.Quotient.mk I) at hmem
  rwa [Ideal.mk_ker] at hmem

end New.OddPart
