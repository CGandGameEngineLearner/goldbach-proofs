import Conjectures.Liuxiv.WeilTransferSemisimplicity
import Conjectures.Liuxiv.FrobeniusClassTransport
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Algebraic change of coefficients in the Frobenius class

Liu v2, Set-up 2.1(1),(2),(6) and Proposition 2.5, steps 2–3.
The isomorphism between the coefficient fields is abstract. No continuity
or transfer of the topology of the Weil parameter is asserted.
-/

noncomputable section
namespace Liuxiv.FrobeniusCoefficientChange

open WeilTransferSemisimplicity AlgebraicJordanDecomposition UnipotentRadicalCriterion
open SplittingQuotientJordan SemidirectProduct

local instance coeffPair {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e


section
open AlgebraicJordanDecomposition UnipotentRadicalCriterion

variable {K L G V W : Type*} [Field K] [Field L] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

section
variable {σ : K →+* L} {τ : L →+* K} [RingHomInvPair σ τ] [RingHomInvPair τ σ]

/-- Pulling a polynomial on endomorphisms back through a semilinear change of
coordinates preserves polynomiality after transporting its values. -/
theorem polynomialFunctions_pullback (f : V ≃ₛₗ[σ] W)
    (p : Module.End L W → L) (hp : p ∈ polynomialFunctions L W) :
    (fun A => τ (p (f.conjRingEquiv A))) ∈ polynomialFunctions K V := by
  refine Algebra.adjoin_induction
    (p := fun q _ => (fun A => τ (q (f.conjRingEquiv A))) ∈ polynomialFunctions K V)
    ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨x, l, rfl⟩
    let m : Module.Dual K V :=
      { toFun := fun y => τ (l (f y))
        map_add' := by intro x y; simp only [map_add]
        map_smul' := by
          intro c y
          change τ (l (f (c • y))) = c * τ (l (f y))
          rw [map_smulₛₗ, map_smul, smul_eq_mul, map_mul, RingHomInvPair.comp_apply_eq] }
    exact Algebra.subset_adjoin ⟨f.symm x, m, rfl⟩
  · intro c
    exact (polynomialFunctions K V).algebraMap_mem (τ c)
  · intro a b _ _ ha hb
    simp only [Pi.add_apply, map_add]
    exact (polynomialFunctions K V).add_mem ha hb
  · intro a b _ _ ha hb
    simp only [Pi.mul_apply, map_mul]
    exact (polynomialFunctions K V).mul_mem ha hb

private theorem closure_conj (f : V ≃ₛₗ[σ] W)
    (R : G →* Module.End K V) (S : G →* Module.End L W)
    (h : ∀ g, f.conjRingEquiv (R g) = S g)
    (u : (Module.End K V)ˣ) (hu : u ∈ matrixClosure R) :
    Units.mapEquiv f.conjRingEquiv.toMulEquiv u ∈ matrixClosure S := by
  intro p hp hzero
  have he := hu _ (polynomialFunctions_pullback f p hp)
    (fun g => by rw [h g, hzero, map_zero])
  exact (map_eq_zero_iff τ τ.injective).mp he

/-- Semilinear conjugation carries the full matrix closure onto the new one. -/
theorem matrixClosure_conj_iff (f : V ≃ₛₗ[σ] W)
    (R : G →* Module.End K V) (S : G →* Module.End L W)
    (h : ∀ g, f.conjRingEquiv (R g) = S g) (u : (Module.End K V)ˣ) :
    u ∈ matrixClosure R ↔ Units.mapEquiv f.conjRingEquiv.toMulEquiv u ∈ matrixClosure S := by
  refine ⟨closure_conj f R S h u, fun hu => ?_⟩
  have hs (g : G) : f.symm.conjRingEquiv (S g) = R g := by
    change f.conjRingEquiv.symm (S g) = R g
    rw [← h, RingEquiv.symm_apply_apply]
  have hv := closure_conj f.symm S R hs _ hu
  let E := Units.mapEquiv f.conjRingEquiv.toMulEquiv
  change E.symm (E u) ∈ matrixClosure R at hv
  rwa [E.symm_apply_apply] at hv

private theorem radical_conj (f : V ≃ₛₗ[σ] W)
    (R : G →* Module.End K V) (S : G →* Module.End L W)
    (h : ∀ g, f.conjRingEquiv (R g) = S g)
    (hr : TrivialUnipotentRadical R) : TrivialUnipotentRadical S := by
  intro U hc hn hu
  let E := Units.mapEquiv f.conjRingEquiv.toMulEquiv
  have hE (g : G) : E (R.toHomUnits g) = S.toHomUnits g := Units.ext (h g)
  have hbot : U.comap E.toMonoidHom = ⊥ := by
    apply hr
    · intro u hmem
      exact (matrixClosure_conj_iff f R S h u).mpr (hc hmem)
    · intro g u hmem
      change E (R.toHomUnits g * u * (R.toHomUnits g)⁻¹) ∈ U
      rw [map_mul, map_mul, map_inv, hE]
      exact hn g (E u) hmem
    · intro u hmem
      apply (IsNilpotent.map_iff f.conjRingEquiv.injective).mp
      rw [map_sub, map_one]
      exact hu (E u) hmem
  apply (Subgroup.eq_bot_iff_forall U).mpr
  intro u hmem
  obtain ⟨x, rfl⟩ := E.surjective u
  have hx := (Subgroup.eq_bot_iff_forall _).mp hbot x hmem
  rw [hx, map_one]

theorem trivialUnipotentRadical_conj_iff (f : V ≃ₛₗ[σ] W)
    (R : G →* Module.End K V) (S : G →* Module.End L W)
    (h : ∀ g, f.conjRingEquiv (R g) = S g) :
    TrivialUnipotentRadical R ↔ TrivialUnipotentRadical S := by
  refine ⟨radical_conj f R S h, radical_conj f.symm S R ?_⟩
  intro g
  change f.conjRingEquiv.symm (S g) = R g
  rw [← h, RingEquiv.symm_apply_apply]

end

/-- Closedness of the image is tested only on invertible endomorphisms. -/
theorem closed_iff_matrixClosure (R : G →* Module.End K V) :
    ClosedInUnits (Set.range R) ↔ ∀ u ∈ matrixClosure R, u.val ∈ Set.range R := by
  constructor
  · intro h u hu
    apply h u.val u.isUnit
    exact fun p hp hz => hu _ hp (fun g => hz _ ⟨g, rfl⟩)
  · rintro h _ ⟨u, rfl⟩ hz
    apply h u
    intro p hp he
    exact hz p hp (by rintro _ ⟨g, rfl⟩; exact he g)

section
variable {σ : K →+* L} {τ : L →+* K} [RingHomInvPair σ τ] [RingHomInvPair τ σ]

theorem closed_range_conj_iff (f : V ≃ₛₗ[σ] W)
    (R : G →* Module.End K V) (S : G →* Module.End L W)
    (h : ∀ g, f.conjRingEquiv (R g) = S g) :
    ClosedInUnits (Set.range R) ↔ ClosedInUnits (Set.range S) := by
  rw [closed_iff_matrixClosure, closed_iff_matrixClosure]
  let E := Units.mapEquiv f.conjRingEquiv.toMulEquiv
  constructor
  · intro hr v hv
    obtain ⟨u, rfl⟩ := E.surjective v
    obtain ⟨g, hg⟩ := hr _ ((matrixClosure_conj_iff f R S h u).mpr hv)
    exact ⟨g, (h g).symm.trans (congrArg f.conjRingEquiv hg)⟩
  · intro hs u hu
    obtain ⟨g, hg⟩ := hs _ ((matrixClosure_conj_iff f R S h u).mp hu)
    exact ⟨g, f.conjRingEquiv.injective ((h g).trans hg)⟩

/-- Invariance is transported as a predicate on the submodule lattice. -/
theorem semisimple_conj_iff (f : V ≃ₛₗ[σ] W) (A : Module.End K V) :
    A.IsSemisimple ↔ (f.conjRingEquiv A).IsSemisimple := by
  let E := Submodule.orderIsoMapComap f
  have inv (X : Submodule L W) :
      X ∈ (f.conjRingEquiv A).invtSubmodule ↔ E.symm X ∈ A.invtSubmodule := by
    constructor
    · intro h v hv
      change f (A v) ∈ X
      have hx : f (A (f.symm (f v))) ∈ X := h hv
      rwa [f.symm_apply_apply] at hx
    · intro h w hw
      obtain ⟨v, rfl⟩ := f.surjective w
      change f (A (f.symm (f v))) ∈ X
      rw [f.symm_apply_apply]
      exact h (show v ∈ E.symm X from hw)
  rw [Module.End.isSemisimple_iff, Module.End.isSemisimple_iff]
  constructor
  · intro hp X hx
    obtain ⟨Y, hy, hc⟩ := hp _ ((inv X).mp hx)
    exact ⟨E Y, (inv _).mpr (by rwa [E.symm_apply_apply]), by simpa using E.isCompl hc⟩
  · intro hp X hx
    obtain ⟨Y, hy, hc⟩ := hp (E X) ((inv _).mpr (by rwa [E.symm_apply_apply]))
    exact ⟨E.symm Y, (inv _).mp hy, by simpa using E.symm.isCompl hc⟩

end
end


section
open Cardinal
/-- No topology on the field isomorphism is asserted. -/
theorem padicAlgCl_equiv_complex (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (PadicAlgCl ℓ ≃+* ℂ) := by
  have h₁ : #(ℚ_[ℓ]) ≤ 𝔠 := by
    calc
      _ ≤ #(PadicSeq ℓ) := Cardinal.mk_quotient_le
      _ ≤ #(ℕ → ℚ) := Cardinal.mk_le_of_injective (f := fun x : PadicSeq ℓ => x.val)
        (fun x y h => Subtype.ext h)
      _ = 𝔠 := by simp
  have h₂ : #(PadicAlgCl ℓ) = 𝔠 :=
    le_antisymm
      ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] (PadicAlgCl ℓ)).trans
        (max_le h₁ Cardinal.aleph0_le_continuum))
      (continuum_le_cardinal_of_module ℚ_[ℓ] (PadicAlgCl ℓ))
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (h₂ ▸ Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.mp (h₂.trans Cardinal.mk_complex.symm))

end

section
open FunctionFieldWeilProjection WeilGroupDegree

variable {K L G Δ V W : Type*} [Field K] [Field L] [Group G] [Group Δ]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  (e : K ≃+* L) (P : V ≃ₛₗ[e.toRingHom] W)
  {φ : Δ →* MulAut G} (B : (G ⋊[φ] Δ) →* Module.End K V)

theorem jordan_transport_iff (x s : G ⋊[φ] Δ) (u : G) :
    IsJordan (transport e P B) x s u ↔ IsJordan B x s u := by
  have hu : IsNilpotent (transport e P B (inl u) - 1) ↔ IsNilpotent (B (inl u) - 1) := by
    rw [← IsNilpotent.map_iff P.conjRingEquiv.injective, map_sub, map_one]
    rfl
  unfold SplittingQuotientJordan.IsJordan
  rw [hu, semisimple_conj_iff P (B s)]
  rfl

theorem hasJordan_transport_iff :
    HasJordan (transport e P B) ↔ HasJordan B := by
  unfold HasJordan
  exact forall_congr' fun x => exists_congr fun s => exists_congr fun u =>
    jordan_transport_iff e P B x s u

variable [CharZero K] [FiniteDimensional K V]

theorem ssPart_transport (hB : HasJordan B) (hT : HasJordan (transport e P B))
    (hi : Function.Injective (B.comp inl)) (x : G ⋊[φ] Δ) :
    ssPart (transport e P B) hT x = ssPart B hB x := by
  obtain ⟨u, hu⟩ := ssPart_spec B hB x
  obtain ⟨v, hv⟩ := ssPart_spec (transport e P B) hT x
  exact (jordan_unique B hi ((jordan_transport_iff e P B _ _ _).mp hv) hu).1

/-- The Frobenius class stays in the same twisted quotient of the abstract group. -/
theorem parameterClass_transport (hB : HasJordan B) (hT : HasJordan (transport e P B))
    (hi : Function.Injective (B.comp inl))
    {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite k]
    (q : ℕ) [Fact q.Prime] [CharP k q]
    (p : weilSubgroup (projection k F q) →* Δ)
    (ρ : weilSubgroup (projection k F q) →* G ⋊[φ] Δ)
    (w : weilSubgroup (projection k F q)) :
    FrobeniusClassTransport.parameterClass φ q p (transport e P B) hT ρ w =
      FrobeniusClassTransport.parameterClass φ q p B hB ρ w := by
  unfold FrobeniusClassTransport.parameterClass
  rw [ssPart_transport e P B hB hT hi]

end

end Liuxiv.FrobeniusCoefficientChange
end
