import Lib.CM.Colmez.TangentMapFunctor
import Lib.CM.Colmez.TangentTransport
import Lib.CM.Colmez.UniformisationPeriodDatum
import Lib.CM.Colmez.HodgeDualPair
import Lib.CM.Colmez.HodgeDualAdjoint

/-!
# An endomorphism on a complex fibre in the coordinates of a period datum

Let `A` be a group object over `𝓞 K` with a chart `z` at the origin, `α` an additive endomorphism
of `A` whose tangent map in the chart has matrix `M` over `K`, `A'` the complex fibre at an
embedding `σ` with the endomorphism `αD` induced by `α`, `v` a uniformisation of `A'`, and `P` the
period matrix of the chart for `v`.

* `lift_endo_mulVec`: a complex linear lift `L` of `αD` (`v (L x) = v x ≫ αD`) satisfies
  `L ∘ P = P ∘ σ(M)`.
* `lift_endo_eq_of_periodMatrix_one`: if `P = 1`, then `L = σ(M)`; so for an eigen-chart (`M`
  diagonal) the endomorphism is diagonal in `v`, with entries the images under `σ`.
* `periodMatrix_diagonal_of_endos`: if for any two indices `j ≠ k` some endomorphism has a
  diagonal tangent matrix with entries `τ j ≠ τ k` and lifts to the diagonal map with entries
  `σ (τ i)`, then the period matrix `P` is diagonal.
* `eq_diagonal_conj_of_adjoint`: a linear map that is adjoint for the Hodge pairing to a
  diagonal map is the diagonal map with the conjugate entries.

Applied to the multiplications of a CM order these give diagonal period data at every embedding
for a member and its dual (`erh/designs/t4-p1-dual-model-and-hodge-pairing-erh-14.md` §22 (i),
(ii)). The action is used only through its endomorphisms, so the statements do not depend on
which ring the module structures of the group objects are taken over.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety
open scoped MonoidalCategory ComplexConjugate

namespace New.Arakelov

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A] {σ : K →+* ℂ}
  {A' : Over (Spec (of ℂ))} [AddObj A'] [ModuleObj O A']
  {p : (Over.map (complexBase σ)).obj A' ⟶ A}
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {m : O → Matrix ι ι (of K)}

omit [NumberField K] in
/-- The correspondence between the points of the complex fibre and the points over the complex
base carries an endomorphism of the fibre to the endomorphism it covers. -/
lemma fibrePointEquiv_comp_endo (hp : IsGroupBaseChange (complexBase σ) p) (α : A ⟶ A)
    (αD : A' ⟶ A') (hα : αD.left ≫ p.left = p.left ≫ α.left) (x : ComplexPoint A') :
    fibrePointEquiv hp (x ≫ αD) = fibrePointEquiv hp x ≫ α := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, fibrePointEquiv_left, fibrePointEquiv_left, Over.comp_left, Category.assoc,
    hα, Category.assoc]

/-- **The lift of an endomorphism and the period matrix.** -/
theorem lift_endo_mulVec (hz : IsLieChart A (genericBase K) V z m)
    (hp : IsGroupBaseChange (complexBase σ) p) (v : Uniformisation A' (ι → ℂ))
    {Λ : Submodule ℤ (ι → ℂ)} {P : Matrix ι ι ℂ} {κ : ℝ}
    (hper : IsPeriodDatumOn A z σ ((fibrePointEquiv hp).toAddMonoidHom.comp v.expMap) Λ P κ)
    (hP : P.det ≠ 0) (α : A ⟶ A) [IsAdditive α] (αD : A' ⟶ A')
    (hα : αD.left ≫ p.left = p.left ≫ α.left) (L : (ι → ℂ) →L[ℂ] (ι → ℂ))
    (hL : ∀ x, v.expMap (L x) = v.expMap x ≫ αD) (u : ι → ℂ) :
    L (P.mulVec u) =
      (P * (LinearMap.toMatrix' (tangentMapₗ α z hz hz (genDualBase_eq K))).map σ).mulVec u := by
  obtain ⟨-, -, -, hol, -, -, der, -, -⟩ := hper
  have hF : ∀ x, ((fibrePointEquiv hp).toAddMonoidHom.comp v.expMap) (L x) =
      compHom α (T := Over.mk (complexBase σ))
        (((fibrePointEquiv hp).toAddMonoidHom.comp v.expMap) x) := fun x ↦ by
    change fibrePointEquiv hp (v.expMap (L x)) = fibrePointEquiv hp (v.expMap x) ≫ α
    rw [hL, fibrePointEquiv_comp_endo hp α αD hα]
  exact mulVec_eq_of_transport (IsTangentTransport.of_hom α hz hz) hz (hol 0) (hol 0) L hF hP
    der der u

/-- **With period matrix `1`, an endomorphism lifts to its tangent matrix.** -/
theorem lift_endo_eq_of_periodMatrix_one (hz : IsLieChart A (genericBase K) V z m)
    (hp : IsGroupBaseChange (complexBase σ) p) (v : Uniformisation A' (ι → ℂ))
    {Λ : Submodule ℤ (ι → ℂ)} {κ : ℝ}
    (hper : IsPeriodDatumOn A z σ ((fibrePointEquiv hp).toAddMonoidHom.comp v.expMap) Λ
      (1 : Matrix ι ι ℂ) κ)
    (α : A ⟶ A) [IsAdditive α] (αD : A' ⟶ A') (hα : αD.left ≫ p.left = p.left ≫ α.left)
    (L : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hL : ∀ x, v.expMap (L x) = v.expMap x ≫ αD) (u : ι → ℂ) :
    L u = ((LinearMap.toMatrix' (tangentMapₗ α z hz hz (genDualBase_eq K))).map σ).mulVec u := by
  have h := lift_endo_mulVec hz hp v hper (by simp) α αD hα L hL u
  rwa [Matrix.one_mulVec, Matrix.one_mul] at h

/-- **The period matrix of an eigen-chart is diagonal** when, for any two indices, some
endomorphism with a diagonal tangent matrix separating them is diagonal in the uniformisation
with the same entries. -/
theorem periodMatrix_diagonal_of_endos (hz : IsLieChart A (genericBase K) V z m)
    (hp : IsGroupBaseChange (complexBase σ) p) (v : Uniformisation A' (ι → ℂ))
    {Λ : Submodule ℤ (ι → ℂ)} {P : Matrix ι ι ℂ} {κ : ℝ}
    (hper : IsPeriodDatumOn A z σ ((fibrePointEquiv hp).toAddMonoidHom.comp v.expMap) Λ P κ)
    (hP : P.det ≠ 0)
    (hsep : ∀ j k : ι, j ≠ k → ∃ (α : A ⟶ A) (_ : IsAdditive α) (αD : A' ⟶ A') (τ : ι → K),
      αD.left ≫ p.left = p.left ≫ α.left ∧
      LinearMap.toMatrix' (tangentMapₗ α z hz hz (genDualBase_eq K)) = Matrix.diagonal τ ∧
      (∀ x : ι → ℂ, v.expMap (fun i ↦ σ (τ i) * x i) = v.expMap x ≫ αD) ∧ τ j ≠ τ k) :
    P = Matrix.diagonal fun j ↦ P j j := by
  ext j k
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hjk]
    obtain ⟨α, hadd, αD, τ, hα, hM, hact, ha⟩ := hsep j k hjk
    let L : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
      ContinuousLinearMap.pi fun i ↦ σ (τ i) • ContinuousLinearMap.proj i
    have hL : ∀ x, v.expMap (L x) = v.expMap x ≫ αD := fun x ↦ hact x
    have h := congrFun (lift_endo_mulVec hz hp v hper hP α αD hα L hL (Pi.single k 1)) j
    rw [hM, Matrix.diagonal_map (map_zero σ), Matrix.mulVec_single_one, Matrix.mulVec_single_one,
      Matrix.col_apply, Matrix.mul_diagonal] at h
    change σ (τ j) * P j k = P j k * σ (τ k) at h
    have h2 : (σ (τ j) - σ (τ k)) * P j k = 0 := by rw [sub_mul, h]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (σ.injective (sub_eq_zero.mp h3)) ha
    · exact h3

omit [DecidableEq ι] in
/-- **The adjoint of a diagonal map for the Hodge pairing** is the diagonal map with the conjugate
entries. -/
theorem eq_diagonal_conj_of_adjoint (c : ι → ℂ) (S' : (ι → ℂ) →L[ℂ] (ι → ℂ))
    (h : ∀ w z, ERH.Colmez.hodgePeriodPairing ι (S' w) z =
      ERH.Colmez.hodgePeriodPairing ι w (fun i ↦ c i * z i)) (w : ι → ℂ) :
    S' w = fun i ↦ conj (c i) * w i := by
  have hinj := LinearMap.ker_eq_bot.mp (ERH.Colmez.hodgePeriodPairing_nondegenerate ι).ker_eq_bot
  apply hinj
  apply LinearMap.ext
  intro z
  rw [h, hodgePeriodPairing_diagonal_adjoint]

end New.Arakelov
