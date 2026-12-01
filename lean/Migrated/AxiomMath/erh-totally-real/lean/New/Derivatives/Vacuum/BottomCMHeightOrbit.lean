import New.Derivatives.Vacuum.CMReciprocityTransport
import New.Derivatives.Vacuum.YuanZhangFaltingsHeight
import Lib.CM.Colmez.FaltingsHeightReindex

/-!
# Bottom CM types on the embeddings of one integral model

The independent sign changes of the prime-norm quadratic extension carry the
vacuum CM type to every bottom type. Moving the distinguished embedding of a
single integral model moves its Lie characteristic polynomial by the same
automorphism. The resulting family has the original geometric Faltings height
at every type.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov
open ERH.CMReciprocityTransport
open scoped Classical
namespace ERH.BottomCMModelFamily

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k)

/-- The representative at the vacuum type fixes the chosen embedding of the
physical bottom model. -/
def orbitRepresentative (Φ : P.BottomCMType) : ℂ ≃+* ℂ :=
  if Φ = P.vacuumBottomCMType then 1 else (exists_aut_bottomCMTypeOfAut_eq P Φ).choose

@[simp] theorem orbitRepresentative_vacuum :
    orbitRepresentative P P.vacuumBottomCMType = 1 := by simp [orbitRepresentative]

theorem orbitRepresentative_type (Φ : P.BottomCMType) :
    bottomCMTypeOfAut P (orbitRepresentative P Φ) = Φ := by
  by_cases h : Φ = P.vacuumBottomCMType
  · subst Φ
    rw [orbitRepresentative_vacuum, bottomCMTypeOfAut_one]
  · simpa [orbitRepresentative, h] using (exists_aut_bottomCMTypeOfAut_eq P Φ).choose_spec

private def autReadings (σ : ℂ ≃+* ℂ) :
    ↥P.vacuumBottomCMType.1 ≃ ↥(bottomCMTypeOfAut P σ).1 where
  toFun i := ⟨(σ.toRingHom.comp i.1.toRingHom).toRatAlgHom, Finset.mem_image_of_mem _ i.2⟩
  invFun j := ⟨(σ.symm.toRingHom.comp j.1.toRingHom).toRatAlgHom,
    (mem_bottomCMTypeOfAut_iff P σ j.1).mp j.2⟩
  left_inv _ := Subtype.ext <| AlgHom.ext fun _ ↦ by simp
  right_inv _ := Subtype.ext <| AlgHom.ext fun _ ↦ by simp

variable {K : Type} [Field K] [NumberField K] (η : K →+* ℂ)
  {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A] [ModuleObj (𝓞 P.F) A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {m : 𝓞 P.F → Matrix ι ι (of K)}

omit [NumberField K] in
/-- Transport the vacuum Lie polynomial to an arbitrary conjugate embedding
of the same number field. -/
theorem charpoly_at_conjugate
    (hχ : ∀ a : 𝓞 P.F, ((m a).map η).charpoly =
      ∏ i : ↥P.vacuumBottomCMType.1, (Polynomial.X - Polynomial.C (i.1 (a : P.F))))
    (σ : ℂ ≃+* ℂ) (a : 𝓞 P.F) :
    ((m a).map (σ.toRingHom.comp η)).charpoly =
      ∏ j : ↥(bottomCMTypeOfAut P σ).1, (Polynomial.X - Polynomial.C (j.1 (a : P.F))) := by
  have h : ((m a).map (σ.toRingHom.comp η)).charpoly =
      (((m a).map η).charpoly).map σ.toRingHom := by
    rw [Matrix.charpoly_map, Matrix.charpoly_map, Polynomial.map_map]
  rw [h, hχ, Polynomial.map_prod]
  apply Fintype.prod_equiv (autReadings P σ)
  intro i
  simp [autReadings]

private theorem charpoly_reindex_map {R S α β : Type} [CommRing R] [CommRing S]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix α α R) (e : β ≃ α) (f : R →+* S) :
    ((M.submatrix e e).map f).charpoly = (M.map f).charpoly :=
  Matrix.charpoly_reindex e.symm (M.map f)

omit [NumberField K] in
private theorem charpoly_at_representative (Φ : P.BottomCMType)
    (hχ : ∀ a : 𝓞 P.F, ((m a).map η).charpoly =
      ∏ i : ↥P.vacuumBottomCMType.1, (Polynomial.X - Polynomial.C (i.1 (a : P.F))))
    (a : 𝓞 P.F) :
    ((m a).map ((orbitRepresentative P Φ).toRingHom.comp η)).charpoly =
      ∏ i : ↥Φ.val, (Polynomial.X - Polynomial.C (i.1 (a : P.F))) :=
  (charpoly_at_conjugate P η hχ _ a).trans
    (congrArg (fun S : P.BottomCMType ↦ ∏ i : ↥S.val, (Polynomial.X - Polynomial.C (i.1 (a : P.F))))
      (orbitRepresentative_type P Φ))

private theorem chartAtType
    (hchart : ∃ (V : A.left.Opens) (z : Fin (Module.finrank ℚ k) → Γ(A.left, V))
      (m : 𝓞 P.F → Matrix (Fin (Module.finrank ℚ k)) (Fin (Module.finrank ℚ k)) (of K)),
      IsLieChart A (genericBase K) V z m ∧ ∀ a : 𝓞 P.F, ((m a).map η).charpoly =
        ∏ i : ↥P.vacuumBottomCMType.1, (Polynomial.X - Polynomial.C (i.1 (a : P.F)))) (Φ : P.BottomCMType) :
    ∃ (V : A.left.Opens) (z : ↥Φ.val → Γ(A.left, V)) (m : 𝓞 P.F → Matrix ↥Φ.val ↥Φ.val (of K)),
      IsLieChart A (genericBase K) V z m ∧ ∀ a : 𝓞 P.F,
        ((m a).map ((orbitRepresentative P Φ).toRingHom.comp η)).charpoly =
          ∏ i : ↥Φ.val, (Polynomial.X - Polynomial.C (i.1 (a : P.F))) := by
  obtain ⟨V, z, m, hz, hχ⟩ := hchart
  let e : ↥Φ.val ≃ Fin (Module.finrank ℚ k) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, P.card_bottomCMType_val])
  refine ⟨V, z ∘ e, fun a ↦ (m a).submatrix e e, hz.reindex e, fun a ↦ ?_⟩
  exact (charpoly_reindex_map (m a) e ((orbitRepresentative P Φ).toRingHom.comp η)).trans
    (charpoly_at_representative P η Φ hχ a)

/-- Embedding-free assembly of `ERH.BottomCMModelFamily P` on a single integral abelian scheme
`A / Spec (𝓞 K)` with `hasH` (no projective embedding of the integral model required!). -/
def ofVacuumModel_of_hasHeight
    (hd : SmoothOfRelativeDimension (Module.finrank ℚ k) A.hom)
    (hasH : letI : New.ModuleObj ℤ A := New.instModuleObjInt
      ∃ (n : ℕ) (V : A.left.Opens) (z : Fin n → Γ(A.left, V))
        (m : ℤ → Matrix (Fin n) (Fin n) (of K)) (x : ℝ),
        IsLieChart A (genericBase K) V z m ∧ IsFaltingsHeight A z x)
    (hchart : ∃ (V : A.left.Opens) (z : Fin (Module.finrank ℚ k) → Γ(A.left, V))
      (m : 𝓞 P.F → Matrix (Fin (Module.finrank ℚ k)) (Fin (Module.finrank ℚ k)) (of K)),
      IsLieChart A (genericBase K) V z m ∧ ∀ a : 𝓞 P.F, ((m a).map η).charpoly =
        ∏ i : ↥P.vacuumBottomCMType.1, (Polynomial.X - Polynomial.C (i.1 (a : P.F)))) :
    ERH.BottomCMModelFamily P where
  K _ := K
  fieldK _ := inferInstanceAs (Field K)
  nfK _ := inferInstanceAs (NumberField K)
  embK Φ := (orbitRepresentative P Φ).toRingHom.comp η
  A _ := A
  isAbelian _ := inferInstanceAs (IsAbelianScheme A)
  smooth _ := hd
  hasHeight _ := hasH
  moduleF _ := inferInstanceAs (ModuleObj (𝓞 P.F) A)
  cmLieType := chartAtType P η hchart

/-- Assemble the receiver's geometric family on the supplied integral scheme
with its maximal-order action. Only the complex embedding and chart indexing
vary. -/
def ofVacuumModel {κ : Type} [Finite κ] {N : LineBundle A.left κ}
    (hN : N.IsProjEmbedding A.hom) (hd : SmoothOfRelativeDimension (Module.finrank ℚ k) A.hom)
    (hchart : ∃ (V : A.left.Opens) (z : Fin (Module.finrank ℚ k) → Γ(A.left, V))
      (m : 𝓞 P.F → Matrix (Fin (Module.finrank ℚ k)) (Fin (Module.finrank ℚ k)) (of K)),
      IsLieChart A (genericBase K) V z m ∧ ∀ a : 𝓞 P.F, ((m a).map η).charpoly =
        ∏ i : ↥P.vacuumBottomCMType.1, (Polynomial.X - Polynomial.C (i.1 (a : P.F)))) :
    ERH.BottomCMModelFamily P :=
  ofVacuumModel_of_hasHeight P η hd
    (letI : New.ModuleObj ℤ A := New.instModuleObjInt
     let ⟨V, z, m, hz, x, hx⟩ := exists_isLieChart_isFaltingsHeight hN hd
     ⟨_, V, z, m, x, hz, hx⟩) hchart

end ERH.BottomCMModelFamily
