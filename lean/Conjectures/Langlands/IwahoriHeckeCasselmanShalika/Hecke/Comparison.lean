
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.Hecke.Ring
import Mathlib.Basic.Complex.Basic

/-! Recognizing a Hecke pair from finite orbits, and transporting a spherical transform.
The external clients supply the actual project transforms and check the coefficient formula. -/


noncomputable section
namespace LFInfra.Hecke

open scoped Pointwise Classical

variable {G : Type*} [Group G] {Δ : Submonoid G} {H J K L : Subgroup G}
variable {R : Type*} [CommSemiring R]

theorem triple_of_finite_pieces (K : Subgroup G) (h : ∀ x, (pieces K K x).Finite) :
    IsHeckeTriple ⊤ K K := by
  have fin (x : G) : (ConjAct.toConjAct x • K).IsFiniteRelIndex K := by
    rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.finiteIndex_iff_finite_quotient]
    have := Set.finite_coe_iff.mpr (h x)
    exact Finite.of_equiv _ (piecesEquiv K K x)
  apply IsHeckeTriple.of_diagonal le_top
  intro x _
  refine ⟨fin x, ?_⟩
  change K.IsFiniteRelIndex (ConjAct.toConjAct x • K)
  have e := (fin x⁻¹).relIndex_ne_zero
  rw [← Subgroup.relIndex_pointwise_smul (ConjAct.toConjAct x), ConjAct.toConjAct_inv,
    smul_inv_smul] at e
  exact ⟨e⟩

theorem triple_comap {A : Type*} [Group A] (ι : A →* G) (K : Subgroup G)
    [IsHeckeTriple (⊤ : Submonoid G) K K] : IsHeckeTriple ⊤ (K.comap ι) (K.comap ι) := by
  apply IsHeckeTriple.of_diagonal le_top
  intro x _
  change (ConjAct.toConjAct x • K.comap ι).Commensurable (K.comap ι)
  have e : ConjAct.toConjAct x • K.comap ι =
      (ConjAct.toConjAct (ι x) • K).comap ι := by
    ext a
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_comap, Subgroup.mem_comap,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, ConjAct.toConjAct_smul]
    simp only [map_mul, map_inv]
  rw [e]
  exact (IsHeckeTriple.commensurable_conjAct_right (H₁ := K) (H₂ := K)
    (⟨ι x, trivial⟩ : (⊤ : Submonoid G))).comap ι

open scoped Hecke

variable [IsHeckeTriple (⊤ : Submonoid G) K K]

/-- Literal product coefficients with each xK of volume one. -/
theorem spherical_coefficients (f g : HeckeRing ⊤ K ℂ) :
    (expand (f * g)).val = (expand f).val.sum fun q c =>
      c • (expand g).val.equivMapDomain (MulAction.toPerm q.out) := by
  rw [expand_mul]
  rfl

/-- Compose a spherical transform with expansion. Only the concrete kernel operations
enter the hypotheses, even if the target presents the source via transported structures. -/
def nativeIso {B : Type*} [Semiring B] [Algebra R B] (e : Kernel R K K ≃ B)
    (add : ∀ f g, e (f + g) = e f + e g)
    (smul : ∀ (r : R) f, e (r • f) = r • e f)
    (mul : ∀ f g, e (conv f g) = e f * e g) :
    HeckeRing ⊤ K R ≃ₐ[R] B := by
  let l : Kernel R K K ≃ₗ[R] B := { e with map_add' := add, map_smul' := smul }
  let t : HeckeRing ⊤ K R ≃ₗ[R] B := cosetEquiv.trans l
  have m (f g) : t (f * g) = t f * t g := by
    change e (expand (f * g)) = e (expand f) * e (expand g)
    rw [expand_mul, mul]
  let p : HeckeRing ⊤ K R ≃* B := { t.toEquiv with map_mul' := m }
  exact AlgEquiv.ofLinearEquiv t p.map_one m

end LFInfra.Hecke
