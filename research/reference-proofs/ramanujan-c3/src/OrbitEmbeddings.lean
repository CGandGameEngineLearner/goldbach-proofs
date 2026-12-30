import PinnedStabilizer
namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

variable (L : IntermediateField F (AlgebraicClosure F))
local notation "Ω" => AlgebraicClosure F

def restrict (σ : absoluteGaloisGroup F) : L →ₐ[F] Ω :=
  σ.toAlgHom.comp L.val

theorem restrict_surj : Function.Surjective (restrict L) := by
  intro i
  let e := i.liftNormal Ω
  refine ⟨AlgEquiv.ofBijective e (AlgHom.normal_bijective F Ω Ω e),?_⟩
  apply AlgHom.ext
  intro x
  exact i.liftNormal_commutes Ω x

theorem same_embedding (h : L.fixingSubgroup = stabilizer P b)
    (σ τ : absoluteGaloisGroup F) :
    restrict L σ = restrict L τ ↔ P.chars σ b = P.chars τ b := by
  have e : restrict L σ = restrict L τ ↔ τ⁻¹ * σ ∈ L.fixingSubgroup := by
    refine Iff.trans ?_ (IntermediateField.mem_fixingSubgroup_iff L (τ⁻¹ * σ)).symm
    constructor
    · intro he x hx
      change τ.symm (σ.toAlgHom x) = x
      exact τ.symm_apply_eq.mpr (DFunLike.congr_fun he (⟨x,hx⟩ : L))
    · intro he
      apply AlgHom.ext
      intro x
      exact τ.symm_apply_eq.mp (he x.val x.property)
  rw [e,h]
  change P.chars (τ⁻¹ * σ) b = b ↔ _
  rw [map_mul,map_inv,mul_apply_eq_comp]
  exact (P.chars τ).symm_apply_eq

def roots := Set.range fun σ : absoluteGaloisGroup F => P.chars σ b

def conjugate (i : L →ₐ[F] Ω) : roots P b :=
  ⟨P.chars ((restrict_surj L i).choose) b,_,rfl⟩

theorem conjugate_eq (h : L.fixingSubgroup = stabilizer P b) (σ : absoluteGaloisGroup F) :
    (conjugate P b L (restrict L σ)).val = P.chars σ b :=
  (same_embedding P b L h _ σ).mp (restrict_surj L _).choose_spec
