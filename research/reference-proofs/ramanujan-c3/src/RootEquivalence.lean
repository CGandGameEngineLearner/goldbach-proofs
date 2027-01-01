import OrbitEmbeddings
namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

variable (L : IntermediateField F (AlgebraicClosure F))
local notation "Ω" => AlgebraicClosure F

def rootEquiv (h : L.fixingSubgroup = stabilizer P b) :
    (L →ₐ[F] Ω) ≃ roots P b := by
  apply Equiv.ofBijective (conjugate P b L)
  constructor
  · intro i j e
    obtain ⟨σ,rfl⟩ := restrict_surj L i
    obtain ⟨τ,rfl⟩ := restrict_surj L j
    apply (same_embedding P b L h σ τ).mpr
    rw [← conjugate_eq P b L h σ,← conjugate_eq P b L h τ,e]
  · rintro ⟨_,σ,rfl⟩
    exact ⟨restrict L σ,Subtype.ext (conjugate_eq P b L h σ)⟩

theorem root_action (h : L.fixingSubgroup = stabilizer P b)
    (σ : absoluteGaloisGroup F) (i : L →ₐ[F] Ω) :
    (rootEquiv P b L h (σ.toAlgHom.comp i)).val =
      P.chars σ (rootEquiv P b L h i).val := by
  obtain ⟨τ,rfl⟩ := restrict_surj L i
  change (conjugate P b L (restrict L (σ * τ))).val =
    P.chars σ (conjugate P b L (restrict L τ)).val
  rw [conjugate_eq P b L h,conjugate_eq P b L h,map_mul,mul_apply_eq_comp]

theorem root_degree [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (h : L.fixingSubgroup = stabilizer P b) :
    Nat.card (roots P b) = Module.finrank F L := by
  rw [← Nat.card_congr (rootEquiv P b L h),← Field.finSepDegree_eq_finrank_of_isSeparable F L]
  exact (Field.finSepDegree_eq_of_isAlgClosed F L Ω).symm

theorem simple_orbit (hb : SimpleWeight D.target D.borel b) (a : roots P b) :
    SimpleWeight D.target D.borel a.val := by
  obtain ⟨_,σ,rfl⟩ := a
  exact (P.preserve σ b hb).1
