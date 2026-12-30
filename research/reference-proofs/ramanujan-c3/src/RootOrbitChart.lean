import SplitCoordinates
namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

variable (L : IntermediateField F (AlgebraicClosure F))
local notation "Ω" => AlgebraicClosure F

structure OrbitChart (P : PinnedAction D) (b : Weight r)
    (L : IntermediateField F (AlgebraicClosure F)) (d : ℕ) where
  basis : Module.Basis (Fin d) F L
  index : (L →ₐ[F] Ω) ≃ roots P b
  equivariant : ∀ (σ : absoluteGaloisGroup F) (i : L →ₐ[F] Ω),
    (index (σ.toAlgHom.comp i)).val = P.chars σ (index i).val
  split : (Fin d → Ω) ≃ₗ[Ω] (roots P b → Ω)
  evaluation : ∀ x i, split x (index i) = ∑ j, i (basis j) * x j

theorem make_chart [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (h : L.fixingSubgroup = stabilizer P b) :
    Nonempty (OrbitChart P b L (Nat.card (roots P b))) := by
  rw [root_degree P b L h]
  let u := Module.finBasis F L
  obtain ⟨T,hT⟩ := split_coordinates u
  let e := rootEquiv P b L h
  refine ⟨⟨u,e,root_action P b L h,T.trans (LinearEquiv.funCongrLeft Ω Ω e.symm),?_⟩⟩
  intro x i
  change T x (e.symm (e i)) = _
  rw [Equiv.symm_apply_apply,hT]

variable {P b L} {d : ℕ} (C : OrbitChart P b L d)

theorem rational_split (x : L) (i : L →ₐ[F] Ω) :
    C.split (fun j => algebraMap F Ω (C.basis.equivFun x j)) (C.index i) = i x := by
  rw [C.evaluation]
  have eq := congrArg i (C.basis.sum_repr x)
  rw [map_sum] at eq
  refine Eq.trans (Finset.sum_congr rfl ?_) eq
  intro j _
  rw [map_smul,Algebra.smul_def,mul_comm]
  rfl

theorem rational_action (σ : absoluteGaloisGroup F) (x : L) (i : L →ₐ[F] Ω) :
    let t := C.split (fun j => algebraMap F Ω (C.basis.equivFun x j))
    t (C.index (σ.toAlgHom.comp i)) = σ.toAlgHom (t (C.index i)) := by
  dsimp only
  rw [rational_split,rational_split]
  rfl
