import OpenRealization
namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

def stabilizer : Subgroup (absoluteGaloisGroup F) where
  carrier := {σ | P.chars σ b = b}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change P.chars (g*h) b = b
    rw [map_mul,mul_apply_eq_comp,show P.chars h b = b from hh]
    exact hg
  inv_mem' := by
    intro g hg
    change P.chars g⁻¹ b = b
    rw [map_inv]
    exact (P.chars g).symm_apply_eq.mpr (show P.chars g b = b from hg).symm

local instance : Group B.Delta := B.groupDelta

theorem kernel_fixes : B.action.ker ≤ stabilizer P b := by
  intro σ h
  have he : P.lift σ = 1 := (P.factors σ 1 (MonoidHom.mem_ker.mp h |>.trans
    (map_one B.action).symm)).trans (map_one P.lift)
  change P.chars σ b = b
  apply Reynolds.character_injective
  apply MonoidHom.ext
  intro t
  obtain ⟨s,hs,hb⟩ := P.transport σ t
  have eq : t = s := D.target.injective (by simpa [he,dualConj] using hs)
  subst s
  exact congrArg Units.val (hb b)

theorem open_stabilizer : IsOpen (stabilizer P b : Set (absoluteGaloisGroup F)) :=
  Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
    (B.locallyConstant.mem_nhds B.action.ker.one_mem) (kernel_fixes P b))

theorem exists_field :
    ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧
      Algebra.IsSeparable F L ∧ L.fixingSubgroup = stabilizer P b :=
  realize_open (F := F) (K := AlgebraicClosure F) (stabilizer P b) (open_stabilizer P b)
