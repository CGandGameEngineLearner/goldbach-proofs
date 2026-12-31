import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.WeilQuotient
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Index

namespace LanglandsBCKit.LocalInterfaces

/-! In a compatible square of geometric reciprocity maps the finite
abelian quotient automatically has the norm kernel and norm index. -/

noncomputable section
namespace LanglandsBCLocal.GL2.Reciprocity

universe u v
variable {K W : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {L V : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [Algebra K L]
  (R : Reciprocity K W) (s : W →* (L ≃ₐ[K] L))
  (ab : ∀ a b : L ≃ₐ[K] L, Commute a b) (hs : IsOpen (s.ker : Set W))
  (S : Reciprocity L V) (j : V →* W)
  (hj : j.range = s.ker) (square : R.invArt.comp j = (Units.map (Algebra.norm K)).comp S.invArt)

include hj square

theorem normKernel : (R.finiteMap s ab hs).ker = (Units.map (Algebra.norm K (S := L))).range := by
  ext u
  constructor
  · obtain ⟨w,rfl⟩ := R.laws.onto u
    rw [MonoidHom.mem_ker,R.finiteMapApply, ← MonoidHom.mem_ker, ← hj]
    rintro ⟨v,rfl⟩
    exact ⟨S.invArt v,(DFunLike.congr_fun square v).symm⟩
  · rintro ⟨l,rfl⟩
    obtain ⟨v,rfl⟩ := S.laws.onto l
    change (R.finiteMap s ab hs) (((Units.map (Algebra.norm K)).comp S.invArt) v) = 1
    rw [← square,MonoidHom.comp_apply,R.finiteMapApply]
    exact MonoidHom.mem_ker.mp (hj.le ⟨v,rfl⟩)

include ab hs in
theorem normIndex [FiniteDimensional K L] [IsGalois K L] (onto : Function.Surjective s) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  rw [← R.normKernel s ab hs S j hj square,Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (R.finiteMapOnto s ab hs onto),Subgroup.card_top,
    IsGalois.card_aut_eq_finrank]

end LanglandsBCLocal.GL2.Reciprocity
end

end LanglandsBCKit.LocalInterfaces
