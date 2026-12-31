
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.Diagonal
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.Permutation

/-! Coordinate-free regressions for all parabolic pairs and all basis
vectors, plus independent values at every group element. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

open Finset

namespace DualitySystem
variable {S W : Type*} [Group W] [Fintype S] [Fintype W]
  {A : Weyl S W} {K : Finset S → Type*} [∀ I, AddCommGroup (K I)]

theorem principal (P : DualitySystem A K) (v : K ∅) :
    P.D univ (P.ind ∅ univ v) = P.ind ∅ univ (P.tr A.longest ∅ ∅ v) := by
  have h : A.cut A.longest univ ∅ = ∅ := by ext; simp
  have e : A.longestIn ∅ = 1 := by
    by_contra ne
    obtain ⟨i,hi,_⟩ := A.descent (A.split ∅).2.1 ne
    exact notMem_empty i hi
  rw [P.intertwine_self h,e,mul_one,D_apply,powerset_empty,sum_singleton,
    P.res_id,P.ind_id,card_empty,pow_zero,one_smul]

end DualitySystem

namespace Regression
open Characters SmallTypes

theorem a1_exchange :
    (model a1).D univ (trivial a1 univ) = -(model a1).steinberg (trivial a1) ∧
    (model a1).D univ ((model a1).steinberg (trivial a1)) = -trivial a1 univ := by
  constructor
  · simpa using (model a1).trivial_to_steinberg _ (res_trivial a1)
  · simpa using (model a1).steinberg_to_trivial (weyl_invariant a1) _ (res_trivial a1)

theorem a1_principal (v : K a1 ∅) :
    (model a1).D univ ((model a1).ind ∅ univ v) =
      (model a1).ind ∅ univ ((model a1).tr (a1.s ()) ∅ ∅ v) :=
  (model a1).principal v

theorem a1_square : ((model a1).D univ).comp ((model a1).D univ) = LinearMap.id :=
  (model a1).involution (weyl_invariant a1)

theorem a1_values (v : K a1 univ) (t : DihedralGroup 1) :
    ev a1 univ t ((model a1).D univ v) = (-1 : ℤ)^a1.len t * ev a1 univ t v := by
  rw [eval_D a1 (by decide),diagonal_a1]

theorem a2_mackey_all16 (J I : Finset Bool) (f : K a2 I) :
    res a2 J univ (ind a2 I univ f) =
      ∑ x ∈ a2.reps J I, ind a2 (a2.cut x J I) J
        (tr a2 x (a2.cut x⁻¹ I J) (a2.cut x J I) (res a2 (a2.cut x⁻¹ I J) I f)) :=
  mackey a2 J I f

theorem a2_exchange :
    (model a2).D univ (trivial a2 univ) = (model a2).steinberg (trivial a2) ∧
    (model a2).D univ ((model a2).steinberg (trivial a2)) = trivial a2 univ := by
  constructor
  · rw [(model a2).trivial_to_steinberg _ (res_trivial a2),card_univ,Fintype.card_bool,
      show (-1 : ℤ)^2 = 1 by decide, one_smul]
  · rw [(model a2).steinberg_to_trivial (weyl_invariant a2) _ (res_trivial a2),card_univ,Fintype.card_bool,
      show (-1 : ℤ)^2 = 1 by decide, one_smul]

theorem a2_square : ((model a2).D univ).comp ((model a2).D univ) = LinearMap.id :=
  (model a2).involution (weyl_invariant a2)

theorem a2_basis (c : ConjClasses (a2.par univ)) :
    (model a2).D univ ((model a2).D univ (basis a2 univ c)) = basis a2 univ c :=
  basis_square a2 c

theorem a2_values (v : K a2 univ) (t : DihedralGroup 3) :
    ev a2 univ t ((model a2).D univ v) = (-1 : ℤ)^a2.len t * ev a2 univ t v := by
  rw [eval_D a2 (by decide),diagonal_a2]

theorem a2_twist (v : K a2 {false}) :
    (model a2).D univ ((model a2).ind {false} univ v) =
      (model a2).ind {true} univ
        ((model a2).tr (a2.longest * a2.longestIn {false}) {false} {true}
          ((model a2).D {false} v)) := by
  rw [(model a2).intertwine_twisted, a2_opposition]

theorem b2_mackey_all16 (J I : Finset Bool) (f : K b2 I) :
    res b2 J univ (ind b2 I univ f) =
      ∑ x ∈ b2.reps J I, ind b2 (b2.cut x J I) J
        (tr b2 x (b2.cut x⁻¹ I J) (b2.cut x J I) (res b2 (b2.cut x⁻¹ I J) I f)) :=
  mackey b2 J I f

theorem b2_exchange :
    (model b2).D univ (trivial b2 univ) = (model b2).steinberg (trivial b2) ∧
    (model b2).D univ ((model b2).steinberg (trivial b2)) = trivial b2 univ := by
  constructor
  · rw [(model b2).trivial_to_steinberg _ (res_trivial b2),card_univ,Fintype.card_bool,
      show (-1 : ℤ)^2 = 1 by decide, one_smul]
  · rw [(model b2).steinberg_to_trivial (weyl_invariant b2) _ (res_trivial b2),card_univ,Fintype.card_bool,
      show (-1 : ℤ)^2 = 1 by decide, one_smul]

theorem b2_square : ((model b2).D univ).comp ((model b2).D univ) = LinearMap.id :=
  (model b2).involution (weyl_invariant b2)

theorem b2_basis (c : ConjClasses (b2.par univ)) :
    (model b2).D univ ((model b2).D univ (basis b2 univ c)) = basis b2 univ c :=
  basis_square b2 c

theorem b2_values (v : K b2 univ) (t : DihedralGroup 4) :
    ev b2 univ t ((model b2).D univ v) = (-1 : ℤ)^b2.len t * ev b2 univ t v := by
  rw [eval_D b2 (by decide),diagonal_b2]

end Regression
end LFInfra.AubertZelevinsky
