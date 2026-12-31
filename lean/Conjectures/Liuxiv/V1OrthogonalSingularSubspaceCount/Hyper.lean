import Mathlib
namespace OSCount
open Module
set_option maxHeartbeats 400000 in
theorem hyper {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W : Submodule K V) (d : ℕ) (hd : Module.finrank K W = d+1) :
    Nat.card {U : Submodule K V // U ≤ W ∧ Module.finrank K U = d} =
      ∑ i ∈ Finset.range (d+1), Fintype.card K ^ i := by
  let e : {U : Submodule K V // U ≤ W ∧ finrank K U = d} ≃
      {U : Submodule K W // finrank K U = d} := {
    toFun := fun U => ⟨U.1.comap W.subtype,
      (Submodule.comapSubtypeEquivOfLe U.2.1).finrank_eq.trans U.2.2⟩
    invFun := fun U => ⟨U.1.map W.subtype, Submodule.map_subtype_le W U.1,
      (Submodule.equivMapOfInjective W.subtype W.subtype_injective U.1).finrank_eq.symm.trans U.2⟩
    left_inv := fun U => Subtype.ext ((Submodule.map_comap_subtype W U.1).trans (inf_of_le_right U.2.1))
    right_inv := fun U => Subtype.ext (Submodule.comap_map_eq_of_injective W.subtype_injective U.1)
  }
  let f : {U : Submodule K W // finrank K U = d} ≃
      {L : Submodule K (Module.Dual K W) // finrank K L = 1} := {
    toFun := fun U => ⟨U.1.dualAnnihilator, by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U.1
      rw [U.2, hd] at h
      omega⟩
    invFun := fun L => ⟨L.1.dualCoannihilator, by
      have h := Subspace.finrank_add_finrank_dualCoannihilator_eq L.1
      rw [L.2, hd] at h
      omega⟩
    left_inv := fun _ => Subtype.ext Subspace.dualAnnihilator_dualCoannihilator_eq
    right_inv := fun _ => Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq
  }
  rw [Nat.card_congr e, Nat.card_congr f, ← Nat.card_congr (Projectivization.equivSubmodule K (Module.Dual K W)),
    Projectivization.card_of_finrank K (Module.Dual K W) (by rw [Subspace.dual_finrank_eq,hd] : finrank K (Module.Dual K W) = d+1),
    Nat.card_eq_fintype_card]
end OSCount
