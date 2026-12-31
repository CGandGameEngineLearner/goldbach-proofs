import Mathlib.LinearAlgebra.RootSystem.Chain

namespace LanglandsGroups.ChevalleyAllTypes

open Set
variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced]

/-- All string identities, with α indexed by i. The independence assumption
excludes the hole at zero in a string through ±α. -/
theorem string_spec (i j : ι) (h : LinearIndependent R ![P.root i, P.root j]) :
    let p := P.chainBotCoeff i j
    let q := P.chainTopCoeff i j
    (∀ z : ℤ, P.root j + z • P.root i ∈ range P.root ↔ -(p : ℤ) ≤ z ∧ z ≤ q) ∧
    (p : ℤ) - q = P.pairingIn ℤ j i ∧ p + q ≤ 3 :=
  ⟨fun _ => P.root_add_zsmul_mem_range_iff h, P.chainBotCoeff_sub_chainTopCoeff h,
    P.chainBotCoeff_add_chainTopCoeff_le_three (i := i) (j := j)⟩

theorem string_triangle (i j : ι) (h : P.root i + P.root j ∈ range P.root) :
    let p := P.chainBotCoeff i j
    let q := P.chainTopCoeff i j
    (p + 1 = 1 ∧ 1 ≤ q ∧ q ≤ 3) ∨
    (p + 1 = 2 ∧ 1 ≤ q ∧ q ≤ 2) ∨
    (p + 1 = 3 ∧ q = 1 ∧ P.pairingIn ℤ j i = 1) := by
  have h₁ := P.one_le_chainTopCoeff_of_root_add_mem h
  have h₂ := P.chainBotCoeff_add_chainTopCoeff_le_three (i := i) (j := j)
  have h₃ := P.chainBotCoeff_sub_chainTopCoeff (P.linearIndependent_of_add_mem_range_root' h)
  dsimp
  omega

/-- One global lacing number, for each irreducible component. -/
theorem squared_lengths [P.IsIrreducible] [Nonempty ι] (B : P.InvariantForm) :
    ∃ i : ι, ∃ d : ℕ, 1 ≤ d ∧ d ≤ 3 ∧ ∀ k,
      B.form (P.root k) (P.root k) = B.form (P.root i) (P.root i) ∨
      B.form (P.root k) (P.root k) = (d : R) * B.form (P.root i) (P.root i) := by
  obtain ⟨i,j,h⟩ := B.exists_apply_eq_or
  rcases B.apply_eq_or i j with e|e|e|e|e
  · exact ⟨i,1,by decide,by decide, fun k => Or.inl ((h k).elim id (·.trans e.symm))⟩
  · exact ⟨j,2,by decide,by decide, fun k => (h k).symm.imp_right fun z => by simpa using z.trans e⟩
  · exact ⟨j,3,by decide,by decide, fun k => (h k).symm.imp_right fun z => by simpa using z.trans e⟩
  · exact ⟨i,2,by decide,by decide, fun k => (h k).imp_right fun z => by simpa using z.trans e⟩
  · exact ⟨i,3,by decide,by decide, fun k => (h k).imp_right fun z => by simpa using z.trans e⟩

end LanglandsGroups.ChevalleyAllTypes
