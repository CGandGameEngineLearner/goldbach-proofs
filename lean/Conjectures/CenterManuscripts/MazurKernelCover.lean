import Mathlib

theorem Conjectures.CenterManuscripts.MazurKernelCover : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let G := E.toAffine.Point; let T := {P : G | ∃ n : ℕ, 0 < n ∧ n • P = 0}; T.Finite → T.ncard ≤ 16 → ∀ P : G, (P ∈ T ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ j • P = 0)) := by
  intro E _ G T fin bd P
  let S := AddCommGroup.torsion G
  have eq : T = (S : Set G) := by
    ext x
    change (∃ n : ℕ, 0 < n ∧ n • x = 0) ↔ x ∈ AddCommGroup.torsion G
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
  rw [eq] at fin bd ⊢
  let _ : Finite S := fin.to_subtype
  constructor
  · intro hp
    let x : S := ⟨P, hp⟩
    have card : Nat.card S ≤ 16 := by
      rw [← Nat.card_coe_set_eq] at bd
      exact bd
    refine ⟨Nat.card S, Nat.card_pos, card, ?_⟩
    have h : Nat.card S • x = 0 := card_nsmul_eq_zero'
    exact (S.coe_nsmul x _).symm.trans (congrArg (fun v : S => (v : G)) h)
  · rintro ⟨j, hj, _, hp⟩
    exact (AddCommGroup.mem_torsion P).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨j,hj,hp⟩)
