import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.WeakBombieriLangClosedCover

namespace OAI.NumberTheory.Vojta

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Topology

private theorem proper_closed_irreducible_dim_le_one {X : Type*}
    [TopologicalSpace X] [IrreducibleSpace X] (hDim : topologicalKrullDim X ≤ 2)
    {T : Set X} (hClosed : IsClosed T) (hIrred : IsIrreducible T) (hProper : T ≠ Set.univ) :
    topologicalKrullDim T ≤ 1 := by
  letI : IrreducibleSpace T := isIrreducible_iff_irreducibleSpace.mp hIrred
  letI : Nonempty (IrreducibleCloseds T) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩⟩
  let ambient : IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hInc : IsInducing (Subtype.val : T → X) := IsInducing.subtypeVal
  let f := IrreducibleCloseds.map (Subtype.val : T → X) hInc.continuous
  have hLt (C : IrreducibleCloseds T) : f C < ambient := by
    have hSub : (f C : Set X) ⊆ T := by
      change closure (Subtype.val '' (C : Set T)) ⊆ T
      exact closure_minimal (by rintro _ ⟨t, _, rfl⟩; exact t.property) hClosed
    refine lt_of_le_of_ne (hSub.trans (Set.subset_univ _)) ?_
    intro hEq
    rw [hEq] at hSub
    exact hProper (Set.eq_univ_of_univ_subset hSub)
  have hLift : StrictMono (WithTop.recTopCoe ambient f) :=
    WithTop.strictMono_iff.mpr ⟨IrreducibleCloseds.map_strictMono_of_isInducing hInc, hLt⟩
  have hBound := krullDim_le_of_strictMono _ hLift
  rw [krullDim_WithTop] at hBound
  change topologicalKrullDim T + 1 ≤ topologicalKrullDim X at hBound
  by_contra! hLarge
  have hTwo : (2 : WithBot ℕ∞) ≤ topologicalKrullDim T := by
    exact (ENat.WithBot.add_one_le_iff (n := 1)).2 hLarge
  have hThree : (3 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    calc
      3 = (2 : WithBot ℕ∞) + 1 := by norm_num
      _ ≤ topologicalKrullDim T + 1 := add_le_add_left hTwo 1
      _ ≤ topologicalKrullDim X := hBound
  exact (by norm_num : ¬ (3 : WithBot ℕ∞) ≤ 2) (hThree.trans hDim)

/-- On a projective surface of general type, weak Bombieri–Lang confines the
rational points to finitely many irreducible closed sets of dimension at most one. -/
theorem exists_finite_curve_cover_of_weak_bombieri_lang
    (weak : WeakBombieriLang) {K : Type} [Field K] [CharZero K]
    (hK : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} (π : X ⟶ sp K) [GeometricallyIntegral π]
    (hProjective : Projective π) (hDim : topologicalKrullDim X = 2)
    (hGeneralType : GeneralType π ∅) :
    ∃ C : Set (Set X), C.Finite ∧
      (∀ T ∈ C, IsClosed T ∧ IsIrreducible T ∧ topologicalKrullDim T ≤ 1) ∧
      ∀ p : sp K ⟶ X, p ≫ π = 𝟙 _ → ∃ T ∈ C, Set.range p ⊆ T := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨C, hC, hClosed, hCover⟩ :=
    exists_finite_irreducible_cover_of_weak_bombieri_lang weak hK π hProjective
      (by rw [hDim]; norm_num) hGeneralType
  refine ⟨C, hC, ?_, hCover⟩
  intro T hT
  obtain ⟨hc, hi, hp⟩ := hClosed T hT
  exact ⟨hc, hi, proper_closed_irreducible_dim_le_one hDim.le hc hi hp⟩

end OAI.NumberTheory.Vojta

#print axioms OAI.NumberTheory.Vojta.exists_finite_curve_cover_of_weak_bombieri_lang
