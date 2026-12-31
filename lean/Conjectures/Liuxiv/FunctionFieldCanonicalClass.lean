import Conjectures.Liuxiv.FunctionFieldWeilDifferential
import Conjectures.Liuxiv.FunctionFieldAdelicRiemannRoch
import Conjectures.Liuxiv.FunctionFieldLinearSystems
noncomputable section
namespace Liuxiv.FunctionFieldCanonicalClass
open FunctionFieldWeilDifferential FunctionFieldAdelicRiemannRoch
open FunctionFieldPicardGroup FunctionFieldIdeleClassDegree FunctionFieldPoleGrowth
open FunctionFieldAdeleObstruction FunctionFieldIdeleDegree FunctionFieldRiemannRochBounds
open FunctionFieldRiemannInequality FunctionFieldAdeleDuality FunctionFieldCharacterDivisor
open PrincipalAdeleDiscreteness
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (D E : GlobalFunctionFieldPlace k F →₀ ℤ)
    (ω η : FunctionFieldAdeleRing k F →+ k)

def realized : Prop := ∃ τ : FunctionFieldAdeleRing k F →+ k,
  τ ≠ 0 ∧ weil h τ ∧ hasDivisor h τ D

def canonical : DivisorClass h := mk h (exists_weil h).choose_spec.choose

theorem representative : ∃ A, realized h A ∧ mk h A = canonical h := by
  refine ⟨(exists_weil h).choose_spec.choose, ?_, rfl⟩
  exact ⟨(exists_weil h).choose, (exists_weil h).choose_spec.choose_spec⟩

theorem same_class (hd : realized h D) (he : realized h E) : mk h D = mk h E := by
  obtain ⟨θ, hθ⟩ := exists_basic h
  obtain ⟨ω, hω0, hω, hωD⟩ := hd
  obtain ⟨η, hη0, hη, hηE⟩ := he
  have hχD : conductor h (associated θ ω) D :=
    (divisor_character h θ hθ ω D hω.1).mp hωD
  have hχE : conductor h (associated θ η) E :=
    (divisor_character h θ hθ η E hη.1).mp hηE
  obtain ⟨u, -, hE⟩ := FunctionFieldAdelicRiemannRoch.same_class h
    (associated θ ω) (associated θ η) D E
    ((associated_ne_iff h θ hθ ω hω.1).mpr hω0)
    (associated_principal h θ ω hω) (associated_lc h θ ω hω) hχD
    ((associated_ne_iff h θ hθ η hη.1).mpr hη0)
    (associated_principal h θ η hη) (associated_lc h θ η hη) hχE
  exact ((mk_eq_iff h E D).mpr ⟨u, hE⟩).symm

theorem by_character : realized h D ↔ ∃ χ : AddChar (FunctionFieldAdeleRing k F) ℂ,
    χ ≠ 0 ∧ principalTrivial h χ ∧ IsLocallyConstant χ ∧ conductor h χ D := by
  constructor
  · rintro ⟨ω, hω0, hω, hωD⟩
    obtain ⟨θ, hθ⟩ := exists_basic h
    refine ⟨associated θ ω, ?_, ?_, ?_, ?_⟩
    · exact (associated_ne_iff h θ hθ ω hω.1).mpr hω0
    · exact associated_principal h θ ω hω
    · exact associated_lc h θ ω hω
    · exact (divisor_character h θ hθ ω D hω.1).mp hωD
  · rintro ⟨χ, hχ0, hχp, hχc, hχD⟩
    obtain ⟨θ, hθ⟩ := exists_basic h
    refine ⟨differential h θ hθ χ, ?_, ?_, ?_⟩
    · exact (differential_ne_iff h θ hθ χ).mpr hχ0
    · exact (weil_iff h θ hθ χ).mpr ⟨hχp, hχc⟩
    · exact (divisor_iff h θ hθ χ D).mpr hχD

theorem degree (hd : realized h D) : weighted D = 2 * riemannConstant h - 2 := by
  obtain ⟨ω, hω0, hω, hωD⟩ := hd
  obtain ⟨θ, hθ⟩ := exists_basic h
  have hχD : conductor h (associated θ ω) D :=
    (divisor_character h θ hθ ω D hω.1).mp hωD
  exact conductor_degree h (associated θ ω) D
    ((associated_ne_iff h θ hθ ω hω.1).mpr hω0)
    (associated_principal h θ ω hω) (associated_lc h θ ω hω) hχD

theorem dimension (hd : realized h D) : (ell h D : ℤ) = riemannConstant h := by
  obtain ⟨ω, hω0, hω, hωD⟩ := hd
  obtain ⟨θ, hθ⟩ := exists_basic h
  have hχD : conductor h (associated θ ω) D :=
    (divisor_character h θ hθ ω D hω.1).mp hωD
  exact conductor_ell h (associated θ ω) D
    ((associated_ne_iff h θ hθ ω hω.1).mpr hω0)
    (associated_principal h θ ω hω) (associated_lc h θ ω hω) hχD

theorem canonical_degree :
    picardDegree h (canonical h) = 2 * riemannConstant h - 2 := by
  obtain ⟨A, hA, hAmk⟩ := representative h
  rw [hAmk.symm, picardDegree_mk]
  exact degree h A hA

theorem riemann (hd : realized h D) :
    (ell h E : ℤ) - ell h (D-E) = 1 + weighted E - riemannConstant h := by
  obtain ⟨ω, hω0, hω, hωD⟩ := hd
  obtain ⟨θ, hθ⟩ := exists_basic h
  have hχD : conductor h (associated θ ω) D :=
    (divisor_character h θ hθ ω D hω.1).mp hωD
  exact riemann_roch h (associated θ ω) D E
    ((associated_ne_iff h θ hθ ω hω.1).mpr hω0)
    (associated_principal h θ ω hω) (associated_lc h θ ω hω) hχD

theorem translate (hl : linear h ω) (hd : hasDivisor h ω D) (a : Fˣ) :
    hasDivisor h (multiple h ω a.val) (D + principalDivisor h a) := by
  obtain ⟨θ, hθ⟩ := exists_basic h
  have hχD : conductor h (associated θ ω) D :=
    (divisor_character h θ hθ ω D hl).mp hd
  rw [divisor_character h θ hθ (multiple h ω a.val) (D + principalDivisor h a)
      (multiple_linear h ω hl a.val), associate_multiple h θ ω a.val]
  exact (conductor_translate h (associated θ ω) D (D + principalDivisor h a) hχD a).mpr rfl

theorem compare (hw : weil h ω) (hn : ω ≠ 0) (hd : hasDivisor h ω D)
    (hv : weil h η) (hm : η ≠ 0) (he : hasDivisor h η E) :
    ∃! a : Fˣ, multiple h ω a.val = η ∧ E = D + principalDivisor h a := by
  obtain ⟨a, ha, hu⟩ := unique_nonzero h ω η hw hn hv hm
  refine ⟨a, ⟨ha, ?_⟩, fun b hb => hu b hb.1⟩
  have ht := translate h D ω hw.1 hd a
  rw [ha] at ht
  exact le_antisymm ((ht E).mp ((he E).mpr le_rfl)) ((he _).mp ((ht _).mpr le_rfl))

theorem realize_class (hd : realized h D) (he : mk h E = mk h D) : realized h E := by
  obtain ⟨x, hx⟩ := (mk_eq_iff h E D).mp he
  obtain ⟨ω, hω0, hω, hωD⟩ := hd
  refine ⟨multiple h ω x.val, ?_, multiple_weil h ω hω x.val, ?_⟩
  · exact (multiple_ne_iff h ω hω0 x.val).mpr (Units.ne_zero x)
  · have ht := translate h D ω hω.1 hωD x
    rwa [← hx] at ht

theorem realized_iff : realized h D ↔ mk h D = canonical h := by
  constructor
  · intro hd
    obtain ⟨A, hA, hAmk⟩ := representative h
    rw [← hAmk]
    exact same_class h D A hd hA
  · intro hmk
    obtain ⟨A, hA, hAmk⟩ := representative h
    exact realize_class h A D hA (hmk.trans hAmk.symm)

theorem canonical_iff : mk h D = canonical h ↔ ∀ A, realized h A → mk h D = mk h A := by
  constructor
  · intro hmk A hA
    obtain ⟨B, hB, hAmk⟩ := representative h
    exact hmk.trans (hAmk.symm.trans (same_class h B A hB hA))
  · intro hall
    obtain ⟨B, hB, hAmk⟩ := representative h
    rw [← hAmk]
    exact hall B hB

def effectiveSystem : Set (GlobalFunctionFieldPlace k F →₀ ℤ) :=
  {A | 0 ≤ A ∧ realized h A}

theorem system_eq (hd : realized h D) :
    effectiveSystem h = FunctionFieldLinearSystems.system h D := by
  have hcan : mk h D = canonical h := (realized_iff h D).mp hd
  ext C
  constructor
  · rintro ⟨hC0, hC⟩
    refine ⟨hC0, ?_⟩
    exact ((realized_iff h C).mp hC).trans hcan.symm
  · rintro ⟨hC0, hCmk⟩
    refine ⟨hC0, ?_⟩
    exact (realized_iff h C).mpr (hCmk.trans hcan)

theorem finite_system : Finite (effectiveSystem h) := by
  obtain ⟨A, hA, hAmk⟩ := representative h
  have hset : effectiveSystem h = FunctionFieldLinearSystems.system h A := by
    ext C
    constructor
    · rintro ⟨hC0, hC⟩
      refine ⟨hC0, ?_⟩
      exact ((realized_iff h C).mp hC).trans hAmk.symm
    · rintro ⟨hC0, hCmk⟩
      refine ⟨hC0, ?_⟩
      exact (realized_iff h C).mpr (hCmk.trans hAmk)
  rw [hset]
  exact FunctionFieldLinearSystems.finite_system h A

theorem has_effective : (effectiveSystem h).Nonempty ↔ 0 < riemannConstant h := by
  obtain ⟨B, hB, hAmk⟩ := representative h
  constructor
  · rintro ⟨A, hA0, hAr⟩
    have hAB : mk h A = mk h B := ((realized_iff h A).mp hAr).trans hAmk.symm
    have hpos : 0 < ell h B :=
      (FunctionFieldPicardGroup.effective_iff h B).mp ⟨A, hA0, hAB⟩
    have hpos' : 0 < (ell h B : ℤ) := by exact_mod_cast hpos
    rwa [dimension h B hB] at hpos'
  · intro hpos
    have hpos' : 0 < ell h B := by
      have h1 : 0 < (ell h B : ℤ) := by rwa [dimension h B hB]
      exact_mod_cast h1
    obtain ⟨A, hA0, hAmk'⟩ := (FunctionFieldPicardGroup.effective_iff h B).mpr hpos'
    exact ⟨A, hA0, (realized_iff h A).mpr (hAmk'.trans hAmk)⟩

theorem half_degree (c : DivisorClass h) (hc : c + c = canonical h) :
    picardDegree h c = riemannConstant h - 1 := by
  have h1 : picardDegree h (c + c) = picardDegree h (canonical h) := by rw [hc]
  rw [map_add, canonical_degree] at h1
  omega

theorem roots_translate (c a : DivisorClass h) (hc : c + c = canonical h) :
    (c + a) + (c + a) = canonical h ↔ a + a = 0 := by
  have hrew : (c + a) + (c + a) = canonical h + (a + a) := by
    calc (c + a) + (c + a) = (c + c) + (a + a) := by abel
      _ = canonical h + (a + a) := by rw [hc]
  rw [hrew]
  constructor
  · intro heq
    have h2 := congrArg (· - canonical h) heq
    rw [add_sub_cancel_left, sub_self] at h2
    exact h2
  · intro hzero
    rw [hzero, add_zero]

theorem half_iff (c : DivisorClass h) :
    c + c = canonical h ↔ ∃ B, mk h B = c ∧ realized h (B + B) := by
  constructor
  · intro hc
    obtain ⟨B, hB⟩ := FunctionFieldPicardGroup.mk_surjective h c
    refine ⟨B, hB, ?_⟩
    exact (realized_iff h (B + B)).mpr (by rw [map_add, hB, hc])
  · rintro ⟨B, hB, hBr⟩
    have hthis : mk h (B + B) = canonical h := (realized_iff h (B + B)).mp hBr
    rw [map_add, hB] at hthis
    exact hthis

theorem half_by_character (c : DivisorClass h) :
    c + c = canonical h ↔ ∃ B, mk h B = c ∧
      ∃ χ : AddChar (FunctionFieldAdeleRing k F) ℂ, χ ≠ 0 ∧ principalTrivial h χ ∧
        IsLocallyConstant χ ∧ conductor h χ (B + B) := by
  constructor
  · intro hc
    obtain ⟨B, hB, hBr⟩ := (half_iff h c).mp hc
    refine ⟨B, hB, ?_⟩
    exact (by_character h (B + B)).mp hBr
  · rintro ⟨B, hB, χ, hχ0, hχp, hχc, hχD⟩
    have hreal : realized h (B + B) :=
      (by_character h (B + B)).mpr ⟨χ, hχ0, hχp, hχc, hχD⟩
    have hthis : mk h (B + B) = canonical h := (realized_iff h (B + B)).mp hreal
    rw [map_add, hB] at hthis
    exact hthis

theorem same_divisor (hw : weil h ω) (hn : ω ≠ 0) (hd : hasDivisor h ω D)
    (hv : weil h η) (hm : η ≠ 0) (he : hasDivisor h η E) :
    E = D ↔ ∃! a : kˣ, multiple h ω (constantUnits k F a).val = η := by
  constructor
  · intro hED
    obtain ⟨a, ha, hu⟩ := compare h D E ω η hw hn hd hv hm he
    have hpr : principalDivisor h a = 0 := by
      have hsum : D + principalDivisor h a = D := ha.2.symm.trans hED
      have h2 := congrArg (· - D) hsum
      simpa using h2
    obtain ⟨b, hb⟩ := (FunctionFieldIdeleClassDegree.principal_eq_zero_iff h a).mp hpr
    refine ⟨b, ?_, ?_⟩
    · show multiple h ω ↑(constantUnits k F b) = η
      rw [hb]
      exact ha.1
    · intro a₁ ha₁
      have htrans := translate h D ω hw.1 hd (constantUnits k F a₁)
      rw [ha₁] at htrans
      have hEq : E = D + principalDivisor h (constantUnits k F a₁) :=
        le_antisymm ((htrans E).mp ((he E).mpr le_rfl)) ((he _).mp ((htrans _).mpr le_rfl))
      have hcu : constantUnits k F a₁ = a := hu _ ⟨ha₁, hEq⟩
      have hval : (constantUnits k F a₁).val = (constantUnits k F b).val := by
        rw [hcu, hb]
      have e1 : (constantUnits k F a₁).val = algebraMap k F (a₁ : k) := rfl
      have e2 : (constantUnits k F b).val = algebraMap k F (b : k) := rfl
      have hval' : algebraMap k F (a₁ : k) = algebraMap k F (b : k) := by
        rw [← e1, ← e2]; exact hval
      exact Units.ext (FaithfulSMul.algebraMap_injective k F hval')
  · rintro ⟨a, ha, -⟩
    have htrans := translate h D ω hw.1 hd (constantUnits k F a)
    rw [ha] at htrans
    have hEq : E = D + principalDivisor h (constantUnits k F a) :=
      le_antisymm ((htrans E).mp ((he E).mpr le_rfl)) ((he _).mp ((htrans _).mpr le_rfl))
    have hzero : principalDivisor h (constantUnits k F a) = 0 :=
      (FunctionFieldIdeleClassDegree.principal_eq_zero_iff h _).mpr ⟨a, rfl⟩
    rw [hzero, add_zero] at hEq
    exact hEq

theorem boundary_iff (he : weighted E = 2 * riemannConstant h - 2) :
    ¬ FunctionFieldAdeleCocompact.covers h E ↔ realized h E := by
  constructor
  · intro hncov
    obtain ⟨B, hB, hAmk⟩ := representative h
    obtain ⟨θ, hθ⟩ := exists_basic h
    have hBcopy : realized h B := hB
    obtain ⟨ω, hω0, hω, hωB⟩ := hBcopy
    have hχB : conductor h (associated θ ω) B :=
      (divisor_character h θ hθ ω B hω.1).mp hωB
    have hboundary := FunctionFieldAdelicRiemannRoch.boundary h (associated θ ω) B E
      ((associated_ne_iff h θ hθ ω hω.1).mpr hω0)
      (associated_principal h θ ω hω) (associated_lc h θ ω hω) hχB he
    obtain ⟨u, hu⟩ := hboundary.mp hncov
    have hmk : mk h (B - E) = 0 := (mk_zero_iff h _).mpr ⟨u, hu.symm⟩
    have hsub : mk h B - mk h E = 0 := by rw [← map_sub, hmk]
    exact realize_class h B E hB (sub_eq_zero.mp hsub).symm
  · rintro hAr hcov
    have hell : (ell h E : ℤ) = riemannConstant h := dimension h E hAr
    have hdef : defect h E = riemannConstant h - 1 := by
      show 1 + weighted E - (ell h E : ℤ) = riemannConstant h - 1
      rw [he, hell]
      omega
    rw [FunctionFieldAdeleCocompact.covers_iff] at hcov
    rw [hdef] at hcov
    omega

theorem dimension_iff (he : weighted E = 2 * riemannConstant h - 2) :
    (ell h E : ℤ) = riemannConstant h ↔ realized h E := by
  constructor
  · intro hell
    have hdef : defect h E = riemannConstant h - 1 := by
      show 1 + weighted E - (ell h E : ℤ) = riemannConstant h - 1
      rw [he, hell]
      omega
    have hncov : ¬ FunctionFieldAdeleCocompact.covers h E := by
      intro hcov
      rw [FunctionFieldAdeleCocompact.covers_iff] at hcov
      rw [hdef] at hcov
      omega
    exact (boundary_iff h E he).mp hncov
  · rintro hAr
    exact dimension h E hAr

theorem count : Nat.card (effectiveSystem h) * (Nat.card k - 1) + 1 =
    Nat.card k ^ (riemannConstant h).toNat := by
  obtain ⟨B, hB, hAmk⟩ := representative h
  have hset : effectiveSystem h = FunctionFieldLinearSystems.system h B := by
    ext C
    constructor
    · rintro ⟨hC0, hC⟩
      refine ⟨hC0, ?_⟩
      exact ((realized_iff h C).mp hC).trans hAmk.symm
    · rintro ⟨hC0, hCmk⟩
      refine ⟨hC0, ?_⟩
      exact (realized_iff h C).mpr (hCmk.trans hAmk)
  rw [hset]
  have hcount := FunctionFieldLinearSystems.system_count h B
  rw [hcount]
  rw [← dimension h B hB]
  simp

end Liuxiv.FunctionFieldCanonicalClass
end
