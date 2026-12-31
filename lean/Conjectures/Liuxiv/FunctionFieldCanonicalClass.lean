import Conjectures.Liuxiv.FunctionFieldWeilDifferential
import Conjectures.Liuxiv.FunctionFieldAdelicRiemannRoch
import Conjectures.Liuxiv.FunctionFieldLinearSystems

/-! The canonical class of a global function field, Liu v1, p. 62.
We identify its representatives via Weil differentials and via conductors.
The last results characterize rational halves without assuming one exists. -/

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

/-- A divisor of a nonzero Weil differential. -/
def realized : Prop := ∃ τ : FunctionFieldAdeleRing k F →+ k,
  τ ≠ 0 ∧ weil h τ ∧ hasDivisor h τ D

/-- The choice of differential is immaterial by `realized_iff`. -/
def canonical : DivisorClass h := mk h (exists_weil h).choose_spec.choose

theorem representative : ∃ A, realized h A ∧ mk h A = canonical h := by
  have hw := (exists_weil h).choose_spec.choose_spec
  exact ⟨_, ⟨_, hw⟩, rfl⟩

theorem translate (hl : linear h ω) (hd : hasDivisor h ω D) (a : Fˣ) :
    hasDivisor h (multiple h ω a.val) (D + principalDivisor h a) := by
  obtain ⟨ψ, hp⟩ := exists_basic h
  rw [divisor_character h ψ hp _ _ (multiple_linear h ω hl a.val), associate_multiple]
  exact conductor_orbit h (associated ψ ω) D
    ((divisor_character h ψ hp ω D hl).mp hd) a

theorem compare (hw : weil h ω) (hn : ω ≠ 0) (hd : hasDivisor h ω D)
    (hv : weil h η) (hm : η ≠ 0) (he : hasDivisor h η E) :
    ∃! a : Fˣ, multiple h ω a.val = η ∧ E = D + principalDivisor h a := by
  obtain ⟨a, ha, hu⟩ := unique_nonzero h ω η hw hn hv hm
  have ht := translate h D ω hw.1 hd a
  rw [ha] at ht
  exact ⟨a, ⟨ha, (exists_divisor h η hv hm).unique he ht⟩, fun b hb => hu b hb.1⟩

theorem same_divisor (hw : weil h ω) (hn : ω ≠ 0) (hd : hasDivisor h ω D)
    (hv : weil h η) (hm : η ≠ 0) (he : hasDivisor h η E) :
    E = D ↔ ∃! a : kˣ, multiple h ω (constantUnits k F a).val = η := by
  have hu := unique_nonzero h ω η hw hn hv hm
  constructor
  · intro e
    obtain ⟨a, ⟨ha, hD⟩, _⟩ := compare h D E ω η hw hn hd hv hm he
    have hz : principalDivisor h a = 0 := by
      have hEq := hD.symm.trans e
      rwa [add_eq_left] at hEq
    obtain ⟨b, hb⟩ := (principal_eq_zero_iff h a).mp hz
    refine ⟨b, (congrArg (fun u : Fˣ => multiple h ω u.val) hb).trans ha, ?_⟩
    intro c hc
    apply Units.ext
    apply (algebraMap k F).injective
    exact congrArg Units.val ((hu.unique hc ha).trans hb.symm)
  · rintro ⟨b, hb, _⟩
    have ht := translate h D ω hw.1 hd (constantUnits k F b)
    rw [hb, (principal_eq_zero_iff h _).mpr ⟨b, rfl⟩, add_zero] at ht
    exact (exists_divisor h η hv hm).unique he ht

theorem same_class (hd : realized h D) (he : realized h E) : mk h D = mk h E := by
  obtain ⟨τ, hn, hw, ht⟩ := hd
  obtain ⟨σ, hm, hv, hs⟩ := he
  obtain ⟨a, ⟨_, ha⟩, _⟩ := compare h D E τ σ hw hn ht hv hm hs
  exact ((mk_eq_iff h E D).mpr ⟨a, ha⟩).symm

theorem realize_class (hd : realized h D) (he : mk h E = mk h D) : realized h E := by
  obtain ⟨τ, hn, hw, ht⟩ := hd
  obtain ⟨a, rfl⟩ := (mk_eq_iff h E D).mp he
  exact ⟨multiple h τ a.val, (multiple_ne_iff h τ hn _).mpr a.ne_zero,
    multiple_weil h τ hw _, translate h D τ hw.1 ht a⟩

theorem realized_iff : realized h D ↔ mk h D = canonical h := by
  obtain ⟨A, ha, e⟩ := representative h
  rw [← e]
  exact ⟨fun hd => same_class h D A hd ha, realize_class h A D ha⟩

theorem by_character : realized h D ↔ ∃ χ : AddChar (FunctionFieldAdeleRing k F) ℂ,
    χ ≠ 0 ∧ principalTrivial h χ ∧ IsLocallyConstant χ ∧ conductor h χ D := by
  obtain ⟨ψ, hp⟩ := exists_basic h
  constructor
  · rintro ⟨τ, hn, hw, hd⟩
    exact ⟨associated ψ τ, (associated_ne_iff h ψ hp τ hw.1).mpr hn,
      associated_principal h ψ τ hw, associated_lc h ψ τ hw,
      (divisor_character h ψ hp τ D hw.1).mp hd⟩
  · rintro ⟨χ, hn, ht, hl, hd⟩
    exact ⟨differential h ψ hp χ, (differential_ne_iff h ψ hp χ).mpr hn,
      (weil_iff h ψ hp χ).mpr ⟨ht, hl⟩, (divisor_iff h ψ hp χ D).mpr hd⟩

theorem degree (hd : realized h D) : weighted D = 2 * riemannConstant h - 2 := by
  obtain ⟨χ, hn, hp, hl, hc⟩ := (by_character h D).mp hd
  exact conductor_degree h χ D hn hp hl hc

theorem dimension (hd : realized h D) : (ell h D : ℤ) = riemannConstant h := by
  obtain ⟨χ, hn, hp, hl, hc⟩ := (by_character h D).mp hd
  exact conductor_ell h χ D hn hp hl hc

theorem canonical_degree :
    picardDegree h (canonical h) = 2 * riemannConstant h - 2 := by
  obtain ⟨A, ha, e⟩ := representative h
  rw [← e, picardDegree_mk]
  exact degree h A ha

theorem riemann (hd : realized h D) :
    (ell h E : ℤ) - ell h (D-E) = 1 + weighted E - riemannConstant h := by
  obtain ⟨χ, hn, hp, hl, hc⟩ := (by_character h D).mp hd
  exact riemann_roch h χ D E hn hp hl hc

theorem boundary_iff (he : weighted E = 2 * riemannConstant h - 2) :
    ¬ FunctionFieldAdeleCocompact.covers h E ↔ realized h E := by
  obtain ⟨A, ha, e⟩ := representative h
  obtain ⟨χ, hn, hp, hl, hc⟩ := (by_character h A).mp ha
  rw [boundary h χ A E hn hp hl hc he, realized_iff, ← e, eq_comm (a := mk h E),
    ← sub_eq_zero, ← map_sub, mk_zero_iff]
  exact exists_congr fun _ => eq_comm

theorem dimension_iff (he : weighted E = 2 * riemannConstant h - 2) :
    (ell h E : ℤ) = riemannConstant h ↔ realized h E := by
  obtain ⟨A, ha, e⟩ := representative h
  obtain ⟨χ, hn, hp, hl, hc⟩ := (by_character h A).mp ha
  rw [boundary_dimension h χ A E hn hp hl hc he, realized_iff, ← e, eq_comm (a := mk h E),
    ← sub_eq_zero, ← map_sub, mk_zero_iff]
  exact exists_congr fun _ => eq_comm

def effectiveSystem : Set (GlobalFunctionFieldPlace k F →₀ ℤ) :=
  {A | 0 ≤ A ∧ realized h A}

theorem system_eq (hd : realized h D) :
    effectiveSystem h = FunctionFieldLinearSystems.system h D := by
  ext A
  change 0 ≤ A ∧ realized h A ↔ 0 ≤ A ∧ mk h A = mk h D
  rw [realized_iff, (realized_iff h D).mp hd]

theorem finite_system : Finite (effectiveSystem h) := by
  obtain ⟨A, ha, _⟩ := representative h
  rw [system_eq h A ha]
  exact FunctionFieldLinearSystems.finite_system h A

theorem count : Nat.card (effectiveSystem h) * (Nat.card k - 1) + 1 =
    Nat.card k ^ (riemannConstant h).toNat := by
  obtain ⟨A, ha, _⟩ := representative h
  rw [system_eq h A ha, FunctionFieldLinearSystems.system_count, ← dimension h A ha,
    Int.toNat_natCast]

theorem has_effective : (effectiveSystem h).Nonempty ↔ 0 < riemannConstant h := by
  obtain ⟨A, ha, _⟩ := representative h
  rw [system_eq h A ha, Set.nonempty_iff_ne_empty, ne_eq,
    FunctionFieldLinearSystems.empty_iff, ← dimension h A ha]
  omega

theorem half_iff (c : DivisorClass h) :
    c + c = canonical h ↔ ∃ B, mk h B = c ∧ realized h (B + B) := by
  constructor
  · intro hc
    obtain ⟨B, hb⟩ := mk_surjective h c
    exact ⟨B, hb, (realized_iff h _).mpr (by rw [map_add, hb, hc])⟩
  · rintro ⟨B, rfl, hb⟩
    rw [← map_add]
    exact (realized_iff h _).mp hb

theorem half_degree (c : DivisorClass h) (hc : c + c = canonical h) :
    picardDegree h c = riemannConstant h - 1 := by
  have e := congrArg (picardDegree h) hc
  rw [map_add, canonical_degree] at e
  omega

theorem canonical_iff : mk h D = canonical h ↔ ∀ A, realized h A → mk h D = mk h A := by
  constructor
  · intro hd A ha
    exact hd.trans ((realized_iff h A).mp ha).symm
  · intro he
    obtain ⟨A, ha, e⟩ := representative h
    exact (he A ha).trans e

theorem half_by_character (c : DivisorClass h) :
    c + c = canonical h ↔ ∃ B, mk h B = c ∧
      ∃ χ : AddChar (FunctionFieldAdeleRing k F) ℂ, χ ≠ 0 ∧ principalTrivial h χ ∧
        IsLocallyConstant χ ∧ conductor h χ (B + B) := by
  rw [half_iff]
  exact exists_congr fun B => and_congr_right fun _ => by_character h (B+B)

theorem roots_translate (c a : DivisorClass h) (hc : c + c = canonical h) :
    (c + a) + (c + a) = canonical h ↔ a + a = 0 := by
  rw [← hc, add_add_add_comm, add_eq_left]

end Liuxiv.FunctionFieldCanonicalClass
end
