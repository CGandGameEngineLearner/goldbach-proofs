module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.ShiftAddBotMem
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.PadicValIntPureTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem addBound_21 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  exact addIff_3.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (arithmeticActionIdentity_5 t t' x).symm⟩

theorem padicValIntBound {ℓ : ℕ} (hT : T.SubmoduleSystemSubCondition ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.scale (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have e : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext k i
    simp [← hs k i]
  rw [← hT _ hSSIdentityMem c hc, e]
  refine (addBound_21 _ _ _).trans (sup_le_sup_left ?_ _)
  rw [← hIdentity]
  exact monoIdentity _ ((monoIdentity _ hY).trans (arithmeticActionSumMemLe _ _))

theorem relEqENNReal_5 (hI : T.IsPure I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.scale q I) + T.rel Y (T.scale q (T.o.pow ι)) = ENNReal.ofReal (q * T.localRank I) := by
  have e : T.rel Y (T.scale q (T.o.pow ι)) = T.rel Y (T.scale q I) :=
    T.relIdentity_3 (by rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY])
  rw [e, ← T.relIdentity Y, ← T.rel_add le_sup_right (sup_le hY (EvalIdentityCastNeZeroCondition.xBound_10 hI hq)),
    EvalIdentityCastNeZeroCondition.relEqENNReal_6 hI hq]

theorem relIdentity_28 (hI : T.IsPure I) (hI' : T.IsPure I') (hr : T.localRank I = T.localRank I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.scale q (T.o.pow ι) = Y' ⊔ T.scale q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.scale q I) = T.rel I' (Y' ⊔ T.scale q I') := by
  have e := relEqENNReal_5 hI hY hq
  have e' := relEqENNReal_5 hI' hY' hq
  have fin : T.rel Y' (T.scale q (T.o.pow ι)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e'.le)
  rw [← T.relIdentity Y (T.scale q (T.o.pow ι)), h, T.relIdentity, hr, ← e'] at e
  exact (ENNReal.add_left_inj fin).1 e

theorem relBound_18 (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.scale (n * q) I) ≤ n * T.rel I (Y ⊔ T.scale q I) := by
  induction n with
  | zero => simp [T.rel_eq_zero_of_le, sIdentity hI]
  | succ n ih =>
    have cardBound_2 : T.rel (Y ⊔ T.scale (n * q) I) (Y ⊔ T.scale ((n + 1 : ℕ) * q) I) ≤ T.rel I (Y ⊔ T.scale q I) := by
      have hC : Y ⊔ T.scale q I ∈ T.C ι := (T.C ι).sup_mem hY (T.scale_mem_C _ _ hI)
      rw [T.relIdentity_9 le_sup_left, ← relEqENNReal (n * q) hI hC, supMemHSEq _ hY (T.scale_mem_C _ _ hI), ← singleEqMul _ _ hI,
        Nat.cast_succ, add_one_mul]
      exact T.relBound _ (sup_le_sup_right (T.scale_le _ (by positivity) Y hY) _)
    refine (T.relBound_2 _ (Y ⊔ T.scale (n * q) I) _).trans ?_
    rw [Nat.cast_succ (R := ℝ≥0∞), add_one_mul]
    exact add_le_add ih cardBound_2

theorem relLeENNReal_4 {H : ℕ → T.Sub ι} (pure : ∀ i, T.IsPure (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.scale q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.localRank (H 0)) ≤ ENNReal.ofReal (q * T.localRank (H n)) := by
  induction n with
  | zero => rw [T.rel_eq_zero_of_le h₀, zero_add]
  | succ n ih =>
    have cardBound_2 := relEqENNReal_5 (pure (n + 1)) (mono n) hq
    rw [EvalIdentityCastNeZeroCondition.relEqENNReal_29 (pure n) hq] at cardBound_2
    have h₁ : T.rel (H (n + 1)) (H n ⊔ Z) ≤ T.rel (H (n + 1)) (H n ⊔ T.scale q (H (n + 1))) :=
      T.relBound _ (sup_le le_sup_left (step n))
    have h₂ := T.relBound_2 (H (n + 1)) (H n ⊔ Z) Z
    rw [T.relIdentity] at h₂
    calc _ ≤ T.rel (H (n + 1)) (H n ⊔ Z) + T.rel (H n) Z + _ := add_le_add h₂ le_rfl
      _ = T.rel (H (n + 1)) (H n ⊔ Z) + (T.rel (H n) Z + _) := add_assoc _ _ _
      _ ≤ _ := (add_le_add h₁ ih).trans cardBound_2.le

end ArithmeticProofFramework.PadicValIntPureTheory
