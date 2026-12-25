module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.EquivPermSubtype

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem submoduleZModLePow {X : MixedSampleSpace → ZMod q} {V : MixedSampleSpace → ℤ} (hX : IsUniformLocal X) (hi : Indep X V) {b : ℝ} (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    eventProbability (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  simpa only [ZMod.card] using cardBound_36 hX hi (fun v x => (((x + v).val : ℕ) : ℤ) ≠ x.val + v) fun ω => by
    convert (univFilter_3 q (V ω)).trans (hb ω)

theorem rangeIdentity_24 {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Δ} (hX : IsUniformLocal X) (hi : Indep X Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    eventProbability (fun ω => P (Z ω) ((X ω).val + c)) = 𝔼 a ∈ Finset.Ico c (c + q), eventProbability fun ω => P (Z ω) a :=
  (sumIdentityLocGtGt hX hi fun z x => P z (x.val + c)).trans (zModEqIco q c fun a => eventProbability fun ω => P (Z ω) a)

theorem addEqIco {E : MixedSampleSpace → ZMod m} {K : MixedSampleSpace → ZMod k} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal (pairVariables E K)) (hi : Indep (pairVariables E K) Z)
    (c : ℤ) (P : Δ → ℤ → Prop) : eventProbability (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), eventProbability fun ω => P (Z ω) a :=
  (sumIdentityLocGtGt hE hi fun z x => P z (x.1.val + m * x.2.val + c)).trans
    (zModEqIco_2 m k c fun a => eventProbability fun ω => P (Z ω) a)

theorem expBound_5 (hk : q / m = k) {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Δ} (hX : IsUniformLocal X) (hi : Indep X Z) :
    ∃ (E : MixedSampleSpace → ZMod m) (K : MixedSampleSpace → ZMod k), IsUniformLocal (pairVariables E K) ∧ Indep (pairVariables E K) Z ∧
      eventProbability (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  obtain ⟨W, hW, coeffReverse⟩ := isRatLeSqrt (ZMod m × ZMod k) hi.2.1
  have hle : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hlt : q < m * k + m := hk ▸ Nat.lt_mul_div_succ q (NeZero.pos m)
  have hpos : 0 < m * k := Nat.mul_pos (NeZero.pos m) (NeZero.pos k)
  obtain ⟨g, hg, hτ⟩ := existsHIHV (V := fun ω => ((X ω).val : ℤ))
    (V' := fun ω => ((W ω).1.val + m * (W ω).2.val : ℤ)) hi.2.1 (hX.1.comp fun x => (x.val : ℤ))
    (hW.1.comp fun x => (x.1.val + m * x.2.val : ℤ)) (τ := m / q) fun A => by
      have h₁ := rangeIdentity_24 hX hi 0 fun z a => (z, a) ∈ A
      have h₂ := addEqIco (E := fun ω => (W ω).1) (K := fun ω => (W ω).2) hW coeffReverse 0 fun z a => (z, a) ∈ A
      simp only [add_zero, zero_add] at h₁ h₂
      rw [h₁, h₂, ← Nat.cast_mul]
      refine (le_abs_self _).trans ((cardCardPos (Finset.Ico_subset_Ico le_rfl (by omega))
        (Finset.nonempty_Ico.2 (by omega)) (fun _ => valueNonneg_6 _) fun _ => oneBound_8 _).trans ?_)
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
      gcongr
      rw [sub_le_iff_le_add']
      exact_mod_cast hlt.le
  refine ⟨fun ω => (moveVar g W ω).1, fun ω => (moveVar g W ω).2, hW.locInProof g, hg ▸ coeffReverse.locInProof g, ?_⟩
  exact (propextSubmoduleEq fun _ => ne_comm).trans_le hτ

theorem subgroupEquivEqApp (hm : m ≤ q) {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Δ} (hX : IsUniformLocal X) (hi : Indep X Z) :
    ∃ E : MixedSampleSpace → ZMod m, IsUniformLocal E ∧ Indep E Z ∧ eventProbability (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hEi, hτ⟩ := expBound_5 (m := m) rfl hX hi
  refine ⟨E, (indepIff.1 hE).1, indepInProof_3 hEi fun _ _ e => congrArg Prod.fst e,
    submoduleInlLe hτ fun ω e => ?_⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem zModLeAdd_4 {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : MixedSampleSpace → ZMod q} {Y : MixedSampleSpace → ZMod r}
    (h : IsUniformLocal (pairVariables X Y)) : ∃ (E : MixedSampleSpace → ZMod Q) (Y' : MixedSampleSpace → ZMod r) (K : MixedSampleSpace → ZMod k),
      IsUniformLocal (pairVariables E Y') ∧ IsUniformLocal K ∧ Indep K (pairVariables E Y') ∧
      eventProbability (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤ Q / q + k / r ∧
      eventProbability (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨hX, hY, hi⟩ := indepIff.1 h
  obtain ⟨E, K, hBoundedDegreeMemUniv, hExpBound_26, hτ⟩ := expBound_5 hk hX hi
  obtain ⟨hE, hK, hIndepIff_66⟩ := indepIff.1 hBoundedDegreeMemUniv
  obtain ⟨hY', hHYEquiv⟩ := hExpBound_26.symm.mvPolynomialDvdAeval hY fun c => Equiv.addRight ((c.2.val : ℤ) : ZMod r)
  have hw := submoduleZModLePow (V := fun ω => ((K ω).val : ℤ)) (b := k) hY
    (indepInProof_2 hExpBound_26.symm fun _ _ e => congrArg (fun c : ZMod Q × ZMod k => (c.2.val : ℤ)) e) fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, fun ω => Y ω + (((K ω).val : ℤ) : ZMod r), K,
    indepIff.2 ⟨hE, hY', (indepInProof_2 hHYEquiv fun _ _ e => congrArg Prod.fst e).symm⟩, hK,
    indepInProof_2 (hHYEquiv.elimInProof hIndepIff_66).1.symm fun _ _ e => congrArg Prod.swap e,
    (addBound_5 fun ω h₁ h₂ => ?_).trans (add_le_add hτ hw), hw⟩
  rw [not_not] at h₁ h₂ ⊢
  rw [h₁, h₂]
  ring

section EvalPderivCondition_2
variable {A B Q : ℕ} [NeZero Q] {X : MixedSampleSpace → ZMod (2 * A + 1)} {Y : MixedSampleSpace → ZMod (2 * B + 1)}

open Classical in
theorem iccLeAdd (hk : (2 * A + 1) / Q = k) (h : IsUniformLocal (pairVariables X Y)) {M : ℕ} (h₁ : Q * B ≤ M) (h₂ : M ≤ Q * B + Q)
    (S : Set ℤ) : |eventProbability (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', -, hE, -, -, hτ, -⟩ := zModLeAdd_4 hk h
  have isOpenMemTarget := (addDistinctNeComm _ _ fun a : ℤ => a + -(A + Q * B) ∈ S).trans hτ
  have law := addEqIco hE (indepGt hE.1) (-(A + Q * B)) fun _ a => a ∈ S
  have ind : ∀ a : ℤ, eventProbability (fun _ => a ∈ S) = if a ∈ S then (1 : ℝ) else 0 := fun a => by
    by_cases ha : a ∈ S <;> simp [eventProbability, ha]
  simp only [ind] at law
  rw [law, propextSubmoduleEq (B := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) fun ω => by ring_nf] at isOpenMemTarget
  exact (abs_sub_le _ _ _).trans (add_le_add isOpenMemTarget (icoIcc (NeZero.pos Q) h₁ h₂
    (fun a => by positivity) fun a => by split_ifs <;> norm_num))

theorem zModLeAdd (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : IsUniformLocal (pairVariables X Y)) :
    ∃ E : MixedSampleSpace → ZMod m, IsUniformLocal E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      eventProbability (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E, Y', K, -, hK, hi, hτ, hw⟩ := zModLeAdd_4 hk h
  obtain ⟨E₂, monicInProof_35, hi₂, hτ₂⟩ := subgroupEquivEqApp hm hK hi
  obtain ⟨hMonoIdentity, hi₃⟩ := hi₂.mvPolynomialDvdAeval monicInProof_35 fun c => Equiv.subLeft (((c.2.val - B : ℤ) : ZMod m))
  obtain ⟨E', hEImpl, hi', hτ'⟩ := indepDistinct (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun c => (c.1.val - A + Q * (c.2.val - B) : ℤ)) (h.1.comp fun c => ((c.2.val - B : ℤ) : ZMod m)) hMonoIdentity
    (indepInProof_2 hi₃ (Y := fun ω => ((E ω).val - A + Q * ((Y' ω).val - B) : ℤ))
      fun _ _ e => congrArg (fun c : ZMod Q × ZMod (2 * B + 1) => (c.1.val - A + Q * (c.2.val - B) : ℤ)) e)
  refine ⟨E', hEImpl, hi', hτ'.trans (add_le_add ((addBound_5 fun ω h₁ h₂ => ?_).trans (add_le_add hτ₂ hw)) ?_)⟩
  · rw [not_not] at h₁ h₂ ⊢
    simp only [Equiv.subLeft_apply, h₁, h₂]
    push_cast
    ring
  · refine mul_le_mul_of_nonneg_left (submoduleInlLe hτ fun ω e => ?_) zero_le_two
    simp only [Function.comp]
    linarith

theorem locLeAdd (h : IsUniformLocal (pairVariables X Y)) (v : ℤ) : ∃ g : mixedRenamingGroup,
    eventProbability (fun ω => moveVar g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤ |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := indepIff.1 h
  obtain ⟨g, hSubmoduleSubfieldIdentity_2, hMulMemDep⟩ := locIdentity_5 hX hi fun y => Equiv.addRight ((v * (y.val - B) : ℤ) : ZMod (2 * A + 1))
  have hw := submoduleZModLePow (V := fun ω => v * ((Y ω).val - B)) (b := |(v : ℝ)| * B) hX
    (indepInProof_2 hi fun _ _ e => by simp only [e]) fun ω => by
      have hlt := ZMod.val_lt (Y ω)
      have hb : |((Y ω).val - B : ℤ)| ≤ B := abs_le.2 ⟨by omega, by omega⟩
      rw [Int.cast_mul, abs_mul]
      gcongr
      exact_mod_cast hb
  refine ⟨g, submoduleInlLe hw fun ω e => ?_⟩
  have eXImpl : X (g.1.symm ω) = X ω + (v * ((Y ω).val - B) : ℤ) := congrFun hSubmoduleSubfieldIdentity_2 ω
  have mvPolynomialInProof_12 : Y (g.1.symm ω) = Y ω := congrFun hMulMemDep ω
  simp only [Function.comp, eXImpl, mvPolynomialInProof_12, e]
  ring_nf
end EvalPderivCondition_2

end ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory
