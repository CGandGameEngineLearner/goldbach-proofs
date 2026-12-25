module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.LowOrbitRangeActionData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.EquivGt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open LevelReduction

@[reducible] def Val.valInProof_6 (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.mprInProof (V V' : Val) : Val := ⟨V.a + V'.a, V.matrixInProof_55 ⊕ V'.matrixInProof_55, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.valInProof_8 (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.valInProof_6 lo k φ).SrcCompatAevalIffTgtData j φ :=
  ⟨⟨j - lo, by omega⟩, .refl _, Nat.add_sub_cancel' h1, fun _ => rfl⟩
lemma Val.valLo (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.valInProof_6 lo k φ).SubringLamCondition D lo' hi :=
  fun t => ⟨h1.trans (Nat.le_add_right ..), (Nat.add_lt_add_left t.2 lo).trans_le h2, h⟩
lemma Val.inlCastAddEmb : V.Le (V.mprInProof V') := fun t => ⟨.inl t, Fin.castAddEmb _, rfl, fun _ => rfl⟩
lemma Val.inrNatAddEmb : V'.Le (V.mprInProof V') := fun t => ⟨.inr t, Fin.natAddEmb _, rfl, fun _ => rfl⟩
lemma Val.SrcCompatAevalIffTgtData.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.SrcCompatAevalIffTgtData j ψ) (h' : V.Le V') : V'.SrcCompatAevalIffTgtData j ψ := by
  obtain ⟨t, e, ht, hφ⟩ := h
  obtain ⟨t', e', ht', hφ'⟩ := h' t
  exact ⟨t', e.trans e', ht'.trans ht, fun v => (hφ' v).trans (hφ _)⟩
lemma Val.SubringLamCondition.mprInProof (h : V.SubringLamCondition D lo hi) (h' : V'.SubringLamCondition D lo hi) : (V.mprInProof V').SubringLamCondition D lo hi := by
  rintro (t | t)
  · exact ⟨(h t).1, (h t).2.1, fun v => (h t).2.2 _⟩
  · exact ⟨(h' t).1, (h' t).2.1, fun v => (h' t).2.2 _⟩
lemma Val.SubringLamCondition.mono (h : V.SubringLamCondition D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.SubringLamCondition D' lo' hi' :=
  fun t => ⟨h1.trans (h t).1, (h t).2.1.trans_le h2, fun v => ((h t).2.2 v).trans (Int.ofNat_le.2 h0)⟩
lemma cardIdentity_33 : card (@MatrixOverCondition V) = 6561 + card V.matrixInProof_55 * (4 * 4 ^ V.a) := by
  have powIdentity_45 : card SignType = 3 := rfl
  simp [powIdentity_45]
end

def signType_4 (K C C' l : ℕ) : AddMonoidAlgebraData := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * logLeNatAbs (2 ^ l)⟩

def GenElimCondition (a e K n₀ : ℕ) : Prop := ∀ (vanishingIdealMvPolynomial : Val) (D₁ i₀ l I C C' n M γ cardFactorial : ℕ), vanishingIdealMvPolynomial.SubringLamCondition D₁ 0 i₀ → 1 ≤ I →
  vanishingIdealMvPolynomial.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@MatrixOverCondition vanishingIdealMvPolynomial) + a * I < 2 ^ cardFactorial →
  ∃ (V : Val) (E : (Lst (a * I + 1) M γ cardFactorial l (vanishingIdealMvPolynomial.a + a + 1) ⊕ lstCardFactorial (a * I + 1) M × zMod l → F) → submoduleInProof_3),
    V.SubringLamCondition D₁ 0 (i₀ + e * I) ∧ V.a = vanishingIdealMvPolynomial.a + K * n ∧ card V.matrixInProof_55 ≤ card vanishingIdealMvPolynomial.matrixInProof_55 + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, idealEqLog D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((vanishingIdealMvPolynomial.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * logLeNatAbs (2 ^ l)))) ∧
      CoeffSupportCondition 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@MatrixOverCondition vanishingIdealMvPolynomial) + a * I + cardFactorial ≤ q → vanishingIdealMvPolynomial.a + a + 1000 ≤ q → l ≤ q →
      @submoduleInProof_14 V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * logLeNatAbs (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : zMod T' × zMod l ≃+ zMod T) (Pl : Type) [Fintype Pl] (P : FrameFrameNormData) (linearIndependentInProof : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ T' → (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.frameInProof.D → P.i₀ = i₀ → P.frameInProof.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * logLeNatAbs (2 ^ l)) + 3) + P.frameInProof.s ≤ P.h →
      (signType_4 K C C' l).SignIdentityWittVectorCondition P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ linearIndependentInProof false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ linearIndependentInProof true * 2 ^ M →
      ∀ f : (zMod T → Pl → F) → submoduleInProof_3, @subalgebraInProof_7 vanishingIdealMvPolynomial _ _ y f →
        LowOrbitRangeActionData P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + cardFactorial + (vanishingIdealMvPolynomial.a + a + 1) * (l + (a * I + 1))) (2 ^ M) linearIndependentInProof E
          fun x : Pl × zMod T' → submoduleInProof_6 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma oneBound_45 (w : ℕ) : 1 ≤ logLeNatAbs w := Nat.one_le_pow _ _ (Nat.succ_pos _)

private def SignTypeValCondition {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.SrcCompatAevalIffTgtData j φ₁ → V.SrcCompatAevalIffTgtData j φ₂ →
        @RowSideCondition V D j (signType_4 K C C' l) l (K * 2 ^ l * logLeNatAbs (2 ^ l)) ∧
          @SubmoduleCondition_16 V D j (signType_4 K C C' l) l (K * 2 ^ l * logLeNatAbs (2 ^ l)) _ _ _ _ _ fl β ld

private lemma addLeD {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  refine (Nat.mul_le_mul_right n ?_).trans hD
  calc C + C' + b ≤ (1 + b) * (C + C') := by nlinarith [Nat.zero_le (b * C')]
    _ ≤ K * (C + C') := Nat.mul_le_mul_right _ hK

private lemma addLeMul_17 {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C :=
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ K * C := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hK

private lemma distBoundMulLeMulRight {subalgebraInProof_37 β K C C' n l D j : ℕ} {φ} (h : ValCondition_2 4 subalgebraInProof_37 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (subalgebraInProof_37 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.SrcCompatAevalIffTgtData j φ) :
    @RowSideCondition V D j (signType_4 K C C' l) l (K * 2 ^ l * logLeNatAbs (2 ^ l)) := by
  have distBound_4 := h.2 V D j (2 ^ l) 4 hV (addLeD hC (by omega) hD) hl
    ((Nat.mul_le_mul_right n (by omega)).trans hn) le_rfl
  have short : 2 ^ l ≤ 2 ^ l * logLeNatAbs (2 ^ l) := Nat.le_mul_of_pos_right _ (oneBound_45 _)
  refine (sideInProof distBound_4).mono ?_ (Nat.div_le_div_left (by omega) (by omega)) ?_
    (Nat.div_le_div_left (by omega) (by omega)) ?_
  · calc 1000 * (subalgebraInProof_37 * 2 ^ l * logLeNatAbs (2 ^ l) + 2 ^ l) ≤ 1000 * (subalgebraInProof_37 * 2 ^ l * logLeNatAbs (2 ^ l) + 2 ^ l * logLeNatAbs (2 ^ l)) := by omega
      _ = 1000 * (subalgebraInProof_37 + 1) * 2 ^ l * logLeNatAbs (2 ^ l) := by ring
      _ ≤ K * 2 ^ l * logLeNatAbs (2 ^ l) := by gcongr
  · exact Nat.mul_le_mul_right _ ((mul_comm ..).trans_le (addLeMul_17 hC (by omega)))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma powGtEquiv {k d β ld mvPolynomialInProof_23 b K C C' n l D j : ℕ} {g : Fin d → zMod k} {φ}
    (h : ValEquivCondition g β ld mvPolynomialInProof_23 C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < mvPolynomialInProof_23) (h1 : mvPolynomialInProof_23 ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.SrcCompatAevalIffTgtData j φ) :
    @SubmoduleCondition_16 V D j (signType_4 K C C' l) l (K * 2 ^ l * logLeNatAbs (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have size : mvPolynomialInProof_23 * 2 ^ l * logLeNatAbs (2 ^ l) ≤ K * 2 ^ l * logLeNatAbs (2 ^ l) := by gcongr
  refine (h.2 V D j l hV (addLeD hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)).mono size
    (Nat.div_le_div_left h1 h0) (Nat.mul_le_mul_right _ ?_) (Nat.div_le_div_left h1 h0) size
  simpa using addLeMul_17 (c := 1) hC (by omega : 1 * (1 + b) ≤ K)

private lemma xMemC (h₁ : PermCondition_2) {k d β ld finrankEqProd b mvPolynomialInProof_23 : ℕ} {g : Fin d → zMod k} (h0 : 0 < mvPolynomialInProof_23)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → mvPolynomialInProof_23 * (C + b) ≤ C' → finrankEqProd * (C + C') ^ 3 ≤ n → ∃ φ, ValEquivCondition g β ld mvPolynomialInProof_23 C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ SignTypeValCondition (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨instValuationSubringMax, hSubalgebra_4, subalgebraInProof_37, -, hq⟩ := impIntermediateField h₁ 4
  have hb : 1 + b ≤ mvPolynomialInProof_23 * (1 + b) := Nat.le_mul_of_pos_left _ h0
  obtain ⟨K, k1Impl, k2Impl, k3, k4⟩ : ∃ K, 160 * (1 + hSubalgebra_4) ≤ K ∧ 1000 * (subalgebraInProof_37 + 1) ≤ K ∧ mvPolynomialInProof_23 * (1 + b) ≤ K ∧ 16 + mvPolynomialInProof_23 ≤ K :=
    ⟨160 * (1 + hSubalgebra_4) + 1000 * (subalgebraInProof_37 + 1) + mvPolynomialInProof_23 * (1 + b) + (16 + mvPolynomialInProof_23), by omega, by omega, by omega, by omega⟩
  refine ⟨K, instValuationSubringMax + finrankEqProd, by omega, fun D l C C' n hC hC' hn hl hK hD => ?_⟩
  rw [add_mul] at hn
  obtain ⟨φ₁, q⟩ := hq C C' n hC ((addLeMul_17 hC k1Impl).trans hC') (by omega)
  obtain ⟨φ₂, r⟩ := hr C C' n hC ((addLeMul_17 hC k3).trans hC') (by omega)
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  refine ⟨_, _, φ₁, φ₂, ?_, fun v => (q.1 v).trans (Int.ofNat_le.2 (addLeD hC (by omega) hD)),
    fun v => (r.1 v).trans (Int.ofNat_le.2 (addLeD hC (by omega) hD)), fun V j v₁ v₂ =>
    ⟨distBoundMulLeMulRight q hC k1Impl k2Impl hl hK hD V v₁, powGtEquiv r hC h0 (by omega) (by omega) hl hK hD V v₂⟩⟩
  calc 8 * n + 8 + mvPolynomialInProof_23 * n ≤ (16 + mvPolynomialInProof_23) * n := by rw [add_mul]; omega
    _ ≤ K * n := Nat.mul_le_mul_right _ k4

private lemma existsValCard {vanishingIdealMvPolynomial : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : vanishingIdealMvPolynomial.SubringLamCondition D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.SubringLamCondition D 0 (i₀ + m) ∧ V.a = vanishingIdealMvPolynomial.a + A ∧ card V.matrixInProof_55 ≤ card vanishingIdealMvPolynomial.matrixInProof_55 + 2 * m ∧ vanishingIdealMvPolynomial.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.SrcCompatAevalIffTgtData j φ₁ ∧ V.SrcCompatAevalIffTgtData j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let new : Val := ((Val.valInProof_6 i₀ m φ₁).mprInProof (Val.valInProof_6 i₀ m φ₂)).mprInProof pad
  refine ⟨vanishingIdealMvPolynomial.mprInProof new, ?_, ?_, ?_, Val.inlCastAddEmb, fun j l r => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (Nat.le_add_right ..)).mprInProof
      (((Val.valLo h₁ zero_le le_rfl).mprInProof (Val.valLo h₂ zero_le le_rfl)).mprInProof fun t => t.elim)
  · show vanishingIdealMvPolynomial.a + (a₁ + a₂ + (A - (a₁ + a₂))) = vanishingIdealMvPolynomial.a + A
    omega
  · show card (vanishingIdealMvPolynomial.matrixInProof_55 ⊕ (Fin m ⊕ Fin m) ⊕ Empty) ≤ _
    simp [two_mul]
  · exact (((Val.valInProof_8 l r).mono Val.inlCastAddEmb).mono Val.inlCastAddEmb).mono Val.inrNatAddEmb
  · exact (((Val.valInProof_8 l r).mono Val.inrNatAddEmb).mono Val.inlCastAddEmb).mono Val.inrNatAddEmb

private lemma injectiveNeZero_3 {A : Type} [Fintype A] {cardFactorial : ℕ} (h : card A < 2 ^ cardFactorial) :
    ∃ cd : A → Fin cardFactorial → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨c, hc⟩ := valueEqZero_140 (A := A) (K := Fin cardFactorial) (by simpa using h)
  exact ⟨fun k => c (some k), c.injective.comp (Option.some_injective _),
    fun k e => Option.some_ne_none k (c.injective (e.trans hc.symm))⟩

private lemma cardFactorialHC {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : SignTypeValCondition fl β ld K n₀) (hc : Core a e fl β ld) : GenElimCondition a e K n₀ := by
  intro vanishingIdealMvPolynomial D i₀ l I C C' n M γ cardFactorial hV hI hα hC hC' hn hl hKn hD hγ hγ' hM hkbImpl
  obtain ⟨a₁, a₂, φ₁, φ₂, hA, b₁, b₂, hHC_3⟩ := hT D l C C' n hC hC' hn hl hKn hD
  obtain ⟨V, ok, arity, inlGtEqToX, le, hasImpl⟩ := existsValCard (e * I) hV hA b₁ b₂
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  have D0Impl : 0 < D := (Nat.mul_pos (Nat.mul_pos hK (by omega)) n1).trans_le hD
  have hs : 2 ^ l ≤ K * 2 ^ l * logLeNatAbs (2 ^ l) :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (oneBound_45 _))
  obtain ⟨𝓜, kinds, args, maskInProof, measurableSetLeVolume⟩ := hc vanishingIdealMvPolynomial V D i₀ l _ I (signType_4 K C C' l) D0Impl le hV hs hI hα
    fun j l r => hHC_3 V j (hasImpl j l r).1 (hasImpl j l r).2
  obtain ⟨cd, inj, nz⟩ := injectiveNeZero_3 (kinds.trans_lt hkbImpl)
  have em : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin (vanishingIdealMvPolynomial.a + a + 1) := fun k =>
    (Function.Embedding.nonempty_of_card_le (by simpa using (args k).trans (Nat.le_succ _))).some
  refine ⟨V, submoduleInProof_138 em cd (a * I + 1) M γ, ok, arity, inlGtEqToX, submoduleEqOne_2 em cd nz, submoduleBound_21 em cd inj (fun k x => ?_) hM,
    fun q h1 h2 h3 h4 => submoduleInProof_271 em cd maskInProof hM hγ h1 (by omega) h3 h4 ?_ hs, ?_⟩
  · exact ⟨submoduleInProof_14.filterLeB (maskInProof k) ok fun p => x p.1 p.2, submoduleInProof_14.epImpl (maskInProof k) ok fun p => x p.1 p.2⟩
  · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ hγ).trans h1)
  intro T' T y n₁ σ₁ ε Pl _ P linearIndependentInProof y1Impl hPl hn₁ hT' hσ polynomialInProof_117 hi flat logBound completionIdentityGt linearIndependentHT_3 gLeFinrank f hf
  refine cardFactorialLinearIndependent em inj nz (measurableSetLeVolume T' T y n₁ σ₁ ε Pl P y1Impl hPl hn₁ hT' hσ polynomialInProof_117 hi flat (le_trans ?_ logBound) completionIdentityGt f hf)
    rfl hγ hγ' hM linearIndependentInProof (by simpa using linearIndependentHT_3) gLeFinrank
  have : 2 ^ l + 2 * (K * 2 ^ l * logLeNatAbs (2 ^ l)) + (signType_4 K C C' l).m + 3 ≤ 4 * (K * 2 ^ l * logLeNatAbs (2 ^ l)) + 3 := by
    simp only [signType_4]; omega
  gcongr

theorem existsLogCard (h₁ : PermCondition_2) (h₂ : SubmoduleSpanCondition_8) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ GenElimCondition a e K n₀ := by
  obtain ⟨K₀, submoduleEqInlGt⟩ := existsUnfoldAddMul h₂
  obtain ⟨ν, k₀, hEquivGt⟩ := sMemEval (inlStrictBound equivGt) K₀
  obtain ⟨k, hk, d, g, β, ld, d0, hd, hValuePos_27, hLdNonneg, finrankEqProd, b, mvPolynomialInProof_23, hMvPolynomial_61, hr⟩ := submoduleEqInlGt ν k₀
  obtain ⟨a, e, a1, e1, hc⟩ := hEquivGt k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa using d0)
    (by simpa using hd) hValuePos_27 (by simpa using hLdNonneg)
  obtain ⟨K, n₀, K1, hT⟩ := xMemC h₁ hMvPolynomial_61 hr
  exact ⟨a, e, K, n₀, a1, e1, K1, cardFactorialHC K1 hT hc⟩

end
end ArithmeticProofFramework.DyadicCycleBound
