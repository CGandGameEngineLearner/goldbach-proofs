module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.NormFlags

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PrimeCharPCondition_11
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section

lemma sumLePow_5 {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → submoduleInProof_3} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, idealEqLog D (f i) ≤ 2 ^ b) : idealEqLog D (∑ i, f i) ≤ 2 ^ (a + b) := by
  refine (sumBound_2 _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans ?_)
  have : (card ι : ℝ) ≤ 2 ^ a := by exact_mod_cast ha
  rw [card_univ, nsmul_eq_mul, pow_add]
  gcongr

lemma prodLeCard_3 {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → submoduleInProof_3} (hb : ∀ i, idealEqLog D (f i) ≤ 2 ^ b) :
    idealEqLog D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  refine (prodBound _ _).trans ((prod_le_prod₀ (fun i _ => valueNonneg _ _) fun i _ => hb i).trans_eq ?_)
  rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma mulLePow_9 {D a b : ℕ} {u v : submoduleInProof_3} (hu : idealEqLog D u ≤ 2 ^ a) (hvImpl : idealEqLog D v ≤ 2 ^ b) :
    idealEqLog D (u * v) ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact mulLeCard.trans (mul_le_mul hu hvImpl (valueNonneg _ _) (by positivity))

lemma mulLePow_22 {D a : ℕ} {u v : submoduleInProof_3} (hu : idealEqLog D u ≤ 2 ^ a) (hvImpl : SignTypeExactsCondition v) : idealEqLog D (u * v) ≤ 2 ^ a :=
  mulLePow_9 (b := 0) hu (by simpa using hvImpl.filterLeB)

lemma powBoundInProof_145 {D a b : ℕ} {u : submoduleInProof_3} (hu : idealEqLog D u ≤ 2 ^ a) (h : a ≤ b) : idealEqLog D u ≤ 2 ^ b :=
  hu.trans (pow_le_pow_right₀ one_le_two h)

lemma powBoundInProof_213 {D a : ℕ} {u : submoduleInProof_3} (hu : SignTypeExactsCondition u) : idealEqLog D u ≤ 2 ^ a :=
  hu.filterLeB.trans (one_le_pow₀ one_le_two)

def rangeIdentity_5 (h : ℕ) : submoduleInProof_3 := normEqCastGt (Finsupp.single 0 (h : ℤ))

lemma rangeIdentity_29 (h : ℕ) : CoeffSupportCondition 0 1 (rangeIdentity_5 h) := addMonoidAlgebra_3 fun j hj => by
  have := Finsupp.support_single_subset hj
  simp only [mem_singleton] at this
  omega

lemma rangeIdentityLePow {D : ℕ} (hD : 0 < D) (h : ℕ) : idealEqLog D (rangeIdentity_5 h) ≤ 2 ^ (h / D + 1) := by
  have e : lengthInProof (Finsupp.single 0 (h : ℤ)) = h := by
    rw [lengthInProof, Finsupp.sum_single_index rfl, Int.natAbs_natCast]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [rangeIdentity_5, powIdentity_119, e, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ hD').2 ?_)
  exact_mod_cast (mul_comm D _ ▸ Nat.lt_mul_div_succ h hD).le

section line
variable {Γ subringMvPolynomial O T hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Γ] [Fintype subringMvPolynomial] {B : ℕ} (e : Fin B → (subringMvPolynomial ≃ O × T))
  {Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3} {Lr : Γ → EquivPermCondition_4 → subringMvPolynomial → submoduleInProof_3} {subalgebraMatrix : Fin B → Γ × O × O → T → T → submoduleInProof_3}

lemma subalgebraMatrixIdentity (w : submoduleInProof_3) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermCondition_4) :
    w * aevalNeIdeal e Ll Lr subalgebraMatrix xl ofRealMulVec = aevalNeIdeal e (fun γ x s => w * Ll γ x s) Lr subalgebraMatrix xl ofRealMulVec := by
  simp only [aevalNeIdeal, mul_sum, mul_assoc]

lemma subalgebraMatrix_4 {i : ℕ} (e1 : ∀ γ x s, CoeffSupportCondition 0 i (Ll γ x s)) (e2 : ∀ γ x s, CoeffSupportCondition 0 i (Lr γ x s))
    (e3Impl : ∀ j z a b, CoeffSupportCondition 0 i (subalgebraMatrix j z a b)) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermCondition_4) : CoeffSupportCondition 0 i (aevalNeIdeal e Ll Lr subalgebraMatrix xl ofRealMulVec) :=
  CoeffSupportCondition.mprInProof fun _ _ => CoeffSupportCondition.mprInProof fun _ _ => ((e1 _ _ _).mul (e2 _ _ _)).mul (CoeffSupportCondition.inlMemInr fun _ _ => e3Impl _ _ _ _)

lemma subalgebraMatrixLePow {D m g : ℕ} (n1 : ∀ γ x s, idealEqLog D (Ll γ x s) ≤ 2 ^ m) (n2Impl : ∀ γ x s, idealEqLog D (Lr γ x s) ≤ 2 ^ m)
    (toNNRealSubmodule : ∀ j z a b, idealEqLog D (subalgebraMatrix j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card subringMvPolynomial ≤ 2 ^ g) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermCondition_4) :
    idealEqLog D (aevalNeIdeal e Ll Lr subalgebraMatrix xl ofRealMulVec) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have hs : card (Fin (B + 1) → subringMvPolynomial) ≤ 2 ^ (g * (B + 1)) := by
    rw [pow_mul]
    simpa using Nat.pow_le_pow_left hS (B + 1)
  refine powBoundInProof_145 (sumLePow_5 hΓ fun γ => sumLePow_5 hs fun sg =>
    mulLePow_9 (mulLePow_9 (n1 ..) (n2Impl ..)) (prodLeCard_3 fun c => toNNRealSubmodule ..)) (le_of_eq ?_)
  rw [Fintype.card_fin]
  ring
end line

section rw
variable {frameInProof : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma frameGt_5 {Φ Φ' : Z → T → T → submoduleInProof_3} (H : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ') (r : Z' → Z) :
    SubmoduleSpanCondition_3 frameInProof h i k c (fun z => Φ (r z)) fun z => Φ' (r z) :=
  ((SubmoduleSpanCondition_3.comapAlgebraMap (m := 0) (A := Unit) (T' := Unit) H (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => SignTypeExactsCondition.ackMembership.epImpl) fun _ _ _ => by simp).frameGt (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma frameGtMul {f f' : Z → submoduleInProof_3} (H : SubmoduleSpanCondition_3 frameInProof h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    SubmoduleSpanCondition_3 frameInProof h i k c (fun z (a b : T) => f z * adjoinEqTop (a = b)) fun z a b => f' z * adjoinEqTop (a = b) :=
  ((SubmoduleSpanCondition_3.comapAlgebraMap (m := 0) (A := Unit) (T' := T) H (fun _ a b _ => adjoinEqTop (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl) fun _ _ _ => by simpa using oneBound_3 _).frameGt
    (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma rankBound_8 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma matrixZModBound (frameInProof : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : frameInProof.ρ h i ≤ frameInProof.ρ h j := by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)

lemma rankLeCoreCondition {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, CoreCondition (2 * k₀ / 2 ^ s) (adjoinEqTop (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : CondSuccCondition s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, CoreCondition (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : CondSuccCondition s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, CoreCondition (2 * r / 2 ^ s) (adjoinEqTop (x = y) / 2) (A x y) := by
  obtain ⟨D₁, r₁, a₁, c₁⟩ := h₁
  obtain ⟨D₂, r₂, a₂, c₂⟩ := h₃
  have hr' : (k₀ : ℚ) + k₁ + 1 + k₂ ≤ r := by exact_mod_cast hr
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast rankBound_8 D₁ D₂
    linarith
  · have h2 : (r : ℚ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (k₁ : ℚ) + k₂ ≤ 2 ^ r := by linarith [(Nat.cast_nonneg k₀ : (0 : ℚ) ≤ k₀)]
    calc |D₁ x y + D₂ x y| ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) :=
          (abs_add_le _ _).trans (add_le_add (a₁ x y) (a₂ x y))
      _ = (k₁ + k₂) * 2 ^ (h + 1) := by ring
      _ ≤ 2 ^ r * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by ring
  · have c := ((((h₀ x y).trans (c₁ x y)).trans ((h₂ x y).elimSumSumType _)).trans
      ((c₂ x y).elimSumSumType _)).elimSumSumType (-A₄ x y)
    have e : (2 * k₀ / 2 ^ s + 2 * k₁ / 2 ^ s + 1 / 2 ^ s + 2 * k₂ / 2 ^ s : ℚ) ≤ 2 * r / 2 ^ s := by
      rw [← add_div, ← add_div, ← add_div]
      gcongr
      linarith
    convert c.mono e using 1
    · ring
    · rw [Matrix.add_apply]; ring

lemma accAcc {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, CoreCondition (2 * r / 2 ^ s) (adjoinEqTop (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (mvPolynomialInProof_4 : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have acc' : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
  have h1 := cardLeRank_2 A ha fun x y => (hc x y).mono (by
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have : (0 : ℚ) ≤ r * 2 ^ n := by positivity
    linarith)
  rw [hX, Nat.log_pow one_lt_two] at h1
  rw [hX, le_div_iff₀ (by positivity)] at hA
  have h2 : A.rank * 2 ^ Δ ≤ R * 2 ^ n := by exact_mod_cast hA
  have h3 : 2 ^ n * 2 ^ Δ ≤ 2 ^ n * (R * (h + r + n + 9)) :=
    calc 2 ^ n * 2 ^ Δ ≤ A.rank * (h + 1 + r + n + 8) * 2 ^ Δ := Nat.mul_le_mul_right _ h1
      _ = A.rank * 2 ^ Δ * (h + r + n + 9) := by ring
      _ ≤ R * 2 ^ n * (h + r + n + 9) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
  exact mvPolynomialInProof_4.not_ge (Nat.le_of_mul_le_mul_left h3 (by positivity))

end
end ArithmeticProofFramework.DyadicCycleBound.PrimeCharPCondition_11
