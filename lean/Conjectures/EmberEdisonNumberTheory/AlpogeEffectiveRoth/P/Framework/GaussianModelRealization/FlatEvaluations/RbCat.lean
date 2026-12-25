module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.SelfSumOfIsEmpty
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.SegmentSubsetConvexHullConvexHull

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M] [Fintype Q]
  [Fintype ι] [Fintype κ]

def rbInProof (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def evalEqZero_13 (N' M : Type) [Fintype N'] [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) : mvPolynomialMatrix (N' × Unit) :=
  (mvPolynomialMatrix.subInProof_9 N').mul (elimInProof_75 M q δ)

def ElimCondition_2 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) (e' : mvPolynomialMatrix B) (e : mvPolynomialMatrix A) : Prop :=
  (push (e'.mul (mvPolynomialMatrix.subInProof_9 N)) (rbInProof φ)).ZXCondition (e.mul (evalEqZero_13 N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem injectiveInProof_114 {φ : B × N → A × N'} (hφ : Function.Injective φ) : Function.Injective (rbInProof φ) :=
  fun _ _ h => hφ (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))

omit [Fintype A] [Fintype B] in
theorem elimCondition_7 {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → EuclideanPlane) {δ : ℝ}
    {e' : mvPolynomialMatrix B} {e : mvPolynomialMatrix A} {ψ' ψ} (heImpl : ImpCongrRightData e' ψ') (he : ImpCongrRightData e ψ)
    (hInrBound : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (hlab : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.finsuppStrictBound ≤ e.finsuppStrictBound + δ) : ElimCondition_2 φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (evalEqZero_13 N' M q δ)).X l := fun β =>
    Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have hRbInProof : ∀ β β', (∀ l, (e.mul (evalEqZero_13 N' M q δ)).d l = 0 → χ β l = χ β' l) → β = β' := fun β β' h =>
    hφ (Prod.ext (hInrBound _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine pushZXCondition (injectiveInProof_114 hφ) (heImpl.mul (ImpCongrRightData.subInProof_9 N)) χ ?_ (fun β => ?_) (fun α x β h h₀ => ⟨β, ?_⟩)
    ?_ ?_ ?_
  · rintro (l | l | l) x
    exacts [he.wt l x, rfl, rfl]
  · have h₃ : (elimInProof_75 M q δ).T () (fun _ => c β) = 1 := ite_eq_left fun _ _ => rfl
    exact (congrArg₂ (· * ·) (he.one _)
      ((congrArg₂ (· * ·) ((ImpCongrRightData.subInProof_9 N').one (φ β).2) h₃).trans (mul_one 1))).trans (mul_one 1)
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h₂
    have h₁ := he.xIdentity_57 h₁
    have h₂ := (ImpCongrRightData.subInProof_9 N').xIdentity_57 h₂
    have h₃ : ∀ u v, x (.inr (.inr u)) = x (.inr (.inr v)) := by_contra fun H => h₃ (ite_eq_right H)
    have hα : α.1 = (φ β).1 := hInrBound _ _ fun l hl => (congrFun h₁ l).symm.trans (h₀ (.inl l) hl)
    refine ⟨Prod.ext hα (Prod.ext ((congrFun h₂ ()).symm.trans (h₀ (.inr (.inl ())) rfl)) rfl), funext ?_⟩
    rintro (l | l | l)
    · exact (congrFun h₁ l).trans (by rw [hα])
    · exact h₀ _ rfl
    · exact (h₃ l none).trans (h₀ (.inr (.inr none)) rfl)
  · rintro (l | l)
    · exact (hlab l).imp_right fun h => ⟨.inr (.inr (some _)), h.1.choose_spec⟩
    · exact .inl rfl
  · rintro (l | l) β β' h
    · rcases hlab l with h₀ | ⟨⟨p, hp⟩, h₀⟩
      · rw [hRbInProof β β' fun l' hl' => h l' (hl'.trans h₀.symm)]
      · exact h₀ β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · rw [hRbInProof β β' h]
  · change e'.finsuppStrictBound + 0 ≤ e.finsuppStrictBound + (0 + δ)
    rwa [add_zero, zero_add]

theorem idealMembershipEqZero (A : Type) [Fintype A] : (mvPolynomialMatrix.subInProof_9 A).idealMembership = 0 := by simp [mvPolynomialMatrix.idealMembership, mvPolynomialMatrix.subInProof_9]

private theorem idealMembershipLeR {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (δ : ℝ) :
    (evalEqZero_13 N' M q δ).idealMembership ≤ R := by
  rw [evalEqZero_13, mvPolynomialMatrix.maxIdentity_4, idealMembershipEqZero]
  exact max_le hR (Real.iSup_le (elimLeR hR hq δ) hR)

theorem adjoinIdentityBound_13 (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → mvPolynomialMatrix B} {a' : ι → mvPolynomialMatrix B} {b : κ → mvPolynomialMatrix A} {a : ι → mvPolynomialMatrix A} (hb : ∀ k, ElimCondition_2 φ M q δ (b' k) (b k))
    (ha : ∀ i, ElimCondition_2 φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).idealMembership ≤ R) (ra' : ∀ i, (a' i).idealMembership ≤ R)
    (normLeC : ∀ k, (b k).idealMembership ≤ R) (aevalMemSubmodule : ∀ i, (a i).idealMembership ≤ R) (m : Matrix κ ι ℚ) :
    (adjoinIdentity 1 b' a' m).ex F 1 ≤ (adjoinIdentity 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) + 2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  have up := (adjoinIdentityMatrix F (s := 1) one_pos b' a' m (fun _ : Unit => mvPolynomialMatrix.subInProof_9 N) (fun _ : Unit => mvPolynomialMatrix.subInProof_9 N) 1
    hR rb' ra' (fun _ => (idealMembershipEqZero N).trans_le hR) fun _ => (idealMembershipEqZero N).trans_le hR).1
  have down := (adjoinIdentityMatrix F (s := 1) one_pos b a m (fun _ : Unit => evalEqZero_13 N' M q δ)
    (fun _ : Unit => evalEqZero_13 N' M q δ) 1 hR normLeC aevalMemSubmodule (fun _ => idealMembershipLeR hR hq δ) fun _ => idealMembershipLeR hR hq δ).2
  have mid := kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (s := 1) (fun k : κ × Unit => hb k.1) (fun i : ι × Unit => ha i.1)
    (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) one_pos
  have cat : (evalEqZero 1 (evalEqZero_13 N' M q δ) (evalEqZero_13 N' M q δ)).ex F 1 ≤
      Real.exp ((2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) / 1) := by
    rw [evalEqZero_13, mulIdentity_69, oneIdentity_13 F zero_le_one, one_mul]
    exact elimLeExp F hR hq δ one_pos
  rw [adjoinIdentityIdentity, oneIdentity_13 F zero_le_one, mul_one, adjoinIdentityEqExp_3 F (injectiveInProof_114 hφ)] at up
  rw [adjoinIdentityIdentity] at down
  refine up.trans ((mul_le_mul_of_nonneg_left (mid.trans (down.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cat (kroneckerMapTraceEnd.valueNonneg_16 _ _ _)) (Real.exp_pos _).le))) (Real.exp_pos _).le).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_unique, mul_one, one_mul, div_one, Nat.cast_mul, Real.exp_add]
  ring

def CondSuccCondition (R : ℝ) (e' e : mvPolynomialMatrix A) : Prop := ∃ f, e'.ZXConditionCondition R f ∧ f.LabConvexHullCondition e

theorem CondSuccCondition.up {R : ℝ} {e' e : mvPolynomialMatrix A} (h : CondSuccCondition R e' e) (c : ℝ) : CondSuccCondition R (e'.up c) (e.up c) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.up c, h₂.up c⟩

theorem CondSuccCondition.mul {R : ℝ} {e' e : mvPolynomialMatrix A} {f' f : mvPolynomialMatrix B} (h : CondSuccCondition R e' e) (h' : CondSuccCondition R f' f) :
    CondSuccCondition R (e'.mul f') (e.mul f) :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, h₁', h₂'⟩ := h'
  ⟨_, h₁.mul h₁', h₂.mul h₂'⟩

def ElimConditionIdealMembership (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ R : ℝ) (e' : mvPolynomialMatrix B) (e : mvPolynomialMatrix A) : Prop :=
  ∃ f' f, e'.ZXCondition f' ∧ ElimCondition_2 φ M q δ f' f ∧ CondSuccCondition R f e ∧ f'.idealMembership ≤ R ∧ f.idealMembership ≤ R

theorem adjoinIdentityLeExp (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → mvPolynomialMatrix B} {a' : ι → mvPolynomialMatrix B} {b : κ → mvPolynomialMatrix A} {a : ι → mvPolynomialMatrix A} (hb : ∀ k, ElimConditionIdealMembership φ M q δ R (b' k) (b k))
    (ha : ∀ i, ElimConditionIdealMembership φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤ D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (adjoinIdentity 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) * (adjoinIdentity 1 b a m).ex F 1 := by
  choose b₁ b₂ hb₁ hb₂ hMulIdentity_15 rbInProof_4 rbInProof_3 using hb
  choose a₁ a₂ ha₁ ha₂ ha₃ rbInProof_2 rbInProof_5 using ha
  choose b₃ hMulIdentity_15 hNormLtOne using hMulIdentity_15
  choose a₃ ha₃ hHahnSeriesIdentity_3 using ha₃
  have h₁ := kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (s := 1) hb₁ ha₁ m) one_pos
  have h₂ := adjoinIdentityBound_13 F hφ hR hq hb₂ ha₂ rbInProof_4 rbInProof_2 rbInProof_3 rbInProof_5 m
  have h₃ := expBound_35 F (s := 1) one_pos hR hMulIdentity_15 ha₃ m
  have h₄ := expIdentityMulLeMulOfNonnegLeftLe F (s := 1) one_pos hNormLtOne hHahnSeriesIdentity_3 m
  refine h₁.trans (h₂.trans ((mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_right h₄
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_))
  rw [mul_assoc, mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (kroneckerMapTraceEnd.valueNonneg_16 _ _ _)
  have := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 2 * Real.pi * R)
  linarith

omit [Fintype A] [Fintype B] in
theorem injectiveIdentity_6 {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧ ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  choose f hf using fun x => Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin lo).trans_le (h x))
  choose ω hω using fun (β : B × Fin lo) => (hS _ _).1 (mem_coe.1 (hf β.1 ⟨β.2, rfl⟩))
  refine ⟨fun β => (ω β, f β.1 β.2), ?_, hω⟩
  rintro ⟨x, r⟩ ⟨x', r'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : x = x' := (hω (x, r)).symm.trans (by rw [h₁, h₂]; exact hω (x', r'))
  exact Prod.ext rfl ((f x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem injectiveIdentity_5 {m hi : ℕ} (τ : Fin m → A → B) (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧ ∀ β, (φ β).1 = τ β.2 β.1 := by
  have f : ∀ x, S x ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using h x)).some
  have key : ∀ x x' c c', x = x' → f x c = f x' c' → c.1 = c'.1 := by
    rintro x _ c c' rfl H
    rw [(f x).injective H]
  refine ⟨fun β => (τ β.2 β.1, f _ ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_, fun _ => rfl⟩
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : c = c' := key _ _ _ _ h₁ h₂
  exact Prod.ext (hτ c h₁) rfl

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
