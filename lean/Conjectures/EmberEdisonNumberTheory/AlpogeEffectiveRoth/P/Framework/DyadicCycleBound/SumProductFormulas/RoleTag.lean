module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.EncardLeB

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.SignTypeExtendApplyTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section

def mulEqSubmonoid (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def encodeBound_2 (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma encodeBoundEqS (s : SignType) : mulEqSubmonoid (encodeBound_2 s 0) (encodeBound_2 s 1) = s := by cases s <;> simp [mulEqSubmonoid, encodeBound_2]

section roleInProof_2
variable {J submoduleInProof_49 Q N : Type}

structure RoleSubmoduleInlRoleData (role : Q × N → J ⊕ submoduleInProof_49) : Prop where
  subInProof : ∀ j, ∃ p, role p = .inl j
  matrixEqAeval : ∀ q t, ∃ n, role (q, n) = .inr t

lemma existsRoleSubmodule [Fintype J] [Fintype submoduleInProof_49] [Fintype Q] [Fintype N] [Nonempty submoduleInProof_49] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card submoduleInProof_49 + n ≤ card N) : ∃ role : Q × N → J ⊕ submoduleInProof_49, RoleSubmoduleInlRoleData role := by
  obtain ⟨e⟩ : Nonempty (J ↪ Q × Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h1)
  obtain ⟨f⟩ : Nonempty (submoduleInProof_49 ⊕ Fin n ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨t₀⟩ := ‹Nonempty submoduleInProof_49›
  let evalEqUniv : Q × Fin n → J ⊕ submoduleInProof_49 := Function.extend e .inl fun _ => .inr t₀
  let item (q : Q) : N → J ⊕ submoduleInProof_49 := Function.extend f (Sum.elim .inr fun a => evalEqUniv (q, a)) fun _ => .inr t₀
  refine ⟨fun p => item p.1 p.2, fun j => ⟨((e j).1, f (.inr (e j).2)), ?_⟩, fun q t => ⟨f (.inl t), ?_⟩⟩
  · simp only [item, f.injective.extend_apply, Sum.elim_inr, evalEqUniv, Prod.mk.eta, e.injective.extend_apply]
  · simp only [item, f.injective.extend_apply, Sum.elim_inl]

variable {submoduleSubmonoidEnd Kv : Type} {role : Q × N → J ⊕ (submoduleSubmonoidEnd → F)}

def submoduleInProof_110 (role : Q × N → J ⊕ (submoduleSubmonoidEnd → F)) (tb : (submoduleSubmonoidEnd → F) → Kv → F) (tag : J → submoduleSubmonoidEnd → F) (val : J → Kv → F)
    (p : Q × N × (submoduleSubmonoidEnd ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma deductionEqTag [Fintype J] [Fintype Q] (h : RoleSubmoduleInlRoleData role) (tb : (submoduleSubmonoidEnd → F) → Kv → F) (tag : J → submoduleSubmonoidEnd → F)
    (val : J → Kv → F) : ∏ q, DeductionImpl (fun p => submoduleInProof_110 role tb tag val (q, p)) = ∏ j, adjoinEqTop (val j = tb (tag j)) := by
  simp only [DeductionImpl, prodIdentity]
  refine propextExactsEq ⟨fun H j => ?_, fun H q a b e k => ?_⟩
  · obtain ⟨⟨q, a⟩, ha⟩ := h.subInProof j
    obtain ⟨b, hb⟩ := h.matrixEqAeval q (tag j)
    funext k
    simpa [submoduleInProof_110, ha, hb] using H q a b (fun k => by simp [submoduleInProof_110, ha, hb]) k
  · have key : ∀ a, submoduleInProof_110 role tb tag val (q, a, .inr k) = tb (fun k => submoduleInProof_110 role tb tag val (q, a, .inl k)) k := by
      intro a
      simp only [submoduleInProof_110]
      cases role (q, a) <;> simp [H]
    rw [key, key, funext e]

lemma submoduleGt_102 {ι : Type} [Nonempty ι] (tb : (submoduleSubmonoidEnd → F) → Kv → F) {tag : (ι → F) → J → submoduleSubmonoidEnd → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, CompCondition (tag · j k)) (h2 : ∀ j k, CompCondition (val · j k)) (p : Q × N × (submoduleSubmonoidEnd ⊕ Kv)) :
    CompCondition fun x => submoduleInProof_110 role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [submoduleInProof_110]
  cases role (q, n) with
  | inl j => cases k with
    | inl k => exact h1 j k
    | inr k => exact h2 j k
  | inr t => exact CompCondition.const _
end roleInProof_2

section inlGt
variable {J submoduleInProof_38 submoduleSubmonoidEnd : Type} [Fintype J] {i d : ℕ}

abbrev roleInProof (J : Type) (i d : ℕ) := Unit ⊕ J × (snocLast i d ⊕ Fin 2)

def submoduleInProof_112 (u : snocLast i d ⊕ Fin 2 → F) : submoduleInProof_3 := submoduleInProof_37 (fun a => u (.inl a)) * (mulEqSubmonoid (u (.inr 0)) (u (.inr 1)) : submoduleInProof_3)

def inlGt (y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F) : submoduleInProof_3 :=
  adjoinEqTop (y (.inr (.inl ())) = 0) * ∏ j, submoduleInProof_112 fun a => y (.inr (.inr (j, a)))

lemma submoduleGtInlGt [V : Val] (hV : ∀ j ≤ i, V.SrcCompatAevalIffTgtData j (powEqHasAntidiagonal d)) :
    submoduleInProof_14 (1 + card J * ((i + 1) * 1 + 1)) (inlGt (J := J) (submoduleInProof_38 := submoduleInProof_38) (i := i) (d := d)) := by
  have hvImpl : ∀ a : (J × submoduleInProof_38) ⊕ roleInProof J i d, CompCondition fun y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F => y a := CompCondition.existsArithmeticAbelianHeights
  refine (submoduleInProof_14.ackMembership (hvImpl (.inr (.inl ()))) (hvImpl (.inr (.inl ()))) (hvImpl (.inr (.inl ()))) fun a _ _ => a = 0).mul
    (submoduleGtProd fun j => submoduleInProof_14.mul ?_ ?_)
  · exact submoduleInProof_27 (submoduleGtProd fun l : Fin (i + 1) => submoduleInProof_14.matrixEqAeval (hV l (Nat.lt_succ_iff.1 l.2))
      fun t => hvImpl (.inr (.inr (j, .inl (l, t))))) (by simp)
  · exact submoduleInProof_14.val (hvImpl (.inr (.inr (j, .inr 0)))) (hvImpl (.inr (.inr (j, .inr 1)))) (hvImpl (.inr (.inl ())))
      fun a b _ => (mulEqSubmonoid a b : submoduleInProof_3)

lemma submoduleLePow_21 {D : ℕ} (hD : 2 ^ d ≤ D) (u : snocLast i d ⊕ Fin 2 → F) : idealEqLog D (submoduleInProof_112 u) ≤ 2 ^ (i + 1) :=
  calc _ ≤ _ := mulLeCard
    _ ≤ (2 : ℝ) ^ (i + 1) * 1 := mul_le_mul (submoduleLePow_7 hD _) (SignTypeExactsCondition.coe _).filterLeB (valueNonneg _ _) (by positivity)
    _ = _ := mul_one _

lemma inlGtLeCard {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F) :
    idealEqLog D (inlGt y) ≤ 2 ^ (card J * (i + 1)) :=
  calc _ ≤ _ := mulLeCard
    _ ≤ 1 * ∏ _j : J, (2 : ℝ) ^ (i + 1) := mul_le_mul (oneBound_3 _) ((prodBound _ _).trans
        (prod_le_prod₀ (fun _ _ => valueNonneg _ _) fun _ _ => submoduleLePow_21 hD _)) (valueNonneg _ _) zero_le_one
    _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]

lemma inlGt_8 (y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F) : CoeffSupportCondition 0 (i + 1) (inlGt y) :=
  (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun _ _ => (submoduleInProof_257 _).mul (SignTypeExactsCondition.coe _).epImpl)

def subInProof_69 (e : submoduleInProof_38 ⊕ snocLast i d ↪ submoduleSubmonoidEnd) (y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F) (j : J) : submoduleSubmonoidEnd → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def mvPolynomialEqAeval_3 (e : submoduleInProof_38 ⊕ snocLast i d ↪ submoduleSubmonoidEnd) (β : (submoduleInProof_38 → F) → (snocLast i d → F) → SignType) (t : submoduleSubmonoidEnd → F) : Fin 2 → F :=
  encodeBound_2 (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma injectiveExtendApply (e : submoduleInProof_38 ⊕ snocLast i d ↪ submoduleSubmonoidEnd) (j : J) (k : submoduleSubmonoidEnd) : CompCondition (subInProof_69 e · j k) := by
  by_cases h : ∃ a, e a = k
  · obtain ⟨a, rfl⟩ := h
    simp only [subInProof_69, e.injective.extend_apply]
    cases a <;> exact CompCondition.existsArithmeticAbelianHeights _
  · simp only [subInProof_69, Function.extend_apply' _ _ _ h]
    exact CompCondition.const _

omit [Fintype J] in
lemma encodeBoundIdentity_2 (e : submoduleInProof_38 ⊕ snocLast i d ↪ submoduleSubmonoidEnd) (β : (submoduleInProof_38 → F) → (snocLast i d → F) → SignType)
    (y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F) (j : J) :
    mvPolynomialEqAeval_3 e β (subInProof_69 e y j) = encodeBound_2 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp only [mvPolynomialEqAeval_3, subInProof_69, e.injective.extend_apply, Sum.elim_inl, Sum.elim_inr]

lemma submoduleIdentity_184 (β : (snocLast i d → F) → SignType) :
    ∑ u : snocLast i d ⊕ Fin 2 → F, submoduleInProof_112 u * adjoinEqTop ((fun k => u (.inr k)) = encodeBound_2 (β fun a => u (.inl a))) =
      ∑ φ, submoduleInProof_37 φ * (β φ : submoduleInProof_3) := by
  rw [inlEqSum]
  refine sum_congr rfl fun φ _ => ?_
  simp only [submoduleInProof_112, Sum.elim_inl, Sum.elim_inr, mul_comm _ (adjoinEqTop _)]
  rw [sumIdentity_4 (encodeBound_2 (β φ)) fun v => submoduleInProof_37 φ * (mulEqSubmonoid (v 0) (v 1) : submoduleInProof_3), encodeBoundEqS]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (submoduleSubmonoidEnd → F)}

def rangeBiUnion (role : Q × N → J ⊕ (submoduleSubmonoidEnd → F)) (e : submoduleInProof_38 ⊕ snocLast i d ↪ submoduleSubmonoidEnd) (β : (submoduleInProof_38 → F) → (snocLast i d → F) → SignType)
    (y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F) : Q × N × (submoduleSubmonoidEnd ⊕ Fin 2) → F :=
  submoduleInProof_110 role (mvPolynomialEqAeval_3 e β) (subInProof_69 e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma inlGtEqSubmodule (h : RoleSubmoduleInlRoleData role) (e : submoduleInProof_38 ⊕ snocLast i d ↪ submoduleSubmonoidEnd) (β : (submoduleInProof_38 → F) → (snocLast i d → F) → SignType) (x : J × submoduleInProof_38 → F) :
    ∑ u : roleInProof J i d → F, inlGt (Sum.elim x u) * ∏ q, DeductionImpl (fun p => rangeBiUnion role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, submoduleInProof_37 φ * (β (fun k => x (j, k)) φ : submoduleInProof_3) := by
  simp only [rangeBiUnion, deductionEqTag h, encodeBoundIdentity_2, inlGt, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← prod_mul_distrib,
    ← submoduleIdentity_184]
  rw [inlEqSum, ← sumIdentity_8, ← sumIdentity_10]
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, ← sum_mul]
  rw [sumIdentity_19 (Q := fun a : Unit → F => a () = 0) (p := True) (fun _ _ => trivial)
    fun _ => ⟨0, rfl, fun a ha => funext fun _ => ha⟩, oneIdentity_4, one_mul]
end inlGt

lemma prodLePow_13 {T D n : ℕ} {f : zMod T → submoduleInProof_3} (h : ∀ g, idealEqLog D (f g) ≤ 2 ^ n) : idealEqLog D (∏ g, f g) ≤ 2 ^ (n * 2 ^ T) :=
  calc _ ≤ _ := prodBound _ _
    _ ≤ ∏ _g : zMod T, (2 : ℝ) ^ n := prod_le_prod₀ (fun _ _ => valueNonneg _ _) fun g _ => h g
    _ = _ := by simp [← pow_mul]

lemma logBound {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have l : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right two_pos (by omega)
  rw [e, mul_left_comm] at h
  omega

theorem pre [V : Val] {frameInProof : Frame} {T i c h D₁ m d k W : ℕ} {J submoduleInProof_38 : Type} [Fintype J] [Fintype submoduleInProof_38]
    {E : (submoduleInProof_38 → F) → submoduleInProof_3} (hE : ∀ x, idealEqLog D₁ (E x) ≤ 2 ^ m ∧ CoeffSupportCondition 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ frameInProof.D) (hV : ∀ j ≤ i, V.SrcCompatAevalIffTgtData j (powEqHasAntidiagonal d)) (h3 : card submoduleInProof_38 + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : frameInProof.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + frameInProof.s ≤ h) :
    submoduleInProof_22 frameInProof i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (submoduleInProof_98 (T := T) (J := J) E)
      (submoduleInProof_148 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (submoduleSubmonoidEnd := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => existsSignTypeSubmodule h0 (hE x).1 (hE x).2 h1
  obtain ⟨e⟩ : Nonempty (submoduleInProof_38 ⊕ snocLast i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨r1, r2⟩ := logBound (k := k) (by omega) h4
  obtain ⟨role, hr⟩ := existsRoleSubmodule (J := J) (submoduleInProof_49 := Fin (k - 2) → F) (Q := Fin W) (N := Fin (2 ^ (2 * k)))
    (n := 2 ^ (2 * k - 1)) (by simpa using r1) (by simpa using r2)
  have hik : i + 2 ≤ k := by nlinarith [Nat.zero_le (i * d), Nat.zero_le (card submoduleInProof_38)]
  have hA : card (roleInProof J i d) ≤ card J * k + 1 := by
    have : card J * ((i + 1) * (d + 1) + 2) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  have hn : ∀ x : zMod T → (J × submoduleInProof_38) ⊕ roleInProof J i d → F, idealEqLog frameInProof.D (∏ g, inlGt (x g)) ≤ 2 ^ (card J * k * 2 ^ T) :=
    fun x => prodLePow_13 fun g => (inlGtLeCard h2 _).trans
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))
  have he : ∀ x : zMod T → (J × submoduleInProof_38) ⊕ roleInProof J i d → F, CoeffSupportCondition 0 (i + 1) (∏ g, inlGt (x g)) :=
    fun x => CoeffSupportCondition.inlMemInr fun g _ => inlGt_8 _
  have hs : ∀ x : zMod T → Fin W × Fin (2 ^ (2 * k)) × (Fin (k - 2) ⊕ Fin 2) → F, SignTypeExactsCondition (submoduleInProof_148 x) :=
    fun x => SignTypeExactsCondition.inlMemInr fun g => SignTypeExactsCondition.inlMemInr fun q => SignTypeExactsCondition.adjoinEqTop _
  refine ⟨roleInProof J i d, inferInstance, fun x => ∏ g, inlGt (x g), rangeBiUnion role e β, hA, ?_, fun x => ⟨hn x, he x⟩,
    submoduleGt_102 _ (injectiveExtendApply e) fun j t => CompCondition.existsArithmeticAbelianHeights _, fun h' => ?_⟩
  · refine (StarCastGtCondition.detLog (submoduleGtInlGt hV)).mono ?_ le_rfl fun _ _ => rfl
    have : card J * ((i + 1) * 1 + 1) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 10 * (card J * k + 1)
    omega
  refine SubmoduleSpanCondition_3.aevalEqEval (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_)
    (fun z _ _ => CoeffSupportCondition.mprInProof fun u _ => (he _).mul (hs _).epImpl) (fun z _ _ => ?_) hc
  · simp only [submoduleInProof_148, ← prod_mul_distrib]
    rw [sumIdentity_8 fun g u => inlGt (Sum.elim (z g) u) * ∏ q, DeductionImpl fun p => rangeBiUnion role e β (Sum.elim (z g) u) (q, p)]
    simp only [inlGtEqSubmodule hr]
    exact MatrixFinsuppCondition.inlMemInr fun g _ => MatrixFinsuppCondition.inlMemInr fun j _ => hβ _
  · have hu : (card (zMod T → roleInProof J i d → F) : ℝ) ≤ 2 ^ ((card J * k + 1) * 2 ^ T) := by
      have : card (zMod T → roleInProof J i d → F) = 2 ^ (card (roleInProof J i d) * 2 ^ T) := by
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
      rw [this]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hA)
    calc _ ≤ _ := sumBound_2 _ _
      _ ≤ ∑ _u : zMod T → roleInProof J i d → F, (2 : ℝ) ^ (card J * k * 2 ^ T) * 1 := sum_le_sum fun u _ =>
          mulLeCard.trans (mul_le_mul (hn _) (hs _).filterLeB (valueNonneg _ _) (by positivity))
      _ ≤ 2 ^ ((card J * k + 1) * 2 ^ T) * 2 ^ (card J * k * 2 ^ T) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          gcongr
      _ ≤ _ := by
          rw [← pow_add, ← add_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))

end
end ArithmeticProofFramework.DyadicCycleBound.SignTypeExtendApplyTheory
