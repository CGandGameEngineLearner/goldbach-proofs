module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.EncodeBound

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

namespace CompUnusedVariablesTheory_2
open LevelReduction

section vars
variable (Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 : Type)
abbrev elimInProof_2 := Q × R ⊕ Q × (Bool ⊕ submoduleSubmonoidEnd) ⊕ B × (Bool ⊕ submoduleSubmonoidEnd) ⊕ B × (R ⊕ X) ⊕ Q × lab_2 × submoduleInProof_38 ⊕ B × Jb × submoduleInProof_38
abbrev elimInr := Q × X ⊕ elimInProof_2 Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38
variable {Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38}
def submoduleZMod_9 (q : Q) : R ⊕ X → elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
def elimInr_13 (q : Q) (t : Bool ⊕ submoduleSubmonoidEnd) : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 := .inr (.inr (.inl (q, t)))
def elimInr_63 (b : B) (t : Bool ⊕ submoduleSubmonoidEnd) : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 := .inr (.inr (.inr (.inl (b, t))))
def elimInr_38 (b : B) (i : R ⊕ X) : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 := .inr (.inr (.inr (.inr (.inl (b, i)))))
def elimInr_29 (q : Q) (i : lab_2 × submoduleInProof_38) : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def elimInr_56 (b : B) (i : Jb × submoduleInProof_38) : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def fractionRingAlgebraMap {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : zMod T → ι → F) (j : zMod T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 N : Type} {T : ℕ}

def elimExtend (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma elimExtend_2 [Val] (e : R ↪ N) : (elimExtend (X := X) e).Injective := fun p p' h => by
  have h1 := (extendIff e (fun r => p (.inl r)) fun r => p' (.inl r)).1 fun n => congrFun h (.inl n)
  funext i
  cases i with
  | inl r => exact h1 r
  | inr i => exact congrFun h (.inr i)
lemma elimExtendGt [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    CompCondition fun z : ι → F => elimExtend e (fun i => z (v i)) n := by
  cases n with
  | inl n => exact extendGt e (fun r => v (.inl r)) n
  | inr i => exact CompCondition.existsArithmeticAbelianHeights _

def matrixAckMembership (e : R ↪ N) (z : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F) :
    (Q ⊕ B) × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ N ⊕ X) ⊕ (Q × lab_2 ⊕ B × Jb) × submoduleInProof_38 → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (elimInr_13 q t)) (elimExtend e fun i => z (submoduleZMod_9 q i)) p.2)
      fun b => Sum.elim (fun t => z (elimInr_63 b t)) (elimExtend e fun i => z (elimInr_38 b i)) p.2)
    fun p => p.1.elim (fun q => z (elimInr_29 q.1 (q.2, p.2))) fun b => z (elimInr_56 b.1 (b.2, p.2))
lemma elimInr_40 [Val] (e : R ↪ N) (k) : CompCondition fun z : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F => matrixAckMembership e z k := by
  rcases k with ⟨q | b, t | n⟩ | ⟨q | b, i⟩
  · exact CompCondition.existsArithmeticAbelianHeights _
  · exact haveI : Nonempty (elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38) := ⟨elimInr_13 q (.inl true)⟩; elimExtendGt e (submoduleZMod_9 q) n
  · exact CompCondition.existsArithmeticAbelianHeights _
  · exact haveI : Nonempty (elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38) := ⟨elimInr_63 b (.inl true)⟩; elimExtendGt e (elimInr_38 b) n
  · exact CompCondition.existsArithmeticAbelianHeights _
  · exact CompCondition.existsArithmeticAbelianHeights _

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype submoduleSubmonoidEnd] [Fintype lab_2] [Fintype Jb] [Fintype submoduleInProof_38]

def submoduleInProof_132 {lab_2 : Type} [Fintype lab_2] (E : (submoduleInProof_38 → F) → submoduleInProof_3) (w : lab_2 × submoduleInProof_38 → F) : submoduleInProof_3 := ∏ j, E fun i => w (j, i)

lemma bothEqElimInr (e : R ↪ N) (E : (submoduleInProof_38 → F) → submoduleInProof_3) (z : zMod T → elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F) :
    both submoduleInProof_93 (submoduleInProof_98 E) (fun g => matrixAckMembership e (z g)) =
      adjoinEqTop (ElimInlCondition_2 (fractionRingAlgebraMap elimInr_13 z) (fractionRingAlgebraMap elimInr_63 z) (fun j => elimExtend e (fractionRingAlgebraMap submoduleZMod_9 z j)) fun j => elimExtend e (fractionRingAlgebraMap elimInr_38 z j)) *
        ((∏ j, submoduleInProof_132 E (fractionRingAlgebraMap elimInr_29 z j)) * ∏ j, submoduleInProof_132 E (fractionRingAlgebraMap elimInr_56 z j)) := by
  unfold both
  congr 1
  · let ε := (Equiv.prodSumDistrib (zMod T) Q B).symm
    rw [submoduleInProof_93, inlIdentity_3, iffImp (I := fun _ : Unit => zMod T × Q ⊕ zMod T × B) (fun _ => ε) (fun _ => ε.injective)
      (fun j _ => ⟨(), ε.surjective j⟩) fun _ _ _ _ _ => rfl, Unique.forall_iff, ElimInlCondition_2]
    congr 2 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [submoduleInProof_98, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def submoduleMembership_2 (cd : ℕ → submoduleSubmonoidEnd → F) (lab : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ lab_2 × submoduleInProof_38 → F) → submoduleInProof_3)
    (R₁ : ((R ⊕ X) ⊕ Jb × submoduleInProof_38 → F) → submoduleInProof_3) (z : zMod T → elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F) : submoduleInProof_3 :=
  adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (fun r => fractionRingAlgebraMap submoduleZMod_9 z q (.inl r)) j ≤ σ) *
    inlGt cd R₀ R₁ (fun q => ¬ ValuationCondition σ₁ lab fun r => fractionRingAlgebraMap submoduleZMod_9 z q (.inl r)) (fractionRingAlgebraMap submoduleZMod_9 z) (fractionRingAlgebraMap elimInr_13 z) (fractionRingAlgebraMap elimInr_63 z) (fractionRingAlgebraMap elimInr_38 z)
      (fractionRingAlgebraMap elimInr_29 z) (fractionRingAlgebraMap elimInr_56 z)

variable {cd : ℕ → submoduleSubmonoidEnd → F} {lab : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ lab_2 × submoduleInProof_38 → F) → submoduleInProof_3}
  {R₁ : ((R ⊕ X) ⊕ Jb × submoduleInProof_38 → F) → submoduleInProof_3}

lemma submoduleMembershipLab (h₀ : ∀ x, SignTypeExactsCondition (R₀ x)) (h₁ : ∀ x, SignTypeExactsCondition (R₁ x)) (z : zMod T → elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F) :
    SignTypeExactsCondition (submoduleMembership_2 cd lab σ σ₁ R₀ R₁ z) :=
  (SignTypeExactsCondition.adjoinEqTop _).mul ((SignTypeExactsCondition.adjoinEqTop _).mul ((SignTypeExactsCondition.inlMemInr fun _ => (SignTypeExactsCondition.adjoinEqTop _).mul ((SignTypeExactsCondition.adjoinEqTop _).computableGt_2 (h₀ _))).mul
    (SignTypeExactsCondition.inlMemInr fun _ => (h₁ _).computableGt_2 (SignTypeExactsCondition.adjoinEqTop _))))

lemma stepEqIio_2 {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → submoduleInProof_3) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [elimGt_4, sumEquivEquivGt]

theorem labGt_5 (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (zMod T × B))
    (hcd : ∀ a < card (zMod T × B), ∀ b < card (zMod T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (submoduleInProof_38 → F) → submoduleInProof_3} (hE : E 0 = 1) {V : (R → F) → (X → F) → submoduleInProof_3}
    (h₀ : ∀ κ, ValuationCondition σ₁ lab κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * submoduleInProof_132 E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * submoduleInProof_132 E w) (x : zMod T → Q × X → F) :
    ∑ u : zMod T → elimInProof_2 Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F, submoduleMembership_2 cd lab σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both submoduleInProof_93 (submoduleInProof_98 E) (fun g => matrixAckMembership e (Sum.elim (x g) (u g))) =
      ∑ κ : zMod T × Q → R → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have finsuppStrictBound : ∀ (lab_2 : Type) [Fintype lab_2], submoduleInProof_132 E (0 : lab_2 × submoduleInProof_38 → F) = 1 := fun lab_2 _ => prod_eq_one fun _ _ => hE
  simp only [bothEqElimInr, stepEqIio_2, sumEquivEquivGt (X := zMod T) (S := B) (Λ := Jb × submoduleInProof_38)]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ u : zMod T → _ → F, fractionRingAlgebraMap submoduleZMod_9 (fun g => Sum.elim (x g) (Sum.elim (fun l => κ (g, l.1) l.2) (u g)) :
      zMod T → elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F) = fun q => Sum.elim (κ q) fun i => x q.1 (q.2, i) := fun u => by
    funext q i
    cases i <;> rfl
  simp only [submoduleMembership_2, hp, Sum.elim_inl, mul_assoc, ← mul_sum]
  by_cases hκ : ∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ
  swap
  · simp only [valueEqZero_9 hκ, zero_mul]
  congr 1
  refine (inlGtEqElim (distBoundLeN hl hσ hκ) hcd R₀ R₁ (finsuppStrictBound lab_2) (finsuppStrictBound Jb) (elimExtend_2 e) _).trans (prod_congr rfl fun q _ => ?_)
  split_ifs with a
  exacts [(h₀ _ a _).symm, (h₁ ..).symm]

theorem cardSubmoduleMembership {w x s₀ s₁ : ℕ} (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : submoduleSubmonoidEnd ≃ Fin w)
    (h₀ : SubmoduleValCondition s₀ R₀) (h₁ : SubmoduleValCondition s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    ArgCondition (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (lab_2 × submoduleInProof_38) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (Jb × submoduleInProof_38)))))) (x * T ^ 2)
      (submoduleMembership_2 (T := T) (Q := Q) (B := B) (encodeBound_2 e) lab σ σ₁ R₀ R₁) := by
  have hw' : card submoduleSubmonoidEnd = T + T := by rw [Fintype.card_congr e, Fintype.card_fin, hw]
  have T5 : 100 * T ≤ T ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega : 100 ≤ T).trans (Nat.le_self_pow (by simp) T))
  have hx : (card Q + card B + 1) * (100 * T) ≤ x := (Nat.mul_le_mul_left _ T5).trans h3
  have hq : card Q + card B + 1 ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ (by omega)).trans (hx.trans h4)
  have p0 := Nat.two_pow_pos T
  have cbImpl : ∀ (I : Type) [Fintype I], card (zMod T × I) = 2 ^ T * card I := fun I _ => by simp
  have c0 : SubmoduleValCondition (x * 2 ^ T) fun y : zMod T × ((Q ⊕ B) × (Bool ⊕ submoduleSubmonoidEnd)) → F =>
      adjoinEqTop (ElimCondInlCondition (encodeBound_2 e) (fun (j : zMod T × Q) t => y (j.1, .inl j.2, t))
        fun (j : zMod T × B) t => y (j.1, .inr j.2, t)) := by
    let := Val.aevalEqZero_2
    rcases isEmpty_or_nonempty (Q ⊕ B) with h | h
    · have : IsEmpty Q := ⟨fun q => h.elim (.inl q)⟩
      have : IsEmpty B := ⟨fun q => h.elim (.inr q)⟩
      exact submoduleInProof_40 oneGt fun y => oneIdentity_2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    refine submoduleInProof_27 (elimGt_8 e ?_ ?_ (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) fun _ _ => CompCondition.existsArithmeticAbelianHeights _) ?_
    · rw [cbImpl, hw, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) p0
    · rw [cbImpl, hw, pow_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [cbImpl, cbImpl, hw]
      calc _ ≤ 10 * (2 ^ T * (card Q + card B + 1)) * (10 * T) := by gcongr <;> [nlinarith; omega]
        _ = (card Q + card B + 1) * (100 * T) * 2 ^ T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hx
  have c1 := (StarCastGtCondition.subInProof_9 (I := Unit) hT (fun _ => c0) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, hw']
    nlinarith) h4).supportEqAlgebraMap (κ := elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38) fun p => p.1.elim elimInr_13 elimInr_63 p.2
  have c2 : submoduleInProof_14 (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (lab_2 × submoduleInProof_38) + 10 * s₀)))
      fun z : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F => ∏ q, adjoinEqTop (z (elimInr_13 q (.inl true)) = 1 ↔
        ¬ ValuationCondition σ₁ lab fun r => z (submoduleZMod_9 q (.inl r))) *
        submoduleInProof_46 R₀ (z (elimInr_13 q (.inl true))) (fun i => z (submoduleZMod_9 q i)) fun i => z (elimInr_29 q i) := submoduleGtProd fun q => by
    have : Nonempty (elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38) := ⟨elimInr_13 q (.inl true)⟩
    have : card R ≤ card Q * card R := Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨q⟩)
    exact (submoduleGtValuationCondition hl (by rw [pow_succ]; omega) (fun _ => CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _)).mul
      (submoduleGt_21 h₀ (CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _)
  have c3Impl : submoduleInProof_14 (card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (Jb × submoduleInProof_38))))
      fun z : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F => ∏ b,
        submoduleInProof_175 R₁ (z (elimInr_63 b (.inl true))) (fun i => z (elimInr_38 b i)) fun i => z (elimInr_56 b i) := submoduleGtProd fun b => by
    have : Nonempty (elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38) := ⟨elimInr_63 b (.inl true)⟩
    exact submoduleGt_32 h₁ (CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _
  refine ((StarCastGtCondition.subringLinearMap (labGt_3 (σ := σ) hl hR (κ := fun (z : elimInr Q B R X submoduleSubmonoidEnd lab_2 Jb submoduleInProof_38 → F) q r => z (submoduleZMod_9 q (.inl r)))
    fun _ _ => CompCondition.existsArithmeticAbelianHeights _)).mul (c1.mul (StarCastGtCondition.detLog (c2.mul c3Impl)))).mono le_rfl (by simp) fun _ z => ?_
  simp only [submoduleMembership_2, inlGt, Fintype.prod_prod_type, prod_mul_distrib (s := (univ : Finset (zMod T)))]
  rfl

end CompUnusedVariablesTheory_2

open LevelReduction CompUnusedVariablesTheory_2 in
theorem submoduleFrame_8 [Val] {P : FrameFrameNormData} {k σ₁ nR T submoduleInProof_29 x : ℕ} {minAnalyticAt sz : Bool → ℕ} {X submoduleInProof_38 Q R : Type} [Fintype X] [Fintype submoduleInProof_38]
    [Fintype Q] [Fintype R] {E : (submoduleInProof_38 → F) → submoduleInProof_3} {f : (X → F) → submoduleInProof_3} {lab : R → Option (ℕ × Bool)}
    {V : (R → F) → (X → F) → submoduleInProof_3} (hV : DepSubmoduleSubgroupEquivDepData P k f lab V) (hR : card R ≤ nR)
    (h : ∀ factorialBound, ∃ recInl : ((R ⊕ X) ⊕ Fin (minAnalyticAt factorialBound) × submoduleInProof_38 → F) → submoduleInProof_3, SubmoduleValCondition (sz factorialBound) recInl ∧ (∀ x, SignTypeExactsCondition (recInl x)) ∧
      ∀ κ, factorialBound = true ∨ ValuationCondition σ₁ lab κ → ∀ x,
        V κ x = ∑ w, recInl (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (submoduleInProof_29 * 2 ^ T))
    (h3 : (card Q + submoduleInProof_29 + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    submoduleInProof_22 P.frameInProof P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + minAnalyticAt false * card submoduleInProof_38 + nR + (k + 1) * T) +
            submoduleInProof_29 * (sz true + minAnalyticAt true * card submoduleInProof_38 + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + minAnalyticAt false * card submoduleInProof_38 + 3 * T) + submoduleInProof_29 * (nR + card X + minAnalyticAt true * card submoduleInProof_38 + 3 * T)⟩
      (submoduleInProof_98 (T := T) (J := Q) f) (both (submoduleInProof_93 (J := Q ⊕ Fin submoduleInProof_29) (submoduleSubmonoidEnd := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (submoduleInProof_98 (J := Q × Fin (minAnalyticAt false) ⊕ Fin submoduleInProof_29 × Fin (minAnalyticAt true)) E)) := by
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left submoduleInProof_29 hR
  have cbImpl : card (zMod T × Fin submoduleInProof_29) = submoduleInProof_29 * 2 ^ T := by simp [mul_comm]
  have hW : submoduleInProof_29 ≤ 2 ^ T := by
    have : 0 < T ^ 5 := Nat.pow_pos (by omega)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  refine ⟨elimInProof_2 Q (Fin submoduleInProof_29) R X (Fin T ⊕ Fin T) (Fin (minAnalyticAt false)) (Fin (minAnalyticAt true)) submoduleInProof_38, inferInstance,
    submoduleMembership_2 (encodeBound_2 finSumFinEquiv) lab P.σ σ₁ R₀ R₁, matrixAckMembership e, ?_,
    (cardSubmoduleMembership hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl fun _ _ => rfl,
    fun z => ⟨by simpa using (submoduleMembershipLab s₀ s₁ z).filterLeB, (submoduleMembershipLab s₀ s₁ z).epImpl⟩, elimInr_40 e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T), Nat.mul_le_mul_left submoduleInProof_29 (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      have : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left k this]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c, 2 * k * (T + 1) ^ 2 = d,
      minAnalyticAt false * card submoduleInProof_38 = u, minAnalyticAt true * card submoduleInProof_38 = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm submoduleInProof_29, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := zMod T × Q) (by simpa [mul_comm] using h1)
      (fun (_ : zMod T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => SignTypeExactsCondition.ackMembership.epImpl) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [submoduleInProof_98, Fintype.prod_prod_type]
    · rw [labGt_5 hV.1 (cbImpl ▸ h2) (injectiveEncodeBound _ ?_) e h0 (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      · simp
      · rw [cbImpl, pow_add]
        exact Nat.mul_le_mul_right _ hW

end
end ArithmeticProofFramework.DyadicCycleBound
