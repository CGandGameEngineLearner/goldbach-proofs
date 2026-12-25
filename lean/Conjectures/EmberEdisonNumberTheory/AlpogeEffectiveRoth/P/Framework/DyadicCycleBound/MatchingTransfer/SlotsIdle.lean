module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev submoduleInProof_75 (R : Type) (w : ℕ) := R ⊕ R × Fin w
abbrev submoduleInProof_25 (R : Type) := Bool ⊕ Bool × Option R
abbrev submoduleInProof_49 (R : Type) (τ : ℕ) := Option (Bool × Option R) ⊕ Fin τ
abbrev BtImpl (R : Type) (τ w : ℕ) := (Bool ⊕ submoduleInProof_49 R τ) ⊕ Fin w
abbrev submoduleInProof_23 (τ : ℕ) (L : Type) := Option (Bool × Fin τ) ⊕ Bool × L
abbrev submoduleInProof_66 (R : Type) (k w : ℕ) (L : Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × submoduleInProof_75 R w

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (submoduleInProof_75 R w ⊕ Bool × L → F) → submoduleInProof_3)

def toLinearMapToAddMonoidHom (u : Bool × Fin 3 × Fin k → F) (b i) := normedFieldEqNorm fun j => u (b, i, j)
def cbImpl (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (adjoinEqTop (toLinearMapToAddMonoidHom u false 0 < e)) fun p => adjoinEqTop (cond p.2 (toLinearMapToAddMonoidHom u false 1 < toLinearMapToAddMonoidHom u p.1 2) (toLinearMapToAddMonoidHom u p.1 2 < toLinearMapToAddMonoidHom u false 1)))
def extendCond (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def evalEqUniv (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × submoduleInProof_75 R w → F)
    (g : Option (Bool × Bool) → F) : submoduleInProof_25 R → BtImpl R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (adjoinEqTop b)) (Sum.elim (adjoinEqTop <| none = ·) fun i => c (b, i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g (p.1, true)))
      (Sum.elim (adjoinEqTop <| some p = ·) (extendCond e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def existsNumberFieldMvPolynomial (g g' : F) (m : submoduleInProof_75 R w → F) (x : Bool × L → F) : submoduleInProof_3 :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else adjoinEqTop (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def SubmoduleCondition_50 (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : submoduleInProof_25 R × BtImpl R τ w → F) (u : Bool × Fin 3 × Fin k → F)
    (m : Bool × submoduleInProof_75 R w → F) : Prop :=
  (∀ p, y p = evalEqUniv e₁ e₂ e₃ c u m (cbImpl e u) p.1 p.2) ∧ ComplIsComplStepRevData e (toLinearMapToAddMonoidHom u true) (toLinearMapToAddMonoidHom u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def existsIdealMvPolynomial (e : ℕ) (x : submoduleInProof_23 τ L ⊕ submoduleInProof_25 R × BtImpl R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × submoduleInProof_75 R w → F) : submoduleInProof_3 :=
  adjoinEqTop (SubmoduleCondition_50 e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, existsNumberFieldMvPolynomial A (cbImpl e u (s, true)) (cbImpl e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def argInProof_2 (e : ℕ) (x : submoduleInProof_23 τ L ⊕ submoduleInProof_25 R × BtImpl R τ w → F) : submoduleInProof_3 := ∑ u, ∑ v, ∑ m, existsIdealMvPolynomial e₁ e₂ e₃ A e x u v m

lemma submoduleGt_73 {ι : Type} [Nonempty ι] (hA : ∀ b, submoduleInProof_14 s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → submoduleInProof_75 R w → F}
    {x : (ι → F) → Bool × L → F} (hg : CompCondition g) (hg' : CompCondition g') (hm : ∀ j, CompCondition (m · j)) (hx : ∀ j, CompCondition (x · j)) :
    submoduleInProof_14 (10 * s + 10 * (10 * s + 10 * (card (submoduleInProof_75 R w) + card L))) fun z => existsNumberFieldMvPolynomial A (g z) (g' z) (m z) (x z) := by
  have host : ∀ b, submoduleInProof_14 s fun z => A b (Sum.elim (m z) (x z)) := fun b =>
    (hA b).comp (by rintro (j | j); exacts [hm j, hx j])
  exact submoduleIdentity_8 hg (host _) (submoduleIdentity_8 hg' (host _) (submoduleGt_3 (submoduleGt_8 hm fun _ => .const 0)
    (submoduleGt_8 (fun i => hx (false, i)) fun i => hx (true, i))))

lemma cardInProof_89 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    submoduleInProof_4 (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => cbImpl e fun p => x (r p) := by
  let _ := Val.aevalEqZero_2
  have lt : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} o, (∀ i, CompCondition (a · i)) → (∀ i, CompCondition (b · i)) →
      submoduleInProof_14 (5 * k + 1) fun x => adjoinEqTop (x o = adjoinEqTop (normedFieldEqNorm (a x) < normedFieldEqNorm (b x))) := fun o a b =>
    submoduleInProof_40 (submoduleSubmoduleGt_5.submoduleGt_7 k a b (.const 0) (.existsArithmeticAbelianHeights o)) fun x => by simp [iffAIdentity]
  have lieSubalgebraLieSpan : ∀ b i j, CompCondition fun x : ι ⊕ Option (Bool × Bool) → F => x (.inl (r (b, i, j))) := fun _ _ _ => .existsArithmeticAbelianHeights _
  refine submoduleInProof_40 (submoduleGt ?_) fun x => propextExactsEq funext_iff
  rintro (_ | ⟨s, _ | _⟩)
  exacts [submoduleInProof_40 (lt (b := fun _ => valuationLeOne k e) _ (lieSubalgebraLieSpan false 0) fun _ => .const _) fun x => by rw [kIdentity he]; rfl,
    lt _ (lieSubalgebraLieSpan s 2) (lieSubalgebraLieSpan false 1), lt _ (lieSubalgebraLieSpan false 1) (lieSubalgebraLieSpan s 2)]

lemma powIdentityGt {ι : Type} (rc : Option (Bool × Fin τ) → ι) (powIdentity_6 : Bool × Fin 3 × Fin k → ι) (zMod_10 : Bool × submoduleInProof_75 R w → ι)
    (coeffIffRange : Option (Bool × Bool) → ι) (o : ι) (p : submoduleInProof_25 R × BtImpl R τ w) : submoduleInProof_14 128 fun x : ι → F => adjoinEqTop (x o =
      evalEqUniv e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (powIdentity_6 i)) (fun i => x (zMod_10 i)) (fun i => x (coeffIffRange i)) p.1 p.2) := by
  have : Nonempty ι := ⟨o⟩
  have c0 : CompCondition fun _ : ι → F => (0 : F) := .const _
  have v : ∀ {f : _ → F}, CompCondition f → submoduleInProof_14 128 fun x => adjoinEqTop (x o = f x) := fun h =>
    submoduleGt_10 (.existsArithmeticAbelianHeights o) h c0 c0 fun a b _ _ => a = b
  obtain ⟨b | ⟨s, t⟩, ((_ | _) | i | i) | i⟩ := p
  · exact v (.const _)
  · exact v (.existsArithmeticAbelianHeights _)
  · exact v (.const _)
  · exact v (.existsArithmeticAbelianHeights _)
  · exact v (extendGt e₂ (fun p => powIdentity_6 (b, p)) i)
  · exact v (.existsArithmeticAbelianHeights _)
  · exact submoduleGt_10 (.existsArithmeticAbelianHeights _) (.existsArithmeticAbelianHeights _) (.existsArithmeticAbelianHeights _) (by cases t; exacts [.const _, .existsArithmeticAbelianHeights _]) fun a b c e => a = (b + c) * e
  · exact v (.const _)
  · exact submoduleGt_10 (.existsArithmeticAbelianHeights _) (.existsArithmeticAbelianHeights _) (extendGt e₁ (fun q => powIdentity_6 (false, cond q.1 1 0, q.2)) i)
      (extendGt e₁ (fun q => powIdentity_6 (cond q.1 (s, 2, q.2) (false, 0, q.2))) i) fun a b c e => a = if b = 1 then c else e
  · exact v (by cases t; exacts [extendGt e₃ (fun j => zMod_10 (s, .inl j)) i, .existsArithmeticAbelianHeights _])

lemma submoduleEqPowIdentity {ι : Type} {e : ℕ} (he : e < 2 ^ k) (powIdentity_6 : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → submoduleInProof_3, submoduleInProof_14 (200 * k + 100) Φ ∧ ∀ x, x g = adjoinEqTop (toLinearMapToAddMonoidHom (fun i => x (powIdentity_6 i)) false 0 < e) →
      Φ x = adjoinEqTop (ComplIsComplStepRevData e (toLinearMapToAddMonoidHom (fun i => x (powIdentity_6 i)) true) (toLinearMapToAddMonoidHom (fun i => x (powIdentity_6 i)) false)) := by
  have : Nonempty ι := ⟨g⟩
  have c0 : CompCondition fun _ : ι → F => (0 : F) := .const _
  have lieSubalgebraLieSpan : ∀ b i j, CompCondition fun x : ι → F => x (powIdentity_6 (b, i, j)) := fun _ _ _ => .existsArithmeticAbelianHeights _
  refine ⟨_, submoduleInProof_27 ((submoduleGt_8 (lieSubalgebraLieSpan false 0) (lieSubalgebraLieSpan true 0)).mul (submoduleIdentity_8 (.existsArithmeticAbelianHeights g)
    (submoduleGt_3 (submoduleGtAdd k (lieSubalgebraLieSpan true 1) (fun _ => c0) (lieSubalgebraLieSpan false 1) (.const 1))
      (submoduleGtAdd k (lieSubalgebraLieSpan false 2) (fun _ => c0) (lieSubalgebraLieSpan true 2) (.const 1)))
    (submoduleGt_3 (submoduleGt_8 (lieSubalgebraLieSpan false 0) fun i => .const (valuationLeOne k e i))
      (submoduleGt_3 (submoduleGt_8 (lieSubalgebraLieSpan false 1) fun _ => c0) (submoduleGt_8 (lieSubalgebraLieSpan true 2) fun _ => c0))))) (by simp; omega), fun x hx => ?_⟩
  have z : normedFieldEqNorm (fun _ : Fin k => (0 : F)) = 0 := by simp [Comp.sumIdentity]
  rw [submoduleInProof_163, mulIdentity_11, hx]
  refine propextExactsEq ?_
  simp only [← injectiveInProof.eq_iff, z, kIdentity he, ComplIsComplStepRevData, toLinearMapToAddMonoidHom, pIff, ZMod.val_one]
  omega

lemma submoduleCard_5 (hA : ∀ b, submoduleInProof_14 s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    submoduleInProof_14 (1000 * (s + card (submoduleInProof_25 R × BtImpl R τ w) + card (submoduleInProof_66 R k w L) + 1)) (argInProof_2 e₁ e₂ e₃ A e) := by
  let ι := (submoduleInProof_23 τ L ⊕ submoduleInProof_25 R × BtImpl R τ w) ⊕ submoduleInProof_66 R k w L
  let κ := ι ⊕ Option (Bool × Bool)
  let powIdentity_6 : Bool × Fin 3 × Fin k → κ := fun p => .inl (.inr (.inl p))
  obtain ⟨Φ, h1, h2⟩ := submoduleEqPowIdentity he powIdentity_6 (.inr none)
  have slots := submoduleGt fun p => powIdentityGt e₁ e₂ e₃ (ι := κ) (fun i => .inl (.inl (.inl (.inl i)))) powIdentity_6
    (fun p => .inl (.inr (.inr (.inr p)))) .inr (.inl (.inl (.inr p))) p
  have idle := submoduleGt fun p : Fin 3 × Fin k => submoduleGt_2 (ι := κ) (.existsArithmeticAbelianHeights (.inl (.inl (.inl (.inl none)))))
    (.existsArithmeticAbelianHeights (powIdentity_6 (true, p))) (.existsArithmeticAbelianHeights (powIdentity_6 (false, p))) fun a b c => a ≠ 1 → b = c
  have filterInProof_2 := submoduleGtProd fun s : Bool => submoduleGt_73 A (ι := κ) hA (.existsArithmeticAbelianHeights (.inr (some (s, true))))
    (.existsArithmeticAbelianHeights (.inr (some (s, false)))) (m := fun x j => x (.inl (.inr (.inr (.inr (s, j)))))) (fun _ => .existsArithmeticAbelianHeights _)
    (x := fun x p => if p.1 = s then x (.inl (.inl (.inl (.inr p)))) else x (.inl (.inr (.inr (.inl p.2)))))
    fun p => by split_ifs <;> exact .existsArithmeticAbelianHeights _
  refine submoduleInProof_27 (submoduleInProof_40 (submoduleCard ((cardInProof_89 he fun p => (.inr (.inl p) : ι)).use
    (((slots.mul h1).mul idle).mul filterInProof_2))) fun x => ?_) (by simp; omega)
  simp only [inlEqSum, argInProof_2, existsIdealMvPolynomial]
  refine sum_congr rfl fun u _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [h2 _ rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, powIdentity_6, mulIdentity_11, SubmoduleCondition_50, and_assoc, forall_comm (β := _ ≠ _)]

variable {D i : ℕ}
lemma addLePow_59 (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    CoeffSupportCondition i (i + 1) (existsNumberFieldMvPolynomial A g g' m x) ∧ idealEqLog D (existsNumberFieldMvPolynomial A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold existsNumberFieldMvPolynomial
  split_ifs
  exacts [hA .., hA .., ⟨(SignTypeExactsCondition.adjoinEqTop _).epImpl, (oneBound_3 _).trans (one_le_pow₀ one_le_two)⟩]

lemma sumLeCard_23 {B : Type} [Fintype B] {f : (B → F) → submoduleInProof_3} {n : ℕ} (h : ∀ b, idealEqLog D (f b) ≤ 2 ^ n) :
    idealEqLog D (∑ b, f b) ≤ 2 ^ (card B + n) :=
  (sumBound_2 _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq (by simp [pow_add]))
lemma prodLeCard_2 {B : Type} [Fintype B] {f : B → submoduleInProof_3} {n : ℕ} (h : ∀ b, idealEqLog D (f b) ≤ 2 ^ n) :
    idealEqLog D (∏ b, f b) ≤ 2 ^ (card B * n) :=
  (prodBound _ _).trans ((prod_le_prod₀ (fun _ _ => valueNonneg _ _) fun b _ => h b).trans_eq
    (by rw [prod_const, card_univ, ← pow_mul, mul_comm]))
lemma mulBoundInProof_38 {p : Prop} {a : submoduleInProof_3} : idealEqLog D (adjoinEqTop p * a) ≤ idealEqLog D a :=
  mulLeCard.trans (mul_le_of_le_one_left (valueNonneg _ _) (oneBound_3 _))

lemma addLeCard_5 (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    CoeffSupportCondition i (i + 1) (argInProof_2 e₁ e₂ e₃ A e x) ∧ idealEqLog D (argInProof_2 e₁ e₂ e₃ A e x) ≤ 2 ^ (card (submoduleInProof_66 R k w L) + 4 * s) := by
  refine ⟨.mprInProof fun _ _ => .mprInProof fun _ _ => .mprInProof fun _ _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul
    (.inlMemInr fun _ _ => (addLePow_59 A hA ..).1), ?_⟩
  refine (sumLeCard_23 fun _ => sumLeCard_23 fun _ => sumLeCard_23 fun _ =>
    mulBoundInProof_38.trans (prodLeCard_2 fun _ => (addLePow_59 A hA ..).2)).trans_eq ?_
  congr 1
  simp only [Fintype.card_sum, Fintype.card_bool]
  omega

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
