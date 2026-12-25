module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.Deduction
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.FibreNofun
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ImpIntermediateField
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ToFunInl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.Index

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

variable {ι κ κ' : Type} {T : ℕ}

structure AddBoxData where
  epImpl : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add AddBoxData := ⟨fun p q => ⟨p.epImpl + q.epImpl, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def AddBoxData.Le (p q : AddBoxData) : Prop := p.epImpl ≤ q.epImpl ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def algebraicIndependentAlgebraic {S : Type} (z : zMod T → ι → F) (a b : zMod T → S → F) : zMod T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (frameInProof : Frame) (h i : ℕ) (p : AddBoxData) [Fintype ι] (f : (zMod T → ι → F) → submoduleInProof_3) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (zMod T → ι ⊕ Bool × S → F) → submoduleInProof_3), card S ≤ p.S ∧ ArgCondition p.s p.α B ∧
    (∀ x, idealEqLog frameInProof.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ CoeffSupportCondition 0 (i + p.epImpl) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + frameInProof.s ≤ h →
      SubmoduleSpanCondition_3 frameInProof h i p.epImpl c (fun z (a b : zMod T → S → F) => f z * adjoinEqTop (a = b)) fun z a b => B (algebraicIndependentAlgebraic z a b)

def SubmoduleCardCondition_4 (s α a : ℕ) (f : (zMod T → ι → F) → submoduleInProof_3) (g : (zMod T → κ → F) → submoduleInProof_3) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (zMod T → ι ⊕ A → F) → submoduleInProof_3) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    @ArgCondition Val.aevalEqZero_2 _ _ s α L ∧ (∀ x, SignTypeExactsCondition (L x)) ∧ (∀ k, CompCondition (r · k)) ∧
    ∀ x, f x = ∑ u : zMod T → A → F, L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def submoduleInProof_87 {Q J submoduleSubmonoidEnd Kv : Type} [Fintype Q] (x : zMod T → Q × J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : submoduleInProof_3 :=
  ∏ g, ∏ q, PrImpl fun p => x g (q, p)
def submoduleInProof_148 {Q J submoduleSubmonoidEnd Kv : Type} [Fintype Q] (x : zMod T → Q × J × (submoduleSubmonoidEnd ⊕ Kv) → F) : submoduleInProof_3 :=
  ∏ g, ∏ q, DeductionImpl fun p => x g (q, p)
def submoduleInProof_93 {J submoduleSubmonoidEnd Kv : Type} (x : zMod T → J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : submoduleInProof_3 :=
  PrImpl (J := zMod T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (zMod T → ι → F) → submoduleInProof_3) (g : (zMod T → κ → F) → submoduleInProof_3) (x : zMod T → ι ⊕ κ → F) : submoduleInProof_3 :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (frameInProof : Frame) (T h i : ℕ) (p : AddBoxData)
def HFCondition (W N τ v : ℕ) : Prop := ∀ (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card submoduleSubmonoidEnd ≤ τ → card Kv ≤ v → Box frameInProof h i p (submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
def CardBoxCondition (W N b : ℕ) : Prop := ∀ (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card submoduleSubmonoidEnd + card Kv ≤ b → Box frameInProof h i p (submoduleInProof_148 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
def XB (N τ v : ℕ) : Prop := ∀ (J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
  card J ≤ N → card submoduleSubmonoidEnd ≤ τ → card Kv ≤ v → Box frameInProof h i p (submoduleInProof_93 (T := T) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
end

def FrameFlatCondition (V : Val) (frameInProof : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  frameInProof.Flat i₀ i₁ h ∧ frameInProof.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧ ∃ C₀ C₀' β φ, ValCondition_2 (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.SrcCompatAevalIffTgtData j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ frameInProof.D

section
variable {s s' α α' a a' : ℕ} {f : (zMod T → ι → F) → submoduleInProof_3} {g : (zMod T → κ → F) → submoduleInProof_3} {k : (zMod T → κ' → F) → submoduleInProof_3}
lemma SubmoduleCardCondition_4.mono (H : SubmoduleCardCondition_4 s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') : SubmoduleCardCondition_4 s' α' a' f g :=
  let ⟨A, _, L, r, hA, hL, H⟩ := H
  ⟨A, _, L, r, hA.trans h3, @StarCastGtCondition.mono Val.aevalEqZero_2 _ _ _ _ _ _ _ _ _ hL h1 h2 fun _ _ => rfl, H⟩
lemma SubmoduleCardCondition_4.trans (H : SubmoduleCardCondition_4 s α a f g) (H' : SubmoduleCardCondition_4 s' α' a' g k) : SubmoduleCardCondition_4 (s + s') (α + α') (a + a') f k := by
  let := Val.aevalEqZero_2
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  let ρ : ι ⊕ A → ι ⊕ (A ⊕ A') := Sum.map id .inl
  let φ (x : ι ⊕ (A ⊕ A') → F) : κ ⊕ A' → F := Sum.elim (r (x ∘ ρ)) fun j => x (.inr (.inr j))
  have hφ : ∀ j, CompCondition (φ · j) := by
    rintro (j | j)
    exacts [(hr j).supportEqAlgebraMap ρ, .existsArithmeticAbelianHeights _]
  have hElimIdentity_5 (x : ι → F) (u : A → F) (u' : A' → F) : Sum.elim x (Sum.elim u u') ∘ ρ = Sum.elim x u := by
    ext (j | j) <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => x g ∘ ρ) * L' fun g => φ (x g), fun x => r' (φ x),
    by rw [Fintype.card_sum]; omega, (hL.supportEqAlgebraMap ρ).mul (hL'.comp φ hφ), fun x => (hs _).mul (hs' _),
    fun j => valGt_2 (hr' j) hφ, fun x => ?_⟩
  simp only [e, e', elimGt_4, mul_sum, mul_assoc, φ, hElimIdentity_5, Sum.elim_inr]
lemma SubmoduleCardCondition_4.comp (r : (ι → F) → κ → F) (hr : ∀ j, CompCondition (r · j)) : SubmoduleCardCondition_4 0 0 0 (fun x => g fun h => r (x h)) g := by
  let := Val.aevalEqZero_2
  refine ⟨Empty, inferInstance, fun _ => 1, fun x => r fun j => x (.inl j), by simp,
    (StarCastGtCondition.detLog oneGt).mono le_rfl le_rfl fun _ _ => prod_const_one, fun _ => .ackMembership, fun j => (hr j).supportEqAlgebraMap _, fun x => ?_⟩
  simp
variable [V : Val] [Fintype ι] [Fintype κ] {frameInProof : Frame} {h i i₁ : ℕ} {p q : AddBoxData}
private lemma Box.boxFrame_2 (H : Box frameInProof h i p f) (e : p.Le q) (he : q.epImpl = p.epImpl) : Box frameInProof h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, e3Impl, e4⟩ := e
  have := Nat.mul_le_mul_right (2 ^ T) e1
  rw [Box, he]
  exact ⟨S, _, B, hS.trans e4, hB.mono e2 e3Impl fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_le_pow_right₀ one_le_two this), (hn x).2⟩, fun c hc => hR c (by omega)⟩
lemma Box.mono (H : Box frameInProof h i p f) (e : p.Le q) (hF : frameInProof.Flat i (i + q.epImpl) h) : Box frameInProof h i q f := by
  refine Box.boxFrame_2 (p := { p with epImpl := q.epImpl }) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e.1
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by simp only; omega)⟩, fun c hc => ?_⟩
  simp only [hk]
  exact (hR c hc).trans (.sumSmallGt (hF.intermediateFieldGt (by omega) (by omega) (by omega)) fun _ _ _ => (hn _).2)
lemma Box.congr {f'} (H : Box frameInProof h i p f) (e : ∀ x, f' x = f x) : Box frameInProof h i p f' := by rwa [funext e]
lemma Box.subringLinearMap (H : @ArgCondition Val.aevalEqZero_2 _ _ s α f) (hf : ∀ x, SignTypeExactsCondition (f x)) : Box frameInProof h i ⟨0, 0, s, α, 0⟩ f :=
  ⟨Empty, inferInstance, fun x => f fun g j => x g (.inl j), by simp, (StarCastGtCondition.liftVal H).supportEqAlgebraMap _,
    fun x => ⟨by simpa using (hf _).filterLeB, (hf _).epImpl⟩, fun c _ =>
      (SubmoduleSpanCondition_3.reflImpl _).congr (fun _ _ _ => rfl) fun z a b => by simp [algebraicIndependentAlgebraic, Subsingleton.elim a b]⟩

section
variable {S S' : Type}
private def inlInProof_37 : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma inlIdentity_74 (z : zMod T → ι → F) (a b : zMod T → S ⊕ S' → F) (g : zMod T) :
    algebraicIndependentAlgebraic z a b g ∘ inlInProof_37 = algebraicIndependentAlgebraic z (toFunInl_2 _ S S' a).1 (toFunInl_2 _ S S' b).1 g := by
  ext (j | ⟨_ | _, s⟩) <;> rfl
omit V in
private lemma elimIdentity_78 (w : zMod T → κ → F) (z : zMod T → ι → F) (a b : zMod T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => algebraicIndependentAlgebraic z a b g (.inr (p.1, .inr p.2))) =
      algebraicIndependentAlgebraic w (toFunInl_2 _ S S' a).2 (toFunInl_2 _ S S' b).2 := by
  ext g (j | ⟨_ | _, s⟩) <;> rfl
end

lemma Box.primesENNRealLeX {S A : Type} [Fintype S] [Fintype A] {e m : ℕ} (L : (zMod T → (ι ⊕ Bool × S) ⊕ A → F) → submoduleInProof_3)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, CompCondition (r · j)) (hL : ArgCondition s α L)
    (hn : ∀ x, idealEqLog frameInProof.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ CoeffSupportCondition 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + frameInProof.s ≤ h → SubmoduleSpanCondition_3 frameInProof h i e c (fun z (a b : zMod T → S → F) => f z * adjoinEqTop (a = b))
      fun z a b => ∑ u : zMod T → A → F, L (fun g => Sum.elim (algebraicIndependentAlgebraic z a b g) (u g)) *
        g fun h => r (Sum.elim (algebraicIndependentAlgebraic z a b h) (u h))) (H' : Box frameInProof h (i + e) p g) :
    Box frameInProof h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS, hB, hNatDegreeLeN_3, hR⟩ := H'
  let ρ : (ι ⊕ Bool × S) ⊕ A → (ι ⊕ Bool × (S ⊕ S')) ⊕ A := Sum.map inlInProof_37 id
  let φ (x : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F) : κ ⊕ Bool × S' → F :=
    Sum.elim (r (x ∘ ρ)) fun p => x (.inl (.inr (p.1, .inr p.2)))
  have hφ : ∀ j, CompCondition (φ · j) := by
    rintro (j | j)
    exacts [(hr j).supportEqAlgebraMap ρ, .existsArithmeticAbelianHeights _]
  have hElimIdentity_5 (x : ι ⊕ Bool × (S ⊕ S') → F) (u : A → F) : Sum.elim x u ∘ ρ = Sum.elim (x ∘ inlInProof_37) u := by
    ext (j | j) <;> rfl
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : zMod T → A → F,
    L (fun g => Sum.elim (x g) (u g) ∘ ρ) * B fun g => φ (Sum.elim (x g) (u g)), ?_, ?_, fun x => ⟨?_, ?_⟩,
    fun c hc => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hS _
  · refine ((hL.supportEqAlgebraMap ρ).mul (hB.comp φ hφ)).mprInProof.mono (le_of_eq ?_) le_rfl fun _ _ => rfl
    change _ = s + card A + p.s
    omega
  · refine (sumBound_2 _ _).trans ((sumLeCard_8 (m := m + p.cm) fun u => ?_).trans (le_of_eq ?_))
    · rw [add_mul]
      exact mulLePow_9 (hn _).1 (hNatDegreeLeN_3 _).1
    · rw [add_right_comm]
      rfl
  · change CoeffSupportCondition 0 (i + (e + p.epImpl)) _
    rw [← add_assoc]
    exact CoeffSupportCondition.mprInProof fun u _ => ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hNatDegreeLeN_3 _).2
  change c + (m + card A + p.cm) * 2 ^ T + frameInProof.s ≤ h at hc
  rw [add_mul] at hc
  have first := ((H c (by rw [add_mul] at hc; omega)).mvPolynomialIdentity_6 (zMod T → S' → F)).frameGt (toFunInl_2 _ S S')
  have second := ((hR (c + (m + card A) * 2 ^ T) (by omega)).comapAlgebraMap
    (fun z (a b : zMod T → S → F) (u : zMod T → A → F) => L fun g => Sum.elim (algebraicIndependentAlgebraic z a b g) (u g))
    (fun z a b u g => r (Sum.elim (algebraicIndependentAlgebraic z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sumLeCard_8 fun _ => (hn _).1).frameGt (toFunInl_2 _ S S')
  refine (first.trans (second.congr (fun z a b => ?_) fun _ _ _ => rfl)).congr (fun z a b => ?_) fun z a b => ?_
  · simp only [sum_mul, mul_assoc]
  · rw [submoduleIdentity_58, mul_assoc]
  · simp only [φ, hElimIdentity_5, inlIdentity_74, Sum.elim_inl, elimIdentity_78]
lemma Box.use (H : SubmoduleCardCondition_4 s α a f g) (H' : Box frameInProof h i p g) : Box frameInProof h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  let ρ : ι ⊕ A → (ι ⊕ Bool × Empty) ⊕ A := Sum.map .inl id
  have hElimIdentity_5 (z : zMod T → ι → F) (a b : zMod T → Empty → F) (g : zMod T) (u : A → F) :
      Sum.elim (algebraicIndependentAlgebraic z a b g) u ∘ ρ = Sum.elim (z g) u := by
    ext (j | j) <;> rfl
  refine (Box.primesENNRealLeX (e := 0) (m := 0) (fun x => L fun g => x g ∘ ρ) (fun x => r (x ∘ ρ))
    (fun j => (hr j).supportEqAlgebraMap ρ) ((StarCastGtCondition.liftVal hL).supportEqAlgebraMap ρ)
    (fun x => ⟨by simpa using (hs _).filterLeB, (hs _).epImpl⟩)
    (fun c _ => (SubmoduleSpanCondition_3.reflImpl _).congr (fun _ _ _ => rfl) fun z a b => ?_) H').boxFrame_2 ?_ (add_comm _ _)
  · simp only [hElimIdentity_5, e z, Subsingleton.elim a b, oneIdentity_4, mul_one]
  · change 0 + p.epImpl ≤ p.epImpl + 0 ∧ 0 + card A + p.cm ≤ p.cm + a ∧ s + card A + p.s ≤ p.s + (s + a) ∧
      α + p.α ≤ p.α + α ∧ card Empty + p.S ≤ p.S + 0
    rw [Fintype.card_empty]
    omega
lemma Box.both (H : Box frameInProof h i p f) (H' : Box frameInProof h (i + p.epImpl) q g) (hf : ∀ x, SignTypeExactsCondition (f x)) (hg : ∀ x, SignTypeExactsCondition (g x))
    (hF : frameInProof.Flat i (i + (p.epImpl + q.epImpl)) h) : Box frameInProof h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  let ρ : ι ⊕ Bool × S → ((ι ⊕ κ) ⊕ Bool × S) ⊕ Empty := fun j => .inl (j.map .inl id)
  have hElimIdentity_5 (z : zMod T → ι ⊕ κ → F) (a b : zMod T → S → F) (u : zMod T → Empty → F) :
      (fun g j => Sum.elim (algebraicIndependentAlgebraic z a b g) (u g) (ρ j)) = algebraicIndependentAlgebraic (fun g j => z g (.inl j)) a b := by
    ext g (j | j) <;> rfl
  refine (Box.primesENNRealLeX (A := Empty) (fun x => B fun g j => x g (ρ j)) (fun x j => x (.inl (.inl (.inr j))))
    (fun j => .existsArithmeticAbelianHeights _) (hB.supportEqAlgebraMap ρ) (fun x => hn _) (fun c hc => ((hR c hc).iccBound (fun z g j => z g (.inl j))
      fun z => hg fun g j => z g (.inr j)).congr (fun z a b => ?_) fun z a b => ?_) H').boxFrame_2 ?_ rfl
  · exact mul_right_comm _ _ _
  · simp only [hElimIdentity_5, Fintype.sum_unique]
    rfl
  · change p.epImpl + q.epImpl ≤ p.epImpl + q.epImpl ∧ p.cm + card Empty + q.cm ≤ p.cm + q.cm ∧
      p.s + card Empty + q.s ≤ p.s + q.s ∧ p.α + q.α ≤ p.α + q.α ∧ card S + q.S ≤ p.S + q.S
    rw [Fintype.card_empty]
    omega
lemma Box.mvPolynomialIdentity_6 (H : Box frameInProof h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (zMod T → ι ⊕ Bool × S → F) → submoduleInProof_3, ArgCondition (p.s + card S) p.α B ∧
    (∀ x, idealEqLog frameInProof.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ CoeffSupportCondition 0 (i + p.epImpl) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + frameInProof.s ≤ h →
      SubmoduleSpanCondition_3 frameInProof h i p.epImpl c (fun z (a b : zMod T → S → F) => f z * adjoinEqTop (a = b)) fun z a b => B (algebraicIndependentAlgebraic z a b) := by
  obtain ⟨S₀, _, B, hCardIdentity_4, hB, hn, hR⟩ := H
  obtain ⟨emb⟩ : Nonempty (S₀ ↪ S) := Function.Embedding.nonempty_of_card_le (hCardIdentity_4.trans hS)
  let R := {s // s ∉ Set.range emb}
  let e : S₀ ⊕ R ≃ S := (Equiv.sumCongr emb.toEquivRange (.refl R)).trans (.sumCompl _)
  let ρ : ι ⊕ Bool × S₀ → ι ⊕ Bool × S := Sum.map id (Prod.map id fun s => e (.inl s))
  let E : (zMod T → S → F) ≃ (zMod T → S₀ → F) × (zMod T → R → F) :=
    (Equiv.piCongrRight fun _ => e.symm.arrowCongr (.refl F)).trans (toFunInl_2 _ S₀ R)
  have hElimIdentity_5 (z : zMod T → ι → F) (a b : zMod T → S → F) :
      (fun g j => algebraicIndependentAlgebraic z a b g (ρ j)) = algebraicIndependentAlgebraic z (E a).1 (E b).1 := by
    ext g (j | ⟨_ | _, s⟩) <;> rfl
  refine ⟨fun x => B (fun g j => x g (ρ j)) * adjoinEqTop ((fun g (s : R) => x g (.inr (false, e (.inr s)))) =
    fun g s => x g (.inr (true, e (.inr s)))), ?_, fun x => ⟨?_, (hn _).2.mul (SignTypeExactsCondition.adjoinEqTop _).epImpl⟩, fun c hc => ?_⟩
  · exact ((hB.supportEqAlgebraMap ρ).mul (cardInProof_62 _ _)).mono (Nat.add_le_add_left (Fintype.card_subtype_le _) _) le_rfl
      fun _ _ => rfl
  · exact mulLePow_9 (m := 0) (hn _).1 (by simpa using oneBound_3 _)
  · refine (((hR c hc).mvPolynomialIdentity_6 (zMod T → R → F)).frameGt E).congr (fun z a b => ?_) fun z a b => ?_
    · rw [mul_assoc, mulIdentity_11, ← Prod.ext_iff, E.apply_eq_iff_eq]
    · simp only [hElimIdentity_5]
      rfl
end

end
end ArithmeticProofFramework.DyadicCycleBound
