module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ArgComp
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.ExistsLift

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
variable [Val]
def SubmoduleTagCondition : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → submoduleInProof_3) (b : (ι → F) → F), CompCondition b → submoduleInProof_14 s Φ →
  submoduleInProof_14 (10 * s) fun x => if b x = 1 then Φ x else 1
def TagCardCondition : Prop := ∀ (ι J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → submoduleSubmonoidEnd → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, CompCondition (tag · j k)) → (∀ j k, CompCondition (val · j k)) →
  submoduleInProof_14 (1000 * card J * (card submoduleSubmonoidEnd + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    adjoinEqTop (∀ j j', tag x j = tag x j' → val x j = val x j')
def TagCardCondition_2 : Prop := ∀ (ι J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] (σ T : ℕ) (ad : Fin T → ι)
  (tag : (ι → F) → J → submoduleSubmonoidEnd → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, CompCondition (tag · j k)) → (∀ j k, CompCondition (val · j k)) → ∃ Θ : (zMod T → ι → F) → submoduleInProof_3,
  subalgebraInProof_7 (1000 * card J * (card submoduleSubmonoidEnd + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = adjoinEqTop (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def HeightOneSpectrumAsIdealCondition : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, CompCondition (act · j)) → (∀ j k, CompCondition (val · j k)) → (∀ j k, CompCondition (out · j k)) →
  submoduleInProof_14 (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    adjoinEqTop (∀ i : Fin n, out x i = submoduleGtAct (act x · = 1) (val x) i)
def CardSubmoduleCondition_2 : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (zMod T → D ⊕ P → F) → submoduleInProof_3),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧ subalgebraInProof_7 (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (zMod T × P → F) → submoduleInProof_3, SubmoduleValCondition (s * 2 ^ T) Φ → ∃ d : zMod T → D → F,
      ∀ x : zMod T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure MonoSubmoduleLocArgData : Prop where
  mono : ∀ {T ι s s'} {Θ : (zMod T → ι → F) → submoduleInProof_3}, subalgebraInProof_7 s Θ → s ≤ s' → subalgebraInProof_7 s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → submoduleInProof_3}, submoduleInProof_14 s Φ → subalgebraInProof_7 s fun x : zMod T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ carrierInProof : (zMod T → ι → F) → submoduleInProof_3}, subalgebraInProof_7 s Θ → subalgebraInProof_7 s' carrierInProof → subalgebraInProof_7 (s + s') fun x => Θ x * carrierInProof x
  add : ∀ {T ι s s'} {Θ carrierInProof : (zMod T → ι → F) → submoduleInProof_3}, subalgebraInProof_7 s Θ → subalgebraInProof_7 s' carrierInProof →
    subalgebraInProof_7 (10 * (s + s') + T + 1) fun x => Θ x + carrierInProof x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (zMod T → ι ⊕ B → F) → submoduleInProof_3}, subalgebraInProof_7 s Θ →
    subalgebraInProof_7 (card B + s) fun x => ∑ b : zMod T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (zMod T → ι → F) → submoduleInProof_3} {f : (κ → F) → ι → F}, subalgebraInProof_7 s Θ → (∀ i, CompCondition (f · i)) →
    subalgebraInProof_7 s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (zMod T → ι → F) → submoduleInProof_3}, subalgebraInProof_7 s Θ →
    submoduleInProof_14 (2 ^ T * s) fun x : zMod T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma oneGt : submoduleInProof_14 s fun _ : ι → F => 1 :=
  (submoduleInProof_14.prodMemCard (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 0) nofun).mono (by simp) fun _ => by simp

lemma submoduleIdentity_136 (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F) (f : (Fin n → F) → submoduleInProof_3),
    (∀ y, SignTypeExactsCondition (f y)) → (∀ i, CompCondition (a · i)) → CompCondition o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ submoduleInProof_14 s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf _ ho
    exact ⟨1, by simp, submoduleInProof_40 (submoduleInProof_14.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => (hf 0).computableGt_2 .ackMembership) fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    have v : ∀ t, CompCondition fun x : ι ⊕ F → F => x (.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
    have k := fun c : F => ih (fun x i => a (fun j => x (.inl j)) i.succ) _
      (fun y => f (Fin.cons c y)) (fun _ => hf _) (fun i => (ha _).supportEqAlgebraMap Sum.inl) (v c)
    obtain ⟨s0, h0, mvPolynomialInProof⟩ := k 0
    obtain ⟨s1, h1, k1Impl⟩ := k 1
    refine ⟨_, ?_, submoduleInProof_40 (submoduleCard ((submoduleGt fun c => submoduleGt_2 ((ha 0).supportEqAlgebraMap Sum.inl) (ho.supportEqAlgebraMap Sum.inl) (v c)
      fun p q r => r = if p = c then q else 0).mul (mvPolynomialInProof.mul k1Impl))) fun x => ?_⟩
    · simp; omega
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff]
      rw [show f (a x) = f (Fin.cons (a x 0) fun i => a x i.succ) from congrArg f (Fin.cons_self_tail _).symm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (a x 0) with c | c <;> simp [c]
theorem submoduleCard_4 (ι : Type) [Fintype ι] (Φ : (ι → F) → submoduleInProof_3) (hΦ : ∀ x, SignTypeExactsCondition (Φ x) := by submoduleInProof_697) :
    submoduleInProof_14 (8 * 2 ^ card ι) Φ := by
  obtain ⟨s, h, k⟩ := submoduleIdentity_136 (card ι) (ι := ι ⊕ Unit) (fun x i => x (.inl ((Fintype.equivFin ι).symm i)))
    (fun x => x (.inr ())) (fun y => Φ fun i => y (Fintype.equivFin ι i)) (fun _ => hΦ _) (fun _ => CompCondition.existsArithmeticAbelianHeights _)
    (CompCondition.existsArithmeticAbelianHeights _)
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleCard ((submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (.inr ())) (CompCondition.existsArithmeticAbelianHeights (.inr ())) (CompCondition.existsArithmeticAbelianHeights (.inr ()))
    fun u _ _ => u = 1).mul k)) (by simp; omega)) fun x => ?_
  simpa [funext_iff, Unique.forall_iff] using (sumIdentity_4 (1 : Unit → F) fun b => if b () = 1 then Φ x else 1).symm
private lemma submoduleGtRel_2 (arg : NumberFieldFinrankCondition_4 → ι) (rel : MatrixOverCondition) : submoduleInProof_14 1 fun x => rel.ev fun t => x (arg t) :=
  relGtElim.2 ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp, by simp,
    fun x => by simp⟩
private lemma submoduleEqRel_2 {b : (ι → F) → F} (hb : CompCondition b) (arg : Fin 3 → ι) (rel : (Fin 3 → F) → SignType) :
    submoduleInProof_14 8 fun x => if b x = 1 then (rel fun t => x (arg t) : SignType) else 1 := by
  have v : ∀ t, CompCondition fun x : ι ⊕ F → F => x (.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
  have w : ∀ t, CompCondition fun x : ι ⊕ F → F => x (.inl (arg t)) := fun t => CompCondition.existsArithmeticAbelianHeights _
  have k := fun c => submoduleInProof_14.val (v c) (w 1) (w 2) fun y p q => if y = 1 then (rel ![c, p, q] : SignType) else 1
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleCard ((submoduleGt fun c => submoduleGt_2 (w 0) (hb.supportEqAlgebraMap Sum.inl) (v c)
    fun p q r => r = if p = c then q else 0).mul ((k 0).mul (k 1)))) (by simp)) fun x => ?_
  have e : (fun t => x (arg t)) = ![x (arg 0), x (arg 1), x (arg 2)] := by
    ext t; fin_cases t <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, e]
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (x (arg 0)) with c | c <;> simp [c]
lemma submoduleEqRel {b : (ι → F) → F} (hb : CompCondition b) (arg : NumberFieldFinrankCondition_4 → ι) (rel : MatrixOverCondition) :
    submoduleInProof_14 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with rel | ⟨t, gate, lit⟩
  · exact submoduleEqRel_2 hb (fun t => arg (.inl t)) rel
  have v : CompCondition fun x : ι ⊕ Unit → F => x (.inr ()) := CompCondition.existsArithmeticAbelianHeights _
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleCard ((submoduleGt_2 (hb.supportEqAlgebraMap Sum.inl) (CompCondition.existsArithmeticAbelianHeights (.inl (arg (.inl 0)))) v
    fun p q r => r = if p = 1 then gate q else 0).mul
    (submoduleGtRel_2 (Sum.elim (fun _ => .inr ()) fun k => .inl (arg (.inr k))) (.inr (t, id, lit))))) (by simp)) fun x => ?_
  have e : ∀ (c : F) (G : F → submoduleInProof_3), ∑ u : Unit → F, adjoinEqTop (u () = c) * G (u ()) = G c := fun c G => by
    simpa [funext_iff, Unique.forall_iff] using sumIdentity_4 (fun _ : Unit => c) fun u => G (u ())
  refine Eq.trans ?_ (e (if b x = 1 then gate (x (arg (.inl 0))) else 0) fun u =>
    if u = 1 then mono (Val.var t) (Val.φ t fun k => lit k (x (arg (.inr k)))) else 1).symm
  by_cases h : b x = 1 <;> simp [h, MatrixOverCondition.ev]
theorem argRel : SubmoduleTagCondition := fun ι s Φ b hb h => by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := relGtElim.1 h
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleCard ((submoduleGtProd fun c => submoduleEqRel (hb.supportEqAlgebraMap Sum.inl) (arg c) (rel c)).mul
    (submoduleGt fun a : A => submoduleGt_2 (hb.supportEqAlgebraMap Sum.inl) (CompCondition.existsArithmeticAbelianHeights (.inr a)) (CompCondition.existsArithmeticAbelianHeights (.inr a))
      fun c p _ => c ≠ 1 → p = 0))) (by omega)) fun x => ?_
  by_cases hx : b x = 1
  · simp [hx, h3]
  · simpa [hx, funext_iff] using (sumIdentity_4 (K := submoduleInProof_3) (0 : A → F) fun _ => 1).symm

lemma elimGt_4 {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → submoduleInProof_3) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
    fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
    fun a => by congr 1; ext x (l | l) <;> rfl

variable {Θ carrierInProof : (zMod T → ι → F) → submoduleInProof_3}
lemma submoduleArg (h : subalgebraInProof_7 s Θ) (hs : s ≤ s') (e : ∀ x, carrierInProof x = Θ x) : subalgebraInProof_7 s' carrierInProof := by
  obtain ⟨A, C, a, c, d, f, g, i, j⟩ := h
  exact ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => (e x).trans (j x)⟩
lemma prodGt_3 {Ψ : (zMod T × ι → F) → submoduleInProof_3} (h : submoduleInProof_14 s Ψ) :
    subalgebraInProof_7 s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := relGtElim.1 h
  refine ⟨A, C, _, _, fun c t => (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a), rel,
    h1, h2, fun x => ?_⟩
  simp only [h3, ← sumIdentity_8]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
lemma elimGt_2 {B : Type} [Fintype B] {Θ : (zMod T → ι ⊕ B → F) → submoduleInProof_3} (h : subalgebraInProof_7 s Θ) :
    subalgebraInProof_7 (card B + s) fun x => ∑ b : zMod T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, elimGt_4]
  congr! with b _ u _ g _ c _ t
  rcases (arg c t).2 with (_ | _) | _ <;> rfl
lemma matrixIdentity_25 (h : subalgebraInProof_7 s Θ) (h' : subalgebraInProof_7 s' carrierInProof) : subalgebraInProof_7 (s + s') fun x => Θ x * carrierInProof x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', uniformBounds_27, k1Impl, k2Impl, k3⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance, Sum.elim
    (fun c t => ((arg c t).1, (arg c t).2.map id .inl)) fun c t => ((arg' c t).1, (arg' c t).2.map id .inr),
    Sum.elim rel uniformBounds_27, by simp; omega, by simp; omega, fun x => ?_⟩
  simp only [h3, k3, elimGt_4, sum_mul_sum, Fintype.prod_sum_type, prod_mul_distrib, Sum.elim_inl,
    Sum.elim_inr]
  congr! with b _ u _ g _ c _ t g _ c _ t
  · cases (arg c t).2 <;> rfl
  · cases (arg' c t).2 <;> rfl
lemma argRelGt {f : (κ → F) → ι → F} (h : subalgebraInProof_7 s Θ) (hf : ∀ i, CompCondition (f · i)) :
    subalgebraInProof_7 s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map r id),
    fun c => (rel c).intermediateFieldGt fun t => Sum.elim φ (fun _ => id) (arg c t).2, h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [MatrixOverCondition.evalIdentity_16]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  cases (arg c t).2
  exacts [e _ _, rfl]
lemma submoduleInProof_246 (h : subalgebraInProof_7 s Θ) : submoduleInProof_14 (2 ^ T * s) fun x : zMod T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine relGtElim.2 ⟨zMod T × A, zMod T × C, inferInstance, inferInstance, fun c t =>
    (arg c.2 t).2.map (c.1 + (arg c.2 t).1, ·) (c.1 + (arg c.2 t).1, ·), fun c => rel c.2,
    by simpa using h1, by simpa using h2, fun x => ?_⟩
  rw [h3, ← (Equiv.curry _ _ F).sum_comp]
  simp only [Fintype.prod_prod_type]
  congr! with u _ g _ c _ t
  cases (arg c t).2 <;> rfl
lemma existsSubmodule_19 (h : subalgebraInProof_7 s Θ) (b : ι) (v : F) : ∃ carrierInProof : (zMod T → ι → F) → submoduleInProof_3, subalgebraInProof_7 (10 * s) carrierInProof ∧
    ∀ x c, (∀ g, x g b = c) → carrierInProof x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hb : CompCondition fun x : zMod T × (ι ⊕ A) → F => adjoinEqTop (x (0, .inl b) = v) :=
    (CompCondition.existsArithmeticAbelianHeights _).map fun c => adjoinEqTop (c = v)
  refine ⟨_, submoduleArg (elimGt_2 (prodGt_3 ((submoduleGtProd fun c => submoduleEqRel hb (arg c) (rel c)).mul
    (submoduleGt fun a : A => submoduleGt_2 hb (CompCondition.existsArithmeticAbelianHeights (0, .inr a)) hb fun c p _ => c ≠ 1 → p = 0))))
    (by omega) fun _ => rfl, fun x c hc => ?_⟩
  by_cases hx : c = v
  · simp [hx, h3, hc]
  · simpa [hx, hc, funext_iff, prodIdentity] using (sumIdentity_4 (K := submoduleInProof_3) (0 : zMod T → A → F) fun _ => 1)
lemma cNeAlgebraMap_2 {b : zMod T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with c | c <;> simp [c, h]
  simpa [univ_sum_single] using this univ
lemma addGt_13 (h : subalgebraInProof_7 s Θ) (h' : subalgebraInProof_7 s' carrierInProof) : subalgebraInProof_7 (10 * (s + s') + T + 1) fun x => Θ x + carrierInProof x := by
  obtain ⟨A, a1, a2⟩ := existsSubmodule_19 (argRelGt (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h
    fun _ => CompCondition.existsArithmeticAbelianHeights _) (.inr ()) 0
  obtain ⟨B, b1Impl, b2Impl⟩ := existsSubmodule_19 (argRelGt (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h'
    fun _ => CompCondition.existsArithmeticAbelianHeights _) (.inr ()) 1
  refine submoduleArg (elimGt_2 (matrixIdentity_25 (prodGt_3 (submoduleGt fun i : Fin T => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (Pi.single i 1, .inr ()))
    (CompCondition.existsArithmeticAbelianHeights (0, .inr ())) (CompCondition.existsArithmeticAbelianHeights (0, .inr ())) fun p q _ => p = q)) (matrixIdentity_25 a1 b1Impl))) (by simp; omega)
    fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c : F) _ _ => c) (fun a b h => congrFun₂ h 0 ())
    (fun c => (if c = 0 then Θ x else 1) * if c = 1 then carrierInProof x else 1) _ (fun u hu => ?_) fun c => ?_]
  · rw [show (univ : Finset F) = {0, 1} from rfl]; simp
  · by_contra hNeInProof
    rw [prodIdentity] at hNeInProof
    have := prodIdentityIndep (left_ne_zero_of_mul hNeInProof)
    exact hu ⟨u 0 (), funext₂ fun g _ => (cNeAlgebraMap_2 (b := (u · ())) (by simpa using this) g).symm⟩
  · rw [a2 _ c fun _ => rfl, b2Impl _ c fun _ => rfl]; simp

theorem submoduleArgProdGt : MonoSubmoduleLocArgData := ⟨fun h hs => submoduleArg h hs fun _ => rfl,
  fun h => submoduleArg (prodGt_3 (submoduleGt_5 h (0, ·))) le_rfl fun _ => by simp, matrixIdentity_25, addGt_13, elimGt_2, argRelGt, submoduleInProof_246⟩
lemma subalgebraInProof_7.lift' {V V' : Val} (h : V.Le V') {Θ : (zMod T → ι → F) → submoduleInProof_3} (H : @subalgebraInProof_7 V _ _ s Θ) :
    @subalgebraInProof_7 V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose uniformBounds_27 r e using fun c => MatrixOverCondition.exists_liftImpl h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), uniformBounds_27, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ => (e c _).symm
lemma subalgebraInProof_7.lift (H : @subalgebraInProof_7 Val.aevalEqZero_2 _ _ s Θ) : subalgebraInProof_7 s Θ := subalgebraInProof_7.lift' (Val.valInProof_4 _) H
end
end ArithmeticProofFramework.DyadicCycleBound
