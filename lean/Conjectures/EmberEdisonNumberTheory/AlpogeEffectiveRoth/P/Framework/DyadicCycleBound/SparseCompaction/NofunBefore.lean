module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.ValuationConditionGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2

namespace LengthOfFnLengthNilTheory
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def hitImpl (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def equivPerm_28 (a : J) : F := A a + adjoinEqTop (hitImpl E g A B a)
def equivPerm_33 (s : J) : F := B s + adjoinEqTop (hitImpl E g A B (g.symm s))
def equivPerm_21 : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: valuationLtIsAlgebraic, A, B, a => if hitImpl E g A B a then some (g a) else equivPerm_21 valuationLtIsAlgebraic (equivPerm_28 E g A B) (equivPerm_33 E g A B) a

variable {E g A B} {valuationLtIsAlgebraic : List (Equiv.Perm J)} {a a' s : J}

lemma equivPermIff : equivPerm_28 E g A B a = 1 ↔ A a = 1 ∧ ¬ hitImpl E g A B a := by
  by_cases h : hitImpl E g A B a
  · simp [equivPerm_28, h, h.1]
  · simp [equivPerm_28, h]

lemma equivPermIff_2 : equivPerm_33 E g A B s = 1 ↔ B s = 1 ∧ ¬ hitImpl E g A B (g.symm s) := by
  by_cases h : hitImpl E g A B (g.symm s)
  · have : B s = 1 := by simpa using h.2.1
    simp [equivPerm_33, h, this]
  · simp [equivPerm_33, h]

lemma equivPermIdentity_13 (h : hitImpl E g A B a) : equivPerm_21 E (g :: valuationLtIsAlgebraic) A B a = some (g a) := by simp [equivPerm_21, h]
lemma equivPermIdentity_11 (h : ¬ hitImpl E g A B a) : equivPerm_21 E (g :: valuationLtIsAlgebraic) A B a = equivPerm_21 E valuationLtIsAlgebraic (equivPerm_28 E g A B) (equivPerm_33 E g A B) a := by
  simp [equivPerm_21, h]

lemma nilAbsurdEq (h : equivPerm_21 E valuationLtIsAlgebraic A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction valuationLtIsAlgebraic generalizing A B with
  | nil => exact absurd h nofun
  | cons g valuationLtIsAlgebraic ih =>
    by_cases c : hitImpl E g A B a
    · obtain rfl := Option.some.inj ((equivPermIdentity_13 c).symm.trans h)
      exact c
    · obtain ⟨h1, h2, h3⟩ := ih ((equivPermIdentity_11 c).symm.trans h)
      exact ⟨(equivPermIff.1 h1).1, (equivPermIff_2.1 h2).1, h3⟩

lemma equivPermEqNone (h : hitImpl E g A B a) : equivPerm_21 E valuationLtIsAlgebraic (equivPerm_28 E g A B) (equivPerm_33 E g A B) a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => (equivPermIff.1 (nilAbsurdEq e).1).2 h

lemma aIdentity_71 (h : equivPerm_21 E valuationLtIsAlgebraic A B a = some s) (h' : equivPerm_21 E valuationLtIsAlgebraic A B a' = some s) : a = a' := by
  induction valuationLtIsAlgebraic generalizing A B with
  | nil => exact absurd h nofun
  | cons g valuationLtIsAlgebraic ih =>
    have detEqUniv : ∀ {a a'}, hitImpl E g A B a → ¬ hitImpl E g A B a' → equivPerm_21 E (g :: valuationLtIsAlgebraic) A B a = some s →
        equivPerm_21 E (g :: valuationLtIsAlgebraic) A B a' ≠ some s := fun c c' h h' => by
      obtain rfl := Option.some.inj ((equivPermIdentity_13 c).symm.trans h)
      exact (equivPermIff_2.1 (nilAbsurdEq ((equivPermIdentity_11 c').symm.trans h')).2.1).2 (by simpa using c)
    by_cases c : hitImpl E g A B a <;> by_cases c' : hitImpl E g A B a'
    · rw [equivPermIdentity_13 c] at h
      rw [equivPermIdentity_13 c', ← h] at h'
      exact (g.injective (Option.some.inj h')).symm
    · exact absurd h' (detEqUniv c c' h)
    · exact absurd h (detEqUniv c' c h')
    · exact ih ((equivPermIdentity_11 c).symm.trans h) ((equivPermIdentity_11 c').symm.trans h')

lemma sDistinct_5 (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : equivPerm_21 E valuationLtIsAlgebraic A B a = none)
    (h' : ∀ a', equivPerm_21 E valuationLtIsAlgebraic A B a' ≠ some s) : ∀ g ∈ valuationLtIsAlgebraic, g a ≠ s := by
  induction valuationLtIsAlgebraic generalizing A B with
  | nil => exact nofun
  | cons g valuationLtIsAlgebraic ih =>
    have c : ¬ hitImpl E g A B a := fun c => absurd ((equivPermIdentity_13 c).symm.trans h) nofun
    have c' : ¬ hitImpl E g A B (g.symm s) := fun c => h' _ ((equivPermIdentity_13 c).trans (by simp))
    refine List.forall_mem_cons.2 ⟨fun n => c ⟨ha, n ▸ hs, n ▸ e⟩, ih (equivPermIff.2 ⟨ha, c⟩)
      (equivPermIff_2.2 ⟨hs, c'⟩) ((equivPermIdentity_11 c).symm.trans h) fun a' n => h' a' ?_⟩
    exact (equivPermIdentity_11 (equivPermIff.1 (nilAbsurdEq n).1).2).trans n

lemma equivPermIdentity_6 : (adjoinEqTop (equivPerm_21 E (g :: valuationLtIsAlgebraic) A B a ≠ none) : F) =
    adjoinEqTop (hitImpl E g A B a) + adjoinEqTop (equivPerm_21 E valuationLtIsAlgebraic (equivPerm_28 E g A B) (equivPerm_33 E g A B) a ≠ none) := by
  by_cases c : hitImpl E g A B a
  · simp [equivPermIdentity_13 c, equivPermEqNone c, c]
  · simp [equivPermIdentity_11 c, c]

lemma equivPermIdentity_8 [Fintype J] (u : J → F) : existsMatrixFull (fun _ => 1) (equivPerm_21 E (g :: valuationLtIsAlgebraic) A B) u (some s) =
    adjoinEqTop (hitImpl E g A B (g.symm s)) * u (g.symm s) +
      existsMatrixFull (fun _ => 1) (equivPerm_21 E valuationLtIsAlgebraic (equivPerm_28 E g A B) (equivPerm_33 E g A B)) u (some s) := by
  rw [← sumIdentity_4 (g.symm s) fun a => adjoinEqTop (hitImpl E g A B a) * u a, existsMatrixFull, existsMatrixFull, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases c : hitImpl E g A B a
  · simp [equivPermIdentity_13 c, equivPermEqNone c, c, Equiv.eq_symm_apply]
  · simp [equivPermIdentity_11 c, c]
end

lemma submoduleGtElim_6 {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → submoduleInProof_3}
    (h : ∀ k, submoduleInProof_14 s fun x : ι ⊕ κ → F => adjoinEqTop (x (.inr k) = G (fun i => x (.inl i)) k)) (h' : submoduleInProof_14 s' Φ) :
    submoduleInProof_14 (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) :=
  submoduleInProof_4.use (submoduleInProof_40 (submoduleGt h) fun _ => propextExactsEq funext_iff) h'

lemma submoduleGt_83 {subalgebraInProof_15 : Type} (L : Finset subalgebraInProof_15) : ∀ {ι : Type} {o a b : (ι → F) → F} {f f' : (ι → F) → subalgebraInProof_15 → F},
    CompCondition o → CompCondition a → CompCondition b → (∀ t, CompCondition (f · t)) → (∀ t, CompCondition (f' · t)) →
    submoduleInProof_14 (129 * #L + 1) fun x => adjoinEqTop (o x = adjoinEqTop (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    exact fun ho ha hb _ _ => submoduleInProof_40 (submoduleGt_2 ho ha hb fun o a b => o = adjoinEqTop (a = 1 ∧ b = 1)) fun x => by simp
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    have before := ih (ι := ι ⊕ Unit) (.existsArithmeticAbelianHeights (.inr ())) (ha.supportEqAlgebraMap .inl) (hb.supportEqAlgebraMap .inl) (fun t => (hf t).supportEqAlgebraMap .inl)
      fun t => (hf' t).supportEqAlgebraMap .inl
    have step := submoduleGt_10 (ι := ι ⊕ Unit) (ho.supportEqAlgebraMap .inl) (.existsArithmeticAbelianHeights (.inr ())) ((hf t).supportEqAlgebraMap .inl) ((hf' t).supportEqAlgebraMap .inl)
      fun o w c c' => o = w * adjoinEqTop (c = c')
    refine (submoduleGtElim_6 (G := fun x _ => adjoinEqTop (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) (fun _ => before) step).mono
      (by simp [ht]; omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, mulIdentity_11, forall_mem_insert]
    exact congrArg (fun p => adjoinEqTop (o x = adjoinEqTop p)) (propext (by tauto))

variable {J subalgebraInProof_15 Kv : Type} [Fintype J] [Fintype subalgebraInProof_15] [Fintype Kv]

lemma submoduleGtEquivPerm (valuationLtIsAlgebraic : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F} {f f' : (ι → F) → J → subalgebraInProof_15 → F}
    {u o : (ι → F) → J → Kv → F}, (∀ a, CompCondition (A · a)) → (∀ s, CompCondition (B · s)) → (∀ a, CompCondition (m · a)) →
    (∀ a t, CompCondition (f · a t)) → (∀ s t, CompCondition (f' · s t)) → (∀ a v, CompCondition (u · a v)) → (∀ s v, CompCondition (o · s v)) →
    submoduleInProof_14 ((400 * valuationLtIsAlgebraic.length + 1) * (card J * (card subalgebraInProof_15 + card Kv + 1))) fun x =>
      adjoinEqTop ((∀ a, m x a = adjoinEqTop (equivPerm_21 (fun a s => ∀ t, f x a t = f' x s t) valuationLtIsAlgebraic (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v = existsMatrixFull (fun _ => 1) (equivPerm_21 (fun a s => ∀ t, f x a t = f' x s t) valuationLtIsAlgebraic (A x) (B x))
          (u x · v) (some s)) := by
  induction valuationLtIsAlgebraic with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    refine (submoduleGt_3 (submoduleGt fun a => submoduleGt_2 (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (submoduleGt fun p : J × Kv => submoduleGt_2 (ho p.1 p.2) (ho p.1 p.2) (ho p.1 p.2) fun c _ _ => c = 0)).mono ?_ fun x => ?_
    · simp only [Fintype.card_prod, List.length_nil]
      nlinarith [Nat.zero_le (card J * card subalgebraInProof_15)]
    · simp [equivPerm_21, existsMatrixFull]
  | cons g valuationLtIsAlgebraic ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have toLexIdentity : ∀ {φ : (ι → F) → F}, CompCondition φ →
        CompCondition fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => φ fun i => x (.inl (.inl i)) :=
      fun h => h.supportEqAlgebraMap fun i => Sum.inl (Sum.inl i)
    have hh : ∀ a, CompCondition fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => x (.inl (.inr a)) := fun _ => .existsArithmeticAbelianHeights _
    have hSupportMembership := ih (ι := (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv) (A := fun x a => x (.inr (.inl (.inl a))))
      (B := fun x s => x (.inr (.inl (.inr s)))) (m := fun x a => x (.inr (.inr (.inl a))))
      (o := fun x s v => x (.inr (.inr (.inr (s, v))))) (fun _ => .existsArithmeticAbelianHeights _) (fun _ => .existsArithmeticAbelianHeights _) (fun _ => .existsArithmeticAbelianHeights _)
      (fun a t => toLexIdentity (hf a t)) (fun s t => toLexIdentity (hf' s t)) (fun a v => toLexIdentity (hu a v)) fun _ _ => .existsArithmeticAbelianHeights _
    have update := submoduleGtElim_6 (s := 128) (G := fun x : ι ⊕ J → F => Sum.elim
      (Sum.elim (fun a => A (fun i => x (.inl i)) a + x (.inr a)) fun s =>
        B (fun i => x (.inl i)) s + x (.inr (g.symm s)))
      (Sum.elim (fun a => m (fun i => x (.inl i)) a + x (.inr a)) fun p =>
        o (fun i => x (.inl i)) p.1 p.2 + x (.inr (g.symm p.1)) * u (fun i => x (.inl i)) (g.symm p.1) p.2)) (by
        rintro ((a | s) | a | ⟨s, v⟩)
        · exact submoduleInProof_27 (submoduleGt_2 (.existsArithmeticAbelianHeights _) (toLexIdentity (hA a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact submoduleInProof_27 (submoduleGt_2 (.existsArithmeticAbelianHeights _) (toLexIdentity (hB s)) (hh (g.symm s)) fun w c h => w = c + h) (by omega)
        · exact submoduleInProof_27 (submoduleGt_2 (.existsArithmeticAbelianHeights _) (toLexIdentity (hm a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact submoduleGt_10 (.existsArithmeticAbelianHeights _) (toLexIdentity (ho s v)) (hh (g.symm s)) (toLexIdentity (hu (g.symm s) v)) fun w c h y => w = c + h * y) hSupportMembership
    have round := submoduleGtElim_6 (G := fun x a => adjoinEqTop (hitImpl (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => submoduleInProof_40 (submoduleGt_83 univ (.existsArithmeticAbelianHeights (.inr a)) ((hA a).supportEqAlgebraMap .inl) ((hB (g a)).supportEqAlgebraMap .inl)
        (fun t => (hf a t).supportEqAlgebraMap .inl) fun t => (hf' (g a) t).supportEqAlgebraMap .inl) fun x => by simp [hitImpl]) update
    refine round.mono ?_ fun x => propextExactsEq ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, List.length_cons, card_univ]
      nlinarith [Nat.zero_le (card J * card subalgebraInProof_15), Nat.zero_le (card J * card Kv)]
    have flip : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, equivPermIdentity_6, equivPermIdentity_8, flip]
    rfl

end LengthOfFnLengthNilTheory

open LengthOfFnLengthNilTheory in
theorem mulLeCard_7 : ∃ c, ∀ (J subalgebraInProof_15 Kv : Type) [Fintype J] [Fintype subalgebraInProof_15] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option subalgebraInProof_15 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : subalgebraInProof_15 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      submoduleInProof_14 (c * q ^ 2 * card J * (card subalgebraInProof_15 + card Kv + 1)) fun x : Bool × J × Option subalgebraInProof_15 ⊕ J ⊕ Bool × J × Kv → F =>
        adjoinEqTop ((∀ a, x (.inr (.inl a)) = adjoinEqTop (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = existsMatrixFull (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J subalgebraInProof_15 Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := cardLtMul (J := J) q
  refine ⟨fun k => equivPerm_21 (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) fun s => k (true, s, none), fun k a b s => aIdentity_71, fun k a s => nilAbsurdEq,
    fun k γ => ?_, ?_⟩
  · by_contra factorialBound
    rw [not_or, not_le, not_le] at factorialBound
    obtain ⟨r, a, ha, hs⟩ := hg _ _ factorialBound.1 factorialBound.2
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, s1, s2, s3Impl⟩ := mem_filter.1 hs
    refine sDistinct_5 ?_ ?_ ?_ a3 s3Impl (g r) (List.mem_ofFn.2 ⟨r, rfl⟩) rfl
    exacts [a1, s1, fun t => (a2 t).trans (s2 t).symm]
  · refine submoduleInProof_27 (submoduleGtEquivPerm (List.ofFn g) (fun _ => .existsArithmeticAbelianHeights _) (fun _ => .existsArithmeticAbelianHeights _) (fun _ => .existsArithmeticAbelianHeights _) (fun _ _ => .existsArithmeticAbelianHeights _)
      (fun _ _ => .existsArithmeticAbelianHeights _) (fun _ _ => .existsArithmeticAbelianHeights _) fun _ _ => .existsArithmeticAbelianHeights _) ?_
    rw [List.length_ofFn, mul_assoc (801 * q ^ 2)]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end
end ArithmeticProofFramework.DyadicCycleBound
