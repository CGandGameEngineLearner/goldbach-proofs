module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def SubmoduleSystem (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → submoduleInProof_3, SubmoduleValCondition s Φ ∧ ∀ x, P x → Φ x = adjoinEqTop (q x)

lemma SubmoduleSystem.subringLinearMap (h : SubmoduleValCondition s fun x => adjoinEqTop (p x)) (e : ∀ x, P x → (p x ↔ q x)) : SubmoduleSystem P s q :=
  ⟨_, h, fun x hx => propextExactsEq (e x hx)⟩

lemma SubmoduleSystem.mono (h : SubmoduleSystem P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : SubmoduleSystem P' s' q' :=
  let ⟨Φ, h1, h2⟩ := h
  ⟨Φ, submoduleInProof_27 h1 hs, fun x hx => (h2 x (hP x hx)).trans (propextExactsEq (e x hx))⟩

lemma SubmoduleSystem.depGt (h : SubmoduleSystem P s p) (h' : SubmoduleSystem (fun x => P x ∧ p x) s' q) : SubmoduleSystem P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, h1, h2⟩ := h
  obtain ⟨Ψ, k1Impl, k2Impl⟩ := h'
  refine ⟨_, h1.mul k1Impl, fun x hx => ?_⟩
  rw [h2 x hx, submoduleEqMul]
  by_cases hp : p x
  · rw [k2Impl x ⟨hx, hp⟩]
  · simp [hp]

lemma SubmoduleSystem.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : SubmoduleSystem (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : SubmoduleSystem P (card B + s) q := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, submoduleCard h1, fun x hx => ?_⟩
  rw [← DyadicCycleBound.submoduleSubmoduleGt_5.sumEqCountP (f x) fun b => e x b hx]
  exact sum_congr rfl fun b _ => h2 _ hx

lemma addGt_107 (h : SubmoduleValCondition s fun x => adjoinEqTop (P x)) {o : (ι → F) → F} (ho : CompCondition o) :
    SubmoduleValCondition (10 * s + 2) fun x => adjoinEqTop (o x = adjoinEqTop (P x)) := by
  have v : CompCondition fun z : ι ⊕ Unit → F => z (.inr ()) := .existsArithmeticAbelianHeights _
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleCard ((submoduleInProof_14.val (ho.supportEqAlgebraMap Sum.inl) v v fun a b _ =>
    if a = 1 then adjoinEqTop (b = 1) else if b = 1 then -1 else 1).mul (actOutMatrix _ _ _ _ v (submoduleGt_5 h Sum.inl))))
    (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
  rcases aIdentity_3 (o x) with a | a <;> by_cases b : P x <;> simp [a, b]

lemma submoduleInProof_198 {g : (ι → F) → κ → F} (h : submoduleInProof_4 s g) (hs : s ≤ s') : submoduleInProof_4 s' g := submoduleInProof_27 h hs

lemma SubmoduleSystem.disjointUnionImpl [Fintype κ] {g : (ι → F) → κ → F} (hP : SubmoduleValCondition s fun x => adjoinEqTop (P x))
    (h : SubmoduleSystem (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    submoduleInProof_4 (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Φ, h1, h2⟩ := h
  have v : CompCondition fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := .existsArithmeticAbelianHeights _
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleCard ((addGt_107 (submoduleGt_5 hP fun i => Sum.inl (Sum.inl i)) v).mul
    (submoduleIdentity_8 v (submoduleGt_5 h1 Sum.inl) (submoduleGt_8 (fun k => CompCondition.existsArithmeticAbelianHeights (Sum.inl (Sum.inr k))) (g := fun _ => 0)
    fun _ => .const 0)))) (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Sum.elim_inl, Sum.elim_inr, Equiv.funUnique_symm_apply, uniqueElim_const, sumIdentity_4]
  by_cases b : P fun i => x (.inl i)
  · simp [b, h2 x b]
  · simp [b]

variable {X submoduleSubmonoidEnd Kv : Type}

def FlipCondition (T : X → submoduleSubmonoidEnd → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace FlipCondition
variable {T : X → submoduleSubmonoidEnd → F} {r : X → F} {φ : X → X} (h : FlipCondition T r φ)
include h
lemma xIdentity_14 (x : X) : φ (φ x) = x :=
  have k := (h x _).2 rfl
  ((h _ x).1 ⟨k.1.symm, k.2.symm⟩).symm
lemma evalIffFilter (x : X) : φ x ≠ x := fun e => ((h x x).2 e.symm).2 rfl
lemma statement_eq_proof_type {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have k := (h y _).2 rfl
  rw [← h.xIdentity_14 y, (h x _).1 ⟨a.trans k.1, b ▸ k.2⟩, h.xIdentity_14]
end FlipCondition

lemma submoduleSystemIdentity_21 [Fintype X] [Fintype submoduleSubmonoidEnd] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → submoduleSubmonoidEnd → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, CompCondition (T · z k)) (hr : ∀ z, CompCondition (r · z))
    (hvImpl : ∀ z k, CompCondition (v · z k)) (ho : ∀ z k, CompCondition (o · z k)) (φ : (ι → F) → X → X) :
    SubmoduleSystem (fun x => FlipCondition (T x) (r x) (φ x)) (2000 * card X * (card submoduleSubmonoidEnd + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  refine SubmoduleSystem.subringLinearMap (submoduleInProof_27 (consMvPolynomial ι (X × Bool) (Option submoduleSubmonoidEnd) Kv (w + 1)
    (fun x z k => k.elim (r x z.1 + cond z.2 1 0) (T x z.1)) (fun x z => cond z.2 (o x z.1) (v x z.1))
    (by simp [pow_succ]; omega) ?_ ?_) (by simp; ring_nf; omega)) fun x h => ?_
  · rintro z (_ | k)
    exacts [(hr z.1).map (· + cond z.2 1 0), hT _ _]
  · rintro ⟨z, _ | _⟩ k
    exacts [hvImpl _ _, ho _ _]
  have flip : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  have flip' : ∀ a b : F, a = b + 1 ↔ a ≠ b := by decide
  have tag : ∀ (a b : F) (t u : submoduleSubmonoidEnd → F),
      ((fun k : Option submoduleSubmonoidEnd => k.elim a t) = fun k => k.elim b u) ↔ t = u ∧ a = b := fun a b t u => by
    simp only [funext_iff, Option.forall, Option.elim, and_comm]
  simp only [tag, Prod.forall, Bool.forall_bool, cond, add_zero, add_left_inj]
  simp only [flip, flip', h _ _]
  refine ⟨fun H z => ((H z).2 _).1 rfl, fun H z => ⟨fun y => ⟨fun e => ?_, fun e => ?_⟩, fun y => ⟨fun e => ?_,
    fun e => ?_⟩⟩⟩
  · rw [h.statement_eq_proof_type e.1 e.2]
  · rw [H, e, h.xIdentity_14]
  · rw [H, e]
  · rw [h.statement_eq_proof_type e.1 e.2]

end
end ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
