module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.IsSaturated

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
attribute [local instance] Val.aevalEqZero_2
set_option maxRecDepth 8000
section
variable {q N a b i j : ℕ}
lemma aLePow_6 (h : a ≤ q) : a ≤ q ^ 1 := by simpa
lemma powBoundInProof_497 (n) (h : a ≤ q ^ i) : a ^ n ≤ q ^ (i * n) := by rw [pow_mul]; gcongr
lemma aLePow_7 (h : a ≤ N) : a ≤ N * q ^ 0 := by simpa
lemma mulLePow_27 (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : a * b ≤ N * q ^ (i + j) := by
  rw [pow_add, ← mul_assoc]; gcongr
lemma mulLePow_8 (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : b * a ≤ N * q ^ (i + j) := mul_comm a b ▸ mulLePow_27 h h'
lemma addLePow_33 [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : b ≤ N * q ^ j) : a + b ≤ N * q ^ (i + j + 1) :=
  (add_le_add h h').trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (addLePow_4 le_rfl le_rfl))
lemma aLePow_10 [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : i ≤ j) : a ≤ N * q ^ j :=
  h.trans (Nat.mul_le_mul_left _ (powBoundInProof_46 h'))
end
syntax "pb" : tactic
macro_rules | `(tactic| pb) => `(tactic| first
  | with_reducible assumption | with_reducible exact le_rfl | exact aLePow_6 (by omega)
  | ((with_reducible apply addLePow_4) <;> pb) | ((with_reducible apply castMatrix_2) <;> pb) | ((with_reducible apply powBoundInProof_497); pb))
syntax "hEdge" : tactic
macro_rules | `(tactic| hEdge) => `(tactic| first
  | with_reducible assumption | exact aLePow_7 (by omega) | ((with_reducible apply addLePow_33) <;> hEdge)
  | ((with_reducible apply mulLePow_27); (case h' => pb); hEdge) | ((with_reducible apply mulLePow_8); (case h' => pb); hEdge))
macro "nb" : tactic => `(tactic| (apply aLePow_10; (case h => hEdge); omega))

variable {ι κ R N N' : Type} {s s' m S : ℕ}
lemma submoduleInProof_4.le {g g' : (ι → F) → κ → F} (h : submoduleInProof_4 s g) (hs : s ≤ s') (e : ∀ x, g' x = g x) : submoduleInProof_4 s' g' := by
  rw [funext e]; exact submoduleInProof_27 h hs
lemma submoduleInProof_4.supportEqAlgebraMap {g : (ι → F) → κ → F} (h : submoduleInProof_4 s g) (r : ι → R) : submoduleInProof_4 s fun x => g fun i => x (r i) :=
  submoduleGt_5 h (Sum.map r id)
lemma submoduleInProof_4.comp [Fintype κ] {g : (ι → F) → κ → F} {f : (κ → F) → R → F} (h : submoduleInProof_4 s g) (h' : submoduleInProof_4 s' f) :
    submoduleInProof_4 (card κ + (s + s')) fun x => f (g x) :=
  submoduleInProof_4.use (h.supportEqAlgebraMap (R := ι ⊕ R) .inl)
    (submoduleGt_5 h' (Sum.elim Sum.inr fun r => Sum.inl (Sum.inr r)) :)
lemma submoduleInProof_4.productSubmodules [Fintype N] {g : N → (ι → F) → κ → F} (h : ∀ j, submoduleInProof_4 s (g j)) :
    submoduleInProof_4 (card N * s) fun x (p : N × κ) => g p.1 x p.2 :=
  submoduleInProof_40 (submoduleGt fun j => submoduleGt_5 (h j) (Sum.map id (j, ·))) fun x => by simp [funext_iff]
lemma submoduleInProof_4.submoduleCard_2 [Fintype κ] {g : (ι → F) → κ → F} (h : ∀ k, submoduleInProof_4 s fun x (_ : Unit) => g x k) :
    submoduleInProof_4 (card κ * s) g :=
  submoduleInProof_40 (submoduleGt fun k => submoduleGt_5 (h k) (Sum.map id fun _ => k)) fun x => by simp [funext_iff]
lemma submoduleInProof_4.submoduleGt_11 [Fintype κ] (r : κ → ι) (g : (κ → F) → F) :
    submoduleInProof_4 (16 * 2 ^ card κ) fun x (_ : Unit) => g fun k => x (r k) :=
  submoduleInProof_27 (submoduleGt_5 (submoduleCard_4 (κ ⊕ Unit) fun y => adjoinEqTop ((fun k => y (.inr k)) = fun _ => g fun k => y (.inl k)))
    (Sum.map r id)) (by simp [pow_succ]; omega)
lemma submoduleInProof_4.submoduleGtAct {J V : Type} [Fintype J] [Fintype V] {σ n : ℕ} (h : card J + n ≤ 2 ^ σ) (act : J → ι)
    (val : J → V → ι) : submoduleInProof_4 (10 ^ 5 * (card J + n) * (card V + σ + 1) * (σ + 1) ^ 2)
      fun x (p : Fin n × V) => submoduleGtAct (fun j => x (act j) = 1) (fun j k => x (val j k)) p.1 p.2 :=
  submoduleInProof_40 (actOutMatrix_2 _ J V σ n _ _ _ h (fun j => CompCondition.existsArithmeticAbelianHeights (Sum.inl (act j))) (fun j k => CompCondition.existsArithmeticAbelianHeights (.inl (val j k)))
    fun i k => CompCondition.existsArithmeticAbelianHeights (.inr (i, k))) fun x => by simp [funext_iff]

lemma DecCardCondition.selImpl {Λ : Type} [Fintype Λ] {ν : (R → F) → N} {σ : Λ → (R → F) → N'} (h : DecCardCondition m S ν)
    (h' : ∀ i, DecCardCondition m S (σ i)) (sl : N → Option Λ) (g : N → Option N' → F) :
    submoduleInProof_4 ((card Λ + 1) * (2 * (m + S) + 16 * (2 ^ m) ^ 2)) fun ω (_ : Unit) => g (ν ω) ((sl (ν ω)).map (σ · ω)) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  refine submoduleInProof_40 (submoduleInProof_27 (submoduleGt (p := fun (o : Option Λ) x => sl (ν fun i => x (.inl i)) = o →
    x (.inr ()) = g (ν fun i => x (.inl i)) (o.map (σ · fun i => x (.inl i)))) fun o => ?_) (by simp; rfl))
    fun x => by simp [funext_iff, Unique.forall_iff]
  obtain ⟨I', _, μ', bIdentity, k1Impl, k2Impl, k3⟩ : DecCardCondition m S fun ω => o.map (σ · ω) := by
    cases o with
    | none => exact ⟨Empty, inferInstance, 0, fun _ => none, by simp, fun _ => rfl,
        submoduleInProof_40 oneGt fun _ => by simp [funext_iff]⟩
    | some i =>
      obtain ⟨I', _, μ', bIdentity, k1Impl, k2Impl, k3⟩ := h' i
      exact ⟨I', _, μ', fun u => some (bIdentity u), k1Impl, fun ω => congrArg some (k2Impl ω), k3⟩
  have := submoduleInProof_4.use (h3.supportEqAlgebraMap (R := R ⊕ Unit) .inl)
    (submoduleInProof_4.use (k3.supportEqAlgebraMap fun i => .inl (.inl i))
    (submoduleGt_5 (submoduleCard_4 ((Unit ⊕ I) ⊕ I') fun y => adjoinEqTop (sl (dec fun i => y (.inl (.inr i))) = o →
      y (.inl (.inl ())) = g (dec fun i => y (.inl (.inr i))) (bIdentity fun i => y (.inr i))))
      (Sum.map (Sum.map .inr id) id)))
  refine submoduleInProof_40 (submoduleInProof_27 this ?_) fun x => by simp only [h2, k2Impl]; rfl
  have := Nat.mul_le_mul (subInProof_7 h1) (subInProof_7 k1Impl)
  simp [pow_add, mul_assoc, sq]; omega

def canonicalHeights_9 {J : Type} [Fintype J] (S : J → Prop) (i : ℕ) : Option J :=
  if h : ∃ j, S j ∧ finrankLeMinpoly S j = i then some h.choose else none
lemma canonicalHeightsIdentity_3 {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i) :
    submoduleGtAct S v i = (canonicalHeights_9 S i).elim 0 v := by unfold submoduleGtAct canonicalHeights_9; split_ifs <;> rfl
lemma canonicalHeightsIff {J : Type} [Fintype J] {S : J → Prop} {i j} : canonicalHeights_9 S i = some j ↔ S j ∧ finrankLeMinpoly S j = i := by
  unfold canonicalHeights_9; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg _ (iEqJ h.choose_spec.1 e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simpa using fun a b => h ⟨j, a, b⟩
lemma valueEqZero_140 {A K : Type} [Fintype A] [Fintype K] (h : card A < 2 ^ card K) :
    ∃ e : Option A ↪ (K → F), e none = 0 := by
  obtain ⟨e⟩ : Nonempty (Option A ↪ (K → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o => e o - e none, fun a b h => by simpa using h⟩, sub_self _⟩
lemma elimEqProd_2 {S C : Type} [Fintype S] [Fintype C] (o : S → Option C) (f : C → submoduleInProof_3)
    (h : ∀ c, f c ≠ 1 → ∃! s, o s = some c) : ∏ s, (o s).elim 1 f = ∏ c, f c := by
  rw [prod_congr rfl (g := fun s => ∏ c, if o s = some c then f c else 1) fun s _ => by cases o s <;> simp, prod_comm]
  refine prod_congr rfl fun c _ => ?_
  by_cases q : f c = 1
  · simp [q]
  obtain ⟨s, a, b⟩ := h c q
  rw [Fintype.prod_eq_single s fun t e => if_neg fun r => e (b t r), if_pos a]
lemma sumIdentity_68 {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop} {f : A → submoduleInProof_3} {g : B → submoduleInProof_3} (φ : A → B)
    (h1 : ∀ a, p a → q (φ a) ∧ g (φ a) = f a) (h2 : ∀ a b, p a → p b → φ a = φ b → a = b)
    (h3 : ∀ b, q b → ∃ a, p a ∧ φ a = b) : ∑ a, adjoinEqTop (p a) * f a = ∑ b, adjoinEqTop (q b) * g b := by
  simp only [indepInProof_5, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact sum_bij (fun a _ => φ a) (fun a h => by simpa using (h1 a (by simpa using h)).1)
    (fun a h b h' => h2 a b (by simpa using h) (by simpa using h')) (fun b h => by simpa using h3 b (by simpa using h))
    fun a h => (h1 a (by simpa using h)).2.symm

def distBound_5 {J : Type} [Fintype J] (S : J → Prop) : ℕ := #{j | S j}
lemma canonicalHeightsIffDistBound {J : Type} [Fintype J] {S : J → Prop} {i} : canonicalHeights_9 S i = none ↔ distBound_5 S ≤ i := by
  rw [← not_lt, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi => let ⟨j, a⟩ := nIdentity_5 hi; h j (canonicalHeightsIff.2 a),
    fun h j a => h ((canonicalHeightsIff.1 a).2 ▸ cardLtCardEquivFinLt (canonicalHeightsIff.1 a).1)⟩
lemma pIdentity_11 (p : Prop) : ((adjoinEqTop p : F) = 1) = p := propext (iffAIdentity.1 rfl)

end
end ArithmeticProofFramework.DyadicCycleBound
