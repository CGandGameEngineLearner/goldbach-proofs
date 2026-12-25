module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Matrix

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : FamNodeData P B G)

theorem hqEq {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hq' : q <;> simp [h, hq']

theorem mulIdentity_268 {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r} (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp [h, hp', hq']

theorem mulIdentity_592 {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hq' : q <;> simp [h, hq']

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem ZXCondition.locUniv [Fintype V'] {S : FamImpl B Z' W' V' X'} {T : FamImpl B Z W V X} {y' : V' → P} {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : ProdCoeSortCondition_2 y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : ZXCondition S y' T y := by
  classical
  refine ZXCondition.zXConditionY_2 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) ((Loc.inlMemInr univ (L := fun v x _ => a v (x v))
    fun v _ => ProdCoeSortCondition.detLog (p := y' v) fun x x' _ _ h _ => by rw [h v rfl]).mul (Loc.subst hg)) fun z w x => ?_
  rw [h, detIdentityEqMul]; simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem ZXCondition.inrInvFunOn [Nonempty Z'] {S : FamImpl B Z' W' V' X'} {T : FamImpl B Z W V X} {y' : V' → P} {y : V → P}
    (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K} (hK : Loc y' y K)
    (h : ∀ z w x, S z w x = if ∀ b, z b ∈ D b then detIdentity_4 K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    ZXCondition S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b z _ => if z ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← famZEqKerRange]
  funext z w x
  simp only [h, famZ, kerRange, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  rw [sum_eq_single (fun b => j b (z b)) (fun z' _ hz => ?_) (by simp)]
  · by_cases hD : ∀ b, z b ∈ D b
    · rw [ite_eq_left hD, ite_eq_left fun b => (hj b).leftInvOn_invFunOn (hD b),
        ite_eq_left fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    · rw [ite_eq_right hD]
      split_ifs with h1 h2
      · exact absurd (fun b => h1 b ▸ Function.invFunOn_mem (h2 b)) hD
      · simp
      · rfl
  · split_ifs with h1 h2
    · exact absurd (funext fun b => by rw [← h1 b, Function.invFunOn_eq (h2 b)]) hz
    · simp
    · rfl

def lab (node : A → B) (ArithmeticActionDenCondition : B → Finset M) : FamImpl B M Unit A fun _ => M := fun z _ x => open Classical in
  if (∀ b, z b ∈ ArithmeticActionDenCondition b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem labNeZero (node : A → B) {ArithmeticActionDenCondition : B → Finset M} (h : ∀ b, (ArithmeticActionDenCondition b).Nonempty) : lab node ArithmeticActionDenCondition ≠ 0 := by
  choose z hz using h
  exact iffNeIffZeroApply.2 ⟨z, default, fun a => z (node a), by simp [lab, hz]⟩

theorem nodeLab (T : FamImpl B Z W V X) (node : A → B) (ArithmeticActionDenCondition : B → Finset M) (y : V ⊕ A → P) :
    ZXCondition (T.famSetoidMembership node ArithmeticActionDenCondition) y (famInProof_8 T (lab node ArithmeticActionDenCondition)) y :=
  ZXCondition.zXConditionY (.refl _) (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => mulIdentity_592 Iff.rfl

theorem labNode (T : FamImpl B Z W V X) (node : A → B) (ArithmeticActionDenCondition : B → Finset M) (y : V ⊕ A → P) :
    ZXCondition (famInProof_8 T (lab node ArithmeticActionDenCondition)) y (T.famSetoidMembership node ArithmeticActionDenCondition) y :=
  ZXCondition.zXConditionY (.refl _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (mulIdentity_592 Iff.rfl).symm

theorem labNode_2 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {ArithmeticActionDenCondition : B → Finset M} {finiteSet_9 : B → Finset M'} (h : ∀ b, (ArithmeticActionDenCondition b).card ≤ (finiteSet_9 b).card) :
    ZXCondition (lab node ArithmeticActionDenCondition) pos (lab node finiteSet_9) pos := by
  classical
  choose j hm hj using fun b => (ArithmeticActionDenCondition b).finite_toSet.exists_injOn_of_encard_le (t := (finiteSet_9 b : Set M'))
    (by simpa using h b)
  refine ZXCondition.inrInvFunOn j (fun b => ArithmeticActionDenCondition b) hj id ((Loc.inlMemInr univ
    (L := fun a (x : A → M) (_ : A → M') => if x a ∈ ArithmeticActionDenCondition (node a) then (1 : ℚ) else 0) fun a _ =>
    ProdCoeSortCondition.detLog (p := pos a) fun x x' _ _ h _ => by simp only [h a rfl]).mul
    (Loc.subst (ProdCoeSortCondition_2.keyMvPolynomial (h := id) (fun _ => rfl) fun a => j (node a)))) fun z w x => ?_
  rw [detIdentityEqMul]
  simp only [lab, prod_ite_zero, prod_const_one, mem_univ, forall_const, mem_coe, id]
  by_cases hz : ∀ b, z b ∈ ArithmeticActionDenCondition b
  · have hz' : ∀ b, j b (z b) ∈ finiteSet_9 b := fun b => hm b (hz b)
    simp only [hz, hz', implies_true, true_and, ite_true, ite_zero_mul_ite_zero, mul_one]
    refine hqEq ⟨fun H => ⟨fun a => H a ▸ hz _, fun a => by rw [H a]⟩, fun H a => ?_⟩
    exact hj _ (H.1 a) (hz _) (H.2 a)
  · simp [hz]

theorem labGtPos {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (ArithmeticActionDenCondition : B → Finset M)
    (finiteSet_9 : B → Finset M') :
    ZXCondition (lab node fun b => ArithmeticActionDenCondition b ×ˢ finiteSet_9 b) pos ((lab node ArithmeticActionDenCondition).kroneckerMapEqTrace (lab node finiteSet_9)) pos ∧
      ZXCondition ((lab node ArithmeticActionDenCondition).kroneckerMapEqTrace (lab node finiteSet_9)) pos (lab node fun b => ArithmeticActionDenCondition b ×ˢ finiteSet_9 b) pos := by
  have key : ∀ z w w' x, (lab node fun b => ArithmeticActionDenCondition b ×ˢ finiteSet_9 b) z w x = (lab node ArithmeticActionDenCondition).kroneckerMapEqTrace (lab node finiteSet_9) z w' x := by
    intro z w w' x
    refine mulIdentity_268 ?_
    simp only [mem_product, Prod.ext_iff, forall_and]
    tauto
  exact ⟨ZXCondition.zXConditionY (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => key ..,
    ZXCondition.zXConditionY (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (key ..).symm⟩

def univInProof_9 (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem falseIdentity {b : B} {z : B → Bool} : (∀ b', z b' ∈ univInProof_9 b b') ↔ ∀ b', b' ≠ b → z b' = false :=
  forall_congr' fun b' => by by_cases h : b' = b <;> simp [univInProof_9, h]

theorem famGtPos (node : A → B) (pos : A → P) (b : B) :
    ZXCondition (FamImpl.famInProof_18 b {a // node a = b}) (fun a => pos a) (lab node (univInProof_9 b)) pos := by
  refine ZXCondition.zXConditionY (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' H => ?_) fun z _ x => ?_
  · by_cases h : node a = b
    · simp only [h, dite_true]; exact H ⟨a, h⟩ rfl
    · simp only [h, dite_false]
  · simp only [FamImpl.famInProof_18, lab, falseIdentity, Equiv.refl_apply]
    refine hqEq (and_congr_right fun hz => ⟨fun H a => ?_, fun H a => ?_⟩)
    · by_cases h : node a = b
      · simp only [h, dite_true]; exact H ⟨a, h⟩
      · simp only [h, dite_false]; exact (hz _ h).symm
    · simpa only [a.2, dite_true] using H a

theorem labGtPos_2 (node : A → B) (pos : A → P) (b : B) :
    ZXCondition (lab node (univInProof_9 b)) pos (FamImpl.famInProof_18 b {a // node a = b}) fun a => pos a := by
  classical
  refine ZXCondition.locUniv (.refl _) id (fun a x => if node a ≠ b → x = false then 1 else 0)
    (ProdCoeSortCondition_2.keyMvPolynomial (h := Subtype.val) (fun _ => rfl) fun _ => id) fun z _ x => ?_
  simp only [FamImpl.famInProof_18, lab, falseIdentity, Equiv.refl_apply, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, id]
  refine mulIdentity_268 ?_
  refine ⟨fun ⟨hz, H⟩ => ⟨fun a h => (H a).trans (hz _ h), hz, fun a => (H a).trans (by rw [a.2])⟩,
    fun ⟨H, hz, H'⟩ => ⟨hz, fun a => ?_⟩⟩
  by_cases h : node a = b
  · rw [h]; exact H' ⟨a, h⟩
  · rw [H a h, hz _ h]

theorem aLeB_15 {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  have hp : 0 < a - b := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ hp] at hn
  linarith [h n]

theorem logIdentity_104 (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) : μ k = μ 2 / Real.log 2 * Real.log k := by
  have one : μ 1 = 0 := by have := mul 1 1 one_pos one_pos; rw [mul_one] at this; linarith
  have finrankEqSubmodule : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul _ _ (by positivity) ha, ih]; push_cast; ring
  have l2Impl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 ≤ μ 2 / Real.log 2 := div_nonneg (one ▸ mono 1 2 one_pos one_le_two) l2Impl.le
  have e2 : μ 2 = μ 2 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ l2Impl.ne').symm
  set c := μ 2 / Real.log 2
  have key : ∀ n : ℕ, ∃ j : ℕ, j * μ 2 ≤ n * μ k ∧ n * μ k ≤ (j + 1) * μ 2 ∧
      j * Real.log 2 ≤ n * Real.log k ∧ n * Real.log k ≤ (j + 1) * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hk n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    set j := Nat.log 2 (k ^ n)
    have a1 := mono _ _ (by positivity) h1
    have a2 := mono _ _ (by positivity) h2
    have b1Impl := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
    have b2Impl := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
    rw [finrankEqSubmodule _ _ two_pos, finrankEqSubmodule _ _ hk] at a1 a2
    push_cast at a2 b1Impl b2Impl
    rw [Real.log_pow, Real.log_pow] at b1Impl b2Impl
    push_cast at b2Impl
    exact ⟨j, a1, a2, b1Impl, b2Impl⟩
  refine le_antisymm (aLeB_15 (C := μ 2) fun n => ?_) (aLeB_15 (C := μ 2) fun n => ?_)
  · obtain ⟨j, -, a2, b1Impl, -⟩ := key n
    have := mul_le_mul_of_nonneg_left b1Impl hc
    rw [e2] at a2 ⊢; linarith
  · obtain ⟨j, a1, -, -, b2Impl⟩ := key n
    have := mul_le_mul_of_nonneg_left b2Impl hc
    rw [e2] at a1 ⊢; linarith

def univSup_16 (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem univSupIdentity_4 (m : B → ℕ) (b : B) : (univSup_16 m b).card = m b := by simp [univSup_16]

theorem labIdentity_13 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {ArithmeticActionDenCondition : B → Finset M} {finiteSet_9 : B → Finset M'} (h : ∀ b, (ArithmeticActionDenCondition b).card = (finiteSet_9 b).card) :
    ψ.val (lab node ArithmeticActionDenCondition) pos = ψ.val (lab node finiteSet_9) pos :=
  supportMonomialEqStep ψ (labNode_2 node pos fun b => (h b).le) (labNode_2 node pos fun b => (h b).ge)

theorem labEqNode (node : A → B) (pos : A → P) {ArithmeticActionDenCondition : B → Finset M} (hM : ∀ b, (ArithmeticActionDenCondition b).Nonempty) :
    ψ.val (lab node ArithmeticActionDenCondition) pos = ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (ArithmeticActionDenCondition b).card := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b₀⟩⟩
  · rw [sum_of_isEmpty]
    refine le_antisymm ((valueNonnegLe ψ ?_).trans (valueEqZero_321 ψ 1 Empty.elim).le) (valueNonneg_3 ..)
    refine ZXCondition.zXConditionY_2 (fun b => isEmptyElim b) (fun _ _ => id) (fun _ _ _ => 1) Loc.ackMembership fun z w x => ?_
    have : IsEmpty A := node.isEmpty
    simp [lab, detIdentity_4, submoduleMemSubring, FamImpl.famInProof_6]
  have : Nonempty M := ⟨(hM b₀).choose⟩
  let lam : (B → ℕ) → ℝ := fun m => ψ.val (lab node (univSup_16 m)) pos
  have ne : ∀ {m : B → ℕ}, (∀ b, 0 < m b) → lab node (univSup_16 m) ≠ 0 := fun h =>
    labNeZero node fun b => card_pos.1 (by rw [univSupIdentity_4]; exact h b)
  have mul : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) → lam (m * m') = lam m + lam m' := fun m m' h h' => by
    rw [← ψ.mul pos (ne h) (ne h'), ← supportMonomialEqStep ψ (labGtPos ..).1 (labGtPos ..).2]
    exact labIdentity_13 ψ node pos fun b => by simp [univSupIdentity_4]
  have mono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    valueNonnegLe ψ (labNode_2 node pos fun b => by simpa only [univSupIdentity_4] using h b)
  have pos1 : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < Pi.mulSingle (M := fun _ => ℕ) b k b' := fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs; exacts [hk, one_pos]
  have single : ∀ b k, 0 < k → lam (Pi.mulSingle b k) =
      ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := fun b k hk => by
    have := logIdentity_104 (fun k => lam (Pi.mulSingle b k))
      (fun a a' ha ha' => by rw [Pi.mulSingle_mul]; exact mul _ _ (pos1 b a ha) (pos1 b a' ha'))
      (fun a a' _ h => mono _ _ (Pi.mulSingle_le_mulSingle.2 h)) hk
    rw [this, FamNodeData.I, supportMonomialEqStep ψ (famGtPos node pos b) (labGtPos_2 node pos b)]
    congr 2
    refine labIdentity_13 ψ node pos fun b' => ?_
    rw [univSupIdentity_4, Pi.mulSingle_apply, univInProof_9]
    split_ifs <;> simp
  have all : ∀ (m : B → ℕ), (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) = ∑ b ∈ s, lam (Pi.mulSingle b (m b)) := fun m hm s => by
    induction s using Finset.induction_on with
    | empty =>
      have := mul 1 1 (fun _ => one_pos) fun _ => one_pos
      rw [mul_one] at this
      rw [prod_empty, sum_empty]; linarith
    | insert b s hb ih =>
      rw [prod_insert hb, sum_insert hb, mul _ _ (pos1 b _ (hm b)), ih]
      intro b'
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => pos1 i _ (hm i) b'
  have := all (fun b => (ArithmeticActionDenCondition b).card) (fun b => card_pos.2 (hM b)) univ
  rw [Finset.univ_prod_mulSingle] at this
  rw [labIdentity_13 ψ node pos fun b => (univSupIdentity_4 (fun b => (ArithmeticActionDenCondition b).card) b).symm]
  exact this.trans (sum_congr rfl fun b _ => single b _ (card_pos.2 (hM b)))

theorem nodeIdentity {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (ArithmeticActionDenCondition : B → Finset M) (hM : ∀ b, (ArithmeticActionDenCondition b).Nonempty) :
    ψ.val (T.famSetoidMembership node ArithmeticActionDenCondition) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (ArithmeticActionDenCondition b).card := by
  rw [supportMonomialEqStep ψ (nodeLab ..) (labNode ..), famEqAdd ψ h0 (labNeZero node hM), labEqNode ψ node pos hM]

theorem posNonneg (b : B) (pos : A → P) : 0 ≤ ψ.I b pos := div_nonneg (valueNonneg_3 ..) (Real.log_pos one_lt_two).le

theorem posBound_4 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (valueNonnegLe ψ ?_) (Real.log_pos one_lt_two).le
  refine ZXCondition.zXConditionY_2 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (Loc.inlMemInr univ
    (L := fun a (x' : A' → Bool) (x : A → Bool) => if x' a = x (f a) then (1 : ℚ) else 0) fun a _ =>
    ProdCoeSortCondition.detLog (p := pos (f a)) fun x x' _ _ h h' => by simp only [h a rfl, h' (f a) rfl]) fun z w x => ?_
  simp only [detIdentity_4, prod_const_one, one_mul, Equiv.refl_apply]
  rw [sum_eq_single (fun _ => z b) (fun x' _ hx => ?_) (by simp)]
  · simp only [FamImpl.famInProof_18, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one,
      implies_true, and_true]
    exact hqEq and_comm
  · rw [FamImpl.famInProof_18, ite_eq_right fun h => hx (funext h.2), mul_zero]

theorem posIdentity {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine le_antisymm (posBound_4 ψ b pos f) ?_
  have := posBound_4 ψ b (pos ∘ f) g
  rwa [Function.comp_assoc, hg.comp_eq_id, Function.comp_id] at this

theorem posBound_3 {F : TensorValuation P} (hF : ψ.StrictDerivationCondition F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos := by
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · rw [TensorValuation.g, F.const _ _ fun u => isEmptyElim u, zero_div]
    exact posNonneg ..
  refine div_le_div_of_nonneg_right ((hF _ pos).symm.trans_le ?_) (Real.log_pos one_lt_two).le
  have : equalityTensor (A := Bool) (univ : Finset A) = (FamImpl.famInProof_18 b A).fderivEqMul (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [FamImpl.fderivEqMul, prod_const_one, one_mul]
    rw [sum_eq_single (Pi.single b (x a₀)) (fun z _ hz => ?_) (by simp)]
    · simp only [equalityTensor, FamImpl.famInProof_18, mem_univ, forall_const, Pi.single_eq_same]
      exact hqEq ⟨fun h => ⟨fun b' hb => Pi.single_eq_of_ne hb _, fun a => h a a₀⟩,
        fun h u v => (h.2 u).trans (h.2 v).symm⟩
    · refine ite_eq_right fun h => hz (funext fun b' => ?_)
      by_cases hb : b' = b
      · rw [hb, Pi.single_eq_same, h.2 a₀]
      · rw [Pi.single_eq_of_ne hb, h.1 b' hb]; rfl
  rw [this]
  exact famBound ..

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
