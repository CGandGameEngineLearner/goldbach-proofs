module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.NodeMulSingle

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : FamNodeData P B G)

def algebraMapEqIsUnit {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sumEqInl_3 {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)] (L : ∀ p, E p → R)
    (c : E (.inr ())) (h1 : L (.inr ()) c = 1) (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y = ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (algebraMapEqIsUnit y c) := by
  classical
  have inj : Function.Injective fun y : ∀ v, E (.inl v) => algebraMapEqIsUnit y c := fun y y' h =>
    funext fun v => congrFun h (.inl v)
  symm
  refine sum_of_injOn (fun y => algebraMapEqIsUnit y c) inj.injOn (fun _ _ => mem_univ _) (fun y _ hy => ?_) fun y _ => ?_
  · have : y (.inr ()) ≠ c := fun h => hy ⟨fun v => y (.inl v), mem_coe.2 (mem_univ _), by
      funext p; rcases p with v | ⟨⟨⟩⟩; exacts [rfl, h.symm]⟩
    rw [prod_eq_zero (mem_univ (Sum.inr ())) (h0 _ this), zero_mul]
  · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), show L (.inr default) (algebraMapEqIsUnit y c _) = 1 from h1,
      mul_one]
    rfl

def flat (T : FamImpl B Z W V X) (x : ∀ p, setoidMembership X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def polynomialInProof_51 {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, setoidMembership X (fun _ : Unit => Λ) p → setoidMembership Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem valueNonnegPolynomialLe (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)] {A : ∀ v, X v → Y v → Polynomial ℚ}
    {e : ℕ} {S : FamImpl B Z W V X} {T : FamImpl B Z W V Y} (h : ∀ z w, PolynomialCoeffCondition A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact valueNonneg_3 ..
  have hd : PolynomialCoeffCondition (polynomialInProof_51 ((B → Z) × (B → W)) A) e (flat S) (flat T) := fun x i hi => by
    rw [sumEqInl_3 (fun p => polynomialInProof_51 _ A p (x p)) (x (.inr ())) (by simp [polynomialInProof_51])
      fun b hb => by simp [polynomialInProof_51, hb]]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := PolynomialCoeffCondition.sumIdentity_141 (polynomialInProof_51 ((B → Z) × (B → W)) A) e (.inl (Classical.arbitrary V))
  refine aLeB_14 D hG.le fun n => ?_
  obtain ⟨L, hL, hrel⟩ := hD n
  have hidImpl := fun j => hL j (.inr ()) Sum.inr_ne_inl (fun a b => if b = a then 1 else 0)
    fun _ _ => congrArg Polynomial.C (hqEq Iff.rfl)
  have key : S.finrankEqSubmodule n = ∑ j, fun z w => applyTensorMaps (fun v => L j (.inl v)) (T.finrankEqSubmodule n z w) := by
    funext z w x
    have := congrFun (hrel _ _ hd) (algebraMapEqIsUnit x fun i => (fun b => z b i, fun b => w b i))
    simp only [Finset.sum_apply] at this ⊢
    refine this.trans (sum_congr rfl fun j _ => ?_)
    refine sumEqInl_3 (fun p => L j p (algebraMapEqIsUnit (E := fun p => Fin n → _) x _ p))
      (fun i => (fun b => z b i, fun b => w b i)) ?_ (fun b hb => ?_) _
    · rw [hidImpl]; exact prod_eq_one fun i _ => ite_eq_left rfl
    · rw [hidImpl]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have h1 : S.finrankEqSubmodule n ≠ 0 := valueNeZero_110 (T := fun _ => S) fun _ => h0
  rw [← pow, ← pow, key]
  refine (infinitePlaceLeLogHeight ψ hG _ y (fun j hj => ψ.res y ⟨_, fun _ _ _ => rfl⟩ hj) (key ▸ h1)).trans_eq ?_
  rw [Fintype.card_fin]

variable {F : TensorValuation P}

theorem famEqAdd_2 (hF : ψ.StrictDerivationCondition F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : FamImpl B Z W V X} (hT : T ≠ 0)
    {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => tensorKroneckerProduct (T z w) U : FamImpl B Z W V _) y = ψ.val T y + F.val (labelledTensor U y) := by
  have e : ψ.val (FamImpl.famInProof_6 B U) y = F.val (labelledTensor U y) := hF U y
  rw [← e, ← ψ.mul y hT (famIff.2 hU)]
  exact supportMonomialEqStep ψ (ZXCondition.zXConditionY (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (ZXCondition.zXConditionY (Equiv.prodPUnit _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def univInProof_29 (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem univInProof_21 (m : ℕ) [NeZero m] (b b' : B) : (univInProof_29 m b b').Nonempty := by
  unfold univInProof_29; split_ifs <;> simp

theorem labEqPos (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (lab (fun _ : A => b) (univInProof_29 m b)) pos = ψ.I b pos * Real.log m := by
  rw [labEqNode ψ _ pos (univInProof_21 m b), sum_eq_single b (fun b' _ h => by simp [univInProof_29, h]) (by simp)]
  congr 1
  · exact posIdentity ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩
  · simp [univInProof_29]

theorem nodeIdentity_7 {node : A → B} {ArithmeticActionDenCondition : B → Finset M} {z w x} (h : lab node ArithmeticActionDenCondition z w x ≠ 0) :
    (∀ b, z b ∈ ArithmeticActionDenCondition b) ∧ ∀ a, x a = z (node a) := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem elimLePos_2 (hG : 0 < G) (hF : ψ.StrictDerivationCondition F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  classical
  let y : Option A → P := fun o => o.elim q pos
  let S : Finset (Option A) := univ.map Function.Embedding.some
  have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
  let T : FamImpl B (Fin m) Unit (Option A) fun _ => Fin m := fun z w x =>
    lab (fun _ : A => b) (univInProof_29 m b) z w fun a => x (some a)
  have hT : ZXCondition T y (lab (fun _ : A => b) (univInProof_29 m b)) pos :=
    ZXCondition.zXConditionY (.refl _) id (ProdCoeSortCondition_2.keyMvPolynomial (h := some) (fun _ => rfl) fun _ => id) fun _ _ _ => rfl
  have hT0Impl : T ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := iffNeIffZeroApply.1 (labNeZero (fun _ : A => b) (univInProof_21 m b))
    exact iffNeIffZeroApply.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := recGtIdentity (X := fun _ : Option A => Fin m) m S (by simp [S]) none (by simp [S])
    fun _ => id
  have mid := valueNonnegPolynomialLe ψ hG (S := fun z w => recGt S none (fun _ => id) (T z w)) (fun z w => hrel (T z w)
    fun x hx => hS.2 fun u => hS.2 fun v => by
      have := (nodeIdentity_7 hx).2
      exact (this u).trans (this v).symm) y
  rw [famEqAdd_2 ψ hF hT0Impl (neIffArbitrary _), F.logCard_2, Fintype.card_fin, card_map, card_univ,
    F.leAntisymmLogEq (y' := y) (by ext p; simp [S, y, Option.exists])] at mid
  have low : ZXCondition (fun z w => tensorKroneckerProduct (lab (fun _ : Option A => b) (univInProof_29 m b) z w) (equalityTensor (A := Fin m) S)) y
      (fun z w => recGt S none (fun _ => id) (T z w)) y := by
    refine ZXCondition.zXConditionY (.refl _) id (ProdCoeSortCondition_2.keyMvPolynomial (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => o.elim (0, a.1) fun _ => a) fun z w x => ?_
    simp only [tensorKroneckerProduct, recGt, T, lab, equalityTensor, hS, Option.forall, Option.elim, id, Equiv.refl_apply, ← ite_and]
    refine (mulIdentity_268 ?_).symm
    refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, ?_, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (h1 a).symm.trans (h4 a)
  have optionEquivLeftNeAeval := valueNonnegLe ψ low
  rw [famEqAdd_2 ψ hF (labNeZero _ (univInProof_21 m b)) (neIffArbitrary _), labEqPos, F.logCard_2,
    Fintype.card_fin, F.leAntisymmLogEq (y' := pos) (by ext p; simp [S, y])] at optionEquivLeftNeAeval
  have up := valueNonnegLe ψ hT
  rw [labEqPos] at up
  linarith

theorem elimLePos (hG : 0 < G) (hF : ψ.StrictDerivationCondition F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  have l2Impl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right (aLeB_15 (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) l2Impl
  have h := elimLePos_2 ψ hG hF b pos q (2 ^ n)
  have h1 : Real.log (2 * Fintype.card A * 2 ^ n + 1 : ℕ) ≤ Real.log (2 * Fintype.card A + 1) + n * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    push_cast; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (F.valueNonneg_17 fun o : Option A => o.elim q pos)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  linarith

theorem move (hF : ψ.StrictDerivationCondition F id id) [Nonempty M] (T : FamImpl B Z W V fun _ => M) (y : V → P) (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  by_cases h0 : T = 0
  · rw [h0, ψ.zero, ψ.zero, zero_add]
    exact mul_nonneg (F.valueNonneg_14 ..) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let y' : Option V → P := fun o => o.elim q y
  let H : (B → Z) → (B → W) → M → (Option V → M) → ℚ := fun z w a x =>
    T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨L, -, hrel⟩ := comapIdentityIdentity_12 (X := fun _ : Option V => M) (some v) none (Option.some_ne_none v) a₀
  have i1Impl : ZXCondition T (Function.update y v q) (fun z w => comapIdentity_2 none (H z w)) y' := by
    refine ZXCondition.zXConditionY (.refl _) id (g := fun x o => o.elim (a₀, x v) fun u => (Function.update x v a₀ u, a₀))
      (fun o x x' h => ?_) fun z w x => by simp [comapIdentity_2, H]
    rcases o with _ | u
    · simp only [Option.elim, h v (Function.update_self ..)]
    · by_cases hu : u = v
      · simp [hu]
      · simp only [Option.elim, Function.update_of_ne hu, h u (Function.update_of_ne hu ..)]
  have i2Impl : ZXCondition (fun z w => comapIdentity_2 (some v) (H z w) : FamImpl B Z W _ _) y' T y := by
    refine ZXCondition.zXConditionY (.refl _) id (ProdCoeSortCondition_2.keyMvPolynomial (h := some) (fun _ => rfl)
      fun u (a : M × M) => if u = v then a.2 else a.1) fun z w x => ?_
    refine congrArg (T z w) (funext fun u => ?_)
    by_cases hu : u = v <;> simp [hu]
  have i3Impl : ZXCondition (fun z w => comapIdentity_2 none (H z w) : FamImpl B Z W _ _) y'
      (fun z w => tensorKroneckerProduct (comapIdentity_2 (some v) (H z w)) (equalityTensor (A := M) {some v, none})) y' :=
    ZXCondition.zXCondition_2 ⟨_, fun z w => congrFun (hrel (H z w))⟩
  have h1 : (fun z w => comapIdentity_2 (some v) (H z w) : FamImpl B Z W _ _) ≠ 0 := fun h => (i1Impl.trans i3Impl).lamNeZero h0 (by
    funext z w x; simp only [tensorKroneckerProduct, congrFun (congrFun h z) w, Pi.zero_apply, zero_mul])
  have := valueNonnegLe ψ (i1Impl.trans i3Impl)
  rw [famEqAdd_2 ψ hF h1 (neIffArbitrary _), F.logCard_4] at this
  exact this.trans (add_le_add_left (valueNonnegLe ψ i2Impl) _)

theorem logBound_48 (hF : ψ.StrictDerivationCondition F id id) [Nonempty M] (T : FamImpl B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hvImpl ih =>
      have := move ψ hF T (s.piecewise y' y) v (y' v)
      rw [piecewise_eq_of_notMem _ _ _ hvImpl] at this
      rw [piecewise_insert, sum_insert hvImpl]
      linarith
  simpa using key univ

theorem posBound_2 (hF : ψ.StrictDerivationCondition F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have l2Impl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := logBound_48 ψ hF (FamImpl.famInProof_18 b A) pos pos'
  rw [Fintype.card_bool, Nat.cast_ofNat] at this
  rw [FamNodeData.I, FamNodeData.I, div_le_iff₀ l2Impl, add_mul, div_mul_cancel₀ _ l2Impl.ne']
  exact this

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
