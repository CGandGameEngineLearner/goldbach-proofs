module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ElimPos2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.EquivalenceLoc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type}

abbrev Q (D : NodePosSigmaData B) : Type := D.A ⊕ D.J ⊕ D.J

def mulEqZero (D : NodePosSigmaData B) : Q D → B := Sum.elim D.node (Sum.elim D.nodeDist D.nodeDist)

def elimInProof_24 (D : NodePosSigmaData B) : Q D → Option D.C := Sum.elim D.optionInProof (Sum.elim (fun j => some (D.hMap_45 j)) fun _ => none)

variable {D : NodePosSigmaData B}

def ElimCondition_4 (H : Finset D.C) (q : Q D) : Prop := ∃ i ∈ H, elimInProof_24 D q = some i

def ValuationConditionConjCondition (H : Finset D.C) (q : Q D) : Prop := ElimCondition_4 H q ∨ (q.isLeft ∧ D.pt (mulEqZero D q) = true)

theorem notElimCondition (q : Q D) : ¬ElimCondition_4 ∅ q := fun ⟨_, h, _⟩ => notMem_empty _ h

theorem elimConditionIffElim_2 {H : Finset D.C} {i : D.C} {q : Q D} :
    ElimCondition_4 (insert i H) q ↔ elimInProof_24 D q = some i ∨ ElimCondition_4 H q := by simp [ElimCondition_4]

theorem elimConditionIffElim {i : D.C} {q : Q D} : ElimCondition_4 {i} q ↔ elimInProof_24 D q = some i := by simp [ElimCondition_4]

theorem notElimCondition_2 {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : elimInProof_24 D q = some i) :
    ¬ElimCondition_4 H q := fun ⟨_, h, e⟩ => hi (Option.some.inj (e.symm.trans hq) ▸ h)

section good
variable [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀)
include hD

omit [Fintype B] in
theorem nodeDistIdentity (j : D.J) : D.nodeDist j = D.hMap_27 (D.hMap_45 j) := hD.hNodeIdentity _ _ (hD.hOptionIdentity j)

omit [Fintype B] in
theorem elimInProof_59 {i : D.C} : ∀ {q : Q D}, elimInProof_24 D q = some i → mulEqZero D q = D.hMap_27 i
  | .inl a, h => hD.hNodeIdentity a i h
  | .inr (.inl j), h => (nodeDistIdentity hD j).trans (congrArg D.hMap_27 (Option.some.inj h))
  | .inr (.inr _), h => nomatch h

omit [Fintype B] in
theorem notElimFalseNeTrue {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : elimInProof_24 D q = some i) :
    ¬ValuationConditionConjCondition H q := by
  rintro (h | ⟨-, h⟩)
  · exact notElimCondition_2 hi hq h
  · rw [elimInProof_59 hD hq, hD.hFalseIdentity] at h
    exact Bool.false_ne_true h

end good

variable (t : SignTypeValCondition D Z W)

abbrev ContinuousDifferentiableCondition : Type := (B → t.FrameCondition) × (D.J → t.TrdegOverCondition)
abbrev PriorityBleLeOfBleEqTrueBleClass : Type := t.FrameCondition × t.TrdegOverCondition
abbrev PostCarrier : Type := ∀ j, t.Dc j

def locInProof_2 : Q D → ContinuousDifferentiableCondition t → PriorityBleLeOfBleEqTrueBleClass t
  | .inl a, e => (e.1 (D.node a), Classical.arbitrary _)
  | .inr (.inl j), e => (e.1 (D.nodeDist j), e.2 j)
  | .inr (.inr j), e => (Classical.arbitrary _, e.2 j)

def post : Q D → PriorityBleLeOfBleEqTrueBleClass t → PostCarrier t → ℚ
  | .inr (.inl j), k, o => t.η j k.1 (o j) k.2
  | _, _, _ => 1

open Classical in
def evalEqUniv (a : Prop) (q : Q D) (k x : PriorityBleLeOfBleEqTrueBleClass t) (o : PostCarrier t) : ℚ := if a then post t q k o else adjoinEqTop (x = k)

theorem postIdentity {a : Prop} (h : a) (q : Q D) (k x : PriorityBleLeOfBleEqTrueBleClass t) (o : PostCarrier t) : evalEqUniv t a q k x o = post t q k o :=
  ite_eq_left h

theorem iteEqRightEq {a : Prop} (h : ¬a) (q : Q D) (k x : PriorityBleLeOfBleEqTrueBleClass t) (o : PostCarrier t) : evalEqUniv t a q k x o = adjoinEqTop (x = k) :=
  ite_eq_right h

def cardLeN (a : Prop) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → PriorityBleLeOfBleEqTrueBleClass t) (o : PostCarrier t) : ℚ :=
  evalEqUniv t a q (k ι₀) (x ι₀) o * adjoinEqTop (∀ ι, ι ≠ ι₀ → x ι = k ι)

theorem exactsEq {a : Prop} (h : ¬a) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → PriorityBleLeOfBleEqTrueBleClass t) (o : PostCarrier t) :
    cardLeN t a q ι₀ k x o = adjoinEqTop (x = k) := by
  rw [cardLeN, iteEqRightEq t h, ← submoduleEqMul]
  refine propextExactsEq ⟨fun ⟨h₀, h₁⟩ => funext fun ι => ?_, fun e => by simp [e]⟩
  by_cases hι : ι = ι₀
  exacts [hι ▸ h₀, h₁ ι hι]

def elimElimCondition (V : Type) (H : Finset D.C) : V ⊕ Q D → ContinuousDifferentiableCondition t → PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t → ℚ :=
  Sum.elim (fun _ _ _ => 1) fun q e x => evalEqUniv t (ElimCondition_4 H q) q (locInProof_2 t q e) x.1 x.2

def evalIdentity_2 [Fintype B] [DecidableEq B] (V : Type) [Fintype V] (H : Finset D.C) : (V ⊕ Q D → PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) → ℚ :=
  mvPowerSeriesDvdDiagonal (fun _ => 1) (elimElimCondition t V H)

section swap
variable [DecidableEq Z₀] (c : B → Option Z₀)

def finsuppDomLCongr (e : ContinuousDifferentiableCondition t × (Z₀ → ContinuousDifferentiableCondition t)) : ContinuousDifferentiableCondition t × (Z₀ → ContinuousDifferentiableCondition t) :=
  ((fun b => (c b).elim (e.1.1 b) fun ι => (e.2 ι).1 b,
      fun j => (c (D.nodeDist j)).elim (e.1.2 j) fun ι => (e.2 ι).2 j),
    fun ι => (fun b => if c b = some ι then e.1.1 b else (e.2 ι).1 b,
      fun j => if c (D.nodeDist j) = some ι then e.1.2 j else (e.2 ι).2 j))

theorem eIdentity_17 (e : ContinuousDifferentiableCondition t × (Z₀ → ContinuousDifferentiableCondition t)) : finsuppDomLCongr t c (finsuppDomLCongr t c e) = e := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) (funext fun j => ?_))
    (funext fun ι => Prod.ext (funext fun b => ?_) (funext fun j => ?_))
  · cases h : c b <;> simp [finsuppDomLCongr, h]
  · cases h : c (D.nodeDist j) <;> simp [finsuppDomLCongr, h]
  · by_cases h : c b = some ι <;> simp [finsuppDomLCongr, h]
  · by_cases h : c (D.nodeDist j) = some ι <;> simp [finsuppDomLCongr, h]

theorem locEqElim (e : ContinuousDifferentiableCondition t × (Z₀ → ContinuousDifferentiableCondition t)) (q : Q D) :
    locInProof_2 t q (finsuppDomLCongr t c e).1 = (c (mulEqZero D q)).elim (locInProof_2 t q e.1) fun ι => locInProof_2 t q (e.2 ι) := by
  rcases q with a | j | j
  · cases h : c (D.node a) <;> simp [locInProof_2, finsuppDomLCongr, mulEqZero, h]
  · cases h : c (D.nodeDist j) <;> simp [locInProof_2, finsuppDomLCongr, mulEqZero, h]
  · cases h : c (D.nodeDist j) <;> simp [locInProof_2, finsuppDomLCongr, mulEqZero, h]

theorem locIdentity_25 (e : ContinuousDifferentiableCondition t × (Z₀ → ContinuousDifferentiableCondition t)) (q : Q D) (ι : Z₀) :
    locInProof_2 t q ((finsuppDomLCongr t c e).2 ι) = if c (mulEqZero D q) = some ι then locInProof_2 t q e.1 else locInProof_2 t q (e.2 ι) := by
  rcases q with a | j | j
  · by_cases h : c (D.node a) = some ι <;> simp [locInProof_2, finsuppDomLCongr, mulEqZero, h]
  · by_cases h : c (D.nodeDist j) = some ι <;> simp [locInProof_2, finsuppDomLCongr, mulEqZero, h]
  · by_cases h : c (D.nodeDist j) = some ι <;> simp [locInProof_2, finsuppDomLCongr, mulEqZero, h]

theorem locEqUpdate (e : ContinuousDifferentiableCondition t × (Z₀ → ContinuousDifferentiableCondition t)) (q : Q D) {ι : Z₀} (h : c (mulEqZero D q) = some ι) :
    (fun ι' => locInProof_2 t q ((finsuppDomLCongr t c e).2 ι')) =
      Function.update (fun ι' => locInProof_2 t q (e.2 ι')) ι (locInProof_2 t q e.1) := by
  funext ι'
  rw [locIdentity_25, h, Function.update_apply]
  simp only [Option.some.injEq, eq_comm]

theorem locIdentity_16 (e : ContinuousDifferentiableCondition t × (Z₀ → ContinuousDifferentiableCondition t)) (q : Q D) (h : c (mulEqZero D q) = none) :
    (fun ι' => locInProof_2 t q ((finsuppDomLCongr t c e).2 ι')) = fun ι' => locInProof_2 t q (e.2 ι') := by
  funext ι'
  rw [locIdentity_25, h, ite_eq_right (by simp)]

def toFunInvFun_5 {G : Type} (c : G → B → Option Z₀) :
    (G × (Z₀ → ContinuousDifferentiableCondition t)) × ContinuousDifferentiableCondition t ≃ ContinuousDifferentiableCondition t × G × (Z₀ → ContinuousDifferentiableCondition t) where
  toFun h := ((finsuppDomLCongr t (c h.1.1) (h.2, h.1.2)).1, h.1.1, (finsuppDomLCongr t (c h.1.1) (h.2, h.1.2)).2)
  invFun h := ((h.2.1, (finsuppDomLCongr t (c h.2.1) (h.1, h.2.2)).2), (finsuppDomLCongr t (c h.2.1) (h.1, h.2.2)).1)
  left_inv h := by simp only [Prod.mk.eta, eIdentity_17]
  right_inv h := by simp only [Prod.mk.eta, eIdentity_17]

theorem updateInProof_3 (x k : Z₀ → PriorityBleLeOfBleEqTrueBleClass t) (ι : Z₀) (y : PriorityBleLeOfBleEqTrueBleClass t) :
    adjoinEqTop (Function.update x ι y = k) = adjoinEqTop (y = k ι) * adjoinEqTop (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [← submoduleEqMul, Function.update_eq_iff]

theorem updateInProof_5 (x k : Z₀ → PriorityBleLeOfBleEqTrueBleClass t) (ι : Z₀) (y l : PriorityBleLeOfBleEqTrueBleClass t) :
    adjoinEqTop (∀ ι', ι' ≠ ι → Function.update x ι y ι' = Function.update k ι l ι') =
      adjoinEqTop (∀ ι', ι' ≠ ι → x ι' = k ι') :=
  propextExactsEq (forall₂_congr fun ι' h => by rw [Function.update_of_ne h, Function.update_of_ne h])

theorem updateInProof_7 (x k : Z₀ → PriorityBleLeOfBleEqTrueBleClass t) (ι : Z₀) (y l : PriorityBleLeOfBleEqTrueBleClass t) :
    adjoinEqTop (Function.update x ι y = Function.update k ι l) = adjoinEqTop (y = l) * adjoinEqTop (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [updateInProof_3, Function.update_self]
  exact congrArg _ (propextExactsEq (forall₂_congr fun ι' h => by rw [Function.update_of_ne h]))

theorem updateEqMul (a : Prop) (q : Q D) {ι₀ ι : Z₀} (h : ι₀ ≠ ι) (k x : Z₀ → PriorityBleLeOfBleEqTrueBleClass t) (y l : PriorityBleLeOfBleEqTrueBleClass t) (o : PostCarrier t) :
    adjoinEqTop (x ι = k ι) * cardLeN t a q ι₀ (Function.update k ι l) (Function.update x ι y) o =
      cardLeN t a q ι₀ k x o * adjoinEqTop (y = l) := by
  rw [cardLeN, cardLeN, Function.update_of_ne h, Function.update_of_ne h, mul_left_comm, mul_assoc, ← submoduleEqMul,
    ← submoduleEqMul]
  congr 1
  refine propextExactsEq ⟨fun ⟨h₁, h₂⟩ => ⟨fun ι' h' => ?_, by simpa using h₂ ι h.symm⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁ ι h.symm, fun ι' h' => ?_⟩⟩
  · by_cases e : ι' = ι
    · exact e ▸ h₁
    · simpa [e] using h₂ ι' h'
  · by_cases e : ι' = ι
    · simp [e, h₂]
    · simp [e, h₁ ι' h']

end swap

variable (X X₀ Z₀ W₀) in
abbrev PostCarrier_2 : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (Z₀ → ContinuousDifferentiableCondition t)

variable (Z₀ W₀) in
abbrev submoduleInProof : Type := (Z₀ × W₀) × (Z₀ → PriorityBleLeOfBleEqTrueBleClass t) × PostCarrier t

def gen (hz a : Prop) (q : Q D) (ι₀ : Z₀) (w : W₀) (k : Z₀ → PriorityBleLeOfBleEqTrueBleClass t) (x : submoduleInProof Z₀ W₀ t) : ℚ :=
  adjoinEqTop (q.isLeft → x.1.2 = w) * adjoinEqTop (hz → x.1.1 = ι₀) * cardLeN t a q ι₀ k x.2.1 x.2.2

def submoduleInProof_167 (hz a : Q D → Prop) (ι₀ : Q D → (B → Z₀) → Z₀) :
    ∀ p, PostCarrier_2 Z₀ W₀ X X₀ t → setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => submoduleInProof Z₀ W₀ t) p → ℚ
  | .inl v, h, x => adjoinEqTop (x = h.1.1 v)
  | .inr q, h, x => gen t (hz q) (a q) q (ι₀ q h.1.2.1) (h.1.2.2 (mulEqZero D q)) (fun ι => locInProof_2 t q (h.2 ι)) x

variable [Fintype B] [DecidableEq B] [Fintype Z]

def postInProof (T : FamImpl B Z W V X) (l : B → t.FrameCondition) : (∀ v, X v) → ℚ :=
  T.fderivEqMul (fun b => t.u b (l b)) fun b => t.θ b (l b)

variable (T : FamImpl B Z W V X) (T₀ : FamImpl B Z₀ W₀ V X₀)

def wt (s : B → Finset Z₀) (h : PostCarrier_2 Z₀ W₀ X X₀ t) : ℚ :=
  adjoinEqTop (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    postInProof t T (fun b => (h.2 (h.1.2.1 b)).1 b) fun v => (h.1.1 v).1)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype W₀]

def submoduleInProof_149 (s : B → Finset Z₀) (H : Finset D.C) :
    (∀ p, setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => submoduleInProof Z₀ W₀ t) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (wt t T T₀ s) (submoduleInProof_167 t (ValuationConditionConjCondition H) (ElimCondition_4 H) fun q z => z (mulEqZero D q))

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
