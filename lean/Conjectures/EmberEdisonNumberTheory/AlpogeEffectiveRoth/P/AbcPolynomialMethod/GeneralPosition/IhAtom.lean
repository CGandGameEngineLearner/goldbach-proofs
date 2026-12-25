module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.OnePointZMod

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules

inductive submoduleInProof_6 (α : Type)
  | atom (a : α)
  | sup (x y : submoduleInProof_6 α)
  | inf (x y : submoduleInProof_6 α)

namespace submoduleInProof_6
variable {α β γ : Type}
instance : Max (submoduleInProof_6 α) := ⟨sup⟩
instance : Min (submoduleInProof_6 α) := ⟨inf⟩
def eval {L : Type*} [Lattice L] (f : α → L) : submoduleInProof_6 α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f
def accCard (f : α → submoduleInProof_6 β) : submoduleInProof_6 α → submoduleInProof_6 β
  | atom a => f a
  | sup x y => sup (x.accCard f) (y.accCard f)
  | inf x y => inf (x.accCard f) (y.accCard f)
def map (f : α → β) (x : submoduleInProof_6 α) : submoduleInProof_6 β := x.accCard fun a => atom (f a)
def ForAllDataInProof (q : α → Prop) : submoduleInProof_6 α → Prop
  | atom a => q a
  | sup x y => x.ForAllDataInProof q ∧ y.ForAllDataInProof q
  | inf x y => x.ForAllDataInProof q ∧ y.ForAllDataInProof q
def submoduleInProof_45 (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) : submoduleInProof_6 α := l.foldr sup x₀
def submoduleInProof_118 (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) : submoduleInProof_6 α := l.foldr inf x₀

section ihInProof_4
variable {L : Type*} [Lattice L] (f : α → L)
@[simp] theorem atomIdentity (a : α) : (atom a).eval f = f a := rfl
@[simp] theorem evalIdentity_23 (x y : submoduleInProof_6 α) : (x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
@[simp] theorem evalIdentity_20 (x y : submoduleInProof_6 α) : (x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl
@[simp] theorem atomIff (q : α → Prop) (a : α) : (atom a).ForAllDataInProof q ↔ q a := Iff.rfl
@[simp] theorem atomIdentity_2 (g : α → submoduleInProof_6 β) (a : α) : (atom a).accCard g = g a := rfl
@[simp] theorem accCardIdentity_3 (g : α → submoduleInProof_6 β) (x y : submoduleInProof_6 α) : (x ⊔ y).accCard g = x.accCard g ⊔ y.accCard g := rfl
@[simp] theorem accCardIdentity_2 (g : α → submoduleInProof_6 β) (x y : submoduleInProof_6 α) : (x ⊓ y).accCard g = x.accCard g ⊓ y.accCard g := rfl
theorem evalIdentity_8 (h : β → L) (g : α → submoduleInProof_6 β) (x : submoduleInProof_6 α) : (x.accCard g).eval h = x.eval fun a => (g a).eval h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) ih ih'
theorem evalIdentity_17 (h : β → L) (g : α → β) (x : submoduleInProof_6 α) : (x.map g).eval h = x.eval (h ∘ g) := evalIdentity_8 h _ x
theorem accCardIdentity (g : α → submoduleInProof_6 β) (h : β → submoduleInProof_6 γ) (x : submoduleInProof_6 α) : (x.accCard g).accCard h = x.accCard fun a => (g a).accCard h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ sup ih ih'
  | inf x y ih ih' => exact congrArg₂ inf ih ih'
theorem ForAllDataInProof.mono {q q' : α → Prop} (h : ∀ a, q a → q' a) {x : submoduleInProof_6 α} (hx : x.ForAllDataInProof q) : x.ForAllDataInProof q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem ForAllDataInProof.accCard {q : α → Prop} {q' : β → Prop} {g : α → submoduleInProof_6 β} (h : ∀ a, q a → (g a).ForAllDataInProof q') {x : submoduleInProof_6 α}
    (hx : x.ForAllDataInProof q) : (x.accCard g).ForAllDataInProof q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem ForAllDataInProof.evalBoundInProof_2 {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : submoduleInProof_6 α}
    (hx : x.ForAllDataInProof fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact hs _ (ih hx.1) _ (ih' hx.2)
  | inf x y ih ih' => exact hi _ (ih hx.1) _ (ih' hx.2)
theorem forAllData (q : α → Prop) (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) : (submoduleInProof_45 x₀ l).ForAllDataInProof q ↔ x₀.ForAllDataInProof q ∧ ∀ x ∈ l, x.ForAllDataInProof q := by
  induction l with
  | nil => simp [submoduleInProof_45]
  | cons y l ih => simp only [submoduleInProof_45, List.foldr_cons, ForAllDataInProof, List.forall_mem_cons] at ih ⊢; tauto
theorem submoduleIffForAllData (q : α → Prop) (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) : (submoduleInProof_118 x₀ l).ForAllDataInProof q ↔ x₀.ForAllDataInProof q ∧ ∀ x ∈ l, x.ForAllDataInProof q := by
  induction l with
  | nil => simp [submoduleInProof_118]
  | cons y l ih => simp only [submoduleInProof_118, List.foldr_cons, ForAllDataInProof, List.forall_mem_cons] at ih ⊢; tauto
theorem submoduleIffEval {x₀ : submoduleInProof_6 α} {l : List (submoduleInProof_6 α)} {b : L} :
    (submoduleInProof_45 x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l with
  | nil => simp [submoduleInProof_45]
  | cons y l ih => simp only [submoduleInProof_45, List.foldr_cons, eval, sup_le_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem submoduleIffEval_2 {x₀ : submoduleInProof_6 α} {l : List (submoduleInProof_6 α)} {b : L} :
    b ≤ (submoduleInProof_118 x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l with
  | nil => simp [submoduleInProof_118]
  | cons y l ih => simp only [submoduleInProof_118, List.foldr_cons, eval, le_inf_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem submoduleIdentity_34 (g : α → submoduleInProof_6 β) (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) :
    (submoduleInProof_45 x₀ l).accCard g = submoduleInProof_45 (x₀.accCard g) (l.map (accCard g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sup _) ih
theorem submoduleIdentity_52 (g : α → submoduleInProof_6 β) (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) :
    (submoduleInProof_118 x₀ l).accCard g = submoduleInProof_118 (x₀.accCard g) (l.map (accCard g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (inf _) ih
end ihInProof_4
end submoduleInProof_6

abbrev Pt (A : Type) := Fin 7 → A
abbrev FamElimInrDepNilData (n : ℕ) := Option (Fin 6 × Fin n)
def FamElimInrDepNilData.submatrixIdentity {n : ℕ} : FamElimInrDepNilData n → Fin 7
  | none => 6
  | some q => q.1.castSucc
def FamElimInrDepNilData.matrixDep {n : ℕ} : FamElimInrDepNilData n → ℕ
  | none => 0
  | some q => q.2
abbrev matrixInProof_2 (n : ℕ) := FamElimInrDepNilData n × Bool
abbrev submoduleInProof_3 (n : ℕ) := matrixInProof_2 n × Fin n → ℝ≥0

def finrankIdentity {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : Pt A) (E : matrixInProof_2 n → M) : matrixInProof_2 n → M
  | (β, false) => E (β, false) + y β.submatrixIdentity • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : FamElimInrDepNilData n → ℝ≥0) : submoduleInProof_3 n := fun q =>
  if (q.2 : ℕ) = q.1.1.matrixDep then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def subgroupEquivEval (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : FamElimInrDepNilData n => β.submatrixIdentity ∈ T).card

structure DepTightData (V : Type) (n : ℕ) where
  y : V
  s : FamElimInrDepNilData n → ℝ≥0
  t : FamElimInrDepNilData n → ℝ≥0
  β : ℝ
def DepTightData.map {V V' : Type} {n : ℕ} (f : V → V') (x : DepTightData V n) : DepTightData V' n := ⟨f x.y, x.s, x.t, x.β⟩
def DepTightData.ElimInrCondition_2 {V : Type} {n : ℕ} (x : DepTightData V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def prodGt_2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} (ζ : Ultralimits.BotStepLinesCases W n)
    (E : matrixInProof_2 n → Ultralimits.MixedSampleSpace → ZMod (p ^ n)) (σ : ℝ) (x : DepTightData (Pt (ZMod (p ^ n))) n) : W.M.Sub Unit :=
  (ζ (finrankIdentity x.y E) (wt x.s x.t)).step (x.β * σ)

inductive IhCases (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
def IhCases.map {V V' : Type} (f : V → V') : IhCases V → IhCases V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
def IhCases.SubringLamCondition {V : Type} : IhCases V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ

structure UltrafilterTendstoAtTopRepData where
  A : ℝ
  ε : ℝ
  cartanMatrixPosDef : 0 < A
  ε_pos : 0 < ε

namespace UltrafilterTendstoAtTopRepData
variable (s : UltrafilterTendstoAtTopRepData) (n : ℕ) {V : Type} [Zero V]
def N : ℝ := s.ε / s.A
theorem valuePos_7 : 0 < s.N := div_pos s.ε_pos s.cartanMatrixPosDef
def integralIdentity (β : FamElimInrDepNilData n) (α : ℝ) : DepTightData V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def aevalEqRange (ω : Fin 7 → ℝ≥0) (γ : ℝ) : DepTightData V n := ⟨0, 0, fun β => ω β.submatrixIdentity, γ * s.N⟩
def isOpenMemTarget (z : V) (T : Finset (Fin 7)) (θ : ℝ) : DepTightData V n :=
  ⟨z, fun β => if β.submatrixIdentity ∈ T then 1 else 0, 0, subgroupEquivEval n T * s.A - θ * s.N⟩
def M : submoduleInProof_6 (DepTightData V n) :=
  .submoduleInProof_118 (.atom (integralIdentity n none s.A)) ((Finset.univ : Finset (FamElimInrDepNilData n)).toList.map fun β =>
    .atom (integralIdentity n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
def idealMvPowerSeries : submoduleInProof_6 (DepTightData V n) :=
  s.M n ⊓ .submoduleInProof_45 (.atom (s.aevalEqRange n 1 1)) ((Finset.univ : Finset (FamElimInrDepNilData n)).toList.map fun β =>
    .atom (integralIdentity n β (s.A + s.ε * s.N)))
def S : IhCases V → submoduleInProof_6 (DepTightData V n)
  | .t z T θ => (s.M n ⊓ .atom (s.isOpenMemTarget n z T θ)) ⊔ s.idealMvPowerSeries n
  | .c ω γ => (s.M n ⊓ .atom (s.aevalEqRange n ω γ)) ⊔ s.idealMvPowerSeries n
end UltrafilterTendstoAtTopRepData

end ArithmeticProofFramework.PrimePowerModules
