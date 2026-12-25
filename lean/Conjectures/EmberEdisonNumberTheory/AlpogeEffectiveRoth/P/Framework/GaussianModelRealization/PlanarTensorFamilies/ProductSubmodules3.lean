module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.SSupIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (Vleft)

structure kroneckerMapTraceEnd : Type 1 where
  V : Type
  X : V → Type
  [gramInProof : Fintype V]
  [gramInProof_2 : DecidableEq V]
  [hFinitePlaceIdentity : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → EuclideanPlane
  wt : ∀ v, X v → ℝ
  finsuppStrictBound : ℝ

attribute [instance] kroneckerMapTraceEnd.gramInProof kroneckerMapTraceEnd.gramInProof_2 kroneckerMapTraceEnd.hFinitePlaceIdentity

def recInProof_2 (p : EuclideanPlane) : EuclideanPlane := !₂[p 0, -p 1]

namespace kroneckerMapTraceEnd
def zMod_7 (F : Flat) (a : kroneckerMapTraceEnd) : ℝ := (polynomialGNonneg F.toTensorValuation a.y).sSupInProof_2 a.T a.wt + a.finsuppStrictBound
open Classical in
def ex (F : Flat) (G : ℝ) (a : kroneckerMapTraceEnd) : ℝ := if a.T = 0 then 0 else Real.exp (a.zMod_7 F / G)
def supportLeUniv (a : kroneckerMapTraceEnd) (x : ∀ v, a.X v) : ℝ := ∑ v, a.wt v (x v) + a.finsuppStrictBound

def up (a : kroneckerMapTraceEnd) (c : ℝ) : kroneckerMapTraceEnd := { a with finsuppStrictBound := a.finsuppStrictBound + c }
def evalIffShift (a : kroneckerMapTraceEnd) (T : (∀ v, a.X v) → ℚ) : kroneckerMapTraceEnd := { a with T := T }
def leftInvSourceEq (a : kroneckerMapTraceEnd) (y : a.V → EuclideanPlane) (wt : ∀ v, a.X v → ℝ) (finsuppStrictBound : ℝ) : kroneckerMapTraceEnd := { a with y := y, wt := wt, finsuppStrictBound := finsuppStrictBound }
def evalIff (a : kroneckerMapTraceEnd) (t : ℝ) : kroneckerMapTraceEnd := a.leftInvSourceEq (fun v => t • a.y v) (fun v x => t * a.wt v x) (t * a.finsuppStrictBound)
def shift (a : kroneckerMapTraceEnd) (c : EuclideanPlane) : kroneckerMapTraceEnd := a.leftInvSourceEq (fun v => a.y v + c) a.wt a.finsuppStrictBound
def matrixGeneralLinearGroup (a : kroneckerMapTraceEnd) : kroneckerMapTraceEnd := a.leftInvSourceEq (fun v => recInProof_2 (a.y v)) a.wt a.finsuppStrictBound

def mul (a b : kroneckerMapTraceEnd) : kroneckerMapTraceEnd where
  V := a.V ⊕ b.V
  X := Sum.rec a.X b.X
  hFinitePlaceIdentity := Sum.rec a.hFinitePlaceIdentity b.hFinitePlaceIdentity
  T z := a.T (fun v => z (.inl v)) * b.T fun v => z (.inr v)
  y := Sum.elim a.y b.y
  wt := Sum.rec a.wt b.wt
  finsuppStrictBound := a.finsuppStrictBound + b.finsuppStrictBound

open Classical in
def mvPolynomialIdentity {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] (y : V → EuclideanPlane) : kroneckerMapTraceEnd where
  V := V
  X _ := M
  T z := if ∀ u v, z u = z v then 1 else 0
  y := y
  wt _ _ := 0
  finsuppStrictBound := 0

open Classical in
def recGt (a : kroneckerMapTraceEnd) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) :
    kroneckerMapTraceEnd where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  hFinitePlaceIdentity := Sum.rec a.hFinitePlaceIdentity fun _ => inferInstance
  T z := if ∀ p, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  finsuppStrictBound := a.finsuppStrictBound

open Classical in
def recInProof {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    [∀ i l, Fintype (X i l)] (i : ι) (T : (∀ l, X i l) → ℚ) (z : ∀ p : Σ i, L i, Option (X p.1 p.2)) : ℚ :=
  if ∀ j l, j ≠ i → z ⟨j, l⟩ = none then ∑ x, if ∀ l, z ⟨i, l⟩ = some (x l) then T x else 0 else 0

open Classical in
def recInl_2 (a : kroneckerMapTraceEnd) {M : Type} [Fintype M] (v₀ : a.V) (c : a.X v₀ → M) (Y : M → kroneckerMapTraceEnd) : kroneckerMapTraceEnd where
  V := a.V ⊕ Σ m, (Y m).V
  X := Sum.rec a.X fun p => Option ((Y p.1).X p.2)
  hFinitePlaceIdentity := Sum.rec a.hFinitePlaceIdentity fun _ => inferInstance
  T z := a.T (fun v => z (.inl v)) *
    recInProof (X := fun m => (Y m).X) (c (z (.inl v₀))) (Y _).T fun p => z (.inr p)
  y := Sum.elim a.y fun p => (Y p.1).y p.2
  wt := Sum.rec (fun v x => a.wt v x + if h : v = v₀ then (Y (c (h ▸ x))).finsuppStrictBound else 0)
    fun p o => o.elim 0 ((Y p.1).wt p.2)
  finsuppStrictBound := a.finsuppStrictBound

open Classical in
def recInProof_3 (a : kroneckerMapTraceEnd) (v₀ : a.V) (g : a.X v₀ → ℝ) : kroneckerMapTraceEnd :=
  a.leftInvSourceEq a.y (fun v x => a.wt v x + if h : v = v₀ then g (h ▸ x) else 0) a.finsuppStrictBound
end kroneckerMapTraceEnd

structure ZModPlaceHpRecData (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) : Type 1 where
  Z : Type
  [zMod_35 : Fintype Z]
  place : Z → EuclideanPlane
  p : V → Z
  p' : V' → Z
  hp : ∀ v, y v = place (p v)
  hp' : ∀ v, y' v = place (p' v)
  A : Z → (∀ v, X v) → (∀ v, X' v) → 𝕜
  loc : ∀ z x₁ x₂ x₁' x₂', (∀ v, p v = z → x₁ v = x₂ v) → (∀ v, p' v = z → x₁' v = x₂' v) → A z x₁ x₁' = A z x₂ x₂'

attribute [instance] ZModPlaceHpRecData.zMod_35

def kroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases (a b : kroneckerMapTraceEnd) : Prop :=
  ∃ S : ZModPlaceHpRecData ℚ a.X b.X a.y b.y, (∀ x, a.T x = ∑ x', (∏ z, S.A z x x') * b.T x') ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.supportLeUniv x ≤ b.supportLeUniv x'

def kroneckerMapTraceEnd.ZXCondition : kroneckerMapTraceEnd → kroneckerMapTraceEnd → Prop := Relation.ReflTransGen kroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases

def kroneckerMapTraceEnd.TotalDegreeTopCondition (a b : kroneckerMapTraceEnd) : Prop :=
  ∃ (S : ZModPlaceHpRecData (Polynomial ℚ) a.X b.X a.y b.y) (e : ℕ),
    (∀ x, ∀ i ≤ e, (∑ x', (∏ z, S.A z x x') * Polynomial.C (b.T x')).coeff i = if i = e then a.T x else 0) ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.supportLeUniv x ≤ b.supportLeUniv x'

structure mvPolynomialMatrix (A : Type) : Type 1 where
  L : Type
  X : L → Type
  [blankInProof_4 : Fintype L]
  [blankInProof_3 : DecidableEq L]
  [hFinitePlaceIdentity : ∀ l, Fintype (X l)]
  T : A → (∀ l, X l) → ℚ
  d : L → EuclideanPlane
  wt : ∀ l, X l → ℝ
  finsuppStrictBound : ℝ

attribute [instance] mvPolynomialMatrix.blankInProof_4 mvPolynomialMatrix.blankInProof_3 mvPolynomialMatrix.hFinitePlaceIdentity

namespace mvPolynomialMatrix
variable {A B : Type}
def idealMembership (e : mvPolynomialMatrix A) : ℝ := ⨆ l, ‖e.d l‖
def supportLeUniv (e : mvPolynomialMatrix A) (x : ∀ l, e.X l) : ℝ := ∑ l, e.wt l (x l) + e.finsuppStrictBound
def up (e : mvPolynomialMatrix A) (c : ℝ) : mvPolynomialMatrix A := { e with finsuppStrictBound := e.finsuppStrictBound + c }
def evalIff (e : mvPolynomialMatrix A) (t : ℝ) : mvPolynomialMatrix A :=
  { e with d := fun l => t • e.d l, wt := fun l x => t * e.wt l x, finsuppStrictBound := t * e.finsuppStrictBound }
def matrixGeneralLinearGroup (e : mvPolynomialMatrix A) : mvPolynomialMatrix A := { e with d := fun l => recInProof_2 (e.d l) }
def comapSubmodule (e : mvPolynomialMatrix A) (f : B → A) : mvPolynomialMatrix B := { e with T := fun b => e.T (f b) }

open Classical in
def subInProof_9 (A : Type) [Fintype A] : mvPolynomialMatrix A where
  L := Unit
  X _ := A
  T ω z := if z () = ω then 1 else 0
  d _ := 0
  wt _ _ := 0
  finsuppStrictBound := 0

def mul (e : mvPolynomialMatrix A) (e' : mvPolynomialMatrix B) : mvPolynomialMatrix (A × B) where
  L := e.L ⊕ e'.L
  X := Sum.rec e.X e'.X
  hFinitePlaceIdentity := Sum.rec e.hFinitePlaceIdentity e'.hFinitePlaceIdentity
  T ω z := e.T ω.1 (fun l => z (.inl l)) * e'.T ω.2 fun l => z (.inr l)
  d := Sum.elim e.d e'.d
  wt := Sum.rec e.wt e'.wt
  finsuppStrictBound := e.finsuppStrictBound + e'.finsuppStrictBound

open Classical in
def productSubmodules {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, mvPolynomialMatrix (A p)) : mvPolynomialMatrix (∀ p, A p) where
  L := Σ p, (e p).L
  X l := (e l.1).X l.2
  T ω z := ∏ p, (e p).T (ω p) fun l => z ⟨p, l⟩
  d l := (e l.1).d l.2
  wt l := (e l.1).wt l.2
  finsuppStrictBound := ∑ p, (e p).finsuppStrictBound

open Classical in
def detEqFromCols {ι : Type} [Fintype ι] (a : ι → mvPolynomialMatrix A) : mvPolynomialMatrix (ι × A) where
  L := Option (Σ i, (a i).L)
  X := Option.rec ι fun p => Option ((a p.1).X p.2)
  hFinitePlaceIdentity := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω.1 then kroneckerMapTraceEnd.recInProof (X := fun i => (a i).X) ω.1 ((a ω.1).T ω.2) fun p => z (some p) else 0
  d := fun o => o.elim 0 fun p => (a p.1).d p.2
  wt := Option.rec (fun i => (a i).finsuppStrictBound) fun p o => o.elim 0 ((a p.1).wt p.2)
  finsuppStrictBound := 0

def MatrixTranslateIsSymmPhaseCases (e e' : mvPolynomialMatrix A) : Prop :=
  (∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) ∧ ∃ S : ZModPlaceHpRecData ℚ e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', (∏ z, S.A z x x') * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → e.supportLeUniv x ≤ e'.supportLeUniv x'

def ZXCondition : mvPolynomialMatrix A → mvPolynomialMatrix A → Prop := Relation.ReflTransGen MatrixTranslateIsSymmPhaseCases
def Eqv (e e' : mvPolynomialMatrix A) : Prop := e.ZXCondition e' ∧ e'.ZXCondition e
def MvPolynomialLenData [Fintype A] (e : mvPolynomialMatrix A) : Prop := e.Eqv (subInProof_9 A)
end mvPolynomialMatrix

def integralIdentityIdentity_2 {A B : Type} [Fintype A] [Fintype B] (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) : kroneckerMapTraceEnd where
  V := t.L ⊕ u.L
  X := Sum.rec t.X u.X
  hFinitePlaceIdentity := Sum.rec t.hFinitePlaceIdentity u.hFinitePlaceIdentity
  T z := ∑ β, ∑ α, k β α * t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)
  y := Sum.elim (fun l => t.d l + !₂[0, s]) u.d
  wt := Sum.rec t.wt u.wt
  finsuppStrictBound := t.finsuppStrictBound + u.finsuppStrictBound

open Classical in
def evalEqZero {A : Type} [Fintype A] (s : ℝ) (t u : mvPolynomialMatrix A) : kroneckerMapTraceEnd :=
  (integralIdentityIdentity_2 s t u fun β α => if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A)))

open Classical in
def adjoinIdentity {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A)
    (m : Matrix κ ι ℚ) : kroneckerMapTraceEnd :=
  (integralIdentityIdentity_2 s (mvPolynomialMatrix.detEqFromCols b) (mvPolynomialMatrix.detEqFromCols a) fun β α => if β.2 = α.2 then m β.1 α.1 else 0).up
    (-(s * Real.log (Fintype.card A)))

def mvPolynomialMatrix.mvPolynomialInProof_4 (F : Flat) {A : Type} [Fintype A] (τ : mvPolynomialMatrix A) : ℝ := (evalEqZero 0 τ (mvPolynomialMatrix.subInProof_9 A)).zMod_7 F

def TagMatrixCondition_3 (F : Flat) {S C R : Type} (𝒰 : Filter S) {A : S → Type} [∀ σ, Fintype (A σ)] (s : ℝ)
    (u : C → ∀ σ, mvPolynomialMatrix (A σ)) (t : R → ∀ σ, mvPolynomialMatrix (A σ)) (r : CardMonoCondition C R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    Tendsto (fun σ => (adjoinIdentity s (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m).ex F s) 𝒰 (𝓝 (r.N b a m))

def TendstoIdealMembershipCondition {S C : Type} (𝒰 : Filter S) {A : S → Type} (u : C → ∀ σ, mvPolynomialMatrix (A σ)) : Prop :=
  ∀ c, Tendsto (fun σ => (u c σ).idealMembership) 𝒰 (𝓝 0)

end ArithmeticProofFramework.FlatRealization
