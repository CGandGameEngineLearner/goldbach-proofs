import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
Pure signature-only reserve base (M01/M02) for `SAV.MX.Theory` (`p281`):
- `Taylor.idx`, `Taylor.weights` (monomial packet indices)
- `Unipotent`, `revertIter`, `revert` (formal reversion)
- `Adm`, `AdmKit`, `Params.inc`, `Params.axis`, `PathKit`
- `baseSlack`, `Budget`, `evalRate`, `Atom`, `atom`, `columns`, `frame`, `frameEval`,
  `packetPoint`, `pathPoint`, `packet`, `pathPacket`, `staticEval`, `pathEval`, `atomEval`,
  `AtomBound`, `GrowthProps`, `evalSlack`, `EvalKit`
- `HasRI`, `Short`, `wordSeries`, `wordEval`, `WordKit`, `WordLocalKit`, `GridRIKit`, `RIKit`

Directly imports `ClosureShaAvArenaV2` and `ClosureShaAvApproxBaseV1`.
Zero duplicate `PV`, `AV`, `ArenaV`, `DynData`, `Pole`, `NNData`, `Params`, `Inf`, or `Arc`.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxBaseV1

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvApproxBaseV1
open Filter MvPowerSeries

/-! ## Taylor Packet Indices (ShaAV.Taylor.Index) -/

namespace Taylor

variable {σ : Type*} (w : σ → ℕ) (n : ℕ)

/-- Monomial indices of weight at most `n`. -/
structure idx where
  val : σ →₀ ℕ
  property : val.weight w ≤ n

namespace idx

lemma ext' {w : σ → ℕ} {n : ℕ} {a b : idx w n} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

def equivSubtype : idx w n ≃ {d : σ →₀ ℕ // d.weight w ≤ n} where
  toFun a := ⟨a.val, a.property⟩
  invFun d := ⟨d.val, d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {w n}

instance : CoeOut (idx w n) (σ →₀ ℕ) := ⟨val⟩

lemma val_injective : Function.Injective (val : idx w n → _) :=
  fun _ _ h => idx.ext' h

instance [DecidableEq σ] : DecidableEq (idx w n) :=
  fun _ _ => decidable_of_iff _ val_injective.eq_iff

instance : Zero (idx w n) := ⟨⟨0, by simp⟩⟩

instance : Inhabited (idx w n) := ⟨0⟩

lemma finite [Finite σ] (hw : ∀ i, 0 < w i) : Finite (idx w n) := by
  have : Finite {d : σ →₀ ℕ // d.weight w ≤ n} :=
    Finsupp.finite_of_nat_weight_le w (fun i => (hw i).ne') n
  exact Finite.of_equiv _ (equivSubtype w n).symm

instance [Finite σ] [h : Fact (∀ i, 0 < w i)] : Fintype (idx w n) :=
  @Fintype.ofFinite _ (finite h.out)

end idx

/-- Standard weights: 1 in the curve direction `z`, `e` in other directions. -/
def weights (z : σ) (e : ℕ) : σ → ℕ :=
  by classical exact fun i => if i = z then 1 else e

end Taylor

/-! ## Currying, Arc Substitution, and Formal Reversion (MX.Path.{Curry,Arc,Formal}) -/

def unpairSeries {σ τ R : Type*} [CommRing R] (f : MvPowerSeries (σ ⊕ τ) R) :
    MvPowerSeries τ (MvPowerSeries σ R) :=
  fun b a => coeff (a.sumElim b) f

private lemma unpair_C {σ τ R : Type*} [CommRing R] (r : R) :
    unpairSeries (σ := σ) (τ := τ) (C r) = C (C r) := by
  classical
  ext b a
  change coeff (a.sumElim b) (C r) = coeff a (coeff b (C (C r)))
  rw [coeff_C, coeff_C]
  have h : a.sumElim b = 0 ↔ a = 0 ∧ b = 0 := by
    change Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) = 0 ↔ _
    rw [show (0 : σ ⊕ τ →₀ ℕ) = Finsupp.sumFinsuppEquivProdFinsupp.symm (0, 0) by simp,
      Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hb : b = 0
  · subst b; simp [h, coeff_C]
  · simp [h, hb, coeff_zero]

private lemma sumElim_inj' {σ τ M : Type*} [Zero M] {a a' : σ →₀ M} {b b' : τ →₀ M} :
    a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  change Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) =
    Finsupp.sumFinsuppEquivProdFinsupp.symm (a', b') ↔ _
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

private lemma unpair_mul {σ τ R : Type*} [CommRing R] (f g : MvPowerSeries (σ ⊕ τ) R) :
    unpairSeries (f * g) = unpairSeries f * unpairSeries g := by
  classical
  ext b a
  change coeff (a.sumElim b) (f * g) = coeff a (coeff b (unpairSeries f * unpairSeries g))
  rw [coeff_mul, coeff_mul, map_sum]
  rw [← Finsupp.image_sumElim_product_antidiagonal, Finset.sum_image, Finset.sum_product]
  · rw [Finset.sum_comm]
    simp only [coeff_mul]
    rfl
  rintro ⟨⟨x, y⟩, z, w⟩ _ ⟨⟨x', y'⟩, z', w'⟩ _ h
  simp only [Prod.mk.injEq, sumElim_inj'] at h ⊢
  exact ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩

/-- Group variables as an iterated power series (probe inner, packet outer). -/
def currySeries (σ τ R : Type*) [CommRing R] :
    MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries τ (MvPowerSeries σ R) where
  toFun := unpairSeries
  invFun f d :=
    let ab := Finsupp.sumFinsuppEquivProdFinsupp d
    coeff ab.1 (coeff ab.2 f)
  left_inv f := by
    ext d
    change coeff ((Finsupp.sumFinsuppEquivProdFinsupp d).1.sumElim
      (Finsupp.sumFinsuppEquivProdFinsupp d).2) f = coeff d f
    exact congrArg (fun x => coeff x f) (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d)
  right_inv f := by
    ext b a
    change coeff (Finsupp.sumFinsuppEquivProdFinsupp (a.sumElim b)).1
      (coeff (Finsupp.sumFinsuppEquivProdFinsupp (a.sumElim b)).2 f) = coeff a (coeff b f)
    rw [show a.sumElim b = Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) from rfl,
      Equiv.apply_symm_apply]
  map_mul' := unpair_mul
  map_add' f g := by
    ext b a
    change coeff (a.sumElim b) (f + g) = coeff a (coeff b (unpairSeries f + unpairSeries g))
    rw [map_add, map_add, map_add]
    rfl
  commutes' r := by simp [MvPowerSeries.algebraMap_apply, unpair_C]

open Classical in
def substHom {σ τ : Type*} (a : σ → MvPowerSeries τ ℂ) :
    MvPowerSeries σ ℂ →ₐ[ℂ] MvPowerSeries τ ℂ :=
  if h : HasSubst a then substAlgHom h else substAlgHom .zero

def arcSubst {σ τ : Type*} {X : PV} (p : Arc X σ) (a : σ → MvPowerSeries τ ℂ) : Arc X τ :=
  p.map (substHom a)

def arcRename {σ τ : Type*} {X : PV} (p : Arc X σ) (f : σ → τ) [TendstoCofinite f] : Arc X τ :=
  p.map (MvPowerSeries.rename f)

/-- A pointed endomorphism of the formal disk tangent to the identity. -/
structure Unipotent {σ R : Type*} [CommRing R] (f : σ → MvPowerSeries σ R) : Prop where
  cc : ∀ i, constantCoeff (f i) = 0
  lin : ∀ i j, coeff (Finsupp.single j 1) (f i) = coeff (Finsupp.single j 1) (X i)

def revertIter {σ R : Type*} [CommRing R] (f : σ → MvPowerSeries σ R) :
    ℕ → σ → MvPowerSeries σ R
  | 0 => 0
  | n + 1 => fun i => X i - subst (revertIter f n) (f i - X i)

/-- The formal inverse, given by stabilized Picard iteration. -/
def revert {σ R : Type*} [CommRing R] (f : σ → MvPowerSeries σ R) (i : σ) :
    MvPowerSeries σ R :=
  fun d => coeff d (revertIter f (d.degree) i)

/-! ## Admissible Series and Path Kits (MX.Path.{Adm,AdmKit,Inc,Axis,Kit}) -/

/-- Admissibility of a power series over a field. -/
structure Adm {σ : Type*} (K : Amb) (f : MvPowerSeries σ ℂ) : Prop where
  mem (d) : coeff d f ∈ K
  gauss : ∃ C : Slack, ∀ w : World, WorldA.Gauss w (fun _ => (C.toFun w)⁻¹) f (C.toFun w)

/-- Arc with admissible coordinate series. -/
structure ArcAdm {σ : Type*} {X : PV} (K : Amb) (p : Arc X σ) : Prop where
  coord (i) : Adm K (p.coord i)

/-- Closure properties of admissible germs. -/
class AdmKit : Prop where
  constC {K : Amb} [NumberField K] {σ : Type} [Finite σ] {c : ℂ} :
    c ∈ K → Adm K (C c : MvPowerSeries σ ℂ)
  varX {K : Amb} [NumberField K] {σ : Type} [Finite σ] (i : σ) :
    Adm K (X i)
  addS {K : Amb} [NumberField K] {σ : Type} [Finite σ] {f g : MvPowerSeries σ ℂ} :
    Adm K f → Adm K g → Adm K (f + g)
  mulS {K : Amb} [NumberField K] {σ : Type} [Finite σ] {f g : MvPowerSeries σ ℂ} :
    Adm K f → Adm K g → Adm K (f * g)
  inverseS {K : Amb} [NumberField K] {σ : Type} [Finite σ] {f : MvPowerSeries σ ℂ} :
    Adm K f → Adm K (Ring.inverse f)
  substS {K : Amb} [NumberField K] {σ τ : Type} [Finite σ] [Finite τ]
      {f : MvPowerSeries σ ℂ} {a : σ → MvPowerSeries τ ℂ} :
    Adm K f → HasSubst a → (∀ i, Adm K (a i)) → Adm K (subst a f)
  revertS {K : Amb} [NumberField K] {σ : Type} [Finite σ]
      {f : σ → MvPowerSeries σ ℂ} :
    Unipotent f → (∀ i, Adm K (f i)) → ∀ i, Adm K (revert f i)

/-- Scalar multiple of an arc on an abelian variety, built using `Inf.add`. -/
def arcZero {σ : Type*} (X : AV) : Arc X.toPV σ :=
  letI := X.add
  Inf.lift X.toPV 0

def arcNsmul {σ : Type*} (X : AV) : ℕ → Arc X.toPV σ → Arc X.toPV σ
  | 0, _ => arcZero X
  | n + 1, p => Inf.add X (arcNsmul X n p) p

/-- Increment for a packet on the grid of level `l`. -/
def paramInc {X : AV} (p : Params X) (l : ℕ) : Arc X.toPV (Fin (AV.g X)) :=
  open Classical in
  if h : ∃ z : Arc X.toPV (Fin (AV.g X)),
      z.base = (letI := X.add; 0) ∧ arcNsmul X (2 ^ l) z = p.arc (letI := X.add; 0)
  then h.choose else arcZero X

/-- Restrict the formal chart to a single variable. -/
def paramAxis {X : AV} (p : Params X) (i : Fin (AV.g X)) : Arc X.toPV Unit :=
  letI := X.add
  arcSubst (p.arc 0) fun j => if j = i then MvPowerSeries.X () else 0

/-- Arcs around grid points (MX.Path.Kit). -/
class PathKit : Prop extends AdmKit where
  nsmul_inc {X : AV} (p : Params X) (l : ℕ) :
    arcNsmul X (2 ^ l) (paramInc p l) = p.arc (letI := X.add; 0)
  nsmul_inj {X : AV} (p : Params X) {σ : Type} [Finite σ] (l : ℕ) {y z : Arc X.toPV σ} :
    letI := X.add
    y.base = 0 → z.base = 0 → arcNsmul X (2 ^ l) y = arcNsmul X (2 ^ l) z → y = z
  adm_arc {X : AV} (p : Params X) {K : Amb} [NumberField K] (hX : X.Defined K)
      (hp : p.Defined K) {x : X.pts} (hx : X.toPV.Rat K x) (hr : p.Reg x) :
    ArcAdm K (p.arc x)
  adm_inc {X : AV} (p : Params X) {K : Amb} [NumberField K] (hX : X.Defined K)
      (hp : p.Defined K) (l : ℕ) :
    ArcAdm K (paramInc p l)
  gauss_inc {X : AV} (p : Params X) {K : Amb} [NumberField K] (hX : X.Defined K)
      (hp : p.Defined K) :
    ∃ C : Slack, ∀ l (w : World) i,
      WorldA.Gauss w (fun _ => (C.toFun w)⁻¹ ^ (l + 1)) ((paramInc p l).coord i) (C.toFun w)

/-! ## Atoms, Frames, Budgets, Packets, and EvalKit (MX.Eval.*) -/

/-- Word pairs for indexing atoms. -/
abbrev Atom (X : AV) (l m n : ℕ) :=
  (Fin (4 ^ l * m) → X.ι) × (Fin n → X.ι)

/-- Product form for a word pair. -/
def atom (X : AV) (l m n : ℕ) (a : Atom X l m n) (x : X.pts) : ℂ :=
  letI := X.add
  (∏ i, X.coord x (a.1 i)) *
    ∏ i, (X.normer (2 ^ l) x * X.coord ((2 ^ l : ℕ) • x) (a.2 i))

/-- Linear combinations (the columns of a matrix of coefficients). -/
def columns (X : AV) {l m n : ℕ} {κ : Type}
    (A : Matrix (Atom X l m n) κ ℂ) (c : κ) : X.pts → ℂ :=
  letI := X.fin
  ∑ a, A a c • atom X l m n a

/-- Pullback of the linear form `b`. -/
def frame (X : AV) (b : X.ι → ℂ) (l : ℕ) (x : X.pts) : ℂ :=
  letI := X.add; letI := X.fin
  X.normer (2 ^ l) x * (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x))

/-- Evaluation normalized by the pole frame. -/
def frameEval {σ : Type*} (X : AV) (b : X.ι → ℂ) (l J : ℕ)
    (t : Arc X.toPV σ) (f : X.pts → ℂ) : MvPowerSeries σ ℂ :=
  t.form (4 ^ l * J) f * (t.form (4 ^ l) (frame X b l))⁻¹ ^ J

def slackArch (r : ℝ) : Slack where
  toFun w := max 1 (w.loss r)
  one_le' _ := le_max_left _ _
  wact' w g := by cases w <;> simp [wact, World.loss]
  cofinite' := Eventually.of_forall fun _ _ => by simp [World.loss]

def slackMul (s t : Slack) : Slack where
  toFun w := s.toFun w * t.toFun w
  one_le' w := one_le_mul_of_one_le_of_one_le (s.one_le' w) (t.one_le' w)
  wact' w g := by rw [s.wact' w g, t.wact' w g]
  cofinite' := (s.cofinite'.and t.cofinite').mono fun _ ⟨hs, ht⟩ e => by
    rw [hs e, ht e, mul_one]

def baseSlack (X : AV) : Slack :=
  letI := X.fin
  slackMul (slackArch (2 * Fintype.card X.ι + 2)) X.slack

/-- A budget for the pole contribution at a point (downstairs). -/
structure Budget (X : AV) (b : X.ι → ℂ) (y : X.pts) (w : World) (D : ℝ) : Prop where
  one : 1 ≤ D
  cover : letI := X.fin; X.size w y ≤ X.slack.toFun w * D * w.v (b ⬝ᵥ X.coord y)

def evalRate (s : Slack) (l : ℕ) (w : World) (D : ℝ) : ℝ :=
  s.toFun w ^ (l + 1) * D

section PacketDefs
variable [NNData] (X : AV) (b : X.ι → ℂ) {σ : Type*} [Finite σ]

def packetPoint (l : ℕ) (x : X.pts) : Arc X.toPV (Fin (AV.g X)) :=
  Inf.add X (Inf.lift X.toPV x) (paramInc (avParam X) l)

def pathPoint (l : ℕ) (t : Arc X.toPV σ) : Arc X.toPV (σ ⊕ Fin (AV.g X)) :=
  Inf.add X (arcRename t Sum.inl) (arcRename (paramInc (avParam X) l) Sum.inr)

def packet (l J : ℕ) (x : X.pts) (f : X.pts → ℂ) : MvPowerSeries (Fin (AV.g X)) ℂ :=
  frameEval X b l J (packetPoint X l x) f

def pathPacket (l J : ℕ) (t : Arc X.toPV σ) (f : X.pts → ℂ) :
    MvPowerSeries (Fin (AV.g X)) (MvPowerSeries σ ℂ) :=
  currySeries σ (Fin (AV.g X)) ℂ (frameEval X b l J (pathPoint X l t) f)

def staticEval {ι κ : Type} (l J N : ℕ) (g : ι → X.pts) (x : X.pts) (f : κ → X.pts → ℂ) :
    Matrix (ι × Taylor.idx (avWt X) N) κ ℂ :=
  letI := X.add
  Matrix.of fun i c => coeff i.2.val (packet X b l J (g i.1 + x) (f c))

def pathEval {ι κ : Type} (l J N : ℕ) (g : ι → X.pts) (x : X.pts)
    (t : Arc X.toPV σ) (f : κ → X.pts → ℂ) :
    Matrix (ι × Taylor.idx (avWt X) N) κ (MvPowerSeries σ ℂ) :=
  letI := X.add
  Matrix.of fun i c =>
    coeff i.2.val (pathPacket X b l J (Inf.add X (Inf.lift X.toPV (g i.1 + x)) t) (f c))

def atomEval {ι : Type} (l m n N : ℕ) (g : ι → X.pts) (x : X.pts) :
    Matrix (ι × Taylor.idx (avWt X) N) (Atom X l m n) ℂ :=
  staticEval X b l (m + n) N g x (atom X l m n)

/-- Coefficient bounds, uniform in the center given only the budget. -/
def AtomBound (s : Slack) (t : Arc X.toPV Unit) : Prop :=
  letI := X.add
  ∀ {K : Amb} {b : X.ι → ℂ}, Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b →
    ∀ {l m n} {x : X.pts} {w : World} {D}, Budget X b ((2 ^ l : ℕ) • x) w D →
    ∀ (a : Atom X l m n) d k,
      w.v (coeff k (coeff d
        (pathPacket X b l (m + n) (Inf.add X (Inf.lift X.toPV x) t) (atom X l m n a)))) ≤
        evalRate s l w D ^ (4 ^ l * m + n + d.degree + k.degree)

/-- Sufficient growth estimates at all levels (MX.Eval.Kit). -/
structure GrowthProps (s : Slack) : Prop where
  le : ∀ w, (baseSlack X).toFun w ≤ s.toFun w
  atom : ∀ {t : Arc X.toPV Unit},
    (t = arcZero X ∨ ∃ a, t = paramAxis (avParam X) a) → AtomBound X s t
  adm : ∀ {t : Arc X.toPV Unit} {K : Amb},
    t.base = (letI := X.add; 0) → ArcAdm K t →
    ∃ s', (∀ w, s.toFun w ≤ s'.toFun w) ∧ AtomBound X s' t
  packet : ∀ (l : ℕ) (x : X.pts) (w : World) {i}, X.toPV.Peak w x i → ∀ j,
    WorldA.Gauss w (fun _ => (s.toFun w ^ (l + 1))⁻¹)
      ((packetPoint X l x).aff i j) (w.loss 2)
  path : ∀ (l : ℕ) (x : X.pts) (w : World) {t : Arc X.toPV Unit},
    (t = arcZero X ∨ ∃ a, t = paramAxis (avParam X) a) → ∀ {i}, X.toPV.Peak w x i → ∀ j,
    WorldA.Gauss w (fun _ => (s.toFun w ^ (l + 1))⁻¹)
      ((pathPoint X l (Inf.add X (Inf.lift X.toPV x) t)).aff i j) (w.loss 2)

end PacketDefs

/-- Interface for coefficient estimates (MX.Eval.Kit). -/
class EvalKit [NNData] : Prop where
  growth (X : AV) [X.Standard] [X.Algebraic] [NeZero (AV.g X)] : ∃ s, GrowthProps X s

/-! ## Right Inverses, Short Bounds, and RI Kits (MX.RI.*) -/

/-- There is a right inverse to `A` whose entries satisfy `P`. -/
def HasRI {R α β : Type*} [Semiring R] [DecidableEq α] [Fintype β]
    (P : R → Prop) (A : Matrix α β R) : Prop :=
  ∃ D : Matrix β α R, A * D = 1 ∧ ∀ i j, P (D i j)

/-- Uniform additive cost `a` and integrality outside `S` (MX.RI.Short). -/
structure Short (K : Amb) (S : Set Nat.Primes) (a : ℝ) (x : ℂ) : Prop where
  mem : x ∈ K
  integral {p : Nat.Primes} (e : ℂ ≃+* Cp p) : p ∉ S → (World.fin e).v x ≤ 1
  bound (w : World) : w.v x ≤ Real.exp a

/-- Value of a normalized coordinate monomial on an arc. -/
def wordSeries (X : AV) (b : X.ι → ℂ) (t : Arc X.toPV (Fin (AV.g X)))
    {n : ℕ} (W : Fin n → X.ι) : MvPowerSeries (Fin (AV.g X)) ℂ :=
  letI := X.fin
  (∏ i, t.coord (W i)) * (∑ i, C (b i) * t.coord i)⁻¹ ^ n

/-- Packet evaluation on words of length `n` through weight `N`. -/
def wordEval [NNData] (X : AV) (b : X.ι → ℂ) (t : Arc X.toPV (Fin (AV.g X))) (n N : ℕ) :
    Matrix (Taylor.idx (avWt X) N) (Fin n → X.ι) ℂ :=
  Matrix.of fun i W => coeff i.val (wordSeries X b t W)

instance instFactAvWtPos [NNData] (X : AV) : Fact (∀ i, 0 < avWt X i) :=
  ⟨fun i => by
    change 0 < if i.val + 1 = AV.g X then 1 else avE X
    split
    · exact Nat.zero_lt_one
    · exact (NNData.data X).e_pos⟩

/-- Short right inverse for origin packet evaluation (MX.RI.WordKit). -/
class WordKit [NNData] : Prop where
  origin (X : AV) [X.Standard] [X.Algebraic] [NeZero (AV.g X)]
      (F : Amb) [NumberField F] (hF : X.Defined F) :
    letI := X.fin; letI := X.add
    ∃ S : Set Nat.Primes, S.Finite ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ (K : Amb) (b : X.ι → ℂ), F ≤ K → Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b →
      ∀ (m T : ℕ), 0 < T → ∀ᶠ n : ℕ in atTop,
        ∀ N, T * N ≤ (T - 1) * avE X * (m + n) →
          HasRI (Short K S (c * T ^ 4 * n)) (wordEval X b ((avParam X).arc 0) n N)

/-- Translated packet right inverses at good places (MX.RI.WordLocalKit). -/
class WordLocalKit [NNData] : Prop where
  translated (X : AV) [X.Standard] [X.Algebraic] :
    ∀ᶠ p : Nat.Primes in cofinite,
      letI := X.fin; letI := X.add
      ∀ (e : ℂ ≃+* Cp p) (b : X.ι → ℂ) (z : X.pts),
      (∀ i, (World.fin e).v (b i) ≤ 1) →
      X.size (.fin e) z ≤ (World.fin e).v (b ⬝ᵥ X.coord z) →
      ∀ n N : ℕ,
        let W := wordEval X b (Inf.add X (Inf.lift X.toPV z) ((avParam X).arc 0)) n N
        (∀ i j, (World.fin e).v (W i j) ≤ 1) ∧
          (N + (avJetSlack X + 2) * avE X ≤ n * avE X →
            HasRI (fun x => (World.fin e).v x ≤ 1) W)

/-- Short RI at origin plus local integral RIs on rational torsion grids (MX.GridRI.Kit). -/
class GridRIKit [NNData] : Prop where
  exists_ri (X : AV) [X.Standard] [X.Algebraic] [NeZero (AV.g X)]
      (F : Amb) [NumberField F] (hF : X.Defined F) :
    letI := X.add; letI := X.fin
    ∃ S : Set Nat.Primes, S.Finite ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ (K : Amb) [NumberField K] (b : X.ι → ℂ), F ≤ K →
        Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b →
      ∀ (l : ℕ) (I : Type) [DecidableEq I] (g : I → X.pts), Function.Injective g →
        (∀ i, (2 ^ l : ℕ) • g i = 0) → (∀ i, X.toPV.Rat K (g i)) →
      ∃ m : ℕ, ∀ T : ℕ, 0 < T → ∀ᶠ n : ℕ in atTop,
        ∀ N, T * N ≤ (T - 1) * avE X * (m + n) →
          HasRI (Short K S (c * (T ^ 4 + l + 1 : ℝ) * n)) (atomEval X b l m n N g 0) ∧
          ∀ p ∉ S, ∀ (e : ℂ ≃+* Cp p) (x : X.pts),
            X.size (.fin e) ((2 ^ l : ℕ) • x) ≤
              (World.fin e).v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x)) →
            HasRI (fun z => (World.fin e).v z ≤ 1) (atomEval X b l m n N g x)

/-- Global right inverse with unit determinant modulo required primes (MX.RI.Kit). -/
class RIKit [NNData] : Prop where
  exists_ri (X : AV) [X.Standard] [X.Algebraic] [NeZero (AV.g X)]
      (F : Amb) [NumberField F] (hF : X.Defined F) :
    letI := X.add; letI := X.fin
    ∃ S : Set Nat.Primes, S.Finite ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ (K : Amb) [NumberField K] (b : X.ι → ℂ), F ≤ K →
        Conjectures.Bsd.ShaAvArenaV2.MX.Pole X K b →
      ∀ (l : ℕ) (I : Type) [DecidableEq I] [Fintype I] (g : I → X.pts), Function.Injective g →
        (∀ i, (2 ^ l : ℕ) • g i = 0) → (∀ i, X.toPV.Rat K (g i)) →
      ∀ (Z : Set X.pts) (P : Set Nat.Primes),
        Z.Finite → (∀ z ∈ Z, X.toPV.Rat K z) → P.Finite → (∀ p ∈ P, p ∉ S) →
        (∀ p ∈ P, ∀ e : ℂ ≃+* Cp p,
          letI : Fact p.val.Prime := ⟨p.property⟩
          ∃ s : Finset ℂ, Z.ncard < s.card ∧
            (∀ x ∈ s, x ∈ K ∧ ‖e x‖ ≤ 1) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖e (x - y)‖ = 1) →
        (∀ p ∈ P, ∀ e : ℂ ≃+* Cp p, ∀ z ∈ Z,
          X.size (.fin e) ((2 ^ l : ℕ) • z) ≤
            (World.fin e).v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • z))) →
      ∃ m : ℕ, ∀ T : ℕ, 0 < T → ∀ᶠ n : ℕ in atTop,
        ∀ N, T * N ≤ (T - 1) * avE X * (m + n) →
          ∃ R : Matrix (Atom X l m n) (I × Taylor.idx (avWt X) N) ℂ,
            (∀ x y, Short K S (c * (T ^ 4 + l + 1 : ℝ) * n) (R x y)) ∧
            atomEval X b l m n N g 0 * R = 1 ∧
            ∀ z ∈ Z, ∀ p ∈ P, ∀ e : ℂ ≃+* Cp p,
              letI : Fact p.val.Prime := ⟨p.property⟩
              ‖e (atomEval X b l m n N g z * R).det‖ = 1

end Conjectures.Bsd.ShaAvMxBaseV1
