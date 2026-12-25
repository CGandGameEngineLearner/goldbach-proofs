import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureLowerWaveDV1.M01BookEncInterfaces

/-!
Pure signature-only interfaces for WeakBSD Lower Sweet-Spot Wave D Part 2
(P20 lifecycle: `Paged`, `Creation`, `Casting`, `Compact`/`LimitBook`, and the
`C14` fee-register bridge into non-vacuous `MegaC14C15.C15.Final`).

Completely disjoint from Wave A (`p277`) and Wave B (`p293`), using non-vacuous
`Book2Keep.Book2` / `Bookable2` and `MegaC14C15.Sheet.Back` verbatim.

Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- `OAI/NumberTheory/BSD/RADCOM/C02/Book/{Stage,Repeat,Info,Rare,EnterStage,Create}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C02/Book/{Cast,StageOps,Casting}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C02/Book/{Compact,LimitBook}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C14/Fee/{Register,Flags,Price,Regular}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C15/Stage.lean`
-/

noncomputable section

namespace Conjectures.Bsd.LowerWaveDV1

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Real Topology
open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedEcTower (Tower)
open Conjectures.Bsd.Book2Keep (Book2 Bookable2)
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back BackAPI)
open Conjectures.Bsd.MegaC14C15.Coh (Free Register IsoSat)

/-! ## 1. Staged Pages & Repetition Lift (`C02/Book/{Stage,Create,EnterStage}.lean`) -/

/-- Minimal faithful symmetric-monoidal stage supporting power registers and balanced pages
(`OAI/NumberTheory/BSD/RADCOM/C02/Book/Stage.lean`). -/
structure BookStage where
  Obj : Type
  Hom : Obj → Obj → Type
  id (A : Obj) : Hom A A
  comp {A B C : Obj} : Hom A B → Hom B C → Hom A C
  mulObj : Obj → Obj → Obj
  oneObj : Obj
  ten {A B C D : Obj} : Hom A B → Hom C D → Hom (mulObj A C) (mulObj B D)
  powReg (bit : Obj) (n : ℕ) : Obj
  State : Obj → Type
  [btc : ∀ A, BTCone (State A)]
  ok {A : Obj} : State A → Prop
  act {A B : Obj} : Hom A B → State A → State B

/-- `Pages` witness on a `BookStage` (`C02/Book/Stage.lean:17`). -/
structure StagePages (T : BookStage) where
  bit : T.Obj
  perm {n : ℕ} : Equiv.Perm (Wire n) → T.Hom (T.powReg bit n) (T.powReg bit n)
  perm_refl (n : ℕ) : perm (Equiv.refl (Wire n)) = T.id (T.powReg bit n)
  perm_trans {n : ℕ} (g f : Equiv.Perm (Wire n)) :
    perm (g.trans f) = T.comp (perm g) (perm f)
  page (n : ℕ) :
    letI := T.btc (T.powReg bit n)
    Page (Wire n) (T.State (T.powReg bit n)) T.ok
  perm_read {n : ℕ} {α : Type} (g : Equiv.Perm (Wire n)) {f : Wire n → α} (hf : Uniform f) :
    letI := T.btc (T.powReg bit n)
    T.act (perm g) ((page n).read (f ∘ g)) = (page n).read f

/-- A `BookStage` is `Paged` if it admits a `StagePages` witness (`C02/Book/Stage.lean:35`). -/
def Paged (T : BookStage) : Prop := Nonempty (StagePages T)

/-- Repetition scale parameters with `weight i * rep i = 1` (`C02/Book/Create.lean:16`). -/
structure RepeatScale where
  idx : Type
  weight : idx → ℝ
  rep : idx → ℕ
  weight_pos (i : idx) : 0 < weight i
  unit_prod (i : idx) : weight i * (rep i : ℝ) = 1

/-- Gaussian lift witness attaching a repetition scale to a target `BookStage`
(`C02/Book/Create.lean:19`, `C02/Book/Repeat.lean:15`). -/
structure GaussianLift (s : RepeatScale) (T : BookStage) where
  carrier : T.Obj
  sample {n : ℕ} : (Wire n → ℝ) → T.State (T.powReg carrier n)
  gaussian_law {n : ℕ} {α : Type} (f : Wire n → α) :
    Uniform f →
    ∃ x : T.State (T.powReg carrier n),
      letI := T.btc (T.powReg carrier n)
      T.ok x ∧ displ 0 x = readLaw α

/-! ## 2. Wave D Task 5: Book Creation (`C02/Book/{Create,EnterStage,Repeat,Info,Rare}.lean`) -/

/-- Stages admitting a Gaussian lift at an integral repetition scale are `Paged`. -/
class BookCreationTheory : Prop where
  paged (s : RepeatScale) (T : BookStage) (lift : GaussianLift s T) : Paged T

/-! ## 3. Wave D Task 6: Book Casting (`C02/Book/{Cast,StageOps,Casting}.lean`) -/

/-- Operations witnessing stage transformations (window reversal and scaling) and casting
supply into a coherent system `W` (`C02/Book/Cast.lean`, `C02/Book/Casting.lean`). -/
structure CastingOps where
  rev : BookStage → BookStage
  scaled : ℝ → BookStage → BookStage
  scale_pos_compat (c : ℝ) (T : BookStage) : 0 < c → (scaled c T).Obj = T.Obj

/-- Supply realizing staged power registers inside a coherent system `W`
(`C03/Casting/Power.lean`, `C02/Book/Casting.lean:77`). -/
structure CastingSupply (T : BookStage) (W : Coh) [W.Core] where
  target : T.Obj → W.C.Ob
  rank_one (A : T.Obj) : W.r (target A) = 1
  neutral (A : T.Obj) : W.Neutral (target A)
  pow_compat (A : T.Obj) (n : ℕ) : W.r (target A ^ n) = 1
  embed_ok (A : T.Obj) (n : ℕ) :
    ∃ f : T.State (T.powReg A n) → (W.η.ob (target A ^ n)).Flag,
      (∀ x, T.ok x → Coh.BookClear W (target A ^ n) (f x)) ∧
      (∀ x y, letI := T.btc (T.powReg A n); dist (f x) (f y) = dist x y)

/-- `Paged` survives window reversal, scaling, and casts to non-vacuous `Bookable2 W`. -/
class BookCastingTheory : Prop where
  rev (ops : CastingOps) {T : BookStage} (h : Paged T) : Paged (ops.rev T)
  scaled (ops : CastingOps) {T : BookStage} (h : Paged T) {c : ℝ} (hc : 0 < c) :
    Paged (ops.scaled c T)
  cast {T : BookStage} (h : Paged T) {W : Coh} [W.Core] (supply : CastingSupply T W) :
    Bookable2 W

/-! ## 4. Wave D Task 7: Ultralimit Compactness (`C02/Book/{Compact,LimitBook}.lean`) -/

/-- Non-principal (free) ultrafilter containing every cofinite subset. -/
class FreeUl {ι : Type} (U : Ultrafilter ι) : Prop where
  cofinite_le : (U : Filter ι) ≤ Filter.cofinite

/-- Minimal faithful ultralimit witness matching `BookData.CompactProof.Net`
(`C02/Book/LimitBook.lean:45`). -/
structure LimitBookWitness {ι : Type} (U : Ultrafilter ι)
    (W : ι → Coh) [∀ i, (W i).Core] (V : Coh) [V.Core] where
  bit_src (i : ι) : (W i).C.Ob
  bit_tgt : V.C.Ob
  rank_lim : Tendsto (fun i => (W i).r (bit_src i)) U (𝓝 (V.r bit_tgt))
  neutral_lim : (∀ᶠ i in U, (W i).Neutral (bit_src i)) → V.Neutral bit_tgt
  page_lim (n : ℕ) :
    (∀ᶠ i in U, Bookable2 (W i)) →
    ∃ P : Page (Wire n) (V.η.ob (bit_tgt ^ n)).Flag (Coh.BookClear V (bit_tgt ^ n)),
      ∀ {α : Type} {f : Wire n → α}, Uniform f →
        displ 0 (P.read f) = readLaw α

/-- Non-vacuous `Bookable2` survives free ultralimits (`C02/Book/Compact.lean:17`). -/
class BookCompactTheory : Prop where
  limit {ι : Type} {U : Ultrafilter ι} [FreeUl U]
      {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
      (L : LimitBookWitness U W V) (h : ∀ᶠ i in U, Bookable2 (W i)) :
    Bookable2 V

/-! ## 5. Wave D Task 8: `C14` Fee-Register Bridge & `C15.Final` Assembly -/

/-- Contract connecting `Enc.Laws` (`FreeF`, `Register`, `d₂_le_info`) to
`MegaC14C15.Coh.{Free, Register}` and non-vacuous `Bookable2`. -/
class BookFeeBridge : Prop where
  reg_neutral_pos {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] [BackAPI]
      (ops : DualFlagOps (Back W.G)) (B : Book2 W) (h : EncLaws ops B)
      {α : Type} (e : Enc B α) :
    W.Neutral e.box ∧ 0 < W.r e.box
  free_zero_cost {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] [BackAPI]
      (ops : DualFlagOps (Back W.G)) (B : Book2 W) (h : EncLaws ops B)
      {α β : Type} (e : Enc B α) {r : α → β} (hr : Uniform r) :
    ∃ x : NFlag (Back W.G),
      x.host = MegaC14C15.Coh.H W e.box ∧
      (∀ t : ℝ, Free W e.box (x.cut t)) ∧
      x.law = gaussianReal 0 (Real.log (Nat.card β)).toNNReal

/-- Zero-gap proposition building `BookFeeBridge` directly from `EncAPI`. -/
def GlueBookFeeBridge : Prop :=
  ∀ [EncAPI], BookFeeBridge

/-- Zero-gap proposition assembling `MegaC14C15.C15.Final` from `BookCastingTheory`. -/
def GlueCastToC15Final : Prop :=
  ∀ [BookCastingTheory] {T : Tower} {W : Coh} [W.Core] [W.Here] {Ps : GoodSet} {a : ℕ}
    {S : BookStage}, Paged S → CastingSupply S W →
    0 < a → IsoSat W W.place → Nonempty (W.Linear ℂ) →
    (∀ {p}, p ∈ Ps → CurveGood T.E p) →
    (∀ {p}, p ∈ Ps → CurveGood Conjectures.Bsd.SeedEC.Curve.aux p) →
    C15.Final T W Ps a

/-- Zero-gap proposition assembling `MegaC14C15.C15.Final` from `BookCompactTheory`. -/
def GlueCompactToC15Final : Prop :=
  ∀ [BookCompactTheory] {ι : Type} {U : Ultrafilter ι} [FreeUl U]
    {Ws : ι → Coh} [∀ i, (Ws i).Core]
    {T : Tower} {W : Coh} [W.Core] [W.Here] {Ps : GoodSet} {a : ℕ},
    LimitBookWitness U Ws W → (∀ᶠ i in U, Bookable2 (Ws i)) →
    0 < a → IsoSat W W.place → Nonempty (W.Linear ℂ) →
    (∀ {p}, p ∈ Ps → CurveGood T.E p) →
    (∀ {p}, p ∈ Ps → CurveGood Conjectures.Bsd.SeedEC.Curve.aux p) →
    C15.Final T W Ps a

end Conjectures.Bsd.LowerWaveDV1
