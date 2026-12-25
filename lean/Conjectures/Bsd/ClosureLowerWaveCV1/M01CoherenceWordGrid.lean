import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13i
import Conjectures.Bsd.ClosureExportRadcomP07P13Sig
import Conjectures.Bsd.ClosureExportRadcomP10P12Sig

/-!
Pure signature-only interfaces for WeakBSD Lower Wave C (P07-P13 coherence,
interchange, unzip, route, weave, tensor universality, lawful WordGrid
reindex/transport/group/valid, and faithful GridRich service).

Directly reuses accepted conflict-free modules ClosureExportRadcomC10C13i,
ClosureExportRadcomP07P13Sig, and ClosureExportRadcomP10P12Sig.
Excludes all legacy conflicting modules (CatMaps, ZFacts, C04Full2,
CatDiagramOps, CatStackA, MegaC11C13, PatchC09C13Faithful).
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.LowerWaveCV1

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC10C13b
open Conjectures.Bsd.SeedC10C13c
open Conjectures.Bsd.SeedC10C13c.Word
open Conjectures.Bsd.P07P13Sig
open Conjectures.Bsd.P10P12Sig

/-! ### 1. Middle-four interchange and unzipWord laws (Cat/Weave/Interchange, Cat/Tensor/Unzip) -/

def InterchangeSwapCols : Prop :=
  ∀ (C : Sheet) [C.Tensor] (a b c d : C.Ob),
    Arr.comp ((a * c).swap (b * d)) (Ob.interchange a b c d) =
      Arr.comp (Ob.interchange b a d c) (a.swap b * c.swap d)

def InterchangeThreeRows : Prop :=
  ∀ (C : Sheet) [C.Tensor] (a b c d e f : C.Ob),
    Arr.comp (Ob.interchange (a * c) (b * d) e f) (Ob.interchange a b c d * (e * f).id) =
      Arr.comp (Ob.interchange a b (c * e) (d * f)) ((a * b).id * Ob.interchange c d e f)

def InterchangeThreeCols : Prop :=
  ∀ (C : Sheet) [C.Tensor] (a b c d e f : C.Ob),
    Arr.comp (Ob.interchange a b d e * (c * f).id) (Ob.interchange (a * b) c (d * e) f) =
      Arr.comp ((a * d).id * Ob.interchange b c e f) (Ob.interchange a (b * c) d (e * f))

def InterchangeNat : Prop :=
  ∀ (C : Sheet) [C.Tensor] (f g h k : C.Arr),
    Arr.comp (Ob.interchange f.tgt g.tgt h.tgt k.tgt) ((f * g) * (h * k)) =
      Arr.comp ((f * h) * (g * k)) (Ob.interchange f.src g.src h.src k.src)

def UnzipWordAppend : Prop :=
  ∀ (C : Sheet) [C.Tensor] {ι : Type} (l k : List ι) (X Y : ι → C.Ob),
    Ob.unzipWord (l ++ k) X Y =
      Arr.comp (Ob.interchange (l.ten X) (l.ten Y) (k.ten X) (k.ten Y))
        (Ob.unzipWord l X Y * Ob.unzipWord k X Y)

def UnzipWordSwap : Prop :=
  ∀ (C : Sheet) [C.Tensor] {ι : Type} (l : List ι) (X Y : ι → C.Ob),
    Arr.comp ((l.ten X).swap (l.ten Y)) (Ob.unzipWord l X Y) =
      Arr.comp (Ob.unzipWord l Y X) (l.ten (fun i => (X i).swap (Y i)))

def UnzipWordNat : Prop :=
  ∀ (C : Sheet) [C.Tensor] {ι : Type} (l : List ι) (f g : ι → C.Arr),
    Arr.comp (Ob.unzipWord l (fun i => (f i).tgt) (fun i => (g i).tgt))
        (l.ten (fun i => f i * g i)) =
      Arr.comp (l.ten f * l.ten g)
        (Ob.unzipWord l (fun i => (f i).src) (fun i => (g i).src))

def InterchangeUnzipTheory : Prop :=
  InterchangeSwapCols ∧
  InterchangeThreeRows ∧
  InterchangeThreeCols ∧
  InterchangeNat ∧
  UnzipWordAppend ∧
  UnzipWordSwap ∧
  UnzipWordNat

/-! ### 2. Route, weave, and universal tensor iso laws (Cat/Tensor/Route, Cat/Tensor/UnivLaws) -/

def RouteUnzipLaw : Prop :=
  ∀ (C : Sheet) [C.Tensor] {ι : Type} {X Y : ι → C.Ob} {l k : List ι} {f : C.Arr},
    Route (fun i => X i * Y i) l k f →
      ∃ a b, Route X l k a ∧ Route Y l k b ∧
        Arr.comp (Ob.unzipWord k X Y) f = Arr.comp (a * b) (Ob.unzipWord l X Y)

def RouteUniqueLaw : Prop :=
  ∀ (C : Sheet) [C.Tensor] {ι : Type} {X : ι → C.Ob} {l k : List ι} {f g : C.Arr},
    Route X l k f → Route X l k g → l.Nodup → f = g

def RouteWeaveLaw : Prop :=
  ∀ (C : Sheet) [C.Tensor] {ι : Type} (X : ι → C.Ob) {l k : List ι},
    l.Perm k → l.Nodup → Route X l k (weave X l k)

def WeaveIsoLaw : Prop :=
  ∀ (C : Sheet) [C.Tensor] {ι : Type} (X : ι → C.Ob) {l k : List ι},
    l.Perm k → l.Nodup → (weave X l k).Iso

def UnivTenIsoLaw : Prop :=
  ∀ (C : Sheet) [C.Tensor] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (X : I → C.Ob),
    (∀ e : J ≃ I, (Ob.reTen X e).Iso) ∧
    (∀ e : J ⊕ K ≃ I, (Ob.splitTen X e).Iso) ∧
    (∀ e : J × K ≃ I, (Ob.groupTen X e).Iso)

def ReTenCoherenceLaw : Prop :=
  ∀ (C : Sheet) [C.Tensor] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (X : I → C.Ob),
    Ob.reTen X (Equiv.refl I) = (Finset.univ.ten X).id ∧
    (∀ (e : J ≃ I) (a : K ≃ J),
      Arr.comp (Ob.reTen (fun j => X (e j)) a) (Ob.reTen X e) = Ob.reTen X (a.trans e)) ∧
    (∀ e : J ≃ I, (Ob.reTen X e).inv = Ob.reTen (fun j => X (e j)) e.symm)

def WordIsoLaw : Prop :=
  ∀ (C : Sheet) [C.Tensor] (W : C.Ob) {I J K : Type}
    [Fintype I] [Fintype J] [Fintype K],
    (∀ e : J ≃ I, (W.wordRename e).Iso) ∧
    (∀ e : J ⊕ K ≃ I, (W.wordSplit e).Iso) ∧
    (∀ e : J × K ≃ I, (W.wordGroup e).Iso)

def RouteWeaveUnivIsoTheory : Prop :=
  RouteUnzipLaw ∧
  RouteUniqueLaw ∧
  RouteWeaveLaw ∧
  WeaveIsoLaw ∧
  UnivTenIsoLaw ∧
  ReTenCoherenceLaw ∧
  WordIsoLaw

/-! ### 3. Lawful WordGrid Reindex and Transport (C11/WordGrid/Reindex, Transport) -/

def GridReindexIsProdLaw : Prop :=
  ∀ (C : Sheet) [C.Linear KB] [C.Tensor] {Γ : Type} [AddCommGroup Γ]
    {X X' Y Z : C.Ob} {I I' Λ Λ' J M K N : Type}
    {g : Grid X I Λ Γ} {g' : Grid X' I' Λ' Γ}
    {h : Grid Y J M Γ} {k : Grid Z K N Γ}
    {e : J ⊕ K ≃ I} {b : Λ ≃ M × N} {d : I ≃ I'} {c : Λ' ≃ Λ} {f l : C.Arr},
    g'.Reindex g d c l → g.IsProd h k e b f →
      g'.IsProd h k (e.trans d) (c.trans b) (Arr.comp l f)

def GridIsProdReindexLaw : Prop :=
  ∀ (C : Sheet) [C.Linear KB] [C.Tensor] {Γ : Type} [AddCommGroup Γ]
    {X Y Y' Z Z' : C.Ob} {I Λ J J' M M' K K' N N' : Type}
    {g : Grid X I Λ Γ} {h : Grid Y J M Γ} {h' : Grid Y' J' M' Γ}
    {k : Grid Z K N Γ} {k' : Grid Z' K' N' Γ}
    {e : J ⊕ K ≃ I} {b : Λ ≃ M × N}
    {d : J' ≃ J} {c : M ≃ M'} {d₂ : K' ≃ K} {c₂ : N ≃ N'}
    {f l l₂ : C.Arr},
    g.IsProd h k e b f → h.Reindex h' d c l → k.Reindex k' d₂ c₂ l₂ →
      g.IsProd h' k' ((d.sumCongr d₂).trans e) (b.trans (c.prodCongr c₂))
        (Arr.comp f (l * l₂))

def GridTransportExistsLaw : Prop :=
  ∀ (C : Sheet) [C.Linear KB] {Γ : Type} [AddCommGroup Γ]
    {X Y : C.Ob} {I Λ J M : Type}
    (g : Grid X I Λ Γ) (e : J ≃ I) (b : Λ ≃ M)
    {f : C.Arr}, Arr.On f X Y → f.Iso →
      ∃ g' : Grid Y J M Γ, g.Reindex g' e b f.inv

def GridPostExistsLaw : Prop :=
  ∀ (C D : Sheet) [C.Linear KB] [D.Linear KB] {Γ : Type} [AddCommGroup Γ]
    {X : C.Ob} {Y : D.Ob} {I Λ : Type}
    (g : Grid X I Λ Γ) (φ : X.End →ₐ[KB] Y.End),
      ∃ g' : Grid Y I Λ Γ,
        (∀ u, g'.B u = φ (g.B u)) ∧ (∀ a, g'.σ a = φ (g.σ a))

/-- Anti-obstruction requirement blocking the PatchC11StageFaithful wordRename bug:
a lawful WordGrid uses genuine Equiv-sensitive W.wordRename e transport, so
swapping two coordinates changes σ by the swap whenever rank is 1. -/
def WordRenameNontrivialSpec (C : Sheet) [C.Linear KB] [C.Tensor] [C.Length]
    {Γ : Type} [AddCommGroup Γ] (W : C.Ob) {α Λ : Type}
    (g : WordGrid W α Λ Γ) (e : Bool ≃ Bool) : Prop :=
  (g.word Bool).Reindex (g.word Bool) (renameCoord e α) (renameLabel e Λ)
    (W.wordRename e).inv

def WordGridReindexTransportTheory : Prop :=
  (∀ (C : Sheet) [C.Linear KB] (Γ : Type) [AddCommGroup Γ], GridReindexService C Γ) ∧
  GridReindexIsProdLaw ∧
  GridIsProdReindexLaw ∧
  GridTransportExistsLaw ∧
  GridPostExistsLaw ∧
  (∀ (C : Sheet) [C.Linear KB] [C.Tensor] [C.Length] {Γ : Type} [AddCommGroup Γ]
    {W : C.Ob} {α Λ : Type} {g : WordGrid W α Λ Γ},
    g.Valid →
      WordRenameNontrivialSpec C W g (Equiv.refl Bool) ∧
      WordRenameNontrivialSpec C W g (Equiv.swap false true))

/-! ### 4. WordGrid Group and Valid Constructor Laws (C11/WordGrid/Group, Defs) -/

structure WordGridGroupLawful (C : Sheet) [C.Linear KB] [C.Tensor]
    (Γ : Type) [AddCommGroup Γ] where
  group {W : C.Ob} {α Λ : Type} (g : WordGrid W α Λ Γ)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    WordGrid (W.word J) (J × α) (J → Λ) Γ
  group_letter {W : C.Ob} {α Λ : Type} (g : WordGrid W α Λ Γ)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    (group g J).letter = g.word J
  reindex_group {W : C.Ob} {α Λ : Type} (g : WordGrid W α Λ Γ)
    (J I : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype I] [DecidableEq I] [Nonempty I] :
    (g.word (I × J)).Reindex ((group g J).word I)
      (groupCoord (Equiv.refl (I × J)) α)
      (groupLabel (Equiv.refl (I × J)) Λ)
      (W.wordGroup (Equiv.refl (I × J))).inv
  reindex_group_equiv {W : C.Ob} {α Λ : Type} {g : WordGrid W α Λ Γ} (hg : g.Valid)
    {J I K : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype K] [DecidableEq K] [Nonempty K] (e : I × J ≃ K) :
    (g.word K).Reindex ((group g J).word I)
      (groupCoord e α) (groupLabel e Λ) (W.wordGroup e).inv
  valid_group {W : C.Ob} {α Λ : Type} (g : WordGrid W α Λ Γ)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    g.Valid → (group g J).Valid

def WordGridGroupValidTheory : Prop :=
  (∀ (C : Sheet) [C.Linear KB] [C.Tensor] (Γ : Type) [AddCommGroup Γ],
    Nonempty (WordGridGroupLawful C Γ)) ∧
  (∀ (C : Sheet) [C.Linear KB] [C.Tensor] (Γ : Type) [AddCommGroup Γ],
    ValidPairAppendService C Γ) ∧
  (∀ (C : Sheet) [C.Linear KB] [C.Tensor] (Γ : Type) [AddCommGroup Γ],
    Nonempty (WordGridGroupService C Γ))

/-! ### 5. Faithful GridRich Service and Install (C11/WordGrid/Rich, RichProof, Install) -/

def GridRichInstallLaw : Prop :=
  ∀ [Sheet.UPTheory] {ι : Type 1} (U : Ultrafilter ι) [FreeUl U]
    (N : Sheet) [N.Tensor] [N.Length] [N.Linear KB]
    (_ : ∃ X : N.Ob, 0 < X.rk ∧ X.rk < 1)
    (M : Sheet.UP.Model U (fun _ => N)) [M.D.Tensor] [M.D.Linear KB]
    (Γ : Type) [AddCommGroup Γ],
    GridRichGoal M.D Γ

def GridRichRankDensityLaw : Prop :=
  ∀ (C : Sheet) [C.Linear KB] [C.Tensor] [C.Length]
    (Γ : Type) [AddCommGroup Γ],
    GridRich C Γ →
      ∀ (r : ℝ), 0 < r →
        ∃ (W : C.Ob) (g : WordGrid W Unit Unit Γ),
          W.rk = r ∧ g.Valid

def GridRichFaithfulTheory : Prop :=
  GridRichInstallLaw ∧
  (∀ [Sheet.UPTheory], GridRichService) ∧
  GridRichRankDensityLaw

end Conjectures.Bsd.LowerWaveCV1
