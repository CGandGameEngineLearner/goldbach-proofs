import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13i

/-!
Signature-only private candidate. The accepted Grid.Reindex, Grid.IsProd,
WordGrid and WordGrid.Valid are reused, never redeclared. The services below
are uninhabited interfaces (no provider proof or instance). The original
GridRich.Service, Selector and C12 Installer/Stage await exact dependent
carrier alignment; no substitute abstract tasks are asserted.
-/
namespace Conjectures.Bsd.P07P13Sig
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Ob.Col
open Conjectures.Bsd.SeedC10C13b
open Conjectures.Bsd.SeedC10C13c
open Word

structure GridReindexService (C : Sheet) [C.Linear KB] (Γ : Type)
    [AddCommGroup Γ] : Prop where
  refl {X : C.Ob} {I Λ : Type} (g : Grid X I Λ Γ) :
    g.Reindex g (Equiv.refl I) (Equiv.refl Λ) X.id
  trans {X Y Z : C.Ob} {I Λ J M K N : Type}
    {g : Grid X I Λ Γ} {h : Grid Y J M Γ} {k : Grid Z K N Γ}
    {e : J ≃ I} {b : Λ ≃ M} {d : K ≃ J} {c : M ≃ N} {f l : C.Arr} :
    g.Reindex h e b f → h.Reindex k d c l →
      g.Reindex k (d.trans e) (b.trans c) (Arr.comp f l)
  symm {X Y : C.Ob} {I Λ J M : Type} {g : Grid X I Λ Γ}
    {h : Grid Y J M Γ} {e : J ≃ I} {b : Λ ≃ M} {f : C.Arr} :
    g.Reindex h e b f → h.Reindex g e.symm b.symm f.inv
  eq_of_id {X : C.Ob} {I Λ : Type} {g g' : Grid X I Λ Γ} :
    g.Reindex g' (Equiv.refl I) (Equiv.refl Λ) X.id → g = g'

structure ValidPairAppendService (C : Sheet) [C.Linear KB] [C.Tensor]
    (Γ : Type) [AddCommGroup Γ] : Prop where
  pair {W : C.Ob} {α Λ : Type} {g : WordGrid W α Λ Γ} (hg : g.Valid)
      {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (e : Unit ⊕ Unit ≃ I) :
    (g.word I).IsProd g.letter g.letter (pairCoord e α) (pairLabel e Λ) (W.wordSplit e).inv
  append {W : C.Ob} {α Λ : Type} {g : WordGrid W α Λ Γ} (hg : g.Valid)
      {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J] (e : J ⊕ Unit ≃ I) :
    (g.word I).IsProd (g.word J) g.letter (appendCoord e α) (appendLabel e Λ) (W.wordSplit e).inv

structure WordGridGroupService (C : Sheet) [C.Linear KB] [C.Tensor]
    (Γ : Type) [AddCommGroup Γ] where
  group {W : C.Ob} {α Λ : Type} (g : WordGrid W α Λ Γ)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    WordGrid (W.word J) (J × α) (J → Λ) Γ
  group_letter {W : C.Ob} {α Λ : Type} (g : WordGrid W α Λ Γ)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    (group g J).letter = g.word J
  valid_group {W : C.Ob} {α Λ : Type} (g : WordGrid W α Λ Γ)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    g.Valid → (group g J).Valid

/-- Existing GridRich predicate, with the actual sheet and group explicit.
This is not the original ultraproduct Service until its carrier is supplied. -/
def GridRichGoal (C : Sheet) [C.Linear KB] [C.Tensor] [C.Length]
    (Γ : Type) [AddCommGroup Γ] : Prop :=
  GridRich C Γ

end Conjectures.Bsd.P07P13Sig

theorem Conjectures.Bsd.ClosureExportRadcomP07P13Sig (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  have hlt : n % 6 < 6 := Nat.mod_lt n (by decide)
  interval_cases h : n % 6 <;> simp [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod, h]
