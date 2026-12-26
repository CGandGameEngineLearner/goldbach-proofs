import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W4AnchorMap
import Conjectures.Bsd.ClosureShaInitialV2.W4RowAndKit

/-!
p619 W4 Part 4 (`W1`-only ready, 100 percent pure-germ expansion of `★(...)`
via universe-polymorphic `GermKit.G.map` / `G.map₂` + `Obj.ofToken`, zero custom sugar):

Verbatim pure-signature port of:
1. `OAI.NumberTheory.RankCircuits.Square.Fields` (`StationField`, `NF`, `HPri`,
   `NF.{KObj,OObj,mat,Gal,arch,fin,Whole,dg,rd,Ram,kits,dg_ge,rd_nonneg}`)
2. `OAI.NumberTheory.ShaFiniteness.Op.{Basic, Script}` direct anchor re-exports
   onto merged `ClosureShaAvArenaV2` + `ClosureShaAvImpossibleV1`
3. `OAI.NumberTheory.ShaFiniteness.Init.Invites` (anchored onto `scriptInvites`)

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W4

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit

/-! ## 1. `RankCircuits.Square.Fields` (pure-germ `StationField`, `NF`, `HPri`) -/

section FieldsSec
open scoped NumberField

private abbrev mapPoly.{u, v} {α : Type u} {β : Type v} (f : α → β) (x : Hy α) : Hy β :=
  (germEquiv β).symm (GermKit.G.map f (germEquiv α x))

private theorem mapPoly_germ.{u, v} {α : Type u} {β : Type v}
    (f : α → β) (j : ShelfModel.Stage) (x : ShelfModel.Sample → α) :
    mapPoly f (germ j x) = germ j (fun w => f (x w)) := by
  unfold mapPoly germ
  rw [Equiv.apply_symm_apply, GermKit.G.map_g]

private abbrev mapPoly₂.{u, v, w} {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β → γ) (x : Hy α) (y : Hy β) : Hy γ :=
  (germEquiv γ).symm (GermKit.G.map₂ f (germEquiv α x) (germEquiv β y))

private abbrev predPoly₂.{u, v} {α : Type u} {β : Type v} (p : α → β → Prop) (x : Hy α) (y : Hy β) : Prop :=
  (germEquiv Prop (mapPoly₂ p x y)).1 = (GermKit.gc Prop True).1

private abbrev objOfHyType (t : Hy Type) : Obj.{0} :=
  Obj.ofToken (germEquiv Type t)

/-- Bundled Galois number field for internal arithmetic passes (verbatim `StationField`). -/
structure StationField where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  [gal : IsGalois ℚ K]

instance (s : StationField) : Field s.K := s.field
instance (s : StationField) : NumberField s.K := s.nf
instance (s : StationField) : IsGalois ℚ s.K := s.gal

abbrev NF := Hy StationField
abbrev HPri := Hy Nat.Primes

namespace NF

/-- Underlying internal field object (pure-germ expansion of `★(k.K)`). -/
def KObj (k : NF) : Obj.{0} :=
  objOfHyType (mapPoly (fun s : StationField => s.K) k)

/-- Internal ring of integers object (pure-germ expansion of `★(𝓞 k.K)`). -/
def OObj (k : NF) : Obj.{0} :=
  objOfHyType (mapPoly (fun s : StationField => (𝓞 s.K : Type)) k)

/-- Internal matrix object over `k.K` (pure-germ expansion of `★(Matrix I J k.K)`). -/
def mat (k : NF) (I J : Obj.{0}) : Obj.{0} :=
  objOfHyType
    (mapPoly₂
      (fun (sI : StationField × Type) (B : Type) => (Matrix sI.2 B sI.1.K : Type))
      (mapPoly₂ Prod.mk k ((germEquiv Type).symm I.token))
      ((germEquiv Type).symm J.token))

/-- Internal Galois group object (pure-germ expansion of `★(k.K ≃ₐ[ℚ] k.K)`). -/
def Gal (k : NF) : Obj.{0} :=
  objOfHyType (mapPoly (fun s : StationField => (s.K ≃ₐ[ℚ] s.K : Type)) k)

/-- Internal archimedean embeddings object (pure-germ expansion of `★(Arch k.K)`). -/
def arch (k : NF) : Obj.{0} :=
  objOfHyType (mapPoly (fun s : StationField => (Conjectures.Bsd.ShaInitialV2.W1.Arch s.K : Type)) k)

/-- Internal finite embeddings object at hyperprime `p` (pure-germ expansion of `★(FinEmb k.K p)`). -/
def fin (k : NF) (p : HPri) : Obj.{0} :=
  objOfHyType
    (mapPoly₂
      (fun (s : StationField) (q : Nat.Primes) =>
        (Conjectures.Bsd.ShaInitialV2.W1.FinEmb s.K q : Type))
      k p)

/-- Internal integrality predicate (verbatim `NF.Whole`). -/
def Whole (x : Hy ℝ) : Prop :=
  hyPred (fun r : ℝ => IsIntegral ℤ r) x

/-- Real degree parameter (verbatim `NF.dg`). -/
def dg (k : NF) : Hy ℝ :=
  mapPoly (fun s : StationField => (Module.finrank ℚ s.K : ℝ)) k

/-- Log-root discriminant parameter (verbatim `NF.rd`). -/
def rd (k : NF) : Hy ℝ :=
  mapPoly (fun s : StationField => Conjectures.Bsd.ShaInitialV2.W1.rdLog s.K) k

/-- Ramification predicate at a hyperprime (verbatim `NF.Ram`). -/
def Ram (k : NF) (p : HPri) : Prop :=
  predPoly₂ (fun (s : StationField) (q : Nat.Primes) => (q.val : ℤ) ∣ NumberField.discr s.K) k p

/-- Kit object (pure-germ expansion of `★(Kit k.K)`). -/
def kits (k : NF) : Obj.{0} :=
  objOfHyType (mapPoly (fun s : StationField => (Kit s.K : Type)) k)

theorem dg_ge (k : NF) : (1 : Hy ℝ) ≤ k.dg := by
  obtain ⟨j, kv, hk⟩ := g_surj StationField (germEquiv StationField k)
  have hkeq : k = germ j kv := by
    have := congrArg (germEquiv StationField).symm hk
    simpa [germ] using this.symm
  rw [hkeq, show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const j 1).symm]
  unfold dg
  rw [mapPoly_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Filter.Eventually.of_forall fun w => by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := (kv w).K)))

theorem rd_nonneg (k : NF) : (0 : Hy ℝ) ≤ k.rd := by
  obtain ⟨j, kv, hk⟩ := g_surj StationField (germEquiv StationField k)
  have hkeq : k = germ j kv := by
    have := congrArg (germEquiv StationField).symm hk
    simpa [germ] using this.symm
  rw [hkeq, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
  unfold rd
  rw [mapPoly_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Filter.Eventually.of_forall fun w => by
    have hd : 1 ≤ |NumberField.discr (kv w).K| :=
      Int.one_le_abs (NumberField.discr_ne_zero (kv w).K)
    have hr : (1 : ℝ) ≤ |(NumberField.discr (kv w).K : ℝ)| := by exact_mod_cast hd
    exact div_nonneg (Real.log_nonneg hr) (Nat.cast_nonneg _))

end NF
end FieldsSec

/-! ## 2. `ShaFiniteness.Op.{Basic, Script}` and `Init.Invites` anchor re-exports -/

abbrev OpObj (S : Obj.{0}) (K G : Type) [Field K] : Obj.{0} :=
  Conjectures.Bsd.ShaAvArenaV2.opObj S K G

abbrev qExponent := Conjectures.Bsd.ShaAvArenaV2.Op.qExponent
abbrev qScalar := @Conjectures.Bsd.ShaAvArenaV2.Op.qScalar
abbrev OpQpow := @Conjectures.Bsd.ShaAvArenaV2.Op.qpow
abbrev OpDivAt := @Conjectures.Bsd.ShaAvArenaV2.Op.DivAt

abbrev scriptWt := Conjectures.Bsd.ShaAvImpossibleV1.scriptWt
abbrev scriptG := Conjectures.Bsd.ShaAvImpossibleV1.scriptG
abbrev scriptPow := Conjectures.Bsd.ShaAvImpossibleV1.scriptPow
abbrev scriptLift := Conjectures.Bsd.ShaAvImpossibleV1.scriptLift
abbrev scriptProj := Conjectures.Bsd.ShaAvImpossibleV1.scriptProj
abbrev scriptBopRat := Conjectures.Bsd.ShaAvImpossibleV1.scriptBopRat
abbrev scriptBopIntegralAt := @Conjectures.Bsd.ShaAvImpossibleV1.scriptBopIntegralAt
abbrev scriptRdLog := @Conjectures.Bsd.ShaAvImpossibleV1.scriptRdLog

/-- Verbatim `ShaFiniteness.Init.Invites`, defeq to `ShaAvImpossibleV1.scriptInvites`. -/
abbrev Invites (d : Script) : Prop :=
  Conjectures.Bsd.ShaAvImpossibleV1.scriptInvites d

/-- Canonical `two` prime (verbatim `ShaFiniteness.Init.two`). -/
abbrev twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- `Init.field` construction from `Script` (verbatim). -/
abbrev scriptField (d : Script) : StationField :=
  { K := d.K, field := d.field, nf := d.numberField, gal := d.galois }

/-- `Init.nf` construction from `Script` (verbatim). -/
abbrev scriptNF (d : Script) : NF :=
  Conjectures.Bsd.ShaAvArenaV2.NSA.std (scriptField d)

end Conjectures.Bsd.ShaInitialV2.W4
