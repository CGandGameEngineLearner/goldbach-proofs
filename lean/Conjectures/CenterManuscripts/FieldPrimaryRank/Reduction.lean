import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Primary
import Conjectures.CenterManuscripts.FieldPrimaryRank.Search
import Conjectures.CenterManuscripts.FieldRankLowerSearch

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical


open FieldSysCommon

abbrev Input := A × A × A × A × A × A
abbrev Number := Input × ℕ →. ℕ
def valid {K : Type} [Field K] [NumberField K] (a : K) (l : A) :=
  minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤

def elliptic {K : Type} [Field K] [NumberField K] (a : K) (b c d e f : A) :
    WeierstrassCurve K := ⟨val a b,val a c,val a d,val a e,val a f⟩

def HasPrimary (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) :=
  ∃ p : ℕ, Nat.Prime p ∧ Finite (Primary E p)

def Orders : Prop :=
  ∃ ord : Number, Partrec ord ∧
    ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l →
    ∀ b c d e f : A, let E := elliptic a b c d e f
    ∀ [E.IsElliptic], ∀ m : ℕ, 2 ≤ m →
      ∃ n ∈ ord ((l,b,c,d,e,f),m), Finite (Sel E m) ∧ n = Nat.card (Sel E m)

def Target : Prop :=
  ∃ F : Input →. ℕ, Partrec F ∧
    ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l →
    ∀ b c d e f : A, let E := elliptic a b c d e f
    ∀ [E.IsElliptic], HasPrimary K E → ∃ r ∈ F (l,b,c,d,e,f), r = rk E

def CountLaw : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], Cardinality E

theorem via_orders (h : Orders) (hc : CountLaw) : Target := by
  obtain ⟨lo,hl,hlo⟩ := FieldRankLowerSearch
  obtain ⟨ord,ho,hord⟩ := h
  obtain ⟨F,hF,h⟩ := search lo ord hl ho
  refine ⟨F,hF,?_⟩
  intro K _ _ a l hv b c d e f E hE hp
  have hs := hord K a l hv b c d e f
  have ht := hc K E
  refine ⟨rk E,h _ _ (@hlo K _ _ a l hv b c d e f hE) ?_ ?_,rfl⟩
  · intro m hm
    obtain ⟨n,hn,_,he⟩ := hs m hm
    exact ⟨n,hn,he.symm ▸ lower E ht m hm⟩
  obtain ⟨m,hm,hu⟩ := small E ht hp
  obtain ⟨n,hn,_,he⟩ := hs m hm
  exact ⟨m,hm,n,hn,he.symm ▸ hu⟩

end
end PRank
