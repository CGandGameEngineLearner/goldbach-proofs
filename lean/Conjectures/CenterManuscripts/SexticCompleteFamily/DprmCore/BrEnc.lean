import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrHyp

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Bridges B1 and B2: an r.e. predicate is the domain of a
function of the code, and the Cantor pairing and the code of a `Fin k`-tuple
are Diophantine functions.
-/

namespace DprmCore

open Dioph Encodable

/-- B1: an r.e. predicate on a primcodable type is the domain of a
Partrec function evaluated at the code. -/
theorem rePred_nat_partrec {α : Type} [Primcodable α] {V : α → Prop} (hV : REPred V) :
    ∃ g : ℕ →. ℕ, Nat.Partrec g ∧ ∀ a, V a ↔ (g (encode a)).Dom := by
  refine ⟨_, hV, fun a => ?_⟩
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Part.map_Dom]
  exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

/-- B2a: the Cantor pairing of two Diophantine functions is Diophantine. -/
theorem pair_diophFn {α : Type} {f g : (α → ℕ) → ℕ} (hf : DiophFn f) (hg : DiophFn g) :
    DiophFn fun v => Nat.pair (f v) (g v) := by
  have hF : DiophFn fun u : Option α → ℕ => f (u ∘ some) := reindex_diophFn some hf
  have hG : DiophFn fun u : Option α → ℕ => g (u ∘ some) := reindex_diophFn some hg
  have hZ : DiophFn fun u : Option α → ℕ => u none := proj_dioph none
  have h1 := Dioph.inter (lt_dioph hF hG)
    (eq_dioph hZ (add_dioph (mul_dioph hG hG) hF))
  have h2 := Dioph.inter (le_dioph hG hF)
    (eq_dioph hZ (add_dioph (add_dioph (mul_dioph hF hF) hF) hG))
  refine Dioph.ext (Dioph.union h1 h2) fun u => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  unfold Nat.pair
  split_ifs with h
  · constructor
    · rintro (⟨_, h3⟩ | ⟨h4, _⟩)
      · exact h3.symm
      · omega
    · intro h3
      exact Or.inl ⟨h, h3.symm⟩
  · constructor
    · rintro (⟨h4, _⟩ | ⟨_, h3⟩)
      · exact absurd h4 h
      · exact h3.symm
    · intro h3
      exact Or.inr ⟨by omega, h3.symm⟩

/-- The list code of `List.ofFn` of Diophantine functions is Diophantine. -/
theorem encode_ofFn_diophFn {α : Type} :
    ∀ (n : ℕ) (f : Fin n → (α → ℕ) → ℕ), (∀ i, DiophFn (f i)) →
      DiophFn fun v => encode (List.ofFn fun i => f i v)
  | 0, f, _ => by
    have e : (fun v => encode (List.ofFn fun i => f i v)) = fun _ => 0 := by
      funext v
      simp
    rw [e]
    exact const_dioph 0
  | n + 1, f, hf => by
    have ih := encode_ofFn_diophFn n (fun i => f i.succ) fun i => hf i.succ
    have e : (fun v => encode (List.ofFn fun i => f i v)) =
        fun v => Nat.pair (f 0 v) (encode (List.ofFn fun i => f i.succ v)) + 1 := by
      funext v
      simp [List.ofFn_succ]
    rw [e]
    exact add_dioph (pair_diophFn (hf 0) ih) (const_dioph 1)

/-- The `Primcodable` code of a tuple is the list code of its entries. -/
theorem encode_finArrow_eq {k : ℕ} (v : Fin k → ℕ) :
    @encode _ Primcodable.toEncodable v = encode (List.ofFn v) := by
  simp only [Encodable.encode_ofEquiv]
  refine (Encodable.Subtype.encode_eq ((Equiv.vectorEquivFin ℕ k).symm v)).trans ?_
  exact congrArg encode (List.Vector.toList_ofFn v)

/-- B2: the code of a `Fin k`-tuple (as used by `REPred`) is Diophantine. -/
theorem encode_finArrow_diophFn (k : ℕ) :
    DiophFn fun v : Fin k → ℕ => @encode _ Primcodable.toEncodable v := by
  have h := encode_ofFn_diophFn k (fun i (v : Fin k → ℕ) => v i) fun i => proj_dioph i
  have e : (fun v : Fin k → ℕ => @encode _ Primcodable.toEncodable v) =
      fun v => encode (List.ofFn fun i => v i) := by
    funext v
    exact encode_finArrow_eq v
  rw [e]
  exact h

end DprmCore
