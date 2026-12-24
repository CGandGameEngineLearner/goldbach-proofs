import Mathlib

namespace FieldPairCatalogueAux

open Polynomial
noncomputable section

private def pol (v : List ℚ) : Polynomial ℚ :=
  (v.zipIdx.map (fun t => C t.1 * X ^ t.2 : ℚ × ℕ → Polynomial ℚ)).sum

private lemma pol_cons (q : ℚ) (v : List ℚ) : pol (q :: v) = C q + pol v * X := by
  unfold pol
  rw [List.zipIdx_cons', List.map_cons, List.sum_cons, List.map_map, ← List.sum_map_mul_right]
  simp [Function.comp_def, pow_succ, mul_assoc]

private lemma pol_onto (p : Polynomial ℚ) : ∃ v, pol v = p := by
  by_cases h : p = 0
  · exact ⟨[], by simp [pol, h]⟩
  obtain ⟨v, hv⟩ := pol_onto p.divX
  exact ⟨p.coeff 0 :: v, by rw [pol_cons, hv, add_comm, divX_mul_X_add]⟩
termination_by p.degree
decreasing_by exact degree_divX_lt h

private lemma val_onto {K : Type} [Field K] [NumberField K] (a : K)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (fun v : List ℚ => aeval a (pol v)) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at ha
  intro x
  obtain ⟨p, rfl⟩ := ha x
  obtain ⟨v, rfl⟩ := pol_onto p
  exact ⟨v, rfl⟩

def decDef {V : Type} [Primcodable V] [Inhabited V] (n : ℕ) : V :=
  (Encodable.decode (α := V) n).getD default

lemma decDef_computable {V : Type} [Primcodable V] [Inhabited V] :
    Computable (decDef (V := V)) :=
  (Primrec.option_getD_default.comp Primrec.decode).to_comp

lemma decDef_surjective {V : Type} [Primcodable V] [Inhabited V] :
    Function.Surjective (decDef (V := V)) := fun v =>
  ⟨Encodable.encode v, by simp [decDef]⟩

end
end FieldPairCatalogueAux

theorem Conjectures.CenterManuscripts.FieldPairCatalogue : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ e : A × ℕ → A × A, Computable e ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → Function.Surjective (fun n : ℕ => (val a (e (l,n)).1,val a (e (l,n)).2))) := by
  classical
  refine ⟨fun p => FieldPairCatalogueAux.decDef p.2,
    FieldPairCatalogueAux.decDef_computable.comp Computable.snd, ?_⟩
  intro K _ _ a l hvalid ⟨x, y⟩
  obtain ⟨u, hu⟩ := FieldPairCatalogueAux.val_onto a hvalid.2 x
  obtain ⟨v, hv⟩ := FieldPairCatalogueAux.val_onto a hvalid.2 y
  obtain ⟨n, hn⟩ := FieldPairCatalogueAux.decDef_surjective (u, v)
  refine ⟨n, ?_⟩
  simp only [hn]
  exact Prod.ext hu hv
