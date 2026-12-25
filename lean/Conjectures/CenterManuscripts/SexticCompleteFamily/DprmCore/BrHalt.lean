import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrHyp

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
The halting set `haltSet p :⇔ (Code.ofNat p.unpair.1).eval p.unpair.2` is r.e. and
many-one complete; every r.e. set is the domain of a code.
-/

namespace DprmCore

open Encodable Nat.Partrec

/-- The halting set, indexed by pairs (code, input). -/
def haltSet (p : ℕ) : Prop :=
  ((Denumerable.ofNat Code p.unpair.1).eval p.unpair.2).Dom

/-- Every r.e. set of naturals is the domain of some code. -/
theorem rePred_code {W : ℕ → Prop} (hW : REPred W) :
    ∃ c : Code, ∀ e, W e ↔ (c.eval e).Dom := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hW
  refine ⟨c, fun e => ?_⟩
  rw [hc]
  simp only [Encodable.decode_nat, Part.coe_some, Part.bind_some, Part.map_Dom]
  exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

theorem haltSet_pair (c : Code) (e : ℕ) : haltSet (Nat.pair (encode c) e) ↔ (c.eval e).Dom := by
  simp [haltSet, Nat.unpair_pair]

theorem haltSet_re : REPred haltSet := by
  have h : Partrec fun p : ℕ => Code.eval (Denumerable.ofNat Code p.unpair.1) p.unpair.2 :=
    Code.eval_part.comp ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair)
  exact h.dom_re

theorem haltSet_complete {V : ℕ → Prop} (hV : REPred V) : ManyOneReducible V haltSet := by
  obtain ⟨c, hc⟩ := rePred_code hV
  refine ⟨fun e => Nat.pair (encode c) e, ?_, fun e => (hc e).trans (haltSet_pair c e).symm⟩
  exact (Primrec₂.natPair.comp (Primrec.const _) Primrec.id).to_comp

/-- Transfer of r.e.-ness and completeness along a pointwise equivalence. -/
theorem complete_of_iff {K : ℕ → Prop} (hK : ∀ e, K e ↔ haltSet e) :
    REPred K ∧ ∀ V : ℕ → Prop, REPred V → ManyOneReducible V K := by
  refine ⟨haltSet_re.of_eq fun e => (hK e).symm, fun V hV => ?_⟩
  obtain ⟨f, hf, hVf⟩ := haltSet_complete hV
  exact ⟨f, hf, fun a => (hVf a).trans (hK (f a)).symm⟩

/-- Precomposition with the first coordinate of a `Fin 1`-tuple. -/
theorem rePred_fin1 {W : ℕ → Prop} (hW : REPred W) : REPred fun w : Fin 1 → ℕ => W (w 0) := by
  have hc : Computable fun w : Fin 1 → ℕ => w 0 :=
    Computable.fin_app.comp Computable.id (Computable.const 0)
  exact hW.comp hc

/-- The binary halting relation on `Fin 2`-tuples is r.e. -/
theorem rePred_halt2 :
    REPred fun w : Fin 2 → ℕ => ((Denumerable.ofNat Code (w 0)).eval (w 1)).Dom := by
  have h0 : Computable fun w : Fin 2 → ℕ => w 0 :=
    Computable.fin_app.comp Computable.id (Computable.const 0)
  have h1 : Computable fun w : Fin 2 → ℕ => w 1 :=
    Computable.fin_app.comp Computable.id (Computable.const 1)
  have h : Partrec fun w : Fin 2 → ℕ => Code.eval (Denumerable.ofNat Code (w 0)) (w 1) :=
    Code.eval_part.comp ((Computable.ofNat Code).comp h0) h1
  exact h.dom_re

end DprmCore
