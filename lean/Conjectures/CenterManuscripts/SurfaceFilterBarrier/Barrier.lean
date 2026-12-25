import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.SearchPR

/-!
The filter obstruction in Taoyu Zhu, Cubic Surfaces, Polynomial Solutions and
Integer Points, Theorem 4.5 (digit consequence), doi 10.5281/zenodo.25550372.

Words use the convention of SurfaceDigitLength. The leftmost letter acts last.
Setup and Digit use the construction of SurfaceDigitLength and SurfaceGrowthGap.
Compare through Transfer compare signs at two large parameters by cancelling
equal monomials and reducing in the last changed coordinate.
States and Read preserve congruences by bounded corrections. Pairs through
Lower count the resulting points using coprime pairs.
Block through Exceptions give a finite search bound for exceptional words.
For a long alternating block of length 4n, the binomial expansion modulo the
fixed power of F gives divisibility by n after multiplying by a fixed factorial.
Remainder bounds force exactness with the block deleted.
Tail and Decision combine the two cases. Integer through SearchPR verify
primitive recursiveness of the bounded search with the filter as input.
-/

namespace SFB
noncomputable section

open SurfaceDigitLength Nat.Partrec Denumerable
variable {W : ℕ → Prop}
lemma undecidable (h : ∀ V : ℕ → Prop, REPred V → ManyOneReducible V W) :
    ¬ ComputablePred W := by
  intro hc
  let V : ℕ → Prop := fun n => ((ofNat Code n).eval 0).Dom
  have hr : REPred V := Partrec.comp (ComputablePred.halting_problem_re 0) (Computable.ofNat Code)
  have hm : ManyOneReducible (fun c : Code => (c.eval 0).Dom) V :=
    ⟨Encodable.encode,Computable.encode,fun c => by simp [V]⟩
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible (hm.trans (h V hr)) hc)

lemma Setup.barrier (S : Setup W) (h : ∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)
    {b : ℕ} (hb : 2 ≤ b) (f : ℕ → Tests) (hf : Computable f)
    (hp : ∀ e, (W e → ∃ p : Pt, S.ok b e (f e) (dig b (p 2)) p) ∧
      (¬ W e → ∀ t, sparse (S.ok b e (f e) t))) : False := by
  have hh : PrimrecPred fun a : ℕ × Tests => S.search b a.1 a.2 :=
    PR.search S b Primrec.fst Primrec.snd
  have hm : ManyOneReducible W (fun a : ℕ × Tests => S.search b a.1 a.2) :=
    ⟨_,Computable.id.pair hf,fun e => S.decide_iff hb (hp e).1 (hp e).2⟩
  exact undecidable h (ComputablePred.computable_of_manyOneReducible hm hh.computablePred)

end
end SFB

