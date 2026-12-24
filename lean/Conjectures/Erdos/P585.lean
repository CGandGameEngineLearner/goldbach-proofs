import Mathlib
import Conjectures.Erdos.P585.E3AlmostReg
import Conjectures.Erdos.P585.E4NearReg
import Conjectures.Erdos.P585.Lemma41
import Conjectures.Erdos.P585.Lemma51
import Conjectures.Erdos.P585.Lemma53
import Conjectures.Erdos.P585.Lemma52For54
import Conjectures.Erdos.P585.Lemma62
import Conjectures.Erdos.P585.Lemma71
import Conjectures.Erdos.P585.Lemma72
import Conjectures.Erdos.P585.Lemma81
import Conjectures.Erdos.P585.Lemma82
import Conjectures.Erdos.P585.Theorem12
import Conjectures.Erdos.P585.Prop21
import Conjectures.Erdos.P585.Sec3Assembly

theorem Conjectures.Erdos.P585 : ((
letI := Classical.propDecidable;
let HasTwoEdgeDisjointCycles {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (u v : V) (p : G.Walk u u) (q : G.Walk v v),
    p.IsCycle ∧ q.IsCycle ∧ (∀ x : V, x ∈ p.support ↔ x ∈ q.support) ∧
    ∀ e ∈ p.edges, e ∉ q.edges;
∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ G : SimpleGraph (Fin n),
  C * (n : ℝ) * Real.log (Real.log (n : ℝ)) < (G.edgeSet.ncard : ℝ) → HasTwoEdgeDisjointCycles G
)) := by
  exact Conjectures.Erdos.P585.erdos_p585_of_components
    Conjectures.Erdos.P585.janzer_sudakov_almost_regular
    Conjectures.Erdos.P585.prop_E4_proof
    (Conjectures.Erdos.P585.prop21_of_lemmas
      Conjectures.Erdos.P585.lemma41_main
      Conjectures.Erdos.P585.lemma53_main
      Conjectures.Erdos.P585.lemma54_main
      (Conjectures.Erdos.P585.theorem12_of_lemmas
        Conjectures.Erdos.P585.lemma41_main
        Conjectures.Erdos.P585.lemma51_main
        Conjectures.Erdos.P585.lemma53_main
        Conjectures.Erdos.P585.lemma54_main
        Conjectures.Erdos.P585.lemma62_main
        (Conjectures.Erdos.P585.lemma71_of_lemma41
          Conjectures.Erdos.P585.lemma41_main
          Conjectures.Erdos.P585.lemma51_main)
        Conjectures.Erdos.P585.lemma72_main
        (Conjectures.Erdos.P585.lemma82_of_lemma81
          Conjectures.Erdos.P585.lemma81_main)))
