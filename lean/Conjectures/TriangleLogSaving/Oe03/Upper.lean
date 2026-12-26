import Conjectures.TriangleLogSaving.Oe02.Conclusion
import Conjectures.TriangleLogSaving.Oe03.Index
import Conjectures.TriangleLogSaving.Oe03.Witness

namespace O3
open OE Finset JG13KPrime

private def displacement (n : ℕ) :=
  (List.range n).countP fun i => Witness.perm i != i

private theorem displacements : displacement 171 = 82 := by decide +kernel

theorem moved_witness : (changes Witness.assign).card = 82 := by
  have eq : changes Witness.assign = D.filter (fun i => Witness.perm i ≠ i) := by
    apply filter_congr
    intro i hi
    rw [nat_eq hi]
    have hp : Witness.perm i ∈ D := Witness.perm_bij.mapsTo hi
    change (qAt (Witness.perm i) ≠ qAt i) ↔ _
    constructor
    · exact fun h e => h (congrArg qAt e)
    · exact fun h e => h (by rw [← endpoint_idx hp, e,endpoint_idx hi])
  rw [eq, ← displacements]
  change ((range 171).filter (fun i => Witness.perm i ≠ i)).card =
    (List.range 171).countP _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    (List.nodup_range.filter _)]
  simp [show (List.range 171).toFinset = Finset.range 171 by ext; simp]

theorem upper : ∃ f, bij f ∧ (miss f).card = 6 ∧ (changes f).card = 82 := by
  classical
  refine ⟨Witness.assign,Witness.assign_bij,le_antisymm ?_ (lower _ Witness.assign_bij),moved_witness⟩
  have h : miss Witness.assign ⊆ Witness.holes := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact Classical.byContradiction fun hn => he (Witness.realized (mem_range.mp hi) hn)
  exact (card_le_card h).trans (by decide)
end O3
