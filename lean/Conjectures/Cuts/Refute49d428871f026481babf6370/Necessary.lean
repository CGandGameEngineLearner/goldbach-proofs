import Conjectures.TriangleLogSaving.Oh04.Necessary
import Conjectures.Cuts.Refute49d428871f026481babf6370.Old
namespace RH
open OE Finset OI
open scoped Classical

theorem required {H : Finset (Finset ℕ)} (sub : old ⊆ H) (size : H.card = 175)
    (small : ∀ U ∈ H, U.card ≤ 85) (hd : ∀ U ∈ H, U ⊆ OE.D)
    (h : Recover H) {x y z : ℕ} (hx : x ∈ OE.D) (hy : y ∈ OE.D) (hz : z ∈ OE.D)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (cnt : (old.filter fun U => sep U x y ∧ sep U x z).card ≤ 1) :
    ∃ U ∈ H, U ∈ pool ∧ sep U x y ∧ sep U x z := by
  let J := old.filter fun U => sep U x y ∧ sep U x z
  have he : ∃ E ∈ H, ∀ V ∈ J, V = E := by
    rcases J.eq_empty_or_nonempty with he|⟨E,he⟩
    · obtain ⟨E,hE⟩ := card_pos.mp (show 0 < H.card by omega)
      exact ⟨E,hE,by simp [he]⟩
    exact ⟨E,sub (mem_filter.mp he).1,fun _ hv => card_le_one.mp cnt _ hv _ he⟩
  obtain ⟨E,hE,he⟩ := he
  obtain ⟨U,hu,hsep⟩ := Probe.separate h hx hy hz hxy hxz hyz E hE
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  have hn : U ∉ old := fun ho => hne (he _ (mem_filter.mpr ⟨ho,hsep⟩))
  have hp : U.Nonempty := by
    by_cases hy' : y ∈ U
    · exact ⟨y,hy'⟩
    exact ⟨x,hsep.1.mpr hy'⟩
  have hv := valid_weak (h.valid size) (insert_subset hu sub)
  exact ⟨U,hu,mem_filter.mpr ⟨mem_powerset.mpr (hd U hu),hp,small U hu,hn,hv⟩,hsep⟩

end RH
