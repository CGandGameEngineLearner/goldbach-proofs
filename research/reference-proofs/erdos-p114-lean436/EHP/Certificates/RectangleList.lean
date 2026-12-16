module

public import EHP.Certificates.QuarticAdaptive
public import Mathlib.Data.List.Pairwise

@[expose] public section

namespace EHP

instance : Std.Symm GridRectangle.separated where
  symm r s h := by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))

theorem rectangleList_valid (rs : List GridRectangle) (hv : ∀ r ∈ rs, r.valid) :
    ∀ r ∈ rs.toFinset, r.valid := by
  intro r hr
  exact hv r (List.mem_toFinset.mp hr)

theorem rectangleList_separated (rs : List GridRectangle) (hp : rs.Pairwise GridRectangle.separated) :
    ∀ r ∈ rs.toFinset, ∀ s ∈ rs.toFinset, r ≠ s → r.separated s := by
  intro r hr s hs hne
  exact hp.forall (List.mem_toFinset.mp hr) (List.mem_toFinset.mp hs) hne

theorem rectangleList_checked (T : ℕ → Inclusion.Interval Dyadic × Inclusion.Interval Dyadic)
    (a : QuarticInput) (rs : List GridRectangle)
    (hc : ∀ r ∈ rs, quarticRectangleCheck T a r = true) :
    ∀ r ∈ rs.toFinset, quarticRectangleCheck T a r = true := by
  intro r hr
  exact hc r (List.mem_toFinset.mp hr)

theorem rectangleList_sum (rs : List GridRectangle) (hn : rs.Nodup) :
    ∑ r ∈ rs.toFinset, r.areaUnits = (rs.map GridRectangle.areaUnits).sum :=
  List.sum_toFinset _ hn

end EHP
