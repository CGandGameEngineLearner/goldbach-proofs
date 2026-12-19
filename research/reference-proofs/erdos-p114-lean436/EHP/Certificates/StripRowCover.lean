module

public import EHP.Certificates.FineStripMassRows

@[expose] public section
namespace EHP.Certificates.FineStrip

/-- The phase rectangle is an explicit argument so that applying this theorem
does not require unification on large arrays of certified coordinates. -/
theorem Grid.covered_of_rows (g : Grid) (n d : ℕ) (height : Bin → ℕ × ℕ) (units : ℕ)
    (b : Phase) (radix : ℕ) (top low : WordRow)
    (ht : g.topCorrect n b.topStart b.topWidth radix top)
    (hl : g.lowCorrect d b.lowStart b.lowWidth low)
    (mass : units ≤ g.rowMass height radix top low) : Covered g n d height units b :=
  .terminal b (mass.trans_eq (g.rowMass_eq n d height b radix top low ht hl))

end EHP.Certificates.FineStrip
