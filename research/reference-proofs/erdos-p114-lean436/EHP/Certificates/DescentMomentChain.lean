module

public import EHP.Certificates.DerivativeDescentData
public import EHP.Certificates.CollinearMomentData

@[expose] public section
namespace EHP.Certificates

/-- The terminal coefficient array is indexed from the leading term and
the moment test is indexed from the constant term. The terminal comparison
checks both the index conversion and all numerical bounds. -/
def descentCoversAt (line : ℚ) (w : CollinearMomentRow) (n : ℕ) (old : Array ℕ) :
    List DerivativeDescentStep → Bool
  | [] => decide (∀ i : Fin (n-2), let j := (i:ℕ)+2
      n-j<old.size ∧ descentEntry old (n-j) ≤ w.entry w.coefficients j)
  | s::steps => decide (s.valid n old line) && descentCoversAt line w n s.after steps

abbrev descentCovers := descentCoversAt (49/60)

end EHP.Certificates
