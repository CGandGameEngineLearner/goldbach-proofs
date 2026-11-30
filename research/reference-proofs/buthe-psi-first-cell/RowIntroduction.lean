module
public import NumericRows
import all NumericRows

namespace ButheNumeric

public theorem of_row_sum {i s : Nat} (lo : s*s ≤ 1000000000000/i)
    (hi : 1000000000000/i < (s+1)*(s+1)) (h : SumOk (1000000000000/i) i s 1 s 1) :
    Certified i := ⟨s,lo,hi,h⟩

public theorem one_row {j : Nat} (e : j=16384 ∨ j=16385 ∨ Certified j) :
    Rows j (j+1) := by
  intro i a b
  obtain rfl : i=j := by omega
  exact e

end ButheNumeric
