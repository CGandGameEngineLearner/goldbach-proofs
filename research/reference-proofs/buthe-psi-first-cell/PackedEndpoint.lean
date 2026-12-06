import RectBridge
import RectCoverage
import Dense7658565
namespace ButheAnchor.Seven

theorem packed_endpoint : |Chebyshev.psi (A:ℝ)-(A:ℝ)| ≤ 500000 :=
  PackProof.mixed_endpoint (fun _ l h => Extended.tail130573 l h) ButheNumeric.Rect.all_rows

theorem packed_first_cell {t : ℝ} (ha : 1000000000000 ≤ t) (hb : t ≤ 1000004194304) :
    -(0.80:ℝ) ≤ (t-Chebyshev.psi t)/Real.sqrt t ∧ (t-Chebyshev.psi t)/Real.sqrt t ≤ 0.81 :=
  ButheRow.Macrocell.buthe_of_anchor packed_endpoint ha hb

end ButheAnchor.Seven
