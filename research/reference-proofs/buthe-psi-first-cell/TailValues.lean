import TrueTail
import TruePrefix

namespace ButheAnchor.Seven

theorem right_edge : TrueAt R := by
  have computed : largeValue R=smallValue R := by decide +kernel
  exact computed.trans (smallValue_correct (n:=R) (by decide))

theorem tail_values {q : ℕ} (lo : 707107 ≤ q) (hi : q ≤ R) : TrueAt q := by
  generalize hd : R-q=d
  induction d generalizing q with
  | zero =>
    have eq : q=R := by omega
    exact eq ▸ right_edge
  | succ d ih =>
    have previous := ih (q:=q+1) (by omega) (by omega) (by omega)
    have adjacent := tail_correct lo (by omega)
    unfold TrueAt at previous ⊢
    unfold FiberTruth at adjacent
    omega

end ButheAnchor.Seven
