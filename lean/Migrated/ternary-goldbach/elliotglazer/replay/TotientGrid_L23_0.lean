import Totient
import TotientGrid_L22_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi_ratio (n : Nat) (h : 2331 ≤ n) : 120*n < n.totient^2 := all_totient (fun m h1 h2 => grid1x1166 m h1 (by omega)) n h
end GoldbachEnergy
