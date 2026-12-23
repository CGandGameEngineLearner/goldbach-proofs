import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Pool

/- Apache-2.0. Integer certificate for the reciprocal square budget. -/
namespace OrdinaryQ
open Finset
def reserveN : ℕ := 20233760433995033233

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c0 : chunk 0 500 = 20197419159788842045 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c500 : chunk 500 500 = 14623865141616238 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c1000 : chunk 1000 500 = 4734724581815175 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c1500 : chunk 1500 500 = 2132851444678270 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c2000 : chunk 2000 500 = 1283597434047563 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c2500 : chunk 2500 500 = 841430060652779 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c3000 : chunk 3000 500 = 560810795745668 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c3500 : chunk 3500 500 = 439483883854437 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c4000 : chunk 4000 500 = 335640616564733 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c4500 : chunk 4500 500 = 261854149641333 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c5000 : chunk 5000 500 = 203638010391040 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c5500 : chunk 5500 500 = 176712861310203 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c6000 : chunk 6000 500 = 151546696912019 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c6500 : chunk 6500 500 = 126928159924570 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c7000 : chunk 7000 500 = 95210675715958 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c7500 : chunk 7500 500 = 95526358155696 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c8000 : chunk 8000 500 = 76691851903513 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c8500 : chunk 8500 500 = 76001612122046 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c9000 : chunk 9000 500 = 70042127688210 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c9500 : chunk 9500 500 = 54717743451736 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem c10000 : chunk 10000 1 = 0 := by decide +kernel

def acc (n : ℕ) := ∑ p ∈ Ico 0 n, qterm p

theorem split_acc (a n b : ℕ) (he : a+n=b) : acc b = acc a + chunk a n := by
  subst b
  unfold acc
  rw [chunk_sum]
  exact (sum_Ico_consecutive qterm (Nat.zero_le a) (Nat.le_add_right a n)).symm

theorem use_acc {K t b : ℕ} (hk : 0 < K) (hb : K+1=b)
    (hu : acc b + (unitN/K+1) ≤ t) : Reserve {2} t := by
  subst b
  exact reserve_init hk hu

set_option maxHeartbeats 3000000 in
theorem reserveN_ok : Reserve {2} reserveN := by
  apply use_acc (K:=10000) (b:=10001) (by decide) rfl
  rw [split_acc 10000 1 10001 rfl, c10000]
  rw [split_acc 9500 500 10000 rfl, c9500]
  rw [split_acc 9000 500 9500 rfl, c9000]
  rw [split_acc 8500 500 9000 rfl, c8500]
  rw [split_acc 8000 500 8500 rfl, c8000]
  rw [split_acc 7500 500 8000 rfl, c7500]
  rw [split_acc 7000 500 7500 rfl, c7000]
  rw [split_acc 6500 500 7000 rfl, c6500]
  rw [split_acc 6000 500 6500 rfl, c6000]
  rw [split_acc 5500 500 6000 rfl, c5500]
  rw [split_acc 5000 500 5500 rfl, c5000]
  rw [split_acc 4500 500 5000 rfl, c4500]
  rw [split_acc 4000 500 4500 rfl, c4000]
  rw [split_acc 3500 500 4000 rfl, c3500]
  rw [split_acc 3000 500 3500 rfl, c3000]
  rw [split_acc 2500 500 3000 rfl, c2500]
  rw [split_acc 2000 500 2500 rfl, c2000]
  rw [split_acc 1500 500 2000 rfl, c1500]
  rw [split_acc 1000 500 1500 rfl, c1000]
  rw [split_acc 500 500 1000 rfl, c500]
  rw [split_acc 0 500 500 rfl, c0]
  decide

end OrdinaryQ
