import Conjectures.TriangleLogSaving.Gl05.Ready
import Conjectures.TriangleLogSaving.Gl05.Quant
import Conjectures.TriangleLogSaving.Gl05.ChooseRows
import Conjectures.TriangleLogSaving.Gl05.Ban

-- Adapted from our GQ03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PeakGL

open scoped Topology

open Crown

-- The cardinal budgeting and disjoint choice follow our GQ10 argument.
theorem supply :
    ∃ a : ℝ, 0 < a ∧ ∀ N₀ : ℕ, ∃ N m : ℕ, ∃ v : V, ∃ U : USet, ∃ t : Picks,
      N₀ ≤ N ∧ Ready N m v U t ∧ a*N ≤ m * (log N)^11 := by
  obtain ⟨c,hc,hT⟩ := petals
  refine ⟨c/400000,by positivity,?_⟩
  intro N₀
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((quant c hc).and
    (ban (c/400000) (by positivity)))
  obtain ⟨N,h,r,hn,frame,rows⟩ := hT (N₀+K+2000)
  choose T good bound using rows
  let v := unit h r
  have rangeV : RangeData N v := by
    obtain ⟨hh,hb,hr,hr',_⟩ := frame
    unfold v
    constructor <;> norm_num [S,H,unit,R] <;> omega
  obtain ⟨⟨m,hm,hsize,hlo,haux⟩,hcov⟩ := hK N (by omega)
  have hsub (i : Fin 9) : 100000*(if i.val < 4 then m else 1) ≤ (T i).card := by
    have h' := bound i
    split <;> rename_i hi
    · rw [ite_eq_left hi] at h'
      have := hlo _ h'
      omega
    · rw [ite_eq_right hi] at h'
      exact (Nat.mul_one _).le.trans (haux _ h')
  obtain ⟨U,t,hu,hu',dis,hy,hinj,apart,space⟩ :=
    chooseRows m (by omega) T (keys v) (keyCap v) hsub
  have udry : Dry N m v U t := ⟨rangeV,hm,hu',dis,hinj,apart,space⟩
  refine ⟨N,m,v,U,t,by omega,?_,hsize⟩
  apply ready frame udry (fun i x hx => good _ x (hu i hx)) (fun i => good _ _ (hy i))
  exact hcov v (U 0) rangeV (fun x hx => mainGood (h:=h) (r:=r) (good _ x (hu 0 hx)))
    (by rw [hu']; exact hsize)

end PeakGL
