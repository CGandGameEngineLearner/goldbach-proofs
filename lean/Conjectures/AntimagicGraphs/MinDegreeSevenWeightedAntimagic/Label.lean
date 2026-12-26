import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.LabelWeights
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Hall

/-! Final assignment of labels, following Deng and Yu, arXiv:2612.08507,
Section 4, Steps 3–5. -/
namespace WAM.CutWitness.Reserved

open Finset Label

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

theorem realize (hp : C.designateOk p) (w : V → ℤ) (adj : Bool) (l : R.H → ℕ)
    (s : C.Y → ZMod 3) (h : R.Conditions w adj l s) : Goal G w := by
  obtain ⟨hl, hs, hx, hy, he⟩ := h
  let A := R.partialWeight w adj l
  let ax : C.X → ℤ := fun x => A x
  let ay : C.Y → ℤ := fun y => A y
  obtain ⟨i, j, hi, hj, hhall⟩ := WAM.match_indices (fun y => ay y / 3)
  let a := center R.ctrl ax s i j
  let b := leaf ay i j
  have ha (x : C.X) : (a x : ZMod 3) ≠ 0 :=
    (center_res R.ctrl ax s hs i j x).trans_ne (hx x)
  have hb (x : C.X) (hx : p ≠ some x) : (b (C.m x) : ZMod 3) = 0 :=
    (leaf_res ay i j (C.m x)).trans (hy x hx)
  have hd (x : C.X) (hx : p = some x) : (a x : ZMod 3) ≠ (b (C.m x) : ZMod 3) := by
    intro hh
    exact he x hx ((center_res R.ctrl ax s hs i j x).symm.trans
      (hh.trans (leaf_res ay i j (C.m x))))
  obtain ⟨k, hk, hiX, hXY⟩ := terminal R.f C.m R.matched p (fun hn => (hp hn).2) a b ha hb hd
  have hiY : Function.Injective (fun y => b y + 3 * (k y : ℤ)) := by
    intro y z hh
    apply hhall k hk
    dsimp only [b, leaf] at hh ⊢
    omega
  obtain ⟨F, hbij, hf⟩ := R.glue (R.slot_inj adj s hl hi hj hk) (R.slot_bounds adj s hl hi hj hk)
  refine ⟨F, hbij, ?_⟩
  exact join_injective C _ _ _ hiX hiY hXY (R.final_x w hi hj hk hf) (R.final_y w hi hj hk hf)

end WAM.CutWitness.Reserved
