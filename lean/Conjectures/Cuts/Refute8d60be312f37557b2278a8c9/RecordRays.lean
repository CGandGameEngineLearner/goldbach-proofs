import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.ColdRecode
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.TapePairLimit
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.TrapezoidRays
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.PositiveGeo

/- Single-scale records in the bare web of the cold printer. -/
noncomputable section

namespace Conjectures.Bsd.BookModel.Print

open Filter Stamp SeedC03.HeckeWeil Ent G
open scoped Topology

variable {I : Type 1} [Nonempty I] {S : Setup ℚ I} {D : Decor Empty}
variable (F : Printer S D) [F.Ink] {n : I → ℕ} (hn : Tendsto n S.u atTop)

include hn in
theorem Printer.trace_perm {A B : Rows I} (g : A.Gate B) (t : ℝ) :
    F.perm g (F.traceTape n A t) = F.traceTape n B t := by
  unfold Printer.traceTape
  rw [F.perm_tape (v := fun i => Trapezoid.offset (n i) t • Trapezoid.e₀)
    ((Trapezoid.tendsto_site t).comp hn)]
  congr 1
  funext i
  rw [Nat.card_congr (g i)]

include hn in
theorem Printer.trace_prod (A B : Rows I) (t : ℝ) :
    F.prod (F.traceTape n A t) (F.traceTape n B t) = F.traceTape n (A.prod B) t := by
  unfold Printer.traceTape
  rw [F.prod_tape (v := fun i => Trapezoid.offset (n i) t • Trapezoid.e₀)
    ((Trapezoid.tendsto_site t).comp hn)]
  congr 1
  funext i
  simp only [Rows.prod, Nat.card_prod, Nat.cast_mul, Pi.add_apply]
  have pos (C : Rows I) : (Nat.card (C i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [Real.log_mul (pos A) (pos B), mul_add]

variable [F.Core]

include hn in
theorem Printer.trace_ctrl {A B : Rows I} (p : ∀ i, A i → (B i ≃ B i)) {t : ℝ}
    (h : F.Lit (F.traceTape n A t)) :
    (Mark.base F.W).act (ctrl (A := A) (B := B) p)
        ((Mark.base F.W).ten (F.point (F.traceTape n A t)) 0) =
      (Mark.base F.W).ten (F.point (F.traceTape n A t)) 0 := by
  unfold Printer.traceTape Printer.tape at h ⊢
  exact F.act_ctrl_zero p (.record ((Trapezoid.tendsto_site t).comp hn) _)
    (.of_forall fun i => record_shows _ _) h

abbrev Printer.letters (n : I → ℕ) : Web (Ent.frame .single) :=
  (Mark.base F.W).pull (traceRows n)

variable {s : Spec S} {r : Ribbon s D}

def Printer.rays (test : F.Tested r) (hd : D.dir = Trapezoid.e₁)
    (hn : Tendsto n S.u atTop) : PositiveGeo.Rays (F.letters n) := by
  let a := traceRows n
  let z (A : Reg .single) (t : ℝ) := F.traceTape n (a A) t
  have ok (A : Reg .single) := F.rays_of_bare_Q (a A) (z A)
    (F.traceTape_zero n _) A.rate_nonneg
    (test.traceTape_Q hd hn _ (traceRows_log_card n A))
  refine {
    v := fun A t => F.point (z A t)
    zero := fun A => ?_
    neutral := fun A _ ht => (ok A).2.1 ht
    speed := fun A _ _ hs ht => (ok A).2.2 hs ht
    act := ?_
    ten := ?_
    ctrl := ?_ }
  · dsimp only [z]
    rw [F.traceTape_zero, F.point_o]
  · intro A B g t ht
    change (Mark.base F.W).act (a.map g.up) (F.point (z A t)) = F.point (z B t)
    rw [← F.point_perm _ ((ok A).1 ht)]
    exact congrArg F.point (F.trace_perm hn (a.map g.up) t)
  · intro A B t ht
    change F.point (z (Reg.prod A B) t) =
      (Mark.base F.W).act (a.zip A B)
        ((Mark.base F.W).ten (F.point (z A t)) (F.point (z B t)))
    rw [← F.point_prod ((ok A).1 ht) ((ok B).1 ht),
      ← F.point_perm _ (F.lit_prod ((ok A).1 ht) ((ok B).1 ht))]
    dsimp only [z]
    rw [F.trace_prod hn, F.trace_perm hn]
  · intro A B f t ht
    let y : Mark.base F.W ((a A).prod (a B)) :=
      (Mark.base F.W).ten (F.point (z A t)) 0
    change (Mark.base F.W).act ((traceRows n).map (Gate.ctrl (A := A) (B := B) (C := B) f).up)
        ((Mark.base F.W).act ((traceRows n).zip A B) y) =
      (Mark.base F.W).act ((traceRows n).zip A B) y
    rw [← Web.act_seq, traceRows_zip_ctrl, Web.act_seq]
    exact congrArg ((Mark.base F.W).act ((traceRows n).zip A B))
      (F.trace_ctrl hn (traceCtrl n A B f) ((ok A).1 ht))

end Conjectures.Bsd.BookModel.Print
