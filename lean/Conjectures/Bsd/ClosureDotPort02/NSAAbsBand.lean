import Conjectures.Bsd.ClosureDotPort02.NSAFixedSaturation
import Conjectures.Bsd.ClosureDotPort02.NSASupportedField

/- [NEED-PC1] The actual fixed-carrier saturation applied to the ordered
   interval family used in NSA/Slow upper_seq_tiny, OpenAI/math revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, blob
   b54682222d0b7bcf8d172f43ed1fcccbf7eb9db7.
   SPDX-License-Identifier: Apache-2.0 -/
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter ShelfModel GermKit Transfer
universe u

section OrderedField
variable {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

def absBandPred (c d : Hy α) : Hy (α → Prop) :=
  Lift.map₂ (fun s t z => s ≤ z ∧ -t < z ∧ z < t) c d

theorem fixedHolds_absBand (c d b : Hy α) :
    FixedHolds (absBandPred c d) b ↔ c ≤ b ∧ |b| < d := by
  obtain ⟨j, a, q, hc, hd⟩ := pair_rep_hy c d
  obtain ⟨k, x, hb⟩ := exists_rep_hy b
  let r : Reidx j := Reidx.grow (Stage.le_joint_left j k)
  let s : Reidx k := Reidx.grow (Stage.le_joint_right j k)
  have hc' := hc.reidx r
  have hd' := hd.reidx r
  have hb' : Rep r.stage b (fun i => x (s i)) := hb.reidx s
  have hP : Rep r.stage (absBandPred c d)
      (fun i z => a (r i) ≤ z ∧ -q (r i) < z ∧ z < q (r i)) :=
    Lift.rep_map₂ (fun s t z => s ≤ z ∧ -t < z ∧ z < t) hc' hd'
  calc
    FixedHolds (absBandPred c d) b ↔
        ∀ᶠ i in base r.stage,
          a (r i) ≤ x (s i) ∧ -q (r i) < x (s i) ∧ x (s i) < q (r i) :=
      fixedHolds_rep hP hb'
    _ ↔ c ≤ b ∧ -d < b ∧ b < d := by
      rw [eventually_and, eventually_and]
      exact and_congr (Rep.field_le hc' hb').symm
        (and_congr (Rep.field_lt (Rep.field_neg hd') hb').symm
          (Rep.field_lt hb' hd').symm)
    _ ↔ c ≤ b ∧ |b| < d := and_congr Iff.rfl abs_lt.symm

theorem saturation_absBand (c d : ℕ → Hy α)
    (h : ∀ n, ∃ b : Hy α, ∀ m ≤ n, c m ≤ b ∧ |b| < d m) :
    ∃ b : Hy α, ∀ m, c m ≤ b ∧ |b| < d m := by
  obtain ⟨b, hb⟩ := saturation_fixed (fun m => absBandPred (c m) (d m)) (by
    intro n
    obtain ⟨x, hx⟩ := h n
    exact ⟨x, fun m hm => (fixedHolds_absBand _ _ _).mpr (hx m hm)⟩)
  exact ⟨b, fun m => (fixedHolds_absBand _ _ _).mp (hb m)⟩

end OrderedField
end OAI.NumberTheory.RankCircuits.NSA
