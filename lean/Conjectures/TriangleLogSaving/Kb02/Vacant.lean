import Conjectures.TriangleLogSaving.Kb02.Bits
/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's Jr06 in goldbach-proofs. The design, supports
and group labelling here pertain to the modified supports of Kb02. -/
namespace Extra
open Finset
open JRSeven (D)
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma vacancy : ∀ p q : Fin 38, ∃ a b : Fin 35, a ≠ b ∧
    rb a &&& (rb (block p) ||| rb (block q)) = 0 ∧ rb b &&& (rb (block p) ||| rb (block q)) = 0 := by decide +kernel

lemma away {p q : ℕ} (hp : p < 38) (hq : q < 38) (e : ℕ) :
    ∃ i ∈ I, i ≠ e ∧ Disjoint (R i) (R (block p) ∪ R (block q)) := by
  obtain ⟨a,b,ne,ha,hb⟩ := vacancy ⟨p,hp⟩ ⟨q,hq⟩
  have finish (i : Fin 35) (h : rb i &&& (rb (block p) ||| rb (block q)) = 0) (he : i.val ≠ e) :
      ∃ i ∈ I, i ≠ e ∧ Disjoint (R i) (R (block p) ∪ R (block q)) := by
    refine ⟨i.val,mem_range.mpr (by omega),he,disjoint_left.mpr ?_⟩
    intro x hi hx
    have hm : (rb i &&& (rb (block p) ||| rb (block q))).testBit x = true := by
      rw [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
        bit (i:=i.val) (mem_range.mpr (by omega)),bit (bin hp),
        bit (bin hq)]
      exact ⟨hi,mem_union.mp hx⟩
    simp [h] at hm
  by_cases h : a.val = e
  · exact finish b hb (fun eq => ne (Fin.ext (h.trans eq.symm)))
  exact finish a ha h


noncomputable section
variable {e p q : ℕ} {m d : ℕ → ℝ}
set_option maxRecDepth 4096 in
lemma total_zero (h : Scene e m d) (hp : p < 38) (hq : q < 38)
    (hs : live m ⊆ R (block p) ∪ R (block q)) : (∑ x ∈ D, d x) = 0 := by
  obtain ⟨r,hr,hne,hd⟩ := away hp hq e
  have dz : ∑ x ∈ R r,d x = 0 := by
    refine sum_eq_zero (fun x hx => by_contra fun hn => ?_)
    exact disjoint_left.mp hd hx (hs (h.incl (mem_filter.mpr ⟨inside r hx,hn⟩)))
  have mz : ∑ x ∈ R r,m x = 0 := by
    refine sum_eq_zero (fun x hx => le_antisymm (le_of_not_gt fun hn => ?_) (h.nn x (inside r hx)))
    exact disjoint_left.mp hd hx (hs (mem_filter.mpr ⟨inside r hx,hn⟩))
  by_contra hn
  have hh := h.bal r (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hr⟩,by simpa [score,dz] using hn⟩)
  rw [Half,mz,mul_zero] at hh
  exact (mass_pos h).ne hh

end
end Extra
