import Conjectures.TriangleLogSaving.Ob02.Scalar
import Conjectures.TriangleLogSaving.Ob02.Witness
namespace OBTwo
open Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
noncomputable def liftZ (u : ℕ → ℤ) (x : ℕ) : ℝ := u x
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma liftScore {S : Finset ℕ} (hS : S ⊆ D) (u : ℕ → ℤ) :
    lin S (liftZ u) = ↑(score S u) := by
  rw [linear hS]
  simp only [score,liftZ,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_ofNat]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma lifted {S : Finset ℕ} (hS : S ⊆ D) {u v : ℕ → ℤ}
    (h : (score S u)^2 = (score S v)^2) :
    (lin S (liftZ u))^2 = (lin S (liftZ v))^2 := by
  rw [liftScore hS,liftScore hS]
  exact_mod_cast h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma collision : ∃ p, pos p ∧ ¬separates p C ∧ ¬separates p E := by
  have hp : pos (liftZ sigP) := by
    intro x hx
    exact Int.cast_pos.mpr (certPos ⟨x,mem_range.mp hx⟩).1
  have reflP : agree (liftZ sigP) (liftZ sigP) := fun _ _ => rfl
  refine ⟨liftZ sigP,hp,?_,?_⟩
  · intro h
    have hw : pos (liftZ sigW) := fun x hx => Int.cast_pos.mpr (certPos ⟨x,mem_range.mp hx⟩).2.1
    have aw : agree (liftZ sigP) (liftZ sigW) :=
      fun i hi => lifted (subR hi) (certSame ⟨i,mem_range.mp hi⟩).1
    have hx := h _ _ hp hw reflP aw (lifted subC certCuts.1) 40 (by decide +kernel)
    exact certDiff.1 (Int.cast_injective (α := ℝ) hx)
  · intro h
    have hv : pos (liftZ sigV) := fun x hx => Int.cast_pos.mpr (certPos ⟨x,mem_range.mp hx⟩).2.2
    have av : agree (liftZ sigP) (liftZ sigV) :=
      fun i hi => lifted (subR hi) (certSame ⟨i,mem_range.mp hi⟩).2
    have hx := h _ _ hp hv reflP av (lifted subE certCuts.2) 12 (by decide +kernel)
    exact certDiff.2 (Int.cast_injective (α := ℝ) hx)
end OBTwo
