import Mathlib
import Conjectures.Bsd.ClosureUpperWaveCV1

namespace Conjectures.Bsd.UpperWcBurkeStripFlowAux

open scoped Classical
open Conjectures.Bsd.UpperWaveCV1.Burke Finset

section Stab

variable {I : Type} [Fintype I] {A : I → ℝ}

theorem stable_id (A : I → ℝ) : Stable A id :=
  ⟨Function.bijective_id, fun _ => rfl⟩

theorem stable_comp {f g : State I → State I} (hf : Stable A f) (hg : Stable A g) :
    Stable A (f ∘ g) :=
  ⟨hf.1.comp hg.1, fun _ => (hf.2 _).trans (hg.2 _)⟩

theorem stable_turn {i j k : I} (h : ratio (A k) = ratio (A i) * ratio (A j))
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) : Stable A (turn i j k) := by
  constructor
  · apply Function.Involutive.bijective
    intro z
    ext t
    simp only [turn, b.symm, c.symm]
    by_cases e : t = i
    · rw [e]; simp; omega
    by_cases e' : t = j
    · rw [e']; simp; omega
    simp [e, e']
    split <;> subst_vars <;> omega
  intro z
  simp only [iidWeight, geomWeight, prod_mul_distrib]
  congr 1
  let s : Finset I := {i, j, k}
  rw [← prod_mul_prod_compl s, ← prod_mul_prod_compl s (fun t => ratio (A t) ^ z t)]
  congr 1
  · simp only [s, prod_insert (show i ∉ ({j, k} : Finset I) by simp [a, b]),
      prod_insert (show j ∉ ({k} : Finset I) by simp [c]), prod_singleton, h, mul_pow]
    have ei : turn i j k z i + turn i j k z k = z i + z k := by
      simp [turn, b.symm, c.symm]; omega
    have ej : turn i j k z j + turn i j k z k = z j + z k := by
      simp [turn, b.symm, c.symm]; omega
    calc
      _ = ratio (A i) ^ (turn i j k z i + turn i j k z k) *
          ratio (A j) ^ (turn i j k z j + turn i j k z k) := by ring
      _ = _ := by rw [ei, ej]; ring
  · refine prod_congr rfl fun t ht => ?_
    simp [s] at ht
    simp [turn, ht]

end Stab

section Run

variable {I X : Type} {m : ℕ}

theorem run_zero (f : Fin m → X → X) (x : X) : run f x 0 = x := by
  simp [run]

theorem run_succ (f : Fin m → X → X) (x : X) (k : Fin m) :
    run f x k.succ = f k (run f x k.castSucc) := by simp [run]

theorem stable_run [Fintype I] {A : I → ℝ} {f : Fin m → State I → State I}
    (h : ∀ k, Stable A (f k)) (i : Fin (m + 1)) :
    Stable A (fun z => run f z i) := by
  induction i using Fin.induction with
  | zero =>
    have e : (fun z => run f z 0) = id := funext fun z => run_zero f z
    rw [e]; exact stable_id _
  | succ k ih =>
    simp_rw [run_succ]
    exact stable_comp (h k) ih

variable {f : Fin m → State I → State I} {i : I}

theorem run_same (z : State I) {a b : Fin (m + 1)} (le : a ≤ b)
    (keep : ∀ k : Fin m, a ≤ k.castSucc → k.succ ≤ b → ∀ z : State I, f k z i = z i) :
    run f z b i = run f z a i := by
  induction b using Fin.induction with
  | zero => rw [le.antisymm (Fin.zero_le _)]
  | succ k ih =>
    rcases le.eq_or_lt with rfl | h
    · rfl
    have le' : a ≤ k.castSucc := Nat.lt_succ_iff.mp h
    rw [run_succ, keep k le' le_rfl]
    exact ih le' fun j a b => keep j a (b.trans (Nat.le_succ _))

theorem run_before (z : State I) (k : Fin m)
    (keep : ∀ j, k ≠ j → ∀ z : State I, f j z i = z i) :
    run f z k.castSucc i = z i :=
  run_same z (Fin.zero_le _) (fun j _ h => keep j (show j < k from h).ne')

theorem run_after (z : State I) (k : Fin m)
    (keep : ∀ j, k ≠ j → ∀ z : State I, f j z i = z i) :
    run f z (Fin.last m) i = run f z k.succ i :=
  run_same z (Fin.le_last _) (fun j h _ => keep j (show k < j from h).ne)

theorem run_fixed (z : State I) (keep : ∀ j z, f j z i = z i) (k : Fin (m + 1)) :
    run f z k i = z i :=
  run_same z (Fin.zero_le _) (fun j _ _ => keep j)

theorem tel (F : Fin (m + 1) → ℤ) (d : Fin m → ℤ)
    (h : ∀ k : Fin m, F k.succ = F k.castSucc + d k) :
    F (Fin.last m) = F 0 + ∑ k, d k := by
  have e := (Fin.sum_univ_castSucc F).symm.trans (Fin.sum_univ_succ F)
  simp_rw [h, Finset.sum_add_distrib] at e
  omega

end Run

section StripSec

variable {I : Type} {l m : ℕ} (s : Strip I l m) (d : Side)

theorem st_stable [Fintype I] {A : I → ℝ}
    (cond : ∀ (i : Fin l) (k : Fin m), match d with
      | .rain => ratio (A (s.h k)) = ratio (A (s.v i)) * ratio (A (s.bulk i k))
      | .drain => ratio (A (s.bulk i k)) = ratio (A (s.v i)) * ratio (A (s.h k))) :
    Stable A (s.flow d) := by
  refine stable_run (f := s.col d) (fun k => stable_run ?_ _) _
  intro i
  cases d
  · exact stable_turn (cond i k) (s.bv _ _ _).symm (s.vh _ _) (s.bh _ _ _)
  · exact stable_turn (cond i k) (s.vh _ _) (s.bv _ _ _).symm (s.bh _ _ _).symm

theorem st_fixed (k : Fin m) (i : Fin l) (z : State I) {a : I} (v : a ≠ s.v i)
    (h : a ≠ s.h k) (b : a ≠ s.bulk i k) : s.step d k i z a = z a := by
  cases d <;> simp [Strip.step, turn, v, h, b]

theorem st_top (k : Fin m) (z : State I) : s.scan d z k 0 (s.h k) = z (s.h k) :=
  run_before _ _ (fun _ e _ => run_fixed _ (fun _ _ =>
    st_fixed s d _ _ _ (s.vh _ _).symm (s.ih.ne e) (s.bh _ _ _).symm) _)

theorem st_cell (k : Fin m) (i : Fin l) (z : State I) :
    s.scan d z k i.castSucc (s.bulk i k) = z (s.bulk i k) := by
  rw [Strip.scan, run_before]
  · exact run_before _ _ (fun _ e _ => run_fixed _ (fun _ _ =>
      st_fixed s d _ _ _ (s.bv _ _ _) (s.bh _ _ _) (fun p => e (s.ib p).2)) _)
  · exact fun _ e _ => st_fixed s d _ _ _ (s.bv _ _ _) (s.bh _ _ _) (fun p => e (s.ib p).1)

theorem st_left (k : Fin m) (i : Fin l) (z : State I) :
    s.scan d z k i.castSucc (s.v i) = s.grid d z k.castSucc (s.v i) :=
  run_before _ _ (fun _ e _ => st_fixed s d _ _ _ (s.iv.ne e) (s.vh _ _) (s.bv _ _ _).symm)

theorem st_right (k : Fin m) (i : Fin l) (z : State I) :
    s.scan d z k i.succ (s.v i) = s.grid d z k.succ (s.v i) := by
  rw [Strip.grid, run_succ]
  symm
  exact run_after _ _ (fun _ e _ => st_fixed s d _ _ _ (s.iv.ne e) (s.vh _ _) (s.bv _ _ _).symm)

theorem st_flux (k : Fin m) (i : Fin l) (z : State I) :
    Strip.delta d (s.scan d z k i.succ (s.h k)) =
      Strip.delta d (s.scan d z k i.castSucc (s.h k)) +
      s.grid d z k.castSucc (s.v i) - s.grid d z k.succ (s.v i) := by
  rw [← st_left, ← st_right]
  unfold Strip.scan
  rw [run_succ]
  cases d
  · simp [Strip.step, turn, Strip.delta, (s.vh i k).symm, (s.bh i k k).symm]
    omega
  · simp [Strip.step, turn, Strip.delta]
    omega

theorem level_succ (p : ℤ) (z : State I) (j : Fin (m + 1)) (i : Fin l) :
    s.level d p z j i.succ = s.level d p z j i.castSucc - s.grid d z j (s.v i) := by
  unfold Strip.level
  rw [run_succ]

theorem level_top (p : ℤ) (z : State I) (j : Fin m) :
    s.level d p z j.succ 0 = s.level d p z j.castSucc 0 + Strip.delta d (z (s.h j)) := by
  unfold Strip.level
  rw [run_zero, run_zero, run_succ]

theorem level_next (k : Fin m) (p : ℤ) (z : State I) (r : Fin (l + 1)) :
    s.level d p z k.succ r = s.level d p z k.castSucc r +
      Strip.delta d (s.scan d z k r (s.h k)) := by
  induction r using Fin.induction with
  | zero => rw [level_top, st_top]
  | succ i ih => rw [level_succ, level_succ, ih, st_flux]; omega

theorem st_rain (k : Fin m) (i : Fin l) (p : ℤ) (z : State I) :
    s.level .rain p z k.succ i.succ =
      min (s.level .rain p z k.castSucc i.castSucc)
        (s.level .rain p z k.castSucc i.succ + z (s.bulk i k)) := by
  rw [level_next, level_succ, ← st_left]
  have hit : s.scan .rain z k i.succ (s.h k) =
      min (s.scan .rain z k i.castSucc (s.v i)) (z (s.bulk i k)) := by
    rw [← st_cell s .rain k i z]
    unfold Strip.scan
    rw [run_succ]
    simp [Strip.step, turn, (s.vh i k).symm, (s.bh i k k).symm]
  rw [hit]
  simp only [Strip.delta]; omega

theorem st_drain (k : Fin m) (i : Fin l) (p : ℤ) (z : State I) :
    s.level .drain p z k.succ i.succ =
      min (s.level .drain p z k.succ i.castSucc)
        (s.level .drain p z k.castSucc i.succ) - z (s.bulk i k) := by
  have hit : s.scan .drain z k i.succ (s.h k) =
      s.scan .drain z k i.castSucc (s.h k) -
        min (s.scan .drain z k i.castSucc (s.v i))
          (s.scan .drain z k i.castSucc (s.h k)) + z (s.bulk i k) := by
    rw [← st_cell s .drain k i z]
    unfold Strip.scan
    rw [run_succ]; simp [Strip.step, turn]
  rw [level_next, level_next, level_succ, ← st_left, hit]
  simp only [Strip.delta]; omega

theorem last_top (p : ℤ) (z : State I) :
    s.level d p z (Fin.last m) 0 = p + ∑ k, Strip.delta d (z (s.h k)) := by
  have e := tel (fun k => s.level d p z k 0) _ (level_top s d p z)
  rw [e]
  congr 1

theorem last_base (p : ℤ) (z : State I) :
    s.level d p z (Fin.last m) (Fin.last l) =
      s.level d p z (Fin.last m) 0 - ∑ i, (s.flow d z (s.v i) : ℤ) := by
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact tel _ _ (fun i => (level_succ s d p z _ i).trans (sub_eq_add_neg ..))

end StripSec

end Conjectures.Bsd.UpperWcBurkeStripFlowAux

open Conjectures.Bsd.UpperWcBurkeStripFlowAux in
theorem Conjectures.Bsd.UpperWcBurkeStripFlow : (Conjectures.Bsd.UpperWaveCV1.Burke.WaveCBurkeStripFlow) := by
  intro I _ l m s d A
  exact ⟨fun cond => st_stable s d cond,
    fun k i z => st_flux s d k i z,
    fun k i p z => st_rain s k i p z,
    fun k i p z => st_drain s k i p z,
    fun p z => last_top s d p z,
    fun p z => last_base s d p z⟩
