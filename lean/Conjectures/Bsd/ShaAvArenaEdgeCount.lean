import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeCount : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) - ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) = (∑ i, e i)) ∧ (((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) + ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) = (∑ i, |e i|)) ∧ (Finset.univ.filter (fun i => 0 < e i)).card + (Finset.univ.filter (fun i => e i < 0)).card + (Finset.univ.filter (fun i => e i = 0)).card = u.d) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∑ i, e i) % 2 = (∑ i, |e i|) % 2 ∧ (∑ i, |(e + e) i|) = 2 * (∑ i, |e i|) ∧ ∀ i, (e + e) i = -2 ∨ (e + e) i = 0 ∨ (e + e) i = 2) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (Finset.univ.filter (fun i => 0 < e i)).card ≤ u.d ∧ (Finset.univ.filter (fun i => e i < 0)).card ≤ u.d ∧ 1 ≤ (Finset.univ.filter (fun i => 0 < e i)).card + (Finset.univ.filter (fun i => e i < 0)).card)) := by
  classical
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have hcounts : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e →
      (((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) -
        ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) = (∑ i, e i)) ∧
      (((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) +
        ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) =
        (∑ i, |e i|)) ∧
      (Finset.univ.filter (fun i => 0 < e i)).card +
        (Finset.univ.filter (fun i => e i < 0)).card +
        (Finset.univ.filter (fun i => e i = 0)).card = u.d := by
    intro u e he
    have hpos : ((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) =
        ∑ i, (if 0 < e i then (1 : ℤ) else 0) := by
      rw [Finset.sum_boole]
    have hneg : ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) =
        ∑ i, (if e i < 0 then (1 : ℤ) else 0) := by
      rw [Finset.sum_boole]
    have hzero : ((Finset.univ.filter (fun i => e i = 0)).card : ℤ) =
        ∑ i, (if e i = 0 then (1 : ℤ) else 0) := by
      rw [Finset.sum_boole]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpos, hneg, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord he i with h | h | h <;> simp [h]
    · rw [hpos, hneg, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord he i with h | h | h <;> simp [h]
    · have hcast : (((Finset.univ.filter (fun i => 0 < e i)).card +
          (Finset.univ.filter (fun i => e i < 0)).card +
          (Finset.univ.filter (fun i => e i = 0)).card : ℕ) : ℤ) =
          (u.d : ℤ) := by
        push_cast
        rw [hpos, hneg, hzero, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        have h1 : (∑ i : Fin u.d, (1 : ℤ)) = (u.d : ℤ) := by simp
        rw [← h1]
        apply Finset.sum_congr rfl
        intro i _
        rcases hcoord he i with h | h | h <;> simp [h]
      exact_mod_cast hcast
  refine ⟨fun he => hcounts he, ?_, ?_⟩
  · intro u e he
    obtain ⟨h1, h2, -⟩ := hcounts he
    refine ⟨?_, ?_, ?_⟩
    · omega
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.add_apply, ← two_mul, abs_mul]
    · intro i
      rcases hcoord he i with h | h | h <;> simp [Pi.add_apply, h]
  · intro u e he
    obtain ⟨h1, h2, h3⟩ := hcounts he
    have hge := (Conjectures.Bsd.ShaAvArenaEdgeSum.1 he).1
    have hle := (Conjectures.Bsd.ShaAvArenaEdgeSum.1 he).2.1
    have hposle : ((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) ≤
        (u.d : ℤ) := by
      have hnn : (0 : ℤ) ≤
          ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) :=
        Nat.cast_nonneg _
      linarith [h2, hle, hnn]
    have hnegle : ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) ≤
        (u.d : ℤ) := by
      have hnn : (0 : ℤ) ≤
          ((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) :=
        Nat.cast_nonneg _
      linarith [h2, hle, hnn]
    have hone : (1 : ℤ) ≤
        ((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) +
          ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) := by
      linarith [h2, hge]
    refine ⟨by exact_mod_cast hposle, by exact_mod_cast hnegle, ?_⟩
    have hcast : ((1 : ℕ) : ℤ) ≤
        (((Finset.univ.filter (fun i => 0 < e i)).card +
          (Finset.univ.filter (fun i => e i < 0)).card : ℕ) : ℤ) := by
      push_cast
      linarith [hone]
    exact_mod_cast hcast
