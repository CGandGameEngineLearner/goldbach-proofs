import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeSupport : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) = ∑ i, |e i| ∧ 1 ≤ ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) ∧ ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) ≤ (u.d : ℤ) ∧ (∑ i, (e i) ^ 2) = ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ((Finset.univ.filter (fun i => e i = 0)).card : ℤ) + ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) = (u.d : ℤ) ∧ ((Finset.univ.filter (fun i => e i = 0)).card : ℤ) = (u.d : ℤ) - ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) ∧ ((Finset.univ.filter (fun i => (-e) i ≠ 0)).card : ℤ) = ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) ∧ ((Finset.univ.filter (fun i => (e + e) i ≠ 0)).card : ℤ) = ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → ((Finset.univ.filter (fun i => e i ≠ 0 ∧ f i ≠ 0)).card : ℤ) = ∑ i, |e i * f i| ∧ ((Finset.univ.filter (fun i => e i ≠ 0 ∧ f i ≠ 0)).card : ℤ) ≤ ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) ∧ ((Finset.univ.filter (fun i => e i ≠ 0 ∧ f i ≠ 0)).card : ℤ) ≤ ((Finset.univ.filter (fun i => f i ≠ 0)).card : ℤ) ∧ ((Finset.univ.filter (fun i => e i ≠ 0 ∨ f i ≠ 0)).card : ℤ) + ((Finset.univ.filter (fun i => e i ≠ 0 ∧ f i ≠ 0)).card : ℤ) = ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) + ((Finset.univ.filter (fun i => f i ≠ 0)).card : ℤ))) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have hcard : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e →
      ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) = ∑ i, |e i| := by
    intro u e he
    have h : (∑ i, |e i|) =
        ∑ i, (if e i ≠ 0 then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord he i with hh | hh | hh <;> rw [hh] <;> norm_num
    rw [h, Finset.sum_boole]
  refine ⟨?_, ?_, ?_⟩
  · intro u e he
    obtain ⟨h1, h2, -, -⟩ := Conjectures.Bsd.ShaAvArenaEdgeSum.1 he
    have hsq : (∑ i, (e i) ^ 2) = ∑ i, |e i| := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord he i with hh | hh | hh <;> rw [hh] <;> norm_num
    exact ⟨hcard he, by rw [hcard he]; exact h1,
      by rw [hcard he]; exact h2, by rw [hsq, hcard he]⟩
  · intro u e he
    have hzero : ((Finset.univ.filter (fun i => e i = 0)).card : ℤ) =
        ∑ i, (if e i = 0 then (1 : ℤ) else 0) := by
      rw [Finset.sum_boole]
    have hsum : ((Finset.univ.filter (fun i => e i = 0)).card : ℤ) +
        ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) =
        (u.d : ℤ) := by
      rw [hzero, hcard he, ← Finset.sum_add_distrib]
      have h : (∑ i, ((if e i = 0 then (1 : ℤ) else 0) + |e i|)) =
          ∑ _i : Fin u.d, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hcoord he i with hh | hh | hh <;> rw [hh] <;> norm_num
      rw [h]
      simp
    have hneg : ((Finset.univ.filter (fun i => (-e) i ≠ 0)).card : ℤ) =
        ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) := by
      congr 1
      congr 1
      ext i
      simp
    have hdouble : ((Finset.univ.filter
        (fun i => (e + e) i ≠ 0)).card : ℤ) =
        ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) := by
      congr 1
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
      constructor
      · intro h hh
        apply h
        rw [hh]
        norm_num
      · intro h hh
        apply h
        omega
    exact ⟨hsum, by linarith [hsum], hneg, hdouble⟩
  · intro u e f he hf
    have hboth : ((Finset.univ.filter
        (fun i => e i ≠ 0 ∧ f i ≠ 0)).card : ℤ) =
        ∑ i, |e i * f i| := by
      have h : (∑ i, |e i * f i|) =
          ∑ i, (if e i ≠ 0 ∧ f i ≠ 0 then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hcoord he i with hh | hh | hh <;>
          rcases hcoord hf i with hh' | hh' | hh' <;>
          rw [hh, hh'] <;> norm_num
      rw [h, Finset.sum_boole]
    have hle_e : ((Finset.univ.filter
        (fun i => e i ≠ 0 ∧ f i ≠ 0)).card : ℤ) ≤
        ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) := by
      apply Int.ofNat_le.mpr
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
    have hle_f : ((Finset.univ.filter
        (fun i => e i ≠ 0 ∧ f i ≠ 0)).card : ℤ) ≤
        ((Finset.univ.filter (fun i => f i ≠ 0)).card : ℤ) := by
      apply Int.ofNat_le.mpr
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    have hunion : ((Finset.univ.filter
        (fun i => e i ≠ 0 ∨ f i ≠ 0)).card : ℤ) +
        ((Finset.univ.filter (fun i => e i ≠ 0 ∧ f i ≠ 0)).card : ℤ) =
        ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) +
        ((Finset.univ.filter (fun i => f i ≠ 0)).card : ℤ) := by
      have h1 : Finset.univ.filter (fun i => e i ≠ 0 ∨ f i ≠ 0) =
          (Finset.univ.filter (fun i => e i ≠ 0)) ∪
          (Finset.univ.filter (fun i => f i ≠ 0)) := by
        ext i
        simp [or_and_right]
      have h2 : Finset.univ.filter (fun i => e i ≠ 0 ∧ f i ≠ 0) =
          (Finset.univ.filter (fun i => e i ≠ 0)) ∩
          (Finset.univ.filter (fun i => f i ≠ 0)) := by
        ext i
        simp [and_and_and_comm]
      rw [h1, h2]
      have h := Finset.card_union_add_card_inter
        (Finset.univ.filter (fun i => e i ≠ 0))
        (Finset.univ.filter (fun i => f i ≠ 0))
      have h' : ((Finset.univ.filter (fun i => e i ≠ 0) ∪
            Finset.univ.filter (fun i => f i ≠ 0)).card : ℤ) +
          ((Finset.univ.filter (fun i => e i ≠ 0) ∩
            Finset.univ.filter (fun i => f i ≠ 0)).card : ℤ) =
          ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) +
          ((Finset.univ.filter (fun i => f i ≠ 0)).card : ℤ) := by
        exact_mod_cast h
      exact h'
    exact ⟨hboth, hle_e, hle_f, hunion⟩
