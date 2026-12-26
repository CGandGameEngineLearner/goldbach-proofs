import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeTriangleCorrelation : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → ∀ i, (e i * f i + f i * g i + g i * e i = -1 ∨ e i * f i + f i * g i + g i * e i = 0 ∨ e i * f i + f i * g i + g i * e i = 1 ∨ e i * f i + f i * g i + g i * e i = 3) ∧ (e i + f i + g i) ^ 2 = |e i| + |f i| + |g i| + 2 * (e i * f i + f i * g i + g i * e i) ∧ |e i * f i + f i * g i + g i * e i| ≤ |e i| + |f i| + |g i| ∧ -1 ≤ e i * f i + f i * g i + g i * e i) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → (∑ i, (e i * f i + f i * g i + g i * e i)) = (∑ i, e i * f i) + (∑ i, f i * g i) + ∑ i, g i * e i ∧ (∑ i, (e i + f i + g i) ^ 2) = (∑ i, |e i|) + (∑ i, |f i|) + (∑ i, |g i|) + 2 * ∑ i, (e i * f i + f i * g i + g i * e i) ∧ |∑ i, (e i * f i + f i * g i + g i * e i)| ≤ (∑ i, |e i|) + (∑ i, |f i|) + ∑ i, |g i|) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → (∃ k : ℤ, (∑ i, (e i + f i + g i) ^ 2) = (∑ i, |e i|) + (∑ i, |f i|) + (∑ i, |g i|) + 2 * k) ∧ (∑ i, (e i + f i + g i) ^ 2) ≤ 9 * (u.d : ℤ) ∧ -(u.d : ℤ) ≤ ∑ i, (e i * f i + f i * g i + g i * e i) ∧ (∑ i, (e i * f i + f i * g i + g i * e i)) ≤ 3 * (u.d : ℤ))) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have hsqabs : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → (∑ i, (e i) ^ 2) = ∑ i, |e i| := by
    intro u e he
    apply Finset.sum_congr rfl
    intro i _
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
  have hdle : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → (∑ i, |e i|) ≤ (u.d : ℤ) := by
    intro u e he
    obtain ⟨-, h, -, -⟩ := Conjectures.Bsd.ShaAvArenaEdgeSum.1 he
    exact h
  have hpoint : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e f g : Fin u.d → ℤ}, IsEdgeV e → IsEdgeV f → IsEdgeV g → ∀ i,
      (e i * f i + f i * g i + g i * e i = -1 ∨
       e i * f i + f i * g i + g i * e i = 0 ∨
       e i * f i + f i * g i + g i * e i = 1 ∨
       e i * f i + f i * g i + g i * e i = 3) ∧
      (e i + f i + g i) ^ 2 = |e i| + |f i| + |g i| +
        2 * (e i * f i + f i * g i + g i * e i) ∧
      |e i * f i + f i * g i + g i * e i| ≤ |e i| + |f i| + |g i| ∧
      -1 ≤ e i * f i + f i * g i + g i * e i := by
    intro u e f g he hf hg i
    rcases hcoord he i with h | h | h <;>
      rcases hcoord hf i with h' | h' | h' <;>
      rcases hcoord hg i with h'' | h'' | h'' <;>
      rw [h, h', h''] <;> decide
  have hsumid : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e f g : Fin u.d → ℤ}, IsEdgeV e → IsEdgeV f → IsEdgeV g →
      (∑ i, (e i + f i + g i) ^ 2) = (∑ i, |e i|) + (∑ i, |f i|) +
      (∑ i, |g i|) + 2 * ∑ i, (e i * f i + f i * g i + g i * e i) := by
    intro u e f g he hf hg
    have h : (∑ i, (e i + f i + g i) ^ 2) =
        ∑ i, (|e i| + |f i| + |g i| +
        2 * (e i * f i + f i * g i + g i * e i)) :=
      Finset.sum_congr rfl (fun i _ => (hpoint he hf hg i).2.1)
    rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨fun he hf hg i => hpoint he hf hg i, ?_, ?_⟩
  · intro u e f g he hf hg
    have hsplit : (∑ i, (e i * f i + f i * g i + g i * e i)) =
        (∑ i, e i * f i) + (∑ i, f i * g i) + ∑ i, g i * e i := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have habs : |∑ i, (e i * f i + f i * g i + g i * e i)| ≤
        (∑ i, |e i|) + (∑ i, |f i|) + ∑ i, |g i| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h := Finset.sum_le_sum (s := Finset.univ)
        (f := fun i => |e i * f i + f i * g i + g i * e i|)
        (g := fun i => |e i| + |f i| + |g i|)
        (fun i _ => (hpoint he hf hg i).2.2.1)
      rwa [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
    exact ⟨hsplit, hsumid he hf hg, habs⟩
  · intro u e f g he hf hg
    have h9 : (∑ i, (e i + f i + g i) ^ 2) ≤ 9 * (u.d : ℤ) := by
      have h := Finset.sum_le_sum (s := Finset.univ)
        (f := fun i => (e i + f i + g i) ^ 2) (g := fun _ => (9 : ℤ))
        (fun i _ => by
          rcases hcoord he i with hh | hh | hh <;>
            rcases hcoord hf i with hh' | hh' | hh' <;>
            rcases hcoord hg i with hh'' | hh'' | hh'' <;>
            rw [hh, hh', hh''] <;> decide)
      have hconst : (∑ _i : Fin u.d, (9 : ℤ)) = 9 * (u.d : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [nsmul_eq_mul]
        ring
      rwa [hconst] at h
    have hlow : -(u.d : ℤ) ≤
        ∑ i, (e i * f i + f i * g i + g i * e i) := by
      have h := Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ => (-1 : ℤ))
        (g := fun i => e i * f i + f i * g i + g i * e i)
        (fun i _ => (hpoint he hf hg i).2.2.2)
      have hconst : (∑ _i : Fin u.d, (-1 : ℤ)) = -(u.d : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [nsmul_eq_mul]
      rwa [hconst] at h
    have hhigh : (∑ i, (e i * f i + f i * g i + g i * e i)) ≤
        3 * (u.d : ℤ) := by
      have habs : |∑ i, (e i * f i + f i * g i + g i * e i)| ≤
          (∑ i, |e i|) + (∑ i, |f i|) + ∑ i, |g i| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have h := Finset.sum_le_sum (s := Finset.univ)
          (f := fun i => |e i * f i + f i * g i + g i * e i|)
          (g := fun i => |e i| + |f i| + |g i|)
          (fun i _ => (hpoint he hf hg i).2.2.1)
        rwa [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
      have hle := le_trans (le_abs_self _) habs
      linarith [hle, hdle he, hdle hf, hdle hg]
    exact ⟨⟨∑ i, (e i * f i + f i * g i + g i * e i), hsumid he hf hg⟩,
      h9, hlow, hhigh⟩
