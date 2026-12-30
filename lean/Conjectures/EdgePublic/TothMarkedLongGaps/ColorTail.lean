import Conjectures.EdgePublic.TothMarkedLongGaps.BucketOrbit
import Conjectures.EdgePublic.TothMarkedLongGaps.ColorPD
import Conjectures.EdgePublic.TothMarkedLongGaps.ColorCard
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section
variable {m : ℕ}
variable {ι : Type} [Fintype ι]

lemma bucket_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (c : ι → Fin (m+1)) (j : Fin (m+1)) :
    bucket w c j ≤ ∑ i, w i :=
  sum_le_sum (fun i _ => by split <;> simp [hw])

lemma bucket_unit {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    (c : ι → Fin (m+1)) (j : Fin (m+1)) : bucket w c j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun i _ => by split <;> simp [hw], (bucket_le hw c j).trans hw1⟩

lemma tail_sq (w : ι → ℝ) (c : ι → Fin (m+1)) :
    ∑ i, w (tailEq c i).val ^ 2 ≤ ∑ i, w i ^ 2 :=
  (tailSum c (fun i => w i ^ 2)).le.trans (bucket_le (fun i => sq_nonneg (w i)) c (Fin.last m))

lemma tail_ratio (w : ι → ℝ) (c : ι → Fin (m+1)) :
    bucket w c (Fin.last m) / Real.sqrt (N c : ℝ) ≤ Real.sqrt (∑ i, w i^2) := by
  rcases (N c).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact Real.sqrt_nonneg _
  have hp : 0 < (N c : ℝ) := Nat.cast_pos.mpr h
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hp), mul_comm, ← Real.sqrt_mul hp.le, ← tailSum c w]
  apply Real.le_sqrt_of_sq_le
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin (N c) => (1:ℝ))
    (fun i => w (tailEq c i).val)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (tail_sq w c) hp.le)

lemma tail_empty (w : ι → ℝ) (c : ι → Fin (m+1)) (hz : N c = 0) :
    bucket w c (Fin.last m) = 0 := by
  have : IsEmpty (Fin (N c)) := by rw [hz]; infer_instance
  rw [← tailSum c w, sum_of_isEmpty]

lemma dev_ge (k : ℕ) (ρ : Equiv.Perm (Fin k)) (v : Fin k → ℝ) : 0 ≤ dev k ρ v := by
  unfold dev
  split
  next h =>
    refine le_trans ?_ (le_sup' _ (mem_univ (⟨0,h⟩ : Fin k)))
    exact abs_nonneg _
  exact le_rfl

lemma dev_estimate (w : ι → ℝ) (c : ι → Fin (m+1)) :
    unifK (N c) (fun ρ => dev (N c) ρ (fun a => w (tailEq c a).val)) ≤
      Real.sqrt (∑ i, w i ^ 2) := by
  by_cases h : 1 ≤ N c
  · simp only [dev, dite_eq_left h]
    exact (unifK_max_cycle_dev_le h _).trans (Real.sqrt_le_sqrt (tail_sq w c))
  simp only [dev, dite_eq_right h, unifK_const]
  exact Real.sqrt_nonneg _

lemma unif_diff {k : ℕ} {X Y E : Equiv.Perm (Fin k) → ℝ}
    (h : ∀ ρ, |X ρ - Y ρ| ≤ E ρ) : |unifK k X - unifK k Y| ≤ unifK k E := by
  rw [← unifK_sub]
  refine le_trans (b := unifK k (fun π => |X π - Y π|)) ?_ (unifK_mono h)
  unfold unifK
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(k.factorial:ℝ))]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)

lemma finiteCompare {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    {ε L : ℝ} (hL : 0 ≤ L) (hm : ModTest f ε L)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (c : ι → Fin (m+1)) (x : Equiv.Perm (Fin (N c)) → Fin m → ℝ)
    (y : Equiv.Perm (Fin (N c)) → ℕ → ℝ)
    (hx : ∀ ρ i, x ρ i ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ ρ j, y ρ j ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ ρ i, |x ρ i - bucket w c i.castSucc| ≤ B)
    (hr : ∀ ρ j, |y ρ j - bucket w c (Fin.last m) * ranksK (N c) ρ j| ≤
      R + dev (N c) ρ (fun a => w (tailEq c a).val)) :
    |unifK (N c) (fun ρ => f (x ρ) (y ρ)) -
     unifK (N c) (fun ρ => f (fun i => bucket w c i.castSucc)
       (fun j => bucket w c (Fin.last m) * ranksK (N c) ρ j))| ≤
    ε + L * ((B + R) + Real.sqrt (∑ i, w i ^ 2)) := by
  let v (ρ : Equiv.Perm (Fin (N c))) := dev (N c) ρ (fun a => w (tailEq c a).val)
  refine le_trans (b := unifK (N c) (fun ρ => ε + L*((B + R)+v ρ))) (unif_diff ?_) ?_
  · intro ρ
    have hv : 0 ≤ v ρ := dev_ge _ _ _
    exact hm _ _ _ _ (hx ρ) (fun i => bucket_unit hw hw1 c i.castSucc)
      (hy ρ) (fun j => mul_mem_unit (bucket_unit hw hw1 c _) (rank_unit _ ρ j))
      _ (by positivity) (fun i => (hg ρ i).trans (by linarith))
      (fun j => (hr ρ j).trans (show R + v ρ ≤ _ by linarith))
  rw [unifK_add, unifK_const, unifK_smul, unifK_add, unifK_const]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (dev_estimate w c)) hL)

end
end Mark783
