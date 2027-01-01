import Conjectures.EdgePublic.FerroTrueOrbitDensity.Faces
import Conjectures.EdgePublic.FerroTrueOrbitDensity.CutRatio
import Conjectures.EdgePublic.FerroTrueOrbitDensity.DisjointWords

noncomputable section

namespace FTOD
open Finset Equiv
open scoped Classical

variable {r l : ℕ}

def outsideTip (p : BoxOutside r l × Fin 3) : BoxOutside r l :=
  if h : FSM.tip (p.1.val,p.2) ∈ boxSites r l then p.1 else ⟨_,h⟩

lemma outside_eq (x : BoxOutside r l) (i : Fin 3) (h : (x.val,i) ∉ cutEdges r l) :
    (outsideTip (x,i)).val = FSM.tip (x.val,i) := by
  have hh := cutEdges_outside (x.val,i) h x.property
  simp [outsideTip,hh]

lemma box_count (hr : r ≤ l) (k : ℕ) (σ : Perm (X l)) :
    (∑ x ∈ boxSites r l, if Alive σ x k then (1:ℝ) else 0) =
    localCount l (r+2) k σ := by
  rw [boxSites, sum_image (coord_injective hr).injOn]
  exact Fintype.sum_equiv (sideEquiv r) _ _ fun x => by
    rw [coord_eq_md l]

theorem local_ratio (hr : r ≤ l) (k : ℕ) (β a : ℝ) :
    localMGF l β a (r+2) k =
      FSM.totf (tau l) (β/2) (marked (boxSites r l) a k) /
      FSM.totf (tau l) (β/2) (weight 0) := by
  have he : marked (boxSites r l) a k =
      fun σ => weight 0 σ * Real.exp (a * localCount l (r+2) k σ) := by
    funext σ
    unfold marked
    rw [box_count hr]
  rw [he]
  rfl

theorem global_ratio (r k : ℕ) (β a : ℝ) :
    globalMGF r β a k =
      FSM.totf (tau r) (β/2) (marked univ a k) /
      FSM.totf (tau r) (β/2) (weight 0) := rfl

lemma cost_cap (r l k : ℕ) {β a : ℝ} (hb : 0 < β) (ha : 0 < a) :
    β / 2 * (price a k + 2) * (cutEdges r l).card ≤
      (β / 2 * (price a k + 2) * 6) * side (r+2)^2 := by
  rw [mul_assoc (β / 2 * (price a k + 2))]
  have hp : 0 < price a k := by linarith [price_ge ha.le k]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hx : side (r+2) = ((r+3:ℕ):ℝ) := by unfold side; push_cast; ring
  rw [hx]
  exact_mod_cast cutEdges_card r l

end FTOD

end

noncomputable section

namespace FTOD
open Equiv Finset Filter
open scoped Classical

variable {r l : ℕ} {a β : ℝ}

def patched (hr : r ≤ l) : X l × Fin 3 → Perm (X l) :=
  seam (boxSplit hr) FSM.tip outsideTip

lemma patched_agrees (hr : r ≤ l) : ∀ i ∉ cutEdges r l, tau l i = patched hr i := by
  rintro ⟨y,i⟩
  obtain ⟨x,rfl⟩ := (boxSplit hr).surjective y
  rcases x with x | x
  · intro he
    have hh := cutEdges_inside x i (l := l) he
    unfold patched tau FSM.tau
    rw [seam_left, boxSplit_inl, boxSplit_inl, hh]
  · intro he
    have hh := outside_eq x i he
    unfold patched tau FSM.tau
    rw [seam_right, boxSplit_inr, boxSplit_inr, hh]

lemma patched_ratio (hr : r ≤ l) (k : ℕ) (a : ℝ) (hb : 0 < β) :
    FSM.totf (patched hr) (β/2) (marked (boxSites r l) a k) /
      FSM.totf (patched hr) (β/2) (weight 0) = globalMGF r β a k := by
  rw [global_ratio]
  exact split_ratio (boxSplit hr) (tau r)
    (fun p : BoxOutside r l × Fin 3 => swap p.1 (outsideTip p))
    (patched hr) (seam_letters (boxSplit hr) FSM.tip outsideTip) (β/2) (by positivity) a k

lemma globalMGF_nonneg (r k : ℕ) (hb : 0 < β) (a : ℝ) :
    0 ≤ globalMGF r β a k := by
  unfold globalMGF
  rw [av_eq]
  exact sum_nonneg fun σ _ => mul_nonneg (mass_nonneg r hb σ) (Real.exp_pos _).le

theorem cut_window (hr : r ≤ l) (hb : 0 < β) (ha : 0 < a) (k : ℕ) :
    localMGF l β a (r+2) k ≤
      Real.exp (β / 2 * (price a k + 2) * 6 * side (r+2)^2) * globalMGF r β a k := by
  have hh := cut_ratio (tau l) (patched hr) (cutEdges r l) (patched_agrees hr)
    (fun i _ => ⟨i.1,FSM.tip i,rfl⟩)
    (fun i _ => seam_swap (boxSplit hr) FSM.tip outsideTip i)
    (boxSites r l) ha (show 0 ≤ β/2 by positivity) k
  rw [patched_ratio hr k a hb, ← local_ratio hr] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (cost_cap r l k hb ha))
    (globalMGF_nonneg r k hb a))

theorem cut_comparison (hb : 0 < β) : CutComparison β := by
  intro k a ha
  refine ⟨β / 2 * (price a k + 2) * 6,?_⟩
  filter_upwards [eventually_ge_atTop 2] with R hR
  filter_upwards [eventually_ge_atTop (R-2)] with l hl
  simpa only [Nat.sub_add_cancel hR] using cut_window hl hb ha k

end FTOD

end
