import Conjectures.TriangleLogSaving.Ra01.Contract
import Conjectures.TriangleLogSaving.Ra01.Permanent

/-!
Quadratic estimates in the row imbalance. A separate tangent
point h is allowed for each row. The coefficient of r² is
constant, so that its total depends only on pairs of columns.
-/
namespace RAOne.LB
noncomputable section
open Finset Real

def penalty (z D r h : ℝ) : ℝ :=
  r^2 / z - (1/z - 1/(max z D)) * (2*h*r - h^2)

lemma penalty_bound {z : ℝ} (hz : 0 < z) (D r h : ℝ) :
    r^2 / max z D ≤ penalty z D r h := by
  have h1 := one_div_le_one_div_of_le hz (le_max_left z D)
  have h2 := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (r-h))
  unfold penalty
  rw [div_eq_mul_one_div, div_eq_mul_one_div (r^2) z]
  linarith only [show (0:ℝ) ≤ (1/z - 1/max z D) * (r-h)^2 from h2]

lemma penalty_nonneg {z : ℝ} (hz : 0 < z) (D r h : ℝ) : 0 ≤ penalty z D r h :=
  (div_nonneg (sq_nonneg _) (hz.le.trans (le_max_left _ _))).trans (penalty_bound hz D r h)

lemma cross_bound {z D u : ℝ} (hu : 0 ≤ u) (hz : u < z) (hd : z ≤ D)
    (r h : ℝ) : r^2 / (D-u) ≤ z/(z-u) * penalty z D r h := by
  have hz' := hu.trans_lt hz
  have hd' := hz'.trans_le hd
  have hp := penalty_bound hz' D r h
  rw [max_eq_right hd] at hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (div_nonneg hz'.le (sub_nonneg.mpr hz.le)))
  have hh := sub_pos.mpr (hz.trans_le hd)
  have ht := sub_pos.mpr hz
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg r) (mul_nonneg (sub_nonneg.mpr hd) hu)]

variable {ι : Type} [Fintype ι] {B Q : ι → ι → ℝ} {T : ι → ℝ}

def budget (z a : ℝ) (B Q : ι → ι → ℝ) (h : ι → ℝ) :=
  ∑ i, penalty z (rowsum B i - a) (imbalance Q i) (h i)

theorem Balanced.adjust [Nonempty ι] (sc : Balanced B Q T)
    {z a b u R : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ b) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (dmin : ∀ i, z ≤ rowsum B i - a)
    (form : ∀ x : ι → ℝ, ∑ i, x i = 0 →
      ∑ j, T j * push Q x j ^ 2 ≤ (a+u) * ∑ i, x i ^ 2)
    (spec : ∀ x : ι → ℝ, ∑ i, x i = 0 →
      ∑ j, push Q x j ^ 2 ≤ R * ∑ i, x i ^ 2)
    (h : ι → ℝ)
    (hz : u + lost (clip b T) < z)
    (norm : √R + √((1 - (z-(u + lost (clip b T))) / Fintype.card ι) *
        (z / (z-(u + lost (clip b T))) * budget z a B Q h)) ≤ 1) :
    ∃ W, Witness Q W ∧ price Q W ≤
      b * (z / (z-(u + lost (clip b T))) * budget z a B Q h) := by
  let g := clip b T
  let U := u + lost g
  let t := a+u+lost g
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  have hwin := window_clip hw sc.pos
  have hU : 0 ≤ U := add_nonneg hu (sum_nonneg fun j _ => sub_nonneg.mpr (hwin.hi j))
  have hlow : ∀ i, t < rowsum B i := fun i => by
    change a + u + lost (clip b T) < _
    linarith [dmin i]
  obtain ⟨y,hy,he⟩ := (sc.coercive hwin (a+u) form).obtain_flow sc hlow
  let F := flow B Q g y
  let D := z / (z-U) * budget z a B Q h
  let E := work B Q g y
  have hE : E ≤ D := by
    refine he.trans ?_
    unfold D budget
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have eq : rowsum B i - (a + u + lost (clip b T)) = (rowsum B i - a) - U := by
      unfold U g; ring
    rw [eq]
    exact cross_bound hU hz (dmin i) _ _
  have hW (i) : rowsum F i = -imbalance Q i := hy i
  have hs : ∀ i, rowsum (Q+F) i = 1 := by
    intro i
    change (∑ j, (Q i j + F i j)) = 1
    rw [sum_add_distrib]
    change rowsum Q i + rowsum F i = _
    rw [hW, imbalance]; ring
  have hc (j) : ∑ i, (Q+F) i j = 1 := by
    simp only [Pi.add_apply, sum_add_distrib, sc.col, F, sc.conserve, add_zero]
  obtain ⟨hf,hp⟩ := sc.flow_bounds hwin y
  have hn : size (center F) ≤ (1 - (z-U)/m) * D := by
    have hfe : size F ≤ E := hf
    have hs' : (z-U)*E ≤ ∑ i, imbalance Q i ^ 2 := by
      have hz' : 0 < z-U := sub_pos.mpr hz
      refine (mul_le_mul_of_nonneg_left he hz'.le).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr (hlow i))]
      have hle : z-U ≤ rowsum B i - t := by unfold U t; linarith [dmin i]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hle (sq_nonneg (imbalance Q i))
    have hz' : z-U ≤ m := by
      obtain ⟨i⟩ := (inferInstance : Nonempty ι)
      have hl : rowsum B i ≤ m :=
        (sum_le_sum (s := univ) fun j _ => (sc.bounds i j).2).trans_eq (by simp [m])
      have ht0 : 0 ≤ a+u := by
        exact add_nonneg ha hu
      have : 0 ≤ lost g := sum_nonneg fun j _ => sub_nonneg.mpr (hwin.hi j)
      unfold U
      linarith [dmin i]
    rw [centered_size]
    simp_rw [hW, neg_sq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr ((div_le_one hm).mpr hz')))
    have hd := div_le_div_of_nonneg_right hs' hm.le
    change size F - _ / m ≤ _
    rw [sub_mul, one_mul, div_mul_eq_mul_div]
    exact sub_le_sub hfe hd
  refine ⟨Q+F, ⟨?_,sc.col,?_,hs,contraction Q F hs hc hR spec hn norm⟩,?_⟩
  · intro i j
    rw [sc.scaled]
    exact div_nonneg (sc.bounds i j).1 (sc.pos j).le
  · intro i j hq
    have hb : B i j = 0 := (div_eq_zero_iff.mp ((sc.scaled i j).symm.trans hq)).resolve_right
      (sc.pos j).ne'
    simp [F, flow, hb, hq]
  · unfold price
    simp only [Pi.add_apply, add_sub_cancel_left, F]
    exact hp.trans (mul_le_mul_of_nonneg_left hE hw)

end
end RAOne.LB
