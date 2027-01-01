import Conjectures.EdgePublic.FerroHalfCircleClockTail.EndCenter

noncomputable section
namespace FTOD.HC.Final
open Finset Filter Equiv Press
open scoped Classical Topology

variable {l : ℕ} {β b h t d δ ε m : ℝ}


def hit (x : X l) (A : Finset (E l)) : ℝ := if (x,0) ∈ A then 1 else 0

lemma hit_slab (l : ℕ) (β h : ℝ) :
    slab l β h (hit 0) = part l β h - slab l β h (miss 0) := by
  have h1 : 0 < (1:ℕ) := by decide
  rw [← slab_one,← sum_slab h1,← sum_slab h1,← sum_slab h1,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [hit,miss]
  split <;> simp

lemma hit_centered (hb : 0 < β) (h : ℝ) (a : X l → ℝ) (A : Finset (E l)) :
    |∑ x, a x * (hit x A - slab l β h (hit 0) / part l β h)| =
      |read a A - mean β h a| := by
  have hs : ∀ x, hit x A = 1 - miss x A := by
    intro x
    unfold hit miss
    split <;> ring
  rw [hit_slab,sub_div,div_self (part_pos _ hb _).ne']
  simp only [hs,sub_sub_sub_cancel_left,mul_sub,sum_sub_distrib,← sum_mul]
  exact abs_sub_comm _ _

lemma hit_flag (hb : 0 < β) (_he : 0 < ε) {a c : X l → ℝ} (ha : ∀ x, |a x| ≤ 1)
    (hmean : |mean β h a - clip (V l) (cent a c)| ≤ 5*ε*V l)
    (A : Finset (E l)) :
    flag (8*ε*V l) |∑ x, a x * (hit x A - slab l β h (hit 0) / part l β h)| ≤
      flag (3*ε*V l) |lin a c A| := by
  rw [hit_centered hb, read_sub]
  have h0 := (clip_abs (cent a c) (read_abs a ha A)).1
  have h1 := abs_sub_le (read a A) (clip (V l) (cent a c)) (mean β h a)
  rw [abs_sub_comm (clip (V l) (cent a c)) (mean β h a)] at h1
  unfold flag
  split_ifs <;> first | (norm_num; done) | linarith

lemma slab_mono (hb : 0 < β) (h : ℝ) {f g : Finset (E l) → ℝ}
    (hf : ∀ A, f A ≤ g A) : slab l β h f ≤ slab l β h g := by
  have h1 : 0 < (1:ℕ) := by decide
  rw [← sum_slab h1,← sum_slab h1]
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (hf (seen p)) (mul_nonneg (law_pos hb p) (weight_pos _ _).le)

theorem hit_tail (cost : Cost) (hb : 0 < β) (he : 0 < ε)
    (b h : ℕ → ℝ) (hpos : ∀ l, 0 < b l) (hB : Tendsto b atTop (𝓝 β))
    (hh : Tendsto h atTop (𝓝 0)) :
    ∃ (d : ℝ) (N : ℕ), 0 < d ∧ ∀ l ≥ N, ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
      let T := slab l (b l) (h l)
      let Z := T (fun _ => 1)
      let u := T (hit 0)/Z
      T (fun s => flag (ε*(V l:ℝ)) |∑ x, a x*(hit x s-u)|)/Z ≤ Real.exp (-d*V l) := by
  let q := ε/8
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨d,hd,hlim⟩ := tail cost hb hq b h hpos hB hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlim
  refine ⟨d,N,hd,?_⟩
  intro l hl a ha
  obtain ⟨hu,c,hc⟩ := hN l hl
  have hc' := hc a ha
  have hp := part_pos l (hpos l) (h l)
  have hm := center_bound (hpos l) hq a c ha
    (hc'.trans (mul_le_mul_of_nonneg_right hu.le hp.le))
  dsimp only
  rw [slab_one,div_le_iff₀ hp,← show 8*q = ε by unfold q;ring]
  refine le_trans ?_ hc'
  exact slab_mono (hpos l) (h l) (hit_flag (hpos l) hq ha hm)

end FTOD.HC.Final
