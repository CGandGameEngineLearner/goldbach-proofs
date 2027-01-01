import Conjectures.EdgePublic.FerroHalfCircleClockTail.EndCompare

noncomputable section
namespace FTOD.HC.Final
open Finset Filter Equiv Press
open scoped Classical Topology

variable {l : ℕ} {β b h t d δ ε m : ℝ}

lemma abs_flag (r z : ℝ) :
    flag r |z| ≤ 1 * flag r z + 1 * flag r (-z) := by
  rw [abs_eq_max_neg]
  unfold flag
  simp only [lt_max_iff,one_mul]
  split_ifs <;> first | (exfalso; tauto) | norm_num

lemma zero_tail (cost : Cost) (hb : 0 < β) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ l in atTop, ∃ c : X l → ℝ,
      ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
      slab l β 0 (fun A => flag (3*ε*V l) |lin a c A|) ≤
        4 * decay u l * part l β 0 := by
  obtain ⟨d,hd,hcost⟩ := cost hb he
  obtain ⟨t,r,k,ht,ht1,hq,hr,hp⟩ := small_tilt hb (mul_pos hd he)
  obtain ⟨g,b,hb',hg,hcut⟩ := quota_cut hb k hr
  let u := min (d*t*ε) g
  have hu : 0 < u := lt_min (by positivity) hg
  refine ⟨u,hu,?_⟩
  filter_upwards [hp,hcut] with l hl hc
  obtain ⟨c,hc'⟩ := hcost t ht ht1 l
  have one (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) :
      slab l β 0 (fun A => flag (3*ε*V l) (lin a c A)) ≤ 2*decay u l * part l β 0 := by
    have hm : press β t l - press β 0 l ≤ quota t k * r + d*t*ε := by
      linarith only [hl]
    have h0 := compare_slabs (r:=r) hb hb' hq (mul_pos hd ht) (3*ε) (lin a c)
    have h1 := cost_part hb hm
    have hz := (part_zero l hb).le
    have h2 := mul_le_mul_of_nonneg_left (decay_le (min_le_left (d*t*ε) g) l) hz
    have h3 := mul_le_mul_of_nonneg_left (decay_le (min_le_right (d*t*ε) g) l) hz
    have h4 := (mul_le_mul_of_nonneg_left (hc' a ha)
      (Real.exp_pos ((-quota t k * r - d*t*(3*ε))*V l)).le).trans (h1.trans h2)
    refine h0.trans ((add_le_add h4 (hc.trans h3)).trans_eq ?_)
    unfold u
    ring
  refine ⟨c,?_⟩
  intro a ha
  have hn : ∀ x, |(-a) x| ≤ 1 := fun x => by simpa using ha x
  have neg (A : Finset (E l)) : lin (-a) c A = -lin a c A := by
    simp only [lin,Pi.neg_apply,neg_mul,sum_neg_distrib]
  refine (slab_lin (a:=1) (c:=1) hb 0
    (g:=fun A => flag (3*ε*V l) (lin a c A))
    (k:=fun A => flag (3*ε*V l) (lin (-a) c A))
    (fun A => by rw [neg]; exact abs_flag _ _)).trans ?_
  rw [one_mul,one_mul]
  exact (add_le_add (one a ha) (one (-a) hn)).trans_eq (by ring)

end FTOD.HC.Final
