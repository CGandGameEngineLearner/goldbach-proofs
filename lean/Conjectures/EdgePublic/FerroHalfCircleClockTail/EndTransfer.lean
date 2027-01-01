import Conjectures.EdgePublic.FerroHalfCircleClockTail.EndYoung
import Conjectures.EdgePublic.FerroHalfCircleClockTail.EndZero

noncomputable section
namespace FTOD.HC.Final
open Finset Filter Equiv Press
open scoped Classical Topology

variable {l : ℕ} {β b h t d δ ε m : ℝ}


lemma exp_join (x y : ℝ) (l : ℕ) :
    Real.exp (x*V l) * Real.exp (y*V l) = Real.exp ((x+y)*V l) := by
  rw [add_mul,Real.exp_add]

lemma first_rate (hd : 0 < d) (l : ℕ) (Z : ℝ) (hz : 0 ≤ Z) :
    Real.exp (4*d*V l) * (4 * decay (8*d) l * (Real.exp (d*V l) * Z)) ≤
      4 * decay d l * Z := by
  calc
    _ = 4 * (Real.exp (4*d*V l) *
          (Real.exp (-(8*d)*V l) * Real.exp (d*V l))) * Z := by unfold decay; ring
    _ ≤ _ := by
      rw [exp_join,exp_join,decay]
      apply mul_le_mul_of_nonneg_right _ hz
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (volume_pos _).le)

lemma second_rate (l : ℕ) (d Z : ℝ) :
    Real.exp (-2*d*V l) * (Real.exp (d*V l) * Z) = decay d l * Z := by
  rw [← mul_assoc,exp_join,show -2*d+d = -d by ring, decay]

theorem transfer {u : ℝ} (hb : 0 < β) (hB : 0 < b) (hd : 0 < d)
    (heq : u = 8*d) (hh : |h| ≤ 2*d)
    (hz : part l β 0 ≤ Real.exp (d*V l) * part l b 0)
    (hz' : part l (b^2/β) 0 ≤ Real.exp (d*V l) * part l b 0)
    (f : Finset (E l) → ℝ) (hf : ∀ A, 0 ≤ f A) (hf' : ∀ A, f A ≤ 1)
    (hq : slab l β 0 f ≤ 4 * decay u l * part l β 0) :
    slab l b h f ≤ 5 * decay d l * part l b h := by
  subst u
  have he := (hq.trans (mul_le_mul_of_nonneg_left hz
    (mul_nonneg (by norm_num) (decay_pos _ _).le)))
  have h1 := (mul_le_mul_of_nonneg_left he (Real.exp_pos (4*d*V l)).le).trans
    (first_rate hd l _ (part_zero l hB).le)
  have h2 := (mul_le_mul_of_nonneg_left hz' (Real.exp_pos (-2*d*V l)).le).trans_eq
    (second_rate _ _ _)
  refine (young_sum hb hB hh f hf hf').trans ?_
  exact ((add_le_add h1 h2).trans_eq
    (show _ = 5 * decay d l * part l b 0 by ring)).trans
      (mul_le_mul_of_nonneg_left (part_ge l hB h) (mul_nonneg (by norm_num) (decay_pos _ _).le))

lemma tail (cost : Cost) (hb : 0 < β) (he : 0 < ε)
    (b h : ℕ → ℝ) (hpos : ∀ l, 0 < b l) (hB : Tendsto b atTop (𝓝 β))
    (hh : Tendsto h atTop (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ l in atTop, decay d l < ε ∧
      ∃ c : X l → ℝ, ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
      slab l (b l) (h l) (fun A => flag (3*ε*V l) |lin a c A|) ≤
        decay d l * part l (b l) (h l) := by
  obtain ⟨u,hu,hz⟩ := zero_tail cost hb he
  let d := u/16
  have hd : 0 < d := by unfold d; positivity
  have h2 := add_pos hd hd
  have hq : Tendsto (fun l => b l ^ 2 / β) atTop (𝓝 β) := by
    have ht := (hB.pow 2).div_const β
    rwa [show β^2/β = β by field_simp] at ht
  have ha := hh.abs
  rw [abs_zero] at ha
  refine ⟨d,hd,?_⟩
  filter_upwards [hz, beta_approx hb tendsto_const_nhds hB h2,
    beta_approx hb hq hB h2,ha.eventually_lt_const (show 0 < 2*(d+d) by positivity),
    (decay_lim hd).eventually_lt_const he,
    (decay_lim hd).eventually_lt_const (by norm_num : (0:ℝ) < 1/5)]
      with l hl h1 h2' h3 h4 h5
  obtain ⟨c,hc⟩ := hl
  refine ⟨h4,c,?_⟩
  intro a ha
  refine (transfer hb (hpos l) h2 (show u = 8*(d+d) by unfold d;ring)
    h3.le h1 h2' _ (fun _ => flag_nn _ _) (fun _ => flag_le _ _) (hc a ha)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (part_pos _ (hpos l) _).le
  rw [decay_add,← mul_assoc]
  exact mul_le_of_le_one_left (decay_pos _ _).le (by linarith)

end FTOD.HC.Final
