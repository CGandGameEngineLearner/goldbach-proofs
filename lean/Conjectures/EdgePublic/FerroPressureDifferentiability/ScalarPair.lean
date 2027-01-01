import Conjectures.EdgePublic.FerroPressureDifferentiability.ScalarMoments
import Conjectures.EdgePublic.FerroPressureDifferentiability.ScalarDisc

noncomputable section
namespace FTOD.Press
open Finset Sample
open scoped Classical

theorem signPart_pos {Ω J : Type} [Fintype Ω] [Fintype J] (w : Ω → ℝ) (χ : Ω → J → ℝ)
    (hw : ∀ u, 0 ≤ w u) (hw1 : ∑ u, w u = 1) (t : ℝ) : 0 < signPart w χ t := by
  have hh : ∃ u, 0 < w u := by
    by_contra! he
    have hl := Finset.sum_nonpos (s:=univ) (f:=w) fun u _ => he u
    linarith only [hw1,hl]
  obtain ⟨u,hu'⟩ := hh
  exact sum_pos' (fun v _ => mul_nonneg (hw v) (Real.exp_pos _).le)
    ⟨u,mem_univ _,mul_pos hu' (Real.exp_pos _)⟩

private lemma combine {a b n t α x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 ≤ n) (ht : 0 < t) (hα : 0 < α)
    (he : Real.exp (-100*t*α^3*n) * (a*b) ≤
      Real.exp ((1-2*x^2/(1/1000)^2)*(268*t*α^3*n) + 2*x^2/(1/1000)^2*(24*t*α^2*n))) :
    Real.log a + Real.log b ≤ 1000000000*(α+x^2)*t*α^2*n := by
  have hu := Real.log_le_log (by positivity) he
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos ha hb).ne',
    Real.log_mul ha.ne' hb.ne',Real.log_exp,Real.log_exp] at hu
  rw [show 2*x^2/((1:ℝ)/1000)^2 = 2000000*x^2 by ring] at hu
  linarith only [hu,show 0 ≤ t*α^3*n by positivity, show 0 ≤ x^2*t*α^2*n by positivity,
    show 0 ≤ x^2*t*α^3*n by positivity]

theorem cost_pair {Ω J : Type} [Fintype Ω] [Fintype J]
    (w : Ω → ℝ) (X Y χ : Ω → J → ℝ)
    (hw : ∀ u, 0 ≤ w u) (hw1 : ∑ u, w u = 1)
    (hX : ∀ u j, |X u j| ≤ 1) (hY : ∀ u j, |Y u j| ≤ 1) (hχ : ∀ u j, |χ u j| ≤ 1)
    {t α x : ℝ} (ht : 0 < t) (hta : t ≤ α) (ha : α ≤ 1/1000) (hx : 0 < x) (hxr : x ≤ 1/2000)
    (hmgf : ∀ c : J → ℝ, (∀ j, |c j| ≤ 1) → ∀ d : ℝ, 0 ≤ d → d ≤ t/2 →
      ∑ u, w u * Real.exp (d * ∑ j, c j * (X u j + Y u j)) ≤
        Real.exp (16*d^2*(Fintype.card J:ℝ)/t))
    (hne : ∀ ι, ∀ z : ℂ, ‖z‖ ≤ 1/1000 → row w X Y χ t α ι z ≠ 0) :
    Real.log (signPart w χ (t*α^2*x)) + Real.log (signPart w χ (-(t*α^2*x))) ≤
      1000000000*(α+x^2)*t*α^2*(Fintype.card J:ℝ) := by
  have hok (u : Ω) (j : J) : (put X Y χ u j).Ok := ⟨hX u j,hY u j,hχ u j⟩
  have hl := plus_bound w X Y χ hw hok ht hta ha
    ((abs_of_pos hx).le.trans (hxr.trans (by norm_num : (1:ℝ)/2000 ≤ 1)))
  have hh := signed_pair univ (prob t) (row w X Y χ t α)
    (R:=1/1000) (b:=24*t*α^2*(Fintype.card J:ℝ)) (by norm_num) hx.le
    (by linarith only [hxr]) (fun i _ => prob_nn ht (by linarith only [hta,ha]) i)
    (fun i _ z _ => row_entire _ _ _ _ _ _ i z)
    (fun i _ z hz => hne i z (by simpa using hz))
    (zero_bound w X Y χ hw hw1 hok ht hta ha hmgf)
    (fun z hz => mixed_bound w X Y χ hw hw1 hok ht hta ha z (by
      have hh : ‖z‖ = 1/1000 := by simpa using hz
      rw [hh]
      norm_num))
  exact combine (signPart_pos w χ hw hw1 _) (signPart_pos w χ hw hw1 _)
    (Nat.cast_nonneg _) ht (ht.trans_le hta) (hl.trans hh)

end FTOD.Press
