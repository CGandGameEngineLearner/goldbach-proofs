import Conjectures.TriangleLogSaving.Is2.Z19Link
import Conjectures.TriangleLogSaving.Is1
noncomputable section
namespace ScaleGap
open Shape Extend BH04 MeasureTheory Set
open scoped Classical Topology
variable {P R : ℕ → Bool} {D : ℝ}

def line (P : ℕ → Bool) (b : ℝ) :=
  b+b*(b-1)*(∫ x in Ici (1:ℝ), (A P x-x)*x^(-b-1))
lemma real_axis (P : ℕ → Bool) (b : ℝ) : (line P b:ℂ) = F P b := by
  have he : (∫ x in Ici (1:ℝ), (↑((A P x-x)*x^(-b-1)):ℂ)) =
      ∫ x in Ici (1:ℝ), J P b x := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    change (↑((A P x-x)*x^(-b-1)):ℂ) = J P b x
    rw [J,Complex.ofReal_mul,Complex.ofReal_cpow (zero_le_one.trans hx),Complex.ofReal_sub (-b),
      Complex.ofReal_neg,Complex.ofReal_one]
  rw [line,F,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_one,← integral_complex_ofReal,he]

lemma real_zero (h : Law R D) (hv : value (quotient R) < 0) :
    ∃ t : ℝ, 1/2 < t ∧ F (generators R) t = 0 := by
  let P := generators R
  have hc : ContinuousOn (line P) (Icc beta 1) := by
    intro t ht
    have ha : AnalyticAt ℂ (F P) ↑t :=
      (h.regularity.1.2.2.2 _ (by simpa using beta_theta.trans_le ht.1)).2.1
    have he := Complex.continuous_re.continuousAt.comp (ha.continuousAt.comp (Complex.continuous_ofReal.continuousAt (x:=t)))
    have hf : (fun x : ℝ => (F P x).re) = line P := by
      funext x;rw [←real_axis,Complex.ofReal_re]
    change ContinuousAt (fun x : ℝ => (F P x).re) t at he
    rw [hf] at he
    exact he.continuousWithinAt
  have hn : line P beta < 0 := negative_F h hv
  have hu : 0 ≤ line P 1 := by simp [line]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc beta_one.le hc (show 0 ∈ Icc (line P beta)
    (line P 1) from ⟨hn.le,hu⟩)
  exact ⟨t,beta_above.trans_le ht.1,by rw [←real_axis];change (↑(line P t):ℂ) = 0;rw [he,Complex.ofReal_zero]⟩

def total (P : ℕ → Bool) (N : ℕ) :=
  ∑ a ∈ Finset.Icc 1 N, (L P a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (L P b-1)
lemma impossible (h : Law R D) (hv : value (quotient R) < 0)
    (hb : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
      |total (generators R) n| ≤ B*n*(Real.log n)^2) : False := by
  obtain ⟨t,ht,hz⟩ := real_zero h hv
  have hh := Conjectures.TriangleLogSaving.Is1 (generators R) thetaB D thetaB_pos.le
    thetaB_lt h.1 h.count hb t (by simpa using ht)
  apply hh
  simp only [true_or,↓reduceIte]
  exact hz
end ScaleGap
