import Conjectures.Goldbach.F8Direct.EMFrozenTail
import Conjectures.Goldbach.F8Direct.FixedConstants

namespace F8Direct.EM10
noncomputable section

private theorem odd5value : bernoulli' 5 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)
private theorem even6value : bernoulli' 6 = 1/42 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose,odd5value]
private theorem odd7value : bernoulli' 7 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)
private theorem even8value : bernoulli' 8 = -1/30 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose,odd5value,even6value,odd7value]

theorem endpoint_bernoulli_values : (bernoulli 4:ℂ) = -1/30 ∧
    (bernoulli 6:ℂ) = 1/42 ∧ (bernoulli 8:ℂ) = -1/30 ∧ (bernoulli 10:ℂ) = 5/66 := by
  have hb10 : (bernoulli 10:ℂ) = 5/66 := by
    have h := congrArg Complex.ofReal bernoulli_ten_value_real
    norm_num at h
    exact h
  exact ⟨by norm_num [bernoulli],by norm_num [bernoulli,even6value],
    by norm_num [bernoulli,even8value],hb10⟩

def endpointCorrection1 : ℂ :=
  (3148390528688097336116123281540139656629307/6296063111255822930472499680134476635832320:ℂ) +
  (-13121780689358567913191341897983631877165/78700788890697786630906246001680957947904:ℂ)*Complex.I

def endpointCorrection2 : ℂ :=
  (3172057717372046551339405771338258048793843/6343401712206230849245529060278150197411840:ℂ) +
  (-13266219883069290363829133204122688456885/79292521402577885615569113253476877467648:ℂ)*Complex.I

theorem correction1_exact : horizontalCorrection (1/3) (1/2) = endpointCorrection1 := by
  obtain ⟨hb4,hb6,hb8,hb10⟩ := endpoint_bernoulli_values
  norm_num [horizontalCorrection,correctionPolynomial,Finset.sum_Icc_succ_top,
    hb4,hb6,hb8,hb10,Complex.cpow_neg,Complex.cpow_natCast,
    ascPochhammer_succ_eval,endpointCorrection1,Complex.ext_iff,
    Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq]

theorem correction2_exact : horizontalCorrection (2/3) (1/2) = endpointCorrection2 := by
  obtain ⟨hb4,hb6,hb8,hb10⟩ := endpoint_bernoulli_values
  norm_num [horizontalCorrection,correctionPolynomial,Finset.sum_Icc_succ_top,
    hb4,hb6,hb8,hb10,Complex.cpow_neg,Complex.cpow_natCast,
    ascPochhammer_succ_eval,endpointCorrection2,Complex.ext_iff,
    Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq]

end
end F8Direct.EM10
