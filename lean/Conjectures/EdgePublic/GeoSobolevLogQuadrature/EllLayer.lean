import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllAction

noncomputable section
namespace GSQ
open MeasureTheory Set

def ellL (η e : ℂ) : ℝ := Real.log ‖e‖ - Real.log ‖ellU η e‖

def ellX (η y p q : ℂ) : ℝ := Real.log ‖q - p‖ - Real.log ‖ellRot η y p - q‖

def ellDelta (η : ℂ) (W : ℝ) (y : ℂ) (l : ℝ) (p q : ℂ) : ℝ :=
  Real.log ‖p - q‖ - Real.log ‖ellMap η W y l p - ellMap η W y l q‖

def ellBoth (η : ℂ) (W : ℝ) (y p q : ℂ) : ℝ :=
  min (ellWeight η W y p) (ellWeight η W y q)

def ellOnly (η : ℂ) (W : ℝ) (y p q : ℂ) : ℝ :=
  max (ellWeight η W y p - ellWeight η W y q) 0

def ellLayer (η : ℂ) (W : ℝ) (y p q : ℂ) : ℝ :=
  ellBoth η W y p q * ellL η (q-p) +
  ellOnly η W y p q * ellX η y p q +
  ellOnly η W y q p * ellX η y q p

def ellAbsLayer (η : ℂ) (W : ℝ) (y p q : ℂ) : ℝ :=
  ellBoth η W y p q * |ellL η (q-p)| +
  ellOnly η W y p q * |ellX η y p q| +
  ellOnly η W y q p * |ellX η y q p|

lemma ellWeight_mem (η : ℂ) (W : ℝ) (y p : ℂ) : ellWeight η W y p ∈ Icc (0 : ℝ) 1 :=
  ⟨ellG_nonneg _, ellG_le _⟩

lemma ellBoth_sub_only (η : ℂ) (W : ℝ) (y p q : ℂ) :
    ellBoth η W y p q = ellWeight η W y p - ellOnly η W y p q := by
  unfold ellBoth ellOnly
  grind

lemma ellRot_sub (η y p q : ℂ) : ellRot η y q - ellRot η y p = ellU η (q-p) := by
  simp only [ellRot, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]

private def ellThree (a b A B C : ℝ) (l : ℝ) : ℝ :=
  (Ico 0 (min a b)).indicator (fun _ => A) l +
  (Ico b a).indicator (fun _ => B) l +
  (Ico a b).indicator (fun _ => C) l

private lemma ellIcoInt (a b A : ℝ) :
    IntegrableOn ((Ico a b).indicator (fun _ => A)) (Icc (0 : ℝ) 1) :=
  (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).indicator
    measurableSet_Ico

private lemma ellIcoVal {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (A : ℝ) :
    (∫ l in Icc (0 : ℝ) 1, (Ico a b).indicator (fun _ => A) l) = max (b-a) 0 * A := by
  have h : Ico a b ⊆ Icc (0 : ℝ) 1 := fun _ hz => ⟨ha.trans hz.1, hz.2.le.trans hb⟩
  rw [setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right h, setIntegral_const,
    Real.volume_real_Ico, smul_eq_mul]

private lemma ellThree_int (a b A B C : ℝ) :
    IntegrableOn (ellThree a b A B C) (Icc (0 : ℝ) 1) :=
  ((ellIcoInt 0 (min a b) A).add (ellIcoInt b a B)).add (ellIcoInt a b C)

private lemma ellThree_val {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (A B C : ℝ) :
    (∫ l in Icc (0 : ℝ) 1, ellThree a b A B C l) =
      min a b * A + max (a-b) 0 * B + max (b-a) 0 * C := by
  unfold ellThree
  rw [integral_add (Integrable.fun_add (ellIcoInt 0 (min a b) A) (ellIcoInt b a B)) (ellIcoInt a b C),
    integral_add (ellIcoInt 0 (min a b) A) (ellIcoInt b a B),
    ellIcoVal le_rfl ((min_le_left a b).trans ha.2), ellIcoVal hb.1 ha.2, ellIcoVal ha.1 hb.2,
    sub_zero, max_eq_left (le_min ha.1 hb.1)]

private lemma ellDelta_cases (η : ℂ) (W : ℝ) (y p q : ℂ) (F : ℝ → ℝ) (hF : F 0 = 0) :
    EqOn (fun l => F (ellDelta η W y l p q))
      (ellThree (ellWeight η W y p) (ellWeight η W y q) (F (ellL η (q-p)))
        (F (ellX η y p q)) (F (ellX η y q p))) (Icc (0 : ℝ) 1) := by
  intro l hl
  have hl0 := hl.1
  unfold ellDelta ellMap ellThree
  by_cases hp : l < ellWeight η W y p
  · by_cases hq : l < ellWeight η W y q
    · simp [hp, hq, Set.indicator, hl0, not_le.mpr hp, not_le.mpr hq, ellL,
        norm_sub_rev p q, norm_sub_rev (ellU η p) (ellU η q), ellRot_sub]
    · simp [hp, hq, Set.indicator, hl0, not_le.mpr hp, le_of_not_gt hq, ellX,
        norm_sub_rev p q]
  · by_cases hq : l < ellWeight η W y q
    · simp [hp, hq, Set.indicator, hl0, le_of_not_gt hp, not_le.mpr hq, ellX,
        norm_sub_rev p (ellRot η y q)]
    · simp [hp, hq, Set.indicator, hl0, hF]

lemma ellDelta_integrable (η : ℂ) (W : ℝ) (y p q : ℂ) :
    IntegrableOn (fun l => ellDelta η W y l p q) (Icc (0 : ℝ) 1) :=
  (ellThree_int _ _ _ _ _).congr_fun (ellDelta_cases η W y p q id rfl).symm measurableSet_Icc

lemma ellDelta_integral (η : ℂ) (W : ℝ) (y p q : ℂ) :
    (∫ l in Icc (0 : ℝ) 1, ellDelta η W y l p q) = ellLayer η W y p q := by
  exact (setIntegral_congr_fun measurableSet_Icc (ellDelta_cases η W y p q id rfl)).trans
    (ellThree_val (ellWeight_mem _ _ _ _) (ellWeight_mem _ _ _ _) _ _ _)

lemma ellDelta_abs_integral (η : ℂ) (W : ℝ) (y p q : ℂ) :
    (∫ l in Icc (0 : ℝ) 1, |ellDelta η W y l p q|) = ellAbsLayer η W y p q := by
  exact (setIntegral_congr_fun measurableSet_Icc (ellDelta_cases η W y p q abs abs_zero)).trans
    (ellThree_val (ellWeight_mem _ _ _ _) (ellWeight_mem _ _ _ _) _ _ _)

end GSQ
