import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Orbit

/-!
Clear the affine denominators as in SIO.den_identity over the integers. When the last update
changes coordinate zero, the degree budget makes every other contribution lower order.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}

open SIO Polynomial
variable {X : Aux D} {T : ℤ} {e : ℕ} {p : Pt}

set_option maxHeartbeats 800000 in
lemma identity_z (h : link X T e w p) :
    (pden X).eval T * p 2 - D.cY.eval T * X.Wz.eval T * T^X.d * orbAt D w T 0 =
    -(D.cY.eval T * X.Wx.eval T * orbAt D w T 0) +
      ((pc2 X).eval T * orbAt D w T 1 + (pc3 X).eval T * orbAt D w T 2 +
      ((pc4a X).eval T + (e:ℤ)*(pc4b X).eval T)) := by
  obtain ⟨hU,hV,hW⟩ := h
  simp only [pden,pc2,pc3,pc4a,pc4b,eval_mul,eval_add,eval_sub,eval_pow,eval_X,eval_C,eval_neg]
  unfold wnum at hW
  rw [← hU,← hV]
  linear_combination D.cX.eval T * D.cY.eval T * hW

def err (X : Aux D) (e : ℕ) (T : ℤ) := |(pc2 X).eval T| + |(pc3 X).eval T| +
  (|(pc4a X).eval T| + (e:ℤ)*|(pc4b X).eval T|)

lemma err_small {W : ℕ → Prop} (hg : D.Good W) (hb : Budget D X) (e : ℕ) :
    ∃ C T₀ : ℤ, 0 ≤ C ∧ ∀ T : ℤ, 1 ≤ T → T₀ ≤ T → T * err X e T ≤ C * KS D T := by
  let d := D.K.natDegree - 1
  have h1 : Ob (err X e) d := by
    have := hb.b2; have := hb.b3;have := hb.b4a;have := hb.b4b
    apply ob_add (ob_add (ob_abs (ob_poly_le _ (by unfold d;omega))) (ob_abs (ob_poly_le _ (by unfold d;omega))))
    apply ob_add (ob_abs (ob_poly_le _ (by unfold d;omega)))
    exact ob_mono (ob_mul (ob_const (e:ℤ)) (ob_abs (ob_poly_le (pc4b X) (j:=d) (by unfold d;omega))))
      (by simp)
  obtain ⟨B,hB⟩ := ob_mono (ob_mul ob_id h1) (show 1+d ≤ D.K.natDegree by
    have := hb.b2;unfold d;omega)
  obtain ⟨A,T₀,hA,h⟩ := lo_KS hg
  have hB' := ob_C_nonneg hB
  refine ⟨B*A,T₀,by positivity,?_⟩
  intro T ht ht'
  rw [mul_assoc]
  exact (le_abs_self _).trans ((hB T ht).trans (mul_le_mul_of_nonneg_left (h _ ht') hB'))

lemma err_bound (X : Aux D) (e : ℕ) (T V Z : ℤ) (hv : 1 ≤ V) (hz : 1 ≤ Z) :
    |(pc2 X).eval T*V + (pc3 X).eval T*Z + ((pc4a X).eval T + (e:ℤ)*(pc4b X).eval T)| ≤
      err X e T * (V*Z) := by
  have h1 : 0 ≤ V := by omega
  have h2 : 0 ≤ Z := by omega
  apply (abs_add_le _ _).trans
  unfold err
  rw [add_mul,add_mul]
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_nonneg h2]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h1 hz) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h2 hv) (abs_nonneg _))
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg e)]
  exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hv hz)

lemma shear_near {W : ℕ → Prop} (hg : D.Good W) (hb : Budget D X) (e : ℕ) :
    ∃ C T₀ : ℤ, 0 ≤ C ∧ ∀ T : ℤ, T₀ ≤ T → Big D X T → (env D T).Good →
      ∀ w : Word, Reduced (0::w) → ∀ p, link X T e (0::w) p →
      Near C T ((pden X).eval T * p 2)
        (D.cY.eval T * X.Wz.eval T * T^X.d * orbAt D (0::w) T 0) := by
  obtain ⟨C,T₀,hC,hc⟩ := err_small hg hb e
  have hW := cB_nonneg X.Wx
  refine ⟨cB X.Wx+C,T₀,by omega,?_⟩
  intro T ht B hf w hr p hl
  let r := orbAt D (0::w) T
  have ht1 : 1 ≤ T := by have := B.T2; omega
  have ht0 : 0 ≤ T := by omega
  have h1 (i : I) : 1 ≤ r i := (hf.inv hr).1 i
  have h2 : KS D T * (r 1 * r 2) ≤ r 0 := by
    rw [← Ks_eq]
    exact ((hf.inv hr).2 0 w rfl).2.1
  have hx := B.pY
  have hy := B.pZ
  have h3 : T * |X.Wx.eval T| ≤ cB X.Wx * T^X.d := by
    apply (mul_le_mul_of_nonneg_left (abs_eval_le _ _ ht1) ht0).trans
    rw [mul_left_comm,← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by unfold Aux.d;omega)) hW
  have h4 : 1 ≤ D.cY.eval T * X.Wz.eval T * T^X.d := by
    have : 0 < T := by omega
    exact (by positivity : 0 < D.cY.eval T * X.Wz.eval T * T^X.d)
  have h5 : 0 ≤ r 0 := by have := h1 0;omega
  unfold Near
  rw [identity_z hl,add_mul (cB X.Wx)]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht0).trans
  rw [mul_add]
  apply add_le_add
  · rw [abs_neg,abs_mul,abs_mul,abs_of_pos hx,abs_of_nonneg h5]
    calc
      _ = D.cY.eval T * (T * |X.Wx.eval T|) * r 0 := by ring
      _ ≤ D.cY.eval T * (cB X.Wx * T^X.d) * r 0 := by gcongr
      _ ≤ D.cY.eval T * (cB X.Wx * T^X.d) * r 0 * X.Wz.eval T :=
        le_mul_of_one_le_right (by positivity) hy
      _ = _ := by unfold r;ring
  · apply (mul_le_mul_of_nonneg_left (err_bound X e T _ _ (h1 1) (h1 2)) ht0).trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (hc T ht1 ht) (mul_nonneg (by have := h1 1;omega)
      (by have := h1 2;omega) : 0 ≤ r 1 * r 2)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2.trans (le_mul_of_one_le_left h5 h4)) hC

end
end SDR
