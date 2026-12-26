import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Block
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Setup
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.Budget

/-!
An integer relative error estimate converts to an absolute logarithmic error of order 1/T.
This applies both to monic seed entries and to the two envelopes of an orbit step.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}

open Real Polynomial
def Near (C T p q : ℤ) := T * |p-q| ≤ C * q
variable {C T p q : ℤ}
lemma Near.mono {C' : ℤ} (h : Near C T p q) (hC : C ≤ C') (hq : 0 ≤ q) : Near C' T p q :=
  le_trans h (mul_le_mul_of_nonneg_right hC hq)
lemma Near.log_le (h : Near C T p q) (hp : 0 < p) (hq : 0 < q) (ht : 0 < T) (hc : 2*C ≤ T) :
    (T:ℝ) * |log (p:ℝ) - log (q:ℝ)| ≤ 2*C := by
  have hT : (0:ℝ) < T := by exact_mod_cast ht
  have hP : (0:ℝ) < p := by exact_mod_cast hp
  have hQ : (0:ℝ) < q := by exact_mod_cast hq
  have hm : (T:ℝ)*|(p:ℝ)-q| ≤ (C:ℝ)*q := by unfold Near at h; exact_mod_cast h
  have h1 : (T:ℝ)*(p-q:ℝ) ≤ (C:ℝ)*q := by
    exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hT.le) hm
  have h2 : (T:ℝ)*(q-p:ℝ) ≤ (C:ℝ)*q := by
    rw [← abs_sub_comm] at hm
    exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hT.le) hm
  have h3 : (2:ℝ)*C ≤ T := by exact_mod_cast hc
  have h4 : (q:ℝ) ≤ 2*p := by
    apply le_of_mul_le_mul_left _ hT; nlinarith
  have h5 : (0:ℝ) ≤ C := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ (T:ℝ)*|(p:ℝ)-q|).trans hm) hQ
  rw [← abs_of_pos hT,← abs_mul,abs_le]
  constructor
  · have h6 := Real.log_le_sub_one_of_pos (div_pos hQ hP)
    rw [log_div hQ.ne' hP.ne',le_sub_iff_add_le,le_div_iff₀ hP] at h6
    apply le_of_mul_le_mul_right _ hP
    nlinarith [mul_le_mul_of_nonneg_left h6 hT.le]
  have h6 := Real.log_le_sub_one_of_pos (div_pos hP hQ)
  rw [log_div hP.ne' hQ.ne',le_sub_iff_add_le,le_div_iff₀ hQ] at h6
  apply le_of_mul_le_mul_right _ hQ
  nlinarith [mul_le_mul_of_nonneg_left h6 hT.le]

lemma monic_near (P : Polynomial ℤ) (hP : P.Monic) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ T : ℤ, 1 ≤ T → Near C T (P.eval T) (T^P.natDegree) := by
  let Q := P * X - X^(P.natDegree+1)
  have hd : Q.natDegree ≤ P.natDegree :=
    Nat.le_of_lt_succ (IsMonicOfDegree.natDegree_sub_lt (Nat.succ_ne_zero _)
      ⟨natDegree_mul_X hP.ne_zero,hP.mul monic_X⟩ ⟨natDegree_X_pow _,monic_X_pow _⟩)
  obtain ⟨C,hC⟩ := ob_poly_le Q hd
  refine ⟨C,ob_C_nonneg hC,fun T ht => ?_⟩
  have h1 := hC T ht
  dsimp only at h1
  rw [show Q = P * X - X^(P.natDegree+1) from rfl, eval_sub,eval_mul,eval_X,eval_pow,eval_X,
    pow_succ,← sub_mul,abs_mul,abs_of_pos (by omega : 0 < T),mul_comm] at h1
  exact h1

lemma Ks_near {W : ℕ → Prop} (hD : D.Good W) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ T : ℤ, 1 ≤ T →
      Near C T (KS D T) (T^D.K.natDegree) ∧
      Near C T (D.K.eval T + L1 D T) (T^D.K.natDegree) := by
  obtain ⟨C,hC,h⟩ := monic_near _ hD.K_monic
  obtain ⟨_,_,_,_,h1⟩ := degs hD
  have ho := ob_mono (ob_mul ob_id (ob_AE hD)) (show 1+D.c.natDegree ≤ D.K.natDegree by omega)
  obtain ⟨B,hB⟩ := ho
  have hB' := ob_C_nonneg hB
  refine ⟨C + 2*B,by omega,?_⟩
  intro T ht
  have h2 := h T ht
  have h3 := (le_abs_self _).trans (hB T ht)
  have h4 : 0 ≤ Sg D T := by
    simp only [Sg,eval_add]
    linarith [hD.α_pos T,hD.β_pos T,hD.γ_pos T,hD.S_pos T]
  have h5 : 1 ≤ L1 D T := by
    unfold L1; linarith [abs_nonneg (D.a.eval T),abs_nonneg (D.b.eval T),abs_nonneg (D.c.eval T)]
  simp only [AE] at h3
  rw [Near,← abs_of_pos (by omega : 0 < T),← abs_mul,abs_le] at h2
  have he : KS D T = D.K.eval T - (L1 D T - 1) - 2*Sg D T := by unfold KS L1;ring
  rw [abs_of_pos (by omega : 0 < T)] at h2
  constructor <;> rw [Near,← abs_of_pos (by omega : 0 < T),← abs_mul,abs_le,abs_of_pos (by omega : 0 < T)]
    <;> constructor <;> nlinarith [h2.1,h2.2]

end
end SDR
