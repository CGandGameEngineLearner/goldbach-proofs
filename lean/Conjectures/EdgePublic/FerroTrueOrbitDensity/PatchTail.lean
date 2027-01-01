import Conjectures.EdgePublic.FerroTrueOrbitDensity.PatchSupport

noncomputable section
namespace FTOD.Patch
open Filter Finset Matrix Equiv NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {D E : Finset (X l)} {Y Z : M l}
variable {F : M l →L[ℝ] M l} {t g : ℝ}

def Attenuated (F : M l →L[ℝ] M l) :=
  ∀ D : Finset (X l), ∀ Y, Supported D Y → ‖F Y‖ ≤ Real.exp D.card * ‖Y‖

theorem att_id (l : ℕ) : Attenuated (ContinuousLinearMap.id ℝ (M l)) :=
  fun _ _ _ => le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))

def charge (g : ℝ) (m n : ℕ) : ℝ :=
  (24 * |g|)^n * ((m+1).ascFactorial n : ℝ) * Real.exp (2*((m:ℝ)+1+n))

theorem charge_step (g : ℝ) (m n : ℕ) :
    charge g m (n+1) = 24 * |g| * (m+1) * charge g (m+1) n := by
  have he := Nat.ascFactorial_mul_ascFactorial (m+1) 1 n
  rw [Nat.add_comm 1 n,Nat.ascFactorial_succ,Nat.ascFactorial_zero,add_zero,mul_one] at he
  rw [charge,charge,← he,Nat.cast_mul,pow_succ]
  push_cast
  ring_nf

theorem charge_zero (g : ℝ) (n : ℕ) :
    charge g 0 n = Real.exp 2 * (24 * |g| * Real.exp 2)^n * (n.factorial:ℝ) := by
  rw [charge,Nat.ascFactorial_eq_factorial_mul_choose,Nat.zero_add,Nat.choose_self,mul_one,
    mul_pow _ (Real.exp 2),← Real.exp_nat_mul,show 2*(((0:ℕ):ℝ)+1+(n:ℝ)) = 2+n*2 by push_cast;ring,
    Real.exp_add]
  ring

theorem charge_nonneg (g : ℝ) (m n : ℕ) : 0 ≤ charge g m n := by
  unfold charge
  positivity

theorem ad_power_bound (hf : Attenuated F) (g : ℝ) (U : Finset (Bonds l)) (n m : ℕ)
    (h : Supported D Y) (hd : D.card ≤ 2*(m+1)) :
    ‖F (((ad g U)^n) Y)‖ ≤ charge g m n * ‖Y‖ := by
  induction n generalizing m D Y with
  | zero =>
    rw [pow_zero]
    refine (hf D Y h).trans ?_
    simp only [charge,pow_zero,Nat.ascFactorial_zero,Nat.cast_one,mul_one,
      Nat.cast_zero,add_zero,one_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (by exact_mod_cast hd)
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,ad_cut h,map_smul,map_smul,map_sum,map_sum,
      norm_smul,Real.norm_eq_abs,charge_step]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg g)).trans
    let K := charge g (m+1) n
    have hK : 0 ≤ K := charge_nonneg _ _ _
    calc
      _ ≤ |g| * ∑ _e ∈ U ∩ touch D, K * (2*‖Y‖) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (abs_nonneg g)
        intro e _
        let B := insert e.1 (insert (FSM.tip e) D)
        have hB : B.card ≤ 2*(m+1+1) := by
          unfold B
          have h₁ := card_insert_le e.1 (insert (FSM.tip e) D)
          have h₂ := card_insert_le (FSM.tip e) D
          omega
        have he := hit_mem h (E := B) (e := e) (by simp [B]) (by simp [B])
          (by intro x hx; simp [B,hx])
        exact (ih (m+1) he hB).trans (mul_le_mul_of_nonneg_left (hit_bound _ _) hK)
      _ ≤ |g| * ((12*((m:ℝ)+1)) * (K * (2*‖Y‖))) := by
        rw [sum_const,nsmul_eq_mul]
        have ht : (U ∩ touch D).card ≤ 12*(m+1) :=
          (card_le_card inter_subset_right).trans (by have := touch_le D;omega)
        have ht' : ((U ∩ touch D).card:ℝ) ≤ 12*((m:ℝ)+1) := by exact_mod_cast ht
        gcongr
      _ = _ := by unfold K;ring


def short (g t : ℝ) : Prop := |t| * (24 * |g| * Real.exp 2) ≤ 1/2

def swing (t : ℝ) (H Y : M l) := exp (t • H) * Y * exp (t • -H)

def term (F : M l →L[ℝ] M l) (g : ℝ) (U : Finset (Bonds l)) (t : ℝ) (Y : M l) (n : ℕ) :=
  (t^n * ((n.factorial:ℝ)⁻¹)) • F (((ad g U)^n) Y)

theorem swing_sum (F : M l →L[ℝ] M l) (g : ℝ) (U : Finset (Bonds l)) (t : ℝ) (Y : M l) :
    HasSum (term F g U t Y) (F (swing t (ham g U) Y)) := by
  apply (F.hasSum (Pulse.exp_both (ham g U) (-ham g U) Y t)).congr_fun
  intro i
  rw [map_smul]
  rfl

theorem term_bound (hf : Attenuated F) (h : Supported D Y) (hd : D.card ≤ 2)
    (U : Finset (Bonds l)) (ht : short g t) (n : ℕ) :
    ‖term F g U t Y n‖ ≤ (Real.exp 2 * ‖Y‖) * (1/2:ℝ)^n := by
  have hu := ad_power_bound hf g U n 0 h hd
  rw [charge_zero] at hu
  rw [term,norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_inv,
    abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ n.factorial)]
  apply (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ |t|^n * (n.factorial:ℝ)⁻¹)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht n) (by positivity : 0 ≤ Real.exp 2 * ‖Y‖))
  exact le_of_eq (by field_simp; simp only [mul_pow]; ring)

theorem swing_bound (hf : Attenuated F) (h : Supported D Y) (hd : D.card ≤ 2)
    (U : Finset (Bonds l)) (ht : short g t) :
    ‖F (swing t (ham g U) Y)‖ ≤ Real.exp 2 * ‖Y‖ * 2 :=
  (swing_sum F g U t Y).norm_le_of_bounded (Pulse.half_geom.mul_left _)
    (term_bound hf h hd U ht)

theorem swing_tail (hf : Attenuated F) (h : Supported D Y) (hd : D.card ≤ 2)
    (U : Finset (Bonds l)) (ht : short g t) (N : ℕ) :
    ‖F (swing t (ham g U) Y) - ∑ j ∈ range N, term F g U t Y j‖ ≤
      Real.exp 2 * ‖Y‖ * (1/2:ℝ)^N * 2 := by
  have hs := swing_sum F g U t Y
  rw [← hs.tsum_eq,← hs.summable.sum_add_tsum_nat_add N,add_sub_cancel_left]
  apply ((summable_nat_add_iff N).mpr hs.summable).hasSum.norm_le_of_bounded
    (Pulse.half_geom.mul_left _)
  intro j
  apply (term_bound hf h hd U ht (j+N)).trans
  rw [pow_add]
  exact le_of_eq (by ring)

theorem swing_cut (hf : Attenuated F) (h : Supported D Y) (hd : D.card ≤ 2)
    (ht : short g t) {N : ℕ} (he : halo D N ⊆ E) :
    ‖F (swing t (ham g univ) Y - swing t (ham g (internal E)) Y)‖ ≤
      Real.exp 2 * ‖Y‖ * (1/2:ℝ)^N * 4 := by
  have hx : ∑ j ∈ range N, term F g (internal E) t Y j =
      ∑ j ∈ range N, term F g univ t Y j := by
    apply sum_congr rfl
    intro j hj
    rw [term,term,ad_iter_coincide h g j
      ((halo_mono _ (mem_range.mp hj).le).trans he)]
  have hi := swing_tail hf h hd (internal E) ht N
  rw [hx] at hi
  rw [map_sub,← sub_sub_sub_cancel_right _ _ (∑ j ∈ range N, term F g univ t Y j)]
  apply (norm_sub_le _ _).trans
  exact (add_le_add (swing_tail hf h hd _ ht N) hi).trans_eq (by ring)

end FTOD.Patch
