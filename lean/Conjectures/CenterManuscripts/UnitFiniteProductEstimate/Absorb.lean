import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Constants

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Real
variable {s d q : ℕ} {B δ V : ℝ}

/-- Eliminate the auxiliary parameter without a logarithmic loss in B. -/
lemma logB_le (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) (hB : 1 ≤ B)
    (hδ : 0 < δ) (hp : 0 < P s d V) :
    C s d q * P s d V * (1 + log B) ≤ 2 * U s d q V B δ := by
  have hB' : 0 < B := by linarith
  have hj := J_pos s hd
  have hm := M_pos s hd hq
  have hc := C_pos hs hd hq
  let X := M s d q * P s d V / δ
  let Y := δ*B/J s d
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by unfold Y; positivity
  have h1 : B ≤ X * (Y / P s d V) := by
    unfold X Y
    field_simp
    exact J_le_M hs hd hq
  have h2 := log_le_log hB' h1
  rw [log_mul hx.ne' (by positivity)] at h2
  have h3 := log_le_sub_one_of_pos (div_pos hy hp)
  have h4 : P s d V * (1+log B) ≤ P s d V * log X + Y := by
    have h : 1 + log B - log X ≤ Y / P s d V := by linarith
    linarith only [(le_div_iff₀ hp).mp h]
  have h5 : P s d V * log X ≤ mainTerm s d q V δ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le
  have h6 := h5.trans (le_max_left _ Y)
  have h7 := le_max_right (mainTerm s d q V δ) Y
  rw [U, mul_assoc, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (by change _ ≤ 2 * max _ Y; linarith) hc.le

lemma logQ_le (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hw : 1 ≤ N s d * P s d V) :
    A s d * (d:ℝ)^s * q * P s d V ≤ U s d q V B δ := by
  have hn := N_pos s hd
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hw) hn.le
  have hc := C_pos hs hd hq
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hlog := log_pos hq'
  have h : (q:ℝ) ≤ M s d q * P s d V / δ := by
    rw [le_div_iff₀ hδ]
    linarith only [mul_le_mul_of_nonneg_right (Nq_le_M hs hd hq) hp.le,
      mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg q (α := ℝ)),
      mul_le_mul_of_nonneg_left (show δ ≤ 1 by linarith) (Nat.cast_nonneg q (α := ℝ))]
  calc
    _ = C s d q * (P s d V * log q) := by unfold C; field_simp
    _ ≤ U s d q V B δ := by
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        ((log_le_log (by positivity) h).trans (le_max_right 1 _)) hp.le).trans
        (le_max_left _ _)) hc.le

/-- Sufficient size for a logarithmic estimate uniform in the auxiliary parameter. -/
theorem delta_free (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) (hB : 1 ≤ B)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hw : 1 ≤ N s d * P s d V) :
    C s d q * P s d V * (1 + log B + 2 * log q) / 4 ≤ U s d q V B δ := by
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hw) (N_pos s hd).le
  have h1 := logB_le hs hd hq hB hδ hp
  have h2 := logQ_le (B := B) hs hd hq hδ hδ' hw
  have he : C s d q * log q = A s d * (d:ℝ)^s * q :=
    div_mul_cancel₀ _ (log_pos (by exact_mod_cast hq)).ne'
  linarith only [h1,h2,congrArg (· * P s d V) he]

noncomputable def window (s d : ℕ) : ℝ := 8192 * 16^(s-1) * (d:ℝ)^(s+3)

lemma window_ge (s : ℕ) (hd : 0 < d) : 1 ≤ window s d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold window
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by norm_num))) (one_le_pow₀ hd')

theorem absorb_power (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) (hB : 1 ≤ B)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hw : 1 ≤ N s d * P s d V) :
    2 * d * (q:ℝ) * (window s d * s * (N s d * P s d V)) + d * log B ≤
      U s d q V B δ := by
  let W := N s d * P s d V
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hw) (N_pos s hd).le
  have hc := C_pos hs hd hq
  have ha := A_pos hs hd
  have hlog : 0 < log q := log_pos (by exact_mod_cast hq)
  have hlq : log q ≤ q := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have ht : 1 ≤ window s d * s * W :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (window_ge s hd) hs') hw
  have big : 8 * (d:ℝ) * (window s d * s * W) ≤ A s d * (d:ℝ)^s * P s d V := by
    unfold window W
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_right (A_lower hs hd)
      (show 0 ≤ (d:ℝ)^s * P s d V by positivity)]
  have hb : 4 * (d:ℝ) ≤ C s d q * P s d V := by
    have h : 4 * (d:ℝ) ≤ A s d * (d:ℝ)^s * P s d V := by
      linarith only [big, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d (α := ℝ)),
        Nat.cast_nonneg d (α := ℝ)]
    unfold C
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg q (α := ℝ)),
      mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg d (α := ℝ))]
  have hsmall := mul_le_mul_of_nonneg_right hb (log_nonneg hB)
  have h1 := logB_le hs hd hq hB hδ hp
  have h2 := logQ_le (B := B) hs hd hq hδ hδ' hw
  change 2 * d * (q:ℝ) * (window s d * s * W) + d * log B ≤ _
  linarith only [h1,h2,hsmall,mul_pos hc hp,
    mul_le_mul_of_nonneg_right big (Nat.cast_nonneg q (α := ℝ)),
    mul_nonneg (Nat.cast_nonneg d (α := ℝ)) (log_nonneg hB)]

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
