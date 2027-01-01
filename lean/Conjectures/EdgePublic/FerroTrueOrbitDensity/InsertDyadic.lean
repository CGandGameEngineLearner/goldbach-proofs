import Conjectures.EdgePublic.FerroTrueOrbitDensity.EvenLimit

noncomputable section
namespace FTOD
open Matrix Finset NormedSpace
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem trace_dyad_mono {P Q : FSM.Mat ι} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (he : (Q-P).PosSemidef) (k : ℕ) : trace (P^(2^k)) ≤ trace (Q^(2^k)) := by
  cases k with
  | zero =>
    simpa only [pow_zero,pow_one,trace_sub,sub_nonneg] using he.trace_nonneg
  | succ k => exact FSM.trace_mono hp hq he k

private theorem sand_pos {D H : FSM.Mat ι} (hd : Dᵀ = D) (hh : Hᵀ = H) :
    (D * H^2 * D).PosSemidef := by
  have h := FSM.psd_tm (H*D)
  rw [transpose_mul,hd,hh] at h
  simpa only [pow_two,Matrix.mul_assoc] using h

private theorem sand_step {D H : FSM.Mat ι} {c : ℝ}
    (hd : Dᵀ = D) (hh : Hᵀ = H)
    (hc : (c • (1 : FSM.Mat ι) - D^2).PosSemidef) :
    (c • (D * (H^2)^2 * D) - (D * H^2 * D)^2).PosSemidef := by
  have h := hc.mul_mul_conjTranspose_same (D*H^2)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,transpose_mul,transpose_pow,hd,hh,
    mul_sub,sub_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul] at h
  simpa only [pow_two,Matrix.mul_assoc] using h

private theorem sand_trace {D H : FSM.Mat ι} {c : ℝ} (hc0 : 0 ≤ c)
    (hd : Dᵀ = D) (hh : Hᵀ = H)
    (hc : (c • (1 : FSM.Mat ι) - D^2).PosSemidef) (k : ℕ) :
    trace ((D * H^2 * D)^(2^k)) ≤ c^(2^k-1) * trace (D^2 * H^(2^(k+1))) := by
  induction k generalizing H with
  | zero =>
    rw [pow_zero,pow_one,Nat.sub_self,pow_zero,one_mul,trace_mul_cycle,pow_two D]
    exact le_rfl
  | succ k ih =>
    have hs : (H^2)ᵀ = H^2 := by rw [transpose_pow,hh]
    have ht := trace_dyad_mono ((sand_pos hd hh).pow 2)
      ((sand_pos hd hs).smul hc0) (sand_step hd hh hc) k
    rw [← pow_mul,show 2*2^k = 2^(k+1) from (pow_succ' _ _).symm,
      smul_pow, trace_smul, smul_eq_mul] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_left (ih hs) (by positivity : 0 ≤ c^(2^k))).trans_eq ?_)
    rw [← mul_assoc, ← pow_add, ← pow_mul H, ← pow_succ']
    have hp : 0 < (2:ℕ)^k := by positivity
    rw [show 2^k+(2^k-1) = 2^(k+1)-1 by rw [pow_succ]; omega]

/-- A small second moment suffices even when just one of many equal
thermal segments is left unrestricted next to the insertion. -/
theorem insert_dyadic {D H : FSM.Mat ι} {c : ℝ} (hc0 : 0 ≤ c)
    (hd : Dᵀ = D) (hh : Hᵀ = H)
    (hc : (c • (1 : FSM.Mat ι) - D^2).PosSemidef) (k : ℕ) :
    trace (((D*H)ᵀ * (D*H))^(2^k)) ≤ c^(2^k-1) * trace (D^2 * H^(2^(k+1))) := by
  rw [FSM.trace_pow_comm (D*H)ᵀ,transpose_mul,hd,hh,
    show D*H*(H*D) = D * H^2 * D by simp only [pow_two,Matrix.mul_assoc]]
  exact sand_trace hc0 hd hh hc k

omit [DecidableEq ι] in
private theorem entry_product {A B P Q : FSM.Mat ι}
    (ha : ∀ i j, |A i j| ≤ P i j) (hb : ∀ i j, |B i j| ≤ Q i j) (i j : ι) :
    |(A*B) i j| ≤ (P*Q) i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))

private theorem entry_power {A P : FSM.Mat ι} (ha : ∀ i j, |A i j| ≤ P i j) (n : ℕ) :
    ∀ i j, |(A^n) i j| ≤ (P^n) i j := by
  induction n with
  | zero =>
    intro i j
    simp [Matrix.one_apply,abs_ite]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact entry_product ih ha

theorem trace_entry_bound {A H : FSM.Mat ι}
    (hh : Hᵀ = H) (ha : ∀ i j, |A i j| ≤ H i j) (k : ℕ) :
    trace ((Aᵀ * A)^(2^k)) ≤ trace (H^(2^(k+1))) := by
  have hat : ∀ i j, |Aᵀ i j| ≤ H i j := by
    intro i j
    exact (ha j i).trans_eq (congrFun (congrFun hh i) j)
  rw [pow_succ' (2:ℕ),pow_mul,pow_two H,Matrix.trace,Matrix.trace]
  exact sum_le_sum fun i _ => (le_abs_self _).trans
    (entry_power (entry_product hat ha) _ i i)

theorem insert_holder {D H : FSM.Mat ι} {c : ℝ} (hc0 : 0 ≤ c)
    (hd : Dᵀ = D) (hh : Hᵀ = H)
    (hc : (c • (1 : FSM.Mat ι) - D^2).PosSemidef) (k : ℕ)
    (F : ℕ → FSM.Mat ι) (hF : F 0 = D*H)
    (he : ∀ r : ℕ, r < 2^(k+1)-1 → ∀ i j, |F (r+1) i j| ≤ H i j) :
    |trace (FSM.sprod F (2^(k+1)))|^(2^(k+1)) ≤
      c^(2^k-1) * trace (D^2 * H^(2^(k+1))) * trace (H^(2^(k+1)))^(2^(k+1)-1) := by
  refine (FSM.holder k F).trans ?_
  let n := 2^(k+1)-1
  have en : 2^(k+1) = n+1 := by
    have : 0 < (2:ℕ)^(k+1) := by positivity
    unfold n
    omega
  have ht : (∏ i ∈ range (2^(k+1)), trace (((F i)ᵀ * F i)^(2^k))) =
      trace (((D*H)ᵀ * (D*H))^(2^k)) *
        ∏ i ∈ range n, trace (((F (i+1))ᵀ * F (i+1))^(2^k)) := by
    rw [en, prod_range_succ', hF, mul_comm]
  rw [ht]
  have htail : (∏ i ∈ range n, trace (((F (i+1))ᵀ * F (i+1))^(2^k))) ≤
      trace (H^(2^(k+1)))^n := by
    refine (prod_le_prod₀ (fun i _ => FSM.psd_tr_pow (F (i+1)) _)
      (fun i hi => trace_entry_bound hh (he i (mem_range.mp hi)) k)).trans_eq ?_
    rw [prod_const,card_range]
  have hfirst := insert_dyadic hc0 hd hh hc k
  exact mul_le_mul hfirst htail (prod_nonneg fun i _ => FSM.psd_tr_pow _ _)
    ((FSM.psd_tr_pow _ _).trans hfirst)

end FTOD
