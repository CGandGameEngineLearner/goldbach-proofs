import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Represent
import Conjectures.EdgePublic.FerroDisjointBlockDeficit.CutStep

noncomputable section
namespace FTOD.EndWindow
open Finset Matrix Equiv Axis Patch
open scoped Classical

variable {l q k n : ℕ} {I : Finset (Bonds l)} {ρ : Perm (X l)}
    {a β : ℝ} {B G : Finset (X l)}

private lemma swap_loss (k : ℕ) (σ : Perm (X l)) (x y : X l) :
    |cnt univ k σ - cnt univ k (σ * swap x y)| ≤ 2 * (k:ℝ) := by
  have aux (v : Perm (X l)) := tally_swap (fun _ : X l => (1:ℝ)) zero_le_one
    (fun _ => le_of_eq (abs_one)) k v x y
  simp only [tally_const,one_mul,mul_one] at aux
  have hr := aux (σ * swap x y)
  rw [mul_swap_mul_self] at hr
  exact abs_le.mpr ⟨by linarith only [hr],aux σ⟩

private lemma net_loss (k : ℕ) {d : ℕ} (p : Fin d → ↥I) (σ : Perm (X l)) :
    |cnt univ k σ - cnt univ k (σ * FSM.net (fun i : I => tau l i.val) p)| ≤
      2 * (k:ℝ) * d ∧ weight 0 (σ * FSM.net (fun i : I => tau l i.val) p) ≤
      2^d * weight 0 σ := by
  induction d generalizing σ with
  | zero => simp [FSM.net]
  | succ d ih =>
    obtain ⟨⟨i,p⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (d+1) => ↥I)).surjective p
    rw [FSM.snoc,← mul_assoc]
    obtain ⟨h,h'⟩ := ih p (σ*tau l i.val)
    constructor
    · refine (abs_sub_le _ (cnt univ k (σ*tau l i.val)) _).trans
        ((add_le_add (swap_loss k σ i.val.1 (FSM.tip i.val)) h).trans_eq ?_)
      push_cast
      ring
    · exact h'.trans ((mul_le_mul_of_nonneg_left
        (weight_swap_le 0 σ i.val.1 (FSM.tip i.val)) (by positivity : (0:ℝ) ≤ 2^d)).trans_eq
          (by ring))

def drift (n k : ℕ) (a : ℝ) := (2:ℝ)^n * (Real.exp (a * (2*k*n))-1)

lemma drift_nn (n k : ℕ) (ha : 0 ≤ a) : 0 ≤ drift n k a :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))

private lemma charge_shift (k : ℕ) (ha : 0 ≤ a) (hρ : Makes I n ρ)
    (σ : Perm (X l)) :
    |marked univ (-a) k (σ * ρ) - bias a k σ * weight 0 (σ * ρ)| ≤
      drift n k a * marked univ (-a) k σ := by
  obtain ⟨d,hd,p,rfl⟩ := hρ
  let z := σ * FSM.net (fun i : I => tau l i.val) p
  obtain ⟨hc,hw⟩ := net_loss k p σ
  have hl : |cnt univ k σ - cnt univ k z| ≤ 2*k*(n:ℝ) :=
    hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity))
  have hn : weight 0 z ≤ 2^n * weight 0 σ := hw.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) (weight_pos 0 _).le)
  let E := Real.exp (a * (2*k*n))
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hu : bias a k z ≤ E * bias a k σ := by
    unfold E bias
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hl).2 ha]
  have hv : bias a k σ ≤ E * bias a k z := by
    unfold E bias
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hl).1 ha]
  have hdiff : |bias a k z - bias a k σ| ≤ (E-1)*bias a k σ := by
    refine abs_le.mpr ⟨?_,by linarith only [hu]⟩
    rcases le_total (bias a k z) (bias a k σ) with h|h
    · linarith only [hv,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hE)]
    · linarith only [h,mul_nonneg (sub_nonneg.mpr hE) (bias_pos a k σ).le]
  change |weight 0 z * bias a k z - bias a k σ * weight 0 z| ≤
    (2^n*(E-1))*(weight 0 σ*bias a k σ)
  rw [mul_comm (weight 0 z),← sub_mul,abs_mul,abs_of_pos (weight_pos 0 z)]
  exact (mul_le_mul hdiff hn (weight_pos 0 _).le
    (mul_nonneg (sub_nonneg.mpr hE) (bias_pos _ _ _).le)).trans_eq (by ring)

def obs (B : Finset (X l)) (q k : ℕ) (a : ℝ) (σ : Perm (X l)) :=
  bias a k σ * trace (casimir B ^ q * FSM.T σ)

lemma charge_bound (P : Expansion B G q 1 n) (j : G)
    (k : ℕ) (ha : 0 ≤ a) (σ : Perm (X l)) :
    (∑ i ∈ P.terms j, P.coeff j i * marked univ (-a) k (σ * P.perm j i)) ≤
      obs (slide B j.val) q k a σ + drift n k a * marked univ (-a) k σ := by
  have hh : obs (slide B j.val) q k a σ =
      ∑ i ∈ P.terms j, P.coeff j i * (bias a k σ * weight 0 (σ * P.perm j i)) := by
    change bias a k σ * trace (D B q j.val * FSM.T σ) = _
    rw [trace_mul_comm,P.expand,Finset.mul_sum,trace_sum,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hw := weight_trace 0 (σ * P.perm j i)
    rw [zero_smul,NormedSpace.exp_zero,one_mul] at hw
    rw [Matrix.mul_smul,trace_smul,FSM.T_mul,hw,smul_eq_mul]
    ring
  rw [hh,← sub_le_iff_le_add',← sum_sub_distrib]
  refine (sum_le_sum (g := fun i => |P.coeff j i| *
    (drift n k a * marked univ (-a) k σ)) fun i hi => ?_).trans ?_
  · rw [← mul_sub]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left
      (charge_shift k ha (P.word j i hi) σ) (abs_nonneg _)))
  · rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (mul_nonneg (drift_nn _ _ ha) (marked_nonneg _ _ _ _)) (P.bd j)

end FTOD.EndWindow
