import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.HomogeneousTrace

/-!
# The reciprocal Jacobian in the trace limit

Identify the convergent sum of symmetric-power traces at one by multiplying
formal series first. The second factor is a finite sum of principal minors.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Finset Filter TgfqtShortProof Dwork

namespace RootTransfer

variable {p : ℕ} [Fact p.Prime] {σ I : Type} [Fintype σ] [DecidableEq σ]

theorem sym_bound {M : Matrix σ σ ℂ_[p]} (h : entries M (1/2)) (k : ℕ) :
    orderBound (symTrace false k M) (k*(1/2)) := by
  rw [← packed_trace,Matrix.trace]
  apply orderBound.sum
  intro v _
  rw [Matrix.diag_apply,packed,symEval_apply,Matrix.mul_apply]
  apply orderBound.sum
  intro x _
  simp only [symLift,Matrix.of_apply,symColumn_false,tensorWord]
  split
  · rw [mul_one]
    have ha := orderBound.prod (f:=fun i => M (word v i) (x i)) (t:=fun _ => 1/2)
      (s:=univ) (fun _ _ => h _ _)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using ha
  · rw [mul_zero]
    exact orderBound.zero _

theorem sym_series_inv (M : Matrix σ σ ℂ_[p]) :
    symSeries false M * finiteZeta M = 1 := by
  have hz : IsZeta (fun _ => 0) (symSeries false M * finiteZeta M) := by
    simpa [parity] using (symSeries_zeta false M).mul (matrixZeta M)
  ext k
  by_cases h : k = 0
  · rw [h,PowerSeries.coeff_zero_eq_constantCoeff,hz.1,map_one]
  rw [hz.recursion (by omega),PowerSeries.coeff_one]
  simp [h]

theorem sym_summable {M : Matrix σ σ ℂ_[p]} (h : entries M (1/2)) :
    Summable (fun k => symTrace false k M) := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by positivity : 0 ≤ (p:ℝ)^(-(1/2:ℝ)))
      (Real.rpow_lt_one_of_one_lt_of_neg (prime_real_lower p) (by norm_num))) (fun k => ?_)
  rw [← Real.rpow_mul_natCast (prime_real_pos p).le,neg_mul,mul_comm (1/2:ℝ)]
  exact sym_bound h k

omit [DecidableEq σ] in
theorem sym_coeff (M : Matrix σ σ ℂ_[p]) (r : ℕ) :
    PowerSeries.coeff r (symSeries false M) = symTrace false r M := by
  simp [symSeries,parity]

theorem shifted_sum {R : Type} [CommRing R] (F : PS R) (r N : ℕ) (c : R) :
    ∑ j ∈ range N, PowerSeries.coeff j (F * (PowerSeries.X^r * PowerSeries.C c)) =
      (∑ j ∈ range (N-r), PowerSeries.coeff j F) * c := by
  rw [sum_mul]
  symm
  refine sum_of_injOn (fun j => j+r) (fun i _ j _ h => Nat.add_right_cancel h) ?_ ?_ ?_
  · intro j hj
    simp only [mem_coe,mem_range] at hj ⊢
    omega
  · intro j hj h
    have hl : j < r := by
      by_contra! hl
      exact h ⟨j-r,mem_range.mpr (by have := mem_range.mp hj; omega),Nat.sub_add_cancel hl⟩
    rw [← mul_assoc,PowerSeries.coeff_mul_C,PowerSeries.coeff_mul_X_pow',
      ite_eq_right (not_le.mpr hl),zero_mul]
  · intro j _
    rw [← mul_assoc,PowerSeries.coeff_mul_C,PowerSeries.coeff_mul_X_pow]

theorem sym_tsum {M : Matrix σ σ ℂ_[p]} (h : entries M (1/2)) :
    (∑' k, symTrace false k M) * (1-M).det = 1 := by
  let D (s : Finset σ) := (-1:ℂ_[p])^s.card * minorValue M s
  have he : (1-M).det = ∑ s : Finset σ, D s := by
    conv_lhs => rw [← one_smul ℂ_[p] M,det_one_sub_smul_eq_sum_minors]
    exact sum_congr rfl fun s _ => by unfold D minorValue; congr 2
  rw [he,mul_sum]
  have ht := (sym_summable h).hasSum.tendsto_sum_nat
  let F := fun (s : Finset σ) (N : ℕ) => (∑ k ∈ range (N-s.card), symTrace false k M) * D s
  have hu : Tendsto (fun N => ∑ s : Finset σ, F s N) atTop
      (𝓝 (∑ s : Finset σ, (∑' k, symTrace false k M) * D s)) :=
    tendsto_finsetSum _ fun s _ => (ht.comp (tendsto_sub_atTop_nat s.card)).mul_const _
  refine tendsto_nhds_unique hu (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  calc
    _ = ∑ j ∈ range N, PowerSeries.coeff j (symSeries false M * finiteZeta M) := by
      rw [sym_series_inv]
      simp [PowerSeries.coeff_one,hN]
    _ = _ := by
      rw [finiteZeta_sum,mul_sum]
      simp only [map_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [shifted_sum]
      simp only [sym_coeff,F,D]

theorem det_one_sub_nonzero {M : Matrix σ σ ℂ_[p]} (h : entries M (1/2)) :
    (1-M).det ≠ 0 := right_ne_zero_of_mul ((sym_tsum h).trans_ne one_ne_zero)

theorem subst_trace_limit {M : Matrix σ σ ℂ_[p]} (h : entries M (1/2)) :
    Tendsto (fun N => (subst N (linear M)).trace) atTop (𝓝 (1-M).det⁻¹) := by
  simp_rw [trace_linear,← eq_inv_of_mul_eq_one_left (sym_tsum h)]
  exact ((sym_summable h).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

open MvPolynomial

section Origin

variable {R : Type} [CommRing R]

omit [DecidableEq σ] [Fintype σ] in
theorem eval_subst (x : σ → R) (H : σ → MvPolynomial σ R) (P : MvPolynomial σ R) :
    eval x (bind₁ H P) = eval (fun a => eval x (H a)) P :=
  eval₂Hom_bind₁ (RingHom.id R) x H P

omit [DecidableEq σ] [Fintype σ] in
theorem const_move (x : σ → R) (P : MvPolynomial σ R) :
    constantCoeff (move x P) = eval x P := by
  rw [← eval_zero,move,eval_subst]
  simp [drift]

omit [DecidableEq σ] [Fintype σ] in
theorem centre_const {x y : σ → R} {H : σ → MvPolynomial σ R} (h : ∀ i, eval x (H i) = y i)
    (a : σ) : constantCoeff (centre x y H a) = 0 := by
  rw [centre,map_sub,const_move,h,constantCoeff_C,sub_self]

end Origin

def orbitJac (H : ℕ → σ → Pol σ p) (x : ℕ → σ → ℂ_[p]) (m : ℕ) :=
  forward (fun b => jac (centre (x b) (x (b+1)) (H b))) m

theorem orbitJac_bound {H : ℕ → σ → Pol σ p} {x : ℕ → σ → ℂ_[p]}
    (hx : ∀ b i, orderBound (x b i) 0) (hh : ∀ b a, level (H b a) (1/2))
    {m : ℕ} (hm : 0 < m) : entries (orbitJac H x m) (1/2) := by
  have ha (b : ℕ) : entries (jac (centre (x b) (x (b+1)) (H b))) (1/2) := by
    intro i j
    have hn : (0 : Idx σ) ≠ Finsupp.single j 1 := by
      intro he
      simpa using congrArg Finsupp.degree he
    rw [jac,Matrix.of_apply,centre,coeff_sub,coeff_C,ite_eq_right hn,sub_zero]
    exact level.translated (hx b) (hh b i) _
  have h0 (b : ℕ) : entries (jac (centre (x b) (x (b+1)) (H b))) 0 :=
    fun i j => (ha b i j).mono (by norm_num)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact (ha l).mul_right (entries.product h0 l)

variable [Fintype I] [DecidableEq I]

theorem block_trace_limit {H : ℕ → σ → Pol σ p} {W : ℕ → Matrix I I (Pol σ p)}
    {x : ℕ → σ → ℂ_[p]} {m : ℕ} (hm : 0 < m)
    (hx : ∀ b i, orderBound (x b i) 0) (hcycle : x m = x 0)
    (horb : ∀ b a, eval (x b) (H b a) = x (b+1) a)
    (hh : ∀ b a, level (H b a) (1/2)) (hw : ∀ b i j, level (W b i j) 0) :
    Tendsto (fun N => (forward (fun b => block N (H b) (W b)) m).trace) atTop
      (𝓝 ((forward (fun b => (W b).map (eval (x b))) m).trace *
        (1 - orbitJac H x m).det⁻¹)) := by
  have h := trace_translation hx hcycle hh hw
  have he (b : ℕ) : ((W b).map (move (x b))).map constantCoeff = (W b).map (eval (x b)) := by
    ext i j
    simp only [Matrix.map_apply,const_move]
  simp_rw [trace_centred _ (fun b => centre_const (horb b)) _ hm,he] at h
  have hl := (subst_trace_limit (orbitJac_bound hx hh hm)).const_mul
    (forward (fun b => (W b).map (eval (x b))) m).trace
  simpa only [orbitJac,sub_add_cancel,zero_add] using h.add hl

end RootTransfer
