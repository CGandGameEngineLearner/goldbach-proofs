import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.Jacobian

/-!
# A local sign as a limit of alternating polynomial traces

This theorem allows arbitrary multiplicities, including at zero. The
state matrices need only have the stated polynomial bounds and realise
the coefficient map along a periodic orbit of centres.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Finset Filter Matrix TgfqtShortProof

namespace RootTransfer

variable {K : Type} [Field K] {p n m : ℕ}

theorem separates_factor {v : Fin n → K} {r s : ℕ} (h : separates v m) (he : r*s = m) :
    separates v r ∧ separates (raised v r) s := by
  subst m
  constructor
  · intro i j hij
    apply h i j
    rw [pow_mul,pow_mul,hij]
  · intro i j hij
    have hv : v i = v j := h i j (by rw [pow_mul,pow_mul]; exact hij)
    exact congrArg (· ^ r) hv

theorem step_forward [CharZero K] (hp : 0 < p) (hm : 0 < m)
    {v : Fin n → K} (hz : oneZero v) (hs : separates v (p^m)) (k : ℕ) :
    forward (fun b => step n k (rootPoly (raised v (p^b))) p) m =
      step n k (rootPoly v) (p^m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl|hm'
    · simp [forward]
    · obtain ⟨h₁,h₂⟩ := separates_factor hs (pow_succ p m).symm
      rw [forward,ih hm' h₁,pow_succ]
      exact step_mul (rootPoly_deg v) (rootPoly_deg _)
        (pow_pos hp m) hp (rootPoly_comp v (p^m))
          (powerMap_unit h₁ hz (pow_pos hp m).ne') (powerMap_unit h₂ (hz.pow _) hp.ne') k

theorem forward_zero {I : Type} [Fintype I] [DecidableEq I] {F : ℕ → Matrix I I K}
    (h : F 0 = 0) (hm : 0 < m) : forward F m = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl|hm'
    · simp [forward,h]
    · rw [forward,ih hm',mul_zero]

def alternating (n : ℕ) (c : ℕ → K) := (-1:K)^n * ∑ k ∈ range (n+1), (-1:K)^k * c k

theorem sign_det [CharZero K] (hp : 3 ≤ p) (hm : 0 < m)
    {v : Fin n → K} {τ : Equiv.Perm (Fin n)} (hτ : ∀ i, v (τ i) = v i ^ (p^m))
    {J : Matrix (Fin n) (Fin n) K}
    (hJ : J * rootBasis v = rootBasis (raised v (p^m)) * slope v (p^m))
    (hne : (1-J).det ≠ 0) :
    alternating n (fun k =>
      (forward (fun b => step n k (rootPoly (raised v (p^b))) p) m).trace * (1-J).det⁻¹) =
      if Function.Injective v then (-1:K)^n * (perm K τ).det else 0 := by
  rw [alternating]
  by_cases hz : oneZero v
  · have hp' : 0 < p := by omega
    simp_rw [step_forward hp' hm hz (separates_of_perm hτ),← mul_assoc,← Finset.sum_mul]
    rw [step_trace]
    split
    · rename_i hv
      rw [jac_det_identity hτ hv hJ,mul_inv_cancel_right₀ hne]
    · rename_i hv
      have hpm : 3 ≤ p^m := hp.trans (Nat.le_self_pow hm.ne' p)
      rw [repeated_det hpm hτ hz hv,zero_mul,mul_zero]
  · have hnv : ¬Function.Injective v := fun hv => hz (fun i j hi hj => hv (hi.trans hj.symm))
    obtain ⟨hn,h0⟩ := zero_twice hz
    have he (k) : forward (fun b => step n k (rootPoly (raised v (p^b))) p) m = 0 := by
      apply forward_zero _ hm
      rw [pow_zero,raised_one,step_zero h0 hn hp]
    simp [hnv,he]

variable [Fact p.Prime]

abbrev Weights (p n : ℕ) [Fact p.Prime] :=
  ∀ k : ℕ, Matrix (Pick (Fin n) k) (Pick (Fin n) k) (Pol (Fin n) p)

def traceSum (N m : ℕ) (H : ℕ → Fin n → Pol (Fin n) p) (W : ℕ → Weights p n) :=
  alternating n fun k => (forward (fun b => block N (H b) (W b k)) m).trace

theorem sign_trace_limit (ho : p ≠ 2) {π z : ℂ_[p]} (hπ : π ≠ 0) (hz : IsPrimitiveRoot z p)
    (hm : 0 < m) {v : Fin n → ℂ_[p]} {τ : Equiv.Perm (Fin n)}
    (hτ : ∀ i, v (τ i) = v i ^ (p^m))
    {H : ℕ → Fin n → Pol (Fin n) p} {W : ℕ → Weights p n}
    {x : ℕ → Fin n → ℂ_[p]} (hx : ∀ b i, orderBound (x b i) 0) (hcycle : x m = x 0)
    (horb : ∀ b a, MvPolynomial.eval (x b) (H b a) = x (b+1) a)
    (hh : ∀ b a, level (H b a) (1/2)) (hw : ∀ b k i j, level (W b k i j) 0)
    (hrep : ∀ b, represents p z π (raised v (p^b)) (centre (x b) (x (b+1)) (H b)))
    (hev : ∀ b k, (W b k).map (MvPolynomial.eval (x b)) =
      step n k (rootPoly (raised v (p^b))) p) :
    Tendsto (fun N => traceSum N m H W) atTop
      (𝓝 (if Function.Injective v then (-1:ℂ_[p])^n * (perm ℂ_[p] τ).det else 0)) := by
  have hp : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hj := jac_forward hz ho hπ v hrep m
  have hn := det_one_sub_nonzero (orbitJac_bound hx hh hm)
  rw [← sign_det hp hm hτ hj hn,alternating]
  unfold traceSum alternating
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro k _
  have ht := block_trace_limit hm hx hcycle horb hh (fun b => hw b k)
  simp_rw [hev] at ht
  exact ht.const_mul _

end RootTransfer
