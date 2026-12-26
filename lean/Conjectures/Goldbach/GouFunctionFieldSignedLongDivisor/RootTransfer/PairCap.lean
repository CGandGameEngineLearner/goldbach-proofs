import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.StateWeight

/-!
# A two-family cap from the root transfer

The alternating sums are performed separately for both families. The
parameter estimate applies to each Kronecker product, with one common
radius and the product of the two state masses.
-/

noncomputable section
open scoped Classical BigOperators Topology Kronecker
open Dwork TgfqtShortProof Finset LongDivisor Filter

namespace RootTransfer

variable {p d j k : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {c r : ℝ}

def mask (c : ℝ) := maskBaseXY (c^(1/8:ℝ)) (c^(1-(1/8:ℝ)))

theorem mask_pos (hc : 1 < c) : 0 < mask c :=
  maskBaseXY_pos (Real.one_lt_rpow hc (by norm_num)) (by positivity)

def mass (c r : ℝ) (L n : ℕ) := 2 * mask c ^ L * c ^ r * stateBase c ^ n

variable (D : Data p) (A : Family p d J j) (B : Family p d J k)

def twin (N a b : ℕ) (u : ZMod d) (z : J → ℂ_[p]) :=
  Tstep D A N a u z ⊗ₖ Tstep D B N b u z

def both (N s : ℕ) :=
  ∑ t : J → FExt p d s, approx D A N t * approx D B N t

theorem alt_sum {K T : Type} [Field K] [Fintype T] (n : ℕ) (f : T → ℕ → K) :
    (∑ i, alternating n (f i)) = alternating n (fun k => ∑ i, f i k) := by
  simp only [alternating,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem alt_mul {K : Type} [Field K] (j k : ℕ) (f g : ℕ → K) :
    alternating j f * alternating k g =
      alternating j (fun a => alternating k (fun b => f a * g b)) := by
  unfold alternating
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem both_eq (N s : ℕ) :
    both D A B N s = alternating j fun a => alternating k fun b =>
      paramTrace (twin D A B N a b) s := by
  unfold both approx traceSum
  simp_rw [alt_mul]
  rw [alt_sum]
  simp_rw [alt_sum]
  unfold paramTrace twin
  simp_rw [forward_kron,Matrix.trace_kronecker]
  rfl

theorem alt_cap {n : ℕ} {f : ℕ → ℕ → ℂ_[p]} {L : ℕ → ℝ} {R : ℝ}
    (hr : 1 ≤ R) (h : ∀ i ∈ range (n+1), realCap (f i) R (L i)) :
    realCap (fun s => alternating n (fun i => f i s)) R (∑ i ∈ range (n+1), L i) := by
  exact (realCap.sum _ (fun i s => (-1:ℂ_[p])^i * f i s) L hr
    (fun i hi => (h i hi).sign i)).sign n

variable [NeZero d]

theorem twin_cap (ho : p ≠ 2) (hc : 1 < c) (hr : 0 ≤ r)
    (hjk : ((j+k:ℕ):ℝ)*(1/8) ≤ r) (N a b : ℕ) :
    realCap (paramTrace (twin D A B N a b)) (((p:ℝ)^r)^d)
      (2 * mask c ^ Fintype.card J * c ^ r * (stateCost c j N a * stateCost c k N b)) := by
  let T := fun _ : State j N a => (0:ℝ)
  let U := fun _ : State k N b => (0:ℝ)
  have hlow (i : State j N a × State k N b) :
      -r ≤ pairSum T U i + pairSum price price i := by
    simp only [pairSum,T,U,price]
    push_cast at hjk
    linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b,
      Nat.cast_nonneg (α:=ℝ) i.1.2.val.degree,Nat.cast_nonneg (α:=ℝ) i.2.2.val.degree]
  have he (u) (i l : State j N a × State k N b) :
      EnvelopeTheta (1/8) (fun z => twin D A B N a b u z i l)
        (charge p (pairSum T U) (pairSum price price) i l) := by
    simp only [charge,pairSum,T,U,add_zero,mul_zero,sub_zero,zero_div,twin,Matrix.kroneckerMap_apply]
    exact (step_grade D A ho N a u i.1 l.1).mul (step_grade D B ho N b u i.2 l.2)
  have h := param_real_theta (F:=twin D A B N a b) (by norm_num : (0:ℝ) < 1/8) (by norm_num) hc hr hlow he
  rw [pair_weightC hc] at h
  exact h

theorem both_cap (ho : p ≠ 2) (hc : 1 < c) (hr : 0 ≤ r)
    (hjk : ((j+k:ℕ):ℝ)*(1/8) ≤ r) (N : ℕ) :
    realCap (both D A B N) (((p:ℝ)^r)^d) (mass c r (Fintype.card J) (j+k)) := by
  have hr' : 1 ≤ ((p:ℝ)^r)^d :=
    one_le_pow₀ (Real.one_le_rpow (prime_real_lower p).le hr)
  let w := 2 * mask c ^ Fintype.card J * c ^ r
  let L (a b : ℕ) := w * (stateCost c j N a * stateCost c k N b)
  have h : ∀ a ∈ range (j+1),
      realCap (fun s => alternating k (fun b => paramTrace (twin D A B N a b) s))
        (((p:ℝ)^r)^d) (∑ b ∈ range (k+1), L a b) :=
    fun a _ => alt_cap hr' (fun b _ => twin_cap D A B ho hc hr hjk N a b)
  refine ((alt_cap hr' h).congr (fun s _ => both_eq D A B N s)).mono ?_
  unfold L
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  rw [mass,pow_add]
  have hw : 0 ≤ w := by
    have := mask_pos hc
    unfold w
    positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul (state_sum hc j N) (state_sum hc k N)
    (sum_nonneg fun _ _ => stateCost_nn hc _ _ _) (pow_nonneg (stateBase_pos hc).le _)) hw

theorem pair_cap (ho : p ≠ 2)
    {f g : ∀ s : ℕ, (J → FExt p d s) → Polynomial (FExt p d s)}
    (hf : GFGStep.FamilyMonic A f) (hg : GFGStep.FamilyMonic B g)
    (hc : 1 < c) (hr : 0 ≤ r) (hjk : ((j+k:ℕ):ℝ)*(1/8) ≤ r) :
    capped (fun s => (GFGStep.pairZ f g s : ℂ_[p]))
      (((p:ℝ)^r)^d) ((((p:ℝ)^r)^d) ^ ⌊mass c r (Fintype.card J) (j+k)⌋₊) := by
  obtain ⟨L⟩ := data_exists p
  have hr' : 1 ≤ ((p:ℝ)^r)^d :=
    one_le_pow₀ (Real.one_le_rpow (prime_real_lower p).le hr)
  apply realCap.limit hr' (both_cap L A B ho hc hr hjk)
  intro s hs
  unfold both GFGStep.pairZ
  rw [Int.cast_sum]
  refine tendsto_finsetSum _ fun t _ => ?_
  obtain ⟨hfm,hfj,hfa⟩ := hf.2 s hs t
  obtain ⟨hgm,hgk,hga⟩ := hg.2 s hs t
  rw [Int.cast_mul]
  exact (approx_converges L A ho hs hf.1 ⟨hfj,hfm⟩ hfa).mul
    (approx_converges L B ho hs hg.1 ⟨hgk,hgm⟩ hga)

end RootTransfer
