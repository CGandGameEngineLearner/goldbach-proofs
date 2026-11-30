import New.Derivatives.Vacuum.IntegralVacuum

/-!
# Non-degeneracy of the torsion phase on the unimodular Fock lattice

Let `Λ = realLattice E n` be the image of `𝔞₀ⁿ` in `W = ℂ^(InfinitePlace E × n)`, `B₀ = fockForm`
the standard Hermitian form, `E₀` its Riemann form, and `B = pullForm (q • id) B₀ = q² B₀` for a
natural number `q`. For `u, v : W` the phase is `exp (B (p • u) v - B (p • v) u)`; when `p • u` and
`p • v` lie in `Λ` it is the Weil pairing of the `p`-torsion points `u`, `v` for the line of type
`q² B₀`.

## Main results

* `New.MarkedFrame.cmActionFock_mem_realLattice`: `Λ` is stable under the diagonal CM action.
* `New.MarkedFrame.fockForm_cmActionFock`: the adjoint of the action of `a` for `B₀` is the action
  of `star a`.
* `New.MarkedFrame.torsion_phase_exponent`: the exponent of the phase is
  `2πi · q² p · E₀(u, v)`.
* `New.MarkedFrame.exists_torsion_phase_ne_one`: for a prime `p` not dividing `q`, a vector `v`
  with `p • v ∈ Λ` and `v ∉ Λ` has a non-trivial phase against some `u` with `p • u ∈ Λ`. The proof
  uses that `Λ` contains its dual (`New.dualLattice_fockForm_le_realLattice`).
* `New.MarkedFrame.exists_torsion_phase_ne_one_of_cm`: the same, where in addition `u` is killed
  modulo `Λ` by a CM multiplication `π`, provided `π * e` is divisible by `p` for some `e` whose
  conjugate fixes the class of `v` modulo `Λ`.
-/

namespace New.MarkedFrame

open NumberField Complex New.Space New.ThetaTori

/-- The Riemann form of a form `B` on natural multiples: `E(a • u, b • v) = a b E(u, v)`. -/
private lemma riemannForm_nsmul_nsmul {V : Type*} [FinComplexSpace V] (B : RealComplexForm V)
    (a b : ℕ) (u v : V) :
    B.riemannForm (a • u) (b • v) = a * b * B.riemannForm u v := by
  rw [← Nat.cast_smul_eq_nsmul ℝ a u, ← Nat.cast_smul_eq_nsmul ℝ b v]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

section Form

variable {X : Type} [Fintype X]

/-- The standard Hermitian form on natural multiples: `B₀(a • u, b • w) = a b B₀(u, w)`. -/
theorem fockForm_nsmul_nsmul (a b : ℕ) (u w : X → ℂ) :
    fockForm X (a • u) (b • w) = a * b * fockForm X u w := by
  simp only [fockForm_apply, dotProduct, Finset.mul_sum, Pi.star_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, star_mul', star_natCast]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The pull-back of the standard Hermitian form along multiplication by `q` is `q²` times the
form. -/
theorem pullForm_nsmul_id_fockForm_apply (q : ℕ) (u w : X → ℂ) :
    pullForm (q • ContinuousLinearMap.id ℂ (X → ℂ)) (fockForm X) u w =
      (q : ℂ) ^ 2 * fockForm X u w := by
  change fockForm X (q • u) (q • w) = _
  rw [fockForm_nsmul_nsmul]
  ring

/-- The exponent of the torsion phase of `u` and `v` for the form `q² B₀` and the multiplier `p`
is `2πi · q² p · E₀(u, v)`, with `E₀` the Riemann form of the standard Hermitian form `B₀`. -/
theorem torsion_phase_exponent (p q : ℕ) (u v : X → ℂ) :
    pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm X) (p • u) v -
        pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm X) (p • v) u =
      2 * (Real.pi : ℂ) * I * ((q : ℂ) ^ 2 * p * ((fockForm X).riemannForm u v : ℝ)) := by
  have h := (isAppellHumbert_fockForm (X := X)).sub_eq_riemannForm u v
  have h_left (a b : X → ℂ) : fockForm X (p • a) b = p * fockForm X a b := by
    simpa using fockForm_nsmul_nsmul p 1 a b
  rw [pullForm_nsmul_id_fockForm_apply, pullForm_nsmul_id_fockForm_apply, h_left, h_left]
  linear_combination (q : ℂ) ^ 2 * p * h

end Form

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]

/-- The lattice `realLattice E n` is stable under the diagonal CM action of `𝓞 E`. -/
theorem cmActionFock_mem_realLattice (a : 𝓞 E) {l : InfinitePlace E × n → ℂ}
    (hl : l ∈ realLattice E n) : cmActionFock E n a l ∈ realLattice E n :=
  (isHermitianAction_realLattice E n).map_mem a l hl

/-- For the standard Hermitian form, the adjoint of the CM action of `a` is the action of
`star a`. -/
theorem fockForm_cmActionFock (a : 𝓞 E) (u w : InfinitePlace E × n → ℂ) :
    fockForm (InfinitePlace E × n) (cmActionFock E n a u) w =
      fockForm (InfinitePlace E × n) u (cmActionFock E n (star a) w) :=
  (isHermitianAction_realLattice E n).adjoint a u w

/-- The Riemann form of the standard Hermitian form is integral on `realLattice E n`. -/
theorem riemannForm_fockForm_integral {l m : InfinitePlace E × n → ℂ}
    (hl : l ∈ realLattice E n) (hm : m ∈ realLattice E n) :
    ∃ k : ℤ, (fockForm (InfinitePlace E × n)).riemannForm l m = k :=
  (isHermitianAction_realLattice E n).riemannForm_integral l hl m hm

/-- Non-degeneracy of the torsion phase. Let `p` be a prime not dividing `q`. If `p • v` lies in
the lattice `realLattice E n` and `v` does not, there is `u` with `p • u` in the lattice whose
phase `exp (B (p • u) v - B (p • v) u)` against `v`, for the form `B = q² B₀`, is not `1`. -/
theorem exists_torsion_phase_ne_one {p q : ℕ} [Fact p.Prime] (hq : p.Coprime q)
    {v : InfinitePlace E × n → ℂ} (hv : p • v ∈ realLattice E n) (hv' : v ∉ realLattice E n) :
    ∃ u : InfinitePlace E × n → ℂ, p • u ∈ realLattice E n ∧
      Complex.exp (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _) (p • u) v -
        pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _) (p • v) u) ≠ 1 := by
  by_contra h_all
  push Not at h_all
  refine hv' ?_
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  -- If all phases are trivial, `q² • v` pairs integrally with the lattice.
  have h_dual : q ^ 2 • v ∈ RealComplexForm.dualLattice (L := realLattice E n)
      (fockForm (InfinitePlace E × n)) := by
    intro l hl
    have hu : p • ((p : ℂ)⁻¹ • l) = l := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hp, one_smul]
    have h_one := h_all ((p : ℂ)⁻¹ • l) (by rw [hu]; exact hl)
    rw [torsion_phase_exponent, exp_eq_one_iff] at h_one
    obtain ⟨k, hk⟩ := h_one
    have h_eq : (q : ℂ) ^ 2 * p *
        ((fockForm (InfinitePlace E × n)).riemannForm ((p : ℂ)⁻¹ • l) v : ℝ) = (k : ℂ) :=
      mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination hk)
    have h_real : (q : ℝ) ^ 2 * p *
        (fockForm (InfinitePlace E × n)).riemannForm ((p : ℂ)⁻¹ • l) v = k := by
      exact_mod_cast h_eq
    have hE := riemannForm_nsmul_nsmul (fockForm (InfinitePlace E × n)) p (q ^ 2)
      ((p : ℂ)⁻¹ • l) v
    rw [hu] at hE
    refine ⟨-k, ?_⟩
    rw [riemannForm_swap, hE]
    push_cast
    linear_combination -h_real
  -- The lattice contains its dual.
  have hΛ : q ^ 2 • v ∈ realLattice E n :=
    dualLattice_fockForm_le_realLattice
      (isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E n)) h_dual
  have h_cop : IsCoprime (p : ℤ) ((q ^ 2 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (hq.pow_right 2)
  obtain ⟨a, b, hab⟩ := h_cop
  have h_v : a • (p • v) + b • (q ^ 2 • v) = v := by
    rw [← natCast_zsmul v p, ← natCast_zsmul v (q ^ 2), smul_smul, smul_smul, ← add_smul, hab,
      one_smul]
  rw [← h_v]
  exact add_mem (Submodule.smul_mem _ a hv) (Submodule.smul_mem _ b hΛ)

/-- Non-degeneracy of the torsion phase with the CM action. Let `p` be a prime not dividing `q`,
let `p • v` lie in the lattice `realLattice E n` and `v` not. Let `π e : 𝓞 E` be such that the
conjugate of `e` fixes the class of `v` modulo the lattice and `p` divides `π * e`. Then there is
`u` with `p • u` and `π u` in the lattice whose phase `exp (B (p • u) v - B (p • v) u)` against
`v`, for the form `B = q² B₀`, is not `1`. -/
theorem exists_torsion_phase_ne_one_of_cm {p q : ℕ} [Fact p.Prime] (hq : p.Coprime q)
    {v : InfinitePlace E × n → ℂ} (hv : p • v ∈ realLattice E n) (hv' : v ∉ realLattice E n)
    {π e : 𝓞 E} (he : cmActionFock E n (star e - 1) v ∈ realLattice E n)
    (hπ : ∃ c : 𝓞 E, π * e = (p : 𝓞 E) * c) :
    ∃ u : InfinitePlace E × n → ℂ, p • u ∈ realLattice E n ∧
      cmActionFock E n π u ∈ realLattice E n ∧
      Complex.exp (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _) (p • u) v -
        pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _) (p • v) u) ≠ 1 := by
  obtain ⟨u₀, hu₀, hne⟩ := exists_torsion_phase_ne_one hq hv hv'
  obtain ⟨c, hc⟩ := hπ
  have h_p (w : InfinitePlace E × n → ℂ) : cmActionFock E n (p : 𝓞 E) w = p • w := by
    ext x
    simp
  have h_pu : p • cmActionFock E n e u₀ = cmActionFock E n e (p • u₀) := (map_nsmul _ _ _).symm
  refine ⟨cmActionFock E n e u₀, ?_, ?_, ?_⟩
  · rw [h_pu]
    exact cmActionFock_mem_realLattice e hu₀
  · have h_πe : cmActionFock E n π (cmActionFock E n e u₀) = cmActionFock E n (π * e) u₀ := by
      rw [map_mul]
      rfl
    have h_cp : cmActionFock E n c (p • u₀) = cmActionFock E n (c * p) u₀ := by
      rw [← h_p, map_mul]
      rfl
    rw [h_πe, hc, mul_comm, ← h_cp]
    exact cmActionFock_mem_realLattice c hu₀
  · -- The conjugate of `e` moves `v` by the lattice vector `l`.
    have h_star : cmActionFock E n (star e) v = v + cmActionFock E n (star e - 1) v := by
      rw [map_sub, map_one]
      change _ = v + (cmActionFock E n (star e) v - v)
      rw [add_sub_cancel]
    have h_swap : fockForm (InfinitePlace E × n) v (cmActionFock E n e u₀) =
        fockForm (InfinitePlace E × n) (cmActionFock E n (star e) v) u₀ := by
      rw [fockForm_cmActionFock, star_star]
    have h_adj : (fockForm (InfinitePlace E × n)).riemannForm (cmActionFock E n e u₀) v =
        (fockForm (InfinitePlace E × n)).riemannForm u₀ (cmActionFock E n (star e) v) := by
      simp only [riemannForm_def, fockForm_cmActionFock e u₀ v, h_swap]
    obtain ⟨k, hk⟩ := riemannForm_fockForm_integral hu₀ he
    have hk' : (k : ℝ) = p * (fockForm (InfinitePlace E × n)).riemannForm u₀
        (cmActionFock E n (star e - 1) v) := by
      have h := riemannForm_nsmul_nsmul (fockForm (InfinitePlace E × n)) p 1 u₀
        (cmActionFock E n (star e - 1) v)
      rw [one_smul, hk, Nat.cast_one, mul_one] at h
      exact h
    have hk'' : (k : ℂ) = p * ((fockForm (InfinitePlace E × n)).riemannForm u₀
        (cmActionFock E n (star e - 1) v) : ℝ) := by
      exact_mod_cast hk'
    have h_E : (fockForm (InfinitePlace E × n)).riemannForm (cmActionFock E n e u₀) v =
        (fockForm (InfinitePlace E × n)).riemannForm u₀ v +
          (fockForm (InfinitePlace E × n)).riemannForm u₀ (cmActionFock E n (star e - 1) v) := by
      rw [h_adj, h_star, map_add]
    intro h_one
    apply hne
    rw [torsion_phase_exponent] at h_one ⊢
    rw [← h_one]
    refine exp_eq_exp_iff_exists_int.2 ⟨-((q : ℤ) ^ 2 * k), ?_⟩
    rw [h_E]
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * I * (q : ℂ) ^ 2) * hk''

end New.MarkedFrame
