import New.Derivatives.Vacuum.MarkedJetIntegrality
import New.UpperBound.Kernels.ThetaLiftGauge

/-! # The integral gauge of a theta lift at its native marked scales

The adjoint of the translating element can vary over the CM type. On a Schur
profile, moving it from the kernel to the finite datum costs one such factor
per box at its own place. Rational translating elements give the integer
clearing used on the last path.
-/

noncomputable section

namespace New.Parameters

open NumberField Matrix Fintype
open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {κ : P.Φ s → ℕ → ℕ} {e ea eb : P.Φ s → ℤ} {hκ : IsLiftWeight n n' κ eb e}
  {K : Subgroup (Gf (P.E s) n)} {a b : AutChar (P.E s)}
  {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
  {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
  {t : P.Φ s → ℂ} {D : ℕ}

/-- For an arbitrary translating denominator the clearing on the unscaled
kernel is the product of the adjoint factors with the actual marked box counts. -/
theorem markedDerivativeScale_smul_mem_raises {δ : 𝓞 (P.E s)}
    (hA1 : IntegralMarkedTranslateDerivatives (p := p)
      ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) t δ D)
    {f : ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    (hf : f.val ∈ standardData (p := p) ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) δ) :
    (∏ τ : P.Φ s, ((D : ℂ) * Φ τ (star (δ : P.E s))) ^ boxesAt κ (card n') τ) • f ∈
      (thetaKernel hκ t ha hb K).raises (p := p) 1 1 1 := by
  let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  apply smul_mem_raises_thetaKernel_of_mul
  change f ∈ (thetaKernel hκ (markedDerivativeScale t δ D) ha hb K).raises 1 1 1
  have h_one : (thetaKernel hκ (markedDerivativeScale t δ D) ha hb K).ω (1, 1 * 1 * 1) f = f := by
    simp [Prod.mk_one_one]
  rw [← h_one]
  refine omega_mem_raises_of_schurJet_le_of_stable (S := (standardData V δ : Set _))
    (fun _ hg _ hx _ hy ↦ pairWeil_mem_standardData ha hb hg hx hy)
    hf (one_mem _) (one_mem _) (u := 1) (by simp) fun g hg i' i ↦ ?_
  rw [diagonalWeight_one, one_mul, map_schurJet hκ]
  let Q : MvPolynomial (P.Φ s × n' × n) (valRingCp p) :=
    schur κ (fun τ ↦ of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i
  have hj := crudeJetIntegralityAtPlace V hA1 hg (u := 1) (fun _ ↦ by simp)
    (φ := (valRingCp p).subtype) (fun c ↦ c.property) Q
  change ‖jet ℂ_[p] (Q.map (valRingCp p).subtype) ((MvPowerSeries.rescale 1)
    ((V.jetSeriesPi (markedDerivativeScale t δ D) g).map ιₚ))‖ ≤ 1 at hj
  rw [MvPowerSeries.rescale_one, RingHom.id_apply] at hj
  simpa [Q, map_schur hκ.1, schurJet] using hj

/-- If multiplying the finite datum by `d` brings it into the standard module
at rational level `N`, then `d * (N * D) ^ boxes` clears its native theta lift. -/
theorem smul_mem_raises_of_marked_dvd {N d m : ℕ}
    (hA1 : IntegralMarkedTranslateDerivatives (p := p)
      ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) t (N : 𝓞 (P.E s)) D)
    (f : ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart)
    (hf : (d : ℂ) • f.val ∈ standardData (p := p)
      ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) (N : 𝓞 (P.E s)))
    (hm : d * (N * D) ^ boxes κ (card n') ∣ m) :
    (m : ℂ) • f ∈ (thetaKernel hκ t ha hb K).raises (p := p) 1 1 1 := by
  obtain ⟨r, rfl⟩ := hm
  have h := markedDerivativeScale_smul_mem_raises (K := K) (ha := ha) (hb := hb) (hκ := hκ)
    hA1 (f := (d : ℂ) • f) hf
  have hprod : (∏ τ : P.Φ s, ((D : ℂ) * Φ τ (star ((N : 𝓞 (P.E s)) : P.E s))) ^
      boxesAt κ (card n') τ) = ((N * D : ℕ) : ℂ) ^ boxes κ (card n') := by
    simp [boxes, boxesAt, Finset.prod_pow_eq_pow_sum, mul_comm]
  rw [hprod, smul_smul] at h
  have hr := Kernel.smul_mem_raises _ h (z := (r : ℂ)) (B' := 1)
    (by simpa only [map_natCast, mul_one] using IsUltrametricDist.norm_natCast_le_one ℂ_[p] r)
  simpa only [smul_smul, Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_comm, mul_left_comm] using hr

end New.Parameters
