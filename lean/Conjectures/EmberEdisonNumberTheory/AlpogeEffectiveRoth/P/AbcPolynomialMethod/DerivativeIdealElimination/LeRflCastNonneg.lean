import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem qEqZero_11 {Q : idealMvPowerSeries K (depInProof 1 n)} {y : Pt p (Fin 1) K} {θ : ℝ} (hθ : 0 < θ)
    (hQ : Q ∈ submoduleDep p _ K 1 0) (hy : Q ∈ submoduleDep_4 _ K y 1 θ) : Q = 0 := by
  have hC : Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra hvImpl
    have h1 := depIffSupport.1 hQ a ha
    have h2 : (a v : ℝ) * natDegreeBound p v ≤ asIdealEqP p 1 a := by
      rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
      have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 hvImpl
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1 : Fin 1 → ℝ) i.1.1 * natDegreeBound p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (valuePos_16 (p := p) i).le) _
    have h3 : 0 < (a v : ℝ) * natDegreeBound p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hvImpl)) (valuePos_16 v)
    linarith
  have h0 := (depEqZero_2.1 hy) 0 (by simpa [asIdealEqP] using hθ.le)
  rw [depEqOne, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
  rw [hC, h0, C_0]

private theorem powMemDep_4 {ι : Type} {dep : ι → ℕ} {Q : idealMvPowerSeries K dep} {γ : ℝ} (h : Q ∈ submoduleDep p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ submoduleDep p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulMemDep ih h

private theorem powMemSubmoduleDep_5 {ι : Type} {dep : ι → ℕ} {Q : idealMvPowerSeries K dep} {θ : ℝ} (h : Q ∈ submoduleDep_7 p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ submoduleDep_7 p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulMemDep_6 ih (depIffSupport_3.2 fun a ha => (depIffSupport_5.1 h a ha).le)

theorem leRflCastNonneg : FactorialConditionCondition_2 := by
  intro hZImpl hI hL n M p _ hB K _ _ _ θ Q hθ hQ hspecInProof
  have hg0 : ∀ i, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤ arithmeticExplicitInequalities 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (elimInr (depInProof 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine qEqZero_11 hθ (depIffSupport.2 fun a _ => ?_) (hspecInProof 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [asIdealEqP]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact qEqZero_11 hθ (by simpa using hQ) (hspecInProof 0 hg0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra hAevalGtElim
  set N : ℝ := 2 * ((m : ℝ) + 1) with hN
  have inlInr : 0 < N := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨i, hi⟩ : ∃ i : ℕ, N * M + 3 ≤ i * θ / N := by
    refine ⟨⌈(N * M + 3) * N / θ⌉₊, ?_⟩
    rw [le_div_iff₀ inlInr, ← div_le_iff₀ hθ]
    exact Nat.le_ceil _
  set x : ℝ := i * θ / N with hx
  have isIntegralInProof_183 : N * x = i * θ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ N * M by positivity]
  have hi1 : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    rw [hx, this] at hi
    simp at hi
    linarith [show (0 : ℝ) ≤ N * M by positivity]
  set δ := ⌊x⌋₊ with hδ
  set γ := ⌈(M : ℝ) * (i * θ)⌉₊ with hγ
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (m + 1) * M + 1 := ⟨_, rfl⟩
  have heR : (e : ℝ) = N * M + 1 := by rw [he, hN]; push_cast; ring
  have hdmemInProof : (δ : ℝ) ≤ x := Nat.floor_le hx0
  have hDistEqTransLe : x - 1 < δ := Nat.sub_one_lt_floor x
  have hSubMemIdeal_2 : (M : ℝ) * (i * θ) ≤ γ := Nat.le_ceil _
  have vecMulVecInProof : (γ : ℝ) < M * (i * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1 : 0 < δ := Nat.le_floor (by push_cast; linarith [show (0 : ℝ) ≤ N * M by positivity])
  have hLe_74 : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0 (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h2 : i * θ ≤ (M : ℝ) * (i * θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast hdmemInProof.trans (h1.trans (isIntegralInProof_183.le.trans (h2.trans hSubMemIdeal_2)))
  have hNumberFieldEqBy : γ + 1 ≤ e * δ := by
    have h1 : (e : ℝ) * (x - 1) < e * δ := mul_lt_mul_of_pos_left hDistEqTransLe (by rw [heR]; positivity)
    have h2 : (e : ℝ) * (x - 1) = M * (i * θ) + x - (N * M + 1) := by rw [heR, ← isIntegralInProof_183]; ring
    have : ((γ + 1 : ℕ) : ℝ) < (e * δ : ℕ) := by push_cast; linarith
    exact_mod_cast this.le
  have hBe : arithmeticExplicitInequalities 1 (m + 1) M = m.factorial * e ^ (m + 1) := by simp [arithmeticExplicitInequalities, he]
  have hp : (1 * m).factorial * e ^ (1 * m) ≤ p := by
    rw [one_mul]
    refine le_trans ?_ (hBe ▸ hB).le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQi : Q ^ i ∈ submoduleDep p _ K 1 (γ : ℝ) := by
    refine depIffSupport.2 fun a ha => (depIffSupport.1 (powMemDep_4 hQ hi1) a ha).trans ?_
    calc (i : ℝ) * (M * θ) = M * (i * θ) := by ring
      _ ≤ γ := hSubMemIdeal_2
  obtain ⟨ρ, R, hρ, hR0Impl, hRs, hNsmulMemIdentity, hDegreeLeMul⟩ :=
    hZImpl p K 1 m (Q ^ i) γ δ e (pow_ne_zero _ hAevalGtElim) hQi hδ1 hLe_74 hNumberFieldEqBy hp
  refine hR0Impl (hL p K m (arithmeticExplicitInequalities 1 (m + 1) M) (ρ * δ) R hB (by positivity) hRs ?_ fun ω hω => ?_)
  · refine depIffSupport.2 fun a ha => (depIffSupport.1 hDegreeLeMul a ha).trans ?_
    have hMulIdentity_197 : γ ≤ e * δ := by omega
    have : γ * (1 * m).factorial * e ^ (1 * m) * ρ ≤ arithmeticExplicitInequalities 1 (m + 1) M * (ρ * δ) := by
      rw [hBe, one_mul]
      calc γ * m.factorial * e ^ m * ρ ≤ e * δ * m.factorial * e ^ m * ρ := by gcongr
        _ = m.factorial * e ^ (m + 1) * (ρ * δ) := by ring
    exact_mod_cast this
  ·
    set q := RingHom.ker (ev K (depInProof 1 (m + 1)) (wittVector_2 p K ω)) with hq
    have hSubmoduleDepEqBy_10 : Q ^ i ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 (i * θ) := by
      refine Submodule.mem_comap.2 ?_
      rw [AlgHom.toLinearMap_apply, map_pow]
      exact powMemSubmoduleDep_5 (Submodule.mem_comap.1 (hspecInProof ω hω)) hi1
    have valuationSubringInProof_116 : ∀ c : ℝ, c ≤ i * θ → idealDep p c (Q ^ i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((depEqZero_2.1 hSubmoduleDepEqBy_10) I (hI.trans hc))
    have hc : ((2 * (((1 : ℕ) : ℝ) * m) + 1) * δ : ℝ) + δ ≤ i * θ := by
      have h1 := mul_le_mul_of_nonneg_left hdmemInProof inlInr.le
      calc _ = N * δ := by rw [hN]; push_cast; ring
        _ ≤ N * x := h1
        _ = i * θ := isIntegralInProof_183
    have hix := hI p K 1 (m + 1) q (Q ^ i) R _ δ ρ hρ (valuationSubringInProof_116 _ hc) hNsmulMemIdentity
    exact depEqZero_2.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')

end Arithmetic.WittCoordinateVanishing
