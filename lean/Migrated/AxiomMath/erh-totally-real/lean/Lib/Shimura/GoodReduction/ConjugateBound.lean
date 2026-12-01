import Lib.Shimura.GoodReduction.TorsionSizes

/-!
# Conjugates of theta values at torsion points are bounded

Let `g` be a theta function of ample type `(B, χ)` on a complex torus `V / L`
(`New.ThetaTori.IsAmpleType`), and suppose that its values at the torsion points, in the
normalisation `B.thetaShift x g 0 = exp (-B x x / 2) * g x`, are algebraic numbers. Then all the
conjugates of these values, under all field endomorphisms of `ℂ`, are bounded by one constant
(`New.ThetaTori.exists_forall_norm_ringHom_thetaShift_le`).

The proof is the argument of `New.ThetaTori.bddAbove_of_mem_sizes` with the triangle inequality in
place of the ultrametric one. With `χ ^ n = 1` on `L`, the function `g ^ (4 n)` is a combination
`∑ c i • (translate by a i of g (2 ·) ^ n)`, the `a i` in the dual lattice. At a torsion point `z`
this reads `r z ^ (4 n) = ∑ c i * ζ * r (2 (z + a i)) ^ n` with roots of unity `ζ`, where `r` is the
value above. The coefficients can be taken algebraic: a `ℚ̄`-linear retraction `ℂ → ℚ̄` applied to
these identities, whose other terms are algebraic, replaces `c i` by algebraic numbers
(`New.ThetaTori.exists_isAlgebraic_coeff`). For a field endomorphism `σ` and the maximum `M` of
`|σ (r z)|` on a finite group of torsion points stable under doubling and the translations,
`M ^ (4 n) ≤ (∑ |σ (c i)|) * M ^ n`, so `M ≤ max 1 (∑ |σ (c i)|)`, and the conjugates of the
algebraic numbers `c i` are bounded.

No algebraic variety, model or uniformisation of a conjugate torus is used.
-/

noncomputable section

namespace New.ThetaTori

open Function Complex Module Submodule Set thetaSpace
open scoped Real

/-! ### Two lemmas on algebraic numbers -/

/-- A linear identity between algebraic-valued functions with complex coefficients holds with
algebraic coefficients. -/
lemma exists_isAlgebraic_coeff {ι X : Type*} [Fintype ι] (u : ι → X → ℂ) (b : X → ℂ) (c : ι → ℂ)
    (hu : ∀ i x, IsAlgebraic ℚ (u i x)) (hb : ∀ x, IsAlgebraic ℚ (b x))
    (h : ∀ x, ∑ i, c i * u i x = b x) :
    ∃ c' : ι → ℂ, (∀ i, IsAlgebraic ℚ (c' i)) ∧ ∀ x, ∑ i, c' i * u i x = b x := by
  let A : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ
  have hA (z : ℂ) : z ∈ A ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff
  -- a retraction of `ℂ` onto the algebraic numbers, linear over them
  obtain ⟨retr, hretr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap A ℂ)
    (LinearMap.ker_eq_bot.2 (algebraMap A ℂ).injective)
  have hretr' (a : A) : retr (a : ℂ) = a := LinearMap.congr_fun hretr a
  refine ⟨fun i ↦ (retr (c i) : ℂ), fun i ↦ (hA _).1 (retr (c i)).2, fun x ↦ ?_⟩
  have h1 : retr (∑ i, c i * u i x) = ∑ i, retr (c i) * (⟨u i x, (hA _).2 (hu i x)⟩ : A) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : c i * u i x = (⟨u i x, (hA _).2 (hu i x)⟩ : A) • c i := by
      rw [Algebra.smul_def]
      exact mul_comm _ _
    rw [h2, map_smul, smul_eq_mul, mul_comm]
  rw [h x] at h1
  have h3 : retr (b x) = (⟨b x, (hA _).2 (hb x)⟩ : A) := hretr' ⟨b x, (hA _).2 (hb x)⟩
  rw [h3] at h1
  have h4 := congrArg (algebraMap A ℂ) h1
  rw [map_sum] at h4
  simp only [map_mul] at h4
  exact h4.symm

/-- The conjugates of an algebraic number under the field endomorphisms of `ℂ` are bounded. -/
lemma exists_norm_ringHom_le_of_isAlgebraic {c : ℂ} (hc : IsAlgebraic ℚ c) :
    ∃ R : ℝ, ∀ σ : ℂ →+* ℂ, ‖σ c‖ ≤ R := by
  obtain ⟨R, hR⟩ := (((minpoly ℚ c).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨R, fun σ ↦ hR ⟨σ c, ?_, rfl⟩⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero hc.isIntegral, ?_⟩
  have h := Polynomial.aeval_algHom_apply σ.toRatAlgHom c (minpoly ℚ c)
  rw [minpoly.aeval, map_zero] at h
  exact h

lemma norm_ringHom_eq_one_of_pow_eq_one {ζ : ℂ} {k : ℕ} (hk : k ≠ 0) (hζ : ζ ^ k = 1)
    (σ : ℂ →+* ℂ) : ‖σ ζ‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) hk

lemma isAlgebraic_of_pow_eq_one {ζ : ℂ} {k : ℕ} (hk : k ≠ 0) (hζ : ζ ^ k = 1) :
    IsAlgebraic ℚ ζ :=
  (IsIntegral.of_pow (Nat.pos_of_ne_zero hk) (by rw [hζ]; exact isIntegral_one)).isAlgebraic

/-! ### The bound -/

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} {B : LatticeForm L} {χ g : V → ℂ}

/-- The absolute value of a conjugate of the value of a theta function at a torsion point depends
only on the class of the point modulo `L`. -/
lemma factorsThrough_norm_ringHom_thetaShift (h_ample : IsAmpleType B χ)
    (hg : g ∈ B.thetaSpace χ) (σ : ℂ →+* ℂ) :
    FactorsThrough (fun x : torsionPoints L ↦ ‖σ (B.thetaShift x g 0)‖)
      fun x : ↥(torsionPoints L) ↦ L.mkQ x := by
  obtain ⟨hAH, -, n, hn, hχ⟩ := h_ample
  intro x y h_mkQ
  have hxy : (x - y : V) ∈ L := SModEq.sub_mem.mp h_mkQ
  obtain ⟨m, hm, hy⟩ := y.2
  have h1 : B.thetaShift y (B.thetaShift ((x : V) - y) g) =
      exp (π * I * B.riemannForm (y : V) ((x : V) - y)) • B.thetaShift x g := by
    rw [hAH.thetaShift_thetaShift, add_sub_cancel]
  rw [thetaShift_of_mem hg hxy] at h1
  have h2 := congrFun h1 0
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at h2
  have h3 := congrArg (fun w ↦ ‖σ w‖) h2
  simp only [map_mul, norm_mul] at h3
  rw [norm_ringHom_eq_one_of_pow_eq_one hn (hχ _ hxy) σ,
    norm_ringHom_eq_one_of_pow_eq_one (k := 2 * m * 1) (by simp [hm])
      (hAH.exp_riemannForm_pow_eq_one hy (by simpa using hxy)) σ, one_mul, one_mul] at h3
  exact h3.symm

variable [IsFullRankLattice L]

/-- **Conjugates of algebraic theta values at torsion points are bounded.** Let `g` be a theta
function of ample type `(B, χ)` for a lattice `L` of full rank, whose normalised values
`B.thetaShift x g 0 = exp (-B x x / 2) * g x` at the points `x` of finite order modulo `L` are
algebraic. Then one constant bounds the absolute values of all the conjugates of all these values
under the field endomorphisms of `ℂ`. -/
theorem exists_forall_norm_ringHom_thetaShift_le (h_ample : IsAmpleType B χ)
    (hg : g ∈ B.thetaSpace χ)
    (h_alg : ∀ x : torsionPoints L, IsAlgebraic ℚ (B.thetaShift x g 0)) :
    ∃ M : ℝ, ∀ (σ : ℂ →+* ℂ) (x : torsionPoints L), ‖σ (B.thetaShift x g 0)‖ ≤ M := by
  obtain ⟨n, hn, hχn⟩ := h_ample.finite_order
  have hB : IsAppellHumbert ((4 * n) • B) (χ ^ (4 * n)) := h_ample.isAppellHumbert.nsmul _
  have h_pos : IsPosRiemann ((4 * n) • B) := h_ample.isPosRiemann.nsmul (by lia)
  obtain ⟨N, hN, hNL⟩ := hB.exists_nsmul_mem_of_mem_dualLattice
  let g₂ : V → ℂ := (g ∘ fun z ↦ (2 : ℂ) • z) ^ n
  -- `g ^ (4 n)` is a combination of translates of `g₂` by the dual lattice
  have h_span : g ^ (4 * n) ∈
      span ℂ ((fun a ↦ ((4 * n) • B).thetaShift a g₂) '' ((4 * n) • B).dualLattice) := by
    obtain rfl | hg0 := eq_or_ne g 0
    · simp [hn]
    have hg₂ : g₂ ∈ ((4 * n) • B).thetaSpace (χ ^ (4 * n)) := by
      obtain ⟨h_diff, h_per⟩ := hg
      refine ⟨by fun_prop, ?_⟩
      simp_all [g₂, mul_pow, pow_mul', ofNat_smul_eq_nsmul, nsmul_mem, ← exp_nsmul]
      intro l hl z
      left
      congr 1
      ring
    have hg₂0 : g₂ ≠ 0 :=
      pow_ne_zero n ((MulAction.surjective₀ (two_ne_zero' ℂ)).injective_comp_right.ne hg0)
    exact hB.thetaSpace_le_of_thetaShift_mem hg₂ hg₂0 _ (image_subset_iff.mp subset_span) (pow hg _)
  obtain ⟨t, ht, c, hc⟩ := (mem_span_image_iff_exists_fun ℂ).mp h_span
  -- the translations, as torsion points
  let a : t → torsionPoints L := fun i ↦ ⟨i, N, hN, hNL _ (ht i.property)⟩
  -- the value of `g₂` in degree `4 n B` is the `n`-th power of the value of `g` at the double
  have h_double (y : torsionPoints L) :
      ((4 * n) • B).thetaShift y g₂ 0 = B.thetaShift ((2 • y : torsionPoints L) : V) g 0 ^ n := by
    simp [g₂, thetaShift, ofNat_smul_eq_nsmul, mul_pow, ← exp_nsmul]
    left
    ring_nf
  let u : t → torsionPoints L → ℂ := fun i z ↦
    exp (π * I * ((4 * n) • B).riemannForm (z : V) (i : V)) *
      B.thetaShift ((2 • (z + a i) : torsionPoints L) : V) g 0 ^ n
  -- the identity at the torsion points
  have h_rel (z : torsionPoints L) : ∑ i, c i * u i z = B.thetaShift z g 0 ^ (4 * n) := by
    have h := congrArg (fun f ↦ ((4 * n) • B).thetaShift z f 0) hc
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [thetaShift_pow, Pi.pow_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c i * (exp (π * I * ((4 * n) • B).riemannForm (z : V) (i : V)) *
      B.thetaShift ((2 • (z + a i) : torsionPoints L) : V) g 0 ^ n) = _
    rw [hB.thetaShift_thetaShift, Pi.smul_apply, smul_eq_mul, ← h_double (z + a i)]
    rfl
  have h_root (i : t) (z : torsionPoints L) : ∃ k : ℕ, k ≠ 0 ∧
      exp (π * I * ((4 * n) • B).riemannForm (z : V) (i : V)) ^ k = 1 := by
    obtain ⟨m, hm, hz⟩ := z.2
    exact ⟨2 * m * N, by simp [hm, hN],
      hB.exp_riemannForm_pow_eq_one hz (hNL _ (ht i.property))⟩
  have hu_alg (i : t) (z : torsionPoints L) : IsAlgebraic ℚ (u i z) := by
    obtain ⟨k, hk, hζ⟩ := h_root i z
    exact (isAlgebraic_of_pow_eq_one hk hζ).mul ((h_alg _).pow n)
  -- algebraic coefficients
  obtain ⟨c', hc'_alg, hc'⟩ := exists_isAlgebraic_coeff u (fun z ↦ B.thetaShift z g 0 ^ (4 * n)) c
    hu_alg (fun z ↦ (h_alg z).pow _) h_rel
  choose R hR using fun i ↦ exists_norm_ringHom_le_of_isAlgebraic (hc'_alg i)
  refine ⟨max 1 (∑ i, R i), fun σ ⟨x, m, hm, hx⟩ ↦ ?_⟩
  -- `H`: the points killed by `N * m` modulo `L`
  let H : Submodule ℤ (torsionPoints L) := L.comap ((N * m) • (torsionPoints L).subtype)
  let φ : torsionPoints L → ℝ := fun z ↦ ‖σ (B.thetaShift z g 0)‖
  have h_fin : (range fun z : H ↦ φ z).Finite :=
    finite_range_nsmul_torsion (mul_ne_zero hN hm)
      (factorsThrough_norm_ringHom_thetaShift h_ample hg σ)
  have h_ne : (range fun z : H ↦ φ z).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  obtain ⟨z₀, hz₀⟩ := h_ne.csSup_mem h_fin
  have hz₀' : φ z₀ = sSup (range fun z : H ↦ φ z) := hz₀
  have h_le (z : torsionPoints L) (hz : z ∈ H) : φ z ≤ φ z₀ := by
    rw [hz₀']
    exact le_csSup h_fin.bddAbove ⟨⟨z, hz⟩, rfl⟩
  have h_main : φ z₀ ^ (4 * n) ≤ (∑ i, R i) * φ z₀ ^ n := by
    have h := congrArg (fun w ↦ ‖σ w‖) (hc' z₀)
    simp only [map_sum, map_mul, map_pow, norm_pow] at h
    change _ = φ z₀ ^ (4 * n) at h
    rw [← h, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    obtain ⟨k, hk, hζ⟩ := h_root i z₀
    rw [norm_mul]
    change ‖σ (c' i)‖ * ‖σ (exp (π * I * ((4 * n) • B).riemannForm ((z₀ : torsionPoints L) : V)
      (i : V)) * B.thetaShift ((2 • ((z₀ : torsionPoints L) + a i) : torsionPoints L) : V) g 0 ^ n)‖
      ≤ _
    rw [map_mul, norm_mul, norm_ringHom_eq_one_of_pow_eq_one hk hζ σ, one_mul, map_pow, norm_pow]
    have ha : a i ∈ H := by simp [a, H, mul_nsmul, nsmul_mem (hNL _ (ht i.property))]
    exact mul_le_mul (hR i σ)
      (pow_le_pow_left₀ (norm_nonneg _) (h_le _ (nsmul_mem (add_mem z₀.property ha) 2)) n)
      (by positivity) ((norm_nonneg _).trans (hR i σ))
  have hx_H : (⟨x, m, hm, hx⟩ : torsionPoints L) ∈ H := by simp [H, mul_smul, nsmul_mem, hx]
  refine (h_le _ hx_H).trans ?_
  obtain hM | hM := le_or_gt (φ z₀) 1
  · exact le_max_of_le_left hM
  · refine le_max_of_le_right ?_
    have h_split : φ z₀ ^ (4 * n) = φ z₀ ^ (3 * n) * φ z₀ ^ n := by
      rw [← pow_add]
      congr 1
      ring
    rw [h_split] at h_main
    have h3 : φ z₀ ^ (3 * n) ≤ ∑ i, R i :=
      le_of_mul_le_mul_right h_main (pow_pos (zero_lt_one.trans hM) n)
    exact (le_self_pow₀ hM.le (by simp [hn])).trans h3

end New.ThetaTori

end
