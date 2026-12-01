import Lib.CM.Integrality.ThetaExponentNormalForm
import Lib.General.Algebra.SeriesCongruences

/-!
# The Exponential Chart from `[p]`-Multiplication in Scaled Formal Parameters

Given integral non-linear `[p]`-multiplication terms `N : σ → MvPowerSeries σ (valRingCp p)` of
order `≥ 2`, the functional equation `Y_j(p z) = p · (Y_j(z) + N_j(Y(z)))` with linear part `z_j`
has a unique solution (`exists_chart`), which is integral
(`norm_coeff_le_one_of_functionalEquation`), equivariant under diagonal similitudes
(`rescale_eq_smul_of_functionalEquation`), and satisfies the modulo-`p` Frobenius recurrence
(`dvd_sub_of_functionalEquation`).
-/

namespace New.Raynaud

open MvPowerSeries

section Agree

variable {σ τ A : Type*} [CommRing A]

private def AgreeUpTo (n : ℕ) (f f' : MvPowerSeries σ A) : Prop :=
  ∀ d : σ →₀ ℕ, d.degree ≤ n → coeff d f = coeff d f'

private theorem AgreeUpTo.mul {n : ℕ} {f f' g g' : MvPowerSeries σ A} (hf : AgreeUpTo n f f')
    (hg : AgreeUpTo n g g') : AgreeUpTo n (f * g) (f' * g') := by
  classical
  intro d hd
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hdeg : x.1.degree + x.2.degree = d.degree := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  rw [hf x.1 (by omega), hg x.2 (by omega)]

private theorem AgreeUpTo.mul_succ {n : ℕ} {f f' g g' : MvPowerSeries σ A}
    (hf0 : constantCoeff f = 0) (hf0' : constantCoeff f' = 0)
    (hg0 : constantCoeff g = 0) (hg0' : constantCoeff g' = 0)
    (hf : AgreeUpTo n f f') (hg : AgreeUpTo n g g') : AgreeUpTo (n + 1) (f * g) (f' * g') := by
  classical
  intro d hd
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hdeg : x.1.degree + x.2.degree = d.degree := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  by_cases hx1 : x.1 = 0
  · rw [hx1, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hf0, hf0',
      zero_mul, zero_mul]
  by_cases hx2 : x.2 = 0
  · rw [hx2, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hg0, hg0',
      mul_zero, mul_zero]
  have h1 : 0 < x.1.degree := Nat.pos_of_ne_zero fun h0 ↦ hx1 ((Finsupp.degree_eq_zero_iff _).1 h0)
  have h2 : 0 < x.2.degree := Nat.pos_of_ne_zero fun h0 ↦ hx2 ((Finsupp.degree_eq_zero_iff _).1 h0)
  rw [hf x.1 (by omega), hg x.2 (by omega)]

private theorem AgreeUpTo.pow {n : ℕ} {f f' : MvPowerSeries σ A} (hf : AgreeUpTo n f f') (k : ℕ) :
    AgreeUpTo n (f ^ k) (f' ^ k) := by
  induction k with
  | zero => intro d _; rw [pow_zero, pow_zero]
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hf

private theorem agreeUpTo_prod {n : ℕ} (e : σ →₀ ℕ) {Z Z' : σ → MvPowerSeries τ A}
    (h : ∀ i, AgreeUpTo n (Z i) (Z' i)) :
    AgreeUpTo n (e.prod fun i k ↦ Z i ^ k) (e.prod fun i k ↦ Z' i ^ k) := by
  classical
  rw [Finsupp.prod, Finsupp.prod]
  induction e.support using Finset.induction_on with
  | empty => intro d _; rw [Finset.prod_empty, Finset.prod_empty]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ((h i).pow _).mul ih

private theorem constantCoeff_prod_eq_zero {e : σ →₀ ℕ} (he : e ≠ 0)
    {Z : σ → MvPowerSeries τ A} (hZ : ∀ i, constantCoeff (Z i) = 0) :
    constantCoeff (e.prod fun i k ↦ Z i ^ k) = 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 he
  have hi' : e i ≠ 0 := by simpa using hi
  rw [Finsupp.prod, map_prod]
  refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi') ?_
  rw [map_pow, hZ, zero_pow hi']

private theorem agreeUpTo_prod_succ {n : ℕ} {e : σ →₀ ℕ} (he : 2 ≤ e.degree)
    {Z Z' : σ → MvPowerSeries τ A}
    (hZ0 : ∀ i, constantCoeff (Z i) = 0) (hZ0' : ∀ i, constantCoeff (Z' i) = 0)
    (h : ∀ i, AgreeUpTo n (Z i) (Z' i)) :
    AgreeUpTo (n + 1) (e.prod fun i k ↦ Z i ^ k) (e.prod fun i k ↦ Z' i ^ k) := by
  classical
  have hne : e ≠ 0 := by rintro rfl; simp at he
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
  have hi' : 1 ≤ e i := Nat.one_le_iff_ne_zero.2 (by simpa using hi)
  obtain ⟨e', he'⟩ : ∃ e' : σ →₀ ℕ, e = Finsupp.single i 1 + e' := by
    refine ⟨e - Finsupp.single i 1, ?_⟩
    ext j
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hj
    · subst hj; omega
    · omega
  have he'0 : e' ≠ 0 := by
    rintro rfl
    rw [add_zero] at he'
    rw [he', Finsupp.degree_single] at he
    omega
  have hprod : ∀ W : σ → MvPowerSeries τ A,
      e.prod (fun j k ↦ W j ^ k) = W i * e'.prod (fun j k ↦ W j ^ k) := by
    intro W
    rw [he', Finsupp.prod_add_index' (fun j ↦ pow_zero (W j)) (fun j k l ↦ pow_add (W j) k l),
      Finsupp.prod_single_index (h := fun j k ↦ W j ^ k) (pow_zero _), pow_one]
  rw [hprod Z, hprod Z']
  exact AgreeUpTo.mul_succ (hZ0 i) (hZ0' i) (constantCoeff_prod_eq_zero he'0 hZ0)
    (constantCoeff_prod_eq_zero he'0 hZ0') (h i) (agreeUpTo_prod e' h)

private theorem agreeUpTo_subst_succ {n : ℕ} (F : MvPowerSeries σ A)
    (hF : ∀ e : σ →₀ ℕ, e.degree < 2 → coeff e F = 0) {Z Z' : σ → MvPowerSeries τ A}
    (hZ : HasSubst Z) (hZ' : HasSubst Z') (hZ0 : ∀ i, constantCoeff (Z i) = 0)
    (hZ0' : ∀ i, constantCoeff (Z' i) = 0) (h : ∀ i, AgreeUpTo n (Z i) (Z' i)) :
    AgreeUpTo (n + 1) (F.subst Z) (F.subst Z') := by
  intro d hd
  rw [coeff_subst hZ, coeff_subst hZ']
  refine finsum_congr fun e ↦ ?_
  by_cases he : e.degree < 2
  · rw [hF e he, zero_smul, zero_smul]
  · rw [agreeUpTo_prod_succ (by omega) hZ0 hZ0' h d hd]

private def truncDeg (n : ℕ) (f : MvPowerSeries σ A) : MvPowerSeries σ A :=
  fun d ↦ if d.degree ≤ n then f d else 0

private theorem agreeUpTo_truncDeg (n : ℕ) (f : MvPowerSeries σ A) : AgreeUpTo n (truncDeg n f) f := by
  intro d hd
  change (if d.degree ≤ n then f d else 0) = f d
  rw [ite_eq_left hd]

private theorem constantCoeff_truncDeg (n : ℕ) (f : MvPowerSeries σ A) :
    constantCoeff (truncDeg n f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  exact agreeUpTo_truncDeg n f 0 (by simp)

end Agree

section Chart

variable {σ : Type} {p : ℕ} [Fact p.Prime]

private theorem norm_pow_sub_one_eq_one {k : ℕ} (hk : 1 ≤ k) : ‖(p : ℂ_[p]) ^ k - 1‖ = 1 := by
  have hp1 : ‖(p : ℂ_[p])‖ < 1 := norm_p_lt_one
  have hlt : ‖(p : ℂ_[p]) ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp1 (by omega)
  refine le_antisymm ?_ ?_
  · have h1 := IsUltrametricDist.norm_add_le_max ((p : ℂ_[p]) ^ k) (-1)
    rw [norm_neg, norm_one, ← sub_eq_add_neg] at h1
    exact h1.trans (max_le hlt.le le_rfl)
  · have h1 := IsUltrametricDist.norm_add_le_max ((p : ℂ_[p]) ^ k - 1) (-(p : ℂ_[p]) ^ k)
    rw [norm_neg, show (p : ℂ_[p]) ^ k - 1 + -(p : ℂ_[p]) ^ k = -1 by ring, norm_neg, norm_one] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 hlt)

private theorem prod_natCast_pow (d : σ →₀ ℕ) :
    (d.prod fun _ k ↦ (p : ℂ_[p]) ^ k) = (p : ℂ_[p]) ^ d.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

private theorem coeff_of_functionalEquation {Y NY : MvPowerSeries σ ℂ_[p]}
    (hfe : rescale (fun _ ↦ (p : ℂ_[p])) Y = (p : ℂ_[p]) • (Y + NY)) {d : σ →₀ ℕ} {n : ℕ}
    (hd : d.degree = n + 1) : ((p : ℂ_[p]) ^ n - 1) * coeff d Y = coeff d NY := by
  have hpC : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 := congrArg (coeff d) hfe
  rw [coeff_rescale, prod_natCast_pow, hd, coeff_smul, map_add] at h1
  apply mul_left_cancel₀ hpC
  linear_combination h1

/-- A nonlinear integral substitution in centred series uses only
coefficients of smaller degree. If these are integral, its next
homogeneous component is integral as well. -/
theorem norm_coeff_nonlinear_subst {τ : Type} [Finite σ]
    (N : MvPowerSeries σ (valRingCp p)) (hN : ∀ e, e.degree < 2 → coeff e N = 0)
    (Y : σ → MvPowerSeries τ ℂ_[p]) (hY : ∀ j, constantCoeff (Y j) = 0)
    {n : ℕ} (h : ∀ j (e : τ →₀ ℕ), e.degree ≤ n → ‖coeff e (Y j)‖ ≤ 1)
    (d : τ →₀ ℕ) (hd : d.degree ≤ n + 1) : ‖coeff d ((seriesToCp N).subst Y)‖ ≤ 1 := by
  let T : σ → MvPowerSeries τ (valRingCp p) := fun j e ↦
    if he : e.degree ≤ n then ⟨Y j e, h j e he⟩ else 0
  have hT (j) : AgreeUpTo n (seriesToCp (T j)) (Y j) := by
    intro e he
    change (((if he : e.degree ≤ n then ⟨Y j e, h j e he⟩ else 0 : valRingCp p)) : ℂ_[p]) = _
    rw [dite_eq_left he]
    rfl
  have h0 (j) : constantCoeff (T j) = 0 := by
    apply Subtype.ext
    exact (hT j 0 (by simp)).trans (hY j)
  have h0' (j) : constantCoeff (seriesToCp (T j)) = 0 := congrArg Subtype.val (h0 j)
  have hlow (e) (he : e.degree < 2) : coeff e (seriesToCp N) = 0 := congrArg Subtype.val (hN e he)
  have hsub := agreeUpTo_subst_succ (seriesToCp N) hlow (hasSubst_of_constantCoeff_zero h0')
    (hasSubst_of_constantCoeff_zero hY) h0' hY hT d hd
  rw [← hsub, ← map_subst (hasSubst_of_constantCoeff_zero h0) N]
  exact (coeff d (N.subst T)).property

open Matrix in
/-- The coefficient of an integral endomorphism in a fixed degree is
its tangent matrix on that jet, up to an integral vector whenever the
lower jets are integral. Multiplication by the tangent determinant
clears the denominator even when the eigenvalue differences are nonunits. -/
theorem norm_det_mul_coeff_of_end {ι τ : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → MvPowerSeries ι (valRingCp p)) (T : ι → MvPowerSeries τ ℂ_[p])
    (hT : ∀ j, constantCoeff (T j) = 0) {n : ℕ}
    (hsmall : ∀ j (e : τ →₀ ℕ), e.degree ≤ n → ‖coeff e (T j)‖ ≤ 1)
    {d : τ →₀ ℕ} (hd : d.degree = n + 1) (eigen : valRingCp p)
    (hact : ∀ j, (eigen : ℂ_[p]) * coeff d (T j) = coeff d ((seriesToCp (F j)).subst T))
    (j : ι) : let A := Matrix.diagonal (fun _ : ι ↦ eigen) -
        Matrix.of (fun u i ↦ coeff (Finsupp.single i 1) (F u))
      ‖(A.det : ℂ_[p])‖ * ‖coeff d (T j)‖ ≤ 1 := by
  classical
  let φ := (valRingCp p).subtype
  let D : Matrix ι ι (valRingCp p) := .of fun u i ↦ coeff (Finsupp.single i 1) (F u)
  let L (u) := ∑ i, C (D u i) * X i
  let N (u) := F u - C (constantCoeff (F u)) - L u
  have hN u (e : ι →₀ ℕ) (he : e.degree < 2) : coeff e (N u) = 0 := by
    by_cases he0 : e = 0
    · subst e
      simp [N, L, coeff_zero_eq_constantCoeff_apply]
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp he0
    obtain ⟨e', he'⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (show e i ≠ 0 by simpa using hi)))
    have hz : e'.degree = 0 := by rw [he', map_add, Finsupp.degree_single] at he; omega
    rw [e'.degree_eq_zero_iff.mp hz, add_zero] at he'
    subst e
    simp [N, L, D, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero)]
  let v (u) := coeff d (T u)
  let b (u) : valRingCp p := ⟨coeff d ((seriesToCp (N u)).subst T),
    norm_coeff_nonlinear_subst (N u) (hN u) T hT hsmall d hd.le⟩
  let A := Matrix.diagonal (fun _ : ι ↦ eigen) - D
  have hS := hasSubst_of_constantCoeff_zero hT
  let ρ := (substAlgHom hS).toRingHom.comp (show MvPowerSeries ι (valRingCp p) →+* MvPowerSeries ι ℂ_[p] from seriesToCp)
  have hρ (u) : ρ (L u) = ∑ i, C (φ (D u i)) * T i := by
    simp [L, ρ, φ, seriesToCp, subst_mul hS, subst_X hS]
  have hconst (a : valRingCp p) : ρ (C a) = C (φ a) := by simp [ρ, seriesToCp, φ]
  have hd0 : d ≠ 0 := by intro h; simp [h] at hd
  have hab : A.map φ *ᵥ v = φ ∘ b := by
    ext u
    change _ = coeff d ((seriesToCp (N u)).subst T)
    rw [← substAlgHom_apply hS]
    change _ = coeff d (ρ (N u))
    rw [show N u = F u - C (constantCoeff (F u)) - L u from rfl, ρ.map_sub, ρ.map_sub, hconst, hρ,
      map_sub, map_sub, coeff_C_of_ne_zero hd0, sub_zero, map_sum]
    change _ = coeff d ((substAlgHom hS) (seriesToCp (F u))) - _
    rw [substAlgHom_apply]
    rw [← hact]
    simp [A, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      sub_mul, Finset.sum_sub_distrib, coeff_C_mul, v, φ]
    rw [Finset.sum_eq_single u (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]
    simp
  change φ.mapMatrix A *ᵥ v = φ ∘ b at hab
  have hadj := φ.map_mulVec A.adjugate b j
  change φ ((A.adjugate *ᵥ b) j) = (φ.mapMatrix A.adjugate *ᵥ (φ ∘ b)) j at hadj
  rw [φ.map_adjugate, ← hab, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, ← φ.map_det] at hadj
  change ‖φ A.det‖ * ‖v j‖ ≤ 1
  rw [← norm_mul, ← hadj]
  exact ((A.adjugate *ᵥ b) j).property

/-- **The chart is integral.** Let `N_j` be integral series without terms of degree `< 2`, and
`Y_j` series over `ℂ_p` without constant terms, integral in degree one, with
`Y_j(p z) = p · (Y_j(z) + N_j(Y(z)))`. Then the `Y_j` are integral. -/
theorem norm_coeff_le_one_of_functionalEquation [Finite σ] (N : σ → MvPowerSeries σ (valRingCp p))
    (hN : ∀ j (e : σ →₀ ℕ), e.degree < 2 → coeff e (N j) = 0) (Y : σ → MvPowerSeries σ ℂ_[p])
    (hY0 : ∀ j, constantCoeff (Y j) = 0) (hY1 : ∀ j (d : σ →₀ ℕ), d.degree ≤ 1 → ‖coeff d (Y j)‖ ≤ 1)
    (hfe : ∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (Y j) =
      (p : ℂ_[p]) • (Y j + (seriesToCp (N j)).subst Y)) (j : σ) (d : σ →₀ ℕ) :
    ‖coeff d (Y j)‖ ≤ 1 := by
  have key : ∀ n : ℕ, ∀ j (d : σ →₀ ℕ), d.degree ≤ n → ‖coeff d (Y j)‖ ≤ 1 := by
    intro n
    induction n with
    | zero => exact fun j d hd ↦ hY1 j d (by omega)
    | succ n ih =>
      intro j d hd
      by_cases hd' : d.degree ≤ n
      · exact ih j d hd'
      have hdeg : d.degree = n + 1 := by omega
      rcases Nat.eq_zero_or_pos n with hn | hn
      · exact hY1 j d (by omega)
      have h4 := coeff_of_functionalEquation (hfe j) hdeg
      have h5 := norm_coeff_nonlinear_subst (N j) (hN j) Y hY0 ih d hd
      rwa [← h4, norm_mul, norm_pow_sub_one_eq_one hn, one_mul] at h5
  exact key d.degree j d le_rfl

/-- A strict solution of the multiplication equation is determined by its linear part. -/
theorem eq_of_functionalEquation [Finite σ] (N : σ → MvPowerSeries σ ℂ_[p])
    (hN : ∀ j (e : σ →₀ ℕ), e.degree < 2 → coeff e (N j) = 0) (Y Y' : σ → MvPowerSeries σ ℂ_[p])
    (hY0 : ∀ j, constantCoeff (Y j) = 0) (hY0' : ∀ j, constantCoeff (Y' j) = 0)
    (hlin : ∀ j (d : σ →₀ ℕ), d.degree ≤ 1 → coeff d (Y j) = coeff d (Y' j))
    (hfe : ∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (Y j) = (p : ℂ_[p]) • (Y j + (N j).subst Y))
    (hfe' : ∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (Y' j) = (p : ℂ_[p]) • (Y' j + (N j).subst Y')) :
    Y = Y' := by
  have hYs : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  have hYs' : HasSubst Y' := hasSubst_of_constantCoeff_zero hY0'
  have key : ∀ n : ℕ, ∀ j, AgreeUpTo n (Y j) (Y' j) := by
    intro n
    induction n with
    | zero => exact fun j d hd ↦ hlin j d (by omega)
    | succ n ih =>
      intro j d hd
      by_cases hd' : d.degree ≤ n
      · exact ih j d hd'
      have hdeg : d.degree = n + 1 := by omega
      rcases Nat.eq_zero_or_pos n with hn | hn
      · exact hlin j d (by omega)
      have h1 := coeff_of_functionalEquation (hfe j) hdeg
      have h2 := coeff_of_functionalEquation (hfe' j) hdeg
      have h3 : coeff d ((N j).subst Y) = coeff d ((N j).subst Y') :=
        agreeUpTo_subst_succ (N j) (hN j) hYs hYs' hY0 hY0' ih d hd
      have hne : (p : ℂ_[p]) ^ n - 1 ≠ 0 :=
        norm_pos_iff.1 (by rw [norm_pow_sub_one_eq_one hn]; norm_num)
      apply mul_left_cancel₀ hne
      rw [h1, h2, h3]
  funext j
  ext d
  exact key d.degree j d le_rfl

/-- Rescaling a substitution. -/
theorem rescale_subst_eq (a : σ → ℂ_[p]) {Z : σ → MvPowerSeries σ ℂ_[p]} (hZ : HasSubst Z)
    (Q : MvPowerSeries σ ℂ_[p]) : rescale a (Q.subst Z) = Q.subst fun i ↦ rescale a (Z i) := by
  rw [rescale_eq_subst, subst_comp_subst_apply hZ (HasSubst.smul_X a)]
  apply congrArg (fun z : σ → MvPowerSeries σ ℂ_[p] ↦ Q.subst z)
  funext i
  rw [rescale_eq_subst]

/-- Substituting into a rescaled series. -/
theorem subst_rescale_eq (a : σ → ℂ_[p]) {Z : σ → MvPowerSeries σ ℂ_[p]} (hZ : HasSubst Z)
    (Q : MvPowerSeries σ ℂ_[p]) : (rescale a Q).subst Z = Q.subst fun i ↦ a i • Z i := by
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X a) hZ]
  apply congrArg (fun z : σ → MvPowerSeries σ ℂ_[p] ↦ Q.subst z)
  funext i
  change (a i • X i).subst Z = a i • Z i
  rw [subst_smul hZ, subst_X hZ]

/-- **The chart is equivariant.** If `N_j(a X) = a_j · N_j(X)` for a diagonal `a` with non-zero
entries, and the chart has linear part `z_j`, then `Y_j(a z) = a_j · Y_j(z)`. -/
theorem rescale_eq_smul_of_functionalEquation [Finite σ] [DecidableEq σ]
    (N : σ → MvPowerSeries σ ℂ_[p])
    (hN : ∀ j (e : σ →₀ ℕ), e.degree < 2 → coeff e (N j) = 0) (Y : σ → MvPowerSeries σ ℂ_[p])
    (hY0 : ∀ j, constantCoeff (Y j) = 0)
    (hlin : ∀ j (d : σ →₀ ℕ), d.degree ≤ 1 → coeff d (Y j) = coeff d (X j : MvPowerSeries σ ℂ_[p]))
    (hfe : ∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (Y j) = (p : ℂ_[p]) • (Y j + (N j).subst Y))
    (a : σ → ℂ_[p]) (ha : ∀ i, a i ≠ 0) (hNa : ∀ j, rescale a (N j) = a j • N j) (j : σ) :
    rescale a (Y j) = a j • Y j := by
  set Y' : σ → MvPowerSeries σ ℂ_[p] := fun i ↦ (a i)⁻¹ • rescale a (Y i) with hY'
  have hY0' : ∀ i, constantCoeff (Y' i) = 0 := fun i ↦ by
    rw [hY', ← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_rescale_mv, hY0, mul_zero]
  have hYs : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  have hYs' : HasSubst Y' := hasSubst_of_constantCoeff_zero hY0'
  have hresc : ∀ i, rescale a (Y i) = a i • Y' i := fun i ↦ by
    rw [hY', smul_smul, mul_inv_cancel₀ (ha i), one_smul]
  have hlin' : ∀ i (d : σ →₀ ℕ), d.degree ≤ 1 → coeff d (Y i) = coeff d (Y' i) := by
    intro i d hd
    rw [hY', coeff_smul, coeff_rescale, hlin i d hd, coeff_X]
    by_cases hdi : d = Finsupp.single i 1
    · rw [ite_eq_left hdi, hdi, Finsupp.prod_single_index (h := fun s m ↦ a s ^ m) (pow_zero _),
        pow_one, mul_one, inv_mul_cancel₀ (ha i)]
    · rw [ite_eq_right hdi, mul_zero, mul_zero]
  have hfe' : ∀ i, rescale (fun _ ↦ (p : ℂ_[p])) (Y' i) = (p : ℂ_[p]) • (Y' i + (N i).subst Y') := by
    intro i
    have h1 : rescale (fun _ ↦ (p : ℂ_[p])) (Y' i) =
        (a i)⁻¹ • rescale a (rescale (fun _ ↦ (p : ℂ_[p])) (Y i)) := by
      ext d
      rw [hY', coeff_rescale, coeff_smul, coeff_smul, coeff_rescale, coeff_rescale, coeff_rescale]
      ring
    have h2 : rescale a ((N i).subst Y) = a i • (N i).subst Y' := by
      rw [rescale_subst_eq a hYs, show (fun k ↦ rescale a (Y k)) = fun k ↦ a k • Y' k from
        funext hresc, ← subst_rescale_eq a hYs', hNa, subst_smul hYs']
    have h3 : rescale a ((p : ℂ_[p]) • (Y i + (N i).subst Y)) =
        (p : ℂ_[p]) • (rescale a (Y i) + rescale a ((N i).subst Y)) := by
      ext d
      rw [coeff_rescale, coeff_smul, coeff_smul, map_add, map_add, coeff_rescale, coeff_rescale]
      ring
    rw [h1, hfe i, h3, h2, hresc i]
    have hai := ha i
    ext d
    simp only [coeff_smul, map_add]
    field_simp
  have hYY' := eq_of_functionalEquation N hN Y Y' hY0 hY0' hlin' hfe hfe'
  rw [hresc j, ← hYY']

private theorem coeff_pow_eq_zero_of_degree_le_one {A : Type*} [CommRing A] {f : MvPowerSeries σ A}
    (hf : constantCoeff f = 0) {k : ℕ} (hk : 2 ≤ k) {d : σ →₀ ℕ} (hd : d.degree ≤ 1) :
    coeff d (f ^ k) = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h0 : ∀ g : MvPowerSeries σ A, constantCoeff g = 0 → AgreeUpTo 0 g 0 := by
    intro g hg e he
    have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
    rw [he0, coeff_zero_eq_constantCoeff_apply, hg, map_zero]
  have hk0 : constantCoeff (f ^ k') = 0 := by rw [map_pow, hf, zero_pow (by omega)]
  have h1 := AgreeUpTo.mul_succ hk0 (map_zero _) hf (map_zero _) (h0 _ hk0) (h0 _ hf) d (by omega)
  rw [pow_succ, h1, mul_zero, map_zero]

/-- **The recurrence of the chart modulo `p`.** If `N_j = -X_{pred j} ^ (q j) + p · N'_j` with
`q j ≥ 2` and the chart has linear part `z_j`, then `Y_j ≡ z_j + Y_{pred j} ^ (q j)` modulo `p`. -/
theorem dvd_sub_of_functionalEquation [Finite σ] [DecidableEq σ]
    (N N' : σ → MvPowerSeries σ (valRingCp p)) (pred : σ → σ) (q : σ → ℕ) (hq : ∀ j, 2 ≤ q j)
    (hNN' : ∀ j, N j = -X (pred j) ^ q j + (p : valRingCp p) • N' j)
    (Y : σ → MvPowerSeries σ (valRingCp p)) (hY0 : ∀ j, constantCoeff (Y j) = 0)
    (hlin : ∀ j (d : σ →₀ ℕ), d.degree ≤ 1 →
      coeff d (Y j) = coeff d (X j : MvPowerSeries σ (valRingCp p)))
    (hfe : ∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (seriesToCp (Y j)) =
      (p : ℂ_[p]) • (seriesToCp (Y j) + (seriesToCp (N j)).subst fun i ↦ seriesToCp (Y i)))
    (j : σ) :
    C (p : valRingCp p) ∣ Y j - (X j + Y (pred j) ^ q j) := by
  have hYs : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  refine C_dvd_iff_forall_dvd_coeff.2 fun d ↦ ?_
  rw [map_sub, map_add]
  by_cases hd : d.degree ≤ 1
  · rw [hlin j d hd, coeff_pow_eq_zero_of_degree_le_one (hY0 _) (hq j) hd, add_zero, sub_self]
    exact dvd_zero _
  obtain ⟨n, hn⟩ : ∃ n, d.degree = n + 1 := ⟨d.degree - 1, by omega⟩
  have hX : coeff d (X j : MvPowerSeries σ (valRingCp p)) = 0 := by
    rw [coeff_X, ite_eq_right]
    rintro rfl
    rw [Finsupp.degree_single] at hd
    omega
  have h1 := coeff_of_functionalEquation (hfe j) hn
  have h2 : (seriesToCp (N j)).subst (fun i ↦ seriesToCp (Y i)) = seriesToCp ((N j).subst Y) :=
    (map_subst hYs _).symm
  have h3 : (N j).subst Y = -Y (pred j) ^ q j + (p : valRingCp p) • (N' j).subst Y := by
    rw [hNN', ← coe_substAlgHom hYs, map_add, map_neg, map_pow, map_smul, coe_substAlgHom hYs,
      subst_X hYs]
  have h4 : ((p : valRingCp p) ^ n - 1) * coeff d (Y j) =
      -coeff d (Y (pred j) ^ q j) + (p : valRingCp p) * coeff d ((N' j).subst Y) := by
    apply Subtype.ext
    have h5 : coeff d (seriesToCp ((N j).subst Y)) =
        -((coeff d (Y (pred j) ^ q j) : valRingCp p) : ℂ_[p]) +
          (p : ℂ_[p]) * ((coeff d ((N' j).subst Y) : valRingCp p) : ℂ_[p]) := by
      rw [h3]
      change ((coeff d (-Y (pred j) ^ q j + (p : valRingCp p) • (N' j).subst Y) :
        valRingCp p) : ℂ_[p]) = _
      rw [map_add, map_neg, coeff_smul]
      push_cast
      rfl
    rw [h2, h5] at h1
    push_cast
    exact h1
  rw [hX, zero_add]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine ⟨(p : valRingCp p) ^ n' * coeff d (Y j) - coeff d ((N' j).subst Y), ?_⟩
  linear_combination (-1 : valRingCp p) * h4

private theorem coeff_subst_eq_zero_of_degree_le_one {A : Type*} [CommRing A] [Finite σ]
    (F : MvPowerSeries σ A) (hF : ∀ e : σ →₀ ℕ, e.degree < 2 → coeff e F = 0)
    {Z : σ → MvPowerSeries σ A} (hZ0 : ∀ i, constantCoeff (Z i) = 0) {d : σ →₀ ℕ}
    (hd : d.degree ≤ 1) :
    coeff d (F.subst Z) = 0 := by
  classical
  have hZ : HasSubst Z := hasSubst_of_constantCoeff_zero hZ0
  rw [coeff_subst hZ]
  refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
  by_cases he : e.degree < 2
  · rw [hF e he, zero_smul]
  · have hne : e ≠ 0 := by rintro rfl; simp at he
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
    have hi' : 1 ≤ e i := Nat.one_le_iff_ne_zero.2 (by simpa using hi)
    obtain ⟨e', he'⟩ : ∃ e' : σ →₀ ℕ, e = Finsupp.single i 1 + e' := by
      refine ⟨e - Finsupp.single i 1, ?_⟩
      ext j
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hj
      · subst hj; omega
      · omega
    have he'0 : e' ≠ 0 := by
      rintro rfl
      rw [add_zero] at he'
      rw [he', Finsupp.degree_single] at he
      omega
    have h0 : ∀ g : MvPowerSeries σ A, constantCoeff g = 0 → AgreeUpTo 0 g 0 := by
      intro g hg x hx
      have hx0 : x = 0 := (Finsupp.degree_eq_zero_iff x).1 (by omega)
      rw [hx0, coeff_zero_eq_constantCoeff_apply, hg, map_zero]
    have h1 := AgreeUpTo.mul_succ (hZ0 i) (map_zero _) (constantCoeff_prod_eq_zero he'0 hZ0)
      (map_zero _) (h0 _ (hZ0 i)) (h0 _ (constantCoeff_prod_eq_zero he'0 hZ0)) d (by omega)
    rw [he', Finsupp.prod_add_index' (fun j ↦ pow_zero (Z j)) (fun j k l ↦ pow_add (Z j) k l),
      Finsupp.prod_single_index (h := fun j k ↦ Z j ^ k) (pow_zero _), pow_one, h1, mul_zero,
      map_zero, smul_zero]

private noncomputable def chartCoeff [DecidableEq σ] (N : σ → MvPowerSeries σ ℂ_[p]) (d : σ →₀ ℕ)
    (j : σ) : ℂ_[p] :=
  if d.degree ≤ 1 then coeff d (X j : MvPowerSeries σ ℂ_[p])
  else ((p : ℂ_[p]) ^ (d.degree - 1) - 1)⁻¹ *
    coeff d ((N j).subst fun i ↦
      (fun e ↦ if _h : e.degree < d.degree then chartCoeff N e i else 0 : MvPowerSeries σ ℂ_[p]))
termination_by d.degree
decreasing_by exact _h

/-- **The chart exists.** For series `N_j` without terms of degree `< 2` there is a family `Y_j`
without constant terms, with linear part `z_j`, satisfying `Y_j(p z) = p · (Y_j(z) + N_j(Y(z)))`. -/
theorem exists_chart [Finite σ] [DecidableEq σ] (N : σ → MvPowerSeries σ ℂ_[p])
    (hN : ∀ j (e : σ →₀ ℕ), e.degree < 2 → coeff e (N j) = 0) :
    ∃ Y : σ → MvPowerSeries σ ℂ_[p], (∀ j, constantCoeff (Y j) = 0) ∧
      (∀ j (d : σ →₀ ℕ), d.degree ≤ 1 → coeff d (Y j) = coeff d (X j : MvPowerSeries σ ℂ_[p])) ∧
      ∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (Y j) = (p : ℂ_[p]) • (Y j + (N j).subst Y) := by
  let Y : σ → MvPowerSeries σ ℂ_[p] := fun j d ↦ chartCoeff N d j
  have hlin : ∀ j (d : σ →₀ ℕ), d.degree ≤ 1 →
      coeff d (Y j) = coeff d (X j : MvPowerSeries σ ℂ_[p]) := by
    intro j d hd
    change chartCoeff N d j = _
    rw [chartCoeff, ite_eq_left hd]
  have hY0 : ∀ j, constantCoeff (Y j) = 0 := fun j ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, hlin j 0 (by simp), coeff_zero_eq_constantCoeff_apply,
      constantCoeff_X]
  have hYs : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  refine ⟨Y, hY0, hlin, fun j ↦ ?_⟩
  ext d
  rw [coeff_rescale, prod_natCast_pow, coeff_smul, map_add]
  by_cases hd : d.degree ≤ 1
  · rw [coeff_subst_eq_zero_of_degree_le_one (N j) (hN j) hY0 hd, add_zero]
    rcases Nat.eq_zero_or_pos d.degree with h0 | h0
    · have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 h0
      rw [hd0, coeff_zero_eq_constantCoeff_apply, hY0, mul_zero, mul_zero]
    · rw [show d.degree = 1 by omega, pow_one]
  · obtain ⟨n, hn⟩ : ∃ n, d.degree = n + 1 := ⟨d.degree - 1, by omega⟩
    have hn1 : 1 ≤ n := by omega
    have hne : (p : ℂ_[p]) ^ n - 1 ≠ 0 :=
      norm_pos_iff.1 (by rw [norm_pow_sub_one_eq_one hn1]; norm_num)
    let S : σ → MvPowerSeries σ ℂ_[p] := fun i e ↦
      if _h : e.degree < d.degree then chartCoeff N e i else 0
    have hS0 : ∀ i, constantCoeff (S i) = 0 := fun i ↦ by
      rw [← coeff_zero_eq_constantCoeff_apply]
      change (if _h : (0 : σ →₀ ℕ).degree < d.degree then chartCoeff N 0 i else 0) = 0
      rw [dite_eq_left_of_eq_true (eq_true (by rw [hn]; simp))]
      have h1 := hY0 i
      rw [← coeff_zero_eq_constantCoeff_apply] at h1
      exact h1
    have hSY : ∀ i, AgreeUpTo n (S i) (Y i) := by
      intro i e he
      change (if _h : e.degree < d.degree then chartCoeff N e i else 0) = chartCoeff N e i
      rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    have h1 : coeff d (Y j) = ((p : ℂ_[p]) ^ n - 1)⁻¹ * coeff d ((N j).subst S) := by
      change chartCoeff N d j = _
      rw [chartCoeff, ite_eq_right hd, show d.degree - 1 = n by omega]
    have h2 : coeff d ((N j).subst S) = coeff d ((N j).subst Y) :=
      agreeUpTo_subst_succ (N j) (hN j) (hasSubst_of_constantCoeff_zero hS0) hYs hS0 hY0 hSY d
        (by omega)
    rw [h1, h2, hn]
    field_simp
    ring

end Chart

end New.Raynaud
