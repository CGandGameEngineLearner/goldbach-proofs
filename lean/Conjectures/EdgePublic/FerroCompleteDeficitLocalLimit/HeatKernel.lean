import Mathlib
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.TorFourier

open scoped BigOperators Real ComplexConjugate Matrix

namespace Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit

open Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section

/-! ### Spectral exponential for finite real symmetric matrices -/

section SymExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Heat semigroup `exp(-t M)` defined via spectral decomposition of a real symmetric matrix `M`. -/
def symExp (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (t : ℝ) : Matrix ι ι ℝ :=
  fun x y =>
    let b := hM.eigenvectorBasis
    let μ := hM.eigenvalues
    ∑ i : ι, Real.exp (-t * μ i) * (b i).ofLp x * (b i).ofLp y

lemma symExp_transpose (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (t : ℝ) :
    (symExp M hM t)ᵀ = symExp M hM t := by
  ext x y; simp only [Matrix.transpose_apply, symExp]; refine Finset.sum_congr rfl fun i _ => by ring

lemma symExp_mul_apply (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (s t : ℝ) (x y : ι) :
    (symExp M hM s * symExp M hM t) x y = symExp M hM (s + t) x y := by
  let b := hM.eigenvectorBasis
  let μ := hM.eigenvalues
  have horth : ∀ i j : ι, ∑ z : ι, (b i).ofLp z * (b j).ofLp z = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, mul_comm] using h
  simp only [Matrix.mul_apply, symExp]
  have hswap : (∑ z : ι, (∑ i : ι, Real.exp (-s * μ i) * (b i).ofLp x * (b i).ofLp z) *
        (∑ j : ι, Real.exp (-t * μ j) * (b j).ofLp z * (b j).ofLp y)) =
      ∑ i : ι, ∑ j : ι, (Real.exp (-s * μ i) * (b i).ofLp x * Real.exp (-t * μ j) * (b j).ofLp y) *
        ∑ z : ι, (b i).ofLp z * (b j).ofLp z := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hswap]
  simp_rw [horth]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, mul_one]
    have hexp : Real.exp (-s * μ i) * Real.exp (-t * μ i) = Real.exp (-(s + t) * μ i) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-s * μ i) * (b i).ofLp x * Real.exp (-t * μ i) * (b i).ofLp y
        = (Real.exp (-s * μ i) * Real.exp (-t * μ i)) * (b i).ofLp x * (b i).ofLp y := by ring
      _ = _ := by rw [hexp]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma symExp_mulVec_eigen (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (t : ℝ) (i : ι) :
    symExp M hM t *ᵥ (hM.eigenvectorBasis i).ofLp =
      Real.exp (-t * hM.eigenvalues i) • (hM.eigenvectorBasis i).ofLp := by
  let b := hM.eigenvectorBasis
  let μ := hM.eigenvalues
  have horth : ∀ j : ι, ∑ y : ι, (b j).ofLp y * (b i).ofLp y = if j = i then 1 else 0 := by
    intro j
    have h := orthonormal_iff_ite.mp b.orthonormal j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, mul_comm] using h
  ext x
  simp only [Matrix.mulVec, dotProduct, symExp, Pi.smul_apply, smul_eq_mul]
  change ∑ y : ι, (∑ j : ι, Real.exp (-t * μ j) * (b j).ofLp x * (b j).ofLp y) * (b i).ofLp y =
    Real.exp (-t * μ i) * (b i).ofLp x
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have ht : ∀ j : ι, (∑ y : ι, Real.exp (-t * μ j) * (b j).ofLp x * (b j).ofLp y * (b i).ofLp y) =
      (Real.exp (-t * μ j) * (b j).ofLp x) * ∑ y : ι, (b j).ofLp y * (b i).ofLp y := fun j => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [ht, horth]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma eigenvectorBasis_expand (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (v : ι → ℝ) (x : ι) :
    ∑ i : ι, (dotProduct (hM.eigenvectorBasis i).ofLp v) * (hM.eigenvectorBasis i).ofLp x = v x := by
  let vE : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have h := hM.eigenvectorBasis.sum_repr' vE
  have hx := congr_arg (fun w : EuclideanSpace ℝ ι => w.ofLp x) h
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using hx

lemma symExp_zero (M : Matrix ι ι ℝ) (hM : M.IsHermitian) : symExp M hM 0 = 1 := by
  ext x y
  simp only [symExp, neg_zero, zero_mul, Real.exp_zero, one_mul, Matrix.one_apply]
  have h := eigenvectorBasis_expand M hM (Pi.single y 1) x
  have hd : ∀ i : ι, dotProduct (hM.eigenvectorBasis i).ofLp (Pi.single y 1) = (hM.eigenvectorBasis i).ofLp y := by
    intro i; simp [dotProduct, Pi.single_apply]
  simp_rw [hd] at h
  have hswap : ∑ i : ι, (hM.eigenvectorBasis i).ofLp x * (hM.eigenvectorBasis i).ofLp y =
      ∑ i : ι, (hM.eigenvectorBasis i).ofLp y * (hM.eigenvectorBasis i).ofLp x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hswap, h, Pi.single_apply, eq_comm]

/-- Power-series identity `symExp M hM t x y = exp(-t d) * ∑' n, (t^n / n!) * (A^n x y)` for `M = d•1 - A`. -/
lemma symExp_eq_tsum_pow (M A : Matrix ι ι ℝ) (hM : M.IsHermitian) (d t : ℝ)
    (hMA : M = d • (1 : Matrix ι ι ℝ) - A) (x y : ι) :
    HasSum (fun n : ℕ => Real.exp (-t * d) * (t ^ n / (n.factorial : ℝ)) * (A ^ n) x y)
      (symExp M hM t x y) := by
  let b := hM.eigenvectorBasis
  let μ := hM.eigenvalues
  have hM_eig : ∀ i : ι, M *ᵥ (b i).ofLp = μ i • (b i).ofLp := fun i =>
    hM.mulVec_eigenvectorBasis i
  have hA_eig : ∀ i : ι, A *ᵥ (b i).ofLp = (d - μ i) • (b i).ofLp := by
    intro i
    have h1 := hM_eig i
    rw [hMA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    ext z
    have hz := congr_fun h1 z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hz ⊢
    linarith
  have hAn_eig : ∀ n : ℕ, ∀ i : ι, (A ^ n) *ᵥ (b i).ofLp = (d - μ i) ^ n • (b i).ofLp := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hA_eig, smul_smul, pow_succ', mul_comm]
  have hAn_entry : ∀ n : ℕ, (A ^ n) x y = ∑ i : ι, (d - μ i) ^ n * (b i).ofLp x * (b i).ofLp y := by
    intro n
    have h1 : (A ^ n) x y = ((A ^ n) *ᵥ Pi.single y 1) x := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1]
    have hexp : Pi.single y (1 : ℝ) = ∑ i : ι, (b i).ofLp y • (b i).ofLp := by
      ext z
      have h := eigenvectorBasis_expand M hM (Pi.single y 1) z
      have hd : ∀ i : ι, dotProduct (hM.eigenvectorBasis i).ofLp (Pi.single y 1) = (hM.eigenvectorBasis i).ofLp y := fun i => by
        simp [dotProduct, Pi.single_apply]
      simp_rw [hd] at h
      simpa [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
    rw [hexp, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hAn_eig, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hterm_i : ∀ i : ι, HasSum
      (fun n : ℕ => Real.exp (-t * d) * (t ^ n / (n.factorial : ℝ)) * ((d - μ i) ^ n * (b i).ofLp x * (b i).ofLp y))
      (Real.exp (-t * μ i) * (b i).ofLp x * (b i).ofLp y) := by
    intro i
    have hexp : HasSum (fun n : ℕ => (t * (d - μ i)) ^ n / (n.factorial : ℝ)) (Real.exp (t * (d - μ i))) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial _).hasSum
    have hmul := hexp.mul_left (Real.exp (-t * d) * (b i).ofLp x * (b i).ofLp y)
    have hrhs : Real.exp (-t * d) * (b i).ofLp x * (b i).ofLp y * Real.exp (t * (d - μ i)) =
        Real.exp (-t * μ i) * (b i).ofLp x * (b i).ofLp y := by
      calc _ = (Real.exp (-t * d) * Real.exp (t * (d - μ i))) * (b i).ofLp x * (b i).ofLp y := by ring
        _ = Real.exp (-t * d + t * (d - μ i)) * (b i).ofLp x * (b i).ofLp y := by rw [← Real.exp_add]
        _ = _ := by ring_nf
    rw [hrhs] at hmul
    refine hmul.congr_fun fun n => ?_
    rw [mul_pow]; ring
  have hsum := hasSum_sum (fun i (_ : i ∈ Finset.univ) => hterm_i i)
  refine hsum.congr_fun fun n => ?_
  rw [hAn_entry n, Finset.mul_sum]

lemma symExp_nonneg_and_stochastic (M A : Matrix ι ι ℝ) (hM : M.IsHermitian) {d t : ℝ}
    (ht : 0 ≤ t) (hMA : M = d • (1 : Matrix ι ι ℝ) - A)
    (hA_nn : ∀ x y, 0 ≤ A x y) (hA_row : ∀ x, ∑ y : ι, A x y = d) :
    (∀ x y, 0 ≤ symExp M hM t x y) ∧ (∀ x, ∑ y : ι, symExp M hM t x y = 1) := by
  have hpow_nn : ∀ n : ℕ, ∀ x y, 0 ≤ (A ^ n) x y := by
    intro n
    induction n with
    | zero => intro x y; simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hA_nn z y)
  have hpow_row : ∀ n : ℕ, ∀ x, ∑ y : ι, (A ^ n) x y = d ^ n := by
    intro n
    induction n with
    | zero => intro x; simp [Matrix.one_apply]
    | succ n ih =>
      intro x
      rw [pow_succ]
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have : ∀ z : ι, ∑ y : ι, (A ^ n) x z * A z y = (A ^ n) x z * d := fun z => by
        rw [← Finset.mul_sum, hA_row z]
      simp_rw [this, ← Finset.sum_mul, ih x, pow_succ]
  constructor
  · intro x y
    have hs := symExp_eq_tsum_pow M A hM d t hMA x y
    exact hs.nonneg fun n => mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)))
      (hpow_nn n x y)
  · intro x
    have hs := hasSum_sum (fun y (_ : y ∈ Finset.univ) => symExp_eq_tsum_pow M A hM d t hMA x y)
    have hsum1 : HasSum (fun n : ℕ => Real.exp (-t * d) * ((t * d) ^ n / (n.factorial : ℝ))) 1 := by
      have hexp : HasSum (fun n : ℕ => (t * d) ^ n / (n.factorial : ℝ)) (Real.exp (t * d)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact (Real.summable_pow_div_factorial _).hasSum
      have hmul := hexp.mul_left (Real.exp (-t * d))
      rw [← Real.exp_add, show -t * d + t * d = 0 by ring, Real.exp_zero] at hmul
      exact hmul
    refine hs.unique (hsum1.congr_fun fun n => ?_)
    rw [← Finset.mul_sum, hpow_row n x, mul_pow]; ring

lemma symExp_mulVec_sq_le (M A : Matrix ι ι ℝ) (hM : M.IsHermitian) {d t : ℝ}
    (ht : 0 ≤ t) (hMA : M = d • (1 : Matrix ι ι ℝ) - A)
    (hA_nn : ∀ x y, 0 ≤ A x y) (hA_row : ∀ x, ∑ y : ι, A x y = d)
    (ζ : ι → ℝ) (x : ι) :
    ((symExp M hM t *ᵥ ζ) x) ^ 2 ≤ (symExp M hM t *ᵥ (fun y => (ζ y) ^ 2)) x := by
  obtain ⟨hnn, hrow⟩ := symExp_nonneg_and_stochastic M A hM ht hMA hA_nn hA_row
  simp only [Matrix.mulVec, dotProduct]
  -- Cauchy-Schwarz: (∑_y K x y * ζ y)^2 = (∑_y √(K x y) * (√(K x y) * ζ y))^2 ≤ (∑_y K x y) * (∑_y K x y * (ζ y)^2)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun y : ι => Real.sqrt (symExp M hM t x y))
    (fun y : ι => Real.sqrt (symExp M hM t x y) * ζ y)
  have h1 : ∀ y : ι, Real.sqrt (symExp M hM t x y) * (Real.sqrt (symExp M hM t x y) * ζ y) =
      symExp M hM t x y * ζ y := fun y => by
    rw [← mul_assoc, Real.mul_self_sqrt (hnn x y)]
  have h2 : ∀ y : ι, (Real.sqrt (symExp M hM t x y)) ^ 2 = symExp M hM t x y := fun y =>
    Real.sq_sqrt (hnn x y)
  have h3 : ∀ y : ι, (Real.sqrt (symExp M hM t x y) * ζ y) ^ 2 = symExp M hM t x y * (ζ y) ^ 2 := fun y => by
    rw [mul_pow, Real.sq_sqrt (hnn x y)]
  simp_rw [h1, h2, h3] at hcs
  rw [hrow x, one_mul] at hcs
  exact hcs

lemma symExp_lump {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (M₁ A₁ : Matrix ι₁ ι₁ ℝ) (hM₁ : M₁.IsHermitian)
    (M₂ A₂ : Matrix ι₂ ι₂ ℝ) (hM₂ : M₂.IsHermitian)
    (d t : ℝ) (hMA₁ : M₁ = d • 1 - A₁) (hMA₂ : M₂ = d • 1 - A₂)
    (projMap : ι₁ → ι₂)
    (hlump : ∀ (w : ι₂) (y : ι₁), ∑ x ∈ Finset.univ.filter (fun x => projMap x = w), A₁ x y = A₂ w (projMap y))
    (w : ι₂) (y : ι₁) :
    ∑ x ∈ Finset.univ.filter (fun x => projMap x = w), symExp M₁ hM₁ t x y = symExp M₂ hM₂ t w (projMap y) := by
  have hpow : ∀ n : ℕ, ∀ (w : ι₂) (y : ι₁),
      ∑ x ∈ Finset.univ.filter (fun x => projMap x = w), (A₁ ^ n) x y = (A₂ ^ n) w (projMap y) := by
    intro n
    induction n with
    | zero =>
      intro w y
      simp only [pow_zero, Matrix.one_apply]
      by_cases h : w = projMap y
      · subst h
        rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hx; simp [hx]
        · intro hy; exfalso; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩)
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxy : x ≠ y := fun hEq => h ((Finset.mem_filter.mp hx).2.symm.trans (congr_arg projMap hEq))
        simp [hxy]
    | succ n ih =>
      intro w y
      rw [pow_succ, pow_succ]
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have h1 : ∀ z : ι₁,
          ∑ x ∈ Finset.univ.filter (fun x => projMap x = w), (A₁ ^ n) x z * A₁ z y =
          (A₂ ^ n) w (projMap z) * A₁ z y := fun z => by
        rw [← Finset.sum_mul, ih w z]
      simp_rw [h1]
      rw [← Finset.sum_fiberwise_of_maps_to (g := projMap) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h2 : ∑ z ∈ Finset.univ.filter (fun z => projMap z = u), (A₂ ^ n) w (projMap z) * A₁ z y =
          (A₂ ^ n) w u * ∑ z ∈ Finset.univ.filter (fun z => projMap z = u), A₁ z y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
      rw [h2, hlump u y]
  have hs1 := hasSum_sum (fun x (_ : x ∈ Finset.univ.filter (fun x => projMap x = w)) =>
    symExp_eq_tsum_pow M₁ A₁ hM₁ d t hMA₁ x y)
  have hs2 := symExp_eq_tsum_pow M₂ A₂ hM₂ d t hMA₂ w (projMap y)
  refine hs1.unique (hs2.congr_fun fun n => ?_)
  rw [← Finset.mul_sum, hpow n w y]

lemma hasDerivAt_symExp_norm_sq (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => dotProduct (symExp M hM s *ᵥ v) (symExp M hM s *ᵥ v))
      (-2 * dotProduct (symExp M hM t *ᵥ v) (M *ᵥ (symExp M hM t *ᵥ v))) t := by
  let b := hM.eigenvectorBasis
  let μ := hM.eigenvalues
  let c : ι → ℝ := fun i => dotProduct (b i).ofLp v
  have hnorm : ∀ s : ℝ, dotProduct (symExp M hM s *ᵥ v) (symExp M hM s *ᵥ v) =
      ∑ i : ι, (c i) ^ 2 * Real.exp (-2 * s * μ i) := by
    intro s
    have hv : v = ∑ i : ι, c i • (b i).ofLp := by
      ext x; simpa [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        (eigenvectorBasis_expand M hM v x).symm
    have hKv : symExp M hM s *ᵥ v = ∑ i : ι, (c i * Real.exp (-s * μ i)) • (b i).ofLp := by
      conv_lhs => rw [hv]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, symExp_mulVec_eigen, smul_smul]
    rw [hKv, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_sum]
    have horth : ∀ j : ι, dotProduct ((c i * Real.exp (-s * μ i)) • (b i).ofLp)
        ((c j * Real.exp (-s * μ j)) • (b j).ofLp) =
        if i = j then (c i) ^ 2 * Real.exp (-2 * s * μ i) else 0 := by
      intro j
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h := orthonormal_iff_ite.mp b.orthonormal i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      have hd : dotProduct (b i).ofLp (b j).ofLp = if i = j then 1 else 0 := by
        simpa [dotProduct, mul_comm] using h
      rw [hd]
      split_ifs with hij
      · subst hij
        have hexp : Real.exp (-s * μ i) * Real.exp (-s * μ i) = Real.exp (-2 * s * μ i) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (c i * Real.exp (-s * μ i)) * ((c i * Real.exp (-s * μ i)) * 1)
            = (c i) ^ 2 * (Real.exp (-s * μ i) * Real.exp (-s * μ i)) := by ring
          _ = _ := by rw [hexp]
      · simp
    simp_rw [horth]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hquad : dotProduct (symExp M hM t *ᵥ v) (M *ᵥ (symExp M hM t *ᵥ v)) =
      ∑ i : ι, μ i * (c i) ^ 2 * Real.exp (-2 * t * μ i) := by
    have hv : v = ∑ i : ι, c i • (b i).ofLp := by
      ext x; simpa [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        (eigenvectorBasis_expand M hM v x).symm
    have hKv : symExp M hM t *ᵥ v = ∑ i : ι, (c i * Real.exp (-t * μ i)) • (b i).ofLp := by
      conv_lhs => rw [hv]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, symExp_mulVec_eigen, smul_smul]
    have hMKv : M *ᵥ (symExp M hM t *ᵥ v) =
        ∑ i : ι, (c i * Real.exp (-t * μ i) * μ i) • (b i).ofLp := by
      rw [hKv, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis, smul_smul]
    rw [hMKv, hKv, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_sum]
    have horth : ∀ j : ι, dotProduct ((c i * Real.exp (-t * μ i)) • (b i).ofLp)
        ((c j * Real.exp (-t * μ j) * μ j) • (b j).ofLp) =
        if i = j then μ i * (c i) ^ 2 * Real.exp (-2 * t * μ i) else 0 := by
      intro j
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h := orthonormal_iff_ite.mp b.orthonormal i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      have hd : dotProduct (b i).ofLp (b j).ofLp = if i = j then 1 else 0 := by
        simpa [dotProduct, mul_comm] using h
      rw [hd]
      split_ifs with hij
      · subst hij
        have hexp : Real.exp (-t * μ i) * Real.exp (-t * μ i) = Real.exp (-2 * t * μ i) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (c i * Real.exp (-t * μ i)) * ((c i * Real.exp (-t * μ i) * μ i) * 1)
            = μ i * (c i) ^ 2 * (Real.exp (-t * μ i) * Real.exp (-t * μ i)) := by ring
          _ = _ := by rw [hexp]
      · simp
    simp_rw [horth]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfun : (fun s : ℝ => dotProduct (symExp M hM s *ᵥ v) (symExp M hM s *ᵥ v)) =
      fun s : ℝ => ∑ i : ι, (c i) ^ 2 * Real.exp (-2 * s * μ i) := funext hnorm
  rw [hfun, hquad, Finset.mul_sum]
  have hd : HasDerivAt (fun s : ℝ => ∑ i : ι, (c i) ^ 2 * Real.exp (-2 * s * μ i))
      (∑ i : ι, (c i) ^ 2 * (Real.exp (-2 * t * μ i) * (-2 * μ i))) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hlin : HasDerivAt (fun s : ℝ => -2 * s * μ i) (-2 * μ i) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).mul_const (μ i)
    exact (hlin.exp).const_mul ((c i) ^ 2)
  convert hd using 1
  refine Finset.sum_congr rfl fun i _ => by ring

end SymExp

/-! ### Punctured torus Markov chain `Kdiff`, Nash inequality, and heat-kernel upper bound -/

def unitStep (l : ℕ) (r : Fin 3) : TorX l := fun i => if i = r then 1 else 0

lemma unitStep_ne_zero (l : ℕ) (r : Fin 3) : unitStep l r ≠ 0 := by
  intro h
  have hr := congr_fun h r
  simp only [unitStep, ↓reduceIte, Pi.zero_apply] at hr
  have : Fact (1 < l + 3) := ⟨by omega⟩
  have := congr_arg ZMod.val hr
  simp [ZMod.val_one] at this

lemma unitStep_add_ne_zero (l : ℕ) {r s : Fin 3} (hrs : r ≠ s) :
    unitStep l r + unitStep l s ≠ 0 := by
  intro h
  have hr := congr_fun h r
  simp only [Pi.add_apply, unitStep, ↓reduceIte, hrs, add_zero, Pi.zero_apply] at hr
  have : Fact (1 < l + 3) := ⟨by omega⟩
  have := congr_arg ZMod.val hr
  simp [ZMod.val_one] at this

lemma unitStep_sub_ne_zero (l : ℕ) {r s : Fin 3} (hrs : r ≠ s) :
    unitStep l r - unitStep l s ≠ 0 := by
  intro h
  have hr := congr_fun h r
  simp only [Pi.sub_apply, unitStep, ↓reduceIte, hrs, sub_zero, Pi.zero_apply] at hr
  have : Fact (1 < l + 3) := ⟨by omega⟩
  have := congr_arg ZMod.val hr
  simp [ZMod.val_one] at this

/-- Transition adjacency matrix `Adiff` on `NonzeroX l` for the relative coordinate `u - v`
    of two labeled particles under the 3D torus interchange process (total rate `d = 3 * V / 2`). -/
def Adiff (l : ℕ) : Matrix (NonzeroX l) (NonzeroX l) ℝ :=
  fun z w =>
    -- From z = u - v:
    --   * For each r : Fin 3, if w = z + e_r (rate 1), if w = z - e_r (rate 1)
    --   * If z = e_r and w = -e_r (or z = -e_r and w = e_r), rate 1/2
    --   * Diagonal remainder so every row sums to 3 * V / 2 (namely (3*V - 12)/2 + blocked jumps)
    if z = w then
      (3 * (V (torus l) : ℝ) / 2) -
        ∑ r : Fin 3,
          ((if z.1 + unitStep l r ≠ 0 then (1 : ℝ) else 0) +
           (if z.1 - unitStep l r ≠ 0 then (1 : ℝ) else 0) +
           (if z.1 = unitStep l r ∨ z.1 = -unitStep l r then (1 / 2 : ℝ) else 0))
    else
      ∑ r : Fin 3,
        ((if w.1 = z.1 + unitStep l r then (1 : ℝ) else 0) +
         (if w.1 = z.1 - unitStep l r then (1 : ℝ) else 0) +
         (if (z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
             (z.1 = -unitStep l r ∧ w.1 = unitStep l r) then (1 / 2 : ℝ) else 0))

def Kdiff (l : ℕ) : Matrix (NonzeroX l) (NonzeroX l) ℝ :=
  (3 * (V (torus l) : ℝ) / 2) • (1 : Matrix (NonzeroX l) (NonzeroX l) ℝ) - Adiff l

lemma Kdiff_isHermitian (l : ℕ) : (Kdiff l).IsHermitian := by
  ext z w
  simp only [Matrix.conjTranspose_apply, star_trivial, Kdiff, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Adiff]
  by_cases hzw : z = w
  · subst hzw; simp
  · have hwz : w ≠ z := Ne.symm hzw
    simp only [hzw, hwz, ↓reduceIte, mul_zero, zero_sub, neg_inj]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : (z.1 = w.1 + unitStep l r) ↔ (w.1 = z.1 - unitStep l r) := by
      constructor <;> intro h <;> [exact (eq_sub_of_add_eq h.symm); exact (eq_add_of_sub_eq h.symm)]
    have h2 : (z.1 = w.1 - unitStep l r) ↔ (w.1 = z.1 + unitStep l r) := by
      constructor <;> intro h <;> [exact (eq_add_of_sub_eq h.symm); exact (eq_sub_of_add_eq h.symm)]
    have h3 : ((w.1 = unitStep l r ∧ z.1 = -unitStep l r) ∨ (w.1 = -unitStep l r ∧ z.1 = unitStep l r)) ↔
        ((z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨ (z.1 = -unitStep l r ∧ w.1 = unitStep l r)) := by
      tauto
    simp only [h1, h2, h3]; ring

lemma Adiff_nonneg (l : ℕ) (z w : NonzeroX l) : 0 ≤ Adiff l z w := by
  unfold Adiff
  split_ifs with hzw
  · have hV : (27 : ℝ) ≤ (V (torus l) : ℝ) := by
      rw [V_eq_R_pow]; have := R_ge_three l; nlinarith [sq_nonneg (R l)]
    have hsum : ∑ r : Fin 3,
        ((if z.1 + unitStep l r ≠ 0 then (1 : ℝ) else 0) +
         (if z.1 - unitStep l r ≠ 0 then (1 : ℝ) else 0) +
         (if z.1 = unitStep l r ∨ z.1 = -unitStep l r then (1 / 2 : ℝ) else 0)) ≤ 3 * (5 / 2) := by
      calc ∑ r : Fin 3, _ ≤ ∑ _r : Fin 3, ((5 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            split_ifs <;> norm_num
        _ = 3 * (5 / 2) := by simp
    linarith
  · exact Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num

lemma Adiff_row_sum (l : ℕ) (z : NonzeroX l) :
    ∑ w : NonzeroX l, Adiff l z w = 3 * (V (torus l) : ℝ) / 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have hdiag : Adiff l z z = (3 * (V (torus l) : ℝ) / 2) -
      ∑ r : Fin 3,
        ((if z.1 + unitStep l r ≠ 0 then (1 : ℝ) else 0) +
         (if z.1 - unitStep l r ≠ 0 then (1 : ℝ) else 0) +
         (if z.1 = unitStep l r ∨ z.1 = -unitStep l r then (1 / 2 : ℝ) else 0)) := by
    simp [Adiff]
  have hoff : (∑ w ∈ Finset.univ.erase z, Adiff l z w) =
      ∑ r : Fin 3,
        ((if z.1 + unitStep l r ≠ 0 then (1 : ℝ) else 0) +
         (if z.1 - unitStep l r ≠ 0 then (1 : ℝ) else 0) +
         (if z.1 = unitStep l r ∨ z.1 = -unitStep l r then (1 / 2 : ℝ) else 0)) := by
    have ht : ∀ w ∈ Finset.univ.erase z, Adiff l z w =
        ∑ r : Fin 3,
          ((if w.1 = z.1 + unitStep l r then (1 : ℝ) else 0) +
           (if w.1 = z.1 - unitStep l r then (1 : ℝ) else 0) +
           (if (z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
               (z.1 = -unitStep l r ∧ w.1 = unitStep l r) then (1 / 2 : ℝ) else 0)) := by
      intro w hw; simp [Adiff, (Finset.ne_of_mem_erase hw).symm]
    rw [Finset.sum_congr rfl ht, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : (∑ w ∈ Finset.univ.erase z, if w.1 = z.1 + unitStep l r then (1 : ℝ) else 0) =
        if z.1 + unitStep l r ≠ 0 then 1 else 0 := by
      by_cases h0 : z.1 + unitStep l r ≠ 0
      · rw [ite_eq_left_iff.mpr fun h => (h h0).elim]
        let w0 : NonzeroX l := ⟨z.1 + unitStep l r, h0⟩
        have hw0_ne : w0 ≠ z := by
          intro h; have := congr_arg Subtype.val h
          exact unitStep_ne_zero l r (by simpa [w0] using this)
        rw [Finset.sum_eq_single w0]
        · simp [w0]
        · intro w _ hw; have : w.1 ≠ z.1 + unitStep l r := fun h => hw (Subtype.ext h); simp [this]
        · intro hm; exfalso; exact hm (Finset.mem_erase.mpr ⟨hw0_ne, Finset.mem_univ _⟩)
      · rw [ite_eq_right_iff.mpr fun h => (h0 h).elim]; push Not at h0
        refine Finset.sum_eq_zero fun w _ => by simp [h0, w.2]
    have h2 : (∑ w ∈ Finset.univ.erase z, if w.1 = z.1 - unitStep l r then (1 : ℝ) else 0) =
        if z.1 - unitStep l r ≠ 0 then 1 else 0 := by
      by_cases h0 : z.1 - unitStep l r ≠ 0
      · rw [ite_eq_left_iff.mpr fun h => (h h0).elim]
        let w0 : NonzeroX l := ⟨z.1 - unitStep l r, h0⟩
        have hw0_ne : w0 ≠ z := by
          intro h; have := congr_arg Subtype.val h
          have hsub : z.1 - unitStep l r = z.1 := this
          exact unitStep_ne_zero l r (by linear_combination -hsub)
        rw [Finset.sum_eq_single w0]
        · simp [w0]
        · intro w _ hw; have : w.1 ≠ z.1 - unitStep l r := fun h => hw (Subtype.ext h); simp [this]
        · intro hm; exfalso; exact hm (Finset.mem_erase.mpr ⟨hw0_ne, Finset.mem_univ _⟩)
      · rw [ite_eq_right_iff.mpr fun h => (h0 h).elim]; push Not at h0
        refine Finset.sum_eq_zero fun w _ => by simp [h0, w.2]
    have h3 : (∑ w ∈ Finset.univ.erase z,
        if (z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
           (z.1 = -unitStep l r ∧ w.1 = unitStep l r) then (1 / 2 : ℝ) else 0) =
        if z.1 = unitStep l r ∨ z.1 = -unitStep l r then 1 / 2 else 0 := by
      have hne_neg : unitStep l r ≠ -unitStep l r := by
        intro h
        have hr := congr_fun h r
        simp only [unitStep, ↓reduceIte, Pi.neg_apply] at hr
        have h2 : (2 : ZMod (l + 3)) = 0 := by linear_combination hr
        have hv := congr_arg ZMod.val h2
        have hlt : 2 < l + 3 := by omega
        rw [show (2 : ZMod (l + 3)) = ((2 : ℕ) : ZMod (l + 3)) by rfl,
          ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
        omega
      by_cases h1' : z.1 = unitStep l r
      · simp only [h1', true_or, ↓reduceIte]
        let w0 : NonzeroX l := ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩
        have hw0_ne : w0 ≠ z := by intro h; exact hne_neg (h1'.symm.trans (congr_arg Subtype.val h).symm)
        rw [Finset.sum_eq_single w0]
        · simp [w0]
        · intro w _ hw
          have hwn : w.1 ≠ -unitStep l r := fun h => hw (Subtype.ext h)
          simp [hwn, hne_neg]
        · intro hm; exfalso; exact hm (Finset.mem_erase.mpr ⟨hw0_ne, Finset.mem_univ _⟩)
      · by_cases h2' : z.1 = -unitStep l r
        · simp only [h2', or_true, ↓reduceIte]
          let w0 : NonzeroX l := ⟨unitStep l r, unitStep_ne_zero l r⟩
          have hw0_ne : w0 ≠ z := by intro h; exact hne_neg ((congr_arg Subtype.val h).trans h2')
          rw [Finset.sum_eq_single w0]
          · simp [w0]
          · intro w _ hw
            have hwn : w.1 ≠ unitStep l r := fun h => hw (Subtype.ext h)
            simp [hwn, hne_neg.symm]
          · intro hm; exfalso; exact hm (Finset.mem_erase.mpr ⟨hw0_ne, Finset.mem_univ _⟩)
        · simp only [h1', h2', or_self, ↓reduceIte]
          refine Finset.sum_eq_zero fun w _ => by simp
    rw [h1, h2, h3]
  rw [hdiag, hoff]; ring

lemma quad_Kdiff_ge (l : ℕ) (f : NonzeroX l → ℝ) :
    (1 / 2 : ℝ) * (∑ r : Fin 3, ∑ z : NonzeroX l,
      if h : z.1 + unitStep l r ≠ 0 then (f ⟨z.1 + unitStep l r, h⟩ - f z) ^ 2 else 0) +
    (1 / 4 : ℝ) * ∑ r : Fin 3,
      (f ⟨unitStep l r, unitStep_ne_zero l r⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2
    ≤ dotProduct f (Kdiff l *ᵥ f) := by
  -- Standard Dirichlet form of a symmetric Markov generator:
  -- ⟨f, Kdiff f⟩ = (1/2) ∑_{z ≠ w} Adiff z w * (f w - f z)^2
  have hdir : dotProduct f (Kdiff l *ᵥ f) =
      (1 / 2 : ℝ) * ∑ z : NonzeroX l, ∑ w : NonzeroX l,
        (if z = w then 0 else Adiff l z w) * (f w - f z) ^ 2 := by
    have hK_sym : ∀ z w, Adiff l z w = Adiff l w z := fun z w => by
      have h := congr_fun (congr_fun (Kdiff_isHermitian l).eq w) z
      simp only [Matrix.conjTranspose_apply, star_trivial, Kdiff, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
      by_cases hzw : z = w
      · subst hzw; rfl
      · simp [hzw, Ne.symm hzw] at h; linarith
    have h1 : dotProduct f (Kdiff l *ᵥ f) =
        ∑ z : NonzeroX l, ∑ w : NonzeroX l, (if z = w then 0 else Adiff l z w) * (f z * (f z - f w)) := by
      simp only [dotProduct, Matrix.mulVec, Kdiff, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hrew : ∀ w : NonzeroX l,
          ((3 * (V (torus l) : ℝ) / 2 * if z = w then 1 else 0) - Adiff l z w) * f w =
          (if z = w then 3 * (V (torus l) : ℝ) / 2 else 0) * f w - Adiff l z w * f w := fun w => by
        split_ifs <;> ring
      simp_rw [hrew]
      have hrow := Adiff_row_sum l z
      have h0 : ∑ w : NonzeroX l, (if z = w then 3 * (V (torus l) : ℝ) / 2 else 0) * f w =
          (∑ w : NonzeroX l, Adiff l z w) * f z := by
        rw [hrow, Finset.sum_eq_single z]
        · simp
        · intro w _ hw; simp [Ne.symm hw]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hsub : ∑ w : NonzeroX l, (if z = w then 3 * (V (torus l) : ℝ) / 2 else 0) * f w -
          ∑ w : NonzeroX l, Adiff l z w * f w =
          ∑ w : NonzeroX l, (if z = w then 0 else Adiff l z w) * (f z - f w) := by
        rw [h0, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : z = w
        · subst h; simp
        · simp [h]; ring
      rw [← Finset.sum_sub_distrib] at hsub
      calc f z * ∑ w : NonzeroX l, ((if z = w then 3 * (V (torus l) : ℝ) / 2 else 0) * f w - Adiff l z w * f w)
          = f z * ∑ w : NonzeroX l, (if z = w then 0 else Adiff l z w) * (f z - f w) := by rw [hsub]
        _ = ∑ w : NonzeroX l, (if z = w then 0 else Adiff l z w) * (f z * (f z - f w)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
    have h2 : (∑ z : NonzeroX l, ∑ w : NonzeroX l, (if z = w then 0 else Adiff l z w) * (f z * (f z - f w))) =
        ∑ z : NonzeroX l, ∑ w : NonzeroX l, (if z = w then 0 else Adiff l z w) * (f w * (f w - f z)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
      rw [hK_sym w z]
      by_cases h : z = w <;> simp [h, eq_comm]
    have hsum2 : 2 * dotProduct f (Kdiff l *ᵥ f) =
        ∑ z : NonzeroX l, ∑ w : NonzeroX l, (if z = w then 0 else Adiff l z w) * (f w - f z) ^ 2 := by
      calc 2 * dotProduct f (Kdiff l *ᵥ f)
          = (∑ z, ∑ w, (if z = w then 0 else Adiff l z w) * (f z * (f z - f w))) +
            (∑ z, ∑ w, (if z = w then 0 else Adiff l z w) * (f w * (f w - f z))) := by
              rw [← h2, ← h1]; ring
        _ = ∑ z, ∑ w, (if z = w then 0 else Adiff l z w) * (f w - f z) ^ 2 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun w _ => by ring
    linarith
  rw [hdir]
  -- Expand Adiff l z w for z ≠ w as sum over r of 3 nonnegative parts:
  have hdecom : ∀ z w : NonzeroX l,
      (if z = w then 0 else Adiff l z w) * (f w - f z) ^ 2 =
      ∑ r : Fin 3,
        ((if z ≠ w ∧ w.1 = z.1 + unitStep l r then (f w - f z) ^ 2 else 0) +
         (if z ≠ w ∧ w.1 = z.1 - unitStep l r then (f w - f z) ^ 2 else 0) +
         (if z ≠ w ∧ ((z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
                      (z.1 = -unitStep l r ∧ w.1 = unitStep l r))
          then (1 / 2 : ℝ) * (f w - f z) ^ 2 else 0)) := by
    intro z w
    by_cases hzw : z = w
    · subst hzw; simp
    · simp only [hzw, ↓reduceIte, Adiff, ne_eq, not_false_eq_true, true_and, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
  simp_rw [hdecom]
  have hswap : (∑ z : NonzeroX l, ∑ w : NonzeroX l, ∑ r : Fin 3,
      ((if z ≠ w ∧ w.1 = z.1 + unitStep l r then (f w - f z) ^ 2 else 0) +
       (if z ≠ w ∧ w.1 = z.1 - unitStep l r then (f w - f z) ^ 2 else 0) +
       (if z ≠ w ∧ ((z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
                    (z.1 = -unitStep l r ∧ w.1 = unitStep l r))
        then (1 / 2 : ℝ) * (f w - f z) ^ 2 else 0))) =
      ∑ r : Fin 3,
        ((∑ z : NonzeroX l, ∑ w : NonzeroX l, if z ≠ w ∧ w.1 = z.1 + unitStep l r then (f w - f z) ^ 2 else 0) +
         (∑ z : NonzeroX l, ∑ w : NonzeroX l, if z ≠ w ∧ w.1 = z.1 - unitStep l r then (f w - f z) ^ 2 else 0) +
         (∑ z : NonzeroX l, ∑ w : NonzeroX l,
            if z ≠ w ∧ ((z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
                        (z.1 = -unitStep l r ∧ w.1 = unitStep l r))
            then (1 / 2 : ℝ) * (f w - f z) ^ 2 else 0)) := by
    have h1 : ∀ z : NonzeroX l,
        (∑ w : NonzeroX l, ∑ r : Fin 3,
          ((if z ≠ w ∧ w.1 = z.1 + unitStep l r then (f w - f z) ^ 2 else 0) +
           (if z ≠ w ∧ w.1 = z.1 - unitStep l r then (f w - f z) ^ 2 else 0) +
           (if z ≠ w ∧ ((z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
                        (z.1 = -unitStep l r ∧ w.1 = unitStep l r))
            then (1 / 2 : ℝ) * (f w - f z) ^ 2 else 0))) =
        ∑ r : Fin 3, ∑ w : NonzeroX l,
          ((if z ≠ w ∧ w.1 = z.1 + unitStep l r then (f w - f z) ^ 2 else 0) +
           (if z ≠ w ∧ w.1 = z.1 - unitStep l r then (f w - f z) ^ 2 else 0) +
           (if z ≠ w ∧ ((z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
                        (z.1 = -unitStep l r ∧ w.1 = unitStep l r))
            then (1 / 2 : ℝ) * (f w - f z) ^ 2 else 0)) := fun _ => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [Finset.sum_add_distrib]
  rw [hswap]
  -- Evaluate the first and third sums cleanly; second sum is nonnegative (in fact equals the first!).
  have hpart1 : ∀ r : Fin 3,
      (∑ z : NonzeroX l, ∑ w : NonzeroX l, if z ≠ w ∧ w.1 = z.1 + unitStep l r then (f w - f z) ^ 2 else 0) =
      ∑ z : NonzeroX l, if h : z.1 + unitStep l r ≠ 0 then (f ⟨z.1 + unitStep l r, h⟩ - f z) ^ 2 else 0 := by
    intro r
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with h0
    · let w0 : NonzeroX l := ⟨z.1 + unitStep l r, h0⟩
      have hne : z ≠ w0 := fun h => unitStep_ne_zero l r (by simpa [w0] using (congr_arg Subtype.val h).symm)
      rw [Finset.sum_eq_single w0]
      · simp [w0, hne]
      · intro w _ hw; have : w.1 ≠ z.1 + unitStep l r := fun h => hw (Subtype.ext h); simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · push Not at h0
      refine Finset.sum_eq_zero fun w _ => by simp [h0, w.2]
  have hpart2_nn : ∀ r : Fin 3,
      0 ≤ ∑ z : NonzeroX l, ∑ w : NonzeroX l, if z ≠ w ∧ w.1 = z.1 - unitStep l r then (f w - f z) ^ 2 else 0 :=
    fun r => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hpart3 : ∀ r : Fin 3,
      (1 / 2 : ℝ) * (f ⟨unitStep l r, unitStep_ne_zero l r⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2 ≤
      ∑ z : NonzeroX l, ∑ w : NonzeroX l,
        if z ≠ w ∧ ((z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
                    (z.1 = -unitStep l r ∧ w.1 = unitStep l r))
        then (1 / 2 : ℝ) * (f w - f z) ^ 2 else 0 := by
    intro r
    let z0 : NonzeroX l := ⟨unitStep l r, unitStep_ne_zero l r⟩
    let w0 : NonzeroX l := ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩
    have hne : z0 ≠ w0 := by
      intro h
      have hr := congr_fun (congr_arg Subtype.val h) r
      simp only [z0, w0, unitStep, ↓reduceIte, Pi.neg_apply] at hr
      have h2 : (2 : ZMod (l + 3)) = 0 := by linear_combination hr
      have hv := congr_arg ZMod.val h2
      have hlt : 2 < l + 3 := by omega
      rw [show (2 : ZMod (l + 3)) = ((2 : ℕ) : ZMod (l + 3)) by rfl,
        ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
    have hsingle : (1 / 2 : ℝ) * (f w0 - f z0) ^ 2 ≤
        ∑ z : NonzeroX l, ∑ w : NonzeroX l,
          if z ≠ w ∧ ((z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
                      (z.1 = -unitStep l r ∧ w.1 = unitStep l r))
          then (1 / 2 : ℝ) * (f w - f z) ^ 2 else 0 := by
      have h1 : (1 / 2 : ℝ) * (f w0 - f z0) ^ 2 =
          if z0 ≠ w0 ∧ ((z0.1 = unitStep l r ∧ w0.1 = -unitStep l r) ∨
                        (z0.1 = -unitStep l r ∧ w0.1 = unitStep l r))
          then (1 / 2 : ℝ) * (f w0 - f z0) ^ 2 else 0 := by
        simp [z0, w0, hne]
      rw [h1]
      refine le_trans (Finset.single_le_sum (f := fun w : NonzeroX l =>
          if z0 ≠ w ∧ ((z0.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
                       (z0.1 = -unitStep l r ∧ w.1 = unitStep l r))
          then (1 / 2 : ℝ) * (f w - f z0) ^ 2 else 0)
        (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ w0)) ?_
      exact Finset.single_le_sum
        (f := fun z : NonzeroX l => ∑ w : NonzeroX l,
          if z ≠ w ∧ ((z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
                      (z.1 = -unitStep l r ∧ w.1 = unitStep l r))
          then (1 / 2 : ℝ) * (f w - f z) ^ 2 else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        (Finset.mem_univ z0)
    have hsq : (f w0 - f z0) ^ 2 = (f z0 - f w0) ^ 2 := by ring
    simpa only [hsq, z0, w0] using hsingle
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  have h1s : (1 / 2 : ℝ) * ∑ r : Fin 3, ∑ z : NonzeroX l, ∑ w : NonzeroX l,
      (if z ≠ w ∧ w.1 = z.1 + unitStep l r then (f w - f z) ^ 2 else 0) =
      (1 / 2 : ℝ) * ∑ r : Fin 3, ∑ z : NonzeroX l,
        if h : z.1 + unitStep l r ≠ 0 then (f ⟨z.1 + unitStep l r, h⟩ - f z) ^ 2 else 0 := by
    congr 1; exact Finset.sum_congr rfl fun r _ => hpart1 r
  have h2s : 0 ≤ (1 / 2 : ℝ) * ∑ r : Fin 3, ∑ z : NonzeroX l, ∑ w : NonzeroX l,
      (if z ≠ w ∧ w.1 = z.1 - unitStep l r then (f w - f z) ^ 2 else 0) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => hpart2_nn r)
  have h3s : (1 / 4 : ℝ) * ∑ r : Fin 3,
      (f ⟨unitStep l r, unitStep_ne_zero l r⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ r : Fin 3, ∑ z : NonzeroX l, ∑ w : NonzeroX l,
        if z ≠ w ∧ ((z.1 = unitStep l r ∧ w.1 = -unitStep l r) ∨
                    (z.1 = -unitStep l r ∧ w.1 = unitStep l r))
        then (1 / 2 : ℝ) * (f w - f z) ^ 2 else 0 := by
    calc _ = (1 / 2 : ℝ) * ∑ r : Fin 3, (1 / 2 : ℝ) *
              (f ⟨unitStep l r, unitStep_ne_zero l r⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2 := by
            rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hpart3 r) (by norm_num)
  linarith

lemma quad_Kdiff_nonneg (l : ℕ) (f : NonzeroX l → ℝ) :
    0 ≤ dotProduct f (Kdiff l *ᵥ f) := by
  have hq := quad_Kdiff_ge l f
  have h1 : 0 ≤ (1 / 2 : ℝ) * (∑ r : Fin 3, ∑ z : NonzeroX l,
      if h : z.1 + unitStep l r ≠ 0 then (f ⟨z.1 + unitStep l r, h⟩ - f z) ^ 2 else 0) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have h2 : 0 ≤ (1 / 4 : ℝ) * ∑ r : Fin 3,
      (f ⟨unitStep l r, unitStep_ne_zero l r⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- Punctured-origin detour: extending `f : NonzeroX l → ℝ` to `TorX l` by `f̃ 0 = f (e_0)`
    increases the torus Dirichlet form by at most a factor of `10` over `⟨f, Kdiff f⟩`. -/
lemma punctured_dirichlet_le (l : ℕ) (f : NonzeroX l → ℝ) :
    let fExt : TorX l → ℝ := fun x => if h : x ≠ 0 then f ⟨x, h⟩ else f ⟨unitStep l 0, unitStep_ne_zero l 0⟩
    (1 / 2 : ℝ) * ∑ r : Fin 3, ∑ x : TorX l, (fExt (shiftCoord l r x) - fExt x) ^ 2 ≤
      30 * dotProduct f (Kdiff l *ᵥ f) := by
  intro fExt
  set E1 : ℝ := (1 / 2 : ℝ) * ∑ r : Fin 3, ∑ z : NonzeroX l,
    if h : z.1 + unitStep l r ≠ 0 then (f ⟨z.1 + unitStep l r, h⟩ - f z) ^ 2 else 0
  set E2 : ℝ := (1 / 4 : ℝ) * ∑ r : Fin 3,
    (f ⟨unitStep l r, unitStep_ne_zero l r⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2
  have hE1_nn : 0 ≤ E1 := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hE2_nn : 0 ≤ E2 := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hE_le : E1 + E2 ≤ dotProduct f (Kdiff l *ᵥ f) := quad_Kdiff_ge l f
  -- Helper: any single valid edge in NonzeroX l is ≤ 2 * E1
  have hedge : ∀ (r : Fin 3) (z : TorX l) (hz : z ≠ 0) (hz' : z + unitStep l r ≠ 0),
      (f ⟨z + unitStep l r, hz'⟩ - f ⟨z, hz⟩) ^ 2 ≤ 2 * E1 := by
    intro r z hz hz'
    have hsingle : (f ⟨z + unitStep l r, hz'⟩ - f ⟨z, hz⟩) ^ 2 ≤
        ∑ r' : Fin 3, ∑ w : NonzeroX l,
          if h : w.1 + unitStep l r' ≠ 0 then (f ⟨w.1 + unitStep l r', h⟩ - f w) ^ 2 else 0 := by
      have ht : (f ⟨z + unitStep l r, hz'⟩ - f ⟨z, hz⟩) ^ 2 =
          if h : (⟨z, hz⟩ : NonzeroX l).1 + unitStep l r ≠ 0
          then (f ⟨(⟨z, hz⟩ : NonzeroX l).1 + unitStep l r, h⟩ - f ⟨z, hz⟩) ^ 2 else 0 := by
        split_ifs with h
        · rfl
        · exact (h hz').elim
      rw [ht]
      refine le_trans (Finset.single_le_sum
        (f := fun w : NonzeroX l => if h : w.1 + unitStep l r ≠ 0 then (f ⟨w.1 + unitStep l r, h⟩ - f w) ^ 2 else 0)
        (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ (⟨z, hz⟩ : NonzeroX l))) ?_
      exact Finset.single_le_sum
        (f := fun r' : Fin 3 => ∑ w : NonzeroX l, if h : w.1 + unitStep l r' ≠ 0 then (f ⟨w.1 + unitStep l r', h⟩ - f w) ^ 2 else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ r)
    dsimp [E1]; linarith
  -- Split ∑_x (fExt (x + e_r) - fExt x)^2 into: (a) x ≠ 0 ∧ x + e_r ≠ 0, (b) x = 0, (c) x = -e_r
  have hsplit : ∀ r : Fin 3,
      (∑ x : TorX l, (fExt (shiftCoord l r x) - fExt x) ^ 2) =
      (∑ z : NonzeroX l, if h : z.1 + unitStep l r ≠ 0 then (f ⟨z.1 + unitStep l r, h⟩ - f z) ^ 2 else 0) +
      (f ⟨unitStep l r, unitStep_ne_zero l r⟩ - f ⟨unitStep l 0, unitStep_ne_zero l 0⟩) ^ 2 +
      (f ⟨unitStep l 0, unitStep_ne_zero l 0⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2 := by
    intro r
    have hshift_eq : ∀ x : TorX l, shiftCoord l r x = x + unitStep l r := fun x => by
      funext i; simp [shiftCoord, unitStep]
    simp_rw [hshift_eq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : TorX l))]
    have hneg_mem : -unitStep l r ∈ Finset.univ.erase (0 : TorX l) :=
      Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (unitStep_ne_zero l r), Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hneg_mem]
    have h0 : (fExt (0 + unitStep l r) - fExt 0) ^ 2 =
        (f ⟨unitStep l r, unitStep_ne_zero l r⟩ - f ⟨unitStep l 0, unitStep_ne_zero l 0⟩) ^ 2 := by
      simp [fExt, unitStep_ne_zero l r]
    have hneg : (fExt (-unitStep l r + unitStep l r) - fExt (-unitStep l r)) ^ 2 =
        (f ⟨unitStep l 0, unitStep_ne_zero l 0⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2 := by
      simp [fExt, neg_ne_zero.mpr (unitStep_ne_zero l r)]
    have hrest : (∑ x ∈ (Finset.univ.erase (0 : TorX l)).erase (-unitStep l r), (fExt (x + unitStep l r) - fExt x) ^ 2) =
        ∑ z : NonzeroX l, if h : z.1 + unitStep l r ≠ 0 then (f ⟨z.1 + unitStep l r, h⟩ - f z) ^ 2 else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩ : NonzeroX l))]
      have hkill : (if h : (-unitStep l r) + unitStep l r ≠ 0 then
          (f ⟨(-unitStep l r) + unitStep l r, h⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2 else 0) = 0 := by
        simp
      rw [hkill, zero_add]
      refine Finset.sum_bij (fun (x : TorX l) (hx : x ∈ (Finset.univ.erase (0 : TorX l)).erase (-unitStep l r)) =>
          (⟨x, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1⟩ : NonzeroX l))
        (fun x hx => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (congr_arg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun z hz => ⟨z.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h),
          Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩⟩, rfl⟩)
        (fun x hx => ?_)
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hxn : x ≠ -unitStep l r := (Finset.mem_erase.mp hx).1
      have hxadd : x + unitStep l r ≠ 0 := fun h => hxn (eq_neg_of_add_eq_zero_left h)
      simp [fExt, hx0, hxadd]
    rw [h0, hneg, hrest]; ring
  -- Bound the 6 boundary terms (2 per direction r ∈ Fin 3) using length-2 paths & E2!
  have hbnd_pos : ∀ r : Fin 3,
      (f ⟨unitStep l r, unitStep_ne_zero l r⟩ - f ⟨unitStep l 0, unitStep_ne_zero l 0⟩) ^ 2 ≤ 8 * E1 := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp; linarith
    · have h0r : (0 : Fin 3) ≠ r := Ne.symm hr
      have hm : unitStep l 0 + unitStep l r ≠ 0 := unitStep_add_ne_zero l h0r
      have htri : (f ⟨unitStep l r, unitStep_ne_zero l r⟩ - f ⟨unitStep l 0, unitStep_ne_zero l 0⟩) ^ 2 ≤
          2 * (f ⟨unitStep l 0 + unitStep l r, hm⟩ - f ⟨unitStep l 0, unitStep_ne_zero l 0⟩) ^ 2 +
          2 * (f ⟨unitStep l r + unitStep l 0, by rw [add_comm]; exact hm⟩ - f ⟨unitStep l r, unitStep_ne_zero l r⟩) ^ 2 := by
        have heq : (⟨unitStep l r + unitStep l 0, by rw [add_comm]; exact hm⟩ : NonzeroX l) =
            ⟨unitStep l 0 + unitStep l r, hm⟩ := Subtype.ext (add_comm _ _)
        rw [heq]
        set a := f ⟨unitStep l r, unitStep_ne_zero l r⟩
        set b := f ⟨unitStep l 0 + unitStep l r, hm⟩
        set c := f ⟨unitStep l 0, unitStep_ne_zero l 0⟩
        nlinarith [sq_nonneg ((b - c) + (b - a))]
      have ha := hedge r (unitStep l 0) (unitStep_ne_zero l 0) hm
      have hb := hedge 0 (unitStep l r) (unitStep_ne_zero l r) (by rw [add_comm]; exact hm)
      linarith
  have hbnd_neg : ∀ r : Fin 3,
      (f ⟨unitStep l 0, unitStep_ne_zero l 0⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2 ≤
      8 * E1 + 4 * E2 := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have hsingle : (f ⟨unitStep l 0, unitStep_ne_zero l 0⟩ - f ⟨-unitStep l 0, neg_ne_zero.mpr (unitStep_ne_zero l 0)⟩) ^ 2 ≤ 4 * E2 := by
        have h := Finset.single_le_sum (f := fun r' : Fin 3 =>
            (f ⟨unitStep l r', unitStep_ne_zero l r'⟩ - f ⟨-unitStep l r', neg_ne_zero.mpr (unitStep_ne_zero l r')⟩) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
        dsimp [E2]; linarith
      linarith
    · have h0r : (0 : Fin 3) ≠ r := Ne.symm hr
      have hm : unitStep l 0 - unitStep l r ≠ 0 := unitStep_sub_ne_zero l h0r
      have hm1 : (-unitStep l r) + unitStep l 0 ≠ 0 := by rwa [neg_add_eq_sub]
      have hm2 : (unitStep l 0 - unitStep l r) + unitStep l r ≠ 0 := by
        rw [sub_add_cancel]; exact unitStep_ne_zero l 0
      have htri : (f ⟨unitStep l 0, unitStep_ne_zero l 0⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2 ≤
          2 * (f ⟨(unitStep l 0 - unitStep l r) + unitStep l r, hm2⟩ - f ⟨unitStep l 0 - unitStep l r, hm⟩) ^ 2 +
          2 * (f ⟨(-unitStep l r) + unitStep l 0, hm1⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2 := by
        have heq1 : (⟨(unitStep l 0 - unitStep l r) + unitStep l r, hm2⟩ : NonzeroX l) =
            ⟨unitStep l 0, unitStep_ne_zero l 0⟩ := Subtype.ext (sub_add_cancel _ _)
        have heq2 : (⟨(-unitStep l r) + unitStep l 0, hm1⟩ : NonzeroX l) =
            ⟨unitStep l 0 - unitStep l r, hm⟩ := Subtype.ext (neg_add_eq_sub _ _)
        rw [heq1, heq2]
        set a := f ⟨unitStep l 0, unitStep_ne_zero l 0⟩
        set b := f ⟨unitStep l 0 - unitStep l r, hm⟩
        set c := f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩
        nlinarith [sq_nonneg ((a - b) - (b - c))]
      have ha := hedge r (unitStep l 0 - unitStep l r) hm hm2
      have hb := hedge 0 (-unitStep l r) (neg_ne_zero.mpr (unitStep_ne_zero l r)) hm1
      linarith
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  have h1 : (1 / 2 : ℝ) * ∑ r : Fin 3,
      (f ⟨unitStep l r, unitStep_ne_zero l r⟩ - f ⟨unitStep l 0, unitStep_ne_zero l 0⟩) ^ 2 ≤ 12 * E1 := by
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hbnd_pos r
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    norm_num at hsum; linarith
  have h2 : (1 / 2 : ℝ) * ∑ r : Fin 3,
      (f ⟨unitStep l 0, unitStep_ne_zero l 0⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2 ≤
      12 * E1 + 6 * E2 := by
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hbnd_neg r
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    norm_num at hsum; linarith
  have hE1_eq : (1 / 2 : ℝ) * ∑ r : Fin 3, ∑ z : NonzeroX l,
      (if h : z.1 + unitStep l r ≠ 0 then (f ⟨z.1 + unitStep l r, h⟩ - f z) ^ 2 else 0) = E1 := rfl
  rw [hE1_eq]
  linarith

/-- Discrete 3D Nash inequality on `NonzeroX l` for `Kdiff l` (with `∑ |f| ≤ 2`). -/
lemma Kdiff_nash_ineq (l : ℕ) (f : NonzeroX l → ℝ) (hL1 : ∑ z : NonzeroX l, |f z| ≤ 2)
    (hL2 : 200000 / (V (torus l) : ℝ) ≤ dotProduct f f) :
    (1 / 1000000 : ℝ) * (dotProduct f f) ^ ((5 : ℝ) / 3) ≤ dotProduct f (Kdiff l *ᵥ f) := by
  let fExt : TorX l → ℝ := fun x => if h : x ≠ 0 then f ⟨x, h⟩ else f ⟨unitStep l 0, unitStep_ne_zero l 0⟩
  have hVpos : (0 : ℝ) < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hRpos : 0 < R l := R_pos l
  have hE_nn : 0 ≤ dotProduct f (Kdiff l *ᵥ f) := by
    have hq := quad_Kdiff_ge l f
    have h1 : 0 ≤ (1 / 2 : ℝ) * (∑ r : Fin 3, ∑ z : NonzeroX l,
        if h : z.1 + unitStep l r ≠ 0 then (f ⟨z.1 + unitStep l r, h⟩ - f z) ^ 2 else 0) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    have h2 : 0 ≤ (1 / 4 : ℝ) * ∑ r : Fin 3,
        (f ⟨unitStep l r, unitStep_ne_zero l r⟩ - f ⟨-unitStep l r, neg_ne_zero.mpr (unitStep_ne_zero l r)⟩) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hfExt_L1 : ∑ x : TorX l, |fExt x| ≤ 4 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : TorX l))]
    have h0 : |fExt 0| ≤ 2 := by
      simp only [fExt, ne_eq, not_true_eq_false, ↓reduceDIte]
      exact (Finset.single_le_sum (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (⟨unitStep l 0, unitStep_ne_zero l 0⟩ : NonzeroX l))).trans hL1
    have hrest : (∑ x ∈ Finset.univ.erase (0 : TorX l), |fExt x|) = ∑ z : NonzeroX l, |f z| :=
      Finset.sum_bij (fun x hx => (⟨x, (Finset.mem_erase.mp hx).1⟩ : NonzeroX l))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun z _ => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩)
        (fun x hx => by simp [fExt, (Finset.mem_erase.mp hx).1])
    linarith
  have hfHat_le : ∀ k : TorX l, (fHat l fExt k) ^ 2 ≤ 128 / (V (torus l) : ℝ) := by
    intro k
    have habs : |fHat l fExt k| ≤ Real.sqrt (8 / (V (torus l) : ℝ)) * 4 := by
      unfold fHat
      calc |∑ x : TorX l, fMode l k x * fExt x|
          ≤ ∑ x : TorX l, |fMode l k x * fExt x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : TorX l, |fMode l k x| * |fExt x| := by simp_rw [abs_mul]
        _ ≤ ∑ x : TorX l, Real.sqrt (8 / (V (torus l) : ℝ)) * |fExt x| :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (fMode_abs_le l k x) (abs_nonneg _)
        _ = Real.sqrt (8 / (V (torus l) : ℝ)) * ∑ x : TorX l, |fExt x| := by rw [← Finset.mul_sum]
        _ ≤ Real.sqrt (8 / (V (torus l) : ℝ)) * 4 :=
            mul_le_mul_of_nonneg_left hfExt_L1 (Real.sqrt_nonneg _)
    calc (fHat l fExt k) ^ 2 = |fHat l fExt k| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (8 / (V (torus l) : ℝ)) * 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 128 / (V (torus l) : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hfreq : ∀ M : ℝ, 1 ≤ M →
      dotProduct f f ≤ 80000 * M ^ 3 / (V (torus l) : ℝ) +
        (4 * R l ^ 2 / M ^ 2) * dotProduct f (Kdiff l *ᵥ f) := by
    intro M hM
    have hMpos : 0 < M := by linarith
    have hff_le : dotProduct f f ≤ ∑ k : TorX l, (fHat l fExt k) ^ 2 := by
      rw [← fMode_parseval]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : TorX l))]
      have hrest : (∑ x ∈ Finset.univ.erase (0 : TorX l), (fExt x) ^ 2) = dotProduct f f := by
        unfold dotProduct
        exact Finset.sum_bij (fun x hx => (⟨x, (Finset.mem_erase.mp hx).1⟩ : NonzeroX l))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun z _ => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩)
          (fun x hx => by simp [fExt, (Finset.mem_erase.mp hx).1, sq])
      rw [hrest]
      linarith [sq_nonneg (fExt 0)]
    set low := Finset.univ.filter fun k : TorX l => R l ^ 2 * en l k ≤ 8 * M ^ 2
    set high := Finset.univ.filter fun k : TorX l => ¬ R l ^ 2 * en l k ≤ 8 * M ^ 2
    have hsplit : ∑ k : TorX l, (fHat l fExt k) ^ 2 =
        (∑ k ∈ low, (fHat l fExt k) ^ 2) + ∑ k ∈ high, (fHat l fExt k) ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hlow_card : (low.card : ℝ) ≤ 27 * (8 * M ^ 2) ^ ((3 : ℝ) / 2) :=
      card_low_modes l (by nlinarith : (1 : ℝ) ≤ 8 * M ^ 2)
    have h8M : (8 * M ^ 2) ^ ((3 : ℝ) / 2) ≤ 23 * M ^ 3 := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg M), ← Real.rpow_natCast M 2,
        ← Real.rpow_mul hMpos.le]
      norm_num
      have h8 : (8 : ℝ) ^ ((3 : ℝ) / 2) ≤ 23 := by
        have hsq : ((8 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 512 := by
          rw [← Real.rpow_natCast ((8 : ℝ) ^ ((3 : ℝ) / 2)) 2,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
          norm_num
        have hnn : 0 ≤ (8 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
        nlinarith
      nlinarith [pow_pos hMpos 3]
    have hlow_sum : ∑ k ∈ low, (fHat l fExt k) ^ 2 ≤ 80000 * M ^ 3 / (V (torus l) : ℝ) := by
      calc ∑ k ∈ low, (fHat l fExt k) ^ 2
          ≤ ∑ _k ∈ low, (128 / (V (torus l) : ℝ)) := Finset.sum_le_sum fun k _ => hfHat_le k
        _ = (low.card : ℝ) * (128 / (V (torus l) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (27 * (23 * M ^ 3)) * (128 / (V (torus l) : ℝ)) := by
            gcongr; exact hlow_card.trans (by nlinarith)
        _ ≤ 80000 * M ^ 3 / (V (torus l) : ℝ) := by
            have hnum : (27 * (23 * M ^ 3)) * 128 ≤ 80000 * M ^ 3 := by nlinarith [pow_pos hMpos 3]
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hnum hVpos.le
    have hhigh_sum : ∑ k ∈ high, (fHat l fExt k) ^ 2 ≤
        (4 * R l ^ 2 / M ^ 2) * dotProduct f (Kdiff l *ᵥ f) := by
      have h1 : (8 * M ^ 2 / R l ^ 2) * ∑ k ∈ high, (fHat l fExt k) ^ 2 ≤
          ∑ k : TorX l, en l k * (fHat l fExt k) ^ 2 := by
        rw [Finset.mul_sum]
        calc ∑ k ∈ high, (8 * M ^ 2 / R l ^ 2) * (fHat l fExt k) ^ 2
            ≤ ∑ k ∈ high, en l k * (fHat l fExt k) ^ 2 := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hgt : 8 * M ^ 2 < R l ^ 2 * en l k := lt_of_not_ge (Finset.mem_filter.mp hk).2
              have hdiv : 8 * M ^ 2 / R l ^ 2 ≤ en l k :=
                (div_le_iff₀ (pow_pos hRpos 2)).mpr (by linarith)
              exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
          _ ≤ ∑ k : TorX l, en l k * (fHat l fExt k) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun k => mul_nonneg (en_nonneg l k) (sq_nonneg _)
      have h2 : ∑ k : TorX l, en l k * (fHat l fExt k) ^ 2 ≤ 30 * dotProduct f (Kdiff l *ᵥ f) := by
        rw [← fMode_dirichlet]; exact punctured_dirichlet_le l f
      have h3 : (8 * M ^ 2 / R l ^ 2) * ∑ k ∈ high, (fHat l fExt k) ^ 2 ≤
          30 * dotProduct f (Kdiff l *ᵥ f) := h1.trans h2
      have hpos_fac : 0 < 8 * M ^ 2 / R l ^ 2 := by positivity
      calc ∑ k ∈ high, (fHat l fExt k) ^ 2
          ≤ (30 * dotProduct f (Kdiff l *ᵥ f)) / (8 * M ^ 2 / R l ^ 2) :=
            (le_div_iff₀' hpos_fac).mpr h3
        _ = (30 / 8) * (R l ^ 2 / M ^ 2) * dotProduct f (Kdiff l *ᵥ f) := by
            field_simp [hMpos.ne', hRpos.ne']
        _ ≤ (4 * R l ^ 2 / M ^ 2) * dotProduct f (Kdiff l *ᵥ f) := by
            have : (30 / 8 : ℝ) ≤ 4 := by norm_num
            have hnn : 0 ≤ (R l ^ 2 / M ^ 2) * dotProduct f (Kdiff l *ᵥ f) := by positivity
            have : (4 * R l ^ 2 / M ^ 2) * dotProduct f (Kdiff l *ᵥ f) =
                4 * ((R l ^ 2 / M ^ 2) * dotProduct f (Kdiff l *ᵥ f)) := by ring
            rw [this, mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) hnn
    linarith
  set E := dotProduct f (Kdiff l *ᵥ f)
  -- Show 20000 ≤ R^2 * E * V (otherwise M = 1 gives f·f ≤ 160000 / V < 200000 / V)
  have hEV : 20000 ≤ R l ^ 2 * E * (V (torus l) : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h1 := hfreq 1 le_rfl
    have hVinv : 0 < (V (torus l) : ℝ)⁻¹ := inv_pos.mpr hVpos
    have hE_small : 4 * R l ^ 2 * E < 80000 / (V (torus l) : ℝ) := by
      rw [lt_div_iff₀ hVpos]; linarith
    simp only [one_pow, mul_one, div_one] at h1
    rw [div_eq_mul_inv] at hL2 h1 hE_small
    linarith
  set M : ℝ := (R l ^ 2 * E * (V (torus l) : ℝ) / 20000) ^ ((1 : ℝ) / 5)
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]
    have hge1 : 1 ≤ R l ^ 2 * E * (V (torus l) : ℝ) / 20000 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 20000)).mpr (by linarith)
    exact Real.one_le_rpow hge1 (by norm_num)
  have hEpos : 0 < E := by
    by_contra hle; push Not at hle
    have hE0 : E = 0 := le_antisymm hle hE_nn
    rw [hE0] at hEV; norm_num at hEV
  have hopt := hfreq M hM_ge1
  set X : ℝ := R l ^ 2 * E * (V (torus l) : ℝ) / 20000
  have hXpos : 0 < X := by positivity
  have hM3 : M ^ 3 = X ^ ((3 : ℝ) / 5) := by
    dsimp [M]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  have hM2 : M ^ 2 = X ^ ((2 : ℝ) / 5) := by
    dsimp [M]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  -- Simplify both terms: each equals 4 * 20000^{2/5} * E^{3/5} (using V = R^3 => (R^2)^{3/5} V^{-2/5} = 1)!
  have hRV : (R l ^ 2) ^ ((3 : ℝ) / 5) * (V (torus l) : ℝ) ^ (-(2 : ℝ) / 5) = 1 := by
    rw [V_eq_R_pow, ← Real.rpow_natCast (R l) 2, ← Real.rpow_natCast (R l) 3,
      ← Real.rpow_mul hRpos.le, ← Real.rpow_mul hRpos.le, ← Real.rpow_add hRpos]
    norm_num
  have hterm1 : 80000 * M ^ 3 / (V (torus l) : ℝ) = 4 * (20000 : ℝ) ^ ((2 : ℝ) / 5) * E ^ ((3 : ℝ) / 5) := by
    rw [hM3]
    dsimp [X]
    rw [Real.div_rpow (by positivity) (by norm_num),
      Real.mul_rpow (by positivity) hVpos.le, Real.mul_rpow (sq_nonneg _) hEpos.le]
    have hVpow : (V (torus l) : ℝ) ^ ((3 : ℝ) / 5) / (V (torus l) : ℝ) = (V (torus l) : ℝ) ^ (-(2 : ℝ) / 5) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hVpos]; norm_num
    have h20 : (80000 : ℝ) / (20000 : ℝ) ^ ((3 : ℝ) / 5) = 4 * (20000 : ℝ) ^ ((2 : ℝ) / 5) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos (by norm_num) _).ne', mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 20000)]
      norm_num
    calc 80000 * ((R l ^ 2) ^ ((3 : ℝ) / 5) * E ^ ((3 : ℝ) / 5) * (V (torus l) : ℝ) ^ ((3 : ℝ) / 5) /
            (20000 : ℝ) ^ ((3 : ℝ) / 5)) / (V (torus l) : ℝ)
        = (80000 / (20000 : ℝ) ^ ((3 : ℝ) / 5)) *
            ((R l ^ 2) ^ ((3 : ℝ) / 5) * ((V (torus l) : ℝ) ^ ((3 : ℝ) / 5) / (V (torus l) : ℝ))) *
            E ^ ((3 : ℝ) / 5) := by ring
      _ = 4 * (20000 : ℝ) ^ ((2 : ℝ) / 5) * 1 * E ^ ((3 : ℝ) / 5) := by rw [h20, hVpow, hRV]
      _ = _ := by ring
  have hterm2 : (4 * R l ^ 2 / M ^ 2) * E = 4 * (20000 : ℝ) ^ ((2 : ℝ) / 5) * E ^ ((3 : ℝ) / 5) := by
    rw [hM2]
    dsimp [X]
    rw [Real.div_rpow (by positivity) (by norm_num),
      Real.mul_rpow (by positivity) hVpos.le, Real.mul_rpow (sq_nonneg _) hEpos.le]
    have hRpow : R l ^ 2 / (R l ^ 2) ^ ((2 : ℝ) / 5) = (R l ^ 2) ^ ((3 : ℝ) / 5) := by
      have h := (Real.rpow_sub (pow_pos hRpos 2) 1 ((2 : ℝ) / 5)).symm
      rw [Real.rpow_one] at h
      exact h.trans (by norm_num)
    have hEpow : E / E ^ ((2 : ℝ) / 5) = E ^ ((3 : ℝ) / 5) := by
      have h := (Real.rpow_sub hEpos 1 ((2 : ℝ) / 5)).symm
      rw [Real.rpow_one] at h
      exact h.trans (by norm_num)
    have hVinv : ((V (torus l) : ℝ) ^ ((2 : ℝ) / 5))⁻¹ = (V (torus l) : ℝ) ^ (-(2 : ℝ) / 5) := by
      rw [neg_div, Real.rpow_neg hVpos.le]
    calc (4 * R l ^ 2 / ((R l ^ 2) ^ ((2 : ℝ) / 5) * E ^ ((2 : ℝ) / 5) * (V (torus l) : ℝ) ^ ((2 : ℝ) / 5) /
            (20000 : ℝ) ^ ((2 : ℝ) / 5))) * E
        = 4 * (20000 : ℝ) ^ ((2 : ℝ) / 5) *
            ((R l ^ 2 / (R l ^ 2) ^ ((2 : ℝ) / 5)) * ((V (torus l) : ℝ) ^ ((2 : ℝ) / 5))⁻¹) *
            (E / E ^ ((2 : ℝ) / 5)) := by
          field_simp [(Real.rpow_pos_of_pos (pow_pos hRpos 2) _).ne',
            (Real.rpow_pos_of_pos hEpos _).ne', (Real.rpow_pos_of_pos hVpos _).ne',
            (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 20000) _).ne']
      _ = 4 * (20000 : ℝ) ^ ((2 : ℝ) / 5) * 1 * E ^ ((3 : ℝ) / 5) := by
          rw [hRpow, hVinv, hRV, hEpow]
      _ = _ := by ring
  rw [hterm1, hterm2] at hopt
  -- Now dotProduct f f ≤ 8 * 20000^{2/5} * E^{3/5} ≤ 500 * E^{3/5}
  -- Raise both sides to 5/3: (dotProduct f f)^{5/3} ≤ 500^{5/3} * E ≤ 1000000 * E!
  have h20_bound : (20000 : ℝ) ^ ((2 : ℝ) / 5) ≤ 60 := by
    have hpow5 : ((20000 : ℝ) ^ ((2 : ℝ) / 5)) ^ 5 ≤ 60 ^ 5 := by
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20000)]
      norm_num
    have hnn : 0 ≤ (20000 : ℝ) ^ ((2 : ℝ) / 5) := by positivity
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 60) (by decide : 5 ≠ 0)
    linarith
  have hff_le : dotProduct f f ≤ 500 * E ^ ((3 : ℝ) / 5) := by
    have hnn : 0 ≤ E ^ ((3 : ℝ) / 5) := by positivity
    linarith [mul_le_mul_of_nonneg_right h20_bound hnn]
  have hff_nn : 0 ≤ dotProduct f f := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hpow53 : (dotProduct f f) ^ ((5 : ℝ) / 3) ≤ (500 * E ^ ((3 : ℝ) / 5)) ^ ((5 : ℝ) / 3) :=
    Real.rpow_le_rpow hff_nn hff_le (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hEpos.le] at hpow53
  norm_num at hpow53
  have h500 : (500 : ℝ) ^ ((5 : ℝ) / 3) ≤ 1000000 := by
    have hpow3 : ((500 : ℝ) ^ ((5 : ℝ) / 3)) ^ 3 ≤ 1000000 ^ 3 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 500)]
      norm_num
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1000000) (by decide : 3 ≠ 0)
    linarith
  have hfinal : (dotProduct f f) ^ ((5 : ℝ) / 3) ≤ 1000000 * E :=
    hpow53.trans (mul_le_mul_of_nonneg_right h500 hEpos.le)
  linarith

/-- Helper for `Kdiff_heat_bound`: Nash ODE decay of the centered `L²` norm `‖K_s (δ_a - 1/N)‖₂²`. -/
private lemma Kdiff_heat_diag_bound (l : ℕ) {s : ℝ} (hs0 : 0 < s) (a : NonzeroX l) :
    let N : ℝ := (Fintype.card (NonzeroX l) : ℝ)
    let va : NonzeroX l → ℝ := fun y => (if y = a then 1 else 0) - 1 / N
    dotProduct (symExp (Kdiff l) (Kdiff_isHermitian l) s *ᵥ va)
               (symExp (Kdiff l) (Kdiff_isHermitian l) s *ᵥ va) ≤
      200000 / (V (torus l) : ℝ) + (1500000 / s) ^ ((3 : ℝ) / 2) := by
  intro N va
  have hVpos : (0 : ℝ) < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hV27 : (27 : ℝ) ≤ (V (torus l) : ℝ) := by
    rw [V_eq_R_pow]; have := R_ge_three l; nlinarith [sq_nonneg (R l)]
  have hN_eq : N = (V (torus l) : ℝ) - 1 := by
    dsimp [N]
    have hcard : Fintype.card (NonzeroX l) = V (torus l) - 1 := by
      have h1 : Fintype.card (NonzeroX l) = (Finset.univ.erase (0 : TorX l)).card :=
        Fintype.card_of_subtype (Finset.univ.erase (0 : TorX l)) (fun x => by simp)
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      change Fintype.card (X (torus l)) - 1 = V (torus l) - 1
      rw [card_X]
    have hV1 : 1 ≤ V (torus l) := by
      change 1 ≤ (l + 3) ^ 3; exact Nat.one_le_pow 3 (l + 3) (by omega)
    rw [hcard, Nat.cast_sub hV1]; simp
  have hNpos : 0 < N := by linarith
  set φ : ℝ → ℝ := fun τ =>
    dotProduct (symExp (Kdiff l) (Kdiff_isHermitian l) τ *ᵥ va)
               (symExp (Kdiff l) (Kdiff_isHermitian l) τ *ᵥ va)
  by_cases hsmall : φ s ≤ 200000 / (V (torus l) : ℝ)
  · exact hsmall.trans (le_add_of_nonneg_right (by positivity))
  · push Not at hsmall
    have hderiv : ∀ τ : ℝ, HasDerivAt φ
        (-2 * dotProduct (symExp (Kdiff l) (Kdiff_isHermitian l) τ *ᵥ va)
          (Kdiff l *ᵥ (symExp (Kdiff l) (Kdiff_isHermitian l) τ *ᵥ va))) τ :=
      fun τ => hasDerivAt_symExp_norm_sq (Kdiff l) (Kdiff_isHermitian l) va τ
    have hanti : Antitone φ := by
      apply antitone_of_deriv_nonpos (fun τ => (hderiv τ).differentiableAt)
      intro τ
      rw [(hderiv τ).deriv]
      have hq := quad_Kdiff_nonneg l (symExp (Kdiff l) (Kdiff_isHermitian l) τ *ᵥ va)
      linarith
    have hL1_all : ∀ τ : ℝ, 0 ≤ τ →
        ∑ y : NonzeroX l, |(symExp (Kdiff l) (Kdiff_isHermitian l) τ *ᵥ va) y| ≤ 2 := by
      intro τ hτ
      have hst := symExp_nonneg_and_stochastic (Kdiff l) (Adiff l) (Kdiff_isHermitian l) hτ
        rfl (Adiff_nonneg l) (Adiff_row_sum l)
      have hsym := symExp_transpose (Kdiff l) (Kdiff_isHermitian l) τ
      have hcol : ∀ u, ∑ y : NonzeroX l, symExp (Kdiff l) (Kdiff_isHermitian l) τ y u = 1 := by
        intro u
        have : ∀ y, symExp (Kdiff l) (Kdiff_isHermitian l) τ y u = symExp (Kdiff l) (Kdiff_isHermitian l) τ u y :=
          fun y => by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym u) y
        simp_rw [this]; exact hst.2 u
      have hmul : ∀ y, (symExp (Kdiff l) (Kdiff_isHermitian l) τ *ᵥ va) y =
          symExp (Kdiff l) (Kdiff_isHermitian l) τ y a - 1 / N := by
        intro y
        simp only [Matrix.mulVec, dotProduct, va, mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ u : NonzeroX l, symExp (Kdiff l) (Kdiff_isHermitian l) τ y u * (if u = a then 1 else 0) =
            symExp (Kdiff l) (Kdiff_isHermitian l) τ y a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro u _ hu; simp [hu]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : ∑ u : NonzeroX l, symExp (Kdiff l) (Kdiff_isHermitian l) τ y u * (1 / N) = 1 / N := by
          rw [← Finset.sum_mul, hst.2 y, one_mul]
        rw [h1, h2]
      simp_rw [hmul]
      calc ∑ y : NonzeroX l, |symExp (Kdiff l) (Kdiff_isHermitian l) τ y a - 1 / N|
          ≤ ∑ y : NonzeroX l, (|symExp (Kdiff l) (Kdiff_isHermitian l) τ y a| + |1 / N|) :=
            Finset.sum_le_sum fun y _ => abs_sub _ _
        _ = (∑ y : NonzeroX l, symExp (Kdiff l) (Kdiff_isHermitian l) τ y a) +
            ∑ _y : NonzeroX l, (1 / N) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun y _ => abs_of_nonneg (hst.1 y a)
            · refine Finset.sum_congr rfl fun y _ => abs_of_nonneg (by positivity)
        _ = 1 + 1 := by
            rw [hcol a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hNpos.ne']
        _ = 2 := by norm_num
    set ψ : ℝ → ℝ := fun τ => (φ τ) ^ (-(2 : ℝ) / 3)
    have hphi_ge : ∀ τ ∈ Set.Icc 0 s, 200000 / (V (torus l) : ℝ) ≤ φ τ := fun τ hτ =>
      hsmall.le.trans (hanti hτ.2)
    have hphi_pos : ∀ τ ∈ Set.Icc 0 s, 0 < φ τ := fun τ hτ =>
      lt_of_lt_of_le (by positivity) (hphi_ge τ hτ)
    have hψ_deriv : ∀ τ ∈ Set.Icc 0 s,
        ∃ d : ℝ, HasDerivAt ψ d τ ∧ (1 / 1500000 : ℝ) ≤ d := by
      intro τ hτ
      have hpos := hphi_pos τ hτ
      have hpow := (hderiv τ).rpow_const (p := -(2 : ℝ) / 3) (Or.inl hpos.ne')
      refine ⟨_, hpow, ?_⟩
      set g : NonzeroX l → ℝ := symExp (Kdiff l) (Kdiff_isHermitian l) τ *ᵥ va
      have hφ_eq : dotProduct g g = φ τ := rfl
      have hnash : (1 / 1000000 : ℝ) * (φ τ) ^ ((5 : ℝ) / 3) ≤ dotProduct g (Kdiff l *ᵥ g) := by
        simpa only [hφ_eq] using Kdiff_nash_ineq l g (hL1_all τ hτ.1) (hφ_eq.symm ▸ hphi_ge τ hτ)
      have hcancel : (φ τ) ^ (-(2 : ℝ) / 3 - 1) * (φ τ) ^ ((5 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hpos]; norm_num
      have hpos_rpow : 0 ≤ (φ τ) ^ (-(2 : ℝ) / 3 - 1) := by positivity
      have hstep : (4 / 3 : ℝ) * ((φ τ) ^ (-(2 : ℝ) / 3 - 1) * ((1 / 1000000 : ℝ) * (φ τ) ^ ((5 : ℝ) / 3))) ≤
          (4 / 3 : ℝ) * ((φ τ) ^ (-(2 : ℝ) / 3 - 1) * dotProduct g (Kdiff l *ᵥ g)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnash hpos_rpow) (by norm_num)
      have hlhs : (4 / 3 : ℝ) * ((φ τ) ^ (-(2 : ℝ) / 3 - 1) * ((1 / 1000000 : ℝ) * (φ τ) ^ ((5 : ℝ) / 3))) =
          (4 / 3 : ℝ) * (1 / 1000000 : ℝ) := by
        calc _ = (4 / 3 : ℝ) * (1 / 1000000 : ℝ) * ((φ τ) ^ (-(2 : ℝ) / 3 - 1) * (φ τ) ^ ((5 : ℝ) / 3)) := by ring
          _ = _ := by rw [hcancel, mul_one]
      refine le_trans (by norm_num : (1 / 1500000 : ℝ) ≤ (4 / 3 : ℝ) * (1 / 1000000 : ℝ)) ?_
      rw [← hlhs]
      exact hstep.trans_eq (by dsimp [g]; ring)
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 s) := fun τ hτ =>
      (hψ_deriv τ hτ).choose_spec.1.continuousAt.continuousWithinAt
    have hψ_diff : DifferentiableOn ℝ ψ (Set.Ioo 0 s) := fun τ hτ =>
      (hψ_deriv τ (Set.Ioo_subset_Icc_self hτ)).choose_spec.1.differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope ψ hs0 hψ_cont hψ_diff
    have hcd := hψ_deriv c (Set.Ioo_subset_Icc_self hc)
    have hderiv_eq : deriv ψ c = hcd.choose := hcd.choose_spec.1.deriv
    have hslope_ge : (1 / 1500000 : ℝ) ≤ (ψ s - ψ 0) / (s - 0) := by
      rw [← hcmvt, hderiv_eq]; exact hcd.choose_spec.2
    have hψ0_nn : 0 ≤ ψ 0 := Real.rpow_nonneg (hphi_pos 0 ⟨le_rfl, hs0.le⟩).le _
    have hψs_ge : s / 1500000 ≤ (φ s) ^ (-(2 : ℝ) / 3) := by
      rw [sub_zero, le_div_iff₀ hs0] at hslope_ge
      dsimp [ψ] at hslope_ge hψ0_nn ⊢
      linarith
    have hphi_s_pos : 0 < φ s := hphi_pos s ⟨hs0.le, le_rfl⟩
    have hflip := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < s / 1500000) hψs_ge
      (by norm_num : (-(3 : ℝ) / 2) ≤ 0)
    rw [← Real.rpow_mul hphi_s_pos.le] at hflip
    norm_num at hflip
    have hrec : (s / 1500000) ^ (-((3 : ℝ) / 2)) = (1500000 / s) ^ ((3 : ℝ) / 2) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [hrec] at hflip
    exact hflip.trans (le_add_of_nonneg_left (by positivity))

/-- Nash ODE heat-kernel upper bound on `NonzeroX l`:
    `symExp (Kdiff l) (Kdiff_isHermitian l) t z w ≤ C_diff * (1 / V + (1 + t)^{-3/2})`. -/
theorem Kdiff_heat_bound (l : ℕ) {t : ℝ} (ht : 0 ≤ t) (z w : NonzeroX l) :
    symExp (Kdiff l) (Kdiff_isHermitian l) t z w ≤
      10000000000 * (1 / (V (torus l) : ℝ) + (1 + t) ^ (-(3 : ℝ) / 2)) := by
  have hVpos : (0 : ℝ) < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hV27 : (27 : ℝ) ≤ (V (torus l) : ℝ) := by
    rw [V_eq_R_pow]; have := R_ge_three l; nlinarith [sq_nonneg (R l)]
  have hK_stoch := symExp_nonneg_and_stochastic (Kdiff l) (Adiff l) (Kdiff_isHermitian l) ht
    rfl (Adiff_nonneg l) (Adiff_row_sum l)
  have hle1 : symExp (Kdiff l) (Kdiff_isHermitian l) t z w ≤ 1 := by
    calc symExp (Kdiff l) (Kdiff_isHermitian l) t z w
        ≤ ∑ y : NonzeroX l, symExp (Kdiff l) (Kdiff_isHermitian l) t z y :=
          Finset.single_le_sum (fun y _ => hK_stoch.1 z y) (Finset.mem_univ w)
      _ = 1 := hK_stoch.2 z
  by_cases ht1 : t ≤ 2
  · have h3 : (1 / 10 : ℝ) ≤ (1 + t) ^ (-(3 : ℝ) / 2) := by
      have h1 : (1 + t) ^ ((3 : ℝ) / 2) ≤ 10 := by
        have hsq : ((1 + t) ^ ((3 : ℝ) / 2)) ^ 2 = (1 + t) ^ 3 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
        have h3' : (1 + t) ^ 3 ≤ 27 :=
          (pow_le_pow_left₀ (by linarith) (by linarith : 1 + t ≤ 3) 3).trans (by norm_num)
        have hnn : 0 ≤ (1 + t) ^ ((3 : ℝ) / 2) := by positivity
        nlinarith
      rw [neg_div, Real.rpow_neg (by linarith)]
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + t) _) h1
      linarith
    have hnnV : 0 ≤ 1 / (V (torus l) : ℝ) := by positivity
    linarith
  · push Not at ht1
    set s := t / 2
    have hs1 : 1 < s := by dsimp [s]; linarith
    have hs0 : 0 < s := by linarith
    set N : ℝ := (Fintype.card (NonzeroX l) : ℝ)
    have hN_eq : N = (V (torus l) : ℝ) - 1 := by
      dsimp [N]
      have hcard : Fintype.card (NonzeroX l) = V (torus l) - 1 := by
        have h1 : Fintype.card (NonzeroX l) = (Finset.univ.erase (0 : TorX l)).card :=
          Fintype.card_of_subtype (Finset.univ.erase (0 : TorX l)) (fun x => by simp)
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        change Fintype.card (X (torus l)) - 1 = V (torus l) - 1
        rw [card_X]
      have hV1 : 1 ≤ V (torus l) := by
        change 1 ≤ (l + 3) ^ 3; exact Nat.one_le_pow 3 (l + 3) (by omega)
      rw [hcard, Nat.cast_sub hV1]; simp
    have hNpos : 0 < N := by linarith
    have hphi_bound := fun a : NonzeroX l => Kdiff_heat_diag_bound l hs0 a
    -- Now combine at z and w using semigroup K_{2s} = K_s * K_s and Cauchy-Schwarz!
    have hst_s := symExp_nonneg_and_stochastic (Kdiff l) (Adiff l) (Kdiff_isHermitian l) hs0.le
      rfl (Adiff_nonneg l) (Adiff_row_sum l)
    have hsym_s := symExp_transpose (Kdiff l) (Kdiff_isHermitian l) s
    let vz : NonzeroX l → ℝ := fun y => (if y = z then 1 else 0) - 1 / N
    let vw : NonzeroX l → ℝ := fun y => (if y = w then 1 else 0) - 1 / N
    have hK_semigroup : symExp (Kdiff l) (Kdiff_isHermitian l) t z w =
        1 / N + dotProduct (symExp (Kdiff l) (Kdiff_isHermitian l) s *ᵥ vz)
                           (symExp (Kdiff l) (Kdiff_isHermitian l) s *ᵥ vw) := by
      have ht_eq : t = s + s := by dsimp [s]; ring
      rw [ht_eq, ← symExp_mul_apply]
      have hmul_v : ∀ a : NonzeroX l, ∀ y,
          (symExp (Kdiff l) (Kdiff_isHermitian l) s *ᵥ (fun u => (if u = a then 1 else 0) - 1 / N)) y =
          symExp (Kdiff l) (Kdiff_isHermitian l) s a y - 1 / N := by
        intro a y
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ u : NonzeroX l, symExp (Kdiff l) (Kdiff_isHermitian l) s y u * (if u = a then 1 else 0) =
            symExp (Kdiff l) (Kdiff_isHermitian l) s y a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro u _ hu; simp [hu]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : ∑ u : NonzeroX l, symExp (Kdiff l) (Kdiff_isHermitian l) s y u * (1 / N) = 1 / N := by
          rw [← Finset.sum_mul, hst_s.2 y, one_mul]
        have hsy : symExp (Kdiff l) (Kdiff_isHermitian l) s y a = symExp (Kdiff l) (Kdiff_isHermitian l) s a y := by
          simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym_s a) y
        rw [h1, h2, hsy]
      simp only [Matrix.mul_apply, dotProduct, vz, vw, hmul_v z, hmul_v w]
      have hsum_z : ∑ y : NonzeroX l, symExp (Kdiff l) (Kdiff_isHermitian l) s z y = 1 := hst_s.2 z
      have hsum_w : ∑ y : NonzeroX l, symExp (Kdiff l) (Kdiff_isHermitian l) s w y = 1 := hst_s.2 w
      have hsw_sym : ∀ y, symExp (Kdiff l) (Kdiff_isHermitian l) s y w = symExp (Kdiff l) (Kdiff_isHermitian l) s w y :=
        fun y => by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym_s w) y
      simp_rw [hsw_sym]
      have hexp : ∑ y : NonzeroX l,
          (symExp (Kdiff l) (Kdiff_isHermitian l) s z y - 1 / N) *
          (symExp (Kdiff l) (Kdiff_isHermitian l) s w y - 1 / N) =
          (∑ y, symExp (Kdiff l) (Kdiff_isHermitian l) s z y * symExp (Kdiff l) (Kdiff_isHermitian l) s w y) -
          (1 / N) * (∑ y, symExp (Kdiff l) (Kdiff_isHermitian l) s z y) -
          (1 / N) * (∑ y, symExp (Kdiff l) (Kdiff_isHermitian l) s w y) +
          ∑ _y : NonzeroX l, (1 / N) * (1 / N) := by
        have hpt : ∀ y : NonzeroX l,
            (symExp (Kdiff l) (Kdiff_isHermitian l) s z y - 1 / N) *
            (symExp (Kdiff l) (Kdiff_isHermitian l) s w y - 1 / N) =
            symExp (Kdiff l) (Kdiff_isHermitian l) s z y * symExp (Kdiff l) (Kdiff_isHermitian l) s w y -
            (1 / N) * symExp (Kdiff l) (Kdiff_isHermitian l) s z y -
            (1 / N) * symExp (Kdiff l) (Kdiff_isHermitian l) s w y + (1 / N) * (1 / N) := fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, hsum_z, hsum_w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change _ = 1 / N + (_ - 1 / N * 1 - 1 / N * 1 + N * (1 / N * (1 / N)))
      field_simp [hNpos.ne']; ring
    rw [hK_semigroup]
    have hcs : dotProduct (symExp (Kdiff l) (Kdiff_isHermitian l) s *ᵥ vz)
                          (symExp (Kdiff l) (Kdiff_isHermitian l) s *ᵥ vw) ≤
        200000 / (V (torus l) : ℝ) + (1500000 / s) ^ ((3 : ℝ) / 2) := by
      have hab : ∀ u v : NonzeroX l → ℝ, dotProduct u v ≤ (dotProduct u u + dotProduct v v) / 2 := by
        intro u v
        have hsq : 0 ≤ ∑ y : NonzeroX l, (u y - v y) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        unfold dotProduct
        have hpt : ∀ y : NonzeroX l, (u y - v y) ^ 2 = u y * u y - 2 * (u y * v y) + v y * v y :=
          fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsq
        linarith
      have h1 := hab (symExp (Kdiff l) (Kdiff_isHermitian l) s *ᵥ vz)
        (symExp (Kdiff l) (Kdiff_isHermitian l) s *ᵥ vw)
      have h2 := hphi_bound z
      have h3 := hphi_bound w
      dsimp only at h2 h3
      linarith
    have hNle : 1 / N ≤ 2 / (V (torus l) : ℝ) := by
      have hV2 : (V (torus l) : ℝ) / 2 ≤ N := by linarith
      rw [div_le_div_iff₀ hNpos hVpos]; linarith
    have hs_t : (1500000 / s) ^ ((3 : ℝ) / 2) ≤ 10000000000 * (1 + t) ^ (-(3 : ℝ) / 2) := by
      have h1t : 1 + t ≤ 3 * s := by dsimp [s]; linarith
      have hdiv : 1 / s ≤ 3 / (1 + t) := by
        rw [div_le_div_iff₀ hs0 (by linarith : (0 : ℝ) < 1 + t)]; linarith
      have hbase : 1500000 / s ≤ 4500000 / (1 + t) := calc
        1500000 / s = 1500000 * (1 / s) := by ring
        _ ≤ 1500000 * (3 / (1 + t)) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = 4500000 / (1 + t) := by ring
      have hpow := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)
      rw [Real.div_rpow (by norm_num) (by linarith : (0 : ℝ) ≤ 1 + t)] at hpow
      have hdiv_rpow : (4500000 : ℝ) ^ ((3 : ℝ) / 2) / (1 + t) ^ ((3 : ℝ) / 2) =
          (4500000 : ℝ) ^ ((3 : ℝ) / 2) * (1 + t) ^ (-(3 : ℝ) / 2) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + t), ← neg_div]
      rw [hdiv_rpow] at hpow
      have hc : (4500000 : ℝ) ^ ((3 : ℝ) / 2) ≤ 10000000000 := by
        have hsq : ((4500000 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ 10000000000 ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4500000)]
          norm_num
        have hnn : 0 ≤ (4500000 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
        nlinarith
      exact hpow.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    have hVinv : 0 < 1 / (V (torus l) : ℝ) := by positivity
    have h2V : 2 / (V (torus l) : ℝ) = 2 * (1 / (V (torus l) : ℝ)) := by ring
    have h200V : 200000 / (V (torus l) : ℝ) = 200000 * (1 / (V (torus l) : ℝ)) := by ring
    linarith

end
end Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit
