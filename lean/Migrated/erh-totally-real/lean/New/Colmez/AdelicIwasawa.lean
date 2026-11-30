
import New.Colmez.AdelicDensity
import New.Colmez.IwasawaDeltaNonarch
import New.Colmez.PseudoThetaKeyLemma
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# The invariants `δ`, `ρ∞` on `GL₂(𝔸_F)` and their values at `g_N g₀`

For a totally real number field `K` and `𝔸 = NumberField.AdeleRing (𝓞 K) K`
(X. Yuan, S. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018), §6.2–§6.3):

* `adelicDeltaInf g = ∏_{w ∣ ∞} δ_w(g_w)`, `adelicRho g = ∏_{w ∣ ∞} ρ_w(g_w)`,
  `adelicDeltaFin g = ∏_{v ∤ ∞} δ_v(g_v)` (a `finprod`; `mulSupport_adelicDeltaFin_finite` shows
  that all but finitely many factors are `1`), and `adelicRhoDelta g = ρ∞(g) δ∞(g) δ_f(g)`, the
  function `ρ∞ δ` of (6.3.1);
* `lowerUnipGL x = (1 0; x 1)` and `rationalLowerUnip K N`, the element `g_N` of `GL₂(K) ⊂ GL₂(𝔸)`;
* `exists_forall_dvd_adelicRhoDelta`: for `g₀` with trivial components at `S ∪ ∞` and
  neighbourhoods `U_v` of `1` in `GL₂(K_v)`, `v ∈ S`, there is `M ≥ 1` such that for every
  multiple `N` of `M` the element `g_N g₀` has its components at `S` in `U_v`, the element
  `g₀⁻¹ g_N g₀` is in `GL₂(O_v)` at every finite place (`IsIntegralGL`), and
  `ρ∞ δ (g_N g₀) = (1 + i N)^(-[K : ℚ]) δ_f(g₀)`.

The last statement is the part of the proof of Lemma 6.1 from "The intersection
`K_S GL₂(A^S) ∩ g₀ GL₂(Ô_F) g₀⁻¹` is still an open compact subgroup" to
"`ρ∞(g_N) δ∞(g_N) = (1 + i N)⁻ⁿ`".
-/

noncomputable section

namespace ERH.Colmez

open NumberField IsDedekindDomain Topology Matrix Complex

section LowerUnipotent

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The lower unipotent matrix `(1 0; x 1)` as an element of `GL₂(R)`. -/
def lowerUnipGL (x : R) : GL (Fin 2) R where
  val := !![1, 0; x, 1]
  inv := !![1, 0; -x, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma lowerUnipGL_val (x : R) : (lowerUnipGL x : Matrix (Fin 2) (Fin 2) R) = !![1, 0; x, 1] :=
  rfl

lemma map_lowerUnipGL (f : R →+* R') (x : R) :
    Matrix.GeneralLinearGroup.map f (lowerUnipGL x) = lowerUnipGL (f x) := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp

lemma lowerUnipGL_zero : lowerUnipGL (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma continuous_lowerUnipGL [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (lowerUnipGL : R → GL (Fin 2) R) := by
  rw [Units.continuous_iff]
  constructor
  · refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [lowerUnipGL] <;> fun_prop

end LowerUnipotent

section FinitePlace

variable (K : Type*) [Field K] [NumberField K]

/-- The rational integer `N v` has norm `< 1` in the completion at `v`. -/
lemma norm_absNorm_lt_one (v : HeightOneSpectrum (𝓞 K)) :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion K)‖ < 1 := by
  have h := (FinitePlace.norm_lt_one_iff_mem K v ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K)).2
    (Ideal.absNorm_mem v.asIdeal)
  simpa using h

/-- Natural numbers divisible by a suitable `m ≥ 1` are as small as we wish at a finite place. -/
lemma exists_nat_forall_dvd_norm_lt (v : HeightOneSpectrum (𝓞 K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ N : ℕ, m ∣ N → ‖(N : v.adicCompletion K)‖ < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_absNorm_lt_one K v)
  have hp : 0 < Ideal.absNorm v.asIdeal :=
    lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  refine ⟨Ideal.absNorm v.asIdeal ^ k, pow_pos hp k, ?_⟩
  rintro N ⟨c, rfl⟩
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  calc ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion K)‖ ^ k * ‖(c : v.adicCompletion K)‖
      ≤ ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion K)‖ ^ k * 1 :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one _ c)
          (pow_nonneg (norm_nonneg _) k)
    _ < ε := by rwa [mul_one]

end FinitePlace

section Local

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

omit [IsUltrametricDist L] in
/-- `h ∈ GL₂(O_L)`: the entries of `h` have norm at most one and `|det h| = 1`. -/
def IsIntegralGL (h : GL (Fin 2) L) : Prop :=
  (∀ i j, ‖h.val i j‖ ≤ 1) ∧ ‖h.val.det‖ = 1

/-- `h⁻¹ g_x h ∈ GL₂(O_L)` for `g_x = (1 0; x 1)` with `x` small enough: the membership
`g_N ∈ g₀ GL₂(Ô_F) g₀⁻¹` of the proof of Lemma 6.1, at one place. -/
lemma isIntegralGL_conj_lowerUnipGL (h : GL (Fin 2) L) (x : L)
    (hx : ∀ i j, ‖x‖ * ‖((h⁻¹ : GL (Fin 2) L).val * !![0, 0; 1, 0] * h.val :
      Matrix (Fin 2) (Fin 2) L) i j‖ ≤ 1) :
    IsIntegralGL (h⁻¹ * lowerUnipGL x * h) := by
  set X : Matrix (Fin 2) (Fin 2) L := (h⁻¹ : GL (Fin 2) L).val * !![0, 0; 1, 0] * h.val with hX
  have hu : (lowerUnipGL x).val = 1 + x • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) L) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hh : (h⁻¹ : GL (Fin 2) L).val * h.val = 1 := Units.inv_mul h
  have hval : (h⁻¹ * lowerUnipGL x * h : GL (Fin 2) L).val = 1 + x • X := by
    change (h⁻¹ : GL (Fin 2) L).val * (lowerUnipGL x).val * h.val = _
    rw [hu, hX, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hh, Matrix.mul_smul,
      Matrix.smul_mul]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have h2 : (h⁻¹ * lowerUnipGL x * h : GL (Fin 2) L).val i j =
        (1 : Matrix (Fin 2) (Fin 2) L) i j + x * X i j := by
      rw [hval]
      simp
    rw [h2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    · rw [norm_mul]
      exact hx i j
  · have hdetu : (lowerUnipGL x).val.det = 1 := by
      rw [lowerUnipGL_val, Matrix.det_fin_two_of]
      ring
    have h3 : (h⁻¹ * lowerUnipGL x * h : GL (Fin 2) L).val.det = 1 := by
      change ((h⁻¹ : GL (Fin 2) L).val * (lowerUnipGL x).val * h.val).det = 1
      rw [Matrix.det_mul, Matrix.det_mul, hdetu, mul_one, ← Matrix.det_mul, hh, Matrix.det_one]
    rw [h3, norm_one]

/-- `δ_v(g_x h) = δ_v(h)` over a non-archimedean field, for `g_x = (1 0; x 1)` with `x` small
enough that `h⁻¹ g_x h` is integral: the step "`g g₀ = g₀ · g₀⁻¹ g g₀ ∈ g₀ GL₂(Ô_F)`, then
`δ_f(g g₀) = δ_f(g₀)`" of the proof of Lemma 6.1, at one place. -/
lemma nonarchDelta_lowerUnipGL_mul (h : GL (Fin 2) L) (x : L)
    (hx : ∀ i j, ‖x‖ * ‖((h⁻¹ : GL (Fin 2) L).val * !![0, 0; 1, 0] * h.val :
      Matrix (Fin 2) (Fin 2) L) i j‖ ≤ 1) :
    nonarchDelta ((lowerUnipGL x).val * h.val) = nonarchDelta h.val := by
  obtain ⟨hint, hdet⟩ := isIntegralGL_conj_lowerUnipGL h x hx
  have h1 : (lowerUnipGL x).val * h.val = h.val * (h⁻¹ * lowerUnipGL x * h : GL (Fin 2) L).val := by
    have h2 : lowerUnipGL x * h = h * (h⁻¹ * lowerUnipGL x * h) := by group
    exact congrArg Units.val h2
  rw [h1, nonarchDelta_mul_of_integral _ _ hint hdet]

omit [IsUltrametricDist L] in
/-- `δ_v` is positive on invertible matrices. -/
lemma nonarchDelta_pos (h : GL (Fin 2) L) : 0 < nonarchDelta h.val := by
  have hdeth : h.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
  have hrow : 0 < max ‖h.val 1 0‖ ‖h.val 1 1‖ := by
    by_contra hcon
    have h0 : max ‖h.val 1 0‖ ‖h.val 1 1‖ ≤ 0 := not_lt.1 hcon
    have h10 : h.val 1 0 = 0 := norm_le_zero_iff.1 ((le_max_left _ _).trans h0)
    have h11 : h.val 1 1 = 0 := norm_le_zero_iff.1 ((le_max_right _ _).trans h0)
    apply hdeth
    rw [Matrix.det_fin_two, h10, h11]
    ring
  exact div_pos (Real.sqrt_pos.2 (norm_pos_iff.2 hdeth)) hrow

end Local

section Adelic

variable (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- The component of `g ∈ GL₂(𝔸)` at a real place, as a real matrix. -/
def realComponent (w : InfinitePlace K) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ((evalInfiniteGL K w g : GL (Fin 2) w.Completion) : Matrix (Fin 2) (Fin 2) w.Completion).map
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal (NumberField.IsTotallyReal.isReal w))

omit [NumberField.IsTotallyReal K] in
/-- The component of `g ∈ GL₂(𝔸)` at a finite place, as a matrix. -/
def finiteComponent (v : HeightOneSpectrum (𝓞 K)) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    Matrix (Fin 2) (Fin 2) (v.adicCompletion K) :=
  ((evalFiniteGL K v g : GL (Fin 2) (v.adicCompletion K)) :
    Matrix (Fin 2) (Fin 2) (v.adicCompletion K))

/-- `δ∞(g) = ∏_{w ∣ ∞} δ_w(g_w)`. -/
def adelicDeltaInf (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) : ℝ :=
  ∏ w : InfinitePlace K, realDelta (realComponent K w g)

/-- `ρ∞(g) = ∏_{w ∣ ∞} ρ_w(g_w)`. -/
def adelicRho (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) : ℂ :=
  ∏ w : InfinitePlace K, realRho (realComponent K w g)

omit [NumberField.IsTotallyReal K] in
/-- `δ_f(g) = ∏_{v ∤ ∞} δ_v(g_v)`. -/
def adelicDeltaFin (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), nonarchDelta (finiteComponent K v g)

/-- The function `ρ∞ δ = ρ∞ δ∞ δ_f` on `GL₂(𝔸)` of the relation (6.3.1). -/
def adelicRhoDelta (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) : ℂ :=
  adelicRho K g * ((adelicDeltaInf K g * adelicDeltaFin K g : ℝ) : ℂ)

omit [NumberField.IsTotallyReal K] in
/-- The element `g_N = (1 0; N 1)` of `GL₂(K) ⊂ GL₂(𝔸)`. -/
def rationalLowerUnip (N : ℕ) : GL (Fin 2) (AdeleRing (𝓞 K) K) :=
  Matrix.GeneralLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K)) (lowerUnipGL (N : K))

omit [NumberField.IsTotallyReal K] in
lemma rationalLowerUnip_mem (N : ℕ) : rationalLowerUnip K N ∈ rationalGL K (Fin 2) :=
  ⟨_, rfl⟩

omit [NumberField.IsTotallyReal K] in
lemma evalFiniteGL_rationalLowerUnip (v : HeightOneSpectrum (𝓞 K)) (N : ℕ) :
    evalFiniteGL K v (rationalLowerUnip K N) = lowerUnipGL (N : v.adicCompletion K) := by
  rw [evalFiniteGL, rationalLowerUnip, map_lowerUnipGL, map_lowerUnipGL, map_natCast, map_natCast]

omit [NumberField.IsTotallyReal K] in
lemma evalInfiniteGL_rationalLowerUnip (w : InfinitePlace K) (N : ℕ) :
    evalInfiniteGL K w (rationalLowerUnip K N) = lowerUnipGL (N : w.Completion) := by
  rw [evalInfiniteGL, rationalLowerUnip, map_lowerUnipGL, map_lowerUnipGL, map_natCast,
    map_natCast]

/-- At a real place where `g₀` is trivial, the component of `g_N g₀` is `(1 0; N 1)`. -/
lemma realComponent_rationalLowerUnip_mul (w : InfinitePlace K) (N : ℕ)
    {g₀ : GL (Fin 2) (AdeleRing (𝓞 K) K)} (hg₀ : evalInfiniteGL K w g₀ = 1) :
    realComponent K w (rationalLowerUnip K N * g₀) = lowerUnipotent (N : ℝ) := by
  rw [realComponent, map_mul, hg₀, mul_one, evalInfiniteGL_rationalLowerUnip]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent]

omit [NumberField.IsTotallyReal K] in
lemma finiteComponent_rationalLowerUnip_mul (v : HeightOneSpectrum (𝓞 K)) (N : ℕ)
    (g₀ : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    finiteComponent K v (rationalLowerUnip K N * g₀) =
      (lowerUnipGL (N : v.adicCompletion K)).val * (evalFiniteGL K v g₀).val := by
  rw [finiteComponent, map_mul, evalFiniteGL_rationalLowerUnip]
  rfl

omit [NumberField.IsTotallyReal K] in
/-- An adele has norm `> 1` at only finitely many finite places. -/
lemma finite_one_lt_norm_evalFinite (a : AdeleRing (𝓞 K) K) :
    {v : HeightOneSpectrum (𝓞 K) | 1 < ‖evalFinite K v a‖}.Finite :=
  (FiniteAdeleRing.finite_valued_one_lt a.2).subset fun _ hv ↦
    Valued.toNormedField.one_lt_norm_iff.1 hv

omit [NumberField.IsTotallyReal K] in
/-- The matrix `g₀⁻¹ (0 0; 1 0) g₀` over the adeles: `g₀⁻¹ g_N g₀ = 1 + N · g₀⁻¹ (0 0; 1 0) g₀`. -/
def conjLower (g₀ : GL (Fin 2) (AdeleRing (𝓞 K) K)) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K) :=
  (g₀⁻¹ : GL (Fin 2) (AdeleRing (𝓞 K) K)).val * !![0, 0; 1, 0] * g₀.val

omit [NumberField.IsTotallyReal K] in
lemma conjLower_eval (v : HeightOneSpectrum (𝓞 K)) (g₀ : GL (Fin 2) (AdeleRing (𝓞 K) K))
    (i j : Fin 2) :
    evalFinite K v (conjLower K g₀ i j) =
      (((evalFiniteGL K v g₀)⁻¹ : GL (Fin 2) (v.adicCompletion K)).val * !![0, 0; 1, 0] *
        (evalFiniteGL K v g₀).val : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j := by
  have hE : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)).map (evalFinite K v) =
      !![0, 0; 1, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [-evalFinite_apply]
  have h : (conjLower K g₀).map (evalFinite K v) =
      ((evalFiniteGL K v g₀)⁻¹ : GL (Fin 2) (v.adicCompletion K)).val * !![0, 0; 1, 0] *
        (evalFiniteGL K v g₀).val := by
    rw [conjLower, Matrix.map_mul, Matrix.map_mul, hE, ← map_inv]
    rfl
  rw [← h, Matrix.map_apply]

/-- **The value of `ρ∞ δ` at `g_N g₀`** (Yuan–Zhang, proof of Lemma 6.1). Let `g₀ ∈ GL₂(𝔸)` have
trivial components at `S ∪ ∞` and let `U v` be a neighbourhood of `1` in `GL₂(K_v)` for `v ∈ S`.
There is `M ≥ 1` such that for every multiple `N` of `M`: the components of `g_N g₀` at the places
of `S` are in `U v`, and `ρ∞ δ (g_N g₀) = (1 + i N)^(-d) · δ_f(g₀)`, where `d` is the number of
(real) infinite places, i.e. `[K : ℚ]`. -/
theorem exists_forall_dvd_adelicRhoDelta (S : Finset (HeightOneSpectrum (𝓞 K)))
    (U : ∀ v : HeightOneSpectrum (𝓞 K), Set (GL (Fin 2) (v.adicCompletion K)))
    (hU : ∀ v ∈ S, U v ∈ 𝓝 1) {g₀ : GL (Fin 2) (AdeleRing (𝓞 K) K)}
    (hg₀ : g₀ ∈ trivialAt K S (Fin 2)) :
    ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ, M ∣ N →
      (∀ v ∈ S, evalFiniteGL K v (rationalLowerUnip K N * g₀) ∈ U v) ∧
      (∀ v : HeightOneSpectrum (𝓞 K),
        IsIntegralGL (evalFiniteGL K v (g₀⁻¹ * rationalLowerUnip K N * g₀))) ∧
      adelicRhoDelta K (rationalLowerUnip K N * g₀) =
        ((1 + (N : ℂ) * I)⁻¹) ^ Fintype.card (InfinitePlace K) * (adelicDeltaFin K g₀ : ℂ) := by
  classical
  -- at each finite place, `N` divisible enough makes `g₀⁻¹ g_N g₀` integral
  have hA : ∀ v : HeightOneSpectrum (𝓞 K), ∃ m : ℕ, 0 < m ∧ ∀ N : ℕ, m ∣ N → ∀ i j : Fin 2,
      ‖(N : v.adicCompletion K)‖ * ‖evalFinite K v (conjLower K g₀ i j)‖ ≤ 1 := by
    intro v
    set C : ℝ := 1 + ∑ i : Fin 2, ∑ j : Fin 2, ‖evalFinite K v (conjLower K g₀ i j)‖ with hC
    have hCpos : 0 < C := by positivity
    obtain ⟨m, hm, hmN⟩ := exists_nat_forall_dvd_norm_lt K v (ε := 1 / C) (by positivity)
    refine ⟨m, hm, fun N hN i j ↦ ?_⟩
    have h1 := (hmN N hN).le
    have h2 : ‖evalFinite K v (conjLower K g₀ i j)‖ ≤ C := by
      have h3 : ∑ j : Fin 2, ‖evalFinite K v (conjLower K g₀ i j)‖ ≤
          ∑ i : Fin 2, ∑ j : Fin 2, ‖evalFinite K v (conjLower K g₀ i j)‖ :=
        Finset.single_le_sum
          (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖evalFinite K v (conjLower K g₀ i j)‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have h4 : ‖evalFinite K v (conjLower K g₀ i j)‖ ≤
          ∑ j : Fin 2, ‖evalFinite K v (conjLower K g₀ i j)‖ :=
        Finset.single_le_sum
          (f := fun j : Fin 2 ↦ ‖evalFinite K v (conjLower K g₀ i j)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      linarith
    calc ‖(N : v.adicCompletion K)‖ * ‖evalFinite K v (conjLower K g₀ i j)‖
        ≤ 1 / C * C := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 1 := by field_simp
  choose m hm_pos hm using hA
  -- the finitely many places where `g₀⁻¹ (0 0; 1 0) g₀` is not integral
  set B : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | ∃ i j : Fin 2, 1 < ‖evalFinite K v (conjLower K g₀ i j)‖} with hBdef
  have hB : B.Finite := by
    have hBu : B = ⋃ i : Fin 2, ⋃ j : Fin 2,
        {v | 1 < ‖evalFinite K v (conjLower K g₀ i j)‖} := by
      ext v
      simp [hBdef]
    rw [hBu]
    exact Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦
      finite_one_lt_norm_evalFinite K _
  -- at the places of `S`, `N` divisible enough puts `g_N` in `U v`
  have hC : ∀ v : HeightOneSpectrum (𝓞 K), ∃ m' : ℕ, 0 < m' ∧
      (v ∈ S → ∀ N : ℕ, m' ∣ N → lowerUnipGL (N : v.adicCompletion K) ∈ U v) := by
    intro v
    by_cases hv : v ∈ S
    · have hnhds : (lowerUnipGL : v.adicCompletion K → GL (Fin 2) (v.adicCompletion K)) ⁻¹' U v ∈
          𝓝 (0 : v.adicCompletion K) :=
        continuous_lowerUnipGL.continuousAt.preimage_mem_nhds
          (by rw [lowerUnipGL_zero]; exact hU v hv)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
      obtain ⟨m', hm', hm'N⟩ := exists_nat_forall_dvd_norm_lt K v hε
      exact ⟨m', hm', fun _ N hN ↦ hball (by rw [mem_ball_zero_iff]; exact hm'N N hN)⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hv⟩
  choose m' hm'_pos hm' using hC
  refine ⟨(∏ v ∈ hB.toFinset, m v) * ∏ v ∈ S, m' v,
    Nat.mul_pos (Finset.prod_pos fun v _ ↦ hm_pos v) (Finset.prod_pos fun v _ ↦ hm'_pos v),
    fun N hN ↦ ?_⟩
  -- at every finite place `g₀⁻¹ g_N g₀` is small enough
  have hsmall : ∀ (v : HeightOneSpectrum (𝓞 K)) (i j : Fin 2),
      ‖(N : v.adicCompletion K)‖ *
        ‖(((evalFiniteGL K v g₀)⁻¹ : GL (Fin 2) (v.adicCompletion K)).val * !![0, 0; 1, 0] *
          (evalFiniteGL K v g₀).val : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j‖ ≤ 1 := by
    intro v i j
    rw [← conjLower_eval]
    by_cases hvB : v ∈ B
    · exact hm v N ((Finset.dvd_prod_of_mem m (hB.mem_toFinset.2 hvB)).trans
        ((dvd_mul_right _ _).trans hN)) i j
    · have hX : ‖evalFinite K v (conjLower K g₀ i j)‖ ≤ 1 := by
        by_contra h
        exact hvB ⟨i, j, not_le.1 h⟩
      calc ‖(N : v.adicCompletion K)‖ * ‖evalFinite K v (conjLower K g₀ i j)‖
          ≤ 1 * 1 := mul_le_mul (IsUltrametricDist.norm_natCast_le_one _ N) hX
            (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [map_mul, hg₀.2 v hv, mul_one, evalFiniteGL_rationalLowerUnip]
    exact hm' v hv N ((Finset.dvd_prod_of_mem m' hv).trans ((dvd_mul_left _ _).trans hN))
  · intro v
    rw [map_mul, map_mul, map_inv, evalFiniteGL_rationalLowerUnip]
    exact isIntegralGL_conj_lowerUnipGL _ _ (hsmall v)
  · have hfin : adelicDeltaFin K (rationalLowerUnip K N * g₀) = adelicDeltaFin K g₀ := by
      refine finprod_congr fun v ↦ ?_
      rw [finiteComponent_rationalLowerUnip_mul]
      change _ = nonarchDelta (evalFiniteGL K v g₀).val
      exact nonarchDelta_lowerUnipGL_mul _ _ (hsmall v)
    have hinf : ∀ w : InfinitePlace K,
        realComponent K w (rationalLowerUnip K N * g₀) = lowerUnipotent (N : ℝ) :=
      fun w ↦ realComponent_rationalLowerUnip_mul K w N (hg₀.1 w)
    rw [adelicRhoDelta, adelicRho, adelicDeltaInf, hfin]
    simp only [hinf, Finset.prod_const, Finset.card_univ]
    have hval := realRho_mul_realDelta_lowerUnipotent (N : ℝ)
    push_cast at hval ⊢
    rw [← hval, mul_pow]
    ring

end Adelic

end ERH.Colmez
