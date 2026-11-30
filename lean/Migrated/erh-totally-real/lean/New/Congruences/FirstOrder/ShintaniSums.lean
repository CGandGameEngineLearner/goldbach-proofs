import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import New.Congruences.FirstOrder.ShintaniCones
import New.Congruences.FirstOrder.ConeLatticePoints

/-!
# Sums over a coset of a lattice modulo units, as finite sums of sums over `ℕ ^ s`

For the cited input `ERH.DeligneRibetInput` (`New/Congruences/FirstOrder/OddClasses.lean`), on the
elementary route of Shintani and Cassou-Noguès
(`erh/designs/formalisation-split-odd-class-inputs-erh-27.md`, prerequisite DR-4, the part that
does not mention ideals). `K` is a totally real number field, `U` a subgroup of finite index of
totally positive units, `Λ` an additive subgroup of `K` and `x₀ ∈ K`.

* `New.OddPart.Shintani.exists_shintani_domain`: if `x₀ + Λ` is stable under `U` and every totally
  positive element has a positive integer multiple in `Λ`, there are finitely many `ℚ`-independent
  finite sets `s ⊆ Λ` of totally positive elements such that every totally positive `x ∈ x₀ + Λ`
  has exactly one pair `(u, s)` with `u ∈ U` and `u * x` in the open cone of `s` (and then
  `u * x ∈ x₀ + Λ`).
* `New.OddPart.Shintani.finite_box_inter_coset`: if a fixed nonzero integer multiplies `Λ` into
  the integers of `K` (a fractional ideal), then `x₀ + Λ` has finitely many points in the box
  `{∑ c v • v | 0 < c v ≤ 1}` of a finite set `s`.
* `New.OddPart.Shintani.tsum_cone_coset`: a sum over the points of `x₀ + Λ` in the open cone of
  `s ⊆ Λ` is the finite sum, over the points `y` of `x₀ + Λ` in the box, of the sums over
  `m ∈ ℕ ^ s` of the values at `y + ∑ m v • v`.

* `New.OddPart.Shintani.norm_eq_prod_sig`, `sig_add_sum_nsmul`: on a cone the norm is the product
  over the real places of the affine forms `m ↦ σ_w y + ∑ m v * σ_w v`.

Together: a sum over the totally positive elements of `x₀ + Λ` modulo `U` (a partial zeta function
of a ray class) is a finite sum of sums over `ℕ ^ s`, the series treated in DR-2.
-/

open NumberField Finset

namespace New.OddPart.Shintani

open New.OddPart.Arrangement

variable {K : Type*} [Field K] [NumberField K]

/-- **A coset of a fractional ideal has finitely many points in a box.** -/
theorem finite_box_inter_coset (s : Finset K) (Λ : AddSubgroup K) (x₀ : K) {d : ℤ} (hd : d ≠ 0)
    (hΛ : ∀ z ∈ Λ, IsIntegral ℤ ((d : K) * z)) :
    {y : K | y ∈ box ℚ s ∧ y - x₀ ∈ Λ}.Finite := by
  classical
  rcases Set.eq_empty_or_nonempty {y : K | y ∈ box ℚ s ∧ y - x₀ ∈ Λ} with h | ⟨y₁, hy₁⟩
  · rw [h]
    exact Set.finite_empty
  -- a bound for the embeddings of the points of the box
  set B : ℝ := ∑ v : s, ∑ φ : K →+* ℂ, ‖φ (v : K)‖ with hB
  have hbound : ∀ y ∈ box ℚ s, ∀ φ : K →+* ℂ, ‖φ y‖ ≤ B := by
    rintro y ⟨c, hc, rfl⟩ φ
    rw [map_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun v _ ↦ ?_)
    rw [Rat.smul_def, map_mul, map_ratCast, norm_mul]
    have h1 : ‖((c v : ℚ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_ratCast, abs_of_pos (Rat.cast_pos.2 (hc v).1)]
      exact_mod_cast (hc v).2
    calc ‖((c v : ℚ) : ℂ)‖ * ‖φ (v : K)‖ ≤ 1 * ‖φ (v : K)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖φ (v : K)‖ := one_mul _
      _ ≤ ∑ φ : K →+* ℂ, ‖φ (v : K)‖ :=
          single_le_sum (f := fun φ : K →+* ℂ ↦ ‖φ (v : K)‖) (fun _ _ ↦ norm_nonneg _)
            (mem_univ φ)
  have hfin := Embeddings.finite_of_norm_le K ℂ (|(d : ℝ)| * (2 * B))
  have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.2 hd
  refine (hfin.image fun z ↦ y₁ + z / (d : K)).subset fun y hy ↦ ?_
  refine ⟨(d : K) * (y - y₁), ⟨?_, fun φ ↦ ?_⟩, by field_simp; ring⟩
  · have : y - y₁ ∈ Λ := by
      have := Λ.sub_mem hy.2 hy₁.2
      simpa using this
    exact hΛ _ this
  · rw [map_mul, map_intCast, norm_mul, map_sub, Complex.norm_intCast]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ‖φ y - φ y₁‖ ≤ ‖φ y‖ + ‖φ y₁‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hbound y hy.1 φ) (hbound y₁ hy₁.1 φ)
      _ = 2 * B := by ring

/-- **A sum over the points of a coset of a lattice in an open simplicial cone** is a finite sum
of sums over `ℕ ^ s`. -/
theorem tsum_cone_coset {s : Finset K} (hs : LinearIndepOn ℚ id (s : Set K)) (Λ : AddSubgroup K)
    (hsΛ : ∀ v ∈ s, v ∈ Λ) (x₀ : K) [Fintype {y : K // y ∈ box ℚ s ∧ y - x₀ ∈ Λ}] (f : K → ℂ)
    (hf : Summable fun x : {x : K // x ∈ openCone ℚ s ∧ x - x₀ ∈ Λ} ↦ f x) :
    ∑' x : {x : K // x ∈ openCone ℚ s ∧ x - x₀ ∈ Λ}, f x =
      ∑ y : {y : K // y ∈ box ℚ s ∧ y - x₀ ∈ Λ}, ∑' m : s → ℕ, f (y + ∑ v : s, m v • (v : K)) := by
  have hf' : Summable fun p : {y : K // y ∈ box ℚ s ∧ y - x₀ ∈ Λ} × (s → ℕ) ↦
      f (conePointsEquiv hs Λ hsΛ x₀ p) := (conePointsEquiv hs Λ hsΛ x₀).summable_iff.2 hf
  rw [← (conePointsEquiv hs Λ hsΛ x₀).tsum_eq fun x ↦ f x, hf'.tsum_prod, tsum_fintype]
  rfl

variable [IsTotallyReal K]

/-- The norm of a totally positive element is positive. -/
lemma norm_pos_of_totPos {x : K} (hx : TotPos x) : 0 < Algebra.norm ℚ x := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  have hre : ∀ σ : K →ₐ[ℚ] ℂ, σ x = (((σ x).re : ℝ) : ℂ) ∧ 0 < (σ x).re := by
    intro σ
    have hreal := IsTotallyReal.complexEmbedding_isReal (σ : K →+* ℂ)
    have hconj : (starRingEnd ℂ) (σ x) = σ x := by
      have := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) x
      simpa [ComplexEmbedding.conjugate_coe_eq] using this
    have him : (σ x).im = 0 := Complex.conj_eq_iff_im.1 hconj
    exact ⟨Complex.ext rfl (by simp [him]), totPos_iff.1 hx (σ : K →+* ℂ)⟩
  have h2 : ((Algebra.norm ℚ x : ℚ) : ℂ) = ((∏ σ : K →ₐ[ℚ] ℂ, (σ x).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod, ← prod_congr rfl fun σ _ ↦ (hre σ).1]
    simpa using h
  have h3 : ((Algebra.norm ℚ x : ℚ) : ℝ) = ∏ σ : K →ₐ[ℚ] ℂ, (σ x).re := by
    apply Complex.ofReal_injective
    rw [← h2]
    simp
  have h4 : (0 : ℝ) < ((Algebra.norm ℚ x : ℚ) : ℝ) := by
    rw [h3]
    exact prod_pos fun σ _ ↦ (hre σ).2
  exact_mod_cast h4

/-- **The norm of a totally positive element is the product of its real embeddings.** -/
lemma norm_eq_prod_sig {x : K} (hx : TotPos x) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) = ∏ w : InfinitePlace K, sig w x := by
  have h := InfinitePlace.prod_eq_abs_norm x
  simp only [IsTotallyReal.mult_eq, pow_one] at h
  rw [abs_of_pos (norm_pos_of_totPos hx)] at h
  rw [← h]
  exact prod_congr rfl fun w _ ↦ by rw [← abs_sig, abs_of_pos (hx w)]

omit [NumberField K] in
/-- The embeddings of a point `y + ∑ m v • v` of a cone: an affine function of `m`. So the norm
of such a point is the product over the places of the positive linear forms
`m ↦ sig w y + ∑ m v * sig w v`, the shape of the series of DR-2. -/
lemma sig_add_sum_nsmul (w : InfinitePlace K) {s : Finset K} (y : K) (m : s → ℕ) :
    sig w (y + ∑ v : s, m v • (v : K)) = sig w y + ∑ v : s, (m v : ℝ) * sig w (v : K) := by
  rw [map_add, map_sum]
  exact congrArg _ (sum_congr rfl fun v _ ↦ by rw [map_nsmul, nsmul_eq_mul])

/-- **Shintani's decomposition for a coset of a lattice.** If `x₀ + Λ` is stable under `U` and
every totally positive element has a positive integer multiple in `Λ`, the totally positive
elements of `x₀ + Λ` modulo `U` are represented exactly once by the points of `x₀ + Λ` in finitely
many open simplicial cones with generators in `Λ`. -/
theorem exists_shintani_domain (U : Subgroup (𝓞 K)ˣ) [U.FiniteIndex]
    (hU : ∀ u ∈ U, TotPos ((u : 𝓞 K) : K)) (Λ : AddSubgroup K) (x₀ : K)
    (hΛ : ∀ v : K, TotPos v → ∃ n : ℕ, 0 < n ∧ (n : ℚ) • v ∈ Λ)
    (hstab : ∀ u ∈ U, ∀ x : K, x - x₀ ∈ Λ → ((u : 𝓞 K) : K) * x - x₀ ∈ Λ) :
    ∃ T : Finset (Finset K),
      (∀ s ∈ T, LinearIndepOn ℚ id (s : Set K)) ∧
      (∀ s ∈ T, ∀ v ∈ s, TotPos v ∧ v ∈ Λ) ∧
      (∀ s ∈ T, openCone ℚ s ⊆ {x | TotPos x}) ∧
      ∀ x : K, TotPos x → x - x₀ ∈ Λ → ∃! p : (𝓞 K)ˣ × Finset K,
        p.1 ∈ U ∧ p.2 ∈ T ∧ ((p.1 : 𝓞 K) : K) * x ∈ openCone ℚ p.2 ∧
          ((p.1 : 𝓞 K) : K) * x - x₀ ∈ Λ := by
  obtain ⟨T, hTli, hTgen, hTsub, hTuniq⟩ :=
    exists_shintani_decomposition_of_multiple U hU (· ∈ Λ) hΛ
  refine ⟨T, hTli, hTgen, hTsub, fun x hx hxΛ ↦ ?_⟩
  obtain ⟨p, ⟨hp1, hp2, hp3⟩, huniq⟩ := hTuniq x hx
  exact ⟨p, ⟨hp1, hp2, hp3, hstab p.1 hp1 x hxΛ⟩, fun p' hp' ↦ huniq p' ⟨hp'.1, hp'.2.1, hp'.2.2.1⟩⟩

end New.OddPart.Shintani
