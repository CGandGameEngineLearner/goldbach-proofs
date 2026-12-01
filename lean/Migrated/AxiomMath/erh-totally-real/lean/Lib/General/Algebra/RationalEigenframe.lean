import Lib.General.Algebra.CountableOrbitDescent

/-!
# A frame of common eigenvectors of rational matrices is rational up to scaling

Let `K` be a countable field with a map to `ℂ`. Let `J` be an invertible complex matrix whose
columns are common eigenvectors of a family of matrices `M a` with entries in `K`, with
eigenvalues `χ a s` in `K`, and suppose that the eigenvalue systems of different columns differ.
Then every column of `J` is a complex multiple of a vector with coordinates in `K`
(`New.exists_scale_rational_frame`).

In the application `J` is the differential at the origin of an étale chart of a CM abelian
variety over `K` along its exponential map, the `M a` are the matrices of the complex
multiplications in the chart, and the scalars are the inverses of the periods.

## Main results

* `New.exists_rational_multiple_of_eigen`: a complex vector that spans the common eigenspace of
  rational matrices for a rational system of eigenvalues is a multiple of a rational vector.
* `New.exists_scale_rational_frame`: the statement on the columns of `J`.

## Relation to the literature

Known and elementary: an eigenspace of a matrix over `K` for an eigenvalue in `K` is defined
over `K`. The proof here goes through the automorphisms of `ℂ` over `K`
(`New.CountableOrbit.span_rational_eq`), which avoids ranks under extension of scalars.
-/

noncomputable section

namespace New

variable {K : Type} {ι X 𝒜 : Type*} [Field K] [Countable K] [Algebra K ℂ] [Fintype ι]

/-- **A vector spanning a rational eigenspace is a multiple of a rational vector.** Let `M a` be
matrices over `K` and `χ a` scalars of `K`. If the complex solutions `w` of the equations
`M a w = χ a • w` are the multiples of one non-zero vector `v`, then a non-zero multiple of `v` has
coordinates in `K`. -/
theorem exists_rational_multiple_of_eigen (M : 𝒜 → ι → ι → K) (χ : 𝒜 → K) (v : ι → ℂ)
    (hv : v ≠ 0)
    (hev : ∀ a i, ∑ k, algebraMap K ℂ (M a i k) * v k = algebraMap K ℂ (χ a) * v i)
    (hline : ∀ w : ι → ℂ,
      (∀ a i, ∑ k, algebraMap K ℂ (M a i k) * w k = algebraMap K ℂ (χ a) * w i) →
        ∃ μ : ℂ, w = μ • v) :
    ∃ (u : ι → K) (lam : ℂ), lam ≠ 0 ∧ ∀ i, lam * v i = algebraMap K ℂ (u i) := by
  classical
  -- the eigenspace, as a subspace of the finitely supported vectors
  let W : Submodule ℂ (ι →₀ ℂ) :=
    { carrier := {w | ∀ a i, ∑ k, algebraMap K ℂ (M a i k) * w k = algebraMap K ℂ (χ a) * w i}
      zero_mem' := by
        intro a i
        simp
      add_mem' := by
        intro w w' hw hw' a i
        simp only [Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, hw a i, hw' a i]
      smul_mem' := by
        intro c w hw a i
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [mul_left_comm, ← hw a i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }
  let F : Subfield ℂ := (algebraMap K ℂ).fieldRange
  let H : Set (ℂ ≃+* ℂ) := Set.range fun τ : ℂ ≃ₐ[K] ℂ ↦ (τ : ℂ ≃+* ℂ)
  have hH (x : ℂ) (hx : ∀ τ ∈ H, τ x = x) : x ∈ F := by
    obtain ⟨y, hy⟩ := CountableOrbit.mem_range_of_forall_apply_eq (K := K)
      fun τ ↦ hx (τ : ℂ ≃+* ℂ) ⟨τ, rfl⟩
    exact RingHom.mem_fieldRange.2 ⟨y, hy⟩
  have hW (τ : ℂ ≃+* ℂ) (hτ : τ ∈ H) (w : ι →₀ ℂ) (hw : w ∈ W) :
      Finsupp.mapRange τ (map_zero τ) w ∈ W := by
    obtain ⟨τ', rfl⟩ := hτ
    intro a i
    have h := congrArg τ' (hw a i)
    simp only [map_sum, map_mul, AlgEquiv.commutes] at h
    simpa using h
  have hspan := CountableOrbit.span_rational_eq F H hH W hW
  -- a non-zero rational vector of the eigenspace
  let v' : ι →₀ ℂ := Finsupp.equivFunOnFinite.symm v
  have hv'W : v' ∈ W := fun a i ↦ by simpa [v'] using hev a i
  have hv'0 : v' ≠ 0 := by
    intro h0
    apply hv
    funext i
    have := congrArg (fun w : ι →₀ ℂ ↦ w i) h0
    simpa [v'] using this
  obtain ⟨w, ⟨hwW, hwF⟩, hw0⟩ : ∃ w, (w ∈ W ∧ ∀ i, w i ∈ F) ∧ w ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : Submodule.span ℂ {w : ι →₀ ℂ | w ∈ W ∧ ∀ i, w i ∈ F} = ⊥ := by
      rw [Submodule.span_eq_bot]
      exact fun w hw ↦ hall w hw
    rw [hbot] at hspan
    rw [← hspan] at hv'W
    exact hv'0 ((Submodule.mem_bot ℂ).1 hv'W)
  obtain ⟨μ, hμ⟩ := hline w hwW
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    apply hw0
    ext i
    have := congrFun hμ i
    simpa using this
  choose u hu using fun i ↦ RingHom.mem_fieldRange.1 (hwF i)
  refine ⟨u, μ, hμ0, fun i ↦ ?_⟩
  have := congrFun hμ i
  rw [Pi.smul_apply, smul_eq_mul] at this
  rw [← this]
  exact (hu i).symm

variable [Fintype X]

/-- **A frame of common eigenvectors is rational up to scaling.** Let the columns of `J` span
`ℂ^ι` and be linearly independent, and be common eigenvectors of matrices `M a` over `K` with
eigenvalues `χ a s` in `K` that separate the columns. Then there are non-zero scalars `t s` such
that the entries `t s * J i s` lie in `K`. -/
theorem exists_scale_rational_frame (J : ι → X → ℂ)
    (hspan : ∀ w : ι → ℂ, ∃ μ : X → ℂ, ∀ i, w i = ∑ s, μ s * J i s)
    (hindep : ∀ μ : X → ℂ, (∀ i, ∑ s, μ s * J i s = 0) → μ = 0)
    (M : 𝒜 → ι → ι → K) (χ : 𝒜 → X → K)
    (hev : ∀ a i s, ∑ k, algebraMap K ℂ (M a i k) * J k s = algebraMap K ℂ (χ a s) * J i s)
    (hsep : ∀ s s', s ≠ s' → ∃ a, χ a s ≠ χ a s') :
    ∃ t : X → ℂ, (∀ s, t s ≠ 0) ∧ ∀ i s, t s * J i s ∈ (algebraMap K ℂ).range := by
  classical
  have key (s₀ : X) : ∃ (u : ι → K) (lam : ℂ), lam ≠ 0 ∧
      ∀ i, lam * J i s₀ = algebraMap K ℂ (u i) := by
    refine exists_rational_multiple_of_eigen (fun a ↦ M a) (fun a ↦ χ a s₀) (fun i ↦ J i s₀)
      ?_ (fun a i ↦ hev a i s₀) fun w hw ↦ ?_
    · -- a column is not zero
      intro h0
      have := hindep (Pi.single s₀ 1) fun i ↦ by
        rw [Finset.sum_eq_single s₀]
        · simpa using congrFun h0 i
        · intro s _ hs
          simp [hs]
        · intro h
          exact absurd (Finset.mem_univ s₀) h
      have h1 := congrFun this s₀
      simp at h1
    · -- the eigenspace is the line of the column
      obtain ⟨μ, hμ⟩ := hspan w
      have hzero : ∀ s, s ≠ s₀ → μ s = 0 := by
        intro s hs
        obtain ⟨a, ha⟩ := hsep s s₀ hs
        have h1 := hindep (fun s' ↦ μ s' * (algebraMap K ℂ (χ a s') - algebraMap K ℂ (χ a s₀)))
          fun i ↦ by
            have h2 := hw a i
            simp only [hμ] at h2
            have h3 : ∑ k, algebraMap K ℂ (M a i k) * ∑ s', μ s' * J k s' =
                ∑ s', μ s' * (algebraMap K ℂ (χ a s') * J i s') := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [← hev a i s', Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
            rw [h3, Finset.mul_sum] at h2
            have h4 : ∑ s', μ s' * (algebraMap K ℂ (χ a s') - algebraMap K ℂ (χ a s₀)) * J i s' =
                ∑ s', μ s' * (algebraMap K ℂ (χ a s') * J i s') -
                  ∑ s', algebraMap K ℂ (χ a s₀) * (μ s' * J i s') := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun s' _ ↦ by ring
            rw [h4, h2, sub_self]
        have h5 := congrFun h1 s
        have h6 : algebraMap K ℂ (χ a s) - algebraMap K ℂ (χ a s₀) ≠ 0 :=
          sub_ne_zero.2 fun h ↦ ha ((algebraMap K ℂ).injective h)
        exact (mul_eq_zero.1 h5).resolve_right h6
      refine ⟨μ s₀, funext fun i ↦ ?_⟩
      rw [hμ i, Finset.sum_eq_single s₀]
      · rfl
      · intro s _ hs
        rw [hzero s hs, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ s₀) h
  choose u lam hlam hu using key
  exact ⟨lam, hlam, fun i s ↦ ⟨u s i, (hu s i).symm⟩⟩

end New
