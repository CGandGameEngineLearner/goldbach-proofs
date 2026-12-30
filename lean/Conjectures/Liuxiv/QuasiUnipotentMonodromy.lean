import Mathlib

/-! Liu, v2, Lemma 21.10(1), p. 316. The eigenvalue argument for tame monodromy. -/

namespace Liuxiv.QuasiUnipotentMonodromy

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem transport (A : End K V) (g : (End K V)ˣ) {μ : K}
    (h : A.HasEigenvalue μ) : ((g : End K V) * A * ↑g⁻¹).HasEigenvalue μ := by
  obtain ⟨x, hx, hne⟩ := h.exists_hasEigenvector
  have cancel : (↑g⁻¹ : End K V) ((g : End K V) x) = x := by
    rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  refine hasEigenvalue_of_hasEigenvector (x := (g : End K V) x) ⟨?_, ?_⟩
  · rw [mem_eigenspace_iff, mul_apply_eq_comp, cancel, mul_apply_eq_comp,
      mem_eigenspace_iff.mp hx, map_smul]
  · intro hz
    exact hne (by simpa [hz] using cancel.symm)

theorem hasEigenvalue_conj_iff (A : Module.End K V)
    (g : (Module.End K V)ˣ) (μ : K)
    : ((g : Module.End K V) * A * (↑g⁻¹ : Module.End K V)).HasEigenvalue μ ↔ A.HasEigenvalue μ := by
  refine ⟨fun h => ?_, transport A g⟩
  simpa [mul_assoc] using transport _ g⁻¹ h

theorem hasEigenvalue_pow_of_conj (A : Module.End K V)
    (g : (Module.End K V)ˣ) (N : ℕ)
    (hconj : (g : Module.End K V) * A * (↑g⁻¹ : Module.End K V) = A ^ N)
    {μ : K} (hμ : A.HasEigenvalue μ) : A.HasEigenvalue (μ ^ N) := by
  apply (hasEigenvalue_conj_iff A g _).mp
  rw [hconj]
  exact hμ.pow N

theorem ne_zero_of_hasEigenvalue {A : Module.End K V} (hA : IsUnit A)
    {μ : K} (hμ : A.HasEigenvalue μ) : μ ≠ 0 := by
  rintro rfl
  exact (spectrum.zero_notMem_iff K).mpr hA hμ.mem_spectrum

/-- Two distinct iterates agree, even if taking powers is not injective. -/
private theorem collision [FiniteDimensional K V] {A : End K V} {N : ℕ}
    (hm : Set.MapsTo (fun x : K => x ^ N) {x | A.HasEigenvalue x} {x | A.HasEigenvalue x})
    {μ : K} (hμ : A.HasEigenvalue μ) :
    ∃ i j : ℕ, i < j ∧ μ ^ (N ^ i) = μ ^ (N ^ j) := by
  let seq : ℕ → A.Eigenvalues := fun i => ⟨μ ^ (N ^ i), by
    have hi := hm.iterate i hμ
    rw [pow_iterate] at hi
    exact hi⟩
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite seq
  rcases hij.lt_or_gt with h | h
  · exact ⟨i, j, h, congrArg Subtype.val e⟩
  · exact ⟨j, i, h, congrArg Subtype.val e.symm⟩

private theorem sub_power {μ : K} (hne : μ ≠ 0) {a b : ℕ}
    (hlt : a < b) (he : μ ^ a = μ ^ b) : μ ^ (b - a) = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero a hne)
  rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, he]

theorem exists_pow_eq_one_of_hasEigenvalue [FiniteDimensional K V] {A : Module.End K V} (hA : IsUnit A)
    (g : (Module.End K V)ˣ)
    {N : ℕ} (hN : 2 ≤ N)
    (hconj : (g : Module.End K V) * A * (↑g⁻¹ : Module.End K V) = A ^ N)
    {μ : K} (hμ : A.HasEigenvalue μ)
    : ∃ m : ℕ, 0 < m ∧ μ ^ m = 1 := by
  obtain ⟨i, j, hij, e⟩ := collision (N := N)
    (fun _ hx => hasEigenvalue_pow_of_conj A g N hconj hx) hμ
  have hlt : N ^ i < N ^ j := pow_right_strictMono₀ (by omega : 1 < N) hij
  exact ⟨_, Nat.sub_pos_of_lt hlt, sub_power (ne_zero_of_hasEigenvalue hA hμ) hlt e⟩

theorem bijOn_pow_eigenvalues [IsAlgClosed K] [FiniteDimensional K V] {A : Module.End K V}
    (g : (Module.End K V)ˣ)
    {N : ℕ} (hN : 0 < N)
    (hconj : (g : Module.End K V) * A * (↑g⁻¹ : Module.End K V) = A ^ N)
    : Set.BijOn (fun μ : K => μ ^ N) {μ | A.HasEigenvalue μ} {μ | A.HasEigenvalue μ} := by
  refine (A.finite_hasEigenvalue.surjOn_iff_bijOn_of_mapsTo
    (fun _ hx => hasEigenvalue_pow_of_conj A g N hconj hx)).mp ?_
  intro μ hμ
  have hs := ((hasEigenvalue_conj_iff A g μ).mpr hμ).mem_spectrum
  rw [hconj, spectrum.map_pow_of_pos A hN] at hs
  obtain ⟨x, hx, e⟩ := hs
  exact ⟨x, HasEigenvalue.of_mem_spectrum hx, e⟩

theorem exists_pow_pow_sub_one_eq_one [IsAlgClosed K] [FiniteDimensional K V] {A : Module.End K V} (hA : IsUnit A)
    (g : (Module.End K V)ˣ)
    {N : ℕ} (hN : 2 ≤ N)
    (hconj : (g : Module.End K V) * A * (↑g⁻¹ : Module.End K V) = A ^ N)
    {μ : K} (hμ : A.HasEigenvalue μ)
    : ∃ k : ℕ, 0 < k ∧ μ ^ (N ^ k - 1) = 1 := by
  have hb := bijOn_pow_eigenvalues g (by omega : 0 < N) hconj
  obtain ⟨i, j, hij, e⟩ := collision hb.mapsTo hμ
  have inj := hb.injOn.iterate hb.mapsTo i
  have hm := hb.mapsTo.iterate (j - i) hμ
  rw [pow_iterate] at inj hm
  have he : μ = μ ^ (N ^ (j - i)) := by
    apply inj hμ hm
    change μ ^ (N ^ i) = (μ ^ (N ^ (j - i))) ^ (N ^ i)
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hij.le, e]
  have hlt : 1 < N ^ (j - i) := one_lt_pow₀ (by omega) (by omega)
  exact ⟨_, Nat.sub_pos_of_lt hij, sub_power (ne_zero_of_hasEigenvalue hA hμ) hlt
    (by rwa [pow_one])⟩

/-- If the only possible eigenvalue is one, its generalized eigenspace spans. -/
private theorem nilpotent_sub_one [IsAlgClosed K] [FiniteDimensional K V]
    (B : End K V) (h : ∀ x, B.HasEigenvalue x → x = 1) : IsNilpotent (B - 1) := by
  have top : ⊤ ≤ B.maxGenEigenspace 1 := by
    rw [← iSup_maxGenEigenspace_eq_top B]
    refine iSup_le fun x => ?_
    by_cases hx : B.maxGenEigenspace x = ⊥
    · rw [hx]
      exact bot_le
    · have he : B.HasUnifEigenvalue x ⊤ := hx
      rw [h x (he.lt zero_lt_one)]
  rw [maxGenEigenspace_eq_genEigenspace_finrank] at top
  refine ⟨finrank K V, ?_⟩
  apply LinearMap.ext
  intro x
  have hx := mem_genEigenspace_nat.mp (top (Submodule.mem_top (x := x)))
  simpa only [one_smul, LinearMap.mem_ker, LinearMap.zero_apply] using hx

theorem exists_pow_sub_one_isNilpotent [IsAlgClosed K] [FiniteDimensional K V] {A : Module.End K V} (hA : IsUnit A)
    (g : (Module.End K V)ˣ)
    {N : ℕ} (hN : 2 ≤ N)
    (hconj : (g : Module.End K V) * A * (↑g⁻¹ : Module.End K V) = A ^ N)
    : ∃ M : ℕ, 0 < M ∧ IsNilpotent (A ^ M - 1) := by
  classical
  -- A product works also for the empty spectrum (the zero vector space).
  have roots : ∀ x : A.Eigenvalues, ∃ m : ℕ, 0 < m ∧ x.val ^ m = 1 :=
    fun x => exists_pow_eq_one_of_hasEigenvalue hA g hN hconj x.property
  choose m hp hm using roots
  let M := ∏ x, m x
  have hM : 0 < M := Finset.prod_pos fun x _ => hp x
  refine ⟨M, hM, nilpotent_sub_one _ ?_⟩
  intro y hy
  have hs := hy.mem_spectrum
  rw [spectrum.map_pow_of_pos A hM] at hs
  obtain ⟨x, hx, rfl⟩ := hs
  let z : A.Eigenvalues := ⟨x, HasEigenvalue.of_mem_spectrum hx⟩
  have hd : m z ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ z)
  obtain ⟨d, hd⟩ := hd
  change z.val ^ M = 1
  rw [hd, pow_mul, hm, one_pow]

section Examples

noncomputable def diagUnit (c : ℚ) (hc : c ≠ 0) : (Module.End ℚ (Fin 2 → ℚ))ˣ :=
  { val := Matrix.toLin' !![c, 0; 0, 1]
    inv := Matrix.toLin' !![c⁻¹, 0; 0, 1]
    val_inv := by
      apply LinearMap.ext
      intro v
      funext i
      fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, ← mul_assoc, hc]
    inv_val := by
      apply LinearMap.ext
      intro v
      funext i
      fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, ← mul_assoc, hc] }

theorem diagUnit_val (c : ℚ) (hc : c ≠ 0) :
    (diagUnit c hc : Module.End ℚ (Fin 2 → ℚ)) =
      Matrix.toLin' !![c, 0; 0, 1] := rfl

theorem jordan_conj :
    (diagUnit 2 two_ne_zero : Module.End ℚ (Fin 2 → ℚ)) * Matrix.toLin' !![1, 1; 0, 1] *
      (↑(diagUnit 2 two_ne_zero)⁻¹ : Module.End ℚ (Fin 2 → ℚ)) =
      (Matrix.toLin' !![1, 1; 0, 1] : Module.End ℚ (Fin 2 → ℚ)) ^ 2 := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> norm_num [diagUnit, pow_two, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  ring

theorem negJordan_conj :
    (diagUnit 3 three_ne_zero : Module.End ℚ (Fin 2 → ℚ)) * Matrix.toLin' !![-1, -1; 0, -1] *
      (↑(diagUnit 3 three_ne_zero)⁻¹ : Module.End ℚ (Fin 2 → ℚ)) =
      (Matrix.toLin' !![-1, -1; 0, -1] : Module.End ℚ (Fin 2 → ℚ)) ^ 3 := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> norm_num [diagUnit, pow_succ, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  ring

theorem negJordan_isUnit : IsUnit (Matrix.toLin' !![-1, -1; 0, -1] : Module.End ℚ (Fin 2 → ℚ)) := by
  refine ⟨⟨_, Matrix.toLin' !![-1, 1; 0, -1], ?_, ?_⟩, rfl⟩ <;>
    apply LinearMap.ext <;> intro v <;> funext i <;> fin_cases i <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem negJordan_sq_sub_one_isNilpotent :
    IsNilpotent ((Matrix.toLin' !![-1, -1; 0, -1] : Module.End ℚ (Fin 2 → ℚ)) ^ 2 - 1) := by
  refine ⟨2, ?_⟩
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> simp [pow_two, Matrix.toLin'_apply, dotProduct,
    Fin.sum_univ_two]

theorem negJordan_sub_one_not_isNilpotent :
    ¬ IsNilpotent ((Matrix.toLin' !![-1, -1; 0, -1] : Module.End ℚ (Fin 2 → ℚ)) - 1) := by
  intro hn
  have he : (Matrix.toLin' !![-1, -1; 0, -1] - 1 : End ℚ (Fin 2 → ℚ)).HasEigenvalue (-2) := by
    refine hasEigenvalue_of_hasEigenvector (x := ![1, 0]) ⟨?_, ?_⟩
    · rw [mem_eigenspace_iff]
      ext i
      fin_cases i <;> norm_num [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    · intro h
      simpa using congrFun h 0
  have := isNilpotent_iff_eq_zero.mp (he.isNilpotent_of_isNilpotent hn)
  norm_num at this

theorem zero_satisfies_conj_not_root_of_unity :
    ((1 : (Module.End ℚ ℚ)ˣ) : Module.End ℚ ℚ) * 0 * (↑(1 : (Module.End ℚ ℚ)ˣ)⁻¹ : Module.End ℚ ℚ) =
      (0 : Module.End ℚ ℚ) ^ 2 ∧
    (0 : Module.End ℚ ℚ).HasEigenvalue 0 ∧
    ¬ ∃ m : ℕ, 0 < m ∧
    (0 : ℚ) ^ m = 1 := by
  refine ⟨by simp, hasEigenvalue_of_hasEigenvector (x := (1 : ℚ)) ⟨?_, one_ne_zero⟩, ?_⟩
  · simp
  · rintro ⟨m, hm, e⟩
    simp [zero_pow hm.ne'] at e

end Examples


end Liuxiv.QuasiUnipotentMonodromy
