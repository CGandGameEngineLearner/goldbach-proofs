import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-unipotence from conjugacy to a power
Liu, liuxiv:2612.0205v2, pp. 315–317, Lemma 21.10(1).
The unrestricted-field argument only uses a collision of two powers.
Over an algebraically closed field spectral mapping lets us cancel the tail.
-/

namespace Liuxiv.QuasiUnipotentMonodromy

open Module.End
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem pushEigen (A : Module.End K V) (g : (Module.End K V)ˣ)
    {μ : K} (hμ : A.HasEigenvalue μ) :
    ((g : Module.End K V) * A * (↑g⁻¹ : Module.End K V)).HasEigenvalue μ := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have he : (↑g⁻¹ : Module.End K V) ((g : Module.End K V) x) = x := by
    rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  apply hasEigenvalue_of_hasEigenvector (x := (g : Module.End K V) x)
  rw [hasEigenvector_iff, mem_eigenspace_iff]
  constructor
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, he, hx.apply_eq_smul, map_smul]
  · intro h
    rw [h, map_zero] at he
    exact hx.2 he.symm

theorem hasEigenvalue_conj_iff (A : Module.End K V)
    (g : (Module.End K V)ˣ) (μ : K) :
    ((g : Module.End K V) * A * (↑g⁻¹ : Module.End K V)).HasEigenvalue μ ↔ A.HasEigenvalue μ := by
  refine ⟨fun h => ?_, pushEigen A g⟩
  have h' := pushEigen _ g⁻¹ h
  rw [inv_inv, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc,
    Units.inv_mul, mul_one] at h'
  exact h'

theorem hasEigenvalue_pow_of_conj (A : Module.End K V)
    (g : (Module.End K V)ˣ) (N : ℕ)
    (hconj :
    (g : Module.End K V) * A * (↑g⁻¹ : Module.End K V) = A ^ N) {μ : K} (hμ : A.HasEigenvalue μ) : A.HasEigenvalue (μ ^ N) := by
  apply (hasEigenvalue_conj_iff A g _).mp
  rw [hconj]
  exact hμ.pow N

theorem ne_zero_of_hasEigenvalue {A : Module.End K V} (hA : IsUnit A) {μ : K} (hμ : A.HasEigenvalue μ) : μ ≠ 0 := by
  obtain ⟨g, rfl⟩ := hA
  rintro rfl
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  apply hx.2
  have he := hx.apply_eq_smul
  rw [zero_smul] at he
  rw [← one_apply_eq_self (F := Module.End K V) x, ← g.inv_mul, mul_apply_eq_comp, he, map_zero]

/-- Over an arbitrary field the power orbit can have an initial tail. -/
private theorem collision [FiniteDimensional K V] {A : Module.End K V}
    (g : (Module.End K V)ˣ) (N : ℕ)
    (h : (g : Module.End K V) * A * (↑g⁻¹ : Module.End K V) = A ^ N)
    {μ : K} (hμ : A.HasEigenvalue μ) :
    (∀ n : ℕ, A.HasEigenvalue (μ ^ (N ^ n))) ∧
      ∃ i j : ℕ, i < j ∧ μ ^ (N ^ i) = μ ^ (N ^ j) := by
  have horb (n : ℕ) : A.HasEigenvalue (μ ^ (N ^ n)) := by
    induction n with
    | zero => simpa using hμ
    | succ n ih =>
      rw [pow_succ, pow_mul]
      exact hasEigenvalue_pow_of_conj A g N h ih
  let s := {x | A.HasEigenvalue x}
  have : Finite s := A.finite_hasEigenvalue
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨_, horb n⟩ : s))
  refine ⟨horb, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i, j, hlt, congrArg Subtype.val he⟩
  · exact ⟨j, i, hgt, congrArg Subtype.val he.symm⟩

theorem exists_pow_eq_one_of_hasEigenvalue
    [FiniteDimensional K V] {A : Module.End K V} (hA : IsUnit A)
    (g : (Module.End K V)ˣ) {N : ℕ} (hN : 2 ≤ N)
    (hconj :
    (g : Module.End K V) * A * (↑g⁻¹ : Module.End K V) = A ^ N) {μ : K} (hμ : A.HasEigenvalue μ) :
    ∃ m : ℕ, 0 < m ∧ μ ^ m = 1 := by
  obtain ⟨_, i, j, hij, he⟩ := collision g N hconj hμ
  have hlt : N ^ i < N ^ j := pow_right_strictMono₀ (show 1 < N from hN) hij
  have h0 := ne_zero_of_hasEigenvalue hA hμ
  exact ⟨_, Nat.sub_pos_of_lt hlt, by
    rw [pow_sub₀ μ h0 hlt.le, ← he, mul_inv_cancel₀ (pow_ne_zero _ h0)]⟩

theorem bijOn_pow_eigenvalues
    [IsAlgClosed K]
    [FiniteDimensional K V] {A : Module.End K V}
    (g : (Module.End K V)ˣ) {N : ℕ} (hN : 0 < N)
    (hconj :
    (g : Module.End K V) * A * (↑g⁻¹ : Module.End K V) = A ^ N) :
    Set.BijOn (fun μ : K => μ ^ N) {μ | A.HasEigenvalue μ} {μ | A.HasEigenvalue μ} := by
  let s := {μ | A.HasEigenvalue μ}
  have : Finite s := A.finite_hasEigenvalue
  have hm : Set.MapsTo (fun x : K => x ^ N) s s :=
    fun _ hx => hasEigenvalue_pow_of_conj A g N hconj hx
  have hs : Set.SurjOn (fun x : K => x ^ N) s s := by
    intro y hy
    have hm' := (hasEigenvalue_conj_iff A g y).mpr hy
    rw [hconj, hasEigenvalue_iff_mem_spectrum, spectrum.map_pow_of_pos A hN] at hm'
    obtain ⟨x, hx, he⟩ := hm'
    exact ⟨x, HasEigenvalue.of_mem_spectrum hx, he⟩
  have hi := Finite.injective_iff_surjective.mpr (hm.restrict_surjective_iff.mpr hs)
  exact ⟨hm, fun x hx y hy he => congrArg Subtype.val
    (hi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext he)), hs⟩

theorem exists_pow_pow_sub_one_eq_one
    [IsAlgClosed K]
    [FiniteDimensional K V] {A : Module.End K V} (hA : IsUnit A)
    (g : (Module.End K V)ˣ) {N : ℕ} (hN : 2 ≤ N)
    (hconj :
    (g : Module.End K V) * A * (↑g⁻¹ : Module.End K V) = A ^ N) {μ : K} (hμ : A.HasEigenvalue μ) :
    ∃ k : ℕ, 0 < k ∧ μ ^ (N ^ k - 1) = 1 := by
  obtain ⟨horb, i, j, hij, he⟩ := collision g N hconj hμ
  have hi := (bijOn_pow_eigenvalues g (by omega : 0 < N) hconj).2.1
  have h0 := ne_zero_of_hasEigenvalue hA hμ
  let k := j - i
  have hk : 0 < k := Nat.sub_pos_of_lt hij
  have cancel (l : ℕ) (hl : μ ^ (N ^ l) = μ ^ (N ^ (k + l))) : μ = μ ^ (N ^ k) := by
    induction l with
    | zero => simpa using hl
    | succ l ih =>
      apply ih
      rw [← Nat.add_assoc, pow_succ N l, pow_succ N (k + l), pow_mul, pow_mul] at hl
      exact hi (horb l) (horb (k + l)) hl
  have he' := cancel i (by rwa [show k + i = j from Nat.sub_add_cancel hij.le])
  refine ⟨k, hk, ?_⟩
  rw [pow_sub₀ μ h0 (Nat.one_le_pow _ _ (by omega)), pow_one, ← he', mul_inv_cancel₀ h0]

/-- A common multiple of the eigenvalue orders puts the whole spectrum at 1.
The generalized eigenspaces then give a uniform nilpotence bound. -/
theorem exists_pow_sub_one_isNilpotent
    [IsAlgClosed K]
    [FiniteDimensional K V] {A : Module.End K V} (hA : IsUnit A)
    (g : (Module.End K V)ˣ) {N : ℕ} (hN : 2 ≤ N)
    (hconj :
    (g : Module.End K V) * A * (↑g⁻¹ : Module.End K V) = A ^ N) :
    ∃ M : ℕ, 0 < M ∧ IsNilpotent (A ^ M - 1) := by
  classical
  let s := {μ | A.HasEigenvalue μ}
  let := A.finite_hasEigenvalue.fintype
  choose m hm hr using fun x : s => exists_pow_eq_one_of_hasEigenvalue hA g hN hconj x.property
  let M := ∏ x : s, m x
  have hM : 0 < M := Finset.prod_pos fun x _ => hm x
  have hone (μ : K) (h : (A ^ M).HasEigenvalue μ) : μ = 1 := by
    rw [hasEigenvalue_iff_mem_spectrum, spectrum.map_pow_of_pos A hM] at h
    obtain ⟨x, hx, rfl⟩ := h
    let y : s := ⟨x, HasEigenvalue.of_mem_spectrum hx⟩
    obtain ⟨a, ha⟩ : m y ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ y)
    change y.val ^ M = 1
    rw [ha, pow_mul, hr, one_pow]
  refine ⟨M, hM, Module.finrank K V, ?_⟩
  have hker : ⊤ ≤ LinearMap.ker ((A ^ M - 1) ^ Module.finrank K V) := by
    rw [← iSup_maxGenEigenspace_eq_top (A ^ M)]
    refine iSup_le fun μ => ?_
    rw [maxGenEigenspace_eq_genEigenspace_finrank]
    by_cases h : (A ^ M).genEigenspace μ (Module.finrank K V) = ⊥
    · rw [h]; exact bot_le
    have he := hone μ (hasEigenvalue_of_hasGenEigenvalue h)
    subst μ
    intro x hx
    simpa only [one_smul] using mem_genEigenspace_nat.mp hx
  exact LinearMap.ker_eq_top.mp (top_unique hker)

noncomputable def diagUnit (c : ℚ) (hc : c ≠ 0) : (Module.End ℚ (Fin 2 → ℚ))ˣ := by
  refine ⟨Matrix.toLin' !![c, 0; 0, 1], Matrix.toLin' !![c⁻¹, 0; 0, 1], ?_, ?_⟩
  all_goals
    apply LinearMap.ext; intro v; funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      ← mul_assoc, hc]

theorem diagUnit_val (c : ℚ) (hc : c ≠ 0) : (diagUnit c hc : Module.End ℚ (Fin 2 → ℚ)) = Matrix.toLin' !![c, 0; 0, 1] := rfl

theorem jordan_conj :
    (diagUnit 2 two_ne_zero : Module.End ℚ (Fin 2 → ℚ)) * Matrix.toLin' !![1, 1; 0, 1]
    * (↑(diagUnit 2 two_ne_zero)⁻¹ : Module.End ℚ (Fin 2 → ℚ))
    = (Matrix.toLin' !![1, 1; 0, 1] : Module.End ℚ (Fin 2 → ℚ)) ^ 2 := by
  apply LinearMap.ext; intro v; funext i
  fin_cases i <;> norm_num [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    pow_succ, diagUnit]; ring

theorem negJordan_conj :
    (diagUnit 3 three_ne_zero : Module.End ℚ (Fin 2 → ℚ)) * Matrix.toLin' !![-1, -1; 0, -1]
    * (↑(diagUnit 3 three_ne_zero)⁻¹ : Module.End ℚ (Fin 2 → ℚ))
    = (Matrix.toLin' !![-1, -1; 0, -1] : Module.End ℚ (Fin 2 → ℚ)) ^ 3 := by
  apply LinearMap.ext; intro v; funext i
  fin_cases i <;> norm_num [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    pow_succ, diagUnit]; ring

theorem negJordan_isUnit :
    IsUnit (Matrix.toLin' !![-1, -1; 0, -1] : Module.End ℚ (Fin 2 → ℚ)) := by
  refine ⟨⟨_, Matrix.toLin' !![-1, 1; 0, -1], ?_, ?_⟩, rfl⟩
  all_goals
    apply LinearMap.ext; intro v; funext i
    fin_cases i <;> norm_num [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem negJordan_sq_sub_one_isNilpotent :
    IsNilpotent ((Matrix.toLin' !![-1, -1; 0, -1] : Module.End ℚ (Fin 2 → ℚ)) ^ 2 - 1) := by
  refine ⟨2, ?_⟩
  apply LinearMap.ext; intro v; funext i
  fin_cases i <;> norm_num [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    pow_succ]

theorem negJordan_sub_one_not_isNilpotent :
    ¬ IsNilpotent ((Matrix.toLin' !![-1, -1; 0, -1] : Module.End ℚ (Fin 2 → ℚ)) - 1) := by
  let A : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![-1, -1; 0, -1] - 1
  have he : A.HasEigenvalue (-2) := by
    apply hasEigenvalue_of_hasEigenvector (x := ![1, 0])
    rw [hasEigenvector_iff, mem_eigenspace_iff]
    constructor
    · ext i
      fin_cases i <;> norm_num [A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    · intro h
      have h0 := congrFun h 0
      norm_num at h0
  intro h
  exact (by norm_num : (-2 : ℚ) ≠ 0) (isNilpotent_iff_eq_zero.mp
    (he.isNilpotent_of_isNilpotent h))

theorem zero_satisfies_conj_not_root_of_unity :
    ((1 : (Module.End ℚ ℚ)ˣ) : Module.End ℚ ℚ) * 0 * (↑(1 : (Module.End ℚ ℚ)ˣ)⁻¹ : Module.End ℚ ℚ) = (0 : Module.End ℚ ℚ) ^ 2 ∧ (0 : Module.End ℚ ℚ).HasEigenvalue 0
    ∧ ¬ ∃ m : ℕ, 0 < m ∧ (0 : ℚ) ^ m = 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · apply hasEigenvalue_of_hasEigenvector (x := (1 : ℚ))
    simp [hasEigenvector_iff]
  · rintro ⟨m, hm, he⟩
    simp [zero_pow hm.ne'] at he

end Liuxiv.QuasiUnipotentMonodromy
