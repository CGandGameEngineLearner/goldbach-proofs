import FiniteProjection
open Module
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {U I : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (T : I → End ℂ U) (comm : ∀ i j, Commute (T i) (T j))

include comm in
theorem power_component (A : End ℂ U) (hA : ∀ i, Commute A (T i))
    (x : U) (n : ℕ) :
    (A^n) x = 0 ↔ ∀ c (P : End ℂ U), JointProjection T c P → P x ≠ 0 → (A^n) (P x) = 0 := by
  have hs := jointSpan T comm
  constructor
  · intro h c P hp _
    have he := transport_project (A^n) (T := T) (S := T)
      (fun i v => LinearMap.congr_fun ((hA i).pow_left n).eq v) hs hp hp x
    rw [← he,h,map_zero]
  · intro h
    choose P hP using fun c => (jointProject T comm c).exists
    obtain ⟨D,hD⟩ := spectral_sum T P hP hs x
    rw [← hD D (by rfl),map_sum]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hz : P c x = 0
    · rw [hz,map_zero]
    exact h c _ (hP c) hz

include comm in
theorem single_component (i : I) (z : ℂ) (x : U) :
    ((T i - z • 1)^finrank ℂ U) x = 0 ↔
      ∀ c (P : End ℂ U), JointProjection T c P → P x ≠ 0 →
        ∃ n : ℕ, ((T i - z • 1)^n) (P x) = 0 := by
  have ha (j) : Commute (T i - z • 1) (T j) := by
    change _ * T j = T j * _
    rw [sub_mul,mul_sub,(comm i j).eq,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  rw [power_component T comm _ ha]
  refine ⟨fun h c P hp hx => ⟨_,h c P hp hx⟩,?_⟩
  intro h c P hp hx
  have he := h c P hp hx
  rw [← End.mem_maxGenEigenspace, End.maxGenEigenspace_eq_genEigenspace_finrank,
      End.mem_genEigenspace_nat, LinearMap.mem_ker] at he
  exact he
