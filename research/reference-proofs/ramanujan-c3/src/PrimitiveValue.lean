import GradedBlock
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (u : (End ℂ V)ˣ)


def PrimitiveValue (U : Submodule ℂ V) (a : ℂ) : Prop :=
  ∃ (j : ℕ) (x : V), x ∈ U ∧ P.N x = 0 ∧ x ∈ LinearMap.range (P.N^j) ∧
    x ∉ LinearMap.range (P.N^(j+1)) ∧
    (P.r D.frob).val.val x - (a * (D.half D.frob : ℂ)^j) • x ∈ LinearMap.range (P.N^(j+1))

omit [FiniteDimensional ℂ V] in
theorem last_vector (U : Submodule ℂ V) (A : End ℂ V)
    (hm : ∀ x ∈ U, P.N x ∈ U) (ha : Commute A P.N) (a : ℂ) (x : V)
    (hx : x ∈ U) (hne : x ≠ 0) (he : A x = a • x) (j : ℕ) (hj : (P.N^j) x = 0) :
    ∃ y ∈ U, y ≠ 0 ∧ P.N y = 0 ∧ A y = a • y := by
  induction j generalizing x with
  | zero => exact (hne (by simpa using hj)).elim
  | succ j ih =>
    by_cases h : P.N x = 0
    · exact ⟨x,hx,hne,h,he⟩
    apply ih _ (hm _ hx) h
    · rw [← mul_apply_eq_comp,ha.eq,mul_apply_eq_comp,he,map_smul]
    · simpa only [pow_succ,mul_apply_eq_comp] using hj

omit [FiniteDimensional ℂ V] in
theorem detects_grade (U : Submodule ℂ V) (A : End ℂ V)
    (hm : ∀ x ∈ U, P.N x ∈ U) (ha : GradeAction P A) (a : ℂ) (x : V)
    (hx : x ∈ U) (hne : x ≠ 0) (he : A x = a • x) : PrimitiveValue P U a := by
  classical
  obtain ⟨n,hn⟩ := P.nilpotent
  obtain ⟨y,hy,hy0,hk,he'⟩ := last_vector P U A hm ha.1 a x hx hne he n (by simp [hn])
  let S := fun j : ℕ => y ∈ LinearMap.range (P.N^j)
  have h0 : S 0 := ⟨y,by simp⟩
  let j := Nat.findGreatest S n
  have hj : S j := Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨j,y,hy,hk,hj,?_,ha.2 _ _ _ hk hj he'⟩
  intro h
  by_cases e : j+1 ≤ n
  · exact (Nat.not_succ_le_self j) (Nat.le_findGreatest e (show S (j+1) from h))
  · obtain ⟨w,hw⟩ := h
    rw [pow_eq_zero_of_le (by omega : n ≤ j+1) hn,LinearMap.zero_apply] at hw
    exact hy0 hw.symm
