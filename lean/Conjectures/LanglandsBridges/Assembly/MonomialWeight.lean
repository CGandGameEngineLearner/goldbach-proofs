import Conjectures.LanglandsBridges.Assembly.IwasawaWeight
namespace V1Assembly
noncomputable section
variable {Λ M : Type} [CommGroup Λ] [Group M]
def monomialWeight (l : M →* Λ) (d : M →* ℝ) : M →* MonoidAlgebra ℂ Λ where
  toFun x := MonoidAlgebra.single (l x) (d x : ℂ)
  map_one' := by simp; rfl
  map_mul' := by intros; simp [MonoidAlgebra.single_mul_single]

omit [CommGroup Λ] in
theorem leadPositive {X : Type} (s : Finset X) (l : X → Λ) (d : X → ℝ) (pos : ∀ x, 0 < d x)
    (a : Λ) (existsX : ∃ x ∈ s, l x = a) :
    (∑ x ∈ s, MonoidAlgebra.single (l x) (d x : ℂ)).coeff a ≠ 0 := by
  classical
  obtain ⟨y,hy,rfl⟩ := existsX
  apply ne_of_apply_ne Complex.re
  rw [Complex.zero_re,MonoidAlgebra.coeff_sum,Finsupp.coe_finsetSum,Finset.sum_apply,Complex.re_sum]
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro x _
    by_cases h : l x = l y
    · simpa [MonoidAlgebra.coeff_single,h] using (pos x).le
    · simp [MonoidAlgebra.coeff_single,Ne.symm h]
  · exact ⟨y,hy,by simpa [MonoidAlgebra.coeff_single] using pos y⟩

omit [CommGroup Λ] in
theorem leadAbsent {X : Type} (s : Finset X) (l : X → Λ) (d : X → ℝ)
    (a : Λ) (ha : ∀ x ∈ s, l x ≠ a) :
    (∑ x ∈ s, MonoidAlgebra.single (l x) (d x : ℂ)).coeff a = 0 := by
  classical
  rw [MonoidAlgebra.coeff_sum,Finsupp.coe_finsetSum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun x hx => by simp [MonoidAlgebra.coeff_single,Ne.symm (ha x hx)]
#print axioms leadPositive
#print axioms leadAbsent
end
end V1Assembly
