import UnitRot138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

theorem circle_mem (m : ℕ) {s : SL} (h : s ∈ compactRank) : ev m s ∈ circleSpan m :=
  Submodule.subset_span ⟨s,h,rfl⟩

theorem circle_mul {s t : SL} (hs : ev m s ∈ circleSpan m) (ht : ev m t ∈ circleSpan m) :
    ev m (s*t) ∈ circleSpan m := by
  have e : circleSpan m * circleSpan m ≤ circleSpan m := by
    unfold circleSpan
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨u*v,?_,map_mul _ _ _⟩
    unfold compactRank at *
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc u.val.conjTranspose,hu,Matrix.one_mul,hv]
  rw [map_mul]
  exact e (Submodule.mul_mem_mul hs ht)

theorem upper_circle (m : ℕ) (t : ℂ) : ev m (upper t) ∈ circleSpan m := by
  by_cases h : t = 0
  · rw [h,upperZero]
    exact circle_mem m (by change (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * 1 = 1;simp)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t / (7/12)) (by decide : 0 < 2)
  have hn : z ≠ 0 := fun e => h (by rw [e,zero_pow (by decide : 2 ≠ 0)] at hz;exact
    (div_eq_zero_iff.mp hz.symm).resolve_right (by norm_num))
  let a := Units.mk0 z hn
  have he : diagonal a * upper (7/12) * (diagonal a)⁻¹ = upper t := by
    rw [diagUpper]
    change upper (z^2 * _) = _
    rw [hz,div_mul_cancel₀ _ (by norm_num : (7/12 : ℂ) ≠ 0)]
  rw [← he,← map_inv,← boost]
  exact circle_mul (circle_mul (diag_span _ _) (circle_mul (circle_mul
    (circle_mem _ left_ok) (diag_span _ _)) (circle_mem _ right_ok))) (diag_span _ _)

#print axioms upper_circle
