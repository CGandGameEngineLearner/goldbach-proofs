import Mathlib
noncomputable section
namespace ExcLabel
variable {k R B : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B]

/-- Lift a character of the invariant algebra along a Reynolds splitting. -/
theorem extendCharacter (j : R →ₐ[k] B) (A : B →ₗ[k] R) (one : A 1 = 1)
    (proj : ∀ a b, A (j a * b) = a * A b) (χ : R →ₐ[k] k) :
    ∃ φ : B →ₐ[k] k, ∀ a, φ (j a) = χ a := by
  let I := (RingHom.ker χ).map j
  have hz (x : B) (hx : x ∈ I) : ∀ b : B, χ (A (x*b)) = 0 := by
    change x ∈ Submodule.span B (j '' (RingHom.ker χ : Set R)) at hx
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨r,hr,rfl⟩ := ha
      intro b
      rw [proj,map_mul,show χ r = 0 from hr,zero_mul]
    | zero => simp
    | add x y _ _ h g => intro b; rw [add_mul,map_add,map_add,h,g,zero_add]
    | smul c x _ h =>
      intro b
      rw [smul_eq_mul,mul_comm c,mul_assoc]
      exact h _
  have proper : I ≠ ⊤ := by
    intro eq
    have h := hz 1 (by rw [eq]; trivial) 1
    simp [one] at h
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal I proper
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  let φ : B →ₐ[k] k := (IsAlgClosed.lift : (B ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)
  refine ⟨φ,fun a => ?_⟩
  have h : a - algebraMap k R (χ a) ∈ RingHom.ker χ := by simp
  have h0 : φ (j (a - algebraMap k R (χ a))) = 0 := by
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.mem_map_of_mem j h))
    exact (congrArg (IsAlgClosed.lift : (B ⧸ m) →ₐ[k] k) he).trans (map_zero _)
  simpa [sub_eq_zero] using h0
end ExcLabel
#print axioms ExcLabel.extendCharacter
