import Cut144
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

abbrev extendGL (L : Type) [Field L] [Algebra K L] :=
  Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap K L)

theorem conjugate (x : Matrix.GeneralLinearGroup (Fin n) A) (y z : GLPoints n K)
    (h : up A x * extendGL L y * (up A x)⁻¹ = extendGL L z) :
    down f x * y * (down f x)⁻¹ = z := by
  let i := Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap K A)
  have hd (w : GLPoints n K) : down f (i w) = w := by
    apply Units.ext
    apply Matrix.ext
    intro a b
    exact f.commutes (w.val a b)
  have hu : x * i y * x⁻¹ = i z := by
    apply up_inj
    rw [map_mul,map_mul,map_inv]
    exact h
  have e := congrArg (down f) hu
  rwa [map_mul,map_mul,map_inv,hd,hd] at e

variable {F : Type} [Field F]
open MvPolynomial
theorem transport [IsAlgClosed K] (e : F →+* K) (S : Set (Reg n F))
    (x : GLPoints n L)
    (h : ∀ p ∈ S, eval₂ ((algebraMap K L).comp e) (entriesInv x) p = 0) :
    ∃ u : GLPoints n K, (∀ p ∈ S, eval₂ e (entriesInv u) p = 0) ∧
      ∀ y z : GLPoints n K, x * extendGL L y * x⁻¹ = extendGL L z → u * y * u⁻¹ = z := by
  obtain ⟨B,hB,⟨g⟩⟩ := specialize (K := K) _ (Set.finite_range (entriesInv x))
  obtain ⟨u,rfl⟩ := lift_matrix (A := B) x (fun i => hB ⟨i,rfl⟩)
  exact ⟨down g u,fun p hp => cut g e u p (h p hp),conjugate g u⟩

#print axioms transport
