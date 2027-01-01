import Mathlib
noncomputable section
namespace V1Assembly
open MvPolynomial
variable {k G I : Type} [Field k] [Nonempty G] (f : I → G → k)

def AffineImage : Prop :=
  let p := aeval (R := k) f
  (RingHom.ker p).IsPrime ∧
  ∀ y : I → k, (∀ P ∈ RingHom.ker p, eval y P = 0) → ∃ x, ∀ i, y i = f i x

theorem affinePoints (hf : AffineImage f) :
    let R := Algebra.adjoin k (Set.range f)
    IsDomain ↥R ∧ ∀ χ : (↥R) →ₐ[k] k, ∃ x : G, ∀ g : ↥R, χ g = g.val x := by
  rw [← aeval_range]
  let p := aeval (R := k) f
  constructor
  · have : NoZeroDivisors ↥p.range := by
      constructor
      rintro ⟨x,a,rfl⟩ ⟨y,b,rfl⟩ h
      have he : p (a*b) = 0 := by rw [map_mul]; exact congrArg Subtype.val h
      rcases hf.1.mem_or_mem he with ha|hb
      · exact Or.inl (Subtype.ext ha)
      · exact Or.inr (Subtype.ext hb)
    change IsDomain ↥p.range
    exact NoZeroDivisors.to_isDomain _
  · intro χ
    let c := χ.comp p.rangeRestrict
    obtain ⟨x,hx⟩ := hf.2 (c ∘ X) (by
      intro P hP
      change aeval (R := k) (c ∘ X) P = 0
      rw [← aeval_unique c]
      have hz : p.rangeRestrict P = 0 := Subtype.ext hP
      exact (congrArg χ hz).trans (map_zero χ))
    let t := (Pi.evalAlgHom k (fun _ : G => k) x).comp p
    have eq : c = t := by
      apply MvPolynomial.algHom_ext
      intro i
      change c (X i) = p (X i) x
      rw [show p (X i) = f i from aeval_X _ _]
      exact hx i
    refine ⟨x,?_⟩
    rintro ⟨g,P,rfl⟩
    exact DFunLike.congr_fun eq P
#print axioms affinePoints
def PrimeModel : Prop :=
  ∃ I₀ : Ideal (MvPolynomial I k), I₀.IsPrime ∧
    Set.range (fun x => fun i => f i x) = zeroLocus k I₀

omit [Nonempty G] in
theorem primeModel_image [Finite I] [IsAlgClosed k] (h : PrimeModel f) : AffineImage f := by
  obtain ⟨I₀,hI,hr⟩ := h
  have he : RingHom.ker (aeval (R := k) f) = I₀ := by
    calc
      _ = vanishingIdeal k (Set.range fun x => fun i => f i x) := by
        ext P
        rw [RingHom.mem_ker,mem_vanishingIdeal_iff]
        have ev (x : G) : aeval (R := k) (fun i => f i x) P = aeval f P x := by
          have eq : aeval (R := k) (fun i => f i x) =
              (Pi.evalAlgHom k (fun _ : G => k) x).comp (aeval f) := by
            apply MvPolynomial.algHom_ext
            intro i
            rw [aeval_X,AlgHom.comp_apply,aeval_X]
            rfl
          rw [eq]
          rfl
        constructor
        · rintro hp _ ⟨x,rfl⟩
          rw [ev,hp]
          rfl
        · intro hp
          funext x
          exact (ev x).symm.trans (hp _ ⟨x,rfl⟩)
      _ = _ := by rw [hr,vanishingIdeal_zeroLocus_eq_radical,hI.radical]
  unfold AffineImage
  dsimp only
  rw [he]
  refine ⟨hI,?_⟩
  intro y hy
  have hm : y ∈ zeroLocus k I₀ := hy
  rw [← hr] at hm
  obtain ⟨x,rfl⟩ := hm
  exact ⟨x,fun _ => rfl⟩
#print axioms primeModel_image

variable {n : ℕ} [Group G]
def matrixCoords (ρ : G →* (Matrix (Fin n) (Fin n) k)ˣ)
    (i : Bool × Fin n × Fin n) (x : G) : k :=
  (ρ (if i.1 then x⁻¹ else x)).val i.2.1 i.2.2

theorem matrixPoints (ρ : G →* (Matrix (Fin n) (Fin n) k)ˣ)
    (hf : AffineImage (matrixCoords ρ)) :
    let coord := fun (i j : Fin n) (x : G) => (ρ x).val i j
    let R := Algebra.adjoin k {f : G → k | ∃ i j, f = coord i j ∨ f = fun x => coord i j x⁻¹}
    IsDomain ↥R ∧ ∀ χ : (↥R) →ₐ[k] k, ∃ x : G, ∀ g : ↥R, χ g = g.val x := by
  have hr : Set.range (matrixCoords ρ) =
      {g : G → k | ∃ i j, g = (fun x => (ρ x).val i j) ∨ g = (fun x => (ρ x⁻¹).val i j)} := by
    ext g
    constructor
    · rintro ⟨⟨b,i,j⟩,rfl⟩
      cases b
      · exact ⟨i,j,Or.inl rfl⟩
      · exact ⟨i,j,Or.inr rfl⟩
    · rintro ⟨i,j,rfl|rfl⟩
      · exact ⟨(false,i,j),rfl⟩
      · exact ⟨(true,i,j),rfl⟩
  have h := affinePoints _ hf
  rw [hr] at h
  exact h
#print axioms matrixPoints
end V1Assembly
