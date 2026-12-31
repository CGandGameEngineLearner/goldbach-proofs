
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Tits



namespace LanglandsGroups.HigherRankBT.BN
noncomputable section
open Matrix Weyl
open scoped Matrix Pointwise

variable {A : Type*} [Group A] {n : ℕ}

/-- Common Tits axioms in the right-multiplication convention. The quotient
is identified with the image of p via the intersection/normality assertions.
The generating set of that image distinguishes the affine and extended cases. -/
structure BNSystem (B₀ N₀ : Subgroup A) (p : N₀ →* Extended n) : Prop where
  generates : B₀ ⊔ N₀ = ⊤
  intersection : p.ker = B₀.comap N₀.subtype
  normal : (B₀.comap N₀.subtype).Normal
  reflections : ∀ s ∈ simples n, s ∈ p.range ∧ s ≠ 1 ∧ s * s = 1
  multiplication : ∀ x s : N₀, p s ∈ simples n →
    DoubleCoset.doubleCoset x.val B₀ B₀ * DoubleCoset.doubleCoset s.val B₀ B₀ ⊆
      DoubleCoset.doubleCoset (x*s).val B₀ B₀ ∪ DoubleCoset.doubleCoset x.val B₀ B₀
  nondegenerate : ∀ s : N₀, p s ∈ simples n → ∃ a ∈ B₀, s.val * a * s.val⁻¹ ∉ B₀
  stabilizer : ∀ x : N₀, length (p x) = 0 → ∀ a ∈ B₀, x.val * a * x.val⁻¹ ∈ B₀
  covers : ∀ g, ∃ x : N₀, g ∈ DoubleCoset.doubleCoset x.val B₀ B₀
  distinct : ∀ x y : N₀,
    DoubleCoset.doubleCoset x.val B₀ B₀ = DoubleCoset.doubleCoset y.val B₀ B₀ ↔ p x = p y

structure AffinePair (B₀ N₀ : Subgroup A) (p : N₀ →* Extended n) : Prop
    extends BNSystem B₀ N₀ p where
  image : p.range = affine n
  generate : Subgroup.closure (simples n) = p.range

structure ExtendedPair (B₀ N₀ : Subgroup A) (p : N₀ →* Extended n) : Prop
    extends BNSystem B₀ N₀ p where
  onto : Function.Surjective p
  generate : Subgroup.closure (simples n ∪ (lengthKernel n : Set (Extended n))) = p.range
  permutes : ∀ w s : Extended n, length w = 0 → s ∈ simples n → w*s*w⁻¹ ∈ simples n
  split : ∀ w : Extended n, ∃! y : lengthKernel n × affine n, w = y.1.val * y.2.val

theorem split_extended (w : Extended n) :
    ∃! y : lengthKernel n × affine n, w = y.1.val * y.2.val := by
  obtain ⟨L,u,hL,hu,e,_⟩ := reduced_word w⁻¹
  have hL' : L.prod ∈ affine n := by
    apply Subgroup.list_prod_mem
    exact fun x hx => (mem_simples.mp (hL x hx)).1
  refine ⟨(⟨u⁻¹, (lengthKernel n).inv_mem hu⟩, ⟨L.prod⁻¹,(affine n).inv_mem hL'⟩), ?_, ?_⟩
  · change w = u⁻¹ * L.prod⁻¹
    rw [← DivisionMonoid.mul_inv_rev,e,inv_inv]
  · rintro ⟨a,b⟩ hab
    change w = a.val * b.val at hab
    have h : u * a.val = L.prod⁻¹ * b.val⁻¹ := by
      have t := congrArg Inv.inv e
      rw [DivisionMonoid.mul_inv_rev,inv_inv,hab] at t
      rw [eq_mul_inv_iff_mul_eq,mul_assoc,← t]
      group
    have ht : u*a.val ∈ affine n := by
      rw [h]
      exact (affine n).mul_mem ((affine n).inv_mem hL') ((affine n).inv_mem b.property)
    have h₀ := affine_rigid ht ((lengthKernel n).mul_mem hu a.property)
    refine Prod.ext (Subtype.ext (inv_eq_of_mul_eq_one_right h₀).symm) (Subtype.ext ?_)
    rw [h,mul_inv_eq_one] at h₀
    exact h₀.symm

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F] {π : R}
  [IsFractionRing R F] [IsDomain R] [IsDiscreteValuationRing R] [NeZero n]

theorem system (hp : Irreducible π) (f : A →* (GL (Fin n) F))
    (hs : ∀ x : (GL (Fin n) F), GeneralLinearGroup.det x = 1 → x ∈ f.range) :
    BNSystem (B hp f) (M hp f) (pr hp f) where
  generates := generate hp f hs
  intersection := exact_kernel hp f
  normal := by rw [← exact_kernel hp f]; infer_instance
  reflections := by
    rintro _ ⟨i,j,s,rfl⟩
    refine ⟨affine_le_range hp f hs (refl_affine _ _),fun h => ?_,s.mul_self⟩
    have t := s.length
    rw [h,length_one] at t
    contradiction
  multiplication := tits hp f hs
  nondegenerate := moving hp f hs
  stabilizer := normalize hp f
  covers := cover hp f hs
  distinct := equal_cells hp f hs

/-- The affine Tits system on the actual special linear group. -/
theorem sl_pair (hp : Irreducible π) :
    AffinePair (B hp ((SpecialLinearGroup.toGL : (Matrix.SpecialLinearGroup (Fin n) F) →* (GL (Fin n) F)))) (M hp ((SpecialLinearGroup.toGL : (Matrix.SpecialLinearGroup (Fin n) F) →* (GL (Fin n) F)))) (pr hp ((SpecialLinearGroup.toGL : (Matrix.SpecialLinearGroup (Fin n) F) →* (GL (Fin n) F)))) where
  toBNSystem := system hp ((SpecialLinearGroup.toGL : (Matrix.SpecialLinearGroup (Fin n) F) →* (GL (Fin n) F))) (by
    intro x hx
    rw [SpecialLinearGroup.range_toGL_eq_ker_det]
    exact hx)
  image := special_range hp
  generate := (generate_affine n).trans (special_range hp).symm

/-- Extended Tits system on GL, with the full monomial group and standard Iwahori. -/
theorem gl_pair (hp : Irreducible π) :
    ExtendedPair (iw π F n hp) (monomials F hp n) (label F hp n) where
  toBNSystem := system hp (MonoidHom.id (GL (Fin n) F)) (fun x _ => ⟨x,rfl⟩)
  onto := label_onto hp
  generate := (generate_extended n).trans (general_range hp).symm
  permutes _ _ := omega_simples
  split := split_extended

/-- The kernel is precisely B ∩ N by `sl_pair.intersection`. -/
def sl_quotient (hp : Irreducible π) :
    (M hp ((SpecialLinearGroup.toGL : (Matrix.SpecialLinearGroup (Fin n) F) →* (GL (Fin n) F))) ⧸ (pr hp ((SpecialLinearGroup.toGL : (Matrix.SpecialLinearGroup (Fin n) F) →* (GL (Fin n) F)))).ker) ≃* affine n :=
  (QuotientGroup.quotientKerEquivRange (pr hp ((SpecialLinearGroup.toGL : (Matrix.SpecialLinearGroup (Fin n) F) →* (GL (Fin n) F))))).trans
    (MulEquiv.subgroupCongr (special_range hp))

/-- The extended Weyl quotient, before dividing by the center. -/
def gl_quotient (hp : Irreducible π) :
    (monomials F hp n ⧸ (label F hp n).ker) ≃* Extended n :=
  QuotientGroup.quotientKerEquivOfSurjective (label F hp n) (label_onto hp)

end
end LanglandsGroups.HigherRankBT.BN
