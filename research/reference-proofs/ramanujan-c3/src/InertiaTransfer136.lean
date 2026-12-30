import JointKernel136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

theorem finite_range_of_smaller_kernel {X Y : Type} [Group X] [Group Y]
    (f g : X →* Y) (h : g.ker ≤ f.ker) [Finite g.range] : Finite f.range := by
  let a : g.range → f.range := fun y => f.rangeRestrict y.property.choose
  apply Finite.of_surjective a
  rintro ⟨y,x,rfl⟩
  refine ⟨g.rangeRestrict x,Subtype.ext ?_⟩
  let z := (g.rangeRestrict x).property.choose
  have e : g z = g x := (g.rangeRestrict x).property.choose_spec
  change f z = f x
  exact inv_mul_eq_one.mp (by
    rw [← map_inv,← map_mul]
    exact h (by rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]))

variable (P : LocalWD D B) (ρ : W →* B.G)
    (φ : W × SL →* B.G)
theorem inertia_from_words [IsTopologicalGroup W] (h : jointValue (J := B.J) ρ = jointValue P.r)
    (hd : ∀ a, φ (a,diagonal (D.half a)) = ρ a) (hb : BoundedWeil (B := B) φ) :
    Finite (inertiaImage ρ D.degree.ker) ∧
    IsOpen ((ρ.comp D.degree.ker.subtype).ker : Set D.degree.ker) := by
  have le : (P.r.comp D.degree.ker.subtype).ker ≤ (ρ.comp D.degree.ker.subtype).ker := by
    intro a ha
    apply identity_of_words ρ P.r h a.val ha
    have e := hd a.val
    have he : D.half a.val = 1 := halfNorm_inertia _ _ _ a
    rw [he,map_one] at e
    rw [← e]
    exact bounded_unit_span (weilAction φ) hb a.val
  have : Finite (P.r.comp D.degree.ker.subtype).range := P.inertiaFinite
  refine ⟨finite_range_of_smaller_kernel _ _ le,?_⟩
  exact Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset (P.inertiaSmooth.mem_nhds (Subgroup.one_mem _)) le)

#print axioms inertia_from_words
