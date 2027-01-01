import NilDerived
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {J : Subgroup (End ℂ V)ˣ}

omit [FiniteDimensional ℂ V] in
theorem trace_restriction (L : Submodule ℂ V) (h : ∀ X, Tangent J X → ∀ x ∈ L, X x ∈ L)
    (Z : End ℂ V) (hz : Z ∈ derivedSpace J) (p : V →ₗ[ℂ] L)
    (hp : ∀ x : L, p x.val = x) : trace ℂ L (p.comp (Z.comp L.subtype)) = 0 := by
  let f : End ℂ V →ₗ[ℂ] End ℂ L :=
    { toFun := fun X => p.comp (X.comp L.subtype)
      map_add' := by intro X Y;ext x;simp
      map_smul' := by intro c X;ext x;simp }
  have mul (X Y : End ℂ V) (hy : Tangent J Y) : f (X*Y) = f X * f Y := by
    apply LinearMap.ext
    intro x
    change p (X (Y x.val)) = p (X (p (Y x.val)).val)
    rw [show p (Y x.val) = ⟨Y x.val,h Y hy _ x.property⟩ from hp ⟨_,h Y hy _ x.property⟩]
  suffices hh : derivedSpace J ≤ ker ((trace ℂ L).comp f) from hh hz
  apply Submodule.span_le.mpr
  rintro _ ⟨X,Y,hx,hy,rfl⟩
  change trace ℂ L (f (X*Y-Y*X)) = 0
  rw [map_sub,mul _ _ hy,mul _ _ hx,map_sub,trace_mul_comm,sub_self]

theorem central_eigen_zero {Z : End ℂ V} (hz : Z ∈ derivedSpace J)
    (hc : ∀ X, Tangent J X → Commute Z X) (z : ℂ) (h : Z.HasEigenvalue z) : z = 0 := by
  let L := Z.eigenspace z
  obtain ⟨M,e⟩ := exists_isCompl L
  let p := L.projectionOnto M e
  have hp (x : L) : p x.val = x := Submodule.projectionOnto_apply_left e x
  have he (X : End ℂ V) (hx : Tangent J X) (x : V) (hxl : x ∈ L) : X x ∈ L := by
    apply End.mem_eigenspace_iff.mpr
    rw [← mul_apply_eq_comp,(hc X hx).eq,mul_apply_eq_comp,End.mem_eigenspace_iff.mp hxl,map_smul]
  have eq : p.comp (Z.comp L.subtype) = z • (1 : End ℂ L) := by
    apply LinearMap.ext
    intro x
    change p (Z x.val) = z • x
    rw [End.mem_eigenspace_iff.mp x.property,map_smul,hp]
  have ht := trace_restriction L he Z hz p hp
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr h
  rw [eq,map_smul,trace_one,smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast (finrank_pos (R := ℂ) (M := L)).ne')

theorem center_zero (ht : TangentTraceFaithful J) {Z : End ℂ V} (hz : Z ∈ derivedSpace J)
    (hc : ∀ X, Tangent J X → Commute Z X) : Z = 0 := by
  have hn : IsNilpotent Z := by
    refine ⟨finrank ℂ V,?_⟩
    suffices h : (⊤ : Submodule ℂ V) ≤ ker (Z ^ finrank ℂ V) from
      LinearMap.ext fun x => h Submodule.mem_top
    rw [← Z.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro z
    rw [Z.maxGenEigenspace_eq_genEigenspace_finrank]
    by_cases he : Z.HasGenEigenvalue z (finrank ℂ V)
    · rw [central_eigen_zero hz hc z (End.hasEigenvalue_of_hasGenEigenvalue he)]
      simp [End.genEigenspace_nat]
    have e : Z.genEigenspace z (finrank ℂ V) = ⊥ := not_ne_iff.mp he
    rw [e];exact bot_le
  apply ht Z (derivedTangent J Z hz)
  intro X hx
  exact isNilpotent_iff_eq_zero.mp
    (isNilpotent_trace_of_isNilpotent ((hc X hx).isNilpotent_mul_right hn))
