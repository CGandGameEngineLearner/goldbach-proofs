import Lib.ClassField.Places.GaloisDefs
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.Integral

/-! # Simple roots over the valuation ring of the inertia field -/

noncomputable section
open IsLocalRing Polynomial
namespace New

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A : ValuationSubring Ω)

/-- Restriction of the field inclusion to the valuation rings. -/
def valuationRingInclusion (F : IntermediateField K Ω) :
    A.comap F.val.toRingHom →+* A :=
  (F.val.toRingHom.comp (A.comap F.val.toRingHom).subtype).codRestrict A fun x ↦ x.2

instance (F : IntermediateField K Ω) : IsLocalHom (valuationRingInclusion A F) := by
  constructor
  intro x hx
  by_contra h
  apply (fun hm ↦ (mem_maximalIdeal _).mp hm hx)
  rw [A.valuation_lt_one_iff]
  exact comap_apply_lt_one_iff.mp (((A.comap F.val.toRingHom).valuation_lt_one_iff _).mp ((mem_maximalIdeal _).mpr h))

private theorem splits_integral_monic [IsAlgClosed Ω] {f : A[X]} (hf : f.Monic) : f.Splits := by
  have hs : (f.map (algebraMap A Ω)).Splits := IsAlgClosed.splits _
  refine hs.of_splits_map_of_injective Subtype.val_injective fun a ha ↦ ?_
  exact IsIntegrallyClosed.algebraMap_eq_of_integral
    ⟨f,hf,(eval₂_eq_eval_map _).trans (isRoot_of_mem_roots ha)⟩

private theorem unique_simple_lift {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    (f : R[X]) {x y : R} (hx : f.IsRoot x) (hy : f.IsRoot y)
    (same : residue R y = residue R x) (simple : residue R (f.derivative.eval x) ≠ 0) : y = x := by
  obtain ⟨g,rfl⟩ := dvd_iff_isRoot.mpr hx
  change ((X - C x) * g).eval y = 0 at hy
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hy
  apply hy.resolve_right
  intro hz
  have hval : residue R (g.eval x) = residue R (g.eval y) := by
    rw [← eval₂_at_apply, ← eval₂_at_apply, same]
  exact simple (by simp [derivative_mul, hval, hz])

/-- Every simple residue root over the algebraic closure of a monic
polynomial with inertia-fixed coefficients lifts to the inertia field. -/
theorem inertiaField_lift_simple_root [IsAlgClosed Ω]
    (f : (A.comap (IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A)).val.toRingHom)[X])
    (hf : f.Monic) (a : ResidueField A) :
    let F := IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A)
    let j := valuationRingInclusion A F
    let g := f.map j
    (g.map (residue A)).IsRoot a → (g.derivative.map (residue A)).eval a ≠ 0 →
      ∃ b, f.IsRoot b ∧ residue A (j b) = a := by
  intro F j g root simple
  have hs := splits_integral_monic A (hf.map j)
  have mem := (mem_roots ((hf.map j).map (residue A)).ne_zero).mpr root
  rw [hs.roots_map_of_ne_zero ((hf.map j).map (residue A)).ne_zero] at mem
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp mem
  have hb₀ := isRoot_of_mem_roots hb
  have simple' : residue A (g.derivative.eval b) ≠ 0 := by
    rwa [← eval₂_at_apply, ← eval_map]
  have fixed : (b : Ω) ∈ F := by
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ hσ
    have frob := mem_inertiaGroup_iff.mp hσ
    let c : A := ⟨σ b,(mem_decompGroup_iff.mp frob.1 _).mpr b.2⟩
    have same : residue A c = residue A b := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, A.valuation_lt_one_iff]
      change A.valuation (σ • (b : Ω) - (b : Ω)) < 1
      simpa only [pow_one] using frob.2 b (A.valuation_le_one b)
    let i := A.subtype.comp j
    have hi : σ.toRingHom.comp i = i := RingHom.ext fun x ↦
      (IntermediateField.mem_fixedField_iff _ _).mp (x : F).property σ hσ
    have e : f.eval₂ i (b : Ω) = 0 := by
      have h := congrArg A.subtype hb₀.eq_zero
      change f.eval₂ (A.subtype.comp j) (A.subtype b) = 0
      simpa only [g, eval_map, hom_eval₂, map_zero] using h
    have hc : g.IsRoot c := by
      apply A.subtype_injective
      change A.subtype ((f.map j).eval c) = A.subtype 0
      rw [map_zero, eval_map, hom_eval₂]
      have h := congrArg σ.toRingHom e
      rw [map_zero, hom_eval₂, hi] at h
      exact h
    exact congrArg Subtype.val (unique_simple_lift g hb₀ hc same simple')
  let z : A.comap F.val.toRingHom := ⟨⟨b,fixed⟩,b.2⟩
  have jz : j z = b := rfl
  refine ⟨z,?_,congrArg (residue A) jz⟩
  have inj : Function.Injective j := fun _ _ h ↦ Subtype.ext (F.val.injective (congrArg (fun z : A ↦ (z : Ω)) h))
  apply inj
  rw [map_zero, ← eval₂_at_apply, ← eval_map, jz]
  exact hb₀

/-- The simple root form of Hensel's lemma for the inertia-fixed valuation ring. -/
theorem henselianLocalRing_inertiaField [IsAlgClosed Ω] :
    HenselianLocalRing (A.comap (IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A)).val.toRingHom) := by
  let F := IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A)
  let V := A.comap F.val.toRingHom
  let j := valuationRingInclusion A F
  constructor
  intro f hf x hx hd
  have lift := inertiaField_lift_simple_root A f hf (residue A (j x))
  have root : ((f.map j).map (residue A)).IsRoot (residue A (j x)) := by
    rw [IsRoot, eval_map, eval₂_at_apply, eval_map, eval₂_at_apply, residue_eq_zero_iff]
    exact (mem_maximalIdeal _).mpr fun u ↦ (mem_maximalIdeal _).mp hx (IsUnit.of_map j _ u)
  have simple : ((f.map j).derivative.map (residue A)).eval (residue A (j x)) ≠ 0 := by
    rw [eval_map, eval₂_at_apply, derivative_map, eval_map, eval₂_at_apply]
    exact ((hd.map j).map (residue A)).ne_zero
  obtain ⟨y,hy,he⟩ := lift root simple
  refine ⟨y,hy, (mem_maximalIdeal _).mpr fun u ↦ ?_⟩
  exact ((u.map j).map (residue A)).ne_zero (by rwa [map_sub, map_sub, sub_eq_zero])

end New
