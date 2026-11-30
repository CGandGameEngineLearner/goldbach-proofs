import New.Reduction.Data.RayCyclotomicDegree
import Lib.ClassField.Global.ExistenceTheorem

/-!
# Generators of split prime ideals in the fixed-base ray

Global reciprocity factors the quotient by ray units and principal ideles.
Splitting in the selected ray field then principalizes the actual prime ideal
with its congruence at the specified modulus.
-/

noncomputable section
open scoped Classical Topology nonZeroDivisors
open NumberField Subgroup Valued FractionalIdeal

namespace New

/-- The full idele at a split place belongs to the product of principal
ideles and ray units. The same assertion applies to its uniformizer. -/
theorem localRay_locIdele_mem_principal_sup (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] {p : ℕ} (hp : p.Prime) (hs : SplitsCompletely (localRayFixedField B q) p)
    (w : FinPlace B) (hw : (p : 𝓞 B) ∈ w.asIdeal) (u : (LocField w)ˣ) :
    locIdele w u ∈ principalIdele.range ⊔ finiteRayUnits B q := by
  let Γ := Gal(Ω/B)
  let H := localRayFixedField B q
  let U := (Subgroup.closure (localRayArtinLifts B q)).topologicalClosure
  let V := finiteRayUnits B q
  let D := principalIdele.range ⊔ V
  have hD : IsOpen (D : Set (𝔸f B)ˣ) := Subgroup.isOpen_mono le_sup_right (finiteRayUnits_isOpen B (NeZero.ne q))
  have : DiscreteTopology ((𝔸f B)ˣ ⧸ D) := QuotientGroup.discreteTopology hD
  let f := QuotientGroup.mk' D
  obtain ⟨χ, _, hχ⟩ := exists_comp_artinMap Γ f QuotientGroup.continuous_mk
    (fun x _ ↦ (QuotientGroup.eq_one_iff _).mpr (mem_sup_left ⟨x,rfl⟩))
  let A := placeOver w
  have hA := w.isPlaceOver_placeOver
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (localArtin Γ A w u)
  have hart := hA.artinAt_eq_of_localArtin_eq hg.symm
  have : Fact (IsClosed (U : Set Γ)) := ⟨isClosed_closure⟩
  have hfix : g.val ∈ U := by
    apply (fixingSubgroup_fixedFieldOf U).le
    intro x
    exact (splitsCompletely_iff_decompGroup_fixes hp).mp hs A (hA.valuation_natCast_lt_one_iff.mpr hw)
      (IsScalarTower.toAlgHom ℚ H Ω) (g.val.restrictScalars ℚ) g.property x
  rw [show U = _ from localRaySubgroup_eq_artin_preimage B (NeZero.ne q)] at hfix
  obtain ⟨a, ha, he⟩ := hfix
  have eq : f (locIdele w u) = f a :=
    (hχ _ g.val ((artinMap_locIdele w u).trans hart)).symm.trans (hχ _ _ he)
  exact (QuotientGroup.eq_one_iff _).mp (eq.trans ((QuotientGroup.eq_one_iff _).mpr (mem_sup_right ha)))

/-- Every prime ideal over a rational prime splitting in the actual ray field,
away from the modulus, has a generator congruent to one. Its absolute norm
is the selected rational prime. -/
theorem localRay_exists_prime_generator (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] {p : ℕ} (hp : p.Prime) (hs : SplitsCompletely (localRayFixedField B q) p)
    (w : FinPlace B) (hw : (p : 𝓞 B) ∈ w.asIdeal) (hq : (q : 𝓞 B) ∉ w.asIdeal) :
    ∃ β : 𝓞 B, Ideal.span {β} = w.asIdeal ∧ (q : 𝓞 B) ∣ β-1 ∧
      (Algebra.norm ℤ β).natAbs = p := by
  let z := locIdele w (uniformizer w)
  obtain ⟨_, ⟨x,rfl⟩, a, ha, he⟩ := mem_sup.mp
    (localRay_locIdele_mem_principal_sup B q hp hs w hw (uniformizer w))
  have hz : principalIdele x = z * a⁻¹ := by rw [← show principalIdele x * a = z from he]; simp
  obtain ⟨d, _, hker, hloc, hpr⟩ := exists_idele_divisor_hom (K := B)
  have hu : a ∈ idelesUnitOff ∅ := mem_idelesUnitOff.mpr fun t _ ↦ (ha t).1
  have hda : d a = 1 := MonoidHom.mem_ker.mp (hker.symm ▸ hu)
  have hfrac : spanSingleton (𝓞 B)⁰ (x : B) = (w.asIdeal : FractionalIdeal (𝓞 B)⁰ B) := by
    have h := congrArg d hz
    rw [map_mul, map_inv, hda, inv_one, mul_one, hpr, hloc] at h
    exact toPrincipalIdeal_eq_iff.mp h
  obtain ⟨β, _, hβ⟩ := (mem_coeIdeal _).mp (hfrac ▸ mem_spanSingleton_self (𝓞 B)⁰ (x:B))
  have hI : Ideal.span {β} = w.asIdeal := by
    apply coeIdeal_injective' (P := B) (le_refl (𝓞 B)⁰)
    change ((Ideal.span {β} : Ideal (𝓞 B)) : FractionalIdeal (𝓞 B)⁰ B) = _
    rw [coeIdeal_span_singleton, hβ]
    exact hfrac
  refine ⟨β, hI, ?_, ?_⟩
  · have hc : (x.val - 1) / q ∈ (algebraMap (𝓞 B) B).range := by
      apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      intro t
      rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (by simp [NeZero.ne q]))]
      by_cases ht : t = w
      · subst t
        have hqw : w.valuation B (q:B) = 1 := by
          simpa only [map_natCast] using (w.valuation_eq_one_iff_notMem (K := B)).mpr hq
        rw [hqw, ← hβ]
        exact (w.valuation B).map_sub _ _ |>.trans (max_le (w.valuation_le_one β) (le_of_eq (map_one _)))
      · have hlocal : algebraMap B (LocField t) x.val = a⁻¹.val t := by
          have e := congrArg (fun b : (𝔸f B)ˣ ↦ b.val t) hz
          change algebraMap B (LocField t) x.val = (locIdele w (uniformizer w)).val t * (a⁻¹).val t at e
          simpa only [locIdele_apply_of_ne ht, one_mul] using e
        rw [← v_algebraMap_eq_valuation, ← v_algebraMap_eq_valuation, map_sub, map_one,
          map_natCast, hlocal]
        exact ((finiteRayUnits B q).inv_mem ha t).2
    obtain ⟨b, hb⟩ := hc
    refine ⟨b, Subtype.ext ?_⟩
    change (β : B) - 1 = q * (b:B)
    rw [show (β:B) = x.val from hβ, show (b:B) = _ from hb]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne q)]
  · have hnorm := (hs.of_algHom hp (IsScalarTower.toAlgHom ℚ B _) w hw).1
    change w.asIdeal.absNorm = p at hnorm
    rwa [← hI, Ideal.absNorm_span_singleton] at hnorm

end New
