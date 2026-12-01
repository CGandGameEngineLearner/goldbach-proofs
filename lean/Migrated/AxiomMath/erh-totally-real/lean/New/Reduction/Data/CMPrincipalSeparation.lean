import New.Reduction.Data.CMUnitCongruence

/-! # Recovering one CM scalar from all ray levels and the polarization

Finite ray equivalence places an idele in the closure of the principal
ideles. On this closure all torsion modulo field scalars disappears, and
complex conjugation acts trivially modulo field scalars. Therefore an
idele in the closure with global polarized norm is itself principal.
This gives the final separation step of Milne 9.10 directly on the
ordinary ray classes used for the good-prime comparison. -/

noncomputable section
open NumberField Set
open scoped Classical
namespace New
variable (E : Type) [Field E] [NumberField E]

private theorem approx_principal {a : (𝔸f E)ˣ} (ha : a ∈ principalIdele.range.topologicalClosure)
    (q : ℕ) (hq : q ≠ 0) : ∃ u : Eˣ, a / principalIdele u ∈ finiteRayUnits E q := by
  obtain ⟨_,⟨u,rfl⟩,v,hv,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    ((mem_closure_iff_forall_ray E _ _).mp ha q hq)
  exact ⟨u,by simpa using hv⟩

private theorem ray_integral_pow {q : ℕ} (hq : q ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ b ∈ idelesUnitOff (K := E) ∅, b^m ∈ finiteRayUnits E q := by
  let U := idelesUnitOff (K := E) ∅
  let V := finiteRayUnits E q
  refine ⟨V.relIndex U, isCompact_idelesUnitOff_empty.relIndex_ne_zero (finiteRayUnits_isOpen E hq),?_⟩
  intro b hb
  exact (V.subgroupOf U).pow_index_mem ⟨b,hb⟩

private theorem unitOff_of_pow {a : (𝔸f E)ˣ} {n : ℕ} (hn : n ≠ 0)
    (h : a^n ∈ idelesUnitOff (K := E) ∅) : a ∈ idelesUnitOff (K := E) ∅ := by
  apply mem_idelesUnitOff.mpr
  intro v _
  have he := (mem_idelesUnitOff.mp h) v (by simp)
  change Valued.v ((evalAt v) (a.val^n)) = 1 at he
  simpa only [map_pow,evalAt_apply,pow_eq_one_iff_of_nonneg zero_le hn] using he

private theorem ray_unitOff {q : ℕ} {a : (𝔸f E)ˣ} (h : a ∈ finiteRayUnits E q) :
    a ∈ idelesUnitOff (K := E) ∅ := mem_idelesUnitOff.mpr fun v _ ↦ (h v).1

variable [IsCMField E]

/-- An n-torsion idele in the closure of the principal ideles is one global
root of unity, simultaneously at all places. -/
theorem exists_rootOfUnity_of_torsion_in_principal_closure {a : (𝔸f E)ˣ}
    (ha : a ∈ principalIdele.range.topologicalClosure) (n : ℕ) [NeZero n] (hn : a^n = 1) :
    ∃ u : rootsOfUnity n E, principalIdele u.val = a := by
  let T := Set.range (fun u : rootsOfUnity n E ↦ principalIdele u.val)
  by_contra! h
  have hnot : a ∉ T := by rintro ⟨u,hu⟩; exact h u hu
  have ho : IsOpen Tᶜ := (Set.finite_range _).isClosed.isOpen_compl
  obtain ⟨q,hq,hsmall⟩ := exists_finiteRayUnits_subset E
    ((ho.preimage (show Continuous (fun v : (𝔸f E)ˣ ↦ a/v) by fun_prop)).mem_nhds (by simpa using hnot))
  obtain ⟨m,hm,hpow⟩ := ray_integral_pow E hq
  have : NeZero (m*n) := ⟨mul_ne_zero hm (NeZero.ne n)⟩
  obtain ⟨s,hs,hroot⟩ := exists_level_principal_powers E (m*n)
  obtain ⟨u,hu⟩ := approx_principal E ha (q*s) (mul_ne_zero hq hs)
  have huq := finiteRayUnits_antitone E (dvd_mul_right q s) hu
  have hus := finiteRayUnits_antitone E (dvd_mul_left s q) hu
  have hun : principalIdele (u^n) ∈ finiteRayUnits E s := by
    simpa [div_pow,hn] using (finiteRayUnits E s).inv_mem ((finiteRayUnits E s).pow_mem hus n)
  obtain ⟨y,hy⟩ := hroot (u^n) hun
  have hyi : principalIdele y ∈ idelesUnitOff (K := E) ∅ := by
    apply unitOff_of_pow E (NeZero.ne (m*n))
    rw [← map_pow,hy]
    exact ray_unitOff E hun
  let d : rootsOfUnity n E := ⟨u / y^m,by
    change (u / y^m)^n = 1
    rw [div_pow,← pow_mul,hy,div_self']⟩
  have hr : a / principalIdele d.val ∈ finiteRayUnits E q := by
    change a / principalIdele (u / y^m) ∈ _
    rw [map_div,map_pow,div_div_eq_mul_div]
    simpa only [div_mul_eq_mul_div] using (finiteRayUnits E q).mul_mem huq (hpow _ hyi)
  exact (hsmall hr) ⟨d,by simp⟩

/-- The kernel of the ordinary idelic class map modulo diagonal field units
has torsion-free principal closure (Milne 9.6, the part needed by 9.9–9.14). -/
theorem principal_of_pow_mem_principal {a : (𝔸f E)ˣ}
    (ha : a ∈ principalIdele.range.topologicalClosure) (n : ℕ) [NeZero n]
    (hn : a^n ∈ principalIdele.range) : a ∈ principalIdele.range := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨q,hq,hpow⟩ := exists_level_principal_powers E n
  obtain ⟨u,hu⟩ := approx_principal E ha q hq
  have hp : principalIdele (x / u^n) ∈ finiteRayUnits E q := by
    rw [map_div,map_pow,hx,← div_pow]
    exact (finiteRayUnits E q).pow_mem hu n
  obtain ⟨y,hy⟩ := hpow _ hp
  let z := principalIdele (u*y)
  have hz : (a/z)^n = 1 := by
    rw [div_pow,← hx,← map_pow]
    simp [mul_pow,hy]
  obtain ⟨d,hd⟩ := exists_rootOfUnity_of_torsion_in_principal_closure E
    (principalIdele.range.topologicalClosure.div_mem ha
      (principalIdele.range.le_topologicalClosure ⟨u*y,rfl⟩)) n hz
  exact ⟨d.val*(u*y),by rw [map_mul,hd]; exact div_mul_cancel ..⟩

/-- Every idele in the closure of the principals has a representative fixed
by complex conjugation after division by a single field element. -/
theorem exists_real_rep_in_principal_closure {a : (𝔸f E)ˣ}
    (ha : a ∈ principalIdele.range.topologicalClosure) :
    ∃ u : Eˣ, star (a / principalIdele u).val = (a / principalIdele u).val := by
  let P := (principalIdele (K := E)).range
  obtain ⟨q,hq,hreal⟩ := exists_level_real_principals E
  obtain ⟨u,hu⟩ := approx_principal E ha q hq
  let v := a / principalIdele u
  have hv : v ∈ P.topologicalClosure := P.topologicalClosure.div_mem ha (P.le_topologicalClosure ⟨u,rfl⟩)
  let B := {b : (𝔸f E)ˣ | star b.val = b.val}
  have hB : IsClosed B := isClosed_eq Units.continuous_val.star Units.continuous_val
  have hsub : (finiteRayUnits E q : Set (𝔸f E)ˣ) ∩ P ⊆ B := by
    rintro _ ⟨hw,⟨w,rfl⟩⟩
    change star (algebraMap E (𝔸f E) w.val) = _
    rw [star_algebraMap_finAdele,hreal w hw]
    rfl
  have hvB : v ∈ B :=
    closure_minimal hsub hB ((finiteRayUnits_isOpen E hq).inter_closure ⟨hu,hv⟩)
  exact ⟨u,hvB⟩

/-- All ordinary ray classes and a global polarized norm determine a single
global multiplier. In particular the approximating scalars at finite levels
need no common polarization factor. -/
theorem principal_of_forall_ray_of_mul_star {a : (𝔸f E)ˣ}
    (h : ∀ q : ℕ, q ≠ 0 → a ∈ principalIdele.range ⊔ finiteRayUnits E q)
    {t : Eˣ} (hn : a.val * star a.val = algebraMap E (𝔸f E) t.val) :
    a ∈ principalIdele.range := by
  let P := (principalIdele (K := E)).range
  have ha := (mem_closure_iff_forall_ray E P a).mpr h
  obtain ⟨u,hu⟩ := exists_real_rep_in_principal_closure E ha
  let v := a / principalIdele u
  have hv := P.topologicalClosure.div_mem ha (P.le_topologicalClosure (show principalIdele u ∈ P from ⟨u,rfl⟩))
  let bar := Units.map (starRingEnd (𝔸f E)).toMonoidHom
  let barE := Units.map (starRingEnd E).toMonoidHom
  have hb (w : Eˣ) : bar (principalIdele w) = principalIdele (barE w) :=
    Units.ext (star_algebraMap_finAdele w.val)
  have hfix : bar v = v := Units.ext hu
  have hx : a * bar a = principalIdele t := Units.ext hn
  have hv2 : v^2 = principalIdele (t / (u * barE u)) := by
    calc v^2 = bar v * v := by rw [hfix,pow_two]
         _ = _ := by
           change (bar (a / principalIdele u)) * (a / principalIdele u) = _
           rw [map_div,hb,div_mul_div_comm,mul_comm (bar a),hx,mul_comm (principalIdele (barE u)),
             map_div,map_mul]
  obtain ⟨z,hz⟩ := principal_of_pow_mem_principal E hv 2 ⟨_,hv2.symm⟩
  exact ⟨z*u, by rw [map_mul,hz]; exact div_mul_cancel ..⟩

namespace CMType
variable {F : Type} [Field F] [CMType F]

/-- The arithmetic reflex class agrees with a geometric idele modulo one
field scalar once their ordinary ray classes agree at all levels and their
ratio has global Rosati norm. This is the idelic separation step of 9.10. -/
theorem exists_scalar_of_reflex_ray_comparison (baseEmb : F →ₐ[ℚ] galoisClosureC F)
    [Algebra (reflexField F) Ω] (g : Gal(Ω/(reflexField F))) (s : (𝔸f (reflexField F))ˣ)
    (hs : artinMap Gal(Ω/(reflexField F)) s = g) (b : (𝔸f F)ˣ)
    (h : ∀ (q : ℕ) [NeZero q], QuotientGroup.mk b⁻¹ = reflexArithmeticClass F baseEmb q g)
    {t : Fˣ} (hn : (b / s.map (reflexFiniteNorm F baseEmb)).val *
      star (b / s.map (reflexFiniteNorm F baseEmb)).val = algebraMap F (𝔸f F) t.val) :
    ∃ x : Fˣ, b = principalIdele x * s.map (reflexFiniteNorm F baseEmb) := by
  apply Exists.imp _ (principal_of_forall_ray_of_mul_star F (t := t) (a := b / s.map (reflexFiniteNorm F baseEmb)) ?_ hn)
  · intro x hx
    rw [hx,div_mul_cancel]
  · intro q hq
    have : NeZero q := ⟨hq⟩
    apply QuotientGroup.eq_iff_div_mem.mp
    have he := (h q).trans (reflexArithmeticClass_artin F baseEmb q s g hs)
    simpa only [QuotientGroup.mk_inv, inv_inj] using he

end CMType
end New
