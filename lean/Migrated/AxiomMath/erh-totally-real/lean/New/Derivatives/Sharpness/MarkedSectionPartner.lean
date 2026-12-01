import New.Derivatives.Vacuum.MarkedKernelSectionTower
import New.Derivatives.Vacuum.TorsionPairingNondegenerate
import New.Derivatives.Field.PrimeDecomposition

/-! # A conjugate-prime partner for a prescribed integral kernel section -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space New.Variety New.MarkedFrame
open New.Raynaud Complex
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage

/-- At an unramified prime, the original order contains a scalar equal to one modulo the
selected prime whose products with that prime are all divisible by the rational prime. -/
private theorem exists_supported_mod_prime {E : Type} [Field E] [NumberField E]
    (w : FinPlace E) (p : ℕ) (hp : (p : 𝓞 E) ∈ w.asIdeal)
    (simple : (p : 𝓞 E) ∉ w.asIdeal ^ 2) :
    ∃ e : 𝓞 E, e - 1 ∈ w.asIdeal ∧ ∀ a ∈ w.asIdeal, (p : 𝓞 E) ∣ a * e := by
  let I := Ideal.span {(p : 𝓞 E)}
  obtain ⟨J,eq⟩ := Ideal.dvd_iff_le.mpr (show I ≤ w.asIdeal from (Ideal.span_singleton_le_iff_mem _).mpr hp)
  have hJ : ¬ J ≤ w.asIdeal := by
    intro le
    apply simple
    have mem : (p : 𝓞 E) ∈ w.asIdeal * J := eq ▸ Ideal.mem_span_singleton_self _
    exact (show w.asIdeal * J ≤ w.asIdeal ^ 2 by rw [pow_two]; gcongr) mem
  have sup : w.asIdeal ⊔ J = ⊤ := by
    by_contra notTop
    exact hJ (le_sup_right.trans (w.isMaximal.eq_of_le notTop le_sup_left).symm.le)
  have one : (1 : 𝓞 E) ∈ w.asIdeal ⊔ J := sup.symm ▸ Submodule.mem_top
  obtain ⟨c,hc,e,he,sum⟩ := Submodule.mem_sup.mp one
  refine ⟨e, (show e - 1 = -c by linear_combination sum) ▸ w.asIdeal.neg_mem hc, ?_⟩
  intro a ha
  exact Ideal.mem_span_singleton.mp (show a * e ∈ I from eq ▸ Ideal.mul_mem_mul ha he)

/-- The first point is the given nonzero section, represented on the chosen local
exponential. Its partner belongs to the entire conjugate prime kernel. The signed
phase is nontrivial before any formal Poincaré witness is chosen. -/
theorem exists_partnerOfKernelSection {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P s K) (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hq : ¬ p ∣ P.q₁ s) (hd : p ≠ P.d) (τ β : P.Φ s)
    (dual : placeOfEmb (ιₚ.comp (Φ β)) = star (placeOfEmb (ιₚ.comp (Φ τ)))) :
    letI := G.action
    let R := embValRing (p := p)
    let A := (Over.pullback (integralBase K.val.toRingHom p)).obj G.principal.group
    let L := (G.overPlace p).choose
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    let wb := placeOfEmb (ιₚ.comp (Φ β))
    let base : specOver R R ≅ 𝟙_ (Over (Spec (of R))) := Over.isoMk (Iso.refl _) (by simp [specOver])
    ∀ x : specOver R R ⟶ A, x ≠ 0 → (∀ a ∈ w.asIdeal, a • x = 0) →
      ∃ u v : P.Φ s × Unit → ℂ, base.hom ≫ L.expMap v = x ∧
        p • u ∈ realLattice (P.E s) Unit ∧ p • v ∈ realLattice (P.E s) Unit ∧
        u ∉ realLattice (P.E s) Unit ∧ v ∉ realLattice (P.E s) Unit ∧
        (∀ a ∈ wb.asIdeal, cmActionFock (P.E s) Unit a u ∈ realLattice (P.E s) Unit) ∧
        (∀ a ∈ w.asIdeal, cmActionFock (P.E s) Unit a v ∈ realLattice (P.E s) Unit) ∧
        Complex.exp (fockForm (P.Φ s × Unit) (p • u) v - fockForm (P.Φ s × Unit) (p • v) u) ≠ 1 := by
  let := G.action
  intro R A L w wb base x nx ann
  obtain ⟨v,repr⟩ := L.surjective (base.inv ≫ x)
  have actual : base.hom ≫ L.expMap v = x := by rw [repr,base.hom_inv_id_assoc]
  have lat (z) : z ∈ realLattice (P.E s) Unit ↔ L.expMap z = 0 := by
    rw [← (G.overPlace p).choose_spec.1]
    exact L.eq_zero_iff z
  have act := (G.overPlace p).choose_spec.2.2.1
  have vk (a) (ha : a ∈ w.asIdeal) : cmActionFock (P.E s) Unit a v ∈ realLattice (P.E s) Unit := by
    apply (lat _).mpr
    rw [act,repr,← ModuleObj.comp_smul,ann a ha,comp_zero]
  have vn : v ∉ realLattice (P.E s) Unit := fun hv ↦ nx (actual.symm.trans (by rw [(lat v).mp hv, comp_zero]))
  have vp : p • v ∈ realLattice (P.E s) Unit := by
    convert vk p (natCast_mem_placeOfEmb _) using 1
    ext j
    simp
  have hp' : (p : 𝓞 (P.E s)) ∈ wb.asIdeal := natCast_mem_placeOfEmb _
  have simple := New.Parameters.natCast_notMem_sq hp' (hp.out.not_dvd_mul hq fun h ↦ hd
    ((Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).mp h))
  obtain ⟨e,he,kill⟩ := exists_supported_mod_prime wb p hp' simple
  have he' : star e - 1 ∈ w.asIdeal := by
    have key : star (e - 1) ∈ w.asIdeal := mem_star_place.mp (dual ▸ he)
    simpa using key
  obtain ⟨π,span⟩ := IsDedekindDomain.exists_eq_span_pair hp'
    (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hπ : π ∈ wb.asIdeal := span ▸ Ideal.subset_span (by simp)
  obtain ⟨u,up,uπ,phase⟩ := exists_torsion_phase_ne_one_of_cm (Nat.coprime_one_right p) vp vn (vk _ he') (kill π hπ)
  have un : u ∉ realLattice (P.E s) Unit := by
    intro hu
    apply phase
    obtain ⟨m,hm⟩ := riemannForm_fockForm_integral hu vp
    have rr : (m : ℝ) = p * (fockForm (P.Φ s × Unit)).riemannForm u v := by
      rw [← hm, ← Nat.cast_smul_eq_nsmul ℝ p v, map_smul, smul_eq_mul]
    rw [torsion_phase_exponent,Complex.exp_eq_one_iff]
    refine ⟨m,?_⟩
    have eq : (m : ℂ) = p * ((fockForm (P.Φ s × Unit)).riemannForm u v : ℝ) := by exact_mod_cast rr
    push_cast
    rw [one_pow,one_mul,← eq]
    ring
  let y := L.expMap u
  have sub : wb.asIdeal ≤ (Submodule.span (𝓞 (P.E s)) {y}).annihilator := by
    rw [span]
    apply Ideal.span_le.mpr
    rintro a (rfl | mem)
    · apply (Submodule.mem_annihilator_span_singleton y _).mpr
      rw [Nat.cast_smul_eq_nsmul]
      exact (map_nsmul ..).symm.trans ((lat _).mp up)
    · rw [Set.mem_singleton_iff.mp mem]
      exact (Submodule.mem_annihilator_span_singleton y _).mpr ((act π u).symm.trans ((lat _).mp uπ))
  refine ⟨u,v,actual,up,vp,un,vn,fun a ha ↦ (lat _).mpr ((act a u).trans
    ((Submodule.mem_annihilator_span_singleton y _).mp (sub ha))),vk,?_⟩
  simpa only [pullForm_nsmul_id_fockForm_apply,Nat.cast_one,one_pow,one_mul] using phase

end ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage
