import Lib.CM.TateFrobeniusCycles
import Lib.CM.TateContinuity
import New.Reduction.Data.CMArtinKernel

/-! # Ordinary ray values of Tate's full transfer

At an unramified rational prime the group transfer of arithmetic Frobenius
has one positive prime class at each prime above it, with its residue degree
already accounted for by the length of the return cycle. -/

noncomputable section
open NumberField Finset QuotientGroup Subgroup
open scoped Classical
namespace New.CMType
variable (E : Type) [Field E] [CMType E] [Algebra E Ω]
variable (N : ℕ) [NeZero N]
local notation "G" => Gal(Ω/ℚ)

omit [Algebra E Ω] in
private theorem ray_isOpen : (principalIdele.range ⊔ finiteRayUnits E N : Subgroup (𝔸f E)ˣ).IsOpen :=
  Subgroup.isOpen_mono le_sup_right (finiteRayUnits_isOpen E (NeZero.ne N))

/-- The arithmetic ray projection on the topological abelianization. -/
def tateRayProjection : TopologicalAbelianization Gal(Ω/E) →* finiteRayClass E N :=
  let _ : DiscreteTopology (finiteRayClass E N) := QuotientGroup.discreteTopology (ray_isOpen E N)
  let μ := arithmeticRayClass E N
  QuotientGroup.lift _ μ ((commutator Gal(Ω/E)).topologicalClosure_minimal
    (Group.Abelianization.commutator_le_ker μ) (isClosed_singleton.preimage (continuous_arithmeticRayClass E N)))

@[fun_prop] theorem continuous_tateRayProjection : Continuous (tateRayProjection E N) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_arithmeticRayClass E N)

theorem tateRayProjection_artin (a : (𝔸f E)ˣ) :
    tateRayProjection E N (artinMap Gal(Ω/E) a) = QuotientGroup.mk a⁻¹ := by
  obtain ⟨s,hs⟩ := QuotientGroup.mk_surjective (artinMap Gal(Ω/E) a)
  rw [← hs]
  exact arithmeticRayClass_artin E N a s hs.symm

/-- For a CM field the ordinary ray projections jointly distinguish the elements of
the topological abelianization, including at dyadic levels. -/
theorem eq_of_tateRayProjections (s t : TopologicalAbelianization Gal(Ω/E))
    (h : ∀ (n : ℕ) [NeZero n], tateRayProjection E n s = tateRayProjection E n t) : s = t := by
  obtain ⟨a,rfl⟩ := artinMap_surjective Gal(Ω/E) s
  obtain ⟨b,rfl⟩ := artinMap_surjective Gal(Ω/E) t
  apply (artinMap Gal(Ω/E)).eq_iff.mpr
  rw [mul_comm, ← div_eq_mul_inv]
  rw [artin_ker_eq_principal_closure E, mem_closure_iff_forall_ray E]
  intro n hn
  have : NeZero n := ⟨hn⟩
  apply QuotientGroup.eq_iff_div_mem.mp
  simpa only [tateRayProjection_artin, QuotientGroup.mk_inv, inv_inj] using h n

/-- Positive prime classes in the factorization of the rational prime in E. -/
def tatePrimeIdeles (p : ℕ) : (𝔸f E)ˣ := ∏ w ∈ finPlacesAbove E p, locIdele w (uniformizer w)

omit [Algebra E Ω] in
/-- An integer away from the residue prime is a unit in the local completion. -/
theorem tate_local_unit {n : ℕ} {w : FinPlace E} (h : (n : 𝓞 E) ∉ w.asIdeal) :
    Valued.v (n : LocField w) = 1 := by
  rw [← map_natCast (algebraMap E (LocField w)), v_algebraMap_eq_valuation]
  exact (w.valuation_eq_one_iff_notMem (K := E)).mpr h

theorem tateTransfer_frobenius_ray {p : ℕ} [hp : Fact p.Prime] (j : Ω →+* PadicAlgCl p)
    {g : G} (hg : IsFrob ((intQpBar p).comap j) p g)
    (hpN : ¬ p ∣ N) (hu : ∀ w ∈ finPlacesAbove E p, w.asIdeal.ramificationIdx ℤ = 1) :
    tateRayProjection E N (tateTransfer E g) = QuotientGroup.mk (tatePrimeIdeles E p) := by
  let O := MulAction.orbitRel.Quotient (zpowers g) (G ⧸ tateFixer E)
  let := Fintype.ofFinite O
  let e := Equiv.ofBijective _ (bijective_tateOrbitPlace E j hg hu)
  rw [tateTransfer, MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, map_prod]
  change _ = (QuotientGroup.mk' _) (tatePrimeIdeles E p)
  rw [tatePrimeIdeles, map_prod, ← prod_coe_sort (finPlacesAbove E p)
    (fun w ↦ QuotientGroup.mk' (principalIdele.range ⊔ finiteRayUnits E N) (locIdele w (uniformizer w)))]
  refine Fintype.prod_equiv e _ _ (fun o ↦ ?_)
  let w := tatePlace E j o.out
  have hwp := (mem_finPlacesAbove_iff hp.out).mp (tatePlace_mem E j o.out)
  have hwN : Valued.v (N : LocField w) = 1 := tate_local_unit E
    (w.isPrime.notMem_of_isCoprime_of_mem (hp.out.coprime_iff_not_dvd.mpr hpN).cast hwp)
  change arithmeticRayClass E N (tateReturn E g o.out) = QuotientGroup.mk (locIdele w (uniformizer w))
  exact arithmeticRayClass_frobenius E (isPlaceOver_tatePlace E j o.out) hwN
    (isFrob_tateReturn E j hg o.out (hu _ (tatePlace_mem E j o.out)))

end New.CMType
