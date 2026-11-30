import New.Reduction.Data.TatePrimePolarization
import Lib.CM.TateTransferNorm

/-! # Tate's normalized CM reciprocity class for every complex automorphism

Milne, Complex Multiplication, Proposition 10.6. The cyclotomic multiplier is
the unit used by the physical Weil-data caller. Chebotarev and prime cycles
identify its Artin symbol with Verlagerung at each finite ray level. Unique
divisibility and conjugation invariance of the Artin kernel then normalize
the idelic class modulo the actual field scalars. -/

noncomputable section
open NumberField Finset QuotientGroup
open scoped Classical
namespace New.CMType
variable (E : Type) [Field E] [CMType E] [Algebra E Ω]
local notation "G" => Gal(Ω/ℚ)

/-- Verlagerung equals the symbol of the actual adelic cyclotomic multiplier. -/
theorem tateTransfer_eq_artin_cyclotomic (σ : ℂ ≃+* ℂ) :
    tateTransfer E (tateRestrict σ) = artinMap Gal(Ω/E) (tateCyclotomicIdele E σ) := by
  apply eq_of_tateRayProjections
  intro N hN
  let _ : DiscreteTopology (finiteRayClass E N) := QuotientGroup.discreteTopology
    (Subgroup.isOpen_mono le_sup_right (finiteRayUnits_isOpen E (NeZero.ne N)))
  let μ := (tateRayProjection E N).comp (tateTransfer E)
  let g := tateRestrict σ
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.prim (M := Ω) (n := N)
  let W := μ ⁻¹' {μ g} ∩ {s : G | s • ζ = g • ζ}
  have hμ : Continuous μ := (continuous_tateRayProjection E N).comp (continuous_tateTransfer E)
  have hW : IsOpen W := ((isOpen_discrete _).preimage hμ).inter
    (isLocallyConstant_smul ζ {g • ζ})
  let D := (NumberField.discr E).natAbs
  have : NeZero D := ⟨Int.natAbs_ne_zero.mpr (discr_ne_zero E)⟩
  obtain ⟨v,hv,hp,A,hA,s,hs,hf,_⟩ := chebotarev (K := ℚ) hW ⟨g,rfl,rfl⟩
    ((finite_natCast_mem (K := ℚ) N).union (finite_natCast_mem (K := ℚ) D))
  have : Fact v.q.Prime := ⟨hp⟩
  have hpv : (v.q : 𝓞 ℚ) ∈ v.asIdeal := Ideal.absNorm_mem _
  have outside (n : ℕ) (hn : (n : 𝓞 ℚ) ∉ v.asIdeal) : ¬ v.q ∣ n := by
    rintro ⟨k,rfl⟩
    exact hn (by rw [Nat.cast_mul]; exact v.asIdeal.mul_mem_right _ hpv)
  have hn := outside N (fun h ↦ hv (Or.inl h))
  have hd : ¬ (v.q : ℤ) ∣ NumberField.discr E := fun h ↦ outside D
    (fun hh ↦ hv (Or.inr hh)) (by simpa [D] using Int.natAbs_dvd_natAbs.mpr h)
  have hcy : (cyclotomicCharMod Ω N s).val = v.q := hf.cyclotomicCharMod_eq
    (hA.valuation_natCast_eq_one_iff.mpr (fun h ↦ hv (Or.inl h)))
  have hcg : (cyclotomicCharMod Ω N g).val = v.q :=
    cyclotomicCharMod_eq_of_isPrimitiveRoot hζ (hs.2.symm.trans (cyclotomicCharMod_eq_iff.mp hcy ζ hζ.pow_eq_one))
  obtain ⟨j,hj⟩ := exists_comap_intQpBar_eq (hA.valuation_natCast_lt_one_iff.mpr hpv)
  have hF : IsFrob ((intQpBar v.q).comap j) v.q s := hj ▸ hf
  have hu (w) (hw : w ∈ finPlacesAbove E v.q) := ramificationIdx_eq_one_of_not_dvd_discr hd
    ((mem_finPlacesAbove_iff hp).mp hw)
  rw [tateRayProjection_artin]
  exact (show μ s = μ g from hs.1).symm.trans ((tateTransfer_frobenius_ray E N j hF hn hu).trans
    (primeIdeles_ray_eq_cyclotomic_inv E σ N hn hu hcg))

/-- Tate's normalized arithmetic class for a complex automorphism: one finite idele,
and uniqueness modulo one global scalar for both the Artin and polarization readings. -/
theorem exists_tateIdele (σ : ℂ ≃+* ℂ) :
    ∃ f : (𝔸f E)ˣ, artinMap Gal(Ω/E) f = tateHalfTransfer E (tateRestrict σ) ∧
      (f * star f) / tateCyclotomicIdele E σ ∈ principalIdele.range ∧
      ∀ b : (𝔸f E)ˣ, artinMap Gal(Ω/E) b = tateHalfTransfer E (tateRestrict σ) →
        (b * star b) / tateCyclotomicIdele E σ ∈ principalIdele.range →
        ∃ u : Eˣ, b = principalIdele u * f := by
  obtain ⟨a,ha⟩ := artinMap_surjective Gal(Ω/E) (tateHalfTransfer E (tateRestrict σ))
  obtain ⟨f,hf,hn⟩ := exists_same_artin_polarized E a (tateCyclotomicIdele E σ)
    ((artin_mul_star_of_tateHalfTransfer E _ _ ha).trans (tateTransfer_eq_artin_cyclotomic E σ))
  refine ⟨f,hf.trans ha,hn,fun b hb hbn ↦ ?_⟩
  have hratio := principalIdele.range.div_mem hbn hn
  rw [div_div_div_cancel_right] at hratio
  obtain ⟨u,hu⟩ := principal_of_same_artin_and_polarization E b f (hb.trans (hf.trans ha).symm) hratio
  exact ⟨u, (div_eq_iff_eq_mul.mp hu.symm)⟩

end New.CMType

namespace New.Parameters
variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
variable [Algebra (P.E s) Ω]

/-- The marked physical stage has an arithmetic Tate multiplier with its actual Weil-data
cyclotomic factor for every complex automorphism. -/
theorem exists_stage_tate_multiplier (σ : ℂ ≃+* ℂ) :
    ∃ (f : (𝔸f (P.E s))ˣ) (u : (P.E s)ˣ),
      artinMap Gal(Ω/(P.E s)) f = CMType.tateHalfTransfer (P.E s) (CMType.tateRestrict σ) ∧
      f.val * star f.val = (principalIdele u).val *
        finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val := by
  obtain ⟨f,hf,⟨u,hu⟩,_⟩ := CMType.exists_tateIdele (P.E s) σ
  exact ⟨f,u,hf,congrArg Units.val (div_eq_iff_eq_mul.mp hu.symm)⟩

end New.Parameters
