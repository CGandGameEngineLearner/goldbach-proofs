import GlueAgreement
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
noncomputable section
variable {H : Type} [Group H] (K : Subgroup H)
  {U : Type} [AddCommGroup U] [Module ℂ U] (T : H →* End ℂ U) (x : U)

theorem orbit_unique (hx : ∀ a ∈ K, T a x = x)
    (f : (H ⧸ K →₀ ℂ) →ₗ[ℂ] U)
    (he : ∀ a z, f (permute a z) = T a (f z))
    (h1 : f (Finsupp.single (↑(1 : H) : H ⧸ K) 1) = x) :
    f = orbitPush K T x := by
  apply Finsupp.lhom_ext
  intro q c
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  have h := he a (Finsupp.single (↑(1 : H) : H ⧸ K) 1)
  rw [h1,permute_single,show a • (↑(1 : H) : H ⧸ K) = (↑a : H ⧸ K) from
    congrArg (fun g : H => (↑g : H ⧸ K)) (mul_one a)] at h
  rw [orbit_single K T x hx,← h,← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]
