import PermModule
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
noncomputable section
variable {H : Type} [Group H] (K : Subgroup H)
  {U : Type} [AddCommGroup U] [Module ℂ U] (T : H →* End ℂ U) (x : U)

def orbitPush : (H ⧸ K →₀ ℂ) →ₗ[ℂ] U :=
  Finsupp.lift U ℂ (H ⧸ K) (fun q => T q.out x)

theorem orbit_single (hx : ∀ a ∈ K, T a x = x) (a : H) (c : ℂ) :
    orbitPush K T x (Finsupp.single (↑a : H ⧸ K) c) = c • T a x := by
  have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' (↑a : H ⧸ K)).symm
  have e := congrArg (T a) (hx _ h)
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left] at e
  simp [orbitPush,Finsupp.lift_apply,e]

theorem orbit_equivariant (hx : ∀ a ∈ K, T a x = x) (a : H) (f : H ⧸ K →₀ ℂ) :
    orbitPush K T x (permute a f) = T a (orbitPush K T x f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | single q c =>
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective q
    rw [permute_single]
    change orbitPush K T x (Finsupp.single (↑(a*b) : H ⧸ K) c) = _
    rw [orbit_single K T x hx,orbit_single K T x hx,map_smul,← mul_apply_eq_comp,← map_mul]

variable [TopologicalSpace H] [IsTopologicalGroup H]
def cosetModule (ho : IsOpen (K : Set H)) : SmoothModule H where
  V := H ⧸ K →₀ ℂ
  π := permAction
  smooth := by
    apply smooth_perm
    intro q r
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective r
    have e : {g : H | g • (↑a : H ⧸ K) = (↑b : H ⧸ K)} =
        (fun g => (g*a)⁻¹*b) ⁻¹' (K : Set H) := Set.ext fun _ => QuotientGroup.eq
    rw [e]
    exact ho.preimage (by fun_prop)
