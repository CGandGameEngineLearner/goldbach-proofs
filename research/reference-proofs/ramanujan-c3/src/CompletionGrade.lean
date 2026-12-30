import QuotientEigen
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (ψ : W × SL →* B.G)


theorem completion_grade (hp : Completes P ψ) :
    Commute (ψ (D.frob,1)).val.val P.N ∧ ∀ (x : V) (j : ℕ), P.N x = 0 →
    x ∈ LinearMap.range (P.N^j) →
    (P.r D.frob).val.val x - (D.half D.frob : ℂ)^j • (ψ (D.frob,1)).val.val x ∈
      LinearMap.range (P.N^(j+1)) := by
  obtain ⟨⟨hd,n,h2,hz,hup⟩,_⟩ := hp
  obtain ⟨q⟩ := recoverTriple B.J B.normal P.r D.half ψ hd P.N P.tangent n h2 hz hup
  have a (x : V) := LinearMap.congr_fun q.ef x
  have b (x : V) := LinearMap.congr_fun q.he x
  have c (x : V) := LinearMap.congr_fun q.hf x
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply,neg_smul,LinearMap.neg_apply] at a b c
  have ef (x : V) : P.N (q.f x) = q.f (P.N x) + q.h x := by rw [← a x];abel
  have eh (x : V) : P.N (q.h x) = q.h (P.N x) - (2 : ℂ) • P.N x := by rw [← b x];abel
  have hf (x : V) : q.h (q.f x) = q.f (q.h x) - (2 : ℂ) • q.f x := by
    have e := c x
    rw [← neg_neg ((2 : ℂ) • q.f x),← e];abel
  let A := (ψ (D.frob,1)).val.val
  let ρ := (Units.coeHom _).comp (slUnits ψ)
  have hc : Commute A P.N := by
    apply commutes_root A _ n hz
    intro t
    rw [← hup]
    change (ψ (D.frob,1)).val.val * (ψ (1,upper t)).val.val =
      (ψ (1,upper t)).val.val * (ψ (D.frob,1)).val.val
    rw [← Units.val_mul,← Units.val_mul,← Subgroup.coe_mul,← Subgroup.coe_mul,← map_mul,← map_mul]
    simp
  refine ⟨hc,?_⟩
  intro x j hx he
  have h := diagonal_grade P.N q.h q.f ef eh hf q.n ρ q.up q.low q.nilE (D.half D.frob) x j hx he
  have h' := range_invariant A P.N hc _ _ h
  rw [map_sub,map_smul,← mul_apply_eq_comp] at h'
  have e : A * ρ (diagonal (D.half D.frob)) = (P.r D.frob).val.val := by
    change (ψ (D.frob,1)).val.val * (ψ (1,diagonal (D.half D.frob))).val.val = _
    rw [← Units.val_mul,← Subgroup.coe_mul,← map_mul,← hd]
    simp
  rw [e] at h'
  exact h'
