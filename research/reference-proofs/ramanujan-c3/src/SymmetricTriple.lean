import InnerLie
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (u : (End ℂ V)ˣ)

theorem symmetric_triple (hp : ∃ ψ, Completes P ψ) (hu : u*u = 1)
    (hn : Commute u.val P.N) (hr : ∀ w, Commute u.val (P.r w).val.val) :
    ∃ H F : End ℂ V, P.N*F-F*P.N = H ∧ H*P.N-P.N*H = (2 : ℂ) • P.N ∧
      H*F-F*H = (-2 : ℂ) • F ∧ Commute u.val F ∧
      ∀ w, conjMap (P.r w).val F = ((D.half w : ℂ)^2)⁻¹ • F := by
  by_cases he : P.N = 0
  · exact ⟨0,0,by simp [he,Commute.zero_right]⟩
  obtain ⟨ψ,⟨hd,n,h2,hz,hup⟩,_⟩ := hp
  obtain ⟨q⟩ := recoverTriple B.J B.normal P.r D.half ψ hd P.N P.tangent n h2 hz hup
  have hx : ⁅P.N,⁅P.N,q.f⁆⁆ = (-2 : ℂ) • P.N := by
    change ⁅P.N,P.N*q.f-q.f*P.N⁆ = _
    rw [q.ef,← lie_skew,Ring.lie_def,q.he,neg_smul]
  obtain ⟨H,F,hf,uf,cf⟩ := fixed_lowering (innerLie u) (inner_twice u hu) P.N q.f he
    (LieAlgebra.ad_nilpotent_of_nilpotent P.nilpotent) ((inner_fixed u _).mpr hn) hx
  refine ⟨H,F,hf.lie_e_f,hf.lie_h_e_smul ℂ,by rw [neg_smul]; exact hf.lie_lie_smul_f ℂ,(inner_fixed u _).mp uf,?_⟩
  intro w
  have hq : innerLie (P.r w).val ⁅P.N,q.f⁆ = ⁅P.N,q.f⁆ := by
    rw [Ring.lie_def,q.ef]
    exact (inner_fixed _ _).mpr (q.fixed w).symm
  have e := cf (innerLie (P.r w).val) (D.half w ^ 2) (inner_commute _ _ (hr w).symm)
    (by rw [Units.val_pow_eq_pow_val];exact P.covariance w) hq
  rw [Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val] at e
  exact e
