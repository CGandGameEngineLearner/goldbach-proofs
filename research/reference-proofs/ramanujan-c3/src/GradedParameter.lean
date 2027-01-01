import GradeAction
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (u : (End ℂ V)ˣ)

theorem graded_parameter (hp : ∃ ψ, Completes P ψ) (hu : u*u = 1)
    (hn : Commute u.val P.N) (hr : ∀ w, Commute u.val (P.r w).val.val) :
    ∃ (n : ℕ) (ψ : W × SL →* (End ℂ V)ˣ), 2 ≤ n ∧ P.N ^ n = 0 ∧
      (∀ w, ψ (w,diagonal (D.half w)) = (P.r w).val) ∧
      (∀ t, (ψ (1,upper t)).val = truncated n P.N t) ∧
      (∀ g, Commute u.val (ψ g).val) ∧ GradeAction P (ψ (D.frob,1)).val := by
  obtain ⟨H,F,ef,eh,hf,uf,cf⟩ := symmetric_triple P u hp hu hn hr
  have a (x : V) := LinearMap.congr_fun ef x
  have b (x : V) := LinearMap.congr_fun eh x
  have c (x : V) := LinearMap.congr_fun hf x
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply,neg_smul,LinearMap.neg_apply] at a b c
  have ef' (x : V) : P.N (F x) = F (P.N x) + H x := by rw [← a x];abel
  have eh' (x : V) : P.N (H x) = H (P.N x) - (2 : ℂ) • P.N x := by rw [← b x];abel
  have hf' (x : V) : H (F x) = F (H x) - (2 : ℂ) • F x := by
    have e := c x
    rw [← neg_neg ((2 : ℂ) • F x),← e];abel
  obtain ⟨n,ρ,h2,hz,_,hi,hl,_⟩ := algebraicIntegration P.N H F ef' eh' hf'
  have aux (g : (End ℂ V)ˣ) (X Y : End ℂ V) (h : conjMap g X = Y) : g.val * X = Y * g.val := by
    rw [← h,conj_apply,mul_assoc _ (g⁻¹).val,Units.inv_mul,mul_one]
  have low (w : W) : (P.r w).val.val * F = ((↑(D.half w)⁻¹ : ℂ)^2 • F) * (P.r w).val.val := by
    rw [Units.val_inv_eq_inv_val,inv_pow]
    exact aux _ _ _ (cf w)
  obtain ⟨ψ,⟨hs,hd⟩,_⟩ := correctedParameter (B.G.subtype.comp P.r) D.half ρ P.N F n hi hl
    (fun w => aux _ _ _ (P.covariance w)) low
  refine ⟨n,ψ,h2,hz,hd,fun t => ?_,?_,?_⟩
  · rw [hs];exact hi t
  · rintro ⟨w,s⟩
    rw [show (w,s) = (w,diagonal (D.half w)) * ((1 : W),(diagonal (D.half w))⁻¹ * s) by simp,
      map_mul,hd,hs,Units.val_mul]
    apply (hr w).mul_right
    have e := scaleFull ρ u.val P.N F n 1 hi hl (by simpa using hn.eq) (by simpa using uf.eq)
    change u.val * ρ ((diagonal (D.half w))⁻¹ * s) = ρ ((diagonal (D.half w))⁻¹ * s) * u.val
    simpa using e ((diagonal (D.half w))⁻¹ * s)
  · have law (g : SL) : Commute (ψ (D.frob,1)).val (ρ g) := by
      change (ψ (D.frob,1)).val * (ρ.toHomUnits g).val = (ρ.toHomUnits g).val * (ψ (D.frob,1)).val
      rw [← hs,← Units.val_mul,← Units.val_mul,← map_mul,← map_mul]
      simp
    constructor
    · exact commutes_root _ _ n hz (fun t => by rw [← hi];exact law _)
    intro x j a hx hx' ha
    have e := diagonal_grade P.N H F ef' eh' hf' n ρ hi hl hz (D.half D.frob) x j hx hx'
    have eq : (P.r D.frob).val.val = ρ (diagonal (D.half D.frob)) * (ψ (D.frob,1)).val := by
      have e' : ψ (D.frob,diagonal (D.half D.frob)) = (P.r D.frob).val := hd _
      rw [← e',show (D.frob,diagonal (D.half D.frob)) =
        ((1 : W),diagonal (D.half D.frob)) * (D.frob,1) by simp,map_mul,hs,Units.val_mul]
      rfl
    rw [eq,mul_apply_eq_comp,ha,map_smul,← smul_smul,← smul_sub]
    exact Submodule.smul_mem _ _ e
