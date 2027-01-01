import SymmetricTriple
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (u : (End ℂ V)ˣ)

theorem symmetric_parameter (hp : ∃ ψ, Completes P ψ) (hu : u*u = 1)
    (hn : Commute u.val P.N) (hr : ∀ w, Commute u.val (P.r w).val.val) :
    ∃ (n : ℕ) (ψ : W × SL →* (End ℂ V)ˣ), 2 ≤ n ∧ P.N ^ n = 0 ∧
      (∀ w, ψ (w,diagonal (D.half w)) = (P.r w).val) ∧
      (∀ t, (ψ (1,upper t)).val = truncated n P.N t) ∧
      ∀ g, Commute u.val (ψ g).val := by
  obtain ⟨H,F,ef,eh,hf,uf,cf⟩ := symmetric_triple P u hp hu hn hr
  have a (x : V) := LinearMap.congr_fun ef x
  have b (x : V) := LinearMap.congr_fun eh x
  have c (x : V) := LinearMap.congr_fun hf x
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply,neg_smul,LinearMap.neg_apply] at a b c
  obtain ⟨n,ρ,h2,hz,_,hi,hl,_⟩ := algebraicIntegration P.N H F
    (fun x => by rw [← a x];abel) (fun x => by rw [← b x];abel)
    (fun x => by have e := c x;rw [← neg_neg ((2 : ℂ) • F x),← e];abel)
  have aux (g : (End ℂ V)ˣ) (X Y : End ℂ V) (h : conjMap g X = Y) : g.val * X = Y * g.val := by
    rw [← h,conj_apply,mul_assoc _ (g⁻¹).val,Units.inv_mul,mul_one]
  have low (w : W) : (P.r w).val.val * F = ((↑(D.half w)⁻¹ : ℂ)^2 • F) * (P.r w).val.val := by
    rw [Units.val_inv_eq_inv_val,inv_pow]
    exact aux _ _ _ (cf w)
  obtain ⟨ψ,⟨hs,hd⟩,_⟩ := correctedParameter (B.G.subtype.comp P.r) D.half ρ P.N F n hi hl
    (fun w => aux _ _ _ (P.covariance w)) low
  refine ⟨n,ψ,h2,hz,hd,fun t => ?_,?_⟩
  · rw [hs];exact hi t
  · rintro ⟨w,s⟩
    rw [show (w,s) = (w,diagonal (D.half w)) * ((1 : W),(diagonal (D.half w))⁻¹ * s) by simp,
      map_mul,hd,hs,Units.val_mul]
    apply (hr w).mul_right
    have e := scaleFull ρ u.val P.N F n 1 hi hl (by simpa using hn.eq) (by simpa using uf.eq)
    change u.val * ρ ((diagonal (D.half w))⁻¹ * s) = ρ ((diagonal (D.half w))⁻¹ * s) * u.val
    simpa using e ((diagonal (D.half w))⁻¹ * s)
