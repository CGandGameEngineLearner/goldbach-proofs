import ModelApprox136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

namespace ModelSpace
open Reynolds
variable {X : Type}
  (K : Set B.G) (j : X → SL →* B.G)
variable (a : valid K j)

theorem admits (D : WeilFrame W) (r : W →* B.G) (hr : ∀ w, B.proj (r w) = B.action w) (φ : W × SL →* B.G)
    (he : ∀ w, φ (w,diagonal (D.half w)) = r w)
    (hk : ∀ w, φ (w,1) ∈ K) (x : X) (hx : ∀ s, φ (1,s) = j x s) (hi : ∀ s, (j x s).val ∈ B.J) :
    ∃ u : valid K j, product K j u = φ := by
  let _ := B.groupDelta
  let a : X × (W → K) := (x,fun w => ⟨φ (w,1),hk w⟩)
  have h (w : W) (s : SL) : φ (w,1) * j x s = φ (w,s) := by
    rw [← hx,← map_mul];simp
  have ha : a ∈ valid K j := by
    refine ⟨φ.map_one,fun u v => ?_,fun w => ?_,fun w s => ?_⟩
    · change φ (u*v,1) = φ (u,1) * φ (v,1)
      rw [← map_mul];simp
    · change B.proj (φ (w,1)) = _
      have e := hr w
      rw [← he,← h,map_mul,(B.kernel _).mpr (hi _),mul_one] at e
      exact e
    change φ (w,1) * j x s = j x s * φ (w,1)
    rw [h,← hx,← map_mul];simp
  exact ⟨⟨a,ha⟩,MonoidHom.ext fun z => h z.1 z.2⟩

#print axioms admits
