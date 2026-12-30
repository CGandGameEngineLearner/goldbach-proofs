import AmbientAgreement
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
open scoped Classical
variable {A : Type} [Group A] (Γ Ξ K : Subgroup A)

def cell (t g : A) : Prop :=
  ∃ a ∈ Γ, ∃ b ∈ Ξ, ∃ u ∈ K, g = a*b*t*u

def deltaCell (t g : A) : ℂ := if cell Γ Ξ K t g then 1 else 0

theorem delta_self (t : A) : deltaCell Γ Ξ K t t = 1 :=
  ite_eq_left ⟨1,Γ.one_mem,1,Ξ.one_mem,1,K.one_mem,by simp⟩

theorem cell_move (hz : Ξ ≤ Subgroup.center A) (t g a b u : A)
    (ha : a ∈ Γ) (hb : b ∈ Ξ) (hu : u ∈ K) (h : cell Γ Ξ K t g) :
    cell Γ Ξ K t (a*b*g*u) := by
  obtain ⟨c,hc,d,hd,v,hv,rfl⟩ := h
  refine ⟨a*c,Γ.mul_mem ha hc,b*d,Ξ.mul_mem hb hd,v*u,K.mul_mem hv hu,?_⟩
  have e := Subgroup.mem_center_iff.mp (hz hb) c
  simp only [mul_assoc]
  rw [← mul_assoc b c,← e,mul_assoc]

theorem delta_periodic (hz : Ξ ≤ Subgroup.center A) (t : A) :
    PeriodicLevel Γ Ξ K (deltaCell Γ Ξ K t) := by
  constructor
  · intro a ha b hb g u hu
    have h : cell Γ Ξ K t (a*b*g*u) ↔ cell Γ Ξ K t g := by
      refine ⟨fun e => ?_,cell_move Γ Ξ K hz t g a b u ha hb hu⟩
      have k := cell_move Γ Ξ K hz t _ _ _ _ (Γ.inv_mem ha) (Ξ.inv_mem hb) (K.inv_mem hu) e
      rw [Subgroup.mem_center_iff.mp (hz (Ξ.inv_mem hb)) a⁻¹,← mul_inv_rev] at k
      simpa [← mul_assoc] using k
    simp only [deltaCell,h]
  · refine ⟨{t},Set.finite_singleton _,?_⟩
    intro g hg
    have h : cell Γ Ξ K t g := by
      by_contra hn
      exact hg (ite_eq_right hn)
    obtain ⟨a,ha,b,hb,u,hu,e⟩ := h
    exact ⟨a,ha,b,hb,t,rfl,u,hu,e⟩
