import Torus160
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

variable [Group W]
structure WeylAction (r : ℕ) (W : Type) [Group W] where
  act : W → SatTorus r → SatTorus r
  cont : ∀ w, Continuous (act w)
  one : ∀ x, act 1 x = x
  mul : ∀ u v x, act (u*v) x = act u (act v x)
  star : ∀ u x, dualStar (act u x) = act u (dualStar x)

namespace WeylAction
variable (A : WeylAction r W)
def Regular (s : SatTorus r) := ∀ w, A.act w s = s → w = 1
def Stable (s : SatTorus r) := ∃ w, dualStar s = A.act w s

omit [Fintype W] in
theorem stable_act {x : SatTorus r} (h : A.Stable x) (u : W) : A.Stable (A.act u x) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨u*w*u⁻¹,?_⟩
  rw [A.star,hw,← A.mul,← A.mul,inv_mul_cancel_right]

theorem near {s : SatTorus r} (hr : A.Regular s) (hu : dualStar s = s) :
    ∀ᶠ x in 𝓝 s, A.Stable x → A.Regular x ∧ dualStar x = x := by
  have h : ∀ᶠ x in 𝓝 s, ∀ u : W, u ≠ 1 → A.act u x ≠ x ∧ A.act u x ≠ dualStar x := by
    apply eventually_all.mpr
    intro u
    by_cases e : u = 1
    · exact Eventually.of_forall fun _ h => (h e).elim
    have h₁ : A.act u s ≠ s := fun he => e (hr u he)
    have h₂ : A.act u s ≠ dualStar s := by rw [hu];exact h₁
    filter_upwards [(isOpen_ne_fun (A.cont u) continuous_id).eventually_mem h₁,
      (isOpen_ne_fun (A.cont u) star_cont).eventually_mem h₂] with x hx hy
    exact fun _ => ⟨hx,hy⟩
  filter_upwards [h] with x hx
  rintro ⟨w,hw⟩
  have e : w = 1 := Classical.byContradiction fun hw' => (hx w hw').2 hw.symm
  exact ⟨fun u he => Classical.byContradiction fun hn => (hx u hn).1 he,by rw [hw,e,A.one]⟩

#print axioms near
#print axioms stable_act
