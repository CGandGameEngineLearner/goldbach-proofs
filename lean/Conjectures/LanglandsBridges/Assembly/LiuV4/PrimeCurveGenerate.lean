import Conjectures.LanglandsBridges.Assembly.LiuV4.PrimeCurve
namespace LiuGlobalTransfer.Prime
open ICv MvPolynomial Parabolic.Hull
set_option maxHeartbeats 6000000
variable {n : ℕ} {B : Type} [Field B]

def points (S : Set (Bˣ → U n B)) : Set (U n B) :=
  {x | ∃ a ∈ S, x ∈ Set.range a ∨ x⁻¹ ∈ Set.range a}
def generated (S : Set (Bˣ → U n B)) : Subgroup (U n B) where
  toSubmonoid := Submonoid.closure (points S)
  inv_mem' := by
    intro x hx
    change x ∈ Submonoid.closure (points S) at hx
    change x⁻¹ ∈ Submonoid.closure (points S)
    induction hx using Submonoid.closure_induction_left with
    | one => rw [inv_one]; exact Submonoid.one_mem _
    | mul_left a ha b _ ih =>
      obtain ⟨c,hc,h⟩ := ha
      rw [mul_inv_rev]
      exact Submonoid.mul_mem _ ih (Submonoid.subset_closure ⟨c,hc,by simpa using h.symm⟩)

theorem pointMem {S : Set (Bˣ → U n B)} {a : Bˣ → U n B} (ha : a ∈ S) {x}
    (hx : x ∈ Set.range a) : x ∈ generated S :=
  Submonoid.subset_closure (s:=points S) ⟨a,ha,.inl hx⟩

theorem pointsCurve {S : Set (Bˣ → U n B)} (all : ∀ a ∈ S, Path a)
    {x} (hx : x ∈ points S) : ∃ a, Path a ∧ x ∈ Set.range a ∧ Set.range a ⊆ (generated S : Set _) := by
  obtain ⟨a,ha,h|h⟩ := hx
  · exact ⟨a,all a ha,h,fun _ z => pointMem ha z⟩
  refine ⟨fun t => (a t)⁻¹,⟨by simp [(all a ha).1],?_⟩,?_,?_⟩
  · rintro ⟨b,i,j⟩
    cases b
    · exact (all a ha).2 (true,i,j)
    · exact (all a ha).2 (false,i,j)
  · obtain ⟨t,ht⟩ := h
    exact ⟨t,by simp [ht]⟩
  · rintro _ ⟨t,rfl⟩
    exact (generated S).inv_mem (pointMem ha ⟨t,rfl⟩)
theorem generatedIrr [Infinite B] (S : Set (Bˣ → U n B)) (all : ∀ a ∈ S, Path a) : Irr (generated S : Set (U n B)) := by
  intro f g h
  by_cases z : ZeroOn (generated S : Set (U n B)) f
  · exact .inl z
  unfold ZeroOn at z
  push Not at z
  obtain ⟨x,hx,ne⟩ := z
  have prop (y : U n B) (hy : y ∈ generated S) :
      ∀ a ∈ generated S, eval (coord a) f ≠ 0 → eval (coord (a*y)) g = 0 := by
    change y ∈ Submonoid.closure (points S) at hy
    induction hy using Submonoid.closure_induction_left with
    | one =>
      intro a ha hn
      have hz := h a ha
      rw [map_mul] at hz
      rw [mul_one]
      exact (mul_eq_zero.mp hz).resolve_left hn
    | mul_left b hb y _ ih =>
      intro a ha hn
      obtain ⟨a₀,c,mb,into⟩ := pointsCurve all hb
      obtain ⟨u,hu⟩ := left a f
      obtain ⟨w,hw⟩ := right y g
      obtain ⟨v,hv⟩ := left a w
      have hz : ZeroOn (Set.range a₀) (u*v) := by
        intro t ht
        rw [map_mul,hu,hv]
        dsimp only
        rw [hw]
        by_cases hl : eval (coord (a*t)) f = 0
        · rw [hl,zero_mul]
        exact mul_eq_zero_of_right _ (ih _ ((generated S).mul_mem ha (into ht)) hl)
      rcases c.irreducible u v hz with m|m
      · exact False.elim (hn (by simpa using (hu 1).symm.trans (m 1 ⟨1,c.1⟩)))
      · rw [← mul_assoc]
        exact (hw (a*b)).symm.trans ((hv b).symm.trans (m b mb))
  right
  intro y hy
  simpa using prop _ ((generated S).mul_mem ((generated S).inv_mem hx) hy) x hx ne

#print axioms generatedIrr
end LiuGlobalTransfer.Prime
