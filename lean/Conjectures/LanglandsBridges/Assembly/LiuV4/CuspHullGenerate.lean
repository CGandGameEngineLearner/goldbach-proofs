import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspHullClosure
namespace LiuGlobalTransfer.Parabolic.Hull
open ICv MvPolynomial
set_option maxHeartbeats 6000000
variable {n : ℕ} {B : Type} [Field B] (Q : Subgroup (U n B))
def Candidate (N : Subgroup (U n B)) : Prop :=
  N ≤ Q ∧ Closed N ∧ Irr (N : Set (U n B)) ∧
  (∀ x ∈ Q, ∀ y ∈ N, x*y*x⁻¹ ∈ N) ∧ ∀ x ∈ N, (x.val-1)^n=0
def members : Set (U n B) := {x | ∃ N, Candidate Q N ∧ x ∈ N}
def join : Subgroup (U n B) where
  toSubmonoid := Submonoid.closure (members Q)
  inv_mem' := by
    intro x hx
    change x ∈ Submonoid.closure (members Q) at hx
    change x⁻¹ ∈ Submonoid.closure (members Q)
    induction hx using Submonoid.closure_induction_left with
    | one => rw [inv_one]; exact Submonoid.one_mem _
    | mul_left a ha b _ ih =>
      obtain ⟨N,h,ha⟩ := ha
      rw [mul_inv_rev]
      exact Submonoid.mul_mem _ ih (Submonoid.subset_closure ⟨N,h,N.inv_mem ha⟩)
theorem into {N : Subgroup (U n B)} (h : Candidate Q N) : N ≤ join Q :=
  fun _ hx => Submonoid.subset_closure (s:=members Q) ⟨N,h,hx⟩
theorem le : join Q ≤ Q := by
  intro x hx
  change x ∈ Submonoid.closure (members Q) at hx
  exact Submonoid.closure_le.mpr (show members Q ⊆ (Q.toSubmonoid : Set (U n B)) from by
    rintro _ ⟨N,h,hy⟩; exact h.1 hy) hx
theorem normal : ∀ x ∈ Q, ∀ y ∈ join Q, x*y*x⁻¹ ∈ join Q := by
  intro x hx y hy
  change y ∈ Submonoid.closure (members Q) at hy
  induction hy using Submonoid.closure_induction_left with
  | one => simp
  | mul_left a ha b _ ih =>
    obtain ⟨N,h,ha⟩ := ha
    rw [show x*(a*b)*x⁻¹ = (x*a*x⁻¹)*(x*b*x⁻¹) by group]
    exact (join Q).mul_mem (into Q h (h.2.2.2.1 x hx a ha)) ih

theorem irr : Irr (join Q : Set (U n B)) := by
  intro f g h
  by_cases z : ZeroOn (join Q : Set (U n B)) f
  · exact .inl z
  unfold ZeroOn at z
  push Not at z
  obtain ⟨x,hx,ne⟩ := z
  have prop (y : U n B) (hy : y ∈ join Q) :
      ∀ a ∈ join Q, eval (coord a) f ≠ 0 → eval (coord (a*y)) g = 0 := by
    change y ∈ Submonoid.closure (members Q) at hy
    induction hy using Submonoid.closure_induction_left with
    | one =>
      intro a ha hn
      have hz := h a ha
      rw [map_mul] at hz
      rw [mul_one]
      exact (mul_eq_zero.mp hz).resolve_left hn
    | mul_left b hb y _ ih =>
      intro a ha hn
      obtain ⟨N,c,mb⟩ := hb
      obtain ⟨u,hu⟩ := left a f
      obtain ⟨w,hw⟩ := right y g
      obtain ⟨v,hv⟩ := left a w
      have hz : ZeroOn (N : Set (U n B)) (u*v) := by
        intro t ht
        rw [map_mul,hu,hv]
        dsimp only
        rw [hw]
        by_cases hl : eval (coord (a*t)) f = 0
        · rw [hl,zero_mul]
        exact mul_eq_zero_of_right _ (ih _ ((join Q).mul_mem ha (into Q c ht)) hl)
      rcases c.2.2.1 u v hz with m|m
      · exact False.elim (hn (by simpa using (hu 1).symm.trans (m 1 N.one_mem)))
      · rw [← mul_assoc]
        exact (hw (a*b)).symm.trans ((hv b).symm.trans (m b mb))
  right
  intro y hy
  simpa using prop _ ((join Q).mul_mem ((join Q).inv_mem hx) hy) x hx ne
#print axioms irr
end LiuGlobalTransfer.Parabolic.Hull
