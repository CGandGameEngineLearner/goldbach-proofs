import Conjectures.LanglandsBridges.Assembly.LiuV4.FlagSubstitution
namespace LiuGlobalTransfer.Parabolic.Hull
open ICv MvPolynomial
set_option maxHeartbeats 6000000
variable {n m : ℕ} {B F : Type} [Field B] [Field F] [Algebra F B]
variable {H P : Subgroup (U n B)} {G Q : Subgroup (U m B)} {e : H ≃* G}
structure Linked (e : H ≃* G) (P : Subgroup (U n B)) (Q : Subgroup (U m B)) : Prop where
  left : P ≤ H
  right : Q ≤ G
  iff : ∀ x : H, x.val ∈ P ↔ (e x).val ∈ Q

theorem Linked.symm (t : Linked e P Q) : Linked e.symm Q P :=
  ⟨t.right,t.left,fun y => by simpa using (t.iff (e.symm y)).symm⟩

theorem linkedImage (e : H ≃* G) (h : P ≤ H) : ∃ Q, Linked e P Q := by
  let f := G.subtype.comp e.toMonoidHom
  refine ⟨(P.comap H.subtype).map f,h,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact (e x).property
  · intro x
    constructor
    · exact fun hx => ⟨x,hx,rfl⟩
    · rintro ⟨a,ha,eq⟩
      have ea : a = x := e.injective (Subtype.ext eq)
      subst a
      exact ha

theorem Linked.le {A : Subgroup (U n B)} {D : Subgroup (U m B)}
    (t : Linked e P Q) (u : Linked e A D) (h : P ≤ A) : Q ≤ D := by
  intro x hx
  exact (u.symm.iff ⟨x,t.right hx⟩).mpr (h ((t.symm.iff _).mp hx))

def Eligible (H P : Subgroup (U n B)) :=
  P ≤ H ∧ Group.IsSolvable P ∧ Closed P ∧ Irr (P : Set (U n B))

theorem Linked.eligible (t : Linked e P Q) (f : Charts F e) (g : Charts F e.symm)
    (cg : Closed G) (h : Eligible H P) : Eligible G Q := by
  obtain ⟨r,_,hr⟩ := pullback f
  obtain ⟨s,_,hs⟩ := pullback g
  have van (a : Poly m B) : ZeroOn (Q : Set _) a ↔ ZeroOn (P : Set _) (r a) := by
    constructor
    · intro z x hx
      rw [hr a ⟨x,t.left hx⟩]
      exact z _ ((t.iff _).mp hx)
    · intro z y hy
      let b : G := ⟨y,t.right hy⟩
      have key := z _ ((t.symm.iff b).mp hy)
      rw [hr,e.apply_symm_apply] at key
      exact key
  refine ⟨t.right,?_,?_,?_⟩
  · let inst := h.2.1
    let k := e.symm.toMonoidHom.comp (Subgroup.inclusion t.right)
    let j := (H.subtype.comp k).codRestrict P (fun y => (t.symm.iff _).mp y.property)
    apply Group.isSolvable_of_isSolvable_injective (f:=j)
    intro a b ab
    exact Subtype.ext (congrArg (fun x : G => x.val) (e.symm.injective
      (Subtype.ext (congrArg (fun x : P => x.val) ab) : k a = k b)))
  · intro y hy
    have gy : y ∈ G := cg (fun a ha => hy a (fun x hx => ha x (t.right hx)))
    let b : G := ⟨y,gy⟩
    apply (t.symm.iff b).mpr
    apply h.2.2.1
    intro a ha
    rw [← hs a b]
    apply hy
    intro x hx
    rw [hs a ⟨x,t.right hx⟩]
    exact ha _ ((t.symm.iff _).mp hx)
  · intro a b ab
    have key := (van _).mp ab
    rw [map_mul] at key
    exact (h.2.2.2 _ _ key).imp (van a).mpr (van b).mpr

def MaxSolv (H P : Subgroup (U n B)) :=
  Eligible H P ∧ ∀ A, Eligible H A → P ≤ A → A = P

theorem Linked.maxSolv (t : Linked e P Q) (f : Charts F e) (g : Charts F e.symm)
    (ch : Closed H) (cg : Closed G) (h : MaxSolv H P) : MaxSolv G Q := by
  refine ⟨t.eligible f g cg h.1,?_⟩
  intro D hd le
  obtain ⟨A,u⟩ := linkedImage e.symm hd.1
  have eq := h.2 A (u.eligible g f ch hd) (t.symm.le u le)
  exact le_antisymm (u.symm.le t eq.le) le
#print axioms Linked.maxSolv
end LiuGlobalTransfer.Parabolic.Hull
