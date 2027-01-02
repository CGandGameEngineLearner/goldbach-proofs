import Conjectures.LanglandsBridges.Assembly.LiuV4.FlagSubgroups
namespace LiuGlobalTransfer.Parabolic.Hull
open ICv MvPolynomial
set_option maxHeartbeats 5000000
variable {n m : ℕ} {B F : Type} [Field B] [Field F] [Algebra F B]
variable {H P : Subgroup (U n B)} {G Q : Subgroup (U m B)} {e : H ≃* G}

noncomputable def SepIdeal (F : Type) [Field F] [Algebra F B] (P : Subgroup (U n B)) :=
  Ideal.span {f | ZeroOn (P : Set (U n B)) f ∧ SepPoly F f}
def Defined (F : Type) [Field F] [Algebra F B] (P : Subgroup (U n B)) :=
  ∀ f, ZeroOn (P : Set (U n B)) f → f ∈ SepIdeal F P

theorem Linked.defined (t : Linked e P Q) (f : Charts F e) (g : Charts F e.symm)
    (ambient : Defined F G) (hp : Defined F P) : Defined F Q := by
  obtain ⟨r,_,hr⟩ := pullback f
  obtain ⟨s,ss,hs⟩ := pullback g
  have sub : SepIdeal F G ≤ SepIdeal F Q := by
    apply Ideal.span_le.mpr
    rintro a ⟨ha,sa⟩
    exact Ideal.subset_span ⟨fun x hx => ha x (t.right hx),sa⟩
  have push : SepIdeal F P ≤ Ideal.comap s (SepIdeal F Q) := by
    apply Ideal.span_le.mpr
    rintro a ⟨ha,sa⟩
    change s a ∈ SepIdeal F Q
    refine Ideal.subset_span ⟨?_,ss a sa⟩
    intro y hy
    rw [hs a ⟨y,t.right hy⟩]
    exact ha _ ((t.symm.iff _).mp hy)
  intro a ha
  have ra : ZeroOn (P : Set (U n B)) (r a) := by
    intro x hx
    rw [hr a ⟨x,t.left hx⟩]
    exact ha _ ((t.iff _).mp hx)
  have key : s (r a) ∈ SepIdeal F Q := push (hp _ ra)
  have err : a - s (r a) ∈ SepIdeal F Q := by
    apply sub
    apply ambient
    intro y hy
    rw [map_sub,hs _ ⟨y,hy⟩,hr,e.apply_symm_apply,sub_self]
  simpa only [sub_add_cancel] using (SepIdeal F Q).add_mem err key

theorem Linked.classification (t : Linked e P Q) (f : Charts F e) (g : Charts F e.symm)
    (ch : Closed H) (cg : Closed G) (dh : Defined F H) (dg : Defined F G) :
    MaxSolv H P ∧ Defined F P ↔ MaxSolv G Q ∧ Defined F Q :=
  ⟨fun h => ⟨t.maxSolv f g ch cg h.1,t.defined f g dg h.2⟩,
   fun h => ⟨t.symm.maxSolv g f cg ch h.1,t.symm.defined g f dh h.2⟩⟩
#print axioms Linked.defined
#print axioms Linked.classification
end LiuGlobalTransfer.Parabolic.Hull
