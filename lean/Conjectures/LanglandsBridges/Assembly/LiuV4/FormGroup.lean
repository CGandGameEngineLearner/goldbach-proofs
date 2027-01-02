import Conjectures.LanglandsBridges.Assembly.LiuV4.FormImage
namespace LiuGlobalTransfer.Form
open ICv MvPolynomial
set_option maxHeartbeats 4000000
variable {I J B E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field B] [IsAlgClosed B] [Field E]
  {H : Subgroup (G I B)} {Q : Subgroup (G J B)}

theorem ofBase (ι : B →+* E) (x : H) : Point ι H (mp ι x.val) := by
  intro f hf
  have h := natEv (RingHom.id B) ι x.val f
  rw [RingHom.comp_id,show eval₂Hom (RingHom.id B) (coord x.val) f = 0 from hf _ x.property,map_zero] at h
  exact h.symm

def group (ι : B →+* E) (closed : ClosedModel H) : Subgroup (G I E) where
  carrier := {x | Point ι H x}
  one_mem' := by simpa using ofBase ι (1 : H)
  mul_mem' := by
    intro x y hx hy p hp
    let P : ∀ {A : Type} [CommRing A], (B →+* A) → G I A → G I A → A :=
      fun {_} [_] e a b => eval₂Hom e (coord (a*b)) p
    apply spread ι closed (@P) _ _ hx hy
    · intro A D _ _ i e a b
      unfold P
      rw [natEv,map_mul]
    · exact fun a b => hp _ (H.mul_mem a.property b.property)
  inv_mem' := by
    intro x hx p hp
    let P : ∀ {A : Type} [CommRing A], (B →+* A) → G I A → G I A → A :=
      fun {_} [_] e a _ => eval₂Hom e (coord a⁻¹) p
    apply spread ι closed (@P) _ _ hx hx
    · intro A D _ _ i e a b
      unfold P
      rw [natEv,map_inv]
    · exact fun a _ => hp _ (H.inv_mem a.property)

theorem mul (ι : B →+* E) (closed : ClosedModel H)
    (t : H ≃* Q) (f : Code I J B) (hf : Realizes f t)
    {x y : G I E} (hx : Point ι H x) (hy : Point ι H y)
    {a b : G J E} (ha : coord a = run ι f x) (hb : coord b = run ι f y) :
    EnvB.mat (run ι f (x*y)) true = (a*b).val := by
  ext i j
  let P : ∀ {A : Type} [CommRing A], (B →+* A) → G I A → G I A → A :=
    fun {_} [_] e z w => (EnvB.mat (run e f (z*w)) true -
      EnvB.mat (run e f z) true * EnvB.mat (run e f w) true) i j
  have h : P ι x y = 0 := by
    apply spread ι closed (@P) _ _ hx hy
    · intro A D _ _ u e z w
      unfold P
      change (u.mapMatrix _) i j = _
      rw [map_sub,map_mul,natMat,natMat,natMat,map_mul]
    · intro z w
      unfold P
      rw [← Subgroup.coe_mul,hf z,hf w,hf (z*w),map_mul,EnvB.matT,EnvB.matT,EnvB.matT]
      exact sub_self _
  unfold P at h
  rw [← ha,← hb,Matrix.sub_apply] at h
  exact sub_eq_zero.mp h

theorem baseMap (ι : B →+* E) (t : H ≃* Q) (f : Code I J B) (hf : Realizes f t)
    (x : H) : run ι f (mp ι x.val) = coord (mp ι (t x).val) := by
  have h := natRun ι (RingHom.id B) f x.val
  rw [RingHom.comp_id,hf x] at h
  rw [← h]
  funext ⟨s,i,j⟩
  cases s <;> rfl
end LiuGlobalTransfer.Form
