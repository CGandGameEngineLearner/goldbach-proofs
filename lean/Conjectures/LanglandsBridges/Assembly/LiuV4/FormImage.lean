import Conjectures.LanglandsBridges.Assembly.LiuV4.FormSpread
namespace LiuGlobalTransfer.Form
open ICv MvPolynomial
set_option maxHeartbeats 4000000
variable {I J B E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field B] [IsAlgClosed B] [Field E]
  {H : Subgroup (G I B)} {Q : Subgroup (G J B)}
abbrev Code (I J B : Type) [Field B] := Z J → MvPolynomial (Z I) B
noncomputable def run {A : Type} [CommRing A] (e : B →+* A) (f : Code I J B) (x : G I A) :=
  fun z => eval₂Hom e (coord x) (f z)
def Realizes (f : Code I J B) (t : H ≃* Q) :=
  ∀ x : H, run (RingHom.id B) f x.val = coord (t x).val

theorem natRun {A D : Type} [CommRing A] [CommRing D] (i : A →+* D) (e : B →+* A)
    (f : Code I J B) (x : G I A) :
    (fun z => i (run e f x z)) = run (i.comp e) f (mp i x) :=
  funext fun z => natEv e i x (f z)

theorem natMat {A D : Type} [CommRing A] [CommRing D] (i : A →+* D) (e : B →+* A)
    (f : Code I J B) (x : G I A) (s : Bool) :
    i.mapMatrix (EnvB.mat (run e f x) s) = EnvB.mat (run (i.comp e) f (mp i x)) s :=
  Matrix.ext fun k l => congrFun (natRun i e f x) (s,k,l)

theorem image (ι : B →+* E) (closed : ClosedModel H)
    (t : H ≃* Q) (f : Code I J B) (hf : Realizes f t)
    {x : G I E} (hx : Point ι H x) :
    ∃ y : G J E, Point ι Q y ∧ coord y = run ι f x := by
  have hm (s : Bool) : EnvB.mat (run ι f x) s * EnvB.mat (run ι f x) (!s) = 1 := by
    ext k l
    let P : ∀ {A : Type} [CommRing A], (B →+* A) → G I A → G I A → A :=
      fun {_} [_] e a _ => (EnvB.mat (run e f a) s * EnvB.mat (run e f a) (!s) - 1) k l
    have h : P ι x x = 0 := by
      apply spread ι closed (@P) _ _ hx hx
      · intro A D _ _ i e a b
        unfold P
        change (i.mapMatrix _ ) k l = _
        rw [map_sub,map_mul,natMat,natMat,map_one]
      · intro a _
        unfold P
        rw [hf a]
        cases s
        · rw [EnvB.matF,show (!false) = true from rfl,EnvB.matT,Units.inv_val,sub_self,Matrix.zero_apply]
        · rw [EnvB.matT,show (!true) = false from rfl,EnvB.matF,Units.val_inv,sub_self,Matrix.zero_apply]
    exact sub_eq_zero.mp h
  let y : G J E := ⟨_,_,hm true,hm false⟩
  have eq : coord y = run ι f x := by
    funext ⟨s,i,j⟩
    cases s <;> rfl
  refine ⟨y,?_,eq⟩
  intro p hp
  rw [eq]
  let P : ∀ {A : Type} [CommRing A], (B →+* A) → G I A → G I A → A :=
    fun {_} [_] e a _ => eval₂Hom e (run e f a) p
  apply spread ι closed (@P) _ _ hx hx
  · intro A D _ _ i e a b
    unfold P
    rw [MvPolynomial.map_eval₂Hom,natRun]
  · intro a _
    unfold P
    rw [hf a]
    exact hp _ (t a).property

theorem cancel (ι : B →+* E) (closed : ClosedModel H)
    (t : H ≃* Q) (f : Code I J B) (b : Code J I B) (hf : Realizes f t) (hb : Realizes b t.symm)
    {x : G I E} (hx : Point ι H x) {y : G J E} (hy : coord y = run ι f x) :
    run ι b y = coord x := by
  funext k
  let P : ∀ {A : Type} [CommRing A], (B →+* A) → G I A → G I A → A :=
    fun {_} [_] e a _ => eval₂Hom e (run e f a) (b k) - coord a k
  have h : P ι x x = 0 := by
    apply spread ι closed (@P) _ _ hx hx
    · intro A D _ _ i e a z
      unfold P
      rw [map_sub,MvPolynomial.map_eval₂Hom,natRun]
      rcases k with ⟨s,k,l⟩
      cases s <;> rfl
    · intro a _
      unfold P
      rw [hf a]
      apply sub_eq_zero.mpr
      have h := congrFun (hb (t a)) k
      rw [t.symm_apply_apply] at h
      exact h
  unfold P at h
  rw [← hy] at h
  exact sub_eq_zero.mp h
end LiuGlobalTransfer.Form
