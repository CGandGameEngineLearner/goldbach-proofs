import Conjectures.LanglandsBridges.Assembly.LiuV4.FormExtension
namespace LiuGlobalTransfer.Form
open ICv MvPolynomial Extension
set_option maxHeartbeats 4000000
variable {I J B E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field B] [IsAlgClosed B] [Field E]
  {H : Subgroup (G I B)} {Q : Subgroup (G J B)}

def Lifts (e : H ≃* Q) (g : B →+* B) (s : Equiv.Perm J) (a : G J B) :=
  ∀ y : H, ∃ x : H, y.val = mp g x.val ∧ shift s a (e y).val = mp g (e x).val

theorem shiftRun (ι : B →+* E) (closed : ClosedModel H)
    (e : H ≃* Q) (f : Code I J B) (hf : Realizes f e)
    (g : B →+* B) (s : Equiv.Perm J) (a : G J B) (hs : Lifts e g s a)
    {x : G I E} (hx : Point ι H x) {y : G J E} (hy : coord y = run ι f x) :
    (shift s (mp ι a) y).val = EnvB.mat (run (ι.comp g) f x) true := by
  ext i j
  let P : ∀ {A : Type} [CommRing A], (B →+* A) → G I A → G I A → A :=
    fun {_} [_] u z _ => ((mp u a).inv * EnvB.mat (run u f z) true * (mp u a).val) (s i) (s j) -
      run (u.comp g) f z (true,i,j)
  have h : P ι x x = 0 := by
    apply Form.spread ι closed (@P) _ _ hx hx
    · intro A D _ _ w u z v
      unfold P
      rw [map_sub]
      congr 1
      · change (w.mapMatrix _) (s i) (s j) = _
        rw [map_mul,map_mul,natMat]
        rfl
      · exact congrFun (natRun w (u.comp g) f z) (true,i,j)
    · intro z _
      obtain ⟨v,hv,he⟩ := hs z
      unfold P
      rw [hf z,RingHom.id_comp,hv,baseMap g e f hf v]
      exact sub_eq_zero.mpr (congrArg (fun q : G J B => q.val i j) he)
  unfold P at h
  rw [← hy] at h
  exact sub_eq_zero.mp h

theorem reverseRun (ι : B →+* E) (closed : ClosedModel Q)
    (e : H ≃* Q) (b : Code J I B) (hb : Realizes b e.symm)
    (g : B →+* B) (s : Equiv.Perm J) (a : G J B) (hs : Lifts e g s a)
    {y : G J E} (hy : Point ι Q y) :
    run (ι.comp g) b (shift s (mp ι a) y) = run ι b y := by
  funext k
  let P : ∀ {A : Type} [CommRing A], (B →+* A) → G J A → G J A → A :=
    fun {_} [_] u z _ => run (u.comp g) b (shift s (mp u a) z) k - run u b z k
  have h : P ι y y = 0 := by
    apply Form.spread ι closed (@P) _ _ hy hy
    · intro A D _ _ w u z v
      unfold P
      rw [map_sub,congrFun (natRun w (u.comp g) b _) k,congrFun (natRun w u b z) k,shiftNat]
      rfl
    · intro z _
      obtain ⟨v,hv,he⟩ := hs (e.symm z)
      rw [e.apply_symm_apply] at he
      unfold P
      rw [RingHom.id_comp,hb z,show mp (RingHom.id B) a = a from rfl,he,baseMap g e.symm b hb (e v),
        e.symm_apply_apply,hv,sub_self]
  exact sub_eq_zero.mp h
end LiuGlobalTransfer.Form
