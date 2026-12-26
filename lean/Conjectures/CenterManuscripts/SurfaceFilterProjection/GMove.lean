import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Actual

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)
open SFD.Alt Matrix

lemma first_col (t : A.I → ℤ) (ht : ¬A.B (A.z t)) (w : A.I → Word)
    (hs : atP (A.zz t) S.G.F ∣ A.nu S.G t w 2 - 1) :
    ∃ b : Fin 3 → A.R[X], (∃ B : WMat A.R, A.Tracks S.G w B ∧ b = fun j => B j 2) ∧
    (∀ i, atP (A.zz t) S.G.F^S.G.m ∣ (b i).eval (A.zz t) - A.nu S.G t w i) ∧
    baseP A.R S.G.F ∣ b 0 ∧ baseP A.R S.G.F ∣ b 1 ∧ baseP A.R S.G.F ∣ b 2 - 1 := by
  obtain ⟨B,hb,hd,_⟩ := A.path S.G w S.ok
  have he (i : Fin 3) : atP (A.zz t) S.G.F^S.G.m ∣ (B i 2).eval (A.zz t) - A.nu S.G t w i :=
    (A.πeq _ _ _ _).mp (((A.πeq S.G t _ _).mpr (hb t i 2)).trans (A.nu_mw S t w i))
  refine ⟨_,⟨B,hb,rfl⟩,he,?_,?_,?_⟩
  · obtain ⟨s,_,hs⟩ := hd 0;simpa using hs 2
  · obtain ⟨s,_,hs⟩ := hd 1;simpa using hs 2
  obtain ⟨s,hsg,hs'⟩ := hd 2
  have h2 : baseP A.R S.G.F ∣ B 2 2 - C s := by simpa using hs' 2
  have h3 := Polynomial.eval_dvd (x:=A.zz t) h2
  rw [eval_sub,eval_C] at h3
  have h4 := (dvd_pow_self _ (by have := m_ge S.G;omega : S.G.m ≠ 0)).trans (he 2)
  have hv : atP (A.zz t) S.G.F ∣ A.nu S.G t w 2 - s := by
    have h' := dvd_sub h3 h4
    rw [sub_sub_sub_cancel_left] at h'
    exact h'
  rw [A.pos_sign S ht hs hv hsg,map_one] at h2
  exact h2

lemma add_turn (z : A.I → ℤ) (w : A.I → Word) (i : Fin 3) {n : A.I → ℕ}
    (hn : A.Close (A.natZ (fun _ => 0)) (A.natZ n)) (k : Fin 3) :
    A.res (A.nu S.G z w k) = A.res (A.nu S.G z (fun l => alt i 2 (2*n l) ++ w l) k) := by
  simpa [alt] using A.change_n S z (fun _ => []) w i 2 hn k

theorem general_move : (S.R P).GMove := by
  intro A t z e m hm hb _ ht hz hne w p hh
  have h := (A.link_iff S P t e w p).mpr (Eventually.of_forall hh)
  have hs := S.sign P _ _ _ _ h
  obtain ⟨_,⟨B,hb',rfl⟩,he,h0,h1,h2⟩ := A.first_col S t ht w hs
  obtain ⟨a,c,x,y,ha,hc,hx,hy,hq⟩ := S.adjust P _ _ _ _ _ (A.nz S t)
    (A.state_of S t w hs) h he h0 h1 h2
  have hzero : A.natZ (fun _ => 0) = 0 := by simpa [natZ] using A.nat_const 0
  obtain ⟨n,hn,ha'⟩ := A.realize S hz hne (ha.trans hzero.symm)
  obtain ⟨r,hr,hc'⟩ := A.realize S hz hne (hc.trans hzero.symm)
  let v : A.I → Word := fun l => alt 0 2 (2*n l) ++ alt 1 2 (2*r l) ++ w l
  have hv (l : A.I) : signs (v l) 2 = signs (w l) 2 := by
    simp only [v,signs_add,signs_alt,one_mul]
  have hν (k : Fin 3) : A.res (A.nu S.G z w k) = A.res (A.nu S.G z v k) := by
    simp only [v,List.append_assoc]
    exact (A.add_turn S z w 1 hr k).trans (A.add_turn S z _ 0 hn k)
  have h' := A.finish S P ht hz hm hb h v hv hν x y _ hx hy hq
    (A.action_actual S z a c n r ha' hc' w B hb')
  exact h'.mono (fun i hi => ⟨v i,hi⟩)


end Frame

end
end SFP
