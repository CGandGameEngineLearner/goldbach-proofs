import Conjectures.TriangleLogSaving.Ov04.Shape
import Conjectures.TriangleLogSaving.Ov04.NoFour
import Conjectures.TriangleLogSaving.Ov04.Screen
import Conjectures.TriangleLogSaving.Ov04.Missed

namespace OV04
open PairErasure Finset OV01 OV03

private theorem reverse_screen {b i j k : ℕ} (s : screen b j i k) : screen b i j k := by
  intro a d
  rcases s d a with h | ⟨m,x,t,e,o,u⟩
  · exact .inl (by rwa [Nat.add_comm i j])
  · exact .inr ⟨m,x,t,e,o,u.symm⟩

private theorem between_fiber {w X Y : ℕ → ℝ} (hx : Same w X) (hy : Same w Y) :
    Same X Y := fun U hu => (hx U hu).symm.trans (hy U hu)

/- If a measurement does not distinguish two signals while a third
   signal remains possible, the whole fiber specifies the only possible
   such measurement. This conclusion is uniform in the colliding pair. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem exceptional {w X Y Z : ℕ → ℝ} {C : Finset ℕ} (pw : Pos w) (hc : C ∈ OU02.fixes)
    (px : Pos X) (py : Pos Y) (pz : Pos Z) (sx : Same w X) (sy : Same w Y) (sz : Same w Z)
    (xy : ¬Equal X Y) (xz : ¬Equal X Z) (yz : ¬Equal Y Z) (coll : (obs C X)^2 = (obs C Y)^2) :
    C = OU02.winner (exception (∑ i ∈ variableSet w, i)) := by
  classical
  have bound := no_four (S := variableSet w) (filter_subset _ _) (clique pw)
  obtain ⟨i,j,k,fi,fj,fk,ij,ik,jk,eik,ejk,ff,fg,fh,eqs⟩ :=
    shape pw bound px py pz sx sy sz xy xz yz
  have hi := fam_sub fi
  have hj := fam_sub fj
  have hk := fam_sub fk
  have sxy := between_fiber sx sy
  obtain ⟨cy,hit⟩ := missed hc hi hj ij px py sxy ff coll
  rw [fix_eq] at hc
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  have checked : screen b i j k := by
    rcases hit with h | h
    · exact review hb (i,j) h k fk
    · exact reverse_screen (review hb (j,i) h k fk)
  rcases checked eik ejk with ex | ⟨m,x,_,hx,out,t⟩
  · rw [eqs,sum_insert (by simp [ij,ik]),sum_pair jk,← add_assoc]
    exact congrArg OU02.winner ex
  have sub := subset_of_mark (fix_sub (fix_mem hb)) m
  exfalso
  rcases t with t | t
  · exact slack_impossible hi hj hk ij ik jk sub hx out t px py pz
      sxy (between_fiber sx sz) ff fg cy
  · have g : FlipPair Y X j i := by
      intro q hq
      rw [ne_comm,ff q hq,or_comm]
    exact slack_impossible hj hi hk ij.symm jk ik sub hx out t py px pz
      (between_fiber sy sx) (between_fiber sy sz) g fh (by rw [cy,neg_neg])

end OV04
