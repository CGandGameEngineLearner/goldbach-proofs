import Conjectures.TriangleLogSaving.Pa02.Bridge
import Conjectures.TriangleLogSaving.Pa02.Fiber
import Conjectures.TriangleLogSaving.Pa02.Screen
import Conjectures.TriangleLogSaving.Pa02.Estimate

namespace PA2
open PairErasure Finset OV2 FiberAux
open scoped Classical

private theorem joins (X Y Z : Finset ℕ) :
    ({X,Y} : Finset (Finset ℕ)) ∪ {Z,Y} = {X,Y,Z} := by
  ext U
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem upper : ∀ p : Item, p.2 ∈ OU02.fixes → partialHit p → p ∈ target := by
  rintro ⟨T,U⟩ hu' h
  change U ∈ OU02.fixes at hu'
  obtain ⟨u,v,w,ht,he,hs,_⟩ := h
  rw [fix_list] at hu'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu'
  change flex u v w = T at he
  change (obs (OU02.winner a) u)^2 = (obs (OU02.winner a) v)^2 at hs
  obtain ⟨pu,pv,pw,nuv,nuw,nvw,suv,suw⟩ := ht
  obtain ⟨A,B,C,ha',hb',_,ab,ac,bc,f,g,e⟩ := triangle no4 pu pv pw suv suw nuv nuw nvw
  have ht' : T = {A,B,C} := by
    rw [← he,flex,f,g]
    exact joins _ _ _
  obtain ⟨fa,fb,mab,ma,nc⟩ := charged ha' hb' ab pu pv suv nuv f ha hs
  have fc := (pair_family pu pw suw nuw bc.symm g).1
  have cc : C ∈ diff M u w := by rw [g]; simp
  have aa : A ∈ diff M u v := by rw [f]; simp
  have bb : B ∈ diff M u v := by rw [f]; simp
  have mac := cross pu pv pw suv suw aa cc ac
  have mbc := cross pu pv pw suv suw bb cc bc
  rw [ht']
  obtain ⟨i,hi,rfl⟩ := mem_image.mp fa
  obtain ⟨j,hj,rfl⟩ := mem_image.mp fb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp fc
  obtain ⟨sub,ok⟩ := screen hi hj hk ha mab mac mbc ma.1 ma.2
  exact ok (estimate hi hj hk (fun h => ab (congrArg row h)) (fun h => ac (congrArg row h))
    (fun h => bc (congrArg row h)) ⟨pu,pv,pw,nuv,nuw,nvw,suv,suw⟩ f g e sub nc hs)

end PA2
