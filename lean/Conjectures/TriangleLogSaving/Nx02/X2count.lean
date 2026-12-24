import Conjectures.TriangleLogSaving.Nx02.X2necessary
import Conjectures.TriangleLogSaving.Nx02.X2catalog
import Conjectures.TriangleLogSaving.Nx02.X2make

namespace X2
open XFour Finset

lemma put {a b c : ℕ} (ha : a ∈ I) (ab : a < b) (bc : b < c)
    (f : propair a b ∧ (a < b → b ∈ nbr a))
    (g : propair a c ∧ (a < c → c ∈ nbr a))
    (q : propair b c ∧ (b < c → c ∈ nbr b)) :
    ({a,b,c} : Finset ℕ) ∈ catalog := by
  have t := full a ha b (f.2 ab) c (mem_inter.mpr ⟨g.2 (ab.trans bc), q.2 bc⟩) f.1 g.1
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a,b,c),t,rfl⟩)

private lemma unions (a b c : ℕ) :
    ({a,b} : Finset ℕ) ∪ {a,c} = {a,b,c} := by
  ext i
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

private lemma sw12 (a b c : ℕ) :
    ({a,b,c} : Finset ℕ) = {b,a,c} := Finset.insert_comm _ _ _

private lemma sw23 (a b c : ℕ) :
    ({a,b,c} : Finset ℕ) = {a,c,b} := congrArg (insert a) (Finset.pair_comm _ _)

set_option maxHeartbeats 400000 in
lemma upper {w v u : ℕ → ℝ} (h : tri w v u) : flip w v ∪ flip w u ∈ catalog := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,f,g,q⟩ := classify h
  have ab' := common h.1 ha hb ab f
  have ac' := common h.2.1 ha hc ac g
  have bc' := common h.2.2 hb hc bc q
  have ba' := common h.1 hb ha ab.symm (f.trans (Finset.pair_comm _ _))
  have ca' := common h.2.1 hc ha ac.symm (g.trans (Finset.pair_comm _ _))
  have cb' := common h.2.2 hc hb bc.symm (q.trans (Finset.pair_comm _ _))
  rw [f,g,unions]
  have aux (x y z : ℕ) (e : ({a,b,c} : Finset ℕ) = {x,y,z})
      (ht : ({x,y,z} : Finset ℕ) ∈ catalog) :
      ({a,b,c} : Finset ℕ) ∈ catalog := by rw [e]; exact ht
  rcases lt_or_gt_of_ne ab with p|p
  · rcases lt_or_gt_of_ne bc with t|t
    · exact aux a b c rfl (put ha p t ab' ac' bc')
    rcases lt_or_gt_of_ne ac with l|l
    · exact aux a c b (sw23 _ _ _) (put ha l t ac' ab' cb')
    · exact aux c a b ((sw23 _ _ _).trans (sw12 _ _ _)) (put hc l p ca' cb' ab')
  · rcases lt_or_gt_of_ne ac with t|t
    · exact aux b a c (sw12 _ _ _) (put hb p t ba' bc' ac')
    rcases lt_or_gt_of_ne bc with l|l
    · exact aux b c a ((sw12 _ _ _).trans (sw23 _ _ _)) (put hb l t bc' ba' ca')
    · exact aux c b a ((sw12 _ _ _).trans ((sw23 _ _ _).trans (sw12 _ _ _))) (put hc l p cb' ca' ba')

lemma lower {S : Finset ℕ} (hs : S ∈ catalog) : S ⊆ I ∧
    ∃ w v u : ℕ → ℝ, tri w v u ∧ flip w v ∪ flip w u = S := by
  obtain ⟨⟨i,j,k⟩,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  obtain ⟨hi,hj,hk,ij,jk,p,q,ok⟩ := sound (i,j,k) ht
  exact ⟨insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)),
    make hi hj hk ij jk p q ok⟩

open scoped Classical in
theorem total :
    (I.powerset.filter fun S => ∃ w v u : ℕ → ℝ, tri w v u ∧ flip w v ∪ flip w u = S).card = 61 := by
  refine Eq.trans (congrArg Finset.card ?_) count
  ext S
  rw [mem_filter,mem_powerset]
  constructor
  · rintro ⟨_,w,v,u,h,rfl⟩
    exact upper h
  · exact lower

end X2
