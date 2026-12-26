import Conjectures.Cuts.Refute035636f8810791f538da49b7.Costs

/-!
Adaptation of the last separation step in WeightedRowLoss by
carl-joseph-lee. We only use rigidity in the presence of an actual
fresh pair, exactly the additional condition in Armed.
-/

open Finset BalancedCuts
open scoped Classical

namespace TapeRigidity.OG2

variable {H : Family} {L U V : Block} {i j t : ℕ}

private lemma noJoin {G : Type} [AddCommGroup G] {a : ℕ → G} (s : Armed H L (blank a) i)
    (g : Live H L) (w : neutral H a) (u : U ∈ H) (new : Fresh L U)
    (xu : pivot i ∈ U) (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i))) :
    False := by
  classical
  have cl := broken_base s.brokenRow
  have m : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap cl)
  by_cases small : U ⊆ {pivot i}
  · exact no_small g u new cl (t := pivot i) (fun _ hy => mem_insert_of_mem (small hy)) m
  obtain ⟨t,ht⟩ := sdiff_nonempty.mpr small
  simp only [mem_sdiff,mem_singleton] at ht
  obtain ⟨live,sub⟩ := sharing s.bare g u xu ub uc ht.1 ht.2
  have e : U = {pivot i,t} := Subset.antisymm sub (by simp [insert_subset_iff,xu,ht.1])
  have z : a (pivot i) = 0 := (mem_filter.mp (live_fixed g w m)).2
  have k := w _ u
  rw [e,sum_pair (Ne.symm ht.2),z,zero_add] at k
  have d := mem_powerset.mp (g.dom u) ht.1
  exact no_small g u new cl sub (s.rigid t (mem_filter.mpr ⟨d,k⟩)
    live ht.2 (ub ht.1) (uc ht.1) (e ▸ u) (e ▸ new))

private lemma housed {G : Type} [AddCommGroup G] {a : ℕ → G} (s : Armed H L (blank a) i)
    (g : Live H L) (w : neutral H a) (u : U ∈ H) (new : Fresh L U) (xu : pivot i ∈ U) :
    Local (base i) U ∨ Local (owner i) U ∨ Local (owner (mate i)) U := by
  have pi := broken_pair s.brokenRow
  have cp := broken_base s.brokenRow
  have ys : ∃ y ∈ U, y ≠ pivot i := by
    by_contra! no
    exact alone g u new cp xu fun _ h => mem_singleton.mpr (no _ h)
  obtain ⟨y,yu,yn⟩ := ys
  have al (sub : U ⊆ row (base i)) (b : U ⊆ row (owner i)) :=
    yn (privateEdge pi (sub yu) (b yu))
  have ar (sub : U ⊆ row (base i)) (b : U ⊆ row (owner (mate i))) : False := by
    apply yn
    rw [← pivot_mate pi]
    exact privateEdge (mateP pi) (by rw [sameBase pi]; exact sub yu) (b yu)
  have bc := noJoin s g w u new xu
  have pick {p} (hp : p ∈ par) (sub : U ⊆ row p) :
      p = base i ∨ p = owner i ∨ p = owner (mate i) := by
    have k := stems_mem.mpr ⟨hp,sub xu⟩
    simpa only [pivotStems pi,mem_insert,mem_singleton] using k
  obtain ⟨p,hp,sub⟩ := must_sit g u new
  rcases pick hp sub with rfl|rfl|rfl
  · left
    refine ⟨sub,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact e
    · exact (al sub (e ▸ h)).elim
    · exact (ar sub (e ▸ h)).elim
  · right; left
    refine ⟨sub,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact (al (e ▸ h) sub).elim
    · exact e
    · exact (bc sub (e ▸ h)).elim
  · right; right
    refine ⟨sub,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact (ar (e ▸ h) sub).elim
    · exact (bc (e ▸ h) sub).elim
    · exact e

private lemma noArm {G : Type} [AddCommGroup G] {a : ℕ → G} (s : Armed H L (blank a) i)
    (g : Live H L) (w : neutral H a) : False := by
  have pi := broken_pair s.brokenRow
  have cp := broken_base s.brokenRow
  have li := broken_lost s.brokenRow
  have mi := mateP pi
  have xy : pivot i ≠ gap (owner i) :=
    fun e => base_ne pi (armUnique.1 _ (baseP pi) _ (own i) e)
  obtain ⟨U,hu,sep⟩ := g.recov.separate (g.parent _ (baseP pi))
    (gp (baseP pi)) (gp (own i)) (tip_pt mi) xy (gap_tip (baseP pi) mi) (gap_tip (own i) mi)
  obtain ⟨ne,u⟩ := mem_erase.mp hu
  have new : Fresh L U := by
    intro j hj lj e
    subst U
    rcases sep with ⟨x,y,z⟩|⟨_,y,z⟩
    · exact (old_exclusive pi hj x y z).elim (fun eq => ne (congrArg row eq))
        (fun eq => lj (eq.symm ▸ li))
    · rcases all_rows hj with h|h
      · exact no_reverse pi h Subset.rfl y z
      · exact no_reverse pi (own j) (inside (child h)) y z
  rcases sep with ⟨x,y,z⟩|⟨_,y,z⟩
  · rcases housed s g w u new x with loc|loc|loc
    · exact forbid_anchor g u new loc cp x
    · exact forbid_broken g w u new loc pi li cp s.left x s.bright (.inl y)
    · have xm : pivot (mate i) ∈ U := by rw [pivot_mate pi]; exact x
      by_cases m : mate i ∈ L
      · exact forbid_broken g w u new loc mi m (by rw [sameBase pi];exact cp)
          s.right xm (s.other m) (.inr z)
      have sub : U ⊆ row (mate i) := by
        by_contra no
        exact z (nesting g u loc (child (pair_kid mi)) m no (in_pair mi).1 xm (in_pair mi).2)
      apply alone g u new cp x
      intro t ht
      have b := sub ht
      rw [pair_row mi,pivot_mate pi,mem_insert,mem_singleton] at b
      exact mem_singleton.mpr (b.resolve_right (fun e => z (e ▸ ht)))
  · obtain ⟨p,hp,sub⟩ := must_sit g u new
    exact no_reverse pi hp sub y z

theorem impossible {G : Type} [AddCommGroup G] {a : ℕ → G}
    (g : Live H L) (w : neutral H a) (z : (blank a).card ≤ 48)
    (ll : L.card = 11) (ls : 2 * (touched L).card + (L ∩ pairs).card = 28) :
    False := by
  obtain ⟨i,s⟩ := choose g w z ll ls
  exact noArm s g w

end TapeRigidity.OG2
