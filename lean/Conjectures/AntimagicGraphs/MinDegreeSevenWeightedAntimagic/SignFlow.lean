import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.SignBase

namespace WAM.Controls
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (J : Controls X Y)

def valAt (s : Y → ZMod 3) (x : X) (i : Y) := if J.a i = x then s i else -s i
def score (z : X → ZMod 3) (s : Y → ZMod 3) (x : X) :=
  z x + ∑ i ∈ J.hit x, J.valAt s x i

theorem score_congr (z : X → ZMod 3) (s t : Y → ZMod 3) (x : X)
    (h : ∀ i ∈ J.hit x, s i = t i) : J.score z s x = J.score z t x := by
  unfold score
  congr 1
  exact sum_congr rfl fun i hi => by simp only [valAt,h i hi]

theorem valAt_ne {s : Y → ZMod 3} (hs : ∀ i, s i ≠ 0) (x : X) (i : Y) :
    J.valAt s x i ≠ 0 := by
  unfold valAt
  split <;> simp [hs i]

theorem set_valAt (s : Y → ZMod 3) (hs : ∀ i, s i ≠ 0) (x : X) (i : Y)
    (c : ZMod 3) (hc : c ≠ 0) :
    ∃ t : Y → ZMod 3, (∀ j, t j ≠ 0) ∧ (∀ j, j ≠ i → t j = s j) ∧ J.valAt t x i = c := by
  refine ⟨Function.update s i (if J.a i = x then c else -c), ?_,?_,?_⟩
  · intro j
    by_cases h : j = i
    · subst j; split <;> simp [hc]
    simp [Function.update_of_ne h,hs j]
  · intro j hj; exact Function.update_of_ne hj _ _
  · unfold valAt
    simp only [Function.update_self]
    split <;> simp_all

theorem solve_part (z : X → ZMod 3) (U : Finset X) (allowed : Y → Prop)
    (escape : ∀ T ⊆ U, T.Nonempty → ∃ x ∈ T, ∃ i ∈ J.hit x,
      allowed i ∧ ∀ v ∈ T, i ∈ J.hit v → v = x)
    (s : Y → ZMod 3) (hs : ∀ i, s i ≠ 0) :
    ∃ t : Y → ZMod 3, (∀ i, t i ≠ 0) ∧ (∀ i, ¬allowed i → t i = s i) ∧
      ∀ v ∈ U, J.score z t v ≠ 0 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : U.Nonempty
    · obtain ⟨x,hx,i,hi,ha,huniq⟩ := escape U Subset.rfl hu
      obtain ⟨u,hu,hkeep,hgood⟩ := ih (U.erase x) (erase_ssubset hx)
        (fun T hT => escape T (hT.trans (erase_subset _ _)))
      by_cases hh : J.score z u x ≠ 0
      · exact ⟨u,hu,hkeep, fun v hv => by
          by_cases h : v = x
          · subst v; exact hh
          exact hgood v (mem_erase.mpr ⟨h,hv⟩)⟩
      obtain ⟨t,ht,he,htx⟩ := J.set_valAt u hu x i _ (neg_ne_zero.mpr (J.valAt_ne hu x i))
      refine ⟨t,ht,fun j hj => (he j (fun e => hj (e.symm ▸ ha))).trans (hkeep j hj),?_⟩
      intro v hv
      by_cases hvx : v = x
      · subst v
        have heq : ∑ j ∈ (J.hit x).erase i, J.valAt t x j =
              ∑ j ∈ (J.hit x).erase i, J.valAt u x j := by
          refine sum_congr rfl fun j hj => ?_
          simp only [valAt, he j (mem_erase.mp hj).1]
        have heq' := not_ne_iff.mp hh
        unfold score at heq' ⊢
        rw [← sum_erase_add _ _ hi,heq,htx]
        rw [← sum_erase_add _ _ hi] at heq'
        have hne := J.valAt_ne hu x i
        generalize J.valAt u x i = a at *
        generalize (∑ j ∈ (J.hit x).erase i, J.valAt u x j) = b at *
        generalize z x = c at *
        exact (by decide : ∀ a b c : ZMod 3, a ≠ 0 → c + (b + a) = 0 →
          c + (b + -a) ≠ 0) a b c hne heq'
      · rw [J.score_congr z t u v fun j hj => he j (fun e => hvx (huniq v hv (e ▸ hj)))]
        exact hgood v (mem_erase.mpr ⟨hvx,hv⟩)
    · exact ⟨s,hs,fun _ _ => rfl,fun v hv => (hu ⟨v,hv⟩).elim⟩

theorem hit_unique {i : Y} {x y v : X} (hi : J.a i = x ∧ J.b i = y ∨ J.a i = y ∧ J.b i = x)
    (h : i ∈ J.hit v) : v = x ∨ v = y := by
  rw [mem_hit] at h
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind

theorem reaches {C U : Finset X} (hc : J.Joined C) (hu : U ⊆ C) (hn : U ≠ C)
    (allowed : Y → Prop)
    (ha : ∀ x ∈ U, ∀ i ∈ J.hit x, i ∈ J.edges C → allowed i) :
    ∀ T ⊆ U, T.Nonempty → ∃ x ∈ T, ∃ i ∈ J.hit x,
      allowed i ∧ ∀ v ∈ T, i ∈ J.hit v → v = x := by
  intro T ht hnt
  obtain ⟨x,hx,y,hy,hny,i,hi⟩ := hc.2 T (ht.trans hu) hnt
    (fun h => hn (Subset.antisymm hu (h ▸ ht)))
  have hh : i ∈ J.hit x ∧ i ∈ J.edges C := by
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [mem_hit,mem_edges,hy,hu (ht hx)]
  exact ⟨x,hx,i,hh.1,ha x (ht hx) i hh.1 hh.2,fun v hv hivi =>
    (J.hit_unique hi hivi).resolve_right fun e => hny (e ▸ hv)⟩

theorem assign_sum (s : Y → ZMod 3) (hs : ∀ i, s i ≠ 0) (x : X)
    (I : Finset Y) (c : ZMod 3)
    (h0 : I.card = 0 → c = 0) (h1 : I.card = 1 → c ≠ 0) :
    ∃ t : Y → ZMod 3, (∀ j, t j ≠ 0) ∧ (∀ j ∉ I, t j = s j) ∧
      ∑ j ∈ I, J.valAt t x j = c := by
  induction I using Finset.induction_on generalizing c with
  | empty => exact ⟨s,hs,fun _ _ => rfl,by rw [sum_empty]; exact (h0 rfl).symm⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at h1
    have H : ∃ a : ZMod 3, a ≠ 0 ∧ (I.card = 0 → c-a = 0) ∧ (I.card = 1 → c-a ≠ 0) := by
      by_cases he : I.card = 0
      · exact ⟨c,h1 (by omega),fun _ => sub_self _, fun hh => by omega⟩
      obtain ⟨a,ha,hb⟩ :=
        (by decide : ∀ b : ZMod 3, ∃ a : ZMod 3, a ≠ 0 ∧ b-a ≠ 0) c
      exact ⟨a,ha,fun h => (he h).elim,fun _ => hb⟩
    obtain ⟨a,ha,hb,hc⟩ := H
    obtain ⟨u,hu,hu',hu''⟩ := ih (c-a) hb hc
    obtain ⟨t,ht,he,hv⟩ := J.set_valAt u hu x i a ha
    refine ⟨t,ht,fun j hj => ?_, ?_⟩
    · simp only [mem_insert,not_or] at hj
      exact (he j hj.1).trans (hu' j hj.2)
    · have hed : ∑ j ∈ I, J.valAt t x j = ∑ j ∈ I, J.valAt u x j := by
        refine sum_congr rfl fun j hj => ?_
        simp only [valAt, he j (fun e => hi (e ▸ hj))]
      rw [sum_insert hi,hv,hed,hu'']
      ring

theorem kernel_sign {C T : Finset X} (hc : J.Joined C) (ht : T ⊆ C) (htj : J.Joined T)
    (r : X) (hr : J.Free T r) (z : X → ZMod 3)
    (hsmall : (J.atV T r).card ≤ 2 → T = C ∧ J.Closed C ∧
      ((J.atV T r).card = 1 → z r = 0) ∧ ((J.atV T r).card = 2 → z r ≠ 0)) :
    ∃ t : Y → ZMod 3, (∀ i, t i ≠ 0) ∧ ∀ x ∈ C, J.score z t x ≠ 0 := by
  classical
  have er : C \ T ≠ C := fun h => (mem_sdiff.mp (show r ∈ C \ T from h.symm ▸ ht hr.1)).2 hr.1
  have esc := J.reaches hc sdiff_subset er (fun i => i ∉ J.edges T) (by
    intro x hx i hi _ he
    have hn := (mem_sdiff.mp hx).2
    obtain ⟨ha,hb⟩ := J.mem_edges.mp he
    rcases J.mem_hit.mp hi with h|h
    · exact hn (h ▸ ha)
    exact hn (h ▸ hb))
  obtain ⟨s,hs,_,hsout⟩ := J.solve_part z _ _ esc (fun _ => 1) (fun _ => one_ne_zero)
  obtain ⟨e,he⟩ := card_pos.mp (J.atV_pos htj hr)
  let I := (J.atV T r).erase e
  let L := J.hit r \ J.atV T r
  let c := -(z r + ∑ i ∈ L, J.valAt s r i)
  have hi := card_erase_of_mem he
  have hsmall' (h : (J.atV T r).card ≤ 2) : c = -z r := by
    obtain ⟨rfl,hcl,_⟩ := hsmall h
    simp [c,L,J.atV_closed hcl hr.1]
  have h0 (h : I.card = 0) : c = 0 := by
    have hp := J.atV_pos htj hr
    unfold I at h
    have hl : (J.atV T r).card = 1 := by omega
    rw [hsmall' (by omega),(hsmall (by omega)).2.2.1 hl,neg_zero]
  have h1 (h : I.card = 1) : c ≠ 0 := by
    unfold I at h
    have hl : (J.atV T r).card = 2 := by omega
    rw [hsmall' (by omega)]
    exact neg_ne_zero.mpr ((hsmall (by omega)).2.2.2 hl)
  obtain ⟨u,hu,hu',hus⟩ := J.assign_sum s hs r I c h0 h1
  let ok := fun i => i ∈ J.edges (T.erase r) ∨ i = e
  have esc' : ∀ U ⊆ T.erase r, U.Nonempty → ∃ x ∈ U, ∃ i ∈ J.hit x,
      ok i ∧ ∀ v ∈ U, i ∈ J.hit v → v = x := by
    intro U hU hn
    by_cases heq : U = T.erase r
    · subst U
      rcases J.mem_atV.mp he with ⟨⟨ha,hb⟩,h|h⟩
      · subst r
        refine ⟨J.b e,mem_erase.mpr ⟨(J.ab e).symm,hb⟩,e,by simp [mem_hit],.inr rfl,?_⟩
        intro v hv h
        exact ((J.mem_hit.mp h).resolve_left (mem_erase.mp hv).1.symm).symm
      · subst r
        refine ⟨J.a e,mem_erase.mpr ⟨J.ab e,ha⟩,e,by simp [mem_hit],.inr rfl,?_⟩
        intro v hv h
        exact ((J.mem_hit.mp h).resolve_right (mem_erase.mp hv).1.symm).symm
    · exact J.reaches hr.2 hU heq ok (fun x _ i _ h => .inl h) U Subset.rfl hn
  obtain ⟨t,htt,hte,htg⟩ := J.solve_part z _ _ esc' u hu
  have same (i : Y) (hne : i ∉ J.edges T) : t i = s i := by
    have hno : ¬ok i := by
      rintro (h|rfl)
      · have h' := J.mem_edges.mp h
        exact hne (J.mem_edges.mpr ⟨(mem_erase.mp h'.1).2,(mem_erase.mp h'.2).2⟩)
      exact hne (mem_inter.mp he).1
    exact (hte i hno).trans (hu' i fun h => hne (mem_inter.mp (mem_erase.mp h).2).1)
  refine ⟨t,htt,?_⟩
  intro x hx
  by_cases hxt : x ∈ T
  · by_cases hxr : x = r
    · subst x
      have hL : ∑ i ∈ L, J.valAt t r i = ∑ i ∈ L, J.valAt s r i := by
        refine sum_congr rfl fun i hi => ?_
        have hno : i ∉ J.edges T := fun h => (mem_sdiff.mp hi).2
          (mem_inter.mpr ⟨h,(mem_sdiff.mp hi).1⟩)
        simp only [valAt,same i hno]
      have hI : ∑ i ∈ I, J.valAt t r i = ∑ i ∈ I, J.valAt u r i := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨hie,hit⟩ := mem_erase.mp hi
        have hno : ¬ok i := by
          rintro (h|h)
          · have hi' := J.mem_edges.mp h
            exact ((J.mem_atV.mp hit).2.elim (mem_erase.mp hi'.1).1 (mem_erase.mp hi'.2).1)
          exact hie h
        simp only [valAt,hte i hno]
      have hsub : J.atV T r ⊆ J.hit r := inter_subset_right
      have heq : J.score z t r = J.valAt t r e := by
        unfold score
        rw [← sum_sdiff hsub,← sum_erase_add _ _ he]
        change z r + ((∑ i ∈ L, J.valAt t r i) + ((∑ i ∈ I,J.valAt t r i) + _)) = _
        rw [hL,hI,hus]
        dsimp only [c]
        ring
      rw [heq]
      exact J.valAt_ne htt r e
    exact htg x (mem_erase.mpr ⟨hxr,hxt⟩)
  · have hh : ∀ i ∈ J.hit x, t i = s i := by
      intro i hi
      apply same i
      intro h
      obtain ⟨ha,hb⟩ := J.mem_edges.mp h
      rcases J.mem_hit.mp hi with h|h
      · exact hxt (h ▸ ha)
      exact hxt (h ▸ hb)
    rw [J.score_congr z t s x hh]
    exact hsout x (mem_sdiff.mpr ⟨hx,hxt⟩)

end WAM.Controls
