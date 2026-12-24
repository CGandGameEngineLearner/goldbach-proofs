import Conjectures.TriangleLogSaving.Kb06.Determinant

/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's JR06 (goldbach-proofs, 8be4850a7), in turn
based on JE02 and carl-joseph-lee's JE01. Apply the old triangle
lemma only to retained rows, then account separately for the nested pair. -/

namespace KB06
open Finset
open C28 (bundle bsize bdisj label paired reps Family)
open Puncture (equation independent)

-- Complete a small family using only parents. C28 supplies a triangle.
-- Enlarging any added child to its parent keeps the intersections and
-- the distinct labels, without introducing a replaced child.
lemma complete {A : Finset ℕ} {t : Fin 11} (h : Family A)
    (ha : ∀ i ∈ A, Eligible t i) :
    ∃ W, A ⊆ W ∧ Family W ∧ W.card = 3 ∧ ∀ i ∈ W, Eligible t i := by
  obtain ⟨W,hw,hf,h3⟩ := h.fill
  let f (i : ℕ) := if i ∈ A then i else label i
  have lab (i) : label (f i) = label i := by
    unfold f
    split
    · rfl
    · exact Nat.mod_mod ..
  have keep (i) : Eligible t (f i) := by
    unfold f
    split
    · next hi => exact ha i hi
    · have hl : label i < 28 := Nat.mod_lt i (by decide)
      exact ⟨parent hl,.inr (.inl hl)⟩
  have sub (i) : C28.R i ⊆ C28.R (f i) := by
    unfold f
    split
    · exact Subset.rfl
    · exact fun _ hx => C28.par hx
  have ne {i j} (hi : i ∈ W) (hj : j ∈ W) (eq : label (f i) = label (f j)) : i = j :=
    hf.sep hi hj (by simpa only [lab] using eq)
  refine ⟨W.image f,?_,⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun i hi => mem_image.mpr ⟨i,hw hi,by simp [f,hi]⟩
  · rintro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (mem_sdiff.mp (keep j).1).1
  · intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact fun hd => hf.hits _ ha _ hb (hd.mono (sub _) (sub _))
  · intro i hi j hj eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact congrArg f (ne ha hb eq)
  · rw [card_image_of_injOn (fun _ hi _ hj eq => ne hi hj (congrArg label eq)),h3]
  · intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact keep a

lemma bsub {i : ℕ} (hi : i ∈ K) (u) : bundle i u ⊆ I := by
  have hp : i % 28 ∈ I := in_I (parent (Nat.mod_lt i (by decide)))
  cases u <;> simp [bundle,insert_subset_iff,in_I hi,hp]

lemma bweight (t : Fin 11) {i u} (hu : u = true → 28 ≤ i) (l) :
    ∑ r ∈ bundle i u, (vec t r l : ℝ) = (bv t i u l : ℝ) := by
  cases u
  · simp [bundle,bv]
  · have := hu rfl
    have ne : i ≠ i % 28 := by omega
    simp [bundle,bv,ne]


noncomputable section
open scoped Classical
variable {d m : ℕ → ℝ} {e : ℕ}

def oldActive (e : ℕ) (d : ℕ → ℝ) := active e d ∩ K

-- Case 10 removes both nested rows. Their signed differences agree
-- whenever both are active, and the two coefficients are opposite.
def omitRows (t : Fin 11) : Finset ℕ :=
  if t = 10 then {28,175} else {skip t}

lemma omitInfo (t : Fin 11) :
    omitRows t ⊆ I ∧ Disjoint (omitRows t) K ∧ (omitRows t).card ≤ 2 := by
  exact (show ∀ u : Fin 11, omitRows u ⊆ I ∧ Disjoint (omitRows u) K ∧
    (omitRows u).card ≤ 2 by decide +kernel) t

lemma close_pair {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ni : i ∉ K) (nj : j ∉ K)
    (ne : i ≠ j) (hit : touch i j) : (i = 28 ∧ j = 175) ∨ (i = 175 ∧ j = 28) := by
  obtain ⟨u,_,rfl⟩ := (classify hi).resolve_left ni
  obtain ⟨v,_,rfl⟩ := (classify hj).resolve_left nj
  rcases apart u v ne with a|a|zero
  · exact .inl a
  · exact .inr a
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hit
  have hb : (rb (skip u) &&& rb (skip v)).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit (skipped u).1,bit (skipped v).1]
    exact ⟨hx,hy⟩
  simp [zero] at hb

lemma choose_skip (pairs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j) :
    ∃ t : Fin 11, (∀ i ∈ active e d, i ∉ omitRows t → i ∈ oldActive e d) ∧
      (∀ i ∈ oldActive e d, Eligible t i) ∧
      (t = 10 → 28 ∈ active e d ∧ 175 ∈ active e d) := by
  by_cases dual : 28 ∈ active e d ∧ 175 ∈ active e d
  · refine ⟨10,?_,fun i hi => ⟨(mem_inter.mp hi).2,.inr (.inr
      (pairs i (mem_inter.mp hi).1 175 dual.2))⟩,fun _ => dual⟩
    intro i hi hn
    refine mem_inter.mpr ⟨hi,?_⟩
    by_contra ni
    have ne : i ≠ 28 := fun h => hn (by simp [omitRows,h])
    rcases close_pair (act_in e d hi) (by decide : 28 ∈ I) ni (by decide) ne
      (pairs i hi 28 dual.1) with h|h
    · exact ne h.1
    exact hn (by simp [omitRows,h.1])
  by_cases hs : ∃ j ∈ active e d, j ∉ K
  · obtain ⟨j,hj,nj⟩ := hs
    obtain ⟨t,ht,eq⟩ := (classify (act_in e d hj)).resolve_left nj
    refine ⟨t,?_,fun i hi => ⟨(mem_inter.mp hi).2,.inr (.inr
      (pairs i (mem_inter.mp hi).1 _ (eq.symm ▸ hj)))⟩,fun h => (ht h).elim⟩
    intro i hi hn
    refine mem_inter.mpr ⟨hi,?_⟩
    by_contra ni
    have ne : i ≠ j := fun h => hn (by simp [omitRows,ht,eq,h])
    rcases close_pair (act_in e d hi) (act_in e d hj) ni nj ne (pairs i hi j hj) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact dual ⟨hi,hj⟩
    exact dual ⟨hj,hi⟩
  exact ⟨0,fun i hi _ => mem_inter.mpr ⟨hi,Classical.byContradiction fun hn => hs ⟨i,hi,hn⟩⟩,
    fun i hi => ⟨(mem_inter.mp hi).2,.inl rfl⟩,fun h => ((by decide : (0 : Fin 11) ≠ 10) h).elim⟩

lemma cancellation (t : Fin 11) (h : Scene e m d)
    (hd : t = 10 → 28 ∈ active e d ∧ 175 ∈ active e d) (l : Fin 4) :
    ∑ a ∈ omitRows t, (vec t a l : ℝ) * score d a = 0 := by
  by_cases ht : t = 10
  · subst t
    obtain ⟨ha,hb⟩ := hd rfl
    have tie : score d 28 = score d 175 := by
      have eq : (∑ x ∈ R 28, d x) = ∑ x ∈ R 175, d x := by
        apply sum_subset nested
        intro x hx hn
        by_contra hh
        have hl := h.incl (mem_filter.mpr ⟨inside _ hx,hh⟩)
        exact hn (((bind h (h.bal _ ha) (h.bal _ hb) hl).2 nested).resolve_left
          (not_not.mpr hx))
      rw [score,score,eq]
    simp [omitRows,opposing,tie]
  simp [omitRows,ht,silent t ht]

lemma from_omission (t : Fin 11) (d : ℕ → ℝ)
    (h : ∀ i ∈ I, i ∉ omitRows t → score d i = 0) : ∀ x ∈ D, d x = 0 := by
  by_cases ht : t = 10
  · subst t
    have a := annihilate 9 d 0
    rw [sum_eq_single_of_mem 28 (by decide : 28 ∈ I) (by
      intro j hj hn
      by_cases h175 : j = 175
      · subst j
        have z : vec 9 175 0 = 0 := silent 9 (by decide) 0
        rw [z,Int.cast_zero,zero_mul]
      rw [h j hj (by simp [omitRows,hn,h175]),mul_zero])] at a
    have z := (mul_eq_zero.mp a).resolve_left (by exact_mod_cast detect_small)
    apply from_except 9
    intro i hi hn
    change i ≠ 175 at hn
    by_cases hi' : i = 28
    · exact hi'.symm ▸ z
    exact h i hi (by simp [omitRows,hn,hi'])
  exact from_except t d (fun i hi hn => h i hi (by simp [omitRows,ht,hn]))

lemma tied (h : Scene e m d) {i : ℕ} (hk : i ∈ K) (hi : Half m (R i)) (hp : Half m (R (label i))) :
    score d (label i) = score d i := by
  have sub : R i ⊆ R (label i) := by
    rw [preserved hk, label, preserved (parent (Nat.mod_lt i (by decide)))]
    exact fun _ hx => C28.par hx
  have eq : (∑ x ∈ R i,d x) = ∑ x ∈ R (label i),d x := by
    apply sum_subset sub
    intro x hx hn
    by_contra hh
    have hl := h.incl (mem_filter.mpr ⟨inside _ hx,hh⟩)
    exact hn (((bind h hi hp hl).2 sub).resolve_left (not_not.mpr hx))
  rw [score,score,eq]

lemma bconst (h : Scene e m d) {i r} (hr : r ∈ bundle i (paired (oldActive e d) i)) :
    score d r = score d i := by
  unfold bundle at hr
  split at hr
  · next hp =>
    rcases mem_insert.mp hr with rfl|hh
    · rfl
    obtain ⟨hi,_,hl⟩ := of_decide_eq_true hp
    rw [mem_singleton.mp hh]
    obtain ⟨ha,hk⟩ := mem_inter.mp hi
    exact tied h hk (h.bal i ha) (h.bal _ (mem_inter.mp hl).1)
  · rw [mem_singleton.mp hr]

lemma bsum (t : Fin 11) (h : Scene e m d) (i l) :
    ∑ r ∈ bundle i (paired (oldActive e d) i), ((vec t r l : ℝ)*score d r) =
    (bv t i (paired (oldActive e d) i) l : ℝ)*score d i := by
  rw [← bweight t (fun hp => (of_decide_eq_true hp).2.1),sum_mul]
  exact sum_congr rfl fun r hr => by rw [bconst h hr]

lemma outside {U : Finset ℕ} (hU : U.card ≤ 8) (he : e ∈ I) :
    ∃ r ∈ I, r ∉ U ∧ ∀ j ∈ I, j ∉ U → j ≠ r → j ≠ e := by
  by_cases h : e ∈ U
  · have hs : ¬ I ⊆ U := by intro he;have := card_le_card he;rw [I,card_range] at this;omega
    obtain ⟨r,hr,hn⟩ := not_subset.mp hs
    exact ⟨r,hr,hn,fun _ _ hj _ he => hj (he.symm ▸ h)⟩
  exact ⟨e,he,h,fun _ _ _ hn => hn⟩


lemma recover_clique (ok : ∀ t, passes t) (he : e ∈ I) (h : Scene e m d)
    (pairs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j) :
    ∀ x ∈ D, d x = 0 := by
  obtain ⟨t,halt,hcand,dual⟩ := choose_skip pairs
  have old : oldActive e d ⊆ Puncture.I :=
    fun _ hi => (mem_sdiff.mp (mem_inter.mp hi).2).1
  have hits : ∀ i ∈ oldActive e d, ∀ j ∈ oldActive e d, C28.touch i j := by
    intro i hi j hj
    obtain ⟨ha,hi⟩ := mem_inter.mp hi
    obtain ⟨hb,hj⟩ := mem_inter.mp hj
    unfold C28.touch
    rw [← preserved hi,← preserved hj]
    exact pairs i ha j hb
  obtain ⟨W,hW,fam,h3,elig⟩ :=
    complete (C28.rep_fam old hits) (fun i hi => hcand i (mem_filter.mp hi).1)
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,eq⟩ := fam.triangle h3
  let b := paired (oldActive e d)
  let X := bundle i (b i)
  let Y := bundle j (b j)
  let Z := bundle k (b k)
  let U := X ∪ Y ∪ Z
  have sub : U ⊆ I := union_subset (union_subset (bsub (elig _ hi).1 _) (bsub (elig _ hj).1 _))
    (bsub (elig _ hk).1 _)
  have cov : oldActive e d ⊆ U := by
    intro r hr
    obtain ⟨v,hv,ha⟩ := C28.cover hr
    have hv' := hW hv
    rw [eq] at hv'
    simp only [mem_insert,mem_singleton] at hv'
    rcases hv' with rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ ha)
    · exact mem_union_left _ (mem_union_right _ ha)
    · exact mem_union_right _ ha
  have size : U.card ≤ 6 := by
    exact (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
      (add_le_add (bsize ..) (bsize ..))) (bsize ..))
  have kept {i : ℕ} (hi : i ∈ K) (u) : bundle i u ⊆ K := by
    have hp : i % 28 ∈ K := parent (Nat.mod_lt _ (by decide))
    cases u <;> simp [bundle,insert_subset_iff,hi,hp]
  have subK : U ⊆ K := union_subset (union_subset (kept (elig _ hi).1 _)
    (kept (elig _ hj).1 _)) (kept (elig _ hk).1 _)
  obtain ⟨osub,odis,ocard⟩ := omitInfo t
  have size' : (omitRows t ∪ U).card ≤ 8 :=
    (card_union_le _ _).trans (Nat.add_le_add ocard size)
  obtain ⟨r,hr,hr',only⟩ := outside size' he
  obtain ⟨nr,out⟩ := not_or.mp (mt mem_union.mpr hr')
  have hne : r ≠ skip t := by
    intro hh
    apply nr
    rw [hh]
    by_cases ht : t = 10
    · subst t
      decide +kernel
    simp [omitRows,ht]
  have off (a) (ha : a ∈ I) (hu : a ∉ U) (hn : a ≠ r)
      (hs : a ∉ omitRows t) : score d a = 0 := by
    have he' := only a ha (by simp [hs,hu]) hn
    exact by_contra fun hz => hu (cov (halt a (mem_filter.mpr
      ⟨mem_erase.mpr ⟨he',ha⟩,hz⟩) hs))
  have hb (j) (ht : b j = true) : 28 ≤ j := (of_decide_eq_true ht).2.1
  have rk := nonsing t (ok t) (elig _ hi) (elig _ hj) (elig _ hk) ij jk
    (fam.hits _ hi _ hj) (fam.hits _ hi _ hk) (fam.hits _ hj _ hk) (hb i) (hb j) (hb k)
    hr hne out
  have zero : equation (bv t i (b i)) (bv t j (b j)) (bv t k (b k)) (vec t r)
      (score d i) (score d j) (score d k) (score d r) := by
    intro l
    have ht : ∑ a ∈ insert r U, (vec t a l : ℝ)*score d a = 0 := by
      have ds : Disjoint (omitRows t) (insert r U) := by
        refine disjoint_left.mpr fun x hx hxi => ?_
        rcases mem_insert.mp hxi with rfl|xu
        · exact nr hx
        exact disjoint_left.mp odis hx (subK xu)
      have allsum : ∑ a ∈ omitRows t ∪ insert r U, (vec t a l : ℝ)*score d a = 0 := by
        rw [sum_subset (union_subset osub (insert_subset hr sub)) (by
          intro a ha hn
          simp only [mem_union,mem_insert,not_or] at hn
          rw [off a ha hn.2.2 hn.2.1 hn.1,mul_zero])]
        exact annihilate t d l
      rw [sum_union ds,cancellation t h dual l,zero_add] at allsum
      exact allsum
    have xy : Disjoint X Y := bdisj ij _ _
    have yz : Disjoint (X ∪ Y) Z := disjoint_union_left.mpr
      ⟨bdisj (ij.trans jk) _ _,bdisj jk _ _⟩
    rw [sum_insert out,sum_union yz,sum_union xy] at ht
    unfold X Y Z b at ht
    rw [bsum t h,bsum t h,bsum t h] at ht
    rw [add_comm]
    exact ht
  obtain ⟨a1,a2,a3,a4⟩ := independent rk zero
  apply from_omission t
  intro a ha hs
  by_cases hq : a ∈ U
  · rcases mem_union.mp hq with hu|hu
    · rcases mem_union.mp hu with hf|hf
      · exact (bconst h hf).trans a1
      · exact (bconst h hf).trans a2
    · exact (bconst h hu).trans a3
  rcases eq_or_ne a r with rfl|ne
  · exact a4
  exact off a ha hq ne hs
end

end KB06
