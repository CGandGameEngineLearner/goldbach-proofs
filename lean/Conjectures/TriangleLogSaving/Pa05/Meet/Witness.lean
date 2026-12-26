import Conjectures.TriangleLogSaving.Pa05.Meet.WitnessRay

/- SPDX-License-Identifier: Apache-2.0
   Two individual collision directions on the same three-row support
   agree projectively exactly when a common pair of positive signals
   realizes that support without changing either added reading. -/
namespace CollisionSpan
open XFour Finset
open scoped Classical
namespace Wit

lemma core_obs {k n : ℕ} (ck : criterion k) (hn : n ∈ core) :
    ∃ x y, pos x ∧ pos y ∧ equalOn M x y ∧ obs x y = vector k n := by
  obtain ⟨bound,data,_⟩ := ck.2.2.2.1 n (mem_union_left _ hn)
  obtain ⟨⟨hi,hj,hq,sub⟩,_⟩ := checked n bound
  obtain ⟨m,pos,a,b,c⟩ := midpoint _ _ _ hi hj hq
  obtain ⟨d,hd⟩ := realize_readings data
  have h : dir M (fun i => sc d (r i.val)) := by
    refine realize_difference pos ?_
    intro U hu
    obtain ⟨i,it,rfl⟩ := mem_image.mp hu
    by_cases old : i ∈ S n
    · right
      have ht := sub old
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
    · exact Or.inl (by rw [hd i it,ite_eq_right old])
  obtain ⟨x,y,hx,hy,same,eq⟩ := h
  refine ⟨x,y,hx,hy,same,eq.symm.trans ?_⟩
  funext i
  exact hd _ (mem_range.mpr i.isLt)

lemma common_witness {k l n : ℕ} (ck : criterion k) (cl : criterion l)
    (hn : n ∈ core) (dep : ¬ independentAt k l n) : sharedThree k l := by
  obtain ⟨x,y,hx,hy,same,eq⟩ := core_obs ck hn
  have a := (ck.2.2.2.1 n (mem_union_left _ hn)).2.1
  have sk : sc x (fix k) = sc y (fix k) := quiet_extra ck hn eq
  have d (i : ℕ) (hi : i ∈ I) :
      sc (x-y) (r i) = if i ∈ S n then (valAt k n i:ℝ) else 0 := by
    rw [difference]
    exact congrFun eq ⟨i,mem_range.mp hi⟩
  have sl := quiet_if_prop cl hn d (same_ray ck cl hn dep)
  rw [Up.sc_sub,sub_eq_zero] at sl
  have support := old_eq_support a (show (1:ℝ) ≠ 0 from one_ne_zero)
    (by rw [one_smul];exact eq : obs x y = (1:ℝ) • vector k n)
  refine ⟨(S n).image r,mem_powersetCard.mpr ⟨image_mono r a.1,
    (card_image a.1).trans (core_info n hn).2⟩,x,y,hx,hy,?_,?_,?_⟩
  · have hi : coord n 0 ∈ changed x y := support.symm ▸ labels.1
    intro he
    exact (mem_filter.mp hi).2 (by
      unfold sc
      exact sum_congr rfl fun i ht => by rw [he i ht])
  · intro U hu
    simp only [mem_insert] at hu
    rcases hu with rfl|rfl|hu
    · rw [sk]
    · rw [sl]
    · exact same U hu
  · rw [←support]
    ext U
    simp only [mem_filter,mem_insert]
    constructor
    · rintro ⟨h,ne⟩
      rcases h with rfl|rfl|old
      · exact (ne sk).elim
      · exact (ne sl).elim
      obtain ⟨i,hi,rfl⟩ := mem_image.mp old
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,ne⟩)
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hi,nz⟩ := mem_filter.mp hi
      exact ⟨Or.inr (Or.inr (mem_image_of_mem _ hi)),nz⟩

lemma identify_support {k n : ℕ} {a : ℝ} {x y : ℕ → ℝ}
    (ck : criterion k) (hk : k ∈ range 42) (hn : n ∈ lit k)
    (ne : ¬ ∀ i ∈ D, x i = y i)
    (hsize : (changed x y).card = 3) (eq : obs x y = a • seed (S n) (valAt k n)) :
    n ∈ core ∧ a ≠ 0 ∧ changed x y = S n := by
  have nz : a ≠ 0 := by
    intro h
    exact obs_nz ne (eq.trans (by rw [h,zero_smul]))
  have h := old_eq_support (ck.2.2.2.1 n hn).2.1 nz eq
  refine ⟨?_,nz,h⟩
  rw [lit,mem_union] at hn
  rcases hn with hc|ho
  · exact hc
  rw [h,pair_info k hk n ho] at hsize
  contradiction

end Wit

open Wit in
theorem witness_iff (checks : ∀ k ∈ range 42, criterion k) (k l : ℕ)
    (hk : k ∈ range 42) (hl : l ∈ range 42) (ok : GoodRepairs) :
    (∃ n ∈ core, ¬ independentAt k l n) ↔ sharedThree k l := by
  have ck := checks k hk
  have cl := checks l hl
  constructor
  · rintro ⟨n,hn,dep⟩
    exact common_witness ck cl hn dep
  · rintro ⟨F,hF,x,y,hx,hy,ne,same,eq⟩
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hF
    have cov : M ⊆ insert (fix k) (insert (fix l) M) :=
      (subset_insert _ _).trans (subset_insert _ _)
    have hsize : (changed x y).card = 3 := by
      rw [← Wit.card_image (show changed x y ⊆ I from filter_subset ..),
          old_image cov sub eq,card]
    have a : equalOn (insert (fix k) M) x y :=
      fun U hu => same _ ((insert_subset_insert (fix k) (subset_insert (fix l) M)) hu)
    have b : equalOn (insert (fix l) M) x y :=
      fun U hu => same _ (mem_insert_of_mem hu)
    obtain ⟨n,hn,c,ec⟩ := upper_direction k (mem_range.mp hk) ck (ok k hk).1
      (ok k hk).2 (read_fix ck) x y hx hy a ne
    obtain ⟨j,hj,g,eg⟩ := upper_direction l (mem_range.mp hl) cl (ok l hl).1
      (ok l hl).2 (read_fix cl) x y hx hy b ne
    obtain ⟨hcore,nz,u⟩ := identify_support ck hk hn ne hsize ec
    obtain ⟨_,_,v'⟩ := identify_support cl hl hj ne hsize eg
    have nj : n = j := TableSize.injective
      (mem_range.mpr (ck.2.2.2.1 n hn).1) (mem_range.mpr (cl.2.2.2.1 j hj).1) (u.symm.trans v')
    subst j
    exact ⟨n,hcore,proportional_eq nz (ck.2.2.2.1 n hn).2.1.1 (ec.symm.trans eg)⟩

end CollisionSpan
