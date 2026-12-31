import Conjectures.TriangleLogSaving.Lc03.Family

open Finset
namespace BoolLC
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {P N : Finset α} {C : Finset ι} {x y : ι → Finset α} {a b : α → ℝ} {c : ℝ}

open scoped Classical in
noncomputable def down (C : Finset ι) (P : Finset α) (x y : ι → Finset α) (n : α) :=
  P.filter fun p => ∀ i ∈ C, n ∈ y i → p ∈ x i

open scoped Classical in
noncomputable def up (C : Finset ι) (P : Finset α) (x y : ι → Finset α) (n : α) :=
  P.filter fun p => ∀ i ∈ C, p ∈ x i → n ∈ y i

omit [DecidableEq ι] in
theorem Fam.point (f : Fam P N C x y a b c)
    (W : ι → Prop) (h : ∃ i ∈ C, W i)
    (hm : ∀ i j k, W i → W j → x k = x i ∩ x j → y k = y i ∩ y j → W k) :
    ∃ i ∈ C, W i ∧ ∀ j ∈ C, W j → x i ⊆ x j ∧ y i ⊆ y j := by
  classical
  let D := C.filter W
  have ne : D.Nonempty := by
    obtain ⟨i,hi,hw⟩ := h
    exact ⟨i,mem_filter.mpr ⟨hi,hw⟩⟩
  obtain ⟨i,hi,hmin⟩ := frame (x := x) (y := y) D ne (by
    intro i hi j hj
    obtain ⟨si,wi⟩ := mem_filter.mp hi
    obtain ⟨sj,wj⟩ := mem_filter.mp hj
    obtain ⟨k,hk,hx,hy⟩ := f.hc i si j sj
    exact ⟨k,mem_filter.mpr ⟨hk,hm i j k wi wj hx hy⟩,hx,hy⟩)
  exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,
    fun j hj hw => hmin j (mem_filter.mpr ⟨hj,hw⟩)⟩

omit [DecidableEq α] [DecidableEq ι] in
private theorem atleast {X : Finset α} (ha : ∀ p ∈ X, 1 ≤ a p) :
    (X.card : ℝ) ≤ ∑ p ∈ X, a p := by
  simpa using (sum_le_sum ha : (∑ _p ∈ X, (1:ℝ)) ≤ ∑ p ∈ X, a p)

omit [DecidableEq ι] in
private theorem uniform_bit (f : Fam P N C x y a b c)
    (happ : ∀ p ∈ P, ∃ i ∈ C, p ∈ x i)
    (hsize : ∀ n ∈ N, (down C P x y n).card + (up C P x y n).card ≤ 1)
    (h0 : c = 0) : ∀ p ∈ P, a p = 1 := by
  classical
  intro p hp
  obtain ⟨i,hi,hip,hmin⟩ := f.point (fun i => p ∈ x i) (happ p hp)
    (fun _ _ _ ha hb hx _ => hx.symm ▸ mem_inter.mpr ⟨ha,hb⟩)
  have yi : y i = ∅ := by
    by_contra hne
    obtain ⟨n,hn⟩ := nonempty_iff_ne_empty.mpr hne
    have hu : p ∈ up C P x y n := mem_filter.mpr ⟨hp,fun j hj hpj => (hmin j hj hpj).2 hn⟩
    have hn' := f.hn i hi hn
    have z := hsize n hn'
    have zu := card_pos.mpr (show (up C P x y n).Nonempty from ⟨p,hu⟩)
    obtain ⟨j,hj,hjn,hmin'⟩ := f.point (fun j => n ∈ y j) ⟨i,hi,hn⟩
      (fun _ _ _ ha hb _ hy => hy.symm ▸ mem_inter.mpr ⟨ha,hb⟩)
    have xj : x j = ∅ := by
      by_contra hne'
      obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr hne'
      have hq' : q ∈ down C P x y n :=
        mem_filter.mpr ⟨f.hp j hj hq,fun k hk hkn => (hmin' k hk hkn).1 hq⟩
      have zd := card_pos.mpr (show (down C P x y n).Nonempty from ⟨q,hq'⟩)
      omega
    have zpos : 0 < (y j).card := card_pos.mpr ⟨n,hjn⟩
    have z' : (0:ℝ) < (y j).card := by exact_mod_cast zpos
    have hneg := atleast (X := y j) (fun n hn => f.hb n (f.hn j hj hn))
    have h := f.hw j hj
    rw [xj,sum_empty] at h
    rcases h with h|h <;> change _ = _ at h <;> linarith
  have hle : a p ≤ ∑ q ∈ x i, a q := single_le_sum
    (fun q hq => zero_le_one.trans (f.ha q (f.hp i hi hq))) hip
  have hh := f.hw i hi
  rw [yi,sum_empty] at hh
  exact (f.ha p hp).antisymm' (by rcases hh with h|h <;> change _ = _ at h <;> linarith)

omit [DecidableEq ι] in
private theorem zero_bit (f : Fam P N C x y a b c)
    (happ : ∀ p ∈ P, ∃ i ∈ C, p ∈ x i)
    (hsize : ∀ n ∈ N, (down C P x y n).card + (up C P x y n).card ≤ 1)
    (hc : c = 0 ∨ c = 1) (hd : N.card < P.card) : c = 0 := by
  classical
  rcases hc with h|h
  · exact h
  have hall : P ⊆ N.biUnion (up C P x y) := by
    intro p hp
    obtain ⟨i,hi,hip,hmin⟩ := f.point (fun i => p ∈ x i) (happ p hp)
      (fun _ _ _ ha hb hx _ => hx.symm ▸ mem_inter.mpr ⟨ha,hb⟩)
    obtain ⟨n,hn⟩ : (y i).Nonempty := by
      by_contra! hne
      have hle : a p ≤ ∑ q ∈ x i, a q := single_le_sum
        (fun q hq => zero_le_one.trans (f.ha q (f.hp i hi hq))) hip
      have hw := f.hw i hi
      rw [hne,sum_empty] at hw
      rcases hw with g|g <;> change _ = _ at g <;> linarith [f.ha p hp]
    exact mem_biUnion.mpr ⟨n,f.hn i hi hn,
      mem_filter.mpr ⟨hp,fun j hj hpj => (hmin j hj hpj).2 hn⟩⟩
  apply False.elim (hd.not_ge _)
  calc
    P.card ≤ _ := card_le_card hall
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _n ∈ N, 1 := sum_le_sum fun n hn => by specialize hsize n hn; omega
    _ = _ := by simp

omit [DecidableEq ι] in
theorem Fam.simple (f : Fam P N C x y a b c)
    (happ : ∀ p ∈ P, ∃ i ∈ C, p ∈ x i) (hann : ∀ n ∈ N, ∃ i ∈ C, n ∈ y i)
    (hsize : ∀ n ∈ N, (down C P x y n).card + (up C P x y n).card ≤ 1)
    (hc : c = 0 ∨ c = 1) (hd : N.card < P.card) :
    (∀ i ∈ C, (x i).card = (y i).card ∨ (x i).card = (y i).card + 1) ∧
    ∃ g : α → α, (∀ i ∈ C, ∀ t ∈ y i, g t ∈ x i) ∧ ∀ t ∈ N, g t ∈ P := by
  classical
  have h := zero_bit f happ hsize hc hd
  have eqp := uniform_bit f happ hsize h
  have hs (i) (hi : i ∈ C) : (∑ p ∈ x i, a p) = (x i).card := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun p hp => eqp p (f.hp i hi hp))]
    simp
  have neg (n) (hn : n ∈ N) : b n = 1 ∧ (down C P x y n).Nonempty := by
    obtain ⟨i,hi,hin,hmin⟩ := f.point (fun i => n ∈ y i) (hann n hn)
      (fun _ _ _ ha hb _ hy => hy.symm ▸ mem_inter.mpr ⟨ha,hb⟩)
    have hsub : x i ⊆ down C P x y n := fun p hp =>
      mem_filter.mpr ⟨f.hp i hi hp,fun j hj hnj => (hmin j hj hnj).1 hp⟩
    have hcard : (x i).card ≤ 1 := (card_le_card hsub).trans
      ((Nat.le_add_right _ _).trans (hsize n hn))
    have hcard' : ((x i).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hle : b n ≤ ∑ q ∈ y i, b q := single_le_sum
      (fun q hq => zero_le_one.trans (f.hb q (f.hn i hi hq))) hin
    have hh := f.hw i hi
    rw [hs i hi] at hh
    have hl : b n ≤ (x i).card := by
      rcases hh with hh|hh <;> change _ = _ at hh <;> linarith
    have ez := le_antisymm (hl.trans hcard') (f.hb n hn)
    have hpos : (0:ℝ) < (x i).card := by linarith
    exact ⟨ez, (card_pos.mp (by exact_mod_cast hpos : 0 < (x i).card)).mono hsub⟩
  constructor
  · intro i hi
    have hsy : (∑ n ∈ y i, b n) = (y i).card := by
      rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun n hn => (neg n (f.hn i hi hn)).1)]
      simp
    have hh := f.hw i hi
    rw [hs i hi,hsy,h,zero_add] at hh
    rcases hh with hh|hh
    · left
      change _ = _ at hh
      exact_mod_cast sub_eq_zero.mp hh
    · right
      change _ = _ at hh
      have hz : ((x i).card : ℝ) = (y i).card + 1 := by linarith
      exact_mod_cast hz
  · let g := fun n => if hn : n ∈ N then (neg n hn).2.choose else n
    have hg (n) (hn : n ∈ N) : g n ∈ down C P x y n := by
      dsimp only [g]
      rw [dite_eq_left hn]
      exact (neg n hn).2.choose_spec
    exact ⟨g,fun i hi n hn => (mem_filter.mp (hg n (f.hn i hi hn))).2 i hi hn,
      fun n hn => (mem_filter.mp (hg n hn)).1⟩
end BoolLC
