import Mathlib

namespace LC1381
open scoped symmDiff
private abbrev R := Fin 12
private abbrev B := ZMod 2
private abbrev Mat (m : ℕ) := R → Fin m → B

private def supp {m : ℕ} (F : Mat m) (S : Finset R) :=
  Finset.univ.filter fun j => (∑ i ∈ S, F i j) ≠ 0

private theorem goodLower {m : ℕ} (F : Mat m)
    (h : ∀ S : Finset R, S.Nonempty → 3 ≤ (supp F S).card) : 17 ≤ m := by
  classical
  let enc : (Finset R × Option (Fin m)) → Fin m → B :=
    fun a j => (∑ i ∈ a.1, F i j) + if a.2 = some j then 1 else 0
  have he : Function.Injective enc := by
    rintro ⟨s,a⟩ ⟨t,b⟩ e
    have hst : s = t := by
      by_contra hn
      have h3 := h (s ∆ t) (Finset.symmDiff_nonempty.mpr hn)
      let miss : Option (Fin m) → Finset (Fin m)
        | none => ∅
        | some j => {j}
      have hm (o : Option (Fin m)) : (miss o).card ≤ 1 := by cases o <;> simp [miss]
      have sub : supp F (s ∆ t) ⊆ miss a ∪ miss b := by
        intro j hj
        by_contra hm'
        have ha : a ≠ some j := fun he => hm' (by simp [he,miss])
        have hb : b ≠ some j := fun he => hm' (by simp [he,miss])
        have q := congrFun e j
        simp only [enc,ha,hb,ite_false,add_zero] at q
        apply (Finset.mem_filter.mp hj).2
        have eq : ∑ i ∈ s ∆ t, F i j = (∑ i ∈ s, F i j) - ∑ i ∈ t, F i j := by
          have aux (u : Finset R) : ∑ i ∈ u, F i j = ∑ i : R, if i ∈ u then F i j else 0 := by
            rw [←Finset.sum_filter]
            simp
          rw [aux (s ∆ t), aux s, aux t, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have neg (u : B) : -u = u := (by decide : ∀ x : ZMod 2, -x = x) u
          by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
            simp [Finset.mem_symmDiff, hs, ht, neg]
        exact eq.trans (sub_eq_zero.mpr q)
      have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      have ca := hm a
      have cb := hm b
      omega
    subst t
    suffices ab : ∀ j, a = some j ↔ b = some j by
      cases a <;> cases b <;> simp_all
    intro j
    have q := congrFun e j
    dsimp only [enc] at q
    have hh := add_left_cancel q
    by_cases ha : a = some j <;> by_cases hb : b = some j <;> simp_all
  have n := Fintype.card_le_of_injective enc he
  simp only [Fintype.card_prod, Fintype.card_option,Fintype.card_finset,
    Fintype.card_fin,Fintype.card_fun,ZMod.card, R,B] at n
  by_contra! hle
  interval_cases m <;> norm_num at n

private theorem goodUpper (m : ℕ) (hm : 17 ≤ m) :
    ∃ F : Mat m, ∀ S : Finset R, S.Nonempty → 3 ≤ (supp F S).card := by
  classical
  let P : R → Finset (Fin 5) := ![{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},
    {1,4},{2,3},{2,4},{3,4},{0,1,2},{0,1,3}]
  have h1 : ∀ i, 2 ≤ (P i).card := by unfold P; decide
  have h2 : ∀ i j, i ≠ j → P i ≠ P j := by unfold P; decide
  let left (i : R) : Fin m := ⟨i.val,by have := i.isLt; omega⟩
  let right (j : Fin 5) : Fin m := ⟨12+j.val, by omega⟩
  have il : Function.Injective left := fun _ _ h => Fin.ext (congrArg (@Fin.val m) h)
  have ir : Function.Injective right := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have neq (i j) : left i ≠ right j := by
    intro h
    have e : i.val = 12 + j.val := congrArg Fin.val h
    have hi : i.val < 12 := i.isLt
    omega
  let F : Mat m := fun i j =>
    if left i = j then 1 else if j ∈ (P i).image right then 1 else 0
  have fl (i j) : F i (left j) = if i=j then 1 else 0 := by
    have n : left j ∉ (P i).image right := by
      intro h
      obtain ⟨k,_,e⟩ := Finset.mem_image.mp h
      exact neq j k e.symm
    simp only [F,il.eq_iff,n,↓reduceIte]
  have fr (i j) : F i (right j) = if j ∈ P i then 1 else 0 := by
    simp [F,neq,ir.eq_iff]
  refine ⟨F,fun S hS => ?_⟩
  have sub : S.image left ⊆ supp F S := by
    rintro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    simp [supp,fl,hi]
  have hcount (T : Finset (Fin 5)) (h : ∀ j ∈ T, ∑ i ∈ S, F i (right j) ≠ 0) :
      S.card + T.card ≤ (supp F S).card := by
    have sr : T.image right ⊆ supp F S := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i hi⟩
    have dis : Disjoint (S.image left) (T.image right) := by
      refine Finset.disjoint_left.mpr fun j hj hk => ?_
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨k,_,e⟩ := Finset.mem_image.mp hk
      exact neq i k e.symm
    have c := Finset.card_le_card (Finset.union_subset sub sr)
    rwa [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ il,
      Finset.card_image_of_injective _ ir] at c
  by_cases h : 3 ≤ S.card
  · exact h.trans (by simpa [Finset.card_image_of_injective _ il] using Finset.card_le_card sub)
  have hp := hS.card_pos
  rcases (by omega : S.card = 1 ∨ S.card = 2) with h|h
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    have c := hcount (P i) (fun j hj => by rw [Finset.sum_singleton,fr,ite_eq_left hj]; exact one_ne_zero)
    rw [Finset.card_singleton] at c
    have := h1 i
    omega
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨k,hk⟩ := Finset.symmDiff_nonempty.mpr (h2 i j hij)
    have c := hcount {k} (by
      intro l hl
      obtain rfl : l = k := Finset.mem_singleton.mp hl
      rw [Finset.sum_insert (by simp [hij] : i ∉ ({j} : Finset R)),Finset.sum_singleton]
      rcases Finset.mem_symmDiff.mp hk with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [fr,h₁,h₂])
    simp [hij] at c
    exact c
private def cols {m : ℕ} (S T : R → Finset ℕ) (U : Fin m → Finset ℕ) : Mat m :=
  fun i j => ((S i ∩ U j).card : B) - ((T i ∩ U j).card : B)

private theorem realize {m : ℕ} (S T : R → Finset ℕ)
    (hd : ∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j))
    (hne : ∀ i, S i ≠ T i) (F : Mat m) :
    ∃ U : Fin m → Finset ℕ, cols S T U = F := by
  have ex (i) : ∃ x, x ∈ S i ∆ T i := Finset.symmDiff_nonempty.mpr (hne i)
  choose r hr using ex
  have hr' (i) : r i ∈ S i ∪ T i := Finset.symmDiff_subset_union (hr i)
  let U : Fin m → Finset ℕ := fun j => (Finset.univ.filter fun i => F i j = 1).image r
  refine ⟨U,?_⟩
  funext i j
  have card (L : Finset ℕ) (hL : L ⊆ S i ∪ T i) :
      (L ∩ U j).card = if F i j = 1 ∧ r i ∈ L then 1 else 0 := by
    have e : L ∩ U j = if F i j = 1 ∧ r i ∈ L then {r i} else ∅ := by
      ext x
      rw [Finset.mem_inter]
      constructor
      · rintro ⟨hx,hx'⟩
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx'
        obtain rfl : k = i := by_contra fun ne =>
          Finset.disjoint_left.mp (hd k i ne) (hr' k) (hL hx)
        rw [ite_eq_left (And.intro (Finset.mem_filter.mp hk).2 hx)]
        exact Finset.mem_singleton_self _
      · split
        · next h =>
          intro hx
          obtain rfl := Finset.mem_singleton.mp hx
          exact ⟨h.2,Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩,rfl⟩⟩
        · simp
    rw [e]
    split <;> simp
  unfold cols
  rw [card _ Finset.subset_union_left, card _ Finset.subset_union_right]
  have casesB : F i j = 0 ∨ F i j = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) _
  rcases casesB with e|e
  · simp [e]
  rcases Finset.mem_symmDiff.mp (hr i) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    simp [e,h₁,h₂]

private def tbl (S T : R → Finset ℕ) (b : Finset R) :=
  Finset.univ.biUnion fun i => if i ∈ b then S i else T i

private theorem relate {m : ℕ} (S T : R → Finset ℕ)
    (hd : ∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j))
    (U : Fin m → Finset ℕ) (b : Finset R) :
    (Finset.univ.filter fun j => (tbl S T Finset.univ ∩ U j).card % 2 ≠
      (tbl S T b ∩ U j).card % 2) = supp (cols S T U) bᶜ := by
  ext j
  have eq (u : Finset R) : ((tbl S T u ∩ U j).card : B) =
      ∑ i : R, (((if i ∈ u then S i else T i) ∩ U j).card : B) := by
    unfold tbl
    rw [Finset.biUnion_inter,Finset.card_biUnion,Nat.cast_sum]
    intro i _ k _ hik
    apply (hd i k hik).mono
    · exact Finset.inter_subset_left.trans (by split; exact Finset.subset_union_left; exact Finset.subset_union_right)
    · exact Finset.inter_subset_left.trans (by split; exact Finset.subset_union_left; exact Finset.subset_union_right)
  have diff : ((tbl S T Finset.univ ∩ U j).card : B) - ((tbl S T b ∩ U j).card:B) =
      ∑ i ∈ bᶜ, cols S T U i j := by
    have co : bᶜ = Finset.univ.filter (fun i => i ∉ b) := by ext; simp
    rw [eq,eq,←Finset.sum_sub_distrib,co,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ b <;> simp [h,cols]
  simp only [supp,Finset.mem_filter, Finset.mem_univ,true_and, ne_eq,
    ← ZMod.natCast_eq_natCast_iff', ←diff,sub_eq_zero]
end LC1381

namespace LC1381
private theorem tab {r : ℕ} (A : Finset ℕ) (M : Finset ℕ → ℤ)
    (h0 : M ∅ = 0)
    (hadd : ∀ S T, S ⊆ A → T ⊆ A → Disjoint S T → M (S ∪ T) = M S + M T)
    (S T : Fin r → Finset ℕ)
    (hv : ∀ i, S i ⊆ A ∧ T i ⊆ A ∧ M (S i) = 0 ∧ M (T i) = -10)
    (hd : ∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j))
    (I b : Finset (Fin r)) :
    0 ≤ M ((Finset.univ.biUnion fun i => if i ∈ b then S i else T i) ∩
      I.biUnion (fun i => S i ∪ T i)) ↔ I ⊆ b := by
  let Y := fun i => if i ∈ b then S i else T i
  have sy (i) : Y i ⊆ S i ∪ T i := by
    unfold Y
    split
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have ya (I : Finset (Fin r)) : I.biUnion Y ⊆ A := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.union_subset (hv i).1 (hv i).2.1) (sy i hi)
  have eq : (Finset.univ.biUnion Y ∩ I.biUnion (fun i => S i ∪ T i)) = I.biUnion Y := by
    ext x
    constructor
    · intro hx
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h₁
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp h₂
      have e : i = j := by_contra fun ne => Finset.disjoint_left.mp (hd i j ne) (sy i hi) hxj
      exact Finset.mem_biUnion.mpr ⟨i,e.symm ▸ hj,hi⟩
    · intro hx
      obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hxi⟩,
        Finset.mem_biUnion.mpr ⟨i,hi,sy i hxi⟩⟩
  rw [eq]
  suffices aux : ∀ L : Finset (Fin r), M (L.biUnion Y) ≤ 0 ∧
      (0 ≤ M (L.biUnion Y) ↔ L ⊆ b) from (aux I).2
  intro L
  induction L using Finset.induction_on with
  | empty => simp [h0]
  | @insert i L hi ih =>
    have dy : Disjoint (Y i) (L.biUnion Y) := by
      refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hx'
      exact Finset.disjoint_left.mp (hd i j (by rintro rfl; contradiction)) (sy i hx) (sy j hxj)
    have hsub := (sy i).trans (Finset.union_subset (hv i).1 (hv i).2.1)
    rw [Finset.biUnion_insert, hadd _ _ hsub (ya L) dy, Finset.insert_subset_iff]
    by_cases hb : i ∈ b
    · have hm : M (Y i) = 0 := by simpa [Y,hb] using (hv i).2.2.1
      simp only [hm,zero_add,hb,true_and]
      exact ih
    · have hm : M (Y i) = -10 := by simpa [Y,hb] using (hv i).2.2.2
      simp only [hm, hb, false_and, iff_false]
      omega

private theorem colDisjoint (N k : ℕ)
    (A : Finset ℕ) (ha : ∀ i ∈ A, i < k)
    (S T : Finset ℕ) (hs : S ⊆ A) (ht : T ⊆ A) (hd : Disjoint S T) :
    let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
    Disjoint (S.biUnion col) (T.biUnion col) := by
  intro col
  refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
  obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp h₁
  obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp h₂
  obtain ⟨a,_,ha'⟩ := Finset.mem_image.mp hxi
  obtain ⟨b,_,hb'⟩ := Finset.mem_image.mp hxj
  have he : (i + k*a) % k = (j + k*b) % k := congrArg (· % k) (by omega)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha i (hs hi)),
    Nat.mod_eq_of_lt (ha j (ht hj))] at he
  exact Finset.disjoint_left.mp hd hi (he.symm ▸ hj)

private theorem addCount (col : ℕ → Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (S T : Finset ℕ) (hd : Disjoint (S.biUnion col) (T.biUnion col)) :
    (((S ∪ T).biUnion col).filter p).card =
      ((S.biUnion col).filter p).card + ((T.biUnion col).filter p).card := by
  rw [Finset.union_biUnion, Finset.filter_union, Finset.card_union_of_disjoint]
  exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
end LC1381

open LC1381
set_option maxHeartbeats 1200000 in
theorem Conjectures.TriangleLogSaving.Lc05 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
let H := fun S : Finset ℕ => ((rows S).filter fun x => x.minFac^5 ≤ N^2).card
let M := fun S : Finset ℕ => 30*(H S : ℤ) + 10*(G S : ℤ) - 27*(S.card : ℤ)
let valid := fun (r : ℕ) (S T : Fin r → Finset ℕ) =>
  (∀ i, S i ⊆ A ∧ T i ⊆ A ∧ same (S i) (T i) ∧
    (S i).card = 420 ∧ H (S i) = 101 ∧ H (T i) = 101 ∧
    M (S i) = 0 ∧ M (T i) = -10) ∧
  (∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j))
∀ S T : Fin 12 → Finset ℕ, valid 12 S T →
let table := fun b : Finset (Fin 12) => Finset.univ.biUnion fun i => if i ∈ b then S i else T i
∀ m : ℕ, (∃ U : Fin m → Finset ℕ, ∀ b c : Finset (Fin 12),
  0 ≤ M (table b) → M (table c) < 0 →
    3 ≤ (Finset.univ.filter fun i => (table b ∩ U i).card % 2 ≠ (table c ∩ U i).card % 2).card) ↔ 17 ≤ m) := by
  intro N k col A rows same G H M valid S T hv table m
  have add (U V : Finset ℕ) (hu : U ⊆ A) (hv : V ⊆ A) (hd : Disjoint U V) :
      M (U ∪ V) = M U + M V := by
    have he : Disjoint (rows U) (rows V) := LC1381.colDisjoint N k A
      (fun _ hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1) U V hu hv hd
    have hg : G (U ∪ V) = G U + G V := LC1381.addCount col Nat.Prime U V he
    have hh : H (U ∪ V) = H U + H V := LC1381.addCount col
      (fun x => x.minFac^5 ≤ N^2) U V he
    dsimp only [M]
    rw [hg,hh,Finset.card_union_of_disjoint hd]
    push_cast
    ring
  have hst (i) : S i ⊆ A ∧ T i ⊆ A ∧ M (S i) = 0 ∧ M (T i) = -10 := by
    obtain ⟨hs,ht,_,_,_,_,h₁,h₂⟩ := hv.1 i
    exact ⟨hs,ht,h₁,h₂⟩

  have pass (b) : 0 ≤ M (table b) ↔ b = Finset.univ := by
    have e := LC1381.tab A M (by simp [M,G,H,rows]) add S T hst hv.2 Finset.univ b
    have sub : table b ⊆ Finset.univ.biUnion (fun i => S i ∪ T i) := by
      intro x hx
      obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
      refine Finset.mem_biUnion.mpr ⟨i,hi,?_⟩
      split at hxi
      · exact Finset.mem_union_left _ hxi
      · exact Finset.mem_union_right _ hxi
    change 0 ≤ M (table b ∩ _) ↔ _ at e
    rw [Finset.inter_eq_left.mpr sub,Finset.univ_subset_iff] at e
    exact e
  have neg (b) : M (table b) < 0 ↔ b ≠ Finset.univ := by rw [←not_le,pass]
  constructor
  · rintro ⟨U,hu⟩
    apply goodLower (cols S T U)
    intro D hD
    have hd : Dᶜ ≠ Finset.univ := by simpa using hD.ne_empty
    have e := hu Finset.univ Dᶜ ((pass _).mpr rfl) ((neg _).mpr hd)
    change 3 ≤ (Finset.univ.filter fun j => (tbl S T Finset.univ ∩ U j).card % 2 ≠
      (tbl S T Dᶜ ∩ U j).card % 2).card at e
    rwa [relate S T hv.2 U,compl_compl] at e
  · intro h
    obtain ⟨F,hF⟩ := goodUpper m h
    have hn (i) : S i ≠ T i := by
      intro eq
      obtain ⟨_,_,ha,hb⟩ := hst i
      rw [eq,hb] at ha
      omega
    obtain ⟨U,hu⟩ := realize S T hv.2 hn F
    refine ⟨U,fun b c hb hc => ?_⟩
    obtain rfl := (pass b).mp hb
    have ne := (neg c).mp hc
    have cn : cᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using ne)
    change 3 ≤ (Finset.univ.filter fun j => (tbl S T Finset.univ ∩ U j).card % 2 ≠
      (tbl S T c ∩ U j).card % 2).card
    rw [relate S T hv.2 U,hu]
    exact hF _ cn
