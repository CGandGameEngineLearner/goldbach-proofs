import Mathlib

namespace LC1367

private theorem lower {r l : ℕ} (a : Finset (Fin l) → ℝ)
    (X Y : Finset (Fin r) → Finset (Fin l))
    (hs : ∀ I b, (∑ U ∈ (X I ∩ Y b).powerset, a U) = if I ⊆ b then 1 else 0) :
    2 ^ r ≤ (Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card + 1 := by
  let T := Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0
  let S := insert ∅ T
  let U : Matrix (Finset (Fin r)) S ℝ := Matrix.of fun I t => if t.val ⊆ X I then a t.val else 0
  let V : Matrix S (Finset (Fin r)) ℝ := Matrix.of fun t b => if t.val ⊆ Y b then 1 else 0
  have eq (I b) : (U * V) I b = if I ⊆ b then 1 else 0 := by
    let g (t : Finset (Fin l)) := if t ⊆ X I ∩ Y b then a t else 0
    rw [Matrix.mul_apply, ← hs]
    calc
      ∑ t : S, U I t * V t b = ∑ t ∈ S, g t := by
        rw [← Finset.sum_attach S g]
        change (∑ t : S, U I t * V t b) = ∑ t : S, g t.val
        apply Finset.sum_congr rfl
        intro t _
        simp only [U,V,Matrix.of_apply,g,Finset.subset_inter_iff]
        by_cases h : t.val ⊆ X I <;> by_cases h' : t.val ⊆ Y b <;> simp [h,h']
      _ = ∑ t ∈ Finset.univ, g t := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ ht
        have h : a t = 0 := by
          by_contra h
          exact ht (Finset.mem_insert.mpr (or_iff_not_imp_left.mpr
            (fun h' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h',h⟩)))
        simp [g,h]
      _ = ∑ t ∈ (X I ∩ Y b).powerset, g t := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
        exact ite_eq_right (mt Finset.mem_powerset.mpr ht)
      _ = _ := Finset.sum_congr rfl fun t ht => ite_eq_left (Finset.mem_powerset.mp ht)
  have hi : LinearIndependent ℝ (U * V).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc I
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      have e := congrFun hc I
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, eq,
        Pi.zero_apply] at e
      rw [Finset.sum_eq_single I] at e
      · simpa using e
      · intro J _ hj
        by_cases hji : J ⊆ I
        · rw [ih J ⟨hji,fun h => hj (Finset.Subset.antisymm hji h)⟩,zero_mul]
        · simp [hji]
      · simp
  have hr := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  rw [hi.rank_matrix, Fintype.card_coe, Fintype.card_finset, Fintype.card_fin] at hr
  exact hr.trans (Finset.card_insert_le _ _)

private theorem upper (r : ℕ) :
    ∃ (l : ℕ) (a : Finset (Fin l) → ℝ) (X Y : Finset (Fin r) → Finset (Fin l)),
      let f := fun T : Finset (Fin l) => ∑ U ∈ T.powerset, a U
      (∀ T, f T = 0 ∨ f T = 1) ∧
      (∀ I b, f (X I ∩ Y b) = if I ⊆ b then 1 else 0) ∧
      (Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ 2^r - 1 := by
  let a : Finset (Fin r) → ℝ := fun U => (-1:ℝ)^U.card
  have aux (T : Finset (Fin r)) : (∑ U ∈ T.powerset, a U) = if T = ∅ then 1 else 0 := by
    have h := congrArg (Int.castRingHom ℝ) (Finset.sum_powerset_neg_one_pow_card (x:=T))
    simpa [a,apply_ite] using h
  refine ⟨r,a,id,fun b => bᶜ,fun T => ?_, ?_, ?_⟩
  · simp only [aux]
    split <;> simp
  · intro I b
    simp only [aux]
    have e : I ∩ bᶜ = ∅ ↔ I ⊆ b := Finset.disjoint_iff_inter_eq_empty.symm.trans
      disjoint_compl_right_iff
    simp only [id_eq,e]
  · have h : (Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0) ⊆ Finset.univ.erase ∅ :=
      fun U hu => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.1, Finset.mem_univ _⟩
    refine (Finset.card_le_card h).trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp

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
end LC1367

set_option maxHeartbeats 1200000 in
theorem Conjectures.TriangleLogSaving.Lc04 : (open scoped Classical in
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
let R := fun I : Finset (Fin 12) => I.biUnion fun i => S i ∪ T i
let fits := fun (full : Bool) (s : ℕ) =>
  ∃ (l : ℕ) (a : Finset (Fin l) → ℝ) (X : Finset (Fin 12) → Finset (Fin l)) (Y : Finset (Fin 12) → Finset (Fin l)),
    let f := fun T : Finset (Fin l) => ∑ U ∈ T.powerset, a U
    (full = true → ∀ T, f T = 0 ∨ f T = 1) ∧
    (∀ I b, f (X I ∩ Y b) = if 0 ≤ M (table b ∩ R I) then 1 else 0) ∧
    (Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ s
∀ (full : Bool) (s : ℕ), fits full s ↔ 4095 ≤ s) := by
  intro N k col A rows same G H M valid S T hv table R fits
  have add (U V : Finset ℕ) (hu : U ⊆ A) (hv : V ⊆ A) (hd : Disjoint U V) :
      M (U ∪ V) = M U + M V := by
    have he : Disjoint (rows U) (rows V) := LC1367.colDisjoint N k A
      (fun _ hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1) U V hu hv hd
    have hg : G (U ∪ V) = G U + G V := LC1367.addCount col Nat.Prime U V he
    have hh : H (U ∪ V) = H U + H V := LC1367.addCount col
      (fun x => x.minFac^5 ≤ N^2) U V he
    dsimp only [M]
    rw [hg,hh,Finset.card_union_of_disjoint hd]
    push_cast
    ring
  have hst (i) : S i ⊆ A ∧ T i ⊆ A ∧ M (S i) = 0 ∧ M (T i) = -10 := by
    obtain ⟨hs,ht,_,_,_,_,h₁,h₂⟩ := hv.1 i
    exact ⟨hs,ht,h₁,h₂⟩
  have he (I b) : 0 ≤ M (table b ∩ R I) ↔ I ⊆ b :=
    LC1367.tab A M (by simp [M,G,H,rows]) add S T hst hv.2 I b
  intro full s
  constructor
  · rintro ⟨l,a,X,Y,_,hf,hs⟩
    have h := LC1367.lower a X Y (fun I b => by simpa only [he] using hf I b)
    omega
  · intro hs
    obtain ⟨l,a,X,Y,hb,hf,hc⟩ := LC1367.upper 12
    exact ⟨l,a,X,Y,fun _ => hb,fun I b => by simp only [he]; exact hf I b,hc.trans hs⟩
