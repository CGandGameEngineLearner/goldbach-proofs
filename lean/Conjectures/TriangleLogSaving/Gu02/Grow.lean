import Conjectures.TriangleLogSaving.Gu02.Defs

open Finset
open scoped Classical

namespace ShiftR

private theorem freshR (m : ℕ) (R D : Finset ℕ)
    (h : D.card < (R.image fun x => x % m).card) : ∃ x ∈ R, x % m ∉ D := by
  by_contra! hh
  exact h.not_ge (card_le_card (image_subset_iff.mpr hh))

private theorem extendR (m : ℕ) (hm : 1024 ≤ m) (X R : Finset ℕ) (hs : Sep m X)
    (hr : 9*X.card < (R.image fun x => x % m).card) :
    ∃ z ∈ R, z ∉ X ∧ Sep m (insert z X) := by
  let D := (X ×ˢ (range 3 ×ˢ range 3)).image fun p =>
    (p.1 + 210*p.2.1 + m - 210*p.2.2) % m
  have hd : D.card ≤ 9*X.card := by
    refine card_image_le.trans ?_
    simp only [card_product, card_range]
    omega
  obtain ⟨z,hz,hn⟩ := freshR m R D (hd.trans_lt hr)
  have bad (x) (hx : x ∈ X) (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2)
      (eq : (z + 210*i) % m = (x + 210*j) % m) : False := by
    apply hn
    refine mem_image.mpr ⟨(x,j,i), mem_product.mpr ⟨hx, mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hj), mem_range.mpr (Nat.lt_succ_of_le hi)⟩⟩, ?_⟩
    change (x + 210*j + m - 210*i) % m = z % m
    apply Nat.ModEq.add_right_cancel' (210*i)
    rw [Nat.sub_add_cancel (by omega)]
    show (x + 210*j + m) % m = (z + 210*i) % m
    rw [Nat.add_mod_right, eq]
  refine ⟨z,hz,fun h => bad z h 0 0 (by decide) (by decide) rfl, ?_⟩
  intro x hx y hy i hi j hj eq
  rcases mem_insert.mp hx with rfl | hxx <;> rcases mem_insert.mp hy with rfl | hy
  · have h : 210*i % m = 210*j % m := Nat.ModEq.add_left_cancel' _ eq
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact ⟨rfl, by omega⟩
  · exact (bad y hy i j hi hj eq).elim
  · exact (bad x hxx j i hj hi eq.symm).elim
  · exact hs x hxx y hy i hi j hj eq

theorem sepAdd (m : ℕ) (hm : 1024 ≤ m) (X R : Finset ℕ) (k : ℕ) (hs : Sep m X)
    (hr : 10*(X.card+k) ≤ (R.image fun x => x % m).card) :
    ∃ Y : Finset ℕ, Y ⊆ R ∧ Y.card = k ∧ Disjoint X Y ∧ Sep m (X ∪ Y) := by
  induction k with
  | zero => exact ⟨∅, by simp [hs]⟩
  | succ k ih =>
    obtain ⟨Y,hy,cy,dy,sy⟩ := ih (by omega)
    obtain ⟨z,hz,hn,sz⟩ := extendR m hm (X ∪ Y) R sy (by
      rw [card_union_of_disjoint dy]
      omega)
    simp only [mem_union, not_or] at hn
    exact ⟨insert z Y, insert_subset hz hy, by rw [card_insert_of_notMem hn.2, cy],
      by simp [hn.1,dy], by simpa using sz⟩

theorem apartAdd (m : ℕ) (X R : Finset ℕ) (k : ℕ)
    (hr : 3*X.card+k ≤ (R.image fun x => x % m).card) :
    ∃ Y : Finset ℕ, Y ⊆ R ∧ Y.card = k ∧ inj m Y ∧ apart m X Y := by
  induction k with
  | zero => exact ⟨∅, by simp [inj, apart]⟩
  | succ k ih =>
    obtain ⟨Y,hy,cy,iy,ay⟩ := ih (by omega)
    let S := (X ×ˢ range 3).image fun p => (p.1 + 210*p.2) % m
    let T := Y.image fun y => y % m
    have cs : S.card ≤ X.card * 3 := card_image_le.trans (by simp)
    have ct : T.card ≤ Y.card := card_image_le
    obtain ⟨z,hz,hn⟩ := freshR m R (S ∪ T) ((card_union_le _ _).trans_lt (by omega))
    have bad (y) (h : y ∈ Y) (e : y % m = z % m) := hn (mem_union_right S
      (mem_image.mpr ⟨y,h,e⟩))
    refine ⟨insert z Y, insert_subset hz hy, by rw [card_insert_of_notMem
      (fun h => bad z h rfl), cy], ?_, ?_⟩
    · intro x hx y hy' e
      rcases mem_insert.mp hx with rfl | hxx <;> rcases mem_insert.mp hy' with rfl | hy'
      · rfl
      · exact (bad y hy' e.symm).elim
      · exact (bad x hxx e).elim
      · exact iy x hxx y hy' e
    intro u hu x hx i hi e
    rcases mem_insert.mp hu with rfl | hu
    · exact hn (mem_union_left T (mem_image.mpr ⟨(x,i), mem_product.mpr
        ⟨hx,mem_range.mpr (by omega)⟩, e.symm⟩))
    · exact ay u hu x hx i hi e

private theorem breakR (S : Finset ℕ) (h : S.Nonempty) (a b : ℕ)
    (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
    (ai : a ≠ S.min' h) (aj : a ≠ S.max' h)
    (bi : b ≠ S.min' h) (bj : b ≠ S.max' h) :
    asym (S.erase a) ∨ asym (S.erase b) := by
  let c := (S.min' h : ℤ) + S.max' h
  have symmR (x : ℕ) (xi : x ≠ S.min' h) (xj : x ≠ S.max' h)
      (hn : ¬ asym (S.erase x)) :
      ∀ u ∈ S.erase x, ∃ v ∈ S.erase x, (u : ℤ) + v = c := by
    unfold asym at hn
    obtain ⟨z,hz⟩ := not_forall.mp hn
    have f := not_not.mp hz
    obtain ⟨v,hv,ev⟩ := f _ (mem_erase.mpr ⟨xi.symm, min'_mem S h⟩)
    obtain ⟨u,hu,eu⟩ := f _ (mem_erase.mpr ⟨xj.symm, max'_mem S h⟩)
    have := le_max' S v (mem_erase.mp hv).2
    have := min'_le S u (mem_erase.mp hu).2
    have ec : z = c := by unfold c; omega
    exact ec ▸ f
  by_contra! hn
  have fa := symmR a ai aj hn.1
  have fb := symmR b bi bj hn.2
  obtain ⟨u,hu,eu⟩ := fa b (mem_erase.mpr ⟨ne.symm,hb⟩)
  obtain ⟨v,hv,ev⟩ := fb a (mem_erase.mpr ⟨ne,ha⟩)
  have ub : u = b := by
    by_contra hne
    obtain ⟨w,hw,ew⟩ := fb u (mem_erase.mpr ⟨hne,(mem_erase.mp hu).2⟩)
    exact (mem_erase.mp hw).1 (by omega)
  have va : v = a := by
    by_contra hne
    obtain ⟨w,hw,ew⟩ := fa v (mem_erase.mpr ⟨hne,(mem_erase.mp hv).2⟩)
    exact (mem_erase.mp hw).1 (by omega)
  omega

theorem finishX (m : ℕ) (hm : 1024 ≤ m) (X R : Finset ℕ) (k : ℕ) (hs : Sep m X)
    (hk : X.card+4 ≤ k) (hr : 10*(k+1) ≤ (R.image fun x => x % m).card) :
    ∃ Y : Finset ℕ, X ⊆ Y ∧ Y ⊆ X ∪ R ∧ Y.card = k ∧ Sep m Y ∧ asym Y := by
  obtain ⟨Y,hy,cy,dy,sy⟩ := sepAdd m hm X R (k+1-X.card) hs (by omega)
  let S := X ∪ Y
  have cs : S.card = k+1 := by
    unfold S
    rw [card_union_of_disjoint dy]
    omega
  have h : S.Nonempty := card_pos.mp (by omega)
  let I := (Y.erase (S.min' h)).erase (S.max' h)
  have ci : 1 < I.card := by
    have h₁ := pred_card_le_card_erase (s := Y) (a := S.min' h)
    have h₂ := pred_card_le_card_erase (s := Y.erase (S.min' h)) (a := S.max' h)
    unfold I
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp ci
  simp only [I, mem_erase] at ha hb
  have sub : Y ⊆ S := subset_union_right
  have go (x : ℕ) (hx : x ∈ Y) (asymX : asym (S.erase x)) :
      X ⊆ S.erase x ∧ S.erase x ⊆ X ∪ R ∧ (S.erase x).card = k ∧
        Sep m (S.erase x) ∧ asym (S.erase x) := by
    refine ⟨?_, (erase_subset _ _).trans (union_subset_union (Subset.rfl) hy),
      by rw [card_erase_of_mem (sub hx), cs, Nat.add_sub_cancel], ?_, asymX⟩
    · intro y hy'
      exact mem_erase.mpr ⟨fun eq => disjoint_left.mp dy hy' (eq.symm ▸ hx),
        mem_union_left _ hy'⟩
    · exact fun u hu v hv => sy u (mem_erase.mp hu).2 v (mem_erase.mp hv).2
  rcases breakR S h a b (sub ha.2.2) (sub hb.2.2) ne ha.2.1 ha.1 hb.2.1 hb.1 with f | f
  · exact ⟨_, go a ha.2.2 f⟩
  · exact ⟨_, go b hb.2.2 f⟩

end ShiftR
