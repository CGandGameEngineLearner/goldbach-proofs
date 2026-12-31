import Conjectures.TriangleLogSaving.Gv06.Alone

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PairG
open CellP

private lemma shifts {N b m Q : ℕ} (h : Frame N b m Q) (e : Row) :
    ∃ T : Finset ℤ, (T.card:ℝ) ≤ 200 * tau N ∧
      ∀ p x z : ℕ, p ≤ N → z ≤ N → p % m = z % m →
      (z = x ∨ z + e.y = x + e.u) → (p:ℤ)-x ∈ T := by
  let r := N/m
  let J := Icc (-(r:ℤ)) (r:ℤ)
  let D := J.image fun j => j*(m:ℤ)
  refine ⟨D ∪ D.image (fun a => a + e.u - e.y),?_,?_⟩
  · have cj : J.card = 2*r+1 := by unfold J; rw [Int.card_Icc]; omega
    have cD : D.card ≤ 2*r+1 := card_image_le.trans cj.le
    have ct := (card_union_le D (D.image (fun a => a + e.u - e.y))).trans
      (Nat.add_le_add cD (card_image_le.trans cD))
    have hr : (r:ℝ) ≤ 40 * tau N := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by exact_mod_cast h.mp)
      have hn : (N:ℝ) ≤ 4000*b := by exact_mod_cast h.hi
      have hm : (r:ℝ)*m ≤ N := by exact_mod_cast Nat.div_mul_le_self N m
      linarith [h.ml]
    refine le_trans (Nat.cast_le.mpr ct) ?_
    push_cast
    linarith [h.tl]
  intro p x z hp hz he ha
  let j : ℤ := ↑(p/m) - ↑(z/m)
  have ep : p/m ≤ r := Nat.div_le_div_right hp
  have ez : z/m ≤ r := Nat.div_le_div_right hz
  have cp := Int.natCast_nonneg (p/m)
  have cz := Int.natCast_nonneg (z/m)
  have hj : j ∈ J := mem_Icc.mpr (by unfold j; omega)
  have eq : j*(m:ℤ) = (p:ℤ)-z := by
    have := Nat.div_add_mod p m
    have := Nat.div_add_mod z m
    unfold j
    rw [sub_mul,mul_comm _ (m:ℤ),mul_comm _ (m:ℤ),← Nat.cast_mul,← Nat.cast_mul]
    omega
  have hd : (p:ℤ)-z ∈ D := mem_image.mpr ⟨j,hj,eq⟩
  rcases ha with rfl|ha
  · exact mem_union_left _ hd
  exact mem_union_right _ (mem_image.mpr ⟨_,hd,by omega⟩)

private lemma witness {n m : ℕ} {e : Row} (hn : e.u ≤ n) (hy : e.y ≤ n)
    (hd : e.u % m ≠ e.y % m) (hc : ¬ Clean n m e) :
    ∃ p ∈ A n, p ≠ n-e.u ∧ (p % m = (n-e.u) % m ∨ p % m = (n-e.y) % m) := by
  by_contra! bad
  apply hc
  constructor
  · intro a ha he
    by_contra hne
    exact (bad a ha hne).1 he
  intro a ha he
  have ha' : a = n-e.u := by
    by_contra hne
    exact (bad a ha hne).2 he
  subst a
  apply hd
  apply Nat.modEq_iff_dvd.mpr
  have hv := Nat.modEq_iff_dvd.mp (show n-e.u ≡ n-e.y [MOD m] from he)
  convert dvd_neg.mpr hv using 1
  omega

theorem dirty {N b m Q : ℕ} {δ : ℝ} (h : Frame N b m Q) (hp : 0 < δ) (hf : Few N δ)
    (e : Row) (he : Legal N b m Q e) :
    (((starts b).filter fun x => ¬Clean (x+e.u) m e).card:ℝ) * tau N ^ 2 ≤ 200 * δ * N := by
  obtain ⟨T,ht,hshift⟩ := shifts h e
  let S := T.filter fun d => d ≠ 0 ∧ d.natAbs ≤ N
  let X := (starts b).filter fun x => ¬ Clean (x+e.u) m e
  have cover : X ⊆ S.biUnion (pair N) := by
    intro x hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    obtain ⟨hi,hx⟩ := mem_filter.mp hx
    have hx' := mem_Ico.mp hi
    obtain ⟨⟨hl,hu,-⟩,ha,hb,hy,hY,-,hne,-⟩ := he
    have := h.bn
    have := h.lo
    obtain ⟨p,hp',hn,hr⟩ := witness (by omega) (by omega) hne hc
    obtain ⟨hi',hpr⟩ := mem_filter.mp hp'
    have hi'' := mem_Icc.mp (mem_filter.mp hi').1
    have ht' : (p:ℤ)-x ∈ T := by
      rcases hr with hr|hr
      · exact hshift p x (x+e.u-e.u) (by omega) (by omega) hr (Or.inl (by omega))
      exact hshift p x (x+e.u-e.y) (by omega) (by omega) hr (Or.inr (by omega))
    exact mem_biUnion.mpr ⟨(p:ℤ)-x,mem_filter.mpr ⟨ht',by omega,by omega⟩,
      mem_filter.mpr ⟨mem_Icc.mpr (by omega),hx,p,mem_Icc.mpr (by omega),hpr,by omega⟩⟩
  have hc := (card_le_card cover).trans card_biUnion_le
  have htau : 0 < tau N := by linarith [h.tl]
  have hs : (S.card:ℝ) ≤ 200 * tau N := (Nat.cast_le.mpr (card_filter_le _ _)).trans ht
  apply le_of_mul_le_mul_right _ htau
  calc
    _ = (X.card:ℝ)*tau N^3 := by rw [mul_assoc, ← pow_succ]
    _ ≤ (↑(∑ d ∈ S, (pair N d).card):ℝ)*tau N^3 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
    _ = ∑ d ∈ S, ((pair N d).card:ℝ)*tau N^3 := by rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ _d ∈ S, δ*N := sum_le_sum fun d hd =>
      hf d (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2
    _ = (S.card:ℝ)*(δ*N) := by simp
    _ ≤ 200*tau N*(δ*N) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

end PairG
