import Mathlib

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
namespace TileC
noncomputable section
open Finset
open scoped Classical

def cellL (m i : ℕ) : ℝ := 1/2 + (i:ℝ)/(100*m)
def cellR (m i : ℕ) : ℝ := 1/2 + ((i:ℝ)+1/2)/(100*m)

private theorem nearPair {m N : ℕ} [NeZero N] (hm : 0 < m) (hn : m ≤ N) (a : ℝ) (ha : 0 < a)
    (S : Finset (ZMod N × ZMod N))
    (hS : ∀ p ∈ S, |(p.2.val:ℝ)-p.1.val| ≤ (N:ℝ)/m)
    (hl : (m:ℝ)*(a*N/m)^2 ≤ S.card) :
    ∃ t : ZMod N, ∃ U : Finset (ZMod N), a^2/3*N ≤ (U.card:ℝ) ∧
      ∀ x ∈ U, (x,x+t) ∈ S := by
  let r := (N:ℝ)/m
  have hr : 1 ≤ r := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  let I := Icc (-⌊r⌋) ⌊r⌋
  have hI : I.Nonempty := ⟨0, mem_Icc.mpr (by
    have := Int.floor_nonneg.mpr (show 0 ≤ r by linarith)
    omega)⟩
  have hi : (I.card:ℝ) ≤ 3*r := by
    have hf := Int.floor_nonneg.mpr (show 0 ≤ r by linarith)
    unfold I
    rw [Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le r]
  let d (p : ZMod N × ZMod N) : ℤ := (p.2.val:ℤ)-p.1.val
  have hd (p) (hp : p ∈ S) : d p ∈ I := by
    have e : |(d p:ℝ)| ≤ r := by simpa [d,r] using hS p hp
    rw [mem_Icc, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg]
    exact ⟨neg_le.mpr (abs_le.mp e).1,(abs_le.mp e).2⟩
  have hmul : I.card • (a^2/3*N) ≤ ∑ _p ∈ S, (1:ℝ) := by
    rw [nsmul_eq_mul, sum_const, nsmul_eq_mul, mul_one]
    refine (mul_le_mul_of_nonneg_right hi (by positivity)).trans (le_trans (le_of_eq ?_) hl)
    unfold r
    field_simp
  obtain ⟨z,_,hz⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hd hI hmul
  let T := S.filter (fun p => d p = z)
  have he (p) (hp : p ∈ T) : p.1+(z:ZMod N) = p.2 := by
    rw [← (mem_filter.mp hp).2]
    simp [d]
  have inj : Set.InjOn Prod.fst (↑T : Set (ZMod N × ZMod N)) := by
    intro p hp q hq e
    exact Prod.ext e (by rw [← he p hp, ← he q hq, show p.1 = q.1 from e])
  refine ⟨z,T.image Prod.fst,?_,?_⟩
  · rw [card_image_iff.mpr inj]
    simpa [T] using hz
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [he p hp]
    exact (mem_filter.mp hp).1

private theorem cellInfo {m i N : ℕ} (hm : 0 < m) (hi : i < m) (x : ZMod N)
    (hl : cellL m i*N ≤ (x.val:ℝ)) (hr : (x.val:ℝ) ≤ cellR m i*N) :
    50*N ≤ 100*x.val ∧ 100*x.val ≤ 51*N := by
  have l : 1/2 ≤ cellL m i := le_add_of_nonneg_right (by positivity)
  have r : cellR m i ≤ 51/100 := by
    unfold cellR
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith [show (i:ℝ)+1 ≤ m by exact_mod_cast hi]
  have ln := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) N)
  have rn := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) N)
  constructor
  · exact_mod_cast (show (50:ℝ)*N ≤ 100*x.val by linarith)
  · exact_mod_cast (show (100:ℝ)*x.val ≤ 51*N by linarith)

private def pts (δ : ℝ) (m : ℕ) {N : ℕ} [NeZero N] (i : ℕ) (h : ZMod N → ℝ) := univ.filter fun x : ZMod N =>
    cellL m i*N ≤ (x.val:ℝ) ∧ (x.val:ℝ) ≤ cellR m i*N ∧ δ/16 ≤ h x

private def pcs (δ : ℝ) (m : ℕ) {N : ℕ} [NeZero N] (f g : ZMod N → ℝ) (i : ℕ) := pts δ m i f ×ˢ pts δ m i g

private theorem separated (δ : ℝ) {m N : ℕ} [NeZero N] (hm : 0 < m) (f g : ZMod N → ℝ) :
    (↑(range m) : Set ℕ).PairwiseDisjoint (pcs δ m f g) := by
  have hp : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ord (i j : ℕ) (h : i < j) : cellR m i*N < cellL m j*N := by
    apply mul_lt_mul_of_pos_right _ hp
    unfold cellR cellL
    exact add_lt_add_right (div_lt_div_of_pos_right
      (by linarith [show (i:ℝ)+1 ≤ j by exact_mod_cast h]) (by positivity)) _
  intro i _ j _ h
  apply disjoint_left.mpr
  intro p h1 h2
  obtain ⟨l,r,_⟩ := (mem_filter.mp (mem_product.mp h1).1).2
  obtain ⟨l',r',_⟩ := (mem_filter.mp (mem_product.mp h2).1).2
  rcases lt_or_gt_of_ne h with e|e
  · exact (ord i j e).not_ge (l'.trans r)
  · exact (ord j i e).not_ge (l.trans r')

private theorem gap {m : ℕ} (hm : 0 < m) (i : ℕ) : cellR m i-cellL m i = 1/(200*(m:ℝ)) := by
    unfold cellR cellL
    field_simp
    ring

private theorem total (δ : ℝ) (hd : 0 < δ) {m N : ℕ} [NeZero N] (hm : 0 < m)
    (f g : ZMod N → ℝ)
    (H : ∀ i < m, ∀ h ∈ ({f,g} : Finset (ZMod N → ℝ)),
      (δ/8)*(cellR m i-cellL m i)*N ≤ ((pts δ m i h).card:ℝ)) :
    (m:ℝ)*(δ/1600*N/m)^2 ≤ ((range m).biUnion (pcs δ m f g)).card := by
    let a := δ/1600
    have ha : 0 < a := by unfold a; positivity
    have dis := separated δ hm f g
    rw [card_biUnion dis, Nat.cast_sum]
    have bnd (i : ℕ) (hi : i ∈ range m) (h : ZMod N → ℝ) (hh : h ∈ ({f,g} : Finset _)) :
        a*N/m ≤ ((pts δ m i h).card:ℝ) := by
      refine le_trans (le_of_eq ?_) (H i (mem_range.mp hi) h hh)
      rw [gap hm]
      unfold a
      field_simp
      ring
    change (m:ℝ)*(a*N/m)^2 ≤ _
    calc
      _ = ∑ _i ∈ range m, (a*N/m)^2 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        unfold pcs
        rw [card_product, Nat.cast_mul, sq]
        exact mul_le_mul (bnd i hi f (by simp)) (bnd i hi g (by simp)) (by positivity) (by positivity)
private theorem closePair (δ : ℝ) {m N : ℕ} [NeZero N] (hm : 0 < m) (f g : ZMod N → ℝ)
    (p : ZMod N × ZMod N) (h : p ∈ (range m).biUnion (pcs δ m f g)) :
    |(p.2.val:ℝ)-p.1.val| ≤ (N:ℝ)/m := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    obtain ⟨l,r,_⟩ := (mem_filter.mp (mem_product.mp hi).1).2
    obtain ⟨l',r',_⟩ := (mem_filter.mp (mem_product.mp hi).2).2
    have hlen : (cellR m i-cellL m i)*N ≤ (N:ℝ)/m := by
      rw [gap hm]
      field_simp
      linarith
    exact abs_le.mpr ⟨by linarith only [l',r,hlen],by linarith only [l,r',hlen]⟩

private theorem inPair (δ : ℝ) {m N : ℕ} [NeZero N] (hm : 0 < m) (f g : ZMod N → ℝ)
    (p : ZMod N × ZMod N) (h : p ∈ (range m).biUnion (pcs δ m f g)) :
    50*N ≤ 100*p.1.val ∧ 100*p.1.val ≤ 51*N ∧
      50*N ≤ 100*p.2.val ∧ 100*p.2.val ≤ 51*N ∧
      |(p.2.val:ℝ)-p.1.val| ≤ (N:ℝ)/m ∧ δ/16 ≤ f p.1 ∧ δ/16 ≤ g p.2 := by
  have hS := closePair δ hm f g p h
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
  obtain ⟨l,r,hf⟩ := (mem_filter.mp (mem_product.mp h).1).2
  obtain ⟨l',r',hg⟩ := (mem_filter.mp (mem_product.mp h).2).2
  have h1 := cellInfo hm (mem_range.mp hi) p.1 l r
  have h2 := cellInfo hm (mem_range.mp hi) p.2 l' r'
  exact ⟨h1.1,h1.2,h2.1,h2.2,hS,hf,hg⟩

theorem align (δ : ℝ) (hd : 0 < δ) :
    ∃ α : ℝ, 0 < α ∧ ∀ m : ℕ, 0 < m →
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ f g : ZMod N → ℝ,
    (∀ i < m, ∀ h ∈ ({f,g} : Finset (ZMod N → ℝ)),
      (δ/8)*(cellR m i-cellL m i)*N ≤ ((univ.filter fun x : ZMod N =>
        cellL m i*N ≤ (x.val:ℝ) ∧ (x.val:ℝ) ≤ cellR m i*N ∧ δ/16 ≤ h x).card:ℝ)) →
    ∃ (t : ZMod N) (S : Finset (ZMod N)), α*N ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, 50*N ≤ 100*x.val ∧ 100*x.val ≤ 51*N ∧
      50*N ≤ 100*(x+t).val ∧ 100*(x+t).val ≤ 51*N ∧
      |((x+t).val:ℝ)-x.val| ≤ (N:ℝ)/m ∧ δ/16 ≤ f x ∧ δ/16 ≤ g (x+t) := by
  let a := δ/1600
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a^2/3,by positivity,fun m hm => ⟨m,?_⟩⟩
  intro N inst hn f g H
  let P := pcs δ m f g
  let S := (range m).biUnion P
  have hl := total δ hd hm f g H
  have hS := closePair δ hm f g
  obtain ⟨t,U,hU,hpU⟩ := nearPair hm hn a ha S hS hl
  refine ⟨t,U,hU,?_⟩
  intro x hx
  exact inPair δ hm f g (x,x+t) (hpU x hx)

end
end TileC
