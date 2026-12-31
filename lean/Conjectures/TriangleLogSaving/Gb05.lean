import Mathlib
import Conjectures.TriangleLogSaving.Gq01
import Conjectures.TriangleLogSaving.Gr02

/-!
# Short signed certificates with compulsory translates

Maximize the weighted number of realizations of a joint prime and rough
pattern. Completing any new prime offset by its compulsory translates pays
for a larger numerator, apart from boundedly many collisions. The GR01
finite test and GR02 certificate switch give a bounded positive relation.
An isolated occurrence forces this relation to be a convolution quotient
with positive coefficients. GC07 limits the number of translates to seven,
and GQ01 balance fixes their reflection about half the shift.
-/

open Finset
open scoped Classical
noncomputable section
namespace GB5

def hits (P E X Y : Finset ℤ) : Finset ℤ :=
  (P.filter fun p => ∀ x ∈ X, p+x ∈ P).filter fun p => ∀ y ∈ Y, p+y ∈ E

def wt (P E X Y : Finset ℤ) (L δ : ℝ) : ℝ :=
  ((hits P E X Y).card:ℝ) * L^((3-δ)*X.card + (1/2-δ)*Y.card)

def Box (P E : Finset ℤ) (N L δ : ℝ) (m : ℕ) : Prop :=
  ∀ X Y : Finset ℤ, 0 ∈ X → X.card + Y.card ≤ m+7 →
    ((hits P E X Y).card : ℝ) * L^((3:ℝ)*X.card+(Y.card:ℝ)/2) ≤ N * L^δ

def peak (P E X Y : Finset ℤ) (L δ : ℝ) : Prop :=
  (∀ a : ℤ, wt P E (insert a X) Y L δ ≤ wt P E X Y L δ) ∧
  (∀ b : ℤ, wt P E X (insert b Y) L δ ≤ wt P E X Y L δ) ∧
  ∀ (a : ℤ) (S : Finset ℤ), S.card ≤ 6 →
    wt P E (insert a X) (Y ∪ S) L δ ≤ wt P E X Y L δ


private theorem peakStart {P E : Finset ℤ} {N L δ ε : ℝ}
    (hl : 1 ≤ L) (he : 3 * δ ≤ ε)
    (hp : N < (P.card : ℝ) * L ^ ((7 : ℝ) - ε)) :
    N * L ^ (2 * δ) < wt P E {0} ∅ L δ * L ^ (4 : ℝ) := by
  have hlp : 0 < L := by linarith
  have eq : hits P E {0} ∅ = P := by simp [hits]
  unfold wt
  rw [eq, mul_assoc, ← Real.rpow_add hlp]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hp (Real.rpow_pos_of_pos hlp _)) ?_
  rw [mul_assoc, ← Real.rpow_add hlp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hl
  rw [card_singleton, card_empty, Nat.cast_one, Nat.cast_zero]
  linarith

private theorem peakBound {P E X Y : Finset ℤ} {N L δ : ℝ} {m : ℕ}
    (hn : 0 < N) (hl : 1 ≤ L) (hd : 0 < δ) (hm : 4 ≤ (m : ℝ) * δ)
    (hs : Box P E N L δ m) (hx : 0 ∈ X) (hb : X.card + Y.card ≤ m + 7)
    (h : N * L ^ (2 * δ) < wt P E X Y L δ * L ^ (4 : ℝ)) :
    X.card + Y.card < m := by
  by_contra! he
  have he' : (m : ℝ) ≤ (X.card : ℝ) + Y.card := by exact_mod_cast he
  have big := hm.trans (mul_le_mul_of_nonneg_right he' hd.le)
  have hlp : 0 < L := by linarith
  apply h.not_ge
  unfold wt
  rw [mul_assoc, ← Real.rpow_add hlp]
  refine le_trans ?_ ((hs X Y hx hb).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hl (show δ ≤ 2 * δ by linarith)) hn.le))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hl
  linarith only [big]

private theorem peakExtend {P E X Y : Finset ℤ} {L δ : ℝ}
    (hx : 0 ∈ X) (h : ¬ peak P E X Y L δ) :
    ∃ A B : Finset ℤ, 0 ∈ A ∧ X.card + Y.card < A.card + B.card ∧
      A.card + B.card ≤ X.card + Y.card + 7 ∧ wt P E X Y L δ < wt P E A B L δ := by
  by_contra stop
  have maximal (A B : Finset ℤ) (xa : X ⊆ A) (yb : Y ⊆ B)
      (ha : A.card ≤ X.card + 1) (hb : B.card ≤ Y.card + 6) :
      wt P E A B L δ ≤ wt P E X Y L δ := by
    by_contra! gt
    have xa' := card_le_card xa
    have yb' := card_le_card yb
    apply stop
    refine ⟨A, B, xa hx, ?_, by omega, gt⟩
    by_contra! le
    have ex := eq_of_subset_of_card_le xa (by omega)
    have ey := eq_of_subset_of_card_le yb (by omega)
    rw [ex, ey] at gt
    exact lt_irrefl _ gt
  apply h
  refine ⟨fun a => ?_, fun b => ?_, fun a S hs => ?_⟩
  · exact maximal _ _ (subset_insert _ _) (Subset.refl _) (card_insert_le _ _) (by omega)
  · exact maximal _ _ (Subset.refl _) (subset_insert _ _) (by omega)
      ((card_insert_le _ _).trans (by omega))
  · exact maximal _ _ (subset_insert _ _) subset_union_left (card_insert_le _ _)
      ((card_union_le _ _).trans (by omega))

theorem grow {P E : Finset ℤ} {N L δ ε : ℝ} {m : ℕ}
    (hn : 0 < N) (hl : 1 ≤ L) (hd : 0 < δ) (he : 3*δ ≤ ε)
    (hm1 : 2 ≤ m) (hm : 4 ≤ (m:ℝ)*δ)
    (hs : Box P E N L δ m)
    (hp : N < (P.card : ℝ) * L^((7:ℝ)-ε)) :
    ∃ X Y : Finset ℤ, 0 ∈ X ∧ X.card + Y.card ≤ m ∧
      0 < (hits P E X Y).card ∧ peak P E X Y L δ := by
  have hlp : 0 < L := by linarith
  by_contra no
  have step (k : ℕ) : ∃ X Y : Finset ℤ, 0 ∈ X ∧ k + 1 ≤ X.card + Y.card ∧
      X.card + Y.card ≤ m + 7 ∧ N * L ^ (2 * δ) < wt P E X Y L δ * L ^ (4 : ℝ) := by
    induction k with
    | zero =>
      refine ⟨{0}, ∅, mem_singleton_self _, by simp, ?_, peakStart hl he hp⟩
      exact le_trans (show ({0} : Finset ℤ).card + (∅ : Finset ℤ).card ≤ 2 by simp)
        (hm1.trans (Nat.le_add_right _ _))
    | succ k ih =>
      obtain ⟨X, Y, hx, hk, hb, h⟩ := ih
      have lt := peakBound hn hl hd hm hs hx hb h
      have pos : 0 < (hits P E X Y).card := by
        by_contra! hz
        have z := Nat.eq_zero_of_le_zero hz
        have po : 0 < N * L ^ (2 * δ) := by positivity
        simp only [wt, z, Nat.cast_zero, zero_mul] at h
        exact po.not_ge h.le
      have notPeak : ¬ peak P E X Y L δ := fun h' => no ⟨X, Y, hx, lt.le, pos, h'⟩
      obtain ⟨A, B, ha, hg, hu, hv⟩ := peakExtend hx notPeak
      exact ⟨A, B, ha, by omega, by omega,
        h.trans (mul_lt_mul_of_pos_right hv (Real.rpow_pos_of_pos hlp _))⟩
  obtain ⟨X, Y, hx, hk, hb, h⟩ := step m
  have lt := peakBound hn hl hd hm hs hx hb h
  omega

private theorem pop_cover (A : Finset ℤ) (f : ℤ → Finset ℤ) (n : ℕ) (r : ℝ)
    (hr : 0 < r) (hs : 8 * (A.card : ℝ) ≤ r)
    (h : ∀ a ∈ A, ((f a).card : ℝ) * r ≤ n) :
    8 * (A.biUnion f).card ≤ n := by
  have hu : ((A.biUnion f).card : ℝ) * r ≤ (A.card : ℝ) * n := by
    calc
      _ ≤ ((∑ a ∈ A, (f a).card : ℕ) : ℝ) * r :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) hr.le
      _ = ∑ a ∈ A, ((f a).card : ℝ) * r := by rw [Nat.cast_sum, sum_mul]
      _ ≤ ∑ _a ∈ A, (n : ℝ) := sum_le_sum h
      _ = _ := by simp
  have hv : 8 * ((A.biUnion f).card : ℝ) ≤ (n : ℝ) := by
    apply (mul_le_mul_iff_left₀ hr).mp
    calc
      _ = 8 * (((A.biUnion f).card : ℝ) * r) := mul_assoc _ _ _
      _ ≤ 8 * ((A.card : ℝ) * n) := mul_le_mul_of_nonneg_left hu (by norm_num)
      _ = (8 * (A.card : ℝ)) * n := (mul_assoc _ _ _).symm
      _ ≤ r * (n : ℝ) := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  exact_mod_cast hv

private theorem pop_gain {P E X Y X' Y' : Finset ℤ} {L δ t : ℝ}
    (hl : 1 ≤ L) (hm : wt P E X' Y' L δ ≤ wt P E X Y L δ)
    (hg : t + ((3-δ)*X.card + (1/2-δ)*Y.card) ≤
      (3-δ)*X'.card + (1/2-δ)*Y'.card) :
    ((hits P E X' Y').card : ℝ) * L ^ t ≤ (hits P E X Y).card := by
  have hp : 0 < L := zero_lt_one.trans_le hl
  apply (mul_le_mul_iff_left₀
    (Real.rpow_pos_of_pos hp ((3-δ)*X.card + (1/2-δ)*Y.card))).mp
  rw [mul_assoc, ← Real.rpow_add hp]
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hl hg) (Nat.cast_nonneg _)).trans hm

private theorem pop_bound {L δ t u : ℝ} {A F : Finset ℤ} {m : ℕ}
    (hl : 1 ≤ L) (hm : 8 * ((m:ℝ)+1) ≤ L ^ δ)
    (hA : A ⊆ F) (hf : (F.card:ℝ) ≤ ((m:ℝ)+1)*L^t) (ht : δ + t ≤ u) :
    8 * (A.card : ℝ) ≤ L ^ u := by
  have hp : 0 < L := zero_lt_one.trans_le hl
  calc
    _ ≤ 8 * (((m:ℝ)+1) * L ^ t) :=
      mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card hA)).trans hf) (by norm_num)
    _ = (8 * ((m:ℝ)+1)) * L ^ t := (mul_assoc _ _ _).symm
    _ ≤ L ^ δ * L ^ t := mul_le_mul_of_nonneg_right hm (Real.rpow_pos_of_pos hp _).le
    _ = L ^ (δ + t) := (Real.rpow_add hp _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl ht

private theorem pop_new {P E X Y D : Finset ℤ} {a : ℤ} {L δ : ℝ}
    (hl : 1 ≤ L) (hd : 0 < δ) (hd6 : D.card ≤ 6)
    (hD : ∀ d ∈ D, ∀ p ∈ P, p+d ∈ E) (hmax : peak P E X Y L δ)
    (hx : a ∉ X) (ha : a ∉ (Y ×ˢ D).image (fun t => t.1 - t.2)) :
    ((hits P E (insert a X) Y).card : ℝ) * L ^ (3 + (D.card:ℝ)/2 - 7*δ) ≤
      (hits P E X Y).card := by
  let S := D.image (fun d => a + d)
  have hs : Disjoint Y S := by
    apply disjoint_left.mpr
    intro x hy hx'
    obtain ⟨d, h, rfl⟩ := mem_image.mp hx'
    exact ha (mem_image.mpr ⟨(a+d, d), mem_product.mpr ⟨hy, h⟩, add_sub_cancel_right a d⟩)
  have hi : S.card = D.card := card_image_of_injective D (fun _ _ h => add_left_cancel h)
  have hh : hits P E (insert a X) Y ⊆ hits P E (insert a X) (Y ∪ S) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨h1, ?_⟩
    intro y hy
    rcases mem_union.mp hy with h | h
    · exact h2 y h
    obtain ⟨d, hdmem, rfl⟩ := mem_image.mp h
    rw [← add_assoc]
    exact hD d hdmem _ ((mem_filter.mp h1).2 a (mem_insert_self _ _))
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hh))
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) _).le).trans ?_
  apply pop_gain hl (hmax.2.2 a S (hi.le.trans hd6))
  rw [card_union_of_disjoint hs, hi, card_insert_of_notMem hx]
  simp only [Nat.cast_add, Nat.cast_one]
  have h6 : (D.card : ℝ) ≤ 6 := by exact_mod_cast hd6
  linarith only [mul_le_mul_of_nonneg_left h6 hd.le]

theorem popular {P E X Y D F G : Finset ℤ} {m : ℕ} {L η δ : ℝ}
    (hl : 1 ≤ L) (hd : 0 < δ) (he : 10*δ ≤ η) (he' : 2*η < 1)
    (hlarge : 10000 * ((m:ℝ)+1)^2 ≤ L^δ)
    (hsize : X.card + Y.card ≤ m) (hd6 : D.card ≤ 6)
    (hD : ∀ a ∈ D, ∀ p ∈ P, p+a ∈ E)
    (hp : 0 < (hits P E X Y).card) (hmax : peak P E X Y L δ)
    (hF : (F.card:ℝ) ≤ ((m:ℝ)+1)*L^((3:ℝ)+(D.card:ℝ)/2-η))
    (hG : (G.card:ℝ) ≤ ((m:ℝ)+1)*L^((1:ℝ)/2-η)) :
    ∃ p ∈ hits P E X Y, (∀ a ∈ F, p+a ∈ P → a ∈ X) ∧
      (∀ b ∈ G, p+b ∈ E → b ∈ Y) := by
  let U := (Y ×ˢ D).image (fun t => t.1 - t.2)
  let A := U \ X
  let B := (F \ X) \ U
  let C := G \ Y
  let f := fun a => hits P E (insert a X) Y
  let g := fun b => hits P E X (insert b Y)
  have hlp : 0 < L := zero_lt_one.trans_le hl
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hm' : 8 * ((m:ℝ)+1) ≤ L ^ δ := by
    linarith only [hm, hlarge, sq_nonneg (m:ℝ)]
  have ha : 8 * (A.biUnion f).card ≤ (hits P E X Y).card := by
    apply pop_cover A f _ (L ^ (3 - δ)) (Real.rpow_pos_of_pos hlp _)
    · have hu : U.card ≤ m * 6 :=
        card_image_le.trans ((card_product Y D).le.trans
          (Nat.mul_le_mul ((Nat.le_add_left _ _).trans hsize) hd6))
      have hA : A.card ≤ m * 6 := (card_le_card sdiff_subset).trans hu
      have hA' : (A.card:ℝ) ≤ (m:ℝ) * 6 := by exact_mod_cast hA
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hl
        (show δ ≤ 3 - δ by linarith only [he, he']))
      linarith only [hm, hlarge, hA', sq_nonneg (m:ℝ)]
    · intro a h
      apply pop_gain hl (hmax.1 a)
      rw [card_insert_of_notMem (mem_sdiff.mp h).2, Nat.cast_add, Nat.cast_one]
      linarith only
  have hb : 8 * (B.biUnion f).card ≤ (hits P E X Y).card := by
    apply pop_cover B f _ (L ^ (3 + (D.card:ℝ)/2 - 7*δ)) (Real.rpow_pos_of_pos hlp _)
    · exact pop_bound hl hm' (Subset.trans sdiff_subset sdiff_subset) hF
        (by linarith only [hd, he])
    · intro a h
      obtain ⟨h1, h2⟩ := mem_sdiff.mp h
      exact pop_new hl hd hd6 hD hmax (mem_sdiff.mp h1).2 h2
  have hc : 8 * (C.biUnion g).card ≤ (hits P E X Y).card := by
    apply pop_cover C g _ (L ^ (1/2 - δ)) (Real.rpow_pos_of_pos hlp _)
    · exact pop_bound hl hm' sdiff_subset hG (by linarith only [hd, he])
    · intro b h
      apply pop_gain hl (hmax.2.1 b)
      rw [card_insert_of_notMem (mem_sdiff.mp h).2, Nat.cast_add, Nat.cast_one]
      linarith only
  let R := A.biUnion f ∪ B.biUnion f ∪ C.biUnion g
  have hn : 0 < (hits P E X Y \ R).card := by
    have hr : R.card ≤ (A.biUnion f).card + (B.biUnion f).card + (C.biUnion g).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have ht : (hits P E X Y).card ≤ (hits P E X Y \ R).card + R.card :=
      card_le_card_sdiff_add_card
    omega
  obtain ⟨p, hp'⟩ := card_pos.mp hn
  obtain ⟨hmem, hnot⟩ := mem_sdiff.mp hp'
  refine ⟨p, hmem, ?_, ?_⟩
  · intro a hfa hpa
    by_contra h
    apply hnot
    have hf : p ∈ f a := by
      obtain ⟨h1, h2⟩ := mem_filter.mp hmem
      obtain ⟨h3, h4⟩ := mem_filter.mp h1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h3, ?_⟩, h2⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hpa
      · exact h4 x hx'
    apply mem_union.mpr
    left
    by_cases hu : a ∈ U
    · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨a, mem_sdiff.mpr ⟨hu, h⟩, hf⟩))
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨a, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hfa, h⟩, hu⟩, hf⟩))
  · intro b hgb hpb
    by_contra h
    apply hnot
    refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨b, mem_sdiff.mpr ⟨hgb, h⟩, ?_⟩))
    obtain ⟨h1, h2⟩ := mem_filter.mp hmem
    refine mem_filter.mpr ⟨h1, ?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · exact hpb
    · exact h2 y hy'

def diff (A B : Finset ℤ) : Finset ℤ :=
  (A ×ˢ B).image fun t => t.1 - t.2

theorem diff_card (A B : Finset ℤ) : (diff A B).card ≤ A.card*B.card :=
  card_image_le.trans (card_product A B).le

theorem localize {P E C H X Y : Finset ℤ} {f g w : ℤ → ℝ}
    (hw : ∀ z ∈ E, 0 ≤ w z) (hw0 : ∀ z ∉ E, w z = 0)
    (he : ∀ z, GR02.cv C f (GR02.ind P) z = GR02.cv H g w z)
    (h : ∀ T : Finset ℤ, T.card ≤ Y.card+1 →
      ∃ p ∈ hits P E X Y, (∀ a ∈ diff T C, p+a ∈ P → a ∈ X) ∧
        (∀ b ∈ diff T H, p+b ∈ E → b ∈ Y)) :
    GR02.closed C H f g X Y := by
  obtain ⟨T,hT,ht⟩ := GR.test H Y g (GR02.cv C f (GR02.ind X))
  obtain ⟨p,hp,hx,hy⟩ := h T hT
  have hfit : GR.fits P E p (X,Y) :=
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  rcases GR.step P E C H f g w hw hw0 he (fun _ => T) p (X,Y) hfit with h1|h2
  · obtain ⟨v,hv,hv0,hh⟩ := h1
    exact ⟨v,hv,hv0,ht v hv0 hh⟩
  obtain ⟨b,hb,hbp,hbe⟩ := h2
  rcases mem_union.mp hb with hb|hb
  · obtain ⟨⟨z,j⟩,h1,rfl⟩ := mem_image.mp hb
    obtain ⟨hzj,hno⟩ := mem_filter.mp h1
    exact False.elim (hno (hx _ (mem_image.mpr ⟨(z,j),hzj,rfl⟩)
      (hbp _ (mem_insert_self _ _))))
  · obtain ⟨⟨z,j⟩,h1,rfl⟩ := mem_image.mp hb
    obtain ⟨hzj,hno⟩ := mem_filter.mp h1
    exact False.elim (hno (hy _ (mem_image.mpr ⟨(z,j),hzj,rfl⟩)
      (hbe _ (mem_insert_self _ _))))

theorem lift_sieve {n m : ℕ} {P E : Finset ℤ} {L δ : ℝ}
    (hl : 1 ≤ L)
    (hb : ∀ p ∈ P, 0 ≤ p ∧ p ≤ n)
    (hs : ∀ a : GR02.Node, 0 < a.1.card → a.1.card + a.2.card ≤ m+7 →
      ((GR02.subsetHits n P E a).card : ℝ) * L^(GR02.weight a.1.card a.2.card δ) ≤ n) :
    Box P E n L δ m := by
  intro X Y hx hcount
  have hc : (hits P E X Y).card ≤ (GR02.subsetHits n P E (X,Y)).card := by
    refine card_le_card_of_injOn Int.toNat ?_ ?_
    · intro z hz
      obtain ⟨hh,hy⟩ := mem_filter.mp hz
      obtain ⟨hp,hx'⟩ := mem_filter.mp hh
      obtain ⟨h0,hn⟩ := hb _ hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,by
        rw [Int.toNat_of_nonneg h0]
        exact ⟨hx',hy⟩⟩
    · intro z hz y hy he
      have hz' := (hb _ (mem_filter.mp (mem_filter.mp hz).1).1).1
      have hy' := (hb _ (mem_filter.mp (mem_filter.mp hy).1).1).1
      omega
  have h := hs (X,Y) (card_pos.mpr ⟨0,hx⟩) hcount
  have hl' : 0 < L := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
  have a := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hl' δ).le
  rw [mul_assoc,← Real.rpow_add hl'] at a
  simpa only [GR02.weight,sub_add_cancel] using a

theorem isolated {P E X Z : Finset ℤ} {N L δ ε : ℝ} {m : ℕ} {d : ℤ}
    (hn : 0 < N) (hl : 1 ≤ L) (hd : 0 < δ) (he : 3*δ ≤ ε)
    (hlarge : ((m:ℝ)+1)^4 ≤ L^δ)
    (hs : Box P E N L δ m) (hp : N < (P.card : ℝ)*L^((7:ℝ)-ε))
    (ht : ∀ p ∈ P, p+d ∈ E) (hm : X.card+Z.card ≤ m) :
    ∃ p ∈ P, ∀ a ∈ Z, ∀ b ∈ Z, ∀ x ∈ X, ∀ y ∈ X,
      p + (a-b+(x-y)) ∈ P → a-b+(x-y) = 0 := by
  by_contra! bad
  let T := (((Z ×ˢ Z) ×ˢ (X ×ˢ X)).image
    (fun t => t.1.1 - t.1.2 + (t.2.1 - t.2.2))).erase 0
  let U := fun r : ℤ => hits P E {0,r} {d,r+d}
  have cap : T.card ≤ (m+1)^4 := by
    have hz : Z.card ≤ m+1 := by omega
    have hx : X.card ≤ m+1 := by omega
    calc
      T.card ≤ ((Z ×ˢ Z) ×ˢ (X ×ˢ X)).card :=
        (card_le_card (erase_subset _ _)).trans card_image_le
      _ = Z.card * Z.card * (X.card * X.card) := by simp only [card_product]
      _ ≤ (m+1) * (m+1) * ((m+1) * (m+1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hz hz) (Nat.mul_le_mul hx hx)
      _ = _ := by ring
  have cover : P ⊆ T.biUnion U := by
    intro p h
    obtain ⟨a, ha, b, hb, x, hx, y, hy, hpr, hr⟩ := bad p h
    have hT : a-b+(x-y) ∈ T := mem_erase.mpr ⟨hr, mem_image.mpr
      ⟨((a,b),(x,y)), mem_product.mpr
        ⟨mem_product.mpr ⟨ha,hb⟩, mem_product.mpr ⟨hx,hy⟩⟩, rfl⟩⟩
    refine mem_biUnion.mpr ⟨_, hT, ?_⟩
    have hpe : p + (a-b+(x-y)+d) ∈ E := by rw [← add_assoc]; exact ht _ hpr
    simp [U, hits, h, hpr, hpe, ht p h]
  have part (r : ℤ) (hr : r ∈ T) : ((U r).card : ℝ) * L^(7:ℝ) ≤ N * L^δ := by
    have hr0 := (mem_erase.mp hr).1
    have cx : ({0,r} : Finset ℤ).card = 2 := card_pair_eq_two_iff.mpr hr0.symm
    have cy : ({d,r+d} : Finset ℤ).card = 2 := card_pair_eq_two_iff.mpr (by omega)
    have h := hs {0,r} {d,r+d} (by simp) (by omega)
    rw [cx, cy, show (3:ℝ)*(↑(2:ℕ):ℝ)+(↑(2:ℕ):ℝ)/2 = 7 by norm_num] at h
    exact h
  have hc : P.card ≤ ∑ t ∈ T, (U t).card :=
    (card_le_card cover).trans card_biUnion_le
  have hc' : (T.card:ℝ) ≤ ((m:ℝ)+1)^4 := by exact_mod_cast cap
  have hpos : 0 < L := zero_lt_one.trans_le hl
  have hlt : N * L^ε < (P.card:ℝ) * L^(7:ℝ) := by
    calc
      _ < ((P.card:ℝ) * L^((7:ℝ)-ε)) * L^ε :=
        mul_lt_mul_of_pos_right hp (Real.rpow_pos_of_pos hpos _)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hpos, sub_add_cancel]
  apply hlt.not_ge
  calc
    (P.card:ℝ) * L^(7:ℝ) ≤ (∑ t ∈ T, ((U t).card:ℝ)) * L^(7:ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.rpow_pos_of_pos hpos _).le
    _ = ∑ t ∈ T, ((U t).card:ℝ) * L^(7:ℝ) := sum_mul _ _ _
    _ ≤ ∑ _t ∈ T, N * L^δ := sum_le_sum part
    _ = (T.card:ℝ) * (N * L^δ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ L^δ * (N * L^δ) := mul_le_mul_of_nonneg_right (hc'.trans hlarge)
      (mul_nonneg hn.le (Real.rpow_pos_of_pos hpos _).le)
    _ = N * L^(δ+δ) := by rw [Real.rpow_add hpos, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hd, he])) hn.le

def isoCv (A : Finset ℤ) (u : ℤ → ℝ) (z : ℤ) : ℝ := ∑ a ∈ A, u (z-a)

theorem isoSwap (P X : Finset ℤ) (f : ℤ → ℝ) (z : ℤ) :
    isoCv P (isoCv X f) z = isoCv X (isoCv P f) z := by
  unfold isoCv
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro p _
  rw [show z - p - x = z - x - p by omega]

theorem isoMin {X : Finset ℤ} {f : ℤ → ℝ} {x a : ℤ}
    (hx : x ∈ X) (hmin : ∀ y ∈ X, x ≤ y) (ha : ∀ t, t < a → f t = 0) :
    isoCv X f (a + x) = f a := by
  rw [isoCv, sum_eq_single_of_mem x hx]
  · rw [add_sub_cancel_right]
  · intro y hy hne
    have := hmin y hy
    apply ha
    omega

theorem isoCancel {X C J : Finset ℤ} {f u : ℤ → ℝ} (hx : X.Nonempty)
    (hf : ∀ z, z ∉ C → f z = 0) (hu : ∀ z, z ∉ J → u z = 0)
    (heq : ∀ z, isoCv X u z = isoCv X f z) : ∀ z, f z = u z := by
  let D := (C ∪ J).filter (fun z => f z ≠ u z)
  have hmem (z : ℤ) (hz : f z ≠ u z) : z ∈ D := by
    apply mem_filter.mpr
    refine ⟨?_, hz⟩
    by_contra h
    exact hz ((hf z (fun h' => h (mem_union_left _ h'))).trans
      (hu z (fun h' => h (mem_union_right _ h'))).symm)
  intro z
  by_contra hz
  have hd : D.Nonempty := ⟨z, hmem z hz⟩
  let a := D.min' hd
  let x := X.min' hx
  have lo (t : ℤ) (ht : t < a) : f t - u t = 0 := by
    apply sub_eq_zero.mpr
    by_contra h
    exact ht.not_ge (min'_le D t (hmem t h))
  have e : isoCv X (fun t => f t - u t) (a + x) = 0 := by
    rw [isoCv, sum_sub_distrib]
    exact sub_eq_zero.mpr (heq _).symm
  rw [isoMin (min'_mem X hx) (min'_le X) lo] at e
  exact (mem_filter.mp (min'_mem D hd)).2 (sub_eq_zero.mp e)

theorem isoInd {P X Z : Finset ℤ} {w v : ℤ → ℝ}
    (he : ∀ z, GR02.cv Z v (GR02.ind P) z = GR02.cv X (GR02.ind X) w z) (z : ℤ) :
    isoCv P (fun b => if b ∈ Z then v b else 0) z = isoCv X w z := by
  have e : GR02.cv X (GR02.ind X) w z = isoCv X w z := by
    apply sum_congr rfl
    intro x hx
    simp [GR02.ind,hx]
  rw [← e, ← he]
  symm
  calc
    GR02.cv Z v (GR02.ind P) z =
        ∑ b ∈ Z, ∑ q ∈ P, if b = z-q then v b else 0 := by
      apply sum_congr rfl
      intro b _
      have d (q : ℤ) : b = z - q ↔ q = z - b := by omega
      simp_rw [d]
      simp [GR02.ind, mul_ite]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      simp

theorem isoExtract {P X Z W : Finset ℤ} {w g : ℤ → ℝ} {p : ℤ}
    (hx : 0 ∈ X) (hp : p ∈ P) (hw : ∀ z, 0 ≤ w z)
    (hg : ∀ z, g z ≠ 0 ↔ z ∈ Z)
    (he : ∀ z, isoCv P g z = isoCv X w z)
    (hW : ∀ j, j ∈ W ↔ ∃ a ∈ Z, ∃ y ∈ X, j = a - y)
    (hiso : ∀ a ∈ Z, ∀ b ∈ Z, ∀ x ∈ X, ∀ y ∈ X,
      p + (a-b+(x-y)) ∈ P → a-b+(x-y) = 0) :
    ∀ z, isoCv X (fun t => if t ∈ W then w (p+t) else 0) z = g z := by
  have middle (z x : ℤ) (hx' : x ∈ X) (h : z - x ∈ W) : isoCv X w (p+z) = g z := by
    obtain ⟨a,ha,y,hy,ha'⟩ := (hW _).mp h
    rw [← he, isoCv, sum_eq_single_of_mem p hp]
    · rw [add_sub_cancel_left]
    · intro q hq hne
      by_contra h'
      have hb := (hg _).mp h'
      have d := hiso a ha _ hb x hx' y hy (by
        rw [show p + (a-(p+z-q)+(x-y)) = q by omega]
        exact hq)
      omega
  intro z
  by_cases hz : z ∈ Z
  · have m (x : ℤ) (hx' : x ∈ X) : z - x ∈ W :=
      (hW _).mpr ⟨z,hz,x,hx',rfl⟩
    rw [← middle z 0 hx (m _ hx)]
    apply sum_congr rfl
    intro x hx'
    simp only [ite_eq_left (m _ hx'), show p + (z - x) = p + z - x by omega]
  · have hzero : g z = 0 := by
      by_contra h
      exact hz ((hg _).mp h)
    rw [hzero, isoCv]
    apply sum_eq_zero
    intro x hx'
    by_cases h : z - x ∈ W
    · rw [ite_eq_left h, show p + (z - x) = p + z - x by omega]
      have hi : w (p + z - x) ≤ isoCv X w (p+z) :=
        single_le_sum (f := fun a => w (p + z - a)) (fun a _ => hw _) hx'
      rw [middle z x hx' h, hzero] at hi
      exact le_antisymm hi (hw _)
    · rw [ite_eq_right h]

theorem represent {P E X Z : Finset ℤ} {w v : ℤ → ℝ} {p : ℤ}
    (hx : 0 ∈ X) (hpp : p ∈ P)
    (hv : ∀ j ∈ Z, 0 < v j)
    (hw : ∀ z, 0 ≤ w z) (hw0 : ∀ j ∉ E, w j = 0)
    (he : ∀ z, GR02.cv Z v (GR02.ind P) z = GR02.cv X (GR02.ind X) w z)
    (hiso : ∀ a ∈ Z, ∀ b ∈ Z, ∀ x ∈ X, ∀ y ∈ X,
      p + (a-b+(x-y)) ∈ P → a-b+(x-y) = 0) :
    ∃ T : Finset ℤ, ∃ u : ℤ → ℝ, (∀ j ∈ T, 0 < u j) ∧
      ∀ z, w z = ∑ q ∈ P, if z-q ∈ T then u (z-q) else 0 := by
  let W := (Z ×ˢ X).image (fun ax => ax.1 - ax.2)
  let g := fun z => if z ∈ Z then v z else 0
  let u := fun t => if t ∈ W then w (p+t) else 0
  have hW (j : ℤ) : j ∈ W ↔ ∃ a ∈ Z, ∃ y ∈ X, j = a - y := by
    constructor
    · intro h
      obtain ⟨⟨a,y⟩, h', e⟩ := mem_image.mp h
      obtain ⟨ha,hy⟩ := mem_product.mp h'
      exact ⟨a,ha,y,hy,e.symm⟩
    · rintro ⟨a,ha,y,hy,rfl⟩
      exact mem_image.mpr ⟨(a,y),mem_product.mpr ⟨ha,hy⟩,rfl⟩
  have hg (z : ℤ) : g z ≠ 0 ↔ z ∈ Z := by
    by_cases hz : z ∈ Z
    · exact iff_of_true (by simpa only [g, ite_eq_left hz] using (hv _ hz).ne') hz
    · simp [g,hz]
  have hcv : ∀ z, isoCv P g z = isoCv X w z := isoInd he
  have hu : ∀ z, isoCv X u z = g z := isoExtract hx hpp hw hg hcv hW hiso
  have hc (z : ℤ) : isoCv X (isoCv P u) z = isoCv X w z := by
    rw [← isoSwap, funext hu, hcv]
  let A := (P ×ˢ W).image (fun pt => pt.1 + pt.2)
  have hs (z : ℤ) (hz : z ∉ A) : isoCv P u z = 0 := by
    apply sum_eq_zero
    intro q hq
    have h : z-q ∉ W := by
      intro h'
      exact hz (mem_image.mpr ⟨(q,z-q),mem_product.mpr ⟨hq,h'⟩,
        show q + (z-q) = z by omega⟩)
    exact ite_eq_right h
  let T := W.filter fun t => 0 < u t
  refine ⟨T, u, fun _ h => (mem_filter.mp h).2, ?_⟩
  intro z
  rw [isoCancel ⟨0,hx⟩ hw0 hs hc z]
  apply sum_congr rfl
  intro q _
  by_cases h : z-q ∈ T
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases m : z-q ∈ W
    · have hn : ¬ 0 < u (z-q) := fun hp => h (mem_filter.mpr ⟨m,hp⟩)
      exact le_antisymm (le_of_not_gt hn) (by simpa only [u,ite_eq_left m] using hw (p+(z-q)))
    · exact ite_eq_right m

theorem short {P E T : Finset ℤ} {w u : ℤ → ℝ} {N L δ ε : ℝ} {m : ℕ}
    (hl : 1 ≤ L) (hd : 0 < δ) (he : 3*δ ≤ ε) (hm : 2 ≤ m)
    (hs : Box P E N L δ m) (hp : N < (P.card : ℝ)*L^((7:ℝ)-ε))
    (hw0 : ∀ z ∉ E, w z = 0)
    (hu : ∀ j ∈ T, 0 < u j)
    (hr : ∀ z, w z = ∑ q ∈ P, if z-q ∈ T then u (z-q) else 0) :
    T.card ≤ 7 ∧ (∀ j ∈ T, ∀ p ∈ P, p+j ∈ E) ∧
    ∀ z : ℤ, w z = GR02.cv T u (GR02.ind P) z := by
  have hfull (j : ℤ) (hj : j ∈ T) (p : ℤ) (h : p ∈ P) : p+j ∈ E := by
    by_contra hh
    have hpos : 0 < w (p+j) := by
      rw [hr]
      refine sum_pos' (fun i _ => ?_) ⟨p,h,?_⟩
      · split
        · exact (hu _ ‹_›).le
        · exact le_rfl
      · simpa only [add_sub_cancel_left, ite_eq_left hj] using hu j hj
    exact hpos.ne' (hw0 _ hh)
  refine ⟨?_,hfull,?_⟩
  · by_contra! h
    obtain ⟨S, hS, h8⟩ := exists_subset_card_eq (show 8 ≤ T.card by omega)
    have r : hits P E {0} S = P := by
      ext p
      simp only [hits,mem_filter,mem_singleton,forall_eq,add_zero]
      exact ⟨fun h => h.1.1,fun h => ⟨⟨h,h⟩, fun j hj => hfull j (hS hj) p h⟩⟩
    have hb := hs {0} S (mem_singleton_self _) (by rw [card_singleton,h8]; omega)
    rw [r,card_singleton,h8] at hb
    rw [show (3:ℝ)*↑(1:ℕ)+(↑(8:ℕ):ℝ)/2 = 7 by norm_num] at hb
    have hL : 0 < L := by linarith
    have hlt := mul_lt_mul_of_pos_right hp (Real.rpow_pos_of_pos hL δ)
    rw [mul_assoc,← Real.rpow_add hL] at hlt
    exact hlt.not_ge (le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith : 7 - ε + δ ≤ 7)) (by positivity)) hb)
  · intro z
    rw [hr]
    calc
      _ = ∑ p ∈ P, ∑ j ∈ T, if j = z-p then u j else 0 := by
        refine sum_congr rfl fun p _ => ?_
        simp
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        have key (p : ℤ) : j = z-p ↔ p = z-j := by omega
        simp [key,GR02.ind]

theorem reduceCert {P E C H D : Finset ℤ} {w f g : ℤ → ℝ}
    {N L δ ε η : ℝ} {m : ℕ}
    (hn : 0 < N) (hl : 1 ≤ L) (hd : 0 < δ) (he : 3*δ ≤ ε)
    (het : 10*δ ≤ η) (heta : 2*η < 1)
    (hm1 : 2 ≤ m) (hm : 4 ≤ (m:ℝ)*δ)
    (hlg : 10000 * ((m:ℝ)+1)^2 ≤ L^δ)
    (hlg' : ((m:ℝ)+1)^4 ≤ L^δ)
    (hs : Box P E N L δ m) (hp : N < (P.card : ℝ)*L^((7:ℝ)-ε))
    (hD : D.card ≤ 6) (htr : ∀ j ∈ D, ∀ p ∈ P, p+j ∈ E)
    (hdn : D.Nonempty) (hw : ∀ z, 0 ≤ w z) (hw0 : ∀ z ∉ E, w z = 0)
    (hC : C.Nonempty) (hH : H.Nonempty)
    (hc : (C.card:ℝ) ≤ L^((3:ℝ)+(D.card:ℝ)/2-η))
    (hh : (H.card:ℝ) ≤ L^((1:ℝ)/2-η))
    (hf : ∀ j ∈ C, f j ≠ 0) (hg : ∀ j ∈ H, g j ≠ 0)
    (heq : ∀ z, GR02.cv C f (GR02.ind P) z = GR02.cv H g w z) :
    ∃ T : Finset ℤ, ∃ u : ℤ → ℝ, T.card ≤ 7 ∧ (∀ j ∈ T, ∀ p ∈ P, p+j ∈ E) ∧
      (∀ j ∈ T, 0 < u j) ∧ (∀ z, w z = ∑ q ∈ P, if z-q ∈ T then u (z-q) else 0) ∧
      ∀ z, w z = GR02.cv T u (GR02.ind P) z := by
  obtain ⟨X,Y,hx,hsize,hpos,hmax⟩ := grow hn hl hd he hm1 hm hs hp
  have hcl : GR02.closed C H f g X Y := by
    refine localize (fun z _ => hw z) hw0 heq ?_
    intro T hT
    have hbound (B : Finset ℤ) (r : ℝ) (h : (B.card:ℝ) ≤ L^r) :
        ((diff T B).card:ℝ) ≤ ((m:ℝ)+1)*L^r := by
      have h1 : (T.card:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show T.card ≤ m+1 by omega)
      have h2 : ((diff T B).card:ℝ) ≤ T.card*(B.card:ℝ) := by exact_mod_cast diff_card T B
      exact h2.trans (mul_le_mul h1 h (by positivity) (by positivity))
    exact popular hl hd het heta hlg hsize hD htr hpos hmax (hbound _ _ hc) (hbound _ _ hh)
  obtain ⟨Z,hZ,_,v,hv,hve⟩ := GR02.switchCert hC hH hf hg hw0 heq hx hcl
  obtain ⟨d,hdd⟩ := hdn
  obtain ⟨p,hpp,hiso⟩ := isolated hn hl hd he hlg' hs hp (htr d hdd)
    (show X.card+Z.card ≤ m from (Nat.add_le_add_left (card_le_card hZ) _).trans hsize)
  obtain ⟨T,u,hu,hr⟩ := represent hx hpp hv hw hw0 hve hiso
  obtain ⟨hc,ht,hf⟩ := short hl hd he hm1 hs hp hw0 hu hr
  exact ⟨T,u,hc,ht,hu,hr,hf⟩


private theorem balShift {P Q : Finset ℕ} {s : ℤ} {k : ℕ}
    (hk : (k : ℤ) = s)
    (h : ∀ z : ℤ, (∃ p ∈ P, z = (p : ℤ) + s) ↔ ∃ q ∈ Q, z = (q : ℤ)) :
    Q = P.image (fun p => p + k) := by
  ext q
  have he : (∃ x ∈ Q, (q : ℤ) = (x : ℤ)) ↔ q ∈ Q := by simp
  rw [← he, ← h, mem_image]
  exact exists_congr fun p => and_congr_right fun _ => by omega

-- Following the extremal-difference idea in TriangleLogSaving.Gq08,
-- a single pair in the product is responsible for the first nonzero term.
private theorem balCancel {P : Finset ℕ} {B : Finset ℤ} {g : ℤ → ℝ}
    (hp : P.Nonempty) (hsupp : ∀ z, g z ≠ 0 → z ∈ B)
    (hsum : ∀ d : ℤ, ∑ a ∈ P ×ˢ P, g ((a.1 : ℤ) + d - a.2) = 0) :
    ∀ z, g z = 0 := by
  intro z
  by_contra hz
  let S := B.filter fun i => g i ≠ 0
  have hs : S.Nonempty := ⟨z, mem_filter.mpr ⟨hsupp z hz, hz⟩⟩
  let j := S.min' hs
  let p := P.max' hp
  let q := P.min' hp
  let d := j - p + q
  have lone : ∀ a ∈ P ×ˢ P, a ≠ (p, q) → g ((a.1 : ℤ) + d - a.2) = 0 := by
    rintro ⟨x, y⟩ hxy ne
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have xp : x ≤ p := le_max' P _ hx
    have qy : q ≤ y := min'_le P _ hy
    change g ((x : ℤ) + d - y) = 0
    by_contra hn
    have lb : j ≤ (x : ℤ) + d - y :=
      min'_le S _ (mem_filter.mpr ⟨hsupp _ hn, hn⟩)
    dsimp only [d] at lb
    exact ne (Prod.ext (show x = p by omega) (show y = q by omega))
  have atMin := hsum d
  rw [sum_eq_single_of_mem (p, q) (mem_product.mpr ⟨P.max'_mem hp, P.min'_mem hp⟩) lone] at atMin
  change g ((p : ℤ) + d - q) = 0 at atMin
  rw [show (p : ℤ) + d - q = j by unfold d; omega] at atMin
  exact (mem_filter.mp (S.min'_mem hs)).2 atMin

theorem symmRep {P Q E : Finset ℕ} {s : ℤ} {n : ℕ} {w : ℕ → ℝ}
    {T : Finset ℤ} {u : ℤ → ℝ}
    (hp : P.Nonempty) (hb : P ∪ Q ∪ E ⊆ Icc 0 n) (hs : s ≠ 0)
    (heq : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (hw : ∀ d ∈ Icc 1 n, ∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
      ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x = 0)
    (hu : ∀ j ∈ T, 0 < u j)
    (hr : ∀ z, GQ1.extW E w z = ∑ q ∈ P, if z-(q:ℤ) ∈ T then u (z-q) else 0) :
    ∀ j ∈ T, s-j ∈ T ∧ u j = u (s-j) := by
  have bal (d : ℤ) : ∑ p ∈ P, GQ1.extW E w ((p : ℤ) + d) =
      ∑ p ∈ P, GQ1.extW E w ((p : ℤ) + (s - d)) := by
    by_cases pos : 0 < s
    · have shift := balShift (Int.toNat_of_nonneg pos.le) heq
      have eq := (GQ1.balance (by omega : 0 < s.toNat) shift hb w).mp hw d
      rwa [Int.toNat_of_nonneg pos.le] at eq
    let k := (-s).toNat
    have hk : (k : ℤ) = -s := by unfold k; omega
    have shift : P = Q.image (fun q => q + k) := by
      apply balShift hk
      intro z
      refine Iff.trans ?_ ((heq (z + s)).symm.trans ?_)
      · exact exists_congr fun p => and_congr_right fun _ => by omega
      exact exists_congr fun p => and_congr_right fun _ => by omega
    have box : Q ∪ P ∪ E ⊆ Icc 0 n := by rwa [union_comm Q P]
    have symm : GQ1.Sym Q k (GQ1.extW E w) := by
      apply (GQ1.balance (by omega : 0 < k) shift box w).mp
      intro i hi
      rw [← neg_eq_zero, ← sum_neg_distrib]
      simpa only [← neg_mul, neg_sub] using hw i hi
    have eq := symm ((k : ℤ) + d)
    rw [show (k : ℤ) - (k + d) = k + (s - d) by omega] at eq
    rw [shift, sum_image (fun _ _ _ _ e => Nat.add_right_cancel e),
      sum_image (fun _ _ _ _ e => Nat.add_right_cancel e)]
    simpa only [Nat.cast_add, add_assoc] using eq
  let v : ℤ → ℝ := fun j => if j ∈ T then u j else 0
  let g : ℤ → ℝ := fun j => v j - v (s - j)
  have supp (z : ℤ) (hz : g z ≠ 0) : z ∈ T ∪ T.image (fun j => s - j) := by
    by_cases h : z ∈ T
    · exact mem_union_left _ h
    by_cases h' : s - z ∈ T
    · exact mem_union_right _ (mem_image.mpr ⟨_, h', by omega⟩)
    exact (hz (by simp [g, v, h, h'])).elim
  have total (d : ℤ) : ∑ a ∈ P ×ˢ P, g ((a.1 : ℤ) + d - a.2) = 0 := by
    rw [sum_product]
    simp only [g, sum_sub_distrib, sub_eq_zero]
    have h := bal d
    simp only [hr] at h
    refine h.trans ?_
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    exact congrArg v (by omega)
  intro j hj
  have eq := sub_eq_zero.mp (balCancel hp supp total j)
  have hj' : s - j ∈ T := by
    by_contra hn
    exact (hu j hj).ne' (by simpa [v, hj, hn] using eq)
  exact ⟨hj', by simpa [v, hj, hj'] using eq⟩

end GB5
end

open Filter


theorem Conjectures.TriangleLogSaving.Gb05 : (open scoped Classical in
∀ η : ℝ, 0 < η → 2*η < 1 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let cert := fun (w : ℕ → ℝ) (a b : ℝ) =>
 ∃ C H : Finset ℤ, C.Nonempty ∧ H.Nonempty ∧ (C.card:ℝ) ≤ a ∧ (H.card:ℝ) ≤ b ∧
 ∃ f g : ℤ → ℝ, (∀ j ∈ C, f j ≠ 0) ∧ (∀ j ∈ H, g j ≠ 0) ∧
 ∀ z : ℤ, cv C f (ind Pz) z = cv H g (ext w) z
∀ D : Finset ℤ, D.card ≤ 6 → (∀ j ∈ D, ∀ p ∈ Pz, p+j ∈ Ez) →
let h := (3:ℝ) + (D.card:ℝ)/2
D.Nonempty → (n:ℝ) < P.card * L^((7:ℝ)-ε) →
∀ w, valid w → (∃ x ∈ E, 0 < w x) →
 cert w (L^(h-η)) (L^((1:ℝ)/2-η)) →
 ∃ J₀ : Finset ℤ, J₀.card ≤ 7 ∧
  (∀ j ∈ J₀, s-j ∈ J₀ ∧ ∀ p ∈ Pz, p+j ∈ Ez) ∧
  ∃ a : ℤ → ℝ, (∀ j ∈ J₀, 0 < a j ∧ a j = a (s-j)) ∧
  ∀ z : ℤ, ext w z = cv J₀ a (ind Pz) z) := by
  classical
  intro η ηp ηs ε εp
  let δ := min (η/10) (ε/3)
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have hdη : 10*δ ≤ η := by linarith [show δ ≤ η/10 from min_le_left _ _]
  have hde : 3*δ ≤ ε := by linarith [show δ ≤ ε/3 from min_le_right _ _]
  obtain ⟨m,hm⟩ := exists_nat_gt (4/δ)
  have h4 := (div_lt_iff₀ hd).mp hm
  have hm2 : 2 ≤ m := by
    by_contra! h
    have b : (m:ℝ) < 2 := by exact_mod_cast h
    nlinarith
  obtain ⟨M,hsieve⟩ := GR02.uniform Conjectures.TriangleLogSaving.Gc07 (m+7) hd
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ll := (tendsto_rpow_atTop hd).comp lim
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop M,lim.eventually (eventually_ge_atTop 1),
    ll.eventually (eventually_ge_atTop (10000 * ((m:ℝ)+1)^2)),
    ll.eventually (eventually_ge_atTop (((m:ℝ)+1)^4))] with n hn hL hlarge hb
  intro hmin hev L I A B U P Q hp hpa hpq hqa s hs heq E Mx J valid cv ind Pz Ez ext cert
    D hD htr h hdn hp' w hw _ hcert
  obtain ⟨C,H,hC,hH,hc,hh,f,g,hf,hg,hfg⟩ := hcert
  have ep : Pz = P.image (fun p : ℕ => (p:ℤ)) := by
    ext z
    simp [Pz]
  have ee : Ez = E.image (fun e : ℕ => (e:ℤ)) := by
    ext z
    simp [Ez]
  have hbnd : P ∪ Q ∪ E ⊆ Finset.Icc 0 n := by
    intro x hx
    have hi : x ∈ I := by
      rcases Finset.mem_union.mp hx with h1|h1
      · exact (Finset.mem_filter.mp (hpq h1)).1
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2⟩
  have hBox : GB5.Box Pz Ez n L δ m := by
    rw [ep,ee]
    refine GB5.lift_sieve hL ?_ (hsieve n hn hmin hev P Q hp hpa hpq hqa s hs heq)
    intro z hz
    obtain ⟨p,hp₁,rfl⟩ := Finset.mem_image.mp hz
    have hn' := (Finset.mem_Icc.mp (hbnd (Finset.mem_union_left _
      (Finset.mem_union_left _ hp₁)))).2
    omega
  have hpz : (n:ℝ) < Pz.card * L^((7:ℝ)-ε) := by
    rw [ep, Finset.card_image_of_injective P Nat.cast_injective]
    exact hp'
  have hnn (z : ℤ) : 0 ≤ ext w z := by
    by_cases hz : z ∈ Ez
    · rw [show ext w z = w z.toNat from ite_eq_left hz]
      rw [ee] at hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      rw [Int.toNat_natCast]
      exact (hw.1 x hx).1
    · exact le_of_eq (ite_eq_right hz).symm
  have hoff : ∀ z ∉ Ez, ext w z = 0 := fun _ hz => ite_eq_right hz
  obtain ⟨T,u,ht,hfull,hu,hr,hr'⟩ := GB5.reduceCert
    (show 0 < (n:ℝ) by exact_mod_cast (show 0 < n by omega)) hL hd hde hdη ηs
    hm2 h4.le hlarge hb hBox hpz hD htr hdn hnn hoff hC hH hc hh hf hg hfg
  have hrep (z : ℤ) : GQ1.extW E w z =
      ∑ q ∈ P, if z-(q:ℤ) ∈ T then u (z-q) else 0 := by
    have hx : GQ1.extW E w z = ext w z := by
      simp [GQ1.extW, ext, ee, eq_comm]
    rw [hx,hr,ep,Finset.sum_image (Nat.cast_injective (R := ℤ)).injOn]
  have hsy := GB5.symmRep hp hbnd hs heq hw.2 hu hrep
  exact ⟨T,ht,fun j hj => ⟨(hsy j hj).1,hfull j hj⟩,
    u,fun j hj => ⟨hu j hj,(hsy j hj).2⟩,hr'⟩
