import Mathlib
import Conjectures.TriangleLogSaving.Gc07

/-!
# Signed translates over the two-scale sieve

Use the verified GC07 bound for bounded patterns of shifts. Among patterns X
containing zero, increase a weighted count of translates in P. New shifts
pay separately for fresh rough offsets and for collisions with old ones.
At a maximum, a small sign class would give a finitely supported,
nonnegative convolution with few outputs. Commuting the two finite sums
then forces every point of P to see a second point and two rough points
in bounded lists of offsets, contradicting GC07.
-/

open Finset
open scoped Classical
noncomputable section
namespace GB6
def cv (X : Finset ℤ) (f : ℤ → ℝ) (z : ℤ) : ℝ := ∑ x ∈ X, f (z - x)
def roots (P X : Finset ℤ) : Finset ℤ := P.filter fun p => ∀ x ∈ X, p + x ∈ P
def hits (P E X Y : Finset ℤ) : Finset ℤ := (roots P X).filter fun p => ∀ y ∈ Y, p + y ∈ E
def plus (X D : Finset ℤ) : Finset ℤ := (X ×ˢ D).image (fun xd => xd.1 + xd.2)
def bound (m : ℕ) := (m * 6 + 8) * m

def exponent (X D : Finset ℤ) (δ : ℝ) : ℝ :=
  (3-δ)*X.card + ((plus X D).card : ℝ)/2
def wt (P X D : Finset ℤ) (L δ : ℝ) : ℝ :=
  ((roots P X).card : ℝ) * L ^ (exponent X D δ)

/-- A fixed uniform range of the primality and roughness pattern estimate GC07. -/
def Box (P E : Finset ℤ) (N L δ : ℝ) (m : ℕ) : Prop :=
  ∀ X Y : Finset ℤ, 0 ∈ X → X.card ≤ m → Y.card ≤ m*6+8 →
    ((hits P E X Y).card : ℝ) * L^((3:ℝ)*X.card+(Y.card:ℝ)/2) ≤ N * L^δ

lemma plusBound (X D : Finset ℤ) : (plus X D).card ≤ X.card * D.card := by
  unfold plus
  exact card_image_le.trans (le_of_eq (card_product _ _))

lemma hits_full {P E X D : Finset ℤ} (hD : ∀ a ∈ D, ∀ p ∈ P, p+a ∈ E) :
    hits P E X (plus X D) = roots P X := by
  apply filter_true_of_mem
  intro p hp a ha
  obtain ⟨⟨b,c⟩, hm, rfl⟩ := mem_image.mp ha
  obtain ⟨hb,hc⟩ := mem_product.mp hm
  change p + (b+c) ∈ E
  rw [← add_assoc]
  exact hD c hc _ ((mem_filter.mp hp).2 b hb)

lemma start_wt {P D : Finset ℤ} {N L δ ε : ℝ}
    (hl : 1 ≤ L) (he : 3*δ ≤ ε)
    (hp : N < (P.card : ℝ) * L^((7:ℝ)-ε)) :
    N * L^(2*δ) < wt P {0} D L δ * L^(4:ℝ) := by
  have h : 0 < L := by linarith
  have r : roots P {0} = P := by simp [roots]
  unfold wt
  rw [r,mul_assoc,← Real.rpow_add h]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hp (Real.rpow_pos_of_pos h (2*δ))) ?_
  rw [mul_assoc,← Real.rpow_add h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hl
  unfold exponent
  rw [card_singleton,Nat.cast_one]
  have z : 0 ≤ ((plus {0} D).card:ℝ) := by positivity
  linarith

lemma max_not_last {P E D X : Finset ℤ} {N L δ : ℝ} {m : ℕ}
    (hn : 0 < N) (hl : 1 ≤ L) (hm : 4 ≤ (m:ℝ)*δ)
    (hd : D.card ≤ 6) (hD : ∀ a ∈ D, ∀ p ∈ P, p+a ∈ E)
    (hs : Box P E N L δ m) (hx : 0 ∈ X) (hxm : X.card ≤ m)
    (h : N * L^(2*δ) < wt P X D L δ * L^(4:ℝ)) : X.card < m := by
  by_contra! he
  have heq := le_antisymm hxm he
  have ha := hs X (plus X D) hx hxm
    ((plusBound X D).trans ((Nat.mul_le_mul hxm hd).trans (Nat.le_add_right _ _)))
  rw [hits_full hD] at ha
  have hp : 0 < L := by linarith
  have hd0 : 0 ≤ δ := by
    by_contra! hd'
    have : (m:ℝ)*δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hd'.le
    linarith
  apply h.not_ge
  unfold wt
  rw [mul_assoc, ← Real.rpow_add hp]
  refine le_trans ?_ (ha.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hl (show δ ≤ 2*δ by linarith)) hn.le))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hl
  rw [exponent,heq]
  nlinarith

lemma max_many {P E D X : Finset ℤ} {N L δ : ℝ} {m : ℕ}
    (hn : 0 < N) (hl : 1 ≤ L) (hdp : 0 < δ) (hl2 : 2 ≤ L^δ)
    (hd : D.card ≤ 6) (hD : ∀ a ∈ D, ∀ p ∈ P, p+a ∈ E)
    (hs : Box P E N L δ m) (hx : 0 ∈ X) (hxm : X.card ≤ m)
    (h : N * L^(2*δ) < wt P X D L δ * L^(4:ℝ))
    (H : Finset ℤ) (hh : H.card = 8) (dis : Disjoint H (plus X D)) :
    2 * (hits P E X H).card ≤ (roots P X).card := by
  have hp : 0 < L := by linarith
  have heq : hits P E X (H ∪ plus X D) = hits P E X H := by
    ext p
    have e := congrArg (fun T : Finset ℤ => p ∈ T) (hits_full (X := X) hD)
    simp only [hits,mem_filter] at e
    simp only [hits,mem_filter,forall_mem_union]
    tauto
  have card := card_union_of_disjoint dis
  have hy : (H ∪ plus X D).card ≤ m*6+8 := by
    have b := (plusBound X D).trans (Nat.mul_le_mul hxm hd)
    omega
  have ha := hs X (H ∪ plus X D) hx hxm hy
  rw [heq,card,hh] at ha
  suffices 2 * ((hits P E X H).card:ℝ) ≤ ((roots P X).card:ℝ) by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp (exponent X D δ + 4))
  have h1 : 2 * (N * L^δ) ≤ N * L^(2*δ) := by
    rw [two_mul δ,Real.rpow_add hp]
    calc
      _ = N * (2 * L^δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl2
        (Real.rpow_pos_of_pos hp _).le) hn.le
  unfold wt at h
  rw [mul_assoc, ← Real.rpow_add hp] at h
  refine le_trans ?_ (h1.trans h.le)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ ha
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hl
  unfold exponent
  push_cast
  nlinarith [mul_nonneg hdp.le (show 0 ≤ (X.card:ℝ) by positivity)]


/-- Start at the zero shift and add shifts only when the weighted number of
roots increases. Even with arbitrary coincidences in X + D, GC07 bounds the depth. -/
theorem grow {P E D : Finset ℤ} {N L δ ε : ℝ} {m : ℕ}
    (hn : 0 < N) (hl : 1 ≤ L) (he : 3*δ ≤ ε)
    (hm1 : 1 ≤ m) (hm : 4 ≤ (m:ℝ)*δ)
    (hd : D.card ≤ 6) (hD : ∀ a ∈ D, ∀ p ∈ P, p+a ∈ E)
    (hs : Box P E N L δ m)
    (hp : N < (P.card : ℝ) * L^((7:ℝ)-ε)) :
    ∃ X : Finset ℤ, 0 ∈ X ∧ X.card ≤ m ∧
      N * L^(2*δ) < wt P X D L δ * L^(4:ℝ) ∧ 0 < (roots P X).card ∧
      ∀ a : ℤ, wt P (insert a X) D L δ ≤ wt P X D L δ := by
  have hlp : 0 < L := by linarith
  by_contra no
  have step (k : ℕ) : ∃ X : Finset ℤ, 0 ∈ X ∧ X.card ≤ m ∧ X.card = k+1 ∧
      N * L^(2*δ) < wt P X D L δ * L^(4:ℝ) := by
    induction k with
    | zero =>
      refine ⟨{0}, mem_singleton_self _, ?_, card_singleton _, start_wt hl he hp⟩
      simpa using hm1
    | succ k ih =>
      obtain ⟨X,hx,hxm,hk,h⟩ := ih
      have lt := max_not_last hn hl hm hd hD hs hx hxm h
      have pp : 0 < (roots P X).card := by
        by_contra! hz
        have z := Nat.eq_zero_of_le_zero hz
        have po : 0 < N*L^(2*δ) := by positivity
        simp only [wt,z,Nat.cast_zero,zero_mul] at h
        exact po.not_ge h.le
      have b : ¬ ∀ a : ℤ, wt P (insert a X) D L δ ≤ wt P X D L δ :=
        fun hi => no ⟨X,hx,hxm,h,pp,hi⟩
      obtain ⟨a,ha⟩ := not_forall.mp b
      have out : a ∉ X := fun aa => ha (by rw [insert_eq_of_mem aa])
      refine ⟨insert a X,mem_insert_of_mem hx,?_,?_,?_⟩
      · rw [card_insert_of_notMem out]
        exact lt
      · rw [card_insert_of_notMem out,hk]
      · exact h.trans (mul_lt_mul_of_pos_right (lt_of_not_ge ha) (Real.rpow_pos_of_pos hlp _))
  obtain ⟨X,_,a,b,_⟩ := step m
  omega

lemma noSmallTerminal {P : Finset ℤ} {N L δ ε : ℝ} {m : ℕ}
    (hn : 0 < N) (hl : 1 ≤ L) (he : 3*δ ≤ ε) (hδ : 0 < δ)
    (hc : (bound m:ℝ)^4 ≤ L^δ)
    (hp : N < (P.card : ℝ) * L^((7:ℝ)-ε))
    (h : (P.card:ℝ)*L^(7:ℝ) ≤ (bound m:ℝ)^4*(N*L^δ)) : False := by
  have hpos : 0 < L := by linarith
  have H := mul_lt_mul_of_pos_right hp (Real.rpow_pos_of_pos hpos ε)
  rw [mul_assoc,← Real.rpow_add hpos,sub_add_cancel] at H
  apply H.not_ge
  calc
    _ ≤ _ := h
    _ ≤ L^δ*(N*L^δ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = N * L^(δ+δ) := by rw [Real.rpow_add hpos]; ring
    _ ≤ N * L^ε := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) hn.le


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

private theorem pop_gain {P X D : Finset ℤ} {L δ : ℝ} {a : ℤ} {d : ℕ}
    (hl : 1 ≤ L) (ha : a ∉ X)
    (hm : wt P (insert a X) D L δ ≤ wt P X D L δ)
    (hg : (plus X D).card + d ≤ (plus (insert a X) D).card) :
    ((roots P (insert a X)).card : ℝ) * L ^ (3 - δ + (d : ℝ) / 2) ≤
      (roots P X).card := by
  have hp : 0 < L := zero_lt_one.trans_le hl
  have he : 3 - δ + (d : ℝ) / 2 + exponent X D δ ≤ exponent (insert a X) D δ := by
    have hg' : ((plus X D).card : ℝ) + d ≤ (plus (insert a X) D).card := by
      exact_mod_cast hg
    simp only [exponent, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linarith only [hg']
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hp (exponent X D δ))).mp
  rw [mul_assoc, ← Real.rpow_add hp]
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hl he) (Nat.cast_nonneg _)).trans hm

private theorem pop_old (X D : Finset ℤ) (a : ℤ) :
    plus X D ⊆ plus (insert a X) D := by
  intro t ht
  obtain ⟨⟨x, d⟩, h, rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨(x, d), mem_product.mpr
    ⟨mem_insert_of_mem (mem_product.mp h).1, (mem_product.mp h).2⟩, rfl⟩

private theorem pop_new {X D : Finset ℤ} {a : ℤ}
    (ha : a ∉ (plus X D ×ˢ D).image (fun t => t.1 - t.2)) :
    (plus X D).card + D.card ≤ (plus (insert a X) D).card := by
  have hs : Disjoint (plus X D) (D.image (fun d => a + d)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx'
    exact ha (mem_image.mpr ⟨(a+d, d), mem_product.mpr ⟨hx, hd⟩, add_sub_cancel_right a d⟩)
  have hi : (D.image (fun d => a + d)).card = D.card :=
    card_image_of_injective D (fun _ _ h => add_left_cancel h)
  rw [← hi, ← card_union_of_disjoint hs]
  refine card_le_card (union_subset (pop_old X D a) ?_)
  intro y hy
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨(a, d), mem_product.mpr ⟨mem_insert_self _ _, hd⟩, rfl⟩
theorem popular {P X D : Finset ℤ} {m : ℕ} {L η δ : ℝ}
    (hx : X.card ≤ m) (hd : D.card ≤ 6) (hpos : 0 < (roots P X).card)
    (hl : 1 ≤ L) (hdp : 0 < δ) (hd1 : δ ≤ 1) (hη : 2*δ ≤ η)
    (hlarge : 10000 * ((m:ℝ)+1) ≤ L^δ)
    (hmax : ∀ a : ℤ, wt P (insert a X) D L δ ≤ wt P X D L δ)
    (F : Finset ℤ) (hF : (F.card : ℝ) ≤ (100*(m:ℝ)+100)*L^((3:ℝ)+(D.card:ℝ)/2-η)) :
    ∃ S : Finset ℤ, S ⊆ roots P X ∧ (roots P X).card < 2 * S.card ∧
        ∀ p ∈ S, ∀ a ∈ F, p+a ∈ P → a ∈ X := by
  let U := (plus X D ×ˢ D).image (fun t => t.1 - t.2)
  let A := U \ X
  let B := (F \ X) \ U
  let f := fun a => roots P (insert a X)
  have hp : 0 < L := hdp.trans_le (hd1.trans hl)
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hA : A.card ≤ m * 6 * 6 := by
    have hu : (plus X D).card ≤ m * 6 :=
      card_image_le.trans ((card_product X D).le.trans (Nat.mul_le_mul hx hd))
    have ht : U.card ≤ m * 6 * 6 :=
      card_image_le.trans ((card_product (plus X D) D).le.trans (Nat.mul_le_mul hu hd))
    exact (card_le_card sdiff_subset).trans ht
  have ha : 8 * (A.biUnion f).card ≤ (roots P X).card := by
    apply pop_cover A f _ (L ^ (3 - δ + ((0 : ℕ) : ℝ) / 2))
      (Real.rpow_pos_of_pos hp _)
    · have ha' : (A.card : ℝ) ≤ (m : ℝ) * 6 * 6 := by exact_mod_cast hA
      exact (show 8 * (A.card : ℝ) ≤ L ^ δ by linarith only [hlarge, ha', hm]).trans
        (Real.rpow_le_rpow_of_exponent_le hl (by simp only [Nat.cast_zero]; linarith only [hd1]))
    · intro a ha
      exact pop_gain hl (mem_sdiff.mp ha).2 (hmax a)
        (by rw [Nat.add_zero]; exact card_le_card (pop_old X D a))
  have hb : 8 * (B.biUnion f).card ≤ (roots P X).card := by
    apply pop_cover B f _ (L ^ (3 - δ + (D.card : ℝ) / 2)) (Real.rpow_pos_of_pos hp _)
    · have hB : B.card ≤ F.card := card_le_card (Subset.trans sdiff_subset sdiff_subset)
      have hb' := (Nat.cast_le (α := ℝ) |>.mpr hB).trans hF
      calc
        _ ≤ 8 * ((100 * (m : ℝ) + 100) * L ^ ((3 : ℝ) + (D.card : ℝ) / 2 - η)) :=
          mul_le_mul_of_nonneg_left hb' (by norm_num)
        _ = (8 * (100 * (m : ℝ) + 100)) * L ^ ((3 : ℝ) + (D.card : ℝ) / 2 - η) :=
          (mul_assoc _ _ _).symm
        _ ≤ L ^ δ * L ^ ((3 : ℝ) + (D.card : ℝ) / 2 - η) :=
          mul_le_mul_of_nonneg_right (by linarith only [hm, hlarge])
            (Real.rpow_pos_of_pos hp _).le
        _ = L ^ (δ + ((3 : ℝ) + (D.card : ℝ) / 2 - η)) := (Real.rpow_add hp _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hη])
    · intro a ha
      obtain ⟨h1, h2⟩ := mem_sdiff.mp ha
      exact pop_gain hl (mem_sdiff.mp h1).2 (hmax a) (pop_new h2)
  let R := A.biUnion f ∪ B.biUnion f
  refine ⟨roots P X \ R, sdiff_subset, ?_, ?_⟩
  · have hr : R.card ≤ (A.biUnion f).card + (B.biUnion f).card := card_union_le _ _
    have hc : (roots P X).card ≤ (roots P X \ R).card + R.card :=
      card_le_card_sdiff_add_card
    omega
  · intro p hp a ha hpa
    obtain ⟨hp', hp''⟩ := mem_sdiff.mp hp
    by_contra h
    apply hp''
    have hroot : p ∈ f a := by
      obtain ⟨h1, h2⟩ := mem_filter.mp hp'
      refine mem_filter.mpr ⟨h1, ?_⟩
      intro x hx'
      rcases mem_insert.mp hx' with rfl | hx'
      · exact hpa
      · exact h2 x hx'
    by_cases hu : a ∈ U
    · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨a, mem_sdiff.mpr ⟨hu, h⟩, hroot⟩))
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨a, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha, h⟩, hu⟩, hroot⟩))


private theorem sparse_diff {P X : Finset ℤ} {f : ℤ → ℝ} {p z : ℤ}
    (hp : p ∈ roots P X) :
    cv P f (p + z) - cv X f z =
      ∑ q ∈ P \ X.image (fun x => p + x), f (p + z - q) := by
  have sub : X.image (fun x => p + x) ⊆ P := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp hp).2 x hx
  have eq : (∑ q ∈ X.image (fun x => p + x), f (p + z - q)) = cv X f z := by
    rw [sum_image]
    · exact sum_congr rfl fun x _ => congrArg f (by omega)
    · intro x _ y _ hxy
      exact add_left_cancel hxy
  rw [← eq, cv, sum_sdiff_eq_sub sub]

private theorem sparse_exclude {P X C : Finset ℤ} {f : ℤ → ℝ} {A : ℝ → Prop}
    [DecidablePred A] {p z q : ℤ}
    (hf : ∀ j, j ∉ C → f j = 0) (ha : ¬ A 0)
    (hq : q ∈ P \ X.image (fun x => p + x))
    (test : ∀ j ∈ C.filter (fun j => A (f j)), p + (z - j) ∈ P → z - j ∈ X) :
    ¬ A (f (p + z - q)) := by
  intro h
  have hc : p + z - q ∈ C := by
    by_contra hn
    exact ha ((hf _ hn) ▸ h)
  have hq' : p + (z - (p + z - q)) = q := by omega
  have hmem := test (p + z - q) (mem_filter.mpr ⟨hc, h⟩) (hq'.symm ▸ (mem_sdiff.mp hq).1)
  exact (mem_sdiff.mp hq).2 (mem_image.mpr ⟨_, hmem, hq'⟩)

private theorem sparse_off {X C : Finset ℤ} {f : ℤ → ℝ} {A : ℝ → Prop}
    [DecidablePred A] {z : ℤ}
    (hf : ∀ j, j ∉ C → f j = 0) (ha : ¬ A 0)
    (hz : z ∉ plus X (C.filter fun j => A (f j))) (x : ℤ) (hx : x ∈ X) :
    ¬ A (f (z - x)) := by
  intro h
  have hc : z - x ∈ C := by
    by_contra hn
    exact ha ((hf _ hn) ▸ h)
  exact hz (mem_image.mpr ⟨(x, z - x),
    mem_product.mpr ⟨hx, mem_filter.mpr ⟨hc, h⟩⟩, by dsimp; omega⟩)

private theorem sparse_plus_card (X Y : Finset ℤ) :
    (plus X Y).card ≤ X.card * Y.card := by
  unfold plus
  exact card_image_le.trans (le_of_eq (card_product X Y))

theorem sparse {P E X D C : Finset ℤ} {f : ℤ → ℝ} {m : ℕ} {L : ℝ}
    (hm : 1 ≤ m) (hx : 0 ∈ X) (hmx : X.card ≤ m) (hd : D.card ≤ 6)
    (hl : 1 ≤ L) (hf : ∀ z, z ∉ C → f z = 0)
    (hw : ∀ z, 0 ≤ cv P f z) (he : ∀ z, cv P f z ≠ 0 → z ∈ E)
    (small : (((C.filter fun j => 0 < f j).card : ℝ) ≤ L ∨
               ((C.filter fun j => f j < 0).card : ℝ) ≤ L))
    (popular : ∀ F : Finset ℤ, (F.card : ℝ) ≤ (100*(m:ℝ)+100)*L →
      ∃ S : Finset ℤ, S ⊆ roots P X ∧ (roots P X).card < 2 * S.card ∧
        ∀ p ∈ S, ∀ a ∈ F, p+a ∈ P → a ∈ X)
    (many : ∀ H : Finset ℤ, H.card = 8 → Disjoint H (plus X D) →
       2 * (hits P E X H).card ≤ (roots P X).card) :
    (∀ z, 0 ≤ cv X f z) ∧ ∃ Y : Finset ℤ, Y.card ≤ m*6+8 ∧ ∀ z, cv X f z ≠ 0 → z ∈ Y := by
  let U := C.filter fun j => 0 < f j
  let V := C.filter fun j => f j < 0
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ml : L ≤ (m : ℝ) * L := le_mul_of_one_le_left (by linarith) hm'
  have scale : L ≤ (100 * (m : ℝ) + 100) * L := by nlinarith only [ml, hl]
  have lower (hu : (U.card : ℝ) ≤ (100 * (m : ℝ) + 100) * L) (z : ℤ) :
      0 ≤ cv X f z := by
    let F := U.image (fun j => z - j)
    have hfU : F.card ≤ U.card := card_image_le
    obtain ⟨S, hs, hs', test⟩ := popular F ((Nat.cast_le.mpr hfU).trans hu)
    obtain ⟨p, hp⟩ : S.Nonempty := card_pos.mp (by omega)
    apply (hw (p + z)).trans
    rw [← sub_nonpos, sparse_diff (hs hp)]
    refine sum_nonpos fun q hq => le_of_not_gt ?_
    apply sparse_exclude (A := fun r => 0 < r) hf (lt_irrefl _) hq
    exact fun j hj => test p hp (z - j) (mem_image_of_mem _ hj)
  have hv : (V.card : ℝ) ≤ m * L := by
    rcases small with h | h
    · have sub : V ⊆ plus X U := by
        intro z hz
        by_contra hn
        apply not_lt_of_ge (lower (h.trans scale) z)
        refine sum_neg' (fun x hxx => le_of_not_gt
          (sparse_off (A := fun r => 0 < r) hf (lt_irrefl _) hn x hxx)) ?_
        exact ⟨0, hx, by simpa using (mem_filter.mp hz).2⟩
      have b := (card_le_card sub).trans ((sparse_plus_card X U).trans
        (Nat.mul_le_mul_right U.card hmx))
      have b' : (V.card : ℝ) ≤ m * (U.card : ℝ) := by exact_mod_cast b
      exact b'.trans (mul_le_mul_of_nonneg_left h (by positivity))
    · exact h.trans ml
  let Z := (plus X C \ plus X D).filter (fun z => 0 < cv X f z)
  have zbound : Z.card ≤ 7 := by
    by_contra! h
    obtain ⟨H, hz, hh⟩ := exists_subset_card_eq (show 8 ≤ Z.card by omega)
    have disj : Disjoint H (plus X D) :=
      disjoint_left.mpr fun z hzz => (mem_sdiff.mp (mem_filter.mp (hz hzz)).1).2
    let F := (H ×ˢ V).image (fun zv => zv.1 - zv.2)
    have size : F.card ≤ 8 * V.card := by
      rw [← hh, ← card_product]
      exact card_image_le
    have size' : (F.card : ℝ) ≤ 8 * V.card := by exact_mod_cast size
    obtain ⟨S, hs, hs', test⟩ := popular F (by nlinarith only [size', hv, ml, hl])
    have sub : S ⊆ hits P E X H := by
      intro p hp
      refine mem_filter.mpr ⟨hs hp, ?_⟩
      intro z hzz
      apply he
      have pos : 0 < cv X f z := (mem_filter.mp (hz hzz)).2
      apply ne_of_gt
      apply lt_of_lt_of_le pos
      rw [← sub_nonneg, sparse_diff (hs hp)]
      refine sum_nonneg fun q hq => le_of_not_gt ?_
      apply sparse_exclude (A := fun r => r < 0) hf (lt_irrefl _) hq
      intro j hj
      exact test p hp _ (mem_image_of_mem (fun zv : ℤ × ℤ => zv.1 - zv.2)
        (show (z, j) ∈ H ×ˢ V from mem_product.mpr ⟨hzz, hj⟩))
    exact (not_lt_of_ge ((Nat.mul_le_mul_left 2 (card_le_card sub)).trans (many H hh disj))) hs'
  let Y := plus X D ∪ Z
  have hy : Y.card ≤ m * 6 + 8 :=
    (card_union_le _ _).trans (Nat.add_le_add ((sparse_plus_card X D).trans
      (Nat.mul_le_mul hmx hd)) (zbound.trans (by decide)))
  have ymem (z : ℤ) (h : 0 < cv X f z) : z ∈ Y := by
    by_cases ha : z ∈ plus X D
    · exact mem_union_left _ ha
    have hz : z ∈ plus X C := by
      by_contra hn
      apply h.ne'
      refine sum_eq_zero fun x hxx => hf (z - x) ?_
      exact fun hcx => hn (mem_image.mpr ⟨(x, z - x), mem_product.mpr ⟨hxx, hcx⟩,
        by dsimp; omega⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz, ha⟩, h⟩)
  have hu : (U.card : ℝ) ≤ (100 * (m : ℝ) + 100) * L := by
    rcases small with h | h
    · exact h.trans scale
    · have sub : U ⊆ Y ∪ plus X V := by
        intro z hz
        by_cases hn : z ∈ plus X V
        · exact mem_union_right _ hn
        apply mem_union_left
        apply ymem
        refine sum_pos' (fun x hxx => le_of_not_gt
          (sparse_off (A := fun r => r < 0) hf (lt_irrefl _) hn x hxx)) ?_
        exact ⟨0, hx, by simpa using (mem_filter.mp hz).2⟩
      have b := (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add hy ((sparse_plus_card X V).trans (Nat.mul_le_mul_right V.card hmx))))
      have b' : (U.card : ℝ) ≤ m * 6 + 8 + m * (V.card : ℝ) := by exact_mod_cast b
      have hmul : (m : ℝ) * (V.card : ℝ) ≤ m * L :=
        mul_le_mul_of_nonneg_left h (by positivity)
      nlinarith only [b', hmul, hm', hl, ml]
  refine ⟨lower hu, Y, hy, ?_⟩
  exact fun z hz => ymem z (lt_of_le_of_ne (lower hu z) hz.symm)

theorem bridge {P E : Finset ℤ} {C : Finset ℤ} {v : ℤ → ℝ} {w : ℤ → ℝ}
    (hw : ∀ z, 0 ≤ w z) (hew : ∀ z, w z ≠ 0 → z ∈ E)
    (hr : ∀ z : ℤ, w z = ∑ j ∈ C, v j * (if z-j ∈ P then (1:ℝ) else 0))
    (hneg : ∃ j ∈ C, v j < 0) :
    ∃ f : ℤ → ℝ, (∀ z, z ∉ C → f z = 0) ∧ (∃ z, f z < 0) ∧
      (∀ z, 0 ≤ cv P f z) ∧ (∀ z, cv P f z ≠ 0 → z ∈ E) ∧
      (C.filter (fun j => 0 < f j)) = (C.filter (fun j => 0 < v j)) ∧
      (C.filter (fun j => f j < 0)) = (C.filter (fun j => v j < 0)) := by
  let f : ℤ → ℝ := fun j => if j ∈ C then v j else 0
  have eq (z : ℤ) : cv P f z = w z := by
    rw [cv, hr]
    calc
      _ = ∑ p ∈ P, ∑ j ∈ C, if j = z - p then v j else 0 := by
        refine sum_congr rfl fun p _ => ?_
        simp [f]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        have key (p : ℤ) : j = z - p ↔ p = z - j := by omega
        simp [key]
  obtain ⟨j, hj, h⟩ := hneg
  refine ⟨f, fun z hz => ite_eq_right hz, ⟨j, by simpa [f, hj] using h⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [eq]
    exact hw z
  · intro z
    rw [eq]
    exact hew z
  · exact filter_congr fun i hi => by simp [f, hi]
  · exact filter_congr fun i hi => by simp [f, hi]

theorem cvTerminalSwap (P X : Finset ℤ) (f : ℤ → ℝ) (z : ℤ) :
    cv P (cv X f) z = cv X (cv P f) z := by
  unfold cv
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro p _
  rw [show z - p - x = z - x - p by omega]

theorem cvTerminalMin {X : Finset ℤ} {f : ℤ → ℝ} {x a : ℤ}
    (hx : x ∈ X) (hmin : ∀ y ∈ X, x ≤ y) (ha : ∀ t, t < a → f t = 0) :
    cv X f (a + x) = f a := by
  rw [cv, sum_eq_single_of_mem x hx]
  · rw [add_sub_cancel_right]
  · intro y hy hne
    have := hmin y hy
    apply ha
    omega

theorem cvTerminalMax {X : Finset ℤ} {f : ℤ → ℝ} {x a : ℤ}
    (hx : x ∈ X) (hmax : ∀ y ∈ X, y ≤ x) (ha : ∀ t, a < t → f t = 0) :
    cv X f (a + x) = f a := by
  rw [cv, sum_eq_single_of_mem x hx]
  · rw [add_sub_cancel_right]
  · intro y hy hne
    have := hmax y hy
    apply ha
    omega

theorem cvTerminalCancel {X C J : Finset ℤ} {f u : ℤ → ℝ} (hx : X.Nonempty)
    (hf : ∀ z, z ∉ C → f z = 0) (hu : ∀ z, z ∉ J → u z = 0)
    (heq : ∀ z, cv X u z = cv X f z) : ∀ z, f z = u z := by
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
  have e : cv X (fun t => f t - u t) (a + x) = 0 := by
    rw [cv, sum_sub_distrib]
    exact sub_eq_zero.mpr (heq _).symm
  rw [cvTerminalMin (min'_mem X hx) (min'_le X) lo] at e
  exact (mem_filter.mp (min'_mem D hd)).2 (sub_eq_zero.mp e)

theorem cvTerminalShift {X P Y J K : Finset ℤ} {f : ℤ → ℝ} {p : ℤ}
    (hx : X.Nonempty) (hp : p ∈ P)
    (hy : ∀ z, cv X f z ≠ 0 → z ∈ Y) (hw : ∀ z, 0 ≤ cv P f z)
    (hj : ∀ y ∈ Y, ∀ x ∈ X, y - x ∈ J)
    (hk : ∀ j ∈ J, ∀ l ∈ J, j - l ∈ K)
    (hiso : ∀ a ∈ K, a ≠ 0 → p + a ∉ P) :
    ∀ z, cv X (fun t => if t ∈ J then cv P f (p + t) else 0) z = cv X f z := by
  have middle (z x : ℤ) (hx' : x ∈ X) (h : z - x ∈ J) :
      cv X (cv P f) (p + z) = cv X f z := by
    rw [← cvTerminalSwap, cv, sum_eq_single_of_mem p hp]
    · rw [add_sub_cancel_left]
    · intro q hq hn
      by_contra hq'
      have h' := hj _ (hy _ hq') x hx'
      have hd := hk _ h _ h'
      rw [show z - x - (p + z - q - x) = q - p by omega] at hd
      exact hiso _ hd (by omega) (by rwa [show p + (q - p) = q by omega])
  intro z
  by_cases hz : z ∈ Y
  · obtain ⟨x, hx'⟩ := hx
    rw [← middle z x hx' (hj _ hz _ hx'), cv, cv]
    apply sum_congr rfl
    intro y hy'
    rw [ite_eq_left (hj _ hz _ hy'), show p + (z - y) = p + z - y by omega]
  · have hzero : cv X f z = 0 := by
      by_contra h
      exact hz (hy _ h)
    rw [hzero, cv]
    apply sum_eq_zero
    intro x hx'
    by_cases h : z - x ∈ J
    · rw [ite_eq_left h, show p + (z - x) = p + z - x by omega]
      have hi : cv P f (p + z - x) ≤ cv X (cv P f) (p + z) :=
        single_le_sum (f := fun a => cv P f (p + z - a)) (fun a _ => hw _) hx'
      rw [middle z x hx' h, hzero] at hi
      exact le_antisymm hi (hw _)
    · rw [ite_eq_right h]

theorem terminal {P E X C Y : Finset ℤ} {f : ℤ → ℝ}
    (hx : X.Nonempty) (hf : ∀ z, z ∉ C → f z = 0) (hneg : ∃ z, f z < 0)
    (hw : ∀ z, 0 ≤ cv P f z) (he : ∀ z, cv P f z ≠ 0 → z ∈ E)
    (hg : ∀ z, 0 ≤ cv X f z) (hy : ∀ z, cv X f z ≠ 0 → z ∈ Y) :
    ∃ K J : Finset ℤ, K.card ≤ (Y.card * X.card)^2 ∧ J.card ≤ Y.card * X.card ∧
     ∀ p ∈ P, (∃ a ∈ K, a ≠ 0 ∧ p + a ∈ P) ∧
      ∃ b ∈ J, ∃ c ∈ J, b ≠ c ∧ p + b ∈ E ∧ p + c ∈ E := by
  let J := (Y ×ˢ X).image (fun yx => yx.1 - yx.2)
  let K := (J ×ˢ J).image (fun st => st.1 - st.2)
  have hj (y : ℤ) (h : y ∈ Y) (x : ℤ) (h' : x ∈ X) : y - x ∈ J :=
    mem_image.mpr ⟨(y,x), mem_product.mpr ⟨h,h'⟩, rfl⟩
  have hk (j : ℤ) (h : j ∈ J) (l : ℤ) (h' : l ∈ J) : j - l ∈ K :=
    mem_image.mpr ⟨(j,l), mem_product.mpr ⟨h,h'⟩, rfl⟩
  have jc : J.card ≤ Y.card * X.card := by
    calc
      J.card ≤ (Y ×ˢ X).card := card_image_le
      _ = _ := card_product _ _
  have kc : K.card ≤ (Y.card * X.card)^2 := by
    calc
      K.card ≤ (J ×ˢ J).card := card_image_le
      _ = J.card * J.card := card_product _ _
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul jc jc
  obtain ⟨z, hz⟩ := hneg
  refine ⟨K, J, kc, jc, ?_⟩
  intro p hp
  constructor
  · by_contra! hiso
    let u := fun t => if t ∈ J then cv P f (p + t) else 0
    have hu (t : ℤ) (h : t ∉ J) : u t = 0 := ite_eq_right h
    have heq := cvTerminalShift hx hp hy hw hj hk hiso
    have e : f z = u z := cvTerminalCancel hx hf hu heq z
    have hn : 0 ≤ u z := by
      unfold u
      split
      · exact hw _
      · exact le_rfl
    exact hz.not_ge (e.symm ▸ hn)
  · have hit (y : ℤ) (hn : cv X f y ≠ 0) :
        ∃ x ∈ X, p + (y - x) ∈ E := by
      have hi : cv X f (p + y - p) ≤ cv P (cv X f) (p + y) :=
        single_le_sum (f := fun a => cv X f (p + y - a)) (fun a _ => hg _) hp
      rw [add_sub_cancel_left, cvTerminalSwap] at hi
      by_contra! no
      have hzero : cv X (cv P f) (p + y) = 0 := by
        apply sum_eq_zero
        intro x hx'
        by_contra h
        exact no _ hx' (by rw [show p + (y - x) = p + y - x by omega]; exact he _ h)
      exact hn (le_antisymm (hi.trans hzero.le) (hg _))
    let D := C.filter (fun t => f t ≠ 0)
    have md (t : ℤ) (h : f t ≠ 0) : t ∈ D := by
      exact mem_filter.mpr ⟨by_contra fun ht => h (hf t ht), h⟩
    have hd : D.Nonempty := ⟨z, md z hz.ne⟩
    let a := D.min' hd
    let b := D.max' hd
    let x := X.min' hx
    let y := X.max' hx
    have lo (t : ℤ) (h : t < a) : f t = 0 := by
      by_contra hne
      exact h.not_ge (min'_le D t (md _ hne))
    have up (t : ℤ) (h : b < t) : f t = 0 := by
      by_contra hne
      exact h.not_ge (le_max' D t (md _ hne))
    have hl : cv X f (a+x) = f a := cvTerminalMin (min'_mem X hx) (min'_le X) lo
    have hr : cv X f (b+y) = f b := cvTerminalMax (max'_mem X hx) (le_max' X) up
    have ha : cv X f (a+x) ≠ 0 := hl.trans_ne (mem_filter.mp (min'_mem D hd)).2
    have hb : cv X f (b+y) ≠ 0 := hr.trans_ne (mem_filter.mp (max'_mem D hd)).2
    have az : a < z := by
      apply lt_of_le_of_ne (min'_le D z (md z hz.ne))
      intro h
      have hn : 0 ≤ f a := hl ▸ hg _
      exact hz.not_ge (h ▸ hn)
    have zb : z ≤ b := le_max' D z (md z hz.ne)
    obtain ⟨s, hs, es⟩ := hit _ ha
    obtain ⟨t, ht, et⟩ := hit _ hb
    have xl : x ≤ s := min'_le X s hs
    have yr : t ≤ y := le_max' X t ht
    exact ⟨_, hj _ (hy _ ha) _ hs, _, hj _ (hy _ hb) _ ht, by omega, es, et⟩

theorem terminalCount {P E K J : Finset ℤ} {m : ℕ} {N L δ : ℝ}
    (hm : 2 ≤ m) (hn : 0 < N) (hl : 1 ≤ L)
    (hs : Box P E N L δ m)
    (hk : K.card ≤ (bound m)^2) (hj : J.card ≤ bound m)
    (hc : ∀ p ∈ P, (∃ a ∈ K, a ≠ 0 ∧ p + a ∈ P) ∧
      ∃ b ∈ J, ∃ c ∈ J, b ≠ c ∧ p + b ∈ E ∧ p + c ∈ E) :
    (P.card : ℝ)*L^(7:ℝ) ≤ ((bound m:ℝ)^4)*(N*L^δ) := by
  let T := (K ×ˢ (J ×ˢ J)).filter (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ t.2.2)
  let U := fun t : ℤ × ℤ × ℤ => hits P E {0,t.1} {t.2.1,t.2.2}
  have cap : T.card ≤ (bound m)^4 := by
    calc
      T.card ≤ (K ×ˢ (J ×ˢ J)).card := card_filter_le _ _
      _ = K.card * (J.card * J.card) := by rw [card_product, card_product]
      _ ≤ (bound m)^2 * (bound m * bound m) :=
        Nat.mul_le_mul hk (Nat.mul_le_mul hj hj)
      _ = _ := by ring
  have cover : P ⊆ T.biUnion U := by
    intro p hp
    obtain ⟨⟨a, ha, ha0, hpa⟩, b, hb, c, hc', hbc, hpb, hpc⟩ := hc p hp
    have ht : (a,b,c) ∈ T := mem_filter.mpr
      ⟨mem_product.mpr ⟨ha, mem_product.mpr ⟨hb,hc'⟩⟩, ha0, hbc⟩
    refine mem_biUnion.mpr ⟨_, ht, ?_⟩
    change p ∈ hits P E {0,a} {b,c}
    simp [hits, roots, hp, hpa, hpb, hpc]
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have part (t : ℤ × ℤ × ℤ) (ht : t ∈ T) : ((U t).card : ℝ)*L^(7:ℝ) ≤ N*L^δ := by
    obtain ⟨ha,hbc⟩ := (mem_filter.mp ht).2
    have cx : ({0,t.1} : Finset ℤ).card = 2 := card_pair_eq_two_iff.mpr ha.symm
    have cy : ({t.2.1,t.2.2} : Finset ℤ).card = 2 := card_pair_eq_two_iff.mpr hbc
    have h := hs {0,t.1} {t.2.1,t.2.2} (by simp) (cx.le.trans hm) (by omega)
    rw [cx, cy, show (3:ℝ)*(↑(2:ℕ):ℝ)+(↑(2:ℕ):ℝ)/2 = 7 by norm_num] at h
    exact h
  have hc' : P.card ≤ ∑ t ∈ T, (U t).card :=
    (card_le_card cover).trans card_biUnion_le
  calc
    (P.card : ℝ)*L^(7:ℝ) ≤ (∑ t ∈ T, ((U t).card : ℝ))*L^(7:ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (Real.rpow_pos_of_pos hpos _).le
    _ = ∑ t ∈ T, ((U t).card : ℝ)*L^(7:ℝ) := sum_mul _ _ _
    _ ≤ ∑ _t ∈ T, N*L^δ := sum_le_sum part
    _ = (T.card : ℝ)*(N*L^δ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cap)
      (mul_nonneg hn.le (Real.rpow_pos_of_pos hpos _).le)

theorem obstruction {P E D C : Finset ℤ} {v w : ℤ → ℝ}
    {N L η δ ε : ℝ} {m : ℕ}
    (hn : 0 < N) (hl : 1 ≤ L) (hδ : 0 < δ) (hd1 : δ ≤ 1)
    (he : 3*δ ≤ ε) (he' : 2*δ ≤ η) (hη : 2*η < 1)
    (hm : 2 ≤ m) (hm' : 4 ≤ (m:ℝ)*δ)
    (hlg : 10000 * ((m:ℝ)+1) ≤ L^δ) (hlb : (bound m:ℝ)^4 ≤ L^δ)
    (hs : Box P E N L δ m)
    (hd : D.card ≤ 6) (hD : ∀ a ∈ D, ∀ p ∈ P, p+a ∈ E)
    (hp : N < (P.card : ℝ) * L^((7:ℝ)-ε))
    (hw : ∀ z, 0 ≤ w z) (hew : ∀ z, w z ≠ 0 → z ∈ E)
    (hr : ∀ z : ℤ, w z = ∑ j ∈ C, v j * (if z-j ∈ P then (1:ℝ) else 0))
    (hneg : ∃ j ∈ C, v j < 0) :
    L^((3:ℝ)+D.card/2-η) ≤ ((C.filter fun j => 0 < v j).card:ℝ) ∧
    L^((3:ℝ)+D.card/2-η) ≤ ((C.filter fun j => v j < 0).card:ℝ) := by
  obtain ⟨f,hf,hfn,hw',hew',ecp,ecn⟩ := bridge hw hew hr hneg
  rw [← ecp,← ecn]
  obtain ⟨X,hx,hxm,hwx,hrx,hmax⟩ := grow hn hl he (by omega) hm' hd hD hs hp
  have h2 : 2 ≤ L^δ := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have a : 1 ≤ L^((3:ℝ)+D.card/2-η) :=
    Real.one_le_rpow hl (by linarith [Nat.cast_nonneg (α := ℝ) D.card])
  by_contra h
  have ht := not_and_or.mp h
  have b := popular hxm hd hrx hl hδ hd1 he' hlg hmax
  have u := max_many hn hl hδ h2 hd hD hs hx hxm hwx
  obtain ⟨hg,Y,hY,hy⟩ := sparse (by omega) hx hxm hd a hf hw' hew'
    (ht.imp (fun x => (lt_of_not_ge x).le) (fun x => (lt_of_not_ge x).le)) b u
  obtain ⟨K,J,hk,hj,hc⟩ := terminal ⟨0,hx⟩ hf hfn hw' hew' hg hy
  have hb : Y.card * X.card ≤ bound m := Nat.mul_le_mul hY hxm
  exact noSmallTerminal hn hl he hδ hlb hp
    (terminalCount hm hn hl hs (hk.trans (Nat.pow_le_pow_left hb _)) (hj.trans hb) hc)


open Filter

/-- GC07, uniform over the finitely many sizes used in the weighted argument. -/
lemma boxes (m : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1024 ≤ n → Even n →
    let L := Real.log n
    let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
    let A := I.filter Nat.Prime
    let B := I.filter fun x => (n-x).Prime
    let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
    ∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
    ∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
    let E := U \ (A ∪ P ∪ Q)
    Box (P.image fun p : ℕ => (p:ℤ)) (E.image fun e : ℕ => (e:ℤ)) n L δ m := by
  have boundOne (i u : ℕ) (hi : 0 < i) :
      ∀ᶠ n : ℕ in atTop, 1024 ≤ n → Even n →
      let L := Real.log n
      let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
      let A := I.filter Nat.Prime
      let B := I.filter fun x => (n-x).Prime
      let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
      ∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
      ∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
      let E := U \ (A ∪ P ∪ Q)
      ∀ X Y : Finset ℤ, X.card = i → Y.card = u →
      ((hits (P.image fun p : ℕ => (p:ℤ)) (E.image fun e : ℕ => (e:ℤ)) X Y).card:ℝ) *
        L^((3:ℝ)*X.card+(Y.card:ℝ)/2) ≤ n * L^δ := by
    obtain ⟨n₀, hs⟩ := Conjectures.TriangleLogSaving.Gc07 i u 0 hi
      (Nat.zero_le _) δ hd
    filter_upwards [eventually_ge_atTop n₀] with n hn
    intro hn1 hn2 L I A B U P Q hp hpa hpq hdq s hs' htr E X Y hX hY
    have h := hs n hn hn1 hn2 P Q hp hpa hpq hdq s hs' htr X Y ∅
      hX hY card_empty (empty_subset _)
    dsimp only at h
    have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [Nat.cast_zero, add_zero, Real.rpow_sub hL, ← mul_div_assoc,
      div_le_iff₀ (Real.rpow_pos_of_pos hL δ)] at h
    rw [hX,hY]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_)
      (Real.rpow_pos_of_pos hL _).le) h
    apply card_le_card_of_injOn Int.toNat
    · intro z hz
      obtain ⟨hz, hy⟩ := mem_filter.mp hz
      obtain ⟨hpz, hx⟩ := mem_filter.mp hz
      obtain ⟨p, hpp, rfl⟩ := mem_image.mp hpz
      rw [Int.toNat_natCast]
      rw [Finset.mem_coe, @Finset.mem_filter]
      refine ⟨mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_, ?_, ?_⟩
      · exact (mem_Icc.mp (mem_filter.mp (mem_filter.mp (hpa hpp)).1).1).2
      · intro a ha
        obtain ⟨q,hq,heq⟩ := mem_image.mp (hx a ha)
        exact ⟨q,hq,heq.symm⟩
      · intro a ha
        obtain ⟨q,hq,heq⟩ := mem_image.mp (hy a ha)
        exact ⟨q,hq,heq.symm⟩
      · intro a ha
        exact (notMem_empty a ha).elim
    · intro z hz t ht heq
      obtain ⟨p,_,rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hz).1).1
      obtain ⟨q,_,rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp ht).1).1
      simpa using congrArg (fun a : ℕ => (a:ℤ)) heq
  have ev := fun i (hi : i ∈ Icc 1 m) =>
    (eventually_all_finset (Icc 0 (m*6+8))).mpr
      (fun u _ => boundOne i u (mem_Icc.mp hi).1)
  filter_upwards [(eventually_all_finset _).mpr ev] with n hn
  intro h1 h2 L I A B U P Q hp hpa hpq hdq s hs' htr E X Y hx hX hY
  exact hn X.card (mem_Icc.mpr ⟨card_pos.mpr ⟨0,hx⟩,hX⟩)
    Y.card (mem_Icc.mpr ⟨Nat.zero_le _,hY⟩) h1 h2 P Q hp hpa hpq hdq s hs' htr X Y rfl rfl


end GB6
end

open Filter


theorem Conjectures.TriangleLogSaving.Gb06 : (open scoped Classical in
∀ η : ℝ, 0 < η → 2*η < 1 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
∀ D : Finset ℤ, D.card ≤ 6 → (∀ j ∈ D, ∀ p ∈ Pz, p+j ∈ Ez) →
let h := (3:ℝ) + (D.card:ℝ)/2
(n:ℝ) < P.card * L^((7:ℝ)-ε) →
∀ w : ℕ → ℝ, (∀ x ∈ E, 0 ≤ w x) →
 ∀ C v, rep w C v → (∃ j ∈ C, v j < 0) →
 L^(h-η) ≤ ((C.filter fun j => 0 < v j).card:ℝ) ∧
 L^(h-η) ≤ ((C.filter fun j => v j < 0).card:ℝ)) := by
  classical
  intro η ηp ηs ε εp
  let δ := min (η/2) (ε/3)
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have hdη : 2*δ ≤ η := by linarith [show δ ≤ η/2 from min_le_left _ _]
  have hde : 3*δ ≤ ε := by linarith [show δ ≤ ε/3 from min_le_right _ _]
  have hd1 : δ ≤ 1 := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (4/δ)
  have h4 := (div_lt_iff₀ hd).mp hm
  have hm2 : 2 ≤ m := by
    by_contra! h
    have b : (m:ℝ) < 2 := by exact_mod_cast h
    nlinarith
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ll := (tendsto_rpow_atTop hd).comp lim
  apply eventually_atTop.mp
  filter_upwards [GB6.boxes m δ hd, lim.eventually (eventually_ge_atTop 1),
    ll.eventually (eventually_ge_atTop (10000 * ((m:ℝ)+1))),
    ll.eventually (eventually_ge_atTop ((GB6.bound m:ℝ)^4))] with n hn hL hlarge hb
  intro hmin hev L I A B U P Q hp hpa hpq hqa s hs heq E cv ind Pz Ez ext rep
    D hD htr h hp' w hw C v hr hv
  have ep : Pz = P.image (fun p : ℕ => (p:ℤ)) := by
    ext z
    simp [Pz]
  have ee : Ez = E.image (fun e : ℕ => (e:ℤ)) := by
    ext z
    simp [Ez]
  have hc : Pz.card = P.card := by
    rw [ep]
    exact Finset.card_image_of_injective P Nat.cast_injective
  have hBox : GB6.Box Pz Ez n L δ m := by
    rw [ep,ee]
    exact hn hmin hev P Q hp hpa hpq hqa s hs heq
  refine GB6.obstruction (P := Pz) (E := Ez) (D := D) (w := ext w)
    (show 0 < (n:ℝ) by exact_mod_cast (show 0 < n by omega)) hL hd hd1 hde hdη ηs
    hm2 h4.le hlarge hb hBox hD htr ?_ ?_ ?_ hr hv
  · rw [hc]
    exact hp'
  · intro z
    change 0 ≤ (if z ∈ Ez then w z.toNat else 0)
    split
    · rename_i hz
      have ht : ∃ a ∈ E, (a:ℤ) = z := by simpa [Ez] using hz
      obtain ⟨a,ha,rfl⟩ := ht
      rw [Int.toNat_natCast]
      exact hw a ha
    · exact le_rfl
  · intro z hz
    by_contra hno
    exact hz (by simp [ext, hno])
