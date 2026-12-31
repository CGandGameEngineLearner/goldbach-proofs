import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic

namespace GZ04

private def twoMirrors (W : Finset ℤ) (x y : ℤ) : Finset ℤ :=
  W.filter fun w => x - w ∈ W ∧ y - w ∈ W

private theorem twoMirrors_lt (W : Finset ℤ) (M : ℕ)
    (hM : ∀ d : ℤ, 0 < d → (W.filter fun x => x + d ∈ W).card ≤ M)
    (x y : ℤ) (hxy : x < y) : (twoMirrors W x y).card ≤ M := by
  refine le_trans ?_ (hM (y - x) (by omega))
  refine Finset.card_le_card_of_injOn (fun w => x - w) ?_ ?_
  · intro w hw
    obtain ⟨_, hx, hy⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hx, by
      change (x - w) + (y - x) ∈ W
      rw [show (x - w) + (y - x) = y - w by omega]
      exact hy⟩
  · intro w _ z _ h
    change x - w = x - z at h
    omega

private theorem twoMirrors_bound (W : Finset ℤ) (M : ℕ)
    (hM : ∀ d : ℤ, 0 < d → (W.filter fun x => x + d ∈ W).card ≤ M)
    (x y : ℤ) (hxy : x ≠ y) : (twoMirrors W x y).card ≤ M := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact twoMirrors_lt W M hM x y h
  · have he : twoMirrors W x y = twoMirrors W y x := by
      ext w
      simp only [twoMirrors, Finset.mem_filter, and_comm]
    rw [he]
    exact twoMirrors_lt W M hM y x h

theorem counting (A W : Finset ℤ) (s : ℤ) (M : ℕ)
    (hne : A.Nonempty)
    (hasym : ∀ c : ℤ, ∃ a ∈ A, c - a ∉ A)
    (href : ∀ w ∈ W, ∀ a ∈ A, ∃ b ∈ A, a + b + s - w ∈ W)
    (hM : ∀ d : ℤ, 0 < d → (W.filter fun x => x + d ∈ W).card ≤ M) :
    W.card ≤ A.card ^ 2 * M := by
  let u := A.min' hne
  let v := A.max' hne
  have hu : u ∈ A := A.min'_mem hne
  have hv : v ∈ A := A.max'_mem hne
  obtain ⟨a, ha, ha'⟩ := hasym (u + v)
  let C := fun p : ℤ × ℤ =>
    if p.1 = v then twoMirrors W (u + v + s) (a + p.2 + s)
    else twoMirrors W (u + p.1 + s) (v + p.2 + s)
  have hc : W ⊆ (A ×ˢ A).biUnion C := by
    intro w hw
    obtain ⟨b, hb, hw₁⟩ := href w hw u hu
    by_cases he : b = v
    · subst b
      obtain ⟨d, hd, hw₂⟩ := href w hw a ha
      refine Finset.mem_biUnion.mpr ⟨(v, d), Finset.mem_product.mpr ⟨hv, hd⟩, ?_⟩
      change (w ∈ if v = v then twoMirrors W (u + v + s) (a + d + s) else _)
      rw [ite_eq_left rfl]
      exact Finset.mem_filter.mpr ⟨hw, hw₁, hw₂⟩
    · obtain ⟨d, hd, hw₂⟩ := href w hw v hv
      refine Finset.mem_biUnion.mpr ⟨(b, d), Finset.mem_product.mpr ⟨hb, hd⟩, ?_⟩
      change (w ∈ if b = v then _ else twoMirrors W (u + b + s) (v + d + s))
      rw [ite_eq_right he]
      exact Finset.mem_filter.mpr ⟨hw, hw₁, hw₂⟩
  have hcard : ∀ p ∈ A ×ˢ A, (C p).card ≤ M := by
    intro p hp
    obtain ⟨hb, hd⟩ := Finset.mem_product.mp hp
    dsimp only [C]
    split
    · apply twoMirrors_bound W M hM
      intro he
      apply ha'
      rw [show u + v - a = p.2 by omega]
      exact hd
    · have hb' : p.1 ≤ v := A.le_max' _ hb
      have hd' : u ≤ p.2 := A.min'_le _ hd
      apply twoMirrors_lt W M hM
      omega
  calc
    W.card ≤ ((A ×ˢ A).biUnion C).card := Finset.card_le_card hc
    _ ≤ (A ×ˢ A).card * M := Finset.card_biUnion_le_card_mul _ _ _ hcard
    _ = A.card ^ 2 * M := by rw [Finset.card_product, Nat.pow_two]

end GZ04

namespace GZ04

private def lag (U V : Finset ℤ) (d : ℤ) :=
  (U.filter fun x => x + d ∈ V).card

private theorem shift_bij (s : ℤ) : Function.Bijective (fun x : ℤ => x + s) := by
  constructor
  · intro x y h
    change x + s = y + s at h
    omega
  · intro x
    exact ⟨x-s, by change x-s+s = x; omega⟩

private theorem lag_flip (U V : Finset ℤ) (d : ℤ) :
    lag U V d = lag V U (-d) := by
  unfold lag
  apply Finset.card_bijective _ (shift_bij d)
  intro x
  simp only [Finset.mem_filter]
  rw [show x + d + -d = x by omega, and_comm]

private theorem lag_union (U V W : Finset ℤ) (d : ℤ) (h : Disjoint U V) :
    lag (U ∪ V) W d = lag U W d + lag V W d := by
  unfold lag
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

private theorem lag_expand (U W : Finset ℤ) (d : ℤ) (h : Disjoint U W) :
    lag (U ∪ W) (U ∪ W) d =
      lag U U d + lag W W d + (lag U W d + lag U W (-d)) := by
  rw [lag_union U W _ _ h, lag_flip U (U ∪ W), lag_flip W (U ∪ W),
    lag_union U W _ _ h, lag_union U W _ _ h,
    lag_flip U U (-d), lag_flip W U (-d), lag_flip W W (-d), neg_neg]
  omega

private theorem lag_period (f : ℤ → ℕ) (s : ℤ) (hs : s ≠ 0)
    (hzero : f 0 = f s) (hp : ∀ d : ℤ, 0 < d → f d + f (-d) = f (s+d) + f (s-d))
    (U : Finset ℤ) (hf : ∀ d, f d ≠ 0 → d ∈ U) :
    ∀ d, f d = f (s-d) := by
  have he (d : ℤ) : f d + f (-d) = f (s+d) + f (s-d) := by
    rcases lt_trichotomy 0 d with h | h | h
    · exact hp d h
    · subst d
      simp [hzero]
    · have := hp (-d) (by omega)
      rw [neg_neg, show s + -d = s-d by omega, show s - -d = s+d by omega] at this
      omega
  have period (d : ℤ) : f d = f (s-d) ↔ f (s+d) = f (s-(s+d)) := by
    rw [show s-(s+d) = -d by omega]
    have := he d
    omega
  let bad := (U ∪ U.image (fun x => s-x)).filter fun x => f x ≠ f (s-x)
  have mem (d : ℤ) : d ∈ bad ↔ f d ≠ f (s-d) := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    by_cases h0 : f d = 0
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨s-d, hf _ (by omega), by omega⟩))
    exact Finset.mem_union.mpr (.inl (hf _ h0))
  intro d
  by_contra h
  have hn : bad.Nonempty := ⟨d, (mem d).mpr h⟩
  let x := bad.max' hn
  have hx := (mem x).mp (bad.max'_mem hn)
  by_cases hpos : 0 < s
  · have hb := bad.le_max' _ ((mem (s+x)).mpr (mt (period x).mpr hx))
    change s+x ≤ x at hb
    omega
  · have hx' := period (x-s)
    rw [show s+(x-s) = x by omega] at hx'
    have hb := bad.le_max' _ ((mem (x-s)).mpr (mt hx'.mp hx))
    change x-s ≤ x at hb
    omega

theorem mixed (A B W : Finset ℤ) (s : ℤ) (hs : s ≠ 0) (ha : Disjoint A W)
    (hb : Disjoint B W) (ht : ∀ x : ℤ, x ∈ A ↔ x+s ∈ B)
    (hr : ∀ d : ℤ, 0 < d → ((A ∪ W).filter fun x => x+d ∈ A ∪ W).card =
      ((B ∪ W).filter fun x => x+d ∈ B ∪ W).card) :
    ∀ d : ℤ, (A.filter fun a => d + a ∈ W).card =
      (A.filter fun a => a + s - d ∈ W).card := by
  have self (d : ℤ) : lag A A d = lag B B d := by
    unfold lag
    apply Finset.card_bijective _ (shift_bij s)
    intro x
    simp only [Finset.mem_filter]
    rw [show x+s+d = x+d+s by omega, ← ht x, ← ht (x+d)]
  have other (d : ℤ) : lag A W (s+d) = lag B W d := by
    unfold lag
    apply Finset.card_bijective _ (shift_bij s)
    intro x
    simp only [Finset.mem_filter]
    rw [show x+s+d = x+(s+d) by omega, ← ht x]
  have zero (V : Finset ℤ) (h : Disjoint V W) : lag V W 0 = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hv, hw⟩ := Finset.mem_filter.mp hx
    rw [add_zero] at hw
    exact Finset.disjoint_left.mp h hv hw
  have hzero : lag A W 0 = lag A W s := by
    have e := other 0
    rw [add_zero] at e
    rw [e, zero A ha, zero B hb]
  have hp (d : ℤ) (hd : 0 < d) :
      lag A W d + lag A W (-d) = lag A W (s+d) + lag A W (s-d) := by
    have e : lag (A ∪ W) (A ∪ W) d = lag (B ∪ W) (B ∪ W) d := hr d hd
    rw [lag_expand A W d ha, lag_expand B W d hb, self d, ← other d, ← other (-d),
      show s + -d = s-d by omega] at e
    omega
  let U := (W ×ˢ A).image fun p => p.1-p.2
  have hf (d : ℤ) (hd : lag A W d ≠ 0) : d ∈ U := by
    obtain ⟨a, hm⟩ := Finset.card_ne_zero.mp hd
    obtain ⟨hA, hW⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_image.mpr ⟨(a+d,a), Finset.mem_product.mpr ⟨hW,hA⟩,
      by change a+d-a = d; omega⟩
  intro d
  have e := lag_period (lag A W) s hs hzero hp U hf d
  unfold lag at e
  simpa only [add_comm d, add_sub_assoc] using e

end GZ04

namespace GZ04

lemma symmetric (A W : Finset ℤ) (s c : ℤ) (hne : A.Nonempty)
    (hc : ∀ a ∈ A, c - a ∈ A)
    (hm : ∀ d : ℤ, (A.filter fun a => d + a ∈ W).card =
      (A.filter fun a => a + s - d ∈ W).card) :
    ∀ w : ℤ, w ∈ W ↔ c + s - w ∈ W := by
  let B := (W ∪ W.image (fun y => c+s-y)).filter fun x => ¬(x ∈ W ↔ c+s-x ∈ W)
  have hB : ∀ x : ℤ, ¬(x ∈ W ↔ c+s-x ∈ W) → x ∈ B := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hx⟩
    by_cases h : x ∈ W
    · exact Or.inl h
    · have h' : c+s-x ∈ W := by
        by_contra hn
        exact hx (iff_of_false h hn)
      exact Or.inr (Finset.mem_image.mpr ⟨c+s-x, h', by omega⟩)
  intro w
  by_contra hw
  have hb : B.Nonempty := ⟨w, hB w hw⟩
  let x := B.min' hb
  let m := A.max' hne
  let d := x - m
  have hmA : m ∈ A := A.max'_mem hne
  have hmin : ∀ a ∈ A, a ≠ m → (d+a ∈ W ↔ c+s-(d+a) ∈ W) := by
    intro a ha ham
    by_contra hh
    have hax : x ≤ d+a := B.min'_le _ (hB _ hh)
    have hma : a ≤ m := A.le_max' _ ha
    omega
  let U := A.filter fun a => d+a ∈ W
  let V := A.filter fun a => c+s-(d+a) ∈ W
  have hcard : U.card = V.card := by
    refine (hm d).trans ?_
    refine Finset.card_bij' (fun a _ => c-a) (fun a _ => c-a) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha, hw'⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hc a ha, by
        rw [show c+s-(d+(c-a)) = a+s-d by omega]
        exact hw'⟩
    · intro a ha
      obtain ⟨ha, hw'⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hc a ha, by
        rw [show c-a+s-d = c+s-(d+a) by omega]
        exact hw'⟩
    · intro a _
      omega
    · intro a _
      omega
  have huv : U = V := by
    by_cases hmu : m ∈ U
    · symm
      refine Finset.eq_of_subset_of_card_le ?_ hcard.le
      intro a ha
      by_cases ham : a = m
      · exact ham.symm ▸ hmu
      obtain ⟨ha, hy⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha, (hmin a ha ham).mpr hy⟩
    · refine Finset.eq_of_subset_of_card_le ?_ hcard.ge
      intro a ha
      have ham : a ≠ m := by rintro rfl; exact hmu ha
      obtain ⟨ha, hy⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha, (hmin a ha ham).mp hy⟩
  have hbad : ¬(x ∈ W ↔ c+s-x ∈ W) := (Finset.mem_filter.mp (B.min'_mem hb)).2
  apply hbad
  have hx : m ∈ U ↔ m ∈ V := by rw [huv]
  simpa only [U, V, Finset.mem_filter, hmA, true_and, show d+m=x by omega] using hx

end GZ04

namespace GZ04

private def natImage (S : Finset ℕ) := S.image (fun a : ℕ => (a : ℤ))

private theorem natImage_card (S : Finset ℕ) : (natImage S).card = S.card :=
  Finset.card_image_of_injective _ (by intro a b e; exact Int.ofNat_inj.mp e)

private theorem natImage_count (S : Finset ℕ) (d : ℤ) (hd : 0 < d) :
    ((natImage S).filter fun x => x + d ∈ natImage S).card =
      (S.filter fun x => x + d.toNat ∈ S).card := by
  unfold natImage
  rw [Finset.filter_image, Finset.card_image_of_injective _ (by intro a b e; exact Int.ofNat_inj.mp e)]
  congr 1
  apply Finset.filter_congr
  intro a _
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp h
    rw [show a + d.toNat = b by omega]
    exact hb
  · intro h
    exact Finset.mem_image.mpr ⟨a+d.toNat, h, by omega⟩

end GZ04

open GZ04

theorem Conjectures.TriangleLogSaving.Gz04 : (open scoped Classical in
let R := fun (S : Finset ℕ) (d : ℕ) => (S.filter fun x => x+d ∈ S).card
let cong := fun S T : Finset ℕ => ∃ a : ℤ, ∃ s : ℤ,
   (s=1 ∨ s= -1) ∧ (∀ x : ℤ, (∃ y ∈ S, x = a+s*(y:ℤ)) ↔ ∃ z ∈ T, x = (z:ℤ))
let trans := fun (X Y : Finset ℕ) (s : ℤ) =>
    ∀ z : ℤ, (∃ x ∈ X, z = (x:ℤ)+s) ↔ (∃ y ∈ Y, z = (y:ℤ))
let move := fun (S T : Finset ℕ) => ∃ s : ℤ, s ≠ 0 ∧ trans (S \ T) (T \ S) s
∀ S T : Finset ℕ, S.card = T.card → ¬ cong S T →
 (∀ d : ℕ, 0 < d → R S d = R T d) →
 move S T →
 let W := S ∩ T
 let r := (S \ T).card
 ∀ M : ℕ, (∀ d : ℕ, 0 < d → R W d ≤ M) → W.card ≤ r^2*M) := by
  classical
  intro R cong trans move S T hcard hn hr hm
  obtain ⟨s, hs, ht⟩ := hm
  intro W₀ r M hM
  let A := natImage (S \ T)
  let B := natImage (T \ S)
  let W := natImage (S ∩ T)
  have hS : A ∪ W = natImage S := by
    unfold A W natImage
    rw [← Finset.image_union, Finset.sdiff_union_inter]
  have hT : B ∪ W = natImage T := by
    unfold B W natImage
    rw [Finset.inter_comm S T, ← Finset.image_union, Finset.sdiff_union_inter]
  have ha : Disjoint A W :=
    (Finset.disjoint_image (f := fun a : ℕ => (a : ℤ)) (by intro a b e; exact Int.ofNat_inj.mp e)).mpr (Finset.disjoint_sdiff_inter S T)
  have hb : Disjoint B W := by
    unfold W
    rw [Finset.inter_comm S T]
    exact (Finset.disjoint_image (f := fun a : ℕ => (a : ℤ)) (by intro a b e; exact Int.ofNat_inj.mp e)).mpr (Finset.disjoint_sdiff_inter T S)
  have hne : A.Nonempty := by
    by_contra h
    have hsub : S ⊆ T := by
      intro a hS₁
      by_contra hT₁
      exact h ⟨a, Finset.mem_image.mpr ⟨a, Finset.mem_sdiff.mpr ⟨hS₁, hT₁⟩, rfl⟩⟩
    have he := Finset.eq_of_subset_of_card_le hsub hcard.ge
    apply hn
    refine ⟨0, 1, Or.inl rfl, ?_⟩
    intro x
    simp only [he, one_mul, zero_add]
  have htrans : ∀ x : ℤ, x ∈ A ↔ x+s ∈ B := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, ha₁, ea⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb₁, eb⟩ := (ht (x+s)).mp ⟨a, ha₁, by omega⟩
      exact Finset.mem_image.mpr ⟨b, hb₁, eb.symm⟩
    · intro hx
      obtain ⟨b, hb₁, eb⟩ := Finset.mem_image.mp hx
      obtain ⟨a, ha₁, ea⟩ := (ht (x+s)).mpr ⟨b, hb₁, eb.symm⟩
      exact Finset.mem_image.mpr ⟨a, ha₁, by omega⟩
  have hmix := mixed A B W s hs ha hb htrans (by
    intro d hd
    rw [hS, hT, natImage_count S d hd, natImage_count T d hd]
    exact hr d.toNat (by omega))
  have href : ∀ w ∈ W, ∀ a ∈ A, ∃ b ∈ A, a + b + s - w ∈ W := by
    intro w hw a haa
    have hpos : 0 < (A.filter fun t => w - a + t ∈ W).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haa, by simpa only [sub_add_cancel] using hw⟩⟩
    rw [hmix (w-a)] at hpos
    obtain ⟨b, hb₁⟩ := Finset.card_pos.mp hpos
    obtain ⟨hb₂, hb₃⟩ := Finset.mem_filter.mp hb₁
    refine ⟨b, hb₂, ?_⟩
    rw [show a + b + s - w = b + s - (w-a) by omega]
    exact hb₃
  have hasym : ∀ c : ℤ, ∃ a ∈ A, c - a ∉ A := by
    intro c
    by_contra h
    have hc : ∀ a ∈ A, c - a ∈ A := by
      intro a haa
      by_contra hh
      exact h ⟨a, haa, hh⟩
    have hw := symmetric A W s c hne hc hmix
    have heq : ∀ x : ℤ, x ∈ natImage S ↔ c + s - x ∈ natImage T := by
      intro x
      rw [← hS, ← hT, Finset.mem_union, Finset.mem_union, ← hw x]
      have hf : x ∈ A ↔ c+s-x ∈ B := by
        rw [show c+s-x=c-x+s by omega, ← htrans]
        constructor
        · exact hc x
        · intro hxa
          have hy := hc _ hxa
          rwa [show c - (c - x) = x by omega] at hy
      rw [hf]
    apply hn
    refine ⟨c+s, -1, Or.inr rfl, ?_⟩
    intro x
    constructor
    · rintro ⟨y, hy, ey⟩
      have hzt := (heq y).mp (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      obtain ⟨z, hz, ez⟩ := Finset.mem_image.mp hzt
      refine ⟨z, hz, ?_⟩
      omega
    · rintro ⟨z, hz, ez⟩
      have hzs := (heq (c+s-x)).mpr (Finset.mem_image.mpr ⟨z, hz, by omega⟩)
      obtain ⟨y, hy, ey⟩ := Finset.mem_image.mp hzs
      refine ⟨y, hy, ?_⟩
      omega
  have hbound := counting A W s M hne hasym href (by
    intro d hd
    rw [natImage_count _ d hd]
    exact hM d.toNat (by omega))
  unfold A W at hbound
  rw [natImage_card, natImage_card] at hbound
  exact hbound
