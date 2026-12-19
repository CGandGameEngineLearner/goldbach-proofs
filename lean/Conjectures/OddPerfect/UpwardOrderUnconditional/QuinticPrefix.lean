import Conjectures.OddPerfect.UpwardOrderUnconditional.QuinticCut

namespace UpwardOrder.Quintic.Layer
open Finset
open scoped Classical
noncomputable section
variable (L : Layer)

/-- The crossing toll includes the original external edges entering the cut. -/
def toll (S T : Finset ℕ) :=
  (∑ x ∈ S, 4 * L.ext x) + (∑ z ∈ T, L.price z * L.ext z) + L.enter S T

def lowerClosed (S T : Finset ℕ) : Prop :=
  (∀ x ∈ S, ∀ z ∈ L.D, 0 < L.m x z → z ∈ T) ∧
  (∀ z ∈ T, ∀ x ∈ L.A, 0 < L.m z x → x ∈ S)

def straddlers (S T : Finset ℕ) :=
  (L.pairs \ S).filter fun y => ∀ z ∈ L.D, 0 < L.m y z → z ∈ T

variable {L} {err : ℕ}

theorem sum_marks (S T : Finset ℕ) : (∑ x ∈ S, mark T x) = (S ∩ T).card := by
  unfold mark
  rw [← sum_filter, filter_mem_eq_inter]
  simp

theorem lowerClosed.no_exit {S T : Finset ℕ} (hc : L.lowerClosed S T) : L.leave S T = 0 := by
  unfold leave block
  apply Nat.add_eq_zero_iff.mpr
  constructor
  · refine sum_eq_zero fun z hz => sum_eq_zero fun x hx => ?_
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have he := Nat.eq_zero_of_not_pos fun hp => hn (hc.2 z hz x hx hp)
    simp [toA,he]
  · refine sum_eq_zero fun x hx => sum_eq_zero fun z hz => ?_
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    have he := Nat.eq_zero_of_not_pos fun hp => hn (hc.1 x hx z hz hp)
    simp [toD,he]

/-- The cut receives its own error allowance k for singles whose
assigned column is missing inside the cut. -/
theorem closed_bound (h : L.Valid err) {S T : Finset ℕ} (hs : S ⊆ L.A) (ht : T ⊆ L.D)
    (hc : L.lowerClosed S T) {k : ℕ}
    (hk : (S ∩ L.singles).card ≤ (T ∩ L.outsideGJ).card + k) :
    L.toll S T + (∑ x ∈ S, (L.aout x - 2)) + 2 * (∑ x ∈ S, L.extra x) +
      3 * (S ∩ L.singles).card ≤
      2 * (S ∩ L.pairs).card + 8 * (S ∩ L.sa).card + 20 * (T ∩ L.sd).card + 8*k := by
  have hh := weighted_cut h hs ht
  rw [hc.no_exit] at hh
  simp only [costA,costD,giveA,giveD,sum_add_distrib,← mul_sum,sum_marks] at hh
  rw [toll,← mul_sum]
  omega

/-- The stronger whole-layer inequality requires exactly the old validity
hypothesis. The second J-hit and every extra unit after the third cost two. -/
theorem enhanced_layer (h : L.Valid err) :
    3*L.incoming + L.ia + 2*(∑ z ∈ L.J, L.ext z) + L.H +
      2*(∑ x ∈ L.A, L.extra x) + 3*L.singles.card ≤
    2*L.pairs.card + 8*L.sa.card + 20*L.sd.card + 8*err := by
  have hc : L.lowerClosed L.A L.D := ⟨fun _ _ _ hz _ => hz,fun _ _ _ hx _ => hx⟩
  have hsing : L.singles ⊆ L.A := filter_subset _ _
  have hpair : L.pairs ⊆ L.A := filter_subset _ _
  have hout : L.outsideGJ ⊆ L.D := sdiff_subset
  have hk : (L.A ∩ L.singles).card ≤ (L.D ∩ L.outsideGJ).card + err := by
    rw [inter_eq_right.mpr hsing,inter_eq_right.mpr hout,outsideGJ,
      card_sdiff_of_subset (union_subset h.Gsub h.Jsub),card_union_of_disjoint h.disjoint]
    have := single_card h
    omega
  have he := closed_bound h (Subset.refl _) (Subset.refl _) hc hk
  rw [inter_eq_right.mpr hsing, inter_eq_right.mpr hpair] at he
  have hJ : ∑ z ∈ L.D, L.price z * L.ext z =
      3 * L.idIn + 2 * (∑ z ∈ L.J, L.ext z) := by
    have he' : L.D.filter (fun z => z ∈ L.J) = L.J :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr h.Jsub)
    simp only [price,mark,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,
      sum_add_distrib,← mul_sum,← sum_filter,he',idIn]
  rw [toll,hJ,← mul_sum] at he
  have ha : (L.A ∩ L.sa).card ≤ L.sa.card := card_le_card inter_subset_right
  have hd : (L.D ∩ L.sd).card ≤ L.sd.card := card_le_card inter_subset_right
  unfold incoming ia H
  omega

theorem straddler_cost {S T : Finset ℕ} (ht : T ⊆ L.D) :
    6*(L.straddlers S T).card ≤ L.enter S T := by
  have sub : L.straddlers S T ⊆ L.A \ S := by
    intro x hx
    obtain ⟨hp,hn⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    exact mem_sdiff.mpr ⟨(mem_filter.mp hp).1,hn⟩
  have h₁ : ∑ _x ∈ L.straddlers S T, 6 ≤
      ∑ x ∈ L.straddlers S T, ∑ z ∈ T, L.toD x z := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hm,hx'⟩ := mem_filter.mp hx
    have he : ∑ z ∈ T, L.m x z = 2 := by
      refine Eq.trans (sum_subset ht ?_) (mem_filter.mp (mem_sdiff.mp hm).1).2.2.1
      exact fun z hz hn => Nat.eq_zero_of_not_pos fun hp => hn (hx' z hz hp)
    calc
      6 = 3 * ∑ z ∈ T, L.m x z := by rw [he]
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun z _ => Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at h₁
  exact h₁.trans ((sum_le_sum_of_subset sub).trans (Nat.le_add_left _ _))

theorem straddler_bound (h : L.Valid err) {S T : Finset ℕ} (hs : S ⊆ L.A) (ht : T ⊆ L.D)
    (hc : L.lowerClosed S T) {k : ℕ}
    (hk : (S ∩ L.singles).card ≤ (T ∩ L.outsideGJ).card + k) :
    3*(L.straddlers S T).card + (∑ x ∈ S, L.extra x) ≤
      (S ∩ L.pairs).card + 4*(S ∩ L.sa).card + 10*(T ∩ L.sd).card + 4*k := by
  have hb := closed_bound h hs ht hc hk
  have hq : 6*(L.straddlers S T).card ≤ L.enter S T := straddler_cost ht
  unfold toll at hb
  omega

/-- An injection into actual neighbours restricts to every lower set.
The abstract single_inj field of Layer.Valid alone does not say this. -/
def Attached (L : Layer) (k : ℕ) : Prop :=
  ∃ U : Finset ℕ, U ⊆ L.singles ∧ L.singles.card ≤ U.card + k ∧
    ∃ f : ℕ → ℕ, Set.InjOn f U ∧
      ∀ y ∈ U, f y ∈ L.outsideGJ ∧ 0 < L.m y (f y)

theorem Attached.local_count {k : ℕ} (hi : L.Attached k)
    {S T : Finset ℕ} (hc : L.lowerClosed S T) :
    (S ∩ L.singles).card ≤ (T ∩ L.outsideGJ).card + k := by
  obtain ⟨U,hu,he,f,hf,hm⟩ := hi
  have hsub : (S ∩ U).image f ⊆ T ∩ L.outsideGJ := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    obtain ⟨h₁,h₂⟩ := hm y hy'
    exact mem_inter.mpr ⟨hc.1 y hy (f y) (mem_sdiff.mp h₁).1 h₂,h₁⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injOn (hf.mono (fun _ h => (mem_inter.mp h).2))] at hcard
  have hs : S ∩ L.singles ⊆ (S ∩ U) ∪ (L.singles \ U) := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
    by_cases h : y ∈ U
    · exact mem_union_left _ (mem_inter.mpr ⟨h₁,h⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h₂,h⟩)
  have hall := (card_le_card hs).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hu] at hall
  omega

def below (V : Finset ℕ) (n : ℕ) := V.filter (· ≤ n)

theorem prefix_bound (h : L.Valid err) {k : ℕ} (hi : L.Attached k)
    (ha : ∀ x ∈ L.A, ∀ z ∈ L.D, 0 < L.m x z → z < x)
    (hd : ∀ z ∈ L.D, ∀ x ∈ L.A, 0 < L.m z x → x < z) (n : ℕ) :
    let S := below L.A n
    let T := below L.D n
    3*(L.straddlers S T).card + (∑ x ∈ S, L.extra x) ≤
      (S ∩ L.pairs).card + 4*(S ∩ L.sa).card + 10*(T ∩ L.sd).card + 4*k := by
  have hc : L.lowerClosed (below L.A n) (below L.D n) := by
    constructor
    · intro x hx z hz hp
      obtain ⟨hx,hle⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hz,(ha x hx z hz hp).le.trans hle⟩
    · intro z hz x hx hp
      obtain ⟨hz,hle⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hx,(hd z hz x hx hp).le.trans hle⟩
  exact straddler_bound h (filter_subset _ _) (filter_subset _ _) hc (hi.local_count hc)

#print axioms Attached.local_count
#print axioms prefix_bound
#print axioms lowerClosed.no_exit
#print axioms closed_bound
#print axioms enhanced_layer
#print axioms straddler_cost
#print axioms straddler_bound
end
end UpwardOrder.Quintic.Layer
