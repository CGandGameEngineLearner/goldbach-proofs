import Conjectures.Oeis.A153330Goal3.Strata.Score

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Drift
open Strata.Grid Strata.Term Finset
variable {x k i r a b p d : ℕ}

def Distinct (x k : ℕ) := Set.InjOn (shortcutOrbit x) (↑(range k))

def inside (x k a d : ℕ) :=
  (range k).filter (fun i => shortcutOrbit x i ∈ Ico a (a+d))

def block (x k a d : ℕ) : ℚ := ∑ i ∈ inside x k a d, mass x k i

theorem inside_iff :
    i ∈ inside x k a d ↔ i < k ∧ a ≤ shortcutOrbit x i ∧ shortcutOrbit x i < a+d := by
  simp only [inside,mem_filter,mem_range,mem_Ico]

theorem block_eq (x k a d : ℕ) : block x k a d = ∑ i ∈ range k,
    if shortcutOrbit x i ∈ Ico a (a+d) then mass x k i else 0 :=
  sum_filter _ _

theorem block_add (x k a d b : ℕ) :
    block x k a (d+b) = block x k a d + block x k (a+d) b := by
  rw [block_eq,block_eq,block_eq,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [mem_Ico]
  split_ifs <;> first | simp; done | omega

theorem block_simple (h : Above x k) (hd : Distinct x k) (a d : ℕ) :
    block x k a d ≤ (d:ℚ)*22 := by
  have he : (inside x k a d).card ≤ d := by
    have ht : Set.InjOn (shortcutOrbit x) (↑(inside x k a d)) :=
      hd.mono (show ↑(inside x k a d) ⊆ (↑(range k):Set ℕ) from
        fun _ hi => (mem_filter.mp hi).1)
    have hg : (inside x k a d).image (shortcutOrbit x) ⊆ Ico a (a+d) :=
      image_subset_iff.mpr (fun _ hi => (mem_filter.mp hi).2)
    rw [← card_image_of_injOn ht]
    simpa using card_le_card hg
  apply (sum_le_card_nsmul _ _ (22:ℚ) (fun i hi => mass_le h (inside_iff.mp hi).1)).trans
  rw [nsmul_eq_mul]
  gcongr

def origin (a r : ℕ) := a + (r+81-a % 81) % 81
def anchor (a r : ℕ) :=
  if origin a r % 2 = 1 then origin a r else origin a r + 81
def startsAt (a r : ℕ) := shortcutStep (anchor a r)

theorem anchor_spec (a : ℕ) (hr : r < 81) :
    a ≤ anchor a r ∧ anchor a r < a+162 ∧ anchor a r % 81=r ∧ anchor a r % 2=1 := by
  unfold anchor origin
  split <;> omega

theorem startsAt_ok (a : ℕ) : Starts (startsAt a) := by
  intro r hr
  have ha := anchor_spec a (mem_r.mp hr).1
  rw [startsAt,step_odd ha.2.2.2]
  have hh : (3*anchor a r+1)/2 % 81 = o (anchor a r % 81) :=
    (om_mod 4 _ ha.2.2.2).symm
  rw [hh,ha.2.2.1]

theorem anchor_recovers (ha : a ≤ x) (hx : x % 2 = 1) :
    x = anchor a (x % 81) + 162*((x-a)/162) := by
  have hh := anchor_spec a (by omega : x % 81<81)
  omega

theorem step_anchor (ha : a ≤ x) (hx : x % 2 = 1) :
    shortcutStep x = startsAt a (x % 81) + 3^5*((x-a)/162) := by
  have ht := anchor_recovers ha hx
  rw [step_odd hx,startsAt,step_odd (anchor_spec a (by omega : x % 81<81)).2.2.2]
  omega

theorem size_bits (hp : 1 ≤ p) : size p = 162 * 2^(bits p) := by
  rw [size,show 10+p = bits p + 1 by unfold bits; omega,pow_succ]
  ring

noncomputable def price (p a r l : ℕ) :=
  2*σ/3 * ∑ j ∈ strips, δ r j *
    win (horizon p) (startsAt a r+3^5*l) (G (j+1))

theorem price_nonneg (p a r l : ℕ) : 0 ≤ price p a r l := by
  unfold price
  exact mul_nonneg (by have := sigma_pos; positivity)
    (sum_nonneg (fun _ _ => mul_nonneg (δ_nonneg ..) (win_nonneg ..)))

theorem price_sum (hp : 1 ≤ p) (a : ℕ) :
    ∑ z ∈ residues ×ˢ range (2^bits p), price p a z.1 z.2 =
      (size p:ℚ) * density p (startsAt a) := by
  rw [sum_product,density,← mul_assoc,mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [price]
  rw [← mul_sum,sum_comm,avg,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,P,size_bits hp]
  push_cast
  field_simp
  <;> ring

def place (a x i : ℕ) := (shortcutOrbit x i % 81,(shortcutOrbit x i-a)/162)

def eligible (x k p i : ℕ) := i+p+25<k ∧ 0 < mass x k i

instance (x k p i : ℕ) : Decidable (eligible x k p i) := by unfold eligible; infer_instance

theorem eligible_facts (h : Above x k) (he : eligible x k p i) :
    shortcutOrbit x i % 2 = 1 ∧
      mass x k i ≤ 2*σ/3 * bill (horizon p) (shortcutOrbit x i) := by
  obtain ⟨hg,hp⟩ := he
  have hu := h.drop i
  rw [show k-i=k-(i+1)+1 by omega] at hu
  exact ⟨positive_odd hu (by omega) hp, jump_bill hu (by have := horizon_le p; omega) hp⟩

set_option maxRecDepth 8192 in
theorem fit_sum (h : Above x k) (hd : Distinct x k) (hp : 1 ≤ p) (a : ℕ) :
    ∑ i ∈ (inside x k a (size p)).filter (eligible x k p), mass x k i ≤
      (size p:ℚ) * density p (startsAt a) := by
  rw [← price_sum hp]
  apply sum_le_sum_of_injOn (place a x)
  · intro i hi j hj he
    obtain ⟨hi',hei⟩ := mem_filter.mp hi
    obtain ⟨hj',hej⟩ := mem_filter.mp hj
    have hi0 := inside_iff.mp hi'
    have hj0 := inside_iff.mp hj'
    apply hd (mem_range.mpr hi0.1) (mem_range.mpr hj0.1)
    have hi1 := anchor_recovers hi0.2.1 (eligible_facts h hei).1
    have hj1 := anchor_recovers hj0.2.1 (eligible_facts h hej).1
    have hf := congrArg (fun z : ℕ × ℕ => anchor a z.1 + 162*z.2) he
    exact hi1.trans (hf.trans hj1.symm)
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hi0 := inside_iff.mp (mem_filter.mp hi).1
    refine mem_product.mpr ⟨mem_r.mpr (unit_mod (h _ hi0.1).2),mem_range.mpr ?_⟩
    change (shortcutOrbit x i-a)/162 < 2^bits p
    rw [size_bits hp] at hi0
    omega
  · intro i hi
    have hi0 := inside_iff.mp (mem_filter.mp hi).1
    have he := eligible_facts h (mem_filter.mp hi).2
    have ht := he.2
    rw [bill,step_anchor hi0.2.1 he.1] at ht
    exact ht
  · exact fun _ _ _ => price_nonneg ..

theorem last_sum (h : Above x k) (p a : ℕ) :
    ∑ i ∈ (inside x k a (size p)).filter (fun j => ¬eligible x k p j), mass x k i ≤
      ((p:ℚ)+25)*22 := by
  let s := Ico (k-(p+25)) k
  have ht : ∑ i ∈ (inside x k a (size p)).filter (fun j => ¬eligible x k p j), mass x k i ≤
      ∑ i ∈ s, (22:ℚ) := by
    let t := (inside x k a (size p)).filter (fun j => ¬eligible x k p j)
    apply le_trans (b := ∑ i ∈ t, if i ∈ s then (22:ℚ) else 0)
    · apply sum_le_sum
      intro i hi
      obtain ⟨hi',hn⟩ := mem_filter.mp hi
      have hk := (inside_iff.mp hi').1
      split
      · exact mass_le h hk
      next he =>
        have hf : i+p+25 < k := by
          simp only [s,mem_Ico] at he
          omega
        exact not_lt.mp (fun hh => hn ⟨hf,hh⟩)
    · rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun _ hi => (mem_filter.mp hi).2
      · intro _ _ _; norm_num
  have hc : s.card ≤ p+25 := by simp only [s,Nat.card_Ico]; omega
  rw [sum_const,nsmul_eq_mul] at ht
  apply ht.trans
  have he : (s.card:ℚ) ≤ p+25 := by exact_mod_cast hc
  gcongr

theorem block_bound (h : Above x k) (hd : Distinct x k) (hp : 1 ≤ p) (a : ℕ) :
    block x k a (size p) ≤ (size p:ℚ)*density p (startsAt a) + ((p:ℚ)+25)*22 := by
  unfold block
  rw [← sum_filter_add_sum_filter_not _ (eligible x k p)]
  exact add_le_add (fit_sum h hd hp a) (last_sum h p a)

end Strata.Drift

end A153330Goal3Proof
