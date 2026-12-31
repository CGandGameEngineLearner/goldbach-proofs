import Mathlib
import Conjectures.Erdos.P89.Mismatch

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include a bound for skew links with a heavy source.
-/

noncomputable section
open Finset
open scoped Classical

open Real
open scoped ComplexConjugate

namespace Erdos89.Spatial
open Motion Spin

variable {P E X Y U V : Finset ℂ} {u r s F w v C H : ℝ} {x y : ℂ} {n b : ℕ}
variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z M m : ℝ} {p : Segment}
    {z : Comparison} {A : Finset Comparison} {S : Finset Segment}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem root_discount_bi {a b : ℝ} (hf : 0 < F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : ¬ratioOK (F^12) a b) : √(a*b) ≤ (a+b)/F^6 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow,le_div_iff₀ (by positivity),← pow_mul,show (6:ℕ)*2 = 12 by decide]
  unfold ratioOK at hh
  by_cases he : a ≤ F^12*b
  · have hh' : F^12*a < b := lt_of_not_ge (fun h => hh ⟨he,h⟩)
    nlinarith [mul_nonneg ha hb,mul_le_mul_of_nonneg_left hh'.le hb]
  have hn : F^12*b < a := lt_of_not_ge he
  nlinarith [mul_nonneg ha hb,mul_le_mul_of_nonneg_left hn.le ha]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ScaleOK.cross_discount (ht : ScaleOK n Z F) (hp : P.card ≤ n) (hg : ‖g.u‖ = 1)
    {T : Finset Link} (he : T ⊆ links i P (Z^100)⁻¹ g)
    (hw : ∀ l ∈ T, ¬ratioOK (F^12) (people P (Z^100)⁻¹ l.1) (people P (Z^100)⁻¹ l.2)) :
    gross P (Z^100)⁻¹ T ≤ n/F^5 := by
  let v := (Z^100)⁻¹
  have hf := ht.Fpos
  have hh (t : Bool) : ∑ l ∈ T, people P v (foot t l) ≤ 49*n := by
    have ha := foot_weight ht.tiny hg i t P (people P v) (people_nn P v)
    rw [people_sum] at ha
    exact (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => people_nn ..)).trans
      (ha.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (by norm_num)))
  apply (sum_le_sum fun l hl => root_discount_bi hf (people_nn ..) (people_nn ..) (hw l hl)).trans
  rw [← sum_div,sum_add_distrib]
  apply (div_le_div_of_nonneg_right (add_le_add (hh true) (hh false)) (by positivity :
    0 ≤ F^6)).trans
  have hn := ht.npos
  field_simp
  linarith [ht.wide]

def lopsided (P : Finset ℂ) (n : ℕ) (v F M : ℝ) (l : Link) : Prop :=
  n/M ≤ people P v l.1 ∧ ¬ratioOK (F^12) (people P v l.1) (people P v l.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ScaleOK.heavy_links (ht : ScaleOK n Z F) (hp : P.card ≤ n) (hg : ‖g.u‖ = 1)
    (hm : 0 < M) {T : Finset Link} (he : T ⊆ links i P (Z^100)⁻¹ g)
    (hh : ∀ l ∈ T, n/M ≤ people P (Z^100)⁻¹ l.1) : (T.card:ℝ) ≤ 49 * M := by
  have hn := ht.npos
  let v := (Z^100)⁻¹
  have hr := foot_weight ht.tiny hg i true P (people P v) (people_nn P v)
  rw [people_sum] at hr
  have h₁ : (T.card:ℝ)*(n/M) ≤ 49*n := by
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum hh).trans
    apply le_trans _ (hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (by norm_num)))
    exact sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => people_nn ..)
  apply le_of_mul_le_mul_right _ (show 0 < n/M by positivity)
  exact h₁.trans_eq (by field_simp)

set_option maxHeartbeats 2000000 in
theorem ScaleOK.skew_domains (ht : ScaleOK n Z F) (hp : P.card ≤ n) (hg : ‖g.u‖ = 1)
    (hm : 0 < M) (hk : M*F^50 ≤ mass i P g) (hb : Light i P n Z F g) :
    (((dom i P g).filter (fun x =>
      lopsided P n (Z^100)⁻¹ F M (mark i (Z^100)⁻¹ g x))).card:ℝ) ≤
      2*mass i P g/F^2 := by
  let v := (Z^100)⁻¹
  let T := (links i P v g).filter (lopsided P n v F M)
  have he : T ⊆ links i P v g := filter_subset ..
  have h₁ := ht.heavy_links hp hg hm he (fun _ hl => (mem_filter.mp hl).2.1)
  have h₂ := ht.cross_discount hp hg he (fun _ hl => (mem_filter.mp hl).2.2)
  have hn := ht.npos
  have hf := ht.Fpos
  have hk' := mass_nn i P g
  have ha : 2*(T.card:ℝ) ≤ mass i P g/F^2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ hk
    have h₃ : (98:ℝ) ≤ F^48 := by
      linarith [ht.wide,le_self_pow₀ (by linarith [ht.wide] : 1 ≤ F) (by decide : 48 ≠ 0)]
    calc
      _ ≤ 2*(49*M)*F^2 := by gcongr
      _ = M*(98*F^2) := by ring
      _ ≤ M*(F^48*F^2) := by gcongr
      _ = _ := by rw [← pow_add]
  have hx : √(tax i P v g*gross P v T) ≤ mass i P g/F^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul hb h₂ (gross_nn ..) (by positivity)).trans_eq (by field_simp)
  let D := (dom i P g).filter fun x => lopsided P n v F M (mark i v g x)
  have hD : ∀ x ∈ D, mark i v g x ∈ T := fun _ hx =>
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  apply le_trans _ ((attend_bound he).trans ((add_le_add ha hx).trans_eq
    (show mass i P g/F^2 + mass i P g/F^2 = 2*mass i P g/F^2 by ring)))
  rw [card_eq_sum_card_fiberwise hD,Nat.cast_sum]
  exact sum_le_sum fun _ _ =>
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (show D ⊆ dom i P g from filter_subset ..)))

set_option maxHeartbeats 2000000 in
theorem ScaleOK.marked_cost (ht : ScaleOK n Z F) (hp : P.card ≤ n) (hm : 0 < M)
    (ha : A ⊆ All P) (i t : Bool)
    (hk : ∀ z ∈ A, M*F^50 ≤ mass i P (move i z) ∧ Light i P n Z F (move i z))
    (hw : ∀ z ∈ A, lopsided P n (Z^100)⁻¹ F M
      (mark i (Z^100)⁻¹ (move i z) (Spin.End t z))) :
    (A.card:ℝ) ≤ 2/F^2*(2*((All P).card:ℝ)) := by
  have hf := ht.Fpos
  apply marked_foot ha i t (by positivity)
  intro g hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  rw [div_mul_eq_mul_div]
  apply le_trans _ (ht.skew_domains hp (unit_move i (ha hz)) hm (hk z hz).1 (hk z hz).2)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  obtain ⟨hr,he⟩ := mem_fiber.mp hr
  rw [← he]
  exact mem_filter.mpr ⟨end_inside _ _ (ha hr),hw _ hr⟩

set_option maxHeartbeats 2000000 in
theorem ScaleOK.power_saving (ht : ScaleOK n Z F) (q : Quota n b F) (hp : P.card ≤ n) :
    2/F^2*(2*((All P).card:ℝ)) ≤ 64*n^3 := by
  have hf := q.posF
  have hn := ht.npos
  have h₁ : (b:ℝ)*L n ≤ F^2 := by
    rw [sq]
    exact mul_le_mul q.ratio ht.logs (log_scale_nonneg _) hf.le
  apply le_trans (b := 2/F^2*(2*(16*b*n^3*L n)))
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (q.energy hp) (by norm_num)) (by positivity)
  field_simp
  linarith

set_option maxHeartbeats 2000000 in
theorem ScaleOK.expensive_cost (ht : ScaleOK n Z F) (q : Quota n b F)
    (hp : P.card ≤ n) (ha : A ⊆ All P) (i : Bool)
    (hh : ∀ z ∈ A, ¬Light i P n Z F (move i z)) : (A.card:ℝ) ≤ 64*b*n^3 := by
  obtain ⟨C,hC,hc,hb,_⟩ := q.sparse
  apply (compare_sum ha i).trans
  apply le_trans _ (show 64*C*n^3 ≤ 64*b*n^3 by gcongr)
  apply ht.expensive hc (by linarith) hp
  · intro g hg
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hg
    exact unit_move i (ha hr)
  intro g hg
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hg
  exact hh r hr

set_option maxHeartbeats 2000000 in
theorem ScaleOK.high_cost (ht : ScaleOK n Z F) (q : Quota n b F) (hp : P.card ≤ n)
    (hm : 0 < M) (ha : A ⊆ All P) (hk : ∀ z ∈ A, ∃ i, M*F^50 < mass i P (move i z))
    (hw : ∀ z ∈ A, lopsided P n (Z^100)⁻¹ F M
      (label (Z^100)⁻¹ z.1.1,label (Z^100)⁻¹ z.2.1)) :
    (A.card:ℝ) ≤ 2*(64*n^3+64*b*n^3:ℝ) := by
  apply both_ways (fun i z => M*F^50 < mass i P (move i z)) hk
  intro i B hB hb
  rw [← card_filter_add_card_filter_not (s:=B) (fun z => Light i P n Z F (move i z)),Nat.cast_add]
  apply add_le_add
  · apply le_trans _ (ht.power_saving q hp)
    apply ht.marked_cost hp hm ((filter_subset ..).trans (hB.trans ha)) i false
    · intro z hz
      exact ⟨(hb z (mem_filter.mp hz).1).le,(mem_filter.mp hz).2⟩
    intro z hz
    change lopsided P n _ _ _ (mark i _ (move i z) z.1.1)
    rw [mark,send_fst]
    exact hw _ (hB (mem_filter.mp hz).1)
  apply ht.expensive_cost q hp ((filter_subset ..).trans (hB.trans ha)) i
  exact fun _ hz => (mem_filter.mp hz).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.large_motion (ht : Traffic P n Z F) (hb : Big i P n Z F g) :
    Z^177*F^50 ≤ mass i P g := by
  have hz := ht.pos
  have hf := ht.Fpos
  apply le_trans _ hb.1.le
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le ht.large 50)
    (pow_nonneg hz.le 177))
  rw [le_div_iff₀ (by positivity),← pow_add,← pow_add]
  exact ht.powN (by decide)

set_option maxHeartbeats 2000000 in
theorem Traffic.marked_angles (ht : Traffic P n Z F) (q : Quota n b F)
    (ha : A ⊆ All P) (hs : ∀ z ∈ A, Pass P n Z F z)
    (t : Bool) (hw : ∀ z ∈ A, ¬ratioOK (F^12)
      (people P (Z^100)⁻¹ (label (Z^100)⁻¹ (Spin.End t z)))
      (people P (Z^100)⁻¹ (label (Z^100)⁻¹ z.2.1))) :
    (A.card:ℝ) ≤ 2*(64*(n:ℝ)^3) := by
  apply both_ways (fun i z => Big i P n Z F (move i (order t z)))
    (fun z hz => (hs z hz).order_ok t)
  intro i B hB hb
  have h' : B.image (order t) ⊆ All P := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact order_mem _ (ha (hB hy))
  have hz := ht.pos
  rw [← card_image_of_injective _ (order_inj t)]
  apply le_trans _ (ht.toScaleOK.power_saving q ht.card)
  apply ht.toScaleOK.marked_cost ht.card (M:=Z^177) (by positivity) h' i t
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact ⟨ht.large_motion (hb y hy),(hb y hy).2⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  rw [mark,end_order i t (ha (hB hy))]
  have hh := order_mem t (ha (hB hy))
  have he := (mem_filter.mp (end_inside i t hh)).1
  refine ⟨ht.heavy _ (mem_image_of_mem _ he),?_⟩
  have h₀ := hw _ (hB hy)
  cases t <;> exact h₀



end Erdos89.Spatial
end
