import Conjectures.TriangleLogSaving.Mv04.InnerBox

noncomputable section
namespace MVFour.Inn
open Finset Filter Mv01Sum1
open scoped Classical

variable {X p q t : ℕ}

def lo (X x p : ℕ) : ℕ :=
  min (upf X p) (max (lpf X p) ((X - x - 1) / p))

lemma lo_le (X x p : ℕ) : lo X x p ≤ upf X p := min_le_left _ _

lemma ap_mem (hp : p ∈ Pall X) (x : ℕ) :
    ((Tset X p).filter (fun t => X - p*t ≤ x)) =
      (((Ioc (root X) (upf X p)).filter Nat.Prime).filter (fun t => ¬ t ≤ lo X x p)) := by
  obtain ⟨hm,hpp⟩ := mem_filter.mp hp
  have hr : root X < p := (mem_Ioc.mp hm).1
  ext t
  simp only [Tset,mem_filter,mem_Ioc,lo,not_le]
  have hdiv : (X-x-1)/p < t ↔ X-x-1 < p*t := by
    rw [Nat.div_lt_iff_lt_mul hpp.pos,Nat.mul_comm]
  have hl : p ≤ lpf X p := le_max_left _ _
  have pos (ht : root X < t) : 0 < p*t :=
    Nat.mul_pos hpp.pos (by omega)
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
    have ht := pos (by omega)
    exact ⟨⟨⟨by omega,h2⟩,h3⟩,by omega⟩
  · rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
    exact ⟨⟨⟨by omega,h2⟩,h3⟩,by omega⟩

lemma ap_delta (q : ℕ) (ht : t ∈ Tset X p) :
    delta X q (X - p*t) = dlt X q (p*t) := by
  obtain ⟨hm,_⟩ := mem_filter.mp ht
  obtain ⟨hlo,hup⟩ := mem_Ioc.mp hm
  have hl : p ≤ lpf X p := le_max_left _ _
  have h : p*t ≤ X := by
    by_cases hp : p = 0
    · simp [hp]
    · have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2*p)).mp hup
      rw [mul_comm, mul_assoc] at h2
      omega
  simp only [delta,dlt,Nat.modEq_iff_dvd' h]

lemma ap_slice (hp : p ∈ Pall X) (q x : ℕ) :
    (∑ t ∈ Tset X p, if X - p*t ≤ x then delta X q (X - p*t) else 0) =
      band X p (upf X p) q - band X p (lo X x p) q := by
  let S := (Ioc (root X) (upf X p)).filter Nat.Prime
  let f := fun t => dlt X q (p*t)
  have hcut : S.filter (fun t => t ≤ lo X x p) =
      (Ioc (root X) (lo X x p)).filter Nat.Prime := by
    ext t
    have := lo_le X x p
    simp only [S,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨⟨h.1.1,h.1.2.trans this⟩,h.2⟩,h.1.2⟩⟩
  rw [← sum_filter]
  calc
    _ = ∑ t ∈ (Tset X p).filter (fun t => X - p*t ≤ x), f t :=
      sum_congr rfl fun _ ht => ap_delta q (mem_filter.mp ht).1
    _ = _ := by
      rw [ap_mem hp,eq_sub_iff_add_eq,add_comm]
      have he := sum_filter_add_sum_filter_not S (fun t => t ≤ lo X x p) f
      rw [hcut] at he
      exact he

lemma delta_le (hq : q ∈ mods X) (a : ℕ) : |delta X q a| ≤ 1 := by
  have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hφ : 1 ≤ (q.totient:ℝ) := by
    exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr hq1)
  have hle := one_div_le_one_div_of_le zero_lt_one hφ
  have hnn : 0 ≤ 1 / (q.totient:ℝ) := by positivity
  unfold delta dens
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma disc_rect (h : Scale X) (hq : q ∈ mods X) (x : ℕ) :
    |discrepancy X q x| ≤ 21 * Real.sqrt (X:ℝ) +
      |box X (Pall X) (upf X) q| + |box X (Pall X) (lo X x) q| := by
  let f := fun a => if a ≤ x then delta X q a else 0
  have hf (a : ℕ) : |f a| ≤ 1 := by
    dsimp [f]
    split
    · exact delta_le hq a
    · simp
  have hr := q_rect_decomp h.hx f zero_le_one (fun a _ => hf a) (fun p _ t _ => hf _)
  have h1 : (∑ a ∈ Qset X, wfn X a * f a) = discrepancy X q x := by
    simp only [discrepancy,f,sum_filter,mul_ite,mul_zero]
  have h2 : (∑ p ∈ Pall X, wpfn X p * ∑ t ∈ Tset X p, f (X - p*t)) =
      box X (Pall X) (upf X) q - box X (Pall X) (lo X x) q := by
    rw [box,box,← sum_sub_distrib]
    exact sum_congr rfl fun p hp => by rw [← mul_sub]; exact congrArg _ (ap_slice hp q x)
  rw [h1,h2,mul_one] at hr
  let A := box X (Pall X) (upf X) q
  let B := box X (Pall X) (lo X x) q
  have hle : |discrepancy X q x| ≤ |discrepancy X q x - (A-B)| + |A-B| := by
    simpa only [sub_add_cancel] using abs_add_le (discrepancy X q x - (A-B)) (A-B)
  rw [add_assoc]
  exact hle.trans (add_le_add hr (abs_sub _ _))
end MVFour.Inn
