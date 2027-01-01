import Conjectures.EdgePublic.FerroFixedLengthConcentration.ColorLocal

noncomputable section
namespace FTOD.FLC
open Finset FixedClock Equiv
open scoped Classical Topology

variable {l D : ℕ} {β t : ℝ}

namespace Color
open FixedClock.Spin CD Filter

variable {A B : Finset Z} {c : X l → Hue A} {ε d : ℝ}

def tax (B : Finset Z) (D : ℕ) (d : ℝ) := d / ((D:ℝ)+1) / extent B

lemma ext_pos (B : Finset Z) : 0 < (extent B:ℝ) := by
  unfold extent
  positivity

lemma tax_pos (B : Finset Z) (D : ℕ) (hd : 0 < d) : 0 < tax B D d := by
  unfold tax
  have := ext_pos B
  positivity

lemma tax_le (h : A ⊆ B) (hd : 0 < d) (ht : 0 < t) (D : ℕ) :
    extent A * (tax B D d * t) ≤ d * rate D t := by
  have hh : (extent A:ℝ) ≤ extent B := by
    norm_cast
    unfold extent
    exact Nat.add_le_add_right (Nat.mul_le_mul (card_le_card h) (card_le_card h)) _
  have hp := tax_pos B D hd
  refine (mul_le_mul_of_nonneg_right hh (mul_pos hp ht).le).trans_eq ?_
  unfold rate tax
  have := ext_pos B
  field_simp

lemma regroup (c : X l → Hue A) (f : X l → ℝ) :
    ∑ x, f x = ∑ j, ∑ x : Part c j, f x.val := by
  rw [← (Equiv.sigmaFiberEquiv c).sum_comp, Fintype.sum_sigma]
  rfl

def weighted (β t : ℝ) (c : X l → Hue A) (f : Spins l D → X l → ℝ)
    (a : X l → ℝ) (u : Spins l D) (k : Hue A) :=
  ∑ x : Part c k, a x.val * (f u x.val - avgSpin β t f x.val)

lemma group_cost (hb : 0 < β) (ht : 0 < t) (ht' : t ≤ 1)
    (hi : Set.InjOn (md l) A) (hA : ∀ z ∈ B, ∃ a : A, md l a.val = md l z)
    (hc : Distinct A c univ) (hm : Menu D A ε d)
    {f : Spins l D → X l → ℝ} (hf : ∀ u x, |f u x| ≤ 1) (hr : Reads B f) (j : Hue A)
    (h : A ⊆ B) (hd : 0 < d) (he : 0 < ε) {a : X l → ℝ} (ha : ∀ x, |a x| ≤ 1) :
    ∑ u, sliceLaw l D β t u * Real.exp (extent A * (tax B D d * t) * weighted β t c f a u j) ≤
      Real.exp (ε * (tax B D d * t) * V l) := by
  have hext := ext_pos A
  have hp := tax_pos B D hd
  have hu := class_estimate hb ht ht' hi hA hc hm hf hr j
  have hn := sliceLaw_nonneg (t:=t) (D:=D) (l:=l) hb
  have hh := shrink hn (sliceLaw_sum hb _ _) hu
    (mul_nonneg hext.le (mul_pos hp ht).le) (tax_le h hd ht D)
    (fun x => a x.val) (fun x => ha _)
  apply le_trans hh
  rw [Real.exp_le_exp,show ε/(extent A:ℝ) * (extent A * (tax B D d * t)) =
      ε * (tax B D d * t) by field_simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  norm_cast
  exact (Fintype.card_subtype_le _).trans_eq (volume_card _)

lemma combine (hb : 0 < β) (ht : 0 < t) (ht' : t ≤ 1) (he : 0 < ε) (hd : 0 < d)
    (hm : ∀ A ∈ B.powerset, Menu D A ε d)
    {f : Spins l D → X l → ℝ} (hf : ∀ u x, |f u x| ≤ 1) (hr : Reads B f)
    {a : X l → ℝ} (ha : ∀ x, |a x| ≤ 1) :
    ∑ u, sliceLaw l D β t u * Real.exp (tax B D d * t *
      ∑ x, a x * (f u x - avgSpin β t f x)) ≤
    Real.exp (ε * (tax B D d * t) * V l) := by
  obtain ⟨A,hB,hi,hA⟩ := representatives B l
  obtain ⟨c,hc⟩ := paint A (univ : Finset (X l))
  let P := fun _ : Hue A => (extent A:ℝ)⁻¹
  have hw : ∀ i, 0 ≤ P i := fun _ => (inv_pos.mpr (ext_pos A)).le
  have hs : ∑ i, P i = 1 := by
    simp only [P,sum_const,card_univ,Hue,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (ext_pos A).ne'
  let G (u : Spins l D) (k : Hue A) := extent A * (tax B D d * t) * weighted β t c f a u k
  have heq (u : Spins l D) :
      tax B D d * t * (∑ x, a x * (f u x - avgSpin β t f x)) =
      ∑ k, P k * G u k := by
    rw [regroup c,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold G weighted P
    have := ext_pos A
    field_simp
  simp_rw [heq]
  refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (Scalar.exp_avg hw hs (G u)) (sliceLaw_nonneg hb u)).trans ?_
  simp only [mul_sum,mul_left_comm (sliceLaw _ _ _ _ _) (P _)]
  rw [sum_comm]
  apply le_trans (b:=∑ k, P k * Real.exp (ε * (tax B D d * t) * V l))
  · refine sum_le_sum fun k _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (group_cost hb ht ht' hi hA hc (hm A hB)
      hf hr k (mem_powerset.mp hB) hd he ha) (hw k)
  · rw [← sum_mul,hs,one_mul]

end Color

open Filter

theorem spin_cost (D : ℕ) {β ε : ℝ} (hb : 0 < β) (he : 0 < ε) (B : Finset Z) :
    ∃ d : ℝ, 0 < d ∧ ∀ (l : ℕ) (t : ℝ), 0 < t → t ≤ 1 →
      ∀ f : Spins l D → X l → ℝ, (∀ u x, |f u x| ≤ 1) →
      (∀ u v : Spins l D, ∀ x : X l, (∀ i : T D, ∀ z ∈ B, u i (x + md l z) = v i (x + md l z)) →
        f u x = f v x) →
      ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
      ∑ u : Spins l D, ((∑ p, joint β t p u) / part l β t) *
        Real.exp (d*t*∑ x, a x*(f u x - avgSpin β t f x)) ≤
        Real.exp (ε*(d*t)*V l) := by
  have h := Color.menu_ready D B he
  obtain ⟨d,hd,hp⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and h).exists
  refine ⟨Color.tax B D d,Color.tax_pos _ _ hd,?_⟩
  intro l t ht ht' f hf hr a ha
  exact Color.combine hb ht ht' he hd hp hf hr ha

end FTOD.FLC
