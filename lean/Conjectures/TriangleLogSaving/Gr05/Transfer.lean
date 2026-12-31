import Conjectures.TriangleLogSaving.Gr05.Gather
import Conjectures.TriangleLogSaving.Gr05.Abel
import Conjectures.TriangleLogSaving.Gr05.Beats
import Conjectures.TriangleLogSaving.Gr05.Far

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Crown

open scoped Topology


def Ticket (N l h d : ℕ) (α : ℝ) : Prop :=
  ∃ (q : ℕ) (a : ℤ) (β D : ℝ) (Z : ℂ), 0 < q ∧ (q:ℝ) ≤ (rack N)^500 ∧
    α = β + (a:ℝ)/q ∧ 0 ≤ D ∧ (q:ℝ)*D ≤ (rack N)^9980 ∧ ‖Z‖ ≤ 20*N ∧
    (∀ t b : ℕ, 0 < t → (t:ℝ) ≤ rack N →
       ‖(∑ z ∈ box l h (d*q*t) b, wave β z) - Z/((d*q*t:ℕ):ℂ)‖ ≤ D) ∧
    (∀ b : ℕ, ‖(∑ z ∈ box l h (d*q) b, (pw z : ℂ)*wave β z) -
      (if b.Coprime (d*q) then Z/((d*q).totient:ℂ) else 0)‖ ≤ D)

private lemma clear_le (A B x : ℝ) (n : ℕ) (hx : 0 < x) (hh : A*x^n ≤ B*x^n) : A ≤ B :=
  le_of_mul_le_mul_right hh (pow_pos hx n)

theorem transfer : ∀ᶠ N : ℕ in atTop, ∀ k, Bank N k →
    ∀ l h, 13*N ≤ l → h ≤ 15*N → ∀ (α : ℝ) (d : ℕ), 0 < d → (d:ℝ) ≤ rack N →
       Ticket N l h d α := by
  filter_upwards [abel,beats,far] with N hab hbt hfar
  intro k g l h hl hh α d hd hd'
  have hr := g.rp
  have hr1 := g.l.trans g.r
  have nn := g.np
  by_cases f : Far N α
  · specialize hbt α
    specialize hfar α
    generalize Far N α = F at f hbt hfar
    refine ⟨1,0,α,(rack N)^9980,0,by decide,?_,by simp,by positivity,by simp,
      by rw [norm_zero];positivity,?_,?_⟩
    · simpa only [Nat.cast_one] using (one_le_pow₀ (n:=500) hr1)
    · intro t b ht ht'
      rw [zero_div,sub_zero]
      have hu : ((d*1*t:ℕ):ℝ) ≤ (rack N)^2 := by
        rw [mul_one,Nat.cast_mul,sq]
        exact mul_le_mul hd' ht' (by positivity) hr.le
      have hb := hbt f l h hl hh (d*1*t) b (by positivity) hu
      have hmul : (N:ℝ) ≤ (rack N)^9980*(rack N)^100 := by
        rw [← pow_add]
        exact g.full.ge.trans (pow_le_pow_right₀ hr1 (by decide))
      exact clear_le _ _ (rack N) 100 hr (hb.trans hmul)
    · intro b
      simp only [zero_div,ite_self,sub_zero,mul_one]
      have he : box l h d b = strip l h d (-(b:ℤ)) := by
        ext z
        rw [inBox,strip,mem_filter,Nat.modEq_iff_dvd,← sub_eq_add_neg,←neg_sub (b:ℤ),dvd_neg]
      rw [he]
      apply le_of_mul_le_mul_right _ (show 0 < (rack N)^20 by positivity)
      rw [← pow_add]
      exact (hfar f l h hl hh d (-(b:ℤ)) hd hd').trans g.full.ge
  unfold Far at f
  push Not at f
  obtain ⟨q,a,hq,hq',hf⟩ := f
  let β := α-(a:ℝ)/q
  have bnd : (N:ℝ)*|β| ≤ (rack N)^500 := by
    have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have he : α*q-(a:ℝ) = β*q := by dsimp [β];field_simp
    rw [he, abs_mul,abs_of_pos (by positivity : (0:ℝ) < q)] at hf
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (abs_nonneg β) h1) (Nat.cast_nonneg N)) hf
  have hm : ((d*q:ℕ):ℝ) ≤ (rack N)^501 := by
    rw [Nat.cast_mul,show (501:ℕ) = 500+1 by decide,pow_succ']
    exact mul_le_mul hd' hq' (by positivity) hr.le
  refine ⟨q,a,β,(rack N)^7000, ∑ z ∈ Icc l h, wave β z, hq,hq',
    (sub_add_cancel _ _).symm, by positivity, ?_, room_wave nn hh,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ (rack N)^7000)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hr1 (by decide)
  · intro t b ht ht'
    have hmt : ((d*q*t:ℕ):ℝ) ≤ (rack N)^505 := by
      rw [Nat.cast_mul]
      refine (mul_le_mul hm ht' (by positivity) (by positivity)).trans ?_
      rw [← pow_succ]
      exact pow_le_pow_right₀ hr1 (by decide)
    exact (hab β bnd l h hl hh _ b (by positivity) hmt).1.trans (pow_le_pow_right₀ hr1 (by decide))
  · intro b
    exact (hab β bnd l h hl hh _ b (by positivity)
      (hm.trans (pow_le_pow_right₀ hr1 (by decide)))).2

end Crown
