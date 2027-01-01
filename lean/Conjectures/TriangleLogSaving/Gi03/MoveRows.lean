import Conjectures.TriangleLogSaving.Gi03.Base

noncomputable section
open Finset Filter FB11
open scoped Classical
namespace GIB
namespace Move

lemma anchor_low (Y : ℕ) : Y ≤ anchor Y := by
  unfold anchor
  split <;> omega

lemma anchor_high (Y : ℕ) : anchor Y ≤ Y+1 := by
  unfold anchor
  split <;> omega

lemma from_window {X Y n : ℕ} (hv : valid X Y) (hn : n ∈ J X Y) :
    X ≤ anchor Y ∧ anchor Y ≤ n ∧ n < Y + H X ∧ n < 2*X := by
  obtain ⟨hi, he⟩ := mem_filter.mp hn
  obtain ⟨hl, hu⟩ := mem_Ico.mp hi
  refine ⟨hv.1.trans (anchor_low Y), ?_, hu, hu.trans_le hv.2⟩
  rcases hl.eq_or_lt with h|h
  · subst n
    simp [anchor, he]
  · exact (anchor_high Y).trans h

lemma row_info {a : ℕ × ℕ} {n : ℕ} (ha : a ∈ rows n) :
    a.1.Prime ∧ n < a.1^3 ∧ 2 ≤ a.2 ∧ n ≤ 4*(a.1*a.2) ∧ 2*(a.1*a.2) < n := by
  obtain ⟨hi,hp,hc,_,hl,hu,_⟩ := mem_filter.mp ha
  exact ⟨hp,hc,(mem_Icc.mp (mem_product.mp hi).2).1,hl,hu⟩

lemma row_pos {a : ℕ × ℕ} {n : ℕ} (ha : a ∈ rows n) : 0 < a.1*a.2 := by
  obtain ⟨hp,_,hu,_,_⟩ := row_info ha
  exact Nat.mul_pos hp.pos (by omega)

private lemma distinct {x y : ℕ × ℕ} {n : ℕ} (hx : x ∈ rows n)
    (he : x.1*x.2 = y.1*y.2) (hxy : x ≠ y) : x.1 ≠ y.1 := by
  intro h
  rw [← h] at he
  exact hxy (Prod.ext h (Nat.eq_of_mul_eq_mul_left (row_info hx).1.pos he))

private lemma triple {p q r v n : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (cp : n < p^3) (cq : n < q^3) (cr : n < r^3) (hv : 0 < v) (hn : v ≤ n)
    (a : p ∣ v) (b : q ∣ v) (c : r ∣ v) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    False := by
  have co : Nat.Coprime (p*q) r := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes hp hr).mpr pr,(Nat.coprime_primes hq hr).mpr qr⟩
  have hdiv := co.mul_dvd_of_dvd_of_dvd (Nat.Prime.dvd_mul_of_dvd_ne pq hp hq a b) c
  let m := min p (min q r)
  have hm : n < m^3 := by
    unfold m
    rcases min_choice p (min q r) with h|h
    · rwa [h]
    · rw [h]
      rcases min_choice q r with h|h <;> rwa [h]
  have hle : m^3 ≤ p*q*r := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _))) ((min_le_right _ _).trans (min_le_right _ _))
  exact hm.not_ge (hle.trans ((Nat.le_of_dvd hv hdiv).trans hn))

lemma fiber_le {n : ℕ} {R : Rows} (hR : R ⊆ rows n) (v : ℕ) : multi R v ≤ 2 := by
  unfold multi
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  obtain ⟨hc,ec⟩ := mem_filter.mp hc
  obtain ⟨pa,ca,_,_,hv⟩ := row_info (hR ha)
  obtain ⟨pb,cb,_,_,_⟩ := row_info (hR hb)
  obtain ⟨pc,cc,_,_,_⟩ := row_info (hR hc)
  exact triple pa pb pc ca cb cc (v := v)
    (ea ▸ row_pos (hR ha)) (by omega)
    ⟨a.2,ea.symm⟩ ⟨b.2,eb.symm⟩ ⟨c.2,ec.symm⟩
    (distinct (hR ha) (ea.trans eb.symm) ab)
    (distinct (hR ha) (ea.trans ec.symm) ac)
    (distinct (hR hb) (eb.trans ec.symm) bc)

lemma upper_log {X q : ℕ} (hX : 1 ≤ X) (hq : q ≤ 2*X) : Real.log (q:ℝ) ≤ L X + 1 := by
  have hl : 0 ≤ L X := Real.log_natCast_nonneg X
  by_cases he : q = 0
  · simp [he]
    linarith
  have hp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hm := Real.log_le_log hp (show (q:ℝ) ≤ 2*X by exact_mod_cast hq)
  rw [Real.log_mul (by norm_num) hx.ne'] at hm
  unfold L
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma lower_log {X q : ℕ} (hX : 1 ≤ X) (hq : X ≤ 2*q) : L X - 1 ≤ Real.log (q:ℝ) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hm := Real.log_le_log hx (show (X:ℝ) ≤ 2*q by exact_mod_cast hq)
  rw [Real.log_mul (by norm_num) hp.ne'] at hm
  unfold L
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

end Move

theorem multi_le {X Y : ℕ} (_hv : FB11.valid X Y) (_hh : 1 ≤ FB11.H X)
    {R : Rows} (hR : R ⊆ rows (anchor Y)) (v : ℕ) : multi R v ≤ 2 :=
  Move.fiber_le hR v

theorem unweight : ∀ᶠ X : ℕ in Filter.atTop, ∀ Y : ℕ, FB11.valid X Y →
    ∀ n ∈ FB11.J X Y, ∀ R : Rows, R ⊆ rows n →
      (FB11.L X - 1) * (hits R n).card ≤ actual R n ∧
      actual R n ≤ (FB11.L X + 1) * (hits R n).card := by
  filter_upwards [eventually_ge_atTop 1] with X hX
  intro Y hv n hn R hR
  obtain ⟨ha,hb,_,hd⟩ := Move.from_window hv hn
  have eq : actual R n = ∑ x ∈ hits R n, Real.log ((n-x.1*x.2:ℕ):ℝ) := by
    simp only [actual,hits,sum_filter,theta]
  rw [eq, mul_comm (L X - 1), mul_comm (L X + 1), ← nsmul_eq_mul, ← nsmul_eq_mul,
    ← sum_const, ← sum_const]
  constructor
  · apply sum_le_sum
    intro a hm
    have hu := (Move.row_info (hR (mem_filter.mp hm).1)).2.2.2.2
    exact Move.lower_log hX (by omega)
  · apply sum_le_sum
    intro a _
    exact Move.upper_log hX (by omega)

end GIB
end
