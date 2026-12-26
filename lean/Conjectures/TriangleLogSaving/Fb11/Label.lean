import Conjectures.TriangleLogSaving.Fb11.Physical

noncomputable section
namespace FB11
open Finset Filter
open scoped Classical

private def labelSet (Y : ℕ) (b : ℝ) (x : ℕ) : Finset ℕ :=
  (band Y b).filter fun p => p ∣ x ∧ Nat.Prime (x / p)

private lemma label_cast (Y : ℕ) (b : ℝ) (x : ℕ) :
    semi Y b x = ((labelSet Y b x).card:ℝ) := by
  unfold semi labelSet
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private lemma label_pair {p r q : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hq : Nat.Prime q) (hd : q ∣ p*r) : q = p ∨ q = r :=
  (hq.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (Nat.prime_dvd_prime_iff_eq hq hr).mp

private lemma label_divisors {Y x p : ℕ} {b : ℝ} (h : p ∈ labelSet Y b x)
    {q : ℕ} (hq : Nat.Prime q) (hd : q ∣ x) : q = p ∨ q = x / p := by
  obtain ⟨hb, hdv, hr⟩ := mem_filter.mp h
  have hp : Nat.Prime p := (mem_filter.mp hb).2
  exact label_pair hp hr hq (by rw [Nat.mul_div_cancel' hdv]; exact hd)

theorem semi_le (Y : ℕ) (b : ℝ) (x : ℕ) : 0 ≤ semi Y b x ∧ semi Y b x ≤ 2 := by
  rw [label_cast]
  refine ⟨by positivity, ?_⟩
  suffices (labelSet Y b x).card ≤ 2 by exact_mod_cast this
  by_cases h : (labelSet Y b x).Nonempty
  · obtain ⟨p, hp⟩ := h
    have hs : labelSet Y b x ⊆ {p, x/p} := by
      intro q hq
      obtain ⟨hb, hd, _⟩ := mem_filter.mp hq
      have hpr : Nat.Prime q := (mem_filter.mp hb).2
      simpa only [mem_insert, mem_singleton] using label_divisors hp hpr hd
    exact (card_le_card hs).trans card_le_two
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

private lemma label_thin {a : ℝ} {Y p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (h₁ : (p:ℝ) ≤ 4*(Y:ℝ)^a) (h₂ : (r:ℝ) ≤ 4*(Y:ℝ)^(1-a)) :
    p*r ∈ thin Y a := by
  apply mem_image.mpr
  refine ⟨(p,r), mem_product.mpr ⟨?_, ?_⟩, rfl⟩
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_floor h₁⟩, hp⟩
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.pos, Nat.le_floor h₂⟩, hr⟩

private lemma label_separate {a : ℝ} {Y p r x : ℕ}
    (hy : 0 < Y) (hx : x ≤ Y) (hpr : p*r = x) (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hn : x ∉ thin Y a) (hl : (Y:ℝ)^a < p) : 4*(Y:ℝ)^a < p := by
  have hy' : 0 < (Y:ℝ) := by exact_mod_cast hy
  have hlt : (Y:ℝ)^a * r ≤ (Y:ℝ)^a * (Y:ℝ)^(1-a) := by
    rw [← Real.rpow_add hy', add_sub_cancel, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg r)).trans
      (by exact_mod_cast hpr.le.trans hx)
  have hr' := le_of_mul_le_mul_left hlt (Real.rpow_pos_of_pos hy' a)
  by_contra! ht
  apply hn
  rw [← hpr]
  exact label_thin hp hr ht (by linarith only [hr', Nat.cast_nonneg (α:=ℝ) r])

private lemma label_sqrt (Y : ℕ) : ((Y:ℝ)^(1/2:ℝ))^2 = Y := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

private lemma label_cbrt (Y : ℕ) : ((Y:ℝ)^(1/3:ℝ))^3 = Y := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

private lemma label_fifth (Y : ℕ) : ((Y:ℝ)^(2/5:ℝ))^5 = (Y:ℝ)^2 := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

private lemma label_upper {Y p : ℕ} {b : ℝ} (hy : 1 ≤ Y)
    (hb : exponent b) (hp : p ∈ band Y b) : (p:ℝ) ≤ (Y:ℝ)^(1/2:ℝ) := by
  have h := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hu : (p:ℝ) ≤ (Y:ℝ)^b := (Nat.le_floor_iff (by positivity)).mp h
  apply hu.trans
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hy)
  rcases hb with rfl | rfl <;> norm_num

private lemma label_larger {Y p x : ℕ} {b : ℝ}
    (hy : 1 ≤ Y) (hb : exponent b) (h : p ∈ labelSet Y b x) (ho : x ∉ bad Y) :
    (Y:ℝ)^(1/2:ℝ) < ((x / p : ℕ):ℝ) := by
  obtain ⟨hband, hd, hr⟩ := mem_filter.mp h
  have hp : Nat.Prime p := (mem_filter.mp hband).2
  have hu := label_upper hy hb hband
  by_contra! hl
  have h₁ : (p:ℝ) ≤ 4*(Y:ℝ)^(1/2:ℝ) :=
    by linarith only [hu, Nat.cast_nonneg (α:=ℝ) p]
  have h₂ : ((x / p : ℕ):ℝ) ≤ 4*(Y:ℝ)^(1-1/2:ℝ) := by
    rw [show (1-1/2:ℝ) = 1/2 by norm_num]
    linarith only [hl, Nat.cast_nonneg (α:=ℝ) (x / p)]
  have ht : p * (x / p) ∈ thin Y (1/2) := label_thin hp hr h₁ h₂
  rw [Nat.mul_div_cancel' hd] at ht
  exact ho (mem_union_right _ ht)

private lemma label_unique {Y p x : ℕ} {b : ℝ}
    (hy : 1 ≤ Y) (hb : exponent b) (h : p ∈ labelSet Y b x) (ho : x ∉ bad Y) :
    labelSet Y b x = {p} := by
  apply Subset.antisymm
  · intro q hq
    obtain ⟨hband, hd, _⟩ := mem_filter.mp hq
    have hp : Nat.Prime q := (mem_filter.mp hband).2
    have hu := label_upper hy hb hband
    apply mem_singleton.mpr
    rcases label_divisors h hp hd with rfl | eq
    · rfl
    · rw [eq] at hu
      exact (not_le.mpr (label_larger hy hb h ho) hu).elim
  · exact singleton_subset_iff.mpr h

private lemma label_cube_lt {Y n p : ℕ} (hy : 0 < Y) (hn : n ≤ 2*Y)
    (hp : 4*(Y:ℝ)^(1/3:ℝ) < p) : n < p^3 := by
  have hh : (n:ℝ) ≤ 2*Y := by exact_mod_cast hn
  have h₁ : (4*(Y:ℝ)^(1/3:ℝ))^3 < (p:ℝ)^3 :=
    pow_lt_pow_left₀ hp (by positivity) (by decide)
  rw [mul_pow, label_cbrt] at h₁
  have h₂ : (n:ℝ) < (p:ℝ)^3 := by
    linarith only [hh, h₁, show (0:ℝ) < Y by exact_mod_cast hy]
  exact_mod_cast h₂

private lemma label_fifth_upper {Y n p r x : ℕ}
    (hy : 0 < Y) (hx : x ≤ Y) (hn : n ≤ 2*Y) (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hpr : p*r = x) (ho : x ∉ bad Y) (hle : p^5 ≤ n^2) :
    (p:ℝ) ≤ (Y:ℝ)^(2/5:ℝ) := by
  by_contra! hl
  have hbad : x ∉ thin Y (2/5) := fun h =>
    ho (mem_union_left _ (mem_union_right _ h))
  have h₁ := label_separate hy hx hpr hp hr hbad hl
  have h₂ : (4*(Y:ℝ)^(2/5:ℝ))^5 < (p:ℝ)^5 :=
    pow_lt_pow_left₀ h₁ (by positivity) (by decide)
  rw [mul_pow, label_fifth] at h₂
  have he : p^5 ≤ (2*Y)^2 := hle.trans (Nat.pow_le_pow_left hn 2)
  have he' : (p:ℝ)^5 ≤ (2*(Y:ℝ))^2 := by exact_mod_cast he
  nlinarith only [he', h₂, sq_nonneg (Y:ℝ)]

private lemma label_to_actual {Y n x p : ℕ} {b : ℝ} (hb : exponent b)
    (hy : 1 ≤ Y) (hn : Y ≤ n) (hn' : n ≤ 2*Y) (hx : 0 < x) (hx' : x ≤ Y)
    (ho : x ∉ bad Y) (h : p ∈ labelSet Y b x) : actual b n x := by
  obtain ⟨hband, hd, hr⟩ := mem_filter.mp h
  have hp : Nat.Prime p := (mem_filter.mp hband).2
  have hp₁ : (Y:ℝ)^(1/3:ℝ) < p :=
    (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hband).1).1
  have hbad : x ∉ thin Y (1/3) := fun hc =>
    ho (mem_union_left _ (mem_union_left _ hc))
  have hpr := Nat.mul_div_cancel' hd
  have hp₂ := label_separate hy hx' hpr hp hr hbad hp₁
  have hp₃ := label_cube_lt hy hn' hp₂
  have hle : p ≤ x / p := by
    have he := (label_upper hy hb hband).trans (label_larger hy hb h ho).le
    exact_mod_cast he
  refine ⟨?_, ?_⟩
  · intro q _ hq hq₃ hdq
    have hqp : p ≤ q := by
      rcases label_divisors h hq hdq with eq | eq
      · exact eq.ge
      · exact hle.trans eq.ge
    exact (not_le.mpr hp₃) ((Nat.pow_le_pow_left hqp 3).trans hq₃)
  · split
    · have hh := Nat.not_prime_mul hp.ne_one hr.ne_one
      rw [hpr] at hh
      exact hh
    · rename_i hne
      have hbeq : b = 2/5 := Or.resolve_left hb hne
      have hpₙ := (Nat.le_of_dvd hx hd).trans (hx'.trans hn)
      refine ⟨p, mem_Icc.mpr ⟨hp.two_le, hpₙ⟩, hp, hp₃, ?_, hd⟩
      have hb' : (p:ℝ) ≤ (Y:ℝ)^b :=
        (Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hband).1).2
      rw [hbeq] at hb'
      have h₅ := pow_le_pow_left₀ (by positivity) hb' 5
      rw [label_fifth] at h₅
      have h₅' : p^5 ≤ Y^2 := by exact_mod_cast h₅
      exact h₅'.trans (Nat.pow_le_pow_left hn 2)

private lemma label_small_hit {n x p : ℕ}
    (hx : 4 ≤ x) (hn : n < 8*x) (hp : p^5 ≤ n^2) : p < x := by
  have hx' : 64 ≤ x^3 := by
    simpa using Nat.pow_le_pow_left hx 3
  have hu : (8*x)^2 ≤ x^5 := by
    calc
      _ = 64 * x^2 := by ring
      _ ≤ x^3 * x^2 := Nat.mul_le_mul_right _ hx'
      _ = _ := by ring
  have ht : n^2 < (8*x)^2 := pow_lt_pow_left₀ hn (Nat.zero_le _) (by decide)
  exact lt_of_not_ge fun h => not_le.mpr ht (hu.trans ((Nat.pow_le_pow_left h 5).trans hp))

private lemma label_comp {n x : ℕ} {b : ℝ}
    (hx : 4 ≤ x) (hn : n < 8*x) (h : actual b n x) : ¬ Nat.Prime x := by
  have hu := h.2
  split at hu
  · exact hu
  · obtain ⟨p, _, hp, _, h₅, hd⟩ := hu
    intro hp'
    exact (label_small_hit hx hn h₅).ne ((Nat.prime_dvd_prime_iff_eq hp hp').mp hd)

private lemma label_factor {n x : ℕ} (hx : 2 ≤ x) (hxn : x ≤ n)
    (hc : ¬ Nat.Prime x) (h : rough n x) :
    n < x.minFac^3 ∧ Nat.Prime (x / x.minFac) := by
  have hx' : 0 < x := by omega
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hd := Nat.minFac_dvd x
  have hp' : x.minFac ∈ Icc 2 n :=
    mem_Icc.mpr ⟨hp.two_le, (Nat.minFac_le hx').trans hxn⟩
  have hp₃ : n < x.minFac^3 := lt_of_not_ge (fun h₃ => h _ hp' hp h₃ hd)
  refine ⟨hp₃, ?_⟩
  let r := x / x.minFac
  have hr₂ : 2 ≤ r := hp.two_le.trans (Nat.minFac_le_div hx' hc)
  have he : x.minFac * r = x := Nat.mul_div_cancel' hd
  have hr : r ∣ x := ⟨x.minFac, (mul_comm _ _).trans he |>.symm⟩
  have hq := Nat.minFac_prime (show r ≠ 1 by omega)
  have hl := Nat.minFac_le_of_dvd hq.two_le ((Nat.minFac_dvd r).trans hr)
  by_contra hnp
  have hsq : x.minFac^2 ≤ r :=
    (Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega : 0 < r) hnp)
  have hf : x.minFac^3 ≤ n := by
    calc
      _ = x.minFac * x.minFac^2 := by ring
      _ ≤ x.minFac * r := Nat.mul_le_mul_left _ hsq
      _ = x := he
      _ ≤ n := hxn
  exact (not_le.mpr hp₃) hf

private lemma label_of_actual {Y n x : ℕ} {b : ℝ} (hb : exponent b)
    (hy : 1 ≤ Y) (hn : Y ≤ n) (hn' : n ≤ 2*Y) (hx : 4 ≤ x) (hx' : x ≤ Y)
    (hnx : n < 8*x) (ho : x ∉ bad Y) (h : actual b n x) :
    (labelSet Y b x).Nonempty := by
  have hc := label_comp hx hnx h
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hd := Nat.minFac_dvd x
  obtain ⟨hp₃, hr⟩ := label_factor (by omega) (hx'.trans hn) hc h.1
  refine ⟨x.minFac, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hp⟩, hd, hr⟩⟩
  · apply (Nat.floor_lt (by positivity)).mpr
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
    rw [label_cbrt]
    exact_mod_cast hn.trans_lt hp₃
  · apply Nat.le_floor
    rcases hb with rfl | rfl
    · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
      rw [label_sqrt]
      have hs := (Nat.minFac_sq_le_self (by omega : 0 < x) hc).trans hx'
      exact_mod_cast hs
    · have hu := h.2
      rw [ite_eq_right (by norm_num : ¬ (2/5:ℝ) = 1/2)] at hu
      obtain ⟨p, _, hp', _, h₅, hdp⟩ := hu
      have hl := Nat.minFac_le_of_dvd hp'.two_le hdp
      exact label_fifth_upper hy hx' hn' hp hr (Nat.mul_div_cancel' hd) ho
        ((Nat.pow_le_pow_left hl 5).trans h₅)

theorem label_eq (b : ℝ) (hb : exponent b) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y → ∀ n ∈ J X Y, ∀ x ∈ box Y,
      x ∉ bad Y → semi Y b x = if actual b n x then (1:ℝ) else 0 := by
  filter_upwards [eventually_ge_atTop (16:ℕ)] with X hx0
  intro Y hY n hn x hx ho
  obtain ⟨hxy, hyy⟩ := hY
  obtain ⟨hyn, hny⟩ := mem_Ico.mp (mem_filter.mp hn).1
  obtain ⟨hxl, hxu⟩ := mem_Ioc.mp hx
  have hy : 1 ≤ Y := by omega
  have hn' : n ≤ 2*Y := by omega
  have hx' : x ≤ Y := by omega
  rw [label_cast]
  split
  · rename_i h
    obtain ⟨p, hp⟩ := label_of_actual hb hy hyn hn' (by omega) hx' (by omega) ho h
    rw [label_unique hy hb hp ho, card_singleton, Nat.cast_one]
  · rename_i hne
    have he : labelSet Y b x = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨p, hp⟩
      exact hne (label_to_actual hb hy hyn hn' (by omega) hx' ho hp)
    rw [he, card_empty, Nat.cast_zero]

end FB11
end
