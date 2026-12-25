import Mathlib
import Conjectures.Collatz.ScaleCensus
import Conjectures.Collatz.ScaleEnvelope

namespace ScalePopAux

theorem choose_cmp (a b A B D : ℕ) (h : ∀ i < D, a * (B - i) ≤ b * (A - i)) :
    a ^ D * Nat.choose B D ≤ b ^ D * Nat.choose A D := by
  have hprod : a ^ D * ∏ i ∈ Finset.range D, (B - i) ≤
      b ^ D * ∏ i ∈ Finset.range D, (A - i) := by
    have e1 : a ^ D = ∏ _i ∈ Finset.range D, a := by rw [Finset.prod_const, Finset.card_range]
    have e2 : b ^ D = ∏ _i ∈ Finset.range D, b := by rw [Finset.prod_const, Finset.card_range]
    rw [e1, e2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i hi => h i (Finset.mem_range.1 hi))
  have hd1 := Nat.descFactorial_eq_factorial_mul_choose B D
  have hd2 := Nat.descFactorial_eq_factorial_mul_choose A D
  rw [Nat.descFactorial_eq_prod_range] at hd1 hd2
  rw [hd1, hd2] at hprod
  have hfac : 0 < D.factorial := Nat.factorial_pos D
  have h' : D.factorial * (a ^ D * Nat.choose B D) ≤ D.factorial * (b ^ D * Nat.choose A D) := by
    calc _ = a ^ D * (D.factorial * Nat.choose B D) := by ring
      _ ≤ b ^ D * (D.factorial * Nat.choose A D) := hprod
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h' hfac

theorem choose_low (m d : ℕ) (hdm : d ≤ m) : m ^ d ≤ d ^ d * Nat.choose m d := by
  have h := choose_cmp m d m d d (by
    intro i hi
    obtain ⟨e, rfl⟩ : ∃ e, d = i + e := ⟨d - i, by omega⟩
    obtain ⟨f, rfl⟩ : ∃ f, m = i + e + f := ⟨m - (i + e), by omega⟩
    have h1 : i + e - i = e := by omega
    have h2 : i + e + f - i = e + f := by omega
    rw [h1, h2]
    have h3 : (i + e) * (e + f) = (i + e + f) * e + i * f := by ring
    rw [h3]
    exact Nat.le_add_right _ _)
  rw [Nat.choose_self, mul_one] at h
  exact h

theorem pow_ratio (k d : ℕ) (hkd : k ≤ d) : d ^ k ≤ 3 ^ (d - k) * k ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, Nat.sub_zero, mul_one]
    exact Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨j, rfl⟩ : ∃ j, d = k + j := ⟨d - k, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : ((k + j : ℕ) : ℝ) = k * (1 + (j:ℝ) / k) := by
    push_cast
    field_simp
  have h2 : (1 + (j:ℝ) / k) ≤ Real.exp ((j:ℝ) / k) := by
    have := Real.add_one_le_exp ((j:ℝ) / k)
    linarith
  have h3 : (1 + (j:ℝ) / k) ^ k ≤ Real.exp ((j:ℝ) / k) ^ k :=
    pow_le_pow_left₀ (by positivity) h2 k
  have h4 : Real.exp ((j:ℝ) / k) ^ k = Real.exp (j:ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have h5 : Real.exp (j:ℝ) ≤ (3:ℝ) ^ j := by
    have e : Real.exp (j:ℝ) = Real.exp 1 ^ j := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [e]
    apply pow_le_pow_left₀ (Real.exp_pos 1).le
    have := Real.exp_one_lt_d9
    linarith
  have key : (((k + j : ℕ) : ℝ)) ^ k ≤ (3:ℝ) ^ j * (k:ℝ) ^ k := by
    rw [h1, mul_pow]
    calc (k:ℝ) ^ k * (1 + (j:ℝ) / k) ^ k ≤ (k:ℝ) ^ k * (3:ℝ) ^ j := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc _ ≤ _ := h3
            _ = _ := h4
            _ ≤ _ := h5
      _ = _ := by ring
  exact_mod_cast key

theorem scale_mono (n k d : ℕ) (hkd : k ≤ d) (hdn : 12 * d ≤ n) :
    (4 * d) ^ d * n ^ k ≤ n ^ d * (4 * k) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, d = k + j := ⟨d - k, by omega⟩
  have h1 : (k + j) ^ k ≤ 3 ^ j * k ^ k := by
    have := pow_ratio k (k + j) (by omega)
    rwa [Nat.add_sub_cancel_left] at this
  have h2 : 3 * (4 * (k + j)) ≤ n := by omega
  calc (4 * (k + j)) ^ (k + j) * n ^ k
      = (4 ^ k * (k + j) ^ k) * ((4 * (k + j)) ^ j * n ^ k) := by
        rw [pow_add, mul_pow 4 (k + j) k]
        ring
    _ ≤ (4 ^ k * (3 ^ j * k ^ k)) * ((4 * (k + j)) ^ j * n ^ k) := by gcongr
    _ = (4 * k) ^ k * ((3 * (4 * (k + j))) ^ j * n ^ k) := by
        rw [mul_pow 3 (4 * (k + j)) j, mul_pow 4 k k]
        ring
    _ ≤ (4 * k) ^ k * (n ^ j * n ^ k) := by gcongr
    _ = n ^ (k + j) * (4 * k) ^ k := by ring

theorem term_nat (n k d : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (hdn : 12 * d ≤ n) :
    n ^ k * (2 * 3 ^ (d - 1)) ≤ Nat.choose (n + 2 - 3 * d) d * (4 * k) ^ k := by
  have hd1 : 1 ≤ d := le_trans hk hkd
  set m := n + 2 - 3 * d with hm
  have hdm : d ≤ m := by omega
  have h3m : 3 * n ≤ 4 * m := by omega
  have hq : 2 * 3 ^ (d - 1) ≤ 3 ^ d := by
    obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [he, Nat.add_sub_cancel, pow_succ]
    omega
  have hc := choose_low m d hdm
  have hs := scale_mono n k d hkd hdn
  have hpos : 0 < (4 * d) ^ d := by positivity
  have key : (4 * d) ^ d * (n ^ k * (2 * 3 ^ (d - 1))) ≤
      (4 * d) ^ d * (Nat.choose m d * (4 * k) ^ k) := by
    calc (4 * d) ^ d * (n ^ k * (2 * 3 ^ (d - 1)))
        ≤ (4 * d) ^ d * (n ^ k * 3 ^ d) := by gcongr
      _ = 3 ^ d * ((4 * d) ^ d * n ^ k) := by ring
      _ ≤ 3 ^ d * (n ^ d * (4 * k) ^ k) := by gcongr
      _ = (3 * n) ^ d * (4 * k) ^ k := by rw [mul_pow 3 n d]; ring
      _ ≤ (4 * m) ^ d * (4 * k) ^ k := by gcongr
      _ = 4 ^ d * m ^ d * (4 * k) ^ k := by rw [mul_pow 4 m d]
      _ ≤ 4 ^ d * (d ^ d * Nat.choose m d) * (4 * k) ^ k := by gcongr
      _ = (4 * d) ^ d * (Nat.choose m d * (4 * k) ^ k) := by rw [mul_pow 4 d d]; ring
  exact Nat.le_of_mul_le_mul_left key hpos

theorem term_bound (n k d : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (hdn : 12 * d ≤ n) :
    (n:ℝ) ^ k / (((4 * k) ^ k : ℕ) : ℝ) ≤
      (Nat.choose (n + 2 - 3 * d) d : ℝ) / ((2 * 3 ^ (d - 1) : ℕ) : ℝ) := by
  have h := term_nat n k d hk hkd hdn
  have hX : (0:ℝ) < (((4 * k) ^ k : ℕ) : ℝ) := by
    have : 0 < (4 * k) ^ k := pow_pos (by omega) k
    exact_mod_cast this
  have hQ : (0:ℝ) < ((2 * 3 ^ (d - 1) : ℕ) : ℝ) := by
    have : 0 < 2 * 3 ^ (d - 1) := by positivity
    exact_mod_cast this
  rw [div_le_div_iff₀ hX hQ]
  exact_mod_cast h

end ScalePopAux

theorem Conjectures.Collatz.ScalePopulation : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; ∀ r n k : ℕ, 1 ≤ k → 24 * r ≤ n → let s := (Finset.Icc 3 (6 ^ r)).filter (fun x => P r x = true ∧ 3 ^ k ≤ 4 * x); s.card * n ^ k ≤ r * A n r * (4 * k) ^ k)) := by
  classical
  intro T Tn P Y I A r n k hk hn s
  let F : Finset ℕ := (Finset.Icc 3 (6 ^ r)).filter
    (fun z => ∃ p : ℕ, 0 < p ∧ p ≤ r ∧ Tn p z = z ∧ ∀ i : ℕ, i < p → Tn i z ≤ z)
  have hC : (∑ z ∈ F, ((Nat.choose (n + 2 - 3 * Nat.log 3 (4 * z)) (Nat.log 3 (4 * z)) : ℝ) /
      ((2 * 3 ^ (Nat.log 3 (4 * z) - 1) : ℕ) : ℝ))) ≤ (A n r : ℝ) :=
    Conjectures.Collatz.ScaleCensus n r
  let H : ℕ := ((Finset.Icc 3 (6 ^ r)).filter (fun z => P r z = true)).sup (fun z => z)
  have hE : (∀ x : ℕ, 2 < x → P r x = true → x ≤ H) ∧ (0 < H → 2 < H ∧ P r H = true) ∧
      Nat.log 3 (4 * H) ≤ 2 * r :=
    Conjectures.Collatz.ScaleEnvelope r
  have hH6 : H ≤ 6 ^ r :=
    Finset.sup_le (fun b hb => (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).2)
  have hTadd : ∀ a b z, Tn (a + b) z = Tn b (Tn a z) := by
    intro a b z
    induction b with
    | zero => rfl
    | succ b ih =>
      show T (Tn (a + b) z) = T (Tn b (Tn a z))
      rw [ih]
  have hTper : ∀ a x, Tn a x = x → ∀ q, Tn (a * q) x = x := by
    intro a x hx q
    induction q with
    | zero => rw [Nat.mul_zero]; rfl
    | succ q ih => rw [Nat.mul_succ, hTadd, ih, hx]
  have hTmod : ∀ a x, Tn a x = x → ∀ m, Tn m x = Tn (m % a) x := by
    intro a x hx m
    conv_lhs => rw [← Nat.div_add_mod m a]
    rw [hTadd, hTper a x hx]
  have hex : ∀ x ∈ s, ∃ a j : ℕ, 1 ≤ a ∧ a ≤ r ∧ Tn a x = x ∧ j < a ∧
      ∀ i, i < a → Tn i x ≤ Tn j x := by
    intro x hx
    have hx' := Finset.mem_filter.1 hx
    obtain ⟨_, ht⟩ := of_decide_eq_true hx'.2.1
    obtain ⟨a, ha⟩ := Finset.card_pos.mp ht
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha3, ha4⟩ := Finset.mem_Icc.mp ha1
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range a) (fun i => Tn i x)
      ⟨0, Finset.mem_range.2 (by omega)⟩
    exact ⟨a, j, ha3, ha4, ha2, Finset.mem_range.1 hj,
      fun i hi => hjmax i (Finset.mem_range.2 hi)⟩
  choose! per jj hp1 hp2 hp3 hjj hmax using hex
  let g : ℕ → ℕ := fun x => Tn (jj x) x
  have hgper : ∀ x ∈ s, Tn (per x) (g x) = g x := by
    intro x hx
    show Tn (per x) (Tn (jj x) x) = Tn (jj x) x
    rw [← hTadd, add_comm, hTadd, hp3 x hx]
  have hgmax : ∀ x ∈ s, ∀ i, Tn i (g x) ≤ g x := by
    intro x hx i
    show Tn i (Tn (jj x) x) ≤ Tn (jj x) x
    rw [← hTadd, hTmod (per x) x (hp3 x hx)]
    exact hmax x hx _ (Nat.mod_lt _ (by have := hp1 x hx; omega))
  have hxg : ∀ x ∈ s, x ≤ g x := fun x hx => hmax x hx 0 (by have := hp1 x hx; omega)
  have hback : ∀ x ∈ s, Tn ((per x - jj x) % per x) (g x) = x := by
    intro x hx
    rw [← hTmod (per x) (g x) (hgper x hx) (per x - jj x)]
    show Tn (per x - jj x) (Tn (jj x) x) = x
    rw [← hTadd, Nat.add_sub_of_le (le_of_lt (hjj x hx)), hp3 x hx]
  have hx3 : ∀ x ∈ s, 3 ≤ x ∧ 3 ^ k ≤ 4 * x := by
    intro x hx
    have hx' := Finset.mem_filter.1 hx
    exact ⟨(Finset.mem_Icc.1 hx'.1).1, hx'.2.2⟩
  have hgP : ∀ x ∈ s, P r (g x) = true := by
    intro x hx
    have h1 : 0 < g x := by have := hx3 x hx; have := hxg x hx; omega
    have h2 : 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a (g x) : ℕ) = g x)).card :=
      Finset.card_pos.2 ⟨per x, Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨hp1 x hx, hp2 x hx⟩, hgper x hx⟩⟩
    exact decide_eq_true ⟨h1, h2⟩
  let G : Finset ℕ := F.filter (fun z => k ≤ Nat.log 3 (4 * z) ∧ Nat.log 3 (4 * z) ≤ 2 * r)
  have hgG : ∀ x ∈ s, g x ∈ G := by
    intro x hx
    have h3 := hx3 x hx
    have hxle := hxg x hx
    have hgH : g x ≤ H := hE.1 (g x) (by omega) (hgP x hx)
    have hgF : g x ∈ F := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hgH.trans hH6⟩,
      ⟨per x, by have := hp1 x hx; omega, hp2 x hx, hgper x hx, fun i _ => hgmax x hx i⟩⟩
    have hgk : k ≤ Nat.log 3 (4 * g x) :=
      Nat.le_log_of_pow_le (by norm_num) (le_trans h3.2 (by omega))
    have hgd : Nat.log 3 (4 * g x) ≤ 2 * r :=
      (Nat.log_mono_right (by omega : 4 * g x ≤ 4 * H)).trans hE.2.2
    exact Finset.mem_filter.2 ⟨hgF, hgk, hgd⟩
  have hfib : ∀ z ∈ s.image g, (s.filter (fun x => g x = z)).card ≤ r := by
    intro z _
    calc (s.filter (fun x => g x = z)).card
        ≤ ((Finset.range r).image (fun i => Tn i z)).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨hxs, hgz⟩ := Finset.mem_filter.1 hx
          rw [Finset.mem_image]
          refine ⟨(per x - jj x) % per x, Finset.mem_range.2 ?_, ?_⟩
          · have := Nat.mod_lt (per x - jj x) (show 0 < per x by have := hp1 x hxs; omega)
            have := hp2 x hxs
            omega
          · rw [← hgz]
            exact hback x hxs
      _ ≤ (Finset.range r).card := Finset.card_image_le
      _ = r := Finset.card_range r
  have hcount : s.card ≤ r * (s.image g).card := Finset.card_le_mul_card_image (f := g) s r hfib
  have himg : (s.image g).card ≤ G.card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact hgG x hx
  have hscard : s.card ≤ r * G.card := hcount.trans (Nat.mul_le_mul_left _ himg)
  have hterm : ∀ z ∈ G, (n:ℝ) ^ k / (((4 * k) ^ k : ℕ) : ℝ) ≤
      ((Nat.choose (n + 2 - 3 * Nat.log 3 (4 * z)) (Nat.log 3 (4 * z)) : ℝ) /
        ((2 * 3 ^ (Nat.log 3 (4 * z) - 1) : ℕ) : ℝ)) := by
    intro z hz
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hz
    exact ScalePopAux.term_bound n k _ hk h1 (by omega)
  have hsum1 := Finset.sum_le_sum hterm
  have hsum2 : (∑ z ∈ G, ((Nat.choose (n + 2 - 3 * Nat.log 3 (4 * z)) (Nat.log 3 (4 * z)) : ℝ) /
      ((2 * 3 ^ (Nat.log 3 (4 * z) - 1) : ℕ) : ℝ))) ≤
      ∑ z ∈ F, ((Nat.choose (n + 2 - 3 * Nat.log 3 (4 * z)) (Nat.log 3 (4 * z)) : ℝ) /
      ((2 * 3 ^ (Nat.log 3 (4 * z) - 1) : ℕ) : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun z _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hX : (0:ℝ) < (((4 * k) ^ k : ℕ) : ℝ) := by
    have : 0 < (4 * k) ^ k := pow_pos (by omega) k
    exact_mod_cast this
  have hreal : (G.card : ℝ) * (n:ℝ) ^ k ≤ (A n r : ℝ) * (((4 * k) ^ k : ℕ) : ℝ) := by
    have h := hsum1.trans (hsum2.trans hC)
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hX] at h
    exact h
  have hnat : G.card * n ^ k ≤ A n r * (4 * k) ^ k := by exact_mod_cast hreal
  calc s.card * n ^ k ≤ (r * G.card) * n ^ k := Nat.mul_le_mul_right _ hscard
    _ = r * (G.card * n ^ k) := by ring
    _ ≤ r * (A n r * (4 * k) ^ k) := Nat.mul_le_mul_left _ hnat
    _ = r * A n r * (4 * k) ^ k := by ring
