import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Conjectures.Collatz

private lemma lte_four (m : ℕ) :
    ∃ c : ℕ, c % 3 ≠ 0 ∧ 4 ^ (3 ^ m) = 1 + 3 ^ (m + 1) * c := by
  induction m with
  | zero =>
    exact ⟨1, by decide, by decide⟩
  | succ m ih =>
    rcases ih with ⟨c, hc, heq⟩
    refine ⟨c + 3 ^ (m + 1) * c ^ 2 + 3 ^ (2 * m + 1) * c ^ 3, ?_, ?_⟩
    · have h1 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
      have h2 : 3 ∣ 3 ^ (2 * m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero (2 * m))
      rcases h1 with ⟨r1, hr1⟩
      rcases h2 with ⟨r2, hr2⟩
      have hrewrite :
          c + 3 ^ (m + 1) * c ^ 2 + 3 ^ (2 * m + 1) * c ^ 3 =
            c + 3 * (r1 * c ^ 2 + r2 * c ^ 3) := by
        rw [hr1, hr2]; ring
      rw [hrewrite, Nat.add_mul_mod_self_left]
      exact hc
    · calc
        4 ^ (3 ^ (m + 1)) = (4 ^ (3 ^ m)) ^ 3 := by rw [pow_succ, pow_mul]
        _ = (1 + 3 ^ (m + 1) * c) ^ 3 := by rw [heq]
        _ = 1 + 3 * 3 ^ (m + 1) * c + 3 * (3 ^ (m + 1)) ^ 2 * c ^ 2 +
            (3 ^ (m + 1)) ^ 3 * c ^ 3 := by ring
        _ = 1 + 3 ^ (m + 2) * (c + 3 ^ (m + 1) * c ^ 2 + 3 ^ (2 * m + 1) * c ^ 3) := by
          have ha : 3 * 3 ^ (m + 1) = 3 ^ (m + 2) := by
            rw [pow_succ 3 (m + 1), mul_comm]
          have hb : 3 * (3 ^ (m + 1)) ^ 2 = 3 ^ (m + 2) * 3 ^ (m + 1) := by
            rw [← ha]; ring
          have hc' : (3 ^ (m + 1)) ^ 3 = 3 ^ (m + 2) * 3 ^ (2 * m + 1) := by
            rw [← pow_mul, ← pow_add]
            congr 1; omega
          rw [ha, hb, hc']; ring

private lemma two_pow_q_modEq (k : ℕ) (hk : 0 < k) :
    Nat.ModEq (3 ^ k) (2 ^ (2 * 3 ^ (k - 1))) 1 := by
  rcases lte_four (k - 1) with ⟨c, _, hc⟩
  have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [h1] at hc
  have h2 : 2 ^ (2 * 3 ^ (k - 1)) = 4 ^ (3 ^ (k - 1)) := by
    rw [pow_mul]; rfl
  rw [h2, hc]
  exact Nat.add_mul_mod_self_left 1 (3 ^ k) c

private lemma three_pow_odd (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_pow_odd_mod_three (n : ℕ) (hn : n % 2 = 1) : 2 ^ n % 3 = 2 := by
  have h2 : ∀ r : ℕ, 2 ^ (2 * r) % 3 = 1 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      have : 2 ^ (2 * (r + 1)) = 2 ^ (2 * r) * 4 := by
        rw [mul_add, pow_add]; rfl
      rw [this, Nat.mul_mod, ih]
  have hsplit : n = 2 * (n / 2) + 1 := by omega
  rw [hsplit, pow_succ, Nat.mul_mod, h2 (n / 2)]

private lemma two_pow_half_not_modEq (k : ℕ) (hk : 0 < k) :
    ¬ Nat.ModEq (3 ^ k) (2 ^ (3 ^ (k - 1))) 1 := by
  intro h
  have hdvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (Nat.ne_of_gt hk)
  have h3 : Nat.ModEq 3 (2 ^ (3 ^ (k - 1))) 1 := h.of_dvd hdvd
  have hmod : 2 ^ (3 ^ (k - 1)) % 3 = 2 := two_pow_odd_mod_three _ (three_pow_odd _)
  change 2 ^ (3 ^ (k - 1)) % 3 = 1 % 3 at h3
  omega

private lemma two_pow_third_not_modEq (k : ℕ) (hk : 2 ≤ k) :
    ¬ Nat.ModEq (3 ^ k) (2 ^ (2 * 3 ^ (k - 2))) 1 := by
  intro h
  rcases lte_four (k - 2) with ⟨c, hc_mod, hc⟩
  have h1 : k - 2 + 1 = k - 1 := by omega
  rw [h1] at hc
  have h2 : 2 ^ (2 * 3 ^ (k - 2)) = 4 ^ (3 ^ (k - 2)) := by
    rw [pow_mul]; rfl
  rw [h2, hc] at h
  change (1 + 3 ^ (k - 1) * c) % 3 ^ k = 1 % 3 ^ k at h
  have hk_eq : 3 ^ k = 3 ^ (k - 1) * 3 := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
  have hpos : 0 < 3 ^ (k - 1) := Nat.pow_pos (by decide)
  have h1_lt : 1 < 3 ^ k := by
    rw [hk_eq]; omega
  rw [Nat.mod_eq_of_lt h1_lt] at h
  have hdvd : 3 ^ k ∣ 3 ^ (k - 1) * c := by
    have hdiv := Nat.div_add_mod (1 + 3 ^ (k - 1) * c) (3 ^ k)
    rw [h] at hdiv
    refine ⟨(1 + 3 ^ (k - 1) * c) / 3 ^ k, ?_⟩
    omega
  rw [hk_eq] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have h3c : c = 3 * q := Nat.eq_of_mul_eq_mul_left hpos (by rw [hq, mul_assoc])
  omega

private lemma two_pow_mod_modEq {m a b : ℕ}
    (ha : Nat.ModEq m (2 ^ a) 1) (hb : Nat.ModEq m (2 ^ b) 1) :
    Nat.ModEq m (2 ^ (a % b)) 1 := by
  have hbq : Nat.ModEq m (2 ^ (b * (a / b))) 1 := by
    rw [pow_mul]
    simpa using hb.pow (a / b)
  have h1 : Nat.ModEq m (1 * 2 ^ (a % b)) (2 ^ (b * (a / b)) * 2 ^ (a % b)) :=
    hbq.symm.mul_right (2 ^ (a % b))
  rw [one_mul, ← pow_add, Nat.div_add_mod] at h1
  exact h1.trans ha

private lemma two_pow_gcd_modEq {m : ℕ} :
    ∀ b a : ℕ, Nat.ModEq m (2 ^ a) 1 → Nat.ModEq m (2 ^ b) 1 →
      Nat.ModEq m (2 ^ Nat.gcd a b) 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a ha hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    · rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero hb0)) b hb (two_pow_mod_modEq ha hb)

private lemma coprime_of_not_dvd_two {r : ℕ} (h : ¬ 2 ∣ r) : Nat.Coprime 2 r := by
  have h1 := Nat.gcd_dvd_left 2 r
  have h2 := Nat.gcd_dvd_right 2 r
  have hle : Nat.gcd 2 r ≤ 2 := Nat.le_of_dvd (by decide) h1
  have hpos : 0 < Nat.gcd 2 r := Nat.gcd_pos_of_pos_left r (by decide)
  have hne2 : Nat.gcd 2 r ≠ 2 := fun heq => h (heq ▸ h2)
  show Nat.gcd 2 r = 1
  omega

private lemma coprime_of_not_dvd_three {r : ℕ} (h : ¬ 3 ∣ r) : Nat.Coprime 3 r := by
  have h1 := Nat.gcd_dvd_left 3 r
  have h2 := Nat.gcd_dvd_right 3 r
  have hle : Nat.gcd 3 r ≤ 3 := Nat.le_of_dvd (by decide) h1
  have hpos : 0 < Nat.gcd 3 r := Nat.gcd_pos_of_pos_left r (by decide)
  have hne3 : Nat.gcd 3 r ≠ 3 := fun heq => h (heq ▸ h2)
  have hne2 : Nat.gcd 3 r ≠ 2 := by
    intro heq; rw [heq] at h1; exact absurd h1 (by decide)
  show Nat.gcd 3 r = 1
  omega

private lemma dvd_two_mul_three_pow {m g : ℕ}
    (hdvd : g ∣ 2 * 3 ^ m) (hlt : g < 2 * 3 ^ m) :
    g ∣ 3 ^ m ∨ (1 ≤ m ∧ g ∣ 2 * 3 ^ (m - 1)) := by
  rcases hdvd with ⟨r, hr⟩
  have hpos : 0 < 2 * 3 ^ m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hr2 : 2 ≤ r := by
    by_contra hlt2
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl <;> omega
  by_cases h2 : 2 ∣ r
  · left
    rcases h2 with ⟨r', rfl⟩
    refine ⟨r', ?_⟩
    linarith
  · right
    have hr_dvd : r ∣ 2 * 3 ^ m := ⟨g, by rw [hr, mul_comm]⟩
    have hcop2 : Nat.Coprime r 2 := (coprime_of_not_dvd_two h2).symm
    have hr_dvd3m : r ∣ 3 ^ m := hcop2.dvd_of_dvd_mul_left hr_dvd
    have hm : 1 ≤ m := by
      by_contra hm0
      have hm' : m = 0 := by omega
      subst hm'
      have : r ≤ 1 := Nat.le_of_dvd (by decide) hr_dvd3m
      omega
    have h3 : 3 ∣ r := by
      by_contra h3
      have hcop3m : Nat.Coprime (3 ^ m) r := (coprime_of_not_dvd_three h3).pow_left m
      have hr1 : r ∣ 1 := by
        have := Nat.dvd_gcd hr_dvd3m (dvd_refl r)
        rwa [hcop3m.gcd_eq_one] at this
      have : r ≤ 1 := Nat.le_of_dvd (by decide) hr1
      omega
    rcases h3 with ⟨r', rfl⟩
    refine ⟨hm, r', ?_⟩
    have hm_eq : 3 ^ m = 3 * 3 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    rw [hm_eq] at hr
    linarith

private lemma two_pow_not_modEq_one_of_lt {k d : ℕ} (hk : 0 < k)
    (hd0 : 0 < d) (hd : d < 2 * 3 ^ (k - 1)) :
    ¬ Nat.ModEq (3 ^ k) (2 ^ d) 1 := by
  intro h
  set g := Nat.gcd d (2 * 3 ^ (k - 1))
  have hg_mod : Nat.ModEq (3 ^ k) (2 ^ g) 1 :=
    two_pow_gcd_modEq (2 * 3 ^ (k - 1)) d h (two_pow_q_modEq k hk)
  have hg_dvd : g ∣ 2 * 3 ^ (k - 1) := Nat.gcd_dvd_right d _
  have hg_le : g ≤ d := Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d _)
  have hg_lt : g < 2 * 3 ^ (k - 1) := lt_of_le_of_lt hg_le hd
  rcases dvd_two_mul_three_pow hg_dvd hg_lt with ⟨t, ht⟩ | ⟨hm1, ⟨t, ht⟩⟩
  · have hhalf : Nat.ModEq (3 ^ k) (2 ^ (3 ^ (k - 1))) 1 := by
      rw [ht, pow_mul]
      simpa using hg_mod.pow t
    exact two_pow_half_not_modEq k hk hhalf
  · have hk2 : 2 ≤ k := by omega
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub] at ht
    have hthird : Nat.ModEq (3 ^ k) (2 ^ (2 * 3 ^ (k - 2))) 1 := by
      rw [ht, pow_mul]
      simpa using hg_mod.pow t
    exact two_pow_third_not_modEq k hk2 hthird

private lemma two_pow_inj_on_range {k a b : ℕ} (hk : 0 < k)
    (ha : a < 2 * 3 ^ (k - 1)) (hb : b < 2 * 3 ^ (k - 1))
    (heq : Nat.ModEq (3 ^ k) (2 ^ a) (2 ^ b)) : a = b := by
  set q := 2 * 3 ^ (k - 1)
  have hstep : ∀ x y : ℕ, x < q → y < q → x ≤ y →
      Nat.ModEq (3 ^ k) (2 ^ x) (2 ^ y) → x = y := by
    intro x y hx hy hxy hmod
    by_contra hne
    have hlt : x < y := lt_of_le_of_ne hxy hne
    have hqmod : Nat.ModEq (3 ^ k) (2 ^ q) 1 := two_pow_q_modEq k hk
    have h1 : Nat.ModEq (3 ^ k) (2 ^ (q - x) * 2 ^ x) (2 ^ (q - x) * 2 ^ y) :=
      hmod.mul_left (2 ^ (q - x))
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hx)] at h1
    have hexp : q - x + y = q + (y - x) := by omega
    rw [← pow_add, hexp, pow_add] at h1
    have h2 : Nat.ModEq (3 ^ k) (2 ^ q * 2 ^ (y - x)) (1 * 2 ^ (y - x)) :=
      hqmod.mul_right (2 ^ (y - x))
    rw [one_mul] at h2
    have h3 : Nat.ModEq (3 ^ k) (2 ^ (y - x)) 1 :=
      (hqmod.symm.trans (h1.trans h2)).symm
    exact two_pow_not_modEq_one_of_lt hk (by omega) (by omega) h3
  rcases le_total a b with hab | hba
  · exact hstep a b ha hb hab heq
  · exact (hstep b a hb ha hba heq.symm).symm

private lemma two_pow_mod_three_ne_zero (a : ℕ) : 2 ^ a % 3 ≠ 0 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod]
    omega

private lemma card_filter_mod_three_ne_zero (m : ℕ) :
    ((Finset.range (3 * m)).filter (fun r => r % 3 ≠ 0)).card = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by omega
    rw [hsplit, Finset.range_add_one, Finset.range_add_one, Finset.range_add_one]
    have h0 : (3 * m) % 3 = 0 := by omega
    simp [Finset.filter_insert, h0, ih]
    omega

end Conjectures.Collatz

theorem Conjectures.Collatz.ReturnUnits : (by
  classical
  exact (let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ k u : ℕ, 0 < k → u % 3 ≠ 0 → ∃ a : ℕ, a < q k ∧ ∀ t : ℕ, (Nat.ModEq (3 ^ k) (2 ^ t) u ↔ t % (q k) = a))) := by
  dsimp only
  intro k u hk hu
  set q := 2 * 3 ^ (k - 1)
  set f : ℕ → ℕ := fun a => 2 ^ a % 3 ^ k
  set U := (Finset.range (3 ^ k)).filter (fun r => r % 3 ≠ 0)
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (Nat.ne_of_gt hk)
  have hsub : (Finset.range q).image f ⊆ U := by
    intro r hr
    rcases Finset.mem_image.1 hr with ⟨a, _, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    rw [Nat.mod_mod_of_dvd _ h3dvd]
    exact Conjectures.Collatz.two_pow_mod_three_ne_zero a
  have hinj : Set.InjOn f (Finset.range q) := by
    intro a ha b hb hab
    exact Conjectures.Collatz.two_pow_inj_on_range hk
      (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  have hcard_img : ((Finset.range q).image f).card = q := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcard_U : U.card = q := by
    have hk_eq : 3 ^ k = 3 * 3 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    dsimp only [U]
    rw [hk_eq]
    exact Conjectures.Collatz.card_filter_mod_three_ne_zero (3 ^ (k - 1))
  have heq_set : (Finset.range q).image f = U :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, hcard_U])
  have hu_mem : u % 3 ^ k ∈ U := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    rw [Nat.mod_mod_of_dvd _ h3dvd]
    exact hu
  rw [← heq_set] at hu_mem
  rcases Finset.mem_image.1 hu_mem with ⟨a, ha_mem, ha_eq⟩
  have ha_lt : a < q := Finset.mem_range.1 ha_mem
  have ha_mod : Nat.ModEq (3 ^ k) (2 ^ a) u := ha_eq
  refine ⟨a, ha_lt, fun t => ?_⟩
  have hq_pos : 0 < q := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have ht_mod : Nat.ModEq (3 ^ k) (2 ^ t) (2 ^ (t % q)) := by
    have hdiv : q * (t / q) + t % q = t := Nat.div_add_mod t q
    have hqpow : Nat.ModEq (3 ^ k) (2 ^ (q * (t / q))) 1 := by
      rw [pow_mul]
      simpa using (Conjectures.Collatz.two_pow_q_modEq k hk).pow (t / q)
    have hmul : Nat.ModEq (3 ^ k) (2 ^ (q * (t / q)) * 2 ^ (t % q)) (1 * 2 ^ (t % q)) :=
      hqpow.mul_right (2 ^ (t % q))
    rw [← pow_add, hdiv, one_mul] at hmul
    exact hmul
  constructor
  · intro h
    have hta : Nat.ModEq (3 ^ k) (2 ^ (t % q)) (2 ^ a) :=
      (ht_mod.symm.trans h).trans ha_mod.symm
    exact Conjectures.Collatz.two_pow_inj_on_range hk (Nat.mod_lt t hq_pos) ha_lt hta
  · intro h
    rw [h] at ht_mod
    exact ht_mod.trans ha_mod
