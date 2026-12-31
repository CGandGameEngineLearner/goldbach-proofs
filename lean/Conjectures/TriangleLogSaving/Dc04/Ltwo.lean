import Conjectures.TriangleLogSaving.Dc04.AP
import Conjectures.TriangleLogSaving.Dc04.Factors

open Finset
open scoped Classical
noncomputable section
namespace DR

private theorem phiCover (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    prodP s ≤ 2^s.card * (prodP s).totient := by
  unfold prodP
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have a := hs p (mem_insert_self _ _)
    have b : ∀ q ∈ s, Nat.Prime q := fun q h => hs q (mem_insert_of_mem h)
    have hc : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes a (b q h)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hp, Nat.totient_mul hc, Nat.totient_prime a, card_insert_of_notMem hp,
      pow_succ]
    apply (Nat.mul_le_mul (show p ≤ 2*(p-1) by have := a.two_le; omega) (ih b)).trans
    exact le_of_eq (by ring)

private theorem phiMass {K M : ℕ} (hk : K ≤ M) :
    (∑ s ∈ mods K, (1:ℝ)/(prodP s).totient) ≤ (1 + Real.log M)^2 := by
  let S := (mods K).sigma fun s => s.powerset
  let F (x : (s : Finset ℕ) × Finset ℕ) := (prodP (x.1 \ x.2), prodP x.2)
  let w (x : ℕ × ℕ) : ℝ := (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹
  have key (x) (hx : x ∈ S) : (F x).1 * (F x).2 = prodP x.1 :=
    prod_sdiff (mem_powerset.mp (mem_sigma.mp hx).2)
  have inj : Set.InjOn F S := by
    rintro ⟨s,u⟩ hs ⟨t,v⟩ ht h
    have hst : prodP s = prodP t := (key _ hs).symm.trans (by rw [h, key _ ht])
    have a := (mem_sigma.mp hs).1
    have b := (mem_sigma.mp ht).1
    have hu := mem_powerset.mp (mem_sigma.mp hs).2
    have hv := mem_powerset.mp (mem_sigma.mp ht).2
    have h1 : s = t := (prodP_factors a).symm.trans
      ((congrArg Nat.primeFactors hst).trans (prodP_factors b))
    have h2 : u = v := (Nat.primeFactors_prod (s := u) (fun _ hq => of_mod a (hu hq))).symm.trans
      ((congrArg Nat.primeFactors (show prodP u = prodP v from congrArg Prod.snd h)).trans
        (Nat.primeFactors_prod (fun _ hq => of_mod b (hv hq))))
    simp [h1, h2]
  have sub : S.image F ⊆ Icc 1 M ×ˢ Icc 1 M := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have a := (mem_sigma.mp hx).1
    have b := prodP_pos a
    have c := (prodP_le a).trans hk
    rw [← key _ hx] at b c
    have hl : 0 < (F x).1 := Nat.pos_of_ne_zero (by intro hh; simp [hh] at b)
    have hr : 0 < (F x).2 := Nat.pos_of_ne_zero (by intro hh; simp [hh] at b)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hl,(Nat.le_mul_of_pos_right _ hr).trans c⟩,
      mem_Icc.mpr ⟨hr,(Nat.le_mul_of_pos_left _ hl).trans c⟩⟩
  calc
    _ ≤ ∑ x ∈ S.image F, w x := by
      rw [sum_image inj]
      unfold S
      rw [sum_sigma]
      apply sum_le_sum
      intro s hs
      have h := prodP_pos hs
      have hp := Nat.totient_pos.mpr h
      have eq (t : Finset ℕ) (ht : t ∈ s.powerset) :
          w (F ⟨s,t⟩) = ((prodP s : ℝ))⁻¹ := by
        unfold w
        rw [← mul_inv, ← Nat.cast_mul, key _ (mem_sigma.mpr ⟨hs,ht⟩)]
      rw [sum_congr rfl eq, sum_const, card_powerset, nsmul_eq_mul, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast phiCover s (fun _ hq => of_mod hs hq)
    _ ≤ ∑ x ∈ Icc 1 M ×ˢ Icc 1 M, w x :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; unfold w; positivity)
    _ = (harmonic M : ℝ)^2 := by
      simp only [sum_product, w, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast, sq, sum_mul, mul_sum]
      rw [sum_comm]
    _ ≤ _ := by
      have h := harmonic_le_one_add_log M
      have h0 : 0 ≤ (harmonic M : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        exact sum_nonneg (by intros; positivity)
      gcongr

private theorem periodicSum (f : ℕ → ℝ) (d : ℕ) (u : ℝ) (hd : 0 < d) (hu : 0 ≤ u)
    (hb : ∀ n, f n ≤ 1) (hp : ∀ n, f (d+n) = f n)
    (he : ∑ n ∈ range d, f n = d*u) (M : ℕ) :
    ∑ n ∈ range M, f n ≤ M*u + d := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases h : M < d
    · calc
        _ ≤ ∑ _i ∈ range M, (1:ℝ) := sum_le_sum fun n _ => hb n
        _ = M := by simp
        _ ≤ (d:ℝ) := by exact_mod_cast h.le
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · have h' := ih (M-d) (by omega)
      conv_lhs => rw [show M = d+(M-d) by omega]
      rw [sum_range_add, he]
      simp_rw [hp]
      rw [Nat.cast_sub (by omega : d ≤ M)] at h'
      linarith

private theorem crossUp {K : ℕ} {s t : Finset ℕ} (hs : s ∈ mods K) (ht : t ∈ mods K)
    (M : ℕ) : (∑ n ∈ range M, term s n * term t n) ≤
    (if s = t then (M:ℝ)*(1/(prodP s).totient) else 0) + (K:ℝ)^2 := by
  let d := prodP (s ∪ t)
  have hd : 0 < d := prod_pos fun _ h =>
    ((mem_union.mp h).elim (of_mod hs) (of_mod ht)).pos
  have hds : prodP s ∣ d := prod_dvd_prod_of_subset s _ (fun i => i) subset_union_left
  have hdt : prodP t ∣ d := prod_dvd_prod_of_subset t _ (fun i => i) subset_union_right
  have hle : d ≤ K^2 := by
    have hi : 1 ≤ prodP (s ∩ t) := prod_pos fun _ h => (of_mod hs (mem_inter.mp h).1).pos
    calc
      _ ≤ d * prodP (s ∩ t) := Nat.le_mul_of_pos_right _ hi
      _ = prodP s * prodP t := prod_union_inter
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul (prodP_le hs) (prodP_le ht)
  let u : ℝ := if s = t then 1/(prodP s).totient else 0
  have he : (∑ a ∈ range d, term s a * term t a) = d*u := by
    rw [cross_avg hs ht]
    simp [u, d, mul_ite, div_eq_mul_inv]
  have hb (n : ℕ) : term s n * term t n ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (term_bound hs n) (abs_nonneg _)).trans (by simpa using term_bound ht n)
  have hp (n : ℕ) : term s (d+n) * term t (d+n) = term s n * term t n := by
    have h : d+n ≡ n [MOD d] := by rw [Nat.ModEq, Nat.add_mod]; simp
    rw [term_congr hs (h.of_dvd hds), term_congr ht (h.of_dvd hdt)]
  have hu : 0 ≤ u := by unfold u; split <;> positivity
  apply (periodicSum _ d u hd hu hb hp he M).trans
  simp only [u, mul_ite, mul_zero]
  exact add_le_add le_rfl (by exact_mod_cast hle)

private theorem approxMass {K M : ℕ} (hk : K ≤ M) :
    ∑ n ∈ range M, (approx K n)^2 ≤ (M:ℝ)*(1+Real.log M)^2 + (K:ℝ)^4 := by
  let S := mods K
  have reorder : (∑ n ∈ range M, (approx K n)^2) =
      ∑ s ∈ S, ∑ t ∈ S, ∑ n ∈ range M, term s n * term t n := by
    simp only [approx, sq, S]
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [reorder]
  calc
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, ((if s = t then (M:ℝ)*(1/(prodP s).totient) else 0) +
        (K:ℝ)^2) := sum_le_sum fun _ hs => sum_le_sum fun _ ht => crossUp hs ht M
    _ = (M:ℝ)*(∑ s ∈ S, (1:ℝ)/(prodP s).totient) + (S.card:ℝ)^2*(K:ℝ)^2 := by
      have H (s) (hs : s ∈ S) :
          (∑ t ∈ S, ((if s = t then (M:ℝ)*(1/(prodP s).totient) else 0) +
            (K:ℝ)^2)) = (M:ℝ)*(1/(prodP s).totient) + S.card*(K:ℝ)^2 := by
        rw [sum_add_distrib, sum_ite_eq, ite_eq_left hs, sum_const, nsmul_eq_mul]
      rw [sum_congr rfl H, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← mul_assoc,
        ← sq]
    _ ≤ _ := by
      have h : (S.card:ℝ) ≤ K := by exact_mod_cast mods_card K
      apply add_le_add (mul_le_mul_of_nonneg_left (phiMass hk) (Nat.cast_nonneg M))
      rw [show (4:ℕ) = 2+2 by rfl, pow_add]
      gcongr

theorem ltwo {T M : ℕ} (h : Scale T M) :
    (∑ n ∈ range M, (res (T^400) n)^2) ≤ (M:ℝ)*(T:ℝ)^8 := by
  have he : ((↑(T^400 : ℕ) : ℝ)^4) ≤ M := by
    rw [Nat.cast_pow, ← pow_mul]
    exact h.more (by decide)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from h.xpos)
  have hl : (1 + Real.log M)^2 ≤ (2*(T:ℝ))^2 := by
    have := Real.log_nonneg hm
    have := h.logs
    gcongr
    linarith [h.one]
  have ha := (approxMass h.height).trans (add_le_add
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg M)) he)
  have ht : 2*(T:ℝ)^2 + 2*((2*(T:ℝ))^2+1) ≤ (T:ℝ)^8 := by
    have hi := h.huge
    have hi' : (12:ℝ) ≤ (T:ℝ)^6 :=
      (show (12:ℝ) ≤ T by linarith).trans (le_self_pow₀ h.one (by decide : 6 ≠ 0))
    rw [show (8:ℕ) = 2+6 by rfl, pow_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left hi' (sq_nonneg (T:ℝ)))
    nlinarith [h.one]
  calc
    _ ≤ ∑ n ∈ range M, (2*(T:ℝ)^2 + 2*(approx (T^400) n)^2) := by
      apply sum_le_sum
      intro n hn
      have hw := pow_le_pow_left₀ (abs_nonneg _) (wt_bound h (mem_range.mp hn).le) 2
      rw [sq_abs] at hw
      unfold res
      nlinarith [sq_nonneg (wt n + approx (T^400) n)]
    _ = M * (2*(T:ℝ)^2) + 2 * ∑ n ∈ range M, (approx (T^400) n)^2 := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
    _ ≤ M * (2*(T:ℝ)^2 + 2*((2*(T:ℝ))^2+1)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg M)

end DR
