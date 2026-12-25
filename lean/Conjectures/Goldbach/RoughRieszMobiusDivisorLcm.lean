import Mathlib

open Finset BigOperators ArithmeticFunction Real

private lemma riesz1_nonneg (D d : ℕ) : 0 ≤ max 0 (1 - Real.log (d : ℝ) / Real.log (D : ℝ)) :=
  le_max_left _ _

private lemma riesz1_le_one {D d : ℕ} (hD : 2 ≤ D) (hd : 1 ≤ d) :
    max 0 (1 - Real.log (d : ℝ) / Real.log (D : ℝ)) ≤ 1 := by
  apply max_le (by norm_num)
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  linarith [div_nonneg hlogd hlogD.le]

private lemma my_harmonic_le_one_add_log (D : ℕ) (hD : 1 ≤ D) :
    (∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ)) ≤ 1 + Real.log (D : ℝ) := by
  induction D with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ m =>
      have hk : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      have hih := ih hk
      have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hlog_step : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at h
        have hx : (1 : ℝ) - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 / ((m + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

private lemma eq_gcd_mul_gcd {m n d : ℕ} (h : Nat.Coprime m n) (hd : d ∣ m * n)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    d = Nat.gcd d m * Nat.gcd d n := by
  have hd0 : d ≠ 0 := fun hz => by
    rw [hz, zero_dvd_iff, mul_eq_zero] at hd
    exact hd.elim hm hn
  have hgm0 : Nat.gcd d m ≠ 0 := Nat.gcd_ne_zero_left hd0
  have hgn0 : Nat.gcd d n ≠ 0 := Nat.gcd_ne_zero_left hd0
  apply Nat.eq_of_factorization_eq hd0 (mul_ne_zero hgm0 hgn0)
  intro p
  rw [Nat.factorization_mul hgm0 hgn0, Finsupp.add_apply,
    Nat.factorization_gcd hd0 hm, Nat.factorization_gcd hd0 hn,
    Finsupp.inf_apply, Finsupp.inf_apply]
  have hle : d.factorization p ≤ m.factorization p + n.factorization p := by
    have := (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero hm hn)).mpr hd p
    rwa [Nat.factorization_mul hm hn, Finsupp.add_apply] at this
  by_cases hmp : m.factorization p = 0
  · rw [hmp]; omega
  · have hnp : n.factorization p = 0 := by
      by_contra hnp0
      have hp_dvd_m : p ∣ m := Nat.dvd_of_factorization_pos hmp
      have hp_dvd_n : p ∣ n := Nat.dvd_of_factorization_pos hnp0
      have hp_p : p.Prime := by
        by_contra hnp
        exact hmp (Nat.factorization_eq_zero_of_not_prime m hnp)
      exact hp_p.ne_one (Nat.dvd_one.mp (h ▸ Nat.dvd_gcd hp_dvd_m hp_dvd_n))
    rw [hnp]; omega

private lemma gcd_mul_right_of_coprime (a b c : ℕ) (h : Nat.Coprime b c) :
    Nat.gcd (a * b) c = Nat.gcd a c := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hc' : Nat.Coprime (Nat.gcd (a * b) c) b := h.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
    exact hc'.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
  · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_right a b)) (Nat.gcd_dvd_right _ _)

private lemma gcd_mul_left_of_coprime (a b c : ℕ) (h : Nat.Coprime a c) :
    Nat.gcd (a * b) c = Nat.gcd b c := by
  rw [mul_comm]; exact gcd_mul_right_of_coprime b a c h

private lemma alpha_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, (moebius d : ℝ) * (moebius (m * n / d) : ℝ)) =
      (∑ d ∈ m.divisors, (moebius d : ℝ) * (moebius (m / d) : ℝ)) *
      (∑ d ∈ n.divisors, (moebius d : ℝ) * (moebius (n / d) : ℝ)) := by
  have h1 : (∑ d ∈ (m * n).divisors, (moebius d : ℝ) * (moebius (m * n / d) : ℝ)) =
      ∑ x ∈ m.divisors ×ˢ n.divisors,
        (moebius (x.1 * x.2) : ℝ) * (moebius ((m / x.1) * (n / x.2)) : ℝ) := by
    refine Finset.sum_nbij (fun d => (Nat.gcd d m, Nat.gcd d n)) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_product, Nat.mem_divisors] at hd ⊢
      exact ⟨⟨Nat.gcd_dvd_right d m, by intro hm; apply hd.2; rw [hm, zero_mul]⟩,
             ⟨Nat.gcd_dvd_right d n, by intro hn; apply hd.2; rw [hn, mul_zero]⟩⟩
    · intro d1 hd1 d2 hd2 heq
      rw [Finset.mem_coe, Nat.mem_divisors] at hd1 hd2
      have hm0 : m ≠ 0 := fun hz => hd1.2 (by rw [hz, zero_mul])
      have hn0 : n ≠ 0 := fun hz => hd1.2 (by rw [hz, mul_zero])
      have h1 := congr_arg Prod.fst heq
      have h2 := congr_arg Prod.snd heq
      dsimp at h1 h2
      rw [eq_gcd_mul_gcd h hd1.1 hm0 hn0, eq_gcd_mul_gcd h hd2.1 hm0 hn0, h1, h2]
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hx
      refine ⟨x.1 * x.2, ?_, ?_⟩
      · exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hx.1.2 hx.2.2⟩
      · apply Prod.ext
        · dsimp
          have hc : Nat.Coprime x.2 m := (h.coprime_dvd_right hx.2.1).symm
          rw [gcd_mul_right_of_coprime _ _ _ hc, Nat.gcd_eq_left hx.1.1]
        · dsimp
          have hc : Nat.Coprime x.1 n := h.coprime_dvd_left hx.1.1
          rw [gcd_mul_left_of_coprime _ _ _ hc, Nat.gcd_eq_left hx.2.1]
    · intro d hd
      simp only [Nat.mem_divisors] at hd
      have hm0 : m ≠ 0 := fun hz => hd.2 (by rw [hz, zero_mul])
      have hn0 : n ≠ 0 := fun hz => hd.2 (by rw [hz, mul_zero])
      have hd_eq : d = Nat.gcd d m * Nat.gcd d n := eq_gcd_mul_gcd h hd.1 hm0 hn0
      have hdm := Nat.gcd_dvd_right d m
      have hdn := Nat.gcd_dvd_right d n
      have hdiv : m * n / d = (m / Nat.gcd d m) * (n / Nat.gcd d n) := by
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hd.2)
        refine Nat.div_eq_of_eq_mul_left hd_pos ?_
        calc m * n = (Nat.gcd d m * (m / Nat.gcd d m)) * (Nat.gcd d n * (n / Nat.gcd d n)) := by
              rw [Nat.mul_div_cancel' hdm, Nat.mul_div_cancel' hdn]
          _ = (m / Nat.gcd d m) * (n / Nat.gcd d n) * (Nat.gcd d m * Nat.gcd d n) := by ring
          _ = (m / Nat.gcd d m) * (n / Nat.gcd d n) * d := by rw [← hd_eq]
      dsimp only
      rw [← hd_eq, hdiv]
  rw [h1, Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  simp only [Nat.mem_divisors] at ha hb
  have hcop1 : Nat.Coprime a b := h.coprime_dvd_left ha.1 |>.coprime_dvd_right hb.1
  have hcop2 : Nat.Coprime (m / a) (n / b) :=
    h.coprime_dvd_left (Nat.div_dvd_of_dvd ha.1) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hb.1)
  have hm1 := isMultiplicative_moebius.map_mul_of_coprime hcop1
  have hm2 := isMultiplicative_moebius.map_mul_of_coprime hcop2
  push_cast [hm1, hm2]
  ring

private lemma abs_moebius_le_one (k : ℕ) : |(moebius k : ℝ)| ≤ 1 := by
  by_cases hs : Squarefree k
  · rw [moebius_apply_of_squarefree hs]
    simp [abs_pow]
  · rw [moebius_eq_zero_of_not_squarefree hs]
    norm_num

private lemma alpha_abs_le_card_divisors (d : ℕ) :
    |∑ k ∈ d.divisors, (moebius k : ℝ) * (moebius (d / k) : ℝ)| ≤ (d.divisors.card : ℝ) := by
  calc |∑ k ∈ d.divisors, (moebius k : ℝ) * (moebius (d / k) : ℝ)|
      ≤ ∑ k ∈ d.divisors, |(moebius k : ℝ) * (moebius (d / k) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ d.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        have h1 : |(moebius k : ℝ)| ≤ 1 := abs_moebius_le_one k
        have h2 : |(moebius (d / k) : ℝ)| ≤ 1 := abs_moebius_le_one (d / k)
        nlinarith [abs_nonneg (moebius k : ℝ), abs_nonneg (moebius (d / k) : ℝ)]
    _ = (d.divisors.card : ℝ) := by simp

private lemma alpha_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ d ∈ (p ^ k).divisors, (moebius d : ℝ) * (moebius (p ^ k / d) : ℝ)) =
      match k with
      | 0 => 1
      | 1 => -2
      | 2 => 1
      | _ + 3 => 0 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hdiv : ∀ i ∈ Finset.range (k + 1), p ^ k / p ^ i = p ^ (k - i) := by
    intro i hi
    have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Nat.pow_div hle hp.pos
  have hsum : (∑ i ∈ Finset.range (k + 1), (moebius (p ^ i) : ℝ) * (moebius (p ^ k / p ^ i) : ℝ)) =
      ∑ i ∈ Finset.range (k + 1), (moebius (p ^ i) : ℝ) * (moebius (p ^ (k - i)) : ℝ) :=
    Finset.sum_congr rfl fun i hi => by rw [hdiv i hi]
  rw [hsum]
  have hmu : ∀ j : ℕ, moebius (p ^ j) = if j = 0 then 1 else if j = 1 then -1 else 0 := by
    intro j
    match j with
    | 0 => simp
    | 1 => simp [moebius_apply_prime hp]
    | j + 2 =>
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
      apply moebius_eq_zero_of_not_squarefree
      intro hsq
      have hdvd : p * p ∣ p ^ (j + 2) := by
        rw [show j + 2 = 2 + j by omega, pow_add, sq]
        exact dvd_mul_right _ _
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hdvd))
  match k with
  | 0 => simp [hmu]
  | 1 => simp [Finset.sum_range_succ, hmu]; norm_num
  | 2 => simp [Finset.sum_range_succ, hmu]
  | k + 3 =>
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ k + 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i ≥ 2
    · rw [hmu i]; simp [show i ≠ 0 by omega, show i ≠ 1 by omega]
    · have h2 : k + 3 - i ≥ 2 := by omega
      rw [hmu (k + 3 - i)]; simp [show k + 3 - i ≠ 0 by omega, show k + 3 - i ≠ 1 by omega]

private lemma sum_alpha_mul_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
        ((k - i + 1 : ℕ) : ℝ)) = if k = 0 then 1 else 0 := by
  have hrew : ∀ i ∈ Finset.range (k + 1),
      (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
        ((k - i + 1 : ℕ) : ℝ) =
      (match i with
        | 0 => (1 : ℝ)
        | 1 => -2
        | 2 => 1
        | _ + 3 => 0) * ((k - i + 1 : ℕ) : ℝ) := fun i _ => by rw [alpha_prime_pow hp i]
  rw [Finset.sum_congr rfl hrew]
  match k with
  | 0 => simp
  | 1 => simp [Finset.sum_range_succ]; norm_num
  | k + 2 =>
    have hsplit : Finset.range (k + 3) = insert 0 (insert 1 (insert 2 ((Finset.range (k + 3)).filter (fun i => 3 ≤ i)))) := by
      ext i; simp only [mem_range, mem_insert, mem_filter]; omega
    rw [hsplit]
    rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp)]
    have hzero : ∑ i ∈ (Finset.range (k + 3)).filter (fun i => 3 ≤ i),
        (match i with | 0 => (1 : ℝ) | 1 => -2 | 2 => 1 | _ + 3 => 0) * ((k + 2 - i + 1 : ℕ) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi3 : 3 ≤ i := (Finset.mem_filter.mp hi).2
      match i, hi3 with
      | m + 3, _ => simp
    rw [hzero]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.sub_zero, add_zero]
    have hs1 : k + 2 - 1 + 1 = k + 2 := by omega
    have hs2 : k + 2 - 2 + 1 = k + 1 := by omega
    rw [hs1, hs2]
    push_cast
    ring

private lemma residue_class_approx {Q L r : ℕ} (hQ : 2 ≤ Q) (hL : 1 ≤ L) (hr : r < L)
    (f : ℕ → ℝ) (Mf TVf : ℝ) (hMf : 0 ≤ Mf) (hTVf : 0 ≤ TVf)
    (hf : ∀ m ∈ Finset.Ico 1 Q, |f m| ≤ Mf)
    (htv : (∑ m ∈ Finset.Ico 1 (Q - 1), |f (m + 1) - f m|) ≤ TVf) :
    |(∑ m ∈ (Finset.Ico 1 Q).filter (fun m => m % L = r), f m) -
      (∑ m ∈ Finset.Ico 1 Q, f m) / (L : ℝ)| ≤ 2 * Mf + TVf := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  rw [show (∑ m ∈ (Finset.Ico 1 Q).filter (fun m => m % L = r), f m) -
        (∑ m ∈ Finset.Ico 1 Q, f m) / (L : ℝ) =
      ((L : ℝ) * (∑ m ∈ (Finset.Ico 1 Q).filter (fun m => m % L = r), f m) -
        ∑ m ∈ Finset.Ico 1 Q, f m) / (L : ℝ) by field_simp]
  rw [abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
  have hpart : (∑ m ∈ Finset.Ico 1 Q, f m) =
      ∑ j ∈ Finset.range L, ∑ m ∈ (Finset.Ico 1 Q).filter (fun m => m % L = j), f m := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext m
      simp only [mem_biUnion, mem_range, mem_filter]
      exact ⟨fun hm => ⟨m % L, Nat.mod_lt m (by omega), hm, rfl⟩, fun ⟨_, _, hm, _⟩ => hm⟩
    · intro j1 _ j2 _ hne
      simp only [Finset.disjoint_left, mem_filter]
      intro m ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (h1.symm.trans h2)
  rw [hpart]
  have hrew : (L : ℝ) * (∑ m ∈ (Finset.Ico 1 Q).filter (fun m => m % L = r), f m) =
      ∑ _j ∈ Finset.range L, ∑ m ∈ (Finset.Ico 1 Q).filter (fun m => m % L = r), f m := by
    simp
  rw [hrew, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range L,
          ((∑ m ∈ (Finset.Ico 1 Q).filter (fun m => m % L = r), f m) -
           (∑ m ∈ (Finset.Ico 1 Q).filter (fun m => m % L = j), f m))|
      ≤ ∑ j ∈ Finset.range L,
          |(∑ m ∈ (Finset.Ico 1 Q).filter (fun m => m % L = r), f m) -
           (∑ m ∈ (Finset.Ico 1 Q).filter (fun m => m % L = j), f m)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (2 * Mf + TVf) * (L : ℝ) := by
        refine le_trans (Finset.sum_le_sum (g := fun _ => 2 * Mf + TVf) ?_) (by simp; linarith)
        intro j hj
        have hjL : j < L := Finset.mem_range.mp hj
        -- Reindex each residue class by k ↦ 1 + k * L + s where s = (r + L - 1) % L
        let q := (Q - 1) / L
        let rem := (Q - 1) % L
        let sr := (r + L - 1) % L
        let sj := (j + L - 1) % L
        have hsr : sr < L := Nat.mod_lt _ (by omega)
        have hsj : sj < L := Nat.mod_lt _ (by omega)
        have hidx : ∀ s, s < L → ∀ t, (1 + t) % L = (1 + s) % L ↔ t % L = s := by
          intro s hs t
          constructor
          · intro h
            have h1 : (1 + t) % L = (1 + s) % L := h
            have : (1 + t % L) % L = (1 + s) % L := by
              rw [Nat.add_mod 1 (t % L), Nat.mod_mod, ← Nat.add_mod]; exact h1
            have hlt : t % L < L := Nat.mod_lt t (by omega)
            by_contra hne
            have hcase : ∀ a b : ℕ, a < L → b < L → (1 + a) % L = (1 + b) % L → a = b := by
              intro a b ha hb heq
              by_cases ha' : a + 1 < L <;> by_cases hb' : b + 1 < L
              · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
              · have hb1 : 1 + b = L := by omega
                rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
              · have ha1 : 1 + a = L := by omega
                rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
              · omega
            exact hne (hcase (t % L) s hlt hs this)
          · intro h
            rw [Nat.add_mod 1 t, h, Nat.add_mod 1 s, Nat.mod_eq_of_lt hs]
        have hsr_mod : (1 + sr) % L = r := by
          dsimp [sr]
          have : 1 + (r + L - 1) = r + L := by omega
          calc (1 + (r + L - 1) % L) % L = (1 + (r + L - 1)) % L := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = (r + L) % L := by rw [this]
            _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        have hsj_mod : (1 + sj) % L = j := by
          dsimp [sj]
          have : 1 + (j + L - 1) = j + L := by omega
          calc (1 + (j + L - 1) % L) % L = (1 + (j + L - 1)) % L := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = (j + L) % L := by rw [this]
            _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hjL]
        have hcls : ∀ (s : ℕ) (hs : s < L) (c : ℕ) (hc : (1 + s) % L = c),
            ∑ m ∈ (Finset.Ico 1 Q).filter (fun m => m % L = c), f m =
            (∑ k ∈ Finset.range q, f (1 + k * L + s)) +
            (if s < rem then f (1 + q * L + s) else 0) := by
          intro s hs c hc
          have hqeq : Q - 1 = q * L + rem := (Nat.div_add_mod' (Q - 1) L).symm
          have hrem : rem < L := Nat.mod_lt _ (by omega)
          have hbij : (Finset.Ico 1 Q).filter (fun m => m % L = c) =
              (Finset.range (if s < rem then q + 1 else q)).image (fun k => 1 + k * L + s) := by
            ext m
            simp only [mem_filter, mem_Ico, mem_image, mem_range]
            constructor
            · rintro ⟨⟨hm1, hmQ⟩, hmc⟩
              refine ⟨(m - 1) / L, ?_, ?_⟩
              · have hdiv_eq : (m - 1) % L = s := by
                  have h1 : (1 + (m - 1)) % L = (1 + s) % L := by
                    rw [show 1 + (m - 1) = m by omega, hmc, hc]
                  exact (hidx s hs (m - 1)).mp h1
                have hm_eq : m - 1 = ((m - 1) / L) * L + s := by
                  rw [← hdiv_eq]; exact (Nat.div_add_mod' (m - 1) L).symm
                by_cases hsr' : s < rem
                · rw [if_pos hsr']
                  by_contra hge
                  have : q + 1 ≤ (m - 1) / L := by omega
                  have : (q + 1) * L ≤ ((m - 1) / L) * L := Nat.mul_le_mul_right L this
                  have hmul : (q + 1) * L = q * L + L := by ring
                  omega
                · rw [if_neg hsr']
                  by_contra hge
                  have : q ≤ (m - 1) / L := by omega
                  have : q * L ≤ ((m - 1) / L) * L := Nat.mul_le_mul_right L this
                  omega
              · have hdiv_eq : (m - 1) % L = s := by
                  have h1 : (1 + (m - 1)) % L = (1 + s) % L := by
                    rw [show 1 + (m - 1) = m by omega, hmc, hc]
                  exact (hidx s hs (m - 1)).mp h1
                have hm_eq : m - 1 = ((m - 1) / L) * L + s := by
                  rw [← hdiv_eq]; exact (Nat.div_add_mod' (m - 1) L).symm
                omega
            · rintro ⟨k, hk, rfl⟩
              refine ⟨⟨by omega, ?_⟩, ?_⟩
              · by_cases hsr' : s < rem
                · rw [if_pos hsr'] at hk
                  have : k * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
                  omega
                · rw [if_neg hsr'] at hk
                  have : (k + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
                  have hmul : (k + 1) * L = k * L + L := by ring
                  omega
              · rw [show 1 + k * L + s = 1 + (k * L + s) by omega]
                rw [Nat.add_mod, Nat.add_mod (k * L), Nat.mul_mod_left, zero_add,
                  Nat.mod_mod, ← Nat.add_mod, hc]
          rw [hbij, Finset.sum_image]
          · by_cases hsr' : s < rem
            · rw [if_pos hsr', Finset.sum_range_succ, if_pos hsr']
            · rw [if_neg hsr', if_neg hsr', add_zero]
          · intro k1 _ k2 _ heq
            dsimp at heq
            have : k1 * L = k2 * L := by omega
            exact Nat.eq_of_mul_eq_mul_right (by omega) this
        rw [hcls sr hsr r hsr_mod, hcls sj hsj j hsj_mod]
        have hmain_eq : ((∑ k ∈ Finset.range q, f (1 + k * L + sr)) +
              (if sr < rem then f (1 + q * L + sr) else 0)) -
            ((∑ k ∈ Finset.range q, f (1 + k * L + sj)) +
              (if sj < rem then f (1 + q * L + sj) else 0)) =
            (∑ k ∈ Finset.range q, (f (1 + k * L + sr) - f (1 + k * L + sj))) +
            ((if sr < rem then f (1 + q * L + sr) else 0) -
              (if sj < rem then f (1 + q * L + sj) else 0)) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [hmain_eq]
        have htail : |(if sr < rem then f (1 + q * L + sr) else 0) -
            (if sj < rem then f (1 + q * L + sj) else 0)| ≤ 2 * Mf := by
          have hqeq : Q - 1 = q * L + rem := (Nat.div_add_mod' (Q - 1) L).symm
          have h1 : |if sr < rem then f (1 + q * L + sr) else 0| ≤ Mf := by
            split_ifs with h
            · exact hf _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            · simpa using hMf
          have h2 : |if sj < rem then f (1 + q * L + sj) else 0| ≤ Mf := by
            split_ifs with h
            · exact hf _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            · simpa using hMf
          linarith [abs_sub (if sr < rem then f (1 + q * L + sr) else 0)
            (if sj < rem then f (1 + q * L + sj) else 0)]
        have hblock : |∑ k ∈ Finset.range q, (f (1 + k * L + sr) - f (1 + k * L + sj))| ≤ TVf := by
          have hstep : ∀ k ∈ Finset.range q,
              |f (1 + k * L + sr) - f (1 + k * L + sj)| ≤
              ∑ t ∈ Finset.Ico (1 + k * L) (1 + (k + 1) * L - 1), |f (t + 1) - f t| := by
            intro k _
            have hpair : ∀ a b : ℕ, a ≤ b →
                |f b - f a| ≤ ∑ t ∈ Finset.Ico a b, |f (t + 1) - f t| := by
              intro a b hab
              induction b with
              | zero =>
                have : a = 0 := by omega
                subst this; simp
              | succ m ih =>
                by_cases ham : a ≤ m
                · have hsp : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
                    ext x; simp only [mem_Ico, mem_insert]; omega
                  rw [hsp, sum_insert (by simp)]
                  have htri : |f (m + 1) - f a| ≤ |f (m + 1) - f m| + |f m - f a| := by
                    have : f (m + 1) - f a = (f (m + 1) - f m) + (f m - f a) := by ring
                    rw [this]; exact abs_add_le _ _
                  linarith [ih ham]
                · have : a = m + 1 := by omega
                  subst this; simp
            have hbound : ∀ a b : ℕ,
                1 + k * L ≤ a → a < 1 + (k + 1) * L →
                1 + k * L ≤ b → b < 1 + (k + 1) * L →
                |f a - f b| ≤ ∑ t ∈ Finset.Ico (1 + k * L) (1 + (k + 1) * L - 1), |f (t + 1) - f t| := by
              intro a b ha1 ha2 hb1 hb2
              rcases le_total a b with hab | hba
              · rw [abs_sub_comm]
                calc |f b - f a| ≤ ∑ t ∈ Finset.Ico a b, |f (t + 1) - f t| := hpair a b hab
                  _ ≤ ∑ t ∈ Finset.Ico (1 + k * L) (1 + (k + 1) * L - 1), |f (t + 1) - f t| := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
                      intro t ht; simp only [mem_Ico] at ht ⊢; omega
              · calc |f a - f b| ≤ ∑ t ∈ Finset.Ico b a, |f (t + 1) - f t| := hpair b a hba
                  _ ≤ ∑ t ∈ Finset.Ico (1 + k * L) (1 + (k + 1) * L - 1), |f (t + 1) - f t| := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
                      intro t ht; simp only [mem_Ico] at ht ⊢; omega
            have hmul : (k + 1) * L = k * L + L := by ring
            exact hbound _ _ (by omega) (by omega) (by omega) (by omega)
          calc |∑ k ∈ Finset.range q, (f (1 + k * L + sr) - f (1 + k * L + sj))|
              ≤ ∑ k ∈ Finset.range q, |f (1 + k * L + sr) - f (1 + k * L + sj)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range q,
                  ∑ t ∈ Finset.Ico (1 + k * L) (1 + (k + 1) * L - 1), |f (t + 1) - f t| :=
                Finset.sum_le_sum hstep
            _ = ∑ t ∈ (Finset.range q).biUnion (fun k => Finset.Ico (1 + k * L) (1 + (k + 1) * L - 1)),
                  |f (t + 1) - f t| := by
                rw [Finset.sum_biUnion]
                intro k1 _ k2 _ hne
                simp only [Finset.disjoint_left, mem_Ico]
                intro t ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have : (k1 + 1) * L ≤ k2 * L := Nat.mul_le_mul_right L (by omega)
                  omega
                · have : (k2 + 1) * L ≤ k1 * L := Nat.mul_le_mul_right L (by omega)
                  omega
            _ ≤ ∑ t ∈ Finset.Ico 1 (Q - 1), |f (t + 1) - f t| := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
                intro t ht
                simp only [mem_biUnion, mem_range, mem_Ico] at ht ⊢
                rcases ht with ⟨k, hk, ht1, ht2⟩
                have hqeq : Q - 1 = q * L + rem := (Nat.div_add_mod' (Q - 1) L).symm
                have hkl : (k + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
                omega
            _ ≤ TVf := htv
        have := abs_add_le
          (∑ k ∈ Finset.range q, (f (1 + k * L + sr) - f (1 + k * L + sj)))
          ((if sr < rem then f (1 + q * L + sr) else 0) -
           (if sj < rem then f (1 + q * L + sj) else 0))
        linarith

private lemma crt_iff_mod_lcm {Q d1 d2 : ℕ} (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hg : Nat.gcd d1 d2 ∣ Q) :
    ∃ r < Nat.lcm d1 d2, ∀ m : ℕ, m < Q → ((d1 ∣ m ∧ d2 ∣ Q - m) ↔ m % Nat.lcm d1 d2 = r) := by
  have hLpos : 0 < Nat.lcm d1 d2 := Nat.lcm_pos hd1 hd2
  -- Bezout solution: there exists m0 : ℕ with d1 ∣ m0 and (d2 : ℤ) ∣ Q - m0
  have hbez := Nat.gcd_eq_gcd_ab d1 d2
  rcases hg with ⟨k, hk⟩
  let x0 : ℤ := (d1 : ℤ) * Nat.gcdA d1 d2 * (k : ℤ)
  have h1 : (d1 : ℤ) ∣ x0 := ⟨Nat.gcdA d1 d2 * (k : ℤ), by dsimp [x0]; ring⟩
  have h2 : (d2 : ℤ) ∣ (Q : ℤ) - x0 := by
    refine ⟨Nat.gcdB d1 d2 * (k : ℤ), ?_⟩
    dsimp [x0]
    have hQ : (Q : ℤ) = (Nat.gcd d1 d2 : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rw [hQ, hbez]; ring
  let L : ℕ := Nat.lcm d1 d2
  let r : ℕ := (x0 % (L : ℤ)).toNat
  have hr_lt : r < L := by
    have hnn : 0 ≤ x0 % (L : ℤ) := Int.emod_nonneg x0 (by exact_mod_cast hLpos.ne')
    have hlt : x0 % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos x0 (by exact_mod_cast hLpos)
    omega
  have hr_eq : (r : ℤ) = x0 % (L : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg x0 (by exact_mod_cast hLpos.ne'))
  have hL1 : (d1 : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left d1 d2)
  have hL2 : (d2 : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right d1 d2)
  refine ⟨r, hr_lt, fun m hmQ => ?_⟩
  constructor
  · rintro ⟨hm1, hm2⟩
    have hd1m : (d1 : ℤ) ∣ (m : ℤ) - x0 :=
      dvd_sub (Int.natCast_dvd_natCast.mpr hm1) h1
    have hd2m : (d2 : ℤ) ∣ (m : ℤ) - x0 := by
      have hQ1 : (d2 : ℤ) ∣ (Q : ℤ) - (m : ℤ) := by
        rw [← Int.ofNat_sub hmQ.le]; exact Int.natCast_dvd_natCast.mpr hm2
      have : (m : ℤ) - x0 = ((Q : ℤ) - x0) - ((Q : ℤ) - (m : ℤ)) := by ring
      rw [this]; exact dvd_sub h2 hQ1
    have hLm : (L : ℤ) ∣ (m : ℤ) - x0 := by
      have h1n : d1 ∣ ((m : ℤ) - x0).natAbs := Int.natCast_dvd.mp hd1m
      have h2n : d2 ∣ ((m : ℤ) - x0).natAbs := Int.natCast_dvd.mp hd2m
      exact Int.natCast_dvd.mpr (Nat.lcm_dvd h1n h2n)
    have hmod : (m : ℤ) % (L : ℤ) = x0 % (L : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hLm)
    rw [← hr_eq] at hmod
    exact_mod_cast hmod
  · intro hmod
    have hmodZ : (m : ℤ) % (L : ℤ) = x0 % (L : ℤ) := by
      rw [← hr_eq]; exact_mod_cast hmod
    have hLm : (L : ℤ) ∣ (m : ℤ) - x0 :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodZ)
    have hm1Z : (d1 : ℤ) ∣ (m : ℤ) := by
      have := dvd_add (dvd_trans hL1 hLm) h1
      simpa using this
    have hm2Z : (d2 : ℤ) ∣ (Q : ℤ) - (m : ℤ) := by
      have hsub := dvd_sub h2 (dvd_trans hL2 hLm)
      convert hsub using 1; ring
    refine ⟨Int.natCast_dvd_natCast.mp hm1Z, ?_⟩
    rw [← Int.ofNat_sub hmQ.le] at hm2Z
    exact Int.natCast_dvd_natCast.mp hm2Z

private lemma g0_mul_of_coprime {m1 m2 n1 n2 : ℕ}
    (hcop : Nat.Coprime (m1 * n1) (m2 * n2)) :
    (∑ d1 ∈ (m1 * m2).divisors, ∑ d2 ∈ (n1 * n2).divisors,
      if Nat.gcd d1 d2 = 1 then
        ((∑ k ∈ d1.divisors, (moebius k : ℝ) * (moebius (d1 / k) : ℝ)) *
         (∑ k ∈ d2.divisors, (moebius k : ℝ) * (moebius (d2 / k) : ℝ)) /
          ((d1 : ℝ) * (d2 : ℝ))) *
        ((((m1 * m2 / d1).divisors.card : ℝ) * ((n1 * n2 / d2).divisors.card : ℝ)) /
          (((m1 * m2 / d1 : ℕ) : ℝ) * ((n1 * n2 / d2 : ℕ) : ℝ)))
      else 0) =
    (∑ d1 ∈ m1.divisors, ∑ d2 ∈ n1.divisors,
      if Nat.gcd d1 d2 = 1 then
        ((∑ k ∈ d1.divisors, (moebius k : ℝ) * (moebius (d1 / k) : ℝ)) *
         (∑ k ∈ d2.divisors, (moebius k : ℝ) * (moebius (d2 / k) : ℝ)) /
          ((d1 : ℝ) * (d2 : ℝ))) *
        ((((m1 / d1).divisors.card : ℝ) * ((n1 / d2).divisors.card : ℝ)) /
          (((m1 / d1 : ℕ) : ℝ) * ((n1 / d2 : ℕ) : ℝ)))
      else 0) *
    (∑ d1 ∈ m2.divisors, ∑ d2 ∈ n2.divisors,
      if Nat.gcd d1 d2 = 1 then
        ((∑ k ∈ d1.divisors, (moebius k : ℝ) * (moebius (d1 / k) : ℝ)) *
         (∑ k ∈ d2.divisors, (moebius k : ℝ) * (moebius (d2 / k) : ℝ)) /
          ((d1 : ℝ) * (d2 : ℝ))) *
        ((((m2 / d1).divisors.card : ℝ) * ((n2 / d2).divisors.card : ℝ)) /
          (((m2 / d1 : ℕ) : ℝ) * ((n2 / d2 : ℕ) : ℝ)))
      else 0) := by
  have hm_cop : Nat.Coprime m1 m2 :=
    (hcop.coprime_dvd_left (dvd_mul_right m1 n1)).coprime_dvd_right (dvd_mul_right m2 n2)
  have hn_cop : Nat.Coprime n1 n2 :=
    (hcop.coprime_dvd_left (dvd_mul_left n1 m1)).coprime_dvd_right (dvd_mul_left n2 m2)
  have hmn12 : Nat.Coprime m1 n2 :=
    (hcop.coprime_dvd_left (dvd_mul_right m1 n1)).coprime_dvd_right (dvd_mul_left n2 m2)
  have hmn21 : Nat.Coprime m2 n1 :=
    (hcop.symm.coprime_dvd_left (dvd_mul_right m2 n2)).coprime_dvd_right (dvd_mul_left n1 m1)
  let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun m n d1 d2 =>
    if Nat.gcd d1 d2 = 1 then
      ((∑ k ∈ d1.divisors, (moebius k : ℝ) * (moebius (d1 / k) : ℝ)) *
       (∑ k ∈ d2.divisors, (moebius k : ℝ) * (moebius (d2 / k) : ℝ)) /
        ((d1 : ℝ) * (d2 : ℝ))) *
      ((((m / d1).divisors.card : ℝ) * ((n / d2).divisors.card : ℝ)) /
        (((m / d1 : ℕ) : ℝ) * ((n / d2 : ℕ) : ℝ)))
    else 0
  change (∑ d1 ∈ (m1 * m2).divisors, ∑ d2 ∈ (n1 * n2).divisors, F (m1 * m2) (n1 * n2) d1 d2) =
    (∑ d1 ∈ m1.divisors, ∑ d2 ∈ n1.divisors, F m1 n1 d1 d2) *
    (∑ d1 ∈ m2.divisors, ∑ d2 ∈ n2.divisors, F m2 n2 d1 d2)
  have hsplit : ∀ {u v : ℕ} (huv : Nat.Coprime u v) (g : ℕ → ℝ),
      ∑ d ∈ (u * v).divisors, g d = ∑ d1 ∈ u.divisors, ∑ d2 ∈ v.divisors, g (d1 * d2) := by
    intro u v huv g
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun d => (Nat.gcd d u, Nat.gcd d v)) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_product, Nat.mem_divisors] at hd ⊢
      exact ⟨⟨Nat.gcd_dvd_right d u, by intro hu; apply hd.2; rw [hu, zero_mul]⟩,
             ⟨Nat.gcd_dvd_right d v, by intro hv; apply hd.2; rw [hv, mul_zero]⟩⟩
    · intro d1 hd1 d2 hd2 heq
      rw [Finset.mem_coe, Nat.mem_divisors] at hd1 hd2
      have hu0 : u ≠ 0 := fun hz => hd1.2 (by rw [hz, zero_mul])
      have hv0 : v ≠ 0 := fun hz => hd1.2 (by rw [hz, mul_zero])
      have h1 := congr_arg Prod.fst heq; have h2 := congr_arg Prod.snd heq
      dsimp at h1 h2
      rw [eq_gcd_mul_gcd huv hd1.1 hu0 hv0, eq_gcd_mul_gcd huv hd2.1 hu0 hv0, h1, h2]
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hx
      refine ⟨x.1 * x.2, Nat.mem_divisors.mpr ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hx.1.2 hx.2.2⟩, ?_⟩
      apply Prod.ext
      · dsimp
        rw [gcd_mul_right_of_coprime _ _ _ (huv.coprime_dvd_right hx.2.1).symm, Nat.gcd_eq_left hx.1.1]
      · dsimp
        rw [gcd_mul_left_of_coprime _ _ _ (huv.coprime_dvd_left hx.1.1), Nat.gcd_eq_left hx.2.1]
    · intro d hd
      simp only [Nat.mem_divisors] at hd
      have hu0 : u ≠ 0 := fun hz => hd.2 (by rw [hz, zero_mul])
      have hv0 : v ≠ 0 := fun hz => hd.2 (by rw [hz, mul_zero])
      dsimp only
      rw [← eq_gcd_mul_gcd huv hd.1 hu0 hv0]
  rw [hsplit hm_cop]
  simp_rw [hsplit hn_cop]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a1 ha1 => ?_
  calc ∑ a2 ∈ m2.divisors, ∑ b1 ∈ n1.divisors, ∑ b2 ∈ n2.divisors,
          F (m1 * m2) (n1 * n2) (a1 * a2) (b1 * b2)
      = ∑ b1 ∈ n1.divisors, ∑ a2 ∈ m2.divisors, ∑ b2 ∈ n2.divisors,
          F (m1 * m2) (n1 * n2) (a1 * a2) (b1 * b2) := Finset.sum_comm
    _ = ∑ b1 ∈ n1.divisors, F m1 n1 a1 b1 *
          (∑ a2 ∈ m2.divisors, ∑ b2 ∈ n2.divisors, F m2 n2 a2 b2) := by
        refine Finset.sum_congr rfl fun b1 hb1 => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 ha2 => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b2 hb2 => ?_
        simp only [Nat.mem_divisors] at ha1 ha2 hb1 hb2
        have hgcd_iff : Nat.gcd (a1 * a2) (b1 * b2) = 1 ↔ Nat.gcd a1 b1 = 1 ∧ Nat.gcd a2 b2 = 1 := by
          have c12 : Nat.Coprime a1 b2 := (hmn12.coprime_dvd_left ha1.1).coprime_dvd_right hb2.1
          have c21 : Nat.Coprime a2 b1 := (hmn21.coprime_dvd_left ha2.1).coprime_dvd_right hb1.1
          change Nat.Coprime (a1 * a2) (b1 * b2) ↔ Nat.Coprime a1 b1 ∧ Nat.Coprime a2 b2
          simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
          tauto
        dsimp [F]
        by_cases hg1 : Nat.gcd a1 b1 = 1 <;> by_cases hg2 : Nat.gcd a2 b2 = 1
        · rw [if_pos (hgcd_iff.mpr ⟨hg1, hg2⟩), if_pos hg1, if_pos hg2]
          have hda_cop : Nat.Coprime a1 a2 := (hm_cop.coprime_dvd_left ha1.1).coprime_dvd_right ha2.1
          have hdb_cop : Nat.Coprime b1 b2 := (hn_cop.coprime_dvd_left hb1.1).coprime_dvd_right hb2.1
          have ha_div : m1 * m2 / (a1 * a2) = (m1 / a1) * (m2 / a2) :=
            Nat.div_mul_div_comm ha1.1 ha2.1 |>.symm
          have hb_div : n1 * n2 / (b1 * b2) = (n1 / b1) * (n2 / b2) :=
            Nat.div_mul_div_comm hb1.1 hb2.1 |>.symm
          have htau_a : ((m1 / a1) * (m2 / a2)).divisors.card =
              (m1 / a1).divisors.card * (m2 / a2).divisors.card := by
            have hc : Nat.Coprime (m1 / a1) (m2 / a2) :=
              (hm_cop.coprime_dvd_left (Nat.div_dvd_of_dvd ha1.1)).coprime_dvd_right (Nat.div_dvd_of_dvd ha2.1)
            exact hc.card_divisors_mul
          have htau_b : ((n1 / b1) * (n2 / b2)).divisors.card =
              (n1 / b1).divisors.card * (n2 / b2).divisors.card := by
            have hc : Nat.Coprime (n1 / b1) (n2 / b2) :=
              (hn_cop.coprime_dvd_left (Nat.div_dvd_of_dvd hb1.1)).coprime_dvd_right (Nat.div_dvd_of_dvd hb2.1)
            exact hc.card_divisors_mul
          rw [alpha_mul_of_coprime hda_cop, alpha_mul_of_coprime hdb_cop, ha_div, hb_div]
          rw [show (m1 / a1 * (m2 / a2)).divisors.card = (m1 / a1).divisors.card * (m2 / a2).divisors.card from htau_a]
          rw [show (n1 / b1 * (n2 / b2)).divisors.card = (n1 / b1).divisors.card * (n2 / b2).divisors.card from htau_b]
          push_cast
          ring
        · rw [if_neg (by rw [hgcd_iff]; tauto), if_pos hg1, if_neg hg2, mul_zero]
        · rw [if_neg (by rw [hgcd_iff]; tauto), if_neg hg1, zero_mul]
        · rw [if_neg (by rw [hgcd_iff]; tauto), if_neg hg1, zero_mul]
    _ = ∑ a2 ∈ m2.divisors,
          (∑ b1 ∈ n1.divisors, F m1 n1 a1 b1) * (∑ b2 ∈ n2.divisors, F m2 n2 a2 b2) := by
        rw [← Finset.sum_mul, Finset.mul_sum]

theorem Conjectures.Goldbach.RoughRieszMobiusDivisorLcm : (by
  classical
  exact
    let alpha : ℕ → ℝ := fun n =>
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius (n / d) : ℝ)
    let riesz1 : ℕ → ℕ → ℝ := fun D d =>
      max 0 (1 - Real.log (d : ℝ) / Real.log (D : ℝ))
    let sD : ℕ → ℕ → ℝ := fun D n =>
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ n), alpha d * riesz1 D d
    let Tle : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun W D n => W n * sD D n
    let Tgt : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun W D n => W n * (ArithmeticFunction.moebius n : ℝ) - Tle W D n
    let tau : ℕ → ℝ := fun k => (k.divisors.card : ℝ)
    let g0 : ℕ → ℕ → ℝ := fun m n =>
      ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors,
        if Nat.gcd d1 d2 = 1 then
          (alpha d1 * alpha d2 / ((d1 : ℝ) * (d2 : ℝ))) *
          (tau (m / d1) * tau (n / d2) / (((m / d1 : ℕ) : ℝ) * ((n / d2 : ℕ) : ℝ)))
        else 0
    (∀ (W : ℕ → ℝ) (Q D n : ℕ),
      8 ≤ Q → 2 ≤ D → Q < D ^ 3 → 1 < n → n < Q → D < n.minFac →
      (Squarefree n → ¬ n.Prime → Tgt W D n = 0) ∧
      (n.Prime → Tgt W D n = -2 * W n) ∧
      ((∃ p : ℕ, p.Prime ∧ n = p ^ 2) → Tgt W D n = -W n)) ∧
    (∀ (W : ℕ → ℝ) (Q D : ℕ) (MW TVW : ℝ),
      2 ≤ Q → 2 ≤ D → 0 ≤ MW → 0 ≤ TVW →
      (∀ m ∈ Finset.Ico 1 Q, |W m| ≤ MW) →
      (∑ m ∈ Finset.Ico 1 (Q - 1), |W (m + 1) - W m|) ≤ TVW →
      let lhs := ∑ m ∈ Finset.Ico 1 Q, Tle W D m * Tle W D (Q - m)
      let w2 := ∑ m ∈ Finset.Ico 1 Q, W m * W (Q - m)
      let mlcm := ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
        if Nat.gcd d1 d2 ∣ Q then
          alpha d1 * riesz1 D d1 * alpha d2 * riesz1 D d2 / (Nat.lcm d1 d2 : ℝ)
        else 0
      |lhs - w2 * mlcm| ≤ 2 * (MW + TVW) ^ 2 * (D : ℝ) ^ 2 * (1 + Real.log (D : ℝ)) ^ 2) ∧
    (∀ (p a b : ℕ), p.Prime →
      g0 (p ^ a) (p ^ b) =
        if a = 0 ∧ b = 0 then 1
        else if a = 0 ∨ b = 0 then 0
        else -(((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) / ((p : ℝ) ^ (a + b))) ∧
    (∀ (p : ℕ), 2 ≤ p →
      (1 - 1 / (p : ℝ))⁻¹ ^ 4 * (1 - 4 / (p : ℝ) + 2 / (p : ℝ) ^ 2) =
        1 - (2 * (p : ℝ) - 1) ^ 2 / ((p : ℝ) - 1) ^ 4) ∧
    (∀ (X : ℕ) (σ : ℝ), 1 ≤ X → 0 ≤ σ → σ < 1 / 2 →
      (∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, |g0 m n| * (m : ℝ) ^ σ * (n : ℝ) ^ σ) ≤
        ∏ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
          (1 + (∑ a ∈ Finset.Icc 1 X, ((a + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ((1 - σ) * (a : ℝ)))) ^ 2))) := by
  classical
  intro alpha riesz1 sD Tle Tgt tau g0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- Part 1
  · intro W Q D n hQ hD hQD hn1 hnQ hminF
    have hfilter : (Finset.Icc 1 D).filter (fun d => d ∣ n) = {1} := by
      ext d
      simp only [mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨hd1, hdD⟩, hdn⟩
        by_contra hne
        have hgt : 1 < d := by omega
        have := Nat.minFac_le_of_dvd (by omega) hdn
        omega
      · rintro rfl
        exact ⟨⟨by omega, by omega⟩, one_dvd n⟩
    have hsD1 : sD D n = 1 := by
      dsimp [sD, alpha, riesz1]
      rw [hfilter, Finset.sum_singleton]
      simp [moebius_apply_one]
    have hTgt : Tgt W D n = W n * ((moebius n : ℝ) - 1) := by
      dsimp [Tgt, Tle]; rw [hsD1]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro hsq hnp
      have hcard : n.primeFactors.card = 2 := by
        have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
        have hge : ∀ p ∈ n.primeFactors, D < p := by
          intro p hp
          have hdvd := (Nat.mem_primeFactors.mp hp).2.1
          have hpp := (Nat.mem_primeFactors.mp hp).1
          have := Nat.minFac_le_of_dvd hpp.two_le hdvd
          omega
        have hle2 : n.primeFactors.card ≤ 2 := by
          by_contra hgt
          have h3 : 3 ≤ n.primeFactors.card := by omega
          have hpow : D ^ 3 ≤ ∏ p ∈ n.primeFactors, p := by
            calc D ^ 3 ≤ D ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) h3
              _ = ∏ _p ∈ n.primeFactors, D := by simp
              _ ≤ ∏ p ∈ n.primeFactors, p := by
                  gcongr with p hp
                  exact (hge p hp).le
          omega
        have hge2 : 2 ≤ n.primeFactors.card := by
          by_contra hlt
          have h01 : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
          rcases h01 with h0 | h1
          · rw [Finset.card_eq_zero.mp h0] at hprod; simp at hprod; omega
          · rcases Finset.card_eq_one.mp h1 with ⟨p, hp⟩
            rw [hp, Finset.prod_singleton] at hprod
            have hpp : p.Prime := (Nat.mem_primeFactors.mp (hp ▸ Finset.mem_singleton_self p)).1
            exact hnp (hprod ▸ hpp)
        omega
      have hmu : moebius n = 1 := by
        rcases Finset.card_eq_two.mp hcard with ⟨p, q, hpq, hpf⟩
        have hprod : ∏ r ∈ n.primeFactors, r = n := Nat.prod_primeFactors_of_squarefree hsq
        rw [hpf, Finset.prod_pair hpq] at hprod
        have hp_p : p.Prime := (Nat.mem_primeFactors.mp (hpf ▸ Finset.mem_insert_self p {q})).1
        have hq_p : q.Prime := (Nat.mem_primeFactors.mp (hpf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_p hq_p).mpr hpq
        rw [← hprod, isMultiplicative_moebius.map_mul_of_coprime hcop,
          moebius_apply_prime hp_p, moebius_apply_prime hq_p]
        norm_num
      rw [hTgt, hmu]; norm_num
    · intro hp
      rw [hTgt, moebius_apply_prime hp]; push_cast; ring
    · rintro ⟨p, hp, rfl⟩
      have hnsq : ¬ Squarefree (p ^ 2) := by
        intro hsq
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (by rw [sq])))
      rw [hTgt, moebius_eq_zero_of_not_squarefree hnsq]; norm_num
  -- Part 2
  · intro W Q D MW TVW hQ hD hMW hTVW hW hTV
    dsimp only
    let c : ℕ → ℝ := fun d => alpha d * riesz1 D d
    let w2 : ℝ := ∑ m ∈ Finset.Ico 1 Q, W m * W (Q - m)
    let f : ℕ → ℝ := fun m => W m * W (Q - m)
    have hf_bound : ∀ m ∈ Finset.Ico 1 Q, |f m| ≤ MW ^ 2 := by
      intro m hm
      dsimp [f]; rw [abs_mul]
      have hm1 := hW m hm
      have hm2 := hW (Q - m) (Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hm; omega,
        by have := Finset.mem_Ico.mp hm; omega⟩)
      have := mul_le_mul hm1 hm2 (abs_nonneg _) hMW
      simpa [sq] using this
    have hf_tv : (∑ m ∈ Finset.Ico 1 (Q - 1), |f (m + 1) - f m|) ≤ 2 * MW * TVW := by
      have hstep : ∀ m ∈ Finset.Ico 1 (Q - 1),
          |f (m + 1) - f m| ≤
          MW * |W (m + 1) - W m| + MW * |W (Q - m) - W (Q - m - 1)| := by
        intro m hm
        have hm' := Finset.mem_Ico.mp hm
        dsimp [f]
        have hsub : Q - (m + 1) = Q - m - 1 := by omega
        rw [hsub]
        have heq : W (m + 1) * W (Q - m - 1) - W m * W (Q - m) =
            (W (m + 1) - W m) * W (Q - m - 1) - W m * (W (Q - m) - W (Q - m - 1)) := by ring
        rw [heq]
        have h1 : |W (Q - m - 1)| ≤ MW := hW _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        have h2 : |W m| ≤ MW := hW _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        calc |(W (m + 1) - W m) * W (Q - m - 1) - W m * (W (Q - m) - W (Q - m - 1))|
            ≤ |(W (m + 1) - W m) * W (Q - m - 1)| + |W m * (W (Q - m) - W (Q - m - 1))| :=
              abs_sub _ _
          _ = |W (m + 1) - W m| * |W (Q - m - 1)| + |W m| * |W (Q - m) - W (Q - m - 1)| := by
              rw [abs_mul, abs_mul]
          _ ≤ |W (m + 1) - W m| * MW + MW * |W (Q - m) - W (Q - m - 1)| := by
              gcongr
          _ = MW * |W (m + 1) - W m| + MW * |W (Q - m) - W (Q - m - 1)| := by ring
      have hrev : ∑ m ∈ Finset.Ico 1 (Q - 1), |W (Q - m) - W (Q - m - 1)| =
          ∑ m ∈ Finset.Ico 1 (Q - 1), |W (m + 1) - W m| := by
        refine Finset.sum_nbij (fun m => Q - m - 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [mem_Ico] at hm ⊢; omega
        · intro m1 hm1 m2 hm2 heq; rw [Finset.mem_coe, mem_Ico] at hm1 hm2; dsimp at heq; omega
        · intro k hk; rw [Finset.mem_coe, mem_Ico] at hk
          exact ⟨Q - k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
        · intro m hm; simp only [mem_Ico] at hm
          rw [show Q - m - 1 + 1 = Q - m by omega]
      calc ∑ m ∈ Finset.Ico 1 (Q - 1), |f (m + 1) - f m|
          ≤ ∑ m ∈ Finset.Ico 1 (Q - 1),
              (MW * |W (m + 1) - W m| + MW * |W (Q - m) - W (Q - m - 1)|) :=
            Finset.sum_le_sum hstep
        _ = MW * (∑ m ∈ Finset.Ico 1 (Q - 1), |W (m + 1) - W m|) +
            MW * (∑ m ∈ Finset.Ico 1 (Q - 1), |W (Q - m) - W (Q - m - 1)|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 2 * MW * (∑ m ∈ Finset.Ico 1 (Q - 1), |W (m + 1) - W m|) := by
            rw [hrev]; ring
        _ ≤ 2 * MW * TVW := by gcongr
    have hlhs : (∑ m ∈ Finset.Ico 1 Q, Tle W D m * Tle W D (Q - m)) =
        ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
          c d1 * c d2 * (∑ m ∈ (Finset.Ico 1 Q).filter (fun m => d1 ∣ m ∧ d2 ∣ Q - m), f m) := by
      have hterm : ∀ m ∈ Finset.Ico 1 Q, Tle W D m * Tle W D (Q - m) =
          ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
            if d1 ∣ m ∧ d2 ∣ Q - m then c d1 * c d2 * f m else 0 := by
        intro m _
        dsimp [Tle, sD, c, f]
        rw [show W m * (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ m), alpha d * riesz1 D d) *
              (W (Q - m) * (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ Q - m), alpha d * riesz1 D d)) =
            (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ m), alpha d * riesz1 D d) *
            (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ Q - m), alpha d * riesz1 D d) *
            (W m * W (Q - m)) by ring]
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d2 _ => ?_
        by_cases h1 : d1 ∣ m <;> by_cases h2 : d2 ∣ Q - m <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [hlhs]
    have hmain : w2 * (∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
          if Nat.gcd d1 d2 ∣ Q then
            alpha d1 * riesz1 D d1 * alpha d2 * riesz1 D d2 / (Nat.lcm d1 d2 : ℝ)
          else 0) =
        ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
          c d1 * c d2 * (if Nat.gcd d1 d2 ∣ Q then w2 / (Nat.lcm d1 d2 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      dsimp [c]; split_ifs <;> ring
    rw [hmain, ← Finset.sum_sub_distrib]
    have hdiff_le : ∀ d1 ∈ Finset.Icc 1 D, ∀ d2 ∈ Finset.Icc 1 D,
        |(∑ m ∈ (Finset.Ico 1 Q).filter (fun m => d1 ∣ m ∧ d2 ∣ Q - m), f m) -
          (if Nat.gcd d1 d2 ∣ Q then w2 / (Nat.lcm d1 d2 : ℝ) else 0)| ≤
        2 * (MW + TVW) ^ 2 := by
      intro d1 hd1 d2 hd2
      have hd1' := (Finset.mem_Icc.mp hd1).1
      have hd2' := (Finset.mem_Icc.mp hd2).1
      by_cases hg : Nat.gcd d1 d2 ∣ Q
      · rw [if_pos hg]
        rcases crt_iff_mod_lcm hd1' hd2' hg with ⟨r, hr, hiff⟩
        have hflt : (Finset.Ico 1 Q).filter (fun m => d1 ∣ m ∧ d2 ∣ Q - m) =
            (Finset.Ico 1 Q).filter (fun m => m % Nat.lcm d1 d2 = r) := by
          ext m; simp only [mem_filter, mem_Ico]
          constructor
          · rintro ⟨hm, h⟩; exact ⟨hm, (hiff m hm.2).mp h⟩
          · rintro ⟨hm, h⟩; exact ⟨hm, (hiff m hm.2).mpr h⟩
        rw [hflt]
        have happrox := residue_class_approx hQ (Nat.lcm_pos hd1' hd2') hr f
          (MW ^ 2) (2 * MW * TVW) (sq_nonneg _) (by positivity) hf_bound hf_tv
        calc |(∑ m ∈ (Finset.Ico 1 Q).filter (fun m => m % Nat.lcm d1 d2 = r), f m) -
              w2 / (Nat.lcm d1 d2 : ℝ)|
            ≤ 2 * MW ^ 2 + 2 * MW * TVW := happrox
          _ ≤ 2 * (MW + TVW) ^ 2 := by nlinarith [sq_nonneg TVW, mul_nonneg hMW hTVW]
      · rw [if_neg hg, sub_zero]
        have hempty : (Finset.Ico 1 Q).filter (fun m => d1 ∣ m ∧ d2 ∣ Q - m) = ∅ := by
          ext m; simp only [mem_filter, mem_Ico, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hmQ⟩, h1, h2⟩
          apply hg
          have hg1 : Nat.gcd d1 d2 ∣ m := dvd_trans (Nat.gcd_dvd_left d1 d2) h1
          have hg2 : Nat.gcd d1 d2 ∣ Q - m := dvd_trans (Nat.gcd_dvd_right d1 d2) h2
          rw [show Q = m + (Q - m) by omega]
          exact dvd_add hg1 hg2
        rw [hempty, Finset.sum_empty, abs_zero]
        positivity
    have hsum_c : (∑ d ∈ Finset.Icc 1 D, |c d|) ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := by
      have h1 : ∀ d ∈ Finset.Icc 1 D, |c d| ≤ (d.divisors.card : ℝ) := by
        intro d hd
        have hd1 := (Finset.mem_Icc.mp hd).1
        dsimp [c]
        rw [abs_mul, abs_of_nonneg (riesz1_nonneg D d)]
        calc |alpha d| * riesz1 D d ≤ |alpha d| * 1 := by
              gcongr; exact riesz1_le_one hD hd1
          _ = |alpha d| := mul_one _
          _ ≤ (d.divisors.card : ℝ) := alpha_abs_le_card_divisors d
      have h2 : ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) =
          ∑ a ∈ Finset.Icc 1 D, (((Finset.Icc 1 D).filter (fun d => a ∣ d)).card : ℝ) := by
        have : ∀ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) =
            ∑ a ∈ Finset.Icc 1 D, if a ∣ d then (1 : ℝ) else 0 := by
          intro d hd
          have hd' := Finset.mem_Icc.mp hd
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          norm_cast
          congr 2; ext a
          simp only [Nat.mem_divisors, mem_filter, mem_Icc]
          exact ⟨fun ⟨had, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos had (by omega),
            le_trans (Nat.le_of_dvd (by omega) had) hd'.2⟩, had⟩, fun ⟨_, had⟩ => ⟨had, by omega⟩⟩
        rw [Finset.sum_congr rfl this, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_filter]; simp
      have h3 : ∀ a ∈ Finset.Icc 1 D,
          (((Finset.Icc 1 D).filter (fun d => a ∣ d)).card : ℝ) ≤ (D : ℝ) / (a : ℝ) := by
        intro a ha
        have ha' := Finset.mem_Icc.mp ha
        have hcard : ((Finset.Icc 1 D).filter (fun d => a ∣ d)).card ≤ D / a := by
          have : (Finset.Icc 1 D).filter (fun d => a ∣ d) ⊆ (Finset.Icc 1 (D / a)).image (fun k => a * k) := by
            intro d hd
            simp only [mem_filter, mem_Icc, mem_image] at hd ⊢
            rcases hd.2 with ⟨k, rfl⟩
            refine ⟨k, ⟨?_, ?_⟩, rfl⟩
            · by_contra h; push Not at h; simp [show k = 0 by omega] at hd
            · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hd.1.2)
          calc ((Finset.Icc 1 D).filter (fun d => a ∣ d)).card
              ≤ ((Finset.Icc 1 (D / a)).image (fun k => a * k)).card := Finset.card_le_card this
            _ ≤ (Finset.Icc 1 (D / a)).card := Finset.card_image_le
            _ = D / a := by simp
        calc (((Finset.Icc 1 D).filter (fun d => a ∣ d)).card : ℝ)
            ≤ ((D / a : ℕ) : ℝ) := by exact_mod_cast hcard
          _ ≤ (D : ℝ) / (a : ℝ) := Nat.cast_div_le
      calc ∑ d ∈ Finset.Icc 1 D, |c d|
          ≤ ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) := Finset.sum_le_sum h1
        _ = ∑ a ∈ Finset.Icc 1 D, (((Finset.Icc 1 D).filter (fun d => a ∣ d)).card : ℝ) := h2
        _ ≤ ∑ a ∈ Finset.Icc 1 D, (D : ℝ) / (a : ℝ) := Finset.sum_le_sum h3
        _ = (D : ℝ) * (∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := by
            gcongr; exact my_harmonic_le_one_add_log D (by omega)
    calc |∑ d1 ∈ Finset.Icc 1 D,
            ((∑ d2 ∈ Finset.Icc 1 D,
                c d1 * c d2 * (∑ m ∈ (Finset.Ico 1 Q).filter (fun m => d1 ∣ m ∧ d2 ∣ Q - m), f m)) -
             (∑ d2 ∈ Finset.Icc 1 D,
                c d1 * c d2 * (if Nat.gcd d1 d2 ∣ Q then w2 / (Nat.lcm d1 d2 : ℝ) else 0)))|
        ≤ ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
            |c d1| * |c d2| * (2 * (MW + TVW) ^ 2) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d1 hd1 => ?_)
          rw [← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d2 hd2 => ?_)
          rw [← mul_sub, abs_mul, abs_mul]
          gcongr; exact hdiff_le d1 hd1 d2 hd2
      _ = 2 * (MW + TVW) ^ 2 * (∑ d ∈ Finset.Icc 1 D, |c d|) ^ 2 := by
          rw [show (∑ d ∈ Finset.Icc 1 D, |c d|) ^ 2 =
            ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, |c d1| * |c d2| by
              rw [sq, Finset.sum_mul_sum]]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d2 _ => by ring
      _ ≤ 2 * (MW + TVW) ^ 2 * ((D : ℝ) * (1 + Real.log (D : ℝ))) ^ 2 := by
          gcongr
      _ = 2 * (MW + TVW) ^ 2 * (D : ℝ) ^ 2 * (1 + Real.log (D : ℝ)) ^ 2 := by ring
  -- Part 3
  · intro p a b hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hpow_ne : ((p : ℝ) ^ (a + b)) ≠ 0 := pow_ne_zero _ hp_pos.ne'
    dsimp [g0, alpha, tau]
    rw [Nat.divisors_prime_pow hp, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp_rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hrew : ∀ i ∈ Finset.range (a + 1), ∀ j ∈ Finset.range (b + 1),
        (if Nat.gcd (p ^ i) (p ^ j) = 1 then
          ((∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
           (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) /
            (((p ^ i : ℕ) : ℝ) * ((p ^ j : ℕ) : ℝ))) *
          ((((p ^ a / p ^ i).divisors.card : ℝ) * ((p ^ b / p ^ j).divisors.card : ℝ)) /
            (((p ^ a / p ^ i : ℕ) : ℝ) * ((p ^ b / p ^ j : ℕ) : ℝ)))
        else 0) =
        (if i = 0 ∨ j = 0 then
          (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
          (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) *
          (((a - i + 1 : ℕ) : ℝ) * ((b - j + 1 : ℕ) : ℝ))
        else 0) / ((p : ℝ) ^ (a + b)) := by
      intro i hi j hj
      have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hgcd : Nat.gcd (p ^ i) (p ^ j) = 1 ↔ i = 0 ∨ j = 0 := by
        constructor
        · intro h
          by_contra hc; push Not at hc
          have hdvd1 : p ∣ p ^ i := dvd_pow_self p hc.1
          have hdvd2 : p ∣ p ^ j := dvd_pow_self p hc.2
          have := Nat.dvd_gcd hdvd1 hdvd2
          rw [h] at this; exact hp.ne_one (Nat.dvd_one.mp this)
        · rintro (rfl | rfl) <;> simp
      by_cases h : i = 0 ∨ j = 0
      · rw [if_pos (hgcd.mpr h), if_pos h]
        rw [Nat.pow_div hia hp.pos, Nat.pow_div hjb hp.pos]
        have hc1 : (p ^ (a - i)).divisors.card = a - i + 1 := by
          rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        have hc2 : (p ^ (b - j)).divisors.card = b - j + 1 := by
          rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        rw [hc1, hc2]
        push_cast
        have hpa : (p : ℝ) ^ i * (p : ℝ) ^ (a - i) = (p : ℝ) ^ a := by
          rw [← pow_add, Nat.add_sub_cancel' hia]
        have hpb : (p : ℝ) ^ j * (p : ℝ) ^ (b - j) = (p : ℝ) ^ b := by
          rw [← pow_add, Nat.add_sub_cancel' hjb]
        have hden : ((p : ℝ) ^ i * (p : ℝ) ^ j) * ((p : ℝ) ^ (a - i) * (p : ℝ) ^ (b - j)) =
            (p : ℝ) ^ (a + b) := by
          calc ((p : ℝ) ^ i * (p : ℝ) ^ j) * ((p : ℝ) ^ (a - i) * (p : ℝ) ^ (b - j))
              = ((p : ℝ) ^ i * (p : ℝ) ^ (a - i)) * ((p : ℝ) ^ j * (p : ℝ) ^ (b - j)) := by ring
            _ = (p : ℝ) ^ a * (p : ℝ) ^ b := by rw [hpa, hpb]
            _ = (p : ℝ) ^ (a + b) := by rw [← pow_add]
        rw [← hden]
        field_simp
      · rw [if_neg (mt hgcd.mp h), if_neg h, zero_div]
    have hsum_eq : ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
          (if Nat.gcd (p ^ i) (p ^ j) = 1 then
            ((∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
             (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) /
              (((p ^ i : ℕ) : ℝ) * ((p ^ j : ℕ) : ℝ))) *
            ((((p ^ a / p ^ i).divisors.card : ℝ) * ((p ^ b / p ^ j).divisors.card : ℝ)) /
              (((p ^ a / p ^ i : ℕ) : ℝ) * ((p ^ b / p ^ j : ℕ) : ℝ)))
          else 0) =
        (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
          if i = 0 ∨ j = 0 then
            (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
            (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) *
            (((a - i + 1 : ℕ) : ℝ) * ((b - j + 1 : ℕ) : ℝ))
          else 0) / ((p : ℝ) ^ (a + b)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj => hrew i hi j hj
    rw [hsum_eq]
    have hincl : (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
          if i = 0 ∨ j = 0 then
            (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
            (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) *
            (((a - i + 1 : ℕ) : ℝ) * ((b - j + 1 : ℕ) : ℝ))
          else 0) =
        (∑ i ∈ Finset.range (a + 1),
          (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
            ((a - i + 1 : ℕ) : ℝ)) * ((b + 1 : ℕ) : ℝ) +
        ((a + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range (b + 1),
          (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) *
            ((b - j + 1 : ℕ) : ℝ)) -
        ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) := by
      have ha1 : (∑ d ∈ (p ^ 0).divisors, (moebius d : ℝ) * (moebius (p ^ 0 / d) : ℝ)) = 1 := by
        simpa using alpha_prime_pow hp 0
      let g : ℕ → ℕ → ℝ := fun i j =>
        (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
        (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) *
        (((a - i + 1 : ℕ) : ℝ) * ((b - j + 1 : ℕ) : ℝ))
      have hterm : ∀ i j, (if i = 0 ∨ j = 0 then g i j else 0) =
          (if j = 0 then g i j else 0) + (if i = 0 then g i j else 0) -
          (if i = 0 ∧ j = 0 then g i j else 0) := by
        intro i j; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
      calc ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
              (if i = 0 ∨ j = 0 then g i j else 0)
          = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
              ((if j = 0 then g i j else 0) + (if i = 0 then g i j else 0) -
               (if i = 0 ∧ j = 0 then g i j else 0)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
        _ = (∑ i ∈ Finset.range (a + 1), g i 0) +
            (∑ j ∈ Finset.range (b + 1), g 0 j) - g 0 0 := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have s1 : ∀ i, ∑ j ∈ Finset.range (b + 1), (if j = 0 then g i j else 0) = g i 0 :=
              fun i => by simp
            have s2 : ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
                (if i = 0 then g i j else 0) = ∑ j ∈ Finset.range (b + 1), g 0 j := by
              rw [Finset.sum_comm]; simp [s1]
            have s3 : ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
                (if i = 0 ∧ j = 0 then g i j else 0) = g 0 0 := by
              simp_rw [show ∀ i j, (if i = 0 ∧ j = 0 then g i j else 0) =
                if i = 0 then (if j = 0 then g i j else 0) else 0 by
                  intro i j; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]]
              rw [Finset.sum_comm]; simp [s1]
            simp_rw [s1]; rw [s2, s3]
        _ = _ := by
            dsimp [g]
            simp [ha1]
            rw [Finset.sum_mul, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hincl, sum_alpha_mul_succ hp a, sum_alpha_mul_succ hp b]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb] <;> ring
  -- Part 4
  · intro p hp
    have hp1 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hp2 : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have h1 : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
    rw [h1, inv_div]
    field_simp
    ring
  -- Part 5
  · intro X σ hX hσ0 hσ1
    let P : Finset ℕ := (Finset.Icc 2 X).filter Nat.Prime
    -- Re-use Part 3 formula directly via a local lemma
    have hg0_pp : ∀ (p : ℕ), p.Prime → ∀ (a b : ℕ),
        g0 (p ^ a) (p ^ b) =
          if a = 0 ∧ b = 0 then 1
          else if a = 0 ∨ b = 0 then 0
          else -(((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) / ((p : ℝ) ^ (a + b)) := by
      intro p hp a b
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      dsimp [g0, alpha, tau]
      rw [Nat.divisors_prime_pow hp, Nat.divisors_prime_pow hp, Finset.sum_map]
      simp_rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hrew : ∀ i ∈ Finset.range (a + 1), ∀ j ∈ Finset.range (b + 1),
          (if Nat.gcd (p ^ i) (p ^ j) = 1 then
            ((∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
             (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) /
              (((p ^ i : ℕ) : ℝ) * ((p ^ j : ℕ) : ℝ))) *
            ((((p ^ a / p ^ i).divisors.card : ℝ) * ((p ^ b / p ^ j).divisors.card : ℝ)) /
              (((p ^ a / p ^ i : ℕ) : ℝ) * ((p ^ b / p ^ j : ℕ) : ℝ)))
          else 0) =
          (if i = 0 ∨ j = 0 then
            (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
            (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) *
            (((a - i + 1 : ℕ) : ℝ) * ((b - j + 1 : ℕ) : ℝ))
          else 0) / ((p : ℝ) ^ (a + b)) := by
        intro i hi j hj
        have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hgcd : Nat.gcd (p ^ i) (p ^ j) = 1 ↔ i = 0 ∨ j = 0 := by
          constructor
          · intro h
            by_contra hc; push Not at hc
            have := Nat.dvd_gcd (dvd_pow_self p hc.1) (dvd_pow_self p hc.2)
            rw [h] at this; exact hp.ne_one (Nat.dvd_one.mp this)
          · rintro (rfl | rfl) <;> simp
        by_cases h : i = 0 ∨ j = 0
        · rw [if_pos (hgcd.mpr h), if_pos h, Nat.pow_div hia hp.pos, Nat.pow_div hjb hp.pos]
          have hc1 : (p ^ (a - i)).divisors.card = a - i + 1 := by
            rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
          have hc2 : (p ^ (b - j)).divisors.card = b - j + 1 := by
            rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
          rw [hc1, hc2]
          push_cast
          have hpa : (p : ℝ) ^ i * (p : ℝ) ^ (a - i) = (p : ℝ) ^ a := by
            rw [← pow_add, Nat.add_sub_cancel' hia]
          have hpb : (p : ℝ) ^ j * (p : ℝ) ^ (b - j) = (p : ℝ) ^ b := by
            rw [← pow_add, Nat.add_sub_cancel' hjb]
          have hden : ((p : ℝ) ^ i * (p : ℝ) ^ j) * ((p : ℝ) ^ (a - i) * (p : ℝ) ^ (b - j)) =
              (p : ℝ) ^ (a + b) := by
            calc ((p : ℝ) ^ i * (p : ℝ) ^ j) * ((p : ℝ) ^ (a - i) * (p : ℝ) ^ (b - j))
                = ((p : ℝ) ^ i * (p : ℝ) ^ (a - i)) * ((p : ℝ) ^ j * (p : ℝ) ^ (b - j)) := by ring
              _ = (p : ℝ) ^ a * (p : ℝ) ^ b := by rw [hpa, hpb]
              _ = (p : ℝ) ^ (a + b) := by rw [← pow_add]
          rw [← hden]; field_simp
        · rw [if_neg (mt hgcd.mp h), if_neg h, zero_div]
      have hsum_eq : ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            (if Nat.gcd (p ^ i) (p ^ j) = 1 then
              ((∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
               (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) /
                (((p ^ i : ℕ) : ℝ) * ((p ^ j : ℕ) : ℝ))) *
              ((((p ^ a / p ^ i).divisors.card : ℝ) * ((p ^ b / p ^ j).divisors.card : ℝ)) /
                (((p ^ a / p ^ i : ℕ) : ℝ) * ((p ^ b / p ^ j : ℕ) : ℝ)))
            else 0) =
          (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            if i = 0 ∨ j = 0 then
              (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
              (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) *
              (((a - i + 1 : ℕ) : ℝ) * ((b - j + 1 : ℕ) : ℝ))
            else 0) / ((p : ℝ) ^ (a + b)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j hj => hrew i hi j hj
      rw [hsum_eq]
      have ha1 : (∑ d ∈ (p ^ 0).divisors, (moebius d : ℝ) * (moebius (p ^ 0 / d) : ℝ)) = 1 := by
        simpa using alpha_prime_pow hp 0
      let g : ℕ → ℕ → ℝ := fun i j =>
        (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
        (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) *
        (((a - i + 1 : ℕ) : ℝ) * ((b - j + 1 : ℕ) : ℝ))
      have hterm : ∀ i j, (if i = 0 ∨ j = 0 then g i j else 0) =
          (if j = 0 then g i j else 0) + (if i = 0 then g i j else 0) -
          (if i = 0 ∧ j = 0 then g i j else 0) := by
        intro i j; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
      have hincl : (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            if i = 0 ∨ j = 0 then g i j else 0) =
          (∑ i ∈ Finset.range (a + 1),
            (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
              ((a - i + 1 : ℕ) : ℝ)) * ((b + 1 : ℕ) : ℝ) +
          ((a + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range (b + 1),
            (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) *
              ((b - j + 1 : ℕ) : ℝ)) -
          ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) := by
        calc ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
                (if i = 0 ∨ j = 0 then g i j else 0)
            = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
                ((if j = 0 then g i j else 0) + (if i = 0 then g i j else 0) -
                 (if i = 0 ∧ j = 0 then g i j else 0)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
          _ = (∑ i ∈ Finset.range (a + 1), g i 0) +
              (∑ j ∈ Finset.range (b + 1), g 0 j) - g 0 0 := by
              simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
              have s1 : ∀ i, ∑ j ∈ Finset.range (b + 1), (if j = 0 then g i j else 0) = g i 0 :=
                fun i => by simp
              have s2 : ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
                  (if i = 0 then g i j else 0) = ∑ j ∈ Finset.range (b + 1), g 0 j := by
                rw [Finset.sum_comm]; simp [s1]
              have s3 : ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
                  (if i = 0 ∧ j = 0 then g i j else 0) = g 0 0 := by
                simp_rw [show ∀ i j, (if i = 0 ∧ j = 0 then g i j else 0) =
                  if i = 0 then (if j = 0 then g i j else 0) else 0 by
                    intro i j; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]]
                rw [Finset.sum_comm]; simp [s1]
              simp_rw [s1]; rw [s2, s3]
          _ = _ := by
              dsimp [g]; simp [ha1]
              rw [Finset.sum_mul, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
      rw [show (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            if i = 0 ∨ j = 0 then
              (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
              (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) *
              (((a - i + 1 : ℕ) : ℝ) * ((b - j + 1 : ℕ) : ℝ))
            else 0) =
          (∑ i ∈ Finset.range (a + 1),
            (∑ d ∈ (p ^ i).divisors, (moebius d : ℝ) * (moebius (p ^ i / d) : ℝ)) *
              ((a - i + 1 : ℕ) : ℝ)) * ((b + 1 : ℕ) : ℝ) +
          ((a + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range (b + 1),
            (∑ d ∈ (p ^ j).divisors, (moebius d : ℝ) * (moebius (p ^ j / d) : ℝ)) *
              ((b - j + 1 : ℕ) : ℝ)) -
          ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) from hincl]
      rw [sum_alpha_mul_succ hp a, sum_alpha_mul_succ hp b]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb] <;> ring
    have hg0_one : g0 1 1 = 1 := by
      simpa using hg0_pp 2 Nat.prime_two 0 0
    have hfactor : ∀ (S : Finset ℕ) (m n : ℕ),
        (∀ p ∈ S, p.Prime) →
        (∀ p ∈ m.primeFactors, p ∈ S) →
        (∀ p ∈ n.primeFactors, p ∈ S) →
        m ≠ 0 → n ≠ 0 →
        |g0 m n| * (m : ℝ) ^ σ * (n : ℝ) ^ σ =
          ∏ p ∈ S, |g0 (p ^ m.factorization p) (p ^ n.factorization p)| *
            (p : ℝ) ^ (σ * ((m.factorization p + n.factorization p : ℕ) : ℝ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro m n _ hm hn hm0 hn0
        have hm1 : m = 1 := by
          by_contra hne
          rcases Nat.exists_prime_and_dvd hne with ⟨p, hp, hdvd⟩
          exact Finset.notMem_empty p (hm p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩))
        have hn1 : n = 1 := by
          by_contra hne
          rcases Nat.exists_prime_and_dvd hne with ⟨p, hp, hdvd⟩
          exact Finset.notMem_empty p (hn p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn0⟩))
        subst hm1 hn1; simp [hg0_one]
      | insert q T hqT ih =>
        intro m n hprime hm hn hm0 hn0
        have hq : q.Prime := hprime q (Finset.mem_insert_self q T)
        let am := m.factorization q
        let an := n.factorization q
        let m' := m / q ^ am
        let n' := n / q ^ an
        have hm_eq : m = q ^ am * m' := by
          have hd : q ^ am ∣ m := Nat.ordProj_dvd m q
          exact (Nat.mul_div_cancel' hd).symm
        have hn_eq : n = q ^ an * n' := by
          have hd : q ^ an ∣ n := Nat.ordProj_dvd n q
          exact (Nat.mul_div_cancel' hd).symm
        have hm'0 : m' ≠ 0 := fun h => hm0 (by rw [hm_eq, h, mul_zero])
        have hn'0 : n' ≠ 0 := fun h => hn0 (by rw [hn_eq, h, mul_zero])
        have hqm' : ¬ q ∣ m' := Nat.not_dvd_ordCompl hq hm0
        have hqn' : ¬ q ∣ n' := Nat.not_dvd_ordCompl hq hn0
        have hcop_prod : Nat.Coprime (q ^ am * q ^ an) (m' * n') := by
          rw [← pow_add]
          refine Nat.Coprime.pow_left _ ?_
          exact hq.coprime_iff_not_dvd.mpr (fun hd =>
            (hq.dvd_mul.mp hd).elim hqm' hqn')
        have hg0_split : g0 m n = g0 (q ^ am) (q ^ an) * g0 m' n' := by
          conv_lhs => rw [hm_eq, hn_eq]
          exact g0_mul_of_coprime hcop_prod
        have hfac_m' : ∀ p ∈ T, m'.factorization p = m.factorization p := by
          intro p hp
          have hne : p ≠ q := fun heq => hqT (heq ▸ hp)
          have h := Nat.factorization_mul (pow_ne_zero am hq.ne_zero) hm'0
          have hm1 : m.factorization p = (q ^ am).factorization p + m'.factorization p := by
            conv_lhs => rw [hm_eq]; rw [h, Finsupp.add_apply]
          have hq0 : (q ^ am).factorization p = 0 := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, hq.factorization,
              Finsupp.single_apply, if_neg hne.symm, smul_zero]
          rw [hq0, zero_add] at hm1
          exact hm1.symm
        have hfac_n' : ∀ p ∈ T, n'.factorization p = n.factorization p := by
          intro p hp
          have hne : p ≠ q := fun heq => hqT (heq ▸ hp)
          have h := Nat.factorization_mul (pow_ne_zero an hq.ne_zero) hn'0
          have hn1 : n.factorization p = (q ^ an).factorization p + n'.factorization p := by
            conv_lhs => rw [hn_eq]; rw [h, Finsupp.add_apply]
          have hq0 : (q ^ an).factorization p = 0 := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, hq.factorization,
              Finsupp.single_apply, if_neg hne.symm, smul_zero]
          rw [hq0, zero_add] at hn1
          exact hn1.symm
        have hpm' : ∀ p ∈ m'.primeFactors, p ∈ T := by
          intro p hp
          have hp_in : p ∈ m.primeFactors := by
            simp only [Nat.mem_primeFactors] at hp ⊢
            exact ⟨hp.1, dvd_trans hp.2.1 (by rw [hm_eq]; exact dvd_mul_left _ _), hm0⟩
          rcases Finset.mem_insert.mp (hm p hp_in) with rfl | hT
          · exact (hqm' (Nat.mem_primeFactors.mp hp).2.1).elim
          · exact hT
        have hpn' : ∀ p ∈ n'.primeFactors, p ∈ T := by
          intro p hp
          have hp_in : p ∈ n.primeFactors := by
            simp only [Nat.mem_primeFactors] at hp ⊢
            exact ⟨hp.1, dvd_trans hp.2.1 (by rw [hn_eq]; exact dvd_mul_left _ _), hn0⟩
          rcases Finset.mem_insert.mp (hn p hp_in) with rfl | hT
          · exact (hqn' (Nat.mem_primeFactors.mp hp).2.1).elim
          · exact hT
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
        have hrpow_m : (m : ℝ) ^ σ = (q : ℝ) ^ (σ * (am : ℝ)) * (m' : ℝ) ^ σ := by
          rw [hm_eq, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, mul_comm]
        have hrpow_n : (n : ℝ) ^ σ = (q : ℝ) ^ (σ * (an : ℝ)) * (n' : ℝ) ^ σ := by
          rw [hn_eq, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, mul_comm]
        have hrpow_q : (q : ℝ) ^ (σ * ((am + an : ℕ) : ℝ)) =
            (q : ℝ) ^ (σ * (am : ℝ)) * (q : ℝ) ^ (σ * (an : ℝ)) := by
          push_cast; rw [mul_add, Real.rpow_add hq_pos]
        rw [Finset.prod_insert hqT, hg0_split, abs_mul, hrpow_m, hrpow_n]
        have hih := ih m' n' (fun p hp => hprime p (Finset.mem_insert_of_mem hp)) hpm' hpn' hm'0 hn'0
        have hprod_eq : ∏ p ∈ T, |g0 (p ^ m'.factorization p) (p ^ n'.factorization p)| *
              (p : ℝ) ^ (σ * ((m'.factorization p + n'.factorization p : ℕ) : ℝ)) =
            ∏ p ∈ T, |g0 (p ^ m.factorization p) (p ^ n.factorization p)| *
              (p : ℝ) ^ (σ * ((m.factorization p + n.factorization p : ℕ) : ℝ)) :=
          Finset.prod_congr rfl fun p hp => by rw [hfac_m' p hp, hfac_n' p hp]
        rw [hprod_eq] at hih
        calc |g0 (q ^ am) (q ^ an)| * |g0 m' n'| *
              ((q : ℝ) ^ (σ * (am : ℝ)) * (m' : ℝ) ^ σ) *
              ((q : ℝ) ^ (σ * (an : ℝ)) * (n' : ℝ) ^ σ)
            = (|g0 (q ^ am) (q ^ an)| * ((q : ℝ) ^ (σ * (am : ℝ)) * (q : ℝ) ^ (σ * (an : ℝ)))) *
              (|g0 m' n'| * (m' : ℝ) ^ σ * (n' : ℝ) ^ σ) := by ring
          _ = |g0 (q ^ am) (q ^ an)| * (q : ℝ) ^ (σ * ((am + an : ℕ) : ℝ)) *
              ∏ p ∈ T, |g0 (p ^ m.factorization p) (p ^ n.factorization p)| *
                (p : ℝ) ^ (σ * ((m.factorization p + n.factorization p : ℕ) : ℝ)) := by
              rw [← hrpow_q, hih]
    let term : ℕ → ℕ → ℕ → ℝ := fun p a b =>
      |g0 (p ^ a) (p ^ b)| * (p : ℝ) ^ (σ * ((a + b : ℕ) : ℝ))
    have hlocal : ∀ p ∈ P,
        (∑ a ∈ Finset.Icc 0 X, ∑ b ∈ Finset.Icc 0 X, term p a b) =
          1 + (∑ a ∈ Finset.Icc 1 X, ((a + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ((1 - σ) * (a : ℝ)))) ^ 2 := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hterm_eq : ∀ a b : ℕ, term p a b =
          if a = 0 ∧ b = 0 then 1
          else if a = 0 ∨ b = 0 then 0
          else (((a + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ((1 - σ) * (a : ℝ)))) *
               (((b + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ((1 - σ) * (b : ℝ)))) := by
        intro a b
        dsimp [term]
        rw [hg0_pp p hp_prime a b]
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
        · simp only [ha, hb, and_false, or_false, ↓reduceIte]
          rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)),
            abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) ^ (a + b))]
          have hpow : ((p : ℝ) ^ (a + b))⁻¹ * (p : ℝ) ^ (σ * ((a + b : ℕ) : ℝ)) =
              ((p : ℝ) ^ ((1 - σ) * (a : ℝ)))⁻¹ * ((p : ℝ) ^ ((1 - σ) * (b : ℝ)))⁻¹ := by
            rw [← Real.rpow_natCast (p : ℝ) (a + b), ← Real.rpow_neg hp_pos.le,
              ← Real.rpow_add hp_pos]
            rw [← Real.rpow_neg hp_pos.le, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
            congr 1; push_cast; ring
          calc ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) / (p : ℝ) ^ (a + b) *
                (p : ℝ) ^ (σ * ((a + b : ℕ) : ℝ))
              = ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) *
                (((p : ℝ) ^ (a + b))⁻¹ * (p : ℝ) ^ (σ * ((a + b : ℕ) : ℝ))) := by
                rw [div_eq_mul_inv]; ring
            _ = ((a + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((1 - σ) * (a : ℝ)) *
                (((b + 1 : ℕ) : ℝ) / (p : ℝ) ^ ((1 - σ) * (b : ℝ))) := by
                rw [hpow]; simp only [div_eq_mul_inv]; ring
      have hsplit : Finset.Icc 0 X = insert 0 (Finset.Icc 1 X) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm_eq a b]
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : ∑ b ∈ insert 0 (Finset.Icc 1 X),
          (if (0 : ℕ) = 0 ∧ b = 0 then (1 : ℝ)
           else if (0 : ℕ) = 0 ∨ b = 0 then 0
           else (((0 + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ((1 - σ) * ((0 : ℕ) : ℝ)))) *
                (((b + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ((1 - σ) * (b : ℝ))))) = 1 := by
        rw [Finset.sum_insert (by simp)]; simp
      rw [h0]
      congr 1
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
      rw [Finset.sum_insert (by simp)]
      simp only [ha0, false_and, ↓reduceIte, or_true, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb0 : b ≠ 0 := by have := (Finset.mem_Icc.mp hb).1; omega
      simp [ha0, hb0]
    have hprod_eq : ∏ p ∈ P, (1 + (∑ a ∈ Finset.Icc 1 X,
          ((a + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ((1 - σ) * (a : ℝ)))) ^ 2) =
        ∑ f ∈ Fintype.piFinset (fun _ : P => Finset.Icc 0 X ×ˢ Finset.Icc 0 X),
          ∏ p : P, term p.1 (f p).1 (f p).2 := by
      have : ∀ p ∈ P, 1 + (∑ a ∈ Finset.Icc 1 X,
            ((a + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ((1 - σ) * (a : ℝ)))) ^ 2 =
          ∑ x : ↥(Finset.Icc 0 X ×ˢ Finset.Icc 0 X), term p x.1.1 x.1.2 := by
        intro p hp
        rw [Finset.sum_coe_sort (Finset.Icc 0 X ×ˢ Finset.Icc 0 X) (fun x => term p x.1 x.2),
          Finset.sum_product, hlocal p hp]
      rw [Finset.prod_congr rfl this, ← Finset.prod_coe_sort P,
        Fintype.prod_sum (fun (p : P) (x : ↥(Finset.Icc 0 X ×ˢ Finset.Icc 0 X)) => term p.1 x.1.1 x.1.2)]
      refine Finset.sum_nbij (fun f p => (f p).1) ?_ ?_ ?_ ?_
      · intro f _
        rw [Fintype.mem_piFinset]
        intro p; exact (f p).2
      · intro f1 _ f2 _ heq
        funext p; exact Subtype.ext (congr_fun heq p)
      · intro g hg
        rw [Finset.mem_coe, Fintype.mem_piFinset] at hg
        exact ⟨fun p => ⟨g p, hg p⟩, Finset.mem_univ _, rfl⟩
      · intro f _; rfl
    rw [hprod_eq, ← Finset.sum_product']
    let emb : ℕ × ℕ → P → ℕ × ℕ := fun x p => (x.1.factorization p.1, x.2.factorization p.1)
    have hmem_pi : ∀ x ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X,
        emb x ∈ Fintype.piFinset (fun _ : P => Finset.Icc 0 X ×ˢ Finset.Icc 0 X) := by
      intro x hx
      simp only [mem_product, mem_Icc, Fintype.mem_piFinset] at hx ⊢
      intro p
      have hp_prime : p.1.Prime := (Finset.mem_filter.mp p.2).2
      have hle1 : x.1.factorization p.1 ≤ x.1 := by
        by_contra hgt
        have : 2 ^ (x.1.factorization p.1) ≤ p.1 ^ (x.1.factorization p.1) :=
          Nat.pow_le_pow_left hp_prime.two_le _
        have : p.1 ^ (x.1.factorization p.1) ≤ x.1 :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x.1 p.1)
        have := Nat.lt_two_pow_self (n := x.1.factorization p.1)
        omega
      have hle2 : x.2.factorization p.1 ≤ x.2 := by
        by_contra hgt
        have : 2 ^ (x.2.factorization p.1) ≤ p.1 ^ (x.2.factorization p.1) :=
          Nat.pow_le_pow_left hp_prime.two_le _
        have : p.1 ^ (x.2.factorization p.1) ≤ x.2 :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x.2 p.1)
        have := Nat.lt_two_pow_self (n := x.2.factorization p.1)
        omega
      dsimp [emb]
      exact ⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩
    have hinj : Set.InjOn emb ↑(Finset.Icc 1 X ×ˢ Finset.Icc 1 X) := by
      intro x hx y hy heq
      simp only [Finset.mem_coe, mem_product, mem_Icc] at hx hy
      have hfac_eq : ∀ (u v : ℕ), 1 ≤ u → u ≤ X → 1 ≤ v → v ≤ X →
          (∀ p : P, u.factorization p.1 = v.factorization p.1) → u = v := by
        intro u v hu1 huX hv1 hvX h
        apply Nat.eq_of_factorization_eq (by omega) (by omega)
        intro p
        by_cases hp : p ∈ P
        · exact h ⟨p, hp⟩
        · have h1 : u.factorization p = 0 := by
            by_contra hz
            have hmem : p ∈ u.primeFactors := by
              rw [Nat.mem_primeFactors_of_ne_zero (by omega)]
              exact ⟨(Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hz |> fun h => by
                simpa [Nat.support_factorization] using h)),
                (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hz |> fun h => by
                  simpa [Nat.support_factorization] using h))⟩
            have hp_p := (Nat.mem_primeFactors.mp hmem).1
            have hp_le := Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hmem).2.1
            exact hp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_p.two_le, by omega⟩, hp_p⟩)
          have h2 : v.factorization p = 0 := by
            by_contra hz
            have hmem : p ∈ v.primeFactors := by
              rw [Nat.mem_primeFactors_of_ne_zero (by omega)]
              exact ⟨(Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hz |> fun h => by
                simpa [Nat.support_factorization] using h)),
                (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hz |> fun h => by
                  simpa [Nat.support_factorization] using h))⟩
            have hp_p := (Nat.mem_primeFactors.mp hmem).1
            have hp_le := Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hmem).2.1
            exact hp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_p.two_le, by omega⟩, hp_p⟩)
          rw [h1, h2]
      exact Prod.ext
        (hfac_eq x.1 y.1 hx.1.1 hx.1.2 hy.1.1 hy.1.2 fun p => congr_arg Prod.fst (congr_fun heq p))
        (hfac_eq x.2 y.2 hx.2.1 hx.2.2 hy.2.1 hy.2.2 fun p => congr_arg Prod.snd (congr_fun heq p))
    have hval : ∀ x ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X,
        |g0 x.1 x.2| * (x.1 : ℝ) ^ σ * (x.2 : ℝ) ^ σ =
          ∏ p : P, term p.1 (emb x p).1 (emb x p).2 := by
      intro x hx
      simp only [mem_product, mem_Icc] at hx
      rw [Finset.prod_coe_sort P (fun p => term p (x.1.factorization p) (x.2.factorization p))]
      exact hfactor P x.1 x.2
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Nat.mem_primeFactors.mp hp).1.two_le,
           le_trans (Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1) hx.1.2⟩,
          (Nat.mem_primeFactors.mp hp).1⟩)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Nat.mem_primeFactors.mp hp).1.two_le,
           le_trans (Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1) hx.2.2⟩,
          (Nat.mem_primeFactors.mp hp).1⟩)
        (by omega) (by omega)
    calc ∑ x ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X, |g0 x.1 x.2| * (x.1 : ℝ) ^ σ * (x.2 : ℝ) ^ σ
        = ∑ x ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X, ∏ p : P, term p.1 (emb x p).1 (emb x p).2 :=
          Finset.sum_congr rfl hval
      _ = ∑ f ∈ (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).image emb, ∏ p : P, term p.1 (f p).1 (f p).2 := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : P => Finset.Icc 0 X ×ˢ Finset.Icc 0 X),
            ∏ p : P, term p.1 (f p).1 (f p).2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun p _ => by
            dsimp [term]; positivity)
          intro f hf
          rcases Finset.mem_image.mp hf with ⟨x, hx, rfl⟩
          exact hmem_pi x hx
