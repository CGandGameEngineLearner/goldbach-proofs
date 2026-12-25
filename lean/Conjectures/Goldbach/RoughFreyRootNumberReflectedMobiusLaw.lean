import Mathlib

private lemma jacobiSym_prod_right (x : ℤ) (S : Finset ℕ) (hS : ∀ p ∈ S, p ≠ 0) :
    (∏ p ∈ S, jacobiSym x p) = jacobiSym x (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    haveI : NeZero a := ⟨hS a (Finset.mem_insert_self a s)⟩
    haveI : NeZero (∏ p ∈ s, p) :=
      ⟨Finset.prod_ne_zero_iff.mpr fun p hp => hS p (Finset.mem_insert_of_mem hp)⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih (fun p hp => hS p (Finset.mem_insert_of_mem hp)),
        jacobiSym.mul_right]

private lemma odd_reciprocity_law (a b : ℕ) (ha : Odd a) (hb : Odd b) (hcop : Nat.Coprime a b) :
    jacobiSym (-(a : ℤ)) b * jacobiSym (b : ℤ) a =
      if (a + b) % 4 = 2 then 1 else if a % 4 = 1 then -1 else 1 := by
  haveI : NeZero a := ⟨by rcases ha with ⟨k, rfl⟩; omega⟩
  haveI : NeZero b := ⟨by rcases hb with ⟨k, rfl⟩; omega⟩
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by
    rcases ha with ⟨k, rfl⟩; omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by
    rcases hb with ⟨k, rfl⟩; omega
  have hsq_ja : jacobiSym (a : ℤ) b * jacobiSym (a : ℤ) b = 1 := by
    have hne : jacobiSym (a : ℤ) b ≠ 0 := fun hz =>
      (jacobiSym.eq_zero_iff_not_coprime.mp hz) (by simpa [Int.gcd_natCast_natCast] using hcop)
    rcases jacobiSym.trichotomy (a : ℤ) b with h | h | h
    · exact absurd h hne
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hsq_jb : jacobiSym (b : ℤ) a * jacobiSym (b : ℤ) a = 1 := by
    have hne : jacobiSym (b : ℤ) a ≠ 0 := fun hz =>
      (jacobiSym.eq_zero_iff_not_coprime.mp hz) (by simpa [Int.gcd_natCast_natCast] using hcop.symm)
    rcases jacobiSym.trichotomy (b : ℤ) a with h | h | h
    · exact absurd h hne
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hneg : jacobiSym (-(a : ℤ)) b = jacobiSym (-1) b * jacobiSym (a : ℤ) b := by
    rw [show -(a : ℤ) = (-1 : ℤ) * (a : ℤ) by ring, jacobiSym.mul_left]
  rw [hneg, mul_assoc]
  have hqr : jacobiSym (a : ℤ) b * jacobiSym (b : ℤ) a =
      if a % 4 = 3 ∧ b % 4 = 3 then -1 else 1 := by
    rcases ha4 with ha1 | ha3 <;> rcases hb4 with hb1 | hb3
    · have h := jacobiSym.quadratic_reciprocity_one_mod_four ha1 hb
      rw [h, hsq_jb]; simp [ha1]
    · have h := jacobiSym.quadratic_reciprocity_one_mod_four ha1 hb
      rw [h, hsq_jb]; simp [ha1]
    · have h := jacobiSym.quadratic_reciprocity_one_mod_four hb1 ha
      rw [h, hsq_ja]; simp [hb1]
    · have h := jacobiSym.quadratic_reciprocity_three_mod_four ha3 hb3
      rw [h, neg_mul, hsq_jb]; simp [ha3, hb3]
  have hm1 : jacobiSym (-1 : ℤ) b = if b % 4 = 1 then 1 else -1 := by
    rcases hb4 with hb1 | hb3
    · rw [if_pos hb1, jacobiSym.at_neg_one hb]
      simp [ZMod.χ₄_nat_one_mod_four hb1]
    · rw [if_neg (by omega), jacobiSym.at_neg_one hb]
      simp [ZMod.χ₄_nat_three_mod_four hb3]
  rw [hqr, hm1]
  have hsum : (a + b) % 4 = (a % 4 + b % 4) % 4 := by omega
  rcases ha4 with ha1 | ha3 <;> rcases hb4 with hb1 | hb3
  · rw [hsum, ha1, hb1]; norm_num
  · rw [hsum, ha1, hb3]; norm_num
  · rw [hsum, ha3, hb1]; norm_num
  · rw [hsum, ha3, hb3]; norm_num

theorem Conjectures.Goldbach.RoughFreyRootNumberReflectedMobiusLaw : (by
  classical
  let wA (b p : ℕ) : ℤ := -jacobiSym (b : ℤ) p
  let wB (a p : ℕ) : ℤ := -jacobiSym (-(a : ℤ)) p
  let eps2 (a : ℕ) : ℤ := if a % 8 = 1 then -1 else 1
  exact
    (∀ a b : ℕ, Odd a → Odd b → Nat.Coprime a b →
      jacobiSym (-(a : ℤ)) b * jacobiSym (b : ℤ) a =
        if (a + b) % 4 = 2 then 1 else if a % 4 = 1 then -1 else 1) ∧
    (∀ a b : ℕ, Odd a → Odd b → Squarefree a → Squarefree b → Nat.Coprime a b →
      (∏ p ∈ a.primeFactors, wA b p) = (ArithmeticFunction.moebius a : ℤ) * jacobiSym (b : ℤ) a ∧
      (∏ p ∈ b.primeFactors, wB a p) = (ArithmeticFunction.moebius b : ℤ) * jacobiSym (-(a : ℤ)) b ∧
      (∏ p ∈ a.primeFactors, wA b p) * (∏ p ∈ b.primeFactors, wB a p) =
        (if (a + b) % 4 = 2 then 1 else if a % 4 = 1 then -1 else 1) *
          (ArithmeticFunction.moebius a : ℤ) * (ArithmeticFunction.moebius b : ℤ)) ∧
    (∀ (m : ℕ) (f : ℕ → ℤ), 3 ≤ m →
      ∑ a ∈ (Finset.Ioo 0 (2 ^ m)).filter Odd, eps2 a * f a * f (2 ^ m - a) =
        2 * ∑ a ∈ (Finset.Ioo 0 (2 ^ m)).filter (fun a => a % 8 = 5), f a * f (2 ^ m - a)) ∧
    ((∀ {R : Type} [CommRing R] (a b : R),
      let c4 : R := 16 * (a ^ 2 + a * b + b ^ 2)
      let c6 : R := 32 * (a - b) * (2 * a + b) * (a + 2 * b)
      let Delta : R := 16 * a ^ 2 * b ^ 2 * (a + b) ^ 2
      c4 ^ 3 - c6 ^ 2 = 1728 * Delta) ∧
      (∀ (a b p : ℕ), Nat.Prime p → Odd p → Nat.Coprime a b → p ∣ a * b * (a + b) →
        p ∣ 16 * a ^ 2 * b ^ 2 * (a + b) ^ 2 ∧ ¬ (p ∣ 16 * (a ^ 2 + a * b + b ^ 2))))) := by
  classical
  let wA (b p : ℕ) : ℤ := -jacobiSym (b : ℤ) p
  let wB (a p : ℕ) : ℤ := -jacobiSym (-(a : ℤ)) p
  let eps2 (a : ℕ) : ℤ := if a % 8 = 1 then -1 else 1
  refine ⟨odd_reciprocity_law, ?_, ?_, ?_⟩
  · intro a b ha hb hsfa hsfb hcop
    have hprod_sf : ∀ (x : ℤ) (n : ℕ), Squarefree n →
        (∏ p ∈ n.primeFactors, (-jacobiSym x p)) = (ArithmeticFunction.moebius n : ℤ) * jacobiSym x n := by
      intro x n hsfn
      have h1 : (∏ p ∈ n.primeFactors, (-jacobiSym x p)) =
          (-1 : ℤ) ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, jacobiSym x p := by
        calc (∏ p ∈ n.primeFactors, (-jacobiSym x p))
            = ∏ p ∈ n.primeFactors, ((-1 : ℤ) * jacobiSym x p) := by
              refine Finset.prod_congr rfl fun _ _ => by ring
          _ = (∏ _p ∈ n.primeFactors, (-1 : ℤ)) * ∏ p ∈ n.primeFactors, jacobiSym x p :=
              Finset.prod_mul_distrib
          _ = (-1 : ℤ) ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, jacobiSym x p := by
              simp [Finset.prod_const]
      rw [h1, jacobiSym_prod_right x n.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero),
          Nat.prod_primeFactors_of_squarefree hsfn,
          ArithmeticFunction.moebius_apply_of_squarefree hsfn]
      congr 2
      rw [ArithmeticFunction.cardFactors_apply, Nat.primeFactors]
      exact List.toFinset_card_of_nodup hsfn.nodup_primeFactorsList
    have hA : (∏ p ∈ a.primeFactors, wA b p) = (ArithmeticFunction.moebius a : ℤ) * jacobiSym (b : ℤ) a :=
      hprod_sf (b : ℤ) a hsfa
    have hB : (∏ p ∈ b.primeFactors, wB a p) = (ArithmeticFunction.moebius b : ℤ) * jacobiSym (-(a : ℤ)) b :=
      hprod_sf (-(a : ℤ)) b hsfb
    refine ⟨hA, hB, ?_⟩
    rw [hA, hB]
    have hrec := odd_reciprocity_law a b ha hb hcop
    linear_combination (ArithmeticFunction.moebius a : ℤ) * (ArithmeticFunction.moebius b : ℤ) * hrec
  · intro m f hm
    have h8dvd : 8 ∣ 2 ^ m := by
      have : 2 ^ 3 ∣ 2 ^ m := Nat.pow_dvd_pow 2 hm
      simpa using this
    set S : Finset ℕ := (Finset.Ioo 0 (2 ^ m)).filter Odd
    let S1 := (Finset.Ioo 0 (2 ^ m)).filter (fun a => a % 8 = 1)
    let S3 := (Finset.Ioo 0 (2 ^ m)).filter (fun a => a % 8 = 3)
    let S5 := (Finset.Ioo 0 (2 ^ m)).filter (fun a => a % 8 = 5)
    let S7 := (Finset.Ioo 0 (2 ^ m)).filter (fun a => a % 8 = 7)
    let g (a : ℕ) : ℤ := f a * f (2 ^ m - a)
    have hbij17 : ∑ a ∈ S1, g a = ∑ a ∈ S7, g a := by
      refine Finset.sum_bij (fun a _ => 2 ^ m - a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [S1, S7, Finset.mem_filter, Finset.mem_Ioo] at ha ⊢
        rcases h8dvd with ⟨k, hk⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [S1, Finset.mem_filter, Finset.mem_Ioo] at ha₁ ha₂
        omega
      · intro b hb
        simp only [S1, S7, Finset.mem_filter, Finset.mem_Ioo] at hb ⊢
        rcases h8dvd with ⟨k, hk⟩
        exact ⟨2 ^ m - b, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · intro a ha
        simp only [S1, Finset.mem_filter, Finset.mem_Ioo] at ha
        dsimp only [g]
        rw [show 2 ^ m - (2 ^ m - a) = a by omega, mul_comm]
    have hbij35 : ∑ a ∈ S3, g a = ∑ a ∈ S5, g a := by
      refine Finset.sum_bij (fun a _ => 2 ^ m - a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [S3, S5, Finset.mem_filter, Finset.mem_Ioo] at ha ⊢
        rcases h8dvd with ⟨k, hk⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [S3, Finset.mem_filter, Finset.mem_Ioo] at ha₁ ha₂
        omega
      · intro b hb
        simp only [S3, S5, Finset.mem_filter, Finset.mem_Ioo] at hb ⊢
        rcases h8dvd with ⟨k, hk⟩
        exact ⟨2 ^ m - b, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · intro a ha
        simp only [S3, Finset.mem_filter, Finset.mem_Ioo] at ha
        dsimp only [g]
        rw [show 2 ^ m - (2 ^ m - a) = a by omega, mul_comm]
    have hS_eq : S = (S1 ∪ S3) ∪ (S5 ∪ S7) := by
      ext a
      simp only [S, S1, S3, S5, S7, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo, Nat.odd_iff]
      omega
    have hsum_split : ∑ a ∈ S, eps2 a * f a * f (2 ^ m - a) =
        (∑ a ∈ S1, (-g a)) + (∑ a ∈ S3, g a) + (∑ a ∈ S5, g a) + (∑ a ∈ S7, g a) := by
      have hd13 : Disjoint S1 S3 := Finset.disjoint_filter.mpr fun _ _ h1 h3 => by omega
      have hd57 : Disjoint S5 S7 := Finset.disjoint_filter.mpr fun _ _ h5 h7 => by omega
      have hd1357 : Disjoint (S1 ∪ S3) (S5 ∪ S7) := by
        rw [Finset.disjoint_left]
        intro a h13 h57
        simp only [S1, S3, S5, S7, Finset.mem_union, Finset.mem_filter] at h13 h57
        omega
      rw [hS_eq, Finset.sum_union hd1357, Finset.sum_union hd13, Finset.sum_union hd57]
      have hs1 : ∑ a ∈ S1, eps2 a * f a * f (2 ^ m - a) = ∑ a ∈ S1, (-g a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have h1 : a % 8 = 1 := (Finset.mem_filter.mp ha).2
        dsimp only [eps2, g]
        rw [if_pos h1]
        ring
      have hs3 : ∑ a ∈ S3, eps2 a * f a * f (2 ^ m - a) = ∑ a ∈ S3, g a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have h3 : a % 8 = 3 := (Finset.mem_filter.mp ha).2
        dsimp only [eps2, g]
        rw [if_neg (by omega)]
        ring
      have hs5 : ∑ a ∈ S5, eps2 a * f a * f (2 ^ m - a) = ∑ a ∈ S5, g a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have h5 : a % 8 = 5 := (Finset.mem_filter.mp ha).2
        dsimp only [eps2, g]
        rw [if_neg (by omega)]
        ring
      have hs7 : ∑ a ∈ S7, eps2 a * f a * f (2 ^ m - a) = ∑ a ∈ S7, g a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have h7 : a % 8 = 7 := (Finset.mem_filter.mp ha).2
        dsimp only [eps2, g]
        rw [if_neg (by omega)]
        ring
      rw [hs1, hs3, hs5, hs7]
      ring
    rw [hsum_split, Finset.sum_neg_distrib, hbij17, hbij35]
    change _ = 2 * ∑ a ∈ S5, g a
    ring
  · constructor
    · intro R _ a b
      dsimp only
      ring
    · intro a b p hp hodd hcop hdvd
      constructor
      · have : a * b * (a + b) ∣ 16 * a ^ 2 * b ^ 2 * (a + b) ^ 2 :=
          ⟨16 * a * b * (a + b), by ring⟩
        exact dvd_trans hdvd this
      · intro hc4
        have hp_not16 : ¬ p ∣ 16 := by
          intro h16
          have h2 : p ∣ 2 ^ 4 := by simpa using h16
          have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow h2
          have := (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one
          rcases hodd with ⟨k, hk⟩
          omega
        have hq : p ∣ a ^ 2 + a * b + b ^ 2 :=
          (hp.dvd_mul.mp hc4).resolve_left hp_not16
        have hpa_pb : p ∣ a → p ∣ b → False := fun hpa hpb =>
          hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hpa hpb)
        rcases hp.dvd_mul.mp hdvd with hab | hab_sum
        · rcases hp.dvd_mul.mp hab with hpa | hpb
          · have h1 : p ∣ a ^ 2 + a * b := by
              rcases hpa with ⟨k, rfl⟩
              exact ⟨p * k ^ 2 + k * b, by ring⟩
            have h2 : p ∣ b ^ 2 := (Nat.dvd_add_right h1).mp (by simpa [add_assoc] using hq)
            exact hpa_pb hpa (hp.dvd_of_dvd_pow h2)
          · have h1 : p ∣ a * b + b ^ 2 := by
              rcases hpb with ⟨k, rfl⟩
              exact ⟨a * k + p * k ^ 2, by ring⟩
            have h2 : p ∣ a ^ 2 := (Nat.dvd_add_left h1).mp (by simpa [add_assoc] using hq)
            exact hpa_pb (hp.dvd_of_dvd_pow h2) hpb
        · have h1 : p ∣ (a + b) ^ 2 := dvd_trans hab_sum (dvd_pow_self _ (by norm_num))
          have heq : (a + b) ^ 2 = (a ^ 2 + a * b + b ^ 2) + a * b := by ring
          have h2 : p ∣ a * b := (Nat.dvd_add_right hq).mp (heq ▸ h1)
          rcases hp.dvd_mul.mp h2 with hpa | hpb
          · exact hpa_pb hpa ((Nat.dvd_add_right hpa).mp hab_sum)
          · exact hpa_pb ((Nat.dvd_add_left hpb).mp hab_sum) hpb
