import Mathlib

theorem Conjectures.Collatz.GridIntervalCount : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h n => ∑ i ∈ Finset.range h, (Tn i n % 2); let E : ℕ → ℕ → ℕ → Prop := fun h l n => ∀ i : ℕ, i < l → Tn h (n + i) = Tn h n; let S : ℕ → ℕ → ℕ → Prop := fun h l n => E h l n ∧ ∀ i : ℕ, i < l → q h (n + i) = q h n; let B : ℕ → ℕ → ℕ := fun h l => cnt (2 ^ h) (fun n => ¬ S h l n); let W : ℕ → ℕ → ℕ → ℕ → ℕ := fun h l a m => cnt m (fun j => ¬ E h l (a + j)); ∀ h l a m : ℕ, (m / 2 ^ h - 1) * B h l ≤ W h l a m ∧ W h l a m ≤ (m / 2 ^ h + 1) * B h l)) := by
  classical
  dsimp only
  intro h l a m

  let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let Tn : ℕ → ℕ → ℕ := fun k x =>
    Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
  let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p =>
    (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card
  let q : ℕ → ℕ → ℕ := fun h n =>
    ∑ i ∈ Finset.range h, (Tn i n % 2)
  let E : ℕ → ℕ → ℕ → Prop := fun h l n =>
    ∀ i : ℕ, i < l → Tn h (n + i) = Tn h n
  let S : ℕ → ℕ → ℕ → Prop := fun h l n =>
    E h l n ∧ ∀ i : ℕ, i < l → q h (n + i) = q h n
  let B : ℕ → ℕ → ℕ := fun h l => cnt (2 ^ h) (fun n => ¬ S h l n)
  let W : ℕ → ℕ → ℕ → ℕ → ℕ := fun h l a m =>
    cnt m (fun j => ¬ E h l (a + j))

  change (m / 2 ^ h - 1) * B h l ≤ W h l a m ∧
    W h l a m ≤ (m / 2 ^ h + 1) * B h l

  let P : ℕ := 2 ^ h
  let d : ℕ := m / P
  have hP : 0 < P := by
    dsimp [P]
    positivity

  have hqsucc : ∀ j n, q (j + 1) n = q j n + Tn j n % 2 := by
    intro j n
    simp [q, Finset.sum_range_succ]
  have hTnsucc : ∀ j n, Tn (j + 1) n = T (Tn j n) := by
    intro j n
    rfl
  have hTshift : ∀ x r w,
      T (x + 2 * (w * 3 ^ r)) = T x + w * 3 ^ (r + x % 2) := by
    intro x r w
    have hpar : (x + 2 * (w * 3 ^ r)) % 2 = x % 2 := by
      rw [Nat.add_mul_mod_self_left]
    by_cases h0 : x % 2 = 0
    · have hpar0 : (x + 2 * (w * 3 ^ r)) % 2 = 0 := by rw [hpar, h0]
      have hdiv : (x + 2 * (w * 3 ^ r)) / 2 = x / 2 + w * 3 ^ r := by
        rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      dsimp [T]
      rw [if_pos hpar0]
      rw [if_pos h0, hdiv, h0]
      simp
    · have h1 : x % 2 = 1 := by omega
      have hpar1 : (x + 2 * (w * 3 ^ r)) % 2 ≠ 0 := by rw [hpar, h1]; omega
      have hdiv : (3 * (x + 2 * (w * 3 ^ r)) + 1) / 2 =
          (3 * x + 1) / 2 + 3 * (w * 3 ^ r) := by
        have harg : 3 * (x + 2 * (w * 3 ^ r)) + 1 =
            (3 * x + 1) + 2 * (3 * (w * 3 ^ r)) := by ring
        rw [harg, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      dsimp [T]
      rw [if_neg hpar1]
      rw [if_neg (by omega : ¬ x % 2 = 0), hdiv]
      rw [h1, pow_succ]
      ring

  have htrans : ∀ j n w,
      q j (n + w * 2 ^ j) = q j n ∧
      Tn j (n + w * 2 ^ j) = Tn j n + w * 3 ^ (q j n) := by
    intro j
    induction j with
    | zero =>
        intro n w
        simp [q, Tn]
    | succ j ih =>
        intro n w
        have harg : n + w * 2 ^ (j + 1) = n + (2 * w) * 2 ^ j := by
          rw [pow_succ]
          ring
        have hih := ih n (2 * w)
        have hqx : q j (n + w * 2 ^ (j + 1)) = q j n := by
          rw [harg]
          exact hih.1
        let x0 : ℕ := Tn j n
        let r0 : ℕ := q j n
        let y0 : ℕ := w * 3 ^ r0
        have hTx : Tn j (n + w * 2 ^ (j + 1)) = x0 + 2 * y0 := by
          rw [harg, hih.2]
          dsimp [x0, y0, r0]
          ring
        have hparity : (Tn j (n + w * 2 ^ (j + 1))) % 2 = x0 % 2 := by
          rw [hTx, Nat.add_mul_mod_self_left]
        constructor
        · rw [hqsucc, hqsucc, hqx, hparity]
        · rw [hTnsucc, hTx]
          have hts := hTshift x0 r0 w
          dsimp [x0, r0, y0] at hts
          calc
            T (Tn j n + 2 * (w * 3 ^ (q j n))) =
                T (Tn j n) + w * 3 ^ (q j n + Tn j n % 2) := hts
            _ = T (Tn j n) + w * 3 ^ (q (j + 1) n) := by
              rw [hqsucc]

  have hlift_good : ∀ r w, S h l r → E h l (r + w * P) := by
    intro r w hSr i hi
    rcases hSr with ⟨hEr, hQr⟩
    calc
      Tn h ((r + w * P) + i) = Tn h ((r + i) + w * P) := by
        rw [show (r + w * P) + i = (r + i) + w * P by ring]
      _ = Tn h (r + i) + w * 3 ^ (q h (r + i)) := (htrans h (r + i) w).2
      _ = Tn h r + w * 3 ^ (q h r) := by rw [hEr i hi, hQr i hi]
      _ = Tn h (r + w * P) := (htrans h r w).2.symm

  have hbad_unique : ∀ r w1 w2,
      E h l (r + w1 * P) → E h l (r + w2 * P) → w1 ≠ w2 → S h l r := by
    intro r w1 w2 hE1 hE2 hwne
    have hpair : ∀ i, i < l → Tn h (r + i) = Tn h r ∧ q h (r + i) = q h r := by
      intro i hi
      let A := Tn h (r + i)
      let B0 := Tn h r
      let S1 := 3 ^ (q h (r + i))
      let T1 := 3 ^ (q h r)
      have hleft1 : Tn h ((r + w1 * P) + i) = A + w1 * S1 := by
        rw [show (r + w1 * P) + i = (r + i) + w1 * P by ring]
        exact (htrans h (r + i) w1).2
      have hright1 : Tn h (r + w1 * P) = B0 + w1 * T1 := by
        exact (htrans h r w1).2
      have hEq1 : A + w1 * S1 = B0 + w1 * T1 := by
        rw [← hleft1, ← hright1]
        exact hE1 i hi
      have hleft2 : Tn h ((r + w2 * P) + i) = A + w2 * S1 := by
        rw [show (r + w2 * P) + i = (r + i) + w2 * P by ring]
        exact (htrans h (r + i) w2).2
      have hright2 : Tn h (r + w2 * P) = B0 + w2 * T1 := by
        exact (htrans h r w2).2
      have hEq2 : A + w2 * S1 = B0 + w2 * T1 := by
        rw [← hleft2, ← hright2]
        exact hE2 i hi
      have hPow : S1 = T1 := by
        have h1Z := congrArg (fun n : ℕ => (n : ℤ)) hEq1
        have h2Z := congrArg (fun n : ℕ => (n : ℤ)) hEq2
        push_cast at h1Z h2Z
        have hwZ : (w2 : ℤ) - (w1 : ℤ) ≠ 0 := by
          have hwZ' : (w2 : ℤ) ≠ (w1 : ℤ) := by
            intro hw
            exact hwne (Nat.cast_injective hw.symm)
          omega
        have hprod : ((w2 : ℤ) - (w1 : ℤ)) * ((S1 : ℤ) - (T1 : ℤ)) = 0 := by
          have : ((w2 : ℤ) - (w1 : ℤ)) * (S1 : ℤ) =
              ((w2 : ℤ) - (w1 : ℤ)) * (T1 : ℤ) := by linarith
          nlinarith
        have hST : (S1 : ℤ) - (T1 : ℤ) = 0 :=
          (mul_eq_zero.mp hprod).resolve_left hwZ
        have hSeq : (S1 : ℤ) = (T1 : ℤ) := by omega
        exact Nat.cast_injective hSeq
      have hqeq : q h (r + i) = q h r :=
        Nat.pow_right_injective (by norm_num : 2 ≤ 3) hPow
      have hAeq : A = B0 := by
        have hEq1' : A + w1 * T1 = B0 + w1 * T1 := by
          simpa [hPow] using hEq1
        exact Nat.add_right_cancel hEq1'
      exact ⟨hAeq, hqeq⟩
    exact ⟨fun i hi => (hpair i hi).1, fun i hi => (hpair i hi).2⟩

  have hfib_bounds : ∀ r, r < P →
      d ≤ ((Finset.Ico a (a + m)).filter (fun x => x % P = r)).card ∧
      ((Finset.Ico a (a + m)).filter (fun x => x % P = r)).card ≤ d + 1 := by
    intro r hr
    let p : ℕ → Prop := fun x => x ≡ r [MOD P]
    let fib : ℕ := ((Finset.Ico a (a + m)).filter p).card
    have hfib_orig :
        ((Finset.Ico a (a + m)).filter (fun x => x % P = r)).card = fib := by
      dsimp [fib]
      congr 1
      apply Finset.filter_congr
      intro x hx
      simp [p, Nat.ModEq, Nat.mod_eq_of_lt hr]
    rw [hfib_orig]
    have hIco : Finset.Ico a (a + m) = Finset.range (a + m) \ Finset.range a := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range]
      constructor
      · intro hx
        exact ⟨hx.2, by omega⟩
      · intro hx
        exact ⟨by omega, hx.1⟩
    have hsub : (Finset.range a).filter p ⊆ (Finset.range (a + m)).filter p := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨by omega, hx.2⟩
    have hdiff : (Finset.range (a + m)).filter p \ (Finset.range a).filter p =
        (Finset.Ico a (a + m)).filter p := by
      rw [hIco]
      ext x
      by_cases hxa : x < a <;> by_cases hxb : x < a + m <;>
        simp [Finset.mem_filter, hxa, hxb]
    have hfib_eq_count : fib = Nat.count p (a + m) - Nat.count p a := by
      dsimp [fib]
      rw [← hdiff, Finset.card_sdiff_of_subset hsub]
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    have hcount_le : Nat.count p a ≤ Nat.count p (a + m) := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      exact Finset.card_le_card hsub
    have hcount_add : Nat.count p (a + m) = Nat.count p a + fib := by
      rw [hfib_eq_count]
      exact (Nat.sub_add_cancel hcount_le).symm.trans
        (add_comm (Nat.count p (a + m) - Nat.count p a) (Nat.count p a))
    have hcount_b := Nat.count_modEq_card (a + m) hP r
    have hcount_a := Nat.count_modEq_card a hP r
    rw [Nat.mod_eq_of_lt hr] at hcount_b hcount_a
    let ea : ℕ := if r < a % P then 1 else 0
    let eb : ℕ := if r < (a + m) % P then 1 else 0
    have hea : Nat.count p a = a / P + ea := by simpa [p, ea] using hcount_a
    have heb : Nat.count p (a + m) = (a + m) / P + eb := by
      simpa [p, eb] using hcount_b
    have hdivadd : (a + m) / P =
        a / P + m / P + (if P ≤ a % P + m % P then 1 else 0) := by
      simpa [Nat.add_assoc] using Nat.add_div hP (a := a) (b := m)
    have hmodsum : (a + m) % P = (a % P + m % P) % P := Nat.add_mod a m P
    have hfib_rel : fib + ea =
        m / P + (if P ≤ a % P + m % P then 1 else 0) + eb := by
      have hrel := hcount_add
      rw [hea, heb, hdivadd] at hrel
      omega
    have hea_le1 : ea ≤ 1 := by dsimp [ea]; split_ifs <;> omega
    have heb_le1 : eb ≤ 1 := by dsimp [eb]; split_ifs <;> omega
    have hra_lt : a % P < P := Nat.mod_lt a hP
    have hrm_lt : m % P < P := Nat.mod_lt m hP
    by_cases hc : P ≤ a % P + m % P
    · have hmod_eq : (a + m) % P = a % P + m % P - P := by
        rw [hmodsum, Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
      have heb_le_ea : eb ≤ ea := by
        dsimp [eb, ea]
        rw [hmod_eq]
        split_ifs <;> omega
      have hcarry : (if P ≤ a % P + m % P then 1 else 0) = 1 := by simp [hc]
      rw [hcarry] at hfib_rel
      constructor <;> omega
    · have hsumlt : a % P + m % P < P := by omega
      have hmod_eq : (a + m) % P = a % P + m % P := by
        rw [hmodsum, Nat.mod_eq_of_lt hsumlt]
      have hea_le_eb : ea ≤ eb := by
        dsimp [ea, eb]
        rw [hmod_eq]
        split_ifs <;> omega
      have hcarry : (if P ≤ a % P + m % P then 1 else 0) = 0 := by simp [hc]
      rw [hcarry] at hfib_rel
      constructor <;> omega

  have hW_eq : W h l a m =
      ((Finset.Ico a (a + m)).filter (fun x => ¬ E h l x)).card := by
    dsimp [W, cnt]
    rw [Finset.filter_congr_decidable (s := Finset.range m)
      (p := fun j => ¬ E h l (a + j))]
    refine Finset.card_nbij (fun j : ℕ => a + j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      dsimp only
      exact ⟨⟨by omega, by omega⟩, hj.2⟩
    · intro x hx y hy hxy
      dsimp at hxy
      omega
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx
      refine ⟨x - a, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        constructor
        · omega
        · have hxeq : a + (x - a) = x := by omega
          simpa [hxeq] using hx.2
      · change a + (x - a) = x
        omega

  let Bad : Finset ℕ := (Finset.range P).filter (fun r => ¬ S h l r)
  let Full : Finset ℕ := Finset.Ico a (a + m)
  let Fail : Finset ℕ := Full.filter (fun x => ¬ E h l x)
  have hFail_is_W : W h l a m = Fail.card := by
    dsimp [Fail, Full]
    exact hW_eq
  have hB_is_Bad : B h l = Bad.card := by
    dsimp [B, Bad, cnt, P]
    rw [Finset.filter_congr_decidable (s := Finset.range (2 ^ h))
      (p := fun n => ¬ S h l n)]
  have hmaps : Set.MapsTo (fun x : ℕ => x % P) ↑Fail ↑Bad := by
    intro x hx
    have hxFail : x ∈ Fail := hx
    dsimp [Fail, Full] at hxFail
    rw [Finset.mem_filter] at hxFail
    have hfail : ¬ E h l x := hxFail.2
    change x % P ∈ Bad
    dsimp [Bad]
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt x hP, ?_⟩
    intro hS
    let w := x / P
    have hrepr : x = (x % P) + w * P := by
      dsimp [w]
      calc
        x = x % P + P * (x / P) := (Nat.mod_add_div x P).symm
        _ = (x % P) + (x / P) * P := by rw [mul_comm]
    have hEx := hlift_good (x % P) w hS
    apply hfail
    rw [hrepr]
    exact hEx

  have hFail_sum := Finset.card_eq_sum_card_fiberwise hmaps
  let FullFiber : ℕ → Finset ℕ := fun r => Full.filter (fun x => x % P = r)
  let FailFiber : ℕ → Finset ℕ := fun r => Fail.filter (fun x => x % P = r)

  have hFailFiber_le : ∀ r, r ∈ Bad → FailFiber r ⊆ FullFiber r := by
    intro r hr
    intro x hx
    have hx' : x ∈ FailFiber r := hx
    dsimp [FailFiber, Fail, FullFiber, Full] at hx' ⊢
    simp only [Finset.mem_filter] at hx' ⊢
    exact ⟨hx'.1.1, hx'.2⟩

  have hFailFiber_lower : ∀ r, r ∈ Bad → (FullFiber r).card - 1 ≤ (FailFiber r).card := by
    intro r hr
    have hr' : r ∈ Bad := hr
    dsimp [Bad] at hr'
    rw [Finset.mem_filter, Finset.mem_range] at hr'
    have hr_range : r < P := hr'.1
    have hnotS : ¬ S h l r := hr'.2
    let GoodFiber : Finset ℕ := (FullFiber r).filter (fun x => E h l x)
    have hGood_one : GoodFiber.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      by_contra hxy
      have hx' : x ∈ GoodFiber := hx
      have hy' : y ∈ GoodFiber := hy
      simp only [GoodFiber, FullFiber, Full, Finset.mem_filter, Finset.mem_Ico] at hx' hy'
      have hxE : E h l x := hx'.2
      have hyE : E h l y := hy'.2
      have hxmod : x % P = r := hx'.1.2
      have hymod : y % P = r := hy'.1.2
      have hxrepr : x = r + (x / P) * P := by
        calc
          x = x % P + P * (x / P) := (Nat.mod_add_div x P).symm
          _ = r + (x / P) * P := by rw [hxmod, mul_comm]
      have hyrepr : y = r + (y / P) * P := by
        calc
          y = y % P + P * (y / P) := (Nat.mod_add_div y P).symm
          _ = r + (y / P) * P := by rw [hymod, mul_comm]
      have hwne : x / P ≠ y / P := by
        intro hw
        apply hxy
        rw [hxrepr, hyrepr, hw]
      have hEx : E h l (r + (x / P) * P) := by
        rw [← hxrepr]
        exact hxE
      have hEy : E h l (r + (y / P) * P) := by
        rw [← hyrepr]
        exact hyE
      exact hnotS (hbad_unique r (x / P) (y / P) hEx hEy hwne)
    have hpart := Finset.card_filter_add_card_filter_not
      (s := FullFiber r) (p := fun x => E h l x)
    have hnot_eq : (FullFiber r).filter (fun x => ¬ E h l x) = FailFiber r := by
      ext x
      simp only [FailFiber, Fail, FullFiber, Full, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hFull, hmod⟩, hnotE⟩
        exact ⟨⟨hFull, hnotE⟩, hmod⟩
      · rintro ⟨⟨hFull, hnotE⟩, hmod⟩
        exact ⟨⟨hFull, hmod⟩, hnotE⟩
    rw [hnot_eq] at hpart
    dsimp [GoodFiber] at hGood_one
    omega

  have hsum_upper :
      ∑ r ∈ Bad, (FailFiber r).card ≤ ∑ r ∈ Bad, (FullFiber r).card := by
    apply Finset.sum_le_sum
    intro r hr
    exact Finset.card_le_card (hFailFiber_le r hr)

  have hsum_lower :
      ∑ r ∈ Bad, ((FullFiber r).card - 1) ≤ ∑ r ∈ Bad, (FailFiber r).card := by
    apply Finset.sum_le_sum
    intro r hr
    exact hFailFiber_lower r hr

  have hFull_upper :
      ∑ r ∈ Bad, (FullFiber r).card ≤ ∑ r ∈ Bad, (d + 1) := by
    apply Finset.sum_le_sum
    intro r hr
    have hr' : r ∈ Bad := hr
    dsimp [Bad] at hr'
    rw [Finset.mem_filter, Finset.mem_range] at hr'
    exact (hfib_bounds r hr'.1).2

  have hFull_lower :
      ∑ r ∈ Bad, (d - 1) ≤ ∑ r ∈ Bad, ((FullFiber r).card - 1) := by
    apply Finset.sum_le_sum
    intro r hr
    have hr' : r ∈ Bad := hr
    dsimp [Bad] at hr'
    rw [Finset.mem_filter, Finset.mem_range] at hr'
    have hlb := (hfib_bounds r hr'.1).1
    dsimp [FullFiber, Full]
    omega

  have hW_upper : W h l a m ≤ Bad.card * (d + 1) := by
    rw [hFail_is_W]
    rw [hFail_sum]
    calc
      ∑ r ∈ Bad, (FailFiber r).card ≤ ∑ r ∈ Bad, (FullFiber r).card := hsum_upper
      _ ≤ ∑ r ∈ Bad, (d + 1) := hFull_upper
      _ = Bad.card * (d + 1) := by simp
  have hW_lower : Bad.card * (d - 1) ≤ W h l a m := by
    rw [hFail_is_W]
    rw [hFail_sum]
    calc
      Bad.card * (d - 1) = ∑ r ∈ Bad, (d - 1) := by simp
      _ ≤ ∑ r ∈ Bad, ((FullFiber r).card - 1) := hFull_lower
      _ ≤ ∑ r ∈ Bad, (FailFiber r).card := hsum_lower

  rw [hB_is_Bad]
  constructor
  · rw [mul_comm]
    simpa [P, d] using hW_lower
  · rw [mul_comm]
    simpa [P, d] using hW_upper
