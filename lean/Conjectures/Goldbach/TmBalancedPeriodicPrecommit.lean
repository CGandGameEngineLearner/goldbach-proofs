import Mathlib

private def countB (x : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i t => t + (if x i then 1 else 0)) n

private lemma countB_eq_sum (x : ℕ → Bool) (n : ℕ) :
    countB x n = ∑ i ∈ Finset.range n, (if x i then 1 else 0) := by
  induction n with
  | zero => simp [countB]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change countB x n + (if x n then 1 else 0) = _
    rw [ih]

private lemma countB_mul_eq_sum (x : ℕ → Bool) (N m : ℕ) :
    countB x (N * m) = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range m, (if x (j * m + i) then 1 else 0) := by
  rw [countB_eq_sum]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma coprime_div_gcd (x y : ℕ) (hg : 0 < Nat.gcd x y) :
    Nat.Coprime (x / Nat.gcd x y) (y / Nat.gcd x y) := by
  rw [Nat.Coprime]
  have h1 : Nat.gcd (x / Nat.gcd x y) (y / Nat.gcd x y) * Nat.gcd x y = Nat.gcd x y := by
    rw [← Nat.gcd_mul_right, Nat.div_mul_cancel (Nat.gcd_dvd_left x y),
        Nat.div_mul_cancel (Nat.gcd_dvd_right x y)]
  exact Nat.eq_of_mul_eq_mul_right hg (by simpa using h1)

private lemma card_filter_mod_lt (a b c m' : ℕ) (ha : a ≤ b) (hb : 0 < b) (hcop : Nat.Coprime m' b) :
    ((Finset.range b).filter (fun s => (c + s * m') % b < a)).card = a := by
  have hinj : Set.InjOn (fun s => (c + s * m') % b) (Finset.range b : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_range, Set.mem_Iio] at hx hy
    have hmod : x * m' ≡ y * m' [MOD b] := by
      have : c + x * m' ≡ c + y * m' [MOD b] := hxy
      exact Nat.ModEq.add_left_cancel' c this
    have hmod' : x ≡ y [MOD b] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
    exact hmod'.eq_of_lt_of_lt hx hy
  have himg : (Finset.range b).image (fun s => (c + s * m') % b) = Finset.range b := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hb)
    · rw [Finset.card_image_of_injOn hinj]
  have h1 : ((Finset.range b).filter (fun s => (c + s * m') % b < a)).card =
      (((Finset.range b).image (fun s => (c + s * m') % b)).filter (fun v => v < a)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (by
      intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs ⊢
      exact hs.1))]
  rw [h1, himg]
  have : (Finset.range b).filter (fun v => v < a) = Finset.range a := by
    ext v; simp; omega
  rw [this, Finset.card_range]

private lemma sum_filter_blocks (f : ℕ → Bool) (q b : ℕ) (a : ℕ)
    (hblk : ∀ t, ∑ s ∈ Finset.range b, (if f (t * b + s) then 1 else 0) = a) :
    ∑ j ∈ Finset.range (q * b), (if f j then 1 else 0) = q * a := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, hblk q]
    ring

theorem Conjectures.Goldbach.TmBalancedPeriodicPrecommit : (by
  exact
    ∀ m r k : ℕ, 0 < r → r < m →
      let count := fun (x : ℕ → Bool) (n : ℕ) =>
        Nat.rec (motive := fun _ => ℕ) 0 (fun i t => t + (if x i then 1 else 0)) n
      let b := m / Nat.gcd m r
      (∃ (f : Fin k → Fin k) (s : Fin k) (out : Fin k → Bool),
        let y := fun i : ℕ => out (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) i)
        (∀ j : ℕ, count (fun i => y (j*m+i)) m = r) ∧
        (∀ (N : ℕ) (x : ℕ → Bool), b ∣ N → count x m = r →
          m * count (fun i => xor (y i) (x (Nat.mod i m))) (N*m) ≤ 2*r*(m-r)*N)) ↔
      (∃ d : ℕ, 0 < d ∧ d ≤ k ∧ b ∣ d / Nat.gcd m d)) := by
  intro m r k hr hrm count b
  have hcount : ∀ x n, count x n = countB x n := fun _ _ => rfl
  have hg_pos : 0 < Nat.gcd m r := Nat.gcd_pos_of_pos_right m hr
  have hg_dvd_m : Nat.gcd m r ∣ m := Nat.gcd_dvd_left m r
  have hg_dvd_r : Nat.gcd m r ∣ r := Nat.gcd_dvd_right m r
  let a := r / Nat.gcd m r
  have hm_eq : b * Nat.gcd m r = m := Nat.div_mul_cancel hg_dvd_m
  have hr_eq : a * Nat.gcd m r = r := Nat.div_mul_cancel hg_dvd_r
  have hb_pos : 0 < b := by
    by_contra h
    have hb0 : b = 0 := Nat.eq_zero_of_not_pos h
    rw [hb0, zero_mul] at hm_eq
    omega
  have hab : a < b := by
    by_contra h
    have h1 : b ≤ a := Nat.le_of_not_lt h
    have h2 : b * Nat.gcd m r ≤ a * Nat.gcd m r := Nat.mul_le_mul_right _ h1
    rw [hm_eq, hr_eq] at h2
    omega
  have hcop_ab : Nat.Coprime a b := (coprime_div_gcd m r hg_pos).symm
  constructor
  · rintro ⟨f, s, out, hblk, hdist⟩
    let st : ℕ → Fin k := fun i => Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) i
    let y : ℕ → Bool := fun i => out (st i)
    have hst_succ : ∀ i, st (i + 1) = f (st i) := fun _ => rfl
    have hst_add : ∀ i n, st (i + n) = (f^[n]) (st i) := by
      intro i n; induction n with
      | zero => rfl
      | succ n ih => rw [← add_assoc, hst_succ, ih, Function.iterate_succ_apply']
    have hpig : ∃ t₀ t₁ : Fin (k + 1), t₀ ≠ t₁ ∧ st t₀.val = st t₁.val := by
      apply Fintype.exists_ne_map_eq_of_card_lt
      simp
    rcases hpig with ⟨t₀, t₁, hne, hst_eq⟩
    have ⟨u, v, huv, huv_le, hst_uv⟩ : ∃ u v : ℕ, u < v ∧ v ≤ k ∧ st u = st v := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact ⟨t₀.val, t₁.val, h, by omega, hst_eq⟩
      · exact ⟨t₁.val, t₀.val, h, by omega, hst_eq.symm⟩
    let d := v - u
    have hd_pos : 0 < d := by omega
    have hd_le : d ≤ k := by omega
    refine ⟨d, hd_pos, hd_le, ?_⟩
    have hst_per : ∀ i, u ≤ i → st (i + d) = st i := by
      intro i hi
      calc st (i + d) = st (u + d + (i - u)) := by congr 1; omega
        _ = st (v + (i - u)) := by congr 1; omega
        _ = (f^[i - u]) (st v) := hst_add v (i - u)
        _ = (f^[i - u]) (st u) := by rw [hst_uv]
        _ = st (u + (i - u)) := (hst_add u (i - u)).symm
        _ = st i := by congr 1; omega
    have hy_per_d : ∀ i, u ≤ i → y (i + d) = y i := by
      intro i hi; simp [y, hst_per i hi]
    let p := d / Nat.gcd m d
    have hp_pos : 0 < p := Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_right m d)) (Nat.gcd_pos_of_pos_right m hd_pos)
    have hd_dvd_pm : d ∣ p * m := by
      have h1 : d = p * Nat.gcd m d := (Nat.div_mul_cancel (Nat.gcd_dvd_right m d)).symm
      have h2 : Nat.gcd m d ∣ m := Nat.gcd_dvd_left m d
      rw [h1]
      exact mul_dvd_mul_left p h2
    have hy_per_pm : ∀ i, u ≤ i → y (i + p * m) = y i := by
      rcases hd_dvd_pm with ⟨t, ht⟩
      intro i hi
      rw [ht]
      clear ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep : i + d * (t + 1) = (i + d * t) + d := by ring
        rw [hstep, hy_per_d _ (by omega), ih]
    let j₀ := u * b
    have hj₀_ge : u ≤ j₀ * m := by
      calc u = u * 1 * 1 := by ring
        _ ≤ u * b * m := Nat.mul_le_mul (Nat.mul_le_mul_left u hb_pos) (by omega)
    let c : Fin m → ℕ := fun i => ∑ j ∈ Finset.range p, (if y ((j₀ + j) * m + i.val) then 1 else 0)
    have hc_le : ∀ i : Fin m, c i ≤ p := by
      intro i
      calc c i ≤ ∑ j ∈ Finset.range p, 1 := Finset.sum_le_sum (fun j _ => by split_ifs <;> omega)
        _ = p := by simp
    have hc_sum : ∑ i : Fin m, c i = p * r := by
      have : ∑ i : Fin m, c i = ∑ j ∈ Finset.range p, ∑ i : Fin m, (if y ((j₀ + j) * m + i.val) then 1 else 0) :=
        Finset.sum_comm
      rw [this]
      have hinner : ∀ j ∈ Finset.range p, ∑ i : Fin m, (if y ((j₀ + j) * m + i.val) then 1 else 0) = r := by
        intro j _
        rw [Fin.sum_univ_eq_sum_range (fun i => if y ((j₀ + j) * m + i) then 1 else 0) m,
            ← countB_eq_sum]
        exact hblk (j₀ + j)
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hper_block : ∀ i : Fin m, ∀ t j : ℕ,
        y ((j₀ + t * p + j) * m + i.val) = y ((j₀ + j) * m + i.val) := by
      intro i t j
      induction t with
      | zero => simp
      | succ t ih =>
        have hidx : (j₀ + (t + 1) * p + j) * m + i.val = ((j₀ + t * p + j) * m + i.val) + p * m := by ring
        have hge : u ≤ (j₀ + t * p + j) * m + i.val := by
          have : j₀ * m ≤ (j₀ + t * p + j) * m := Nat.mul_le_mul_right m (by omega)
          omega
        rw [hidx, hy_per_pm _ hge, ih]
    let distp : Finset (Fin m) → ℕ := fun S =>
      ∑ i : Fin m, (if i ∈ S then p - c i else c i)
    have hdistp_le : ∀ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
        m * distp S ≤ 2 * r * (m - r) * p := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      let x : ℕ → Bool := fun i => if h : i < m then decide (⟨i, h⟩ ∈ S) else false
      have hx_cnt : count x m = r := by
        rw [hcount, countB_eq_sum, ← Fin.sum_univ_eq_sum_range (fun i => if x i then 1 else 0) m]
        have : ∑ i : Fin m, (if x i.val then 1 else 0) = S.card := by
          simp [x]
        rw [this, hS.2]
      have hbound : ∀ q : ℕ, q * b * m * distp S ≤ 2 * r * (m - r) * (j₀ + q * b * p) := by
        intro q
        have hdvdN : b ∣ j₀ + q * b * p := by
          exact ⟨u + q * p, by dsimp [j₀]; ring⟩
        have hd := hdist (j₀ + q * b * p) x hdvdN hx_cnt
        rw [hcount, countB_mul_eq_sum] at hd
        have hsplit : q * b * distp S ≤
            ∑ j ∈ Finset.range (j₀ + q * b * p),
              ∑ i ∈ Finset.range m, (if xor (y (j * m + i)) (x ((j * m + i) % m)) then 1 else 0) := by
          rw [Finset.sum_range_add]
          refine le_trans ?_ (Nat.le_add_left _ _)
          have hmod_x : ∀ j i (hi : i < m), x ((j * m + i) % m) = decide (⟨i, hi⟩ ∈ S) := by
            intro j i hi
            have : (j * m + i) % m = i := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
            simp [x, this, hi]
          have hchunk : ∀ t : ℕ,
              ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range m,
                (if xor (y ((j₀ + t * p + j) * m + i)) (x (((j₀ + t * p + j) * m + i) % m)) then 1 else 0)
                = distp S := by
            intro t
            calc ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range m,
                    (if xor (y ((j₀ + t * p + j) * m + i)) (x (((j₀ + t * p + j) * m + i) % m)) then 1 else 0)
                = ∑ j ∈ Finset.range p, ∑ i : Fin m,
                    (if xor (y ((j₀ + t * p + j) * m + i.val)) (decide (i ∈ S)) then 1 else 0) := by
                  apply Finset.sum_congr rfl; intro j _
                  rw [← Fin.sum_univ_eq_sum_range]
                  apply Finset.sum_congr rfl; intro i _
                  rw [hmod_x _ _ i.isLt]
              _ = ∑ i : Fin m, ∑ j ∈ Finset.range p,
                    (if xor (y ((j₀ + j) * m + i.val)) (decide (i ∈ S)) then 1 else 0) := by
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro i _
                  apply Finset.sum_congr rfl; intro j _
                  rw [hper_block i t j]
              _ = distp S := by
                  apply Finset.sum_congr rfl; intro i _
                  by_cases hi : i ∈ S
                  · simp only [hi, decide_true, Bool.xor_true, ite_true]
                    have hsum_add :
                        ∑ j ∈ Finset.range p, (if (!y ((j₀ + j) * m + i.val)) then 1 else 0) + c i = p := by
                      dsimp [c]
                      rw [← Finset.sum_add_distrib]
                      have : ∀ j, (if (!y ((j₀ + j) * m + i.val)) then 1 else 0) +
                          (if y ((j₀ + j) * m + i.val) then 1 else 0) = 1 := fun j => by
                        cases y ((j₀ + j) * m + i.val) <;> rfl
                      simp_rw [this]
                      simp
                    omega
                  · simp only [hi, decide_false, Bool.xor_false, ite_false]; rfl
          have hiter : ∀ M : ℕ,
              ∑ j ∈ Finset.range (M * p), ∑ i ∈ Finset.range m,
                (if xor (y ((j₀ + j) * m + i)) (x (((j₀ + j) * m + i) % m)) then 1 else 0)
                = M * distp S := by
            intro M; induction M with
            | zero => simp
            | succ M ih =>
              rw [Nat.succ_mul, Finset.sum_range_add, ih]
              have : ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range m,
                  (if xor (y ((j₀ + (M * p + j)) * m + i)) (x (((j₀ + (M * p + j)) * m + i) % m)) then 1 else 0)
                  = distp S := by
                convert hchunk M using 2; congr 2; ring
              rw [this]; ring
          have hadd := hiter (q * b)
          have heq_range :
              ∑ j ∈ Finset.range (q * b * p), ∑ i ∈ Finset.range m,
                (if xor (y ((j₀ + j) * m + i)) (x (((j₀ + j) * m + i) % m)) then 1 else 0)
                = q * b * distp S := by
            exact hadd
          calc q * b * distp S
              = ∑ j ∈ Finset.range (q * b * p), ∑ i ∈ Finset.range m,
                  (if xor (y ((j₀ + j) * m + i)) (x (((j₀ + j) * m + i) % m)) then 1 else 0) := heq_range.symm
            _ ≤ _ := le_of_eq (by ring_nf)
        calc q * b * m * distp S
            = m * (q * b * distp S) := by ring
          _ ≤ m * ∑ j ∈ Finset.range (j₀ + q * b * p),
                ∑ i ∈ Finset.range m, (if xor (y (j * m + i)) (x ((j * m + i) % m)) then 1 else 0) :=
              Nat.mul_le_mul_left m hsplit
          _ ≤ 2 * r * (m - r) * (j₀ + q * b * p) := hd
      by_contra hgt
      have hgt' : 2 * r * (m - r) * p + 1 ≤ m * distp S := by omega
      let q := 2 * r * (m - r) * j₀ + 1
      have hq := hbound q
      have h1 : q * b * (2 * r * (m - r) * p + 1) ≤ q * b * (m * distp S) :=
        Nat.mul_le_mul_left (q * b) hgt'
      have h1' : q * b * (2 * r * (m - r) * p + 1) ≤ 2 * r * (m - r) * (j₀ + q * b * p) := by
        calc q * b * (2 * r * (m - r) * p + 1)
            ≤ q * b * (m * distp S) := h1
          _ = q * b * m * distp S := by ring
          _ ≤ 2 * r * (m - r) * (j₀ + q * b * p) := hq
      have h2 : q * b ≤ 2 * r * (m - r) * j₀ := by linarith
      have h3 : q ≤ q * b := Nat.le_mul_of_pos_right q hb_pos
      omega
    -- Compute the sum of m * distp S over all r-subsets S of Fin m
    let P := Finset.powersetCard r (Finset.univ : Finset (Fin m))
    have hP_card : P.card = m.choose r := by
      simp [P, Finset.card_powersetCard]
    have hsum_in : ∀ i : Fin m, (P.filter (fun S => i ∈ S)).card = (m - 1).choose (r - 1) := by
      intro i
      have heq : (P.filter (fun S => i ∈ S)) =
          ((Finset.univ.erase i).powersetCard (r - 1)).image (insert i) := by
        ext S
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨hSc, hiS⟩
          refine ⟨S.erase i, ⟨?_, ?_⟩, Finset.insert_erase hiS⟩
          · intro x hx; simp [Finset.mem_erase.mp hx |>.1]
          · rw [Finset.card_erase_of_mem hiS, hSc]
        · rintro ⟨T, ⟨hTsub, hTc⟩, rfl⟩
          have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
          exact ⟨by rw [Finset.card_insert_of_notMem hiT, hTc]; omega, Finset.mem_insert_self i T⟩
      rw [heq, Finset.card_image_of_injOn]
      · simp [Finset.card_powersetCard, Finset.card_erase_of_mem]
      · intro T₁ hT₁ T₂ hT₂ h
        have hi₁ : i ∉ T₁ := fun hx => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₁).1 hx)).1 rfl
        have hi₂ : i ∉ T₂ := fun hx => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₂).1 hx)).1 rfl
        have := congrArg (fun S => S.erase i) h
        simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using this
    have hsum_out : ∀ i : Fin m, (P.filter (fun S => i ∉ S)).card = (m - 1).choose r := by
      intro i
      have heq : P.filter (fun S => i ∉ S) = (Finset.univ.erase i).powersetCard r := by
        ext S
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · rintro ⟨hSc, hiS⟩
          exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hx), Finset.mem_univ x⟩, hSc⟩
        · rintro ⟨hsub, hSc⟩
          exact ⟨hSc, fun hiS => (Finset.mem_erase.mp (hsub hiS)).1 rfl⟩
      rw [heq, Finset.card_powersetCard]
      simp [Finset.card_erase_of_mem]
    have hch1 : m * (m - 1).choose (r - 1) = r * m.choose r := by
      have hm1 : m = (m - 1) + 1 := by omega
      have hr1 : r = (r - 1) + 1 := by omega
      have h := Nat.add_one_mul_choose_eq (m - 1) (r - 1)
      rw [← hm1, ← hr1] at h
      linarith
    have hch2 : m * (m - 1).choose r = (m - r) * m.choose r := by
      have hm1 : m = (m - 1) + 1 := by omega
      have hmr1 : m - r = (m - 1 - r) + 1 := by omega
      have h := Nat.add_one_mul_choose_eq (m - 1) (m - 1 - r)
      rw [← hm1, ← hmr1] at h
      have hs1 : (m - 1).choose (m - 1 - r) = (m - 1).choose r :=
        Nat.choose_symm (by omega)
      have hs2 : m.choose (m - r) = m.choose r :=
        Nat.choose_symm (le_of_lt hrm)
      rw [hs1, hs2] at h
      linarith
    have hsum_distp : ∑ S ∈ P, m * distp S = ∑ S ∈ P, 2 * r * (m - r) * p := by
      rw [Finset.sum_const, hP_card, smul_eq_mul, ← Finset.mul_sum]
      have hswap : ∑ S ∈ P, distp S =
          ∑ i : Fin m, ((m - 1).choose (r - 1) * (p - c i) + (m - 1).choose r * c i) := by
        dsimp [distp]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
            hsum_in i, hsum_out i]
      rw [hswap, Finset.mul_sum]
      have hterm : ∀ i : Fin m,
          m * ((m - 1).choose (r - 1) * (p - c i) + (m - 1).choose r * c i) =
            m.choose r * (r * (p - c i) + (m - r) * c i) := by
        intro i
        rw [mul_add, ← mul_assoc, ← mul_assoc, hch1, hch2]; ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
      have hz : ∑ i : Fin m, (r * (p - c i) + (m - r) * c i : ℤ) = (2 * r * (m - r) * p : ℤ) := by
        have hc_sum_z : ∑ i : Fin m, (c i : ℤ) = (p : ℤ) * (r : ℤ) := by exact_mod_cast hc_sum
        calc ∑ i : Fin m, ((r : ℤ) * ((p : ℤ) - (c i : ℤ)) + ((m : ℤ) - (r : ℤ)) * (c i : ℤ))
            = ∑ i : Fin m, ((r : ℤ) * (p : ℤ) + ((m : ℤ) - 2 * (r : ℤ)) * (c i : ℤ)) := by
              apply Finset.sum_congr rfl; intro i _; ring
          _ = (m : ℤ) * ((r : ℤ) * (p : ℤ)) + ((m : ℤ) - 2 * (r : ℤ)) * (∑ i : Fin m, (c i : ℤ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, ← Finset.mul_sum]
          _ = (m : ℤ) * ((r : ℤ) * (p : ℤ)) + ((m : ℤ) - 2 * (r : ℤ)) * ((p : ℤ) * (r : ℤ)) := by
              rw [hc_sum_z]
          _ = 2 * (r : ℤ) * ((m : ℤ) - (r : ℤ)) * (p : ℤ) := by ring
      have hnat : ∑ i : Fin m, (r * (p - c i) + (m - r) * c i) = 2 * r * (m - r) * p := by
        have hcast : ((∑ i : Fin m, (r * (p - c i) + (m - r) * c i) : ℕ) : ℤ) =
            ((2 * r * (m - r) * p : ℕ) : ℤ) := by
          push_cast
          simp_rw [Nat.cast_sub (hc_le _), Nat.cast_sub (le_of_lt hrm)]
          exact hz
        exact_mod_cast hcast
      rw [hnat]
    have hall_eq : ∀ S ∈ P, m * distp S = 2 * r * (m - r) * p :=
      (Finset.sum_eq_sum_iff_of_le hdistp_le).mp hsum_distp
    -- Swap any two positions i₁ ≠ i₂ to deduce c i₁ = c i₂
    have hc_eq : ∀ i₁ i₂ : Fin m, c i₁ = c i₂ := by
      intro i₁ i₂
      by_cases h12 : i₁ = i₂
      · exact congrArg c h12
      · have hrem_card : ((Finset.univ.erase i₁).erase i₂).card = m - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ i₂⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i₁)]
          simp; omega
        have ⟨T, hTsub, hTc⟩ : ∃ T ⊆ (Finset.univ.erase i₁).erase i₂, T.card = r - 1 :=
          Finset.exists_subset_card_eq (by rw [hrem_card]; omega)
        have hi₁T : i₁ ∉ T := fun h =>
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hTsub h))).1 rfl
        have hi₂T : i₂ ∉ T := fun h =>
          (Finset.mem_erase.mp (hTsub h)).1 rfl
        let S₁ := insert i₁ T
        let S₂ := insert i₂ T
        have hS₁ : S₁ ∈ P := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hi₁T, hTc]; omega⟩
        have hS₂ : S₂ ∈ P := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hi₂T, hTc]; omega⟩
        have hd12 : distp S₁ = distp S₂ := by
          have := (hall_eq S₁ hS₁).trans (hall_eq S₂ hS₂).symm
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        have hd12_z : (distp S₁ : ℤ) = (distp S₂ : ℤ) := by exact_mod_cast hd12
        have hdiff : (distp S₁ : ℤ) - (distp S₂ : ℤ) = 2 * ((c i₂ : ℤ) - (c i₁ : ℤ)) := by
          dsimp [distp]
          push_cast
          rw [← Finset.sum_sub_distrib]
          have hzero : ∀ i ∈ (Finset.univ.erase i₁).erase i₂,
              ((if i ∈ S₁ then ((p - c i : ℕ) : ℤ) else (c i : ℤ)) -
               (if i ∈ S₂ then ((p - c i : ℕ) : ℤ) else (c i : ℤ))) = 0 := by
            intro i hi
            have hne₂ : i ≠ i₂ := (Finset.mem_erase.mp hi).1
            have hne₁ : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
            simp [S₁, S₂, hne₁, hne₂]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ i₂⟩),
              Finset.sum_eq_zero hzero, add_zero]
          simp [S₁, S₂, h12, Ne.symm h12, hi₁T, hi₂T, Nat.cast_sub (hc_le i₁), Nat.cast_sub (hc_le i₂)]
          ring
        omega
    let i₀ : Fin m := ⟨0, by omega⟩
    have hm_c0 : m * c i₀ = p * r := by
      calc m * c i₀ = ∑ _i : Fin m, c i₀ := by simp
        _ = ∑ i : Fin m, c i := Finset.sum_congr rfl (fun i _ => hc_eq i₀ i)
        _ = p * r := hc_sum
    have hb_c0 : b * c i₀ = p * a := by
      have : b * c i₀ * Nat.gcd m r = p * a * Nat.gcd m r := by
        calc b * c i₀ * Nat.gcd m r = (b * Nat.gcd m r) * c i₀ := by ring
          _ = m * c i₀ := by rw [hm_eq]
          _ = p * r := hm_c0
          _ = p * (a * Nat.gcd m r) := by rw [hr_eq]
          _ = p * a * Nat.gcd m r := by ring
      exact Nat.eq_of_mul_eq_mul_right hg_pos this
    have hb_dvd_pa : b ∣ p * a := ⟨c i₀, hb_c0.symm⟩
    exact hcop_ab.symm.dvd_of_dvd_mul_right hb_dvd_pa
  · rintro ⟨d, hd_pos, hd_le, hb_dvd_p⟩
    let gd := Nat.gcd m d
    have hgd_pos : 0 < gd := Nat.gcd_pos_of_pos_right m hd_pos
    have hgd_dvd_m : gd ∣ m := Nat.gcd_dvd_left m d
    have hgd_dvd_d : gd ∣ d := Nat.gcd_dvd_right m d
    let m' := m / gd
    have hm_gd : gd * m' = m := Nat.mul_div_cancel' hgd_dvd_m
    have hcop_m'p : Nat.Coprime m' (d / gd) := coprime_div_gcd m d hgd_pos
    have hcop_m'b : Nat.Coprime m' b := Nat.Coprime.coprime_dvd_right hb_dvd_p hcop_m'p
    have hgdb_dvd_d : gd * b ∣ d := by
      rcases hb_dvd_p with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      calc d = gd * (d / gd) := (Nat.mul_div_cancel' hgd_dvd_d).symm
        _ = gd * (b * q) := by rw [hq]
        _ = gd * b * q := by ring
    let f : Fin k → Fin k := fun u =>
      if h : u.val + 1 < d then ⟨u.val + 1, by omega⟩ else ⟨0, by omega⟩
    let s : Fin k := ⟨0, by omega⟩
    let w : ℕ → Bool := fun t => decide (((t % gd) * m' + t / gd) % b < a)
    let out : Fin k → Bool := fun u => w u.val
    have hst : ∀ i : ℕ, (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) i).val = i % d := by
      intro i; induction i with
      | zero => simp [s]
      | succ i ih =>
        change (f (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) i)).val = (i + 1) % d
        dsimp [f]
        split_ifs with h
        · change (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) i).val + 1 = (i + 1) % d
          rw [ih] at h ⊢
          have hadd : (i + 1) % d = (i % d + 1) % d := (Nat.mod_add_mod i d 1).symm
          rw [hadd, Nat.mod_eq_of_lt h]
        · change 0 = (i + 1) % d
          rw [ih] at h
          have hi : i % d + 1 = d := by have := Nat.mod_lt i hd_pos; omega
          have heq : i + 1 = d * (i / d) + d := by
            have := Nat.div_add_mod i d; omega
          rw [heq, Nat.mul_add_mod, Nat.mod_self]
    have hw_mod : ∀ t : ℕ, w (t % d) = w t := by
      intro t
      dsimp [w]
      have h1 : (t % d) % gd = t % gd := Nat.mod_mod_of_dvd t hgd_dvd_d
      have h2 : (t / gd) % b = ((t % d) / gd) % b := by
        have ht : t = d * (t / d) + t % d := (Nat.div_add_mod t d).symm
        have hdiv : t / gd = (d / gd) * (t / d) + (t % d) / gd := by
          conv_lhs => rw [ht]
          rw [show d * (t / d) = gd * ((d / gd) * (t / d)) by
                rw [← mul_assoc, Nat.mul_div_cancel' hgd_dvd_d],
              Nat.mul_add_div hgd_pos]
        rcases hb_dvd_p with ⟨q, hq⟩
        rw [hdiv, show (d / gd) * (t / d) + (t % d) / gd = (t % d) / gd + b * (q * (t / d)) by
              rw [show d / gd = b * q from hq]; ring,
            Nat.add_mul_mod_self_left]
      have hmod : (((t % d) % gd) * m' + (t % d) / gd) % b = ((t % gd) * m' + t / gd) % b := by
        rw [h1, Nat.add_mod, Nat.add_mod (t % gd * m') (t / gd) b, h2]
      simp [hmod]
    refine ⟨f, s, out, ?_, ?_⟩
    · intro j
      rw [hcount, countB_eq_sum]
      have hy_eq : ∀ i, out (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) (j * m + i)) =
          decide ((((i % gd) * m' + i / gd) + j * m') % b < a) := by
        intro i
        dsimp [out]
        rw [hst, hw_mod]
        dsimp [w]
        have hmod : (j * m + i) % gd = i % gd := by
          rw [← hm_gd]
          have : j * (gd * m') + i = i + gd * (j * m') := by ring
          rw [this, Nat.add_mul_mod_self_left]
        have hdiv : (j * m + i) / gd = j * m' + i / gd := by
          rw [← hm_gd]
          have : j * (gd * m') + i = gd * (j * m') + i := by ring
          rw [this, Nat.mul_add_div hgd_pos]
        rw [hmod, hdiv]
        congr 1; ring
      simp_rw [hy_eq]
      -- Bijection i ↦ (i % gd) * m' + i / gd on range m
      let φ : ℕ → ℕ := fun i => (i % gd) * m' + i / gd
      have hφ_lt : ∀ i ∈ Finset.range m, φ i < m := by
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 : i % gd < gd := Nat.mod_lt i hgd_pos
        have h2 : i / gd < m' := by
          rw [Nat.div_lt_iff_lt_mul hgd_pos]
          linarith
        dsimp [φ]
        nlinarith
      have hφ_inj : Set.InjOn φ (Finset.range m : Set ℕ) := by
        intro x hx y hy hxy
        simp only [Finset.coe_range, Set.mem_Iio] at hx hy
        have hx2 : x / gd < m' := (Nat.div_lt_iff_lt_mul hgd_pos).mpr (by linarith)
        have hy2 : y / gd < m' := (Nat.div_lt_iff_lt_mul hgd_pos).mpr (by linarith)
        have hm'_pos : 0 < m' := Nat.lt_of_le_of_lt (Nat.zero_le _) hx2
        have hdiv_eq : x % gd = y % gd := by
          have := congrArg (fun n => n / m') hxy
          dsimp [φ] at this
          rw [mul_comm (x % gd) m', mul_comm (y % gd) m',
              Nat.mul_add_div hm'_pos, Nat.mul_add_div hm'_pos,
              Nat.div_eq_of_lt hx2, Nat.div_eq_of_lt hy2] at this
          simpa using this
        have hmod_eq : x / gd = y / gd := by
          have := congrArg (fun n => n % m') hxy
          dsimp [φ] at this
          rw [mul_comm (x % gd) m', mul_comm (y % gd) m',
              Nat.mul_add_mod, Nat.mul_add_mod,
              Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2] at this
          exact this
        calc x = gd * (x / gd) + x % gd := (Nat.div_add_mod x gd).symm
          _ = gd * (y / gd) + y % gd := by rw [hmod_eq, hdiv_eq]
          _ = y := Nat.div_add_mod y gd
      have hφ_img : (Finset.range m).image φ = Finset.range m := by
        apply Finset.eq_of_subset_of_card_le
        · intro v hv
          rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (hφ_lt i hi)
        · rw [Finset.card_image_of_injOn hφ_inj]
      calc ∑ i ∈ Finset.range m, (if decide ((φ i + j * m') % b < a) then 1 else 0)
          = ∑ v ∈ (Finset.range m).image φ, (if decide ((v + j * m') % b < a) then 1 else 0) := by
            rw [Finset.sum_image (fun x hx y hy h => hφ_inj hx hy h)]
        _ = ∑ v ∈ Finset.range m, (if decide ((v + j * m') % b < a) then 1 else 0) := by rw [hφ_img]
        _ = ∑ v ∈ Finset.range (Nat.gcd m r * b), (if decide ((v + j * m') % b < a) then 1 else 0) := by
            rw [show Nat.gcd m r * b = m by rw [mul_comm, hm_eq]]
        _ = Nat.gcd m r * a := by
            apply sum_filter_blocks (fun v => decide ((v + j * m') % b < a))
            intro t
            have h1 : ∑ s ∈ Finset.range b, (if decide ((t * b + s + j * m') % b < a) then 1 else 0) =
                ((Finset.range b).filter (fun s => (j * m' + s * 1) % b < a)).card := by
              have hs : ∀ s ∈ Finset.range b,
                  (if decide ((t * b + s + j * m') % b < a) then 1 else 0) =
                    (if (j * m' + s * 1) % b < a then 1 else 0) := by
                intro s _
                have hmod : (t * b + s + j * m') % b = (j * m' + s * 1) % b := by
                  rw [show t * b + s + j * m' = (j * m' + s * 1) + b * t by ring,
                      Nat.add_mul_mod_self_left]
                simp [hmod]
              rw [Finset.sum_congr rfl hs]
              simp
            rw [h1]
            exact card_filter_mod_lt a b (j * m') 1 (le_of_lt hab) hb_pos (Nat.coprime_one_left b)
        _ = r := by rw [mul_comm, hr_eq]
    · intro N x hb_dvd_N hx_cnt
      rcases hb_dvd_N with ⟨q, hq⟩
      have hcol : ∀ i : ℕ,
          ∑ j ∈ Finset.range N, (if out (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) (j * m + i)) then 1 else 0) =
            q * a := by
        intro i
        have hy_eq : ∀ j, out (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) (j * m + i)) =
            decide ((((i % gd) * m' + i / gd) + j * m') % b < a) := by
          intro j
          dsimp [out]
          rw [hst, hw_mod]
          dsimp [w]
          have hmod : (j * m + i) % gd = i % gd := by
            rw [← hm_gd]
            have : j * (gd * m') + i = i + gd * (j * m') := by ring
            rw [this, Nat.add_mul_mod_self_left]
          have hdiv : (j * m + i) / gd = j * m' + i / gd := by
            rw [← hm_gd]
            have : j * (gd * m') + i = gd * (j * m') + i := by ring
            rw [this, Nat.mul_add_div hgd_pos]
          rw [hmod, hdiv]
          congr 1; ring
        simp_rw [hy_eq]
        rw [hq, mul_comm b q]
        apply sum_filter_blocks (fun j => decide ((((i % gd) * m' + i / gd) + j * m') % b < a))
        intro t
        have h1 : ∑ s ∈ Finset.range b,
            (if decide ((((i % gd) * m' + i / gd) + (t * b + s) * m') % b < a) then 1 else 0) =
            ((Finset.range b).filter (fun s => (((i % gd) * m' + i / gd) + s * m') % b < a)).card := by
          have hs : ∀ s ∈ Finset.range b,
              (if decide ((((i % gd) * m' + i / gd) + (t * b + s) * m') % b < a) then 1 else 0) =
                (if (((i % gd) * m' + i / gd) + s * m') % b < a then 1 else 0) := by
            intro s _
            have hmod : (((i % gd) * m' + i / gd) + (t * b + s) * m') % b =
                (((i % gd) * m' + i / gd) + s * m') % b := by
              rw [show ((i % gd) * m' + i / gd) + (t * b + s) * m' =
                    (((i % gd) * m' + i / gd) + s * m') + b * (t * m') by ring,
                  Nat.add_mul_mod_self_left]
            simp [hmod]
          rw [Finset.sum_congr rfl hs]
          simp
        rw [h1]
        exact card_filter_mod_lt a b ((i % gd) * m' + i / gd) m' (le_of_lt hab) hb_pos hcop_m'b
      have hcol_m : ∀ i : ℕ,
          m * ∑ j ∈ Finset.range N, (if out (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) (j * m + i)) then 1 else 0) =
            N * r := by
        intro i
        rw [hcol i, hq]
        calc m * (q * a) = q * (m * a) := by ring
          _ = q * ((b * Nat.gcd m r) * a) := by rw [hm_eq]
          _ = (b * q) * (a * Nat.gcd m r) := by ring
          _ = (b * q) * r := by rw [hr_eq]
      rw [hcount, countB_mul_eq_sum]
      apply le_of_eq
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range m,
          m * ∑ j ∈ Finset.range N,
              (if xor (out (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) (j * m + i)))
                      (x ((j * m + i) % m)) then 1 else 0) =
            (if x i then N * (m - r) else N * r) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hmod_x : ∀ j, (j * m + i) % m = i := fun j => by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
        simp_rw [hmod_x]
        by_cases hxi : x i = true
        · simp only [hxi, Bool.xor_true, ite_true]
          have hcomp :
              ∑ j ∈ Finset.range N,
                (if !out (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) (j * m + i)) then 1 else 0) +
              ∑ j ∈ Finset.range N,
                (if out (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) (j * m + i)) then 1 else 0) = N := by
            rw [← Finset.sum_add_distrib]
            have : ∀ j, (if !out (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) (j * m + i)) then 1 else 0) +
                (if out (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) (j * m + i)) then 1 else 0) = 1 :=
              fun j => by cases out (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) (j * m + i)) <;> rfl
            simp_rw [this]
            simp
          have := congrArg (m * ·) hcomp
          rw [mul_add, hcol_m i] at this
          zify [le_of_lt hrm] at this ⊢
          linarith
        · have hxf : x i = false := by cases hx : x i <;> simp_all
          simp only [hxf, Bool.xor_false]
          exact hcol_m i
      have hterm' : ∀ i ∈ Finset.range m,
          m * ∑ j ∈ Finset.range N,
              (if xor (out (Nat.rec (motive := fun _ => Fin k) s (fun _ u => f u) (j * m + i)))
                      (x (Nat.mod (j * m + i) m)) then 1 else 0) =
            (if x i then N * (m - r) else N * r) := fun i hi => hterm i hi
      rw [Finset.sum_congr rfl hterm']
      have hx_sum : ∑ i ∈ Finset.range m, (if x i then 1 else 0) = r := by
        rw [← countB_eq_sum]; exact hx_cnt
      have hx_comp : ∑ i ∈ Finset.range m, (if x i then 0 else 1) = m - r := by
        have hsum : ∑ i ∈ Finset.range m, (if x i then 1 else 0) +
            ∑ i ∈ Finset.range m, (if x i then 0 else 1) = m := by
          rw [← Finset.sum_add_distrib]
          have : ∀ i, (if x i then 1 else 0) + (if x i then 0 else 1) = 1 :=
            fun i => by cases x i <;> rfl
          simp [this]
        omega
      calc ∑ i ∈ Finset.range m, (if x i then N * (m - r) else N * r)
          = ∑ i ∈ Finset.range m, ((if x i then 1 else 0) * (N * (m - r)) +
                                   (if x i then 0 else 1) * (N * r)) := by
            apply Finset.sum_congr rfl; intro i _; cases x i <;> simp
        _ = (∑ i ∈ Finset.range m, (if x i then 1 else 0)) * (N * (m - r)) +
            (∑ i ∈ Finset.range m, (if x i then 0 else 1)) * (N * r) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = r * (N * (m - r)) + (m - r) * (N * r) := by rw [hx_sum, hx_comp]
        _ = 2 * r * (m - r) * N := by ring
