import Mathlib

private def Tfn (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def Tnfn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => Tfn y) k
private def Bfn : List ℕ → ℕ := fun w =>
  (w.foldr (fun e (z : ℕ × ℕ) => (3 * z.1, z.1 + 2 ^ e * z.2)) (1, 0)).2
private def Validfn (y : ℕ) (w : List ℕ) : Prop :=
  (∀ e ∈ w, 0 < e) ∧ (2 ^ w.sum * y) % (3 ^ w.length) = Bfn w % (3 ^ w.length)

private lemma Tn_add (a b x : ℕ) : Tnfn (a + b) x = Tnfn b (Tnfn a x) := by
  induction b with
  | zero => simp [Tnfn]
  | succ b ih =>
    change Tfn (Tnfn (a + b) x) = Tfn (Tnfn b (Tnfn a x))
    rw [ih]

private lemma pow_two_mod_two {n : ℕ} (hn : 0 < n) : 2 ^ n % 2 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [pow_succ]
  omega

private lemma T_even (z : ℕ) : Tfn (2 * z) = z := by
  have h : (2 * z) % 2 = 0 := by omega
  simp [Tfn, h]

private lemma Tn_pow2 (k z : ℕ) : Tnfn k (2 ^ k * z) = z := by
  induction k generalizing z with
  | zero => simp [Tnfn]
  | succ k ih =>
    have heq : 2 ^ (k + 1) * z = 2 ^ k * (2 * z) := by ring
    change Tfn (Tnfn k (2 ^ (k + 1) * z)) = z
    rw [heq, ih (2 * z), T_even]

private lemma Tn_odd_mul (x e y : ℕ) (hx : x % 2 = 1) (he : 0 < e)
    (h : 3 * x + 1 = 2 ^ e * y) : Tnfn e x = y := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have h1 : Tfn x = 2 ^ d * y := by
    have hodd : x % 2 ≠ 0 := by omega
    simp only [Tfn, hodd, ↓reduceIte]
    have : 3 * x + 1 = 2 * (2 ^ d * y) := by
      rw [h, pow_succ']; ring
    omega
  have hadd : d + 1 = 1 + d := by omega
  rw [hadd, Tn_add]
  change Tnfn d (Tfn x) = y
  rw [h1]
  exact Tn_pow2 d y

private lemma foldr_fst (w : List ℕ) :
    (w.foldr (fun e (z : ℕ × ℕ) => (3 * z.1, z.1 + 2 ^ e * z.2)) (1, 0)).1 = 3 ^ w.length := by
  induction w with
  | nil => simp
  | cons e v ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ']
    rw [ih]

private lemma B_nil : Bfn [] = 0 := rfl

private lemma B_cons (e : ℕ) (v : List ℕ) :
    Bfn (e :: v) = 3 ^ v.length + 2 ^ e * Bfn v := by
  have h := foldr_fst v
  simp only [Bfn, List.foldr_cons]
  change (v.foldr (fun e (z : ℕ × ℕ) => (3 * z.1, z.1 + 2 ^ e * z.2)) (1, 0)).1 +
    (2 ^ e * (v.foldr (fun e (z : ℕ × ℕ) => (3 * z.1, z.1 + 2 ^ e * z.2)) (1, 0)).2) = _
  rw [h]

private lemma int_dvd_of_emod_eq {a b m : ℤ} (hm : 0 < m) (h : a % m = b % m) : m ∣ a - b := by
  have hsub : (a - b) % m = 0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  have hzero : (0 : ℤ) % m = 0 := Int.zero_emod m
  exact Int.modEq_zero_iff_dvd.mp (by rw [Int.ModEq, hsub, hzero])

private lemma valid_tail {y e : ℕ} {v : List ℕ} (h : Validfn y (e :: v)) : Validfn y v := by
  have hpos := h.1
  have hmod := h.2
  refine ⟨fun a ha => hpos a (List.mem_cons_of_mem e ha), ?_⟩
  simp only [List.sum_cons, List.length_cons, B_cons] at hmod ⊢
  have hm_pos : (0 : ℤ) < (3 : ℤ) ^ (v.length + 1) := by positivity
  have hmeq : ((2 ^ (e + v.sum) * y : ℕ) : ℤ) % (3 : ℤ) ^ (v.length + 1) =
      ((3 ^ v.length + 2 ^ e * Bfn v : ℕ) : ℤ) % (3 : ℤ) ^ (v.length + 1) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hmod
    simpa [Int.natCast_emod, Int.natCast_pow] using this
  have hsub : ((3 : ℤ) ^ (v.length + 1)) ∣
      ((2 ^ (e + v.sum) * y : ℕ) : ℤ) - ((3 ^ v.length + 2 ^ e * Bfn v : ℕ) : ℤ) :=
    int_dvd_of_emod_eq hm_pos hmeq
  have hpow_dvd : ((3 : ℤ) ^ v.length) ∣ ((3 : ℤ) ^ (v.length + 1)) := by
    rw [pow_succ]
    exact ⟨3, by ring⟩
  have hd1 : ((3 : ℤ) ^ v.length) ∣
      ((2 ^ (e + v.sum) * y : ℕ) : ℤ) - ((3 ^ v.length + 2 ^ e * Bfn v : ℕ) : ℤ) :=
    dvd_trans hpow_dvd hsub
  have h3dvd : ((3 : ℤ) ^ v.length) ∣ ((3 ^ v.length : ℕ) : ℤ) := by
    push_cast
    exact dvd_refl _
  have hd2 : ((3 : ℤ) ^ v.length) ∣
      ((2 ^ (e + v.sum) * y : ℕ) : ℤ) - ((2 ^ e * Bfn v : ℕ) : ℤ) := by
    have hcast : ((3 ^ v.length + 2 ^ e * Bfn v : ℕ) : ℤ) =
        ((3 ^ v.length : ℕ) : ℤ) + ((2 ^ e * Bfn v : ℕ) : ℤ) := by push_cast; ring
    rw [hcast] at hd1
    have hsum := dvd_add hd1 h3dvd
    have heq : ((2 ^ (e + v.sum) * y : ℕ) : ℤ) - (((3 ^ v.length : ℕ) : ℤ) + ((2 ^ e * Bfn v : ℕ) : ℤ)) +
        ((3 ^ v.length : ℕ) : ℤ) =
        ((2 ^ (e + v.sum) * y : ℕ) : ℤ) - ((2 ^ e * Bfn v : ℕ) : ℤ) := by ring
    rwa [heq] at hsum
  have hfac : ((2 ^ (e + v.sum) * y : ℕ) : ℤ) - ((2 ^ e * Bfn v : ℕ) : ℤ) =
      ((2 : ℤ) ^ e) * (((2 ^ v.sum * y : ℕ) : ℤ) - ((Bfn v : ℕ) : ℤ)) := by
    rw [pow_add]; push_cast; ring
  rw [hfac] at hd2
  have hcop : IsCoprime ((2 : ℤ) ^ e) ((3 : ℤ) ^ v.length) := by
    apply IsCoprime.pow
    decide
  have hd3 : ((3 : ℤ) ^ v.length) ∣ (((2 ^ v.sum * y : ℕ) : ℤ) - ((Bfn v : ℕ) : ℤ)) :=
    hcop.symm.dvd_of_dvd_mul_left hd2
  have hmod_int : ((2 ^ v.sum * y : ℕ) : ℤ) % (3 : ℤ) ^ v.length =
      ((Bfn v : ℕ) : ℤ) % (3 : ℤ) ^ v.length := by
    have h0 : (((2 ^ v.sum * y : ℕ) : ℤ) - ((Bfn v : ℕ) : ℤ)) % (3 : ℤ) ^ v.length = 0 :=
      Int.modEq_zero_iff_dvd.mpr hd3
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0
  have h1 : (((2 ^ v.sum * y) % 3 ^ v.length : ℕ) : ℤ) =
      ((Bfn v % 3 ^ v.length : ℕ) : ℤ) := by
    rw [Int.natCast_emod, Int.natCast_emod]
    exact hmod_int
  exact_mod_cast h1

private lemma valid_q {y : ℕ} (hy : 0 < y) {w : List ℕ} (hw : Validfn y w) :
    ∃ q : ℤ, q < 0 ∧ (Bfn w : ℤ) - (2 : ℤ) ^ w.sum * (y : ℤ) = (3 : ℤ) ^ w.length * q := by
  induction w generalizing y with
  | nil =>
    refine ⟨-(y : ℤ), by omega, ?_⟩
    simp [Bfn]
  | cons e v ih =>
    have hv : Validfn y v := valid_tail hw
    obtain ⟨qv, hqv_neg, hqv⟩ := ih hy hv
    have hpos := hw.1
    have hmod := hw.2
    have he : 0 < e := hpos e List.mem_cons_self
    have hdvd : ((3 : ℤ) ^ (v.length + 1)) ∣
        (Bfn (e :: v) : ℤ) - (2 : ℤ) ^ (e :: v).sum * (y : ℤ) := by
      simp only [List.sum_cons, List.length_cons] at hmod
      simp only [List.sum_cons, List.length_cons]
      have hm_pos : (0 : ℤ) < (3 : ℤ) ^ (v.length + 1) := by positivity
      have hmeq : ((2 ^ (e + v.sum) * y : ℕ) : ℤ) % (3 : ℤ) ^ (v.length + 1) =
          ((3 ^ v.length + 2 ^ e * Bfn v : ℕ) : ℤ) % (3 : ℤ) ^ (v.length + 1) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hmod
        simpa [Int.natCast_emod, Int.natCast_pow, B_cons] using this
      have hd := int_dvd_of_emod_eq hm_pos hmeq
      have hcast : ((3 ^ v.length + 2 ^ e * Bfn v : ℕ) : ℤ) =
          (3 : ℤ) ^ v.length + (2 : ℤ) ^ e * (Bfn v : ℤ) := by push_cast; ring
      have hcast2 : ((2 ^ (e + v.sum) * y : ℕ) : ℤ) =
          (2 : ℤ) ^ (e + v.sum) * (y : ℤ) := by push_cast; ring
      rw [hcast, hcast2] at hd
      have hneg : (Bfn (e :: v) : ℤ) - (2 : ℤ) ^ (e + v.sum) * (y : ℤ) =
          -(((2 : ℤ) ^ (e + v.sum) * (y : ℤ)) - ((3 : ℤ) ^ v.length + (2 : ℤ) ^ e * (Bfn v : ℤ))) := by
        rw [B_cons]; push_cast; ring
      rw [hneg]
      exact dvd_neg.mpr hd
    have hform : (Bfn (e :: v) : ℤ) - (2 : ℤ) ^ (e :: v).sum * (y : ℤ) =
        (3 : ℤ) ^ v.length * (1 + (2 : ℤ) ^ e * qv) := by
      have hpow : (2 : ℤ) ^ (e + v.sum) = (2 : ℤ) ^ e * (2 : ℤ) ^ v.sum := by
        rw [pow_add]
      have hB : (Bfn (e :: v) : ℤ) = (3 : ℤ) ^ v.length + (2 : ℤ) ^ e * (Bfn v : ℤ) := by
        rw [B_cons]; push_cast; ring
      simp only [List.sum_cons]
      rw [hB, hpow, mul_assoc]
      have h1 : (2 : ℤ) ^ v.sum * (y : ℤ) = (Bfn v : ℤ) - (3 : ℤ) ^ v.length * qv := by linarith
      rw [h1]
      ring
    rw [hform] at hdvd
    have hd3 : (3 : ℤ) ∣ (1 + (2 : ℤ) ^ e * qv) := by
      have hne : ((3 : ℤ) ^ v.length) ≠ 0 := by positivity
      rw [pow_succ] at hdvd
      exact (mul_dvd_mul_iff_left hne).mp hdvd
    obtain ⟨q', hq'⟩ := hd3
    have hq'_neg : q' < 0 := by
      have h2 : (2 : ℤ) ^ e ≥ 2 := by
        have : 2 ^ e ≥ 2 := by
          have he1 : e = 1 + (e - 1) := by omega
          conv_lhs => rw [he1]
          rw [pow_add, pow_one]
          have h1 : 1 ≤ 2 ^ (e - 1) := Nat.one_le_pow _ _ (by decide)
          exact Nat.mul_le_mul_left 2 h1
        exact_mod_cast this
      have hneg : 1 + (2 : ℤ) ^ e * qv < 0 := by nlinarith
      have h3 : (3 : ℤ) * q' = 1 + (2 : ℤ) ^ e * qv := by linarith
      nlinarith
    refine ⟨q', hq'_neg, ?_⟩
    rw [hform]
    simp only [List.length_cons]
    rw [pow_succ, hq']
    ring

private lemma decode_step {y e : ℕ} {v : List ℕ} {x : ℕ}
    (hv : Validfn y (e :: v)) (hx : 0 < x) (hodd : x % 2 = 1) (hyodd : y % 2 = 1)
    (heq : 3 ^ (e :: v).length * x + Bfn (e :: v) = 2 ^ (e :: v).sum * y) :
    0 < e ∧ Validfn y v ∧ 0 < (3 * x + 1) / 2 ^ e ∧ ((3 * x + 1) / 2 ^ e) % 2 = 1 ∧
      3 * x + 1 = 2 ^ e * ((3 * x + 1) / 2 ^ e) ∧ Tnfn e x = (3 * x + 1) / 2 ^ e ∧
      3 ^ v.length * ((3 * x + 1) / 2 ^ e) + Bfn v = 2 ^ v.sum * y := by
  have hpos := hv.1
  have he : 0 < e := hpos e List.mem_cons_self
  have hv' : Validfn y v := valid_tail hv
  simp only [List.length_cons, List.sum_cons, B_cons] at heq
  have heq2 : 3 ^ v.length * (3 * x + 1) + 2 ^ e * Bfn v = 2 ^ e * (2 ^ v.sum * y) := by
    have hpow : 2 ^ (e + v.sum) = 2 ^ e * 2 ^ v.sum := pow_add 2 e v.sum
    rw [pow_succ] at heq
    rw [hpow] at heq
    have hmul : 2 ^ e * 2 ^ v.sum * y = 2 ^ e * (2 ^ v.sum * y) := by ring
    rw [hmul] at heq
    linarith
  have hle : Bfn v ≤ 2 ^ v.sum * y := by
    have hpos2 : 0 < 3 ^ v.length * (3 * x + 1) := by positivity
    by_contra hlt
    push Not at hlt
    have hlt2 : 2 ^ e * (2 ^ v.sum * y) ≤ 2 ^ e * Bfn v := Nat.mul_le_mul_left _ hlt.le
    omega
  have h1 : 3 ^ v.length * (3 * x + 1) = 2 ^ e * (2 ^ v.sum * y - Bfn v) := by
    have hmul : 2 ^ e * (2 ^ v.sum * y) = 2 ^ e * Bfn v + 2 ^ e * (2 ^ v.sum * y - Bfn v) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hle]
    rw [hmul] at heq2
    omega
  have hdvd : 2 ^ e ∣ 3 * x + 1 := by
    have hcop : Nat.Coprime (2 ^ e) (3 ^ v.length) := by
      apply Nat.Coprime.pow; decide
    have hd : 2 ^ e ∣ 3 ^ v.length * (3 * x + 1) := by
      rw [h1]; exact dvd_mul_right _ _
    exact hcop.dvd_of_dvd_mul_left hd
  have hmul_eq : 3 * x + 1 = 2 ^ e * ((3 * x + 1) / 2 ^ e) := by
    have h2e : 2 ^ e * ((3 * x + 1) / 2 ^ e) = 3 * x + 1 := Nat.mul_div_cancel' hdvd
    omega
  have hx1_eq : 3 ^ v.length * ((3 * x + 1) / 2 ^ e) + Bfn v = 2 ^ v.sum * y := by
    have h2e : 0 < 2 ^ e := by positivity
    have hfac : 3 ^ v.length * (3 * x + 1) = 2 ^ e * (3 ^ v.length * ((3 * x + 1) / 2 ^ e)) := by
      conv_lhs => rw [hmul_eq]
      ring
    have heq3 : 2 ^ e * (3 ^ v.length * ((3 * x + 1) / 2 ^ e) + Bfn v) = 2 ^ e * (2 ^ v.sum * y) := by
      rw [Nat.mul_add, ← hfac]
      exact heq2
    exact Nat.eq_of_mul_eq_mul_left h2e heq3
  have hx1_pos : 0 < (3 * x + 1) / 2 ^ e := by
    have hposdiff : 0 < 2 ^ v.sum * y - Bfn v := by
      have hne : 2 ^ v.sum * y - Bfn v ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h1
        have hpos2 : 0 < 3 ^ v.length * (3 * x + 1) := by positivity
        omega
      exact Nat.pos_of_ne_zero hne
    have hsub : 2 ^ v.sum * y - Bfn v = 3 ^ v.length * ((3 * x + 1) / 2 ^ e) := by omega
    rw [hsub] at hposdiff
    exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hposdiff; omega)
  have hx1_odd : ((3 * x + 1) / 2 ^ e) % 2 = 1 := by
    cases v with
    | nil =>
      simp [Bfn] at hx1_eq
      rw [hx1_eq, hyodd]
    | cons e2 v' =>
      have hv2 : Validfn y (e2 :: v') := hv'
      have hpos2 : 0 < e2 := hv2.1 e2 List.mem_cons_self
      have hBodd : Bfn (e2 :: v') % 2 = 1 := by
        rw [B_cons]
        have h1 : 3 ^ v'.length % 2 = 1 := by rw [Nat.pow_mod]; simp
        have h2 : (2 ^ e2 * Bfn v') % 2 = 0 := by
          rw [Nat.mul_mod, pow_two_mod_two hpos2, Nat.zero_mul, Nat.zero_mod]
        omega
      have h3odd : 3 ^ (e2 :: v').length % 2 = 1 := by rw [Nat.pow_mod]; simp
      have hrhs : (2 ^ (e2 :: v').sum * y) % 2 = 0 := by
        simp only [List.sum_cons]
        rw [Nat.mul_mod, pow_two_mod_two (by omega : 0 < e2 + v'.sum), Nat.zero_mul, Nat.zero_mod]
      have hlhs : (3 ^ (e2 :: v').length * ((3 * x + 1) / 2 ^ e)) % 2 =
          ((3 * x + 1) / 2 ^ e) % 2 := by
        rw [Nat.mul_mod, h3odd, Nat.one_mul, Nat.mod_mod]
      have : (3 ^ (e2 :: v').length * ((3 * x + 1) / 2 ^ e) + Bfn (e2 :: v')) % 2 = 0 := by
        rw [hx1_eq, hrhs]
      omega
  have hTn : Tnfn e x = (3 * x + 1) / 2 ^ e :=
    Tn_odd_mul x e ((3 * x + 1) / 2 ^ e) hodd he hmul_eq
  exact ⟨he, hv', hx1_pos, hx1_odd, hmul_eq, hTn, hx1_eq⟩

theorem Conjectures.Collatz.GridDecodeWord : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let B : List ℕ → ℕ := fun w => (w.foldr (fun e (z : ℕ × ℕ) => (3 * z.1, z.1 + 2 ^ e * z.2)) (1, 0)).2; let Valid : ℕ → List ℕ → Prop := fun y w => (∀ e ∈ w, 0 < e) ∧ (2 ^ w.sum * y) % (3 ^ w.length) = B w % (3 ^ w.length); ∀ y : ℕ, 0 < y → y % 2 = 1 → ∀ w : List ℕ, Valid y w → ∃ x : ℕ, 0 < x ∧ x % 2 = 1 ∧ 3 ^ w.length * x + B w = 2 ^ w.sum * y ∧ Tn w.sum x = y ∧ ∀ u : List ℕ, Valid y u → u.sum = w.sum → 3 ^ u.length * x + B u = 2 ^ u.sum * y → u = w)) := by
  dsimp only
  intro y hy hyodd w hw
  obtain ⟨q, hq_neg, hq_eq⟩ := valid_q hy hw
  have hq_pos : 0 < (-q).toNat := by omega
  let x : ℕ := (-q).toNat
  have hq_cast : (q : ℤ) = -(x : ℤ) := by
    simp only [x]
    rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -q)]
    ring
  have hx_eq_int : (3 : ℤ) ^ w.length * (x : ℤ) + (Bfn w : ℤ) = (2 : ℤ) ^ w.sum * (y : ℤ) := by
    rw [hq_cast] at hq_eq
    linarith
  have hx_eq : 3 ^ w.length * x + Bfn w = 2 ^ w.sum * y := by
    exact_mod_cast hx_eq_int
  have hx_odd : x % 2 = 1 := by
    cases w with
    | nil =>
      simp [Bfn] at hx_eq
      rw [hx_eq, hyodd]
    | cons e v =>
      have hpos : 0 < e := hw.1 e List.mem_cons_self
      have hBodd : Bfn (e :: v) % 2 = 1 := by
        rw [B_cons]
        have h1 : 3 ^ v.length % 2 = 1 := by rw [Nat.pow_mod]; simp
        have h2 : (2 ^ e * Bfn v) % 2 = 0 := by
          rw [Nat.mul_mod, pow_two_mod_two hpos, Nat.zero_mul, Nat.zero_mod]
        omega
      have h3odd : 3 ^ (e :: v).length % 2 = 1 := by rw [Nat.pow_mod]; simp
      have hrhs : (2 ^ (e :: v).sum * y) % 2 = 0 := by
        simp only [List.sum_cons]
        rw [Nat.mul_mod, pow_two_mod_two (by omega : 0 < e + v.sum), Nat.zero_mul, Nat.zero_mod]
      have hlhs : (3 ^ (e :: v).length * x) % 2 = x % 2 := by
        rw [Nat.mul_mod, h3odd, Nat.one_mul]
        exact Nat.mod_mod_of_dvd _ (dvd_refl 2)
      have : (3 ^ (e :: v).length * x + Bfn (e :: v)) % 2 = 0 := by
        rw [hx_eq, hrhs]
      omega
  have hTn_all : ∀ w y x, Validfn y w → 0 < x → x % 2 = 1 → y % 2 = 1 →
      3 ^ w.length * x + Bfn w = 2 ^ w.sum * y → Tnfn w.sum x = y := by
    intro w
    induction w with
    | nil =>
      intro y x hw hx hxodd hyodd hxeq
      simp [Bfn, Tnfn] at hxeq ⊢
      exact hxeq
    | cons e v ih =>
      intro y x hw hx hxodd hyodd hxeq
      obtain ⟨he, hv, hx1_pos, hx1_odd, _, hTne, hx1_eq⟩ := decode_step hw hx hxodd hyodd hxeq
      have hrec : Tnfn (e :: v).sum x = Tnfn v.sum (Tnfn e x) := by
        simp only [List.sum_cons]
        exact Tn_add e v.sum x
      rw [hrec, hTne]
      exact ih y ((3 * x + 1) / 2 ^ e) hv hx1_pos hx1_odd hyodd hx1_eq
  have hTn : Tnfn w.sum x = y := hTn_all w y x hw hq_pos hx_odd hyodd hx_eq
  refine ⟨x, hq_pos, hx_odd, hx_eq, hTn, ?_⟩
  have huniq : ∀ w u y x, Validfn y w → Validfn y u → 0 < x → x % 2 = 1 → y % 2 = 1 →
      3 ^ w.length * x + Bfn w = 2 ^ w.sum * y →
      3 ^ u.length * x + Bfn u = 2 ^ u.sum * y →
      u.sum = w.sum → u = w := by
    intro w
    induction w with
    | nil =>
      intro u y x hw hu hx hxodd hyodd hweq hueq husum
      cases u with
      | nil => rfl
      | cons e v =>
        simp only [List.sum_nil, List.sum_cons] at husum
        have : 0 < e := hu.1 e List.mem_cons_self
        omega
    | cons e v ih =>
      intro u y x hw hu hx hxodd hyodd hweq hueq husum
      cases u with
      | nil =>
        simp only [List.sum_nil, List.sum_cons] at husum
        have : 0 < e := hw.1 e List.mem_cons_self
        omega
      | cons e' v' =>
        obtain ⟨he, hv, hx1_pos, hx1_odd, hmul1, _, hx1_eq⟩ := decode_step hw hx hxodd hyodd hweq
        obtain ⟨he', hv', hx1'_pos, hx1'_odd, hmul1', _, hx1'_eq⟩ := decode_step hu hx hxodd hyodd hueq
        have hee : e = e' := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h2e : 0 < 2 ^ e := by positivity
            have hk' : 2 ^ e' = 2 ^ e * 2 ^ (e' - e) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            have hmul : 2 ^ e * ((3 * x + 1) / 2 ^ e) =
                2 ^ e * (2 ^ (e' - e) * ((3 * x + 1) / 2 ^ e')) := by
              calc 2 ^ e * ((3 * x + 1) / 2 ^ e) = 3 * x + 1 := hmul1.symm
                _ = 2 ^ e' * ((3 * x + 1) / 2 ^ e') := hmul1'
                _ = (2 ^ e * 2 ^ (e' - e)) * ((3 * x + 1) / 2 ^ e') :=
                    congrArg (· * ((3 * x + 1) / 2 ^ e')) hk'
                _ = 2 ^ e * (2 ^ (e' - e) * ((3 * x + 1) / 2 ^ e')) := mul_assoc _ _ _
            have hkeq : (3 * x + 1) / 2 ^ e = 2 ^ (e' - e) * ((3 * x + 1) / 2 ^ e') :=
              Nat.eq_of_mul_eq_mul_left h2e hmul
            have hd1 : 2 ^ (e' - e) % 2 = 0 := pow_two_mod_two (by omega)
            have : ((3 * x + 1) / 2 ^ e) % 2 = 0 := by
              rw [hkeq, Nat.mul_mod, hd1, Nat.zero_mul, Nat.zero_mod]
            omega
          · have h2e' : 0 < 2 ^ e' := by positivity
            have hk' : 2 ^ e = 2 ^ e' * 2 ^ (e - e') := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            have hmul : 2 ^ e' * ((3 * x + 1) / 2 ^ e') =
                2 ^ e' * (2 ^ (e - e') * ((3 * x + 1) / 2 ^ e)) := by
              calc 2 ^ e' * ((3 * x + 1) / 2 ^ e') = 3 * x + 1 := hmul1'.symm
                _ = 2 ^ e * ((3 * x + 1) / 2 ^ e) := hmul1
                _ = (2 ^ e' * 2 ^ (e - e')) * ((3 * x + 1) / 2 ^ e) :=
                    congrArg (· * ((3 * x + 1) / 2 ^ e)) hk'
                _ = 2 ^ e' * (2 ^ (e - e') * ((3 * x + 1) / 2 ^ e)) := mul_assoc _ _ _
            have hkeq : (3 * x + 1) / 2 ^ e' = 2 ^ (e - e') * ((3 * x + 1) / 2 ^ e) :=
              Nat.eq_of_mul_eq_mul_left h2e' hmul
            have hd1 : 2 ^ (e - e') % 2 = 0 := pow_two_mod_two (by omega)
            have : ((3 * x + 1) / 2 ^ e') % 2 = 0 := by
              rw [hkeq, Nat.mul_mod, hd1, Nat.zero_mul, Nat.zero_mod]
            omega
        subst hee
        have hv_sum : v'.sum = v.sum := by
          simp only [List.sum_cons] at husum
          omega
        have hcons : e :: v' = e :: v := by
          congr 1
          exact ih v' y ((3 * x + 1) / 2 ^ e) hv hv' hx1_pos hx1_odd hyodd hx1_eq hx1'_eq hv_sum
        rw [hcons]
  intro u hu husum hueq
  exact huniq w u y x hw hu hq_pos hx_odd hyodd hx_eq hueq husum
