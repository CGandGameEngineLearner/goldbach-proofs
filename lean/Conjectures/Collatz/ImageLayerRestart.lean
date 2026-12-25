import Mathlib

namespace Conjectures.Collatz.ImageLayerRestartAux

open scoped BigOperators

private def TT (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def VV (k x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) x (fun _ y => TT y) k

private def JJ (t x : ℕ) : ℕ :=
  ((Finset.range t).filter (fun i => VV i x % 2 = 1)).card

private def PP (t x : ℕ) : ℕ × ℕ :=
  (VV t x, JJ t x)

private def II (n b : ℕ) : Finset ℕ :=
  Finset.Ico b (b + 2 ^ n)

private def NN (t n b : ℕ) : ℝ :=
  (((II n b).image (PP t)).card : ℝ)

@[simp] private lemma VV_zero (x : ℕ) : VV 0 x = x := rfl

@[simp] private lemma VV_succ (k x : ℕ) : VV (k + 1) x = TT (VV k x) := rfl

private lemma VV_add (a b x : ℕ) : VV (a + b) x = VV b (VV a x) := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      rw [VV_succ, ih, VV_succ]

private lemma VV_add' (a b x : ℕ) : VV (a + b) x = VV a (VV b x) := by
  rw [Nat.add_comm, VV_add]

private lemma JJ_succ (t x : ℕ) :
    JJ (t + 1) x = JJ t x + if VV t x % 2 = 1 then 1 else 0 := by
  unfold JJ
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : VV t x % 2 = 1 <;> simp [h]

private lemma JJ_le (t x : ℕ) : JJ t x ≤ t := by
  unfold JJ
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range t)

private lemma JJ_add (a b x : ℕ) :
    JJ (a + b) x = JJ a x + JJ b (VV a x) := by
  induction b with
  | zero => simp [JJ]
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      rw [JJ_succ, ih]
      rw [JJ_succ]
      rw [VV_add]
      omega

private lemma TT_add_two_mul_even (A E : ℕ) (hA : A % 2 = 0) :
    TT (A + 2 * E) = A / 2 + E := by
  have hdecomp := Nat.div_add_mod A 2
  have hAeq : A = 2 * (A / 2) := by omega
  have hB : A + 2 * E = 2 * (A / 2 + E) := by omega
  unfold TT
  have hBmod : (A + 2 * E) % 2 = 0 := by rw [hB]; simp
  rw [if_pos hBmod, hB]
  exact Nat.mul_div_right _ (by norm_num : 0 < 2)

private lemma TT_add_two_mul_odd (A E : ℕ) (hA : A % 2 = 1) :
    TT (A + 2 * E) = (3 * A + 1) / 2 + 3 * E := by
  have hdecomp := Nat.div_add_mod A 2
  have hAeq : A = 2 * (A / 2) + 1 := by omega
  have hB : A + 2 * E = 2 * (A / 2 + E) + 1 := by omega
  unfold TT
  have hBmod : (A + 2 * E) % 2 ≠ 0 := by
    rw [hB]
    simp
  rw [if_neg hBmod]
  have hleft : 3 * (A + 2 * E) + 1 =
      2 * (3 * (A / 2) + 3 * E + 2) := by omega
  have hright : 3 * A + 1 = 2 * (3 * (A / 2) + 2) := by omega
  rw [hleft, hright]
  rw [Nat.mul_div_right _ (by norm_num : 0 < 2)]
  rw [Nat.mul_div_right _ (by norm_num : 0 < 2)]
  omega

private lemma VV_add_mul_two_pow (n j x d : ℕ) (hj : j ≤ n) :
    VV j (x + d * 2 ^ n) =
      VV j x + (d * 3 ^ JJ j x) * 2 ^ (n - j) := by
  induction j with
  | zero =>
      have hJ0 : JJ 0 x = 0 := by simp [JJ]
      simp [VV, hJ0]
  | succ j ih =>
      have hj' : j ≤ n := by omega
      have hjlt : j < n := by omega
      have hih := ih hj'
      let A := VV j x
      let s := JJ j x
      let E := (d * 3 ^ s) * 2 ^ (n - j - 1)
      have hpow : 2 ^ (n - j) = 2 * 2 ^ (n - j - 1) := by
        calc
          2 ^ (n - j) = 2 ^ ((n - j - 1) + 1) := by
            congr 1
            omega
          _ = 2 ^ (n - j - 1) * 2 := by rw [pow_succ]
          _ = 2 * 2 ^ (n - j - 1) := by rw [mul_comm]
      have hD : (d * 3 ^ s) * 2 ^ (n - j) = 2 * E := by
        dsimp [E]
        rw [hpow]
        ring
      have hshifted : VV j (x + d * 2 ^ n) = A + 2 * E := by
        rw [hih, hD]
      change TT (VV j (x + d * 2 ^ n)) = TT A + (d * 3 ^ JJ (j + 1) x) * 2 ^ (n - (j + 1))
      rw [hshifted]
      have hpow' : 2 ^ (n - (j + 1)) = 2 ^ (n - j - 1) := by
        congr 1
      by_cases hA : A % 2 = 0
      · have hJ : JJ (j + 1) x = s := by
          rw [JJ_succ]
          change s + (if A % 2 = 1 then 1 else 0) = s
          simp [hA]
        rw [TT_add_two_mul_even A E hA, hpow', hJ]
        have hTA : TT A = A / 2 := by
          unfold TT
          rw [if_pos hA]
        rw [hTA]
      · have hA1 : A % 2 = 1 := by
          have hlt : A % 2 < 2 := Nat.mod_lt A (by norm_num)
          omega
        have hJ : JJ (j + 1) x = s + 1 := by
          rw [JJ_succ]
          change s + (if A % 2 = 1 then 1 else 0) = s + 1
          simp [hA1]
        have hTA : TT A = (3 * A + 1) / 2 := by
          unfold TT
          have : A % 2 ≠ 0 := by omega
          rw [if_neg this]
        rw [TT_add_two_mul_odd A E hA1, hpow', hJ, hTA]
        dsimp [E]
        rw [pow_succ]
        ring

private lemma JJ_add_mul_two_pow (n x d : ℕ) :
    JJ n (x + d * 2 ^ n) = JJ n x := by
  unfold JJ
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hil : i < n := Finset.mem_range.mp hi
  have hform := VV_add_mul_two_pow n i x d (le_of_lt hil)
  have hDmod : (d * 3 ^ JJ i x) * 2 ^ (n - i) % 2 = 0 := by
    have hpos : 0 < n - i := by omega
    let m := n - i - 1
    have hm : n - i = m + 1 := by omega
    rw [Nat.mul_mod, hm, pow_succ]
    simp
  have hmod : (VV i (x + d * 2 ^ n)) % 2 = (VV i x) % 2 := by
    rw [hform, Nat.add_mod, hDmod, Nat.add_zero]
    exact Nat.mod_eq_of_lt (Nat.mod_lt (VV i x) (by norm_num : 0 < 2))
  rw [hmod]

private lemma VV_lt_three_pow (n v : ℕ) (hv : v < 2 ^ n) :
    VV n v < 3 ^ JJ n v := by
  have hmain : ∀ j ≤ n, VV j v < 2 ^ (n - j) * 3 ^ JJ j v := by
    intro j
    induction j with
    | zero =>
        intro _
        change VV 0 v < 2 ^ (n - 0) * 3 ^ JJ 0 v
        rw [VV_zero, Nat.sub_zero]
        have hJ0 : JJ 0 v = 0 := by simp [JJ]
        rw [hJ0, pow_zero, mul_one]
        exact hv
    | succ j ih =>
        intro hjs
        have hj : j ≤ n := by omega
        have hjlt : j < n := by omega
        have hold := ih hj
        let A := VV j v
        let s := JJ j v
        let M := 2 ^ (n - j - 1) * 3 ^ s
        have hpow : 2 ^ (n - j) = 2 * 2 ^ (n - j - 1) := by
          calc
            2 ^ (n - j) = 2 ^ ((n - j - 1) + 1) := by
              congr 1
              omega
            _ = 2 ^ (n - j - 1) * 2 := by rw [pow_succ]
            _ = 2 * 2 ^ (n - j - 1) := by rw [mul_comm]
        have hAlt : A < 2 * M := by
          rw [hpow] at hold
          simpa [A, s, M, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hold
        have hpow' : 2 ^ (n - (j + 1)) = 2 ^ (n - j - 1) := by
          congr 1
        by_cases hA : A % 2 = 0
        · have hAdecomp := Nat.div_add_mod A 2
          have hAeq : A = 2 * (A / 2) := by omega
          have hq : A / 2 < M := by omega
          have hJ : JJ (j + 1) v = s := by
            rw [JJ_succ]
            change s + (if A % 2 = 1 then 1 else 0) = s
            simp [hA]
          rw [VV_succ]
          change TT A < 2 ^ (n - (j + 1)) * 3 ^ JJ (j + 1) v
          have hTA : TT A = A / 2 := by
            unfold TT
            rw [if_pos hA]
          rw [hTA, hpow', hJ]
          dsimp [M] at hq
          simpa [M] using hq
        · have hA1 : A % 2 = 1 := by
            have hlt : A % 2 < 2 := Nat.mod_lt A (by norm_num)
            omega
          have hAdecomp := Nat.div_add_mod A 2
          have hAeq : A = 2 * (A / 2) + 1 := by omega
          have hq : A / 2 < M := by omega
          have hJ : JJ (j + 1) v = s + 1 := by
            rw [JJ_succ]
            change s + (if A % 2 = 1 then 1 else 0) = s + 1
            simp [hA1]
          rw [VV_succ]
          change TT A < 2 ^ (n - (j + 1)) * 3 ^ JJ (j + 1) v
          have hTA : TT A = (3 * A + 1) / 2 := by
            unfold TT
            have : A % 2 ≠ 0 := by omega
            rw [if_neg this]
          rw [hTA, hpow', hJ]
          have hTAexact : (3 * A + 1) / 2 = 3 * (A / 2) + 2 := by
            have heq : 3 * A + 1 = 2 * (3 * (A / 2) + 2) := by omega
            rw [heq, Nat.mul_div_right _ (by norm_num : 0 < 2)]
          rw [hTAexact, pow_succ]
          dsimp [M] at hq ⊢
          have hqle : A / 2 + 1 ≤ M := by omega
          nlinarith
  have := hmain n le_rfl
  simpa using this

private lemma VV_block (n u v : ℕ) :
    VV n (u * 2 ^ n + v) = u * 3 ^ JJ n v + VV n v := by
  have h := VV_add_mul_two_pow n n v u le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at h
  rw [Nat.add_comm (u * 2 ^ n) v, h, Nat.add_comm]

private lemma JJ_block (n u v : ℕ) :
    JJ n (u * 2 ^ n + v) = JJ n v := by
  rw [Nat.add_comm (u * 2 ^ n) v, JJ_add_mul_two_pow n v u]

private lemma exists_odd_mul_two_pow (d : ℕ) (hd : 0 < d) :
    ∃ k o : ℕ, o % 2 = 1 ∧ d = 2 ^ k * o := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      by_cases hodd : d % 2 = 1
      · exact ⟨0, d, by simpa using hodd, by simp⟩
      · have heven : d % 2 = 0 := by
          have hlt := Nat.mod_lt d (by norm_num : 0 < 2)
          omega
        have hdecomp := Nat.div_add_mod d 2
        have hd_eq : d = 2 * (d / 2) := by omega
        have hhalfpos : 0 < d / 2 := by omega
        have hhalflt : d / 2 < d := by omega
        obtain ⟨k, o, ho, hk⟩ := ih (d / 2) hhalflt hhalfpos
        refine ⟨k + 1, o, ho, ?_⟩
        calc
          d = 2 * (d / 2) := hd_eq
          _ = 2 * (2 ^ k * o) := by rw [hk]
          _ = 2 ^ (k + 1) * o := by rw [pow_succ]; ring

private lemma parity_ne_add_odd_mul_two_pow (x k o : ℕ) (ho : o % 2 = 1) :
    VV k x % 2 ≠ VV k (x + o * 2 ^ k) % 2 := by
  have hform := VV_add_mul_two_pow k k x o le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at hform
  have h3 : 3 ^ JJ k x % 2 = 1 := by
    induction JJ k x with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, Nat.mul_mod, ih]
  have hxodd : (o * 3 ^ JJ k x) % 2 = 1 := by
    rw [Nat.mul_mod, ho, h3]
  have hlt := Nat.mod_lt (VV k x) (by norm_num : 0 < 2)
  rw [hform, Nat.add_mod, hxodd]
  by_cases h : VV k x % 2 = 0
  · simp [h]
  · have h1 : VV k x % 2 = 1 := by omega
    simp [h1]

private lemma VV_parity_inj_on_I (n b x y : ℕ)
    (hx : x ∈ II n b) (hy : y ∈ II n b)
    (hpar : ∀ i < n, VV i x % 2 = VV i y % 2) : x = y := by
  by_contra hne
  have hxl := (Finset.mem_Ico.mp hx).1
  have hxr := (Finset.mem_Ico.mp hx).2
  have hyl := (Finset.mem_Ico.mp hy).1
  have hyr := (Finset.mem_Ico.mp hy).2
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · let d := y - x
    have hdpos : 0 < d := by omega
    have hdlt : d < 2 ^ n := by omega
    obtain ⟨k, o, ho, hkd⟩ := exists_odd_mul_two_pow d hdpos
    have hklt : k < n := by
      by_contra hkn
      have hnle : n ≤ k := by omega
      have hpowle : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hnle
      have ho_pos : 0 < o := by omega
      have hmul : 2 ^ k ≤ 2 ^ k * o := by
        exact Nat.le_mul_of_pos_right (2 ^ k) ho_pos
      omega
    have hyeq : y = x + o * 2 ^ k := by
      dsimp [d] at hkd
      rw [Nat.mul_comm] at hkd
      omega
    have hp := parity_ne_add_odd_mul_two_pow x k o ho
    have hp' := hpar k hklt
    rw [hyeq] at hp'
    exact hp hp'
  · let d := x - y
    have hdpos : 0 < d := by omega
    have hdlt : d < 2 ^ n := by omega
    obtain ⟨k, o, ho, hkd⟩ := exists_odd_mul_two_pow d hdpos
    have hklt : k < n := by
      by_contra hkn
      have hnle : n ≤ k := by omega
      have hpowle : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hnle
      have ho_pos : 0 < o := by omega
      have hmul : 2 ^ k ≤ 2 ^ k * o := Nat.le_mul_of_pos_right (2 ^ k) ho_pos
      omega
    have hxeq : x = y + o * 2 ^ k := by
      dsimp [d] at hkd
      rw [Nat.mul_comm] at hkd
      omega
    have hp := parity_ne_add_odd_mul_two_pow y k o ho
    have hp' := hpar k hklt
    rw [← hxeq] at hp
    exact hp hp'.symm

private lemma layer_card_le_choose (n b s : ℕ) :
    (((II n b).filter (fun x => JJ n x = s)).card) ≤ n.choose s := by
  let A : Finset ℕ := (II n b).filter (fun x => JJ n x = s)
  let φ : ℕ → Finset ℕ := fun x => (Finset.range n).filter (fun i => VV i x % 2 = 1)
  have hinj : Set.InjOn φ (↑A : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    exact VV_parity_inj_on_I n b x y (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 (by
      intro i hi
      have hi_range : i ∈ Finset.range n := Finset.mem_range.mpr hi
      have hiff : i ∈ φ x ↔ i ∈ φ y := by rw [hxy]
      have hx' : (VV i x % 2 = 1) ↔ i ∈ φ x := by simp [φ, hi_range]
      have hy' : (VV i y % 2 = 1) ↔ i ∈ φ y := by simp [φ, hi_range]
      have h1 : (VV i x % 2 = 1) ↔ (VV i y % 2 = 1) := by
        rw [hx', hy']
        exact hiff
      have hlx := Nat.mod_lt (VV i x) (by norm_num : 0 < 2)
      have hly := Nat.mod_lt (VV i y) (by norm_num : 0 < 2)
      omega)
  have hsub : A.image φ ⊆ (Finset.range n).powersetCard s := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hxA, rfl⟩
    have hJ : (φ x).card = s := (Finset.mem_filter.mp hxA).2
    exact (Finset.mem_powersetCard).mpr ⟨by
      intro i hi
      exact (Finset.mem_filter.mp hi).1, hJ⟩
  calc
    A.card = (A.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range n).powersetCard s).card := Finset.card_le_card hsub
    _ = n.choose s := by rw [Finset.card_powersetCard, Finset.card_range]

private lemma div_two_pow_mem_pair (n b x : ℕ) (hx : x ∈ II n b) :
    x / 2 ^ n = b / 2 ^ n ∨ x / 2 ^ n = b / 2 ^ n + 1 := by
  let d := 2 ^ n
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hbounds := Finset.mem_Ico.mp hx
  let q := b / d
  let r := b % d
  have hb : q * d + r = b := by
    dsimp [q, r, d]
    rw [mul_comm]
    exact Nat.div_add_mod b (2 ^ n)
  have hrlt : r < d := by
    dsimp [r, d]
    exact Nat.mod_lt _ (by positivity)
  have hq_le : q ≤ x / d := by
    apply (Nat.le_div_iff_mul_le hdpos).mpr
    omega
  have hx_upper : x ≤ (q + 1) * d + d - 1 := by
    have hqd : (q + 1) * d = q * d + d := by ring
    have hxlt : x < b + d := hbounds.2
    rw [hqd]
    omega
  have hle : x / d ≤ q + 1 := by
    exact (Nat.div_le_iff_le_mul hdpos).mpr hx_upper
  have hpair : q ≤ x / d ∧ x / d ≤ q + 1 := ⟨hq_le, hle⟩
  have hdisj : x / d = q ∨ x / d = q + 1 := by omega
  simpa [q, d] using hdisj

private lemma three_pow_le_two_ceil (s : ℕ) :
    3 ^ s ≤ 2 ^ (Nat.ceil ((s : ℝ) * Real.log 3 / Real.log 2)) := by
  let k : ℕ := Nat.ceil ((s : ℝ) * Real.log 3 / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : (s : ℝ) * Real.log 3 / Real.log 2 ≤ (k : ℝ) := by
    dsimp [k]
    exact Nat.le_ceil _
  have hmul : (s : ℝ) * Real.log 3 ≤ (k : ℝ) * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hceil hlog2.le
    have hcancel : ((s : ℝ) * Real.log 3 / Real.log 2) * Real.log 2 =
        (s : ℝ) * Real.log 3 := by
      field_simp [hlog2.ne']
    rwa [hcancel] at h
  have hExp := Real.exp_le_exp.mpr hmul
  have h3exp : Real.exp ((s : ℝ) * Real.log 3) = (3 : ℝ) ^ s := by
    rw [Real.exp_nat_mul]
    simp [Real.exp_log (by norm_num : 0 < (3 : ℝ))]
  have h2exp : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
    rw [Real.exp_nat_mul]
    simp [Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  have hreal : ((3 ^ s : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow]
    calc
      (3 : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log 3) := h3exp.symm
      _ ≤ Real.exp ((k : ℝ) * Real.log 2) := hExp
      _ = (2 : ℝ) ^ k := h2exp
  exact_mod_cast hreal

private lemma block_image_card_le (n r s b u : ℕ) (hs : s ≤ n)
    (H : ℕ → ℝ)
    (hH : ∀ s ≤ n, ∀ c : ℕ,
      NN r (Nat.ceil ((s : ℝ) * Real.log 3 / Real.log 2)) c ≤ H s)
    (X : Finset ℕ)
    (hX : ∀ x ∈ X, x ∈ II n b ∧ JJ n x = s ∧ x / 2 ^ n = u) :
    ((X.image (PP (n + r))).card : ℝ) ≤ H s := by
  let k : ℕ := Nat.ceil ((s : ℝ) * Real.log 3 / Real.log 2)
  let Y : Finset ℕ := X.image (VV n)
  have hYsub : Y ⊆ II k (u * 3 ^ s) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxX, rfl⟩
    obtain ⟨hxI, hJx, hxdiv⟩ := hX x hxX
    let v := x % 2 ^ n
    have hpowpos : 0 < 2 ^ n := by positivity
    have hvlt : v < 2 ^ n := Nat.mod_lt x hpowpos
    have hxdecomp : x = u * 2 ^ n + v := by
      have h := Nat.div_add_mod x (2 ^ n)
      rw [hxdiv] at h
      rw [mul_comm] at h
      exact h.symm
    have hJv : JJ n v = s := by
      have hb := JJ_block n u v
      rw [← hxdecomp] at hb
      omega
    have hVbound : VV n v < 3 ^ JJ n v := VV_lt_three_pow n v hvlt
    have hVx : VV n x = u * 3 ^ s + VV n v := by
      rw [hxdecomp, VV_block, hJv]
    unfold II
    rw [Finset.mem_Ico]
    constructor
    · rw [hVx]
      exact Nat.le_add_right _ _
    · rw [hVx]
      have h3le : 3 ^ s ≤ 2 ^ k := by
        dsimp [k]
        exact three_pow_le_two_ceil s
      rw [hJv] at hVbound
      omega
  let box : ℕ × ℕ → ℕ × ℕ := fun q => (q.1, s + q.2)
  have hbox : Function.Injective box := by
    intro a b hab
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    simp [box] at hab ⊢
    exact ⟨hab.1, by omega⟩
  have himg : X.image (PP (n + r)) = (Y.image (PP r)).image box := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨x, hxX, rfl⟩
      refine Finset.mem_image.mpr ⟨PP r (VV n x), ?_, ?_⟩
      · exact Finset.mem_image.mpr
          ⟨VV n x, Finset.mem_image.mpr ⟨x, hxX, rfl⟩, rfl⟩
      · have hJx := (hX x hxX).2.1
        simp [box, PP, VV_add, JJ_add, hJx]
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨y, hyY, rfl⟩
      rcases Finset.mem_image.mp hyY with ⟨x, hxX, rfl⟩
      refine Finset.mem_image.mpr ⟨x, hxX, ?_⟩
      have hJx := (hX x hxX).2.1
      simp [box, PP, VV_add, JJ_add, hJx]
  rw [himg, Finset.card_image_of_injective _ hbox]
  have hsubimg : Y.image (PP r) ⊆ (II k (u * 3 ^ s)).image (PP r) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨y, hYsub hy, rfl⟩
  have hnat : (Y.image (PP r)).card ≤ ((II k (u * 3 ^ s)).image (PP r)).card :=
    Finset.card_le_card hsubimg
  have hreal : ((Y.image (PP r)).card : ℝ) ≤
      ((((II k (u * 3 ^ s)).image (PP r)).card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hHk := hH s hs (u * 3 ^ s)
  exact hreal.trans (by simpa [k, NN] using hHk)

private lemma layer_image_card_le_two_mul (n r s b : ℕ) (hs : s ≤ n)
    (H : ℕ → ℝ)
    (hH : ∀ s ≤ n, ∀ c : ℕ,
      NN r (Nat.ceil ((s : ℝ) * Real.log 3 / Real.log 2)) c ≤ H s) :
    ((((II n b).filter (fun x => JJ n x = s)).image (PP (n + r))).card : ℝ) ≤
      2 * H s := by
  let X : Finset ℕ := (II n b).filter (fun x => JJ n x = s)
  let q : ℕ := b / 2 ^ n
  let X0 : Finset ℕ := X.filter (fun x => x / 2 ^ n = q)
  let X1 : Finset ℕ := X.filter (fun x => x / 2 ^ n = q + 1)
  have hXeq : X = X0 ∪ X1 := by
    ext x
    constructor
    · intro hx
      have hxI := (Finset.mem_filter.mp hx).1
      have hpair := div_two_pow_mem_pair n b x hxI
      rcases hpair with h | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx, h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx, h⟩))
    · intro hx
      rcases Finset.mem_union.mp hx with hx0 | hx1
      · exact (Finset.mem_filter.mp hx0).1
      · exact (Finset.mem_filter.mp hx1).1
  have hX0 : ∀ x ∈ X0, x ∈ II n b ∧ JJ n x = s ∧ x / 2 ^ n = q := by
    intro x hx
    have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
    have hq : x / 2 ^ n = q := (Finset.mem_filter.mp hx).2
    have hxXI := Finset.mem_filter.mp hxX
    exact ⟨hxXI.1, hxXI.2, hq⟩
  have hX1 : ∀ x ∈ X1, x ∈ II n b ∧ JJ n x = s ∧ x / 2 ^ n = q + 1 := by
    intro x hx
    have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
    have hq : x / 2 ^ n = q + 1 := (Finset.mem_filter.mp hx).2
    have hxXI := Finset.mem_filter.mp hxX
    exact ⟨hxXI.1, hxXI.2, hq⟩
  have h0 := block_image_card_le n r s b q hs H hH X0 hX0
  have h1 := block_image_card_le n r s b (q + 1) hs H hH X1 hX1
  have himg : X.image (PP (n + r)) =
      (X0.image (PP (n + r))) ∪ (X1.image (PP (n + r))) := by
    rw [hXeq, Finset.image_union]
  calc
    ((X.image (PP (n + r))).card : ℝ)
        = (((X0.image (PP (n + r))) ∪ (X1.image (PP (n + r)))).card : ℝ) := by
          rw [himg]
    _ ≤ (((X0.image (PP (n + r))).card : ℕ) : ℝ) +
          (((X1.image (PP (n + r))).card : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_union_le
            (X0.image (PP (n + r))) (X1.image (PP (n + r))))
    _ ≤ H s + H s := add_le_add h0 h1
    _ = 2 * H s := by ring

private theorem image_layer_restart_main :
    ∀ n r b : ℕ, ∀ H : ℕ → ℝ,
      (∀ s ≤ n, ∀ c : ℕ,
        NN r (Nat.ceil ((s : ℝ) * Real.log 3 / Real.log 2)) c ≤ H s) →
      NN (n + r) n b ≤
        ∑ s ∈ Finset.range (n + 1), min (n.choose s : ℝ) (2 * H s) := by
  intro n r b H hH
  let X : ℕ → Finset ℕ := fun s => (II n b).filter (fun x => JJ n x = s)
  have hIunion : II n b = (Finset.range (n + 1)).biUnion X := by
    ext x
    constructor
    · intro hx
      apply Finset.mem_biUnion.mpr
      refine ⟨JJ n x, Finset.mem_range.mpr ?_, ?_⟩
      · have hle := JJ_le n x
        omega
      · exact Finset.mem_filter.mpr ⟨hx, rfl⟩
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨s, hs, hxX⟩
      exact (Finset.mem_filter.mp hxX).1
  have himage_union :
      (II n b).image (PP (n + r)) =
        (Finset.range (n + 1)).biUnion
          (fun s => (X s).image (PP (n + r))) := by
    rw [hIunion]
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      rcases Finset.mem_biUnion.mp hx with ⟨s, hs, hxs⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨s, hs, ?_⟩
      exact Finset.mem_image.mpr ⟨x, hxs, rfl⟩
    · intro hz
      rcases Finset.mem_biUnion.mp hz with ⟨s, hs, hzs⟩
      rcases Finset.mem_image.mp hzs with ⟨x, hxs, rfl⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨s, hs, hxs⟩, rfl⟩
  have hbunion := Finset.card_biUnion_le
    (s := Finset.range (n + 1))
    (t := fun s => (X s).image (PP (n + r)))
  have hNle : NN (n + r) n b ≤
      ∑ s ∈ Finset.range (n + 1),
        (((X s).image (PP (n + r))).card : ℝ) := by
    dsimp [NN]
    rw [himage_union]
    exact_mod_cast hbunion
  have hlayer : ∀ s ∈ Finset.range (n + 1),
      (((X s).image (PP (n + r))).card : ℝ) ≤
        min (n.choose s : ℝ) (2 * H s) := by
    intro s hs
    have hsle : s ≤ n := by
      have := Finset.mem_range.mp hs
      omega
    have hcard_image : ((X s).image (PP (n + r))).card ≤ (X s).card :=
      Finset.card_image_le
    have hchoose := layer_card_le_choose n b s
    have h1 : (((X s).image (PP (n + r))).card : ℝ) ≤ (n.choose s : ℝ) := by
      exact_mod_cast hcard_image.trans hchoose
    have h2 : (((X s).image (PP (n + r))).card : ℝ) ≤ 2 * H s :=
      layer_image_card_le_two_mul n r s b hsle H hH
    exact le_min h1 h2
  exact hNle.trans (Finset.sum_le_sum hlayer)

end Conjectures.Collatz.ImageLayerRestartAux

open Conjectures.Collatz.ImageLayerRestartAux

theorem Conjectures.Collatz.ImageLayerRestart : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun t x => (V t x, J t x); let I : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n); let N : ℕ → ℕ → ℕ → ℝ := fun t n b => (((I n b).image (P t)).card : ℝ); ∀ n r b : ℕ, ∀ H : ℕ → ℝ, (∀ s ≤ n, ∀ c : ℕ, N r ⌈(s : ℝ) * Real.log 3 / Real.log 2⌉₊ c ≤ H s) → N (n + r) n b ≤ ∑ s ∈ Finset.range (n + 1), min (n.choose s : ℝ) (2 * H s))) := by
  classical
  exact Conjectures.Collatz.ImageLayerRestartAux.image_layer_restart_main
