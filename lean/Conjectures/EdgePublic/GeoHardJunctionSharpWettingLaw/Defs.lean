import Mathlib

/-!
  Core definitions, symmetries, deletion, and tail-patching lemmas for
  `Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw` (clean-room formalization
  following the paper in EDGE-Public `spherical-energy-and-magnetic-vortices/V08`).
-/

namespace GeoHardJunction

open Filter Topology

noncomputable def hVal : ℝ := Real.sqrt 3 / 4

noncomputable def gap (x : ℤ → ℝ) (i : ℤ) : ℝ := x (i + 1) - x i

noncomputable def edgeR (x u : ℤ → ℝ) (i : ℤ) : ℝ :=
  (3 : ℝ) / 8 * (gap x i - 1) + (u i ^ 2 + u (i + 1) ^ 2) / 2

def Hard (x u : ℤ → ℝ) : Prop :=
  (∀ i, 0 ≤ gap x i) ∧ (∃ M : ℝ, ∀ i, |u i| ≤ M) ∧
    ∀ i j, i ≠ j → 1 ≤ (x i - x j) ^ 2 + ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ j * u j) ^ 2

def Tail (x u : ℤ → ℝ) (a b c d : ℝ) : Prop :=
  Summable (fun n : ℕ => (gap x (-(n : ℤ) - 1) - a) ^ 2 + (u (-(n : ℤ) - 1) - b) ^ 2) ∧
    Summable (fun n : ℕ => (gap x (n : ℤ) - c) ^ 2 + (u (n : ℤ) - d) ^ 2)

def Price (x u : ℤ → ℝ) (e : ℝ) : Prop :=
  Hard x u ∧
    Tendsto (fun p : ℕ × ℕ => ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) (p.2 : ℤ), edgeR x u i)
      (atTop : Filter (ℕ × ℕ)) (nhds e)

def ds : Set ℝ := {e : ℝ | ∃ x u, Price x u e ∧ Tail x u (1 / 2) hVal 1 0}

noncomputable def sigma : ℝ := sInf ds

def Odd (x u : ℤ → ℝ) (e : ℝ) : Prop :=
  Price x u e ∧ Tail x u (1 / 2) hVal (1 / 2) (-hVal)

def oddPrices : Set ℝ := {e : ℝ | ∃ x u, Odd x u e}

def Pure (x u : ℤ → ℝ) : Prop :=
  ∃ K : ℕ, ∀ i : ℤ,
    (i < -(K : ℤ) → gap x i = 1 / 2 ∧ u i = hVal) ∧
      ((K : ℤ) < i → gap x i = 1 / 2 ∧ u i = -hVal)

noncomputable def δ₀ : ℝ := 1 / 20

def cap (u : ℤ → ℝ) : Prop := ∀ i, |u i| ≤ 614 / 1000

def run (u : ℤ → ℝ) (i : ℤ) (n : ℕ) : Prop := ∀ k : ℕ, k ≤ n → |u (i + k)| ≤ δ₀

noncomputable def rr (a : ℝ) : ℝ := Real.sqrt (1 - a ^ 2)

def wing (x u : ℤ → ℝ) : Set ℝ :=
  {e : ℝ | ∃ z v, Price z v e ∧ cap v ∧
    (∃ r : ℝ, |r| = hVal ∧ Tail z v (1 / 2) r 1 0) ∧
    (∀ i : ℤ, i ≤ 0 → z i = x i ∧ v i = u i) ∧
    ∀ i : ℕ, |v i| ≤ δ₀}

def opt (x u : ℤ → ℝ) : Prop :=
  Price x u sigma ∧ Tail x u (1 / 2) hVal 1 0 ∧ cap u ∧ ∀ i : ℕ, |u (i : ℤ)| ≤ δ₀

def mid (u : ℤ → ℝ) (m : ℕ) : Prop := ∀ j : ℕ, j ≤ m → |u (j : ℤ)| ≤ δ₀

def mark (a : ℝ) : Set ℝ := {b : ℝ | a ≤ b ∧ ∃ x u, opt x u ∧ u 0 = b}

def costs (a : ℝ) (m : ℕ) (final : Bool) : Set ℝ :=
  {e : ℝ | ∃ x u, Odd x u e ∧ cap u ∧ mid u m ∧ a ≤ u 0 ∧ u (m : ℤ) ≤ -a ∧
    (final = true → Pure x u)}

noncomputable def qPow (i : ℕ) : ℝ := (3 : ℝ) ^ (-(i : ℤ))

/-! ### Elementary identities on `hVal`, `rr`, and `(-1)^i` -/

lemma hVal_pos : 0 < hVal := by unfold hVal; positivity

lemma hVal_sq : hVal ^ 2 = 3 / 16 := by
  unfold hVal; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma hVal_le : hVal ≤ 434 / 1000 := by
  unfold hVal
  have : Real.sqrt 3 ≤ 1736 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

lemma hVal_ge : 433 / 1000 ≤ hVal := by
  unfold hVal
  have : (1732 : ℝ) / 1000 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  linarith

lemma two_hVal_sq : (2 * hVal) ^ 2 = 3 / 4 := by
  nlinarith [hVal_sq]

lemma rr_nonneg (a : ℝ) : 0 ≤ rr a := Real.sqrt_nonneg _

lemma rr_sq {a : ℝ} (ha : |a| ≤ 1) : rr a ^ 2 = 1 - a ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_abs a, abs_nonneg a])

lemma rr_neg (a : ℝ) : rr (-a) = rr a := by simp [rr]

lemma rr_abs (a : ℝ) : rr |a| = rr a := by simp [rr, sq_abs]

lemma rr_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : rr b ≤ rr a := by
  apply Real.sqrt_le_sqrt; nlinarith

lemma rr_two_hVal : rr (2 * hVal) = 1 / 2 := by
  unfold rr
  rw [two_hVal_sq]
  have : (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

lemma rr_zero : rr 0 = 1 := by simp [rr]

lemma zpow_neg_one_sq (i : ℤ) : ((-1 : ℝ) ^ i) ^ 2 = 1 := by
  have : ((-1 : ℝ) ^ i) ^ (2 : ℕ) = (-1 : ℝ) ^ (i * (2 : ℤ)) := by
    rw [← zpow_natCast ((-1 : ℝ) ^ i) 2, ← zpow_mul]; norm_cast
  rw [this, mul_comm, zpow_mul]; norm_num

lemma zpow_neg_one_succ (i : ℤ) : (-1 : ℝ) ^ (i + 1) = -(-1 : ℝ) ^ i := by
  rw [zpow_add_one₀ (by norm_num)]; ring

lemma zpow_neg_one_sub (i j : ℤ) : (-1 : ℝ) ^ (i - j) = (-1 : ℝ) ^ i * (-1 : ℝ) ^ j := by
  rw [zpow_sub₀ (by norm_num)]
  have hj : (-1 : ℝ) ^ j ≠ 0 := zpow_ne_zero j (by norm_num)
  have hjs : ((-1 : ℝ) ^ j) ^ 2 = 1 := zpow_neg_one_sq j
  field_simp [hj]
  exact hjs.symm

lemma zpow_neg_one_neg (i : ℤ) : (-1 : ℝ) ^ (-i) = (-1 : ℝ) ^ i := by
  rw [zpow_neg]
  have hi : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by simpa [sq] using zpow_neg_one_sq i
  exact inv_eq_of_mul_eq_one_right hi

lemma hard_adj {x u : ℤ → ℝ} (hh : Hard x u) (i : ℤ) :
    1 ≤ gap x i ^ 2 + (u i + u (i + 1)) ^ 2 := by
  have h1 := hh.2.2 i (i + 1) (by omega)
  have hgap : (x i - x (i + 1)) ^ 2 = gap x i ^ 2 := by unfold gap; ring
  have hu : ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ (i + 1) * u (i + 1)) ^ 2 =
      (u i + u (i + 1)) ^ 2 := by
    rw [zpow_neg_one_succ]
    have hs := zpow_neg_one_sq i
    calc ((-1 : ℝ) ^ i * u i - -(-1 : ℝ) ^ i * u (i + 1)) ^ 2
        = ((-1 : ℝ) ^ i) ^ 2 * (u i + u (i + 1)) ^ 2 := by ring
      _ = (u i + u (i + 1)) ^ 2 := by rw [hs, one_mul]
  linarith

lemma hard_skip {x u : ℤ → ℝ} (hh : Hard x u) (i : ℤ) :
    1 ≤ (gap x i + gap x (i + 1)) ^ 2 + (u i - u (i + 2)) ^ 2 := by
  have h1 := hh.2.2 i (i + 2) (by omega)
  have hgap : (x i - x (i + 2)) ^ 2 = (gap x i + gap x (i + 1)) ^ 2 := by unfold gap; ring
  have h2 : (-1 : ℝ) ^ (i + 2) = (-1 : ℝ) ^ i := by
    rw [show i + 2 = (i + 1) + 1 by ring, zpow_neg_one_succ, zpow_neg_one_succ, neg_neg]
  have hu : ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ (i + 2) * u (i + 2)) ^ 2 =
      (u i - u (i + 2)) ^ 2 := by
    rw [h2]
    have hs := zpow_neg_one_sq i
    calc ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ i * u (i + 2)) ^ 2
        = ((-1 : ℝ) ^ i) ^ 2 * (u i - u (i + 2)) ^ 2 := by ring
      _ = (u i - u (i + 2)) ^ 2 := by rw [hs, one_mul]
  linarith

lemma hard_gap_ge_rr {x u : ℤ → ℝ} (hh : Hard x u) (i : ℤ) :
    rr (u i + u (i + 1)) ≤ gap x i := by
  have h1 := hard_adj hh i
  have hg := hh.1 i
  rw [rr, ← Real.sqrt_sq hg]
  apply Real.sqrt_le_sqrt
  linarith

lemma hard_skip_ge_rr {x u : ℤ → ℝ} (hh : Hard x u) (i : ℤ) :
    rr (u i - u (i + 2)) ≤ gap x i + gap x (i + 1) := by
  have h1 := hard_skip hh i
  have hg : 0 ≤ gap x i + gap x (i + 1) := add_nonneg (hh.1 i) (hh.1 (i + 1))
  rw [rr, ← Real.sqrt_sq hg]
  apply Real.sqrt_le_sqrt
  linarith

lemma hard_mono {x u : ℤ → ℝ} (hh : Hard x u) {i j : ℤ} (hij : i ≤ j) : x i ≤ x j := by
  have : ∀ k : ℕ, x i ≤ x (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hg := hh.1 (i + k)
      unfold gap at hg
      have : i + ((k + 1 : ℕ) : ℤ) = i + (k : ℤ) + 1 := by omega
      rw [this]; linarith
  have hk := this (j - i).toNat
  have heq : i + ((j - i).toNat : ℤ) = j := by omega
  rwa [heq] at hk

lemma sum_Ico_int_succ_top {f : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a (b + 1), f k = (∑ k ∈ Finset.Ico a b, f k) + f b := by
  have h : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp)]
  ring

lemma sum_Ico_int_consecutive {f : ℤ → ℝ} {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ k ∈ Finset.Ico a b, f k) + (∑ k ∈ Finset.Ico b c, f k) = ∑ k ∈ Finset.Ico a c, f k := by
  rw [← Finset.sum_union]
  · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  · rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Ico] at hk1 hk2; omega

lemma hard_sum_gap {x : ℤ → ℝ} {i j : ℤ} (hij : i ≤ j) :
    ∑ k ∈ Finset.Ico i j, gap x k = x j - x i := by
  have : ∀ n : ℕ, ∑ k ∈ Finset.Ico i (i + n), gap x k = x (i + n) - x i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : i + ((n + 1 : ℕ) : ℤ) = (i + n) + 1 := by omega
      rw [h1, sum_Ico_int_succ_top (by omega), ih]
      unfold gap; ring
  have hk := this (j - i).toNat
  have heq : i + ((j - i).toNat : ℤ) = j := by omega
  rwa [heq] at hk

lemma edgeR_pure_double (x u : ℤ → ℝ) (i : ℤ) (hg : gap x i = 1 / 2)
    (hu1 : |u i| = hVal) (hu2 : |u (i + 1)| = hVal) : edgeR x u i = 0 := by
  unfold edgeR
  have h1 : u i ^ 2 = 3 / 16 := by rw [← sq_abs, hu1, hVal_sq]
  have h2 : u (i + 1) ^ 2 = 3 / 16 := by rw [← sq_abs, hu2, hVal_sq]
  rw [hg, h1, h2]; norm_num

lemma edgeR_pure_single (x u : ℤ → ℝ) (i : ℤ) (hg : gap x i = 1)
    (hu1 : u i = 0) (hu2 : u (i + 1) = 0) : edgeR x u i = 0 := by
  unfold edgeR; rw [hg, hu1, hu2]; norm_num

/-! ### Symmetries -/

lemma hard_neg_u {x u : ℤ → ℝ} (hh : Hard x u) : Hard x (fun i => -u i) := by
  refine ⟨hh.1, ?_, fun i j hij => ?_⟩
  · obtain ⟨M, hM⟩ := hh.2.1; exact ⟨M, fun i => by simpa using hM i⟩
  · have h := hh.2.2 i j hij
    have he : ((-1 : ℝ) ^ i * -u i - (-1 : ℝ) ^ j * -u j) ^ 2 =
        ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ j * u j) ^ 2 := by ring
    linarith

lemma hard_hshift {x u : ℤ → ℝ} (hh : Hard x u) (c : ℝ) : Hard (fun i => x i + c) u := by
  refine ⟨fun i => by have := hh.1 i; unfold gap at *; linarith, hh.2.1, fun i j hij => ?_⟩
  have h := hh.2.2 i j hij
  have he : (x i + c - (x j + c)) ^ 2 = (x i - x j) ^ 2 := by ring
  linarith

lemma hard_ishift {x u : ℤ → ℝ} (hh : Hard x u) (k : ℤ) :
    Hard (fun i => x (i + k)) (fun i => u (i + k)) := by
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_⟩
  · have := hh.1 (i + k); unfold gap at *; simpa [add_assoc, add_comm, add_left_comm] using this
  · obtain ⟨M, hM⟩ := hh.2.1; exact ⟨M, fun i => hM (i + k)⟩
  · have h := hh.2.2 (i + k) (j + k) (by omega)
    have hpow : ∀ t : ℤ, (-1 : ℝ) ^ (t + k) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ t := by
      intro t; rw [zpow_add₀ (by norm_num)]; ring
    have he : ((-1 : ℝ) ^ i * u (i + k) - (-1 : ℝ) ^ j * u (j + k)) ^ 2 =
        ((-1 : ℝ) ^ (i + k) * u (i + k) - (-1 : ℝ) ^ (j + k) * u (j + k)) ^ 2 := by
      rw [hpow i, hpow j]
      have hs := zpow_neg_one_sq k
      calc ((-1 : ℝ) ^ i * u (i + k) - (-1 : ℝ) ^ j * u (j + k)) ^ 2
          = ((-1 : ℝ) ^ k) ^ 2 *
              ((-1 : ℝ) ^ i * u (i + k) - (-1 : ℝ) ^ j * u (j + k)) ^ 2 := by rw [hs, one_mul]
        _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ i * u (i + k) -
              (-1 : ℝ) ^ k * (-1 : ℝ) ^ j * u (j + k)) ^ 2 := by ring
    linarith

lemma hard_rev {x u : ℤ → ℝ} (hh : Hard x u) (k : ℤ) :
    Hard (fun i => -x (k - i)) (fun i => u (k - i)) := by
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_⟩
  · have := hh.1 (k - (i + 1))
    unfold gap at *
    have he : k - (i + 1) + 1 = k - i := by omega
    rw [he] at this; linarith
  · obtain ⟨M, hM⟩ := hh.2.1; exact ⟨M, fun i => hM (k - i)⟩
  · have h := hh.2.2 (k - i) (k - j) (by omega)
    have he1 : (-x (k - i) - -x (k - j)) ^ 2 = (x (k - i) - x (k - j)) ^ 2 := by ring
    have he2 : ((-1 : ℝ) ^ i * u (k - i) - (-1 : ℝ) ^ j * u (k - j)) ^ 2 =
        ((-1 : ℝ) ^ (k - i) * u (k - i) - (-1 : ℝ) ^ (k - j) * u (k - j)) ^ 2 := by
      rw [zpow_neg_one_sub k i, zpow_neg_one_sub k j]
      have hs := zpow_neg_one_sq k
      calc ((-1 : ℝ) ^ i * u (k - i) - (-1 : ℝ) ^ j * u (k - j)) ^ 2
          = ((-1 : ℝ) ^ k) ^ 2 *
              ((-1 : ℝ) ^ i * u (k - i) - (-1 : ℝ) ^ j * u (k - j)) ^ 2 := by rw [hs, one_mul]
        _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ i * u (k - i) -
              (-1 : ℝ) ^ k * (-1 : ℝ) ^ j * u (k - j)) ^ 2 := by ring
    linarith

lemma edgeR_neg_u (x u : ℤ → ℝ) (i : ℤ) : edgeR x (fun j => -u j) i = edgeR x u i := by
  unfold edgeR; ring

lemma edgeR_hshift (x u : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    edgeR (fun j => x j + c) u i = edgeR x u i := by
  unfold edgeR gap; ring

lemma edgeR_ishift (x u : ℤ → ℝ) (k i : ℤ) :
    edgeR (fun j => x (j + k)) (fun j => u (j + k)) i = edgeR x u (i + k) := by
  dsimp only [edgeR, gap]
  have : i + 1 + k = i + k + 1 := by omega
  rw [this]

lemma edgeR_rev (x u : ℤ → ℝ) (k i : ℤ) :
    edgeR (fun j => -x (k - j)) (fun j => u (k - j)) i = edgeR x u (k - i - 1) := by
  dsimp only [edgeR, gap]
  have h1 : k - (i + 1) = k - i - 1 := by omega
  have h2 : k - i - 1 + 1 = k - i := by omega
  rw [h1, h2]; ring

lemma price_neg_u {x u : ℤ → ℝ} {e : ℝ} (hp : Price x u e) : Price x (fun i => -u i) e := by
  refine ⟨hard_neg_u hp.1, ?_⟩
  simpa only [edgeR_neg_u] using hp.2

lemma price_hshift {x u : ℤ → ℝ} {e : ℝ} (hp : Price x u e) (c : ℝ) :
    Price (fun i => x i + c) u e := by
  refine ⟨hard_hshift hp.1 c, ?_⟩
  simpa only [edgeR_hshift] using hp.2

lemma price_ishift {x u : ℤ → ℝ} {e : ℝ} (hp : Price x u e) (k : ℤ) :
    Price (fun i => x (i + k)) (fun i => u (i + k)) e := by
  refine ⟨hard_ishift hp.1 k, ?_⟩
  have hsum : ∀ p : ℕ × ℕ,
      ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) (p.2 : ℤ),
        edgeR (fun j => x (j + k)) (fun j => u (j + k)) i =
      ∑ i ∈ Finset.Ico (-(p.1 : ℤ) + k) ((p.2 : ℤ) + k), edgeR x u i := by
    intro p
    simp_rw [edgeR_ishift]
    refine Finset.sum_bij (fun i _ => i + k) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
    · intro a _ b _ hab; omega
    · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨b - k, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro i _; rfl
  simp_rw [hsum]
  have hf : Tendsto (fun p : ℕ × ℕ => (((p.1 : ℤ) - k).toNat, ((p.2 : ℤ) + k).toNat))
      atTop atTop := by
    rw [tendsto_atTop]
    rintro ⟨a, b⟩
    refine Filter.eventually_atTop.mpr ⟨(a + k.natAbs, b + k.natAbs), fun p hp => ?_⟩
    constructor <;> dsimp only <;> have h1 := hp.1 <;> have h2 := hp.2 <;> omega
  refine (hp.2.comp hf).congr' ?_
  filter_upwards [eventually_ge_atTop (k.natAbs, k.natAbs)] with p hp
  have h1 : (p.1 : ℤ) ≥ k := by have := hp.1; omega
  have h2 : (p.2 : ℤ) ≥ -k := by have := hp.2; omega
  dsimp only [Function.comp_def]
  congr 1
  ext i
  simp only [Finset.mem_Ico]
  omega

lemma price_rev {x u : ℤ → ℝ} {e : ℝ} (hp : Price x u e) (k : ℤ) :
    Price (fun i => -x (k - i)) (fun i => u (k - i)) e := by
  refine ⟨hard_rev hp.1 k, ?_⟩
  have hsum : ∀ p : ℕ × ℕ,
      ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) (p.2 : ℤ),
        edgeR (fun j => -x (k - j)) (fun j => u (k - j)) i =
      ∑ i ∈ Finset.Ico (k - (p.2 : ℤ)) (k + (p.1 : ℤ)), edgeR x u i := by
    intro p
    simp_rw [edgeR_rev]
    refine Finset.sum_bij (fun i _ => k - i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
    · intro a _ b _ hab; omega
    · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨k - b - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro i _; rfl
  simp_rw [hsum]
  have hf : Tendsto (fun p : ℕ × ℕ => (((p.2 : ℤ) - k).toNat, ((p.1 : ℤ) + k).toNat))
      atTop atTop := by
    rw [tendsto_atTop]
    rintro ⟨a, b⟩
    refine Filter.eventually_atTop.mpr ⟨(b + k.natAbs, a + k.natAbs), fun p hp => ?_⟩
    constructor <;> dsimp only <;> have h1 := hp.1 <;> have h2 := hp.2 <;> omega
  refine (hp.2.comp hf).congr' ?_
  filter_upwards [eventually_ge_atTop (k.natAbs, k.natAbs)] with p hp
  have h1 : (p.2 : ℤ) ≥ k := by have := hp.2; omega
  have h2 : (p.1 : ℤ) ≥ -k := by have := hp.1; omega
  dsimp only [Function.comp_def]
  congr 1
  ext i
  simp only [Finset.mem_Ico]
  omega

lemma tail_neg_u {x u : ℤ → ℝ} {a b c d : ℝ} (ht : Tail x u a b c d) :
    Tail x (fun i => -u i) a (-b) c (-d) := by
  refine ⟨?_, ?_⟩
  · simpa only [show ∀ n : ℕ, (-u (-(n : ℤ) - 1) - -b) ^ 2 = (u (-(n : ℤ) - 1) - b) ^ 2 by
      intro n; ring] using ht.1
  · simpa only [show ∀ n : ℕ, (-u (n : ℤ) - -d) ^ 2 = (u (n : ℤ) - d) ^ 2 by
      intro n; ring] using ht.2

lemma tail_ishift {x u : ℤ → ℝ} {a b c d : ℝ} (ht : Tail x u a b c d) (k : ℤ) :
    Tail (fun i => x (i + k)) (fun i => u (i + k)) a b c d := by
  constructor
  · rw [← summable_nat_add_iff k.natAbs]
    let f : ℕ → ℕ := fun n => ((n : ℤ) + (k.natAbs : ℤ) - k).toNat
    have hf : Function.Injective f := by intro i j hij; dsimp [f] at hij; omega
    refine (ht.1.comp_injective hf).congr ?_
    intro n
    dsimp only [Function.comp_def, f, gap]
    have h1 : -((((n : ℤ) + (k.natAbs : ℤ) - k).toNat : ℤ)) - 1 =
        -((n + k.natAbs : ℕ) : ℤ) - 1 + k := by omega
    have h2 : -((n + k.natAbs : ℕ) : ℤ) - 1 + 1 + k =
        -((n + k.natAbs : ℕ) : ℤ) - 1 + k + 1 := by omega
    rw [h1, h2]
  · rw [← summable_nat_add_iff k.natAbs]
    let f : ℕ → ℕ := fun n => ((n : ℤ) + (k.natAbs : ℤ) + k).toNat
    have hf : Function.Injective f := by intro i j hij; dsimp [f] at hij; omega
    refine (ht.2.comp_injective hf).congr ?_
    intro n
    have h1 : (((n : ℤ) + (k.natAbs : ℤ) + k).toNat : ℤ) = ((n + k.natAbs : ℕ) : ℤ) + k := by omega
    have h2 : ((n + k.natAbs : ℕ) : ℤ) + 1 + k = ((n + k.natAbs : ℕ) : ℤ) + k + 1 := by omega
    dsimp only [Function.comp_def, f, gap]
    rw [h1, h2]

lemma tail_rev {x u : ℤ → ℝ} {a b c d : ℝ} (ht : Tail x u a b c d) (k : ℤ) :
    Tail (fun i => -x (k - i)) (fun i => u (k - i)) c d a b := by
  constructor
  · have hg : Summable (fun n : ℕ => (gap (fun i => -x (k - i)) (-(n : ℤ) - 1) - c) ^ 2) := by
      rw [← summable_nat_add_iff (k.natAbs + 1)]
      let f : ℕ → ℕ := fun n => ((n : ℤ) + (k.natAbs : ℤ) + 1 + k).toNat
      have f_inj : Function.Injective f := by intro i j hij; dsimp [f] at hij; omega
      have hsub : Summable (fun n : ℕ => (gap x (n : ℤ) - c) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
          (fun n => by linarith [sq_nonneg (u (n : ℤ) - d)]) ht.2
      refine (hsub.comp_injective f_inj).congr ?_
      intro n
      have e1 : k - (-((n + (k.natAbs + 1) : ℕ) : ℤ) - 1) = (f n : ℤ) + 1 := by dsimp [f]; omega
      have e2 : k - (-((n + (k.natAbs + 1) : ℕ) : ℤ) - 1 + 1) = (f n : ℤ) := by dsimp [f]; omega
      dsimp only [Function.comp_def, gap]; rw [e1, e2]; ring
    have hu : Summable (fun n : ℕ => (u (k - (-(n : ℤ) - 1)) - d) ^ 2) := by
      rw [← summable_nat_add_iff (k.natAbs + 1)]
      let f : ℕ → ℕ := fun n => ((n : ℤ) + (k.natAbs : ℤ) + 2 + k).toNat
      have f_inj : Function.Injective f := by intro i j hij; dsimp [f] at hij; omega
      have hsub : Summable (fun n : ℕ => (u (n : ℤ) - d) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
          (fun n => by linarith [sq_nonneg (gap x (n : ℤ) - c)]) ht.2
      refine (hsub.comp_injective f_inj).congr ?_
      intro n
      have e1 : k - (-((n + (k.natAbs + 1) : ℕ) : ℤ) - 1) = (f n : ℤ) := by dsimp [f]; omega
      dsimp only [Function.comp_def]; rw [e1]
    exact hg.add hu
  · have hg : Summable (fun n : ℕ => (gap (fun i => -x (k - i)) (n : ℤ) - a) ^ 2) := by
      rw [← summable_nat_add_iff (k.natAbs + 1)]
      let f : ℕ → ℕ := fun n => ((n : ℤ) + (k.natAbs : ℤ) + 1 - k).toNat
      have f_inj : Function.Injective f := by intro i j hij; dsimp [f] at hij; omega
      have hsub : Summable (fun n : ℕ => (gap x (-(n : ℤ) - 1) - a) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
          (fun n => by linarith [sq_nonneg (u (-(n : ℤ) - 1) - b)]) ht.1
      refine (hsub.comp_injective f_inj).congr ?_
      intro n
      have h2 : k - ((n + (k.natAbs + 1) : ℕ) : ℤ) = -(f n : ℤ) := by dsimp [f]; omega
      have h3 : k - (((n + (k.natAbs + 1) : ℕ) : ℤ) + 1) = -(f n : ℤ) - 1 := by dsimp [f]; omega
      have h2' : -(f n : ℤ) - 1 + 1 = -(f n : ℤ) := by ring
      dsimp only [Function.comp_def, gap]; rw [h2, h3, h2']; ring
    have hu : Summable (fun n : ℕ => (u (k - (n : ℤ)) - b) ^ 2) := by
      rw [← summable_nat_add_iff (k.natAbs + 1)]
      let f : ℕ → ℕ := fun n => ((n : ℤ) + (k.natAbs : ℤ) - k).toNat
      have f_inj : Function.Injective f := by intro i j hij; dsimp [f] at hij; omega
      have hsub : Summable (fun n : ℕ => (u (-(n : ℤ) - 1) - b) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
          (fun n => by linarith [sq_nonneg (gap x (-(n : ℤ) - 1) - a)]) ht.1
      refine (hsub.comp_injective f_inj).congr ?_
      intro n
      have e1 : k - ((n + (k.natAbs + 1) : ℕ) : ℤ) = -(f n : ℤ) - 1 := by dsimp [f]; omega
      dsimp only [Function.comp_def]; rw [e1]
    exact hg.add hu

/-! ### Tail convergence helpers -/

lemma tail_left_tendsto {x u : ℤ → ℝ} {a b c d : ℝ} (ht : Tail x u a b c d) :
    Tendsto (fun n : ℕ => gap x (-(n : ℤ) - 1)) atTop (nhds a) ∧
    Tendsto (fun n : ℕ => u (-(n : ℤ) - 1)) atTop (nhds b) := by
  have h0 := ht.1.tendsto_atTop_zero
  constructor
  · have : Tendsto (fun n : ℕ => (gap x (-(n : ℤ) - 1) - a) ^ 2) atTop (nhds 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun n => by linarith [sq_nonneg (u (-(n : ℤ) - 1) - b)]) h0
    rw [Metric.tendsto_atTop] at this ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := this (ε ^ 2) (by positivity)
    exact ⟨N, fun n hn => by
      have ht1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ht1
      rw [Real.dist_eq]
      nlinarith [sq_abs (gap x (-(n : ℤ) - 1) - a), abs_nonneg (gap x (-(n : ℤ) - 1) - a)]⟩
  · have : Tendsto (fun n : ℕ => (u (-(n : ℤ) - 1) - b) ^ 2) atTop (nhds 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun n => by linarith [sq_nonneg (gap x (-(n : ℤ) - 1) - a)]) h0
    rw [Metric.tendsto_atTop] at this ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := this (ε ^ 2) (by positivity)
    exact ⟨N, fun n hn => by
      have ht1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ht1
      rw [Real.dist_eq]
      nlinarith [sq_abs (u (-(n : ℤ) - 1) - b), abs_nonneg (u (-(n : ℤ) - 1) - b)]⟩

lemma tail_right_tendsto {x u : ℤ → ℝ} {a b c d : ℝ} (ht : Tail x u a b c d) :
    Tendsto (fun n : ℕ => gap x (n : ℤ)) atTop (nhds c) ∧
    Tendsto (fun n : ℕ => u (n : ℤ)) atTop (nhds d) := by
  have h0 := ht.2.tendsto_atTop_zero
  constructor
  · have : Tendsto (fun n : ℕ => (gap x (n : ℤ) - c) ^ 2) atTop (nhds 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun n => by linarith [sq_nonneg (u (n : ℤ) - d)]) h0
    rw [Metric.tendsto_atTop] at this ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := this (ε ^ 2) (by positivity)
    exact ⟨N, fun n hn => by
      have ht1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ht1
      rw [Real.dist_eq]
      nlinarith [sq_abs (gap x (n : ℤ) - c), abs_nonneg (gap x (n : ℤ) - c)]⟩
  · have : Tendsto (fun n : ℕ => (u (n : ℤ) - d) ^ 2) atTop (nhds 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun n => by linarith [sq_nonneg (gap x (n : ℤ) - c)]) h0
    rw [Metric.tendsto_atTop] at this ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := this (ε ^ 2) (by positivity)
    exact ⟨N, fun n hn => by
      have ht1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ht1
      rw [Real.dist_eq]
      nlinarith [sq_abs (u (n : ℤ) - d), abs_nonneg (u (n : ℤ) - d)]⟩

/-! ### Patching a finite chain to pure tails (`B5`) and deleting high points -/

/-- Delete index `k` (flipping `u` for indices `> k` so alternating signs `(-1)^i u_i` are preserved). -/
noncomputable def delX (x : ℤ → ℝ) (k i : ℤ) : ℝ := if i < k then x i else x (i + 1)
noncomputable def delU (u : ℤ → ℝ) (k i : ℤ) : ℝ := if i < k then u i else -u (i + 1)

lemma gap_delX (x : ℤ → ℝ) (k i : ℤ) :
    gap (delX x k) i =
      if i + 1 < k then gap x i
      else if i + 1 = k then gap x (k - 1) + gap x k
      else gap x (i + 1) := by
  dsimp only [gap, delX]
  by_cases h1 : i + 1 < k
  · have h2 : i < k := by omega
    simp [h1, h2]
  · by_cases h2 : i + 1 = k
    · have h3 : i < k := by omega
      have h4 : i = k - 1 := by omega
      subst h4
      have h5 : ¬(k - 1 + 1 < k) := by omega
      have h6 : ¬(k < k) := lt_irrefl k
      have h7 : k - 1 + 1 = k := by omega
      simp only [h7, h3, h6, ↓reduceIte]
      ring
    · have h3 : ¬(i < k) := by omega
      simp only [h1, h2, h3, ↓reduceIte]

lemma hard_del {x u : ℤ → ℝ} (hh : Hard x u) (k : ℤ) : Hard (delX x k) (delU u k) := by
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_⟩
  · rw [gap_delX]; split_ifs
    · exact hh.1 i
    · exact add_nonneg (hh.1 (k - 1)) (hh.1 k)
    · exact hh.1 (i + 1)
  · obtain ⟨M, hM⟩ := hh.2.1
    exact ⟨M, fun i => by unfold delU; split_ifs <;> simpa using hM _⟩
  · let φ : ℤ → ℤ := fun t => if t < k then t else t + 1
    have hφ_inj : φ i ≠ φ j := by dsimp [φ]; split_ifs <;> omega
    have hval := hh.2.2 (φ i) (φ j) hφ_inj
    have hx : ∀ t, delX x k t = x (φ t) := fun t => by unfold delX; dsimp [φ]; split_ifs <;> rfl
    have hu : ∀ t, (-1 : ℝ) ^ t * delU u k t = (-1 : ℝ) ^ (φ t) * u (φ t) := by
      intro t; unfold delU; dsimp [φ]; split_ifs
      · rfl
      · rw [zpow_neg_one_succ]; ring
    rw [hx i, hx j, hu i, hu j]; exact hval

lemma edgeR_del_sum {x u : ℤ → ℝ} (k : ℤ) {a b : ℤ} (ha : a < k) (hb : k < b) :
    (∑ i ∈ Finset.Ico a b, edgeR x u i) -
      (∑ i ∈ Finset.Ico a (b - 1), edgeR (delX x k) (delU u k) i) =
    u k ^ 2 - 3 / 8 := by
  have hL : ∑ i ∈ Finset.Ico a b, edgeR x u i =
      (∑ i ∈ Finset.Ico a (k - 1), edgeR x u i) + edgeR x u (k - 1) + edgeR x u k +
      (∑ i ∈ Finset.Ico (k + 1) b, edgeR x u i) := by
    have s1 := (sum_Ico_int_consecutive (f := edgeR x u) (a := a) (b := k + 1) (c := b) (by omega) (by omega)).symm
    have s2 := sum_Ico_int_succ_top (f := edgeR x u) (a := a) (b := k) (by omega)
    have s3 : ∑ i ∈ Finset.Ico a k, edgeR x u i =
        (∑ i ∈ Finset.Ico a (k - 1), edgeR x u i) + edgeR x u (k - 1) := by
      simpa [show k - 1 + 1 = k by omega] using sum_Ico_int_succ_top (f := edgeR x u) (a := a) (b := k - 1) (by omega)
    linarith
  have hR : ∑ i ∈ Finset.Ico a (b - 1), edgeR (delX x k) (delU u k) i =
      (∑ i ∈ Finset.Ico a (k - 1), edgeR x u i) + edgeR (delX x k) (delU u k) (k - 1) +
      (∑ i ∈ Finset.Ico (k + 1) b, edgeR x u i) := by
    have s1 := (sum_Ico_int_consecutive (f := edgeR (delX x k) (delU u k))
      (a := a) (b := k) (c := b - 1) (by omega) (by omega)).symm
    have s2 : ∑ i ∈ Finset.Ico a k, edgeR (delX x k) (delU u k) i =
        (∑ i ∈ Finset.Ico a (k - 1), edgeR (delX x k) (delU u k) i) +
        edgeR (delX x k) (delU u k) (k - 1) := by
      simpa [show k - 1 + 1 = k by omega] using
        sum_Ico_int_succ_top (f := edgeR (delX x k) (delU u k)) (a := a) (b := k - 1) (by omega)
    have eq1 : ∑ i ∈ Finset.Ico a (k - 1), edgeR (delX x k) (delU u k) i =
        ∑ i ∈ Finset.Ico a (k - 1), edgeR x u i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      unfold edgeR delU
      rw [gap_delX]
      have h1 : i + 1 < k := by omega
      have h2 : i < k := by omega
      simp [h1, h2]
    have eq2 : ∑ i ∈ Finset.Ico k (b - 1), edgeR (delX x k) (delU u k) i =
        ∑ i ∈ Finset.Ico (k + 1) b, edgeR x u i := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro i hi; simp only [Finset.mem_Ico] at hi
        unfold edgeR delU
        rw [gap_delX]
        have h1 : ¬(i + 1 < k) := by omega
        have h2 : ¬(i + 1 = k) := by omega
        have h3 : ¬(i < k) := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        ring
    linarith
  rw [hL, hR]
  have hmid : edgeR (delX x k) (delU u k) (k - 1) =
      (3 : ℝ) / 8 * (gap x (k - 1) + gap x k - 1) + (u (k - 1) ^ 2 + u (k + 1) ^ 2) / 2 := by
    unfold edgeR delU
    rw [gap_delX]
    have e1 : k - 1 + 1 = k := by omega
    have h2 : k - 1 < k := by omega
    rw [e1]; simp [h2]
  rw [hmid]
  unfold edgeR
  have e1 : k - 1 + 1 = k := by omega
  rw [e1]
  ring

lemma price_del {x u : ℤ → ℝ} {e : ℝ} (hp : Price x u e) (k : ℤ) :
    Price (delX x k) (delU u k) (e - (u k ^ 2 - 3 / 8)) := by
  refine ⟨hard_del hp.1 k, ?_⟩
  have hf : Tendsto (fun p : ℕ × ℕ => (p.1, p.2 + 1)) atTop atTop := by
    rw [tendsto_atTop]
    rintro ⟨a, b⟩
    refine Filter.eventually_atTop.mpr ⟨(a, b), fun p hp => ?_⟩
    exact ⟨hp.1, by have := hp.2; omega⟩
  have hlim : Tendsto (fun p : ℕ × ℕ =>
      (∑ i ∈ Finset.Ico (-(p.1 : ℤ)) ((p.2 + 1 : ℕ) : ℤ), edgeR x u i) - (u k ^ 2 - 3 / 8))
      atTop (nhds (e - (u k ^ 2 - 3 / 8))) :=
    (hp.2.comp hf).sub_const _
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (k.natAbs + 1, k.natAbs + 1)] with p hp
  have ha : -(p.1 : ℤ) < k := by have := hp.1; omega
  have hb : k < ((p.2 + 1 : ℕ) : ℤ) := by have := hp.2; omega
  have heq := edgeR_del_sum (x := x) (u := u) k ha hb
  have hsub : ((p.2 + 1 : ℕ) : ℤ) - 1 = (p.2 : ℤ) := by omega
  rw [hsub] at heq
  linarith

lemma tail_del {x u : ℤ → ℝ} {a b c d : ℝ} (ht : Tail x u a b c d) (k : ℤ) :
    Tail (delX x k) (delU u k) a b c (-d) := by
  constructor
  · rw [← summable_nat_add_iff (k.natAbs + 1)]
    let f : ℕ → ℕ := fun n => n + (k.natAbs + 1)
    have hf : Function.Injective f := by intro i j h; dsimp [f] at h; omega
    refine (ht.1.comp_injective hf).congr ?_
    intro n
    dsimp only [Function.comp_def, f]
    have hi : -((n + (k.natAbs + 1) : ℕ) : ℤ) - 1 < k := by omega
    have hi1 : -((n + (k.natAbs + 1) : ℕ) : ℤ) - 1 + 1 < k := by omega
    rw [gap_delX]; unfold delU; simp only [hi, hi1, ↓reduceIte]
  · rw [← summable_nat_add_iff (k.natAbs + 1)]
    let f : ℕ → ℕ := fun n => n + (k.natAbs + 1) + 1
    have hf : Function.Injective f := by intro i j h; dsimp [f] at h; omega
    refine (ht.2.comp_injective hf).congr ?_
    intro n
    dsimp only [Function.comp_def, f]
    have hi : ¬(((n + (k.natAbs + 1) : ℕ) : ℤ) < k) := by omega
    have hi1 : ¬(((n + (k.natAbs + 1) : ℕ) : ℤ) + 1 < k) := by omega
    have hi2 : ¬(((n + (k.natAbs + 1) : ℕ) : ℤ) + 1 = k) := by omega
    rw [gap_delX]; unfold delU; simp only [hi, hi1, hi2, ↓reduceIte]
    have he : ((n + (k.natAbs + 1) + 1 : ℕ) : ℤ) = ((n + (k.natAbs + 1) : ℕ) : ℤ) + 1 := by omega
    rw [he]; ring

/-- Patch the right tail `i > N` to a pure single row `(gap = 1, u = 0)` keeping `x N, u N` fixed
    and setting the first new gap to `g0` (typically `rr (u N)` when `Q3` holds!). -/
noncomputable def patchRX (x : ℤ → ℝ) (N : ℤ) (g0 : ℝ) (i : ℤ) : ℝ :=
  if i ≤ N then x i else x N + g0 + ((i - N - 1 : ℤ) : ℝ)

noncomputable def patchRU (u : ℤ → ℝ) (N : ℤ) (i : ℤ) : ℝ :=
  if i ≤ N then u i else 0

lemma gap_patchRX (x : ℤ → ℝ) (N : ℤ) (g0 : ℝ) (i : ℤ) :
    gap (patchRX x N g0) i =
      if i < N then gap x i
      else if i = N then g0
      else 1 := by
  dsimp only [gap, patchRX]
  by_cases h1 : i < N
  · have h2 : i ≤ N := by omega
    have h3 : i + 1 ≤ N := by omega
    simp [h1, h2, h3]
  · by_cases h2 : i = N
    · subst h2
      simp [show ¬(i + 1 ≤ i) by omega]
    · have h3 : ¬(i ≤ N) := by omega
      have h4 : ¬(i + 1 ≤ N) := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]
      push_cast; ring

lemma hard_patchRX {x u : ℤ → ℝ} (hh : Hard x u) (N : ℤ) {g0 : ℝ}
    (hg0 : 0 ≤ g0)
    (hsep : ∀ j : ℤ, j < N → 1 ≤ (x N + g0 - x j) ^ 2 + (u j) ^ 2)
    (hself : rr (u N) ≤ g0) :
    Hard (patchRX x N g0) (patchRU u N) := by
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_⟩
  · rw [gap_patchRX]; split_ifs
    · exact hh.1 i
    · exact hg0
    · norm_num
  · obtain ⟨M, hM⟩ := hh.2.1
    exact ⟨max M 0, fun i => by
      unfold patchRU; split_ifs
      · exact (hM i).trans (le_max_left _ _)
      · simp⟩
  · have hsym : ∀ a b : ℤ, a < b →
        1 ≤ (patchRX x N g0 a - patchRX x N g0 b) ^ 2 +
          ((-1 : ℝ) ^ a * patchRU u N a - (-1 : ℝ) ^ b * patchRU u N b) ^ 2 := by
      intro a b hab
      by_cases hb : b ≤ N
      · have ha : a ≤ N := by omega
        unfold patchRX patchRU
        simp only [ha, hb, ↓reduceIte]
        exact hh.2.2 a b (by omega)
      · by_cases ha : a ≤ N
        · have hb' : ¬(b ≤ N) := hb
          unfold patchRX patchRU
          simp only [ha, hb', ↓reduceIte, mul_zero, sub_zero]
          have hp2 : ((-1 : ℝ) ^ a * u a) ^ 2 = u a ^ 2 := by
            rw [mul_pow, zpow_neg_one_sq, one_mul]
          rw [hp2]
          by_cases haN : a = N
          · subst haN
            have hd : (x a + g0 + ((b - a - 1 : ℤ) : ℝ) - x a) ≥ g0 := by
              have : (0 : ℝ) ≤ ((b - a - 1 : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ b - a - 1 by omega)
              linarith
            have hsq : (x a - (x a + g0 + ((b - a - 1 : ℤ) : ℝ))) ^ 2 ≥ g0 ^ 2 := by nlinarith
            have hg2 : g0 ^ 2 ≥ 1 - u a ^ 2 := by
              by_cases hu : |u a| ≤ 1
              · have := rr_sq hu; nlinarith [rr_nonneg (u a)]
              · have : 1 ≤ u a ^ 2 := by nlinarith [sq_abs (u a), abs_nonneg (u a)]
                nlinarith [sq_nonneg g0]
            linarith
          · have ha_lt : a < N := by omega
            have hbase := hsep a ha_lt
            have h0 : (0 : ℝ) ≤ ((b - N - 1 : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ b - N - 1 by omega)
            have hxa : x a ≤ x N := hard_mono hh (by omega)
            have hsq : (x a - (x N + g0 + ((b - N - 1 : ℤ) : ℝ))) ^ 2 ≥ (x N + g0 - x a) ^ 2 := by
              nlinarith
            linarith
        · unfold patchRX patchRU
          simp only [ha, hb, ↓reduceIte, mul_zero, sub_zero]
          have hd : (1 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ b - a by omega)
          have : (patchRX x N g0 a - patchRX x N g0 b) ^ 2 = ((b - a : ℤ) : ℝ) ^ 2 := by
            unfold patchRX; simp only [ha, hb, ↓reduceIte]; push_cast; ring
          have hsq : ((b - a : ℤ) : ℝ) ^ 2 ≥ 1 := by nlinarith
          have hdiff : x N + g0 + ((a - N - 1 : ℤ) : ℝ) - (x N + g0 + ((b - N - 1 : ℤ) : ℝ)) =
              -((b - a : ℤ) : ℝ) := by push_cast; ring
          rw [hdiff]; nlinarith
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsym i j h
    · have := hsym j i h
      nlinarith

lemma edgeR_patchRX_eq_zero {x u : ℤ → ℝ} (N : ℤ) (g0 : ℝ) {i : ℤ} (hi : N < i) :
    edgeR (patchRX x N g0) (patchRU u N) i = 0 := by
  unfold edgeR patchRU
  rw [gap_patchRX]
  have h1 : ¬(i < N) := by omega
  have h2 : ¬(i = N) := by omega
  have h3 : ¬(i ≤ N) := by omega
  have h4 : ¬(i + 1 ≤ N) := by omega
  simp [h1, h2, h3, h4]

lemma exists_price_patchRX_eq {x u : ℤ → ℝ} {eL : ℝ} (hh : Hard x u) (N : ℤ) {g0 : ℝ}
    (hg0 : 0 ≤ g0)
    (hsep : ∀ j : ℤ, j < N → 1 ≤ (x N + g0 - x j) ^ 2 + (u j) ^ 2)
    (hself : rr (u N) ≤ g0)
    (hlim : Tendsto (fun p : ℕ => ∑ i ∈ Finset.Ico (-(p : ℤ)) N, edgeR x u i) atTop (nhds eL)) :
    Price (patchRX x N g0) (patchRU u N) (eL + (3 : ℝ) / 8 * (g0 - 1) + u N ^ 2 / 2) := by
  refine ⟨hard_patchRX hh N hg0 hsep hself, ?_⟩
  have hval : ∀ p : ℕ × ℕ, -(p.1 : ℤ) ≤ N → N < (p.2 : ℤ) →
      ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) (p.2 : ℤ), edgeR (patchRX x N g0) (patchRU u N) i =
        (∑ i ∈ Finset.Ico (-(p.1 : ℤ)) N, edgeR x u i) +
        ((3 : ℝ) / 8 * (g0 - 1) + u N ^ 2 / 2) := by
    intro p h1 h2
    rw [← sum_Ico_int_consecutive (b := N + 1) (by omega) (by omega)]
    rw [sum_Ico_int_succ_top (by omega)]
    have hz : ∑ i ∈ Finset.Ico (N + 1) (p.2 : ℤ), edgeR (patchRX x N g0) (patchRU u N) i = 0 :=
      Finset.sum_eq_zero fun i hi => edgeR_patchRX_eq_zero N g0 (by simp only [Finset.mem_Ico] at hi; omega)
    have hpre : ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) N, edgeR (patchRX x N g0) (patchRU u N) i =
        ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) N, edgeR x u i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      unfold edgeR patchRU
      rw [gap_patchRX]
      have hi1 : i < N := hi.2
      have hi2 : i ≤ N := by omega
      have hi3 : i + 1 ≤ N := by omega
      simp [hi1, hi2, hi3]
    have hN : edgeR (patchRX x N g0) (patchRU u N) N = (3 : ℝ) / 8 * (g0 - 1) + u N ^ 2 / 2 := by
      unfold edgeR patchRU
      rw [gap_patchRX]
      simp [show ¬(N + 1 ≤ N) by omega]
    linarith
  have hcomp : Tendsto (fun p : ℕ × ℕ =>
      (∑ i ∈ Finset.Ico (-(p.1 : ℤ)) N, edgeR x u i) +
      ((3 : ℝ) / 8 * (g0 - 1) + u N ^ 2 / 2)) atTop
      (nhds (eL + ((3 : ℝ) / 8 * (g0 - 1) + u N ^ 2 / 2))) :=
    (hlim.comp (by
      rw [tendsto_atTop]
      intro a
      exact Filter.eventually_atTop.mpr ⟨(a, 0), fun p hp => hp.1⟩)).add_const _
  have hadd : eL + (3 : ℝ) / 8 * (g0 - 1) + u N ^ 2 / 2 =
      eL + ((3 : ℝ) / 8 * (g0 - 1) + u N ^ 2 / 2) := by ring
  rw [hadd]
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (N.natAbs + 1, N.natAbs + 1)] with p hp
  exact (hval p (by have := hp.1; omega) (by have := hp.2; omega)).symm

lemma tail_patchRX {x u : ℤ → ℝ} {a b c d : ℝ} (ht : Tail x u a b c d) (N : ℤ) (g0 : ℝ) :
    Tail (patchRX x N g0) (patchRU u N) a b 1 0 := by
  constructor
  · rw [← summable_nat_add_iff (N.natAbs + 1)]
    refine ((summable_nat_add_iff (N.natAbs + 1)).mpr ht.1).congr ?_
    intro n
    have hi : -((n + (N.natAbs + 1) : ℕ) : ℤ) - 1 < N := by omega
    have hi2 : -((n + (N.natAbs + 1) : ℕ) : ℤ) - 1 ≤ N := by omega
    rw [gap_patchRX]; unfold patchRU; simp only [hi, hi2, ↓reduceIte]
  · rw [← summable_nat_add_iff (N.natAbs + 1)]
    refine summable_zero.congr ?_
    intro n
    have hi : ¬(((n + (N.natAbs + 1) : ℕ) : ℤ) < N) := by omega
    have hi2 : ¬(((n + (N.natAbs + 1) : ℕ) : ℤ) = N) := by omega
    have hi3 : ¬(((n + (N.natAbs + 1) : ℕ) : ℤ) ≤ N) := by omega
    rw [gap_patchRX]; unfold patchRU
    simp only [hi, hi2, hi3, ↓reduceIte]
    ring

end GeoHardJunction
