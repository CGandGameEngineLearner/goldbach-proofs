import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

private def stepT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def iterT (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => stepT y) k

private lemma iterT_add (a b x : ℕ) : iterT (a + b) x = iterT a (iterT b x) := by
  induction a with
  | zero => simp [iterT]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    change stepT (iterT (a + b) x) = stepT (iterT a (iterT b x))
    rw [ih]

private lemma stepT_two_mul (u : ℕ) : stepT (2 * u) = u := by
  unfold stepT
  have hev : (2 * u) % 2 = 0 := by omega
  simp only [hev, ite_true]
  omega

private lemma iterT_pow_two_mul (k x : ℕ) : iterT k (2 ^ k * x) = x := by
  induction k generalizing x with
  | zero => simp [iterT]
  | succ k ih =>
    have h1 : iterT (k + 1) (2 ^ (k + 1) * x) = iterT k (stepT (2 ^ (k + 1) * x)) := by
      have := iterT_add k 1 (2 ^ (k + 1) * x)
      simpa [iterT] using this
    have hmul : 2 ^ (k + 1) * x = 2 * (2 ^ k * x) := by
      rw [pow_succ]; ac_rfl
    rw [h1, hmul, stepT_two_mul, ih]

private def backStep (b z : ℕ) : ℕ := (2 ^ b * z - 1) / 3

private lemma iterT_backStep (b z : ℕ) (hb : 0 < b) (hmod : 2 ^ b * z % 3 = 1) :
    iterT b (backStep b z) = z := by
  have hpow : 2 ^ b * z = 2 * (2 ^ (b - 1) * z) := by
    cases b with
    | zero => omega
    | succ b' => simp [pow_succ]; ac_rfl
  have h3 : 3 * backStep b z + 1 = 2 ^ b * z := by
    unfold backStep; omega
  have hodd : backStep b z % 2 = 1 := by
    have h3' : 3 * backStep b z + 1 = 2 * (2 ^ (b - 1) * z) := by rw [h3, hpow]
    omega
  have hst' : stepT (backStep b z) = 2 ^ (b - 1) * z := by
    unfold stepT
    have hne : backStep b z % 2 ≠ 0 := by omega
    simp only [hne, ite_false]
    have h3' : 3 * backStep b z + 1 = 2 * (2 ^ (b - 1) * z) := by rw [h3, hpow]
    omega
  have hiter : iterT b (backStep b z) = iterT (b - 1) (stepT (backStep b z)) := by
    have hsplit : b = (b - 1) + 1 := by omega
    have := iterT_add (b - 1) 1 (backStep b z)
    rw [← hsplit] at this
    simpa [iterT] using this
  rw [hiter, hst', iterT_pow_two_mul]

private def applyList : List ℕ → ℕ → ℕ
  | [], z => z
  | b :: bs, z => applyList bs (backStep b z)

private def validList (reqLast : Bool) : List ℕ → ℕ → Bool
  | [], z => !reqLast || decide (z % 3 ≠ 0)
  | b :: bs, z => decide (0 < b) && decide (2 ^ b * z % 3 = 1) && validList reqLast bs (backStep b z)

private lemma applyList_append (bs1 bs2 : List ℕ) (z : ℕ) :
    applyList (bs1 ++ bs2) z = applyList bs2 (applyList bs1 z) := by
  induction bs1 generalizing z with
  | nil => rfl
  | cons b bs ih => exact ih (backStep b z)

private lemma validList_append (bs1 bs2 : List ℕ) (req : Bool) (z : ℕ)
    (h1 : validList true bs1 z = true) (h2 : validList req bs2 (applyList bs1 z) = true) :
    validList req (bs1 ++ bs2) z = true := by
  induction bs1 generalizing z with
  | nil => exact h2
  | cons b bs ih =>
    simp only [List.cons_append, validList, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    exact ⟨h1.1, ih (backStep b z) h1.2 h2⟩

private lemma iterT_applyList (bs : List ℕ) (req : Bool) (z : ℕ)
    (hv : validList req bs z = true) : iterT bs.sum (applyList bs z) = z := by
  induction bs generalizing z with
  | nil => simp [applyList, iterT]
  | cons b bs ih =>
    simp only [validList, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [List.sum_cons, applyList]
    rw [iterT_add, ih (backStep b z) hv.2, iterT_backStep b z hv.1.1 hv.1.2]

private lemma applyList_last_unit (bs : List ℕ) (z : ℕ)
    (hv : validList true bs z = true) : applyList bs z % 3 ≠ 0 := by
  induction bs generalizing z with
  | nil => simpa [validList, applyList] using hv
  | cons b bs ih =>
    simp only [validList, Bool.and_eq_true] at hv
    exact ih (backStep b z) hv.2

private lemma applyList_bounds (bs : List ℕ) (req : Bool) (z A : ℕ)
    (hv : validList req bs z = true)
    (hlo : A * 3 ^ bs.length < z) (hhi : z < 2 * A * 3 ^ bs.length) :
    A * 2 ^ bs.sum < applyList bs z ∧ applyList bs z < 2 * A * 2 ^ bs.sum := by
  induction bs generalizing z A with
  | nil =>
    simpa [applyList] using And.intro hlo hhi
  | cons b bs ih =>
    simp only [validList, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [List.length_cons, pow_succ] at hlo hhi
    have h3 : 3 * backStep b z + 1 = 2 ^ b * z := by
      unfold backStep; have := hv.1.2; omega
    have h2b : 2 ≤ 2 ^ b := by
      have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hv.1.1
      simpa using this
    have hlo' : (A * 2 ^ b) * 3 ^ bs.length < backStep b z := by
      have h1 : A * 3 ^ bs.length * 3 + 1 ≤ z := by
        have : A * (3 ^ bs.length * 3) = A * 3 ^ bs.length * 3 := by ac_rfl
        omega
      have h2 : 2 ^ b * (A * 3 ^ bs.length * 3 + 1) ≤ 2 ^ b * z := Nat.mul_le_mul_left _ h1
      have h3' : 2 ^ b * (A * 3 ^ bs.length * 3 + 1) = 3 * ((A * 2 ^ b) * 3 ^ bs.length) + 2 ^ b := by
        rw [Nat.mul_add, Nat.mul_one]; ac_rfl
      omega
    have hhi' : backStep b z < 2 * (A * 2 ^ b) * 3 ^ bs.length := by
      have h1 : z + 1 ≤ 2 * A * 3 ^ bs.length * 3 := by
        have : 2 * A * (3 ^ bs.length * 3) = 2 * A * 3 ^ bs.length * 3 := by ac_rfl
        omega
      have h2 : 2 ^ b * (z + 1) ≤ 2 ^ b * (2 * A * 3 ^ bs.length * 3) := Nat.mul_le_mul_left _ h1
      have h3' : 2 ^ b * (2 * A * 3 ^ bs.length * 3) = 3 * (2 * (A * 2 ^ b) * 3 ^ bs.length) := by
        ac_rfl
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    have hrec := ih (backStep b z) (A * 2 ^ b) hv.2 hlo' hhi'
    simp only [List.sum_cons, applyList, pow_add]
    constructor
    · calc A * (2 ^ b * 2 ^ bs.sum) = (A * 2 ^ b) * 2 ^ bs.sum := by ac_rfl
        _ < applyList bs (backStep b z) := hrec.1
    · calc applyList bs (backStep b z) < 2 * (A * 2 ^ b) * 2 ^ bs.sum := hrec.2
        _ = 2 * A * (2 ^ b * 2 ^ bs.sum) := by ac_rfl

private lemma backStep_add_mul3 (b z M : ℕ) (h : 2 ^ b * z % 3 = 1) :
    backStep b (z + 3 * M) = backStep b z + 2 ^ b * M := by
  unfold backStep
  have heq : 2 ^ b * (z + 3 * M) = 2 ^ b * z + 3 * (2 ^ b * M) := by
    rw [Nat.mul_add]; congr 1; ac_rfl
  rw [heq]
  omega

private lemma validList_mod_false (bs : List ℕ) (z q : ℕ) :
    validList false bs (z + 3 ^ bs.length * q) = validList false bs z := by
  induction bs generalizing z q with
  | nil => rfl
  | cons b bs ih =>
    simp only [validList, List.length_cons]
    have hpow : 3 ^ (bs.length + 1) = 3 ^ bs.length * 3 := pow_succ 3 bs.length
    simp only [hpow]
    have hmul3 : 2 ^ b * (z + 3 ^ bs.length * 3 * q) =
        2 ^ b * z + 3 * (2 ^ b * 3 ^ bs.length * q) := by
      rw [Nat.mul_add]; congr 1; ac_rfl
    have hmod : 2 ^ b * (z + 3 ^ bs.length * 3 * q) % 3 = 2 ^ b * z % 3 := by
      rw [hmul3]; omega
    simp only [hmod]
    by_cases h1 : 0 < b ∧ 2 ^ b * z % 3 = 1
    · have hst : backStep b (z + 3 ^ bs.length * 3 * q) = backStep b z + 3 ^ bs.length * (2 ^ b * q) := by
        have hrew : z + 3 ^ bs.length * 3 * q = z + 3 * (3 ^ bs.length * q) := by congr 1; ac_rfl
        rw [hrew, backStep_add_mul3 b z (3 ^ bs.length * q) h1.2]
        congr 1; ac_rfl
      rw [hst, ih]
    · by_cases hb : 0 < b
      · have hne : 2 ^ b * z % 3 ≠ 1 := fun h => h1 ⟨hb, h⟩
        simp [hb, hne]
      · simp [hb]

private lemma validList_mod_true (bs : List ℕ) (z q : ℕ) :
    validList true bs (z + 3 ^ (bs.length + 1) * q) = validList true bs z := by
  induction bs generalizing z q with
  | nil =>
    simp only [validList, List.length_nil, zero_add, pow_one, Bool.not_true, Bool.false_or]
    have : (z + 3 * q) % 3 = z % 3 := by omega
    rw [this]
  | cons b bs ih =>
    simp only [validList, List.length_cons]
    have hpow : 3 ^ (bs.length + 1 + 1) = 3 ^ (bs.length + 1) * 3 := pow_succ 3 (bs.length + 1)
    simp only [hpow]
    have hmul3 : 2 ^ b * (z + 3 ^ (bs.length + 1) * 3 * q) =
        2 ^ b * z + 3 * (2 ^ b * 3 ^ (bs.length + 1) * q) := by
      rw [Nat.mul_add]; congr 1; ac_rfl
    have hmod : 2 ^ b * (z + 3 ^ (bs.length + 1) * 3 * q) % 3 = 2 ^ b * z % 3 := by
      rw [hmul3]; omega
    simp only [hmod]
    by_cases h1 : 0 < b ∧ 2 ^ b * z % 3 = 1
    · have hst : backStep b (z + 3 ^ (bs.length + 1) * 3 * q) =
          backStep b z + 3 ^ (bs.length + 1) * (2 ^ b * q) := by
        have hrew : z + 3 ^ (bs.length + 1) * 3 * q = z + 3 * (3 ^ (bs.length + 1) * q) := by
          congr 1; ac_rfl
        rw [hrew, backStep_add_mul3 b z (3 ^ (bs.length + 1) * q) h1.2]
        congr 1; ac_rfl
      rw [hst, ih]
    · by_cases hb : 0 < b
      · have hne : 2 ^ b * z % 3 ≠ 1 := fun h => h1 ⟨hb, h⟩
        simp [hb, hne]
      · simp [hb]

private def tbl1 : Array (List ℕ) := #[
  [], [2], [1]
]

private def tbl2 : Array (List ℕ) := #[
  [], [2, 2], [1, 2], [], [2, 1], [3, 2], [], [4, 2], [1, 1]
]

private def tbl3 : Array (List ℕ) := #[
  [], [2, 2, 2], [1, 2, 2], [], [2, 3, 2], [3, 2, 1], [], [4, 2, 2], [1, 3, 2], [], [2, 2, 1], [3, 1, 2],
  [], [2, 1, 1], [3, 2, 2], [], [4, 2, 1], [1, 1, 2], [], [4, 1, 2], [1, 2, 1], [], [2, 1, 2], [5, 1, 2],
  [], [6, 1, 2], [1, 1, 1]
]

private def tbl4 : Array (List ℕ) := #[
  [], [2, 2, 2, 2], [1, 2, 2, 2], [], [2, 3, 2, 1], [3, 2, 1, 1], [], [4, 2, 2, 1], [1, 3, 2, 1], [], [2, 2, 1, 1], [3, 1, 2, 2],
  [], [2, 1, 1, 2], [3, 2, 2, 1], [], [6, 1, 1, 2], [1, 3, 1, 2], [], [4, 1, 2, 1], [1, 2, 1, 1], [], [2, 1, 2, 2], [5, 1, 2, 2],
  [], [6, 1, 2, 1], [1, 1, 1, 2], [], [2, 2, 2, 1], [1, 4, 1, 2], [], [2, 3, 2, 2], [5, 1, 1, 2], [], [4, 4, 1, 2], [1, 5, 1, 2],
  [], [2, 2, 1, 2], [3, 1, 2, 1], [], [2, 1, 1, 1], [3, 2, 2, 2], [], [4, 2, 1, 1], [1, 1, 2, 2], [], [4, 1, 2, 2], [3, 1, 1, 2],
  [], [2, 3, 1, 2], [5, 1, 2, 1], [], [6, 1, 2, 2], [1, 1, 3, 2], [], [2, 4, 1, 2], [1, 2, 2, 1], [], [2, 5, 1, 2], [3, 2, 1, 2],
  [], [4, 2, 2, 2], [1, 3, 2, 2], [], [4, 1, 1, 2], [1, 4, 2, 1], [], [2, 1, 3, 2], [3, 4, 1, 2], [], [4, 2, 1, 2], [1, 1, 2, 1],
  [], [2, 4, 2, 1], [1, 2, 1, 2], [], [2, 1, 2, 1], [3, 4, 2, 1], [], [4, 4, 2, 1], [1, 1, 1, 1]
]

private def tbl5 : Array (Array (List ℕ)) := #[
  #[[], [2, 2, 2, 2, 2], [1, 2, 2, 2, 2], [], [2, 3, 2, 1, 1], [3, 2, 1, 3, 1], [], [4, 2, 2, 3, 1], [1, 3, 2, 1, 1], [], [2, 2, 1, 3, 1], [1, 4, 2, 2, 1], [], [2, 1, 3, 1, 2], [3, 2, 2, 3, 1], [], [4, 2, 5, 1, 1], [1, 1, 4, 2, 2], [], [4, 3, 1, 1, 1], [1, 2, 1, 3, 1], [], [2, 1, 4, 1, 2], [5, 1, 2, 2, 2], [], [6, 3, 1, 1, 2], [1, 1, 3, 1, 2]],
  #[[], [2, 2, 2, 3, 1], [1, 4, 1, 2, 1], [], [2, 3, 2, 2, 2], [3, 2, 5, 1, 1], [], [4, 4, 1, 2, 1], [1, 5, 1, 2, 2], [], [2, 2, 1, 4, 2], [3, 3, 1, 1, 1], [], [2, 1, 1, 5, 1], [3, 2, 4, 1, 1], [], [6, 1, 1, 1, 2], [1, 1, 4, 1, 2], [], [4, 1, 2, 2, 2], [3, 1, 1, 2, 2], [], [2, 1, 4, 2, 1], [5, 3, 1, 1, 2], [], [6, 1, 2, 2, 1], [1, 1, 5, 1, 2]],
  #[[], [2, 2, 6, 1, 1], [1, 2, 2, 3, 1], [], [2, 3, 4, 2, 1], [3, 2, 3, 1, 1], [], [4, 2, 2, 2, 2], [1, 3, 2, 2, 2], [], [2, 2, 5, 1, 1], [1, 6, 1, 1, 1], [], [2, 1, 3, 2, 1], [3, 4, 1, 2, 1], [], [4, 2, 3, 1, 2], [1, 3, 1, 1, 2], [], [2, 6, 1, 1, 2], [1, 2, 1, 4, 2], [], [2, 3, 1, 1, 1], [3, 4, 2, 1, 1], [], [4, 6, 1, 1, 2], [1, 1, 1, 5, 1]],
  #[[], [2, 2, 4, 1, 1], [1, 2, 2, 4, 2], [], [2, 5, 1, 1, 2], [5, 1, 1, 1, 2], [], [4, 4, 1, 1, 2], [1, 3, 2, 1, 2], [], [2, 2, 1, 1, 1], [3, 1, 2, 2, 2], [], [2, 1, 1, 2, 2], [3, 2, 2, 1, 1], [], [6, 1, 1, 2, 2], [1, 1, 4, 2, 1], [], [4, 3, 1, 1, 2], [1, 2, 1, 3, 2], [], [2, 1, 2, 2, 1], [5, 1, 2, 2, 1], [], [6, 1, 2, 3, 1], [1, 1, 3, 1, 1]],
  #[[], [2, 4, 1, 1, 2], [1, 2, 6, 1, 1], [], [6, 2, 1, 1, 1], [5, 1, 1, 2, 1], [], [4, 2, 4, 2, 2], [1, 3, 4, 2, 1], [], [2, 2, 3, 1, 1], [3, 1, 2, 3, 1], [], [2, 1, 1, 1, 1], [3, 2, 2, 2, 2], [], [4, 2, 1, 1, 2], [1, 1, 2, 4, 1], [], [2, 4, 2, 2, 1], [1, 2, 5, 1, 1], [], [2, 3, 1, 2, 2], [5, 1, 2, 1, 1], [], [6, 1, 2, 2, 2], [1, 1, 3, 2, 1]],
  #[[], [2, 4, 1, 2, 1], [1, 2, 2, 1, 1], [], [2, 3, 4, 2, 2], [3, 2, 3, 1, 2], [], [4, 2, 2, 2, 1], [1, 3, 2, 2, 1], [], [2, 2, 3, 2, 2], [1, 6, 1, 1, 2], [], [2, 1, 5, 1, 2], [3, 2, 4, 2, 1], [], [4, 2, 1, 2, 1], [1, 3, 1, 1, 1], [], [2, 4, 2, 1, 1], [1, 2, 1, 2, 2], [], [2, 3, 1, 1, 2], [3, 6, 1, 1, 2], [], [4, 4, 2, 1, 1], [1, 1, 1, 1, 2]],
  #[[], [2, 2, 4, 1, 2], [1, 2, 4, 1, 1], [], [2, 3, 2, 1, 2], [3, 2, 1, 1, 1], [], [4, 4, 1, 1, 1], [1, 5, 1, 1, 2], [], [4, 1, 1, 1, 2], [3, 1, 4, 1, 1], [], [2, 1, 1, 2, 1], [3, 4, 1, 1, 2], [], [6, 1, 1, 2, 1], [1, 3, 1, 2, 1], [], [4, 1, 2, 1, 2], [1, 2, 1, 1, 1], [], [2, 1, 2, 2, 2], [3, 4, 2, 2, 1], [], [6, 3, 1, 1, 1], [1, 1, 1, 2, 2]],
  #[[], [2, 2, 2, 1, 1], [1, 2, 4, 2, 2], [], [2, 3, 2, 2, 1], [5, 1, 1, 2, 2], [], [4, 2, 6, 1, 1], [1, 5, 1, 2, 1], [], [2, 2, 1, 4, 1], [3, 3, 1, 1, 2], [], [2, 1, 1, 3, 1], [3, 2, 2, 4, 2], [], [4, 2, 1, 1, 1], [1, 1, 2, 2, 1], [], [4, 1, 2, 2, 1], [3, 1, 3, 1, 1], [], [2, 3, 1, 2, 1], [5, 1, 2, 3, 1], [], [4, 4, 2, 2, 1], [1, 1, 3, 2, 2]],
  #[[], [2, 4, 1, 2, 2], [1, 4, 1, 1, 2], [], [2, 5, 3, 1, 1], [3, 2, 1, 2, 2], [], [4, 2, 4, 1, 2], [5, 2, 1, 1, 1], [], [4, 1, 1, 2, 1], [1, 4, 2, 1, 2], [], [2, 1, 3, 2, 2], [3, 2, 4, 2, 2], [], [4, 2, 1, 4, 1], [1, 1, 2, 1, 2], [], [4, 3, 1, 2, 1], [1, 2, 3, 1, 1], [], [2, 1, 2, 3, 1], [3, 4, 2, 1, 2], [], [6, 3, 1, 2, 1], [1, 1, 1, 1, 1]],
  #[[], [2, 2, 2, 2, 2], [1, 2, 2, 4, 1], [], [2, 5, 1, 1, 1], [3, 2, 1, 1, 2], [], [4, 2, 2, 1, 2], [1, 3, 2, 1, 1], [], [2, 2, 1, 1, 2], [1, 4, 2, 2, 1], [], [2, 1, 1, 4, 2], [3, 2, 2, 1, 2], [], [4, 2, 3, 2, 1], [1, 3, 1, 2, 2], [], [4, 1, 2, 1, 1], [1, 2, 1, 1, 2], [], [2, 1, 2, 4, 2], [5, 1, 2, 2, 2], [], [6, 1, 2, 3, 2], [1, 1, 3, 1, 2]],
  #[[], [2, 2, 2, 1, 2], [1, 4, 1, 2, 1], [], [2, 3, 2, 2, 2], [3, 2, 3, 2, 1], [], [4, 4, 1, 2, 1], [1, 3, 4, 2, 2], [], [2, 2, 3, 1, 2], [3, 1, 2, 1, 1], [], [2, 1, 1, 3, 2], [3, 2, 2, 2, 1], [], [4, 2, 1, 3, 2], [1, 1, 4, 1, 2], [], [2, 4, 2, 2, 2], [1, 2, 3, 2, 2], [], [2, 1, 6, 1, 1], [5, 3, 1, 1, 2], [], [6, 1, 4, 1, 1], [1, 1, 5, 1, 2]],
  #[[], [2, 2, 4, 2, 1], [1, 2, 2, 1, 2], [], [2, 3, 6, 1, 1], [3, 2, 1, 2, 1], [], [4, 2, 2, 4, 1], [1, 3, 2, 4, 1], [], [2, 2, 3, 2, 1], [1, 4, 2, 1, 1], [], [2, 1, 5, 1, 1], [3, 4, 3, 1, 1], [], [4, 2, 3, 1, 2], [1, 3, 1, 1, 2], [], [2, 6, 1, 1, 2], [1, 2, 3, 1, 2], [], [2, 1, 2, 1, 1], [3, 4, 2, 1, 1], [], [6, 1, 4, 2, 1], [1, 1, 1, 3, 2]],
  #[[], [2, 2, 2, 2, 1], [1, 2, 4, 1, 2], [], [2, 5, 1, 1, 2], [5, 1, 1, 1, 2], [], [4, 2, 2, 3, 2], [1, 3, 2, 1, 2], [], [2, 2, 1, 1, 1], [3, 1, 2, 2, 2], [], [2, 1, 1, 2, 2], [3, 4, 1, 1, 1], [], [6, 1, 1, 2, 2], [1, 1, 4, 2, 1], [], [4, 1, 2, 3, 2], [3, 1, 1, 1, 2], [], [2, 1, 4, 1, 1], [5, 1, 2, 2, 1], [], [6, 1, 2, 1, 2], [1, 1, 1, 2, 1]],
  #[[], [2, 4, 1, 1, 2], [1, 2, 4, 2, 1], [], [2, 3, 4, 1, 2], [5, 1, 1, 2, 1], [], [4, 4, 1, 2, 2], [1, 3, 4, 2, 1], [], [2, 2, 1, 2, 1], [3, 1, 2, 1, 2], [], [2, 1, 1, 1, 1], [3, 2, 2, 2, 2], [], [4, 2, 1, 3, 1], [1, 1, 2, 2, 2], [], [2, 4, 2, 2, 1], [1, 2, 3, 2, 1], [], [2, 1, 4, 2, 2], [5, 3, 1, 1, 1], [], [6, 1, 2, 2, 2], [1, 1, 3, 2, 1]],
  #[[], [2, 4, 1, 2, 1], [1, 2, 2, 1, 1], [], [2, 5, 1, 2, 2], [3, 2, 1, 4, 2], [], [4, 2, 4, 1, 1], [1, 3, 2, 2, 1], [], [4, 1, 1, 2, 2], [3, 1, 4, 2, 1], [], [2, 1, 5, 1, 2], [3, 2, 6, 1, 1], [], [4, 2, 3, 1, 1], [1, 1, 2, 1, 1], [], [2, 6, 1, 1, 1], [1, 2, 1, 4, 1], [], [2, 3, 1, 1, 2], [3, 6, 1, 1, 2], [], [4, 4, 2, 1, 1], [1, 1, 1, 3, 1]],
  #[[], [2, 2, 2, 4, 2], [1, 2, 2, 2, 1], [], [2, 3, 2, 1, 2], [3, 2, 1, 1, 1], [], [4, 2, 2, 1, 1], [1, 3, 2, 3, 2], [], [2, 2, 1, 3, 2], [3, 1, 2, 2, 1], [], [2, 1, 3, 1, 1], [3, 4, 1, 1, 2], [], [6, 1, 1, 2, 1], [1, 3, 1, 2, 1], [], [4, 1, 2, 3, 1], [3, 1, 1, 1, 1], [], [2, 1, 2, 4, 1], [3, 4, 2, 2, 1], [], [6, 1, 2, 1, 1], [1, 1, 1, 4, 1]],
  #[[], [2, 2, 2, 1, 1], [1, 4, 1, 2, 2], [], [2, 3, 2, 2, 1], [3, 2, 3, 2, 2], [], [4, 2, 4, 2, 1], [1, 5, 3, 1, 1], [], [2, 2, 1, 2, 2], [3, 3, 1, 1, 2], [], [2, 1, 1, 1, 2], [3, 2, 4, 1, 2], [], [4, 2, 1, 1, 1], [1, 1, 2, 2, 1], [], [4, 1, 4, 1, 1], [3, 1, 1, 2, 1], [], [2, 3, 1, 2, 1], [5, 1, 2, 1, 2], [], [4, 4, 2, 2, 1], [1, 1, 3, 2, 2]],
  #[[], [2, 2, 4, 2, 2], [1, 2, 2, 3, 2], [], [2, 5, 1, 2, 1], [3, 2, 1, 4, 1], [], [4, 2, 2, 4, 2], [5, 2, 1, 1, 1], [], [4, 1, 3, 1, 1], [3, 3, 1, 2, 1], [], [2, 1, 3, 2, 2], [3, 4, 1, 2, 2], [], [4, 2, 1, 2, 2], [1, 1, 2, 3, 1], [], [2, 4, 2, 1, 2], [1, 2, 1, 2, 1], [], [2, 1, 2, 1, 2], [5, 3, 1, 2, 1], [], [4, 4, 2, 1, 2], [1, 1, 1, 1, 3]],
  #[[], [2, 2, 2, 4, 1], [1, 2, 2, 2, 2], [], [2, 3, 2, 1, 1], [3, 2, 1, 1, 2], [], [4, 2, 2, 1, 2], [1, 5, 1, 1, 1], [], [2, 2, 1, 1, 2], [1, 4, 4, 1, 1], [], [2, 1, 3, 1, 2], [3, 2, 2, 1, 2], [], [4, 2, 3, 2, 1], [1, 3, 1, 2, 2], [], [4, 1, 2, 1, 1], [1, 2, 1, 1, 2], [], [2, 1, 4, 1, 2], [3, 4, 2, 2, 2], [], [6, 3, 1, 1, 2], [1, 1, 1, 4, 2]],
  #[[], [2, 2, 2, 1, 2], [1, 4, 3, 1, 1], [], [2, 3, 2, 4, 1], [3, 2, 3, 2, 1], [], [4, 4, 3, 1, 1], [1, 5, 1, 2, 2], [], [2, 2, 3, 1, 2], [3, 1, 2, 1, 1], [], [2, 1, 1, 3, 2], [3, 2, 2, 2, 1], [], [6, 1, 1, 1, 2], [1, 1, 2, 4, 2], [], [4, 1, 2, 2, 2], [3, 1, 1, 2, 2], [], [2, 1, 4, 2, 1], [5, 1, 2, 3, 2], [], [6, 1, 2, 2, 1], [1, 1, 3, 4, 2]],
  #[[], [2, 2, 4, 2, 1], [1, 2, 2, 1, 2], [], [2, 3, 4, 2, 1], [3, 2, 1, 2, 1], [], [4, 2, 2, 2, 2], [1, 3, 2, 2, 2], [], [2, 2, 3, 2, 1], [1, 4, 2, 1, 1], [], [2, 1, 3, 2, 1], [3, 4, 1, 2, 1], [], [4, 2, 1, 4, 2], [1, 1, 2, 3, 2], [], [4, 1, 4, 2, 1], [1, 2, 3, 1, 2], [], [2, 1, 2, 1, 1], [3, 6, 1, 1, 1], [], [4, 6, 1, 1, 2], [1, 1, 1, 3, 2]],
  #[[], [2, 2, 2, 2, 1], [1, 2, 4, 1, 2], [], [2, 3, 2, 3, 2], [3, 2, 1, 3, 2], [], [4, 4, 1, 1, 2], [1, 3, 2, 3, 1], [], [4, 1, 1, 1, 1], [1, 4, 2, 2, 2], [], [2, 1, 1, 4, 1], [3, 2, 2, 1, 1], [], [4, 2, 3, 2, 2], [1, 1, 6, 1, 1], [], [4, 3, 1, 1, 2], [3, 1, 1, 1, 2], [], [2, 1, 2, 2, 1], [5, 1, 4, 1, 1], [], [6, 1, 2, 1, 2], [1, 1, 1, 2, 1]],
  #[[], [2, 2, 2, 3, 2], [1, 2, 4, 2, 1], [], [6, 2, 1, 1, 1], [5, 1, 3, 1, 1], [], [4, 4, 1, 2, 2], [1, 3, 6, 1, 1], [], [2, 2, 1, 2, 1], [3, 1, 2, 1, 2], [], [2, 1, 1, 1, 3], [3, 2, 2, 4, 1], [], [4, 2, 1, 1, 2], [1, 1, 2, 2, 2], [], [2, 4, 4, 1, 1], [1, 2, 3, 2, 1], [], [2, 3, 1, 2, 2], [5, 1, 2, 1, 1], [], [4, 4, 2, 2, 2], [1, 1, 5, 1, 1]],
  #[[], [2, 4, 3, 1, 1], [1, 4, 1, 1, 1], [], [2, 5, 1, 2, 2], [3, 2, 3, 1, 2], [], [4, 2, 2, 2, 1], [1, 3, 4, 1, 1], [], [4, 1, 1, 2, 2], [1, 6, 1, 1, 2], [], [2, 1, 3, 4, 2], [3, 2, 4, 2, 1], [], [4, 2, 1, 2, 1], [1, 1, 2, 1, 1], [], [2, 4, 2, 1, 1], [1, 2, 1, 2, 2], [], [2, 1, 2, 3, 2], [5, 1, 4, 2, 1], [], [4, 6, 1, 1, 1], [1, 1, 1, 1, 2]],
  #[[], [2, 2, 4, 1, 2], [1, 2, 2, 2, 1], [], [2, 3, 2, 3, 1], [5, 1, 1, 1, 1], [], [4, 2, 2, 1, 1], [1, 5, 1, 1, 2], [], [4, 1, 1, 1, 2], [3, 1, 2, 2, 1], [], [2, 1, 1, 2, 1], [3, 2, 2, 3, 2], [], [6, 1, 3, 1, 1], [1, 3, 3, 1, 1], [], [4, 1, 2, 1, 2], [1, 2, 1, 1, 1], [], [2, 1, 2, 2, 2], [3, 4, 4, 1, 1], [], [6, 1, 2, 1, 1], [1, 1, 1, 2, 2]],
  #[[], [2, 4, 1, 1, 1], [1, 4, 1, 2, 2], [], [2, 3, 4, 1, 1], [5, 1, 1, 2, 2], [], [4, 2, 4, 2, 1], [1, 5, 1, 2, 1], [], [2, 2, 1, 2, 2], [3, 1, 2, 3, 2], [], [2, 1, 1, 1, 2], [3, 2, 4, 1, 2], [], [6, 1, 1, 1, 1], [1, 1, 4, 1, 1], [], [4, 1, 2, 2, 1], [3, 1, 1, 2, 1], [], [2, 3, 3, 1, 1], [5, 1, 2, 1, 2], [], [4, 4, 4, 1, 1], [1, 1, 3, 4, 1]],
  #[[], [2, 4, 1, 2, 2], [1, 4, 1, 1, 2], [], [2, 5, 1, 2, 1], [3, 2, 1, 2, 2], [], [4, 2, 4, 1, 2], [1, 3, 4, 1, 2], [], [4, 1, 1, 2, 1], [1, 4, 2, 1, 2], [], [2, 1, 3, 4, 1], [3, 4, 1, 2, 2], [], [4, 2, 1, 2, 2], [1, 1, 2, 1, 2], [], [2, 4, 2, 1, 2], [1, 2, 1, 2, 1], [], [2, 1, 2, 1, 2], [3, 4, 2, 1, 2], [], [4, 4, 2, 1, 2], [1, 1, 1, 1, 1]]
]


private def lookup5 (r : ℕ) : List ℕ :=
  (tbl5.getD (r / 27) #[]).getD (r % 27) []

private def checkBs (len cap : ℕ) (req : Bool) (bs : List ℕ) (r : ℕ) : Bool :=
  decide (bs.length = len) && decide (bs.sum ≤ cap) && validList req bs r

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)

private lemma allPow2_spec (f : ℕ → Bool) (d lo : ℕ) (h : allPow2 f d lo = true)
    (i : ℕ) (hi : i < 2 ^ d) : f (lo + i) = true := by
  induction d generalizing lo i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [allPow2] using h
  | succ d ih =>
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : i < 2 ^ d
    · exact ih lo h.1 i hlt
    · have hhi : i - 2 ^ d < 2 ^ d := by rw [pow_succ] at hi; omega
      have h2 := ih (lo + 2 ^ d) h.2 (i - 2 ^ d) hhi
      rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)] at h2

private lemma ok_tbl1 : allPow2 (fun r => decide (3 ≤ r) || decide (r % 3 = 0) || checkBs 1 2 false (tbl1.getD r []) r) 2 0 = true := by decide
private lemma ok_tbl2 : allPow2 (fun r => decide (9 ≤ r) || decide (r % 3 = 0) || checkBs 2 6 false (tbl2.getD r []) r) 4 0 = true := by decide
private lemma ok_tbl3 : allPow2 (fun r => decide (27 ≤ r) || decide (r % 3 = 0) || checkBs 3 9 false (tbl3.getD r []) r) 5 0 = true := by decide
private lemma ok_tbl4 : allPow2 (fun r => decide (81 ≤ r) || decide (r % 3 = 0) || checkBs 4 11 false (tbl4.getD r []) r) 7 0 = true := by decide
private lemma ok_tbl5 : allPow2 (fun r => decide (729 ≤ r) || decide (r % 3 = 0) || checkBs 5 14 true (lookup5 r) r) 10 0 = true := by decide

private lemma checkBs_of_allPow2 (len cap M d : ℕ) (req : Bool) (lk : ℕ → List ℕ)
    (hM : M ≤ 2 ^ d)
    (hall : allPow2 (fun r => decide (M ≤ r) || decide (r % 3 = 0) || checkBs len cap req (lk r) r) d 0 = true)
    (r : ℕ) (hr : r < M) (h3 : r % 3 ≠ 0) : checkBs len cap req (lk r) r = true := by
  have h := allPow2_spec _ d 0 hall r (lt_of_lt_of_le hr hM)
  simp only [Nat.zero_add, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (hge | h0) | hok
  · omega
  · exact absurd h0 h3
  · exact hok

private lemma exists_block5 (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ bs : List ℕ, bs.length = 5 ∧ bs.sum ≤ 14 ∧ validList true bs z = true := by
  have hlt : z % 729 < 729 := Nat.mod_lt z (by decide)
  have hmod3 : (z % 729) % 3 ≠ 0 := by omega
  have hok := checkBs_of_allPow2 5 14 729 10 true lookup5 (by decide) ok_tbl5 (z % 729) hlt hmod3
  set bs : List ℕ := lookup5 (z % 729)
  simp only [checkBs, Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨bs, hok.1.1, hok.1.2, ?_⟩
  have hdiv : z = z % 729 + 3 ^ (bs.length + 1) * (z / 729) := by
    rw [hok.1.1]; omega
  rw [hdiv, validList_mod_true]
  exact hok.2

private lemma exists_blocks5 (a z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ bs : List ℕ, bs.length = 5 * a ∧ bs.sum ≤ 14 * a ∧ validList true bs z = true := by
  induction a generalizing z with
  | zero => exact ⟨[], rfl, by simp, by simp [validList, hz]⟩
  | succ a ih =>
    obtain ⟨bs1, hlen1, hsum1, hv1⟩ := exists_block5 z hz
    have hz1 : applyList bs1 z % 3 ≠ 0 := applyList_last_unit bs1 z hv1
    obtain ⟨bs2, hlen2, hsum2, hv2⟩ := ih (applyList bs1 z) hz1
    refine ⟨bs1 ++ bs2, ?_, ?_, validList_append bs1 bs2 true z hv1 hv2⟩
    · simp [List.length_append, hlen1, hlen2]; omega
    · simp [List.sum_append]; omega

private def remCap : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 6
  | 3 => 9
  | _ => 11

private lemma exists_rem (r z : ℕ) (hr : r < 5) (hz : z % 3 ≠ 0) :
    ∃ bs : List ℕ, bs.length = r ∧ bs.sum ≤ remCap r ∧ validList false bs z = true := by
  match r with
  | 0 => exact ⟨[], rfl, by simp [remCap], rfl⟩
  | 1 =>
    have hok := checkBs_of_allPow2 1 2 3 2 false (fun i => tbl1.getD i []) (by decide) ok_tbl1 (z % 3) (Nat.mod_lt z (by decide)) (by rw [Nat.mod_mod]; exact hz)
    set bs : List ℕ := tbl1.getD (z % 3) []
    simp only [checkBs, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨bs, hok.1.1, hok.1.2, ?_⟩
    have hdiv : z = z % 3 + 3 ^ bs.length * (z / 3) := by rw [hok.1.1]; omega
    rw [hdiv, validList_mod_false]; exact hok.2
  | 2 =>
    have hok := checkBs_of_allPow2 2 6 9 4 false (fun i => tbl2.getD i []) (by decide) ok_tbl2 (z % 9) (Nat.mod_lt z (by decide)) (by omega)
    set bs : List ℕ := tbl2.getD (z % 9) []
    simp only [checkBs, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨bs, hok.1.1, hok.1.2, ?_⟩
    have hdiv : z = z % 9 + 3 ^ bs.length * (z / 9) := by rw [hok.1.1]; omega
    rw [hdiv, validList_mod_false]; exact hok.2
  | 3 =>
    have hok := checkBs_of_allPow2 3 9 27 5 false (fun i => tbl3.getD i []) (by decide) ok_tbl3 (z % 27) (Nat.mod_lt z (by decide)) (by omega)
    set bs : List ℕ := tbl3.getD (z % 27) []
    simp only [checkBs, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨bs, hok.1.1, hok.1.2, ?_⟩
    have hdiv : z = z % 27 + 3 ^ bs.length * (z / 27) := by rw [hok.1.1]; omega
    rw [hdiv, validList_mod_false]; exact hok.2
  | 4 =>
    have hok := checkBs_of_allPow2 4 11 81 7 false (fun i => tbl4.getD i []) (by decide) ok_tbl4 (z % 81) (Nat.mod_lt z (by decide)) (by omega)
    set bs : List ℕ := tbl4.getD (z % 81) []
    simp only [checkBs, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨bs, hok.1.1, hok.1.2, ?_⟩
    have hdiv : z = z % 81 + 3 ^ bs.length * (z / 81) := by rw [hok.1.1]; omega
    rw [hdiv, validList_mod_false]; exact hok.2
  | r + 5 => omega

theorem Conjectures.Collatz.GapCover : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let N : ℕ → ℕ → ℕ := fun n y : ℕ => ((I n).filter (fun x : ℕ => (Tn n x : ℕ) = y)).card; ∀ n k y : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → 14 * k ≤ 5 * n → 0 < N n y)) := by
  classical
  dsimp only
  intro n k y hk hlo hhi hy hbudget
  set a : ℕ := k / 5
  set r : ℕ := k % 5
  have hkr : k = 5 * a + r := by omega
  have hrlt : r < 5 := Nat.mod_lt k (by decide)
  obtain ⟨bs1, hlen1, hsum1, hv1⟩ := exists_blocks5 a y hy
  have hy1 : applyList bs1 y % 3 ≠ 0 := applyList_last_unit bs1 y hv1
  obtain ⟨bs2, hlen2, hsum2, hv2⟩ := exists_rem r (applyList bs1 y) hrlt hy1
  set bs : List ℕ := bs1 ++ bs2
  have hlen : bs.length = k := by simp [bs, List.length_append, hlen1, hlen2, hkr]
  have hv : validList false bs y = true := validList_append bs1 bs2 false y hv1 hv2
  have hsum : bs.sum ≤ n := by
    have hba : bs.sum = bs1.sum + bs2.sum := List.sum_append
    have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr5 with hr | hr | hr | hr | hr <;> (rw [hr] at hsum2 hkr; simp only [remCap] at hsum2; omega)
  have hbd := applyList_bounds bs false y 1 hv (by simpa [hlen] using hlo) (by simpa [hlen] using hhi)
  simp only [one_mul, mul_one] at hbd
  set B : ℕ := bs.sum
  set z : ℕ := applyList bs y
  set x : ℕ := 2 ^ (n - B) * z
  apply Finset.card_pos.mpr
  refine ⟨x, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · calc 2 ^ n = 2 ^ ((n - B) + B) := by rw [Nat.sub_add_cancel hsum]
      _ = 2 ^ (n - B) * 2 ^ B := pow_add 2 (n - B) B
      _ ≤ 2 ^ (n - B) * z := Nat.mul_le_mul_left _ (le_of_lt hbd.1)
  · calc x = 2 ^ (n - B) * z := rfl
      _ < 2 ^ (n - B) * (2 * 2 ^ B) := Nat.mul_lt_mul_of_pos_left hbd.2 (Nat.pow_pos (by decide))
      _ = 2 ^ (n + 1) := by
          have h1 : 2 ^ (n - B) * (2 * 2 ^ B) = 2 ^ ((n - B) + B) * 2 := by
            rw [pow_add]; ac_rfl
          rw [h1, Nat.sub_add_cancel hsum, pow_succ]
  · change iterT n x = y
    have hsplit : n = B + (n - B) := by omega
    conv_lhs => rw [hsplit]
    rw [iterT_add, iterT_pow_two_mul (n - B) z]
    exact iterT_applyList bs false y hv
