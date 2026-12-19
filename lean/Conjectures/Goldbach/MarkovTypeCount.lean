import Mathlib

/-!
# Markov-Type Counting and Zero-Loss Collatz-Wielandt Dyadic Shell Bounds

Reusable pure-Mathlib formalization of:
1. Sub-row-stochastic matrix power trace bounds on `ℝ≥0` (`rowSubStoch_pow_sum`, `trace_rowSubStoch_le`).
2. Exact closed-walk expansion of `Matrix.trace (T ^ L)` on `ℝ≥0` (`pow_apply_eq_sum_walks`,
   `trace_pow_eq_sum_closed_walks`, `sum_closed_walks_le_trace_pow`).
3. Sharp finite-order `FinOrderCert b J` word counting with zero polynomial type-count loss
   (`word_count_of_finOrderCert`, `word_count_rpow_of_finOrderCert_16`).
4. Full order-`J` Markov-type histogram and union bound (`hist_card_le`, `card_words_of_hist_le`,
   `markov_type_count`).
5. Dyadic-shell odd-part uniqueness and base-16 rational word separation
   (`oddPart_unique_in_dyadic_shell`, `base16Word_inj`, `fracBase16_div_ne`), yielding the
   parameterized dyadic-shell bad-denominator sparsity theorem `hshell_of_finOrderCert_16`
   and the top-level theorem `Conjectures.Goldbach.MarkovTypeCount`.
-/

open scoped BigOperators NNReal

namespace Conjectures.Goldbach.MarkovTypeCount_aux

/-! ### 0. Helper lemmas for `Nat.mod` and de Bruijn shifts -/

lemma nat_mod_lt (a : ℕ) {b : ℕ} (hb : 0 < b) : Nat.mod a b < b :=
  Nat.mod_lt a hb

lemma nat_mod_eq_of_lt {a b : ℕ} (h : a < b) : Nat.mod a b = a :=
  Nat.mod_eq_of_lt h

lemma nat_mod_self (a : ℕ) : Nat.mod a a = 0 :=
  Nat.mod_self a

lemma nat_add_mod_right (a b : ℕ) : Nat.mod (a + b) b = Nat.mod a b :=
  Nat.add_mod_right a b

lemma nat_mod_add_mod (a b c : ℕ) : Nat.mod (Nat.mod a b + c) b = Nat.mod (a + c) b :=
  Nat.mod_add_mod a b c

lemma nat_div_add_mod (a b : ℕ) : b * (a / b) + Nat.mod a b = a :=
  Nat.div_add_mod a b

/-- De Bruijn shift of a length-`J` symbol block `a` by next symbol `x`. -/
def shiftJ {b J : ℕ} (a : Fin J → Fin b) (x : Fin b) : Fin J → Fin b :=
  fun i => if h : i.val + 1 < J then a ⟨i.val + 1, h⟩ else x

/-- Finite-order integer Collatz-Wielandt certificate in alphabet size `b` and order `J`.
The rational transfer matrix entries are `N a x / 2 ^ MB`, the positive eigenvector is `w`,
and the spectral radius upper bound is `ρnum / ρden`. -/
structure FinOrderCert (b J : ℕ) where
  MB : ℕ
  N : (Fin J → Fin b) → Fin b → ℕ
  w : (Fin J → Fin b) → ℕ
  ρnum : ℕ
  ρden : ℕ
  wpos : ∀ a, 0 < w a
  cw : ∀ a : Fin J → Fin b,
    (∑ x : Fin b, (N a x * w (shiftJ a x) : ℕ)) * (ρden : ℕ) ≤ (ρnum : ℕ) * (w a : ℕ) * (2 ^ MB : ℕ)

/-! ### 1. Sub-row-stochastic matrix powers and trace bound -/

theorem rowSubStoch_pow_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ≥0)
    (hT : ∀ a, ∑ b, T a b ≤ 1) (L : ℕ) (a : ι) : ∑ b, (T ^ L) a b ≤ 1 := by
  induction L generalizing a with
  | zero => simp [Matrix.one_apply]
  | succ L ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ c, ∑ b, (T ^ L) a c * T c b
        = ∑ c, (T ^ L) a c * ∑ b, T c b := Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ c, (T ^ L) a c * 1 :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hT c) zero_le
      _ = ∑ c, (T ^ L) a c := Finset.sum_congr rfl fun _ _ => mul_one _
      _ ≤ 1 := ih a

theorem trace_rowSubStoch_le {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ≥0)
    (hT : ∀ a, ∑ b, T a b ≤ 1) (L : ℕ) : Matrix.trace (T ^ L) ≤ Nat.card ι := by
  show (∑ a, (T ^ L) a a) ≤ Nat.card ι
  calc ∑ a, (T ^ L) a a
      ≤ ∑ a, ∑ b, (T ^ L) a b :=
        Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (f := fun b => (T ^ L) a b) (fun _ _ => zero_le) (Finset.mem_univ a)
    _ ≤ ∑ _a : ι, (1 : ℝ≥0) := Finset.sum_le_sum fun a _ => rowSubStoch_pow_sum T hT L a
    _ = Nat.card ι := by
        rw [Finset.sum_const, Finset.card_univ, Nat.smul_one_eq_cast, Nat.card_eq_fintype_card]

theorem hist_card_le {ι : Type*} [Fintype ι] (L : ℕ) :
    Nat.card {ν : ι → ℕ // ∑ i, ν i = L} ≤ (L + 1) ^ Nat.card ι := by
  have key : ∀ (ν : {ν : ι → ℕ // ∑ i, ν i = L}) (i : ι), ν.1 i < L + 1 := by
    intro ν i
    have h : ν.1 i ≤ ∑ j, ν.1 j :=
      Finset.single_le_sum (f := fun j => ν.1 j) (fun j _ => Nat.zero_le (ν.1 j)) (Finset.mem_univ i)
    rw [ν.2] at h
    exact lt_of_le_of_lt h (Nat.lt_succ_self L)
  let f : {ν : ι → ℕ // ∑ i, ν i = L} → ι → Fin (L + 1) := fun ν i => ⟨ν.1 i, key ν i⟩
  have hf : Function.Injective f := by
    intro ν μ h
    have hv : ∀ i, ν.1 i = μ.1 i := fun i => congrArg Fin.val (congrFun h i)
    exact Subtype.ext (funext hv)
  refine le_trans (Nat.card_le_card_of_injective f hf) ?_
  rw [Nat.card_fun, Nat.card_fin]

/-! ### 2. Exact walk expansion of `Matrix.trace (T ^ L)` on `ℝ≥0` -/

/-- Weight of a length-`k` walk `p : Fin (k + 1) → ι` in `T`. -/
def walkWeight {ι : Type*} (T : Matrix ι ι ℝ≥0) : ∀ k : ℕ, (Fin (k + 1) → ι) → ℝ≥0
  | 0, _ => 1
  | k + 1, p => walkWeight T k (fun i => p i.castSucc) * T (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩)

theorem pow_apply_eq_sum_walks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ≥0) : ∀ (k : ℕ) (a b : ι),
    (T ^ k) a b
      = ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 1) → ι => p 0 = a ∧ p ⟨k, Nat.lt_succ_self k⟩ = b),
          walkWeight T k p := by
  intro k
  induction k with
  | zero =>
    intro a b
    by_cases hab : a = b
    · subst hab
      have hset : Finset.univ.filter (fun p : Fin 1 → ι => p 0 = a ∧ p ⟨0, Nat.lt_succ_self 0⟩ = a)
          = {fun _ => a} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext i; fin_cases i; exact h.1
        · rintro rfl; exact ⟨rfl, rfl⟩
      rw [pow_zero, Matrix.one_apply_eq, hset, Finset.sum_singleton]
      rfl
    · have hset : Finset.univ.filter (fun p : Fin 1 → ι => p 0 = a ∧ p ⟨0, Nat.lt_succ_self 0⟩ = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ h
        exact hab (h.1.symm.trans h.2)
      rw [pow_zero, Matrix.one_apply_ne hab, hset, Finset.sum_empty]
  | succ k ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    set Snext : Finset (Fin (k + 2) → ι) :=
      Finset.univ.filter (fun q : Fin (k + 2) → ι => q 0 = a ∧ q ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = b)
    have hfib : (∑ q ∈ Snext, walkWeight T (k + 1) q)
        = ∑ c : ι, ∑ q ∈ Snext.filter (fun q => q ⟨k, by omega⟩ = c), walkWeight T (k + 1) q :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih a c, Finset.sum_mul]
    refine Finset.sum_nbij'
      (fun p => fun i : Fin (k + 2) => if h : i.val < k + 1 then p ⟨i.val, h⟩ else b)
      (fun q => fun i : Fin (k + 1) => q i.castSucc) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hp0, hpk⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simpa using hp0
      · simp
      · simpa [Nat.lt_succ_self] using hpk
    · intro q hq
      obtain ⟨hqS, hqc⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, hq0, _⟩ := Finset.mem_filter.mp hqS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0, hqc⟩
    · intro p _
      funext i
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
    · intro q hq
      obtain ⟨hqS, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, _, hqb⟩ := Finset.mem_filter.mp hqS
      funext i
      by_cases hi : i.val < k + 1
      · simp [hi]
      · have hilt : i.val < k + 2 := i.isLt
        have hieq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (show i.val = k + 1 by omega)
        subst hieq
        simp [hqb]
    · intro p hp
      obtain ⟨_, _, hpk⟩ := Finset.mem_filter.mp hp
      show walkWeight T k p * T c b
        = walkWeight T k (fun i => if h : i.val < k + 1 then p ⟨i.val, h⟩ else b)
          * T (if h : k < k + 1 then p ⟨k, h⟩ else b) (if h : k + 1 < k + 1 then p ⟨k + 1, h⟩ else b)
      have hfun : (fun i : Fin (k + 1) => if h : i.val < k + 1 then p ⟨i.val, h⟩ else b) = p := by
        funext i; simp [i.isLt]
      rw [hfun]
      simp [hpk]

theorem trace_pow_eq_sum_closed_walks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ≥0) (L : ℕ) :
    Matrix.trace (T ^ L)
      = ∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) → ι => p 0 = p ⟨L, Nat.lt_succ_self L⟩),
          walkWeight T L p := by
  show (∑ a : ι, (T ^ L) a a) = _
  set Sclosed : Finset (Fin (L + 1) → ι) :=
    Finset.univ.filter (fun p : Fin (L + 1) → ι => p 0 = p ⟨L, Nat.lt_succ_self L⟩)
  have hfib : (∑ p ∈ Sclosed, walkWeight T L p)
      = ∑ a : ι, ∑ p ∈ Sclosed.filter (fun p => p 0 = a), walkWeight T L p :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pow_apply_eq_sum_walks T L a a]
  congr 1
  ext p
  simp only [Sclosed, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm.trans h2⟩

/-- Close a cyclic sequence `u : Fin L → ι` into a walk `Fin (L + 1) → ι`. -/
def closeWalk {ι : Type*} {L : ℕ} (hL : 0 < L) (u : Fin L → ι) : Fin (L + 1) → ι :=
  fun i => u ⟨Nat.mod i.val L, nat_mod_lt _ hL⟩

theorem closeWalk_injective {ι : Type*} {L : ℕ} (hL : 0 < L) :
    Function.Injective (closeWalk (ι := ι) hL) := by
  intro u v h
  funext i
  have hi := congrFun h i.castSucc
  simpa [closeWalk, nat_mod_eq_of_lt i.isLt] using hi

theorem walkWeight_closeWalk {ι : Type*} (T : Matrix ι ι ℝ≥0) {L : ℕ} (hL : 0 < L) (u : Fin L → ι) :
    walkWeight T L (closeWalk hL u)
      = ∏ i : Fin L, T (u i) (u ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) := by
  have haux : ∀ m : ℕ,
      walkWeight T m (fun i : Fin (m + 1) => u ⟨Nat.mod i.val L, nat_mod_lt _ hL⟩)
        = ∏ j ∈ Finset.range m,
            T (u ⟨Nat.mod j L, nat_mod_lt _ hL⟩) (u ⟨Nat.mod (j + 1) L, nat_mod_lt _ hL⟩) := by
    intro m
    induction m with
    | zero => simp [walkWeight]
    | succ m ih =>
      rw [walkWeight, Finset.prod_range_succ, ← ih]
      rfl
  have h1 := haux L
  change walkWeight T L (fun i : Fin (L + 1) => u ⟨Nat.mod i.val L, nat_mod_lt _ hL⟩) = _
  rw [h1, ← Fin.prod_univ_eq_prod_range
    (fun j => T (u ⟨Nat.mod j L, nat_mod_lt _ hL⟩) (u ⟨Nat.mod (j + 1) L, nat_mod_lt _ hL⟩))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [nat_mod_eq_of_lt i.isLt]

/-- Any injective family of cyclic walks of length `L` has total weight `≤ Matrix.trace (T ^ L)`. -/
theorem sum_closed_walks_le_trace_pow {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ≥0) {L : ℕ} (hL : 0 < L) (S : Finset α) (u : α → Fin L → ι)
    (hu : Function.Injective u) :
    ∑ w ∈ S, ∏ i : Fin L, T (u w i) (u w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩)
      ≤ Matrix.trace (T ^ L) := by
  classical
  rw [trace_pow_eq_sum_closed_walks]
  have hinj : Function.Injective (fun w => closeWalk hL (u w)) :=
    (closeWalk_injective hL).comp hu
  have hsub : S.image (fun w => closeWalk hL (u w))
      ⊆ Finset.univ.filter (fun p : Fin (L + 1) → ι => p 0 = p ⟨L, Nat.lt_succ_self L⟩) := by
    intro p hp
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [closeWalk, Fin.val_zero, nat_mod_eq_of_lt hL, nat_mod_self]
  calc ∑ w ∈ S, ∏ i : Fin L, T (u w i) (u w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩)
      = ∑ w ∈ S, walkWeight T L (closeWalk hL (u w)) :=
        Finset.sum_congr rfl fun w _ => (walkWeight_closeWalk T hL (u w)).symm
    _ = ∑ p ∈ S.image (fun w => closeWalk hL (u w)), walkWeight T L p :=
        (Finset.sum_image (fun a _ b _ h => hinj h)).symm
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) → ι => p 0 = p ⟨L, Nat.lt_succ_self L⟩),
          walkWeight T L p :=
        Finset.sum_le_sum_of_subset hsub

/-! ### 3. De Bruijn context and next-symbol encoding of cyclic words -/

/-- Length-`J` context starting at cyclic position `i` in `w : Fin L → Fin b`. -/
def ctx {b J L : ℕ} (hL : 0 < L) (w : Fin L → Fin b) (i : Fin L) : Fin J → Fin b :=
  fun k => w ⟨Nat.mod (i.val + k.val) L, nat_mod_lt _ hL⟩

/-- Next symbol at cyclic position `i + J` in `w : Fin L → Fin b`. -/
def nxt {b J L : ℕ} (hL : 0 < L) (w : Fin L → Fin b) (i : Fin L) : Fin b :=
  w ⟨Nat.mod (i.val + J) L, nat_mod_lt _ hL⟩

theorem ctx_succ_eq_shiftJ {b J L : ℕ} (hL : 0 < L) (w : Fin L → Fin b) (i : Fin L) :
    ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩
      = shiftJ (ctx (J := J) hL w i) (nxt (J := J) hL w i) := by
  funext k
  unfold ctx nxt shiftJ
  by_cases hk : k.val + 1 < J
  · simp only [hk, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    rw [nat_mod_add_mod, show i.val + 1 + k.val = i.val + (k.val + 1) by omega]
  · simp only [hk, ↓reduceDIte]
    have hkeq : k.val + 1 = J := by omega
    congr 1
    apply Fin.ext
    dsimp only
    rw [nat_mod_add_mod, show i.val + 1 + k.val = i.val + J by omega]

theorem ctx_injective {b J L : ℕ} (hJ : 1 ≤ J) (hL : 0 < L) :
    Function.Injective (ctx (b := b) (J := J) hL) := by
  intro w₁ w₂ h
  funext i
  have hi := congrFun (congrFun h i) ⟨0, by omega⟩
  simpa [ctx, nat_mod_eq_of_lt i.isLt] using hi

/-! ### 4. Direct sharp word-count bound from `FinOrderCert` -/

/-- Sharp direct `FinOrderCert` counting theorem with zero polynomial type-count loss.
Given a `cert : FinOrderCert b J` with `B a x = N a x / 2 ^ MB`, positive eigenvector `w`,
and spectral radius bound `ρ = ρnum / ρden`, if `exp (t * F a x) ≤ B a x` for all `(a, x)`,
then the number of cyclic words `w : Fin L → Fin b` with `L * L_thresh ≤ ∑ i, F (ctx w i) (nxt w i)`
is at most `b ^ J * (ρ / exp (t * L_thresh)) ^ L`. -/
theorem word_count_of_finOrderCert {b J L : ℕ} (hJ : 1 ≤ J) (hL : 0 < L)
    (cert : FinOrderCert b J)
    (hρnum : 0 < cert.ρnum) (hρden : 0 < cert.ρden)
    (F : (Fin J → Fin b) → Fin b → ℝ) (t L_thresh : ℝ) (ht : 0 ≤ t)
    (hF : ∀ a x, Real.exp (t * F a x) ≤ (cert.N a x : ℝ) / ((2 ^ cert.MB : ℕ) : ℝ)) :
    ((Finset.univ.filter (fun w : Fin L → Fin b =>
        (L : ℝ) * L_thresh ≤ ∑ i : Fin L, F (ctx (J := J) hL w i) (nxt (J := J) hL w i))).card : ℝ)
      ≤ ((b ^ J : ℕ) : ℝ) * (((cert.ρnum : ℝ) / (cert.ρden : ℝ)) / Real.exp (t * L_thresh)) ^ L := by
  classical
  set ρR : ℝ := (cert.ρnum : ℝ) / (cert.ρden : ℝ)
  have hρpos : 0 < ρR := div_pos (by exact_mod_cast hρnum) (by exact_mod_cast hρden)
  have hMBpos : (0 : ℝ) < ((2 ^ cert.MB : ℕ) : ℝ) := by positivity
  let ρ : ℝ≥0 := ⟨ρR, hρpos.le⟩
  let Bval (a : Fin J → Fin b) (x : Fin b) : ℝ≥0 :=
    (cert.N a x : ℝ≥0) / ((2 ^ cert.MB : ℕ) : ℝ≥0)
  let T : Matrix (Fin J → Fin b) (Fin J → Fin b) ℝ≥0 :=
    fun a a' =>
      ∑ x ∈ Finset.univ.filter (fun x : Fin b => shiftJ a x = a'),
        Bval a x * (cert.w a' : ℝ≥0) / (ρ * (cert.w a : ℝ≥0))
  have hsub : ∀ a, ∑ a', T a a' ≤ 1 := by
    intro a
    rw [← NNReal.coe_le_coe]
    have hwa : (0 : ℝ) < (cert.w a : ℝ) := by exact_mod_cast cert.wpos a
    have hden_pos : (0 : ℝ) < ρR * (cert.w a : ℝ) := mul_pos hρpos hwa
    have hfib : (∑ a' : Fin J → Fin b,
          ∑ x ∈ Finset.univ.filter (fun x : Fin b => shiftJ a x = a'),
            ((cert.N a x : ℝ) / ((2 ^ cert.MB : ℕ) : ℝ)) * (cert.w a' : ℝ) / (ρR * (cert.w a : ℝ)))
        = ∑ x : Fin b,
            ((cert.N a x : ℝ) / ((2 ^ cert.MB : ℕ) : ℝ))
              * (cert.w (shiftJ a x) : ℝ) / (ρR * (cert.w a : ℝ)) := by
      have h1 : ∀ a', (∑ x ∈ Finset.univ.filter (fun x : Fin b => shiftJ a x = a'),
            ((cert.N a x : ℝ) / ((2 ^ cert.MB : ℕ) : ℝ)) * (cert.w a' : ℝ) / (ρR * (cert.w a : ℝ)))
          = ∑ x ∈ Finset.univ.filter (fun x : Fin b => shiftJ a x = a'),
              ((cert.N a x : ℝ) / ((2 ^ cert.MB : ℕ) : ℝ))
                * (cert.w (shiftJ a x) : ℝ) / (ρR * (cert.w a : ℝ)) := by
        intro a'
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl fun a' _ => h1 a']
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hcoe : ((∑ a', T a a' : ℝ≥0) : ℝ)
        = ∑ x : Fin b,
            ((cert.N a x : ℝ) / ((2 ^ cert.MB : ℕ) : ℝ))
              * (cert.w (shiftJ a x) : ℝ) / (ρR * (cert.w a : ℝ)) := by
      simp only [T, Bval, ρ, NNReal.coe_sum, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
      exact hfib
    rw [hcoe, NNReal.coe_one]
    have hcwR : (∑ x : Fin b, (cert.N a x : ℝ) * (cert.w (shiftJ a x) : ℝ))
          * (cert.ρden : ℝ)
        ≤ (cert.ρnum : ℝ) * (cert.w a : ℝ) * ((2 ^ cert.MB : ℕ) : ℝ) := by
      exact_mod_cast cert.cw a
    have hsum_eq : (∑ x : Fin b,
          ((cert.N a x : ℝ) / ((2 ^ cert.MB : ℕ) : ℝ))
            * (cert.w (shiftJ a x) : ℝ) / (ρR * (cert.w a : ℝ)))
        = (∑ x : Fin b, (cert.N a x : ℝ) * (cert.w (shiftJ a x) : ℝ))
          / (((2 ^ cert.MB : ℕ) : ℝ) * (ρR * (cert.w a : ℝ))) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hsum_eq, div_le_one (mul_pos hMBpos hden_pos)]
    have hρden_pos : (0 : ℝ) < (cert.ρden : ℝ) := by exact_mod_cast hρden
    have hden_eq : ((2 ^ cert.MB : ℕ) : ℝ) * (ρR * (cert.w a : ℝ)) * (cert.ρden : ℝ)
        = (cert.ρnum : ℝ) * (cert.w a : ℝ) * ((2 ^ cert.MB : ℕ) : ℝ) := by
      dsimp only [ρR]; field_simp [hρden_pos.ne']
    nlinarith
  have htrace_nn : Matrix.trace (T ^ L) ≤ (b ^ J : ℕ) := by
    have h := trace_rowSubStoch_le T hsub L
    rwa [Nat.card_fun, Nat.card_fin, Nat.card_fin] at h
  set S : Finset (Fin L → Fin b) :=
    Finset.univ.filter (fun w : Fin L → Fin b =>
      (L : ℝ) * L_thresh ≤ ∑ i : Fin L, F (ctx (J := J) hL w i) (nxt (J := J) hL w i))
  have hwalk_nn := sum_closed_walks_le_trace_pow T hL S (ctx (J := J) hL) (ctx_injective hJ hL)
  have hwalk_le : ((∑ w ∈ S, ∏ i : Fin L,
        T (ctx (J := J) hL w i)
          (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ)
      ≤ ((b ^ J : ℕ) : ℝ) := by
    exact_mod_cast hwalk_nn.trans htrace_nn
  have hterm : ∀ w ∈ S,
      (Real.exp (t * L_thresh) / ρR) ^ L
        ≤ ((∏ i : Fin L,
            T (ctx (J := J) hL w i)
              (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ) := by
    intro w hw
    have htele : ∏ i : Fin L,
        ((cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ)
          / (cert.w (ctx (J := J) hL w i) : ℝ)) = 1 := by
      rw [Finset.prod_div_distrib]
      have hnum : (∏ i : Fin L,
            (cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ))
          = ∏ i : Fin L, (cert.w (ctx (J := J) hL w i) : ℝ) := by
        refine Finset.prod_nbij'
          (fun i : Fin L => ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩)
          (fun i : Fin L => ⟨Nat.mod (i.val + L - 1) L, nat_mod_lt _ hL⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro i _
          apply Fin.ext
          dsimp only
          have hi : i.val < L := i.isLt
          by_cases h1 : i.val + 1 < L
          · rw [nat_mod_eq_of_lt h1, show i.val + 1 + L - 1 = i.val + L by omega,
              nat_add_mod_right, nat_mod_eq_of_lt hi]
          · have heq : i.val + 1 = L := by omega
            rw [heq, nat_mod_self, zero_add, nat_mod_eq_of_lt (by omega : L - 1 < L)]
            omega
        · intro i _
          apply Fin.ext
          dsimp only
          have hi : i.val < L := i.isLt
          by_cases h0 : i.val = 0
          · rw [h0, zero_add, nat_mod_eq_of_lt (by omega : L - 1 < L),
              show L - 1 + 1 = L by omega, nat_mod_self]
          · rw [show i.val + L - 1 = (i.val - 1) + L by omega, nat_add_mod_right,
              nat_mod_eq_of_lt (by omega : i.val - 1 < L), show i.val - 1 + 1 = i.val by omega,
              nat_mod_eq_of_lt hi]
        · intro _ _; rfl
      rw [hnum, div_self]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (Nat.cast_pos.mpr (cert.wpos _)).ne'
    have hge : ∀ i : Fin L,
        (Real.exp (t * F (ctx (J := J) hL w i) (nxt (J := J) hL w i)) / ρR)
          * ((cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ)
            / (cert.w (ctx (J := J) hL w i) : ℝ))
          ≤ ((T (ctx (J := J) hL w i)
              (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ) := by
      intro i
      have hmem : nxt (J := J) hL w i ∈ Finset.univ.filter
          (fun x : Fin b => shiftJ (ctx (J := J) hL w i) x
            = ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ctx_succ_eq_shiftJ hL w i).symm⟩
      have hsingle : Bval (ctx (J := J) hL w i) (nxt (J := J) hL w i)
            * (cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0)
            / (ρ * (cert.w (ctx (J := J) hL w i) : ℝ≥0))
          ≤ T (ctx (J := J) hL w i)
              (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) :=
        Finset.single_le_sum (f := fun x => Bval (ctx (J := J) hL w i) x
          * (cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0)
          / (ρ * (cert.w (ctx (J := J) hL w i) : ℝ≥0))) (fun _ _ => zero_le) hmem
      have hsingleR : ((cert.N (ctx (J := J) hL w i) (nxt (J := J) hL w i) : ℝ)
              / ((2 ^ cert.MB : ℕ) : ℝ))
            * (cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ)
            / (ρR * (cert.w (ctx (J := J) hL w i) : ℝ))
          ≤ ((T (ctx (J := J) hL w i)
              (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ) := by
        have h' := NNReal.coe_le_coe.mpr hsingle
        simp only [Bval, ρ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast] at h'
        exact h'
      have hstep : (Real.exp (t * F (ctx (J := J) hL w i) (nxt (J := J) hL w i)) / ρR)
            * ((cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ)
              / (cert.w (ctx (J := J) hL w i) : ℝ))
          ≤ ((cert.N (ctx (J := J) hL w i) (nxt (J := J) hL w i) : ℝ) / ((2 ^ cert.MB : ℕ) : ℝ))
            * (cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ)
            / (ρR * (cert.w (ctx (J := J) hL w i) : ℝ)) := by
        have hwa : (0 : ℝ) < (cert.w (ctx (J := J) hL w i) : ℝ) :=
          Nat.cast_pos.mpr (cert.wpos _)
        have hw1 : (0 : ℝ) < (cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ) :=
          Nat.cast_pos.mpr (cert.wpos _)
        have hmul := mul_le_mul_of_nonneg_right (hF (ctx (J := J) hL w i) (nxt (J := J) hL w i))
          (div_nonneg hw1.le (mul_pos hρpos hwa).le)
        calc (Real.exp (t * F (ctx (J := J) hL w i) (nxt (J := J) hL w i)) / ρR)
              * ((cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ)
                / (cert.w (ctx (J := J) hL w i) : ℝ))
            = Real.exp (t * F (ctx (J := J) hL w i) (nxt (J := J) hL w i))
              * ((cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ)
                / (ρR * (cert.w (ctx (J := J) hL w i) : ℝ))) := by
              field_simp [hρpos.ne', hwa.ne']
          _ ≤ ((cert.N (ctx (J := J) hL w i) (nxt (J := J) hL w i) : ℝ) / ((2 ^ cert.MB : ℕ) : ℝ))
              * ((cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ)
                / (ρR * (cert.w (ctx (J := J) hL w i) : ℝ))) := hmul
          _ = _ := by field_simp [hρpos.ne', hwa.ne', hMBpos.ne']
      exact hstep.trans hsingleR
    have hprod_le : (∏ i : Fin L, (Real.exp (t * F (ctx (J := J) hL w i) (nxt (J := J) hL w i)) / ρR))
        ≤ ((∏ i : Fin L,
            T (ctx (J := J) hL w i)
              (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ) := by
      have h1 : (∏ i : Fin L,
            ((Real.exp (t * F (ctx (J := J) hL w i) (nxt (J := J) hL w i)) / ρR)
              * ((cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ)
                / (cert.w (ctx (J := J) hL w i) : ℝ))))
          ≤ ∏ i : Fin L,
              ((T (ctx (J := J) hL w i)
                (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => by
          have : 0 ≤ (cert.w (ctx (J := J) hL w i) : ℝ) := Nat.cast_nonneg _
          have : 0 ≤ (cert.w (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ) :=
            Nat.cast_nonneg _
          positivity) (fun i _ => hge i)
      rw [Finset.prod_mul_distrib, htele, mul_one] at h1
      simpa only [NNReal.coe_prod] using h1
    have hw_sum : (L : ℝ) * L_thresh ≤ ∑ i : Fin L, F (ctx (J := J) hL w i) (nxt (J := J) hL w i) :=
      (Finset.mem_filter.mp hw).2
    have hexp_le : (Real.exp (t * L_thresh) / ρR) ^ L
        ≤ ∏ i : Fin L, (Real.exp (t * F (ctx (J := J) hL w i) (nxt (J := J) hL w i)) / ρR) := by
      rw [div_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Real.exp_nat_mul]
      apply div_le_div_of_nonneg_right _ (pow_nonneg hρpos.le L)
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      calc (L : ℝ) * (t * L_thresh) = t * ((L : ℝ) * L_thresh) := by ring
        _ ≤ t * ∑ i : Fin L, F (ctx (J := J) hL w i) (nxt (J := J) hL w i) :=
            mul_le_mul_of_nonneg_left hw_sum ht
    exact hexp_le.trans hprod_le
  have hS_bound : (S.card : ℝ) * (Real.exp (t * L_thresh) / ρR) ^ L ≤ ((b ^ J : ℕ) : ℝ) := by
    calc (S.card : ℝ) * (Real.exp (t * L_thresh) / ρR) ^ L
        = ∑ _w ∈ S, (Real.exp (t * L_thresh) / ρR) ^ L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ S, ((∏ i : Fin L,
            T (ctx (J := J) hL w i)
              (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((∑ w ∈ S, ∏ i : Fin L,
            T (ctx (J := J) hL w i)
              (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_sum]
      _ ≤ ((b ^ J : ℕ) : ℝ) := hwalk_le
  have hfac_pos : 0 < (Real.exp (t * L_thresh) / ρR) ^ L := pow_pos (div_pos (Real.exp_pos _) hρpos) L
  have hinv : ((Real.exp (t * L_thresh) / ρR) ^ L)⁻¹ = (ρR / Real.exp (t * L_thresh)) ^ L := by
    rw [← inv_pow, inv_div]
  have hres := mul_le_mul_of_nonneg_right hS_bound (inv_nonneg.mpr hfac_pos.le)
  rw [mul_assoc, mul_inv_cancel₀ hfac_pos.ne', mul_one, hinv] at hres
  exact hres

/-- Specialization of `word_count_of_finOrderCert` to base 16: if `ρ < 4 * exp (t * L_thresh)`,
then there exists `δ ∈ (0, 1)` such that for every word length `k ≥ 1`, the count of bad
`k`-digit base-16 words is at most `16 ^ J * (4 ^ k) ^ (1 - δ)`. -/
theorem word_count_rpow_of_finOrderCert_16 {J : ℕ} (hJ : 1 ≤ J)
    (cert : FinOrderCert 16 J)
    (hρnum : 0 < cert.ρnum) (hρden : 0 < cert.ρden)
    (F : (Fin J → Fin 16) → Fin 16 → ℝ) (t L_thresh : ℝ) (ht : 0 ≤ t)
    (hF : ∀ a x, Real.exp (t * F a x) ≤ (cert.N a x : ℝ) / ((2 ^ cert.MB : ℕ) : ℝ))
    (hsep : (cert.ρnum : ℝ) / (cert.ρden : ℝ) < 4 * Real.exp (t * L_thresh)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (k : ℕ) (hk : 0 < k),
      ((Finset.univ.filter (fun w : Fin k → Fin 16 =>
          (k : ℝ) * L_thresh ≤ ∑ i : Fin k, F (ctx (J := J) hk w i) (nxt (J := J) hk w i))).card : ℝ)
        ≤ ((16 ^ J : ℕ) : ℝ) * ((4 ^ k : ℕ) : ℝ) ^ (1 - δ) := by
  set ρR : ℝ := (cert.ρnum : ℝ) / (cert.ρden : ℝ)
  set r : ℝ := ρR / Real.exp (t * L_thresh)
  have hρpos : 0 < ρR := div_pos (by exact_mod_cast hρnum) (by exact_mod_cast hρden)
  have hrpos : 0 < r := div_pos hρpos (Real.exp_pos _)
  have hr4 : r < 4 := (div_lt_iff₀ (Real.exp_pos _)).mpr hsep
  set γ : ℝ := max (r / 4) (1 / 2)
  have hγ0 : 0 < γ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
  have hγ1 : γ < 1 := max_lt ((div_lt_one (by norm_num)).mpr hr4) (by norm_num)
  set δ : ℝ := -Real.logb 4 γ
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hδ0 : 0 < δ := by
    dsimp only [δ, Real.logb]
    have hneg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
    have : Real.log γ / Real.log 4 < 0 := div_neg_of_neg_of_pos hneg hlog4
    linarith
  have hδ1 : δ < 1 := by
    dsimp only [δ, Real.logb]
    have h14 : (1 : ℝ) / 4 < γ := lt_of_lt_of_le (by norm_num : (1 : ℝ) / 4 < 1 / 2) (le_max_right _ _)
    have hlog_gt : -Real.log 4 < Real.log γ := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 4) h14
      rw [one_div, Real.log_inv] at h
      exact h
    have : -1 < Real.log γ / Real.log 4 := by
      rw [lt_div_iff₀ hlog4]
      linarith
    linarith
  refine ⟨δ, hδ0, hδ1, fun k hk => ?_⟩
  have hbase := word_count_of_finOrderCert hJ hk cert hρnum hρden F t L_thresh ht hF
  have hrle : r ≤ 4 ^ (1 - δ) := by
    have hrγ : r ≤ 4 * γ := by
      have : r / 4 ≤ γ := le_max_left _ _
      linarith
    have h4γ : 4 * γ = (4 : ℝ) ^ (1 - δ) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
      have hpow : (4 : ℝ) ^ δ = γ⁻¹ := by
        dsimp only [δ]
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          Real.rpow_logb (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≠ 1) hγ0]
      rw [hpow, div_inv_eq_mul]
    linarith
  have hpow_le : r ^ k ≤ ((4 ^ k : ℕ) : ℝ) ^ (1 - δ) := by
    calc r ^ k ≤ ((4 : ℝ) ^ (1 - δ)) ^ k := pow_le_pow_left₀ hrpos.le hrle k
      _ = ((4 : ℝ) ^ k) ^ (1 - δ) := by
          rw [← Real.rpow_natCast ((4 : ℝ) ^ (1 - δ)), ← Real.rpow_mul (by norm_num),
            mul_comm (1 - δ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = ((4 ^ k : ℕ) : ℝ) ^ (1 - δ) := by push_cast; rfl
  exact hbase.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))

/-! ### 5. Full Markov-type union bound -/

/-- Empirical `(J+1)`-block transition histogram of a cyclic word `w : Fin L → Fin b`. -/
def empHist {b J L : ℕ} (hL : 0 < L) (w : Fin L → Fin b) : (Fin J → Fin b) × Fin b → ℕ :=
  fun p => (Finset.univ.filter (fun i : Fin L => ctx (J := J) hL w i = p.1 ∧ nxt (J := J) hL w i = p.2)).card

theorem sum_empHist {b J L : ℕ} (hL : 0 < L) (w : Fin L → Fin b) :
    ∑ p : (Fin J → Fin b) × Fin b, empHist (J := J) hL w p = L := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun i : Fin L => (ctx (J := J) hL w i, nxt (J := J) hL w i))
    (s := (Finset.univ : Finset (Fin L)))
    (t := (Finset.univ : Finset ((Fin J → Fin b) × Fin b)))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc ∑ p : (Fin J → Fin b) × Fin b, empHist (J := J) hL w p
      = ∑ p : (Fin J → Fin b) × Fin b,
          (Finset.univ.filter (fun i : Fin L => (ctx (J := J) hL w i, nxt (J := J) hL w i) = p)).card := by
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold empHist
        congr 1
    _ = L := h.symm

/-- Empirical order-`J` conditional entropy of a transition histogram `ν`. -/
noncomputable def histEntropy {b J : ℕ} (L : ℕ) (ν : (Fin J → Fin b) × Fin b → ℕ) : ℝ :=
  -(∑ p : (Fin J → Fin b) × Fin b,
      if ν p = 0 then 0
      else (ν p : ℝ) * Real.log ((ν p : ℝ) / ((∑ x : Fin b, ν (p.1, x) : ℕ) : ℝ))) / (L : ℝ)

/-- Per-type word count bound: the number of words with empirical histogram `ν` is at most
`b ^ J * exp (L * histEntropy L ν)`. -/
theorem card_words_of_hist_le {b J L : ℕ} (hb : 0 < b) (hJ : 1 ≤ J) (hL : 0 < L)
    (ν : (Fin J → Fin b) × Fin b → ℕ) :
    ((Finset.univ.filter (fun w : Fin L → Fin b => empHist (J := J) hL w = ν)).card : ℝ)
      ≤ ((b ^ J : ℕ) : ℝ) * Real.exp ((L : ℝ) * histEntropy L ν) := by
  classical
  let row (a : Fin J → Fin b) : ℕ := ∑ x : Fin b, ν (a, x)
  let P (a : Fin J → Fin b) (x : Fin b) : ℝ≥0 :=
    if row a = 0 then (1 : ℝ≥0) / (b : ℝ≥0) else (ν (a, x) : ℝ≥0) / (row a : ℝ≥0)
  let T : Matrix (Fin J → Fin b) (Fin J → Fin b) ℝ≥0 :=
    fun a a' => ∑ x ∈ Finset.univ.filter (fun x : Fin b => shiftJ a x = a'),
      P a x
  have hsub : ∀ a, ∑ a', T a a' ≤ 1 := by
    intro a
    have hfib : (∑ a', T a a') = ∑ x : Fin b, P a x :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hfib]
    by_cases hr : row a = 0
    · simp only [P, hr, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_one_div, div_self (Nat.cast_ne_zero.mpr hb.ne')]
    · simp only [P, hr, ite_false, ← Finset.sum_div]
      have hsum : (∑ x : Fin b, (ν (a, x) : ℝ≥0)) = (row a : ℝ≥0) := by
        dsimp only [row]; push_cast; rfl
      rw [hsum, div_self (Nat.cast_ne_zero.mpr hr)]
  have htrace_nn : Matrix.trace (T ^ L) ≤ (b ^ J : ℕ) := by
    have h := trace_rowSubStoch_le T hsub L
    rwa [Nat.card_fun, Nat.card_fin, Nat.card_fin] at h
  set S : Finset (Fin L → Fin b) :=
    Finset.univ.filter (fun w : Fin L → Fin b => empHist (J := J) hL w = ν)
  have hwalk_le : ((∑ w ∈ S, ∏ i : Fin L,
        T (ctx (J := J) hL w i)
          (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ)
      ≤ ((b ^ J : ℕ) : ℝ) := by
    exact_mod_cast
      (sum_closed_walks_le_trace_pow T hL S (ctx (J := J) hL) (ctx_injective hJ hL)).trans htrace_nn
  have hterm : ∀ w ∈ S,
      Real.exp (-(L : ℝ) * histEntropy L ν)
        ≤ ((∏ i : Fin L,
            T (ctx (J := J) hL w i)
              (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ) := by
    intro w hw
    have hwν : empHist (J := J) hL w = ν := (Finset.mem_filter.mp hw).2
    have hstep : ∏ i : Fin L, ((P (ctx (J := J) hL w i) (nxt (J := J) hL w i) : ℝ≥0) : ℝ)
        ≤ ((∏ i : Fin L,
            T (ctx (J := J) hL w i)
              (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => NNReal.coe_nonneg _) fun i _ => ?_
      have hmem : nxt (J := J) hL w i ∈ Finset.univ.filter
          (fun x : Fin b => shiftJ (ctx (J := J) hL w i) x
            = ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ctx_succ_eq_shiftJ hL w i).symm⟩
      exact NNReal.coe_le_coe.mpr
        (Finset.single_le_sum (f := fun x => P (ctx (J := J) hL w i) x) (fun _ _ => zero_le) hmem)
    have hgroup : ∏ i : Fin L, ((P (ctx (J := J) hL w i) (nxt (J := J) hL w i) : ℝ≥0) : ℝ)
        = ∏ p : (Fin J → Fin b) × Fin b, ((P p.1 p.2 : ℝ≥0) : ℝ) ^ (ν p) := by
      have hfib := (Finset.prod_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin L)))
        (t := (Finset.univ : Finset ((Fin J → Fin b) × Fin b)))
        (g := fun i : Fin L => (ctx (J := J) hL w i, nxt (J := J) hL w i))
        (fun _ _ => Finset.mem_univ _)
        (fun i => ((P (ctx (J := J) hL w i) (nxt (J := J) hL w i) : ℝ≥0) : ℝ))).symm
      rw [hfib]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hcongr : (∏ i ∈ Finset.univ.filter
              (fun i : Fin L => (ctx (J := J) hL w i, nxt (J := J) hL w i) = p),
            ((P (ctx (J := J) hL w i) (nxt (J := J) hL w i) : ℝ≥0) : ℝ))
          = ∏ _i ∈ Finset.univ.filter
              (fun i : Fin L => ctx (J := J) hL w i = p.1 ∧ nxt (J := J) hL w i = p.2),
              ((P p.1 p.2 : ℝ≥0) : ℝ) := by
        have hset : Finset.univ.filter
              (fun i : Fin L => (ctx (J := J) hL w i, nxt (J := J) hL w i) = p)
            = Finset.univ.filter
              (fun i : Fin L => ctx (J := J) hL w i = p.1 ∧ nxt (J := J) hL w i = p.2) := by
          ext i; simp [Prod.ext_iff]
        rw [hset]
        refine Finset.prod_congr rfl fun i hi => ?_
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        rw [h1, h2]
      rw [hcongr, Finset.prod_const]
      have hc : (Finset.univ.filter
          (fun i : Fin L => ctx (J := J) hL w i = p.1 ∧ nxt (J := J) hL w i = p.2)).card = ν p :=
        congrFun hwν p
      rw [hc]
    have hexp_eq : Real.exp (-(L : ℝ) * histEntropy L ν)
        = ∏ p : (Fin J → Fin b) × Fin b, ((P p.1 p.2 : ℝ≥0) : ℝ) ^ (ν p) := by
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have harg : -(L : ℝ) * histEntropy L ν
          = ∑ p : (Fin J → Fin b) × Fin b,
              if ν p = 0 then 0
              else (ν p : ℝ) * Real.log ((ν p : ℝ) / ((row p.1 : ℕ) : ℝ)) := by
        unfold histEntropy
        dsimp only [row]
        field_simp [hLne]
      rw [harg, Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases h0 : ν p = 0
      · simp [h0]
      · have hpos : 0 < ν p := Nat.pos_of_ne_zero h0
        have hr_ge : ν p ≤ row p.1 :=
          Finset.single_le_sum (f := fun x => ν (p.1, x)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.2)
        have hr_ne : row p.1 ≠ 0 := by omega
        have hPeq : ((P p.1 p.2 : ℝ≥0) : ℝ) = (ν p : ℝ) / ((row p.1 : ℕ) : ℝ) := by
          dsimp only [P]
          simp only [hr_ne, ↓reduceIte, NNReal.coe_div, NNReal.coe_natCast, Prod.mk.eta]
        simp only [h0, ↓reduceIte]
        rw [hPeq, Real.exp_nat_mul,
          Real.exp_log (div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr_ne)))]
    rw [hexp_eq, ← hgroup]
    exact hstep
  have hS_bound : (S.card : ℝ) * Real.exp (-(L : ℝ) * histEntropy L ν) ≤ ((b ^ J : ℕ) : ℝ) := by
    calc (S.card : ℝ) * Real.exp (-(L : ℝ) * histEntropy L ν)
        = ∑ _w ∈ S, Real.exp (-(L : ℝ) * histEntropy L ν) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ S, ((∏ i : Fin L,
            T (ctx (J := J) hL w i)
              (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((∑ w ∈ S, ∏ i : Fin L,
            T (ctx (J := J) hL w i)
              (ctx (J := J) hL w ⟨Nat.mod (i.val + 1) L, nat_mod_lt _ hL⟩) : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_sum]
      _ ≤ ((b ^ J : ℕ) : ℝ) := hwalk_le
  have hmul := mul_le_mul_of_nonneg_right hS_bound (Real.exp_pos ((L : ℝ) * histEntropy L ν)).le
  rw [mul_assoc, ← Real.exp_add, show -(L : ℝ) * histEntropy L ν + (L : ℝ) * histEntropy L ν = 0 by ring,
    Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Full order-`J` Markov-type union bound. -/
theorem markov_type_count {b J L : ℕ} (hb : 0 < b) (hJ : 1 ≤ J) (hL : 0 < L) (h₁ : ℝ) :
    ((Finset.univ.filter (fun w : Fin L → Fin b =>
        histEntropy L (empHist (J := J) hL w) ≤ h₁)).card : ℝ)
      ≤ (((L + 1) ^ (b ^ (J + 1)) : ℕ) : ℝ) * ((b ^ J : ℕ) : ℝ) * Real.exp ((L : ℝ) * h₁) := by
  classical
  let ι := (Fin J → Fin b) × Fin b
  set S : Finset (Fin L → Fin b) :=
    Finset.univ.filter (fun w : Fin L → Fin b => histEntropy L (empHist (J := J) hL w) ≤ h₁)
  set Hset : Finset {ν : ι → ℕ // ∑ p, ν p = L} :=
    S.image (fun w => ⟨empHist (J := J) hL w, sum_empHist hL w⟩)
  have hHcard : Hset.card ≤ (L + 1) ^ (b ^ (J + 1)) := by
    have h1 : Hset.card ≤ Nat.card {ν : ι → ℕ // ∑ p, ν p = L} := by
      have hfin : Finite {ν : ι → ℕ // ∑ p, ν p = L} := by
        let f : {ν : ι → ℕ // ∑ p, ν p = L} → ι → Fin (L + 1) := fun ν i =>
          ⟨ν.1 i, lt_of_le_of_lt (by
            have h := Finset.single_le_sum (f := fun j => ν.1 j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
            rwa [ν.2] at h) (Nat.lt_succ_self L)⟩
        exact Finite.of_injective f fun ν μ h =>
          Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
      let _ := Fintype.ofFinite {ν : ι → ℕ // ∑ p, ν p = L}
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ Hset
    have h2 := hist_card_le (ι := ι) L
    have hι : Nat.card ι = b ^ (J + 1) := by
      dsimp only [ι]
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, ← pow_succ]
    rw [hι] at h2
    exact h1.trans h2
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun w : Fin L → Fin b => (⟨empHist (J := J) hL w, sum_empHist hL w⟩ : {ν : ι → ℕ // ∑ p, ν p = L}))
    (s := S) (t := Hset) (fun w hw => Finset.mem_image_of_mem _ hw)
  have hper : ∀ ν ∈ Hset,
      ((S.filter (fun w => (⟨empHist (J := J) hL w, sum_empHist hL w⟩ : {ν : ι → ℕ // ∑ p, ν p = L}) = ν)).card : ℝ)
        ≤ ((b ^ J : ℕ) : ℝ) * Real.exp ((L : ℝ) * h₁) := by
    intro ν hν
    obtain ⟨w₀, hw₀, hνeq⟩ := Finset.mem_image.mp hν
    have hνent : histEntropy L ν.1 ≤ h₁ := by
      have hw₀' := (Finset.mem_filter.mp hw₀).2
      have hval : empHist (J := J) hL w₀ = ν.1 := congrArg Subtype.val hνeq
      rwa [← hval]
    have hsub : S.filter (fun w => (⟨empHist (J := J) hL w, sum_empHist hL w⟩ : {ν : ι → ℕ // ∑ p, ν p = L}) = ν)
        ⊆ Finset.univ.filter (fun w : Fin L → Fin b => empHist (J := J) hL w = ν.1) := by
      intro w hw
      have h2 := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val h2⟩
    have hc_le : ((S.filter (fun w => (⟨empHist (J := J) hL w, sum_empHist hL w⟩ : {ν : ι → ℕ // ∑ p, ν p = L}) = ν)).card : ℝ)
        ≤ ((Finset.univ.filter (fun w : Fin L → Fin b => empHist (J := J) hL w = ν.1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    refine hc_le.trans ((card_words_of_hist_le hb hJ hL ν.1).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hνent (Nat.cast_nonneg L))
  calc (S.card : ℝ)
      = ∑ ν ∈ Hset, ((S.filter (fun w => (⟨empHist (J := J) hL w, sum_empHist hL w⟩ : {ν : ι → ℕ // ∑ p, ν p = L}) = ν)).card : ℝ) := by
        rw [← Nat.cast_sum, hfib]
    _ ≤ ∑ _ν ∈ Hset, (((b ^ J : ℕ) : ℝ) * Real.exp ((L : ℝ) * h₁)) := Finset.sum_le_sum hper
    _ = (Hset.card : ℝ) * (((b ^ J : ℕ) : ℝ) * Real.exp ((L : ℝ) * h₁)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((L + 1) ^ (b ^ (J + 1)) : ℕ) : ℝ) * (((b ^ J : ℕ) : ℝ) * Real.exp ((L : ℝ) * h₁)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hHcard) (by positivity)
    _ = (((L + 1) ^ (b ^ (J + 1)) : ℕ) : ℝ) * ((b ^ J : ℕ) : ℝ) * Real.exp ((L : ℝ) * h₁) := by ring

/-! ### 6. Dyadic-shell odd-part uniqueness and base-16 separation -/

/-- The odd part of a natural number: `q / 2 ^ v₂(q)`. -/
def oddPart (q : ℕ) : ℕ := q / 2 ^ (q.factorization 2)

/-- Within any dyadic shell `[n, 2n)`, every odd part determines `q` uniquely. -/
theorem oddPart_unique_in_dyadic_shell {n q₁ q₂ : ℕ}
    (h₁lo : n ≤ q₁) (h₁hi : q₁ < 2 * n) (h₂lo : n ≤ q₂) (h₂hi : q₂ < 2 * n)
    (hodd : oddPart q₁ = oddPart q₂) : q₁ = q₂ := by
  have hd₁ : 2 ^ (q₁.factorization 2) ∣ q₁ := Nat.ordProj_dvd q₁ 2
  have hd₂ : 2 ^ (q₂.factorization 2) ∣ q₂ := Nat.ordProj_dvd q₂ 2
  have he₁ : 2 ^ (q₁.factorization 2) * oddPart q₁ = q₁ := Nat.mul_div_cancel' hd₁
  have he₂ : 2 ^ (q₂.factorization 2) * oddPart q₂ = q₂ := Nat.mul_div_cancel' hd₂
  rcases lt_trichotomy (q₁.factorization 2) (q₂.factorization 2) with hlt | heq | hgt
  · exfalso
    have hpow : 2 * 2 ^ (q₁.factorization 2) ≤ 2 ^ (q₂.factorization 2) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) hlt
    have hmul : 2 * q₁ ≤ q₂ := by
      calc 2 * q₁ = (2 * 2 ^ (q₁.factorization 2)) * oddPart q₁ := by rw [mul_assoc, he₁]
        _ ≤ 2 ^ (q₂.factorization 2) * oddPart q₁ := Nat.mul_le_mul_right _ hpow
        _ = 2 ^ (q₂.factorization 2) * oddPart q₂ := by rw [hodd]
        _ = q₂ := he₂
    omega
  · rw [← he₁, ← he₂, heq, hodd]
  · exfalso
    have hpow : 2 * 2 ^ (q₂.factorization 2) ≤ 2 ^ (q₁.factorization 2) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) hgt
    have hmul : 2 * q₂ ≤ q₁ := by
      calc 2 * q₂ = (2 * 2 ^ (q₂.factorization 2)) * oddPart q₂ := by rw [mul_assoc, he₂]
        _ ≤ 2 ^ (q₁.factorization 2) * oddPart q₂ := Nat.mul_le_mul_right _ hpow
        _ = 2 ^ (q₁.factorization 2) * oddPart q₁ := by rw [hodd]
        _ = q₁ := he₁
    omega

/-- Exact base-16 word length for dyadic shell `[n, 2n)`: `k(n) = ⌊log₄(2n)⌋₊ + 1`,
satisfying `2n < 4^{k(n)} ≤ 8n` and `4 n² < 16^{k(n)}`. -/
def shellWordLen (n : ℕ) : ℕ := Nat.log 4 (2 * n) + 1

theorem shellWordLen_pos (n : ℕ) : 0 < shellWordLen n := Nat.succ_pos _

theorem two_mul_lt_four_pow_shellWordLen (n : ℕ) : 2 * n < 4 ^ shellWordLen n :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 4) (2 * n)

theorem four_pow_shellWordLen_le {n : ℕ} (hn : 1 ≤ n) : 4 ^ shellWordLen n ≤ 8 * n := by
  unfold shellWordLen
  have h1 : 4 ^ Nat.log 4 (2 * n) ≤ 2 * n := Nat.pow_log_le_self 4 (by omega)
  rw [Nat.pow_succ]
  omega

theorem four_sq_lt_sixteen_pow_shellWordLen (n : ℕ) : 4 * n ^ 2 < 16 ^ shellWordLen n := by
  have h := two_mul_lt_four_pow_shellWordLen n
  have h16 : (16 : ℕ) ^ shellWordLen n = (4 ^ shellWordLen n) ^ 2 := by
    rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← Nat.pow_mul, mul_comm 2, Nat.pow_mul]
  rw [h16]
  have h2 : (2 * n) ^ 2 < (4 ^ shellWordLen n) ^ 2 := Nat.pow_lt_pow_left h (by decide)
  nlinarith

/-- MSB-first `k`-digit base-16 expansion of a natural number `m < 16 ^ k`. -/
def base16Word (k m : ℕ) : Fin k → Fin 16 :=
  fun i => ⟨Nat.mod (m / 16 ^ (k - 1 - i.val)) 16, nat_mod_lt _ (by decide)⟩

theorem base16Word_inj : ∀ (k : ℕ) {m₁ m₂ : ℕ},
    m₁ < 16 ^ k → m₂ < 16 ^ k → base16Word k m₁ = base16Word k m₂ → m₁ = m₂ := by
  intro k
  induction k with
  | zero =>
    intro m₁ m₂ h1 h2 _
    simp only [pow_zero] at h1 h2
    omega
  | succ k ih =>
    intro m₁ m₂ h1 h2 heq
    have hmod : Nat.mod m₁ 16 = Nat.mod m₂ 16 := by
      have hlast := congrArg Fin.val (congrFun heq ⟨k, Nat.lt_succ_self k⟩)
      simp only [base16Word, show k + 1 - 1 - k = 0 by omega, pow_zero, Nat.div_one] at hlast
      exact hlast
    have hdiv_eq : base16Word k (m₁ / 16) = base16Word k (m₂ / 16) := by
      funext j
      apply Fin.ext
      have hj := congrArg Fin.val (congrFun heq j.castSucc)
      simp only [base16Word, Fin.val_castSucc] at hj ⊢
      have hexp : k + 1 - 1 - j.val = (k - 1 - j.val) + 1 := by have := j.isLt; omega
      rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hj
      exact hj
    have h1' : m₁ / 16 < 16 ^ k := by
      rw [pow_succ'] at h1
      exact Nat.div_lt_of_lt_mul h1
    have h2' : m₂ / 16 < 16 ^ k := by
      rw [pow_succ'] at h2
      exact Nat.div_lt_of_lt_mul h2
    have hqeq : m₁ / 16 = m₂ / 16 := ih h1' h2' hdiv_eq
    have d1 := nat_div_add_mod m₁ 16
    have d2 := nat_div_add_mod m₂ 16
    omega

/-- The `k`-digit base-16 word of the rational `a / q ∈ [0, 1)`. -/
def fracBase16Word (k a q : ℕ) : Fin k → Fin 16 :=
  base16Word k ((16 ^ k * a) / q)

/-- Pure-`ℕ` separation of `⌊16^k · a / m⌋` for coprime fractions with distinct denominators `< 2n`. -/
theorem fracBase16_div_ne {n k m₁ m₂ a₁ a₂ : ℕ}
    (hm₁1 : 1 ≤ m₁) (hm₂1 : 1 ≤ m₂) (hm₁ : m₁ < 2 * n) (hm₂ : m₂ < 2 * n)
    (hne : m₁ ≠ m₂) (hc₁ : Nat.Coprime a₁ m₁) (hc₂ : Nat.Coprime a₂ m₂)
    (hk : 4 * n ^ 2 < 16 ^ k) :
    (16 ^ k * a₁) / m₁ ≠ (16 ^ k * a₂) / m₂ := by
  intro heq
  set d := (16 ^ k * a₁) / m₁
  have hprod_ne : a₁ * m₂ ≠ a₂ * m₁ := by
    intro hmul
    have hd1 : m₁ ∣ a₁ * m₂ := by rw [hmul]; exact dvd_mul_left m₁ a₂
    have hm12 : m₁ ∣ m₂ := hc₁.symm.dvd_of_dvd_mul_left hd1
    have hd2 : m₂ ∣ a₂ * m₁ := by rw [← hmul]; exact dvd_mul_left m₂ a₁
    have hm21 : m₂ ∣ m₁ := hc₂.symm.dvd_of_dvd_mul_left hd2
    exact hne (Nat.dvd_antisymm hm12 hm21)
  have h1lo : m₁ * d ≤ 16 ^ k * a₁ := Nat.mul_div_le (16 ^ k * a₁) m₁
  have h1hi : 16 ^ k * a₁ < m₁ * (d + 1) := by
    have hdiv : m₁ * d + Nat.mod (16 ^ k * a₁) m₁ = 16 ^ k * a₁ := nat_div_add_mod (16 ^ k * a₁) m₁
    have hmod : Nat.mod (16 ^ k * a₁) m₁ < m₁ := nat_mod_lt (16 ^ k * a₁) (by omega)
    linarith
  have h2lo : m₂ * d ≤ 16 ^ k * a₂ := by rw [heq]; exact Nat.mul_div_le (16 ^ k * a₂) m₂
  have h2hi : 16 ^ k * a₂ < m₂ * (d + 1) := by
    have hdiv := nat_div_add_mod (16 ^ k * a₂) m₂
    have hmod := nat_mod_lt (16 ^ k * a₂) (by omega : 0 < m₂)
    have hq : (16 ^ k * a₂) / m₂ = d := heq.symm
    rw [hq] at hdiv
    nlinarith
  have hmprod : m₁ * m₂ < 4 * n ^ 2 := by nlinarith
  rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
  · have hstep : 16 ^ k * (a₁ * m₂) + 16 ^ k ≤ 16 ^ k * (a₂ * m₁) := by
      have : a₁ * m₂ + 1 ≤ a₂ * m₁ := hlt
      calc 16 ^ k * (a₁ * m₂) + 16 ^ k = 16 ^ k * (a₁ * m₂ + 1) := by ring
        _ ≤ 16 ^ k * (a₂ * m₁) := Nat.mul_le_mul_left _ this
    have hA : m₁ * m₂ * d ≤ 16 ^ k * (a₁ * m₂) := by
      calc m₁ * m₂ * d = m₂ * (m₁ * d) := by ring
        _ ≤ m₂ * (16 ^ k * a₁) := Nat.mul_le_mul_left m₂ h1lo
        _ = 16 ^ k * (a₁ * m₂) := by ring
    have hB : 16 ^ k * (a₂ * m₁) < m₁ * m₂ * d + m₁ * m₂ := by
      calc 16 ^ k * (a₂ * m₁) = m₁ * (16 ^ k * a₂) := by ring
        _ < m₁ * (m₂ * (d + 1)) := Nat.mul_lt_mul_of_pos_left h2hi (by omega)
        _ = m₁ * m₂ * d + m₁ * m₂ := by ring
    omega
  · have hstep : 16 ^ k * (a₂ * m₁) + 16 ^ k ≤ 16 ^ k * (a₁ * m₂) := by
      have : a₂ * m₁ + 1 ≤ a₁ * m₂ := hgt
      calc 16 ^ k * (a₂ * m₁) + 16 ^ k = 16 ^ k * (a₂ * m₁ + 1) := by ring
        _ ≤ 16 ^ k * (a₁ * m₂) := Nat.mul_le_mul_left _ this
    have hA : m₁ * m₂ * d ≤ 16 ^ k * (a₂ * m₁) := by
      calc m₁ * m₂ * d = m₁ * (m₂ * d) := by ring
        _ ≤ m₁ * (16 ^ k * a₂) := Nat.mul_le_mul_left m₁ h2lo
        _ = 16 ^ k * (a₂ * m₁) := by ring
    have hB : 16 ^ k * (a₁ * m₂) < m₁ * m₂ * d + m₁ * m₂ := by
      calc 16 ^ k * (a₁ * m₂) = m₂ * (16 ^ k * a₁) := by ring
        _ < m₂ * (m₁ * (d + 1)) := Nat.mul_lt_mul_of_pos_left h1hi (by omega)
        _ = m₁ * m₂ * d + m₁ * m₂ := by ring
    omega

/-- Complete `FinOrderCert 16 J` to dyadic-shell sparsity transfer with zero polynomial loss.
Combines `word_count_rpow_of_finOrderCert_16`, `oddPart_unique_in_dyadic_shell`, and
`fracBase16_div_ne` to prove that for any set `B` of bad moduli whose odd parts have
coprime fractions achieving threshold `L_thresh`, the shell count in `[n, 2n)` is at most
`(16 ^ J * 8 ^ (1 - δ)) * n ^ (1 - δ)`. -/
theorem hshell_of_finOrderCert_16 {J : ℕ} (hJ : 1 ≤ J)
    (cert : FinOrderCert 16 J)
    (hρnum : 0 < cert.ρnum) (hρden : 0 < cert.ρden)
    (F : (Fin J → Fin 16) → Fin 16 → ℝ) (t L_thresh : ℝ) (ht : 0 ≤ t)
    (hF : ∀ a x, Real.exp (t * F a x) ≤ (cert.N a x : ℝ) / ((2 ^ cert.MB : ℕ) : ℝ))
    (hsep : (cert.ρnum : ℝ) / (cert.ρden : ℝ) < 4 * Real.exp (t * L_thresh)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (B : Finset ℕ) (n : ℕ), 1 ≤ n →
        (∀ q ∈ B, n ≤ q → q < 2 * n →
          ∃ a < oddPart q,
            Nat.Coprime a (oddPart q) ∧
            (shellWordLen n : ℝ) * L_thresh ≤
              ∑ i : Fin (shellWordLen n),
                F (ctx (J := J) (shellWordLen_pos n)
                    (fracBase16Word (shellWordLen n) a (oddPart q)) i)
                  (nxt (J := J) (shellWordLen_pos n)
                    (fracBase16Word (shellWordLen n) a (oddPart q)) i)) →
        ((B.filter (fun q => n ≤ q ∧ q < 2 * n)).card : ℝ)
          ≤ ((16 ^ J : ℕ) : ℝ) * (8 : ℝ) ^ (1 - δ) * (n : ℝ) ^ (1 - δ) := by
  classical
  obtain ⟨δ, hδ0, hδ1, hword⟩ :=
    word_count_rpow_of_finOrderCert_16 hJ cert hρnum hρden F t L_thresh ht hF hsep
  refine ⟨δ, hδ0, hδ1, fun B n hn hbad => ?_⟩
  set k := shellWordLen n
  have hkpos : 0 < k := shellWordLen_pos n
  set S_q := B.filter (fun q => n ≤ q ∧ q < 2 * n)
  set S_w : Finset (Fin k → Fin 16) :=
    Finset.univ.filter (fun w : Fin k → Fin 16 =>
      (k : ℝ) * L_thresh ≤
        ∑ i : Fin k, F (ctx (J := J) hkpos w i)
          (nxt (J := J) hkpos w i))
  let aOf (q : ℕ) : ℕ :=
    if hq : q ∈ S_q then
      Classical.choose (hbad q (Finset.mem_filter.mp hq).1
        (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2)
    else 0
  let enc (q : ℕ) : Fin k → Fin 16 := fracBase16Word k (aOf q) (oddPart q)
  have henc_spec : ∀ q (hq : q ∈ S_q),
      aOf q < oddPart q ∧
      Nat.Coprime (aOf q) (oddPart q) ∧
      enc q ∈ S_w := by
    intro q hq
    have hsp := Classical.choose_spec (hbad q (Finset.mem_filter.mp hq).1
      (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2)
    have haeq : aOf q = Classical.choose (hbad q (Finset.mem_filter.mp hq).1
      (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2) := by
      simp only [aOf, hq, ↓reduceDIte]
    refine ⟨haeq ▸ hsp.1, haeq ▸ hsp.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa only [enc, haeq] using hsp.2.2
  have hodd_bounds : ∀ q ∈ S_q, 1 ≤ oddPart q ∧ oddPart q < 2 * n := by
    intro q hq
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hq
    have hmul : 2 ^ (q.factorization 2) * oddPart q = q :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd q 2)
    have h1 : 1 ≤ oddPart q := by
      by_contra h0
      have hz : oddPart q = 0 := by omega
      rw [hz, mul_zero] at hmul
      omega
    have h2 : oddPart q < 2 * n :=
      lt_of_le_of_lt (Nat.div_le_self q _) hhi
    exact ⟨h1, h2⟩
  have hcard_le : S_q.card ≤ S_w.card := by
    refine Finset.card_le_card_of_injOn enc (fun q hq => (henc_spec q hq).2.2) ?_
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    obtain ⟨_, h₁lo, h₁hi⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨_, h₂lo, h₂hi⟩ := Finset.mem_filter.mp hq₂
    have hodd_ne : oddPart q₁ ≠ oddPart q₂ :=
      fun h => hne (oddPart_unique_in_dyadic_shell h₁lo h₁hi h₂lo h₂hi h)
    obtain ⟨hm₁1, hm₁hi⟩ := hodd_bounds q₁ hq₁
    obtain ⟨hm₂1, hm₂hi⟩ := hodd_bounds q₂ hq₂
    obtain ⟨ha₁, hc₁, _⟩ := henc_spec q₁ hq₁
    obtain ⟨ha₂, hc₂, _⟩ := henc_spec q₂ hq₂
    have hlt1 : (16 ^ k * aOf q₁) / oddPart q₁ < 16 ^ k := by
      refine Nat.div_lt_of_lt_mul ?_
      have : 16 ^ k * aOf q₁ < 16 ^ k * oddPart q₁ :=
        Nat.mul_lt_mul_of_pos_left ha₁ (by positivity)
      linarith [Nat.mul_comm (16 ^ k) (oddPart q₁)]
    have hlt2 : (16 ^ k * aOf q₂) / oddPart q₂ < 16 ^ k := by
      refine Nat.div_lt_of_lt_mul ?_
      have : 16 ^ k * aOf q₂ < 16 ^ k * oddPart q₂ :=
        Nat.mul_lt_mul_of_pos_left ha₂ (by positivity)
      linarith [Nat.mul_comm (16 ^ k) (oddPart q₂)]
    have hdiv_eq : (16 ^ k * aOf q₁) / oddPart q₁ = (16 ^ k * aOf q₂) / oddPart q₂ :=
      base16Word_inj k hlt1 hlt2 heq
    exact fracBase16_div_ne hm₁1 hm₂1 hm₁hi hm₂hi hodd_ne hc₁ hc₂
      (four_sq_lt_sixteen_pow_shellWordLen n) hdiv_eq
  have h4k_le : ((4 ^ k : ℕ) : ℝ) ≤ 8 * (n : ℝ) := by
    exact_mod_cast four_pow_shellWordLen_le hn
  calc (S_q.card : ℝ)
      ≤ (S_w.card : ℝ) := Nat.cast_le.mpr hcard_le
    _ ≤ ((16 ^ J : ℕ) : ℝ) * ((4 ^ k : ℕ) : ℝ) ^ (1 - δ) := hword k hkpos
    _ ≤ ((16 ^ J : ℕ) : ℝ) * (8 * (n : ℝ)) ^ (1 - δ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) h4k_le (by linarith)) (by positivity)
    _ = ((16 ^ J : ℕ) : ℝ) * (8 : ℝ) ^ (1 - δ) * (n : ℝ) ^ (1 - δ) := by
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]; ring

end Conjectures.Goldbach.MarkovTypeCount_aux

/-- Parameterized zero-polynomial-loss dyadic-shell bad-denominator sparsity theorem from an
arbitrary finite-order `J ≥ 1` base-16 integer Collatz-Wielandt certificate. -/
theorem Conjectures.Goldbach.MarkovTypeCount :
    let shiftJ (J : ℕ) (a : Fin J → Fin 16) (x : Fin 16) : Fin J → Fin 16 :=
      fun i => if h : i.val + 1 < J then a ⟨i.val + 1, h⟩ else x
    let ctx (J : ℕ) {L : ℕ} (hL : 0 < L) (u : Fin L → Fin 16) (i : Fin L) : Fin J → Fin 16 :=
      fun k => u ⟨Nat.mod (i.val + k.val) L, Nat.mod_lt _ hL⟩
    let nxt (J : ℕ) {L : ℕ} (hL : 0 < L) (u : Fin L → Fin 16) (i : Fin L) : Fin 16 :=
      u ⟨Nat.mod (i.val + J) L, Nat.mod_lt _ hL⟩
    let oddPart (q : ℕ) : ℕ := q / 2 ^ (q.factorization 2)
    let shellWordLen (n : ℕ) : ℕ := Nat.log 4 (2 * n) + 1
    let base16Word (k m : ℕ) : Fin k → Fin 16 :=
      fun i => ⟨Nat.mod (m / 16 ^ (k - 1 - i.val)) 16, Nat.mod_lt _ (by decide)⟩
    let fracBase16Word (k a q : ℕ) : Fin k → Fin 16 :=
      base16Word k ((16 ^ k * a) / q)
    ∀ (J MB ρnum ρden : ℕ)
      (N : (Fin J → Fin 16) → Fin 16 → ℕ)
      (w : (Fin J → Fin 16) → ℕ)
      (F : (Fin J → Fin 16) → Fin 16 → ℝ)
      (t L_thresh : ℝ),
      1 ≤ J →
      0 < ρnum →
      0 < ρden →
      (∀ a, 0 < w a) →
      (∀ a : Fin J → Fin 16,
        (∑ x : Fin 16, N a x * w (shiftJ J a x)) * ρden ≤ ρnum * w a * 2 ^ MB) →
      0 ≤ t →
      (∀ a x, Real.exp (t * F a x) ≤ (N a x : ℝ) / ((2 ^ MB : ℕ) : ℝ)) →
      (ρnum : ℝ) / (ρden : ℝ) < 4 * Real.exp (t * L_thresh) →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ (B : Finset ℕ) (n : ℕ), 1 ≤ n →
          (∀ q ∈ B, n ≤ q → q < 2 * n →
            ∃ a < oddPart q,
              Nat.Coprime a (oddPart q) ∧
              (shellWordLen n : ℝ) * L_thresh ≤
                ∑ i : Fin (shellWordLen n),
                  F (ctx J (Nat.succ_pos _) (fracBase16Word (shellWordLen n) a (oddPart q)) i)
                    (nxt J (Nat.succ_pos _) (fracBase16Word (shellWordLen n) a (oddPart q)) i)) →
          ((B.filter (fun q => n ≤ q ∧ q < 2 * n)).card : ℝ)
            ≤ ((16 ^ J : ℕ) : ℝ) * (8 : ℝ) ^ (1 - δ) * (n : ℝ) ^ (1 - δ) := by
  dsimp only
  intro J MB ρnum ρden N w F t L_thresh hJ hρnum hρden hwpos hcw ht hF hsep
  let cert : Conjectures.Goldbach.MarkovTypeCount_aux.FinOrderCert 16 J :=
    { MB := MB, N := N, w := w, ρnum := ρnum, ρden := ρden, wpos := hwpos, cw := hcw }
  exact Conjectures.Goldbach.MarkovTypeCount_aux.hshell_of_finOrderCert_16
    hJ cert hρnum hρden F t L_thresh ht hF hsep
