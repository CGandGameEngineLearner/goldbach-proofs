import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.Basic

/-
Free bosonic Fock-space partition function, summability of `w sel`,
rapid Fourier decay and Fourier inversion for smooth 1-periodic functions on `Tor3`,
discrete-to-continuum Fourier coefficient convergence, and `Summable ‖term a‖`
for ordered products of free bosonic operators.
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Classical

namespace FerroDQSTL

def eps (k : K) : ℝ := 2 * Real.pi ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2
def kSq (k : K) : ℝ := ∑ i : Fin 3, (k i : ℝ) ^ 2
def energy (a : O) : ℝ := a.sum fun k n => (n : ℝ) * eps k
def number (a : O) : ℕ := a.sum fun _ n => n

def w (sel : Bool) (t b : ℝ) (a : O) : ℝ :=
  if sel then (if a 0 = 0 then Real.exp (-t * energy a) else 0)
  else Real.exp (-t * energy a - b * (number a : ℝ))

def z (sel : Bool) (t b : ℝ) : ℝ := ∑' a : O, w sel t b a

def keepMode (sel : Bool) (k : K) : Prop := sel = false ∨ k ≠ 0

def modeCost (sel : Bool) (t b : ℝ) (k : K) : ℝ :=
  t * eps k + (if sel then 0 else b)

def Zcont (sel : Bool) (t b : ℝ) : ℝ :=
  Real.exp (∑' k : K, if keepMode sel k then -Real.log (1 - Real.exp (-modeCost sel t b k)) else 0)

def hat (f : Tor3 → ℂ) (k : K) : ℂ :=
  ∫ x in Set.Icc (0 : Tor3) (fun _ => 1),
    Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ)) * f x

def hatL (l : ℕ) (f : Tor3 → ℂ) (k : K) : ℂ :=
  ((V l : ℝ) : ℂ)⁻¹ * ∑ x : X l,
    Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * sample x i : ℝ) : ℂ)) *
      f (sample x)

def smoothPer (f : Tor3 → ℂ) : Prop :=
  ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f ∧
    ∀ (x : Tor3) (k : K), f (fun i => x i + (k i : ℝ)) = f x

def ac (f : Tor3 → ℂ) (a d : O) : ℂ :=
  ∑ k ∈ a.support, if a = d + Finsupp.single k 1 then hat f k * (Real.sqrt ((d k : ℝ) + 1) : ℂ) else 0

def freeOp (j : Fin 3) (f : Tor3 → ℂ) (a d : O) : ℂ :=
  if j = 0 then ac f a d
  else if j = 1 then star (ac f d a)
  else
    ∑ k ∈ a.support, ∑ h ∈ d.support,
      if a = d - Finsupp.single h 1 + Finsupp.single k 1 then
        hat f (k - h) * (Real.sqrt (d h : ℝ) : ℂ) *
          (Real.sqrt (((((d - (Finsupp.single h 1 : O) : O) k) : ℕ) : ℝ) + 1) : ℂ)
      else 0

/-! ### Part 1: Summability of `w sel`, `z sel = Zcont sel`, and sector trace sums -/

lemma eps_nonneg (k : K) : 0 ≤ eps k := by
  unfold eps; positivity

lemma eps_pos_of_ne_zero {k : K} (hk : k ≠ 0) : 0 < eps k := by
  unfold eps
  have h1 : ∃ i : Fin 3, k i ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  obtain ⟨i₀, hi₀⟩ := h1
  have hge : (1 : ℝ) ≤ (k i₀ : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ |k i₀| := Int.one_le_abs hi₀
    have : (1 : ℝ) ≤ |(k i₀ : ℝ)| := by exact_mod_cast this
    nlinarith [sq_abs (k i₀ : ℝ)]
  have hs := Finset.single_le_sum (f := fun i : Fin 3 => (k i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
  have hle : (1 : ℝ) ≤ ∑ i : Fin 3, (k i : ℝ) ^ 2 := hge.trans hs
  nlinarith [Real.pi_pos]

lemma energy_nonneg (a : O) : 0 ≤ energy a :=
  Finsupp.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (eps_nonneg k)

lemma energy_add (a d : O) : energy (a + d) = energy a + energy d :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun k m n => by push_cast; ring)

lemma energy_single (k : K) (n : ℕ) : energy (Finsupp.single k n) = (n : ℝ) * eps k := by
  unfold energy; rw [Finsupp.sum_single_index (by simp)]

lemma number_add (a d : O) : number (a + d) = number a + number d :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma number_single (k : K) (n : ℕ) : number (Finsupp.single k n) = n := by
  unfold number; rw [Finsupp.sum_single_index rfl]

lemma energy_ge_mul_number (a : O) (ha0 : a 0 = 0) :
    2 * Real.pi ^ 2 * (number a : ℝ) ≤ energy a := by
  unfold energy number Finsupp.sum
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkne : k ≠ 0 := fun h => by
    subst h; exact (Finsupp.mem_support_iff.mp hk) ha0
  have h1 : (1 : ℝ) ≤ ∑ i : Fin 3, (k i : ℝ) ^ 2 := by
    have h1' : ∃ i : Fin 3, k i ≠ 0 := by by_contra h; push Not at h; exact hkne (funext h)
    obtain ⟨i₀, hi₀⟩ := h1'
    have hge : (1 : ℝ) ≤ (k i₀ : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ |k i₀| := Int.one_le_abs hi₀
      have : (1 : ℝ) ≤ |(k i₀ : ℝ)| := by exact_mod_cast this
      nlinarith [sq_abs (k i₀ : ℝ)]
    exact hge.trans (Finset.single_le_sum (f := fun i : Fin 3 => (k i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
  have heps : 2 * Real.pi ^ 2 ≤ eps k := by unfold eps; nlinarith [sq_nonneg Real.pi]
  nlinarith [Nat.cast_nonneg (α := ℝ) (a k)]

private lemma summable_int_of_nat {f : ℤ → ℝ}
    (hp : Summable fun n : ℕ => f n) (hn : Summable fun n : ℕ => f (-(n : ℤ))) :
    Summable f :=
  Summable.of_nat_of_neg hp hn

private lemma finsupp_sum_apply_O {ι : Type*} (s : Finset ι) (f : ι → O) (x : K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma finset_hasSum_prod (g : K → ℝ) (hg_nn : ∀ k, 0 ≤ g k) (hg_lt : ∀ k, g k < 1)
    (T : Finset K) : HasSum (fun f : ↥T → ℕ => ∏ k : ↥T, g k.1 ^ f k) (∏ k ∈ T, (1 - g k)⁻¹) := by
  induction T using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    have h1 : (fun f : ↥(∅ : Finset K) → ℕ => ∏ k : ↥(∅ : Finset K), g k.1 ^ f k) = fun _ => 1 :=
      funext fun _ => Finset.prod_empty
    rw [h1]
    have h2 : ∑ _f : ↥(∅ : Finset K) → ℕ, (1 : ℝ) = 1 := by simp [Fintype.card_unique]
    have hs := hasSum_fintype (fun _ : ↥(∅ : Finset K) → ℕ => (1 : ℝ))
    rwa [h2] at hs
  | insert a T ha ih =>
    let eT : (↥(insert a T : Finset K) → ℕ) ≃ ℕ × (↥T → ℕ) :=
      { toFun := fun f => (f ⟨a, Finset.mem_insert_self a T⟩, fun k => f ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
        invFun := fun p k =>
          if hk : k.1 = a then p.1
          else p.2 ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩
        left_inv := fun f => funext fun ⟨x, hx⟩ => by
          by_cases h : x = a
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨n, f⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by
          have hne : x ≠ a := fun h => ha (h ▸ hx); simp [hne]) }
    let P : (↥T → ℕ) → ℝ := fun f => ∏ k : ↥T, g k.1 ^ f k
    have hP_nn : ∀ f, 0 ≤ P f := fun f => Finset.prod_nonneg fun k _ => pow_nonneg (hg_nn k.1) _
    have h1 : HasSum (fun n : ℕ => g a ^ n) (1 - g a)⁻¹ := hasSum_geometric_of_lt_one (hg_nn a) (hg_lt a)
    have hsm : Summable (fun p : ℕ × (↥T → ℕ) => g a ^ p.1 * P p.2) :=
      Summable.mul_of_nonneg h1.summable ih.summable (fun _ => pow_nonneg (hg_nn a) _) hP_nn
    have hmul : HasSum (fun p : ℕ × (↥T → ℕ) => g a ^ p.1 * P p.2)
        ((1 - g a)⁻¹ * ∏ k ∈ T, (1 - g k)⁻¹) := by
      have hts : (∑' p : ℕ × (↥T → ℕ), g a ^ p.1 * P p.2) =
          (1 - g a)⁻¹ * ∏ k ∈ T, (1 - g k)⁻¹ := by
        rw [hsm.tsum_prod]
        calc ∑' n : ℕ, ∑' f : ↥T → ℕ, g a ^ n * P f
            = ∑' n : ℕ, g a ^ n * ∑' f : ↥T → ℕ, P f := tsum_congr fun _ => tsum_mul_left
          _ = ∑' n : ℕ, g a ^ n * ∏ k ∈ T, (1 - g k)⁻¹ := tsum_congr fun _ => by rw [ih.tsum_eq]
          _ = (∑' n : ℕ, g a ^ n) * ∏ k ∈ T, (1 - g k)⁻¹ := tsum_mul_right
          _ = (1 - g a)⁻¹ * ∏ k ∈ T, (1 - g k)⁻¹ := by rw [h1.tsum_eq]
      exact hts ▸ hsm.hasSum
    rw [Finset.prod_insert ha]
    refine (eT.hasSum_iff.mpr hmul).congr_fun fun f => ?_
    dsimp [eT, P]
    let a' : ↥(insert a T : Finset K) := ⟨a, Finset.mem_insert_self a T⟩
    rw [← Finset.mul_prod_erase (insert a T).attach (fun k : ↥(insert a T : Finset K) => g k.1 ^ f k) (Finset.mem_attach _ a')]
    congr 1
    refine Finset.prod_bij (s := (insert a T).attach.erase a') (t := T.attach)
      (fun k hk => ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left fun he =>
        (Finset.mem_erase.mp hk).1 (Subtype.ext he)⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun k1 _ k2 _ h => Subtype.ext (Subtype.mk.inj h))
      (fun k _ => ⟨⟨k.1, Finset.mem_insert_of_mem k.2⟩,
        Finset.mem_erase.mpr ⟨fun he => ha (by
          have hv : k.1 = a := congrArg (fun u : ↥(insert a T : Finset K) => u.1) he
          exact hv ▸ k.2), Finset.mem_attach _ _⟩, rfl⟩)
      (fun _ _ => rfl)

private lemma cont_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma summable_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ => Real.exp (-c * (m : ℝ) ^ 2)) := by
  have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hn : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_pos (-c)).le hlt).congr
      fun n => by rw [← Real.exp_nat_mul]; congr 1; ring
  have hsq : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) :=
    hn.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n =>
      Real.exp_le_exp.mpr (by
        have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          cases n with
          | zero => simp
          | succ k =>
            have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
            nlinarith
        nlinarith)
  exact summable_int_of_nat (hsq.congr fun n => by push_cast; rfl)
    (hsq.congr fun n => by push_cast; ring_nf)

lemma summable_exp_neg_mul_kSq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : K => Real.exp (-c * kSq k)) := by
  let f1 : ℤ → ℝ := fun m => Real.exp (-c * (m : ℝ) ^ 2)
  have h1d : Summable f1 := summable_exp_neg_sq hc
  have h1nn : ∀ m : ℤ, 0 ≤ f1 m := fun _ => (Real.exp_pos _).le
  let F2 : ℤ × ℤ → ℝ := fun p => f1 p.1 * f1 p.2
  have h2 : Summable F2 := Summable.mul_of_nonneg h1d h1d h1nn h1nn
  let F3 : ℤ × (ℤ × ℤ) → ℝ := fun p => f1 p.1 * F2 p.2
  have h3 : Summable F3 := Summable.mul_of_nonneg h1d h2 h1nn (fun p => mul_nonneg (h1nn p.1) (h1nn p.2))
  let φ : K → ℤ × (ℤ × ℤ) := fun k => (k 0, (k 1, k 2))
  have hφ : Function.Injective φ := fun k1 k2 h => funext fun i => by
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun p => p.2.1) h
    · exact congrArg (fun p => p.2.2) h
  refine (h3.comp_injective hφ).congr fun k => ?_
  change f1 (k 0) * (f1 (k 1) * f1 (k 2)) = Real.exp (-c * kSq k)
  dsimp [f1]; unfold kSq
  rw [Fin.sum_univ_three, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma summable_exp_neg_modeCost (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    Summable (fun k : K => if keepMode sel k then Real.exp (-modeCost sel t b k) else 0) := by
  have hs := summable_exp_neg_mul_kSq (by positivity : 0 < t * (2 * Real.pi ^ 2))
  exact hs.of_nonneg_of_le (fun k => by split_ifs <;> positivity) fun k => by
    split_ifs
    · refine Real.exp_le_exp.mpr ?_
      unfold modeCost eps kSq
      split_ifs <;> nlinarith
    · positivity

lemma modeCost_pos {sel : Bool} {t b : ℝ} (ht : 0 < t) (hb : 0 < b) {k : K} (hk : keepMode sel k) :
    0 < modeCost sel t b k := by
  unfold modeCost
  rcases hk with rfl | hne
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [mul_nonneg ht.le (eps_nonneg k)]
  · have := eps_pos_of_ne_zero hne
    split_ifs <;> nlinarith

lemma w_eq_prod (sel : Bool) (t b : ℝ) (a : O) :
    w sel t b a = (if sel ∧ a 0 ≠ 0 then 0 else 1) *
      a.prod (fun k n => (Real.exp (-modeCost sel t b k)) ^ n) := by
  have hp : a.prod (fun k n => (Real.exp (-modeCost sel t b k)) ^ n) =
      Real.exp (-t * energy a - (if sel then 0 else b) * (number a : ℝ)) := by
    unfold Finsupp.prod energy number Finsupp.sum
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold modeCost; ring
  rw [hp]
  cases sel <;> by_cases h0 : a 0 = 0 <;> simp [w, h0]

lemma summable_log_modeCost (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    Summable (fun k : K => if keepMode sel k then -Real.log (1 - Real.exp (-modeCost sel t b k)) else 0) := by
  have hs := summable_exp_neg_modeCost sel ht hb
  have hc : ∃ c : ℝ, 0 < c ∧ ∀ k : K, keepMode sel k → c ≤ modeCost sel t b k := by
    cases sel with
    | false => exact ⟨b, hb, fun k _ => by unfold modeCost; simp; nlinarith [eps_nonneg k]⟩
    | true =>
      refine ⟨t * (2 * Real.pi ^ 2), by positivity, fun k hk => ?_⟩
      have hne : k ≠ 0 := hk.resolve_left (by decide)
      unfold modeCost eps; simp only [↓reduceIte, add_zero]
      have hge : (1 : ℝ) ≤ ∑ i : Fin 3, (k i : ℝ) ^ 2 := by
        have h1 : ∃ i : Fin 3, k i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
        obtain ⟨i₀, hi₀⟩ := h1
        have : (1 : ℝ) ≤ |(k i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
        exact (by nlinarith [sq_abs (k i₀ : ℝ)] : (1 : ℝ) ≤ (k i₀ : ℝ) ^ 2).trans
          (Finset.single_le_sum (f := fun i : Fin 3 => (k i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
      calc t * (2 * Real.pi ^ 2) = t * (2 * Real.pi ^ 2) * 1 := by ring
        _ ≤ t * (2 * Real.pi ^ 2) * ∑ i : Fin 3, (k i : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hge (by positivity)
        _ = t * (2 * Real.pi ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2) := by ring
  obtain ⟨c, hcpos, hclb⟩ := hc
  let r₀ := Real.exp (-c)
  have hr₀_lt : r₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine (hs.mul_left ((1 - r₀)⁻¹)).of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · split_ifs with hk
    · have hp : Real.exp (-modeCost sel t b k) < 1 := Real.exp_lt_one_iff.mpr (by linarith [modeCost_pos ht hb hk])
      have hlog : Real.log (1 - Real.exp (-modeCost sel t b k)) ≤ 0 :=
        Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-modeCost sel t b k)])
      linarith
    · rfl
  · split_ifs with hk
    · set x := Real.exp (-modeCost sel t b k)
      have hx0 : 0 < x := Real.exp_pos _
      have hxr : x ≤ r₀ := Real.exp_le_exp.mpr (by linarith [hclb k hk])
      have h1x : 0 < 1 - x := by linarith
      have hlog : -Real.log (1 - x) ≤ x / (1 - x) := by
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
        rw [Real.log_inv] at this
        have he : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1x.ne']; ring
        linarith
      calc -Real.log (1 - x) ≤ x / (1 - x) := hlog
        _ ≤ x / (1 - r₀) := div_le_div_of_nonneg_left hx0.le (by linarith) (by linarith)
        _ = (1 - r₀)⁻¹ * x := by ring
    · simp

lemma summable_w_and_z_eq (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    Summable (w sel t b) ∧ z sel t b = Zcont sel t b ∧ 0 < z sel t b := by
  let g : K → ℝ := fun k => if keepMode sel k then Real.exp (-modeCost sel t b k) else 0
  have hg_nn : ∀ k, 0 ≤ g k := fun k => by dsimp [g]; split_ifs <;> positivity
  have hg_lt : ∀ k, g k < 1 := fun k => by
    dsimp [g]; split_ifs with hk
    · exact Real.exp_lt_one_iff.mpr (by linarith [modeCost_pos ht hb hk])
    · norm_num
  have hlog_sum := summable_log_modeCost sel ht hb
  have hw_eq : ∀ a : O, w sel t b a = a.prod (fun k n => g k ^ n) := fun a => by
    rw [w_eq_prod]
    by_cases hbad : sel = true ∧ a 0 ≠ 0
    · rw [if_pos hbad, zero_mul]
      symm
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hbad.2) ?_
      have hk : ¬ keepMode sel 0 := by
        unfold keepMode; rw [hbad.1]; simp
      dsimp [g]; rw [if_neg hk, zero_pow hbad.2]
    · rw [if_neg hbad, one_mul]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkp : keepMode sel k := by
        unfold keepMode
        cases sel with
        | false => left; rfl
        | true => right; intro h0; subst h0; exact hbad ⟨rfl, Finsupp.mem_support_iff.mp hk⟩
      dsimp [g]; rw [if_pos hkp]
  -- Prove `HasSum (w sel t b) (Zcont sel t b)` by finite exhaustion over `S : Finset K`!
  have hfin_prod : ∀ S : Finset K,
      (∑' a : {a : O // a.support ⊆ S}, w sel t b a.1) = ∏ k ∈ S, (1 - g k)⁻¹ := fun S => by
    let e : (S → ℕ) ≃ {a : O // a.support ⊆ S} :=
      { toFun := fun f => ⟨∑ k : S, Finsupp.single k.1 (f k), by
          intro x hx
          have hnz := Finsupp.mem_support_iff.mp hx
          change (∑ k : S, Finsupp.single k.1 (f k)) x ≠ 0 at hnz
          rw [finsupp_sum_apply_O] at hnz
          by_contra hxS
          refine hnz (Finset.sum_eq_zero fun k _ => ?_)
          have hne : k.1 ≠ x := fun h => hxS (h ▸ k.2)
          exact Finsupp.single_eq_of_ne hne.symm⟩
        invFun := fun a k => a.1 k.1
        left_inv := fun f => by
          ext k
          change (∑ j : S, Finsupp.single j.1 (f j)) k.1 = f k
          rw [finsupp_sum_apply_O, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; exact Finsupp.single_eq_of_ne (fun h => hjk (Subtype.ext h.symm))
          · intro h; exact absurd (Finset.mem_univ k) h
        right_inv := fun a => by
          apply Subtype.ext; ext x
          change (∑ j : S, Finsupp.single j.1 (a.1 j.1)) x = a.1 x
          rw [finsupp_sum_apply_O]
          by_cases hxS : x ∈ S
          · rw [Finset.sum_eq_single (⟨x, hxS⟩ : ↥S)]
            · simp
            · intro j _ hj; exact Finsupp.single_eq_of_ne (fun h => hj (Subtype.ext h.symm))
            · intro h; exact absurd (Finset.mem_univ (⟨x, hxS⟩ : ↥S)) h
          · rw [Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (fun h => hxS (by
              have : x = j.1 := h; exact this ▸ j.2))]
            symm; by_contra hnz; exact hxS (a.2 (Finsupp.mem_support_iff.mpr hnz)) }
    have hsum_e : ∀ f : S → ℕ, w sel t b (e f).1 = ∏ k : S, g k.1 ^ f k := fun f => by
      rw [hw_eq]
      unfold Finsupp.prod
      have h1 : ∏ k ∈ (e f).1.support, g k ^ (e f).1 k = ∏ k ∈ S, g k ^ (e f).1 k :=
        Finset.prod_subset (e f).2 fun k _ hk => by
          have : (e f).1 k = 0 := by simpa [Finsupp.mem_support_iff] using hk
          rw [this, pow_zero]
      rw [h1, ← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1; exact congrFun (e.left_inv f) k
    have hs_prod := finset_hasSum_prod g hg_nn hg_lt S
    have hts : (∑' a : {a : O // a.support ⊆ S}, w sel t b a.1) = ∑' f : S → ℕ, w sel t b (e f).1 :=
      (e.tsum_eq (fun a => w sel t b a.1)).symm
    rw [hts]
    simp_rw [hsum_e]
    exact hs_prod.tsum_eq
  have hprod_le : ∀ S : Finset K, ∏ k ∈ S, (1 - g k)⁻¹ ≤ Zcont sel t b := fun S => by
    have heq : ∏ k ∈ S, (1 - g k)⁻¹ =
        Real.exp (∑ k ∈ S, if keepMode sel k then -Real.log (1 - Real.exp (-modeCost sel t b k)) else 0) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp [g]; split_ifs with hk
      · have hmc : 0 < modeCost sel t b k := modeCost_pos ht hb hk
        have hexp : Real.exp (-modeCost sel t b k) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hpos : 0 < 1 - Real.exp (-modeCost sel t b k) := by linarith
        have hl : Real.exp (-Real.log (1 - Real.exp (-modeCost sel t b k))) =
            (1 - Real.exp (-modeCost sel t b k))⁻¹ := by
          rw [Real.exp_neg, Real.exp_log hpos]
        exact hl.symm
      · simp
    rw [heq]; unfold Zcont
    refine Real.exp_le_exp.mpr (hlog_sum.sum_le_tsum S fun k _ => ?_)
    split_ifs with hk
    · have hmc : 0 < modeCost sel t b k := modeCost_pos ht hb hk
      have hexp_lt : Real.exp (-modeCost sel t b k) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hexp_pos : 0 < Real.exp (-modeCost sel t b k) := Real.exp_pos _
      have hlog_le : Real.log (1 - Real.exp (-modeCost sel t b k)) ≤ 0 :=
        Real.log_nonpos (by linarith) (by linarith)
      linarith
    · rfl
  have hsumm : Summable (w sel t b) := by
    refine summable_of_sum_le (c := Zcont sel t b) (fun a => by unfold w; split_ifs <;> positivity) fun F => ?_
    let S := F.biUnion fun a => a.support
    let Fs : Finset {a : O // a.support ⊆ S} := F.attach.image fun a => ⟨a.1, Finset.subset_biUnion_of_mem _ a.2⟩
    have hsum_eq : ∑ a ∈ F, w sel t b a = ∑ a ∈ Fs, w sel t b a.1 := by
      refine Finset.sum_bij (fun a ha => ⟨a, Finset.subset_biUnion_of_mem _ ha⟩)
        (fun a ha => Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun b hb => by obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hb; exact ⟨a, ha, rfl⟩)
        (fun k _ => by simp)
    rw [hsum_eq]
    have hsub_summ : Summable (fun a : {a : O // a.support ⊆ S} => w sel t b a.1) := by
      let e : (S → ℕ) ≃ {a : O // a.support ⊆ S} :=
        { toFun := fun f => ⟨∑ k : S, Finsupp.single k.1 (f k), by
            intro x hx; have hnz := Finsupp.mem_support_iff.mp hx
            change (∑ k : S, Finsupp.single k.1 (f k)) x ≠ 0 at hnz
            rw [finsupp_sum_apply_O] at hnz
            by_contra hxS; exact hnz (Finset.sum_eq_zero fun k _ => Finsupp.single_eq_of_ne fun h => hxS (h ▸ k.2))⟩
          invFun := fun a k => a.1 k.1
          left_inv := fun f => by
            ext k; change (∑ j : S, Finsupp.single j.1 (f j)) k.1 = f k
            rw [finsupp_sum_apply_O, Finset.sum_eq_single k]
            · simp
            · intro j _ hjk; exact Finsupp.single_eq_of_ne fun h => hjk (Subtype.ext h.symm)
            · intro h; exact absurd (Finset.mem_univ k) h
          right_inv := fun a => by
            apply Subtype.ext; ext x; change (∑ j : S, Finsupp.single j.1 (a.1 j.1)) x = a.1 x
            rw [finsupp_sum_apply_O]
            by_cases hxS : x ∈ S
            · rw [Finset.sum_eq_single ⟨x, hxS⟩]
              · simp
              · intro j _ hj; exact Finsupp.single_eq_of_ne fun h => hj (Subtype.ext h.symm)
              · intro h; exact absurd (Finset.mem_univ (⟨x, hxS⟩ : ↥S)) h
            · rw [Finset.sum_eq_zero fun j _ => by
                rw [Finsupp.single_apply, ite_eq_right (fun h : j.1 = x => hxS (h ▸ j.2))]]
              symm; by_contra hnz; exact hxS (a.2 (Finsupp.mem_support_iff.mpr hnz)) }
      have hsp := (finset_hasSum_prod g hg_nn hg_lt S).summable
      have hcomp := (hsp.comp_injective e.symm.injective).congr
        (g := fun a : {a : O // a.support ⊆ S} => w sel t b a.1) fun a => by
        have h1 : a = e (e.symm a) := (e.apply_symm_apply a).symm
        conv_rhs => rw [h1, hw_eq]
        unfold Finsupp.prod
        rw [Finset.prod_subset (e (e.symm a)).2 fun k _ hk => by
          have : (e (e.symm a)).1 k = 0 := by simpa [Finsupp.mem_support_iff] using hk
          dsimp only; rw [this, pow_zero]]
        rw [← Finset.prod_coe_sort S]
        exact Finset.prod_congr rfl fun k _ =>
          congrArg (fun n : ℕ => g k.1 ^ n)
            ((congrArg (fun u : {a : O // a.support ⊆ S} => u.1 k.1) (e.apply_symm_apply a)).symm)
      exact hcomp
    calc ∑ a ∈ Fs, w sel t b a.1
        ≤ ∑' a : {a : O // a.support ⊆ S}, w sel t b a.1 :=
          hsub_summ.sum_le_tsum Fs fun _ _ => by unfold w; split_ifs <;> positivity
      _ = ∏ k ∈ S, (1 - g k)⁻¹ := hfin_prod S
      _ ≤ Zcont sel t b := hprod_le S
  have hle : z sel t b ≤ Zcont sel t b :=
    hsumm.tsum_le_of_sum_le fun F => by
      let S := F.biUnion fun a => a.support
      let Fs : Finset {a : O // a.support ⊆ S} := F.attach.image fun a => ⟨a.1, Finset.subset_biUnion_of_mem _ a.2⟩
      have hsum_eq : ∑ a ∈ F, w sel t b a = ∑ a ∈ Fs, w sel t b a.1 :=
        Finset.sum_bij (fun a ha => ⟨a, Finset.subset_biUnion_of_mem _ ha⟩)
          (fun a ha => Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun b hb => by obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hb; exact ⟨a, ha, rfl⟩)
          (fun k _ => by simp)
      rw [hsum_eq]
      have hsub := hsumm.comp_injective (Subtype.val_injective (p := fun a : O => a.support ⊆ S))
      exact (hsub.sum_le_tsum Fs fun a _ => by
          cases sel <;> simp [w]
          · exact (Real.exp_pos _).le
          · split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]).trans
        ((hfin_prod S).le.trans (hprod_le S))
  have hge : Zcont sel t b ≤ z sel t b := by
    have hfin_le : ∀ S : Finset K, ∏ k ∈ S, (1 - g k)⁻¹ ≤ z sel t b := fun S => by
      rw [← hfin_prod S]
      have h1 : (∑' a : {a : O // a.support ⊆ S}, w sel t b a.1) =
          ∑' a : O, if a.support ⊆ S then w sel t b a else 0 := by
        rw [← tsum_subtype_eq_of_support_subset
          (f := fun a : O => if a.support ⊆ S then w sel t b a else 0)
          (s := {a : O | a.support ⊆ S}) (fun a ha => by by_contra h; exact h (by
            have : ¬ a.support ⊆ S := h; simp [this] at ha))]
        exact tsum_congr fun a => by simp [show a.1.support ⊆ S from a.2]
      rw [h1]
      have hw_nn : ∀ a : O, 0 ≤ w sel t b a := fun a => by
        cases sel <;> simp [w]; exact (Real.exp_pos _).le
        · split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
      have hs_ind : Summable (fun a : O => if a.support ⊆ S then w sel t b a else 0) :=
        hsumm.of_nonneg_of_le (fun a => by split_ifs <;> [exact hw_nn a; exact le_rfl])
          (fun a => by split_ifs <;> [exact le_rfl; exact hw_nn a])
      exact hs_ind.tsum_le_tsum (fun a => by split_ifs <;> [exact le_rfl; exact hw_nn a]) hsumm
    have hz_pos : 0 < z sel t b :=
      lt_of_lt_of_le (by cases sel <;> simp [w, energy, number] : 0 < w sel t b 0)
        (hsumm.le_tsum 0 fun a _ => by cases sel <;> simp [w]; exact (Real.exp_pos _).le; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])
    have hlog_le : ∀ S : Finset K,
        (∑ k ∈ S, if keepMode sel k then -Real.log (1 - Real.exp (-modeCost sel t b k)) else 0) ≤
        Real.log (z sel t b) := fun S => by
      have heq : ∏ k ∈ S, (1 - g k)⁻¹ =
          Real.exp (∑ k ∈ S, if keepMode sel k then -Real.log (1 - Real.exp (-modeCost sel t b k)) else 0) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp [g]; split_ifs with hk
        · have hmc : 0 < modeCost sel t b k := modeCost_pos ht hb hk
          have hexp : Real.exp (-modeCost sel t b k) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          have hpos : 0 < 1 - Real.exp (-modeCost sel t b k) := by linarith
          have hl : Real.exp (-Real.log (1 - Real.exp (-modeCost sel t b k))) =
              (1 - Real.exp (-modeCost sel t b k))⁻¹ := by
            rw [Real.exp_neg, Real.exp_log hpos]
          exact hl.symm
        · simp
      rw [← Real.exp_le_exp, Real.exp_log hz_pos, ← heq]
      exact hfin_le S
    have hsum_le := hlog_sum.tsum_le_of_sum_le hlog_le
    unfold Zcont
    rwa [← Real.exp_log hz_pos, Real.exp_le_exp]
  refine ⟨hsumm, le_antisymm hle hge, ?_⟩
  rw [le_antisymm hle hge]; unfold Zcont; exact Real.exp_pos _

/-! ### Part 2: Smooth 1-periodic functions on `Tor3` — rapid Fourier decay & inversion -/

lemma smoothPer_partial {f : Tor3 → ℂ} (hf : smoothPer f) (i : Fin 3) :
    smoothPer (fun x => fderiv ℝ f x (Pi.single i 1)) := by
  constructor
  · have hcd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fderiv ℝ f) :=
      hf.1.fderiv_right (by norm_cast)
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))).contDiff.comp hcd
  · intro x k
    have hshift : (fun y : Tor3 => f (fun j => y j + (k j : ℝ))) = f := funext fun y => hf.2 y k
    have hd := congrArg (fun g : Tor3 → ℂ => fderiv ℝ g x (Pi.single i 1)) hshift
    have hcomp : fderiv ℝ (fun y : Tor3 => f (fun j => y j + (k j : ℝ))) x =
        fderiv ℝ f (fun j => x j + (k j : ℝ)) := by
      change fderiv ℝ (fun y : Tor3 => f (y + fun j => (k j : ℝ))) x = _
      exact fderiv_comp_add_right (fun j => (k j : ℝ))
    rw [hcomp] at hd
    exact hd

lemma unit_cube_integral_split (i : Fin 3) (g : Tor3 → ℂ) (hg : Continuous g) :
    ∫ x in Set.Icc (0 : Tor3) (fun _ => 1), g x =
    ∫ q : Fin 2 → ℝ, (∫ u in (0 : ℝ)..1, g (i.insertNth u q))
      ∂(MeasureTheory.Measure.pi fun _ : Fin 2 =>
          (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  have heq : Set.Icc (0 : Tor3) (fun _ => 1) = Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 := by
    ext x; simp [Pi.le_def]
  rw [heq]
  let μ1 := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  haveI : MeasureTheory.IsFiniteMeasure μ1 := ⟨by simp [μ1, Real.volume_Icc]⟩
  have hrest : (MeasureTheory.volume : MeasureTheory.Measure Tor3).restrict
      (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) =
      MeasureTheory.Measure.pi fun _ : Fin 3 => μ1 := by
    rw [show (MeasureTheory.volume : MeasureTheory.Measure Tor3) =
      MeasureTheory.Measure.pi fun _ : Fin 3 => (MeasureTheory.volume : MeasureTheory.Measure ℝ) from rfl,
      MeasureTheory.Measure.restrict_pi_pi]
  rw [hrest]
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ1) i
  have h1 : ∫ x : Fin 3 → ℝ, g x ∂(MeasureTheory.Measure.pi fun _ => μ1) =
      ∫ p : ℝ × (Fin 2 → ℝ), g (i.insertNth p.1 p.2)
        ∂(μ1.prod (MeasureTheory.Measure.pi fun _ : Fin 2 => μ1)) := by
    rw [← hmp.integral_comp' (g := fun p : ℝ × (Fin 2 → ℝ) => g (i.insertNth p.1 p.2))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    congr 1
    exact (Fin.insertNth_self_removeNth i x).symm
  rw [h1]
  have hint : MeasureTheory.Integrable (fun p : ℝ × (Fin 2 → ℝ) => g (i.insertNth p.1 p.2))
      (μ1.prod (MeasureTheory.Measure.pi fun _ : Fin 2 => μ1)) := by
    have hsupp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hcont : Continuous (fun p : ℝ × (Fin 2 → ℝ) => g (i.insertNth p.1 p.2)) :=
      hg.comp (continuous_pi fun j => by
        by_cases hj : j = i
        · subst hj
          exact continuous_fst.congr fun p => (Fin.insertNth_apply_same (α := fun _ => ℝ) j p.1 p.2).symm
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          exact ((continuous_apply k).comp continuous_snd).congr fun p =>
            (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i p.1 p.2 k).symm)
    have hpr : μ1.prod (MeasureTheory.Measure.pi fun _ : Fin 2 => μ1) =
        (MeasureTheory.volume.prod (MeasureTheory.Measure.pi fun _ : Fin 2 => (MeasureTheory.volume : MeasureTheory.Measure ℝ))).restrict
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) := by
      dsimp [μ1]; rw [← MeasureTheory.Measure.restrict_pi_pi, ← MeasureTheory.Measure.prod_restrict]
    rw [hpr]
    exact hcont.continuousOn.integrableOn_compact hsupp
  rw [MeasureTheory.integral_prod_symm _ hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact MeasureTheory.integral_Icc_eq_integral_Ioc

lemma hat_partial_eq {f : Tor3 → ℂ} (hf : smoothPer f) (i : Fin 3) (k : K) :
    hat (fun x => fderiv ℝ f x (Pi.single i 1)) k =
      Complex.I * ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * hat f k := by
  have hibp1d : ∀ (φ : ℝ → ℂ) (m : ℤ), ContDiff ℝ 1 φ → φ 1 = φ 0 →
      (∫ u in (0 : ℝ)..1, Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) * u : ℝ) : ℂ)) * deriv φ u) =
      Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) *
        ∫ u in (0 : ℝ)..1, Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) * u : ℝ) : ℂ)) * φ u :=
    fun φ m hφ hper => by
      let c : ℂ := -Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)
      let e : ℝ → ℂ := fun u => Complex.exp (c * u)
      have he_eq : ∀ u : ℝ, Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) * u : ℝ) : ℂ)) = e u :=
        fun u => by dsimp [e, c]; congr 1; push_cast; ring
      simp_rw [he_eq]
      have hde : ∀ u : ℝ, HasDerivAt e (c * e u) u := fun u => by
        have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
        simpa [e, mul_comm] using h1.cexp
      have hdφ : ∀ u : ℝ, HasDerivAt φ (deriv φ u) u := fun u =>
        (hφ.differentiable (by norm_num)).differentiableAt.hasDerivAt
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := 0) (b := 1) (u := e) (v := φ) (u' := fun u => c * e u) (v' := deriv φ)
        (fun u _ => hde u) (fun u _ => hdφ u)
        ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _)
        ((hφ.continuous_deriv (by norm_num)).intervalIntegrable _ _)
      have hb : e 1 * φ 1 - e 0 * φ 0 = 0 := by
        have he1 : e 1 = 1 := by
          dsimp [e, c]
          rw [show -Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (1 : ℂ) =
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I (-m)
        have he0 : e 0 = 1 := by simp [e]
        rw [he1, he0, hper, sub_self]
      rw [h, hb, zero_sub]
      rw [show (∫ u in (0 : ℝ)..1, c * e u * φ u) = c * ∫ u in (0 : ℝ)..1, e u * φ u by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ => by ring]
      dsimp [c]; ring
  have hcf : Continuous f := hf.1.continuous
  have hcd : Continuous (fun x => fderiv ℝ f x (Pi.single i 1)) := (smoothPer_partial hf i).1.continuous
  have hce : Continuous (fun x : Tor3 => Complex.exp (-Complex.I * ((2 * Real.pi * ∑ j : Fin 3, (k j : ℝ) * x j : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (cont_finset_sum Finset.univ (fun j (x : Tor3) => (k j : ℝ) * x j) fun j _ => continuous_const.mul (continuous_apply j)))))
  unfold hat
  rw [unit_cube_integral_split i (fun x => Complex.exp (-Complex.I * ((2 * Real.pi * ∑ j : Fin 3, (k j : ℝ) * x j : ℝ) : ℂ)) * fderiv ℝ f x (Pi.single i 1)) (hce.mul hcd),
    unit_cube_integral_split i (fun x => Complex.exp (-Complex.I * ((2 * Real.pi * ∑ j : Fin 3, (k j : ℝ) * x j : ℝ) : ℂ)) * f x) (hce.mul hcf),
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  let x : Tor3 := i.insertNth 0 q
  have hupd : ∀ u : ℝ, i.insertNth u q = Function.update x i u := fun u => by
    ext j; refine Fin.succAboveCases i ?_ ?_ j
    · simp [x, Function.update]
    · intro r; simp [x, Function.update, Fin.succAbove_ne]
  simp_rw [hupd]
  have hderiv_at : ∀ u : ℝ,
      deriv (fun s : ℝ => f (Function.update x i s)) u =
        fderiv ℝ f (Function.update x i u) (Pi.single i 1) := fun u => by
    have hline : HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i 1) u := by
      refine hasDerivAt_pi.mpr fun j => ?_
      by_cases hj : j = i
      · subst hj; simpa [Function.update] using hasDerivAt_id' u
      · simpa [Function.update, hj, Pi.single_eq_of_ne hj] using hasDerivAt_const u (x j)
    have hfd := (hf.1.differentiable (by norm_cast)).differentiableAt.hasFDerivAt (x := Function.update x i u)
    exact (hfd.comp_hasDerivAt u hline).deriv
  have hcont_line : ContDiff ℝ 1 (fun s : ℝ => f (Function.update x i s)) :=
    (hf.1.of_le (by norm_cast)).comp (contDiff_pi.mpr fun j => by
      by_cases hj : j = i
      · subst hj
        have h1 : (fun s : ℝ => Function.update x j s j) = id := funext fun s => by simp
        rw [h1]; exact contDiff_id
      · simpa [Function.update, hj] using contDiff_const)
  have hper_line : f (Function.update x i 1) = f (Function.update x i 0) := by
    have := hf.2 (Function.update x i 0) (Pi.single i (1 : ℤ))
    have heq : (fun j => Function.update x i 0 j + (((Pi.single i (1 : ℤ) : K) j : ℤ) : ℝ)) =
        Function.update x i 1 := by
      ext j; by_cases hj : j = i
      · subst hj; simp [Function.update]
      · simp [Function.update, hj, Pi.single_eq_of_ne hj]
    rwa [heq] at this
  let constPhase : ℂ := Complex.exp (-Complex.I * ((2 * Real.pi * ∑ j ∈ Finset.univ.erase i, (k j : ℝ) * x j : ℝ) : ℂ))
  have hfac : ∀ u : ℝ,
      Complex.exp (-Complex.I * ((2 * Real.pi * ∑ j : Fin 3, (k j : ℝ) * Function.update x i u j : ℝ) : ℂ)) =
      constPhase * Complex.exp (-Complex.I * ((2 * Real.pi * (k i : ℝ) * u : ℝ) : ℂ)) := fun u => by
    dsimp [constPhase]; rw [← Complex.exp_add]; congr 1
    have hs : ∑ j : Fin 3, (k j : ℝ) * Function.update x i u j =
        (∑ j ∈ Finset.univ.erase i, (k j : ℝ) * x j) + (k i : ℝ) * u := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => by simp [Function.update, (Finset.mem_erase.mp hj).1]
      · simp [Function.update]
    rw [hs]; push_cast; ring
  simp_rw [hfac, ← hderiv_at, mul_assoc, intervalIntegral.integral_const_mul]
  have hib := hibp1d (fun s : ℝ => f (Function.update x i s)) (k i) hcont_line hper_line
  simp_rw [mul_assoc] at hib ⊢
  rw [hib]; ring

lemma hat_decay_pow {f : Tor3 → ℂ} (hf : smoothPer f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : K, (1 + kSq k) ^ m * ‖hat f k‖ ≤ C := by
  have hcoord : ∀ (g : Tor3 → ℂ), smoothPer g → ∀ (i : Fin 3) (n : ℕ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : K, |(k i : ℝ)| ^ n * ‖hat g k‖ ≤ C := fun g hg i n => by
    induction n generalizing g with
    | zero =>
      have hbd : IsCompact (Set.Icc (0 : Tor3) (fun _ => 1)) := by
        rw [show Set.Icc (0 : Tor3) (fun _ => 1) = Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 by
          ext x; simp [Pi.le_def]]
        exact isCompact_univ_pi fun _ => isCompact_Icc
      obtain ⟨M, hM⟩ := hbd.exists_bound_of_continuousOn hg.1.continuous.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun k => ?_⟩
      simp only [pow_zero, one_mul]
      calc ‖hat g k‖
          ≤ ∫ x in Set.Icc (0 : Tor3) (fun _ => 1),
              ‖Complex.exp (-Complex.I * ((2 * Real.pi * ∑ j : Fin 3, (k j : ℝ) * x j : ℝ) : ℂ)) * g x‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _x in Set.Icc (0 : Tor3) (fun _ => 1), max M 0 := by
            refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (MeasureTheory.integrableOn_const (hs := hbd.measure_lt_top.ne))
              (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_)
            dsimp only
            rw [norm_mul, show ‖Complex.exp (-Complex.I * ((2 * Real.pi * ∑ j : Fin 3, (k j : ℝ) * x j : ℝ) : ℂ))‖ = 1 by
              rw [show -Complex.I * ((2 * Real.pi * ∑ j : Fin 3, (k j : ℝ) * x j : ℝ) : ℂ) =
                ((-(2 * Real.pi * ∑ j : Fin 3, (k j : ℝ) * x j) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I], one_mul]
            exact (hM x hx).trans (le_max_left _ _)
        _ = max M 0 := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real]
            have hv : (MeasureTheory.volume (Set.Icc (0 : Tor3) (fun _ => 1))).toReal = 1 := by
              rw [show Set.Icc (0 : Tor3) (fun _ => 1) = Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 by
                ext x; simp [Pi.le_def],
                show (MeasureTheory.volume : MeasureTheory.Measure Tor3) =
                  MeasureTheory.Measure.pi fun _ : Fin 3 => (MeasureTheory.volume : MeasureTheory.Measure ℝ) from rfl,
                MeasureTheory.Measure.pi_pi]
              simp [Real.volume_Icc]
            rw [hv, one_mul]
    | succ n ih =>
      obtain ⟨C, hC, hCb⟩ := ih _ (smoothPer_partial hg i)
      refine ⟨C / (2 * Real.pi), div_nonneg hC (by positivity), fun k => ?_⟩
      have h1 := hCb k
      rw [hat_partial_eq hg i k, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
      rw [div_eq_mul_inv]
      have h2 : (2 * Real.pi) * (|(k i : ℝ)| ^ (n + 1) * ‖hat g k‖) ≤ C := by
        rw [pow_succ]; linarith
      calc |(k i : ℝ)| ^ (n + 1) * ‖hat g k‖
          = ((2 * Real.pi) * (|(k i : ℝ)| ^ (n + 1) * ‖hat g k‖)) * (2 * Real.pi)⁻¹ := by
            field_simp [Real.pi_pos.ne']
        _ ≤ C * (2 * Real.pi)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
  obtain ⟨C0, hC0, h0⟩ := hcoord f hf 0 0
  obtain ⟨C1, hC1, h1⟩ := hcoord f hf 0 (2 * m)
  obtain ⟨C2, hC2, h2⟩ := hcoord f hf 1 (2 * m)
  obtain ⟨C3, hC3, h3⟩ := hcoord f hf 2 (2 * m)
  refine ⟨4 ^ m * (C0 + C1 + C2 + C3), by positivity, fun k => ?_⟩
  have hmax : (1 + kSq k) ^ m ≤ 4 ^ m * (1 + |(k 0 : ℝ)| ^ (2 * m) + |(k 1 : ℝ)| ^ (2 * m) + |(k 2 : ℝ)| ^ (2 * m)) := by
    let M : ℝ := max 1 (max ((k 0 : ℝ) ^ 2) (max ((k 1 : ℝ) ^ 2) ((k 2 : ℝ) ^ 2)))
    have hsum_le : 1 + kSq k ≤ 4 * M := by
      unfold kSq; rw [Fin.sum_univ_three]
      have a0 : 1 ≤ M := le_max_left _ _
      have a1 : (k 0 : ℝ) ^ 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have a2 : (k 1 : ℝ) ^ 2 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have a3 : (k 2 : ℝ) ^ 2 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith
    have hMm : M ^ m ≤ 1 + |(k 0 : ℝ)| ^ (2 * m) + |(k 1 : ℝ)| ^ (2 * m) + |(k 2 : ℝ)| ^ (2 * m) := by
      have hp : ∀ j : Fin 3, ((k j : ℝ) ^ 2) ^ m = |(k j : ℝ)| ^ (2 * m) := fun j => by
        rw [pow_mul, sq_abs]
      rcases max_choice 1 (max ((k 0 : ℝ) ^ 2) (max ((k 1 : ℝ) ^ 2) ((k 2 : ℝ) ^ 2))) with hm | hm
      · dsimp [M]; rw [hm, one_pow]
        linarith [show 0 ≤ |(k 0 : ℝ)| ^ (2 * m) by positivity,
          show 0 ≤ |(k 1 : ℝ)| ^ (2 * m) by positivity,
          show 0 ≤ |(k 2 : ℝ)| ^ (2 * m) by positivity]
      · rcases max_choice ((k 0 : ℝ) ^ 2) (max ((k 1 : ℝ) ^ 2) ((k 2 : ℝ) ^ 2)) with h' | h'
        · dsimp [M]; rw [hm, h', hp 0]; linarith [show 0 ≤ |(k 1 : ℝ)| ^ (2 * m) by positivity, show 0 ≤ |(k 2 : ℝ)| ^ (2 * m) by positivity]
        · rcases max_choice ((k 1 : ℝ) ^ 2) ((k 2 : ℝ) ^ 2) with h'' | h''
          · dsimp [M]; rw [hm, h', h'', hp 1]; linarith [show 0 ≤ |(k 0 : ℝ)| ^ (2 * m) by positivity, show 0 ≤ |(k 2 : ℝ)| ^ (2 * m) by positivity]
          · dsimp [M]; rw [hm, h', h'', hp 2]; linarith [show 0 ≤ |(k 0 : ℝ)| ^ (2 * m) by positivity, show 0 ≤ |(k 1 : ℝ)| ^ (2 * m) by positivity]
    calc (1 + kSq k) ^ m ≤ (4 * M) ^ m := pow_le_pow_left₀ (by unfold kSq; positivity) hsum_le m
      _ = 4 ^ m * M ^ m := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hMm (by positivity)
  calc (1 + kSq k) ^ m * ‖hat f k‖
      ≤ 4 ^ m * (1 + |(k 0 : ℝ)| ^ (2 * m) + |(k 1 : ℝ)| ^ (2 * m) + |(k 2 : ℝ)| ^ (2 * m)) * ‖hat f k‖ :=
        mul_le_mul_of_nonneg_right hmax (norm_nonneg _)
    _ = 4 ^ m * (‖hat f k‖ + |(k 0 : ℝ)| ^ (2 * m) * ‖hat f k‖ + |(k 1 : ℝ)| ^ (2 * m) * ‖hat f k‖ + |(k 2 : ℝ)| ^ (2 * m) * ‖hat f k‖) := by ring
    _ ≤ 4 ^ m * (C0 + C1 + C2 + C3) := by
        have h0' := h0 k; simp only [pow_zero, one_mul] at h0'
        nlinarith [h1 k, h2 k, h3 k, show (0 : ℝ) ≤ 4 ^ m by positivity]

lemma summable_inv_one_add_kSq_sq : Summable (fun k : K => (1 + kSq k) ^ (-2 : ℤ)) := by
  have h1d : Summable (fun m : ℤ => (1 + (m : ℝ) ^ 2)⁻¹) := by
    have hnat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) := by
      have hp : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      refine (summable_nat_add_iff 1).mp ((hp.comp_injective Nat.succ_injective).of_nonneg_of_le
        (fun _ => by positivity) fun n =>
          inv_anti₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2) (by linarith))
    exact summable_int_of_nat (hnat.congr fun n => by push_cast; rfl)
      (hnat.congr fun n => by push_cast; ring_nf)
  -- Use `AM-GM` / `(1 + a^2 + b^2 + c^2)^2 ≥ (1+a^2)^(2/3) * ...` — simpler: `(1 + k0^2)(1 + k1^2)(1 + k2^2) ≤ (1 + kSq k)^3`!
  -- Actually `∑ (1 + kSq k)^(-2)` follows from `∑ (1 + k0^2)^{-1} (1 + k1^2)^{-1}`? No, use `(1+kSq k)^(-2) ≤ (1+k0^2)^{-2/3} (1+k1^2)^{-2/3} (1+k2^2)^{-2/3}` (`p = 4/3 > 1`!)
  have hp : Summable (fun m : ℤ => ((1 + (m : ℝ) ^ 2) ^ ((2 : ℝ) / 3))⁻¹) := by
    have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ) ^ 2) ^ ((2 : ℝ) / 3))⁻¹) := by
      have hr : Summable (fun n : ℕ => ((n : ℝ) ^ ((4 : ℝ) / 3))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4 / 3)
      refine (summable_nat_add_iff 1).mp ((hr.comp_injective Nat.succ_injective).of_nonneg_of_le
        (fun _ => by positivity) fun n => by
          have hpos : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
          refine inv_anti₀ (Real.rpow_pos_of_pos hpos _) ?_
          have h1 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
          calc ((n + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) = (((n + 1 : ℕ) : ℝ) ^ 2) ^ ((2 : ℝ) / 3) := by
                rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2, ← Real.rpow_mul hpos.le]; norm_num
            _ ≤ (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h1 (by positivity))
    exact summable_int_of_nat (hnat.congr fun n => by push_cast; rfl)
      (hnat.congr fun n => by push_cast; ring_nf)
  have hprod : Summable (fun k : K =>
      ((1 + (k 0 : ℝ) ^ 2) ^ ((2 : ℝ) / 3))⁻¹ *
      ((1 + (k 1 : ℝ) ^ 2) ^ ((2 : ℝ) / 3))⁻¹ *
      ((1 + (k 2 : ℝ) ^ 2) ^ ((2 : ℝ) / 3))⁻¹) := by
    have h2 := hp.mul_of_nonneg hp (fun _ => by positivity) (fun _ => by positivity)
    have h3 := hp.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)
    let e : K ≃ ℤ × (ℤ × ℤ) :=
      { toFun := fun k => (k 0, (k 1, k 2))
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun k => by ext i; fin_cases i <;> rfl
        right_inv := fun p => by cases p with | mk a q => cases q; rfl }
    exact (h3.comp_injective e.injective).congr fun k => by dsimp [e]; ring
  refine hprod.of_nonneg_of_le (fun _ => by unfold kSq; positivity) fun k => ?_
  have hb : ∀ j : Fin 3, 1 + (k j : ℝ) ^ 2 ≤ 1 + kSq k := fun j => by
    unfold kSq
    linarith [Finset.single_le_sum (f := fun i : Fin 3 => (k i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)]
  have hpos : 0 < 1 + kSq k := by unfold kSq; positivity
  rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
    show (((1 + (k 0 : ℝ) ^ 2) ^ ((2 : ℝ) / 3))⁻¹ *
      ((1 + (k 1 : ℝ) ^ 2) ^ ((2 : ℝ) / 3))⁻¹ *
      ((1 + (k 2 : ℝ) ^ 2) ^ ((2 : ℝ) / 3))⁻¹) =
      ((1 + (k 0 : ℝ) ^ 2) ^ ((2 : ℝ) / 3) *
      (1 + (k 1 : ℝ) ^ 2) ^ ((2 : ℝ) / 3) *
      (1 + (k 2 : ℝ) ^ 2) ^ ((2 : ℝ) / 3))⁻¹ by rw [mul_inv, mul_inv]]
  refine inv_anti₀ (by positivity) ?_
  calc (1 + (k 0 : ℝ) ^ 2) ^ ((2 : ℝ) / 3) *
      (1 + (k 1 : ℝ) ^ 2) ^ ((2 : ℝ) / 3) *
      (1 + (k 2 : ℝ) ^ 2) ^ ((2 : ℝ) / 3)
      ≤ (1 + kSq k) ^ ((2 : ℝ) / 3) * (1 + kSq k) ^ ((2 : ℝ) / 3) * (1 + kSq k) ^ ((2 : ℝ) / 3) := by
        refine mul_le_mul (mul_le_mul (Real.rpow_le_rpow (by positivity) (hb 0) (by positivity))
          (Real.rpow_le_rpow (by positivity) (hb 1) (by positivity)) (by positivity) (by positivity))
          (Real.rpow_le_rpow (by positivity) (hb 2) (by positivity)) (by positivity) (by positivity)
    _ = (1 + kSq k) ^ 2 := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_natCast (1 + kSq k) 2]
        norm_num

lemma summable_hat_mul_pow {f : Tor3 → ℂ} (hf : smoothPer f) (m : ℕ) :
    Summable (fun k : K => (1 + kSq k) ^ m * ‖hat f k‖) := by
  obtain ⟨C, hC, hCb⟩ := hat_decay_pow hf (m + 2)
  refine (summable_inv_one_add_kSq_sq.mul_left C).of_nonneg_of_le
    (fun k => mul_nonneg (by unfold kSq; positivity) (norm_nonneg _)) fun k => ?_
  have hpos : 0 < 1 + kSq k := by unfold kSq; positivity
  have h1 := hCb k
  rw [pow_add] at h1
  rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, mul_comm C]
  calc (1 + kSq k) ^ m * ‖hat f k‖
      = ((1 + kSq k) ^ m * (1 + kSq k) ^ 2 * ‖hat f k‖) * ((1 + kSq k) ^ 2)⁻¹ := by
        field_simp [hpos.ne']
    _ ≤ C * ((1 + kSq k) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((1 + kSq k) ^ 2)⁻¹ * C := mul_comm _ _

lemma summable_hat {f : Tor3 → ℂ} (hf : smoothPer f) : Summable (fun k : K => ‖hat f k‖) := by
  simpa using summable_hat_mul_pow hf 0

private lemma fourier_uniq_1d (φ : ℝ → ℂ) (hφ : Continuous φ) (hφp : ∀ s, φ (s + 1) = φ s)
    (hφ0 : ∀ m : ℤ, ∫ s in (0 : ℝ)..1,
      Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) * s : ℝ) : ℂ)) * φ s = 0)
    (s : ℝ) : φ s = 0 := by
  have hper' : Function.Periodic φ 1 := hφp
  let ψ : AddCircle (1 : ℝ) → ℂ := hper'.lift
  have hcont : Continuous ψ := continuous_coinduced_dom.mpr hφ
  have hfc0 : ∀ m : ℤ, fourierCoeff ψ m = 0 := fun m => by
    rw [fourierCoeff_eq_intervalIntegral ψ m 0]
    simp only [zero_add, one_div, inv_one, one_smul]
    rw [← hφ0 m]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [fourier_coe_apply]; simp only [ψ, Function.Periodic.lift_coe, smul_eq_mul]
    congr 1; congr 1; push_cast; ring
  let ψC : C(AddCircle (1 : ℝ), ℂ) := ⟨ψ, hcont⟩
  have hfcC : ∀ m : ℤ, fourierCoeff ψC m = 0 := hfc0
  have hhs : HasSum (fun m : ℤ => fourierCoeff ψC m • fourier m) ψC :=
    hasSum_fourier_series_of_summable (f := ψC) (summable_zero.congr fun m => by simp [hfcC m])
  have h0map : ψC = 0 := (hhs.congr_fun fun m => by rw [hfcC m]; ext x; simp).unique hasSum_zero
  have h0 : ψ (s : AddCircle (1 : ℝ)) = 0 := congrArg (fun u : C(AddCircle (1 : ℝ), ℂ) => u (s : AddCircle (1 : ℝ))) h0map
  simpa [ψ, Function.Periodic.lift_coe] using h0

private lemma fourier_uniq_tor3 (g : Tor3 → ℂ) (hg : Continuous g)
    (hgp : ∀ (y : Tor3) (k : K), g (fun i => y i + (k i : ℝ)) = g y)
    (hgh : ∀ k : K, hat g k = 0) (y : Tor3) : g y = 0 := by
  let I2 := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  haveI : MeasureTheory.IsFiniteMeasure I2 := ⟨by simp [I2, Real.volume_Icc]⟩
  have hstep0 : ∀ (k1 k2 : ℤ) (x0 : ℝ),
      ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1,
        Complex.exp (-Complex.I * ((2 * Real.pi * ((k1 : ℝ) * x1 + (k2 : ℝ) * x2) : ℝ) : ℂ)) * g ![x0, x1, x2] = 0 := by
    intro k1 k2
    let h0 : ℝ → ℂ := fun x0 => ∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1,
      Complex.exp (-Complex.I * ((2 * Real.pi * ((k1 : ℝ) * x1 + (k2 : ℝ) * x2) : ℝ) : ℂ)) * g ![x0, x1, x2]
    refine fourier_uniq_1d h0 ?_ ?_ fun k0 => ?_
    · have hc2 : Continuous (fun p : ℝ × ℝ => ∫ x2 in (0 : ℝ)..1,
          Complex.exp (-Complex.I * ((2 * Real.pi * ((k1 : ℝ) * p.2 + (k2 : ℝ) * x2) : ℝ) : ℂ)) * g ![p.1, p.2, x2]) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun p : ℝ × ℝ => fun x2 : ℝ =>
            Complex.exp (-Complex.I * ((2 * Real.pi * ((k1 : ℝ) * p.2 + (k2 : ℝ) * x2) : ℝ) : ℂ)) * g ![p.1, p.2, x2])
          ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul ((continuous_const.mul (continuous_snd.comp continuous_fst)).add
              (continuous_const.mul continuous_snd)))))).mul
            (hg.comp (continuous_pi fun i => by
              fin_cases i
              · exact continuous_fst.comp continuous_fst
              · exact continuous_snd.comp continuous_fst
              · exact (continuous_snd : Continuous fun p : (ℝ × ℝ) × ℝ => p.2)))) 0 1
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x0 x1 => ∫ x2 in (0 : ℝ)..1,
          Complex.exp (-Complex.I * ((2 * Real.pi * ((k1 : ℝ) * x1 + (k2 : ℝ) * x2) : ℝ) : ℂ)) * g ![x0, x1, x2])
        hc2 0 1
    · intro s
      refine intervalIntegral.integral_congr fun x1 _ => intervalIntegral.integral_congr fun x2 _ => ?_
      refine congrArg (Complex.exp _ * ·) ?_
      have heq : (fun i : Fin 3 => ![s, x1, x2] i + ((![1, 0, 0] : K) i : ℝ)) = ![s + 1, x1, x2] := by
        ext i; fin_cases i <;> simp
      rw [← heq]; exact hgp ![s, x1, x2] ![1, 0, 0]
    · let kv : K := ![k0, k1, k2]
      have h0' := hgh kv
      let F : Tor3 → ℂ := fun z =>
        Complex.exp (-Complex.I * ((2 * Real.pi * ∑ j : Fin 3, (kv j : ℝ) * z j : ℝ) : ℂ)) * g z
      have hce : Continuous F :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (cont_finset_sum Finset.univ (fun j (x : Tor3) => (kv j : ℝ) * x j)
            fun j _ => continuous_const.mul (continuous_apply j)))))).mul hg
      have hF_eq : ∀ (u : ℝ) (q : Fin 2 → ℝ), F ((0 : Fin 3).insertNth u q) =
          Complex.exp (-Complex.I * ((2 * Real.pi * ((k0 : ℝ) * u + (k1 : ℝ) * q 0 + (k2 : ℝ) * q 1) : ℝ) : ℂ)) *
            g ![u, q 0, q 1] := fun u q => by
        have hv : (0 : Fin 3).insertNth u q = ![u, q 0, q 1] := by ext i; fin_cases i <;> rfl
        dsimp [F]; rw [hv]; simp [kv, Fin.sum_univ_three]
      have h0'' : ∫ z in Set.Icc (0 : Tor3) (fun _ => 1), F z = 0 := h0'
      rw [unit_cube_integral_split 0 F hce] at h0''
      have hcont_all : Continuous (fun p : (Fin 2 → ℝ) × ℝ => F ((0 : Fin 3).insertNth p.2 p.1)) :=
        hce.comp (continuous_pi fun j => by
          by_cases hj : j = 0
          · subst hj; exact continuous_snd.congr fun p => (Fin.insertNth_apply_same (α := fun _ => ℝ) 0 p.2 p.1).symm
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
            exact ((continuous_apply r).comp continuous_fst).congr fun p =>
              (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 p.2 p.1 r).symm)
      have hsw1 : (∫ q : Fin 2 → ℝ, (∫ u in (0 : ℝ)..1, F ((0 : Fin 3).insertNth u q))
            ∂(MeasureTheory.Measure.pi fun _ : Fin 2 => I2)) =
          ∫ u in (0 : ℝ)..1, ∫ q : Fin 2 → ℝ, F ((0 : Fin 3).insertNth u q)
            ∂(MeasureTheory.Measure.pi fun _ : Fin 2 => I2) := by
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine MeasureTheory.integral_integral_swap ?_
        have hcp : IsCompact ((Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
          (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
        rw [show (MeasureTheory.Measure.pi fun _ : Fin 2 => I2).prod I2 =
            ((MeasureTheory.Measure.pi fun _ : Fin 2 => (MeasureTheory.volume : MeasureTheory.Measure ℝ)).prod
              MeasureTheory.volume).restrict
              ((Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) by
          dsimp [I2]; rw [← MeasureTheory.Measure.restrict_pi_pi, ← MeasureTheory.Measure.prod_restrict]]
        exact hcont_all.continuousOn.integrableOn_compact hcp
      have hinner : ∀ x0 : ℝ,
          ∫ q : Fin 2 → ℝ, F ((0 : Fin 3).insertNth x0 q) ∂(MeasureTheory.Measure.pi fun _ : Fin 2 => I2) =
          Complex.exp (-Complex.I * ((2 * Real.pi * (k0 : ℝ) * x0 : ℝ) : ℂ)) * h0 x0 := fun x0 => by
        simp_rw [hF_eq x0]
        have hmp2 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 2 => I2) 0
        let G : ℝ × (Fin 1 → ℝ) → ℂ := fun p =>
          Complex.exp (-Complex.I * ((2 * Real.pi * ((k0 : ℝ) * x0 + (k1 : ℝ) * p.1 + (k2 : ℝ) * p.2 0) : ℝ) : ℂ)) *
            g ![x0, p.1, p.2 0]
        have h2 : ∫ q : Fin 2 → ℝ, G (q 0, fun _ => q 1) ∂(MeasureTheory.Measure.pi fun _ : Fin 2 => I2) =
            ∫ p : ℝ × (Fin 1 → ℝ), G p ∂(I2.prod (MeasureTheory.Measure.pi fun _ : Fin 1 => I2)) := by
          rw [← hmp2.integral_comp']
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q => rfl)
        change ∫ q : Fin 2 → ℝ, G (q 0, fun _ => q 1) ∂(MeasureTheory.Measure.pi fun _ : Fin 2 => I2) = _
        rw [h2]
        have hint2 : MeasureTheory.Integrable G (I2.prod (MeasureTheory.Measure.pi fun _ : Fin 1 => I2)) := by
          rw [show I2.prod (MeasureTheory.Measure.pi fun _ : Fin 1 => I2) =
              (MeasureTheory.volume.prod (MeasureTheory.Measure.pi fun _ : Fin 1 => (MeasureTheory.volume : MeasureTheory.Measure ℝ))).restrict
                (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin 1 => Set.Icc (0 : ℝ) 1) by
            dsimp [I2]; rw [← MeasureTheory.Measure.restrict_pi_pi, ← MeasureTheory.Measure.prod_restrict]]
          refine ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_fst)).add
              (continuous_const.mul ((continuous_apply 0).comp continuous_snd))))))).mul
            (hg.comp (continuous_pi fun i => by
              fin_cases i
              · exact continuous_const
              · exact continuous_fst
              · exact (continuous_apply 0).comp continuous_snd))).continuousOn.integrableOn_compact
            (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc))
        rw [MeasureTheory.integral_prod G hint2]
        dsimp [h0]
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
            ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x1 => ?_)
        dsimp only
        have hm1 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 1 => I2) 0
        let H1 : ℝ × (Fin 0 → ℝ) → ℂ := fun p =>
          Complex.exp (-Complex.I * ((2 * Real.pi * ((k0 : ℝ) * x0 + (k1 : ℝ) * x1 + (k2 : ℝ) * p.1) : ℝ) : ℂ)) *
            g ![x0, x1, p.1]
        have h1eq : ∫ y : Fin 1 → ℝ, G (x1, y) ∂(MeasureTheory.Measure.pi fun _ : Fin 1 => I2) =
            ∫ p : ℝ × (Fin 0 → ℝ), H1 p ∂(I2.prod (MeasureTheory.Measure.pi fun _ : Fin 0 => I2)) := by
          rw [← hm1.integral_comp']
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => rfl)
        rw [h1eq]
        have hfin0 : MeasureTheory.Measure.pi (fun _ : Fin 0 => I2) = MeasureTheory.Measure.dirac Fin.elim0 := by
          ext s hs
          by_cases hmem : (Fin.elim0 : Fin 0 → ℝ) ∈ s
          · have hs' : s = Set.univ := Set.eq_univ_iff_forall.mpr fun f => (Subsingleton.elim f Fin.elim0) ▸ hmem
            subst hs'; simp [MeasureTheory.Measure.pi_univ]
          · have hs' : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf => hmem ((Subsingleton.elim f Fin.elim0) ▸ hf)
            subst hs'; simp
        have hI1 : ∫ p : ℝ × (Fin 0 → ℝ), H1 p ∂(I2.prod (MeasureTheory.Measure.pi fun _ : Fin 0 => I2)) =
            ∫ x2 : ℝ, H1 (x2, Fin.elim0) ∂I2 := by
          rw [hfin0]
          have hmp' : MeasureTheory.Integrable H1 (I2.prod (MeasureTheory.Measure.dirac Fin.elim0)) := by
            rw [← hfin0]
            have hcp1 : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ.pi fun _ : Fin 0 => Set.Icc (0 : ℝ) 1)) :=
              isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
            rw [show I2.prod (MeasureTheory.Measure.pi fun _ : Fin 0 => I2) =
                (MeasureTheory.volume.prod (MeasureTheory.Measure.pi fun _ : Fin 0 => (MeasureTheory.volume : MeasureTheory.Measure ℝ))).restrict
                  (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin 0 => Set.Icc (0 : ℝ) 1) by
              dsimp [I2]; rw [← MeasureTheory.Measure.restrict_pi_pi, ← MeasureTheory.Measure.prod_restrict]]
            exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_fst)))))).mul
              (hg.comp (continuous_pi fun i => by
                fin_cases i
                · exact continuous_const
                · exact continuous_const
                · exact continuous_fst))).continuousOn.integrableOn_compact hcp1
          rw [MeasureTheory.integral_prod H1 hmp']
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x2 => ?_)
          exact MeasureTheory.integral_dirac _ _
        rw [hI1]
        dsimp only [H1]
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
            ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x2 => ?_)
        dsimp only; symm
        rw [← mul_assoc, ← Complex.exp_add]; congr 1; congr 1; push_cast; ring
      rw [hsw1] at h0''
      simp_rw [hinner] at h0''
      exact h0''
  have hstep1 : ∀ (k2 : ℤ) (x0 x1 : ℝ),
      ∫ x2 in (0 : ℝ)..1, Complex.exp (-Complex.I * ((2 * Real.pi * (k2 : ℝ) * x2 : ℝ) : ℂ)) * g ![x0, x1, x2] = 0 := by
    intro k2 x0
    let h1 : ℝ → ℂ := fun x1 =>
      ∫ x2 in (0 : ℝ)..1, Complex.exp (-Complex.I * ((2 * Real.pi * (k2 : ℝ) * x2 : ℝ) : ℂ)) * g ![x0, x1, x2]
    refine fourier_uniq_1d h1 ?_ ?_ fun k1 => ?_
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x1 x2 => Complex.exp (-Complex.I * ((2 * Real.pi * (k2 : ℝ) * x2 : ℝ) : ℂ)) * g ![x0, x1, x2])
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_snd)))).mul
          (hg.comp (continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_fst
            · exact continuous_snd))) 0 1
    · intro s; refine intervalIntegral.integral_congr fun x2 _ => ?_
      refine congrArg (Complex.exp _ * ·) ?_
      have heq : (fun i : Fin 3 => ![x0, s, x2] i + ((![0, 1, 0] : K) i : ℝ)) = ![x0, s + 1, x2] := by
        ext i; fin_cases i <;> simp
      rw [← heq]; exact hgp ![x0, s, x2] ![0, 1, 0]
    · rw [← hstep0 k1 k2 x0]
      refine intervalIntegral.integral_congr fun x1 _ => ?_
      dsimp [h1]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x2 _ => ?_
      rw [← mul_assoc, ← Complex.exp_add]; congr 1; congr 1; push_cast; ring
  have hy : ![y 0, y 1, y 2] = y := by ext i; fin_cases i <;> rfl
  rw [← hy]
  exact fourier_uniq_1d (fun x2 => g ![y 0, y 1, x2])
    (hg.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_id))
    (fun s => by
      have heq : (fun i : Fin 3 => ![y 0, y 1, s] i + ((![0, 0, 1] : K) i : ℝ)) = ![y 0, y 1, s + 1] := by
        ext i; fin_cases i <;> simp
      rw [← heq]; exact hgp ![y 0, y 1, s] ![0, 0, 1])
    (fun k2 => hstep1 k2 (y 0) (y 1)) (y 2)

lemma fourier_inversion_smoothPer {f : Tor3 → ℂ} (hf : smoothPer f) (x : Tor3) :
    HasSum (fun k : K => hat f k *
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * x i : ℝ) : ℂ))) (f x) := by
  have hs_norm : Summable (fun k : K => ‖hat f k‖) := summable_hat hf
  have hs_term : ∀ y : Tor3, Summable (fun k : K =>
      hat f k * Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i : ℝ) : ℂ))) := fun y =>
    Summable.of_norm_bounded hs_norm fun k => by
      rw [norm_mul, show ‖Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i : ℝ) : ℂ))‖ = 1 by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I], mul_one]
  let S : Tor3 → ℂ := fun y => ∑' k : K,
    hat f k * Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i : ℝ) : ℂ))
  have hS_cont : Continuous S := continuous_tsum
    (fun k => continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul (cont_finset_sum Finset.univ (fun i (x : Tor3) => (k i : ℝ) * x i) fun i _ => continuous_const.mul (continuous_apply i)))))))
    hs_norm fun k y => by
      rw [norm_mul, show ‖Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i : ℝ) : ℂ))‖ = 1 by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I], mul_one]
  -- Show `f x = S x` by proving `∀ k, hat (f - S) k = 0` → `f - S = 0`!
  suffices hEq : S x = f x by
    rw [← hEq]; exact (hs_term x).hasSum
  have hS_hat : ∀ k : K, hat S k = hat f k := fun k => by
    unfold hat
    have hsum_int : HasSum (fun m : K =>
        ∫ y in Set.Icc (0 : Tor3) (fun _ => 1),
          Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i : ℝ) : ℂ)) *
            (hat f m * Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (m i : ℝ) * y i : ℝ) : ℂ))))
        (∫ y in Set.Icc (0 : Tor3) (fun _ => 1),
          Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i : ℝ) : ℂ)) * S y) := by
      refine MeasureTheory.hasSum_integral_of_dominated_convergence (fun m _ => ‖hat f m‖) ?_ ?_ ?_ ?_ ?_
      · intro m
        exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (cont_finset_sum Finset.univ (fun i (y : Tor3) => (k i : ℝ) * y i) fun i _ => continuous_const.mul (continuous_apply i)))))).mul
          (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul (cont_finset_sum Finset.univ (fun i (y : Tor3) => (m i : ℝ) * y i) fun i _ => continuous_const.mul (continuous_apply i)))))))).aestronglyMeasurable
      · intro m
        refine Filter.Eventually.of_forall fun y => ?_
        rw [norm_mul, norm_mul,
          show ‖Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i : ℝ) : ℂ))‖ = 1 by
            rw [show -Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i : ℝ) : ℂ) =
              ((-(2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I],
          show ‖Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (m i : ℝ) * y i : ℝ) : ℂ))‖ = 1 by
            rw [mul_comm, Complex.norm_exp_ofReal_mul_I], one_mul, mul_one]
      · exact Filter.Eventually.of_forall fun _ => hs_norm
      · have hv : MeasureTheory.volume (Set.Icc (0 : Tor3) (fun _ => 1)) = 1 := by
          rw [show Set.Icc (0 : Tor3) (fun _ => 1) = Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 by
            ext y; simp [Pi.le_def],
            show (MeasureTheory.volume : MeasureTheory.Measure Tor3) =
              MeasureTheory.Measure.pi fun _ : Fin 3 => (MeasureTheory.volume : MeasureTheory.Measure ℝ) from rfl,
            MeasureTheory.Measure.pi_pi]
          simp [Real.volume_Icc]
        exact MeasureTheory.integrableOn_const (hs := by rw [hv]; norm_num)
      · exact Filter.Eventually.of_forall fun y => (hs_term y).hasSum.mul_left _
    have horth : ∀ m : K,
        (∫ y in Set.Icc (0 : Tor3) (fun _ => 1),
          Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i : ℝ) : ℂ)) *
            (hat f m * Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (m i : ℝ) * y i : ℝ) : ℂ)))) =
        if m = k then hat f k else 0 := fun m => by
      have hfac : ∀ y : Tor3,
          Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i : ℝ) : ℂ)) *
            (hat f m * Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (m i : ℝ) * y i : ℝ) : ℂ))) =
          hat f m * ∏ i : Fin 3, Complex.exp (Complex.I * ((2 * Real.pi * ((m i - k i : ℤ) : ℝ) * y i : ℝ) : ℂ)) :=
        fun y => by
          rw [mul_left_comm, ← Complex.exp_add, ← Complex.exp_sum]
          congr 1; congr 1
          push_cast; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hfac, MeasureTheory.integral_const_mul]
      have hprod_int : (∫ y in Set.Icc (0 : Tor3) (fun _ => 1),
          ∏ i : Fin 3, Complex.exp (Complex.I * ((2 * Real.pi * ((m i - k i : ℤ) : ℝ) * y i : ℝ) : ℂ))) =
          ∏ i : Fin 3, ∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * ((2 * Real.pi * ((m i - k i : ℤ) : ℝ) * s : ℝ) : ℂ)) := by
        rw [show Set.Icc (0 : Tor3) (fun _ => 1) = Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 by
          ext y; simp [Pi.le_def],
          show (MeasureTheory.volume : MeasureTheory.Measure Tor3) =
            MeasureTheory.Measure.pi fun _ : Fin 3 => (MeasureTheory.volume : MeasureTheory.Measure ℝ) from rfl,
          MeasureTheory.Measure.restrict_pi_pi]
        rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun (i : Fin 3) (s : ℝ) =>
          Complex.exp (Complex.I * ((2 * Real.pi * ((m i - k i : ℤ) : ℝ) * s : ℝ) : ℂ)))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact MeasureTheory.integral_Icc_eq_integral_Ioc
      rw [hprod_int]
      by_cases hmk : m = k
      · subst hmk; simp
      · rw [if_neg hmk]
        have hne : ∃ i : Fin 3, m i - k i ≠ 0 := by
          by_contra h; push_neg at h
          exact hmk (funext fun i => sub_eq_zero.mp (h i))
        obtain ⟨i₀, hi₀⟩ := hne
        have hz : ∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * ((2 * Real.pi * ((m i₀ - k i₀ : ℤ) : ℝ) * s : ℝ) : ℂ)) = 0 := by
          let c : ℂ := Complex.I * ((2 * Real.pi * ((m i₀ - k i₀ : ℤ) : ℝ) : ℝ) : ℂ)
          have hc : c ≠ 0 := by
            dsimp [c]; refine mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
            exact mul_ne_zero (by positivity) (by exact_mod_cast hi₀)
          have h2 : ∫ s in (0 : ℝ)..1, Complex.exp (c * s) = (Complex.exp c - 1) / c := by
            have := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hc
            simpa [mul_one, mul_zero, Complex.exp_zero] using this
          have hrew : (∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * ((2 * Real.pi * ((m i₀ - k i₀ : ℤ) : ℝ) * s : ℝ) : ℂ))) =
              ∫ s in (0 : ℝ)..1, Complex.exp (c * s) :=
            intervalIntegral.integral_congr fun s _ => by dsimp [c]; congr 1; push_cast; ring
          rw [hrew, h2]
          have he1 : Complex.exp c = 1 := by
            dsimp [c]; rw [show Complex.I * ((2 * Real.pi * ((m i₀ - k i₀ : ℤ) : ℝ) : ℝ) : ℂ) =
              ((m i₀ - k i₀ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
            exact Complex.exp_int_mul_two_pi_mul_I _
          rw [he1, sub_self, zero_div]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hz, mul_zero]
    have hsum_eq := hsum_int.tsum_eq
    rw [← hsum_eq]
    simp_rw [horth]
    rw [tsum_eq_single k (fun b' hb' => ite_eq_right hb'), ite_eq_left rfl]; rfl
  have hS_per : ∀ (y : Tor3) (k : K), S (fun i => y i + (k i : ℝ)) = S y := fun y k => by
    dsimp [S]; refine tsum_congr fun m => congrArg (hat f m * ·) ?_
    rw [show ∑ i : Fin 3, (m i : ℝ) * (y i + (k i : ℝ)) =
        (∑ i : Fin 3, (m i : ℝ) * y i) + ∑ i : Fin 3, (m i : ℝ) * (k i : ℝ) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring]
    rw [show Complex.I * ((2 * Real.pi * ((∑ i : Fin 3, (m i : ℝ) * y i) + ∑ i : Fin 3, (m i : ℝ) * (k i : ℝ)) : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (m i : ℝ) * y i : ℝ) : ℂ) +
        ((∑ i : Fin 3, m i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsub := fourier_uniq_tor3 (fun y => S y - f y) (hS_cont.sub hf.1.continuous)
    (fun y k => by simp [hS_per y k, hf.2 y k])
    (fun k => by
      have hiS : MeasureTheory.IntegrableOn (fun y : Tor3 =>
          Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i : ℝ) : ℂ)) * S y)
          (Set.Icc (0 : Tor3) (fun _ => 1)) := by
        have hc : IsCompact (Set.Icc (0 : Tor3) (fun _ => 1)) := by
          rw [show Set.Icc (0 : Tor3) (fun _ => 1) = Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 by
            ext y; simp [Pi.le_def]]; exact isCompact_univ_pi fun _ => isCompact_Icc
        exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (cont_finset_sum Finset.univ (fun i (x : Tor3) => (k i : ℝ) * x i) fun i _ => continuous_const.mul (continuous_apply i)))))).mul hS_cont).continuousOn.integrableOn_compact hc
      have hif : MeasureTheory.IntegrableOn (fun y : Tor3 =>
          Complex.exp (-Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * y i : ℝ) : ℂ)) * f y)
          (Set.Icc (0 : Tor3) (fun _ => 1)) := by
        have hc : IsCompact (Set.Icc (0 : Tor3) (fun _ => 1)) := by
          rw [show Set.Icc (0 : Tor3) (fun _ => 1) = Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 by
            ext y; simp [Pi.le_def]]; exact isCompact_univ_pi fun _ => isCompact_Icc
        exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (cont_finset_sum Finset.univ (fun i (x : Tor3) => (k i : ℝ) * x i) fun i _ => continuous_const.mul (continuous_apply i)))))).mul hf.1.continuous).continuousOn.integrableOn_compact hc
      unfold hat; simp_rw [mul_sub]; rw [MeasureTheory.integral_sub hiS hif]
      exact sub_eq_zero.mpr (hS_hat k))
  exact sub_eq_zero.mp (hsub x)

end FerroDQSTL
