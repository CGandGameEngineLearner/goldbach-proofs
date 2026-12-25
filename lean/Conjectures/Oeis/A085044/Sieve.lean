import Mathlib

/-!
# Finite Bonferroni sieve for the A085044 appendix

The main theorem is A085044Sieve.progression_sieve. It assumes a finite family
of disjoint prime bins with the prescribed mass and size bounds, and the
residue sets and their sizes furnished by the Chinese remainder theorem. Its conclusion
bounds the number of survivors, with explicit error terms. In particular:

* bonferroni_bins proves the pointwise inequality (7).
* simultaneous_model controls the independent main terms.
* modulus_injective and dyadic_modulus control the expansion.
* finite_sieve combines the preceding results for general finite samples.

No asymptotic estimates or statements about the original sequence are assumed.
-/
namespace A085044Sieve

open Finset

noncomputable section

/-- The inclusion-exclusion sum truncated after the rank k term,
    with n events occurring at the point in question. -/
def trunc (n k : ℕ) : ℝ :=
  ∑ r ∈ range (k+1), (-1 : ℝ)^r * n.choose r

/-- The indicator that no event occurs. -/
def clearBin (n : ℕ) : ℝ := if n = 0 then 1 else 0

theorem trunc_zero (k : ℕ) : trunc 0 k = 1 := by
  induction k with
  | zero => simp [trunc]
  | succ k ih =>
    unfold trunc at *
    rw [sum_range_succ, ih, Nat.choose_eq_zero_of_lt (Nat.succ_pos k)]
    simp

theorem trunc_succ (n k : ℕ) : trunc (n+1) k = (-1:ℝ)^k * n.choose k := by
  unfold trunc
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

theorem clearBin_nonneg (n : ℕ) : 0 ≤ clearBin n := by
  unfold clearBin
  split <;> norm_num

theorem bin_bounds (n k : ℕ) :
    trunc n (2*k+1) ≤ clearBin n ∧ clearBin n ≤ trunc n (2*k) := by
  cases n with
  | zero => simp [trunc_zero, clearBin]
  | succ n =>
    rw [trunc_succ, trunc_succ, pow_succ, pow_mul]
    simp [clearBin]

theorem bin_gap (n k : ℕ) :
    trunc n (2*k) - trunc n (2*k+1) = (n.choose (2*k+1) : ℝ) := by
  unfold trunc
  rw [sum_range_succ _ (2*k+1), pow_succ, pow_mul]
  simp

variable {ι : Type*} [DecidableEq ι]

/-- Sum of the one-bin errors, weighted by the upper bounds in all other bins. -/
def errorSum (s : Finset ι) (L U : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (U i - L i) * ∏ j ∈ s.erase i, U j

theorem errorSum_insert (s : Finset ι) (L U : ι → ℝ) {a : ι} (ha : a ∉ s) :
    errorSum (insert a s) L U =
      (U a - L a) * (∏ i ∈ s, U i) + U a * errorSum s L U := by
  unfold errorSum
  rw [sum_insert ha, erase_insert ha, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hn : a ≠ i := by rintro rfl; exact ha hi
  have ht : a ∉ s.erase i := fun h => ha (mem_of_mem_erase h)
  rw [erase_insert_of_ne hn, prod_insert ht]
  ring

/-- The pointwise lower bound requires nonnegative indicators and upper bounds.
    In particular, the odd truncations need not be nonnegative. -/
theorem product_bounds (s : Finset ι) (I L U : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ I i)
    (hl : ∀ i ∈ s, L i ≤ I i)
    (hu : ∀ i ∈ s, I i ≤ U i) :
    (∏ i ∈ s, U i) - errorSum s L U ≤ (∏ i ∈ s, I i) ∧
    (∏ i ∈ s, I i) ≤ (∏ i ∈ s, U i) := by
  refine ⟨?_, prod_le_prod₀ hn hu⟩
  induction s using Finset.induction_on with
  | empty => simp [errorSum]
  | @insert a s ha ih =>
    have hia := hn a (mem_insert_self a s)
    have hla := hl a (mem_insert_self a s)
    have hua := hu a (mem_insert_self a s)
    have hns : ∀ i ∈ s, 0 ≤ I i := fun i hi => hn i (mem_insert_of_mem hi)
    have hls : ∀ i ∈ s, L i ≤ I i := fun i hi => hl i (mem_insert_of_mem hi)
    have hus : ∀ i ∈ s, I i ≤ U i := fun i hi => hu i (mem_insert_of_mem hi)
    have p₁ := mul_le_mul_of_nonneg_left (ih hns hls hus) (hia.trans hua)
    have p₂ := mul_le_mul_of_nonneg_left (prod_le_prod₀ hns hus)
      (sub_nonneg.mpr (hla.trans hua))
    have p₃ := mul_le_mul_of_nonneg_right hla (prod_nonneg hns)
    rw [prod_insert ha, prod_insert ha, errorSum_insert s L U ha]
    linarith only [p₁, p₂, p₃]

/-- Equation (7) of the appendix, with 2 * k i events in the upper truncation. -/
theorem bonferroni_bins (s : Finset ι) (n k : ι → ℕ) :
    let I := fun i => clearBin (n i)
    let U := fun i => trunc (n i) (2*k i)
    let L := fun i => trunc (n i) (2*k i+1)
    (∏ i ∈ s, U i) - (∑ i ∈ s, (U i-L i) * ∏ j ∈ s.erase i, U j)
      ≤ (∏ i ∈ s, I i) ∧ (∏ i ∈ s, I i) ≤ (∏ i ∈ s, U i) :=
  product_bounds s (fun i => clearBin (n i)) (fun i => trunc (n i) (2*k i+1))
    (fun i => trunc (n i) (2*k i))
    (fun _ _ => clearBin_nonneg _) (fun _ _ => (bin_bounds _ _).1)
    (fun _ _ => (bin_bounds _ _).2)

/-- Passing from individual relative errors to a global relative error.
    No division by a bin probability is required. -/
theorem errorSum_le (s : Finset ι) (V L U δ : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ V i)
    (hu : ∀ i ∈ s, V i ≤ U i)
    (hd : ∀ i ∈ s, 0 ≤ δ i)
    (hg : ∀ i ∈ s, U i-L i ≤ δ i * V i) :
    errorSum s L U ≤ (∑ i ∈ s, δ i) * ∏ i ∈ s, U i := by
  unfold errorSum
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have h := (hg i hi).trans (mul_le_mul_of_nonneg_left (hu i hi) (hd i hi))
  have hp : 0 ≤ ∏ j ∈ s.erase i, U j := by
    refine prod_nonneg fun j hj => ?_
    have hm := mem_of_mem_erase hj
    exact (hn j hm).trans (hu j hm)
  calc
    _ ≤ δ i * U i * ∏ j ∈ s.erase i, U j := mul_le_mul_of_nonneg_right h hp
    _ = _ := by rw [mul_assoc, mul_prod_erase s U hi]

/-- Deterministic independent-model bounds. Here V,L,U denote the
    expectations per bin, and the model is independent across bins. -/
theorem model_bounds (s : Finset ι) (V L U δ : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ V i)
    (hl : ∀ i ∈ s, L i ≤ V i)
    (hu : ∀ i ∈ s, V i ≤ U i)
    (hd : ∀ i ∈ s, 0 ≤ δ i)
    (hg : ∀ i ∈ s, U i-L i ≤ δ i * V i)
    (hs : (∑ i ∈ s, δ i) ≤ 1/4) :
    3/4 * (∏ i ∈ s, V i) ≤ (∏ i ∈ s, U i) - errorSum s L U ∧
    (∏ i ∈ s, U i) - errorSum s L U ≤ (∏ i ∈ s, V i) ∧
    (∏ i ∈ s, V i) ≤ (∏ i ∈ s, U i) ∧
    (∏ i ∈ s, U i) ≤ 2 * (∏ i ∈ s, V i) := by
  obtain ⟨p₁,p₂⟩ := product_bounds s V L U hn hl hu
  have h₀ := prod_nonneg hn
  have hb := (errorSum_le s V L U δ hn hu hd hg).trans
    (mul_le_mul_of_nonneg_right hs (h₀.trans p₂))
  exact ⟨by linarith only [hb,p₂],p₁,p₂,by linarith only [h₀,p₁,hb]⟩

/-- The geometric error allowances from the appendix. -/
def allowance (j : ℕ) : ℝ := ((1:ℝ)/2)^j / 32

theorem allowance_nonneg (j : ℕ) : 0 ≤ allowance j := by
  unfold allowance
  positivity

theorem sum_allowance (s : Finset ℕ) : (∑ j ∈ s, allowance j) ≤ 1/16 := by
  obtain ⟨n,hn⟩ := exists_nat_subset_range s
  refine (sum_le_sum_of_subset_of_nonneg hn (fun j _ _ => allowance_nonneg j)).trans ?_
  have h : (∑ j ∈ range n, allowance j) = (1 - ((1:ℝ)/2)^n) / 16 := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, allowance, pow_succ]
      ring
  rw [h]
  have hpow : 0 ≤ ((1:ℝ)/2)^n := by positivity
  linarith

section LocalMass

variable {α : Type*}

/-- The total weight of the intersections of r distinct events. -/
def mass (s : Finset α) (x : α → ℝ) (r : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard r, ∏ p ∈ t, x p

theorem mass_zero (s : Finset α) (x : α → ℝ) : mass s x 0 = 1 := by
  simp [mass]

theorem mass_empty_succ (x : α → ℝ) (r : ℕ) : mass ∅ x (r+1) = 0 := by
  have h : powersetCard (r+1) (∅ : Finset α) = ∅ :=
    powersetCard_eq_empty.mpr (by simp)
  simp [mass,h]

theorem mass_insert [DecidableEq α] (s : Finset α) (x : α → ℝ)
    (r : ℕ) {a : α} (ha : a ∉ s) :
    mass (insert a s) x (r+1) = mass s x (r+1) + x a * mass s x r := by
  have hnot {m : ℕ} {t : Finset α} (h : t ∈ s.powersetCard m) : a ∉ t :=
    fun ht => ha ((mem_powersetCard.mp h).1 ht)
  have hd : Disjoint (s.powersetCard (r+1)) ((s.powersetCard r).image (insert a)) := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp ht'
    exact hnot ht (mem_insert_self a u)
  have hi : Set.InjOn (insert a) (↑(s.powersetCard r) : Set (Finset α)) := by
    intro t ht t' ht' h
    exact insert_injOn_notMem a (hnot ht) (hnot ht') h
  unfold mass
  rw [powersetCard_succ_insert ha, sum_union hd, sum_image hi, mul_sum]
  congr 1
  exact sum_congr rfl fun t ht => prod_insert (hnot ht)

theorem pow_add_first (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℕ) :
    b^(r+1) + (r+1:ℝ)*a*b^r ≤ (a+b)^(r+1) := by
  induction r with
  | zero => simp [add_comm]
  | succ r ih =>
    rw [pow_succ (a+b) (r+1)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (add_nonneg ha hb))
    have h : 0 ≤ (r+1:ℝ)*a^2*b^r := by positivity
    rw [pow_succ b (r+1), pow_succ b r, Nat.cast_succ]
    linarith only [h]

/-- The standard elementary symmetric sum estimate, without division. -/
theorem factorial_mass_le (s : Finset α) (x : α → ℝ)
    (hx : ∀ p ∈ s, 0 ≤ x p) (r : ℕ) :
    (r.factorial : ℝ) * mass s x r ≤ (∑ p ∈ s, x p)^r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp [mass_zero]
    | succ r => simp [mass_empty_succ]
  | @insert a s ha ih =>
    cases r with
    | zero => simp [mass_zero]
    | succ r =>
      have xa := hx a (mem_insert_self a s)
      have xs : ∀ p ∈ s, 0 ≤ x p := fun p hp => hx p (mem_insert_of_mem hp)
      rw [mass_insert s x r ha, sum_insert ha, mul_add]
      refine le_trans ?_ (pow_add_first (x a) (∑ p ∈ s, x p) xa (sum_nonneg xs) r)
      refine add_le_add (ih xs (r+1)) ?_
      have h : 0 ≤ (r+1:ℝ)*x a := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      convert mul_le_mul_of_nonneg_left (ih xs r) h using 1
      ring

theorem mass_le (s : Finset α) (x : α → ℝ)
    (hx : ∀ p ∈ s, 0 ≤ x p) (r : ℕ) :
    mass s x r ≤ (∑ p ∈ s, x p)^r / (r.factorial : ℝ) := by
  have hf : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [le_div_iff₀ hf, mul_comm]
  exact factorial_mass_le s x hx r

/-- The truncated inclusion-exclusion main term for independent events. -/
def cut (s : Finset α) (x : α → ℝ) (k : ℕ) :=
  ∑ r ∈ range (k+1), (-1:ℝ)^r * mass s x r

theorem cut_zero (s : Finset α) (x : α → ℝ) : cut s x 0 = 1 := by
  simp [cut,mass_zero]

theorem cut_succ (s : Finset α) (x : α → ℝ) (k : ℕ) :
    cut s x (k+1) = cut s x k + (-1:ℝ)^(k+1) * mass s x (k+1) := by
  unfold cut
  rw [sum_range_succ _ (k+1)]

theorem cut_empty (x : α → ℝ) (k : ℕ) : cut ∅ x k = 1 := by
  induction k with
  | zero => exact cut_zero _ _
  | succ k ih => simp [cut_succ, ih, mass_empty_succ]

theorem cut_insert_succ [DecidableEq α] (s : Finset α) (x : α → ℝ)
    (k : ℕ) {a : α} (ha : a ∉ s) :
    cut (insert a s) x (k+1) = cut s x (k+1) - x a * cut s x k := by
  induction k with
  | zero =>
    rw [cut_succ, cut_succ s x 0, mass_insert s x 0 ha]
    simp [cut_zero,mass_zero]
    ring
  | succ k ih =>
    rw [cut_succ _ _ (k+1), ih, cut_succ s x (k+1), cut_succ s x k,
        mass_insert s x (k+1) ha, pow_succ (-1:ℝ) (k+1)]
    ring

theorem cut_gap (s : Finset α) (x : α → ℝ) (k : ℕ) :
    cut s x (2*k) - cut s x (2*k+1) = mass s x (2*k+1) := by
  rw [cut_succ, pow_succ, pow_mul]
  simp

theorem cut_bounds (s : Finset α) (x : α → ℝ)
    (hx : ∀ p ∈ s, 0 ≤ x p ∧ x p ≤ 1) (k : ℕ) :
    cut s x (2*k+1) ≤ (∏ p ∈ s, (1-x p)) ∧
    (∏ p ∈ s, (1-x p)) ≤ cut s x (2*k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [cut_empty]
  | @insert a s ha ih =>
    have xs : ∀ p ∈ s, 0 ≤ x p ∧ x p ≤ 1 := fun p hp => hx p (mem_insert_of_mem hp)
    have xa := (hx a (mem_insert_self a s)).1
    obtain ⟨hlo,hhi⟩ := ih xs k
    rw [prod_insert ha, cut_insert_succ s x (2*k) ha]
    constructor
    · linarith only [hlo,mul_le_mul_of_nonneg_left hhi xa]
    · cases k with
      | zero =>
        have hn : 0 ≤ ∏ p ∈ s, (1-x p) :=
          prod_nonneg fun p hp => sub_nonneg.mpr (xs p hp).2
        rw [Nat.mul_zero, cut_zero] at hhi ⊢
        linarith only [hhi,mul_nonneg xa hn]
      | succ k =>
        rw [show 2*k.succ = 2*k+1+1 by omega, cut_insert_succ s x (2*k+1) ha]
        rw [show 2*k.succ = 2*k+1+1 by omega] at hhi
        linarith only [hhi,mul_le_mul_of_nonneg_left (ih xs k).1 xa]

/-- Specialising each probability to an event indicator recovers the true
    pointwise sum. Each surviving r-subset has weight one. -/
theorem mass_event (s : Finset α) (P : α → Prop) [DecidablePred P] (r : ℕ) :
    mass s (fun p => if P p then 1 else 0) r = ((s.filter P).card.choose r : ℝ) := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp [mass_zero]
    | succ r => simp [mass_empty_succ]
  | @insert a s ha ih =>
    cases r with
    | zero => simp [mass_zero]
    | succ r =>
      rw [mass_insert s _ r ha, ih, ih, filter_insert]
      split
      · have h' : a ∉ s.filter P := fun hm => ha (mem_filter.mp hm).1
        rw [card_insert_of_notMem h', Nat.choose_succ_succ, Nat.cast_add]
        simp [add_comm]
      · simp

theorem cut_event (s : Finset α) (P : α → Prop) [DecidablePred P] (k : ℕ) :
    cut s (fun p => if P p then 1 else 0) k = trunc (s.filter P).card k := by
  simp only [cut, trunc, mass_event]

/-- For each x in [0,1/2], (1-x) exp(2x) is at least one. -/
theorem survival_lower (s : Finset α) (x : α → ℝ)
    (hx : ∀ p ∈ s, 0 ≤ x p ∧ x p ≤ 1/2) :
    1 ≤ (∏ p ∈ s, (1 - x p)) * Real.exp (2 * ∑ p ∈ s, x p) := by
  rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
  refine one_le_prod₀ fun p hp => ?_
  obtain ⟨h₀,h₁⟩ := hx p hp
  have h : 0 ≤ 1-x p := by linarith
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x p)) h
  have h₃ := mul_le_mul_of_nonneg_left h₁ h₀
  linarith only [h₂,h₃]

theorem exp_half_le_two : Real.exp (1/2) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1/2))
  rw [Real.exp_neg] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (1/2)).le
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h'
  linarith only [h']

theorem scaled_mass_le (s : Finset α) (x : α → ℝ)
    (hx : ∀ p ∈ s, 0 ≤ x p) (r : ℕ) :
    2^r * mass s x r ≤ Real.exp (2 * ∑ p ∈ s, x p) := by
  have h := sum_nonneg hx
  calc
    _ ≤ 2^r * ((∑ p ∈ s, x p)^r / (r.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (mass_le s x hx r) (by positivity)
    _ = (2 * ∑ p ∈ s, x p)^r / (r.factorial : ℝ) := by
      rw [mul_pow,mul_div_assoc]
    _ ≤ _ := Real.pow_div_factorial_le_exp (2 * ∑ p ∈ s, x p) (by positivity) r

theorem mass_nonneg (s : Finset α) (x : α → ℝ)
    (hx : ∀ p ∈ s, 0 ≤ x p) (r : ℕ) : 0 ≤ mass s x r := by
  unfold mass
  refine sum_nonneg fun t ht => prod_nonneg fun p hp => ?_
  exact hx p ((mem_powersetCard.mp ht).1 hp)

theorem exp_bound (y : ℝ) (b : ℕ) (hy : 4*y ≤ (b:ℝ)*(1/2)) :
    Real.exp (4*y) ≤ 2^b := by
  refine (Real.exp_le_exp.mpr hy).trans ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two b

/-- Direct estimate of the error in the independent model, bypassing any
    asymptotic estimate of factorials. It suffices to take r ≥ 8 sum(x)+j+5. -/
theorem mass_allowance (s : Finset α) (x : α → ℝ) (j r b : ℕ)
    (hx : ∀ p ∈ s, 0 ≤ x p ∧ x p ≤ 1/2)
    (hb : 8 * (∑ p ∈ s, x p) ≤ b)
    (hr : b+(j+5) ≤ r) :
    mass s x r ≤ allowance j * ∏ p ∈ s, (1-x p) := by
  have hn : ∀ p ∈ s, 0 ≤ x p := fun p hp => (hx p hp).1
  have hv : 0 ≤ ∏ p ∈ s, (1-x p) :=
    prod_nonneg fun p hp => sub_nonneg.mpr ((hx p hp).2.trans (by norm_num))
  have h : (2:ℝ)^b * (2^(j+5) * mass s x r) ≤ 2^b * ∏ p ∈ s, (1-x p) := by
    calc
      _ = (2:ℝ)^(b+(j+5)) * mass s x r := by rw [pow_add _ b (j+5), mul_assoc]
      _ ≤ 2^r * mass s x r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr)
          (mass_nonneg s x hn r)
      _ ≤ Real.exp (2 * ∑ p ∈ s, x p) := scaled_mass_le s x hn r
      _ ≤ ((∏ p ∈ s, (1-x p)) * Real.exp (2 * ∑ p ∈ s, x p)) *
          Real.exp (2 * ∑ p ∈ s, x p) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (survival_lower s x hx)
      _ = Real.exp (4 * ∑ p ∈ s, x p) * (∏ p ∈ s, (1-x p)) := by
        rw [mul_assoc, ← Real.exp_add,
            show (2:ℝ) * (∑ p ∈ s,x p) + 2 * (∑ p ∈ s,x p) = 4 * (∑ p ∈ s,x p) by ring,
            mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_bound _ b (by linarith only [hb])) hv
  have h' := (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)^b by positivity)).mp h
  have he : allowance j = ((2:ℝ)^(j+5))⁻¹ := by
    rw [allowance, one_div, inv_pow, pow_add, mul_inv]
    norm_num [div_eq_mul_inv]
  rw [he, le_inv_mul_iff₀ (by positivity)]
  exact h'

/-- The exact cutoffs and bin masses used in the sieve of the appendix. -/
theorem simultaneous_model (s : Finset ℕ) (bins : ℕ → Finset α) (x : α → ℝ)
    (h : ℕ) (hh : 1 ≤ h)
    (hx : ∀ j ∈ s, ∀ p ∈ bins j, 0 ≤ x p ∧ x p ≤ 1/2)
    (hm : ∀ j ∈ s, (∑ p ∈ bins j, x p) ≤ 6 * h) :
    let V := fun j => ∏ p ∈ bins j, (1 - x p)
    let U := fun j => cut (bins j) x (200*h+2*j)
    let L := fun j => cut (bins j) x (200*h+2*j+1)
    3/4 * (∏ j ∈ s, V j) ≤ (∏ j ∈ s, U j) - errorSum s L U ∧
    (∏ j ∈ s, U j) - errorSum s L U ≤ (∏ j ∈ s, V j) ∧
    (∏ j ∈ s, V j) ≤ (∏ j ∈ s, U j) ∧
    (∏ j ∈ s, U j) ≤ 2 * (∏ j ∈ s, V j) := by
  have h₁ : ∀ j ∈ s, ∀ p ∈ bins j, 0 ≤ x p ∧ x p ≤ 1 :=
    fun j hj p hp =>
      ⟨(hx j hj p hp).1, (hx j hj p hp).2.trans (by norm_num)⟩
  have hb (j : ℕ) (hj : j ∈ s) := cut_bounds (bins j) x (h₁ j hj) (100*h+j)
  have hk (j : ℕ) : 200*h+2*j = 2*(100*h+j) := by ring
  dsimp only
  refine model_bounds s _ _ _ allowance ?_ ?_ ?_ (fun j _ => allowance_nonneg j)
    ?_ ((sum_allowance s).trans (by norm_num))
  · exact fun j hj => prod_nonneg fun p hp => sub_nonneg.mpr (h₁ j hj p hp).2
  · intro j hj
    rw [hk j]
    exact (hb j hj).1
  · intro j hj
    rw [hk j]
    exact (hb j hj).2
  · intro j hj
    rw [hk j, cut_gap]
    refine mass_allowance _ _ _ _ (48*h) (hx j hj) ?_ (by omega)
    push_cast
    linarith only [hm j hj]

end LocalMass

section Expansion

/-- Allowed prime subsets in one bin. -/
def choices (b : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  (range (k+1)).biUnion fun r => b.powersetCard r

theorem mem_choices {b t : Finset ℕ} {k : ℕ} :
    t ∈ choices b k ↔ t ⊆ b ∧ t.card ≤ k := by
  rw [choices, mem_biUnion]
  constructor
  · rintro ⟨r,hr,ht⟩
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp ht
    exact ⟨h₁, h₂.symm ▸ Nat.lt_succ_iff.mp (mem_range.mp hr)⟩
  · rintro ⟨hb,hk⟩
    exact ⟨t.card,mem_range.mpr (Nat.lt_succ_iff.mpr hk),mem_powersetCard.mpr ⟨hb,rfl⟩⟩

theorem cut_expansion (b : Finset ℕ) (x : ℕ → ℝ) (k : ℕ) :
    cut b x k = ∑ t ∈ choices b k, (-1:ℝ)^t.card * ∏ p ∈ t, x p := by
  have hd : Set.PairwiseDisjoint (↑(range (k+1))) (fun r => b.powersetCard r) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun t hi hj =>
      hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  rw [choices, sum_biUnion hd, cut]
  refine sum_congr rfl fun r _ => ?_
  rw [mass, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [(mem_powersetCard.mp ht).2]

abbrev Pick (s : Finset ℕ) := (j : ℕ) → j ∈ s → Finset ℕ

def selections (s : Finset ℕ) (bins : ℕ → Finset ℕ) (k : ℕ → ℕ) : Finset (Pick s) :=
  s.pi (fun j => choices (bins j) (k j))

def chosen (s : Finset ℕ) (t : Pick s) : Finset ℕ :=
  s.attach.biUnion fun j => t j.val j.property

def coefficient (s : Finset ℕ) (t : Pick s) : ℝ :=
  ∏ j ∈ s.attach, (-1:ℝ)^(t j.val j.property).card

theorem coeff_abs (s : Finset ℕ) (t : Pick s) : |coefficient s t| = 1 := by
  rw [coefficient, Finset.abs_prod]
  simp [abs_pow]

variable {s : Finset ℕ} {bins : ℕ → Finset ℕ} {k : ℕ → ℕ}

theorem pick_condition {t : Pick s} (ht : t ∈ selections s bins k) {j : ℕ} (hj : j ∈ s) :
    t j hj ⊆ bins j ∧ (t j hj).card ≤ k j :=
  mem_choices.mp (mem_pi.mp ht j hj)

theorem pick_disjoint (hd : Set.PairwiseDisjoint (↑s) bins)
    {t : Pick s} (ht : t ∈ selections s bins k) :
    Set.PairwiseDisjoint (↑s.attach : Set ↥s) (fun j : ↥s => t j.val j.property) := by
  intro i _ j _ hij
  have hn : i.val ≠ j.val := fun e => hij (Subtype.ext e)
  exact Disjoint.mono (pick_condition ht i.property).1 (pick_condition ht j.property).1
    (hd i.property j.property hn)

theorem prod_cut_expansion (hd : Set.PairwiseDisjoint (↑s) bins)
    (k : ℕ → ℕ) (x : ℕ → ℝ) :
    (∏ j ∈ s, cut (bins j) x (k j)) =
      ∑ t ∈ selections s bins k, coefficient s t * ∏ p ∈ chosen s t, x p := by
  simp_rw [cut_expansion]
  rw [prod_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_mul_distrib, coefficient, chosen, prod_biUnion (pick_disjoint hd ht)]

/-- Disjoint bins recover every local choice from its global prime set. -/
theorem recover_pick (hd : Set.PairwiseDisjoint (↑s) bins)
    {t : Pick s} (ht : t ∈ selections s bins k) {j : ℕ} (hj : j ∈ s) :
    t j hj = chosen s t ∩ bins j := by
  ext p
  rw [mem_inter]
  constructor
  · intro hp
    exact ⟨mem_biUnion.mpr ⟨⟨j,hj⟩,mem_attach _ _,hp⟩,(pick_condition ht hj).1 hp⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨⟨i,hi⟩,_,hpi⟩ := mem_biUnion.mp ha
    by_cases he : i = j
    · subst i
      exact hpi
    · exact False.elim (disjoint_left.mp (hd hi hj he) ((pick_condition ht hi).1 hpi) hb)

def modulus (s : Finset ℕ) (t : Pick s) : ℕ := ∏ p ∈ chosen s t, p

theorem modulus_factors (hp : ∀ j ∈ s, ∀ p ∈ bins j, Nat.Prime p)
    {t : Pick s} (ht : t ∈ selections s bins k) :
    (modulus s t).primeFactors = chosen s t := by
  apply Nat.primeFactors_prod
  intro p h
  obtain ⟨i,_,hpi⟩ := mem_biUnion.mp h
  exact hp i i.property p ((pick_condition ht i.property).1 hpi)

theorem modulus_squarefree (hp : ∀ j ∈ s, ∀ p ∈ bins j, Nat.Prime p)
    {t : Pick s} (ht : t ∈ selections s bins k) : Squarefree (modulus s t) := by
  have h := Nat.squarefree_prod_primeFactors (modulus s t)
  rw [modulus_factors hp ht] at h
  exact h

/-- Every modulus occurs at most once within a product of local truncations. -/
theorem modulus_injective (hd : Set.PairwiseDisjoint (↑s) bins)
    (hp : ∀ j ∈ s, ∀ p ∈ bins j, Nat.Prime p) :
    Set.InjOn (modulus s) (↑(selections s bins k) : Set (Pick s)) := by
  intro t ht u hu he
  have eq : chosen s t = chosen s u := by
    rw [← modulus_factors hp ht, ← modulus_factors hp hu, he]
  funext j hj
  rw [recover_pick hd ht hj, recover_pick hd hu hj, eq]

theorem selections_bound (hd : Set.PairwiseDisjoint (↑s) bins)
    (hp : ∀ j ∈ s, ∀ p ∈ bins j, Nat.Prime p)
    (N : ℕ) (hN : ∀ t ∈ selections s bins k, modulus s t < N) :
    (selections s bins k).card ≤ N := by
  have hm : Set.MapsTo (modulus s) (↑(selections s bins k)) (↑(range N)) :=
    fun t ht => mem_range.mpr (hN t ht)
  simpa only [card_range] using card_le_card_of_injOn (modulus s) hm (modulus_injective hd hp)

variable {Ω : Type*}

def poly (s : Finset ℕ) (bins : ℕ → Finset ℕ) (k : ℕ → ℕ) (x : ℕ → ℝ) : ℝ :=
  ∏ j ∈ s, cut (bins j) x (k j)

/-- From the discrepancy of one squarefree modulus (the CRT input) to
    a complete product of truncations. N strictly exceeds every modulus. -/
theorem polynomial_discrepancy (hd : Set.PairwiseDisjoint (↑s) bins)
    (hp : ∀ j ∈ s, ∀ p ∈ bins j, Nat.Prime p)
    (N : ℕ) (hN : ∀ t ∈ selections s bins k, modulus s t < N)
    (w : Finset Ω) (y : Ω → ℕ → ℝ) (A : ℝ) (x : ℕ → ℝ)
    (he : ∀ t ∈ selections s bins k,
        |(∑ u ∈ w, ∏ p ∈ chosen s t, y u p) -
          A * (∏ p ∈ chosen s t, x p)| ≤ modulus s t) :
    |(∑ u ∈ w, poly s bins k (y u)) - A * poly s bins k x| ≤ (N : ℝ)^2 := by
  unfold poly
  simp_rw [prod_cut_expansion hd]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _t ∈ selections s bins k, (N:ℝ)) ?_ ?_
  · refine sum_le_sum fun t ht => ?_
    rw [← mul_sum, mul_left_comm A, ← mul_sub, abs_mul, coeff_abs, one_mul]
    exact (he t ht).trans (by exact_mod_cast (hN t ht).le)
  · rw [sum_const, nsmul_eq_mul, pow_two]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast selections_bound hd hp N hN) (by positivity)

theorem selections_mono {l : ℕ → ℕ} (hkl : ∀ i ∈ s, k i ≤ l i) :
    selections s bins k ⊆ selections s bins l := by
  intro t ht
  refine mem_pi.mpr fun j hj => mem_choices.mpr ?_
  exact ⟨(pick_condition ht hj).1,(pick_condition ht hj).2.trans (hkl j hj)⟩

def liftAt (k : ℕ → ℕ) (i j : ℕ) := if i = j then k j + 1 else k j

theorem correction_as_polys (s : Finset ℕ) (bins : ℕ → Finset ℕ)
    (k : ℕ → ℕ) (x : ℕ → ℝ) :
    errorSum s (fun i => cut (bins i) x (k i+1)) (fun i => cut (bins i) x (k i)) =
    ∑ i ∈ s, (poly s bins k x - poly s bins (liftAt k i) x) := by
  unfold errorSum poly
  refine sum_congr rfl fun i hi => ?_
  have hp : (∏ j ∈ s.erase i, cut (bins j) x (liftAt k i j)) =
      ∏ j ∈ s.erase i, cut (bins j) x (k j) := by
    refine prod_congr rfl fun j hj => ?_
    simp [liftAt,(ne_of_mem_erase hj).symm]
  rw [← mul_prod_erase s (fun j => cut (bins j) x (k j)) hi,
      ← mul_prod_erase s (fun j => cut (bins j) x (liftAt k i j)) hi,hp,sub_mul]
  simp [liftAt]

/-- Lower polynomial retaining just the one-bin corrections. -/
def lowerPoly (s : Finset ℕ) (bins : ℕ → Finset ℕ) (k : ℕ → ℕ) (x : ℕ → ℝ) :=
  poly s bins k x - ∑ i ∈ s, (poly s bins k x - poly s bins (liftAt k i) x)

def survival (s : Finset ℕ) (bins : ℕ → Finset ℕ) (x : ℕ → ℝ) :=
  ∏ j ∈ s, ∏ p ∈ bins j, (1 - x p)

theorem lowerPoly_eq (s : Finset ℕ) (bins : ℕ → Finset ℕ) (k : ℕ → ℕ)
    (x : ℕ → ℝ) :
    lowerPoly s bins k x =
      poly s bins k x -
        errorSum s (fun i => cut (bins i) x (k i+1)) (fun i => cut (bins i) x (k i)) := by
  rw [correction_as_polys]
  rfl

theorem sandwich (s : Finset ℕ) (bins : ℕ → Finset ℕ) (k : ℕ → ℕ)
    (x : ℕ → ℝ) (hx : ∀ j ∈ s, ∀ p ∈ bins j, 0 ≤ x p ∧ x p ≤ 1) :
    lowerPoly s bins (fun i => 2*k i) x ≤ survival s bins x ∧
    survival s bins x ≤ poly s bins (fun i => 2*k i) x := by
  rw [lowerPoly_eq]
  exact product_bounds s (fun i => ∏ p ∈ bins i, (1 - x p))
    (fun i => cut (bins i) x (2*k i+1)) (fun i => cut (bins i) x (2*k i))
    (fun j hj => prod_nonneg (fun p hp => sub_nonneg.mpr (hx j hj p hp).2))
    (fun j hj => (cut_bounds _ x (hx j hj) (k j)).1)
    (fun j hj => (cut_bounds _ x (hx j hj) (k j)).2)

theorem lower_discrepancy (s : Finset ℕ) (bins : ℕ → Finset ℕ)
    (k : ℕ → ℕ) (w : Finset Ω) (y : Ω → ℕ → ℝ) (A : ℝ) (x : ℕ → ℝ) (E : ℝ)
    (he : ∀ l : ℕ → ℕ, (∀ j ∈ s, l j ≤ k j+1) →
       |(∑ u ∈ w, poly s bins l (y u)) - A * poly s bins l x| ≤ E) :
    A * lowerPoly s bins k x - (1+2*s.card)*E ≤ ∑ u ∈ w, lowerPoly s bins k (y u) := by
  have h₀ := abs_le.mp (he k (fun j _ => Nat.le_succ _))
  have h₁ :
      (∑ i ∈ s, ∑ u ∈ w, (poly s bins k (y u) - poly s bins (liftAt k i) (y u))) -
      A * (∑ i ∈ s, (poly s bins k x - poly s bins (liftAt k i) x)) ≤
      (s.card:ℝ) * (2*E) := by
    rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i _ => ?_
    have hi := abs_le.mp (he (liftAt k i) (by
      intro j _
      unfold liftAt
      split <;> omega))
    rw [sum_sub_distrib]
    linarith only [h₀.2, hi.1]
  unfold lowerPoly
  conv_rhs => rw [sum_sub_distrib, sum_comm (s := w) (t := s)]
  linarith only [h₀.1, h₁]

def cutoff (h j : ℕ) : ℕ := 200*h+2*j

/-- Quantitative sieve estimate for a finite sample and bounded weights.
    The hypotheses supply local masses, a strict upper bound N for the
    resulting moduli, and the CRT discrepancy for each single modulus. -/
theorem finite_comparison (hd : Set.PairwiseDisjoint (↑s) bins)
    (hp : ∀ j ∈ s, ∀ p ∈ bins j, Nat.Prime p)
    (h N : ℕ) (hh : 1 ≤ h)
    (hN : ∀ t ∈ selections s bins (fun j => cutoff h j+1), modulus s t < N)
    (w : Finset Ω) (y : Ω → ℕ → ℝ) (A : ℝ) (x : ℕ → ℝ)
    (hy : ∀ u ∈ w, ∀ j ∈ s, ∀ p ∈ bins j, 0 ≤ y u p ∧ y u p ≤ 1)
    (hA : 0 ≤ A)
    (hx : ∀ j ∈ s, ∀ p ∈ bins j, 0 ≤ x p ∧ x p ≤ 1/2)
    (hm : ∀ j ∈ s, (∑ p ∈ bins j, x p) ≤ 6 * h)
    (he : ∀ t ∈ selections s bins (fun j => cutoff h j+1),
        |(∑ u ∈ w, ∏ p ∈ chosen s t, y u p) -
          A * (∏ p ∈ chosen s t, x p)| ≤ modulus s t) :
    3/4*A*survival s bins x - (1+2*s.card)*(N:ℝ)^2 ≤
        (∑ u ∈ w, survival s bins (y u)) ∧
    (∑ u ∈ w, survival s bins (y u)) ≤ 2*A*survival s bins x + (N:ℝ)^2 := by
  have aux (l : ℕ → ℕ) (hl : ∀ j ∈ s, l j ≤ cutoff h j+1) :
      |(∑ u ∈ w, poly s bins l (y u)) - A * poly s bins l x| ≤ (N:ℝ)^2 := by
    exact polynomial_discrepancy hd hp N (fun t ht => hN t (selections_mono hl ht))
      w y A x (fun t ht => he t (selections_mono hl ht))
  have dl := lower_discrepancy s bins (cutoff h) w y A x ((N:ℝ)^2) aux
  have du := (abs_le.mp (aux (cutoff h) (fun _ _ => Nat.le_succ _))).2
  have hc : (fun j => 2*(100*h+j)) = cutoff h := by
    funext j
    unfold cutoff
    ring
  have hs (u : Ω) (hu : u ∈ w) :
      lowerPoly s bins (cutoff h) (y u) ≤ survival s bins (y u) ∧
      survival s bins (y u) ≤ poly s bins (cutoff h) (y u) := by
    rw [← hc]
    exact sandwich s bins (fun i => 100*h+i) (y u) (hy u hu)
  obtain ⟨lo,_,_,hi⟩ := simultaneous_model s bins x h hh hx hm
  have hlo : 3/4 * survival s bins x ≤ lowerPoly s bins (cutoff h) x := by
    rw [lowerPoly_eq]
    exact lo
  have hhi : poly s bins (cutoff h) x ≤ 2 * survival s bins x := hi
  constructor
  · refine le_trans ?_ (sum_le_sum (fun u hu => (hs u hu).1))
    linarith only [dl,mul_le_mul_of_nonneg_left hlo hA]
  · refine le_trans (sum_le_sum (fun u hu => (hs u hu).2)) ?_
    linarith only [du,mul_le_mul_of_nonneg_left hhi hA]

def hit (F : Ω → ℕ) (u : Ω) (p : ℕ) : ℝ := if p ∣ F u then 1 else 0

def sifted (s : Finset ℕ) (bins : ℕ → Finset ℕ) (w : Finset Ω) (F : Ω → ℕ) : Finset Ω :=
  w.filter fun u => ∀ j ∈ s, ∀ p ∈ bins j, ¬ p ∣ F u

theorem survival_count (s : Finset ℕ) (bins : ℕ → Finset ℕ) (w : Finset Ω) (F : Ω → ℕ) :
    (∑ u ∈ w, survival s bins (hit F u)) = ((sifted s bins w F).card : ℝ) := by
  rw [sifted, natCast_card_filter]
  refine sum_congr rfl fun u _ => ?_
  unfold survival
  split
  · rename_i h
    refine prod_eq_one fun j hj => prod_eq_one fun p hp => ?_
    simp [hit, h j hj p hp]
  · rename_i h
    by_contra hn
    refine h fun j hj p hp hd => hn (prod_eq_zero hj (prod_eq_zero hp ?_))
    simp [hit,hd]

theorem modulus_dvd (hp : ∀ j ∈ s, ∀ p ∈ bins j, Nat.Prime p)
    {t : Pick s} (ht : t ∈ selections s bins k) (a : ℕ) :
    modulus s t ∣ a ↔ ∀ p ∈ chosen s t, p ∣ a := by
  have hf := modulus_factors hp ht
  by_cases ha : a = 0
  · simp [ha]
  constructor
  · intro hm p h
    exact dvd_trans (dvd_prod_of_mem (fun p => p) h) hm
  · intro h
    have sub : (modulus s t).primeFactors ⊆ a.primeFactors := by
      intro p hp'
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp',h p (hf ▸ hp'),ha⟩
    have hdiv := (Nat.prod_primeFactors_dvd_iff ha).mpr sub
    rw [hf] at hdiv
    exact hdiv

theorem multiple_count (hp : ∀ j ∈ s, ∀ p ∈ bins j, Nat.Prime p)
    {t : Pick s} (ht : t ∈ selections s bins k) (w : Finset Ω) (F : Ω → ℕ) :
    (∑ u ∈ w, ∏ p ∈ chosen s t, hit F u p) =
      ((w.filter fun u => modulus s t ∣ F u).card : ℝ) := by
  rw [natCast_card_filter]
  refine sum_congr rfl fun u _ => ?_
  split
  · rename_i h
    refine prod_eq_one fun p hp' => ?_
    simp [hit,(modulus_dvd hp ht (F u)).mp h p hp']
  · rename_i h
    by_contra hn
    refine h ((modulus_dvd hp ht (F u)).mpr ?_)
    intro p hp'
    by_contra hd
    exact hn (prod_eq_zero hp' (by simp [hit,hd]))

/-- Finite sieve, with explicit constants. The only distribution input is a
    separate discrepancy bound for each squarefree modulus below N. -/
theorem finite_sieve (hd : Set.PairwiseDisjoint (↑s) bins)
    (hp : ∀ j ∈ s, ∀ p ∈ bins j, Nat.Prime p)
    (h N : ℕ) (hh : 1 ≤ h)
    (hN : ∀ t ∈ selections s bins (fun j => cutoff h j+1), modulus s t < N)
    (w : Finset Ω) (F : Ω → ℕ) (A : ℝ) (x : ℕ → ℝ)
    (hA : 0 ≤ A)
    (hx : ∀ j ∈ s, ∀ p ∈ bins j, 0 ≤ x p ∧ x p ≤ 1/2)
    (hm : ∀ j ∈ s, (∑ p ∈ bins j, x p) ≤ 6 * h)
    (he : ∀ t ∈ selections s bins (fun j => cutoff h j+1),
        |((w.filter fun u => modulus s t ∣ F u).card : ℝ) -
          A * (∏ p ∈ chosen s t, x p)| ≤ modulus s t) :
    3/4*A*survival s bins x - (1+2*s.card)*(N:ℝ)^2 ≤
        ((sifted s bins w F).card : ℝ) ∧
    ((sifted s bins w F).card : ℝ) ≤ 2*A*survival s bins x + (N:ℝ)^2 := by
  rw [← survival_count]
  refine finite_comparison hd hp h N hh hN w (hit F) A x ?_ hA hx hm ?_
  · intro u _ j _ p _
    unfold hit
    split <;> norm_num
  · intro t ht
    rw [multiple_count hp ht]
    exact he t ht

/-- Sum of the logarithmic size bounds for the admissible moduli. -/
theorem dyadic_sum (s : Finset ℕ) (h : ℕ) :
    (∑ j ∈ s, ((cutoff h j+1:ℕ):ℝ) * ((1:ℝ)/2)^j) ≤ 400*h+6 := by
  obtain ⟨n,hn⟩ := exists_nat_subset_range s
  refine (sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => by positivity)).trans ?_
  have hsum : (∑ j ∈ range n, ((cutoff h j+1:ℕ):ℝ) * ((1:ℝ)/2)^j) =
      400*h+6 - (400*h+4*n+6)*((1:ℝ)/2)^n := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,pow_succ,cutoff]
      push_cast
      ring
  rw [hsum]
  exact sub_le_self _ (by positivity)

/-- In the application, L is the logarithm of z. -/
theorem dyadic_modulus (hd : Set.PairwiseDisjoint (↑s) bins)
    (h : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (hy : ∀ j ∈ s, ∀ p ∈ bins j, (p:ℝ) ≤ Real.exp (((1:ℝ)/2)^j * L))
    {t : Pick s} (ht : t ∈ selections s bins (fun j => cutoff h j+1)) :
    (modulus s t : ℝ) ≤ Real.exp ((400*h+6)*L) := by
  let g (j : ℕ) := ((cutoff h j+1:ℕ):ℝ) * ((1:ℝ)/2)^j * L
  have hs : (∑ j ∈ s, g j) ≤ (400*h+6)*L := by
    unfold g
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (dyadic_sum s h) hL
  refine le_trans ?_ (Real.exp_le_exp.mpr hs)
  rw [modulus, Nat.cast_prod, chosen, prod_biUnion (pick_disjoint hd ht),
      Real.exp_sum, ← prod_attach s (fun j => Real.exp (g j))]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg (fun _ _ => by positivity)) ?_
  intro i _
  let j := i.val
  let b := t j i.property
  let c := ((1:ℝ)/2)^j * L
  have hbc : (b.card:ℝ) ≤ ((cutoff h j+1:ℕ):ℝ) := by
    exact_mod_cast (pick_condition ht i.property).2
  calc
    _ ≤ ∏ _p ∈ b, Real.exp c :=
      prod_le_prod₀ (fun _ _ => by positivity)
        (fun p hp => hy j i.property p ((pick_condition ht i.property).1 hp))
    _ = Real.exp (b.card*c) := by rw [prod_const,Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      unfold g
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hbc (by unfold c; positivity)

theorem dyadic_cutoff (h : ℕ) (hh : 1 ≤ h) (T : ℝ) (hT : 0 ≤ T) :
    Real.exp ((400*h+6) * (T/(4096*h))) ≤ Real.exp (T/8) := by
  have hpos : 0 < (h:ℝ) := by exact_mod_cast hh
  apply Real.exp_le_exp.mpr
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hb : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  linarith only [mul_le_mul_of_nonneg_right hb hT,hT]

/-- Finite form of the appendix estimate for the product F of the forms.
    Take T = log X, A = X/d, N just above exp(T/8), and let w already
    impose the congruence modulo d. The single-modulus estimate he is the
    input obtained from the CRT and counting residue classes. -/
theorem dyadic_sieve (hd : Set.PairwiseDisjoint (↑s) bins)
    (hp : ∀ j ∈ s, ∀ p ∈ bins j, Nat.Prime p)
    (h N : ℕ) (hh : 1 ≤ h) (T : ℝ) (hT : 0 ≤ T) (hN : Real.exp (T/8) < N)
    (hy : ∀ j ∈ s, ∀ p ∈ bins j,
         (p:ℝ) ≤ Real.exp (((1:ℝ)/2)^j * (T/(4096*h))))
    (w : Finset Ω) (F : Ω → ℕ) (A : ℝ) (x : ℕ → ℝ)
    (hA : 0 ≤ A)
    (hx : ∀ j ∈ s, ∀ p ∈ bins j, 0 ≤ x p ∧ x p ≤ 1/2)
    (hm : ∀ j ∈ s, (∑ p ∈ bins j, x p) ≤ 6 * h)
    (he : ∀ D : ℕ, Squarefree D → D < N → D.primeFactors ⊆ s.biUnion bins →
        |((w.filter fun u => D ∣ F u).card : ℝ) -
          A * (∏ p ∈ D.primeFactors, x p)| ≤ D) :
    3/4*A*survival s bins x - (1+2*s.card)*(N:ℝ)^2 ≤
        ((sifted s bins w F).card : ℝ) ∧
    ((sifted s bins w F).card : ℝ) ≤ 2*A*survival s bins x + (N:ℝ)^2 := by
  have hb (t : Pick s) (ht : t ∈ selections s bins (fun j => cutoff h j+1)) :
      modulus s t < N := by
    have hl : 0 ≤ T/(4096*h) := by positivity
    have hr := (dyadic_modulus hd h _ hl hy ht).trans (dyadic_cutoff h hh T hT)
    exact_mod_cast (lt_of_le_of_lt hr hN)
  apply finite_sieve hd hp h N hh hb w F A x hA hx hm
  intro t ht
  have sub : (modulus s t).primeFactors ⊆ s.biUnion bins := by
    rw [modulus_factors hp ht]
    intro p hp'
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp'
    exact mem_biUnion.mpr ⟨j.val,j.property,(pick_condition ht j.property).1 hj⟩
  have hmod := he (modulus s t) (modulus_squarefree hp ht) (hb t ht) sub
  rw [modulus_factors hp ht] at hmod
  exact hmod

/-- One residue class in a translated interval of X successive integers. -/
def row (X q r : ℕ) := (range X).filter fun u => u % q = r

theorem row_lower (X q r : ℕ) (hr : r < q) :
    X / q ≤ (row X q r).card := by
  have hm : Set.MapsTo (fun i => r+q*i) (↑(range (X/q))) (↑(row X q r)) := by
    intro i hi
    have hii := mem_range.mp hi
    have hle : q*(i+1) ≤ X :=
      (Nat.mul_le_mul_left q (show i+1 ≤ X/q from hii)).trans (Nat.mul_div_le X q)
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · rw [mul_add,mul_one] at hle
      change r + q*i < X
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hin : Set.InjOn (fun i => r+q*i) (↑(range (X/q)) : Set ℕ) := by
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (Nat.add_left_cancel he)
  simpa only [card_range] using card_le_card_of_injOn _ hm hin

theorem row_upper (X q r : ℕ) :
    (row X q r).card ≤ X / q + 1 := by
  have hm : Set.MapsTo (fun i => i/q) (↑(row X q r)) (↑(range (X/q+1))) := by
    intro i hi
    have hii := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right hii.le))
  have hin : Set.InjOn (fun i => i/q) (↑(row X q r) : Set ℕ) := by
    intro i hi j hj he
    have h₁ := Nat.mod_add_div i q
    have h₂ := Nat.mod_add_div j q
    change i/q = j/q at he
    rw [(mem_filter.mp hi).2,he] at h₁
    rw [(mem_filter.mp hj).2] at h₂
    exact h₁.symm.trans h₂
  simpa only [card_range] using card_le_card_of_injOn _ hm hin

theorem row_error (X q r : ℕ) (hr : r < q) :
    |((row X q r).card : ℝ) - X/(q:ℝ)| ≤ 1 := by
  have hq : 0 < q := by omega
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq
  have h₁ : ((X/q:ℕ):ℝ) ≤ (row X q r).card := by exact_mod_cast row_lower X q r hr
  have h₂ : ((row X q r).card:ℝ) ≤ ((X/q:ℕ):ℝ)+1 := by exact_mod_cast row_upper X q r
  have h₃ : ((X/q:ℕ):ℝ) ≤ X/(q:ℝ) := by
    rw [le_div_iff₀ hqp]
    exact_mod_cast Nat.div_mul_le_self X q
  have h₄ : (X:ℝ)/q < ((X/q:ℕ):ℝ)+1 := by
    rw [div_lt_iff₀ hqp]
    have hn : X < (X/q+1)*q := by
      rw [add_mul,one_mul,mul_comm]
      have := Nat.mod_add_div X q
      have := Nat.mod_lt X hq
      omega
    exact_mod_cast hn
  rw [abs_le]
  constructor <;> linarith

theorem classes_error (X q : ℕ) (R : Finset ℕ) (hr : ∀ r ∈ R, r < q) :
    |((R.biUnion (row X q)).card : ℝ) - R.card*(X/(q:ℝ))| ≤ R.card := by
  have hd : Set.PairwiseDisjoint (↑R) (row X q) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun u hi hj => ?_
    exact hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  rw [card_biUnion hd,Nat.cast_sum,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ R, (1:ℝ) := sum_le_sum fun r h => row_error X q r (hr r h)
    _ = _ := by simp

/-- For an interval shifted to [0,X), the single-modulus discrepancy
    follows once the CRT supplies the distinct residues and their number. -/
theorem progression_error (X d D : ℕ) (hD : 0 < D) (R w : Finset ℕ)
    (F : ℕ → ℕ) (x : ℕ → ℝ)
    (hr : ∀ r ∈ R, r < d*D) (hc : R.card ≤ D)
    (hf : (w.filter fun u => D ∣ F u) = R.biUnion (row X (d*D)))
    (hw : (R.card:ℝ) = D * (∏ p ∈ D.primeFactors, x p)) :
    |((w.filter fun u => D ∣ F u).card : ℝ) -
      (X/(d:ℝ)) * (∏ p ∈ D.primeFactors, x p)| ≤ D := by
  have he := classes_error X (d*D) R hr
  have eq : (R.card:ℝ)*(X/((d*D:ℕ):ℝ)) =
      (X/(d:ℝ)) * (∏ p ∈ D.primeFactors, x p) := by
    have hd : (D:ℝ) ≠ 0 := (show 0 < (D:ℝ) by exact_mod_cast hD).ne'
    rw [hw, Nat.cast_mul, ← div_div]
    rw [mul_comm (D:ℝ), mul_assoc, mul_div_cancel₀ _ hd, mul_comm]
  rw [hf, ← eq]
  exact he.trans (by exact_mod_cast hc)

/-- Version with exact CRT residue data but no discrepancy assumption.
    The base progression is imposed by w. Values F u are the translated
    products of all the forms. -/
theorem progression_sieve (hd : Set.PairwiseDisjoint (↑s) bins)
    (hp : ∀ j ∈ s, ∀ p ∈ bins j, Nat.Prime p)
    (h N : ℕ) (hh : 1 ≤ h) (T : ℝ) (hT : 0 ≤ T) (hN : Real.exp (T/8) < N)
    (hy : ∀ j ∈ s, ∀ p ∈ bins j,
         (p:ℝ) ≤ Real.exp (((1:ℝ)/2)^j * (T/(4096*h))))
    (X d : ℕ) (w : Finset ℕ) (F : ℕ → ℕ) (x : ℕ → ℝ)
    (hx : ∀ j ∈ s, ∀ p ∈ bins j, 0 ≤ x p ∧ x p ≤ 1/2)
    (hm : ∀ j ∈ s, (∑ p ∈ bins j, x p) ≤ 6 * h)
    (crt : ∀ D : ℕ, Squarefree D → D < N → D.primeFactors ⊆ s.biUnion bins →
      ∃ R : Finset ℕ, (∀ r ∈ R, r < d*D) ∧ R.card ≤ D ∧
        (w.filter fun u => D ∣ F u) = R.biUnion (row X (d*D)) ∧
        (R.card:ℝ) = D * (∏ p ∈ D.primeFactors, x p)) :
    3/4*(X/(d:ℝ))*survival s bins x - (1+2*s.card)*(N:ℝ)^2 ≤
        ((sifted s bins w F).card : ℝ) ∧
    ((sifted s bins w F).card : ℝ) ≤ 2*(X/(d:ℝ))*survival s bins x + (N:ℝ)^2 := by
  refine dyadic_sieve hd hp h N hh T hT hN hy w F _ x (by positivity) hx hm ?_
  intro D hs hlt hsub
  obtain ⟨R,hr,hc,hf,hw⟩ := crt D hs hlt hsub
  exact progression_error X d D (Nat.pos_of_ne_zero hs.ne_zero) R w F x hr hc hf hw

end Expansion
end

end A085044Sieve

/- Finite divisor pairing and simultaneous selection in the final sieve step. -/
namespace A085044.Sieve
open Finset

/-- Candidate divisors up to the cutoff D, all prime factors greater than z. -/
def candidates (z D : ℕ) : Finset ℕ :=
  (Icc 1 D).filter (fun d => ∀ p ∈ d.primeFactors, z < p)

/-- One of the two complementary divisors is at most D. -/
theorem divisor_pairing {n D : ℕ} (hsqrt : Nat.sqrt n ≤ D)
    (A : Finset ℕ) (hA : ∀ d ∈ n.divisors, d ≤ D → d ∈ A) :
    n.divisors.card ≤ 2 * (A.filter (fun d => d ∣ n)).card := by
  let B := A.filter (fun d => d ∣ n)
  have hb : ∀ d ∈ n.divisors, d ≤ D → d ∈ B := by
    intro d hd hle
    exact mem_filter.mpr ⟨hA d hd hle, Nat.dvd_of_mem_divisors hd⟩
  have hsub : n.divisors ⊆ B ∪ B.image (fun d => n / d) := by
    intro d hd
    obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hd
    apply mem_union.mpr
    by_cases h : d ≤ D
    · exact Or.inl (hb d hd h)
    right
    have hsmall : n / d ≤ D := by
      by_contra hbig
      have hsq : (D + 1) * (D + 1) ≤ n := calc
        _ ≤ d * (n / d) := Nat.mul_le_mul (by omega) (by omega)
        _ = n := Nat.mul_div_cancel' hdvd
      have := Nat.le_sqrt.mpr hsq
      omega
    have hm : n / d ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn⟩
    exact mem_image.mpr ⟨n / d, hb _ hm hsmall, Nat.div_div_self hdvd hn⟩
  calc
    _ ≤ (B ∪ B.image (fun d => n / d)).card := card_le_card hsub
    _ ≤ B.card + (B.image (fun d => n / d)).card := card_union_le _ _
    _ ≤ B.card + B.card := Nat.add_le_add_left card_image_le _
    _ = 2 * B.card := (two_mul _).symm

/-- The finite double count that changes a divisor sum to progression counts. -/
theorem divisor_sum_le {α : Type*} (S : Finset α) (F : α → ℕ) {z D : ℕ}
    (hsqrt : ∀ u ∈ S, Nat.sqrt (F u) ≤ D)
    (hrough : ∀ u ∈ S, ∀ p ∈ (F u).primeFactors, z < p) :
    ∑ u ∈ S, (F u).divisors.card ≤
      2 * ∑ d ∈ candidates z D, (S.filter (fun u => d ∣ F u)).card := by
  calc
    _ ≤ ∑ u ∈ S, 2 * ((candidates z D).filter (fun d => d ∣ F u)).card := by
      apply sum_le_sum
      intro u hu
      apply divisor_pairing (hsqrt u hu)
      intro d hd hle
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hle⟩, ?_⟩
      intro p hp
      obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hd
      exact hrough u hu p (Nat.primeFactors_mono hdvd hn hp)
    _ = _ := by
      rw [← mul_sum]
      simp_rw [card_filter]
      rw [sum_comm]

/-- Every squarefree value has one binary choice for each prime factor. -/
theorem divisor_count_squarefree {n : ℕ} (hsq : Squarefree n) :
    n.divisors.card = 2 ^ n.primeFactors.card := by
  rw [Nat.card_divisors hsq.ne_zero]
  calc
    _ = ∏ _p ∈ n.primeFactors, 2 := by
      refine prod_congr rfl ?_
      intro p hp
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hsq hprime hdvd]
    _ = _ := prod_const _

theorem prime_count_le {h n : ℕ} (hsq : Squarefree n)
    (hcount : n.divisors.card ≤ 2 ^ 24 * h ^ 2) :
    n.primeFactors.card ≤ 24 + 2 * Nat.clog 2 h := by
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  rw [← divisor_count_squarefree hsq, pow_add, Nat.mul_comm 2 (Nat.clog 2 h), pow_mul]
  exact hcount.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_pow_clog (b := 2) (by decide) h) 2))

/-- Averaging over the squarefree subset G selects one argument for all forms. -/
theorem simultaneous_by_average {α ι : Type*} (I : Finset ι)
    (G : Finset α) (F : ι → α → ℕ)
    (hne : G.Nonempty) (hlarge : ∀ u ∈ G, ∀ i ∈ I, 1 < F i u)
    (hsq : ∀ u ∈ G, Squarefree (∏ i ∈ I, F i u))
    (hsum : ∀ i ∈ I, ∑ u ∈ G, (F i u).divisors.card ≤
       G.card * (2 ^ 24 * I.card)) :
    ∃ u ∈ G, Squarefree (∏ i ∈ I, F i u) ∧
      (∑ i ∈ I, (F i u).divisors.card) ≤ 2 ^ 24 * I.card ^ 2 ∧
      ∀ i ∈ I, 1 ≤ (F i u).primeFactors.card ∧
        (F i u).primeFactors.card ≤ 24 + 2 * Nat.clog 2 I.card := by
  have ht : ∑ u ∈ G, ∑ i ∈ I, (F i u).divisors.card ≤
      ∑ _u ∈ G, 2 ^ 24 * I.card ^ 2 := by
    rw [sum_comm]
    refine (sum_le_sum hsum).trans ?_
    simp only [sum_const, smul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨u, hu, htotal⟩ := exists_le_of_sum_le hne ht
  refine ⟨u, hu, hsq u hu, htotal, ?_⟩
  intro i hi
  have hsqi : Squarefree (F i u) :=
    Squarefree.squarefree_of_dvd (dvd_prod_of_mem (fun j => F j u) hi) (hsq u hu)
  have hi_le : (F i u).divisors.card ≤ ∑ j ∈ I, (F j u).divisors.card :=
    single_le_sum (f := fun j => (F j u).divisors.card) (fun _ _ => Nat.zero_le _) hi
  exact ⟨card_pos.mpr (Nat.nonempty_primeFactors.mpr (hlarge u hu i hi)),
    prime_count_le hsqi (hi_le.trans htotal)⟩

/-- Here M stands for XV, E is a common upper bound on the absolute
progression errors, g is the number of squarefree arguments, and h is the
number of forms. The error allowance hM absorbs the lower-order term. -/
theorem progression_budget (A : Finset ℕ) (C : ℕ → ℕ)
    {g h : ℕ} {M E : ℝ} (hM : 0 ≤ M) (hG : M ≤ 3 * (g : ℝ))
    (harm : (∑ d ∈ A, 1 / (d : ℝ)) ≤ 200 * 4096 * (h : ℝ))
    (herror : (A.card : ℝ) * E ≤ M * h)
    (hprog : ∀ d ∈ A, (C d : ℝ) ≤ 2 * M / (d : ℝ) + E) :
    2 * (∑ d ∈ A, C d) ≤ g * (2 ^ 24 * h) := by
  have h2M : 0 ≤ 2 * M := by linarith
  have hc : (∑ d ∈ A, (C d : ℝ)) ≤
      2 * M * (200 * 4096 * h) + M * h := calc
    _ ≤ ∑ d ∈ A, (2 * M / (d : ℝ) + E) := sum_le_sum hprog
    _ = 2 * M * (∑ d ∈ A, 1 / (d : ℝ)) + (A.card : ℝ) * E := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      simp only [← mul_div_assoc, mul_one]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left harm h2M) herror
  have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg _
  have hgoal : (2 : ℝ) * (∑ d ∈ A, (C d : ℝ)) ≤
      (g : ℝ) * (2 ^ 24 * (h : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_right hG hh, mul_nonneg hg hh]
  exact_mod_cast hgoal

/-- Finite form of the last step of the sieve. Every assumption is on the
whole sifted set S or its squarefree subset G, before selecting an argument. -/
theorem simultaneous_from_progressions {α ι : Type*} (I : Finset ι)
    (S G : Finset α) (F : ι → α → ℕ) {z D : ℕ} {M E : ℝ}
    (hgs : G ⊆ S) (hM : 0 < M) (hG : M ≤ 3 * (G.card : ℝ))
    (hlarge : ∀ u ∈ S, ∀ i ∈ I, 1 < F i u)
    (hsq : ∀ u ∈ G, Squarefree (∏ i ∈ I, F i u))
    (hsqrt : ∀ i ∈ I, ∀ u ∈ S, Nat.sqrt (F i u) ≤ D)
    (hrough : ∀ i ∈ I, ∀ u ∈ S, ∀ p ∈ (F i u).primeFactors, z < p)
    (harm : (∑ d ∈ candidates z D, 1 / (d : ℝ)) ≤ 200 * 4096 * (I.card : ℝ))
    (herror : ((candidates z D).card : ℝ) * E ≤ M * I.card)
    (hprog : ∀ i ∈ I, ∀ d ∈ candidates z D,
      ((S.filter (fun u => d ∣ F i u)).card : ℝ) ≤ 2 * M / (d : ℝ) + E) :
    ∃ u ∈ G, Squarefree (∏ i ∈ I, F i u) ∧
      (∑ i ∈ I, (F i u).divisors.card) ≤ 2 ^ 24 * I.card ^ 2 ∧
      ∀ i ∈ I, 1 ≤ (F i u).primeFactors.card ∧
        (F i u).primeFactors.card ≤ 24 + 2 * Nat.clog 2 I.card := by
  have hne : G.Nonempty := by
    apply card_pos.mp
    have hreal : (0 : ℝ) < G.card := by linarith
    exact_mod_cast hreal
  refine simultaneous_by_average I G F hne (fun u hu => hlarge u (hgs hu)) hsq ?_
  intro i hi
  calc
    _ ≤ ∑ u ∈ S, (F i u).divisors.card :=
      sum_le_sum_of_subset_of_nonneg hgs (fun _ _ _ => Nat.zero_le _)
    _ ≤ 2 * ∑ d ∈ candidates z D, (S.filter (fun u => d ∣ F i u)).card :=
      divisor_sum_le S (F i) (hsqrt i hi) (hrough i hi)
    _ ≤ _ := progression_budget (candidates z D)
      (fun d => (S.filter (fun u => d ∣ F i u)).card)
      hM.le hG harm herror (hprog i hi)

/-- The exact reciprocal sum is at most the finite Euler product used in the
sieve. The upper endpoint X can be any integer at least as large as D. -/
theorem candidate_reciprocals {z D X : ℕ} (hDX : D ≤ X) :
    (∑ d ∈ candidates z D, 1 / (d : ℝ)) ≤
      ∏ p ∈ Ioc z X with p.Prime, (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro x y; simp [mul_comm] }
  have hnorm : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hsum :=
    (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := f) hnorm (Ioc z X)).2
  let t := candidates z D
  have hm (d : ↥t) : d.val ∈ Nat.factoredNumbers (Ioc z X) := by
    obtain ⟨hI, hs⟩ := mem_filter.mp d.property
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hI
    have hd : d.val ≠ 0 := by omega
    refine Nat.mem_factoredNumbers_iff_forall_le.mpr ⟨hd, ?_⟩
    intro p hpd hp hdvd
    exact mem_Ioc.mpr ⟨hs p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hd⟩),
      hpd.trans (hle.trans hDX)⟩
  let j : ↥t → Nat.factoredNumbers (Ioc z X) := fun d => ⟨d.val, hm d⟩
  have hj : Function.Injective j := by
    intro d d' h
    have hd : (j d).val = (j d').val := congrArg Subtype.val h
    exact Subtype.ext hd
  have hle := hsum.summable.sum_le_tsum (t.attach.image j)
    (fun d _ => show 0 ≤ f d.val from inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [hsum.tsum_eq, sum_image hj.injOn] at hle
  change (∑ d ∈ t.attach, f d.val) ≤ _ at hle
  rw [sum_attach] at hle
  simp only [one_div]
  exact hle

/-- Two affine values sharing a prime force the same prime to divide the
determinant of their coefficients, including when an intercept is negative. -/
theorem determinant_dvd {a b c d u : ℤ} {p m n : ℕ}
    (hm : (m : ℤ) = a * u + b) (hn : (n : ℤ) = c * u + d)
    (hpm : p ∣ m) (hpn : p ∣ n) :
    p ∣ (a * d - c * b).natAbs := by
  have heq : a * d - c * b = a * (n : ℤ) - c * (m : ℤ) := by
    rw [hm, hn]
    ring
  have hdiv : (p : ℤ) ∣ a * d - c * b := by
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpn) a)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpm) c)
  simpa using Int.natAbs_dvd_natAbs.mpr hdiv

/-- Individual squarefreeness gives squarefreeness of the product after the
sift has passed all nonzero pairwise determinants. -/
theorem squarefree_affine_product {ι : Type*} (I : Finset ι) (F : ι → ℕ)
    (a b : ι → ℤ) {u : ℤ} {z : ℕ}
    (haff : ∀ i ∈ I, (F i : ℤ) = a i * u + b i)
    (hdet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      0 < (a i * b j - a j * b i).natAbs ∧ (a i * b j - a j * b i).natAbs ≤ z)
    (hrough : ∀ i ∈ I, ∀ p ∈ (F i).primeFactors, z < p)
    (hsq : ∀ i ∈ I, Squarefree (F i)) :
    Squarefree (∏ i ∈ I, F i) := by
  refine squarefree_prod_of_pairwise_isCoprime ?_ hsq
  intro i hi j hj hij
  apply Nat.coprime_iff_isRelPrime.mp
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  have hgt := hrough i hi p (Nat.mem_primeFactors.mpr ⟨hp, hpi, (hsq i hi).ne_zero⟩)
  obtain ⟨hpos, hle⟩ := hdet i hi j hj hij
  have hdvd := determinant_dvd (haff i hi) (haff j hj) hpi hpj
  exact (Nat.not_le_of_gt hgt) ((Nat.le_of_dvd hpos hdvd).trans hle)

/-- A single residue class in the interval of length X has at most
floor (X / q) + 1 elements. -/
theorem card_one_class {S : Finset ℕ} {X q : ℕ} (hint : S ⊆ Ioc X (2*X))
    (hclass : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD q]) :
    S.card ≤ X / q + 1 := by
  let f := fun x : ℕ => (x - X) / q
  rw [← card_range (X / q + 1)]
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_Ioc.mp (hint hx)
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · intro x hx y hy hxy
    have hx1 := (mem_Ioc.mp (hint hx)).1.le
    have hy1 := (mem_Ioc.mp (hint hy)).1.le
    have he : (x - X) % q = (y - X) % q :=
      Nat.ModEq.sub_right hx1 hy1 (hclass x hx y hy)
    have hm := Nat.mod_add_div (x - X) q
    change (x - X) / q = (y - X) / q at hxy
    rw [he, hxy, Nat.mod_add_div] at hm
    omega

theorem primitive_square_class {p a b x y : ℕ} (hp : p.Prime) (hab : a.Coprime b)
    (hx : p * p ∣ a * x + b) (hy : p * p ∣ a * y + b) :
    x ≡ y [MOD p * p] := by
  have hpa : p.Coprime a := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hpb : p ∣ b := (Nat.dvd_add_right (dvd_mul_of_dvd_left hd x)).mp
      ((dvd_mul_right p p).trans hx)
    exact (hp.coprime_iff_not_dvd.mp (hab.of_dvd_left hd)) hpb
  have hcop : (p*p).Coprime a := by simpa [pow_two] using hpa.pow_left 2
  apply Nat.ModEq.cancel_left_of_coprime hcop
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl b)
    ((Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm)

/-- A telescoping bound on the large-prime-square tail, even when all
integers in the interval are counted. -/
theorem reciprocal_square_tail {z D : ℕ} (hz : 0 < z) (hzD : z ≤ D) :
    (∑ p ∈ Ioc z D, 1 / ((p : ℝ) * p)) ≤ 1 / (z : ℝ) := by
  have ht : (∑ p ∈ Ioc z D, 1 / ((p : ℝ) * p)) ≤
      1 / (z : ℝ) - 1 / (D : ℝ) := by
    induction D, hzD using Nat.le_induction with
    | base => simp
    | succ d hd ih =>
      rw [sum_Ioc_succ_top hd]
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hz.trans_le hd
      have step : (1 : ℝ) / (((d+1 : ℕ) : ℝ) * ((d+1 : ℕ) : ℝ)) ≤
          1 / (d : ℝ) - 1 / ((d+1 : ℕ) : ℝ) := by
        push_cast
        have hsd : (0 : ℝ) < d + 1 := by linarith
        field_simp
        nlinarith
      linarith
  exact ht.trans (sub_le_self _ (div_nonneg zero_le_one (Nat.cast_nonneg _)))

/-- One primitive affine form loses at most X / z + D arguments to
square factors. On a fixed affine family D may be taken of order sqrt X. -/
theorem square_exceptions {S : Finset ℕ} {X z D a b : ℕ}
    (hint : S ⊆ Ioc X (2*X)) (hz : 0 < z) (hzD : z ≤ D)
    (hab : a.Coprime b) (hpos : ∀ u ∈ S, 1 < a*u+b)
    (hsqrt : ∀ u ∈ S, Nat.sqrt (a*u+b) ≤ D)
    (hrough : ∀ u ∈ S, ∀ p ∈ (a*u+b).primeFactors, z < p) :
    ((S.filter (fun u => ¬Squarefree (a*u+b))).card : ℝ) ≤ (X : ℝ) / z + D := by
  let P := (Ioc z D).filter Nat.Prime
  let B := fun p : ℕ => S.filter (fun u => p*p ∣ a*u+b)
  have hsub : S.filter (fun u => ¬Squarefree (a*u+b)) ⊆ P.biUnion B := by
    intro u hu
    obtain ⟨huS, huB⟩ := mem_filter.mp hu
    have he : ∃ p : ℕ, p.Prime ∧ p*p ∣ a*u+b := by
      by_contra hem
      apply huB
      exact Nat.squarefree_iff_prime_squarefree.mpr
        (fun p hp hd => hem ⟨p, hp, hd⟩)
    obtain ⟨p, hp, hd⟩ := he
    have hgt : 0 < a*u+b := Nat.zero_lt_one.trans (hpos u huS)
    have hl := hrough u huS p (Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_mul_right p p).trans hd, hgt.ne'⟩)
    have hr := (Nat.le_sqrt.mpr (Nat.le_of_dvd hgt hd)).trans (hsqrt u huS)
    exact mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hr⟩, hp⟩, mem_filter.mpr ⟨huS, hd⟩⟩
  have hcount (p : ℕ) (hp : p ∈ P) : (B p).card ≤ X / (p*p) + 1 := by
    apply card_one_class (fun _ hu => hint (mem_filter.mp hu).1)
    intro x hx y hy
    exact primitive_square_class (mem_filter.mp hp).2 hab
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hsum : (S.filter (fun u => ¬Squarefree (a*u+b))).card ≤
      ∑ p ∈ P, (X / (p*p) + 1) :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum hcount))
  calc
    _ ≤ ∑ p ∈ P, ((X / (p*p) + 1 : ℕ) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ p ∈ P, ((X : ℝ) / ((p : ℝ)*p) + 1) := by
      apply sum_le_sum
      intro p _
      rw [Nat.cast_add, Nat.cast_one, ← Nat.cast_mul]
      exact add_le_add_left Nat.cast_div_le _
    _ ≤ ∑ p ∈ Ioc z D, ((X : ℝ) / ((p : ℝ)*p) + 1) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime _)
      intro p _ _
      exact add_nonneg (div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) zero_le_one
    _ = (X : ℝ) * (∑ p ∈ Ioc z D, 1 / ((p : ℝ)*p)) + ((D-z : ℕ) : ℝ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_sum]
      simp only [← mul_div_assoc, mul_one]
    _ ≤ _ := by
      have hsub' : ((D-z : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.sub_le D z
      have sum_bound := add_le_add (mul_le_mul_of_nonneg_left (reciprocal_square_tail hz hzD)
        (Nat.cast_nonneg X : (0 : ℝ) ≤ X)) hsub'
      simpa only [← mul_div_assoc, mul_one] using sum_bound

noncomputable def eulerBound (X : ℕ) : ℝ :=
  ∏ p ∈ Ioc 0 X with p.Prime, (1 - 1 / (p : ℝ))⁻¹

theorem eulerBound_pos (X : ℕ) : 0 < eulerBound X := by
  apply prod_pos
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  rw [one_div]
  exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1))

/-- The product over primes between the sifting threshold and the
upper endpoint is precisely the quotient of the two Euler products. -/
theorem eulerBound_interval {z X : ℕ} (hzX : z ≤ X) :
    (∏ p ∈ Ioc z X with p.Prime, (1 - 1 / (p : ℝ))⁻¹) =
      eulerBound X / eulerBound z := by
  let A := fun N : ℕ => (Ioc 0 N).filter Nat.Prime
  have hsub : A z ⊆ A X := by
    intro p hp
    obtain ⟨h, hprime⟩ := mem_filter.mp hp
    obtain ⟨hp0, hpz⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp0, hpz.trans hzX⟩, hprime⟩
  have hdiff : A X \ A z = (Ioc z X).filter Nat.Prime := by
    ext p
    simp only [A, mem_sdiff, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hp0, hpX⟩, hp⟩, hnot⟩
      have hlt : z < p := lt_of_not_ge (fun hz => hnot ⟨⟨hp0, hz⟩, hp⟩)
      exact ⟨⟨hlt, hpX⟩, hp⟩
    · rintro ⟨⟨hzp, hpX⟩, hp⟩
      exact ⟨⟨⟨by omega, hpX⟩, hp⟩, fun h => (Nat.not_le_of_gt hzp) h.1.2⟩
  apply (eq_div_iff (eulerBound_pos z).ne').mpr
  have he := prod_sdiff (f := fun p : ℕ => (1 - 1 / (p : ℝ))⁻¹) hsub
  rw [hdiff] at he
  exact he

/-- Quantitative union bound for the discarded square divisors. -/
theorem retain_good_arguments {ι : Type*} (I : Finset ι) (S : Finset ℕ)
    (B : ι → Finset ℕ) {M T : ℝ}
    (hS : M ≤ 2 * (S.card : ℝ)) (hT : 6 * (I.card : ℝ) * T ≤ M)
    (hsub : ∀ i ∈ I, B i ⊆ S) (hcard : ∀ i ∈ I, ((B i).card : ℝ) ≤ T) :
    ∃ G : Finset ℕ, G ⊆ S ∧ M ≤ 3 * (G.card : ℝ) ∧
       ∀ u ∈ G, ∀ i ∈ I, u ∉ B i := by
  let U := I.biUnion B
  have hU : U ⊆ S := by
    intro u hu
    obtain ⟨i, hi, hub⟩ := mem_biUnion.mp hu
    exact hsub i hi hub
  have hbound : (U.card : ℝ) ≤ (I.card : ℝ) * T := calc
    _ ≤ ∑ i ∈ I, ((B i).card : ℝ) := by
      have hnat : U.card ≤ ∑ i ∈ I, (B i).card := card_biUnion_le
      exact_mod_cast hnat
    _ ≤ ∑ _i ∈ I, T := sum_le_sum hcard
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  refine ⟨S \ U, sdiff_subset, ?_, ?_⟩
  · have he : ((S \ U).card : ℝ) + U.card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hU
    linarith
  · intro u hu i hi hub
    exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨i, hi, hub⟩)

/-- Finite last step of the simultaneous sieve. The affine forms have
natural coefficients after translating the variable far enough to the
right. The input is the sifted set and its progression count estimates.
No squarefree or prime-count conclusion is assumed. -/
theorem final_sieve_step {ι : Type*} (I : Finset ι) (a b : ι → ℕ)
    (S : Finset ℕ) {X z D : ℕ} {M E : ℝ}
    (hint : S ⊆ Ioc X (2 * X))
    (hz : 0 < z) (hzD : z ≤ D) (hDX : D ≤ X)
    (hprim : ∀ i ∈ I, (a i).Coprime (b i))
    (hdet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      0 < ((a i : ℤ) * b j - (a j : ℤ) * b i).natAbs ∧
      ((a i : ℤ) * b j - (a j : ℤ) * b i).natAbs ≤ z)
    (hlarge : ∀ u ∈ S, ∀ i ∈ I, 1 < a i * u + b i)
    (hsqrt : ∀ i ∈ I, ∀ u ∈ S, Nat.sqrt (a i * u + b i) ≤ D)
    (hrough : ∀ i ∈ I, ∀ u ∈ S, ∀ p ∈ (a i * u + b i).primeFactors, z < p)
    (hM : 0 < M) (hS : M ≤ 2 * (S.card : ℝ))
    (hloss : 6 * (I.card : ℝ) * ((X : ℝ) / z + D) ≤ M)
    (hEuler : eulerBound X / eulerBound z ≤ 200 * 4096 * (I.card : ℝ))
    (hE : 0 ≤ E) (herror : (D : ℝ) * E ≤ M * I.card)
    (hprog : ∀ i ∈ I, ∀ d ∈ candidates z D,
      ((S.filter (fun u => d ∣ a i * u + b i)).card : ℝ) ≤ 2 * M / (d : ℝ) + E) :
    ∃ u ∈ S, Squarefree (∏ i ∈ I, (a i * u + b i)) ∧
      (∑ i ∈ I, (a i * u + b i).divisors.card) ≤ 2 ^ 24 * I.card ^ 2 ∧
      ∀ i ∈ I, 1 ≤ (a i * u + b i).primeFactors.card ∧
        (a i * u + b i).primeFactors.card ≤ 24 + 2 * Nat.clog 2 I.card := by
  let F := fun i u => a i * u + b i
  let B := fun i => S.filter (fun u => ¬Squarefree (F i u))
  have hcard : ∀ i ∈ I, ((B i).card : ℝ) ≤ (X : ℝ) / z + D := by
    intro i hi
    exact square_exceptions hint hz hzD (hprim i hi)
      (fun u hu => hlarge u hu i hi) (hsqrt i hi) (hrough i hi)
  obtain ⟨G, hgs, hG, hgood⟩ := retain_good_arguments I S B hS hloss
    (fun _ _ => filter_subset _ _) hcard
  have hsq : ∀ u ∈ G, Squarefree (∏ i ∈ I, F i u) := by
    intro u hu
    apply squarefree_affine_product I (fun i => F i u)
      (fun i => (a i : ℤ)) (fun i => (b i : ℤ)) (u := (u : ℤ)) (z := z)
    · intro i _
      simp [F]
    · exact hdet
    · exact fun i hi => hrough i hi u (hgs hu)
    · intro i hi
      by_contra hs
      exact hgood u hu i hi (mem_filter.mpr ⟨hgs hu, hs⟩)
  have harm : (∑ d ∈ candidates z D, 1 / (d : ℝ)) ≤
      200 * 4096 * (I.card : ℝ) := by
    refine (candidate_reciprocals (z := z) hDX).trans ?_
    rw [eulerBound_interval (hzD.trans hDX)]
    exact hEuler
  have hcand : (candidates z D).card ≤ D := by
    refine (card_le_card (filter_subset _ (Icc 1 D))).trans ?_
    rw [Nat.card_Icc]
    omega
  have he : ((candidates z D).card : ℝ) * E ≤ M * I.card :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcand) hE).trans herror
  obtain ⟨u, hu, hresult⟩ :=
    simultaneous_from_progressions I S G F hgs hM hG hlarge hsq hsqrt hrough harm he hprog
  exact ⟨u, hgs hu, hresult⟩

end A085044.Sieve

namespace A085044.Sieve
open Finset Real

/-- The truncated harmonic sum is included in the Euler product. -/
theorem log_lower (X : ℕ) : Real.log ((X + 1 : ℕ) : ℝ) ≤ eulerBound X := by
  have hC : candidates 0 X = Icc 1 X := by
    apply filter_true_of_mem
    intro d _ p hp
    exact (Nat.mem_primeFactors.mp hp).1.pos
  have h := candidate_reciprocals (z := 0) (D := X) (X := X) le_rfl
  rw [hC] at h
  refine (log_add_one_le_harmonic X).trans ?_
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    one_div, eulerBound] using h

def primesTo (X : ℕ) : Finset ℕ := (Ioc 0 X).filter Nat.Prime

theorem weighted_factors {n X : ℕ} (hn : n ≠ 0)
    (hsub : n.primeFactors ⊆ primesTo X) :
    ∑ p ∈ primesTo X, Real.log p * n.factorization p = Real.log n := by
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  have hnon : ∀ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p ≠ 0 := by
    intro p hp
    apply pow_ne_zero
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
  rw [← hprod, Real.log_prod hnon]
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro p _
    rw [Real.log_pow, mul_comm]
  · intro p hp hnot
    have hnd : ¬p ∣ n := fun hd => hnot
      (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2, hd, hn⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hnd]

/-- Legendre's formula gives a convenient elementary bound. -/
theorem factorial_weight {X : ℕ} (hX : 0 < X) :
    (∑ p ∈ primesTo X, Real.log p / ((p : ℝ) - 1)) ≤ 4 * Real.log X := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hs : X.factorial.primeFactors ⊆ primesTo X.factorial := by
    intro p hp
    obtain ⟨hpr, hdv, hn⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdv⟩, hpr⟩
  have hs' : primesTo X ⊆ primesTo X.factorial := by
    intro p hp
    obtain ⟨hi, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos, (mem_Ioc.mp hi).2.trans
      (Nat.le_of_dvd (Nat.factorial_pos X) (Nat.dvd_factorial hX le_rfl))⟩, hpr⟩
  apply le_of_mul_le_mul_right _ hx
  calc
    _ ≤ 4 * ∑ p ∈ primesTo X, Real.log p * X.factorial.factorization p := by
      rw [sum_mul, mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hi, hpr⟩ := mem_filter.mp hp
      have hdiv := Nat.div_add_mod X p
      have hm := Nat.mod_lt X hpr.pos
      have hpos := Nat.div_pos (mem_Ioc.mp hi).2 hpr.pos
      have hp2 := hpr.two_le
      have hl : X / p ≤ X.factorial.factorization p := by
        rw [Nat.factorization_factorial hpr (Nat.lt_succ_self (Nat.log p X))]
        have h1 : 1 ∈ Ico 1 (Nat.log p X + 1) := mem_Ico.mpr
          ⟨le_rfl, Nat.succ_lt_succ (Nat.log_pos hpr.one_lt (mem_Ioc.mp hi).2)⟩
        simpa only [pow_one] using
          single_le_sum (f := fun i => X / p ^ i) (fun _ _ => Nat.zero_le _) h1
      have hb : X ≤ 4 * X.factorial.factorization p * (p-1) := by
        have hf : X ≤ 2 * p * (X/p) := by nlinarith
        have hx1 := Nat.mul_le_mul_right (X / p) (show 2 * p ≤ 4 * (p-1) by omega)
        have hx2 := Nat.mul_le_mul_left (p-1) hl
        nlinarith only [hx1, hx2, hf]
      have hc : (X : ℝ) ≤ 4 * X.factorial.factorization p * ((p : ℝ)-1) := by
        have hpc : ((p-1 : ℕ) : ℝ) = p - 1 := Nat.cast_sub (by omega) |>.trans (by simp)
        rw [← hpc]
        exact_mod_cast hb
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (sub_pos.mpr hp1)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hc (Real.log_nonneg hp1.le)]
    _ ≤ 4 * ∑ p ∈ primesTo X.factorial, Real.log p * X.factorial.factorization p := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum_of_subset_of_nonneg hs'
      intro p hp _
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le))
        (Nat.cast_nonneg _)
    _ = 4 * Real.log X.factorial := by rw [weighted_factors (Nat.factorial_ne_zero X) hs]
    _ ≤ 4 * Real.log ((X : ℝ)^X) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos X)
        (by exact_mod_cast Nat.factorial_le_pow X)
    _ = _ := by rw [Real.log_pow]; ring

/-- Remove one factor p. The image of all the multiples lies in the
same finite set, and each exponent falls by exactly one. -/
theorem valuation_mean {p : ℕ} (hp : p.Prime) (A : Finset ℕ)
    (hpos : ∀ n ∈ A, n ≠ 0)
    (hclosed : ∀ n ∈ A, p ∣ n → n / p ∈ A) :
    ((p : ℝ) - 1) * (∑ n ∈ A, (n.factorization p : ℝ) / n) ≤
      ∑ n ∈ A, 1 / (n : ℝ) := by
  let B := A.filter (fun n => p ∣ n)
  let g := fun n : ℕ => n / p
  have hb (n) (hn : n ∈ B) : p * g n = n := Nat.mul_div_cancel' (mem_filter.mp hn).2
  have hinj : Set.InjOn g ↑B := by
    intro n hn m hm h
    rw [← hb n hn, h, hb m hm]
  have hsub : B.image g ⊆ A := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact hclosed n (mem_filter.mp hn).1 (mem_filter.mp hn).2
  have he : (∑ n ∈ B, (n.factorization p : ℝ) / n) =
      ∑ n ∈ A, (n.factorization p : ℝ) / n := by
    apply sum_filter_of_ne
    intro n _ hne
    by_contra h
    simp [Nat.factorization_eq_zero_of_not_dvd h] at hne
  rw [sub_mul, one_mul, sub_le_iff_le_add]
  calc
    _ = (p : ℝ) * ∑ n ∈ B, (n.factorization p : ℝ) / n := by rw [he]
    _ = ∑ m ∈ B.image g, (1 / (m : ℝ) + (m.factorization p : ℝ) / m) := by
      rw [mul_sum, sum_image hinj]
      apply sum_congr rfl
      intro n hn
      have hm := hpos (g n) (hsub (mem_image_of_mem _ hn))
      have hv : n.factorization p = 1 + (g n).factorization p := by
        have ht := Nat.factorization_mul hp.ne_zero hm
        rw [hb n hn] at ht
        rw [ht, Finsupp.add_apply, hp.factorization_self]
      have hn' : (n : ℝ) = (p : ℝ) * g n := by exact_mod_cast (hb n hn).symm
      rw [hv, hn', Nat.cast_add, Nat.cast_one]
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hm' : (g n : ℝ) ≠ 0 := by exact_mod_cast hm
      field_simp
    _ ≤ _ := by
      rw [← sum_add_distrib]
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro m _ _
      positivity

/-- On a divisor-closed collection of X-smooth numbers, the mean log
with reciprocal weights is at most 4 log X. -/
theorem smooth_log_mean {X : ℕ} (hX : 0 < X) (A : Finset ℕ)
    (hpos : ∀ n ∈ A, n ≠ 0)
    (hs : ∀ n ∈ A, n.primeFactors ⊆ primesTo X)
    (hclosed : ∀ n ∈ A, ∀ m, m ∣ n → m ∈ A) :
    (∑ n ∈ A, Real.log n / n) ≤ 4 * Real.log X * ∑ n ∈ A, 1 / (n : ℝ) := by
  calc
    _ = ∑ n ∈ A, ∑ p ∈ primesTo X,
        Real.log p * ((n.factorization p : ℝ) / n) := by
      apply sum_congr rfl
      intro n hn
      rw [← weighted_factors (hpos n hn) (hs n hn), sum_div]
      simp only [mul_div_assoc]
    _ = ∑ p ∈ primesTo X, Real.log p * ∑ n ∈ A, (n.factorization p : ℝ) / n := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ (∑ p ∈ primesTo X, Real.log p / ((p : ℝ) - 1)) * ∑ n ∈ A, 1 / (n : ℝ) := by
      rw [sum_mul]
      apply sum_le_sum
      intro p hp
      have hpr := (mem_filter.mp hp).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
      have hb := valuation_mean hpr A hpos (fun n hn hd =>
        hclosed n hn _ (Nat.div_dvd_of_dvd hd))
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sub_pos.mpr hp1)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hb (Real.log_nonneg hp1.le)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (factorial_weight hX) (by positivity)

/-- At least half the weight is carried by integers up to X^8, so
the ordinary harmonic sum controls the full smooth sum. -/
theorem smooth_bound {X : ℕ} (hX : 2 ≤ X) (A : Finset ℕ)
    (hpos : ∀ n ∈ A, n ≠ 0)
    (hs : ∀ n ∈ A, n.primeFactors ⊆ primesTo X)
    (hclosed : ∀ n ∈ A, ∀ m, m ∣ n → m ∈ A) :
    (∑ n ∈ A, 1 / (n : ℝ)) ≤ 20 * Real.log X := by
  have h2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog : (1 : ℝ) / 2 ≤ Real.log X := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) h2)
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  let B := A.filter (fun n => X^8 < n)
  let C := A.filter (fun n => ¬X^8 < n)
  have htail : 2 * (∑ n ∈ B, 1 / (n : ℝ)) ≤ ∑ n ∈ A, 1 / (n : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * Real.log X by linarith)
    refine le_trans ?_ (smooth_log_mean (by omega) A hpos hs hclosed)
    rw [← mul_assoc, mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show B ⊆ A from filter_subset _ _) ?_)
    · apply sum_le_sum
      intro n hn
      have hn' : (X : ℝ)^8 ≤ n := by exact_mod_cast (mem_filter.mp hn).2.le
      have h := Real.log_le_log (by positivity) hn'
      rw [Real.log_pow] at h
      rw [← mul_div_assoc, mul_one]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      norm_num at h
      linarith
    · intro n hn _
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (hpos n hn)
      exact div_nonneg (Real.log_nonneg hn') (Nat.cast_nonneg _)
  have hsub : C ⊆ Icc 1 (X^8) := by
    intro n hn
    obtain ⟨ha, hb⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hpos n ha), le_of_not_gt hb⟩
  have hhead : (∑ n ∈ C, 1 / (n : ℝ)) ≤ 10 * Real.log X := by
    calc
      _ ≤ ∑ n ∈ Icc 1 (X^8), 1 / (n : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (harmonic (X^8) : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      _ ≤ 1 + Real.log ((X^8 : ℕ) : ℝ) := harmonic_le_one_add_log _
      _ ≤ _ := by
        rw [Nat.cast_pow, Real.log_pow]
        norm_num
        linarith
  have he : (∑ n ∈ B, 1 / (n : ℝ)) + (∑ n ∈ C, 1 / (n : ℝ)) =
      ∑ n ∈ A, 1 / (n : ℝ) :=
    sum_filter_add_sum_filter_not A (fun n => X^8 < n) _
  linarith

/-- Elementary finite Euler product estimate, obtained by applying
the uniform smooth bound to the divisor closure of each finite subsum. -/
theorem log_upper {X : ℕ} (hX : 2 ≤ X) : eulerBound X ≤ 20 * Real.log X := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro x y; simp [mul_comm] }
  have hnorm : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hsum :=
    (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := f) hnorm (Ioc 0 X)).2
  have he : eulerBound X = ∑' n : Nat.factoredNumbers (Ioc 0 X), f n.val := by
    rw [hsum.tsum_eq]
    simp only [eulerBound, one_div]
    rfl
  rw [he]
  apply hsum.summable.tsum_le_of_sum_le
  intro s
  let T := s.image Subtype.val
  let A := T.biUnion Nat.divisors
  have hT (n : ℕ) (hn : n ∈ T) : n ∈ Nat.factoredNumbers (Ioc 0 X) := by
    obtain ⟨n, _, rfl⟩ := mem_image.mp hn
    exact n.property
  have hsub : T ⊆ A := by
    intro n hn
    exact mem_biUnion.mpr ⟨n, hn, Nat.mem_divisors.mpr
      ⟨dvd_refl n, (Nat.mem_factoredNumbers.mp (hT n hn)).1⟩⟩
  have ha (m : ℕ) (hm : m ∈ A) : m ∈ Nat.factoredNumbers (Ioc 0 X) := by
    obtain ⟨n, hn, hd⟩ := mem_biUnion.mp hm
    exact Nat.mem_factoredNumbers_of_dvd (hT n hn) (Nat.mem_divisors.mp hd).1
  have hpos (m : ℕ) (hm : m ∈ A) : m ≠ 0 := (Nat.mem_factoredNumbers.mp (ha m hm)).1
  have hs : ∀ n ∈ A, n.primeFactors ⊆ primesTo X := by
    intro n hn p hp
    obtain ⟨hpr, hd, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
    exact mem_filter.mpr
      ⟨(Nat.mem_factoredNumbers_iff_forall_le.mp (ha n hn)).2 p hle hpr hd, hpr⟩
  have hclosed : ∀ n ∈ A, ∀ m, m ∣ n → m ∈ A := by
    intro n hn m hd
    obtain ⟨k, hk, hnk⟩ := mem_biUnion.mp hn
    obtain ⟨hd', hk0⟩ := Nat.mem_divisors.mp hnk
    exact mem_biUnion.mpr ⟨k, hk, Nat.mem_divisors.mpr ⟨hd.trans hd', hk0⟩⟩
  calc
    _ = ∑ n ∈ T, 1 / (n : ℝ) := by
      rw [sum_image Subtype.val_injective.injOn]
      simp only [one_div]
      rfl
    _ ≤ ∑ n ∈ A, 1 / (n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
    _ ≤ _ := smooth_bound hX A hpos hs hclosed

/-- The logarithmic quotient at general power-related cutoffs.
Includes both the sieve blocks (k = 2) and the full divisor sum. -/
theorem euler_ratio {X z k : ℕ} (hX : 2 ≤ X) (hcut : X ≤ (z+1)^k) :
    eulerBound X / eulerBound z ≤ 20 * (k : ℝ) := by
  have hx : 0 < X := by omega
  have hlog := Real.log_le_log (show (0 : ℝ) < X by exact_mod_cast hx)
    (show (X : ℝ) ≤ ((z + 1 : ℕ) : ℝ)^k by exact_mod_cast hcut)
  rw [Real.log_pow] at hlog
  apply (div_le_iff₀ (eulerBound_pos z)).mpr
  calc
    _ ≤ 20 * Real.log X := log_upper hX
    _ ≤ 20 * ((k : ℝ) * eulerBound z) :=
      mul_le_mul_of_nonneg_left
        (hlog.trans (mul_le_mul_of_nonneg_left (log_lower z) (Nat.cast_nonneg k)))
        (by norm_num)
    _ = _ := by ring

theorem sieve_euler_ratio {X z h : ℕ} (hX : 2 ≤ X) (hcut : X ≤ (z+1)^(4096*h)) :
    eulerBound X / eulerBound z ≤ 200 * 4096 * (h : ℝ) := by
  have hle := euler_ratio hX hcut
  push_cast at hle
  linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]

/-- Prime reciprocal sum in any block ending at X with left cutoff
at least the integer square root of X. -/
theorem block_reciprocal {X z : ℕ} (hzX : z ≤ X) (hX : 2 ≤ X)
    (hcut : X ≤ (z+1)^2) :
    (∑ p ∈ Ioc z X with p.Prime, 1 / (p : ℝ)) ≤ 6 := by
  let A := (Ioc z X).filter Nat.Prime
  let F := fun p : ℕ => (1 - 1 / (p : ℝ))⁻¹
  have hpos : ∀ p ∈ A, 0 < F p := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    exact inv_pos.mpr (sub_pos.mpr (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1))
  have he : (∏ p ∈ A, F p) ≤ (2 : ℝ)^6 := by
    rw [show (∏ p ∈ A, F p) = eulerBound X / eulerBound z from eulerBound_interval hzX]
    exact (euler_ratio hX hcut).trans (by norm_num)
  calc
    _ ≤ ∑ p ∈ A, Real.log (F p) := by
      apply sum_le_sum
      intro p hp
      have h := Real.one_sub_inv_le_log_of_pos (hpos p hp)
      simpa only [F, inv_inv, sub_sub_cancel] using h
    _ = Real.log (∏ p ∈ A, F p) :=
      (Real.log_prod (fun p hp => (hpos p hp).ne')).symm
    _ ≤ Real.log ((2 : ℝ)^6) := Real.log_le_log (prod_pos hpos) he
    _ ≤ _ := by
      rw [Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- Bernoulli's inequality gives the pointwise density comparison. -/
theorem density_factor {p r h : ℕ} (hp : p.Prime)
    (hr : r ≤ h) (hpr : 2*r ≤ p) :
    (1 - 1 / (p : ℝ))^(2*h) ≤ 1 - (r : ℝ)/p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hx : 0 ≤ 1 / (p : ℝ) := by positivity
  have hb : 0 ≤ 1 - 1 / (p : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hc : 1 - 1 / (p : ℝ) ≤ (1 + 1 / (p : ℝ))⁻¹ := by
    rw [← one_div (1 + _), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 / (p : ℝ))]
  refine (pow_le_pow_left₀ hb hc (2*h)).trans ?_
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  have hrl : 2 * (r : ℝ) ≤ p := by exact_mod_cast hpr
  have hrr : (r : ℝ) ≤ h := by exact_mod_cast hr
  have hh := one_add_mul_le_pow (show -2 ≤ 1 / (p : ℝ) by linarith) (2*h)
  push_cast at hh
  have hnon : 0 ≤ 1 - (r : ℝ)/p :=
    sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  calc
    _ ≤ (1 - (r : ℝ)/p) * (1 + 2 * (r : ℝ) * (1 / (p : ℝ))) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hrl (Nat.cast_nonneg r)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((show 1 + 2*(r : ℝ)*(1 / (p : ℝ)) ≤ 1 + 2*(h : ℝ)*(1 / (p : ℝ)) by
        nlinarith only [mul_le_mul_of_nonneg_right hrr hx]).trans hh) hnon

/-- The uniform density lower bound for the simultaneous sieve. -/
theorem density_lower {z h : ℕ} (ρ : ℕ → ℕ)
    (hr : ∀ p ∈ primesTo z, ρ p ≤ h)
    (hsmall : ∀ p ∈ primesTo z, p ≤ 2*h → ρ p = 0) :
    1 / (eulerBound z)^(2*h) ≤
      ∏ p ∈ primesTo z, (1 - (ρ p : ℝ) / (p : ℝ)) := by
  unfold eulerBound
  rw [prod_inv_distrib, inv_pow, one_div, inv_inv, ← prod_pow]
  apply prod_le_prod₀
  · intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    apply pow_nonneg
    rw [one_div]
    exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hp1).le
  · intro p hp
    apply density_factor (mem_filter.mp hp).2 (hr p hp)
    by_cases hs : p ≤ 2*h
    · rw [hsmall p hp hs]
      omega
    · have := hr p hp
      omega

/-- Finite conclusion with the Euler product condition discharged by
the power relation between the sieve threshold and the interval length. -/
theorem final_sieve_with_cutoffs {ι : Type*} (I : Finset ι) (a b : ι → ℕ)
    (S : Finset ℕ) {X z D : ℕ} {M E : ℝ}
    (hint : S ⊆ Ioc X (2 * X))
    (hz : 0 < z) (hzD : z ≤ D) (hDX : D ≤ X)
    (hprim : ∀ i ∈ I, (a i).Coprime (b i))
    (hdet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      0 < ((a i : ℤ) * b j - (a j : ℤ) * b i).natAbs ∧
      ((a i : ℤ) * b j - (a j : ℤ) * b i).natAbs ≤ z)
    (hlarge : ∀ u ∈ S, ∀ i ∈ I, 1 < a i * u + b i)
    (hsqrt : ∀ i ∈ I, ∀ u ∈ S, Nat.sqrt (a i * u + b i) ≤ D)
    (hrough : ∀ i ∈ I, ∀ u ∈ S, ∀ p ∈ (a i * u + b i).primeFactors, z < p)
    (hM : 0 < M) (hS : M ≤ 2 * (S.card : ℝ))
    (hloss : 6 * (I.card : ℝ) * ((X : ℝ) / z + D) ≤ M)
    (hX : 2 ≤ X) (hcut : X ≤ (z+1)^(4096*I.card))
    (hE : 0 ≤ E) (herror : (D : ℝ) * E ≤ M * I.card)
    (hprog : ∀ i ∈ I, ∀ d ∈ candidates z D,
      ((S.filter (fun u => d ∣ a i * u + b i)).card : ℝ) ≤ 2 * M / (d : ℝ) + E) :
    ∃ u ∈ S, Squarefree (∏ i ∈ I, (a i * u + b i)) ∧
      (∑ i ∈ I, (a i * u + b i).divisors.card) ≤ 2 ^ 24 * I.card ^ 2 ∧
      ∀ i ∈ I, 1 ≤ (a i * u + b i).primeFactors.card ∧
        (a i * u + b i).primeFactors.card ≤ 24 + 2 * Nat.clog 2 I.card := by
  exact final_sieve_step I a b S hint hz hzD hDX hprim hdet hlarge hsqrt hrough
    hM hS hloss (sieve_euler_ratio hX hcut) hE herror hprog

end A085044.Sieve

namespace Pipeline
open Finset A085044Sieve A085044.Sieve
noncomputable section
variable {V : Type} [Fintype V]

def combine (a b : V → ℕ) (u : ℕ) := ∏ i : V, (a i * u + b i)

def estimate (s : Finset ℕ) (bins : ℕ → Finset ℕ) (w : Finset ℕ)
    (F : ℕ → ℕ) (N : ℕ) (x : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ r : ℕ, Squarefree r → r < N → r.primeFactors ⊆ s.biUnion bins →
    |((w.filter fun u => r ∣ F u).card : ℝ) - C*(∏ p ∈ r.primeFactors, x p)| ≤ r

structure Window (a b : V → ℕ) (B : ℕ) where
  X : ℕ
  z : ℕ
  D : ℕ
  N : ℕ
  T : ℝ
  A : ℝ
  s : Finset ℕ
  bins : ℕ → Finset ℕ
  x : ℕ → ℝ
  w : Finset ℕ
  hb : B ≤ X
  hint : w ⊆ Ioc X (2*X)
  hz : 0 < z
  hzD : z ≤ D
  hDX : D ≤ X
  hd : Set.PairwiseDisjoint (↑s) bins
  hp : ∀ j ∈ s, ∀ p ∈ bins j, Nat.Prime p
  cover : ∀ p : ℕ, p.Prime → p ≤ z → p ∈ s.biUnion bins ∨
    ∀ u ∈ w, ¬p ∣ combine a b u
  hT : 0 ≤ T
  hN : Real.exp (T/8) < N
  hy : ∀ j ∈ s, ∀ p ∈ bins j, (p:ℝ) ≤
    Real.exp (((1:ℝ)/2)^j * (T/(4096*Fintype.card V)))
  hA : 0 ≤ A
  hx : ∀ j ∈ s, ∀ p ∈ bins j, 0 ≤ x p ∧ x p ≤ 1/2
  hm : ∀ j ∈ s, (∑ p ∈ bins j, x p) ≤ 6 * Fintype.card V
  hdets : ∀ i j : V, i ≠ j →
    ((a i : ℤ) * b j - (a j : ℤ) * b i).natAbs ≤ z
  hl : ∀ i : V, ∀ u ∈ w, 1 < a i*u+b i
  hs : ∀ i : V, ∀ u ∈ w, Nat.sqrt (a i*u+b i) ≤ D
  positive : 0 < A * survival s bins x
  small : (1+2*(s.card:ℝ))*(N:ℝ)^2 ≤ (A*survival s bins x)/4
  loss : 6 * (Fintype.card V : ℝ) * ((X : ℝ) / z + D) ≤ A * survival s bins x
  hX : 2 ≤ X
  hcut : X ≤ (z+1)^(4096*Fintype.card V)
  error : (D : ℝ) * (N:ℝ)^2 ≤ A * survival s bins x * Fintype.card V
  full : estimate s bins w (combine a b) N x A
  shifted : ∀ i : V, ∀ d ∈ candidates z D, (∃ u ∈ w, d ∣ a i * u + b i) →
    estimate s bins (w.filter fun u => d ∣ a i * u + b i) (combine a b) N x (A / d)

variable {a b : V → ℕ} {B : ℕ}

def sift (P : Window a b B) := sifted P.s P.bins P.w (combine a b)

theorem sample [Nonempty V] (P : Window a b B) :
    P.A * survival P.s P.bins P.x ≤ 2*((sift P).card : ℝ) := by
  have l := (dyadic_sieve P.hd P.hp (Fintype.card V) P.N Fintype.card_pos
    P.T P.hT P.hN P.hy P.w (combine a b) P.A P.x P.hA P.hx P.hm P.full).1
  unfold sift
  linarith only [P.small,l]

theorem upper [Nonempty V] (P : Window a b B) (i : V)
    (d : ℕ) (hd : d ∈ candidates P.z P.D) :
    (((sift P).filter (fun u => d ∣ a i*u+b i)).card : ℝ) ≤
    2*(P.A * survival P.s P.bins P.x)/(d:ℝ) + (P.N:ℝ)^2 := by
  by_cases em : ∃ u ∈ P.w, d ∣ a i*u+b i
  · have hg := (dyadic_sieve P.hd P.hp (Fintype.card V) P.N Fintype.card_pos
      P.T P.hT P.hN P.hy (P.w.filter fun u => d ∣ a i*u+b i)
      (combine a b) (P.A/d) P.x (div_nonneg P.hA (Nat.cast_nonneg d)) P.hx P.hm
      (P.shifted i d hd em)).2
    have eq : (sift P).filter (fun u => d ∣ a i*u+b i) =
        sifted P.s P.bins (P.w.filter fun u => d ∣ a i*u+b i) (combine a b) := by
      ext u
      simp only [sift,sifted,mem_filter]
      tauto
    rw [eq]
    refine hg.trans_eq ?_
    ring
  · have eq : (sift P).filter (fun u => d ∣ a i*u+b i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hv,h⟩ := mem_filter.mp hu
      exact em ⟨u,(mem_filter.mp hv).1,h⟩
    rw [eq,card_empty,Nat.cast_zero]
    exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) P.positive.le)
      (Nat.cast_nonneg d)) (sq_nonneg _)

theorem rough (P : Window a b B) (i : V) (u : ℕ) (hu : u ∈ sift P)
    (p : ℕ) (hp : p ∈ (a i*u+b i).primeFactors) : P.z < p := by
  have hw := mem_filter.mp hu
  have ht := Nat.mem_primeFactors.mp hp
  have dv : p ∣ combine a b u :=
    ht.2.1.trans (dvd_prod_of_mem (fun j => a j*u+b j) (mem_univ i))
  by_contra! h
  rcases P.cover p ht.1 h with hin | ho
  · obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hin
    exact hw.2 j hj p hp dv
  · exact ho u hw.1 dv

theorem find [Nonempty V] (P : Window a b B)
    (cop : ∀ i, (a i).Coprime (b i))
    (diff : ∀ i j : V, i ≠ j → b i*a j ≠ b j*a i) :
    ∃ u : ℕ, B < u ∧ Squarefree (combine a b u) ∧
      ∀ i : V, 1 ≤ (a i * u + b i).primeFactors.card ∧
        (a i * u + b i).primeFactors.card ≤ 24 + 2 * Nat.clog 2 (Fintype.card V) := by
  have hw : sift P ⊆ P.w := filter_subset _ _
  have hpos (i j : V) (hij : i ≠ j) :
      0 < ((a i : ℤ) * b j - (a j : ℤ) * b i).natAbs := by
    apply Int.natAbs_pos.mpr
    apply sub_ne_zero.mpr
    rw [mul_comm (a i:ℤ),mul_comm (a j:ℤ)]
    exact_mod_cast (diff i j hij).symm
  obtain ⟨u,hu,hsq,_,h⟩ := final_sieve_with_cutoffs univ a b (sift P) (hw.trans P.hint)
    P.hz P.hzD P.hDX (fun i _ => cop i)
    (fun i _ j _ hij => ⟨hpos i j hij,P.hdets i j hij⟩)
    (fun u hu i _ => P.hl i u (hw hu)) (fun i _ u hu => P.hs i u (hw hu))
    (fun i _ => rough P i) P.positive (sample P)
    (by rw [card_univ];exact P.loss) P.hX (by rw [card_univ];exact P.hcut)
    (sq_nonneg (P.N:ℝ)) (by rw [card_univ];exact P.error) (fun i _ => upper P i)
  refine ⟨u, P.hb.trans_lt (mem_Ioc.mp (P.hint (hw hu))).1,hsq,fun i => ?_⟩
  simpa only [card_univ] using h i (mem_univ i)

end
end Pipeline
