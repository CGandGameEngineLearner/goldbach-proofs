import Conjectures.Bsd.ClosureShaAvCoarseV1

/-!
World absolute value, ultrametric, sup-norm, and Slack majorant helpers
for Conjectures.Bsd.ShaAvCoarseShiftLaw.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/RankCircuits/Mist/Absolute.lean
  OAI/NumberTheory/RankCircuits/EC/World.lean
  OAI/NumberTheory/ShaAV/Metric/Sup.lean
  OAI/NumberTheory/ShaAV/Metric/Slack.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseShiftLaw

open Conjectures.Bsd.ShaAvCoarseV1 Filter

/-! ## World absolute value helpers -/

namespace W

lemma v_inf (g : ℂ ≃+* ℂ) (x : ℂ) : (World.inf g).v x = ‖g x‖ := rfl

lemma v_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (x : ℂ) : (World.fin e).v x = ‖e x‖ := rfl

instance instUltraFin {p : Nat.Primes} (e : ℂ ≃+* Cp p) : Ultra (World.fin e).v :=
  ⟨fun x y => by
    letI : Fact p.val.Prime := ⟨p.property⟩
    simp only [v_fin, map_add]
    exact PadicComplex.isNonarchimedean (p := p.val) (e x) (e y)⟩

lemma ultra_nat {K : Type*} [Field K] (v : AbsoluteValue K ℝ) [Ultra v] (n : ℕ) :
    v (n : K) ≤ 1 :=
  Ultra.na.apply_natCast_le_one (by simp) (map_one _)

lemma ultra_int {K : Type*} [Field K] (v : AbsoluteValue K ℝ) [Ultra v] (n : ℤ) :
    v (n : K) ≤ 1 :=
  Ultra.na.apply_intCast_le_one (by simp) (map_one _) v.map_neg

lemma inf_nat (g : ℂ ≃+* ℂ) (n : ℕ) : (World.inf g).v (n : ℂ) = n := by
  rw [v_inf]; simp

lemma inf_int (g : ℂ ≃+* ℂ) (n : ℤ) : (World.inf g).v (n : ℂ) = |(n : ℝ)| := by
  rw [v_inf]; simp

lemma not_ultra (g : ℂ ≃+* ℂ) : ¬ Ultra (World.inf g).v := by
  intro h
  have h2 : (World.inf g).v ((2 : ℕ) : ℂ) ≤ 1 := ultra_nat (World.inf g).v 2
  rw [inf_nat] at h2
  norm_num at h2

lemma v_rat_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (q : ℚ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    (World.fin e).v (q : ℂ) = ‖(q : ℚ_[p.val])‖ := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  rw [v_fin, map_ratCast, ← PadicComplex.norm_extends']
  congr 1
  exact (map_ratCast (algebraMap ℚ_[p.val] (Cp p)) _).symm

lemma v_int_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (n : ℤ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    (World.fin e).v (n : ℂ) = ‖(n : ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n

lemma v_nat_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (n : ℕ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    (World.fin e).v (n : ℂ) = ‖(n : ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n

lemma v_int_unit {p : Nat.Primes} (e : ℂ ≃+* Cp p) (n : ℤ) :
    (World.fin e).v (n : ℂ) = 1 ↔ ¬ (p.val : ℤ) ∣ n := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hle : (World.fin e).v (n : ℂ) ≤ 1 := ultra_int _ n
  have hlt : (World.fin e).v (n : ℂ) < 1 ↔ (p.val : ℤ) ∣ n := by
    rw [v_int_fin, Padic.norm_intCast_lt_one_iff]
  constructor
  · intro he hd
    exact (hlt.mpr hd).ne he
  · intro hnd
    exact le_antisymm hle (not_lt.mp (fun h => hnd (hlt.mp h)))

lemma v_nat_unit {p : Nat.Primes} (e : ℂ ≃+* Cp p) (n : ℕ) :
    (World.fin e).v (n : ℂ) = 1 ↔ ¬ p.val ∣ n := by
  exact_mod_cast v_int_unit e n

lemma v_int_both (w : World) (n : ℤ) (h : n ≠ 0) :
    1 ≤ |(n : ℝ)| ∧ |(n : ℝ)|⁻¹ ≤ w.v (n : ℂ) ∧ w.v (n : ℂ) ≤ |(n : ℝ)| := by
  have one : 1 ≤ |(n : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |n| by have := abs_pos.mpr h; omega)
  cases w with
  | inf g =>
    rw [inf_int]
    refine ⟨one, ?_, le_rfl⟩
    exact (inv_le_one_of_one_le₀ one).trans one
  | @fin p e =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    refine ⟨one, ?_, (ultra_int _ n).trans one⟩
    let k := padicValInt p.val n
    rw [v_int_fin, Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr h),
      Padic.valuation_intCast, zpow_neg, zpow_natCast]
    have pp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    apply inv_anti₀ (pow_pos pp k)
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr h)
      ((dvd_abs _ _).mpr (show (p.val : ℤ) ^ k ∣ n from padicValInt_dvd _))

lemma v_nat_both (w : World) (n : ℕ) (h : n ≠ 0) :
    1 ≤ (n : ℝ) ∧ (n : ℝ)⁻¹ ≤ w.v (n : ℂ) ∧ w.v (n : ℂ) ≤ n := by
  simpa using v_int_both w n (by exact_mod_cast h)

lemma loss_inf (g : ℂ ≃+* ℂ) (r : ℝ) : (World.inf g).loss r = r := rfl

lemma loss_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (r : ℝ) : (World.fin e).loss r = 1 := rfl

lemma loss_ultra (w : World) [Ultra w.v] (r : ℝ) : w.loss r = 1 := by
  cases w with
  | inf g => exact (not_ultra g inferInstance).elim
  | fin _ => rfl

lemma loss_cases (w : World) (r : ℝ) :
    (w.loss r = r ∧ ¬ Ultra w.v) ∨ (w.loss r = 1 ∧ Ultra w.v) := by
  cases w with
  | inf g => exact .inl ⟨rfl, not_ultra g⟩
  | fin e => exact .inr ⟨rfl, inferInstance⟩

lemma loss_nonneg (w : World) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ w.loss r := by
  cases w <;> simp [World.loss, hr]

lemma loss_pos (w : World) {r : ℝ} (hr : 0 < r) : 0 < w.loss r := by
  cases w <;> simp [World.loss, hr]

lemma v_add (w : World) (x y : ℂ) : w.v (x + y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  cases w with
  | inf g =>
    rw [loss_inf]
    have h1 := (World.inf g).v.add_le x y
    linarith [le_max_left ((World.inf g).v x) ((World.inf g).v y),
              le_max_right ((World.inf g).v x) ((World.inf g).v y)]
  | fin e =>
    rw [loss_fin, one_mul]
    exact Ultra.na x y

lemma v_sub (w : World) (x y : ℂ) : w.v (x - y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  simpa [sub_eq_add_neg] using v_add w x (-y)

lemma v_sum (w : World) {ι : Type*} (s : Finset ι) (f : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, w.v (f i) ≤ r) :
    w.v (∑ i ∈ s, f i) ≤ w.loss s.card * r := by
  cases w with
  | inf g =>
    simp only [v_inf, map_sum, loss_inf] at *
    exact (norm_sum_le_of_le s (n := fun _ => r) h).trans (by simp)
  | fin e =>
    simp only [loss_fin, one_mul]
    rcases s.eq_empty_or_nonempty with rfl | sn
    · simpa
    exact (Ultra.na.apply_sum_le_sup sn).trans (Finset.sup'_le _ _ h)

/-! ## Sup norm helpers -/

lemma sup_of_isEmpty (w : World) {ι : Type*} [IsEmpty ι] (x : ι → ℂ) : w.sup x = 0 := by
  simp [World.sup]

lemma sup_le_of_nonempty (w : World) {ι : Type*} [Nonempty ι] {x : ι → ℂ} {r : ℝ}
    (h : ∀ i, w.v (x i) ≤ r) : w.sup x ≤ r := ciSup_le h

lemma sup_le (w : World) {ι : Type*} {x : ι → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, w.v (x i) ≤ r) : w.sup x ≤ r := by
  cases isEmpty_or_nonempty ι
  · simpa [sup_of_isEmpty] using hr
  · exact sup_le_of_nonempty w h

lemma sup_congr (w w' : World) {ι : Type*} {x y : ι → ℂ}
    (h : ∀ i, w.v (x i) = w'.v (y i)) : w.sup x = w'.sup y := by
  simp only [World.sup, h]

@[simp] lemma sup_neg (w : World) {ι : Type*} (x : ι → ℂ) : w.sup (-x) = w.sup x :=
  sup_congr w w (fun _ => w.v.map_neg _)

lemma sup_sub_comm (w : World) {ι : Type*} (x y : ι → ℂ) :
    w.sup (x - y) = w.sup (y - x) := by
  rw [← neg_sub y, sup_neg]

@[simp] lemma sup_zero (w : World) {ι : Type*} : w.sup (0 : ι → ℂ) = 0 := by
  cases isEmpty_or_nonempty ι
  · exact sup_of_isEmpty w _
  · simp [World.sup]

lemma exists_eq_sup (w : World) {ι : Type*} [Finite ι] [Nonempty ι] (x : ι → ℂ) :
    ∃ i, w.v (x i) = w.sup x :=
  exists_eq_ciSup_of_finite

lemma le_sup (w : World) {ι : Type*} [Finite ι] (x : ι → ℂ) (i : ι) :
    w.v (x i) ≤ w.sup x :=
  le_ciSup (Set.finite_range (fun i => w.v (x i))).bddAbove i

lemma sup_lt_of_nonempty (w : World) {ι : Type*} [Finite ι] [Nonempty ι]
    {x : ι → ℂ} {r : ℝ} (h : ∀ i, w.v (x i) < r) : w.sup x < r := by
  obtain ⟨i, hi⟩ := exists_eq_sup w x
  exact hi ▸ h i

lemma sup_lt (w : World) {ι : Type*} [Finite ι] {x : ι → ℂ} {r : ℝ}
    (hr : 0 < r) (h : ∀ i, w.v (x i) < r) : w.sup x < r := by
  cases isEmpty_or_nonempty ι
  · simpa [sup_of_isEmpty] using hr
  · exact sup_lt_of_nonempty w h

lemma sup_nonneg (w : World) {ι : Type*} [Finite ι] (x : ι → ℂ) : 0 ≤ w.sup x := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [sup_of_isEmpty]
  · exact (w.v.nonneg _).trans (le_sup w x h.some)

@[simp] lemma sup_eq_zero (w : World) {ι : Type*} [Finite ι] {x : ι → ℂ} :
    w.sup x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun i => ?_, by rintro rfl; exact sup_zero w⟩
  exact w.v.eq_zero.mp (le_antisymm ((le_sup w x i).trans h.le) (w.v.nonneg _))

lemma sup_pos (w : World) {ι : Type*} [Finite ι] {x : ι → ℂ} :
    0 < w.sup x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h => by intro hx; exact h.2 (by simp [hx]),
         fun hx => ⟨sup_nonneg w x, fun h => hx ((sup_eq_zero w).mp h.symm)⟩⟩

@[simp] lemma sup_smul (w : World) {ι : Type*} [Finite ι] (a : ℂ) (x : ι → ℂ) :
    w.sup (a • x) = w.v a * w.sup x := by
  cases isEmpty_or_nonempty ι
  · simp [sup_of_isEmpty]
  apply le_antisymm
  · refine sup_le_of_nonempty w fun i => ?_
    change w.v (a * x i) ≤ _
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left (le_sup w x i) (w.v.nonneg a)
  · obtain ⟨i, hi⟩ := exists_eq_sup w x
    rw [← hi, ← map_mul]
    exact le_sup w (a • x) i

lemma sup_add (w : World) {ι : Type*} [Finite ι] (x y : ι → ℂ) :
    w.sup (x + y) ≤ w.loss 2 * max (w.sup x) (w.sup y) := by
  have hm : 0 ≤ max (w.sup x) (w.sup y) := le_max_of_le_left (sup_nonneg w x)
  refine sup_le w (mul_nonneg (loss_nonneg w (by norm_num)) hm) fun i => ?_
  rw [Pi.add_apply]
  exact (v_add w _ _).trans (mul_le_mul_of_nonneg_left
    (max_le_max (le_sup w x i) (le_sup w y i)) (loss_nonneg w (by norm_num)))

lemma sup_sub (w : World) {ι : Type*} [Finite ι] (x y : ι → ℂ) :
    w.sup (x - y) ≤ w.loss 2 * max (w.sup x) (w.sup y) := by
  simpa only [sub_eq_add_neg, sup_neg] using sup_add w x (-y)

lemma sup_add_le (w : World) {ι : Type*} [Finite ι] (x y : ι → ℂ) :
    w.sup (x + y) ≤ w.sup x + w.sup y :=
  sup_le w (add_nonneg (sup_nonneg w _) (sup_nonneg w _)) fun i =>
    (w.v.add_le _ _).trans (add_le_add (le_sup w x i) (le_sup w y i))

lemma sup_sub_le (w : World) {ι : Type*} [Finite ι] (x y : ι → ℂ) :
    w.sup (x - y) ≤ w.sup x + w.sup y := by
  simpa only [sub_eq_add_neg, sup_neg] using sup_add_le w x (-y)

lemma sup_sum (w : World) {ι κ : Type*} [Finite ι] (s : Finset κ) (x : κ → ι → ℂ)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, w.sup (x i) ≤ r) :
    w.sup (∑ i ∈ s, x i) ≤ w.loss s.card * r := by
  refine sup_le w (mul_nonneg (loss_nonneg w (Nat.cast_nonneg _)) hr) fun i => ?_
  rw [Finset.sum_apply]
  exact v_sum w _ _ hr fun j hj => (le_sup w (x j) i).trans (h j hj)

lemma sup_add_ultra (w : World) [Ultra w.v] {ι : Type*} [Finite ι] (x y : ι → ℂ) :
    w.sup (x + y) ≤ max (w.sup x) (w.sup y) := by
  simpa only [loss_ultra, one_mul] using sup_add w x y

lemma sup_sub_ultra (w : World) [Ultra w.v] {ι : Type*} [Finite ι] (x y : ι → ℂ) :
    w.sup (x - y) ≤ max (w.sup x) (w.sup y) := by
  simpa only [loss_ultra, one_mul] using sup_sub w x y

lemma sup_eq_of_sub_lt (w : World) [Ultra w.v] {ι : Type*} [Finite ι]
    {x y : ι → ℂ} (h : w.sup (x - y) < w.sup y) :
    w.sup x = w.sup y := by
  apply le_antisymm
  · have h1 : w.sup x ≤ max (w.sup (x - y)) (w.sup y) := by
      simpa using sup_add_ultra w (x - y) y
    exact h1.trans (max_le h.le le_rfl)
  · have h2 : w.sup y ≤ max (w.sup (x - y)) (w.sup x) := by
      rw [sup_sub_comm]
      simpa using sup_add_ultra w (y - x) x
    rcases le_max_iff.mp h2 with h' | h'
    · linarith
    · exact h'

lemma wedge_comm (w : World) {ι : Type*} [Finite ι] (x y : ι → ℂ) :
    w.wedge x y = w.wedge y x := by
  apply sup_congr
  intro p
  rw [← w.v.map_neg]
  congr 1
  ring

end W

/-! ## Slack helpers and algebraic-number majorants -/

namespace Sl

lemma ext {c d : Slack} (h : ∀ w, c.toFun w = d.toFun w) : c = d := by
  cases c; cases d; congr; exact funext h

lemma one_le (c : Slack) (w : World) : 1 ≤ c.toFun w := c.one_le' w
lemma pos (c : Slack) (w : World) : 0 < c.toFun w := zero_lt_one.trans_le (one_le c w)
lemma nonneg (c : Slack) (w : World) : 0 ≤ c.toFun w := (pos c w).le
lemma wact (c : Slack) (w : World) (g : AutC) : c.toFun (ShaAvCoarseV1.wact w g) = c.toFun w :=
  c.wact' w g
lemma cofinite (c : Slack) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ e : ℂ ≃+* Cp p, c.toFun (.fin e) = 1 :=
  c.cofinite'

def map₂ (c d : Slack) (f : ℝ → ℝ → ℝ) (hf : f 1 1 = 1)
    (hle : ∀ w, 1 ≤ f (c.toFun w) (d.toFun w)) : Slack where
  toFun w := f (c.toFun w) (d.toFun w)
  one_le' := hle
  wact' w g := by rw [wact, wact]
  cofinite' := by
    filter_upwards [cofinite c, cofinite d] with p hc hd e
    rw [hc, hd, hf]

def one : Slack :=
  ⟨fun _ => 1, fun _ => le_rfl, fun _ _ => rfl, Eventually.of_forall fun _ _ => rfl⟩

def mul (c d : Slack) : Slack :=
  map₂ c d (· * ·) (one_mul _) fun w =>
    one_le_mul_of_one_le_of_one_le (one_le c w) (one_le d w)

def pow (c : Slack) (n : ℕ) : Slack :=
  map₂ c c (fun x _ => x ^ n) (one_pow _) fun w => one_le_pow₀ (one_le c w)

def sup (c d : Slack) : Slack :=
  map₂ c d max (max_self 1) fun w => le_max_of_le_left (one_le c w)

def arch (r : ℝ) : Slack where
  toFun w := max 1 (w.loss r)
  one_le' _ := le_max_left _ _
  wact' w g := by cases w <;> rfl
  cofinite' := Eventually.of_forall fun _ _ => max_self 1

lemma mul_apply (c d : Slack) (w : World) : (mul c d).toFun w = c.toFun w * d.toFun w := rfl
lemma pow_apply (c : Slack) (n : ℕ) (w : World) : (pow c n).toFun w = c.toFun w ^ n := rfl
lemma sup_apply (c d : Slack) (w : World) : (sup c d).toFun w = max (c.toFun w) (d.toFun w) := rfl
lemma arch_apply (r : ℝ) (w : World) : (arch r).toFun w = max 1 (w.loss r) := rfl
lemma loss_le_arch (w : World) (r : ℝ) : w.loss r ≤ (arch r).toFun w := le_max_right _ _
lemma one_le_arch (w : World) (r : ℝ) : 1 ≤ (arch r).toFun w := le_max_left _ _
lemma le_sup_left (c d : Slack) (w : World) : c.toFun w ≤ (sup c d).toFun w := le_max_left _ _
lemma le_sup_right (c d : Slack) (w : World) : d.toFun w ≤ (sup c d).toFun w := le_max_right _ _

def ofBounds (a : ℝ) (b : Nat.Primes → ℝ) (hb : ∀ᶠ p in Filter.cofinite, b p ≤ 1) : Slack where
  toFun w := max 1 (match w with | .inf _ => a | .fin (p := p) _ => b p)
  one_le' _ := le_max_left _ _
  wact' w g := by cases w <;> rfl
  cofinite' := hb.mono fun _ hp _ => max_eq_left hp

lemma uniform {ι : Sort*} [Finite ι] (f : ι → Slack) :
    ∃ c : Slack, ∀ i w, (f i).toFun w ≤ c.toFun w := by
  classical
  have hfin : (Set.range f).Finite := Set.finite_range f
  have haux : ∀ s : Finset Slack, ∃ c : Slack, ∀ x ∈ s, ∀ w, x.toFun w ≤ c.toFun w := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨one, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert a s _ ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨sup a c, fun x hx w => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hs
      · exact le_sup_left x c w
      · exact (hc x hs w).trans (le_sup_right a c w)
  obtain ⟨c, hc⟩ := haux hfin.toFinset
  exact ⟨c, fun i w => hc (f i) (hfin.mem_toFinset.mpr ⟨i, rfl⟩) w⟩

/-- Every algebraic complex number is uniformly bounded by a Slack via a nonzero
integer polynomial vanishing at it. -/
lemma exists_majorant_v {x : ℂ} (hx : x ∈ alg) :
    ∃ c : Slack, ∀ w, w.v x ≤ c.toFun w := by
  have hint : IsAlgebraic ℚ x := mem_algebraicClosure_iff.mp hx
  obtain ⟨Q, hQ0, hQx⟩ := hint
  let P : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q
  have hP0 : P ≠ 0 := by
    intro hz
    exact hQ0 ((IsLocalization.integerNormalization_eq_zero_iff (M := nonZeroDivisors ℤ) (R := ℤ) (S := ℚ) le_rfl Q).mp hz)
  have hPx : Polynomial.eval₂ (Int.castRingHom ℂ) x P = 0 := by
    obtain ⟨m, hm⟩ := IsLocalization.integerNormalization_spec (M := nonZeroDivisors ℤ) Q
    have h1 : Polynomial.eval₂ (algebraMap ℤ ℂ) x P =
        Polynomial.aeval x ((m : ℚ) • Q) := by
      have hm' : Polynomial.map (algebraMap ℤ ℚ) P = (m : ℚ) • Q := by
        simpa [P, Algebra.smul_def, zsmul_eq_mul] using hm.2
      calc Polynomial.eval₂ (algebraMap ℤ ℂ) x P
          = Polynomial.eval₂ (algebraMap ℚ ℂ) x (Polynomial.map (algebraMap ℤ ℚ) P) := by
              rw [Polynomial.eval₂_map]; rfl
        _ = Polynomial.eval₂ (algebraMap ℚ ℂ) x ((m : ℚ) • Q) := by rw [hm']
        _ = Polynomial.aeval x ((m : ℚ) • Q) := rfl
    have h2 : Polynomial.aeval x ((m : ℚ) • Q) = 0 := by
      rw [map_smul, show Polynomial.aeval x Q = 0 from hQx, smul_zero]
    rw [show (Int.castRingHom ℂ) = algebraMap ℤ ℂ from rfl, h1]
    exact h2
  let d := P.natDegree
  let a := P.leadingCoeff
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  let S : ℝ := ∑ k ∈ Finset.range d, |(P.coeff k : ℝ)|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound (w : World) (hv : ∀ k ∈ Finset.range d, w.v (P.coeff k : ℂ) ≤ |(P.coeff k : ℝ)|) :
      w.v x ≤ max 1 ((S / w.v (a : ℂ))) := by
    by_cases h1 : w.v x ≤ 1
    · exact h1.trans (le_max_left _ _)
    push_neg at h1
    have hpow : w.v ((a : ℂ) * x ^ d) = w.v (-(∑ k ∈ Finset.range d, (P.coeff k : ℂ) * x ^ k)) := by
      congr 1
      have hsum : ∑ k ∈ Finset.range (d + 1), (P.coeff k : ℂ) * x ^ k = 0 := by
        simpa [Polynomial.eval₂_eq_sum_range, d] using hPx
      rw [Finset.sum_range_succ] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [map_mul, map_pow, w.v.map_neg] at hpow
    have hsum_le : w.v (∑ k ∈ Finset.range d, (P.coeff k : ℂ) * x ^ k) ≤ S * w.v x ^ (d - 1) := by
      have htri : ∀ s : Finset ℕ,
          w.v (∑ k ∈ s, (P.coeff k : ℂ) * x ^ k) ≤ ∑ k ∈ s, w.v ((P.coeff k : ℂ) * x ^ k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact (w.v.add_le _ _).trans (by linarith)
      refine (htri _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [map_mul, map_pow]
      have hklt : k < d := Finset.mem_range.mp hk
      have hpx : w.v x ^ k ≤ w.v x ^ (d - 1) := pow_le_pow_right₀ h1.le (by omega)
      exact mul_le_mul (hv k hk) hpx (pow_nonneg (w.v.nonneg _) _) (abs_nonneg _)
    have hxp : 0 < w.v x := zero_lt_one.trans h1
    have hdpos : 0 < d := by
      by_contra hd0
      have hd' : d = 0 := by omega
      rw [hd'] at hsum_le hpow
      simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, map_zero] at hpow
      exact ha0 (by exact_mod_cast (w.v.eq_zero.mp hpow))
    have hsplit : w.v x ^ d = w.v x * w.v x ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    have hwa : 0 < w.v (a : ℂ) := w.v.pos (by exact_mod_cast ha0)
    have hmul : w.v (a : ℂ) * w.v x ≤ S := by
      have hh : w.v (a : ℂ) * w.v x ^ d ≤ S * w.v x ^ (d - 1) := hpow ▸ hsum_le
      rw [hsplit] at hh
      exact le_of_mul_le_mul_right (by linarith) (pow_pos hxp (d - 1))
    exact (le_div_iff₀' hwa).mpr hmul |>.trans (le_max_right _ _)
  let M_inf : ℝ := max 1 (S / |(a : ℝ)|)
  let M_fin : ℝ := max 1 (S * |(a : ℝ)|)
  let bad : Finset ℕ := (a.natAbs).primeFactors
  let b (p : Nat.Primes) : ℝ := if p.val ∈ bad then M_fin else 1
  have hb : ∀ᶠ p : Nat.Primes in Filter.cofinite, b p ≤ 1 := by
    have hfin : {p : Nat.Primes | p.val ∈ bad}.Finite :=
      bad.finite_toSet.preimage Subtype.val_injective.injOn
    rw [Filter.eventually_cofinite]
    refine hfin.subset fun p hp => ?_
    by_contra hnot
    change p.val ∉ bad at hnot
    exact hp (by dsimp only [b]; exact (if_neg hnot).le)
  refine ⟨ofBounds M_inf b hb, fun w => ?_⟩
  cases w with
  | inf g =>
    change (World.inf g).v x ≤ max 1 M_inf
    have h1 := hbound (.inf g) fun k _ => by rw [W.inf_int]
    rw [W.inf_int] at h1
    exact h1.trans (le_max_right _ _)
  | @fin p e =>
    change (World.fin e).v x ≤ max 1 (b p)
    by_cases hmem : p.val ∈ bad
    · simp only [b, hmem, ↓reduceIte]
      have h1 := hbound (.fin e) fun k _ => by
        by_cases hc : P.coeff k = 0
        · simp [hc]
        · exact (W.ultra_int _ _).trans (by
            exact_mod_cast (show (1 : ℤ) ≤ |P.coeff k| by have := abs_pos.mpr hc; omega))
      have hva : |(a : ℝ)|⁻¹ ≤ (World.fin e).v (a : ℂ) := (W.v_int_both _ a ha0).2.1
      have hdiv : S / (World.fin e).v (a : ℂ) ≤ S * |(a : ℝ)| := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ hS
        have hpa : 0 < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha0)
        have := inv_anti₀ (inv_pos.mpr hpa) hva
        rwa [inv_inv] at this
      exact h1.trans ((max_le_max_left 1 hdiv).trans (le_max_right _ _))
    · simp only [b, hmem, ↓reduceIte, max_self]
      by_cases h1 : (World.fin e).v x ≤ 1
      · exact h1
      push_neg at h1
      have hnd : ¬ (p.val : ℤ) ∣ a := by
        intro hd
        have hd' : p.val ∣ a.natAbs := Int.natCast_dvd.mp hd
        have : p.val ∈ bad := Nat.mem_primeFactors.mpr ⟨p.property, hd', Int.natAbs_ne_zero.mpr ha0⟩
        exact hmem this
      have hva : (World.fin e).v (a : ℂ) = 1 := (W.v_int_unit e a).mpr hnd
      have hpow : (World.fin e).v ((a : ℂ) * x ^ d) =
          (World.fin e).v (-(∑ k ∈ Finset.range d, (P.coeff k : ℂ) * x ^ k)) := by
        congr 1
        have hsum : ∑ k ∈ Finset.range (d + 1), (P.coeff k : ℂ) * x ^ k = 0 := by
          simpa [Polynomial.eval₂_eq_sum_range, d] using hPx
        rw [Finset.sum_range_succ] at hsum
        exact eq_neg_of_add_eq_zero_right hsum
      rw [map_mul, hva, one_mul, map_pow, (World.fin e).v.map_neg] at hpow
      have hsum_le : (World.fin e).v (∑ k ∈ Finset.range d, (P.coeff k : ℂ) * x ^ k) ≤
          (World.fin e).v x ^ (d - 1) := by
        have hnon : ∀ k ∈ Finset.range d,
            (World.fin e).v ((P.coeff k : ℂ) * x ^ k) ≤ (World.fin e).v x ^ (d - 1) := by
          intro k hk
          rw [map_mul, map_pow]
          have hklt : k < d := Finset.mem_range.mp hk
          have h1c : (World.fin e).v (P.coeff k : ℂ) ≤ 1 := W.ultra_int _ _
          have hpx : (World.fin e).v x ^ k ≤ (World.fin e).v x ^ (d - 1) :=
            pow_le_pow_right₀ h1.le (by omega)
          exact (mul_le_mul_of_nonneg_right h1c (pow_nonneg ((World.fin e).v.nonneg _) _)).trans
            (by simpa using hpx)
        have hvs := W.v_sum (.fin e) (Finset.range d) (fun k => (P.coeff k : ℂ) * x ^ k)
          (pow_nonneg ((World.fin e).v.nonneg _) _) hnon
        simpa [W.loss_fin] using hvs
      have hdpos : 0 < d := by
        by_contra hd0
        have hd' : d = 0 := by omega
        rw [hd'] at hpow
        simp only [pow_zero, Finset.range_zero, Finset.sum_empty, map_zero] at hpow
        exact one_ne_zero hpow
      have hxp : 0 < (World.fin e).v x := zero_lt_one.trans h1
      have hsplit : (World.fin e).v x ^ d = (World.fin e).v x * (World.fin e).v x ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      have hh : (World.fin e).v x ^ d ≤ (World.fin e).v x ^ (d - 1) := hpow ▸ hsum_le
      rw [hsplit] at hh
      have hle : (World.fin e).v x ≤ 1 :=
        le_of_mul_le_mul_right (by simpa using hh) (pow_pos hxp (d - 1))
      linarith

lemma exists_majorant_v_finite {ι : Sort*} [Finite ι] {x : ι → ℂ} (hx : ∀ i, x i ∈ alg) :
    ∃ c : Slack, ∀ w i, w.v (x i) ≤ c.toFun w := by
  choose c hc using fun i => exists_majorant_v (hx i)
  obtain ⟨d, hd⟩ := uniform c
  exact ⟨d, fun w i => (hc i w).trans (hd i w)⟩

end Sl

end Conjectures.Bsd.ShaAvCoarseShiftLaw
