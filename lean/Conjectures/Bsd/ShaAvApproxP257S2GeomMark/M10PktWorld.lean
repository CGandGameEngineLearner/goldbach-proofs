import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M09CI

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Pure proof lemmas for World, Sup, Size, Chord, Aff, MetricKit (zero shadow defs).

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

open Conjectures.Bsd.ShaAvCoarseV1

namespace PktWorld

lemma ultra_add {K : Type*} [Field K] {v : AbsoluteValue K ℝ} [h : Ultra v] (x y : K) :
    v (x + y) ≤ max (v x) (v y) := h.na x y

lemma ultra_sub {K : Type*} [Field K] {v : AbsoluteValue K ℝ} [h : Ultra v] (x y : K) :
    v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using ultra_add (v := v) x (-y)

lemma ultra_int {K : Type*} [Field K] {v : AbsoluteValue K ℝ} [h : Ultra v] (n : ℤ) :
    v (n : K) ≤ 1 := by
  have hnat : ∀ m : ℕ, v (m : K) ≤ 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      exact (ultra_add (v := v) (m : K) 1).trans (max_le ih (by simp))
  cases n with
  | ofNat m => simpa using hnat m
  | negSucc m => rw [Int.cast_negSucc, v.map_neg]; exact hnat (m + 1)

lemma v_inf (g : AutC) (x : ℂ) : (World.inf g).v x = ‖g x‖ := rfl
lemma v_fin {p : Nat.Primes} (e : Pad p) (x : ℂ) :
    (World.fin e).v x = letI : Fact p.val.Prime := ⟨p.property⟩; ‖e x‖ := rfl

private lemma padic_na (q : ℕ) [Fact q.Prime] (e : ℂ ≃+* PadicComplex q) (x y : ℂ) :
    ‖e (x + y)‖ ≤ max ‖e x‖ ‖e y‖ := by
  rw [map_add]
  haveI : IsUltrametricDist (PadicComplex q) := inferInstance
  exact IsUltrametricDist.norm_add_le_max (e x) (e y)

instance instUltraFin {p : Nat.Primes} (e : Pad p) : Ultra (World.fin e).v :=
  ⟨fun x y => @padic_na p.val ⟨p.property⟩ e x y⟩

lemma not_ultra_inf (g : AutC) : ¬ Ultra (World.inf g).v := by
  intro h
  have := h.na (1 : ℂ) (1 : ℂ)
  change ‖g (1 + 1)‖ ≤ max ‖g 1‖ ‖g 1‖ at this
  rw [map_add, map_one, show (1 : ℂ) + 1 = 2 by norm_num, Complex.norm_ofNat, norm_one, max_self] at this
  norm_num at this

lemma inf_nat (g : AutC) (n : ℕ) : (World.inf g).v (n : ℂ) = n := by
  rw [v_inf, map_natCast, Complex.norm_natCast]

lemma v_rat_fin {p : Nat.Primes} (e : Pad p) (q : ℚ) :
    (World.fin e).v (q : ℂ) = letI : Fact p.val.Prime := ⟨p.property⟩; ‖(q : ℚ_[p.val])‖ := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  change ‖e (q : ℂ)‖ = ‖(q : ℚ_[p.val])‖
  rw [map_ratCast, ← PadicComplex.norm_extends']
  congr 1
  exact (map_ratCast (algebraMap ℚ_[p.val] (PadicComplex p.val)) q).symm

lemma v_int_fin {p : Nat.Primes} (e : Pad p) (n : ℤ) :
    (World.fin e).v (n : ℂ) = letI : Fact p.val.Prime := ⟨p.property⟩; ‖(n : ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n

lemma v_nat_fin {p : Nat.Primes} (e : Pad p) (n : ℕ) :
    (World.fin e).v (n : ℂ) = letI : Fact p.val.Prime := ⟨p.property⟩; ‖(n : ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n

lemma v_int_unit {p : Nat.Primes} (e : Pad p) (n : ℤ) :
    (World.fin e).v (n : ℂ) = 1 ↔ ¬ (p.val : ℤ) ∣ n := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hle : (World.fin e).v (n : ℂ) ≤ 1 := ultra_int n
  have hlt : (World.fin e).v (n : ℂ) < 1 ↔ (p.val : ℤ) ∣ n := by
    rw [v_int_fin, Padic.norm_intCast_lt_one_iff]
  constructor
  · intro he hd; exact (hlt.mpr hd).ne he
  · intro hnd; exact le_antisymm hle (not_lt.mp (mt hlt.mp hnd))

lemma v_nat_unit {p : Nat.Primes} (e : Pad p) (n : ℕ) :
    (World.fin e).v (n : ℂ) = 1 ↔ ¬ p.val ∣ n := by
  exact_mod_cast v_int_unit e n

lemma v_p {p : Nat.Primes} (e : Pad p) : (World.fin e).v (p.val : ℂ) = (p.val : ℝ)⁻¹ := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  rw [v_nat_fin, Padic.norm_p]

lemma v_of_pow (w : World) {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : w.v z = 1 :=
  (pow_left_inj₀ (w.v.nonneg z) zero_le_one hn.ne').mp (by rw [← map_pow, h, map_one, one_pow])

lemma loss_inf (g : AutC) (r : ℝ) : (World.inf g).loss r = r := rfl
lemma loss_fin {p : Nat.Primes} (e : Pad p) (r : ℝ) : (World.fin e).loss r = 1 := rfl

lemma loss_ultra (w : World) [Ultra w.v] (r : ℝ) : w.loss r = 1 := by
  cases w with
  | inf g => exact (not_ultra_inf g inferInstance).elim
  | fin _ => rfl

lemma loss_nonneg (w : World) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ w.loss r := by
  cases w with
  | inf _ => exact hr
  | fin _ => exact zero_le_one

lemma one_le_loss (w : World) {r : ℝ} (hr : 1 ≤ r) : 1 ≤ w.loss r := by
  cases w with
  | inf _ => exact hr
  | fin _ => exact le_rfl

lemma v_add (w : World) (x y : ℂ) : w.v (x + y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  cases w with
  | inf g =>
    rw [loss_inf]
    calc (World.inf g).v (x + y) ≤ (World.inf g).v x + (World.inf g).v y := (World.inf g).v.add_le x y
      _ ≤ max ((World.inf g).v x) ((World.inf g).v y) + max ((World.inf g).v x) ((World.inf g).v y) := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ((World.inf g).v x) ((World.inf g).v y) := (two_mul _).symm
  | fin e =>
    rw [loss_fin, one_mul]
    exact ultra_add x y

lemma v_sub (w : World) (x y : ℂ) : w.v (x - y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  simpa [sub_eq_add_neg] using v_add w x (-y)

lemma v_sum (w : World) {ι : Type*} (s : Finset ι) (f : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, w.v (f i) ≤ r) :
    w.v (∑ i ∈ s, f i) ≤ w.loss s.card * r := by
  cases w with
  | inf g =>
    rw [v_inf, map_sum, loss_inf]
    calc ‖∑ i ∈ s, g (f i)‖ ≤ ∑ i ∈ s, ‖g (f i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ s, r := Finset.sum_le_sum fun i hi => h i hi
      _ = s.card * r := by simp
  | fin e =>
    rw [loss_fin, one_mul]
    rcases s.eq_empty_or_nonempty with rfl | sn
    · simpa using hr
    · exact (Ultra.na (v := (World.fin e).v)).apply_sum_le_sup sn |>.trans (Finset.sup'_le _ _ h)

lemma exists_count (w : World) (m : ℕ) : ∃ n : ℕ, m < n ∧ w.v (n : ℂ) = w.loss n := by
  cases w with
  | inf g => exact ⟨m + 1, m.lt_succ_self, inf_nat g (m + 1)⟩
  | @fin p e =>
    obtain ⟨q, l, qpr⟩ := Nat.exists_infinite_primes (max (m + 1) (p.val + 1))
    refine ⟨q, by omega, (v_nat_unit e q).mpr ?_⟩
    exact mt (Nat.prime_dvd_prime_iff_eq p.prop qpr).mp (by omega)

lemma cauchy (w : World) {ι : Type*} (s : Finset ι) (p : ι → ℕ) (c : ι → ℂ)
    (inj : Set.InjOn p s) (x : ℂ) {A : ℝ}
    (h : ∀ z, w.v z = w.v x → w.v (∑ i ∈ s, c i * z ^ p i) ≤ A)
    {i} (hi : i ∈ s) :
    w.v (c i * x ^ p i) ≤ A := by
  obtain ⟨n, l, r⟩ := exists_count w (s.sup p)
  have pos : 0 < n := by omega
  have sm {j} (hj : j ∈ s) : p j < n := lt_of_le_of_lt (Finset.le_sup (f := p) hj) l
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp _ pos.ne'⟩
  have vζ : w.v ζ = 1 := v_of_pow w pos hζ.pow_eq_one
  have ζne : ζ ≠ 0 := fun hz => by rw [hz, map_zero] at vζ; exact zero_ne_one vζ
  let F (k : ℕ) := ∑ j ∈ s, c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ k
  have sum : ∑ k ∈ Finset.range n, F k = c i * x ^ p i * n := by
    have nz : ζ ^ p i ≠ 0 := pow_ne_zero _ ζne
    unfold F
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [div_self nz]
    · intro j hj ne
      have u : ζ ^ p j / ζ ^ p i ≠ 1 := mt (div_eq_one_iff_eq nz).mp
        (mt (hζ.pow_inj (sm hj) (sm hi)) (mt (inj hj hi) ne))
      rw [geom_sum_eq u, div_pow, pow_right_comm ζ _ n, pow_right_comm ζ (p i) n, hζ.pow_eq_one]
      simp
  have b (k : ℕ) : w.v (F k) ≤ A := by
    have a : F k = (∑ j ∈ s, c j * (x * ζ ^ k) ^ p j) / (ζ ^ p i) ^ k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [div_pow, mul_pow, pow_right_comm ζ k]; ring
    rw [a, map_div₀, map_pow, map_pow, vζ, one_pow, one_pow, div_one]
    exact h _ (by simp [vζ])
  have ub := v_sum w (Finset.range n) F ((w.v.nonneg _).trans (b 0)) (fun k _ => b k)
  rw [sum, map_mul, r, Finset.card_range, mul_comm] at ub
  have hpos_loss : 0 < w.loss n := by
    cases w with
    | inf _ => exact Nat.cast_pos.mpr pos
    | fin _ => exact zero_lt_one
  exact le_of_mul_le_mul_left ub hpos_loss

lemma exists_between (w : World) {a b : ℝ} (ha : 0 < a) (h : a < b) :
    ∃ z : ℂ, a < w.v z ∧ w.v z < b := by
  obtain ⟨c, u⟩ : ∃ c : ℂ, 1 < w.v c := by
    cases w with
    | inf g => exact ⟨2, by rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, inf_nat]; norm_num⟩
    | @fin p e =>
      refine ⟨(p.val : ℂ)⁻¹, ?_⟩
      rw [map_inv₀, v_p, inv_inv]
      exact Nat.one_lt_cast.mpr p.prop.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w.v c) ((one_lt_div ha).mpr h)
  have n0 : 0 < n := Nat.pos_of_ne_zero fun hz => by rw [hz, pow_zero] at hn; exact u.not_gt hn
  rw [div_pow, lt_div_iff₀ (pow_pos ha _)] at hn
  obtain ⟨m, l, r⟩ := exists_mem_Ico_zpow (pow_pos ha n) u
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ (m + 1)) n0
  refine ⟨z, ?_⟩
  rw [← pow_lt_pow_iff_left₀ ha.le (w.v.nonneg _) n0.ne',
      ← pow_lt_pow_iff_left₀ (w.v.nonneg _) (ha.trans h).le n0.ne', ← map_pow, hz, map_zpow₀]
  refine ⟨r, ?_⟩
  rw [zpow_add_one₀ (zero_lt_one.trans u).ne']
  exact (mul_le_mul_of_nonneg_right l (w.v.nonneg _)).trans_lt (by rwa [mul_comm])

/-! ### Sup lemmas -/

variable {ι : Type*} [Fintype ι]

lemma sup_of_isEmpty [IsEmpty ι] (w : World) (x : ι → ℂ) : w.sup x = 0 := by
  unfold World.sup; simp

lemma sup_le_of_nonempty [Nonempty ι] (w : World) {x : ι → ℂ} {r : ℝ} (h : ∀ i, w.v (x i) ≤ r) :
    w.sup x ≤ r := ciSup_le h

lemma sup_le (w : World) {x : ι → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, w.v (x i) ≤ r) :
    w.sup x ≤ r := by
  by_cases hi : Nonempty ι
  · exact sup_le_of_nonempty w h
  · rw [not_nonempty_iff] at hi; rw [sup_of_isEmpty]; exact hr

lemma le_sup (w : World) (x : ι → ℂ) (i : ι) : w.v (x i) ≤ w.sup x :=
  le_ciSup (f := fun i => w.v (x i)) (Set.finite_range _).bddAbove i

lemma exists_eq_sup [Nonempty ι] (w : World) (x : ι → ℂ) : ∃ i, w.v (x i) = w.sup x := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => w.v (x i)) Finset.univ_nonempty
  exact ⟨i, le_antisymm (le_sup w x i) (sup_le_of_nonempty w fun j => hi j (Finset.mem_univ j))⟩

lemma sup_nonneg (w : World) (x : ι → ℂ) : 0 ≤ w.sup x := by
  by_cases hi : Nonempty ι
  · obtain ⟨i⟩ := hi; exact (w.v.nonneg (x i)).trans (le_sup w x i)
  · rw [not_nonempty_iff] at hi; rw [sup_of_isEmpty]

lemma sup_zero (w : World) : w.sup (0 : ι → ℂ) = 0 :=
  le_antisymm (sup_le w le_rfl fun _ => by simp) (sup_nonneg w 0)

lemma sup_eq_zero (w : World) {x : ι → ℂ} : w.sup x = 0 ↔ x = 0 := by
  constructor
  · intro h; funext i; exact w.v.eq_zero.mp (le_antisymm ((le_sup w x i).trans h.le) (w.v.nonneg _))
  · rintro rfl; exact sup_zero w

lemma sup_pos (w : World) {x : ι → ℂ} : 0 < w.sup x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne]; exact ⟨fun ⟨_, h⟩ hx => h (sup_eq_zero w |>.mpr hx).symm,
    fun hx => ⟨sup_nonneg w x, fun h => hx ((sup_eq_zero w).mp h.symm)⟩⟩

lemma sup_neg (w : World) (x : ι → ℂ) : w.sup (-x) = w.sup x := by
  unfold World.sup; simp [map_neg]

lemma sup_smul (w : World) (a : ℂ) (x : ι → ℂ) : w.sup (a • x) = w.v a * w.sup x := by
  apply le_antisymm
  · refine sup_le w (mul_nonneg (w.v.nonneg _) (sup_nonneg w x)) fun i => ?_
    change w.v (a * x i) ≤ _; rw [map_mul]
    exact mul_le_mul_of_nonneg_left (le_sup w x i) (w.v.nonneg _)
  · rcases eq_or_ne a 0 with rfl | ha
    · simp [sup_zero]
    · have hp : 0 < w.v a := w.v.pos ha
      rw [← le_div_iff₀' hp]
      refine sup_le w (div_nonneg (sup_nonneg w _) hp.le) fun i => ?_
      rw [le_div_iff₀' hp]
      calc w.v a * w.v (x i) = w.v (a * x i) := (map_mul _ _ _).symm
        _ ≤ w.sup (a • x) := le_sup w (a • x) i

lemma sup_add (w : World) (x y : ι → ℂ) :
    w.sup (x + y) ≤ w.loss 2 * max (w.sup x) (w.sup y) := by
  refine sup_le w (mul_nonneg (loss_nonneg w (by norm_num)) (le_max_of_le_left (sup_nonneg w x))) fun i => ?_
  calc w.v (x i + y i) ≤ w.loss 2 * max (w.v (x i)) (w.v (y i)) := v_add w _ _
    _ ≤ w.loss 2 * max (w.sup x) (w.sup y) :=
        mul_le_mul_of_nonneg_left (max_le_max (le_sup w x i) (le_sup w y i)) (loss_nonneg w (by norm_num))

lemma sup_sub (w : World) (x y : ι → ℂ) :
    w.sup (x - y) ≤ w.loss 2 * max (w.sup x) (w.sup y) := by
  simpa [sub_eq_add_neg, sup_neg] using sup_add w x (-y)

lemma sup_add_ultra (w : World) [Ultra w.v] (x y : ι → ℂ) :
    w.sup (x + y) ≤ max (w.sup x) (w.sup y) := by
  simpa [loss_ultra] using sup_add w x y

lemma sup_sub_ultra (w : World) [Ultra w.v] (x y : ι → ℂ) :
    w.sup (x - y) ≤ max (w.sup x) (w.sup y) := by
  simpa [loss_ultra] using sup_sub w x y

lemma sup_sub_comm (w : World) (x y : ι → ℂ) : w.sup (x - y) = w.sup (y - x) := by
  rw [← neg_sub, sup_neg]

lemma sup_eq_of_sub_lt (w : World) [Ultra w.v] {x y : ι → ℂ} (h : w.sup (x - y) < w.sup y) :
    w.sup x = w.sup y := by
  apply le_antisymm
  · calc w.sup x = w.sup ((x - y) + y) := by simp
      _ ≤ max (w.sup (x - y)) (w.sup y) := sup_add_ultra w _ _
      _ = w.sup y := max_eq_right h.le
  · by_contra hc
    have hlt : w.sup x < w.sup y := lt_of_not_ge hc
    have : w.sup y ≤ max (w.sup x) (w.sup (x - y)) := by
      calc w.sup y = w.sup (x - (x - y)) := by simp
        _ ≤ max (w.sup x) (w.sup (x - y)) := sup_sub_ultra w _ _
    exact (max_lt hlt h).not_ge this

/-! ### Wedge, Size, Peak, Chord, Aff lemmas -/

lemma wedge_comm (w : World) (x y : ι → ℂ) : w.wedge x y = w.wedge y x := by
  unfold World.wedge
  have aux : ∀ (u v : ι → ℂ), w.wedge u v ≤ w.wedge v u := fun u v =>
    sup_le w (sup_nonneg w _) fun p => by
      have heq : u p.1 * v p.2 - u p.2 * v p.1 = -(v p.1 * u p.2 - v p.2 * u p.1) := by ring
      rw [heq, w.v.map_neg]
      exact le_sup w (fun q : ι × ι => v q.1 * u q.2 - v q.2 * u q.1) p
  exact le_antisymm (aux x y) (aux y x)

lemma wedge_nonneg (w : World) (x y : ι → ℂ) : 0 ≤ w.wedge x y := sup_nonneg w _

lemma le_wedge (w : World) (x y : ι → ℂ) (i j : ι) :
    w.v (x i * y j - x j * y i) ≤ w.wedge x y := le_sup w _ (i, j)

lemma wedge_le (w : World) (x y : ι → ℂ) : w.wedge x y ≤ w.loss 2 * w.sup x * w.sup y := by
  refine sup_le w (by have := loss_nonneg w (r := 2) (by norm_num); have := sup_nonneg w x; have := sup_nonneg w y; positivity) fun ⟨i, j⟩ => ?_
  calc w.v (x i * y j - x j * y i)
      ≤ w.loss 2 * max (w.v (x i * y j)) (w.v (x j * y i)) := v_sub w _ _
    _ = w.loss 2 * max (w.v (x i) * w.v (y j)) (w.v (x j) * w.v (y i)) := by simp [map_mul]
    _ ≤ w.loss 2 * (w.sup x * w.sup y) := by
        refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (loss_nonneg w (by norm_num)) <;>
          exact mul_le_mul (le_sup w x _) (le_sup w y _) (w.v.nonneg _) (sup_nonneg w x)
    _ = w.loss 2 * w.sup x * w.sup y := (mul_assoc _ _ _).symm

lemma le_size (X : SAV.PV) (w : World) (x : X.pts) (i : X.ι) :
    letI := X.fin; w.v (X.coord x i) ≤ X.size w x := by
  letI := X.fin; exact le_sup w (X.coord x) i

lemma one_le_size (X : SAV.PV) (w : World) (x : X.pts) : 1 ≤ X.size w x := by
  letI := X.fin
  calc (1 : ℝ) = w.v (X.coord x (X.lead x)) := by rw [SAV.PV.coord_lead, map_one]
    _ ≤ X.size w x := le_size X w x (X.lead x)

lemma size_pos (X : SAV.PV) (w : World) (x : X.pts) : 0 < X.size w x :=
  lt_of_lt_of_le zero_lt_one (one_le_size X w x)

lemma exists_peak (X : SAV.PV) (w : World) (x : X.pts) : ∃ i, X.Peak w x i := by
  letI := X.fin
  haveI : Nonempty X.ι := ⟨X.lead x⟩
  exact exists_eq_sup w (X.coord x)

lemma peak_ne (X : SAV.PV) (w : World) (x : X.pts) (i : X.ι) (h : X.Peak w x i) :
    X.coord x i ≠ 0 := by
  intro hz
  have : X.size w x = 0 := by rw [← h, hz, map_zero]
  exact (size_pos X w x).ne' this

lemma chord_nonneg (X : SAV.PV) (w : World) (x y : X.pts) : 0 ≤ X.chord w x y := by
  letI := X.fin
  exact div_nonneg (wedge_nonneg w _ _) (mul_nonneg (size_pos X w x).le (size_pos X w y).le)

lemma minor_le_chord (X : SAV.PV) (w : World) (x y : X.pts) (i j : X.ι) :
    w.v (X.coord x i * X.coord y j - X.coord x j * X.coord y i) ≤
      X.chord w x y * (X.size w x * X.size w y) := by
  letI := X.fin
  have hp : 0 < X.size w x * X.size w y := mul_pos (size_pos X w x) (size_pos X w y)
  change _ ≤ w.wedge (X.coord x) (X.coord y) / (X.size w x * X.size w y) * (X.size w x * X.size w y)
  rw [div_mul_cancel₀ _ hp.ne']
  exact le_wedge w _ _ i j

lemma coord_le_chord (X : SAV.PV) (w : World) (x y : X.pts) (i : X.ι) :
    X.size w y * w.v (X.coord x i) ≤
      w.loss 2 * max (X.size w x * w.v (X.coord y i)) (X.chord w x y * (X.size w x * X.size w y)) := by
  obtain ⟨j, hj⟩ := exists_peak X w y
  have h1 : w.v (X.coord x i * X.coord y j) ≤
      w.loss 2 * max (w.v (X.coord x j * X.coord y i)) (w.v (X.coord x i * X.coord y j - X.coord x j * X.coord y i)) := by
    simpa [sub_add_cancel] using v_add w (X.coord x j * X.coord y i) (X.coord x i * X.coord y j - X.coord x j * X.coord y i)
  rw [map_mul, hj, mul_comm (w.v (X.coord x i))] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (max_le_max ?_ (minor_le_chord X w x y i j)) (loss_nonneg w (by norm_num)))
  rw [map_mul]
  exact mul_le_mul_of_nonneg_right (le_size X w x j) (w.v.nonneg _)

lemma peak_of_chord_lt_one (X : SAV.PV) (w : World) [Ultra w.v] {x y : X.pts} {i : X.ι}
    (hx : X.Peak w x i) (h : X.chord w x y < 1) : X.Peak w y i := by
  apply le_antisymm (le_size X w y i)
  have h1 := coord_le_chord X w x y i
  rw [loss_ultra, one_mul, hx] at h1
  have hlt : X.chord w x y * (X.size w x * X.size w y) < X.size w y * X.size w x := by
    rw [mul_comm (X.size w x) (X.size w y)]
    exact mul_lt_of_lt_one_left (mul_pos (size_pos X w y) (size_pos X w x)) h
  have hle : X.size w y * X.size w x ≤ X.size w x * w.v (X.coord y i) := by
    rcases le_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 hlt.not_ge
  rw [mul_comm (X.size w y) (X.size w x)] at hle
  exact le_of_mul_le_mul_left hle (size_pos X w x)

lemma peak_aff_le (X : SAV.PV) (w : World) {x : X.pts} {i : X.ι} (hx : X.Peak w x i) (j : X.ι) :
    w.v (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.aff X x i j) ≤ 1 := by
  change w.v (X.coord x j / X.coord x i) ≤ 1
  rw [map_div₀, hx]
  exact (div_le_one (size_pos X w x)).mpr (le_size X w x j)

lemma metricLaws (X : SAV.AV) [SAV.MetricKit] [X.Standard] [X.Algebraic] (w : World) :
    X.MetricLaws w (X.slack.toFun w) (X.weight w) :=
  Classical.epsilon_spec (Classical.epsilon_spec (SAV.MetricKit.exists_laws X) w)

lemma weight_pos (X : SAV.AV) [SAV.MetricKit] [X.Standard] [X.Algebraic] (w : World) (x : X.pts) :
    0 < X.weight w x := (metricLaws X w).pos x

lemma weight_zero (X : SAV.AV) [SAV.MetricKit] [X.Standard] [X.Algebraic] (w : World) :
    letI := X.add; X.weight w 0 = 1 := (metricLaws X w).zero

lemma weight_upper (X : SAV.AV) [SAV.MetricKit] [X.Standard] [X.Algebraic] (w : World) (x : X.pts) :
    X.weight w x * X.toPV.size w x ≤ X.slack.toFun w := (metricLaws X w).upper x

lemma weight_lower (X : SAV.AV) [SAV.MetricKit] [X.Standard] [X.Algebraic] (w : World) (x : X.pts) :
    (X.slack.toFun w)⁻¹ ≤ X.weight w x * X.toPV.size w x := (metricLaws X w).lower x

lemma weight_eq (X : SAV.AV) [SAV.MetricKit] [X.Standard] [X.Algebraic] {w : World}
    (hs : X.slack.toFun w = 1) (x : X.pts) :
    X.weight w x = (X.toPV.size w x)⁻¹ := by
  have hu := weight_upper X w x; have hl := weight_lower X w x
  rw [hs] at hu hl; rw [inv_one] at hl
  have heq : X.weight w x * X.toPV.size w x = 1 := le_antisymm hu hl
  exact eq_inv_of_mul_eq_one_left heq

lemma weight_para (X : SAV.AV) [SAV.MetricKit] [X.Standard] [X.Algebraic] (w : World) (x y : X.pts) :
    letI := X.add
    w.v (X.para x y) * X.weight w x ^ 2 * X.weight w y ^ 2 =
      X.weight w (x + y) * X.weight w (x - y) := (metricLaws X w).para x y

lemma addPoly_coeff_le (X : SAV.AV) [SAV.MetricKit] [X.Standard] [X.Algebraic] (w : World) (i j d) :
    w.v ((X.addPoly i j).coeff d) ≤ X.slack.toFun w := (metricLaws X w).addPoly i j d

end PktWorld
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
