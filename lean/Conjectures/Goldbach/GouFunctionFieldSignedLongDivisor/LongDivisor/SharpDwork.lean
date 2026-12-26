import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.LongDivisor.PadicPoleBound

/-!
# Sharp Generalized Dwork Trace Mass (`θ`-Split, Arbitrary Decay Base `c`, Exterior Power Restriction, No `Frame.fixed`)

Upgrades `TgfqtShort/SymmetricPowers.lean` and `TgfqtShort/TraceMass.lean` in four independent ways:
1. **Arbitrary `θ ∈ (0, 1)` parameter/variable valuation split** (`costTheta θ`, `localRateTheta θ`),
   replacing the hardcoded `1/6` / `5/6` split.
2. **Arbitrary decay base `c > 1`** (`x = c^θ`, `y = c^(1-θ)`, `c = x * y`), replacing hardcoded `16`.
3. **Exterior power restriction `ExtOcc I a`** on `packed true` ($\Lambda^a$ vanishes on repeated
   letters), replacing `(1 - λ w)⁻¹` by `(1 + λ w)` on `positive` with arbitrary `λ > 0`.
4. **Elimination of `Frame.fixed`** by working directly with `signs(f) = ∏_{P ∣ f} (1 - T^{deg P})`
   and `signs(f) * signs(g)`, so every state of `negative0` has `T + e ≥ 1 - θ` (allowing
   `λ ∈ (0, y)` instead of `λ < 1`, and collapsing `λ_p = λ_n = λ` to ONE single parameter!).

Combines with `LongDivisor.PadicPoleBound.{sharp_pole_bound, sharp_expansion_of_cap}` to export:
- `sharp_sliceRun_bound`: sharp explicit bound for `GFGStep.Label.sliceRun j l c Q` (used in `GridOne`),
- `sharp_pairZ_expansion`: sharp `expansion` for `GFGStep.pairZ` (used via `OnTower` in `GridTwo`).
-/

noncomputable section
open scoped Classical BigOperators Topology Kronecker
open Polynomial Finset Filter Equiv Dwork TgfqtShortProof

namespace LongDivisor

/-! ## Section 1: Generalized `θ`-Envelope and `c`-Decay Parameter Trace Bound -/

section GeneralizedEnvelope

variable {p : ℕ} [Fact p.Prime] {J I : Type} [Fintype J]

def costTheta (θ : ℝ) (p : ℕ) (v : TgfqtShortProof.Lattice J) : ℝ :=
  θ * (height v : ℝ) / ((p : ℝ) - 1)

def EnvelopeTheta (θ : ℝ) (F : (J → ℂ_[p]) → ℂ_[p]) (u : ℝ) : Prop :=
  ∃ B : Batch J ℂ_[p], (∀ z, F z = B.value z) ∧
    ∀ i ∈ B.s, orderBound (B.a i) (u + costTheta θ p (B.v i))

namespace EnvelopeTheta

variable {θ u v : ℝ} {F H : (J → ℂ_[p]) → ℂ_[p]}

theorem congr (h : EnvelopeTheta θ F u) (e : ∀ z, H z = F z) : EnvelopeTheta θ H u := by
  obtain ⟨B, hB, hb⟩ := h
  exact ⟨B, fun z => (e z).trans (hB z), hb⟩

theorem single {w : TgfqtShortProof.Lattice J} {a : ℂ_[p]} (h : orderBound a (u + costTheta θ p w)) :
    EnvelopeTheta θ (fun z => monValue w z * a) u :=
  ⟨Batch.atom w a, fun z => by simp [Batch.value_atom], fun _ _ => by simpa [Batch.atom] using h⟩

theorem const {a : ℂ_[p]} (h : orderBound a u) :
    EnvelopeTheta θ (fun _ : J → ℂ_[p] => a) u := by
  refine (single (θ := θ) (w := 0) (a := a) ?_).congr (fun _ => by simp [monValue])
  simpa [costTheta, height_zero] using h

theorem zero (θ u : ℝ) : EnvelopeTheta θ (fun _ : J → ℂ_[p] => (0 : ℂ_[p])) u :=
  const (orderBound.zero u)

theorem one (θ : ℝ) : EnvelopeTheta θ (fun _ : J → ℂ_[p] => (1 : ℂ_[p])) 0 :=
  const orderBound.one

theorem mul (hF : EnvelopeTheta θ F u) (hH : EnvelopeTheta θ H v) :
    EnvelopeTheta θ (fun z => F z * H z) (u + v) := by
  obtain ⟨A, hA, ha⟩ := hF
  obtain ⟨B, hB, hb⟩ := hH
  refine ⟨A.joint B 1, fun z => by simp [Batch.value_joint, hA, hB], ?_⟩
  rintro ⟨i, j⟩ hij
  obtain ⟨hi, hj⟩ := mem_product.mp hij
  apply ((ha i hi).mul (hb j hj)).mono
  simp only [Batch.joint, one_smul, costTheta, height_add, Nat.cast_add]
  ring_nf
  exact le_rfl

theorem scale {a : ℂ_[p]} (h : EnvelopeTheta θ F u) (ha : orderBound a v) :
    EnvelopeTheta θ (fun z => a * F z) (v + u) :=
  (const ha).mul h

theorem sum {K : Type} (s : Finset K) (f : K → (J → ℂ_[p]) → ℂ_[p])
    (h : ∀ i ∈ s, EnvelopeTheta θ (f i) u) :
    EnvelopeTheta θ (fun z => ∑ i ∈ s, f i z) u := by
  choose B hB hb using fun i : ↥s => h i.val i.property
  refine ⟨Batch.sum s.attach B, fun z => ?_, ?_⟩
  · dsimp only
    rw [Batch.value_sum, ← Finset.sum_attach s (fun i => f i z)]
    exact Finset.sum_congr rfl fun i _ => hB i z
  · rintro ⟨i, k⟩ hik
    obtain ⟨_, hk⟩ := mem_sigma.mp hik
    exact hb i k hk

theorem prod {K : Type} (s : Finset K) (f : K → (J → ℂ_[p]) → ℂ_[p]) (w : K → ℝ)
    (h : ∀ i ∈ s, EnvelopeTheta θ (f i) (w i)) :
    EnvelopeTheta θ (fun z => ∏ i ∈ s, f i z) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one (p := p) (J := J) θ
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem pow (h : EnvelopeTheta θ F u) (k : ℕ) :
    EnvelopeTheta θ (fun z => F z ^ k) (u * k) := by
  induction k with
  | zero => simpa using one (p := p) (J := J) θ
  | succ k ih =>
    simp only [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul h

end EnvelopeTheta

def certifiesTheta (θ : ℝ) (B : Batch J (Matrix I I ℂ_[p])) (u : I → I → ℝ) : Prop :=
  ∀ k ∈ B.s, ∀ i j, orderBound (B.a k i j) (u i j + costTheta θ p (B.v k))

theorem matrix_envelope_theta [Fintype I] [DecidableEq I] {θ : ℝ}
    {F : (J → ℂ_[p]) → Matrix I I ℂ_[p]} {u : I → I → ℝ}
    (h : ∀ i j, EnvelopeTheta θ (fun z => F z i j) (u i j)) :
    ∃ B : Batch J (Matrix I I ℂ_[p]), (∀ z, F z = B.value z) ∧ certifiesTheta θ B u := by
  unfold EnvelopeTheta at h
  choose T hT ht using h
  refine ⟨Batch.matrix T, fun z => ?_, ?_⟩
  · ext i j
    rw [Batch.value_matrix]
    exact hT i j z
  · rintro ⟨i, j, k⟩ hk a b
    have hk' : k ∈ (T i j).s := (mem_sigma.mp (mem_sigma.mp hk).2).2
    change orderBound (Matrix.single i j ((T i j).a k) a b)
      (u a b + costTheta θ p ((T i j).v k))
    rw [Matrix.single_apply]
    split
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      exact ht i j k hk'
    · exact orderBound.zero _

def rowHeightTheta (θ : ℝ) (T : I → ℝ) (i : TgfqtShortProof.Lattice J) (a : I) : ℝ :=
  T a + θ * (height i : ℝ)

omit [Fact p.Prime] in
theorem row_cost_theta (θ : ℝ) {i j v : TgfqtShortProof.Lattice J} (h : p • i = j + v) :
    costTheta θ p v = ((p : ℝ) * (θ * (height i : ℝ)) - θ * (height j : ℝ)) / ((p : ℝ) - 1) := by
  have hw := congrArg height h
  rw [height_smul, height_add] at hw
  have he : (p : ℝ) * (height i : ℝ) = (height j : ℝ) + (height v : ℝ) := by exact_mod_cast hw
  unfold costTheta
  have h1 : (p : ℝ) * (θ * (height i : ℝ)) - θ * (height j : ℝ) = θ * (height v : ℝ) := by
    linear_combination θ * he
  rw [h1]

theorem transfer_order_theta {θ : ℝ} {T e : I → ℝ} {B : Batch J (Matrix I I ℂ_[p])}
    (h : certifiesTheta θ B (charge p T e)) (i j : TgfqtShortProof.Lattice J) (a b : I) :
    orderBound (B.entry p i j a b)
      (e a + ((p : ℝ) * rowHeightTheta θ T i a - rowHeightTheta θ T j b) / ((p : ℝ) - 1)) := by
  rw [Batch.entry, Matrix.sum_apply]
  refine orderBound.sum fun u hu => ?_
  split
  · rename_i hv
    apply (h u hu a b).mono
    rw [row_cost_theta θ hv, charge, rowHeightTheta, rowHeightTheta]
    exact le_of_eq (by ring)
  exact orderBound.zero _

theorem phase_order_theta [Fintype I] [DecidableEq I] {θ : ℝ} {T e : I → ℝ}
    {B : Batch J (Matrix I I ℂ_[p])} {G : Gate J} {A : Finset J}
    (h : certifiesTheta θ B (charge p T e)) (i j : G.window A × I) :
    orderBound (B.phase G A i j)
      ((Fintype.card J - A.card : ℕ) + e i.2 +
        ((p : ℝ) * rowHeightTheta θ T i.1.val i.2 - rowHeightTheta θ T j.1.val j.2) /
          ((p : ℝ) - 1)) := by
  simp only [Batch.phase, Matrix.smul_apply, smul_eq_mul, collapse, Matrix.of_apply,
    Batch.transfer, add_assoc]
  exact (orderBound.prime_pow _).mul (transfer_order_theta h _ _ _ _)

def rowSetTheta [Fintype I] (θ : ℝ) (G : Gate J) (A : Finset J) (T e : I → ℝ) (r : ℝ) :
    Finset (G.window A × I) :=
  univ.filter fun i =>
    rowHeightTheta θ T i.1.val i.2 + ((Fintype.card J - A.card : ℕ) + e i.2) < r

theorem phase_ready_theta [Fintype I] [DecidableEq I] {θ : ℝ} (hθ : 0 ≤ θ)
    {d : ℕ} {T e : I → ℝ} {G : Gate J} {A : Finset J}
    (B : ZMod d → Batch J (Matrix I I ℂ_[p]))
    (h : ∀ b, certifiesTheta θ (B b) (charge p T e))
    {r : ℝ} (he : ∀ i, -r ≤ T i + e i) :
    phaseBound (fun b => (B b).phase G A) ((p : ℝ) ^ r)
      (2 * (rowSetTheta θ G A T e r).card) := by
  have hp := prime_real_pos p
  refine ⟨fun i => phaseWeight p (rowHeightTheta θ T i.1.val i.2),
    rowSetTheta θ G A T e r, fun _ => Real.rpow_pos_of_pos hp _, le_rfl, ?_⟩
  intro b i j
  have hx := phase_order_theta (G := G) (A := A) (h b) i j
  split
  · rw [← Real.rpow_mul_natCast hp.le]
    apply weight_step hx
    unfold rowHeightTheta
    have hs : 0 ≤ ((Fintype.card J - A.card : ℕ) : ℝ) := Nat.cast_nonneg _
    have hh : 0 ≤ θ * (height i.1.val : ℝ) := mul_nonneg hθ (Nat.cast_nonneg _)
    push_cast
    linarith [he i.2]
  rename_i hh
  simp only [rowSetTheta, mem_filter, mem_univ, true_and, not_lt] at hh
  simpa only [Real.rpow_zero] using
    weight_step hx (t := 0) (r := r) (by rw [add_zero]; exact hh)

def paramCostTheta [Fintype I] (θ : ℝ) (G : Gate J) (T e : I → ℝ) (r : ℝ) : ℕ :=
  ∑ A : Finset J, 2 * (rowSetTheta θ G A T e r).card

theorem param_bound_theta [Fintype I] [DecidableEq I] {d : ℕ} [NeZero d]
    {θ : ℝ} (hθ : 0 ≤ θ)
    {F : ZMod d → (J → ℂ_[p]) → Matrix I I ℂ_[p]}
    {r : ℝ} (hr : 0 ≤ r) {T e : I → ℝ} (he : ∀ i, -r ≤ T i + e i)
    (hF : ∀ b i j, EnvelopeTheta θ (fun z => F b z i j) (charge p T e i j)) :
    ∃ m : ℕ, capTerm (paramTrace F) (((p : ℝ) ^ r) ^ d)
      (paramCostTheta θ (openGate J m) T e r) := by
  have hr1 : 1 ≤ (p : ℝ) ^ r := Real.one_le_rpow (prime_real_lower p).le hr
  have hr2 : 1 ≤ ((p : ℝ) ^ r) ^ d := one_le_pow₀ hr1
  choose B hB hb using fun b => matrix_envelope_theta (hF b)
  obtain ⟨m, hm⟩ := finite_bound B
  let G := openGate J m
  let U := fun (A : Finset J) (s : ℕ) =>
    (forward (fun k => (B (k : ZMod d)).phase G A) (d * s)).trace
  have hc (A : Finset J) :
      capTerm (U A) (((p : ℝ) ^ r) ^ d) (2 * (rowSetTheta θ G A T e r).card) := by
    obtain ⟨Z, hZ, hcap⟩ := phaseZeta hr1 (phase_ready_theta (G := G) (A := A) hθ B hb he)
    exact (capTerm.of_zeta hr2 hZ hcap).neg.congr fun i _ => (neg_neg _).symm
  refine ⟨m, capTerm.congr
    (capTerm.sum univ (fun A i => (-1 : ℂ_[p]) ^ (A : Finset J).card * U A i)
      (fun A => 2 * (rowSetTheta θ G A T e r).card) hr2 (fun A _ => (hc A).sign A.card)) ?_⟩
  intro i hi
  simp only [paramTrace, hB]
  exact Batch.sum_trace (NeZero.pos d) hi fun k => hm k

/-! ### Arbitrary Decay Base `c > 1` -/

def decayC (c t : ℝ) : ℝ := c ^ (-t)

theorem decayC_pos {c : ℝ} (hc : 1 < c) (t : ℝ) : 0 < decayC c t :=
  Real.rpow_pos_of_pos (zero_lt_one.trans hc) _

theorem decayC_add {c : ℝ} (hc : 1 < c) (a b : ℝ) :
    decayC c (a + b) = decayC c a * decayC c b := by
  simp only [decayC, neg_add, Real.rpow_add (zero_lt_one.trans hc)]

theorem decayC_antitone {c : ℝ} (hc : 1 < c) : Antitone (decayC c) := fun _ _ h =>
  Real.rpow_le_rpow_of_exponent_le hc.le (neg_le_neg h)

theorem decayC_zero (c : ℝ) : decayC c 0 = 1 := by simp [decayC]

theorem decayC_mul {c : ℝ} (hc : 1 < c) (a : ℝ) (k : ℕ) :
    decayC c (a * k) = decayC c a ^ k := by
  rw [decayC, ← neg_mul, Real.rpow_mul_natCast (zero_lt_one.trans hc).le]
  rfl

theorem decayC_sum {K : Type} {c : ℝ} (hc : 1 < c) (s : Finset K) (f : K → ℝ) :
    decayC c (∑ i ∈ s, f i) = ∏ i ∈ s, decayC c (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [decayC_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, decayC_add hc, ih]

def maskBaseXY (x y : ℝ) : ℝ := (1 + 1 / y) / (x - 1)

theorem maskBaseXY_pos {x y : ℝ} (hx : 1 < x) (hy : 0 < y) : 0 < maskBaseXY x y := by
  unfold maskBaseXY; positivity

def maskWeightTheta (θ c : ℝ) {b : ℕ} (u : Bool × Fin b) : ℝ :=
  decayC c (if u.1 then θ else 1) * decayC c θ ^ u.2.val

theorem maskWeightTheta_le {θ c : ℝ} (hθ0 : 0 < θ) (_hθ1 : θ < 1) (hc : 1 < c) (b : ℕ) :
    (∑ u : Bool × Fin b, maskWeightTheta θ c u) ≤ maskBaseXY (c ^ θ) (c ^ (1 - θ)) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  set z : ℝ := decayC c θ
  have hz_pos : 0 < z := decayC_pos hc θ
  have hz_lt1 : z < 1 := by
    unfold z decayC
    exact Real.rpow_lt_one_of_one_lt_of_neg hc (neg_lt_zero.mpr hθ0)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [maskWeightTheta, ite_true, Bool.false_eq_true, ite_false,
    ← Finset.mul_sum, ← add_mul]
  have hgeom := geom_fin hz_pos.le hz_lt1 b
  have h1 : (decayC c θ + decayC c 1) * (∑ i : Fin b, z ^ i.val) ≤
      (decayC c θ + decayC c 1) * (1 / (1 - z)) :=
    mul_le_mul_of_nonneg_left hgeom (add_nonneg (decayC_pos hc _).le (decayC_pos hc _).le)
  refine h1.trans_eq ?_
  have hcx : c ^ θ * decayC c θ = 1 := by
    unfold decayC; rw [← Real.rpow_add hc0, add_neg_cancel, Real.rpow_zero]
  have hcy : c ^ θ * decayC c 1 = (c ^ (1 - θ))⁻¹ := by
    unfold decayC
    rw [← Real.rpow_add hc0, ← Real.rpow_neg hc0.le]
    congr 1; ring
  have hcx_gt1 : 1 < c ^ θ := Real.one_lt_rpow hc hθ0
  have hden_ne1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz_lt1.ne'
  have hden_ne2 : c ^ θ - 1 ≠ 0 := sub_ne_zero.mpr hcx_gt1.ne'
  have hcz_ne : c ^ θ ≠ 0 := (Real.rpow_pos_of_pos hc0 θ).ne'
  unfold maskBaseXY
  rw [mul_one_div, one_div (c ^ (1 - θ)), div_eq_div_iff hden_ne1 hden_ne2]
  have hz_eq : c ^ θ * (1 - z) = c ^ θ - 1 := by
    rw [mul_sub, mul_one, hcx]
  calc
    (decayC c θ + decayC c 1) * (c ^ θ - 1)
      = (decayC c θ + decayC c 1) * (c ^ θ * (1 - z)) := by rw [hz_eq]
    _ = (c ^ θ * decayC c θ + c ^ θ * decayC c 1) * (1 - z) := by ring
    _ = (1 + (c ^ (1 - θ))⁻¹) * (1 - z) := by rw [hcx, hcy]

def paramWeightTheta (θ : ℝ) (A : Finset J) (i : TgfqtShortProof.Lattice J) : ℝ :=
  θ * (height i : ℝ) + ((Fintype.card J - A.card : ℕ) : ℝ)

theorem maskWeightTheta_eq (G : Gate J) {θ c : ℝ} (hc : 1 < c) (A : Finset J) (i : G.window A) :
    (∏ j, maskWeightTheta θ c (maskBox G ⟨A, i⟩ j)) = decayC c (paramWeightTheta θ A i.val) := by
  have hw (j : J) : maskWeightTheta θ c (maskBox G ⟨A, i⟩ j) =
      decayC c (θ * (i.val j : ℝ) + if j ∈ A then 0 else 1) := by
    simp only [maskWeightTheta, maskBox, decide_eq_true_eq, ← decayC_mul hc, ← decayC_add hc]
    congr 1
    split
    · rename_i h
      rw [Nat.cast_sub ((in_window.mp i.property).2.2 j h)]
      push_cast; ring
    · simp only [tsub_zero]; ring
  simp_rw [hw]
  rw [← decayC_sum hc, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simp only [paramWeightTheta, height]
  simp_rw [← ite_not (_ ∈ A), ← Finset.sum_filter, ← Finset.sdiff_eq_filter]
  simp [card_sdiff_of_subset (subset_univ A)]

theorem mask_weight_total_theta (G : Gate J) {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 1 < c) :
    (∑ A : Finset J, ∑ i : G.window A, decayC c (paramWeightTheta θ A i.val)) ≤
      (maskBaseXY (c ^ θ) (c ^ (1 - θ))) ^ Fintype.card J := by
  have h := box_product (maskBox G) (maskBox_inj G) (fun _ => maskWeightTheta θ c)
    (fun _ _ => mul_nonneg (decayC_pos hc _).le (pow_nonneg (decayC_pos hc _).le _))
  rw [Fintype.sum_sigma] at h
  simp only [maskWeightTheta_eq G hc, Finset.prod_const, card_univ] at h
  exact h.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ =>
    mul_nonneg (decayC_pos hc _).le (pow_nonneg (decayC_pos hc _).le _))
    (maskWeightTheta_le hθ0 hθ1 hc _) _)

def stateWeightC [Fintype I] (c : ℝ) (T e : I → ℝ) : ℝ :=
  ∑ i : I, decayC c (T i + e i)

theorem stateWeightC_nn [Fintype I] {c : ℝ} (hc : 1 < c) (T e : I → ℝ) :
    0 ≤ stateWeightC c T e :=
  sum_nonneg fun _ _ => (decayC_pos hc _).le

theorem pair_weightC {H : Type} [Fintype I] [Fintype H] {c : ℝ} (hc : 1 < c)
    (T e : I → ℝ) (U g : H → ℝ) :
    stateWeightC c (pairSum T U) (pairSum e g) = stateWeightC c T e * stateWeightC c U g := by
  unfold stateWeightC pairSum
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ (i : I) (j : H), T i + U j + (e i + g j) = (T i + e i) + (U j + g j) by
    intros; ring, decayC_add hc, ← Finset.mul_sum, ← Finset.sum_mul]

theorem paramCostTheta_le [Fintype I] (G : Gate J) {θ c : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 1 < c) (T e : I → ℝ) (r : ℝ) :
    (paramCostTheta θ G T e r : ℝ) ≤
      2 * (maskBaseXY (c ^ θ) (c ^ (1 - θ))) ^ Fintype.card J * c ^ r * stateWeightC c T e := by
  have hrow (A : Finset J) :
      ((rowSetTheta θ G A T e r).card : ℝ) * decayC c r ≤
        (∑ j : G.window A, decayC c (paramWeightTheta θ A j.val)) * stateWeightC c T e := by
    let w := fun i : G.window A × I =>
      decayC c (paramWeightTheta θ A i.1.val) * decayC c (T i.2 + e i.2)
    calc
      ((rowSetTheta θ G A T e r).card : ℝ) * decayC c r
        = ∑ _ ∈ rowSetTheta θ G A T e r, decayC c r := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ rowSetTheta θ G A T e r, w i := by
          refine sum_le_sum fun i hi => ?_
          have h := (mem_filter.mp hi).2
          unfold w
          rw [← decayC_add hc]
          apply decayC_antitone hc
          unfold rowHeightTheta at h
          unfold paramWeightTheta
          linarith
      _ ≤ ∑ i, w i := sum_le_univ_sum_of_nonneg fun _ =>
          mul_nonneg (decayC_pos hc _).le (decayC_pos hc _).le
      _ = (∑ j : G.window A, decayC c (paramWeightTheta θ A j.val)) * stateWeightC c T e := by
          rw [Fintype.sum_prod_type]
          simp only [w, ← Finset.mul_sum, ← Finset.sum_mul, stateWeightC]
  have htot : (paramCostTheta θ G T e r : ℝ) * decayC c r ≤
      2 * (maskBaseXY (c ^ θ) (c ^ (1 - θ))) ^ Fintype.card J * stateWeightC c T e := by
    unfold paramCostTheta
    push_cast
    rw [Finset.sum_mul]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    have h := sum_le_sum (s := univ) fun A _ => hrow A
    conv_rhs at h => rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right (mask_weight_total_theta G hθ0 hθ1 hc)
        (stateWeightC_nn hc _ _))) (by norm_num)
  apply le_of_mul_le_mul_right _ (decayC_pos hc r)
  refine htot.trans_eq ?_
  have hc0 : 0 < c := zero_lt_one.trans hc
  have h1 : c ^ r * decayC c r = 1 := by
    rw [decayC, ← Real.rpow_add hc0, add_neg_cancel, Real.rpow_zero]
  linear_combination
    -(2 * (maskBaseXY (c ^ θ) (c ^ (1 - θ))) ^ Fintype.card J * stateWeightC c T e) * h1

theorem param_real_theta [Fintype I] [DecidableEq I] {d : ℕ} [NeZero d]
    {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 1 < c)
    {F : ZMod d → (J → ℂ_[p]) → Matrix I I ℂ_[p]}
    {r : ℝ} (hr : 0 ≤ r) {T e : I → ℝ} (he : ∀ i, -r ≤ T i + e i)
    (hF : ∀ b i j, EnvelopeTheta θ (fun z => F b z i j) (charge p T e i j)) :
    realCap (paramTrace F) (((p : ℝ) ^ r) ^ d)
      (2 * (maskBaseXY (c ^ θ) (c ^ (1 - θ))) ^ Fintype.card J * c ^ r * stateWeightC c T e) := by
  obtain ⟨m, hm⟩ := param_bound_theta hθ0.le hr he hF
  exact ⟨_, paramCostTheta_le (openGate J m) hθ0 hθ1 hc T e r, hm⟩

end GeneralizedEnvelope

/-! ## Section 2: Exterior Power Restriction (`ExtOcc`) and Rankin Bounds -/

section ExteriorPowerRestriction

variable {p : ℕ} [Fact p.Prime] {I J : Type} [DecidableEq I] {k : ℕ}

/-- Multiplicity vectors with every coordinate `≤ 1` (the exterior-power basis). -/
abbrev ExtOcc (I : Type) [DecidableEq I] (k : ℕ) :=
  {v : Occupied I k // ∀ i : I, (v.val i).val ≤ 1}

theorem not_hasColumn_of_dup {v : Occupied I k} {i : I} (h2 : 2 ≤ (v.val i).val) :
    ¬ hasColumn p true v := by
  rintro ⟨F, htrans, hbase⟩
  have hcard : 2 ≤ Fintype.card {a : Fin k // word v a = i} := by
    have hw : frequency (word v) = v.val := congrArg Subtype.val (occupy_word v)
    have : (v.val i).val = Fintype.card {a : Fin k // word v a = i} := by
      rw [← hw]; rfl
    omega
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ :=
    Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card {a : Fin k // word v a = i})
  have hab' : a ≠ b := fun h => hab (Subtype.ext h)
  let σ : Perm (Fin k) := Equiv.swap a b
  have hcomp : word v ∘ σ = word v := by
    ext x
    change word v (Equiv.swap a b x) = word v x
    by_cases hxa : x = a
    · subst hxa; rw [Equiv.swap_apply_left, hb, ha]
    · by_cases hxb : x = b
      · subst hxb; rw [Equiv.swap_apply_right, ha, hb]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hsign : orient p true σ = -1 := by
    unfold orient σ
    rw [ite_eq_left rfl, Perm.sign_swap hab']
    norm_num
  have h1 := htrans (word v) σ
  rw [hcomp, hsign, hbase] at h1
  norm_num at h1

theorem symColumn_true_eq_zero_of_dup {v : Occupied I k} {i : I} (h2 : 2 ≤ (v.val i).val)
    (x : Fin k → I) : symColumn p true v x = 0 := by
  unfold symColumn
  split_ifs with h1 h2'
  · exact (not_hasColumn_of_dup h2 h2').elim
  · rfl
  · rfl

theorem packed_true_eq_zero_right [Fintype I] (M : Matrix I I ℂ_[p])
    (u v : Occupied I k) {i : I} (h2 : 2 ≤ (v.val i).val) :
    packed true k M u v = 0 := by
  simp only [packed, symEval_apply]
  simp only [Matrix.mul_apply, symLift, Matrix.of_apply]
  exact Finset.sum_eq_zero fun x _ => by rw [symColumn_true_eq_zero_of_dup h2 x, mul_zero]

/-- Exterior power `packed true k M` restricted to multiplicity-free words `ExtOcc I k`. -/
def packedExt [Fintype I] (k : ℕ) (M : Matrix I I ℂ_[p]) :
    Matrix (ExtOcc I k) (ExtOcc I k) ℂ_[p] :=
  Matrix.of fun u v => packed true k M u.val v.val

theorem packedExt_mul [Fintype I] (k : ℕ) (M N : Matrix I I ℂ_[p]) :
    packedExt k (M * N) = packedExt k M * packedExt k N := by
  ext u v
  simp only [packedExt, Matrix.of_apply, Matrix.mul_apply, packed_mul]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun w : Occupied I k => ∀ i, (w.val i).val ≤ 1)]
  have hzero : ∑ w ∈ univ.filter (fun w : Occupied I k => ¬ ∀ i, (w.val i).val ≤ 1),
      packed true k M u.val w * packed true k N w v.val = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hnot := (mem_filter.mp hw).2
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    rw [packed_true_eq_zero_right M u.val w (i := i) (by omega), zero_mul]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (w : ExtOcc I k) _ => w.val) ?_ ?_ ?_ ?_
  · intro w _; exact mem_filter.mpr ⟨mem_univ _, w.property⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro w hw; exact ⟨⟨w, (mem_filter.mp hw).2⟩, mem_univ _, rfl⟩
  · intro _ _; rfl

theorem packedExt_forward [Fintype I] (k : ℕ) (M : ℕ → Matrix I I ℂ_[p]) {n : ℕ} (hn : 1 ≤ n) :
    packedExt k (forward M n) = forward (fun i => packedExt k (M i)) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · simp [h, forward]
    · rw [forward, packedExt_mul, ih (by omega), forward]

theorem packedExt_trace [Fintype I] (k : ℕ) (M : Matrix I I ℂ_[p]) :
    (packedExt k M).trace = (packed true k M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, packedExt, Matrix.of_apply]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun w : Occupied I k => ∀ i, (w.val i).val ≤ 1)]
  have hzero : ∑ w ∈ univ.filter (fun w : Occupied I k => ¬ ∀ i, (w.val i).val ≤ 1),
      packed true k M w w = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hnot := (mem_filter.mp hw).2
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact packed_true_eq_zero_right M w w (i := i) (by omega)
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (w : ExtOcc I k) _ => w.val) ?_ ?_ ?_ ?_
  · intro w _; exact mem_filter.mpr ⟨mem_univ _, w.property⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro w hw; exact ⟨⟨w, (mem_filter.mp hw).2⟩, mem_univ _, rfl⟩
  · intro _ _; rfl

theorem envelopeTheta_pack [Fintype I] [Fintype J] {θ : ℝ}
    {F : (J → ℂ_[p]) → Matrix I I ℂ_[p]} {T e : I → ℝ}
    (h : ∀ i j, EnvelopeTheta θ (fun z => F z i j) (charge p T e i j))
    (b : Bool) (k : ℕ) (u v : Occupied I k) :
    EnvelopeTheta θ (fun z => packed b k (F z) u v) (charge p (pack T) (pack e) u v) := by
  simp only [packed, symEval_apply]
  simp only [Matrix.mul_apply]
  refine EnvelopeTheta.sum univ
    (fun x z => tensorWord k (F z) (word u) x * symLift p b x v) ?_
  intro x _
  by_cases hx : occupy x = v
  · have hh := EnvelopeTheta.prod univ (fun a z => F z (word u a) (x a))
      (fun a => charge p T e (word u a) (x a)) (fun a _ => h _ _)
    rw [charge_pack p T e u v x hx] at hh
    have hs := hh.mul (EnvelopeTheta.const (J := J) (symColumn_small p b v x))
    rw [add_zero] at hs
    exact hs
  simp only [symLift, Matrix.of_apply, symColumn, ite_eq_right hx, mul_zero]
  exact EnvelopeTheta.zero θ _

theorem envelopeTheta_packExt [Fintype I] [Fintype J] {θ : ℝ}
    {F : (J → ℂ_[p]) → Matrix I I ℂ_[p]} {T e : I → ℝ}
    (h : ∀ i j, EnvelopeTheta θ (fun z => F z i j) (charge p T e i j))
    (k : ℕ) (u v : ExtOcc I k) :
    EnvelopeTheta θ (fun z => packedExt k (F z) u v)
      (charge p (fun w : ExtOcc I k => pack T w.val) (fun w : ExtOcc I k => pack e w.val) u v) :=
  envelopeTheta_pack h true k u.val v.val

/-- Exact word-weight identity with arbitrary `c > 1` and `lam > 0`. -/
theorem packed_weightC [Fintype I] {c lam : ℝ} (hc : 1 < c) (hlam : 0 < lam)
    (T e : I → ℝ) (x : Occupied I k) :
    decayC c (pack T x + pack e x) =
      lam ^ (-(k : ℤ)) * ∏ i : I, (lam * decayC c (T i + e i)) ^ (x.val i).val := by
  let w : I → ℝ := fun i => lam * decayC c (T i + e i)
  have hp := prod_frequency w (word x)
  have hw : frequency (word x) = x.val := congrArg Subtype.val (occupy_word x)
  rw [hw] at hp
  change _ = lam ^ (-(k : ℤ)) * ∏ i : I, w i ^ (x.val i).val
  rw [← hp]
  unfold pack w
  rw [← Finset.sum_add_distrib, decayC_sum hc, Finset.prod_mul_distrib, Finset.prod_const,
    card_univ, Fintype.card_fin, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero k hlam.ne')]

/-- Exterior-power Rankin bound: valid for ANY `lam > 0` with NO upper bound on `lam`! -/
theorem ext_state_weight_le [Fintype I] {c lam : ℝ} (hc : 1 < c) (hlam : 0 < lam)
    (T e : I → ℝ) (a : ℕ) :
    stateWeightC c (fun u : ExtOcc I a => pack T u.val) (fun u : ExtOcc I a => pack e u.val) ≤
      lam ^ (-(a : ℤ)) * ∏ i : I, (1 + lam * decayC c (T i + e i)) := by
  let w : I → ℝ := fun i => lam * decayC c (T i + e i)
  have hw : ∀ i, 0 ≤ w i := fun i => mul_nonneg hlam.le (decayC_pos hc _).le
  unfold stateWeightC
  simp_rw [packed_weightC hc hlam, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let emb : ExtOcc I a → I → Fin 2 := fun u i => ⟨(u.val.val i).val, Nat.lt_succ_of_le (u.property i)⟩
  have hemb_inj : Function.Injective emb := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    ext i
    exact congrArg (Fin.val : Fin 2 → ℕ) (congrFun huv i)
  have hbox := box_product emb hemb_inj (fun i (b : Fin 2) => w i ^ b.val)
    (fun i _ => pow_nonneg (hw i) _)
  refine hbox.trans_eq ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  simp [w]

/-- Symmetric-power Rankin bound: valid for ANY `0 < lam` with `lam * decayC c (T i + e i) < 1`. -/
theorem sym_state_weight_le [Fintype I] {c lam : ℝ} (hc : 1 < c) (hlam : 0 < lam)
    (T e : I → ℝ) (b : ℕ) (hsmall : ∀ i : I, lam * decayC c (T i + e i) < 1) :
    stateWeightC c (pack T : Occupied I b → ℝ) (pack e) ≤
      lam ^ (-(b : ℤ)) * ∏ i : I, (1 - lam * decayC c (T i + e i))⁻¹ := by
  let w : I → ℝ := fun i => lam * decayC c (T i + e i)
  have hw : ∀ i, 0 ≤ w i := fun i => mul_nonneg hlam.le (decayC_pos hc _).le
  unfold stateWeightC
  simp_rw [packed_weightC hc hlam, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (box_product (fun u : Occupied I b => u.val) Subtype.val_injective
    (fun i j => w i ^ j.val) (fun i _ => pow_nonneg (hw i) _)).trans ?_
  exact Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => pow_nonneg (hw i) _)
    fun i _ => by simpa only [one_div] using geom_fin (hw i) (hsmall i) (b + 1)

end ExteriorPowerRestriction

/-! ## Section 3: `LocalSystemTheta` (Without `Frame.fixed`) and Layer Products -/

section LocalSystemThetaSection

variable {p d n : ℕ} [Fact p.Prime] {J : Type} [Fintype J]

def localRateTheta (θ : ℝ) (p : ℕ) : ℝ := (1 - θ) / ((p : ℝ) - 1)

theorem gamma_param_theta {θ : ℝ} (hθ0 : 0 < θ) {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (u : Option J) :
    EnvelopeTheta θ (fun x => (dworkGamma p * c) * parEval u x) (localRateTheta θ p) := by
  have hp := sub_pos.mpr (prime_real_lower p)
  have he : orderBound (dworkGamma p * c) (1 / ((p : ℝ) - 1)) := by
    rw [orderBound, norm_mul, ← neg_div, norm_dworkGamma]
    exact mul_le_of_le_one_right (by positivity) hc
  cases u with
  | none =>
    simp only [parEval, mul_one]
    apply EnvelopeTheta.const (he.mono _)
    unfold localRateTheta
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  | some j =>
    let v : TgfqtShortProof.Lattice J := fun i => if j = i then 1 else 0
    have hv : localRateTheta θ p + costTheta θ p v = 1 / ((p : ℝ) - 1) := by
      have h : height v = 1 := by simp [v, height]
      rw [localRateTheta, costTheta, h, Nat.cast_one, mul_one]
      ring
    have h : orderBound (dworkGamma p * c) (localRateTheta θ p + costTheta θ p v) := by
      rw [hv]; exact he
    refine (EnvelopeTheta.single h).congr fun x => ?_
    simp [v, parEval, monValue, mul_comm]

def localControlTheta (θ : ℝ) (P : (J → ℂ_[p]) → (Bool → ℂ_[p]) → ℂ_[p]) (n : ℕ) : Prop :=
  ∃ B : LocalBatch p J, (∀ z x, P z x = (freeze B z).value x) ∧
    ∀ i ∈ B.s, B.v i false ≤ n * B.v i true ∧
      EnvelopeTheta θ (B.a i) (localRateTheta θ p * B.v i true)

namespace localControlTheta

variable {θ : ℝ} {P Q : (J → ℂ_[p]) → (Bool → ℂ_[p]) → ℂ_[p]}

theorem one (θ : ℝ) (n : ℕ) :
    localControlTheta θ (fun (_ : J → ℂ_[p]) (_ : Bool → ℂ_[p]) => (1 : ℂ_[p])) n := by
  refine ⟨Batch.atom 0 1, fun z x => ?_, fun i _ => ?_⟩
  · simp [freeze, Batch.map, Batch.value, Batch.atom, monValue]
  exact ⟨by simp [Batch.atom], by
    simp only [Batch.atom, Pi.zero_apply, Nat.cast_zero, mul_zero]
    exact EnvelopeTheta.one θ⟩

theorem mul (h : localControlTheta θ P n) (h' : localControlTheta θ Q n) :
    localControlTheta θ (fun z x => P z x * Q z x) n := by
  obtain ⟨A, hA, ha⟩ := h
  obtain ⟨B, hB, hb⟩ := h'
  refine ⟨A.joint B 1, fun z x => ?_, ?_⟩
  · change _ = ((freeze A z).joint (freeze B z) 1).value x
    simp [Batch.value_joint, hA, hB]
  rintro ⟨i, j⟩ hij
  obtain ⟨hi, hj⟩ := mem_product.mp hij
  obtain ⟨hi, hx⟩ := ha i hi
  obtain ⟨hj, hy⟩ := hb j hj
  simp only [Batch.joint, one_smul, Pi.add_apply, Nat.cast_add, mul_add]
  exact ⟨Nat.add_le_add hi hj, hx.mul hy⟩

theorem prod {K : Type} (s : Finset K)
    (F : K → (J → ℂ_[p]) → (Bool → ℂ_[p]) → ℂ_[p])
    (h : ∀ i ∈ s, localControlTheta θ (F i) n) :
    localControlTheta θ (fun z x => ∏ i ∈ s, F i z x) n := by
  induction s using Finset.induction_on with
  | empty => simpa using one (p := p) (J := J) θ n
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem monoTheta (hθ0 : 0 < θ) {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (u : Option J) {a : ℕ}
    (ha : a ≤ n) (N : ℕ) :
    localControlTheta θ (fun z x => cutTheta p N (c * parEval u z * x true * x false ^ a)) n := by
  let B : LocalBatch p J := ⟨ℕ, range N, localControl.atomCoeff c u, fun k => k • localControl.xyDegree a⟩
  refine ⟨B, fun z x => ?_, ?_⟩
  · unfold cutTheta
    apply Finset.sum_congr rfl
    intro k _
    exact localControl.atomCoeff_term c u a k z x
  intro k _
  refine ⟨?_, ?_⟩
  · change (k • localControl.xyDegree a) false ≤ n * (k • localControl.xyDegree a) true
    simp only [Pi.smul_apply, smul_eq_mul, localControl.xyDegree, Bool.false_eq_true, ite_false,
      ite_true, mul_one]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ha
  · change EnvelopeTheta θ (localControl.atomCoeff c u k)
      (localRateTheta θ p * ((k • localControl.xyDegree a) true : ℕ))
    have he : (k • localControl.xyDegree a) true = k := by simp [localControl.xyDegree]
    rw [he]
    have hh := ((gamma_param_theta hθ0 hc u).pow k).scale
      (orderBound.at_zero (norm_artinHasseCoeff_le_one (p := p) k))
    rw [zero_add] at hh
    exact hh

end localControlTheta

theorem family_step_good_theta (P : Family p d J n) {θ : ℝ} (hθ0 : 0 < θ) (N : ℕ) (b : ZMod d) :
    localControlTheta θ (P.step N b) n := by
  unfold Family.step
  refine localControlTheta.prod P.u (fun i z x => cutTheta p N ((allLift (P.c i)) ^ (p ^ b.val) *
    parEval (P.par i) z * x true * x false ^ (P.a i))) ?_
  intro i hi
  apply localControlTheta.monoTheta hθ0 _ _ (P.bound i hi)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _)

def axisHeightTheta (θ : ℝ) (v : TgfqtShortProof.Lattice Bool) : ℝ := (1 - θ) * (v true : ℝ)

theorem axis_charge_theta (θ : ℝ) {i j v : TgfqtShortProof.Lattice Bool} (h : p • i = j + v) :
    localRateTheta θ p * v true =
      ((p : ℝ) * axisHeightTheta θ i - axisHeightTheta θ j) / ((p : ℝ) - 1) := by
  have he := congrFun h true
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at he
  have hr : (p : ℝ) * i true = (j true : ℝ) + v true := by exact_mod_cast he
  have hp := sub_pos.mpr (prime_real_lower p)
  rw [localRateTheta, axisHeightTheta, axisHeightTheta]
  field_simp
  rw [show (v true : ℝ) = (p : ℝ) * (i true : ℝ) - (j true : ℝ) by linarith]

structure FrameTheta (p d : ℕ) [Fact p.Prime] (J I : Type) [Fintype J] (θ : ℝ) where
  op : ZMod d → (J → ℂ_[p]) → Matrix I I ℂ_[p]
  T : I → ℝ
  e : I → ℝ
  level : ∀ b i j, EnvelopeTheta θ (fun z => op b z i j) (charge p T e i j)

namespace FrameTheta

variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] {θ : ℝ}
variable (F : FrameTheta p d J I θ) (G : FrameTheta p d J H θ)

def period (s : ℕ) (x : J → FExt p d s) : Matrix I I ℂ_[p] :=
  forward (fun k => F.op k (fun j => allLift (x j) ^ (p ^ k))) (d * s)

theorem period_rep {s : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) (t : J → FExt p d s) (j : ℕ) :
    forward (fun k => F.op k (fun i => allLift (t i) ^ (p ^ k))) (d * (s * j)) =
      F.period s t ^ j := by
  rw [← Nat.mul_assoc]
  apply forward_rep
  intro k
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  exact congrArg (F.op k) (LocalSystem.lift_period hs hd t k)

def plus : FrameTheta p d J (I ⊕ H) θ where
  op b z := Matrix.fromBlocks (F.op b z) 0 0 (G.op b z)
  T := Sum.elim F.T G.T
  e := Sum.elim F.e G.e
  level := by
    rintro b (i | i) (j | j)
    · exact F.level b i j
    · exact EnvelopeTheta.zero θ _
    · exact EnvelopeTheta.zero θ _
    · exact G.level b i j

theorem plus_trace {s : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) (x : J → FExt p d s) (j : ℕ) :
    (((F.plus G).period s x) ^ j).trace =
      ((F.period s x) ^ j).trace + ((G.period s x) ^ j).trace := by
  rw [← period_rep _ hs hd, ← period_rep _ hs hd, ← period_rep _ hs hd]
  simp only [plus, Frame.forward_plus, Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

/-- Exterior-restricted `twinExt`: `packedExt a (F.op) ⊗ₖ packed false b (G.op)`. -/
def twinExt (a b : ℕ) (u : ZMod d) (z : J → ℂ_[p]) :
    Matrix (ExtOcc I a × Occupied H b) (ExtOcc I a × Occupied H b) ℂ_[p] :=
  packedExt a (F.op u z) ⊗ₖ packed false b (G.op u z)

theorem twinExt_level (a b : ℕ) (u : ZMod d) (x y : ExtOcc I a × Occupied H b) :
    EnvelopeTheta θ (fun z => F.twinExt G a b u z x y)
      (charge p
        (pairSum (fun w : ExtOcc I a => pack F.T w.val) (pack G.T))
        (pairSum (fun w : ExtOcc I a => pack F.e w.val) (pack G.e)) x y) := by
  rw [charge_pair]
  exact (envelopeTheta_packExt (F.level u) a x.1 y.1).mul
    (envelopeTheta_pack (G.level u) false b x.2 y.2)

theorem twinExt_eval [NeZero d] (a b s : ℕ) (hs : 1 ≤ s) :
    paramTrace (F.twinExt G a b) s = ∑ x : J → FExt p d s,
      (packed true a (F.period s x)).trace * (packed false b (G.period s x)).trace := by
  unfold paramTrace
  refine sum_congr rfl fun x _ => ?_
  have hp := Nat.mul_pos (NeZero.pos d) hs
  simp only [period, twinExt, forward_kron, Matrix.trace_kronecker]
  rw [← packedExt_forward a _ hp, ← packed_forward false b _ hp, packedExt_trace]

end FrameTheta

structure LocalSystemTheta (p d : ℕ) [Fact p.Prime] (J : Type) [Fintype J] (n : ℕ) (θ : ℝ) where
  m : ℕ
  B : ZMod d → LocalBatch p J
  fits : ∀ b, (B b).fits (wedge n m)
  level : ∀ b i, i ∈ (B b).s → EnvelopeTheta θ ((B b).a i) (localRateTheta θ p * (B b).v i true)

theorem family_system_theta [NeZero d] (P : Family p d J n) {θ : ℝ} (hθ0 : 0 < θ) (N : ℕ) :
    ∃ S : LocalSystemTheta p d J n θ, ∀ b z x, P.step N b z x = (freeze (S.B b) z).value x := by
  have hh := family_step_good_theta P hθ0 N
  unfold localControlTheta at hh
  choose B he h using hh
  obtain ⟨m, hm⟩ := finite_bound B
  exact ⟨⟨m, B, fun b i hi => ⟨(h b i hi).1, (hm b i hi).2⟩, fun b i hi => (h b i hi).2⟩, he⟩

namespace LocalSystemTheta

variable {θ : ℝ} (S : LocalSystemTheta p d J n θ)

abbrev Index (A : Finset Bool) := ↥((wedge n S.m).window A)

def rawOp (A : Finset Bool) (b : ZMod d) (z : J → ℂ_[p]) :
    Matrix (S.Index A) (S.Index A) ℂ_[p] :=
  Batch.transfer (wedge n S.m) A p (freeze (S.B b) z)

theorem entry_level (A : Finset Bool) (b : ZMod d) (i j : S.Index A) :
    EnvelopeTheta θ (fun z => S.rawOp A b z i j)
      (((p : ℝ) * axisHeightTheta θ i.val - axisHeightTheta θ j.val) / ((p : ℝ) - 1)) := by
  let B := S.B b
  refine EnvelopeTheta.sum B.s (fun u z =>
    if p • i.val = j.val + B.v u then B.a u z else 0) ?_
  intro u hu
  by_cases h : p • i.val = j.val + B.v u
  · simp only [ite_eq_left h, ← axis_charge_theta θ h]
    exact S.level b u hu
  simp only [ite_eq_right h]
  exact EnvelopeTheta.zero θ _

def region (A : Finset Bool) : FrameTheta p d J (S.Index A) θ where
  op b z := axisFactor p A • S.rawOp A b z
  T i := axisHeightTheta θ i.val
  e _ := axisCost A
  level b i j := (S.entry_level A b i j).scale (axis_order p A)

def maskResult (A : Finset Bool) {s : ℕ} (t : J → FExt p d s) (j : ℕ) : ℂ_[p] :=
  (((S.region A).period s t) ^ j).trace

theorem region_trace (hd : 1 ≤ d) {s : ℕ} (hs : 1 ≤ s) (A : Finset Bool)
    (t : J → FExt p d s) (j : ℕ) :
    S.maskResult A t j =
      axisFactor p A ^ (d * (s * j)) *
        (forward (fun k => S.rawOp A k (fun i => allLift (t i) ^ (p ^ k))) (d * (s * j))).trace := by
  rw [maskResult, ← FrameTheta.period_rep _ hs hd]
  simp only [region, forward_smul, Matrix.trace_smul, smul_eq_mul]

theorem mask_formula (hd : 1 ≤ d) {s : ℕ} (hs : 1 ≤ s) {j : ℕ} (hj : 1 ≤ j)
    (P : Family p d J n) {N : ℕ} (he : ∀ b z x, P.step N b z x = (freeze (S.B b) z).value x)
    (t : J → FExt p d s) :
    P.approx N t j = ∑ A : Finset Bool, (-1 : ℂ_[p]) ^ A.card * S.maskResult A t j := by
  let B := fun k : ℕ => freeze (S.B k) (fun i => allLift (t i) ^ (p ^ k))
  have hb : ∀ k, (B k).fits (wedge n S.m) := fun k => S.fits k
  have h := Batch.sum_forward (p := p) hd (Nat.mul_pos hs hj) hb
  dsimp only [B] at h
  unfold Family.approx
  simp only [he]
  have hv : ∀ (X : Type) (t u : Fintype X) (f : X → ℂ_[p]), (∑ x ∈ @univ X t, f x) =
      ∑ x ∈ @univ X u, f x := by
    intro X t u f; rw [Subsingleton.elim t u]
  refine Eq.trans (congrArg (fun a => ((p : ℂ_[p]) ^ (d * (s * j)))⁻¹ * a)
    ((hv _ _ _ _).trans h)) ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [S.region_trace hd hs, mask_scale]
  rfl

/-- Positive frame (`A = ∅ ⊕ A = univ`), with `T + e ≥ -θ`. -/
def positive := (S.region ∅).plus (S.region univ)

/-- Negative frame WITHOUT `Frame.fixed` (`A = {false} ⊕ A = {true}`), with `T + e ≥ 1 - θ`! -/
def negative0 := (S.region {false}).plus (S.region {true})

theorem positive_low (hθ0 : 0 < θ) (hθ1 : θ < 1) (i : S.Index ∅ ⊕ S.Index univ) :
    -θ ≤ S.positive.T i + S.positive.e i := by
  cases i with
  | inl v =>
    simp only [positive, FrameTheta.plus, Sum.elim_inl, region, axisHeightTheta, axisCost,
      card_empty, Nat.cast_zero, sub_zero]
    have h1 : 0 ≤ (1 - θ) * (v.val true : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  | inr v =>
    simp only [positive, FrameTheta.plus, Sum.elim_inr, region, axisHeightTheta, axisCost,
      card_univ, Fintype.card_bool, Nat.cast_ofNat]
    have hp : (1 : ℝ) ≤ (v.val true : ℝ) := by
      exact_mod_cast (in_window.mp v.property).2.2 true (mem_univ _)
    nlinarith

theorem negative0_low (hθ1 : θ < 1) (i : S.Index {false} ⊕ S.Index {true}) :
    1 - θ ≤ S.negative0.T i + S.negative0.e i := by
  cases i with
  | inl v =>
    simp only [negative0, FrameTheta.plus, Sum.elim_inl, region, axisHeightTheta, axisCost,
      card_singleton, Nat.cast_one, sub_self, add_zero]
    have hok : v.val false ≤ n * v.val true := (in_window.mp v.property).1
    have hpos_f : 0 < v.val false := (in_window.mp v.property).2.2 false (mem_singleton_self _)
    have hpos_t : 1 ≤ v.val true := by
      by_contra h0
      have : v.val true = 0 := by omega
      rw [this, mul_zero] at hok
      omega
    have hp : (1 : ℝ) ≤ (v.val true : ℝ) := by exact_mod_cast hpos_t
    nlinarith
  | inr v =>
    simp only [negative0, FrameTheta.plus, Sum.elim_inr, region, axisHeightTheta, axisCost,
      card_singleton, Nat.cast_one, sub_self, add_zero]
    have hpos_t : 1 ≤ v.val true := (in_window.mp v.property).2.2 true (mem_singleton_self _)
    have hp : (1 : ℝ) ≤ (v.val true : ℝ) := by exact_mod_cast hpos_t
    nlinarith

/-- Zeta series directly approximating `signs(f)` (without the `(1 - T)⁻¹` factor from `Frame.fixed`). -/
def signsSeries {s : ℕ} (t : J → FExt p d s) : PS ℂ_[p] :=
  rootSeries (S.positive.period s t) (S.negative0.period s t)

theorem signsSeries_good (hd : 1 ≤ d) {s : ℕ} (hs : 1 ≤ s)
    (P : Family p d J n) {N : ℕ} (he : ∀ b z x, P.step N b z x = (freeze (S.B b) z).value x)
    (t : J → FExt p d s) :
    IsZeta (fun j => -P.approx N t j) (S.signsSeries t) := by
  apply (rootSeries_zeta _ _).alter
  intro j hj
  rw [S.mask_formula hd hs hj P he, four_signs fun A => S.maskResult A t j]
  simp only [positive, negative0, FrameTheta.plus_trace _ _ hs hd, maskResult]
  ring

end LocalSystemTheta

/-! ### Exact Layer Product Bounds (`posExp`, `negExp`, `posConst`, `negConst`) -/

section LayerProductBounds

theorem layer_empty_of_false {n m : ℕ} {A : Finset Bool} (hA : false ∈ A) :
    layer n m A 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hw, ht0⟩ := mem_filter.mp hv
  have hok : v false ≤ n * v true := (in_window.mp hw).1
  have hpos : 0 < v false := (in_window.mp hw).2.2 false hA
  rw [ht0, mul_zero] at hok
  omega

theorem layer_empty_of_true {n m : ℕ} {A : Finset Bool} (hA : true ∈ A) :
    layer n m A 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hw, ht0⟩ := mem_filter.mp hv
  have hpos : 0 < v true := (in_window.mp hw).2.2 true hA
  omega

theorem layer_card_of_false {n m : ℕ} {A : Finset Bool} (hA : false ∈ A) (k : ℕ) :
    (layer n m A k).card ≤ n * k := by
  have hcard : (Finset.Icc 1 (n * k)).card = n * k := by simp
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun v => v false)
  · intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    have hok : v false ≤ n * v true := (in_window.mp h1).1
    have hpos : 0 < v false := (in_window.mp h1).2.2 false hA
    exact mem_Icc.mpr ⟨hpos, by rwa [h2] at hok⟩
  · intro v hv w hw h
    ext b
    cases b with
    | false => exact h
    | true => exact (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm

theorem geom_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∑ k ∈ range m, r ^ k) ≤ 1 / (1 - r) := by
  simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hr0 hr1

theorem linear_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∑ k ∈ range m, ((k : ℝ) + 1) * r ^ k) ≤ 1 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have htel : ∀ t : ℕ, (1 - r) * (∑ k ∈ range t, ((k : ℝ) + 1) * r ^ k) =
      (∑ k ∈ range t, r ^ k) - (t : ℝ) * r ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ (fun k => ((k : ℝ) + 1) * r ^ k), mul_add, ih,
        sum_range_succ (fun k => r ^ k), Nat.cast_succ, pow_succ]
      ring
  have hstep : (1 - r) * (∑ k ∈ range m, ((k : ℝ) + 1) * r ^ k) ≤ ∑ k ∈ range m, r ^ k := by
    rw [htel m]
    have : 0 ≤ (m : ℝ) * r ^ m := by positivity
    linarith
  have h2 := hstep.trans (geom_sum_range_le hr0 hr1 m)
  rw [mul_comm] at h2
  rw [le_div_iff₀ (sq_pos_of_pos h1r), sq, ← mul_assoc]
  exact (le_div_iff₀ h1r).mp h2

theorem shifted3_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∑ k ∈ range m, ((k : ℝ) + 3) * r ^ k) ≤ (3 - 2 * r) / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsplit : (∑ k ∈ range m, ((k : ℝ) + 3) * r ^ k) =
      (∑ k ∈ range m, ((k : ℝ) + 1) * r ^ k) + 2 * (∑ k ∈ range m, r ^ k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  have h1 := linear_geom_sum_le hr0 hr1 m
  have h2 := geom_sum_range_le hr0 hr1 m
  calc
    (∑ k ∈ range m, ((k : ℝ) + 1) * r ^ k) + 2 * (∑ k ∈ range m, r ^ k)
      ≤ 1 / (1 - r) ^ 2 + 2 * (1 / (1 - r)) := by linarith
    _ = (3 - 2 * r) / (1 - r) ^ 2 := by field_simp [h1r.ne']; ring

def posExp (x y lam : ℝ) : ℝ :=
  Real.log (1 + lam * x) + 2 * Real.log (1 + lam * x / y) +
    lam * x * (3 * y - 2) / (y * (y - 1) ^ 2) + lam / (x * (y - 1) ^ 2)

def negExp (y lam : ℝ) : ℝ :=
  -2 * Real.log (1 - lam / y) - 4 * Real.log (1 - lam / y ^ 2) +
    (2 * lam * (3 * y - 2) / (y ^ 2 * (y - 1) ^ 2)) / (1 - lam / y ^ 3)

def posConst (x y lam : ℝ) : ℝ :=
  Real.log (1 + lam / (x * y)) + lam / (x * y * (y - 1))

def negConst (y lam : ℝ) : ℝ :=
  -Real.log (1 - lam / y) - Real.log (1 - lam / y ^ 2) +
    (lam / (y ^ 2 * (y - 1))) / (1 - lam / y ^ 3)

def sharpWeightConst (x y lam : ℝ) : ℝ :=
  Real.exp (posConst x y lam + negConst y lam)

def sharpWeightExp (x y lam : ℝ) : ℝ :=
  posExp x y lam + negExp y lam

theorem neg_log_one_sub_le {u M : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) (hM1 : M < 1) :
    -Real.log (1 - u) ≤ u / (1 - M) := by
  have hu1 : 0 < 1 - u := by linarith
  have hM0 : 0 < 1 - M := by linarith
  have h1 : -Real.log (1 - u) = Real.log ((1 - u)⁻¹) := by rw [Real.log_inv]
  rw [h1]
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu1)
  have h3 : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [hu1.ne']; ring
  rw [h3] at h2
  exact h2.trans (div_le_div_of_nonneg_left hu0 hM0 (by linarith))

theorem fiberwise_window_sum {n m : ℕ} (A : Finset Bool) (f : TgfqtShortProof.Lattice Bool → ℝ) :
    (∑ v ∈ (wedge n m).window A, f v) = ∑ k ∈ range (m + 1), ∑ v ∈ layer n m A k, f v := by
  have hmaps : ∀ v ∈ (wedge n m).window A, v true ∈ range (m + 1) := by
    intro v hv
    have hx : v true ≤ height v := single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ _)
    exact mem_range.mpr (Nat.lt_succ_of_le (hx.trans (in_window.mp hv).2.1))
  exact (Finset.sum_fiberwise_of_maps_to hmaps f).symm

/-- Exact upper bound on `∏ (1 + lam * c^{-(T+e)})` over `S.positive`. -/
theorem positive_prod_le {θ c lam : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 1 < c) (hlam : 0 < lam)
    (S : LocalSystemTheta p d J n θ) :
    (∏ i : S.Index ∅ ⊕ S.Index univ,
      (1 + lam * decayC c (S.positive.T i + S.positive.e i))) ≤
      Real.exp (posConst (c ^ θ) (c ^ (1 - θ)) lam +
        (n : ℝ) * posExp (c ^ θ) (c ^ (1 - θ)) lam) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  set x : ℝ := c ^ θ
  set y : ℝ := c ^ (1 - θ)
  have hx1 : 1 < x := Real.one_lt_rpow hc hθ0
  have hy1 : 1 < y := Real.one_lt_rpow hc (sub_pos.mpr hθ1)
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hxy : x * y = c := by
    unfold x y; rw [← Real.rpow_add hc0, add_sub_cancel, Real.rpow_one]
  have hy_inv_lt1 : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
  have hy_inv_nn : 0 ≤ y⁻¹ := inv_nonneg.mpr hy0.le
  have hpos_all : ∀ i, 0 < 1 + lam * decayC c (S.positive.T i + S.positive.e i) :=
    fun i => by have := decayC_pos hc (S.positive.T i + S.positive.e i); positivity
  rw [← Real.log_le_log_iff (Finset.prod_pos fun i _ => hpos_all i) (Real.exp_pos _),
    Real.log_exp, Real.log_prod fun i _ => (hpos_all i).ne', Fintype.sum_sum_type]
  -- Part 1: `A = ∅`
  have h0_eq (v : TgfqtShortProof.Lattice Bool) :
      decayC c (axisHeightTheta θ v + axisCost ∅) = (x * y)⁻¹ * y⁻¹ ^ (v true) := by
    rw [axisHeightTheta, axisCost, card_empty, Nat.cast_zero, sub_zero, decayC_add hc,
      decayC_mul hc]
    have hd1 : decayC c 1 = (x * y)⁻¹ := by unfold decayC; rw [Real.rpow_neg_one, hxy]
    have hdy : decayC c (1 - θ) = y⁻¹ := by unfold decayC y; rw [Real.rpow_neg hc0.le]
    rw [hdy, hd1, mul_comm]
  have hsum_empty :
      (∑ v : S.Index ∅, Real.log (1 + lam * decayC c (S.positive.T (Sum.inl v) + S.positive.e (Sum.inl v)))) ≤
        posConst x y lam + (n : ℝ) * (lam / (x * (y - 1) ^ 2)) := by
    simp only [LocalSystemTheta.positive, FrameTheta.plus, Sum.elim_inl, LocalSystemTheta.region]
    rw [← Finset.sum_subtype ((wedge n S.m).window ∅) (fun _ => Iff.rfl)
      (f := fun v => Real.log (1 + lam * decayC c (axisHeightTheta θ v + axisCost ∅)))]
    rw [fiberwise_window_sum, sum_range_succ']
    -- k = 0 term
    have hk0 : (∑ v ∈ layer n S.m ∅ 0,
        Real.log (1 + lam * decayC c (axisHeightTheta θ v + axisCost ∅))) ≤
        Real.log (1 + lam / (x * y)) := by
      have hcard0 : ((layer n S.m ∅ 0).card : ℝ) ≤ 1 := by
        exact_mod_cast (by simpa using layer_card n S.m ∅ 0 : (layer n S.m ∅ 0).card ≤ 1)
      have hval : ∀ v ∈ layer n S.m ∅ 0,
          Real.log (1 + lam * decayC c (axisHeightTheta θ v + axisCost ∅)) =
            Real.log (1 + lam / (x * y)) := fun v hv => by
        rw [h0_eq, (mem_filter.mp hv).2, pow_zero, mul_one, div_eq_mul_inv]
      rw [Finset.sum_congr rfl hval, sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) hcard0
    -- k ≥ 1 terms
    have hk_pos : (∑ k ∈ range S.m, ∑ v ∈ layer n S.m ∅ (k + 1),
        Real.log (1 + lam * decayC c (axisHeightTheta θ v + axisCost ∅))) ≤
        lam / (x * y * (y - 1)) + (n : ℝ) * (lam / (x * (y - 1) ^ 2)) := by
      have hterm : ∀ k ∈ range S.m,
          (∑ v ∈ layer n S.m ∅ (k + 1),
            Real.log (1 + lam * decayC c (axisHeightTheta θ v + axisCost ∅))) ≤
            (lam / (x * y ^ 2)) * (y⁻¹ ^ k) + (n : ℝ) * (lam / (x * y ^ 2)) * (((k : ℝ) + 1) * y⁻¹ ^ k) := by
        intro k _
        have hlog_le : ∀ v ∈ layer n S.m ∅ (k + 1),
            Real.log (1 + lam * decayC c (axisHeightTheta θ v + axisCost ∅)) ≤
              (lam / (x * y ^ 2)) * y⁻¹ ^ k := fun v hv => by
          rw [h0_eq, (mem_filter.mp hv).2]
          refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
          rw [add_sub_cancel_left, pow_succ']
          field_simp [hx0.ne', hy0.ne']
        refine (Finset.sum_le_sum hlog_le).trans ?_
        rw [sum_const, nsmul_eq_mul]
        have hcard : ((layer n S.m ∅ (k + 1)).card : ℝ) ≤ (n : ℝ) * ((k : ℝ) + 1) + 1 := by
          exact_mod_cast layer_card n S.m ∅ (k + 1)
        have hnn : 0 ≤ (lam / (x * y ^ 2)) * y⁻¹ ^ k := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hcard hnn]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 := geom_sum_range_le hy_inv_nn hy_inv_lt1 S.m
      have h2 := linear_geom_sum_le hy_inv_nn hy_inv_lt1 S.m
      have hsub_ne : y - 1 ≠ 0 := (sub_pos.mpr hy1).ne'
      have hinv1 : 1 / (1 - y⁻¹) = y / (y - 1) := by field_simp [hy0.ne', hsub_ne]
      have hinv2 : 1 / (1 - y⁻¹) ^ 2 = y ^ 2 / (y - 1) ^ 2 := by field_simp [hy0.ne', hsub_ne]
      have ha : (lam / (x * y ^ 2)) * (∑ k ∈ range S.m, y⁻¹ ^ k) ≤ lam / (x * y * (y - 1)) := by
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
        rw [hinv1]; field_simp [hx0.ne', hy0.ne', hsub_ne]
      have hb : (n : ℝ) * (lam / (x * y ^ 2)) * (∑ k ∈ range S.m, ((k : ℝ) + 1) * y⁻¹ ^ k) ≤
          (n : ℝ) * (lam / (x * (y - 1) ^ 2)) := by
        refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
        rw [hinv2]; field_simp [hx0.ne', hy0.ne', hsub_ne]
      linarith
    unfold posConst
    linarith
  -- Part 2: `A = univ`
  have hu_eq (v : TgfqtShortProof.Lattice Bool) (hv : 1 ≤ v true) :
      decayC c (axisHeightTheta θ v + axisCost univ) = x * y⁻¹ ^ (v true - 1) := by
    rw [axisHeightTheta, axisCost, card_univ, Fintype.card_bool, Nat.cast_ofNat]
    have hsub : ((1 - θ) * (v true : ℝ) + (1 - 2)) = -θ + (1 - θ) * ((v true - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hv, Nat.cast_one]; ring
    rw [hsub, decayC_add hc, decayC_mul hc]
    have hdx : decayC c (-θ) = x := by unfold decayC x; rw [neg_neg]
    have hdy : decayC c (1 - θ) = y⁻¹ := by unfold decayC y; rw [Real.rpow_neg hc0.le]
    rw [hdx, hdy]
  have hsum_univ :
      (∑ v : S.Index univ, Real.log (1 + lam * decayC c (S.positive.T (Sum.inr v) + S.positive.e (Sum.inr v)))) ≤
        (n : ℝ) * (Real.log (1 + lam * x) + 2 * Real.log (1 + lam * x / y) +
          lam * x * (3 * y - 2) / (y * (y - 1) ^ 2)) := by
    simp only [LocalSystemTheta.positive, FrameTheta.plus, Sum.elim_inr, LocalSystemTheta.region]
    rw [← Finset.sum_subtype ((wedge n S.m).window univ) (fun _ => Iff.rfl)
      (f := fun v => Real.log (1 + lam * decayC c (axisHeightTheta θ v + axisCost univ)))]
    rw [fiberwise_window_sum]
    have hterm_k (k : ℕ) :
        (∑ v ∈ layer n S.m univ k,
          Real.log (1 + lam * decayC c (axisHeightTheta θ v + axisCost univ))) ≤
          if k = 0 then 0
          else if k = 1 then (n : ℝ) * Real.log (1 + lam * x)
          else if k = 2 then (n : ℝ) * (2 * Real.log (1 + lam * x / y))
          else (n : ℝ) * (lam * x / y ^ 2) * (((k - 3 : ℕ) : ℝ) + 3) * y⁻¹ ^ (k - 3) := by
      by_cases hk0 : k = 0
      · subst hk0; rw [layer_empty_of_true (mem_univ true), sum_empty]; simp
      have hk1_le : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hcard : ((layer n S.m univ k).card : ℝ) ≤ (n : ℝ) * (k : ℝ) := by
        exact_mod_cast layer_card_of_false (mem_univ false) k
      have hval : ∀ v ∈ layer n S.m univ k,
          Real.log (1 + lam * decayC c (axisHeightTheta θ v + axisCost univ)) =
            Real.log (1 + lam * (x * y⁻¹ ^ (k - 1))) := fun v hv => by
        have ht := (mem_filter.mp hv).2
        rw [hu_eq v (by omega), ht]
      rw [Finset.sum_congr rfl hval, sum_const, nsmul_eq_mul]
      by_cases hk1 : k = 1
      · subst hk1
        simp only [one_ne_zero, ↓reduceIte, tsub_self, pow_zero, mul_one, Nat.cast_one, mul_one] at hcard ⊢
        exact mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
      by_cases hk2 : k = 2
      · subst hk2
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceSub, pow_one,
          Nat.cast_ofNat] at hcard ⊢
        have heq : 1 + lam * (x * y⁻¹) = 1 + lam * x / y := by rw [div_eq_mul_inv, mul_assoc]
        rw [heq]
        have hnn : 0 ≤ Real.log (1 + lam * x / y) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
        nlinarith [mul_le_mul_of_nonneg_right hcard hnn]
      simp only [hk0, hk1, hk2, ↓reduceIte]
      have hk3 : 3 ≤ k := by omega
      have hlog_le : Real.log (1 + lam * (x * y⁻¹ ^ (k - 1))) ≤
          (lam * x / y ^ 2) * y⁻¹ ^ (k - 3) := by
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
        rw [add_sub_cancel_left, show k - 1 = (k - 3) + 2 by omega, pow_add, pow_two]
        field_simp [hy0.ne']
      have hk_cast : (k : ℝ) = ((k - 3 : ℕ) : ℝ) + 3 := by
        exact_mod_cast (show k = (k - 3) + 3 by omega)
      calc
        ((layer n S.m univ k).card : ℝ) * Real.log (1 + lam * (x * y⁻¹ ^ (k - 1)))
          ≤ ((n : ℝ) * (k : ℝ)) * ((lam * x / y ^ 2) * y⁻¹ ^ (k - 3)) :=
            mul_le_mul hcard hlog_le (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)
        _ = (n : ℝ) * (lam * x / y ^ 2) * (((k - 3 : ℕ) : ℝ) + 3) * y⁻¹ ^ (k - 3) := by
            rw [hk_cast]; ring
    refine (Finset.sum_le_sum fun k _ => hterm_k k).trans ?_
    have hsplit : ∀ M : ℕ,
        (∑ k ∈ range (M + 1),
          (if k = 0 then (0 : ℝ)
           else if k = 1 then (n : ℝ) * Real.log (1 + lam * x)
           else if k = 2 then (n : ℝ) * (2 * Real.log (1 + lam * x / y))
           else (n : ℝ) * (lam * x / y ^ 2) * (((k - 3 : ℕ) : ℝ) + 3) * y⁻¹ ^ (k - 3))) ≤
          (n : ℝ) * (Real.log (1 + lam * x) + 2 * Real.log (1 + lam * x / y) +
            lam * x * (3 * y - 2) / (y * (y - 1) ^ 2)) := by
      intro M
      have hnn1 : 0 ≤ (n : ℝ) * Real.log (1 + lam * x) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
      have hnn2 : 0 ≤ (n : ℝ) * (2 * Real.log (1 + lam * x / y)) :=
        mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
      have hnn3 : 0 ≤ (n : ℝ) * (lam * x * (3 * y - 2) / (y * (y - 1) ^ 2)) := by
        have : 0 < 3 * y - 2 := by linarith
        positivity
      rcases M with _ | (_ | (_ | M'))
      · simp; linarith
      · rw [sum_range_succ, sum_range_one]; simp; linarith
      · rw [sum_range_succ, sum_range_succ, sum_range_one]; simp; linarith
      · rw [sum_range_succ', sum_range_succ', sum_range_succ']
        have htail :
            (∑ k ∈ range (M' + 1),
              (n : ℝ) * (lam * x / y ^ 2) * ((k : ℝ) + 3) * y⁻¹ ^ k) ≤
              (n : ℝ) * (lam * x * (3 * y - 2) / (y * (y - 1) ^ 2)) := by
          have hrew : (∑ k ∈ range (M' + 1),
              (n : ℝ) * (lam * x / y ^ 2) * ((k : ℝ) + 3) * y⁻¹ ^ k) =
              ((n : ℝ) * (lam * x / y ^ 2)) * ∑ k ∈ range (M' + 1), ((k : ℝ) + 3) * y⁻¹ ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hrew]
          refine (mul_le_mul_of_nonneg_left (shifted3_geom_sum_le hy_inv_nn hy_inv_lt1 _)
            (by positivity)).trans_eq ?_
          have hsub_ne : y - 1 ≠ 0 := (sub_pos.mpr hy1).ne'
          field_simp [hy0.ne', hsub_ne]
        have hsimp : (∑ k ∈ range (M' + 1),
            if k + 1 + 1 + 1 = 0 then (0 : ℝ)
            else if k + 1 + 1 + 1 = 1 then (n : ℝ) * Real.log (1 + lam * x)
            else if k + 1 + 1 + 1 = 2 then (n : ℝ) * (2 * Real.log (1 + lam * x / y))
            else (n : ℝ) * (lam * x / y ^ 2) * (((k + 1 + 1 + 1 - 3 : ℕ) : ℝ) + 3) *
              y⁻¹ ^ (k + 1 + 1 + 1 - 3)) =
            ∑ k ∈ range (M' + 1), (n : ℝ) * (lam * x / y ^ 2) * ((k : ℝ) + 3) * y⁻¹ ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have h0 : k + 1 + 1 + 1 ≠ 0 := by omega
          have h1 : k + 1 + 1 + 1 ≠ 1 := by omega
          have h2 : k + 1 + 1 + 1 ≠ 2 := by omega
          have h3 : k + 1 + 1 + 1 - 3 = k := by omega
          simp only [h0, h1, h2, h3, ↓reduceIte]
        rw [hsimp]
        simp only [↓reduceIte, zero_add, one_ne_zero, Nat.add_eq_left, Nat.reduceEqDiff]
        linarith
    exact hsplit S.m
  unfold posExp
  linarith

/-- Exact upper bound on `∏ (1 - lam * c^{-(T+e)})⁻¹` over `S.negative0` (NO `Frame.fixed`!). -/
theorem negative0_prod_le {θ c lam : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 1 < c)
    (hlam0 : 0 < lam) (hlam_lt : lam < c ^ (1 - θ))
    (S : LocalSystemTheta p d J n θ) :
    (∏ i : S.Index {false} ⊕ S.Index {true},
      (1 - lam * decayC c (S.negative0.T i + S.negative0.e i))⁻¹) ≤
      Real.exp (negConst (c ^ (1 - θ)) lam + (n : ℝ) * negExp (c ^ (1 - θ)) lam) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  set y : ℝ := c ^ (1 - θ)
  have hy1 : 1 < y := Real.one_lt_rpow hc (sub_pos.mpr hθ1)
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hy_inv_lt1 : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
  have hy_inv_nn : 0 ≤ y⁻¹ := inv_nonneg.mpr hy0.le
  have hly1 : lam / y < 1 := (div_lt_one hy0).mpr hlam_lt
  have hly2 : lam / y ^ 2 < 1 := by
    have : y ≤ y ^ 2 := by nlinarith
    exact (div_lt_one (by positivity)).mpr (hlam_lt.trans_le this)
  have hly3 : lam / y ^ 3 < 1 := by
    have : y ≤ y ^ 3 := by nlinarith
    exact (div_lt_one (by positivity)).mpr (hlam_lt.trans_le this)
  have hsmall_neg : ∀ i, lam * decayC c (S.negative0.T i + S.negative0.e i) < 1 := fun i => by
    have hlow := S.negative0_low hθ1 i
    have hdec : decayC c (S.negative0.T i + S.negative0.e i) ≤ y⁻¹ := by
      have : decayC c (1 - θ) = y⁻¹ := by unfold decayC y; rw [Real.rpow_neg hc0.le]
      rw [← this]
      exact decayC_antitone hc hlow
    have hmul : lam * decayC c (S.negative0.T i + S.negative0.e i) ≤ lam / y := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hdec hlam0.le
    exact hmul.trans_lt hly1
  have hpos_all : ∀ i, 0 < (1 - lam * decayC c (S.negative0.T i + S.negative0.e i))⁻¹ :=
    fun i => inv_pos.mpr (sub_pos.mpr (hsmall_neg i))
  rw [← Real.log_le_log_iff (Finset.prod_pos fun i _ => hpos_all i) (Real.exp_pos _),
    Real.log_exp, Real.log_prod fun i _ => (hpos_all i).ne', Fintype.sum_sum_type]
  have h1_eq (A : Finset Bool) (hA : A.card = 1) (v : TgfqtShortProof.Lattice Bool) :
      decayC c (axisHeightTheta θ v + axisCost A) = y⁻¹ ^ (v true) := by
    rw [axisHeightTheta, axisCost, hA, Nat.cast_one, sub_self, add_zero, decayC_mul hc]
    have hdy : decayC c (1 - θ) = y⁻¹ := by unfold decayC y; rw [Real.rpow_neg hc0.le]
    rw [hdy]
  -- Shared bound for a single `A` with `A.card = 1` and empty `k = 0`:
  have hsingle (A : Finset Bool) (hAcard : A.card = 1) (hA0 : layer n S.m A 0 = ∅)
      (c0 : ℕ) (hcard_le : ∀ k, (layer n S.m A k).card ≤ n * k + c0) :
      (∑ v ∈ (wedge n S.m).window A,
        Real.log ((1 - lam * decayC c (axisHeightTheta θ v + axisCost A))⁻¹)) ≤
        (c0 : ℝ) * negConst y lam + (n : ℝ) * (negExp y lam / 2) := by
    rw [fiberwise_window_sum]
    have hterm_k (k : ℕ) :
        (∑ v ∈ layer n S.m A k,
          Real.log ((1 - lam * decayC c (axisHeightTheta θ v + axisCost A))⁻¹)) ≤
          if k = 0 then 0
          else if k = 1 then ((n : ℝ) + (c0 : ℝ)) * (-Real.log (1 - lam / y))
          else if k = 2 then (2 * (n : ℝ) + (c0 : ℝ)) * (-Real.log (1 - lam / y ^ 2))
          else ((n : ℝ) * (((k - 3 : ℕ) : ℝ) + 3) + (c0 : ℝ)) *
            ((lam / y ^ 3) / (1 - lam / y ^ 3)) * y⁻¹ ^ (k - 3) := by
      by_cases hk0 : k = 0
      · subst hk0; simp [hA0]
      have hval : ∀ v ∈ layer n S.m A k,
          Real.log ((1 - lam * decayC c (axisHeightTheta θ v + axisCost A))⁻¹) =
            -Real.log (1 - lam * y⁻¹ ^ k) := fun v hv => by
        rw [Real.log_inv, h1_eq A hAcard v, (mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hval, sum_const, nsmul_eq_mul]
      have hc_le : ((layer n S.m A k).card : ℝ) ≤ (n : ℝ) * (k : ℝ) + (c0 : ℝ) := by
        exact_mod_cast hcard_le k
      by_cases hk1 : k = 1
      · subst hk1
        simp only [one_ne_zero, ↓reduceIte, pow_one, Nat.cast_one, mul_one] at hc_le ⊢
        rw [← div_eq_mul_inv]
        have hnn : 0 ≤ -Real.log (1 - lam / y) :=
          neg_nonneg.mpr (Real.log_nonpos (by linarith) (sub_le_self 1 (by positivity)))
        exact mul_le_mul_of_nonneg_right hc_le hnn
      by_cases hk2 : k = 2
      · subst hk2
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.cast_ofNat] at hc_le ⊢
        rw [inv_pow, ← div_eq_mul_inv]
        have hnn : 0 ≤ -Real.log (1 - lam / y ^ 2) :=
          neg_nonneg.mpr (Real.log_nonpos (by linarith) (sub_le_self 1 (by positivity)))
        nlinarith [mul_le_mul_of_nonneg_right hc_le hnn]
      simp only [hk0, hk1, hk2, ↓reduceIte]
      have hk3 : 3 ≤ k := by omega
      have hu_le : lam * y⁻¹ ^ k ≤ lam / y ^ 3 := by
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy_inv_nn hy_inv_lt1.le hk3) hlam0.le
      have hlog_le := neg_log_one_sub_le (by positivity : 0 ≤ lam * y⁻¹ ^ k) hu_le hly3
      have hrew : (lam * y⁻¹ ^ k) / (1 - lam / y ^ 3) =
          ((lam / y ^ 3) / (1 - lam / y ^ 3)) * y⁻¹ ^ (k - 3) := by
        conv_lhs => rw [show k = (k - 3) + 3 by omega]
        rw [pow_add, inv_pow]; field_simp [hy0.ne']
      rw [hrew] at hlog_le
      have hk_cast : (k : ℝ) = ((k - 3 : ℕ) : ℝ) + 3 := by
        exact_mod_cast (show k = (k - 3) + 3 by omega)
      have hnn_log : 0 ≤ -Real.log (1 - lam * y⁻¹ ^ k) :=
        neg_nonneg.mpr (Real.log_nonpos (by linarith) (sub_le_self 1 (by positivity)))
      calc
        ((layer n S.m A k).card : ℝ) * (-Real.log (1 - lam * y⁻¹ ^ k))
          ≤ ((n : ℝ) * (k : ℝ) + (c0 : ℝ)) * (((lam / y ^ 3) / (1 - lam / y ^ 3)) * y⁻¹ ^ (k - 3)) :=
            mul_le_mul hc_le hlog_le hnn_log (by positivity)
        _ = ((n : ℝ) * (((k - 3 : ℕ) : ℝ) + 3) + (c0 : ℝ)) *
              ((lam / y ^ 3) / (1 - lam / y ^ 3)) * y⁻¹ ^ (k - 3) := by
            rw [hk_cast]; ring
    refine (Finset.sum_le_sum fun k _ => hterm_k k).trans ?_
    have hnn1 : 0 ≤ -Real.log (1 - lam / y) :=
      neg_nonneg.mpr (Real.log_nonpos (by linarith) (sub_le_self 1 (by positivity)))
    have hnn2 : 0 ≤ -Real.log (1 - lam / y ^ 2) :=
      neg_nonneg.mpr (Real.log_nonpos (by linarith) (sub_le_self 1 (by positivity)))
    have hnn3 : 0 ≤ (lam / (y ^ 2 * (y - 1))) / (1 - lam / y ^ 3) := by
      have : 0 < 1 - lam / y ^ 3 := by linarith
      have : 0 < y - 1 := by linarith
      positivity
    have hnn4 : 0 ≤ (lam * (3 * y - 2) / (y ^ 2 * (y - 1) ^ 2)) / (1 - lam / y ^ 3) := by
      have : 0 < 1 - lam / y ^ 3 := by linarith
      have : 0 < 3 * y - 2 := by linarith
      positivity
    have hsplit : ∀ M : ℕ,
        (∑ k ∈ range (M + 1),
          (if k = 0 then (0 : ℝ)
           else if k = 1 then ((n : ℝ) + (c0 : ℝ)) * (-Real.log (1 - lam / y))
           else if k = 2 then (2 * (n : ℝ) + (c0 : ℝ)) * (-Real.log (1 - lam / y ^ 2))
           else ((n : ℝ) * (((k - 3 : ℕ) : ℝ) + 3) + (c0 : ℝ)) *
             ((lam / y ^ 3) / (1 - lam / y ^ 3)) * y⁻¹ ^ (k - 3))) ≤
          (c0 : ℝ) * negConst y lam + (n : ℝ) * (negExp y lam / 2) := by
      intro M
      have hgoal_eq : (c0 : ℝ) * negConst y lam + (n : ℝ) * (negExp y lam / 2) =
          ((n : ℝ) + (c0 : ℝ)) * (-Real.log (1 - lam / y)) +
          (2 * (n : ℝ) + (c0 : ℝ)) * (-Real.log (1 - lam / y ^ 2)) +
          (c0 : ℝ) * ((lam / (y ^ 2 * (y - 1))) / (1 - lam / y ^ 3)) +
          (n : ℝ) * ((lam * (3 * y - 2) / (y ^ 2 * (y - 1) ^ 2)) / (1 - lam / y ^ 3)) := by
        unfold negConst negExp; ring
      rw [hgoal_eq]
      rcases M with _ | (_ | (_ | M'))
      · simp; nlinarith
      · rw [sum_range_succ, sum_range_one]; simp; nlinarith
      · rw [sum_range_succ, sum_range_succ, sum_range_one]; simp; nlinarith
      · rw [sum_range_succ', sum_range_succ', sum_range_succ']
        have hsimp : (∑ k ∈ range (M' + 1),
            if k + 1 + 1 + 1 = 0 then (0 : ℝ)
            else if k + 1 + 1 + 1 = 1 then ((n : ℝ) + (c0 : ℝ)) * (-Real.log (1 - lam / y))
            else if k + 1 + 1 + 1 = 2 then (2 * (n : ℝ) + (c0 : ℝ)) * (-Real.log (1 - lam / y ^ 2))
            else ((n : ℝ) * (((k + 1 + 1 + 1 - 3 : ℕ) : ℝ) + 3) + (c0 : ℝ)) *
              ((lam / y ^ 3) / (1 - lam / y ^ 3)) * y⁻¹ ^ (k + 1 + 1 + 1 - 3)) =
            (n : ℝ) * ((lam / y ^ 3) / (1 - lam / y ^ 3)) *
              (∑ k ∈ range (M' + 1), ((k : ℝ) + 3) * y⁻¹ ^ k) +
            (c0 : ℝ) * ((lam / y ^ 3) / (1 - lam / y ^ 3)) *
              (∑ k ∈ range (M' + 1), y⁻¹ ^ k) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h0 : k + 1 + 1 + 1 ≠ 0 := by omega
          have h1 : k + 1 + 1 + 1 ≠ 1 := by omega
          have h2 : k + 1 + 1 + 1 ≠ 2 := by omega
          have h3 : k + 1 + 1 + 1 - 3 = k := by omega
          simp only [h0, h1, h2, h3, ↓reduceIte]
          ring
        rw [hsimp]
        simp only [↓reduceIte, zero_add, one_ne_zero, Nat.add_eq_left, Nat.reduceEqDiff]
        have h1r : 0 < 1 - lam / y ^ 3 := by linarith
        have hsub_ne : y - 1 ≠ 0 := (sub_pos.mpr hy1).ne'
        have ht1 : (n : ℝ) * ((lam / y ^ 3) / (1 - lam / y ^ 3)) *
            (∑ k ∈ range (M' + 1), ((k : ℝ) + 3) * y⁻¹ ^ k) ≤
            (n : ℝ) * ((lam * (3 * y - 2) / (y ^ 2 * (y - 1) ^ 2)) / (1 - lam / y ^ 3)) := by
          refine (mul_le_mul_of_nonneg_left (shifted3_geom_sum_le hy_inv_nn hy_inv_lt1 _)
            (by positivity)).trans_eq ?_
          field_simp [hy0.ne', hsub_ne, h1r.ne']
        have ht2 : (c0 : ℝ) * ((lam / y ^ 3) / (1 - lam / y ^ 3)) *
            (∑ k ∈ range (M' + 1), y⁻¹ ^ k) ≤
            (c0 : ℝ) * ((lam / (y ^ 2 * (y - 1))) / (1 - lam / y ^ 3)) := by
          refine (mul_le_mul_of_nonneg_left (geom_sum_range_le hy_inv_nn hy_inv_lt1 _)
            (by positivity)).trans_eq ?_
          field_simp [hy0.ne', hsub_ne, h1r.ne']
        linarith
    exact hsplit S.m
  -- Apply `hsingle` to `{false}` (with `c0 = 0`!) and `{true}` (with `c0 = 1`)
  have hfalse := hsingle {false} (card_singleton _) (layer_empty_of_false (mem_singleton_self _))
    0 (fun k => by simpa using layer_card_of_false (n := n) (m := S.m) (mem_singleton_self false) k)
  have htrue := hsingle {true} (card_singleton _) (layer_empty_of_true (mem_singleton_self _))
    1 (fun k => layer_card n S.m {true} k)
  simp only [LocalSystemTheta.negative0, FrameTheta.plus, Sum.elim_inl, Sum.elim_inr,
    LocalSystemTheta.region]
  rw [← Finset.sum_subtype ((wedge n S.m).window {false}) (fun _ => Iff.rfl)
      (f := fun v => Real.log ((1 - lam * decayC c (axisHeightTheta θ v + axisCost {false}))⁻¹)),
    ← Finset.sum_subtype ((wedge n S.m).window {true}) (fun _ => Iff.rfl)
      (f := fun v => Real.log ((1 - lam * decayC c (axisHeightTheta θ v + axisCost {true}))⁻¹))]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at hfalse htrue
  linarith

end LayerProductBounds

end LocalSystemThetaSection

/-! ## Section 4: Sharp `capped` Theorems for `sliceTotal` and `pairZ` -/

section SharpCappedSection

variable {p d : ℕ} [Fact p.Prime] {J : Type} [Fintype J]

theorem signs_zeta {K : Type} [Field K] [DecidableEq K] [Fintype K] {f : K[X]} (hf : f.Monic) :
    IsZeta (fun i => -(factorCount f i : ℂ_[p]))
      (((GFGStep.Label.signs f).map (Int.castRingHom ℂ_[p]) : ℂ_[p][X]) : PS ℂ_[p]) := by
  have h1 : ∀ P ∈ distinct f, 1 ≤ P.natDegree := fun P hP =>
    irred_degree_pos ((mem_distinct hf).mp hP).1 ((mem_distinct hf).mp hP).2.1
  have ho := (orbit_prod (distinct f) h1).map (Int.castRingHom ℂ_[p])
  have hsupp : GFGStep.Label.signs f = ∏ P ∈ distinct f, (1 - X ^ P.natDegree : ℤ[X]) := by
    rw [GFGStep.Label.signs]
    convert (congrArg (fun s => ∏ P ∈ s, (1 - X ^ P.natDegree : ℤ[X])) (GFGStep.distinct_support hf)).symm
  have heq : (PowerSeries.map (Int.castRingHom ℂ_[p])
      ((∏ P ∈ distinct f, (1 - X ^ P.natDegree : ℤ[X]) : ℤ[X]) : PS ℤ)) =
      (((GFGStep.Label.signs f).map (Int.castRingHom ℂ_[p]) : ℂ_[p][X]) : PS ℂ_[p]) := by
    rw [hsupp]
    ext k
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
  rw [heq] at ho
  refine ho.alter fun i _ => ?_
  simp [factorCount]

theorem signs_natDegree_le {K : Type} [Field K] [Fintype K] {f : K[X]} (hf : f.Monic) :
    (GFGStep.Label.signs f).natDegree ≤ f.natDegree := by
  rw [GFGStep.Label.signs, ← GFGStep.distinct_support hf]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ P ∈ distinct f, (1 - X ^ P.natDegree : ℤ[X]).natDegree
      ≤ ∑ P ∈ distinct f, P.natDegree := Finset.sum_le_sum fun P _ =>
          (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    _ ≤ f.natDegree := distinct_deg hf

theorem signs_coeff_natDegree {K : Type} [Field K] [Fintype K] {f : K[X]} (hf : f.Monic) :
    (GFGStep.Label.signs f).coeff f.natDegree = GFGStep.muZ f := by
  rw [GFGStep.Label.sliceZ_coeff hf]
  apply Int.cast_injective (α := ℝ)
  rw [GFGStep.Label.sliceZ_cast, GFGStep.muZ_cast]
  unfold GFGStep.sliceMu
  have hfilt : (GFG.M K f.natDegree).filter (· ∣ f) = {f} := by
    ext c
    simp only [mem_filter, GFG.mem_M, mem_singleton]
    constructor
    · rintro ⟨hc, hd⟩
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hc.monic hf hd hc.natDegree_eq.ge).symm
    · rintro rfl
      exact ⟨⟨rfl, hf⟩, dvd_rfl⟩
  rw [hfilt, Finset.sum_singleton]

/-- Generic `single_coeff_cap_theta`: bounds coefficient `m` of `rootSeries F G` with `ExtOcc`
on `F` and `Occupied` on `G`, using a SINGLE rational parameter `lam > 0`! -/
theorem single_coeff_cap_theta [NeZero d] {I H : Type} [Fintype I] [Fintype H]
    [DecidableEq I] [DecidableEq H] {θ c lam r_p : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 1 < c) (hlam : 0 < lam) (hr : 0 ≤ r_p)
    (F : FrameTheta p d J I θ) (G : FrameTheta p d J H θ) (m : ℕ)
    (hF_low : ∀ i, -θ ≤ F.T i + F.e i)
    (hG_low : ∀ j, 0 ≤ G.T j + G.e j)
    (hG_small : ∀ j, lam * decayC c (G.T j + G.e j) < 1)
    (hm_r : (m : ℝ) * θ ≤ r_p)
    {B_F B_G : ℝ}
    (hBF : (∏ i : I, (1 + lam * decayC c (F.T i + F.e i))) ≤ B_F)
    (hBG : (∏ j : H, (1 - lam * decayC c (G.T j + G.e j))⁻¹) ≤ B_G) :
    realCap (fun s => ∑ t : J → FExt p d s,
        PowerSeries.coeff m (rootSeries (F.period s t) (G.period s t)))
      (((p : ℝ) ^ r_p) ^ d)
      (((m : ℝ) + 1) * (2 * (maskBaseXY (c ^ θ) (c ^ (1 - θ))) ^ Fintype.card J *
        c ^ r_p * (lam ^ (-(m : ℤ)) * (B_F * B_G)))) := by
  have hrad_ge : (1 : ℝ) ≤ ((p : ℝ) ^ r_p) ^ d :=
    one_le_pow₀ (Real.one_le_rpow (prime_real_lower p).le hr)
  let unitCost : ℝ := 2 * (maskBaseXY (c ^ θ) (c ^ (1 - θ))) ^ Fintype.card J *
    c ^ r_p * (lam ^ (-(m : ℤ)) * (B_F * B_G))
  let termFn : ℕ → ℕ → ℂ_[p] := fun i s =>
    (-1 : ℂ_[p]) ^ i * paramTrace (F.twinExt G i (m - i)) s
  have hterm : ∀ i ∈ range (m + 1), realCap (termFn i) (((p : ℝ) ^ r_p) ^ d) unitCost := by
    intro i hi
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hlow : ∀ x : ExtOcc I i × Occupied H (m - i),
        -r_p ≤ pairSum (fun w : ExtOcc I i => pack F.T w.val) (pack G.T : Occupied H (m - i) → ℝ) x +
               pairSum (fun w : ExtOcc I i => pack F.e w.val) (pack G.e : Occupied H (m - i) → ℝ) x := by
      intro x
      unfold pairSum
      have h1 := pack_lower F.T F.e (-θ) hF_low x.1.val
      have h2 := pack_lower G.T G.e 0 hG_low x.2
      have hi_le_r : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi_le
      nlinarith
    have hpr := param_real_theta hθ0 hθ1 hc hr hlow (F.twinExt_level G i (m - i))
    have hwt : stateWeightC c
        (pairSum (fun w : ExtOcc I i => pack F.T w.val) (pack G.T : Occupied H (m - i) → ℝ))
        (pairSum (fun w : ExtOcc I i => pack F.e w.val) (pack G.e : Occupied H (m - i) → ℝ)) ≤
        lam ^ (-(m : ℤ)) * (B_F * B_G) := by
      rw [pair_weightC hc]
      have h1 := (ext_state_weight_le hc hlam F.T F.e i).trans
        (mul_le_mul_of_nonneg_left hBF (by positivity))
      have h2 := (sym_state_weight_le hc hlam G.T G.e (m - i) hG_small).trans
        (mul_le_mul_of_nonneg_left hBG (by positivity))
      have hprod := mul_le_mul h1 h2 (stateWeightC_nn hc _ _)
        ((stateWeightC_nn hc _ _).trans h1)
      refine hprod.trans_eq ?_
      have hzpow : lam ^ (-(i : ℤ)) * lam ^ (-((m - i : ℕ) : ℤ)) = lam ^ (-(m : ℤ)) := by
        rw [← zpow_add₀ hlam.ne']
        congr 1; omega
      calc
        lam ^ (-(i : ℤ)) * B_F * (lam ^ (-((m - i : ℕ) : ℤ)) * B_G)
          = (lam ^ (-(i : ℤ)) * lam ^ (-((m - i : ℕ) : ℤ))) * (B_F * B_G) := by ring
        _ = lam ^ (-(m : ℤ)) * (B_F * B_G) := by rw [hzpow]
    have hmono : realCap (paramTrace (F.twinExt G i (m - i))) (((p : ℝ) ^ r_p) ^ d) unitCost :=
      hpr.mono (mul_le_mul_of_nonneg_left hwt (by
        have := maskBaseXY_pos (Real.one_lt_rpow hc hθ0)
          (Real.rpow_pos_of_pos (zero_lt_one.trans hc) (1 - θ))
        positivity))
    exact hmono.sign i
  have hsum := realCap.sum (range (m + 1)) termFn (fun _ => unitCost) hrad_ge hterm
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  refine hsum.congr fun s hs => ?_
  simp only [rootSeries_coeff, termFn, F.twinExt_eval G _ _ _ hs, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Sharp `capped` bound for `GFGStep.Label.sliceTotal j f` with NO `Frame.fixed`! -/
theorem sharp_sliceTotal_cap [NeZero d] {k : ℕ}
    {Y : Family p d J k} {f : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hY : GFGStep.FamilyMonic Y f) (j : ℕ)
    {θ c lam r_p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 1 < c)
    (hlam0 : 0 < lam) (hlam_lt : lam < c ^ (1 - θ))
    (hr : 0 ≤ r_p) (hjr : (j : ℝ) * θ ≤ r_p) :
    capped (fun s => (GFGStep.Label.sliceTotal j f s : ℂ_[p]))
      (((p : ℝ) ^ r_p) ^ d)
      ((((p : ℝ) ^ r_p) ^ d) ^
        ⌊((j : ℝ) + 1) * (2 * (maskBaseXY (c ^ θ) (c ^ (1 - θ))) ^ Fintype.card J *
          c ^ r_p * (lam ^ (-(j : ℤ)) *
            (sharpWeightConst (c ^ θ) (c ^ (1 - θ)) lam *
              Real.exp ((k : ℝ) * sharpWeightExp (c ^ θ) (c ^ (1 - θ)) lam))))⌋₊) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hrad_ge : (1 : ℝ) ≤ ((p : ℝ) ^ r_p) ^ d :=
    one_le_pow₀ (Real.one_le_rpow (prime_real_lower p).le hr)
  choose U hU using fun N => family_system_theta Y hθ0 N
  apply realCap.limit hrad_ge (S := fun N s =>
    ∑ t : J → FExt p d s, PowerSeries.coeff j ((U N).signsSeries t))
  · intro N
    have hG_small : ∀ i, lam * decayC c ((U N).negative0.T i + (U N).negative0.e i) < 1 := fun i => by
      have hlow := (U N).negative0_low hθ1 i
      have hdec : decayC c ((U N).negative0.T i + (U N).negative0.e i) ≤ (c ^ (1 - θ))⁻¹ := by
        have : decayC c (1 - θ) = (c ^ (1 - θ))⁻¹ := by
          unfold decayC; rw [Real.rpow_neg hc0.le]
        rw [← this]; exact decayC_antitone hc hlow
      have h1 : lam * decayC c ((U N).negative0.T i + (U N).negative0.e i) ≤ lam / c ^ (1 - θ) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hdec hlam0.le
      exact h1.trans_lt ((div_lt_one (Real.rpow_pos_of_pos hc0 _)).mpr hlam_lt)
    have hcapN := single_coeff_cap_theta hθ0 hθ1 hc hlam0 hr
      (U N).positive (U N).negative0 j
      ((U N).positive_low hθ0 hθ1)
      (fun i => by linarith [(U N).negative0_low hθ1 i])
      hG_small hjr
      (positive_prod_le hθ0 hθ1 hc hlam0 (U N))
      (negative0_prod_le hθ0 hθ1 hc hlam0 hlam_lt (U N))
    refine hcapN.mono (le_of_eq ?_)
    have hexp_eq :
        Real.exp (posConst (c ^ θ) (c ^ (1 - θ)) lam + (k : ℝ) * posExp (c ^ θ) (c ^ (1 - θ)) lam) *
        Real.exp (negConst (c ^ (1 - θ)) lam + (k : ℝ) * negExp (c ^ (1 - θ)) lam) =
        sharpWeightConst (c ^ θ) (c ^ (1 - θ)) lam *
          Real.exp ((k : ℝ) * sharpWeightExp (c ^ θ) (c ^ (1 - θ)) lam) := by
      unfold sharpWeightConst sharpWeightExp
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hexp_eq]
  · intro s hs
    unfold GFGStep.Label.sliceTotal
    rw [Int.cast_sum]
    refine tendsto_finsetSum _ fun t _ => ?_
    obtain ⟨hf, _, hw⟩ := hY.2 s hs t
    have hz := zeta_limit (fun N => (U N).signsSeries_good (NeZero.pos d) hs Y (hU N) t)
      (signs_zeta (p := p) hf)
      (fun i hi => (Y.approx_limit hw hf hi).neg) j
    simpa only [Polynomial.coeff_coe, Polynomial.coeff_map, Int.coe_castRingHom,
      GFGStep.Label.sliceZ_coeff hf] using hz

/-- Sharp `capped` bound for `GFGStep.pairZ f g` with NO `Frame.fixed`! -/
theorem sharp_pairZ_cap [NeZero d] {j k : ℕ}
    {Y : Family p d J j} {Z : Family p d J k}
    {f g : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hY : GFGStep.FamilyMonic Y f) (hZ : GFGStep.FamilyMonic Z g)
    {θ c lam r_p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 1 < c)
    (hlam0 : 0 < lam) (hlam_lt : lam < c ^ (1 - θ))
    (hr : 0 ≤ r_p) (hjkr : ((j + k : ℕ) : ℝ) * θ ≤ r_p) :
    capped (fun s => (GFGStep.pairZ f g s : ℂ_[p]))
      (((p : ℝ) ^ r_p) ^ d)
      ((((p : ℝ) ^ r_p) ^ d) ^
        ⌊(((j + k : ℕ) : ℝ) + 1) * (2 * (maskBaseXY (c ^ θ) (c ^ (1 - θ))) ^ Fintype.card J *
          c ^ r_p * (lam ^ (-((j + k : ℕ) : ℤ)) *
            ((sharpWeightConst (c ^ θ) (c ^ (1 - θ)) lam) ^ 2 *
              Real.exp (((j + k : ℕ) : ℝ) * sharpWeightExp (c ^ θ) (c ^ (1 - θ)) lam))))⌋₊) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hrad_ge : (1 : ℝ) ≤ ((p : ℝ) ^ r_p) ^ d :=
    one_le_pow₀ (Real.one_le_rpow (prime_real_lower p).le hr)
  choose U hU using fun N => family_system_theta Y hθ0 N
  choose V hV using fun N => family_system_theta Z hθ0 N
  let P_ser : ℕ → ∀ {s : ℕ}, (J → FExt p d s) → PS ℂ_[p] := fun N {s} t =>
    rootSeries (((U N).positive.plus (V N).positive).period s t)
      (((U N).negative0.plus (V N).negative0).period s t)
  apply realCap.limit hrad_ge (S := fun N s =>
    ∑ t : J → FExt p d s, PowerSeries.coeff (j + k) (P_ser N t))
  · intro N
    have hlow_pos : ∀ i, -θ ≤ ((U N).positive.plus (V N).positive).T i +
        ((U N).positive.plus (V N).positive).e i := by
      rintro (i | i)
      · exact (U N).positive_low hθ0 hθ1 i
      · exact (V N).positive_low hθ0 hθ1 i
    have hlow_neg : ∀ i, 1 - θ ≤ ((U N).negative0.plus (V N).negative0).T i +
        ((U N).negative0.plus (V N).negative0).e i := by
      rintro (i | i)
      · exact (U N).negative0_low hθ1 i
      · exact (V N).negative0_low hθ1 i
    have hG_small : ∀ i, lam * decayC c (((U N).negative0.plus (V N).negative0).T i +
        ((U N).negative0.plus (V N).negative0).e i) < 1 := fun i => by
      have hdec : decayC c (((U N).negative0.plus (V N).negative0).T i +
          ((U N).negative0.plus (V N).negative0).e i) ≤ (c ^ (1 - θ))⁻¹ := by
        have : decayC c (1 - θ) = (c ^ (1 - θ))⁻¹ := by
          unfold decayC; rw [Real.rpow_neg hc0.le]
        rw [← this]; exact decayC_antitone hc (hlow_neg i)
      have h1 : lam * decayC c (((U N).negative0.plus (V N).negative0).T i +
          ((U N).negative0.plus (V N).negative0).e i) ≤ lam / c ^ (1 - θ) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hdec hlam0.le
      exact h1.trans_lt ((div_lt_one (Real.rpow_pos_of_pos hc0 _)).mpr hlam_lt)
    have hBF : (∏ i, (1 + lam * decayC c (((U N).positive.plus (V N).positive).T i +
        ((U N).positive.plus (V N).positive).e i))) ≤
        Real.exp (2 * posConst (c ^ θ) (c ^ (1 - θ)) lam +
          ((j + k : ℕ) : ℝ) * posExp (c ^ θ) (c ^ (1 - θ)) lam) := by
      rw [Fintype.prod_sum_type]
      have h1 := positive_prod_le hθ0 hθ1 hc hlam0 (U N)
      have h2 := positive_prod_le hθ0 hθ1 hc hlam0 (V N)
      refine (mul_le_mul h1 h2
        (Finset.prod_nonneg fun x _ => by
          have := decayC_pos hc ((V N).positive.T x + (V N).positive.e x); positivity)
        (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, Nat.cast_add]; congr 1; ring
    have hBG : (∏ i, (1 - lam * decayC c (((U N).negative0.plus (V N).negative0).T i +
        ((U N).negative0.plus (V N).negative0).e i))⁻¹) ≤
        Real.exp (2 * negConst (c ^ (1 - θ)) lam +
          ((j + k : ℕ) : ℝ) * negExp (c ^ (1 - θ)) lam) := by
      rw [Fintype.prod_sum_type]
      have h1 := negative0_prod_le hθ0 hθ1 hc hlam0 hlam_lt (U N)
      have h2 := negative0_prod_le hθ0 hθ1 hc hlam0 hlam_lt (V N)
      have hnn : 0 ≤ ∏ i, (1 - lam * decayC c ((V N).negative0.T i + (V N).negative0.e i))⁻¹ :=
        Finset.prod_nonneg fun i _ => inv_nonneg.mpr (sub_pos.mpr (hG_small (Sum.inr i))).le
      refine (mul_le_mul h1 h2 hnn (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, Nat.cast_add]; congr 1; ring
    have hcapN := single_coeff_cap_theta hθ0 hθ1 hc hlam0 hr
      ((U N).positive.plus (V N).positive) ((U N).negative0.plus (V N).negative0) (j + k)
      hlow_pos (fun i => by linarith [hlow_neg i]) hG_small hjkr hBF hBG
    refine hcapN.mono (le_of_eq ?_)
    have hexp_eq :
        Real.exp (2 * posConst (c ^ θ) (c ^ (1 - θ)) lam +
          ((j + k : ℕ) : ℝ) * posExp (c ^ θ) (c ^ (1 - θ)) lam) *
        Real.exp (2 * negConst (c ^ (1 - θ)) lam +
          ((j + k : ℕ) : ℝ) * negExp (c ^ (1 - θ)) lam) =
        (sharpWeightConst (c ^ θ) (c ^ (1 - θ)) lam) ^ 2 *
          Real.exp (((j + k : ℕ) : ℝ) * sharpWeightExp (c ^ θ) (c ^ (1 - θ)) lam) := by
      unfold sharpWeightConst sharpWeightExp
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [hexp_eq]
  · intro s hs
    unfold GFGStep.pairZ
    rw [Int.cast_sum]
    refine tendsto_finsetSum _ fun t _ => ?_
    obtain ⟨hf, hfj, hf'⟩ := hY.2 s hs t
    obtain ⟨hg, hgk, hg'⟩ := hZ.2 s hs t
    have hgood : ∀ N, IsZeta (fun i => -Y.approx N t i + -Z.approx N t i) (P_ser N t) := fun N => by
      apply (rootSeries_zeta _ _).alter
      intro i hi
      rw [(U N).mask_formula (NeZero.pos d) hs hi Y (hU N) t,
        (V N).mask_formula (NeZero.pos d) hs hi Z (hV N) t,
        four_signs fun A => (U N).maskResult A t i,
        four_signs fun A => (V N).maskResult A t i,
        FrameTheta.plus_trace _ _ hs (NeZero.pos d),
        FrameTheta.plus_trace _ _ hs (NeZero.pos d)]
      simp only [LocalSystemTheta.positive, LocalSystemTheta.negative0,
        FrameTheta.plus_trace _ _ hs (NeZero.pos d), LocalSystemTheta.maskResult]
      ring
    have hz := zeta_limit hgood ((signs_zeta (p := p) hf).mul (signs_zeta (p := p) hg))
      (fun i hi => (Y.approx_limit hf' hf hi).neg.add (Z.approx_limit hg' hg hi).neg) (j + k)
    have htop : PowerSeries.coeff (j + k)
        ((((GFGStep.Label.signs (f s t)).map (Int.castRingHom ℂ_[p]) : ℂ_[p][X]) : PS ℂ_[p]) *
          (((GFGStep.Label.signs (g s t)).map (Int.castRingHom ℂ_[p]) : ℂ_[p][X]) : PS ℂ_[p])) =
        ((GFGStep.muZ (f s t) * GFGStep.muZ (g s t) : ℤ) : ℂ_[p]) := by
      rw [← Polynomial.coe_mul, ← Polynomial.map_mul, Polynomial.coeff_coe, Polynomial.coeff_map,
        ← hfj, ← hgk,
        Polynomial.coeff_mul_add_eq_of_natDegree_le (signs_natDegree_le hf) (signs_natDegree_le hg),
        signs_coeff_natDegree hf, signs_coeff_natDegree hg, Int.coe_castRingHom]
    rwa [htop] at hz

end SharpCappedSection

/-! ## Section 5: High-Level Sharp Bounds (`sharp_sliceRun_bound` & `sharp_pairZ_expansion`) -/

section HighLevelBounds

/-- Auxiliary coarse rationality from `sharp_sliceTotal_cap` (valid for ALL `l, k, j` and `10^12 ≤ q`). -/
theorem sliceTotal_rat {p d : ℕ} [Fact p.Prime] [NeZero d] (ho : p ≠ 2)
    (hq : (10 : ℝ) ^ 12 ≤ (p : ℝ) ^ d) {k j : ℕ} {J : Type} [Fintype J]
    {Y : Family p d J k} {f : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hY : GFGStep.FamilyMonic Y f) (hf : GFGStep.DefinedFamily f) (hj : j ≤ k) :
    ∃ (P₀ Q₀ : ℚ[X]), Q₀.coeff 0 = 1 ∧
      ∃ a : ℕ → ℤ, IsZeta (fun i => (GFGStep.Label.sliceTotal j f i : ℚ))
        (PowerSeries.mk (fun i => (a i : ℚ))) ∧
        (Q₀ : PS ℚ) * PowerSeries.mk (fun i => (a i : ℚ)) = (P₀ : PS ℚ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos hp_pos d
  have hq_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ d := by linarith
  let L : ℕ := Fintype.card J
  let r_c : ℝ := 14 * ((L : ℝ) + (k : ℝ) + 1) / 13
  let S : ℝ := ((p : ℝ) ^ d) ^ (r_c / 14)
  have hr_c_nn : 0 ≤ r_c := by unfold r_c; positivity
  have hS_gt4 : 4 < S := by
    have h4_13 : (4 : ℝ) ^ 13 < (10 : ℝ) ^ 12 := by norm_num
    have h1 : (4 : ℝ) < ((p : ℝ) ^ d) ^ ((1 : ℝ) / 13) := by
      have hpow : (4 : ℝ) ^ 13 < (((p : ℝ) ^ d) ^ ((1 : ℝ) / 13)) ^ 13 := by
        rw [← Real.rpow_mul_natCast hq_pos.le]
        norm_num
        linarith
      exact lt_of_pow_lt_pow_left₀ 13 (by positivity) hpow
    have hexp : (1 : ℝ) / 13 ≤ r_c / 14 := by
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      unfold r_c; linarith
    exact h1.trans_le (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp)
  have hS14 : S ^ 14 = ((p : ℝ) ^ r_c) ^ d := by
    unfold S
    rw [← Real.rpow_mul_natCast hq_pos.le, ← Real.rpow_natCast_mul hp_pos.le,
      ← Real.rpow_mul_natCast hp_pos.le]
    congr 1; push_cast; ring
  have harch : ∀ s, 1 ≤ s → |(GFGStep.Label.sliceTotal j f s : ℝ)| ≤ (S ^ 13) ^ s := by
    intro s hs
    have hcard : (Fintype.card (J → FExt p d s) : ℝ) = (((p : ℝ) ^ d) ^ L) ^ s := by
      rw [Fintype.card_fun, card_fqSubfield p d s (NeZero.pos d) hs, Nat.cast_pow, Nat.cast_pow,
        ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [GFGStep.Label.sliceTotal, Int.cast_sum]
    simp_rw [GFGStep.Label.sliceZ_cast]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ t : J → FExt p d s, |GFGStep.sliceMu j (f s t)|
        ≤ ∑ _t : J → FExt p d s, (2 : ℝ) ^ k :=
          Finset.sum_le_sum fun t _ => GFGStep.Label.slice_cap ⟨(hY.2 s hs t).2.1, (hY.2 s hs t).1⟩ j
      _ = (((p : ℝ) ^ d) ^ L) ^ s * (2 : ℝ) ^ k := by rw [sum_const, card_univ, nsmul_eq_mul, hcard, mul_comm]
      _ ≤ (((p : ℝ) ^ d) ^ L) ^ s * ((2 : ℝ) ^ k) ^ s :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by omega)) (by positivity)
      _ = (((p : ℝ) ^ d) ^ L * (2 : ℝ) ^ k) ^ s := (mul_pow _ _ s).symm
      _ ≤ (S ^ 13) ^ s := by
          apply pow_le_pow_left₀ (by positivity)
          have h2_le_q : (2 : ℝ) ≤ (p : ℝ) ^ d := by linarith
          have h2k : (2 : ℝ) ^ k ≤ ((p : ℝ) ^ d) ^ k := pow_le_pow_left₀ (by norm_num) h2_le_q k
          have hS13 : S ^ 13 = ((p : ℝ) ^ d) ^ ((L : ℝ) + (k : ℝ) + 1) := by
            unfold S r_c
            rw [← Real.rpow_mul_natCast hq_pos.le]
            congr 1; ring
          rw [hS13]
          calc
            ((p : ℝ) ^ d) ^ L * (2 : ℝ) ^ k
              ≤ ((p : ℝ) ^ d) ^ L * ((p : ℝ) ^ d) ^ k := mul_le_mul_of_nonneg_left h2k (by positivity)
            _ = ((p : ℝ) ^ d) ^ ((L + k : ℕ) : ℝ) := by rw [← pow_add, Real.rpow_natCast]
            _ ≤ ((p : ℝ) ^ d) ^ ((L : ℝ) + (k : ℝ) + 1) :=
                Real.rpow_le_rpow_of_exponent_le hq_ge1 (by push_cast; linarith)
  have hcap := sharp_sliceTotal_cap hY j (θ := 1 / 2) (c := 16) (lam := 1) (r_p := r_c)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h16 : (16 : ℝ) ^ ((1 : ℝ) - 1 / 2) = 4 := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        norm_num
      linarith)
    hr_c_nn (by
      have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      unfold r_c; linarith)
  rw [← hS14] at hcap
  exact exists_rat_of_coarse_capped (GFGStep.Label.sliceTotal_integral ho hY hf hj) hS_gt4 harch hcap

/-- Auxiliary coarse rationality from `sharp_pairZ_cap` (valid for ALL `L, j, k` and `10^12 ≤ q`). -/
theorem pairZ_rat {p d : ℕ} [Fact p.Prime] [NeZero d] (ho : p ≠ 2)
    (hq : (10 : ℝ) ^ 12 ≤ (p : ℝ) ^ d) {j k : ℕ} {J : Type} [Fintype J]
    {Y : Family p d J j} {Z : Family p d J k}
    {f g : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hY : GFGStep.FamilyMonic Y f) (hZ : GFGStep.FamilyMonic Z g)
    (hf : GFGStep.DefinedFamily f) (hg : GFGStep.DefinedFamily g) :
    ∃ (P₀ Q₀ : ℚ[X]), Q₀.coeff 0 = 1 ∧
      ∃ a : ℕ → ℤ, IsZeta (fun i => (GFGStep.pairZ f g i : ℚ))
        (PowerSeries.mk (fun i => (a i : ℚ))) ∧
        (Q₀ : PS ℚ) * PowerSeries.mk (fun i => (a i : ℚ)) = (P₀ : PS ℚ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos hp_pos d
  have hq_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ d := by linarith
  let L : ℕ := Fintype.card J
  let r_c : ℝ := 14 * ((L : ℝ) + ((j + k : ℕ) : ℝ) + 1) / 13
  let S : ℝ := ((p : ℝ) ^ d) ^ (r_c / 14)
  have hr_c_nn : 0 ≤ r_c := by unfold r_c; positivity
  have hS_gt4 : 4 < S := by
    have h4_13 : (4 : ℝ) ^ 13 < (10 : ℝ) ^ 12 := by norm_num
    have h1 : (4 : ℝ) < ((p : ℝ) ^ d) ^ ((1 : ℝ) / 13) := by
      have hpow : (4 : ℝ) ^ 13 < (((p : ℝ) ^ d) ^ ((1 : ℝ) / 13)) ^ 13 := by
        rw [← Real.rpow_mul_natCast hq_pos.le]; norm_num; linarith
      exact lt_of_pow_lt_pow_left₀ 13 (by positivity) hpow
    have hexp : (1 : ℝ) / 13 ≤ r_c / 14 := by
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hjk0 : (0 : ℝ) ≤ ((j + k : ℕ) : ℝ) := Nat.cast_nonneg (j + k)
      unfold r_c; linarith
    exact h1.trans_le (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp)
  have hS14 : S ^ 14 = ((p : ℝ) ^ r_c) ^ d := by
    unfold S
    rw [← Real.rpow_mul_natCast hq_pos.le, ← Real.rpow_natCast_mul hp_pos.le,
      ← Real.rpow_mul_natCast hp_pos.le]
    congr 1; push_cast; ring
  have harch : ∀ s, 1 ≤ s → |(GFGStep.pairZ f g s : ℝ)| ≤ (S ^ 13) ^ s := by
    intro s hs
    have hcard : (Fintype.card (J → FExt p d s) : ℝ) = (((p : ℝ) ^ d) ^ L) ^ s := by
      rw [Fintype.card_fun, card_fqSubfield p d s (NeZero.pos d) hs, Nat.cast_pow, Nat.cast_pow,
        ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [GFGStep.pairZ_real]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ t : J → FExt p d s, |GFG.mu (f s t) * GFG.mu (g s t)|
        ≤ ∑ _t : J → FExt p d s, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
            rw [abs_mul]
            exact (mul_le_mul (GFG.mu_abs _) (GFG.mu_abs _) (abs_nonneg _) zero_le_one).trans
              (by norm_num)
      _ = (((p : ℝ) ^ d) ^ L) ^ s := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one, hcard]
      _ ≤ (S ^ 13) ^ s := by
          apply pow_le_pow_left₀ (by positivity)
          have hS13 : S ^ 13 = ((p : ℝ) ^ d) ^ ((L : ℝ) + ((j + k : ℕ) : ℝ) + 1) := by
            unfold S r_c; rw [← Real.rpow_mul_natCast hq_pos.le]; congr 1; ring
          rw [hS13, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [Nat.cast_nonneg (α := ℝ) (j + k)])
  have hcap := sharp_pairZ_cap hY hZ (θ := 1 / 2) (c := 16) (lam := 1) (r_p := r_c)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h16 : (16 : ℝ) ^ ((1 : ℝ) - 1 / 2) = 4 := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        norm_num
      linarith)
    hr_c_nn (by unfold r_c; linarith [Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) (j + k)])
  rw [← hS14] at hcap
  exact exists_rat_of_coarse_capped
    (GFGStep.pairZ_integral ho hf hg
      (fun s hs t => ⟨(hY.2 s hs t).2.1, (hY.2 s hs t).1⟩)
      (fun s hs t => ⟨(hZ.2 s hs t).2.1, (hZ.2 s hs t).1⟩))
    hS_gt4 harch hcap

/-- **Master Sharp `sliceRun` Bound** (for Region 2 / `GridOne`):
combines `sharp_sliceTotal_cap` (no `Frame.fixed`, arbitrary `θ, c, lam`, `ExtOcc`) with
`PadicPoleBound.sharp_pole_bound` at ANY `r_p > ρ_arch` with `(j : ℝ) * θ ≤ r_p`. -/
theorem sharp_sliceRun_bound {F : Type} [Field F] [Fintype F]
    (ho : Odd (Fintype.card F)) (hq : (10 : ℝ) ^ 12 ≤ GFG.q F)
    {j l k : ℕ} {c Q : F[X]} (hc : GFGStep.FormDegree l k c Q) (hj : j ≤ k)
    {ρ_arch : ℝ} (hρ0 : 0 ≤ ρ_arch) (hgrowth : GFGStep.Label.SliceGrowth j l c Q ρ_arch)
    {θ c_base lam r_p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc_gt : 1 < c_base)
    (hlam0 : 0 < lam) (hlam_lt : lam < c_base ^ (1 - θ))
    (hρr : ρ_arch < r_p) (hjr : (j : ℝ) * θ ≤ r_p) :
    |GFGStep.Label.sliceRun j l c Q| ≤
      (2 * (r_p / (r_p - ρ_arch)) * ((j : ℝ) + 1) *
        (2 * (maskBaseXY (c_base ^ θ) (c_base ^ (1 - θ))) ^ l *
          c_base ^ r_p * lam ^ (-(j : ℤ)) *
          sharpWeightConst (c_base ^ θ) (c_base ^ (1 - θ)) lam *
          Real.exp ((k : ℝ) * sharpWeightExp (c_base ^ θ) (c_base ^ (1 - θ)) lam))) *
      (GFG.q F) ^ ρ_arch := by
  let p := ringChar F
  obtain ⟨d, hp, hd⟩ := FiniteField.card F p
  let _ : Fact p.Prime := ⟨hp⟩
  let d₀ : ℕ := d
  have hd₀ : 1 ≤ d₀ := d.pos
  let _ : NeZero d₀ := ⟨by omega⟩
  have he : Fintype.card F = Fintype.card (FExt p d₀ 1) := by
    rw [card_fqSubfield p d₀ 1 hd₀ le_rfl, mul_one]; exact hd
  have hq' : GFG.q F = (p : ℝ) ^ d₀ := by unfold GFG.q; rw [hd, Nat.cast_pow]
  have h₂ : p ≠ 2 := GFG.odd_char ho
  let e := FiniteField.ringEquivOfCardEq (K := F) (K' := FExt p d₀ 1) he
  have hx := hc.transmit e.toRingHom
  have hY := GFGStep.form_monic hx
  have hdef := GFGStep.form_defined (c.map e.toRingHom) (Q.map e.toRingHom) l
  have hrat := sliceTotal_rat h₂ (hq'.symm ▸ hq) hY hdef hj
  have hcap := sharp_sliceTotal_cap hY j hθ0 hθ1 hc_gt hlam0 hlam_lt (hρ0.trans hρr.le) hjr
  rw [Fintype.card_fin] at hcap
  obtain ⟨C, hC, hR⟩ := hgrowth
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hqF_pos : (0 : ℝ) < GFG.q F := by unfold GFG.q; positivity
  have hqF_gt1 : 1 < GFG.q F := by linarith
  let A : ℝ := (GFG.q F) ^ ρ_arch
  let R_p : ℝ := ((p : ℝ) ^ r_p) ^ d₀
  have hR_p_eq : R_p = (GFG.q F) ^ r_p := by
    unfold R_p; rw [hq', ← Real.rpow_natCast_mul hp_pos.le, ← Real.rpow_mul_natCast hp_pos.le]
    congr 1; ring
  have hA_ge1 : 1 ≤ A := Real.one_le_rpow hqF_gt1.le hρ0
  have hAR : A < R_p := by rw [hR_p_eq]; exact Real.rpow_lt_rpow_of_exponent_lt hqF_gt1 hρr
  let M : ℝ := ((j : ℝ) + 1) * (2 * (maskBaseXY (c_base ^ θ) (c_base ^ (1 - θ))) ^ l *
    c_base ^ r_p * (lam ^ (-(j : ℤ)) *
      (sharpWeightConst (c_base ^ θ) (c_base ^ (1 - θ)) lam *
        Real.exp ((k : ℝ) * sharpWeightExp (c_base ^ θ) (c_base ^ (1 - θ)) lam))))
  have hB_ge1 : 1 ≤ R_p ^ ⌊M⌋₊ := one_le_pow₀ (hA_ge1.trans hAR.le)
  have harch : ∀ s, 1 ≤ s →
      |(GFGStep.Label.sliceTotal j (GFGStep.formAt l (c.map e.toRingHom) (Q.map e.toRingHom)) s : ℝ)| ≤
        C * A ^ s := by
    intro s hs
    have hb := hR (FExt p d₀ s) ((fqSubfieldIncl p d₀ s).comp e.toRingHom)
    have hs' : GFG.q (FExt p d₀ s) = GFG.q F ^ s := by
      rw [hq', GFG.q, card_fqSubfield p d₀ s hd₀ hs, Nat.cast_pow, pow_mul]
    rw [hs', ← Real.rpow_natCast_mul hqF_pos.le, mul_comm (s : ℝ) ρ_arch,
      Real.rpow_mul_natCast hqF_pos.le] at hb
    rw [GFGStep.Label.slice_forms, Polynomial.map_map, Polynomial.map_map]
    exact hb
  have hpole := sharp_pole_bound hrat hC hA_ge1 hAR hB_ge1 harch hcap
  have he' : (fqSubfieldIncl p d₀ 1).comp e.toRingHom = e.toRingHom := RingHom.ext fun _ => rfl
  have h₂' : ringChar (FExt p d₀ 1) ≠ 2 := by rw [ringChar.eq _ p]; exact h₂
  rw [GFGStep.Label.slice_forms, Polynomial.map_map, Polynomial.map_map, he',
    GFGStep.Label.sliceRun_transfer e h₂ h₂'] at hpole
  refine hpole.trans ?_
  have hlogq_pos : 0 < Real.log (GFG.q F) := Real.log_pos hqF_gt1
  have hlogR : Real.log (R_p ^ ⌊M⌋₊) = (⌊M⌋₊ : ℝ) * (r_p * Real.log (GFG.q F)) := by
    rw [Real.log_pow, hR_p_eq, Real.log_rpow hqF_pos]
  have hlogRA : Real.log (R_p / A) = (r_p - ρ_arch) * Real.log (GFG.q F) := by
    rw [hR_p_eq, Real.log_div (by positivity) (by positivity),
      Real.log_rpow hqF_pos, Real.log_rpow hqF_pos]; ring
  rw [hlogR, hlogRA]
  have hdiv_eq : (⌊M⌋₊ : ℝ) * (r_p * Real.log (GFG.q F)) / ((r_p - ρ_arch) * Real.log (GFG.q F)) =
      (⌊M⌋₊ : ℝ) * (r_p / (r_p - ρ_arch)) := by
    field_simp [hlogq_pos.ne', (sub_pos.mpr hρr).ne']
  rw [hdiv_eq]
  have hM_nn : 0 ≤ M := by
    have := maskBaseXY_pos (Real.one_lt_rpow hc_gt hθ0)
      (Real.rpow_pos_of_pos (zero_lt_one.trans hc_gt) (1 - θ))
    unfold M sharpWeightConst; positivity
  have hfl : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM_nn
  have hrp_div_nn : 0 ≤ r_p / (r_p - ρ_arch) := div_nonneg (hρ0.trans hρr.le) (sub_pos.mpr hρr).le
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    2 * ((⌊M⌋₊ : ℝ) * (r_p / (r_p - ρ_arch)))
      ≤ 2 * (M * (r_p / (r_p - ρ_arch))) := by nlinarith
    _ = 2 * (r_p / (r_p - ρ_arch)) * ((j : ℝ) + 1) *
        (2 * (maskBaseXY (c_base ^ θ) (c_base ^ (1 - θ))) ^ l *
          c_base ^ r_p * lam ^ (-(j : ℤ)) *
          sharpWeightConst (c_base ^ θ) (c_base ^ (1 - θ)) lam *
          Real.exp ((k : ℝ) * sharpWeightExp (c_base ^ θ) (c_base ^ (1 - θ)) lam)) := by
      unfold M; ring

/-- **Master Sharp `pairZ` Expansion** (for Region 3 / `GridTwo` via `OnTower`):
combines `sharp_pairZ_cap` (no `Frame.fixed`, arbitrary `θ, c, lam`, `ExtOcc`) with
`PadicPoleBound.sharp_expansion_of_cap` at `A = q^L` and ANY `r_p > L` with `(j + k) * θ ≤ r_p`. -/
theorem sharp_pairZ_expansion {p d : ℕ} [Fact p.Prime] [NeZero d] (ho : p ≠ 2)
    (hq : (10 : ℝ) ^ 12 ≤ (p : ℝ) ^ d) {L j k : ℕ} {c Q z B : (FExt p d 1)[X]}
    (hc : GFGStep.FormDegree L j c Q) (hz : GFGStep.FormDegree L k z B)
    {θ c_base lam r_p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc_gt : 1 < c_base)
    (hlam0 : 0 < lam) (hlam_lt : lam < c_base ^ (1 - θ))
    (hLr : (L : ℝ) < r_p) (hjkr : ((j + k : ℕ) : ℝ) * θ ≤ r_p) :
    expansion (fun s => (GFGStep.pairZ (GFGStep.formAt L c Q) (GFGStep.formAt L z B) s : ℝ))
      (2 * (r_p / (r_p - (L : ℝ))) * (((j + k : ℕ) : ℝ) + 1) *
        (2 * (maskBaseXY (c_base ^ θ) (c_base ^ (1 - θ))) ^ L *
          c_base ^ r_p * lam ^ (-((j + k : ℕ) : ℤ)) *
          (sharpWeightConst (c_base ^ θ) (c_base ^ (1 - θ)) lam) ^ 2 *
          Real.exp (((j + k : ℕ) : ℝ) * sharpWeightExp (c_base ^ θ) (c_base ^ (1 - θ)) lam))) := by
  have hY := GFGStep.form_monic hc
  have hZ := GFGStep.form_monic hz
  have hdefY := GFGStep.form_defined c Q L
  have hdefZ := GFGStep.form_defined z B L
  have hrat := pairZ_rat ho hq hY hZ hdefY hdefZ
  have hr_nn : 0 ≤ r_p := (Nat.cast_nonneg L).trans hLr.le
  have hcap := sharp_pairZ_cap hY hZ hθ0 hθ1 hc_gt hlam0 hlam_lt hr_nn hjkr
  rw [Fintype.card_fin] at hcap
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos hp_pos d
  have hq_gt1 : 1 < (p : ℝ) ^ d := by linarith
  let A : ℝ := ((p : ℝ) ^ d) ^ L
  let R_p : ℝ := ((p : ℝ) ^ r_p) ^ d
  have hR_p_eq : R_p = ((p : ℝ) ^ d) ^ r_p := by
    unfold R_p; rw [← Real.rpow_natCast_mul hp_pos.le, ← Real.rpow_mul_natCast hp_pos.le]
    congr 1; ring
  have hA_ge1 : 1 ≤ A := one_le_pow₀ hq_gt1.le
  have hAR : A < R_p := by
    rw [hR_p_eq]; unfold A; rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hLr
  let M : ℝ := (((j + k : ℕ) : ℝ) + 1) * (2 * (maskBaseXY (c_base ^ θ) (c_base ^ (1 - θ))) ^ L *
    c_base ^ r_p * (lam ^ (-((j + k : ℕ) : ℤ)) *
      ((sharpWeightConst (c_base ^ θ) (c_base ^ (1 - θ)) lam) ^ 2 *
        Real.exp (((j + k : ℕ) : ℝ) * sharpWeightExp (c_base ^ θ) (c_base ^ (1 - θ)) lam))))
  have hB_ge1 : 1 ≤ R_p ^ ⌊M⌋₊ := one_le_pow₀ (hA_ge1.trans hAR.le)
  have harch : ∀ s, 1 ≤ s →
      |(GFGStep.pairZ (GFGStep.formAt L c Q) (GFGStep.formAt L z B) s : ℝ)| ≤ 1 * A ^ s := by
    intro s hs
    rw [one_mul, GFGStep.pairZ_real]
    have hcard : (Fintype.card (Fin L → FExt p d s) : ℝ) = A ^ s := by
      unfold A
      rw [Fintype.card_fun, Fintype.card_fin, card_fqSubfield p d s (NeZero.pos d) hs,
        Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1; ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun t _ => ?_).trans ?_
    · rw [abs_mul]
      exact (mul_le_mul (GFG.mu_abs _) (GFG.mu_abs _) (abs_nonneg _) zero_le_one).trans
        (by norm_num)
    · rw [sum_const, nsmul_eq_mul, mul_one]
      have hcard' : ((@Finset.univ (Fin L → FExt p d s) _).card : ℝ) = A ^ s := by
        rw [Finset.card_univ]; exact hcard
      convert hcard'.le
  have hexp := sharp_expansion_of_cap hrat zero_le_one hA_ge1 hAR hB_ge1 harch hcap
  refine hexp.mono ?_
  have hlogq_pos : 0 < Real.log ((p : ℝ) ^ d) := Real.log_pos hq_gt1
  have hlogR : Real.log (R_p ^ ⌊M⌋₊) = (⌊M⌋₊ : ℝ) * (r_p * Real.log ((p : ℝ) ^ d)) := by
    rw [Real.log_pow, hR_p_eq, Real.log_rpow hq_pos]
  have hlogRA : Real.log (R_p / A) = (r_p - (L : ℝ)) * Real.log ((p : ℝ) ^ d) := by
    rw [hR_p_eq, Real.log_div (by positivity) (by positivity),
      Real.log_rpow hq_pos]
    unfold A; rw [Real.log_pow ((p : ℝ) ^ d) L]; ring
  rw [hlogR, hlogRA]
  have hdiv_eq : (⌊M⌋₊ : ℝ) * (r_p * Real.log ((p : ℝ) ^ d)) /
      ((r_p - (L : ℝ)) * Real.log ((p : ℝ) ^ d)) = (⌊M⌋₊ : ℝ) * (r_p / (r_p - (L : ℝ))) := by
    field_simp [hlogq_pos.ne', (sub_pos.mpr hLr).ne']
  rw [hdiv_eq]
  have hM_nn : 0 ≤ M := by
    have := maskBaseXY_pos (Real.one_lt_rpow hc_gt hθ0)
      (Real.rpow_pos_of_pos (zero_lt_one.trans hc_gt) (1 - θ))
    unfold M sharpWeightConst; positivity
  have hfl : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM_nn
  have hrp_div_nn : 0 ≤ r_p / (r_p - (L : ℝ)) := div_nonneg hr_nn (sub_pos.mpr hLr).le
  calc
    2 * ((⌊M⌋₊ : ℝ) * (r_p / (r_p - (L : ℝ))))
      ≤ 2 * (M * (r_p / (r_p - (L : ℝ)))) := by nlinarith
    _ = 2 * (r_p / (r_p - (L : ℝ))) * (((j + k : ℕ) : ℝ) + 1) *
        (2 * (maskBaseXY (c_base ^ θ) (c_base ^ (1 - θ))) ^ L *
          c_base ^ r_p * lam ^ (-((j + k : ℕ) : ℤ)) *
          (sharpWeightConst (c_base ^ θ) (c_base ^ (1 - θ)) lam) ^ 2 *
          Real.exp (((j + k : ℕ) : ℝ) * sharpWeightExp (c_base ^ θ) (c_base ^ (1 - θ)) lam)) := by
      unfold M; ring

end HighLevelBounds

end LongDivisor
