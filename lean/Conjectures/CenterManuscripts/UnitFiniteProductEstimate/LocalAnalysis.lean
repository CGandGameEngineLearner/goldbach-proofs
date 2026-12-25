import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LocalReduction
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Padic

/-!
The scaled local logarithm as a limit of normalized powers. The norm
is the product-formula absolute value, so no extension of scalars or
rescaling of the metric is used.
-/
namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Filter Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K) {p r : ℕ}

structure Depth (v : FinitePlace K) (p r : ℕ) : Prop where
  prime : p.Prime
  small : v (p:K) < 1
  le : p ≤ normQ v
  deep : Module.finrank ℚ K < p^r*(p-1)

abbrev Kv := v.maximalIdeal.adicCompletion K

def liftExp (p r : ℕ) := (normQ v - 1) * p^r

def approxLog (p r : ℕ) (x : K) (n : ℕ) : Kv v :=
  FinitePlace.embedding v.maximalIdeal (((x ^ liftExp v p r) ^ (p^n) - 1) / (p:K)^n)

def localLog (p r : ℕ) (x : K) : Kv v := limUnder atTop (approxLog v p r x)

lemma remainder_prime (hp : p.Prime) {a : K} (ha : v (1-a) < 1) :
    v (a^p-1-(a-1)*p) ≤ v (1-a)^2 := by
  rw [swap_sub] at ha
  rw [binomial_expand a hp.two_le, add_assoc, add_sub_cancel_left, swap_sub v 1 a]
  refine (FinitePlace.add_le _ _ _).trans (max_le ?_ ?_)
  · exact (middle_bound v hp a ha).trans (mul_le_of_le_one_right
      (sq_nonneg _) (nat_le_one v _))
  rw [map_pow]
  exact pow_le_pow_of_le_one (apply_nonneg _ _) ha.le hp.two_le

variable {v} (D : Depth v p r) {x y : K}
include D

lemma Depth.pos : 0 < v (p:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr D.prime.ne_zero)

lemma Depth.pow_norm (hx : v x = 1) (n : ℕ) :
    v (1 - (x ^ liftExp v p r) ^ (p^n)) = v (1 - x ^ liftExp v p r) * v (p:K)^n := by
  have h := all_units_deep v D.prime D.small D.le D.deep hx
  simpa only [liftExp,Nat.cast_pow, map_pow] using lifting v D.prime D.small (p^n) h.1 h.2

lemma Depth.approx_norm (hx : v x = 1) (n : ℕ) :
    ‖approxLog v p r x n‖ = v (1 - x ^ liftExp v p r) := by
  rw [approxLog, FinitePlace.norm_embedding_eq, map_div₀, map_pow, swap_sub,
    D.pow_norm hx, mul_div_cancel_right₀ _ (pow_ne_zero _ D.pos.ne')]

lemma Depth.approx_step (hx : v x = 1) (n : ℕ) :
    dist (approxLog v p r x n) (approxLog v p r x (n+1)) ≤ (v (p:K))⁻¹ * v (p:K)^n := by
  let a := x ^ liftExp v p r
  have h1 : v (1-a) < 1 := (all_units_deep v D.prime D.small D.le D.deep hx).1
  have h2 := D.pow_norm hx n
  have h3 : v (1-a^(p^n)) ≤ v (p:K)^n := h2.trans_le
    (mul_le_of_le_one_left (pow_nonneg (apply_nonneg _ _) _) h1.le)
  have h4' : v (1-a^(p^n)) < 1 := h2.trans_lt
    ((mul_le_of_le_one_right (apply_nonneg _ _) (pow_le_one₀ D.pos.le D.small.le)).trans_lt h1)
  have h5 := (remainder_prime v D.prime h4').trans
    (pow_le_pow_left₀ (apply_nonneg _ _) h3 2)
  rw [dist_comm, dist_eq_norm, approxLog, approxLog, ← map_sub, FinitePlace.norm_embedding_eq,
    pow_succ p n, pow_mul, pow_succ (p:K)]
  have he (b : K) : (b^p-1)/((p:K)^n*p) - (b-1)/(p:K)^n =
      (b^p-1-(b-1)*p)/((p:K)^n*p) := by
    have : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr D.prime.ne_zero
    field_simp
  rw [he, map_div₀, map_mul, map_pow, div_le_iff₀ (mul_pos (pow_pos D.pos n) D.pos)]
  refine h5.trans_eq ?_
  have := D.pos
  field_simp

lemma Depth.approx_tendsto (hx : v x = 1) :
    Tendsto (approxLog v p r x) atTop (𝓝 (localLog v p r x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ D.small (D.approx_step hx)))

theorem Depth.log_norm (hx : v x = 1) :
    ‖localLog v p r x‖ = v (1 - x ^ liftExp v p r) := by
  have h := (D.approx_tendsto hx).norm
  simp only [D.approx_norm hx] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem Depth.log_mul (hx : v x = 1) (hy : v y = 1) :
    localLog v p r (x*y) = localLog v p r x + localLog v p r y := by
  let f := FinitePlace.embedding (K := K) v.maximalIdeal
  have hp : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr D.prime.ne_zero
  have hz : Tendsto (fun n : ℕ ↦ f ((p:K)^n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [f,FinitePlace.norm_embedding_eq,norm_pow,map_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one D.pos.le D.small
  have he (a b c : K) (hc : c ≠ 0) :
      (a*b-1)/c = (a-1)/c + (b-1)/c + c*((a-1)/c)*((b-1)/c) := by
    field_simp
    ring
  have hh := ((D.approx_tendsto hx).add (D.approx_tendsto hy)).add
    ((hz.mul (D.approx_tendsto hx)).mul (D.approx_tendsto hy))
  rw [zero_mul, zero_mul, add_zero] at hh
  refine tendsto_nhds_unique (D.approx_tendsto (show v (x*y) = 1 by rw [map_mul,hx,hy,one_mul]))
    (hh.congr (fun n ↦ ?_))
  dsimp only [f,approxLog]
  rw [mul_pow x y, mul_pow, he _ _ _ (pow_ne_zero n hp), map_add,map_add,
    map_mul _ (_ * _),map_mul]

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- LocalLogs

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {ι : Type} [Fintype ι]

namespace Depth
variable (D : Depth v p r) {x : K}
include D

lemma log_one : localLog v p r 1 = 0 := by
  have h := D.log_mul (map_one v) (map_one v)
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma log_inv (hx : v x = 1) : localLog v p r x⁻¹ = -localLog v p r x := by
  have h0 : x ≠ 0 := FinitePlace.pos_iff.mp (hx.symm ▸ zero_lt_one : 0 < v x)
  have h := D.log_mul hx (show v x⁻¹ = 1 by rw [map_inv₀,hx,inv_one])
  rw [mul_inv_cancel₀ h0, D.log_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma log_pow (hx : v x = 1) (n : ℕ) :
    localLog v p r (x^n) = (n : Kv v) * localLog v p r x := by
  induction n with
  | zero => simp [D.log_one]
  | succ n ih =>
    have hn : v (x^n) = 1 := by rw [map_pow,hx,one_pow]
    rw [pow_succ, D.log_mul hn hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma log_zpow (hx : v x = 1) (b : ℤ) :
    localLog v p r (x^b) = (b : Kv v) * localLog v p r x := by
  obtain ⟨n, rfl|rfl⟩ := Int.eq_nat_or_neg b
  · rw [zpow_natCast, D.log_pow hx, Int.cast_natCast]
  · have hn : v (x^n) = 1 := by rw [map_pow,hx,one_pow]
    rw [zpow_neg, zpow_natCast, D.log_inv hn, D.log_pow hx, Int.cast_neg,
      Int.cast_natCast, neg_mul]

omit [Fintype ι] in
lemma log_prod {u : ι → K} (hu : ∀ i, v (u i) = 1) (s : Finset ι) :
    localLog v p r (∏ i ∈ s, u i) = ∑ i ∈ s, localLog v p r (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.log_one]
  | @insert a s ha ih =>
    have h : v (∏ i ∈ s, u i) = 1 := by simp [map_prod,hu]
    rw [prod_insert ha, sum_insert ha, D.log_mul (hu a) h, ih]

end Depth

variable (v)

def uniformizer := (v.maximalIdeal.valuation_exists_uniformizer K).choose

lemma uniformizer_ne : uniformizer v ≠ 0 :=
  v.maximalIdeal.valuation_uniformizer_ne_zero K

lemma uniformizer_val : v (uniformizer v) = (normQ v : ℝ) ^ (-1:ℤ) := by
  rw [place_zpow v (uniformizer_ne v),ord,neg_neg]
  unfold uniformizer
  rw [(v.maximalIdeal.valuation_exists_uniformizer K).choose_spec,WithZero.log_exp]

def localUnit (x : K) := x / uniformizer v ^ ord v x

lemma localUnit_val {x : K} (h : x ≠ 0) : v (localUnit v x) = 1 := by
  rw [localUnit, map_div₀, map_zpow₀, uniformizer_val, ← zpow_mul, neg_one_mul, place_zpow v h]
  have hq := normQ_gt v
  exact div_self (by positivity)

lemma localUnit_eq {x : K} (h : v x = 1) : localUnit v x = x := by
  have hx : x ≠ 0 := FinitePlace.pos_iff.mp (by rw [h]; exact zero_lt_one : 0 < v x)
  have he := neg_log_eq v hx
  rw [h,Real.log_one,neg_zero] at he
  have ho : ord v x = 0 := by
    exact_mod_cast (mul_eq_zero.mp he.symm).resolve_right (logQ_pos v).ne'
  rw [localUnit,ho,zpow_zero,div_one]

lemma localUnit_prod {u : ι → K} (hu : ∀ i, u i ≠ 0) {t : ι → ℤ}
    (hv : v (∏ i, u i ^ t i) = 1) :
    ∏ i, localUnit v (u i) ^ t i = ∏ i, u i ^ t i := by
  classical
  have he (s : Finset ι) :
      ∏ i ∈ s, (uniformizer v ^ ord v (u i)) ^ t i =
        uniformizer v ^ (∑ i ∈ s, t i * ord v (u i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ (uniformizer_ne v),
        mul_comm (t a), zpow_mul]
  simp only [localUnit, div_zpow,prod_div_distrib, he,ord_relation v hu hv,zpow_zero,div_one]

def form (p r : ℕ) (u : ι → K) (t : ι → ℤ) : Kv v :=
  ∑ i, (t i : Kv v) * localLog v p r (localUnit v (u i))

theorem form_norm {u : ι → K} {t : ι → ℤ} (D : Depth v p r)
    (hu : ∀ i, u i ≠ 0) (hv : v (∏ i, u i ^ t i) = 1) :
    ‖form v p r u t‖ = v (1 - (∏ i, u i ^ t i) ^ liftExp v p r) := by
  have h (i : ι) : v (localUnit v (u i) ^ t i) = 1 := by
    rw [map_zpow₀, localUnit_val v (hu i), one_zpow]
  rw [← D.log_norm hv]
  congr 1
  unfold form
  conv_rhs => rw [← localUnit_prod v hu hv, D.log_prod h]
  exact sum_congr rfl fun i _ ↦ (D.log_zpow (localUnit_val v (hu i)) _).symm

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Radius

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}

def loss (v : FinitePlace K) (p : ℕ) : ℝ := -log (v (p:K)) / ((p-1:ℕ):ℝ)

lemma Depth.loss_pos (D : Depth v p r) : 0 < loss v p :=
  div_pos (neg_pos.mpr (log_neg D.pos D.small)) (by exact_mod_cast Nat.sub_pos_of_lt D.prime.one_lt)

/-- Raising a principal unit to p improves the order by at least the smaller
of multiplication by p and addition of the order of p. -/
lemma improve {x : K} (hp : p.Prime) (hvp : v (p:K) < 1) (hx : v (1-x)<1) (hne : 1-x^p ≠ 0)
    (h : v (1-x)^(p-1) < v (p:K)) :
    loss v p + log (normQ v)/2 ≤ -log (v (1-x^p)) := by
  have he := (prime_step v hp hx).1 h
  have hpos : 0 < v (1-x^p) := FinitePlace.pos_iff.mpr hne
  have hp' : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpos' : 0 < v (p:K) := FinitePlace.pos_iff.mpr hp'
  have ha := pos_of_mul_pos_left (he ▸ hpos : 0 < v (1-x)*v (p:K)) hpos'.le
  have h1 := log_le_log (by positivity) h.le
  rw [Real.log_pow] at h1
  have h2 : loss v p ≤ -log (v (1-x)) := by
    have h0 : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
    rw [loss, div_le_iff₀ h0]; linarith
  have h3 : log (normQ v)/2 ≤ -log (v (p:K)) := by
    linarith [discrete v hp' hvp, logQ_pos v]
  rw [he,log_mul ha.ne' hpos'.ne']
  linarith

lemma Depth.radius (D : Depth v p r) (hr : 2 * Module.finrank ℚ K < p^r * (p-1))
    {x : K} (hx : v x = 1) :
    ‖localLog v p r x‖ ≤ exp (-(loss v p + log (normQ v)/2)) := by
  let y := x^(normQ v-1)
  have hy : v (1-y)<1 := pow_residue v hx
  rw [D.log_norm hx, liftExp, pow_mul]
  change v (1-y^(p^r)) ≤ _
  by_cases hz : 1-y^(p^r) = 0
  · rw [hz,map_zero]; exact (exp_pos _).le
  have hpos : 0 < v (1-y^(p^r)) := FinitePlace.pos_iff.mpr hz
  rw [← log_le_iff_le_exp hpos, ← neg_le_neg_iff, neg_neg]
  have hq := logQ_pos v
  have h2 := D.prime.two_le
  have hp := D.prime.pos
  suffices h : loss v p + log (normQ v)/2 ≤ -log (v (1-y^(p^r))) from h
  have hpow : v (1-y^(p^r)) ≤ v (1-y)^(p^r) ∨
      loss v p + log (normQ v)/2 ≤ -log (v (1-y^(p^r))) := by
    cases r with
    | zero => left; simp
    | succ k =>
      have ha := power_progress v D.prime D.small hy k
      rw [pow_succ, pow_mul] at hz ⊢
      rcases lt_or_ge (v (1-y^(p^k))^(p-1)) (v (p:K)) with hb | hb
      · exact Or.inr (improve D.prime D.small ha.1 hz hb)
      left
      rw [pow_mul]
      exact ((prime_step v D.prime ha.1).2 hb).trans
        (pow_le_pow_left₀ (apply_nonneg _ _) (ha.2.resolve_left (not_lt.mpr hb)) _)
  rcases hpow with h | h
  swap
  · exact h
  have hy0 : 1-y ≠ 0 := by
    intro e
    have : y = 1 := (sub_eq_zero.mp e).symm
    simp [this] at hz
  have hf := log_le_log hpos h
  rw [Real.log_pow] at hf
  have hk := mul_le_mul_of_nonneg_left (discrete v hy0 hy)
    (Nat.cast_nonneg (p^r) (α := ℝ))
  have hl : loss v p ≤ (↑(p^r:ℕ):ℝ) * log (normQ v)/2 := by
    rw [loss,div_le_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt D.prime.one_lt)]
    have h1 := mul_le_mul_of_nonneg_left (log_le_log (by positivity : 0 < (p:ℝ))
      (Nat.cast_le.mpr D.le)) (Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ))
    have h2' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hr.le) hq.le
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h2'
    linarith only [h1,h2',nat_local v D.prime.ne_zero]
  have h3 : (1:ℝ) ≤ (↑(p^r:ℕ):ℝ) := by exact_mod_cast (pow_pos hp r)
  linarith only [hl,hf,hk,mul_le_mul_of_nonneg_right h3 hq.le]

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Hyperplane

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {s : ℕ} {v : FinitePlace K} {p r : ℕ}
  {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}

lemma integral_coeff (v : FinitePlace K) (n : ℤ) : ‖(n:Kv v)‖ ≤ 1 := by
  rw [← map_intCast (FinitePlace.embedding (K := K) v.maximalIdeal),FinitePlace.norm_embedding_eq]
  exact IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v) (v_neg v)
    (FinitePlace.add_le v)

lemma unit_coeff (hp : p.Prime) (hv : v (p:K) < 1) {c : ℤ} (hc : ¬ (p:ℤ) ∣ c) :
    ‖(c:Kv v)‖ = 1 := by
  have hcp : p.Coprime c.natAbs := hp.coprime_iff_not_dvd.mpr (mt Int.ofNat_dvd_left.mpr hc)
  have hcop : IsCoprime (p:ℤ) c :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcp)
  have hm : (p:𝓞 K) ∈ v.maximalIdeal.asIdeal :=
    (integer_lt v _).mp (by simpa only [map_natCast] using hv)
  have h : IsCoprime (p:𝓞 K) (c:𝓞 K) := by simpa using hcop.map (algebraMap ℤ (𝓞 K))
  obtain ⟨a,b,hab⟩ := h
  rw [← map_intCast (FinitePlace.embedding (K := K) v.maximalIdeal),FinitePlace.norm_embedding_eq,
    ← map_intCast (algebraMap (𝓞 K) K),integer_eq]
  intro h'
  have h1 := v.maximalIdeal.asIdeal.add_mem (Ideal.mul_mem_left _ a hm)
    (Ideal.mul_mem_left _ b h')
  rw [hab] at h1
  exact v.maximalIdeal.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

def logs (v : FinitePlace K) (p r : ℕ) (u : Fin (s-1) → K) (i : Fin (s-1)) : Kv v :=
  localLog v p r (localUnit v (u i))

variable (h : LocalForm (s := s) v u t B p r)
include h

lemma LocalForm.config : Depth v p r := by
  obtain ⟨f,hf,he⟩ := h.norm
  exact ⟨h.prime,h.prime_lt,he.symm ▸ Nat.le_self_pow hf.ne' p,h.depth⟩

lemma LocalForm.form_eq :
    ‖form v p r u t‖ = v (1-(∏ i, u i ^ t i) ^ ((normQ v-1) * p^r)) :=
  form_norm v h.config h.nonzero h.unit

theorem LocalForm.form_ne : form v p r u t ≠ 0 := by
  have hq := normQ_gt v
  have hp := h.prime.pos
  have hm : 0 < (normQ v-1) * p^r := Nat.mul_pos (Nat.sub_pos_of_lt hq) (by positivity)
  rw [← norm_pos_iff,h.form_eq]
  exact FinitePlace.pos_iff.mpr
    (sub_ne_zero.mpr (monomial_not_root h.indep h.primitive.ne _ hm).symm)

lemma LocalForm.log_bound (i : Fin (s-1)) :
    ‖logs (s := s) v p r u i‖ ≤ exp (-(loss v p + log (normQ v)/2)) :=
  h.config.radius h.margin (localUnit_val v (h.nonzero i))

lemma LocalForm.coeff_unit : ∃ i, ‖(t i : Kv v)‖ = 1 := by
  obtain ⟨i,hi⟩ := h.primitive.prime_unit h.prime
  exact ⟨i,unit_coeff h.prime h.prime_lt hi⟩

theorem LocalForm.project :
    ∃ (j : Fin (s-1)) (l : Fin (s-1) → Kv v), ‖(t j : Kv v)‖ = 1 ∧
      (∑ i, (t i : Kv v) * l i) = 0 ∧
      (∀ i, i ≠ j → l i = logs (s := s) v p r u i) ∧
      (∀ i, ‖logs (s := s) v p r u i - l i‖ ≤ ‖form v p r u t‖) ∧
      (∀ i, ‖l i‖ ≤ exp (-(loss v p + log (normQ v)/2))) := by
  obtain ⟨j,hj⟩ := h.coeff_unit
  let a := logs (s := s) v p r u
  let F := form v p r u t
  let E := F / (t j:Kv v)
  let l := fun i ↦ a i - if i = j then E else 0
  have hE : ‖E‖ = ‖F‖ := by unfold E; rw [norm_div,hj,div_one]
  have hF : ‖F‖ ≤ exp (-(loss v p + log (normQ v)/2)) := by
    unfold F
    rw [form_norm v h.config h.nonzero h.unit, ← h.config.log_norm h.unit]
    exact h.config.radius h.margin h.unit
  refine ⟨j,l,hj,?_,?_,?_,?_⟩
  · have htj : (t j:Kv v) ≠ 0 := norm_ne_zero_iff.mp (by rw [hj]; exact one_ne_zero)
    simp only [l,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,
      ite_true]
    exact sub_eq_zero.mpr (mul_div_cancel₀ F htj).symm
  · intro i hi
    simp [l,hi,a]
  · intro i
    change ‖a i - (a i - if i = j then E else 0)‖ ≤ ‖F‖
    rw [sub_sub_cancel]
    split
    · exact hE.le
    · rw [norm_zero]; exact norm_nonneg _
  · intro i
    unfold l
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.log_bound i) ?_)
    rw [norm_neg]
    split
    · exact hE.trans_le hF
    · rw [norm_zero]; positivity

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Factorials

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}

theorem completion_charZero (v : FinitePlace K) : CharZero (Kv v) := by
  let f := FinitePlace.embedding (K := K) v.maximalIdeal
  exact ⟨fun m n h ↦ Nat.cast_injective (R := K) (f.injective
    (by rw [map_natCast,map_natCast]; exact h))⟩

namespace Depth
variable (D : Depth v p r)
include D

theorem norm_nat {n : ℕ} (hn : n ≠ 0) :
    ‖(n:Kv v)‖ = v (p:K)^multiplicity p n := by
  have : Fact p.Prime := ⟨D.prime⟩
  obtain ⟨m,hm⟩ := pow_multiplicity_dvd p n
  have hnd : ¬ p ∣ m := by
    intro h
    apply pow_succ_multiplicity_not_dvd hn (p := p)
    rw [pow_succ]
    exact (mul_dvd_mul_left (p^multiplicity p n) h).trans (dvd_of_eq hm.symm)
  have hu := unit_coeff D.prime D.small (c := m) (mt Int.natCast_dvd_natCast.mp hnd)
  rw [Int.cast_natCast] at hu
  have he : ‖(p:Kv v)‖ = v (p:K) := by
    rw [← map_natCast (FinitePlace.embedding (K := K) v.maximalIdeal),FinitePlace.norm_embedding_eq]
  conv_lhs => rw [hm,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,hu,mul_one,he]

theorem factorial_loss (n : ℕ) :
    ‖(n.factorial:Kv v)‖⁻¹ ≤ exp (n * loss v p) := by
  have : Fact p.Prime := ⟨D.prime⟩
  rw [D.norm_nat n.factorial_ne_zero, ← log_le_iff_le_exp (by have := D.pos; positivity),
    Real.log_inv, Real.log_pow]
  have hp : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt D.prime.one_lt
  have hm : (p-1) * multiplicity p n.factorial ≤ n := by
    rw [D.prime.sub_one_mul_multiplicity_factorial]
    exact Nat.sub_le _ _
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hm)
    (neg_nonneg.mpr (log_neg D.pos D.small).le)
  rw [Nat.cast_mul] at h
  rw [loss, ← mul_div_assoc, le_div_iff₀ hp]
  linarith only [h]

theorem exp_term {z : Kv v} (hz : ‖z‖ ≤ exp (-(loss v p + log (normQ v)/2))) (n : ℕ) :
    ‖z^n / (n.factorial:Kv v)‖ ≤ exp (-(log (normQ v)/2))^n := by
  rw [norm_div,norm_pow,div_eq_mul_inv]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz n) (D.factorial_loss n)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul,← exp_add,← exp_nat_mul]
  congr 1
  ring

theorem exp_summable {z : Kv v} (hz : ‖z‖ ≤ exp (-(loss v p + log (normQ v)/2))) :
    Summable fun n : ℕ ↦ z^n / (n.factorial:Kv v) := by
  have h : exp (-(log (normQ v)/2)) < 1 := exp_lt_one_iff.mpr (by linarith [logQ_pos v])
  exact Summable.of_norm_bounded (summable_geometric_of_lt_one (exp_pos _).le h)
    (D.exp_term hz)

end Depth
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Jets

/-! Nonarchimedean bounds for replacing logarithms by vectors in the kernel of t. -/
namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {ι κ : Type} [Fintype ι]

section Ultra
variable {F : Type} [NormedField F] [IsUltrametricDist F] {R : ℝ}

lemma norm_sum_bound (s : Finset κ) {f : κ → F} (hR : 0 ≤ R) (h : ∀ j ∈ s, ‖f j‖ ≤ R) :
    ‖∑ j ∈ s, f j‖ ≤ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (mem_insert_self _ _)) (ih fun j hj ↦ h j (mem_insert_of_mem hj)))

lemma norm_pow_sub {x y : F} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (n : ℕ) :
    ‖x^(n+1)-y^(n+1)‖ ≤ R^n * ‖x-y‖ := by
  have hR := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have he : x^(n+1+1)-y^(n+1+1) =
        x * (x^(n+1)-y^(n+1)) + (x-y)*y^(n+1) := by ring
    rw [he]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul,pow_succ' R, mul_assoc]
      exact mul_le_mul hx ih (norm_nonneg _) hR
    rw [norm_mul,norm_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
end Ultra

def frequency (a : ι → ℤ) (l : ι → Kv v) : Kv v := ∑ i, (a i:Kv v) * l i

lemma frequency_le {l : ι → Kv v} {R : ℝ} (hR : 0 ≤ R) (hl : ∀ i, ‖l i‖ ≤ R)
    (a : ι → ℤ) : ‖frequency a l‖ ≤ R := by
  refine norm_sum_bound _ hR fun i _ ↦ ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (integral_coeff v _)).trans (hl i)

lemma frequency_delta {l l' : ι → Kv v} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i, ‖l i - l' i‖ ≤ ε) (a : ι → ℤ) :
    ‖frequency a l - frequency a l'‖ ≤ ε := by
  rw [frequency,frequency,← sum_sub_distrib]
  refine norm_sum_bound _ he fun i _ ↦ ?_
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (integral_coeff v _)).trans (h i)

/-- Divided derivatives at a fixed interpolation node. The node values and
auxiliary polynomial coefficients are both included in c. -/
def jet (s : Finset κ) (c : κ → Kv v) (a : κ → ι → ℤ) (l : ι → Kv v) (n : ℕ) : Kv v :=
  ∑ j ∈ s, c j * (frequency (a j) l ^ n / (n.factorial:Kv v))

variable {s : Finset κ} {c : κ → Kv v} {a : κ → ι → ℤ} {l l' : ι → Kv v}
    {ε : ℝ} (D : Depth v p r)
include D

theorem jet_le (hc : ∀ j ∈ s, ‖c j‖ ≤ 1)
    (hl : ∀ i, ‖l i‖ ≤ exp (-(loss v p + log (normQ v)/2))) (n : ℕ) :
    ‖jet s c a l n‖ ≤ exp (-(log (normQ v)/2))^n := by
  refine norm_sum_bound _ (by positivity) fun j hj ↦ ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc j hj)).trans
    (D.exp_term (frequency_le (exp_pos _).le hl _) n)

/-- No factor depending on the number of terms. The factorial cost of the
first derivative remains while every additional order gains q^(-1/2). -/
theorem jet_delta (hc : ∀ j ∈ s, ‖c j‖ ≤ 1)
    (hl : ∀ i, ‖l i‖ ≤ exp (-(loss v p + log (normQ v)/2)))
    (hl' : ∀ i, ‖l' i‖ ≤ exp (-(loss v p + log (normQ v)/2)))
    (he : 0 ≤ ε) (h : ∀ i, ‖l i - l' i‖ ≤ ε) (n : ℕ) :
    ‖jet s c a l (n+1) - jet s c a l' (n+1)‖ ≤
      exp (loss v p) * ε * exp (-(log (normQ v)/2))^n := by
  rw [jet,jet,← sum_sub_distrib]
  refine norm_sum_bound _ (by positivity) fun j hj ↦ ?_
  rw [← mul_sub,← sub_div,norm_mul,norm_div,div_eq_mul_inv]
  refine (mul_le_of_le_one_left (by positivity) (hc j hj)).trans ?_
  have hf := norm_pow_sub (frequency_le (exp_pos _).le hl (a j))
    (frequency_le (exp_pos _).le hl' (a j)) n
  have hf' := hf.trans (mul_le_mul_of_nonneg_left (frequency_delta he h _) (by positivity))
  refine (mul_le_mul hf' (D.factorial_loss (n+1)) (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul,← exp_nat_mul,Nat.cast_add,Nat.cast_one]
  rw [mul_right_comm _ ε, ← exp_add, mul_right_comm _ ε, ← exp_add]
  congr 2
  ring

theorem jet_of_vanish (hc : ∀ j ∈ s, ‖c j‖ ≤ 1)
    (hl : ∀ i, ‖l i‖ ≤ exp (-(loss v p + log (normQ v)/2)))
    (hl' : ∀ i, ‖l' i‖ ≤ exp (-(loss v p + log (normQ v)/2)))
    (he : 0 ≤ ε) (h : ∀ i, ‖l i - l' i‖ ≤ ε) {n : ℕ} (hz : jet s c a l' n = 0) :
    ‖jet s c a l n‖ ≤ exp (loss v p) * ε := by
  cases n with
  | zero =>
    have heq : jet s c a l 0 = jet s c a l' 0 := by simp [jet]
    rw [heq,hz,norm_zero]; positivity
  | succ n =>
    have hh := jet_delta (a := a) D hc hl hl' he h n
    rw [hz,sub_zero] at hh
    have hq : exp (-(log (normQ v)/2)) ≤ 1 :=
      exp_le_one_iff.mpr (by linarith [logQ_pos v])
    exact hh.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (exp_pos _).le hq))

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Series

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}

def expKv (z : Kv v) : Kv v := ∑' n : ℕ, z^n / (n.factorial:Kv v)
def rad (v : FinitePlace K) (p : ℕ) := exp (-(loss v p + log (normQ v)/2))

namespace Depth
variable (D : Depth v p r) {x y : Kv v}
include D

theorem exp_abs (hx : ‖x‖ ≤ rad v p) :
    Summable fun n : ℕ ↦ ‖x^n / (n.factorial:Kv v)‖ := by
  have h : exp (-(log (normQ v)/2)) < 1 := exp_lt_one_iff.mpr (by linarith [logQ_pos v])
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (D.exp_term hx)
    (summable_geometric_of_lt_one (exp_pos _).le h)

theorem exp_add (hx : ‖x‖ ≤ rad v p) (hy : ‖y‖ ≤ rad v p) :
    expKv (x+y) = expKv x * expKv y := by
  have := completion_charZero v
  unfold expKv
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (D.exp_abs hx) (D.exp_abs hy)]
  refine tsum_congr fun n ↦ ?_
  rw [add_pow,sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose _ (Nat.le_of_lt_succ (mem_range.mp hi))]
  have hn : (n.factorial : Kv v) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

theorem exp_nat (hx : ‖x‖ ≤ rad v p) (a : ℕ) :
    expKv ((a:Kv v)*x) = expKv x ^ a := by
  induction a with
  | zero =>
    have := completion_charZero v
    rw [Nat.cast_zero,zero_mul,pow_zero,expKv,tsum_eq_single 0]
    · simp
    intro n hn
    simp [hn]
  | succ a ih =>
    have h : ‖(a:Kv v)*x‖ ≤ rad v p := by
      rw [norm_mul]
      have ha : ‖(a:Kv v)‖ ≤ 1 := by simpa using integral_coeff v a
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hx
    rw [Nat.cast_succ,add_mul,one_mul,D.exp_add h hx,ih,pow_succ]

lemma factorial_succ_loss (n : ℕ) :
    ‖((n+1).factorial:Kv v)‖⁻¹ ≤ exp (n * loss v p) := by
  have : Fact p.Prime := ⟨D.prime⟩
  rw [D.norm_nat (n+1).factorial_ne_zero, ← log_le_iff_le_exp (by have := D.pos; positivity),
    Real.log_inv, Real.log_pow]
  have hp : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt D.prime.one_lt
  have hm : (p-1) * multiplicity p (n+1).factorial ≤ n :=
    Nat.le_of_lt_succ (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n))
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hm)
    (neg_nonneg.mpr (log_neg D.pos D.small).le)
  rw [Nat.cast_mul] at h
  rw [loss, ← mul_div_assoc, le_div_iff₀ hp]
  linarith only [h]

omit D in
lemma exp_disc (hx : ‖x‖ ≤ rad v p) : ‖x‖ * exp (loss v p) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right hx (exp_pos (loss v p)).le
  rw [rad,← Real.exp_add] at h
  exact h.trans (exp_le_one_iff.mpr (by linarith [logQ_pos v]))

lemma exp_tail (hx : ‖x‖ ≤ rad v p) (j n : ℕ) :
    ‖x^(n+j+1) / ((n+j+1).factorial:Kv v)‖ ≤ ‖x‖ * (‖x‖ * exp (loss v p))^j := by
  rw [norm_div,norm_pow,div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left (D.factorial_succ_loss (n+j)) (by positivity)).trans ?_
  rw [Real.exp_nat_mul,pow_succ',mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) (exp_disc hx) (by omega)) (norm_nonneg _)

lemma exp_tail_sum (hx : ‖x‖ ≤ rad v p) (j : ℕ) :
    ‖∑' n : ℕ, x^(n+j+1) / ((n+j+1).factorial:Kv v)‖ ≤ ‖x‖ * (‖x‖ * exp (loss v p))^j :=
  (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le (D.exp_tail hx j))

lemma exp_close (hx : ‖x‖ ≤ rad v p) : ‖expKv x - 1‖ ≤ ‖x‖ := by
  have h := D.exp_tail_sum hx 0
  rw [expKv,(D.exp_summable hx).tsum_eq_zero_add]
  simpa using h

lemma exp_linear (hx : ‖x‖ ≤ rad v p) :
    ‖expKv x - 1 - x‖ ≤ ‖x‖^2 * exp (loss v p) := by
  have h := D.exp_tail_sum hx 1
  have h1 := D.exp_summable hx
  have h2 := (summable_nat_add_iff 1).mpr h1
  rw [expKv,h1.tsum_eq_zero_add,h2.tsum_eq_zero_add]
  simpa [sq,mul_assoc] using h

end Depth
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- ExpLog

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Filter Topology Real
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}

namespace Depth
variable (D : Depth v p r)
include D

theorem completion_lifting {z : Kv v} (hz : ‖1-z‖ < 1) (hs : ‖1-z‖^(p-1) < v (p:K))
    (n : ℕ) : ‖1-z^n‖ = ‖1-z‖ * v (n:K) := by
  let f := FinitePlace.embedding (K := K) v.maximalIdeal
  have hd : DenseRange f := v.maximalIdeal.denseRange_algebraMap K
  suffices h : 1 ≤ ‖1-z‖ ∨ v (p:K) ≤ ‖1-z‖^(p-1) ∨ ‖1-z^n‖ = ‖1-z‖ * v (n:K) from
    (h.resolve_left hz.not_ge).resolve_left hs.not_ge
  refine hd.induction_on (p := fun b ↦ 1 ≤ ‖1-b‖ ∨ v (p:K) ≤ ‖1-b‖^(p-1) ∨
    ‖1-b^n‖ = ‖1-b‖ * v (n:K)) z ?_ ?_
  · change IsClosed ({b : Kv v | 1 ≤ ‖1-b‖} ∪
      ({b : Kv v | v (p:K) ≤ ‖1-b‖^(p-1)} ∪ {b : Kv v | ‖1-b^n‖ = ‖1-b‖ * v (n:K)}))
    exact (isClosed_le continuous_const (by fun_prop)).union
      ((isClosed_le continuous_const (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop)))
  intro a
  have hn (x : K) : ‖1-f x‖ = v (1-x) := by
    rw [← FinitePlace.norm_embedding_eq v, map_sub, map_one]
  rw [← map_pow,hn,hn]
  exact or_iff_not_imp_left.mpr fun ha ↦ or_iff_not_imp_left.mpr fun hb ↦
    lifting v D.prime D.small n (lt_of_not_ge ha) (lt_of_not_ge hb)

omit D in
lemma cast_norm : ‖(p:Kv v)‖ = v (p:K) := by
  rw [← map_natCast (FinitePlace.embedding (K := K) v.maximalIdeal), FinitePlace.norm_embedding_eq]

lemma exp_limit {x : Kv v} (hx : ‖x‖ ≤ rad v p) :
    Tendsto (fun n : ℕ ↦ ((expKv x)^(p^n)-1) / (p:Kv v)^n) atTop (𝓝 x) := by
  let f := fun n : ℕ ↦ ((expKv x)^(p^n)-1) / (p:Kv v)^n
  have hp : (p:Kv v) ≠ 0 := norm_ne_zero_iff.mp ((cast_norm (v := v) (p := p)).trans_ne D.pos.ne')
  have he (n : ℕ) : ‖f n - x‖ ≤ (‖x‖^2 * exp (loss v p)) * v (p:K)^n := by
    have hb : ‖(↑(p^n:ℕ):Kv v) * x‖ ≤ rad v p := by
      rw [Nat.cast_pow,norm_mul,norm_pow,(cast_norm (v := v) (p := p))]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ D.pos.le D.small.le)).trans hx
    have h := D.exp_linear hb
    rw [D.exp_nat hx (p^n),Nat.cast_pow,norm_mul,norm_pow,(cast_norm (v := v) (p := p))] at h
    unfold f
    rw [div_sub' (pow_ne_zero n hp),norm_div,norm_pow,(cast_norm (v := v) (p := p)),
      div_le_iff₀ (pow_pos D.pos _)]
    convert h using 1
    ring
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one D.pos.le D.small).const_mul
    (‖x‖^2 * exp (loss v p))
  rw [mul_zero] at ht
  have hh : Tendsto (fun n ↦ f n - x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) he ht)
  simpa using hh.add_const x

theorem exp_log (hr : 2 * Module.finrank ℚ K < p^r*(p-1)) {x : K} (hx : v x = 1) :
    expKv (localLog v p r x) = FinitePlace.embedding v.maximalIdeal (x^liftExp v p r) := by
  let y := FinitePlace.embedding v.maximalIdeal (x^liftExp v p r)
  let z := expKv (localLog v p r x)
  have hy : ‖y‖ = 1 := by unfold y; rw [FinitePlace.norm_embedding_eq,map_pow,hx,one_pow]
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
  have hx' := D.radius hr hx
  have hc := D.exp_close hx'
  have hu := D.log_norm hx
  have hy' : ‖y-1‖ = v (1-x^liftExp v p r) := by
    rw [← FinitePlace.norm_embedding_eq v, map_sub, map_one, norm_sub_rev]
  have hq : ‖1-z/y‖ ≤ v (1-x^liftExp v p r) := by
    rw [norm_sub_rev, div_sub_one hy0, norm_div,hy,div_one,
      show z-y = (z-1)+ -(y-1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc.trans_eq hu) ?_)
    rw [norm_neg,hy']
  have hr' := all_units_deep v D.prime D.small D.le D.deep hx
  have h1 := hq.trans_lt hr'.1
  have h2 := (pow_le_pow_left₀ (norm_nonneg _) hq (p-1)).trans_lt hr'.2
  have hz := D.exp_limit hx'
  have ht := (hz.sub (D.approx_tendsto hx)).norm
  have he (n : ℕ) :
      ‖((expKv (localLog v p r x))^(p^n)-1) / (p:Kv v)^n - approxLog v p r x n‖ =
        ‖1-z/y‖ := by
    have hl := D.completion_lifting h1 h2 (p^n)
    rw [norm_sub_rev, div_pow, div_sub_one (pow_ne_zero _ hy0),norm_div,norm_pow,hy,one_pow,
      div_one,Nat.cast_pow,map_pow] at hl
    rw [approxLog,map_div₀,map_sub,map_pow,map_one,map_pow _ (p:K),map_natCast,
      div_sub_div_same,sub_sub_sub_cancel_right,norm_div,norm_pow,(cast_norm (v := v) (p := p))]
    exact (congrArg (· / v (p:K)^n) hl).trans (mul_div_cancel_right₀ _ (pow_ne_zero _ D.pos.ne'))
  simp only [he,sub_self,norm_zero] at ht
  have h0 : ‖1-z/y‖ = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  exact (div_eq_one_iff_eq hy0).mp (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
end Depth
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Taylor

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {ι κ : Type} [Fintype ι]

def evalExp (s : Finset κ) (c : κ → Kv v) (a : κ → ι → ℤ) (l : ι → Kv v) (z : Kv v) : Kv v :=
  ∑ j ∈ s, c j * expKv (z * frequency (a j) l)

variable {s : Finset κ} {c : κ → Kv v} {a : κ → ι → ℤ} {l l' : ι → Kv v} {z : Kv v} {ε : ℝ}
    (D : Depth v p r)
include D

theorem eval_series (hl : ∀ i, ‖l i‖ ≤ rad v p) (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ z^n * jet s c a l n) (evalExp s c a l z) := by
  have hf (j : κ) : ‖z * frequency (a j) l‖ ≤ rad v p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans
      (frequency_le (exp_pos _).le hl (a j))
  have h (j : κ) (_ : j ∈ s) :
      HasSum (fun n : ℕ ↦ c j * ((z * frequency (a j) l)^n / (n.factorial:Kv v)))
        (c j * expKv (z * frequency (a j) l)) :=
    (D.exp_summable (hf j)).hasSum.mul_left (c j)
  convert hasSum_sum h using 1
  funext n
  rw [jet,mul_sum]
  exact sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
  rfl

theorem taylor_estimate (hc : ∀ j ∈ s, ‖c j‖ ≤ 1)
    (hl : ∀ i, ‖l i‖ ≤ rad v p) (hz : ‖z‖ ≤ 1) (m : ℕ) :
    ‖evalExp s c a l z - ∑ n ∈ range m, z^n * jet s c a l n‖ ≤
      (‖z‖ * exp (-(log (normQ v)/2)))^m := by
  have h := eval_series (s := s) (a := a) (c := c) D hl hz
  rw [← h.tsum_eq,← h.summable.sum_add_tsum_nat_add m,add_sub_cancel_left]
  refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun n ↦ ?_)
  rw [norm_mul,norm_pow]
  have hq : exp (-(log (normQ v)/2)) ≤ 1 :=
    exp_le_one_iff.mpr (by linarith [logQ_pos v])
  refine (mul_le_mul_of_nonneg_left (jet_le (a := a) D hc hl (n+m)) (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_of_le_one (by positivity) ((mul_le_of_le_one_left (by positivity) hz).trans hq) (by omega)

theorem extrapolate (hc : ∀ j ∈ s, ‖c j‖ ≤ 1)
    (hl : ∀ i, ‖l i‖ ≤ rad v p) (hl' : ∀ i, ‖l' i‖ ≤ rad v p)
    (he : 0 ≤ ε) (herr : ∀ i, ‖l i - l' i‖ ≤ ε) {m : ℕ}
    (hzero : ∀ n < m, jet s c a l' n = 0) (hz : ‖z‖ ≤ 1) :
    ‖evalExp s c a l z‖ ≤ max ((‖z‖ * exp (-(log (normQ v)/2)))^m) (exp (loss v p) * ε) := by
  have h1 := taylor_estimate (a := a) D hc hl hz m
  let S := ∑ n ∈ range m, z^n * jet s c a l n
  have h2 : ‖S‖ ≤ exp (loss v p) * ε := by
    refine norm_sum_bound _ (by positivity) fun n hn ↦ ?_
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
      (jet_of_vanish D hc hl hl' he herr (hzero n (mem_range.mp hn)))
  exact (congrArg norm (sub_add_cancel (evalExp s c a l z) S).symm).trans_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h1 h2))

theorem exp_frequency (hr : 2 * Module.finrank ℚ K < p^r*(p-1))
    {u : ι → K} (hu : ∀ i, u i ≠ 0) (b : ι → ℤ) (n : ℕ) :
    expKv ((n:Kv v) * frequency b (fun i ↦ localLog v p r (localUnit v (u i)))) =
      FinitePlace.embedding v.maximalIdeal
        ((∏ i, localUnit v (u i) ^ b i) ^ (liftExp v p r * n)) := by
  have hi (i) : v (localUnit v (u i)^b i) = 1 := by
    rw [map_zpow₀,localUnit_val v (hu i),one_zpow]
  have hv : v (∏ i, localUnit v (u i)^b i) = 1 := by simp [map_prod,hi]
  have he : frequency b (fun i ↦ localLog v p r (localUnit v (u i))) =
      localLog v p r (∏ i, localUnit v (u i)^b i) := by
    rw [D.log_prod hi]
    exact sum_congr rfl fun i _ ↦ (D.log_zpow (localUnit_val v (hu i)) _).symm
  rw [he,D.exp_nat (D.radius hr hv),D.exp_log hr hv,pow_mul,map_pow,map_pow,map_pow]

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Extrapolation

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
  {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}
  {κ : Type}

def algebraicValue {ι : Type} [Fintype ι] (v : FinitePlace K) (p r : ℕ)
    (u : ι → K) (A : Finset κ) (c : κ → K) (a : κ → ι → ℤ) (n : ℕ) : K :=
  ∑ j ∈ A, c j * (∏ i, localUnit v (u i) ^ (a j i)) ^ (liftExp v p r * n)

namespace LocalForm
variable (h : LocalForm (s := s) v u t B p r)
include h

lemma to_principal
    (hlog : exp (-T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B) ≤
      ‖form v p r u t‖) :
    -log (v (1-(∏ i, u i ^ t i) ^ ((normQ v-1)*p^r))) ≤
      T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B := by
  rw [← h.form_eq]
  exact neg_le.mp ((le_log_iff_exp_le (norm_pos_iff.mpr h.form_ne)).mpr hlog)

lemma eval_algebraic (A : Finset κ) (c : κ → K) (a : κ → Fin (s-1) → ℤ) (n : ℕ) :
    evalExp A (fun j ↦ FinitePlace.embedding v.maximalIdeal (c j))
      a (logs (s := s) v p r u) (n:Kv v) =
      FinitePlace.embedding v.maximalIdeal (algebraicValue v p r u A c a n) := by
  rw [evalExp,algebraicValue,map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]
  exact congrArg (FinitePlace.embedding v.maximalIdeal (c j) * ·)
    (exp_frequency h.config h.margin h.nonzero (a j) n)

/-- Under the strict reverse inequality, all sufficiently low-height
algebraic evaluations with the given projected zero jets vanish. -/
theorem extrapolate_zero
    (hsmall : ‖form v p r u t‖ <
      exp (-T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B))
    {l : Fin (s-1) → Kv v}
    (herr : ∀ i, ‖logs (s := s) v p r u i - l i‖ ≤ ‖form v p r u t‖)
    (hl : ∀ i, ‖l i‖ ≤ rad v p) {A : Finset κ} {c : κ → K} {a : κ → Fin (s-1) → ℤ}
    (hc : ∀ j ∈ A, v (c j) ≤ 1) {m : ℕ}
    (hz : ∀ k < m, jet A (fun j ↦ FinitePlace.embedding v.maximalIdeal (c j)) a l k = 0)
    (n : ℕ) (hm : logHeight₁ (algebraicValue v p r u A c a n) < m * (log (normQ v)/2))
    (ht : logHeight₁ (algebraicValue v p r u A c a n) + loss v p ≤
      T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B) :
    algebraicValue v p r u A c a n = 0 := by
  have hn : ‖(n:Kv v)‖ ≤ 1 := by simpa using integral_coeff v n
  have hc' : ∀ j ∈ A, ‖FinitePlace.embedding v.maximalIdeal (c j)‖ ≤ 1 :=
    fun j hj ↦ by rw [FinitePlace.norm_embedding_eq]; exact hc j hj
  have he := extrapolate h.config hc' h.log_bound hl (norm_nonneg _) herr hz hn
  rw [h.eval_algebraic, FinitePlace.norm_embedding_eq] at he
  let X := algebraicValue v p r u A c a n
  by_contra hx
  have hx' : exp (-logHeight₁ X) ≤ v X := by
    rw [← le_log_iff_exp_le (FinitePlace.pos_iff.mpr hx)]
    exact neg_le.mp (liouville v hx)
  apply (not_lt.mpr (hx'.trans he))
  refine max_lt ?_ ?_
  · apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (by positivity) hn) _)
    rw [← exp_nat_mul,exp_lt_exp]
    unfold X
    linarith only [hm]
  · refine (mul_lt_mul_of_pos_left hsmall (exp_pos (loss v p))).trans_le ?_
    rw [← Real.exp_add, exp_le_exp]
    unfold X
    linarith only [ht]

end LocalForm
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
