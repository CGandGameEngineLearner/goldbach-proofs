import New.Derivatives.Vacuum.Divisibility

/-!
# The pattern count with one modulus per source place

At a prime `p` that is unramified in the CM field, all couplings of the normal form of a jet series
are divisible by the same modulus `π` after a change of directions, and
`ERH.PatternCountContract` records one `π` and one valuation `vπ`. At the prime `p = P.d` below the
ramified prime `(δ)` of `F = k(√−δ)` this fails as soon as `k ≠ ℚ`: the couplings whose source lies
above `(δ)` are divisible by a square root of `p` only (weight `1 / 2`), those of the other sources
by `p` (weight `1`). This file carries out the count with one modulus `π r ∣ p` for each label `r`.

## Main results

* `New.exists_newDirection_dvd_on_var`: the change of directions of
  `New.exists_newDirection_dvd_on` with one modulus `π i` for each index `i`; the determinants cost
  `∏ i, ‖π i‖ ^ deductionTerm i`.
* `New.HasPairForm.norm_coeff_subst_le_one_var`: integrality of `F(ϖ Z)` in low degrees when the
  coupling of the label `r` is divisible by `π r` and `‖κ * l r e j * π r‖ ≤ p ^ (-1 / (p - 1))`
  for each coefficient of the exponent.
* `New.PairPattern.norm_jet_minorProd_le_of_charges_cut_var`,
  `New.CouplingPattern.norm_jet_minorProd_le_of_charges_cut_var`: the count with charges; the
  deduction is `∑ r, v r * ∑ deductionTerm`, where `‖π r‖ = p ^ (-v r)`.
* `New.norm_jet_minorProd_le_of_sourceExits_charges_weighted`: the count for the source-labelled
  pattern, in terms of `New.predictedDivisibilityOnWeight` for the weights
  `fun τ e ↦ if e ∈ S τ then v τ else 0`.
* `ERH.WeightedPatternCountContract`: the contract with one modulus per source, and
  `ERH.WeightedPatternCountContract.toWeightedSchurDivisibility`, its consequence
  `ERH.WeightedSchurDivisibility`. `ERH.PatternCountContract.toWeightedPatternCountContract` shows
  that the contract with one modulus is the case of a constant `v`.
* `ERH.WeightedPatternCountContract.of_rescale_le_one`, `.congr_partner`, `.mono`: the contract is
  stable under `p`-integral rescaling of the variables place by place, depends on the partner map
  only on the exits, and passes to subfamilies.
-/

open Finset Matrix Fintype

namespace New

/-! ## The change of directions with one modulus per index -/

section NullFramesVar

/-- The moduli of the congruences on the rows of height `h` at the place `τ`, as in
`New.congruenceModulusOn`, when the index `i` has its own roots `root i e`. -/
def congruenceModulusOnVar {O Φ I : Type*} [One O] [DecidableEq Φ] (T : Finset I)
    (src tgt : I → Φ) (ex : I → ℕ) (root : I → ℕ → O) (c : I → CongruenceChoice) (τ : Φ) (h : ℕ) :
    T × PairingSide × Option (Fin h) → O :=
  fun (i, side, form) ↦
    if side.place (src i) (tgt i) = τ ∧ (c i).imposes h side form then
      root i (side.rootExponent (ex i))
    else 1

/-- The product of all moduli `congruenceModulusOnVar`, over all places `τ` and heights `h < N` and
once for each of the `κ τ h` columns, has norm `∏ i ∈ T, ‖π i‖ ^ cost i`. -/
lemma prod_norm_rpow_cost_eq_prod_congruenceModulusOnVar {p : ℕ} [Fact p.Prime] {Φ I : Type*}
    [Fintype Φ] [DecidableEq Φ] (T : Finset I) (src tgt : I → Φ) (ex : I → ℕ) (N : ℕ)
    (κ : Φ → ℕ → ℕ) {π : I → valRingCp p} {root : I → ℕ → valRingCp p}
    (h_root : ∀ (i : I) (e : ℕ), root i e ^ p ^ e = π i) (c : I → CongruenceChoice) :
    ∏ i ∈ T, ‖π i‖ ^ (c i).cost p (ex i) N (κ (src i)) (κ (tgt i)) =
      ∏ τ : Φ, ∏ h : Fin N,
        ‖∏ x : T × PairingSide × Option (Fin h),
          congruenceModulusOnVar T src tgt ex root c τ h x‖ ^ κ τ h := by
  have norm_root (i : I) (e : ℕ) : ‖root i e‖ = ‖π i‖ ^ (p ^ e : ℝ)⁻¹ := by
    rw [← h_root i e, norm_pow, ← Nat.cast_pow,
      Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]
  -- The number of congruences on a row of height `h` on one side of the pairing of `i`.
  let count (i : I) (side : PairingSide) (h : ℕ) : ℕ :=
    ∑ form : Option (Fin h), if (c i).imposes h side form then 1 else 0
  -- The exponent of `‖π i‖` in the product of their moduli, if `τ` is the place of that side.
  let weight (τ : Φ) (h : ℕ) (i : I) (side : PairingSide) : ℝ :=
    if side.place (src i) (tgt i) = τ then count i side h / p ^ side.rootExponent (ex i) else 0
  have weight_nonneg (τ : Φ) (h : ℕ) (i : I) (side : PairingSide) : 0 ≤ weight τ h i side := by
    dsimp only [weight]
    split_ifs <;> positivity
  have norm_side (τ : Φ) (h : ℕ) (i : T) (side : PairingSide) :
      ∏ form : Option (Fin h),
          ‖congruenceModulusOnVar T src tgt ex root c τ h (i, side, form)‖ =
        ‖π i‖ ^ weight τ h i side := by
    by_cases hτ : side.place (src i) (tgt i) = τ
    · calc _ = ‖root i (side.rootExponent (ex i))‖ ^ count i side h := by
            simp only [congruenceModulusOnVar, hτ, true_and, ← pow_boole, norm_pow,
              prod_pow_eq_pow_sum, count]
        _ = ‖π i‖ ^ weight τ h i side := by
            simp only [norm_root, ← Real.rpow_mul_natCast (norm_nonneg (π i)), weight, hτ, ite_true,
              div_eq_inv_mul]
    · simp [congruenceModulusOnVar, weight, hτ]
  have weight_sum (τ : Φ) (h : ℕ) (i : I) : ∑ side : PairingSide, weight τ h i side =
      (if src i = τ then ((c i).sourceCount h / p ^ ex i : ℝ) else 0) +
        if tgt i = τ then ((c i).partnerCount h / p ^ 0 : ℝ) else 0 := by
    rw [← CongruenceChoice.sum_imposes_source, ← CongruenceChoice.sum_imposes_partner]
    exact PairingSide.sum_univ (weight τ h i)
  have norm_moduli (τ : Φ) (h : ℕ) :
      ‖∏ x, congruenceModulusOnVar T src tgt ex root c τ h x‖ =
        ∏ i : T, ‖π i‖ ^ ∑ side : PairingSide, weight τ h i side := by
    simp only [norm_prod, Fintype.prod_prod_type, norm_side]
    exact prod_congr rfl fun i _ ↦
      (Real.rpow_sum_of_nonneg (norm_nonneg _) fun side _ ↦ weight_nonneg τ h i side).symm
  have cost_eq (i : I) : (c i).cost p (ex i) N (κ (src i)) (κ (tgt i)) =
      ∑ τ : Φ, ∑ h : Fin N, (∑ side : PairingSide, weight τ h i side) * κ τ h := by
    simp only [weight_sum]
    rw [sum_comm]
    simp [CongruenceChoice.cost, sum_range, sum_add_distrib, add_mul, div_mul_eq_mul_div]
  have term_nonneg (τ : Φ) (h : Fin N) (i : I) :
      0 ≤ (∑ side : PairingSide, weight τ h i side) * κ τ h :=
    mul_nonneg (sum_nonneg fun side _ ↦ weight_nonneg τ h i side) (Nat.cast_nonneg _)
  calc ∏ i ∈ T, ‖π i‖ ^ (c i).cost p (ex i) N (κ (src i)) (κ (tgt i))
      = ∏ i : T, ∏ τ : Φ, ∏ h : Fin N,
          (‖π i‖ ^ ∑ side : PairingSide, weight τ h i side) ^ κ τ h := by
        rw [← T.prod_coe_sort]
        refine prod_congr rfl fun i _ ↦ ?_
        rw [cost_eq, Real.rpow_sum_of_nonneg (norm_nonneg _)
          fun τ _ ↦ sum_nonneg fun h _ ↦ term_nonneg τ h i]
        refine prod_congr rfl fun τ _ ↦ ?_
        rw [Real.rpow_sum_of_nonneg (norm_nonneg _) fun h _ ↦ term_nonneg τ h i]
        refine prod_congr rfl fun h _ ↦ ?_
        rw [Real.rpow_mul_natCast (norm_nonneg _)]
    _ = _ := by
        rw [prod_comm]
        refine prod_congr rfl fun τ _ ↦ ?_
        rw [prod_comm]
        refine prod_congr rfl fun h _ ↦ ?_
        rw [norm_moduli, prod_pow]

/-- **Changing the directions with one modulus per index.** The statement of
`New.exists_newDirection_dvd_on` for moduli `π i ∣ p` that depend on the index `i ∈ T`: the
pairing of new directions at `src i` and `tgt i` is divisible by `π i` unless the pair of heights
is exempt, and the determinants cost at most `∏ i ∈ T, ‖π i‖ ^ deductionTerm i`. -/
lemma exists_newDirection_dvd_on_var {p : ℕ} [Fact p.Prime] {Φ n I : Type} [Fintype Φ]
    [DecidableEq Φ] [Fintype n] (π : I → valRingCp p) (T : Finset I) (hπ : ∀ i ∈ T, π i ∣ p)
    (src tgt : I → Φ) (ex : I → ℕ) (N : ℕ) (κ : Φ → ℕ → ℕ) (marked : Finset Φ)
    (y : Φ → n → ℕ → valRingCp p) :
    ∃ g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) (valRingCp p),
      (∀ i ∈ T, ∀ (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
        ¬IsExemptPair marked (src i) (tgt i) h h' →
          π i ∣ ∑ a : n, newDirection g y (src i) h k a ^ p ^ ex i *
            newDirection g y (tgt i) h' k' a) ∧
      ∏ i ∈ T, ‖(π i : ℂ_[p])‖ ^ deductionTerm p κ N marked (src i) (tgt i) (ex i) ≤
        ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
  have exists_root (e : ℕ) (x : valRingCp p) : ∃ r : valRingCp p, r ^ p ^ e = x :=
    (Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[p]).exists_pow_eq (p ^ e) x
  choose root h_root using exists_root
  have exists_choice (i : I) : ∃ c : CongruenceChoice,
      c.cost p (ex i) N (κ (src i)) (κ (tgt i)) =
        deductionTerm p κ N marked (src i) (tgt i) (ex i) ∧
      ∀ h h' : ℕ, ¬IsExemptPair marked (src i) (tgt i) h h' → c.Covers h h' :=
    exists_congruenceChoice_cost_eq_and_covers p κ N marked (src i) (tgt i) (ex i)
  choose c cost_eq cover using exists_choice
  let α (τ : Φ) (h : ℕ) : T × PairingSide × Option (Fin h) → valRingCp p :=
    congruenceModulusOnVar T src tgt ex (fun (i : I) (e : ℕ) ↦ root e (π i)) c τ h
  -- The forms on these rows: the pairing with direction `0` at the other place, or a single entry.
  let A (τ : Φ) (h : ℕ) : T × PairingSide × Option (Fin h) → Fin h → valRingCp p
    | (i, .source, none) => fun k ↦ ∑ a : n, root (ex i) (y (tgt i) a 0) * y τ a k
    | (i, .partner, none) => fun k ↦ ∑ a : n, y (src i) a 0 ^ p ^ ex i * y τ a k
    | (_, _, some l) => Pi.single l 1
  have exists_matrix (τ : Φ) (h : ℕ) : ∃ g : Matrix (Fin h) (Fin h) (valRingCp p),
      g.det ∣ ∏ x, α τ h x ∧ ∀ x ∈ univ, ∀ k : Fin h, α τ h x ∣ (g *ᵥ A τ h x) k :=
    exists_det_dvd_prod_and_dvd_mulVec univ (A τ h) (α τ h)
  choose g det_dvd row_dvd using exists_matrix
  refine ⟨g, fun i hi h k h' k' not_exempt ↦ ?_, ?_⟩
  · let β : n → valRingCp p := newDirection g y (src i) h k
    let β' : n → valRingCp p := newDirection g y (tgt i) h' k'
    change π i ∣ ∑ a : n, β a ^ p ^ ex i * β' a
    have source_dvd (form : Option (Fin h)) (h_imposed : (c i).imposes h .source form) :
        root (ex i) (π i) ∣ g (src i) h k ⬝ᵥ A (src i) h (⟨i, hi⟩, .source, form) := by
      simpa [α, congruenceModulusOnVar, PairingSide.place, PairingSide.rootExponent, h_imposed,
        mulVec] using row_dvd (src i) h (⟨i, hi⟩, .source, form) (mem_univ _) k
    have partner_dvd (form : Option (Fin h')) (h_imposed : (c i).imposes h' .partner form) :
        π i ∣ g (tgt i) h' k' ⬝ᵥ A (tgt i) h' (⟨i, hi⟩, .partner, form) := by
      have h_root_zero : root 0 (π i) = π i := by simpa using h_root 0 (π i)
      simpa [α, congruenceModulusOnVar, PairingSide.place, PairingSide.rootExponent, h_imposed,
        h_root_zero, mulVec] using row_dvd (tgt i) h' (⟨i, hi⟩, .partner, form) (mem_univ _) k'
    obtain ⟨h_imposed, rfl⟩ | h_imposed | ⟨h_imposed, rfl⟩ | h_imposed :=
      cover i h h' not_exempt
    · have h_pair : π i ∣ ∑ a, y (src i) a 0 ^ p ^ ex i * β' a := by
        simpa only [A, β', newDirection, dotProduct_sum_mul] using partner_dvd none h_imposed
      have h_factor : ∑ a, β a ^ p ^ ex i * β' a =
          g (src i) 1 k 0 ^ p ^ ex i * ∑ a, y (src i) a 0 ^ p ^ ex i * β' a := by
        simp [β, newDirection, dotProduct, mul_pow, mul_sum, mul_assoc]
      simpa only [h_factor] using h_pair.mul_left _
    · have h_entry (j : Fin h') : π i ∣ g (tgt i) h' k' j := by
        simpa [A] using partner_dvd (some j) h_imposed
      have h_direction (a : n) : π i ∣ β' a := by
        simpa only [β', newDirection, dotProduct] using dvd_sum fun j _ ↦ (h_entry j).mul_right _
      exact dvd_sum fun a _ ↦ (h_direction a).mul_left _
    · have h_form : root (ex i) (π i) ∣ ∑ a, root (ex i) (y (tgt i) a 0) * β a := by
        simpa only [A, β, newDirection, dotProduct_sum_mul] using source_dvd none h_imposed
      have h_pair : π i ∣ ∑ a, β a ^ p ^ ex i * y (tgt i) a 0 :=
        dvd_sum_pow_mul_of_root_dvd (hπ i hi) (h_root (ex i)) h_form
      have h_factor : ∑ a, β a ^ p ^ ex i * β' a =
          g (tgt i) 1 k' 0 * ∑ a, β a ^ p ^ ex i * y (tgt i) a 0 := by
        simp [β', newDirection, dotProduct, mul_sum, mul_left_comm]
      simpa only [h_factor] using h_pair.mul_left _
    · have h_entry (j : Fin h) : root (ex i) (π i) ∣ g (src i) h k j := by
        simpa [A] using source_dvd (some j) h_imposed
      have h_direction (a : n) : root (ex i) (π i) ∣ β a := by
        simpa only [β, newDirection, dotProduct] using dvd_sum fun j _ ↦ (h_entry j).mul_right _
      have h_pow (a : n) : π i ∣ β a ^ p ^ ex i := by
        simpa only [h_root] using pow_dvd_pow_of_dvd (h_direction a) (p ^ ex i)
      exact dvd_sum fun a _ ↦ (h_pow a).mul_right _
  · calc ∏ i ∈ T, ‖(π i : ℂ_[p])‖ ^ deductionTerm p κ N marked (src i) (tgt i) (ex i)
        = ∏ τ : Φ, ∏ h : Fin N, ‖∏ x, α τ h x‖ ^ κ τ h := by
          simp only [← cost_eq]
          exact prod_norm_rpow_cost_eq_prod_congruenceModulusOnVar T src tgt ex N κ
            (fun (i : I) (e : ℕ) ↦ h_root e (π i)) c
      _ ≤ ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
        gcongr with τ _ h
        exact dvd_iff_norm_le.1 (det_dvd τ h)

end NullFramesVar

/-! ## Integrality of the exponential with one modulus per label -/

section PairFormVar

open MvPowerSeries WithPiTopology

variable {p : ℕ} [Fact p.Prime] {Φ c L : Type} [Fintype Φ] [Fintype c] [Fintype L]
  {𝔓 : PairPattern p L Φ} {ϖp : Φ → ℂ_[p]} {κ : ℂ_[p]} {lp : L → ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (Φ × c) ℂ_[p]}

/-- If the integral series `G` has no constant term and `‖a * G_d‖ ≤ p ^ (-1 / (p - 1))` for its
coefficients in degrees at most `B`, then `exp (a G)` is integral in these degrees. -/
lemma norm_coeff_expSubst_smul_le_one_of_norm_le {τ : Type} {a : ℂ_[p]}
    {G : MvPowerSeries τ (valRingCp p)} (hG : constantCoeff G = 0) {B : ℕ}
    (h_le : ∀ d : τ →₀ ℕ, d.degree ≤ B →
      ‖a * (coeff d G : valRingCp p)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ))
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) : ‖coeff m (expSubst (a • seriesToCp G))‖ ≤ 1 := by
  have h_zero : constantCoeff (a • seriesToCp G) = 0 := by simp [hG]
  have h_coeff (d : τ →₀ ℕ) (hd : d.degree ≤ B) :
      ‖coeff d (a • seriesToCp G)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) :=
    (show ‖coeff d (a • seriesToCp G)‖ = ‖a * (coeff d G : valRingCp p)‖ from rfl).trans_le
      (h_le d hd)
  refine norm_coeff_expSubst_le_one (r := (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ)) h_zero
    (by positivity) (fun j ↦ ?_) h_coeff hm
  rw [← Real.rpow_mul_natCast p.cast_nonneg, neg_mul, one_div_mul_eq_div, norm_factorial_eq_rpow]
  refine Real.rpow_le_rpow_of_exponent_le (mod_cast (Fact.out : p.Prime).one_le) ?_
  have h_pos : (0 : ℝ) < p - 1 := sub_pos.2 (mod_cast (Fact.out : p.Prime).one_lt)
  exact neg_le_neg (div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) h_pos.le)

omit [Fintype Φ] [Fintype c] [Fintype L] in
/-- The inclusion of `valRingCp p` in `ℂ_[p]` commutes with finite sums. -/
private lemma coe_sum_valRingCp {ι : Type*} (s : Finset ι) (f : ι → valRingCp p) :
    ((∑ x ∈ s, f x : valRingCp p) : ℂ_[p]) = ∑ x ∈ s, (f x : ℂ_[p]) :=
  map_sum (valRingCp p).subtype f s

omit [Fintype L] in
/-- If the series `Z_x` have no constant term and `π` divides `Γ_{r, e}(Z)` for one label `r` and
all `e ≤ log_p B`, then in degrees at most `B` each coefficient `x` of the part of `Ξ(Z)` with the
label `r` satisfies `‖a * x‖ ≤ ε`, provided `‖a * l r e j * π‖ ≤ ε` for all `e`, `j`. -/
lemma PairPattern.norm_mul_coeff_subst_labelSum_le {π : valRingCp p} {a : ℂ_[p]} {ε : ℝ}
    (r : L) (ha : ∀ e j : ℕ, ‖a * (lp r e j : ℂ_[p]) * (π : ℂ_[p])‖ ≤ ε) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ e : ℕ, e ≤ p.log B →
      C π ∣ (𝔓.coupling r e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {d : τ →₀ ℕ} (hd : d.degree ≤ B) :
    ‖a * (coeff d ((𝔓.labelSum lp r).subst Z) : valRingCp p)‖ ≤ ε := by
  have hp : p.Prime := Fact.out
  have hε : 0 ≤ ε := (norm_nonneg _).trans (ha 0 0)
  have h_closed : IsClosed {x : valRingCp p | ‖a * (x : ℂ_[p])‖ ≤ ε} :=
    isClosed_le (continuous_const.mul continuous_subtype_val).norm continuous_const
  refine h_closed.mem_of_tendsto (hasSum_iff_hasSum_coeff.1 (hasSum_subst_labelSum hZ r) d)
    (.of_forall fun t ↦ ?_)
  change ‖a * ((∑ x ∈ t, coeff d (lp r x.1 x.2 • (𝔓.coupling (p := p) r x.1).subst Z ^ p ^ x.2) :
    valRingCp p) : ℂ_[p])‖ ≤ ε
  rw [coe_sum_valRingCp, mul_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun x _ ↦ ?_
  obtain ⟨e, j⟩ := x
  set G : MvPowerSeries τ (valRingCp p) := (𝔓.coupling (p := p) r e).subst Z ^ p ^ j
  have h_dvd : π ∣ coeff d G := by
    obtain h_le | h_lt := le_or_gt e (p.log B)
    · exact C_dvd_iff_forall_dvd_coeff.1 ((hΓ e h_le).pow (pow_ne_zero j hp.ne_zero)) d
    · have h_deg : d.degree < p ^ e + 1 :=
        (hd.trans_lt (Nat.lt_pow_of_log_lt hp.one_lt h_lt)).trans (Nat.lt_succ_self _)
      rw [coeff_of_lt_order ((Nat.cast_lt.2 h_deg).trans_le (le_order_subst_coupling_pow hZ r e j))]
      exact dvd_zero π
  obtain ⟨q, hq⟩ := h_dvd
  have h_eq : a * ((coeff d (lp r e j • G) : valRingCp p) : ℂ_[p]) =
      a * (lp r e j : ℂ_[p]) * (π : ℂ_[p]) * (q : ℂ_[p]) := by
    rw [coeff_smul, hq]
    push_cast
    ring
  rw [h_eq, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) q.property).trans (ha e j)

/-- The form of `HasPairForm.norm_coeff_subst_le_one` with one modulus `π r` per label: let
`‖κ * l r e j * π r‖ ≤ p ^ (-1 / (p - 1))` for all coefficients, and let the series `Z_x` be
integral without constant term, with `π r` dividing `Γ_{r, e}(Z)` for all labels `r` and all
`e ≤ log_p B`. Then the coefficients of `F(ϖ Z)` in degrees at most `B` have norm at most `1`. -/
lemma HasPairForm.norm_coeff_subst_le_one_var (hF : HasPairForm 𝔓 ϖp κ lp F) {π : L → valRingCp p}
    (hπ : ∀ (r : L) (e j : ℕ), ‖κ * (lp r e j : ℂ_[p]) * (π r : ℂ_[p])‖ ≤
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ)) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ (r : L) (e : ℕ), e ≤ p.log B →
      C (π r) ∣ (𝔓.coupling r e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) :
    ‖coeff m (F.subst fun x : Φ × c ↦ ϖp x.1 • seriesToCp (Z x))‖ ≤ 1 := by
  classical
  set Ξ : MvPowerSeries τ (valRingCp p) := (𝔓.couplingSum lp).subst Z
  have h_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  have h_zero : constantCoeff Ξ = 0 :=
    constantCoeff_subst_eq_zero h_subst hZ PairPattern.constantCoeff_couplingSum
  have h_sum : Ξ = ∑ r : L, (𝔓.labelSum lp r).subst Z := by
    simp only [Ξ, PairPattern.couplingSum, ← coe_substAlgHom h_subst, map_sum]
  have h_coeff (d : τ →₀ ℕ) (hd : d.degree ≤ B) :
      ‖κ * (coeff d Ξ : valRingCp p)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) := by
    rw [h_sum, map_sum, coe_sum_valRingCp, mul_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun r _ ↦
      PairPattern.norm_mul_coeff_subst_labelSum_le r (hπ r) hZ (hΓ r) hd
  have h_exp (d : τ →₀ ℕ) (hd : d.degree ≤ B) :
      ‖coeff d (expSubst (κ • seriesToCp Ξ))‖ ≤ 1 :=
    norm_coeff_expSubst_smul_le_one_of_norm_le h_zero h_coeff hd
  obtain ⟨W, hW⟩ : ∃ W : MvPowerSeries τ (valRingCp p),
      F.subst (fun x : Φ × c ↦ ϖp x.1 • seriesToCp (Z x)) =
        seriesToCp W * expSubst (κ • seriesToCp Ξ) := hF.exists_subst_eq_mul_expSubst hZ
  rw [hW, coeff_mul]
  refine sum_mem (S := valRingCp p) fun ⟨d₁, d₂⟩ hd ↦ ?_
  have h_le : d₂ ≤ m := le_of_add_le_right (Finset.HasAntidiagonal.mem_antidiagonal.1 hd).le
  exact mul_mem (coeff d₁ W).property (h_exp d₂ ((Finsupp.degree_mono h_le).trans hm))

end PairFormVar

/-! ## The count with one modulus per label -/

section PatternCountVar

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {Φ n n' L : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype n'] [Fintype L] {κ : Φ → ℕ → ℕ} {ϖ : Φ → ℂ_[p]} {κc : ℂ_[p]}
  {l : L → ℕ → ℕ → valRingCp p} {F : MvPowerSeries (Φ × n' × n) ℂ_[p]}

/-- **The count with charges for a `PairPattern` with one modulus per label.** Let `π r ∣ p` have
valuation `v r` for each label `r`, and let `F` have `HasPairForm 𝔓 ϖ κc l F` with per-place scales
`ϖ_τ` of valuation `ρ_τ` and `‖κc * l r e j * π r‖ ≤ p ^ (-1 / (p - 1))` for every coefficient.
With marked places and charges as in `PairPattern.norm_jet_minorProd_le_of_charges_cut`, the
valuation of `jet F` along `minorProd i' y`, plus `fillingCharge w i'`, is at least
`∑ τ, (1 / (p - 1) - ρ τ) * boxesAt κ N τ`, less the sum over the labels `r` of `v r` times the sum
of `deductionTerm` over the exponents `0 ≤ e ≤ ⌊log_p B⌋` and the pairs of `𝔓.pairs r e`, and less
`polyDigitSumLoss`. -/
theorem PairPattern.norm_jet_minorProd_le_of_charges_cut_var [DecidableEq n']
    {𝔓 : PairPattern p L Φ} {π : L → valRingCp p} (hπ_dvd : ∀ r : L, π r ∣ p) {v : L → ℝ}
    (hπ : ∀ r : L, ‖(π r : ℂ_[p])‖ = p ^ (-v r))
    (hκ : ∀ (r : L) (e j : ℕ), ‖κc * (l r e j : ℂ_[p]) * (π r : ℂ_[p])‖ ≤
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ))
    {ρ : Φ → ℝ} (hϖ : ∀ τ : Φ, ‖ϖ τ‖ = p ^ (-ρ τ))
    (hF : HasPairForm 𝔓 ϖ κc l F) (marked : Finset Φ) (w : Φ → ℕ → n' → ℕ)
    (hw : ∀ (r : L) (e : ℕ), ∀ x ∈ 𝔓.pairs r e, ∀ (h : ℕ) (b : n'),
      x.1 ∈ marked ∨ h = 1 ∧ x.2 ∈ marked → w x.1 1 b ≠ 0 ∨ w x.2 h b ≠ 0)
    (i' : WeylIndex n' κ) (y : Φ → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖jet ℂ_[p] (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' - (∑ τ : Φ, (1 / (p - 1) - ρ τ) * boxesAt κ N τ -
        ∑ r : L, v r * ∑ e ∈ Iic (p.log B), ∑ x ∈ 𝔓.pairs r e,
          deductionTerm p κ N marked x.1 x.2 e -
        polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
  classical
  intro N B
  set m : ℕ := fillingCharge w i'
  have hp_pos : (0 : ℝ) < p := mod_cast Nat.Prime.pos Fact.out
  let T : Finset (L × ℕ × Φ × Φ) :=
    ((univ : Finset L) ×ˢ Iic (p.log B) ×ˢ (univ : Finset (Φ × Φ))).filter
      fun i ↦ i.2.2 ∈ 𝔓.pairs i.1 i.2.1
  let D : ℝ := ∑ i ∈ T, v i.1 * deductionTerm p κ N marked i.2.2.1 i.2.2.2 i.2.1
  obtain ⟨g, h_pair, h_det0⟩ :=
    exists_newDirection_dvd_on_var (fun i : L × ℕ × Φ × Φ ↦ π i.1) T (fun i _ ↦ hπ_dvd i.1)
      (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) (fun i ↦ i.2.1) N κ marked y
  have h_det : (p : ℝ) ^ (-D) ≤ ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
    refine le_of_eq_of_le ?_ h_det0
    rw [← sum_neg_distrib, Real.rpow_sum_of_pos hp_pos]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [hπ, ← Real.rpow_mul hp_pos.le, neg_mul]
  have h_D : D = ∑ r : L, v r * ∑ e ∈ Iic (p.log B), ∑ x ∈ 𝔓.pairs r e,
      deductionTerm p κ N marked x.1 x.2 e := by
    simp only [D, T]
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [sum_product, mul_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun x _ ↦ rfl
    ext x
    simp
  let z := directionSubst (N := N) (fun τ h b ↦ (p : valRingCp p) ^ w τ h b) (newDirection g y)
  let G : MvPowerSeries (DirectionVar Φ n' N) ℂ_[p] :=
    F.subst fun x ↦ ϖ x.1 • seriesToCp (linearSeries (z x))
  let c : ℝ := (∏ τ : Φ, ‖ϖ τ‖ ^ boxesAt κ N τ) * (p : ℝ)⁻¹ ^ m *
    ∏ τ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h
  have h_chain : ‖jet ℂ_[p] (columnDetProd ℂ_[p] i') G‖ =
      c * ‖jet ℂ_[p] (minorProd i' fun τ a k ↦ (y τ a k : ℂ_[p])) F‖ :=
    norm_jet_columnDetProd_subst_scales i' w g y ϖ F
  have hG (d : DirectionVar Φ n' N →₀ ℕ) (hd : d.degree = B) : ‖G.coeff d‖ ≤ 1 :=
    hF.norm_coeff_subst_le_one_var hκ (by simp [linearSeries])
      (fun r e he_le ↦ 𝔓.dvd_subst_coupling_directionSubst_of_charges (hπ_dvd r) r e (hw r e)
        fun x hx h k h' k' h_ne ↦
          h_pair (r, e, x) (by simp [T, he_le, hx]) h k h' k' h_ne) hd.le
  have h_loss_eq : polyDigitSumLoss p (columnDetProd (valRingCp p) i') =
      polyDigitSumLoss p (columnDetProd ℤ i') := by
    rw [← map_columnDetProd (Int.castRingHom (valRingCp p)) i']
    exact polyDigitSumLoss_map_of_injective (Int.cast_injective) _
  have h_legendre : ‖jet ℂ_[p] (columnDetProd ℂ_[p] i') G‖ ≤
      p ^ (polyDigitSumLoss p (columnDetProd ℤ i') - B / (p - 1) : ℝ) := by
    rw [← map_columnDetProd (valRingCp p).subtype, ← h_loss_eq]
    exact norm_jet_le_of_isHomogeneous hG (isHomogeneous_columnDetProd i')
  have h_scale : ∏ τ : Φ, ‖ϖ τ‖ ^ boxesAt κ N τ = p ^ (-∑ τ : Φ, ρ τ * boxesAt κ N τ : ℝ) := by
    rw [← sum_neg_distrib, Real.rpow_sum_of_pos hp_pos]
    refine prod_congr rfl fun τ _ ↦ ?_
    rw [hϖ, ← Real.rpow_mul_natCast hp_pos.le, neg_mul]
  have h_factor : p ^ (-∑ τ : Φ, ρ τ * boxesAt κ N τ - m + -D : ℝ) ≤ c := by
    rw [Real.rpow_add hp_pos, Real.rpow_sub hp_pos, ← h_scale, Real.rpow_natCast, div_eq_mul_inv,
      ← inv_pow]
    exact mul_le_mul_of_nonneg_left h_det (by positivity)
  have h_gain : ∑ τ : Φ, (1 / (p - 1) - ρ τ) * (boxesAt κ N τ : ℝ) =
      B / (p - 1) - ∑ τ : Φ, ρ τ * boxesAt κ N τ := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [show B = ∑ τ : Φ, boxesAt κ N τ from rfl]
    push_cast
    ring
  refine le_of_mul_le_mul_left ?_ (h_factor.trans_lt' (by positivity))
  calc
    _ ≤ (p : ℝ) ^ (polyDigitSumLoss p (columnDetProd ℤ i') - B / (p - 1) : ℝ) :=
      h_chain.symm.trans_le h_legendre
    _ = p ^ (-∑ τ : Φ, ρ τ * boxesAt κ N τ - m + -D : ℝ) *
        p ^ (m - (∑ τ : Φ, (1 / (p - 1) - ρ τ) * boxesAt κ N τ - D -
          polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
      rw [← Real.rpow_add hp_pos, h_gain]
      ring_nf
    _ ≤ _ := by
      rw [← h_D]
      gcongr

/-- **The count with charges for a partner-function pattern with one modulus per label**, the
`CouplingPattern.toPair` case of `PairPattern.norm_jet_minorProd_le_of_charges_cut_var`. -/
theorem CouplingPattern.norm_jet_minorProd_le_of_charges_cut_var [DecidableEq n']
    {𝔓 : CouplingPattern L Φ} {π : L → valRingCp p} (hπ_dvd : ∀ r : L, π r ∣ p) {v : L → ℝ}
    (hπ : ∀ r : L, ‖(π r : ℂ_[p])‖ = p ^ (-v r))
    (hκ : ∀ (r : L) (e j : ℕ), ‖κc * (l r e j : ℂ_[p]) * (π r : ℂ_[p])‖ ≤
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ))
    {ρ : Φ → ℝ} (hϖ : ∀ τ : Φ, ‖ϖ τ‖ = p ^ (-ρ τ))
    (hF : HasPatternForm 𝔓 ϖ κc l F) (marked : Finset Φ) (w : Φ → ℕ → n' → ℕ)
    (hw : ∀ (r : L) (e : ℕ), ∀ τ ∈ 𝔓.dom r e, ∀ (h : ℕ) (b : n'),
      τ ∈ marked ∨ h = 1 ∧ 𝔓.pr r e τ ∈ marked → w τ 1 b ≠ 0 ∨ w (𝔓.pr r e τ) h b ≠ 0)
    (i' : WeylIndex n' κ) (y : Φ → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖jet ℂ_[p] (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' - (∑ τ : Φ, (1 / (p - 1) - ρ τ) * boxesAt κ N τ -
        ∑ r : L, v r * ∑ e ∈ Iic (p.log B), ∑ τ ∈ 𝔓.dom r e,
          deductionTerm p κ N marked τ (𝔓.pr r e τ) e -
        polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
  intro N B
  have h := PairPattern.norm_jet_minorProd_le_of_charges_cut_var (𝔓 := 𝔓.toPair (p := p)) (κ := κ)
    hπ_dvd hπ hκ hϖ (hasPairForm_toPair_iff.2 hF) marked w
    (fun r e x hx h b h_ex ↦ by
      obtain ⟨hτ, hx2⟩ := PairPattern.mem_pairs_ofFun.1 hx
      rw [hx2] at h_ex ⊢
      exact hw r e x.1 hτ h b h_ex) i' y
  simp only [CouplingPattern.toPair, PairPattern.sum_pairs_ofFun] at h
  exact h

end PatternCountVar

/-! ## The source-labelled count with one modulus per source -/

section SourceExitsWeighted

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {Φ n n' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype n'] {κ : Φ → ℕ → ℕ} {ϖ : Φ → ℂ_[p]} {κc : ℂ_[p]}
  {l : Φ → ℕ → ℕ → valRingCp p} {F : MvPowerSeries (Φ × n' × n) ℂ_[p]}

omit [Fintype Φ] [DecidableEq Φ] in
/-- A divisor `π` of `p` in `valRingCp p` with `‖π‖ = p ^ (-v)` has `0 ≤ v ≤ 1`. -/
lemma valuation_mem_Icc_of_dvd_p {π : valRingCp p} (hπ_dvd : π ∣ (p : valRingCp p)) {v : ℝ}
    (hπ : ‖(π : ℂ_[p])‖ = (p : ℝ) ^ (-v)) : 0 ≤ v ∧ v ≤ 1 := by
  have hp_one : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · have h1 : (p : ℝ) ^ (-v) ≤ (p : ℝ) ^ (0 : ℝ) := by
      rw [← hπ, Real.rpow_zero]
      exact π.property
    linarith [(Real.rpow_le_rpow_left_iff hp_one).1 h1]
  · have h1 : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-v) :=
      calc (p : ℝ) ^ (-1 : ℝ) = ‖((p : valRingCp p) : ℂ_[p])‖ := by
            rw [Subring.coe_natCast, norm_p_eq_inv, Real.rpow_neg_one]
        _ ≤ ‖(π : ℂ_[p])‖ := dvd_iff_norm_le.1 hπ_dvd
        _ = (p : ℝ) ^ (-v) := hπ
    linarith [(Real.rpow_le_rpow_left_iff hp_one).1 h1]

open Classical in
/-- **Varying-rate pattern count with charges and one modulus per source.** Let `F` have
`HasPatternForm (CouplingPattern.ofSourceExits S pr) ϖ κc l F`, with one divisor `π τ ∣ p` of
valuation `v τ` for each source `τ`, `‖κc * l τ e j * π τ‖ ≤ p ^ (-1 / (p - 1))` for every
coefficient, and per-place scales `ϖ τ` of valuation `ρ τ` with
`1 / (p - 1) - ρ τ = v τ * ∑'_{e ∈ S τ, e > 0} p⁻ᵉ`. Then the jet of `F` along `minorProd i' y`
has the divisibility predicted by `predictedDivisibilityOnWeight` for the weights
`wt τ e = if e ∈ S τ then v τ else 0`, with the erased-box gain and the Legendre loss of
`norm_jet_minorProd_le_of_sourceExits_charges`. -/
theorem norm_jet_minorProd_le_of_sourceExits_charges_weighted [DecidableEq n'] {S : Φ → Set ℕ}
    {pr : ℕ → Φ → Φ} {π : Φ → valRingCp p} (hπ_dvd : ∀ τ : Φ, π τ ∣ p) {v : Φ → ℝ}
    (hπ : ∀ τ : Φ, ‖(π τ : ℂ_[p])‖ = p ^ (-v τ))
    (hκ : ∀ (τ : Φ) (e j : ℕ), ‖κc * (l τ e j : ℂ_[p]) * (π τ : ℂ_[p])‖ ≤
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ))
    {ρ : Φ → ℝ} (hϖ : ∀ τ : Φ, ‖ϖ τ‖ = p ^ (-ρ τ))
    (h_rate : ∀ τ : Φ,
      1 / ((p : ℝ) - 1) - ρ τ = v τ * ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0)
    (hF : HasPatternForm (CouplingPattern.ofSourceExits S pr) ϖ κc l F)
    (marked : Finset Φ) (w : Φ → ℕ → n' → ℕ)
    (hw : ∀ (τ : Φ) (e : ℕ), e ∈ S τ → ∀ (h : ℕ) (b : n'),
      κ τ 1 ≠ 0 → κ (pr e τ) h ≠ 0 → τ ∈ marked ∨ h = 1 ∧ pr e τ ∈ marked →
        w τ 1 b ≠ 0 ∨ w (pr e τ) h b ≠ 0)
    (i' : WeylIndex n' κ) (y : Φ → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    ‖jet ℂ_[p] (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' -
        (predictedDivisibilityOnWeight p pr (eraseHeightOne κ marked) N
            (fun τ e ↦ if e ∈ S τ then v τ else 0) (fun τ ↦ if 0 ∈ S τ then v τ else 0) +
          ∑ τ : Φ, (1 / ((p : ℝ) - 1) - ρ τ) *
            ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ marked) N τ) -
          polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
  intro N
  set B : ℕ := boxes κ N
  let wt : Φ → ℕ → ℝ := fun τ e ↦ if e ∈ S τ then v τ else 0
  let w0 : Φ → ℝ := fun τ ↦ if 0 ∈ S τ then v τ else 0
  have hv (τ : Φ) : 0 ≤ v τ ∧ v τ ≤ 1 := valuation_mem_Icc_of_dvd_p (hπ_dvd τ) (hπ τ)
  have h_wt_lo (τ : Φ) (e : ℕ) : 0 ≤ wt τ e := by
    dsimp only [wt]
    split_ifs
    exacts [(hv τ).1, le_rfl]
  have h_wt_hi (τ : Φ) (e : ℕ) : wt τ e ≤ 1 := by
    dsimp only [wt]
    split_ifs
    exacts [(hv τ).2, zero_le_one]
  let w' (τ : Φ) (h : ℕ) (b : n') : ℕ := if κ τ h = 0 then 1 else w τ h b
  have hw' (r : Φ) (e : ℕ) (τ : Φ) (hτ : τ ∈ (CouplingPattern.ofSourceExits S pr).dom r e)
      (h : ℕ) (b : n') (h_ex : τ ∈ marked ∨ h = 1 ∧ pr e τ ∈ marked) :
      w' τ 1 b ≠ 0 ∨ w' (pr e τ) h b ≠ 0 := by
    have h_mem : e ∈ S r ∧ τ = r := by
      simp only [CouplingPattern.ofSourceExits] at hτ
      split_ifs at hτ with he
      · exact ⟨he, Finset.mem_singleton.1 hτ⟩
      · simp at hτ
    rcases h_mem with ⟨he, rfl⟩
    grind [hw τ e he h b]
  have h_cut := CouplingPattern.norm_jet_minorProd_le_of_charges_cut_var
    (𝔓 := CouplingPattern.ofSourceExits S pr) (κ := κ) hπ_dvd hπ hκ hϖ hF marked w' hw' i' y
  have h_inner (τ : Φ) (e : ℕ) :
      ∑ τ' ∈ (CouplingPattern.ofSourceExits S pr).dom τ e,
          deductionTerm p κ N marked τ' ((CouplingPattern.ofSourceExits S pr).pr τ e τ') e =
        if e ∈ S τ then deductionTerm p κ N marked τ (pr e τ) e else 0 := by
    simp only [CouplingPattern.ofSourceExits]
    split_ifs <;> simp
  have h_zero (e₀ : ℕ) : (Iic e₀).filter (fun e ↦ ¬0 < e) = {0} := by
    ext e
    simp only [mem_filter, mem_Iic, not_lt, Nat.le_zero, mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Nat.zero_le _, h⟩⟩
  have h_ded :
      ∑ r : Φ, v r * ∑ e ∈ Iic (p.log B),
          ∑ τ ∈ (CouplingPattern.ofSourceExits S pr).dom r e,
            deductionTerm p κ N marked τ ((CouplingPattern.ofSourceExits S pr).pr r e τ) e =
        ∑ τ : Φ, (w0 τ * deductionTerm p κ N marked τ (pr 0 τ) 0 +
          ∑ e ∈ Iic (p.log B) with 0 < e, wt τ e * deductionTerm p κ N marked τ (pr e τ) e) := by
    refine sum_congr rfl fun τ _ ↦ ?_
    simp only [h_inner]
    rw [mul_sum, ← sum_filter_add_sum_filter_not (Iic (p.log B)) (fun e ↦ 0 < e), h_zero,
      sum_singleton, add_comm]
    congr 1
    · dsimp only [w0]
      split_ifs <;> ring
    · refine sum_congr rfl fun e _ ↦ ?_
      dsimp only [wt]
      split_ifs <;> ring
  have h_mul_le := mul_sum_deductionTerm_le_weight p pr κ N (wt := wt) (w0 := w0) h_wt_lo h_wt_hi
    marked (p.log B)
  have h_gamma (τ : Φ) :
      (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) = 1 / ((p : ℝ) - 1) - ρ τ := by
    rw [h_rate τ, ← tsum_mul_left]
    refine tsum_congr fun e ↦ ?_
    dsimp only [wt]
    by_cases h1 : e ∈ S τ <;> by_cases h2 : 0 < e <;> simp [h1, h2]
  simp only [h_gamma] at h_mul_le
  have h_split :
      (∑ τ : Φ, (1 / ((p : ℝ) - 1) - ρ τ) * (boxesAt κ N τ : ℝ)) -
        (∑ τ : Φ, (1 / ((p : ℝ) - 1) - ρ τ) * (boxesAt (eraseHeightOne κ marked) N τ : ℝ)) =
      ∑ τ : Φ, (1 / ((p : ℝ) - 1) - ρ τ) *
        ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ marked) N τ) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun τ _ ↦ by ring
  refine h_cut.trans (Real.rpow_le_rpow_of_exponent_le (mod_cast Nat.Prime.one_le Fact.out) ?_)
  rw [fillingCharge_congr (w := w') (fun τ h b h_occurs ↦ ite_eq_right h_occurs) i']
  dsimp only [N, B] at h_ded h_mul_le h_split ⊢
  rw [h_ded]
  linarith [h_mul_le, h_split]

end SourceExitsWeighted

end New

/-! ## The contract with one modulus per source -/

namespace ERH

open New

section WeightedContract

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {Φ n n' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype n']

open Classical in
/-- **Translated-pattern count contract with one modulus per source place.** Every series `F ∈ ℱ`
has the source-labelled `HasPatternForm` for `CouplingPattern.ofSourceExits S pr`, with per-place
scales `ϖ τ` of valuation `ρ τ` and a common constant `κc`. Each source `τ` has its own divisor
`π τ ∣ p`, of valuation `v τ`, that pays for its couplings: every coefficient `l τ e j` of the
exponent satisfies `‖κc * l τ e j * π τ‖ ≤ p ^ (-1 / (p - 1))`, and the scale `ϖ τ` matches the
exit rate `v τ * ∑'_{e ∈ S τ, 0 < e} p⁻ᵉ`. For a constant `v` and `κc` with
`‖κc * π‖ ≤ p ^ (-1 / (p - 1))` this is `ERH.PatternCountContract`. The case that needs it is the
prime `p = P.d` below the ramified prime `(δ)` of `F = k(√−δ)` when `k ≠ ℚ`: `v τ = 1 / 2` at the
places above `(δ)` and `v τ = 1` at the others. -/
def WeightedPatternCountContract (S : Φ → Set ℕ) (pr : ℕ → Φ → Φ) (v : Φ → ℝ)
    (ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])) : Prop :=
  ∃ (π : Φ → valRingCp p) (ϖ : Φ → ℂ_[p]) (ρ : Φ → ℝ) (κc : ℂ_[p]),
    (∀ τ : Φ, π τ ∣ (p : valRingCp p)) ∧
    (∀ τ : Φ, ‖(π τ : ℂ_[p])‖ = (p : ℝ) ^ (-v τ)) ∧
    (∀ τ : Φ, ‖ϖ τ‖ = (p : ℝ) ^ (-ρ τ)) ∧
    (∀ τ : Φ, 1 / ((p : ℝ) - 1) - ρ τ =
      v τ * ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) ∧
    ∀ F ∈ ℱ, ∃ l : Φ → ℕ → ℕ → valRingCp p,
      (∀ (τ : Φ) (e j : ℕ), ‖κc * (l τ e j : ℂ_[p]) * (π τ : ℂ_[p])‖ ≤
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ)) ∧
      HasPatternForm (CouplingPattern.ofSourceExits S pr) ϖ κc l F

omit [DecidableEq Φ] in
/-- `ERH.PatternCountContract` is the case of `ERH.WeightedPatternCountContract` with the same
modulus at every source. -/
theorem PatternCountContract.toWeightedPatternCountContract {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ}
    {vπ : ℝ} {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (hC : ERH.PatternCountContract S pr vπ ℱ) :
    ERH.WeightedPatternCountContract S pr (fun _ ↦ vπ) ℱ := by
  obtain ⟨π, ϖ, ρ, κc, hπ_dvd, -, hπ, hκc, hϖ, h_rate, h_all⟩ := hC
  refine ⟨fun _ ↦ π, ϖ, ρ, κc, fun _ ↦ hπ_dvd, fun _ ↦ hπ, hϖ, h_rate, fun F hF ↦ ?_⟩
  obtain ⟨l, hl⟩ := h_all F hF
  refine ⟨l, fun τ e j ↦ ?_, hl⟩
  calc ‖κc * (l τ e j : ℂ_[p]) * (π : ℂ_[p])‖ = ‖κc * (π : ℂ_[p])‖ * ‖(l τ e j : ℂ_[p])‖ := by
        rw [mul_right_comm, norm_mul]
    _ ≤ ‖κc * (π : ℂ_[p])‖ := mul_le_of_le_one_right (norm_nonneg _) (l τ e j).property
    _ ≤ _ := hκc

open Classical in
/-- **Minor-product consumer of `ERH.WeightedPatternCountContract`.** -/
theorem WeightedPatternCountContract.norm_jet_minorProd_le [DecidableEq n']
    {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ} {v : Φ → ℝ}
    {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (hC : ERH.WeightedPatternCountContract S pr v ℱ)
    {F : MvPowerSeries (Φ × n' × n) ℂ_[p]} (hF : F ∈ ℱ)
    {κ : Φ → ℕ → ℕ} (marked : Finset Φ) (w : Φ → ℕ → n' → ℕ)
    (hw : ∀ (τ : Φ) (e : ℕ), e ∈ S τ → ∀ (h : ℕ) (b : n'),
      κ τ 1 ≠ 0 → κ (pr e τ) h ≠ 0 → τ ∈ marked ∨ h = 1 ∧ pr e τ ∈ marked →
        w τ 1 b ≠ 0 ∨ w (pr e τ) h b ≠ 0)
    (i' : WeylIndex n' κ) (y : Φ → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    ‖jet ℂ_[p] (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' -
        (predictedDivisibilityOnWeight p pr (eraseHeightOne κ marked) N
            (fun τ e ↦ if e ∈ S τ then v τ else 0) (fun τ ↦ if 0 ∈ S τ then v τ else 0) +
          ∑ τ : Φ, (∑' e : ℕ, if 0 < e then (if e ∈ S τ then v τ else 0) * (p : ℝ)⁻¹ ^ e else 0) *
            ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ marked) N τ) -
          polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
  obtain ⟨π, ϖ, ρ, κc, hπ_dvd, hπ, hϖ, h_rate, h_all⟩ := hC
  obtain ⟨l, hκ, hl⟩ := h_all F hF
  have h := norm_jet_minorProd_le_of_sourceExits_charges_weighted (κ := κ) hπ_dvd hπ hκ hϖ h_rate
    hl marked w hw i' y
  have h_gamma (τ : Φ) :
      (∑' e : ℕ, if 0 < e then (if e ∈ S τ then v τ else 0) * (p : ℝ)⁻¹ ^ e else 0) =
        1 / ((p : ℝ) - 1) - ρ τ := by
    rw [h_rate τ, ← tsum_mul_left]
    refine tsum_congr fun e ↦ ?_
    by_cases h1 : e ∈ S τ <;> by_cases h2 : 0 < e <;> simp [h1, h2]
  simpa only [h_gamma] using h

open Classical in
/-- **`ERH.WeightedPatternCountContract` gives `ERH.WeightedSchurDivisibility`** for the weights
`wt τ e = if e ∈ S τ then v τ else 0` and `w0 τ = if 0 ∈ S τ then v τ else 0`: every Schur-jet
entry of every `F ∈ ℱ` has the divisibility predicted by `predictedDivisibilityOnWeight`. -/
theorem WeightedPatternCountContract.toWeightedSchurDivisibility [DecidableEq n] [DecidableEq n']
    {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ} {v : Φ → ℝ}
    {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (hC : ERH.WeightedPatternCountContract S pr v ℱ) :
    ERH.WeightedSchurDivisibility S pr
      (fun τ e ↦ if e ∈ S τ then v τ else 0) (fun τ ↦ if 0 ∈ S τ then v τ else 0) ℱ := by
  intro F hF κ hκ marked w hw i' i
  obtain ⟨y, hy⟩ := exists_norm_schurJet_le_norm_jet_minorProd hκ F i' i
  exact hy.trans (hC.norm_jet_minorProd_le hF marked w hw i' y)

end WeightedContract

/-! ## Rescaling, change of partner map, and restriction of the family -/

section WeightedContractRescale

open MvPowerSeries
open scoped Classical MvPowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime] {Φ n n' : Type} [Fintype Φ] [Fintype n] [Fintype n']

/-- `ERH.WeightedPatternCountContract` passes to a smaller family of series. -/
theorem WeightedPatternCountContract.mono {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ} {v : Φ → ℝ}
    {ℱ ℱ' : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])} (h_sub : ℱ' ⊆ ℱ)
    (hC : ERH.WeightedPatternCountContract S pr v ℱ) :
    ERH.WeightedPatternCountContract S pr v ℱ' := by
  obtain ⟨π, ϖ, ρ, κc, hπ_dvd, hπ, hϖ, h_rate, h_all⟩ := hC
  exact ⟨π, ϖ, ρ, κc, hπ_dvd, hπ, hϖ, h_rate, fun F hF ↦ h_all F (h_sub hF)⟩

/-- Congruence of `ERH.WeightedPatternCountContract` in the partner map `pr`: only the values
`pr e τ` for `e ∈ S τ` are read by `CouplingPattern.ofSourceExits S pr`. -/
theorem WeightedPatternCountContract.congr_partner {S : Φ → Set ℕ} {pr₁ pr₂ : ℕ → Φ → Φ}
    {v : Φ → ℝ} {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (hpr : ∀ (τ : Φ) (e : ℕ), e ∈ S τ → pr₁ e τ = pr₂ e τ)
    (hC : ERH.WeightedPatternCountContract S pr₁ v ℱ) :
    ERH.WeightedPatternCountContract S pr₂ v ℱ := by
  have h_coup : ∀ (τ : Φ) (e : ℕ),
      (CouplingPattern.ofSourceExits S pr₁).coupling (p := p) (c := n' × n) τ e =
        (CouplingPattern.ofSourceExits S pr₂).coupling (p := p) (c := n' × n) τ e := by
    intro τ e
    unfold CouplingPattern.coupling CouplingPattern.ofSourceExits
    dsimp only
    by_cases he : e ∈ S τ
    · rw [ite_eq_left he]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 : x.1 = τ := Finset.mem_singleton.1 (Finset.mem_product.1 hx).1
      rw [hx1, hpr τ e he]
    · rw [ite_eq_right he]
      simp
  have h_csum : ∀ (l : Φ → ℕ → ℕ → valRingCp p),
      (CouplingPattern.ofSourceExits S pr₁).couplingSum (p := p) (c := n' × n) l =
        (CouplingPattern.ofSourceExits S pr₂).couplingSum (p := p) (c := n' × n) l := by
    intro l
    unfold CouplingPattern.couplingSum CouplingPattern.labelSum
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    ext d
    simp only [h_coup]
  obtain ⟨π, ϖ, ρ, κc, hπ_dvd, hπ, hϖ, h_rate, h_all⟩ := hC
  refine ⟨π, ϖ, ρ, κc, hπ_dvd, hπ, hϖ, h_rate, fun F hF ↦ ?_⟩
  obtain ⟨l, hκ, W, hW⟩ := h_all F hF
  exact ⟨l, hκ, W, by rwa [h_csum l] at hW⟩

/-- Per-place `p`-integral rescaling (`‖s_scale τ‖ ≤ 1`) preserves
`ERH.WeightedPatternCountContract`: the coefficients of the exponent are multiplied by integral
numbers, so the bounds `‖κc * l τ e j * π τ‖ ≤ p ^ (-1 / (p - 1))` persist. -/
theorem WeightedPatternCountContract.of_rescale_le_one {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ}
    {v : Φ → ℝ} {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (s_scale : Φ → ℂ_[p]) (hs : ∀ τ, ‖s_scale τ‖ ≤ 1)
    (hC : ERH.WeightedPatternCountContract S pr v ℱ) :
    ERH.WeightedPatternCountContract S pr v
      {G | ∃ F ∈ ℱ, G = F.rescale (fun z : Φ × n' × n ↦ s_scale z.1)} := by
  let u : Φ → valRingCp p := fun τ ↦ ⟨s_scale τ, hs τ⟩
  let Z : Φ × n' × n → MvPowerSeries (Φ × n' × n) (valRingCp p) := fun x ↦ u x.1 • X x
  have hZ : ∀ x, constantCoeff (Z x) = 0 := fun x ↦ by simp [Z]
  have hZ_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  have h_coup (τ : Φ) (e : ℕ) :
      ((CouplingPattern.ofSourceExits S pr).coupling (p := p) (c := n' × n) τ e).subst Z =
        (u τ ^ (p ^ e) * u (pr e τ)) •
          (CouplingPattern.ofSourceExits S pr).coupling (p := p) (c := n' × n) τ e := by
    rw [← substAlgHom_apply hZ_subst]
    unfold CouplingPattern.coupling CouplingPattern.ofSourceExits
    dsimp only
    by_cases he : e ∈ S τ
    · rw [ite_eq_left he, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 : x.1 = τ := Finset.mem_singleton.1 (Finset.mem_product.1 hx).1
      rw [map_mul, map_pow, substAlgHom_apply, substAlgHom_apply, subst_X hZ_subst, subst_X hZ_subst]
      simp only [Z, hx1, smul_pow, smul_mul_smul_comm]
    · rw [ite_eq_right he, Finset.empty_product, Finset.sum_empty, map_zero, smul_zero]
  obtain ⟨π, ϖ, ρ, κc, hπ_dvd, hπ, hϖ, h_rate, h_all⟩ := hC
  refine ⟨π, ϖ, ρ, κc, hπ_dvd, hπ, hϖ, h_rate, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨lp, hκ, hlp⟩ := h_all F hF
  have h_subst :
      (F.rescale fun x : Φ × n' × n ↦ (u x.1 : ℂ_[p])).rescale (fun x : Φ × n' × n ↦ ϖ x.1) =
        F.subst fun x : Φ × n' × n ↦ ϖ x.1 • seriesToCp (Z x) := by
    rw [rescale_rescale, rescale_eq_subst]
    congr! with x
    simp [Z, smul_smul, mul_comm]
  have h_csum :
      ((CouplingPattern.ofSourceExits S pr).couplingSum (p := p) (c := n' × n) lp).subst Z =
        (CouplingPattern.ofSourceExits S pr).couplingSum (p := p) (c := n' × n)
          (fun τ e j ↦ (u τ ^ (p ^ e) * u (pr e τ)) ^ (p ^ j) * lp τ e j) := by
    rw [← substAlgHom_apply hZ_subst, CouplingPattern.couplingSum,
      CouplingPattern.couplingSum, map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [substAlgHom_apply]
    refine (CouplingPattern.hasSum_subst_labelSum (𝔓 := CouplingPattern.ofSourceExits S pr)
      (l := lp) hZ τ).unique ?_
    refine (CouplingPattern.hasSum_labelSum (p := p)
      (𝔓 := CouplingPattern.ofSourceExits S pr)
      (l := fun τ e j ↦ (u τ ^ (p ^ e) * u (pr e τ)) ^ (p ^ j) * lp τ e j) (c := n' × n) τ).congr_fun
      fun ⟨e, j⟩ ↦ ?_
    rw [h_coup τ e, smul_pow, smul_smul, mul_comm (lp τ e j)]
  refine ⟨fun τ e j ↦ (u τ ^ (p ^ e) * u (pr e τ)) ^ (p ^ j) * lp τ e j, fun τ e j ↦ ?_, ?_⟩
  · set a : valRingCp p := (u τ ^ (p ^ e) * u (pr e τ)) ^ (p ^ j)
    calc ‖κc * ((a * lp τ e j : valRingCp p) : ℂ_[p]) * (π τ : ℂ_[p])‖
        = ‖(a : ℂ_[p])‖ * ‖κc * (lp τ e j : ℂ_[p]) * (π τ : ℂ_[p])‖ := by
          rw [← norm_mul, Subring.coe_mul]
          congr 1
          ring
      _ ≤ ‖κc * (lp τ e j : ℂ_[p]) * (π τ : ℂ_[p])‖ :=
          mul_le_of_le_one_left (norm_nonneg _) a.property
      _ ≤ _ := hκ τ e j
  · unfold HasPatternForm
    change ∃ W, (F.rescale fun x : Φ × n' × n ↦ (u x.1 : ℂ_[p])).rescale (fun x ↦ ϖ x.1) = _
    rw [h_subst, ← h_csum]
    exact hlp.exists_subst_eq_mul_expSubst hZ

end WeightedContractRescale

end ERH
