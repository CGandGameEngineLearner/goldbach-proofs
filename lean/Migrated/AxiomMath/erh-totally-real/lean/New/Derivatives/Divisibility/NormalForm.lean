import Lib.General.Algebra.SeriesBounds
import Lib.General.Algebra.SeriesCongruences
import Lib.General.NumberTheory.PadicLimitsValuation

/-!
# Couplings and the normal form

* `New.PairPattern`, `New.PairPattern.coupling`, `New.PairPattern.couplingSum`, `New.HasPairForm`:
  multi-partner weighted pair couplings `Γ_{r, e} = ∑ c_{τ τ'} z_(τ, i) ^ p ^ e * z_(τ', i)`
  allowing `e = 0` and arbitrary integral coefficients, together with common-modulus reduction
  (`HasPairForm.of_scale_mul`, `HasPairForm.mul_common`) and Frobenius-power pooling
  (`HasPairForm.of_prod_pow_mul`, R13 `auxiliary-upper-assembly.md` §3).
* `New.CouplingPattern`, `New.CouplingPattern.coupling`, `New.CouplingPattern.couplingSum`,
  `New.HasPatternForm`: the partner-function specialization `CouplingPattern.toPair`
  (`New.hasPairForm_toPair_iff`) and R10 Frobenius-power pooling (`HasPatternForm.of_prod_pow_mul`).
* `New.coupling`, `New.couplingSum`, `New.HasNormalForm`: the one-label specialization
  `CouplingPattern.ofPartner S pr` with constant scale `ϖ` and `c_ϖ = ϖ ^ (p + 1) / p`
  (`New.hasPatternForm_ofPartner_iff`).
* `New.HasNormalForm.rescale`: the normal form is kept, with other numbers `λ_{e j}`, under
  `z ↦ α z` with `α` integral; so its existence depends only on the valuation of `ϖ`
  (`New.HasNormalForm.exists_of_norm_eq`).
* `New.dvd_pderiv_couplingSum_sub`: the derivatives of `Ξ` modulo `p`, if `0 ∉ S`. They are not
  needed for the divisibility bound, only for its sharpness.

## Notation

* `valRingCp p` is the valuation ring `𝒪` of `ℂ_[p]`; a series over it is called integral.
* `seriesToCp W` is the series `W` over `𝒪`, seen as a series over `ℂ_[p]`.
* `expSubst g` is the series `exp g`, for `g` without constant term.
* The variables `z_x` are indexed by pairs `x = (τ, i)` in `Φ × c`, for finite types `Φ` and `c`;
  the elements `τ` of `Φ` are called places.
-/

open MvPowerSeries WithPiTopology IsLocalRing

namespace New

/-- A pattern of couplings on a set `Φ` of places with labels in `L`: for each label `r` and
exponent `e` (including `e = 0`), a finite set `pairs r e` of coupled pairs `(τ, τ')` and an
integral coefficient `coef r e x` for each pair `x`. A place may have several partners, or none. -/
structure PairPattern (p : ℕ) [Fact p.Prime] (L Φ : Type) where
  /-- The coupled pairs `(place, partner)` for the label `r` at the exponent `e`. -/
  pairs : L → ℕ → Finset (Φ × Φ)
  /-- The integral coefficient of a coupled pair for the label `r` at the exponent `e`. -/
  coef : L → ℕ → Φ × Φ → valRingCp p

/-- A pattern of couplings on a set `Φ` of places, with labels in `L`: for a label `r` and an
exponent `e`, the set `dom r e` of places that have a partner, and the partner `pr r e τ` of such
a place `τ`. -/
structure CouplingPattern (L Φ : Type) where
  /-- The places with a partner for the label `r` at the exponent `e`. -/
  dom : L → ℕ → Finset Φ
  /-- The partner of a place for the label `r` at the exponent `e` (used on `dom r e` only). -/
  pr : L → ℕ → Φ → Φ

variable {p : ℕ} [Fact p.Prime] {Φ c : Type} [Fintype Φ] [Fintype c]

/-- The coupling `Γ_e = ∑ z_(τ,i) ^ p ^ e * z_(τ',i)`, summed over all `(τ, i) : Φ × c`, where
`τ' = pr e τ` is the partner of `τ`. -/
noncomputable def coupling (pr : ℕ → Φ → Φ) (e : ℕ) : MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑ x : Φ × c, X x ^ p ^ e * X (pr e x.1, x.2)

/-- The series `Ξ = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, where `λ_{e j} = l e j` and `Γ_e` is the
coupling for the partner rule `pr`. -/
noncomputable def couplingSum (S : Set ℕ) (pr : ℕ → Φ → Φ) (l : ℕ → ℕ → valRingCp p) :
    MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑' x : S × ℕ, l x.1 x.2 • coupling pr x.1 ^ p ^ x.2

/-- `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`:
`F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and
`c_ϖ = ϖ ^ (p + 1) / p`. -/
def HasNormalForm (S : Set ℕ) (pr : ℕ → Φ → Φ) (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p)
    (F : MvPowerSeries (Φ × c) ℂ_[p]) : Prop :=
  ∃ W : MvPowerSeries (Φ × c) (valRingCp p),
    F.rescale (fun _ : Φ × c ↦ ϖ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp (couplingSum S pr l))

variable {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]} {l : ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (Φ × c) ℂ_[p]}

/-- A substitution `Z` that is allowed (`HasSubst Z`) commutes with the exponential:
`(exp g)(Z) = exp (g(Z))` if `g(0) = 0`. -/
lemma subst_expSubst {σ τ : Type} {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0)
    {Z : σ → MvPowerSeries τ ℂ_[p]} (hZ : HasSubst Z) :
    (expSubst g).subst Z = expSubst (g.subst Z) :=
  subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hg).const hZ _

/-- If `‖a π‖ ≤ p ^ (-1 / (p - 1))` and the integral series `G` has no constant term and
coefficients divisible by `π` in degrees at most `B`, then `exp (a G)` is integral in these
degrees. -/
lemma norm_coeff_expSubst_smul_le_one {τ : Type} {a : ℂ_[p]} {π : valRingCp p}
    (hπ : ‖a * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {G : MvPowerSeries τ (valRingCp p)}
    (hG : constantCoeff G = 0) {B : ℕ} (h_dvd : ∀ d : τ →₀ ℕ, d.degree ≤ B → π ∣ coeff d G)
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) : ‖coeff m (expSubst (a • seriesToCp G))‖ ≤ 1 := by
  refine norm_coeff_expSubst_le_one (r := (p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) (by simp [hG])
    (by positivity) (fun j ↦ ?_) (fun d hd ↦ ?_) hm
  · rw [← Real.rpow_mul_natCast p.cast_nonneg, neg_mul, one_div_mul_eq_div, norm_factorial_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le (mod_cast (Fact.out : p.Prime).one_le) ?_
    have h_pos : (0 : ℝ) < p - 1 := sub_pos.2 (mod_cast (Fact.out : p.Prime).one_lt)
    exact neg_le_neg (div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) h_pos.le)
  · calc ‖coeff d (a • seriesToCp G)‖ = ‖a * (coeff d G : valRingCp p)‖ := rfl
      _ ≤ p ^ (-(1 / (p - 1)) : ℝ) := by
        grw [← hπ, norm_mul, norm_mul, dvd_iff_norm_le.1 (h_dvd d hd)]

section PatternForm

variable {L : Type} [Fintype L]

namespace CouplingPattern

variable (𝔓 : CouplingPattern L Φ)

/-- The coupling `Γ_{r, e} = ∑ z_(τ, i) ^ p ^ e * z_(τ', i)`, summed over the places
`τ ∈ 𝔓.dom r e` and all `i : c`, where `τ' = 𝔓.pr r e τ` is the partner of `τ`. -/
noncomputable def coupling (r : L) (e : ℕ) : MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑ x ∈ 𝔓.dom r e ×ˢ (Finset.univ : Finset c), X x ^ p ^ e * X (𝔓.pr r e x.1, x.2)

/-- The part of the exponent with the label `r`: `∑_{e, j} λ_{r e j} Γ_{r, e} ^ p ^ j`. -/
noncomputable def labelSum (l : L → ℕ → ℕ → valRingCp p) (r : L) :
    MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑' x : ℕ × ℕ, l r x.1 x.2 • 𝔓.coupling r x.1 ^ p ^ x.2

/-- The series `Ξ = ∑_r ∑_{e, j} λ_{r e j} Γ_{r, e} ^ p ^ j`, where `λ_{r e j} = l r e j`. -/
noncomputable def couplingSum (l : L → ℕ → ℕ → valRingCp p) : MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑ r : L, 𝔓.labelSum l r

variable {𝔓} {l : L → ℕ → ℕ → valRingCp p}

omit [Fintype Φ] [Fintype L] in
/-- The coupling `Γ_{r, e}` after a substitution. -/
lemma subst_coupling {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : HasSubst Z)
    (r : L) (e : ℕ) : (𝔓.coupling r e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z =
      ∑ x ∈ 𝔓.dom r e ×ˢ (Finset.univ : Finset c), Z x ^ p ^ e * Z (𝔓.pr r e x.1, x.2) := by
  simp only [coupling, ← coe_substAlgHom hZ, map_sum, map_mul, map_pow, substAlgHom_X]

omit [Fintype Φ] [Fintype L] in
/-- The coupling `Γ_{r, e}` has order at least `p ^ e + 1`. -/
lemma le_order_coupling (r : L) (e : ℕ) :
    ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (𝔓.coupling r e : MvPowerSeries (Φ × c) (valRingCp p)).order := by
  refine le_order fun d hd ↦ ?_
  rw [coupling, map_sum]
  refine Finset.sum_eq_zero fun x _ ↦ coeff_of_lt_order (hd.trans_le ?_)
  grw [← le_order_mul, ← le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_X x),
    ← one_le_order_iff_constCoeff_eq_zero.2 (constantCoeff_X _), Nat.cast_succ]

omit [Fintype Φ] [Fintype L] in
/-- The sum that defines `labelSum l r` converges. -/
lemma hasSum_labelSum (r : L) :
    HasSum (fun x : ℕ × ℕ ↦ l r x.1 x.2 • 𝔓.coupling r x.1 ^ p ^ x.2)
      (𝔓.labelSum l r : MvPowerSeries (Φ × c) (valRingCp p)) := by
  have h := summable_smul_pow_pow (Fact.out : p.Prime).one_lt
    (fun e ↦ 𝔓.le_order_coupling (c := c) (p := p) r e) Set.univ (l r)
  exact ((((Equiv.Set.univ ℕ).prodCongr (Equiv.refl ℕ)).summable_iff
    (f := fun x : ℕ × ℕ ↦ l r x.1 x.2 • 𝔓.coupling (c := c) r x.1 ^ p ^ x.2)).1 h).hasSum

omit [Fintype Φ] [Fintype L] in
lemma constantCoeff_labelSum (r : L) :
    constantCoeff (𝔓.labelSum l r : MvPowerSeries (Φ × c) (valRingCp p)) = 0 := by
  refine ((hasSum_labelSum (𝔓 := 𝔓) (l := l) (c := c) r).map constantCoeff
    (continuous_constantCoeff _)).unique ?_
  have h_zero (e : ℕ) : constantCoeff (𝔓.coupling (c := c) (p := p) r e) = 0 := by
    simp [coupling, (Fact.out : p.Prime).ne_zero]
  simp [Function.comp_def, h_zero, (Fact.out : p.Prime).ne_zero]

omit [Fintype Φ] in
/-- The series `couplingSum l` has no constant term. -/
lemma constantCoeff_couplingSum :
    constantCoeff (𝔓.couplingSum l : MvPowerSeries (Φ × c) (valRingCp p)) = 0 := by
  simp [couplingSum, constantCoeff_labelSum]

omit [Fintype L] in
/-- A substitution of series without constant term into `labelSum l r` may be carried out term by
term. -/
lemma hasSum_subst_labelSum {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)}
    (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) (r : L) :
    HasSum (fun x : ℕ × ℕ ↦ l r x.1 x.2 • (𝔓.coupling (p := p) r x.1).subst Z ^ p ^ x.2)
      ((𝔓.labelSum l r).subst Z) := by
  have h_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  simpa only [Function.comp_def, coe_substAlgHom, subst_smul h_subst, subst_pow h_subst] using
    (hasSum_labelSum (𝔓 := 𝔓) (l := l) r).map (substAlgHom h_subst)
      (by simpa only [coe_substAlgHom] using continuous_subst_of_constantCoeff_eq_zero hZ)

omit [Fintype L] in
/-- A substitution of series without constant term does not lower orders, so `Γ_{r, e}(Z) ^ p ^ j`
has order at least `p ^ e + 1`. -/
lemma le_order_subst_coupling_pow {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)}
    (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) (r : L) (e j : ℕ) :
    ((p ^ e + 1 : ℕ) : ℕ∞) ≤ ((𝔓.coupling (p := p) r e).subst Z ^ p ^ j).order := by
  calc ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (𝔓.coupling (p := p) (c := c) r e).order := le_order_coupling r e
    _ ≤ ((𝔓.coupling (p := p) r e).subst Z).order := by
      grw [← le_order_subst (hasSubst_of_constantCoeff_zero hZ),
        ← le_iInf fun x ↦ one_le_order_iff_constCoeff_eq_zero.2 (hZ x), one_mul]
    _ ≤ ((𝔓.coupling (p := p) r e).subst Z ^ p ^ j).order := by
      grw [← le_order_pow, ← Nat.one_le_pow j p (Fact.out : p.Prime).pos, one_nsmul]

/-- If the series `Z_x` have no constant term and `π` divides `Γ_{r, e}(Z)` for all labels `r` and
all `e ≤ log_p B`, then `π` divides the coefficients of `Ξ(Z)` in degrees at most `B`. -/
lemma dvd_coeff_subst_couplingSum {π : valRingCp p} {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ (r : L) (e : ℕ), e ≤ p.log B →
      C π ∣ (𝔓.coupling r e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {d : τ →₀ ℕ} (hd : d.degree ≤ B) : π ∣ coeff d ((𝔓.couplingSum l).subst Z) := by
  have hp : p.Prime := Fact.out
  have h_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  have h_sum : (𝔓.couplingSum l).subst Z = ∑ r : L, (𝔓.labelSum l r).subst Z := by
    simp only [couplingSum, ← coe_substAlgHom h_subst, map_sum]
  rw [h_sum, map_sum]
  refine Finset.dvd_sum fun r _ ↦ ?_
  refine dvd_of_hasSum (hasSum_iff_hasSum_coeff.1 (hasSum_subst_labelSum hZ r) d) ?_
  rintro ⟨e, j⟩
  set G : MvPowerSeries τ (valRingCp p) := (𝔓.coupling (p := p) r e).subst Z ^ p ^ j
  suffices h_dvd : π ∣ coeff d G by simpa only [coeff_smul] using h_dvd.mul_left (l r e j)
  obtain h_le | h_lt := le_or_gt e (p.log B)
  · exact C_dvd_iff_forall_dvd_coeff.1 ((hΓ r e h_le).pow (pow_ne_zero j hp.ne_zero)) d
  · have h_deg : d.degree < p ^ e + 1 :=
      (hd.trans_lt (Nat.lt_pow_of_log_lt hp.one_lt h_lt)).trans (Nat.lt_succ_self _)
    rw [coeff_of_lt_order ((Nat.cast_lt.2 h_deg).trans_le (le_order_subst_coupling_pow hZ r e j))]
    exact dvd_zero π

open Classical in
/-- The pattern of the one-label normal form: at exponents `e ∈ S` every place has the partner
`pr e τ`, and at other exponents no place has a partner. -/
noncomputable def ofPartner (S : Set ℕ) (pr : ℕ → Φ → Φ) : CouplingPattern Unit Φ where
  dom _ e := if e ∈ S then Finset.univ else ∅
  pr _ := pr

open Classical in
/-- The source-labelled pattern (R10, `translated-pattern-transfer.md` eq. (8)): one label per
native source place `τ : Φ`, with `dom τ e = {τ}` when `e ∈ S τ` and `∅` otherwise, and partner
`pr e`. -/
noncomputable def ofSourceExits (S : Φ → Set ℕ) (pr : ℕ → Φ → Φ) : CouplingPattern Φ Φ where
  dom τ e := if e ∈ S τ then {τ} else ∅
  pr _ := pr

lemma coupling_ofPartner (S : Set ℕ) (pr : ℕ → Φ → Φ) (e : ℕ) :
    ((ofPartner S pr).coupling () e : MvPowerSeries (Φ × c) (valRingCp p)) =
      open Classical in if e ∈ S then New.coupling pr e else 0 := by
  classical
  by_cases he : e ∈ S
  · simp [CouplingPattern.coupling, ofPartner, he, New.coupling]
  · simp [CouplingPattern.coupling, ofPartner, he]

end CouplingPattern

/-- `F` has the normal form for the pattern `𝔓`, the per-place scales `ϖ_τ`, the constant `κ`, and
the integral coefficients `λ_{r e j} = l r e j`:
`F(ϖ_τ z_(τ, i)) = W exp (κ ∑_r ∑_{e, j} λ_{r e j} Γ_{r, e} ^ p ^ j)` with `W` integral. -/
def HasPatternForm (𝔓 : CouplingPattern L Φ) (ϖ : Φ → ℂ_[p]) (κ : ℂ_[p])
    (l : L → ℕ → ℕ → valRingCp p) (F : MvPowerSeries (Φ × c) ℂ_[p]) : Prop :=
  ∃ W : MvPowerSeries (Φ × c) (valRingCp p),
    F.rescale (fun x : Φ × c ↦ ϖ x.1) = seriesToCp W * expSubst (κ • seriesToCp (𝔓.couplingSum l))

variable {𝔓 : CouplingPattern L Φ} {ϖp : Φ → ℂ_[p]} {κ : ℂ_[p]} {lp : L → ℕ → ℕ → valRingCp p}

omit [Fintype Φ] in
/-- To prove that `F` has the pattern normal form with exponent `Ξ₀ = 𝔓.couplingSum lp`, it is
enough to know the exponent modulo a `π` with `‖κ π‖ ≤ p ^ (-1 / (p - 1))`: it suffices that
`F(ϖ z) = W exp (κ Ξ)` with `W`, `Ξ` integral, `Ξ(0) = 0` and `Ξ ≡ Ξ₀` modulo `π`. -/
lemma HasPatternForm.of_dvd_sub {π : valRingCp p} (hπ : ‖κ * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {W Ξ : MvPowerSeries (Φ × c) (valRingCp p)} (hΞ : constantCoeff Ξ = 0)
    (h_dvd : C π ∣ Ξ - 𝔓.couplingSum lp)
    (hF : F.rescale (fun x : Φ × c ↦ ϖp x.1) = seriesToCp W * expSubst (κ • seriesToCp Ξ)) :
    HasPatternForm 𝔓 ϖp κ lp F := by
  set G : MvPowerSeries (Φ × c) (valRingCp p) := Ξ - 𝔓.couplingSum lp with hG
  have hG_zero : constantCoeff G = 0 := by
    simp [hG, hΞ, CouplingPattern.constantCoeff_couplingSum]
  have h_int (d : Φ × c →₀ ℕ) : ‖coeff d (expSubst (κ • seriesToCp G))‖ ≤ 1 :=
    norm_coeff_expSubst_smul_le_one hπ hG_zero
      (fun d' _ ↦ C_dvd_iff_forall_dvd_coeff.1 h_dvd d') le_rfl
  obtain ⟨V, hV⟩ : ∃ V : MvPowerSeries (Φ × c) (valRingCp p),
      seriesToCp V = expSubst (κ • seriesToCp G) := ⟨fun d ↦ ⟨_, h_int d⟩, rfl⟩
  have h_exp : expSubst (κ • seriesToCp Ξ) =
      seriesToCp V * expSubst (κ • seriesToCp (𝔓.couplingSum lp)) := by
    rw [hV, ← expSubst_add _ (by simp [hG_zero])
      (by simp [CouplingPattern.constantCoeff_couplingSum]), ← smul_add, ← map_add, hG,
      sub_add_cancel]
  exact ⟨W * V, by rw [hF, h_exp, map_mul seriesToCp W V, mul_assoc]⟩

/-- Let `F` have the normal form for the pattern `𝔓`. If the series `Z_x` are integral without
constant term, then `F(ϖ Z)` is an integral series times `exp (κ Ξ(Z))`. -/
lemma HasPatternForm.exists_subst_eq_mul_expSubst (hF : HasPatternForm 𝔓 ϖp κ lp F) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) :
    ∃ W : MvPowerSeries τ (valRingCp p),
      F.subst (fun x : Φ × c ↦ ϖp x.1 • seriesToCp (Z x)) =
        seriesToCp W * expSubst (κ • seriesToCp ((𝔓.couplingSum lp).subst Z)) := by
  obtain ⟨W, hW⟩ := hF
  have hZ_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  have h_subst : HasSubst fun x : Φ × c ↦ seriesToCp (Z x) := hZ_subst.map _
  have h_rescale : F.subst (fun x : Φ × c ↦ ϖp x.1 • seriesToCp (Z x)) =
      (F.rescale fun x : Φ × c ↦ ϖp x.1).subst fun x : Φ × c ↦ seriesToCp (Z x) := by
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X _) h_subst]
    simp only [Pi.smul_apply', subst_smul h_subst, subst_X h_subst]
  refine ⟨W.subst Z, ?_⟩
  rw [h_rescale, hW, subst_mul h_subst,
    subst_expSubst (by simp [CouplingPattern.constantCoeff_couplingSum]) h_subst,
    subst_smul h_subst, map_subst hZ_subst, map_subst hZ_subst]

/-- Let `F` have the normal form for the pattern `𝔓`, with scales `ϖ_τ` and constant `κ`. Let
`‖κ π‖ ≤ p ^ (-1 / (p - 1))`, and let the series `Z_x` be integral without constant term, with `π`
dividing `Γ_{r, e}(Z)` for all labels `r` and all `e ≤ log_p B`. Then the coefficients of
`F(ϖ Z)` in degrees at most `B` have norm at most `1`. -/
lemma HasPatternForm.norm_coeff_subst_le_one (hF : HasPatternForm 𝔓 ϖp κ lp F) {π : valRingCp p}
    (hπ : ‖κ * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ (r : L) (e : ℕ), e ≤ p.log B →
      C π ∣ (𝔓.coupling r e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) :
    ‖coeff m (F.subst fun x : Φ × c ↦ ϖp x.1 • seriesToCp (Z x))‖ ≤ 1 := by
  classical
  set Ξ : MvPowerSeries τ (valRingCp p) := (𝔓.couplingSum lp).subst Z
  have h_zero : constantCoeff Ξ = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hZ) hZ
      CouplingPattern.constantCoeff_couplingSum
  have h_exp (d : τ →₀ ℕ) (hd : d.degree ≤ B) :
      ‖coeff d (expSubst (κ • seriesToCp Ξ))‖ ≤ 1 :=
    norm_coeff_expSubst_smul_le_one hπ h_zero
      (fun _ hd' ↦ CouplingPattern.dvd_coeff_subst_couplingSum hZ hΓ hd') hd
  obtain ⟨W, hW⟩ : ∃ W : MvPowerSeries τ (valRingCp p),
      F.subst (fun x : Φ × c ↦ ϖp x.1 • seriesToCp (Z x)) =
        seriesToCp W * expSubst (κ • seriesToCp Ξ) := hF.exists_subst_eq_mul_expSubst hZ
  rw [hW, coeff_mul]
  refine sum_mem (S := valRingCp p) fun ⟨d₁, d₂⟩ hd ↦ ?_
  have h_le : d₂ ≤ m := le_of_add_le_right (Finset.HasAntidiagonal.mem_antidiagonal.1 hd).le
  exact mul_mem (coeff d₁ W).property (h_exp d₂ ((Finsupp.degree_mono h_le).trans hm))

end PatternForm

section PairForm

variable {L : Type} [Fintype L]

namespace PairPattern

variable (𝔓 : PairPattern p L Φ)

/-- The coupling `Γ_{r, e} = ∑ c_{τ τ'} z_(τ, i) ^ p ^ e * z_(τ', i)`, summed over the coupled
pairs `(τ, τ')` of `pairs r e` with their coefficients, and all `i : c`. Allows `e = 0`. -/
noncomputable def coupling (r : L) (e : ℕ) : MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑ x ∈ 𝔓.pairs r e, ∑ i : c, 𝔓.coef r e x • (X (x.1, i) ^ p ^ e * X (x.2, i))

/-- The part of the exponent with the label `r`: `∑_{e, j} λ_{r e j} Γ_{r, e} ^ p ^ j`. -/
noncomputable def labelSum (l : L → ℕ → ℕ → valRingCp p) (r : L) :
    MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑' x : ℕ × ℕ, l r x.1 x.2 • 𝔓.coupling r x.1 ^ p ^ x.2

/-- The series `Ξ = ∑_r ∑_{e, j} λ_{r e j} Γ_{r, e} ^ p ^ j`, where `λ_{r e j} = l r e j`. -/
noncomputable def couplingSum (l : L → ℕ → ℕ → valRingCp p) : MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑ r : L, 𝔓.labelSum l r

variable {𝔓} {l : L → ℕ → ℕ → valRingCp p}

omit [Fintype Φ] [Fintype L] in
/-- The coupling `Γ_{r, e}` after a substitution. -/
lemma subst_coupling {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : HasSubst Z)
    (r : L) (e : ℕ) : (𝔓.coupling r e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z =
      ∑ x ∈ 𝔓.pairs r e, ∑ i : c, 𝔓.coef r e x • (Z (x.1, i) ^ p ^ e * Z (x.2, i)) := by
  simp only [coupling, ← coe_substAlgHom hZ, map_sum, map_smul, map_mul, map_pow, substAlgHom_X]

omit [Fintype Φ] [Fintype L] in
/-- The coupling `Γ_{r, e}` has order at least `p ^ e + 1`. -/
lemma le_order_coupling (r : L) (e : ℕ) :
    ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (𝔓.coupling r e : MvPowerSeries (Φ × c) (valRingCp p)).order := by
  refine le_order fun d hd ↦ ?_
  simp only [coupling, map_sum]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, coeff_of_lt_order (hd.trans_le ?_), smul_zero]
  grw [← le_order_mul, ← le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_X (x.1, i)),
    ← one_le_order_iff_constCoeff_eq_zero.2 (constantCoeff_X _), Nat.cast_succ]

omit [Fintype Φ] [Fintype L] in
/-- The sum defining `labelSum l r` converges. -/
lemma hasSum_labelSum (r : L) :
    HasSum (fun x : ℕ × ℕ ↦ l r x.1 x.2 • 𝔓.coupling r x.1 ^ p ^ x.2)
      (𝔓.labelSum l r : MvPowerSeries (Φ × c) (valRingCp p)) := by
  have h := summable_smul_pow_pow (Fact.out : p.Prime).one_lt
    (fun e ↦ 𝔓.le_order_coupling (c := c) (p := p) r e) Set.univ (l r)
  exact ((((Equiv.Set.univ ℕ).prodCongr (Equiv.refl ℕ)).summable_iff
    (f := fun x : ℕ × ℕ ↦ l r x.1 x.2 • 𝔓.coupling (c := c) r x.1 ^ p ^ x.2)).1 h).hasSum

omit [Fintype Φ] [Fintype L] in
lemma constantCoeff_labelSum (r : L) :
    constantCoeff (𝔓.labelSum l r : MvPowerSeries (Φ × c) (valRingCp p)) = 0 := by
  refine ((hasSum_labelSum (𝔓 := 𝔓) (l := l) (c := c) r).map constantCoeff
    (continuous_constantCoeff _)).unique ?_
  have h_zero (e : ℕ) : constantCoeff (𝔓.coupling (c := c) (p := p) r e) = 0 := by
    simp [coupling, (Fact.out : p.Prime).ne_zero]
  simp [Function.comp_def, h_zero, (Fact.out : p.Prime).ne_zero]

omit [Fintype Φ] in
/-- The series `couplingSum l` has no constant term. -/
lemma constantCoeff_couplingSum :
    constantCoeff (𝔓.couplingSum l : MvPowerSeries (Φ × c) (valRingCp p)) = 0 := by
  simp [couplingSum, constantCoeff_labelSum]

omit [Fintype L] in
/-- Substitution of series without constant term into `labelSum l r` commutes with the sum. -/
lemma hasSum_subst_labelSum {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)}
    (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) (r : L) :
    HasSum (fun x : ℕ × ℕ ↦ l r x.1 x.2 • (𝔓.coupling (p := p) r x.1).subst Z ^ p ^ x.2)
      ((𝔓.labelSum l r).subst Z) := by
  have h_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  simpa only [Function.comp_def, coe_substAlgHom, subst_smul h_subst, subst_pow h_subst] using
    (hasSum_labelSum (𝔓 := 𝔓) (l := l) r).map (substAlgHom h_subst)
      (by simpa only [coe_substAlgHom] using continuous_subst_of_constantCoeff_eq_zero hZ)

omit [Fintype L] in
/-- Substitution of series without constant term keeps orders at least `p ^ e + 1`. -/
lemma le_order_subst_coupling_pow {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)}
    (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) (r : L) (e j : ℕ) :
    ((p ^ e + 1 : ℕ) : ℕ∞) ≤ ((𝔓.coupling (p := p) r e).subst Z ^ p ^ j).order := by
  calc ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (𝔓.coupling (p := p) (c := c) r e).order := le_order_coupling r e
    _ ≤ ((𝔓.coupling (p := p) r e).subst Z).order := by
      grw [← le_order_subst (hasSubst_of_constantCoeff_zero hZ),
        ← le_iInf fun x ↦ one_le_order_iff_constCoeff_eq_zero.2 (hZ x), one_mul]
    _ ≤ ((𝔓.coupling (p := p) r e).subst Z ^ p ^ j).order := by
      grw [← le_order_pow, ← Nat.one_le_pow j p (Fact.out : p.Prime).pos, one_nsmul]

/-- If the series `Z_x` have no constant term and `π` divides `Γ_{r, e}(Z)` for all labels `r` and
all `e ≤ log_p B`, then `π` divides the coefficients of `Ξ(Z)` in degrees at most `B`. -/
lemma dvd_coeff_subst_couplingSum {π : valRingCp p} {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ (r : L) (e : ℕ), e ≤ p.log B →
      C π ∣ (𝔓.coupling r e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {d : τ →₀ ℕ} (hd : d.degree ≤ B) : π ∣ coeff d ((𝔓.couplingSum l).subst Z) := by
  have hp : p.Prime := Fact.out
  have h_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  have h_sum : (𝔓.couplingSum l).subst Z = ∑ r : L, (𝔓.labelSum l r).subst Z := by
    simp only [couplingSum, ← coe_substAlgHom h_subst, map_sum]
  rw [h_sum, map_sum]
  refine Finset.dvd_sum fun r _ ↦ ?_
  refine dvd_of_hasSum (hasSum_iff_hasSum_coeff.1 (hasSum_subst_labelSum hZ r) d) ?_
  rintro ⟨e, j⟩
  set G : MvPowerSeries τ (valRingCp p) := (𝔓.coupling (p := p) r e).subst Z ^ p ^ j
  suffices h_dvd : π ∣ coeff d G by simpa only [coeff_smul] using h_dvd.mul_left (l r e j)
  obtain h_le | h_lt := le_or_gt e (p.log B)
  · exact C_dvd_iff_forall_dvd_coeff.1 ((hΓ r e h_le).pow (pow_ne_zero j hp.ne_zero)) d
  · have h_deg : d.degree < p ^ e + 1 :=
      (hd.trans_lt (Nat.lt_pow_of_log_lt hp.one_lt h_lt)).trans (Nat.lt_succ_self _)
    rw [coeff_of_lt_order ((Nat.cast_lt.2 h_deg).trans_le (le_order_subst_coupling_pow hZ r e j))]
    exact dvd_zero π

omit [Fintype Φ] [Fintype L] in
/-- Multiplying the coefficients `l` by an integral scalar `a` scales `labelSum`. -/
lemma labelSum_mul_left (a : valRingCp p) (r : L) :
    (𝔓.labelSum (fun r e j ↦ a * l r e j) r : MvPowerSeries (Φ × c) (valRingCp p)) =
      a • 𝔓.labelSum l r := by
  have h := (hasSum_labelSum (𝔓 := 𝔓) (l := l) (c := c) r).const_smul a
  have h' : HasSum (fun x : ℕ × ℕ ↦ (a * l r x.1 x.2) • 𝔓.coupling r x.1 ^ p ^ x.2)
      (a • (𝔓.labelSum l r : MvPowerSeries (Φ × c) (valRingCp p))) := by
    simpa only [mul_smul] using h
  exact (hasSum_labelSum (𝔓 := 𝔓) (l := fun r e j ↦ a * l r e j) (c := c) r).unique h'

omit [Fintype Φ] in
/-- Multiplying the coefficients `l` by an integral scalar `a` scales `couplingSum`. -/
lemma couplingSum_mul_left (a : valRingCp p) :
    (𝔓.couplingSum (fun r e j ↦ a * l r e j) : MvPowerSeries (Φ × c) (valRingCp p)) =
      a • 𝔓.couplingSum l := by
  simp only [couplingSum, labelSum_mul_left, Finset.smul_sum]

/-- Disjoint union of two pair patterns on the same set of places `Φ`. -/
noncomputable def sum {L₁ L₂ : Type} (𝔓₁ : PairPattern p L₁ Φ) (𝔓₂ : PairPattern p L₂ Φ) :
    PairPattern p (L₁ ⊕ L₂) Φ where
  pairs := Sum.elim 𝔓₁.pairs 𝔓₂.pairs
  coef := Sum.elim 𝔓₁.coef 𝔓₂.coef

omit [Fintype Φ] in
lemma couplingSum_sum {L₁ L₂ : Type} [Fintype L₁] [Fintype L₂]
    (𝔓₁ : PairPattern p L₁ Φ) (𝔓₂ : PairPattern p L₂ Φ)
    (l₁ : L₁ → ℕ → ℕ → valRingCp p) (l₂ : L₂ → ℕ → ℕ → valRingCp p) :
    ((𝔓₁.sum 𝔓₂).couplingSum (Sum.elim l₁ l₂) : MvPowerSeries (Φ × c) (valRingCp p)) =
      𝔓₁.couplingSum l₁ + 𝔓₂.couplingSum l₂ := by
  simp only [couplingSum, Fintype.sum_sum_type, labelSum, sum, coupling, Sum.elim_inl,
    Sum.elim_inr]

/-- Finite block-pooling of a `B`-indexed family of one-label pair patterns partitioned by
`cls : B → L` into a single `PairPattern p L Φ` (R13 `auxiliary-upper-assembly.md` §3). -/
noncomputable def pool {B : Type} [Fintype B] [DecidableEq Φ] [DecidableEq L] (cls : B → L)
    (𝔓 : B → PairPattern p Unit Φ) : PairPattern p L Φ where
  pairs r e := (Finset.univ.filter (cls · = r)).biUnion fun b ↦ (𝔓 b).pairs () e
  coef r e z :=
    ∑ b ∈ Finset.univ.filter (cls · = r), if z ∈ (𝔓 b).pairs () e then (𝔓 b).coef () e z else 0

omit [Fintype Φ] [Fintype L] in
lemma mem_pairs_pool {B : Type} [Fintype B] [DecidableEq Φ] [DecidableEq L] {cls : B → L}
    {𝔓 : B → PairPattern p Unit Φ} {r : L} {e : ℕ} {z : Φ × Φ} :
    z ∈ (PairPattern.pool cls 𝔓).pairs r e ↔ ∃ b : B, cls b = r ∧ z ∈ (𝔓 b).pairs () e := by
  simp [pool]

omit [Fintype Φ] [Fintype L] in
lemma coupling_pool {B : Type} [Fintype B] [DecidableEq Φ] [DecidableEq L] {cls : B → L}
    {𝔓 : B → PairPattern p Unit Φ} {r : L} {e : ℕ}
    (hdisj : ∀ b₁ b₂ : B, b₁ ≠ b₂ → cls b₁ = cls b₂ →
      Disjoint ((𝔓 b₁).pairs () e) ((𝔓 b₂).pairs () e)) :
    ((PairPattern.pool cls 𝔓).coupling r e : MvPowerSeries (Φ × c) (valRingCp p)) =
      ∑ b ∈ Finset.univ.filter (cls · = r), (𝔓 b).coupling () e := by
  have hpw : ((Finset.univ.filter (cls · = r) : Set B)).PairwiseDisjoint
      fun b ↦ (𝔓 b).pairs () e := fun b₁ hb₁ b₂ hb₂ hne ↦
    hdisj b₁ b₂ hne ((Finset.mem_filter.1 hb₁).2.trans (Finset.mem_filter.1 hb₂).2.symm)
  simp only [coupling, pool]
  rw [Finset.sum_biUnion hpw]
  refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun z hz ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoef :
      (∑ b' ∈ Finset.univ.filter (cls · = r),
          if z ∈ (𝔓 b').pairs () e then (𝔓 b').coef () e z else 0) =
        (𝔓 b).coef () e z := by
    rw [Finset.sum_eq_single b]
    · simp [hz]
    · intro b' hb' hne
      have hnot : z ∉ (𝔓 b').pairs () e :=
        Finset.disjoint_left.1 (hpw hb hb' hne.symm) hz
      simp [hnot]
    · intro hnb; exact absurd hb hnb
  rw [hcoef]

omit [Fintype Φ] [Fintype L] in
lemma card_filter_pairs_pool_le {B : Type} [Fintype B] [DecidableEq Φ] [DecidableEq L]
    {cls : B → L} {𝔓 : B → PairPattern p Unit Φ} {r : L} {e d : ℕ} (τ : Φ)
    (hdisj_fst : ∀ b₁ b₂ : B, b₁ ≠ b₂ → cls b₁ = cls b₂ →
      ∀ z₁ ∈ (𝔓 b₁).pairs () e, ∀ z₂ ∈ (𝔓 b₂).pairs () e, z₁.1 ≠ z₂.1)
    (hdeg : ∀ b : B, (((𝔓 b).pairs () e).filter fun z ↦ z.1 = τ).card ≤ d) :
    (((PairPattern.pool cls 𝔓).pairs r e).filter fun z ↦ z.1 = τ).card ≤ d := by
  rcases (((PairPattern.pool cls 𝔓).pairs r e).filter fun z ↦ z.1 = τ).eq_empty_or_nonempty
      with h_emp | ⟨z₀, hz₀⟩
  · simp [h_emp]
  · obtain ⟨hz₀_mem, hz₀_fst⟩ := Finset.mem_filter.1 hz₀
    obtain ⟨b₀, hb₀_cls, hb₀_mem⟩ := (mem_pairs_pool).1 hz₀_mem
    have hsub :
        ((PairPattern.pool cls 𝔓).pairs r e).filter (fun z ↦ z.1 = τ) ⊆
          ((𝔓 b₀).pairs () e).filter (fun z ↦ z.1 = τ) := by
      intro z hz
      obtain ⟨hz_mem, hz_fst⟩ := Finset.mem_filter.1 hz
      obtain ⟨b, hb_cls, hb_mem⟩ := (mem_pairs_pool).1 hz_mem
      have hbeq : b = b₀ := by
        by_contra hne
        exact hdisj_fst b b₀ hne (hb_cls.trans hb₀_cls.symm) z hb_mem z₀ hb₀_mem
          (hz_fst.trans hz₀_fst.symm)
      subst hbeq
      exact Finset.mem_filter.2 ⟨hb_mem, hz_fst⟩
    exact (Finset.card_le_card hsub).trans (hdeg b₀)

/-- Collapse all labels `R` of a `PairPattern p R Φ` into a single `Unit` label (pools the
disjoint residue rows of a single native theta-product block into one block pattern). -/
noncomputable def collapse {R : Type} [Fintype R] [DecidableEq Φ] (𝔓 : PairPattern p R Φ) :
    PairPattern p Unit Φ where
  pairs _ e := Finset.univ.biUnion fun r : R ↦ 𝔓.pairs r e
  coef _ e z := ∑ r : R, if z ∈ 𝔓.pairs r e then 𝔓.coef r e z else 0

omit [Fintype Φ] in
lemma mem_pairs_collapse {R : Type} [Fintype R] [DecidableEq Φ] {𝔓 : PairPattern p R Φ}
    {e : ℕ} {z : Φ × Φ} :
    z ∈ 𝔓.collapse.pairs () e ↔ ∃ r : R, z ∈ 𝔓.pairs r e := by
  simp [collapse]

omit [Fintype Φ] in
lemma coupling_collapse {R : Type} [Fintype R] [DecidableEq Φ] {𝔓 : PairPattern p R Φ} {e : ℕ}
    (hdisj : ∀ r₁ r₂ : R, r₁ ≠ r₂ → Disjoint (𝔓.pairs r₁ e) (𝔓.pairs r₂ e)) :
    (𝔓.collapse.coupling (c := c) () e : MvPowerSeries (Φ × c) (valRingCp p)) =
      ∑ r : R, (𝔓.coupling (c := c) r e : MvPowerSeries (Φ × c) (valRingCp p)) := by
  classical
  simp only [coupling, collapse]
  have hpw : ((Finset.univ : Finset R) : Set R).PairwiseDisjoint fun r ↦ 𝔓.pairs r e :=
    fun r₁ _ r₂ _ hne ↦ hdisj r₁ r₂ hne
  rw [Finset.sum_biUnion hpw]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hcoef : (∑ r' : R, if z ∈ 𝔓.pairs r' e then 𝔓.coef r' e z else 0) = 𝔓.coef r e z := by
    rw [Finset.sum_eq_single r]
    · simp [hz]
    · intro r' _ hne
      have hnot : z ∉ 𝔓.pairs r' e := Finset.disjoint_left.1 (hdisj r r' hne.symm) hz
      simp [hnot]
    · intro hnr; exact absurd (Finset.mem_univ r) hnr
  rw [hcoef]

end PairPattern

/-- `F` has the pair normal form for the pattern `𝔓`, scales `ϖ_τ`, constant `κ`, and coefficients
`l r e j`: `F(ϖ_τ z_(τ, i)) = W exp (κ ∑_r ∑_{e, j} l r e j • Γ_{r, e} ^ p ^ j)` with `W` integral.
Allows `e = 0` bilinear pairs and multiple partners per place (R13 `auxiliary-upper-assembly.md`
§3). -/
def HasPairForm (𝔓 : PairPattern p L Φ) (ϖ : Φ → ℂ_[p]) (κ : ℂ_[p])
    (l : L → ℕ → ℕ → valRingCp p) (F : MvPowerSeries (Φ × c) ℂ_[p]) : Prop :=
  ∃ W : MvPowerSeries (Φ × c) (valRingCp p),
    F.rescale (fun x : Φ × c ↦ ϖ x.1) = seriesToCp W * expSubst (κ • seriesToCp (𝔓.couplingSum l))

variable {𝔓 : PairPattern p L Φ} {ϖp : Φ → ℂ_[p]} {κ : ℂ_[p]} {lp : L → ℕ → ℕ → valRingCp p}

omit [Fintype Φ] in
/-- Exponent congruence modulo `π` for `HasPairForm`: if `‖κ π‖ ≤ p ^ (-1 / (p - 1))`, `Ξ(0) = 0`,
`C π ∣ Ξ - 𝔓.couplingSum lp`, and `F(ϖ z) = W exp (κ Ξ)`, then `HasPairForm 𝔓 ϖ κ lp F`. -/
lemma HasPairForm.of_dvd_sub {π : valRingCp p} (hπ : ‖κ * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {W Ξ : MvPowerSeries (Φ × c) (valRingCp p)} (hΞ : constantCoeff Ξ = 0)
    (h_dvd : C π ∣ Ξ - 𝔓.couplingSum lp)
    (hF : F.rescale (fun x : Φ × c ↦ ϖp x.1) = seriesToCp W * expSubst (κ • seriesToCp Ξ)) :
    HasPairForm 𝔓 ϖp κ lp F := by
  set G : MvPowerSeries (Φ × c) (valRingCp p) := Ξ - 𝔓.couplingSum lp with hG
  have hG_zero : constantCoeff G = 0 := by
    simp [hG, hΞ, PairPattern.constantCoeff_couplingSum]
  have h_int (d : Φ × c →₀ ℕ) : ‖coeff d (expSubst (κ • seriesToCp G))‖ ≤ 1 :=
    norm_coeff_expSubst_smul_le_one hπ hG_zero
      (fun d' _ ↦ C_dvd_iff_forall_dvd_coeff.1 h_dvd d') le_rfl
  obtain ⟨V, hV⟩ : ∃ V : MvPowerSeries (Φ × c) (valRingCp p),
      seriesToCp V = expSubst (κ • seriesToCp G) := ⟨fun d ↦ ⟨_, h_int d⟩, rfl⟩
  have h_exp : expSubst (κ • seriesToCp Ξ) =
      seriesToCp V * expSubst (κ • seriesToCp (𝔓.couplingSum lp)) := by
    rw [hV, ← expSubst_add _ (by simp [hG_zero])
      (by simp [PairPattern.constantCoeff_couplingSum]), ← smul_add, ← map_add, hG,
      sub_add_cancel]
  exact ⟨W * V, by rw [hF, h_exp, map_mul seriesToCp W V, mul_assoc]⟩

omit [Fintype Φ] in
/-- **Common-modulus exponent scaling (R13 `auxiliary-upper-assembly.md` §3).** If `F` has pair
normal form with local exponent scale `κ_w = (c_w : ℂ_[p]) * κ` (for an integral factor
`c_w : valRingCp p`, e.g. `v(κ_w) = θ - 1/e_w`, `v(κ) = θ - 1`, `v(c_w) = 1 - 1/e_w ≥ 0`), then `F`
has pair normal form with the common scale `κ`, the **same** native Cartier radii `ϖp`, and
coefficients `c_w * lp r e j`. -/
lemma HasPairForm.of_scale_mul {κw : ℂ_[p]} (hF : HasPairForm 𝔓 ϖp κw lp F)
    (cw : valRingCp p) (hcw : κw = (cw : ℂ_[p]) * κ) :
    HasPairForm 𝔓 ϖp κ (fun r e j ↦ cw * lp r e j) F := by
  obtain ⟨W, hW⟩ := hF
  refine ⟨W, ?_⟩
  rw [hW, PairPattern.couplingSum_mul_left, seriesToCp_smul, smul_smul, ← mul_comm (cw : ℂ_[p]),
    ← hcw]

omit [Fintype Φ] in
/-- **Product of common-modulus pair normal forms (R13 §3).** Multiplying two series with
`HasPairForm` at the **same** native scales `ϖp` and common exponent scale `κ` yields `HasPairForm`
for the disjoint-label union `𝔓₁.sum 𝔓₂` at the same scales `ϖp` and common `κ`. -/
lemma HasPairForm.mul_common {L₁ L₂ : Type} [Fintype L₁] [Fintype L₂]
    {𝔓₁ : PairPattern p L₁ Φ} {𝔓₂ : PairPattern p L₂ Φ}
    {l₁ : L₁ → ℕ → ℕ → valRingCp p} {l₂ : L₂ → ℕ → ℕ → valRingCp p}
    {F₁ F₂ : MvPowerSeries (Φ × c) ℂ_[p]}
    (h₁ : HasPairForm 𝔓₁ ϖp κ l₁ F₁) (h₂ : HasPairForm 𝔓₂ ϖp κ l₂ F₂) :
    HasPairForm (𝔓₁.sum 𝔓₂) ϖp κ (Sum.elim l₁ l₂) (F₁ * F₂) := by
  obtain ⟨W₁, hW₁⟩ := h₁
  obtain ⟨W₂, hW₂⟩ := h₂
  refine ⟨W₁ * W₂, ?_⟩
  rw [map_mul, hW₁, hW₂, map_mul seriesToCp, PairPattern.couplingSum_sum, map_add, smul_add,
    expSubst_add _ (by simp [PairPattern.constantCoeff_couplingSum])
      (by simp [PairPattern.constantCoeff_couplingSum])]
  ring

omit [Fintype Φ] in
/-- Multiplying a series with `HasPairForm` by any chart series `H` whose rescaling `H(ϖ z)` is
integral preserves `HasPairForm` with the same pattern, scales, constant, and coefficients
(`erh-11` Theorem T). -/
lemma HasPairForm.mul_of_mem_range (hF : HasPairForm 𝔓 ϖp κ lp F)
    {H : MvPowerSeries (Φ × c) ℂ_[p]}
    (hH : H.rescale (fun x : Φ × c ↦ ϖp x.1) ∈ seriesToCp.range) :
    HasPairForm 𝔓 ϖp κ lp (F * H) := by
  obtain ⟨W, hW⟩ := hF
  obtain ⟨W_H, hW_H⟩ := hH
  exact ⟨W * W_H, by rw [map_mul, hW, ← hW_H, map_mul seriesToCp, mul_right_comm]⟩

omit [Fintype Φ] in
/-- Raising a series with `HasPairForm` to the `N`-th power multiplies all coupling coefficients by
`N` without requiring any bound on `κ` (`erh-11` Theorem T). -/
lemma HasPairForm.pow (hF : HasPairForm 𝔓 ϖp κ lp F) (N : ℕ) :
    HasPairForm 𝔓 ϖp κ (fun r e j ↦ (N : valRingCp p) * lp r e j) (F ^ N) := by
  obtain ⟨W, hW⟩ := hF
  refine ⟨W ^ N, ?_⟩
  set Ξ : MvPowerSeries (Φ × c) (valRingCp p) := 𝔓.couplingSum lp
  have h_zero : constantCoeff (κ • seriesToCp Ξ) = 0 := by
    simp [Ξ, PairPattern.constantCoeff_couplingSum]
  have h_exp : expSubst (κ • seriesToCp Ξ) ^ N =
      expSubst (κ • seriesToCp (𝔓.couplingSum fun r e j ↦ (N : valRingCp p) * lp r e j)) := by
    rw [PairPattern.couplingSum_mul_left, seriesToCp_smul]
    change expSubst (κ • seriesToCp Ξ) ^ N = expSubst (κ • ((N : ℂ_[p]) • seriesToCp Ξ))
    rw [smul_comm κ (N : ℂ_[p]), Nat.cast_smul_eq_nsmul]
    simpa using (expSubst_sum (t := Finset.range N)
      (a := fun _ : ℕ ↦ κ • seriesToCp Ξ) (fun _ ↦ h_zero)).symm
  rw [map_pow, hW, mul_pow, ← map_pow seriesToCp, h_exp]

omit [Fintype Φ] in
/-- Multiplying two series with `HasPairForm` on the **same** pair pattern, scales, and constant
adds their coupling coefficients pointwise (`erh-11` Theorem T). -/
lemma HasPairForm.mul {l₁ l₂ : L → ℕ → ℕ → valRingCp p} {F₁ F₂ : MvPowerSeries (Φ × c) ℂ_[p]}
    (h₁ : HasPairForm 𝔓 ϖp κ l₁ F₁) (h₂ : HasPairForm 𝔓 ϖp κ l₂ F₂) :
    HasPairForm 𝔓 ϖp κ (fun r e j ↦ l₁ r e j + l₂ r e j) (F₁ * F₂) := by
  obtain ⟨W₁, hW₁⟩ := h₁
  obtain ⟨W₂, hW₂⟩ := h₂
  have h_add :
      𝔓.couplingSum (fun r e j ↦ l₁ r e j + l₂ r e j) =
        (𝔓.couplingSum l₁ : MvPowerSeries (Φ × c) (valRingCp p)) + 𝔓.couplingSum l₂ := by
    simp only [PairPattern.couplingSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact ((PairPattern.hasSum_labelSum (𝔓 := 𝔓) (l := l₁) r).add
      (PairPattern.hasSum_labelSum (𝔓 := 𝔓) (l := l₂) r)).unique (by
        simpa [add_smul] using PairPattern.hasSum_labelSum (c := c) (𝔓 := 𝔓)
          (l := fun r e j ↦ l₁ r e j + l₂ r e j) r) |>.symm
  refine ⟨W₁ * W₂, ?_⟩
  rw [map_mul, hW₁, hW₂, map_mul seriesToCp, h_add, map_add, smul_add,
    expSubst_add _ (by simp [PairPattern.constantCoeff_couplingSum])
      (by simp [PairPattern.constantCoeff_couplingSum])]
  ring

/-- Substitution into a series with `HasPairForm`. -/
lemma HasPairForm.exists_subst_eq_mul_expSubst (hF : HasPairForm 𝔓 ϖp κ lp F) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) :
    ∃ W : MvPowerSeries τ (valRingCp p),
      F.subst (fun x : Φ × c ↦ ϖp x.1 • seriesToCp (Z x)) =
        seriesToCp W * expSubst (κ • seriesToCp ((𝔓.couplingSum lp).subst Z)) := by
  obtain ⟨W, hW⟩ := hF
  have hZ_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  have h_subst : HasSubst fun x : Φ × c ↦ seriesToCp (Z x) := hZ_subst.map _
  have h_rescale : F.subst (fun x : Φ × c ↦ ϖp x.1 • seriesToCp (Z x)) =
      (F.rescale fun x : Φ × c ↦ ϖp x.1).subst fun x : Φ × c ↦ seriesToCp (Z x) := by
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X _) h_subst]
    simp only [Pi.smul_apply', subst_smul h_subst, subst_X h_subst]
  refine ⟨W.subst Z, ?_⟩
  rw [h_rescale, hW, subst_mul h_subst,
    subst_expSubst (by simp [PairPattern.constantCoeff_couplingSum]) h_subst,
    subst_smul h_subst, map_subst hZ_subst, map_subst hZ_subst]

/-- Integrality of substituted coefficients for `HasPairForm`. -/
lemma HasPairForm.norm_coeff_subst_le_one (hF : HasPairForm 𝔓 ϖp κ lp F) {π : valRingCp p}
    (hπ : ‖κ * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ (r : L) (e : ℕ), e ≤ p.log B →
      C π ∣ (𝔓.coupling r e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) :
    ‖coeff m (F.subst fun x : Φ × c ↦ ϖp x.1 • seriesToCp (Z x))‖ ≤ 1 := by
  classical
  set Ξ : MvPowerSeries τ (valRingCp p) := (𝔓.couplingSum lp).subst Z
  have h_zero : constantCoeff Ξ = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hZ) hZ
      PairPattern.constantCoeff_couplingSum
  have h_exp (d : τ →₀ ℕ) (hd : d.degree ≤ B) :
      ‖coeff d (expSubst (κ • seriesToCp Ξ))‖ ≤ 1 :=
    norm_coeff_expSubst_smul_le_one hπ h_zero
      (fun _ hd' ↦ PairPattern.dvd_coeff_subst_couplingSum hZ hΓ hd') hd
  obtain ⟨W, hW⟩ : ∃ W : MvPowerSeries τ (valRingCp p),
      F.subst (fun x : Φ × c ↦ ϖp x.1 • seriesToCp (Z x)) =
        seriesToCp W * expSubst (κ • seriesToCp Ξ) := hF.exists_subst_eq_mul_expSubst hZ
  rw [hW, coeff_mul]
  refine sum_mem (S := valRingCp p) fun ⟨d₁, d₂⟩ hd ↦ ?_
  have h_le : d₂ ≤ m := le_of_add_le_right (Finset.HasAntidiagonal.mem_antidiagonal.1 hd).le
  exact mul_mem (coeff d₁ W).property (h_exp d₂ ((Finsupp.degree_mono h_le).trans hm))

/-- **Frobenius-power pooling across matrix copies for `PairPattern` (R13 `auxiliary-upper-assembly.md`
§3 & R10 eqs. (7)–(8)).** Suppose a single-copy principal-line generator `u` has
`HasPairForm 𝔓 ϖp κ lp u` with `‖κ * p‖ ≤ p ^ (-1 / (p - 1))`. For any finite copy index `c`, any
level multiplier `N : ℕ`, and any chart series `H` whose rescaling `H(ϖ z)` is integral, the
common-frame product `(∏ i : c, u(z_{·, i})) ^ N * H(z)` has `HasPairForm` for the **same** pair
pattern `𝔓` (allowing `e = 0` and arbitrary integral coefficients `coef`), the same scales `ϖp`,
the same constant `κ`, and coefficients `N * lp r e j`. Works even when `p ∣ N`. -/
lemma HasPairForm.of_prod_pow_mul {u : MvPowerSeries (Φ × Unit) ℂ_[p]}
    (hu : HasPairForm 𝔓 ϖp κ lp u) (hκ : ‖κ * (p : valRingCp p)‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    (N : ℕ) {H : MvPowerSeries (Φ × c) ℂ_[p]}
    (hH : H.rescale (fun x : Φ × c ↦ ϖp x.1) ∈ seriesToCp.range) :
    HasPairForm 𝔓 ϖp κ (fun r e j ↦ (N : valRingCp p) * lp r e j)
      ((∏ i : c, u.subst fun x : Φ × Unit ↦ X (x.1, i)) ^ N * H) := by
  classical
  obtain ⟨W_u, hW_u⟩ := hu
  obtain ⟨W_H, hW_H⟩ := hH
  let embO (i : c) : Φ × Unit → MvPowerSeries (Φ × c) (valRingCp p) := fun x ↦ X (x.1, i)
  let embC (i : c) : Φ × Unit → MvPowerSeries (Φ × c) ℂ_[p] := fun x ↦ X (x.1, i)
  have h_embO_zero (i : c) (x : Φ × Unit) : constantCoeff (embO i x) = 0 := constantCoeff_X _
  have h_embO (i : c) : HasSubst (embO i) := hasSubst_of_constantCoeff_zero (h_embO_zero i)
  have h_embC (i : c) : HasSubst (embC i) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  have h_map_emb (i : c) : (fun x : Φ × Unit ↦ seriesToCp (embO i x)) = embC i :=
    funext fun x ↦ by simp [embO, embC]
  have h_copy (i : c) :
      (u.subst (embC i)).rescale (fun x : Φ × c ↦ ϖp x.1) =
        seriesToCp (W_u.subst (embO i)) *
          expSubst (κ • seriesToCp ((𝔓.couplingSum lp).subst (embO i))) := by
    have h_comm :
        (u.subst (embC i)).rescale (fun x : Φ × c ↦ ϖp x.1) =
          (u.rescale fun x : Φ × Unit ↦ ϖp x.1).subst (embC i) := by
      rw [rescale_eq_subst, rescale_eq_subst,
        subst_comp_subst_apply (h_embC i) (HasSubst.smul_X _),
        subst_comp_subst_apply (HasSubst.smul_X _) (h_embC i)]
      congr! with x
      simp [embC, subst_smul (h_embC i), subst_X (h_embC i), subst_X (HasSubst.smul_X _)]
    rw [h_comm, hW_u, subst_mul (h_embC i),
      subst_expSubst (by simp [PairPattern.constantCoeff_couplingSum]) (h_embC i),
      subst_smul (h_embC i), ← h_map_emb i, map_subst (h_embO i), map_subst (h_embO i)]
  have h_zero (i : c) : constantCoeff ((𝔓.couplingSum lp).subst (embO i)) = 0 :=
    constantCoeff_subst_eq_zero (h_embO i) (h_embO_zero i) PairPattern.constantCoeff_couplingSum
  let Ξ : MvPowerSeries (Φ × c) (valRingCp p) :=
    N • ∑ i : c, (𝔓.couplingSum lp).subst (embO i)
  have hΞ_zero : constantCoeff Ξ = 0 := by simp [Ξ, h_zero]
  have h_exp_prod :
      ∏ i : c, expSubst (κ • seriesToCp ((𝔓.couplingSum lp).subst (embO i))) =
        expSubst (κ • seriesToCp (∑ i : c, (𝔓.couplingSum lp).subst (embO i))) := by
    rw [map_sum, Finset.smul_sum, expSubst_sum fun i ↦ by simp [h_zero i]]
  have h_exp_pow :
      expSubst (κ • seriesToCp (∑ i : c, (𝔓.couplingSum lp).subst (embO i))) ^ N =
        expSubst (κ • seriesToCp Ξ) := by
    have h_sum_zero :
        constantCoeff (κ • seriesToCp (∑ i : c, (𝔓.couplingSum lp).subst (embO i))) = 0 := by
      simp [h_zero]
    dsimp only [Ξ]
    rw [map_nsmul, smul_comm κ N]
    simpa using (expSubst_sum (t := Finset.range N)
      (a := fun _ ↦ κ • seriesToCp (∑ i : c, (𝔓.couplingSum lp).subst (embO i)))
      (fun _ ↦ h_sum_zero)).symm
  have h_prod_eq :
      (((∏ i : c, u.subst (embC i)) ^ N * H).rescale fun x : Φ × c ↦ ϖp x.1) =
        seriesToCp ((∏ i : c, W_u.subst (embO i)) ^ N * W_H) *
          expSubst (κ • seriesToCp Ξ) := by
    rw [map_mul, map_pow, map_prod, ← hW_H]
    simp_rw [h_copy]
    rw [Finset.prod_mul_distrib, h_exp_prod, mul_pow, h_exp_pow, ← map_prod, ← map_pow,
      map_mul seriesToCp, mul_right_comm]
  have h_pool :
      C (p : valRingCp p) ∣ Ξ - 𝔓.couplingSum (fun r e j ↦ (N : valRingCp p) * lp r e j) := by
    have h_subst_sum (i : c) :
        (𝔓.couplingSum lp).subst (embO i) = ∑ r : L, (𝔓.labelSum lp r).subst (embO i) := by
      simp only [PairPattern.couplingSum, ← coe_substAlgHom (h_embO i), map_sum]
    have h_rewrite :
        Ξ - 𝔓.couplingSum (fun r e j ↦ (N : valRingCp p) * lp r e j) =
          ∑ r : L, ((N : MvPowerSeries (Φ × c) (valRingCp p)) *
              ∑ i : c, (𝔓.labelSum lp r).subst (embO i) -
            𝔓.labelSum (fun r e j ↦ (N : valRingCp p) * lp r e j) r) := by
      dsimp only [Ξ]
      simp_rw [h_subst_sum]
      rw [nsmul_eq_mul, Finset.sum_comm, Finset.mul_sum, PairPattern.couplingSum,
        ← Finset.sum_sub_distrib]
    rw [h_rewrite]
    refine Finset.dvd_sum fun r _ ↦ ?_
    refine C_dvd_of_hasSum
      (((hasSum_sum fun i _ ↦ PairPattern.hasSum_subst_labelSum (h_embO_zero i) r).mul_left
        (N : MvPowerSeries (Φ × c) (valRingCp p))).sub
        (PairPattern.hasSum_labelSum (𝔓 := 𝔓) (l := fun r e j ↦ (N : valRingCp p) * lp r e j)
          (c := c) r)) ?_
    rintro ⟨e, j⟩
    have h_sum_coupling :
        ∑ i : c, (𝔓.coupling (p := p) (c := Unit) r e).subst (embO i) =
          (𝔓.coupling (p := p) (c := c) r e : MvPowerSeries (Φ × c) (valRingCp p)) := by
      simp_rw [PairPattern.subst_coupling (h_embO _), embO, Finset.univ_unique,
        Finset.sum_singleton]
      rw [Finset.sum_comm]
      rfl
    have h_frob :
        C (p : valRingCp p) ∣
          (∑ i : c, (𝔓.coupling (p := p) (c := Unit) r e).subst (embO i)) ^ p ^ j -
            ∑ i : c, ((𝔓.coupling (p := p) (c := Unit) r e).subst (embO i)) ^ p ^ j :=
      dvd_sum_pow_sub_sum (by simp : C (p : valRingCp p) ∣ (p : MvPowerSeries (Φ × c) (valRingCp p)))
        Finset.univ (fun i : c ↦ (𝔓.coupling (p := p) (c := Unit) r e).subst (embO i)) j
    rw [h_sum_coupling] at h_frob
    have h_neg :
        C (p : valRingCp p) ∣
          ∑ i : c, ((𝔓.coupling (p := p) (c := Unit) r e).subst (embO i)) ^ p ^ j -
            (𝔓.coupling (p := p) (c := c) r e : MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j := by
      simpa only [neg_sub] using h_frob.neg_right
    have h_factor :
        (N : MvPowerSeries (Φ × c) (valRingCp p)) *
            (∑ i : c, lp r e j • ((𝔓.coupling (p := p) (c := Unit) r e).subst (embO i)) ^ p ^ j) -
          ((N : valRingCp p) * lp r e j) •
            (𝔓.coupling (p := p) (c := c) r e : MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j =
          C ((N : valRingCp p) * lp r e j) *
            (∑ i : c, ((𝔓.coupling (p := p) (c := Unit) r e).subst (embO i)) ^ p ^ j -
              (𝔓.coupling (p := p) (c := c) r e : MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j) := by
      simp only [smul_eq_C_mul, map_mul, map_natCast, ← Finset.mul_sum, mul_assoc, mul_sub]
    rw [h_factor]
    exact h_neg.mul_left _
  exact HasPairForm.of_dvd_sub hκ hΞ_zero h_pool h_prod_eq

omit [Fintype Φ] in
/-- **Common-modulus finite block-product assembly (R13 `auxiliary-upper-assembly.md` §3).**
Given a finite family of disjoint prime-pair blocks `b : B` partitioned by ramification class
`cls : B → L` (e.g. `L = Bool` for `e_w = 2` ramified vs `e_w = 1` unramified), where each block
`b` has its **native** local normal form `HasPairForm (𝔓 b) ϖp ((c_cls (cls b) : ℂ_[p]) * κ)
(fun _ ↦ l_cls (cls b)) (u b)` at the common native Cartier radii `ϖp` and integral class factor
`c_cls : L → valRingCp p` (`v(κ) = 1/(p-1) - 1`, `‖κ * p‖ ≤ p ^ (-1 / (p - 1))`):
the product `∏ b : B, u b` has `HasPairForm` on the pooled `L`-labeled pattern
`PairPattern.pool cls 𝔓` at the **same** native radii `ϖp` and common scale `κ`, keeping the label
count `|L|` independent of the number of blocks `|B|`. -/
lemma HasPairForm.of_finset_prod_pool {B : Type} [Fintype B] [DecidableEq Φ] [DecidableEq L]
    (cls : B → L) (𝔓 : B → PairPattern p Unit Φ) (c_cls : L → valRingCp p)
    (l_cls : L → ℕ → ℕ → valRingCp p) (u : B → MvPowerSeries (Φ × c) ℂ_[p])
    (hu : ∀ b : B,
      HasPairForm (𝔓 b) ϖp ((c_cls (cls b) : ℂ_[p]) * κ) (fun _ ↦ l_cls (cls b)) (u b))
    (hκ : ‖κ * (p : valRingCp p)‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    (hdisj : ∀ (e : ℕ) (b₁ b₂ : B), b₁ ≠ b₂ → cls b₁ = cls b₂ →
      Disjoint ((𝔓 b₁).pairs () e) ((𝔓 b₂).pairs () e)) :
    HasPairForm (PairPattern.pool cls 𝔓) ϖp κ (fun r e j ↦ c_cls r * l_cls r e j)
      (∏ b : B, u b) := by
  have hu_scaled (b : B) :
      HasPairForm (𝔓 b) ϖp κ (fun _ e j ↦ c_cls (cls b) * l_cls (cls b) e j) (u b) :=
    (hu b).of_scale_mul (c_cls (cls b)) rfl
  choose W hW using hu_scaled
  let Ξ : MvPowerSeries (Φ × c) (valRingCp p) :=
    ∑ b : B, (𝔓 b).couplingSum fun _ e j ↦ c_cls (cls b) * l_cls (cls b) e j
  have hΞ_zero : constantCoeff Ξ = 0 := by
    simp [Ξ, PairPattern.constantCoeff_couplingSum]
  have h_prod_eq :
      ((∏ b : B, u b).rescale fun x : Φ × c ↦ ϖp x.1) =
        seriesToCp (∏ b : B, W b) * expSubst (κ • seriesToCp Ξ) := by
    dsimp only [Ξ]
    rw [map_prod]
    simp_rw [hW]
    rw [Finset.prod_mul_distrib, ← map_prod, map_sum, Finset.smul_sum,
      expSubst_sum fun b ↦ by simp [PairPattern.constantCoeff_couplingSum]]
  have h_pool :
      C (p : valRingCp p) ∣
        Ξ - (PairPattern.pool cls 𝔓).couplingSum (fun r e j ↦ c_cls r * l_cls r e j) := by
    have h_part :
        Ξ = ∑ r : L, ∑ b ∈ Finset.univ.filter (cls · = r),
          (𝔓 b).labelSum (fun _ e j ↦ c_cls r * l_cls r e j) () := by
      dsimp only [Ξ]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := cls) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      have hbr : cls b = r := (Finset.mem_filter.1 hb).2
      simp only [PairPattern.couplingSum, Finset.univ_unique, Finset.sum_singleton, hbr]
    rw [h_part, PairPattern.couplingSum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun r _ ↦ ?_
    refine C_dvd_of_hasSum
      ((hasSum_sum fun b _ ↦ PairPattern.hasSum_labelSum (𝔓 := 𝔓 b)
          (l := fun _ e j ↦ c_cls r * l_cls r e j) (c := c) ()).sub
        (PairPattern.hasSum_labelSum (𝔓 := PairPattern.pool cls 𝔓)
          (l := fun r e j ↦ c_cls r * l_cls r e j) (c := c) r)) ?_
    rintro ⟨e, j⟩
    have h_frob :
        C (p : valRingCp p) ∣
          (∑ b ∈ Finset.univ.filter (cls · = r),
              ((𝔓 b).coupling (p := p) (c := c) () e :
                MvPowerSeries (Φ × c) (valRingCp p))) ^ p ^ j -
            ∑ b ∈ Finset.univ.filter (cls · = r),
              ((𝔓 b).coupling (p := p) (c := c) () e :
                MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j :=
      dvd_sum_pow_sub_sum (by simp : C (p : valRingCp p) ∣ (p : MvPowerSeries (Φ × c) (valRingCp p)))
        (Finset.univ.filter (cls · = r))
        (fun b ↦ ((𝔓 b).coupling (p := p) (c := c) () e : MvPowerSeries (Φ × c) (valRingCp p))) j
    rw [← PairPattern.coupling_pool (hdisj e)] at h_frob
    have h_neg :
        C (p : valRingCp p) ∣
          ∑ b ∈ Finset.univ.filter (cls · = r),
              ((𝔓 b).coupling (p := p) (c := c) () e :
                MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j -
            ((PairPattern.pool cls 𝔓).coupling (p := p) (c := c) r e :
              MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j := by
      simpa only [neg_sub] using h_frob.neg_right
    have h_factor :
        (∑ b ∈ Finset.univ.filter (cls · = r),
            (c_cls r * l_cls r e j) •
              ((𝔓 b).coupling (p := p) (c := c) () e :
                MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j) -
          (c_cls r * l_cls r e j) •
            ((PairPattern.pool cls 𝔓).coupling (p := p) (c := c) r e :
              MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j =
          C (c_cls r * l_cls r e j) *
            (∑ b ∈ Finset.univ.filter (cls · = r),
                ((𝔓 b).coupling (p := p) (c := c) () e :
                  MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j -
              ((PairPattern.pool cls 𝔓).coupling (p := p) (c := c) r e :
                MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j) := by
      simp only [smul_eq_C_mul, ← Finset.mul_sum, mul_sub]
    rw [h_factor]
    exact h_neg.mul_left _
  exact HasPairForm.of_dvd_sub hκ hΞ_zero h_pool h_prod_eq

omit [Fintype Φ] in
/-- **Single-block row collapse for `HasPairForm`:** collapses a multi-row pair pattern
`𝔓 : PairPattern p R Φ` with row-independent coefficients `l₀` and pairwise disjoint row patterns
into the 1-label pattern `𝔓.collapse : PairPattern p Unit Φ` modulo any `π ∣ p` satisfying
`‖κ * π‖ ≤ p ^ (-1 / (p - 1))`. -/
lemma HasPairForm.collapse {R : Type} [Fintype R] [DecidableEq Φ] {𝔓 : PairPattern p R Φ}
    {l₀ : ℕ → ℕ → valRingCp p} {π : valRingCp p} (hπ_dvd : π ∣ p)
    (hπ : ‖κ * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    (hF : HasPairForm 𝔓 ϖp κ (fun _ ↦ l₀) F)
    (hdisj : ∀ (e : ℕ) (r₁ r₂ : R), r₁ ≠ r₂ → Disjoint (𝔓.pairs r₁ e) (𝔓.pairs r₂ e)) :
    HasPairForm 𝔓.collapse ϖp κ (fun _ ↦ l₀) F := by
  obtain ⟨W, hW⟩ := hF
  refine HasPairForm.of_dvd_sub hπ PairPattern.constantCoeff_couplingSum ?_ hW
  simp only [PairPattern.couplingSum, Finset.univ_unique, Finset.sum_singleton]
  refine C_dvd_of_hasSum
    ((hasSum_sum fun r _ ↦ PairPattern.hasSum_labelSum (𝔓 := 𝔓) (l := fun _ ↦ l₀) (c := c) r).sub
      (PairPattern.hasSum_labelSum (𝔓 := 𝔓.collapse) (l := fun _ ↦ l₀) (c := c) ())) ?_
  rintro ⟨e, j⟩
  have h_frob :
      C π ∣
        (∑ r : R,
            (𝔓.coupling (p := p) (c := c) r e : MvPowerSeries (Φ × c) (valRingCp p))) ^ p ^ j -
          ∑ r : R,
            (𝔓.coupling (p := p) (c := c) r e : MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j :=
    dvd_sum_pow_sub_sum (mod_cast map_dvd C hπ_dvd) Finset.univ
      (fun r ↦ (𝔓.coupling (p := p) (c := c) r e : MvPowerSeries (Φ × c) (valRingCp p))) j
  rw [← PairPattern.coupling_collapse (hdisj e)] at h_frob
  have h_neg :
      C π ∣
        ∑ r : R,
            (𝔓.coupling (p := p) (c := c) r e : MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j -
          (𝔓.collapse.coupling (p := p) (c := c) () e :
            MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j := by
    simpa only [neg_sub] using h_frob.neg_right
  have h_factor :
      (∑ r : R,
          l₀ e j •
            (𝔓.coupling (p := p) (c := c) r e : MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j) -
        l₀ e j •
          (𝔓.collapse.coupling (p := p) (c := c) () e :
            MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j =
        C (l₀ e j) *
          (∑ r : R,
              (𝔓.coupling (p := p) (c := c) r e : MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j -
            (𝔓.collapse.coupling (p := p) (c := c) () e :
              MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j) := by
    simp only [smul_eq_C_mul, ← Finset.mul_sum, mul_sub]
  rw [h_factor]
  exact h_neg.mul_left _

/-- The pair pattern of a partner function: for label `r` and exponent `e`, the pairs
`(τ, pr r e τ)` for `τ ∈ dom r e`, with coefficient `1`. -/
noncomputable def PairPattern.ofFun (dom : L → ℕ → Finset Φ) (pr : L → ℕ → Φ → Φ) :
    PairPattern p L Φ where
  pairs r e := (dom r e).map ⟨fun τ ↦ (τ, pr r e τ), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  coef _ _ _ := 1

omit [Fintype Φ] [Fintype L] in
lemma PairPattern.coupling_ofFun (dom : L → ℕ → Finset Φ) (pr : L → ℕ → Φ → Φ) (r : L) (e : ℕ) :
    ((PairPattern.ofFun (p := p) dom pr).coupling r e : MvPowerSeries (Φ × c) (valRingCp p)) =
      ∑ x ∈ dom r e ×ˢ (Finset.univ : Finset c), X x ^ p ^ e * X (pr r e x.1, x.2) := by
  simp only [PairPattern.coupling, PairPattern.ofFun, Finset.sum_map, Finset.sum_product,
    one_smul]
  rfl

omit [Fintype Φ] [Fintype L] in
lemma PairPattern.mem_pairs_ofFun {dom : L → ℕ → Finset Φ} {pr : L → ℕ → Φ → Φ} {r : L} {e : ℕ}
    {x : Φ × Φ} :
    x ∈ (PairPattern.ofFun (p := p) dom pr).pairs r e ↔ x.1 ∈ dom r e ∧ x.2 = pr r e x.1 := by
  obtain ⟨τ, σ⟩ := x
  simp only [PairPattern.ofFun, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨ha, rfl⟩
  · rintro ⟨hτ, h⟩
    exact ⟨τ, hτ, Prod.ext rfl h.symm⟩

omit [Fintype Φ] [Fintype L] in
lemma PairPattern.sum_pairs_ofFun {M : Type*} [AddCommMonoid M] (dom : L → ℕ → Finset Φ)
    (pr : L → ℕ → Φ → Φ) (r : L) (e : ℕ) (f : Φ × Φ → M) :
    ∑ x ∈ (PairPattern.ofFun (p := p) dom pr).pairs r e, f x =
      ∑ τ ∈ dom r e, f (τ, pr r e τ) :=
  Finset.sum_map _ _ _

/-- View a partner-function `CouplingPattern` as a `PairPattern` with coefficient `1`. -/
noncomputable def CouplingPattern.toPair (𝔔 : CouplingPattern L Φ) : PairPattern p L Φ :=
  PairPattern.ofFun 𝔔.dom 𝔔.pr

omit [Fintype Φ] [Fintype L] in
lemma CouplingPattern.coupling_toPair (𝔔 : CouplingPattern L Φ) (r : L) (e : ℕ) :
    ((𝔔.toPair (p := p)).coupling r e : MvPowerSeries (Φ × c) (valRingCp p)) = 𝔔.coupling r e := by
  rw [CouplingPattern.toPair, PairPattern.coupling_ofFun, CouplingPattern.coupling]

omit [Fintype Φ] in
lemma CouplingPattern.couplingSum_toPair (𝔔 : CouplingPattern L Φ)
    (l : L → ℕ → ℕ → valRingCp p) :
    ((𝔔.toPair (p := p)).couplingSum l : MvPowerSeries (Φ × c) (valRingCp p)) =
      𝔔.couplingSum l := by
  simp only [PairPattern.couplingSum, PairPattern.labelSum, CouplingPattern.couplingSum,
    CouplingPattern.labelSum, CouplingPattern.coupling_toPair]

omit [Fintype Φ] in
/-- `HasPatternForm` is the `CouplingPattern.toPair` specialization of `HasPairForm`. -/
theorem hasPairForm_toPair_iff {𝔔 : CouplingPattern L Φ} {ϖ : Φ → ℂ_[p]} {κ : ℂ_[p]}
    {l : L → ℕ → ℕ → valRingCp p} {F : MvPowerSeries (Φ × c) ℂ_[p]} :
    HasPairForm (𝔔.toPair (p := p)) ϖ κ l F ↔ HasPatternForm 𝔔 ϖ κ l F := by
  simp only [HasPairForm, HasPatternForm, CouplingPattern.couplingSum_toPair]

omit [Fintype Φ] in
/-- Multiplying a series with `HasPatternForm` by an integral chart series preserves
`HasPatternForm` (`erh-11` Theorem T). -/
lemma HasPatternForm.mul_of_mem_range {𝔔 : CouplingPattern L Φ}
    (hF : HasPatternForm 𝔔 ϖp κ lp F) {H : MvPowerSeries (Φ × c) ℂ_[p]}
    (hH : H.rescale (fun x : Φ × c ↦ ϖp x.1) ∈ seriesToCp.range) :
    HasPatternForm 𝔔 ϖp κ lp (F * H) :=
  hasPairForm_toPair_iff.1 ((hasPairForm_toPair_iff.2 hF).mul_of_mem_range hH)

omit [Fintype Φ] in
/-- Raising a series with `HasPatternForm` to the `N`-th power multiplies all coupling coefficients
by `N` (`erh-11` Theorem T). -/
lemma HasPatternForm.pow {𝔔 : CouplingPattern L Φ} (hF : HasPatternForm 𝔔 ϖp κ lp F) (N : ℕ) :
    HasPatternForm 𝔔 ϖp κ (fun r e j ↦ (N : valRingCp p) * lp r e j) (F ^ N) :=
  hasPairForm_toPair_iff.1 ((hasPairForm_toPair_iff.2 hF).pow N)

omit [Fintype Φ] in
/-- Multiplying two series with `HasPatternForm` on the same pattern, scales, and constant adds
their coupling coefficients (`erh-11` Theorem T). -/
lemma HasPatternForm.mul {𝔔 : CouplingPattern L Φ} {l₁ l₂ : L → ℕ → ℕ → valRingCp p}
    {F₁ F₂ : MvPowerSeries (Φ × c) ℂ_[p]}
    (h₁ : HasPatternForm 𝔔 ϖp κ l₁ F₁) (h₂ : HasPatternForm 𝔔 ϖp κ l₂ F₂) :
    HasPatternForm 𝔔 ϖp κ (fun r e j ↦ l₁ r e j + l₂ r e j) (F₁ * F₂) :=
  hasPairForm_toPair_iff.1 ((hasPairForm_toPair_iff.2 h₁).mul (hasPairForm_toPair_iff.2 h₂))

/-- **Frobenius-power pooling across matrix copies (R10, `translated-pattern-transfer.md`
eqs. (7)–(8)).** Specialization of `HasPairForm.of_prod_pow_mul` via `CouplingPattern.toPair`. -/
lemma HasPatternForm.of_prod_pow_mul {𝔔 : CouplingPattern L Φ} {u : MvPowerSeries (Φ × Unit) ℂ_[p]}
    (hu : HasPatternForm 𝔔 ϖp κ lp u) (hκ : ‖κ * (p : valRingCp p)‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    (N : ℕ) {H : MvPowerSeries (Φ × c) ℂ_[p]}
    (hH : H.rescale (fun x : Φ × c ↦ ϖp x.1) ∈ seriesToCp.range) :
    HasPatternForm 𝔔 ϖp κ (fun r e j ↦ (N : valRingCp p) * lp r e j)
      ((∏ i : c, u.subst fun x : Φ × Unit ↦ X (x.1, i)) ^ N * H) :=
  hasPairForm_toPair_iff.1 ((hasPairForm_toPair_iff.2 hu).of_prod_pow_mul hκ N hH)

end PairForm

/-- The coupling after a substitution: `Γ_e(Z) = ∑ Z_(τ,i) ^ p ^ e * Z_(pr e τ, i)`. -/
lemma subst_coupling {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : HasSubst Z)
    (e : ℕ) : (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z =
      ∑ x : Φ × c, Z x ^ p ^ e * Z (pr e x.1, x.2) := by
  simp only [coupling, ← coe_substAlgHom hZ, map_sum, map_mul, map_pow, substAlgHom_X]

/-- The coupling `Γ_e` is homogeneous of degree `p ^ e + 1`. -/
lemma rescale_coupling (α : valRingCp p) (e : ℕ) :
    rescale (fun _ : Φ × c ↦ α) (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)) =
      α ^ (p ^ e + 1) • coupling pr e := by
  rw [rescale_eq_subst, subst_coupling (HasSubst.smul_X _), coupling, Finset.smul_sum]
  simp only [Pi.smul_apply', smul_pow, smul_mul_smul_comm, pow_succ]

/-- The coupling `Γ_e` has order at least `p ^ e + 1`. -/
lemma le_order_coupling (e : ℕ) :
    ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).order := by
  refine le_order fun d hd ↦ ?_
  rw [coupling, map_sum]
  refine Finset.sum_eq_zero fun x _ ↦ coeff_of_lt_order (hd.trans_le ?_)
  grw [← le_order_mul, ← le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_X x),
    ← one_le_order_iff_constCoeff_eq_zero.2 (constantCoeff_X _), Nat.cast_succ]

/-- The sum `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j` that defines `couplingSum S pr l` converges, as the
orders of its terms tend to infinity. -/
lemma hasSum_couplingSum :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • coupling pr x.1 ^ p ^ x.2)
      (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) :=
  (summable_smul_pow_pow (Fact.out : p.Prime).one_lt le_order_coupling S l).hasSum

/-- The exponent of the one-label pattern `CouplingPattern.ofPartner S pr` is `New.couplingSum`. -/
lemma CouplingPattern.couplingSum_ofPartner (S : Set ℕ) (pr : ℕ → Φ → Φ)
    (l : ℕ → ℕ → valRingCp p) :
    ((CouplingPattern.ofPartner S pr).couplingSum (fun _ : Unit ↦ l) :
      MvPowerSeries (Φ × c) (valRingCp p)) = New.couplingSum S pr l := by
  classical
  have hp : p.Prime := Fact.out
  let g : S × ℕ → ℕ × ℕ := fun x ↦ ((x.1 : ℕ), x.2)
  have hg : Function.Injective g := fun x y h ↦ by
    obtain ⟨⟨a, ha⟩, b⟩ := x
    obtain ⟨⟨a', ha'⟩, b'⟩ := y
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have h_out (x : ℕ × ℕ) (hx : x ∉ Set.range g) :
      l x.1 x.2 • ((CouplingPattern.ofPartner S pr).coupling () x.1 :
        MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ x.2 = 0 := by
    have he : x.1 ∉ S := fun he ↦ hx ⟨(⟨x.1, he⟩, x.2), rfl⟩
    rw [CouplingPattern.coupling_ofPartner, ite_eq_right he, zero_pow (pow_ne_zero _ hp.ne_zero),
      smul_zero]
  have h := (hg.hasSum_iff h_out).2
    (CouplingPattern.hasSum_labelSum (𝔓 := CouplingPattern.ofPartner S pr) (l := fun _ : Unit ↦ l)
      (c := c) ())
  have h' : HasSum (fun x : S × ℕ ↦ l x.1 x.2 • New.coupling (c := c) pr x.1 ^ p ^ x.2)
      ((CouplingPattern.ofPartner S pr).labelSum (fun _ : Unit ↦ l) ()) := by
    refine h.congr_fun fun x ↦ ?_
    simp [g, CouplingPattern.coupling_ofPartner, x.1.2]
  simpa [CouplingPattern.couplingSum] using h'.unique hasSum_couplingSum

/-- **The one-label normal form is a pattern normal form.** For `CouplingPattern.ofPartner S pr`,
constant scale `ϖ` and `κ = ϖ ^ (p + 1) / p`, `HasPatternForm` is equivalent to `HasNormalForm`. -/
theorem hasPatternForm_ofPartner_iff :
    HasPatternForm (CouplingPattern.ofPartner S pr) (fun _ : Φ ↦ ϖ) (ϖ ^ (p + 1) / p)
      (fun _ : Unit ↦ l) F ↔ HasNormalForm S pr ϖ l F := by
  simp only [HasPatternForm, HasNormalForm, CouplingPattern.couplingSum_ofPartner]

open Classical in
/-- **Uniform-to-source-labelled pattern form:** any uniform `HasNormalForm S pr ϖ l F` yields
source-labelled `HasPatternForm (CouplingPattern.ofSourceExits (fun _ ↦ S) pr) (fun _ ↦ ϖ) (ϖ ^ (p + 1) / p) (fun _ ↦ l) F`
via Frobenius splitting `Γ_e ^ p ^ j ≡ ∑_τ Γ_{τ, e} ^ p ^ j (mod p)`, whenever
`‖(ϖ ^ (p + 1) / p) * p‖ ≤ p ^ (-1 / (p - 1))`. -/
theorem HasNormalForm.to_ofSourceExits (hF : HasNormalForm S pr ϖ l F)
    (hκp : ‖(ϖ ^ (p + 1) / p) * (p : valRingCp p)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ)) :
    HasPatternForm (CouplingPattern.ofSourceExits (fun _ ↦ S) pr) (fun _ : Φ ↦ ϖ)
      (ϖ ^ (p + 1) / p) (fun _ : Φ ↦ l) F := by
  obtain ⟨W, hF_eq⟩ := hF
  have hΞ_zero : constantCoeff (couplingSum (p := p) (c := c) S pr l) = 0 := by
    rw [← CouplingPattern.couplingSum_ofPartner]
    exact CouplingPattern.constantCoeff_couplingSum
  have h_dvd :
      C (p : valRingCp p) ∣
        (couplingSum (p := p) (c := c) S pr l : MvPowerSeries (Φ × c) (valRingCp p)) -
          (CouplingPattern.ofSourceExits (fun _ ↦ S) pr).couplingSum (fun _ : Φ ↦ l) := by
    rw [← CouplingPattern.couplingSum_ofPartner]
    have h_lhs :
        ((CouplingPattern.ofPartner S pr).couplingSum (fun _ : Unit ↦ l) :
          MvPowerSeries (Φ × c) (valRingCp p)) =
          (CouplingPattern.ofPartner S pr).labelSum (fun _ : Unit ↦ l) () := by
      simp [CouplingPattern.couplingSum]
    rw [h_lhs, CouplingPattern.couplingSum]
    refine C_dvd_of_hasSum
      ((CouplingPattern.hasSum_labelSum (𝔓 := CouplingPattern.ofPartner S pr)
          (l := fun _ : Unit ↦ l) (c := c) ()).sub
        (hasSum_sum fun τ _ ↦ CouplingPattern.hasSum_labelSum
          (𝔓 := CouplingPattern.ofSourceExits (fun _ ↦ S) pr) (l := fun _ : Φ ↦ l) (c := c) τ)) ?_
    rintro ⟨e, j⟩
    have h_coup_eq :
        ((CouplingPattern.ofPartner S pr).coupling () e : MvPowerSeries (Φ × c) (valRingCp p)) =
          ∑ τ : Φ, (CouplingPattern.ofSourceExits (fun _ ↦ S) pr).coupling τ e := by
      by_cases he : e ∈ S
      · simp [CouplingPattern.coupling, CouplingPattern.ofPartner, CouplingPattern.ofSourceExits,
          he, Fintype.sum_prod_type]
      · simp [CouplingPattern.coupling, CouplingPattern.ofPartner, CouplingPattern.ofSourceExits, he]
    have h_frob :
        C (p : valRingCp p) ∣
          (∑ τ : Φ, ((CouplingPattern.ofSourceExits (fun _ ↦ S) pr).coupling τ e :
              MvPowerSeries (Φ × c) (valRingCp p))) ^ p ^ j -
            ∑ τ : Φ, ((CouplingPattern.ofSourceExits (fun _ ↦ S) pr).coupling τ e :
              MvPowerSeries (Φ × c) (valRingCp p)) ^ p ^ j :=
      dvd_sum_pow_sub_sum (by simp : C (p : valRingCp p) ∣ (p : MvPowerSeries (Φ × c) (valRingCp p)))
        Finset.univ (fun τ : Φ ↦
          ((CouplingPattern.ofSourceExits (fun _ ↦ S) pr).coupling τ e :
            MvPowerSeries (Φ × c) (valRingCp p))) j
    rw [h_coup_eq, ← Finset.smul_sum, ← smul_sub, smul_eq_C_mul]
    exact h_frob.mul_left _
  exact HasPatternForm.of_dvd_sub hκp hΞ_zero h_dvd hF_eq

/-- The series `couplingSum S pr l = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j` has no constant term. -/
lemma constantCoeff_couplingSum :
    constantCoeff (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) = 0 := by
  rw [← CouplingPattern.couplingSum_ofPartner]
  exact CouplingPattern.constantCoeff_couplingSum

/-- A substitution of series `Z_x` without constant term into
`couplingSum S pr l = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, where `λ_{e j} = l e j` and
`Γ_e = coupling pr e`, may be carried out term by term. -/
lemma hasSum_subst_couplingSum {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)}
    (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (coupling (p := p) pr x.1).subst Z ^ p ^ x.2)
      ((couplingSum S pr l).subst Z) := by
  have h_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  simpa only [Function.comp_def, coe_substAlgHom, subst_smul h_subst, subst_pow h_subst] using
    (hasSum_couplingSum (S := S) (pr := pr) (l := l)).map (substAlgHom h_subst)
      (by simpa only [coe_substAlgHom] using continuous_subst_of_constantCoeff_eq_zero hZ)

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. As `Γ_e` is
homogeneous of degree `p ^ e + 1`, the series `Ξ(α z)` is the same sum with `λ_{e j}` multiplied by
`α ^ ((p ^ e + 1) p ^ j)`. -/
lemma rescale_couplingSum (α : valRingCp p) :
    rescale (fun _ : Φ × c ↦ α) (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) =
      couplingSum S pr fun e j : ℕ ↦ α ^ ((p ^ e + 1) * p ^ j) * l e j := by
  let Z : Φ × c → MvPowerSeries (Φ × c) (valRingCp p) := (fun _ : Φ × c ↦ α) • X
  have h_term (x : S × ℕ) : l x.1 x.2 • (coupling (p := p) pr x.1).subst Z ^ p ^ x.2 =
      (α ^ ((p ^ (x.1 : ℕ) + 1) * p ^ x.2) * l x.1 x.2) • coupling pr x.1 ^ p ^ x.2 := by
    rw [← rescale_eq_subst, rescale_coupling, smul_pow, smul_smul, ← pow_mul, mul_comm (l _ _)]
  rw [rescale_eq_subst]
  refine (hasSum_subst_couplingSum (Z := Z) fun x ↦ by simp [Z]).unique ?_
  simpa only [h_term] using hasSum_couplingSum (l := fun e j ↦ α ^ ((p ^ e + 1) * p ^ j) * l e j)

/-- To prove that `F` has the normal form `F(ϖ z) = W exp (c_ϖ Ξ₀)`, where `W` is integral,
`c_ϖ = ϖ ^ (p + 1) / p` and `Ξ₀ = couplingSum S pr l`, it is enough to know the exponent modulo a
`π` with `‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`: it suffices that `F(ϖ z) = W exp (c_ϖ Ξ)` with `W`, `Ξ`
integral, `Ξ(0) = 0` and `Ξ ≡ Ξ₀` modulo `π`. -/
lemma HasNormalForm.of_dvd_sub {π : valRingCp p}
    (hπ : ‖ϖ ^ (p + 1) / p * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {W Ξ : MvPowerSeries (Φ × c) (valRingCp p)} (hΞ : constantCoeff Ξ = 0)
    (h_dvd : C π ∣ Ξ - couplingSum S pr l)
    (hF : F.rescale (fun _ : Φ × c ↦ ϖ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp Ξ)) :
    HasNormalForm S pr ϖ l F :=
  hasPatternForm_ofPartner_iff.1 <|
    HasPatternForm.of_dvd_sub hπ hΞ
      (by simpa only [CouplingPattern.couplingSum_ofPartner] using h_dvd) hF

/-- Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W`
integral. If the series `Z_x` are integral without constant term, then `F(ϖ Z)` is an integral
series times `exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e(Z) ^ p ^ j)`. -/
lemma HasNormalForm.exists_subst_eq_mul_expSubst (hF : HasNormalForm S pr ϖ l F) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) :
    ∃ W : MvPowerSeries τ (valRingCp p),
      F.subst (fun x : Φ × c ↦ ϖ • seriesToCp (Z x)) =
        seriesToCp W *
          expSubst ((ϖ ^ (p + 1) / p) • seriesToCp ((couplingSum S pr l).subst Z)) := by
  simpa only [CouplingPattern.couplingSum_ofPartner] using
    (hasPatternForm_ofPartner_iff.2 hF).exists_subst_eq_mul_expSubst hZ

/-- Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W`
integral. Then, for integral `α`, the series `F(α z)` has the normal form with the same `ϖ` and with
`λ_{e j}` multiplied by `α ^ ((p ^ e + 1) p ^ j)`. -/
lemma HasNormalForm.rescale (hF : HasNormalForm S pr ϖ l F) (α : valRingCp p) :
    HasNormalForm S pr ϖ (fun e j : ℕ ↦ α ^ ((p ^ e + 1) * p ^ j) * l e j)
      (F.rescale fun _ : Φ × c ↦ (α : ℂ_[p])) := by
  let Z : Φ × c → MvPowerSeries (Φ × c) (valRingCp p) := (fun _ : Φ × c ↦ α) • X
  have h_subst : (F.rescale fun _ ↦ (α : ℂ_[p])).rescale (fun _ ↦ ϖ) =
      F.subst fun x : Φ × c ↦ ϖ • seriesToCp (Z x) := by
    rw [rescale_rescale, rescale_eq_subst]
    congr! with x
    simp [Z, smul_smul, mul_comm]
  unfold HasNormalForm
  rw [h_subst, ← rescale_couplingSum, rescale_eq_subst _ (couplingSum S pr l)]
  exact hF.exists_subst_eq_mul_expSubst fun x ↦ by simp [Z]

/-- Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W`
integral. The existence of such a form depends only on the valuation of `ϖ`: if `ϖ ≠ 0` and
`‖ϖ'‖ = ‖ϖ‖`, then `F` has it for `ϖ'`, with other numbers `λ'_{e j} = l' e j` in place of the
`λ_{e j}`. -/
lemma HasNormalForm.exists_of_norm_eq (hF : HasNormalForm S pr ϖ l F) (hϖ : ϖ ≠ 0) {ϖ' : ℂ_[p]}
    (h_norm : ‖ϖ'‖ = ‖ϖ‖) : ∃ l' : ℕ → ℕ → valRingCp p, HasNormalForm S pr ϖ' l' F := by
  -- Scale by the unit `ϖ' / ϖ`, and move the unit `c_ϖ / c_ϖ'` into the numbers `λ_{e j}`.
  have hϖ' : ϖ' ≠ 0 := by rwa [← norm_ne_zero_iff, h_norm, norm_ne_zero_iff]
  let α : valRingCp p := ⟨ϖ' / ϖ, (norm_div ϖ' ϖ).trans_le (by simp [h_norm, hϖ])⟩
  let β : valRingCp p := ⟨ϖ / ϖ', (norm_div ϖ ϖ').trans_le (by simp [h_norm, hϖ])⟩
  let l₁ (e j : ℕ) : valRingCp p := α ^ ((p ^ e + 1) * p ^ j) * l e j
  have h_sum : (couplingSum S pr fun e j ↦ β ^ (p + 1) * l₁ e j :
      MvPowerSeries (Φ × c) (valRingCp p)) = β ^ (p + 1) • couplingSum S pr l₁ :=
    hasSum_couplingSum.unique <| by
      simpa only [mul_smul, smul_eq_C_mul] using hasSum_couplingSum.mul_left (C (β ^ (p + 1)))
  have h_scale : (fun _ : Φ × c ↦ ϖ') = (fun _ ↦ (α : ℂ_[p])) * fun _ ↦ ϖ :=
    funext fun _ ↦ (div_mul_cancel₀ ϖ' hϖ).symm
  have h_const : ϖ' ^ (p + 1) / p * (β ^ (p + 1) : valRingCp p) = ϖ ^ (p + 1) / p := by
    simp [β, div_mul_eq_mul_div, ← mul_pow, mul_div_cancel₀ ϖ hϖ']
  obtain ⟨W, hW⟩ : HasNormalForm S pr ϖ l₁ (F.rescale fun _ ↦ (α : ℂ_[p])) := hF.rescale α
  refine ⟨fun e j ↦ β ^ (p + 1) * l₁ e j, W, ?_⟩
  rw [h_sum, seriesToCp_smul, smul_smul, h_const, ← hW, rescale_rescale, h_scale]

/-- Let `Γ_e = coupling pr e` be the coupling `∑ z_(τ,i) ^ p ^ e * z_(pr e τ, i)`, homogeneous of
degree `p ^ e + 1`. A substitution of series `Z_x` without constant term does not lower orders, so
`Γ_e(Z) ^ p ^ j` has order at least `p ^ e + 1`. -/
lemma le_order_subst_coupling_pow {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)}
    (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) (e j : ℕ) :
    ((p ^ e + 1 : ℕ) : ℕ∞) ≤ ((coupling (p := p) pr e).subst Z ^ p ^ j).order := by
  calc ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (coupling (p := p) (c := c) pr e).order := le_order_coupling e
    _ ≤ ((coupling (p := p) pr e).subst Z).order := by
      grw [← le_order_subst (hasSubst_of_constantCoeff_zero hZ),
        ← le_iInf fun x ↦ one_le_order_iff_constCoeff_eq_zero.2 (hZ x), one_mul]
    _ ≤ ((coupling (p := p) pr e).subst Z ^ p ^ j).order := by
      grw [← le_order_pow, ← Nat.one_le_pow j p (Fact.out : p.Prime).pos, one_nsmul]

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If the series
`Z_x` have no constant term and `π` divides `Γ_e(Z)` for all `e ∈ S` with `e ≤ log_p B`, then `π`
divides the coefficients of `Ξ(Z)` in degrees at most `B`. -/
lemma dvd_coeff_subst_couplingSum {π : valRingCp p} {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ e ∈ S, e ≤ p.log B →
      C π ∣ (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {d : τ →₀ ℕ} (hd : d.degree ≤ B) : π ∣ coeff d ((couplingSum S pr l).subst Z) := by
  rw [← CouplingPattern.couplingSum_ofPartner]
  refine CouplingPattern.dvd_coeff_subst_couplingSum hZ (fun _ e he_le ↦ ?_) hd
  rw [CouplingPattern.coupling_ofPartner]
  split_ifs with he
  · exact hΓ e he he_le
  · rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero hZ), map_zero]
    exact dvd_zero _

/-- Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)`. Let
`‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`, and let the series `Z_x` be integral without constant term, with `π`
dividing `Γ_e(Z)` for all `e ∈ S` with `e ≤ log_p B`. Then the coefficients of `F(ϖ Z)` in degrees
at most `B` have norm at most `1`. -/
lemma HasNormalForm.norm_coeff_subst_le_one (hF : HasNormalForm S pr ϖ l F) {π : valRingCp p}
    (hπ : ‖ϖ ^ (p + 1) / p * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ e ∈ S, e ≤ p.log B →
      C π ∣ (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) :
    ‖coeff m (F.subst fun x : Φ × c ↦ ϖ • seriesToCp (Z x))‖ ≤ 1 := by
  refine (hasPatternForm_ofPartner_iff.2 hF).norm_coeff_subst_le_one hπ hZ (fun _ e he_le ↦ ?_) hm
  rw [CouplingPattern.coupling_ofPartner]
  split_ifs with he
  · exact hΓ e he he_le
  · rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero hZ), map_zero]
    exact dvd_zero _

variable [DecidableEq Φ] [DecidableEq c]

open Classical in
/-- The sum of the powers `z_x ^ p ^ e` over the `x = (τ, i)` whose partner `(pr e τ, i)` in the
coupling `Γ_e` is `y`. -/
noncomputable def partnerPowerSum (pr : ℕ → Φ → Φ) (e : ℕ) (y : Φ × c) :
    MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑ x : Φ × c with (pr e x.1, x.2) = y, X x ^ p ^ e

/-- The derivatives of a `p ^ e`-th power vanish modulo `p`, for `e > 0`. -/
lemma dvd_pderiv_pow_pow {σ : Type} (G : MvPowerSeries σ (valRingCp p)) {e : ℕ} (he : e ≠ 0)
    (y : σ) : C (p : valRingCp p) ∣ pderiv y (G ^ p ^ e) := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_pow, map_natCast]
  exact (dvd_pow_self _ he).mul_right _

/-- For `e > 0`, only the linear factors of the coupling
`Γ_e = coupling pr e = ∑_{(τ, i)} z_(τ,i) ^ p ^ e * z_(pr e τ, i)` have a derivative modulo `p`:
`∂Γ_e / ∂z_y` is congruent to `partnerPowerSum pr e y`, the sum of the `z_x ^ p ^ e` over the
`x = (τ, i)` whose partner `(pr e τ, i)` is `y`. -/
lemma dvd_pderiv_coupling_sub {e : ℕ} (he : e ≠ 0) (y : Φ × c) :
    C (p : valRingCp p) ∣ pderiv y (coupling pr e) - partnerPowerSum pr e y := by
  classical
  rw [coupling, map_sum, partnerPowerSum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ ↦ ?_
  have h_linear : X x ^ p ^ e * pderiv y (X (pr e x.1, x.2)) =
      if (pr e x.1, x.2) = y then X (R := valRingCp p) x ^ p ^ e else 0 := by
        simp [pderiv_X, Pi.single_apply]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_linear, add_sub_cancel_left]
  exact (dvd_pderiv_pow_pow (X x) he y).mul_left _

/-- If `y` is the partner of `x` for `e`, then `z_x ^ p ^ e` has coefficient `1` in
`partnerPowerSum pr e y`. -/
lemma coeff_partnerPowerSum_self (e : ℕ) (x : Φ × c) :
    coeff (.single x (p ^ e)) (partnerPowerSum (p := p) pr e (pr e x.1, x.2)) = 1 := by
  classical
  simp [partnerPowerSum, coeff_X_pow,
    Finsupp.single_left_inj (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]

/-- The only monomials of `partnerPowerSum pr e y` are the `z_x ^ p ^ e` with `y` the partner of
`x` for `e`. -/
lemma exists_single_of_coeff_partnerPowerSum_ne_zero {e : ℕ} {y : Φ × c} {d : Φ × c →₀ ℕ}
    (h_ne : coeff d (partnerPowerSum (p := p) pr e y) ≠ 0) :
    ∃ x : Φ × c, (pr e x.1, x.2) = y ∧ d = .single x (p ^ e) := by
  classical
  rw [partnerPowerSum, map_sum] at h_ne
  obtain ⟨x, hx, h_coeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_ne
  exact ⟨x, (Finset.mem_filter.1 hx).2, by simpa [coeff_X_pow] using h_coeff⟩

/-- The series `partnerPowerSum pr e y` has order at least `p ^ e`. -/
lemma le_order_partnerPowerSum (e : ℕ) (y : Φ × c) :
    ((p ^ e : ℕ) : ℕ∞) ≤ (partnerPowerSum (p := p) pr e y).order := by
  refine le_order fun d hd ↦ by_contra fun h_ne ↦ ?_
  obtain ⟨x, -, rfl⟩ := exists_single_of_coeff_partnerPowerSum_ne_zero h_ne
  simp at hd

/-- The sum `∑_{e ∈ S} λ_{e 0} * partnerPowerSum pr e y`, where `λ_{e 0} = l e 0` and
`partnerPowerSum pr e y` is the sum of the `z_x ^ p ^ e` over the `x = (τ, i)` with partner
`(pr e τ, i) = y`, converges, as the term `e` has order at least `p ^ e`. -/
lemma summable_smul_partnerPowerSum (y : Φ × c) :
    Summable fun e : S ↦ l e 0 • partnerPowerSum (p := p) pr e y := by
  refine summable_of_finite_order_le fun n ↦ ?_
  refine ((Set.finite_Iic n).preimage Subtype.val_injective.injOn).subset fun e he ↦ ?_
  have h_le : ((p ^ (e : ℕ) : ℕ) : ℕ∞) ≤ n :=
    ((le_order_partnerPowerSum e y).trans le_order_smul).trans he
  exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le.trans (Nat.cast_le.1 h_le)

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo `p` only the linear factors in the terms `j = 0` count in the derivatives:
`∂Ξ / ∂z_y ≡ ∑_{e ∈ S} λ_{e 0} * partnerPowerSum pr e y`. -/
lemma dvd_pderiv_couplingSum_sub (hS : 0 ∉ S) (y : Φ × c) :
    C (p : valRingCp p) ∣
      pderiv y (couplingSum S pr l) - ∑' e : S, l e 0 • partnerPowerSum pr e y := by
  have h_deriv :
      HasSum (fun x : S × ℕ ↦ pderiv y (l x.1 x.2 • coupling pr x.1 ^ p ^ x.2))
        (pderiv y (couplingSum S pr l)) :=
    hasSum_couplingSum.map (pderiv y).toLinearMap (continuous_pderiv y)
  -- The second sum, written over the pairs `(e, j)` with zero terms for `j > 0`.
  have h_main : HasSum (fun x : S × ℕ ↦ if x.2 = 0 then l x.1 0 • partnerPowerSum pr x.1 y else 0)
      (∑' e : S, l e 0 • partnerPowerSum (p := p) pr e y) := by
    refine ((Prod.mk_left_injective 0).hasSum_iff fun x hx ↦ ite_eq_right fun hj : x.2 = 0 ↦
      hx ⟨x.1, Prod.ext rfl hj.symm⟩).1 ?_
    simpa [Function.comp_def] using (summable_smul_partnerPowerSum y).hasSum
  refine C_dvd_of_hasSum (h_deriv.sub h_main) ?_
  rintro ⟨⟨e, he⟩, _ | j⟩
  · simpa [← smul_sub, smul_eq_C_mul, ← mul_sub] using
      (dvd_pderiv_coupling_sub (ne_of_mem_of_not_mem he hS) y).mul_left (C (l e 0))
  · rw [ite_eq_right j.succ_ne_zero, sub_zero, Derivation.map_smul, smul_eq_C_mul]
    exact (dvd_pderiv_pow_pow _ j.succ_ne_zero y).mul_left _

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo the maximal ideal of `valRingCp p` the coefficients of `∂Ξ / ∂z_y` are those of
`∑_{e ∈ S} λ_{e 0} * partnerPowerSum pr e y`. -/
lemma residue_coeff_pderiv_couplingSum_eq (hS : 0 ∉ S) (y : Φ × c) (d : Φ × c →₀ ℕ) :
    residue (valRingCp p) (coeff d (pderiv y (couplingSum S pr l))) =
      residue (valRingCp p) (∑' e : S, l e 0 * coeff d (partnerPowerSum pr e y)) := by
  have h_sum : ∑' e : S, l e 0 * coeff d (partnerPowerSum pr e y) =
      coeff d (∑' e : S, l e 0 • partnerPowerSum pr e y) :=
    (hasSum_iff_hasSum_coeff.1 (summable_smul_partnerPowerSum y).hasSum d).tsum_eq
  obtain ⟨a, ha⟩ : (p : valRingCp p) ∣ coeff d (pderiv y (couplingSum S pr l)) -
      ∑' e : S, l e 0 * coeff d (partnerPowerSum pr e y) := by
    simpa only [h_sum, ← map_sub] using
      C_dvd_iff_forall_dvd_coeff.1 (dvd_pderiv_couplingSum_sub hS y) d
  rw [sub_eq_iff_eq_add'] at ha
  simp only [ha, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. Let `0 ∉ S` and
`e ∈ S`, and let `y = (pr e τ, i)` be the partner of `x = (τ, i)` for `e`. Modulo the maximal ideal
of `valRingCp p`, the coefficient of the one monomial `z_x ^ p ^ e` in `∂Ξ / ∂z_y` is `λ_{e 0}`. -/
lemma residue_coeff_pderiv_couplingSum (hS : 0 ∉ S) {e : ℕ} (he : e ∈ S) (x : Φ × c) :
    residue (valRingCp p)
        (coeff (.single x (p ^ e)) (pderiv (pr e x.1, x.2) (couplingSum S pr l))) =
      residue (valRingCp p) (l e 0) := by
  have h_zero (e' : S) (h_ne : e' ≠ ⟨e, he⟩) :
      coeff (.single x (p ^ e)) (partnerPowerSum (p := p) pr e' (pr e x.1, x.2)) = 0 := by
    by_contra h_ne_zero
    obtain ⟨x', -, h_eq⟩ := exists_single_of_coeff_partnerPowerSum_ne_zero h_ne_zero
    have h_pow : p ^ (e' : ℕ) = p ^ e := by
      rw [← Finsupp.degree_single x (p ^ e), h_eq, Finsupp.degree_single]
    exact h_ne (Subtype.ext (Nat.pow_right_injective (Fact.out : p.Prime).two_le h_pow))
  rw [residue_coeff_pderiv_couplingSum_eq hS, tsum_eq_single ⟨e, he⟩ fun e' h_ne ↦ by
    simp [h_zero e' h_ne], coeff_partnerPowerSum_self, mul_one]

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo the maximal ideal of `𝒪 = valRingCp p` the series `∂Ξ / ∂z_y` has only monomials
`z_x ^ p ^ e` with `e ∈ S` and `y = (pr e τ, i)` the partner of `x = (τ, i)` for `e`. -/
lemma exists_eq_single_of_residue_coeff_pderiv_ne_zero (hS : 0 ∉ S) {y : Φ × c} {d : Φ × c →₀ ℕ}
    (h_ne : residue (valRingCp p) (coeff d (pderiv y (couplingSum S pr l))) ≠ 0) :
    ∃ e ∈ S, ∃ x : Φ × c, (pr e x.1, x.2) = y ∧ d = .single x (p ^ e) := by
  by_contra h_none
  have h_zero (e : S) : coeff d (partnerPowerSum (p := p) pr e y) = 0 :=
    by_contra fun he ↦ h_none ⟨e, e.property, exists_single_of_coeff_partnerPowerSum_ne_zero he⟩
  simp [residue_coeff_pderiv_couplingSum_eq hS, h_zero] at h_ne

end New
