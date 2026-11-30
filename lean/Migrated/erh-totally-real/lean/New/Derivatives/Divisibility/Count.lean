import New.Derivatives.Divisibility.NullFrames
import New.Derivatives.FormalGroup.ThetaProducts

/-!
# Divisibility of the jets of a series with the normal form along products of minors

* `New.norm_jet_le_of_isHomogeneous`: Legendre's bound for the jet of an integral series along a
  homogeneous integral polynomial.
* `New.minorProd`, `New.predictedDivisibilityOnWeight`, `New.predictedDivisibilityOn`: products of
  minors, and the divisibility predicted by their shape for arbitrary per-place exponent weights or
  exit sets.
* `New.Parameters.norm_jet_minorProd_le_of_hasNormalForm`: the count. The jet of a series with the
  normal form along a product of minors has the predicted divisibility, up to an error term.
* `New.Parameters.norm_jet_minorProd_le_of_charges`: the count with charges. The columns of height
  one at a set of marked places are removed from the prediction, and powers `p ^ w` of `p` on the
  rows, the charges, pay for them. The exponents `w` satisfy the condition of `New.IsChargeExponent`
  for pairs of columns that occur in `κ`, and `New.fillingCharge` is their sum over the boxes.
* `New.exists_norm_schurJet_le_norm_jet_minorProd`: an entry of the Schur matrix may be replaced by
  a product of minors of `z y` with `y` integral.

A linear substitution makes the couplings that matter in the degree of the jet divisible by `π`,
so that the series becomes integral in that degree. Legendre's bound applies, and the chain rule
gives the factor whose valuation is deducted. Each box gains `1 / (p - 1) - ρ`, and the deduction is
`v(π)` times a sum of numbers `New.deductionTerm`. The argument is carried out once, with charges
(`New.Parameters.norm_jet_minorProd_le_of_isChargeExponent`); the count itself is the case without
marked places and with all charges equal to one.

Notions from other files:
* `valRingCp p`: the valuation ring of `ℂ_[p]`; its elements are called integral, and a lower bound
  for a valuation is written as an upper bound for the norm.
* `New.jet R Q F`: the number `(Q(∂) F)(0)`, for a polynomial `Q` and a power series `F`.
* `New.WeylIndex n κ`, `New.schur`, `New.schurJet`: `κ τ h` is the number of columns of height `h`
  of a diagram at the place `τ`. The standard fillings of these diagrams index the Schur matrix of a
  family of matrices `z_τ`, and `schurJet κ F` is the matrix of jets of `F` along its entries.
* `New.coupling pr e`: the series `Γ_e = ∑ z_(τ, c) ^ p ^ e * z_(pr e τ, c)`, where `pr e τ` is the
  partner of the place `τ`. `New.deductionTerm p κ N marked τ τ' e` is the real number
  `min (t / p ^ e) (r' + t') + r / p ^ e + min (B / p ^ e) B'`. Only heights below `N` count: `t`
  is the number of columns of height one at `τ` (zero if `τ ∈ marked`), `r` that of the low columns
  (the other ones) and `B` that of their boxes. The primed letters refer to `τ'`.
* `New.Parameters.partner`: the Frobenius-partner permutation of the infinite places `P.Φ s`.
* `New.HasNormalForm`: `F(ϖ z)` is an integral series times the exponential of `ϖ ^ (p + 1) / p`
  times an integral combination of the powers `Γ_e ^ p ^ j` for `e ∈ I`.

## Relation to the literature

One- and two-variable divisibility at inert `p` over an imaginary quadratic field is known in the
literature.

Related work: Katz, Divisibilities, congruences, and Cartier duality, 1981; Chellali, Congruences
entre nombres de Bernoulli–Hurwitz dans le cas supersingulier, 1990; Fujiwara, On divisibilities of
special values of real analytic Eisenstein series, 1988; Bannai–Kobayashi–Yasuda, Radius of
convergence of the p-adic sigma function, 2017.
-/

open Finset MvPolynomial Matrix Fintype

namespace New

section Factorials
variable {p : ℕ} [Fact p.Prime] {σ : Type}

/-- The maximal Legendre base-`p` digit-sum loss across all monomials in the support of a
polynomial `Q`. -/
noncomputable def polyDigitSumLoss (p : ℕ) {σ R : Type*} [CommSemiring R] (Q : MvPolynomial σ R) :
    ℝ :=
  ((Q.support.sup fun d ↦ ∑ x ∈ d.support, (p.digits (d x)).sum : ℕ) : ℝ) / (p - 1)

lemma polyDigitSumLoss_nonneg {R : Type*} [CommSemiring R] (Q : MvPolynomial σ R) :
    0 ≤ polyDigitSumLoss p Q := by
  have hp : (1 : ℝ) < p := mod_cast Nat.Prime.one_lt Fact.out
  exact div_nonneg (Nat.cast_nonneg _) (sub_pos.2 hp).le

lemma digitSumLoss_le_polyDigitSumLoss {R : Type*} [CommSemiring R] {Q : MvPolynomial σ R}
    {d : σ →₀ ℕ} (hd : d ∈ Q.support) : digitSumLoss p d ≤ polyDigitSumLoss p Q := by
  have hp : (1 : ℝ) < p := mod_cast Nat.Prime.one_lt Fact.out
  refine div_le_div_of_nonneg_right ?_ (sub_pos.2 hp).le
  exact_mod_cast Finset.le_sup (f := fun d : σ →₀ ℕ ↦ ∑ x ∈ d.support, (p.digits (d x)).sum) hd

omit [Fact p.Prime] in
lemma polyDigitSumLoss_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (Q : MvPolynomial σ R) :
    polyDigitSumLoss p (Q.map φ) = polyDigitSumLoss p Q := by
  simp only [polyDigitSumLoss, MvPolynomial.support_map_of_injective Q hφ]

omit [Fact p.Prime] in
lemma digitSumLoss_mapDomain {τ : Type*} (e : σ ≃ τ) (d : σ →₀ ℕ) :
    ∑ y ∈ (d.mapDomain e).support, (p.digits (d.mapDomain e y)).sum =
      ∑ x ∈ d.support, (p.digits (d x)).sum := by
  classical
  have h_app (x : σ) : d.mapDomain e (e x) = d x :=
    Finsupp.mapDomain_apply_of_injective e.injective d x
  have h_supp : (d.mapDomain e).support = d.support.map e.toEmbedding := by
    ext y
    simp only [Finsupp.mem_support_iff, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rwa [← h_app (e.symm y), e.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      rwa [h_app]
  rw [h_supp, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [h_app]

omit [Fact p.Prime] in
lemma polyDigitSumLoss_rename {τ R : Type*} [CommSemiring R] (e : σ ≃ τ) (Q : MvPolynomial σ R) :
    polyDigitSumLoss p (MvPolynomial.rename e Q) = polyDigitSumLoss p Q := by
  classical
  have h_inj : Function.Injective (Finsupp.mapDomain e : (σ →₀ ℕ) → (τ →₀ ℕ)) :=
    Finsupp.mapDomain_injective e.injective
  have h_supp : (MvPolynomial.rename e Q).support =
      Q.support.map ⟨Finsupp.mapDomain e, h_inj⟩ := by
    ext d'
    simp only [MvPolynomial.mem_support_iff, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hd'
      let d : σ →₀ ℕ := d'.mapDomain e.symm
      have hd_map : d.mapDomain e = d' := by
        simp [d, ← Finsupp.mapDomain_comp]
      refine ⟨d, ?_, hd_map⟩
      rwa [← hd_map, MvPolynomial.coeff_rename_mapDomain _ e.injective] at hd'
    · rintro ⟨d, hd, rfl⟩
      rwa [MvPolynomial.coeff_rename_mapDomain _ e.injective]
  simp only [polyDigitSumLoss, h_supp, Finset.sup_map, Function.comp_def,
    Function.Embedding.coeFn_mk, digitSumLoss_mapDomain]

/-- Legendre's exact formula for a multi-index `d`:
`‖∏ (d x)!‖ = p ^ (digitSumLoss p d - d.degree / (p - 1))`. -/
lemma norm_prod_factorial_eq (d : σ →₀ ℕ) :
    ‖d.prod fun (_ : σ) (k : ℕ) ↦ (k.factorial : ℂ_[p])‖ =
      p ^ (digitSumLoss p d - d.degree / (p - 1) : ℝ) := by
  have hp : (0 : ℝ) < p := mod_cast Nat.Prime.pos Fact.out
  have h_sum : ∑ x ∈ d.support, (padicValNat p (d x).factorial : ℝ) =
      d.degree / (p - 1) - digitSumLoss p d := by
    simp only [padicValNat_factorial_eq_div, sub_div, sum_sub_distrib, ← sum_div, ← Nat.cast_sum,
      digitSumLoss, Finsupp.degree_apply]
  calc
    _ = ∏ x ∈ d.support, (p : ℝ)⁻¹ ^ padicValNat p (d x).factorial := by
      rw [Finsupp.prod, norm_prod]
      exact prod_congr rfl fun x _ ↦ norm_natCast_eq_inv_pow_padicValNat (d x).factorial_ne_zero
    _ = (p : ℝ) ^ (-∑ x ∈ d.support, (padicValNat p (d x).factorial : ℝ)) := by
      rw [← Nat.cast_sum, Real.rpow_neg hp.le, Real.rpow_natCast, ← inv_pow, prod_pow_eq_pow_sum]
    _ = p ^ (digitSumLoss p d - d.degree / (p - 1) : ℝ) := by
      rw [h_sum, neg_sub]

/-- For a finite index type `σ`, the digit-sum loss of `d` is at most
`card σ * (p.log d.degree + 1)`. -/
lemma digitSumLoss_le_card_mul_log_add_one [Fintype σ] (d : σ →₀ ℕ) :
    digitSumLoss p d ≤ card σ * (p.log d.degree + 1 : ℝ) := by
  have hp : 1 < p := Nat.Prime.one_lt Fact.out
  have h_each (x : σ) (hx : x ∈ d.support) :
      ((p.digits (d x)).sum : ℝ) / (p - 1) ≤ (p.log d.degree + 1 : ℕ) :=
    digits_sum_div_le_of_lt_pow ((d.le_degree x).trans_lt (p.lt_pow_succ_log_self hp _))
  calc digitSumLoss p d = ∑ x ∈ d.support, ((p.digits (d x)).sum : ℝ) / (p - 1) := by
        rw [digitSumLoss, Nat.cast_sum, sum_div]
    _ ≤ ∑ _x ∈ d.support, ((p.log d.degree + 1 : ℕ) : ℝ) := sum_le_sum h_each
    _ = d.support.card * (p.log d.degree + 1 : ℝ) := by simp [mul_add]
    _ ≤ card σ * (p.log d.degree + 1 : ℝ) := by
        gcongr
        exact mod_cast Finset.card_le_univ d.support

/-- If the coefficients of degree `l` of the series `G` are integral and `Q` is a homogeneous
polynomial of degree `l` with integral coefficients, then the jet `(Q(∂) G)(0)` has valuation at
least `l / (p - 1) - polyDigitSumLoss p Q` (the exact maximal Legendre digit-sum loss over
`Q.support`). -/
lemma norm_jet_le_of_isHomogeneous {G : MvPowerSeries σ ℂ_[p]} {l : ℕ}
    (hG : ∀ d : σ →₀ ℕ, d.degree = l → ‖G.coeff d‖ ≤ 1) {Q : MvPolynomial σ (valRingCp p)}
    (hQ : Q.IsHomogeneous l) :
    ‖jet ℂ_[p] (Q.map (valRingCp p).subtype) G‖ ≤
      p ^ (polyDigitSumLoss p Q - l / (p - 1) : ℝ) := by
  conv_lhs => rw [Q.as_sum, map_sum, map_sum, LinearMap.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d hd ↦ ?_
  have h_deg : d.degree = l := by_contra fun h_ne ↦ mem_support_iff.1 hd (hQ.coeff_eq_zero h_ne)
  rw [map_monomial, jet_monomial, norm_mul, norm_mul, norm_prod_factorial_eq, h_deg]
  have h_le : (p : ℝ) ^ (digitSumLoss p d - l / (p - 1) : ℝ) ≤
      p ^ (polyDigitSumLoss p Q - l / (p - 1) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (mod_cast Nat.Prime.one_le Fact.out)
      (sub_le_sub_right (digitSumLoss_le_polyDigitSumLoss hd) _)
  grw [show ‖(valRingCp p).subtype (Q.coeff d)‖ ≤ 1 from (Q.coeff d).property, hG d h_deg,
    h_le, one_mul, mul_one]

end Factorials

section Minors
variable {Φ n n' R : Type} [Fintype Φ] [Fintype n] [Fintype n'] [DecidableEq n'] [CommRing R]
  {κ : Φ → ℕ → ℕ}

/-- The polynomial `P_y(z)` in the entries `X (τ, b, a)` of matrices `z_τ` of size `n' × n`. It is
the product, over the places `τ` and the columns `j` of height `h < card n'` of the diagram `κ τ`,
of the minor of `z_τ y_τ` on the rows `(i' τ).1 h j b` that the filling `i'` puts into the column
and on the first `h` columns. -/
noncomputable def minorProd (i' : WeylIndex n' κ) (y : Φ → n → ℕ → R) :
    MvPolynomial (Φ × n' × n) R :=
  ∏ τ : Φ, ∏ h : Fin (card n'), ∏ j : Fin (κ τ h),
    (of fun b k : Fin h ↦ ∑ a : n, y τ a k • X (τ, (i' τ).1 h j b, a)).det

end Minors

section Directions
variable {Φ n n' R : Type} [Fintype Φ] [Fintype n] [Fintype n'] [DecidableEq n']
  [CommRing R] {κ : Φ → ℕ → ℕ}

/-- The index type of the new variables `s_(τ h k b)`: an index `(⟨h, k⟩, τ, b)` consists of a
height `h < N`, a direction `k < h` of that height, a place `τ` and a row `b`. -/
abbrev DirectionVar (Φ n' : Type) (N : ℕ) : Type := (Σ h : Fin N, Fin h) × Φ × n'

omit [DecidableEq n'] in
lemma card_directionVar_le : card (DirectionVar Φ n' (card n')) ≤ card Φ * card n' ^ 3 := by
  have h_pairs : card (Σ h : Fin (card n'), Fin h) ≤ card n' * card n' := by
    simpa using sum_le_card_nsmul univ (fun h : Fin (card n') ↦ (h : ℕ)) _ fun h _ ↦ h.isLt.le
  rw [card_prod, card_prod]
  exact (Nat.mul_le_mul_right _ h_pairs).trans_eq (by ring)

/-- The matrix of the linear substitution `z(s)` with row factors `c` and directions `β`: row `b`
of `z_τ(s)` is `∑_(h, k) c_(τ h b) s_(τ h k b) β_(τ h k)`. So the entry at `x = (τ, b, a)` and
`o = (⟨h, k⟩, τ', b')` is `c τ h b * β τ h k a` if `(τ', b') = (τ, b)`, and zero otherwise. -/
noncomputable def directionSubst [DecidableEq Φ]
    {N : ℕ} (c : Φ → ℕ → n' → R) (β : Φ → ∀ h : ℕ, Fin h → n → R) :
    Matrix (Φ × n' × n) (DirectionVar Φ n' N) R := open Classical in
  of fun (x : Φ × n' × n) (o : DirectionVar Φ n' N) ↦
    if o.2 = (x.1, x.2.1) then c x.1 o.1.1 x.2.1 * β x.1 o.1.1 o.1.2 x.2.2 else 0

/-- The map `linSubst M` sends each variable `X o` to `∑_x M x o • X x`. For the matrix `M` of the
substitution `z(s)` it sends `s_(τ h k b)` to `c_(τ h b)` times the linear form
`∑_a β_(τ h k a) z_(τ b a)`. -/
lemma linSubst_directionSubst_X [DecidableEq Φ]
    {N : ℕ} (c : Φ → ℕ → n' → R) (β : Φ → ∀ h : ℕ, Fin h → n → R)
    (h : Fin N) (k : Fin h) (τ : Φ) (b : n') :
    linSubst (directionSubst c β) (X (⟨h, k⟩, τ, b)) =
      C (c τ h b) * ∑ a : n, C (β τ h k a) * X (τ, b, a) := by
  simp [directionSubst, linSubst, sum_prod_type, smul_eq_C_mul, mul_sum, ite_and,
    mul_assoc]

variable (R) in
/-- The product of column determinants for an arbitrary family of fillings `T` by elements of `n'`
up to height `N`. -/
noncomputable def columnDetProdOfTableau {N : ℕ} (T : ∀ τ : Φ, Tableau n' N (κ τ)) :
    MvPolynomial (DirectionVar Φ n' N) R :=
  ∏ τ : Φ, ∏ h : Fin N, ∏ j : Fin (κ τ h),
    (of fun b k : Fin h ↦ X (⟨h, k⟩, τ, T τ h j b)).det

variable (R) in
/-- The polynomial `P_*` in the new variables: the product, over the places `τ` and the columns `j`
of height `h < card n'` of the diagram `κ τ`, of the determinants `det (s_(τ h k b))`, with `k < h`
and `b` among the rows that the filling `i'` puts into the column. -/
noncomputable def columnDetProd (i' : WeylIndex n' κ) :
    MvPolynomial (DirectionVar Φ n' (card n')) R :=
  ∏ τ : Φ, ∏ h : Fin (card n'), ∏ j : Fin (κ τ h),
    (of fun b k : Fin h ↦ X (⟨h, k⟩, τ, (i' τ).1 h j b)).det

lemma columnDetProd_eq_columnDetProdOfTableau (i' : WeylIndex n' κ) :
    columnDetProd R i' = columnDetProdOfTableau R fun τ ↦ (i' τ).1 := rfl

/-- The polynomial `columnDetProd R i'` is compatible with change of the coefficient ring. -/
lemma map_columnDetProd {R' : Type} [CommRing R'] (φ : R →+* R') (i' : WeylIndex n' κ) :
    (columnDetProd R i').map φ = columnDetProd R' i' := by
  simp [columnDetProd, RingHom.map_det, Matrix.map]

omit [Fintype Φ] [Fintype n'] [DecidableEq n'] in
/-- The determinant of the `h × h` matrix of the variables `s_(τ h k b) = X (⟨h, k⟩, τ, I b)` of
`MvPolynomial (DirectionVar Φ n' N) R`, with rows `I b` and directions `k < h`, is homogeneous of
degree `h`. -/
lemma isHomogeneous_det_directionVar {N : ℕ} (τ : Φ) (h : Fin N) (I : Fin h → n') :
    IsHomogeneous (of fun b k : Fin h ↦
      (X (⟨h, k⟩, τ, I b) : MvPolynomial (DirectionVar Φ n' N) R)).det h := by
  have h_term (σ : Equiv.Perm (Fin h)) : IsHomogeneous
      (∏ k : Fin h, (X (⟨h, k⟩, τ, I (σ k)) : MvPolynomial (DirectionVar Φ n' N) R)) h := by
    simpa using IsHomogeneous.prod univ _ (fun _ ↦ 1) fun k _ ↦
      isHomogeneous_X R ((⟨h, k⟩, τ, I (σ k)) : DirectionVar Φ n' N)
  rw [det_apply']
  refine IsHomogeneous.sum univ _ h fun σ _ ↦ ?_
  simpa only [map_intCast, of_apply] using (h_term σ).C_mul ((Equiv.Perm.sign σ : ℤ) : R)

omit [Fintype n'] [DecidableEq n'] in
lemma isHomogeneous_columnDetProdOfTableau {N : ℕ} (T : ∀ τ : Φ, Tableau n' N (κ τ)) :
    (columnDetProdOfTableau R T).IsHomogeneous (boxes κ N) := by
  have h_boxes : boxes κ N = ∑ τ : Φ, ∑ h : Fin N, ∑ _ : Fin (κ τ h), (h : ℕ) := by
    simp [boxes, sum_range, mul_comm]
  rw [h_boxes, columnDetProdOfTableau]
  exact .prod univ _ _ fun τ _ ↦ .prod univ _ _ fun h _ ↦ .prod univ _ _ fun j _ ↦
    isHomogeneous_det_directionVar τ h (T τ h j)

/-- The product `columnDetProd R i'` of the determinants of the columns of `κ` is homogeneous. Its
degree `boxes κ (card n')` is the number of boxes in the columns of height below `card n'`. -/
lemma isHomogeneous_columnDetProd (i' : WeylIndex n' κ) :
    (columnDetProd R i').IsHomogeneous (boxes κ (card n')) :=
  isHomogeneous_columnDetProdOfTableau (R := R) fun τ ↦ (i' τ).1

open Classical in
/-- The maximal Legendre base-`p` digit-sum loss of `columnDetProdOfTableau ℤ T` over all fillings
`T` of the diagrams `κ` by elements of `Fin N` (uniform over standard fillings `i'`, exact in
Legendre digit sums, zero on empty coordinates). -/
noncomputable def diagramDigitSumLoss (p : ℕ) {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) (N : ℕ) : ℝ :=
  ((Finset.univ.sup fun T : ∀ τ : Φ, Tableau (Fin N) N (κ τ) ↦
      (columnDetProdOfTableau ℤ T).support.sup fun d ↦
        ∑ x ∈ d.support, (p.digits (d x)).sum : ℕ) : ℝ) / (p - 1)

lemma polyDigitSumLoss_columnDetProd_le_diagramDigitSumLoss {p : ℕ} [Fact p.Prime]
    (i' : WeylIndex n' κ) :
    polyDigitSumLoss p (columnDetProd ℤ i') ≤ diagramDigitSumLoss p κ (card n') := by
  classical
  have hp : (1 : ℝ) < p := mod_cast Nat.Prime.one_lt Fact.out
  let e : n' ≃ Fin (card n') := Fintype.equivFin n'
  let eVar : DirectionVar Φ n' (card n') ≃ DirectionVar Φ (Fin (card n')) (card n') :=
    Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) e)
  let T : ∀ τ : Φ, Tableau (Fin (card n')) (card n') (κ τ) := fun τ h j b ↦ e ((i' τ).1 h j b)
  have h_rename : MvPolynomial.rename eVar (columnDetProd ℤ i') = columnDetProdOfTableau ℤ T := by
    simp [columnDetProd, columnDetProdOfTableau, T, eVar, map_prod, AlgHom.map_det, Matrix.map]
  rw [← polyDigitSumLoss_rename eVar, h_rename, polyDigitSumLoss, diagramDigitSumLoss]
  refine div_le_div_of_nonneg_right ?_ (sub_pos.2 hp).le
  exact_mod_cast Finset.le_sup (f := fun T : ∀ τ : Φ, Tableau (Fin (card n')) (card n') (κ τ) ↦
    (columnDetProdOfTableau ℤ T).support.sup fun d ↦ ∑ x ∈ d.support, (p.digits (d x)).sum)
    (mem_univ T)

lemma diagramDigitSumLoss_le {p : ℕ} [Fact p.Prime] {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ)
    (N : ℕ) :
    diagramDigitSumLoss p κ N ≤ card Φ * N ^ 3 * (p.log (boxes κ N) + 1 : ℝ) := by
  classical
  have hp : (1 : ℝ) < p := mod_cast Nat.Prime.one_lt Fact.out
  have h_pos : (0 : ℝ) < p - 1 := sub_pos.2 hp
  rw [diagramDigitSumLoss, div_le_iff₀ h_pos]
  have h_nat : ∀ T : ∀ τ : Φ, Tableau (Fin N) N (κ τ),
      ((columnDetProdOfTableau ℤ T).support.sup fun d ↦
        ∑ x ∈ d.support, (p.digits (d x)).sum : ℕ) ≤
      (card Φ * N ^ 3 * (p.log (boxes κ N) + 1) * (p - 1) : ℝ) := by
    intro T
    rw [← div_le_iff₀ h_pos]
    change polyDigitSumLoss p (columnDetProdOfTableau ℤ T) ≤ _
    rw [polyDigitSumLoss, div_le_iff₀ h_pos]
    have h_sup : ∀ d ∈ (columnDetProdOfTableau ℤ T).support,
        ((∑ x ∈ d.support, (p.digits (d x)).sum : ℕ) : ℝ) ≤
          card Φ * N ^ 3 * (p.log (boxes κ N) + 1) * (p - 1) := by
      intro d hd
      have h_deg : d.degree = boxes κ N :=
        by_contra fun h_ne ↦ mem_support_iff.1 hd
          ((isHomogeneous_columnDetProdOfTableau (R := ℤ) T).coeff_eq_zero h_ne)
      rw [← div_le_iff₀ h_pos]
      calc digitSumLoss p d
          ≤ card (DirectionVar Φ (Fin N) N) * (p.log d.degree + 1 : ℝ) :=
            digitSumLoss_le_card_mul_log_add_one d
        _ ≤ card Φ * N ^ 3 * (p.log (boxes κ N) + 1 : ℝ) := by
            rw [h_deg]
            have h_card : card (DirectionVar Φ (Fin N) N) ≤ card Φ * N ^ 3 := by
              simpa only [Fintype.card_fin] using card_directionVar_le (Φ := Φ) (n' := Fin N)
            gcongr
            exact_mod_cast h_card
    have h_le_sup : (((columnDetProdOfTableau ℤ T).support.sup fun d ↦
        ∑ x ∈ d.support, (p.digits (d x)).sum : ℕ) : ℝ) ≤
        card Φ * N ^ 3 * (p.log (boxes κ N) + 1) * (p - 1) := by
      rcases (columnDetProdOfTableau ℤ T).support.eq_empty_or_nonempty with h_empty | h_ne
      · rw [h_empty, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
        exact mul_nonneg (by positivity) h_pos.le
      · obtain ⟨d, hd, h_eq⟩ := Finset.exists_mem_eq_sup _ h_ne
          (fun d : DirectionVar Φ (Fin N) N →₀ ℕ ↦ ∑ x ∈ d.support, (p.digits (d x)).sum)
        rw [h_eq]
        exact h_sup d hd
    exact h_le_sup
  rcases (univ : Finset (∀ τ : Φ, Tableau (Fin N) N (κ τ))).eq_empty_or_nonempty with h_empty | h_ne
  · rw [h_empty, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    exact mul_nonneg (by positivity) h_pos.le
  · obtain ⟨T, -, h_eq⟩ := Finset.exists_mem_eq_sup _ h_ne
      (fun T : ∀ τ : Φ, Tableau (Fin N) N (κ τ) ↦
        (columnDetProdOfTableau ℤ T).support.sup fun d ↦ ∑ x ∈ d.support, (p.digits (d x)).sum)
    rw [h_eq]
    exact h_nat T

lemma diagramDigitSumLoss_le_logb {p : ℕ} [Fact p.Prime] {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ)
    (N : ℕ) :
    diagramDigitSumLoss p κ N ≤
      card Φ * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ)) := by
  refine (diagramDigitSumLoss_le κ N).trans ?_
  grw [Nat.log_mono_right (le_max_left (boxes κ N) 1), Real.natLog_le_logb, add_comm]

/-- The chain rule for the substitution `z(s)` along the polynomial `P_* = columnDetProd R i'`. The
filling `i'` puts the row `(i' τ).1 h j b` into box `b` of column `j` of height `h` at the place
`τ`. With new variables `s_(τ h k r)`, `P_*` is the product over all `τ`, `h`, `j` of the
determinants `det (s_(τ h k r))`, with `k < h` and `r` among the rows of the column. The matrix
`directionSubst c (newDirection g y)` defines the substitution `z_(τ r a) = ∑_(h, k) c_(τ h r) *
β_(τ h k a) * s_(τ h k r)`, where `β_(τ h k a)` is the new direction
`∑_k' (g τ h)_(k k') y_(τ a k')`. The jet of `F(z(s))` along `P_*` is the jet of `F` along the
product of minors `minorProd i' y`, times `det (g τ h)` for each column and `c_(τ h r)` for each
box, `r` being its row. -/
lemma jet_columnDetProd_subst [DecidableEq Φ] (i' : WeylIndex n' κ) (c : Φ → ℕ → n' → R)
    (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) R) (y : Φ → n → ℕ → R)
    (F : MvPowerSeries (Φ × n' × n) R) :
    jet R (columnDetProd R i')
        (F.subst fun x : Φ × n' × n ↦ linearSeries (directionSubst c (newDirection g y) x)) =
      (∏ τ : Φ, ∏ h : Fin (card n'), ∏ j : Fin (κ τ h),
        ((g τ h).det * ∏ b : Fin h, c τ h ((i' τ).1 h j b))) *
        jet R (minorProd i' y) F := by
  -- For one column, the matrix of derivatives along the `β` is that along the `y` times `gᵀ`,
  -- with the rows scaled by the `c`.
  have h_column (τ : Φ) (h : Fin (card n')) (I : Fin h → n') :
      (linSubst (directionSubst c (newDirection g y))).mapMatrix
          (of fun b k : Fin h ↦ X (⟨h, k⟩, τ, I b)) =
        diagonal (fun b ↦ C (c τ h (I b))) *
          (of fun b k : Fin h ↦ ∑ a : n, y τ a k • X (τ, I b, a)) * C.mapMatrix (g τ h)ᵀ := by
    ext b k : 1
    rw [Matrix.mul_assoc, diagonal_mul, AlgHom.mapMatrix_apply, map_apply, of_apply,
      linSubst_directionSubst_X]
    simp only [newDirection, dotProduct, Matrix.mul_apply, of_apply, RingHom.mapMatrix_apply,
      map_apply, transpose_apply, map_sum, map_mul, smul_eq_C_mul, sum_mul]
    exact congrArg _ (sum_comm.trans (sum_congr rfl fun k' _ ↦ sum_congr rfl fun a _ ↦ by ring))
  have h_poly : linSubst (directionSubst c (newDirection g y)) (columnDetProd R i') =
      (∏ τ : Φ, ∏ h : Fin (card n'), ∏ j : Fin (κ τ h),
        ((g τ h).det * ∏ b : Fin h, c τ h ((i' τ).1 h j b))) • minorProd i' y := by
    rw [columnDetProd, minorProd, smul_eq_C_mul]
    simp only [map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun τ _ ↦ prod_congr rfl fun h _ ↦ prod_congr rfl fun j _ ↦ ?_
    rw [AlgHom.map_det, h_column, det_mul, det_mul, det_diagonal, ← RingHom.map_det, det_transpose,
      map_mul, map_prod]
    ring
  rw [jet_subst_linearSeries, h_poly, LinearMap.map_smul₂, smul_eq_mul]

end Directions

section Couplings
variable {p : ℕ} [Fact p.Prime] {Φ n n' L : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype n'] [DecidableEq n'] {π : valRingCp p} (𝔓 : CouplingPattern L Φ)

omit [DecidableEq Φ] in
/-- Let `π` divide `p` and substitute linear forms `∑_o z x o * s_o` for the variables of the
coupling `Γ_{r, e}` of a pattern `𝔓`. If `π` divides all coefficients of the resulting combination
of the `s_o ^ p ^ e * s_q`, it divides the result. -/
lemma CouplingPattern.dvd_subst_coupling {α ι : Type} [Fintype α] [Fintype ι] (hπ : π ∣ p) (r : L)
    (e : ℕ) {z : Φ × α → ι → valRingCp p}
    (hz : ∀ o q : ι, π ∣ ∑ x ∈ 𝔓.dom r e ×ˢ (univ : Finset α),
      z x o ^ p ^ e * z (𝔓.pr r e x.1, x.2) q) :
    MvPowerSeries.C π ∣ (𝔓.coupling r e : MvPowerSeries (Φ × α) (valRingCp p)).subst
      fun x : Φ × α ↦ linearSeries (z x) := by
  classical
  have hp : MvPowerSeries.C π ∣ (p : MvPowerSeries ι (valRingCp p)) := by
    simpa using map_dvd MvPowerSeries.C hπ
  have h_pow (x : Φ × α) : MvPowerSeries.C π ∣
      linearSeries (z x) ^ p ^ e - ∑ o, (z x o • MvPowerSeries.X o) ^ p ^ e :=
    dvd_sum_pow_sub_sum hp _ _ e
  have h_expand :
      ∑ x ∈ 𝔓.dom r e ×ˢ (univ : Finset α), (∑ o, (z x o • MvPowerSeries.X o) ^ p ^ e) *
          linearSeries (z (𝔓.pr r e x.1, x.2)) =
        ∑ o, ∑ q, (∑ x ∈ 𝔓.dom r e ×ˢ (univ : Finset α), z x o ^ p ^ e * z (𝔓.pr r e x.1, x.2) q) •
          (MvPowerSeries.X o ^ p ^ e * MvPowerSeries.X q) := by
    simp only [linearSeries, Finset.sum_mul_sum, smul_pow, smul_mul_smul_comm, sum_smul]
    exact sum_comm.trans (sum_congr rfl fun o _ ↦ sum_comm)
  have h_comb : MvPowerSeries.C π ∣
      ∑ x ∈ 𝔓.dom r e ×ˢ (univ : Finset α), (∑ o, (z x o • MvPowerSeries.X o) ^ p ^ e) *
        linearSeries (z (𝔓.pr r e x.1, x.2)) := by
    rw [h_expand]
    exact dvd_sum fun o _ ↦ dvd_sum fun q _ ↦ by
      simpa only [MvPowerSeries.smul_eq_C_mul] using (map_dvd _ (hz o q)).mul_right _
  rw [CouplingPattern.subst_coupling
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp [linearSeries])),
    ← dvd_sub_left h_comb, ← sum_sub_distrib]
  simpa only [← sub_mul] using dvd_sum fun x _ ↦ (h_pow x).mul_right _

/-- The coefficient of `s_o ^ p ^ e * s_q` in the coupling of a partner rule `pr'` after the
substitution `directionSubst c β`: it vanishes unless the place of `q` is the partner of the place
of `o` and the rows agree. -/
lemma sum_directionSubst_pow_mul {N : ℕ} (c : Φ → ℕ → n' → valRingCp p)
    (β : Φ → ∀ h : ℕ, Fin h → n → valRingCp p) (pr' : Φ → Φ) (e : ℕ)
    (h : Fin N) (k : Fin h) (τ : Φ) (b : n') (h' : Fin N) (k' : Fin h') (τ' : Φ) (b' : n') :
    ∑ x : Φ × n' × n, directionSubst (N := N) c β x (⟨h, k⟩, τ, b) ^ p ^ e *
        directionSubst (N := N) c β (pr' x.1, x.2) (⟨h', k'⟩, τ', b') =
      if τ' = pr' τ ∧ b' = b then
        c τ h b ^ p ^ e * c (pr' τ) h' b * ∑ a, β τ h k a ^ p ^ e * β (pr' τ) h' k' a
      else 0 := by
  simp only [directionSubst, of_apply, ite_pow, zero_pow (NeZero.ne (p ^ e)), ite_mul, zero_mul,
    Prod.mk.injEq, sum_prod_type, ite_and (τ = _), sum_ite_irrel, sum_const_zero,
    Fintype.sum_ite_eq]
  simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, mul_pow, mul_sum,
    mul_mul_mul_comm _ (β τ h k _ ^ p ^ e)]

/-- Let `π` divide `p`. If `π` divides `c ^ p ^ e * c'` times the pairing `∑ β_a ^ p ^ e * β'_a`
for each place `τ ∈ dom r e` and its partner, each row and all directions `β` at `τ` and `β'` at
the partner, then `π` divides `Γ_{r, e}(z(s))` for the substitution `directionSubst c β`. -/
lemma CouplingPattern.dvd_subst_coupling_directionSubst (hπ : π ∣ p) {N : ℕ} (r : L) (e : ℕ)
    {c : Φ → ℕ → n' → valRingCp p} {β : Φ → ∀ h : ℕ, Fin h → n → valRingCp p}
    (h_pair : ∀ τ ∈ 𝔓.dom r e, ∀ (b : n') (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
      π ∣ c τ h b ^ p ^ e * c (𝔓.pr r e τ) h' b *
        ∑ a : n, β τ h k a ^ p ^ e * β (𝔓.pr r e τ) h' k' a) :
    MvPowerSeries.C π ∣ (𝔓.coupling r e : MvPowerSeries (Φ × n' × n) (valRingCp p)).subst
      fun x : Φ × n' × n ↦ linearSeries (directionSubst (N := N) c β x) := by
  classical
  refine 𝔓.dvd_subst_coupling hπ r e fun ⟨⟨h, k⟩, τ, b⟩ ⟨⟨h', k'⟩, τ', b'⟩ ↦ ?_
  have h_dom : 𝔓.dom r e ×ˢ (univ : Finset (n' × n)) =
      (univ : Finset (Φ × n' × n)).filter fun x ↦ x.1 ∈ 𝔓.dom r e := by
    ext x
    simp
  have h_term (x : Φ × n' × n) :
      (if x.1 ∈ 𝔓.dom r e then directionSubst (N := N) c β x (⟨h, k⟩, τ, b) ^ p ^ e *
        directionSubst (N := N) c β (𝔓.pr r e x.1, x.2) (⟨h', k'⟩, τ', b') else 0) =
      if τ ∈ 𝔓.dom r e then directionSubst (N := N) c β x (⟨h, k⟩, τ, b) ^ p ^ e *
        directionSubst (N := N) c β (𝔓.pr r e x.1, x.2) (⟨h', k'⟩, τ', b') else 0 := by
    by_cases hx : x.1 = τ
    · rw [hx]
    · have h_zero : directionSubst (N := N) c β x (⟨h, k⟩, τ, b) = 0 := by
        simp [directionSubst, Ne.symm hx]
      simp [h_zero, (Fact.out : p.Prime).ne_zero]
  rw [h_dom, sum_filter, sum_congr rfl fun x _ ↦ h_term x, sum_ite_irrel, sum_const_zero,
    sum_directionSubst_pow_mul]
  split_ifs with hτ h_eq
  · exact h_pair τ hτ b h k h' k'
  · exact dvd_zero π
  · exact dvd_zero π

/-- The charges `p ^ w τ h b` (place, height, row) cover the exempt pairs for the set `ev` of marked
places and the map `partner` on places. A pair consists of the height one at `τ` and a height `h` at
`partner τ`. It is exempt if `τ ∈ ev`, or if `h = 1` and `partner τ ∈ ev`. In each exempt pair and
each row `b`, one of the two exponents is not zero, so that `p` divides the product of the
charges. -/
def IsChargeExponent (partner : Φ → Φ) (ev : Finset Φ) (w : Φ → ℕ → n' → ℕ) : Prop :=
  ∀ (τ : Φ) (h : ℕ) (b : n'),
    τ ∈ ev ∨ h = 1 ∧ partner τ ∈ ev → w τ 1 b ≠ 0 ∨ w (partner τ) h b ≠ 0

/-- The sum of the exponents `w τ h r` over the boxes in the columns of height `h < card n'` of the
diagrams `κ τ`, where `r` is the row that the filling `i'` puts into the box. -/
def fillingCharge {κ : Φ → ℕ → ℕ} (w : Φ → ℕ → n' → ℕ) (i' : WeylIndex n' κ) : ℕ :=
  ∑ τ : Φ, ∑ h : Fin (card n'), ∑ j : Fin (κ τ h), ∑ b : Fin h, w τ h ((i' τ).val h j b)

omit [DecidableEq Φ] in
lemma fillingCharge_zero {κ : Φ → ℕ → ℕ} (i' : WeylIndex n' κ) :
    fillingCharge (0 : Φ → ℕ → n' → ℕ) i' = 0 := by simp [fillingCharge]

omit [DecidableEq Φ] in
/-- The sum `fillingCharge w i'` of the exponents `w` over the filling `i'` depends only on the
values `w τ h b` at the heights `h` that occur in `κ τ` (those with `κ τ h ≠ 0`). -/
lemma fillingCharge_congr {κ : Φ → ℕ → ℕ} {w w' : Φ → ℕ → n' → ℕ}
    (h_eq : ∀ (τ : Φ) (h : ℕ) (b : n'), κ τ h ≠ 0 → w τ h b = w' τ h b) (i' : WeylIndex n' κ) :
    fillingCharge w i' = fillingCharge w' i' :=
  sum_congr rfl fun τ _ ↦ sum_congr rfl fun h _ ↦ sum_congr rfl fun j _ ↦
    sum_congr rfl fun b _ ↦ h_eq τ h ((i' τ).val h j b) j.pos.ne'

/-- Let `π` divide `p` and let `marked` be a set of places. Suppose that for the places
`τ ∈ 𝔓.dom r e` and their partners `τ'`, `π` divides the pairings `∑ β_a ^ p ^ e * β'_a` of
directions `β` at `τ` and `β'` at `τ'`, except for the exempt pairs of heights, and that one of the
two exponents `w` is positive in each exempt pair. Then `π` divides `Γ_{r, e}` after the
substitution `directionSubst` with the charges `p ^ w`. -/
lemma CouplingPattern.dvd_subst_coupling_directionSubst_of_charges (hπ : π ∣ p) {N : ℕ}
    {marked : Finset Φ} {w : Φ → ℕ → n' → ℕ} {β : Φ → ∀ h : ℕ, Fin h → n → valRingCp p} (r : L)
    (e : ℕ)
    (hw : ∀ τ ∈ 𝔓.dom r e, ∀ (h : ℕ) (b : n'),
      τ ∈ marked ∨ h = 1 ∧ 𝔓.pr r e τ ∈ marked → w τ 1 b ≠ 0 ∨ w (𝔓.pr r e τ) h b ≠ 0)
    (h_pair : ∀ τ ∈ 𝔓.dom r e, ∀ (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
      ¬IsExemptPair marked τ (𝔓.pr r e τ) h h' →
        π ∣ ∑ a : n, β τ h k a ^ p ^ e * β (𝔓.pr r e τ) h' k' a) :
    MvPowerSeries.C π ∣ (𝔓.coupling r e : MvPowerSeries (Φ × n' × n) (valRingCp p)).subst
      fun x : Φ × n' × n ↦ linearSeries (directionSubst (N := N)
        (fun (τ : Φ) (h : ℕ) (b : n') ↦ (p : valRingCp p) ^ w τ h b) β x) := by
  refine 𝔓.dvd_subst_coupling_directionSubst hπ r e fun τ hτ b h k h' k' ↦ ?_
  by_cases h_exempt : IsExemptPair marked τ (𝔓.pr r e τ) h h'
  · obtain ⟨rfl, h_place⟩ := h_exempt
    have h_factor : (p : valRingCp p) ∣ (p ^ w τ 1 b) ^ p ^ e * p ^ w (𝔓.pr r e τ) h' b := by
      obtain h_left | h_right := hw τ hτ h' b h_place
      · exact (dvd_pow (dvd_pow_self _ h_left) (pow_ne_zero e (Nat.Prime.ne_zero Fact.out))
          ).mul_right _
      · exact (dvd_pow_self _ h_right).mul_left _
    exact (hπ.trans h_factor).mul_right _
  · exact (h_pair τ hτ h k h' k' h_exempt).mul_left _

/-- The number of boxes at the place `τ` in the columns of height below `N`. -/
def boxesAt (κ : Φ → ℕ → ℕ) (N : ℕ) (τ : Φ) : ℕ := ∑ h ∈ range N, h * κ τ h

/-- The chain rule in norms for `F(ϖ_τ z_τ)`, with a per-place scale `ϖ_τ`: each box at `τ` gives
`ϖ_τ` and its row factor, and each column gives `det (g τ h)`. -/
lemma norm_jet_columnDetProd_subst_scales {κ : Φ → ℕ → ℕ} (i' : WeylIndex n' κ)
    (w : Φ → ℕ → n' → ℕ) (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) (valRingCp p))
    (y : Φ → n → ℕ → valRingCp p) (ϖ : Φ → ℂ_[p]) (F : MvPowerSeries (Φ × n' × n) ℂ_[p]) :
    ‖jet ℂ_[p] (columnDetProd ℂ_[p] i') (F.subst fun x : Φ × n' × n ↦ ϖ x.1 • seriesToCp
        (linearSeries (directionSubst (fun (τ : Φ) (h : ℕ) (b : n') ↦ p ^ w τ h b)
          (newDirection g y) x)))‖ =
      (∏ τ : Φ, ‖ϖ τ‖ ^ boxesAt κ (card n') τ) * (p : ℝ)⁻¹ ^ fillingCharge w i' *
        (∏ τ : Φ, ∏ h : Fin (card n'), ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h) *
        ‖jet ℂ_[p] (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ := by
  let g' (τ : Φ) (h : ℕ) : Matrix (Fin h) (Fin h) ℂ_[p] := (valRingCp p).subtype.mapMatrix (g τ h)
  have h_subst (x : Φ × n' × n) : ϖ x.1 • seriesToCp
      (linearSeries (directionSubst (fun τ h b ↦ p ^ w τ h b) (newDirection g y) x)) =
      linearSeries (directionSubst (N := card n') (fun τ h b ↦ ϖ τ * p ^ w τ h b)
        (newDirection g' fun τ a k ↦ (y τ a k : ℂ_[p])) x) := by
    simp only [linearSeries, map_sum, seriesToCp_smul, MvPowerSeries.map_X, smul_sum, smul_smul]
    refine sum_congr rfl fun o _ ↦ congrArg (· • _) ?_
    simp only [directionSubst, of_apply]
    split_ifs <;> simp [g', newDirection, dotProduct, mul_assoc]
  simp only [h_subst, jet_columnDetProd_subst, g', ← RingHom.map_det, Subring.subtype_apply, boxesAt,
    sum_range, fillingCharge, norm_prod, norm_mul, norm_pow, norm_p_eq_inv, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, ← pow_mul, prod_pow_eq_pow_sum]
  ring

private lemma sum_comm₄ {α β γ δ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (u : Finset γ) (v : Finset δ) (f : α → β → γ → δ → M) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d = ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d :=
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d
      = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, ∑ d ∈ v, f a b c d := sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, ∑ d ∈ v, f a b c d := sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ d ∈ v, ∑ b ∈ t, f a b c d :=
      sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d := sum_congr rfl fun _ _ ↦ sum_comm

omit [DecidableEq Φ] in
/-- Let `π` divide `p` and substitute linear forms `∑_o z x o * s_o` into the pair coupling
`Γ_{r, e}` of a `PairPattern` (allowing `e = 0` and arbitrary integral coefficients). If `π`
divides all coefficients of the resulting combination of `s_o ^ p ^ e * s_q`, it divides the
result. -/
lemma PairPattern.dvd_subst_coupling {α ι : Type} [Fintype α] [Fintype ι] (𝔓 : PairPattern p L Φ)
    (hπ : π ∣ p) (r : L) (e : ℕ) {z : Φ × α → ι → valRingCp p}
    (hz : ∀ o q : ι, π ∣ ∑ x ∈ 𝔓.pairs r e, ∑ i : α,
      𝔓.coef r e x * (z (x.1, i) o ^ p ^ e * z (x.2, i) q)) :
    MvPowerSeries.C π ∣ (𝔓.coupling r e : MvPowerSeries (Φ × α) (valRingCp p)).subst
      fun x : Φ × α ↦ linearSeries (z x) := by
  classical
  have hp : MvPowerSeries.C π ∣ (p : MvPowerSeries ι (valRingCp p)) := by
    simpa using map_dvd MvPowerSeries.C hπ
  have h_pow (x : Φ × α) : MvPowerSeries.C π ∣
      linearSeries (z x) ^ p ^ e - ∑ o, (z x o • MvPowerSeries.X o) ^ p ^ e :=
    dvd_sum_pow_sub_sum hp _ _ e
  have h_expand :
      ∑ x ∈ 𝔓.pairs r e, ∑ i : α, 𝔓.coef r e x •
          ((∑ o, (z (x.1, i) o • MvPowerSeries.X o) ^ p ^ e) * linearSeries (z (x.2, i))) =
        ∑ o, ∑ q, (∑ x ∈ 𝔓.pairs r e, ∑ i : α,
          𝔓.coef r e x * (z (x.1, i) o ^ p ^ e * z (x.2, i) q)) •
            (MvPowerSeries.X o ^ p ^ e * MvPowerSeries.X q) := by
    simp only [linearSeries, Finset.sum_mul_sum, smul_pow, smul_mul_smul_comm, sum_smul, smul_sum,
      smul_smul]
    exact sum_comm₄ _ _ _ _ _
  have h_comb : MvPowerSeries.C π ∣
      ∑ x ∈ 𝔓.pairs r e, ∑ i : α, 𝔓.coef r e x •
        ((∑ o, (z (x.1, i) o • MvPowerSeries.X o) ^ p ^ e) * linearSeries (z (x.2, i))) := by
    rw [h_expand]
    exact dvd_sum fun o _ ↦ dvd_sum fun q _ ↦ by
      simpa only [MvPowerSeries.smul_eq_C_mul] using (map_dvd _ (hz o q)).mul_right _
  rw [PairPattern.subst_coupling
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp [linearSeries])),
    ← dvd_sub_left h_comb, ← sum_sub_distrib]
  refine dvd_sum fun x _ ↦ ?_
  rw [← sum_sub_distrib]
  refine dvd_sum fun i _ ↦ ?_
  rw [← smul_sub, ← sub_mul, MvPowerSeries.smul_eq_C_mul]
  exact ((h_pow (x.1, i)).mul_right _).mul_left _

/-- The coefficient of `s_o ^ p ^ e * s_q` for one coupled pair `(σ, σ')` after `directionSubst`. -/
lemma sum_directionSubst_pow_mul_pair {N : ℕ} (c : Φ → ℕ → n' → valRingCp p)
    (β : Φ → ∀ h : ℕ, Fin h → n → valRingCp p) (e : ℕ)
    (h : Fin N) (k : Fin h) (τ : Φ) (b : n') (h' : Fin N) (k' : Fin h') (τ' : Φ) (b' : n')
    (σ σ' : Φ) :
    ∑ i : n' × n, directionSubst (N := N) c β (σ, i) (⟨h, k⟩, τ, b) ^ p ^ e *
        directionSubst (N := N) c β (σ', i) (⟨h', k'⟩, τ', b') =
      if τ = σ ∧ τ' = σ' ∧ b' = b then
        c σ h b ^ p ^ e * c σ' h' b * ∑ a, β σ h k a ^ p ^ e * β σ' h' k' a
      else 0 := by
  have h_zero (σ₁ : Φ) (hne : σ₁ ≠ τ) (i : n' × n) :
      directionSubst (N := N) c β (σ₁, i) (⟨h, k⟩, τ, b) ^ p ^ e *
        directionSubst (N := N) c β (σ', i) (⟨h', k'⟩, τ', b') = 0 := by
    have h_dir : directionSubst (N := N) c β (σ₁, i) (⟨h, k⟩, τ, b) = 0 := by
      simp [directionSubst, hne.symm]
    simp [h_dir, (Fact.out : p.Prime).ne_zero]
  by_cases hτ : τ = σ
  · subst hτ
    have h_all := sum_directionSubst_pow_mul (N := N) c β (fun _ : Φ ↦ σ') e h k τ b h' k' τ' b'
    rw [Fintype.sum_prod_type, Finset.sum_eq_single τ
      (fun σ₁ _ hne ↦ Finset.sum_eq_zero fun i _ ↦ h_zero σ₁ hne i)
      (fun h_not ↦ absurd (Finset.mem_univ _) h_not)] at h_all
    simpa using h_all
  · rw [Finset.sum_eq_zero fun i _ ↦ h_zero σ (Ne.symm hτ) i]
    simp [hτ]

lemma PairPattern.dvd_subst_coupling_directionSubst (𝔓 : PairPattern p L Φ) (hπ : π ∣ p) {N : ℕ}
    (r : L) (e : ℕ) {c : Φ → ℕ → n' → valRingCp p} {β : Φ → ∀ h : ℕ, Fin h → n → valRingCp p}
    (h_pair : ∀ x ∈ 𝔓.pairs r e, ∀ (b : n') (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
      π ∣ c x.1 h b ^ p ^ e * c x.2 h' b * ∑ a : n, β x.1 h k a ^ p ^ e * β x.2 h' k' a) :
    MvPowerSeries.C π ∣ (𝔓.coupling r e : MvPowerSeries (Φ × n' × n) (valRingCp p)).subst
      fun x : Φ × n' × n ↦ linearSeries (directionSubst (N := N) c β x) := by
  classical
  refine 𝔓.dvd_subst_coupling hπ r e fun ⟨⟨h, k⟩, τ, b⟩ ⟨⟨h', k'⟩, τ', b'⟩ ↦ ?_
  refine dvd_sum fun x hx ↦ ?_
  rw [← mul_sum, sum_directionSubst_pow_mul_pair]
  split_ifs with h_eq
  · obtain ⟨rfl, rfl, rfl⟩ := h_eq
    exact (h_pair x hx b' h k h' k').mul_left _
  · simp

lemma PairPattern.dvd_subst_coupling_directionSubst_of_charges (𝔓 : PairPattern p L Φ)
    (hπ : π ∣ p) {N : ℕ} {marked : Finset Φ} {w : Φ → ℕ → n' → ℕ}
    {β : Φ → ∀ h : ℕ, Fin h → n → valRingCp p} (r : L) (e : ℕ)
    (hw : ∀ x ∈ 𝔓.pairs r e, ∀ (h : ℕ) (b : n'),
      x.1 ∈ marked ∨ h = 1 ∧ x.2 ∈ marked → w x.1 1 b ≠ 0 ∨ w x.2 h b ≠ 0)
    (h_pair : ∀ x ∈ 𝔓.pairs r e, ∀ (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
      ¬IsExemptPair marked x.1 x.2 h h' →
        π ∣ ∑ a : n, β x.1 h k a ^ p ^ e * β x.2 h' k' a) :
    MvPowerSeries.C π ∣ (𝔓.coupling r e : MvPowerSeries (Φ × n' × n) (valRingCp p)).subst
      fun x : Φ × n' × n ↦ linearSeries (directionSubst (N := N)
        (fun (τ : Φ) (h : ℕ) (b : n') ↦ (p : valRingCp p) ^ w τ h b) β x) := by
  refine 𝔓.dvd_subst_coupling_directionSubst hπ r e fun x hx b h k h' k' ↦ ?_
  by_cases h_exempt : IsExemptPair marked x.1 x.2 h h'
  · obtain ⟨rfl, h_place⟩ := h_exempt
    have h_factor : (p : valRingCp p) ∣ (p ^ w x.1 1 b) ^ p ^ e * p ^ w x.2 h' b := by
      obtain h_left | h_right := hw x hx h' b h_place
      · exact (dvd_pow (dvd_pow_self _ h_left) (pow_ne_zero e (Nat.Prime.ne_zero Fact.out))
          ).mul_right _
      · exact (dvd_pow_self _ h_right).mul_left _
    exact (hπ.trans h_factor).mul_right _
  · exact (h_pair x hx h k h' k' h_exempt).mul_left _

end Couplings

section PatternCount

variable {p : ℕ} [Fact p.Prime] {Φ n n' L : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype n'] [Fintype L] {κ : Φ → ℕ → ℕ} {ϖ : Φ → ℂ_[p]} {κc : ℂ_[p]}
  {l : L → ℕ → ℕ → valRingCp p} {F : MvPowerSeries (Φ × n' × n) ℂ_[p]}

/-- **The count with charges for a multi-partner weighted `PairPattern` (R13
`auxiliary-upper-assembly.md` §3, allowing `e = 0` bilinear pairs and arbitrary integral
coefficients).** Let `π ∣ p` of valuation `vπ`, and let `F` have `HasPairForm 𝔓 ϖ κc l F` with
per-place scales `ϖ_τ` of valuation `ρ_τ` and `‖κc * π‖ ≤ p ^ (-1 / (p - 1))`. Mark `marked` and
give row `b` of height-`h` columns at `τ` a charge `p ^ w τ h b` covering all exempt pairs of `𝔓`.
Then the valuation of `jet F` along `minorProd i' y`, plus `fillingCharge w i'`, is at least
`∑ τ, (1 / (p - 1) - ρ τ) * boxesAt κ N τ`, less `vπ` times the sum of `deductionTerm` over all
labels `r`, exponents `0 ≤ e ≤ ⌊log_p B⌋`, and coupled pairs `(τ, τ') ∈ 𝔓.pairs r e`, and less
`card Φ * N ^ 3 * (1 + ⌊log_p B⌋)`. -/
theorem PairPattern.norm_jet_minorProd_le_of_charges_cut [DecidableEq n'] {𝔓 : PairPattern p L Φ}
    {π : valRingCp p} (hπ_dvd : π ∣ p) {vπ : ℝ} (hπ : ‖(π : ℂ_[p])‖ = p ^ (-vπ))
    (hκ : ‖κc * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {ρ : Φ → ℝ} (hϖ : ∀ τ : Φ, ‖ϖ τ‖ = p ^ (-ρ τ))
    (hF : HasPairForm 𝔓 ϖ κc l F) (marked : Finset Φ) (w : Φ → ℕ → n' → ℕ)
    (hw : ∀ (r : L) (e : ℕ), ∀ x ∈ 𝔓.pairs r e, ∀ (h : ℕ) (b : n'),
      x.1 ∈ marked ∨ h = 1 ∧ x.2 ∈ marked → w x.1 1 b ≠ 0 ∨ w x.2 h b ≠ 0)
    (i' : WeylIndex n' κ) (y : Φ → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖jet ℂ_[p] (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' - (∑ τ : Φ, (1 / (p - 1) - ρ τ) * boxesAt κ N τ -
        vπ * ∑ r : L, ∑ e ∈ Iic (p.log B), ∑ x ∈ 𝔓.pairs r e,
          deductionTerm p κ N marked x.1 x.2 e -
        polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
  classical
  intro N B
  set m : ℕ := fillingCharge w i'
  have hp_pos : (0 : ℝ) < p := mod_cast Nat.Prime.pos Fact.out
  let T : Finset (L × ℕ × Φ × Φ) :=
    ((univ : Finset L) ×ˢ Iic (p.log B) ×ˢ (univ : Finset (Φ × Φ))).filter
      fun i ↦ i.2.2 ∈ 𝔓.pairs i.1 i.2.1
  let D : ℝ := ∑ i ∈ T, deductionTerm p κ N marked i.2.2.1 i.2.2.2 i.2.1
  obtain ⟨g, h_pair, h_det : ‖(π : ℂ_[p])‖ ^ D ≤
      ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h⟩ :=
    exists_newDirection_dvd_on hπ_dvd T (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2)
      (fun i ↦ i.2.1) N κ marked y
  have h_D : D = ∑ r : L, ∑ e ∈ Iic (p.log B), ∑ x ∈ 𝔓.pairs r e,
      deductionTerm p κ N marked x.1 x.2 e := by
    simp only [D, T]
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [sum_product]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [← sum_filter]
    congr 1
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
    hF.norm_coeff_subst_le_one hκ (by simp [linearSeries])
      (fun r e he_le ↦ 𝔓.dvd_subst_coupling_directionSubst_of_charges hπ_dvd r e (hw r e)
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
  have h_factor : p ^ (-∑ τ : Φ, ρ τ * boxesAt κ N τ - m + -vπ * D : ℝ) ≤ c := by
    rw [Real.rpow_add hp_pos, Real.rpow_sub hp_pos, ← h_scale, Real.rpow_natCast, div_eq_mul_inv,
      ← inv_pow, Real.rpow_mul hp_pos.le, ← hπ]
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
    _ = p ^ (-∑ τ : Φ, ρ τ * boxesAt κ N τ - m + -vπ * D : ℝ) *
        p ^ (m - (∑ τ : Φ, (1 / (p - 1) - ρ τ) * boxesAt κ N τ - vπ * D -
          polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
      rw [← Real.rpow_add hp_pos, h_gain]
      ring_nf
    _ ≤ _ := by
      rw [← h_D]
      gcongr

/-- **The count with charges for a partner-function pattern**, derived as the
`CouplingPattern.toPair` specialization of `PairPattern.norm_jet_minorProd_le_of_charges_cut`. -/
theorem CouplingPattern.norm_jet_minorProd_le_of_charges_cut [DecidableEq n']
    {𝔓 : CouplingPattern L Φ} {π : valRingCp p}
    (hπ_dvd : π ∣ p) {vπ : ℝ} (hπ : ‖(π : ℂ_[p])‖ = p ^ (-vπ))
    (hκ : ‖κc * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {ρ : Φ → ℝ} (hϖ : ∀ τ : Φ, ‖ϖ τ‖ = p ^ (-ρ τ))
    (hF : HasPatternForm 𝔓 ϖ κc l F) (marked : Finset Φ) (w : Φ → ℕ → n' → ℕ)
    (hw : ∀ (r : L) (e : ℕ), ∀ τ ∈ 𝔓.dom r e, ∀ (h : ℕ) (b : n'),
      τ ∈ marked ∨ h = 1 ∧ 𝔓.pr r e τ ∈ marked → w τ 1 b ≠ 0 ∨ w (𝔓.pr r e τ) h b ≠ 0)
    (i' : WeylIndex n' κ) (y : Φ → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖jet ℂ_[p] (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' - (∑ τ : Φ, (1 / (p - 1) - ρ τ) * boxesAt κ N τ -
        vπ * ∑ r : L, ∑ e ∈ Iic (p.log B), ∑ τ ∈ 𝔓.dom r e,
          deductionTerm p κ N marked τ (𝔓.pr r e τ) e -
        polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
  intro N B
  have h := PairPattern.norm_jet_minorProd_le_of_charges_cut (𝔓 := 𝔓.toPair (p := p)) (κ := κ)
    hπ_dvd hπ hκ hϖ (hasPairForm_toPair_iff.2 hF) marked w
    (fun r e x hx h b h_ex ↦ by
      obtain ⟨hτ, hx2⟩ := PairPattern.mem_pairs_ofFun.1 hx
      rw [hx2] at h_ex ⊢
      exact hw r e x.1 hτ h b h_ex) i' y
  simp only [CouplingPattern.toPair, PairPattern.sum_pairs_ofFun] at h
  exact h

end PatternCount

section Predicted

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (p : ℕ) (pr : ℕ → Φ → Φ) (κ : Φ → ℕ → ℕ) (N : ℕ)

/-- The number `a_τ` of columns of height one at `τ`, among the heights below `N`. Here `κ τ h` is
the number of columns of height `h` at the place `τ`. -/
def heightOneColumns (τ : Φ) : ℕ := ∑ h ∈ range N, if h = 1 then κ τ h else 0

/-- The number `a'_τ` of low columns at `τ`, those whose height is below `N` and is not one. (A
diagram has no column of height zero; if `κ τ 0 ≠ 0`, these columns count here.) -/
def lowColumnCount (τ : Φ) : ℕ := ∑ h ∈ range N, if h = 1 then 0 else κ τ h

/-- The number `l_τ` of boxes in the low columns at `τ`, those whose height is below `N` and is not
one. -/
def lowBoxCount (τ : Φ) : ℕ := ∑ h ∈ range N, h * if h = 1 then 0 else κ τ h

/-- The diagrams `κ` without their columns of height one at the places of the set `ev`, the marked
places. -/
def eraseHeightOne (ev : Finset Φ) (τ : Φ) (h : ℕ) : ℕ :=
  if h = 1 ∧ τ ∈ ev then 0 else κ τ h

/-- The pointwise predicted divisibility term `P_(τ, e)` at a place `τ`, its partner `τ'`, and
exponent `e` (`translated-pattern-transfer.md` eq. (9)):
`(a_τ / p ^ e - a_τ' - a'_τ')₊ + (l_τ / p ^ e - l_τ')₊ - a'_τ / p ^ e`. -/
noncomputable def predictedTerm (τ τ' : Φ) (e : ℕ) : ℝ :=
  ((heightOneColumns κ N τ : ℝ) / p ^ e - heightOneColumns κ N τ' - lowColumnCount κ N τ')⁺ +
    ((lowBoxCount κ N τ : ℝ) / p ^ e - lowBoxCount κ N τ')⁺ -
    (lowColumnCount κ N τ : ℝ) / p ^ e

/-- General weighted predicted divisibility for arbitrary per-place nonnegative exponent weights
`wt : Φ → ℕ → ℝ` and `e = 0` deduction weights `w0 : Φ → ℝ` (generalising
`predictedDivisibilityOn` to intrinsic `P.localWeight` profiles). -/
noncomputable def predictedDivisibilityOnWeight (wt : Φ → ℕ → ℝ) (w0 : Φ → ℝ) : ℝ :=
  (∑ τ : Φ, ∑' e : ℕ, if 0 < e then wt τ e * predictedTerm p κ N τ (pr e τ) e else 0) -
    ∑ τ : Φ, w0 τ * deductionTerm p κ N ∅ τ (pr 0 τ) 0

open Classical in
/-- Varying-radius predicted divisibility for per-place exit sets `S : Φ → Set ℕ`, valuation factor
`vπ`, and partner map `pr` (`translated-pattern-transfer.md` eqs. (9)–(11)). -/
noncomputable def predictedDivisibilityOn (vπ : ℝ) (S : Φ → Set ℕ) : ℝ :=
  vπ * (∑ τ : Φ, ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then predictedTerm p κ N τ (pr e τ) e else 0) -
    vπ * ∑ τ : Φ, if 0 ∈ S τ then deductionTerm p κ N ∅ τ (pr 0 τ) 0 else 0

open Classical in
/-- `predictedDivisibilityOn` is the indicator specialization of `predictedDivisibilityOnWeight`. -/
lemma predictedDivisibilityOn_eq_predictedDivisibilityOnWeight (vπ : ℝ) (S : Φ → Set ℕ) :
    predictedDivisibilityOn p pr κ N vπ S =
      predictedDivisibilityOnWeight p pr κ N
        (fun τ e ↦ if e ∈ S τ then vπ else 0) (fun τ ↦ if 0 ∈ S τ then vπ else 0) := by
  simp only [predictedDivisibilityOn, predictedDivisibilityOnWeight, Finset.mul_sum, ← tsum_mul_left]
  congr 1
  · refine Finset.sum_congr rfl fun τ _ ↦ tsum_congr fun e ↦ ?_
    by_cases h1 : e ∈ S τ <;> by_cases h2 : 0 < e <;> simp [h1, h2]
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases h0 : 0 ∈ S τ <;> simp [h0]

omit [Fintype Φ] in
lemma eraseHeightOne_empty : eraseHeightOne κ ∅ = κ := by
  ext τ h
  simp [eraseHeightOne]

omit [Fintype Φ] in
/-- The deduction term without marked places, in terms of the numbers of columns of height one, of
low columns (those of other height) and of boxes in the low columns. -/
lemma deductionTerm_empty (τ τ' : Φ) (e : ℕ) :
    deductionTerm p κ N ∅ τ τ' e =
      min (heightOneColumns κ N τ / p ^ e : ℝ) (heightOneColumns κ N τ' + lowColumnCount κ N τ') +
        lowColumnCount κ N τ / p ^ e +
        min (lowBoxCount κ N τ / p ^ e : ℝ) (lowBoxCount κ N τ') := by
  simp only [deductionTerm, heightOneColumns, lowColumnCount, lowBoxCount, notMem_empty,
    not_false_eq_true, and_true, add_comm]

omit [Fintype Φ] in
/-- Marking the places of `marked` has the same effect on the deduction terms as removing their
columns of height one. -/
lemma deductionTerm_eraseHeightOne (marked : Finset Φ) (τ τ' : Φ) (e : ℕ) :
    deductionTerm p (eraseHeightOne κ marked) N ∅ τ τ' e = deductionTerm p κ N marked τ τ' e := by
  have h_one (σ : Φ) (h : ℕ) :
      (if h = 1 ∧ σ ∉ (∅ : Finset Φ) then eraseHeightOne κ marked σ h else 0) =
        if h = 1 ∧ σ ∉ marked then κ σ h else 0 := by grind [eraseHeightOne]
  have h_low (σ : Φ) (h : ℕ) : (if h = 1 then 0 else eraseHeightOne κ marked σ h) =
      if h = 1 then 0 else κ σ h := by grind [eraseHeightOne]
  simp only [deductionTerm, h_one, h_low]

omit [Fintype Φ] [DecidableEq Φ] in
/-- At each place `τ`, `boxesAt κ N τ` splits into columns of height one and boxes in low
columns. -/
lemma boxesAt_eq_add (τ : Φ) :
    (boxesAt κ N τ : ℝ) = heightOneColumns κ N τ + lowBoxCount κ N τ := by
  have h_split (h : ℕ) :
      h * κ τ h = (if h = 1 then κ τ h else 0) + h * if h = 1 then 0 else κ τ h := by grind
  simp only [boxesAt, heightOneColumns, lowBoxCount, ← Nat.cast_add, ← sum_add_distrib, ← h_split]

omit [DecidableEq Φ] in
/-- The number `boxes κ N` of boxes in the columns of height below `N` is the sum over the places
`τ` of `heightOneColumns κ N τ`, the columns of height one, and `lowBoxCount κ N τ`, the boxes in
the columns of other height below `N`. -/
lemma boxes_eq_sum :
    (boxes κ N : ℝ) = ∑ τ : Φ, (heightOneColumns κ N τ + lowBoxCount κ N τ : ℝ) := by
  simp_rw [← boxesAt_eq_add, boxes, boxesAt, Nat.cast_sum]

omit [Fintype Φ] in
/-- **Pointwise deduction identity (R10, `translated-pattern-transfer.md` eq. (9)).** For any place
`τ`, partner `τ'`, and exponent `e`, `(boxesAt κ N τ) / p ^ e - deductionTerm(τ, τ', e)` equals
`predictedTerm(τ, τ', e)`. -/
lemma boxesAt_div_pow_sub_deductionTerm (τ τ' : Φ) (e : ℕ) :
    (boxesAt κ N τ : ℝ) / p ^ e - deductionTerm p κ N ∅ τ τ' e = predictedTerm p κ N τ τ' e := by
  have h_posPart (u u' : ℝ) : (u - u')⁺ = u - min u u' := by
    rw [posPart_def, ← max_sub_sub_left, sub_self, max_comm]
  rw [boxesAt_eq_add, deductionTerm_empty, predictedTerm, sub_sub, h_posPart, h_posPart]
  ring

omit [Fintype Φ] in
lemma deductionTerm_empty_nonneg (τ τ' : Φ) (e : ℕ) : 0 ≤ deductionTerm p κ N ∅ τ τ' e := by
  rw [deductionTerm_empty]
  positivity

section ClassicalOn

open Classical

omit [Fintype Φ] in
/-- For any place `τ` and exit set `Sτ`, the deduction terms `e ↦ deductionTerm(τ, pr e τ, e)` on
`Sτ` are summable over `e : ℕ`. -/
lemma summable_deductionTerm_on [Fact p.Prime] (Sτ : Set ℕ) (τ : Φ) :
    Summable fun e : ℕ ↦ if e ∈ Sτ then deductionTerm p κ N ∅ τ (pr e τ) e else 0 := by
  have hp : (1 : ℝ) < p := mod_cast Nat.Prime.one_lt Fact.out
  let c : ℝ := heightOneColumns κ N τ + lowColumnCount κ N τ + lowBoxCount κ N τ
  refine ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)).mul_left c
    ).of_nonneg_of_le (fun e ↦ by split_ifs; exacts [deductionTerm_empty_nonneg p κ N τ _ e, le_rfl])
    fun e ↦ ?_
  split_ifs
  · rw [inv_pow, ← div_eq_mul_inv, deductionTerm_empty, add_div, add_div]
    gcongr <;> exact min_le_left _ _
  · positivity

omit [Fintype Φ] in
/-- For any bounded nonnegative weight `wt : ℕ → ℝ`, the positive-exponent weighted geometric sum
`∑_{e > 0} wt e * p⁻ᵉ` is summable. -/
lemma summable_mul_inv_pow_pos_weight [Fact p.Prime] {wt : ℕ → ℝ} {B : ℝ}
    (hwt_lo : ∀ e, 0 ≤ wt e) (hwt_hi : ∀ e, wt e ≤ B) :
    Summable fun e : ℕ ↦ if 0 < e then wt e * (p : ℝ)⁻¹ ^ e else 0 := by
  have hp : (1 : ℝ) < p := mod_cast Nat.Prime.one_lt Fact.out
  have hB : 0 ≤ B := (hwt_lo 0).trans (hwt_hi 0)
  exact ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)).mul_left B
    ).of_nonneg_of_le (fun e ↦ by split_ifs <;> positivity [hwt_lo e]) fun e ↦ by
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hwt_hi e) (by positivity)
    · positivity

omit [Fintype Φ] in
/-- For any bounded nonnegative weight `wt : ℕ → ℝ`, the weighted predicted terms are summable over
`e : ℕ`. -/
lemma summable_mul_predictedTerm_weight [Fact p.Prime] {wt : ℕ → ℝ} {B : ℝ}
    (hwt_lo : ∀ e, 0 ≤ wt e) (hwt_hi : ∀ e, wt e ≤ B) (τ : Φ) :
    Summable fun e : ℕ ↦ if 0 < e then wt e * predictedTerm p κ N τ (pr e τ) e else 0 := by
  have hB : 0 ≤ B := (hwt_lo 0).trans (hwt_hi 0)
  have h_ded : Summable fun e : ℕ ↦ if 0 < e then wt e * deductionTerm p κ N ∅ τ (pr e τ) e else 0 := by
    refine ((summable_deductionTerm_on p pr κ N Set.univ τ).mul_left B).of_nonneg_of_le
      (fun e ↦ by split_ifs; exacts [mul_nonneg (hwt_lo e) (deductionTerm_empty_nonneg p κ N τ _ e), le_rfl])
      fun e ↦ ?_
    simp only [Set.mem_univ, ↓reduceIte]
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hwt_hi e) (deductionTerm_empty_nonneg p κ N τ _ e)
    · exact mul_nonneg hB (deductionTerm_empty_nonneg p κ N τ _ e)
  have h_eq (e : ℕ) :
      (if 0 < e then wt e * predictedTerm p κ N τ (pr e τ) e else 0) =
        (boxesAt κ N τ : ℝ) * (if 0 < e then wt e * (p : ℝ)⁻¹ ^ e else 0) -
          (if 0 < e then wt e * deductionTerm p κ N ∅ τ (pr e τ) e else 0) := by
    split_ifs
    · rw [← boxesAt_div_pow_sub_deductionTerm p κ N τ (pr e τ) e, inv_pow, ← div_eq_mul_inv]
      ring
    · ring
  simp_rw [h_eq]
  exact ((summable_mul_inv_pow_pos_weight p hwt_lo hwt_hi).mul_left _).sub h_ded

omit [Fintype Φ] in
/-- For any place `τ` and exit set `Sτ`, the positive-exit geometric sum `∑_{e ∈ Sτ, e > 0} p⁻ᵉ`
is summable. -/
lemma summable_inv_pow_pos_on [Fact p.Prime] (Sτ : Set ℕ) :
    Summable fun e : ℕ ↦ if e ∈ Sτ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0 := by
  have hp : (1 : ℝ) < p := mod_cast Nat.Prime.one_lt Fact.out
  exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)).of_nonneg_of_le
    (fun e ↦ by split_ifs <;> positivity) fun e ↦ by split_ifs <;> [exact le_rfl; positivity]

omit [Fintype Φ] in
/-- For any place `τ` and exit set `Sτ`, the positive-exit predicted terms `predictedTerm` are
summable over `e : ℕ`. -/
lemma summable_predictedTerm_on [Fact p.Prime] (Sτ : Set ℕ) (τ : Φ) :
    Summable fun e : ℕ ↦ if e ∈ Sτ ∧ 0 < e then predictedTerm p κ N τ (pr e τ) e else 0 := by
  have h_eq (e : ℕ) :
      (if e ∈ Sτ ∧ 0 < e then predictedTerm p κ N τ (pr e τ) e else 0) =
        (boxesAt κ N τ : ℝ) * (if e ∈ Sτ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) +
          (if e = 0 then (if 0 ∈ Sτ then deductionTerm p κ N ∅ τ (pr 0 τ) 0 else 0) else 0) -
          (if e ∈ Sτ then deductionTerm p κ N ∅ τ (pr e τ) e else 0) := by
    obtain rfl | he := e.eq_zero_or_pos
    · simp
    · simp only [he, he.ne', and_true, ite_false, add_zero, mul_ite, mul_zero, inv_pow,
        ← div_eq_mul_inv]
      split_ifs
      · exact (boxesAt_div_pow_sub_deductionTerm p κ N τ (pr e τ) e).symm
      · ring
  simp_rw [h_eq]
  exact (((summable_inv_pow_pos_on p Sτ).mul_left _).add
    (summable_of_ne_finset_zero (s := {0}) fun e he ↦ by simp [Finset.mem_singleton.not.1 he])).sub
    (summable_deductionTerm_on p pr κ N Sτ τ)

/-- **Varying-radius deduction identity (R10, `translated-pattern-transfer.md` eq. (10)).** For any
per-place exit sets `S : Φ → Set ℕ`, valuation scale `vπ`, and partner map `pr`, with per-place rate
`γ τ = vπ * ∑'_{e ∈ S τ, e > 0} p⁻ᵉ`, the total deduction equals
`∑ τ, γ τ * boxesAt κ N τ - predictedDivisibilityOn p vπ S pr κ N`. -/
lemma mul_tsum_deductionTerm_eq_on [Fact p.Prime] (vπ : ℝ) (S : Φ → Set ℕ) :
    vπ * ∑ τ : Φ, ∑' e : ℕ, (if e ∈ S τ then deductionTerm p κ N ∅ τ (pr e τ) e else 0) =
      (∑ τ : Φ, (vπ * ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) * boxesAt κ N τ) -
        predictedDivisibilityOn p pr κ N vπ S := by
  have h_place (τ : Φ) :
      (∑' e : ℕ, if e ∈ S τ ∧ 0 < e then predictedTerm p κ N τ (pr e τ) e else 0) =
        (boxesAt κ N τ : ℝ) * (∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) +
          (if 0 ∈ S τ then deductionTerm p κ N ∅ τ (pr 0 τ) 0 else 0) -
          (∑' e : ℕ, if e ∈ S τ then deductionTerm p κ N ∅ τ (pr e τ) e else 0) := by
    have h_term (e : ℕ) :
        (if e ∈ S τ ∧ 0 < e then predictedTerm p κ N τ (pr e τ) e else 0) =
          (boxesAt κ N τ : ℝ) * (if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) +
            (if e = 0 then (if 0 ∈ S τ then deductionTerm p κ N ∅ τ (pr 0 τ) 0 else 0) else 0) -
            (if e ∈ S τ then deductionTerm p κ N ∅ τ (pr e τ) e else 0) := by
      obtain rfl | he := e.eq_zero_or_pos
      · simp
      · simp only [he, he.ne', and_true, ite_false, add_zero, mul_ite, mul_zero, inv_pow,
          ← div_eq_mul_inv]
        split_ifs
        · exact (boxesAt_div_pow_sub_deductionTerm p κ N τ (pr e τ) e).symm
        · ring
    have h_sum := (((summable_inv_pow_pos_on p (S τ)).hasSum.mul_left (boxesAt κ N τ : ℝ)).add
      (hasSum_ite_eq 0 (if 0 ∈ S τ then deductionTerm p κ N ∅ τ (pr 0 τ) 0 else 0))).sub
      (summable_deductionTerm_on p pr κ N (S τ) τ).hasSum
    rw [tsum_congr h_term, h_sum.tsum_eq]
  rw [predictedDivisibilityOn]
  simp_rw [h_place, sum_sub_distrib, sum_add_distrib, mul_sub, mul_add, mul_sum]
  have h_comm : ∑ τ : Φ, vπ * ((boxesAt κ N τ : ℝ) *
      ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) =
      ∑ τ : Φ, (vπ * ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) * boxesAt κ N τ :=
    sum_congr rfl fun τ _ ↦ by ring
  rw [h_comm]
  ring

/-- **Weighted deduction identity:** for any bounded nonnegative per-place exponent weights
`wt : Φ → ℕ → ℝ` and `e = 0` weights `w0 : Φ → ℝ` (including intrinsic `P.localWeight` profiles),
the total weighted deduction equals
`∑ τ, (∑'_{e > 0} wt τ e * p⁻ᵉ) * boxesAt κ N τ - predictedDivisibilityOnWeight p pr κ N wt w0`. -/
lemma mul_tsum_deductionTerm_eq_weight [Fact p.Prime] {wt : Φ → ℕ → ℝ} {w0 : Φ → ℝ} {B : ℝ}
    (hwt_lo : ∀ τ e, 0 ≤ wt τ e) (hwt_hi : ∀ τ e, wt τ e ≤ B) :
    (∑ τ : Φ, (w0 τ * deductionTerm p κ N ∅ τ (pr 0 τ) 0 +
        ∑' e : ℕ, if 0 < e then wt τ e * deductionTerm p κ N ∅ τ (pr e τ) e else 0)) =
      (∑ τ : Φ, (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) * boxesAt κ N τ) -
        predictedDivisibilityOnWeight p pr κ N wt w0 := by
  by_cases hne : Nonempty Φ
  · obtain ⟨τ₀⟩ := hne
    have hB : 0 ≤ B := (hwt_lo τ₀ 0).trans (hwt_hi τ₀ 0)
    have h_place (τ : Φ) :
        (∑' e : ℕ, if 0 < e then wt τ e * predictedTerm p κ N τ (pr e τ) e else 0) =
          (boxesAt κ N τ : ℝ) * (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) -
            (∑' e : ℕ, if 0 < e then wt τ e * deductionTerm p κ N ∅ τ (pr e τ) e else 0) := by
      have h_ded : Summable fun e : ℕ ↦
          if 0 < e then wt τ e * deductionTerm p κ N ∅ τ (pr e τ) e else 0 := by
        refine ((summable_deductionTerm_on p pr κ N Set.univ τ).mul_left B).of_nonneg_of_le
          (fun e ↦ by
            split_ifs
            exacts [mul_nonneg (hwt_lo τ e) (deductionTerm_empty_nonneg p κ N τ _ e), le_rfl])
          fun e ↦ ?_
        simp only [Set.mem_univ, ↓reduceIte]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (hwt_hi τ e) (deductionTerm_empty_nonneg p κ N τ _ e)
        · exact mul_nonneg hB (deductionTerm_empty_nonneg p κ N τ _ e)
      have h_term (e : ℕ) :
          (if 0 < e then wt τ e * predictedTerm p κ N τ (pr e τ) e else 0) =
            (boxesAt κ N τ : ℝ) * (if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) -
              (if 0 < e then wt τ e * deductionTerm p κ N ∅ τ (pr e τ) e else 0) := by
        split_ifs
        · rw [← boxesAt_div_pow_sub_deductionTerm p κ N τ (pr e τ) e, inv_pow, ← div_eq_mul_inv]
          ring
        · ring
      have h_sum := ((summable_mul_inv_pow_pos_weight p (hwt_lo τ) (hwt_hi τ)).hasSum.mul_left
        (boxesAt κ N τ : ℝ)).sub h_ded.hasSum
      rw [tsum_congr h_term, h_sum.tsum_eq]
    rw [predictedDivisibilityOnWeight]
    simp_rw [h_place, sum_sub_distrib, sum_add_distrib]
    have h_comm : ∑ τ : Φ, (boxesAt κ N τ : ℝ) *
        (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) =
        ∑ τ : Φ, (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) * boxesAt κ N τ :=
      sum_congr rfl fun τ _ ↦ mul_comm _ _
    rw [h_comm]
    ring
  · have : IsEmpty Φ := not_nonempty_iff.1 hne
    simp [predictedDivisibilityOnWeight, Finset.univ_eq_empty]

/-- **Cut-deduction bound with arbitrary bounded nonnegative weights** (generalising
`mul_sum_deductionTerm_le_on` to `predictedDivisibilityOnWeight` and intrinsic `P.localWeight`). -/
lemma mul_sum_deductionTerm_le_weight [Fact p.Prime] {wt : Φ → ℕ → ℝ} {w0 : Φ → ℝ} {B : ℝ}
    (hwt_lo : ∀ τ e, 0 ≤ wt τ e) (hwt_hi : ∀ τ e, wt τ e ≤ B) (marked : Finset Φ) (e₀ : ℕ) :
    (∑ τ : Φ, (w0 τ * deductionTerm p κ N marked τ (pr 0 τ) 0 +
        ∑ e ∈ Iic e₀ with 0 < e, wt τ e * deductionTerm p κ N marked τ (pr e τ) e)) ≤
      (∑ τ : Φ, (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) *
        boxesAt (eraseHeightOne κ marked) N τ) -
      predictedDivisibilityOnWeight p pr (eraseHeightOne κ marked) N wt w0 := by
  by_cases hne : Nonempty Φ
  · obtain ⟨τ₀⟩ := hne
    have hB : 0 ≤ B := (hwt_lo τ₀ 0).trans (hwt_hi τ₀ 0)
    rw [← mul_tsum_deductionTerm_eq_weight p pr (eraseHeightOne κ marked) N hwt_lo hwt_hi]
    refine sum_le_sum fun τ _ ↦ add_le_add (le_of_eq (by rw [deductionTerm_eraseHeightOne])) ?_
    have h_ded : Summable fun e : ℕ ↦
        if 0 < e then wt τ e * deductionTerm p (eraseHeightOne κ marked) N ∅ τ (pr e τ) e else 0 := by
      refine ((summable_deductionTerm_on p pr (eraseHeightOne κ marked) N Set.univ τ).mul_left
        B).of_nonneg_of_le
        (fun e ↦ by
          split_ifs
          exacts [mul_nonneg (hwt_lo τ e) (deductionTerm_empty_nonneg p _ N τ _ e), le_rfl])
        fun e ↦ ?_
      simp only [Set.mem_univ, ↓reduceIte]
      split_ifs
      · exact mul_le_mul_of_nonneg_right (hwt_hi τ e) (deductionTerm_empty_nonneg p _ N τ _ e)
      · exact mul_nonneg hB (deductionTerm_empty_nonneg p _ N τ _ e)
    calc
      _ = ∑ e ∈ Iic e₀, if 0 < e then
            wt τ e * deductionTerm p (eraseHeightOne κ marked) N ∅ τ (pr e τ) e else 0 := by
        simp only [sum_filter, deductionTerm_eraseHeightOne]
      _ ≤ _ := h_ded.sum_le_tsum (Iic e₀) fun e _ ↦ by
        split_ifs
        exacts [mul_nonneg (hwt_lo τ e) (deductionTerm_empty_nonneg p _ N τ _ e), le_rfl]
  · have : IsEmpty Φ := not_nonempty_iff.1 hne
    simp [predictedDivisibilityOnWeight, Finset.univ_eq_empty]

/-- **Cut-deduction bound with varying radii and marked places (R10 eq. (10)).** For `0 ≤ vπ`, any
per-place exit sets `S : Φ → Set ℕ`, marked places `marked`, and cutoff `e₀`, the cut deduction
is bounded above by `∑ τ, γ τ * boxesAt κ° N τ - predictedDivisibilityOn p pr κ° N vπ S`, where
`κ° = eraseHeightOne κ marked`. Indicator specialization of `mul_sum_deductionTerm_le_weight`. -/
lemma mul_sum_deductionTerm_le_on [Fact p.Prime] {vπ : ℝ} (hvπ : 0 ≤ vπ) (S : Φ → Set ℕ)
    (marked : Finset Φ) (e₀ : ℕ) :
    vπ * ∑ τ : Φ, ∑ e ∈ Iic e₀ with e ∈ S τ, deductionTerm p κ N marked τ (pr e τ) e ≤
      (∑ τ : Φ, (vπ * ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) *
        boxesAt (eraseHeightOne κ marked) N τ) -
      predictedDivisibilityOn p pr (eraseHeightOne κ marked) N vπ S := by
  let wt : Φ → ℕ → ℝ := fun τ e ↦ if e ∈ S τ then vπ else 0
  let w0 : Φ → ℝ := fun τ ↦ if 0 ∈ S τ then vπ else 0
  have h_wt_lo (τ : Φ) (e : ℕ) : 0 ≤ wt τ e := by dsimp [wt]; split_ifs <;> linarith
  have h_wt_hi (τ : Φ) (e : ℕ) : wt τ e ≤ vπ := by dsimp [wt]; split_ifs <;> linarith
  have h_w := mul_sum_deductionTerm_le_weight p pr κ N (wt := wt) (w0 := w0) h_wt_lo h_wt_hi marked e₀
  have h_lhs :
      vπ * ∑ τ : Φ, ∑ e ∈ Iic e₀ with e ∈ S τ, deductionTerm p κ N marked τ (pr e τ) e =
        ∑ τ : Φ, (w0 τ * deductionTerm p κ N marked τ (pr 0 τ) 0 +
          ∑ e ∈ Iic e₀ with 0 < e, wt τ e * deductionTerm p κ N marked τ (pr e τ) e) := by
    rw [mul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [mul_sum, sum_filter, sum_filter]
    have h0 : (0 : ℕ) ∈ Iic e₀ := mem_Iic.2 (Nat.zero_le e₀)
    rw [← add_sum_erase _ _ h0, ← add_sum_erase (s := Iic e₀) (f := fun e ↦ if 0 < e then wt τ e * deductionTerm p κ N marked τ (pr e τ) e else 0) h0]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    congr 1
    · dsimp [w0]; split_ifs <;> ring
    · refine sum_congr rfl fun e he ↦ ?_
      have he_pos : 0 < e := Nat.pos_of_ne_zero (ne_of_mem_erase he)
      simp only [he_pos, ↓reduceIte, wt]
      split_ifs <;> ring
  have h_gamma (τ : Φ) :
      (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) =
        vπ * ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun e ↦ ?_
    dsimp [wt]
    by_cases h1 : e ∈ S τ <;> by_cases h2 : 0 < e <;> simp [h1, h2]
  have h_pred :
      predictedDivisibilityOnWeight p pr (eraseHeightOne κ marked) N wt w0 =
        predictedDivisibilityOn p pr (eraseHeightOne κ marked) N vπ S := by
    rw [predictedDivisibilityOnWeight, predictedDivisibilityOn, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun τ _ ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun e ↦ ?_
      dsimp [wt]
      by_cases h1 : e ∈ S τ <;> by_cases h2 : 0 < e <;> simp [h1, h2]
    · refine sum_congr rfl fun τ _ ↦ ?_
      dsimp [w0]; split_ifs <;> ring
  rw [h_lhs, ← h_pred]
  simpa only [h_gamma] using h_w

end ClassicalOn

end Predicted

section SourceExitsCount

variable {p : ℕ} [Fact p.Prime] {Φ n n' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype n'] {κ : Φ → ℕ → ℕ} {ϖ : Φ → ℂ_[p]} {κc : ℂ_[p]}
  {l : Φ → ℕ → ℕ → valRingCp p} {F : MvPowerSeries (Φ × n' × n) ℂ_[p]}

open Classical in
/-- **Varying-rate pattern count with charges (R10, `translated-pattern-transfer.md` eq. (11)).**
Given a series `F` with `HasPatternForm (CouplingPattern.ofSourceExits S pr) ϖ κc l F` (one label
per native source `τ : Φ`), per-place scales `ϖ τ` of valuation `ρ τ` satisfying
`1 / (p - 1) - ρ τ = vπ * ∑'_{e ∈ S τ, e > 0} p⁻ᵉ`, divisor `π ∣ p` with `‖π‖ = p ^ (-vπ)` and
`‖κc * π‖ ≤ p ^ (-1 / (p - 1))`, and charges `w` covering exempt pairs on `S τ` for occurring
heights, the valuation of `jet F` along `minorProd i' y` plus `fillingCharge w i'` is at least
`predictedDivisibilityOn p pr (eraseHeightOne κ marked) N vπ S` plus the native erased-box gain
`∑ τ, (1 / (p - 1) - ρ τ) * (boxesAt κ N τ - boxesAt (eraseHeightOne κ marked) N τ)`, less
`card Φ * N ^ 3 * (1 + log_p max (B, 1))`. This explicitly retains any long-row collision terms
inside `predictedDivisibilityOn`. -/
theorem norm_jet_minorProd_le_of_sourceExits_charges [DecidableEq n'] {S : Φ → Set ℕ}
    {pr : ℕ → Φ → Φ} {π : valRingCp p} (hπ_dvd : π ∣ p) {vπ : ℝ} (hvπ : 0 ≤ vπ)
    (hπ : ‖(π : ℂ_[p])‖ = p ^ (-vπ)) (hκ : ‖κc * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {ρ : Φ → ℝ} (hϖ : ∀ τ : Φ, ‖ϖ τ‖ = p ^ (-ρ τ))
    (h_rate : ∀ τ : Φ,
      1 / ((p : ℝ) - 1) - ρ τ = vπ * ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0)
    (hF : HasPatternForm (CouplingPattern.ofSourceExits S pr) ϖ κc l F)
    (marked : Finset Φ) (w : Φ → ℕ → n' → ℕ)
    (hw : ∀ (τ : Φ) (e : ℕ), e ∈ S τ → ∀ (h : ℕ) (b : n'),
      κ τ 1 ≠ 0 → κ (pr e τ) h ≠ 0 → τ ∈ marked ∨ h = 1 ∧ pr e τ ∈ marked →
        w τ 1 b ≠ 0 ∨ w (pr e τ) h b ≠ 0)
    (i' : WeylIndex n' κ) (y : Φ → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    ‖jet ℂ_[p] (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' -
        (predictedDivisibilityOn p pr (eraseHeightOne κ marked) N vπ S +
          ∑ τ : Φ, (1 / ((p : ℝ) - 1) - ρ τ) *
            ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ marked) N τ) -
          polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
  classical
  intro N
  set B : ℕ := boxes κ N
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
  have h_cut := CouplingPattern.norm_jet_minorProd_le_of_charges_cut
    (𝔓 := CouplingPattern.ofSourceExits S pr) (κ := κ) hπ_dvd hπ hκ hϖ hF marked w' hw' i' y
  have h_ded :
      ∑ r : Φ, ∑ e ∈ Iic (p.log B),
          ∑ τ ∈ (CouplingPattern.ofSourceExits S pr).dom r e,
            deductionTerm p κ N marked τ ((CouplingPattern.ofSourceExits S pr).pr r e τ) e =
        ∑ τ : Φ, ∑ e ∈ Iic (p.log B) with e ∈ S τ,
          deductionTerm p κ N marked τ (pr e τ) e := by
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [sum_filter]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [CouplingPattern.ofSourceExits]
    split_ifs <;> simp
  have h_mul_le := mul_sum_deductionTerm_le_on p pr κ N hvπ S marked (p.log B)
  have h_split :
      (∑ τ : Φ, (1 / ((p : ℝ) - 1) - ρ τ) * (boxesAt κ N τ : ℝ)) -
        (∑ τ : Φ, (vπ * ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) *
          (boxesAt (eraseHeightOne κ marked) N τ : ℝ)) =
      ∑ τ : Φ, (1 / ((p : ℝ) - 1) - ρ τ) *
        ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ marked) N τ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [← h_rate τ]
    ring
  refine h_cut.trans (Real.rpow_le_rpow_of_exponent_le (mod_cast Nat.Prime.one_le Fact.out) ?_)
  rw [fillingCharge_congr (w := w') (fun τ h b h_occurs ↦ ite_eq_right h_occurs) i']
  dsimp only [N, B] at h_ded h_mul_le h_split ⊢
  rw [h_ded]
  linarith [h_mul_le, h_split]

end SourceExitsCount

section AuxPrimeCount

/-- **Auxiliary-prime non-self-conjugacy congruence (R13 `auxiliary-upper-assembly.md` §1 eq. (1)).**
For any modulus `q₀` with `4 ∣ q₀` and `0 < q₀` and any degree `n : ℕ` (odd or even), if
`P ≡ (q₀ / 2 - 1) ^ n [MOD q₀]` then `(P : ZMod q₀) ^ t ≠ -1` for every `t : ℕ` (including `t = 0`).
In particular, at `P = Norm_{k/ℚ}(δ)` with `δ ≡ q₀/2 - 1 (mod q₀ 𝓞_k)`, no local prime of
`E = F(μ_Q)` above `P` is self-conjugate and no eligible pair at any displacement `t ≥ 0` is
`A`–`A` or `B`–`B`. -/
lemma pow_ne_neg_one_zmod_of_eq_half_sub_one {q₀ n P : ℕ} (hq₀_pos : 0 < q₀) (h4 : 4 ∣ q₀)
    (hP : (P : ZMod q₀) = ((q₀ / 2 - 1 : ℕ) : ZMod q₀) ^ n) (t : ℕ) :
    (P : ZMod q₀) ^ t ≠ -1 := by
  have : NeZero q₀ := ⟨hq₀_pos.ne'⟩
  obtain ⟨m, rfl⟩ := h4
  have hm_pos : 0 < m := by omega
  have h2m : 4 * m / 2 = 2 * m := by omega
  set a : ZMod (4 * m) := ((2 * m : ℕ) : ZMod (4 * m))
  set u : ZMod (4 * m) := ((4 * m / 2 - 1 : ℕ) : ZMod (4 * m))
  have hu_eq : u = a - 1 := by
    have h1 : 1 ≤ 2 * m := by omega
    rw [show u = ((2 * m - 1 : ℕ) : ZMod (4 * m)) by simp only [u, h2m],
      Nat.cast_sub h1, Nat.cast_one]
  have h2a : 2 * a = 0 := by
    have h_eq : (2 : ZMod (4 * m)) * a = ((4 * m : ℕ) : ZMod (4 * m)) := by
      simp only [a]
      push_cast
      ring
    rw [h_eq, ZMod.natCast_self]
  have ha2 : a ^ 2 = 0 := by
    have h_eq : a ^ 2 = ((4 * m : ℕ) : ZMod (4 * m)) * (m : ZMod (4 * m)) := by
      simp only [a]
      push_cast
      ring
    rw [h_eq, ZMod.natCast_self, zero_mul]
  have hu2 : u ^ 2 = 1 := by
    rw [hu_eq]
    calc (a - 1) ^ 2 = a ^ 2 - 2 * a + 1 := by ring
      _ = 1 := by rw [ha2, h2a, sub_zero, zero_add]
  have h_pow_cases (k : ℕ) : u ^ k = 1 ∨ u ^ k = u := by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · left
      rw [← two_mul, pow_mul, hu2, one_pow]
    · right
      rw [pow_succ, pow_mul, hu2, one_pow, one_mul]
  have h1_ne : (1 : ZMod (4 * m)) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod (4 * m)) = 0 := by
      have : (1 : ZMod (4 * m)) + 1 = 0 := by rw [← sub_neg_eq_add, ← h, sub_self]
      simpa [one_add_one_eq_two] using this
    have hdvd : 4 * m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (4 * m)).mp h2
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hu_ne : u ≠ -1 := by
    intro h
    have ha0 : a = 0 := by
      rw [hu_eq, sub_eq_iff_eq_add] at h
      simpa using h
    have hdvd : 4 * m ∣ 2 * m := (ZMod.natCast_eq_zero_iff (2 * m) (4 * m)).mp ha0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  rw [hP, ← pow_mul]
  rcases h_pow_cases (n * t) with h | h <;> rw [h]
  exacts [h1_ne, hu_ne]

/-- **Per-pair Schur deduction bound at the auxiliary prime (R13 `auxiliary-upper-assembly.md` §3
eqs. (7)–(8)).** For any prime `p`, height profile `κ`, rank `N`, sets `A B : Finset Φ`, parameters
`0 ≤ o ≤ b`, `0 ≤ k_r`, `0 ≤ H` with height-1 columns supported on `A` and low columns/boxes
bounded by `(if σ ∈ B then b else o) + H` and `k_r * (if σ ∈ B then b else o) + H`, every pair
`(τ, τ')` that is neither `A`–`A` nor `B`–`B` satisfies at EVERY displacement `t : ℕ` (including
`t = 0`):
`deductionTerm p κ N ∅ τ τ' t ≤ 2 * b + k_r * o + 3 * H`. -/
lemma deductionTerm_empty_le_of_disjoint {p N : ℕ} [Fact p.Prime] {Φ : Type} [DecidableEq Φ]
    {κ : Φ → ℕ → ℕ} {A B : Finset Φ} {o b k_r H : ℝ}
    (ho : 0 ≤ o) (hob : o ≤ b) (hH : 0 ≤ H)
    (hL : ∀ σ : Φ, σ ∉ A → heightOneColumns κ N σ = 0)
    (hC : ∀ σ : Φ, (lowColumnCount κ N σ : ℝ) ≤ (if σ ∈ B then b else o) + H)
    (hD : ∀ σ : Φ, (lowBoxCount κ N σ : ℝ) ≤ k_r * (if σ ∈ B then b else o) + H)
    {τ τ' : Φ} (hAA : ¬(τ ∈ A ∧ τ' ∈ A)) (hBB : ¬(τ ∈ B ∧ τ' ∈ B)) (t : ℕ) :
    deductionTerm p κ N ∅ τ τ' t ≤ 2 * b + k_r * o + 3 * H := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ t :=
    one_le_pow₀ (mod_cast (Fact.out : p.Prime).one_le)
  have hC_le (σ : Φ) : (lowColumnCount κ N σ : ℝ) ≤ b + H := by
    refine (hC σ).trans ?_
    split_ifs <;> linarith
  have h1 : min ((heightOneColumns κ N τ : ℝ) / (p : ℝ) ^ t)
      ((heightOneColumns κ N τ' : ℝ) + (lowColumnCount κ N τ' : ℝ)) ≤ b + H := by
    by_cases hτA : τ ∈ A
    · have hτ'A : τ' ∉ A := fun h' ↦ hAA ⟨hτA, h'⟩
      refine (min_le_right _ _).trans ?_
      rw [hL τ' hτ'A, Nat.cast_zero, zero_add]
      exact hC_le τ'
    · refine (min_le_left _ _).trans ?_
      rw [hL τ hτA, Nat.cast_zero, zero_div]
      linarith
  have h2 : (lowColumnCount κ N τ : ℝ) / (p : ℝ) ^ t ≤ b + H :=
    (div_le_self (Nat.cast_nonneg _) hp1).trans (hC_le τ)
  have h3 : min ((lowBoxCount κ N τ : ℝ) / (p : ℝ) ^ t) (lowBoxCount κ N τ' : ℝ) ≤
      k_r * o + H := by
    by_cases hτB : τ ∈ B
    · have hτ'B : τ' ∉ B := fun h' ↦ hBB ⟨hτB, h'⟩
      refine (min_le_right _ _).trans ?_
      simpa [hτ'B] using hD τ'
    · refine (min_le_left _ _).trans ((div_le_self (Nat.cast_nonneg _) hp1).trans ?_)
      simpa [hτB] using hD τ
  rw [deductionTerm_empty]
  linarith

variable {p : ℕ} [Fact p.Prime] {Φ n n' L : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype n'] [Fintype L] {κ : Φ → ℕ → ℕ} {𝔓 : PairPattern p L Φ} {ϖ : Φ → ℂ_[p]} {κc : ℂ_[p]}
  {l : L → ℕ → ℕ → valRingCp p} {F : MvPowerSeries (Φ × n' × n) ℂ_[p]}

/-- **Auxiliary-prime common-modulus-`P` coarse Schur upper-gain bound (R13
`auxiliary-upper-assembly.md` §3 eqs. (7)–(11)).** Given a series `F` with common-modulus-`p`
`HasPairForm 𝔓 ϖ κc l F` (`‖κc * p‖ ≤ p ^ (-1 / (p - 1))`, `e = 0` bilinear pairs included) where:
* every pair `(τ, τ') ∈ 𝔓.pairs r t` (`0 ≤ t ≤ ⌊log_p B⌋`) avoids `A`–`A` and `B`–`B`,
* every place `τ` has at most `2` partners in `𝔓.pairs r t` (matching local ramification
  `e_w ∈ {1, 2}`),
* height-1 columns are supported on `A`, and low columns/boxes satisfy the discrepancy bounds
  `C_σ ≤ w_σ + H`, `D_σ ≤ k_r w_σ + H` (`w_σ ∈ {o, b}`),

the jet of `F` along `minorProd i' y` satisfies (with zero erasures and zero charges)
`v_p(jet F) ≥ ∑ τ, (1 / (p - 1) - ρ τ) * boxesAt κ N τ - E_edge` with explicit error
`E_edge = f * (⌊log_p B⌋ + 1) * (|L| * (4 b + 2 k_r o + 6 H) + N ^ 3)`.
For one common-modulus label (`|L| = 1`) summed over `m` edges, this is literally R13 eq. (9):
`E_* = m * f * T * (4 b + 2 k_r o + 6 H + N ^ 3)`. -/
theorem PairPattern.norm_jet_minorProd_le_auxPrime_coarse [DecidableEq n']
    (hκ : ‖κc * (p : valRingCp p)‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {ρ : Φ → ℝ} (hϖ : ∀ τ : Φ, ‖ϖ τ‖ = p ^ (-ρ τ))
    (hF : HasPairForm 𝔓 ϖ κc l F)
    {A B_set : Finset Φ} {o b k_r H : ℝ}
    (ho : 0 ≤ o) (hob : o ≤ b) (hkr : 0 ≤ k_r) (hH : 0 ≤ H)
    (hL : ∀ σ : Φ, σ ∉ A → heightOneColumns κ (card n') σ = 0)
    (hC : ∀ σ : Φ, (lowColumnCount κ (card n') σ : ℝ) ≤ (if σ ∈ B_set then b else o) + H)
    (hD : ∀ σ : Φ, (lowBoxCount κ (card n') σ : ℝ) ≤ k_r * (if σ ∈ B_set then b else o) + H)
    (h_disj : ∀ (r : L) (t : ℕ), t ≤ p.log (boxes κ (card n')) → ∀ x ∈ 𝔓.pairs r t,
      ¬(x.1 ∈ A ∧ x.2 ∈ A) ∧ ¬(x.1 ∈ B_set ∧ x.2 ∈ B_set))
    (h_deg : ∀ (r : L) (t : ℕ), t ≤ p.log (boxes κ (card n')) → ∀ τ : Φ,
      ((𝔓.pairs r t).filter fun x ↦ x.1 = τ).card ≤ 2)
    (i' : WeylIndex n' κ) (y : Φ → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖jet ℂ_[p] (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (-(∑ τ : Φ, (1 / ((p : ℝ) - 1) - ρ τ) * boxesAt κ N τ -
        (card Φ : ℝ) * (p.log B + 1) *
          ((card L : ℝ) * (4 * b + 2 * k_r * o + 6 * H) + (N : ℝ) ^ 3)) : ℝ) := by
  intro N B
  have hp_norm : ‖((p : valRingCp p) : ℂ_[p])‖ = (p : ℝ) ^ (-(1 : ℝ)) := by
    rw [Subring.coe_natCast, norm_p_eq_inv, Real.rpow_neg_one]
  have h_cut := PairPattern.norm_jet_minorProd_le_of_charges_cut (𝔓 := 𝔓) (κ := κ)
    (dvd_refl (p : valRingCp p)) hp_norm hκ hϖ hF ∅ 0
    (fun _ _ _ _ _ _ h_ex ↦ by simp at h_ex) i' y
  have h_card_pairs (r : L) (t : ℕ) (ht : t ≤ p.log B) :
      (𝔓.pairs r t).card ≤ 2 * card Φ := by
    have h_part : (𝔓.pairs r t).card =
        ∑ τ : Φ, ((𝔓.pairs r t).filter fun x ↦ x.1 = τ).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp
      · intro τ₁ _ τ₂ _ hne
        exact Finset.disjoint_left.2 fun x hx₁ hx₂ ↦
          hne ((Finset.mem_filter.1 hx₁).2.symm.trans (Finset.mem_filter.1 hx₂).2)
    rw [h_part]
    calc ∑ τ : Φ, ((𝔓.pairs r t).filter fun x ↦ x.1 = τ).card
        ≤ ∑ _τ : Φ, 2 := Finset.sum_le_sum fun τ _ ↦ h_deg r t ht τ
      _ = 2 * card Φ := by simp [mul_comm]
  have h_bound_nonneg : 0 ≤ 2 * b + k_r * o + 3 * H := by
    have : 0 ≤ k_r * o := mul_nonneg hkr ho
    linarith
  have h_ded :
      ∑ r : L, ∑ t ∈ Iic (p.log B), ∑ x ∈ 𝔓.pairs r t, deductionTerm p κ N ∅ x.1 x.2 t ≤
        (card Φ : ℝ) * (p.log B + 1) * ((card L : ℝ) * (4 * b + 2 * k_r * o + 6 * H)) := by
    calc ∑ r : L, ∑ t ∈ Iic (p.log B), ∑ x ∈ 𝔓.pairs r t, deductionTerm p κ N ∅ x.1 x.2 t
        ≤ ∑ r : L, ∑ t ∈ Iic (p.log B), ∑ _x ∈ 𝔓.pairs r t, (2 * b + k_r * o + 3 * H) :=
          sum_le_sum fun r _ ↦ sum_le_sum fun t ht ↦ sum_le_sum fun x hx ↦
            deductionTerm_empty_le_of_disjoint ho hob hH hL hC hD
              (h_disj r t (mem_Iic.1 ht) x hx).1 (h_disj r t (mem_Iic.1 ht) x hx).2 t
      _ ≤ ∑ _r : L, ∑ _t ∈ Iic (p.log B), ((2 * card Φ : ℕ) : ℝ) * (2 * b + k_r * o + 3 * H) := by
          refine sum_le_sum fun r _ ↦ sum_le_sum fun t ht ↦ ?_
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (mod_cast h_card_pairs r t (mem_Iic.1 ht)) h_bound_nonneg
      _ = (card Φ : ℝ) * (p.log B + 1) * ((card L : ℝ) * (4 * b + 2 * k_r * o + 6 * H)) := by
          simp only [sum_const, card_univ, Nat.card_Iic, nsmul_eq_mul, Nat.cast_mul,
            Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
          ring
  have h_loss_le : polyDigitSumLoss p (columnDetProd ℤ i') ≤
      (card Φ : ℝ) * (N : ℝ) ^ 3 * (p.log B + 1) :=
    (polyDigitSumLoss_columnDetProd_le_diagramDigitSumLoss i').trans (diagramDigitSumLoss_le κ N)
  refine h_cut.trans (Real.rpow_le_rpow_of_exponent_le (mod_cast Nat.Prime.one_le Fact.out) ?_)
  rw [fillingCharge_zero, Nat.cast_zero, zero_sub]
  dsimp only [N, B] at h_ded h_loss_le ⊢
  linarith [h_ded, h_loss_le]

end AuxPrimeCount

namespace Parameters
variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  (P : Parameters kBase) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p] {n n' : Type} [Fintype n]
  [Fintype n'] {κ : P.Φ s → ℕ → ℕ} {ϖ : ℂ_[p]} {l : ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (P.Φ s × n' × n) ℂ_[p]}

open Classical in
/-- The count with charges, with the deduction cut at `⌊log_p B⌋`, for an arbitrary coupling
exponent set `I : Set ℕ`, divisor `π ∣ p` with `‖π‖ = p ^ (-vπ)`, and scale `ϖ` with
`‖ϖ‖ = p ^ (-ρ)` and `‖ϖ ^ (p + 1) / p * π‖ ≤ p ^ (-1 / (p - 1))` (host-general: zero `chiK P.d`,
zero `partnerExponents P.d`, zero `piPrimeValuation P.d`). -/
theorem norm_jet_minorProd_le_of_isChargeExponent [DecidableEq n'] {I : Set ℕ}
    {π : valRingCp p} (hπ_dvd : π ∣ (p : valRingCp p)) {vπ ρ : ℝ}
    (hπ : ‖(π : ℂ_[p])‖ = (p : ℝ) ^ (-vπ))
    (hκ : ‖ϖ ^ (p + 1) / (p : ℂ_[p]) * (π : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ))
    (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-ρ))
    (hF : HasNormalForm I (P.partner s p) ϖ l F)
    (marked : Finset (P.Φ s)) (w : P.Φ s → ℕ → n' → ℕ)
    (hw : ∀ e ∈ I, IsChargeExponent (P.partner s p e) marked w)
    (i' : WeylIndex n' κ) (y : P.Φ s → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' - ((1 / ((p : ℝ) - 1) - ρ) * B -
        vπ * ∑ e ≤ p.log B with e ∈ I,
          ∑ τ : P.Φ s, deductionTerm p κ N marked τ (P.partner s p e τ) e -
        polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
  intro N B
  have h_dom (e : ℕ) : (CouplingPattern.ofPartner I (P.partner s p)).dom () e =
      if e ∈ I then univ else ∅ := by
    by_cases he : e ∈ I <;> simp [CouplingPattern.ofPartner, he]
  have h := CouplingPattern.norm_jet_minorProd_le_of_charges_cut
    (𝔓 := CouplingPattern.ofPartner I (P.partner s p)) (κ := κ)
    hπ_dvd hπ hκ (ρ := fun _ ↦ ρ) (fun _ ↦ hϖ) (hasPatternForm_ofPartner_iff.2 hF) marked w
    (fun _ e τ hτ h b h_ex ↦ by
      have he : e ∈ I := by
        by_contra he
        simp [h_dom, he] at hτ
      exact hw e he τ h b h_ex) i' y
  have h_gain : ∑ τ : P.Φ s, (1 / ((p : ℝ) - 1) - ρ) * (boxesAt κ N τ : ℝ) =
      (1 / ((p : ℝ) - 1) - ρ) * B := by
    rw [← mul_sum, show B = ∑ τ : P.Φ s, boxesAt κ N τ from rfl]
    push_cast
    rfl
  have h_ded : ∑ r : Unit, ∑ e ∈ Iic (p.log B),
      ∑ τ ∈ (CouplingPattern.ofPartner I (P.partner s p)).dom r e,
        deductionTerm p κ N marked τ
          ((CouplingPattern.ofPartner I (P.partner s p)).pr r e τ) e =
      ∑ e ≤ p.log B with e ∈ I,
        ∑ τ : P.Φ s, deductionTerm p κ N marked τ (P.partner s p e τ) e := by
    rw [Fintype.sum_unique, sum_filter]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [h_dom]
    split_ifs <;> simp [CouplingPattern.ofPartner]
  simp only [] at h
  rw [h_gain, h_ded] at h
  exact h

open Classical in
/-- **The count with charges** for an arbitrary coupling exponent set `I : Set ℕ` and matching rate
`1 / (p - 1) - ρ = vπ * ∑'_{e ∈ I, e > 0} p⁻ᵉ`, using `predictedDivisibilityOn` and the exact
Legendre digit-sum loss `polyDigitSumLoss p (columnDetProd ℤ i')` (host-general: zero `chiK P.d`). -/
theorem norm_jet_minorProd_le_of_charges [DecidableEq n'] {I : Set ℕ}
    {π : valRingCp p} (hπ_dvd : π ∣ (p : valRingCp p)) {vπ ρ : ℝ} (hvπ : 0 ≤ vπ)
    (hπ : ‖(π : ℂ_[p])‖ = (p : ℝ) ^ (-vπ))
    (hκ : ‖ϖ ^ (p + 1) / (p : ℂ_[p]) * (π : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ))
    (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-ρ))
    (h_rate : 1 / ((p : ℝ) - 1) - ρ = vπ * ∑' e : ℕ, if e ∈ I ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0)
    (hF : HasNormalForm I (P.partner s p) ϖ l F)
    (marked : Finset (P.Φ s)) (w : P.Φ s → ℕ → n' → ℕ)
    (hw : ∀ e ∈ I, ∀ (τ : P.Φ s) (h : ℕ) (b : n'),
      κ τ 1 ≠ 0 → κ (P.partner s p e τ) h ≠ 0 → τ ∈ marked ∨ h = 1 ∧ P.partner s p e τ ∈ marked →
        w τ 1 b ≠ 0 ∨ w (P.partner s p e τ) h b ≠ 0)
    (i' : WeylIndex n' κ) (y : P.Φ s → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' -
        (predictedDivisibilityOn p (P.partner s p) (eraseHeightOne κ marked) N vπ (fun _ ↦ I) +
          (1 / ((p : ℝ) - 1) - ρ) * (B - boxes (eraseHeightOne κ marked) N) -
          polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
  intro N B
  let w' (τ : P.Φ s) (h : ℕ) (b : n') : ℕ := if κ τ h = 0 then 1 else w τ h b
  have hw' (e : ℕ) (he : e ∈ I) :
      IsChargeExponent (P.partner s p e) marked w' := fun τ h b h_exempt ↦ by grind [hw e he τ h b]
  refine (P.norm_jet_minorProd_le_of_isChargeExponent s hπ_dvd hπ hκ hϖ hF marked w' hw' i' y).trans
    (Real.rpow_le_rpow_of_exponent_le (mod_cast Nat.Prime.one_le Fact.out) ?_)
  rw [fillingCharge_congr (w := w') (fun τ h b h_occurs ↦ ite_eq_right h_occurs) i']
  have h_le := mul_sum_deductionTerm_le_on p (P.partner s p) κ N hvπ (fun _ ↦ I) marked (p.log B)
  have h_swap :
      (∑ e ≤ p.log B with e ∈ I, ∑ τ : P.Φ s, deductionTerm p κ N marked τ (P.partner s p e τ) e) =
        ∑ τ : P.Φ s, ∑ e ∈ Iic (p.log B) with e ∈ I,
          deductionTerm p κ N marked τ (P.partner s p e τ) e := sum_comm
  have h_box :
      (∑ τ : P.Φ s, (vπ * ∑' e : ℕ, if e ∈ I ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) *
          (boxesAt (eraseHeightOne κ marked) N τ : ℝ)) =
        (1 / ((p : ℝ) - 1) - ρ) * boxes (eraseHeightOne κ marked) N := by
    rw [← h_rate, ← mul_sum, ← Nat.cast_sum]
    rfl
  rw [h_box] at h_le
  rw [h_swap]
  linarith

open Classical in
/-- **The count** for an arbitrary coupling exponent set `I : Set ℕ` with no marked places and zero
charges, using `predictedDivisibilityOn` and the exact Legendre digit-sum loss
`polyDigitSumLoss p (columnDetProd ℤ i')` (host-general: zero `chiK P.d`). -/
theorem norm_jet_minorProd_le_of_hasNormalForm [DecidableEq n'] {I : Set ℕ}
    {π : valRingCp p} (hπ_dvd : π ∣ (p : valRingCp p)) {vπ ρ : ℝ} (hvπ : 0 ≤ vπ)
    (hπ : ‖(π : ℂ_[p])‖ = (p : ℝ) ^ (-vπ))
    (hκ : ‖ϖ ^ (p + 1) / (p : ℂ_[p]) * (π : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ))
    (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-ρ))
    (h_rate : 1 / ((p : ℝ) - 1) - ρ = vπ * ∑' e : ℕ, if e ∈ I ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0)
    (hF : HasNormalForm I (P.partner s p) ϖ l F)
    (i' : WeylIndex n' κ) (y : P.Φ s → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (-(predictedDivisibilityOn p (P.partner s p) κ N vπ (fun _ ↦ I) -
        polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
  simpa [eraseHeightOne_empty, fillingCharge_zero] using
    P.norm_jet_minorProd_le_of_charges s hπ_dvd hvπ hπ hκ hϖ h_rate hF ∅ 0 (by simp) i' y

end Parameters

/-! ## From entries of the Schur matrix to products of minors -/

section SchurEntries
variable {p : ℕ} [Fact p.Prime] {Φ n n' R : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [CommRing R] {κ : Φ → ℕ → ℕ}

/-- If polynomials `b t` over the valuation ring of `ℂ_[p]` stay linearly independent over the
residue field, then for all numbers `α t` there is an integral point `y` at which
`∑ α t * b t (y)` has norm at least that of a given `α t₁`. -/
lemma exists_norm_le_norm_sum_mul_eval {ι σ : Type} [Fintype ι]
    {b : ι → MvPolynomial σ (valRingCp p)}
    (hb : LinearIndependent (IsLocalRing.ResidueField (valRingCp p))
      fun t : ι ↦ (b t).map (IsLocalRing.residue (valRingCp p)))
    (α : ι → ℂ_[p]) (t₁ : ι) :
    ∃ y : σ → valRingCp p, ‖α t₁‖ ≤ ‖∑ t : ι, α t * (eval y (b t) : valRingCp p)‖ := by
  have : Nonempty ι := ⟨t₁⟩
  obtain ⟨t₀, h_max⟩ := Finite.exists_max fun t ↦ ‖α t‖
  by_cases h_zero : α t₀ = 0
  · exact ⟨0, (h_max t₁).trans (by simp [h_zero])⟩
  -- Divide by `α t₀` and reduce: the polynomial is not zero, so it has a non-zero value over the
  -- residue field, which is algebraically closed and hence infinite.
  let β (t : ι) : valRingCp p :=
    ⟨α t / α t₀, (norm_div _ _).trans_le (div_le_one_of_le₀ (h_max t) (norm_nonneg _))⟩
  have hβ : β t₀ = 1 := Subtype.ext (div_self h_zero)
  have h_ne : (∑ t, β t • b t).map (IsLocalRing.residue (valRingCp p)) ≠ 0 := fun h_map ↦ by
    simpa [hβ] using Fintype.linearIndependent_iff.1 hb
      (fun t ↦ IsLocalRing.residue (valRingCp p) (β t))
      (by simpa only [map_sum, smul_eq_C_mul, map_mul, map_C] using h_map) t₀
  have : IsAlgClosed (IsLocalRing.ResidueField (valRingCp p)) :=
    ((Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[p]).of_surjective
      IsLocalRing.residue_surjective).isAlgClosed
  obtain ⟨x, hx⟩ : ∃ x : σ → IsLocalRing.ResidueField (valRingCp p),
      eval x ((∑ t, β t • b t).map (IsLocalRing.residue (valRingCp p))) ≠ 0 := by
    contrapose! h_ne
    exact MvPolynomial.funext fun x ↦ by rw [h_ne x, map_zero]
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective.comp_left x
  have h_unit : IsUnit (eval y (∑ t, β t • b t)) := by
    rwa [← IsLocalRing.residue_ne_zero_iff_isUnit, map_eval]
  have h_eq : ∑ t, α t * (eval y (b t) : valRingCp p) =
      α t₀ * (eval y (∑ t, β t • b t) : valRingCp p) := by
    simp [β, mul_sum, smul_eval, ← mul_assoc, mul_div_cancel₀ _ h_zero]
  refine ⟨y, (h_max t₁).trans_eq ?_⟩
  rw [h_eq, norm_mul, isUnit_integer_iff_norm_eq_one.1 h_unit, mul_one]

/-- Expansion of the product of minors `P_y(z) = minorProd i' y`: the entries of row `i'` of the
Schur matrix of the variables `z_τ` are its coefficients in the family `nablaBasis i * detPow`
evaluated at `y`. Here `nablaBasis i` is the product of minors for the filling `i`, and `detPow` is
the product, over the places `τ`, of the determinant of the first `card n` columns of `y_τ`, each to
the power `schurDetExp`: the number `κ τ (card n)` if `card n < card n'`, and zero otherwise. The
hypothesis `FitsRanks` says `card n ≤ card n'` and that `κ` has no column of height strictly between
the two. -/
lemma minorProd_eq_sum (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ) (i' : WeylIndex n' κ)
    (y : (Σ _ : Φ, n) × ℕ → R) :
    minorProd i' (fun (τ : Φ) (a : n) (k : ℕ) ↦ y (⟨τ, a⟩, k)) =
      ∑ i : WeylIndex n κ, eval y (nablaBasis R (fun _ : Φ ↦ n) κ i *
          detPow R (fun _ : Φ ↦ n) (schurDetExp (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ)) •
        schur κ (fun τ : Φ ↦ of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i := by
  -- Evaluate at `y` the defining expansion of the Schur matrix of the variables `z`.
  let z (τ : Φ) : Matrix n' n (MvPolynomial (Φ × n' × n) R) := of fun b a ↦ X (τ, b, a)
  calc
    minorProd i' (fun τ a k ↦ y (⟨τ, a⟩, k))
      = eval (C ∘ y) (rowSubst z (nablaBasis _ (fun _ : Φ ↦ n') κ i')) := by
      simp only [minorProd, nablaBasis, tableauPoly, minor, map_prod, AlgHom.map_det,
        RingHom.map_det]
      congr! 4
      ext b k : 1
      simp [z, rowSubst, smul_eq_C_mul, mul_comm]
    _ = _ := by
      rw [← sum_schur_smul_nablaBasis hκ z i', map_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [smul_eval, ← map_nablaBasis C, ← map_detPow C, ← map_mul, ← map_eval, smul_eq_C_mul,
        mul_comm]

/-- An entry of the Schur matrix `schur κ z` may be replaced by a product of minors. Suppose
`card n ≤ card n'` and that `κ` has no column of height strictly between the two (`FitsRanks`). Take
a power series `F` and standard fillings `i'`, `i`. Let `P` be the polynomial entry of `schur κ z`
at `(i', i)`. Then there are matrices `y_τ` with entries in `valRingCp p` such that
`schurJet κ F i' i = (P(∂) F)(0)` has norm at most that of `(P_y(∂) F)(0)`, where
`P_y = minorProd i' y`. -/
lemma exists_norm_schurJet_le_norm_jet_minorProd
    (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ)
    (F : MvPowerSeries (Φ × n' × n) ℂ_[p]) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    ∃ y : Φ → n → ℕ → valRingCp p,
      ‖schurJet κ F i' i‖ ≤ ‖jet ℂ_[p]
        (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ := by
  let b (t : WeylIndex n κ) : MatrixPoly (Σ _ : Φ, n) (valRingCp p) :=
    nablaBasis (valRingCp p) (fun _ ↦ n) κ t *
      detPow (valRingCp p) (fun _ ↦ n) (schurDetExp (fun _ ↦ n) (fun _ ↦ n') κ)
  have hb : LinearIndependent (IsLocalRing.ResidueField (valRingCp p))
      fun t ↦ (b t).map (IsLocalRing.residue (valRingCp p)) := by
    simpa only [b, map_mul, map_nablaBasis, map_detPow] using
      GL.linearIndependent_nablaBasis_mul_detPow (schurDetExp (fun _ ↦ n) (fun _ ↦ n') κ)
  obtain ⟨y, hy⟩ : ∃ y : (Σ _ : Φ, n) × ℕ → valRingCp p,
      ‖schurJet κ F i' i‖ ≤ ‖∑ t, schurJet κ F i' t * (eval y (b t) : valRingCp p)‖ :=
    exists_norm_le_norm_sum_mul_eval hb (schurJet κ F i') i
  have h_eval (t : WeylIndex n κ) : ((eval y (b t) : valRingCp p) : ℂ_[p]) =
      eval (fun x ↦ (y x : ℂ_[p])) ((b t).map (valRingCp p).subtype) :=
    map_eval (valRingCp p).subtype y (b t)
  have h_entry (t : WeylIndex n κ) : schurJet κ F i' t =
      jet ℂ_[p] (schur κ (fun τ : Φ ↦ of fun (r : n') (a : n) ↦ X (τ, r, a)) i' t) F := rfl
  refine ⟨fun τ a k ↦ y (⟨τ, a⟩, k), hy.trans_eq ?_⟩
  rw [minorProd_eq_sum hκ i' fun x ↦ (y x : ℂ_[p]), map_sum, LinearMap.sum_apply]
  refine congrArg norm (sum_congr rfl fun t _ ↦ ?_)
  rw [LinearMap.map_smul₂, smul_eq_mul, mul_comm, h_entry, h_eval, map_mul, map_nablaBasis,
    map_detPow]

end SchurEntries

section PatternCountContract

variable {p : ℕ} [Fact p.Prime] {Φ n n' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype n']

open Classical in
/-- **R10 / Contract #1: Translated-Pattern Count Contract** (`ERH.PatternCountContract`,
`translated-pattern-transfer.md` eqs. (7)–(11), `erh-11` Theorem T, `ERH-RESULTS.md` §R10).

Every series `F ∈ ℱ` (representing the rescaled `p`-adic jet series of an element of the
translated standard module) has the source-labelled `HasPatternForm` for
`CouplingPattern.ofSourceExits S pr` — one label per native source `τ : Φ`, NOT per matrix copy
`(r, c)` — with per-place native scales `ϖ τ` (of valuation `ρ τ` matching the per-place exit rate
`vπ * ∑'_{e ∈ S τ, 0 < e} p⁻ᵉ`), divisor `π ∣ p` (`‖π‖ = p ^ (-vπ)`), and common constant `κc`
(`‖κc * π‖ ≤ p ^ (-1 / (p - 1))`).

**Explicit scope exclusions (PR `#1258`, `translated-pattern-transfer.md` L83 & L234–238):**
* Establishes the `HasPatternForm` input and varying-rate charge count eq. (11) for the translated
  standard module without requiring a tight frame or common radius across places, and remains valid
  even when `p ∣ N_f` for the upper bound.
* Does **NOT** remove the separate long-row `collisionSumOn` deduction (explicitly retained inside
  `predictedDivisibilityOn` and separated into `clippedGainOn - vπ * collisionSumOn` by
  `JetExponent.clippedGainOn_sub_le_divisibilityBoundOn`).
* Does **NOT** cover the auxiliary ramified prime `P = Norm(δ)` (covered separately by Contract #5
  / `ERH.AuxPrimeUpperContract`).
* **Producer (`ERH.patternCountContract_of_principalLine`):** discharged from the common-frame
  principal-line representation eq. (7) + Frobenius-power pooling eq. (8)
  (`HasPatternForm.of_prod_pow_mul`).
* **Consumers:** `ERH.PatternCountContract.norm_jet_minorProd_le`,
  `ERH.PatternCountContract.norm_schurJet_le`, `ThetaLiftGauge.omega_mem_raises_of_principalLine_pattern`,
  `ThetaLiftGauge.omega_mem_raises_of_patternCountContract`, and
  `ThetaLiftGauge.mem_raises_predictedDivisibility` on `Main`'s proof path. -/
def _root_.ERH.PatternCountContract (S : Φ → Set ℕ) (pr : ℕ → Φ → Φ) (vπ : ℝ)
    (ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])) : Prop :=
  ∃ (π : valRingCp p) (ϖ : Φ → ℂ_[p]) (ρ : Φ → ℝ) (κc : ℂ_[p]),
    π ∣ (p : valRingCp p) ∧ 0 ≤ vπ ∧
    ‖(π : ℂ_[p])‖ = (p : ℝ) ^ (-vπ) ∧
    ‖κc * (π : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) ∧
    (∀ τ : Φ, ‖ϖ τ‖ = (p : ℝ) ^ (-ρ τ)) ∧
    (∀ τ : Φ, 1 / ((p : ℝ) - 1) - ρ τ =
      vπ * ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) ∧
    ∀ F ∈ ℱ, ∃ l : Φ → ℕ → ℕ → valRingCp p,
      HasPatternForm (CouplingPattern.ofSourceExits S pr) ϖ κc l F

omit [DecidableEq Φ] in
open Classical in
/-- **PR `#1258` eqs. (7)–(8) & `erh-11` Theorem T producer for `ERH.PatternCountContract`:**
if a single-copy principal-line generator `u : MvPowerSeries (Φ × Unit) ℂ_[p]` satisfies
`HasPatternForm (CouplingPattern.ofSourceExits S pr) ϖ κc l u` and every `F ∈ ℱ` has the
common-frame representation `F = (∏ i : n' × n, u(z_{·, i})) ^ N_f * H_f` with `H_f(ϖ z)` integral
(valid even when `p ∣ N_f`), then `ERH.PatternCountContract S pr vπ ℱ` holds. -/
theorem _root_.ERH.patternCountContract_of_principalLine
    {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ} {vπ : ℝ} {π : valRingCp p}
    (hπ_dvd : π ∣ (p : valRingCp p)) (hvπ : 0 ≤ vπ)
    (hπ : ‖(π : ℂ_[p])‖ = (p : ℝ) ^ (-vπ))
    {ϖ : Φ → ℂ_[p]} {ρ : Φ → ℝ} {κc : ℂ_[p]} {l : Φ → ℕ → ℕ → valRingCp p}
    (hκc : ‖κc * (π : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ))
    (hϖ : ∀ τ : Φ, ‖ϖ τ‖ = (p : ℝ) ^ (-ρ τ))
    (h_rate : ∀ τ : Φ, 1 / ((p : ℝ) - 1) - ρ τ =
      vπ * ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0)
    {u : MvPowerSeries (Φ × Unit) ℂ_[p]}
    (hu : HasPatternForm (CouplingPattern.ofSourceExits S pr) ϖ κc l u)
    {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (h_rep : ∀ F ∈ ℱ, ∃ (N_f : ℕ) (H_f : MvPowerSeries (Φ × n' × n) ℂ_[p]),
      H_f.rescale (fun z : Φ × n' × n ↦ ϖ z.1) ∈ seriesToCp.range ∧
      F = (∏ i : n' × n, u.subst fun z : Φ × Unit ↦ MvPowerSeries.X (z.1, i)) ^ N_f * H_f) :
    ERH.PatternCountContract S pr vπ ℱ := by
  have hκp : ‖κc * (p : valRingCp p)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) := by
    obtain ⟨q, hq⟩ := hπ_dvd
    have hp_eq : ((p : valRingCp p) : ℂ_[p]) = (π : ℂ_[p]) * (q : ℂ_[p]) :=
      congrArg Subtype.val hq
    rw [hp_eq, ← mul_assoc, norm_mul]
    calc ‖κc * (π : ℂ_[p])‖ * ‖(q : ℂ_[p])‖ ≤ ‖κc * (π : ℂ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left q.property (norm_nonneg _)
      _ = ‖κc * (π : ℂ_[p])‖ := mul_one _
      _ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) := hκc
  refine ⟨π, ϖ, ρ, κc, hπ_dvd, hvπ, hπ, hκc, hϖ, h_rate, fun F hF ↦ ?_⟩
  obtain ⟨N_f, H_f, hH_f, rfl⟩ := h_rep F hF
  exact ⟨fun r e j ↦ (N_f : valRingCp p) * l r e j, hu.of_prod_pow_mul hκp N_f hH_f⟩

open Classical in
/-- **Minor-product consumer of `ERH.PatternCountContract` (R10 eq. (11)):**
produces the exact varying-rate divisibility bound matching `JetExponent.divisibilityBoundOn`
verbatim (retaining any long-row `collisionSumOn` inside `predictedDivisibilityOn`). -/
theorem _root_.ERH.PatternCountContract.norm_jet_minorProd_le [DecidableEq n']
    {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ} {vπ : ℝ}
    {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (hC : ERH.PatternCountContract S pr vπ ℱ)
    {F : MvPowerSeries (Φ × n' × n) ℂ_[p]} (hF : F ∈ ℱ)
    {κ : Φ → ℕ → ℕ} (marked : Finset Φ) (w : Φ → ℕ → n' → ℕ)
    (hw : ∀ (τ : Φ) (e : ℕ), e ∈ S τ → ∀ (h : ℕ) (b : n'),
      κ τ 1 ≠ 0 → κ (pr e τ) h ≠ 0 → τ ∈ marked ∨ h = 1 ∧ pr e τ ∈ marked →
        w τ 1 b ≠ 0 ∨ w (pr e τ) h b ≠ 0)
    (i' : WeylIndex n' κ) (y : Φ → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    ‖jet ℂ_[p] (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' -
        (predictedDivisibilityOn p pr (eraseHeightOne κ marked) N vπ S +
          ∑ τ : Φ, (vπ * ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) *
            ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ marked) N τ) -
          polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
  obtain ⟨π, ϖ, ρ, κc, hπ_dvd, hvπ, hπ, hκc, hϖ, h_rate, h_all⟩ := hC
  obtain ⟨l, hl⟩ := h_all F hF
  have h := norm_jet_minorProd_le_of_sourceExits_charges (κ := κ) hπ_dvd hvπ hπ hκc hϖ h_rate
    hl marked w hw i' y
  simpa only [h_rate] using h

open Classical in
/-- **Schur-entry consumer of `ERH.PatternCountContract` (R10 eq. (11)):**
for any `FitsRanks` profile `κ` and any `F ∈ ℱ`, every Schur matrix entry `schurJet κ F i' i`
satisfies the exact varying-rate divisibility bound with exact Legendre digit-sum loss. -/
theorem _root_.ERH.PatternCountContract.norm_schurJet_le [DecidableEq n] [DecidableEq n']
    {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ} {vπ : ℝ}
    {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (hC : ERH.PatternCountContract S pr vπ ℱ)
    {F : MvPowerSeries (Φ × n' × n) ℂ_[p]} (hF : F ∈ ℱ)
    {κ : Φ → ℕ → ℕ} (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ)
    (marked : Finset Φ) (w : Φ → ℕ → n' → ℕ)
    (hw : ∀ (τ : Φ) (e : ℕ), e ∈ S τ → ∀ (h : ℕ) (b : n'),
      κ τ 1 ≠ 0 → κ (pr e τ) h ≠ 0 → τ ∈ marked ∨ h = 1 ∧ pr e τ ∈ marked →
        w τ 1 b ≠ 0 ∨ w (pr e τ) h b ≠ 0)
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    ‖schurJet κ F i' i‖ ≤
      p ^ (fillingCharge w i' -
        (predictedDivisibilityOn p pr (eraseHeightOne κ marked) N vπ S +
          ∑ τ : Φ, (vπ * ∑' e : ℕ, if e ∈ S τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) *
            ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ marked) N τ) -
          polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ) := by
  obtain ⟨y, hy⟩ := exists_norm_schurJet_le_norm_jet_minorProd hκ F i' i
  exact hy.trans (hC.norm_jet_minorProd_le hF marked w hw i' y)

end PatternCountContract

end New
