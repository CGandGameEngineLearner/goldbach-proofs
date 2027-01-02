import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.LocalSlice
import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.SmoothFiber

namespace V4UMPA
noncomputable section
open MvPolynomial

/-- For any `δ : Γ₀` with `δ ≤ 1`, `{x : E | v x ≤ δ}` is an ideal of `v.valuationSubring`. -/
def valBallIdeal {E Γ₀ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (δ : Γ₀) (hδ : δ ≤ 1) : Ideal v.valuationSubring :=
  { carrier := {x | v x.val ≤ δ}, add_mem' := fun {a b} ha hb => (Valuation.map_add v a.val b.val).trans (max_le ha hb)
    zero_mem' := by simp
    smul_mem' := fun c {a} ha => by
      change v (c.val * a.val) ≤ δ
      rw [map_mul]
      have hc : v c.val ≤ 1 := c.2
      exact (mul_le_of_le_one_left zero_le hc).trans ha }

lemma mem_valBallIdeal_pow_le {E Γ₀ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (δ : Γ₀) (hδ : δ ≤ 1) (k : ℕ) {x : v.valuationSubring}
    (hx : x ∈ (valBallIdeal v δ hδ) ^ k) : v x.val ≤ δ ^ k := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero]; exact x.2
  | succ k ih =>
    rw [pow_succ] at hx ⊢
    exact Submodule.mul_induction_on hx
      (fun a ha b hb => by
        change v (a.val * b.val) ≤ δ ^ k * δ
        rw [map_mul]; exact mul_le_mul' (ih ha) hb)
      (fun a b ha hb => (Valuation.map_add v a.val b.val).trans (max_le ha hb))

/-- Every polynomial `p ∈ E[σ]` can be scaled by a nonzero `λ : E` into `v.valuationSubring[σ]`. -/
lemma exists_scale_poly_val {E Γ₀ σ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (p : MvPolynomial σ E) :
    ∃ (lam : E) (pO : MvPolynomial σ v.valuationSubring),
      lam ≠ 0 ∧ MvPolynomial.map v.valuationSubring.subtype pO = C lam * p := by
  classical
  by_cases hp : p.support.Nonempty
  · obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image p.support (fun m => v (p.coeff m)) hp
    have hne : p.coeff m₀ ≠ 0 := mem_support_iff.mp hm₀
    let lam : E := if v (p.coeff m₀) ≤ 1 then 1 else (p.coeff m₀)⁻¹
    have hlam0 : lam ≠ 0 := by
      dsimp only [lam]; split_ifs
      · exact one_ne_zero
      · exact inv_ne_zero hne
    have hle : ∀ m, v (lam * p.coeff m) ≤ 1 := fun m => by
      by_cases hm : m ∈ p.support
      · dsimp only [lam]; split_ifs with h1
        · rw [one_mul]; exact (hmax m hm).trans h1
        · rw [map_mul]
          calc v (p.coeff m₀)⁻¹ * v (p.coeff m)
              = (v (p.coeff m₀))⁻¹ * v (p.coeff m) := by rw [map_inv₀]
            _ ≤ (v (p.coeff m₀))⁻¹ * v (p.coeff m₀) := mul_le_mul_of_nonneg_left (hmax m hm) zero_le
            _ = 1 := inv_mul_cancel₀ ((Valuation.ne_zero_iff v).mpr hne)
      · rw [notMem_support_iff.mp hm, mul_zero, map_zero]; exact zero_le_one
    let pO : MvPolynomial σ v.valuationSubring :=
      ∑ m ∈ p.support, monomial m ⟨lam * p.coeff m, hle m⟩
    refine ⟨lam, pO, hlam0, ?_⟩
    rw [map_sum]
    conv_rhs => rw [p.as_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by
      rw [map_monomial, C_mul_monomial]; rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hp
    refine ⟨1, 0, one_ne_zero, ?_⟩
    rw [map_zero, MvPolynomial.support_eq_empty.mp hp, mul_zero]

/-- Ultrametric Lipschitz bound for `p ∈ E[σ]` on the closed unit ball (`v (a i), v (b i) ≤ 1`). -/
lemma poly_eval_sub_val_le {E Γ₀ σ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (p : MvPolynomial σ E) :
    ∃ C_p : Γ₀, 0 < C_p ∧
      ∀ (δ : Γ₀), δ ≤ 1 → ∀ (a b : σ → E),
        (∀ i, v (a i) ≤ 1) → (∀ i, v (b i) ≤ 1) → (∀ i, v (a i - b i) ≤ δ) →
        v (eval a p - eval b p) ≤ C_p * δ := by
  obtain ⟨lam, pO, hlam0, hscale⟩ := exists_scale_poly_val v p
  have hvl : 0 < v lam := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hlam0)
  refine ⟨(v lam)⁻¹, inv_pos.mpr hvl, fun δ hδ a b ha hb hab => ?_⟩
  let aO : σ → v.valuationSubring := fun i => ⟨a i, ha i⟩
  let bO : σ → v.valuationSubring := fun i => ⟨b i, hb i⟩
  have hmem := poly_sub_mem_ideal (valBallIdeal v δ hδ) pO aO bO (fun i => hab i)
  have hval : v (eval a (C lam * p) - eval b (C lam * p)) ≤ δ := by
    have hev : ∀ xO : σ → v.valuationSubring,
        (eval xO pO).val = eval (fun i => (xO i).val) (MvPolynomial.map v.valuationSubring.subtype pO) :=
      fun xO => by
        rw [eval_map]
        change v.valuationSubring.subtype (eval₂ (RingHom.id _) xO pO) = _
        rw [MvPolynomial.hom_eval₂]; rfl
    have hsub : (eval aO pO - eval bO pO).val = eval a (C lam * p) - eval b (C lam * p) := by
      change (eval aO pO).val - (eval bO pO).val = _
      rw [hev aO, hev bO, hscale]
    exact hsub ▸ hmem
  rw [map_mul, map_mul, eval_C, eval_C, ← mul_sub, map_mul] at hval
  calc v (eval a p - eval b p)
      = (v lam)⁻¹ * (v lam * v (eval a p - eval b p)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hvl.ne', one_mul]
    _ ≤ (v lam)⁻¹ * δ := mul_le_mul_of_nonneg_left hval zero_le

/-- Ultrametric 2nd-order Taylor bound for `p ∈ E[σ]` on the closed unit ball. -/
lemma poly_taylor_val_le {E Γ₀ σ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype σ] [DecidableEq σ] (v : Valuation E Γ₀) (p : MvPolynomial σ E) :
    ∃ C_p : Γ₀, 0 < C_p ∧
      ∀ (δ : Γ₀), δ ≤ 1 → ∀ (a d : σ → E),
        (∀ i, v (a i) ≤ 1) → (∀ i, v (d i) ≤ δ) →
        v (eval (a + d) p - eval a p - ∑ i : σ, eval a (pderiv i p) * d i) ≤ C_p * δ ^ 2 := by
  obtain ⟨lam, pO, hlam0, hscale⟩ := exists_scale_poly_val v p
  have hvl : 0 < v lam := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hlam0)
  refine ⟨(v lam)⁻¹, inv_pos.mpr hvl, fun δ hδ a d ha hd => ?_⟩
  let aO : σ → v.valuationSubring := fun i => ⟨a i, ha i⟩
  let dO : σ → v.valuationSubring := fun i => ⟨d i, (hd i).trans hδ⟩
  have hmem := poly_taylor_ideal (valBallIdeal v δ hδ) pO aO dO (fun i => hd i)
  have hle := mem_valBallIdeal_pow_le v δ hδ 2 hmem
  have hev : ∀ (q : MvPolynomial σ v.valuationSubring) (xO : σ → v.valuationSubring),
      (eval xO q).val = eval (fun i => (xO i).val) (MvPolynomial.map v.valuationSubring.subtype q) :=
    fun q xO => by
      rw [eval_map]
      change v.valuationSubring.subtype (eval₂ (RingHom.id _) xO q) = _
      rw [MvPolynomial.hom_eval₂]; rfl
  have hsum_eq : (∑ i : σ, eval aO (pderiv i pO) * dO i).val =
      lam * ∑ i : σ, eval a (pderiv i p) * d i := by
    have hval_sum : (∑ i : σ, eval aO (pderiv i pO) * dO i).val =
        ∑ i : σ, (eval aO (pderiv i pO) * dO i).val :=
      map_sum v.valuationSubring.subtype.toAddMonoidHom _ Finset.univ
    rw [hval_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (eval aO (pderiv i pO)).val * d i = _
    rw [hev (pderiv i pO) aO, ← MvPolynomial.pderiv_map, hscale, pderiv_mul, pderiv_C, zero_mul,
      zero_add, map_mul, eval_C]
    ring
  have htot : (eval (aO + dO) pO - eval aO pO - ∑ i : σ, eval aO (pderiv i pO) * dO i).val =
      lam * (eval (a + d) p - eval a p - ∑ i : σ, eval a (pderiv i p) * d i) := by
    change (eval (aO + dO) pO).val - (eval aO pO).val - (∑ i : σ, eval aO (pderiv i pO) * dO i).val = _
    rw [hev pO (aO + dO), hev pO aO, hscale, hsum_eq]
    simp only [map_mul, eval_C]
    change lam * eval (a + d) p - lam * eval a p - _ = _
    ring
  rw [htot, map_mul] at hle
  calc v (eval (a + d) p - eval a p - ∑ i : σ, eval a (pderiv i p) * d i)
      = (v lam)⁻¹ * (v lam * v (eval (a + d) p - eval a p - ∑ i : σ, eval a (pderiv i p) * d i)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hvl.ne', one_mul]
    _ ≤ (v lam)⁻¹ * δ ^ 2 := mul_le_mul_of_nonneg_left hle zero_le'

/-- A nonzero multivariate polynomial over an integral domain does not vanish on `S ^ d` when `S`
is infinite. -/
lemma exists_eval_ne_zero_of_infinite {E : Type} [Field E] {d : ℕ}
    (S : Set E) (hS : S.Infinite) (p : MvPolynomial (Fin d) E) (hp : p ≠ 0) :
    ∃ v : Fin d → E, (∀ i, v i ∈ S) ∧ eval v p ≠ 0 := by
  classical
  induction d with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    have hc : p = C (constantCoeff p) := by
      ext m
      have hm0 : m = 0 := Subsingleton.elim m 0
      subst hm0; simp [coeff_C, MvPolynomial.constantCoeff_eq]
    intro h0; apply hp; rw [hc]
    have : constantCoeff p = 0 := by rwa [hc, eval_C] at h0
    simp [this]
  | succ d ih =>
    let e := MvPolynomial.finSuccEquiv E d
    let q : Polynomial (MvPolynomial (Fin d) E) := e p
    have hq0 : q ≠ 0 := fun h0 => hp (e.injective (by simpa [q] using h0))
    let k := q.natDegree
    have hlead : q.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    obtain ⟨v', hv'S, hv'ne⟩ := ih (q.coeff k) hlead
    let r : Polynomial E := q.map (MvPolynomial.eval v')
    have hr0 : r ≠ 0 := fun h0 => hv'ne (by
      have := congrArg (fun f : Polynomial E => f.coeff k) h0
      simpa [r] using this)
    have hfin : (r.roots.toFinset : Set E).Finite := Finset.finite_toSet _
    obtain ⟨a, haS, ha_not⟩ := (hS.sdiff hfin).nonempty
    have ha_ne : r.eval a ≠ 0 := fun h0 =>
      ha_not (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr0).mpr h0)))
    refine ⟨Fin.cons a v', fun i => Fin.cases haS hv'S i, ?_⟩
    have hev : eval (Fin.cons a v') p = r.eval a := by
      have h := MvPolynomial.eval_eq_eval_mv_eval' v' a p
      exact h
    exact hev ▸ ha_ne

/-- If `r ∈ E[Fin d]` satisfies `v (r (πE^α • u)) ≤ γ₀ * v πE ^ (K * α)` for all `u ∈ O^d` and
all sufficiently large `α`, then `r ∈ (originIdeal E (Fin d)) ^ K`! -/
lemma mem_originIdeal_pow_of_val_bound {E Γ₀ : Type} [Field E]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    {O : Set E} (hO_sub : ∀ x ∈ O, v x ≤ 1) (hO_inf : O.Infinite)
    {πE : E} (hπ0 : πE ≠ 0) (hπ_lt : v πE < 1)
    (hcof : ∀ γ : Γ₀, 0 < γ → ∃ m : ℕ, v πE ^ m < γ)
    {d K : ℕ} (r : MvPolynomial (Fin d) E)
    (hbd : ∃ (γ₀ : Γ₀) (α₀ : ℕ), ∀ α : ℕ, α₀ ≤ α → ∀ u : Fin d → E,
      (∀ i, u i ∈ O) → v (eval (fun i => πE ^ α * u i) r) ≤ γ₀ * v πE ^ (K * α)) :
    r ∈ (originIdeal E (Fin d)) ^ K := by
  classical
  rw [mem_originIdeal_pow_iff]
  by_contra hnot
  push Not at hnot
  have hbad : (r.support.filter fun m => m.sum (fun _ e => e) < K).Nonempty := by
    obtain ⟨m, hm, hlt⟩ := hnot
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hlt⟩⟩
  obtain ⟨m₀, hm₀, hm₀_min⟩ := Finset.exists_min_image
    (r.support.filter fun m => m.sum (fun _ e => e) < K) (fun m => m.sum (fun _ e => e)) hbad
  let d₀ : ℕ := m₀.sum (fun _ e => e)
  have hd₀_lt : d₀ < K := (Finset.mem_filter.mp hm₀).2
  have hd_ge : ∀ m ∈ r.support, d₀ ≤ m.sum (fun _ e => e) := fun m hm => by
    by_cases hlt : m.sum (fun _ e => e) < K
    · exact hm₀_min m (Finset.mem_filter.mpr ⟨hm, hlt⟩)
    · omega
  let r_low : MvPolynomial (Fin d) E :=
    ∑ m ∈ r.support.filter (fun m => m.sum (fun _ e => e) = d₀), monomial m (r.coeff m)
  let r_hi : MvPolynomial (Fin d) E :=
    ∑ m ∈ r.support.filter (fun m => d₀ < m.sum (fun _ e => e)), monomial m (r.coeff m)
  have hr_split : r = r_low + r_hi := by
    dsimp only [r_low, r_hi]
    conv_lhs => rw [r.as_sum]
    have hdisj : Disjoint (r.support.filter (fun m => m.sum (fun _ e => e) = d₀))
        (r.support.filter (fun m => d₀ < m.sum (fun _ e => e))) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hm; have hge := hd_ge m hm
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact Or.inl ⟨hm, heq.symm⟩
      · exact Or.inr ⟨hm, hlt⟩
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
  have hr_low_ne : r_low ≠ 0 := fun h0 => by
    have hc : r_low.coeff m₀ = r.coeff m₀ := by
      dsimp only [r_low]; rw [coeff_sum, Finset.sum_eq_single m₀]
      · simp [coeff_monomial]
      · intro m _ hne; simp [coeff_monomial, hne]
      · intro h; exact (h (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm₀).1, rfl⟩)).elim
    rw [h0, MvPolynomial.coeff_zero] at hc
    exact mem_support_iff.mp (Finset.mem_filter.mp hm₀).1 hc.symm
  obtain ⟨u, huO, hu_ne⟩ := exists_eval_ne_zero_of_infinite O hO_inf r_low hr_low_ne
  obtain ⟨γ₀, α₀, hα⟩ := hbd
  have hval_u_pos : 0 < v (eval u r_low) := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hu_ne)
  have hπ_pos : 0 < v πE := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hπ0)
  -- Bound `r_hi` terms by `C_hi * v πE ^ ((d₀ + 1) * α)`.
  let s_hi := r.support.filter (fun m => d₀ < m.sum (fun _ e => e))
  have hhi_bd : ∃ C_hi : Γ₀, 0 < C_hi ∧ ∀ α : ℕ,
      v (eval (fun i => πE ^ α * u i) r_hi) ≤ C_hi * v πE ^ ((d₀ + 1) * α) := by
    by_cases hne : s_hi.Nonempty
    · obtain ⟨m₁, hm₁, hmax⟩ := Finset.exists_max_image s_hi (fun m => v (r.coeff m)) hne
      have hc1 : 0 < v (r.coeff m₁) :=
        pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr (mem_support_iff.mp (Finset.mem_filter.mp hm₁).1))
      refine ⟨v (r.coeff m₁), hc1, fun α => ?_⟩
      dsimp only [r_hi]; rw [map_sum]
      refine Finset.sum_induction _ (fun x => v x ≤ v (r.coeff m₁) * v πE ^ ((d₀ + 1) * α))
        (fun _ _ ha hb => (Valuation.map_add v _ _).trans (max_le ha hb)) (by simp) fun m hm => ?_
      rw [eval_monomial, map_mul]
      have hprod : v (m.prod fun i e => (πE ^ α * u i) ^ e) ≤ v πE ^ ((d₀ + 1) * α) := by
        rw [Finsupp.prod, map_prod]
        have hfac : ∀ i ∈ m.support, v ((πE ^ α * u i) ^ m i) ≤ v πE ^ (α * m i) := fun i _ => by
          rw [map_pow, map_mul, map_pow, mul_pow, pow_mul]
          exact mul_le_of_le_one_right zero_le' (pow_le_one' (hO_sub (u i) (huO i)) (m i))
        have hprod1 : ∏ i ∈ m.support, v ((πE ^ α * u i) ^ m i) ≤
            ∏ i ∈ m.support, v πE ^ (α * m i) :=
          Finset.prod_le_prod' fun i hi => hfac i hi
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum] at hprod1
        have hdeg : d₀ + 1 ≤ m.sum (fun _ e => e) := (Finset.mem_filter.mp hm).2
        have hmul_le : (d₀ + 1) * α ≤ α * m.sum (fun _ e => e) := by nlinarith
        exact hprod1.trans (pow_le_pow_right_of_le_one' hπ_lt.le hmul_le)
      exact mul_le_mul' (hmax m hm) hprod
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun α => ?_⟩
      dsimp only [r_hi]
      change v (eval _ (∑ m ∈ s_hi, _)) ≤ _
      rw [hne]; simp
  obtain ⟨C_hi, hC_hi_pos, hhi⟩ := hhi_bd
  let C_tot : Γ₀ := max γ₀ C_hi
  have hC_pos : 0 < C_tot := lt_of_lt_of_le hC_hi_pos (le_max_right _ _)
  obtain ⟨m_step, hm_step⟩ := hcof (v (eval u r_low) * C_tot⁻¹) (mul_pos hval_u_pos (inv_pos.mpr hC_pos))
  let α : ℕ := max α₀ m_step
  have hpow_lt : C_tot * v πE ^ α < v (eval u r_low) := by
    have h1 : v πE ^ α ≤ v πE ^ m_step := pow_le_pow_right_of_le_one' hπ_lt.le (le_max_right _ _)
    calc C_tot * v πE ^ α
        ≤ C_tot * v πE ^ m_step := mul_le_mul_of_nonneg_left h1 zero_le'
      _ < C_tot * (v (eval u r_low) * C_tot⁻¹) := mul_lt_mul_of_pos_left hm_step hC_pos
      _ = v (eval u r_low) := by
            rw [mul_comm (v (eval u r_low)), ← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]
  -- Evaluate `r_low` homogeneously!
  have hlow_eq : eval (fun i => πE ^ α * u i) r_low = πE ^ (d₀ * α) * eval u r_low := by
    dsimp only [r_low]; rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : m.sum (fun _ e => e) = d₀ := (Finset.mem_filter.mp hm).2
    rw [eval_monomial, eval_monomial]
    have hprod : (m.prod fun i e => (πE ^ α * u i) ^ e) =
        πE ^ (d₀ * α) * (m.prod fun i e => u i ^ e) := by
      simp_rw [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
        Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
      congr 2; rw [mul_comm]; congr 1
    rw [hprod]; ring
  have hlow_val : v (eval (fun i => πE ^ α * u i) r_low) = v πE ^ (d₀ * α) * v (eval u r_low) := by
    rw [hlow_eq, map_mul, map_pow]
  have hhi_lt : v (eval (fun i => πE ^ α * u i) r_hi) < v πE ^ (d₀ * α) * v (eval u r_low) := by
    calc v (eval (fun i => πE ^ α * u i) r_hi)
        ≤ C_hi * v πE ^ ((d₀ + 1) * α) := hhi α
      _ ≤ C_tot * v πE ^ ((d₀ + 1) * α) := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le'
      _ = v πE ^ (d₀ * α) * (C_tot * v πE ^ α) := by
            rw [show (d₀ + 1) * α = d₀ * α + α by ring, pow_add, mul_left_comm]
      _ < v πE ^ (d₀ * α) * v (eval u r_low) := mul_lt_mul_of_pos_left hpow_lt (pow_pos hπ_pos _)
  have htot_lt : v (eval (fun i => πE ^ α * u i) r) < v πE ^ (d₀ * α) * v (eval u r_low) := by
    have hK_le : (d₀ + 1) * α ≤ K * α := Nat.mul_le_mul_right α (by omega)
    calc v (eval (fun i => πE ^ α * u i) r)
        ≤ γ₀ * v πE ^ (K * α) := hα α (le_max_left _ _) u huO
      _ ≤ C_tot * v πE ^ ((d₀ + 1) * α) := mul_le_mul' (le_max_left _ _)
            (pow_le_pow_right_of_le_one' hπ_lt.le hK_le)
      _ = v πE ^ (d₀ * α) * (C_tot * v πE ^ α) := by
            rw [show (d₀ + 1) * α = d₀ * α + α by ring, pow_add, mul_left_comm]
      _ < v πE ^ (d₀ * α) * v (eval u r_low) := mul_lt_mul_of_pos_left hpow_lt (pow_pos hπ_pos _)
  -- Contradiction with `r_low = r - r_hi`!
  have hlow_lt : v (eval (fun i => πE ^ α * u i) r_low) < v πE ^ (d₀ * α) * v (eval u r_low) := by
    have : eval (fun i => πE ^ α * u i) r_low =
        eval (fun i => πE ^ α * u i) r - eval (fun i => πE ^ α * u i) r_hi := by
      rw [hr_split, map_add]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub v _ _) (max_lt htot_lt hhi_lt)
  rw [hlow_val] at hlow_lt
  exact lt_irrefl _ hlow_lt

/-- Linear algebra helper: given a finite family of vectors `row : Fin s → (σ → F)` over a field
`F`, extract a maximal linearly independent subset `sel : Fin c → Fin s` and pivot columns
`piv : Fin c ↪ σ` with invertible `c × c` submatrix, spanning every row. -/
lemma extract_row_basis {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {s : ℕ}
    (row : Fin s → (σ → F)) :
    ∃ (c : ℕ) (sel : Fin c → Fin s) (piv : Fin c ↪ σ),
      IsUnit (Matrix.of fun i j : Fin c => row (sel i) (piv j)).det ∧
      ∀ a : Fin s, ∃ coeff : Fin c → F, row a = ∑ i : Fin c, coeff i • row (sel i) := by
  classical
  let W : Submodule F (σ → F) := Submodule.span F (Set.range row)
  obtain ⟨t, ht_sub, hspan_t, hli_t⟩ := exists_linearIndependent F (Set.range row)
  letI : Fintype t := (Set.Finite.subset (Set.finite_range row) ht_sub).fintype
  let c := Fintype.card t
  let e_t : Fin c ≃ t := (Fintype.equivFinOfCardEq rfl).symm
  have hmem : ∀ i : Fin c, ∃ a : Fin s, row a = (e_t i).1 := fun i => ht_sub (e_t i).2
  choose sel hsel using hmem
  have hli_sel : LinearIndependent F (fun i : Fin c => row (sel i)) := by
    have hcomp := hli_t.comp (fun i : Fin c => (e_t i : t)) (fun i j h => e_t.injective h)
    convert hcomp using 1; funext i; exact hsel i
  -- Transpose to get `c` linearly independent columns!
  let M : Matrix (Fin c) σ F := Matrix.of fun i j => row (sel i) j
  have hrank : M.rank = c := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    have hsp : Submodule.span F (Set.range M.transpose.col) =
        Submodule.span F (Set.range fun i : Fin c => row (sel i)) := rfl
    rw [hsp]
    have h := finrank_span_eq_card hli_sel
    rwa [Fintype.card_fin] at h
  -- Extract `c` linearly independent columns of `M`.
  obtain ⟨u, hu_sub, hspan_u, hli_u⟩ := exists_linearIndependent F (Set.range M.col)
  have hu_fin : u.Finite := Set.Finite.subset (Set.finite_range M.col) hu_sub
  letI : Fintype u := hu_fin.fintype
  have hu_card : Fintype.card u = c := by
    have h1 : Fintype.card u = Module.finrank F (Submodule.span F (Set.range (Subtype.val : u → Fin c → F))) :=
      (finrank_span_eq_card hli_u).symm
    have h2 : Submodule.span F (Set.range (Subtype.val : u → Fin c → F)) = Submodule.span F (Set.range M.col) := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact hspan_u
    exact h1.trans (by rw [h2, ← Matrix.rank_eq_finrank_span_cols M]; exact hrank)
  let e_u : Fin c ≃ u := (Fintype.equivFinOfCardEq hu_card).symm
  have hcol_mem : ∀ j : Fin c, ∃ col : σ, M.col col = (e_u j).1 := fun j => hu_sub (e_u j).2
  choose pivf hpivf using hcol_mem
  have hpiv_inj : Function.Injective pivf := fun j₁ j₂ h => by
    apply e_u.injective; apply Subtype.ext
    rw [← hpivf j₁, ← hpivf j₂, h]
  let piv : Fin c ↪ σ := ⟨pivf, hpiv_inj⟩
  let J : Matrix (Fin c) (Fin c) F := Matrix.of fun i j => row (sel i) (piv j)
  have hli_Jcol : LinearIndependent F (fun j : Fin c => J.col j) := by
    have hcomp := hli_u.comp (fun j : Fin c => e_u j) e_u.injective
    have heq : (fun j : Fin c => J.col j) = (fun j : Fin c => (e_u j : u).1) :=
      funext fun j => funext fun i => by
        change M.col (pivf j) i = (e_u j).1 i
        exact congrFun (hpivf j) i
    rwa [heq]
  have hdet : IsUnit J.det := isUnit_iff_ne_zero.mpr fun hd0 => by
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    have h0 : ∑ j : Fin c, v j • J.col j = 0 := by
      funext i; have := congrFun hv i
      simpa [Matrix.mulVec, dotProduct, mul_comm, J] using this
    exact hv0 (funext fun j => (Fintype.linearIndependent_iff.mp hli_Jcol) v h0 j)
  refine ⟨c, sel, piv, hdet, fun a => ?_⟩
  have ha_mem : row a ∈ Submodule.span F (Set.range fun i : Fin c => row (sel i)) := by
    have : row a ∈ Submodule.span F t := by
      rw [hspan_t]; exact Submodule.subset_span ⟨a, rfl⟩
    refine Submodule.span_mono ?_ this
    rintro x hx; obtain ⟨i, hi⟩ := e_t.surjective ⟨x, hx⟩
    exact ⟨i, (hsel i).trans (congrArg Subtype.val hi)⟩
  have hex_c : ∀ v ∈ Submodule.span F (Set.range fun i : Fin c => row (sel i)),
      ∃ coeff : Fin c → F, v = ∑ i : Fin c, coeff i • row (sel i) := fun v hv =>
    Submodule.span_induction
      (by rintro _ ⟨i, rfl⟩
          refine ⟨Pi.single i 1, ?_⟩
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact (h (Finset.mem_univ i)).elim)
      ⟨0, by simp⟩
      (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
        ⟨c₁ + c₂, by simp [h₁, h₂, add_smul, Finset.sum_add_distrib]⟩)
      (fun r _ _ ⟨c₁, h₁⟩ =>
        ⟨r • c₁, by simp [h₁, Finset.smul_sum, smul_smul]⟩)
      hv
  exact hex_c (row a) ha_mem

/-- If `F₀ = A * G` where `F₀ : Matrix (Fin c) σ B` has an invertible `c × c` minor, then
`c ≤ c'`; and if `c = c'` then `IsUnit A.det`! -/
lemma rank_le_and_det_unit_of_mul_eq {B σ : Type} [Field B] [Fintype σ] {c c' : ℕ}
    (A : Matrix (Fin c) (Fin c') B) (G : Matrix (Fin c') σ B) (F₀ : Matrix (Fin c) σ B)
    (hmul : F₀ = A * G)
    (piv : Fin c ↪ σ) (hdet : IsUnit (Matrix.of fun i j : Fin c => F₀ i (piv j)).det) :
    c ≤ c' ∧ (∀ (hcc : c' = c), IsUnit (A.submatrix id (Fin.cast hcc.symm)).det) := by
  have hrow_li : LinearIndependent B (fun i : Fin c => A i) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hvF : ∑ i : Fin c, v i • (fun j : Fin c => F₀ i (piv j)) = 0 := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc ∑ i : Fin c, v i * F₀ i (piv j)
          = ∑ i : Fin c, v i * (∑ k : Fin c', A i k * G k (piv j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hmul, Matrix.mul_apply]
        _ = ∑ k : Fin c', (∑ i : Fin c, v i * A i k) * G k (piv j) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ => by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := Finset.sum_eq_zero fun k _ => by
              have hk := congrFun hv k
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
              rw [hk, zero_mul]
    let J : Matrix (Fin c) (Fin c) B := Matrix.of fun i j => F₀ i (piv j)
    have hmul0 : J.transpose.mulVec v = 0 := by
      funext j; have := congrFun hvF j
      simpa [Matrix.mulVec, dotProduct, mul_comm, J] using this
    have hunit_T : IsUnit J.transpose.det := by rwa [Matrix.det_transpose]
    have hv0 : v = 0 := by
      have := congrArg (J.transpose⁻¹).mulVec hmul0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J.transpose hunit_T, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    intro i; exact congrFun hv0 i
  constructor
  · have hcard := hrow_li.fintype_card_le_finrank
    simpa [Module.finrank_pi, Fintype.card_fin] using hcard
  · intro hcc
    let A' : Matrix (Fin c) (Fin c) B := A.submatrix id (Fin.cast hcc.symm)
    refine isUnit_iff_ne_zero.mpr fun hd0 => ?_
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (show A'.transpose.det = 0 by rwa [Matrix.det_transpose])
    have hvA : ∑ i : Fin c, v i • A i = 0 := by
      funext k
      have hk := congrFun hv (Fin.cast hcc k)
      simpa [Matrix.mulVec, dotProduct, mul_comm, A', Matrix.submatrix_apply] using hk
    exact hv0 (funext fun i => (Fintype.linearIndependent_iff.mp hrow_li) v hvA i)

/-- Given a finite family `B_F ⊆ F[σ]` generating `I_B` over `B`, an embedding `ι : F →+* B`,
and a smooth slice `(c', cols', g', D')` of `I_B` with `D'(0) ≠ 0` and `det jac_{cols'}(g')(0) ≠ 0`,
extract `f_F : Fin c → F[σ]` from `B_F` with invertible `J₀ = jac_{piv}(f_F)(0)` over `F` and
`s ∈ B[σ]` with `s(0) ≠ 0` such that `∀ h ∈ B_F, s * map ι h ∈ span (range (map ι ∘ f_F))`! -/
lemma smooth_slice_from_generators {F B σ : Type} [Field F] [Field B] [Fintype σ] [DecidableEq σ]
    (ι : F →+* B) (B_F : Finset (MvPolynomial σ F))
    (I_B : Ideal (MvPolynomial σ B))
    (hgen : I_B = Ideal.span ((MvPolynomial.map ι '' (B_F : Set _)) : Set (MvPolynomial σ B)))
    (h0_I : ∀ p ∈ I_B, eval (0 : σ → B) p = 0)
    {c' : ℕ} (cols' : Fin c' ↪ σ) (g' : Fin c' → MvPolynomial σ B) (D' : MvPolynomial σ B)
    (hg'_mem : ∀ j, g' j ∈ I_B)
    (hD'_0 : eval (0 : σ → B) D' ≠ 0)
    (hD'_span : ∀ h ∈ I_B, ∃ M : ℕ, D' ^ M * h ∈ Ideal.span (Set.range g'))
    (hdet_g' : eval (0 : σ → B) (Matrix.of fun i j : Fin c' => pderiv (cols' j) (g' i)).det ≠ 0) :
    ∃ (c : ℕ) (piv : Fin c ↪ σ) (f_F : Fin c → MvPolynomial σ F)
      (J₀ : Matrix (Fin c) (Fin c) F) (s : MvPolynomial σ B),
      (∀ i, f_F i ∈ B_F) ∧
      (∀ i, eval (0 : σ → F) (f_F i) = 0) ∧
      (∀ i j, J₀ i j = eval (0 : σ → F) (pderiv (piv j) (f_F i))) ∧
      IsUnit J₀.det ∧
      eval (0 : σ → B) s ≠ 0 ∧
      (∀ h ∈ B_F, s * MvPolynomial.map ι h ∈ Ideal.span (Set.range (fun i => MvPolynomial.map ι (f_F i)))) := by
  classical
  let sN := B_F.card
  let eB : Fin sN ≃ B_F := (Fintype.equivFinOfCardEq (Fintype.card_coe B_F)).symm
  let row : Fin sN → (σ → F) := fun a j => eval (0 : σ → F) (pderiv j (eB a).1)
  obtain ⟨c, sel, piv, hJ₀_det, hrow_span⟩ := extract_row_basis row
  let f_F : Fin c → MvPolynomial σ F := fun i => (eB (sel i)).1
  let J₀ : Matrix (Fin c) (Fin c) F := Matrix.of fun i j => eval (0 : σ → F) (pderiv (piv j) (f_F i))
  have hf_mem : ∀ i, f_F i ∈ B_F := fun i => (eB (sel i)).2
  have hev_map0 : ∀ q : MvPolynomial σ F, eval (0 : σ → B) (MvPolynomial.map ι q) = ι (eval (0 : σ → F) q) :=
    fun q => by
      rw [eval_map]
      have h := MvPolynomial.hom_eval₂ q (RingHom.id F) ι (0 : σ → F)
      rw [RingHom.comp_id] at h
      simpa [eval₂_id] using h.symm
  have hf_0 : ∀ i, eval (0 : σ → F) (f_F i) = 0 := fun i => ι.injective <| by
    rw [map_zero, ← hev_map0]
    exact h0_I _ (hgen ▸ Ideal.subset_span ⟨f_F i, Finset.mem_coe.mpr (hf_mem i), rfl⟩)
  -- Express `D' ^ M_f * map ι (f_F i) = ∑ j, Q i j * g' j`.
  have hf_in_g : ∀ i : Fin c, ∃ (M : ℕ) (q : Fin c' → MvPolynomial σ B),
      D' ^ M * MvPolynomial.map ι (f_F i) = ∑ j : Fin c', q j * g' j := fun i => by
    have hmem : MvPolynomial.map ι (f_F i) ∈ I_B :=
      hgen ▸ Ideal.subset_span ⟨f_F i, Finset.mem_coe.mpr (hf_mem i), rfl⟩
    obtain ⟨M, hM⟩ := hD'_span _ hmem
    obtain ⟨q, hq⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hM
    exact ⟨M, q, hq.symm.trans (Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul])⟩
  choose M_i q_i hq_i using hf_in_g
  let M_f : ℕ := Finset.univ.sup M_i
  let Q : Matrix (Fin c) (Fin c') (MvPolynomial σ B) :=
    Matrix.of fun i j => D' ^ (M_f - M_i i) * q_i i j
  have hQ_eq : ∀ i : Fin c, D' ^ M_f * MvPolynomial.map ι (f_F i) = ∑ j : Fin c', Q i j * g' j := fun i => by
    have hle : M_i i ≤ M_f := Finset.le_sup (Finset.mem_univ i)
    calc D' ^ M_f * MvPolynomial.map ι (f_F i)
        = D' ^ (M_f - M_i i) * (D' ^ M_i i * MvPolynomial.map ι (f_F i)) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      _ = D' ^ (M_f - M_i i) * ∑ j : Fin c', q_i i j * g' j := by rw [hq_i i]
      _ = ∑ j : Fin c', Q i j * g' j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [Q, mul_assoc]
  -- Differentiate `hQ_eq` at `0`!
  let JF : Matrix (Fin c) σ B := Matrix.of fun i j => eval (0 : σ → B) (pderiv j (MvPolynomial.map ι (f_F i)))
  let JG : Matrix (Fin c') σ B := Matrix.of fun i j => eval (0 : σ → B) (pderiv j (g' i))
  let Q0 : Matrix (Fin c) (Fin c') B := Matrix.of fun i j => eval (0 : σ → B) (Q i j)
  have hdiff_1 : (eval (0 : σ → B) D' ^ M_f) • JF = Q0 * JG := by
    ext i k
    have hd := congrArg (fun p => eval (0 : σ → B) (pderiv k p)) (hQ_eq i)
    have hL : eval (0 : σ → B) (pderiv k (D' ^ M_f * MvPolynomial.map ι (f_F i))) =
        eval (0 : σ → B) D' ^ M_f * JF i k := by
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        hev_map0 (f_F i), hf_0 i, map_zero, zero_mul, add_zero, map_pow]
      rfl
    have hR : eval (0 : σ → B) (pderiv k (∑ j : Fin c', Q i j * g' j)) =
        ∑ j : Fin c', Q0 i j * JG j k := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        h0_I _ (hg'_mem j), zero_mul, add_zero]
      rfl
    rw [hL, hR] at hd
    exact hd
  -- Compare ranks: `c ≤ c'` from `hdiff_1`, and `c' ≤ c` from `g' j ∈ I_B = span B_F`!
  have hJF_det : IsUnit (Matrix.of fun i j : Fin c => JF i (piv j)).det := by
    have hmat : (Matrix.of fun i j : Fin c => JF i (piv j)) = ι.mapMatrix J₀ := by
      ext i j; change eval (0 : σ → B) (pderiv (piv j) (MvPolynomial.map ι (f_F i))) = _
      rw [MvPolynomial.pderiv_map, hev_map0]; rfl
    rw [hmat, ← RingHom.map_det ι J₀]
    exact hJ₀_det.map ι
  have hD_pow_ne : eval (0 : σ → B) D' ^ M_f ≠ 0 := pow_ne_zero M_f hD'_0
  have hmul1 : JF = ((eval (0 : σ → B) D' ^ M_f)⁻¹ • Q0) * JG := by
    rw [Matrix.smul_mul, ← hdiff_1, smul_smul, inv_mul_cancel₀ hD_pow_ne, one_smul]
  obtain ⟨hle1, hdet_Q0⟩ := rank_le_and_det_unit_of_mul_eq _ JG JF hmul1 piv hJF_det
  -- Reverse: every `g' j ∈ span (map ι '' B_F)`, so `JG = C_mat * JF`!
  have hg_in_B : ∀ j : Fin c', ∃ coeff : Fin c → B,
      ∀ k : σ, JG j k = ∑ i : Fin c, coeff i * JF i k := fun j => by
    have hmem : g' j ∈ Ideal.span (MvPolynomial.map ι '' (B_F : Set _)) := hgen ▸ hg'_mem j
    have hgrad_span : ∀ p ∈ Ideal.span (MvPolynomial.map ι '' (B_F : Set _)),
        ∃ coeff : Fin c → B, ∀ k : σ, eval (0 : σ → B) (pderiv k p) = ∑ i : Fin c, coeff i * JF i k := by
      intro p hp
      refine Submodule.span_induction ?_ ⟨0, fun _ => by simp⟩ ?_ ?_ hp
      · rintro _ ⟨q, hq, rfl⟩
        obtain ⟨a, ha⟩ := eB.surjective ⟨q, hq⟩
        obtain ⟨coeff, hcoeff⟩ := hrow_span a
        refine ⟨fun i => ι (coeff i), fun k => ?_⟩
        have hqeq : q = (eB a).1 := congrArg Subtype.val ha.symm
        rw [hqeq, MvPolynomial.pderiv_map, hev_map0]
        have hk := congrFun hcoeff k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
        change ι (row a k) = _
        rw [hk, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]; congr 1
        change ι (eval (0 : σ → F) (pderiv k (f_F i))) = eval (0 : σ → B) (pderiv k (MvPolynomial.map ι (f_F i)))
        rw [MvPolynomial.pderiv_map, hev_map0]
      · rintro p₁ p₂ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        refine ⟨c₁ + c₂, fun k => ?_⟩
        rw [map_add, map_add, h₁ k, h₂ k, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp [add_mul]
      · rintro r p₁ hp₁ ⟨c₁, h₁⟩
        refine ⟨fun i => eval (0 : σ → B) r * c₁ i, fun k => ?_⟩
        rw [smul_eq_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
          map_mul, map_mul, h0_I p₁ (hgen ▸ hp₁), zero_mul, add_zero, h₁ k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    exact hgrad_span (g' j) hmem
  choose C_row hC_row using hg_in_B
  let C_mat : Matrix (Fin c') (Fin c) B := Matrix.of fun j i => C_row j i
  have hmul2 : JG = C_mat * JF := by
    ext j k; exact hC_row j k
  have hJG_det : IsUnit (Matrix.of fun i j : Fin c' => JG i (cols' j)).det := by
    have hmat : (Matrix.of fun i j : Fin c' => JG i (cols' j)) =
        (eval (0 : σ → B)).mapMatrix (Matrix.of fun i j : Fin c' => pderiv (cols' j) (g' i)) := rfl
    rw [hmat, ← RingHom.map_det (eval (0 : σ → B))]
    exact isUnit_iff_ne_zero.mpr hdet_g'
  obtain ⟨hle2, _⟩ := rank_le_and_det_unit_of_mul_eq C_mat JF JG hmul2 cols' hJG_det
  have hcc : c' = c := le_antisymm hle2 hle1
  -- Since `c' = c`, `det Q0 ≠ 0`, so `det Q` is nonzero at `0` and `det Q * g' j ∈ span (map ι ∘ f_F)`!
  let Qsq : Matrix (Fin c) (Fin c) (MvPolynomial σ B) := Q.submatrix id (Fin.cast hcc.symm)
  let qDet : MvPolynomial σ B := Qsq.det
  have hqDet_0 : eval (0 : σ → B) qDet ≠ 0 := by
    have h1 := hdet_Q0 hcc
    have hm : (eval (0 : σ → B)).mapMatrix Qsq = Q0.submatrix id (Fin.cast hcc.symm) := rfl
    rw [show eval (0 : σ → B) qDet = ((eval (0 : σ → B)).mapMatrix Qsq).det from
      RingHom.map_det (eval (0 : σ → B)) Qsq, hm]
    intro h0
    apply h1.ne_zero
    have hsc : (((eval (0 : σ → B) D' ^ M_f)⁻¹ • Q0).submatrix id (Fin.cast hcc.symm)) =
        (eval (0 : σ → B) D' ^ M_f)⁻¹ • Q0.submatrix id (Fin.cast hcc.symm) := rfl
    rw [hsc, Matrix.det_smul, h0, mul_zero]
  have hqDet_g : ∀ j : Fin c', qDet * g' j ∈ Ideal.span (Set.range fun i => MvPolynomial.map ι (f_F i)) := by
    intro j
    let j' : Fin c := Fin.cast hcc j
    have hadj : (Qsq.adjugate * Qsq) = qDet • (1 : Matrix (Fin c) (Fin c) _) := Matrix.adjugate_mul Qsq
    have hsum : ∑ i : Fin c, Qsq.adjugate j' i * (D' ^ M_f * MvPolynomial.map ι (f_F i)) = qDet * g' j := by
      calc ∑ i : Fin c, Qsq.adjugate j' i * (D' ^ M_f * MvPolynomial.map ι (f_F i))
          = ∑ i : Fin c, Qsq.adjugate j' i * ∑ l : Fin c, Qsq i l * g' (Fin.cast hcc.symm l) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hQ_eq i]
              congr 1
              exact (Fintype.sum_equiv (finCongr hcc) _ _ fun _ => rfl)
        _ = ∑ l : Fin c, (Qsq.adjugate * Qsq) j' l * g' (Fin.cast hcc.symm l) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun l _ => by
                rw [Matrix.mul_apply, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ l : Fin c, (if j' = l then qDet else 0) * g' (Fin.cast hcc.symm l) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [hadj, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
              split_ifs <;> simp
        _ = qDet * g' j := by
              rw [Finset.sum_eq_single j']
              · simp [j']
              · intro l _ hne; simp [hne.symm]
              · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← hsum]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  -- Take a uniform `M_max` for all `h ∈ B_F`.
  have hB_in_g : ∀ h : B_F, ∃ M : ℕ, D' ^ M * MvPolynomial.map ι h.1 ∈ Ideal.span (Set.range g') :=
    fun h => hD'_span _ (hgen ▸ Ideal.subset_span ⟨h.1, Finset.mem_coe.mpr h.2, rfl⟩)
  choose M_B hM_B using hB_in_g
  let M_max : ℕ := B_F.attach.sup M_B
  refine ⟨c, piv, f_F, J₀, D' ^ M_max * qDet, hf_mem, hf_0, fun _ _ => rfl, hJ₀_det,
    by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero M_max hD'_0) hqDet_0, fun h hh => ?_⟩
  have hle : M_B ⟨h, hh⟩ ≤ M_max := Finset.le_sup (Finset.mem_attach _ ⟨h, hh⟩)
  have hmem_g : D' ^ M_max * MvPolynomial.map ι h ∈ Ideal.span (Set.range g') := by
    rw [show D' ^ M_max * MvPolynomial.map ι h =
      D' ^ (M_max - M_B ⟨h, hh⟩) * (D' ^ M_B ⟨h, hh⟩ * MvPolynomial.map ι h) by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]]
    exact Ideal.mul_mem_left _ _ (hM_B ⟨h, hh⟩)
  have hmul_q : qDet * (D' ^ M_max * MvPolynomial.map ι h) ∈
      Ideal.span (Set.range fun i => MvPolynomial.map ι (f_F i)) :=
    Submodule.span_induction
      (by rintro _ ⟨j, rfl⟩; exact hqDet_g j)
      (by simp)
      (fun a b _ _ ha hb => by rw [mul_add]; exact add_mem ha hb)
      (fun r a _ ha => by
        rw [smul_eq_mul, show qDet * (r * a) = r * (qDet * a) by ring]
        exact Ideal.mul_mem_left _ _ ha)
      hmem_g
  convert hmul_q using 1; ring

end
end V4UMPA
