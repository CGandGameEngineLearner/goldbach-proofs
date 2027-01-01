import Conjectures.Langlands.LocalRamifiedUnitaryIntertwiningRationalityV2.Rationality

namespace LocalV2

open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open Submodule

section Absolute

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

omit [Fintype k] in
theorem norm_quadratic (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (x : K) :
    algebraMap (LaurentSeries k) K (Algebra.norm (LaurentSeries k) x) = σ x * x := by
  classical
  have : Algebra.IsQuadraticExtension (LaurentSeries k) K := ⟨hdeg⟩
  have hne : σ ≠ 1 := hσ
  have h : ({σ, 1} : Finset (K ≃ₐ[LaurentSeries k] K)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
    simp [hne]
  rw [Algebra.norm_eq_prod_automorphisms, ← h, Finset.prod_insert (by simp [hne]),
    Finset.prod_singleton]
  rfl

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem absK_order (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K] (a : Kˣ) :
    absK k a = (Fintype.card k : ℝ) ^ (-(Algebra.norm (LaurentSeries k) (a : K)).order) := by
  have h : Algebra.norm (LaurentSeries k) (a : K) ≠ 0 := Algebra.norm_ne_zero_iff.mpr a.ne_zero
  have hd : ∀ (x : WithTop ℤ) (hx : x ≠ ⊤) (i : ℤ), x = ↑i → x.untop hx = i := by
    intro x hx i h'
    subst x
    rfl
  unfold absK
  rw [hd _ _ (Algebra.norm (LaurentSeries k) (a : K)).order (HahnSeries.order_eq_orderTop_of_ne_zero h).symm]

theorem absK_integral (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {a : Kˣ} (ha : absK k a = 1) : (a : K) ∈ ints k K := by
  let x := Algebra.norm (LaurentSeries k) (a : K)
  have hq : 1 < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := k)
  have hz : x.order = 0 := by
    rw [absK_order] at ha
    have h : -x.order = 0 := (zpow_right_strictMono₀ hq).injective (ha.trans (zpow_zero _).symm)
    exact neg_eq_zero.mp h
  apply integral_of_prod hdeg σ hσ
  rw [← norm_quadratic hdeg hσ]
  apply base_integral
  apply (LaurentSeries.val_le_one_iff_eq_coe k x).mpr
  exact ⟨x.powerSeriesPart, by
    simpa only [hz, neg_zero, ← HahnSeries.C_apply, map_one, one_mul] using
      (LaurentSeries.ofPowerSeries_powerSeriesPart x)⟩

theorem absK_sigma (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (a : Kˣ) :
    absK k (Units.map σ.toRingHom.toMonoidHom a) = absK k a := by
  have h : Algebra.norm (LaurentSeries k) (σ (a : K)) =
      Algebra.norm (LaurentSeries k) (a : K) := by
    apply (algebraMap (LaurentSeries k) K).injective
    rw [norm_quadratic hdeg hσ, norm_quadratic hdeg hσ, aut_involutive hdeg σ, mul_comm]
  rw [absK_order, absK_order]
  change (Fintype.card k : ℝ) ^ (-(Algebra.norm (LaurentSeries k) (σ (a : K))).order) = _
  rw [h]

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem absK_inv (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K] (a : Kˣ) :
    absK k a⁻¹ = (absK k a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← absK_mul, inv_mul_cancel, absK_order]
  simp

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem absK_zpow (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K] (a : Kˣ) (j : ℤ) :
    absK k (a ^ j) = absK k a ^ j := by
  let F : Kˣ →* ℝˣ := {
    toFun := fun a => Units.mk0 (absK k a) (absK_pos k a).ne'
    map_one' := by apply Units.ext; change absK k (1 : Kˣ) = 1; rw [absK_order]; simp
    map_mul' := fun a b => Units.ext (absK_mul k a b) }
  have h := congrArg Units.val (map_zpow F a j)
  rw [Units.val_zpow_eq_zpow_val] at h
  exact h

end Absolute

section DiagonalPower

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

theorem diagonal_zpow {m : bigU σ n} {d : Fin (n+2) → K}
    (he : m.val.val = diagonal d) (j : ℤ) :
    (m^j).val.val = diagonal (fun i => d i ^ j) := by
  have h (r : ℕ) : (m^r).val.val = diagonal (fun i => d i ^ r) := by
    induction r with
    | zero => simp [diagonal_one]
    | succ r ih =>
      rw [pow_succ]
      change (m^r).val.val * m.val.val = _
      rw [ih, he, diagonal_mul_diagonal]
      simp only [pow_succ]
  cases j with
  | ofNat j => simpa using h j
  | negSucc j =>
    rw [zpow_negSucc, diagonal_inverse (h _)]
    simp only [zpow_negSucc]

theorem diagonal_compact [Fintype k] [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K]
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    {m : bigU σ n} {d : Fin (n+2) → K} (he : m.val.val = diagonal d)
    {a : Kˣ} (h₀ : d 0 = (a : K)) (ha : absK k a = 1) : m ∈ bigK σ n := by
  obtain ⟨m', b, h, hm, hi, _⟩ := split_parabolic hdeg hn (parabolic_of_diagonal he)
  have hb : b = a := by
    apply Units.ext
    rw [← hm.1, hi, he, diagonal_apply_eq, h₀]
  subst b
  have ha' := absK_integral hdeg hσ ha
  have hai : (a : K)⁻¹ ∈ ints k K := by
    rw [← Units.val_inv_eq_inv_val]
    apply absK_integral hdeg hσ
    rw [absK_inv, ha, inv_one]
  have hh (i) : d i ∈ ints k K ∧ (d i)⁻¹ ∈ ints k K := by
    have hdi : d i = m'.val.val i i := by rw [hi, he, diagonal_apply_eq]
    by_cases h1 : i.val = 0
    · rw [show i = 0 from Fin.ext h1, h₀]; exact ⟨ha', hai⟩
    by_cases h2 : i.val = n + 1
    · rw [hdi, show i = ⟨n+1, Nat.lt_succ_self _⟩ from Fin.ext h2, hm.2.1, inv_inv]
      exact ⟨by simpa only [map_inv₀] using conjugate_integral σ hai, conjugate_integral σ ha'⟩
    interval_cases n
    · omega
    · rw [hdi, show i = mid 1 0 by apply Fin.ext; change i.val = 1; omega, hm.2.2.1]
      have hh' := small_norm σ h
      have hx := integral_of_prod hdeg σ hσ (h.val.val 0 0) (by rw [hh']; exact Subring.one_mem _)
      rw [← eq_inv_of_mul_eq_one_left hh']
      exact ⟨hx, conjugate_integral σ hx⟩
  obtain ⟨v, hv, hev⟩ := compact_matrix σ m.val.val (m⁻¹).val.val
    (by intro i j; rw [he, diagonal_apply]; split; exact (hh i).1; exact Subring.zero_mem _)
    (by intro i j; rw [diagonal_inverse he, diagonal_apply]; split; exact (hh i).2; exact Subring.zero_mem _)
    m.val.val_inv (preserves σ (form n K) m.property)
  exact (show v = m from Subtype.ext (Units.ext hev)) ▸ hv

theorem modulus_zpow {G : Type} [Group G] (C N : Subgroup G)
    (hcomm : ∀ g, C.Commensurable (C.map (MulAut.conj g).toMonoidHom))
    {v : G} (hv : v ∈ Subgroup.normalizer (N : Set G)) (j : ℤ) :
    modulus C N (v^j) = modulus C N v ^ j := by
  let F : Subgroup.normalizer (N : Set G) →* ℂˣ := {
    toFun := fun x => Units.mk0 (modulus C N x.val) (modulus_ne C N hcomm _)
    map_one' := Units.ext (modulus_compact N C.one_mem)
    map_mul' := fun x y => Units.ext (modulus_mul C N hcomm x.property y.val) }
  have h := congrArg Units.val (map_zpow F ⟨v,hv⟩ j)
  rw [Units.val_zpow_eq_zpow_val] at h
  exact h

end DiagonalPower

section LeviMeasure

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

noncomputable def firstT (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] : Kˣ :=
  Units.mk0 (tpow k K 1) (tpow_ne k K 1)

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem absK_first (hdeg : Module.finrank (LaurentSeries k) K = 2) :
    absK k (firstT k K) = (Fintype.card k : ℝ)^(-(2 : ℤ)) := by
  have h : (Algebra.norm (LaurentSeries k) (firstT k K : K)).orderTop = ↑(2 : ℤ) := by
    change (Algebra.norm (LaurentSeries k) (algebraMap (LaurentSeries k) K
      (HahnSeries.single ((1 : ℕ) : ℤ) (1 : k)))).orderTop = _
    rw [Algebra.norm_algebraMap, hdeg, HahnSeries.single_pow, one_pow,
      HahnSeries.orderTop_single one_ne_zero]
    norm_num
  have he : ∀ (x : WithTop ℤ) (hx : x ≠ ⊤), x = ↑(2 : ℤ) → x.untop hx = 2 := by
    intro x hx h'
    subst x
    rfl
  unfold absK
  rw [he _ _ h]

theorem modulus_levi (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    {m : bigU σ n} {a : Kˣ} {h : smallGroup σ n} (hm : Levi m a h) :
    modulus (bigK σ n) (unip σ n) m = (absK k a : ℂ)^(n+1) := by
  obtain ⟨t, e, ht, het, he⟩ := dilation_data σ hn
  let δ := modulus (bigK σ n) (unip σ n)
  let j := (Algebra.norm (LaurentSeries k) (a : K)).order
  let b := firstT k K
  have hq : (Fintype.card k : ℝ) ≠ 0 := by positivity
  have ha : absK k (a^2 * b^(-j)) = 1 := by
    rw [sq, absK_mul, absK_mul, absK_zpow, absK_first hdeg, absK_order k a]
    change (Fintype.card k : ℝ) ^ (-j) * _ * _ = 1
    rw [← zpow_mul, ← zpow_add₀ hq, ← zpow_add₀ hq,
      show -j + -j + -2 * -j = 0 by ring, zpow_zero]
  have hc : m*m*t^(-j) ∈ bigK σ n := by
    let d := fun i => m.val.val i i
    let u := torus n (tpow k K 1)⁻¹
    let D := fun i => d i * d i * (u i ^ (-j))
    have hd : (m*m*t^(-j)).val.val = diagonal D := by
      change m.val.val * m.val.val * (t^(-j)).val.val = _
      rw [hm.diagonal_eq hn, diagonal_zpow ht, diagonal_mul_diagonal, diagonal_mul_diagonal]
    apply diagonal_compact hdeg hσ hn hd _ ha
    change m.val.val 0 0 * m.val.val 0 0 * (torus n (tpow k K 1)⁻¹ 0 ^ (-j)) = _
    rw [hm.1, Units.val_mul, Units.val_zpow_eq_zpow_val, sq, Units.val_mul]
    simp [torus, b, firstT]
  have hcomm := compact_commensurable hdeg hσ (n := n)
  have hδ : δ t = (absK k b : ℂ)^(n+1) := by
    unfold δ b
    rw [modulus_dilation ho hdeg hσ hn het he, absK_first hdeg, Complex.ofReal_zpow,
      Complex.ofReal_natCast, zpow_neg, zpow_ofNat, inv_pow, ← pow_mul, Nat.cast_pow]
  have heq : δ m ^ 2 * ((absK k b : ℂ) ^ (n+1)) ^ (-j) = 1 := by
    have h₁ := modulus_compact (unip σ n) hc
    rw [mul_assoc, modulus_mul _ _ hcomm (hm.normalizes hn),
      modulus_mul _ _ hcomm (hm.normalizes hn),
      modulus_zpow _ _ hcomm (normalizer_of_equiv e het), ← mul_assoc] at h₁
    rw [← hδ, sq]; exact h₁
  have heq' : ((absK k a : ℂ) ^ (n+1))^2 * ((absK k b : ℂ) ^ (n+1)) ^ (-j) = 1 := by
    have hx : ((absK k b : ℂ) ^ (n+1)) ^ (-j) = ((absK k b : ℂ)^(-j))^(n+1) := by
      rw [← zpow_natCast, ← zpow_natCast _ (n+1), ← zpow_mul, ← zpow_mul, mul_comm (↑(n+1) : ℤ)]
    rw [hx, ← pow_mul, mul_comm (n+1) 2, pow_mul, ← mul_pow, ← Complex.ofReal_zpow,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [sq, absK_mul, absK_mul, absK_zpow] at ha
    rw [sq, ha, Complex.ofReal_one, one_pow]
  have hnz : (absK k b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (absK_pos k b).ne'
  have hh := mul_right_cancel₀ (zpow_ne_zero (-j) (pow_ne_zero (n+1) hnz)) (heq.trans heq'.symm)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh with h₁ | h₁
  · exact h₁
  · have hp : 0 < (δ m).re := modulus_re_pos _ _ hcomm m
    rw [h₁, ← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re] at hp
    exact False.elim ((not_lt_of_ge (neg_nonpos.mpr (pow_nonneg (absK_pos k a).le _))) hp)

end LeviMeasure

section WeylFlip

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

noncomputable def flipUnit (σ : K ≃ₐ[LaurentSeries k] K) (a : Kˣ) :=
  (Units.map σ.toRingHom.toMonoidHom a)⁻¹

theorem Weyl.conj_levi (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hn : n < 2) {w m : bigU σ n} (hw : Weyl w)
    {a : Kˣ} {h : smallGroup σ n} (hm : Levi m a h) :
    Levi (w*m*w⁻¹) (flipUnit σ a) h := by
  have h₁ : (flipUnit σ a : K) = (σ (a : K))⁻¹ := Units.val_inv_eq_inv_val _
  rw [hw.inv hn]
  have h₀ := hm.1
  have hl := hm.2.1
  interval_cases n
  · have h' : h = 1 := by apply Subtype.ext; apply Units.ext; ext i; exact Fin.elim0 i
    rw [h']
    apply levi_two
    change w.val.val * m.val.val * w.val.val = _
    change m.val.val 1 1 = _ at hl
    rw [hw.two, hm.diagonal_eq (by decide)]
    ext i j
    rw [Matrix.mul_apply]
    simp only [mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, h₁, h₀, hl, map_inv₀, aut_involutive hdeg σ (a : K)]
  · apply levi_three
    change w.val.val * m.val.val * w.val.val = _
    change m.val.val 2 2 = _ at hl
    have hc : m.val.val 1 1 = h.val.val 0 0 := hm.2.2.1 0 0
    rw [hw.three, hm.diagonal_eq (by decide)]
    ext i j
    rw [Matrix.mul_apply]
    simp only [mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, h₁, h₀, hl, hc, map_inv₀, aut_involutive hdeg σ (a : K)]

theorem dual_revert (hdeg : Module.finrank (LaurentSeries k) K = 2)
    {χ ψ : Kˣ →* ℂˣ} (hd : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (a : Kˣ) : χ a = (ψ (Units.map σ.toRingHom.toMonoidHom a))⁻¹ := by
  have he : Units.map σ.toRingHom.toMonoidHom (Units.map σ.toRingHom.toMonoidHom a) = a :=
    Units.ext (aut_involutive hdeg σ a.val)
  rw [hd, he, inv_inv]

theorem inducing_switch [Fintype k] (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {χ ψ : Kˣ →* ℂˣ}
    (hd : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (n : ℕ) (s : ℂ) (a : Kˣ) :
    (absK k a : ℂ) ^ (n+1) * inducing χ k n s (flipUnit σ a) = inducing ψ k n (-s) a := by
  let b := ((↑(n+1 : ℕ) : ℂ)/2)
  have hx : (absK k a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (absK_pos k a).ne'
  have hi : ((absK k a : ℂ)^(s+b)) * (((absK k a)⁻¹ : ℝ) : ℂ)^(s+b) = 1 := by
    rw [← Complex.mul_cpow_ofReal_nonneg (absK_pos k _).le (inv_pos.mpr (absK_pos k _)).le,
      ← Complex.ofReal_mul, mul_inv_cancel₀ (absK_pos k a).ne', Complex.ofReal_one,
      Complex.one_cpow]
  have hp : (absK k a : ℂ) ^ (n+1) = ((absK k a : ℂ)^(-s+b))*((absK k a : ℂ)^(s+b)) := by
    rw [← Complex.cpow_add _ _ hx, show -s + b + (s + b) = (↑(n+1 : ℕ) : ℂ) by unfold b; ring,
      Complex.cpow_natCast]
  rw [inducing, inducing, flipUnit, map_inv, hd, absK_inv, absK_sigma hdeg hσ, hp]
  change _ * (_ * (((absK k a)⁻¹ : ℝ) : ℂ)^(s+b)) = _ * (absK k a : ℂ)^(-s+b)
  rw [mul_mul_mul_comm, hi, mul_one, mul_comm]

end WeylFlip

section Covariance

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

def Induced (τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)) (χ : Kˣ →* ℂˣ) (s : ℂ)
    (F : bigU σ n → V) : Prop :=
  ∀ m a h, Levi m a h → ∀ u ∈ unip σ n, ∀ g,
    F (m*u*g) = inducing χ k n s a • τ h (F g)

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem Flat.induced (hf : Flat τ χ f) (s : ℂ) : Induced τ χ s (f s) := hf.2.1 s

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem inducing_laurent (χ : Kˣ →* ℂˣ) (k : Type) [Field k] [Fintype k]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K] (n : ℕ) (a : Kˣ) :
    Laurent (Fintype.card k) (fun s => inducing χ k n s a) := by
  let j := (Algebra.norm (LaurentSeries k) (a : K)).order
  have hq := Fintype.one_lt_card (α := k)
  have hx := Complex.ofReal_ne_zero.mpr (absK_pos k a).ne'
  refine ⟨j, Polynomial.C ((χ a : ℂ) * ((absK k a : ℂ)^((↑(n+1 : ℕ) : ℂ)/2))), ?_⟩
  intro s
  dsimp only
  rw [inducing, Polynomial.eval_C, Complex.cpow_add _ _ hx, absK_order, parameter_zpow hq]
  unfold j
  ring

theorem Intertwines.induced (hM : Intertwines τ w χ Q M) (hf : Flat τ χ f)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    (hd : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (hQ : Q ≠ 0) (s : ℂ) (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0) :
    Induced τ ψ (-s) (M f s) := by
  intro m a h hm u hu g
  have hq := Fintype.one_lt_card (α := k)
  obtain ⟨L, hL, hi, hF, R, hR⟩ := (hM f hf).1
  let N := unip σ n
  let C := bigK σ n
  let δ := modulus C N m
  let c := fun z => inducing χ k n z (flipUnit σ a)
  have hc : Laurent (Fintype.card k) (fun z => δ * c z) :=
    (Laurent.const _ _).mul (inducing_laurent χ k n _) hq
  have heq : inducing ψ k n (-s) a = δ * c s := by
    unfold δ c C N
    rw [modulus_levi ho hdeg hσ hn hm, inducing_switch hdeg hσ hd]
  rw [heq]
  apply linear_separate
  intro φ
  rw [map_smul, smul_eq_mul]
  let φ' := φ.comp (τ h).toLinearMap
  refine (hM.withDen hf (m*u*g) φ).agree ((hM.withDen hf g φ').mul_laurent hc hq)
    hq hQ R ?_ s hs
  intro z hz
  obtain ⟨h₁, hv⟩ := hR z hz g φ'
  obtain ⟨h₂, hw'⟩ := hR z hz (m*u*g) φ
  have hsum : HasSum (fun i : N ⧸ fiber N L g =>
      weight C N L g * φ' (f z (w * (Quotient.out i).val * g))) (φ' (M f z g)) :=
    hv.symm ▸ h₁.hasSum
  obtain ⟨E, hE⟩ := reindex N L w m g ⟨u,hu⟩ (hm.normalizes hn)
  rw [hw']
  apply HasSum.tsum_eq
  have ht := (E.hasSum_iff.mpr hsum).mul_left (δ * c z)
  convert ht using 1
  funext i
  change weight C N L (m*u*g) * φ (f z (w*(Quotient.out i).val*(m*(⟨u,hu⟩ : N).val*g))) =
    δ * c z * (weight C N L g * φ' (f z (w*(Quotient.out (E i)).val*g)))
  rw [hE (f z) (hF z)]
  have he := hf.induced z _ _ _ (hw.conj_levi hdeg hn hm) 1 N.one_mem
  rw [mul_one] at he
  have hv' : weight C N L (m*u*g) = δ * weight C N L g := by
    have hcomm := compact_commensurable hdeg hσ (n := n)
    rw [mul_assoc, weight_shift C N L hcomm hL hi (hm.normalizes hn),
      weight_shift C N L hcomm hL hi (Subgroup.le_normalizer hu), modulus_unip hdeg hσ hn hu, one_mul]
  rw [he, map_smul, smul_eq_mul, hv', mul_mul_mul_comm]
  rfl

theorem Induced.eq_of_compact (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) {s : ℂ} {F G : bigU σ n → V}
    (hF : Induced τ χ s F) (hG : Induced τ χ s G)
    (he : ∀ v ∈ bigK σ n, F v = G v) : F = G := by
  funext g
  obtain ⟨m,a,h,hm,u,hu,v,hv,rfl⟩ := iwasawa_levi hdeg hσ hn g
  rw [hF _ _ _ hm _ hu, hG _ _ _ hm _ hu, he v hv]

end Covariance

section Cells

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

theorem unrestricted_two {z : K} (he : σ z + z = 0) :
    ∃ u : unip σ 0, u.val.val.val = !![1,z;0,1] := by
  have hp : (!![1,z;0,1] : Matrix (Fin 2) (Fin 2) K) * !![1,-z;0,1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let g : bigU σ 0 := ⟨⟨_, _, hp, mul_eq_one_comm.mp hp⟩, Subgroup.subset_closure (by
    change ((!![1,z;0,1] : Matrix (Fin 2) (Fin 2) K).map σ).transpose * form 0 K * !![1,z;0,1] = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, form,
      eq_neg_of_add_eq_zero_left he])⟩
  refine ⟨⟨g, Subgroup.subset_closure ?_⟩, rfl⟩
  refine ⟨Subgroup.subset_closure ?_, ?_, fun i => Fin.elim0 i⟩
  · intro i hi
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi).elim
    · rfl
  · intro i; fin_cases i <;> rfl

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

theorem unrestricted_three (hdeg : Module.finrank (LaurentSeries k) K = 2)
    {x z : K} (he : σ z + σ x*x + z = 0) :
    ∃ u : unip σ 1, u.val.val.val = up3 σ x z := by
  have hp : up3 σ x z * up3 σ (-x) (σ z) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up3, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination he
  let g : bigU σ 1 := ⟨⟨_, _, hp, mul_eq_one_comm.mp hp⟩, Subgroup.subset_closure (by
    change ((up3 σ x z).map σ).transpose * form 1 K * up3 σ x z = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up3, Matrix.mul_apply, Fin.sum_univ_three, form,
      aut_involutive hdeg σ x]
    linear_combination he)⟩
  refine ⟨⟨g, Subgroup.subset_closure ?_⟩, rfl⟩
  refine ⟨Subgroup.subset_closure ?_, ?_, fun i j hij => by omega⟩
  · intro i hi
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi).elim
    · rfl
    · rfl
  · intro i; fin_cases i <;> rfl

theorem open_cell (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hn : n < 2) {w : bigU σ n} (hw : Weyl w) (g : bigU σ n) :
    g ∈ parabolic σ n ∨ ∃ p ∈ parabolic σ n, ∃ u : unip σ n, g = p*w*u.val := by
  let y := g⁻¹
  have hy : y ∈ parabolic σ n ∨ ∃ u : unip σ n, w*u.val*y ∈ parabolic σ n := by
    have he := congrArg (fun A => A 0 0) (preserves σ (form n K) y.property)
    interval_cases n
    · simp [form, Matrix.mul_apply, Fin.sum_univ_two] at he
      by_cases hc : y.val.val 1 0 = 0
      · left
        apply Subgroup.subset_closure
        intro i hi
        fin_cases i
        · exact (Nat.lt_irrefl 0 hi).elim
        · exact hc
      right
      have hsc : σ (y.val.val 1 0) ≠ 0 := σ.map_ne_zero_iff.mpr hc
      let z := -(y.val.val 0 0 / y.val.val 1 0)
      have hz : σ z + z = 0 := by
        unfold z
        rw [map_neg, map_div₀]
        field_simp
        linear_combination -he
      obtain ⟨u,hu⟩ := unrestricted_two hz
      refine ⟨u, Subgroup.subset_closure ?_⟩
      intro i hi
      fin_cases i
      · exact (Nat.lt_irrefl 0 hi).elim
      · change (w.val.val * u.val.val.val * y.val.val) 1 0 = 0
        rw [hw.two, hu]
        simp [Matrix.mul_apply, Fin.sum_univ_two, z, hc]
    · simp [form, Matrix.mul_apply, Fin.sum_univ_three] at he
      by_cases hc : y.val.val 2 0 = 0
      · have hb : y.val.val 1 0 = 0 := by
          by_contra hb
          simp [hc, hb] at he
        left
        apply Subgroup.subset_closure
        intro i hi
        fin_cases i
        · exact (Nat.lt_irrefl 0 hi).elim
        · exact hb
        · exact hc
      right
      have hsc : σ (y.val.val 2 0) ≠ 0 := σ.map_ne_zero_iff.mpr hc
      let x := -(y.val.val 1 0 / y.val.val 2 0)
      let z := σ (y.val.val 0 0 / y.val.val 2 0)
      have hz : σ z + σ x * x + z = 0 := by
        unfold z x
        rw [aut_involutive hdeg σ, map_neg, map_div₀, map_div₀]
        field_simp
        linear_combination he
      obtain ⟨u,hu⟩ := unrestricted_three hdeg hz
      refine ⟨u, Subgroup.subset_closure ?_⟩
      intro i hi
      change (w.val.val * u.val.val.val * y.val.val) i 0 = 0
      rw [hw.three, hu, up3]
      fin_cases i
      · exact (Nat.lt_irrefl 0 hi).elim
      · simp [Matrix.mul_apply, Fin.sum_univ_three, x, hc]
      · simp [Matrix.mul_apply, Fin.sum_univ_three, x, z, map_div₀]
        field_simp
        linear_combination he
  rcases hy with h | ⟨u,hu⟩
  · left; exact (parabolic σ n).inv_mem_iff.mp h
  · right
    refine ⟨_, (parabolic σ n).inv_mem hu, u, ?_⟩
    unfold y
    group

end Cells

section Ball

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

def depthBall (D : Subgroup G) (e : G ≃* G) (m : ℕ) : Subgroup G where
  carrier := {x | e^[m] x ∈ D}
  one_mem' := by
    change e^[m] 1 ∈ D
    induction m with
    | zero => exact D.one_mem
    | succ m ih => rw [Function.iterate_succ_apply, map_one]; exact ih
  mul_mem' := by
    have he (x y : G) : e^[m] (x*y) = e^[m] x * e^[m] y := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih, map_mul]
    intro x y hx hy
    change e^[m] (x*y) ∈ D
    rw [he]
    exact D.mul_mem hx hy
  inv_mem' := by
    have he (x : G) : e^[m] x⁻¹ = (e^[m] x)⁻¹ := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih, map_inv]
    intro x hx
    change e^[m] x⁻¹ ∈ D
    rw [he]
    exact D.inv_mem hx

theorem ball_classes (D : Subgroup G) (e : G ≃* G)
    (he : D.map e.toMonoidHom ≤ D) {d : ℕ}
    (hi : (D.map e.toMonoidHom).relIndex D = d) (hd : 0 < d) (m : ℕ) :
    ∃ t : Finset (G ⧸ D), t.Nonempty ∧ ∀ x : G, (x : G ⧸ D) ∈ t ↔ x ∈ depthBall D e m := by
  classical
  let J := depthBall D e m
  have hD : D ≤ J := by
    intro x hx
    change e^[m] x ∈ D
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact he (Subgroup.mem_map_of_mem _ ih)
  obtain ⟨s,hs⟩ := contraction_exceptions D e he hi hd m
  let t := s.filter (fun i => Quotient.out i ∈ J)
  have ht (x : G) : (x : G ⧸ D) ∈ t ↔ x ∈ J := by
    have h : x⁻¹ * Quotient.out (x : G ⧸ D) ∈ J :=
      hD (QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm)
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_,h'⟩
      have hh := J.mul_mem h (J.inv_mem h')
      rwa [mul_inv_cancel_right, J.inv_mem_iff] at hh
    · intro hx
      exact ⟨hs x hx, by simpa only [mul_inv_cancel_left] using J.mul_mem hx h⟩
  exact ⟨t, ⟨_, (ht 1).mpr J.one_mem⟩, ht⟩

omit [Module ℂ V] in
open scoped Classical in
theorem ball_sum {D J : Subgroup G} {t : Finset (G ⧸ D)}
    (ht : ∀ x : G, (x : G ⧸ D) ∈ t ↔ x ∈ J)
    (F : G → V) (hF : ∀ x y : G, x⁻¹*y ∈ D → F x = F y)
    (hZ : ∀ x ∉ J, F x = 0) (x : G) :
    (∑ i ∈ t, F (x * Quotient.out i)) =
      if x ∈ J then ∑ i ∈ t, F (Quotient.out i) else 0 := by
  classical
  have ho (i : G ⧸ D) : Quotient.out i ∈ J ↔ i ∈ t := by
    rw [← ht, QuotientGroup.out_eq']
  split
  next hx =>
    let E : (G ⧸ D) ≃ (G ⧸ D) := MulAction.toPerm x
    have hE (i : G ⧸ D) : (↑(x * Quotient.out i) : G ⧸ D) = E i := by
      change x • ((Quotient.out i : G) : G ⧸ D) = x • i
      rw [QuotientGroup.out_eq']
    have hm (i : G ⧸ D) : E i ∈ t ↔ i ∈ t := by
      rw [← hE, ht, J.mul_mem_cancel_left hx, ho]
    refine Finset.sum_bij' (fun i _ => E i) (fun i _ => E.symm i)
      (fun i hi => (hm i).mpr hi)
      (fun i hi => (hm _).mp (by rw [E.apply_symm_apply]; exact hi))
      (fun i _ => E.symm_apply_apply i) (fun i _ => E.apply_symm_apply i) ?_
    intro i _
    apply hF
    rw [← QuotientGroup.eq, hE, QuotientGroup.out_eq']
  next hx =>
    apply Finset.sum_eq_zero
    intro i hi
    apply hZ
    rwa [J.mul_mem_cancel_right ((ho i).mpr hi)]

end Ball

section BallScale

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem ball_scale {D J : Subgroup G} {t : Finset (G ⧸ D)}
    (ht : ∀ x : G, (x : G ⧸ D) ∈ t ↔ x ∈ J)
    (F B : G → V) (hF : ∀ x y : G, x⁻¹*y ∈ D → F x = F y)
    (hB : ∀ x y : G, x⁻¹*y ∈ D → B x = B y)
    (hZ : ∀ x ∉ J, F x = 0) (hY : ∀ x ∉ J, B x = 0)
    {d : ℕ} (e : G ≃* G) (E : (G ⧸ D) ≃ (G ⧸ D) × Fin d)
    (hE : ∀ x : G, (E x).1 = (e x : G ⧸ D))
    (c : ℂ) (hc : ∀ x, B (e x) = c • F x) (x : G) :
    (d : ℂ) • (∑ i ∈ t, B (x * Quotient.out i)) =
      c • (∑ i ∈ t, F (x * Quotient.out i)) := by
  classical
  rw [ball_sum ht B hB hY, ball_sum ht F hF hZ]
  split
  · apply linear_separate
    intro φ
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_sum, map_sum]
    let A := fun i : G ⧸ D => φ (B (Quotient.out i))
    have ho (i : G ⧸ D) : Quotient.out i ∈ J ↔ i ∈ t := by rw [← ht, QuotientGroup.out_eq']
    have hs : HasSum A (∑ i ∈ t, φ (B (Quotient.out i))) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => by unfold A; rw [hY _ (mt (ho i).mp hi), map_zero])
    have hs' : HasSum (fun i : G ⧸ D => φ (F (Quotient.out i)))
        (∑ i ∈ t, φ (F (Quotient.out i))) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => by rw [hZ _ (mt (ho i).mp hi), map_zero])
    have he := repeated_sum E (fun _ => rfl) hs.summable
    rw [hs.tsum_eq] at he
    apply he.unique
    convert hs'.mul_left c using 1
    funext i
    unfold A
    have hb : B (Quotient.out (E i).1) = B (e (Quotient.out i)) := by
      apply hB
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← hE, QuotientGroup.out_eq']
    rw [hb, hc, map_smul, smul_eq_mul]
  · simp

end BallScale

section InducedTheory

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F B : bigU σ n → V}

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem Induced.translate (hF : Induced τ χ s F) (t : bigU σ n) :
    Induced τ χ s (fun g => F (g*t)) := by
  intro m a h hm u hu g
  dsimp only
  rw [mul_assoc (m*u), hF m a h hm u hu]

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem Induced.diff (hF : Induced τ χ s F) (hB : Induced τ χ s B) (c : ℂ) :
    Induced τ χ s (F - c • B) := by
  intro m a h hm u hu g
  simp only [Pi.sub_apply, Pi.smul_apply, hF m a h hm u hu, hB m a h hm u hu,
    map_sub, map_smul, smul_sub]
  rw [smul_comm c]

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem Induced.unip (hF : Induced τ χ s F) (u : LocalV2.unip σ n) (g : bigU σ n) :
    F (u.val*g) = F g := by
  have hm : Levi (1 : bigU σ n) 1 1 := by
    refine ⟨Matrix.one_apply_eq _, ?_, ?_, ?_⟩
    · change (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) _ _ = (σ (1 : K))⁻¹
      rw [Matrix.one_apply_eq, map_one, inv_one]
    · intro i j
      have he : mid n i = mid n j ↔ i = j := by unfold mid; simp; omega
      change (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) _ _ =
        (1 : Matrix (Fin n) (Fin n) K) _ _
      simp only [Matrix.one_apply, he]
    · intro i j hij
      exact Matrix.one_apply_ne (by omega)
  have he := hF _ _ _ hm _ u.property g
  simpa [inducing, absK_order] using he

theorem Induced.outside_zero (hF : Induced τ χ s F) (h₀ : F 1 = 0)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    {l : ℕ} (hL : ∀ g, ∀ u ∈ congruence σ n (tpow k K l), F (g*u) = F g)
    {e : LocalV2.unip σ n ≃* LocalV2.unip σ n} (he : Dilates e)
    (u : LocalV2.unip σ n) (hu : u ∉ depthBall (rootLevel σ n l) e (2*l)) :
    F (w*u.val) = 0 := by
  have h : ∃ v ∈ congruence σ n (tpow k K l), w*u.val*v ∈ parabolic σ n := by
    interval_cases n
    · obtain ⟨z,hz,hu'⟩ := root_two u
      obtain ⟨hne,hi⟩ := outside_two hdeg hσ he hu' hu
      obtain ⟨v,hv,hp,_⟩ := bruhat_two hw hu' hz hne (tpow_mem k K l) hi
      exact ⟨_,hv,hp⟩
    · obtain ⟨x,z,hz,hu'⟩ := root_three u
      obtain ⟨hne,hi,hx⟩ := outside_three hdeg hσ he hu' hz hu
      obtain ⟨v,hv,hp,_⟩ := bruhat_three hdeg hσ hw hu' hz hne (tpow_mem k K l)
        (tpow_fixed σ l) hi hx
      exact ⟨_,hv,hp⟩
  obtain ⟨v,hv,hp⟩ := h
  obtain ⟨m,a,h,hm,_,b,hb,heq⟩ := split_parabolic hdeg hn hp
  rw [← hL _ _ hv, heq, ← mul_one (m*b), hF _ _ _ hm _ hb, h₀, map_zero, smul_zero]

end InducedTheory

section Separation

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
theorem dilation_levi {t : bigU σ n} (ht : t.val.val = diagonal (torus n (tpow k K 1)⁻¹)) :
    Levi t (firstT k K) 1 := by
  unfold Levi
  rw [ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [torus, firstT]
  · simp [torus, firstT, tpow_fixed]
  · intro i j
    change _ = (1 : Matrix (Fin n) (Fin n) K) i j
    by_cases h : i = j
    · subst j
      rw [diagonal_apply_eq, Matrix.one_apply_eq]
      simp [torus, i.isLt.ne]
    · have hne : mid n i ≠ mid n j := by intro he; apply h; unfold mid at he; simp at he; omega
      rw [diagonal_apply_ne _ hne, Matrix.one_apply_ne h]
  · intro i j hij
    exact diagonal_apply_ne _ (by omega)

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem inducing_ne (χ : Kˣ →* ℂˣ) (k : Type) [Field k] [Fintype k]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    (n : ℕ) (s : ℂ) (a : Kˣ) : inducing χ k n s a ≠ 0 :=
  mul_ne_zero (χ a).ne_zero (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr (absK_pos k a).ne')))

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem regular_separation (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ)
    (hd : factor (χ (squareT k K) : ℂ) ∣ Q)
    {s : ℂ} (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0) :
    ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ) * inducing χ k n s (firstT k K) ≠
      inducing χ k n s (flipUnit σ (firstT k K)) := by
  let b := flipUnit σ (firstT k K)
  let d := Fintype.card k ^ (2*(n+1))
  have h₁ : squareT k K * b = firstT k K := by
    apply Units.ext
    change tpow k K 2 * ((Units.map σ.toRingHom.toMonoidHom (firstT k K))⁻¹ : Kˣ).val = _
    rw [Units.val_inv_eq_inv_val]
    change tpow k K 2 * (σ (tpow k K 1))⁻¹ = tpow k K 1
    rw [tpow_fixed, tpow_add k K 1 1, mul_inv_cancel_right₀ (tpow_ne k K 1)]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_pos.ne')
  intro h
  have ha : (χ (squareT k K) : ℂ) * parameter (Fintype.card k) s ^ 4 = 1 := by
    apply mul_right_cancel₀ (inducing_ne χ k n s b)
    rw [one_mul]
    refine Eq.trans ?_ (show (d : ℂ) * inducing χ k n s (firstT k K) = inducing χ k n s b from h)
    rw [← h₁, inducing_scale hdeg]
    change _ = (d : ℂ) * (_ / d * _)
    rw [← mul_assoc, mul_div_cancel₀ _ hd0]
  obtain ⟨R,rfl⟩ := hd
  apply hs
  simp [factor, ha]

end Separation

section Averaging

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F B : bigU σ n → V}

def FixedAt (σ : K ≃ₐ[LaurentSeries k] K) {n : ℕ} {V : Type} (F : bigU σ n → V)
    (l : ℕ) : Prop := ∀ g, ∀ u ∈ congruence σ n (tpow k K l), F (g*u) = F g

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  [AddCommGroup V] [Module ℂ V] in
theorem FixedAt.congr {l : ℕ} (hF : FixedAt σ F l) (w : bigU σ n)
    (x y : unip σ n) (h : x⁻¹*y ∈ rootLevel σ n l) : F (w*x.val) = F (w*y.val) := by
  have he := hF (w*x.val) (x.val⁻¹*y.val) h
  rwa [show w*x.val*(x.val⁻¹*y.val) = w*y.val by group, eq_comm] at he

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem Induced.levi (hF : Induced τ χ s F) {m : bigU σ n} {a : Kˣ}
    {h : smallGroup σ n} (hm : Levi m a h) (g : bigU σ n) :
    F (m*g) = inducing χ k n s a • τ h (F g) := by
  simpa only [mul_one] using hF _ _ _ hm 1 (LocalV2.unip σ n).one_mem g

theorem averages_extend (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hn : n < 2) (hw : Weyl w)
    (hF : Induced τ χ s F) (hB : Induced τ χ s B) (h₀ : F 1 = 0) (h₁ : B 1 = 0)
    {ι : Type} (t : Finset ι) (r : ι → unip σ n) (b c : ℂ)
    (h : ∀ x : unip σ n, b • (∑ i ∈ t, B (w*(x*r i).val)) =
      c • (∑ i ∈ t, F (w*(x*r i).val))) :
    b • (∑ i ∈ t, fun g => B (g*(r i).val)) =
      c • (∑ i ∈ t, fun g => F (g*(r i).val)) := by
  funext g
  simp only [Pi.smul_apply, Finset.sum_apply]
  rcases open_cell hdeg hn hw g with hg | ⟨p,hp,x,rfl⟩
  · obtain ⟨m,a,h,hm,_,u,hu,rfl⟩ := split_parabolic hdeg hn hg
    have hF₀ (i) : F (m*u*(r i).val) = 0 := by
      rw [hF m a h hm u hu, ← mul_one (r i).val, hF.unip, h₀, map_zero, smul_zero]
    have hB₀ (i) : B (m*u*(r i).val) = 0 := by
      rw [hB m a h hm u hu, ← mul_one (r i).val, hB.unip, h₁, map_zero, smul_zero]
    simp only [hF₀, hB₀, Finset.sum_const_zero, smul_zero]
  · obtain ⟨m,a,h',hm,_,u,hu,rfl⟩ := split_parabolic hdeg hn hp
    have h' := congrArg (fun v => inducing χ k n s a • τ h' v) (h x)
    simp only [Subgroup.coe_mul, map_smul] at h'
    simp only [mul_assoc (m*u), mul_assoc w, hB m a _ hm u hu, hF m a _ hm u hu,
      ← Finset.smul_sum, ← map_sum]
    rw [smul_comm b, smul_comm c]
    exact h'

theorem dilation_average (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hn : n < 2) (hw : Weyl w) (hF : Induced τ χ s F) (h₀ : F 1 = 0)
    {l : ℕ} (hl : 1 ≤ l) (hL : FixedAt σ F l)
    {t : bigU σ n} {e : unip σ n ≃* unip σ n}
    (ht : t.val.val = diagonal (torus n (tpow k K 1)⁻¹))
    (het : ∀ u, (e u).val = t*u.val*t⁻¹) (he : Dilates e)
    (hT : FixedAt σ (fun x => F (x*t)) l) :
    ∃ S : Finset (unip σ n ⧸ rootLevel σ n l), S.Nonempty ∧
      ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ) •
        (∑ i ∈ S, fun g => F (g*(Quotient.out i).val*t)) =
      inducing χ k n s (flipUnit σ (firstT k K)) •
        (∑ i ∈ S, fun g => F (g*(Quotient.out i).val)) := by
  let D := rootLevel σ n l
  let d := Fintype.card k ^ (2*(n+1))
  have hd : 0 < d := pow_pos Fintype.card_pos _
  have heD := he.into_level hdeg hσ hn l
  have hi := dilation_index ho hdeg hσ hn l hl e he
  obtain ⟨S,hS,hS'⟩ := ball_classes D e heD hi hd (2*l)
  obtain ⟨E,hE⟩ := quotient_contraction D e heD hi hd
  have hm := dilation_levi ht
  have hB := hF.translate t
  have h₁ : F (1*t) = 0 := by rw [one_mul, ← mul_one t, hF.levi hm, h₀, map_zero, smul_zero]
  refine ⟨S,hS,averages_extend hdeg hn hw hF hB h₀ h₁ S Quotient.out _ _ ?_⟩
  intro x
  refine ball_scale hS' (fun u => F (w*u.val)) (fun u => F (w*u.val*t))
    (hL.congr w) (hT.congr w) (hF.outside_zero h₀ hdeg hσ hn hw hL he)
    (hB.outside_zero h₁ hdeg hσ hn hw hT he) e E hE _ ?_ x
  intro u
  rw [het, show w*(t*u.val*t⁻¹)*t = (w*t*w⁻¹)*(w*u.val) by group,
    hF.levi (hw.conj_levi hdeg hn hm), map_one]
  rfl

end Averaging

section Kernel

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F B : bigU σ n → V}

def LocallyFixed (σ : K ≃ₐ[LaurentSeries k] K) {n : ℕ} {V : Type} (F : bigU σ n → V) : Prop :=
  ∃ l : ℕ, ∀ i ≥ l, FixedAt σ F i

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
theorem LocallyFixed.diff (hF : LocallyFixed σ F) (hB : LocallyFixed σ B) (c : ℂ) :
    LocallyFixed σ (F - c • B) := by
  obtain ⟨a,ha⟩ := hF
  obtain ⟨b,hb⟩ := hB
  refine ⟨a+b, fun i hi g u hu => ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, ha i (by omega) g u hu, hb i (by omega) g u hu]

omit [AddCommGroup V] [Module ℂ V] in
theorem LocallyFixed.translate (hF : LocallyFixed σ F)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (g : bigU σ n) : LocallyFixed σ (fun x => F (x*g)) := by
  obtain ⟨a,ha⟩ := hF
  obtain ⟨b,hb⟩ := small_conjugate hdeg hσ g⁻¹ a
  refine ⟨b, fun i hi x u hu => ?_⟩
  have hh := hb u ⟨hu.1,hu.2.weaken (tpow_dvd hi)⟩
  rw [inv_inv] at hh
  dsimp only
  rw [show x*u*g = x*g*(g⁻¹*u*g) by group, ha a le_rfl _ _ hh]

theorem Flat.locallyFixed (hf : Flat τ χ f)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    (hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v)
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c) (hs : SmoothAt k χ c)
    (s : ℂ) : LocallyFixed σ (f s) := by
  obtain ⟨l,_,_,h⟩ := hf.open_stabilizer ho hdeg hσ hn hscalar hc hc0 hsc hs
  exact ⟨l, fun i hi x u hu => h s x u ⟨hu.1,hu.2.weaken (tpow_dvd hi)⟩⟩

theorem kernel_at_one (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    (hd : factor (χ (squareT k K) : ℂ) ∣ Q) (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0)
    (R : (bigU σ n → V) →ₗ[ℂ] V) (hF : Induced τ χ s F) (hL : LocallyFixed σ F)
    (hB : Induced τ χ s (fun g => R (fun x => F (x*g)))) (h₀ : F 1 = 0) : R F = 0 := by
  obtain ⟨t,e,ht,het,he⟩ := dilation_data σ hn
  obtain ⟨b,hb⟩ := hL.translate hdeg hσ t
  obtain ⟨a,ha⟩ := hL
  let l := a+b+1
  obtain ⟨S,hS,havg⟩ := dilation_average ho hdeg hσ hn hw hF h₀ (l := l) (by omega)
    (ha l (by omega)) ht het he (hb l (by omega))
  let d := ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ)
  let c := inducing χ k n s (flipUnit σ (firstT k K))
  let v := inducing χ k n s (firstT k K)
  have h₁ (u : unip σ n) : R (fun x => F (x*u.val)) = R F := by
    simpa only [mul_one] using hB.unip u 1
  have h₂ (u : unip σ n) : R (fun x => F (x*u.val*t)) = v • R F := by
    have h := hB.levi (dilation_levi ht) 1
    simp only [mul_one, map_one] at h
    change R (fun x => F (x*t)) = v • R F at h
    simpa only [← mul_assoc] using (hB.unip u t).trans h
  have hh := congrArg R havg
  simp only [map_smul, map_sum, h₁, h₂, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ] at hh
  change d • ((S.card : ℂ) • (v • R F)) = c • ((S.card : ℂ) • R F) at hh
  rw [smul_comm d, smul_comm c, ← mul_smul d v] at hh
  have hne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  have hz := sub_eq_zero.mpr hh
  rw [← smul_sub, ← sub_smul] at hz
  have hsep : d*v ≠ c := regular_separation hdeg σ n hd hs
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hne)).resolve_left (sub_ne_zero.mpr hsep)

end Kernel

section Scalar

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {M' : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

noncomputable def doubleIntegral (w : bigU σ n)
    (T T' : (unip σ n → V) →ₗ[ℂ] V) : (bigU σ n → V) →ₗ[ℂ] V where
  toFun F := T' (fun u => T (fun v => F (w*v.val*(w*u.val))))
  map_add' F B := by
    change T' (fun u => T ((fun v : unip σ n => F (w*v.val*(w*u.val))) +
      (fun v : unip σ n => B (w*v.val*(w*u.val))))) = _
    simp only [map_add]
    exact map_add T' _ _
  map_smul' c F := by
    change T' (fun u => T (c • (fun v : unip σ n => F (w*v.val*(w*u.val))))) = _
    simp only [map_smul]
    exact map_smul T' _ _

theorem scalar_at_point (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w) (hv : Module.finrank ℂ V = 1)
    (hd : factor (χ (squareT k K) : ℂ) ∣ Q) (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0)
    (R : (bigU σ n → V) →ₗ[ℂ] V) :
    ∃ c : ℂ, ∀ F : bigU σ n → V, Induced τ χ s F → LocallyFixed σ F →
      Induced τ χ s (fun g => R (fun x => F (x*g))) → R F = c • F 1 := by
  let Good := fun F => Induced τ χ s F ∧ LocallyFixed σ F ∧
    Induced τ χ s (fun g => R (fun x => F (x*g)))
  by_cases he : ∃ F, Good F ∧ F 1 ≠ 0
  · obtain ⟨B,⟨hB,hB',hR⟩,hne⟩ := he
    have hsp := (finrank_eq_one_iff_of_ne_zero (B 1) hne).mp hv
    have ha (y : V) : ∃ a : ℂ, a • B 1 = y :=
      Submodule.mem_span_singleton.mp (by rw [hsp]; exact Submodule.mem_top)
    obtain ⟨c,hc⟩ := ha (R B)
    refine ⟨c, fun F hF hF' hRF => ?_⟩
    obtain ⟨a,ha⟩ := ha (F 1)
    have hh : Induced τ χ s (fun g => R (fun x => (F - a • B) (x*g))) := by
      have he' : (fun g => R (fun x => (F - a • B) (x*g))) =
          ((fun g => R (fun x => F (x*g))) - a • (fun g => R (fun x => B (x*g)))) := by
        funext g
        change R ((fun x => F (x*g)) - a • (fun x => B (x*g))) = _
        rw [map_sub, map_smul]
        rfl
      rw [he']
      exact hRF.diff hR a
    have hz := kernel_at_one ho hdeg hσ hn hw hd hs R (hF.diff hB a) (hF'.diff hB' a)
      hh (by simp only [Pi.sub_apply, Pi.smul_apply, ha, sub_self])
    rw [map_sub, map_smul, sub_eq_zero] at hz
    rw [hz, ← hc, smul_comm a, ha]
  · refine ⟨0, fun F hF hL hR => ?_⟩
    rw [zero_smul]
    exact kernel_at_one ho hdeg hσ hn hw hd hs R hF hL hR
      (by by_contra h; exact he ⟨F,⟨hF,hL,hR⟩,h⟩)

theorem regular_scalar (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w) (hv : Module.finrank ℂ V = 1)
    (hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c) (hsm : SmoothAt k χ c)
    (hQ : Q ≠ 0) (hd : factor (χ (squareT k K) : ℂ) ∣ Q)
    (hd' : factor (ψ (squareT k K) : ℂ) ∣ Q)
    (hM : Intertwines τ w χ Q M) (hM' : Intertwines τ w ψ Q M')
    (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0)
    (hs' : Q.eval (parameter (Fintype.card k) (-s)) ≠ 0) :
    ∃ z : ℂ, ∀ f, Flat τ χ f → ∀ f', Flat τ ψ f' →
      (∀ v ∈ bigK σ n, f' (-s) v = M f s v) → ∀ g, M' f' (-s) g = z • f s g := by
  have hu : ‖(ψ (squareT k K) : ℂ)‖ = 1 := by rw [hψ, Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]
  obtain ⟨T,hT⟩ := hM.functional ho hdeg hσ hn hw hscalar hc hc0 hsc hsm hQ (hχ _) hd s hs
  obtain ⟨T',hT'⟩ := hM'.functional ho hdeg hσ hn hw hscalar hc hc0 hsc
    (smooth_dual hψ hsc hsm) hQ hu hd' (-s) hs'
  let R := doubleIntegral w T T'
  obtain ⟨z,hz⟩ := scalar_at_point (τ := τ) ho hdeg hσ hn hw hv hd hs R
  refine ⟨z, ?_⟩
  intro f hf f' hf' he g
  have h₁ := hM.induced hf ho hdeg hσ hn hw hψ hQ s hs
  have h₂ := hM'.induced hf' ho hdeg hσ hn hw (dual_revert hdeg hψ) hQ (-s) hs'
  rw [neg_neg] at h₂
  have he' := (hf'.induced (-s)).eq_of_compact hdeg hσ hn h₁ he
  have hR (y : bigU σ n) : R (fun x => f s (x*y)) = M' f' (-s) y := by
    rw [← hT' f' hf' y, he']
    change T' (fun u => T (fun v => f s (w*v.val*(w*u.val)*y))) = _
    simp only [mul_assoc (w*_ ) (w*_ ) y, hT f hf]
  have hL := (hf.locallyFixed ho hdeg hσ hn hscalar hc hc0 hsc hsm s).translate hdeg hσ g
  have hB : Induced τ χ s (fun y => R (fun x => f s (x*y*g))) := by
    simp only [mul_assoc, hR]
    exact h₂.translate g
  have h := hz _ ((hf.induced s).translate g) hL hB
  simpa only [one_mul, hR] using h

end Scalar

section Lift

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F : bigU σ n → V}

theorem height_function (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) :
    ∃ H : bigU σ n → ℝ, (∀ g, 0 < H g) ∧ (∀ v ∈ bigK σ n, H v = 1) ∧
      (∀ g, ∀ v ∈ bigK σ n, H (g*v) = H g) ∧
      ∀ m a h, Levi m a h → ∀ u ∈ unip σ n, ∀ g, H (m*u*g) = absK k a * H g := by
  let δ := modulus (bigK σ n) (unip σ n)
  have hc := compact_commensurable hdeg hσ (n := n)
  have hδ {m : bigU σ n} {a : Kˣ} {h : smallGroup σ n} (hm : Levi m a h)
      {u : bigU σ n} (hu : u ∈ unip σ n) (g : bigU σ n) :
      δ (m*u*g) = (absK k a : ℂ)^(n+1) * δ g := by
    unfold δ
    rw [mul_assoc, modulus_mul _ _ hc (hm.normalizes hn),
      modulus_mul _ _ hc (Subgroup.le_normalizer hu), modulus_unip hdeg hσ hn hu, one_mul,
      modulus_levi ho hdeg hσ hn hm]
  have hh (g : bigU σ n) : ∃ x : ℝ, 0 < x ∧ δ g = (x : ℂ)^(n+1) := by
    obtain ⟨m,a,h,hm,u,hu,v,hv,rfl⟩ := iwasawa_levi hdeg hσ hn g
    exact ⟨absK k a, absK_pos k a, by rw [hδ hm hu, show δ v = 1 from modulus_compact _ hv, mul_one]⟩
  choose H hpos hH using hh
  have hinj (g : bigU σ n) (x : ℝ) (hx : 0 < x) (he : δ g = (x : ℂ)^(n+1)) : H g = x := by
    have h := (hH g).symm.trans he
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h
    exact (pow_left_inj₀ (hpos g).le hx.le (Nat.succ_ne_zero n)).mp h
  have hm (m : bigU σ n) (a : Kˣ) (h : smallGroup σ n) (he : Levi m a h)
      (u : bigU σ n) (hu : u ∈ unip σ n) (g : bigU σ n) : H (m*u*g) = absK k a * H g :=
    hinj _ _ (mul_pos (absK_pos k a) (hpos g)) (by rw [hδ he hu, hH g, Complex.ofReal_mul, mul_pow])
  have hK (v : bigU σ n) (hv : v ∈ bigK σ n) : H v = 1 :=
    hinj _ _ zero_lt_one (by rw [Complex.ofReal_one, one_pow]; exact modulus_compact _ hv)
  refine ⟨H,hpos,hK,?_,hm⟩
  intro g v hv
  obtain ⟨m,a,h,he,u,hu,x,hx,rfl⟩ := iwasawa_levi hdeg hσ hn g
  rw [mul_assoc (m*u), hm m a h he u hu, hm m a h he u hu, hK x hx,
    hK _ ((bigK σ n).mul_mem hx hv)]

theorem Induced.lift (hF : Induced τ χ s F)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    {l : ℕ} (hL : FixedAt σ F l) :
    ∃ f, Flat τ χ f ∧ f s = F ∧ ∀ z, FixedAt σ (f z) l := by
  obtain ⟨H,hpos,hK,hR,hP⟩ := height_function ho hdeg hσ hn
  let f := fun z : ℂ => fun g : bigU σ n => ((H g : ℂ)^(z-s)) • F g
  have h (z : ℂ) : FixedAt σ (f z) l := by
    intro g u hu
    unfold f
    rw [hR g u hu.1, hL g u hu]
  have hi := congruence_finite_index σ n (tpow_mem k K l) (tpow_ne k K l)
  refine ⟨f, ⟨⟨_,congruence_le _ _ _,hi,h⟩,?_,?_⟩, by funext g; simp [f], h⟩
  · intro z m a h hm u hu g
    change f z (m*u*g) = inducing χ k n z a • τ h (f z g)
    unfold f
    rw [hP m a h hm u hu, hF m a h hm u hu, map_smul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (absK_pos k _).le (hpos _).le, smul_smul, smul_smul]
    congr 1
    have hx := Complex.ofReal_ne_zero.mpr (absK_pos k a).ne'
    unfold inducing
    rw [show z + (↑(n+1 : ℕ) : ℂ)/2 = (z-s)+(s + (↑(n+1 : ℕ) : ℂ)/2) by ring,
      Complex.cpow_add (z-s) (s + (↑(n+1 : ℕ) : ℂ)/2) hx]
    ring
  · intro z y v hv
    simp [f, hK v hv]

end Lift

section DualAnnulus

open Polynomial

variable {q : ℕ} {Q : Polynomial ℂ} {ι V : Type} [AddCommGroup V] [Module ℂ V]

theorem parameter_neg (q : ℕ) (s : ℂ) : parameter q (-s) = (parameter q s)⁻¹ := by
  rw [parameter, parameter, Complex.cpow_neg]

theorem div_regular {R Q : Polynomial ℂ} (hd : R ∣ Q) {x : ℂ} (hx : Q.eval x ≠ 0) :
    R.eval x ≠ 0 := by
  obtain ⟨B,rfl⟩ := hd
  rw [eval_mul] at hx
  exact left_ne_zero_of_mul hx

theorem dual_annulus (hq : 1 < q) (d : ℕ) (a : ℂ) (p : ι → ι) (t : Finset ι)
    (F : ℂ → ι → V) (φ : V →ₗ[ℂ] ℂ)
    (hF : ∀ i, WithDen q Q (fun s => φ (F s i))) :
    ∃ (j : ℤ) (P : Polynomial ℂ), ∀ s, Q.eval (parameter q s) ≠ 0 →
      (factor a).eval (parameter q (-s)) ≠ 0 →
      φ (annularValue q d a p t (fun z => F (-z)) (-s)) =
        parameter q s ^ j * (P.eval (parameter q s) /
          (Q * (X^4 - C a)).eval (parameter q s)) := by
  choose A hA he using hF
  have hp : Laurent q (fun s => parameter q s ^ 4) := by
    simpa only [zpow_ofNat] using Laurent.power q 4
  have hb := Laurent.sum t (fun i s => parameter q s ^ 4 * A i s - (a / d) * A (p i) s)
    (fun i => (hp.mul (hA i) hq).sub ((Laurent.const _ _).mul (hA (p i)) hq) hq) hq
  obtain ⟨j,P,hP⟩ := hb
  refine ⟨j,P,?_⟩
  intro s hs hs'
  rw [annular_apply, neg_neg, ← mul_div_assoc, ← hP, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
  have hx := parameter_ne hq s
  rw [factor, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, parameter_neg, inv_pow] at hs'
  have h₁ : parameter q s ^ 4 - a ≠ 0 := by
    intro h
    apply hs'
    rw [← sub_eq_zero.mp h, mul_inv_cancel₀ (pow_ne_zero 4 hx), sub_self]
  rw [factor, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, parameter_neg,
    inv_pow, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only at he
  rw [he i s hs, he (p i) s hs]
  have he' : 1 - a * (parameter q s ^ 4)⁻¹ = (parameter q s ^ 4 - a) / parameter q s ^ 4 := by
    rw [sub_div, div_self (pow_ne_zero 4 hx), div_eq_mul_inv]
  rw [he']
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

end DualAnnulus

section OrbitTest

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem from_orbit (P L : Subgroup G) (w : G) (α : P →* ℂˣ)
    (hα : ∀ p : P, w⁻¹*p.val*w ∈ L → α p = 1) (v : V) :
    ∃ F : G → V, F w = v ∧ (∀ p : P, ∀ g, F (p.val*g) = (α p : ℂ) • F g) ∧
      (∀ g, ∀ u ∈ L, F (g*u) = F g) ∧ (∀ g, F g ≠ 0 → ∃ p : P, ∃ u ∈ L, g = p.val*w*u) := by
  classical
  let S := fun g => ∃ p : P, ∃ u ∈ L, g = p.val*w*u
  let F := fun g => if h : S g then (α h.choose : ℂ) • v else 0
  have hev (p : P) (u : G) (hu : u ∈ L) : F (p.val*w*u) = (α p : ℂ) • v := by
    have h : S (p.val*w*u) := ⟨p,u,hu,rfl⟩
    unfold F
    rw [dite_eq_left h]
    obtain ⟨a,ha,he⟩ := h.choose_spec
    have he' : α (p⁻¹*h.choose) = 1 := by
      apply hα
      change w⁻¹*(p.val⁻¹*h.choose.val)*w ∈ L
      have hh : h.choose.val = p.val*w*u*a⁻¹*w⁻¹ := by
        have hr := congrArg (fun y => y*a⁻¹*w⁻¹) he
        simpa only [mul_inv_cancel_right] using hr.symm
      rw [hh, show w⁻¹*(p.val⁻¹*(p.val*w*u*a⁻¹*w⁻¹))*w = u*a⁻¹ by group]
      exact L.mul_mem hu (L.inv_mem ha)
    rw [map_mul, map_inv, inv_mul_eq_one] at he'
    rw [← he']
  have hZ (g : G) (h : ¬ S g) : F g = 0 := dite_eq_right h
  refine ⟨F, ?_, ?_, ?_, fun g hg => by by_contra h; exact hg (hZ g h)⟩
  · simpa using hev 1 1 L.one_mem
  · intro p g
    by_cases hg : S g
    · obtain ⟨q,u,hu,rfl⟩ := hg
      rw [hev q u hu, ← mul_assoc, ← mul_assoc, ← Subgroup.coe_mul, hev _ _ hu,
        map_mul, Units.val_mul, mul_smul]
    · rw [hZ _ hg, smul_zero]
      apply hZ
      rintro ⟨q,u,hu,he⟩
      refine hg ⟨p⁻¹*q,u,hu,?_⟩
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_assoc, ← mul_assoc q.val, ← he,
        inv_mul_cancel_left]
  · intro g u hu
    by_cases hg : S g
    · obtain ⟨p,a,ha,rfl⟩ := hg
      rw [hev p a ha, mul_assoc, hev _ _ (L.mul_mem ha hu)]
    · rw [hZ _ hg]
      apply hZ
      rintro ⟨q,a,ha,he⟩
      refine hg ⟨q,a*u⁻¹,L.mul_mem ha (L.inv_mem hu),?_⟩
      rw [← mul_assoc, ← he, mul_inv_cancel_right]

end OrbitTest

section ParabolicChar

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

omit [Fintype k] in
theorem parabolic_character (hdeg : Module.finrank (LaurentSeries k) K = 2) (hn : n < 2)
    (χ : Kˣ →* ℂˣ) (ξ : smallGroup σ n →* ℂˣ) :
    ∃ α : parabolic σ n →* ℂˣ, ∀ p : parabolic σ n, ∀ (a : Kˣ) (h : smallGroup σ n),
      p.val.val.val 0 0 = (a : K) →
      (∀ i, p.val.val.val (mid n i) (mid n i) = h.val.val i i) → α p = χ a * ξ h := by
  have hs (p : parabolic σ n) : ∃ (a : Kˣ) (h : smallGroup σ n), p.val.val.val 0 0 = (a : K) ∧
      ∀ i, p.val.val.val (mid n i) (mid n i) = h.val.val i i := by
    obtain ⟨m,a,h,hm,hi,_⟩ := split_parabolic hdeg hn p.property
    exact ⟨a,h,(hi 0).symm.trans hm.1, fun i => (hi _).symm.trans (hm.2.2.1 i i)⟩
  choose A B hA hB using hs
  have he (g h : smallGroup σ n) (hh : ∀ i, g.val.val i i = h.val.val i i) : g = h := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    rw [show j = i by omega]
    exact hh i
  have h1 : A 1 = 1 := Units.ext ((hA 1).symm.trans (Matrix.one_apply_eq _))
  have h2 : B 1 = 1 := he _ _ (fun i => by
    rw [← hB]; exact (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm)
  have h3 (p q) : A (p*q) = A p * A q := by
    apply Units.ext
    rw [Units.val_mul, ← hA, ← hA, ← hA]
    exact parabolic_mul_diag hn p.property q.property 0
  have h4 (p q) : B (p*q) = B p * B q := by
    apply he
    intro i
    rw [← hB]
    change (p.val*q.val).val.val _ _ = ((B p).val.val * (B q).val.val) i i
    rw [parabolic_mul_diag hn p.property q.property, hB, hB, Matrix.mul_apply]
    interval_cases n
    · exact Fin.elim0 i
    · fin_cases i; rw [Fin.sum_univ_one]; rfl
  let α : parabolic σ n →* ℂˣ := {
    toFun := fun p => χ (A p) * ξ (B p)
    map_one' := by rw [h1,h2,map_one,map_one,one_mul]
    map_mul' := fun p q => by rw [h3,h4,map_mul,map_mul,mul_mul_mul_comm] }
  refine ⟨α,fun p a h ha hh => ?_⟩
  change χ (A p) * ξ (B p) = _
  rw [show A p = a from Units.ext ((hA p).symm.trans ha),
    he (B p) h (fun i => (hB p i).symm.trans (hh i))]

end ParabolicChar

section OrbitSupport

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

omit [Fintype k] in
theorem first_column_test (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    {l : ℕ} (hl : 1 ≤ l) {u : unip σ n} {p b : bigU σ n}
    (hp : p ∈ parabolic σ n) (hb : b ∈ congruence σ n (tpow k K l))
    (he : w*u.val = p*w*b) : u ∈ rootLevel σ n l := by
  let v := w*b⁻¹*w⁻¹
  have hv : Near (tpow k K l) v :=
    ((congruence _ _ _).inv_mem hb).2.conjugate (hw.compact hn)
  have hh : w*(u⁻¹).val*w = v*p⁻¹ := by
    have h := congrArg (fun g => w*g⁻¹) he
    simp only [mul_inv_rev, hw.inv hn, ← mul_assoc] at h
    unfold v
    rw [hw.inv hn]
    exact h
  have hc (i) : (w.val.val * (u⁻¹).val.val.val * w.val.val) i 0 =
      v.val.val i 0 * (p⁻¹).val.val 0 0 := by
    change (w*(u⁻¹).val*w).val.val i 0 = _
    rw [hh, mul_first _ _ (parabolic_col ((parabolic _ _).inv_mem hp))]
  have hr : (tpow k K l)⁻¹ ∉ ints k K := by
    intro h
    exact tpow_proper hdeg σ hσ ((tpow_dvd hl).trans ⟨_,h,(mul_inv_cancel₀ (tpow_ne k K l)).symm⟩)
  have hi := perturb_unit hdeg σ hσ hr (hv.diag 0) one_ne_zero
    (by rw [inv_one]; exact Subring.one_mem _)
  rw [add_comm, sub_add_cancel] at hi
  have h₀ : (w.val.val * (u⁻¹).val.val.val * w.val.val) 0 0 = 1 := by
    interval_cases n
    · obtain ⟨z,_,hu⟩ := root_two (u⁻¹)
      rw [hw.two,hu]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · obtain ⟨x,z,_,hu⟩ := root_three (u⁻¹)
      rw [hw.three,hu]
      simp [Matrix.mul_apply, Fin.sum_univ_three,up3]
  have hi' : (p⁻¹).val.val 0 0 ∈ ints k K := by
    rw [eq_inv_of_mul_eq_one_right ((hc 0).symm.trans h₀)]
    exact hi.2
  have hx (i : Fin (n+2)) (h : i ≠ 0) :
      Deep k (tpow k K l) ((w.val.val * (u⁻¹).val.val.val * w.val.val) i 0) := by
    rw [hc]
    exact (hv.off h).mul hi'
  apply (rootLevel σ n l).inv_mem_iff.mp
  interval_cases n
  · obtain ⟨z,hz,hu⟩ := root_two (u⁻¹)
    apply (rootLevel_two hu hz l).mpr
    rw [hu] at hx
    simpa [hw.two,Matrix.mul_apply,Fin.sum_univ_two] using hx 1 (by decide)
  · obtain ⟨x,z,hz,hu⟩ := root_three (u⁻¹)
    apply (rootLevel_three hdeg hσ hu hz l).mpr
    rw [hu] at hx
    constructor
    · simpa [hw.three,up3,Matrix.mul_apply,Fin.sum_univ_three] using hx 1 (by decide)
    · simpa [hw.three,up3,Matrix.mul_apply,Fin.sum_univ_three] using hx 2 (by decide)

end OrbitSupport

section TestVector

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

theorem test_vector (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hn : n < 2) (hw : Weyl w) (ξ : smallGroup σ n →* ℂˣ)
    (hξ : ∀ g v, τ g v = (ξ g : ℂ) • v)
    {c d : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c)
    (hs : SmoothAt k χ c) (hd : d ∈ ints k K) (hd0 : d ≠ 0) (ht : TorusFix τ d)
    (v : V) (hv : v ≠ 0) :
    ∃ (l : ℕ) (f : ℂ → bigU σ n → V), 1 ≤ l ∧ Flat τ χ f ∧
      (∀ z, FixedAt σ (f z) l) ∧ (∀ z, f z w = v) ∧
      ∀ z, ∀ u : unip σ n, u ∉ rootLevel σ n l → f z (w*u.val) = 0 := by
  obtain ⟨r,hr,hr0,_,_,hrd,hrc⟩ := common_depth hdeg σ hσ hd hd0 hc hc0 hsc
  obtain ⟨l,hl,hlr⟩ := depth_power hr hr0
  let L := congruence σ n (tpow k K l)
  obtain ⟨α,hα⟩ := parabolic_character hdeg hn χ ξ
  have hfix (p : parabolic σ n) (hp : w⁻¹*p.val*w ∈ L) : α p = 1 := by
    have hp' := hp.2.conjugate (hw.compact hn)
    rw [show w*(w⁻¹*p.val*w)*w⁻¹ = p.val by group] at hp'
    obtain ⟨m,a,h,hm,hi,_⟩ := split_parabolic hdeg hn p.property
    have ha := (hi 0).symm.trans hm.1
    have hh (i) := (hi _).symm.trans (hm.2.2.1 i i)
    have hx : χ a = 1 := hs a (hrc.trans (hlr.trans (by rw [← ha]; exact hp'.diag _)))
    have hy : ξ h = 1 := by
      have hτ := ht h (fun i => hrd.trans (hlr.trans (by rw [← hh]; exact hp'.diag _))) v
      rw [hξ] at hτ
      apply Units.ext
      exact (smul_left_injective ℂ hv) (hτ.trans (one_smul ℂ v).symm)
    rw [hα p a h ha hh, hx, hy, one_mul]
  obtain ⟨F,hFw,hP,hL,hS⟩ := from_orbit _ _ w α hfix v
  let b := -((↑(n+1 : ℕ) : ℂ)/2)
  have hF : Induced τ χ b F := by
    intro m a h hm u hu g
    have hp := parabolic_of_diagonal (hm.diagonal_eq hn)
    obtain ⟨hu',hD⟩ := root_entries hn hu
    let p : parabolic σ n := ⟨m*u,(parabolic σ n).mul_mem hp hu'⟩
    have hh (i) : p.val.val.val i i = m.val.val i i := by
      change (m*u).val.val i i = _
      rw [parabolic_mul_diag hn hp hu', hD, mul_one]
    have ha := hα p a h ((hh 0).trans hm.1) (fun i => (hh _).trans (hm.2.2.1 i i))
    change F (p.val*g) = _
    rw [hP,ha,Units.val_mul,mul_smul,hξ]
    simp [inducing,b]
  obtain ⟨f,hf,he,hR⟩ := hF.lift ho hdeg hσ hn (l := l) hL
  refine ⟨l,f,hl,hf,hR,fun z => ?_,?_⟩
  · rw [hf.2.2 z b w (hw.compact hn), he, hFw]
  · intro z u hu
    have hz : F (w*u.val) = 0 := by
      by_contra h
      obtain ⟨p,b,hb,he⟩ := hS _ h
      exact hu (first_column_test hdeg hσ hn hw hl p.property hb he)
    obtain ⟨m,a,h,hm,u',hu',v',hv',he'⟩ := iwasawa_levi hdeg hσ hn (w*u.val)
    rw [← he, he', hf.induced b _ _ _ hm _ hu', smul_eq_zero] at hz
    have hzero := (τ h).injective (((hz.resolve_left (inducing_ne _ _ _ _ _))).trans
      (map_zero (τ h)).symm)
    rw [he', hf.induced z _ _ _ hm _ hu', hf.2.2 z b v' hv', hzero, map_zero, smul_zero]

end TestVector

section TestValue

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

theorem rootWeight_ne (σ : K ≃ₐ[LaurentSeries k] K) (n l : ℕ) : rootWeight σ n l ≠ 0 := by
  have hi := congruence_finite_index σ n (tpow_mem k K l) (tpow_ne k K l)
  have h : (bigK σ n).Commensurable (congruence σ n (tpow k K l)) :=
    ⟨⟨by rw [Subgroup.relIndex_eq_one.mpr (congruence_le _ _ _)]; decide⟩,⟨hi.index_ne_zero⟩⟩
  exact ratio_ne (h.comap (unip σ n).subtype)

theorem test_value (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hQ : Q ≠ 0) (hM : Intertwines τ w χ Q M)
    {l : ℕ} (hf : Flat τ χ f) (hL : ∀ z, FixedAt σ (f z) l)
    {v : V} (hv : ∀ z, f z w = v)
    (hZ : ∀ z, ∀ u : unip σ n, u ∉ rootLevel σ n l → f z (w*u.val) = 0)
    {s : ℂ} (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0) :
    M f s 1 = rootWeight σ n l • v := by
  classical
  let D := rootLevel σ n l
  let o := ((1 : unip σ n) : unip σ n ⧸ D)
  have hq := Fintype.one_lt_card (α := k)
  obtain ⟨R,hR⟩ := hM.at_level hf hdeg hσ 1 (m := l)
    (by intro z x u hu; simpa only [mul_one] using hL z x u hu)
  apply linear_separate
  intro φ
  let b := φ (rootWeight σ n l • v)
  have hb : WithDen (Fintype.card k) Q (fun _ => b) :=
    ⟨_,(Laurent.const _ b).mul (show Laurent (Fintype.card k)
      (fun z => Q.eval (parameter (Fintype.card k) z)) from ⟨0,Q,by simp⟩) hq,
      fun z hz => (mul_div_cancel_right₀ b hz).symm⟩
  refine (hM.withDen hf 1 φ).agree hb hq hQ R ?_ s hs
  intro z hz
  apply (hR z hz φ).unique
  have hm (i : unip σ n ⧸ D) : Quotient.out i ∈ D ↔ i = o := by
    have he : (↑(Quotient.out i) : unip σ n ⧸ D) = i := QuotientGroup.out_eq' i
    rw [← show (↑(Quotient.out i) : unip σ n ⧸ D) = o ↔ i = o by rw [he]]
    unfold o
    rw [QuotientGroup.eq, mul_one, D.inv_mem_iff]
  let A := fun i : unip σ n ⧸ D => rootWeight σ n l * φ (f z (w*(Quotient.out i).val*1))
  have hA : HasSum A (A o) := hasSum_single o (by
    intro i hi
    unfold A
    rw [mul_one, hZ z _ (mt (hm i).mp hi), map_zero, mul_zero])
  change HasSum A b
  suffices e : A o = b by rw [← e]; exact hA
  unfold A b
  rw [mul_one, hL z w (Quotient.out o).val ((hm o).mpr rfl), hv, map_smul, smul_eq_mul]

end TestValue

section Family

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {M' : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  [AddCommGroup V] [Module ℂ V] in
theorem compact_fixed {l : ℕ} (h : ∀ z, FixedAt σ (f z) l)
    {g : bigU σ n} (hg : g ∈ bigK σ n) : PointFix f g l := by
  intro z x u hu
  have hi := (bigK σ n).inv_mem hg
  have h' : g⁻¹*u*g ∈ congruence σ n (tpow k K l) :=
    ⟨(bigK σ n).mul_mem ((bigK σ n).mul_mem hi hu.1) hg, by
      simpa only [inv_inv] using hu.2.conjugate hi⟩
  rw [show x*u*g = x*g*(g⁻¹*u*g) by group, h z _ _ h']

theorem Intertwines.lift (hM : Intertwines τ w χ Q M) (hf : Flat τ χ f)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    (hscalar : ∀ h, ∃ b : ℂ, ∀ v, τ h v = b • v)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    {c : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c) (hsm : SmoothAt k χ c)
    (hQ : Q ≠ 0) (hd : factor (χ (squareT k K) : ℂ) ∣ Q)
    {l : ℕ} (hL : ∀ z, FixedAt σ (f z) l) {s : ℂ} (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0) :
    ∃ f', Flat τ ψ f' ∧ f' (-s) = M f s ∧ ∀ z, FixedAt σ (f' z) l := by
  obtain ⟨T,hT⟩ := hM.functional ho hdeg hσ hn hw hscalar hc hc0 hsc hsm hQ (hχ _) hd s hs
  apply (hM.induced hf ho hdeg hσ hn hw hψ hQ s hs).lift ho hdeg hσ hn
  intro g u hu
  rw [← hT f hf, ← hT f hf]
  apply congrArg T
  funext x
  rw [← mul_assoc, hL s _ _ hu]

open Polynomial in
theorem composite_formula (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    (hQ : Q ≠ 0) (ha : ‖(ψ (squareT k K) : ℂ)‖ = 1)
    (hd' : factor (ψ (squareT k K) : ℂ) ∣ Q)
    (hM : Intertwines τ w χ Q M) (hM' : Intertwines τ w ψ Q M') (hf : Flat τ χ f)
    {l : ℕ} (hl : 1 ≤ l) (φ : V →ₗ[ℂ] ℂ) :
    ∃ (j : ℤ) (P : Polynomial ℂ), ∀ s, Q.eval (parameter (Fintype.card k) s) ≠ 0 →
      Q.eval (parameter (Fintype.card k) (-s)) ≠ 0 →
      ∀ f', Flat τ ψ f' → f' (-s) = M f s → (∀ z, FixedAt σ (f' z) l) →
      φ (M' f' (-s) w) = parameter (Fintype.card k) s ^ j *
        (P.eval (parameter (Fintype.card k) s) /
          (Q * (X^4 - C (ψ (squareT k K) : ℂ))).eval (parameter (Fintype.card k) s)) := by
  let q := Fintype.card k
  let d := q^(2*(n+1))
  let a := (ψ (squareT k K) : ℂ)
  let F := sample l w w (M f)
  have hq : 1 < q := Fintype.one_lt_card
  obtain ⟨p,t,h⟩ := uniform_formula ho hdeg hσ hn hw hQ ha hd' hM' hl
  have hF (i) : WithDen q Q (fun s => φ (F s i)) := by
    simp only [F,sample,map_smul,smul_eq_mul]
    exact (hM.withDen hf _ φ).mul_laurent (Laurent.const _ _) hq
  obtain ⟨j,P,hP⟩ := dual_annulus hq d a p t F φ hF
  refine ⟨j,P,?_⟩
  intro s hs hs' f' hf' he hL
  rw [h (-s) hs' f' hf' w (compact_fixed hL (hw.compact hn)), ← hP s hs (div_regular hd' hs')]
  simp only [annularValue, F, sample, neg_neg, he]
  rfl

end Family

section Axis

open Polynomial ComplexConjugate

theorem parameter_conj (q : ℕ) (s : ℂ) : conj (parameter q s) = parameter q (conj s) := by
  have hq : (q : ℂ).arg = 0 := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (by positivity)]
  have h := Complex.cpow_conj (q:ℂ) (-s) (by rw [hq]; exact Real.pi_pos.ne)
  rw [map_neg, map_natCast] at h
  exact h.symm

theorem axis_regular {q : ℕ} (hq : 1 < q) {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    ∃ s : ℂ, conj s = -s ∧ Q.eval (parameter q s) ≠ 0 ∧ Q.eval (parameter q (-s)) ≠ 0 := by
  let U := Set.Ioo (-Real.pi) Real.pi
  let x := fun r : ℝ => Complex.exp (r*Complex.I)
  have hx : Set.InjOn x U := by
    intro r hr t ht he
    have h := congrArg Complex.log he
    unfold x at h
    rw [Complex.log_exp (by simpa using hr.1) (by simpa using hr.2.le),
      Complex.log_exp (by simpa using ht.1) (by simpa using ht.2.le)] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)
  have hinf : (x '' U).Infinite := (Set.Ioo_infinite (neg_lt_self Real.pi_pos)).image hx
  let S := Q.roots.toFinset
  have hfin : (↑S ∪ (conj '' (↑S : Set ℂ)) : Set ℂ).Finite :=
    S.finite_toSet.union (S.finite_toSet.image _)
  obtain ⟨y,⟨r,_,rfl⟩,hy⟩ := hinf.exists_notMem_finite hfin
  let L := Real.log (q : ℝ)
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hL : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq').ne'
  let s := -(r * Complex.I) / (L : ℂ)
  have hcon : conj s = -s := by simp [s,neg_div]
  have hpar : parameter q s = x r := by
    rw [parameter, Complex.cpow_def_of_ne_zero (by exact_mod_cast (show q ≠ 0 by omega)),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    unfold s x
    congr 1
    change (L : ℂ) * _ = _
    field_simp
  refine ⟨s,hcon,?_,?_⟩
  · rw [hpar]
    intro h
    apply hy
    exact Or.inl (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h))
  · rw [← hcon, ← parameter_conj, hpar]
    intro h
    apply hy
    exact Or.inr ⟨_,Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h),star_star _⟩

end Axis

section AxisReduction

open Polynomial ComplexConjugate

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {M' : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

def Detects (τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)) (χ ψ : Kˣ →* ℂˣ) (Q : Polynomial ℂ)
    (M M' : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V) : Prop :=
  ∀ (s : ℂ), conj s = -s → Q.eval (parameter (Fintype.card k) s) ≠ 0 →
    Q.eval (parameter (Fintype.card k) (-s)) ≠ 0 →
    ∀ (l : ℕ) f, Flat τ χ f → (∀ z, FixedAt σ (f z) l) →
    ∀ f', Flat τ ψ f' → (∀ z, FixedAt σ (f' z) l) → f' (-s) = M f s →
      ∀ φ : V →ₗ[ℂ] ℂ, φ (M f s 1) ≠ 0 → M' f' (-s) ≠ 0

theorem scalar_identity_of_axis (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w) (hv : Module.finrank ℂ V = 1)
    {ξ : smallGroup σ n →* ℂˣ} (hξ : ∀ g v, τ g v = (ξ g : ℂ) • v)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    {c d : K} (hc : c ∈ ints k K) (hc0 : c ≠ 0) (hsc : σ c = c) (hsm : SmoothAt k χ c)
    (hdi : d ∈ ints k K) (hd0 : d ≠ 0) (ht : TorusFix τ d)
    (hQ : Q ≠ 0) (hd : factor (χ (squareT k K) : ℂ) ∣ Q)
    (hd' : factor (ψ (squareT k K) : ℂ) ∣ Q)
    (hM : Intertwines τ w χ Q M) (hM' : Intertwines τ w ψ Q M')
    (hdet : Detects τ χ ψ Q M M') : ScalarIdentity τ χ ψ Q M M' := by
  classical
  have hntr : Nontrivial V := by
    by_contra! h
    have hzero : Module.finrank ℂ V = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨v,hv0⟩ := exists_ne (0 : V)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv0
  obtain ⟨l,f,hl,hf,hL,hv',hZ⟩ := test_vector ho hdeg hσ hn hw ξ hξ hc hc0 hsc hsm hdi hd0 ht v hv0
  have hscalar : ∀ h, ∃ b : ℂ, ∀ x, τ h x = b • x := fun h => ⟨ξ h,hξ h⟩
  let q := Fintype.card k
  let a := (ψ (squareT k K) : ℂ)
  have hu : ‖a‖ = 1 := by unfold a; rw [hψ, Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]
  let R : Polynomial ℂ := Q * (X^4 - C a)
  have hR : R ≠ 0 := mul_ne_zero hQ (by
    intro h
    have h' := congrArg (eval 0) h
    have ha : a ≠ 0 := (ψ _).ne_zero
    simp [ha] at h')
  obtain ⟨j,P,hP⟩ := composite_formula ho hdeg hσ hn hw hQ hu hd' hM hM' hf hl φ
  let γ := fun s => parameter q s ^ j * (P.eval (parameter q s) / R.eval (parameter q s))
  have hh (s : ℂ) (hs : Q.eval (parameter q s) ≠ 0) (hs' : Q.eval (parameter q (-s)) ≠ 0) :
      ∀ A, Flat τ χ A → ∀ B, Flat τ ψ B → (∀ x ∈ bigK σ n, B (-s) x = M A s x) →
        ∀ g, M' B (-s) g = γ s • A s g := by
    obtain ⟨z,hz⟩ := regular_scalar ho hdeg hσ hn hw hv hscalar hχ hψ hc hc0 hsc hsm
      hQ hd hd' hM hM' hs hs'
    obtain ⟨f',hf',he,hL'⟩ := hM.lift hf ho hdeg hσ hn hw hscalar hχ hψ hc hc0 hsc hsm hQ hd hL hs
    have heq := hP s hs hs' f' hf' he hL'
    rw [hz f hf f' hf' (fun x _ => congrFun he x), hv', map_smul, smul_eq_mul, hφ, mul_one] at heq
    exact (show z = γ s from heq) ▸ hz
  refine ⟨j,P,R,?_,hR,fun A hA s hs hs' _ => hh s hs (by
    rw [parameter, neg_neg]; exact hs') A hA⟩
  intro hzero
  obtain ⟨s,hcon,hs,hs'⟩ := axis_regular (q := q) Fintype.one_lt_card hQ
  obtain ⟨f',hf',he,hL'⟩ := hM.lift hf ho hdeg hσ hn hw hscalar hχ hψ hc hc0 hsc hsm hQ hd hL hs
  have hne : φ (M f s 1) ≠ 0 := by
    rw [test_value hdeg hσ hQ hM hf hL hv' hZ hs,map_smul,smul_eq_mul,hφ,mul_one]
    exact rootWeight_ne σ n l
  apply hdet s hcon hs hs' l f hf hL f' hf' hL' he φ hne
  funext g
  rw [hh s hs hs' f hf f' hf' (fun x _ => congrFun he x)]
  simp [γ,hzero]

end AxisReduction

section Antisymmetric

open Filter Topology

variable {G : Type} [Group G]

theorem ball_permutation {D J : Subgroup G} {t : Finset (G ⧸ D)}
    (ht : ∀ x : G, (x : G ⧸ D) ∈ t ↔ x ∈ J)
    (F : G ⧸ D → ℂ) {x : G} (hx : x ∈ J) :
    (∑ i ∈ t, F (x * Quotient.out i)) = ∑ i ∈ t, F i := by
  let E : (G ⧸ D) ≃ (G ⧸ D) := MulAction.toPerm x
  have hE (i : G ⧸ D) : (↑(x * Quotient.out i) : G ⧸ D) = E i := by
    change x • ((Quotient.out i : G) : G ⧸ D) = x • i
    rw [QuotientGroup.out_eq']
  have hm (i : G ⧸ D) : E i ∈ t ↔ i ∈ t := by
    rw [← hE, ht, J.mul_mem_cancel_left hx, ← ht, QuotientGroup.out_eq']
  exact Finset.sum_bij' (fun i _ => E i) (fun i _ => E.symm i)
    (fun i hi => (hm i).mpr hi)
    (fun i hi => (hm _).mp (by rw [E.apply_symm_apply]; exact hi))
    (fun i _ => E.symm_apply_apply i) (fun i _ => E.apply_symm_apply i)
    (fun i _ => congrArg F (hE i))

theorem antisymmetric_zero {D J : Subgroup G} {t : Finset (G ⧸ D)}
    (ht : ∀ x : G, (x : G ⧸ D) ∈ t ↔ x ∈ J) (ht' : t.Nonempty)
    (F : G ⧸ D → ℂ) (hF : ∀ x : G, F (x⁻¹ : G) = -F x) : ∑ i ∈ t, F i = 0 := by
  let A := fun i j : G ⧸ D => F ((Quotient.out i)⁻¹ * Quotient.out j)
  have h₁ : ∑ i ∈ t, ∑ j ∈ t, A i j = t.card * ∑ i ∈ t, F i := by
    have h (i) (hi : i ∈ t) : ∑ j ∈ t, A i j = ∑ j ∈ t, F j := by
      apply ball_permutation ht
      rw [J.inv_mem_iff, ← ht, QuotientGroup.out_eq']
      exact hi
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  have h₂ : (∑ i ∈ t, ∑ j ∈ t, A i j) = -(∑ i ∈ t, ∑ j ∈ t, A i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold A
    rw [← hF, mul_inv_rev, inv_inv]
  rw [h₁] at h₂
  have hzero : (t.card : ℂ) * ∑ i ∈ t, F i = 0 := by
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    rw [mul_zero, two_mul, ← neg_eq_iff_add_eq_zero, h₂.symm]
  exact (mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ht').ne')

theorem antisymmetric_hasSum (D : Subgroup G) (e : G ≃* G)
    (he : D.map e.toMonoidHom ≤ D) {d : ℕ}
    (hi : (D.map e.toMonoidHom).relIndex D = d) (hd : 0 < d)
    (hc : ∀ x, ∃ m : ℕ, e^[m] x ∈ D)
    {F : G ⧸ D → ℂ} {z : ℂ} (hF : HasSum F z) (ha : ∀ x : G, F (x⁻¹ : G) = -F x) : z = 0 := by
  classical
  by_contra hz
  have hh : ∀ᶠ s : Finset (G ⧸ D) in atTop, ∑ i ∈ s, F i ≠ 0 :=
    hF.eventually (eventually_ne_nhds hz)
  obtain ⟨s,hs⟩ := eventually_atTop.1 hh
  choose m hm using hc
  let b := fun i : G ⧸ D => m (Quotient.out i)
  obtain ⟨t,ht,ht'⟩ := ball_classes D e he hi hd (s.sup b)
  apply hs t _ (antisymmetric_zero ht' ht F ha)
  intro i h
  rw [← QuotientGroup.out_eq' i, ht']
  change e^[s.sup b] (Quotient.out i) ∈ D
  have hle : m (Quotient.out i) ≤ s.sup b := Finset.le_sup (f := b) h
  have hreach (j : ℕ) (h : m (Quotient.out i) ≤ j) : e^[j] (Quotient.out i) ∈ D := by
    induction j, h using Nat.le_induction with
    | base => exact hm _
    | succ j _ ih =>
      rw [Function.iterate_succ_apply']
      exact he (Subgroup.mem_map_of_mem _ ih)
  exact hreach _ hle

end Antisymmetric

section Partner

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

def MatchedPair (p r : bigU σ n) : Prop :=
  p ∈ parabolic σ n ∧ r ∈ parabolic σ n ∧ σ (p.val.val 0 0) = r.val.val 0 0 ∧
    ∀ i : Fin n, p.val.val (mid n i) (mid n i) * r.val.val (mid n i) (mid n i) = 1

def HasPartner (w : bigU σ n) (u : unip σ n) : Prop :=
  ∃ v ∈ bigK σ n, MatchedPair (w*u.val*v⁻¹) (w*u.val⁻¹*v)

theorem partner_compact (hn : n < 2) {w : bigU σ n} (hw : Weyl w)
    {u : unip σ n} (hu : u.val ∈ bigK σ n) : HasPartner w u := by
  refine ⟨u.val*w*u.val,(bigK _ _).mul_mem ((bigK _ _).mul_mem hu (hw.compact hn)) hu,?_⟩
  have hh : w*w = 1 := by nth_rw 2 [← hw.inv hn]; exact mul_inv_cancel w
  rw [show w*u.val*(u.val*w*u.val)⁻¹ = u.val⁻¹ by group,
    show w*u.val⁻¹*(u.val*w*u.val) = u.val by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_right, hh, one_mul]]
  obtain ⟨hp,hd⟩ := root_entries hn u.property
  obtain ⟨hp',hd'⟩ := root_entries hn ((unip σ n).inv_mem u.property)
  exact ⟨hp',hp,by rw [hd',hd,map_one],fun i => by rw [hd',hd,one_mul]⟩

theorem partner_two {w : bigU σ 0} (hw : Weyl w)
    {u : unip σ 0} {z : K} (hu : u.val.val.val = !![1,z;0,1])
    (he : σ z + z = 0) (hz : z ≠ 0) (hi : z⁻¹ ∈ ints k K) : HasPartner w u := by
  have hs := eq_neg_of_add_eq_zero_left he
  obtain ⟨v,hv,hv'⟩ := lower_two σ (-z⁻¹) ((ints k K).neg_mem hi) (by simp [hs])
  rw [neg_neg] at hv'
  have hvi : (v⁻¹).val.val = !![1,0;-z⁻¹,1] := by
    have h : v.val.val * !![1,0;-z⁻¹,1] = 1 := by
      rw [hv']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact left_inv_eq_right_inv v.val.inv_val h
  have hui : (u.val⁻¹).val.val = !![1,-z;0,1] := by
    have h : u.val.val.val * !![1,-z;0,1] = 1 := by
      rw [hu]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact left_inv_eq_right_inv u.val.val.inv_val h
  refine ⟨v,hv,Subgroup.subset_closure ?_,Subgroup.subset_closure ?_,?_,fun i => Fin.elim0 i⟩
  · intro i hi'
    change (w.val.val * u.val.val.val * (v⁻¹).val.val) i 0 = 0
    rw [hw.two,hu,hvi]
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi').elim
    · simp [Matrix.mul_apply,Fin.sum_univ_two,hz]
  · intro i hi'
    change (w.val.val * (u.val⁻¹).val.val * v.val.val) i 0 = 0
    rw [hw.two,hui,hv']
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi').elim
    · simp [Matrix.mul_apply,Fin.sum_univ_two,hz]
  · change σ ((w.val.val * u.val.val.val * (v⁻¹).val.val) 0 0) =
      (w.val.val * (u.val⁻¹).val.val * v.val.val) 0 0
    rw [hw.two,hu,hvi,hui,hv']
    simp [Matrix.mul_apply,Fin.sum_univ_two,hs]

end Partner

section PartnerThree

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

theorem partner_three (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {w : bigU σ 1} (hw : Weyl w)
    {u : unip σ 1} {x z : K} (hu : u.val.val.val = up3 σ x z)
    (he : σ z + σ x * x + z = 0) (hz : z ≠ 0) (hi : z⁻¹ ∈ ints k K) : HasPartner w u := by
  let A := !![1,0,0; x/z, σ z/z,0; z⁻¹,-σ x/z,1]
  let B := !![1,0,0; -x/σ z, z/σ z,0; (σ z)⁻¹,σ x/σ z,1]
  have hs : σ z ≠ 0 := σ.map_ne_zero_iff.mpr hz
  have hsz := aut_involutive hdeg σ z
  have hsx := aut_involutive hdeg σ x
  have h₁ : σ z/z ∈ ints k K := by
    apply integral_of_prod hdeg σ hσ
    rw [map_div₀,hsz,div_mul_div_cancel₀ hs,div_self hz]
    exact Subring.one_mem _
  have h₂ : z/σ z ∈ ints k K := by simpa only [map_div₀,hsz] using conjugate_integral σ h₁
  have h₃ : x/z ∈ ints k K := by
    refine coordinate_integral hdeg hσ ?_ hi
    rw [map_inv₀,map_div₀]
    field_simp
    linear_combination he
  have h₄ : x/σ z ∈ ints k K := by
    refine coordinate_integral hdeg hσ ?_ hi
    rw [map_inv₀,map_div₀,hsz]
    field_simp
    linear_combination he
  have h₅ : σ x/z ∈ ints k K := by simpa only [map_div₀,hsz] using conjugate_integral σ h₄
  have h₆ : σ x/σ z ∈ ints k K := by simpa only [map_div₀] using conjugate_integral σ h₃
  have h₇ : (σ z)⁻¹ ∈ ints k K := by simpa only [map_inv₀] using conjugate_integral σ hi
  have hab : A*B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,B,Matrix.mul_apply,Fin.sum_univ_three] <;> field_simp <;>
      first | ring1 | linear_combination he
  have hunit : (A.map σ).transpose * form 1 K * A = form 1 K := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,form,Matrix.mul_apply,Fin.sum_univ_three,hsz,hsx] <;> field_simp <;>
      first | ring1 | linear_combination he
  obtain ⟨v,hv,hv'⟩ := compact_matrix (n := 1) σ A B (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A,h₁,h₃,h₅,hi,neg_div]) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B,h₂,h₄,h₆,h₇,neg_div]) hab hunit
  have hvi : (v⁻¹).val.val = B :=
    left_inv_eq_right_inv v.val.inv_val (by rw [hv',hab])
  have hui : (u.val⁻¹).val.val = up3 σ (-x) (σ z) := by
    refine left_inv_eq_right_inv u.val.val.inv_val ?_
    rw [hu]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up3, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination he
  refine ⟨v,hv,Subgroup.subset_closure ?_,Subgroup.subset_closure ?_,?_,?_⟩
  · intro i hi'
    change (w.val.val * u.val.val.val * (v⁻¹).val.val) i 0 = 0
    rw [hw.three,hu,hvi]
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi').elim
    · simp [B,up3,Matrix.mul_apply,Fin.sum_univ_three]; field_simp; ring
    · simp [B,up3,Matrix.mul_apply,Fin.sum_univ_three]; field_simp; linear_combination he
  · intro i hi'
    change (w.val.val * (u.val⁻¹).val.val * v.val.val) i 0 = 0
    rw [hw.three,hui,hv']
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi').elim
    · simp [A,up3,Matrix.mul_apply,Fin.sum_univ_three]; field_simp; ring
    · simp [A,up3,Matrix.mul_apply,Fin.sum_univ_three]; field_simp; linear_combination he
  · change σ ((w.val.val * u.val.val.val * (v⁻¹).val.val) 0 0) =
      (w.val.val * (u.val⁻¹).val.val * v.val.val) 0 0
    rw [hw.three,hu,hvi,hui,hv']
    simp [A,B,up3,Matrix.mul_apply,Fin.sum_univ_three,hsz]
  · intro i
    fin_cases i
    change (w.val.val * u.val.val.val * (v⁻¹).val.val) 1 1 *
      (w.val.val * (u.val⁻¹).val.val * v.val.val) 1 1 = 1
    rw [hw.three,hu,hvi,hui,hv']
    have h₈ : z / σ z + x * (σ x / σ z) = -1 := by field_simp; linear_combination he
    simp [A,B,up3,Matrix.mul_apply,Fin.sum_univ_three,h₈]
    field_simp
    linear_combination -he

theorem has_partner (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) {w : bigU σ n} (hw : Weyl w)
    (u : unip σ n) : HasPartner w u := by
  by_cases h : u.val ∈ bigK σ n
  · exact partner_compact hn hw h
  have h₀ : u ∉ rootLevel σ n 0 := fun hu => h (congruence_le _ _ _ hu)
  obtain ⟨e,he⟩ := dilation σ hn
  interval_cases n
  · obtain ⟨z,hz,hu⟩ := root_two u
    obtain ⟨hz0,hi⟩ := outside_two hdeg hσ he hu (l := 0) h₀
    exact partner_two hw hu hz hz0 (hi.mem (tpow_mem _ _ _))
  · obtain ⟨x,z,hz,hu⟩ := root_three u
    obtain ⟨hz0,hi,_⟩ := outside_three hdeg hσ he hu hz (l := 0) h₀
    exact partner_three hdeg hσ hw hu hz hz0 (hi.mem (tpow_mem _ _ _))

end PartnerThree

section Phase

open ComplexConjugate

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
theorem small_inverse {h h' : smallGroup σ n} (hn : n < 2)
    (hh : ∀ i, h.val.val i i * h'.val.val i i = 1) : h' = h⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  apply Subtype.ext
  apply Units.ext
  change h.val.val * h'.val.val = 1
  ext i j
  interval_cases n
  · exact Fin.elim0 i
  · fin_cases i; fin_cases j
    rw [Matrix.mul_apply,Fin.sum_univ_one,Matrix.one_apply_eq]
    exact hh _

theorem MatchedPair.phases {p r : bigU σ n} (hpr : MatchedPair p r)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2)
    {ξ : smallGroup σ n →* ℂˣ} (hu : ∀ g, ‖(ξ g : ℂ)‖ = 1)
    (hξ : ∀ g v, τ g v = (ξ g : ℂ) • v)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    {f' : ℂ → bigU σ n → V} (hf : Flat τ χ f) (hf' : Flat τ ψ f')
    (s : ℂ) (φ : V →ₗ[ℂ] ℂ) :
    ∃ a : ℂ, (∀ g, φ (f s (p*g)) = a * φ (f s g)) ∧
      ∀ g, φ (f' (conj s) (r*g)) = conj a * φ (f' (conj s) g) := by
  obtain ⟨m,a,h,hm,hi,u,hu',hp⟩ := split_parabolic hdeg hn hpr.1
  obtain ⟨m',b,h',hm',hi',u',hu'',hr⟩ := split_parabolic hdeg hn hpr.2.1
  have hb : b = Units.map σ.toRingHom.toMonoidHom a := by
    apply Units.ext
    change (b : K) = σ (a : K)
    rw [← hm'.1, ← hm.1, hi', hi, hpr.2.2.1]
  have hh : h' = h⁻¹ := by
    apply small_inverse hn
    intro i
    rw [← hm.2.2.1, ← hm'.2.2.1, hi, hi']
    exact hpr.2.2.2 i
  have he : (ψ b : ℂ) = conj (χ a : ℂ) := by
    rw [← Complex.inv_eq_conj (hχ a), ← Units.val_inv_eq_inv_val, dual_revert hdeg hψ, inv_inv, hb]
  have hæ : (ξ h' : ℂ) = conj (ξ h : ℂ) := by
    rw [hh,map_inv,Units.val_inv_eq_inv_val,Complex.inv_eq_conj (hu h)]
  have hpow : (absK k b : ℂ) ^ (conj s + ((↑(n+1 : ℕ) : ℂ)/2)) =
      conj ((absK k a : ℂ) ^ (s + ((↑(n+1 : ℕ) : ℂ)/2))) := by
    have harg := Complex.arg_ofReal_of_nonneg (absK_pos k a).le
    have hh' := Complex.cpow_conj (absK k a : ℂ) (s + ((↑(n+1 : ℕ) : ℂ)/2))
      (by rw [harg]; exact Real.pi_pos.ne)
    rw [hb,absK_sigma hdeg hσ]
    simpa [map_ofNat] using hh'
  refine ⟨inducing χ k n s a * (ξ h : ℂ), ?_, ?_⟩
  · intro g
    rw [hp,hf.induced s _ _ _ hm _ hu',hξ,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  · intro g
    rw [hr,hf'.induced (conj s) _ _ _ hm' _ hu'',hξ,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    unfold inducing
    rw [he,hæ,hpow,map_mul,map_mul]
    simp only [mul_assoc]

end Phase

section CompactAverage

open ComplexConjugate

variable {G : Type} [Group G]

theorem representatives (C L : Subgroup G) (hi : (L.subgroupOf C).FiniteIndex) :
    ∃ (b : ℕ) (r : Fin b → G), (∀ i, r i ∈ C) ∧ (∃ i, r i ∈ L) ∧
      ∀ v ∈ C, ∀ F : G → ℂ, (∀ x, ∀ u ∈ L, F (x*u) = F x) →
        ∑ i, F (v * r i) = ∑ i, F (r i) := by
  classical
  let D := L.subgroupOf C
  let : Finite (C ⧸ D) := inferInstance
  let := Fintype.ofFinite (C ⧸ D)
  let E := (Fintype.equivFin (C ⧸ D)).symm
  refine ⟨_,fun i => (Quotient.out (E i)).val,fun i => (Quotient.out (E i)).property,?_,?_⟩
  · let o := ((1 : C) : C ⧸ D)
    refine ⟨E.symm o,?_⟩
    dsimp only
    rw [E.apply_symm_apply]
    have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' o).symm
    change (1 : C)⁻¹ * Quotient.out o ∈ D at h
    rw [inv_one,one_mul] at h
    exact h
  · intro v hv F hF
    let u : C := ⟨v,hv⟩
    let A : (C ⧸ D) ≃ (C ⧸ D) := MulAction.toPerm u
    have he (i : C ⧸ D) : F (v*(Quotient.out i).val) = F (Quotient.out (A i)).val := by
      have hh : (u*Quotient.out i)⁻¹ * Quotient.out (A i) ∈ D := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
        change u • ((Quotient.out i : C) : C ⧸ D) = u • i
        rw [QuotientGroup.out_eq']
      have h := hF (v*(Quotient.out i).val) ((v*(Quotient.out i).val)⁻¹*(Quotient.out (A i)).val) hh
      rwa [mul_inv_cancel_left,eq_comm] at h
    simp only [he]
    exact ((E.trans A).sum_comp (fun i => F (Quotient.out i).val)).trans
      (E.sum_comp (fun i => F (Quotient.out i).val)).symm

end CompactAverage

section Summand

open ComplexConjugate

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

theorem paired_summand (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    {ξ : smallGroup σ n →* ℂˣ} (hu : ∀ g, ‖(ξ g : ℂ)‖ = 1)
    (hξ : ∀ g v, τ g v = (ξ g : ℂ) • v)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    {l b : ℕ} (r : Fin b → bigU σ n) (hr : ∀ i, r i ∈ bigK σ n)
    (hperm : ∀ v ∈ bigK σ n, ∀ F : bigU σ n → ℂ, FixedAt σ F l →
      ∑ i, F (v * r i) = ∑ i, F (r i))
    {f' : ℂ → bigU σ n → V} (hf : Flat τ χ f) (hf' : Flat τ ψ f')
    (hL : ∀ z, FixedAt σ (f z) l) (hL' : ∀ z, FixedAt σ (f' z) l)
    (φ : V →ₗ[ℂ] ℂ) (s : ℂ) (u : unip σ n) :
    (∑ i, φ (f s (w*u.val*r i)) * conj (φ (f' 0 (r i)))) =
      ∑ i, φ (f 0 (r i)) * conj (φ (f' (conj s) (w*u.val⁻¹*r i))) := by
  obtain ⟨v,hv,hpr⟩ := has_partner hdeg hσ hn hw u
  obtain ⟨a,hp,hp'⟩ := hpr.phases hdeg hσ hn hu hξ hχ hψ hf hf' s φ
  let A := fun g => φ (f 0 g) * conj (φ (f' (conj s) (w*u.val⁻¹*g)))
  have hA : FixedAt σ A l := by
    intro x y hy
    unfold A
    rw [hL 0 x y hy, ← mul_assoc, hL' _ _ _ hy]
  change _ = ∑ i, A (r i)
  rw [← hperm v hv A hA]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ := hp (v*r i)
  rw [show w*u.val*v⁻¹*(v*r i) = w*u.val*r i by group] at h₁
  unfold A
  rw [h₁, ← mul_assoc (w*u.val⁻¹) v, hp', hf.2.2 s 0 _ ((bigK _ _).mul_mem hv (hr i)),
    hf'.2.2 (conj s) 0 _ (hr i),map_mul, starRingEnd_self_apply]
  ring

end Summand

section ConjLaurent

open Polynomial ComplexConjugate

variable {q : ℕ} {Q : Polynomial ℂ} {F G : ℂ → ℂ}

theorem conj_eval (Q : Polynomial ℂ) (q : ℕ) (s : ℂ) :
    (Q.map (starRingEnd ℂ)).eval (parameter q s) = conj (Q.eval (parameter q (conj s))) := by
  rw [eval_map,← eval₂_at_apply, ← parameter_conj,starRingEnd_self_apply]

theorem Laurent.conj (h : Laurent q F) :
    Laurent q (fun s => starRingEnd ℂ (F (starRingEnd ℂ s))) := by
  obtain ⟨j,P,hP⟩ := h
  refine ⟨j,P.map (starRingEnd ℂ),?_⟩
  intro s
  dsimp only
  rw [hP,map_mul,map_zpow₀,parameter_conj,starRingEnd_self_apply,conj_eval]

theorem WithDen.reflect (h : WithDen q Q F) :
    WithDen q (Q.map (starRingEnd ℂ)) (fun z => conj (F (conj z))) := by
  obtain ⟨A,hA,he⟩ := h
  refine ⟨_,hA.conj,?_⟩
  intro s hs
  rw [conj_eval] at hs
  have hn : Q.eval (parameter q (conj s)) ≠ 0 := fun h => hs (by rw [h,map_zero])
  dsimp only
  rw [he _ hn,map_div₀,conj_eval]

theorem WithDen.enlarge (h : WithDen q Q F) (hq : 1 < q) (R : Polynomial ℂ) :
    WithDen q (Q*R) F := by
  obtain ⟨A,hA,he⟩ := h
  have hr : Laurent q (fun s => R.eval (parameter q s)) := ⟨0,R,by simp⟩
  refine ⟨_,hA.mul hr hq,?_⟩
  intro s hs
  rw [eval_mul] at hs
  rw [he s (left_ne_zero_of_mul hs), eval_mul, mul_div_mul_right _ _ (right_ne_zero_of_mul hs)]

theorem WithDen.sum {ι : Type} (t : Finset ι) (f : ι → ℂ → ℂ) (hq : 1 < q)
    (h : ∀ i, WithDen q Q (f i)) : WithDen q Q (fun s => ∑ i ∈ t, f i s) := by
  choose A hA he using h
  refine ⟨_, Laurent.sum t A hA hq, ?_⟩
  intro s hs
  dsimp only
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => he i s hs)

theorem reflect_agree (hF : WithDen q Q F) (hG : WithDen q Q G)
    (hq : 1 < q) (R : ℝ) (h : ∀ s : ℂ, R < s.re → F s = conj (G (conj s)))
    (s : ℂ) (hs : Q.eval (parameter q s) ≠ 0) (hs' : Q.eval (parameter q (conj s)) ≠ 0) :
    F s = conj (G (conj s)) := by
  have h₁ := hF.enlarge hq (Q.map (starRingEnd ℂ))
  have h₂ := hG.reflect.enlarge hq Q
  rw [mul_comm] at h₂
  have hh : (Q*Q.map (starRingEnd ℂ)).eval (parameter q s) ≠ 0 := by
    rw [eval_mul,conj_eval]
    exact mul_ne_zero hs (fun e => hs' (by simpa using congrArg (starRingEnd ℂ) e))
  have hn : Q*Q.map (starRingEnd ℂ) ≠ 0 := fun he => hh (by rw [he,eval_zero])
  exact h₁.agree h₂ hq hn R h s hh

end ConjLaurent

section Coefficients

open ComplexConjugate

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {l b : ℕ} {r : Fin b → bigU σ n} {f' : ℂ → bigU σ n → V}

noncomputable def coefficient {G : Type} {b : ℕ} (r : Fin b → G) (φ : V →ₗ[ℂ] ℂ)
    (F H : ℂ → G → V) (s : ℂ) : ℂ := ∑ j, conj (φ (H 0 (r j))) * φ (F s (r j))

noncomputable def innerSample (l : ℕ) (w : bigU σ n) {b : ℕ} (r : Fin b → bigU σ n)
    (φ : V →ₗ[ℂ] ℂ) (f f' : ℂ → bigU σ n → V) (s : ℂ) (i : unip σ n ⧸ rootLevel σ n l) : ℂ :=
  ∑ j, conj (φ (f' 0 (r j))) * φ (sample l w (r j) f s i)

omit [Algebra.IsSeparable (LaurentSeries k) K] in
theorem coefficient_rational (hM : Intertwines τ w χ Q M) (hf : Flat τ χ f)
    (r : Fin b → bigU σ n) (φ : V →ₗ[ℂ] ℂ) (f' : ℂ → bigU σ n → V) :
    WithDen (Fintype.card k) Q (coefficient r φ (M f) f') := by
  have hq := Fintype.one_lt_card (α := k)
  exact WithDen.sum Finset.univ
    (fun i s => conj (φ (f' 0 (r i))) * φ (M f s (r i))) hq
    (fun i => (hM.withDen hf _ φ).mul_laurent (Laurent.const _ _) hq)

theorem coefficient_series (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hM : Intertwines τ w χ Q M) (hf : Flat τ χ f)
    (hL : ∀ z, FixedAt σ (f z) l) (hr : ∀ i, r i ∈ bigK σ n)
    (φ : V →ₗ[ℂ] ℂ) (f' : ℂ → bigU σ n → V) :
    ∃ R : ℝ, ∀ s : ℂ, R < s.re →
      HasSum (innerSample l w r φ f f' s) (coefficient r φ (M f) f' s) := by
  choose z hz using fun j => hM.at_level hf hdeg hσ (r j) (m := l) (compact_fixed hL (hr j))
  obtain ⟨R,hR⟩ := (Set.finite_range z).bddAbove
  refine ⟨R,fun s hs => ?_⟩
  have hsum (j : Fin b) : HasSum (fun i => conj (φ (f' 0 (r j))) * φ (sample l w (r j) f s i))
      (conj (φ (f' 0 (r j))) * φ (M f s (r j))) := by
    simp only [sample,map_smul,smul_eq_mul]
    exact (hz j s ((hR (Set.mem_range_self j)).trans_lt hs) φ).mul_left _
  exact hasSum_sum (s := Finset.univ) (fun j _ => hsum j)

theorem innerSample_conj (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    {ξ : smallGroup σ n →* ℂˣ} (hu : ∀ g, ‖(ξ g : ℂ)‖ = 1)
    (hξ : ∀ g v, τ g v = (ξ g : ℂ) • v)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (hr : ∀ i, r i ∈ bigK σ n)
    (hperm : ∀ v ∈ bigK σ n, ∀ F : bigU σ n → ℂ, FixedAt σ F l →
      ∑ i, F (v * r i) = ∑ i, F (r i))
    (hf : Flat τ χ f) (hf' : Flat τ ψ f')
    (hL : ∀ z, FixedAt σ (f z) l) (hL' : ∀ z, FixedAt σ (f' z) l)
    (φ : V →ₗ[ℂ] ℂ) (s : ℂ) (x : unip σ n) :
    innerSample l w r φ f f' s x =
      conj (innerSample l w r φ f' f (conj s) (x⁻¹ : unip σ n)) := by
  have h := paired_summand hdeg hσ hn hw hu hξ hχ hψ r hr hperm hf hf' hL hL' φ s x
  have hc : conj (rootWeight σ n l) = rootWeight σ n l := by
    unfold rootWeight ratio
    rw [map_div₀,map_natCast,map_natCast]
  have he (i) := sample_mk (w := w) (compact_fixed hL (hr i)) s x
  have he' (i) := sample_mk (w := w) (compact_fixed hL' (hr i)) (conj s) (x⁻¹)
  simp only [innerSample,he,he',map_sum,map_smul,smul_eq_mul,map_mul,hc,
    starRingEnd_self_apply,Subgroup.coe_inv]
  have hh := congrArg (fun z => rootWeight σ n l * z) h
  simp only [Finset.mul_sum] at hh
  convert hh using 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

end Coefficients

section Adjoint

open ComplexConjugate

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {M' : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {l b : ℕ} {r : Fin b → bigU σ n} {f' : ℂ → bigU σ n → V}

theorem adjoint_on_compact (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    {ξ : smallGroup σ n →* ℂˣ} (hu : ∀ g, ‖(ξ g : ℂ)‖ = 1)
    (hξ : ∀ g v, τ g v = (ξ g : ℂ) • v)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (hM : Intertwines τ w χ Q M) (hM' : Intertwines τ w ψ Q M')
    (hr : ∀ i, r i ∈ bigK σ n)
    (hperm : ∀ v ∈ bigK σ n, ∀ F : bigU σ n → ℂ, FixedAt σ F l →
      ∑ i, F (v * r i) = ∑ i, F (r i))
    (hl : 1 ≤ l) (hf : Flat τ χ f) (hf' : Flat τ ψ f')
    (hL : ∀ z, FixedAt σ (f z) l) (hL' : ∀ z, FixedAt σ (f' z) l)
    (φ : V →ₗ[ℂ] ℂ) (s : ℂ) (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0)
    (hs' : Q.eval (parameter (Fintype.card k) (conj s)) ≠ 0) :
    coefficient r φ (M f) f' s = conj (coefficient r φ (M' f') f (conj s)) := by
  have hq := Fintype.one_lt_card (α := k)
  obtain ⟨R,hR⟩ := coefficient_series hdeg hσ hM hf hL hr φ f'
  obtain ⟨S,hS⟩ := coefficient_series hdeg hσ hM' hf' hL' hr φ f
  refine reflect_agree (coefficient_rational hM hf r φ f') (coefficient_rational hM' hf' r φ f)
    hq (max R S) ?_ s hs hs'
  intro z hz
  have h₁ := hR z ((le_max_left R S).trans_lt hz)
  have h₂ := hS (conj z) (by rw [Complex.conj_re]; exact (le_max_right R S).trans_lt hz)
  have h := h₁.sub (h₂.map (starRingEnd ℂ) Complex.continuous_conj)
  obtain ⟨e,he⟩ := dilation σ hn
  have hd := dilation_index ho hdeg hσ hn l hl e he
  apply sub_eq_zero.mp
  refine antisymmetric_hasSum _ e (he.into_level hdeg hσ hn l) hd (pow_pos Fintype.card_pos _)
    (he.reaches_level hdeg hσ hn l) h ?_
  intro x
  have hi := innerSample_conj hdeg hσ hn hw hu hξ hχ hψ hr hperm hf hf' hL hL' φ z
  have hx := hi (x⁻¹)
  rw [inv_inv] at hx
  simp only [Function.comp_apply, hx, hi x, neg_sub]

theorem detects_on_axis (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hn : n < 2) (hw : Weyl w)
    {ξ : smallGroup σ n →* ℂˣ} (hu : ∀ g, ‖(ξ g : ℂ)‖ = 1)
    (hξ : ∀ g v, τ g v = (ξ g : ℂ) • v)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (hM : Intertwines τ w χ Q M) (hM' : Intertwines τ w ψ Q M') :
    Detects τ χ ψ Q M M' := by
  intro s hcon hs hs' m f hf hL f' hf' hL' he φ hne hz
  let l := m+1
  have hfix (z) : FixedAt σ (f z) l :=
    fun g u hu => hL z g u ⟨hu.1,hu.2.weaken (tpow_dvd (Nat.le_succ m))⟩
  have hfix' (z) : FixedAt σ (f' z) l :=
    fun g u hu => hL' z g u ⟨hu.1,hu.2.weaken (tpow_dvd (Nat.le_succ m))⟩
  have hi := congruence_finite_index σ n (tpow_mem k K l) (tpow_ne k K l)
  obtain ⟨b,r,hr,⟨j,hj⟩,hperm⟩ := representatives _ _ hi
  have h := adjoint_on_compact ho hdeg hσ hn hw hu hξ hχ hψ hM hM' hr
    (l := l) hperm (by omega) hf hf' hfix hfix' φ s hs (by rw [hcon];exact hs')
  rw [hcon] at h
  have hzero : ∑ i, conj (φ (f' (-s) (r i))) * φ (f' (-s) (r i)) = 0 := by
    have hh (i) : f' 0 (r i) = f' (-s) (r i) := hf'.2.2 _ _ _ (hr i)
    simpa only [coefficient,hh,← he,hz,Pi.zero_apply,map_zero,mul_zero,Finset.sum_const_zero] using h
  have hsum : ∑ i, ‖φ (f' (-s) (r i))‖ ^ 2 = (0 : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero]
    refine Eq.trans ?_ hzero
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm,Complex.mul_conj',Complex.ofReal_pow]
  have hj' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (i : Fin b) (_ : i ∈ Finset.univ) => sq_nonneg ‖φ (f' (-s) (r i))‖)).mp hsum j
      (Finset.mem_univ _)
  have hj₀ : f' (-s) (r j) = M f s 1 := by
    simpa only [one_mul,he] using hfix' (-s) 1 _ hj
  rw [hj₀] at hj'
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)) hj'

theorem plancherel : PlancherelOnly := by
  intro k _ _ K _ _ _ _ σ n V _ _ τ χ ψ w ho hdeg hσ hn hw hv hξ hχ hψ hsm ht _ Q M M' hQ hd hd' _ hM hM'
  obtain ⟨ξ,_,hu,hξ⟩ := hξ
  obtain ⟨c,hc,hc0,hsc,hsm⟩ := hsm
  obtain ⟨d,hdi,hd0,_,ht⟩ := ht
  exact scalar_identity_of_axis ho hdeg hσ hn hw hv hξ hχ hψ hc hc0 hsc hsm hdi hd0 ht hQ hd hd'
    hM hM' (detects_on_axis ho hdeg hσ hn hw hu hξ hχ hψ hM hM')

theorem low_rank : LowRankCases := low_rank_of_plancherel plancherel

end Adjoint

end LocalV2
