import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.SubstDefs
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.FibreVec
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LocalMat
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflRev

/-!
Main chain (E): the field `fibre` of `Good` for `G.data`.

Route (densefibres24, first half): `fibre_of_vec` with `ι = κ = Fin n`, `δ i = Pi.single i 1`.
For each input `e` and test `i`, `h.solv e i` gives a pin form `(C π X2^d, C κ X2^(d+1))`;
`refl_reverse` gives a word `h_i`; `wd e n := wvec h n`, `E e n := G.Qb e (wvec h n)`.

* `hdiv` : the comparison `compare` (direction `→`) for the word `h_i` (`wvec_single`).
* `hper` : `orbit_period_vec`; `p ∣ F(t)` gives `p ∣ α(t), β(t), γ(t)` and `Mw_sub_one_dvd`.
* `hbridge` : the words lie in the congruence subgroup `CongK k` (closed under products), hence
  `F^k ∣ ν0`, `F^(k+1) ∣ ν1`; with `H(t) ∣ cst Qb(t)` the inverse affine map is integral.

`orb = centre + S ν` and `S ∣ ν - (wmat).col 2` come from `local24` directly.
The comparison is a parameter of `Cfg.good_fibre_of` (see `CmpFwd`).
-/

namespace SurfaceCore

open Polynomial

noncomputable section

/-! ### The congruence subgroup -/

/-- `M ≡ 1` modulo degree `k`, and the entry `(1,2)` vanishes modulo degree `k + 1`. -/
def CongK (k : ℕ) (M : M3) : Prop := mlow k (M - 1) ∧ low (k + 1) (M 1 2)

theorem one_apply_12 : (1 : M3) 1 2 = 0 := Matrix.one_apply_ne (by decide)

theorem congK_one (k : ℕ) : CongK k 1 := by
  refine ⟨?_, ?_⟩
  · rw [sub_self]; exact mlow_zero k
  · rw [one_apply_12]; exact low_zero _

theorem congK_mul {k : ℕ} (hk : 1 ≤ k) {A B : M3} (hA : CongK k A) (hB : CongK k B) :
    CongK k (A * B) := by
  have e : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by noncomm_ring
  have hAB : mlow (k + k) ((A - 1) * (B - 1)) := mlow_mul hA.1 hB.1
  refine ⟨?_, ?_⟩
  · rw [e]
    exact mlow_add (mlow_add (mlow_mono (by omega) hAB) hA.1) hB.1
  · have e2 : (A * B) 1 2 = ((A - 1) * (B - 1)) 1 2 + A 1 2 + B 1 2 := by
      have := congrArg (fun M : M3 => M 1 2) e
      simp only [Matrix.sub_apply, Matrix.add_apply, one_apply_12, sub_zero] at this
      rw [← this]
    rw [e2]
    exact low_add (low_add (low_mono (by omega) (hAB 1 2)) hA.2) hB.2

theorem congK_wpow {k : ℕ} (hk : 1 ≤ k) {h : List (Fin 3)} (hh : CongK k (wmat h)) (n : ℕ) :
    CongK k (wmat (wpow h n)) := by
  induction n with
  | zero => simpa [wpow] using congK_one k
  | succ n ih =>
    rw [wpow, wmat_append]
    exact congK_mul hk hh ih

theorem congK_wvec {k : ℕ} (hk : 1 ≤ k) {N : ℕ} (h : Fin N → List (Fin 3))
    (hh : ∀ j, CongK k (wmat (h j))) (n : Fin N → ℕ) : CongK k (wmat (wvec h n)) := by
  have key : ∀ L : List (Fin N), CongK k (wmat (L.flatMap (fun j => wpow (h j) (n j)))) := by
    intro L
    induction L with
    | nil => simpa using congK_one k
    | cons j L ih =>
      rw [List.flatMap_cons, wmat_append]
      exact congK_mul hk (congK_wpow hk (hh j) (n j)) ih
  exact key _

/-- The output of `refl_reverse` lies in the congruence subgroup. -/
theorem congK_of_rev {k : ℕ} {w : List (Fin 3)} (hm : mlow k (wmat w - 1))
    (h0 : MvPolynomial.homogeneousComponent k (wmat w 1 2) = 0) : CongK k (wmat w) := by
  refine ⟨hm, ?_⟩
  intro s hs
  have h1 : s ∈ ((wmat w - 1) 1 2).support := by
    rw [Matrix.sub_apply, one_apply_12, sub_zero]; exact hs
  have hk := hm 1 2 s h1
  rcases Nat.lt_or_ge k s.degree with hlt | hge
  · omega
  · exfalso
    have hdeg : s.degree = k := le_antisymm hge hk
    have := congrArg (fun q : P3 => q.coeff s) h0
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos hdeg, MvPolynomial.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hs) this

/-- Evaluation of an element of `m^n` at multiples of `d`. -/
theorem evABC_dvd_of_low {R : Type*} [CommRing R] {n : ℕ} {q : P3} (hq : low n q)
    (α β γ d : R) (hα : d ∣ α) (hβ : d ∣ β) (hγ : d ∣ γ) : d ^ n ∣ evABC α β γ q := by
  have hv : ∀ i, d ∣ (![α, β, γ] : Fin 3 → R) i := by
    intro i; fin_cases i <;> simpa
  rw [evABC, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  apply Finset.dvd_sum
  intro s hs
  apply Dvd.dvd.mul_left
  have h1 : d ^ s.degree ∣ ∏ i, (![α, β, γ] : Fin 3 → R) i ^ s i := by
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow_of_dvd (hv i) _)
  exact dvd_trans (pow_dvd_pow d (hq s hs)) h1

/-! ### Pin forms -/

theorem pin_homog (π : ℤ) (d : ℕ) :
    (MvPolynomial.C π * MvPolynomial.X 2 ^ d : P3).IsHomogeneous d := by
  have := (MvPolynomial.isHomogeneous_C (Fin 3) π).mul (MvPolynomial.isHomogeneous_X_pow (2 : Fin 3) d)
  rwa [zero_add] at this

theorem pin_coeff_dvd {π L : ℤ} (hπ : L ∣ π) (d : ℕ) (s : Fin 3 →₀ ℕ) :
    L ∣ (MvPolynomial.C π * MvPolynomial.X 2 ^ d : P3).coeff s := by
  rw [MvPolynomial.coeff_C_mul]
  exact Dvd.dvd.mul_right hπ _

theorem pin_coeff0 (κ : ℤ) (d : ℕ) :
    (MvPolynomial.C κ * MvPolynomial.X 2 ^ (d + 1) : P3).coeff (Finsupp.single 0 (d + 1)) = 0 := by
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
    if_neg, mul_zero]
  intro heq
  have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
  simp at this

namespace Cfg

variable {G : Cfg} {W : ℕ → Prop}

theorem fib_k_pos (G : Cfg) : 1 ≤ G.k := by unfold Cfg.k; omega

theorem fib_k_le (G : Cfg) : G.k + 1 ≤ G.m := by unfold Cfg.k Cfg.m; omega

theorem fib_fZ_monic (G : Cfg) (i : Fin G.n) : (G.fZ i).Monic := by
  unfold Cfg.fZ
  have h1 : ((X - C (G.cs i)) ^ 2 : ℤ[X]).Monic := (monic_X_sub_C _).pow 2
  refine h1.sub_of_left ?_
  rw [degree_pow, degree_X_sub_C]
  exact lt_of_le_of_lt degree_C_le (by decide)

theorem fib_S_monic (h : G.Ok W) : G.S.Monic := h.F_monic.pow _

theorem fib_S_ne (h : G.Ok W) (t : ℤ) : G.S.eval t ≠ 0 := by
  rw [Cfg.S, eval_pow]; exact pow_ne_zero _ (h.F_root t)

/-- `orb = centre + S ν` and `ν ≡ (wmat).col 2` modulo `S` (from `local24`). -/
theorem fib_nu (h : G.Ok W) (w : List (Fin 3)) :
    (∀ j, G.data.orb w j = ![G.α, G.β, G.γ] j + G.S * G.nu w j) ∧
      ∀ j, G.S ∣ G.nu w j - evABC G.α G.β G.γ (wmat w j 2) := by
  obtain ⟨n, hn, hd⟩ := local24 G.α G.β G.γ G.S G.K G.a G.b G.c h.cong_K h.cong_a h.cong_b
    h.cong_c w
  have hn' : G.data.orb w = fun j => ![G.α, G.β, G.γ] j + G.S * n j := hn
  have e : ∀ j, G.nu w j = n j := by
    intro j
    simp only [Cfg.nu, hn', add_sub_cancel_left]
    exact mul_divByMonic_cancel_left _ (fib_S_monic h)
  refine ⟨fun j => by rw [hn', e], fun j => ?_⟩
  have := hd j
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
  rw [e]; exact this

/-- Words of the congruence subgroup: `F^k ∣ ν0`, `F^(k+1) ∣ ν1`, `F ∣ ν2 - 1`. -/
theorem fib_nu_dvd (h : G.Ok W) {w : List (Fin 3)} (hw : CongK G.k (wmat w)) :
    G.F ^ G.k ∣ G.nu w 0 ∧ G.F ^ (G.k + 1) ∣ G.nu w 1 ∧ G.F ∣ G.nu w 2 - 1 := by
  have hd := (fib_nu h w).2
  have hSk : ∀ l, l ≤ G.m → G.F ^ l ∣ G.S := fun l hl => pow_dvd_pow _ hl
  have hk1 := fib_k_pos G
  have hkm := fib_k_le G
  have ev : ∀ l (q : P3), low l q → G.F ^ l ∣ evABC G.α G.β G.γ q :=
    fun l q hq => evABC_dvd_of_low hq _ _ _ _ h.Fα h.Fβ h.Fγ
  have e02 : wmat w 0 2 = (wmat w - 1) 0 2 := by
    rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := dvd_trans (hSk G.k (by omega)) (hd 0)
    have h2 : G.F ^ G.k ∣ evABC G.α G.β G.γ (wmat w 0 2) := by
      rw [e02]; exact ev _ _ (hw.1 0 2)
    have := dvd_add h1 h2
    rwa [sub_add_cancel] at this
  · have h1 := dvd_trans (hSk (G.k + 1) hkm) (hd 1)
    have h2 : G.F ^ (G.k + 1) ∣ evABC G.α G.β G.γ (wmat w 1 2) := ev _ _ hw.2
    have := dvd_add h1 h2
    rwa [sub_add_cancel] at this
  · have h1 := dvd_trans (dvd_pow_self G.F (by unfold Cfg.m; omega)) (hd 2)
    have h2 : G.F ∣ evABC G.α G.β G.γ (wmat w 2 2) - 1 := by
      have e : evABC G.α G.β G.γ (wmat w 2 2) - 1 = evABC G.α G.β G.γ ((wmat w - 1) 2 2) := by
        rw [Matrix.sub_apply, map_sub, Matrix.one_apply_eq, map_one]
      rw [e]
      exact dvd_trans (dvd_pow_self G.F (by omega)) (ev _ _ (hw.1 2 2))
    have := dvd_add h1 h2
    rwa [show G.nu w 2 - evABC G.α G.β G.γ (wmat w 2 2) + (evABC G.α G.β G.γ (wmat w 2 2) - 1)
      = G.nu w 2 - 1 by ring] at this

/-- `H = ∏ f_i ^ b_i`. -/
theorem fib_H (h : G.Ok W) : ∏ i, G.fZ i ^ G.bx i = G.H := by
  rw [Cfg.H, Cfg.F2, h.F_eq, Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Cfg.bx]
  split_ifs <;> simp [pow_succ]

/-- The forward direction of the comparison `Cfg.compare` (MainCompare), as used here. -/
def CmpFwd (G : Cfg) : Prop :=
  ∀ (w : List (Fin 3)) (e : ℕ) (p q : P3),
    MvPolynomial.homogeneousComponent G.k (wmat w 0 2) = MvPolynomial.X 0 * MvPolynomial.X 2 * sq p →
    MvPolynomial.homogeneousComponent (G.k + 1) (wmat w 1 2) = MvPolynomial.X 0 * sq q →
    ∀ (X0 Y0 : Polynomial ℚ), Cfg.toQ (G.nu w 0) = Cfg.toQ G.F ^ G.k * X0 →
    Cfg.toQ (G.nu w 1) = Cfg.toQ G.F ^ (G.k + 1) * Y0 →
    Cfg.toQ G.F ∣ Cfg.toQ (G.nu w 2) - 1 →
    ∀ i : Fin G.n, (G.τ i).val p q e = 0 → G.fQ i ^ G.bx i ∣ Cfg.toQ (G.Qb e w)

/-- The integral inverse of the forward map at `T = t` (the `hbridge` of `fibre_of_vec`). -/
theorem fib_bridge (h : G.Ok W) (e : ℕ) (t : ℤ) (w : List (Fin 3)) (hw : CongK G.k (wmat w))
    (hdvd : G.H.eval t ∣ (G.cst : ℤ) * (G.Qb e w).eval t) :
    ∃ x y z : ℤ, G.data.fwdAt t e x y z = at3 t (G.data.orb w) := by
  obtain ⟨hx, hy, -⟩ := fib_nu_dvd h hw
  obtain ⟨X0, hX0⟩ := hx
  obtain ⟨Y0, hY0⟩ := hy
  obtain ⟨z, hz⟩ := hdvd
  have horb := (fib_nu h w).1
  set x := X0.eval t
  set y := Y0.eval t
  have hx' : (G.nu w 0).eval t = G.F.eval t ^ G.k * x := by rw [hX0, eval_mul, eval_pow]
  have hy' : (G.nu w 1).eval t = G.F.eval t ^ (G.k + 1) * y := by rw [hY0, eval_mul, eval_pow]
  have e0 : (G.data.orb w 0).eval t = G.α.eval t + G.cX.eval t * x := by
    rw [horb 0]
    simp only [Matrix.cons_val_zero, eval_add, eval_mul, Cfg.cX, eval_pow, Cfg.S] at hx' ⊢
    rw [hx']; ring
  have e1 : (G.data.orb w 1).eval t = G.β.eval t + G.cY.eval t * y := by
    rw [horb 1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, eval_add, eval_mul, Cfg.cY, eval_pow,
      Cfg.S] at hy' ⊢
    rw [hy']; ring
  have e2 : (G.M : ℤ) * (G.data.orb w 2).eval t = G.wt0.eval t + G.wte.eval t * (e : ℤ)
      + G.wtx.eval t * x + G.wty.eval t * y + G.wtz.eval t * z := by
    rw [horb 2]
    simp only [Cfg.Qb, eval_sub, eval_mul, eval_C] at hz
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, eval_add, eval_mul,
      Cfg.wt0, Cfg.wte, Cfg.wtx, Cfg.wty, Cfg.wtz, Cfg.Mz, Cfg.g0, Cfg.ge, Cfg.gx, Cfg.gy,
      eval_C, eval_pow, Cfg.M]
    push_cast
    linear_combination (G.S.eval t) * hz
      + (G.S.eval t) * (G.cst : ℤ) * G.gxb.eval t * hx' + (G.S.eval t) * (G.cst : ℤ) * G.gyb.eval t * hy'
  have ev : ∀ f : ℤ[X], (Cfg.toQ f).eval (t : ℚ) = ((f.eval t : ℤ) : ℚ) := by
    intro f
    simp
  have hM0 : (G.M : ℚ) ≠ 0 := by
    have := h.cst_pos
    have := h.e2_pos
    unfold Cfg.M
    positivity
  refine ⟨x, y, z, ?_⟩
  funext j
  fin_cases j
  · show ((G.α.eval t : ℤ) : ℚ) + ((G.cX.eval t : ℤ) : ℚ) * (x : ℚ) = (((G.data.orb w 0).eval t : ℤ) : ℚ)
    rw [e0]; push_cast; ring
  · show ((G.β.eval t : ℤ) : ℚ) + ((G.cY.eval t : ℤ) : ℚ) * (y : ℚ) = (((G.data.orb w 1).eval t : ℤ) : ℚ)
    rw [e1]; push_cast; ring
  · show (C (1 / (G.M : ℚ)) * Cfg.toQ G.wt0).eval (t : ℚ)
        + (C (1 / (G.M : ℚ)) * Cfg.toQ G.wte).eval (t : ℚ) * (e : ℚ)
        + (C (1 / (G.M : ℚ)) * Cfg.toQ G.wtx).eval (t : ℚ) * (x : ℚ)
        + (C (1 / (G.M : ℚ)) * Cfg.toQ G.wty).eval (t : ℚ) * (y : ℚ)
        + (C (1 / (G.M : ℚ)) * Cfg.toQ G.wtz).eval (t : ℚ) * (z : ℚ)
        = (((G.data.orb w 2).eval t : ℤ) : ℚ)
    simp only [eval_mul, eval_C, ev]
    have e2q : (G.M : ℚ) * (((G.data.orb w 2).eval t : ℤ) : ℚ) = ((G.wt0.eval t : ℤ) : ℚ)
        + ((G.wte.eval t : ℤ) : ℚ) * (e : ℚ) + ((G.wtx.eval t : ℤ) : ℚ) * (x : ℚ)
        + ((G.wty.eval t : ℤ) : ℚ) * (y : ℚ) + ((G.wtz.eval t : ℤ) : ℚ) * (z : ℚ) := by
      exact_mod_cast e2
    have hinv : (1 / (G.M : ℚ)) * ((G.M : ℚ) * (((G.data.orb w 2).eval t : ℤ) : ℚ))
        = (((G.data.orb w 2).eval t : ℤ) : ℚ) := by
      field_simp
    rw [e2q] at hinv
    rw [← hinv]
    ring

/-- Field `fibre` of `Good` for `G.data`, with the comparison (`CmpFwd`) as a parameter. -/
theorem good_fibre_of (h : G.Ok W) (hcmp : CmpFwd G) :
    ∀ (e : ℕ) (t : ℤ), ∃ w : List (Fin 3), ∃ x y z : ℤ,
      G.data.fwdAt t e x y z = at3 t (G.data.orb w) := by
  classical
  choose π κ hπ hκ hval using h.solv
  have hrev := fun (e : ℕ) (i : Fin G.n) => refl_reverse G.d
    (MvPolynomial.C (π e i) * MvPolynomial.X 2 ^ G.d)
    (MvPolynomial.C (κ e i) * MvPolynomial.X 2 ^ (G.d + 1))
    (pin_homog _ _) (pin_homog _ _) (pin_coeff_dvd (hπ e i) _) (pin_coeff_dvd (hκ e i) _)
    (pin_coeff0 _ _)
  choose hw hwlow hw02 hw12 hw13 using hrev
  have hk1 := fib_k_pos G
  have hcong : ∀ e i, CongK G.k (wmat (hw e i)) := fun e i => congK_of_rev (hwlow e i) (hw12 e i)
  have hfF : ∀ i, G.fZ i ∣ G.F := by
    intro i; rw [h.F_eq]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hbm : ∀ i, G.bx i ≤ G.m := by
    intro i; unfold Cfg.bx Cfg.m Cfg.k; split_ifs <;> omega
  refine fibre_of_vec G.data G.F G.m G.fZ G.bx (fun i => Pi.single i 1) G.rr h.bez hfF h.F_root
    hbm (fun e n => wvec (hw e) n) (fun e n => G.Qb e (wvec (hw e) n)) (G.cst : ℤ) h.hcst
    ?_ ?_ ?_
  · -- hdiv
    intro e i
    show G.fZ i ^ G.bx i ∣ G.Qb e (wvec (hw e) (Pi.single i 1))
    rw [wvec_single]
    obtain ⟨hx, hy, hz⟩ := fib_nu_dvd h (hcong e i)
    obtain ⟨X0, hX0⟩ := hx
    obtain ⟨Y0, hY0⟩ := hy
    obtain ⟨Z0, hZ0⟩ := hz
    have hq13 : MvPolynomial.homogeneousComponent (G.k + 1) (wmat (hw e i) 1 2)
        = MvPolynomial.X 0 * sq (MvPolynomial.C (κ e i) * MvPolynomial.X 2 ^ (G.d + 1)) := by
      rw [show G.k + 1 = 2 * G.d + 3 by unfold Cfg.k; omega]; exact hw13 e i
    have hc := hcmp (hw e i) e _ _ (hw02 e i) hq13 (Cfg.toQ X0) (Cfg.toQ Y0)
      (by rw [hX0]; simp only [Cfg.toQ, Polynomial.map_mul, Polynomial.map_pow])
      (by rw [hY0]; simp only [Cfg.toQ, Polynomial.map_mul, Polynomial.map_pow])
      ⟨Cfg.toQ Z0, by rw [eq_add_of_sub_eq hZ0]; simp [Cfg.toQ]⟩ i (hval e i)
    rw [Cfg.fQ, ← Polynomial.map_pow] at hc
    exact (Polynomial.map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _)
      ((fib_fZ_monic G i).pow _)).mp hc
  · -- hper
    intro e t p hp
    refine ⟨G.m * (G.F.eval t).natAbs.factorization p, fun i n hn => ?_⟩
    show (p : ℤ) ^ (G.m * (G.F.eval t).natAbs.factorization p) ∣
      (G.Qb e (wvec (hw e) n)).eval t - (G.Qb e (wvec (hw e) (Pi.single i 1))).eval t
    set μ := G.m * (G.F.eval t).natAbs.factorization p with hμ
    rcases Nat.eq_zero_or_pos ((G.F.eval t).natAbs.factorization p) with hv0 | hvpos
    · rw [hμ, hv0, mul_zero, pow_zero]; exact one_dvd _
    have hpF : (p : ℤ) ∣ G.F.eval t :=
      Int.ofNat_dvd_left.mpr (Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hvpos))
    have evd : ∀ {f g : ℤ[X]}, f ∣ g → f.eval t ∣ g.eval t := by
      intro f g hfg
      obtain ⟨u, hu⟩ := hfg
      exact ⟨u.eval t, by rw [hu, eval_mul]⟩
    have hpS : (p : ℤ) ∣ G.S.eval t := by
      rw [Cfg.S, eval_pow]; exact dvd_pow hpF (by unfold Cfg.m; omega)
    have hM : ∀ j r s, (p : ℤ) ∣ Mw (G.α.eval t) (G.β.eval t) (G.γ.eval t) (hw e j) r s
        - (1 : Matrix (Fin 3) (Fin 3) ℤ) r s := fun j r s =>
      Mw_sub_one_dvd hk1 (hcong e j).1 _ _ _ _ (dvd_trans hpF (evd h.Fα))
        (dvd_trans hpF (evd h.Fβ)) (dvd_trans hpF (evd h.Fγ)) r s
    have hnu : ∀ j, (p : ℤ) ^ μ ∣ (G.nu (wvec (hw e) n) j).eval t
        - (G.nu (wvec (hw e) (Pi.single i 1)) j).eval t := by
      intro j
      have h1 : G.S.eval t * (p : ℤ) ^ (1 + μ) ∣
          (G.data.orb (wvec (hw e) n) j).eval t
            - (G.data.orb (wvec (hw e) (Pi.single i 1)) j).eval t :=
        orbit_period_vec G.data h.cong_K h.cong_a h.cong_b h.cong_c t p hpS (hw e) hM μ n
          (Pi.single i 1) hn j
      rw [(fib_nu h _).1 j, (fib_nu h _).1 j] at h1
      simp only [eval_add, eval_mul] at h1
      rw [show (![G.α, G.β, G.γ] j).eval t + G.S.eval t * (G.nu (wvec (hw e) n) j).eval t
          - ((![G.α, G.β, G.γ] j).eval t
            + G.S.eval t * (G.nu (wvec (hw e) (Pi.single i 1)) j).eval t)
          = G.S.eval t * ((G.nu (wvec (hw e) n) j).eval t
            - (G.nu (wvec (hw e) (Pi.single i 1)) j).eval t) by ring] at h1
      have h2 := (mul_dvd_mul_iff_left (fib_S_ne h t)).mp h1
      exact dvd_trans (pow_dvd_pow _ (by omega)) h2
    have key : (G.Qb e (wvec (hw e) n)).eval t - (G.Qb e (wvec (hw e) (Pi.single i 1))).eval t
        = (2 * (G.e2 : ℤ)) * ((G.nu (wvec (hw e) n) 2).eval t
            - (G.nu (wvec (hw e) (Pi.single i 1)) 2).eval t)
          - G.gxb.eval t * ((G.nu (wvec (hw e) n) 0).eval t
            - (G.nu (wvec (hw e) (Pi.single i 1)) 0).eval t)
          - G.gyb.eval t * ((G.nu (wvec (hw e) n) 1).eval t
            - (G.nu (wvec (hw e) (Pi.single i 1)) 1).eval t) := by
      simp only [Cfg.Qb, eval_sub, eval_mul, eval_C]
      ring
    rw [key]
    exact dvd_sub (dvd_sub (Dvd.dvd.mul_left (hnu 2) _) (Dvd.dvd.mul_left (hnu 0) _))
      (Dvd.dvd.mul_left (hnu 1) _)
  · -- hbridge
    intro e t n hdvd
    have hH : ∏ i, (G.fZ i).eval t ^ G.bx i = G.H.eval t := by
      rw [← fib_H h, eval_prod]
      simp only [eval_pow]
    rw [hH] at hdvd
    exact fib_bridge h e t _ (congK_wvec hk1 (hw e) (hcong e) n) hdvd

end Cfg

end

end SurfaceCore
