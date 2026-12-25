import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.SubstDefs
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LocalMat
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflRev

/-!
Main chain, block (D): Thm 2.1 over `Z[T]`, forward direction.

If `W e`, then `h.dir2` gives forms `p, q`; `refl_reverse` gives a word `w` which is the
identity modulo `m^k` and has no degree `k` part in entry 23.  By `local24` the orbit point
is `centre + S n` with `n ≡ (wmat w)(α,β,γ) (0,0,1) (mod S)`, hence `F^k ∣ n0`,
`F^(k+1) ∣ n1`, `F ∣ n2 - 1`.  The comparison lemma (`Cfg.compare` of MainCompare, here the
hypothesis `FwdCompareStmt`) gives `fQ_i^(bx i) ∣ Qb` for every place, so `H ∣ Qb` (pairwise
coprime places, `H` monic), and `(x, y, z) = (n0 / F^k, n1 / F^(k+1), cst Qb / H)` solves
`P = 0`.
-/

namespace SurfaceCore

open Polynomial Matrix

noncomputable section

/-- A polynomial in `m^n`, evaluated at multiples of `d`, is divisible by `d^n`. -/
theorem fwd_evABC_dvd {R : Type*} [CommRing R] {n : ℕ} {q : P3} (hq : low n q)
    (α β γ d : R) (hα : d ∣ α) (hβ : d ∣ β) (hγ : d ∣ γ) : d ^ n ∣ evABC α β γ q := by
  have hv : ∀ i, d ∣ (![α, β, γ] : Fin 3 → R) i := by
    intro i; fin_cases i <;> simpa
  simp only [evABC, MvPolynomial.coe_eval₂Hom]
  rw [MvPolynomial.eval₂_eq']
  apply Finset.dvd_sum
  intro s hs
  apply Dvd.dvd.mul_left
  have h1 : d ^ s.degree ∣ ∏ i, (![α, β, γ] : Fin 3 → R) i ^ s i := by
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow_of_dvd (hv i) _)
  exact dvd_trans (pow_dvd_pow d (hq s hs)) h1

/-- No degree `k` part: one more level of the filtration. -/
theorem fwd_low_succ {k : ℕ} {p : P3} (hp : low k p)
    (hz : MvPolynomial.homogeneousComponent k p = 0) : low (k + 1) p := by
  intro s hs
  have h1 := hp s hs
  by_contra hlt
  have hdeg : s.degree = k := by omega
  have h2 : (MvPolynomial.homogeneousComponent k p).coeff s = p.coeff s := by
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left_of_eq_true _ _ (eq_true hdeg)]
  rw [hz, MvPolynomial.coeff_zero] at h2
  exact (MvPolynomial.mem_support_iff.mp hs) h2.symm

theorem fwd_mulVec_e3 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (j : Fin 3) :
    (A *ᵥ ![0, 0, 1]) j = A j 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

namespace Cfg

variable {G : Cfg} {W : ℕ → Prop}

/-- The statement of `Cfg.compare` (MainCompare) without the hypothesis `h`. -/
def FwdCompareStmt (G : Cfg) : Prop :=
  ∀ (w : List (Fin 3)) (e : ℕ) (p q : P3),
    MvPolynomial.homogeneousComponent G.k (wmat w 0 2)
      = MvPolynomial.X 0 * MvPolynomial.X 2 * sq p →
    MvPolynomial.homogeneousComponent (G.k + 1) (wmat w 1 2) = MvPolynomial.X 0 * sq q →
    ∀ (Xq Yq : Polynomial ℚ), toQ (G.nu w 0) = toQ G.F ^ G.k * Xq →
      toQ (G.nu w 1) = toQ G.F ^ (G.k + 1) * Yq →
      toQ G.F ∣ toQ (G.nu w 2) - 1 →
      ∀ i : Fin G.n, (G.fQ i ^ G.bx i ∣ toQ (G.Qb e w) ↔ (G.τ i).val p q e = 0)

theorem fwd_fZ_monic (G : Cfg) (i : Fin G.n) : (G.fZ i).Monic := by
  unfold fZ
  have hm := (monic_X_sub_C (G.cs i)).pow 2
  have hd : ((X - C (G.cs i)) ^ 2 : Polynomial ℤ).degree = 2 := by compute_degree!
  refine hm.sub_of_left (lt_of_le_of_lt degree_C_le ?_)
  rw [hd]
  decide

theorem fwd_S_monic (h : G.Ok W) : G.S.Monic := h.F_monic.pow _

theorem fwd_H_eq_prod (h : G.Ok W) : G.H = ∏ i, G.fZ i ^ G.bx i := by
  have e1 : ∀ i, G.fZ i ^ G.bx i
      = G.fZ i ^ (2 * G.k) * (if (G.τ i).sq = true then G.fZ i else 1) := by
    intro i; unfold bx; split_ifs <;> simp [pow_succ]
  rw [Finset.prod_congr rfl (fun i _ => e1 i), Finset.prod_mul_distrib, ← Finset.prod_filter,
    Finset.prod_pow, ← h.F_eq]
  rfl

theorem fwd_H_monic (h : G.Ok W) : G.H.Monic := by
  rw [fwd_H_eq_prod h]
  exact monic_prod_of_monic _ _ (fun i _ => (G.fwd_fZ_monic i).pow _)

theorem fwd_toQ_H (h : G.Ok W) : toQ G.H = ∏ i, G.fQ i ^ G.bx i := by
  rw [fwd_H_eq_prod h]
  simp [toQ, Polynomial.map_prod, Polynomial.map_pow, fQ]

theorem fwd_orb_loc (h : G.Ok W) (w : List (Fin 3)) :
    ∃ n : Fin 3 → Polynomial ℤ, G.data.orb w = (fun j => ![G.α, G.β, G.γ] j + G.S * n j) ∧
      ∀ j, G.S ∣ n j - ((wmat w).map (evABC G.α G.β G.γ) *ᵥ ![0, 0, 1]) j :=
  local24 G.α G.β G.γ G.S G.K G.a G.b G.c h.cong_K h.cong_a h.cong_b h.cong_c w

theorem fwd_nu_eq (h : G.Ok W) {w : List (Fin 3)} {n : Fin 3 → Polynomial ℤ}
    (hn : G.data.orb w = (fun j => ![G.α, G.β, G.γ] j + G.S * n j)) (j : Fin 3) :
    G.nu w j = n j := by
  unfold nu
  rw [hn]
  show (![G.α, G.β, G.γ] j + G.S * n j - ![G.α, G.β, G.γ] j) /ₘ G.S = n j
  rw [add_sub_cancel_left]
  exact mul_divByMonic_cancel_left _ (fwd_S_monic h)

/-- Thm 2.1 over `Z[T]`, forward direction, given the comparison lemma. -/
theorem encode_mp_of (h : G.Ok W) (hcmp : G.FwdCompareStmt) :
    ∀ e, W e → ∃ x y z : Polynomial ℤ, Enc G.data.P ℤ e x y z := by
  intro e he
  obtain ⟨p, q, hp, hq, hpL, hqL, hq0, hval⟩ := h.dir2 e he
  obtain ⟨w, hlow, h02, h12k, h12⟩ := refl_reverse G.d p q hp hq hpL hqL hq0
  replace hlow : mlow G.k (wmat w - 1) := hlow
  replace h12k : MvPolynomial.homogeneousComponent G.k (wmat w 1 2) = 0 := h12k
  obtain ⟨n, horb, hloc⟩ := fwd_orb_loc h w
  have hnu : ∀ j, G.nu w j = n j := fwd_nu_eq h horb
  have hk1 : 1 ≤ G.k := by unfold k; omega
  have hkm : G.k + 1 ≤ G.m := by unfold k m; omega
  have hFS : ∀ j, j ≤ G.m → G.F ^ j ∣ G.S := fun j hj => pow_dvd_pow _ hj
  have hent : ∀ j, ((wmat w).map (evABC G.α G.β G.γ) *ᵥ ![0, 0, 1]) j
      = evABC G.α G.β G.γ ((wmat w - 1) j 2) + evABC G.α G.β G.γ ((1 : M3) j 2) := by
    intro j
    rw [fwd_mulVec_e3, Matrix.map_apply, ← map_add, Matrix.sub_apply, sub_add_cancel]
  have hlowdvd : ∀ {l : ℕ} {r : P3}, low l r → G.F ^ l ∣ evABC G.α G.β G.γ r :=
    fun hr => fwd_evABC_dvd hr _ _ _ _ h.Fα h.Fβ h.Fγ
  -- the three divisibilities
  have hn0 : G.F ^ G.k ∣ n 0 := by
    have e0 := hloc 0
    rw [hent] at e0
    have h1 : (1 : M3) 0 2 = 0 := by simp
    rw [h1, map_zero, add_zero] at e0
    have := dvd_add (dvd_trans (hFS _ (by omega)) e0) (hlowdvd (hlow 0 2))
    simpa using this
  have hn1 : G.F ^ (G.k + 1) ∣ n 1 := by
    have e1 := hloc 1
    rw [hent] at e1
    have h1 : (1 : M3) 1 2 = 0 := by simp
    rw [h1, map_zero, add_zero] at e1
    have hw12 : (wmat w - 1) 1 2 = wmat w 1 2 := by
      rw [Matrix.sub_apply, h1, sub_zero]
    have hl : low (G.k + 1) ((wmat w - 1) 1 2) :=
      fwd_low_succ (hlow 1 2) (by rw [hw12]; exact h12k)
    have := dvd_add (dvd_trans (hFS _ hkm) e1) (hlowdvd hl)
    simpa using this
  have hn2 : G.F ∣ n 2 - 1 := by
    have e2 := hloc 2
    rw [hent] at e2
    have h1 : (1 : M3) 2 2 = 1 := by simp
    rw [h1, map_one] at e2
    have hF1 : G.F ∣ G.F ^ G.k := dvd_pow_self _ (by omega)
    have := dvd_add (dvd_trans (dvd_trans hF1 (hFS _ (by omega))) e2)
      (dvd_trans hF1 (hlowdvd (hlow 2 2)))
    have e : n 2 - (evABC G.α G.β G.γ ((wmat w - 1) 2 2) + 1)
        + evABC G.α G.β G.γ ((wmat w - 1) 2 2) = n 2 - 1 := by ring
    rwa [e] at this
  obtain ⟨x, hx⟩ := hn0
  obtain ⟨y, hy⟩ := hn1
  -- comparison at every place
  have hX : toQ (G.nu w 0) = toQ G.F ^ G.k * toQ x := by
    simp only [toQ, hnu, hx, Polynomial.map_mul, Polynomial.map_pow]
  have hY : toQ (G.nu w 1) = toQ G.F ^ (G.k + 1) * toQ y := by
    simp only [toQ, hnu, hy, Polynomial.map_mul, Polynomial.map_pow]
  have hW1 : toQ G.F ∣ toQ (G.nu w 2) - 1 := by
    have := Polynomial.map_dvd (Int.castRingHom ℚ) hn2
    simpa [toQ, hnu, Polynomial.map_sub] using this
  have hdiv : ∀ i, G.fQ i ^ G.bx i ∣ toQ (G.Qb e w) := fun i =>
    (hcmp w e p q h02 h12 _ _ hX hY hW1 i).mpr (hval i)
  have hprod : ∏ i, G.fQ i ^ G.bx i ∣ toQ (G.Qb e w) :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij => (h.cop i j hij).pow) (fun i _ => hdiv i)
  have hHd : G.H ∣ G.Qb e w :=
    (Polynomial.map_dvd_map (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
      (fwd_H_monic h)).mp (by rw [← fwd_toQ_H h] at hprod; exact hprod)
  obtain ⟨z0, hz0⟩ := hHd
  -- the solution
  refine ⟨x, y, C (G.cst : ℤ) * z0, ?_⟩
  have hCe : (C (e : ℤ) : Polynomial ℤ) = (e : Polynomial ℤ) := by simp
  have hMz : G.Mz = C (G.cst : ℤ) * C (2 * (G.e2 : ℤ)) := by
    rw [← C_mul]; unfold Mz M; congr 1
  have hQ : C (2 * (G.e2 : ℤ)) * n 2 - G.g0b - (e : Polynomial ℤ) * G.geb - G.gxb * n 0
      - G.gyb * n 1 = G.H * z0 := by
    rw [← hz0]; unfold Qb; rw [hnu, hnu, hnu, hCe]
  have ho0 : G.data.orb w 0 = G.α + G.S * n 0 := by rw [horb]; rfl
  have ho1 : G.data.orb w 1 = G.β + G.S * n 1 := by rw [horb]; rfl
  have ho2 : G.data.orb w 2 = G.γ + G.S * n 2 := by rw [horb]; rfl
  have hκ : cub G.K G.a G.b G.c (G.data.orb w) = G.κ :=
    cub_act (K := G.K) (a := G.a) (b := G.b) (c := G.c) w ![G.α, G.β, G.γ + G.S]
  simp only [cub] at hκ
  set v : Fin 4 → Polynomial ℤ := ![(e : Polynomial ℤ), x, y, C (G.cst : ℤ) * z0] with hv
  have hv0 : v 0 = (e : Polynomial ℤ) := rfl
  have hv1 : v 1 = x := rfl
  have hv2 : v 2 = y := rfl
  have hv3 : v 3 = C (G.cst : ℤ) * z0 := rfl
  have hEU : MvPolynomial.eval v G.Ub = G.data.orb w 0 := by
    unfold Ub
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hv1]
    rw [ho0, hx]; unfold cX; ring
  have hEV : MvPolynomial.eval v G.Vb = G.data.orb w 1 := by
    unfold Vb
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hv2]
    rw [ho1, hy]; unfold cY; ring
  have hEW : MvPolynomial.eval v G.Wb = G.Mz * G.data.orb w 2 := by
    unfold Wb
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hv0, hv1, hv2, hv3]
    rw [ho2]
    unfold wt0 wte wtx wty wtz g0 ge gx gy
    rw [hMz]
    linear_combination (-(G.S * C (G.cst : ℤ))) * hQ - G.S * C (G.cst : ℤ) * G.gxb * hx
      - G.S * C (G.cst : ℤ) * G.gyb * hy
  have hid : Polynomial.mapRingHom (Int.castRingHom ℤ) = RingHom.id (Polynomial ℤ) := by
    have h0 : Int.castRingHom ℤ = RingHom.id ℤ := Subsingleton.elim _ _
    rw [h0]; exact Polynomial.mapRingHom_id
  unfold Enc
  rw [hid, ← hv]
  change MvPolynomial.eval v G.Pd = 0
  unfold Pd
  simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C]
  rw [hEU, hEV, hEW]
  linear_combination G.Mz ^ 2 * hκ

end Cfg

end

end SurfaceCore
