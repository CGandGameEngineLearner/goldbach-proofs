import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.SubstDefs
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.MainCompareAlg
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LocalRead2
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.NormRead

/-!
Main chain: local facts on the orbit (local24), the readings (eval24) at each place, and the
comparison of (readnorm24) with (sub24) at each place.

* `Cfg.orb_eq`, `Cfg.nu_loc` : `orb w = centre + S ν`, `ν ≡ wmat w · e3` modulo `S`.
* `Cfg.read_place` : `X ≡ D^k ρ p(P)`, `Y ≡ D^(k+1) ρ q(P)` modulo the place.
* `Cfg.compare` : `f_i ^ bx i ∣ Qb ↔ test i passes`.
-/

namespace SurfaceCore

open Polynomial Matrix

namespace Cfg

noncomputable section

variable {G : Cfg} {W : ℕ → Prop}

theorem toQ_mul (x y : Polynomial ℤ) : toQ (x * y) = toQ x * toQ y := Polynomial.map_mul _
theorem toQ_pow (x : Polynomial ℤ) (j : ℕ) : toQ (x ^ j) = toQ x ^ j := Polynomial.map_pow _ _
theorem toQ_sub (x y : Polynomial ℤ) : toQ (x - y) = toQ x - toQ y := Polynomial.map_sub _
theorem toQ_add (x y : Polynomial ℤ) : toQ (x + y) = toQ x + toQ y := Polynomial.map_add _
theorem toQ_C (z : ℤ) : toQ (C z) = C (z : ℚ) := by simp

theorem S_monic' (h : G.Ok W) : G.S.Monic := h.F_monic.pow _

theorem local_spec (h : G.Ok W) (w : List (Fin 3)) :
    (G.data.orb w = fun j => ![G.α, G.β, G.γ] j + G.S * G.nu w j) ∧
    ∀ j, G.S ∣ G.nu w j - ((wmat w).map (evABC G.α G.β G.γ) *ᵥ ![0, 0, 1]) j := by
  obtain ⟨n, hn, hloc⟩ := local24 G.α G.β G.γ G.S G.K G.a G.b G.c h.cong_K h.cong_a h.cong_b
    h.cong_c w
  have horb : G.data.orb w = fun j => ![G.α, G.β, G.γ] j + G.S * n j := hn
  have hnu : ∀ j, G.nu w j = n j := by
    intro j
    simp only [nu, horb, add_sub_cancel_left]
    exact mul_divByMonic_cancel_left _ (S_monic' h)
  refine ⟨?_, fun j => ?_⟩
  · funext j; rw [horb, hnu]
  · rw [hnu]; exact hloc j

theorem orb_eq (h : G.Ok W) (w : List (Fin 3)) :
    G.data.orb w = fun j => ![G.α, G.β, G.γ] j + G.S * G.nu w j := (local_spec h w).1

theorem nu_loc (h : G.Ok W) (w : List (Fin 3)) (j : Fin 3) :
    G.S ∣ G.nu w j - ((wmat w).map (evABC G.α G.β G.γ) *ᵥ ![0, 0, 1]) j := (local_spec h w).2 j

theorem fQ_eq (i : Fin G.n) :
    G.fQ i = (X - C ((G.cs i : ℤ) : ℚ)) ^ 2 - C (((G.τ i).r : ℤ) : ℚ) := by
  simp [fQ, fZ]

theorem fQ_ne (i : Fin G.n) : G.fQ i ≠ 0 := by
  intro h0
  have := congrArg natDegree h0
  rw [fQ_eq, natDegree_sub_C, natDegree_pow, natDegree_X_sub_C] at this
  simp at this

theorem fQ_C (i : Fin G.n) (x : ℚ) (hx : G.fQ i ∣ C x) : x = 0 := by
  rw [fQ_eq] at hx
  exact (lin_dvd_f (c := ((G.cs i : ℤ) : ℚ)) (r := (((G.τ i).r : ℤ) : ℚ)) (x := x) (y := 0) (by rw [map_zero, zero_mul, add_zero]; exact hx)).1

theorem toQF_eq (h : G.Ok W) (i : Fin G.n) :
    toQ G.F = G.fQ i * ∏ j ∈ Finset.univ.erase i, G.fQ j := by
  rw [h.F_eq]
  show Polynomial.map _ _ = _
  rw [Polynomial.map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rfl

theorem cop_rest (h : G.Ok W) (i : Fin G.n) :
    IsCoprime (G.fQ i) (∏ j ∈ Finset.univ.erase i, G.fQ j) :=
  IsCoprime.prod_right (fun j hj => h.cop i j (Finset.ne_of_mem_erase hj).symm)

theorem dvd_of_fg {f g Z : Polynomial ℚ} (hf : f ≠ 0) (hcop : IsCoprime f g) (a : ℕ)
    (hd : f ^ (a + 1) ∣ (f * g) * Z) : f ^ a ∣ Z := by
  rw [pow_succ', mul_assoc] at hd
  exact (IsCoprime.pow_left hcop).dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hf).mp hd)

theorem r_ne (h : G.Ok W) (i : Fin G.n) : (((G.τ i).r : ℤ) : ℚ) ≠ 0 := by
  intro h0
  apply h.nonsq i
  have : (G.τ i).r = 0 := by exact_mod_cast h0
  rw [this]; exact ⟨0, by simp⟩

theorem evQ_const (v : Fin 3 → ℤ) (p : P3) :
    evQ (fun i => C ((v i : ℤ) : ℚ)) p = C ((MvPolynomial.eval v p : ℤ) : ℚ) := by
  have hφ : evQ (fun i => C ((v i : ℤ) : ℚ)) =
      (Polynomial.C.comp (Int.castRingHom ℚ)).comp (MvPolynomial.eval v) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evQ]
    · intro i; simp [evQ]
  rw [hφ]; rfl

theorem evQ_pt (τ : Test) (p : P3) :
    evQ ![C ((τ.r : ℤ) : ℚ), C (((τ.b : ℤ) : ℚ) ^ 2), 1] p =
      C ((MvPolynomial.eval τ.pt p : ℤ) : ℚ) := by
  rw [← evQ_const]
  congr 2
  funext i; fin_cases i <;> simp [Test.pt]

theorem toQ_evABC (α β γ : Polynomial ℤ) (E : P3) :
    toQ (evABC α β γ E) = evQ ![toQ α, toQ β, toQ γ] E := by
  have hφ : (Polynomial.mapRingHom (Int.castRingHom ℚ)).comp (evABC α β γ) =
      evQ ![toQ α, toQ β, toQ γ] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evABC, evQ]
    · intro i; fin_cases i <;> simp [evABC, evQ]
  exact congrArg (fun φ : P3 →+* Polynomial ℚ => φ E) hφ

theorem k_ge (G : Cfg) : 2 ≤ G.k := by unfold k; omega
theorem m_ge (G : Cfg) : 2 * G.k + 6 ≤ G.m := by unfold k m; omega

/-- One reading (eval24) at place `i`. -/
theorem read_one (h : G.Ok W) (w : List (Fin 3)) (i : Fin G.n) (n : ℕ) (hn : n ≤ G.k + 1)
    (a : Fin 3) (Mo pz : P3) (hMo : evQ ![G.ρ i, C (((G.τ i).b : ℤ) : ℚ), 1] Mo = G.ρ i)
    (hE : MvPolynomial.homogeneousComponent n (wmat w a 2) = Mo * sq pz)
    (Xp : Polynomial ℚ) (hX : toQ (G.nu w a) = toQ G.F ^ n * Xp) :
    G.fQ i ∣ Xp - C ((G.Dc : ℚ) ^ n * ((MvPolynomial.eval (G.τ i).pt pz : ℤ) : ℚ)) * G.ρ i := by
  set f := G.fQ i
  set g := ∏ j ∈ Finset.univ.erase i, G.fQ j
  have hFfg := toQF_eq h i
  have hf0 := fQ_ne i
  have hcop := cop_rest h i
  obtain ⟨α1, hα1⟩ := h.Fα
  obtain ⟨β1, hβ1⟩ := h.Fβ
  obtain ⟨γ1, hγ1⟩ := h.Fγ
  have hdiv : ∀ (x y : Polynomial ℤ) (z : Polynomial ℚ), x = G.F * y →
      f ^ (G.k + 4) ∣ toQ x - toQ G.F * z → f ^ (n + 1) ∣ toQ y - z := by
    intro x y z hxy hd
    rw [hxy, toQ_mul, ← mul_sub, hFfg] at hd
    have := dvd_of_fg hf0 hcop (G.k + 3) hd
    exact (pow_dvd_pow f (by omega)).trans this
  have hα' := hdiv _ _ _ hα1 (by have := h.cα i; rwa [mul_assoc] at this)
  have hβ' := hdiv _ _ _ hβ1 (by have := h.cβ i; rwa [mul_assoc] at this)
  have hγ' := hdiv _ _ _ hγ1 (h.cγ i)
  have hloc := nu_loc h w a
  have hloc' : f ^ (n + 1) ∣ toQ (G.nu w a) -
      evQ ![f * g * toQ α1, f * g * toQ β1, f * g * toQ γ1] (wmat w a 2) := by
    have e1 : ((wmat w).map (evABC G.α G.β G.γ) *ᵥ ![0, 0, 1]) a = evABC G.α G.β G.γ (wmat w a 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [e1] at hloc
    have h2 := Polynomial.map_dvd (Int.castRingHom ℚ) hloc
    rw [Polynomial.map_sub] at h2
    rw [show Polynomial.map (Int.castRingHom ℚ) (evABC G.α G.β G.γ (wmat w a 2)) =
      toQ (evABC G.α G.β G.γ (wmat w a 2)) from rfl, toQ_evABC] at h2
    have e2 : ![toQ G.α, toQ G.β, toQ G.γ] = ![f * g * toQ α1, f * g * toQ β1, f * g * toQ γ1] := by
      rw [hα1, hβ1, hγ1]; simp only [toQ_mul, hFfg]; rfl
    rw [e2] at h2
    refine dvd_trans ?_ h2
    have : toQ G.S = (f * g) ^ G.m := by rw [S, toQ_pow, hFfg]
    rw [show Polynomial.map (Int.castRingHom ℚ) G.S = toQ G.S from rfl, this, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow f (by have := m_ge G; omega)) _
  have hρ2 : f ^ (n + 1) ∣ G.ρ i ^ 2 - C (((G.τ i).r : ℤ) : ℚ) :=
    (pow_dvd_pow f (by omega)).trans (h.ρ2 i)
  have hlin : ∀ x y : ℚ, f ∣ C x + C y * (X - C ((G.cs i : ℤ) : ℚ)) → x = 0 ∧ y = 0 := by
    intro x y hxy; rw [show f = _ from fQ_eq i] at hxy; exact lin_dvd_f hxy
  have := reading n ((G.cs i : ℤ) : ℚ) (((G.τ i).r : ℤ) : ℚ) f (G.ρ i) g hf0 hlin (h.ρ1 i) hρ2 hcop
    (G.Dc : ℚ) (((G.τ i).b : ℤ) : ℚ) (toQ α1) (toQ β1) (toQ γ1) hα' (by rw [map_mul]; exact hβ') hγ' (wmat w a 2)
    (toQ (G.nu w a)) Xp hloc' (by rw [hX, hFfg]) pz Mo hMo hE
  rw [evQ_pt] at this
  convert this using 2
  simp only [map_mul, map_pow]; ring

/-- Both readings at place `i`. -/
theorem read_place (h : G.Ok W) (w : List (Fin 3)) (p q : P3)
    (hp : MvPolynomial.homogeneousComponent G.k (wmat w 0 2) = MvPolynomial.X 0 * MvPolynomial.X 2 * sq p)
    (hq : MvPolynomial.homogeneousComponent (G.k + 1) (wmat w 1 2) = MvPolynomial.X 0 * sq q)
    (Xp Yp : Polynomial ℚ) (hX : toQ (G.nu w 0) = toQ G.F ^ G.k * Xp)
    (hY : toQ (G.nu w 1) = toQ G.F ^ (G.k + 1) * Yp) (i : Fin G.n) :
    G.fQ i ∣ Xp - C ((G.Dc : ℚ) ^ G.k * ((MvPolynomial.eval (G.τ i).pt p : ℤ) : ℚ)) * G.ρ i ∧
    G.fQ i ∣ Yp - C ((G.Dc : ℚ) ^ (G.k + 1) * ((MvPolynomial.eval (G.τ i).pt q : ℤ) : ℚ)) * G.ρ i :=
  ⟨read_one h w i G.k (by omega) 0 _ p (by simp [evQ]) hp Xp hX,
   read_one h w i (G.k + 1) le_rfl 1 _ q (by simp [evQ]) hq Yp hY⟩

/-- (readnorm24) against (sub24): the expansion of the carry polynomial. -/
theorem Qb_expand (h : G.Ok W) (w : List (Fin 3)) (e : ℕ) (Xp Yp : Polynomial ℚ)
    (hX : toQ (G.nu w 0) = toQ G.F ^ G.k * Xp) (hY : toQ (G.nu w 1) = toQ G.F ^ (G.k + 1) * Yp)
    (hw1 : toQ G.F ∣ toQ (G.nu w 2) - 1) :
    toQ G.F ^ (2 * G.k + 1) ∣ toQ (G.Qb e w) + C (G.e2 : ℚ) * toQ G.F ^ (2 * G.k) * Xp ^ 2
      + toQ G.F ^ (2 * G.k - 1) * (toQ (G.A 0) + C (e : ℚ) * toQ (G.A 1) + toQ (G.A 2) * Xp
        + toQ (G.A 3) * Yp)
      + toQ G.F ^ (2 * G.k) * (toQ (G.B 0) + C (e : ℚ) * toQ (G.B 1) + toQ (G.B 2) * Xp
        + toQ (G.B 3) * Yp) := by
  have hm : act (toQ G.K) (toQ G.a) (toQ G.b) (toQ G.c) w ![toQ G.α, toQ G.β, toQ G.γ + toQ G.S] =
      fun j => ![toQ G.α, toQ G.β, toQ G.γ] j + toQ G.S * toQ (G.nu w j) := by
    have e0 := act_map (Polynomial.mapRingHom (Int.castRingHom ℚ)) G.K G.a G.b G.c w
      ![G.α, G.β, G.γ + G.S]
    have e1 : (fun j => (Polynomial.mapRingHom (Int.castRingHom ℚ)) (![G.α, G.β, G.γ + G.S] j)) =
        ![toQ G.α, toQ G.β, toQ G.γ + toQ G.S] := by
      funext j; fin_cases j <;> simp
    rw [e1] at e0
    simp only [coe_mapRingHom] at e0
    rw [← e0]
    have horb := orb_eq h w
    have e2 : ∀ j, act G.K G.a G.b G.c w ![G.α, G.β, G.γ + G.S] j =
        ![G.α, G.β, G.γ] j + G.S * G.nu w j := fun j => congrFun horb j
    funext j; rw [e2]; fin_cases j <;> simp
  have hdvdQ : ∀ {x y : Polynomial ℤ}, x ∣ y → toQ x ∣ toQ y := fun hxy => Polynomial.map_dvd _ hxy
  have hS : toQ G.S = toQ G.F ^ G.m := by rw [S, toQ_pow]
  have hrn := readnorm_of_unit (toQ G.α) (toQ G.β) (toQ G.γ) (toQ G.S) (toQ G.K) (toQ G.a) (toQ G.b)
    (toQ G.c)
    (by have := hdvdQ h.cong_K; simpa using this)
    (by have := hdvdQ h.cong_a; simpa using this)
    (by have := hdvdQ h.cong_b; simpa using this)
    (by have := hdvdQ h.cong_c; simpa using this)
    w (fun j => toQ (G.nu w j)) hm (toQ G.F) G.k G.m hS (by have := m_ge G; omega)
    (hdvdQ h.Fα) (hdvdQ h.Fβ) (hdvdQ h.Fγ) Xp Yp hX hY hw1
    (by rw [Ne, Polynomial.map_eq_zero_iff (RingHom.injective_int _)]; exact h.F_monic.ne_zero)
    (by rw [← map_ofNat C 2]; exact Polynomial.isUnit_C.mpr (by norm_num))
  obtain ⟨u, hu⟩ := hrn
  refine ⟨C (G.e2 : ℚ) * u, ?_⟩
  simp only [Qb, g0b, geb, gxb, gyb, toQ_sub, toQ_add, toQ_mul, toQ_pow, toQ_C]
  push_cast
  simp only [map_mul, map_ofNat]
  rw [hX, hY] at hu ⊢
  have hk : G.k = 2 * G.d + 2 := rfl
  have e3 : 2 * G.k - 1 = 2 * G.d + 2 + (2 * G.d + 1) := by omega
  have e4 : G.k - 1 = 2 * G.d + 1 := by omega
  have e5 : G.k - 2 = 2 * G.d := by omega
  rw [e3, e4, e5]
  rw [hk] at hu ⊢
  linear_combination (C (G.e2 : ℚ)) * hu

/-- The comparison at place `i` (both directions). -/
theorem compare (h : G.Ok W) (w : List (Fin 3)) (e : ℕ) (p q : P3)
    (hp : MvPolynomial.homogeneousComponent G.k (wmat w 0 2) = MvPolynomial.X 0 * MvPolynomial.X 2 * sq p)
    (hq : MvPolynomial.homogeneousComponent (G.k + 1) (wmat w 1 2) = MvPolynomial.X 0 * sq q)
    (X Y : Polynomial ℚ) (hX : toQ (G.nu w 0) = toQ G.F ^ G.k * X)
    (hY : toQ (G.nu w 1) = toQ G.F ^ (G.k + 1) * Y)
    (hw1 : toQ G.F ∣ toQ (G.nu w 2) - 1) (i : Fin G.n) :
    G.fQ i ^ G.bx i ∣ toQ (G.Qb e w) ↔ (G.τ i).val p q e = 0 := by
  obtain ⟨hXr, hYr⟩ := read_place h w p q hp hq X Y hX hY i
  have hE := Qb_expand h w e X Y hX hY hw1
  rw [toQF_eq h i] at hE
  have hv : (G.τ i).val p q e = (G.τ i).valv ((MvPolynomial.eval (G.τ i).pt p : ℤ) : ℚ)
      ((MvPolynomial.eval (G.τ i).pt q : ℤ) : ℚ) e := rfl
  rw [hv]
  have hρ2 : G.fQ i ∣ G.ρ i ^ 2 - C (((G.τ i).r : ℤ) : ℚ) :=
    (dvd_pow_self _ (by omega)).trans (h.ρ2 i)
  have hD : (G.Dc : ℚ) ≠ 0 := by exact_mod_cast h.Dc_pos.ne'
  have he : (G.e2 : ℚ) ≠ 0 := by exact_mod_cast h.e2_pos.ne'
  cases hs : (G.τ i).sq
  · have hb : G.bx i = 2 * G.k := by simp [bx, hs]
    rw [hb]
    exact compare_lin (G.fQ i) _ (G.ρ i) X Y _ _ _ _ _ _ _ _ _ G.k (k_ge G) (fQ_C i) (fQ_ne i)
      (cop_rest h i) _ _ _ _ _ (r_ne h i) hD he hρ2 hXr hYr (G.τ i) e hs hE
      (h.lin0 i hs) (h.lin1 i hs) (h.lin2 i hs) (h.lin3 i hs)
  · have hb : G.bx i = 2 * G.k + 1 := by simp [bx, hs]
    rw [hb]
    exact compare_sq (G.fQ i) _ (G.ρ i) X Y _ _ _ _ _ _ _ _ _ G.k (k_ge G) (fQ_C i) (fQ_ne i)
      (cop_rest h i) _ _ _ _ _ (r_ne h i) hD he hρ2 hXr hYr (G.τ i) e hs hE
      (h.sqA i hs 0) (h.sqA i hs 1) (h.sqA i hs 2) (h.sqA i hs 3)
      (h.sq0 i hs) (h.sq1 i hs) (h.sq2 i hs) (h.sq3 i hs)

end

end Cfg

end SurfaceCore
