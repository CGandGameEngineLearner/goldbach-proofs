import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.Basic
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflMat
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.FibreIter

/-!
# Fibre: periodicity of the powers of a word at an integer specialization

Local form of the Vieta action (manuscript (local24), at the level of points):
near the centre `(α, β, γ)`, with `S ^ 2 ∣ K - 1` and the congruences of (choice24),
a point `cen + S y` is sent by the letter `i` to `cen + S (L_i y + S ψ)`, where `L_i` is the
reflection matrix `Smat i` with `A, B, C := α, β, γ`.  For a word, `L_w = wmat w`.

Main result `orbit_period` (integer specialization): if the specialized matrix of `h` is the
identity modulo a prime `p ∣ S(t)`, then the orbit points `h ^ n (cen + S y)` and
`h ^ n' (cen + S y)` agree modulo `S(t) p ^ (1 + a)` whenever `n ≡ n'` modulo `p ^ a`.
This is the step of densefibres24 giving `w_n ≡ w_δ (mod p ^ (m λ))`.
The proof substitutes polynomials (`bind₁`) and uses `iter_congr` of `FibreIter`.
-/

namespace SurfaceCore

open MvPolynomial Matrix

section Local

variable {R : Type*} [CommRing R]

/-- The linear part of the letter `i` at the centre `(α, β, γ)`. -/
def lin (α β γ : R) : Fin 3 → (Fin 3 → R) → Fin 3 → R
  | 0, y => ![-y 0 + γ * y 1 + β * y 2, y 1, y 2]
  | 1, y => ![y 0, γ * y 0 - y 1 + α * y 2, y 2]
  | 2, y => ![y 0, y 1, β * y 0 + α * y 1 - y 2]

/-- The linear part of a word (last letter acting first). -/
def linW (α β γ : R) (w : List (Fin 3)) (y : Fin 3 → R) : Fin 3 → R :=
  w.foldr (fun i z => lin α β γ i z) y

@[simp] theorem linW_nil (α β γ : R) (y : Fin 3 → R) : linW α β γ [] y = y := rfl

@[simp] theorem linW_cons (α β γ : R) (i : Fin 3) (w : List (Fin 3)) (y : Fin 3 → R) :
    linW α β γ (i :: w) y = lin α β γ i (linW α β γ w y) := rfl

/-- Points near the centre. -/
def pt (α β γ σ : R) (y : Fin 3 → R) : Fin 3 → R := ![α + σ * y 0, β + σ * y 1, γ + σ * y 2]

theorem lin_add_smul (α β γ σ : R) (i : Fin 3) (y z : Fin 3 → R) :
    lin α β γ i (fun j => y j + σ * z j) = fun j => lin α β γ i y j + σ * lin α β γ i z j := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [lin] <;> ring

/-- One letter near the centre. -/
theorem vieta_local (K a b c α β γ σ k a1 b1 c1 : R) (hK : K = 1 + σ ^ 2 * k)
    (ha : a = 2 * α - β * γ + σ ^ 2 * a1) (hb : b = 2 * β - α * γ + σ ^ 2 * b1)
    (hc : c = 2 * γ - α * β + σ ^ 2 * c1) (i : Fin 3) (y : Fin 3 → R) :
    ∃ ψ : Fin 3 → R, vieta K a b c i (pt α β γ σ y) =
      pt α β γ σ (fun j => lin α β γ i y j + σ * ψ j) := by
  subst hK ha hb hc
  fin_cases i
  · refine ⟨![y 1 * y 2 + k * (β + σ * y 1) * (γ + σ * y 2) + a1, 0, 0], ?_⟩
    funext j
    fin_cases j <;> simp [pt, lin] <;> ring
  · refine ⟨![0, y 0 * y 2 + k * (α + σ * y 0) * (γ + σ * y 2) + b1, 0], ?_⟩
    funext j
    fin_cases j <;> simp [pt, lin] <;> ring
  · refine ⟨![0, 0, y 0 * y 1 + k * (α + σ * y 0) * (β + σ * y 1) + c1], ?_⟩
    funext j
    fin_cases j <;> simp [pt, lin] <;> ring

/-- A word near the centre. -/
theorem act_local (K a b c α β γ σ k a1 b1 c1 : R) (hK : K = 1 + σ ^ 2 * k)
    (ha : a = 2 * α - β * γ + σ ^ 2 * a1) (hb : b = 2 * β - α * γ + σ ^ 2 * b1)
    (hc : c = 2 * γ - α * β + σ ^ 2 * c1) (w : List (Fin 3)) (y : Fin 3 → R) :
    ∃ ψ : Fin 3 → R, act K a b c w (pt α β γ σ y) =
      pt α β γ σ (fun j => linW α β γ w y j + σ * ψ j) := by
  induction w with
  | nil => exact ⟨0, by simp [act]⟩
  | cons i w ih =>
    obtain ⟨ψ, hψ⟩ := ih
    obtain ⟨ψ', hψ'⟩ := vieta_local K a b c α β γ σ k a1 b1 c1 hK ha hb hc i
      (fun j => linW α β γ w y j + σ * ψ j)
    refine ⟨fun j => lin α β γ i ψ j + ψ' j, ?_⟩
    rw [act_cons, hψ, hψ', lin_add_smul, linW_cons]
    congr 1
    funext j
    ring

end Local

section Matrix

variable {R : Type*} [CommRing R]

/-- The integer matrix of a word at the centre `(α, β, γ)`. -/
noncomputable def Mw (α β γ : ℤ) (w : List (Fin 3)) : Matrix (Fin 3) (Fin 3) ℤ :=
  (wmat w).map (MvPolynomial.eval ![α, β, γ])

theorem lin_eq_mulVec (α β γ : ℤ) (i : Fin 3) (y : Fin 3 → R) :
    lin (α : R) (β : R) (γ : R) i y =
      (((Smat i).map (MvPolynomial.eval ![α, β, γ])).map (Int.castRingHom R)) *ᵥ y := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [lin, Smat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem linW_eq_mulVec (α β γ : ℤ) (w : List (Fin 3)) (y : Fin 3 → R) :
    linW (α : R) (β : R) (γ : R) w y = ((Mw α β γ w).map (Int.castRingHom R)) *ᵥ y := by
  induction w with
  | nil =>
    simp [Mw]
  | cons i w ih =>
    rw [linW_cons, ih, lin_eq_mulVec, Matrix.mulVec_mulVec]
    congr 1
    simp only [Mw, wmat_cons, Matrix.map_mul]

end Matrix

section Low

/-- A polynomial in `m ^ n` evaluated at multiples of `d` is divisible by `d ^ n`. -/
theorem eval_dvd_of_low {n : ℕ} {q : P3} (hq : low n q) (v : Fin 3 → ℤ) (d : ℤ)
    (hv : ∀ i, d ∣ v i) : d ^ n ∣ MvPolynomial.eval v q := by
  rw [MvPolynomial.eval_eq']
  apply Finset.dvd_sum
  intro s hs
  apply Dvd.dvd.mul_left
  have h1 : d ^ s.degree ∣ ∏ i, v i ^ s i := by
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow_of_dvd (hv i) _)
  exact dvd_trans (pow_dvd_pow d (hq s hs)) h1

/-- From the filtration statement of Lemma reflection24 to the hypothesis of `orbit_period`. -/
theorem Mw_sub_one_dvd {k : ℕ} (hk : 1 ≤ k) {w : List (Fin 3)} (hw : mlow k (wmat w - 1))
    (α β γ d : ℤ) (hα : d ∣ α) (hβ : d ∣ β) (hγ : d ∣ γ) (r s : Fin 3) :
    d ∣ Mw α β γ w r s - (1 : Matrix (Fin 3) (Fin 3) ℤ) r s := by
  have hv : ∀ i, d ∣ (![α, β, γ] : Fin 3 → ℤ) i := by
    intro i; fin_cases i <;> simpa
  have h1 := eval_dvd_of_low (hw r s) ![α, β, γ] d hv
  have e : MvPolynomial.eval ![α, β, γ] ((wmat w - 1) r s) =
      Mw α β γ w r s - (1 : Matrix (Fin 3) (Fin 3) ℤ) r s := by
    rw [Matrix.sub_apply, map_sub, Mw, Matrix.map_apply]
    congr 1
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [← e]
  exact dvd_trans (dvd_pow_self d (by omega)) h1

end Low

section Period

/-- Powers of a word. -/
def wpow (h : List (Fin 3)) : ℕ → List (Fin 3)
  | 0 => []
  | n + 1 => h ++ wpow h n

/-- Periodicity of the orbit of `h ^ n` at an integer specialization. -/
theorem orbit_period (K a b c α β γ σ : ℤ) (hK : σ ^ 2 ∣ K - 1)
    (ha : σ ^ 2 ∣ a - (2 * α - β * γ)) (hb : σ ^ 2 ∣ b - (2 * β - α * γ))
    (hc : σ ^ 2 ∣ c - (2 * γ - α * β)) (p : ℕ) (hpσ : (p : ℤ) ∣ σ) (h : List (Fin 3))
    (hM : ∀ r s, (p : ℤ) ∣ Mw α β γ h r s - (1 : Matrix (Fin 3) (Fin 3) ℤ) r s)
    (e : ℕ) {n n' : ℕ} (hn : n ≡ n' [MOD p ^ e]) (y : Fin 3 → ℤ) (j : Fin 3) :
    σ * (p : ℤ) ^ (1 + e) ∣ act K a b c (wpow h n) (pt α β γ σ y) j
      - act K a b c (wpow h n') (pt α β γ σ y) j := by
  classical
  obtain ⟨k, hk⟩ := hK
  obtain ⟨a1, ha1⟩ := ha
  obtain ⟨b1, hb1⟩ := hb
  obtain ⟨c1, hc1⟩ := hc
  set A := MvPolynomial (Fin 3) ℤ
  let φ : ℤ →+* A := Int.castRingHom A
  -- the local map over the polynomial ring
  obtain ⟨ψ, hψ⟩ := act_local (φ K) (φ a) (φ b) (φ c) (φ α) (φ β) (φ γ) (φ σ)
    (φ k) (φ a1) (φ b1) (φ c1)
    (by have hh := congrArg φ hk
        simp only [map_sub, map_mul, map_pow, map_one] at hh
        linear_combination hh)
    (by have hh := congrArg φ ha1
        simp only [map_sub, map_mul, map_pow, map_add, map_ofNat] at hh ⊢
        linear_combination hh)
    (by have hh := congrArg φ hb1
        simp only [map_sub, map_mul, map_pow, map_add, map_ofNat] at hh ⊢
        linear_combination hh)
    (by have hh := congrArg φ hc1
        simp only [map_sub, map_mul, map_pow, map_add, map_ofNat] at hh ⊢
        linear_combination hh)
    h (fun i => X i)
  set G : Fin 3 → A := fun j => linW (φ α) (φ β) (φ γ) h (fun i => X i) j + φ σ * ψ j with hG
  let Gf : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun y j => MvPolynomial.eval y (G j)
  -- the action of `h` on integer points
  have hstep : ∀ z : Fin 3 → ℤ, act K a b c h (pt α β γ σ z) = pt α β γ σ (Gf z) := by
    intro z
    have hm := act_map (MvPolynomial.eval z) (φ K) (φ a) (φ b) (φ c) h (pt (φ α) (φ β) (φ γ) (φ σ) (fun i => X i))
    rw [hψ] at hm
    have e1 : ∀ u : ℤ, MvPolynomial.eval z (φ u) = u := by intro u; simp [φ]
    simp only [e1] at hm
    have e2 : (fun j => MvPolynomial.eval z (pt (φ α) (φ β) (φ γ) (φ σ) (fun i => X i) j))
        = pt α β γ σ z := by
      funext j; fin_cases j <;> simp [pt, φ]
    have e3 : (fun j => MvPolynomial.eval z (pt (φ α) (φ β) (φ γ) (φ σ) G j))
        = pt α β γ σ (Gf z) := by
      funext j; fin_cases j <;> simp [pt, φ, Gf]
    rw [e2] at hm
    rw [← hm, ← e3]
  have hpow : ∀ (m : ℕ) (z : Fin 3 → ℤ),
      act K a b c (wpow h m) (pt α β γ σ z) = pt α β γ σ (Gf^[m] z) := by
    intro m
    induction m with
    | zero => intro z; simp [wpow, act]
    | succ m ih =>
      intro z
      rw [wpow, act_append, ih, hstep, Function.iterate_succ_apply']
  -- the substitution endomorphism
  let τ : A →+* A := (MvPolynomial.bind₁ G).toRingHom
  have hτX : ∀ i, τ (X i) = G i := by
    intro i; show MvPolynomial.bind₁ G (X i) = G i; exact MvPolynomial.bind₁_X_right G i
  have hev : ∀ (m : ℕ) (z : Fin 3 → ℤ) (Q : A),
      MvPolynomial.eval z ((⇑τ)^[m] Q) = MvPolynomial.eval (Gf^[m] z) Q := by
    intro m
    induction m with
    | zero => intro z Q; rfl
    | succ m ih =>
      intro z Q
      rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']
      have : (MvPolynomial.eval (Gf^[m] z)).comp τ = MvPolynomial.eval (Gf (Gf^[m] z)) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [τ]
        · intro i; simp [τ, Gf]
      exact congrArg (fun F : A →+* ℤ => F Q) this
  -- `τ` is the identity modulo `p`
  have hGX : ∀ i, ∃ u : A, G i - X i = (p : A) * u := by
    intro i
    have hl := linW_eq_mulVec (R := A) α β γ h (fun i => X i)
    have e : G i - X i = (((Mw α β γ h - 1).map (Int.castRingHom A)) *ᵥ (fun i => X i)) i
        + φ σ * ψ i := by
      rw [hG]
      simp only
      rw [show (φ α) = (α : A) from rfl, show (φ β) = (β : A) from rfl,
        show (φ γ) = (γ : A) from rfl, hl, Matrix.map_sub _ (map_sub _), Matrix.sub_mulVec, Pi.sub_apply,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      ring
    rw [e]
    obtain ⟨σ', hσ'⟩ := hpσ
    choose v hv using hM
    refine ⟨∑ s, (v i s : A) * X s + (σ' : A) * ψ i, ?_⟩
    rw [Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro s _
      rw [Matrix.map_apply, Matrix.sub_apply, hv i s]
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      ring
    · rw [hσ']
      simp only [φ, eq_intCast, Int.cast_mul, Int.cast_natCast]
      ring
  have hτ : ∀ Q : A, PDvd p 1 (τ Q - Q) := by
    have hmulp : ∀ (u v : A), PDvd p 1 u → PDvd p 1 (u * v) := by
      rintro u v ⟨u', rfl⟩
      exact ⟨u' * v, by rw [smul_mul_assoc]⟩
    have hmulp' : ∀ (u v : A), PDvd p 1 v → PDvd p 1 (u * v) := by
      intro u v hv'
      rw [mul_comm]; exact hmulp v u hv'
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r => simpa [τ] using pdvd_zero (A := A) p 1
    | add P Q hP hQ =>
      rw [map_add, show τ P + τ Q - (P + Q) = (τ P - P) + (τ Q - Q) by ring]
      exact pdvd_add hP hQ
    | mul_X P i hP =>
      rw [map_mul, hτX, show τ P * G i - P * X i = (τ P - P) * G i + P * (G i - X i) by ring]
      apply pdvd_add (hmulp _ _ hP)
      apply hmulp'
      obtain ⟨u, hu⟩ := hGX i
      exact ⟨u, by rw [hu, pow_one, nsmul_eq_mul]⟩
  -- iterate
  obtain ⟨Z, hZ⟩ := iter_congr (le_refl 1) τ.toAddMonoidHom hτ e hn (X j)
  have hZ' : MvPolynomial.eval y ((⇑τ)^[n] (X j)) - MvPolynomial.eval y ((⇑τ)^[n'] (X j)) =
      (p : ℤ) ^ (1 + e) * MvPolynomial.eval y Z := by
    have := congrArg (MvPolynomial.eval y) hZ
    rw [map_sub, map_nsmul, nsmul_eq_mul] at this
    simpa using this
  rw [hev, hev] at hZ'
  simp only [MvPolynomial.eval_X] at hZ'
  rw [hpow, hpow]
  have hptd : ∀ u v : Fin 3 → ℤ, pt α β γ σ u j - pt α β γ σ v j = σ * (u j - v j) := by
    intro u v
    fin_cases j <;> simp [pt] <;> ring
  rw [hptd, hZ']
  exact ⟨MvPolynomial.eval y Z, by ring⟩

/-- The orbit of the data at `T = t` is the integer orbit of `pt (α, β, γ, S) (0, 0, 1)`. -/
theorem orb_eval (D : Data) (t : ℤ) (w : List (Fin 3)) :
    (fun j => (D.orb w j).eval t) = act (D.K.eval t) (D.a.eval t) (D.b.eval t) (D.c.eval t) w
      (pt (D.α.eval t) (D.β.eval t) (D.γ.eval t) (D.S.eval t) ![0, 0, 1]) := by
  have hm := act_map (Polynomial.evalRingHom t) D.K D.a D.b D.c w D.seed
  simp only [Polynomial.coe_evalRingHom] at hm
  rw [Data.orb, hm]
  congr 1
  funext j
  fin_cases j <;> simp [Data.seed, pt]

/-- `orbit_period` for the data of the construction, with the congruences of (choice24)
(the fields `cong_K`, `cong_a`, `cong_b`, `cong_c` of `Good`). -/
theorem orbit_period_data (D : Data) (hK : D.S ^ 2 ∣ D.K - 1)
    (ha : D.S ^ 2 ∣ D.a - (2 * D.α - D.β * D.γ)) (hb : D.S ^ 2 ∣ D.b - (2 * D.β - D.α * D.γ))
    (hc : D.S ^ 2 ∣ D.c - (2 * D.γ - D.α * D.β)) (t : ℤ) (p : ℕ) (hpS : (p : ℤ) ∣ D.S.eval t)
    (h : List (Fin 3))
    (hM : ∀ r s, (p : ℤ) ∣ Mw (D.α.eval t) (D.β.eval t) (D.γ.eval t) h r s
      - (1 : Matrix (Fin 3) (Fin 3) ℤ) r s)
    (e : ℕ) {n n' : ℕ} (hn : n ≡ n' [MOD p ^ e]) (j : Fin 3) :
    D.S.eval t * (p : ℤ) ^ (1 + e) ∣ (D.orb (wpow h n) j).eval t - (D.orb (wpow h n') j).eval t := by
  have ev : ∀ {f g : Polynomial ℤ}, f ∣ g → f.eval t ∣ g.eval t := by
    intro f g hfg
    obtain ⟨u, hu⟩ := hfg
    exact ⟨u.eval t, by rw [hu, Polynomial.eval_mul]⟩
  have hK' := ev hK
  have ha' := ev ha
  have hb' := ev hb
  have hc' := ev hc
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat] at hK' ha' hb' hc'
  have e1 := congrFun (orb_eval D t (wpow h n)) j
  have e2 := congrFun (orb_eval D t (wpow h n')) j
  rw [e1, e2]
  exact orbit_period _ _ _ _ _ _ _ _ hK' ha' hb' hc' p hpS h hM e hn _ j

end Period

end SurfaceCore
