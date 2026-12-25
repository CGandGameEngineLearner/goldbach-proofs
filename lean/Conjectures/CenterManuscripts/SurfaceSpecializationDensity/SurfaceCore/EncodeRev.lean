import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.SubstDefs
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.Descent
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflMain

/-!
Encode, reverse direction (block (C) of the main chain).

* `Cfg.good_integral`, `Cfg.good_orbit` : the `integral` and `orbit` fields of `Data.Good`.
* `Cfg.encode_mpr_of` : a solution over `Z[T]` forces `W e`, given the reverse direction of
  the comparison `Cfg.compare` (stated here as the hypothesis `Cfg.CmpRev`).

Route: a solution over a field `K` of characteristic zero gives a point `(U, V, W)` on the
cubic which is congruent to the seed modulo `S`; `descent` gives a reduced word; monic
division gives integrality.  Over `Z[T]` the third coordinate gives `H ∣ cst Qb`, the
comparison gives every test value zero, and `Ok.dir1` gives `W e`.
-/

namespace SurfaceCore

open Polynomial

/-- Vieta involutions preserve congruence to the seed modulo `S`. -/
theorem rev_vieta_cong {R : Type*} [CommRing R] (S K a b c α β γ : R) (hK : S ∣ K - 1)
    (ha : S ∣ a - (2 * α - β * γ)) (hb : S ∣ b - (2 * β - α * γ))
    (hc : S ∣ c - (2 * γ - α * β))
    (p : Fin 3 → R) (hp : ∀ j, S ∣ p j - ![α, β, γ + S] j) (i : Fin 3) :
    ∀ j, S ∣ vieta K a b c i p j - ![α, β, γ + S] j := by
  obtain ⟨r0, h0⟩ := hp 0
  obtain ⟨r1, h1⟩ := hp 1
  obtain ⟨r2, h2⟩ := hp 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  obtain ⟨k1, hk⟩ := hK
  obtain ⟨a1, ha⟩ := ha
  obtain ⟨b1, hb⟩ := hb
  obtain ⟨c1, hc⟩ := hc
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vieta_zero_apply, vieta_one_apply,
      vieta_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · exact ⟨k1 * p 1 * p 2 + r1 * p 2 + β * r2 + β + a1 - r0, by
      linear_combination (p 1 * p 2) * hk + p 2 * h1 + β * h2 + ha - h0⟩
  · exact ⟨r1, h1⟩
  · exact ⟨r2, h2⟩
  · exact ⟨r0, h0⟩
  · exact ⟨k1 * p 0 * p 2 + α + α * r2 + r0 * p 2 + b1 - r1, by
      linear_combination (p 0 * p 2) * hk + p 2 * h0 + α * h2 + hb - h1⟩
  · exact ⟨r2, h2⟩
  · exact ⟨r0, h0⟩
  · exact ⟨r1, h1⟩
  · exact ⟨k1 * p 0 * p 1 + α * r1 + r0 * p 1 + c1 - r2 - 2, by
      linear_combination (p 0 * p 1) * hk + p 1 * h0 + α * h1 + hc - h2⟩

/-- An integral monic factor: `c u = r` with `c` monic integral and `r` integral. -/
theorem rev_int_of_monic {K : Type*} [Field K] [CharZero K] {c r : Polynomial ℤ} (hc : c.Monic)
    {u : Polynomial K}
    (hu : Polynomial.map (Int.castRingHom K) c * u = Polynomial.map (Int.castRingHom K) r) :
    ∃ g : Polynomial ℤ, Polynomial.map (Int.castRingHom K) g = u := by
  have hinj : Function.Injective (Int.castRingHom K) := RingHom.injective_int _
  have hd : Polynomial.map (Int.castRingHom K) c ∣ Polynomial.map (Int.castRingHom K) r :=
    ⟨u, hu.symm⟩
  rw [Polynomial.map_dvd_map _ hinj hc] at hd
  obtain ⟨g, rfl⟩ := hd
  refine ⟨g, ?_⟩
  rw [Polynomial.map_mul] at hu
  exact (mul_left_cancel₀ (hc.map _).ne_zero hu).symm

/-- Solutions over `Z[T]` map to solutions over `K[T]`. -/
theorem rev_enc_map {K : Type} [Field K] (P : MvPolynomial (Fin 4) (Polynomial ℤ)) (e : ℕ)
    (x y z : Polynomial ℤ) (hE : Enc P ℤ e x y z) :
    Enc P K e (Polynomial.map (Int.castRingHom K) x) (Polynomial.map (Int.castRingHom K) y)
      (Polynomial.map (Int.castRingHom K) z) := by
  unfold Enc at *
  have := congrArg (Polynomial.mapRingHom (Int.castRingHom K)) hE
  rw [MvPolynomial.hom_eval₂, map_zero] at this
  convert this using 2
  · refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
    congr 1
  · funext i
    fin_cases i <;> simp

/-- If `S` is monic and `S ∣ M r` for a nonzero integer `M`, then `S ∣ r`. -/
theorem rev_dvd_of_dvd_C_mul {S r : Polynomial ℤ} (hS : S.Monic) {M : ℤ} (hM : M ≠ 0)
    (h : S ∣ C M * r) : S ∣ r := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  rw [← Polynomial.map_dvd_map _ hinj hS]
  have h' := Polynomial.map_dvd (Int.castRingHom ℚ) h
  rw [Polynomial.map_mul, Polynomial.map_C] at h'
  have hu : IsUnit (C ((Int.castRingHom ℚ) M)) :=
    Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (by simpa using hM))
  exact (hu.dvd_mul_left).1 h'

namespace Cfg

noncomputable section

variable (G : Cfg) {W : ℕ → Prop}

theorem rev_fZ_monic (i : Fin G.n) : (G.fZ i).Monic := by
  unfold fZ
  refine Monic.sub_of_left ((monic_X_sub_C _).pow 2) ?_
  rw [degree_pow, degree_X_sub_C]
  exact lt_of_le_of_lt degree_C_le (by decide)

theorem rev_F2_monic : G.F2.Monic :=
  monic_prod_of_monic _ _ (fun i _ => G.rev_fZ_monic i)

theorem rev_S_monic (h : G.Ok W) : G.S.Monic := h.F_monic.pow _

theorem rev_cX_monic (h : G.Ok W) : G.cX.Monic := (G.rev_S_monic h).mul (h.F_monic.pow _)

theorem rev_cY_monic (h : G.Ok W) : G.cY.Monic := (G.rev_S_monic h).mul (h.F_monic.pow _)

theorem rev_H_monic (h : G.Ok W) : G.H.Monic := (h.F_monic.pow _).mul G.rev_F2_monic

theorem rev_wtz_monic (h : G.Ok W) : G.wtz.Monic := (G.rev_S_monic h).mul (G.rev_H_monic h)

theorem rev_M_pos (h : G.Ok W) : 0 < G.M := Nat.mul_pos h.cst_pos (by have := h.e2_pos; omega)

theorem rev_k_ge : 2 ≤ G.k := by unfold k; omega

/-- The point `(U, V, W)` over `K[T]` attached to a solution `(e, x, y, z)`. -/
def rev_ptK (K : Type) [Field K] (e : ℕ) (x y z : Polynomial K) : Fin 3 → Polynomial K :=
  ![Polynomial.map (Int.castRingHom K) G.α + Polynomial.map (Int.castRingHom K) G.cX * x,
    Polynomial.map (Int.castRingHom K) G.β + Polynomial.map (Int.castRingHom K) G.cY * y,
    C (1 / (G.M : K)) * (Polynomial.map (Int.castRingHom K) G.wt0
      + Polynomial.map (Int.castRingHom K) G.wte * (e : Polynomial K)
      + Polynomial.map (Int.castRingHom K) G.wtx * x
      + Polynomial.map (Int.castRingHom K) G.wty * y
      + Polynomial.map (Int.castRingHom K) G.wtz * z)]

/-- A solution gives a point on the cubic at the level of the seed. -/
theorem rev_enc_cub (h : G.Ok W) {K : Type} [Field K] [CharZero K] (e : ℕ) (x y z : Polynomial K)
    (hE : Enc G.data.P K e x y z) :
    cub (Polynomial.map (Int.castRingHom K) G.K) (Polynomial.map (Int.castRingHom K) G.a)
      (Polynomial.map (Int.castRingHom K) G.b) (Polynomial.map (Int.castRingHom K) G.c)
      (G.rev_ptK K e x y z) = Polynomial.map (Int.castRingHom K) G.κ := by
  have hM : (G.M : K) ≠ 0 := Nat.cast_ne_zero.2 (G.rev_M_pos h).ne'
  have hinv : C (G.M : K) * C (1 / (G.M : K)) = 1 := by
    rw [← C_mul, mul_one_div_cancel hM, C_1]
  have hMz : Polynomial.map (Int.castRingHom K) G.Mz = C (G.M : K) := by
    simp [Mz]
  unfold Enc at hE
  change MvPolynomial.eval₂ _ _ G.Pd = 0 at hE
  simp only [Pd, Ub, Vb, Wb, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Polynomial.coe_mapRingHom, hMz,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at hE
  set mK := Polynomial.map (Int.castRingHom K) with hmK
  set u := mK G.α + mK G.cX * x with hu
  set v := mK G.β + mK G.cY * y with hv
  set wt := mK G.wt0 + mK G.wte * (e : Polynomial K) + mK G.wtx * x + mK G.wty * y
    + mK G.wtz * z with hwt
  set t := C (G.M : K) * C (1 / (G.M : K)) with ht
  have hM2 : (C (G.M : K)) ^ 2 ≠ 0 := pow_ne_zero _ (by simpa using hM)
  have key : (C (G.M : K)) ^ 2 * (cub (mK G.K) (mK G.a) (mK G.b) (mK G.c) (G.rev_ptK K e x y z)
      - mK G.κ) = 0 := by
    simp only [cub, rev_ptK, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination hE + (wt ^ 2 * (t + 1) - C (G.M : K) * mK G.K * u * v * wt
      - C (G.M : K) * mK G.c * wt) * hinv
  have := (mul_eq_zero.1 key).resolve_left hM2
  exact sub_eq_zero.1 this

/-- Field version of descent: a solution is a reduced word on the seed. -/
theorem rev_field_orbit (h : G.Ok W) {K : Type} [Field K] [CharZero K] (e : ℕ)
    (x y z : Polynomial K) (hE : Enc G.data.P K e x y z) :
    ∃ σ : List (Fin 3), Reduced σ ∧
      G.rev_ptK K e x y z = fun j => Polynomial.map (Int.castRingHom K) (G.data.orb σ j) := by
  have hinj : Function.Injective (Int.castRingHom K) := RingHom.injective_int _
  set φ := Polynomial.mapRingHom (Int.castRingHom K) with hφ
  have hφa : ∀ f : Polynomial ℤ, φ f = Polynomial.map (Int.castRingHom K) f := fun f => rfl
  have hdeg : ∀ f : Polynomial ℤ, (φ f).natDegree = f.natDegree := fun f => by
    rw [hφa]; exact natDegree_map_eq_of_injective hinj f
  have hseed : (fun j => φ (G.data.seed j)) = ![φ G.α, φ G.β, φ (G.γ + G.S)] := by
    funext j; fin_cases j <;> rfl
  have hcub : cub (φ G.K) (φ G.a) (φ G.b) (φ G.c) (G.rev_ptK K e x y z) =
      cub (φ G.K) (φ G.a) (φ G.b) (φ G.c) ![φ G.α, φ G.β, φ (G.γ + G.S)] := by
    have e1 := G.rev_enc_cub h e x y z hE
    have e2 := cub_map φ G.K G.a G.b G.c G.data.seed
    rw [hseed] at e2
    exact e1.trans e2
  have hγ0 : G.γ ≠ 0 := by
    intro h0; have := (h.pos 0).2.2.1; rw [h0] at this; simp at this
  have gaps : Gaps (φ G.K) (φ G.a) (φ G.b) (φ G.c) (φ G.α) (φ G.β) (φ (G.γ + G.S)) := by
    refine ⟨(h.α_monic.map _).ne_zero, (h.β_monic.map _).ne_zero, (h.γS_monic.map _).ne_zero,
      ?_, ?_, ?_, ?_⟩ <;> simp only [hdeg]
    · exact h.gap_a
    · exact h.gap_b
    · exact h.gap_c
    · exact h.gap_K
  -- the congruence class of the seed modulo `S`
  let Q : (Fin 3 → Polynomial K) → Prop := fun p =>
    ∀ j, φ G.S ∣ p j - ![φ G.α, φ G.β, φ G.γ + φ G.S] j
  have hS2 : ∀ f : Polynomial ℤ, G.S ^ 2 ∣ f → φ G.S ∣ φ f := fun f hf =>
    map_dvd φ ((dvd_pow_self G.S two_ne_zero).trans hf)
  have hQv : ∀ p i, Q p → Q (vieta (φ G.K) (φ G.a) (φ G.b) (φ G.c) i p) := by
    intro p i hp
    have hK := hS2 _ h.cong_K
    have ha := hS2 _ h.cong_a
    have hb := hS2 _ h.cong_b
    have hc := hS2 _ h.cong_c
    simp only [map_sub, map_mul, map_one, map_ofNat] at hK ha hb hc
    exact rev_vieta_cong _ _ _ _ _ _ _ _ hK ha hb hc p hp i
  have hsmall : ∀ f : Polynomial ℤ, f ≠ 0 → f.natDegree < G.S.natDegree → ¬ φ G.S ∣ φ f := by
    intro f hf hlt hd
    have hne : φ f ≠ 0 := by
      rw [hφa]; exact (Polynomial.map_ne_zero_iff hinj).2 hf
    have := natDegree_le_of_dvd hd hne
    rw [hdeg, hdeg] at this
    omega
  have hQ0 : ∀ p, Q p → ∀ i, p i ≠ 0 := by
    intro p hp i hpi
    have hpi' := hp i
    rw [hpi, zero_sub, dvd_neg] at hpi'
    fin_cases i
    · exact hsmall G.α h.α_monic.ne_zero h.α_lt hpi'
    · exact hsmall G.β h.β_monic.ne_zero h.β_lt hpi'
    · have : φ G.S ∣ φ G.γ := by
        have h2 : φ G.S ∣ φ G.γ + φ G.S := hpi'
        exact (dvd_add_left (dvd_refl _)).1 h2
      exact hsmall G.γ hγ0 h.γ_lt this
  have hQp : Q (G.rev_ptK K e x y z) := by
    have hM : (G.M : K) ≠ 0 := Nat.cast_ne_zero.2 (G.rev_M_pos h).ne'
    have hinv : C (1 / (G.M : K)) * C (G.M : K) = 1 := by
      rw [← C_mul, one_div_mul_cancel hM, C_1]
    have hMz : Polynomial.map (Int.castRingHom K) G.Mz = C (G.M : K) := by simp [Mz]
    intro j
    fin_cases j
    · refine ⟨φ (G.F ^ G.k) * x, ?_⟩
      change G.rev_ptK K e x y z 0 - φ G.α = _
      simp only [rev_ptK, cX, Matrix.cons_val_zero, hφa, Polynomial.map_mul]
      ring
    · refine ⟨φ (G.F ^ (G.k + 1)) * y, ?_⟩
      change G.rev_ptK K e x y z 1 - φ G.β = _
      simp only [rev_ptK, cY, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, hφa,
        Polynomial.map_mul]
      ring
    · refine ⟨C (1 / (G.M : K)) * (φ G.g0 + φ G.ge * (e : Polynomial K)
        + φ (G.F ^ G.k * G.gx) * x + φ (G.F ^ (G.k + 1) * G.gy) * y + φ G.H * z) - 1, ?_⟩
      change G.rev_ptK K e x y z 2 - (φ G.γ + φ G.S) = _
      simp only [rev_ptK, wt0, wte, wtx, wty, wtz, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, hφa, Polynomial.map_add, Polynomial.map_mul, hMz]
      linear_combination (Polynomial.map (Int.castRingHom K) G.γ) * hinv
  obtain ⟨σ, hσ, hp⟩ := descent gaps Q (fun p hp i => hQ0 p hp i) hQv _ hQp hcub
  refine ⟨σ, hσ, ?_⟩
  rw [hp, ← hseed]
  have := act_map φ G.K G.a G.b G.c σ G.data.seed
  rw [← this]
  rfl

/-- Integral version: the solution and the word, with integral identities. -/
theorem rev_field_int (h : G.Ok W) {K : Type} [Field K] [CharZero K] (e : ℕ)
    (x y z : Polynomial K) (hE : Enc G.data.P K e x y z) :
    ∃ σ : List (Fin 3), Reduced σ ∧ ∃ x' y' z' : Polynomial ℤ,
      Polynomial.map (Int.castRingHom K) x' = x ∧ Polynomial.map (Int.castRingHom K) y' = y ∧
      Polynomial.map (Int.castRingHom K) z' = z ∧
      G.α + G.cX * x' = G.data.orb σ 0 ∧ G.β + G.cY * y' = G.data.orb σ 1 ∧
      G.wt0 + G.wte * (e : Polynomial ℤ) + G.wtx * x' + G.wty * y' + G.wtz * z'
        = G.Mz * G.data.orb σ 2 := by
  have hinj : Function.Injective (Int.castRingHom K) := RingHom.injective_int _
  have hminj := Polynomial.map_injective (Int.castRingHom K) hinj
  obtain ⟨σ, hσ, hp⟩ := G.rev_field_orbit h e x y z hE
  have h0 := congrFun hp 0
  have h1 := congrFun hp 1
  have h2 := congrFun hp 2
  simp only [rev_ptK, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  obtain ⟨x', rfl⟩ := rev_int_of_monic (G.rev_cX_monic h) (r := G.data.orb σ 0 - G.α) (u := x)
    (by rw [Polynomial.map_sub]; linear_combination h0)
  obtain ⟨y', rfl⟩ := rev_int_of_monic (G.rev_cY_monic h) (r := G.data.orb σ 1 - G.β) (u := y)
    (by rw [Polynomial.map_sub]; linear_combination h1)
  have hM : (G.M : K) ≠ 0 := Nat.cast_ne_zero.2 (G.rev_M_pos h).ne'
  have hinv : C (G.M : K) * C (1 / (G.M : K)) = 1 := by
    rw [← C_mul, mul_one_div_cancel hM, C_1]
  have hMz : Polynomial.map (Int.castRingHom K) G.Mz = C (G.M : K) := by simp [Mz]
  have he : Polynomial.map (Int.castRingHom K) (e : Polynomial ℤ) = (e : Polynomial K) := by
    simp
  obtain ⟨z', rfl⟩ := rev_int_of_monic (G.rev_wtz_monic h) (u := z)
    (r := G.Mz * G.data.orb σ 2 - G.wt0 - G.wte * (e : Polynomial ℤ)
      - G.wtx * x' - G.wty * y')
    (by
      simp only [Polynomial.map_sub, Polynomial.map_mul, hMz, he]
      linear_combination (C (G.M : K)) * h2 - (Polynomial.map (Int.castRingHom K) G.wt0
        + Polynomial.map (Int.castRingHom K) G.wte * (e : Polynomial K)
        + Polynomial.map (Int.castRingHom K) G.wtx * Polynomial.map (Int.castRingHom K) x'
        + Polynomial.map (Int.castRingHom K) G.wty * Polynomial.map (Int.castRingHom K) y'
        + Polynomial.map (Int.castRingHom K) G.wtz * z) * hinv)
  refine ⟨σ, hσ, x', y', _, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · apply hminj
    simp only [Polynomial.map_add, Polynomial.map_mul]
    exact h0
  · apply hminj
    simp only [Polynomial.map_add, Polynomial.map_mul]
    exact h1
  · apply hminj
    simp only [Polynomial.map_add, Polynomial.map_mul, hMz, he]
    linear_combination (C (G.M : K)) * h2 - (Polynomial.map (Int.castRingHom K) G.wt0
        + Polynomial.map (Int.castRingHom K) G.wte * (e : Polynomial K)
        + Polynomial.map (Int.castRingHom K) G.wtx * Polynomial.map (Int.castRingHom K) x'
        + Polynomial.map (Int.castRingHom K) G.wty * Polynomial.map (Int.castRingHom K) y'
        + Polynomial.map (Int.castRingHom K) G.wtz * Polynomial.map (Int.castRingHom K) z')
        * hinv

/-- The `integral` field of `Data.Good`. -/
theorem good_integral (h : G.Ok W) :
    ∀ (K : Type) [Field K] [CharZero K] (e : ℕ) (x y z : Polynomial K), Enc G.data.P K e x y z →
      ∀ u ∈ ({x, y, z} : Set (Polynomial K)), ∃ h : Polynomial ℤ,
        Polynomial.map (Int.castRingHom K) h = u := by
  intro K _ _ e x y z hE u hu
  obtain ⟨σ, -, x', y', z', hx, hy, hz, -⟩ := G.rev_field_int h e x y z hE
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨x', hx⟩
  · exact ⟨y', hy⟩
  · exact ⟨z', hz⟩

/-- The `orbit` field of `Data.Good`. -/
theorem good_orbit (h : G.Ok W) :
    ∀ (e : ℕ) (x y z : Polynomial ℤ), Enc G.data.P ℤ e x y z →
      ∃ w : List (Fin 3), Reduced w ∧
        G.data.fwdQ e (toQ x) (toQ y) (toQ z) = fun i => toQ (G.data.orb w i) := by
  intro e x y z hE
  obtain ⟨σ, hσ, hp⟩ := G.rev_field_orbit h e _ _ _ (rev_enc_map (K := ℚ) _ e x y z hE)
  refine ⟨σ, hσ, ?_⟩
  rw [← hp]
  funext j
  fin_cases j
  · rfl
  · rfl
  · simp only [Data.fwdQ, rev_ptK, data, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring

/-- The reverse direction of `Cfg.compare` (MainCompare), as a hypothesis. -/
def CmpRev : Prop :=
  ∀ (w : List (Fin 3)) (e : ℕ) (p q : P3),
    MvPolynomial.homogeneousComponent G.k (wmat w 0 2) =
      MvPolynomial.X 0 * MvPolynomial.X 2 * sq p →
    MvPolynomial.homogeneousComponent (G.k + 1) (wmat w 1 2) = MvPolynomial.X 0 * sq q →
    ∀ (X Y : Polynomial ℚ), toQ (G.nu w 0) = toQ G.F ^ G.k * X →
    toQ (G.nu w 1) = toQ G.F ^ (G.k + 1) * Y →
    toQ G.F ∣ toQ (G.nu w 2) - 1 → ∀ i : Fin G.n,
    G.fQ i ^ G.bx i ∣ toQ (G.Qb e w) → (G.τ i).val p q e = 0

/-- `nu` from an explicit divisibility. -/
theorem rev_nu_spec (h : G.Ok W) (w : List (Fin 3)) (j : Fin 3)
    (hd : G.S ∣ G.data.orb w j - ![G.α, G.β, G.γ] j) :
    G.data.orb w j - ![G.α, G.β, G.γ] j = G.S * G.nu w j := by
  have hm := (modByMonic_eq_zero_iff_dvd (G.rev_S_monic h)).2 hd
  have := modByMonic_add_div (G.data.orb w j - ![G.α, G.β, G.γ] j) G.S
  rw [hm, zero_add] at this
  exact this.symm

theorem rev_fZ_pow_dvd_H (h : G.Ok W) (i : Fin G.n) : G.fZ i ^ G.bx i ∣ G.H := by
  have hF : G.fZ i ∣ G.F := by
    rw [h.F_eq]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  unfold bx H
  split_ifs with hs
  · rw [pow_succ]
    refine mul_dvd_mul (pow_dvd_pow_of_dvd hF _) ?_
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hs⟩)
  · exact (pow_dvd_pow_of_dvd hF _).mul_right _

/-- `Ok` and the reverse comparison give the reverse direction of `encode`. -/
theorem encode_mpr_of (h : G.Ok W) (hcmp : G.CmpRev) :
    ∀ e, (∃ x y z : Polynomial ℤ, Enc G.data.P ℤ e x y z) → W e := by
  rintro e ⟨x, y, z, hE⟩
  have hinjQ : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  have hminj := Polynomial.map_injective (Int.castRingHom ℚ) hinjQ
  obtain ⟨σ, -, x', y', z', hx, hy, hz, E0, E1, E2⟩ :=
    G.rev_field_int h e _ _ _ (rev_enc_map (K := ℚ) _ e x y z hE)
  obtain rfl := hminj hx
  obtain rfl := hminj hy
  obtain rfl := hminj hz
  have hS0 : G.S ≠ 0 := (G.rev_S_monic h).ne_zero
  -- the three normalized coordinates
  have n0 : G.nu σ 0 = G.F ^ G.k * x' := by
    have hd : G.data.orb σ 0 - ![G.α, G.β, G.γ] 0 = G.S * (G.F ^ G.k * x') := by
      change G.data.orb σ 0 - G.α = _; rw [← E0, cX]; ring
    have := G.rev_nu_spec h σ 0 ⟨_, hd⟩
    rw [hd] at this
    exact (mul_left_cancel₀ hS0 this).symm
  have n1 : G.nu σ 1 = G.F ^ (G.k + 1) * y' := by
    have hd : G.data.orb σ 1 - ![G.α, G.β, G.γ] 1 = G.S * (G.F ^ (G.k + 1) * y') := by
      change G.data.orb σ 1 - G.β = _; rw [← E1, cY]; ring
    have := G.rev_nu_spec h σ 1 ⟨_, hd⟩
    rw [hd] at this
    exact (mul_left_cancel₀ hS0 this).symm
  have hMpos := G.rev_M_pos h
  have hMz : G.Mz = C (G.cst : ℤ) * C (2 * (G.e2 : ℤ)) := by
    rw [Mz, M, ← C_mul]; push_cast; ring_nf
  have hE2' : G.Mz * (G.data.orb σ 2 - G.γ) = G.S * (G.g0 + G.ge * (e : Polynomial ℤ)
      + G.F ^ G.k * G.gx * x' + G.F ^ (G.k + 1) * G.gy * y' + G.H * z') := by
    rw [mul_sub, ← E2]; unfold wt0 wte wtx wty wtz; ring
  have hd2 : G.S ∣ G.data.orb σ 2 - ![G.α, G.β, G.γ] 2 := by
    change G.S ∣ G.data.orb σ 2 - G.γ
    refine rev_dvd_of_dvd_C_mul (G.rev_S_monic h) (M := (G.M : ℤ)) (by exact_mod_cast hMpos.ne') ?_
    exact ⟨_, hE2'⟩
  have s2 : G.data.orb σ 2 - G.γ = G.S * G.nu σ 2 := G.rev_nu_spec h σ 2 hd2
  have n2 : G.Mz * G.nu σ 2 = G.g0 + G.ge * (e : Polynomial ℤ)
      + G.F ^ G.k * G.gx * x' + G.F ^ (G.k + 1) * G.gy * y' + G.H * z' := by
    apply mul_left_cancel₀ hS0
    rw [← hE2', s2]; ring
  have he : (e : Polynomial ℤ) = C (e : ℤ) := by simp
  -- the carry polynomial
  have hQb : C (G.cst : ℤ) * G.Qb e σ = G.H * z' := by
    unfold Qb
    rw [n0, n1]
    rw [hMz, he] at n2
    unfold g0 ge gx gy at n2
    linear_combination n2
  -- `F ∣ ν2 - 1`
  have hk := G.rev_k_ge
  have hF1 : G.F ∣ G.F ^ (2 * G.k - 1) := dvd_pow_self _ (by omega)
  have hF2 : G.F ∣ G.F ^ (2 * G.k) := dvd_pow_self _ (by omega)
  have hFk : G.F ∣ G.F ^ G.k := dvd_pow_self _ (by omega)
  have hFk1 : G.F ∣ G.F ^ (G.k + 1) := dvd_pow_self _ (by omega)
  have hw1Z : G.F ∣ G.Mz * (G.nu σ 2 - 1) := by
    have : G.Mz * (G.nu σ 2 - 1) =
        C (G.cst : ℤ) * (G.F ^ (2 * G.k - 1) * G.A 0 + G.F ^ (2 * G.k) * G.B 0)
        + G.ge * (e : Polynomial ℤ) + G.F ^ G.k * G.gx * x' + G.F ^ (G.k + 1) * G.gy * y'
        + G.F ^ (2 * G.k) * G.F2 * z' := by
      rw [mul_sub, n2, mul_one, hMz]; unfold g0 g0b H; ring
    rw [this]
    have hge : G.F ∣ G.ge := by
      unfold ge geb
      exact Dvd.dvd.mul_left (dvd_add (hF1.mul_right _) (hF2.mul_right _)) _
    refine dvd_add (dvd_add (dvd_add (dvd_add ?_ (hge.mul_right _)) ?_) ?_) ?_
    · exact Dvd.dvd.mul_left (dvd_add (hF1.mul_right _) (hF2.mul_right _)) _
    · exact (hFk.mul_right _).mul_right _
    · exact (hFk1.mul_right _).mul_right _
    · exact (hF2.mul_right _).mul_right _
  have hw1 : toQ G.F ∣ toQ (G.nu σ 2) - 1 := by
    have := Polynomial.map_dvd (Int.castRingHom ℚ) hw1Z
    rw [Polynomial.map_mul, hMz, Polynomial.map_sub, Polynomial.map_one] at this
    have hu : IsUnit (Polynomial.map (Int.castRingHom ℚ)
        (C (G.cst : ℤ) * C (2 * (G.e2 : ℤ)))) := by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, ← C_mul]
      refine Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 ?_)
      have := h.cst_pos; have := h.e2_pos
      simp only [eq_intCast, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat]
      positivity
    exact (hu.dvd_mul_left).1 this
  -- divisibility of the carry polynomial at every place
  have hHQ : toQ G.H ∣ toQ (G.Qb e σ) := by
    have := congrArg toQ hQb
    simp only [Polynomial.map_mul, Polynomial.map_C] at this
    have hd : toQ G.H ∣ C ((Int.castRingHom ℚ) (G.cst : ℤ)) * toQ (G.Qb e σ) :=
      ⟨_, this⟩
    have hu : IsUnit (C ((Int.castRingHom ℚ) (G.cst : ℤ))) := by
      refine Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 ?_)
      have := h.cst_pos
      simp only [eq_intCast, Int.cast_natCast]
      positivity
    exact (hu.dvd_mul_left).1 hd
  obtain ⟨p, q, hp, hq, hp2, hq2⟩ := refl_forward G.d σ
  refine h.dir1 e p q hp hq (fun i => ?_)
  refine hcmp σ e p q hp2 hq2 (toQ x') (toQ y') ?_ ?_ hw1 i ?_
  · rw [n0]; simp only [toQ, Polynomial.map_mul, Polynomial.map_pow]
  · rw [n1]; simp only [toQ, Polynomial.map_mul, Polynomial.map_pow]
  · refine dvd_trans ?_ hHQ
    have := Polynomial.map_dvd (Int.castRingHom ℚ) (G.rev_fZ_pow_dvd_H h i)
    rwa [Polynomial.map_pow] at this

end

end Cfg

end SurfaceCore
