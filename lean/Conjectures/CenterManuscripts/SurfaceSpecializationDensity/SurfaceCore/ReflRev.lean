import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflMain

/-!
Lemma reflection24, converse direction (`refl_reverse`).
-/

namespace SurfaceCore

open MvPolynomial Matrix

noncomputable section

theorem mono_eq (s : Fin 3 →₀ ℕ) : mono ⇑s = monomial s (1 : ℤ) := by
  rw [mono, monomial_eq, Finsupp.prod_fintype _ _ (fun i => by simp), fin3_prod]
  simp

theorem msq_support {o : Fin 3 →₀ ℕ} {p : P3} {s : Fin 3 →₀ ℕ}
    (hs : s ∈ (monomial o 1 * sq p).support) : ∃ t ∈ p.support, s = o + 2 • t := by
  rw [msq_expand] at hs
  obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
  exact ⟨t, ht, Finset.mem_singleton.mp (support_monomial_subset hst)⟩

theorem msq_coeff_dvd {o : Fin 3 →₀ ℕ} {p : P3} {m : ℤ} (h : ∀ t, m ∣ p.coeff t)
    (s : Fin 3 →₀ ℕ) : m ∣ (monomial o 1 * sq p).coeff s := by
  rw [msq_expand, coeff_sum]
  refine Finset.dvd_sum (fun t _ => ?_)
  rw [coeff_monomial]
  split_ifs
  · exact h t
  · exact dvd_zero m

theorem two_smul_inj {t t' : Fin 3 →₀ ℕ} (h : 2 • t' = 2 • t) : t' = t := by
  refine Finsupp.ext (fun i => ?_)
  have := congrArg (fun f : Fin 3 →₀ ℕ => f i) h
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  omega

theorem msq_coeff (o : Fin 3 →₀ ℕ) (p : P3) (t : Fin 3 →₀ ℕ) :
    (monomial o 1 * sq p).coeff (o + 2 • t) = p.coeff t := by
  rw [msq_expand, coeff_sum]
  by_cases ht : t ∈ p.support
  · rw [Finset.sum_eq_single t]
    · rw [coeff_monomial, if_pos rfl]
    · intro t' _ hne
      rw [coeff_monomial, if_neg]
      intro h
      exact hne (two_smul_inj (add_left_cancel h))
    · intro h; exact absurd ht h
  · rw [MvPolynomial.notMem_support_iff.mp ht]
    refine Finset.sum_eq_zero (fun t' ht' => ?_)
    rw [coeff_monomial, if_neg]
    intro h
    have := two_smul_inj (add_left_cancel h)
    subst this
    exact ht ht'

theorem homog_mem {p : P3} {n : ℕ} : p.IsHomogeneous n ↔ p ∈ homogeneousSubmodule (Fin 3) ℤ n :=
  (mem_homogeneousSubmodule n p).symm

theorem homog_of_support {φ : P3} {n : ℕ} (h : ∀ s ∈ φ.support, s.degree = n) :
    φ.IsHomogeneous n := by
  intro s hs
  have := h s (MvPolynomial.mem_support_iff.mpr hs)
  rw [Finsupp.degree_eq_weight_one] at this
  exact this

/-- Realize a homogeneous target, monomial by monomial, on one rotation. -/
theorem build {k : ℕ} (hk : 2 ≤ k) (i : Fin 3) (σ : ℤ) (hσ : σ * σ = 1) (T : P3)
    (hT : ∀ s ∈ T.support, s.degree = k ∧ Mixed ⇑s ∧ labIs ⇑s i) (D : ℤ)
    (hD : ∀ s, (2 ^ k * D : ℤ) ∣ T.coeff s) :
    ∃ (w : List (Fin 3)) (V : M3), Lead2 k (wmat w) (((σ : P3) * T) • Jm i) V ∧
      axisA (wmat w) ∧ (∀ a b s, D ∣ (V a b).coeff s) ∧
      (∀ a b, (V a b).IsHomogeneous (k + 1)) := by
  have hw : ∀ s, s ∈ T.support → ∃ (w : List (Fin 3)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      Lead k (wmat w) (((ε : P3) * 2 ^ k * mono ⇑s) • Jm i) ∧ axisA (wmat w) := by
    intro s hs
    refine mono_word k ⇑s ?_ (hT s hs).2.1 i (hT s hs).2.2
    rw [edeg, ← deg3]; exact (hT s hs).1
  choose! wf εf hεf hLf haxf using hw
  set n : (Fin 3 →₀ ℕ) → ℤ := fun s => εf s * σ * (T.coeff s / 2 ^ k) with hn
  set Uf : (Fin 3 →₀ ℕ) → M3 := fun s => n s • (((εf s : P3) * 2 ^ k * mono ⇑s) • Jm i)
  set Vf : (Fin 3 →₀ ℕ) → M3 := fun s =>
    n s • hcM (k + 1) (wmat (wf s) - 1 - ((εf s : P3) * 2 ^ k * mono ⇑s) • Jm i)
  obtain ⟨L, hLdef⟩ : ∃ L, L = T.support.toList := ⟨_, rfl⟩
  have hL := lead2_flatten hk L (fun s => zword (wf s) (n s)) Uf Vf (by
    intro s hs
    rw [hLdef, Finset.mem_toList] at hs
    exact lead2_zword hk (lead2_of_lead (hLf s hs)) (n s))
  refine ⟨(L.map (fun s => zword (wf s) (n s))).flatten, (L.map Vf).sum, ?_, ?_, ?_, ?_⟩
  · convert hL using 1
    rw [hLdef, Finset.sum_map_toList]
    have e : ∀ s ∈ T.support, Uf s = ((σ : P3) * monomial s (T.coeff s)) • Jm i := by
      intro s hs
      simp only [Uf]
      rw [← Int.cast_smul_eq_zsmul P3, smul_smul]
      refine congrArg (· • Jm i) ?_
      obtain ⟨m, hm⟩ := hD s
      have hdiv : T.coeff s / 2 ^ k = 2 ^ k * D * m / 2 ^ k := by rw [hm]
      have hq : T.coeff s / 2 ^ k * 2 ^ k = T.coeff s := by
        rw [hm, mul_assoc, Int.mul_ediv_cancel_left _ (by positivity)]; ring
      have he : εf s * εf s = 1 := by rcases hεf s hs with h | h <;> rw [h] <;> norm_num
      rw [mono_eq, hn]
      have : ((εf s * σ * (T.coeff s / 2 ^ k) : ℤ) : P3) * ((εf s : P3) * 2 ^ k) =
          ((σ * (T.coeff s / 2 ^ k * 2 ^ k) * (εf s * εf s) : ℤ) : P3) := by push_cast; ring
      rw [← mul_assoc, this, hq, he, mul_one]
      rw [show (monomial s (T.coeff s) : P3) = ((T.coeff s : ℤ) : P3) * monomial s 1 by
        rw [← map_intCast (C : ℤ →+* P3), C_mul_monomial, mul_one]; simp]
      push_cast; ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_smul, ← Finset.mul_sum, ← T.as_sum]
  · exact axisA_flatten L _ (fun s hs => axisA_zword (haxf s (Finset.mem_toList.mp (hLdef ▸ hs))) _)
  · intro a b s
    rw [hLdef, Finset.sum_map_toList, Matrix.sum_apply, coeff_sum]
    refine Finset.dvd_sum (fun t ht => ?_)
    simp only [Vf, Matrix.smul_apply, smul_eq_mul, coeff_smul, smul_eq_mul]
    refine Dvd.dvd.mul_right ?_ _
    obtain ⟨m, hm⟩ := hD t
    refine Dvd.dvd.mul_left ?_ _
    rw [hm, mul_assoc, Int.mul_ediv_cancel_left _ (by positivity)]
    exact Dvd.intro m rfl
  · intro a b
    rw [hLdef, Finset.sum_map_toList, Matrix.sum_apply, homog_mem]
    refine Submodule.sum_mem _ (fun t _ => ?_)
    simp only [Vf, Matrix.smul_apply]
    exact Submodule.smul_mem _ _ (homog_mem.mp (homogeneousComponent_isHomogeneous _ _))

theorem lead_of_lead2 {n : ℕ} {W U V : M3} (h : Lead2 n W U V) : Lead n W U := by
  refine ⟨h.1, ?_⟩
  have := mlow_add (mlow_mono (by omega) h.2.2) h.2.1
  have e : W - 1 - U - V + V = W - 1 - U := by abel
  rwa [e] at this

theorem coeff_evA_single (p : P3) (n : ℕ) :
    (evA p).coeff (Finsupp.single 0 n) = p.coeff (Finsupp.single 0 n) := by
  induction p using MvPolynomial.induction_on' with
  | monomial t a =>
    rw [evA, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial,
      Finsupp.prod_fintype _ _ (fun i => by simp), fin3_prod]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, algebraMap_int_eq, eq_intCast]
    by_cases h12 : t 1 = 0 ∧ t 2 = 0
    · have ht : t = Finsupp.single 0 (t 0) := by
        refine Finsupp.ext (fun i => ?_)
        fin_cases i <;> simp [h12.1, h12.2]
      have e : ((a : P3) * X 0 ^ t 0) = monomial t a := by
        rw [X_pow_eq_monomial, show (a : P3) = C a from (map_intCast (C : ℤ →+* P3) a).symm, C_mul_monomial,
          mul_one, ← ht]
      simp only [h12.1, h12.2, pow_zero, mul_one]
      rw [e]
    · have hz : (0 : P3) ^ t 1 * 0 ^ t 2 = 0 := by
        rcases not_and_or.mp h12 with h | h
        · rw [zero_pow h, zero_mul]
        · rw [zero_pow h, mul_zero]
      rw [mul_assoc (X 0 ^ t 0 : P3), hz, mul_zero, mul_zero, coeff_monomial, if_neg]
      · simp
      · intro h
        apply h12
        rw [h]; simp
  | add p q hp hq => simp [map_add, hp, hq]

theorem axisA_coeff {W : M3} (h : axisA W) (n : ℕ) : (W 1 2).coeff (Finsupp.single 0 n) = 0 := by
  have := congrArg (fun M : M3 => (M 1 2).coeff (Finsupp.single 0 n)) h
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
  rw [coeff_evA_single] at this
  rw [this]
  simp

/-- Lemma reflection24, converse direction. -/
theorem refl_reverse (d : ℕ) (p q : P3) (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous (d + 1))
    (hpL : ∀ s, (2 : ℤ) ^ (2 * (2 * d + 2) + 1) ∣ p.coeff s)
    (hqL : ∀ s, (2 : ℤ) ^ (2 * (2 * d + 2) + 1) ∣ q.coeff s)
    (hq0 : q.coeff (Finsupp.single 0 (d + 1)) = 0) :
    ∃ w : List (Fin 3), mlow (2 * d + 2) (wmat w - 1) ∧
      homogeneousComponent (2 * d + 2) (wmat w 0 2) = X 0 * X 2 * sq p ∧
      homogeneousComponent (2 * d + 2) (wmat w 1 2) = 0 ∧
      homogeneousComponent (2 * d + 3) (wmat w 1 2) = X 0 * sq q := by
  set k := 2 * d + 2 with hkdef
  have hk : 2 ≤ k := by omega
  have h2k : (2 : ℤ) ^ (2 * k + 1) = 2 ^ k * 2 ^ (k + 1) := by rw [← pow_add]; congr 1; omega
  -- level k : entry 13
  set T13 := X 0 * X 2 * sq p with hT13
  have hT13m : T13 = monomial o13 1 * sq p := by rw [hT13, X0X2]
  have hT13h : T13.IsHomogeneous k := by
    refine homog_of_support (fun s hs => ?_)
    rw [hT13m] at hs
    obtain ⟨t, ht, rfl⟩ := msq_support hs
    have hdt := deg_of_mem hp ht
    rw [deg3] at hdt
    rw [deg3]; simp [o13]; omega
  obtain ⟨w1, V1, hL1, hax1, hV1d, hV1h⟩ := build hk 1 (-1) (by norm_num) T13 (by
      intro s hs
      rw [hT13m] at hs
      obtain ⟨t, ht, rfl⟩ := msq_support hs
      have hdt := deg_of_mem hp ht
      rw [deg3] at hdt
      refine ⟨?_, ?_, ?_⟩
      · rw [deg3]; simp [o13]; omega
      · simp [Mixed, o13]
      · simp [labIs, o13]; omega)
    (2 ^ (k + 1)) (by
      intro s; rw [← h2k, hT13m]; exact msq_coeff_dvd hpL s)
  -- level k + 1 : entry 23
  have hW1k1 : homogeneousComponent (k + 1) (wmat w1 1 2) = V1 1 2 := by
    rw [lead2_hc_k1 hL1]
    simp [Jm, homogeneousComponent_eq_self (hV1h 1 2)]
  set T' := X 0 * sq q - V1 1 2 with hT'
  have hXq : (X 0 * sq q : P3) = monomial o23 1 * sq q := by rw [X0']
  have hsingle : Finsupp.single 0 (k + 1) = o23 + 2 • Finsupp.single 0 (d + 1) := by
    rw [o23, Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]; congr 1; omega
  have hT'0 : T'.coeff (Finsupp.single 0 (k + 1)) = 0 := by
    rw [hT', coeff_sub, hXq, hsingle, msq_coeff, hq0, ← hsingle, ← hW1k1,
      coeff_homogeneousComponent, if_pos (by simp), axisA_coeff hax1]
    simp
  obtain ⟨w2, V2, hL2, -, -, -⟩ := build (k := k + 1) (by omega) 0 1 (by norm_num) T' (by
      intro s hs
      have hs' : s ∈ (X 0 * sq q).support ∨ s ∈ (V1 1 2).support := by
        by_contra hc
        push_neg at hc
        apply MvPolynomial.mem_support_iff.mp hs
        rw [hT', coeff_sub, MvPolynomial.notMem_support_iff.mp hc.1,
          MvPolynomial.notMem_support_iff.mp hc.2, sub_zero]
      have hne : s ≠ Finsupp.single 0 (k + 1) := by
        intro h; rw [h] at hs; exact (MvPolynomial.mem_support_iff.mp hs) hT'0
      have hpar : s.degree = k + 1 ∧ s 0 % 2 = 1 ∧ s 1 % 2 = 0 ∧ s 2 % 2 = 0 := by
        rcases hs' with h | h
        · rw [hXq] at h
          obtain ⟨t, ht, rfl⟩ := msq_support h
          have hdt := deg_of_mem hq ht
          rw [deg3] at hdt
          rw [deg3]; simp [o23]; omega
        · rw [← hW1k1, support_homogeneousComponent, Finset.mem_filter] at h
          have hp23 := parity23 w1 s (MvPolynomial.mem_support_iff.mp h.1)
          have hd := h.2
          rw [deg3] at hd
          refine ⟨by rw [deg3]; exact hd, ?_⟩
          omega
      have h12 : 0 < s 1 + s 2 := by
        by_contra h0
        apply hne
        refine Finsupp.ext (fun i => ?_)
        have hd := hpar.1
        rw [deg3] at hd
        fin_cases i <;> simp <;> omega
      have hd := hpar.1
      rw [deg3] at hd
      refine ⟨hpar.1, ?_, ?_⟩
      · simp only [Mixed]; omega
      · simp [labIs]; omega)
    1 (by
      intro s
      rw [mul_one, hT', coeff_sub]
      refine dvd_sub ?_ (hV1d 1 2 s)
      rw [hXq]
      refine msq_coeff_dvd (fun t => ?_) s
      exact dvd_trans (pow_dvd_pow 2 (by omega)) (hqL t))
  have hL2' : Lead2 k (wmat w2) 0 ((((1 : ℤ) : P3) * T') • Jm 0) := by
    have := lead_of_lead2 hL2
    exact lead2_of_lead_succ (by simpa using this)
  have hW := lead2_mul hk hL2' hL1
  refine ⟨w2 ++ w1, ?_, ?_, ?_, ?_⟩
  · rw [wmat_append]; exact hW.sub_one
  · rw [wmat_append, lead2_hc_k (by omega) hW]
    simp [Jm, homogeneousComponent_eq_self hT13h]
  · rw [wmat_append, lead2_hc_k (by omega) hW]
    simp [Jm]
  · rw [show 2 * d + 3 = k + 1 by omega, wmat_append, lead2_hc_k1 hW]
    have hT'h : T'.IsHomogeneous (k + 1) := by
      rw [hT', homog_mem]
      refine Submodule.sub_mem _ ?_ (homog_mem.mp (hV1h 1 2))
      rw [← homog_mem]
      refine homog_of_support (fun s hs => ?_)
      rw [hXq] at hs
      obtain ⟨t, ht, rfl⟩ := msq_support hs
      have hdt := deg_of_mem hq ht
      rw [deg3] at hdt
      rw [deg3]; simp [o23]; omega
    have hsum : (T' + V1 1 2).IsHomogeneous (k + 1) := hT'h.add (hV1h 1 2)
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, Jm, smul_eq_mul]
    simp
    rw [homogeneousComponent_eq_self hT'h, homogeneousComponent_eq_self (hV1h 1 2), hT']
    ring

end

end SurfaceCore
