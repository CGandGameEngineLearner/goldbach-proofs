import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Axis

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore MvPolynomial Matrix

-- Two adjacent homogeneous components on both entries of the last column.
def oBC : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
def oB : Fin 3 →₀ ℕ := Finsupp.single 1 1
theorem X1X2 : (X 1 * X 2 : P3) = monomial oBC 1 := by
  rw [oBC, X, X, monomial_mul_monomial, one_mul]
theorem X1' : (X 1 : P3) = monomial oB 1 := rfl
theorem other_forward (d : ℕ) (w : List (Fin 3)) :
    ∃ p q : P3, p.IsHomogeneous d ∧ q.IsHomogeneous (d + 1) ∧
      homogeneousComponent (2 * d + 2) (wmat w 1 2) = X 1 * X 2 * SurfaceCore.sq p ∧
      homogeneousComponent (2 * d + 3) (wmat w 0 2) = X 1 * SurfaceCore.sq q := by
  obtain ⟨p, hp, ep⟩ := split_parity (homogeneousComponent (2 * d + 2) (wmat w 1 2)) oBC d
    (by
      have : 2 * d + oBC.degree = 2 * d + 2 := by simp [oBC, deg3]
      rw [this]; exact homogeneousComponent_isHomogeneous _ _)
    (by
      intro s hs i
      rw [support_homogeneousComponent, Finset.mem_filter] at hs
      have hpar := parity23 w s (MvPolynomial.mem_support_iff.mp hs.1)
      have hd := hs.2
      rw [deg3] at hd
      fin_cases i <;> simp [oBC] <;> omega)
  obtain ⟨q, hq, eq⟩ := split_parity (homogeneousComponent (2 * d + 3) (wmat w 0 2)) oB (d + 1)
    (by
      have : 2 * (d + 1) + oB.degree = 2 * d + 3 := by simp [oB, deg3]; ring
      rw [this]; exact homogeneousComponent_isHomogeneous _ _)
    (by
      intro s hs i
      rw [support_homogeneousComponent, Finset.mem_filter] at hs
      have hpar := parity13 w s (MvPolynomial.mem_support_iff.mp hs.1)
      have hd := hs.2
      rw [deg3] at hd
      fin_cases i <;> simp [oB] <;> omega)
  exact ⟨p, q, hp, hq, by rw [ep, X1X2], by rw [eq, X1']⟩

lemma hc_diff {p : P3} {k : ℕ} (hp : p.IsHomogeneous k) :
    homogeneousComponent (k+1) p = 0 := by
  ext s
  simp only [coeff_homogeneousComponent, map_zero]
  split
  · by_contra h
    have := deg_of_mem hp (MvPolynomial.mem_support_iff.mpr h)
    omega
  · rfl

set_option maxHeartbeats 1300000 in
theorem realize (d : ℕ) (p p' q q' : P3) (hp : p.IsHomogeneous d) (hp' : p'.IsHomogeneous d)
    (hq : q.IsHomogeneous (d + 1)) (hq' : q'.IsHomogeneous (d + 1))
    (hpL : ∀ s, (2 : ℤ) ^ (2 * (2 * d + 2) + 1) ∣ p.coeff s)
    (hp'L : ∀ s, (2 : ℤ) ^ (2 * (2 * d + 2) + 1) ∣ p'.coeff s)
    (hqL : ∀ s, (2 : ℤ) ^ (2 * (2 * d + 2) + 1) ∣ q.coeff s)
    (hq'L : ∀ s, (2 : ℤ) ^ (2 * (2 * d + 2) + 1) ∣ q'.coeff s)
    (hq0 : q.coeff (Finsupp.single 0 (d + 1)) = 0)
    (hq'0 : q'.coeff (Finsupp.single 1 (d + 1)) = 0) :
    ∃ w : List (Fin 3), mlow (2 * d + 2) (wmat w - 1) ∧
      homogeneousComponent (2 * d + 2) (wmat w 0 2) = X 0 * X 2 * SurfaceCore.sq p ∧
      homogeneousComponent (2 * d + 2) (wmat w 1 2) = X 1 * X 2 * SurfaceCore.sq p' ∧
      homogeneousComponent (2 * d + 3) (wmat w 1 2) = X 0 * SurfaceCore.sq q ∧
      homogeneousComponent (2 * d + 3) (wmat w 0 2) = X 1 * SurfaceCore.sq q' := by
  set k := 2 * d + 2 with hkdef
  have hk : 2 ≤ k := by omega
  have h2k : (2 : ℤ) ^ (2 * k + 1) = 2 ^ k * 2 ^ (k + 1) := by rw [← pow_add]; congr 1; omega
  -- level k : entry 13
  set T13 := X 0 * X 2 * SurfaceCore.sq p with hT13
  have hT13m : T13 = monomial o13 1 * SurfaceCore.sq p := by rw [hT13, X0X2]
  have hT13h : T13.IsHomogeneous k := by
    refine homog_of_support (fun s hs => ?_)
    rw [hT13m] at hs
    obtain ⟨t, ht, rfl⟩ := msq_support hs
    have hdt := deg_of_mem hp ht
    rw [deg3] at hdt
    rw [deg3]; simp [o13]; omega
  obtain ⟨wa, Va, hLa, haxa, hVad, hVah⟩ := buildAB hk 1 (-1) (by norm_num) T13 (by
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
  -- level k : entry 23
  set T23 := X 1 * X 2 * SurfaceCore.sq p' with hT23
  have hT23m : T23 = monomial oBC 1 * SurfaceCore.sq p' := by rw [hT23, X1X2]
  have hT23h : T23.IsHomogeneous k := by
    refine homog_of_support (fun s hs => ?_)
    rw [hT23m] at hs
    obtain ⟨t, ht, rfl⟩ := msq_support hs
    have hdt := deg_of_mem hp' ht
    rw [deg3] at hdt
    rw [deg3]; simp [oBC]; omega
  obtain ⟨wb, Vb, hLb, haxb, hVbd, hVbh⟩ := buildAB hk 0 1 (by norm_num) T23 (by
      intro s hs
      rw [hT23m] at hs
      obtain ⟨t, ht, rfl⟩ := msq_support hs
      have hdt := deg_of_mem hp' ht
      rw [deg3] at hdt
      refine ⟨?_, ?_, ?_⟩
      · rw [deg3]; simp [oBC]; omega
      · simp [Mixed, oBC]
      · simp [labIs, oBC]; omega)
    (2 ^ (k + 1)) (by
      intro s; rw [← h2k, hT23m]; exact msq_coeff_dvd hp'L s)
  let w1 := wa ++ wb
  let V1 := Va + Vb
  let U := (((-1 : ℤ) : P3) * T13) • Jm 1 + (((1 : ℤ) : P3) * T23) • Jm 0
  have hL1 : Lead2 k (wmat w1) U V1 := by unfold w1; rw [wmat_append]; exact lead2_mul hk hLa hLb
  have hU23 : U 1 2 = T23 := by simp [U,Jm]
  have hU13 : U 0 2 = T13 := by simp [U,Jm]
  have hV1d (i j : Fin 3) (s) : (2:ℤ)^(k+1) ∣ (V1 i j).coeff s := by
    rw [show V1 i j = Va i j + Vb i j by rfl]
    simp
    exact dvd_add (hVad i j s) (hVbd i j s)
  have hV1h (i j : Fin 3) : (V1 i j).IsHomogeneous (k+1) := (hVah i j).add (hVbh i j)
  have hax1 : axisA (wmat w1) ∧ axisB (wmat w1) :=
    ⟨axisA_append haxa.1 haxb.1,axisB_append haxa.2 haxb.2⟩
  -- level k + 1 : entry 23
  have hW1k1 : homogeneousComponent (k + 1) (wmat w1 1 2) = V1 1 2 := by
    rw [lead2_hc_k1 hL1]
    rw [hU23, homogeneousComponent_eq_self (hV1h 1 2)]
    rw [show homogeneousComponent (k + 1) T23 = 0 from hc_diff hT23h]
    simp
  set T' := X 0 * SurfaceCore.sq q - V1 1 2 with hT'
  have hXq : (X 0 * SurfaceCore.sq q : P3) = monomial o23 1 * SurfaceCore.sq q := by rw [X0']
  have hsingle : Finsupp.single 0 (k + 1) = o23 + 2 • Finsupp.single 0 (d + 1) := by
    rw [o23, Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]; congr 1; omega
  have hT'0 : T'.coeff (Finsupp.single 0 (k + 1)) = 0 := by
    rw [hT', coeff_sub, hXq, hsingle, msq_coeff, hq0, ← hsingle, ← hW1k1,
      coeff_homogeneousComponent, if_pos (by simp), axisA_coeff hax1.1]
    simp
  obtain ⟨w2, V2, hL2, -, -, -⟩ := build (k := k + 1) (by omega) 0 1 (by norm_num) T' (by
      intro s hs
      have hs' : s ∈ (X 0 * SurfaceCore.sq q).support ∨ s ∈ (V1 1 2).support := by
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
  -- level k + 1 : entry 13
  have hW1k2 : homogeneousComponent (k + 1) (wmat w1 0 2) = V1 0 2 := by
    rw [lead2_hc_k1 hL1]
    rw [hU13, homogeneousComponent_eq_self (hV1h 0 2)]
    rw [show homogeneousComponent (k + 1) T13 = 0 from hc_diff hT13h]
    simp
  set R' := X 1 * SurfaceCore.sq q' - V1 0 2 with hR'
  have hXq' : (X 1 * SurfaceCore.sq q' : P3) = monomial oB 1 * SurfaceCore.sq q' := by rw [X1']
  have hsingle' : Finsupp.single 1 (k + 1) = oB + 2 • Finsupp.single 1 (d + 1) := by
    rw [oB, Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]; congr 1; omega
  have hR'0 : R'.coeff (Finsupp.single 1 (k + 1)) = 0 := by
    rw [hR', coeff_sub, hXq', hsingle', msq_coeff, hq'0, ← hsingle', ← hW1k2,
      coeff_homogeneousComponent, if_pos (by simp), axisB_coeff hax1.2]
    simp
  obtain ⟨w3, V3, hL3, -, -, -⟩ := build (k := k + 1) (by omega) 1 (-1) (by norm_num) R' (by
      intro s hs
      have hs' : s ∈ (X 1 * SurfaceCore.sq q').support ∨ s ∈ (V1 0 2).support := by
        by_contra hc
        push_neg at hc
        apply MvPolynomial.mem_support_iff.mp hs
        rw [hR', coeff_sub, MvPolynomial.notMem_support_iff.mp hc.1,
          MvPolynomial.notMem_support_iff.mp hc.2, sub_zero]
      have hne : s ≠ Finsupp.single 1 (k + 1) := by
        intro h; rw [h] at hs; exact (MvPolynomial.mem_support_iff.mp hs) hR'0
      have hpar : s.degree = k + 1 ∧ s 1 % 2 = 1 ∧ s 0 % 2 = 0 ∧ s 2 % 2 = 0 := by
        rcases hs' with h | h
        · rw [hXq'] at h
          obtain ⟨t, ht, rfl⟩ := msq_support h
          have hdt := deg_of_mem hq' ht
          rw [deg3] at hdt
          rw [deg3]; simp [oB]; omega
        · rw [← hW1k2, support_homogeneousComponent, Finset.mem_filter] at h
          have hp13 := parity13 w1 s (MvPolynomial.mem_support_iff.mp h.1)
          have hd := h.2
          rw [deg3] at hd
          refine ⟨by rw [deg3]; exact hd, ?_⟩
          omega
      have h12 : 0 < s 0 + s 2 := by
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
      rw [mul_one, hR', coeff_sub]
      refine dvd_sub ?_ (hV1d 0 2 s)
      rw [hXq']
      refine msq_coeff_dvd (fun t => ?_) s
      exact dvd_trans (pow_dvd_pow 2 (by omega)) (hq'L t))
  have hL3' : Lead2 k (wmat w3) 0 ((((-1 : ℤ) : P3) * R') • Jm 1) := by
    have := lead_of_lead2 hL3
    exact lead2_of_lead_succ (by simpa using this)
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
  have hR'h : R'.IsHomogeneous (k + 1) := by
    rw [hR', homog_mem]
    refine Submodule.sub_mem _ ?_ (homog_mem.mp (hV1h 0 2))
    rw [← homog_mem]
    refine homog_of_support (fun s hs => ?_)
    rw [hXq'] at hs
    obtain ⟨t, ht, rfl⟩ := msq_support hs
    have hdt := deg_of_mem hq' ht
    rw [deg3] at hdt
    rw [deg3]; simp [oB]; omega
  have hW := lead2_mul hk (lead2_mul hk hL2' hL3') hL1
  refine ⟨(w2 ++ w3) ++ w1, ?_⟩
  rw [wmat_append, wmat_append]
  refine ⟨hW.sub_one, ?_, ?_, ?_, ?_⟩
  · rw [lead2_hc_k (by omega) hW, zero_add, zero_add,hU13, homogeneousComponent_eq_self hT13h]
  · rw [lead2_hc_k (by omega) hW, zero_add, zero_add,hU23, homogeneousComponent_eq_self hT23h]
  · rw [show 2*d+3=k+1 by omega, lead2_hc_k1 hW,zero_add,zero_add,hU23,hc_diff hT23h]
    simp [Jm,homogeneousComponent_eq_self hT'h,homogeneousComponent_eq_self (hV1h 1 2)]
    rw [hT',sub_add_cancel]
  · rw [show 2*d+3=k+1 by omega, lead2_hc_k1 hW,zero_add,zero_add,hU13,hc_diff hT13h]
    simp [Jm,homogeneousComponent_eq_self hR'h,homogeneousComponent_eq_self (hV1h 0 2)]
    rw [hR',sub_add_cancel]

end
end SFP
