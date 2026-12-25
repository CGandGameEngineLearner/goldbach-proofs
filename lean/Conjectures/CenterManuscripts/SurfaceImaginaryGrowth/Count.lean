import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Help

/-! The structure facts CountData for the polynomial map (phiS C' rr) (pdOf X).P, for every
e with W e, every b >= 2 and every imaginary quadratic order: (O1)-(O4) assembled through
countData_of. -/

namespace SurfaceImaginaryGrowth

open Polynomial SurfaceCore SurfaceDigitLength SIO Filter

lemma famT_inl {ω : ℂ} (a c : ℤ) (hq : ω ^ 2 + a * ω + c = 0) (Tp xp yp zp : ℤ[X]) {t : ℂ}
    (ht : InL ω t) (i : Fin 4) : InL ω ((famT Tp xp yp zp i).eval t) := by
  fin_cases i
  · simpa [famT] using ht
  · exact InL.eval_int a c hq _ ht
  · exact InL.eval_int a c hq _ ht
  · exact InL.eval_int a c hq _ ht

set_option maxHeartbeats 4000000 in
theorem count_main {W : ℕ → Prop} {D : Data} (hD : D.Good W) (X : Aux D) (L : LiftHyp D)
    (hc : Compat D X L) {C r C2 : ℕ} {R0 : ℝ}
    (hlift : ∀ (q : Qd) (e : ℕ) (w : List (Fin 3)) (t : ℂ), IsO q t →
      (C : ℝ) * (1 + (e : ℝ) + (w.length : ℝ)) ^ r < ‖t‖ →
      ODvd q (ev L.FX t) (ev (L.ν w 0) t) → ODvd q (ev L.FY t) (ev (L.ν w 1) t) →
      ODvd q (ev L.H t) (ev (L.Q e w) t) → D.Exact e w)
    (hBC : ∀ T : ℂ, R0 ≤ ‖T‖ → BigC D X C2 T)
    (C' rr : ℕ) (hC1 : 1 ≤ C') (hrr : 1 ≤ rr) (hR0C : R0 ≤ C')
    (e : ℕ) (he : W e) :
    ∃ j : ℕ, 0 < j ∧ ∀ b : ℕ, 2 ≤ b → ∀ ω : ℂ, ω.im ≠ 0 → IsIntegral ℤ ω →
      (∃ a c : ℤ, ω^2+a*ω+c=0) → CountData ω {v : Fin 4 → ℂ |
        MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(e:ℂ),(b:ℂ),v 0])
          ![v 1,v 2,v 3] (MvPolynomial.map (phiS C' rr) (pdOf X).P) = 0} j := by
  classical
  have hfam : ∀ w : {w : List (Fin 3) // Reduced w ∧ D.Exact e w}, ∃ xp yp zp : ℤ[X],
      (∀ T : ℂ, ev D.α T + ev D.cX T * ev xp T = ev (D.orb w.1 0) T ∧
        ev D.β T + ev D.cY T * ev yp T = ev (D.orb w.1 1) T ∧
        wnumC X T e (ev xp T) (ev yp T) (ev zp T) = (X.M : ℂ) * ev (D.orb w.1 2) T ∧
        evPC (pdOf X).P T e (ev xp T) (ev yp T) (ev zp T) = 0) ∧
      2 ≤ zp.natDegree ∧ 0 < zp.leadingCoeff ∧ w.1.length ≤ X.C3 + zp.natDegree ∧
      xp.natDegree ≤ zp.natDegree ∧ yp.natDegree ≤ zp.natDegree :=
    fun w => exact_fam hD X w.2.1 w.2.2
  choose xp yp zp hprop using hfam
  have hm : ∃ n, ∃ w : {w : List (Fin 3) // Reduced w ∧ D.Exact e w}, (zp w).natDegree = n := by
    obtain ⟨w, hred, -, x, y, z, hex⟩ := hD.long_words e he 0
    exact ⟨_, ⟨w, hred, x, y, z, hex⟩, rfl⟩
  set m0 := Nat.find hm with hm0
  obtain ⟨w0, hw0⟩ := Nat.find_spec hm
  have hmin : ∀ w, m0 ≤ (zp w).natDegree := fun w => Nat.find_min' hm ⟨w, rfl⟩
  have hm2 : 2 ≤ m0 := le_trans (hprop w0).2.1 (le_of_eq hw0)
  set j := m0 * (2 * rr) with hjdef
  have hj : 0 < j := Nat.mul_pos (by omega) (by omega)
  have hmj : m0 ≤ j := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨j, hj, fun b hb ω hω _ ⟨a, c, hq⟩ => ?_⟩
  let q : Qd := ⟨ω, a, c, hω, hq⟩
  set Tp := Tpoly C' rr e b with hTp
  have hTpd : Tp.natDegree = 2 * rr := Tpoly_deg C' rr e b hC1
  set N0 := C2 + X.C3 + j with hN0
  set fam : {w : List (Fin 3) // Reduced w ∧ D.Exact e w} → Fin 4 → ℂ[X] :=
    fun w => famT Tp (xp w) (yp w) (zp w) with hfamd
  have hSfin : {w : {w : List (Fin 3) // Reduced w ∧ D.Exact e w} | w.1.length ≤ N0}.Finite :=
    (List.finite_length_le (Fin 3) N0).preimage Subtype.val_injective.injOn
  set F : Finset (Fin 4 → ℂ[X]) := hSfin.toFinset.image fam with hF
  set Zs := {v : Fin 4 → ℂ | MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
    ![(e:ℂ),(b:ℂ),v 0]) ![v 1,v 2,v 3] (MvPolynomial.map (phiS C' rr) (pdOf X).P) = 0} with hZsd
  have hZs : ∀ v : Fin 4 → ℂ,
      v ∈ Zs ↔ evPC (pdOf X).P (Tc C' rr e b (v 0)) e (v 1) (v 2) (v 3) = 0 := by
    intro v
    show _ = 0 ↔ _
    rw [Z_eq]
  have hfe : ∀ w t (i : Fin 3), (fam w i.succ).eval t = ev (![xp w, yp w, zp w] i) (Tc C' rr e b t) := by
    intro w t i
    simp only [hfamd]
    rw [famT_eval, Tpoly_eval, ev_eq_map]
  have hf0 : ∀ w t, (fam w 0).eval t = t := by intro w t; simp [hfamd, famT]
  -- exponents and constants
  set α0 : ℝ := 2 / ((j : ℝ) + 1) with hα0
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hα0j : α0 < 2 / (j : ℝ) := by
    rw [hα0]; exact div_lt_div_of_pos_left (by norm_num) hjR (by linarith)
  set β : ℝ := (2 / (j : ℝ) - α0) / 2 with hβd
  have hβ : 0 < β := by rw [hβd]; linarith
  have hα0p : 0 ≤ α0 := by rw [hα0]; positivity
  set K1 : ℝ := (C : ℝ) * (1 + (e : ℝ) + (N0 : ℝ)) ^ r with hK1
  have hK1p : 0 ≤ K1 := by positivity
  set Cη : ℝ := 16 * (1 + K1) ^ 2 + 16 with hCη
  obtain ⟨c4, C5, hc4, hfib⟩ := fibreT hD X L hc hlift
  obtain ⟨Cβ, hCβ, hCβb⟩ := fib_pow C5 c4 hc4 β hβ
  -- the parameter T at a point of the order
  have hpar : ∀ t : ℂ, InL ω t →
      IsO q (Tc C' rr e b t) ∧ BigC D X C2 (Tc C' rr e b t) ∧ (e : ℝ) ≤ ‖Tc C' rr e b t‖ ∧
        (2 : ℝ) ≤ ‖Tc C' rr e b t‖ ∧ (1 + ‖t‖) / 4 ≤ ‖Tc C' rr e b t‖ := by
    intro t ht
    have htO : IsO q t := inl_O (q := q) rfl ht
    obtain ⟨hTb, hTlow, hTC⟩ := Tc_lower C' rr hC1 hrr e b htO (inl_two_ne hω ht)
    have he0 : (0 : ℝ) ≤ e := by positivity
    have hb0 : (0 : ℝ) ≤ b := by positivity
    refine ⟨Tc_O C' rr e b htO, hBC _ (hR0C.trans hTC), by linarith, by linarith, ?_⟩
    by_cases h : 1 ≤ (1 + ‖t‖) / 4
    · have h1 : (1 + ‖t‖) / 4 ≤ ((1 + ‖t‖) / 4) ^ rr := le_self_pow₀ h (by omega)
      have h2 : ((1 + ‖t‖) / 4) ^ rr ≤ ((1 + e + ‖t‖) / 4) ^ rr :=
        pow_le_pow_left₀ (by positivity) (by linarith) rr
      have h3 : ((1 + e + ‖t‖) / 4) ^ rr ≤ (C' : ℝ) * ((1 + e + ‖t‖) / 4) ^ rr :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast hC1)
      linarith
    · push Not at h; linarith
  refine countData_of ω Zs j hj F ?_ ?_ α0 β Cη Cβ hα0p hβ.le (by positivity) ?_ ?_ ?_
  · -- the families
    intro p hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hid, hz2, -, -, hxz, hyz⟩ := hprop w
    obtain ⟨-, hd3, -⟩ := famT_deg Tp (xp w) (yp w) (zp w) (by rw [hTpd]; omega) (by omega) hxz hyz
    refine ⟨famT_zero _ _ _ _, ⟨3, ?_⟩, fun t ht => ⟨?_, famT_inl a c hq _ _ _ _ ht⟩⟩
    · show j ≤ (famT Tp (xp w) (yp w) (zp w) 3).natDegree
      rw [hd3, hTpd, hjdef]
      exact Nat.mul_le_mul_right _ (hmin w)
    · rw [hZs]
      obtain ⟨-, -, -, h0⟩ := hid (Tc C' rr e b t)
      have e0 := hf0 w t
      have e1 : (fam w 1).eval t = ev (xp w) (Tc C' rr e b t) := hfe w t 0
      have e2 : (fam w 2).eval t = ev (yp w) (Tc C' rr e b t) := hfe w t 1
      have e3 : (fam w 3).eval t = ev (zp w) (Tc C' rr e b t) := hfe w t 2
      rw [e0, e1, e2, e3]
      exact h0
  · -- the minimal family
    obtain ⟨hid, hz2, -, hlen, hxz, hyz⟩ := hprop w0
    obtain ⟨hall, -, -⟩ := famT_deg Tp (xp w0) (yp w0) (zp w0) (by rw [hTpd]; omega) (by omega) hxz hyz
    refine ⟨fam w0, Finset.mem_image.2 ⟨w0, ?_, rfl⟩, fun i => ?_⟩
    · rw [Set.Finite.mem_toFinset]
      show w0.1.length ≤ N0
      rw [hw0] at hlen; omega
    · have := hall i
      rw [hTpd, hw0] at this
      exact this
  · rw [max_self]; rw [hβd]; linarith
  · -- the rest bound
    intro H hH v hv hbox
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hvO : ∀ i, IsO q (v i) := fun i => inl_O (q := q) rfl (hbox i).1
    obtain ⟨hTO, B, hev, hT2, hs⟩ := hpar (v 0) (hbox 0).1
    set T := Tc C' rr e b (v 0) with hT
    have hZ := (hZs v).1 hv
    obtain ⟨w, hred, h1, h2, h3, hgrow, hor⟩ := structC hD X L hc hlift hTO B e hev (v 1) (v 2)
      (v 3) (hvO 1) (hvO 2) (hvO 3) hZ
    have hzH : max 1 ‖v 3‖ ≤ H := max_le hH1 (hbox 3).2
    have hgH : ‖T‖ ^ w.length ≤ ‖T‖ ^ C2 * H :=
      hgrow.trans (mul_le_mul_of_nonneg_left hzH (by positivity))
    have hv0T : ‖v 0‖ ^ 2 ≤ 16 * ‖T‖ ^ 2 := by
      have := norm_nonneg (v 0)
      have h4 : ‖v 0‖ ≤ 4 * ‖T‖ := by linarith
      nlinarith
    have hHα : 1 ≤ (H : ℝ) ^ α0 := Real.one_le_rpow hH1 hα0p
    by_cases hlen : w.length ≤ N0
    · rcases hor with hsm | hexw
      · right
        have hK : ‖T‖ ≤ K1 := by
          refine hsm.trans ?_
          rw [hK1]
          have : (w.length : ℝ) ≤ N0 := by exact_mod_cast hlen
          gcongr
        have hT0 := norm_nonneg T
        have h5 : ‖T‖ ^ 2 ≤ (1 + K1) ^ 2 := pow_le_pow_left₀ hT0 (by linarith) 2
        have h6 : 0 ≤ Cη := by positivity
        calc ‖v 0‖ ^ 2 ≤ 16 * (1 + K1) ^ 2 := by linarith
          _ ≤ Cη := by rw [hCη]; linarith
          _ ≤ Cη * (H : ℝ) ^ α0 := le_mul_of_one_le_right h6 hHα
      · left
        set ws : {w : List (Fin 3) // Reduced w ∧ D.Exact e w} := ⟨w, hred, hexw⟩ with hws
        refine ⟨fam ws, Finset.mem_image.2 ⟨ws, ?_, rfl⟩, ?_⟩
        · rw [Set.Finite.mem_toFinset]; exact hlen
        obtain ⟨a1, b1, c1, -⟩ := (hprop ws).1 T
        obtain ⟨e1, e2, e3⟩ := uniqC X B.g7 e w h1 h2 h3 a1 b1 c1
        funext i
        fin_cases i
        · exact (hf0 ws (v 0)).symm
        · exact e1.trans (hfe ws (v 0) 0).symm
        · exact e2.trans (hfe ws (v 0) 1).symm
        · exact e3.trans (hfe ws (v 0) 2).symm
    · right
      push Not at hlen
      have hk : C2 + (j + 1) ≤ w.length := by omega
      have hTn := norm_nonneg T
      have hTj : ‖T‖ ^ (j + 1) ≤ H := by
        have h1' : ‖T‖ ^ (C2 + (j + 1)) ≤ ‖T‖ ^ w.length := pow_le_pow_right₀ (by linarith) hk
        rw [pow_add] at h1'
        have hp : 0 < ‖T‖ ^ C2 := by positivity
        have h2' : ‖T‖ ^ C2 * ‖T‖ ^ (j + 1) ≤ ‖T‖ ^ C2 * H := h1'.trans hgH
        exact le_of_mul_le_mul_left h2' hp
      have hTr : ‖T‖ ≤ (H : ℝ) ^ ((1 : ℝ) / ((j : ℝ) + 1)) := by
        have h7 := Real.rpow_le_rpow (by positivity) hTj
          (by positivity : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1))
        rw [← Real.rpow_natCast, ← Real.rpow_mul hTn] at h7
        have h8 : ((j + 1 : ℕ) : ℝ) * (1 / ((j : ℝ) + 1)) = 1 := by
          push_cast; field_simp
        rw [h8, Real.rpow_one] at h7
        exact h7
      have hT2' : ‖T‖ ^ 2 ≤ (H : ℝ) ^ α0 := by
        have h9 := pow_le_pow_left₀ hTn hTr 2
        rw [← Real.rpow_natCast ((H : ℝ) ^ ((1 : ℝ) / ((j : ℝ) + 1))) 2,
          ← Real.rpow_mul (by positivity)] at h9
        have h10 : (1 : ℝ) / ((j : ℝ) + 1) * ((2 : ℕ) : ℝ) = α0 := by
          rw [hα0]; push_cast; ring
        rw [h10] at h9
        exact h9
      have h6 : 16 ≤ Cη := by rw [hCη]; nlinarith
      have hpos : 0 ≤ (H : ℝ) ^ α0 := by positivity
      nlinarith
  · -- the fibre bound
    intro H hH t
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    by_cases ht : InL ω t
    · obtain ⟨hTO, B, hev, hT2, -⟩ := hpar t ht
      obtain ⟨hfinS, hcardS⟩ := hfib q _ hTO B hT2 e hev (H : ℝ) hH1
      let g : (Fin 4 → ℂ) → (Fin 3 → ℂ) := fun v => ![v 1, v 2, v 3]
      have hg : ∀ v (i : Fin 3), g v i = v i.succ := by
        intro v i; fin_cases i <;> rfl
      have hmaps : ∀ v ∈ {v : Fin 4 → ℂ | (v ∈ Zs ∧ ∀ i, InL ω (v i) ∧ ‖v i‖ ≤ H) ∧ v 0 = t},
          g v ∈ {p : Fin 3 → ℂ | (∀ i, IsO q (p i) ∧ ‖p i‖ ≤ (H : ℝ)) ∧
            evPC (pdOf X).P (Tc C' rr e b t) e (p 0) (p 1) (p 2) = 0} := by
        rintro v ⟨⟨hv, hb⟩, h0⟩
        refine ⟨fun i => ?_, ?_⟩
        · rw [hg]; exact ⟨inl_O (q := q) rfl (hb _).1, (hb _).2⟩
        · have := (hZs v).1 hv
          rw [h0] at this
          exact this
      have hinj : Set.InjOn g {v : Fin 4 → ℂ | (v ∈ Zs ∧ ∀ i, InL ω (v i) ∧ ‖v i‖ ≤ H) ∧ v 0 = t} := by
        rintro v1 ⟨-, h01⟩ v2 ⟨-, h02⟩ hgv
        funext i
        fin_cases i
        · exact h01.trans h02.symm
        · exact congrFun hgv 0
        · exact congrFun hgv 1
        · exact congrFun hgv 2
      have hle := Set.ncard_le_ncard_of_injOn g hmaps hinj hfinS
      calc (({v : Fin 4 → ℂ | (v ∈ Zs ∧ ∀ i, InL ω (v i) ∧ ‖v i‖ ≤ H) ∧ v 0 = t}.ncard : ℕ) : ℝ)
          ≤ (((C5 + Nat.log 2 ⌊c4 * (H : ℝ)⌋₊ + 1) ^ 3 : ℕ) : ℝ) := by
            exact_mod_cast hle.trans hcardS
        _ ≤ Cβ * (H : ℝ) ^ β := hCβb H hH1
    · have hempty : {v : Fin 4 → ℂ | (v ∈ Zs ∧ ∀ i, InL ω (v i) ∧ ‖v i‖ ≤ H) ∧ v 0 = t} = ∅ := by
        ext v
        constructor
        · rintro ⟨⟨-, hb⟩, h0⟩
          exact absurd (h0 ▸ (hb 0).1) ht
        · intro h; exact h.elim
      rw [hempty, Set.ncard_empty, Nat.cast_zero]
      positivity

end SurfaceImaginaryGrowth
