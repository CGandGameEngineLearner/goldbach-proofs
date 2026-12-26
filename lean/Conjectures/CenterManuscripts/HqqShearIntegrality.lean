import Mathlib

theorem Conjectures.CenterManuscripts.HqqShearIntegrality : (by
  classical
  exact ∀ (P : MvPolynomial (Fin 4) ℤ), 0 < P.totalDegree → ∃ s B : ℕ, ∃ v : Fin 3 → ℤ, s ≤ P.totalDegree ∧ 1 < B ∧ ∀ u : Fin 3 → ℤ, ∀ w : ℚ, let x := fun i : Fin 3 => (u i:ℚ)+(v i:ℚ)*w^B; MvPolynomial.aeval (![x 0,x 1,x 2,w-s*x 0] : Fin 4 → ℚ) P = 0 → ∃ z : ℤ, (z:ℚ)=w) := by
  classical
  intro P hp
  have scale (y : Fin 4 → ℤ) (x : Fin 4 → ℚ) (b : ℤ) (hb : b ≠ 0)
      (hy : ∀ i, (y i : ℚ) = (b : ℚ) * x i) (hx : MvPolynomial.aeval x P = 0) :
      b ∣ MvPolynomial.aeval y (MvPolynomial.homogeneousComponent P.totalDegree P) := by
    have liftEval (T : MvPolynomial (Fin 4) ℤ) :
        (MvPolynomial.aeval y T : ℚ) = MvPolynomial.aeval (fun i => (y i : ℚ)) T := by
      apply MvPolynomial.induction_on T
      · intro a
        simp
      · intro p q hp' hq'
        rw [map_add, Int.cast_add, hp', hq', map_add]
      · intro p i hp'
        rw [map_mul, map_mul, Int.cast_mul, hp', MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have hy' : (fun i => (y i : ℚ)) = b • x := by
      funext i
      simpa only [Pi.smul_apply, zsmul_eq_mul] using hy i
    let E (i : ℕ) := MvPolynomial.aeval y (MvPolynomial.homogeneousComponent i P)
    have hE (i : ℕ) :
        (E i : ℚ) = (b : ℚ)^i * MvPolynomial.aeval x (MvPolynomial.homogeneousComponent i P) := by
      unfold E
      rw [liftEval, hy', (MvPolynomial.homogeneousComponent_isHomogeneous i P).aeval_smul b x,
        zsmul_eq_mul, Int.cast_pow]
    have hz : (∑ i ∈ Finset.range (P.totalDegree + 1), b^(P.totalDegree-i) * E i) = 0 := by
      apply (Int.cast_injective (α := ℚ))
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_zero]
      calc
        _ = (b : ℚ)^P.totalDegree * MvPolynomial.aeval x
            (∑ i ∈ Finset.range (P.totalDegree + 1), MvPolynomial.homogeneousComponent i P) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hle : i ≤ P.totalDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          rw [hE, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        _ = 0 := by rw [MvPolynomial.sum_homogeneousComponent, hx, mul_zero]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at hz
    have hd : b ∣ ∑ i ∈ Finset.range P.totalDegree, b^(P.totalDegree-i) * E i := by
      apply Finset.dvd_sum
      intro i hi
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne') _
    obtain ⟨k, hk⟩ := hd
    change b ∣ E P.totalDegree
    refine ⟨-k, ?_⟩
    rw [mul_neg, ← hk]
    linarith only [hz]
  have top : ∃ s : ℕ, s ≤ P.totalDegree ∧ ∃ v : Fin 3 → ℤ,
      MvPolynomial.aeval (![v 0,v 1,v 2, -(s:ℤ)*v 0] : Fin 4 → ℤ)
        (MvPolynomial.homogeneousComponent P.totalDegree P) ≠ 0 := by
    classical
    let H := MvPolynomial.homogeneousComponent P.totalDegree P
    have hH : H ≠ 0 := by
      have hp0 : P ≠ 0 := by
        intro he
        rw [he, MvPolynomial.totalDegree_zero] at hp
        omega
      obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup P.support
        (MvPolynomial.support_nonempty.mpr hp0) (fun d => d.sum fun _ e => e)
      apply MvPolynomial.support_nonempty.mp
      unfold H
      rw [MvPolynomial.support_homogeneousComponent]
      exact ⟨d, Finset.mem_filter.mpr ⟨hd, he.symm⟩⟩
    have hnz : H * MvPolynomial.X 0 ≠ 0 :=
      mul_ne_zero hH (MvPolynomial.X_ne_zero _)
    obtain ⟨x, hx⟩ := not_forall.mp (mt MvPolynomial.funext hnz)
    rw [map_mul, MvPolynomial.eval_X, map_zero] at hx
    have hx0 : x 0 ≠ 0 := right_ne_zero_of_mul hx
    have hxH : MvPolynomial.aeval x H ≠ 0 := left_ne_zero_of_mul hx
    let v : Fin 3 → ℤ := ![x 0, x 1, x 2]
    let r : Fin 4 → Fin 4 := ![1,2,3,0]
    let Q : Polynomial ℤ := Polynomial.map (MvPolynomial.aeval (R := ℤ) v).toRingHom
      (MvPolynomial.finSuccEquiv ℤ 3 (MvPolynomial.rename r H))
    have ev (z : ℤ) : Polynomial.aeval z Q =
        MvPolynomial.aeval (![v 0,v 1,v 2,z] : Fin 4 → ℤ) H := by
      have h := (MvPolynomial.eval_eq_eval_mv_eval' v z (MvPolynomial.rename r H)).symm
      have he : (Fin.cons z v : Fin 4 → ℤ) ∘ r =
          (![v 0,v 1,v 2,z] : Fin 4 → ℤ) := by
        funext i
        fin_cases i <;> rfl
      rw [MvPolynomial.eval_rename, he] at h
      exact h
    have qne : Q ≠ 0 := by
      intro he
      have hxv : (![v 0,v 1,v 2,x 3] : Fin 4 → ℤ) = x := by
        funext i
        fin_cases i <;> rfl
      apply hxH
      have h := ev (x 3)
      rw [he, map_zero, hxv] at h
      exact h.symm
    have qdeg : Q.natDegree ≤ P.totalDegree := by
      unfold Q
      refine Polynomial.natDegree_map_le.trans ?_
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans
        ((MvPolynomial.totalDegree_rename_le r H).trans
          (MvPolynomial.homogeneousComponent_isHomogeneous _ _).totalDegree_le)
    let f (s : ℕ) := -(s:ℤ) * v 0
    have hinj : Function.Injective f := by
      intro i j hij
      change -(i:ℤ) * x 0 = -(j:ℤ) * x 0 at hij
      exact_mod_cast neg_inj.mp (mul_right_cancel₀ hx0 hij)
    by_contra! bad
    apply qne
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
      ((Finset.range (P.totalDegree+1)).image f)
    · intro z hz
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      exact (ev (f s)).trans (bad s (Nat.le_of_lt_succ (Finset.mem_range.mp hs)) v)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      exact Nat.lt_succ_of_le qdeg
  obtain ⟨s, hs, v, hv⟩ := top
  let H := MvPolynomial.homogeneousComponent P.totalDegree P
  let W : Fin 4 → ℤ := ![v 0,v 1,v 2,-(s:ℤ)*v 0]
  let A : ℤ := MvPolynomial.aeval W H
  have hA : A ≠ 0 := hv
  let k := A.natAbs + 1
  have hk : 0 < k := Nat.succ_pos _
  refine ⟨s,k+1,v,hs,by omega,?_⟩
  intro u w x hx
  let d : ℤ := w.den
  let a : ℤ := w.num
  have hd : d ≠ 0 := by unfold d; exact_mod_cast w.den_ne_zero
  have hw : (w.num:ℚ) = (w.den:ℚ)*w := by
    have e := (div_eq_iff (by exact_mod_cast w.den_ne_zero : (w.den:ℚ) ≠ 0)).mp (Rat.num_div_den w)
    rw [mul_comm]
    exact e
  let U : Fin 4 → ℤ := ![d*u 0,d*u 1,d*u 2,a-(s:ℤ)*d*u 0]
  let Y : Fin 4 → ℤ := fun i => d^k * U i + a^(k+1)*W i
  have hy (i : Fin 4) : (Y i:ℚ) = ((d^(k+1):ℤ):ℚ) *
      (![x 0,x 1,x 2,w-s*x 0] : Fin 4 → ℚ) i := by
    fin_cases i <;> simp [Y, U, W, x, d, a] <;> simp only [hw] <;> ring
  have hyH : d^(k+1) ∣ MvPolynomial.aeval Y H := scale Y _ _ (pow_ne_zero _ hd) hy hx
  have hcong (F : MvPolynomial (Fin 4) ℤ) :
      Int.ModEq (d^k) (MvPolynomial.aeval Y F) (MvPolynomial.aeval (a^(k+1) • W) F) := by
    induction F using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg =>
      rw [map_add,map_add]
      exact hf.add hg
    | mul_X f i hf =>
      rw [map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
      apply hf.mul
      rw [Int.modEq_iff_dvd]
      refine ⟨-U i, ?_⟩
      simp only [Y, Pi.smul_apply, smul_eq_mul]
      ring
  have hdv : d^k ∣ MvPolynomial.aeval (a^(k+1) • W) H := by
    have he := (hcong H).dvd
    have h' := dvd_trans (pow_dvd_pow d (Nat.le_succ k)) hyH
    exact (dvd_sub_left h').mp he
  rw [(MvPolynomial.homogeneousComponent_isHomogeneous P.totalDegree P).aeval_smul] at hdv
  change d^k ∣ (a^(k+1))^P.totalDegree * A at hdv
  have hNat : w.den^k ∣ (w.num.natAbs^(k+1))^P.totalDegree * A.natAbs := by
    obtain ⟨l,hl⟩ := hdv
    have hh := congrArg Int.natAbs hl
    simp only [Int.natAbs_mul,Int.natAbs_pow, d, a, Int.natAbs_natCast] at hh
    exact ⟨l.natAbs,hh⟩
  have hc : (w.den^k).Coprime ((w.num.natAbs^(k+1))^P.totalDegree) :=
    ((w.reduced.symm.pow_left k).pow_right (k+1)).pow_right P.totalDegree
  have hpow := Nat.le_of_dvd (Int.natAbs_pos.mpr hA) (hc.dvd_of_dvd_mul_left hNat)
  have hd1 : w.den = 1 := by
    by_contra hn
    have hn2 : 2 ≤ w.den := by have := w.den_ne_zero; omega
    have hh := Nat.lt_two_pow_self (n := k)
    have hpw := Nat.pow_le_pow_left hn2 k
    omega
  exact ⟨w.num, by simpa [hd1] using Rat.num_div_den w⟩
