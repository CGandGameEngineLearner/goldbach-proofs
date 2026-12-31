import Mathlib

theorem Conjectures.LanglandsBridges.V3LevelTameFrobeniusTraceObstruction : (by
  classical
  exact
    ∀ (k E V J : Type) [Field k] [Fintype k] [Field E] [CharZero E]
      [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Fintype J]
      (μ : kˣ →* Eˣ) (w : J → ℤ) (j₀ : J)
      (ρ : Representation E kˣ V) (F : V ≃ₗ[E] V),
    5 < Fintype.card k → Function.Injective μ →
    w j₀ = -2 → (∀ j, j ≠ j₀ → -1 ≤ w j ∧ w j ≤ 2) →
    (∀ z, LinearMap.trace E V (ρ z) = ∑ j, (μ z : E) ^ w j) →
    (∀ z, Commute F.toLinearMap (ρ z)) →
    let t := fun z : kˣ => LinearMap.trace E V (F.toLinearMap * ρ z⁻¹)
    let P := (Fintype.card kˣ : E)⁻¹ • ∑ z : kˣ, ((μ z : E) ^ 2) • ρ z
    P * P = P ∧ Module.finrank E (LinearMap.range P) = 1 ∧
    (∑ z : kˣ, ((μ z : E) ^ (-2 : ℤ)) * t z) ≠ 0 ∧
    ∃ z : kˣ, t z ≠ t 1) := by
  classical
  intro k E V J _ _ _ _ _ _ _ _ μ w j₀ ρ F hk hμ hw hb ht hc t P
  let n : E := Fintype.card kˣ
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have orth (m : ℕ) (hm : 0 < m) (hm' : m ≤ 4) :
      ∑ z : kˣ, (μ z : E) ^ m = 0 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := kˣ)
    rw [Nat.card_eq_fintype_card, Fintype.card_units] at hg
    have hne : (μ g : E) ^ m ≠ 1 := by
      intro h
      have he : g ^ m = 1 := hμ (by rw [map_pow, map_one]; exact Units.ext h)
      have := Nat.le_of_dvd hm (orderOf_dvd_of_pow_eq_one he)
      omega
    apply (mul_eq_zero.mp (show ((μ g : E) ^ m - 1) * (∑ z : kˣ, (μ z : E) ^ m) = 0 from by
      rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
      have e : (∑ z : kˣ, (μ (g * z) : E) ^ m) = ∑ z : kˣ, (μ z : E) ^ m :=
        Equiv.sum_comp (Equiv.mulLeft g) (fun z : kˣ => (μ z : E) ^ m)
      simpa only [map_mul, Units.val_mul, mul_pow] using e)).resolve_left (sub_ne_zero.mpr hne)
  let A := fun z : kˣ => ((μ z : E) ^ 2) • ρ z
  have ha (x y : kˣ) : A x * A y = A (x * y) := by
    unfold A
    rw [map_mul μ, Units.val_mul, mul_pow, map_mul ρ]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hap (x : kˣ) : A x * P = P := by
    change A x * (n⁻¹ • ∑ z, A z) = n⁻¹ • ∑ z, A z
    rw [mul_smul_comm, Finset.mul_sum]
    simp_rw [ha]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft x) A
  have hp : P * P = P := by
    calc
      P * P = n⁻¹ • ∑ x, A x * P := by rw [← Finset.sum_mul, ← smul_mul_assoc]
      _ = P := by simp only [hap, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul E]; exact inv_smul_smul₀ hn P
  have htr : LinearMap.trace E V P = 1 := by
    unfold P
    rw [map_smul, map_sum]
    simp only [map_smul, smul_eq_mul, ht]
    simp_rw [show ∀ z : kˣ, (μ z : E) ^ 2 * (∑ j, (μ z : E) ^ w j) =
        ∑ j, (μ z : E) ^ 2 * (μ z : E) ^ w j from fun z => Finset.mul_sum ..]
    rw [Finset.sum_comm, Finset.sum_eq_single j₀]
    · simp only [hw, zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 2 (Units.ne_zero _)),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hn
    · intro j _ hj
      obtain ⟨hl, hu⟩ := hb j hj
      let m := (2 + w j).toNat
      have em : (m : ℤ) = 2 + w j := by unfold m; omega
      rw [← orth m (by omega) (by omega)]
      apply Finset.sum_congr rfl
      intro z _
      rw [← zpow_natCast (μ z : E) m, em, zpow_add₀ (μ z).ne_zero]
      simp
    · simp
  let U := LinearMap.range P
  let q : V →ₗ[E] U := P.rangeRestrict
  let i : U →ₗ[E] V := U.subtype
  have hqi : q.comp i = LinearMap.id := by
    ext u
    obtain ⟨x, hx⟩ := u.property
    change P (u : V) = (u : V)
    rw [← hx]
    exact DFunLike.congr_fun hp x
  have cyc (f : U →ₗ[E] V) : LinearMap.trace E V (f.comp q) = LinearMap.trace E U (q.comp f) := by
    exact DFunLike.congr_fun (DFunLike.congr_fun (LinearMap.trace_comp_comm E V U) f) q
  have hr : Module.finrank E U = 1 := by
    change LinearMap.trace E V (i.comp q) = 1 at htr
    rw [cyc, hqi, LinearMap.trace_id] at htr
    exact_mod_cast htr
  refine ⟨hp, hr, ?_⟩
  have hcomm : F.toLinearMap * P = P * F.toLinearMap := by
    unfold P
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    simp only [mul_smul_comm, smul_mul_assoc, fun z => (hc z).eq]
  have hf : LinearMap.trace E V (F.toLinearMap * P) ≠ 0 := by
    let B := q.comp (F.toLinearMap.comp i)
    have hB (u : U) : i (B u) = F (i u) := by
      change P (F (i u)) = F (i u)
      have e : P (i u) = i u := congrArg i (DFunLike.congr_fun hqi u)
      exact (DFunLike.congr_fun hcomm (i u)).symm.trans (congrArg F e)
    let b := Module.finBasisOfFinrankEq E U hr
    have hex (u : U) : b.repr u 0 • b 0 = u := by
      simpa using b.sum_repr u
    let a := b.repr (B (b 0)) 0
    have he : a • b 0 = B (b 0) := hex _
    have hB' : B = a • (LinearMap.id : U →ₗ[E] U) := by
      apply b.ext
      intro j
      have : j = 0 := Subsingleton.elim _ _
      subst j
      exact he.symm
    have hna : a ≠ 0 := by
      intro h
      have hz : F (i (b 0)) = F 0 := by rw [← hB, ← he, h, zero_smul, map_zero, map_zero]
      exact b.ne_zero 0 (Subtype.ext (F.injective hz))
    change LinearMap.trace E V ((F.toLinearMap.comp i).comp q) ≠ 0
    rw [cyc]
    change LinearMap.trace E U B ≠ 0
    rw [hB', map_smul, LinearMap.trace_id, hr]
    simpa using hna
  have hinv (z : kˣ) : (μ z : E) ^ (-2 : ℤ) = (μ z⁻¹ : E) ^ 2 := by simp
  have hs : (∑ z : kˣ, (μ z : E) ^ (-2 : ℤ) * t z) ≠ 0 := by
    intro h
    apply hf
    unfold P
    rw [mul_smul_comm, Finset.mul_sum, map_smul, map_sum]
    simp only [mul_smul_comm, map_smul, smul_eq_mul]
    simp only [hinv, t] at h
    have he : (∑ z : kˣ, (μ z : E) ^ 2 * LinearMap.trace E V (F.toLinearMap * ρ z)) = 0 :=
      (Equiv.sum_comp (Equiv.inv kˣ) (fun z : kˣ => (μ z : E) ^ 2 * LinearMap.trace E V (F.toLinearMap * ρ z))).symm.trans h
    rw [he, mul_zero]
  refine ⟨hs, ?_⟩
  by_contra! h
  apply hs
  simp_rw [h, hinv]
  rw [← Finset.sum_mul]
  have e : (∑ z : kˣ, (μ z⁻¹ : E) ^ 2) = 0 :=
    (Equiv.sum_comp (Equiv.inv kˣ) (fun z => (μ z : E) ^ 2)).trans (orth 2 (by decide) (by decide))
  rw [e, zero_mul]
