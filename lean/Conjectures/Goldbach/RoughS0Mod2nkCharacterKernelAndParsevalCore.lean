import Mathlib

namespace RapidKernel

theorem invar : ∀ {M k : ℕ} [NeZero (M*k)] (s0 s0b : ℕ) (h : ℤ), 1 ≤ M → 1 ≤ k →
    ∀ c : (ZMod (M*k))ˣ, ZMod.val (c : ZMod (M*k)) % k = 1 % k →
      let q := M * k
      let F : (ZMod q)ˣ → (ZMod q)ˣ → ℂ := fun u1 u2 =>
        let diff : ℤ := (s0 : ℤ) * (ZMod.val (u1 : ZMod q) : ℤ) - (s0b : ℤ) * (ZMod.val (u2 : ZMod q) : ℤ)
        if (M : ℤ) ∣ diff then
          Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * ((diff / (M : ℤ) : ℤ) : ℝ) / (k : ℝ)))
        else 0
      ∀ u1 u2, F (c*u1) (c*u2) = F u1 u2 := by
  intro M k _ s t h hM hk c hc q F u v
  let D := fun (x y : (ZMod (M*k))ˣ) =>
    (s:ℤ)*((x:ZMod (M*k)).val:ℤ) - (t:ℤ)*((y:ZMod (M*k)).val:ℤ)
  have shift (a x y : (ZMod (M*k))ˣ) :
      ∃ j : ℤ, D (a*x) (a*y) = ((a : ZMod (M*k)).val:ℤ) * D x y + (M:ℤ)*k*j := by
    have e : (↑(M*k) : ℤ) ∣ D (a*x) (a*y) - ((a : ZMod (M*k)).val:ℤ) * D x y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      unfold D
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    obtain ⟨j,hj⟩ := e
    rw [Nat.cast_mul] at hj
    exact ⟨j,by linarith⟩
  have preserves (a x y : (ZMod (M*k))ˣ) (hd : (M:ℤ) ∣ D x y) :
      (M:ℤ) ∣ D (a*x) (a*y) := by
    obtain ⟨j,hj⟩ := shift a x y
    rw [hj]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  let E (n : ℤ) := Complex.exp (2 * Real.pi * Complex.I *
    ((h : ℝ) * ((n / (M : ℤ) : ℤ) : ℝ) / (k : ℝ)))
  change (if (M:ℤ) ∣ D (c*u) (c*v) then E (D (c*u) (c*v)) else 0) =
    (if (M:ℤ) ∣ D u v then E (D u v) else 0)
  by_cases hd : (M:ℤ) ∣ D u v
  · rw [ite_eq_left (preserves c u v hd), ite_eq_left hd]
    obtain ⟨j,hj⟩ := shift c u v
    have hcc : (k:ℤ) ∣ ((c : ZMod (M*k)).val:ℤ) - 1 := by
      apply Int.ModEq.dvd
      exact_mod_cast (show 1 ≡ (c : ZMod (M*k)).val [MOD k] from hc.symm)
    obtain ⟨l,hl⟩ := hcc
    have hM' : (M:ℤ) ≠ 0 := by omega
    have e : D (c*u) (c*v) / (M:ℤ) = D u v / (M:ℤ) + k*(l*(D u v / (M:ℤ))+j) := by
      apply Int.ediv_eq_of_eq_mul_left hM'
      have hx := Int.mul_ediv_cancel' hd
      rw [hj,show ((c : ZMod (M*k)).val:ℤ) = 1+k*l by linarith]
      linear_combination -(1 + k*l)*hx
    unfold E
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨h*(l*(D u v / (M:ℤ))+j), ?_⟩
    rw [e]
    push_cast
    have hn : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp
  · have hn : ¬ (M:ℤ) ∣ D (c*u) (c*v) := by
      intro h'
      apply hd
      simpa only [inv_mul_cancel_left] using preserves c⁻¹ (c*u) (c*v) h'
    rw [ite_eq_right hn,ite_eq_right hd]

end RapidKernel

namespace RapidKernel

open Finset

private lemma size {M k : ℕ} [NeZero M] [NeZero (M*k)] (hM : 1 ≤ M)
    (t : (ZMod M)ˣ) :
    let g := ZMod.unitsMap (dvd_mul_right M k)
    (univ.filter (fun w => g w = t)).card * Nat.totient M = Nat.totient (M*k) ∧
    (univ.filter (fun w => g w = t)).card ≤ k := by
  classical
  intro g
  let S (u : (ZMod M)ˣ) := univ.filter (fun w => g w = u)
  have same (u : (ZMod M)ˣ) : (S t).card = (S u).card := by
    obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective (dvd_mul_right M k) (u * t⁻¹)
    change g v = u * t⁻¹ at hv
    have h : (∑ w, if g w = t then 1 else 0 : ℕ) =
        ∑ w, if g w = u then 1 else 0 := by
      refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun w => ?_
      change (if g w = t then 1 else 0 : ℕ) = if g (v*w) = u then 1 else 0
      rw [map_mul, hv, mul_assoc]
      simp [inv_mul_eq_iff_eq_mul]
    simpa only [sum_boole, Nat.cast_id] using h
  constructor
  · calc
      _ = ∑ _u : (ZMod M)ˣ, (S t).card := by
        simp only [sum_const, card_univ, ZMod.card_units_eq_totient, smul_eq_mul]
        exact Nat.mul_comm _ _
      _ = ∑ u : (ZMod M)ˣ, ∑ w, if g w = u then 1 else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [same u, sum_boole, Nat.cast_id]
      _ = _ := by rw [sum_comm]; simp [ZMod.card_units_eq_totient]
  · let v (a : (ZMod (M*k))ˣ) := (a : ZMod (M*k)).val
    apply le_trans _ (card_range k).le
    apply card_le_card_of_injOn (fun a => v a / M)
    · intro a _
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul hM, Nat.mul_comm k M]
      exact ZMod.val_lt _
    · intro a ha b hb he
      have heq := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      have hval : (v a : ZMod M) = (v b : ZMod M) := by
        have h := congrArg Units.val heq
        simpa only [g, v, ZMod.unitsMap_val, ZMod.cast_eq_val] using h
      have hmod : v a % M = v b % M := (ZMod.natCast_eq_natCast_iff _ _ _).mp hval
      apply Units.val_injective
      apply ZMod.val_injective
      change v a / M = v b / M at he
      change v a = v b
      calc
        _ = v a % M + M * (v a / M) := (Nat.mod_add_div _ _).symm
        _ = v b % M + M * (v b / M) := by rw [hmod, he]
        _ = _ := Nat.mod_add_div _ _

private lemma sizeDiv {M k : ℕ} [NeZero M] [NeZero (M*k)] (hM : 1 ≤ M)
    {s t : ℕ} (hs : Nat.Coprime s M) (ht : Nat.Coprime t M) :
    let S := univ.filter (fun w : (ZMod (M*k))ˣ =>
      (M:ℤ) ∣ (s:ℤ) * ((w : ZMod (M*k)).val:ℤ) - (t:ℤ))
    S.card * Nat.totient M = Nat.totient (M*k) ∧ S.card ≤ k := by
  classical
  intro S
  let g := ZMod.unitsMap (dvd_mul_right M k)
  let a := ZMod.unitOfCoprime s hs
  let b := ZMod.unitOfCoprime t ht
  have hS : S = univ.filter (fun w => g w = a⁻¹ * b) := by
    ext w
    simp only [S, mem_filter, mem_univ, true_and]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, eq_inv_mul_iff_mul_eq, ← Units.val_inj,
      Units.val_mul, ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.coe_unitOfCoprime,
      ZMod.coe_unitOfCoprime]
    push_cast
    exact sub_eq_zero
  rw [hS]
  exact size hM (a⁻¹ * b)

private lemma vanish {q : ℕ} [NeZero q] (F : (ZMod q)ˣ → (ZMod q)ˣ → ℂ)
    (ψ₁ ψ₂ : DirichletCharacter ℂ q) (c : (ZMod q)ˣ)
    (hne : ψ₂ (c : ZMod q) ≠ ψ₁ (c : ZMod q)) (hi : ∀ u v, F (c*u) (c*v) = F u v) :
    (∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
      F u v * star (ψ₁ (u : ZMod q)) * ψ₂ (v : ZMod q)) = 0 := by
  have hone : star (ψ₁ (c:ZMod q)) * ψ₂ (c:ZMod q) ≠ 1 := by
    intro h
    apply hne
    have hstar : ψ₁ (c:ZMod q) * star (ψ₁ (c:ZMod q)) = 1 := by
      rw [MulChar.star_apply', ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply_coe]
    calc
      _ = ψ₁ (c:ZMod q) * star (ψ₁ (c:ZMod q)) * ψ₂ (c:ZMod q) := by rw [hstar, one_mul]
      _ = _ := by rw [mul_assoc, h, mul_one]
  apply eq_zero_of_mul_eq_self_left hone
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun u => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun v => ?_
  change _ = F (c*u) (c*v) * star (ψ₁ ((c*u : (ZMod q)ˣ):ZMod q)) * ψ₂ ((c*v : (ZMod q)ˣ):ZMod q)
  rw [hi, Units.val_mul, Units.val_mul, map_mul, map_mul, star_mul]
  ring

theorem kernelPartWith (invar : ∀ {M k : ℕ} [NeZero (M*k)] (s0 s0b : ℕ) (h : ℤ), 1 ≤ M → 1 ≤ k →
    ∀ c : (ZMod (M*k))ˣ, ZMod.val (c : ZMod (M*k)) % k = 1 % k →
      let q := M * k
      let F : (ZMod q)ˣ → (ZMod q)ˣ → ℂ := fun u1 u2 =>
        let diff : ℤ := (s0 : ℤ) * (ZMod.val (u1 : ZMod q) : ℤ) - (s0b : ℤ) * (ZMod.val (u2 : ZMod q) : ℤ)
        if (M : ℤ) ∣ diff then
          Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * ((diff / (M : ℤ) : ℤ) : ℝ) / (k : ℝ)))
        else 0
      ∀ u1 u2, F (c*u1) (c*u2) = F u1 u2) : (by
  classical
  exact
    (∀ (M k : ℕ) [NeZero (M * k)] (s0 s0b : ℕ) (h : ℤ),
      1 ≤ M → 1 ≤ k → Nat.Coprime s0 M → Nat.Coprime s0b M →
      let q := M * k
      let F : (ZMod q)ˣ → (ZMod q)ˣ → ℂ := fun u1 u2 =>
        let diff : ℤ := (s0 : ℤ) * (ZMod.val (u1 : ZMod q) : ℤ) - (s0b : ℤ) * (ZMod.val (u2 : ZMod q) : ℤ)
        if (M : ℤ) ∣ diff then
          Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * ((diff / (M : ℤ) : ℤ) : ℝ) / (k : ℝ)))
        else 0
      let Fhat : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ := fun ψ1 ψ2 =>
        (1 / (((Nat.totient q : ℝ) ^ 2 : ℝ) : ℂ)) *
          ∑ u1 : (ZMod q)ˣ, ∑ u2 : (ZMod q)ˣ,
            F u1 u2 * star (ψ1 (u1 : ZMod q)) * ψ2 (u2 : ZMod q)
      (∀ (ψ1 ψ2 : DirichletCharacter ℂ q) (c : (ZMod q)ˣ),
        (ZMod.val (c : ZMod q) % k = 1 % k) → ψ2 (c : ZMod q) ≠ ψ1 (c : ZMod q) →
        Fhat ψ1 ψ2 = 0) ∧
      ((Finset.univ.filter (fun w : (ZMod q)ˣ =>
          (M : ℤ) ∣ ((s0 : ℤ) * (ZMod.val (w : ZMod q) : ℤ) - (s0b : ℤ)))).card * Nat.totient M =
        Nat.totient q) ∧
      (Nat.totient q ≤ k * Nat.totient M) ∧
      (∀ (ψ1 ψ2 : DirichletCharacter ℂ q),
        ‖Fhat ψ1 ψ2‖ ≤ (k : ℝ) / (Nat.totient q : ℝ)))) := by
  classical
  intro M k inst s0 s0b h hM hk hs ht q F Fhat
  let _ : NeZero M := ⟨by omega⟩
  obtain ⟨hc, hl⟩ := sizeDiv (k := k) hM hs ht
  refine ⟨?_, hc, hc.symm.le.trans (Nat.mul_le_mul_right _ hl), ?_⟩
  · intro ψ₁ ψ₂ c hck hne
    unfold Fhat
    rw [vanish F ψ₁ ψ₂ c hne (invar s0 s0b h hM hk c hck), mul_zero]
  intro ψ₁ ψ₂
  have hrow (v : (ZMod q)ˣ) :
      ‖∑ u : (ZMod q)ˣ, F u v * star (ψ₁ (u:ZMod q)) * ψ₂ (v:ZMod q)‖ ≤ (k:ℝ) := by
    apply (norm_sum_le _ _).trans
    have hv : Nat.Coprime (s0b * (v:ZMod q).val) M :=
      ht.mul_left (Nat.Coprime.of_dvd_right (dvd_mul_right M k) (ZMod.val_coe_unit_coprime v))
    have hs' := (sizeDiv (k := k) hM hs hv).2
    calc
      _ ≤ ∑ u : (ZMod q)ˣ, if (M:ℤ) ∣ (s0:ℤ) * ((u:ZMod q).val:ℤ) -
           ((s0b * (v:ZMod q).val : ℕ) : ℤ) then (1:ℝ) else 0 := by
        refine sum_le_sum fun u _ => ?_
        rw [norm_mul, norm_mul, norm_star, ψ₁.unit_norm_eq_one, ψ₂.unit_norm_eq_one,
          mul_one, mul_one, Nat.cast_mul]
        unfold F
        dsimp only
        split <;> simp [Complex.norm_exp]
      _ ≤ (k:ℝ) := by rw [sum_boole]; exact_mod_cast hs'
  have hφ : 0 < (Nat.totient q:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  unfold Fhat
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    sum_comm]
  calc
    _ ≤ 1 / (Nat.totient q:ℝ)^2 * (∑ _v : (ZMod q)ˣ, (k:ℝ)) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum (fun v _ => hrow v))) (by positivity)
    _ = _ := by
      rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
      field_simp

end RapidKernel

namespace RapidKernel

open Finset

theorem splitPart : (by
  classical
  exact
    (∀ (q : ℕ) [NeZero q] (Ps B : DirichletCharacter ℂ q → ℂ) (δ MR : ℝ),
      0 < δ → 0 ≤ MR →
      (∀ ψ, ‖Ps ψ‖ ≤ 1) →
      let R : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (fun ψ => δ < ‖Ps ψ‖)
      (∀ ψ ∈ R, ‖B ψ‖ ≤ MR) →
      (1 / (Nat.totient q : ℝ)) * ∑ ψ : DirichletCharacter ℂ q, ‖Ps ψ * B ψ‖ ^ 2 ≤
        δ ^ 2 * ((1 / (Nat.totient q : ℝ)) * ∑ ψ : DirichletCharacter ℂ q, ‖B ψ‖ ^ 2) +
        ((R.card : ℝ) / (Nat.totient q : ℝ)) * MR ^ 2)) := by
  classical
  intro q inst Ps B δ MR hδ hMR hPs R hB
  have hpt (ψ : DirichletCharacter ℂ q) :
      ‖Ps ψ * B ψ‖ ^ 2 ≤ δ ^ 2 * ‖B ψ‖ ^ 2 + if ψ ∈ R then MR ^ 2 else 0 := by
    rw [norm_mul, mul_pow]
    by_cases h : ψ ∈ R
    · rw [ite_eq_left h]
      calc
        _ ≤ (1:ℝ)^2 * MR^2 := by gcongr; exact hPs ψ; exact hB ψ h
        _ ≤ _ := by rw [one_pow, one_mul]; exact le_add_of_nonneg_left (by positivity)
    · rw [ite_eq_right h, add_zero]
      have hle : ‖Ps ψ‖ ≤ δ := le_of_not_gt fun hh => h (mem_filter.mpr ⟨mem_univ _, hh⟩)
      gcongr
  have hs := sum_le_sum (s := univ) (fun ψ _ => hpt ψ)
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, show univ.filter (fun ψ => ψ ∈ R) = R by ext; simp, sum_const, nsmul_eq_mul] at hs
  apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 1 / (Nat.totient q:ℝ)))
  exact le_of_eq (by ring)

end RapidKernel

namespace RapidKernel
open Finset

private lemma ortho {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (b : ZMod q) :
    ∑ ψ : DirichletCharacter ℂ q, star (ψ a) * ψ b =
      if a = b then (q.totient:ℂ) else 0 := by
  rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b]
  refine sum_congr rfl fun ψ _ => ?_
  have he : ψ a⁻¹ = (ψ a)⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← map_mul, ZMod.inv_mul_of_unit _ ha, map_one])
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv', he]

private lemma ns (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = star z * z := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem parsevalPart : (by
  classical
  exact
    (∀ (q N : ℕ) [NeZero q] (c : ℕ → ℂ) (τ : ℝ),
      1 ≤ N → N ≤ q → 0 < τ →
      let F : DirichletCharacter ℂ q → ℂ := fun ψ =>
        ∑ n ∈ Finset.Icc 1 N, c n * ψ (n : ZMod q)
      let R : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (fun ψ => τ < ‖F ψ‖)
      ((R.card : ℝ) / (Nat.totient q : ℝ)) * τ ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2)) := by
  classical
  intro q N hq c τ _ hN ht F R
  let S := Icc 1 N
  have hproj (n : ℕ) (hn : n ∈ S) :
      ∑ ψ : DirichletCharacter ℂ q, star (ψ (n : ZMod q)) * F ψ =
        if IsUnit (n : ZMod q) then c n * (q.totient:ℂ) else 0 := by
    by_cases hu : IsUnit (n : ZMod q)
    · simp only [hu, ↓reduceIte]
      unfold F
      simp_rw [mul_sum]
      rw [sum_comm]
      change ∑ m ∈ S, _ = _
      have per (m : ℕ) : ∑ ψ : DirichletCharacter ℂ q,
          star (ψ (n : ZMod q)) * (c m * ψ (m : ZMod q)) =
          c m * (if (n : ZMod q) = m then (q.totient:ℂ) else 0) := by
        rw [← ortho hu, mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      simp_rw [per]
      rw [sum_eq_single_of_mem n hn]
      · simp
      · intro m hm hne
        have hnm : (n : ZMod q) ≠ (m : ZMod q) := by
          intro he
          have H := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
          have hn' := mem_Icc.mp hn
          have hm' := mem_Icc.mp hm
          have h := Nat.ModEq.sub hn'.1 hm'.1 H (Nat.ModEq.refl 1)
          have hh := h.eq_of_lt_of_lt (by omega) (by omega)
          omega
        simp [hnm]
    · simp [hu, MulChar.map_nonunit _ hu]
  have parse : ∑ ψ : DirichletCharacter ℂ q, ‖F ψ‖^2 =
      (q.totient:ℝ) * ∑ n ∈ S, if IsUnit (n : ZMod q) then ‖c n‖^2 else 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
    have pt (ψ : DirichletCharacter ℂ q) :
        ((‖F ψ‖^2 : ℝ) : ℂ) = ∑ n ∈ S, star (c n) * (star (ψ (n : ZMod q)) * F ψ) := by
      rw [ns]
      conv_lhs => lhs; unfold F; rw [star_sum]
      rw [sum_mul]
      refine sum_congr rfl fun n _ => ?_
      rw [star_mul]
      ring
    simp_rw [pt]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [← mul_sum, hproj n hn]
    by_cases hu : IsUnit (n : ZMod q)
    · simp only [hu, ↓reduceIte, ns, Complex.ofReal_natCast]
      ring
    · simp [hu]
  have hp : (0:ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  calc (R.card:ℝ) * τ^2 = ∑ _ψ ∈ R, τ^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ ψ ∈ R, ‖F ψ‖^2 := sum_le_sum fun ψ hψ =>
      pow_le_pow_left₀ ht.le (mem_filter.mp hψ).2.le _
    _ ≤ ∑ ψ : DirichletCharacter ℂ q, ‖F ψ‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [parse, mul_comm _ (q.totient:ℝ)]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => by
        split
        · exact le_rfl
        · positivity) hp.le

end RapidKernel

theorem Conjectures.Goldbach.RoughS0Mod2nkCharacterKernelAndParsevalCore : (by
  classical
  exact
    (∀ (M k : ℕ) [NeZero (M * k)] (s0 s0b : ℕ) (h : ℤ),
      1 ≤ M → 1 ≤ k → Nat.Coprime s0 M → Nat.Coprime s0b M →
      let q := M * k
      let F : (ZMod q)ˣ → (ZMod q)ˣ → ℂ := fun u1 u2 =>
        let diff : ℤ := (s0 : ℤ) * (ZMod.val (u1 : ZMod q) : ℤ) - (s0b : ℤ) * (ZMod.val (u2 : ZMod q) : ℤ)
        if (M : ℤ) ∣ diff then
          Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * ((diff / (M : ℤ) : ℤ) : ℝ) / (k : ℝ)))
        else 0
      let Fhat : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ := fun ψ1 ψ2 =>
        (1 / (((Nat.totient q : ℝ) ^ 2 : ℝ) : ℂ)) *
          ∑ u1 : (ZMod q)ˣ, ∑ u2 : (ZMod q)ˣ,
            F u1 u2 * star (ψ1 (u1 : ZMod q)) * ψ2 (u2 : ZMod q)
      (∀ (ψ1 ψ2 : DirichletCharacter ℂ q) (c : (ZMod q)ˣ),
        (ZMod.val (c : ZMod q) % k = 1 % k) → ψ2 (c : ZMod q) ≠ ψ1 (c : ZMod q) →
        Fhat ψ1 ψ2 = 0) ∧
      ((Finset.univ.filter (fun w : (ZMod q)ˣ =>
          (M : ℤ) ∣ ((s0 : ℤ) * (ZMod.val (w : ZMod q) : ℤ) - (s0b : ℤ)))).card * Nat.totient M =
        Nat.totient q) ∧
      (Nat.totient q ≤ k * Nat.totient M) ∧
      (∀ (ψ1 ψ2 : DirichletCharacter ℂ q),
        ‖Fhat ψ1 ψ2‖ ≤ (k : ℝ) / (Nat.totient q : ℝ))) ∧
    (∀ (q : ℕ) [NeZero q] (Ps B : DirichletCharacter ℂ q → ℂ) (δ MR : ℝ),
      0 < δ → 0 ≤ MR →
      (∀ ψ, ‖Ps ψ‖ ≤ 1) →
      let R : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (fun ψ => δ < ‖Ps ψ‖)
      (∀ ψ ∈ R, ‖B ψ‖ ≤ MR) →
      (1 / (Nat.totient q : ℝ)) * ∑ ψ : DirichletCharacter ℂ q, ‖Ps ψ * B ψ‖ ^ 2 ≤
        δ ^ 2 * ((1 / (Nat.totient q : ℝ)) * ∑ ψ : DirichletCharacter ℂ q, ‖B ψ‖ ^ 2) +
        ((R.card : ℝ) / (Nat.totient q : ℝ)) * MR ^ 2) ∧
    (∀ (q N : ℕ) [NeZero q] (c : ℕ → ℂ) (τ : ℝ),
      1 ≤ N → N ≤ q → 0 < τ →
      let F : DirichletCharacter ℂ q → ℂ := fun ψ =>
        ∑ n ∈ Finset.Icc 1 N, c n * ψ (n : ZMod q)
      let R : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (fun ψ => τ < ‖F ψ‖)
      ((R.card : ℝ) / (Nat.totient q : ℝ)) * τ ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2)) := by
  exact ⟨RapidKernel.kernelPartWith RapidKernel.invar, RapidKernel.splitPart, RapidKernel.parsevalPart⟩
