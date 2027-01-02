-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.CocharInTorus.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 2ec5026efe293a2d8b6f76a5ec2ddbc24e82274b36248903be3aced67d3a5da9.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.TorusLift

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- In a valuation subring `OE` of a field `E` of characteristic `p`, if `ℓ ≠ p` is a prime and
`B ∈ GL_m(OE)` satisfies `B ^ ℓ = 1` and `∀ i j, v (B.val i j - δ_{ij}) < 1`, then `B = 1`. -/
lemma mat_eq_one_of_pow_prime_eq_one_oe
    {E Γ₀ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) {p ℓ m : ℕ} [Fact p.Prime] [CharP E p]
    (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (B : (Matrix (Fin m) (Fin m) E)ˣ)
    (hpow : B ^ ℓ = 1)
    (hlt : ∀ i j : Fin m, v (B.val i j - (1 : Matrix (Fin m) (Fin m) E) i j) < 1) :
    B = 1 := by
  by_contra hne
  let D : Matrix (Fin m) (Fin m) E := B.val - 1
  have hD_ne : ∃ i j : Fin m, D i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (Units.ext (Matrix.ext fun i j => sub_eq_zero.mp (hall i j)))
  obtain ⟨i₀, j₀, hD0⟩ := hD_ne
  obtain ⟨⟨i₁, j₁⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m × Fin m))
    (fun q => v (D q.1 q.2)) ⟨(i₀, j₀), Finset.mem_univ _⟩
  let δ : Γ₀ := v (D i₁ j₁)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hD0))
    (hmax (i₀, j₀) (Finset.mem_univ _))
  have hδ_lt : δ < 1 := hlt i₁ j₁
  have hD_le : ∀ i j, v (D i j) ≤ δ := fun i j => hmax (i, j) (Finset.mem_univ _)
  have hpow_le : ∀ k : ℕ, 1 ≤ k → ∀ i j, v ((D ^ k) i j) ≤ δ ^ k := fun k hk => by
    induction k with
    | zero => omega
    | succ k ih =>
      intro i j
      by_cases hk0 : k = 0
      · subst hk0; simpa using hD_le i j
      rw [pow_succ, pow_succ]
      change v (∑ u : Fin m, (D ^ k) i u * D u j) ≤ δ ^ k * δ
      refine Finset.sum_induction _ (fun x => v x ≤ δ ^ k * δ)
        (fun _ _ ha hb => (Valuation.map_add v _ _).trans (max_le ha hb)) (by simp) fun u _ => ?_
      rw [map_mul]; exact mul_le_mul' (ih (Nat.one_le_iff_ne_zero.mpr hk0) i u) (hD_le u j)
  -- Binomial expansion: `0 = (1 + D)^ℓ - 1 = ℓ • D + ∑_{k=2}^ℓ C(ℓ,k) • D^k`.
  have hB_eq : B.val = 1 + D := by simp [D]
  have hBpow : B.val ^ ℓ = 1 := by
    have := congrArg Units.val hpow; simpa [Units.val_pow_eq_pow_val] using this
  have hbinom : (1 + D) ^ ℓ = ∑ k ∈ Finset.range (ℓ + 1), (Nat.choose ℓ k : E) • D ^ k := by
    have hcomm : Commute D (1 : Matrix (Fin m) (Fin m) E) := Commute.one_right D
    rw [add_comm, hcomm.add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one]
    ext i j
    change (D ^ k * ((Nat.choose ℓ k : ℕ) : Matrix (Fin m) (Fin m) E)) i j = (Nat.choose ℓ k : E) * (D ^ k) i j
    have hmat : ((Nat.choose ℓ k : ℕ) : Matrix (Fin m) (Fin m) E) = (Nat.choose ℓ k : E) • 1 := by
      rw [← nsmul_one, Nat.cast_smul_eq_nsmul]
    rw [hmat, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul]
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  have hsum0 : (ℓ : E) • D + ∑ k ∈ (Finset.range (ℓ + 1)).erase 0 |>.erase 1,
      (Nat.choose ℓ k : E) • D ^ k = 0 := by
    have h1 : (1 + D) ^ ℓ = 1 + (ℓ : E) • D + ∑ k ∈ (Finset.range (ℓ + 1)).erase 0 |>.erase 1,
        (Nat.choose ℓ k : E) • D ^ k := by
      rw [hbinom]
      have h0 : 0 ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (by omega)
      have h1m : 1 ∈ (Finset.range (ℓ + 1)).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1m]
      simp [add_assoc]
    rw [← hB_eq, hBpow] at h1
    exact add_left_cancel (show (1 : Matrix (Fin m) (Fin m) E) + _ = 1 + 0 by rw [add_zero, ← add_assoc, ← h1])
  have hℓD_eq : (ℓ : E) • D i₁ j₁ =
      -(∑ k ∈ (Finset.range (ℓ + 1)).erase 0 |>.erase 1, (Nat.choose ℓ k : E) • D ^ k) i₁ j₁ := by
    have := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i₁ j₁) hsum0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
    exact eq_neg_of_add_eq_zero_left this
  have hnat_le : ∀ n : ℕ, v (n : E) ≤ 1 := fun n => by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one]
      exact (Valuation.map_add v _ _).trans (max_le ih (by simp))
  have hℓ_val : v (ℓ : E) = 1 := by
    have hcop : Nat.Coprime ℓ p := (Nat.coprime_primes hℓ Fact.out).mpr hℓp
    have hinv_ex : ∃ a : ℕ, ((ℓ * a : ℕ) : E) = 1 := by
      let u : (ZMod p)ˣ := ZMod.unitOfCoprime ℓ hcop
      refine ⟨(u⁻¹).val.val, ?_⟩
      have h1 : (ℓ : ZMod p) * ((u⁻¹).val.val : ZMod p) = 1 := by
        have : (u : ZMod p) * (u⁻¹ : ZMod p) = 1 := u.mul_inv
        simpa [u, ZMod.natCast_zmod_val] using this
      let φ : ZMod p →+* E := ZMod.castHom (dvd_refl p) E
      have h2 := congrArg φ h1
      rw [map_mul, map_one, map_natCast, map_natCast] at h2
      rw [Nat.cast_mul]; exact h2
    obtain ⟨a, ha⟩ := hinv_ex
    have hmul : v (ℓ : E) * v (a : E) = 1 := by rw [← map_mul, ← Nat.cast_mul, ha, map_one]
    refine le_antisymm (hnat_le ℓ) ?_
    by_contra hlt1; push Not at hlt1
    have : v (ℓ : E) * v (a : E) < 1 :=
      (mul_le_of_le_one_right zero_le (hnat_le a)).trans_lt hlt1
    rw [hmul] at this; exact lt_irrefl _ this
  have hLHS : v ((ℓ : E) • D i₁ j₁) = δ := by
    change v ((ℓ : E) * D i₁ j₁) = δ; rw [map_mul, hℓ_val, one_mul]
  have hRHS : v (-((∑ k ∈ (Finset.range (ℓ + 1)).erase 0 |>.erase 1, (Nat.choose ℓ k : E) • D ^ k) i₁ j₁)) ≤ δ ^ 2 := by
    rw [Valuation.map_neg, Matrix.sum_apply]
    have hsum_le : ∀ (T : Finset ℕ) (f : ℕ → E), (∀ k ∈ T, v (f k) ≤ δ ^ 2) → v (∑ k ∈ T, f k) ≤ δ ^ 2 := by
      intro T f hf; induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (Valuation.map_add v _ _).trans (max_le (hf a (Finset.mem_insert_self _ _))
          (ih fun k hk => hf k (Finset.mem_insert_of_mem hk)))
    refine hsum_le _ _ fun k hk => ?_
    have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk2 : 2 ≤ k := by omega
    change v ((Nat.choose ℓ k : E) * (D ^ k) i₁ j₁) ≤ δ ^ 2
    rw [map_mul]
    calc v (Nat.choose ℓ k : E) * v ((D ^ k) i₁ j₁)
        ≤ 1 * δ ^ k := mul_le_mul' (hnat_le _) (hpow_le k (by omega) i₁ j₁)
      _ = δ ^ k := one_mul _
      _ ≤ δ ^ 2 := pow_le_pow_right_of_le_one' hδ_lt.le hk2
  have hlt_sq : δ ^ 2 < δ := by
    rw [sq]; exact (mul_lt_mul_of_pos_left hδ_lt hδ_pos).trans_eq (mul_one δ)
  rw [hℓD_eq] at hLHS
  exact (not_le_of_gt hlt_sq) (hLHS ▸ hRHS)

private lemma eq_of_poly_eval_agree_on_inf {E : Type} [Field E]
    {S : Set Eˣ} (hS : S.Infinite) (p1 p2 : Polynomial E)
    (heq : ∀ x ∈ S, p1.eval (x : E) = p2.eval (x : E)) : p1 = p2 := by
  classical
  by_contra hne
  have hfin : ((p1 - p2).roots.toFinset : Set E).Finite := Finset.finite_toSet _
  have hsub : Units.val '' S ⊆ ((p1 - p2).roots.toFinset : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne),
      Polynomial.IsRoot.def, Polynomial.eval_sub, heq x hx, sub_self]
  exact (hS.image (fun _ _ _ _ h => Units.ext h)) (hfin.subset hsub)

private lemma cochar_step4_finish {E : Type} [Field E] [IsAlgClosed E] {p m r₂ : ℕ}
    [Fact p.Prime] [CharP E p]
    (P : (Matrix (Fin m) (Fin m) E)ˣ) (wt : Fin m → ℤ) (w₂ : Fin m → Fin r₂ → ℤ)
    (u : Fin r₂ → ℤ) (D N : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) E)
    (hγ_exp : ∀ s : Eˣ, (s : E) ^ D • (P * diagUnit (fun i => s ^ wt i) * P⁻¹).val =
      1 + ∑ d ∈ Finset.Icc 1 N, ((s : E) - 1) ^ d • B d)
    (hγ'_prime : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → ∀ ζ : Eˣ, ζ ^ ℓ = 1 →
      P * diagUnit (fun i => ζ ^ wt i) * P⁻¹ = torUnit w₂ (fun a => ζ ^ u a))
    (s : Eˣ) :
    P * diagUnit (fun i => s ^ wt i) * P⁻¹ = torUnit w₂ (fun a => s ^ u a) := by
  classical
  let γ : Eˣ → (Matrix (Fin m) (Fin m) E)ˣ := fun x => P * diagUnit (fun i => x ^ wt i) * P⁻¹
  let v_u : Fin m → ℤ := fun i => ∑ a : Fin r₂, u a * w₂ i a
  let D_tot : ℕ := max D (Finset.univ.sup fun i : Fin m => (-v_u i).toNat)
  have hS_inf : Set.Infinite {x : Eˣ | γ x = torUnit w₂ (fun a => x ^ u a)} := by
    have hprimes : Set.Infinite {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ p} :=
      Nat.infinite_setOf_prime.diff (Set.finite_singleton p)
    have hex_ζ : ∀ ℓ : {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ p},
        ∃ ζ : Eˣ, ζ ^ ℓ.1 = 1 ∧ ∀ k : ℕ, (ζ : E) ^ k = 1 ↔ ℓ.1 ∣ k := fun ⟨ℓ, hℓ, hℓp⟩ =>
      exists_prim_root_finSubfield ℓ hℓ.pos ((Nat.coprime_primes hℓ Fact.out).mpr hℓp)
    choose ζOf hζ_pow hζ_ord using hex_ζ
    have hinj : Function.Injective ζOf := fun ⟨ℓ₁, h1, hp1⟩ ⟨ℓ₂, h2, hp2⟩ heq => by
      have hd1 : ℓ₂ ∣ ℓ₁ := (hζ_ord ⟨ℓ₂, h2, hp2⟩ ℓ₁).mp (by
        rw [← heq]; exact congrArg Units.val (hζ_pow ⟨ℓ₁, h1, hp1⟩))
      exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq h2 h1).mp hd1).symm
    haveI : Infinite {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ p} := hprimes.to_subtype
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨⟨ℓ, hℓ, hℓp⟩, rfl⟩
      exact hγ'_prime ℓ hℓ hℓp (ζOf ⟨ℓ, hℓ, hℓp⟩) (hζ_pow ⟨ℓ, hℓ, hℓp⟩))
  apply Units.ext; ext i j
  have hP1 : ∃ p1 : Polynomial E, ∀ x : Eˣ, p1.eval (x : E) = (x : E) ^ D_tot * (γ x).val i j := by
    refine ⟨Polynomial.C ((1 : Matrix (Fin m) (Fin m) E) i j) * Polynomial.X ^ (D_tot - D) +
      ∑ d ∈ Finset.Icc 1 N, Polynomial.C (B d i j) * Polynomial.X ^ (D_tot - D) * (Polynomial.X - 1) ^ d, fun x => ?_⟩
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) (hγ_exp x)
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul] at h
    have hd_eq : D_tot = (D_tot - D) + D := by omega
    conv_rhs => rw [hd_eq, pow_add, mul_assoc]
    rw [h]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      show Polynomial.eval (x : E) (∑ d ∈ Finset.Icc 1 N, Polynomial.C (B d i j) * Polynomial.X ^ (D_tot - D) * (Polynomial.X - 1) ^ d) =
        ∑ d ∈ Finset.Icc 1 N, Polynomial.eval (x : E) (Polynomial.C (B d i j) * Polynomial.X ^ (D_tot - D) * (Polynomial.X - 1) ^ d) from
        map_sum (Polynomial.evalRingHom (x : E)) _ _, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun d _ => by
        rw [show Polynomial.eval (x : E) (Polynomial.C (B d i j) * Polynomial.X ^ (D_tot - D) * (Polynomial.X - 1) ^ d) =
          B d i j * (x : E) ^ (D_tot - D) * ((x : E) - 1) ^ d by
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_sub, Polynomial.eval_one]]; ring
  have hP2 : ∃ p2 : Polynomial E, ∀ x : Eˣ, p2.eval (x : E) = (x : E) ^ D_tot * (torUnit w₂ (fun a => x ^ u a)).val i j := by
    by_cases hij : i = j
    · subst hij
      have hnn : 0 ≤ (D_tot : ℤ) + v_u i := by
        have hle : (-v_u i).toNat ≤ D_tot := (Finset.le_sup (f := fun l : Fin m => (-v_u l).toNat) (Finset.mem_univ i)).trans (le_max_right _ _)
        omega
      refine ⟨Polynomial.X ^ ((D_tot : ℤ) + v_u i).toNat, fun x => ?_⟩
      simp only [Polynomial.eval_pow, Polynomial.eval_X, torUnit, diagUnit, Matrix.diagonal_apply_eq]
      have hprod : ((∏ a : Fin r₂, (x ^ u a) ^ w₂ i a : Eˣ) : E) = (x : E) ^ v_u i := by
        change (Units.coeHom E) (∏ a : Fin r₂, (x ^ u a) ^ w₂ i a) = _
        rw [map_prod (Units.coeHom E)]
        have hz : ∀ (T : Finset (Fin r₂)) (g : Fin r₂ → ℤ), ∏ a ∈ T, (x : E) ^ g a = (x : E) ^ ∑ a ∈ T, g a := by
          intro T g; induction T using Finset.induction_on with
          | empty => simp
          | @insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ x.ne_zero, ih]
        calc ∏ a : Fin r₂, (((x ^ u a) ^ w₂ i a : Eˣ) : E)
            = ∏ a : Fin r₂, (x : E) ^ (u a * w₂ i a) :=
                Finset.prod_congr rfl fun a _ => by
                  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← zpow_mul]
          _ = (x : E) ^ v_u i := hz _ _
      rw [hprod, ← zpow_natCast (x : E) D_tot, ← zpow_add₀ x.ne_zero,
        ← zpow_natCast (x : E) _, Int.toNat_of_nonneg hnn]
    · refine ⟨0, fun x => by simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]⟩
  obtain ⟨p1, hp1⟩ := hP1
  obtain ⟨p2, hp2⟩ := hP2
  have heq_p : p1 = p2 :=
    eq_of_poly_eval_agree_on_inf hS_inf p1 p2 fun x hx => by rw [hp1 x, hp2 x, hx]
  have h1 := hp1 s
  rw [heq_p, hp2 s] at h1
  exact mul_left_cancel₀ (pow_ne_zero D_tot s.ne_zero) h1.symm

/-- Elementary valuation-theoretic proof that a matrix cocharacter `γ : Eˣ → G₂'(E)` commuting with
`𝒯₂` whose integral points reduce into `𝒯₂(k)` MUST already lie in `𝒯₂`! -/
theorem cocharacter_in_T2_of_red
    {E Γ₀ k : Type} [Field E] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀]
    [Field k] [Infinite k] {p m r₂ : ℕ} [Fact p.Prime] [CharP E p]
    (v : Valuation E Γ₀) (red : v.valuationSubring →+* k)
    (hred_ker : ∀ x : v.valuationSubring, red x = 0 ↔ v x.val < 1)
    (hred_surj : Function.Surjective red)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hspan_w₂ : ∀ y : Fin r₂ → ℤ, ∃ c : Fin m → ℤ, ∀ a : Fin r₂, y a = ∑ i : Fin m, c i * w₂ i a)
    (hred_mem : ∀ g ∈ G₂', (hle : ∀ i j, v (g.val i j) ≤ 1) → (∀ i j, v (g.inv i j) ≤ 1) →
      (∀ t : Fin r₂ → Eˣ, Commute g.val (torUnit w₂ t).val) →
      ∃ s : Fin r₂ → kˣ, ∀ i j,
        red ⟨g.val i j, hle i j⟩ = (torUnit w₂ s).val i j)
    (P : (Matrix (Fin m) (Fin m) E)ˣ) (wt : Fin m → ℤ)
    (hγ_mem : ∀ s : Eˣ, P * diagUnit (fun i => s ^ wt i) * P⁻¹ ∈ G₂')
    (hγ_comm : ∀ s : Eˣ, ∀ t : Fin r₂ → Eˣ,
      Commute (P * diagUnit (fun i => s ^ wt i) * P⁻¹).val (torUnit w₂ t).val) :
    ∃ u : Fin r₂ → ℤ, ∀ s : Eˣ,
      P * diagUnit (fun i => s ^ wt i) * P⁻¹ = torUnit w₂ (fun a => s ^ u a) := by
  classical
  let γ : Eˣ → (Matrix (Fin m) (Fin m) E)ˣ := fun s => P * diagUnit (fun i => s ^ wt i) * P⁻¹
  let D : ℕ := Finset.univ.sup fun i : Fin m => (-wt i).toNat
  have hD_nn : ∀ i : Fin m, 0 ≤ wt i + (D : ℤ) := fun i => by
    have hle : (-wt i).toNat ≤ D := Finset.le_sup (f := fun j : Fin m => (-wt j).toNat) (Finset.mem_univ i)
    omega
  let e : Fin m → ℕ := fun i => (wt i + (D : ℤ)).toNat
  let N : ℕ := Finset.univ.sup e
  have he_eq : ∀ i : Fin m, (e i : ℤ) = wt i + (D : ℤ) := fun i => Int.toNat_of_nonneg (hD_nn i)
  -- Express `s^D • γ(s) = 1 + ∑_{d=1}^N (s - 1)^d • B d`!
  let E_mat : Fin m → Matrix (Fin m) (Fin m) E := fun i =>
    P.val * Matrix.diagonal (fun j => if j = i then (1 : E) else 0) * P.inv
  let B : ℕ → Matrix (Fin m) (Fin m) E := fun d =>
    ∑ i : Fin m, (Nat.choose (e i) d : E) • E_mat i
  have hγ_exp : ∀ s : Eˣ, ((s : E) ^ D) • (γ s).val =
      1 + ∑ d ∈ Finset.Icc 1 N, ((s : E) - 1) ^ d • B d := fun s => by
    have hL : ((s : E) ^ D) • (γ s).val =
        ∑ i : Fin m, (s : E) ^ (e i) • E_mat i := by
      have hdiag : ((s : E) ^ D) • (diagUnit (fun i => s ^ wt i)).val =
          ∑ i : Fin m, (s : E) ^ (e i) • Matrix.diagonal (fun j => if j = i then (1 : E) else 0) := by
        ext u w
        rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        change (s : E) ^ D * Matrix.diagonal (fun i => ((s ^ wt i : Eˣ) : E)) u w = _
        by_cases huw : u = w
        · subst huw
          rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single u]
          · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, ite_true, mul_one]
            rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast (s : E) D, ← zpow_add₀ s.ne_zero, ← zpow_natCast (s : E) (e u)]
            congr 1; rw [he_eq u]; ring
          · intro i _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_univ u)).elim
        · rw [Matrix.diagonal_apply_ne _ huw, mul_zero]
          symm; exact Finset.sum_eq_zero fun i _ => by simp [Matrix.diagonal_apply_ne _ huw]
      change ((s : E) ^ D) • (P.val * (diagUnit (fun i => s ^ wt i)).val * P.inv) = _
      have hpull : ((s : E) ^ D) • (P.val * (diagUnit (fun i => s ^ wt i)).val * P.inv) =
          P.val * (((s : E) ^ D) • (diagUnit (fun i => s ^ wt i)).val) * P.inv := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hpull, hdiag, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp [E_mat, Matrix.mul_smul, Matrix.smul_mul]
    rw [hL]
    have hbin : ∀ i : Fin m, (s : E) ^ e i =
        1 + ∑ d ∈ Finset.Icc 1 N, (Nat.choose (e i) d : E) * ((s : E) - 1) ^ d := fun i => by
      have h1 : (s : E) ^ e i = (((s : E) - 1) + 1) ^ e i := by ring_nf
      rw [h1, add_pow]
      have hsub : Finset.range (e i + 1) ⊆ insert 0 (Finset.Icc 1 N) := fun d hd => by
        rw [Finset.mem_range] at hd
        by_cases hd0 : d = 0
        · subst hd0; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, ?_⟩)
          exact (by omega : d ≤ e i).trans (Finset.le_sup (f := e) (Finset.mem_univ i))
      rw [Finset.sum_subset hsub (fun d _ hd => by
        rw [Finset.mem_range] at hd
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)]
      rw [Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
      congr 1; exact Finset.sum_congr rfl fun d _ => by ring
    have hsumE : ∑ i : Fin m, E_mat i = 1 := by
      have hdiag1 : ∑ i : Fin m, Matrix.diagonal (fun j => if j = i then (1 : E) else 0) = 1 := by
        ext u w; rw [Matrix.sum_apply]
        by_cases huw : u = w
        · subst huw; rw [Finset.sum_eq_single u]
          · simp
          · intro i _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_univ u)).elim
        · rw [Matrix.one_apply_ne huw]; exact Finset.sum_eq_zero fun i _ => by simp [Matrix.diagonal_apply_ne _ huw]
      dsimp only [E_mat]; rw [← Matrix.sum_mul, ← Matrix.mul_sum, hdiag1, mul_one]; exact P.val_inv
    simp_rw [hbin, add_smul, one_smul, Finset.sum_add_distrib, hsumE]
    congr 1
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [show B d = ∑ i : Fin m, (Nat.choose (e i) d : E) • E_mat i from rfl, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_comm]
  -- Step 1: Prove `∀ d ∈ Icc 1 N, ∀ i j, v (B d i j) ≤ 1`!
  have hB_le : ∀ d ∈ Finset.Icc 1 N, ∀ i j : Fin m, v (B d i j) ≤ 1 := by
    by_contra hnot; push Not at hnot
    -- Find `d₀ ∈ Icc 1 N`, `(i₀, j₀)`, and `t₀ ∈ Eˣ` with `v t₀ < 1` minimizing `v t₀`!
    let cand : Finset (ℕ × Fin m × Fin m) :=
      ((Finset.Icc 1 N) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun q => 1 < v (B q.1 q.2.1 q.2.2)
    have hcand_ne : cand.Nonempty := by
      obtain ⟨d, hd, i, j, hij⟩ := hnot
      exact ⟨(d, i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hij⟩⟩
    have hroot_ex : ∀ q : ℕ × Fin m × Fin m, q ∈ cand →
        ∃ t : Eˣ, v (t : E) ^ q.1 * v (B q.1 q.2.1 q.2.2) = 1 ∧ v (t : E) < 1 := fun q hq => by
      have hd1 : 1 ≤ q.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).1
      have hgt : 1 < v (B q.1 q.2.1 q.2.2) := (Finset.mem_filter.mp hq).2
      have hne0 : B q.1 q.2.1 q.2.2 ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hgt; exact not_lt_of_ge zero_le hgt
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (B q.1 q.2.1 q.2.2)⁻¹ (by omega : 0 < q.1)
      have ht0 : t ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by omega)] at ht; exact inv_ne_zero hne0 ht.symm
      refine ⟨Units.mk0 t ht0, ?_, ?_⟩
      · change v t ^ q.1 * v (B q.1 q.2.1 q.2.2) = 1
        rw [← map_pow, ht, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff v).mpr hne0)]
      · by_contra hge; push Not at hge
        have h1 : 1 ≤ v t ^ q.1 := one_le_pow₀ hge
        have h2 : 1 < v t ^ q.1 * v (B q.1 q.2.1 q.2.2) := by
          calc (1 : Γ₀) < v (B q.1 q.2.1 q.2.2) := hgt
            _ = 1 * v (B q.1 q.2.1 q.2.2) := (one_mul _).symm
            _ ≤ v t ^ q.1 * v (B q.1 q.2.1 q.2.2) := mul_le_mul_of_nonneg_right h1 zero_le
        have h3 : v t ^ q.1 * v (B q.1 q.2.1 q.2.2) = 1 := by
          rw [← map_pow, ht, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff v).mpr hne0)]
        rw [h3] at h2; exact lt_irrefl _ h2
    choose tOf htOf_eq htOf_lt using fun q : cand => hroot_ex q.1 q.2
    obtain ⟨q₀, _, hq₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset cand)
      (fun q => v (tOf q : E)) (let ⟨q, hq⟩ := hcand_ne; ⟨⟨q, hq⟩, Finset.mem_univ _⟩)
    let t₀ : Eˣ := tOf q₀
    have ht₀_lt : v (t₀ : E) < 1 := htOf_lt q₀
    have hbd_all : ∀ d ∈ Finset.Icc 1 N, ∀ i j : Fin m, v (t₀ : E) ^ d * v (B d i j) ≤ 1 := by
      intro d hd i j
      by_cases hgt : 1 < v (B d i j)
      · let q : cand := ⟨(d, i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hgt⟩⟩
        have hle : v (t₀ : E) ≤ v (tOf q : E) := hq₀_min q (Finset.mem_univ _)
        have hpow : ∀ k : ℕ, v (t₀ : E) ^ k ≤ v (tOf q : E) ^ k := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih hle
        exact (mul_le_mul_of_nonneg_right (hpow d) zero_le).trans_eq (htOf_eq q)
      · push Not at hgt
        exact (mul_le_of_le_one_left zero_le (pow_le_one' ht₀_lt.le d)).trans hgt
    -- Evaluate `γ(1 + t₀ * c)` for every `c ∈ OE`: it lies in `G₂' ∩ GL_m(OE)`!
    let coeffMat : ℕ → Matrix (Fin m) (Fin m) k := fun d =>
      Matrix.of fun i j => if hd : d ∈ Finset.Icc 1 N then
        red ⟨(t₀ : E) ^ d * B d i j, by
          change v ((t₀ : E) ^ d * B d i j) ≤ 1; rw [map_mul, map_pow]; exact hbd_all d hd i j⟩
      else 0
    have hvan_k : ∀ cb : k, ∑ d ∈ Finset.Icc 1 N, cb ^ d • coeffMat d = 0 := fun cb => by
      obtain ⟨c, hc⟩ := hred_surj cb
      have hv1tc : v (1 + (t₀ : E) * c.val) = 1 := by
        have hlt : v ((t₀ : E) * c.val) < v (1 : E) := by
          rw [map_mul, map_one]; exact (mul_le_of_le_one_right zero_le c.2).trans_lt ht₀_lt
        have h := Valuation.map_add_of_distinct_val v (x := 1) (y := (t₀ : E) * c.val) (ne_of_gt hlt)
        rw [max_eq_left (le_of_lt hlt), map_one] at h
        exact h
      have hne1tc : 1 + (t₀ : E) * c.val ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hv1tc; exact zero_ne_one hv1tc
      let s : Eˣ := Units.mk0 (1 + (t₀ : E) * c.val) hne1tc
      have hsinv_v : v (s⁻¹ : E) ≤ 1 := by
        change v (1 + (t₀ : E) * c.val)⁻¹ ≤ 1; rw [map_inv₀, hv1tc, inv_one]
      have hsub_s : (s : E) - 1 = (t₀ : E) * c.val := by change 1 + (t₀ : E) * c.val - 1 = _; ring
      have hsD_v : v ((s : E) ^ D) = 1 := by
        rw [map_pow, show (s : E) = 1 + (t₀ : E) * c.val from rfl, hv1tc, one_pow]
      have hsD_red : red ⟨(s : E) ^ D, le_of_eq hsD_v⟩ = 1 := by
        have h1 : red ⟨(s : E) - 1, by
            change v ((s : E) - 1) ≤ 1; rw [hsub_s, map_mul]
            exact (mul_le_of_le_one_right zero_le c.2).trans ht₀_lt.le⟩ = 0 :=
          (hred_ker _).mpr (by
            change v ((s : E) - 1) < 1; rw [hsub_s, map_mul]
            exact (mul_le_of_le_one_right zero_le c.2).trans_lt ht₀_lt)
        have h2 : red ⟨(s : E), le_of_eq hv1tc⟩ = 1 := by
          have : (⟨(s : E) - 1, _⟩ : v.valuationSubring) = ⟨(s : E), le_of_eq hv1tc⟩ - 1 := Subtype.ext rfl
          rw [this, map_sub, map_one, sub_eq_zero] at h1; exact h1
        have h3 : (⟨(s : E) ^ D, le_of_eq hsD_v⟩ : v.valuationSubring) = ⟨(s : E), le_of_eq hv1tc⟩ ^ D := Subtype.ext rfl
        rw [h3, map_pow, h2, one_pow]
      have hγ_le : ∀ i j : Fin m, v ((γ s).val i j) ≤ 1 := fun i j => by
        have heq : (s : E) ^ D * (γ s).val i j =
            (1 : Matrix (Fin m) (Fin m) E) i j + ∑ d ∈ Finset.Icc 1 N, ((s : E) - 1) ^ d * B d i j := by
          have := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) (hγ_exp s)
          simpa [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul] using this
        have hleR : v ((s : E) ^ D * (γ s).val i j) ≤ 1 := by
          rw [heq]
          refine (Valuation.map_add v _ _).trans (max_le (by
            by_cases hij : i = j <;> simp [Matrix.one_apply, hij]) ?_)
          refine Finset.sum_induction _ (fun x => v x ≤ 1)
            (fun _ _ ha hb => (Valuation.map_add v _ _).trans (max_le ha hb)) (by simp) fun d hd => ?_
          rw [hsub_s, mul_pow, mul_assoc, map_mul, map_mul, map_pow, mul_left_comm]
          exact mul_le_one' (by rw [map_pow]; exact pow_le_one' c.2 d) (hbd_all d hd i j)
        rwa [map_mul, hsD_v, one_mul] at hleR
      have hγinv_le : ∀ i j : Fin m, v ((γ s).inv i j) ≤ 1 := fun i j => by
        -- `γ(s)⁻¹ = γ(s⁻¹)` and `s⁻¹ - 1 = -t₀ * c * s⁻¹` has `v(s⁻¹ - 1) ≤ v(t₀)`!
        have hinv_eq : (γ s)⁻¹ = γ s⁻¹ := by
          dsimp only [γ]; rw [mul_inv_rev, mul_inv_rev, inv_inv]
          have hd : (diagUnit (fun i => s ^ wt i))⁻¹ = diagUnit (fun i => s⁻¹ ^ wt i) := by
            apply Units.ext; ext u w
            change Matrix.diagonal (fun i => ((s ^ wt i)⁻¹ : Eˣ).val) u w =
              Matrix.diagonal (fun i => (s⁻¹ ^ wt i : Eˣ).val) u w
            by_cases h : u = w
            · subst h; simp [inv_zpow]
            · simp [Matrix.diagonal_apply_ne _ h]
          simp [hd, mul_assoc]
        have hsub_inv : (s⁻¹ : E) - 1 = -((t₀ : E) * c.val * (s⁻¹ : E)) := by
          have hs0 : (s : E) ≠ 0 := s.ne_zero
          field_simp [hs0]
          change 1 - (1 + (t₀ : E) * c.val) = -((t₀ : E) * c.val)
          ring
        have hsDinv_v : v ((s⁻¹ : E) ^ D) = 1 := by
          have hsiv : v (s⁻¹ : E) = 1 := by change v (s : E)⁻¹ = 1; rw [map_inv₀, show (s : E) = 1 + (t₀ : E) * c.val from rfl, hv1tc, inv_one]
          rw [map_pow, hsiv, one_pow]
        have heq : (s⁻¹ : E) ^ D * (γ s⁻¹).val i j =
            (1 : Matrix (Fin m) (Fin m) E) i j + ∑ d ∈ Finset.Icc 1 N, ((s⁻¹ : E) - 1) ^ d * B d i j := by
          have := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) (hγ_exp s⁻¹)
          simpa [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul] using this
        have hleR : v ((s⁻¹ : E) ^ D * (γ s⁻¹).val i j) ≤ 1 := by
          rw [heq]
          refine (Valuation.map_add v _ _).trans (max_le (by
            by_cases hij : i = j <;> simp [Matrix.one_apply, hij]) ?_)
          refine Finset.sum_induction _ (fun x => v x ≤ 1)
            (fun _ _ ha hb => (Valuation.map_add v _ _).trans (max_le ha hb)) (by simp) fun d hd => ?_
          rw [hsub_inv, neg_pow, map_mul, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
          have h1 : v ((t₀ : E) * c.val * (s⁻¹ : E)) ≤ v (t₀ : E) := by
            rw [map_mul, map_mul]
            exact (mul_le_of_le_one_right zero_le hsinv_v).trans (mul_le_of_le_one_right zero_le c.2)
          rw [map_pow]
          have hp : ∀ k : ℕ, v ((t₀ : E) * c.val * (s⁻¹ : E)) ^ k ≤ v (t₀ : E) ^ k := fun k => by
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih h1
          exact (mul_le_mul_of_nonneg_right (hp d) zero_le).trans (hbd_all d hd i j)
        have hγs_inv : (γ s).inv = (γ s⁻¹).val := congrArg Units.val hinv_eq
        rw [hγs_inv]; rwa [map_mul, hsDinv_v, one_mul] at hleR
      obtain ⟨r_s, hr_s⟩ := hred_mem (γ s) (hγ_mem s) hγ_le hγinv_le (hγ_comm s)
      -- Every diagonal entry of `torUnit w₂ r_s` equals `1` because charpoly `(γ s) ≡ (X - 1)^m`!
      have htor_eq_one : (torUnit w₂ r_s).val = 1 := by
        let M_OE : Matrix (Fin m) (Fin m) v.valuationSubring := Matrix.of fun i j => ⟨(γ s).val i j, hγ_le i j⟩
        have hM_red : red.mapMatrix M_OE = (torUnit w₂ r_s).val := Matrix.ext fun i j => hr_s i j
        have hP_char : (M_OE.charpoly).map v.valuationSubring.subtype = ((γ s).val).charpoly := by
          rw [← Matrix.charpoly_map]; rfl
        have hdiag_char : ((γ s).val).charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C ((s : E) ^ wt i)) := by
          have heq : (γ s).val = P.val * (diagUnit (fun i => s ^ wt i)).val * P.inv := rfl
          rw [heq]
          have hsim : (P.val * (diagUnit (fun i => s ^ wt i)).val * P.inv).charpoly =
              ((diagUnit (fun i => s ^ wt i)).val).charpoly := by
            rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm P.val _, Matrix.mul_assoc, P.inv_val, mul_one]
          rw [hsim]
          have hd := Matrix.charpoly_diagonal (fun i => ((s ^ wt i : Eˣ) : E))
          refine hd.trans (Finset.prod_congr rfl fun i _ => ?_)
          rw [Units.val_zpow_eq_zpow_val]
        have hprod_OE : M_OE.charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C ⟨(s : E) ^ wt i, by
          change v ((s : E) ^ wt i) ≤ 1
          rw [map_zpow₀, show (s : E) = 1 + (t₀ : E) * c.val from rfl, hv1tc, one_zpow]⟩) := by
          apply Polynomial.map_injective v.valuationSubring.subtype Subtype.val_injective
          rw [hP_char, hdiag_char, Polynomial.map_prod]
          refine Finset.prod_congr rfl fun i _ => by simp
        have hred_char : ((torUnit w₂ r_s).val).charpoly = (Polynomial.X - 1) ^ m := by
          rw [← hM_red, show (red.mapMatrix M_OE).charpoly = M_OE.charpoly.map red from
            Matrix.charpoly_map M_OE red, hprod_OE, Polynomial.map_prod]
          have hs_red1 : ∀ i : Fin m, red ⟨(s : E) ^ wt i, le_of_eq (by
              change v ((s : E) ^ wt i) = 1
              rw [map_zpow₀, show (s : E) = 1 + (t₀ : E) * c.val from rfl, hv1tc, one_zpow])⟩ = 1 := fun i => by
            have hs1 : red ⟨(s : E), le_of_eq hv1tc⟩ = 1 := by
              have h1 : red ⟨(s : E) - 1, by
                  change v ((s : E) - 1) ≤ 1; rw [hsub_s, map_mul]
                  exact (mul_le_of_le_one_right zero_le c.2).trans ht₀_lt.le⟩ = 0 :=
                (hred_ker _).mpr (by
                  change v ((s : E) - 1) < 1; rw [hsub_s, map_mul]
                  exact (mul_le_of_le_one_right zero_le c.2).trans_lt ht₀_lt)
              have : (⟨(s : E) - 1, _⟩ : v.valuationSubring) = ⟨(s : E), le_of_eq hv1tc⟩ - 1 := Subtype.ext rfl
              rw [this, map_sub, map_one, sub_eq_zero] at h1; exact h1
            have hsinv_le1 : v (s⁻¹ : E) ≤ 1 := by
              change v (s : E)⁻¹ ≤ 1; rw [map_inv₀, show (s : E) = 1 + (t₀ : E) * c.val from rfl, hv1tc, inv_one]
            have hsu : (⟨(s : E), le_of_eq hv1tc⟩ : v.valuationSubring) *
                ⟨(s⁻¹ : E), hsinv_le1⟩ = 1 :=
              Subtype.ext (mul_inv_cancel₀ s.ne_zero)
            let su : v.valuationSubringˣ := ⟨⟨(s : E), le_of_eq hv1tc⟩, ⟨(s⁻¹ : E), hsinv_le1⟩,
              hsu, Subtype.ext (inv_mul_cancel₀ s.ne_zero)⟩
            have hru : Units.map red.toMonoidHom su = 1 := Units.ext hs1
            let toE : v.valuationSubringˣ →* Eˣ := Units.map v.valuationSubring.subtype.toMonoidHom
            have hsuE : toE su = s := Units.ext rfl
            have hpow_u : (⟨(s : E) ^ wt i, le_of_eq (by
                change v ((s : E) ^ wt i) = 1
                rw [map_zpow₀, show (s : E) = 1 + (t₀ : E) * c.val from rfl, hv1tc, one_zpow])⟩ : v.valuationSubring) =
                (su ^ wt i).val :=
              Subtype.ext (by
                change (s : E) ^ wt i = (toE (su ^ wt i)).val
                rw [map_zpow, hsuE, Units.val_zpow_eq_zpow_val])
            exact (congrArg red hpow_u).trans (by
              change (Units.map red.toMonoidHom (su ^ wt i)).val = 1
              rw [map_zpow, hru, one_zpow]; rfl)
          simp_rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hs_red1, map_one]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have htor_char : ((torUnit w₂ r_s).val).charpoly =
            ∏ i : Fin m, (Polynomial.X - Polynomial.C ((torUnit w₂ r_s).val i i)) := by
          simpa [torUnit, diagUnit] using Matrix.charpoly_diagonal (fun i => ((∏ a : Fin r₂, r_s a ^ w₂ i a : kˣ) : k))
        rw [htor_char] at hred_char
        ext i j
        by_cases hij : i = j
        · subst hij
          have hev := congrArg (Polynomial.eval ((torUnit w₂ r_s).val i i)) hred_char
          have hL0 : Polynomial.eval ((torUnit w₂ r_s).val i i)
              (∏ u : Fin m, (Polynomial.X - Polynomial.C ((torUnit w₂ r_s).val u u))) = 0 := by
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
          rw [hL0, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hev
          have hsub0 : (torUnit w₂ r_s).val i i - 1 = 0 :=
            (pow_eq_zero_iff (fun h0 : m = 0 => (h0 ▸ i).elim0)).mp (by
              simpa [Matrix.diagonal_apply_eq] using hev.symm)
          exact sub_eq_zero.mp (by simpa [Matrix.one_apply_eq] using hsub0)
        · simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      -- Thus `red (s^D * γ(s) - 1) = 0`, giving `∑ c̄^d • coeffMat d = 0`!
      ext i j
      have hdiff_le_s : v ((s : E) ^ D * (γ s).val i j - (1 : Matrix (Fin m) (Fin m) E) i j) ≤ 1 :=
        (Valuation.map_sub v _ _).trans (max_le (by rw [map_mul, hsD_v, one_mul]; exact hγ_le i j) (by
          by_cases hij : i = j
          · subst hij; rw [Matrix.one_apply_eq, map_one]
          · rw [Matrix.one_apply_ne hij, map_zero]; exact zero_le))
      have h0 : red ⟨(s : E) ^ D * (γ s).val i j - (1 : Matrix (Fin m) (Fin m) E) i j, hdiff_le_s⟩ = 0 := by
        have hsub_eq : (⟨(s : E) ^ D * (γ s).val i j - (1 : Matrix (Fin m) (Fin m) E) i j, hdiff_le_s⟩ : v.valuationSubring) =
            ⟨(s : E) ^ D, le_of_eq hsD_v⟩ * ⟨(γ s).val i j, hγ_le i j⟩ -
            ⟨(1 : Matrix (Fin m) (Fin m) E) i j, by
              by_cases hij : i = j
              · subst hij; simp [Matrix.one_apply]
              · simp [Matrix.one_apply, hij]⟩ :=
          Subtype.ext rfl
        rw [hsub_eq, map_sub, map_mul, hsD_red, one_mul, hr_s i j, htor_eq_one]
        by_cases hij : i = j
        · subst hij; simp only [Matrix.one_apply_eq]
          rw [show (⟨(1 : E), _⟩ : v.valuationSubring) = 1 from rfl, map_one, sub_self]
        · simp only [Matrix.one_apply_ne hij]
          rw [show (⟨(0 : E), v.valuationSubring.zero_mem⟩ : v.valuationSubring) = 0 from rfl, map_zero, sub_self]
      have hsum_eq : (⟨(s : E) ^ D * (γ s).val i j - (1 : Matrix (Fin m) (Fin m) E) i j, hdiff_le_s⟩ : v.valuationSubring) =
          ∑ d ∈ (Finset.Icc 1 N).attach, c ^ d.1 * ⟨(t₀ : E) ^ d.1 * B d.1 i j, by
            change v ((t₀ : E) ^ d.1 * B d.1 i j) ≤ 1; rw [map_mul, map_pow]; exact hbd_all d.1 d.2 i j⟩ := by
        apply Subtype.ext
        have := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) (hγ_exp s)
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul] at this
        have hR : (∑ d ∈ (Finset.Icc 1 N).attach, c ^ d.1 * ⟨(t₀ : E) ^ d.1 * B d.1 i j, by
              change v ((t₀ : E) ^ d.1 * B d.1 i j) ≤ 1; rw [map_mul, map_pow]; exact hbd_all d.1 d.2 i j⟩).val =
            ∑ d ∈ Finset.Icc 1 N, c.val ^ d * ((t₀ : E) ^ d * B d i j) := by
          change v.valuationSubring.subtype.toAddMonoidHom (∑ d ∈ (Finset.Icc 1 N).attach, _) = _
          rw [map_sum]
          exact Finset.sum_attach (Finset.Icc 1 N) (fun d => c.val ^ d * ((t₀ : E) ^ d * B d i j))
        change (s : E) ^ D * (γ s).val i j - (1 : Matrix (Fin m) (Fin m) E) i j = _
        rw [hR, this, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hsub_s, mul_pow]; ring
      rw [hsum_eq, map_sum] at h0
      rw [Matrix.sum_apply, Matrix.zero_apply]
      rw [← Finset.sum_attach (Finset.Icc 1 N)]
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun d _ => ?_
      change cb ^ d.1 * coeffMat d.1 i j = red (c ^ d.1 * _)
      dsimp only [coeffMat]
      rw [Matrix.of_apply, dite_eq_left d.2, map_mul red, map_pow red, hc]
    -- By infinite field `k`, every `coeffMat d` is `0`! Contradiction at `d = q₀.1.1, (i, j) = q₀.1.2`!
    let d₀ : ℕ := q₀.1.1
    let i₀ : Fin m := q₀.1.2.1
    let j₀ : Fin m := q₀.1.2.2
    let p_k : Polynomial k := ∑ d ∈ Finset.Icc 1 N, Polynomial.C (coeffMat d i₀ j₀) * Polynomial.X ^ d
    have hp_zero : ∀ cb : k, p_k.eval cb = 0 := fun cb => by
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) k => M i₀ j₀) (hvan_k cb)
      rw [Matrix.sum_apply, Matrix.zero_apply] at h
      dsimp only [p_k]; change (Polynomial.evalRingHom cb) (∑ d ∈ Finset.Icc 1 N, _) = 0
      rw [map_sum]
      refine Eq.trans ?_ h
      exact Finset.sum_congr rfl fun d _ => by
        change (Polynomial.C (coeffMat d i₀ j₀) * Polynomial.X ^ d).eval cb = cb ^ d * coeffMat d i₀ j₀
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    have hp_eq0 : p_k = 0 := Polynomial.funext fun cb => by rw [hp_zero cb, Polynomial.eval_zero]
    have hd₀_mem : d₀ ∈ Finset.Icc 1 N := (Finset.mem_product.mp (Finset.mem_filter.mp q₀.2).1).1
    have hcoeff0 : coeffMat d₀ i₀ j₀ = 0 := by
      have := congrArg (fun f : Polynomial k => f.coeff d₀) hp_eq0
      rw [Polynomial.coeff_zero] at this
      have hc : p_k.coeff d₀ = coeffMat d₀ i₀ j₀ := by
        dsimp only [p_k]; change (Polynomial.lcoeff k d₀) (∑ d ∈ Finset.Icc 1 N, _) = _
        rw [map_sum, Finset.sum_eq_single d₀]
        · simp [Polynomial.coeff_X_pow]
        · intro d _ hne; simp [Polynomial.coeff_X_pow, hne.symm]
        · intro h; exact (h hd₀_mem).elim
      exact hc.symm.trans this
    have hlt1 : v ((t₀ : E) ^ d₀ * B d₀ i₀ j₀) < 1 :=
      (hred_ker ⟨(t₀ : E) ^ d₀ * B d₀ i₀ j₀, by
        change v ((t₀ : E) ^ d₀ * B d₀ i₀ j₀) ≤ 1; rw [map_mul, map_pow]; exact hbd_all d₀ hd₀_mem i₀ j₀⟩).mp
        (by
          have hcm : coeffMat d₀ i₀ j₀ = red ⟨(t₀ : E) ^ d₀ * B d₀ i₀ j₀, by
              change v ((t₀ : E) ^ d₀ * B d₀ i₀ j₀) ≤ 1; rw [map_mul, map_pow]; exact hbd_all d₀ hd₀_mem i₀ j₀⟩ := by
            dsimp only [coeffMat]
            change (if hd : d₀ ∈ Finset.Icc 1 N then red ⟨(t₀ : E) ^ d₀ * B d₀ i₀ j₀, by
              change v ((t₀ : E) ^ d₀ * B d₀ i₀ j₀) ≤ 1; rw [map_mul, map_pow]; exact hbd_all d₀ hd i₀ j₀⟩ else 0) = _
            exact dite_eq_left hd₀_mem
          exact hcm.symm.trans hcoeff0)
    rw [map_mul, map_pow] at hlt1
    have heq1 : v (t₀ : E) ^ d₀ * v (B d₀ i₀ j₀) = 1 := htOf_eq q₀
    rw [heq1] at hlt1
    exact lt_irrefl 1 hlt1
  -- Step 2: `∀ s ∈ OEˣ`, `γ(s) ∈ G₂' ∩ GL_m(OE)`, so `red (γ s) = torUnit w₂ (r_s)`!
  have hγ_oe : ∀ s : Eˣ, v (s : E) = 1 →
      (∀ i j, v ((γ s).val i j) ≤ 1) ∧ (∀ i j, v ((γ s).inv i j) ≤ 1) := fun s hsv => by
    have hle_pos : ∀ u : Eˣ, v (u : E) = 1 → ∀ i j, v ((γ u).val i j) ≤ 1 := fun u huv i j => by
      have heq : (u : E) ^ D * (γ u).val i j =
          (1 : Matrix (Fin m) (Fin m) E) i j + ∑ d ∈ Finset.Icc 1 N, ((u : E) - 1) ^ d * B d i j := by
        have := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) (hγ_exp u)
        simpa [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul] using this
      have hsub_le : v ((u : E) - 1) ≤ 1 := (Valuation.map_sub v _ _).trans (max_le (le_of_eq huv) (by simp))
      have hleR : v ((u : E) ^ D * (γ u).val i j) ≤ 1 := by
        rw [heq]; refine (Valuation.map_add v _ _).trans (max_le (by by_cases h : i = j <;> simp [Matrix.one_apply, h]) ?_)
        refine Finset.sum_induction _ (fun x => v x ≤ 1)
          (fun _ _ ha hb => (Valuation.map_add v _ _).trans (max_le ha hb)) (by simp) fun d hd => ?_
        rw [map_mul, map_pow]
        exact mul_le_one' (pow_le_one' hsub_le d) (hB_le d hd i j)
      rwa [map_mul, map_pow, huv, one_pow, one_mul] at hleR
    have hinv_eq : (γ s)⁻¹ = γ s⁻¹ := by
      dsimp only [γ]; rw [mul_inv_rev, mul_inv_rev, inv_inv]
      have hd : (diagUnit (fun i => s ^ wt i))⁻¹ = diagUnit (fun i => s⁻¹ ^ wt i) := by
        apply Units.ext; ext u w
        change Matrix.diagonal (fun i => ((s ^ wt i)⁻¹ : Eˣ).val) u w =
          Matrix.diagonal (fun i => (s⁻¹ ^ wt i : Eˣ).val) u w
        by_cases h : u = w
        · subst h; simp [inv_zpow]
        · simp [Matrix.diagonal_apply_ne _ h]
      simp [hd, mul_assoc]
    refine ⟨hle_pos s hsv, fun i j => ?_⟩
    rw [show (γ s).inv = (γ s⁻¹).val from congrArg Units.val hinv_eq]
    exact hle_pos s⁻¹ (by rw [show ((s⁻¹ : Eˣ) : E) = (s : E)⁻¹ from Units.val_inv_eq_inv_val s, map_inv₀, hsv, inv_one]) i j
  -- Express `red (γ s)` diagonal entries as `c̄ ^ (er i)` using the 4-line multiplicative poly trick!
  have hred_eq_tor : ∀ (s : Eˣ) (hsv : v (s : E) = 1),
      ∃ r_s : Fin r₂ → kˣ, ∀ i j,
        red ⟨(γ s).val i j, (hγ_oe s hsv).1 i j⟩ = (torUnit w₂ r_s).val i j := fun s hsv =>
    hred_mem (γ s) (hγ_mem s) (hγ_oe s hsv).1 (hγ_oe s hsv).2 (hγ_comm s)
  have hdiag_pow : ∀ i : Fin m, ∃ er : ℤ, ∀ (s : Eˣ) (hsv : v (s : E) = 1),
      red ⟨(γ s).val i i, (hγ_oe s hsv).1 i i⟩ = (red ⟨(s : E), le_of_eq hsv⟩) ^ er := by
    intro i
    let f_poly : Polynomial k :=
      Polynomial.C (red ⟨(1 : Matrix (Fin m) (Fin m) E) i i, by simp [Matrix.one_apply]⟩) +
      ∑ d ∈ Finset.Icc 1 N, Polynomial.C (if hd : d ∈ Finset.Icc 1 N then red ⟨B d i i, hB_le d hd i i⟩ else 0) *
        (Polynomial.X - 1) ^ d
    have hf_ev : ∀ (s : Eˣ) (hsv : v (s : E) = 1),
        f_poly.eval (red ⟨(s : E), le_of_eq hsv⟩) =
          (red ⟨(s : E), le_of_eq hsv⟩) ^ D * red ⟨(γ s).val i i, (hγ_oe s hsv).1 i i⟩ := by
      intro s hsv
      have h1 : (⟨(s : E), le_of_eq hsv⟩ : v.valuationSubring) ^ D *
          ⟨(γ s).val i i, (hγ_oe s hsv).1 i i⟩ =
          ⟨(1 : Matrix (Fin m) (Fin m) E) i i, by simp [Matrix.one_apply]⟩ +
          ∑ d ∈ Finset.Icc 1 N,
            (if hd : d ∈ Finset.Icc 1 N then ⟨B d i i, hB_le d hd i i⟩ else 0) *
            (⟨(s : E), le_of_eq hsv⟩ - 1) ^ d := by
        apply Subtype.ext
        have h := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i i) (hγ_exp s)
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul] at h
        have hR : (∑ d ∈ Finset.Icc 1 N, (if hd : d ∈ Finset.Icc 1 N then (⟨B d i i, hB_le d hd i i⟩ : v.valuationSubring) else 0) *
            (⟨(s : E), le_of_eq hsv⟩ - 1) ^ d).val =
            ∑ d ∈ Finset.Icc 1 N, ((s : E) - 1) ^ d * B d i i := by
          change v.valuationSubring.subtype.toAddMonoidHom (∑ d ∈ Finset.Icc 1 N, _) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [dite_eq_left hd]; change B d i i * ((s : E) - 1) ^ d = _; ring
        change (s : E) ^ D * (γ s).val i i = (1 : Matrix (Fin m) (Fin m) E) i i +
          (∑ d ∈ Finset.Icc 1 N, (if hd : d ∈ Finset.Icc 1 N then (⟨B d i i, hB_le d hd i i⟩ : v.valuationSubring) else 0) *
            (⟨(s : E), le_of_eq hsv⟩ - 1) ^ d).val
        rw [hR]; exact h
      have h2 := congrArg red h1
      rw [map_mul, map_pow, map_add, map_sum] at h2
      rw [h2]
      dsimp only [f_poly]
      rw [Polynomial.eval_add, Polynomial.eval_C]
      congr 1
      have hev_sum : Polynomial.eval (red ⟨(s : E), le_of_eq hsv⟩)
          (∑ d ∈ Finset.Icc 1 N, Polynomial.C (if hd : d ∈ Finset.Icc 1 N then red ⟨B d i i, hB_le d hd i i⟩ else 0) * (Polynomial.X - 1) ^ d) =
          ∑ d ∈ Finset.Icc 1 N, Polynomial.eval (red ⟨(s : E), le_of_eq hsv⟩)
            (Polynomial.C (if hd : d ∈ Finset.Icc 1 N then red ⟨B d i i, hB_le d hd i i⟩ else 0) * (Polynomial.X - 1) ^ d) :=
        map_sum (Polynomial.evalRingHom (red ⟨(s : E), le_of_eq hsv⟩)) _ _
      rw [hev_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdl : 1 ≤ d ∧ d ≤ N := Finset.mem_Icc.mp hd
      rw [dite_eq_left hd, map_mul, map_pow, map_sub, map_one]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      congr 1; congr 1
      split_ifs; rfl
    have hγ_mul : ∀ s₁ s₂ : Eˣ, γ (s₁ * s₂) = γ s₁ * γ s₂ := fun s₁ s₂ => by
      dsimp only [γ]
      have hd : diagUnit (fun j => (s₁ * s₂) ^ wt j) = diagUnit (fun j => s₁ ^ wt j) * diagUnit (fun j => s₂ ^ wt j) := by
        apply Units.ext; ext u w
        change Matrix.diagonal (fun j => ((s₁ * s₂) ^ wt j : Eˣ).val) u w =
          (Matrix.diagonal (fun j => (s₁ ^ wt j : Eˣ).val) * Matrix.diagonal (fun j => (s₂ ^ wt j : Eˣ).val)) u w
        rw [Matrix.diagonal_mul_diagonal]
        by_cases h : u = w
        · subst h; simp [mul_zpow]
        · simp [Matrix.diagonal_apply_ne _ h]
      rw [hd]; group
    have hf_mul : ∀ a b : k, a ≠ 0 → b ≠ 0 → f_poly.eval (a * b) = f_poly.eval a * f_poly.eval b := by
      intro a b ha hb
      obtain ⟨sa, hsa⟩ := hred_surj a
      obtain ⟨sb, hsb⟩ := hred_surj b
      have hv_eq : ∀ (x : v.valuationSubring), red x ≠ 0 → v x.val = 1 := fun x hx =>
        le_antisymm x.2 (by
          by_contra hlt; push Not at hlt
          exact hx ((hred_ker x).mpr hlt))
      have hsa_v : v sa.val = 1 := hv_eq sa (hsa ▸ ha)
      have hsb_v : v sb.val = 1 := hv_eq sb (hsb ▸ hb)
      have hsa_ne : sa.val ≠ 0 := fun h0 => by rw [h0, map_zero] at hsa_v; exact zero_ne_one hsa_v
      have hsb_ne : sb.val ≠ 0 := fun h0 => by rw [h0, map_zero] at hsb_v; exact zero_ne_one hsb_v
      let ua : Eˣ := Units.mk0 sa.val hsa_ne
      let ub : Eˣ := Units.mk0 sb.val hsb_ne
      have huab_v : v ((ua * ub : Eˣ) : E) = 1 := by
        change v (sa.val * sb.val) = 1; rw [map_mul, hsa_v, hsb_v, mul_one]
      have hra : red ⟨(ua : E), le_of_eq hsa_v⟩ = a := hsa
      have hrb : red ⟨(ub : E), le_of_eq hsb_v⟩ = b := hsb
      have hrab : red ⟨((ua * ub : Eˣ) : E), le_of_eq huab_v⟩ = a * b := by
        change red (sa * sb) = a * b; rw [map_mul, hsa, hsb]
      rw [← hrab, ← hra, ← hrb, hf_ev (ua * ub) huab_v, hf_ev ua hsa_v, hf_ev ub hsb_v]
      obtain ⟨ra, hreda⟩ := hred_eq_tor ua hsa_v
      obtain ⟨rb, hredb⟩ := hred_eq_tor ub hsb_v
      have hredab : red ⟨(γ (ua * ub)).val i i, (hγ_oe (ua * ub) huab_v).1 i i⟩ =
          red ⟨(γ ua).val i i, (hγ_oe ua hsa_v).1 i i⟩ * red ⟨(γ ub).val i i, (hγ_oe ub hsb_v).1 i i⟩ := by
        have hmul_val : (⟨(γ (ua * ub)).val i i, (hγ_oe (ua * ub) huab_v).1 i i⟩ : v.valuationSubring) =
            ∑ l : Fin m, ⟨(γ ua).val i l, (hγ_oe ua hsa_v).1 i l⟩ * ⟨(γ ub).val l i, (hγ_oe ub hsb_v).1 l i⟩ := by
          apply Subtype.ext
          change (γ (ua * ub)).val i i = v.valuationSubring.subtype.toAddMonoidHom (∑ l : Fin m, _)
          rw [map_sum, hγ_mul ua ub]
          rfl
        rw [hmul_val, map_sum, Finset.sum_eq_single i]
        · rw [map_mul]
        · intro l _ hne; rw [map_mul, hreda i l]
          simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hne.symm]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hredab, hrab, hra, hrb, mul_pow]; ring
    have hf1 : f_poly.eval 1 = 1 := by
      have h1v : v (1 : E) = 1 := map_one v
      have h1 := hf_ev 1 h1v
      have hγ1 : γ 1 = 1 := by
        dsimp only [γ]
        have : diagUnit (fun j => (1 : Eˣ) ^ wt j) = 1 := by
          apply Units.ext; ext u w; by_cases h : u = w <;> simp [diagUnit, Matrix.diagonal_apply, h]
        rw [this, mul_one, mul_inv_cancel]
      have hL : red ⟨((1 : Eˣ) : E), le_of_eq h1v⟩ = 1 := map_one red
      have hR : red ⟨(γ 1).val i i, (hγ_oe 1 h1v).1 i i⟩ = 1 := by
        have h1e : (γ 1).val i i = (1 : Matrix (Fin m) (Fin m) E) i i := by rw [hγ1]; rfl
        have hsub1 : (⟨(γ 1).val i i, (hγ_oe 1 h1v).1 i i⟩ : v.valuationSubring) = 1 :=
          Subtype.ext (by change (γ 1).val i i = 1; rw [h1e]; simp [Matrix.one_apply])
        rw [hsub1, map_one]
      rw [hL, one_pow, one_mul, hR] at h1; exact h1
    have hf_ne0 : f_poly ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at hf1; exact zero_ne_one hf1
    obtain ⟨a, ha⟩ : ∃ a ∈ f_poly.support, f_poly.coeff a ≠ 0 := by
      have hne : f_poly.support.Nonempty := Polynomial.support_nonempty.mpr hf_ne0
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, Polynomial.mem_support_iff.mp ha⟩
    refine ⟨(a : ℤ) - (D : ℤ), fun s hsv => ?_⟩
    have hpow_eq : ∀ b : k, b ≠ 0 → f_poly.eval b = b ^ a := fun b hb => by
      let q_poly : Polynomial k := f_poly.comp (Polynomial.C b * Polynomial.X) - Polynomial.C (f_poly.eval b) * f_poly
      have hq_zero : q_poly = 0 := by
        refine Polynomial.funext fun x => ?_
        by_cases hx : x = 0
        · subst hx
          simp only [q_poly, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, mul_zero, Polynomial.eval_zero]
          by_cases h1 : ∀ y : k, y ≠ 0 → f_poly.eval y = 1
          · have hc1 : f_poly = 1 := by
              have hX : Polynomial.X * (f_poly - 1) = 0 := Polynomial.funext fun z => by
                by_cases hz : z = 0
                · subst hz; simp
                · rw [Polynomial.eval_mul, Polynomial.eval_sub, h1 z hz, Polynomial.eval_one, sub_self, mul_zero, Polynomial.eval_zero]
              exact sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left Polynomial.X_ne_zero)
            simp [hc1]
          · push Not at h1; obtain ⟨y, hy, hfy⟩ := h1
            have hr0 : Polynomial.X * (f_poly.comp (Polynomial.C y * Polynomial.X) - Polynomial.C (f_poly.eval y) * f_poly) = 0 :=
              Polynomial.funext fun z => by
                by_cases hz : z = 0
                · subst hz; simp
                · simp [hf_mul y z hy hz]
            have h0v := congrArg (Polynomial.eval 0) ((mul_eq_zero.mp hr0).resolve_left Polynomial.X_ne_zero)
            simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X, mul_zero, Polynomial.eval_zero] at h0v
            have hf0' : f_poly.eval 0 = 0 :=
              (mul_eq_zero.mp (by linear_combination h0v : (1 - f_poly.eval y) * f_poly.eval 0 = 0)).resolve_left
                (sub_ne_zero.mpr hfy.symm)
            rw [hf0', mul_zero, sub_self]
        · simp only [q_poly, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
          exact sub_eq_zero.mpr (hf_mul b x hb hx)
      have hc := congrArg (fun f : Polynomial k => f.coeff a) hq_zero
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hc
      have hcomp_c : (f_poly.comp (Polynomial.C b * Polynomial.X)).coeff a = f_poly.coeff a * b ^ a := by
        have hlc : ∀ q : Polynomial k, q.coeff a = Polynomial.lcoeff k a q := fun _ => rfl
        rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, hlc, map_sum, Finset.sum_eq_single a]
        · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, mul_pow, ← Polynomial.C_pow,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
        · intro d _ hne
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, mul_pow, ← Polynomial.C_pow,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne.symm, mul_zero, mul_zero]
        · intro h; exact (h ha.1).elim
      rw [hcomp_c, sub_eq_zero] at hc
      exact (mul_left_cancel₀ ha.2 (hc.trans (mul_comm _ _))).symm
    have hred_ne : red ⟨(s : E), le_of_eq hsv⟩ ≠ 0 := fun h0 =>
      lt_irrefl 1 (hsv ▸ (hred_ker _).mp h0)
    have h1 := hf_ev s hsv
    rw [hpow_eq _ hred_ne] at h1
    have h2 : (red ⟨(s : E), le_of_eq hsv⟩) ^ D * red ⟨(γ s).val i i, (hγ_oe s hsv).1 i i⟩ =
        (red ⟨(s : E), le_of_eq hsv⟩) ^ D * (red ⟨(s : E), le_of_eq hsv⟩) ^ ((a : ℤ) - (D : ℤ)) := by
      rw [← h1, ← zpow_natCast _ D, ← zpow_add₀ hred_ne, add_sub_cancel, zpow_natCast]
    exact mul_left_cancel₀ (pow_ne_zero D hred_ne) h2
  choose er her using hdiag_pow
  -- Use `hspan_w₂` to build `u : Fin r₂ → ℤ` with `red (γ s) = torUnit w₂ (red s ^ u)`!
  have hcol_ex : ∀ a : Fin r₂, ∃ c : Fin m → ℤ, ∀ b : Fin r₂, (if a = b then (1 : ℤ) else 0) = ∑ i : Fin m, c i * w₂ i b :=
    fun a => hspan_w₂ (fun b => if a = b then 1 else 0)
  choose c_dual hc_dual using hcol_ex
  let u : Fin r₂ → ℤ := fun a => ∑ i : Fin m, er i * c_dual a i
  have hred_tor_u : ∀ (s : Eˣ) (hsv : v (s : E) = 1),
      ∀ i j, red ⟨(γ s).val i j, (hγ_oe s hsv).1 i j⟩ =
        (torUnit w₂ (fun a => (Units.mk0 (red ⟨(s : E), le_of_eq hsv⟩)
          (fun h0 => lt_irrefl 1 (hsv ▸ (hred_ker _).mp h0))) ^ u a)).val i j := by
    intro s hsv i j
    obtain ⟨r_s, hr_s⟩ := hred_eq_tor s hsv
    rw [hr_s i j]
    have hs_ne : red ⟨(s : E), le_of_eq hsv⟩ ≠ 0 := fun h0 =>
      lt_irrefl 1 (hsv ▸ (hred_ker _).mp h0)
    let rs_u : kˣ := Units.mk0 (red ⟨(s : E), le_of_eq hsv⟩) hs_ne
    have hr_eq : ∀ a : Fin r₂, r_s a = rs_u ^ u a := fun a => by
      apply Units.ext
      have hprod_i : ∀ l : Fin m, (∏ b : Fin r₂, (r_s b : k) ^ w₂ l b) = (rs_u : k) ^ er l := fun l => by
        have h1 := (hr_s l l).symm.trans (her l s hsv)
        simpa [torUnit, diagUnit, Matrix.diagonal_apply, map_prod (Units.coeHom k),
          Units.val_zpow_eq_zpow_val, rs_u] using h1
      have hzpow_prod : ∀ (S : Finset (Fin m)) (f : Fin m → k) (w : Fin m → ℤ),
          (∀ l ∈ S, f l ≠ 0) → ∏ l ∈ S, f l ^ w l = ∏ l ∈ S, f l ^ w l := fun _ _ _ _ => rfl
      calc (r_s a : k)
          = ∏ b : Fin r₂, (r_s b : k) ^ (if a = b then (1 : ℤ) else 0) := by
              rw [Finset.prod_eq_single a]
              · simp
              · intro b _ hne; simp [hne.symm]
              · intro h; exact (h (Finset.mem_univ a)).elim
        _ = ∏ b : Fin r₂, (r_s b : k) ^ (∑ l : Fin m, c_dual a l * w₂ l b) :=
              Finset.prod_congr rfl fun b _ => by rw [hc_dual a b]
        _ = ∏ b : Fin r₂, ∏ l : Fin m, (r_s b : k) ^ (c_dual a l * w₂ l b) :=
              Finset.prod_congr rfl fun b _ => by
                have hz : ∀ (T : Finset (Fin m)) (g : Fin m → ℤ), (r_s b : k) ^ ∑ l ∈ T, g l = ∏ l ∈ T, (r_s b : k) ^ g l := by
                  intro T g; induction T using Finset.induction_on with
                  | empty => simp
                  | @insert x T hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add₀ (r_s b).ne_zero, ih]
                exact hz _ _
        _ = ∏ l : Fin m, ∏ b : Fin r₂, ((r_s b : k) ^ w₂ l b) ^ c_dual a l := by
              rw [Finset.prod_comm]
              refine Finset.prod_congr rfl fun l _ =>
                Finset.prod_congr rfl fun b _ => by rw [mul_comm, zpow_mul]
        _ = ∏ l : Fin m, (∏ b : Fin r₂, (r_s b : k) ^ w₂ l b) ^ c_dual a l :=
              Finset.prod_congr rfl fun l _ => by
                have hz : ∀ (T : Finset (Fin r₂)) (f : Fin r₂ → k) (e : ℤ),
                    (∏ b ∈ T, f b) ^ e = ∏ b ∈ T, f b ^ e := by
                  intro T f e; induction T using Finset.induction_on with
                  | empty => simp
                  | @insert x T hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_zpow, ih]
                exact (hz Finset.univ (fun b => (r_s b : k) ^ w₂ l b) (c_dual a l)).symm
        _ = ∏ l : Fin m, ((rs_u : k) ^ er l) ^ c_dual a l :=
              Finset.prod_congr rfl fun l _ => by rw [hprod_i l]
        _ = ∏ l : Fin m, (rs_u : k) ^ (er l * c_dual a l) :=
              Finset.prod_congr rfl fun l _ => by rw [← zpow_mul]
        _ = (rs_u : k) ^ u a := by
              have hz : ∀ (T : Finset (Fin m)) (g : Fin m → ℤ), ∏ l ∈ T, (rs_u : k) ^ g l = (rs_u : k) ^ ∑ l ∈ T, g l := by
                intro T g; induction T using Finset.induction_on with
                | empty => simp
                | @insert x T hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add₀ rs_u.ne_zero, ih]
              exact hz _ _
        _ = ((rs_u ^ u a : kˣ) : k) := (Units.val_zpow_eq_zpow_val rs_u (u a)).symm
    exact congrArg (fun r => (torUnit w₂ r).val i j) (funext hr_eq)
  -- Step 3: For every prime `ℓ ≠ p`, `γ(ζ_ℓ) = torUnit w₂ (ζ_ℓ ^ u)` by `mat_eq_one_of_pow_prime_eq_one_oe`!
  let γ' : Eˣ → (Matrix (Fin m) (Fin m) E)ˣ := fun s => γ s * (torUnit w₂ (fun a => s ^ u a))⁻¹
  have hγ'_prime : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → ∀ ζ : Eˣ, ζ ^ ℓ = 1 →
      γ ζ = torUnit w₂ (fun a => ζ ^ u a) := by
    intro ℓ hℓ hℓp ζ hζ
    have hζv : v (ζ : E) = 1 := by
      have hp1 : v (ζ : E) ^ ℓ = 1 := by
        rw [← map_pow, show (ζ : E) ^ ℓ = 1 from congrArg Units.val hζ, map_one]
      rcases lt_trichotomy (v (ζ : E)) 1 with hlt | heq | hgt
      · have hpos : 0 < v (ζ : E) := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr ζ.ne_zero)
        exact absurd hp1 (ne_of_lt (pow_lt_one₀ hpos.le hlt hℓ.ne_zero))
      · exact heq
      · exact absurd hp1 (ne_of_gt (one_lt_pow₀ hgt hℓ.ne_zero))
    have hγ'_pow : γ' ζ ^ ℓ = 1 := by
      have hcomm : Commute (γ ζ) (torUnit w₂ (fun a => ζ ^ u a))⁻¹ := by
        apply Units.ext
        have hc := hγ_comm ζ (fun a => ζ ^ u a)
        have h1 : (γ ζ).val * (torUnit w₂ (fun a => ζ ^ u a)).inv =
            (torUnit w₂ (fun a => ζ ^ u a)).inv * (γ ζ).val := by
          have := congrArg (fun M => (torUnit w₂ (fun a => ζ ^ u a)).inv * M *
            (torUnit w₂ (fun a => ζ ^ u a)).inv) hc.eq
          have h2 : (torUnit w₂ (fun a => ζ ^ u a)).inv * (P.val * (diagUnit (fun i => ζ ^ wt i)).val * P.inv) =
              (P.val * (diagUnit (fun i => ζ ^ wt i)).val * P.inv) * (torUnit w₂ (fun a => ζ ^ u a)).inv := by
            simpa [Matrix.mul_assoc, (torUnit w₂ (fun a => ζ ^ u a)).inv_mul,
              (torUnit w₂ (fun a => ζ ^ u a)).mul_inv] using this
          exact h2.symm
        exact h1
      have hγℓ : γ ζ ^ ℓ = 1 := by
        dsimp only [γ]
        have : ∀ q : ℕ, (P * diagUnit (fun i => ζ ^ wt i) * P⁻¹) ^ q =
            P * diagUnit (fun i => ζ ^ wt i) ^ q * P⁻¹ := fun q => by
          induction q with
          | zero => simp
          | succ q ih => rw [pow_succ, ih, pow_succ]; group
        rw [this ℓ]
        have hdℓ : diagUnit (fun i => ζ ^ wt i) ^ ℓ = 1 := by
          apply Units.ext; ext i j
          rw [Units.val_pow_eq_pow_val]
          change ((Matrix.diagonal fun l => ((ζ ^ wt l : Eˣ) : E)) ^ ℓ) i j =
            (1 : Matrix (Fin m) (Fin m) E) i j
          rw [Matrix.diagonal_pow]
          by_cases h : i = j
          · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            change ((ζ ^ wt i : Eˣ) : E) ^ ℓ = 1
            rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
              zpow_natCast, hζ, one_zpow]; rfl
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
        rw [hdℓ, mul_one, mul_inv_cancel]
      have htℓ : (torUnit w₂ (fun a => ζ ^ u a))⁻¹ ^ ℓ = 1 := by
        rw [inv_pow, inv_eq_one]
        apply Units.ext; ext i j
        rw [Units.val_pow_eq_pow_val]
        change ((Matrix.diagonal fun l => ((∏ a, (ζ ^ u a) ^ w₂ l a : Eˣ) : E)) ^ ℓ) i j =
          (1 : Matrix (Fin m) (Fin m) E) i j
        rw [Matrix.diagonal_pow]
        by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          change ((∏ a, (ζ ^ u a) ^ w₂ i a : Eˣ) : E) ^ ℓ = 1
          rw [← Units.val_pow_eq_pow_val]
          have h1 : ∀ a : Fin r₂, ((ζ ^ u a) ^ w₂ i a) ^ ℓ = 1 := fun a => by
            rw [← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ, one_zpow]
          have hpeq : (∏ a : Fin r₂, (ζ ^ u a) ^ w₂ i a) ^ ℓ = 1 := by
            rw [← Finset.prod_pow]; simp [h1]
          rw [hpeq]; rfl
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      rw [show γ' ζ = γ ζ * (torUnit w₂ (fun a => ζ ^ u a))⁻¹ from rfl, hcomm.mul_pow, hγℓ, htℓ, mul_one]
    have hγ'_lt : ∀ i j, v ((γ' ζ).val i j - (1 : Matrix (Fin m) (Fin m) E) i j) < 1 := by
      intro i j
      have ht_le : ∀ r c, v ((torUnit w₂ (fun a => ζ ^ u a)).inv r c) ≤ 1 := fun r c => by
        by_cases h : r = c
        · subst h; simp [torUnit, diagUnit, Matrix.diagonal_apply, map_prod, map_zpow₀, hζv]
        · simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ h]
      have hdiff_le : v ((γ' ζ).val i j - (1 : Matrix (Fin m) (Fin m) E) i j) ≤ 1 := by
        refine (Valuation.map_sub v _ _).trans (max_le ?_ (by by_cases h : i = j <;> simp [Matrix.one_apply, h]))
        change v (∑ l : Fin m, (γ ζ).val i l * (torUnit w₂ (fun a => ζ ^ u a)).inv l j) ≤ 1
        refine Finset.sum_induction _ (fun x => v x ≤ 1)
          (fun _ _ ha hb => (Valuation.map_add v _ _).trans (max_le ha hb)) (by simp) fun l _ => ?_
        rw [map_mul]; exact mul_le_one' ((hγ_oe ζ hζv).1 i l) (ht_le l j)
      refine (hred_ker ⟨(γ' ζ).val i j - (1 : Matrix (Fin m) (Fin m) E) i j, hdiff_le⟩).mp ?_
      have hsub_eq : (⟨(γ' ζ).val i j - (1 : Matrix (Fin m) (Fin m) E) i j, hdiff_le⟩ : v.valuationSubring) =
          (∑ l : Fin m, ⟨(γ ζ).val i l, (hγ_oe ζ hζv).1 i l⟩ *
            ⟨(torUnit w₂ (fun a => ζ ^ u a)).inv l j, ht_le l j⟩) -
          ⟨(1 : Matrix (Fin m) (Fin m) E) i j, by by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩ := by
        apply Subtype.ext
        change (γ' ζ).val i j - (1 : Matrix (Fin m) (Fin m) E) i j =
          v.valuationSubring.subtype.toAddMonoidHom (∑ l : Fin m, _) - (1 : Matrix (Fin m) (Fin m) E) i j
        rw [map_sum]; rfl
      rw [hsub_eq, map_sub, map_sum]
      have h1 : ∀ l : Fin m, red ⟨(γ ζ).val i l, (hγ_oe ζ hζv).1 i l⟩ =
          (torUnit w₂ (fun a => (Units.mk0 (red ⟨(ζ : E), le_of_eq hζv⟩)
            (fun h0 => lt_irrefl 1 (hζv ▸ (hred_ker _).mp h0))) ^ u a)).val i l :=
        hred_tor_u ζ hζv i
      have hsum_eq : ∑ l : Fin m, red ⟨(γ ζ).val i l, (hγ_oe ζ hζv).1 i l⟩ *
          red ⟨(torUnit w₂ (fun a => ζ ^ u a)).inv l j, ht_le l j⟩ =
          (1 : Matrix (Fin m) (Fin m) k) i j := by
        simp_rw [h1]
        have hinv_red : ∀ l : Fin m, red ⟨(torUnit w₂ (fun a => ζ ^ u a)).inv l j, ht_le l j⟩ =
            (torUnit w₂ (fun a => (Units.mk0 (red ⟨(ζ : E), le_of_eq hζv⟩)
              (fun h0 => lt_irrefl 1 (hζv ▸ (hred_ker _).mp h0))) ^ u a)).inv l j := fun l => by
          by_cases hlj : l = j
          · subst hlj
            simp only [torUnit, diagUnit, Matrix.diagonal_apply_eq]
            let ζu : v.valuationSubringˣ := ⟨⟨(ζ : E), le_of_eq hζv⟩,
              ⟨(ζ⁻¹ : E), by change v (ζ : E)⁻¹ ≤ 1; rw [map_inv₀, hζv, inv_one]⟩,
              Subtype.ext (mul_inv_cancel₀ ζ.ne_zero), Subtype.ext (inv_mul_cancel₀ ζ.ne_zero)⟩
            have hval_u : (⟨((∏ a : Fin r₂, (ζ ^ u a) ^ w₂ l a)⁻¹ : Eˣ).val,
                by simpa [torUnit, diagUnit, Matrix.diagonal_apply_eq] using ht_le l l⟩ : v.valuationSubring) =
                ((∏ a : Fin r₂, (ζu ^ u a) ^ w₂ l a)⁻¹ : v.valuationSubringˣ).val :=
              Subtype.ext (by
                have hζuE : Units.map v.valuationSubring.subtype.toMonoidHom ζu = ζ := Units.ext rfl
                change ((∏ a : Fin r₂, (ζ ^ u a) ^ w₂ l a)⁻¹ : Eˣ).val =
                  (Units.map v.valuationSubring.subtype.toMonoidHom ((∏ a : Fin r₂, (ζu ^ u a) ^ w₂ l a)⁻¹)).val
                congr 1
                rw [map_inv, map_prod]
                congr 1
                refine Finset.prod_congr rfl fun a _ => ?_
                rw [map_zpow, map_zpow, hζuE])
            rw [hval_u]
            change (Units.map red.toMonoidHom ((∏ a : Fin r₂, (ζu ^ u a) ^ w₂ l a)⁻¹)).val = _
            rw [map_inv, map_prod]
            congr 1; congr 1; refine Finset.prod_congr rfl fun a _ => ?_
            rw [map_zpow, map_zpow]; congr 2; exact Units.ext rfl
          · simp only [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hlj]
            exact map_zero red
        have hsum_map : ∑ l : Fin m, red (⟨(γ ζ).val i l, (hγ_oe ζ hζv).1 i l⟩ *
              ⟨(torUnit w₂ (fun a => ζ ^ u a)).inv l j, ht_le l j⟩) =
            ∑ l : Fin m, red ⟨(γ ζ).val i l, (hγ_oe ζ hζv).1 i l⟩ *
              red ⟨(torUnit w₂ (fun a => ζ ^ u a)).inv l j, ht_le l j⟩ :=
          Finset.sum_congr rfl fun l _ => map_mul red _ _
        simp_rw [hinv_red]
        let ru : Fin r₂ → kˣ := fun a => (Units.mk0 (red ⟨(ζ : E), le_of_eq hζv⟩)
          (fun h0 => lt_irrefl 1 (hζv ▸ (hred_ker _).mp h0))) ^ u a
        change ((torUnit w₂ ru).val * (torUnit w₂ ru).inv) i j = _
        rw [show (torUnit w₂ ru).val * (torUnit w₂ ru).inv = 1 from (torUnit w₂ ru).mul_inv]
      rw [show ∑ l : Fin m, red (⟨(γ ζ).val i l, (hγ_oe ζ hζv).1 i l⟩ *
            ⟨(torUnit w₂ (fun a => ζ ^ u a)).inv l j, ht_le l j⟩) =
          ∑ l : Fin m, red ⟨(γ ζ).val i l, (hγ_oe ζ hζv).1 i l⟩ *
            red ⟨(torUnit w₂ (fun a => ζ ^ u a)).inv l j, ht_le l j⟩ from
          Finset.sum_congr rfl fun l _ => map_mul red _ _, hsum_eq]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.one_apply_eq]
        rw [show (⟨(1 : E), v.valuationSubring.one_mem⟩ : v.valuationSubring) = 1 from rfl, map_one, sub_self]
      · simp only [Matrix.one_apply_ne hij]
        rw [show (⟨(0 : E), v.valuationSubring.zero_mem⟩ : v.valuationSubring) = 0 from rfl, map_zero, sub_self]
    have h1 := mat_eq_one_of_pow_prime_eq_one_oe v hℓ hℓp (γ' ζ) hγ'_pow hγ'_lt
    exact eq_of_mul_inv_eq_one h1
  exact ⟨u, fun s => cochar_step4_finish P wt w₂ u D N B hγ_exp hγ'_prime s⟩

/-- Reductivity transfers across a group isomorphism `e : P ≃* G₂` between matrix groups in char `p`! -/
lemma reductive_of_mulEquiv
    {E : Type} [Field E] {p n m : ℕ} [Fact p.Prime] [CharP E p]
    {P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ}
    {G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ}
    (e : P ≃* G₂)
    (hP_red : ∀ N : Subgroup P, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥) :
    ∀ N : Subgroup G₂, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ m = 0) → N = ⊥ := by
  intro N hN hunip
  let N₀ : Subgroup P := N.comap e.toMonoidHom
  have hN₀ : N₀.Normal := hN.comap e.toMonoidHom
  have hpow_char : ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) E), ∀ r : ℕ,
      (M - 1) ^ (p ^ r) = M ^ (p ^ r) - 1 := fun k M r => by
    have h1 : (M - 1) + 1 = M := sub_add_cancel M 1
    have hcomm : Commute (M - 1) (1 : Matrix (Fin k) (Fin k) E) := Commute.one_right _
    have hbin := hcomm.add_pow (p ^ r)
    rw [h1] at hbin
    have hmid : ∑ i ∈ Finset.range (p ^ r + 1), (M - 1) ^ i * 1 ^ (p ^ r - i) * Nat.choose (p ^ r) i =
        (M - 1) ^ (p ^ r) + 1 := by
      have hp_dvd : ∀ i : ℕ, 0 < i → i < p ^ r → (Nat.choose (p ^ r) i : E) = 0 := fun i h0 hi =>
        (CharP.cast_eq_zero_iff E p _).mpr ((Fact.out : p.Prime).dvd_choose_pow h0.ne' hi.ne)
      rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
      · simp [add_comm]
      · intro i hi hne
        have hi_lt : i < p ^ r := Finset.mem_range.mp hi
        have hz : (Nat.choose (p ^ r) i : Matrix (Fin k) (Fin k) E) = 0 := by
          rw [show (Nat.choose (p ^ r) i : Matrix (Fin k) (Fin k) E) =
            (Nat.choose (p ^ r) i : E) • 1 by rw [← nsmul_one, Nat.cast_smul_eq_nsmul],
            hp_dvd i (Nat.pos_of_ne_zero hne) hi_lt, zero_smul]
        simp [mul_assoc, hz]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.pow_pos (Fact.out : p.Prime).pos))).elim
    rw [hmid] at hbin
    exact eq_sub_of_add_eq hbin.symm
  have hN₀_unip : ∀ x ∈ N₀, (x.val.val - 1) ^ n = 0 := fun x hx => by
    have hm : (e x).val.val - 1 |> (· ^ m = 0) := hunip (e x) hx
    let r : ℕ := m
    have hm_le : m ≤ p ^ r := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := m))
      (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le m))
    have hgp : (e x).val.val ^ (p ^ r) = 1 := by
      have h0 : ((e x).val.val - 1) ^ (p ^ r) = 0 := by
        rw [show p ^ r = m + (p ^ r - m) by omega, pow_add, hm, zero_mul]
      rwa [hpow_char m _ r, sub_eq_zero] at h0
    have he_pow : e (x ^ (p ^ r)) = 1 := by
      rw [map_pow]; apply Subtype.ext; apply Units.ext
      simpa [Units.val_pow_eq_pow_val] using hgp
    have hx_pow : x ^ (p ^ r) = 1 := e.injective (by rwa [map_one])
    have hxp : (x.val.val - 1) ^ (p ^ r) = 0 := by
      rw [hpow_char n _ r, sub_eq_zero]
      have := congrArg (fun z : P => z.val.val) hx_pow
      simpa [Units.val_pow_eq_pow_val] using this
    have hdvd : minpoly E (x.val.val - 1) ∣ Polynomial.X ^ (p ^ r) :=
      minpoly.dvd E _ (by simpa [Polynomial.aeval_def] using hxp)
    have hX_pow : ∃ k : ℕ, minpoly E (x.val.val - 1) = Polynomial.X ^ k := by
      have h := (dvd_prime_pow Polynomial.prime_X (p ^ r)).mp hdvd
      obtain ⟨k, _, hassoc⟩ := h
      refine ⟨k, Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral _))
        (Polynomial.monic_X_pow k) hassoc⟩
    obtain ⟨k, hk⟩ := hX_pow
    have hkdvd : minpoly E (x.val.val - 1) ∣ (x.val.val - 1).charpoly :=
      minpoly.dvd E _ (Matrix.aeval_self_charpoly _)
    have hk_le : k ≤ n := by
      have hdeg := Polynomial.natDegree_le_of_dvd hkdvd (Matrix.charpoly_monic _).ne_zero
      rw [hk, Polynomial.natDegree_X_pow, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg
      exact hdeg
    have hpow_k : (x.val.val - 1) ^ k = 0 := by
      have := minpoly.aeval E (x.val.val - 1); rw [hk] at this
      simpa using this
    have hfin_k := congrArg (· * (x.val.val - 1) ^ (n - k)) hpow_k
    rw [zero_mul, ← pow_add, show k + (n - k) = n by omega] at hfin_k
    exact hfin_k
  have hN₀_bot : N₀ = ⊥ := hP_red N₀ hN₀ hN₀_unip
  rw [Subgroup.eq_bot_iff_forall] at hN₀_bot ⊢
  intro g hg
  have hx : e.symm g ∈ N₀ := by change e (e.symm g) ∈ N; rwa [e.apply_symm_apply]
  have h1 := hN₀_bot (e.symm g) hx
  exact (e.apply_symm_apply g).symm.trans (by rw [h1, map_one])

end
end V4UMPA
