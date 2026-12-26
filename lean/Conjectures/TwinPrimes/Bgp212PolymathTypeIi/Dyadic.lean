import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.CorrelationEstimates

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Modified here to specialize the Type II argument to a single divisor window.
Adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186
open Classical in
theorem b212_pair_smooth_bounds
    (T A₀ A₁ E₀ E₁ Csrc ε : ℝ)
    (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r q₀ q₁ q₂ s₁ s₂ a b₁ b₂ : ℕ),
        Squarefree (r * q₀ * q₁ * q₂) →
        Squarefree (r * q₀ * s₁ * s₂) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
        ∀ (ℓ h₁ h₂ : ℤ),
        let P : ℕ := Nat.lcm (r * q₀ * q₁ * q₂) (r * q₀ * s₁ * s₂)
        ∀ (N t₀ : ℝ), (q₀ : ℝ) ≤ N → N ≤ (P : ℝ) ^ Csrc →
        ∀ (ψ : ℝ → ℂ), ContDiff ℝ 1 ψ →
        Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ,
          ‖ψ t‖ ≤ A₀ * (Real.log (2 * (P : ℝ) * N)) ^ E₀ ∧
          ‖deriv ψ t‖ ≤ A₁ * (Real.log (2 * (P : ℝ) * N)) ^ E₁) →
        let Δ : ℤ := h₁ * (s₁ : ℤ) * (s₂ : ℤ) - h₂ * (q₁ : ℤ) * (q₂ : ℤ)
        let g : ℕ := Int.gcd (q₀ : ℤ) ℓ
        let D : ℕ := Int.gcd (r : ℤ) Δ
        let F : ℤ → ℂ := fun n =>
          ψ (((n : ℝ) - t₀) / N) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            (sourceTheta r q₀ 1 q₁ q₂ a b₁ b₂ ℓ n h₁ *
              star (sourceTheta r q₀ 1 s₁ s₂ a b₁ b₂ ℓ n h₂))
        let S : ℂ :=
          ∑ n ∈ Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ), F n
        (∑' n : ℤ, F n) = S ∧
          ‖S‖ ≤ C * (P : ℝ) ^ ε * (g : ℝ) *
            (Real.sqrt ((P / q₀ : ℕ) : ℝ) +
              (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ))) ∧
          ∀ (Y : Set.Ici (1 : ℝ)),
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q₁)) →
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q₂)) →
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * s₁)) →
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * s₂)) →
            ‖S‖ ≤ C * (P : ℝ) ^ ε * (g : ℝ) *
              (Real.sqrt (N / (q₀ : ℝ)) * ((P : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) +
                (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ))) := by
  have hsquarefree_lcm {u v : ℕ} (hu : Squarefree u) (hv : Squarefree v) :
      Squarefree (Nat.lcm u v) := by
    apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hu.ne_zero hv.ne_zero)
    intro p
    rw [Nat.factorization_lcm hu.ne_zero hv.ne_zero, Finsupp.sup_apply]
    exact max_le (hu.natFactorization_le_one p) (hv.natFactorization_le_one p)
  have hunit_cast (d m : ℕ) (hd : d ∣ m) (n : ℤ)
      (hn : IsUnit (n : ZMod m)) : IsUnit (n : ZMod d) := by
    simpa only [map_intCast] using hn.map (ZMod.castHom hd (ZMod d))
  have hunit_lcm (d e : ℕ) (n : ℤ) :
      IsUnit (n : ZMod (Nat.lcm d e)) ↔
        IsUnit (n : ZMod d) ∧ IsUnit (n : ZMod e) := by
    constructor
    · intro hn
      exact ⟨hunit_cast d _ (Nat.dvd_lcm_left d e) n hn,
        hunit_cast e _ (Nat.dvd_lcm_right d e) n hn⟩
    · rintro ⟨hd, he⟩
      apply (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr
      have hp := ((ZMod.isUnit_intCast_iff_isCoprime _ _).mp hd).mul_left
        ((ZMod.isUnit_intCast_iff_isCoprime _ _).mp he)
      apply hp.of_isCoprime_of_dvd_left
      exact_mod_cast Nat.lcm_dvd_mul d e
  have hchar_inflate (d m : ℕ) [NeZero d] [NeZero m]
      (hd : d ∣ m) (z : ZMod m) :
      ZMod.stdAddChar (ZMod.castHom hd (ZMod d) z) =
        ZMod.stdAddChar (((m / d : ℕ) : ZMod m) * z) := by
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
    rw [map_intCast, ← Int.cast_natCast (m / d), ← Int.cast_mul,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_div_charZero hd]
    field_simp [NeZero.ne (d : ℂ), NeZero.ne (m : ℂ)]
  have hphase_inflate (d m : ℕ) [NeZero d] [NeZero m]
      (hd : d ∣ m) (c : ZMod d) (n : ℤ) (hn : IsUnit (n : ZMod m)) :
      reciprocalUnitPhase d c (n : ZMod d) =
        ZMod.stdAddChar (((m / d : ℕ) : ZMod m) *
          (c.val : ZMod m) * (n : ZMod m)⁻¹) := by
    have hnd := hunit_cast d m hd n hn
    let π := ZMod.castHom hd (ZMod d)
    have hinv : π ((n : ZMod m)⁻¹) = (n : ZMod d)⁻¹ := by
      symm
      apply ZMod.inv_eq_of_mul_eq_one
      rw [← map_intCast π n, ← map_mul, ZMod.mul_inv_of_unit _ hn, map_one]
    have hc : π (c.val : ZMod m) = c := by
      simp only [map_natCast, ZMod.natCast_zmod_val]
    rw [reciprocalUnitPhase, ite_eq_left hnd]
    calc
      _ = ZMod.stdAddChar (π ((c.val : ZMod m) * (n : ZMod m)⁻¹)) := by
        rw [map_mul π, hc, hinv]
      _ = _ := by rw [hchar_inflate d m hd]; congr 1; ring
  have hphase_scale (q : ℕ) [NeZero q] (c x y : ZMod q) (hy : IsUnit y) :
      reciprocalUnitPhase q c (x * y) =
        reciprocalUnitPhase q (c * y⁻¹) x := by
    by_cases hx : IsUnit x
    · have hi : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
        apply ZMod.inv_eq_of_mul_eq_one
        calc
          x * y * (y⁻¹ * x⁻¹) = (x * x⁻¹) * (y * y⁻¹) := by ring
          _ = 1 := by rw [ZMod.mul_inv_of_unit _ hx, ZMod.mul_inv_of_unit _ hy, one_mul]
      simp only [reciprocalUnitPhase, ite_eq_left hx,
        ite_eq_left (hx.mul hy), hi, mul_assoc]
    · have hxy : ¬ IsUnit (x * y) := fun h => hx (IsUnit.mul_iff.mp h).1
      simp only [reciprocalUnitPhase, ite_eq_right hx, ite_eq_right hxy]
  have hphase_modulus (d e : ℕ) [NeZero d] [NeZero e] (hde : d = e)
      (b : ℕ) (h n : ℤ) (k : ℕ) :
      reciprocalUnitPhase d ((b : ZMod d) * (h : ZMod d))
        ((n : ZMod d) * (k : ZMod d)) =
      reciprocalUnitPhase e ((b : ZMod e) * (h : ZMod e))
        ((n : ZMod e) * (k : ZMod e)) := by
    subst e
    rfl
  have hchar_star (q : ℕ) [NeZero q] (c : ZMod q) :
      star (ZMod.stdAddChar c) = ZMod.stdAddChar (-c) := by
    simpa only [Complex.star_def] using (AddChar.map_neg_eq_conj ZMod.stdAddChar c).symm
  have hphase_star (q : ℕ) [NeZero q] (c x : ZMod q) :
      star (reciprocalUnitPhase q c x) =
        reciprocalUnitPhase q (-c) x := by
    by_cases hx : IsUnit x
    · simp only [reciprocalUnitPhase, ite_eq_left hx, hchar_star, neg_mul]
    · simp only [reciprocalUnitPhase, ite_eq_right hx, star_zero]
  have hphase_add (q : ℕ) [NeZero q] (c d x : ZMod q) :
      reciprocalUnitPhase q c x *
        reciprocalUnitPhase q d x =
          reciprocalUnitPhase q (c + d) x := by
    by_cases hx : IsUnit x
    · simp only [reciprocalUnitPhase, ite_eq_left hx,
        (add_mul), AddChar.map_add_eq_mul]
    · simp only [reciprocalUnitPhase, ite_eq_right hx, zero_mul]
  have hdense_lcm (Y : Set.Ici (1 : ℝ)) (m n : ℕ)
      (hm : Nonempty (DenseDivisibilityWitness Y 1 m))
      (hn : Nonempty (DenseDivisibilityWitness Y 1 n)) :
      Nonempty (DenseDivisibilityWitness Y 1 (Nat.lcm m n)) :=
    sourceTheta_single_dense_lcm Y m n hm hn
  have hdense_any (q : ℕ) (hq : 0 < q) :
      ∀ X : ℝ, 1 ≤ X → X ≤ (q : ℝ) * (q : ℝ) →
        ∃ d : ℕ, d ∣ q ∧ X / (q : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ X := by
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
    intro X hX hXsq
    by_cases hXq : X ≤ (q : ℝ)
    · refine ⟨1, one_dvd q, (div_le_iff₀ hqR).2 ?_, ?_⟩
      · simpa only [Nat.cast_one, one_mul] using hXq
      · simpa only [Nat.cast_one] using hX
    · exact ⟨q, dvd_rfl, (div_le_iff₀ hqR).2 hXsq, le_of_not_ge hXq⟩
  have hgcd_unit (r : ℕ) [NeZero r] (c d : ℤ) (u : ZMod r)
      (hu : IsUnit u) (h : (c : ZMod r) = u * (d : ZMod r)) :
      Int.gcd c (r : ℤ) = Int.gcd d (r : ℤ) := by
    have huc : Nat.Coprime u.val r :=
      (ZMod.isUnit_iff_coprime u.val r).mp (by
        simpa only [ZMod.natCast_zmod_val] using hu)
    have huG : Int.gcd (u.val : ℤ) (r : ℤ) = 1 := by
      simpa only [Int.gcd_natCast_natCast] using huc.gcd_eq_one
    have hmod : Int.ModEq (r : ℤ) c ((u.val : ℤ) * d) :=
      (ZMod.intCast_eq_intCast_iff c ((u.val : ℤ) * d) r).mp (by
        simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using h)
    simpa only [Int.gcd_emod, Int.gcd_mul_right_left_of_gcd_eq_one huG] using
      congrArg (fun a : ℤ => Int.gcd a (r : ℤ)) hmod.eq
  have hgcd_ratio (c : ℤ) (r d : ℕ) (hr : 0 < r) (hd : 0 < d) (hrd : r ∣ d) :
      (Nat.gcd c.natAbs d : ℝ) / (d : ℝ) ≤
        (Nat.gcd c.natAbs r : ℝ) / (r : ℝ) := by
    obtain ⟨k, rfl⟩ := hrd
    have hk : 0 < k := Nat.pos_of_mul_pos_left hd
    have hdiv : Nat.gcd c.natAbs (r * k) ∣ Nat.gcd c.natAbs r * k :=
      (Nat.gcd_mul_right_dvd_mul_gcd c.natAbs r k).trans
        (Nat.mul_dvd_mul (dvd_refl _) (Nat.gcd_dvd_right c.natAbs k))
    have hle : Nat.gcd c.natAbs (r * k) ≤ Nat.gcd c.natAbs r * k :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right c.natAbs hr) hk) hdiv
    have hcross : Nat.gcd c.natAbs (r * k) * r ≤
        Nat.gcd c.natAbs r * (r * k) := by
      calc
        Nat.gcd c.natAbs (r * k) * r ≤ (Nat.gcd c.natAbs r * k) * r :=
          Nat.mul_le_mul_right r hle
        _ = Nat.gcd c.natAbs r * (r * k) := by ring
    apply (div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hr)).2
    exact_mod_cast hcross
  have hdiv_remove (r m n : ℕ) (hrm : r ∣ m) (hcop : Nat.Coprime r n) :
      r ∣ m / Nat.gcd m n := by
    have hc : Nat.Coprime r (Nat.gcd m n) :=
      hcop.of_dvd_right (Nat.gcd_dvd_right m n)
    apply hc.dvd_of_dvd_mul_left
    simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)] using hrm
  have hcompat_decompose (q₀ r b₁ b₂ : ℕ) [NeZero q₀] (ℓ : ℤ)
      (I : Finset ℤ) (f : ℤ → ℂ) :
      (∑ n ∈ I, (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f n) =
        ∑ a ∈ (Finset.Icc 1 q₀).filter (fun a : ℕ =>
          sourceCompatibility r q₀ b₁ b₂ ℓ (a : ℤ) = 1),
          ∑ n ∈ I, if Int.ModEq (q₀ : ℤ) n (a : ℤ) then f n else 0 :=
    sourceTheta_single_compat_decompose q₀ r b₁ b₂ ℓ I f
  have hphase_merge (d e : ℕ) [NeZero d] [NeZero e] [NeZero (Nat.lcm d e)]
      (c : ZMod d) (f : ZMod e) (n : ℤ) :
      reciprocalUnitPhase d c (n : ZMod d) *
          reciprocalUnitPhase e f (n : ZMod e) =
        reciprocalUnitPhase (Nat.lcm d e)
          (((Nat.lcm d e / d : ℕ) : ZMod (Nat.lcm d e)) *
              (c.val : ZMod (Nat.lcm d e)) +
            ((Nat.lcm d e / e : ℕ) : ZMod (Nat.lcm d e)) *
              (f.val : ZMod (Nat.lcm d e))) (n : ZMod (Nat.lcm d e)) := by
    by_cases hn : IsUnit (n : ZMod (Nat.lcm d e))
    · rw [hphase_inflate d (Nat.lcm d e) (Nat.dvd_lcm_left d e) c n hn,
        hphase_inflate e (Nat.lcm d e) (Nat.dvd_lcm_right d e) f n hn]
      simp only [reciprocalUnitPhase, ite_eq_left hn,
        (add_mul), AddChar.map_add_eq_mul]
    · by_cases hnd : IsUnit (n : ZMod d)
      · have hne : ¬ IsUnit (n : ZMod e) :=
          fun hne => hn ((hunit_lcm d e n).2 ⟨hnd, hne⟩)
        simp only [reciprocalUnitPhase, ite_eq_right hne,
          ite_eq_right hn, mul_zero]
      · simp only [reciprocalUnitPhase, ite_eq_right hnd,
          ite_eq_right hn, zero_mul]
  have hphase_merge_three (d e f : ℕ) [NeZero d] [NeZero e] [NeZero f]
      [NeZero (Nat.lcm d (Nat.lcm e f))]
      (cd : ZMod d) (ce : ZMod e) (cf : ZMod f) (n : ℤ) :
      reciprocalUnitPhase d cd (n : ZMod d) *
          reciprocalUnitPhase e ce (n : ZMod e) *
          reciprocalUnitPhase f cf (n : ZMod f) =
        reciprocalUnitPhase (Nat.lcm d (Nat.lcm e f))
          (((Nat.lcm d (Nat.lcm e f) / d : ℕ) : ZMod (Nat.lcm d (Nat.lcm e f))) *
              (cd.val : ZMod (Nat.lcm d (Nat.lcm e f))) +
            ((Nat.lcm d (Nat.lcm e f) / e : ℕ) : ZMod (Nat.lcm d (Nat.lcm e f))) *
              (ce.val : ZMod (Nat.lcm d (Nat.lcm e f))) +
            ((Nat.lcm d (Nat.lcm e f) / f : ℕ) : ZMod (Nat.lcm d (Nat.lcm e f))) *
              (cf.val : ZMod (Nat.lcm d (Nat.lcm e f))))
          (n : ZMod (Nat.lcm d (Nat.lcm e f))) := by
    have hedvd : e ∣ Nat.lcm d (Nat.lcm e f) :=
      (Nat.dvd_lcm_left e f).trans (Nat.dvd_lcm_right d (Nat.lcm e f))
    have hfdvd : f ∣ Nat.lcm d (Nat.lcm e f) :=
      (Nat.dvd_lcm_right e f).trans (Nat.dvd_lcm_right d (Nat.lcm e f))
    by_cases hn : IsUnit (n : ZMod (Nat.lcm d (Nat.lcm e f)))
    · rw [hphase_inflate d (Nat.lcm d (Nat.lcm e f))
          (Nat.dvd_lcm_left d (Nat.lcm e f)) cd n hn,
        hphase_inflate e (Nat.lcm d (Nat.lcm e f)) hedvd ce n hn,
        hphase_inflate f (Nat.lcm d (Nat.lcm e f)) hfdvd cf n hn]
      simp only [reciprocalUnitPhase, ite_eq_left hn,
        (add_mul), AddChar.map_add_eq_mul]
    · by_cases hnd : IsUnit (n : ZMod d)
      · have hnef : ¬ IsUnit (n : ZMod (Nat.lcm e f)) :=
          fun hef => hn ((hunit_lcm d (Nat.lcm e f) n).2 ⟨hnd, hef⟩)
        by_cases hne : IsUnit (n : ZMod e)
        · have hnf : ¬ IsUnit (n : ZMod f) :=
            fun hnf => hnef ((hunit_lcm e f n).2 ⟨hne, hnf⟩)
          simp only [reciprocalUnitPhase, ite_eq_right hnf,
            ite_eq_right hn, mul_zero]
        · simp only [reciprocalUnitPhase, ite_eq_right hne,
            ite_eq_right hn, mul_zero, zero_mul]
      · simp only [reciprocalUnitPhase, ite_eq_right hnd,
          ite_eq_right hn, zero_mul]
  have hgcd_inflated (r u v m : ℕ) [NeZero r] [NeZero u] [NeZero v] [NeZero m]
      (hr : r ∣ m) (hu : u ∣ m) (hv : v ∣ m)
      (hru : Nat.Coprime r u) (hrv : Nat.Coprime r v)
      (hmr : Nat.Coprime (m / r) r)
      (cr : ZMod r) (cu : ZMod u) (cv : ZMod v)
      (Δ : ℤ) (w : ZMod r) (hw : IsUnit w) (hcr : cr = w * (Δ : ZMod r)) :
      let c : ZMod m :=
        ((m / r : ℕ) : ZMod m) * (cr.val : ZMod m) +
          ((m / u : ℕ) : ZMod m) * (cu.val : ZMod m) +
          ((m / v : ℕ) : ZMod m) * (cv.val : ZMod m)
      Int.gcd (c.val : ℤ) (r : ℤ) = Int.gcd Δ (r : ℤ) := by
    intro c
    have hdivu : r ∣ m / u := by
      apply hru.dvd_of_dvd_mul_left
      simpa only [Nat.mul_div_cancel' hu] using hr
    have hdivv : r ∣ m / v := by
      apply hrv.dvd_of_dvd_mul_left
      simpa only [Nat.mul_div_cancel' hv] using hr
    have hmu : ((m / u : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff (m / u) r).mpr hdivu
    have hmv : ((m / v : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff (m / v) r).mpr hdivv
    have hproj : (c.val : ZMod r) = ((m / r : ℕ) : ZMod r) * cr := by
      calc
        (c.val : ZMod r) = ZMod.castHom hr (ZMod r) c := by
          simp only [ZMod.castHom_apply, ZMod.natCast_val]
        _ = ((m / r : ℕ) : ZMod r) * cr := by
          dsimp only [c]
          simp only [map_add, map_mul, map_natCast, hmu, hmv, zero_mul, add_zero,
            ZMod.natCast_zmod_val]
    apply hgcd_unit r (c.val : ℤ) Δ (((m / r : ℕ) : ZMod r) * w)
      (((ZMod.isUnit_iff_coprime (m / r) r).mpr hmr).mul hw)
    rw [Int.cast_natCast, hproj, hcr, mul_assoc]
  obtain ⟨K, hK, hbound⟩ := reciprocalUnitPhase_pair_smooth_class_bounds
    T A₀ A₁ E₀ E₁ Csrc ε hT hA₀ hA₁ hε
  refine ⟨2 * K, mul_pos (by norm_num) hK, ?_⟩
  intro r q₀ q₁ q₂ s₁ s₂ a b₁ b₂ hsq₁ hsq₂ ha hb₁ ℓ h₁ h₂ P
    N t₀ hNd hN ψ hψ hψs hψb Δ g D F S
  let u₁ := q₀ * q₁
  let u₂ := q₀ * s₁
  have hs₁ : Squarefree (r * (u₁ * q₂)) := by
    simpa only [u₁, Nat.mul_assoc] using hsq₁
  have hs₂ : Squarefree (r * (u₂ * s₂)) := by
    simpa only [u₂, Nat.mul_assoc] using hsq₂
  have hr : Squarefree r := hs₁.of_mul_left
  have hu₁ : Squarefree u₁ := hs₁.of_mul_right.of_mul_left
  have hu₂ : Squarefree u₂ := hs₂.of_mul_right.of_mul_left
  have hq₂ : Squarefree q₂ := hs₁.of_mul_right.of_mul_right
  have hs₂sf : Squarefree s₂ := hs₂.of_mul_right.of_mul_right
  have hq₀ : Squarefree q₀ := hu₁.of_mul_left
  let : NeZero r := ⟨hr.ne_zero⟩
  let : NeZero u₁ := ⟨hu₁.ne_zero⟩
  let : NeZero u₂ := ⟨hu₂.ne_zero⟩
  let : NeZero q₂ := ⟨hq₂.ne_zero⟩
  let : NeZero s₂ := ⟨hs₂sf.ne_zero⟩
  let : NeZero q₀ := ⟨hq₀.ne_zero⟩
  have hr₁ : Nat.Coprime r (u₁ * q₂) := Nat.coprime_of_squarefree_mul hs₁
  have hr₂ : Nat.Coprime r (u₂ * s₂) := Nat.coprime_of_squarefree_mul hs₂
  have huq : Nat.Coprime u₁ q₂ := Nat.coprime_of_squarefree_mul hs₁.of_mul_right
  have hus : Nat.Coprime u₂ s₂ := Nat.coprime_of_squarefree_mul hs₂.of_mul_right
  have hru₁ : Nat.Coprime r u₁ := hr₁.coprime_mul_right_right
  have hru₂ : Nat.Coprime r u₂ := hr₂.coprime_mul_right_right
  have hrq₂ : Nat.Coprime r q₂ := hr₁.coprime_mul_left_right
  have hrs₂ : Nat.Coprime r s₂ := hr₂.coprime_mul_left_right
  have hq₀u₁ : q₀ ∣ u₁ := ⟨q₁, rfl⟩
  have hrq₀ : Nat.Coprime r q₀ := hru₁.of_dvd_right hq₀u₁
  let m₀ := Nat.lcm r (Nat.lcm u₁ u₂)
  let m₁ := Nat.lcm q₂ s₂
  have hm₀sf : Squarefree m₀ := hsquarefree_lcm hr (hsquarefree_lcm hu₁ hu₂)
  have hm₁sf : Squarefree m₁ := hsquarefree_lcm hq₂ hs₂sf
  let : NeZero m₀ := ⟨hm₀sf.ne_zero⟩
  let : NeZero m₁ := ⟨hm₁sf.ne_zero⟩
  have hrm₀ : r ∣ m₀ := Nat.dvd_lcm_left _ _
  have hu₁m₀ : u₁ ∣ m₀ := (Nat.dvd_lcm_left u₁ u₂).trans (Nat.dvd_lcm_right _ _)
  have hu₂m₀ : u₂ ∣ m₀ := (Nat.dvd_lcm_right u₁ u₂).trans (Nat.dvd_lcm_right _ _)
  have hq₂m₁ : q₂ ∣ m₁ := Nat.dvd_lcm_left _ _
  have hs₂m₁ : s₂ ∣ m₁ := Nat.dvd_lcm_right _ _
  have hrm₁ : Nat.Coprime r m₁ :=
    (hrq₂.mul_right hrs₂).of_dvd_right (Nat.lcm_dvd_mul q₂ s₂)
  have hP₁ : Nat.lcm (Nat.lcm r u₁) q₂ = r * q₀ * q₁ * q₂ := by
    rw [hru₁.lcm_eq_mul, (hrq₂.mul_left huq).lcm_eq_mul]
    simp only [u₁, Nat.mul_assoc]
  have hP₂ : Nat.lcm (Nat.lcm r u₂) s₂ = r * q₀ * s₁ * s₂ := by
    rw [hru₂.lcm_eq_mul, (hrs₂.mul_left hus).lcm_eq_mul]
    simp only [u₂, Nat.mul_assoc]
  have hmP : Nat.lcm m₀ m₁ = P := by
    have hleft : Nat.lcm (Nat.lcm r u₁) q₂ ∣ P := by
      rw [hP₁]
      exact Nat.dvd_lcm_left _ _
    have hright : Nat.lcm (Nat.lcm r u₂) s₂ ∣ P := by
      rw [hP₂]
      exact Nat.dvd_lcm_right _ _
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact Nat.lcm_dvd
          ((Nat.dvd_lcm_left r u₁).trans ((Nat.dvd_lcm_left _ _).trans hleft))
          (Nat.lcm_dvd
            ((Nat.dvd_lcm_right r u₁).trans ((Nat.dvd_lcm_left _ _).trans hleft))
            ((Nat.dvd_lcm_right r u₂).trans ((Nat.dvd_lcm_left _ _).trans hright)))
      · exact Nat.lcm_dvd ((Nat.dvd_lcm_right _ _).trans hleft)
          ((Nat.dvd_lcm_right _ _).trans hright)
    · apply Nat.lcm_dvd
      · rw [← hP₁]
        exact Nat.lcm_dvd
          (Nat.lcm_dvd (hrm₀.trans (Nat.dvd_lcm_left _ _))
            (hu₁m₀.trans (Nat.dvd_lcm_left _ _)))
          (hq₂m₁.trans (Nat.dvd_lcm_right _ _))
      · rw [← hP₂]
        exact Nat.lcm_dvd
          (Nat.lcm_dvd (hrm₀.trans (Nat.dvd_lcm_left _ _))
            (hu₂m₀.trans (Nat.dvd_lcm_left _ _)))
          (hs₂m₁.trans (Nat.dvd_lcm_right _ _))
  have hPpos : 0 < P := by rw [← hmP]; exact Nat.lcm_pos (NeZero.pos _) (NeZero.pos _)
  have hq₀P : q₀ ∣ P := by
    rw [← hmP]
    exact hq₀u₁.trans (hu₁m₀.trans (Nat.dvd_lcm_left _ _))
  have hNpos : 0 < N := lt_of_lt_of_le (by exact_mod_cast NeZero.pos q₀) hNd
  let ar₁ : ZMod r := (a : ZMod r) * (h₁ : ZMod r) * ((u₁ * q₂ : ℕ) : ZMod r)⁻¹
  let ar₂ : ZMod r := (a : ZMod r) * (h₂ : ZMod r) * ((u₂ * s₂ : ℕ) : ZMod r)⁻¹
  let cu₁ : ZMod u₁ := (b₁ : ZMod u₁) * (h₁ : ZMod u₁) * ((r * q₂ : ℕ) : ZMod u₁)⁻¹
  let cu₂ : ZMod u₂ := (b₁ : ZMod u₂) * (h₂ : ZMod u₂) * ((r * s₂ : ℕ) : ZMod u₂)⁻¹
  let cv₁ : ZMod q₂ := (b₂ : ZMod q₂) * (h₁ : ZMod q₂) * ((r * u₁ : ℕ) : ZMod q₂)⁻¹
  let cv₂ : ZMod s₂ := (b₂ : ZMod s₂) * (h₂ : ZMod s₂) * ((r * u₂ : ℕ) : ZMod s₂)⁻¹
  let cr : ZMod r := ar₁ - ar₂
  let c₀ : ZMod m₀ := ((m₀ / r : ℕ) : ZMod m₀) * cr.val +
    ((m₀ / u₁ : ℕ) : ZMod m₀) * cu₁.val +
    ((m₀ / u₂ : ℕ) : ZMod m₀) * (-cu₂).val
  let c₁ : ZMod m₁ := ((m₁ / q₂ : ℕ) : ZMod m₁) * cv₁.val +
    ((m₁ / s₂ : ℕ) : ZMod m₁) * (-cv₂).val
  have hΘ₁ (n : ℤ) : sourceTheta r q₀ 1 q₁ q₂ a b₁ b₂ ℓ n h₁ =
      reciprocalUnitPhase r ar₁ (n : ZMod r) *
        reciprocalUnitPhase u₁ cu₁ (n : ZMod u₁) *
        reciprocalUnitPhase q₂ cv₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) := by
    have hp : r ≠ 0 ∧ q₀ * 1 * q₁ ≠ 0 ∧ q₂ ≠ 0 :=
      ⟨hr.ne_zero, by simpa only [Nat.mul_one] using hu₁.ne_zero, hq₂.ne_zero⟩
    let : NeZero (q₀ * 1 * q₁) := ⟨hp.2.1⟩
    rw [sourceTheta, dite_eq_left hp]
    dsimp only
    rw [hphase_modulus (q₀ * 1 * q₁) u₁ (by simp only [u₁, Nat.mul_one]) b₁ h₁ n (r * q₂)]
    simp only [Nat.mul_one]
    rw [show r * q₀ * q₁ = r * u₁ by simp only [u₁, Nat.mul_assoc]]
    rw [hphase_scale r _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 hr₁.symm),
      hphase_scale u₁ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hru₁.mul_left huq.symm)),
      hphase_scale q₂ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hrq₂.mul_left huq))]
  have hΘ₂ (n : ℤ) : sourceTheta r q₀ 1 s₁ s₂ a b₁ b₂ ℓ n h₂ =
      reciprocalUnitPhase r ar₂ (n : ZMod r) *
        reciprocalUnitPhase u₂ cu₂ (n : ZMod u₂) *
        reciprocalUnitPhase s₂ cv₂ ((n + ℓ * (r : ℤ) : ℤ) : ZMod s₂) := by
    have hp : r ≠ 0 ∧ q₀ * 1 * s₁ ≠ 0 ∧ s₂ ≠ 0 :=
      ⟨hr.ne_zero, by simpa only [Nat.mul_one] using hu₂.ne_zero, hs₂sf.ne_zero⟩
    let : NeZero (q₀ * 1 * s₁) := ⟨hp.2.1⟩
    rw [sourceTheta, dite_eq_left hp]
    dsimp only
    rw [hphase_modulus (q₀ * 1 * s₁) u₂ (by simp only [u₂, Nat.mul_one]) b₁ h₂ n (r * s₂)]
    simp only [Nat.mul_one]
    rw [show r * q₀ * s₁ = r * u₂ by simp only [u₂, Nat.mul_assoc]]
    rw [hphase_scale r _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 hr₂.symm),
      hphase_scale u₂ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hru₂.mul_left hus.symm)),
      hphase_scale s₂ _ _ _ ((ZMod.isUnit_iff_coprime _ _).2 (hrs₂.mul_left hus))]
  have hphase (n : ℤ) :
      sourceTheta r q₀ 1 q₁ q₂ a b₁ b₂ ℓ n h₁ *
        star (sourceTheta r q₀ 1 s₁ s₂ a b₁ b₂ ℓ n h₂) =
      reciprocalUnitPhase m₀ c₀ (n : ZMod m₀) *
        reciprocalUnitPhase m₁ c₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod m₁) := by
    rw [hΘ₁, hΘ₂, star_mul, star_mul, hphase_star, hphase_star, hphase_star]
    calc
      _ = ((reciprocalUnitPhase r ar₁ (n : ZMod r) *
          reciprocalUnitPhase r (-ar₂) (n : ZMod r)) *
          reciprocalUnitPhase u₁ cu₁ (n : ZMod u₁) *
          reciprocalUnitPhase u₂ (-cu₂) (n : ZMod u₂)) *
          (reciprocalUnitPhase q₂ cv₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod q₂) *
          reciprocalUnitPhase s₂ (-cv₂) ((n + ℓ * (r : ℤ) : ℤ) : ZMod s₂)) := by ring
      _ = _ := by
        rw [hphase_add, hphase_merge_three, hphase_merge]
        simp only [c₀, c₁, cr, m₀, m₁, sub_eq_add_neg]
  let t : ZMod r := ((q₀ * q₁ * q₂ * s₁ * s₂ : ℕ) : ZMod r)
  have ht : IsUnit t := by
    apply (ZMod.isUnit_iff_coprime _ _).2
    simpa only [u₁, u₂, Nat.mul_assoc] using
      (hr₁.mul_right (hr₂.coprime_mul_right_right.coprime_mul_left_right.mul_right hrs₂)).symm
  have hi₁ : ((u₁ * q₂ : ℕ) : ZMod r)⁻¹ = ((s₁ * s₂ : ℕ) : ZMod r) * t⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      _ = t * t⁻¹ := by dsimp [t, u₁]; push_cast; ring
      _ = 1 := ZMod.mul_inv_of_unit _ ht
  have hi₂ : ((u₂ * s₂ : ℕ) : ZMod r)⁻¹ = ((q₁ * q₂ : ℕ) : ZMod r) * t⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      _ = t * t⁻¹ := by dsimp [t, u₂]; push_cast; ring
      _ = 1 := ZMod.mul_inv_of_unit _ ht
  have htinv : IsUnit t⁻¹ := by
    obtain ⟨v, hv⟩ := ht
    rw [← hv, ZMod.inv_coe_unit]
    exact (v⁻¹).isUnit
  have hcr : cr = ((a : ZMod r) * t⁻¹) * (Δ : ZMod r) := by
    dsimp only [cr, ar₁, ar₂]
    rw [hi₁, hi₂]
    dsimp only [Δ]
    push_cast
    ring
  have hmr : Nat.Coprime (m₀ / r) r := by
    apply Nat.coprime_of_squarefree_mul
    simpa only [Nat.div_mul_cancel hrm₀] using hm₀sf
  have hc₀gcd : Nat.gcd c₀.val r = D := by
    have hc := hgcd_inflated r u₁ u₂ m₀ hrm₀ hu₁m₀ hu₂m₀ hru₁ hru₂ hmr
      cr cu₁ (-cu₂) Δ ((a : ZMod r) * t⁻¹)
      (((ZMod.isUnit_iff_coprime _ _).2 ha).mul htinv) hcr
    change Nat.gcd c₀.val r = Int.gcd Δ (r : ℤ) at hc
    exact hc.trans (Int.gcd_comm Δ (r : ℤ))
  let d₀ := m₀ / Nat.gcd m₀ m₁
  let d₁ := m₁ / Nat.gcd m₀ m₁
  let e₀ := d₀ / Nat.gcd q₀ d₀
  let e₁ := d₁ / Nat.gcd q₀ d₁
  have hd₀ : 0 < d₀ := Nat.div_gcd_pos_of_pos_left _ (NeZero.pos _)
  have hd₁ : 0 < d₁ := Nat.div_gcd_pos_of_pos_right _ (NeZero.pos _)
  have he₀ : 0 < e₀ := Nat.div_gcd_pos_of_pos_right _ hd₀
  have he₁ : 0 < e₁ := Nat.div_gcd_pos_of_pos_right _ hd₁
  have hre₀ : r ∣ e₀ := by
    have hrd₀ := hdiv_remove r m₀ m₁ hrm₀ hrm₁
    simpa only [e₀, Nat.gcd_comm] using hdiv_remove r d₀ q₀ hrd₀ hrq₀
  have hratio₀ : (Nat.gcd c₀.val e₀ : ℝ) / (e₀ : ℝ) ≤ (D : ℝ) / (r : ℝ) := by
    simpa only [Int.natAbs_natCast, hc₀gcd] using
      hgcd_ratio (c₀.val : ℤ) r e₀ (NeZero.pos _) he₀ hre₀
  have hratio₁ : (Nat.gcd c₁.val e₁ : ℝ) / (e₁ : ℝ) ≤ 1 := by
    apply (div_le_one (by exact_mod_cast he₁)).2
    exact_mod_cast Nat.gcd_le_right c₁.val he₁
  let m : Fin 2 → ℕ := ![m₀, m₁]
  let c : Fin 2 → ℤ := ![(c₀.val : ℤ), (c₁.val : ℤ)]
  let shifts : Fin 2 → ℤ := ![0, ℓ * (r : ℤ)]
  have hm : ∀ i, Squarefree (m i) := by intro i; fin_cases i <;> assumption
  let mean : ℝ := ∏ i : Fin 2,
    (Nat.gcd (c i).natAbs (m i / Nat.gcd (m 0) (m 1) /
      Nat.gcd q₀ (m i / Nat.gcd (m 0) (m 1))) : ℝ) /
      (m i / Nat.gcd (m 0) (m 1) / Nat.gcd q₀ (m i / Nat.gcd (m 0) (m 1)) : ℕ)
  have hmean : mean ≤ (D : ℝ) / (r : ℝ) := by
    dsimp only [mean]
    rw [Fin.prod_univ_two]
    change ((Nat.gcd c₀.val e₀ : ℝ) / (e₀ : ℝ)) *
      ((Nat.gcd c₁.val e₁ : ℝ) / (e₁ : ℝ)) ≤ _
    exact (mul_le_of_le_one_right (by positivity) hratio₁).trans hratio₀
  let I := Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ)
  let f : ℤ → ℂ := fun n => ψ (((n : ℝ) - t₀) / N) *
    (reciprocalUnitPhase m₀ c₀ (n : ZMod m₀) *
      reciprocalUnitPhase m₁ c₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod m₁))
  let R := (Finset.Icc 1 q₀).filter (fun z : ℕ => sourceCompatibility r q₀ b₁ b₂ ℓ (z : ℤ) = 1)
  let W : ℕ → ℂ := fun z => ∑ n ∈ I, if Int.ModEq (q₀ : ℤ) n (z : ℤ) then f n else 0
  have hF (n : ℤ) : F n = (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f n := by
    dsimp only [F, f]
    rw [hphase]
    ring
  have hS : S = ∑ z ∈ R, W z := by
    change (∑ n ∈ I, F n) = _
    simp_rw [hF]
    exact hcompat_decompose q₀ r b₁ b₂ ℓ I f
  have hcard : (R.card : ℝ) ≤ 2 * (g : ℝ) := by
    have hh := sourceCompatibility_fixed_shift_count_le q₀ r b₁ b₂ q₀ ℓ hb₁ hrq₀
    simpa only [R, g, div_self (show (q₀ : ℝ) ≠ 0 by exact_mod_cast NeZero.ne q₀),
      one_add_one_eq_two, mul_comm] using hh
  have hsum (B₀ : ℝ) (hB₀ : 0 ≤ B₀) (hw : ∀ z ∈ R, ‖W z‖ ≤ K * (P : ℝ) ^ ε * B₀) :
      ‖S‖ ≤ (2 * K) * (P : ℝ) ^ ε * (g : ℝ) * B₀ := by
    rw [hS]
    calc
      ‖∑ z ∈ R, W z‖ ≤ ∑ _z ∈ R, K * (P : ℝ) ^ ε * B₀ := norm_sum_le_of_le _ hw
      _ = (R.card : ℝ) * (K * (P : ℝ) ^ ε * B₀) := by simp
      _ ≤ (2 * (g : ℝ)) * (K * (P : ℝ) ^ ε * B₀) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hB₀)
      _ = _ := by ring
  have hlocal (y : ℝ) (hy : 1 ≤ y)
      (hdense : ∀ X : ℝ, 1 ≤ X → X ≤ y * (P : ℝ) →
        ∃ d : ℕ, d ∣ P ∧ X / y ≤ (d : ℝ) ∧ (d : ℝ) ≤ X) (z : ℕ) :
      ‖W z‖ ≤ K * (P : ℝ) ^ ε *
        (Real.sqrt (N / (q₀ : ℝ)) * ((P : ℝ) * y) ^ (1 / 6 : ℝ) +
          (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ))) ∧
      ‖W z‖ ≤ K * (P : ℝ) ^ ε *
        (Real.sqrt ((P / q₀ : ℕ) : ℝ) + (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ))) := by
    have hmp : Nat.lcm (m 0) (m 1) = P := hmP
    have hh := hbound m hm y hy (by simpa only [hmp] using hdense)
      q₀ (by simpa only [hmp] using hq₀P) c shifts (z : ℤ) N t₀ hNd
      (by simpa only [hmp] using hN) ψ hψ hψs (by simpa only [hmp] using hψb)
    have hphase' (n : ℤ) :
        (∏ i : Fin 2, letI : NeZero (m i) := ⟨(hm i).ne_zero⟩
          reciprocalUnitPhase (m i) (c i : ZMod (m i))
            ((n + shifts i : ℤ) : ZMod (m i))) =
          reciprocalUnitPhase m₀ c₀ (n : ZMod m₀) *
            reciprocalUnitPhase m₁ c₁ ((n + ℓ * (r : ℤ) : ℤ) : ZMod m₁) := by
      rw [Fin.prod_univ_two]
      change reciprocalUnitPhase m₀ ((c₀.val : ℤ) : ZMod m₀)
        ((n + 0 : ℤ) : ZMod m₀) *
        reciprocalUnitPhase m₁ ((c₁.val : ℤ) : ZMod m₁)
          ((n + ℓ * (r : ℤ) : ℤ) : ZMod m₁) = _
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, add_zero]
    dsimp only at hh
    simp_rw [hphase'] at hh
    change (∑' n : ℤ, if Int.ModEq (q₀ : ℤ) n (z : ℤ) then f n else 0) = W z ∧
      ‖W z‖ ≤ K * (Nat.lcm (m 0) (m 1) : ℝ) ^ ε *
        (Real.sqrt (N / (q₀ : ℝ)) * ((Nat.lcm (m 0) (m 1) : ℝ) * y) ^ (1 / 6 : ℝ) +
          (N / (q₀ : ℝ)) * mean) ∧
      ‖W z‖ ≤ K * (Nat.lcm (m 0) (m 1) : ℝ) ^ ε *
        (Real.sqrt ((Nat.lcm (m 0) (m 1) / q₀ : ℕ) : ℝ) + (N / (q₀ : ℝ)) * mean) at hh
    rw [hmp] at hh
    have hb : (N / (q₀ : ℝ)) * mean ≤ (N / (q₀ : ℝ)) * ((D : ℝ) / (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hmean (div_nonneg hNpos.le (Nat.cast_nonneg _))
    have hk : 0 ≤ K * (P : ℝ) ^ ε := mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact ⟨hh.2.1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) hk),
      hh.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) hk)⟩
  refine ⟨?_, ?_, ?_⟩
  · change (∑' n : ℤ, F n) = ∑ n ∈ I, F n
    apply tsum_eq_sum
    intro n hn
    have hz : ψ (((n : ℝ) - t₀) / N) = 0 := by
      by_contra hz
      have hsupport := hψs (show ((n : ℝ) - t₀) / N ∈ Function.support ψ from hz)
      have hlow := (le_div_iff₀ hNpos).1 hsupport.1
      have hupp := (div_le_iff₀ hNpos).1 hsupport.2
      apply hn
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith only [hlow]),
        Int.le_floor.mpr (by linarith only [hupp])⟩
    simp only [F, hz, zero_mul]
  · apply hsum _ (by positivity)
    intro z _
    exact (hlocal (P : ℝ) (by exact_mod_cast hPpos) (hdense_any P hPpos) z).2
  · intro Y hY₁ hY₂ hY₃ hY₄
    have hq₁q₂ : Nat.Coprime q₁ q₂ := huq.of_dvd_left (by dsimp [u₁]; exact dvd_mul_left _ _)
    have hs₁s₂ : Nat.Coprime s₁ s₂ := hus.of_dvd_left (by dsimp [u₂]; exact dvd_mul_left _ _)
    have hPY : Nat.lcm (Nat.lcm (r * q₀ * q₁) (r * q₀ * q₂))
        (Nat.lcm (r * q₀ * s₁) (r * q₀ * s₂)) = P := by
      rw [Nat.lcm_mul_left, Nat.lcm_mul_left, hq₁q₂.lcm_eq_mul, hs₁s₂.lcm_eq_mul]
      simp only [P, Nat.mul_assoc]
    have hY : Nonempty (DenseDivisibilityWitness Y 1 P) := by
      rw [← hPY]
      exact hdense_lcm Y _ _ (hdense_lcm Y _ _ hY₁ hY₂) (hdense_lcm Y _ _ hY₃ hY₄)
    have hdense : ∀ X : ℝ, 1 ≤ X → X ≤ (Y : ℝ) * (P : ℝ) →
        ∃ d : ℕ, d ∣ P ∧ X / (Y : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ X := by
      intro X hX hXY
      obtain ⟨u, v, huv, _, _, hlow, hupp⟩ :=
        (denseDivisibility_succ_iff.mp hY).2 0 0 rfl X hX hXY
      exact ⟨v, ⟨u, by simpa only [Nat.mul_comm] using huv⟩, hlow, hupp⟩
    apply hsum _ (add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans Y.property)) _))
      (mul_nonneg (div_nonneg hNpos.le (Nat.cast_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    intro z _
    exact (hlocal (Y : ℝ) Y.property hdense z).1

section
open scoped ContDiff
open Classical in
theorem b212_pair_finite_bounds
    (T A₀ A₁ Csrc ε : ℝ)
    (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r q₀ a b₁ b₂ N₀ : ℕ),
      ∀ (F : Finset (ℕ × ℕ)) (J : Finset ℤ),
        (∀ q ∈ F, Squarefree (r * q₀ * q.1 * q.2)) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
        ∀ (ℓ : ℤ) (N t₀ W L : ℝ),
          (q₀ : ℝ) ≤ N → 0 ≤ W → 0 ≤ L →
          (∀ q ∈ F, ∀ s ∈ F,
            N ≤ (Nat.lcm (r * q₀ * q.1 * q.2)
              (r * q₀ * s.1 * s.2) : ℝ) ^ Csrc) →
        ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ →
          Function.support ψ ⊆ Set.Icc (-T) T →
          (∀ t : ℝ, 0 ≤ ψ t) →
          (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
        ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 N₀ →
          (∀ n ∈ β.support, ‖β n‖ ≤ W) →
          (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
        ∀ (c : (ℕ × ℕ) → ℤ → ℂ),
          (∀ q ∈ F, ∀ h ∈ J, ‖c q h‖ ≤ L) →
        let γ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
        let g : ℕ := Int.gcd (q₀ : ℤ) ℓ
        let P : (ℕ × ℕ) → (ℕ × ℕ) → ℕ := fun q s =>
          Nat.lcm (r * q₀ * q.1 * q.2) (r * q₀ * s.1 * s.2)
        let V : ℝ := (∑ q ∈ F, ‖∑ n ∈ γ.support,
          γ n * star (γ (n + ℓ * (r : ℤ))) *
            (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖) ^ 2
        V ≤
          C * W ^ 4 * (g : ℝ) ^ 2 * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
            ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
              (P q s : ℝ) ^ ε *
                (Real.sqrt ((P q s / q₀ : ℕ) : ℝ) +
                  (N / (q₀ : ℝ)) *
                    ((Int.gcd (r : ℤ)
                      (h * (s.1 : ℤ) * (s.2 : ℤ) -
                        k * (q.1 : ℤ) * (q.2 : ℤ)) : ℝ) / (r : ℝ))) ∧
        ∀ (Y : Set.Ici (1 : ℝ)),
          (∀ q ∈ F,
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q.1)) ∧
            Nonempty (DenseDivisibilityWitness
              Y 1 (r * q₀ * q.2))) →
          V ≤
            C * W ^ 4 * (g : ℝ) ^ 2 * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
              ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
                (P q s : ℝ) ^ ε *
                  (Real.sqrt (N / (q₀ : ℝ)) *
                    ((P q s : ℝ) * (Y : ℝ)) ^ (1 / 6 : ℝ) +
                    (N / (q₀ : ℝ)) *
                      ((Int.gcd (r : ℤ)
                        (h * (s.1 : ℤ) * (s.2 : ℤ) -
                          k * (q.1 : ℤ) * (q.2 : ℤ)) : ℝ) / (r : ℝ))) := by
  obtain ⟨C, hC, hcorr⟩ := b212_pair_smooth_bounds
    T A₀ A₁ 0 0 Csrc ε hT hA₀ hA₁ hε
  refine ⟨C, hC, ?_⟩
  intro r q₀ a b₁ b₂ N₀ F J hF ha hb₁ ℓ N t₀ W L hN hW hL
    hNP ψ hψ hψsupport hψnonneg hψbound β hβsupport hβ hψmajor c hc γ g P V
  by_cases hFempty : F = ∅
  · simp [V, hFempty]
  obtain ⟨q, hqF⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hrq : Squarefree (r * q₀) := (hF q hqF).of_mul_left.of_mul_left
  have hq₀ : 0 < q₀ := Nat.pos_of_ne_zero hrq.of_mul_right.ne_zero
  have hq₀R : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hNpos : 0 < N := hq₀R.trans_le hN
  let : NeZero q₀ := ⟨hq₀.ne'⟩
  have hγ (n : ℤ) : ‖γ n‖ ≤ W := by
    by_cases hn : n ∈ γ.support
    · change n ∈ β.support.map (Nat.castEmbedding : ℕ ↪ ℤ) at hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
      simpa only [γ, Finsupp.embDomain_apply_self] using hβ m hm
    · rw [Finsupp.notMem_support_iff.mp hn, norm_zero]
      exact hW
  let b : ℤ → ℂ := fun n => γ n * star (γ (n + ℓ * (r : ℤ)))
  let χ : ℤ → ℝ := fun n => ψ (((n : ℝ) - t₀) / N)
  let I := Finset.Icc (⌈t₀ - T * N⌉ : ℤ) (⌊t₀ + T * N⌋ : ℤ)
  let K := γ.support ∪ I
  let S := K.filter (fun n => sourceCompatibility r q₀ b₁ b₂ ℓ n = 1)
  let f : (ℕ × ℕ) → ℤ → ℂ := fun q n =>
    ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h
  have hcompat (n : ℤ) : sourceCompatibility r q₀ b₁ b₂ ℓ n = 1 ∨
      sourceCompatibility r q₀ b₁ b₂ ℓ n = 0 := ite_eq_or_eq _ _ _
  have hχzero (n : ℤ) (hn : n ∉ I) : χ n = 0 := by
    by_contra hne
    have ht := hψsupport hne
    have hlow : t₀ - T * N ≤ (n : ℝ) := by
      have := (le_div_iff₀ hNpos).mp ht.1
      linarith
    have hupp : (n : ℝ) ≤ t₀ + T * N := by
      have := (div_le_iff₀ hNpos).mp ht.2
      linarith
    exact hn (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hlow, Int.le_floor.mpr hupp⟩)
  have hbzero (n : ℤ) (hn : n ∉ γ.support) : b n = 0 := by
    simp [b, Finsupp.notMem_support_iff.mp hn]
  have hmajor (n : ℤ) (_hn : n ∈ S) (hb : b n ≠ 0) : 1 ≤ χ n := by
    have hn : n ∈ γ.support := by
      by_contra hn
      exact hb (hbzero n hn)
    change n ∈ β.support.map (Nat.castEmbedding : ℕ ↪ ℤ) at hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
    simpa only [χ, Nat.castEmbedding_apply, Int.cast_natCast] using hψmajor m hm
  have hleft (q : ℕ × ℕ) :
      (∑ n ∈ γ.support, b n * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f q n) =
        ∑ n ∈ S, b n * f q n := by
    calc
      _ = ∑ n ∈ K, b n * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f q n := by
        apply Finset.sum_subset Finset.subset_union_left
        intro n _ hn
        simp only [hbzero n hn, zero_mul]
      _ = _ := by
        dsimp only [S]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        rcases hcompat n with hn | hn <;> simp [hn]
  have hmoment : (∑ n ∈ S, ‖b n‖ ^ 2) ≤
      (g : ℝ) * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * W ^ 4 := by
    have hb (n : ℤ) : ‖b n‖ ^ 2 ≤ W ^ 4 := by
      calc
        ‖b n‖ ^ 2 = (‖γ n‖ * ‖γ (n + ℓ * (r : ℤ))‖) ^ 2 := by
          simp only [b, norm_mul, norm_star]
        _ ≤ (W * W) ^ 2 := pow_le_pow_left₀ (by positivity)
          (mul_le_mul (hγ n) (hγ _) (norm_nonneg _) hW) 2
        _ = _ := by ring
    calc
      (∑ n ∈ S, ‖b n‖ ^ 2) =
          ∑ n ∈ γ.support,
            if sourceCompatibility r q₀ b₁ b₂ ℓ n = 1 then ‖b n‖ ^ 2 else 0 := by
        dsimp only [S]
        rw [Finset.sum_filter]
        symm
        apply Finset.sum_subset Finset.subset_union_left
        intro n _ hn
        simp only [hbzero n hn, norm_zero, zero_pow (by decide : 2 ≠ 0), ite_self]
      _ ≤ ∑ n ∈ γ.support,
          if sourceCompatibility r q₀ b₁ b₂ ℓ n = 1 then W ^ 4 else 0 := by
        apply Finset.sum_le_sum
        intro n _
        split_ifs
        · exact hb n
        · exact le_refl _
      _ = ∑ n ∈ β.support,
          if sourceCompatibility r q₀ b₁ b₂ ℓ (n : ℤ) = 1 then W ^ 4 else 0 := by
        simp [γ]
      _ ≤ ∑ n ∈ Finset.Icc 1 N₀,
          if sourceCompatibility r q₀ b₁ b₂ ℓ (n : ℤ) = 1 then W ^ 4 else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hβsupport
          (fun _ _ _ => ite_nonneg (pow_nonneg hW 4) le_rfl)
      _ = (((Finset.Icc 1 N₀).filter (fun n : ℕ =>
          sourceCompatibility r q₀ b₁ b₂ ℓ (n : ℤ) = 1)).card : ℝ) * W ^ 4 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (sourceCompatibility_fixed_shift_count_le q₀ r b₁ b₂ N₀ ℓ hb₁
          (Nat.coprime_of_squarefree_mul hrq)) (pow_nonneg hW 4)
  let Ψ : ℝ → ℂ := fun t => (ψ t : ℂ)
  have hΨ : ContDiff ℝ 1 Ψ := Complex.ofRealCLM.contDiff.comp hψ
  have hΨsupport : Function.support Ψ ⊆ Set.Icc (-T) T :=
    (Function.support_comp_subset Complex.ofReal_zero ψ).trans hψsupport
  have hderiv : deriv Ψ = fun t => ((deriv ψ t : ℝ) : ℂ) := by
    funext t
    exact ((hψ.differentiable (by norm_num) t).hasDerivAt.ofReal_comp).deriv
  have hgram (q s : ℕ × ℕ) :
      (∑ n ∈ S, (χ n : ℂ) * f q n * star (f s n)) =
        ∑ h ∈ J, ∑ k ∈ J, c q h * star (c s k) *
          ∑ n ∈ I, (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
            (sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h *
              star (sourceTheta r q₀ 1 s.1 s.2 a b₁ b₂ ℓ n k)) := by
    calc
      _ = ∑ n ∈ K, (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          f q n * star (f s n) := by
        dsimp only [S]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        rcases hcompat n with hn | hn <;> simp [hn]
      _ = ∑ n ∈ I, (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          f q n * star (f s n) := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro n _ hn
        simp only [hχzero n hn, Complex.ofReal_zero, zero_mul]
      _ = ∑ n ∈ I, ∑ h ∈ J, ∑ k ∈ J,
          c q h * star (c s k) *
            ((χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
              (sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h *
                star (sourceTheta r q₀ 1 s.1 s.2 a b₁ b₂ ℓ n k))) := by
        simp only [f, star_sum, star_mul, Finset.mul_sum,
          mul_assoc, mul_left_comm, mul_comm]
        apply Finset.sum_congr rfl
        intro n _
        exact Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_comm_cycle]
        simp only [Finset.mul_sum]
  have hconsume (E : (ℕ × ℕ) → (ℕ × ℕ) → ℤ → ℤ → ℝ)
      (hpair : ∀ q ∈ F, ∀ s ∈ F, ∀ h k : ℤ,
        ‖∑ n ∈ I, (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          (sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h *
            star (sourceTheta r q₀ 1 s.1 s.2 a b₁ b₂ ℓ n k))‖ ≤
              C * (g : ℝ) * E q s h k) :
      V ≤ C * W ^ 4 * (g : ℝ) ^ 2 * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * L ^ 2 *
        ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, E q s h k := by
    have hgrambound (q : ℕ × ℕ) (hq : q ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
        ‖∑ n ∈ S, (χ n : ℂ) * f q n * star (f s n)‖ ≤
          L ^ 2 * C * (g : ℝ) * ∑ h ∈ J, ∑ k ∈ J, E q s h k := by
      rw [hgram]
      conv_rhs => simp only [Finset.mul_sum]
      refine norm_sum_le_of_le _ (fun h hh => ?_)
      refine norm_sum_le_of_le _ (fun k hk => ?_)
      have hcoeff : ‖c q h * star (c s k)‖ ≤ L ^ 2 := by
        simpa only [norm_mul, norm_star, pow_two] using
          mul_le_mul (hc q hq h hh) (hc s hs k hk) (norm_nonneg _) hL
      calc
        _ = ‖c q h * star (c s k)‖ * ‖∑ n ∈ I,
            (χ n : ℂ) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
              (sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h *
                star (sourceTheta r q₀ 1 s.1 s.2 a b₁ b₂ ℓ n k))‖ := norm_mul _ _
        _ ≤ L ^ 2 * (C * (g : ℝ) * E q s h k) :=
          mul_le_mul hcoeff (hpair q hq s hs h k) (norm_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    have henergy : (∑ q ∈ F, ∑ s ∈ F,
        ‖∑ n ∈ S, (χ n : ℂ) * f q n * star (f s n)‖) ≤
          L ^ 2 * C * (g : ℝ) * ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, E q s h k := by
      calc
        _ ≤ ∑ q ∈ F, ∑ s ∈ F,
            L ^ 2 * C * (g : ℝ) * ∑ h ∈ J, ∑ k ∈ J, E q s h k :=
          Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun s hs => hgrambound q hq s hs
        _ = _ := by simp only [Finset.mul_sum]
    have hcs := sourceTheta_finite_weighted_cauchy F S b f χ
      (fun n _ => hψnonneg _) hmajor
    change (∑ q ∈ F, ‖∑ n ∈ γ.support,
      b n * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) * f q n‖) ^ 2 ≤ _
    simp_rw [hleft]
    calc
      _ ≤ (∑ n ∈ S, ‖b n‖ ^ 2) * ∑ q ∈ F, ∑ s ∈ F,
          ‖∑ n ∈ S, (χ n : ℂ) * f q n * star (f s n)‖ := hcs
      _ ≤ ((g : ℝ) * (1 + (N₀ : ℝ) / (q₀ : ℝ)) * W ^ 4) *
          (L ^ 2 * C * (g : ℝ) * ∑ q ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, E q s h k) :=
        mul_le_mul hmoment henergy (by positivity) (by positivity)
      _ = _ := by ring
  have hΨbound (q s : ℕ × ℕ) : ∀ t : ℝ,
      ‖Ψ t‖ ≤ A₀ * (Real.log (2 * (P q s : ℝ) * N)) ^ (0 : ℝ) ∧
      ‖deriv Ψ t‖ ≤ A₁ * (Real.log (2 * (P q s : ℝ) * N)) ^ (0 : ℝ) := by
    intro t
    simpa only [Ψ, hderiv, Complex.norm_real, Real.norm_eq_abs,
      Real.rpow_zero, mul_one] using hψbound t
  constructor
  · apply hconsume
    intro q hq s hs h k
    have hh := (hcorr r q₀ q.1 q.2 s.1 s.2 a b₁ b₂
      (hF q hq) (hF s hs) ha hb₁ ℓ h k N t₀ hN (hNP q hq s hs)
      Ψ hΨ hΨsupport (hΨbound q s)).2.1
    change _ ≤ C * (P q s : ℝ) ^ ε * (g : ℝ) * _ at hh
    calc
      _ ≤ C * (P q s : ℝ) ^ ε * (g : ℝ) * _ := hh
      _ = _ := by ring
  · intro Y hY
    apply hconsume
    intro q hq s hs h k
    have hh := (hcorr r q₀ q.1 q.2 s.1 s.2 a b₁ b₂
      (hF q hq) (hF s hs) ha hb₁ ℓ h k N t₀ hN (hNP q hq s hs)
      Ψ hΨ hΨsupport (hΨbound q s)).2.2 Y
        (hY q hq).1 (hY q hq).2 (hY s hs).1 (hY s hs).2
    change _ ≤ C * (P q s : ℝ) ^ ε * (g : ℝ) * _ at hh
    calc
      _ ≤ C * (P q s : ℝ) ^ ε * (g : ℝ) * _ := hh
      _ = _ := by ring

open Classical in
theorem b212_geometry
    (sieveOmega δ ε C x M N R Q H γ : ℝ) (r q₀ : ℕ)
    (F : Finset (ℕ × ℕ)) (J : Finset ℤ)
    (hC : 1 ≤ C) (hxone : 1 ≤ x) (hxlarge : 100 * C ≤ x ^ (1 / 100 : ℝ))
    (hε : 0 < ε) (hεsmall : ε ≤ 1 / 100)
    (hδsmall : δ + 4 * ε ≤ 1 / 12)
    (hRQexponent : 1 / 2 + 2 * sieveOmega + ε ≤ 7 / 12)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q)
    (hMN : x / C ≤ M * N) (hNγ : N = x ^ γ)
    (hNR : N ≤ C * x ^ (δ + 4 * ε) * R)
    (hRN : R ≤ C * x ^ (-2 * ε) * N)
    (hRQ : R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε))
    (hγlower : 2 / 5 ≤ γ) (hγhi : γ ≤ 1 / 2)
    (hRr : R ≤ (r : ℝ)) (hrR : (r : ℝ) ≤ 2 * R)
    (hH : H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M)) (hHone : 1 ≤ H)
    (hFnonempty : F.Nonempty)
    (hF : ∀ q ∈ F,
      Squarefree (r * q₀ * q.1 * q.2) ∧
      Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
      Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q)
    (hJ : ∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) :
    let P : (ℕ × ℕ) → (ℕ × ℕ) → ℕ := fun t s =>
      Nat.lcm (r * q₀ * t.1 * t.2) (r * q₀ * s.1 * s.2)
    let HN : ℕ := ⌊2 * H⌋₊
    let KN : ℕ := ⌊4 * Q ^ 2 / (q₀ : ℝ) ^ 2⌋₊
    0 < q₀ ∧ (q₀ : ℝ) ≤ N ∧ (r : ℝ) ≤ x ^ (10 : ℝ) ∧
      (∀ t ∈ F, ∀ s ∈ F,
        N ≤ (P t s : ℝ) ^ (3 : ℝ) ∧ (P t s : ℝ) ≤ x ^ (10 : ℝ) ∧
        Real.sqrt ((P t s / q₀ : ℕ) : ℝ) ≤
          6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2) ∧
      (J.card : ℝ) ≤ 5 * H ∧ (F.card : ℝ) ≤ 4 * Q ^ 2 / (q₀ : ℝ) ^ 2 ∧
      (HN : ℝ) * (KN : ℝ) ≤ 8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 ∧
      (HN : ℝ) * (KN : ℝ) ≤ x ^ (10 : ℝ) ∧
      (∀ h ∈ J, h ≠ 0 ∧ -(HN : ℤ) ≤ h ∧ h ≤ (HN : ℤ)) ∧
      (∀ t ∈ F, 0 < t.1 ∧ 0 < t.2 ∧ t.1 * t.2 ≤ KN) := by
  intro P HN KN
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  obtain ⟨q, hqF⟩ := hFnonempty
  have hrq : Squarefree (r * q₀) := (hF q hqF).1.of_mul_left.of_mul_left
  have hq₀ : 0 < q₀ := Nat.pos_of_ne_zero hrq.of_mul_right.ne_zero
  have hq₀R : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀one : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hxone
  have hlogq : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg hq₀one
  have hconst (z : ℝ) (hz : 0 < z) (hzC : z ≤ 100 * C) :
      Real.log z ≤ (1 / 100 : ℝ) * Real.log x := by
    have hh := Real.log_le_log hz (hzC.trans hxlarge)
    simpa only [Real.log_rpow hxpos] using hh
  have hlogC : Real.log C ≤ (1 / 100 : ℝ) * Real.log x :=
    hconst C hCpos (by nlinarith only [hCpos])
  have hlog2 : Real.log 2 ≤ (1 / 100 : ℝ) * Real.log x :=
    hconst 2 (by norm_num) (by linarith only [hC])
  have hlog8 : Real.log 8 ≤ (1 / 100 : ℝ) * Real.log x :=
    hconst 8 (by norm_num) (by linarith only [hC])
  have hlog32 : Real.log 32 ≤ (1 / 100 : ℝ) * Real.log x :=
    hconst 32 (by norm_num) (by linarith only [hC])
  have hlogN : Real.log N = γ * Real.log x := by rw [hNγ, Real.log_rpow hxpos]
  have hlogNlo : (2 / 5 : ℝ) * Real.log x ≤ Real.log N := by
    rw [hlogN]
    exact mul_le_mul_of_nonneg_right hγlower hlogx
  have hlogNhi : Real.log N ≤ (1 / 2 : ℝ) * Real.log x := by
    rw [hlogN]
    exact mul_le_mul_of_nonneg_right hγhi hlogx
  have hlogMN : Real.log x - Real.log C ≤ Real.log M + Real.log N := by
    have hh := Real.log_le_log (by positivity : 0 < x / C) hMN
    simpa (disch := positivity) only [Real.log_div, Real.log_mul] using hh
  have hlogNR : Real.log N ≤
      Real.log C + (δ + 4 * ε) * Real.log x + Real.log R := by
    have hh := Real.log_le_log hN hNR
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRN : Real.log R ≤
      Real.log C + (-2 * ε) * Real.log x + Real.log N := by
    have hh := Real.log_le_log hR hRN
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRQ : Real.log R + Real.log Q ≤
      Real.log C + (1 / 2 + 2 * sieveOmega + ε) * Real.log x := by
    have hh := Real.log_le_log (mul_pos hR hQ) hRQ
    simpa (disch := positivity) only [Real.log_mul, Real.log_rpow] using hh
  have hlogRlo : (3 / 10 : ℝ) * Real.log x ≤ Real.log R := by
    nlinarith only [hlogNlo, hlogNR, hlogC,
      mul_le_mul_of_nonneg_right hδsmall hlogx, hlogx]
  have hlogRhi : Real.log R ≤ (51 / 100 : ℝ) * Real.log x := by
    nlinarith only [hlogRN, hlogC, hlogNhi, hε, hlogx]
  have hlogQ : Real.log Q ≤ (1 / 3 : ℝ) * Real.log x := by
    nlinarith only [hlogRQ, hlogRlo, hlogC,
      mul_le_mul_of_nonneg_right hRQexponent hlogx, hlogx]
  have hlogM : 0 ≤ Real.log M := by nlinarith only [hlogMN, hlogC, hlogNhi, hlogx]
  have hbound {z p : ℝ} (hz : 0 < z) (hh : Real.log z ≤ p * Real.log x) : z ≤ x ^ p := by
    apply (Real.log_le_log_iff hz (Real.rpow_pos_of_pos hxpos _)).mp
    simpa only [Real.log_rpow hxpos] using hh
  have hrx : (r : ℝ) ≤ x ^ (10 : ℝ) := by
    apply hbound hrpos
    have hh := Real.log_le_log hrpos hrR
    rw [Real.log_mul (by norm_num) hR.ne'] at hh
    nlinarith only [hh, hlog2, hlogRhi, hlogx]
  have hlogH : Real.log H = ε * Real.log x + Real.log R +
      2 * Real.log Q - Real.log (q₀ : ℝ) - Real.log M := by
    rw [hH]
    simp (disch := positivity) only [Real.log_div, Real.log_mul,
      Real.log_rpow, Real.log_pow]
    ring
  have hlogHhi : Real.log H ≤ 2 * Real.log x := by
    nlinarith only [hlogH, hlogRhi, hlogQ, hlogq, hlogM,
      mul_le_mul_of_nonneg_right hεsmall hlogx, hlogx]
  have hpositive (t : ℕ × ℕ) (ht : t ∈ F) : 0 < t.1 ∧ 0 < t.2 :=
    ⟨Nat.pos_of_ne_zero (hF t ht).1.of_mul_left.of_mul_right.ne_zero,
      Nat.pos_of_ne_zero (hF t ht).1.of_mul_right.ne_zero⟩
  have hcoordinate (t : ℕ × ℕ) (ht : t ∈ F) :
      (t.1 : ℝ) ≤ 2 * Q / (q₀ : ℝ) ∧ (t.2 : ℝ) ≤ 2 * Q / (q₀ : ℝ) := by
    constructor
    · apply (le_div_iff₀ hq₀R).mpr
      simpa only [Nat.cast_mul, mul_comm] using (hF t ht).2.2.1
    · apply (le_div_iff₀ hq₀R).mpr
      simpa only [Nat.cast_mul, mul_comm] using (hF t ht).2.2.2.2
  have hq₀Q : (q₀ : ℝ) ≤ 2 * Q := by
    have hq₁ : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hpositive q hqF).1
    have hh := (hF q hqF).2.2.1
    simp only [Nat.cast_mul] at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_left hq₁ hq₀R.le]
  have hq₀N : (q₀ : ℝ) ≤ N := by
    apply (Real.log_le_log_iff hq₀R hN).mp
    have hh := Real.log_le_log hq₀R hq₀Q
    rw [Real.log_mul (by norm_num) hQ.ne'] at hh
    nlinarith only [hh, hlog2, hlogQ, hlogNlo, hlogx]
  have hP (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      0 < P t s ∧ (r : ℝ) ≤ (P t s : ℝ) ∧
      (P t s : ℝ) ≤ 32 * R * Q ^ 4 / (q₀ : ℝ) ^ 3 := by
    obtain ⟨ht₁, ht₂⟩ := hpositive t ht
    obtain ⟨hs₁, hs₂⟩ := hpositive s hs
    have hp : 0 < P t s := Nat.pos_of_ne_zero
      (Nat.lcm_ne_zero (hF t ht).1.ne_zero (hF s hs).1.ne_zero)
    have hdr : r ∣ P t s :=
      (show r ∣ r * q₀ * t.1 * t.2 from ⟨q₀ * t.1 * t.2, by ring⟩).trans
        (Nat.dvd_lcm_left _ _)
    have hpdvd : P t s ∣ r * q₀ * t.1 * t.2 * s.1 * s.2 := by
      apply Nat.lcm_dvd
      · exact ⟨s.1 * s.2, by ring⟩
      · exact ⟨t.1 * t.2, by ring⟩
    refine ⟨hp, by exact_mod_cast Nat.le_of_dvd hp hdr, ?_⟩
    calc
      (P t s : ℝ) ≤ (r : ℝ) * (q₀ : ℝ) * (t.1 : ℝ) * (t.2 : ℝ) * (s.1 : ℝ) * (s.2 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by positivity : 0 < r * q₀ * t.1 * t.2 * s.1 * s.2) hpdvd
      _ ≤ (2 * R) * (q₀ : ℝ) * (2 * Q / (q₀ : ℝ)) * (2 * Q / (q₀ : ℝ)) *
          (2 * Q / (q₀ : ℝ)) * (2 * Q / (q₀ : ℝ)) := by
        gcongr
        · exact (hcoordinate t ht).1
        · exact (hcoordinate t ht).2
        · exact (hcoordinate s hs).1
        · exact (hcoordinate s hs).2
      _ = _ := by field_simp [hq₀R.ne']; ring
  have hPscale (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      N ≤ (P t s : ℝ) ^ (3 : ℝ) ∧ (P t s : ℝ) ≤ x ^ (10 : ℝ) := by
    have hp : 0 < (P t s : ℝ) := by exact_mod_cast (hP t ht s hs).1
    constructor
    · apply (Real.log_le_log_iff hN (Real.rpow_pos_of_pos hp _)).mp
      rw [Real.log_rpow hp]
      have hh := Real.log_le_log hR (hRr.trans (hP t ht s hs).2.1)
      nlinarith only [hh, hlogRlo, hlogNhi, hlogx]
    · apply hbound hp
      have hh := Real.log_le_log hp (hP t ht s hs).2.2
      simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow,
        Nat.cast_ofNat] at hh
      nlinarith only [hh, hlog32, hlogRhi, hlogQ, hlogq, hlogx]
  have hPsqrt (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      Real.sqrt ((P t s / q₀ : ℕ) : ℝ) ≤ 6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      ((P t s / q₀ : ℕ) : ℝ) ≤ (P t s : ℝ) / (q₀ : ℝ) := Nat.cast_div_le
      _ ≤ (32 * R * Q ^ 4 / (q₀ : ℝ) ^ 3) / (q₀ : ℝ) :=
        div_le_div_of_nonneg_right (hP t ht s hs).2.2 hq₀R.le
      _ ≤ (6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 := by
        calc
          _ = 32 * (R * Q ^ 4 / (q₀ : ℝ) ^ 4) := by field_simp [hq₀R.ne']
          _ ≤ 36 * (R * Q ^ 4 / (q₀ : ℝ) ^ 4) := by
            have hh : 0 ≤ R * Q ^ 4 / (q₀ : ℝ) ^ 4 := by positivity
            nlinarith only [hh]
          _ = _ := by
            rw [div_pow]
            simp only [mul_pow, Real.sq_sqrt hR.le]
            ring
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hKN : (KN : ℝ) ≤ 4 * Q ^ 2 / (q₀ : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hJnat (h : ℤ) (hh : h ∈ J) : h ≠ 0 ∧ -(HN : ℤ) ≤ h ∧ h ≤ (HN : ℤ) := by
    have hcast : (h.natAbs : ℝ) = |(h : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hreal : (h.natAbs : ℝ) ≤ 2 * H := by rw [hcast]; exact (hJ h hh).2
    have habs : h.natAbs ≤ HN :=
      (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * H)).mpr
        hreal
    exact ⟨(hJ h hh).1, by omega, by omega⟩
  have hFnat (t : ℕ × ℕ) (ht : t ∈ F) : 0 < t.1 ∧ 0 < t.2 ∧ t.1 * t.2 ≤ KN := by
    refine ⟨(hpositive t ht).1, (hpositive t ht).2, ?_⟩
    apply (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 4 * Q ^ 2 / (q₀ : ℝ) ^ 2)).mpr
    calc
      ((t.1 * t.2 : ℕ) : ℝ) = (t.1 : ℝ) * (t.2 : ℝ) := Nat.cast_mul _ _
      _ ≤ (2 * Q / (q₀ : ℝ)) * (2 * Q / (q₀ : ℝ)) :=
        mul_le_mul (hcoordinate t ht).1 (hcoordinate t ht).2 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hHK : (HN : ℝ) * (KN : ℝ) ≤ 8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 := by
    calc
      _ ≤ (2 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) :=
        mul_le_mul hHN hKN (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hHKx : (HN : ℝ) * (KN : ℝ) ≤ x ^ (10 : ℝ) := by
    apply hHK.trans
    apply hbound (by positivity)
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow, Nat.cast_ofNat]
    nlinarith only [hlog8, hlogHhi, hlogQ, hlogq, hlogx]
  have hJcard : (J.card : ℝ) ≤ 5 * H := by
    have hsub : J ⊆ Finset.Icc (-(HN : ℤ)) (HN : ℤ) :=
      fun h hh => Finset.mem_Icc.mpr (hJnat h hh).2
    have hcard : ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) = 2 * (HN : ℝ) + 1 := by
      have hh := Int.card_Icc_of_le (a := -(HN : ℤ)) (b := (HN : ℤ)) (by omega)
      have hh' : ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) =
          (HN : ℝ) + 1 - (-(HN : ℝ)) := by exact_mod_cast hh
      linarith only [hh']
    calc
      (J.card : ℝ) ≤ ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ = 2 * (HN : ℝ) + 1 := hcard
      _ ≤ 5 * H := by linarith only [hHN, hHone]
  have hFcard : (F.card : ℝ) ≤ 4 * Q ^ 2 / (q₀ : ℝ) ^ 2 := by
    let QN : ℕ := ⌊2 * Q / (q₀ : ℝ)⌋₊
    have hsub : F ⊆ (Finset.Icc 1 QN) ×ˢ (Finset.Icc 1 QN) := by
      intro t ht
      apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_Icc.mpr ⟨(hpositive t ht).1,
          (Nat.le_floor_iff (by positivity)).mpr (hcoordinate t ht).1⟩
      · exact Finset.mem_Icc.mpr ⟨(hpositive t ht).2,
          (Nat.le_floor_iff (by positivity)).mpr (hcoordinate t ht).2⟩
    have hcard : F.card ≤ QN ^ 2 := by
      simpa only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, pow_two] using
        Finset.card_le_card hsub
    calc
      (F.card : ℝ) ≤ (QN : ℝ) ^ 2 := by exact_mod_cast hcard
      _ ≤ (2 * Q / (q₀ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
      _ = _ := by ring
  refine ⟨hq₀, hq₀N, hrx, ?_, hJcard, hFcard, hHK, hHKx, hJnat, hFnat⟩
  intro t ht s hs
  exact ⟨(hPscale t ht s hs).1, (hPscale t ht s hs).2, hPsqrt t ht s hs⟩

open Classical in
theorem b212_power
    (sieveOmega ρ C T TN A₀ A₁ L : ℝ)
    (hω : 0 < sieveOmega) (hρ : 0 < ρ)
    (hmargin : 24 * sieveOmega + 1000 * ρ ≤ 1 / 2)
    (hC : 1 ≤ C) (hT : 1 ≤ T) (hTN : 1 ≤ TN)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 14 → ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        x ^ (-δ - 6 * ρ) * N ≤ R →
        R ≤ x ^ (-4 * ρ) * N →
        R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ρ) →
        24 * sieveOmega + 7 * δ - 5 * γ + 1000 * ρ ≤ -2 →
        8 * sieveOmega + 3 * δ - γ + 1000 * ρ ≤ 0 → γ ≤ 1 / 2 →
      ∀ r q₀ a b₁ b₂ : ℕ,
        R ≤ (r : ℝ) → (r : ℝ) ≤ 2 * R →
        H = x ^ ρ * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (F : Finset (ℕ × ℕ)) (J : Finset ℤ),
        (∀ q ∈ F,
          Squarefree (r * q₀ * q.1 * q.2) ∧
          Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        Nat.Coprime a r → Nat.Coprime b₁ q₀ →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψ : ℝ → ℝ),
        ContDiff ℝ 1 ψ → Function.support ψ ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψ t) →
        (∀ t : ℝ, |ψ t| ≤ A₀ ∧ |deriv ψ t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ρ / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψ (((n : ℝ) - t₀) / N)) →
      ∀ (c : (ℕ × ℕ) → ℤ → ℂ),
        (∀ q ∈ F, ∀ h ∈ J, ‖c q h‖ ≤ L) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      (∑ q ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖) ≤
        K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 *
          x ^ (-ρ / 2) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTNpos : 0 < TN := zero_lt_one.trans_le hTN
  have hρsmall : ρ ≤ 1 / 100 := by
    linarith
  have hRQexponent : 1 / 2 + 2 * sieveOmega + ρ ≤ 7 / 12 := by
    linarith
  obtain ⟨C₀, hC₀, hphase⟩ := b212_pair_finite_bounds
    T A₀ A₁ 3 (ρ / 1000) hT hA₀ hA₁ (by positivity)
  obtain ⟨Xg, hXg, hgcd⟩ := sourceSignedProduct_pair_gcd_sum_uniform
    10 (ρ / 100) (by norm_num) (by positivity)
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop (100 * C))
  obtain ⟨Xρ, hXρ⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hρ).eventually_ge_atTop C)
  let K := Real.sqrt (2600 * C₀ * (1 + TN) * L ^ 2 + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, max 2 (max Xg (max Xc Xρ)), hK,
    le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left _ _), ?_⟩
  intro x hx δ hδ hδmax M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγsec hγhi
    r q₀ a b₁ b₂ hRr hrR hH hHone F J hF hJ ha hb₁ ℓ t₀ ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc βℤ
  have hxtwo : 2 ≤ x := (le_max_left _ _).trans hx
  have hxone : 1 ≤ x := by linarith
  have hxgt : 1 < x := by linarith
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hxg : Xg ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxc : Xc ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxρ : Xρ ≤ x := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hCpower : C ≤ x ^ ρ := hXρ x hxρ
  have hxlarge : 100 * C ≤ x ^ (1 / 100 : ℝ) := hXc x hxc
  by_cases hFempty : F = ∅
  · simp only [hFempty, Finset.sum_empty]
    positivity
  have hδsmall : (δ + 2 * ρ) + 4 * ρ ≤ 1 / 12 := by linarith only [hδmax, hρsmall, hmargin, hω]
  have hγlower : 2 / 5 ≤ γ := by linarith only [hγlo, hω, hδ, hρ]
  have hNRgeo : N ≤ C * x ^ ((δ + 2 * ρ) + 4 * ρ) * R := by
    calc
      N = x ^ (δ + 6 * ρ) * (x ^ (-δ - 6 * ρ) * N) := by
        rw [← mul_assoc, ← Real.rpow_add hxpos]
        simp only [show δ + 6 * ρ + (-δ - 6 * ρ) = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ x ^ (δ + 6 * ρ) * R := mul_le_mul_of_nonneg_left hNR (by positivity)
      _ ≤ C * x ^ (δ + 6 * ρ) * R := by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) hC) hR.le
      _ = _ := by
        rw [show δ + 6 * ρ = (δ + 2 * ρ) + 4 * ρ by ring]
  have hRNgeo : R ≤ C * x ^ (-2 * ρ) * N := by
    calc
      R ≤ x ^ (-4 * ρ) * N := hRN
      _ ≤ x ^ (-2 * ρ) * N := by gcongr; linarith
      _ ≤ C * x ^ (-2 * ρ) * N :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hC) hN.le
  have hRQgeo : R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ρ) :=
    hRQ.trans (le_mul_of_one_le_left (by positivity) hC)
  let P : (ℕ × ℕ) → (ℕ × ℕ) → ℕ := fun t s =>
    Nat.lcm (r * q₀ * t.1 * t.2) (r * q₀ * s.1 * s.2)
  let HN : ℕ := ⌊2 * H⌋₊
  let KN : ℕ := ⌊4 * Q ^ 2 / (q₀ : ℝ) ^ 2⌋₊
  obtain ⟨hq₀, hq₀N, hrx, hPbounds, hJcard, hFcard, hHK, hHKx, hJnat, hFnat⟩ :=
    b212_geometry sieveOmega (δ + 2 * ρ) ρ C x M N R Q H γ r q₀ F J
      hC hxone hxlarge hρ hρsmall hδsmall hRQexponent hM hN hR hQ
      hMN hNγ hNRgeo hRNgeo hRQgeo hγlower hγhi hRr hrR hH hHone
      (Finset.nonempty_iff_ne_empty.mpr hFempty) hF hJ
  have hq₀R : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀one : 1 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hrpos : 0 < (r : ℝ) := hR.trans_le hRr
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hPscale (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      N ≤ (P t s : ℝ) ^ (3 : ℝ) ∧ (P t s : ℝ) ≤ x ^ (10 : ℝ) :=
    ⟨(hPbounds t ht s hs).1, (hPbounds t ht s hs).2.1⟩
  have hPsqrt (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      Real.sqrt ((P t s / q₀ : ℕ) : ℝ) ≤ 6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2 :=
    (hPbounds t ht s hs).2.2
  let D : ℝ := x ^ (ρ / 100)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  have hDone : 1 ≤ D := Real.one_le_rpow hxone (by positivity)
  have hPρ (t : ℕ × ℕ) (ht : t ∈ F) (s : ℕ × ℕ) (hs : s ∈ F) :
      (P t s : ℝ) ^ (ρ / 1000) ≤ D := by
    calc
      _ ≤ (x ^ (10 : ℝ)) ^ (ρ / 1000) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hPscale t ht s hs).2 (by positivity)
      _ = D := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
  let G : ℝ := ∑ t ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
      k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ)
  have hG : G ≤ D * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
      (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R) := by
    have hraw := hgcd x hxg r HN KN hrnat hrx hHKx J F hJnat hFnat
    have heq : G = ∑ h ∈ J, ∑ s ∈ F, ∑ k ∈ J, ∑ t ∈ F,
        (Int.gcd (h * (s.1 : ℤ) * (s.2 : ℤ) -
          k * (t.1 : ℤ) * (t.2 : ℤ)) (r : ℤ) : ℝ) := by
      calc
        G = ∑ s ∈ F, ∑ t ∈ F, ∑ h ∈ J, ∑ k ∈ J,
            (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) := Finset.sum_comm
        _ = ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J, ∑ t ∈ F,
            (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) := by
          apply Finset.sum_congr rfl
          intro s _
          exact Finset.sum_comm_cycle.symm
        _ = ∑ h ∈ J, ∑ s ∈ F, ∑ k ∈ J, ∑ t ∈ F,
            (Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) := Finset.sum_comm
        _ = _ := by simp only [Int.gcd_comm]
    rw [heq]
    apply hraw.trans
    change D * (J.card : ℝ) * (F.card : ℝ) * ((HN : ℝ) * (KN : ℝ) + (r : ℝ)) ≤ _
    gcongr
  let B : ℝ := 6 * Real.sqrt R * Q ^ 2 / (q₀ : ℝ) ^ 2
  let A : ℝ := (N / (q₀ : ℝ) / (r : ℝ))
  let E : ℝ := ∑ t ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
    (P t s : ℝ) ^ (ρ / 1000) *
      (Real.sqrt ((P t s / q₀ : ℕ) : ℝ) +
        (N / (q₀ : ℝ)) *
          ((Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
            k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) / (r : ℝ)))
  have hEsum : E ≤ D *
      ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) := by
    calc
      E ≤ ∑ t ∈ F, ∑ s ∈ F, ∑ h ∈ J, ∑ k ∈ J,
          D * (B + A * (Int.gcd (r : ℤ)
            (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ)) := by
        apply Finset.sum_le_sum
        intro t ht
        apply Finset.sum_le_sum
        intro s hs
        apply Finset.sum_le_sum
        intro h _
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul (hPρ t ht s hs) ?_ (by positivity) hDpos.le
        have hh := hPsqrt t ht s hs
        simpa only [A, B, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, add_comm] using
          (add_le_add_right) hh ((N / (q₀ : ℝ)) *
            ((Int.gcd (r : ℤ) (h * (s.1 : ℤ) * (s.2 : ℤ) -
              k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ) / (r : ℝ)))
      _ = _ := sourceHighGamma_four_sum_affine F J D B A
        (fun t s h k => (Int.gcd (r : ℤ)
          (h * (s.1 : ℤ) * (s.2 : ℤ) - k * (t.1 : ℤ) * (t.2 : ℤ)) : ℝ))
  have hEbound : E ≤ D ^ 2 *
      ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
        A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
          (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R)) := by
    apply hEsum.trans
    have hB0 : 0 ≤ B := by dsimp only [B]; positivity
    have hA0 : 0 ≤ A := by dsimp only [A]; positivity
    have hcards : (J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B ≤
        (5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJcard 2)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hFcard 2) (sq_nonneg _) (sq_nonneg _)) hB0
    calc
      D * ((J.card : ℝ) ^ 2 * (F.card : ℝ) ^ 2 * B + A * G) ≤
          D * ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
            A * (D * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
              (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hcards (mul_le_mul_of_nonneg_left hG hA0)) hDpos.le
      _ ≤ D * (D *
          ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
            A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
              (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) := by
        have hh : (5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B ≤
            D * ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B) :=
          le_mul_of_one_le_left (by positivity) hDone
        nlinarith only [mul_le_mul_of_nonneg_left hh hDpos.le]
      _ = _ := by ring
  let U : ℝ := ∑ t ∈ F, ‖∑ n ∈ βℤ.support,
    βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      ∑ h ∈ J, c t h * sourceTheta r q₀ 1 t.1 t.2 a b₁ b₂ ℓ n h‖
  let g : ℝ := (Int.gcd (q₀ : ℤ) ℓ : ℝ)
  let Z : ℝ := Q ^ 2 * N * g / (q₀ : ℝ) ^ 2
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hraw := (hphase r q₀ a b₁ b₂ ⌊TN * N⌋₊ F J
    (fun t ht => (hF t ht).1) ha hb₁ ℓ N t₀ D L hq₀N hDpos.le hL
    (fun t ht s hs => (hPscale t ht s hs).1) ψ hψ hψs hψ0 hψb
    β hβs hβ hψmajor c hc).1
  change U ^ 2 ≤ C₀ * D ^ 4 * g ^ 2 *
    (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * E at hraw
  have hmass : 1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ) ≤ (1 + TN) * N / (q₀ : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ TN * N by positivity)
    calc
      _ ≤ N / (q₀ : ℝ) + (TN * N) / (q₀ : ℝ) :=
        (add_le_add) ((one_le_div hq₀R).mpr hq₀N)
          (div_le_div_of_nonneg_right hf hq₀R.le)
      _ = _ := by ring
  have hMNcost : x ^ (1 - ρ) ≤ M * N := by
    calc
      x ^ (1 - ρ) = x / x ^ ρ := by rw [Real.rpow_sub hxpos, Real.rpow_one]
      _ ≤ x / C := div_le_div_of_nonneg_left hxpos.le hCpos hCpower
      _ ≤ M * N := hMN
  let c₀ := 1 / 2 - 2 * sieveOmega - γ
  have hNloCost : x ^ (1 / 2 - (2 * sieveOmega + c₀)) ≤ N := by
    rw [hNγ]
    dsimp [c₀]; apply Real.rpow_le_rpow_of_exponent_le hxone; linarith
  have hNhiCost : N ≤ x ^ (1 / 2 : ℝ) := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxone hγhi
  have hHcost : H ≤ x ^ ρ * R * Q ^ 2 / M := by
    rw [hH]
    apply div_le_div_of_nonneg_left (by positivity) hM
    exact le_mul_of_one_le_left hM.le hq₀one
  obtain ⟨_, _, _, hcollision, _, hIIcost⟩ := lower_order_normalized_cost_bounds
    x M N R Q H sieveOmega δ (2 * sieveOmega + c₀) c₀ ρ hxgt hM hN hR hQ hHpos.le hρ.le
    hMNcost hNloCost hNhiCost hNR hRN hRQ hHcost
  obtain ⟨hleadCost, hsecondaryCost⟩ := hIIcost (by
    simpa only [sub_add_eq_sub_sub] using hNloCost)
  dsimp only [c₀] at hleadCost hsecondaryCost
  have hlead : H ^ 2 * Q ^ 2 * Real.sqrt R / N ≤ x ^ (-2 * ρ) :=
    hleadCost.trans (Real.rpow_le_rpow_of_exponent_le hxone (by linarith))
  have hsecondary : H ^ 2 / R ≤ x ^ (-2 * ρ) :=
    hsecondaryCost.trans (Real.rpow_le_rpow_of_exponent_le hxone (by linarith))
  have hnormalized := sourceHighGamma_normalized_completion_envelope
    H N R Q (r : ℝ) (q₀ : ℝ) (x ^ (-2 * ρ)) hHpos.le hN hR hQ hRr hq₀one
      hlead hsecondary hcollision
  have hE0 : 0 ≤ E := by dsimp only [E]; positivity
  have hUfinal : U ^ 2 ≤
      (2600 * C₀ * (1 + TN) * L ^ 2) * Z ^ 2 * D ^ 6 * x ^ (-2 * ρ) := by
    clear_value U E
    apply hraw.trans
    calc
      C₀ * D ^ 4 * g ^ 2 * (1 + (⌊TN * N⌋₊ : ℝ) / (q₀ : ℝ)) * L ^ 2 * E ≤
          C₀ * D ^ 4 * g ^ 2 * ((1 + TN) * N / (q₀ : ℝ)) * L ^ 2 *
            (D ^ 2 * ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
              A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
                (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) := by
        gcongr
      _ = (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) *
          ((N / (q₀ : ℝ)) *
            ((5 * H) ^ 2 * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) ^ 2 * B +
              A * (5 * H) * (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
                (8 * H * Q ^ 2 / (q₀ : ℝ) ^ 2 + 2 * R))) := by ring
      _ ≤ (C₀ * (1 + TN) * L ^ 2 * g ^ 2 * D ^ 6) *
          (2600 * (Q ^ 2 * N / (q₀ : ℝ) ^ 2) ^ 2 * (x ^ (-2 * ρ))) :=
        mul_le_mul_of_nonneg_left hnormalized (by positivity)
      _ = _ := by dsimp only [Z]; ring
  have hpower : D ^ 6 * x ^ (-2 * ρ) ≤ x ^ (-ρ) := by
    calc
      D ^ 6 * x ^ (-2 * ρ) = x ^ (6 * (ρ / 100) - 2 * ρ) := by
        dsimp only [D]
        rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
        congr 1
        ring
      _ ≤ x ^ (-ρ) := Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hρ])
  have hKsq : K ^ 2 = 2600 * C₀ * (1 + TN) * L ^ 2 + 1 := by
    exact Real.sq_sqrt (by positivity)
  have hsq : U ^ 2 ≤ (K * Z * x ^ (-ρ / 2)) ^ 2 := by
    clear_value U
    calc
      U ^ 2 ≤ (2600 * C₀ * (1 + TN) * L ^ 2) * Z ^ 2 *
          (D ^ 6 * x ^ (-2 * ρ)) := by simpa only [mul_assoc] using hUfinal
      _ ≤ K ^ 2 * Z ^ 2 * x ^ (-ρ) := by
        gcongr
        · rw [hKsq]
          linarith
      _ = _ := by
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hxpos.le,
          show (-ρ / 2) * ((2 : ℕ) : ℝ) = -ρ by
            simpa only [Nat.cast_ofNat] using
              (div_mul_cancel₀ (-ρ) (by norm_num : (2 : ℝ) ≠ 0))]
  have hfinal : U ≤ K * Z * x ^ (-ρ / 2) :=
    (sq_le_sq₀ hU (by positivity)).mp hsq
  change U ≤ _
  apply hfinal.trans_eq
  dsimp only [Z, g]
  ring

open Classical in
theorem b212_band
    (sieveOmega ρ C cM TM TN T A₀ A₁ LM : ℝ)
    (hω : 0 < sieveOmega) (hρ : 0 < ρ)
    (hmargin : 24 * sieveOmega + 1000 * ρ ≤ 1 / 2)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hTN : 1 ≤ TN) (hT : 1 ≤ T) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 14 → ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        x ^ (-δ - 6 * ρ) * N ≤ R →
        R ≤ x ^ (-4 * ρ) * N →
        R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ρ) →
        24 * sieveOmega + 7 * δ - 5 * γ + 1000 * ρ ≤ -2 →
        8 * sieveOmega + 3 * δ - γ + 1000 * ρ ≤ 0 → γ ≤ 1 / 2 →
      ∀ q₀ a b₁ b₂ : ℕ,
        H = x ^ ρ * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          Q ≤ (q₀ * t.2.2.1 : ℕ) ∧ (q₀ * t.2.2.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ 2 * Q) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1) → Nat.Coprime b₁ q₀ →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (t₀ : ℝ) (ψM ψN : ℝ → ℝ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc (-T) T →
        (∀ t : ℝ, 0 ≤ ψN t) →
        (∀ t : ℝ, |ψN t| ≤ A₀ ∧ |deriv ψN t| ≤ A₁) →
      ∀ (β : ℕ →₀ ℂ), β.support ⊆ Finset.Icc 1 ⌊TN * N⌋₊ →
        (∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ρ / 100)) →
        (∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - t₀) / N)) →
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
        t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2
      (∑ t ∈ 𝒜,
        ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
          ((M : ℂ) / (P t : ℂ)) *
            ∑ n ∈ βℤ.support.filter (fun n =>
              Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
              Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
              βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
                (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                  ∑ h ∈ J, sourcePhi ψM M (P t) h *
                    sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖) ≤
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) * x ^ (-ρ / 2) := by
  have hTM : 0 < TM := hcM.trans_le hMT
  have hPhiBound : 0 ≤ TM * LM := mul_nonneg hTM.le hLM
  obtain ⟨K, X, hK, hX, hnear⟩ := b212_power
    sieveOmega ρ C T TN A₀ A₁ (TM * LM) hω hρ hmargin hC hT hTN hA₀ hA₁ hPhiBound
  refine ⟨2 * K, X, mul_pos (by norm_num) hK, hX, ?_⟩
  intro x hx δ hδ hδmax M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγsec hγhi
    q₀ a b₁ b₂ hH hHone 𝒜 J h𝒜 hJ ha hb₁ ν hν ℓ t₀ ψM ψN hψMs hψMb
    hψN hψNs hψN0 hψNb β hβs hβ hψmajor βℤ P
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  by_cases h𝒜empty : 𝒜 = ∅
  · simp only [h𝒜empty, Finset.sum_empty]
    positivity
  obtain ⟨t₀', ht₀'⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒜empty
  have hsf := (h𝒜 t₀' ht₀').2.2.2.2.1
  have hq₀ : 0 < q₀ :=
    Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_left.of_mul_left.of_mul_right.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hPhi (d : ℕ) (h : ℤ) : ‖sourcePhi ψM M d h‖ ≤ TM * LM := by
    have hb := sourcePhiRealFactor_sampling_and_norm cM TM M LM hcM hMT hM hLM
      ψM hψMs hψMb d h
    have heq := hb.2.1 1
    simp only [Nat.cast_one, Nat.one_mul] at heq
    simpa only [heq] using hb.2.2 (1 : ℝ)
  let Rs : Finset ℕ := 𝒜.image Prod.fst
  let F : ℕ → Finset (ℕ × ℕ) := fun r =>
    (𝒜.filter (fun t => t.1 = r)).image (fun t => t.2.2)
  let w : ℕ → (ℕ × ℕ) → ℝ := fun r q =>
    ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, sourcePhi ψM M (r * q₀ * q.1 * q.2) h *
          sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖
  have hw (r : ℕ) (q : ℕ × ℕ) : 0 ≤ w r q := norm_nonneg _
  have hF (r : ℕ) (q : ℕ × ℕ) (hq : q ∈ F r) :
      Squarefree (r * q₀ * q.1 * q.2) ∧
        Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
        Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, _, _, _, hsf, _, _, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩ := h𝒜 t htA
    refine ⟨?_, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩
    simpa only [hu, Nat.mul_one, htr] using hsf
  have hrow (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜) := by
    obtain ⟨hu, hr, hv, hq₂, _, hRr, _, hQ₁, _, hQ₂, _⟩ := h𝒜 t ht
    have hraw := sourceHighGamma_weighted_row_norm t.1 q₀ t.2.1 t.2.2.1 t.2.2.2
      a b₁ b₂ ℓ M R Q hM hR hQ hr hq₀ (by omega) hv hq₂ hRr
      (by simpa only [hu, Nat.mul_one] using hQ₁) hQ₂
      (ν (q₀ * t.2.1 * t.2.2.1, t.1)) (ν (q₀ * t.2.2.2, t.1))
      (hν t ht).1 (hν t ht).2 βℤ.support J βℤ (fun h => sourcePhi ψM M (P t) h)
    dsimp only at hraw
    conv_rhs at hraw => simp only [P, hu, Nat.mul_one]
    exact hraw
  have hlocal (r : ℕ) (hr : r ∈ Rs) :
      (∑ q ∈ F r, w r q) ≤
        K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨_, _, _, _, _, hRr, hrR, _, _, _, _⟩ := h𝒜 t ht
    exact hnear x hx δ hδ hδmax M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQ hγlo hγsec hγhi
      t.1 q₀ a b₁ b₂ hRr hrR hH hHone (F t.1) J (hF t.1) hJ (ha t ht) hb₁
      ℓ t₀ ψN hψN hψNs hψN0 hψNb β hβs hβ hψmajor
      (fun q h => sourcePhi ψM M (t.1 * q₀ * q.1 * q.2) h)
      (fun _ _ h _ => hPhi _ h)
  have hsumr (r : ℕ) :
      (∑ t ∈ 𝒜.filter (fun t => t.1 = r), w t.1 t.2.2) = ∑ q ∈ F r, w r q := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2)
        (𝒜.filter (fun t => t.1 = r) : Set _) := by
      intro t ht s hs heq
      obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsA, hsr⟩ := Finset.mem_filter.mp hs
      exact Prod.ext (htr.trans hsr.symm)
        (Prod.ext ((h𝒜 t htA).1.trans (h𝒜 s hsA).1.symm) heq)
    calc
      _ = ∑ t ∈ 𝒜.filter (fun t => t.1 = r), w r t.2.2 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      _ = _ := (Finset.sum_image hinj).symm
  have hRcard : (Rs.card : ℝ) ≤ 2 * R := by
    have hsub : Rs ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨_, hr, _, _, _, _, hrR, _, _, _, _⟩ := h𝒜 t ht
      exact Finset.mem_Icc.mpr ⟨hr, (Nat.le_floor_iff (by positivity)).mpr hrR⟩
    have hh : Rs.card ≤ ⌊2 * R⌋₊ := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))
  have hfamily : (∑ t ∈ 𝒜, w t.1 t.2.2) ≤
      (2 * R) * (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
        (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2)) := by
    calc
      _ = ∑ r ∈ Rs, ∑ t ∈ 𝒜.filter (fun t => t.1 = r), w t.1 t.2.2 :=
        (Finset.sum_fiberwise_of_maps_to (s := 𝒜) (t := Rs) (g := Prod.fst)
          (fun t ht => Finset.mem_image_of_mem Prod.fst ht) _).symm
      _ = ∑ r ∈ Rs, ∑ q ∈ F r, w r q := Finset.sum_congr rfl (fun r _ => hsumr r)
      _ ≤ ∑ _r ∈ Rs,
          K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2) :=
        Finset.sum_le_sum hlocal
      _ = (Rs.card : ℝ) *
          (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hRcard (by positivity)
  calc
    _ ≤ ∑ t ∈ 𝒜, (M * (q₀ : ℝ) / (R * Q ^ 2)) * w t.1 t.2.2 := Finset.sum_le_sum hrow
    _ = (M * (q₀ : ℝ) / (R * Q ^ 2)) * ∑ t ∈ 𝒜, w t.1 t.2.2 := (Finset.mul_sum ..).symm
    _ ≤ (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ((2 * R) * (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
          (q₀ : ℝ) ^ 2 * x ^ (-ρ / 2))) :=
      mul_le_mul_of_nonneg_left hfamily (by positivity)
    _ = _ := by field_simp [hR.ne', hQ.ne', hqpos.ne']

theorem b212_rough
    (sieveOmega ε C cM TM cN TN : ℝ)
    (hω : 0 < sieveOmega) (hε : 0 < ε)
    (hmargin : 24 * sieveOmega + 1000 * ε ≤ 1 / 2)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hcN : 0 < cN) (hNT : cN ≤ TN)
    (dα dβ : ℕ) (Eα Eβ A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ X₀ : ℝ, Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 14 → ∀ (M N R Q γ : ℝ),
      0 < M → 0 < N → 0 < R → 0 < Q →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      24 * sieveOmega + 7 * δ - 5 * γ + 1000 * ε ≤ -2 →
      8 * sieveOmega + 3 * δ - γ + 1000 * ε ≤ 0 →
      γ ≤ 1 / 2 →
      x ^ (-δ - 6 * ε) * N ≤ R →
      R ≤ x ^ (-4 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q →
      R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ε) →
      ∀ (α β : ℕ →₀ ℂ),
      (∀ n ∈ α.support,
        cM * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ TM * M ∧
        ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ Eα) →
      (∀ n ∈ β.support,
        cN * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ TN * N ∧
        ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ dβ * (Real.log x) ^ Eβ) →
      ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S,
        0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧

        (∀ t ∈ p.1.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
      ∀ (a b₁ b₂ : ℕ),
      (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
      (∑ p ∈ S,
        ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ≤
          η * (M * N) * (Real.log x) ^ (-A)
:= by
  classical
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTMpos : 0 < TM := hcM.trans_le hMT
  have hTNpos : 0 < TN := hcN.trans_le hNT
  have hεhalf : ε < 1 / 2 := by
    linarith only [hmargin, hω, hε]
  have hεone : ε ≤ 1 := by linarith only [hεhalf]
  let δ₀ : ℝ := 1 / 12
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; positivity
  obtain ⟨ψM, hψM, hsM, hMnonneg, hMmajor, hMderivatives⟩ := opening_majorant cM TM hcM hMT
  obtain ⟨ψN, hψN, hsN, hNnonneg, hNmajor, hNderivatives⟩ := opening_majorant cN TN hcN hNT
  choose CM hCM hCMbound using hMderivatives
  choose CN hCN hCNbound using hNderivatives
  let C₀ : ℝ := 4 * (C + TM + TN + 1)
  have hC₀four : 4 ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hC₀ : 1 ≤ C₀ := by linarith
  have hC₀pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hCC₀ : C ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hTN₀ : 2 * TN ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hMinterval : cM / 2 ≤ 2 * TM := by linarith
  have hNinterval : cN / 2 ≤ 2 * TN := by linarith
  have hC₀two : 2 ≤ C₀ := (by norm_num : (2 : ℝ) ≤ 4).trans hC₀four
  obtain ⟨Knear, Xnear, hKnear, hXnear, hNearAt⟩ :=
    b212_band sieveOmega ε C₀ (cM / 2) (2 * TM)
      C₀ C₀ (CN 0) (CN 1) (CM 0)
      hω hε hmargin hC₀ (by positivity) hMinterval
      hC₀ hC₀ (hCN 0) (hCN 1) (hCM 0)
  let Kband := Knear
  let Xband := Xnear
  have hKband : 0 < Kband := hKnear
  have hNearK : Knear ≤ Kband := le_rfl
  have hψN1 : ContDiff ℝ 1 ψN := hψN.of_le (by simp)
  have hsNsym : Function.support ψN ⊆ Set.Icc (-C₀) C₀ :=
    hsN.trans (Set.Icc_subset_Icc (by linarith only [hcN, hC₀pos]) hTN₀)
  have hMbound : ∀ t : ℝ, |ψM t| ≤ CM 0 := by
    intro t
    simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using hCMbound 0 t
  have hNbound : ∀ t : ℝ, |ψN t| ≤ CN 0 ∧ |deriv ψN t| ≤ CN 1 := by
    intro t
    exact ⟨by simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using hCNbound 0 t,
      by simpa only [iteratedDeriv_one, Real.norm_eq_abs] using hCNbound 1 t⟩
  have hBetaAt := opening_high_beta_subpower dβ Eβ C TN ε hCpos.le hTNpos hε
  obtain ⟨Kα, Fα, hKα, hMomentAt⟩ := opening_moment dα Eα C TM hCpos.le hTMpos
  let D : ℝ := 2 * A + |Fα| + 2
  have hD : 0 < D := by dsimp only [D]; positivity
  let k : ℕ := Nat.ceil ((1 + ((2 * dβ + 5 : ℕ) : ℝ) * 2 + 2) / ε)
  let Ltail : ℝ := max (CM 0) (CM (k + 2))
  have hLtail : 0 ≤ Ltail := (hCM 0).trans (le_max_left _ _)
  have hTailAt := (opening_padded_truncation dβ Eβ 2 C ε 1
    (by norm_num) hCpos.le hε (by norm_num)).2
      (cM / 2) (2 * TM) Ltail 0 (by positivity) hMinterval hLtail
  let Lzero : ℝ := max (CM 0) (max (CM 1) (CM 2))
  have hLzero : 0 ≤ Lzero := (hCM 0).trans (le_max_left _ _)
  have hZeroAt := opening_zero_mode dβ Eβ C TN (2 * TM) Lzero ε D
    hCpos hTNpos (by positivity) hLzero hε ψM (hψM.of_le (by simp))
    (hsM.trans (Set.Icc_subset_Icc_left (by linarith))) (by
      intro t
      refine ⟨(by simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using
        (hCMbound 0 t).trans (le_max_left _ _)), ?_, ?_⟩
      · simpa only [iteratedDeriv_one, Real.norm_eq_abs] using
          (hCMbound 1 t).trans ((le_max_left _ _).trans (le_max_right _ _))
      · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero,
          Real.norm_eq_abs] using
          (hCMbound 2 t).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hDiagonalAt := opening_lower_diagonal dβ sieveOmega δ₀ ε C₀
    (2 * TM) C (CM 0) Eβ 0 D hω hδ₀ hε hC₀ (by positivity) hCpos.le (hCM 0) hD.le
  let Bcount : ℝ := 2 + 4 / Real.log 2
  have hBcount : 0 < Bcount := by
    dsimp only [Bcount]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let Koff : ℝ := 36 * Kband * Bcount ^ 2 * (2 * TN)
  have hKoff : 0 < Koff := by dsimp only [Koff]; positivity
  have hLogAbsorb (K E ρ : ℝ) (hρ : 0 < ρ) :
      ∀ᶠ x : ℝ in Filter.atTop, K * (Real.log x) ^ E ≤ x ^ ρ := by
    clear * - hρ
    filter_upwards [((isLittleO_log_rpow_rpow_atTop E hρ).const_mul_left K).eventuallyLE,
      Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 ρ)] using hx)
  have hmain : ∀ᶠ x : ℝ in Filter.atTop,
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 14 → ∀ (M N R Q γ : ℝ), 0 < M → 0 < N → 0 < R → 0 < Q →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      24 * sieveOmega + 7 * δ - 5 * γ + 1000 * ε ≤ -2 →
      8 * sieveOmega + 3 * δ - γ + 1000 * ε ≤ 0 →
      γ ≤ 1 / 2 →
      x ^ (-δ - 6 * ε) * N ≤ R → R ≤ x ^ (-4 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q → R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ε) →
      ∀ (α β : ℕ →₀ ℂ),
      (∀ n ∈ α.support, cM * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ TM * M ∧
        ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ Eα) →
      (∀ n ∈ β.support, cN * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ TN * N ∧
        ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ dβ * (Real.log x) ^ Eβ) →
      ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧

        (∀ t ∈ p.1.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
      ∀ (a b₁ b₂ : ℕ), (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
      (∑ p ∈ S, ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ≤
        η * (M * N) * (Real.log x) ^ (-A) := by
    filter_upwards [opening_lower_scale_resources C₀ sieveOmega δ₀ ε 1 hC₀ hω hδ₀ hε hεhalf
      (by linarith only [hmargin,hω]),
      hMomentAt, hBetaAt, hZeroAt, hDiagonalAt, hTailAt,
      hLogAbsorb Koff (4 + D) (ε / 4) (by positivity),
      hLogAbsorb 1 D 1 zero_lt_one,
      Filter.eventually_ge_atTop Xband,
      Filter.eventually_ge_atTop (max (C₀ ^ 2) (max (2 * TN)
        (Real.exp (max 1 (26 * Kα / η ^ 2)))))]
      with x hscales hmomentAt hbetaAt hzeroAt hdiagonalAt htailAt hoffAbsorb
        htailAbsorb hxband hxlarge
    obtain ⟨hxexp, hxtwo, htarget, hscaleAt⟩ := hscales
    have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hxtwo
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxexp
    have hlog0 : 0 < Real.log x := zero_lt_one.trans_le hlog1
    have hC₀square : C₀ ^ 2 ≤ x := (le_max_left _ _).trans hxlarge
    have hTNx : 2 * TN ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxlarge)
    intro δ hδ hδmax M N R Q γ hM hN hR hQ hMNlo hMNhi hNγ hγlo hγsec hγhi hNR hRhi hRQlo hRQhi
      α β hα hβ S hS a b₁ b₂ hprim
    have hMNlo₀ : x / C₀ ≤ M * N :=
      (div_le_div_of_nonneg_left hx0.le hCpos hCC₀).trans hMNlo
    have hMNhi₀ : M * N ≤ C₀ * x := hMNhi.trans
      (mul_le_mul_of_nonneg_right hCC₀ hx0.le)
    have hNR₀ : N ≤ C₀ * x ^ (δ₀ + 4 * ε) * R := by
      have hmul := mul_le_mul_of_nonneg_left hNR
        (Real.rpow_nonneg hx0.le (δ + 6 * ε))
      have hcancel : x ^ (δ + 6 * ε) * (x ^ (-δ - 6 * ε) * N) = N := by
        rw [← mul_assoc, ← Real.rpow_add hx0]
        simp only [show δ + 6 * ε + (-δ - 6 * ε) = 0 by ring, Real.rpow_zero, one_mul]
      rw [hcancel] at hmul
      calc
        N ≤ x ^ (δ + 6 * ε) * R := hmul
        _ ≤ C₀ * (x ^ (δ + 6 * ε) * R) :=
          le_mul_of_one_le_left (by positivity) hC₀
        _ = C₀ * x ^ (δ + 6 * ε) * R := by ring
        _ ≤ C₀ * x ^ (δ₀ + 4 * ε) * R := by
          dsimp only [δ₀]
          gcongr C₀ * x ^ ?_ * R
          linarith only [hδmax,hmargin,hω]
    have hRhi₀ : R ≤ C₀ * x ^ (-2 * ε) * N := hRhi.trans (by
      calc
        x ^ (-4 * ε) * N ≤ x ^ (-2 * ε) * N := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) hN.le
        _ ≤ C₀ * (x ^ (-2 * ε) * N) := le_mul_of_one_le_left (by positivity) hC₀
        _ = _ := by ring)
    have hRQlo₀ : x ^ (1 / 2 - ε) ≤ C₀ * R * Q := hRQlo.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₀ hR.le) hQ.le)
    have hRQhi₀ : R * Q ≤ C₀ * x ^ (1 / 2 + 2 * sieveOmega + ε) := hRQhi.trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hC₀)
    have hγresource : 1 / 4 + 2 * sieveOmega + δ₀ + 5 * ε ≤ γ := by
      dsimp only [δ₀]
      linarith only [hγlo,hω,hδ,hε]
    have hγdiagonal : 4 * sieveOmega + δ₀ + 6 * ε ≤ γ := by
      dsimp only [δ₀]
      linarith only [hγlo,hω,hδ,hε]
    obtain ⟨hNone, hNx, hMone, hMx, hRx, hQx, hMshort⟩ :=
      hscaleAt M N R Q γ hM hN hR hQ hMNlo₀ hMNhi₀ hNγ
        hγresource hγhi hNR₀ hRhi₀ hRQhi₀
    have hSsimple : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) := by
      intro p hp
      exact ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1⟩
    have hScoprime : ∀ p ∈ S, Nat.Coprime p.1 p.2 :=
      fun p hp => Nat.coprime_of_squarefree_mul (hSsimple p hp).2.2
    have hβpos (n : ℕ) (hn : n ∈ β.support) : 0 < n := by
      exact_mod_cast (mul_pos hcN hN).trans_le (hβ n hn).1
    have hαpos (n : ℕ) (hn : n ∈ α.support) : 0 < n := by
      exact_mod_cast (mul_pos hcM hM).trans_le (hα n hn).1
    let NI : ℕ := ⌊TN * N⌋₊
    have hβsupport : β.support ⊆ Finset.Icc 1 NI := fun n hn =>
      Finset.mem_Icc.mpr ⟨hβpos n hn, Nat.le_floor (hβ n hn).2.1⟩
    have hNI : (NI : ℝ) ≤ TN * N := Nat.floor_le (by positivity)
    have hNIx : (NI : ℝ) ≤ x ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      calc
        (NI : ℝ) ≤ TN * N := hNI
        _ ≤ x * x := mul_le_mul (by linarith only [hTNx, hTNpos]) hNx hN.le hx0.le
        _ = x ^ 2 := (pow_two x).symm
    have hNIscale : (NI : ℝ) ≤ C₀ * N := hNI.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hTN₀, hTNpos]) hN.le)
    let sm : Finset ℕ := Finset.Icc 1 ⌊(2 * TM) * M⌋₊
    let w : ℕ → ℝ := fun n => ψM ((n : ℝ) / M)
    have hsm : α.support ⊆ sm := by
      intro n hn
      refine Finset.mem_Icc.mpr ⟨hαpos n hn, Nat.le_floor ?_⟩
      exact (hα n hn).2.1.trans (by nlinarith only [hTMpos, hM])
    have hw0 : ∀ n ∈ sm, 0 ≤ w n := fun n _ => hMnonneg _
    have hw1 : ∀ n ∈ α.support, 1 ≤ w n := by
      intro n hn
      exact hMmajor _ ⟨(le_div_iff₀ hM).mpr (hα n hn).1,
        (div_le_iff₀ hM).mpr (hα n hn).2.1⟩
    have hψNmajor : ∀ n ∈ β.support, 1 ≤ ψN ((n : ℝ) / N) := by
      intro n hn
      exact hNmajor _ ⟨(le_div_iff₀ hN).mpr (hβ n hn).1,
        (div_le_iff₀ hN).mpr (hβ n hn).2.1⟩
    have hαmoment := hmomentAt M hM hMx α (fun n hn =>
      ⟨hαpos n hn, (hα n hn).2.1, (hα n hn).2.2⟩)
    let H : ℕ → ℝ := fun g => x ^ ε * R * Q ^ 2 / ((g : ℝ) * M)
    let u : ℕ → ℕ → ℕ := fun _ _ => 1
    let shells : ℕ → ℕ := fun g => if H g < 1 then 0 else Nat.log 2 ⌊H g⌋₊ + 1
    let J : ℕ → Finset ℤ := fun g =>
      (Finset.Ioo (-((2 : ℤ) ^ shells g)) ((2 : ℤ) ^ shells g)).erase 0

    have hu : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.2 = p₂.2 →
        let g := Nat.gcd p₁.1 p₂.1
        0 < u g (p₁.1 / g) ∧ u g (p₁.1 / g) ∣ p₁.1 / g := by
      intro p₁ hp₁ p₂ hp₂ _ g
      exact ⟨Nat.one_pos, one_dvd _⟩
    let Ω : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (S ×ˢ S).filter (fun p => p.1.2 = p.2.2)
    let G : Finset ℕ := Ω.image (fun p => Nat.gcd p.1.1 p.2.1)
    let 𝒜 : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g =>
      (Ω.filter (fun p => Nat.gcd p.1.1 p.2.1 = g)).image (fun p =>
        (p.1.2, u g (p.1.1 / g), (p.1.1 / g) / u g (p.1.1 / g), p.2.1 / g))
    let γβ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
    let L : ℕ → Finset ℤ := fun r =>
      ((γβ.support ×ˢ γβ.support).filter
        (fun p => p.1 ≠ p.2 ∧ Int.ModEq (r : ℤ) p.1 p.2)).image
          (fun p => (p.2 - p.1) / (r : ℤ))
    let LI : ℕ := ⌊(2 * TN) * N / R⌋₊
    let Lall : Finset ℤ := (Finset.Icc (-(LI : ℤ)) (LI : ℤ)).erase 0
    let bins : ℕ → Finset ℕ := fun g => (𝒜 g).image (fun t => Nat.log 2 t.2.1)
    let block : ℕ → ℤ → ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g ℓ i =>
      (𝒜 g).filter (fun t => ℓ ∈ L t.1 ∧ Nat.log 2 t.2.1 = i)
    have hfactor := mixedFourier_offDiagonal_gcd_shift_factorization
      sm w S β (fun _ => 0) a b₁ b₂ J u hSsimple hprim hu
    have hGdata (g : ℕ) (hg : g ∈ G) :
        0 < g ∧ Squarefree g ∧ (g : ℝ) ≤ 2 * Q ∧
        Nat.Coprime (a * b₁ * b₂) g ∧
        ∀ p ∈ g.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (p : ℝ) := by
      obtain ⟨p, hpΩ, hpg⟩ := Finset.mem_image.mp hg
      obtain ⟨hp₁, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpΩ).1
      obtain ⟨hq, _, hsf, _, hqhi, _, _, hrough⟩ := hS p.1 hp₁
      have hgdvd : g ∣ p.1.1 := by
        rw [← hpg]
        exact Nat.gcd_dvd_left _ _
      have hgpos : 0 < g := by
        rw [← hpg]
        exact Nat.gcd_pos_of_pos_left _ hq
      have hgle : (g : ℝ) ≤ (p.1.1 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hq hgdvd
      refine ⟨hgpos, hsf.of_mul_left.squarefree_of_dvd hgdvd, hgle.trans hqhi,
        (hprim p.1 hp₁).of_dvd_right (dvd_mul_of_dvd_left hgdvd p.1.2), ?_⟩
      intro t ht
      exact hrough t (Nat.primeFactors_mono hgdvd hq.ne' ht)
    have hLall : ∀ r ∈ S.image Prod.snd, L r ⊆ Lall := by
      intro r hr ℓ hℓ
      have hℓne : ℓ ≠ 0 := (hfactor.2.1 r hr ℓ hℓ).1
      have hsupport0 : β.support ⊆ Finset.Icc 0 (0 + NI) := by
        intro n hn
        exact Finset.mem_Icc.mpr
          ⟨Nat.zero_le n, by simpa only [zero_add] using (Finset.mem_Icc.mp (hβsupport hn)).2⟩
      have hnat : ℓ.natAbs * r ≤ NI := hfactor.2.2.1 0 NI hsupport0 r hr ℓ hℓ
      have hRr : R ≤ (r : ℝ) := by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨_, _, _, _, _, hrlow, _, _⟩ := hS p hp
        exact hrlow
      have hreal : (ℓ.natAbs : ℝ) * (r : ℝ) ≤ (NI : ℝ) := by exact_mod_cast hnat
      have hratio : (ℓ.natAbs : ℝ) ≤ (2 * TN) * N / R := by
        apply (le_div_iff₀ hR).2
        calc
          (ℓ.natAbs : ℝ) * R ≤ (ℓ.natAbs : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hRr (Nat.cast_nonneg _)
          _ ≤ (NI : ℝ) := hreal
          _ ≤ TN * N := hNI
          _ ≤ (2 * TN) * N :=
            mul_le_mul_of_nonneg_right (by linarith only [hTNpos]) hN.le
      have hℓLI : ℓ.natAbs ≤ LI := Nat.le_floor hratio
      have hℓabs : |ℓ| ≤ (LI : ℤ) := by
        have hh : (ℓ.natAbs : ℤ) ≤ (LI : ℤ) := by exact_mod_cast hℓLI
        simpa only [Int.natCast_natAbs] using hh
      exact Finset.mem_erase.mpr ⟨hℓne, Finset.mem_Icc.mpr (abs_le.mp hℓabs)⟩

    have hBins (g : ℕ) (hg : g ∈ G) :
        ((bins g).card : ℝ) ≤ Bcount * Real.log x := by
      have hgpos := (hGdata g hg).1
      have hQsquare : 2 * Q ≤ x ^ 2 :=
        (opening_frequency_cutoff_power_bounds x ε M R Q g hxtwo hεone hMone
          hR.le hQ.le hRx hQx hgpos).2
      have hsubset : bins g ⊆ Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1) := by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨_, huPos, _, _, htS, _, _, _, _, _⟩ := (hfactor.1 g hg).2 t ht
        have hqPos : 0 < g * t.2.1 * t.2.2.1 := (hSsimple _ htS).1
        have huDvd : t.2.1 ∣ g * t.2.1 * t.2.2.1 :=
          dvd_mul_of_dvd_left (dvd_mul_left t.2.1 g) t.2.2.1
        have huUpper : (t.2.1 : ℝ) ≤ x ^ 2 := by
          calc
            (t.2.1 : ℝ) ≤ ((g * t.2.1 * t.2.2.1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_of_dvd hqPos huDvd
            _ ≤ 2 * Q := by
              obtain ⟨_, _, _, _, hqhi, _, _, _⟩ := hS _ htS
              exact hqhi
            _ ≤ x ^ 2 := hQsquare
        simpa only [Nat.log2_eq_log_two] using
          (opening_selected_dyadic_log_budget x hx1 t.2.1 huPos huUpper).1
      have hcard : ((bins g).card : ℝ) ≤
          ((Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      have hbudget := (opening_selected_dyadic_log_budget x hx1 1 (by decide)
        (by simpa only [Nat.cast_one] using
          (show (1 : ℝ) ≤ x ^ 2 from by nlinarith only [hxtwo]))).2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hnonneg : 0 ≤ (2 / Real.log 2) * Real.log x := by positivity
      calc
        ((bins g).card : ℝ) ≤ 2 * Real.log x / Real.log 2 + 1 := hcard.trans hbudget
        _ = (2 / Real.log 2) * Real.log x + 1 := by ring
        _ ≤ (2 / Real.log 2) * Real.log x + Real.log x := add_le_add_right hlog1 _
        _ ≤ 2 * ((2 / Real.log 2) * Real.log x + Real.log x) := by
          linarith only [hnonneg, hlog0.le]
        _ = Bcount * Real.log x := by dsimp only [Bcount]; ring
    have hShells (g : ℕ) (hg : g ∈ G) : (shells g : ℝ) ≤ Bcount * Real.log x := by
      have hupper := (opening_frequency_cutoff_power_bounds x ε M R Q g
        hxtwo hεone hMone hR.le hQ.le
        hRx hQx (hGdata g hg).1).1
      have hupperReal : H g ≤ x ^ (4 : ℝ) := by
        simpa only [H, Real.rpow_ofNat] using hupper
      simpa only [shells, Bcount] using opening_padded_count x (H g) hxexp hupperReal
    let Ebase : ℝ := M * N ^ 2 / R * (Real.log x) ^ (-D)
    have hEbase : 0 ≤ Ebase := by dsimp only [Ebase]; positivity
    have hSwitch (q : ℕ) (hq : Nat.Coprime (a * b₁ * b₂) q)
        (b : ℕ) (hb : b ∈ ({b₁, b₂} : Finset ℕ))
        (b' : ℕ) (hb' : b' ∈ ({b₁, b₂} : Finset ℕ)) :
        Nat.Coprime (a * b * b') q := by
      have ha : Nat.Coprime a q := hq.coprime_mul_right.coprime_mul_right
      have h₁ : Nat.Coprime b₁ q := hq.coprime_mul_right.coprime_mul_left
      have h₂ : Nat.Coprime b₂ q := hq.coprime_mul_left
      have hside (z : ℕ) (hz : z ∈ ({b₁, b₂} : Finset ℕ)) : Nat.Coprime z q := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h₁
        · exact h₂
      exact (ha.mul_left (hside b hb)).mul_left (hside b' hb')
    have hOffDiagonalBound (c : ℕ × ℕ → ℂ)
        (hc : ∀ p ∈ S, ‖c p‖ ≤ 1)
        (b : ℕ) (hb : b ∈ ({b₁, b₂} : Finset ℕ))
        (b' : ℕ) (hb' : b' ∈ ({b₁, b₂} : Finset ℕ)) :
        ‖∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  if n₁ = n₂ then 0 else
                    β n₁ * star (β n₂) *
                      ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                        mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b b' n₁ n₂
                          ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)‖ ≤ Ebase := by
      clear htailAt hzeroAt hdiagonalAt hαmoment
      have hprimSides : ∀ p ∈ S, Nat.Coprime (a * b * b') (p.1 * p.2) :=
        fun p hp => hSwitch _ (hprim p hp) b hb b' hb'
      let F : ℕ → ℤ → Finset (ℕ × ℕ × ℕ × ℕ) → Finset ℤ → ℂ :=
        fun g ℓ B J' =>
          ∑ t ∈ B,
            c (g * t.2.1 * t.2.2.1, t.1) * star (c (g * t.2.2.2, t.1)) *
              ((M : ℂ) / ((t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℂ)) *
                ∑ n ∈ γβ.support.filter (fun n =>
                  Int.gcd n ((t.1 * g * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
                  Int.gcd (n + ℓ * (t.1 : ℤ)) ((g * t.2.2.2 : ℕ) : ℤ) = 1),
                  γβ n * star (γβ (n + ℓ * (t.1 : ℤ))) *
                    (sourceCompatibility t.1 g b b' ℓ n : ℂ) *
                      ∑ h ∈ J', sourcePhi ψM M
                        (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) h *
                          sourceTheta t.1 g t.2.1 t.2.2.1 t.2.2.2 a b b' ℓ n h
      let Jpos : ℕ → Finset ℤ := fun j =>
        Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1))
      let Jneg : ℕ → Finset ℤ := fun j =>
        Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j))
      let Fband : ℕ → ℤ → ℕ → ℕ → Bool → ℂ := fun g ℓ i j side =>
        F g ℓ (block g ℓ i) (if side then Jneg j else Jpos j)
      have hPoint : ∀ g ∈ G, ∀ ℓ ∈ (Finset.Icc (-(LI : ℤ)) (LI : ℤ)).erase 0,
          ∀ i ∈ bins g, ∀ j ∈ Finset.range (shells g), ∀ side : Bool,
            ‖Fband g ℓ i j side‖ ≤
              Kband * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) *
                x ^ (-ε / 4) := by
        intro g hg ℓ _hℓ i _hi j hj side
        have hgpos : 0 < g := (hGdata g hg).1
        by_cases hempty : block g ℓ i = ∅
        · simp only [Fband, F, hempty, Finset.sum_empty, norm_zero]
          positivity
        have hHone : 1 ≤ H g := by
          by_contra hbad
          have hsmallH : H g < 1 := lt_of_not_ge hbad
          simp [shells, hsmallH] at hj
        have hBlockGpos : 0 < (g : ℝ) := by exact_mod_cast hgpos
        have hBlockHpos : 0 < H g := zero_lt_one.trans_le hHone
        have hBlockTwo : (2 : ℝ) ≤ C₀ := (by norm_num : (2 : ℝ) ≤ 4).trans hC₀four
        have hPhase : ∀ t ∈ block g ℓ i,
            ‖c (g * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
            ‖c (g * t.2.2.2, t.1)‖ ≤ 1 := by
          intro t ht
          obtain ⟨_, _, _, _, hp₁, hp₂, _, _, _, _⟩ :=
            (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
          exact ⟨hc _ hp₁, hc _ hp₂⟩
        have hPrimitive : ∀ t ∈ block g ℓ i, Nat.Coprime a t.1 := by
          intro t ht
          obtain ⟨_, _, _, _, hp₁, _, _, _, _, _⟩ :=
            (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
          have hp := hprimSides _ hp₁
          exact hp.coprime_mul_right.coprime_mul_right.of_dvd_right (dvd_mul_left _ _)
        have hbg : Nat.Coprime b g :=
          (hSwitch _ (hGdata g hg).2.2.2.1 b hb b' hb').coprime_mul_right.coprime_mul_left
        have hβCarrier : β.support ⊆ Finset.Icc 1 ⌊C₀ * N⌋₊ := by
          intro n hn
          refine Finset.mem_Icc.mpr ⟨hβpos n hn, Nat.le_floor ?_⟩
          exact (hβ n hn).2.1.trans (mul_le_mul_of_nonneg_right
            (by linarith only [hTN₀, hTNpos]) hN.le)
        have hβBound : ∀ n ∈ β.support, ‖β n‖ ≤ x ^ (ε / 100) := by
          intro n hn
          exact (hβ n hn).2.2.trans (hbetaAt n (hβpos n hn)
            ((hβ n hn).2.1.trans (mul_le_mul_of_nonneg_left hNx hTNpos.le)))
        have hβMajor : ∀ n ∈ β.support, 1 ≤ ψN (((n : ℝ) - 0) / N) := by
          intro n hn
          simpa only [sub_zero] using hψNmajor n hn
        have hjShell : j ∈ Finset.range (Nat.log 2 ⌊H g⌋₊ + 1) := by
          simpa only [shells, ite_eq_right (not_lt_of_ge hHone)] using hj
        have hShellWindow : 1 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ H g :=
          (padded_dyadic_cutoff_bounds (H g) hHone).2.2.2.2.2.2 j hjShell
        have hShellUpper : (2 : ℝ) ^ (j + 1) ≤ 2 * H g := by
          calc
            (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ, mul_comm]
            _ ≤ 2 * H g := mul_le_mul_of_nonneg_left hShellWindow.2 zero_le_two
        have hJband : ∀ h ∈ (if side then Jneg j else Jpos j),
            h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H g := by
          intro h hh
          cases side with
          | false =>
            change h ∈ Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1)) at hh
            have hmem := Finset.mem_Ico.mp hh
            have hpos : 0 < h := (pow_pos (by norm_num : (0 : ℤ) < 2) j).trans_le hmem.1
            refine ⟨ne_of_gt hpos, ?_⟩
            have hreal : (h : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hmem.2
            have hrealpos : 0 ≤ (h : ℝ) := by exact_mod_cast hpos.le
            rw [abs_of_nonneg hrealpos]
            exact hreal.le.trans hShellUpper
          | true =>
            change h ∈ Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j)) at hh
            have hmem := Finset.mem_Ioc.mp hh
            have hneg : h < 0 := hmem.2.trans_lt
              (neg_lt_zero.mpr (pow_pos (by norm_num : (0 : ℤ) < 2) j))
            refine ⟨ne_of_lt hneg, ?_⟩
            have hreal : -((2 : ℝ) ^ (j + 1)) < (h : ℝ) := by exact_mod_cast hmem.1
            have hrealneg : (h : ℝ) ≤ 0 := by exact_mod_cast hneg.le
            rw [abs_of_nonpos hrealneg]
            exact (show -(h : ℝ) ≤ (2 : ℝ) ^ (j + 1) by linarith only [hreal]).trans
              hShellUpper
        have hKbound (K : ℝ) (hK : K ≤ Kband) :
            K * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) * x ^ (-ε / 4) ≤
              Kband * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) * x ^ (-ε / 4) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hM.le) hN.le)
                (Nat.cast_nonneg _)) hBlockGpos.le)
            (Real.rpow_nonneg hx0.le _)
        · have hunit (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ block g ℓ i) : t.2.1 = 1 := by
            have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp htA
            rfl
          have hFamily : ∀ t ∈ block g ℓ i,
              t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
              Squarefree (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) ∧
              R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
              Q ≤ ((g * t.2.2.1 : ℕ) : ℝ) ∧
              ((g * t.2.2.1 : ℕ) : ℝ) ≤ 2 * Q ∧
              Q ≤ ((g * t.2.2.2 : ℕ) : ℝ) ∧
              ((g * t.2.2.2 : ℕ) : ℝ) ≤ 2 * Q := by
            intro t ht
            have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
            obtain ⟨hrt, _, htv, htq, htS₁, htS₂, _, _, hsf, _⟩ :=
              (hfactor.1 g hg).2 t htA
            obtain ⟨_, _, _, hq₁lo, hq₁hi, hrlo, hrhi, _⟩ := hS _ htS₁
            obtain ⟨_, _, _, hq₂lo, hq₂hi, _, _, _⟩ := hS _ htS₂
            refine ⟨hunit t ht, hrt, htv, htq, hsf, hrlo, hrhi, ?_, ?_, hq₂lo, hq₂hi⟩
            · simpa only [hunit t ht, Nat.mul_one] using hq₁lo
            · simpa only [hunit t ht, Nat.mul_one] using hq₁hi
          have hraw := hNearAt x hxband δ hδ hδmax
            M N R Q (H g) γ hM hN hR hQ hMNlo₀ hNγ hNR hRhi hRQhi
            hγlo hγsec hγhi g a b b' rfl hHone
            (block g ℓ i) (if side then Jneg j else Jpos j)
            hFamily hJband hPrimitive hbg c hPhase ℓ 0 ψM ψN
            hsM hMbound hψN1 hsNsym hNnonneg hNbound β hβCarrier hβBound hβMajor
          dsimp only at hraw
          dsimp only [Fband, F]
          have hweaken :
              Knear * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) * x ^ (-ε / 2) ≤
                Knear * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) * x ^ (-ε / 4) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε]))
              (by positivity)
          exact (norm_sum_le _ _).trans (hraw.trans (hweaken.trans (hKbound Knear hNearK)))
      have htwoQ : 2 * Q ≤ x ^ 2 := by
        calc
          2 * Q ≤ 2 * x := mul_le_mul_of_nonneg_left hQx (by norm_num)
          _ ≤ x * x := mul_le_mul_of_nonneg_right hxtwo hx0.le
          _ = x ^ 2 := (pow_two x).symm
      have hQI : (⌊2 * Q⌋₊ : ℝ) ≤ x ^ 2 :=
        (Nat.floor_le (by positivity : 0 ≤ 2 * Q)).trans htwoQ
      have hGI : ∀ g ∈ G, 0 < g ∧ g ≤ ⌊2 * Q⌋₊ :=
        fun g hg => ⟨(hGdata g hg).1, Nat.le_floor (hGdata g hg).2.2.1⟩
      have hLI : (LI : ℝ) ≤ (2 * TN) * N / R := Nat.floor_le (by positivity)
      have hsum := opening_summed_bands x (ε / 6) Kband Bcount (2 * TN) M N R
        hxexp hKband.le hBcount.le (by positivity) hM.le hN.le hR
        G ⌊2 * Q⌋₊ LI bins shells Fband hGI hQI hLI hBins hShells (by
          simpa only [show -3 * (ε / 6) / 2 = -ε / 4 by ring] using hPoint)
      have hsplit := opening_off_diagonal_split (cM / 2) (2 * TM) M
        (by positivity) hMinterval hM ψM hsM S β c a b b' shells u
        hSsimple hprimSides hu Lall hLall
      have hLogProduct :
          (Real.log x) ^ (4 + D) * (Real.log x) ^ (-D) = (Real.log x) ^ 4 := by
        rw [← Real.rpow_add hlog0, show (4 + D) + (-D) = (4 : ℝ) by ring]
        norm_num
      have hXProduct : x ^ (ε / 4) * x ^ (-ε / 4) = 1 := by
        rw [← Real.rpow_add hx0, show ε / 4 + (-ε / 4) = 0 by ring,
          Real.rpow_zero]
      have hOffScalar :
          Koff * (Real.log x) ^ 4 * x ^ (-ε / 4) ≤ (Real.log x) ^ (-D) := by
        calc
          _ = (Koff * (Real.log x) ^ (4 + D)) *
              ((Real.log x) ^ (-D) * x ^ (-ε / 4)) := by
            calc
              _ = Koff * ((Real.log x) ^ (4 + D) * (Real.log x) ^ (-D)) *
                  x ^ (-ε / 4) := by rw [hLogProduct]
              _ = _ := by ring
          _ ≤ x ^ (ε / 4) *
              ((Real.log x) ^ (-D) * x ^ (-ε / 4)) :=
            mul_le_mul_of_nonneg_right hoffAbsorb (by positivity)
          _ = (Real.log x) ^ (-D) := by
            calc
              _ = (Real.log x) ^ (-D) *
                  (x ^ (ε / 4) * x ^ (-ε / 4)) := by ring
              _ = _ := by rw [hXProduct, mul_one]
      calc
        _ ≤ ∑ g ∈ G, ∑ ℓ ∈ Lall, ∑ i ∈ bins g, ∑ j ∈ Finset.range (shells g),
            (‖F g ℓ (block g ℓ i) (Jpos j)‖ +
              ‖F g ℓ (block g ℓ i) (Jneg j)‖) := hsplit
        _ ≤ 36 * Kband * Bcount ^ 2 * (2 * TN) * (M * N ^ 2 / R) *
            (Real.log x) ^ 4 * x ^ (-ε / 4) := by
          simpa only [Fband, Bool.false_eq_true, ↓reduceIte,
            show -3 * (ε / 6) / 2 = -ε / 4 by ring] using hsum
        _ = (M * N ^ 2 / R) *
            (Koff * (Real.log x) ^ 4 * x ^ (-ε / 4)) := by
          dsimp only [Koff]
          ring
        _ ≤ (M * N ^ 2 / R) * (Real.log x) ^ (-D) :=
          mul_le_mul_of_nonneg_left hOffScalar (by positivity)
        _ = Ebase := rfl
    clear hNearAt hfactor hGdata hLall hBins hShells hu hψNmajor
    have hbaseOne : 1 ≤ M * N ^ 2 / R := by
      have hRsmall : R ≤ C₀ * N := hRhi₀.trans (by
        have hpow := Real.rpow_le_one_of_one_le_of_nonpos hx1
          (show -2 * ε ≤ 0 by linarith only [hε])
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC₀pos.le) hN.le)
      have hMNbig : C₀ ≤ M * N := by
        calc
          C₀ = C₀ ^ 2 / C₀ := by field_simp
          _ ≤ x / C₀ := div_le_div_of_nonneg_right hC₀square hC₀pos.le
          _ ≤ M * N := hMNlo₀
      apply (le_div_iff₀ hR).mpr
      calc
        1 * R = R := one_mul R
        _ ≤ C₀ * N := hRsmall
        _ ≤ (M * N) * N := mul_le_mul_of_nonneg_right hMNbig hN.le
        _ = M * N ^ 2 := by ring
    have hTailSmall : x ^ (-1 : ℝ) ≤ Ebase := by
      have hlogpower : (Real.log x) ^ D ≤ x := by
        simpa only [one_mul, Real.rpow_one] using htailAbsorb
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hlog0 D) hlogpower
      calc
        x ^ (-1 : ℝ) ≤ (Real.log x) ^ (-D) := by
          simpa only [Real.rpow_neg_one, Real.rpow_neg hlog0.le] using hinv
        _ ≤ M * N ^ 2 / R * (Real.log x) ^ (-D) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hlog0.le _) hbaseOne
    have hRlower : x ^ (-δ₀ - 4 * ε) * N / C₀ ≤ R := by
      calc
        x ^ (-δ₀ - 4 * ε) * N / C₀ = N / (C₀ * x ^ (δ₀ + 4 * ε)) := by
          rw [show -δ₀ - 4 * ε = -(δ₀ + 4 * ε) by ring, Real.rpow_neg hx0.le]
          ring_nf
        _ ≤ R := (div_le_iff₀ (mul_pos hC₀pos (Real.rpow_pos_of_pos hx0 _))).mpr
          (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hNR₀)
    have hScales : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        (p.1 : ℝ) ≤ x ^ (2 : ℝ) ∧ (p.2 : ℝ) ≤ x ^ (2 : ℝ) := by
      intro p hp
      obtain ⟨hq, hr, _, hqlo, hqhi, hrlo, hrhi, _⟩ := hS p hp
      have hQ2 : 2 * Q ≤ x ^ 2 := by nlinarith only [hQx, hxtwo]
      have hR2 : 2 * R ≤ x ^ 2 := by nlinarith only [hRx, hxtwo]
      exact ⟨hq, hr, hScoprime p hp, hqlo, hqhi, hrlo, hrhi,
        by simpa only [Real.rpow_two] using hqhi.trans hQ2,
        by simpa only [Real.rpow_two] using hrhi.trans hR2⟩
    have hEnergy : ∀ c : ℕ × ℕ → ℂ, (∀ p ∈ S, ‖c p‖ = 1) →
        dispersionEnergy sm w S β c a b₁ b₂ ≤ 13 * Ebase := by
      intro c hc
      have hc' : ∀ p ∈ S, ‖c p‖ ≤ 1 := fun p hp => (hc p hp).le
      let Dcorr : ℕ → ℕ → ℂ := fun b b' =>
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n ∈ β.support, β n * star (β n) *
                  (mixedFiberMass sm w p₁.1 p₂.1 r a b b' n n : ℂ)
      let Ocorr : ℕ → ℕ → ℂ := fun b b' =>
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  if n₁ = n₂ then 0 else β n₁ * star (β n₂) *
                    ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                      mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b b' n₁ n₂
                        ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)
      apply opening_four_energy sm w S β c a b₁ b₂ Ebase Dcorr Ocorr
      · intro b hb b' hb'
        have hprimitive : ∀ p ∈ S, Nat.Coprime (a * b * b') (p.1 * p.2) :=
          fun p hp => hSwitch _ (hprim p hp) b hb b' hb'
        have htail := htailAt S β c NI M Q R hM hQ hR hβsupport hNIx
          (fun n hn => (hβ n hn).2.2) hc' hScales a b b' hprimitive ψM hψM hsM
          (by
            intro t
            simp only [Real.rpow_zero, mul_one]
            exact ⟨by simpa only [iteratedDeriv_zero] using
              (hCMbound 0 t).trans (le_max_left _ _),
              (hCMbound (k + 2) t).trans (le_max_right _ _)⟩) hMshort
        let V : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun r q₁ q₂ n₁ n₂ =>
          if n₁ = n₂ then (mixedFiberMass sm w q₁ q₂ r a b b' n₁ n₂ : ℂ)
          else mixedFiberFourierCoefficient sm w q₁ q₂ r a b b' n₁ n₂ 0 +
            ∑ h ∈ J (Nat.gcd q₁ q₂),
              mixedFiberFourierCoefficient sm w q₁ q₂ r a b b' n₁ n₂
                ((h : ZMod (r * Nat.lcm q₁ q₂)).val)
        have htail' :
            ‖mixedCorrelation sm w S β c a b b' -
                (∑ r ∈ S.image Prod.snd,
                  ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                    ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                      c p₁ * star (c p₂) *
                        ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                          β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂)‖ ≤ x ^ (-1 : ℝ) := by
          clear * - htail
          simpa only [opening_padded_window, V, J, shells, H, sm, w] using htail
        have hidentity := opening_truncated_identity sm w S β c a b b' J
        change
          (∑ r ∈ S.image Prod.snd,
            ∑ p₁ ∈ S.filter (fun p => p.2 = r),
              ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                c p₁ * star (c p₂) *
                  ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                    β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂) =
            Dcorr b b' + offDiagonalZeroMode sm w S β c a b b' + Ocorr b b' at hidentity
        rw [hidentity] at htail'
        refine ⟨htail'.trans hTailSmall, ?_, hOffDiagonalBound c hc' b hb b' hb'⟩
        have hdiag := hdiagonalAt γ M Q R NI hγdiagonal hγhi hM hQ hR
          (by simpa only [← hNγ] using hMNlo₀)
          (by simpa only [← hNγ] using hMNhi₀)
          (by simpa only [← hNγ] using hRlower)
          (by simpa only [← hNγ] using hRhi₀) hRQhi₀
          (by simpa only [← hNγ] using hNIscale) S β c hβsupport
          (fun n hn => (hβ n hn).2.2) hc'
          (fun p hp => by
            obtain ⟨hq, hr, hcp, hqlo, hqhi, hrlo, hrhi, _, _⟩ := hScales p hp
            exact ⟨hq, hr, hcp, hqlo, hqhi, hrlo, hrhi⟩)
          a b b' ψM (by
            intro t
            simpa only [Real.rpow_zero, mul_one, iteratedDeriv_zero, Real.norm_eq_abs]
              using hCMbound 0 t)
        calc
          ‖Dcorr b b'‖ ≤
              ∑ r ∈ S.image Prod.snd,
                ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                  ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                    ‖c p₁ * star (c p₂) *
                      (∑ n ∈ β.support, β n * star (β n) *
                        (mixedFiberMass sm w p₁.1 p₂.1 r a b b' n n : ℂ))‖ := by
            dsimp only [Dcorr]
            apply norm_sum_le_of_le
            intro r _
            apply norm_sum_le_of_le
            intro p₁ _
            exact norm_sum_le _ _
          _ ≤ Ebase := by simpa only [← hNγ, sm, w, Ebase] using hdiag
      · have hRhiC : R ≤ C * x ^ (-2 * ε) * N := hRhi.trans (by
          calc
            x ^ (-4 * ε) * N ≤ x ^ (-2 * ε) * N := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) hN.le
            _ ≤ C * (x ^ (-2 * ε) * N) := le_mul_of_one_le_left (by positivity) hC
            _ = _ := by ring)
        have hz := hzeroAt M N R Q hM hN hR hQ hMone hNx hQx hRhiC
          sm S β c a b₁ b₂
          (fun n hn => ⟨hβpos n hn, (hβ n hn).2.1, (hβ n hn).2.2⟩) hc'
          (fun p hp => by
            obtain ⟨hq, hr, hcp, _, hqhi, hrlo, hrhi, _, _⟩ := hScales p hp
            exact ⟨hq, hr, hcp, hrlo, hrhi, hqhi⟩)
          hprim (fun p hp => (hS p hp).2.2.2.2.2.2.2)
        exact hz
    clear hOffDiagonalBound htailAt hzeroAt hdiagonalAt
    have hCauchy := opening_final_cauchy α β S sm w a b₁ b₂ R (13 * Ebase) hR
      (mul_nonneg (by norm_num) hEbase)
      (fun p hp => by
        obtain ⟨hq, hr, _, _, _, _, hrhi, _⟩ := hS p hp
        exact ⟨hq, hr, hrhi⟩) hprim hsm hw0 hw1 hEnergy
    refine opening_cauchy_logarithmic_absorption
      hM hN hR hKα hη hlog1
      ((le_max_right _ _).trans ((le_max_right _ _).trans hxlarge))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hαmoment ?_
    simpa only [Ebase, D] using hCauchy
  obtain ⟨X₀, hX₀⟩ := hmain.exists_forall_of_atTop
  refine ⟨max (Real.exp 1) X₀, le_max_left _ _, ?_⟩
  intro x hx
  exact hX₀ x ((le_max_right _ _).trans hx)

end

end PrimeGap186
