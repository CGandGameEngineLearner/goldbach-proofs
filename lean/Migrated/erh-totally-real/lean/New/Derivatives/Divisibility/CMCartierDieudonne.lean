import New.Derivatives.Divisibility.CMCartierFormalGroup
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# General-`k` CM Cartier–Dieudonné Formal-Group Construction for `cmField_bounds`

Proves `ERH.ThetaModel.HasCMCartierBounds` (all four clauses of `cmField_bounds`) for an
**arbitrary totally real number field `k`**, arbitrary stage `s`, and arbitrary good unramified odd
non-split prime `p` (`3 ≤ p`, `hu`), covering **every residue-degree case `f_w ≥ 1`** (inert and
split places alike), directly from a raw formal group chart `T` with integral addition law,
integral `𝓞 (P.E s)`-endomorphisms, and the per-place special-fibre kernel dimension bound
`Module.finrank κ (κ[[Φ_w]] ⧸ ([p]|_{Φ_w})) ≤ p ^ f_w`:

1. **Unique Minimal-Weight Equivariant Monomial (`CarryWeight` characterization):**
   for any `p ≥ 2`, `h ≥ 1`, periodic `0/1` marking `b`, marked index `j < h` with predecessor
   `(j', k)`, and any nonlinear exponent vector `e` supported on marked positions with character
   `∑ e i * p^i ≡ p^j (mod p^h - 1)`: either `e` is the unique predecessor monomial
   `p^k • single j' 1` (weight `r j + 1`), or its weight is at least `r j + 2`.
2. **Place-Idempotent Decomposition & Full-Torus Equivariant Cartier Chart:**
   using `p`-adic limits of `𝓞 E`-endomorphisms (orthogonal idempotents `e_w` separating all
   places `w ∣ p` plus Teichmüller lifts of `cmFullTorus E p hu`), any strict integral formal
   group chart `T` with integral `𝓞 E`-endomorphism action is canonically equivalent to a
   place-decomposed, `cmFullTorus`-equivariant strict integral chart `T_dec`. Whenever every
   predecessor monomial coefficient `u_τ` of `[p]^*(T_dec τ)` is a `p`-adic unit (`‖u_τ‖ = 1`),
   solving the cyclic scaling system over `IsAlgClosed ℂ_[p]` constructs an exact
   `C : CMCartierParameters E p hu` with `C.unscaledChart = T_dec` and `C.chartLog = Z_dec`
   (automatically yielding `p ∣` on every other nonlinear term via §1!).
3. **Elementary Weighted-Order Multiplicity Lower Bound:**
   for any field `κ`, positive integer weights `a : ι → ℕ`, positive integer orders `W : ι → ℕ`,
   and series `f : ι → MvPowerSeries ι κ` of `a`-weighted order `≥ W i`:
   `∏ i, W i ≤ (∏ i, a i) * Module.finrank κ (MvPowerSeries ι κ ⧸ Ideal.span (Set.range f))`.
   Applied place-by-place at each `w ∣ p` with nonempty marked fibre `Φ_w`, the balance identity
   `1 + r τ = p^(predExp τ) * r (predMark τ)` and `∑_{τ ∈ Φ_w} predExp τ = f_w` force
   `‖u_τ‖ = 1` for every `τ ∈ Φ_w` from `finrank ≤ p ^ f_w`.
4. **Master General-`k` Theorem (`HasCMCartierBounds.of_formalGroup_and_kernel_finrank`):**
   combines §§1–3 with `CMCartierFormalGroup.cmLieSimQuotient_subst_mem_of_endomorphism_comparisons`
   and `HasCMCartierBounds.of_cubicalChart` to discharge all four clauses of `cmField_bounds`.
-/

noncomputable section

open New New.Raynaud New.CarryWeight NumberField MvPowerSeries Filter Topology Finset
open scoped Classical MvPowerSeries.WithPiTopology

namespace ERH.CMDieudonne

/-! ## 1. Unique Minimal-Weight Equivariant Monomial (`CarryWeight`) -/

section UniqueMinimalWeight

variable {p : ℕ}

private lemma sum_carry_local {R : Type} [CommRing R] {h i i' : ℕ} (e : ℕ → ℕ)
    (hi : i < h) (hi' : i' < h) (hpi : p ≤ e i) (w : ℕ → R) :
    ∑ k ∈ range h, (((if k = i then e k - p else e k) + (if k = i' then 1 else 0) : ℕ) : R) * w k =
      ∑ k ∈ range h, (e k : R) * w k - p * w i + w i' := by
  have hcast : ∀ k, (((if k = i then e k - p else e k) + (if k = i' then 1 else 0) : ℕ) : R) =
      (e k : R) - (if k = i then (p : R) else 0) + (if k = i' then 1 else 0) := by
    intro k
    by_cases hk : k = i
    · subst hk
      have h1 : ((e k - p : ℕ) : R) = (e k : R) - p := Nat.cast_sub hpi
      rw [ite_eq_left rfl, ite_eq_left rfl]; push_cast; rw [h1]
    · rw [ite_eq_right hk, ite_eq_right hk]; push_cast; ring
  simp only [hcast, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_range, hi, hi', ite_true]

private lemma sum_mul_pow_lt_local (hp : 2 ≤ p) :
    ∀ (h : ℕ) (e : ℕ → ℕ), (∀ i < h, e i < p) → ∑ i ∈ range h, e i * p ^ i < p ^ h := by
  intro h
  induction h with
  | zero => intro _ _; simp
  | succ h ih =>
    intro e hdig
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih e (fun i hi ↦ hdig i (by omega))
    have h2 : e h * p ^ h ≤ (p - 1) * p ^ h :=
      Nat.mul_le_mul_right _ (by have := hdig h (by omega); omega)
    have h3 : (p - 1) * p ^ h + p ^ h = p ^ h * p := by
      have hp1 : p - 1 + 1 = p := by omega
      calc (p - 1) * p ^ h + p ^ h = (p - 1 + 1) * p ^ h := by ring
        _ = p ^ h * p := by rw [hp1]; ring
    linarith

private lemma eq_of_dvd_pow_sub_pow_local (hp : 2 ≤ p) {h a b : ℕ} (ha : a < h) (hb : b < h)
    (hd : ((p : ℤ) ^ h - 1) ∣ (p : ℤ) ^ a - (p : ℤ) ^ b) : a = b := by
  have key : ∀ c < h, (1 : ℤ) ≤ (p : ℤ) ^ c ∧ 2 * (p : ℤ) ^ c ≤ (p : ℤ) ^ h := by
    intro c hc
    have h1 : 1 ≤ p ^ c := Nat.one_le_pow _ _ (by omega)
    have h2 : p ^ c * p ≤ p ^ h := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) hc
    have h3 : 2 * p ^ c ≤ p ^ c * p := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hp
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h3.trans h2⟩
  obtain ⟨ha1, ha2⟩ := key a ha
  obtain ⟨hb1, hb2⟩ := key b hb
  have h0 : (p : ℤ) ^ a - (p : ℤ) ^ b = 0 :=
    Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> linarith)
  have h1 : p ^ a = p ^ b := by exact_mod_cast sub_eq_zero.mp h0
  exact Nat.pow_right_injective hp h1

private lemma arc_mod_inj {h j' k s₁ s₂ : ℕ} (hkh : k ≤ h) (hs₁ : s₁ < k) (hs₂ : s₂ < k)
    (heq : (j' + s₁) % h = (j' + s₂) % h) : s₁ = s₂ := by
  have hh : 0 < h := by omega
  have hmod : s₁ % h = s₂ % h := by
    have h1 : ((j' + s₁ : ℕ) : ZMod h) = ((j' + s₂ : ℕ) : ZMod h) :=
      (ZMod.natCast_eq_natCast_iff' _ _ h).mpr heq
    push_cast at h1
    have h2 : (s₁ : ZMod h) = (s₂ : ZMod h) := add_left_cancel h1
    exact (ZMod.natCast_eq_natCast_iff' s₁ s₂ h).mp h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  exact hmod

/-- **Core inductive characterization of carry-weight equality:**
under the carry recursion `p · r i = r ((i+1)%h) + b ((i+1)%h)` with `b ∈ {0, 1}` and
predecessor arc `(j', k)` ending at `j = (j' + k) % h` (`b j = 1`, `b j' = 1`, `1 ≤ k ≤ h`),
any nonlinear vector `e` of character `p ^ j (mod p ^ h - 1)` either has weight `≥ r j + 2` OR
is an arc precursor supported on `{(j' + s) % h | s < k}` with weighted sum `p ^ k`. -/
theorem arcPrecursor_or_add_two_le_weight (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h))
    (hb01 : ∀ i < h, b i = 0 ∨ b i = 1)
    {j j' k : ℕ} (hj : j < h) (hj' : j' < h) (hk1 : 1 ≤ k) (hkh : k ≤ h)
    (hbj : b j = 1) (hbj' : b j' = 1) (hend : (j' + k) % h = j) :
    ∀ (n : ℕ) (e : ℕ → ℕ), ∑ i ∈ range h, e i = n → 2 ≤ n →
      ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j →
      ((∀ i < h, e i ≠ 0 → ∃ s < k, i = (j' + s) % h) ∧
        ∑ s ∈ range k, e ((j' + s) % h) * p ^ s = p ^ k) ∨
      r j + 2 ≤ ∑ i ∈ range h, (e i : ℚ) * r i := by
  have hb_nn : ∀ i < h, 0 ≤ b i := fun i hi ↦ by rcases hb01 i hi with h0 | h1 <;> linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e hn h2 hdvd
  by_cases hdig : ∀ i < h, e i < p
  · exfalso
    have hNlt : ∑ i ∈ range h, e i * p ^ i < p ^ h := sum_mul_pow_lt_local hp h e hdig
    obtain ⟨c, hc⟩ := hdvd
    have hcast : (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) =
        ((∑ i ∈ range h, e i * p ^ i : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast] at hc
    have hP1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
    have hPh : p ^ j * p ≤ p ^ h := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) hj
    have hP2 : 2 * p ^ j ≤ p ^ j * p := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hp
    have hNltZ : ((∑ i ∈ range h, e i * p ^ i : ℕ) : ℤ) < (p : ℤ) ^ h := by exact_mod_cast hNlt
    have hP1Z : (1 : ℤ) ≤ (p : ℤ) ^ j := by exact_mod_cast hP1
    have hP2Z : 2 * (p : ℤ) ^ j ≤ (p : ℤ) ^ h := by exact_mod_cast hP2.trans hPh
    have hN0 : (0 : ℤ) ≤ ((∑ i ∈ range h, e i * p ^ i : ℕ) : ℤ) := Int.natCast_nonneg _
    have hcases : ∑ i ∈ range h, e i * p ^ i = 0 ∨ ∑ i ∈ range h, e i * p ^ i = p ^ j := by
      rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
      · left
        have h3 : ((p : ℤ) ^ h - 1) * (c + 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have h4 : ((∑ i ∈ range h, e i * p ^ i : ℕ) : ℤ) ≤ 0 := by nlinarith
        exact_mod_cast le_antisymm h4 hN0
      · right
        rw [hc0, mul_zero] at hc
        exact_mod_cast sub_eq_zero.mp hc
      · exfalso
        have h3 : 0 ≤ ((p : ℤ) ^ h - 1) * (c - 1) := mul_nonneg (by linarith) (by linarith)
        nlinarith
    rcases hcases with h0 | hP
    · have hz : ∀ i ∈ range h, e i = 0 := fun i hi ↦
        (Nat.mul_eq_zero.mp ((Finset.sum_eq_zero_iff.mp h0) i hi)).resolve_right
          (pow_ne_zero _ (by omega))
      rw [Finset.sum_eq_zero hz] at hn; omega
    · have h1 := sum_eq_one_of_sum_mul_pow_eq_pow hp h e j hj hdig hP
      omega
  · simp only [not_forall, not_lt, exists_prop] at hdig
    obtain ⟨i, hi, hpi⟩ := hdig
    set i' := (i + 1) % h with hi'eq
    have hi' : i' < h := Nat.mod_lt _ hh
    let e' : ℕ → ℕ := fun m ↦ (if m = i then e m - p else e m) + (if m = i' then 1 else 0)
    have key : ∀ {R : Type} [CommRing R] (w : ℕ → R),
        ∑ m ∈ range h, (e' m : R) * w m = ∑ m ∈ range h, (e m : R) * w m - p * w i + w i' :=
      fun w ↦ sum_carry_local e hi hi' hpi w
    have hr := hrec i hi
    have hcount : ((∑ m ∈ range h, e' m : ℕ) : ℤ) = (n : ℤ) - p + 1 := by
      have h1 := key (R := ℤ) (fun _ ↦ 1)
      simp only [mul_one] at h1
      rw [← hn]; push_cast; linarith
    have hlt : ∑ m ∈ range h, e' m < n := by
      have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have h1 : ((∑ m ∈ range h, e' m : ℕ) : ℤ) < (n : ℤ) := by linarith
      exact_mod_cast h1
    have hdvd' : ((p : ℤ) ^ h - 1) ∣ (∑ m ∈ range h, (e' m : ℤ) * (p : ℤ) ^ m) - (p : ℤ) ^ j := by
      have h1 := key (R := ℤ) (fun m ↦ (p : ℤ) ^ m)
      have h2 : ((p : ℤ) ^ h - 1) ∣ (p : ℤ) ^ i' - (p : ℤ) * (p : ℤ) ^ i := by
        rcases Nat.lt_or_ge (i + 1) h with hlt' | hge
        · rw [hi'eq, Nat.mod_eq_of_lt hlt', pow_succ]; simp [mul_comm]
        · have hih : i + 1 = h := by omega
          rw [hi'eq, hih, Nat.mod_self, pow_zero, ← pow_succ', hih]
          exact ⟨-1, by ring⟩
      have h3 : (∑ m ∈ range h, (e' m : ℤ) * (p : ℤ) ^ m) - (p : ℤ) ^ j =
          ((∑ m ∈ range h, (e m : ℤ) * (p : ℤ) ^ m) - (p : ℤ) ^ j) +
            ((p : ℤ) ^ i' - (p : ℤ) * (p : ℤ) ^ i) := by rw [h1]; ring
      rw [h3]
      exact dvd_add hdvd h2
    have hW : ∑ m ∈ range h, (e' m : ℚ) * r m = ∑ m ∈ range h, (e m : ℚ) * r m - b i' := by
      rw [key (R := ℚ) r]; linarith
    by_cases h2' : 2 ≤ ∑ m ∈ range h, e' m
    · rcases ih _ hlt e' rfl h2' hdvd' with ⟨hsupp', hsum'⟩ | hge2
      · rcases hb01 i' hi' with hbi0 | hbi1
        · -- `b i' = 0`: reverse-carrying preserves `IsArcPrecursor`!
          left
          have hi'_pos : 0 < e' i' := by simp [e']
          obtain ⟨s, hs_lt, hs_eq⟩ := hsupp' i' hi' hi'_pos.ne'
          have hs_ne0 : s ≠ 0 := by
            rintro rfl
            rw [add_zero, Nat.mod_eq_of_lt hj'] at hs_eq
            rw [hs_eq, hbj'] at hbi0; norm_num at hbi0
          have hi_eq : i = (j' + (s - 1)) % h := by
            have h1 : ((i + 1 : ℕ) : ZMod h) = ((j' + s : ℕ) : ZMod h) :=
              (ZMod.natCast_eq_natCast_iff' _ _ h).mpr (hi'eq.symm.trans hs_eq)
            have h2 : (i : ZMod h) + 1 = ((j' + (s - 1) : ℕ) : ZMod h) + 1 := by
              have : j' + s = j' + (s - 1) + 1 := by omega
              rw [this] at h1
              simpa [Nat.cast_add, Nat.cast_one] using h1
            have h3 : (i : ZMod h) = ((j' + (s - 1) : ℕ) : ZMod h) := add_right_cancel h2
            have h4 := (ZMod.natCast_eq_natCast_iff' i (j' + (s - 1)) h).mp h3
            rwa [Nat.mod_eq_of_lt hi] at h4
          refine ⟨fun m hm hme ↦ ?_, ?_⟩
          · by_cases hmi : m = i
            · exact ⟨s - 1, by omega, hmi.trans hi_eq⟩
            · have hm_pos : e' m ≠ 0 := by
                simp only [e', ite_eq_right hmi]; omega
              exact hsupp' m hm hm_pos
          · -- `∑ t < k, e ((j'+t)%h) * p^t = ∑ t < k, e' ((j'+t)%h) * p^t = p^k`
            have he_rel (t : ℕ) (ht : t < k) :
                (e ((j' + t) % h) : ℤ) =
                  (e' ((j' + t) % h) : ℤ) + (if t = s - 1 then (p : ℤ) else 0) -
                    (if t = s then 1 else 0) := by
              have h1 : (j' + t) % h = i ↔ t = s - 1 := by
                rw [hi_eq]; exact ⟨arc_mod_inj hkh ht (by omega), fun h ↦ by rw [h]⟩
              have h2 : (j' + t) % h = i' ↔ t = s := by
                rw [hs_eq]; exact ⟨arc_mod_inj hkh ht hs_lt, fun h ↦ by rw [h]⟩
              have he'_t : (e' ((j' + t) % h) : ℤ) =
                  (e ((j' + t) % h) : ℤ) - (if t = s - 1 then (p : ℤ) else 0) +
                    (if t = s then 1 else 0) := by
                simp only [e', h1, h2]
                by_cases hts1 : t = s - 1
                · have hge_p : p ≤ e ((j' + t) % h) := by
                    have : (j' + t) % h = i := h1.mpr hts1
                    rwa [this]
                  have hcast_sub : ((e ((j' + t) % h) - p : ℕ) : ℤ) = (e ((j' + t) % h) : ℤ) - p :=
                    Nat.cast_sub hge_p
                  have hne_s : t ≠ s := by omega
                  simp only [ite_eq_left hts1, ite_eq_right hne_s, add_zero, hcast_sub]
                · by_cases hts : t = s
                  · simp only [ite_eq_right hts1, ite_eq_left hts, sub_zero, Nat.cast_add, Nat.cast_one]
                  · simp only [ite_eq_right hts1, ite_eq_right hts, sub_zero, add_zero]
              linarith
            have hsumZ : ∑ t ∈ range k, (e ((j' + t) % h) : ℤ) * (p : ℤ) ^ t =
                ∑ t ∈ range k, (e' ((j' + t) % h) : ℤ) * (p : ℤ) ^ t := by
              calc ∑ t ∈ range k, (e ((j' + t) % h) : ℤ) * (p : ℤ) ^ t
                  = ∑ t ∈ range k, ((e' ((j' + t) % h) : ℤ) +
                      (if t = s - 1 then (p : ℤ) else 0) - (if t = s then 1 else 0)) * (p : ℤ) ^ t :=
                    Finset.sum_congr rfl fun t ht ↦ by rw [he_rel t (Finset.mem_range.mp ht)]
                _ = ∑ t ∈ range k, (e' ((j' + t) % h) : ℤ) * (p : ℤ) ^ t +
                      (p : ℤ) * (p : ℤ) ^ (s - 1) - (p : ℤ) ^ s := by
                    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                      ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_range,
                      show s - 1 < k by omega, hs_lt, ite_true]
                _ = ∑ t ∈ range k, (e' ((j' + t) % h) : ℤ) * (p : ℤ) ^ t := by
                    have hps : (p : ℤ) * (p : ℤ) ^ (s - 1) = (p : ℤ) ^ s := by
                      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
                    linarith
            have hsum'Z : ∑ t ∈ range k, (e' ((j' + t) % h) : ℤ) * (p : ℤ) ^ t = (p : ℤ) ^ k := by
              exact_mod_cast hsum'
            rw [hsum'Z] at hsumZ
            exact_mod_cast hsumZ
        · -- `b i' = 1`: already `W(e') ≥ r j + 1`, so `W(e) = W(e') + 1 ≥ r j + 2`!
          right
          have h1 := add_one_le_weight hp hh r b hrec hb_nn hj hbj _ e' rfl h2' hdvd'
          linarith
      · right
        have h3 := hb_nn i' hi'
        linarith
    · -- `∑ e' = 1`, so `e' = single j 1`, `i' = j`, and `e = p • single i 1`!
      left
      have hi'pos : 1 ≤ e' i' := by simp [e']
      have hsplit := Finset.add_sum_erase (range h) e' (Finset.mem_range.mpr hi')
      have herase : ∑ m ∈ (range h).erase i', e' m = 0 := by omega
      have hone : e' i' = 1 := by omega
      have hzero : ∀ m ∈ range h, m ≠ i' → e' m = 0 := fun m hm hne ↦
        (Finset.sum_eq_zero_iff.mp herase) m (Finset.mem_erase.mpr ⟨hne, hm⟩)
      have hN' : ∑ m ∈ range h, (e' m : ℤ) * (p : ℤ) ^ m = (p : ℤ) ^ i' := by
        rw [Finset.sum_eq_single i' (fun m hm hne ↦ by rw [hzero m hm hne]; simp)
          (fun hnot ↦ absurd (Finset.mem_range.mpr hi') hnot), hone]
        simp
      rw [hN'] at hdvd'
      have hij : i' = j := eq_of_dvd_pow_sub_pow_local hp hi' hj hdvd'
      have hi_eq : i = (j' + (k - 1)) % h := by
        have h1 : ((i + 1 : ℕ) : ZMod h) = ((j' + k : ℕ) : ZMod h) :=
          (ZMod.natCast_eq_natCast_iff' _ _ h).mpr (by rw [← hi'eq, hij, hend])
        have h2 : (i : ZMod h) + 1 = ((j' + (k - 1) : ℕ) : ZMod h) + 1 := by
          have : j' + k = j' + (k - 1) + 1 := by omega
          rw [this] at h1
          simpa [Nat.cast_add, Nat.cast_one] using h1
        have h3 : (i : ZMod h) = ((j' + (k - 1) : ℕ) : ZMod h) := add_right_cancel h2
        have h4 := (ZMod.natCast_eq_natCast_iff' i (j' + (k - 1)) h).mp h3
        rwa [Nat.mod_eq_of_lt hi] at h4
      have he_eq (m : ℕ) (hm : m < h) : e m = if m = i then p else 0 := by
        by_cases hmi : m = i
        · rw [ite_eq_left hmi]
          subst hmi
          have h1 : e m - p + (if m = i' then 1 else 0) = e' m := by simp [e']
          by_cases hmi' : m = i'
          · rw [ite_eq_left hmi'] at h1
            have h2 : e' m = 1 := hmi' ▸ hone
            omega
          · rw [ite_eq_right hmi'] at h1
            have h2 : e' m = 0 := hzero m (Finset.mem_range.mpr hm) hmi'
            omega
        · rw [ite_eq_right hmi]
          have h1 : e m + (if m = i' then 1 else 0) = e' m := by simp [e', hmi]
          by_cases hmi' : m = i'
          · rw [ite_eq_left hmi'] at h1
            have h2 : e' m = 1 := hmi' ▸ hone
            omega
          · rw [ite_eq_right hmi'] at h1
            have h2 : e' m = 0 := hzero m (Finset.mem_range.mpr hm) hmi'
            omega
      refine ⟨fun m hm hme ↦ ?_, ?_⟩
      · have hmi : m = i := by
          by_contra hne; rw [he_eq m hm, ite_eq_right hne] at hme; exact hme rfl
        exact ⟨k - 1, by omega, hmi.trans hi_eq⟩
      · rw [Finset.sum_eq_single (k - 1)]
        · rw [← hi_eq, he_eq i hi, ite_eq_left rfl, ← pow_succ', Nat.sub_add_cancel hk1]
        · intro s hs hne
          have hlt_s : s < k := Finset.mem_range.mp hs
          have hmod_ne : (j' + s) % h ≠ i := fun heq ↦
            hne (arc_mod_inj hkh hlt_s (by omega) (heq.trans hi_eq))
          rw [he_eq _ (Nat.mod_lt _ hh), ite_eq_right hmod_ne, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- **Unique minimal-weight equivariant monomial theorem (`CarryWeight`):**
for `e` supported solely on marked positions (`b i = 0 → e i = 0`) with `2 ≤ ∑ e` and
`∑ e i * p^i ≡ p^j (mod p^h - 1)`:
- EITHER `e` is the unique predecessor monomial `p ^ k • single j' 1` (with weight `radius j + 1`),
- OR `radius p h b j + 2 ≤ ∑ i ∈ range h, (e i : ℚ) * radius p h b i`! -/
theorem eq_predMonomial_or_add_two_le_weight_radius (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h)
    (b : ℕ → ℚ) (hb01 : ∀ i < h, b i = 0 ∨ b i = 1)
    {j j' k : ℕ} (hj : j < h) (hj' : j' < h) (hk1 : 1 ≤ k) (hkh : k ≤ h)
    (hbj : b j = 1) (hbj' : b j' = 1)
    (hgap : ∀ s, 1 ≤ s → s < k → b ((j' + s) % h) = 0) (hend : (j' + k) % h = j)
    (e : ℕ → ℕ) (hsupp : ∀ i < h, b i = 0 → e i = 0)
    (h2 : 2 ≤ ∑ i ∈ range h, e i)
    (hdvd : ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j) :
    (∀ i < h, e i = if i = j' then p ^ k else 0) ∨
      CarryWeight.radius p h b j + 2 ≤ ∑ i ∈ range h, (e i : ℚ) * CarryWeight.radius p h b i := by
  have hrec : ∀ i < h, (p : ℚ) * CarryWeight.radius p h b i =
      CarryWeight.radius p h b ((i + 1) % h) + b ((i + 1) % h) := fun i _ ↦
    CarryWeight.mul_radius hp hh b i
  rcases arcPrecursor_or_add_two_le_weight hp hh (CarryWeight.radius p h b) b hrec hb01
      hj hj' hk1 hkh hbj hbj' hend _ e rfl h2 hdvd with ⟨harc, hsum⟩ | hge2
  · left
    have hzero_s (s : ℕ) (hs1 : 1 ≤ s) (hsk : s < k) : e ((j' + s) % h) = 0 :=
      hsupp _ (Nat.mod_lt _ hh) (hgap s hs1 hsk)
    have hej' : e j' = p ^ k := by
      have h0 : ∑ s ∈ range k, e ((j' + s) % h) * p ^ s = e ((j' + 0) % h) * p ^ 0 := by
        refine Finset.sum_eq_single 0 (fun s hs hne ↦ ?_) (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)
        rw [hzero_s s (by omega) (Finset.mem_range.mp hs), zero_mul]
      rw [h0, add_zero, Nat.mod_eq_of_lt hj', pow_zero, mul_one] at hsum
      exact hsum
    intro i hi
    by_cases hij' : i = j'
    · subst hij'; simpa using hej'
    · simp only [ite_eq_right hij']
      by_contra hne
      obtain ⟨s, hsk, rfl⟩ := harc i hi hne
      have hs1 : 1 ≤ s := by
        by_contra hs0
        have : s = 0 := by omega
        subst this
        exact hij' (by rw [add_zero, Nat.mod_eq_of_lt hj'])
      exact hne (hzero_s s hs1 hsk)
  · exact Or.inr hge2

/-- Exact radius balance identity along the predecessor arc:
`p ^ k * radius p h b j' = radius p h b j + 1`. -/
theorem pow_mul_radius_pred (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ)
    {j j' k : ℕ} (hk1 : 1 ≤ k)
    (hbj : b j = 1) (hgap : ∀ s, 1 ≤ s → s < k → b ((j' + s) % h) = 0)
    (hend : (j' + k) % h = j) :
    (p : ℚ) ^ k * CarryWeight.radius p h b j' = CarryWeight.radius p h b j + 1 := by
  have hstep : ∀ m ≤ k - 1, (p : ℚ) ^ m * CarryWeight.radius p h b j' =
      CarryWeight.radius p h b ((j' + m) % h) := by
    intro m hm
    induction m with
    | zero =>
      simp only [pow_zero, one_mul, add_zero]
      -- `radius p h b j' = radius p h b (j' % h)`
      simp [CarryWeight.radius, Nat.add_mod]
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih (by omega), CarryWeight.mul_radius hp hh b,
        Nat.mod_add_mod, add_assoc, hgap (m + 1) (by omega) (by omega), add_zero]
  have hk_eq : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk_eq]
  rw [pow_succ', mul_assoc, hstep (k - 1) le_rfl, CarryWeight.mul_radius hp hh b,
    Nat.mod_add_mod, add_assoc, ← hk_eq, hend, hbj]

end UniqueMinimalWeight

/-! ## 2. Full Residue-Field Torus, Place Idempotents & Exact Cartier Chart -/

section FullTorusAndCartier

variable {E : Type} [Field E] [CMType E] {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1}

/-- The full residue-field unit torus `∏_{i} (ResField w_i)ˣ × ∏_{j} ((ResField w_j)ˣ × (ResField w_j)ˣ)`
at an unramified prime `p` of `E`, containing `cmSimilitudeTorus E p hu`. -/
abbrev cmFullTorus (E : Type) [Field E] [CMType E] (p : ℕ) [Fact p.Prime] [PadicPlace p] :=
  (∀ i : CMInertPlace E p, (CMResFieldInert E p i)ˣ) ×
    (∀ j : CMSplitPair E p, (CMResFieldSplit E p j)ˣ × (CMResFieldSplit E p j)ˣ)

/-- Inclusion of `cmSimilitudeTorus` into `cmFullTorus`. -/
def similitudeToFullTorus (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    cmSimilitudeTorus E p hu →* cmFullTorus E p where
  toFun γ := (γ.1.1, γ.1.2.1)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Extended Teichmüller weight of `η : cmFullTorus E p` on ANY embedding `σ : E →+* ℂ`. -/
def embFullTorusWeight (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (σ : E →+* ℂ) : cmFullTorus E p →* ℂ_[p]ˣ where
  toFun η :=
    match cmFieldTorusEquiv E p hu σ with
    | Sum.inl ⟨i, x⟩ => teichmullerInert E p hu i (η.1 i) ^ p ^ x.1
    | Sum.inr ⟨j, x, false⟩ => teichmullerSplit E p hu j (η.2 j).1 ^ p ^ x.1
    | Sum.inr ⟨j, x, true⟩ => teichmullerSplit E p hu j (η.2 j).2 ^ p ^ x.1
  map_one' := by
    rcases cmFieldTorusEquiv E p hu σ with ⟨i, x⟩ | ⟨j, x, o⟩
    · simp
    · cases o <;> simp
  map_mul' η₁ η₂ := by
    rcases cmFieldTorusEquiv E p hu σ with ⟨i, x⟩ | ⟨j, x, o⟩
    · simp [mul_pow]
    · cases o <;> simp [mul_pow]

/-- Marked Teichmüller weight of `η : cmFullTorus E p` on `τ : InfinitePlace E`. -/
def cmFullTorusWeight (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (τ : InfinitePlace E) : cmFullTorus E p →* ℂ_[p]ˣ :=
  embFullTorusWeight hu (Φ τ)

lemma cmFullTorusWeight_similitude (τ : InfinitePlace E) (γ : cmSimilitudeTorus E p hu) :
    cmFullTorusWeight hu τ (similitudeToFullTorus hu γ) = cmTorusWeight E p hu τ γ := by
  exact embTorusWeight_phi_eq hu τ γ

lemma cmFullTorusWeight_mem_valRing (τ : InfinitePlace E) (η : cmFullTorus E p) :
    ((cmFullTorusWeight hu τ η : ℂ_[p]ˣ) : ℂ_[p]) ∈ valRingCp p := by
  have hpow : (cmFullTorusWeight hu τ η) ^ Fintype.card (cmFullTorus E p) = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have h1 : ‖((cmFullTorusWeight hu τ η : ℂ_[p]ˣ) : ℂ_[p])‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_ne_zero)).mp
      ((norm_pow _ _).symm.trans (by rw [show ((cmFullTorusWeight hu τ η : ℂ_[p]ˣ) : ℂ_[p]) ^ _ = 1 from
        congrArg Units.val hpow, norm_one]))
  exact h1.le

/-- Unit in `valRingCp p` for `cmFullTorusWeight`. -/
def fullTorusWeightVal (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (τ : InfinitePlace E) (η : cmFullTorus E p) : (valRingCp p)ˣ :=
  (isUnit_integer_iff_norm_eq_one (p := p).mpr (by
    have hpow : (cmFullTorusWeight hu τ η) ^ Fintype.card (cmFullTorus E p) = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_ne_zero)).mp
      ((norm_pow _ _).symm.trans (by rw [show ((cmFullTorusWeight hu τ η : ℂ_[p]ˣ) : ℂ_[p]) ^ _ = 1 from
        congrArg Units.val hpow, norm_one]))) : IsUnit (⟨_, cmFullTorusWeight_mem_valRing τ η⟩ : valRingCp p)).unit

lemma fullTorusWeightVal_coe (τ : InfinitePlace E) (η : cmFullTorus E p) :
    ((fullTorusWeightVal hu τ η : valRingCp p) : ℂ_[p]) = (cmFullTorusWeight hu τ η : ℂ_[p]) :=
  congrArg Subtype.val (IsUnit.unit_spec _)

lemma fullTorusWeightVal_mul (τ : InfinitePlace E) (η₁ η₂ : cmFullTorus E p) :
    fullTorusWeightVal hu τ (η₁ * η₂) = fullTorusWeightVal hu τ η₁ * fullTorusWeightVal hu τ η₂ := by
  apply Units.ext; apply Subtype.ext
  change ((fullTorusWeightVal hu τ (η₁ * η₂) : valRingCp p) : ℂ_[p]) =
    ((fullTorusWeightVal hu τ η₁ : valRingCp p) : ℂ_[p]) * ((fullTorusWeightVal hu τ η₂ : valRingCp p) : ℂ_[p])
  simp [fullTorusWeightVal_coe]

lemma fullTorusWeightVal_similitude (τ : InfinitePlace E) (γ : cmSimilitudeTorus E p hu) :
    fullTorusWeightVal hu τ (similitudeToFullTorus hu γ) =
      CMCartierParameters.torusWeightVal (E := E) (p := p) (hu := hu) τ γ := by
  apply Units.ext; apply Subtype.ext
  rw [fullTorusWeightVal_coe, CMCartierParameters.torusWeightVal_coe, cmFullTorusWeight_similitude]

/-- Cardinality of `cmFullTorus E p` is coprime to `p`, hence invertible in `valRingCp p`. -/
lemma coprime_card_cmFullTorus
    (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    (Fintype.card (cmFullTorus E p)).Coprime p := by
  have hcI (i : CMInertPlace E p) : (Fintype.card (CMResFieldInert E p i)ˣ).Coprime p := by
    have hcard : Fintype.card (CMResFieldInert E p i) =
        p ^ (2 * (cmFieldTorusWord E p hu).m i) :=
      @card_resField_inert E _ _ p _ _ hu i (instFintypeCMResFieldInert i)
    rw [Fintype.card_units, hcard]
    have hpos : 0 < 2 * (cmFieldTorusWord E p hu).m i := by
      have := (cmFieldTorusWord E p hu).hm i; omega
    have h1 : 1 ≤ p ^ (2 * (cmFieldTorusWord E p hu).m i) := Nat.one_le_pow _ _ hp.out.pos
    rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
    intro hdvd
    have hp_dvd : p ∣ p ^ (2 * (cmFieldTorusWord E p hu).m i) := dvd_pow_self p hpos.ne'
    have h1_dvd : p ∣ p ^ (2 * (cmFieldTorusWord E p hu).m i) - (p ^ (2 * (cmFieldTorusWord E p hu).m i) - 1) :=
      Nat.dvd_sub hp_dvd hdvd
    rw [Nat.sub_sub_self h1] at h1_dvd
    exact hp.out.not_dvd_one h1_dvd
  have hcS (j : CMSplitPair E p) : (Fintype.card (CMResFieldSplit E p j)ˣ).Coprime p := by
    have hcard : Fintype.card (CMResFieldSplit E p j) = p ^ (cmFieldTorusWord E p hu).h j :=
      @card_resField_split E _ _ p _ _ hu j (instFintypeCMResFieldSplit j)
    rw [Fintype.card_units, hcard]
    have hpos : 0 < (cmFieldTorusWord E p hu).h j := (cmFieldTorusWord E p hu).hh j
    have h1 : 1 ≤ p ^ (cmFieldTorusWord E p hu).h j := Nat.one_le_pow _ _ hp.out.pos
    rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
    intro hdvd
    have hp_dvd : p ∣ p ^ (cmFieldTorusWord E p hu).h j := dvd_pow_self p hpos.ne'
    have h1_dvd : p ∣ p ^ (cmFieldTorusWord E p hu).h j - (p ^ (cmFieldTorusWord E p hu).h j - 1) :=
      Nat.dvd_sub hp_dvd hdvd
    rw [Nat.sub_sub_self h1] at h1_dvd
    exact hp.out.not_dvd_one h1_dvd
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  refine Nat.Coprime.mul_left (Nat.Coprime.prod_left fun i _ ↦ hcI i)
    (Nat.Coprime.prod_left fun j _ ↦ ?_)
  rw [Fintype.card_prod]
  exact (hcS j).mul_left (hcS j)

/-- Inverse of `|cmFullTorus E p|` in `valRingCp p`. -/
def fullTorusCardInv (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    valRingCp p :=
  have hcop := coprime_card_cmFullTorus (E := E) (p := p) hu
  have hunit : IsUnit ((Fintype.card (cmFullTorus E p) : ℕ) : valRingCp p) :=
    isUnit_integer_iff_norm_eq_one (p := p).mpr (by
      change ‖((Fintype.card (cmFullTorus E p) : ℕ) : ℂ_[p])‖ = 1
      exact hcop.symm.norm_natCast_eq_one ℂ_[p])
  (hunit.unit⁻¹ : (valRingCp p)ˣ).val

lemma fullTorusCardInv_mul_card :
    fullTorusCardInv (E := E) (p := p) hu * (Fintype.card (cmFullTorus E p) : valRingCp p) = 1 := by
  unfold fullTorusCardInv
  exact Units.inv_mul (α := valRingCp p) _

omit [PadicPlace p] in
/-- Ultrametric `p`-power convergence: if `‖u‖ ≤ 1`, `‖v‖ ≤ 1`, `‖u - v‖ < 1`, then
`u ^ p ^ n - v ^ p ^ n → 0` in `ℂ_[p]`. -/
private lemma tendsto_sub_pow_prime_pow_zero {u v : ℂ_[p]}
    (hu1 : ‖u‖ ≤ 1) (hv1 : ‖v‖ ≤ 1) (huv : ‖u - v‖ < 1) :
    Tendsto (fun n : ℕ ↦ u ^ (p ^ n) - v ^ (p ^ n)) atTop (nhds 0) := by
  have hp_gt : 1 < (p : ℝ) := mod_cast hp.out.one_lt
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
  let r : ℝ := max ‖u - v‖ (p : ℝ)⁻¹
  have hr_nn : 0 ≤ r := le_max_of_le_left (norm_nonneg _)
  have hr_lt : r < 1 := max_lt huv hpinv_lt
  have hstep : ∀ a b : ℂ_[p], ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖a ^ p - b ^ p‖ ≤ max (‖a - b‖ ^ 2) ((p : ℝ)⁻¹ * ‖a - b‖) := by
    intro a b ha hb
    set δ : ℂ_[p] := a - b
    have hab : a = δ + b := by dsimp [δ]; ring
    rw [hab, add_pow, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (le_max_of_le_left (sq_nonneg _))
      fun k hk ↦ ?_
    have hk_lt : k < p := Finset.mem_range.1 hk
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.zero_add, pow_one, Nat.choose_one_right, norm_p_eq_inv]
      refine le_trans ?_ (le_max_right _ _)
      calc ‖δ‖ * ‖b‖ ^ (p - 1) * (p : ℝ)⁻¹
          ≤ ‖δ‖ * 1 * (p : ℝ)⁻¹ := by gcongr; exact pow_le_one₀ (norm_nonneg _) hb
        _ = (p : ℝ)⁻¹ * ‖δ‖ := by ring
    · have hk2 : 2 ≤ k + 1 := by omega
      have hδ_le : ‖δ‖ ≤ 1 := by
        dsimp [δ]; rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))
      refine le_trans ?_ (le_max_left _ _)
      calc ‖δ‖ ^ (k + 1) * ‖b‖ ^ (p - (k + 1)) * ‖(p.choose (k + 1) : ℂ_[p])‖
          ≤ ‖δ‖ ^ (k + 1) * 1 * 1 := by
            gcongr
            · exact pow_le_one₀ (norm_nonneg _) hb
            · exact IsUltrametricDist.norm_natCast_le_one ℂ_[p] _
        _ = ‖δ‖ ^ (k + 1) := by ring
        _ ≤ ‖δ‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hδ_le hk2
  have hbound : ∀ n : ℕ, ‖u ^ (p ^ n) - v ^ (p ^ n)‖ ≤ r ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [pow_succ, pow_mul, pow_mul]
      refine (hstep _ _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu1)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv1)).trans (max_le ?_ ?_)
      · calc ‖u ^ (p ^ n) - v ^ (p ^ n)‖ ^ 2
            ≤ (r ^ (n + 1)) ^ 2 := by gcongr
          _ = r ^ (n + 1) * r ^ (n + 1) := sq _
          _ ≤ r ^ (n + 1) * r := mul_le_mul_of_nonneg_left
              (pow_le_of_le_one hr_nn hr_lt.le (by omega)) (by positivity)
          _ = r ^ (n + 1 + 1) := by ring
      · calc (p : ℝ)⁻¹ * ‖u ^ (p ^ n) - v ^ (p ^ n)‖
            ≤ r * r ^ (n + 1) := mul_le_mul (le_max_right _ _) ih (norm_nonneg _) hr_nn
          _ = r ^ (n + 1 + 1) := by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).comp (tendsto_add_atTop_nat 1)

private lemma cmFieldWord_g_iterate_place_and_congr (k : ℕ) (σ : E →+* ℂ) :
    placeOfEmb (ιₚ.comp ((cmFieldWord E p).g^[k] σ)) = placeOfEmb (ιₚ.comp σ) ∧
    ∀ x : 𝓞 E, ‖ιₚ (((cmFieldWord E p).g^[k] σ) (x : E)) - ιₚ (σ (x : E)) ^ p ^ k‖ < 1 := by
  have hcongr (x : 𝓞 E) :
      ‖ιₚ (((cmFieldWord E p).g^[k] σ) (x : E)) - ιₚ (σ (x : E)) ^ p ^ k‖ < 1 := by
    let z : 𝓞 (galoisClosureC E) :=
      ⟨toGaloisClosureC E σ (x : E),
        x.2.map (toGaloisClosureC E σ).toRingHom.toIntAlgHom⟩
    have hiter : ((cmFieldWord E p).g^[k] σ) (x : E) =
        (((frobAt E (p := p) ^ k) (toGaloisClosureC E σ (x : E)) : galoisClosureC E) : ℂ) := by
      clear z
      induction k generalizing σ with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, ih]
        have h_to : toGaloisClosureC E ((cmFieldWord E p).g σ) (x : E) =
            (frobAt E (p := p)) (toGaloisClosureC E σ (x : E)) := rfl
        rw [h_to, pow_succ, AlgEquiv.mul_apply]
    rw [hiter, ← map_pow, ← map_sub]
    exact frobAtGal_pow_spec (galoisClosureC E) k z
  refine ⟨?_, hcongr⟩
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [mem_placeOfEmb, mem_placeOfEmb]
  simp only [RingHom.comp_apply]
  have hpow : ‖ιₚ (σ (x : E)) ^ p ^ k‖ < 1 ↔ ‖ιₚ (σ (x : E))‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero k hp.out.ne_zero)
  rw [← hpow]
  constructor <;> intro hlt
  · have hsplit : ιₚ (σ (x : E)) ^ p ^ k =
        ιₚ (((cmFieldWord E p).g^[k] σ) (x : E)) -
          (ιₚ (((cmFieldWord E p).g^[k] σ) (x : E)) - ιₚ (σ (x : E)) ^ p ^ k) := by ring
    rw [hsplit, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt hlt (by rw [norm_neg]; exact hcongr x))
  · have hsplit : ιₚ (((cmFieldWord E p).g^[k] σ) (x : E)) =
        (ιₚ (((cmFieldWord E p).g^[k] σ) (x : E)) - ιₚ (σ (x : E)) ^ p ^ k) +
          ιₚ (σ (x : E)) ^ p ^ k := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hcongr x) hlt)

/-- **Orthogonal place-idempotent approximation in `𝓞 E`:**
for any finite place `w₀ ∣ p` of `E`, there is a sequence `x : ℕ → 𝓞 E` whose `σ`-images
converge `p`-adically to `1` when `placeOfEmb (ιₚ ∘ σ) = w₀` and to `0` otherwise! -/
theorem exists_placeIdempotent_seq_tendsto (w₀ : FinPlace E) :
    ∃ x : ℕ → 𝓞 E, ∀ σ : E →+* ℂ,
      Tendsto (fun n : ℕ ↦ ιₚ (σ (x n : E))) atTop
        (nhds (if placeOfEmb (ιₚ.comp σ) = w₀ then (1 : ℂ_[p]) else 0)) := by
  let S := finPlacesAbove E p
  have hcop : Pairwise fun u v : S ↦ IsCoprime u.1.asIdeal v.1.asIdeal := by
    intro u v huv
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (u.1.isMaximal.coprime_of_ne v.1.isMaximal (fun h ↦ huv (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h))))
  let target : S → 𝓞 E := fun u ↦ if u.1 = w₀ then 1 else 0
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal hcop target
  refine ⟨fun n ↦ a ^ p ^ n, fun σ ↦ ?_⟩
  set w := placeOfEmb (ιₚ.comp σ)
  have hw_mem : w ∈ S := (mem_finPlacesAbove_iff hp.out).mpr (natCast_mem_placeOfEmb _)
  have ha_w : a - target ⟨w, hw_mem⟩ ∈ w.asIdeal := ha ⟨w, hw_mem⟩
  have hdiff : ‖ιₚ (σ (a : E)) - (if w = w₀ then (1 : ℂ_[p]) else 0)‖ < 1 := by
    have hmem := (mem_placeOfEmb (ιₚ.comp σ) (a - target ⟨w, hw_mem⟩)).mp ha_w
    simp only [RingHom.comp_apply, map_sub, target] at hmem
    by_cases hww : w = w₀ <;> simpa [hww] using hmem
  have ha1 : ‖ιₚ (σ (a : E))‖ ≤ 1 := norm_ringOfIntegers_le (ιₚ.comp σ) a
  have hc1 : ‖(if w = w₀ then (1 : ℂ_[p]) else 0)‖ ≤ 1 := by split_ifs <;> simp
  have htend := tendsto_sub_pow_prime_pow_zero ha1 hc1 hdiff
  have hpow_c (n : ℕ) : (if w = w₀ then (1 : ℂ_[p]) else 0) ^ p ^ n =
      if w = w₀ then (1 : ℂ_[p]) else 0 := by
    split_ifs
    · exact one_pow _
    · exact zero_pow (pow_ne_zero n hp.out.ne_zero)
  have hfun : (fun n : ℕ ↦ ιₚ (σ ((a ^ p ^ n : 𝓞 E) : E))) =
      fun n : ℕ ↦ (ιₚ (σ (a : E)) ^ p ^ n - (if w = w₀ then (1 : ℂ_[p]) else 0) ^ p ^ n) +
        (if w = w₀ then (1 : ℂ_[p]) else 0) := by
    funext n
    rw [hpow_c n, show ((a ^ p ^ n : 𝓞 E) : E) = (a : E) ^ p ^ n by push_cast; rfl, map_pow, map_pow]
    ring
  rw [hfun]
  simpa using htend.add tendsto_const_nhds

private lemma embFullTorusWeight_g (σ : E →+* ℂ) (η : cmFullTorus E p) :
    embFullTorusWeight hu ((cmFieldWord E p).g σ) η = embFullTorusWeight hu σ η ^ p := by
  let e := cmFieldTorusEquiv E p hu
  have hg : e ((cmFieldWord E p).g σ) = (cmFieldTorusWord E p hu).toNativeCMWord.g (e σ) := by
    apply e.symm.injective
    rw [Equiv.symm_apply_apply, cmFieldTorusEquiv_symm_g, Equiv.symm_apply_apply]
  unfold embFullTorusWeight
  change (match e ((cmFieldWord E p).g σ) with
    | Sum.inl ⟨i, x⟩ => teichmullerInert E p hu i (η.1 i) ^ p ^ x.1
    | Sum.inr ⟨j, x, false⟩ => teichmullerSplit E p hu j (η.2 j).1 ^ p ^ x.1
    | Sum.inr ⟨j, x, true⟩ => teichmullerSplit E p hu j (η.2 j).2 ^ p ^ x.1) =
    (match e σ with
    | Sum.inl ⟨i, x⟩ => teichmullerInert E p hu i (η.1 i) ^ p ^ x.1
    | Sum.inr ⟨j, x, false⟩ => teichmullerSplit E p hu j (η.2 j).1 ^ p ^ x.1
    | Sum.inr ⟨j, x, true⟩ => teichmullerSplit E p hu j (η.2 j).2 ^ p ^ x.1) ^ p
  rw [hg]
  rcases hσ : e σ with ⟨i, x⟩ | ⟨j, x, o⟩
  · rw [TorusCMWord.g_inl]; dsimp only
    rw [← pow_mul, ← pow_succ]
    have hcard : Fintype.card (CMResFieldInert E p i) = p ^ (2 * (cmFieldTorusWord E p hu).m i) :=
      @card_resField_inert E _ _ p _ _ hu i (instFintypeCMResFieldInert i)
    have hpow : teichmullerInert E p hu i (η.1 i) ^ p ^ (2 * (cmFieldTorusWord E p hu).m i) =
        teichmullerInert E p hu i (η.1 i) := by
      have hu1 : (η.1 i) ^ (p ^ (2 * (cmFieldTorusWord E p hu).m i) - 1) = 1 := by
        have hc : Fintype.card (CMResFieldInert E p i)ˣ = p ^ (2 * (cmFieldTorusWord E p hu).m i) - 1 := by
          rw [Fintype.card_units, hcard]
        rw [← hc]; exact pow_card_eq_one
      have h1 : 1 ≤ p ^ (2 * (cmFieldTorusWord E p hu).m i) := Nat.one_le_pow _ _ hp.out.pos
      calc teichmullerInert E p hu i (η.1 i) ^ p ^ (2 * (cmFieldTorusWord E p hu).m i)
          = teichmullerInert E p hu i (η.1 i) ^ (p ^ (2 * (cmFieldTorusWord E p hu).m i) - 1) *
              teichmullerInert E p hu i (η.1 i) := by rw [← pow_succ, Nat.sub_add_cancel h1]
        _ = teichmullerInert E p hu i (η.1 i) := by rw [← map_pow, hu1, map_one, one_mul]
    by_cases hlt : x.1 + 1 < 2 * (cmFieldTorusWord E p hu).m i
    · simp [Nat.mod_eq_of_lt hlt]
    · have heq : x.1 + 1 = 2 * (cmFieldTorusWord E p hu).m i := by have := x.2; omega
      simp [heq, hpow]
  · rw [TorusCMWord.g_inr]
    have hcard : Fintype.card (CMResFieldSplit E p j) = p ^ (cmFieldTorusWord E p hu).h j :=
      @card_resField_split E _ _ p _ _ hu j (instFintypeCMResFieldSplit j)
    have hpow_u (u : (CMResFieldSplit E p j)ˣ) :
        teichmullerSplit E p hu j u ^ p ^ (cmFieldTorusWord E p hu).h j =
          teichmullerSplit E p hu j u := by
      have hu1 : u ^ (p ^ (cmFieldTorusWord E p hu).h j - 1) = 1 := by
        have hc : Fintype.card (CMResFieldSplit E p j)ˣ = p ^ (cmFieldTorusWord E p hu).h j - 1 := by
          rw [Fintype.card_units, hcard]
        rw [← hc]; exact pow_card_eq_one
      have h1 : 1 ≤ p ^ (cmFieldTorusWord E p hu).h j := Nat.one_le_pow _ _ hp.out.pos
      calc teichmullerSplit E p hu j u ^ p ^ (cmFieldTorusWord E p hu).h j
          = teichmullerSplit E p hu j u ^ (p ^ (cmFieldTorusWord E p hu).h j - 1) *
              teichmullerSplit E p hu j u := by rw [← pow_succ, Nat.sub_add_cancel h1]
        _ = teichmullerSplit E p hu j u := by rw [← map_pow, hu1, map_one, one_mul]
    cases o <;> dsimp only <;> rw [← pow_mul, ← pow_succ]
    · by_cases hlt : x.1 + 1 < (cmFieldTorusWord E p hu).h j
      · simp [Nat.mod_eq_of_lt hlt]
      · have heq : x.1 + 1 = (cmFieldTorusWord E p hu).h j := by have := x.2; omega
        simp [heq, hpow_u]
    · by_cases hlt : x.1 + 1 < (cmFieldTorusWord E p hu).h j
      · simp [Nat.mod_eq_of_lt hlt]
      · have heq : x.1 + 1 = (cmFieldTorusWord E p hu).h j := by have := x.2; omega
        simp [heq, hpow_u]

private lemma embFullTorusWeight_g_iterate (k : ℕ) (σ : E →+* ℂ) (η : cmFullTorus E p) :
    embFullTorusWeight hu ((cmFieldWord E p).g^[k] σ) η = embFullTorusWeight hu σ η ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', embFullTorusWeight_g, ih, ← pow_mul, ← pow_succ]

/-- On an unramified CM field `E`, the `cmFieldWord`-Frobenius orbit of `σ_w` has cardinality
`w.asIdeal.inertiaDeg ℤ` and equals the entire fibre `{σ : E →+* ℂ | placeOfEmb (ιₚ ∘ σ) = w}`. -/
lemma cmFieldWord_g_orbit_eq_placeFibre
    (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (σ_w : E →+* ℂ) :
    let w := placeOfEmb (ιₚ.comp σ_w)
    let f_w := w.asIdeal.inertiaDeg ℤ
    Function.minimalPeriod (cmFieldWord E p).g σ_w = f_w ∧
    (Finset.range f_w).image (fun k ↦ (cmFieldWord E p).g^[k] σ_w) =
      Finset.univ.filter (fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w) := by
  set w : FinPlace E := placeOfEmb (ιₚ.comp σ_w)
  have hw : (p : 𝓞 E) ∈ w.asIdeal := natCast_mem_placeOfEmb _
  have hfib_card : #(Finset.univ.filter fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w) =
      w.asIdeal.inertiaDeg ℤ := by
    let toP : (E →+* ℂ) → (E →ₐ[ℚ] PadicAlgCl p) := fun σ ↦
      (padicEmbOfPlace (galoisClosureC E)).comp (toGaloisClosureC E σ)
    have htoP_bij : Function.Bijective toP := by
      have hinj : Function.Injective toP := fun σ₁ σ₂ h ↦ by
        ext y; apply ιₚ.injective
        have hy := congrArg (fun f : E →ₐ[ℚ] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (f y)) h
        simp only [toP, AlgHom.comp_apply, algebraMap_padicEmbOfPlace] at hy
        exact hy
      exact (Fintype.bijective_iff_injective_and_card toP).2
        ⟨hinj, by rw [NumberField.Embeddings.card E ℂ, AlgHom.card ℚ E (PadicAlgCl p)]⟩
    have hpl_eq (σ : E →+* ℂ) : placeOfEmb (toP σ).toRingHom = placeOfEmb (ιₚ.comp σ) := by
      ext y; rw [mem_placeOfEmb, mem_placeOfEmb]
      change ‖toP σ (y : E)‖ < 1 ↔ ‖ιₚ (σ (y : E))‖ < 1
      rw [← norm_algebraMap' ℂ_[p] (toP σ (y : E))]; simp [toP, algebraMap_padicEmbOfPlace]; rfl
    let eqP : (E →+* ℂ) ≃ (E →ₐ[ℚ] PadicAlgCl p) := Equiv.ofBijective toP htoP_bij
    have hcard_eq : #(Finset.univ.filter fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w) = w.localDeg := by
      rw [← card_filter_placeOfEmb_eq_localDeg E ((mem_finPlacesAbove_iff hp.out).2 hw)]
      refine Finset.card_bij (fun σ _ ↦ eqP σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ eqP.injective h)
        (fun τ hτ ↦ ⟨eqP.symm τ, ?_, eqP.apply_symm_apply τ⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        change placeOfEmb (toP σ).toRingHom = w; rw [hpl_eq, hσ]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        rw [← hpl_eq]; change placeOfEmb (eqP (eqP.symm τ)).toRingHom = w
        rw [eqP.apply_symm_apply, hτ]
    rw [hcard_eq, FinPlace.localDeg, hu w hw, one_mul]
  let : Fintype (ResField (placeOfEmb (ιₚ.comp σ_w))) := Fintype.ofFinite _
  set f_w : ℕ := w.asIdeal.inertiaDeg ℤ
  have h_orb_card : Function.minimalPeriod (cmFieldWord E p).g σ_w = f_w := by
    have h_le : Function.minimalPeriod (cmFieldWord E p).g σ_w ≤ f_w := by
      rw [← hfib_card]
      let orb := (Finset.range (Function.minimalPeriod (cmFieldWord E p).g σ_w)).image
        fun k ↦ (cmFieldWord E p).g^[k] σ_w
      have horb_sub : orb ⊆ Finset.univ.filter fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w := by
        intro σ hσ; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (cmFieldWord_g_iterate_place_and_congr k σ_w).1
      have horb_card : orb.card = Function.minimalPeriod (cmFieldWord E p).g σ_w := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb hab
        exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
      rw [← horb_card]; exact Finset.card_le_card horb_sub
    have h_ge : f_w ≤ Function.minimalPeriod (cmFieldWord E p).g σ_w := by
      set d := Function.minimalPeriod (cmFieldWord E p).g σ_w
      have hper : σ_w ∈ Function.periodicPts (cmFieldWord E p).g := by
        have hord := isOfFinOrder_of_finite (cmFieldWord E p).g
        refine ⟨orderOf (cmFieldWord E p).g, hord.orderOf_pos, ?_⟩
        change ((cmFieldWord E p).g ^ orderOf (cmFieldWord E p).g) σ_w = σ_w
        rw [pow_orderOf_eq_one]; rfl
      have hd_pos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts hper
      have h_pow_fix (u : ResField (placeOfEmb (ιₚ.comp σ_w))) :
          (resFieldToCpRes σ_w u) ^ (p ^ d) = resFieldToCpRes σ_w u := by
        obtain ⟨y, rfl⟩ := algebraMap_ResField_surjective _ u
        rw [resFieldToCpRes_algebraMap, ← map_pow]
        have hcongr := (cmFieldWord_g_iterate_place_and_congr d σ_w).2 y
        have hfix_g : (cmFieldWord E p).g^[d] σ_w = σ_w := Function.iterate_minimalPeriod
        rw [hfix_g] at hcongr
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
          mem_nonunits_iff, isUnit_integer_iff_norm_eq_one]
        change ‖ιₚ (σ_w (y : E)) ^ p ^ d - ιₚ (σ_w (y : E))‖ ≠ 1
        rw [norm_sub_rev]; exact hcongr.ne
      let Sres : Finset (IsLocalRing.ResidueField (valRingCp p)) :=
        Finset.univ.image (resFieldToCpRes σ_w)
      have hSres_card : Sres.card = p ^ f_w := by
        rw [Finset.card_image_of_injective _ (resFieldToCpRes σ_w).injective, Finset.card_univ,
          ← Nat.card_eq_fintype_card, card_ResField, w.q_eq_pow_inertiaDeg hw]
      let Q_poly : Polynomial (IsLocalRing.ResidueField (valRingCp p)) :=
        Polynomial.X ^ (p ^ d) - Polynomial.X
      have hQ_ne : Q_poly ≠ 0 := by
        intro h0
        have hc := congrArg (fun q : Polynomial (IsLocalRing.ResidueField (valRingCp p)) ↦ q.coeff 1) h0
        have hpd_gt : 1 < p ^ d := one_lt_pow₀ hp.out.one_lt hd_pos.ne'
        simp [Q_poly, Polynomial.coeff_X_pow, hpd_gt.ne] at hc
      have hSres_sub : Sres.val ⊆ Q_poly.roots := by
        intro a ha; obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (show a ∈ Sres from ha)
        rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]; simp [Q_poly, h_pow_fix u]
      have hle_pow : p ^ f_w ≤ p ^ d := by
        calc p ^ f_w = Sres.card := hSres_card.symm
          _ ≤ Q_poly.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Sres.nodup).2 hSres_sub)
          _ ≤ Q_poly.natDegree := Polynomial.card_roots' Q_poly
          _ ≤ p ^ d := (Polynomial.natDegree_sub_le _ _).trans
              (max_le (Polynomial.natDegree_X_pow_le _)
                (Polynomial.natDegree_X_le.trans (Nat.one_le_pow d p hp.out.pos)))
      exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hle_pow
    exact le_antisymm h_le h_ge
  refine ⟨h_orb_card, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro σ' hσ'; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hσ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (cmFieldWord_g_iterate_place_and_congr k σ_w).1
  · rw [hfib_card, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact Function.iterate_injOn_Iio_minimalPeriod
      (h_orb_card.symm ▸ Finset.mem_range.1 ha) (h_orb_card.symm ▸ Finset.mem_range.1 hb) hab

/-- **Teichmüller approximation sequence in `𝓞 E` for any element `η : cmFullTorus E p`:**
there is a sequence `x : ℕ → 𝓞 E` such that for EVERY embedding `σ : E →+* ℂ`,
`ιₚ (σ (x n)) → embFullTorusWeight hu σ η` in `ℂ_[p]` as `n → ∞`. -/
theorem exists_fullTorus_seq_tendsto
    (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (η : cmFullTorus E p) :
    ∃ x : ℕ → 𝓞 E, ∀ σ : E →+* ℂ,
      Tendsto (fun n : ℕ ↦ ιₚ (σ (x n : E))) atTop
        (nhds ((embFullTorusWeight hu σ η : ℂ_[p]ˣ) : ℂ_[p])) := by
  let W := cmFieldTorusWord E p hu
  let e := cmFieldTorusEquiv E p hu
  let f₀ : ℕ := (∏ i : CMInertPlace E p, (2 * W.m i)) * (∏ j : CMSplitPair E p, W.h j)
  have hf₀_pos : 0 < f₀ := by
    refine Nat.mul_pos (Finset.prod_pos fun i _ ↦ ?_) (Finset.prod_pos fun j _ ↦ W.hh j)
    have := W.hm i; omega
  have hw_fix (σ : E →+* ℂ) (n : ℕ) :
      ((embFullTorusWeight hu σ η : ℂ_[p]ˣ) : ℂ_[p]) ^ (p ^ (f₀ * n)) =
        ((embFullTorusWeight hu σ η : ℂ_[p]ˣ) : ℂ_[p]) := by
    rw [← Units.val_pow_eq_pow_val]; congr 1
    have hfix1 : embFullTorusWeight hu σ η ^ p ^ f₀ = embFullTorusWeight hu σ η := by
      have hdvd_pow {a b : ℕ} (hab : a ∣ b) (u : ℂ_[p]ˣ) (h1 : u ^ p ^ a = u) : u ^ p ^ b = u := by
        obtain ⟨k, rfl⟩ := hab
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h1]
      unfold embFullTorusWeight
      change (match e σ with
        | Sum.inl ⟨i, x⟩ => teichmullerInert E p hu i (η.1 i) ^ p ^ x.1
        | Sum.inr ⟨j, x, false⟩ => teichmullerSplit E p hu j (η.2 j).1 ^ p ^ x.1
        | Sum.inr ⟨j, x, true⟩ => teichmullerSplit E p hu j (η.2 j).2 ^ p ^ x.1) ^ p ^ f₀ =
        match e σ with
        | Sum.inl ⟨i, x⟩ => teichmullerInert E p hu i (η.1 i) ^ p ^ x.1
        | Sum.inr ⟨j, x, false⟩ => teichmullerSplit E p hu j (η.2 j).1 ^ p ^ x.1
        | Sum.inr ⟨j, x, true⟩ => teichmullerSplit E p hu j (η.2 j).2 ^ p ^ x.1
      rcases e σ with ⟨i, x⟩ | ⟨j, x, o⟩
      · have hcard : Fintype.card (CMResFieldInert E p i) = p ^ (2 * W.m i) :=
          @card_resField_inert E _ _ p _ _ hu i (instFintypeCMResFieldInert i)
        have h1 : teichmullerInert E p hu i (η.1 i) ^ p ^ (2 * W.m i) =
            teichmullerInert E p hu i (η.1 i) := by
          have hu1 : (η.1 i) ^ (p ^ (2 * W.m i) - 1) = 1 := by
            have hc : Fintype.card (CMResFieldInert E p i)ˣ = p ^ (2 * W.m i) - 1 := by
              rw [Fintype.card_units, hcard]
            rw [← hc]; exact pow_card_eq_one
          have hge : 1 ≤ p ^ (2 * W.m i) := Nat.one_le_pow _ _ hp.out.pos
          calc teichmullerInert E p hu i (η.1 i) ^ p ^ (2 * W.m i)
              = teichmullerInert E p hu i (η.1 i) ^ (p ^ (2 * W.m i) - 1) *
                  teichmullerInert E p hu i (η.1 i) := by rw [← pow_succ, Nat.sub_add_cancel hge]
            _ = teichmullerInert E p hu i (η.1 i) := by rw [← map_pow, hu1, map_one, one_mul]
        have hdvd : 2 * W.m i ∣ f₀ :=
          dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
        rw [← pow_mul, mul_comm (p ^ x.1), pow_mul, hdvd_pow hdvd _ h1]
      · have hcard : Fintype.card (CMResFieldSplit E p j) = p ^ W.h j :=
          @card_resField_split E _ _ p _ _ hu j (instFintypeCMResFieldSplit j)
        have h1 (u : (CMResFieldSplit E p j)ˣ) :
            teichmullerSplit E p hu j u ^ p ^ W.h j = teichmullerSplit E p hu j u := by
          have hu1 : u ^ (p ^ W.h j - 1) = 1 := by
            have hc : Fintype.card (CMResFieldSplit E p j)ˣ = p ^ W.h j - 1 := by
              rw [Fintype.card_units, hcard]
            rw [← hc]; exact pow_card_eq_one
          have hge : 1 ≤ p ^ W.h j := Nat.one_le_pow _ _ hp.out.pos
          calc teichmullerSplit E p hu j u ^ p ^ W.h j
              = teichmullerSplit E p hu j u ^ (p ^ W.h j - 1) *
                  teichmullerSplit E p hu j u := by rw [← pow_succ, Nat.sub_add_cancel hge]
            _ = teichmullerSplit E p hu j u := by rw [← map_pow, hu1, map_one, one_mul]
        have hdvd : W.h j ∣ f₀ :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
        cases o <;> dsimp only <;> rw [← pow_mul, mul_comm (p ^ x.1), pow_mul, hdvd_pow hdvd _ (h1 _)]
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hfix1]
  have hw_mem (σ : E →+* ℂ) : ((embFullTorusWeight hu σ η : ℂ_[p]ˣ) : ℂ_[p]) ∈ valRingCp p := by
    have hpow1 : ((embFullTorusWeight hu σ η : ℂ_[p]ˣ) : ℂ_[p]) ^ (p ^ f₀ - 1) = 1 := by
      have h1 := hw_fix σ 1; rw [mul_one] at h1
      have hge : 1 ≤ p ^ f₀ := Nat.one_le_pow _ _ hp.out.pos
      apply mul_right_cancel₀ (Units.ne_zero _)
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel hge, h1]
    have hpos : 0 < p ^ f₀ - 1 := by have : 1 < p ^ f₀ := one_lt_pow₀ hp.out.one_lt hf₀_pos.ne'; omega
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ f₀ - 1, hpos, hpow1⟩).norm_eq_one.le
  have h_local (w : FinPlace E) (hw : (p : 𝓞 E) ∈ w.asIdeal) :
      ∃ xw : 𝓞 E, ∀ σ : E →+* ℂ, placeOfEmb (ιₚ.comp σ) = w →
        ‖ιₚ (σ (xw : E)) - (embFullTorusWeight hu σ η : ℂ_[p])‖ < 1 := by
    have hf_pos : 0 < w.asIdeal.inertiaDeg ℤ := by
      have hq_gt : 1 < w.q := w.one_lt_q
      have hq_eq : w.q = p ^ w.asIdeal.inertiaDeg ℤ := w.q_eq_pow_inertiaDeg hw
      by_contra h0; have : w.asIdeal.inertiaDeg ℤ = 0 := by omega
      rw [this, pow_zero] at hq_eq; omega
    have hfib_ne : (Finset.univ.filter fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w).Nonempty := by
      let toP : (E →+* ℂ) → (E →ₐ[ℚ] PadicAlgCl p) := fun σ ↦
        (padicEmbOfPlace (galoisClosureC E)).comp (toGaloisClosureC E σ)
      have htoP_bij : Function.Bijective toP := by
        have hinj : Function.Injective toP := fun σ₁ σ₂ h ↦ by
          ext y; apply ιₚ.injective
          have hy := congrArg (fun f : E →ₐ[ℚ] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (f y)) h
          simp only [toP, AlgHom.comp_apply, algebraMap_padicEmbOfPlace] at hy
          exact hy
        exact (Fintype.bijective_iff_injective_and_card toP).2
          ⟨hinj, by rw [NumberField.Embeddings.card E ℂ, AlgHom.card ℚ E (PadicAlgCl p)]⟩
      have hpl_eq (σ : E →+* ℂ) : placeOfEmb (toP σ).toRingHom = placeOfEmb (ιₚ.comp σ) := by
        ext y; rw [mem_placeOfEmb, mem_placeOfEmb]
        change ‖toP σ (y : E)‖ < 1 ↔ ‖ιₚ (σ (y : E))‖ < 1
        rw [← norm_algebraMap' ℂ_[p] (toP σ (y : E))]; simp [toP, algebraMap_padicEmbOfPlace]; rfl
      let eqP : (E →+* ℂ) ≃ (E →ₐ[ℚ] PadicAlgCl p) := Equiv.ofBijective toP htoP_bij
      have hcard_eq : #(Finset.univ.filter fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w) =
          w.asIdeal.inertiaDeg ℤ := by
        have hc : #(Finset.univ.filter fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w) = w.localDeg := by
          rw [← card_filter_placeOfEmb_eq_localDeg E ((mem_finPlacesAbove_iff hp.out).2 hw)]
          refine Finset.card_bij (fun σ _ ↦ eqP σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ eqP.injective h)
            (fun τ hτ ↦ ⟨eqP.symm τ, ?_, eqP.apply_symm_apply τ⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
            change placeOfEmb (toP σ).toRingHom = w; rw [hpl_eq, hσ]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            rw [← hpl_eq]; change placeOfEmb (eqP (eqP.symm τ)).toRingHom = w
            rw [eqP.apply_symm_apply, hτ]
        rw [hc, FinPlace.localDeg, hu w hw, one_mul]
      exact Finset.card_pos.1 (by rw [hcard_eq]; exact hf_pos)
    obtain ⟨σ_w, hσ_w_mem⟩ := hfib_ne
    have hσ_w : placeOfEmb (ιₚ.comp σ_w) = w := (Finset.mem_filter.1 hσ_w_mem).2
    let : Fintype (ResField (placeOfEmb (ιₚ.comp σ_w))) := Fintype.ofFinite _
    set f_w : ℕ := w.asIdeal.inertiaDeg ℤ
    obtain ⟨h_orb_card, horb_eq⟩ := cmFieldWord_g_orbit_eq_placeFibre hu σ_w
    rw [hσ_w] at h_orb_card horb_eq
    have hfix_wt : embFullTorusWeight hu σ_w η ^ p ^ f_w = embFullTorusWeight hu σ_w η := by
      rw [← embFullTorusWeight_g_iterate f_w σ_w η]
      have hfg : (cmFieldWord E p).g^[f_w] σ_w = σ_w := by
        rw [show f_w = Function.minimalPeriod (cmFieldWord E p).g σ_w from h_orb_card.symm]
        exact Function.iterate_minimalPeriod
      rw [hfg]
    let Sres : Finset (IsLocalRing.ResidueField (valRingCp p)) :=
      Finset.univ.image (resFieldToCpRes σ_w)
    have hSres_card : Sres.card = p ^ f_w := by
      rw [Finset.card_image_of_injective _ (resFieldToCpRes σ_w).injective, Finset.card_univ,
        ← Nat.card_eq_fintype_card, card_ResField, hσ_w, w.q_eq_pow_inertiaDeg hw]
    let Q_poly : Polynomial (IsLocalRing.ResidueField (valRingCp p)) :=
      Polynomial.X ^ (p ^ f_w) - Polynomial.X
    have hQ_ne : Q_poly ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : Polynomial (IsLocalRing.ResidueField (valRingCp p)) ↦ q.coeff 1) h0
      have hpf_gt : 1 < p ^ f_w := one_lt_pow₀ hp.out.one_lt hf_pos.ne'
      simp [Q_poly, Polynomial.coeff_X_pow, hpf_gt.ne] at hc
    have hSres_sub : Sres.val ⊆ Q_poly.roots := by
      intro a ha; obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (show a ∈ Sres from ha)
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
      obtain ⟨y, rfl⟩ := algebraMap_ResField_surjective _ u
      rw [resFieldToCpRes_algebraMap]; simp only [Q_poly, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, ← map_pow]
      have hcongr := (cmFieldWord_g_iterate_place_and_congr f_w σ_w).2 y
      have hfix_g : (cmFieldWord E p).g^[f_w] σ_w = σ_w := by
        rw [show f_w = Function.minimalPeriod (cmFieldWord E p).g σ_w from h_orb_card.symm]
        exact Function.iterate_minimalPeriod
      rw [hfix_g] at hcongr
      rw [sub_eq_zero, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_integer_iff_norm_eq_one]
      change ‖ιₚ (σ_w (y : E)) ^ p ^ f_w - ιₚ (σ_w (y : E))‖ ≠ 1
      rw [norm_sub_rev]; exact hcongr.ne
    have hQ_deg : Q_poly.natDegree ≤ p ^ f_w :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _)
        (Polynomial.natDegree_X_le.trans (Nat.one_le_pow f_w p hp.out.pos)))
    have hroots_eq : Q_poly.roots = Sres.val :=
      (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset Sres.nodup).2 hSres_sub)
        (by
          change Q_poly.roots.card ≤ Sres.card
          rw [hSres_card]
          exact (Polynomial.card_roots' Q_poly).trans hQ_deg)).symm
    let w_val : valRingCp p := ⟨(embFullTorusWeight hu σ_w η : ℂ_[p]), hw_mem σ_w⟩
    have hw_root : IsLocalRing.residue (valRingCp p) w_val ∈ Q_poly.roots := by
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
      simp only [Q_poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
        sub_eq_zero]
      congr 1; apply Subtype.ext
      simpa [w_val] using congrArg Units.val hfix_wt
    rw [hroots_eq] at hw_root
    obtain ⟨u_res, -, hu_res⟩ := Finset.mem_image.1 (show IsLocalRing.residue (valRingCp p) w_val ∈ Sres from hw_root)
    obtain ⟨xw, hxw⟩ := algebraMap_ResField_surjective (placeOfEmb (ιₚ.comp σ_w)) u_res
    refine ⟨xw, fun σ hσ ↦ ?_⟩
    have hσ_mem : σ ∈ (Finset.range f_w).image fun k ↦ (cmFieldWord E p).g^[k] σ_w :=
      horb_eq.symm ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hσ_mem
    rw [embFullTorusWeight_g_iterate k σ_w η, Units.val_pow_eq_pow_val]
    have hpow_lt : ‖ιₚ (σ_w (xw : E)) ^ p ^ k - ((embFullTorusWeight hu σ_w η : ℂ_[p]) ^ p ^ k)‖ < 1 := by
      have hres_pow : IsLocalRing.residue (valRingCp p)
          (⟨ιₚ (σ_w (xw : E)), norm_ringOfIntegers_le (ιₚ.comp σ_w) xw⟩ ^ p ^ k - w_val ^ p ^ k) = 0 := by
        have hres_eq : IsLocalRing.residue (valRingCp p)
            ⟨ιₚ (σ_w (xw : E)), norm_ringOfIntegers_le (ιₚ.comp σ_w) xw⟩ =
            IsLocalRing.residue (valRingCp p) w_val := by
          rw [← hu_res, ← hxw, resFieldToCpRes_algebraMap]
        rw [map_sub, map_pow, map_pow, hres_eq, sub_self]
      have hnot_u : ¬ IsUnit (⟨ιₚ (σ_w (xw : E)), norm_ringOfIntegers_le (ιₚ.comp σ_w) xw⟩ ^ p ^ k -
          w_val ^ p ^ k : valRingCp p) := by
        rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
        exact hres_pow
      rw [isUnit_integer_iff_norm_eq_one] at hnot_u
      have hle : ‖ιₚ (σ_w (xw : E)) ^ p ^ k - (embFullTorusWeight hu σ_w η : ℂ_[p]) ^ p ^ k‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_ringOfIntegers_le (ιₚ.comp σ_w) xw))
          (by rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw_mem σ_w)))
      exact lt_of_le_of_ne hle hnot_u
    have hsplit : ιₚ (((cmFieldWord E p).g^[k] σ_w) (xw : E)) -
        (embFullTorusWeight hu σ_w η : ℂ_[p]) ^ p ^ k =
        (ιₚ (((cmFieldWord E p).g^[k] σ_w) (xw : E)) - ιₚ (σ_w (xw : E)) ^ p ^ k) +
        (ιₚ (σ_w (xw : E)) ^ p ^ k - (embFullTorusWeight hu σ_w η : ℂ_[p]) ^ p ^ k) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((cmFieldWord_g_iterate_place_and_congr k σ_w).2 xw) hpow_lt)
  let S := finPlacesAbove E p
  have h_loc_S : ∀ u : S, ∃ xw : 𝓞 E, ∀ σ : E →+* ℂ, placeOfEmb (ιₚ.comp σ) = u.1 →
      ‖ιₚ (σ (xw : E)) - (embFullTorusWeight hu σ η : ℂ_[p])‖ < 1 :=
    fun u ↦ h_local u.1 ((mem_finPlacesAbove_iff hp.out).1 u.2)
  choose x_loc hx_loc using h_loc_S
  have hcop : Pairwise fun u v : S ↦ IsCoprime u.1.asIdeal v.1.asIdeal := by
    intro u v huv
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (u.1.isMaximal.coprime_of_ne v.1.isMaximal (fun h ↦ huv (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h))))
  obtain ⟨x₀, hx₀⟩ := Ideal.exists_forall_sub_mem_ideal hcop x_loc
  refine ⟨fun n ↦ x₀ ^ p ^ (f₀ * n), fun σ ↦ ?_⟩
  let u : S := ⟨placeOfEmb (ιₚ.comp σ), (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_placeOfEmb _)⟩
  have hdiff : ‖ιₚ (σ (x₀ : E)) - (embFullTorusWeight hu σ η : ℂ_[p])‖ < 1 := by
    have h1 : ‖ιₚ (σ (x₀ : E)) - ιₚ (σ (x_loc u : E))‖ < 1 := by
      have hmem := (mem_placeOfEmb (ιₚ.comp σ) (x₀ - x_loc u)).1 (hx₀ u)
      simpa only [RingHom.comp_apply, map_sub] using hmem
    have hsplit : ιₚ (σ (x₀ : E)) - (embFullTorusWeight hu σ η : ℂ_[p]) =
        (ιₚ (σ (x₀ : E)) - ιₚ (σ (x_loc u : E))) +
        (ιₚ (σ (x_loc u : E)) - (embFullTorusWeight hu σ η : ℂ_[p])) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 (hx_loc u σ rfl))
  have htend := (tendsto_sub_pow_prime_pow_zero (norm_ringOfIntegers_le (ιₚ.comp σ) x₀)
    (hw_mem σ) hdiff).comp (tendsto_id.const_mul_atTop' hf₀_pos)
  have hfun : (fun n : ℕ ↦ ιₚ (σ ((x₀ ^ p ^ (f₀ * n) : 𝓞 E) : E))) =
      fun n : ℕ ↦ (ιₚ (σ (x₀ : E)) ^ p ^ (f₀ * n) -
        ((embFullTorusWeight hu σ η : ℂ_[p]ˣ) : ℂ_[p]) ^ p ^ (f₀ * n)) +
        ((embFullTorusWeight hu σ η : ℂ_[p]ˣ) : ℂ_[p]) := by
    funext n
    rw [hw_fix σ n, show ((x₀ ^ p ^ (f₀ * n) : 𝓞 E) : E) = (x₀ : E) ^ p ^ (f₀ * n) by push_cast; rfl,
      map_pow, map_pow]
    ring
  rw [hfun]
  simpa using htend.add tendsto_const_nhds

omit [PadicPlace p] in
/-- Helper: finite product of convergent sequences in `ℂ_[p]`. -/
private lemma tendsto_finset_prod_cp {α : Type} (s : Finset α)
    (f : α → ℕ → ℂ_[p]) (l : α → ℂ_[p])
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (nhds (∏ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [PadicPlace p] in
/-- Same limit closure after substituting a fixed `Z` (`constantCoeff = 0`):
if `(rescale (a n) f).subst Z ∈ seriesToCp.range` for all `n` and `a n τ → c τ`,
then `(rescale c f).subst Z ∈ seriesToCp.range`! -/
theorem subst_rescale_mem_seriesToCp_of_tendsto {σ : Type} [Fintype σ]
    (f : MvPowerSeries σ ℂ_[p]) (Z : σ → MvPowerSeries σ ℂ_[p]) (hZ₀ : ∀ i, constantCoeff (Z i) = 0)
    (a : ℕ → σ → ℂ_[p]) (c : σ → ℂ_[p])
    (hlim : ∀ i : σ, Tendsto (fun n ↦ a n i) atTop (nhds (c i)))
    (hint : ∀ n, (rescale (a n) f).subst Z ∈ seriesToCp.range) :
    (rescale c f).subst Z ∈ seriesToCp.range := by
  have hresc_lim : Tendsto (fun n ↦ rescale (a n) f) atTop (𝓝 (rescale c f)) := by
    change Tendsto (fun n d ↦ coeff d (rescale (a n) f)) atTop (𝓝 (fun d ↦ coeff d (rescale c f)))
    rw [tendsto_pi_nhds]
    intro d
    simp only [coeff_rescale]
    refine Tendsto.mul ?_ tendsto_const_nhds
    rw [Finsupp.prod]
    exact tendsto_finset_prod_cp d.support (fun i n ↦ a n i ^ d i) (fun i ↦ c i ^ d i)
      fun i _ ↦ (hlim i).pow (d i)
  have hsub_lim : Tendsto (fun n ↦ (rescale (a n) f).subst Z) atTop (𝓝 ((rescale c f).subst Z)) :=
    (New.continuous_subst_of_constantCoeff_eq_zero (Z := Z) hZ₀).continuousAt.tendsto.comp hresc_lim
  rw [mem_range_seriesToCp_iff]
  intro d
  have hd_lim : Tendsto (fun n ↦ ‖coeff d ((rescale (a n) f).subst Z)‖) atTop
      (𝓝 ‖coeff d ((rescale c f).subst Z)‖) :=
    ((tendsto_pi_nhds.mp hsub_lim) d).norm
  exact le_of_tendsto hd_lim (Eventually.of_forall fun n ↦ mem_range_seriesToCp_iff.mp (hint n) d)

/-- Helper: `predMark` on `InfinitePlace E` via `cmFieldWord E p`. -/
def cmPredMark (E : Type) [Field E] [CMType E] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (τ : InfinitePlace E) : InfinitePlace E :=
  cmFieldWord_markEquiv E p ((cmFieldWord E p).predMark ((cmFieldWord_markEquiv E p).symm τ))

/-- Helper: `predExp` on `InfinitePlace E` via `cmFieldWord E p`. -/
def cmPredExp (E : Type) [Field E] [CMType E] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (τ : InfinitePlace E) : ℕ :=
  (cmFieldWord E p).predExp ((cmFieldWord_markEquiv E p).symm τ)

/-- Helper: `radius` on `InfinitePlace E` via `cmFieldWord E p`. -/
def cmRadius (E : Type) [Field E] [CMType E] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (τ : InfinitePlace E) : ℝ :=
  (cmFieldWord E p).radius p ((cmFieldWord_markEquiv E p).symm τ)

lemma cmPredMark_placeOfEmb (τ : InfinitePlace E) :
    placeOfEmb (ιₚ.comp (Φ (cmPredMark E p τ))) = placeOfEmb (ιₚ.comp (Φ τ)) := by
  have h1 := cmFieldWord_placeOfEmb_predMark E p ((cmFieldWord_markEquiv E p).symm τ)
  have h2 : (((cmFieldWord E p).predMark ((cmFieldWord_markEquiv E p).symm τ)).1) =
      Φ (cmPredMark E p τ) := by
    exact ((cmFieldWord E p).predMark ((cmFieldWord_markEquiv E p).symm τ)).2
  have h3 : ((cmFieldWord_markEquiv E p).symm τ).1 = Φ τ := by
    have h4 := ((cmFieldWord_markEquiv E p).symm τ).2
    have h5 : cmFieldWord_markEquiv E p ((cmFieldWord_markEquiv E p).symm τ) = τ :=
      (cmFieldWord_markEquiv E p).apply_symm_apply τ
    exact h4.trans (congrArg Φ h5)
  rw [← h2, ← h3]; exact h1

lemma nativeCMWord_pred_step {R : Type} [Fintype R] (W : NativeCMWord R) (r : W.Mark) :
    W.g^[W.predExp r] (W.predMark r).1 = r.1 ∧
    ∀ s, 1 ≤ s → s < W.predExp r → ¬ W.mark (W.g^[s] (W.predMark r).1) := by
  set k0 := W.predExp r - 1
  have hk_eq : W.predExp r = k0 + 1 := by
    dsimp only [k0]; rw [NativeCMWord.predExp]; omega
  have hspec := (W.predExp_eq_iff r k0).1 hk_eq
  have hpm : (W.predMark r).1 = W.g.symm^[k0] (W.g.symm r.1) := by
    change W.g.symm^[_] (W.g.symm r.1) = W.g.symm^[k0] (W.g.symm r.1)
    rw [(Nat.find_eq_iff _).2 hspec]
  have hg_inv (n : ℕ) (x : R) : W.g^[n] (W.g.symm^[n] x) = x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
  constructor
  · rw [hk_eq, hpm, Function.iterate_succ_apply', ← Function.iterate_succ_apply W.g.symm k0 r.1,
      ← Function.iterate_succ_apply' W.g k0, hg_inv (k0 + 1) r.1]
  · intro s hs1 hsk
    have hshift : W.g^[s] (W.predMark r).1 = W.g.symm^[k0 - s] (W.g.symm r.1) := by
      rw [hpm]
      have hk_split : k0 = s + (k0 - s) := by omega
      conv_lhs => rw [hk_split, Function.iterate_add_apply]
      exact hg_inv s _
    rw [hshift]
    exact hspec.2 (k0 - s) (by omega)

lemma cmPredMark_bijective : Function.Bijective (cmPredMark E p) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro τ₁ τ₂ h
  apply (cmFieldWord_markEquiv E p).symm.injective
  have heq := (cmFieldWord_markEquiv E p).injective h
  set W := cmFieldWord E p
  set r₁ : W.Mark := (cmFieldWord_markEquiv E p).symm τ₁
  set r₂ : W.Mark := (cmFieldWord_markEquiv E p).symm τ₂
  have heq' : W.predMark r₁ = W.predMark r₂ := heq
  have h1 := nativeCMWord_pred_step W r₁
  have h2 := nativeCMWord_pred_step W r₂
  rw [heq'] at h1
  have hexp : W.predExp r₁ = W.predExp r₂ := by
    rcases lt_trichotomy (W.predExp r₁) (W.predExp r₂) with hlt | heq'' | hgt
    · exfalso; exact h2.2 (W.predExp r₁) (by rw [NativeCMWord.predExp]; omega) hlt (h1.1.symm ▸ r₁.2)
    · exact heq''
    · exfalso; exact h1.2 (W.predExp r₂) (by rw [NativeCMWord.predExp]; omega) hgt (h2.1.symm ▸ r₂.2)
  exact Subtype.ext (by rw [← h1.1, hexp, h2.1])

private lemma torusWord_g_iterate {ι κ : Type} [Fintype ι] [Fintype κ]
    (W : TorusCMWord ι κ) (k : ℕ) :
    ∀ r : TorusPos W.m W.h,
      W.toNativeCMWord.g^[k] r =
        match r with
        | Sum.inl ⟨i, x⟩ => Sum.inl ⟨i, ⟨(x.1 + k) % (2 * W.m i), Nat.mod_lt _ (by have := W.hm i; omega)⟩⟩
        | Sum.inr ⟨j, (x, o)⟩ => Sum.inr ⟨j, (⟨(x.1 + k) % W.h j, Nat.mod_lt _ (W.hh j)⟩, o)⟩ := by
  induction k with
  | zero =>
    rintro (⟨i, x⟩ | ⟨j, x, o⟩)
    · simp [Nat.mod_eq_of_lt x.2]
    · simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    intro r
    rw [Function.iterate_succ_apply', ih r]
    rcases r with ⟨i, x⟩ | ⟨j, x, o⟩
    · simp only [TorusCMWord.g_inl, Nat.mod_add_mod, add_assoc]
    · simp only [TorusCMWord.g_inr, Nat.mod_add_mod, add_assoc]

/-- Two embeddings lie above the same finite place `w ∣ p` iff they belong to the same
Frobenius-orbit component of `cmFieldTorusEquiv E p hu`. -/
private lemma placeOfEmb_eq_iff_same_orbit_emb (σ₁ σ₂ : E →+* ℂ) :
    placeOfEmb (ιₚ.comp σ₁) = placeOfEmb (ιₚ.comp σ₂) ↔
      match cmFieldTorusEquiv E p hu σ₁, cmFieldTorusEquiv E p hu σ₂ with
      | Sum.inl ⟨i₁, _⟩, Sum.inl ⟨i₂, _⟩ => i₁ = i₂
      | Sum.inr ⟨j₁, (_, o₁)⟩, Sum.inr ⟨j₂, (_, o₂)⟩ => j₁ = j₂ ∧ o₁ = o₂
      | _, _ => False := by
  let W := cmFieldTorusWord E p hu
  let e := cmFieldTorusEquiv E p hu
  have hiter_e (k : ℕ) (σ : E →+* ℂ) :
      e ((cmFieldWord E p).g^[k] σ) = W.toNativeCMWord.g^[k] (e σ) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      apply e.symm.injective
      rw [Equiv.symm_apply_apply, cmFieldTorusEquiv_symm_g, Equiv.symm_apply_apply]
  have hplace_iff : placeOfEmb (ιₚ.comp σ₁) = placeOfEmb (ιₚ.comp σ₂) ↔
      ∃ k : ℕ, σ₂ = (cmFieldWord E p).g^[k] σ₁ := by
    constructor
    · intro hpl
      have horb := (cmFieldWord_g_orbit_eq_placeFibre hu σ₁).2
      have hmem : σ₂ ∈ (Finset.range ((placeOfEmb (ιₚ.comp σ₁)).asIdeal.inertiaDeg ℤ)).image
          (fun k ↦ (cmFieldWord E p).g^[k] σ₁) := by
        rw [horb]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpl.symm⟩
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hmem
      exact ⟨k, hk.symm⟩
    · rintro ⟨k, rfl⟩
      exact (cmFieldWord_g_iterate_place_and_congr k σ₁).1.symm
  rw [hplace_iff]
  have htorus_iff : (∃ k : ℕ, σ₂ = (cmFieldWord E p).g^[k] σ₁) ↔
      ∃ k : ℕ, e σ₂ = W.toNativeCMWord.g^[k] (e σ₁) := by
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k, by rw [hk, hiter_e]⟩
    · exact ⟨k, e.injective (by rw [hk, hiter_e])⟩
  rw [htorus_iff]
  generalize e σ₁ = r₁
  generalize e σ₂ = r₂
  rcases r₁ with ⟨i₁, x₁⟩ | ⟨j₁, x₁, o₁⟩ <;> rcases r₂ with ⟨i₂, x₂⟩ | ⟨j₂, x₂, o₂⟩
  · constructor
    · rintro ⟨k, hk⟩; rw [torusWord_g_iterate] at hk; dsimp only at hk
      injection hk with hsig
      exact (Sigma.mk.inj_iff.mp hsig).1.symm
    · intro hi; cases hi
      refine ⟨2 * W.m i₁ + x₂.1 - x₁.1, ?_⟩
      rw [torusWord_g_iterate]; dsimp only
      congr 1; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      change x₂.1 = (x₁.1 + (2 * W.m i₁ + x₂.1 - x₁.1)) % (2 * W.m i₁)
      have hx1 : x₁.1 < 2 * W.m i₁ := x₁.2
      have hx2 : x₂.1 < 2 * W.m i₁ := x₂.2
      have hsum : x₁.1 + (2 * W.m i₁ + x₂.1 - x₁.1) = x₂.1 + 2 * W.m i₁ := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx2]
  · constructor
    · rintro ⟨k, hk⟩; rw [torusWord_g_iterate] at hk; dsimp only at hk; cases hk
    · intro h; exact False.elim h
  · constructor
    · rintro ⟨k, hk⟩; rw [torusWord_g_iterate] at hk; dsimp only at hk; cases hk
    · intro h; exact False.elim h
  · constructor
    · rintro ⟨k, hk⟩; rw [torusWord_g_iterate] at hk; dsimp only at hk
      injection hk with hsig
      obtain ⟨hj, hrest⟩ := Sigma.mk.inj_iff.mp hsig
      subst hj
      have hpair := eq_of_heq hrest
      exact ⟨rfl, (Prod.mk.inj hpair).2.symm⟩
    · rintro ⟨hj, ho⟩; subst hj; subst ho
      refine ⟨W.h j₁ + x₂.1 - x₁.1, ?_⟩
      rw [torusWord_g_iterate]; dsimp only
      congr 1; refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) rfl))
      change x₂.1 = (x₁.1 + (W.h j₁ + x₂.1 - x₁.1)) % W.h j₁
      have hx1 : x₁.1 < W.h j₁ := x₁.2
      have hx2 : x₂.1 < W.h j₁ := x₂.2
      have hsum : x₁.1 + (W.h j₁ + x₂.1 - x₁.1) = x₂.1 + W.h j₁ := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx2]

private lemma placeOfEmb_eq_iff_same_orbit (τ₁ τ₂ : InfinitePlace E) :
    placeOfEmb (ιₚ.comp (Φ τ₁)) = placeOfEmb (ιₚ.comp (Φ τ₂)) ↔
      match cmFieldTorusEquiv E p hu (Φ τ₁), cmFieldTorusEquiv E p hu (Φ τ₂) with
      | Sum.inl ⟨i₁, _⟩, Sum.inl ⟨i₂, _⟩ => i₁ = i₂
      | Sum.inr ⟨j₁, (_, o₁)⟩, Sum.inr ⟨j₂, (_, o₂)⟩ => j₁ = j₂ ∧ o₁ = o₂
      | _, _ => False :=
  placeOfEmb_eq_iff_same_orbit_emb (hu := hu) (Φ τ₁) (Φ τ₂)

/-- Positive integer radius exponent on `InfinitePlace E`, satisfying
`(cmRadiusExp hu τ : ℝ) = (cmFieldTorusWord E p hu).radiusDenom p * cmRadius E p τ`. -/
def cmRadiusExp (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (τ : InfinitePlace E) : ℕ :=
  (cmFieldTorusWord E p hu).radiusExp p ((cmFieldTorus_markEquiv E p hu).symm τ)

lemma cmRadiusExp_eq_mul_cmRadius (τ : InfinitePlace E) :
    (cmRadiusExp hu τ : ℝ) = ((cmFieldTorusWord E p hu).radiusDenom p : ℝ) * cmRadius E p τ := by
  have h1 : ((cmRadiusExp hu τ : ℕ) : ℚ) =
      ((cmFieldTorusWord E p hu).radiusDenom p : ℚ) *
        markRadius p (cmFieldTorusWord E p hu).m (cmFieldTorusWord E p hu).h
          (cmFieldTorusWord E p hu).b (cmFieldTorusWord E p hu).bZ
          (cmFieldTorusWord E p hu).b' (cmFieldTorusWord E p hu).bZ'
          ((cmFieldTorusWord E p hu).markEquiv ((cmFieldTorus_markEquiv E p hu).symm τ)) :=
    TorusCMWord.radiusExp_spec _ _
  have h2 := congrArg ((↑) : ℚ → ℝ) h1
  push_cast at h2
  rw [TorusCMWord.markRadius_eq_radius, cmFieldTorus_radius_eq] at h2
  exact h2

/-- Radius balance identity on `InfinitePlace E`:
`p ^ cmPredExp τ * cmRadius (cmPredMark τ) = cmRadius τ + 1`. -/
theorem cmRadius_pred_balance (τ : InfinitePlace E) :
    (p : ℝ) ^ cmPredExp E p τ * cmRadius E p (cmPredMark E p τ) = cmRadius E p τ + 1 := by
  set W := cmFieldWord E p
  set r : W.Mark := (cmFieldWord_markEquiv E p).symm τ
  have hr_pred : (cmFieldWord_markEquiv E p).symm (cmPredMark E p τ) = W.predMark r := by
    simp [cmPredMark, r, W]
  change (p : ℝ) ^ W.predExp r * W.radius p ((cmFieldWord_markEquiv E p).symm (cmPredMark E p τ)) =
    W.radius p r + 1
  rw [hr_pred]
  set k := W.predExp r
  have hk_pos : 0 < k := by rw [show k = W.predExp r from rfl, NativeCMWord.predExp]; omega
  have hstep := nativeCMWord_pred_step W r
  have hgeom : Summable fun j : ℕ ↦ (p : ℝ)⁻¹ ^ j :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
  let f : ℕ → ℝ := fun j ↦ if 0 < j ∧ W.mark (W.g^[j] (W.predMark r).1) then (p : ℝ)⁻¹ ^ j else 0
  have hf_sum : Summable f :=
    hgeom.of_nonneg_of_le (fun j ↦ by dsimp [f]; split_ifs <;> positivity)
      (fun j ↦ by dsimp [f]; split_ifs; exact le_rfl; positivity)
  have hsplit := (hf_sum.sum_add_tsum_nat_add k).symm
  have hhead : ∑ j ∈ range k, f j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    dsimp [f]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · rw [ite_eq_right (fun h ↦ hstep.2 j hjpos (Finset.mem_range.1 hj) h.2)]
  have htail : ∑' m : ℕ, f (m + k) = (p : ℝ)⁻¹ ^ k * (1 + W.radius p r) := by
    have hf_shift : (fun m : ℕ ↦ f (m + k)) = fun m : ℕ ↦
        (p : ℝ)⁻¹ ^ k * (if m = 0 then (1 : ℝ) else
          if 0 < m ∧ W.mark (W.g^[m] r.1) then (p : ℝ)⁻¹ ^ m else 0) := by
      funext m
      dsimp [f]
      rw [Function.iterate_add_apply, hstep.1, pow_add]
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp [hk_pos, r.2]
      · simp only [hmpos.ne', ↓reduceIte, hmpos, true_and, show 0 < m + k by omega]
        split_ifs <;> ring
    rw [hf_shift, tsum_mul_left]
    congr 1
    let g : ℕ → ℝ := fun m ↦ if m = 0 then (1 : ℝ) else if 0 < m ∧ W.mark (W.g^[m] r.1) then (p : ℝ)⁻¹ ^ m else 0
    have hg_sum : Summable g := by
      have hg_shift : Summable (fun m : ℕ ↦ g (m + 1)) :=
        (hgeom.comp_injective Nat.succ_injective).of_nonneg_of_le
          (fun m ↦ by dsimp [g]; split_ifs <;> positivity)
          (fun m ↦ by
            change (if m + 1 = 0 then (1 : ℝ) else if 0 < m + 1 ∧ W.mark (W.g^[m + 1] r.1) then (p : ℝ)⁻¹ ^ (m + 1) else 0) ≤ (p : ℝ)⁻¹ ^ (m + 1)
            rw [ite_eq_right (Nat.succ_ne_zero m)]
            split_ifs
            · exact le_rfl
            · positivity)
      exact (summable_nat_add_iff 1).1 hg_shift
    rw [← hg_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have hg0 : g 0 = 1 := by simp [g]
    rw [hg0]
    congr 1
    have hrad_sum : Summable (fun m : ℕ ↦ if 0 < m ∧ W.mark (W.g^[m] r.1) then (p : ℝ)⁻¹ ^ m else 0) :=
      hgeom.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) (fun m ↦ by split_ifs; exact le_rfl; positivity)
    rw [NativeCMWord.radius, ← hrad_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp [g]
  change (p : ℝ) ^ k * ∑' j, f j = W.radius p r + 1
  rw [hsplit, hhead, zero_add, htail, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), one_pow, one_mul, add_comm]

/-- Exact integer balance `p ^ cmPredExp τ * cmRadiusExp hu (cmPredMark τ) = cmRadiusExp hu τ + radiusDenom`. -/
theorem cmRadiusExp_pred_balance (τ : InfinitePlace E) :
    p ^ cmPredExp E p τ * cmRadiusExp hu (cmPredMark E p τ) =
      cmRadiusExp hu τ + (cmFieldTorusWord E p hu).radiusDenom p := by
  have hR : ((p ^ cmPredExp E p τ * cmRadiusExp hu (cmPredMark E p τ) : ℕ) : ℝ) =
      ((cmRadiusExp hu τ + (cmFieldTorusWord E p hu).radiusDenom p : ℕ) : ℝ) := by
    push_cast
    rw [cmRadiusExp_eq_mul_cmRadius, cmRadiusExp_eq_mul_cmRadius]
    have hb := cmRadius_pred_balance (E := E) (p := p) τ
    linear_combination ((cmFieldTorusWord E p hu).radiusDenom p : ℝ) * hb
  exact_mod_cast hR

lemma cmRadiusExp_pos (τ : InfinitePlace E) : 0 < cmRadiusExp hu τ := by
  set W := cmFieldTorusWord E p hu
  set r := (cmFieldTorus_markEquiv E p hu).symm τ
  have hden_pos : 0 < W.radiusDenom p := W.radiusDenom_pos
  have hrad_pos : 0 < W.toNativeCMWord.radius p r := by
    have hper : r.1 ∈ Function.periodicPts W.toNativeCMWord.g := by
      have hord := isOfFinOrder_of_finite W.toNativeCMWord.g
      refine ⟨orderOf W.toNativeCMWord.g, hord.orderOf_pos, ?_⟩
      change (W.toNativeCMWord.g ^ orderOf W.toNativeCMWord.g) r.1 = r.1
      rw [pow_orderOf_eq_one]; rfl
    set d := Function.minimalPeriod W.toNativeCMWord.g r.1
    have hd_pos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts hper
    have hd_fix : W.toNativeCMWord.g^[d] r.1 = r.1 := Function.iterate_minimalPeriod
    have hgeom : Summable fun j : ℕ ↦ (p : ℝ)⁻¹ ^ j :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
    have hsum : Summable fun j : ℕ ↦ if 0 < j ∧ W.toNativeCMWord.mark (W.toNativeCMWord.g^[j] r.1) then (p : ℝ)⁻¹ ^ j else 0 :=
      hgeom.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) (fun j ↦ by split_ifs; exact le_rfl; positivity)
    have hle := Summable.le_tsum hsum d (fun j _ ↦ by split_ifs <;> positivity)
    have hterm : (if 0 < d ∧ W.toNativeCMWord.mark (W.toNativeCMWord.g^[d] r.1) then (p : ℝ)⁻¹ ^ d else 0) = (p : ℝ)⁻¹ ^ d := by
      rw [ite_eq_left ⟨hd_pos, hd_fix.symm ▸ r.2⟩]
    rw [hterm] at hle
    have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
    exact lt_of_lt_of_le (by positivity) hle
  have hR : (0 : ℝ) < (cmRadiusExp hu τ : ℝ) := by
    rw [cmRadiusExp_eq_mul_cmRadius, cmRadius, ← cmFieldTorus_radius_eq E p hu τ]
    exact mul_pos (mod_cast hden_pos) hrad_pos
  exact_mod_cast hR

private def cycleDataHelper {ι : Type} (f : ι → ι) (k : ι → ℕ) (α : ι → (valRingCp p)ˣ)
    (x₀ : ι) (L : ℕ) : ℕ → ℕ × (valRingCp p)ˣ
  | 0 => (0, 1)
  | d + 1 =>
    let prev := cycleDataHelper f k α x₀ L d
    let x := f^[L - (d + 1)] x₀
    (prev.1 + k x, (α x)⁻¹ * prev.2 ^ (p ^ k x))

omit [PadicPlace p] in
/-- **Cyclic unit-scaling solver over `IsAlgClosed ℂ_[p]`:**
for any finite bijection `f : ι → ι`, positive exponent function `k : ι → ℕ`, and unit
coefficients `α : ι → (valRingCp p)ˣ`, there exists `s : ι → (valRingCp p)ˣ` satisfying
`s (f i) ^ (p ^ k i) = α i * s i` for all `i : ι`. -/
theorem exists_cyclic_scaleUnits {ι : Type} [Fintype ι]
    (f : ι → ι) (hf : Function.Bijective f)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (α : ι → (valRingCp p)ˣ) :
    ∃ s : ι → (valRingCp p)ˣ, ∀ i : ι, s (f i) ^ (p ^ k i) = α i * s i := by
  let perm : Equiv.Perm ι := Equiv.ofBijective f hf
  have hper (i : ι) : i ∈ Function.periodicPts f := by
    have hord := isOfFinOrder_of_finite perm
    refine ⟨orderOf perm, hord.orderOf_pos, ?_⟩
    change (perm ^ orderOf perm) i = i
    rw [pow_orderOf_eq_one]; rfl
  let orbRel : Setoid ι :=
    { r := fun a b ↦ ∃ n : ℕ, f^[n] a = b
      iseqv :=
        { refl := fun a ↦ ⟨0, rfl⟩
          symm := by
            rintro a b ⟨n, rfl⟩
            have hL : 0 < Function.minimalPeriod f a := Function.minimalPeriod_pos_of_mem_periodicPts (hper a)
            let m := Function.minimalPeriod f a - n % Function.minimalPeriod f a
            refine ⟨m, ?_⟩
            rw [← Function.iterate_add_apply]
            have hdvd : Function.minimalPeriod f a ∣ m + n := by
              have hmod := Nat.mod_lt n hL
              refine ⟨1 + n / Function.minimalPeriod f a, ?_⟩
              have hdiv := Nat.div_add_mod n (Function.minimalPeriod f a)
              dsimp only [m]
              rw [mul_add, mul_one]
              omega
            obtain ⟨q, hq⟩ := hdvd
            rw [hq, mul_comm, Function.iterate_mul]
            exact Function.IsPeriodicPt.iterate (Function.isPeriodicPt_minimalPeriod f a) q
          trans := by
            rintro a b c ⟨n, rfl⟩ ⟨m, rfl⟩
            exact ⟨m + n, Function.iterate_add_apply f m n a⟩ } }
  let orbRep (i : ι) : ι := Quotient.out (Quotient.mk orbRel i)
  have horb_same (i : ι) : orbRep (f i) = orbRep i := by
    dsimp only [orbRep]
    congr 1; exact (Quotient.sound (⟨1, rfl⟩ : orbRel.r i (f i))).symm
  have horb_reach (i : ι) : ∃ m < Function.minimalPeriod f (orbRep i), f^[m] (orbRep i) = i := by
    have hrel : orbRel.r (orbRep i) i := Quotient.exact (Quotient.out_eq (Quotient.mk orbRel i))
    obtain ⟨n, hn⟩ := hrel
    have hL : 0 < Function.minimalPeriod f (orbRep i) :=
      Function.minimalPeriod_pos_of_mem_periodicPts (hper (orbRep i))
    refine ⟨n % Function.minimalPeriod f (orbRep i), Nat.mod_lt n hL, ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, hn]
  have hE_ge (x₀ : ι) (L : ℕ) : ∀ d : ℕ, d ≤ (cycleDataHelper (p := p) f k α x₀ L d).1 := by
    intro d
    induction d with
    | zero => simp [cycleDataHelper]
    | succ d ih =>
      dsimp only [cycleDataHelper]
      have := hk (f^[L - (d + 1)] x₀)
      omega
  have hbase (x₀ : ι) :
      let L := Function.minimalPeriod f x₀
      let E₀ := (cycleDataHelper (p := p) f k α x₀ L L).1
      let c₀ := (cycleDataHelper (p := p) f k α x₀ L L).2
      ∃ s₀ : (valRingCp p)ˣ, c₀ * s₀ ^ (p ^ E₀) = s₀ := by
    intro L E₀ c₀
    have hL : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts (hper x₀)
    have hE_pos : 0 < E₀ := lt_of_lt_of_le hL (hE_ge x₀ L L)
    have hpow_gt : 1 < p ^ E₀ := one_lt_pow₀ hp.out.one_lt hE_pos.ne'
    have hexp_pos : 0 < p ^ E₀ - 1 := by omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (((c₀⁻¹ : (valRingCp p)ˣ) : valRingCp p) : ℂ_[p]) hexp_pos
    have hz_norm : ‖z‖ = 1 := by
      have h1 : ‖z‖ ^ (p ^ E₀ - 1) = 1 := by
        rw [← norm_pow, hz, isUnit_integer_iff_norm_eq_one.mp c₀⁻¹.isUnit]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hexp_pos.ne').mp h1
    let s₀ : (valRingCp p)ˣ := (isUnit_integer_iff_norm_eq_one.mpr hz_norm : IsUnit (⟨z, hz_norm.le⟩ : valRingCp p)).unit
    have hs₀_coe : ((s₀ : valRingCp p) : ℂ_[p]) = z := congrArg Subtype.val (IsUnit.unit_spec _)
    have hs₀_pow : s₀ ^ (p ^ E₀ - 1) = c₀⁻¹ := by
      apply Units.ext; apply Subtype.ext
      rw [Units.val_pow_eq_pow_val, Subring.coe_pow, hs₀_coe, hz]
    refine ⟨s₀, ?_⟩
    have h1 : s₀ ^ (p ^ E₀) = c₀⁻¹ * s₀ := by
      rw [← hs₀_pow, ← pow_succ, Nat.sub_add_cancel hpow_gt.le]
    rw [h1, ← mul_assoc, mul_inv_cancel, one_mul]
  choose s_base hs_base using hbase
  let idx (i : ι) : ℕ := (horb_reach i).choose
  have hidx_lt (i : ι) : idx i < Function.minimalPeriod f (orbRep i) := (horb_reach i).choose_spec.1
  have hidx_eq (i : ι) : f^[idx i] (orbRep i) = i := (horb_reach i).choose_spec.2
  let s : ι → (valRingCp p)ˣ := fun i ↦
    let x₀ := orbRep i
    let L := Function.minimalPeriod f x₀
    let dat := cycleDataHelper (p := p) f k α x₀ L (L - idx i)
    dat.2 * s_base x₀ ^ (p ^ dat.1)
  refine ⟨s, fun i ↦ ?_⟩
  set x₀ := orbRep i
  set L := Function.minimalPeriod f x₀
  have hL : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts (hper x₀)
  have hrep_fi : orbRep (f i) = x₀ := horb_same i
  have hm_lt : idx i < L := hidx_lt i
  have hidx_fi_lt : idx (f i) < L := by
    have h1 := hidx_lt (f i)
    rwa [hrep_fi] at h1
  have hstep_fi : f^[idx (f i)] x₀ = f^[idx i + 1] x₀ := by
    rw [Function.iterate_succ_apply', hidx_eq i, ← hrep_fi, hidx_eq (f i)]
  by_cases hlast : idx i + 1 < L
  · have hidx_fi : idx (f i) = idx i + 1 :=
      Function.iterate_injOn_Iio_minimalPeriod hidx_fi_lt hlast hstep_fi
    have hd_eq : L - idx i = (L - (idx i + 1)) + 1 := by omega
    have hs_fi : s (f i) = (cycleDataHelper (p := p) f k α x₀ L (L - (idx i + 1))).2 *
        s_base x₀ ^ (p ^ (cycleDataHelper (p := p) f k α x₀ L (L - (idx i + 1))).1) := by
      dsimp only [s]; simp only [hrep_fi, hidx_fi]; rfl
    have hs_i : s i = (cycleDataHelper (p := p) f k α x₀ L ((L - (idx i + 1)) + 1)).2 *
        s_base x₀ ^ (p ^ (cycleDataHelper (p := p) f k α x₀ L ((L - (idx i + 1)) + 1)).1) := by
      dsimp only [s]; rw [hd_eq]
    have hx_eq : f^[L - ((L - (idx i + 1)) + 1)] x₀ = i := by
      rw [show L - ((L - (idx i + 1)) + 1) = idx i by omega]; exact hidx_eq i
    rw [hs_fi, hs_i]
    dsimp only [cycleDataHelper]
    rw [hx_eq, mul_pow, ← pow_mul, ← pow_add, ← mul_assoc, mul_inv_cancel_left]
  · have hidx_last : idx i + 1 = L := by omega
    have hstep0 : f^[idx (f i)] x₀ = f^[0] x₀ := by
      rw [hstep_fi, hidx_last, Function.iterate_minimalPeriod]; rfl
    have hidx_fi : idx (f i) = 0 :=
      Function.iterate_injOn_Iio_minimalPeriod hidx_fi_lt hL hstep0
    have hs_fi : s (f i) = s_base x₀ := by
      dsimp only [s]; simp only [hrep_fi, hidx_fi, Nat.sub_zero]
      exact hs_base x₀
    have hd_eq : L - idx i = 0 + 1 := by omega
    have hs_i : s i = (cycleDataHelper (p := p) f k α x₀ L (0 + 1)).2 *
        s_base x₀ ^ (p ^ (cycleDataHelper (p := p) f k α x₀ L (0 + 1)).1) := by
      dsimp only [s]; rw [hd_eq]
    have hx_eq : f^[L - (0 + 1)] x₀ = i := by
      rw [show L - (0 + 1) = idx i by omega]; exact hidx_eq i
    rw [hs_fi, hs_i]
    dsimp only [cycleDataHelper]
    rw [hx_eq, one_pow, mul_one, zero_add, ← mul_assoc, mul_inv_cancel, one_mul]

/-- **Full-torus orbit dichotomy on `InfinitePlace E`:**
if a nonlinear multi-index `d` (`2 ≤ d.degree`) is supported on the same finite place `w ∣ p`
as `τ` and transforms with the same `cmFullTorus E p`-character as `τ`, then EITHER
`d = p ^ cmPredExp E p τ • Finsupp.single (cmPredMark E p τ) 1` (the unique predecessor monomial),
OR `cmRadius E p τ + 2 ≤ ∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ`! -/
theorem cmFullTorus_orbit_character_or_add_two_le_radius
    (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd2 : 2 ≤ d.degree)
    (hsupp : ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)))
    (hchar : ∀ η : cmFullTorus E p,
      (∏ σ ∈ d.support, cmFullTorusWeight hu σ η ^ d σ) = cmFullTorusWeight hu τ η) :
    d = p ^ cmPredExp E p τ • Finsupp.single (cmPredMark E p τ) 1 ∨
      cmRadius E p τ + 2 ≤ ∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ := by
  let W := cmFieldTorusWord E p hu
  let eT := cmFieldTorusEquiv E p hu
  let mEq := cmFieldTorus_markEquiv E p hu
  have hmEq_val (σ : InfinitePlace E) : (mEq.symm σ).1 = eT (Φ σ) := by
    have h1 : eT.symm (mEq.symm σ).1 = Φ σ := by
      have h3 : cmFieldWord_markEquiv E p ((cmFieldWord_markEquiv E p).symm σ) = σ :=
        (cmFieldWord_markEquiv E p).apply_symm_apply σ
      have h4 : eT.symm (mEq.symm σ).1 = ((cmFieldWord_markEquiv E p).symm σ).1 := by
        dsimp only [mEq, cmFieldTorus_markEquiv, Equiv.symm_trans_apply,
          NativeCMWord.markEquivOfEquiv, eT]
        exact (cmFieldTorusEquiv E p hu).symm_apply_apply _
      rw [h4]
      exact ((cmFieldWord_markEquiv E p).symm σ).2.trans (congrArg Φ h3)
    exact (eT.apply_symm_apply _).symm.trans (congrArg eT h1)
  have hpred_eq : mEq.symm (cmPredMark E p τ) = W.toNativeCMWord.predMark (mEq.symm τ) := by
    apply mEq.injective
    rw [Equiv.apply_symm_apply, cmFieldTorus_predMark_eq E p hu τ]
    rfl
  have hexp_eq : cmPredExp E p τ = W.toNativeCMWord.predExp (mEq.symm τ) :=
    (cmFieldTorus_predExp_eq E p hu τ).symm
  have hstep := nativeCMWord_pred_step W.toNativeCMWord (mEq.symm τ)
  set k := W.toNativeCMWord.predExp (mEq.symm τ)
  have hk1 : 1 ≤ k := by rw [show k = W.toNativeCMWord.predExp _ from rfl, NativeCMWord.predExp]; omega
  -- Helper 1: from cyclic group generator of order `p^L - 1`, extract divisibility `(p^L - 1) ∣ ∑ e a * p^a - p^x₀`.
  have hdvd_of_cyclic {K : Type} [Field K] [Fintype K] {L : ℕ}
      (hcard : Fintype.card K = p ^ L) (χ : Kˣ →* ℂ_[p]ˣ) (hχ_inj : Function.Injective χ)
      (e : ℕ → ℕ) (x₀ : ℕ)
      (hpow_eq : ∀ u : Kˣ, χ u ^ (∑ a ∈ range L, e a * p ^ a) = χ u ^ (p ^ x₀)) :
      ((p : ℤ) ^ L - 1) ∣ (∑ a ∈ range L, (e a : ℤ) * (p : ℤ) ^ a) - (p : ℤ) ^ x₀ := by
    obtain ⟨u, hu_ord⟩ : ∃ u : Kˣ, orderOf u = Fintype.card Kˣ :=
      IsCyclic.exists_ofOrder_eq_natCard.imp fun u hu ↦ by rwa [Nat.card_eq_fintype_card] at hu
    have hu_eq : u ^ (∑ a ∈ range L, e a * p ^ a) = u ^ (p ^ x₀) := by
      apply hχ_inj
      rw [map_pow, map_pow]
      exact hpow_eq u
    have hcard_u : orderOf u = p ^ L - 1 := by rw [hu_ord, Fintype.card_units, hcard]
    have h1_le : 1 ≤ p ^ L := Nat.one_le_pow L p hp.out.pos
    have hcast_ord : ((orderOf u : ℕ) : ℤ) = (p : ℤ) ^ L - 1 := by
      rw [hcard_u, Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_one]
    have hdiv_z : ((orderOf u : ℕ) : ℤ) ∣
        ((∑ a ∈ range L, e a * p ^ a : ℕ) : ℤ) - ((p ^ x₀ : ℕ) : ℤ) := by
      have hzpow : u ^ (((∑ a ∈ range L, e a * p ^ a : ℕ) : ℤ) - ((p ^ x₀ : ℕ) : ℤ)) = 1 := by
        rw [zpow_sub, zpow_natCast, zpow_natCast, hu_eq, mul_inv_cancel]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hzpow
    rw [hcast_ord] at hdiv_z
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hdiv_z
  -- Helper 2: orbit-component weighted sum bijection for any injective `emb : Fin L → TorusPos W.m W.h`.
  have horbit_core {L : ℕ} (hL : 0 < L) (emb : Fin L → TorusPos W.m W.h)
      (hemb_inj : Function.Injective emb)
      (hemb_g : ∀ (x : Fin L) (m : ℕ), W.toNativeCMWord.g^[m] (emb x) = emb ⟨(x.1 + m) % L, Nat.mod_lt _ hL⟩)
      (b : ℕ → ℚ) (hb01 : ∀ a < L, b a = 0 ∨ b a = 1)
      (hb_mark : ∀ x : Fin L, W.toNativeCMWord.mark (emb x) ↔ b x.1 = 1)
      (hb_rad : ∀ (x : Fin L) (hx : W.toNativeCMWord.mark (emb x)),
        ((CarryWeight.radius p L b x.1 : ℚ) : ℝ) = cmRadius E p (mEq ⟨emb x, hx⟩))
      (x₀ : Fin L) (hτ_emb : (mEq.symm τ).1 = emb x₀)
      (hσ_emb : ∀ σ ∈ d.support, ∃ x : Fin L, (mEq.symm σ).1 = emb x)
      (hdvd_e : ∀ (e : ℕ → ℕ),
        (∀ a : ℕ, e a = if ha : a < L then
          if hmk : W.toNativeCMWord.mark (emb ⟨a, ha⟩) then d (mEq ⟨emb ⟨a, ha⟩, hmk⟩) else 0 else 0) →
        ((p : ℤ) ^ L - 1) ∣ (∑ a ∈ range L, (e a : ℤ) * (p : ℤ) ^ a) - (p : ℤ) ^ x₀.1) :
      d = p ^ cmPredExp E p τ • Finsupp.single (cmPredMark E p τ) 1 ∨
        cmRadius E p τ + 2 ≤ ∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ := by
    let e : ℕ → ℕ := fun a ↦
      if ha : a < L then
        if hmk : W.toNativeCMWord.mark (emb ⟨a, ha⟩) then d (mEq ⟨emb ⟨a, ha⟩, hmk⟩) else 0
      else 0
    have hsum_biject {M : Type} [AddCommMonoid M] (F : ℕ → M) (G : InfinitePlace E → M)
        (hFG : ∀ (x : Fin L) (hx : W.toNativeCMWord.mark (emb x)), G (mEq ⟨emb x, hx⟩) = F x.1) :
        ∑ a ∈ range L, e a • F a = ∑ σ ∈ d.support, d σ • G σ := by
      have h1 : ∑ a ∈ range L, e a • F a = ∑ a ∈ (range L).filter (fun a ↦ e a ≠ 0), e a • F a := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases h0 : e a = 0 <;> simp [h0]
      rw [h1]
      refine Finset.sum_bij
        (fun a ha ↦
          have haL : a < L := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
          have hne : e a ≠ 0 := (Finset.mem_filter.1 ha).2
          have hmk : W.toNativeCMWord.mark (emb ⟨a, haL⟩) := by
            by_contra hn; exact hne (by simp [e, haL, hn])
          mEq ⟨emb ⟨a, haL⟩, hmk⟩)
        (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun σ hσ ↦ ?_) (fun a ha ↦ ?_)
      · have haL : a < L := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
        have hne : e a ≠ 0 := (Finset.mem_filter.1 ha).2
        have hmk : W.toNativeCMWord.mark (emb ⟨a, haL⟩) := by
          by_contra hn; exact hne (by simp [e, haL, hn])
        rw [Finsupp.mem_support_iff]
        simpa [e, haL, hmk] using hne
      · have ha1L : a₁ < L := Finset.mem_range.1 (Finset.mem_filter.1 ha₁).1
        have ha2L : a₂ < L := Finset.mem_range.1 (Finset.mem_filter.1 ha₂).1
        have hmk1 : W.toNativeCMWord.mark (emb ⟨a₁, ha1L⟩) := by
          by_contra hn; exact (Finset.mem_filter.1 ha₁).2 (by simp [e, ha1L, hn])
        have hmk2 : W.toNativeCMWord.mark (emb ⟨a₂, ha2L⟩) := by
          by_contra hn; exact (Finset.mem_filter.1 ha₂).2 (by simp [e, ha2L, hn])
        have hsub := congrArg Subtype.val (mEq.injective heq)
        exact congrArg Fin.val (hemb_inj hsub)
      · obtain ⟨x, hx⟩ := hσ_emb σ hσ
        have hmk : W.toNativeCMWord.mark (emb x) := hx ▸ (mEq.symm σ).2
        have hσ_eq : mEq ⟨emb x, hmk⟩ = σ := by
          apply mEq.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext hx.symm
        refine ⟨x.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 x.2, ?_⟩, ?_⟩
        · simpa [e, x.2, hmk, hσ_eq] using Finsupp.mem_support_iff.1 hσ
        · exact hσ_eq
      · have haL : a < L := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
        have hne : e a ≠ 0 := (Finset.mem_filter.1 ha).2
        have hmk : W.toNativeCMWord.mark (emb ⟨a, haL⟩) := by
          by_contra hn; exact hne (by simp [e, haL, hn])
        rw [hFG ⟨a, haL⟩ hmk]
        simp [e, haL, hmk]
    have hdeg_e : ∑ a ∈ range L, e a = d.degree := by
      have h := hsum_biject (M := ℕ) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ rfl)
      rw [Finsupp.degree_apply]
      simpa only [smul_eq_mul, mul_one] using h
    have hbx₀ : b x₀.1 = 1 := (hb_mark x₀).1 (hτ_emb ▸ (mEq.symm τ).2)
    have hkh : k ≤ L := by
      have hper : W.toNativeCMWord.g^[L] (mEq.symm τ).1 = (mEq.symm τ).1 := by
        rw [hτ_emb, hemb_g]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt x₀.2])
      by_contra hgt; push Not at hgt
      have hper_pred : W.toNativeCMWord.g^[k - L] (W.toNativeCMWord.predMark (mEq.symm τ)).1 = (mEq.symm τ).1 := by
        apply W.toNativeCMWord.g.injective.iterate L
        rw [← Function.iterate_add_apply, show L + (k - L) = k by omega, hstep.1, hper]
      exact hstep.2 (k - L) (by omega) (by omega) (hper_pred.symm ▸ (mEq.symm τ).2)
    have hpred_emb : ∃ j' : Fin L, (W.toNativeCMWord.predMark (mEq.symm τ)).1 = emb j' := by
      let m := L - k % L
      have hm_add : (x₀.1 + m + k) % L = x₀.1 := by
        have h1 : (m + k) % L = 0 := by
          have hlt := Nat.mod_lt k hL
          have hdiv := Nat.div_add_mod k L
          have hmul : m + k = L * (1 + k / L) := by dsimp only [m]; rw [mul_add, mul_one]; omega
          rw [hmul, Nat.mul_mod_right]
        rw [add_assoc, Nat.add_mod, h1, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt x₀.2]
      refine ⟨⟨(x₀.1 + m) % L, Nat.mod_lt _ hL⟩, ?_⟩
      apply W.toNativeCMWord.g.injective.iterate k
      rw [hstep.1, hτ_emb, hemb_g]
      congr 1; exact Fin.ext (by simp [Nat.mod_add_mod, hm_add])
    obtain ⟨j', hj'_emb⟩ := hpred_emb
    have hbj' : b j'.1 = 1 := (hb_mark j').1 (hj'_emb ▸ (W.toNativeCMWord.predMark (mEq.symm τ)).2)
    have hend : (j'.1 + k) % L = x₀.1 := by
      have h1 := hstep.1
      rw [hj'_emb, hemb_g, hτ_emb] at h1
      exact congrArg Fin.val (hemb_inj h1)
    have hgap (s : ℕ) (hs1 : 1 ≤ s) (hsk : s < k) : b ((j'.1 + s) % L) = 0 := by
      have hnot := hstep.2 s hs1 hsk
      rw [hj'_emb, hemb_g] at hnot
      have hne1 : b ((j'.1 + s) % L) ≠ 1 := fun h1 ↦ hnot ((hb_mark ⟨(j'.1 + s) % L, Nat.mod_lt _ hL⟩).2 h1)
      exact (hb01 _ (Nat.mod_lt _ hL)).resolve_right hne1
    have he_supp (a : ℕ) (ha : a < L) (hb0 : b a = 0) : e a = 0 := by
      dsimp only [e]; rw [dite_eq_left ha]
      have hnot : ¬ W.toNativeCMWord.mark (emb ⟨a, ha⟩) := fun hm ↦ by
        have h1 := (hb_mark ⟨a, ha⟩).1 hm; linarith
      rw [dite_eq_right hnot]
    rcases eq_predMonomial_or_add_two_le_weight_radius hp.out.two_le hL b hb01
        x₀.2 j'.2 hk1 hkh hbx₀ hbj' hgap hend e he_supp (hdeg_e.symm ▸ hd2) (hdvd_e e fun _ ↦ rfl) with
        hpred | hge2
    · left
      ext σ
      rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hσ_supp : σ ∈ d.support
      · obtain ⟨x, hx⟩ := hσ_emb σ hσ_supp
        have hmk : W.toNativeCMWord.mark (emb x) := hx ▸ (mEq.symm σ).2
        have hσ_eq : mEq ⟨emb x, hmk⟩ = σ := by
          apply mEq.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext hx.symm
        have he_x : e x.1 = d σ := by simp [e, x.2, hmk, hσ_eq]
        have he_val := hpred x.1 x.2
        rw [he_x] at he_val
        have hiff : cmPredMark E p τ = σ ↔ x.1 = j'.1 := by
          constructor
          · rintro rfl
            have h1 : (mEq.symm (cmPredMark E p τ)).1 = emb j' := hpred_eq ▸ hj'_emb
            rw [hx] at h1; exact congrArg Fin.val (hemb_inj h1)
          · intro hxj
            have hxeq : x = j' := Fin.ext hxj
            apply mEq.symm.injective; apply Subtype.ext
            rw [hpred_eq, hj'_emb, hx, hxeq]
        by_cases hpm : cmPredMark E p τ = σ
        · rw [ite_eq_left hpm, mul_one, hexp_eq, he_val, ite_eq_left (hiff.1 hpm)]
        · rw [ite_eq_right hpm, mul_zero, he_val, ite_eq_right (mt hiff.2 hpm)]
      · have hd0 : d σ = 0 := Finsupp.notMem_support_iff.1 hσ_supp
        rw [hd0]
        by_cases hpm : cmPredMark E p τ = σ
        · exfalso
          have hej' : e j'.1 = p ^ k := by simpa using hpred j'.1 j'.2
          have hmk' : W.toNativeCMWord.mark (emb j') := hj'_emb ▸ (W.toNativeCMWord.predMark (mEq.symm τ)).2
          have hpm_eq : mEq ⟨emb j', hmk'⟩ = σ := by
            rw [← hpm]; apply mEq.symm.injective; rw [Equiv.symm_apply_apply]
            exact Subtype.ext (by rw [hpred_eq, hj'_emb])
          have hej'_d : e j'.1 = d σ := by simp [e, j'.2, hmk', hpm_eq]
          rw [hej'_d, hd0] at hej'
          exact pow_ne_zero k hp.out.ne_zero hej'.symm
        · rw [ite_eq_right hpm, mul_zero]
    · right
      have hge2R := (Rat.cast_le (K := ℝ)).mpr hge2
      push_cast at hge2R
      have hτ_rad : ((CarryWeight.radius p L b x₀.1 : ℚ) : ℝ) = cmRadius E p τ := by
        have hmk : W.toNativeCMWord.mark (emb x₀) := hτ_emb ▸ (mEq.symm τ).2
        have hτ_eq : mEq ⟨emb x₀, hmk⟩ = τ := by
          apply mEq.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext hτ_emb.symm
        simpa [hτ_eq] using hb_rad x₀ hmk
      have hsum_rad : ∑ a ∈ range L, (e a : ℝ) * ((CarryWeight.radius p L b a : ℚ) : ℝ) =
          ∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ := by
        have h := hsum_biject (M := ℝ) (fun a ↦ ((CarryWeight.radius p L b a : ℚ) : ℝ))
          (fun σ ↦ cmRadius E p σ) (fun x hx ↦ (hb_rad x hx).symm)
        simpa [nsmul_eq_mul] using h
      rwa [hτ_rad, hsum_rad] at hge2R
  -- Dispatch on the orbit component of `(mEq.symm τ).1`.
  rcases hτ_pos : (mEq.symm τ).1 with ⟨i, x₀⟩ | ⟨j, x₀, o₀⟩
  · let L := 2 * W.m i
    have hL : 0 < L := by have := W.hm i; omega
    have hcard_i : Fintype.card (CMResFieldInert E p i) = p ^ L :=
      @card_resField_inert E _ _ p _ _ hu i (instFintypeCMResFieldInert i)
    let emb : Fin L → TorusPos W.m W.h := fun x ↦ Sum.inl ⟨i, x⟩
    have hσ_emb (σ : InfinitePlace E) (hσ : σ ∈ d.support) : ∃ x : Fin L, (mEq.symm σ).1 = emb x := by
      have hpl := (placeOfEmb_eq_iff_same_orbit (hu := hu) σ τ).1 (hsupp σ hσ)
      rw [← hmEq_val σ, ← hmEq_val τ, hτ_pos] at hpl
      rcases hm : (mEq.symm σ).1 with ⟨i', x⟩ | ⟨j', x', o'⟩
      · rw [hm] at hpl; dsimp only at hpl; subst hpl; exact ⟨x, rfl⟩
      · rw [hm] at hpl; exact False.elim hpl
    refine horbit_core hL emb
      (fun x₁ x₂ h ↦ by injection h with hsig; exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2)
      (fun x m ↦ by rw [torusWord_g_iterate])
      (W.b i) (fun a _ ↦ by rw [W.hbZ]; rcases W.hb i a with h | h <;> simp [h])
      (fun x ↦ by
        change W.bZ i x.1 = 1 ↔ W.b i x.1 = 1
        rw [W.hbZ]; exact_mod_cast Iff.rfl)
      (fun x hx ↦ by
        have h1 := TorusCMWord.markRadius_eq_radius W (p := p) ⟨Sum.inl ⟨i, x⟩, hx⟩
        have h2 := cmFieldTorus_radius_eq E p hu (mEq ⟨Sum.inl ⟨i, x⟩, hx⟩)
        rw [Equiv.symm_apply_apply] at h2
        exact h1.trans h2)
      x₀ hτ_pos hσ_emb (fun e he ↦ ?_)
    refine hdvd_of_cyclic hcard_i (teichmullerInert E p hu i) (teichmullerInert_injective E p hu i) e x₀.1 (fun u ↦ ?_)
    let η : cmFullTorus E p := (fun i' ↦ if h : i' = i then h ▸ u else 1, fun _ ↦ (1, 1))
    have hwt (σ : InfinitePlace E) (x : Fin L) (hx : (mEq.symm σ).1 = emb x) :
        cmFullTorusWeight hu σ η = teichmullerInert E p hu i u ^ p ^ x.1 := by
      change embFullTorusWeight hu (Φ σ) η = _
      dsimp only [embFullTorusWeight, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← hmEq_val σ, hx]
      simp [emb, η]
    have hch := hchar η
    rw [hwt τ x₀ hτ_pos] at hch
    rw [← hch]
    have hsum_pow : ∑ a ∈ range L, e a * p ^ a =
        ∑ σ ∈ d.support, d σ * p ^ (match (mEq.symm σ).1 with | Sum.inl ⟨_, x⟩ => x.1 | _ => 0) := by
      have h1 : ∑ a ∈ range L, e a * p ^ a = ∑ a ∈ (range L).filter (fun a ↦ e a ≠ 0), e a * p ^ a := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases h0 : e a = 0 <;> simp [h0]
      rw [h1]
      refine Finset.sum_bij
        (fun a ha ↦
          have haL : a < L := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
          have hmk : W.toNativeCMWord.mark (emb ⟨a, haL⟩) := by
            by_contra hn; exact (Finset.mem_filter.1 ha).2 (by rw [he]; simp [haL, hn])
          mEq ⟨emb ⟨a, haL⟩, hmk⟩)
        (fun a ha ↦ by
          have haL : a < L := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
          have hmk : W.toNativeCMWord.mark (emb ⟨a, haL⟩) := by
            by_contra hn; exact (Finset.mem_filter.1 ha).2 (by rw [he]; simp [haL, hn])
          rw [Finsupp.mem_support_iff]; have := (Finset.mem_filter.1 ha).2; rwa [he, dite_eq_left haL, dite_eq_left hmk] at this)
        (fun a₁ ha₁ a₂ ha₂ heq ↦ by
          have ha1L : a₁ < L := Finset.mem_range.1 (Finset.mem_filter.1 ha₁).1
          have ha2L : a₂ < L := Finset.mem_range.1 (Finset.mem_filter.1 ha₂).1
          have hsub := congrArg Subtype.val (mEq.injective heq)
          injection hsub with hsig; exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2))
        (fun σ hσ ↦ by
          obtain ⟨x, hx⟩ := hσ_emb σ hσ
          have hmk : W.toNativeCMWord.mark (emb x) := hx ▸ (mEq.symm σ).2
          have hσ_eq : mEq ⟨emb x, hmk⟩ = σ := by
            apply mEq.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext hx.symm
          exact ⟨x.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 x.2, by
            rw [he, dite_eq_left x.2, dite_eq_left hmk, hσ_eq]; exact Finsupp.mem_support_iff.1 hσ⟩, hσ_eq⟩)
        (fun a ha ↦ by
          have haL : a < L := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
          have hmk : W.toNativeCMWord.mark (emb ⟨a, haL⟩) := by
            by_contra hn; exact (Finset.mem_filter.1 ha).2 (by rw [he]; simp [haL, hn])
          have hea : e a = d (mEq ⟨emb ⟨a, haL⟩, hmk⟩) := by rw [he, dite_eq_left haL, dite_eq_left hmk]
          congr 1
          rw [Equiv.symm_apply_apply])
    rw [hsum_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun σ hσ ↦ ?_
    obtain ⟨x, hx⟩ := hσ_emb σ hσ
    rw [hwt σ x hx, hx, ← pow_mul, mul_comm]
  · -- Split component `(j, o₀)` of length `L = W.h j`.
    let L := W.h j
    have hL : 0 < L := W.hh j
    have hcard_j : Fintype.card (CMResFieldSplit E p j) = p ^ L :=
      @card_resField_split E _ _ p _ _ hu j (instFintypeCMResFieldSplit j)
    let emb : Fin L → TorusPos W.m W.h := fun x ↦ Sum.inr ⟨j, (x, o₀)⟩
    have hσ_emb (σ : InfinitePlace E) (hσ : σ ∈ d.support) : ∃ x : Fin L, (mEq.symm σ).1 = emb x := by
      have hpl := (placeOfEmb_eq_iff_same_orbit (hu := hu) σ τ).1 (hsupp σ hσ)
      rw [← hmEq_val σ, ← hmEq_val τ, hτ_pos] at hpl
      rcases hm : (mEq.symm σ).1 with ⟨i', x'⟩ | ⟨j', x, o'⟩
      · rw [hm] at hpl; exact False.elim hpl
      · rw [hm] at hpl; dsimp only at hpl; obtain ⟨rfl, rfl⟩ := hpl; exact ⟨x, rfl⟩
    let b_o : ℕ → ℚ := fun a ↦ if o₀ = false then W.b' j a else 1 - W.b' j a
    have hb01 (a : ℕ) (_ : a < L) : b_o a = 0 ∨ b_o a = 1 := by
      dsimp only [b_o]
      have h1 : W.b' j a = 0 ∨ W.b' j a = 1 := by rw [W.hbZ']; rcases W.hb' j a with h | h <;> simp [h]
      cases o₀ <;> rcases h1 with h | h <;> simp [h]
    have hb_mark (x : Fin L) : W.toNativeCMWord.mark (emb x) ↔ b_o x.1 = 1 := by
      change (W.bZ' j x.1 = 1 ↔ o₀ = false) ↔ b_o x.1 = 1
      dsimp only [b_o]; rw [W.hbZ']
      cases o₀ <;> rcases W.hb' j x.1 with h | h <;> simp [h]
    have hb_rad (x : Fin L) (hx : W.toNativeCMWord.mark (emb x)) :
        ((CarryWeight.radius p L b_o x.1 : ℚ) : ℝ) = cmRadius E p (mEq ⟨emb x, hx⟩) := by
      have h1 := TorusCMWord.markRadius_eq_radius W (p := p) ⟨Sum.inr ⟨j, (x, o₀)⟩, hx⟩
      have h1' := cmFieldTorus_radius_eq E p hu (mEq ⟨Sum.inr ⟨j, (x, o₀)⟩, hx⟩)
      rw [Equiv.symm_apply_apply] at h1'
      have h1'' := h1.trans h1'
      have h2 : (W.bZ' j x.1 = 1 ↔ o₀ = false) := hx
      cases o₀
      · have htrue : W.bZ' j x.1 = 1 := h2.2 rfl
        have hb_eq : b_o = W.b' j := by funext a; simp [b_o]
        rw [hb_eq]
        simp only [markRadius, New.Raynaud.markData, TorusCMWord.markEquiv, Equiv.coe_fn_mk,
          ite_eq_left htrue] at h1''
        exact h1''
      · have hfalse : ¬ W.bZ' j x.1 = 1 := fun h ↦ absurd (h2.1 h) (by decide)
        have hb_eq : b_o = fun a ↦ 1 - W.b' j a := by funext a; simp [b_o]
        rw [hb_eq]
        simp only [markRadius, New.Raynaud.markData, TorusCMWord.markEquiv, Equiv.coe_fn_mk,
          ite_eq_right hfalse] at h1''
        exact h1''
    refine horbit_core hL emb
      (fun x₁ x₂ h ↦ by
        injection h with hsig
        exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2)).1)
      (fun x m ↦ by rw [torusWord_g_iterate])
      b_o hb01 hb_mark hb_rad x₀ hτ_pos hσ_emb (fun e he ↦ ?_)
    refine hdvd_of_cyclic hcard_j (teichmullerSplit E p hu j) (teichmullerSplit_injective E p hu j) e x₀.1 (fun u ↦ ?_)
    let η : cmFullTorus E p :=
      (fun _ ↦ 1, fun j' ↦ if h : j' = j then (if o₀ = false then (h ▸ u, 1) else (1, h ▸ u)) else (1, 1))
    have hwt (σ : InfinitePlace E) (x : Fin L) (hx : (mEq.symm σ).1 = emb x) :
        cmFullTorusWeight hu σ η = teichmullerSplit E p hu j u ^ p ^ x.1 := by
      change embFullTorusWeight hu (Φ σ) η = _
      dsimp only [embFullTorusWeight, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← hmEq_val σ, hx]
      cases o₀ <;> simp [emb, η]
    have hch := hchar η
    rw [hwt τ x₀ hτ_pos] at hch
    rw [← hch]
    have hsum_pow : ∑ a ∈ range L, e a * p ^ a =
        ∑ σ ∈ d.support, d σ * p ^ (match (mEq.symm σ).1 with | Sum.inr ⟨_, (x, _)⟩ => x.1 | _ => 0) := by
      have h1 : ∑ a ∈ range L, e a * p ^ a = ∑ a ∈ (range L).filter (fun a ↦ e a ≠ 0), e a * p ^ a := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases h0 : e a = 0 <;> simp [h0]
      rw [h1]
      refine Finset.sum_bij
        (fun a ha ↦
          have haL : a < L := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
          have hmk : W.toNativeCMWord.mark (emb ⟨a, haL⟩) := by
            by_contra hn; exact (Finset.mem_filter.1 ha).2 (by rw [he]; simp [haL, hn])
          mEq ⟨emb ⟨a, haL⟩, hmk⟩)
        (fun a ha ↦ by
          have haL : a < L := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
          have hmk : W.toNativeCMWord.mark (emb ⟨a, haL⟩) := by
            by_contra hn; exact (Finset.mem_filter.1 ha).2 (by rw [he]; simp [haL, hn])
          rw [Finsupp.mem_support_iff]; have := (Finset.mem_filter.1 ha).2; rwa [he, dite_eq_left haL, dite_eq_left hmk] at this)
        (fun a₁ ha₁ a₂ ha₂ heq ↦ by
          have ha1L : a₁ < L := Finset.mem_range.1 (Finset.mem_filter.1 ha₁).1
          have ha2L : a₂ < L := Finset.mem_range.1 (Finset.mem_filter.1 ha₂).1
          have hsub := congrArg Subtype.val (mEq.injective heq)
          injection hsub with hsig
          exact congrArg Fin.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2)).1)
        (fun σ hσ ↦ by
          obtain ⟨x, hx⟩ := hσ_emb σ hσ
          have hmk : W.toNativeCMWord.mark (emb x) := hx ▸ (mEq.symm σ).2
          have hσ_eq : mEq ⟨emb x, hmk⟩ = σ := by
            apply mEq.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext hx.symm
          exact ⟨x.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 x.2, by
            rw [he, dite_eq_left x.2, dite_eq_left hmk, hσ_eq]; exact Finsupp.mem_support_iff.1 hσ⟩, hσ_eq⟩)
        (fun a ha ↦ by
          have haL : a < L := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
          have hmk : W.toNativeCMWord.mark (emb ⟨a, haL⟩) := by
            by_contra hn; exact (Finset.mem_filter.1 ha).2 (by rw [he]; simp [haL, hn])
          have hea : e a = d (mEq ⟨emb ⟨a, haL⟩, hmk⟩) := by rw [he, dite_eq_left haL, dite_eq_left hmk]
          congr 1
          rw [Equiv.symm_apply_apply])
    rw [hsum_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun σ hσ ↦ ?_
    obtain ⟨x, hx⟩ := hσ_emb σ hσ
    rw [hwt σ x hx, hx, ← pow_mul, mul_comm]

/-- Helper: a product `∏ i, G i ^ e i` of series with `constantCoeff = 0` vanishes at every
multi-index `d` with `d.degree < e.degree`. -/
private lemma coeff_finsupp_prod_pow_eq_zero_of_lt {σ R : Type} [CommRing R]
    (G : σ → MvPowerSeries σ R) (hG₀ : ∀ i, constantCoeff (G i) = 0)
    (e : σ →₀ ℕ) : ∀ d : σ →₀ ℕ, d.degree < e.degree → coeff d (e.prod fun i k ↦ G i ^ k) = 0 := by
  have hmul : ∀ (f g : MvPowerSeries σ R) (m n : ℕ),
      (∀ d, d.degree < m → coeff d f = 0) →
      (∀ d, d.degree < n → coeff d g = 0) →
      ∀ d, d.degree < m + n → coeff d (f * g) = 0 := by
    intro f g m n hf hg d hd
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hdeg : p.1.degree + p.2.degree = d.degree := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
    by_cases h1 : p.1.degree < m
    · rw [hf p.1 h1, zero_mul]
    · rw [hg p.2 (by omega), mul_zero]
  have hpow (i : σ) : ∀ (k : ℕ) (d : σ →₀ ℕ), d.degree < k → coeff d (G i ^ k) = 0 := by
    intro k
    induction k with
    | zero => intro _ hd; omega
    | succ k ih =>
      intro d hd
      rw [pow_succ']
      exact hmul (G i) (G i ^ k) 1 k
        (fun d' hd' ↦ by
          have hd0 : d' = 0 := by
            ext x; by_contra hx
            have h1 : 1 ≤ d' x := Nat.pos_of_ne_zero hx
            have h2 : d' x ≤ d'.degree := by
              rw [Finsupp.degree_apply]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hx)
            omega
          rw [hd0, coeff_zero_eq_constantCoeff_apply, hG₀ i])
        ih d (by omega)
  induction e using Finsupp.induction with
  | zero => intro _ hd; simp at hd
  | single_add i k e hi hk ih =>
    intro d hd
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun x n ↦ G x ^ n) (pow_zero _)]
    rw [map_add, Finsupp.degree_single] at hd
    exact hmul _ _ k e.degree (hpow i k) ih d hd

/-- Helper: substituting a strict series map `G` (`coeff d (G i) = coeff d (X i)` for `deg d ≤ 1`)
preserves all coefficients of degree `≤ 1`! -/
private lemma coeff_subst_eq_of_strict {σ R : Type} [Fintype σ] [CommRing R]
    (F : MvPowerSeries σ R) (G : σ → MvPowerSeries σ R)
    (hG₁ : ∀ i (d : σ →₀ ℕ), d.degree ≤ 1 →
      coeff d (G i) = coeff d (MvPowerSeries.X i : MvPowerSeries σ R))
    (d : σ →₀ ℕ) (hd : d.degree ≤ 1) :
    coeff d (F.subst G) = coeff d F := by
  have hG₀ (i : σ) : constantCoeff (G i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hG₁ i 0 (by simp), coeff_zero_X]
  rw [MvPowerSeries.coeff_subst (hasSubst_of_constantCoeff_zero hG₀)]
  rw [finsum_eq_single _ d]
  · by_cases hd0 : d = 0
    · subst hd0; simp
    · have hd_deg : d.degree = 1 := by
        have hpos : 0 < d.degree := by
          obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 hd0
          rw [Finsupp.degree_apply]
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j, hj, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hj)⟩
        omega
      obtain ⟨j, hj⟩ : ∃ j, d = Finsupp.single j 1 := by
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 hd0
        have hdj_pos : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hj)
        have hdj_le : d j ≤ 1 := by
          rw [← hd_deg, Finsupp.degree_apply]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
        have hdj : d j = 1 := by omega
        refine ⟨j, ?_⟩; ext x
        by_cases hxj : x = j
        · subst hxj; simp [hdj]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hxj).symm]
          by_contra hx0
          have hx_mem : x ∈ d.support := Finsupp.mem_support_iff.2 hx0
          have hsum_ge : d j + d x ≤ d.degree := by
            rw [Finsupp.degree_apply]
            have hsub : ({j, x} : Finset σ) ⊆ d.support := by
              intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> assumption
            calc d j + d x = ∑ y ∈ ({j, x} : Finset σ), d y := by rw [Finset.sum_pair (Ne.symm hxj)]
              _ ≤ ∑ y ∈ d.support, d y := Finset.sum_le_sum_of_subset hsub
          have hx_pos : 0 < d x := Nat.pos_of_ne_zero hx0
          omega
      subst hj
      rw [Finsupp.prod_single_index (h := fun s e ↦ G s ^ e) (pow_zero _), pow_one, hG₁ j _ hd, coeff_X,
        ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro e hed
    by_cases he2 : 2 ≤ e.degree
    · rw [coeff_finsupp_prod_pow_eq_zero_of_lt G hG₀ e d (by omega), smul_zero]
    · by_cases he0 : e = 0
      · subst he0
        have hd0 : d ≠ 0 := hed.symm
        simp [Finsupp.prod_zero_index, coeff_one, hd0]
      · have he1 : e.degree = 1 := by
          have hpos : 0 < e.degree := by
            obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 he0
            rw [Finsupp.degree_apply]
            exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j, hj, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hj)⟩
          omega
        obtain ⟨i, rfl⟩ : ∃ i, e = Finsupp.single i 1 := by
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 he0
          have hei_pos : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
          have hei_le : e i ≤ 1 := by
            rw [← he1, Finsupp.degree_apply]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
          refine ⟨i, ?_⟩; ext x
          by_cases hxi : x = i
          · subst hxi; simp [show e x = 1 by omega]
          · rw [Finsupp.single_eq_of_ne (Ne.symm hxi).symm]
            by_contra hx0
            have hsum_ge : e i + e x ≤ e.degree := by
              rw [Finsupp.degree_apply]
              have hsub : ({i, x} : Finset σ) ⊆ e.support := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl; exact hi; exact Finsupp.mem_support_iff.2 hx0
              calc e i + e x = ∑ y ∈ ({i, x} : Finset σ), e y := by rw [Finset.sum_pair (Ne.symm hxi)]
                _ ≤ ∑ y ∈ e.support, e y := Finset.sum_le_sum_of_subset hsub
            have hx_pos : 0 < e x := Nat.pos_of_ne_zero hx0
            omega
        rw [Finsupp.prod_single_index (h := fun s e ↦ G s ^ e) (pow_zero _), pow_one, hG₁ i d hd, coeff_X,
          ite_eq_right (Ne.symm hed), smul_zero]

omit [PadicPlace p] in
/-- Helper: strict two-sided formal inverse of an integral strict power-series map. -/
private lemma exists_strict_twoSided_inverse {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → MvPowerSeries σ (valRingCp p))
    (hF₁ : ∀ i (d : σ →₀ ℕ), d.degree ≤ 1 →
      coeff d (F i) = coeff d (MvPowerSeries.X i : MvPowerSeries σ (valRingCp p))) :
    ∃ G : σ → MvPowerSeries σ (valRingCp p),
      (∀ i, constantCoeff (G i) = 0) ∧
      (∀ i (d : σ →₀ ℕ), d.degree ≤ 1 →
        coeff d (G i) = coeff d (MvPowerSeries.X i : MvPowerSeries σ (valRingCp p))) ∧
      (∀ i, (F i).subst G = MvPowerSeries.X i) ∧
      (∀ i, (G i).subst F = MvPowerSeries.X i) := by
  have hF₀ (i : σ) : constantCoeff (F i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hF₁ i 0 (by simp), coeff_zero_X]
  obtain ⟨G, hG₀, hG₁, hFG⟩ := CMCartierParameters.strictRightInverse F hF₁
  obtain ⟨F', hF'₀, _, hGF'⟩ := CMCartierParameters.strictRightInverse G hG₁
  have hF'F : F' = F := by
    funext i
    have h := congrArg (fun f : MvPowerSeries σ (valRingCp p) ↦ f.subst F') (hFG i)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hG₀) (hasSubst_of_constantCoeff_zero hF'₀),
      show (fun j ↦ (G j).subst F') = MvPowerSeries.X from funext hGF',
      subst_X (hasSubst_of_constantCoeff_zero hF'₀)] at h
    exact h.symm.trans (congrFun MvPowerSeries.subst_self _)
  exact ⟨G, hG₀, hG₁, hFG, hF'F ▸ hGF'⟩

/-- **Place-decomposed, `cmFullTorus`-equivariant strict integral chart from raw integral `𝓞 E`-endomorphisms:**
given ANY strict formal group chart `(T, Z_T)` over `ℂ_[p]` on which `𝓞 E` acts by integral
power series `hend`, constructs a strict integral coordinate change `(Φ_dec, Ψ_dec)` such that
`T_dec = Φ_dec ∘ T` and `Z_dec = Z_T ∘ Ψ_dec` are place-decomposed and `cmFullTorus E p`-equivariant,
and `[p]^*(T_dec) = Mp(T_dec)` is integral, place-decomposed, `cmFullTorus`-equivariant, and
conjugate to any `[p]`-series `G_p` of `T` via `Φ_dec, Ψ_dec`. -/
theorem exists_place_fullTorus_equivariant_chart
    (T Z_T : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p])
    (hT₀ : ∀ τ, constantCoeff (T τ) = 0)
    (hT₁ : ∀ τ (d : InfinitePlace E →₀ ℕ), d.degree ≤ 1 →
      coeff d (T τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) ℂ_[p]))
    (hZ_T₀ : ∀ τ, constantCoeff (Z_T τ) = 0)
    (hTZ : ∀ τ, (T τ).subst Z_T = MvPowerSeries.X τ)
    (hZT : ∀ τ, (Z_T τ).subst T = MvPowerSeries.X τ)
    (hend : ∀ (a : 𝓞 E) (τ : InfinitePlace E),
      ∃ G : MvPowerSeries (InfinitePlace E) (valRingCp p),
        rescale (fun σ ↦ ιₚ (Φ σ (a : E))) (T τ) = (seriesToCp G).subst T) :
    ∃ (Φ_dec Ψ_dec Mp : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p)),
      (∀ τ, constantCoeff (Φ_dec τ) = 0) ∧
      (∀ τ, constantCoeff (Ψ_dec τ) = 0) ∧
      (∀ τ (d : InfinitePlace E →₀ ℕ), d.degree ≤ 1 →
        coeff d (Φ_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) (valRingCp p))) ∧
      (∀ τ (d : InfinitePlace E →₀ ℕ), d.degree ≤ 1 →
        coeff d (Ψ_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) (valRingCp p))) ∧
      (∀ τ, (Φ_dec τ).subst Ψ_dec = MvPowerSeries.X τ) ∧
      (∀ τ, (Ψ_dec τ).subst Φ_dec = MvPowerSeries.X τ) ∧
      let T_dec (τ : InfinitePlace E) := (seriesToCp (Φ_dec τ)).subst T
      let Z_dec (τ : InfinitePlace E) := (Z_T τ).subst (fun σ ↦ seriesToCp (Ψ_dec σ))
      (∀ τ, constantCoeff (T_dec τ) = 0) ∧
      (∀ τ, constantCoeff (Z_dec τ) = 0) ∧
      (∀ τ (d : InfinitePlace E →₀ ℕ), d.degree ≤ 1 →
        coeff d (T_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) ℂ_[p])) ∧
      (∀ τ, (T_dec τ).subst Z_dec = MvPowerSeries.X τ) ∧
      (∀ τ, (Z_dec τ).subst T_dec = MvPowerSeries.X τ) ∧
      (∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (T_dec τ) = (seriesToCp (Mp τ)).subst T_dec) ∧
      (∀ τ (d : InfinitePlace E →₀ ℕ), d.degree ≤ 1 →
        coeff d (Mp τ) = (p : valRingCp p) * coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) (valRingCp p))) ∧
      (∀ τ (d : InfinitePlace E →₀ ℕ), coeff d (Mp τ) ≠ 0 →
        ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))) ∧
      (∀ (η : cmFullTorus E p) (τ : InfinitePlace E),
        rescale (fun σ ↦ (fullTorusWeightVal hu σ η : valRingCp p)) (Mp τ) =
          (fullTorusWeightVal hu τ η : valRingCp p) • Mp τ) ∧
      (∀ (G_p : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p)),
        (∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (T τ) = (seriesToCp (G_p τ)).subst T) →
        ∀ τ, Mp τ = (Φ_dec τ).subst (fun σ ↦ (G_p σ).subst Ψ_dec)) := by
  have hT_sub : HasSubst T := hasSubst_of_constantCoeff_zero hT₀
  have hZT_sub : HasSubst Z_T := hasSubst_of_constantCoeff_zero hZ_T₀
  have hend_Z (a : 𝓞 E) (τ : InfinitePlace E) :
      (rescale (fun σ ↦ ιₚ (Φ σ (a : E))) (T τ)).subst Z_T ∈ seriesToCp.range := by
    obtain ⟨G, hG⟩ := hend a τ
    refine ⟨G, ?_⟩
    rw [hG, subst_comp_subst_apply hT_sub hZT_sub, show (fun σ ↦ (T σ).subst Z_T) = MvPowerSeries.X from funext hTZ,
      MvPowerSeries.subst_self, id_eq]
  -- Step 1: Place projection `T_pl τ := rescale (placeProj τ) (T τ)` via `exists_placeIdempotent_seq_tendsto`.
  let placeProj (τ σ : InfinitePlace E) : ℂ_[p] :=
    if placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) then 1 else 0
  let T_pl (τ : InfinitePlace E) : MvPowerSeries (InfinitePlace E) ℂ_[p] := rescale (placeProj τ) (T τ)
  have hTpl_mem (τ : InfinitePlace E) : (T_pl τ).subst Z_T ∈ seriesToCp.range := by
    obtain ⟨x, hx⟩ := exists_placeIdempotent_seq_tendsto (E := E) (p := p) (placeOfEmb (ιₚ.comp (Φ τ)))
    exact subst_rescale_mem_seriesToCp_of_tendsto (T τ) Z_T hZ_T₀
      (fun n σ ↦ ιₚ (Φ σ (x n : E))) (placeProj τ) (fun σ ↦ hx (Φ σ)) (fun n ↦ hend_Z (x n) τ)
  -- Step 2: Full-torus equivariant averaging `T_dec τ` of `T_pl τ`.
  have hTdec_term_mem (η : cmFullTorus E p) (τ : InfinitePlace E) :
      (rescale (fun σ ↦ (cmFullTorusWeight hu σ η : ℂ_[p])) (T_pl τ)).subst Z_T ∈ seriesToCp.range := by
    obtain ⟨x_pl, hx_pl⟩ := exists_placeIdempotent_seq_tendsto (E := E) (p := p) (placeOfEmb (ιₚ.comp (Φ τ)))
    obtain ⟨x_tor, hx_tor⟩ := exists_fullTorus_seq_tendsto (E := E) (p := p) hu η
    have hresc_eq : rescale (fun σ ↦ (cmFullTorusWeight hu σ η : ℂ_[p])) (T_pl τ) =
        rescale (fun σ ↦ (cmFullTorusWeight hu σ η : ℂ_[p]) * placeProj τ σ) (T τ) := by
      dsimp only [T_pl]; rw [rescale_rescale]; congr 2; funext σ; exact mul_comm _ _
    rw [hresc_eq]
    refine subst_rescale_mem_seriesToCp_of_tendsto (T τ) Z_T hZ_T₀
      (fun n σ ↦ ιₚ (Φ σ ((x_tor n * x_pl n : 𝓞 E) : E)))
      (fun σ ↦ (cmFullTorusWeight hu σ η : ℂ_[p]) * placeProj τ σ)
      (fun σ ↦ ?_) (fun n ↦ hend_Z (x_tor n * x_pl n) τ)
    have hmul : (fun n ↦ ιₚ (Φ σ ((x_tor n * x_pl n : 𝓞 E) : E))) =
        fun n ↦ ιₚ (Φ σ (x_tor n : E)) * ιₚ (Φ σ (x_pl n : E)) := by
      funext n; rw [show ((x_tor n * x_pl n : 𝓞 E) : E) = (x_tor n : E) * (x_pl n : E) by push_cast; rfl,
        map_mul, map_mul]
    rw [hmul]
    exact (hx_tor (Φ σ)).mul (hx_pl (Φ σ))
  choose A_term hA_term using hTdec_term_mem
  let Φ_dec (τ : InfinitePlace E) : MvPowerSeries (InfinitePlace E) (valRingCp p) :=
    fullTorusCardInv hu • ∑ η : cmFullTorus E p, ((fullTorusWeightVal hu τ η)⁻¹ : (valRingCp p)ˣ).val • A_term η τ
  let T_dec (τ : InfinitePlace E) : MvPowerSeries (InfinitePlace E) ℂ_[p] :=
    ((fullTorusCardInv hu : valRingCp p) : ℂ_[p]) •
      ∑ η : cmFullTorus E p, ((cmFullTorusWeight hu τ η)⁻¹ : ℂ_[p]) •
        rescale (fun σ ↦ (cmFullTorusWeight hu σ η : ℂ_[p])) (T_pl τ)
  have hTdec_eq_subst (τ : InfinitePlace E) : T_dec τ = (seriesToCp (Φ_dec τ)).subst T := by
    have hΦ_coe : seriesToCp (Φ_dec τ) = (T_dec τ).subst Z_T := by
      dsimp only [Φ_dec, T_dec]
      rw [seriesToCp_smul, map_sum, ← coe_substAlgHom hZT_sub, map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [seriesToCp_smul, map_smul, coe_substAlgHom hZT_sub, hA_term η τ]
      congr 1
      have hinv : (((fullTorusWeightVal hu τ η)⁻¹ : (valRingCp p)ˣ).val : ℂ_[p]) =
          ((cmFullTorusWeight hu τ η)⁻¹ : ℂ_[p]) := by
        apply mul_left_cancel₀ (Units.ne_zero (cmFullTorusWeight hu τ η))
        rw [← fullTorusWeightVal_coe (hu := hu) τ η, ← Subring.coe_mul, Units.mul_inv,
          Subring.coe_one, fullTorusWeightVal_coe, mul_inv_cancel₀ (Units.ne_zero _)]
      exact hinv
    rw [hΦ_coe, subst_comp_subst_apply hZT_sub hT_sub,
      show (fun σ ↦ (Z_T σ).subst T) = MvPowerSeries.X from funext hZT, MvPowerSeries.subst_self, id_eq]
  -- Check `T_dec` linear part, constant coeff, place support, and `cmFullTorus`-equivariance!
  have hTdec₀ (τ : InfinitePlace E) : constantCoeff (T_dec τ) = 0 := by
    dsimp only [T_dec, T_pl]
    rw [smul_eq_C_mul, map_mul, map_sum, Finset.sum_eq_zero, mul_zero]
    intro η _; rw [smul_eq_C_mul, map_mul, constantCoeff_rescale_mv, constantCoeff_rescale_mv, hT₀ τ, mul_zero]
  have hTdec₁ (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (T_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) ℂ_[p]) := by
    dsimp only [T_dec, T_pl]
    rw [coeff_smul, map_sum]
    by_cases hdx : d = Finsupp.single τ 1
    · subst hdx
      rw [coeff_X, ite_eq_left rfl]
      have hterm (η : cmFullTorus E p) :
          coeff (Finsupp.single τ 1) (((cmFullTorusWeight hu τ η)⁻¹ : ℂ_[p]) •
            rescale (fun σ ↦ (cmFullTorusWeight hu σ η : ℂ_[p])) (rescale (placeProj τ) (T τ))) = 1 := by
        rw [coeff_smul, coeff_rescale, coeff_rescale, hT₁ τ _ hd, coeff_X, ite_eq_left rfl,
          Finsupp.prod_single_index (h := fun s m ↦ (cmFullTorusWeight hu s η : ℂ_[p]) ^ m) (pow_zero _),
          Finsupp.prod_single_index (h := fun s m ↦ placeProj τ s ^ m) (pow_zero _),
          pow_one, pow_one, mul_one]
        simp [placeProj]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcard := congrArg (valRingCp p).subtype (fullTorusCardInv_mul_card (E := E) (p := p) (hu := hu))
      simpa using hcard
    · rw [coeff_X, ite_eq_right hdx]
      have hterm (η : cmFullTorus E p) :
          coeff d (((cmFullTorusWeight hu τ η)⁻¹ : ℂ_[p]) •
            rescale (fun σ ↦ (cmFullTorusWeight hu σ η : ℂ_[p])) (rescale (placeProj τ) (T τ))) = 0 := by
        rw [coeff_smul, coeff_rescale, coeff_rescale, hT₁ τ d hd, coeff_X, ite_eq_right hdx,
          mul_zero, mul_zero, mul_zero]
      rw [Finset.sum_eq_zero (fun η _ ↦ hterm η), mul_zero]
  have hΦdec₁ (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Φ_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) (valRingCp p)) := by
    apply Subtype.ext
    change coeff d (seriesToCp (Φ_dec τ)) = ((coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) (valRingCp p)) : valRingCp p) : ℂ_[p])
    rw [← coeff_subst_eq_of_strict (seriesToCp (Φ_dec τ)) T hT₁ d hd, ← hTdec_eq_subst τ, hTdec₁ τ d hd]
    by_cases hdx : d = Finsupp.single τ 1
    · rw [coeff_X, coeff_X, ite_eq_left hdx, ite_eq_left hdx]; rfl
    · rw [coeff_X, coeff_X, ite_eq_right hdx, ite_eq_right hdx]; rfl
  have hΦdec₀ (τ : InfinitePlace E) : constantCoeff (Φ_dec τ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hΦdec₁ τ 0 (by simp), coeff_zero_X]
  obtain ⟨Ψ_dec, hΨdec₀, hΨdec₁, hΦΨ, hΨΦ⟩ := exists_strict_twoSided_inverse (p := p) Φ_dec hΦdec₁
  let Z_dec (τ : InfinitePlace E) : MvPowerSeries (InfinitePlace E) ℂ_[p] :=
    (Z_T τ).subst (fun σ ↦ seriesToCp (Ψ_dec σ))
  have hΨcp₀ (σ : InfinitePlace E) : constantCoeff (seriesToCp (Ψ_dec σ)) = 0 := by
    rw [seriesToCp, constantCoeff_map, hΨdec₀ σ, map_zero]
  have hΦcp₀ (σ : InfinitePlace E) : constantCoeff (seriesToCp (Φ_dec σ)) = 0 := by
    rw [seriesToCp, constantCoeff_map, hΦdec₀ σ, map_zero]
  have hZdec₀ (τ : InfinitePlace E) : constantCoeff (Z_dec τ) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hΨcp₀) hΨcp₀ (hZ_T₀ τ)
  have hTdec_sub : HasSubst T_dec := hasSubst_of_constantCoeff_zero hTdec₀
  have hZdec_sub : HasSubst Z_dec := hasSubst_of_constantCoeff_zero hZdec₀
  have hTZdec (τ : InfinitePlace E) : (T_dec τ).subst Z_dec = MvPowerSeries.X τ := by
    rw [hTdec_eq_subst τ, subst_comp_subst_apply hT_sub hZdec_sub]
    have hT_Zdec (σ : InfinitePlace E) : (T σ).subst Z_dec = seriesToCp (Ψ_dec σ) := by
      dsimp only [Z_dec]
      rw [← subst_comp_subst_apply hZT_sub (hasSubst_of_constantCoeff_zero hΨcp₀), hTZ σ,
        subst_X (hasSubst_of_constantCoeff_zero hΨcp₀)]
    simp_rw [hT_Zdec]
    rw [seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hΨdec₀), hΦΨ τ, map_X]
  have hZTdec (τ : InfinitePlace E) : (Z_dec τ).subst T_dec = MvPowerSeries.X τ := by
    dsimp only [Z_dec]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΨcp₀) hTdec_sub]
    have hΨ_Tdec (σ : InfinitePlace E) : (seriesToCp (Ψ_dec σ)).subst T_dec = T σ := by
      rw [show T_dec = fun r ↦ (seriesToCp (Φ_dec r)).subst T from funext hTdec_eq_subst,
        ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΦcp₀) hT_sub,
        seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hΦdec₀), hΨΦ σ, map_X, subst_X hT_sub]
    simp_rw [hΨ_Tdec]
    exact hZT τ
  -- Step 3: Place support and exact `cmFullTorus`-equivariance of `T_dec` and `Z_dec`!
  have hTdec_place (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd : coeff d (T_dec τ) ≠ 0) :
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) := by
    intro σ hσ
    by_contra hne
    apply hd
    dsimp only [T_dec, T_pl]
    rw [coeff_smul, map_sum, Finset.sum_eq_zero, mul_zero]
    intro η _
    rw [coeff_smul, coeff_rescale, coeff_rescale]
    have hprod0 : (d.prod fun s k ↦ placeProj τ s ^ k) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hσ ?_
      rw [show placeProj τ σ = 0 from ite_eq_right hne]
      exact zero_pow (Finsupp.mem_support_iff.1 hσ)
    rw [hprod0, zero_mul, mul_zero, mul_zero]
  have hTdec_rescale_place (τ : InfinitePlace E) : rescale (placeProj τ) (T_dec τ) = T_dec τ := by
    ext d; rw [coeff_rescale]
    by_cases hd0 : coeff d (T_dec τ) = 0
    · rw [hd0, mul_zero]
    · have hprod1 : (d.prod fun s k ↦ placeProj τ s ^ k) = 1 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_one fun σ hσ ↦ ?_
        rw [show placeProj τ σ = 1 from ite_eq_left (hTdec_place τ d hd0 σ hσ), one_pow]
      rw [hprod1, one_mul]
  have hTdec_equiv (η : cmFullTorus E p) (τ : InfinitePlace E) :
      rescale (fun σ ↦ (cmFullTorusWeight hu σ η : ℂ_[p])) (T_dec τ) =
        (cmFullTorusWeight hu τ η : ℂ_[p]) • T_dec τ := by
    dsimp only [T_dec]
    have hresc_smul (a : InfinitePlace E → ℂ_[p]) (c : ℂ_[p]) (f : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
        rescale a (c • f) = c • rescale a f := by ext d; simp [coeff_rescale, mul_left_comm]
    rw [hresc_smul, map_sum, smul_comm]
    refine congrArg (((fullTorusCardInv hu : valRingCp p) : ℂ_[p]) • ·) ?_
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft η) _ _ fun η' ↦ ?_
    simp only [Equiv.coe_mulLeft, hresc_smul, rescale_rescale, map_mul, Units.val_mul]
    rw [smul_smul, show ((cmFullTorusWeight hu τ η : ℂ_[p]) * ((cmFullTorusWeight hu τ η * cmFullTorusWeight hu τ η')⁻¹ : ℂ_[p])) =
        ((cmFullTorusWeight hu τ η')⁻¹ : ℂ_[p]) by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]]
    congr 3; funext σ; exact mul_comm _ _
  have hZdec_equiv (η : cmFullTorus E p) (τ : InfinitePlace E) :
      rescale (fun σ ↦ (cmFullTorusWeight hu σ η : ℂ_[p])) (Z_dec τ) =
        (cmFullTorusWeight hu τ η : ℂ_[p]) • Z_dec τ := by
    have hZ_resc_sub : HasSubst (fun σ ↦ rescale (fun s ↦ (cmFullTorusWeight hu s η : ℂ_[p])) (Z_dec σ)) :=
      hasSubst_of_constantCoeff_zero fun σ ↦ (constantCoeff_rescale_mv _ _).trans (hZdec₀ σ)
    have hTZ_resc (σ : InfinitePlace E) :
        (T_dec σ).subst (fun r ↦ (cmFullTorusWeight hu r η : ℂ_[p])⁻¹ •
          rescale (fun s ↦ (cmFullTorusWeight hu s η : ℂ_[p])) (Z_dec r)) = MvPowerSeries.X σ := by
      rw [← subst_rescale_eq (fun r ↦ (cmFullTorusWeight hu r η : ℂ_[p])⁻¹) hZ_resc_sub]
      have hinv_eq : rescale (fun r ↦ (cmFullTorusWeight hu r η : ℂ_[p])⁻¹) (T_dec σ) =
          (cmFullTorusWeight hu σ η : ℂ_[p])⁻¹ • T_dec σ := by
        have h2 := hTdec_equiv η⁻¹ σ
        simpa only [map_inv, Units.val_inv_eq_inv_val] using h2
      rw [hinv_eq, subst_smul hZ_resc_sub, ← rescale_subst_eq _ hZdec_sub, hTZdec σ]
      ext d
      by_cases hdx : d = Finsupp.single σ 1
      · subst hdx
        simp [coeff_rescale,
          Finsupp.prod_single_index (h := fun s m ↦ (cmFullTorusWeight hu s η : ℂ_[p]) ^ m) (pow_zero _)]
      · simp [coeff_rescale, coeff_X, hdx]
    have h_eq : (cmFullTorusWeight hu τ η : ℂ_[p])⁻¹ •
        rescale (fun s ↦ (cmFullTorusWeight hu s η : ℂ_[p])) (Z_dec τ) = Z_dec τ := by
      have hsub := congrArg (fun f : MvPowerSeries (InfinitePlace E) ℂ_[p] ↦
        f.subst (fun r ↦ (cmFullTorusWeight hu r η : ℂ_[p])⁻¹ •
          rescale (fun s ↦ (cmFullTorusWeight hu s η : ℂ_[p])) (Z_dec r))) (hZTdec τ)
      have hsub_h : HasSubst (fun r ↦ (cmFullTorusWeight hu r η : ℂ_[p])⁻¹ •
          rescale (fun s ↦ (cmFullTorusWeight hu s η : ℂ_[p])) (Z_dec r)) :=
        hasSubst_of_constantCoeff_zero fun r ↦ by
          rw [smul_eq_C_mul, map_mul, constantCoeff_rescale_mv, hZdec₀ r, mul_zero]
      rw [subst_comp_subst_apply hTdec_sub hsub_h, show (fun σ ↦ (T_dec σ).subst _) = MvPowerSeries.X from
        funext hTZ_resc, MvPowerSeries.subst_self, id_eq, subst_X hsub_h] at hsub
      exact hsub.symm
    conv_rhs => rw [← h_eq]
    rw [smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul]
  have hZdec_place (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd : coeff d (Z_dec τ) ≠ 0) :
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) := by
    have hZ_resc_eq (r : InfinitePlace E) : rescale (placeProj r) (Z_dec r) = Z_dec r := by
      have hsub_p : HasSubst (fun σ ↦ rescale (placeProj σ) (Z_dec σ)) :=
        hasSubst_of_constantCoeff_zero fun σ ↦ (constantCoeff_rescale_mv _ _).trans (hZdec₀ σ)
      have hTZ_p (s : InfinitePlace E) : (T_dec s).subst (fun σ ↦ rescale (placeProj σ) (Z_dec σ)) = MvPowerSeries.X s := by
        have hfun : (T_dec s).subst (fun σ ↦ rescale (placeProj σ) (Z_dec σ)) =
            (T_dec s).subst (fun σ ↦ rescale (placeProj s) (Z_dec σ)) := by
          rw [← hTdec_rescale_place s, subst_rescale_eq (placeProj s) hsub_p,
            subst_rescale_eq (placeProj s) (hasSubst_of_constantCoeff_zero fun σ ↦ (constantCoeff_rescale_mv _ _).trans (hZdec₀ σ))]
          congr 1; funext σ
          by_cases hpl : placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ s))
          · have hpeq : placeProj σ = placeProj s := by funext x; dsimp only [placeProj]; rw [hpl]
            rw [hpeq]
          · simp [placeProj, hpl]
        rw [hfun, ← rescale_subst_eq (placeProj s) hZdec_sub, hTZdec s]
        ext e; by_cases hex : e = Finsupp.single s 1
        · subst hex; simp [coeff_rescale, placeProj]
        · simp [coeff_rescale, coeff_X, hex]
      have hsub := congrArg (fun f : MvPowerSeries (InfinitePlace E) ℂ_[p] ↦
        f.subst (fun σ ↦ rescale (placeProj σ) (Z_dec σ))) (hZTdec r)
      rw [subst_comp_subst_apply hTdec_sub hsub_p, show (fun s ↦ (T_dec s).subst _) = MvPowerSeries.X from
        funext hTZ_p, MvPowerSeries.subst_self, subst_X hsub_p] at hsub
      exact hsub.symm
    intro σ hσ
    by_contra hne
    apply hd
    rw [← hZ_resc_eq τ, coeff_rescale]
    have hprod0 : (d.prod fun s k ↦ placeProj τ s ^ k) = 0 := by
      rw [Finsupp.prod]; refine Finset.prod_eq_zero hσ ?_
      rw [show placeProj τ σ = 0 from ite_eq_right hne]
      exact zero_pow (Finsupp.mem_support_iff.1 hσ)
    rw [hprod0, zero_mul]
  -- Step 4: Construct integral `Mp τ` for `[p]^*(T_dec τ) = (seriesToCp (Mp τ)).subst T_dec`!
  have hMp_mem (τ : InfinitePlace E) :
      (rescale (fun _ ↦ (p : ℂ_[p])) (T_dec τ)).subst Z_dec ∈ seriesToCp.range := by
    have hGp_all (σ : InfinitePlace E) :
        ∃ G : MvPowerSeries (InfinitePlace E) (valRingCp p),
          rescale (fun _ ↦ (p : ℂ_[p])) (T σ) = (seriesToCp G).subst T := by
      obtain ⟨G, hG⟩ := hend (p : 𝓞 E) σ
      refine ⟨G, ?_⟩
      simpa only [Subring.coe_natCast, map_natCast] using hG
    choose G_all hG_all using hGp_all
    refine ⟨(Φ_dec τ).subst (fun σ ↦ (G_all σ).subst Ψ_dec), ?_⟩
    have hG_sub (σ : InfinitePlace E) : constantCoeff ((G_all σ).subst Ψ_dec) = 0 := by
      have hG0 : constantCoeff (G_all σ) = 0 := by
        apply Subtype.ext; change constantCoeff (seriesToCp (G_all σ)) = 0
        have h1 := congrArg constantCoeff (hG_all σ)
        rw [constantCoeff_rescale_mv, hT₀ σ] at h1
        have h2 : constantCoeff ((seriesToCp (G_all σ)).subst T) = constantCoeff (seriesToCp (G_all σ)) := by
          simpa using coeff_subst_eq_of_strict (seriesToCp (G_all σ)) T hT₁ 0 (by simp)
        exact h2.symm.trans h1.symm
      exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hΨdec₀) hΨdec₀ hG0
    rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hG_sub)]
    have hresc_Tdec : rescale (fun _ ↦ (p : ℂ_[p])) (T_dec τ) =
        (seriesToCp (Φ_dec τ)).subst (fun σ ↦ (seriesToCp (G_all σ)).subst T) := by
      rw [hTdec_eq_subst τ, rescale_subst_eq _ hT_sub]
      congr 1; funext σ; exact hG_all σ
    rw [hresc_Tdec, subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero fun σ ↦ by
        rw [← hG_all σ, constantCoeff_rescale_mv, hT₀ σ]) hZdec_sub]
    congr 1; funext σ
    rw [subst_comp_subst_apply hT_sub hZdec_sub, map_subst (hasSubst_of_constantCoeff_zero hΨdec₀)]
    congr 1; funext r
    dsimp only [Z_dec]
    rw [← subst_comp_subst_apply hZT_sub (hasSubst_of_constantCoeff_zero hΨcp₀), hTZ r,
      subst_X (hasSubst_of_constantCoeff_zero hΨcp₀)]
  choose Mp hMp using hMp_mem
  have hMp_subst (τ : InfinitePlace E) :
      rescale (fun _ ↦ (p : ℂ_[p])) (T_dec τ) = (seriesToCp (Mp τ)).subst T_dec := by
    rw [hMp τ, subst_comp_subst_apply hZdec_sub hTdec_sub,
      show (fun σ ↦ (Z_dec σ).subst T_dec) = MvPowerSeries.X from funext hZTdec, MvPowerSeries.subst_self, id_eq]
  have hMp₁ (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Mp τ) = (p : valRingCp p) * coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) (valRingCp p)) := by
    apply Subtype.ext
    change coeff d (seriesToCp (Mp τ)) = ((p : valRingCp p) : ℂ_[p]) *
      ((coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) (valRingCp p)) : valRingCp p) : ℂ_[p])
    rw [← coeff_subst_eq_of_strict (seriesToCp (Mp τ)) T_dec hTdec₁ d hd, ← hMp_subst τ, coeff_rescale, hTdec₁ τ d hd]
    by_cases hdx : d = Finsupp.single τ 1
    · subst hdx
      rw [coeff_X, coeff_X, ite_eq_left rfl, ite_eq_left rfl,
        Finsupp.prod_single_index (h := fun _ m ↦ (p : ℂ_[p]) ^ m) (pow_zero _), pow_one, mul_one]
      simp
    · rw [coeff_X, coeff_X, ite_eq_right hdx, ite_eq_right hdx]; simp
  have hMp_place (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd : coeff d (Mp τ) ≠ 0) :
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) := by
    have hMp_resc : rescale (placeProj τ) (seriesToCp (Mp τ)) = seriesToCp (Mp τ) := by
      rw [hMp τ, rescale_subst_eq (placeProj τ) hZdec_sub]
      have hTp : rescale (placeProj τ) (rescale (fun _ ↦ (p : ℂ_[p])) (T_dec τ)) =
          rescale (fun _ ↦ (p : ℂ_[p])) (T_dec τ) := by
        rw [rescale_rescale, mul_comm, ← rescale_rescale, hTdec_rescale_place τ]
      rw [← hTp, subst_rescale_eq (placeProj τ) (hasSubst_of_constantCoeff_zero fun σ ↦ (constantCoeff_rescale_mv _ _).trans (hZdec₀ σ)),
        subst_rescale_eq (placeProj τ) hZdec_sub]
      congr 1; funext σ
      by_cases hpl : placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))
      · have hpeq : placeProj σ = placeProj τ := by funext x; dsimp only [placeProj]; rw [hpl]
        rw [← hpeq]
        have hZ_resc : rescale (placeProj σ) (Z_dec σ) = Z_dec σ := by
          ext e; rw [coeff_rescale]
          by_cases he0 : coeff e (Z_dec σ) = 0
          · rw [he0, mul_zero]
          · rw [Finsupp.prod, Finset.prod_eq_one (fun r hr ↦ by rw [show placeProj σ r = 1 from ite_eq_left (hZdec_place σ e he0 r hr), one_pow]), one_mul]
        rw [hZ_resc]
      · simp [placeProj, hpl]
    intro σ hσ; by_contra hne
    apply hd; apply Subtype.ext
    change coeff d (seriesToCp (Mp τ)) = 0
    rw [← hMp_resc, coeff_rescale]
    have hprod0 : (d.prod fun s k ↦ placeProj τ s ^ k) = 0 := by
      rw [Finsupp.prod]; refine Finset.prod_eq_zero hσ ?_
      rw [show placeProj τ σ = 0 from ite_eq_right hne]
      exact zero_pow (Finsupp.mem_support_iff.1 hσ)
    rw [hprod0, zero_mul]
  have hMp_equiv (η : cmFullTorus E p) (τ : InfinitePlace E) :
      rescale (fun σ ↦ (fullTorusWeightVal hu σ η : valRingCp p)) (Mp τ) =
        (fullTorusWeightVal hu τ η : valRingCp p) • Mp τ := by
    apply MvPowerSeries.ext; intro d; apply Subtype.ext
    have h1 : seriesToCp (rescale (fun σ ↦ (fullTorusWeightVal hu σ η : valRingCp p)) (Mp τ)) =
        seriesToCp ((fullTorusWeightVal hu τ η : valRingCp p) • Mp τ) := by
      rw [seriesToCp_smul, fullTorusWeightVal_coe]
      have hresc_cp : seriesToCp (rescale (fun σ ↦ (fullTorusWeightVal hu σ η : valRingCp p)) (Mp τ)) =
          rescale (fun σ ↦ (cmFullTorusWeight hu σ η : ℂ_[p])) (seriesToCp (Mp τ)) := by
        ext e; simp only [seriesToCp, coeff_map, coeff_rescale, map_mul, Finsupp.prod, map_prod,
          map_pow, Subring.coe_subtype, fullTorusWeightVal_coe]
      rw [hresc_cp, hMp τ, rescale_subst_eq _ hZdec_sub]
      simp_rw [hZdec_equiv η]
      rw [← subst_rescale_eq (fun σ ↦ (cmFullTorusWeight hu σ η : ℂ_[p])) hZdec_sub,
        rescale_rescale, mul_comm, ← rescale_rescale, hTdec_equiv η τ]
      have hresc_smul (a : InfinitePlace E → ℂ_[p]) (c : ℂ_[p]) (f : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
          rescale a (c • f) = c • rescale a f := by ext e; simp [coeff_rescale, mul_left_comm]
      rw [hresc_smul, subst_smul hZdec_sub]
    exact congrArg (coeff d) h1
  have hMp_conj (G_p : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
      (hGp : ∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (T τ) = (seriesToCp (G_p τ)).subst T) (τ : InfinitePlace E) :
      Mp τ = (Φ_dec τ).subst (fun σ ↦ (G_p σ).subst Ψ_dec) := by
    have hGp0 (σ : InfinitePlace E) : constantCoeff (G_p σ) = 0 := by
      apply Subtype.ext; change constantCoeff (seriesToCp (G_p σ)) = 0
      have h1 := congrArg constantCoeff (hGp σ)
      rw [constantCoeff_rescale_mv, hT₀ σ] at h1
      have h2 : constantCoeff ((seriesToCp (G_p σ)).subst T) = constantCoeff (seriesToCp (G_p σ)) := by
        simpa using coeff_subst_eq_of_strict (seriesToCp (G_p σ)) T hT₁ 0 (by simp)
      exact h2.symm.trans h1.symm
    have hGp_sub (σ : InfinitePlace E) : constantCoeff ((G_p σ).subst Ψ_dec) = 0 :=
      constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hΨdec₀) hΨdec₀ (hGp0 σ)
    apply MvPowerSeries.ext; intro d; apply Subtype.ext
    change coeff d (seriesToCp (Mp τ)) = coeff d (seriesToCp ((Φ_dec τ).subst (fun σ ↦ (G_p σ).subst Ψ_dec)))
    refine congrArg (coeff d) ?_
    rw [hMp τ, hTdec_eq_subst τ, rescale_subst_eq _ hT_sub]
    simp_rw [hGp]
    rw [subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero fun σ ↦ by rw [← hGp σ, constantCoeff_rescale_mv, hT₀ σ]) hZdec_sub,
      seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hGp_sub)]
    congr 1; funext σ
    rw [subst_comp_subst_apply hT_sub hZdec_sub, map_subst (hasSubst_of_constantCoeff_zero hΨdec₀)]
    congr 1; funext r
    dsimp only [Z_dec]
    rw [← subst_comp_subst_apply hZT_sub (hasSubst_of_constantCoeff_zero hΨcp₀), hTZ r,
      subst_X (hasSubst_of_constantCoeff_zero hΨcp₀)]
  exact ⟨Φ_dec, Ψ_dec, Mp, hΦdec₀, hΨdec₀, hΦdec₁, hΨdec₁, hΦΨ, hΨΦ,
    fun τ ↦ by dsimp only; rw [← hTdec_eq_subst τ]; exact hTdec₀ τ,
    hZdec₀,
    fun τ d hd ↦ by dsimp only; rw [← hTdec_eq_subst τ]; exact hTdec₁ τ d hd,
    fun τ ↦ by dsimp only; rw [← hTdec_eq_subst τ]; exact hTZdec τ,
    fun τ ↦ by dsimp only; simp_rw [← hTdec_eq_subst]; exact hZTdec τ,
    fun τ ↦ by dsimp only; simp_rw [← hTdec_eq_subst]; exact hMp_subst τ,
    hMp₁, hMp_place, hMp_equiv, hMp_conj⟩

/-- **Exact `CMCartierParameters` constructor from unit predecessor coefficients:**
given a place-decomposed, `cmFullTorus`-equivariant strict chart `(T_dec, Z_dec)` with integral
`[p]`-multiplication `Mp` whose predecessor monomial coefficients are `p`-adic units
(`‖u_τ‖ = 1` for all `τ`), solves the cyclic scaling system over `IsAlgClosed ℂ_[p]` and
constructs `C : CMCartierParameters E p hu` with `C.chartLog = Z_dec`! -/
theorem exists_cmCartier_of_unit_predCoeff
    (T_dec Z_dec : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p])
    (Mp : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hT₀ : ∀ τ, constantCoeff (T_dec τ) = 0)
    (hT₁ : ∀ τ (d : InfinitePlace E →₀ ℕ), d.degree ≤ 1 →
      coeff d (T_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) ℂ_[p]))
    (hZT : ∀ τ, (Z_dec τ).subst T_dec = MvPowerSeries.X τ)
    (hMp_subst : ∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (T_dec τ) = (seriesToCp (Mp τ)).subst T_dec)
    (hMp₁ : ∀ τ (d : InfinitePlace E →₀ ℕ), d.degree ≤ 1 →
      coeff d (Mp τ) = (p : valRingCp p) * coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) (valRingCp p)))
    (hMp_place : ∀ τ (d : InfinitePlace E →₀ ℕ), coeff d (Mp τ) ≠ 0 →
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)))
    (hMp_equiv : ∀ (η : cmFullTorus E p) (τ : InfinitePlace E),
      rescale (fun σ ↦ (fullTorusWeightVal hu σ η : valRingCp p)) (Mp τ) =
        (fullTorusWeightVal hu τ η : valRingCp p) • Mp τ)
    (hunit : ∀ τ : InfinitePlace E,
      ‖((coeff (p ^ cmPredExp E p τ • Finsupp.single (cmPredMark E p τ) 1) (Mp τ) : valRingCp p) : ℂ_[p])‖ = 1) :
    ∃ C : CMCartierParameters E p hu, ∀ τ, C.chartLog τ = Z_dec τ := by
  let W := cmFieldTorusWord E p hu
  let d_pred (τ : InfinitePlace E) : InfinitePlace E →₀ ℕ :=
    p ^ cmPredExp E p τ • Finsupp.single (cmPredMark E p τ) 1
  let u_unit (τ : InfinitePlace E) : (valRingCp p)ˣ :=
    (isUnit_integer_iff_norm_eq_one.mpr (hunit τ)).unit
  have hu_coe (τ : InfinitePlace E) : ((u_unit τ : valRingCp p) : ℂ_[p]) =
      ((coeff (d_pred τ) (Mp τ) : valRingCp p) : ℂ_[p]) :=
    congrArg Subtype.val (IsUnit.unit_spec _)
  have hk_ge1 (τ : InfinitePlace E) : 1 ≤ cmPredExp E p τ := by
    rw [cmPredExp, NativeCMWord.predExp]; omega
  obtain ⟨scaleUnit, hscaleUnit⟩ := exists_cyclic_scaleUnits (p := p)
    (cmPredMark E p) (cmPredMark_bijective (E := E) (p := p)) (cmPredExp E p) hk_ge1
    (fun τ ↦ -(u_unit τ)⁻¹)
  have hvarpi_pow : ((W.varpi p : valRingCp p) : ℂ_[p]) ^ W.radiusDenom p = (p : ℂ_[p]) :=
    (IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (W.radiusDenom_pos (p := p))).choose_spec
  let t (τ : InfinitePlace E) : ℂ_[p] :=
    ((scaleUnit τ : valRingCp p) : ℂ_[p]) * ((W.varpi p : valRingCp p) : ℂ_[p]) ^ cmRadiusExp hu τ
  have ht_norm (τ : InfinitePlace E) : ‖t τ‖ = (p : ℝ) ^ (-cmRadius E p τ) := by
    dsimp only [t]
    rw [norm_mul, isUnit_integer_iff_norm_eq_one.mp (scaleUnit τ).isUnit, one_mul]
    have h := TorusCMWord.norm_varpi_pow_radiusExp W (p := p) ((cmFieldTorus_markEquiv E p hu).symm τ)
    rw [cmFieldTorus_radius_eq E p hu τ] at h
    simpa only [cmRadiusExp, cmRadius, Subring.coe_pow] using h
  have ht_ne (τ : InfinitePlace E) : t τ ≠ 0 :=
    norm_ne_zero_iff.mp ((ht_norm τ).trans_gt (Real.rpow_pos_of_pos (mod_cast hp.out.pos) _)).ne'
  let nval (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) : ℂ_[p] :=
    (p : ℂ_[p])⁻¹ * (t τ)⁻¹ * (d.prod fun σ k ↦ t σ ^ k) * ((coeff d (Mp τ) : valRingCp p) : ℂ_[p])
  have hd_pred_single (τ : InfinitePlace E) :
      d_pred τ = Finsupp.single (cmFieldWord_markEquiv E p ((cmFieldWord E p).predMark ((cmFieldWord_markEquiv E p).symm τ)))
        (p ^ (cmFieldWord E p).predExp ((cmFieldWord_markEquiv E p).symm τ)) := by
    dsimp only [d_pred, cmPredMark, cmPredExp]; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hnval_pred (τ : InfinitePlace E) : nval τ (d_pred τ) = -1 := by
    dsimp only [nval]
    rw [hd_pred_single τ, Finsupp.prod_single_index (h := fun σ k ↦ t σ ^ k) (pow_zero _)]
    have hu_ne : ((u_unit τ : valRingCp p) : ℂ_[p]) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hu_coe, hunit]; norm_num)
    have hprod_t : t (cmPredMark E p τ) ^ p ^ cmPredExp E p τ =
        (p : ℂ_[p]) * t τ * (-((u_unit τ : valRingCp p) : ℂ_[p])⁻¹) := by
      dsimp only [t]
      rw [mul_pow, ← pow_mul, mul_comm (cmRadiusExp hu _), cmRadiusExp_pred_balance (hu := hu) τ,
        pow_add, hvarpi_pow]
      have hs := congrArg (fun x : (valRingCp p)ˣ ↦ ((x : valRingCp p) : ℂ_[p])) (hscaleUnit τ)
      simp only [Units.val_pow_eq_pow_val, Subring.coe_pow, Units.val_mul, Subring.coe_mul,
        Units.val_neg, Subring.coe_neg] at hs
      have hinv_u : (((u_unit τ)⁻¹ : (valRingCp p)ˣ) : ℂ_[p]) = ((u_unit τ : valRingCp p) : ℂ_[p])⁻¹ := by
        apply mul_left_cancel₀ hu_ne
        rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Subring.coe_one,
          mul_inv_cancel₀ hu_ne]
      rw [hs, hinv_u]; ring
    change ((p : ℂ_[p])⁻¹ * (t τ)⁻¹ * t (cmPredMark E p τ) ^ p ^ cmPredExp E p τ) * _ = -1
    rw [hprod_t, ← hd_pred_single τ, ← hu_coe τ]
    have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    field_simp [hp_ne, ht_ne τ, hu_ne]
  have hnval_other (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd2 : 2 ≤ d.degree)
      (hne : d ≠ d_pred τ) : ‖nval τ d‖ ≤ (p : ℝ)⁻¹ := by
    by_cases hc0 : coeff d (Mp τ) = 0
    · dsimp only [nval]; rw [hc0]; simp [inv_nonneg, Nat.cast_nonneg]
    · have hchar (η : cmFullTorus E p) :
          (∏ σ ∈ d.support, cmFullTorusWeight hu σ η ^ d σ) = cmFullTorusWeight hu τ η := by
        have heq := congrArg (fun f ↦ (valRingCp p).subtype (coeff d f)) (hMp_equiv η τ)
        simp only [coeff_rescale, coeff_smul, map_mul, Finsupp.prod, map_prod, map_pow] at heq
        have hc_ne : ((coeff d (Mp τ) : valRingCp p) : ℂ_[p]) ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
        have hmul : (∏ x ∈ d.support, (cmFullTorusWeight hu x η : ℂ_[p]) ^ d x) *
            ((coeff d (Mp τ) : valRingCp p) : ℂ_[p]) =
            (cmFullTorusWeight hu τ η : ℂ_[p]) * ((coeff d (Mp τ) : valRingCp p) : ℂ_[p]) := by
          simpa only [Subring.coe_subtype, fullTorusWeightVal_coe] using heq
        have hmul' := mul_right_cancel₀ hc_ne hmul
        apply Units.ext
        rw [← Units.coeHom_apply, map_prod]
        simpa only [map_pow, Units.coeHom_apply] using hmul'
      have hge2 := (cmFullTorus_orbit_character_or_add_two_le_radius (hu := hu) τ d hd2
        (hMp_place τ d hc0) hchar).resolve_left hne
      dsimp only [nval]
      rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_p_eq_inv, inv_inv, ht_norm τ,
        Finsupp.prod, norm_prod]
      have hprod_norm : ∏ σ ∈ d.support, ‖t σ ^ d σ‖ =
          (p : ℝ) ^ (-∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ) := by
        have h1 : ∀ σ ∈ d.support, ‖t σ ^ d σ‖ = (p : ℝ) ^ (-((d σ : ℝ) * cmRadius E p σ)) := by
          intro σ _; rw [norm_pow, ht_norm σ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        rw [Finset.prod_congr rfl h1, ← Real.rpow_sum_of_pos (mod_cast hp.out.pos)]
        simp [Finset.sum_neg_distrib]
      rw [hprod_norm, ← Real.rpow_neg (by positivity), neg_neg]
      have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
      have hcomb : (p : ℝ) * (p : ℝ) ^ cmRadius E p τ *
          (p : ℝ) ^ (-∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ) =
          (p : ℝ) ^ (1 + cmRadius E p τ - ∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ) := by
        calc (p : ℝ) * (p : ℝ) ^ cmRadius E p τ * (p : ℝ) ^ (-∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ)
            = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ cmRadius E p τ *
                (p : ℝ) ^ (-∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ) := by rw [Real.rpow_one]
          _ = (p : ℝ) ^ (1 + cmRadius E p τ - ∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ) := by
              rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, sub_eq_add_neg]
      rw [hcomb]
      calc (p : ℝ) ^ (1 + cmRadius E p τ - ∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ) *
              ‖((coeff d (Mp τ) : valRingCp p) : ℂ_[p])‖
          ≤ (p : ℝ) ^ (1 + cmRadius E p τ - ∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ) * 1 :=
            mul_le_mul_of_nonneg_left (coeff d (Mp τ)).property (by positivity)
        _ = (p : ℝ) ^ (1 + cmRadius E p τ - ∑ σ ∈ d.support, (d σ : ℝ) * cmRadius E p σ) := mul_one _
        _ ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (mod_cast hp.out.one_le) (by linarith)
        _ = (p : ℝ)⁻¹ := Real.rpow_neg_one (p : ℝ)
  let corr (τ : InfinitePlace E)
      (d : {d : InfinitePlace E →₀ ℕ // 2 ≤ d.degree ∧
        monomialCharacter (cmTorusWeight E p hu) d = cmTorusWeight E p hu τ}) : valRingCp p :=
    if h : d.1 = d_pred τ then 0
    else ⟨(p : ℂ_[p])⁻¹ * nval τ d.1, by
      change ‖(p : ℂ_[p])⁻¹ * nval τ d.1‖ ≤ 1
      rw [norm_mul, norm_inv, norm_p_eq_inv, inv_inv]
      calc (p : ℝ) * ‖nval τ d.1‖ ≤ (p : ℝ) * (p : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (hnval_other τ d.1 d.2.1 h) (Nat.cast_nonneg p)
        _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)⟩
  let C : CMCartierParameters E p hu := ⟨scaleUnit, corr⟩
  have hC_scale (τ : InfinitePlace E) : (C.scale τ : ℂ_[p]) = t τ := by
    simp [C, CMCartierParameters.scale, t, cmRadiusExp, W]
  have hC_nl_coeff (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd2 : 2 ≤ d.degree) :
      coeff d (seriesToCp (C.nonlinear τ)) = nval τ d := by
    change ((coeff d (C.nonlinear τ) : valRingCp p) : ℂ_[p]) = nval τ d
    by_cases hpred : d = d_pred τ
    · subst hpred
      rw [CMCartierParameters.nonlinear, map_add, map_neg, coeff_X_pow, coeff_smul]
      have hrem0 : coeff (d_pred τ) (C.remainder τ) = 0 := by
        change (if h : 2 ≤ (d_pred τ).degree ∧
            monomialCharacter (cmTorusWeight E p hu) (d_pred τ) = cmTorusWeight E p hu τ
            then C.correction τ ⟨d_pred τ, h⟩ else 0) = 0
        split_ifs with h
        · dsimp only [C, corr]; rw [dite_eq_left rfl]
        · rfl
      rw [hrem0, mul_zero, add_zero, ← hd_pred_single τ, ite_eq_left rfl,
        Subring.coe_neg, Subring.coe_one, hnval_pred τ]
    · have hnl_eq : coeff d (C.nonlinear τ) = (p : valRingCp p) * coeff d (C.remainder τ) := by
        rw [CMCartierParameters.nonlinear, map_add, map_neg, coeff_X_pow, ← hd_pred_single τ,
          ite_eq_right hpred, neg_zero, zero_add, coeff_smul]
      rw [hnl_eq, Subring.coe_mul]
      by_cases hχ : monomialCharacter (cmTorusWeight E p hu) d = cmTorusWeight E p hu τ
      · have hrem : coeff d (C.remainder τ) = corr τ ⟨d, hd2, hχ⟩ := by
          change (if h : 2 ≤ d.degree ∧
            monomialCharacter (cmTorusWeight E p hu) d = cmTorusWeight E p hu τ
            then C.correction τ ⟨d, h⟩ else 0) = _
          rw [dite_eq_left ⟨hd2, hχ⟩]
        rw [hrem]; dsimp only [corr]; rw [dite_eq_right hpred]
        change (p : ℂ_[p]) * ((p : ℂ_[p])⁻¹ * nval τ d) = nval τ d
        rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), one_mul]
      · have hrem0 : coeff d (C.remainder τ) = 0 := by
          change (if h : 2 ≤ d.degree ∧
            monomialCharacter (cmTorusWeight E p hu) d = cmTorusWeight E p hu τ
            then C.correction τ ⟨d, h⟩ else 0) = 0
          rw [dite_eq_right (fun h ↦ hχ h.2)]
        rw [hrem0, Subring.coe_zero, mul_zero]
        have hc0 : coeff d (Mp τ) = 0 := by
          by_contra hc_ne
          apply hχ; ext γ
          have heq := congrArg (fun f ↦ (valRingCp p).subtype (coeff d f))
            (hMp_equiv (similitudeToFullTorus hu γ) τ)
          simp only [coeff_rescale, coeff_smul, map_mul, Finsupp.prod, map_prod, map_pow] at heq
          have hc_cp : ((coeff d (Mp τ) : valRingCp p) : ℂ_[p]) ≠ 0 := fun h ↦ hc_ne (Subtype.ext h)
          have hmul : (∏ x ∈ d.support, (cmTorusWeight E p hu x γ : ℂ_[p]) ^ d x) *
              ((coeff d (Mp τ) : valRingCp p) : ℂ_[p]) =
              (cmTorusWeight E p hu τ γ : ℂ_[p]) * ((coeff d (Mp τ) : valRingCp p) : ℂ_[p]) := by
            simpa only [Subring.coe_subtype, fullTorusWeightVal_coe, cmFullTorusWeight_similitude] using heq
          have hmul' := mul_right_cancel₀ hc_cp hmul
          rw [monomialCharacter, Finsupp.prod, MonoidHom.finsetProd_apply, ← Units.coeHom_apply, map_prod]
          simpa only [map_pow, MonoidHom.pow_apply, Units.coeHom_apply] using hmul'
        dsimp only [nval]; rw [hc0]; simp
  let Y_cp (τ : InfinitePlace E) : MvPowerSeries (InfinitePlace E) ℂ_[p] := (t τ)⁻¹ • rescale t (T_dec τ)
  have hYcp₀ (τ : InfinitePlace E) : constantCoeff (Y_cp τ) = 0 := by
    simp [Y_cp, smul_eq_C_mul, constantCoeff_rescale_mv, hT₀ τ]
  have hYcp₁ (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Y_cp τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) ℂ_[p]) := by
    dsimp only [Y_cp]; rw [coeff_smul, coeff_rescale, hT₁ τ d hd]
    by_cases hdx : d = Finsupp.single τ 1
    · subst hdx; simp [coeff_X, inv_mul_cancel₀ (ht_ne τ)]
    · simp [coeff_X, hdx]
  have hYcp_fe (τ : InfinitePlace E) :
      rescale (fun _ ↦ (p : ℂ_[p])) (Y_cp τ) =
        (p : ℂ_[p]) • (Y_cp τ + (seriesToCp (C.nonlinear τ)).subst Y_cp) := by
    have hresc_smul (a : InfinitePlace E → ℂ_[p]) (c : ℂ_[p]) (f : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
        rescale a (c • f) = c • rescale a f := by ext e; simp [coeff_rescale, mul_left_comm]
    have hTdec_from_Y (σ : InfinitePlace E) : rescale t (T_dec σ) = t σ • Y_cp σ := by
      dsimp only [Y_cp]; rw [smul_smul, mul_inv_cancel₀ (ht_ne σ), one_smul]
    dsimp only [Y_cp]
    rw [hresc_smul, rescale_rescale, mul_comm, ← rescale_rescale, hMp_subst τ,
      rescale_subst_eq t (hasSubst_of_constantCoeff_zero hT₀)]
    simp_rw [hTdec_from_Y]
    rw [← subst_rescale_eq t (hasSubst_of_constantCoeff_zero hYcp₀),
      ← subst_smul (hasSubst_of_constantCoeff_zero hYcp₀)]
    have hseries : (t τ)⁻¹ • rescale t (seriesToCp (Mp τ)) =
        (p : ℂ_[p]) • (MvPowerSeries.X τ + seriesToCp (C.nonlinear τ)) := by
      ext d
      rw [coeff_smul, coeff_rescale, coeff_smul, map_add]
      by_cases hd2 : d.degree < 2
      · rw [C.nonlinear_low τ d hd2, add_zero]
        have h1 := congrArg (fun x : valRingCp p ↦ (x : ℂ_[p])) (hMp₁ τ d (by omega))
        change (t τ)⁻¹ * ((d.prod fun σ k ↦ t σ ^ k) * ((coeff d (Mp τ) : valRingCp p) : ℂ_[p])) = _
        rw [h1, Subring.coe_mul]
        by_cases hdx : d = Finsupp.single τ 1
        · subst hdx
          simp [coeff_X, Finsupp.prod_single_index (h := fun σ k ↦ t σ ^ k) (pow_zero _),
            inv_mul_cancel_left₀ (ht_ne τ)]
        · simp [coeff_X, hdx]
      · push Not at hd2
        have hX0 : coeff d (MvPowerSeries.X τ : MvPowerSeries (InfinitePlace E) ℂ_[p]) = 0 := by
          rw [coeff_X, ite_eq_right]
          rintro rfl; rw [Finsupp.degree_single] at hd2; omega
        rw [hX0, zero_add, hC_nl_coeff τ d hd2]
        dsimp only [nval]
        have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        change (t τ)⁻¹ * ((d.prod fun σ k ↦ t σ ^ k) * ((coeff d (Mp τ) : valRingCp p) : ℂ_[p])) = _
        field_simp [hp_ne]
    rw [hseries, subst_smul (hasSubst_of_constantCoeff_zero hYcp₀),
      subst_add (hasSubst_of_constantCoeff_zero hYcp₀),
      subst_X (hasSubst_of_constantCoeff_zero hYcp₀)]
    have hinv_t (σ : InfinitePlace E) : (t σ)⁻¹ • t σ • Y_cp σ = Y_cp σ := by
      rw [smul_smul, inv_mul_cancel₀ (ht_ne σ), one_smul]
    simp_rw [hinv_t]
  have hY_eq_chart : Y_cp = C.chart :=
    eq_of_functionalEquation _ C.nonlinear_low Y_cp C.chart hYcp₀ C.hasChart.choose_spec.1
      (fun τ d hd ↦ (hYcp₁ τ d hd).trans (C.hasChart.choose_spec.2.1 τ d hd).symm)
      hYcp_fe C.hasChart.choose_spec.2.2
  have hTdec_eq_unscaled (τ : InfinitePlace E) : C.unscaledChart τ = T_dec τ := by
    rw [CMCartierParameters.unscaledChart, ← hY_eq_chart]
    dsimp only [Y_cp]
    have hresc_smul (a : InfinitePlace E → ℂ_[p]) (c : ℂ_[p]) (f : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
        rescale a (c • f) = c • rescale a f := by ext e; simp [coeff_rescale, mul_left_comm]
    rw [hresc_smul, smul_smul, hC_scale τ, mul_inv_cancel₀ (ht_ne τ), one_smul, rescale_rescale]
    have hone : (t * fun j ↦ (C.scale j : ℂ_[p])⁻¹) = fun _ ↦ 1 := by
      funext σ; simp [hC_scale σ, mul_inv_cancel₀ (ht_ne σ)]
    rw [hone]; ext d; simp [coeff_rescale]
  refine ⟨C, fun τ ↦ ?_⟩
  have hsub := congrArg (fun f : MvPowerSeries (InfinitePlace E) ℂ_[p] ↦ f.subst C.chartLog) (hZT τ)
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀)
      (hasSubst_of_constantCoeff_zero C.chartLog_zero),
    subst_X (hasSubst_of_constantCoeff_zero C.chartLog_zero)] at hsub
  have hT_log : (fun σ ↦ (T_dec σ).subst C.chartLog) = MvPowerSeries.X := by
    funext σ; rw [← hTdec_eq_unscaled σ]; exact C.unscaledChart_subst_chartLog σ
  rw [hT_log, MvPowerSeries.subst_self, id_eq] at hsub
  exact hsub.symm

end FullTorusAndCartier

/-! ## 3. Elementary Weighted-Order Multiplicity Lower Bound -/

section WeightedOrderMultiplicity

/-- Finite weighted simplex `{e : ι → ℕ | ∑ i, e i * c i < N}` (for positive weights `c`). -/
def weightedSimplex {ι : Type} [Fintype ι] (c : ι → ℕ) (N : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι ↦ Finset.range N).filter fun e ↦ ∑ i, e i * c i < N

lemma mem_weightedSimplex {ι : Type} [Fintype ι] {c : ι → ℕ} (hc : ∀ i, 0 < c i)
    {N : ℕ} {e : ι → ℕ} :
    e ∈ weightedSimplex c N ↔ ∑ i, e i * c i < N := by
  simp only [weightedSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hlt i
  have h1 : e i ≤ e i * c i := Nat.le_mul_of_pos_right (e i) (hc i)
  have h2 : e i * c i ≤ ∑ j, e j * c j :=
    Finset.single_le_sum (f := fun j ↦ e j * c j) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact lt_of_le_of_lt (h1.trans h2) hlt

/-- Euclidean-division box bounds comparing `weightedSimplex c N` to the unit simplex:
`#(unitSimplex N) ≤ (∏ i, c i) * #(weightedSimplex c N) ≤ #(unitSimplex (N + ∑ i, c i))`. -/
theorem card_weightedSimplex_box_bounds {ι : Type} [Fintype ι] (c : ι → ℕ) (hc : ∀ i, 0 < c i)
    (N : ℕ) :
    (weightedSimplex (fun _ : ι ↦ 1) N).card ≤ (∏ i, c i) * (weightedSimplex c N).card ∧
    (∏ i, c i) * (weightedSimplex c N).card ≤ (weightedSimplex (fun _ : ι ↦ 1) (N + ∑ i, c i)).card := by
  let R : Finset (ι → ℕ) := Fintype.piFinset fun i : ι ↦ Finset.range (c i)
  have hR_card : R.card = ∏ i, c i := by simp [R]
  let B := (weightedSimplex c N) ×ˢ R
  have hB_card : B.card = (∏ i, c i) * (weightedSimplex c N).card := by
    rw [Finset.card_product, hR_card, mul_comm]
  let φ : (ι → ℕ) × (ι → ℕ) → (ι → ℕ) := fun p i ↦ p.1 i * c i + p.2 i
  have hφ_inj : Set.InjOn φ (B : Set _) := by
    rintro ⟨e₁, r₁⟩ h₁ ⟨e₂, r₂⟩ h₂ heq
    have hr₁ (i : ι) : r₁ i < c i := Finset.mem_range.1 ((Fintype.mem_piFinset.1 (Finset.mem_product.1 h₁).2) i)
    have hr₂ (i : ι) : r₂ i < c i := Finset.mem_range.1 ((Fintype.mem_piFinset.1 (Finset.mem_product.1 h₂).2) i)
    have he (i : ι) : e₁ i = e₂ i := by
      have hi := congrFun heq i
      dsimp only [φ] at hi
      rw [mul_comm (e₁ i), mul_comm (e₂ i)] at hi
      have hdiv := congrArg (· / c i) hi
      rw [Nat.mul_add_div (hc i), Nat.mul_add_div (hc i), Nat.div_eq_of_lt (hr₁ i),
        Nat.div_eq_of_lt (hr₂ i), add_zero, add_zero] at hdiv
      exact hdiv
    have hr (i : ι) : r₁ i = r₂ i := by
      have hi := congrFun heq i
      dsimp only [φ] at hi
      rw [he i] at hi
      exact Nat.add_left_cancel hi
    exact Prod.ext (funext he) (funext hr)
  have hsub_upper : B.image φ ⊆ weightedSimplex (fun _ : ι ↦ 1) (N + ∑ i, c i) := by
    intro e' he'
    obtain ⟨⟨e, r⟩, hmem, rfl⟩ := Finset.mem_image.1 he'
    rw [mem_weightedSimplex (fun _ ↦ Nat.one_pos)]
    have he_lt : ∑ i, e i * c i < N := (mem_weightedSimplex hc).1 (Finset.mem_product.1 hmem).1
    have hr_le : ∑ i, r i ≤ ∑ i, c i := Finset.sum_le_sum fun i _ ↦
      (Finset.mem_range.1 ((Fintype.mem_piFinset.1 (Finset.mem_product.1 hmem).2) i)).le
    have hsum : ∑ i, φ (e, r) i * 1 = (∑ i, e i * c i) + ∑ i, r i := by
      simp [φ, Finset.sum_add_distrib]
    omega
  have hsub_lower : weightedSimplex (fun _ : ι ↦ 1) N ⊆ B.image φ := by
    intro e' he'
    have he'_lt : ∑ i, e' i < N := by
      simpa using (mem_weightedSimplex (fun _ ↦ Nat.one_pos)).1 he'
    refine Finset.mem_image.2 ⟨(fun i ↦ e' i / c i, fun i ↦ e' i % c i), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
    · rw [mem_weightedSimplex hc]
      have hle : ∑ i, (e' i / c i) * c i ≤ ∑ i, e' i := Finset.sum_le_sum fun i _ ↦ by
        rw [mul_comm]; exact Nat.mul_div_le (e' i) (c i)
      exact lt_of_le_of_lt hle he'_lt
    · exact Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 (Nat.mod_lt (e' i) (hc i))
    · funext i; dsimp only [φ]; rw [mul_comm]; exact Nat.div_add_mod (e' i) (c i)
  rw [← hB_card, ← Finset.card_image_of_injOn hφ_inj]
  exact ⟨Finset.card_le_card hsub_lower, Finset.card_le_card hsub_upper⟩

/-- Stars-and-bars count for `weightedSimplex (fun _ : Fin n ↦ 1) (M + 1)`:
`#(unitSimplex (Fin n) (M + 1)) = (M + n).choose n`. -/
private lemma card_unitSimplex_fin (n : ℕ) :
    ∀ M : ℕ, (weightedSimplex (fun _ : Fin n ↦ 1) (M + 1)).card = (M + n).choose n := by
  induction n with
  | zero =>
    intro M
    have hcard : (weightedSimplex (fun _ : Fin 0 ↦ 1) (M + 1)).card = 1 := by
      have heq : weightedSimplex (fun _ : Fin 0 ↦ 1) (M + 1) = {Fin.elim0} := by
        ext e
        simp only [mem_weightedSimplex (fun _ ↦ Nat.one_pos), Finset.univ_eq_empty,
          Finset.sum_empty, Nat.zero_lt_succ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [heq, Finset.card_singleton]
    simp [hcard]
  | succ n ih =>
    intro M
    induction M with
    | zero =>
      have heq : weightedSimplex (fun _ : Fin (n + 1) ↦ 1) (0 + 1) = {0} := by
        ext e; simp only [mem_weightedSimplex (fun _ ↦ Nat.one_pos), mul_one, Finset.mem_singleton]
        constructor
        · intro hlt; funext i
          have hle : e i ≤ ∑ j, e j :=
            Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          rw [Pi.zero_apply]; omega
        · rintro rfl; simp
      rw [heq, Finset.card_singleton, zero_add, Nat.choose_self]
    | succ M ihM =>
      let S := weightedSimplex (fun _ : Fin (n + 1) ↦ 1) (M + 2)
      let S0 := S.filter fun e ↦ e 0 = 0
      let S1 := S.filter fun e ↦ ¬ e 0 = 0
      have hsplit : S.card = S0.card + S1.card :=
        (Finset.card_filter_add_card_filter_not (s := S) (p := fun e : Fin (n + 1) → ℕ ↦ e 0 = 0)).symm
      have hS0 : S0.card = (weightedSimplex (fun _ : Fin n ↦ 1) (M + 2)).card := by
        refine Finset.card_bij (fun e _ ↦ fun i : Fin n ↦ e i.succ)
          (fun e he ↦ ?_) (fun e₁ h₁ e₂ h₂ heq ↦ ?_) (fun e' he' ↦ ?_)
        · rw [mem_weightedSimplex (fun _ ↦ Nat.one_pos)]
          have hmem := (mem_weightedSimplex (fun _ ↦ Nat.one_pos)).1 (Finset.mem_filter.1 he).1
          have he0 : e 0 = 0 := (Finset.mem_filter.1 he).2
          rw [Fin.sum_univ_succ, he0, zero_mul, zero_add] at hmem
          exact hmem
        · funext i
          refine Fin.cases ?_ (fun j ↦ congrFun heq j) i
          rw [(Finset.mem_filter.1 h₁).2, (Finset.mem_filter.1 h₂).2]
        · refine ⟨Fin.cons 0 e', Finset.mem_filter.2 ⟨?_, rfl⟩, funext fun j ↦ rfl⟩
          rw [mem_weightedSimplex (fun _ ↦ Nat.one_pos), Fin.sum_univ_succ]
          simpa using (mem_weightedSimplex (fun _ ↦ Nat.one_pos)).1 he'
      have hS1 : S1.card = (weightedSimplex (fun _ : Fin (n + 1) ↦ 1) (M + 1)).card := by
        refine Finset.card_bij (fun e _ ↦ fun i : Fin (n + 1) ↦ if i = 0 then e 0 - 1 else e i)
          (fun e he ↦ ?_) (fun e₁ h₁ e₂ h₂ heq ↦ ?_) (fun e' he' ↦ ?_)
        · rw [mem_weightedSimplex (fun _ ↦ Nat.one_pos)]
          have hmem := (mem_weightedSimplex (fun _ ↦ Nat.one_pos)).1 (Finset.mem_filter.1 he).1
          have he0 : 1 ≤ e 0 := Nat.pos_of_ne_zero (Finset.mem_filter.1 he).2
          rw [Fin.sum_univ_succ] at hmem ⊢
          simp only [Fin.succ_ne_zero, ↓reduceIte, mul_one] at hmem ⊢
          omega
        · funext i
          by_cases hi : i = 0
          · subst hi
            have h0 := congrFun heq 0; simp only [ite_true] at h0
            have h10 : 1 ≤ e₁ 0 := Nat.pos_of_ne_zero (Finset.mem_filter.1 h₁).2
            have h20 : 1 ≤ e₂ 0 := Nat.pos_of_ne_zero (Finset.mem_filter.1 h₂).2
            omega
          · have h0 := congrFun heq i; simpa [hi] using h0
        · refine ⟨fun i ↦ if i = 0 then e' 0 + 1 else e' i, Finset.mem_filter.2 ⟨?_, by simp⟩, ?_⟩
          · rw [mem_weightedSimplex (fun _ ↦ Nat.one_pos), Fin.sum_univ_succ]
            have hmem := (mem_weightedSimplex (fun _ ↦ Nat.one_pos)).1 he'
            rw [Fin.sum_univ_succ] at hmem
            simp only [Fin.succ_ne_zero, ↓reduceIte, mul_one] at hmem ⊢
            omega
          · funext i; by_cases hi : i = 0 <;> simp [hi]
      change S.card = (M + 1 + (n + 1)).choose (n + 1)
      rw [hsplit, hS0, hS1, ih (M + 1), ihM]
      rw [show M + 1 + n = M + n + 1 by omega, show M + (n + 1) = M + n + 1 by omega,
        show M + 1 + (n + 1) = (M + n + 1) + 1 by omega, Nat.choose_succ_succ (M + n + 1) n]

private lemma card_unitSimplex_eq_choose {ι : Type} [Fintype ι] (M : ℕ) :
    (weightedSimplex (fun _ : ι ↦ 1) (M + 1)).card = (M + Fintype.card ι).choose (Fintype.card ι) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← card_unitSimplex_fin (Fintype.card ι) M]
  refine Finset.card_bij (fun f _ ↦ f ∘ e.symm) (fun f hf ↦ ?_) (fun f₁ _ f₂ _ heq ↦ ?_) (fun g hg ↦ ?_)
  · rw [mem_weightedSimplex (fun _ ↦ Nat.one_pos)]
    have h1 := (mem_weightedSimplex (fun _ ↦ Nat.one_pos)).1 hf
    simpa [Fintype.sum_equiv e.symm] using h1
  · funext i; have h := congrFun heq (e i); simpa using h
  · refine ⟨g ∘ e, ?_, by funext j; simp⟩
    rw [mem_weightedSimplex (fun _ ↦ Nat.one_pos)]
    have h1 := (mem_weightedSimplex (fun _ ↦ Nat.one_pos)).1 hg
    simpa [Fintype.sum_equiv e] using h1

private lemma choose_ratio_tendsto_one (n K : ℕ) :
    Tendsto (fun M : ℕ ↦ (((M + K + n).choose n : ℕ) : ℝ) / (((M + n).choose n : ℕ) : ℝ))
      atTop (nhds 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep (m : ℕ) : (((m + (n + 1)).choose (n + 1) : ℕ) : ℝ) =
        ((m + n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (((m + n).choose n : ℕ) : ℝ) := by
      have hN : (m + n + 1) * (m + n).choose n = (m + n + 1).choose (n + 1) * (n + 1) := by
        have h1 : ∀ a b : ℕ, (a + 1) * a.choose b = (a + 1).choose (b + 1) * (b + 1) := by
          intro a
          induction a with
          | zero =>
            intro b; cases b with
            | zero => simp
            | succ b => simp [Nat.choose_eq_zero_of_lt (show 1 < b + 2 by omega)]
          | succ a iha =>
            intro b
            cases b with
            | zero => simp
            | succ b =>
              have h2 := iha b
              have h3 := iha (b + 1)
              have hc1 : (a + 1 + 1).choose (b + 1 + 1) = (a + 1).choose (b + 1) + (a + 1).choose (b + 1 + 1) :=
                Nat.choose_succ_succ (a + 1) (b + 1)
              have hc2 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) :=
                Nat.choose_succ_succ a b
              nlinarith
        exact h1 (m + n) n
      have hR : (((m + n + 1 : ℕ) : ℝ) * (((m + n).choose n : ℕ) : ℝ)) =
          (((m + n + 1).choose (n + 1) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast hN
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show m + (n + 1) = m + n + 1 by omega]
      field_simp [hn1]; linarith
    have hfun : (fun M : ℕ ↦ (((M + K + (n + 1)).choose (n + 1) : ℕ) : ℝ) /
        (((M + (n + 1)).choose (n + 1) : ℕ) : ℝ)) =
        fun M : ℕ ↦ (((M + K + n + 1 : ℕ) : ℝ) / ((M + n + 1 : ℕ) : ℝ)) *
          ((((M + K + n).choose n : ℕ) : ℝ) / (((M + n).choose n : ℕ) : ℝ)) := by
      funext M
      rw [hstep (M + K), hstep M]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn1]
    rw [hfun]
    have hlin : Tendsto (fun M : ℕ ↦ ((M + K + n + 1 : ℕ) : ℝ) / ((M + n + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
      have hrew : (fun M : ℕ ↦ ((M + K + n + 1 : ℕ) : ℝ) / ((M + n + 1 : ℕ) : ℝ)) =
          fun M : ℕ ↦ 1 + (K : ℝ) * (((M + n + 1 : ℕ) : ℝ))⁻¹ := by
        funext M
        have hpos : ((M + n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hpos]; ring
      rw [hrew]
      have hinv : Tendsto (fun M : ℕ ↦ (((M + n + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (n + 1)))
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    simpa using hlin.mul ih

/-- **Elementary weighted-order multiplicity lower bound:**
for ANY field `κ`, finite index type `ι`, positive integer weights `a, W : ι → ℕ`, and power series
`f : ι → MvPowerSeries ι κ` of `a`-weighted order `≥ W i`:
if `κ[[ι]] ⧸ Ideal.span (Set.range f)` is finite-dimensional over `κ`, then
`∏ i, W i ≤ (∏ i, a i) * Module.finrank κ (MvPowerSeries ι κ ⧸ Ideal.span (Set.range f))`! -/
theorem prod_le_prod_mul_finrank_of_weightedOrder
    {κ ι : Type} [Field κ] [Fintype ι] [DecidableEq ι]
    (a W : ι → ℕ) (ha : ∀ i, 0 < a i) (hW : ∀ i, 0 < W i)
    (f : ι → MvPowerSeries ι κ)
    (hf : ∀ i (d : ι →₀ ℕ), coeff d (f i) ≠ 0 → W i ≤ ∑ j : ι, d j * a j)
    [FiniteDimensional κ (MvPowerSeries ι κ ⧸ Ideal.span (Set.range f))] :
    ∏ i : ι, W i ≤ (∏ i : ι, a i) *
      Module.finrank κ (MvPowerSeries ι κ ⧸ Ideal.span (Set.range f)) := by
  let I : Ideal (MvPowerSeries ι κ) := Ideal.span (Set.range f)
  let d_q : ℕ := Module.finrank κ (MvPowerSeries ι κ ⧸ I)
  let b := Module.finBasis κ (MvPowerSeries ι κ ⧸ I)
  have hrep : ∀ r : Fin d_q, ∃ g : MvPowerSeries ι κ, Ideal.Quotient.mk I g = b r :=
    fun r ↦ Ideal.Quotient.mk_surjective (b r)
  choose e_rep he_rep using hrep
  -- Weighted-order arithmetic helpers.
  have horder_mul (g₁ g₂ : MvPowerSeries ι κ) (m₁ m₂ : ℕ)
      (h₁ : ∀ d : ι →₀ ℕ, coeff d g₁ ≠ 0 → m₁ ≤ ∑ j, d j * a j)
      (h₂ : ∀ d : ι →₀ ℕ, coeff d g₂ ≠ 0 → m₂ ≤ ∑ j, d j * a j) :
      ∀ d : ι →₀ ℕ, coeff d (g₁ * g₂) ≠ 0 → m₁ + m₂ ≤ ∑ j, d j * a j := by
    intro d hne
    rw [coeff_mul] at hne
    obtain ⟨p, hp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hp1 : coeff p.1 g₁ ≠ 0 := left_ne_zero_of_mul hterm
    have hp2 : coeff p.2 g₂ ≠ 0 := right_ne_zero_of_mul hterm
    have hadd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have hsum : ∑ j, d j * a j = (∑ j, p.1 j * a j) + ∑ j, p.2 j * a j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [← hadd, Finsupp.add_apply, add_mul]
    have hm1 := h₁ p.1 hp1
    have hm2 := h₂ p.2 hp2
    omega
  have horder_f_pow (i : ι) (k : ℕ) :
      ∀ d : ι →₀ ℕ, coeff d (f i ^ k) ≠ 0 → k * W i ≤ ∑ j, d j * a j := by
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro d hne
      rw [pow_succ'] at hne
      have h := horder_mul (f i) (f i ^ k) (W i) (k * W i) (hf i) ih d hne
      linarith
  -- Step 1: Every `g` decomposes mod `I` as `∑ r, c r • e_rep r + ∑ i, q i * f i`.
  have hdecomp (g : MvPowerSeries ι κ) :
      ∃ (c : Fin d_q → κ) (q : ι → MvPowerSeries ι κ),
        g = (∑ r : Fin d_q, c r • e_rep r) + ∑ i : ι, q i * f i := by
    let c : Fin d_q → κ := fun r ↦ b.repr (Ideal.Quotient.mk I g) r
    have hdiff_mem : g - ∑ r : Fin d_q, c r • e_rep r ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mkₐ κ I (g - ∑ r : Fin d_q, c r • e_rep r) = 0
      rw [map_sub, map_sum]
      simp_rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, he_rep]
      rw [show ∑ r : Fin d_q, c r • b r = Ideal.Quotient.mk I g from b.sum_repr _, sub_self]
    rw [show I = Ideal.span (Set.range f) from rfl, Ideal.mem_span_range_iff_exists_fun] at hdiff_mem
    obtain ⟨q, hq⟩ := hdiff_mem
    refine ⟨c, q, ?_⟩
    rw [hq, add_sub_cancel]
  -- Step 2: Strong induction on `N`: every `g` matches a `κ`-linear combination of `e_rep r * ∏ i, f i ^ α i`
  -- with `α ∈ weightedSimplex W N`, on all `e ∈ weightedSimplex a N`!
  have hsurj_strong : ∀ N : ℕ, ∀ g : MvPowerSeries ι κ,
      ∃ h : Fin d_q × weightedSimplex W N → κ,
        ∀ d : ι →₀ ℕ, ∑ j, d j * a j < N →
          coeff d g = coeff d (∑ x : Fin d_q × weightedSimplex W N,
            h x • (e_rep x.1 * ∏ i : ι, f i ^ x.2.1 i)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro g
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · exact ⟨0, fun d hd ↦ absurd hd (Nat.not_lt_zero _)⟩
    obtain ⟨c, q, rfl⟩ := hdecomp g
    have h0_mem : (0 : ι → ℕ) ∈ weightedSimplex W N :=
      (mem_weightedSimplex hW).2 (by simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]; exact hN_pos)
    -- For each `i : ι` with `W i < N`, apply IH to `q i` at `N - W i < N`.
    have hi_approx (i : ι) :
        ∃ h_i : Fin d_q × weightedSimplex W N → κ,
          ∀ d : ι →₀ ℕ, ∑ j, d j * a j < N →
            coeff d (q i * f i) = coeff d (∑ x : Fin d_q × weightedSimplex W N,
              h_i x • (e_rep x.1 * ∏ j : ι, f j ^ x.2.1 j)) := by
      by_cases hWi : W i < N
      · have hlt : N - W i < N := Nat.sub_lt hN_pos (hW i)
        obtain ⟨h_sub, hh_sub⟩ := ih (N - W i) hlt (q i)
        let shift (α : weightedSimplex W (N - W i)) : weightedSimplex W N :=
          ⟨fun j ↦ α.1 j + if j = i then 1 else 0, by
            rw [mem_weightedSimplex hW]
            have hα := (mem_weightedSimplex hW).1 α.2
            have hsum : ∑ j, (α.1 j + if j = i then 1 else 0) * W j = (∑ j, α.1 j * W j) + W i := by
              simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
                Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            omega⟩
        have hshift_inj : Function.Injective shift := by
          intro α₁ α₂ heq
          apply Subtype.ext; funext j
          have hj := congrFun (congrArg Subtype.val heq) j
          dsimp only [shift] at hj
          omega
        let h_i : Fin d_q × weightedSimplex W N → κ := fun x ↦
          if h : ∃ α : weightedSimplex W (N - W i), shift α = x.2 then h_sub (x.1, h.choose) else 0
        refine ⟨h_i, fun d hd ↦ ?_⟩
        -- Rewrite the shifted sum as `(∑ x', h_sub x' • (e_rep x'.1 * ∏ f^x'.2)) * f i`!
        have hsum_eq : (∑ x : Fin d_q × weightedSimplex W N,
              h_i x • (e_rep x.1 * ∏ j : ι, f j ^ x.2.1 j)) =
            (∑ x' : Fin d_q × weightedSimplex W (N - W i),
              h_sub x' • (e_rep x'.1 * ∏ j : ι, f j ^ x'.2.1 j)) * f i := by
          rw [Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hfilt : ∑ β : weightedSimplex W N, h_i (r, β) • (e_rep r * ∏ j, f j ^ β.1 j) =
              ∑ β ∈ Finset.univ.image shift, h_i (r, β) • (e_rep r * ∏ j, f j ^ β.1 j) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun β _ hnot ↦ ?_
            have hno : ¬ ∃ α, shift α = β := fun ⟨α, hα⟩ ↦ hnot (Finset.mem_image.2 ⟨α, Finset.mem_univ _, hα⟩)
            dsimp only [h_i]; rw [dite_eq_right hno, zero_smul]
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ hshift_inj h)]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have hex : ∃ α', shift α' = shift α := ⟨α, rfl⟩
          have hch : hex.choose = α := hshift_inj hex.choose_spec
          have hhi : h_i (r, shift α) = h_sub (r, α) := by
            dsimp only [h_i]; rw [dite_eq_left hex, hch]
          rw [hhi, smul_mul_assoc, mul_assoc]
          congr 2
          have hprod : ∏ j : ι, f j ^ (shift α).1 j = (∏ j : ι, f j ^ α.1 j) * f i := by
            have hterm (j : ι) : f j ^ (shift α).1 j = f j ^ α.1 j * (if j = i then f j else 1) := by
              dsimp only [shift]; by_cases hj : j = i
              · subst hj; simp [pow_succ]
              · simp [hj]
            simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
          exact hprod
        rw [hsum_eq]
        -- Now `(q i - S_sub) * f i` has `a`-weighted order `≥ (N - W i) + W i = N`!
        let S_sub := ∑ x' : Fin d_q × weightedSimplex W (N - W i),
          h_sub x' • (e_rep x'.1 * ∏ j : ι, f j ^ x'.2.1 j)
        suffices hzero : coeff d ((q i - S_sub) * f i) = 0 by
          rw [sub_mul, map_sub, sub_eq_zero] at hzero; exact hzero
        by_contra hne
        have hge := horder_mul (q i - S_sub) (f i) (N - W i) (W i)
          (fun d' hd' ↦ by
            by_contra hlt'; push Not at hlt'
            apply hd'; rw [map_sub, hh_sub d' hlt', sub_self])
          (hf i) d hne
        omega
      · refine ⟨0, fun d hd ↦ ?_⟩
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero]
        by_contra hne
        have hge := horder_mul (q i) (f i) 0 (W i) (fun _ _ ↦ Nat.zero_le _) (hf i) d hne
        omega
    choose h_i hh_i using hi_approx
    let h_tot : Fin d_q × weightedSimplex W N → κ := fun x ↦
      (if x.2 = ⟨0, h0_mem⟩ then c x.1 else 0) + ∑ i : ι, h_i i x
    refine ⟨h_tot, fun d hd ↦ ?_⟩
    have hsum_tot : (∑ x : Fin d_q × weightedSimplex W N,
          h_tot x • (e_rep x.1 * ∏ j : ι, f j ^ x.2.1 j)) =
        (∑ r : Fin d_q, c r • e_rep r) +
        ∑ i : ι, ∑ x : Fin d_q × weightedSimplex W N,
          h_i i x • (e_rep x.1 * ∏ j : ι, f j ^ x.2.1 j) := by
      dsimp only [h_tot]
      simp only [add_smul, Finset.sum_add_distrib, Finset.sum_smul]
      congr 1
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single ⟨0, h0_mem⟩ (fun β _ hne ↦ by rw [ite_eq_right hne, zero_smul])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl]
        simp
      · exact Finset.sum_comm
    rw [hsum_tot, map_add, map_add, map_sum, map_sum]
    congr 1
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hh_i i d hd
  -- Step 3: For every `N`, `#(weightedSimplex a N) ≤ d_q * #(weightedSimplex W N)`.
  have hcard_le (N : ℕ) : (weightedSimplex a N).card ≤ d_q * (weightedSimplex W N).card := by
    let Ψ : (Fin d_q × weightedSimplex W N → κ) →ₗ[κ] (weightedSimplex a N → κ) :=
      { toFun := fun h e ↦ coeff (Finsupp.equivFunOnFinite.symm e.1)
          (∑ x : Fin d_q × weightedSimplex W N, h x • (e_rep x.1 * ∏ i : ι, f i ^ x.2.1 i))
        map_add' := fun h₁ h₂ ↦ by
          funext e; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
        map_smul' := fun r h ↦ by
          funext e
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
            RingHom.id_apply] }
    have hΨ_surj : Function.Surjective Ψ := by
      intro v
      let g : MvPowerSeries ι κ := fun d ↦
        if h : (d : ι → ℕ) ∈ weightedSimplex a N then v ⟨(d : ι → ℕ), h⟩ else 0
      obtain ⟨h, hh⟩ := hsurj_strong N g
      refine ⟨h, funext fun e ↦ ?_⟩
      have he_lt : ∑ j, (Finsupp.equivFunOnFinite.symm e.1) j * a j < N := by
        simpa using (mem_weightedSimplex ha).1 e.2
      have hEq := (hh (Finsupp.equivFunOnFinite.symm e.1) he_lt).symm
      dsimp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hEq]
      change (if h : ((Finsupp.equivFunOnFinite.symm e.1 : ι →₀ ℕ) : ι → ℕ) ∈ weightedSimplex a N then _ else 0) = v e
      have hcoe : ((Finsupp.equivFunOnFinite.symm e.1 : ι →₀ ℕ) : ι → ℕ) = e.1 := rfl
      simp [hcoe, e.2]
    have hfin := LinearMap.finrank_le_finrank_of_surjective hΨ_surj
    simpa only [Module.finrank_pi, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using hfin
  -- Step 4: Combine with box bounds + stars-and-bars ratio → 1!
  have hR : ((∏ i : ι, W i : ℕ) : ℝ) ≤ ((∏ i : ι, a i : ℕ) : ℝ) * (d_q : ℝ) := by
    let K := ∑ i : ι, W i
    have hle_M (M : ℕ) : ((∏ i : ι, W i : ℕ) : ℝ) ≤
        ((∏ i : ι, a i : ℕ) : ℝ) * (d_q : ℝ) *
          ((((M + K + Fintype.card ι).choose (Fintype.card ι) : ℕ) : ℝ) /
            (((M + Fintype.card ι).choose (Fintype.card ι) : ℕ) : ℝ)) := by
      have hN_card_pos : 0 < (weightedSimplex (fun _ : ι ↦ 1) (M + 1)).card := by
        rw [card_unitSimplex_eq_choose M]
        exact Nat.choose_pos (Nat.le_add_left _ _)
      have h1 := (card_weightedSimplex_box_bounds a ha (M + 1)).1
      have h2 := hcard_le (M + 1)
      have h3 := (card_weightedSimplex_box_bounds W hW (M + 1)).2
      have hnat : (∏ i : ι, W i) * (weightedSimplex (fun _ : ι ↦ 1) (M + 1)).card ≤
          (∏ i : ι, a i) * d_q * (weightedSimplex (fun _ : ι ↦ 1) (M + 1 + K)).card := by
        calc (∏ i : ι, W i) * (weightedSimplex (fun _ : ι ↦ 1) (M + 1)).card
            ≤ (∏ i : ι, W i) * ((∏ i : ι, a i) * (weightedSimplex a (M + 1)).card) :=
              Nat.mul_le_mul_left _ h1
          _ ≤ (∏ i : ι, W i) * ((∏ i : ι, a i) * (d_q * (weightedSimplex W (M + 1)).card)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
          _ = (∏ i : ι, a i) * d_q * ((∏ i : ι, W i) * (weightedSimplex W (M + 1)).card) := by ring
          _ ≤ (∏ i : ι, a i) * d_q * (weightedSimplex (fun _ : ι ↦ 1) (M + 1 + K)).card :=
              Nat.mul_le_mul_left _ h3
      have hnatR : ((∏ i : ι, W i : ℕ) : ℝ) * ((weightedSimplex (fun _ : ι ↦ 1) (M + 1)).card : ℝ) ≤
          ((∏ i : ι, a i : ℕ) : ℝ) * (d_q : ℝ) * ((weightedSimplex (fun _ : ι ↦ 1) (M + 1 + K)).card : ℝ) := by
        exact_mod_cast hnat
      rw [card_unitSimplex_eq_choose M, show M + 1 + K = (M + K) + 1 by omega,
        card_unitSimplex_eq_choose (M + K)] at hnatR
      have hposR : (0 : ℝ) < (((M + Fintype.card ι).choose (Fintype.card ι) : ℕ) : ℝ) := by
        rw [← card_unitSimplex_eq_choose M]; exact_mod_cast hN_card_pos
      rw [← mul_div_assoc, le_div_iff₀ hposR]
      exact hnatR
    have htend : Tendsto (fun M : ℕ ↦ ((∏ i : ι, a i : ℕ) : ℝ) * (d_q : ℝ) *
        ((((M + K + Fintype.card ι).choose (Fintype.card ι) : ℕ) : ℝ) /
          (((M + Fintype.card ι).choose (Fintype.card ι) : ℕ) : ℝ)))
        atTop (nhds (((∏ i : ι, a i : ℕ) : ℝ) * (d_q : ℝ))) := by
      simpa using tendsto_const_nhds.mul (choose_ratio_tendsto_one (Fintype.card ι) K)
    exact ge_of_tendsto htend (Eventually.of_forall hle_M)
  exact_mod_cast hR

/-- Every power series with `constantCoeff = 0` lies in the ideal generated by `X i` (`i : ι`). -/
private lemma exists_sum_X_mul_of_constantCoeff_eq_zero {κ ι : Type} [CommRing κ] [Fintype ι] [DecidableEq ι]
    (F : MvPowerSeries ι κ) (hF₀ : constantCoeff F = 0) :
    ∃ q : ι → MvPowerSeries ι κ, F = ∑ i : ι, MvPowerSeries.X i * q i := by
  let e := Fintype.equivFin ι
  -- Pick the minimal `e i` in `d.support` for each nonzero `d`.
  let pick (d : ι →₀ ℕ) (hd : d ≠ 0) : ι :=
    e.symm ((d.support.image e).min' (Finset.image_nonempty.2 (Finsupp.support_nonempty_iff.2 hd)))
  have hpick_mem (d : ι →₀ ℕ) (hd : d ≠ 0) : pick d hd ∈ d.support := by
    have hmem := Finset.min'_mem (d.support.image e) (Finset.image_nonempty.2 (Finsupp.support_nonempty_iff.2 hd))
    obtain ⟨j, hj, hej⟩ := Finset.mem_image.1 hmem
    dsimp only [pick]; rw [← hej, Equiv.symm_apply_apply]; exact hj
  let q (i : ι) : MvPowerSeries ι κ := fun d ↦
    if h : pick (d + Finsupp.single i 1) (by
        intro h0; have := congrArg (fun f : ι →₀ ℕ ↦ f i) h0; simp at this) = i
    then coeff (d + Finsupp.single i 1) F else 0
  refine ⟨q, ?_⟩
  ext d
  rw [map_sum]
  by_cases hd0 : d = 0
  · subst hd0
    rw [coeff_zero_eq_constantCoeff_apply, hF₀]
    symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
  · have hcoeff_X_mul (i : ι) (g : MvPowerSeries ι κ) (e : ι →₀ ℕ) :
        coeff e (MvPowerSeries.X i * g) =
          if Finsupp.single i 1 ≤ e then coeff (e - Finsupp.single i 1) g else 0 := by
      rw [coeff_mul]
      by_cases hle : Finsupp.single i 1 ≤ e
      · rw [ite_eq_left hle]
        have hmem : (Finsupp.single i 1, e - Finsupp.single i 1) ∈ Finset.HasAntidiagonal.antidiagonal e := by
          rw [Finset.HasAntidiagonal.mem_antidiagonal, add_tsub_cancel_of_le hle]
        rw [Finset.sum_eq_single (Finsupp.single i 1, e - Finsupp.single i 1)
          (fun p hp hne ↦ by
            have h1 : p.1 ≠ Finsupp.single i 1 := by
              intro h; apply hne
              have hadd : p.1 + p.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
              rw [h] at hadd
              exact Prod.ext h (by rw [← hadd, add_tsub_cancel_left])
            rw [coeff_X, ite_eq_right h1, zero_mul])
          (fun hnot ↦ absurd hmem hnot), coeff_X, ite_eq_left rfl, one_mul]
      · rw [ite_eq_right hle]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hne : p.1 ≠ Finsupp.single i 1 := by
          intro h; apply hle
          have hadd : p.1 + p.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          rw [h] at hadd; rw [← hadd]; exact le_self_add
        rw [coeff_X, ite_eq_right hne, zero_mul]
    have hterm (i : ι) : coeff d (MvPowerSeries.X i * q i) =
        if pick d hd0 = i then coeff d F else 0 := by
      rw [hcoeff_X_mul i (q i) d]
      by_cases hi : i ∈ d.support
      · have hd_ge : Finsupp.single i 1 ≤ d := by
          intro x; by_cases hxi : x = i
          · subst hxi; simp only [Finsupp.single_eq_same]
            exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
          · simp [Finsupp.single_eq_of_ne hxi]
        rw [ite_eq_left hd_ge]
        have heq_p : (d - Finsupp.single i 1) + Finsupp.single i 1 = d := tsub_add_cancel_of_le hd_ge
        have hne_p : (d - Finsupp.single i 1) + Finsupp.single i 1 ≠ 0 := heq_p.symm ▸ hd0
        change (if pick ((d - Finsupp.single i 1) + Finsupp.single i 1) hne_p = i
          then coeff ((d - Finsupp.single i 1) + Finsupp.single i 1) F else 0) =
          if pick d hd0 = i then coeff d F else 0
        have hpick_eq : ∀ (h : (d - Finsupp.single i 1) + Finsupp.single i 1 ≠ 0),
            pick ((d - Finsupp.single i 1) + Finsupp.single i 1) h = pick d hd0 := fun h ↦ by
          dsimp only [pick]; congr 2; rw [heq_p]
        rw [hpick_eq hne_p, heq_p]
      · have hnot_le : ¬ Finsupp.single i 1 ≤ d := by
          intro hle
          have h1 := hle i
          rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.1 hi] at h1
          omega
        have hneq : pick d hd0 ≠ i := fun h ↦ hi (h ▸ hpick_mem d hd0)
        rw [ite_eq_right hnot_le, ite_eq_right hneq]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Quotient `κ`-algebra isomorphism under strict change of coordinates:**
if `Φ_bar ∘ Ψ_bar = X`, `Ψ_bar ∘ Φ_bar = X`, and `m_bar i = (Φ_bar i).subst (g_bar ∘ Ψ_bar)`,
then `κ[[ι]] ⧸ (g_bar) ≃ₐ[κ] κ[[ι]] ⧸ (m_bar)`. -/
def algEquiv_quotient_of_strictEquiv {κ ι : Type} [CommRing κ] [Fintype ι] [DecidableEq ι]
    (Φ_bar Ψ_bar g_bar m_bar : ι → MvPowerSeries ι κ)
    (hΦ₀ : ∀ i, constantCoeff (Φ_bar i) = 0)
    (hΨ₀ : ∀ i, constantCoeff (Ψ_bar i) = 0)
    (hg₀ : ∀ i, constantCoeff (g_bar i) = 0)
    (hΦΨ : ∀ i, (Φ_bar i).subst Ψ_bar = MvPowerSeries.X i)
    (hΨΦ : ∀ i, (Ψ_bar i).subst Φ_bar = MvPowerSeries.X i)
    (hm : ∀ i, m_bar i = (Φ_bar i).subst (fun j ↦ (g_bar j).subst Ψ_bar)) :
    (MvPowerSeries ι κ ⧸ Ideal.span (Set.range g_bar)) ≃ₐ[κ]
      (MvPowerSeries ι κ ⧸ Ideal.span (Set.range m_bar)) := by
  have hΦ_sub : HasSubst Φ_bar := hasSubst_of_constantCoeff_zero hΦ₀
  have hΨ_sub : HasSubst Ψ_bar := hasSubst_of_constantCoeff_zero hΨ₀
  let e : MvPowerSeries ι κ ≃ₐ[κ] MvPowerSeries ι κ :=
    AlgEquiv.ofAlgHom (substAlgHom hΨ_sub) (substAlgHom hΦ_sub)
      (by
        ext1 f; simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
        rw [subst_comp_subst_apply hΦ_sub hΨ_sub, show (fun i ↦ (Φ_bar i).subst Ψ_bar) = MvPowerSeries.X from
          funext hΦΨ, MvPowerSeries.subst_self, id_eq])
      (by
        ext1 f; simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
        rw [subst_comp_subst_apply hΨ_sub hΦ_sub, show (fun i ↦ (Ψ_bar i).subst Φ_bar) = MvPowerSeries.X from
          funext hΨΦ, MvPowerSeries.subst_self, id_eq])
  let h_bar (j : ι) : MvPowerSeries ι κ := (g_bar j).subst Ψ_bar
  have hh₀ (j : ι) : constantCoeff (h_bar j) = 0 :=
    constantCoeff_subst_eq_zero hΨ_sub hΨ₀ (hg₀ j)
  have hm₀ (i : ι) : constantCoeff (m_bar i) = 0 := by
    rw [hm i]; exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hh₀) hh₀ (hΦ₀ i)
  let Ig := Ideal.span (Set.range g_bar)
  let Im := Ideal.span (Set.range m_bar)
  have hspan_eq : Ideal.span (Set.range h_bar) = Im := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
      obtain ⟨q, hq⟩ := exists_sum_X_mul_of_constantCoeff_eq_zero (Ψ_bar j) (hΨ₀ j)
      have hj_eq : h_bar j = (Ψ_bar j).subst m_bar := by
        rw [show m_bar = fun i ↦ (Φ_bar i).subst h_bar from funext hm,
          ← subst_comp_subst_apply hΦ_sub (hasSubst_of_constantCoeff_zero hh₀), hΨΦ j,
          subst_X (hasSubst_of_constantCoeff_zero hh₀)]
      rw [hj_eq, hq, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hm₀), map_sum]
      refine Ideal.sum_mem _ fun i _ ↦ ?_
      rw [map_mul, coe_substAlgHom (hasSubst_of_constantCoeff_zero hm₀),
        subst_X (hasSubst_of_constantCoeff_zero hm₀)]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      obtain ⟨q, hq⟩ := exists_sum_X_mul_of_constantCoeff_eq_zero (Φ_bar i) (hΦ₀ i)
      rw [hm i, hq, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hh₀), map_sum]
      refine Ideal.sum_mem _ fun j _ ↦ ?_
      rw [map_mul, coe_substAlgHom (hasSubst_of_constantCoeff_zero hh₀),
        subst_X (hasSubst_of_constantCoeff_zero hh₀)]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hle_fwd : Ig ≤ Im.comap e.toAlgHom := by
    rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
    change e (g_bar j) ∈ Im
    rw [← hspan_eq]
    exact Ideal.subset_span ⟨j, by exact (substAlgHom_apply hΨ_sub (g_bar j)).symm⟩
  have hle_bwd : Im ≤ Ig.comap e.symm.toAlgHom := by
    rw [← hspan_eq, Ideal.span_le]; rintro _ ⟨j, rfl⟩
    change e.symm (h_bar j) ∈ Ig
    have heq : e.symm (h_bar j) = g_bar j := by
      have h1 : h_bar j = e (g_bar j) := (substAlgHom_apply hΨ_sub (g_bar j)).symm
      rw [h1, e.symm_apply_apply]
    rw [heq]; exact Ideal.subset_span ⟨j, rfl⟩
  let fwd : (MvPowerSeries ι κ ⧸ Ig) →ₐ[κ] (MvPowerSeries ι κ ⧸ Im) :=
    Ideal.Quotient.liftₐ Ig ((Ideal.Quotient.mkₐ κ Im).comp e.toAlgHom) fun a ha ↦
      (Ideal.Quotient.eq_zero_iff_mem).2 (hle_fwd ha)
  let bwd : (MvPowerSeries ι κ ⧸ Im) →ₐ[κ] (MvPowerSeries ι κ ⧸ Ig) :=
    Ideal.Quotient.liftₐ Im ((Ideal.Quotient.mkₐ κ Ig).comp e.symm.toAlgHom) fun a ha ↦
      (Ideal.Quotient.eq_zero_iff_mem).2 (hle_bwd ha)
  exact AlgEquiv.ofAlgHom fwd bwd
    (by
      apply Ideal.Quotient.algHom_ext; ext1 f
      change Ideal.Quotient.mk Im (e (e.symm f)) = Ideal.Quotient.mk Im f
      rw [e.apply_symm_apply])
    (by
      apply Ideal.Quotient.algHom_ext; ext1 f
      change Ideal.Quotient.mk Ig (e.symm (e f)) = Ideal.Quotient.mk Ig f
      rw [e.symm_apply_apply])

end WeightedOrderMultiplicity

/-! ## 4. Master General-`k` Theorem: `cmField_bounds` from Raw Formal Group & Kernel Finrank -/

section MasterGeneralK

/-- **General-`k` CM Cartier–Dieudonné Theorem (all residue degrees `f_w ≥ 1`, inert & split):**
from ANY raw strict formal group chart `(T, Z_T)` over `ℂ_[p]` on which:
1. `hadd`: addition law is integral (`HasIntegralAddition Z_T`),
2. `hend`: `𝓞 (P.E s)` acts by integral power series on `T`,
3. `hfinrank`: the mod-`𝔪` `[p]`-multiplication quotient `κ[[Φ]] ⧸ ([p]_T mod 𝔪)` is finite-dimensional
   of dimension `≤ p ^ (∑ τ : P.Φ s, cmPredExp (P.E s) p τ)` (= height of the connected formal group `Â`),
4. `hcube`: ternary cube integrality holds on `Z_T`,
5. `hcomp`: algebraic `𝓞 (P.E s)`-endomorphism Picard comparisons hold on `Z_T` (ZERO non-algebraic
   `p`-adic similitude tests!),
6. `hX`: model coordinates `(M.X τ)` are regular in `Z_T`,
7. `h₀`: `‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1`,
deduces **`M.HasCMCartierBounds hu`** (ALL FOUR CLAUSES of `cmField_bounds`)! -/
theorem ThetaModel.HasCMCartierBounds.of_formalGroup_and_kernel_finrank
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (M : ERH.ThetaModel P s)
    {hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1}
    (hp3 : 3 ≤ p)
    (h₀ : ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1)
    -- 1. Raw strict formal group chart `(T, Z_T)` with integral addition law.
    (T Z_T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
    (hT₀ : ∀ τ, constantCoeff (T τ) = 0)
    (hT₁ : ∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (T τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[p]))
    (hZ_T₀ : ∀ τ, constantCoeff (Z_T τ) = 0)
    (hTZ : ∀ τ, (T τ).subst Z_T = MvPowerSeries.X τ)
    (hZT : ∀ τ, (Z_T τ).subst T = MvPowerSeries.X τ)
    (hadd : CubicalMultiplication.HasIntegralAddition (p := p) Z_T)
    -- 2. Integral `𝓞 (P.E s)`-endomorphism action on `T`, and special-fibre `[p]`-kernel finrank bound
    --    over ANY residue field `(κ, res)` of `valRingCp p` (`res x = 0 ↔ ‖x‖ < 1`).
    (hend : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
      ∃ G : MvPowerSeries (P.Φ s) (valRingCp p),
        rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T τ) = (seriesToCp G).subst T)
    (G_p : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
    (hGp : ∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (T τ) = (seriesToCp (G_p τ)).subst T)
    {κ : Type} [Field κ] (res : valRingCp p →+* κ)
    (hres_ker : ∀ x : valRingCp p, res x = 0 ↔ ‖(x : ℂ_[p])‖ < 1)
    [FiniteDimensional κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res))]
    (hfin_le : Module.finrank κ
        (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) ≤
      p ^ (∑ τ : P.Φ s, cmPredExp (P.E s) p τ))
    -- 3. Ternary cube integrality on `Z_T`.
    (hcube : CubicalMultiplication.HasIntegralCube Z_T hZ_T₀ (M.goodPrimeFrame p))
    -- 4. Purely algebraic `𝓞 (P.E s)`-endomorphism Picard comparisons on `Z_T`.
    {r : ℕ} (b : Fin r → 𝓞 (P.E s))
    (hb_span : ∀ β : 𝓞 (P.E s), star β = β → ∃ m : Fin r → ℤ, β = ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i)
    (hcomp : ∀ (α : 𝓞 (P.E s)) (ν N_p : ℕ) (m : Fin r → ℤ),
      α * star α - (ν : 𝓞 (P.E s)) = (p ^ N_p : 𝓞 (P.E s)) * ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i →
      let u := (thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom)
      let L := mvLogOf u
      let L_of (a : 𝓞 (P.E s)) := rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ (a : P.E s))) L
      (expSubst ((2 : ℂ_[p]) • (L_of α - (ν : ℂ_[p]) • L) -
        ((p ^ N_p : ℕ) : ℂ_[p]) • ∑ i : Fin r, (m i : ℂ_[p]) • (L_of (b i + 1) - L_of (b i) - L))).subst Z_T ∈
          seriesToCp.range)
    -- 5. Model coordinates are regular in `Z_T`.
    (hX : ∀ τ, (((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).subst Z_T) ∈ seriesToCp.range) :
    M.HasCMCartierBounds hu := by
  -- Step 1: Place-decomposed, `cmFullTorus`-equivariant strict integral coordinate change `(Φ_dec, Ψ_dec)`.
  obtain ⟨Φ_dec, Ψ_dec, Mp, hΦ₀, hΨ₀, _, _, hΦΨ, hΨΦ, hTdec₀, _, hTdec₁, _, hZTdec,
    hMp_subst, hMp₁, hMp_place, hMp_equiv, hMp_conj⟩ :=
    exists_place_fullTorus_equivariant_chart (E := P.E s) (p := p) (hu := hu) T Z_T hT₀ hT₁ hZ_T₀ hTZ hZT hend
  let T_dec (τ : P.Φ s) := (seriesToCp (Φ_dec τ)).subst T
  let Z_dec (τ : P.Φ s) := (Z_T τ).subst (fun σ ↦ seriesToCp (Ψ_dec σ))
  -- Step 2: Transport special-fibre `[p]`-kernel finrank bound from `G_p` to `Mp`!
  have hGp0 (τ : P.Φ s) : constantCoeff (G_p τ) = 0 := by
    apply Subtype.ext; change constantCoeff (seriesToCp (G_p τ)) = 0
    have h1 := congrArg constantCoeff (hGp τ)
    rw [constantCoeff_rescale_mv, hT₀ τ] at h1
    have h2 := coeff_subst_eq_of_strict (seriesToCp (G_p τ)) T hT₁ 0 (by simp)
    simpa using h2.symm.trans h1.symm
  let hquot_equiv :
      (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) ≃ₐ[κ]
      (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (Mp τ).map res)) := by
    refine algEquiv_quotient_of_strictEquiv
      (fun τ ↦ (Φ_dec τ).map res) (fun τ ↦ (Ψ_dec τ).map res)
      (fun τ ↦ (G_p τ).map res) (fun τ ↦ (Mp τ).map res)
      (fun τ ↦ by rw [constantCoeff_map, hΦ₀ τ, map_zero])
      (fun τ ↦ by rw [constantCoeff_map, hΨ₀ τ, map_zero])
      (fun τ ↦ by rw [constantCoeff_map, hGp0 τ, map_zero])
      (fun τ ↦ by rw [← map_subst (hasSubst_of_constantCoeff_zero hΨ₀), hΦΨ τ, map_X])
      (fun τ ↦ by rw [← map_subst (hasSubst_of_constantCoeff_zero hΦ₀), hΨΦ τ, map_X])
      (fun τ ↦ ?_)
    have hG_sub (σ : P.Φ s) : constantCoeff ((G_p σ).subst Ψ_dec) = 0 :=
      constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hΨ₀) hΨ₀ (hGp0 σ)
    rw [hMp_conj G_p hGp τ, map_subst (hasSubst_of_constantCoeff_zero hG_sub)]
    congr 1; funext σ; exact map_subst (hasSubst_of_constantCoeff_zero hΨ₀) (G_p σ)
  have hMp_fd : FiniteDimensional κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (Mp τ).map res)) :=
    hquot_equiv.toLinearEquiv.finiteDimensional
  have : FiniteDimensional κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (Mp τ).map res)) := hMp_fd
  have hMp_fin_le : Module.finrank κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (Mp τ).map res)) ≤
      p ^ (∑ τ : P.Φ s, cmPredExp (P.E s) p τ) := by
    rw [← hquot_equiv.toLinearEquiv.finrank_eq]; exact hfin_le
  -- Step 3: Weighted-order multiplicity lower bound forces `‖u_τ‖ = 1` for EVERY `τ : P.Φ s`!
  let W_word := cmFieldTorusWord (P.E s) p hu
  let a_wt (τ : P.Φ s) : ℕ := cmRadiusExp (E := P.E s) (p := p) hu τ
  let W₀_wt (τ : P.Φ s) : ℕ := a_wt τ + W_word.radiusDenom p
  have ha_pos (τ : P.Φ s) : 0 < a_wt τ := cmRadiusExp_pos (E := P.E s) (p := p) (hu := hu) τ
  have hden_pos : 0 < W_word.radiusDenom p := W_word.radiusDenom_pos
  have hW₀_pos (τ : P.Φ s) : 0 < W₀_wt τ := Nat.add_pos_left (ha_pos τ) _
  have hprod_W₀ : ∏ τ : P.Φ s, W₀_wt τ = p ^ (∑ τ : P.Φ s, cmPredExp (P.E s) p τ) * ∏ τ : P.Φ s, a_wt τ := by
    have hbal (τ : P.Φ s) : W₀_wt τ = p ^ cmPredExp (P.E s) p τ * a_wt (cmPredMark (P.E s) p τ) :=
      (cmRadiusExp_pred_balance (E := P.E s) (p := p) (hu := hu) τ).symm
    simp_rw [hbal, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Fintype.prod_bijective (cmPredMark (P.E s) p) (cmPredMark_bijective (E := P.E s) (p := p)) _ _
      (fun _ ↦ rfl)
  -- Check weighted order of every nonzero monomial of `(Mp τ).map res`.
  have hMp_bar_ord (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hne : coeff d ((Mp τ).map res) ≠ 0) :
      (d = p ^ cmPredExp (P.E s) p τ • Finsupp.single (cmPredMark (P.E s) p τ) 1 ∧
        ∑ σ : P.Φ s, d σ * a_wt σ = W₀_wt τ) ∨
      W₀_wt τ + W_word.radiusDenom p ≤ ∑ σ : P.Φ s, d σ * a_wt σ := by
    have hc_ne : coeff d (Mp τ) ≠ 0 := fun h0 ↦ hne (by rw [coeff_map, h0, map_zero])
    have hd2 : 2 ≤ d.degree := by
      by_contra hd1; push Not at hd1
      apply hne
      rw [coeff_map, hMp₁ τ d (by omega), map_mul]
      have hres_p : res (p : valRingCp p) = 0 :=
        (hres_ker (p : valRingCp p)).2 (by
          change ‖(p : ℂ_[p])‖ < 1; rw [norm_p_eq_inv]
          exact inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
      rw [hres_p, zero_mul]
    have hchar (η : cmFullTorus (P.E s) p) :
        (∏ σ ∈ d.support, cmFullTorusWeight (E := P.E s) (p := p) hu σ η ^ d σ) =
          cmFullTorusWeight (E := P.E s) (p := p) hu τ η := by
      have heq := congrArg (fun f ↦ (valRingCp p).subtype (coeff d f)) (hMp_equiv η τ)
      simp only [coeff_rescale, coeff_smul, map_mul, Finsupp.prod, map_prod, map_pow] at heq
      have hc_cp : ((coeff d (Mp τ) : valRingCp p) : ℂ_[p]) ≠ 0 := fun h ↦ hc_ne (Subtype.ext h)
      have hmul : (∏ x ∈ d.support, (cmFullTorusWeight (E := P.E s) (p := p) hu x η : ℂ_[p]) ^ d x) *
          ((coeff d (Mp τ) : valRingCp p) : ℂ_[p]) =
          (cmFullTorusWeight (E := P.E s) (p := p) hu τ η : ℂ_[p]) * ((coeff d (Mp τ) : valRingCp p) : ℂ_[p]) := by
        simpa only [Subring.coe_subtype, fullTorusWeightVal_coe] using heq
      have hmul' := mul_right_cancel₀ hc_cp hmul
      apply Units.ext
      rw [← Units.coeHom_apply, map_prod]
      simpa only [map_pow, Units.coeHom_apply] using hmul'
    rcases cmFullTorus_orbit_character_or_add_two_le_radius (E := P.E s) (p := p) (hu := hu) τ d hd2
        (hMp_place τ d hc_ne) hchar with rfl | hge2
    · left; refine ⟨rfl, ?_⟩
      rw [Finset.sum_eq_single (cmPredMark (P.E s) p τ)
        (fun σ _ hne' ↦ by simp [Finsupp.single_eq_of_ne hne'])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      exact cmRadiusExp_pred_balance (E := P.E s) (p := p) (hu := hu) τ
    · right
      have hge2R : ((W₀_wt τ + W_word.radiusDenom p : ℕ) : ℝ) ≤ ((∑ σ : P.Φ s, d σ * a_wt σ : ℕ) : ℝ) := by
        dsimp only [W₀_wt]
        push_cast
        have hsum_eq : ∑ σ : P.Φ s, (d σ : ℝ) * (a_wt σ : ℝ) =
            (W_word.radiusDenom p : ℝ) * ∑ σ ∈ d.support, (d σ : ℝ) * cmRadius (P.E s) p σ := by
          rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ d.support) (fun σ _ hnot ↦ by
            simp [Finsupp.notMem_support_iff.1 hnot])]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [show (a_wt σ : ℝ) = (W_word.radiusDenom p : ℝ) * cmRadius (P.E s) p σ from
            cmRadiusExp_eq_mul_cmRadius (E := P.E s) (p := p) (hu := hu) σ]
          ring
        rw [hsum_eq, show (a_wt τ : ℝ) = (W_word.radiusDenom p : ℝ) * cmRadius (P.E s) p τ from
          cmRadiusExp_eq_mul_cmRadius (E := P.E s) (p := p) (hu := hu) τ]
        have hdenR : (0 : ℝ) < (W_word.radiusDenom p : ℝ) := mod_cast hden_pos
        nlinarith
      exact_mod_cast hge2R
  have hunit (τ₀ : P.Φ s) :
      ‖((coeff (p ^ cmPredExp (P.E s) p τ₀ • Finsupp.single (cmPredMark (P.E s) p τ₀) 1) (Mp τ₀) : valRingCp p) : ℂ_[p])‖ = 1 := by
    by_contra hne1
    have hlt1 : ‖((coeff (p ^ cmPredExp (P.E s) p τ₀ • Finsupp.single (cmPredMark (P.E s) p τ₀) 1) (Mp τ₀) : valRingCp p) : ℂ_[p])‖ < 1 :=
      lt_of_le_of_ne (coeff _ (Mp τ₀)).property hne1
    have hres0 : res (coeff (p ^ cmPredExp (P.E s) p τ₀ • Finsupp.single (cmPredMark (P.E s) p τ₀) 1) (Mp τ₀)) = 0 :=
      (hres_ker _).2 hlt1
    let W_strict (τ : P.Φ s) : ℕ := if τ = τ₀ then W₀_wt τ₀ + W_word.radiusDenom p else W₀_wt τ
    have hW_strict_pos (τ : P.Φ s) : 0 < W_strict τ := by
      dsimp only [W_strict]; split_ifs
      · exact Nat.add_pos_left (hW₀_pos τ₀) _
      · exact hW₀_pos τ
    have hW_strict_ord (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hne : coeff d ((Mp τ).map res) ≠ 0) :
        W_strict τ ≤ ∑ σ : P.Φ s, d σ * a_wt σ := by
      dsimp only [W_strict]
      rcases hMp_bar_ord τ d hne with ⟨rfl, heq⟩ | hge
      · by_cases hτ : τ = τ₀
        · subst hτ; exfalso; apply hne; rw [coeff_map]; exact hres0
        · rw [ite_eq_right hτ, heq]
      · split_ifs
        · subst ‹τ = τ₀›; exact hge
        · exact (Nat.le_add_right _ _).trans hge
    have hbound := prod_le_prod_mul_finrank_of_weightedOrder a_wt W_strict ha_pos hW_strict_pos
      (fun τ ↦ (Mp τ).map res) hW_strict_ord
    have hle_W₀ : ∏ τ : P.Φ s, W_strict τ ≤ ∏ τ : P.Φ s, W₀_wt τ := by
      calc ∏ τ : P.Φ s, W_strict τ
          ≤ (∏ τ : P.Φ s, a_wt τ) * Module.finrank κ
              (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (Mp τ).map res)) := hbound
        _ ≤ (∏ τ : P.Φ s, a_wt τ) * p ^ (∑ τ : P.Φ s, cmPredExp (P.E s) p τ) :=
            Nat.mul_le_mul_left _ hMp_fin_le
        _ = ∏ τ : P.Φ s, W₀_wt τ := by rw [mul_comm, hprod_W₀]
    have hlt_W₀ : ∏ τ : P.Φ s, W₀_wt τ < ∏ τ : P.Φ s, W_strict τ := by
      rw [← Finset.mul_prod_erase Finset.univ W₀_wt (Finset.mem_univ τ₀),
        ← Finset.mul_prod_erase Finset.univ W_strict (Finset.mem_univ τ₀)]
      have herase : ∏ τ ∈ Finset.univ.erase τ₀, W_strict τ = ∏ τ ∈ Finset.univ.erase τ₀, W₀_wt τ :=
        Finset.prod_congr rfl fun τ hτ ↦ by dsimp only [W_strict]; rw [ite_eq_right (Finset.mem_erase.1 hτ).1]
      rw [herase]
      refine Nat.mul_lt_mul_of_pos_right ?_ (Finset.prod_pos fun τ _ ↦ hW₀_pos τ)
      dsimp only [W_strict]; rw [ite_eq_left rfl]; exact Nat.lt_add_of_pos_right hden_pos
    exact not_lt_of_ge hle_W₀ hlt_W₀
  -- Step 4: Construct exact `C : CMCartierParameters (P.E s) p hu` with `C.chartLog = Z_dec`!
  obtain ⟨C, hC_log⟩ := exists_cmCartier_of_unit_predCoeff (E := P.E s) (p := p) (hu := hu)
    T_dec Z_dec Mp hTdec₀ hTdec₁ hZTdec hMp_subst hMp₁ hMp_place hMp_equiv hunit
  -- Step 5: Transport `HasIntegralAddition`, `HasIntegralCube`, `hcomp` (via p-adic Néron-Severi), and `hX` to `Z_dec = C.chartLog`!
  have hΨcp₀ (σ : P.Φ s) : constantCoeff (seriesToCp (Ψ_dec σ)) = 0 := by
    rw [seriesToCp, constantCoeff_map, hΨ₀ σ, map_zero]
  have hΨ_sub : HasSubst (fun σ ↦ seriesToCp (Ψ_dec σ)) := hasSubst_of_constantCoeff_zero hΨcp₀
  have hadd_C : CubicalMultiplication.HasIntegralAddition (p := p) C.chartLog :=
    hasIntegralAddition_of_integralEquiv Z_T C.chartLog Ψ_dec Φ_dec
      hΨ₀ hΦ₀ hΨΦ (fun τ ↦ hC_log τ) hadd
  have hcube_C : CubicalMultiplication.HasIntegralCube C.chartLog C.chartLog_zero (M.goodPrimeFrame p) :=
    hasIntegralCube_of_integralEquiv Z_T C.chartLog hZ_T₀ C.chartLog_zero Ψ_dec hΨ₀
      (fun τ ↦ hC_log τ) (M.goodPrimeFrame p) hcube
  have hsubst_trans (F : MvPowerSeries (P.Φ s) ℂ_[p]) (hF : F.subst Z_T ∈ seriesToCp.range) :
      F.subst C.chartLog ∈ seriesToCp.range := by
    obtain ⟨G, hG⟩ := hF
    refine ⟨G.subst Ψ_dec, ?_⟩
    rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hΨ₀), hG,
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ_T₀) hΨ_sub]
    congr 1; funext τ; exact (hC_log τ).symm
  have hsim_C (γ : cmSimilitudeTorus (P.E s) p hu) :
      (cmLieSimQuotient (P.E s) p hu (M.goodPrimeFrame p).val γ).subst C.chartLog ∈ seriesToCp.range := by
    have hval : (M.goodPrimeFrame p).val = (thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom) :=
      IsUnit.unit_spec _
    rw [hval]
    have h0_u : constantCoeff ((thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom)) = 1 := by
      rw [constantCoeff_map, constantCoeff_thetaModelNormU, map_one]
    exact cmLieSimQuotient_subst_mem_of_endomorphism_comparisons (E := P.E s) (p := p) hu hp3
      C.chartLog C.chartLog_zero _ h0_u b hb_span
      (fun α ν N_p m hrel ↦ hsubst_trans _ (hcomp α ν N_p m hrel)) γ
  have hX_C (τ : P.Φ s) :
      (((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).subst C.chartLog) ∈ seriesToCp.range :=
    hsubst_trans _ (hX τ)
  exact ThetaModel.HasCMCartierBounds.of_cubicalChart M hp3 ⟨C, hadd_C, hcube_C, hsim_C, hX_C⟩ h₀

end MasterGeneralK

end ERH.CMDieudonne
