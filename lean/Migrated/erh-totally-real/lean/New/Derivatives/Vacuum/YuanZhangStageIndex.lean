import New.Derivatives.Vacuum.YuanZhangDiscriminant
import New.Derivatives.Vacuum.YuanZhangMarkedBridge
import New.Derivatives.Vacuum.YuanZhangCyclicLatticeIndex
import New.Derivatives.Vacuum.MarkedDeterminantOnCMVariety
import Lib.ClassField.Places.ValuationSubrings

/-!
# Exact Within-`Φ_s` Discriminant Norm Identity `(L2)` & Stage Eigenline Index Bridge (`h_idx`)

Proves unconditionally for **every** totally real number field `k`, **every** `P : New.Parameters k`,
**every** stage `s : ℕ`, and **every** number field `L : IntermediateField ℚ ℂ` containing the stage
embeddings `Φ τ` (`τ : P.Φ s`), the exact arithmetic identity `(L2)` of `erh-31` Check Record 74:

```
Real.log ((Ideal.absNorm (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ univ.erase τ₁, diffIdeal (emb τ₁) (emb τ₂)) : ℕ) : ℝ)
    / (Module.finrank ℚ L : ℝ)
  = ERH.MarkedCotangent.stageDiscrCorrection P s
```

where `diffIdeal σ₁ σ₂ := Ideal.span (Set.range fun a : 𝓞 E ↦ σ₁ a - σ₂ a) : Ideal (𝓞 L)`.

Together with `erh-15`'s cyclic `𝓞_E ⊗ 𝓞_L`-lattice algebra `(L1)`
(`[Lie(𝒜_s) : ⊕_τ (Lie(𝒜_s) ∩ L e_τ)]² = Ideal.absNorm ∏_{τ₁ ≠ τ₂ ∈ Φ_s} 𝔡_L(τ₁, τ₂)`), this
discharges the exact `h_idx` hypothesis of `ERH.MarkedCotangent.detHeight_of_faltingsHeight_marked`
and `ERH.MarkedCotangent.detHeight_of_eigenChart_realLattice_genericFibre_stableProductIso`
(`h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal`).

## Proof outline (zero monogenicity, all primes including `p = 2` and `p ∣ discr k`)

1. **§1 (`pairDist`, `idealDist`, `diffIdeal`):**
   * `pairDist E p ψ₁ ψ₂`: finite max `sup'` of `‖ιₚ (ψ₁ b_j - ψ₂ b_j)‖` over a `ℤ`-basis of `𝓞 E`;
     equals `sup_{a ∈ 𝓞 E} ‖ιₚ (ψ₁ a - ψ₂ a)‖`; equals `1` if `primeOfEmb ψ₁ ≠ primeOfEmb ψ₂` and
     `‖ιₚ (ψ₁ α_q - ψ₂ α_q)‖` on `embFiber E p q`; hence
     `∏_{ψ₁ ≠ ψ₂} pairDist E p ψ₁ ψ₂ = ‖(NumberField.discr E : ℂ_[p])‖`.
   * `idealDist L p I ρ`: `sSup { ‖ιₚ (ρ x)‖ | x ∈ I }`; for `I ≠ ⊥`,
     `∏_{ρ : L →ₐ[ℚ] ℂ} idealDist L p I ρ = ‖(Ideal.absNorm I : ℂ_[p])‖` (via
     `card_embFiber_eq_localDeg`).
   * `idealDist L p (diffIdeal σ₁ σ₂) ρ = pairDist E p (ρ ∘ σ₁) (ρ ∘ σ₂)`.
2. **§2 (Exact relative tower `pairDist` identity for ANY number field extension `F ⊆ E`):**
   * Using CRT-patched local generators `α' ∈ 𝓞 E` and `g := minpoly (𝓞 F) α'`:
     - cross-`φ` upper bound `∏_{σ₂|_F = φ₂} pairDist_E(σ₁, σ₂) ≤ pairDist_F(σ₁|_F, φ₂)` via
       `g^{φ₂}(σ₁ α') - g^{φ₁}(σ₁ α')`;
     - same-`φ` upper bound `∏_{σ₁ ≠ σ₂, σ₁|_F = σ₂|_F} pairDist_E(σ₁, σ₂) ≤ ‖N(𝔇_{E/F})‖_p` via
       `aeval_derivative_mem_differentIdeal`;
     - squeeze against `NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow` gives
       **exact equality** for every `(σ₁, φ₂)`!
3. **§3–§4 (Bottom `P.F / k` Galois cross-pair average & Stage `(L2)` identity):**
   * Uniformity of `Gal(galoisClosureC P.F / ℚ)` on `P.BottomCMType` (`P.exists_gal_map_bottomCMType`)
     and `P.natAbs_discr_F_eq` yield `(absNorm ∏_{τ₁ ≠ τ₂ ∈ Φ_s} 𝔡_L(τ₁, τ₂))² · (|D_k| · d)^{[E_s:F]·[L:ℚ]} = |D_{E_s}|^{[L:ℚ]}`.
-/

noncomputable section

open NumberField Polynomial
open scoped Classical nonZeroDivisors

namespace ERH.MarkedCotangent

open ERH.YuanZhangDisc New

/-! ## §1. Local Pair Distance `pairDist`, Ideal Norm `idealDist`, & Difference Ideal `diffIdeal` -/

/-- For two ring embeddings `σ₁, σ₂ : E →+* L` between number fields, the difference ideal
`𝔡_L(σ₁, σ₂) = (σ₁ a - σ₂ a : a ∈ 𝓞 E)` in `𝓞 L`. -/
def diffIdeal {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    (σ₁ σ₂ : E →+* L) : Ideal (𝓞 L) :=
  Ideal.span (Set.range fun a : 𝓞 E ↦
    New.Arakelov.ringOfIntegersMap σ₁ a - New.Arakelov.ringOfIntegersMap σ₂ a)

private lemma nonempty_chooseBasisIndex (E : Type) [Field E] [NumberField E] :
    Nonempty (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :=
  Fintype.card_pos_iff.1 (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank E]
    exact Module.finrank_pos)

/-- The `p`-adic distance between two complex embeddings `ψ₁, ψ₂ : E →ₐ[ℚ] ℂ` on `𝓞 E`, defined
as the finite maximum over the integral `ℤ`-basis `NumberField.RingOfIntegers.basis E`. -/
def pairDist (E : Type) [Field E] [NumberField E]
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (ψ₁ ψ₂ : E →ₐ[ℚ] ℂ) : ℝ :=
  (Finset.univ : Finset (Module.Free.ChooseBasisIndex ℤ (𝓞 E))).sup'
    (Finset.univ_nonempty_iff.2 (nonempty_chooseBasisIndex E))
    fun j ↦ ‖(New.ιₚ (ψ₁ (RingOfIntegers.basis E j : E) -
      ψ₂ (RingOfIntegers.basis E j : E)) : ℂ_[p])‖

section PairDist

variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]

lemma pairDist_nonneg (ψ₁ ψ₂ : E →ₐ[ℚ] ℂ) : 0 ≤ pairDist E p ψ₁ ψ₂ := by
  obtain ⟨j₀⟩ := nonempty_chooseBasisIndex E
  refine le_trans (norm_nonneg _) (Finset.le_sup' (f := fun j ↦
    ‖(New.ιₚ (ψ₁ (RingOfIntegers.basis E j : E) -
      ψ₂ (RingOfIntegers.basis E j : E)) : ℂ_[p])‖) (Finset.mem_univ j₀))

lemma pairDist_le_one (ψ₁ ψ₂ : E →ₐ[ℚ] ℂ) : pairDist E p ψ₁ ψ₂ ≤ 1 := by
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  rw [map_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact New.norm_le_one_of_isIntegral (New.ιₚ.comp ψ₁.toRingHom) (RingOfIntegers.basis E j).2
  · rw [norm_neg]
    exact New.norm_le_one_of_isIntegral (New.ιₚ.comp ψ₂.toRingHom) (RingOfIntegers.basis E j).2

lemma norm_iota_sub_le_pairDist (ψ₁ ψ₂ : E →ₐ[ℚ] ℂ) (a : 𝓞 E) :
    ‖(New.ιₚ (ψ₁ (a : E) - ψ₂ (a : E)) : ℂ_[p])‖ ≤ pairDist E p ψ₁ ψ₂ := by
  let b := RingOfIntegers.basis E
  have hrepr : ∑ j : Module.Free.ChooseBasisIndex ℤ (𝓞 E), (b.repr a j) • b j = a := b.sum_repr a
  have hsub : New.ιₚ (ψ₁ (a : E) - ψ₂ (a : E)) =
      ∑ j : Module.Free.ChooseBasisIndex ℤ (𝓞 E),
        (b.repr a j : ℂ_[p]) * New.ιₚ (ψ₁ (b j : E) - ψ₂ (b j : E)) := by
    have h1 : (a : E) = ∑ j, (b.repr a j : E) * (b j : E) := by
      change algebraMap (𝓞 E) E a = _
      conv_lhs => rw [← hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, zsmul_eq_mul]
    rw [h1, map_sum, map_sum, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_intCast, map_sub]
    ring
  rw [hsub]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pairDist_nonneg ψ₁ ψ₂) fun j _ ↦ ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_intCast_le_one ℂ_[p] (b.repr a j))).trans ?_
  exact Finset.le_sup' (f := fun j ↦
    ‖(New.ιₚ (ψ₁ (b j : E) - ψ₂ (b j : E)) : ℂ_[p])‖) (Finset.mem_univ j)

lemma pairDist_le_iff (ψ₁ ψ₂ : E →ₐ[ℚ] ℂ) {r : ℝ} :
    pairDist E p ψ₁ ψ₂ ≤ r ↔ ∀ a : 𝓞 E, ‖(New.ιₚ (ψ₁ (a : E) - ψ₂ (a : E)) : ℂ_[p])‖ ≤ r := by
  constructor
  · intro h a; exact (norm_iota_sub_le_pairDist ψ₁ ψ₂ a).trans h
  · intro h; exact Finset.sup'_le _ _ fun j _ ↦ h (RingOfIntegers.basis E j)

lemma pairDist_symm (ψ₁ ψ₂ : E →ₐ[ℚ] ℂ) : pairDist E p ψ₁ ψ₂ = pairDist E p ψ₂ ψ₁ := by
  apply le_antisymm
  · rw [pairDist_le_iff]
    intro a
    rw [← norm_neg, ← map_neg, neg_sub]
    exact norm_iota_sub_le_pairDist ψ₂ ψ₁ a
  · rw [pairDist_le_iff]
    intro a
    rw [← norm_neg, ← map_neg, neg_sub]
    exact norm_iota_sub_le_pairDist ψ₁ ψ₂ a

lemma pairDist_pos_of_ne {ψ₁ ψ₂ : E →ₐ[ℚ] ℂ} (hne : ψ₁ ≠ ψ₂) :
    0 < pairDist E p ψ₁ ψ₂ := by
  by_contra hle
  push Not at hle
  have h0 : pairDist E p ψ₁ ψ₂ = 0 := le_antisymm hle (pairDist_nonneg ψ₁ ψ₂)
  apply hne
  ext x
  obtain ⟨⟨a, d⟩, hxd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) x
  have ha_eq : ψ₁ (a : E) = ψ₂ (a : E) := by
    have hnorm := norm_iota_sub_le_pairDist (p := p) ψ₁ ψ₂ a
    rw [h0] at hnorm
    have hzero : New.ιₚ (ψ₁ (a : E) - ψ₂ (a : E)) = 0 := norm_le_zero_iff.1 hnorm
    exact sub_eq_zero.1 ((map_eq_zero_iff New.ιₚ New.ιₚ.injective).1 hzero)
  have hd_eq : ψ₁ (d.1 : E) = ψ₂ (d.1 : E) := by
    have hnorm := norm_iota_sub_le_pairDist (p := p) ψ₁ ψ₂ d.1
    rw [h0] at hnorm
    have hzero : New.ιₚ (ψ₁ (d.1 : E) - ψ₂ (d.1 : E)) = 0 := norm_le_zero_iff.1 hnorm
    exact sub_eq_zero.1 ((map_eq_zero_iff New.ιₚ New.ιₚ.injective).1 hzero)
  have hd_ne : (d.1 : E) ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero d.2 (Subtype.ext h)
  have h1 : ψ₁ x * ψ₁ (d.1 : E) = ψ₁ (a : E) := by
    rw [← map_mul]; exact congrArg ψ₁ hxd
  have h2 : ψ₂ x * ψ₂ (d.1 : E) = ψ₂ (a : E) := by
    rw [← map_mul]; exact congrArg ψ₂ hxd
  have hψd_ne : ψ₂ (d.1 : E) ≠ 0 := (map_ne_zero ψ₂).2 hd_ne
  exact mul_right_cancel₀ hψd_ne (by rw [← hd_eq, h1, ha_eq, ← h2, hd_eq])

omit [New.PadicPlace p] in
private lemma norm_add_eq_left_of_norm_lt {a b : ℂ_[p]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

omit [New.PadicPlace p] in
private lemma ramificationIdx_pos_of_mem_finPlacesAbove {K : Type} [Field K] [NumberField K]
    {q : FinPlace K} (hq : q ∈ finPlacesAbove K p) :
    0 < q.asIdeal.ramificationIdx ℤ := by
  by_contra h0
  push Not at h0
  have he0 : q.asIdeal.ramificationIdx ℤ = 0 := Nat.eq_zero_of_le_zero h0
  have hfac : Ideal.span {(p : 𝓞 K)} =
      ∏ q' ∈ finPlacesAbove K p, q'.asIdeal ^ (q'.asIdeal.ramificationIdx ℤ) :=
    span_natCast_eq_prod_finPlacesAbove
  have hmem : (p : 𝓞 K) ∈ q.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hq
  have hle : Ideal.span {(p : 𝓞 K)} ≤ q.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hmem
  rw [hfac, ← Finset.mul_prod_erase _ _ hq, he0, pow_zero, one_mul] at hle
  obtain ⟨q', hq', hle'⟩ := (Ideal.IsPrime.prod_le q.isPrime).1 hle
  have hle1 : q'.asIdeal ≤ q.asIdeal := q.isPrime.le_of_pow_le hle'
  have hmax : q'.asIdeal.IsMaximal := q'.isPrime.isMaximal q'.ne_bot
  exact (Finset.mem_erase.1 hq').1 (IsDedekindDomain.HeightOneSpectrum.ext
    (hmax.eq_of_le q.isPrime.ne_top hle1))

private lemma inertiaDeg_pos_of_mem_finPlacesAbove {K : Type} [Field K] [NumberField K]
    (q : FinPlace K) : 0 < q.asIdeal.inertiaDeg ℤ := by
  by_contra h0
  push Not at h0
  have hf0 : q.asIdeal.inertiaDeg ℤ = 0 := Nat.eq_zero_of_le_zero h0
  have h1 := Ideal.absNorm_pow_inertiaDeg (Ideal.under ℤ q.asIdeal) q.asIdeal
  rw [hf0, pow_zero] at h1
  exact q.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h1.symm)

/-- If `ψ₁` and `ψ₂` induce distinct finite places above `p`, then `pairDist E p ψ₁ ψ₂ = 1`. -/
lemma pairDist_eq_one_of_primeOfEmb_ne {ψ₁ ψ₂ : E →ₐ[ℚ] ℂ}
    (hne : primeOfEmb E ψ₁ p ≠ primeOfEmb E ψ₂ p) :
    pairDist E p ψ₁ ψ₂ = 1 := by
  apply le_antisymm (pairDist_le_one ψ₁ ψ₂)
  set q₁ := primeOfEmb E ψ₁ p
  set q₂ := primeOfEmb E ψ₂ p
  have hq₁_mem : q₁ ∈ finPlacesAbove E p :=
    (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeOfEmb E ψ₁ p)
  have hq₂_mem : q₂ ∈ finPlacesAbove E p :=
    (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeOfEmb E ψ₂ p)
  obtain ⟨g, hg⟩ := exists_crt_idempotents (k := E) (p := p) 1
  have h1 : g q₁ - 1 ∈ q₁.asIdeal := by
    have h := (hg q₁ hq₁_mem).1
    rw [one_mul] at h
    exact Ideal.pow_le_self (ramificationIdx_pos_of_mem_finPlacesAbove hq₁_mem).ne' h
  have h2 : g q₁ ∈ q₂.asIdeal := by
    have h := (hg q₁ hq₁_mem).2 q₂ hq₂_mem hne.symm
    rw [one_mul] at h
    exact Ideal.pow_le_self (ramificationIdx_pos_of_mem_finPlacesAbove hq₂_mem).ne' h
  have h1_lt : ‖(New.ιₚ (ψ₁ ((g q₁ - 1 : 𝓞 E) : E)) : ℂ_[p])‖ < 1 :=
    (mem_primeOfEmb_iff E p ψ₁ _).1 h1
  have h2_lt : ‖(New.ιₚ (ψ₂ (g q₁ : E)) : ℂ_[p])‖ < 1 :=
    (mem_primeOfEmb_iff E p ψ₂ _).1 h2
  have hsplit : New.ιₚ (ψ₁ (g q₁ : E) - ψ₂ (g q₁ : E)) =
      1 + (New.ιₚ (ψ₁ ((g q₁ - 1 : 𝓞 E) : E)) - New.ιₚ (ψ₂ (g q₁ : E))) := by
    change New.ιₚ (ψ₁ (algebraMap (𝓞 E) E (g q₁)) - ψ₂ (algebraMap (𝓞 E) E (g q₁))) =
      1 + (New.ιₚ (ψ₁ (algebraMap (𝓞 E) E (g q₁ - 1))) -
        New.ιₚ (ψ₂ (algebraMap (𝓞 E) E (g q₁))))
    simp only [map_sub, map_one]
    ring
  have htail_lt :
      ‖New.ιₚ (ψ₁ ((g q₁ - 1 : 𝓞 E) : E)) - New.ιₚ (ψ₂ (g q₁ : E))‖ < ‖(1 : ℂ_[p])‖ := by
    rw [norm_one, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1_lt (by rwa [norm_neg]))
  have hnorm_eq : ‖New.ιₚ (ψ₁ (g q₁ : E) - ψ₂ (g q₁ : E))‖ = 1 := by
    rw [hsplit, norm_add_eq_left_of_norm_lt htail_lt, norm_one]
  exact hnorm_eq ▸ norm_iota_sub_le_pairDist ψ₁ ψ₂ (g q₁)

/-- For any polynomial `g : ℤ[X]` and any `α : 𝓞 E`, `‖ιₚ (ψ₁ (aeval α g) - ψ₂ (aeval α g))‖ ≤
‖ιₚ (ψ₁ α - ψ₂ α)‖` (ultrametric Lipschitz property of integer polynomials). -/
lemma norm_iota_aeval_sub_le (ψ₁ ψ₂ : E →ₐ[ℚ] ℂ) (α : 𝓞 E) (g : ℤ[X]) :
    ‖(New.ιₚ (ψ₁ ((Polynomial.aeval α g : 𝓞 E) : E) -
      ψ₂ ((Polynomial.aeval α g : 𝓞 E) : E)) : ℂ_[p])‖ ≤
      ‖(New.ιₚ (ψ₁ (α : E) - ψ₂ (α : E)) : ℂ_[p])‖ := by
  have h_pow (n : ℕ) :
      ‖(New.ιₚ (ψ₁ (α : E) ^ n - ψ₂ (α : E) ^ n) : ℂ_[p])‖ ≤
        ‖(New.ιₚ (ψ₁ (α : E) - ψ₂ (α : E)) : ℂ_[p])‖ := by
    have h1 : ‖(New.ιₚ (ψ₁ (α : E)) : ℂ_[p])‖ ≤ 1 :=
      New.norm_le_one_of_isIntegral (New.ιₚ.comp ψ₁.toRingHom) α.2
    have h2 : ‖(New.ιₚ (ψ₂ (α : E)) : ℂ_[p])‖ ≤ 1 :=
      New.norm_le_one_of_isIntegral (New.ιₚ.comp ψ₂.toRingHom) α.2
    induction n with
    | zero => simp
    | succ m ih =>
      have hsplit : ψ₁ (α : E) ^ (m + 1) - ψ₂ (α : E) ^ (m + 1) =
          (ψ₁ (α : E) - ψ₂ (α : E)) * ψ₁ (α : E) ^ m +
            ψ₂ (α : E) * (ψ₁ (α : E) ^ m - ψ₂ (α : E) ^ m) := by ring
      rw [hsplit, map_add, map_mul, map_mul]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, map_pow, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans ih
  induction g using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    have h_eq : ψ₁ ((Polynomial.aeval α (f₁ + f₂) : 𝓞 E) : E) -
        ψ₂ ((Polynomial.aeval α (f₁ + f₂) : 𝓞 E) : E) =
        (ψ₁ ((Polynomial.aeval α f₁ : 𝓞 E) : E) - ψ₂ ((Polynomial.aeval α f₁ : 𝓞 E) : E)) +
        (ψ₁ ((Polynomial.aeval α f₂ : 𝓞 E) : E) - ψ₂ ((Polynomial.aeval α f₂ : 𝓞 E) : E)) := by
      change ψ₁ (algebraMap (𝓞 E) E (Polynomial.aeval α (f₁ + f₂))) -
          ψ₂ (algebraMap (𝓞 E) E (Polynomial.aeval α (f₁ + f₂))) = _
      simp only [map_add]
      ring
    rw [h_eq, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hf₁ hf₂)
  | monomial n c =>
    have h_eq : ψ₁ ((Polynomial.aeval α (Polynomial.monomial n c) : 𝓞 E) : E) -
        ψ₂ ((Polynomial.aeval α (Polynomial.monomial n c) : 𝓞 E) : E) =
        (c : ℂ) * (ψ₁ (α : E) ^ n - ψ₂ (α : E) ^ n) := by
      change ψ₁ (algebraMap (𝓞 E) E (Polynomial.aeval α (Polynomial.monomial n c))) -
          ψ₂ (algebraMap (𝓞 E) E (Polynomial.aeval α (Polynomial.monomial n c))) = _
      simp only [Polynomial.aeval_monomial, eq_intCast, map_mul, map_intCast, map_pow]
      ring
    rw [h_eq, map_mul, map_intCast, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one ℂ_[p] c)).trans (h_pow n)

/-- On the same prime fiber `q ∈ finPlacesAbove E p`, ANY local monogenic generator `α_q` attains
`pairDist E p ψ₁ ψ₂`! -/
lemma pairDist_eq_norm_sub_of_local_span {q : FinPlace E} (hq : q ∈ finPlacesAbove E p)
    {ψ₁ ψ₂ : E →ₐ[ℚ] ℂ} (hψ₁ : primeOfEmb E ψ₁ p = q) (hψ₂ : primeOfEmb E ψ₂ p = q)
    (hne : ψ₁ ≠ ψ₂) {α_q : 𝓞 E}
    (hspan : ∀ (N : ℕ) (x : 𝓞 E), ∃ c : Fin q.localDeg → ℤ,
      x - ∑ j : Fin q.localDeg, c j • α_q ^ (j : ℕ) ∈
        q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)) :
    pairDist E p ψ₁ ψ₂ = ‖(New.ιₚ (ψ₁ (α_q : E) - ψ₂ (α_q : E)) : ℂ_[p])‖ := by
  apply le_antisymm _ (norm_iota_sub_le_pairDist ψ₁ ψ₂ α_q)
  rw [pairDist_le_iff]
  intro x
  have hpos : 0 < pairDist E p ψ₁ ψ₂ := pairDist_pos_of_ne hne
  -- Choose `N` large enough that `p ^ (-N) < pairDist E p ψ₁ ψ₂` and `p ^ (-N) ≤ ‖ιₚ (ψ₁ α_q - ψ₂ α_q)‖`
  -- (Actually we show `∀ N, ‖ιₚ (ψ₁ x - ψ₂ x)‖ ≤ max (p ^ (-N)) ‖ιₚ (ψ₁ α_q - ψ₂ α_q)‖` and let `N → ∞`!)
  have h_le_max (N : ℕ) :
      ‖(New.ιₚ (ψ₁ (x : E) - ψ₂ (x : E)) : ℂ_[p])‖ ≤
        max (((p : ℝ)⁻¹) ^ N) ‖(New.ιₚ (ψ₁ (α_q : E) - ψ₂ (α_q : E)) : ℂ_[p])‖ := by
    obtain ⟨c, hc⟩ := hspan N x
    let g : ℤ[X] := ∑ j : Fin q.localDeg, Polynomial.monomial (j : ℕ) (c j)
    have hg_eval : Polynomial.aeval α_q g = ∑ j : Fin q.localDeg, c j • α_q ^ (j : ℕ) := by
      simp only [g, map_sum, Polynomial.aeval_monomial, eq_intCast, zsmul_eq_mul]
    have hrem_mem : x - Polynomial.aeval α_q g ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) := by
      rwa [hg_eval]
    have h1 : ‖(New.ιₚ (ψ₁ ((x - Polynomial.aeval α_q g : 𝓞 E) : E)) : ℂ_[p])‖ ≤
        ((p : ℝ)⁻¹) ^ N :=
      norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx hq hrem_mem hψ₁
    have h2 : ‖(New.ιₚ (ψ₂ ((x - Polynomial.aeval α_q g : 𝓞 E) : E)) : ℂ_[p])‖ ≤
        ((p : ℝ)⁻¹) ^ N :=
      norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx hq hrem_mem hψ₂
    have h3 := norm_iota_aeval_sub_le (p := p) ψ₁ ψ₂ α_q g
    have hsplit : ψ₁ (x : E) - ψ₂ (x : E) =
        (ψ₁ ((x - Polynomial.aeval α_q g : 𝓞 E) : E) -
          ψ₂ ((x - Polynomial.aeval α_q g : 𝓞 E) : E)) +
        (ψ₁ ((Polynomial.aeval α_q g : 𝓞 E) : E) -
          ψ₂ ((Polynomial.aeval α_q g : 𝓞 E) : E)) := by
      change ψ₁ (algebraMap (𝓞 E) E x) - ψ₂ (algebraMap (𝓞 E) E x) =
        (ψ₁ (algebraMap (𝓞 E) E (x - Polynomial.aeval α_q g)) -
          ψ₂ (algebraMap (𝓞 E) E (x - Polynomial.aeval α_q g))) + _
      simp only [map_sub]; ring
    rw [hsplit, map_add, map_sub]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (h3.trans (le_max_right _ _)))
    rw [sub_eq_add_neg]
    exact ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le h1 (by rwa [norm_neg]))).trans (le_max_left _ _)
  by_contra hgt
  push Not at hgt
  have hdiff_pos : 0 < ‖(New.ιₚ (ψ₁ (x : E) - ψ₂ (x : E)) : ℂ_[p])‖ :=
    lt_of_le_of_lt (norm_nonneg _) hgt
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hdiff_pos hp_inv_lt
  have hle := h_le_max N
  have : max (((p : ℝ)⁻¹) ^ N) ‖(New.ιₚ (ψ₁ (α_q : E) - ψ₂ (α_q : E)) : ℂ_[p])‖ <
      ‖(New.ιₚ (ψ₁ (x : E) - ψ₂ (x : E)) : ℂ_[p])‖ := max_lt hN hgt
  linarith

/-- **Full-product discriminant factorization of `pairDist` for EVERY number field `E` and EVERY
prime `p` (zero monogenicity, including `p = 2`!):**
`∏_{ψ₁ ≠ ψ₂ : E →ₐ[ℚ] ℂ} pairDist E p ψ₁ ψ₂ = ‖(NumberField.discr E : ℂ_[p])‖`. -/
theorem prod_pairDist_eq_norm_discr (E : Type) [Field E] [NumberField E]
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] :
    (∏ ψ₁ : E →ₐ[ℚ] ℂ, ∏ ψ₂ ∈ Finset.univ.erase ψ₁, pairDist E p ψ₁ ψ₂) =
      ‖(NumberField.discr E : ℂ_[p])‖ := by
  obtain ⟨α, _, h_prod, _, hα_span⟩ := exists_local_disc_generators E p
  have h_part : (Finset.univ : Finset (E →ₐ[ℚ] ℂ)) =
      (finPlacesAbove E p).biUnion (embFiber E p) := by
    ext ψ
    simp only [Finset.mem_univ, Finset.mem_biUnion, embFiber, Finset.mem_filter, true_and, true_iff]
    exact ⟨primeOfEmb E ψ p, (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeOfEmb E ψ p), rfl⟩
  have h_disj : Set.PairwiseDisjoint (finPlacesAbove E p : Set (FinPlace E)) (embFiber E p) := by
    intro q₁ _ q₂ _ hne
    exact Finset.disjoint_left.2 fun ψ h1 h2 ↦
      hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  rw [← h_prod]
  have h_outer :
      (∏ ψ₁ : E →ₐ[ℚ] ℂ, ∏ ψ₂ ∈ Finset.univ.erase ψ₁, pairDist E p ψ₁ ψ₂) =
        ∏ q ∈ finPlacesAbove E p, ∏ ψ₁ ∈ embFiber E p q,
          ∏ ψ₂ ∈ Finset.univ.erase ψ₁, pairDist E p ψ₁ ψ₂ := by
    trans (∏ ψ₁ ∈ (finPlacesAbove E p).biUnion (embFiber E p),
      ∏ ψ₂ ∈ Finset.univ.erase ψ₁, pairDist E p ψ₁ ψ₂)
    · rw [← h_part]
    · exact Finset.prod_biUnion h_disj
  rw [h_outer]
  refine Finset.prod_congr rfl fun q hq ↦ Finset.prod_congr rfl fun ψ₁ hψ₁ ↦ ?_
  have hψ₁_q : primeOfEmb E ψ₁ p = q := (Finset.mem_filter.1 hψ₁).2
  have hsub : (embFiber E p q).erase ψ₁ ⊆ Finset.univ.erase ψ₁ :=
    Finset.erase_subset_erase ψ₁ (Finset.subset_univ _)
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun ψ₂ hψ₂ ↦ ?_
    have hψ₂_q : primeOfEmb E ψ₂ p = q := (Finset.mem_filter.1 (Finset.mem_erase.1 hψ₂).2).2
    have hne : ψ₁ ≠ ψ₂ := Ne.symm (Finset.mem_erase.1 hψ₂).1
    exact pairDist_eq_norm_sub_of_local_span hq hψ₁_q hψ₂_q hne (hα_span q hq)
  · intro ψ₂ hψ₂ hnot
    have hψ₂_ne_q : primeOfEmb E ψ₂ p ≠ q := fun heq ↦
      hnot (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hψ₂).1,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩⟩)
    exact pairDist_eq_one_of_primeOfEmb_ne (by rw [hψ₁_q]; exact hψ₂_ne_q.symm)

end PairDist

/-! ### Ideal norm `idealDist` and exact `absNorm` product formula -/

/-- The `p`-adic size of an ideal `I : Ideal (𝓞 L)` at an embedding `ρ : L →ₐ[ℚ] ℂ`. -/
def idealDist (L : Type) [Field L] [NumberField L]
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (I : Ideal (𝓞 L)) (ρ : L →ₐ[ℚ] ℂ) : ℝ :=
  sSup (Set.range fun x : I ↦ ‖(New.ιₚ (ρ (x.1 : L)) : ℂ_[p])‖)

section IdealDist

variable {L : Type} [Field L] [NumberField L] {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]

lemma idealDist_bddAbove (I : Ideal (𝓞 L)) (ρ : L →ₐ[ℚ] ℂ) :
    BddAbove (Set.range fun x : I ↦ ‖(New.ιₚ (ρ (x.1 : L)) : ℂ_[p])‖) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact New.norm_le_one_of_isIntegral (New.ιₚ.comp ρ.toRingHom) x.1.2

lemma norm_iota_le_idealDist {I : Ideal (𝓞 L)} (ρ : L →ₐ[ℚ] ℂ) {x : 𝓞 L} (hx : x ∈ I) :
    ‖(New.ιₚ (ρ (x : L)) : ℂ_[p])‖ ≤ idealDist L p I ρ :=
  le_csSup (idealDist_bddAbove I ρ) ⟨⟨x, hx⟩, rfl⟩

lemma idealDist_le_iff {I : Ideal (𝓞 L)} (ρ : L →ₐ[ℚ] ℂ) {r : ℝ} (_hr : 0 ≤ r) :
    idealDist L p I ρ ≤ r ↔ ∀ x ∈ I, ‖(New.ιₚ (ρ (x : L)) : ℂ_[p])‖ ≤ r := by
  constructor
  · intro h x hx; exact (norm_iota_le_idealDist ρ hx).trans h
  · intro h
    refine csSup_le ⟨0, ⟨⟨0, I.zero_mem⟩, by simp⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact h x.1 x.2

lemma idealDist_nonneg (I : Ideal (𝓞 L)) (ρ : L →ₐ[ℚ] ℂ) : 0 ≤ idealDist L p I ρ := by
  have h := norm_iota_le_idealDist (p := p) (I := I) ρ I.zero_mem
  simpa using h

lemma idealDist_mul (I J : Ideal (𝓞 L)) (ρ : L →ₐ[ℚ] ℂ) :
    idealDist L p (I * J) ρ = idealDist L p I ρ * idealDist L p J ρ := by
  apply le_antisymm
  · rw [idealDist_le_iff _ (mul_nonneg (idealDist_nonneg I ρ) (idealDist_nonneg J ρ))]
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      change ‖(New.ιₚ (ρ (algebraMap (𝓞 L) L (a * b))) : ℂ_[p])‖ ≤ _
      rw [map_mul, map_mul, map_mul, norm_mul]
      exact mul_le_mul (norm_iota_le_idealDist ρ ha) (norm_iota_le_idealDist ρ hb)
        (norm_nonneg _) (idealDist_nonneg I ρ)
    · intro a b ha hb
      change ‖(New.ιₚ (ρ (algebraMap (𝓞 L) L (a + b))) : ℂ_[p])‖ ≤ _
      rw [map_add, map_add, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  · by_cases hI : idealDist L p I ρ = 0
    · rw [hI, zero_mul]; exact idealDist_nonneg _ _
    have hI_pos : 0 < idealDist L p I ρ := lt_of_le_of_ne (idealDist_nonneg I ρ) (Ne.symm hI)
    by_cases hJ : idealDist L p J ρ = 0
    · rw [hJ, mul_zero]; exact idealDist_nonneg _ _
    have hJ_pos : 0 < idealDist L p J ρ := lt_of_le_of_ne (idealDist_nonneg J ρ) (Ne.symm hJ)
    rw [← le_div_iff₀ hJ_pos, idealDist_le_iff _ (div_nonneg (idealDist_nonneg _ _) hJ_pos.le)]
    intro a ha
    by_cases ha0 : ‖(New.ιₚ (ρ (a : L)) : ℂ_[p])‖ = 0
    · rw [ha0]; exact div_nonneg (idealDist_nonneg _ _) hJ_pos.le
    have ha_pos : 0 < ‖(New.ιₚ (ρ (a : L)) : ℂ_[p])‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
    rw [le_div_iff₀ hJ_pos, mul_comm, ← le_div_iff₀ ha_pos,
      idealDist_le_iff _ (div_nonneg (idealDist_nonneg _ _) ha_pos.le)]
    intro b hb
    rw [le_div_iff₀ ha_pos, mul_comm, ← norm_mul, ← map_mul, ← map_mul]
    exact norm_iota_le_idealDist ρ (Ideal.mul_mem_mul ha hb)

lemma idealDist_top (ρ : L →ₐ[ℚ] ℂ) : idealDist L p ⊤ ρ = 1 := by
  apply le_antisymm
  · rw [idealDist_le_iff _ zero_le_one]
    intro x _; exact New.norm_le_one_of_isIntegral (New.ιₚ.comp ρ.toRingHom) x.2
  · have h := norm_iota_le_idealDist (p := p) (I := (⊤ : Ideal (𝓞 L))) (x := (1 : 𝓞 L)) ρ
      Submodule.mem_top
    simpa using h

lemma idealDist_prime_of_ne {q : FinPlace L} {ρ : L →ₐ[ℚ] ℂ}
    (hne : primeOfEmb L ρ p ≠ q) :
    idealDist L p q.asIdeal ρ = 1 := by
  apply le_antisymm
  · rw [idealDist_le_iff _ zero_le_one]
    intro x _; exact New.norm_le_one_of_isIntegral (New.ιₚ.comp ρ.toRingHom) x.2
  · have hnotle : ¬(q.asIdeal ≤ (primeOfEmb L ρ p).asIdeal) := by
      intro hle
      have hmax : q.asIdeal.IsMaximal := q.isPrime.isMaximal q.ne_bot
      exact hne (IsDedekindDomain.HeightOneSpectrum.ext
        (hmax.eq_of_le (primeOfEmb L ρ p).isPrime.ne_top hle).symm)
    obtain ⟨x, hx_q, hx_not⟩ := IsConcreteLE.not_le_iff_exists.1 hnotle
    have hx_ge : 1 ≤ ‖(New.ιₚ (ρ (x : L)) : ℂ_[p])‖ := by
      have hlt : ¬(‖(New.ιₚ (ρ (x : L)) : ℂ_[p])‖ < 1) := hx_not
      exact not_lt.1 hlt
    exact hx_ge.trans (norm_iota_le_idealDist ρ hx_q)

/-- At `q = primeOfEmb L ρ p`, `(idealDist L p q.asIdeal ρ) ^ q.asIdeal.ramificationIdx ℤ = p⁻¹`. -/
lemma idealDist_prime_pow_ramificationIdx {q : FinPlace L} (hq : q ∈ finPlacesAbove L p)
    {ρ : L →ₐ[ℚ] ℂ} (hρ : primeOfEmb L ρ p = q) :
    (idealDist L p q.asIdeal ρ) ^ (q.asIdeal.ramificationIdx ℤ) = (p : ℝ)⁻¹ := by
  have hfac : Ideal.span {(p : 𝓞 L)} =
      ∏ q' ∈ finPlacesAbove L p, q'.asIdeal ^ (q'.asIdeal.ramificationIdx ℤ) :=
    span_natCast_eq_prod_finPlacesAbove
  have hid_prod (s : Finset (FinPlace L)) (f : FinPlace L → Ideal (𝓞 L)) :
      idealDist L p (∏ i ∈ s, f i) ρ = ∏ i ∈ s, idealDist L p (f i) ρ := by
    induction s using Finset.induction_on with
    | empty => simp [idealDist_top]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, idealDist_mul, ih]
  have hid_pow (I : Ideal (𝓞 L)) (n : ℕ) :
      idealDist L p (I ^ n) ρ = (idealDist L p I ρ) ^ n := by
    induction n with
    | zero => simp [idealDist_top]
    | succ m ih => rw [pow_succ, pow_succ, idealDist_mul, ih]
  have hspan_p : idealDist L p (Ideal.span {(p : 𝓞 L)}) ρ = (p : ℝ)⁻¹ := by
    apply le_antisymm
    · rw [idealDist_le_iff _ (inv_nonneg.2 (Nat.cast_nonneg p))]
      intro x hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hx
      change ‖(New.ιₚ (ρ (algebraMap (𝓞 L) L ((p : 𝓞 L) * c))) : ℂ_[p])‖ ≤ _
      rw [map_mul, map_mul, map_mul, norm_mul, map_natCast, map_natCast, map_natCast,
        New.norm_p_eq_inv]
      exact mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg p))
        (New.norm_le_one_of_isIntegral (New.ιₚ.comp ρ.toRingHom) c.2)
    · have h := norm_iota_le_idealDist (p := p) (I := Ideal.span {(p : 𝓞 L)}) ρ
        (Ideal.subset_span (Set.mem_singleton _))
      simpa [New.norm_p_eq_inv] using h
  rw [← hspan_p, hfac, hid_prod]
  rw [Finset.prod_eq_single q]
  · exact (hid_pow q.asIdeal _).symm
  · intro q' _ hne
    rw [hid_pow, idealDist_prime_of_ne (hρ.symm ▸ hne.symm), one_pow]
  · intro hnot; exact absurd hq hnot

/-- **Exact `absNorm` product formula for EVERY nonzero ideal `I` of EVERY number field `L` and
EVERY prime `p`:**
`∏_{ρ : L →ₐ[ℚ] ℂ} idealDist L p I ρ = ‖(Ideal.absNorm I : ℂ_[p])‖`. -/
theorem prod_idealDist_eq_norm_absNorm (L : Type) [Field L] [NumberField L]
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] (I : Ideal (𝓞 L)) (hI : I ≠ ⊥) :
    (∏ ρ : L →ₐ[ℚ] ℂ, idealDist L p I ρ) = ‖((Ideal.absNorm I : ℕ) : ℂ_[p])‖ := by
  -- Prove for a prime ideal `P` (`P.IsPrime`, `P ≠ ⊥`) first, then extend by unique factorization!
  have h_prime (P : Ideal (𝓞 L)) (hP_prime : P.IsPrime) (hP_ne : P ≠ ⊥) :
      (∏ ρ : L →ₐ[ℚ] ℂ, idealDist L p P ρ) = ‖((Ideal.absNorm P : ℕ) : ℂ_[p])‖ := by
    let q : FinPlace L := ⟨P, hP_prime, hP_ne⟩
    change (∏ ρ : L →ₐ[ℚ] ℂ, idealDist L p q.asIdeal ρ) = ‖((Ideal.absNorm q.asIdeal : ℕ) : ℂ_[p])‖
    by_cases hq : q ∈ finPlacesAbove L p
    · -- `q ∣ p`: factors outside `embFiber L p q` are `1`, inside all equal `p ^ (-1/e_q)`.
      have hsub : embFiber L p q ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · have hconst : ∀ ρ ∈ embFiber L p q,
            idealDist L p q.asIdeal ρ = ((p : ℝ)⁻¹) ^ ((q.asIdeal.ramificationIdx ℤ : ℝ)⁻¹) := by
          intro ρ hρ
          have hρ_eq : primeOfEmb L ρ p = q := (Finset.mem_filter.1 hρ).2
          have hpow := idealDist_prime_pow_ramificationIdx hq hρ_eq
          have he_pos : (0 : ℝ) < (q.asIdeal.ramificationIdx ℤ : ℝ) :=
            Nat.cast_pos.2 (ramificationIdx_pos_of_mem_finPlacesAbove hq)
          have hnn : 0 ≤ idealDist L p q.asIdeal ρ := idealDist_nonneg _ _
          calc idealDist L p q.asIdeal ρ
              = ((idealDist L p q.asIdeal ρ) ^ (q.asIdeal.ramificationIdx ℤ : ℝ)) ^
                  ((q.asIdeal.ramificationIdx ℤ : ℝ)⁻¹) := by
                rw [← Real.rpow_mul hnn, mul_inv_cancel₀ he_pos.ne', Real.rpow_one]
            _ = ((p : ℝ)⁻¹) ^ ((q.asIdeal.ramificationIdx ℤ : ℝ)⁻¹) := by
                rw [Real.rpow_natCast, hpow]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, card_embFiber_eq_localDeg L p hq,
          FinPlace.localDeg]
        have hp_inv_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg p)
        have he_ne : (q.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (ramificationIdx_pos_of_mem_finPlacesAbove hq).ne'
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_inv_nn, Nat.cast_mul,
          inv_mul_cancel_left₀ he_ne, Real.rpow_natCast]
        have habs : Ideal.absNorm q.asIdeal = p ^ (q.asIdeal.inertiaDeg ℤ) := by
          have hunder : Ideal.under ℤ q.asIdeal = Ideal.span {(p : ℤ)} := by
            have hmem : (p : 𝓞 L) ∈ q.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hq
            have hmem' : (p : ℤ) ∈ Ideal.under ℤ q.asIdeal := by
              rw [Ideal.mem_comap]; simpa using hmem
            have hle : Ideal.span {(p : ℤ)} ≤ Ideal.under ℤ q.asIdeal :=
              (Ideal.span_singleton_le_iff_mem _).2 hmem'
            have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
              PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp.out).irreducible
            have hne_top : Ideal.under ℤ q.asIdeal ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
            exact (hmax.eq_of_le hne_top hle).symm
          have : q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hunder.symm⟩
          have h1 := Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) q.asIdeal
          have hnorm_p : Ideal.absNorm (Ideal.span {(p : ℤ)}) = p := by
            rw [Ideal.absNorm_span_singleton]; simp
          rw [hnorm_p] at h1
          exact h1.symm
        rw [habs, Nat.cast_pow, norm_pow, New.norm_p_eq_inv]
      · intro ρ _ hnot
        have hne : primeOfEmb L ρ p ≠ q := fun heq ↦
          hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩)
        exact idealDist_prime_of_ne hne
    · -- `q ∤ p`: every factor is `1`, and `p ∤ absNorm q`, so RHS is `1`.
      have h_all_one : ∀ ρ : L →ₐ[ℚ] ℂ, idealDist L p q.asIdeal ρ = 1 := fun ρ ↦
        idealDist_prime_of_ne fun heq ↦ hq (heq ▸ (mem_finPlacesAbove_iff hp.out).2
          (natCast_mem_primeOfEmb L ρ p))
      rw [Finset.prod_congr rfl fun ρ _ ↦ h_all_one ρ, Finset.prod_const_one]
      have hnot_dvd : ¬(p ∣ Ideal.absNorm q.asIdeal) := by
        intro hdvd
        have hmem_p : (p : 𝓞 L) ∈ q.asIdeal := by
          have h_abs_mem : (Ideal.absNorm q.asIdeal : 𝓞 L) ∈ q.asIdeal :=
            Ideal.absNorm_mem q.asIdeal
          obtain ⟨m, hm⟩ := hdvd
          rw [hm, Nat.cast_mul] at h_abs_mem
          rcases q.isPrime.mem_or_mem h_abs_mem with hp_in | hm_in
          · exact hp_in
          · obtain ⟨r, hr_prime, f, hf_pos, hr_eq⟩ :
                ∃ (r : ℕ), r.Prime ∧ ∃ f : ℕ, 0 < f ∧ Ideal.absNorm q.asIdeal = r ^ f := by
              have hunder_ne : Ideal.under ℤ q.asIdeal ≠ ⊥ := by
                intro hbot
                have hnz : Ideal.absNorm q.asIdeal ≠ 0 := by
                  rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact q.ne_bot
                have hmem_int : (Ideal.absNorm q.asIdeal : ℤ) ∈ Ideal.under ℤ q.asIdeal := by
                  rw [Ideal.mem_comap]; simpa using Ideal.absNorm_mem q.asIdeal
                rw [hbot, Ideal.mem_bot] at hmem_int
                exact hnz (Int.natCast_eq_zero.1 hmem_int)
              have hunder_prime : (Ideal.under ℤ q.asIdeal).IsPrime := inferInstance
              obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal (Ideal.under ℤ q.asIdeal)
              have hz_ne : z ≠ 0 := fun h0 ↦ hunder_ne (by rw [hz, h0, Ideal.span_singleton_eq_bot])
              have hz_prime : Prime z := by
                have hsp : (Ideal.span {z}).IsPrime := by
                  simpa only [← Ideal.submodule_span_eq] using hz ▸ hunder_prime
                exact (Ideal.span_singleton_prime hz_ne).1 hsp
              have hr_prime : z.natAbs.Prime := Int.prime_iff_natAbs_prime.1 hz_prime
              have hspan_r : Ideal.under ℤ q.asIdeal = Ideal.span {(z.natAbs : ℤ)} := by
                rw [hz, ← Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton]
                exact Int.associated_natAbs z
              have : q.asIdeal.LiesOver (Ideal.span {(z.natAbs : ℤ)}) := ⟨hspan_r.symm⟩
              have h1 := Ideal.absNorm_pow_inertiaDeg (Ideal.span {(z.natAbs : ℤ)}) q.asIdeal
              have hnorm_r : Ideal.absNorm (Ideal.span {(z.natAbs : ℤ)}) = z.natAbs := by
                rw [Ideal.absNorm_span_singleton, Algebra.norm_self]
                simpa using Int.natAbs_abs z
              rw [hnorm_r] at h1
              exact ⟨z.natAbs, hr_prime, q.asIdeal.inertiaDeg ℤ,
                inertiaDeg_pos_of_mem_finPlacesAbove q, h1.symm⟩
            have hrp : r = p := by
              have hd : p ∣ r ^ f := hr_eq ▸ ⟨m, hm⟩
              have hd' : p ∣ r := hp.out.dvd_of_dvd_pow hd
              exact ((Nat.prime_dvd_prime_iff_eq hp.out hr_prime).1 hd').symm
            have hmem_int : (p ^ f : 𝓞 L) ∈ q.asIdeal := by
              have h1 := Ideal.absNorm_mem q.asIdeal
              rw [hr_eq, hrp] at h1
              exact_mod_cast h1
            exact q.isPrime.mem_of_pow_mem f hmem_int
        exact hq ((mem_finPlacesAbove_iff hp.out).2 hmem_p)
      symm
      exact (hp.out.coprime_iff_not_dvd.2 hnot_dvd).norm_natCast_eq_one ℂ_[p]
  -- General nonzero ideal `I`: factor `I` into prime ideals via `UniqueFactorizationMonoid`.
  have h_multiset : ∀ m : Multiset (Ideal (𝓞 L)), (∀ P ∈ m, P.IsPrime ∧ P ≠ ⊥) →
      (∏ ρ : L →ₐ[ℚ] ℂ, idealDist L p m.prod ρ) = ‖((Ideal.absNorm m.prod : ℕ) : ℂ_[p])‖ := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp [idealDist_top]
    | cons P s ih =>
      intro hm
      have hP := hm P (Multiset.mem_cons_self P s)
      have hs := ih fun Q hQ ↦ hm Q (Multiset.mem_cons_of_mem hQ)
      rw [Multiset.prod_cons, map_mul, Nat.cast_mul, norm_mul, ← h_prime P hP.1 hP.2, ← hs,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun ρ _ ↦ idealDist_mul P s.prod ρ
  rw [← Ideal.prod_normalizedFactors_eq_self hI]
  refine h_multiset _ fun P hP ↦ ?_
  have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  exact ⟨Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩

/-- **`idealDist` of `diffIdeal σ₁ σ₂` equals `pairDist` of the composed embeddings `ρ ∘ σ₁, ρ ∘ σ₂`!** -/
lemma idealDist_diffIdeal_eq_pairDist {E : Type} [Field E] [NumberField E]
    (σ₁ σ₂ : E →+* L) (ρ : L →ₐ[ℚ] ℂ) :
    idealDist L p (diffIdeal σ₁ σ₂) ρ =
      pairDist E p (ρ.toRingHom.comp σ₁).toRatAlgHom (ρ.toRingHom.comp σ₂).toRatAlgHom := by
  set ψ₁ : E →ₐ[ℚ] ℂ := (ρ.toRingHom.comp σ₁).toRatAlgHom
  set ψ₂ : E →ₐ[ℚ] ℂ := (ρ.toRingHom.comp σ₂).toRatAlgHom
  apply le_antisymm
  · rw [idealDist_le_iff _ (pairDist_nonneg ψ₁ ψ₂)]
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      have hval : ((New.Arakelov.ringOfIntegersMap σ₁ a - New.Arakelov.ringOfIntegersMap σ₂ a :
          𝓞 L) : L) = σ₁ (a : E) - σ₂ (a : E) := by
        change algebraMap (𝓞 L) L _ = _
        rw [map_sub]
        rfl
      rw [hval, map_sub]
      exact norm_iota_sub_le_pairDist ψ₁ ψ₂ a
    · simp [pairDist_nonneg]
    · intro a b _ _ ha hb
      change ‖(New.ιₚ (ρ (algebraMap (𝓞 L) L (a + b))) : ℂ_[p])‖ ≤ _
      rw [map_add, map_add, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
    · intro c a _ ha
      change ‖(New.ιₚ (ρ (algebraMap (𝓞 L) L (c * a))) : ℂ_[p])‖ ≤ _
      rw [map_mul, map_mul, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (New.norm_le_one_of_isIntegral (New.ιₚ.comp ρ.toRingHom) c.2)).trans ha
  · rw [pairDist_le_iff]
    intro a
    have hmem : New.Arakelov.ringOfIntegersMap σ₁ a - New.Arakelov.ringOfIntegersMap σ₂ a ∈
        diffIdeal σ₁ σ₂ := Ideal.subset_span ⟨a, rfl⟩
    have hle := norm_iota_le_idealDist (p := p) ρ hmem
    have hval : ((New.Arakelov.ringOfIntegersMap σ₁ a - New.Arakelov.ringOfIntegersMap σ₂ a :
        𝓞 L) : L) = σ₁ (a : E) - σ₂ (a : E) := by
      change algebraMap (𝓞 L) L _ = _
      rw [map_sub]
      rfl
    rw [hval, map_sub] at hle
    exact hle

lemma diffIdeal_ne_bot_of_ne {E : Type} [Field E] [NumberField E]
    {σ₁ σ₂ : E →+* L} (hne : σ₁ ≠ σ₂) :
    diffIdeal σ₁ σ₂ ≠ ⊥ := by
  intro hbot
  apply hne
  ext x
  obtain ⟨⟨a, d⟩, hxd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) x
  have hmem_a : New.Arakelov.ringOfIntegersMap σ₁ a - New.Arakelov.ringOfIntegersMap σ₂ a = 0 := by
    rw [← Ideal.mem_bot, ← hbot]
    exact Ideal.subset_span ⟨a, rfl⟩
  have hmem_d : New.Arakelov.ringOfIntegersMap σ₁ d.1 - New.Arakelov.ringOfIntegersMap σ₂ d.1 = 0 := by
    rw [← Ideal.mem_bot, ← hbot]
    exact Ideal.subset_span ⟨d.1, rfl⟩
  have ha_eq : σ₁ (a : E) = σ₂ (a : E) := sub_eq_zero.1 (congrArg Subtype.val hmem_a)
  have hd_eq : σ₁ (d.1 : E) = σ₂ (d.1 : E) := sub_eq_zero.1 (congrArg Subtype.val hmem_d)
  have hd_ne : (d.1 : E) ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero d.2 (Subtype.ext h)
  have h1 : σ₁ x * σ₁ (d.1 : E) = σ₁ (a : E) := by rw [← map_mul]; exact congrArg σ₁ hxd
  have h2 : σ₂ x * σ₂ (d.1 : E) = σ₂ (a : E) := by rw [← map_mul]; exact congrArg σ₂ hxd
  exact mul_right_cancel₀ ((map_ne_zero σ₂).2 hd_ne) (by rw [← hd_eq, h1, ha_eq, ← h2, hd_eq])

end IdealDist

/-! ## §2. Exact Relative Tower `pairDist` Identity for ANY Number Field Extension `F ⊆ E` -/

section RelativeTower

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]

/-- Restriction of a `ℚ`-embedding `σ : E →ₐ[ℚ] ℂ` to the subfield `F`. -/
def restrictEmb (σ : E →ₐ[ℚ] ℂ) : F →ₐ[ℚ] ℂ :=
  σ.comp (IsScalarTower.toAlgHom ℚ F E)

/-- The finite set of `ℚ`-embeddings `σ : E →ₐ[ℚ] ℂ` extending a given `φ : F →ₐ[ℚ] ℂ`. -/
def extEmbs (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (φ : F →ₐ[ℚ] ℂ) : Finset (E →ₐ[ℚ] ℂ) :=
  Finset.univ.filter fun σ : E →ₐ[ℚ] ℂ ↦ restrictEmb σ = φ

/-- **CRT-patched local generator at `q = primeOfEmb E σ₁ p`:** produces `α' : 𝓞 E` such that
`‖ιₚ (σ₁ α' - σ₂ α')‖ = pairDist E p σ₁ σ₂` for EVERY `σ₂ : E →ₐ[ℚ] ℂ` with `σ₂ ≠ σ₁`! -/
lemma exists_crt_local_gen (σ₁ : E →ₐ[ℚ] ℂ) :
    ∃ α' : 𝓞 E, ∀ σ₂ : E →ₐ[ℚ] ℂ, σ₂ ≠ σ₁ →
      ‖(New.ιₚ (σ₁ (α' : E) - σ₂ (α' : E)) : ℂ_[p])‖ = pairDist E p σ₁ σ₂ := by
  set q := primeOfEmb E σ₁ p
  have hq : q ∈ finPlacesAbove E p :=
    (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeOfEmb E σ₁ p)
  obtain ⟨α_q, _, hα_span⟩ := exists_local_monogenic_gen (k := E) (p := p) hq
  -- Choose `N` so that `p ^ (-N) < pairDist E p σ₁ σ₂` for all `σ₂ ≠ σ₁`.
  have hN_exists : ∃ N : ℕ, 1 ≤ N ∧ ∀ σ₂ : E →ₐ[ℚ] ℂ, σ₂ ≠ σ₁ →
      ((p : ℝ)⁻¹) ^ N < pairDist E p σ₁ σ₂ := by
    let S := (Finset.univ : Finset (E →ₐ[ℚ] ℂ)).erase σ₁
    by_cases hS : S.Nonempty
    · let δ : ℝ := S.inf' hS fun σ₂ ↦ pairDist E p σ₁ σ₂
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS).2 fun σ₂ hσ₂ ↦
        pairDist_pos_of_ne (Finset.mem_erase.1 hσ₂).1.symm
      have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
      obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hδ_pos hp_inv_lt
      refine ⟨max N₀ 1, le_max_right _ _, fun σ₂ hne ↦ ?_⟩
      have hpow_le : ((p : ℝ)⁻¹) ^ (max N₀ 1) ≤ ((p : ℝ)⁻¹) ^ N₀ :=
        pow_le_pow_of_le_one (inv_nonneg.2 (Nat.cast_nonneg p)) hp_inv_lt.le (le_max_left _ _)
      exact (hpow_le.trans_lt hN₀).trans_le
        (Finset.inf'_le _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩))
    · refine ⟨1, le_rfl, fun σ₂ hne ↦ absurd ⟨σ₂, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩⟩ hS⟩
  obtain ⟨N, hN_pos, hN_lt⟩ := hN_exists
  obtain ⟨g, hg⟩ := exists_crt_idempotents (k := E) (p := p) N
  -- Pick `c ∈ {0, 1}` with `α_q - c ∉ q.asIdeal` (since `0 ≢ 1 mod q.asIdeal`).
  let c : 𝓞 E := if α_q ∈ q.asIdeal then 1 else 0
  have hαc_not_mem : α_q - c ∉ q.asIdeal := by
    by_cases hmem : α_q ∈ q.asIdeal
    · simp only [c, ite_eq_left hmem]
      intro hsub
      have h1 : (1 : 𝓞 E) ∈ q.asIdeal := by
        have := q.asIdeal.sub_mem hmem hsub
        simpa using this
      exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    · simp only [c, ite_eq_right hmem, sub_zero]
      exact hmem
  let α' : 𝓞 E := g q * α_q + (1 - g q) * c
  refine ⟨α', fun σ₂ hne ↦ ?_⟩
  have hα'_sub_q : α' - α_q ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) := by
    have h_eq : α' - α_q = (g q - 1) * (α_q - c) := by dsimp only [α']; ring
    rw [h_eq]
    exact Ideal.mul_mem_right _ _ (hg q hq).1
  by_cases hq₂ : primeOfEmb E σ₂ p = q
  · -- Same fiber `q`: `‖ιₚ (σ₁ α_q - σ₂ α_q)‖ = pairDist E p σ₁ σ₂ > p ^ (-N)` and `α' ≡ α_q mod q^(N e_q)`.
    have hα_dist : ‖(New.ιₚ (σ₁ (α_q : E) - σ₂ (α_q : E)) : ℂ_[p])‖ = pairDist E p σ₁ σ₂ :=
      (pairDist_eq_norm_sub_of_local_span hq rfl hq₂ hne.symm hα_span).symm
    have h1 : ‖(New.ιₚ (σ₁ ((α' - α_q : 𝓞 E) : E)) : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ N :=
      norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx hq hα'_sub_q rfl
    have h2 : ‖(New.ιₚ (σ₂ ((α' - α_q : 𝓞 E) : E)) : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ N :=
      norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx hq hα'_sub_q hq₂
    have hsplit : New.ιₚ (σ₁ (α' : E) - σ₂ (α' : E)) =
        New.ιₚ (σ₁ (α_q : E) - σ₂ (α_q : E)) +
          (New.ιₚ (σ₁ ((α' - α_q : 𝓞 E) : E)) - New.ιₚ (σ₂ ((α' - α_q : 𝓞 E) : E))) := by
      change New.ιₚ (σ₁ (algebraMap (𝓞 E) E α') - σ₂ (algebraMap (𝓞 E) E α')) =
        New.ιₚ (σ₁ (algebraMap (𝓞 E) E α_q) - σ₂ (algebraMap (𝓞 E) E α_q)) +
        (New.ιₚ (σ₁ (algebraMap (𝓞 E) E (α' - α_q))) -
          New.ιₚ (σ₂ (algebraMap (𝓞 E) E (α' - α_q))))
      simp only [map_sub]
      ring
    have htail_lt :
        ‖New.ιₚ (σ₁ ((α' - α_q : 𝓞 E) : E)) - New.ιₚ (σ₂ ((α' - α_q : 𝓞 E) : E))‖ <
          ‖New.ιₚ (σ₁ (α_q : E) - σ₂ (α_q : E))‖ := by
      rw [hα_dist, sub_eq_add_neg]
      exact ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le h1 (by rwa [norm_neg]))).trans_lt (hN_lt σ₂ hne)
    rw [hsplit, norm_add_eq_left_of_norm_lt htail_lt, hα_dist]
  · -- Different fiber `q₂ ≠ q`: `α' ≡ α_q mod q` and `α' ≡ c mod q₂`, so `‖ιₚ(σ₁ α' - σ₂ α')‖ = 1`.
    rw [pairDist_eq_one_of_primeOfEmb_ne (Ne.symm hq₂)]
    set q₂ := primeOfEmb E σ₂ p
    have hq₂_mem : q₂ ∈ finPlacesAbove E p :=
      (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeOfEmb E σ₂ p)
    have h_e1_pos : 1 ≤ N * q.asIdeal.ramificationIdx ℤ :=
      Nat.mul_pos hN_pos (ramificationIdx_pos_of_mem_finPlacesAbove hq)
    have h_e2_pos : 1 ≤ N * q₂.asIdeal.ramificationIdx ℤ :=
      Nat.mul_pos hN_pos (ramificationIdx_pos_of_mem_finPlacesAbove hq₂_mem)
    have hα'_sub_c_q₂ : α' - c ∈ q₂.asIdeal := by
      have h_eq : α' - c = g q * (α_q - c) := by dsimp only [α']; ring
      rw [h_eq]
      exact Ideal.mul_mem_right _ _
        (Ideal.pow_le_self (by omega) ((hg q hq).2 q₂ hq₂_mem hq₂))
    have hα'_sub_q1 : α' - α_q ∈ q.asIdeal := Ideal.pow_le_self (by omega) hα'_sub_q
    have h1_lt : ‖(New.ιₚ (σ₁ ((α' - α_q : 𝓞 E) : E)) : ℂ_[p])‖ < 1 :=
      (mem_primeOfEmb_iff E p σ₁ _).1 hα'_sub_q1
    have h2_lt : ‖(New.ιₚ (σ₂ ((α' - c : 𝓞 E) : E)) : ℂ_[p])‖ < 1 :=
      (mem_primeOfEmb_iff E p σ₂ _).1 hα'_sub_c_q₂
    have hmain_eq : ‖(New.ιₚ (σ₁ ((α_q - c : 𝓞 E) : E)) : ℂ_[p])‖ = 1 := by
      apply le_antisymm
      · exact New.norm_le_one_of_isIntegral (New.ιₚ.comp σ₁.toRingHom) (α_q - c).2
      · by_contra hlt
        push Not at hlt
        exact hαc_not_mem ((mem_primeOfEmb_iff E p σ₁ _).2 hlt)
    have hc_eq : σ₁ (c : E) = σ₂ (c : E) := by
      by_cases hmem : α_q ∈ q.asIdeal <;> simp [c, hmem]
    have hsplit : New.ιₚ (σ₁ (α' : E) - σ₂ (α' : E)) =
        New.ιₚ (σ₁ ((α_q - c : 𝓞 E) : E)) +
          (New.ιₚ (σ₁ ((α' - α_q : 𝓞 E) : E)) - New.ιₚ (σ₂ ((α' - c : 𝓞 E) : E))) := by
      change New.ιₚ (σ₁ (algebraMap (𝓞 E) E α') - σ₂ (algebraMap (𝓞 E) E α')) =
        New.ιₚ (σ₁ (algebraMap (𝓞 E) E (α_q - c))) +
        (New.ιₚ (σ₁ (algebraMap (𝓞 E) E (α' - α_q))) -
          New.ιₚ (σ₂ (algebraMap (𝓞 E) E (α' - c))))
      simp only [map_sub]
      have hc' : σ₁ (algebraMap (𝓞 E) E c) = σ₂ (algebraMap (𝓞 E) E c) := hc_eq
      rw [hc']
      ring
    have htail_lt :
        ‖New.ιₚ (σ₁ ((α' - α_q : 𝓞 E) : E)) - New.ιₚ (σ₂ ((α' - c : 𝓞 E) : E))‖ <
          ‖New.ιₚ (σ₁ ((α_q - c : 𝓞 E) : E))‖ := by
      rw [hmain_eq, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1_lt (by rwa [norm_neg]))
    rw [hsplit, norm_add_eq_left_of_norm_lt htail_lt, hmain_eq]

/-- Factorization of `(minpoly F x).map φ` into linear factors over all `σ : E →ₐ[ℚ] ℂ` extending
`φ : F →ₐ[ℚ] ℂ`, whenever `Algebra.adjoin F {x} = ⊤`. -/
lemma minpoly_map_eq_prod_extEmbs (x : E) (hgen : Algebra.adjoin F ({x} : Set E) = ⊤)
    (φ : F →ₐ[ℚ] ℂ) :
    (minpoly F x).map φ.toRingHom =
      ∏ σ ∈ extEmbs F E φ, (Polynomial.X - Polynomial.C (σ x)) := by
  let : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ by
    change algebraMap ℚ ℂ q = φ (algebraMap ℚ F q); simp)
  -- Equivalence `extEmbs F E φ ≃ (E →ₐ[F] ℂ)`.
  let eExt : (extEmbs F E φ) ≃ (E →ₐ[F] ℂ) :=
    { toFun := fun σ ↦
        { toRingHom := σ.1.toRingHom
          commutes' := fun a ↦ AlgHom.congr_fun (Finset.mem_filter.1 σ.2).2 a }
      invFun := fun τ ↦ ⟨τ.restrictScalars ℚ, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        ext a; exact τ.commutes a⟩⟩
      left_inv := fun σ ↦ Subtype.ext (by ext y; rfl)
      right_inv := fun τ ↦ by ext y; rfl }
  have hcard : (extEmbs F E φ).card = Module.finrank F E := by
    rw [← Fintype.card_coe, Fintype.card_congr eExt, AlgHom.card F E ℂ]
  have hdeg : (minpoly F x).natDegree = Module.finrank F E := by
    let hpb := Algebra.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) x)
    have htop : Module.finrank F (Algebra.adjoin F ({x} : Set E)) = Module.finrank F E := by
      have h1 : (Algebra.adjoin F ({x} : Set E)).toSubmodule = ⊤ := by rw [hgen]; rfl
      rw [show Module.finrank F (Algebra.adjoin F ({x} : Set E)) =
        Module.finrank F (Algebra.adjoin F ({x} : Set E)).toSubmodule from rfl, h1]
      exact finrank_top F E
    rw [← htop, hpb.finrank]
    exact (Algebra.adjoin.powerBasis_dim (Algebra.IsIntegral.isIntegral (R := F) x)).symm
  have hmonic : ((minpoly F x).map φ.toRingHom).Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) x)).map _
  have hdeg_map : ((minpoly F x).map φ.toRingHom).natDegree = (extEmbs F E φ).card := by
    rw [Polynomial.natDegree_map_eq_of_injective φ.injective, hdeg, hcard]
  -- Every `σ ∈ extEmbs F E φ` yields a distinct root `σ x` of `(minpoly F x).map φ`.
  have hinj : Set.InjOn (fun σ : E →ₐ[ℚ] ℂ ↦ σ x) (extEmbs F E φ : Set (E →ₐ[ℚ] ℂ)) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hxeq
    have h12 : eExt ⟨σ₁, hσ₁⟩ = eExt ⟨σ₂, hσ₂⟩ := by
      apply AlgHom.ext_of_adjoin_eq_top hgen
      rintro _ rfl
      exact hxeq
    exact congrArg (fun τ : E →ₐ[F] ℂ ↦ τ.restrictScalars ℚ) h12
  have hroot : ∀ σ ∈ extEmbs F E φ, ((minpoly F x).map φ.toRingHom).IsRoot (σ x) := by
    intro σ hσ
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    have h_eq : Polynomial.eval₂ φ.toRingHom (σ x) (minpoly F x) =
        σ (Polynomial.aeval x (minpoly F x)) := by
      rw [Polynomial.aeval_def]
      symm
      convert Polynomial.hom_eval₂ (minpoly F x) (algebraMap F E) σ.toRingHom x using 1
      congr 1
      ext a
      exact (AlgHom.congr_fun (Finset.mem_filter.1 hσ).2 a).symm
    rw [h_eq, minpoly.aeval, map_zero]
  -- `∏ σ, (X - C (σ x))` divides `(minpoly F x).map φ`, both are monic of the same degree!
  have hdvd : (∏ σ ∈ extEmbs F E φ, (Polynomial.X - Polynomial.C (σ x))) ∣
      (minpoly F x).map φ.toRingHom := by
    refine Finset.prod_dvd_of_coprime ?_ fun σ hσ ↦ Polynomial.dvd_iff_isRoot.2 (hroot σ hσ)
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.2 fun heq ↦ hne (hinj hσ₁ hσ₂ heq)))
  have hprod_monic : (∏ σ ∈ extEmbs F E φ, (Polynomial.X - Polynomial.C (σ x))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hprod_deg : (∏ σ ∈ extEmbs F E φ, (Polynomial.X - Polynomial.C (σ x))).natDegree =
      (extEmbs F E φ).card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  obtain ⟨q, hq⟩ := hdvd
  have hq_monic : q.Monic := hprod_monic.of_mul_monic_left (hq ▸ hmonic)
  have hq_deg : q.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [hdeg_map, Polynomial.natDegree_mul hprod_monic.ne_zero hq_monic.ne_zero, hprod_deg] at h1
    omega
  have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
  rw [hq, hq_one, mul_one]

private lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a t))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hga

/-- **Exact relative tower `pairDist` identities for ANY number field extension `F ⊆ E` and ANY
prime `p` (zero monogenicity, including `p = 2`):**
1. Cross-`φ`: `∀ σ₁, ∀ φ₂ ≠ σ₁|_F, ∏_{σ₂|_F = φ₂} pairDist E p σ₁ σ₂ = pairDist F p (σ₁|_F) φ₂`;
2. Same-`φ`: `∏_{σ₁} ∏_{σ₂ ≠ σ₁, σ₂|_F = σ₁|_F} pairDist E p σ₁ σ₂ = ‖(Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 E)) : ℂ_[p])‖`. -/
theorem prod_pairDist_tower_eq (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] :
    (∀ (σ₁ : E →ₐ[ℚ] ℂ) (φ₂ : F →ₐ[ℚ] ℂ), φ₂ ≠ restrictEmb σ₁ →
      (∏ σ₂ ∈ extEmbs F E φ₂, pairDist E p σ₁ σ₂) = pairDist F p (restrictEmb σ₁) φ₂) ∧
    (∏ σ₁ : E →ₐ[ℚ] ℂ, ∏ σ₂ ∈ (extEmbs F E (restrictEmb σ₁)).erase σ₁, pairDist E p σ₁ σ₂) =
      ‖((Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 E)) : ℕ) : ℂ_[p])‖ := by
  -- Step 1: For every `σ₁`, get `α'` with `‖ιₚ(σ₁ α' - σ₂ α')‖ = pairDist E p σ₁ σ₂` for all `σ₂ ≠ σ₁`,
  -- deduce `Algebra.adjoin F {α'} = ⊤`, and prove BOTH upper bounds using `g = minpoly (𝓞 F) α'`!
  have h_upper (σ₁ : E →ₐ[ℚ] ℂ) :
      (∀ φ₂ : F →ₐ[ℚ] ℂ, φ₂ ≠ restrictEmb σ₁ →
        (∏ σ₂ ∈ extEmbs F E φ₂, pairDist E p σ₁ σ₂) ≤ pairDist F p (restrictEmb σ₁) φ₂) ∧
      (∏ σ₂ ∈ (extEmbs F E (restrictEmb σ₁)).erase σ₁, pairDist E p σ₁ σ₂) ≤
        idealDist E p (differentIdeal (𝓞 F) (𝓞 E)) σ₁ := by
    obtain ⟨α', hα'⟩ := exists_crt_local_gen (E := E) (p := p) σ₁
    set φ₁ := restrictEmb (F := F) σ₁
    -- Prove `Algebra.adjoin F {(α' : E)} = ⊤` from `σ₁ α' ≠ σ₂ α'` for all `σ₂ ≠ σ₁`.
    have hgen : Algebra.adjoin F ({(α' : E)} : Set E) = ⊤ := by
      let : Algebra F ℂ := φ₁.toRingHom.toAlgebra
      have : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ by
        change algebraMap ℚ ℂ q = φ₁ (algebraMap ℚ F q); simp)
      let M : IntermediateField F E := IntermediateField.adjoin F {(α' : E)}
      have hM_eq : M.toSubalgebra = Algebra.adjoin F ({(α' : E)} : Set E) :=
        IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
          (fun z hz ↦ by rcases hz with rfl; exact Algebra.IsAlgebraic.isAlgebraic (α' : E))
      let σ₁_F : E →ₐ[F] ℂ :=
        { toRingHom := σ₁.toRingHom
          commutes' := fun _ ↦ rfl }
      let : Algebra M ℂ := (σ₁_F.comp M.val).toRingHom.toAlgebra
      have : IsScalarTower F M ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a ↦ by
        change φ₁ a = σ₁ (algebraMap F E a); rfl)
      have hsub_card : Fintype.card (E →ₐ[M] ℂ) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨{ toRingHom := σ₁.toRingHom, commutes' := fun _ ↦ rfl }, fun τ ↦ ?_⟩
        ext y
        by_contra hne_y
        have hτ_ne : τ.restrictScalars ℚ ≠ σ₁ := fun h ↦ hne_y (AlgHom.congr_fun h y)
        have h_dist_pos : 0 < pairDist E p σ₁ (τ.restrictScalars ℚ) :=
          pairDist_pos_of_ne hτ_ne.symm
        have hα_eq : τ (α' : E) = σ₁ (α' : E) := by
          have hmem : (α' : E) ∈ M := IntermediateField.mem_adjoin_simple_self F (α' : E)
          exact τ.commutes ⟨(α' : E), hmem⟩
        have h0 := hα' (τ.restrictScalars ℚ) hτ_ne
        change ‖(New.ιₚ (σ₁ (α' : E) - τ (α' : E)) : ℂ_[p])‖ = _ at h0
        rw [hα_eq, sub_self, map_zero, norm_zero] at h0
        linarith
      have hfin_ME : Module.finrank M E = 1 := by
        rw [← AlgHom.card M E ℂ, hsub_card]
      have hfin_FM : Module.finrank F M = Module.finrank F E := by
        have hmul := Module.finrank_mul_finrank F M E
        rw [hfin_ME, mul_one] at hmul
        exact hmul
      rw [← hM_eq]
      have htop_M : M.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hfin_FM
      ext y
      exact ⟨fun _ ↦ trivial, fun _ ↦ (SetLike.ext_iff.1 htop_M y).2 trivial⟩
    -- Let `g := minpoly (𝓞 F) α' : (𝓞 F)[X]`. Its image in `F[X]` is `minpoly F (α' : E)`!
    let g : (𝓞 F)[X] := minpoly (𝓞 F) α'
    have hg_F : g.map (algebraMap (𝓞 F) F) = minpoly F (α' : E) := by
      have hα_int : IsIntegral (𝓞 F) (α' : E) :=
        (IsIntegral.of_finite (𝓞 F) α').map (IsScalarTower.toAlgHom (𝓞 F) (𝓞 E) E)
      have h_eq := minpoly.isIntegrallyClosed_eq_field_fractions (K := F) (L := E) hα_int
      have h_min : minpoly (𝓞 F) (α' : E) = minpoly (𝓞 F) α' :=
        minpoly.algHom_eq (IsScalarTower.toAlgHom (𝓞 F) (𝓞 E) E)
          (FaithfulSMul.algebraMap_injective (𝓞 E) E) α'
      rw [h_min] at h_eq
      exact h_eq.symm
    have hg_map (φ : F →ₐ[ℚ] ℂ) :
        g.map (φ.toRingHom.comp (algebraMap (𝓞 F) F)) =
          ∏ σ₂ ∈ extEmbs F E φ, (Polynomial.X - Polynomial.C (σ₂ (α' : E))) := by
      rw [← Polynomial.map_map, hg_F]
      exact minpoly_map_eq_prod_extEmbs (α' : E) hgen φ
    constructor
    · -- Part A (cross-`φ` upper bound):
      intro φ₂ hφ₂
      have hne_all : ∀ σ₂ ∈ extEmbs F E φ₂, σ₂ ≠ σ₁ := fun σ₂ hσ₂ heq ↦
        hφ₂ ((Finset.mem_filter.1 hσ₂).2.symm.trans (congrArg restrictEmb heq))
      have hprod_eq :
          (∏ σ₂ ∈ extEmbs F E φ₂, pairDist E p σ₁ σ₂) =
            ‖(New.ιₚ (Polynomial.eval (σ₁ (α' : E))
              (g.map (φ₂.toRingHom.comp (algebraMap (𝓞 F) F)))) : ℂ_[p])‖ := by
        rw [hg_map φ₂, Polynomial.eval_prod, map_prod, norm_prod]
        refine Finset.prod_congr rfl fun σ₂ hσ₂ ↦ ?_
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hα' σ₂ (hne_all σ₂ hσ₂)]
      have hzero : Polynomial.eval (σ₁ (α' : E))
          (g.map (φ₁.toRingHom.comp (algebraMap (𝓞 F) F))) = 0 := by
        rw [hg_map φ₁, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) (by simp)
      rw [hprod_eq, ← sub_zero (Polynomial.eval (σ₁ (α' : E)) _), ← hzero]
      have hdiff_eval :
          Polynomial.eval (σ₁ (α' : E)) (g.map (φ₂.toRingHom.comp (algebraMap (𝓞 F) F))) -
            Polynomial.eval (σ₁ (α' : E)) (g.map (φ₁.toRingHom.comp (algebraMap (𝓞 F) F))) =
          ∑ n ∈ g.support, (φ₂ (g.coeff n : F) - φ₁ (g.coeff n : F)) * (σ₁ (α' : E)) ^ n := by
        rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum,
          Polynomial.eval₂_eq_sum]
        simp only [Polynomial.sum_def]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        change φ₂ (algebraMap (𝓞 F) F (g.coeff n)) * _ - φ₁ (algebraMap (𝓞 F) F (g.coeff n)) * _ = _
        ring
      rw [hdiff_eval, map_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pairDist_nonneg φ₁ φ₂) fun n _ ↦ ?_
      rw [map_mul, map_pow, norm_mul, norm_pow]
      have hα_le : ‖(New.ιₚ (σ₁ (α' : E)) : ℂ_[p])‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg _)
          (New.norm_le_one_of_isIntegral (New.ιₚ.comp σ₁.toRingHom) α'.2)
      refine (mul_le_of_le_one_right (norm_nonneg _) hα_le).trans ?_
      rw [pairDist_symm]
      exact norm_iota_sub_le_pairDist φ₂ φ₁ (g.coeff n)
    · -- Part B (same-`φ` upper bound via `aeval_derivative_mem_differentIdeal`):
      have hdiff_mem : Polynomial.aeval α' g.derivative ∈ differentIdeal (𝓞 F) (𝓞 E) :=
        aeval_derivative_mem_differentIdeal (𝓞 F) F E α' hgen
      have h_deriv_prod_eval : ∀ (s : Finset (E →ₐ[ℚ] ℂ)), σ₁ ∈ s →
          Polynomial.eval (σ₁ (α' : E))
            (Polynomial.derivative (∏ σ₂ ∈ s, (Polynomial.X - Polynomial.C (σ₂ (α' : E))))) =
          ∏ σ₂ ∈ s.erase σ₁, (σ₁ (α' : E) - σ₂ (α' : E)) := by
        intro s hs
        rw [← Finset.mul_prod_erase _ _ hs, Polynomial.derivative_mul, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.derivative_X_sub_C,
          Polynomial.eval_one, one_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun σ₂ _ ↦ by simp
      have h_deriv_eval :
          σ₁ ((Polynomial.aeval α' g.derivative : 𝓞 E) : E) =
            ∏ σ₂ ∈ (extEmbs F E φ₁).erase σ₁, (σ₁ (α' : E) - σ₂ (α' : E)) := by
        have h1 : σ₁ ((Polynomial.aeval α' g.derivative : 𝓞 E) : E) =
            Polynomial.eval (σ₁ (α' : E))
              ((g.map (φ₁.toRingHom.comp (algebraMap (𝓞 F) F))).derivative) := by
          rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def]
          change (σ₁.toRingHom.comp (algebraMap (𝓞 E) E))
            (Polynomial.eval₂ (algebraMap (𝓞 F) (𝓞 E)) α' g.derivative) = _
          rw [Polynomial.hom_eval₂]
          congr 1
        rw [h1, hg_map φ₁]
        exact h_deriv_prod_eval (extEmbs F E φ₁) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      have hprod_eq :
          (∏ σ₂ ∈ (extEmbs F E φ₁).erase σ₁, pairDist E p σ₁ σ₂) =
            ‖(New.ιₚ (σ₁ ((Polynomial.aeval α' g.derivative : 𝓞 E) : E)) : ℂ_[p])‖ := by
        rw [h_deriv_eval, map_prod, norm_prod]
        refine Finset.prod_congr rfl fun σ₂ hσ₂ ↦ (hα' σ₂ (Finset.mem_erase.1 hσ₂).1).symm
      rw [hprod_eq]
      exact norm_iota_le_idealDist σ₁ hdiff_mem
  -- Step 2: Multiply all upper bounds over `σ₁ : E →ₐ[ℚ] ℂ` and squeeze against the tower formula!
  have h_same_le :
      (∏ σ₁ : E →ₐ[ℚ] ℂ, ∏ σ₂ ∈ (extEmbs F E (restrictEmb σ₁)).erase σ₁, pairDist E p σ₁ σ₂) ≤
        ‖((Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 E)) : ℕ) : ℂ_[p])‖ := by
    rw [← prod_idealDist_eq_norm_absNorm E p (differentIdeal (𝓞 F) (𝓞 E))
      (differentIdeal_ne_bot)]
    exact prod_le_prod_of_nonneg
      (fun σ₁ _ ↦ Finset.prod_nonneg fun σ₂ _ ↦ pairDist_nonneg σ₁ σ₂)
      fun σ₁ _ ↦ (h_upper σ₁).2
  have h_cross_le (σ₁ : E →ₐ[ℚ] ℂ) :
      (∏ φ₂ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁),
          ∏ σ₂ ∈ extEmbs F E φ₂, pairDist E p σ₁ σ₂) ≤
        ∏ φ₂ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁),
          pairDist F p (restrictEmb σ₁) φ₂ :=
    prod_le_prod_of_nonneg
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pairDist_nonneg _ _)
      fun φ₂ hφ₂ ↦ (h_upper σ₁).1 φ₂ (Finset.mem_erase.1 hφ₂).1
  have h_part_inner (σ₁ : E →ₐ[ℚ] ℂ) :
      (∏ σ₂ ∈ (Finset.univ : Finset (E →ₐ[ℚ] ℂ)).erase σ₁, pairDist E p σ₁ σ₂) =
        (∏ σ₂ ∈ (extEmbs F E (restrictEmb σ₁)).erase σ₁, pairDist E p σ₁ σ₂) *
          (∏ φ₂ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁),
            ∏ σ₂ ∈ extEmbs F E φ₂, pairDist E p σ₁ σ₂) := by
    have hdisj_union :
        (Finset.univ : Finset (E →ₐ[ℚ] ℂ)).erase σ₁ =
          ((extEmbs F E (restrictEmb σ₁)).erase σ₁) ∪
            (((Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁)).biUnion (extEmbs F E)) := by
      ext σ₂
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_biUnion,
        extEmbs, Finset.mem_filter, true_and]
      by_cases hφ : restrictEmb (F := F) σ₂ = restrictEmb (F := F) σ₁
      · simp [hφ]
      · simp [hφ, show σ₂ ≠ σ₁ from fun h ↦ hφ (congrArg (restrictEmb (F := F)) h)]
    have hdisj : Disjoint ((extEmbs F E (restrictEmb σ₁)).erase σ₁)
        (((Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁)).biUnion (extEmbs F E)) := by
      rw [Finset.disjoint_left]
      intro σ₂ h1 h2
      have hφ1 : restrictEmb σ₂ = restrictEmb σ₁ := (Finset.mem_filter.1 (Finset.mem_erase.1 h1).2).2
      obtain ⟨φ₂, hφ₂, hσ₂⟩ := Finset.mem_biUnion.1 h2
      exact (Finset.mem_erase.1 hφ₂).1 ((Finset.mem_filter.1 hσ₂).2.symm.trans hφ1)
    have hpw : Set.PairwiseDisjoint
        (((Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁)) : Set (F →ₐ[ℚ] ℂ))
        (extEmbs F E) := by
      intro φ₁ _ φ₂ _ hne
      exact Finset.disjoint_left.2 fun σ h1 h2 ↦
        hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hdisj_union, Finset.prod_union hdisj, Finset.prod_biUnion hpw]
  have h_all_cross_rhs :
      (∏ σ₁ : E →ₐ[ℚ] ℂ, ∏ φ₂ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁),
          pairDist F p (restrictEmb σ₁) φ₂) =
        ‖(NumberField.discr F : ℂ_[p])‖ ^ Module.finrank F E := by
    have h_part_E : (Finset.univ : Finset (E →ₐ[ℚ] ℂ)) =
        (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).biUnion (extEmbs F E) := by
      ext σ; simp [extEmbs]
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (F →ₐ[ℚ] ℂ)) : Set (F →ₐ[ℚ] ℂ))
        (extEmbs F E) := by
      intro φ₁ _ φ₂ _ hne
      exact Finset.disjoint_left.2 fun σ h1 h2 ↦
        hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have hcard_ext (φ : F →ₐ[ℚ] ℂ) : (extEmbs F E φ).card = Module.finrank F E := by
      let : Algebra F ℂ := φ.toRingHom.toAlgebra
      have : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ by
        change algebraMap ℚ ℂ q = φ (algebraMap ℚ F q); simp)
      let eExt : (extEmbs F E φ) ≃ (E →ₐ[F] ℂ) :=
        { toFun := fun σ ↦
        { toRingHom := σ.1.toRingHom
          commutes' := fun a ↦ AlgHom.congr_fun (Finset.mem_filter.1 σ.2).2 a }
          invFun := fun τ ↦ ⟨τ.restrictScalars ℚ, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            ext a; exact τ.commutes a⟩⟩
          left_inv := fun σ ↦ Subtype.ext (by ext y; rfl)
          right_inv := fun τ ↦ by ext y; rfl }
      rw [← Fintype.card_coe, Fintype.card_congr eExt, AlgHom.card F E ℂ]
    rw [h_part_E, Finset.prod_biUnion hpw]
    have h_inner (φ₁ : F →ₐ[ℚ] ℂ) :
        (∏ σ₁ ∈ extEmbs F E φ₁, ∏ φ₂ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁),
            pairDist F p (restrictEmb σ₁) φ₂) =
          (∏ φ₂ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase φ₁, pairDist F p φ₁ φ₂) ^
            Module.finrank F E := by
      rw [Finset.prod_congr rfl fun σ₁ hσ₁ ↦ by rw [(Finset.mem_filter.1 hσ₁).2],
        Finset.prod_const, hcard_ext φ₁]
    rw [Finset.prod_congr rfl fun φ₁ _ ↦ h_inner φ₁, Finset.prod_pow,
      prod_pairDist_eq_norm_discr F p]
  have h_tower_norm :
      ‖(NumberField.discr E : ℂ_[p])‖ =
        ‖((Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 E)) : ℕ) : ℂ_[p])‖ *
          ‖(NumberField.discr F : ℂ_[p])‖ ^ Module.finrank F E := by
    have hnat := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      F (𝓞 F) E (𝓞 E)
    have hcast : ‖((NumberField.discr E).natAbs : ℂ_[p])‖ = ‖(NumberField.discr E : ℂ_[p])‖ := by
      rcases Int.natAbs_eq (NumberField.discr E) with h | h
      · conv_rhs => rw [h, Int.cast_natCast]
      · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
    have hcastF : ‖((NumberField.discr F).natAbs : ℂ_[p])‖ = ‖(NumberField.discr F : ℂ_[p])‖ := by
      rcases Int.natAbs_eq (NumberField.discr F) with h | h
      · conv_rhs => rw [h, Int.cast_natCast]
      · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
    rw [← hcast, ← hcastF, hnat, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  -- Combine into `LHS = A * B ≤ A' * B' = LHS` with `A ≤ A'`, `B ≤ B'`, all `> 0`!
  set A := ∏ σ₁ : E →ₐ[ℚ] ℂ, ∏ σ₂ ∈ (extEmbs F E (restrictEmb σ₁)).erase σ₁, pairDist E p σ₁ σ₂
  set A' := ‖((Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 E)) : ℕ) : ℂ_[p])‖
  set B := ∏ σ₁ : E →ₐ[ℚ] ℂ,
    ∏ φ₂ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁),
      ∏ σ₂ ∈ extEmbs F E φ₂, pairDist E p σ₁ σ₂
  set B' := ‖(NumberField.discr F : ℂ_[p])‖ ^ Module.finrank F E
  have hAB_eq : A * B = A' * B' := by
    have h1 : A * B = ∏ σ₁ : E →ₐ[ℚ] ℂ, ∏ σ₂ ∈ Finset.univ.erase σ₁, pairDist E p σ₁ σ₂ := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun σ₁ _ ↦ (h_part_inner σ₁).symm
    rw [h1, prod_pairDist_eq_norm_discr E p, h_tower_norm]
  have hA_pos : 0 < A := Finset.prod_pos fun σ₁ _ ↦ Finset.prod_pos fun σ₂ hσ₂ ↦
    pairDist_pos_of_ne (Finset.mem_erase.1 hσ₂).1.symm
  have hB_pos : 0 < B := Finset.prod_pos fun σ₁ _ ↦ Finset.prod_pos fun φ₂ hφ₂ ↦
    Finset.prod_pos fun σ₂ hσ₂ ↦ pairDist_pos_of_ne fun heq ↦
      (Finset.mem_erase.1 hφ₂).1 ((Finset.mem_filter.1 hσ₂).2.symm.trans (congrArg restrictEmb heq.symm))
  have hB_le : B ≤ B' := by
    rw [← h_all_cross_rhs]
    exact prod_le_prod_of_nonneg (fun σ₁ _ ↦ Finset.prod_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ pairDist_nonneg _ _) fun σ₁ _ ↦ h_cross_le σ₁
  have hA_eq : A = A' := by
    apply le_antisymm h_same_le
    by_contra hlt
    push Not at hlt
    have : A * B < A' * B' :=
      (mul_lt_mul_of_pos_right hlt hB_pos).trans_le
        (mul_le_mul_of_nonneg_left hB_le (norm_nonneg _))
    linarith
  have hB_eq : B = B' := by
    apply mul_left_cancel₀ hA_pos.ne'
    rw [hAB_eq, hA_eq]
  refine ⟨fun σ₁ φ₂ hφ₂ ↦ ?_, hA_eq⟩
  -- Every individual factor in `B ≤ B'` must equal its upper bound!
  apply le_antisymm ((h_upper σ₁).1 φ₂ hφ₂)
  by_contra hlt
  push Not at hlt
  have h_inner_lt :
      (∏ φ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁),
          ∏ σ₂ ∈ extEmbs F E φ, pairDist E p σ₁ σ₂) <
        ∏ φ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁),
          pairDist F p (restrictEmb σ₁) φ := by
    have hmem : φ₂ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁) :=
      Finset.mem_erase.2 ⟨hφ₂, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
    have hrest_pos : 0 < ∏ φ ∈ ((Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁)).erase φ₂,
        ∏ σ₂ ∈ extEmbs F E φ, pairDist E p σ₁ σ₂ :=
      Finset.prod_pos fun φ hφ ↦ Finset.prod_pos fun σ₂ hσ₂ ↦
        pairDist_pos_of_ne fun heq ↦
          (Finset.mem_erase.1 (Finset.mem_erase.1 hφ).2).1
            ((Finset.mem_filter.1 hσ₂).2.symm.trans (congrArg restrictEmb heq.symm))
    have hrest_le :
        (∏ φ ∈ ((Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁)).erase φ₂,
            ∏ σ₂ ∈ extEmbs F E φ, pairDist E p σ₁ σ₂) ≤
          ∏ φ ∈ ((Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ₁)).erase φ₂,
            pairDist F p (restrictEmb σ₁) φ :=
      prod_le_prod_of_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pairDist_nonneg _ _)
        fun φ hφ ↦ (h_upper σ₁).1 φ (Finset.mem_erase.1 (Finset.mem_erase.1 hφ).2).1
    exact (mul_lt_mul_of_pos_right hlt hrest_pos).trans_le
      (mul_le_mul_of_nonneg_left hrest_le (pairDist_nonneg _ _))
  have hB_lt : B < B' := by
    rw [← h_all_cross_rhs]
    dsimp only [B]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ σ₁),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ₁)]
    have hrest_pos : 0 < ∏ σ ∈ Finset.univ.erase σ₁,
        ∏ φ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ),
          ∏ σ₂ ∈ extEmbs F E φ, pairDist E p σ σ₂ :=
      Finset.prod_pos fun σ _ ↦ Finset.prod_pos fun φ hφ ↦ Finset.prod_pos fun σ₂ hσ₂ ↦
        pairDist_pos_of_ne fun heq ↦
          (Finset.mem_erase.1 hφ).1 ((Finset.mem_filter.1 hσ₂).2.symm.trans (congrArg restrictEmb heq.symm))
    have hrest_le :
        (∏ σ ∈ Finset.univ.erase σ₁,
            ∏ φ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ),
              ∏ σ₂ ∈ extEmbs F E φ, pairDist E p σ σ₂) ≤
          ∏ σ ∈ Finset.univ.erase σ₁,
            ∏ φ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase (restrictEmb σ),
              pairDist F p (restrictEmb σ) φ :=
      prod_le_prod_of_nonneg (fun σ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ pairDist_nonneg _ _) fun σ _ ↦ h_cross_le σ
    exact (mul_lt_mul_of_pos_right h_inner_lt hrest_pos).trans_le
      (mul_le_mul_of_nonneg_left hrest_le (Finset.prod_nonneg fun _ _ ↦ pairDist_nonneg _ _))
  linarith

/-- The cardinality of `extEmbs F E φ` equals `[E : F]` for ANY number field extension `F ⊆ E`. -/
lemma card_extEmbs (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (φ : F →ₐ[ℚ] ℂ) : (extEmbs F E φ).card = Module.finrank F E := by
  let : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ by
    change algebraMap ℚ ℂ q = φ (algebraMap ℚ F q); simp)
  let eExt : (extEmbs F E φ) ≃ (E →ₐ[F] ℂ) :=
    { toFun := fun σ ↦
        { toRingHom := σ.1.toRingHom
          commutes' := fun a ↦ AlgHom.congr_fun (Finset.mem_filter.1 σ.2).2 a }
      invFun := fun τ ↦ ⟨τ.restrictScalars ℚ, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        ext a; exact τ.commutes a⟩⟩
      left_inv := fun σ ↦ Subtype.ext (by ext y; rfl)
      right_inv := fun τ ↦ by ext y; rfl }
  rw [← Fintype.card_coe, Fintype.card_congr eExt, AlgHom.card F E ℂ]

/-- Every `ℚ`-embedding `φ : F →ₐ[ℚ] ℂ` extends to at least one `ℚ`-embedding `τ : E →ₐ[ℚ] ℂ`. -/
lemma exists_extEmb (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (φ : F →ₐ[ℚ] ℂ) : ∃ τ : E →ₐ[ℚ] ℂ, restrictEmb (F := F) τ = φ := by
  have hpos : 0 < (extEmbs F E φ).card := by
    rw [card_extEmbs F E φ]; exact Module.finrank_pos
  obtain ⟨τ, hτ⟩ := Finset.card_pos.1 hpos
  exact ⟨τ, (Finset.mem_filter.1 hτ).2⟩

end RelativeTower

/-! ## §3. Bottom CM Field `P.F / k` Galois Cross-Pair Product Identity -/

section BottomCrossProduct

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- For any CM field `E`, complex-conjugating an embedding `σ : E →ₐ[ℚ] ℂ` preserves `pairDist`
pointwise, because `star : 𝓞 E ≃+* 𝓞 E` is a ring automorphism of `𝓞 E` (`map_star_complex`). -/
lemma pairDist_conj_eq {E : Type} [Field E] [CMType E]
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (σ₁ σ₂ : E →ₐ[ℚ] ℂ) :
    pairDist E p ((starRingEnd ℂ).comp σ₁.toRingHom).toRatAlgHom
      ((starRingEnd ℂ).comp σ₂.toRingHom).toRatAlgHom =
      pairDist E p σ₁ σ₂ := by
  have hle : ∀ (τ₁ τ₂ : E →ₐ[ℚ] ℂ),
      pairDist E p ((starRingEnd ℂ).comp τ₁.toRingHom).toRatAlgHom
        ((starRingEnd ℂ).comp τ₂.toRingHom).toRatAlgHom ≤ pairDist E p τ₁ τ₂ := by
    intro τ₁ τ₂
    rw [pairDist_le_iff]
    intro a
    change ‖(New.ιₚ (star (τ₁.toRingHom (a : E)) - star (τ₂.toRingHom (a : E))) : ℂ_[p])‖ ≤
      pairDist E p τ₁ τ₂
    rw [← New.map_star_complex τ₁.toRingHom (a : E), ← New.map_star_complex τ₂.toRingHom (a : E)]
    exact norm_iota_sub_le_pairDist τ₁ τ₂ (star a)
  apply le_antisymm (hle σ₁ σ₂)
  have h2 := hle ((starRingEnd ℂ).comp σ₁.toRingHom).toRatAlgHom
    ((starRingEnd ℂ).comp σ₂.toRingHom).toRatAlgHom
  have hinv (τ : E →ₐ[ℚ] ℂ) :
      ((starRingEnd ℂ).comp
        (((starRingEnd ℂ).comp τ.toRingHom).toRatAlgHom).toRingHom).toRatAlgHom = τ := by
    ext x; simp
  rwa [hinv σ₁, hinv σ₂] at h2

/-- The cross-pair product of `pairDist P.F p` for a bottom CM type `Φ : P.BottomCMType`:
`(∏_{φ₁ ∈ Φ} ∏_{φ₂ ∉ Φ} pairDist P.F p φ₁ φ₂) * (∏_{φ₁ ∉ Φ} ∏_{φ₂ ∈ Φ} pairDist P.F p φ₁ φ₂)`. -/
def crossBottomProd (P : New.Parameters k) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (Φ : P.BottomCMType) : ℝ :=
  (∏ φ₁ ∈ Φ.1, ∏ φ₂ ∈ Φ.1ᶜ, pairDist P.F p φ₁ φ₂) *
    (∏ φ₁ ∈ Φ.1ᶜ, ∏ φ₂ ∈ Φ.1, pairDist P.F p φ₁ φ₂)

lemma absNorm_differentIdeal_k_F (P : New.Parameters k) :
    Ideal.absNorm (differentIdeal (𝓞 k) (𝓞 P.F)) = P.d := by
  have hnat := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    k (𝓞 k) P.F (𝓞 P.F)
  rw [P.finrank_k_F, P.natAbs_discr_F_eq] at hnat
  have hdk_pos : 0 < (NumberField.discr k).natAbs ^ 2 :=
    pow_pos (Int.natAbs_pos.2 (NumberField.discr_ne_zero k)) 2
  exact Nat.eq_of_mul_eq_mul_right hdk_pos (by rw [← hnat, mul_comm])

/-- Exact conjugate-pair product on `P.F`: `∏_{φ : P.F →ₐ[ℚ] ℂ} pairDist P.F p φ (P.conjEmb φ) = ‖(P.d : ℂ_[p])‖`. -/
lemma prod_pairDist_conjEmb_F (P : New.Parameters k) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    (∏ φ : P.F →ₐ[ℚ] ℂ, pairDist P.F p φ (P.conjEmb φ)) = ‖(P.d : ℂ_[p])‖ := by
  have hsame := (prod_pairDist_tower_eq k P.F p).2
  rw [absNorm_differentIdeal_k_F P] at hsame
  rw [← hsame]
  refine Finset.prod_congr rfl fun φ _ ↦ ?_
  have herase : (extEmbs k P.F (restrictEmb φ)).erase φ = {P.conjEmb φ} := by
    ext φ'
    simp only [Finset.mem_erase, extEmbs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hne, hres⟩
      have hrow : P.embRow φ' = P.embRow φ := by
        have hemb : (P.embRow φ').embedding = (P.embRow φ).embedding := by
          ext a
          rw [P.embRow_embedding, P.embRow_embedding]
          exact AlgHom.congr_fun hres a
        rw [← InfinitePlace.mk_embedding (P.embRow φ'), hemb, InfinitePlace.mk_embedding]
      rcases P.eq_or_eq_conjEmb_of_embRow_eq hrow with h | h
      · exact absurd h hne
      · exact h
    · rintro rfl
      refine ⟨P.conjEmb_ne_self φ, ?_⟩
      ext a
      change (P.conjEmb φ) (algebraMap k P.F a) = φ (algebraMap k P.F a)
      rw [← P.embRow_embedding, P.embRow_conjEmb, P.embRow_embedding]
  rw [herase, Finset.prod_singleton]

/-- Exact non-conjugate-pair product on `P.F`: equals `‖(NumberField.discr k : ℂ_[p])‖ ^ 2`. -/
lemma prod_pairDist_nonConj_F (P : New.Parameters k) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    (∏ φ₁ : P.F →ₐ[ℚ] ℂ,
      ∏ φ₂ ∈ ((Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)).erase φ₁).erase (P.conjEmb φ₁),
        pairDist P.F p φ₁ φ₂) =
      ‖(NumberField.discr k : ℂ_[p])‖ ^ 2 := by
  have hall := prod_pairDist_eq_norm_discr P.F p
  have hconj := prod_pairDist_conjEmb_F P p
  have hsplit :
      (∏ φ₁ : P.F →ₐ[ℚ] ℂ, ∏ φ₂ ∈ Finset.univ.erase φ₁, pairDist P.F p φ₁ φ₂) =
        (∏ φ₁ : P.F →ₐ[ℚ] ℂ, pairDist P.F p φ₁ (P.conjEmb φ₁)) *
          (∏ φ₁ : P.F →ₐ[ℚ] ℂ,
            ∏ φ₂ ∈ ((Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)).erase φ₁).erase (P.conjEmb φ₁),
              pairDist P.F p φ₁ φ₂) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun φ₁ _ ↦ ?_
    have hmem : P.conjEmb φ₁ ∈ (Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)).erase φ₁ :=
      Finset.mem_erase.2 ⟨P.conjEmb_ne_self φ₁, Finset.mem_univ _⟩
    exact (Finset.mul_prod_erase _ _ hmem).symm
  have hd_norm_eq : ‖(NumberField.discr P.F : ℂ_[p])‖ =
      ‖(P.d : ℂ_[p])‖ * ‖(NumberField.discr k : ℂ_[p])‖ ^ 2 := by
    have hcastF : ‖((NumberField.discr P.F).natAbs : ℂ_[p])‖ = ‖(NumberField.discr P.F : ℂ_[p])‖ := by
      rcases Int.natAbs_eq (NumberField.discr P.F) with h | h
      · conv_rhs => rw [h, Int.cast_natCast]
      · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
    have hcastk : ‖((NumberField.discr k).natAbs : ℂ_[p])‖ = ‖(NumberField.discr k : ℂ_[p])‖ := by
      rcases Int.natAbs_eq (NumberField.discr k) with h | h
      · conv_rhs => rw [h, Int.cast_natCast]
      · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
    rw [← hcastF, ← hcastk, P.natAbs_discr_F_eq, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
      mul_comm]
  have hd_ne : ‖(P.d : ℂ_[p])‖ ≠ 0 := norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 P.d_prime.pos.ne')
  apply mul_left_cancel₀ hd_ne
  rw [← hconj, ← hsplit, hall, hd_norm_eq, hconj]

/-- **Exact geometric mean of `crossBottomProd` over ALL `2 ^ [k : ℚ]` bottom CM types:**
`∏ Φ : P.BottomCMType, crossBottomProd P p Φ = (‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^ Fintype.card P.BottomCMType`. -/
theorem prod_crossBottomProd_eq (P : New.Parameters k) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    (∏ Φ : P.BottomCMType, crossBottomProd P p Φ) =
      (‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^ Fintype.card P.BottomCMType := by
  -- Express `crossBottomProd P p Φ` as a product over ALL `φ₁ ≠ φ₂` of an indicator!
  have h_rewrite (Φ : P.BottomCMType) :
      crossBottomProd P p Φ =
        ∏ φ₁ : P.F →ₐ[ℚ] ℂ, ∏ φ₂ ∈ Finset.univ.erase φ₁,
          if (φ₁ ∈ Φ.1 ↔ φ₂ ∉ Φ.1) then pairDist P.F p φ₁ φ₂ else 1 := by
    have hsplit_all :
        (∏ φ₁ : P.F →ₐ[ℚ] ℂ, ∏ φ₂ ∈ Finset.univ.erase φ₁,
          if (φ₁ ∈ Φ.1 ↔ φ₂ ∉ Φ.1) then pairDist P.F p φ₁ φ₂ else 1) =
        (∏ φ₁ ∈ Φ.1, ∏ φ₂ ∈ Finset.univ.erase φ₁,
          if (φ₁ ∈ Φ.1 ↔ φ₂ ∉ Φ.1) then pairDist P.F p φ₁ φ₂ else 1) *
        (∏ φ₁ ∈ Φ.1ᶜ, ∏ φ₂ ∈ Finset.univ.erase φ₁,
          if (φ₁ ∈ Φ.1 ↔ φ₂ ∉ Φ.1) then pairDist P.F p φ₁ φ₂ else 1) := by
      have hunion : (Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)) = Φ.1 ∪ Φ.1ᶜ := (Finset.union_compl Φ.1).symm
      rw [hunion, Finset.prod_union disjoint_compl_right]
    rw [hsplit_all]
    dsimp only [crossBottomProd]
    congr 1
    · refine Finset.prod_congr rfl fun φ₁ hφ₁ ↦ ?_
      have hsub : Φ.1ᶜ ⊆ (Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)).erase φ₁ := by
        intro φ₂ hφ₂
        exact Finset.mem_erase.2 ⟨fun heq ↦ (Finset.mem_compl.1 hφ₂) (heq ▸ hφ₁), Finset.mem_univ _⟩
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun φ₂ hφ₂ ↦ ?_
        have hnot : φ₂ ∉ Φ.1 := Finset.mem_compl.1 hφ₂
        exact (ite_eq_left (by simp [hφ₁, hnot])).symm
      · intro φ₂ _ hnot
        have hmem : φ₂ ∈ Φ.1 := by simpa using hnot
        exact ite_eq_right (by simp [hφ₁, hmem])
    · refine Finset.prod_congr rfl fun φ₁ hφ₁ ↦ ?_
      have hnot₁ : φ₁ ∉ Φ.1 := Finset.mem_compl.1 hφ₁
      have hsub : Φ.1 ⊆ (Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)).erase φ₁ := by
        intro φ₂ hφ₂
        exact Finset.mem_erase.2 ⟨fun heq ↦ hnot₁ (heq ▸ hφ₂), Finset.mem_univ _⟩
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun φ₂ hφ₂ ↦ ?_
        exact (ite_eq_left (by simp [hnot₁, hφ₂])).symm
      · intro φ₂ _ hnot₂
        exact ite_eq_right (by simp [hnot₁, hnot₂])
  -- Swap outer `∏ Φ` with inner `∏ φ₁, ∏ φ₂ ≠ φ₁`!
  have hswap :
      (∏ Φ : P.BottomCMType, crossBottomProd P p Φ) =
        ∏ φ₁ : P.F →ₐ[ℚ] ℂ, ∏ φ₂ ∈ Finset.univ.erase φ₁,
          (pairDist P.F p φ₁ φ₂) ^
            ((Finset.univ.filter fun Φ : P.BottomCMType ↦ (φ₁ ∈ Φ.1 ↔ φ₂ ∉ Φ.1)).card) := by
    rw [Finset.prod_congr rfl fun Φ _ ↦ h_rewrite Φ, Finset.prod_comm]
    refine Finset.prod_congr rfl fun φ₁ _ ↦ ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun φ₂ _ ↦ ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  -- Count the filter size for conjugate pairs (`= card BottomCMType`) and non-conjugate pairs (`= card / 2`)!
  have hcard_conj (φ₁ : P.F →ₐ[ℚ] ℂ) :
      (Finset.univ.filter fun Φ : P.BottomCMType ↦ (φ₁ ∈ Φ.1 ↔ P.conjEmb φ₁ ∉ Φ.1)).card =
        Fintype.card P.BottomCMType := by
    have hall : (Finset.univ.filter fun Φ : P.BottomCMType ↦ (φ₁ ∈ Φ.1 ↔ P.conjEmb φ₁ ∉ Φ.1)) =
        Finset.univ := by
      ext Φ; simp [Φ.2 φ₁]
    rw [hall, Finset.card_univ]
  have hcard_nonConj (φ₁ φ₂ : P.F →ₐ[ℚ] ℂ) (hne₁ : φ₂ ≠ φ₁) (hne₂ : φ₂ ≠ P.conjEmb φ₁) :
      2 * (Finset.univ.filter fun Φ : P.BottomCMType ↦ (φ₁ ∈ Φ.1 ↔ φ₂ ∉ Φ.1)).card =
        Fintype.card P.BottomCMType := by
    have hrow_ne : P.embRow φ₂ ≠ P.embRow φ₁ := fun hrow ↦ by
      rcases P.eq_or_eq_conjEmb_of_embRow_eq hrow with h | h
      · exact hne₁ h
      · exact hne₂ h
    let ε : InfinitePlace k → ℤˣ := Function.update 1 (P.embRow φ₁) (-1)
    let f : P.BottomCMType → P.BottomCMType := fun Φ ↦ P.galActCMType (P.signFlipAut ε) Φ
    have hf_mem (Φ : P.BottomCMType) (φ : P.F →ₐ[ℚ] ℂ) :
        φ ∈ (f Φ).1 ↔ (if ε (P.embRow φ) = 1 then φ else P.conjEmb φ) ∈ Φ.1 := by
      change φ ∈ Φ.1.image (P.galActEmb (P.signFlipAut ε)) ↔ _
      constructor
      · rintro h
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h
        rw [P.galActEmb_signFlipAut]
        by_cases hε : ε (P.embRow τ) = 1
        · rw [ite_eq_left hε, ite_eq_left hε]; exact hτ
        · rw [ite_eq_right hε, P.embRow_conjEmb, ite_eq_right hε, P.conjEmb_conjEmb]; exact hτ
      · intro h
        refine Finset.mem_image.2 ⟨if ε (P.embRow φ) = 1 then φ else P.conjEmb φ, h, ?_⟩
        rw [P.galActEmb_signFlipAut]
        by_cases hε : ε (P.embRow φ) = 1
        · rw [ite_eq_left hε, ite_eq_left hε]
        · rw [ite_eq_right hε, P.embRow_conjEmb, ite_eq_right hε, P.conjEmb_conjEmb]
    have hf_inv : Function.Involutive f := by
      intro Φ
      apply Subtype.ext
      ext φ
      rw [hf_mem, hf_mem]
      by_cases hε : ε (P.embRow φ) = 1
      · simp [hε]
      · simp [hε, P.embRow_conjEmb, P.conjEmb_conjEmb]
    have hε1 : ε (P.embRow φ₁) ≠ 1 := by simp [ε]
    have hε2 : ε (P.embRow φ₂) = 1 := by simp [ε, hrow_ne]
    have hf_φ₁ (Φ : P.BottomCMType) : φ₁ ∈ (f Φ).1 ↔ φ₁ ∉ Φ.1 := by
      rw [hf_mem, ite_eq_right hε1, Φ.2 (P.conjEmb φ₁), P.conjEmb_conjEmb]
    have hf_φ₂ (Φ : P.BottomCMType) : φ₂ ∈ (f Φ).1 ↔ φ₂ ∈ Φ.1 := by
      rw [hf_mem, ite_eq_left hε2]
    let S := Finset.univ.filter fun Φ : P.BottomCMType ↦ (φ₁ ∈ Φ.1 ↔ φ₂ ∉ Φ.1)
    have hbij : S.card = Sᶜ.card := by
      refine Finset.card_bij (fun Φ _ ↦ f Φ) ?_ (fun _ _ _ _ h ↦ hf_inv.injective h) ?_
      · intro Φ hΦ
        have hP : φ₁ ∈ Φ.1 ↔ φ₂ ∉ Φ.1 := (Finset.mem_filter.1 hΦ).2
        simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and, hf_φ₁, hf_φ₂]
        tauto
      · intro Φ hΦ
        have hnotP : ¬(φ₁ ∈ Φ.1 ↔ φ₂ ∉ Φ.1) := by
          simpa only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and] using hΦ
        refine ⟨f Φ, ?_, hf_inv Φ⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hf_φ₁, hf_φ₂]
        tauto
    have hsum : S.card + Sᶜ.card = Fintype.card P.BottomCMType := by
      rw [Finset.card_add_card_compl, Fintype.card]
    dsimp only [S] at hbij hsum
    omega
  -- Square both sides to avoid dividing by 2!
  have hsq :
      (∏ Φ : P.BottomCMType, crossBottomProd P p Φ) ^ 2 =
        ((‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^ Fintype.card P.BottomCMType) ^ 2 := by
    rw [hswap, ← Finset.prod_pow]
    have hinner (φ₁ : P.F →ₐ[ℚ] ℂ) :
        (∏ φ₂ ∈ Finset.univ.erase φ₁,
            (pairDist P.F p φ₁ φ₂) ^
              (Finset.univ.filter fun Φ : P.BottomCMType ↦ (φ₁ ∈ Φ.1 ↔ φ₂ ∉ Φ.1)).card) ^ 2 =
          (pairDist P.F p φ₁ (P.conjEmb φ₁)) ^ (2 * Fintype.card P.BottomCMType) *
            (∏ φ₂ ∈ ((Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)).erase φ₁).erase (P.conjEmb φ₁),
              pairDist P.F p φ₁ φ₂) ^ Fintype.card P.BottomCMType := by
      have hmem : P.conjEmb φ₁ ∈ (Finset.univ : Finset (P.F →ₐ[ℚ] ℂ)).erase φ₁ :=
        Finset.mem_erase.2 ⟨P.conjEmb_ne_self φ₁, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hmem, mul_pow, hcard_conj φ₁, ← pow_mul, mul_comm _ 2]
      congr 1
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun φ₂ hφ₂ ↦ ?_
      rw [← pow_mul, mul_comm _ 2,
        hcard_nonConj φ₁ φ₂ (Finset.mem_erase.1 (Finset.mem_erase.1 hφ₂).2).1
          (Finset.mem_erase.1 hφ₂).1]
    rw [Finset.prod_congr rfl fun φ₁ _ ↦ hinner φ₁, Finset.prod_mul_distrib,
      Finset.prod_pow, Finset.prod_pow, prod_pairDist_conjEmb_F P p, prod_pairDist_nonConj_F P p]
    ring
  have h_lhs_nn : 0 ≤ ∏ Φ : P.BottomCMType, crossBottomProd P p Φ :=
    Finset.prod_nonneg fun Φ _ ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pairDist_nonneg _ _)
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pairDist_nonneg _ _)
  have h_rhs_nn : 0 ≤ (‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^
      Fintype.card P.BottomCMType := by positivity
  nlinarith [sq_abs (∏ Φ : P.BottomCMType, crossBottomProd P p Φ),
    sq_abs ((‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^ Fintype.card P.BottomCMType)]

end BottomCrossProduct

/-! ## §4. Exact Stage-`s` Within-`Φ_s` Discriminant Norm Identity `(L2)` & `h_idx` Bridge -/

section StageIndex

open AlgebraicGeometry

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- If `L : IntermediateField ℚ ℂ` contains the image of `Φ τ` for all `τ : P.Φ s`, then
`galoisClosureC P.F ≤ L` automatically (via `P.mem_vacuumBottomCMType_iff` and `map_star_complex`). -/
lemma galoisClosureC_F_le_of_stageEmbs (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ}
    (emb : P.Φ s → (P.E s →+* L)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x) :
    New.galoisClosureC P.F ≤ L := by
  rw [New.galoisClosureC_eq_iSup_fieldRange]
  refine iSup_le fun φ ↦ ?_
  rintro z ⟨x, rfl⟩
  let φ_alg : P.F →ₐ[ℚ] ℂ := φ.toRatAlgHom
  have h_mem_of_vac (ψ : P.F →ₐ[ℚ] ℂ) (hψ : ψ ∈ P.vacuumBottomCMType.1) (y : P.F) :
      ψ y ∈ L := by
    obtain ⟨τ, hτ_res⟩ := exists_extEmb P.F (P.E s) ψ
    obtain ⟨v, hv⟩ := (P.mem_vacuumBottomCMType_iff s τ).1
      (by change restrictEmb (F := P.F) τ ∈ _; rw [hτ_res]; exact hψ)
    have heq : ψ y = (emb v (algebraMap P.F (P.E s) y) : ℂ) := by
      rw [hemb v, ← hv]
      exact (AlgHom.congr_fun hτ_res y).symm
    rw [heq]
    exact (emb v (algebraMap P.F (P.E s) y)).2
  by_cases hφ : φ_alg ∈ P.vacuumBottomCMType.1
  · exact h_mem_of_vac φ_alg hφ x
  · have hconj : P.conjEmb φ_alg ∈ P.vacuumBottomCMType.1 :=
      (P.vacuumBottomCMType.2 (P.conjEmb φ_alg)).2 (by rwa [P.conjEmb_conjEmb])
    change φ x ∈ L
    have heq : φ x = (P.conjEmb φ_alg) (star x) := by
      change φ x = star (φ (star x))
      rw [New.map_star_complex, star_star]
    rw [heq]
    exact h_mem_of_vac (P.conjEmb φ_alg) hconj (star x)

/-- **Exact natural-number discriminant norm identity at stage `s` (`erh-31` Record 74 `(L2)`):**
for EVERY totally real `k`, EVERY `P : Parameters k`, EVERY stage `s`, and EVERY number field
`L : IntermediateField ℚ ℂ` containing the stage embeddings `Φ τ` (`τ : P.Φ s`):
`(Ideal.absNorm (∏ τ₁, ∏ τ₂ ∈ univ.erase τ₁, diffIdeal (emb τ₁) (emb τ₂))) ^ 2 * ((NumberField.discr k).natAbs * P.d) ^ (Module.finrank P.F (P.E s) * Module.finrank ℚ L) = (NumberField.discr (P.E s)).natAbs ^ (Module.finrank ℚ L)`. -/
theorem absNorm_prod_diffIdeal_stageCMType_sq_mul_eq (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x) :
    (Ideal.absNorm (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁, diffIdeal (emb τ₁) (emb τ₂))) ^ 2 *
        ((NumberField.discr k).natAbs * P.d) ^ (Module.finrank P.F (P.E s) * Module.finrank ℚ L) =
      (NumberField.discr (P.E s)).natAbs ^ Module.finrank ℚ L := by
  let I_stage : Ideal (𝓞 L) :=
    ∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁, diffIdeal (emb τ₁) (emb τ₂)
  have h_emb_inj : Function.Injective emb := fun τ₁ τ₂ h ↦ by
    have hΦ : Φ τ₁ = Φ τ₂ := RingHom.ext fun x ↦ by
      rw [← hemb τ₁ x, ← hemb τ₂ x, h]
    simpa only [mk_Φ] using congrArg InfinitePlace.mk hΦ
  have hI_ne_bot : I_stage ≠ ⊥ := by
    have hprod_ne : ∀ (t : Finset (P.Φ s)),
        (∏ τ₁ ∈ t, ∏ τ₂ ∈ Finset.univ.erase τ₁, diffIdeal (emb τ₁) (emb τ₂)) ≠ ⊥ := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        rw [Finset.prod_insert ha]
        refine mul_ne_zero ?_ ih
        have hinner : ∀ (v : Finset (P.Φ s)), (∀ b ∈ v, b ≠ a) →
            (∏ τ₂ ∈ v, diffIdeal (emb a) (emb τ₂)) ≠ ⊥ := by
          intro v hv
          induction v using Finset.induction_on with
          | empty => simp
          | insert b w hb ihw =>
            rw [Finset.prod_insert hb]
            exact mul_ne_zero
              (diffIdeal_ne_bot_of_ne (fun heq ↦ hv b (Finset.mem_insert_self b w) (h_emb_inj heq).symm))
              (ihw fun c hc ↦ hv c (Finset.mem_insert_of_mem hc))
        exact hinner _ fun b hb ↦ (Finset.mem_erase.1 hb).1
    exact hprod_ne Finset.univ
  have hLHS_pos : 0 < (Ideal.absNorm I_stage) ^ 2 *
      ((NumberField.discr k).natAbs * P.d) ^ (Module.finrank P.F (P.E s) * Module.finrank ℚ L) := by
    have h1 : 0 < Ideal.absNorm I_stage :=
      Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.2 hI_ne_bot)
    have h2 : 0 < (NumberField.discr k).natAbs := Int.natAbs_pos.2 (NumberField.discr_ne_zero k)
    exact mul_pos (pow_pos h1 2) (pow_pos (mul_pos h2 P.d_prime.pos) _)
  have hRHS_pos : 0 < (NumberField.discr (P.E s)).natAbs ^ Module.finrank ℚ L :=
    pow_pos (Int.natAbs_pos.2 (NumberField.discr_ne_zero (P.E s))) _
  -- Check equal `ℂ_[p]`-norms at EVERY rational prime `p`!
  have h_gal_le : New.galoisClosureC P.F ≤ L := galoisClosureC_F_le_of_stageEmbs P s emb hemb
  let K_F := New.galoisClosureC P.F
  let inclKF : K_F →ₐ[ℚ] L := IntermediateField.inclusion h_gal_le
  let : Algebra K_F L := inclKF.toRingHom.toAlgebra
  have : IsScalarTower ℚ K_F L := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ by
    change algebraMap ℚ L q = inclKF (algebraMap ℚ K_F q); simp)
  -- Every `ρ : L →ₐ[ℚ] ℂ` preserves `K_F` (since `K_F = ⨆ σ, σ.fieldRange`).
  have h_img_KF (ρ : L →ₐ[ℚ] ℂ) (x : K_F) : ρ (inclKF x) ∈ K_F := by
    let M : IntermediateField ℚ ℂ :=
      { carrier := { z : ℂ | ∃ hz : z ∈ K_F, ρ (inclKF ⟨z, hz⟩) ∈ K_F }
        add_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          refine ⟨K_F.add_mem ha hb, ?_⟩
          have h1 : (⟨a + b, K_F.add_mem ha hb⟩ : K_F) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [h1, map_add, map_add]; exact K_F.add_mem ha' hb'
        zero_mem' := ⟨K_F.zero_mem, by
          have h0 : (⟨0, K_F.zero_mem⟩ : K_F) = 0 := rfl
          rw [h0, map_zero, map_zero]; exact K_F.zero_mem⟩
        mul_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          refine ⟨K_F.mul_mem ha hb, ?_⟩
          have h1 : (⟨a * b, K_F.mul_mem ha hb⟩ : K_F) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
          rw [h1, map_mul, map_mul]; exact K_F.mul_mem ha' hb'
        one_mem' := ⟨K_F.one_mem, by
          have h1 : (⟨1, K_F.one_mem⟩ : K_F) = 1 := rfl
          rw [h1, map_one, map_one]; exact K_F.one_mem⟩
        inv_mem' := by
          rintro a ⟨ha, ha'⟩
          refine ⟨K_F.inv_mem ha, ?_⟩
          have h1 : (⟨a⁻¹, K_F.inv_mem ha⟩ : K_F) = (⟨a, ha⟩ : K_F)⁻¹ := rfl
          rw [h1, map_inv₀, map_inv₀]; exact K_F.inv_mem ha'
        algebraMap_mem' := fun q ↦ ⟨K_F.algebraMap_mem q, by
          have h1 : (⟨algebraMap ℚ ℂ q, K_F.algebraMap_mem q⟩ : K_F) = algebraMap ℚ K_F q := rfl
          rw [h1, AlgHom.commutes, AlgHom.commutes]; exact K_F.algebraMap_mem q⟩ }
    have hKF_le_M : K_F ≤ M := by
      rw [show K_F = ⨆ σ : P.F →+* ℂ, σ.toRatAlgHom.fieldRange from
        New.galoisClosureC_eq_iSup_fieldRange P.F]
      refine iSup_le fun σ ↦ ?_
      rintro _ ⟨a, rfl⟩
      refine ⟨New.mem_galoisClosureC P.F σ a, ?_⟩
      let σ' : P.F →+* ℂ := ρ.toRingHom.comp (inclKF.toRingHom.comp (New.toGaloisClosureC P.F σ).toRingHom)
      exact New.mem_galoisClosureC P.F σ' a
    exact (hKF_le_M x.2).2
  let γOf (ρ : L →ₐ[ℚ] ℂ) : Gal(K_F / ℚ) :=
    let hom : K_F →ₐ[ℚ] K_F :=
      { toFun := fun x ↦ ⟨ρ (inclKF x), h_img_KF ρ x⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y ↦ Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y ↦ Subtype.ext (by simp)
        commutes' := fun q ↦ Subtype.ext (by simp) }
    AlgEquiv.ofBijective hom ⟨hom.injective,
      (LinearMap.injective_iff_surjective (f := hom.toLinearMap)).1 hom.injective⟩
  let ΦOf (ρ : L →ₐ[ℚ] ℂ) : P.BottomCMType := P.galActCMType (γOf ρ) P.vacuumBottomCMType
  -- Show `γOf` has constant fiber size `[L : K_F]` and `ΦOf` has constant fiber size!
  have h_gamma_fib (γ₀ : Gal(K_F / ℚ)) :
      (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ γOf ρ = γ₀).card =
        Module.finrank K_F L := by
    have hset : (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ γOf ρ = γ₀) =
        extEmbs K_F L (K_F.val.comp γ₀.toAlgHom) := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, extEmbs]
      constructor
      · intro hγ
        ext x
        exact congrArg (fun g : Gal(K_F / ℚ) ↦ (g x : ℂ)) hγ
      · intro hres
        apply AlgEquiv.ext
        intro x
        apply Subtype.ext
        exact AlgHom.congr_fun hres x
    rw [hset, card_extEmbs K_F L]
  have h_gal_fib (Φ₁ Φ₂ : P.BottomCMType) :
      (Finset.univ.filter fun γ : Gal(K_F / ℚ) ↦
        P.galActCMType γ P.vacuumBottomCMType = Φ₁).card =
      (Finset.univ.filter fun γ : Gal(K_F / ℚ) ↦
        P.galActCMType γ P.vacuumBottomCMType = Φ₂).card := by
    obtain ⟨g, hg⟩ := P.exists_gal_map_bottomCMType Φ₁ Φ₂
    refine Finset.card_bij (fun γ _ ↦ g * γ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro γ hγ
      have h1 : P.galActCMType γ P.vacuumBottomCMType = Φ₁ := (Finset.mem_filter.1 hγ).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      ext σ
      change σ ∈ P.vacuumBottomCMType.1.image (P.galActEmb (g * γ)) ↔ _
      rw [← hg]
      change σ ∈ P.vacuumBottomCMType.1.image (P.galActEmb (g * γ)) ↔
        σ ∈ Φ₁.1.image (P.galActEmb g)
      rw [← h1]
      change σ ∈ P.vacuumBottomCMType.1.image (P.galActEmb (g * γ)) ↔
        σ ∈ (P.vacuumBottomCMType.1.image (P.galActEmb γ)).image (P.galActEmb g)
      rw [Finset.image_image]
      have hcomp : P.galActEmb (g * γ) = P.galActEmb g ∘ P.galActEmb γ :=
        funext (P.galActEmb_mul g γ)
      rw [hcomp]
    · intro γ hγ
      have h2 : P.galActCMType γ P.vacuumBottomCMType = Φ₂ := (Finset.mem_filter.1 hγ).2
      refine ⟨g⁻¹ * γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left g γ⟩
      have hmul : P.galActCMType (g⁻¹ * γ) P.vacuumBottomCMType =
          P.galActCMType g⁻¹ (P.galActCMType γ P.vacuumBottomCMType) := by
        apply Subtype.ext; ext τ
        change τ ∈ P.vacuumBottomCMType.1.image (P.galActEmb (g⁻¹ * γ)) ↔
          τ ∈ (P.vacuumBottomCMType.1.image (P.galActEmb γ)).image (P.galActEmb g⁻¹)
        rw [Finset.image_image]
        have hcomp : P.galActEmb (g⁻¹ * γ) = P.galActEmb g⁻¹ ∘ P.galActEmb γ :=
          funext (P.galActEmb_mul g⁻¹ γ)
        rw [hcomp]
      have hinv : P.galActCMType g⁻¹ Φ₂ = Φ₁ := by
        rw [← hg]
        apply Subtype.ext; ext τ
        change τ ∈ (Φ₁.1.image (P.galActEmb g)).image (P.galActEmb g⁻¹) ↔ τ ∈ Φ₁.1
        rw [Finset.image_image]
        have hcomp : P.galActEmb g⁻¹ ∘ P.galActEmb g = id := by
          funext u; change P.galActEmb g⁻¹ (P.galActEmb g u) = u
          rw [← P.galActEmb_mul, inv_mul_cancel, P.galActEmb_one]
        rw [hcomp, Finset.image_id]
      rw [hmul, h2, hinv]
  have h_const_fib (Φ₁ Φ₂ : P.BottomCMType) :
      (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Φ₁).card =
        (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Φ₂).card := by
    have h_decom (Φ : P.BottomCMType) :
        (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Φ).card =
          (Finset.univ.filter fun γ : Gal(K_F / ℚ) ↦
            P.galActCMType γ P.vacuumBottomCMType = Φ).card *
            Module.finrank K_F L := by
      have hbiU : (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Φ) =
          (Finset.univ.filter fun γ : Gal(K_F / ℚ) ↦
            P.galActCMType γ P.vacuumBottomCMType = Φ).biUnion
            (fun γ ↦ Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ γOf ρ = γ) := by
        ext ρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, ΦOf]
        exact ⟨fun h ↦ ⟨γOf ρ, h, rfl⟩, fun ⟨_, h, hγ⟩ ↦ hγ ▸ h⟩
      have hdisj : Set.PairwiseDisjoint
          ((Finset.univ.filter fun γ : Gal(K_F / ℚ) ↦
            P.galActCMType γ P.vacuumBottomCMType = Φ) : Set (Gal(K_F / ℚ)))
          (fun γ ↦ Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ γOf ρ = γ) := by
        intro γ₁ _ γ₂ _ hne
        exact Finset.disjoint_left.2 fun ρ h1 h2 ↦
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      rw [hbiU, Finset.card_biUnion hdisj,
        Finset.sum_congr rfl fun γ _ ↦ h_gamma_fib γ, Finset.sum_const, smul_eq_mul]
    rw [h_decom Φ₁, h_decom Φ₂, h_gal_fib Φ₁ Φ₂]
  have h_fiber_card : ∀ Φ : P.BottomCMType,
      (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Φ).card * Fintype.card P.BottomCMType =
        Module.finrank ℚ L := by
    intro Φ
    have hsum : ∑ Φ' : P.BottomCMType, (Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Φ').card =
        Module.finrank ℚ L := by
      rw [← AlgHom.card ℚ L ℂ, ← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1
        ext ρ; simp
      · intro Φ₁ _ Φ₂ _ hne
        exact Finset.disjoint_left.2 fun ρ h1 h2 ↦
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [← hsum, Finset.sum_congr rfl fun Φ' _ ↦ h_const_fib Φ' Φ, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm]
  -- Now prove equality of `ℂ_[p]`-norms at every prime `p`!
  have h_norm_eq (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] :
      ‖(((Ideal.absNorm I_stage) ^ 2 *
          ((NumberField.discr k).natAbs * P.d) ^
            (Module.finrank P.F (P.E s) * Module.finrank ℚ L) : ℕ) : ℂ_[p])‖ =
        ‖(((NumberField.discr (P.E s)).natAbs ^ Module.finrank ℚ L : ℕ) : ℂ_[p])‖ := by
    -- For each `ρ : L →ₐ[ℚ] ℂ`, let `S ρ` be the image of `P.Φ s` under `ρ ∘ emb`.
    let fEmb (ρ : L →ₐ[ℚ] ℂ) (τ : P.Φ s) : P.E s →ₐ[ℚ] ℂ :=
      (ρ.toRingHom.comp (emb τ)).toRatAlgHom
    have hfEmb_inj (ρ : L →ₐ[ℚ] ℂ) : Function.Injective (fEmb ρ) := fun τ₁ τ₂ h ↦
      h_emb_inj (RingHom.ext fun x ↦ ρ.injective (AlgHom.congr_fun h x))
    let S (ρ : L →ₐ[ℚ] ℂ) : Finset (P.E s →ₐ[ℚ] ℂ) := Finset.univ.image (fEmb ρ)
    -- Step A: `S ρ = Finset.univ.filter (fun σ ↦ restrictEmb (F := P.F) σ ∈ (ΦOf ρ).1)`!
    have hS_eq (ρ : L →ₐ[ℚ] ℂ) :
        S ρ = Finset.univ.filter fun σ : P.E s →ₐ[ℚ] ℂ ↦
          restrictEmb (F := P.F) σ ∈ (ΦOf ρ).1 := by
      have hsub : S ρ ⊆ Finset.univ.filter fun σ : P.E s →ₐ[ℚ] ℂ ↦
          restrictEmb (F := P.F) σ ∈ (ΦOf ρ).1 := by
        intro σ hσ
        obtain ⟨τ, _, rfl⟩ := Finset.mem_image.1 hσ
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have hτ_vac : restrictEmb (F := P.F) (Φ τ).toRatAlgHom ∈ P.vacuumBottomCMType.1 :=
          (P.mem_vacuumBottomCMType_iff s (Φ τ).toRatAlgHom).2 ⟨τ, rfl⟩
        refine Finset.mem_image.2 ⟨restrictEmb (F := P.F) (Φ τ).toRatAlgHom, hτ_vac, ?_⟩
        ext x
        change (γOf ρ (New.toGaloisClosureC P.F
          (restrictEmb (F := P.F) (Φ τ).toRatAlgHom).toRingHom x) : ℂ) =
          ρ (emb τ (algebraMap P.F (P.E s) x))
        have hval : (inclKF (New.toGaloisClosureC P.F
            (restrictEmb (F := P.F) (Φ τ).toRatAlgHom).toRingHom x) : ℂ) =
            (emb τ (algebraMap P.F (P.E s) x) : ℂ) := by
          change (New.toGaloisClosureC P.F
            (restrictEmb (F := P.F) (Φ τ).toRatAlgHom).toRingHom x : ℂ) = _
          rw [hemb τ]
          rfl
        have h_eq_L : inclKF (New.toGaloisClosureC P.F
            (restrictEmb (F := P.F) (Φ τ).toRatAlgHom).toRingHom x) =
            emb τ (algebraMap P.F (P.E s) x) := Subtype.ext hval
        change ρ (inclKF _) = _
        rw [h_eq_L]
      refine Finset.eq_of_subset_of_card_le hsub ?_
      have hcard_S : (S ρ).card = Fintype.card (P.Φ s) := by
        rw [Finset.card_image_of_injective _ (hfEmb_inj ρ), Finset.card_univ]
      have hcard_rhs : (Finset.univ.filter fun σ : P.E s →ₐ[ℚ] ℂ ↦
          restrictEmb (F := P.F) σ ∈ (ΦOf ρ).1).card =
          (ΦOf ρ).1.card * Module.finrank P.F (P.E s) := by
        have hbiU : (Finset.univ.filter fun σ : P.E s →ₐ[ℚ] ℂ ↦
            restrictEmb (F := P.F) σ ∈ (ΦOf ρ).1) = (ΦOf ρ).1.biUnion (extEmbs P.F (P.E s)) := by
          ext σ; simp [extEmbs]
        have hdisj : Set.PairwiseDisjoint ((ΦOf ρ).1 : Set (P.F →ₐ[ℚ] ℂ))
            (extEmbs P.F (P.E s)) := by
          intro φ₁ _ φ₂ _ hne
          exact Finset.disjoint_left.2 fun σ h1 h2 ↦
            hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
        rw [hbiU, Finset.card_biUnion hdisj,
          Finset.sum_congr rfl fun φ _ ↦ card_extEmbs P.F (P.E s) φ, Finset.sum_const, smul_eq_mul]
      rw [hcard_S, hcard_rhs, P.card_bottomCMType_val (ΦOf ρ)]
      have hcard_Φ : 2 * Fintype.card (P.Φ s) = Module.finrank ℚ (P.E s) :=
        (New.finrank_eq_two_mul_card_infinitePlace (P.E s)).symm
      have hmul := Module.finrank_mul_finrank ℚ P.F (P.E s)
      have hmulF := Module.finrank_mul_finrank ℚ k P.F
      rw [P.finrank_k_F] at hmulF
      have h1 : 2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s)) =
          Module.finrank ℚ (P.E s) := by
        calc 2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s))
            = (Module.finrank ℚ k * 2) * Module.finrank P.F (P.E s) := by ring
          _ = Module.finrank ℚ P.F * Module.finrank P.F (P.E s) := by rw [hmulF]
          _ = Module.finrank ℚ (P.E s) := hmul
      omega
    -- Step B: At each fixed `ρ`, compute `W_ρ ^ 2 * (crossBottomProd P p (ΦOf ρ)) ^ [E:F] = ‖D_E‖`.
    let W (ρ : L →ₐ[ℚ] ℂ) : ℝ :=
      ∏ σ₁ ∈ S ρ, ∏ σ₂ ∈ (S ρ).erase σ₁, pairDist (P.E s) p σ₁ σ₂
    have hW_compl (ρ : L →ₐ[ℚ] ℂ) :
        (∏ σ₁ ∈ (S ρ)ᶜ, ∏ σ₂ ∈ (S ρ)ᶜ.erase σ₁, pairDist (P.E s) p σ₁ σ₂) = W ρ := by
      let conjE : (P.E s →ₐ[ℚ] ℂ) → (P.E s →ₐ[ℚ] ℂ) :=
        fun σ ↦ ((starRingEnd ℂ).comp σ.toRingHom).toRatAlgHom
      have hconj_inv : Function.Involutive conjE := fun σ ↦ by ext x; simp [conjE]
      have hconj_res (σ : P.E s →ₐ[ℚ] ℂ) :
          restrictEmb (F := P.F) (conjE σ) = P.conjEmb (restrictEmb (F := P.F) σ) := by
        ext x; rfl
      have hconj_mem (σ : P.E s →ₐ[ℚ] ℂ) : conjE σ ∈ S ρ ↔ σ ∈ (S ρ)ᶜ := by
        rw [Finset.mem_compl, hS_eq ρ, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, hconj_res]
        exact (ΦOf ρ).2 (restrictEmb (F := P.F) σ) |>.symm |> fun h ↦ by
          have := (ΦOf ρ).2 (P.conjEmb (restrictEmb (F := P.F) σ))
          rw [P.conjEmb_conjEmb] at this
          exact this
      refine Finset.prod_bij (fun σ₁ _ ↦ conjE σ₁)
        (fun σ₁ hσ₁ ↦ (hconj_mem σ₁).2 hσ₁)
        (fun _ _ _ _ h ↦ hconj_inv.injective h)
        (fun σ₁ hσ₁ ↦ ⟨conjE σ₁, (hconj_mem (conjE σ₁)).1 (by rwa [hconj_inv]), hconj_inv σ₁⟩)
        fun σ₁ _ ↦ ?_
      refine Finset.prod_bij (fun σ₂ _ ↦ conjE σ₂) ?_
        (fun _ _ _ _ h ↦ hconj_inv.injective h) ?_ fun σ₂ _ ↦ (pairDist_conj_eq p σ₁ σ₂).symm
      · intro σ₂ hσ₂
        exact Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hσ₂).1 (hconj_inv.injective h),
          (hconj_mem σ₂).2 (Finset.mem_erase.1 hσ₂).2⟩
      · intro σ₂ hσ₂
        have hmem_S : σ₂ ∈ S ρ := (Finset.mem_erase.1 hσ₂).2
        refine ⟨conjE σ₂, Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hσ₂).1
          (by rw [← h, hconj_inv]), (hconj_mem (conjE σ₂)).1 (by rwa [hconj_inv])⟩, hconj_inv σ₂⟩
    have h_cross_rho (ρ : L →ₐ[ℚ] ℂ) :
        (∏ σ₁ ∈ S ρ, ∏ σ₂ ∈ (S ρ)ᶜ, pairDist (P.E s) p σ₁ σ₂) *
          (∏ σ₁ ∈ (S ρ)ᶜ, ∏ σ₂ ∈ S ρ, pairDist (P.E s) p σ₁ σ₂) =
        (crossBottomProd P p (ΦOf ρ)) ^ Module.finrank P.F (P.E s) := by
      have h_half : ∀ (A B : Finset (P.F →ₐ[ℚ] ℂ)), Disjoint A B →
          (∏ σ₁ ∈ A.biUnion (extEmbs P.F (P.E s)),
            ∏ σ₂ ∈ B.biUnion (extEmbs P.F (P.E s)), pairDist (P.E s) p σ₁ σ₂) =
          (∏ φ₁ ∈ A, ∏ φ₂ ∈ B, pairDist P.F p φ₁ φ₂) ^ Module.finrank P.F (P.E s) := by
        intro A B hAB
        have hpwA : Set.PairwiseDisjoint (A : Set (P.F →ₐ[ℚ] ℂ)) (extEmbs P.F (P.E s)) := by
          intro φ₁ _ φ₂ _ hne
          exact Finset.disjoint_left.2 fun σ h1 h2 ↦
            hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
        have hpwB : Set.PairwiseDisjoint (B : Set (P.F →ₐ[ℚ] ℂ)) (extEmbs P.F (P.E s)) := by
          intro φ₁ _ φ₂ _ hne
          exact Finset.disjoint_left.2 fun σ h1 h2 ↦
            hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
        rw [Finset.prod_biUnion hpwA, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun φ₁ hφ₁ ↦ ?_
        have hinner (σ₁ : P.E s →ₐ[ℚ] ℂ) (hσ₁ : σ₁ ∈ extEmbs P.F (P.E s) φ₁) :
            (∏ σ₂ ∈ B.biUnion (extEmbs P.F (P.E s)), pairDist (P.E s) p σ₁ σ₂) =
              ∏ φ₂ ∈ B, pairDist P.F p φ₁ φ₂ := by
          rw [Finset.prod_biUnion hpwB]
          refine Finset.prod_congr rfl fun φ₂ hφ₂ ↦ ?_
          have hres : restrictEmb (F := P.F) σ₁ = φ₁ := (Finset.mem_filter.1 hσ₁).2
          have hne : φ₂ ≠ restrictEmb (F := P.F) σ₁ := by
            rw [hres]
            exact fun heq ↦ Finset.disjoint_left.1 hAB hφ₁ (heq ▸ hφ₂)
          rw [(prod_pairDist_tower_eq P.F (P.E s) p).1 σ₁ φ₂ hne, hres]
        rw [Finset.prod_congr rfl hinner, Finset.prod_const, card_extEmbs P.F (P.E s) φ₁]
      have hS_biU : S ρ = (ΦOf ρ).1.biUnion (extEmbs P.F (P.E s)) := by
        rw [hS_eq ρ]; ext σ; simp [extEmbs]
      have hSc_biU : (S ρ)ᶜ = (ΦOf ρ).1ᶜ.biUnion (extEmbs P.F (P.E s)) := by
        ext σ; rw [Finset.mem_compl, hS_eq ρ]; simp [extEmbs]
      rw [hSc_biU, hS_biU, h_half _ _ disjoint_compl_right,
        h_half _ _ disjoint_compl_left, ← mul_pow]
      rfl
    have h_pointwise (ρ : L →ₐ[ℚ] ℂ) :
        W ρ ^ 2 * (crossBottomProd P p (ΦOf ρ)) ^ Module.finrank P.F (P.E s) =
          ‖(NumberField.discr (P.E s) : ℂ_[p])‖ := by
      have hW_sq : W ρ ^ 2 = W ρ *
          (∏ σ₁ ∈ (S ρ)ᶜ, ∏ σ₂ ∈ (S ρ)ᶜ.erase σ₁, pairDist (P.E s) p σ₁ σ₂) := by
        rw [sq, hW_compl ρ]
      rw [← prod_pairDist_eq_norm_discr (P.E s) p, hW_sq, ← h_cross_rho ρ]
      have hunion : (Finset.univ : Finset (P.E s →ₐ[ℚ] ℂ)) = S ρ ∪ (S ρ)ᶜ :=
        (Finset.union_compl (S ρ)).symm
      have hsplit_outer :
          (∏ σ₁ : P.E s →ₐ[ℚ] ℂ, ∏ σ₂ ∈ Finset.univ.erase σ₁, pairDist (P.E s) p σ₁ σ₂) =
            (∏ σ₁ ∈ S ρ, ∏ σ₂ ∈ Finset.univ.erase σ₁, pairDist (P.E s) p σ₁ σ₂) *
            (∏ σ₁ ∈ (S ρ)ᶜ, ∏ σ₂ ∈ Finset.univ.erase σ₁, pairDist (P.E s) p σ₁ σ₂) := by
        trans (∏ σ₁ ∈ S ρ ∪ (S ρ)ᶜ, ∏ σ₂ ∈ Finset.univ.erase σ₁, pairDist (P.E s) p σ₁ σ₂)
        · rw [← hunion]
        · exact Finset.prod_union disjoint_compl_right
      have hsplit_in (σ₁ : P.E s →ₐ[ℚ] ℂ) (hσ₁ : σ₁ ∈ S ρ) :
          (∏ σ₂ ∈ (Finset.univ : Finset (P.E s →ₐ[ℚ] ℂ)).erase σ₁, pairDist (P.E s) p σ₁ σ₂) =
            (∏ σ₂ ∈ (S ρ).erase σ₁, pairDist (P.E s) p σ₁ σ₂) *
            (∏ σ₂ ∈ (S ρ)ᶜ, pairDist (P.E s) p σ₁ σ₂) := by
        have hset : (Finset.univ : Finset (P.E s →ₐ[ℚ] ℂ)).erase σ₁ = (S ρ).erase σ₁ ∪ (S ρ)ᶜ := by
          ext σ₂
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_compl]
          by_cases h : σ₂ ∈ S ρ
          · simp [h]
          · simp [h, show σ₂ ≠ σ₁ from fun heq ↦ h (heq ▸ hσ₁)]
        have hdisj : Disjoint ((S ρ).erase σ₁) (S ρ)ᶜ :=
          Finset.disjoint_left.2 fun σ₂ h1 h2 ↦
            Finset.mem_compl.1 h2 (Finset.mem_erase.1 h1).2
        rw [hset, Finset.prod_union hdisj]
      have hsplit_out (σ₁ : P.E s →ₐ[ℚ] ℂ) (hσ₁ : σ₁ ∈ (S ρ)ᶜ) :
          (∏ σ₂ ∈ (Finset.univ : Finset (P.E s →ₐ[ℚ] ℂ)).erase σ₁, pairDist (P.E s) p σ₁ σ₂) =
            (∏ σ₂ ∈ (S ρ)ᶜ.erase σ₁, pairDist (P.E s) p σ₁ σ₂) *
            (∏ σ₂ ∈ S ρ, pairDist (P.E s) p σ₁ σ₂) := by
        have hset : (Finset.univ : Finset (P.E s →ₐ[ℚ] ℂ)).erase σ₁ = (S ρ)ᶜ.erase σ₁ ∪ S ρ := by
          ext σ₂
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_compl]
          by_cases h : σ₂ ∈ S ρ
          · simp [h, show σ₂ ≠ σ₁ from fun heq ↦ (Finset.mem_compl.1 hσ₁) (heq ▸ h)]
          · simp [h]
        have hdisj : Disjoint ((S ρ)ᶜ.erase σ₁) (S ρ) :=
          Finset.disjoint_left.2 fun σ₂ h1 h2 ↦
            Finset.mem_compl.1 (Finset.mem_erase.1 h1).2 h2
        rw [hset, Finset.prod_union hdisj]
      rw [hsplit_outer, Finset.prod_congr rfl hsplit_in, Finset.prod_congr rfl hsplit_out,
        Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    -- Step C: Identify `∏ ρ, W ρ = ‖(Ideal.absNorm I_stage : ℂ_[p])‖`!
    have hW_eq_idealDist (ρ : L →ₐ[ℚ] ℂ) : W ρ = idealDist L p I_stage ρ := by
      let fDist : Ideal (𝓞 L) →* ℝ :=
        { toFun := fun I ↦ idealDist L p I ρ
          map_one' := by rw [Ideal.one_eq_top]; exact idealDist_top ρ
          map_mul' := fun I J ↦ idealDist_mul I J ρ }
      have hI_dist : idealDist L p I_stage ρ =
          ∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁,
            pairDist (P.E s) p (fEmb ρ τ₁) (fEmb ρ τ₂) := by
        change fDist (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁, diffIdeal (emb τ₁) (emb τ₂)) = _
        rw [map_prod]
        refine Finset.prod_congr rfl fun τ₁ _ ↦ ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun τ₂ _ ↦
          idealDist_diffIdeal_eq_pairDist (emb τ₁) (emb τ₂) ρ
      rw [hI_dist]
      dsimp only [W]
      symm
      refine Finset.prod_bij (fun τ₁ _ ↦ fEmb ρ τ₁)
        (fun τ₁ _ ↦ Finset.mem_image.2 ⟨τ₁, Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h ↦ hfEmb_inj ρ h)
        (fun σ₁ hσ₁ ↦ by
          obtain ⟨τ₁, _, rfl⟩ := Finset.mem_image.1 hσ₁
          exact ⟨τ₁, Finset.mem_univ _, rfl⟩)
        fun τ₁ _ ↦ ?_
      refine Finset.prod_bij (fun τ₂ _ ↦ fEmb ρ τ₂) ?_
        (fun _ _ _ _ h ↦ hfEmb_inj ρ h) ?_ fun _ _ ↦ rfl
      · intro τ₂ hτ₂
        exact Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hτ₂).1 (hfEmb_inj ρ h),
          Finset.mem_image.2 ⟨τ₂, Finset.mem_univ _, rfl⟩⟩
      · intro σ₂ hσ₂
        obtain ⟨τ₂, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hσ₂).2
        exact ⟨τ₂, Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hσ₂).1 (congrArg (fEmb ρ) h),
          Finset.mem_univ _⟩, rfl⟩
    have hprod_W : (∏ ρ : L →ₐ[ℚ] ℂ, W ρ) = ‖((Ideal.absNorm I_stage : ℕ) : ℂ_[p])‖ := by
      rw [Finset.prod_congr rfl fun ρ _ ↦ hW_eq_idealDist ρ,
        prod_idealDist_eq_norm_absNorm L p I_stage hI_ne_bot]
    -- Step D: Multiply `h_pointwise ρ` over all `ρ : L →ₐ[ℚ] ℂ`!
    have h_mul_all := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      fun (ρ : L →ₐ[ℚ] ℂ) _ ↦ h_pointwise ρ
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, hprod_W, Finset.prod_const,
      Finset.card_univ, AlgHom.card ℚ L ℂ] at h_mul_all
    -- Evaluate `∏ ρ, crossBottomProd P p (ΦOf ρ)` using constant fiber cardinality!
    have h_prod_cross :
        (∏ ρ : L →ₐ[ℚ] ℂ, crossBottomProd P p (ΦOf ρ)) ^ Fintype.card P.BottomCMType =
          (‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^
            (Module.finrank ℚ L * Fintype.card P.BottomCMType) := by
      have hpart : (Finset.univ : Finset (L →ₐ[ℚ] ℂ)) =
          (Finset.univ : Finset P.BottomCMType).biUnion
            (fun Φ ↦ Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Φ) := by
        ext ρ; simp
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset P.BottomCMType) : Set P.BottomCMType)
          (fun Φ ↦ Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Φ) := by
        intro Φ₁ _ Φ₂ _ hne
        exact Finset.disjoint_left.2 fun ρ h1 h2 ↦
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      conv_lhs => rw [hpart, Finset.prod_biUnion hdisj]
      rw [← Finset.prod_pow]
      have h_each (Φ : P.BottomCMType) :
          (∏ ρ ∈ Finset.univ.filter fun ρ : L →ₐ[ℚ] ℂ ↦ ΦOf ρ = Φ,
            crossBottomProd P p (ΦOf ρ)) ^ Fintype.card P.BottomCMType =
            (crossBottomProd P p Φ) ^ Module.finrank ℚ L := by
        rw [Finset.prod_congr rfl fun ρ hρ ↦ by rw [(Finset.mem_filter.1 hρ).2],
          Finset.prod_const, ← pow_mul, h_fiber_card Φ]
      rw [Finset.prod_congr rfl fun Φ _ ↦ h_each Φ, Finset.prod_pow, prod_crossBottomProd_eq P p,
        ← pow_mul, mul_comm (Fintype.card P.BottomCMType) _]
    have h_prod_cross' :
        (∏ ρ : L →ₐ[ℚ] ℂ, crossBottomProd P p (ΦOf ρ)) =
          (‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^ Module.finrank ℚ L := by
      have hcard_pos : 0 < Fintype.card P.BottomCMType :=
        Fintype.card_pos_iff.2 ⟨P.vacuumBottomCMType⟩
      have h_nn1 : 0 ≤ ∏ ρ : L →ₐ[ℚ] ℂ, crossBottomProd P p (ΦOf ρ) :=
        Finset.prod_nonneg fun _ _ ↦
          mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pairDist_nonneg _ _)
            (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pairDist_nonneg _ _)
      have h_nn2 : 0 ≤ (‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^ Module.finrank ℚ L := by
        positivity
      have h_pow_eq :
          (∏ ρ : L →ₐ[ℚ] ℂ, crossBottomProd P p (ΦOf ρ)) ^ Fintype.card P.BottomCMType =
            ((‖(NumberField.discr k : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^ Module.finrank ℚ L) ^
              Fintype.card P.BottomCMType := by
        rw [h_prod_cross, ← pow_mul]
      exact (pow_left_inj₀ h_nn1 h_nn2 hcard_pos.ne').1 h_pow_eq
    rw [h_prod_cross', ← pow_mul, mul_comm (Module.finrank ℚ L) _] at h_mul_all
    have hcastk : ‖((NumberField.discr k).natAbs : ℂ_[p])‖ = ‖(NumberField.discr k : ℂ_[p])‖ := by
      rcases Int.natAbs_eq (NumberField.discr k) with h | h
      · conv_rhs => rw [h, Int.cast_natCast]
      · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
    have hcastE : ‖((NumberField.discr (P.E s)).natAbs : ℂ_[p])‖ =
        ‖(NumberField.discr (P.E s) : ℂ_[p])‖ := by
      rcases Int.natAbs_eq (NumberField.discr (P.E s)) with h | h
      · conv_rhs => rw [h, Int.cast_natCast]
      · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
    simp only [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hcastk, hcastE]
    exact h_mul_all
  -- Conclude equality in `ℕ` from equality of `ℂ_[p]`-norms at every prime `p`!
  refine Nat.eq_of_factorization_eq hLHS_pos.ne' hRHS_pos.ne' fun p ↦ ?_
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    let : New.PadicPlace p := ⟨New.complexToCp (New.exists_ringEquiv_extend
      New.mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p))
      (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl p)).injective).choose⟩
    have hnorm_fac (n : ℕ) (hn : n ≠ 0) :
        ‖(n : ℂ_[p])‖ = ((p : ℝ)⁻¹) ^ (n.factorization p) := by
      have hdecomp : n = p ^ (n.factorization p) * (n / p ^ (n.factorization p)) :=
        (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      have hcop : p.Coprime (n / p ^ (n.factorization p)) := by
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp hn
      conv_lhs => rw [hdecomp]
      rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, New.norm_p_eq_inv,
        hcop.norm_natCast_eq_one ℂ_[p], mul_one]
    have heq := h_norm_eq p
    rw [hnorm_fac _ hLHS_pos.ne', hnorm_fac _ hRHS_pos.ne'] at heq
    have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.pos)
    have hp_inv_ne_one : (p : ℝ)⁻¹ ≠ 1 :=
      ne_of_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt))
    exact StrictAnti.injective (pow_right_strictAnti₀ hp_inv_pos
      (inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt))) heq
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Exact Stage-`s` Within-`Φ_s` Discriminant Log-Norm Identity (`erh-31` Record 74 `(L2)`):**
for EVERY totally real number field `k`, EVERY `P : Parameters k`, EVERY stage `s : ℕ`, and EVERY
number field `L : IntermediateField ℚ ℂ` containing the stage embeddings `Φ τ` (`τ : P.Φ s`):
`Real.log (Ideal.absNorm (∏ τ₁, ∏ τ₂ ∈ univ.erase τ₁, diffIdeal (emb τ₁) (emb τ₂))) / [L : ℚ] = stageDiscrCorrection P s`. -/
theorem log_absNorm_prod_diffIdeal_stageCMType_eq (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x) :
    Real.log ((Ideal.absNorm
      (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁, diffIdeal (emb τ₁) (emb τ₂)) : ℕ) : ℝ) /
        (Module.finrank ℚ L : ℝ) =
      ERH.MarkedCotangent.stageDiscrCorrection P s := by
  have hnat := absNorm_prod_diffIdeal_stageCMType_sq_mul_eq P s emb hemb
  have hL_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hdk_pos : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have hd_pos : (0 : ℝ) < (P.d : ℝ) := Nat.cast_pos.2 P.d_prime.pos
  have hdE_pos : (0 : ℝ) < ((NumberField.discr (P.E s)).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero (P.E s)))
  have hI_pos : (0 : ℝ) <
      ((Ideal.absNorm (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁, diffIdeal (emb τ₁) (emb τ₂)) : ℕ) : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : Ideal.absNorm
        (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁, diffIdeal (emb τ₁) (emb τ₂)) = 0 := by
      have : ((Ideal.absNorm (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁,
          diffIdeal (emb τ₁) (emb τ₂)) : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      exact_mod_cast this
    rw [h0, zero_pow two_ne_zero, zero_mul] at hnat
    have hpos : 0 < (NumberField.discr (P.E s)).natAbs ^ Module.finrank ℚ L :=
      pow_pos (Int.natAbs_pos.2 (NumberField.discr_ne_zero (P.E s))) _
    omega
  have hreal :
      (((Ideal.absNorm (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁,
          diffIdeal (emb τ₁) (emb τ₂)) : ℕ) : ℝ)) ^ 2 *
        (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) ^
          (Module.finrank P.F (P.E s) * Module.finrank ℚ L) =
        ((NumberField.discr (P.E s)).natAbs : ℝ) ^ Module.finrank ℚ L := by
    exact_mod_cast hnat
  have hlog := congrArg Real.log hreal
  rw [Real.log_mul (pow_pos hI_pos 2).ne' (pow_pos (mul_pos hdk_pos hd_pos) _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_mul] at hlog
  dsimp only [stageDiscrCorrection]
  rw [div_eq_iff hL_pos.ne']
  have hlog' : 2 * Real.log ((Ideal.absNorm (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁,
      diffIdeal (emb τ₁) (emb τ₂)) : ℕ) : ℝ) =
      (Module.finrank ℚ L : ℝ) * Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) -
        ((Module.finrank P.F (P.E s) : ℝ) * (Module.finrank ℚ L : ℝ)) *
          Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) := by
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2] at hlog
    linarith
  linarith

/-- **One-line bridge from `erh-15`'s `(L1)` + our `(L2)` straight into `h_idx` (`(M3)`) of
`detHeight_of_faltingsHeight_marked` / `detHeight_of_eigenChart_realLattice_genericFibre_stableProductIso`!** -/
theorem h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    (idx : ℕ)
    (hL1 : idx ^ 2 =
      Ideal.absNorm (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁, diffIdeal (emb τ₁) (emb τ₂))) :
    2 * Real.log (idx : ℝ) / (Module.finrank ℚ L : ℝ) =
      ERH.MarkedCotangent.stageDiscrCorrection P s := by
  have h := log_absNorm_prod_diffIdeal_stageCMType_eq P s emb hemb
  rw [← hL1, Nat.cast_pow, Real.log_pow] at h
  simpa using h

/-- **End-to-end `hμ_det` on `erh-14`'s ONE geometric Faltings height with `h_idx` DISCHARGED via
`(L1)` + `(L2)` (`erh-31` Record 74):**
combines `detHeight_of_eigenChart_realLattice_genericFibre_stableProductIso` with
`h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal` — ZERO `κ = 1`, ZERO `IsPeriodDatum`, ZERO
`Matrix.diagonal`, ZERO `SerreTensorHeight`, ZERO free `t`, ZERO integral product isomorphism,
and ZERO manual `stageDiscrCorrection` computation! -/
theorem detHeight_of_eigenChart_realLattice_genericFibre_and_cyclicIndex
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of (𝓞 L)))}
    [New.AddObj A_s] [AlgebraicGeometry.UniversallyClosed A_s.hom]
    {d : ℕ} (hsm : AlgebraicGeometry.SmoothOfRelativeDimension d A_s.hom)
    (hembA : New.Variety.HasProjEmbedding A_s.hom)
    {L' : Type} [Field L'] [NumberField L']
    (φ_s : L →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s' A_bot' : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of (𝓞 L')))}
    [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (CategoryTheory.Over.map (New.Arakelov.intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (CategoryTheory.Over.map (New.Arakelov.intBaseOfRingHom φ_bot)).obj A_bot' ⟶
      M.A P.vacuumBottomCMType}
    (h_bc_bot : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    {X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of L'))} [New.AddObj X]
    {g_s : (CategoryTheory.Over.map (New.Arakelov.genericBase L')).obj X ⟶
      New.Arakelov.iterProd A_s' (m_pow - 1)}
    {g_bot : (CategoryTheory.Over.map (New.Arakelov.genericBase L')).obj X ⟶
      New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)}
    (hg_s : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_s)
    (hg_bot : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_bot)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : InfinitePlace (P.E s) × Unit → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (InfinitePlace (P.E s) × Unit) (InfinitePlace (P.E s) × Unit)
      (CommRingCat.of L)}
    (hz : letI := hMod; New.IsLieChart A_s (New.Arakelov.genericBase L) V z m)
    (A' : (L →+* ℂ) → CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [∀ σ, New.AddObj (A' σ)] (hMod' : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (A' σ))
    (p : ∀ σ : L →+* ℂ,
      (CategoryTheory.Over.map (New.Arakelov.complexBase σ)).obj (A' σ) ⟶ A_s)
    (hp : ∀ σ : L →+* ℂ, letI := hMod; letI := hMod' σ
      New.IsGroupBaseChange (New.Arakelov.complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : L →+* ℂ, New.Uniformisation (A' σ) (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat : ∀ σ : L →+* ℂ, (u σ).lattice = New.realLattice (P.E s) Unit)
    (χ : (L →+* ℂ) → 𝓞 (P.E s) → InfinitePlace (P.E s) × Unit → ℂ)
    (hm : ∀ (σ : L →+* ℂ) a, (m a).map σ = Matrix.diagonal (χ σ a))
    (hR : ∀ (σ : L →+* ℂ) a v, letI := hMod' σ
      (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (hχ : ∀ (σ : L →+* ℂ) (i j : InfinitePlace (P.E s) × Unit), i ≠ j →
      ∃ a : 𝓞 (P.E s), χ σ a i ≠ χ σ a j)
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hμ : ∀ (embL : L →ₐ[ℚ] ℂ) (τ : P.Φ s), letI := hMod; letI := hMod' embL.toRingHom
      μ_emb embL τ = Real.log (‖(fderiv ℂ
        (fun v ↦ New.PointFn.ofSection (z (τ, ())) (CommRingCat.of ℂ)
          ((New.Arakelov.fibrePointEquiv (hp embL.toRingHom)
            ((u embL.toRingHom).expMap v)).left))
        0 (Pi.single (τ, ()) 1))⁻¹‖ ^ 2))
    (h_int : ∀ i : InfinitePlace (P.E s) × Unit,
      (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L) ∈ New.Arakelov.lieLattice A_s z)
    (hL1 : ((Submodule.span (𝓞 L) (Set.range fun i : InfinitePlace (P.E s) × Unit ↦
        (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L))).toAddSubgroup.relIndex
          (New.Arakelov.lieLattice A_s z).toAddSubgroup) ^ 2 =
      Ideal.absNorm (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁, diffIdeal (emb τ₁) (emb τ₂))) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun embL ↦ μ_emb embL τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
        stageDiscrCorrection P s :=
  detHeight_of_eigenChart_realLattice_genericFibre_stableProductIso P s M hsm hembA φ_s φ_bot
    h_bc_s h_bc_bot hm_pow hg_s hg_bot hMod hz A' hMod' p hp u hlat χ hm hR hχ μ_emb hμ h_int
    (h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal P s emb hemb _ hL1)

/-- **Complete unconditional `(L1) + (L2)` proof of `h_idx = stageDiscrCorrection P s` (`erh-31`
Check Record 74, combining `erh-15` `relIndex_coordLattice_sq_of_cyclic_numberField` with `carbon-4`
`log_absNorm_prod_diffIdeal_stageCMType_eq`):**
for EVERY totally real `k`, EVERY `P : Parameters k`, EVERY stage `s : ℕ`, EVERY number field
`L : IntermediateField ℚ ℂ` containing the stage embeddings `Φ τ`, and ANY finitely generated
`𝓞 L`-lattice `𝓛 ⊆ L^{P.Φ s}` stable under `𝓞 (P.E s)` via `emb`, cyclic over `𝓞 (P.E s) ⊗ 𝓞 L`
modulo every maximal ideal of `𝓞 L` (`h_cyc`), and with eigenlines generated by the coordinate
vectors (`h_eig`):
`2 * Real.log [𝓛 : 𝓞_L^{P.Φ s}] / [L : ℚ] = stageDiscrCorrection P s`! -/
theorem h_idx_of_cyclic_lieLattice (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    (𝓛 : Submodule (𝓞 L) (P.Φ s → L)) (h_fg : 𝓛.FG)
    (h_stable : ∀ (a : 𝓞 (P.E s)) (x : P.Φ s → L), x ∈ 𝓛 → (fun τ ↦ emb τ a * x τ) ∈ 𝓛)
    (h_cyc : ∀ P_max : Ideal (𝓞 L), P_max.IsMaximal → ∃ m ∈ 𝓛,
      𝓛 ≤ Submodule.span (𝓞 L) (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ emb τ a * m τ) ⊔ P_max • 𝓛)
    (h_eig : ∀ (τ : P.Φ s) (y : L), Pi.single τ y ∈ 𝓛 ↔ y ∈ (algebraMap (𝓞 L) L).range) :
    2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun τ : P.Φ s ↦
      (Pi.single τ 1 : P.Φ s → L))).toAddSubgroup.relIndex 𝓛.toAddSubgroup : ℝ) /
        (Module.finrank ℚ L : ℝ) =
      ERH.MarkedCotangent.stageDiscrCorrection P s := by
  have h_inj : Function.Injective emb := fun τ₁ τ₂ h ↦ by
    have hΦ : Φ τ₁ = Φ τ₂ := RingHom.ext fun x ↦ by
      rw [← hemb τ₁ x, ← hemb τ₂ x, h]
    simpa only [mk_Φ] using congrArg InfinitePlace.mk hΦ
  have hL1 := relIndex_coordLattice_sq_of_cyclic_numberField emb h_inj 𝓛 h_fg h_stable h_cyc h_eig
  exact h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal P s emb hemb _ hL1

/-- **Automatic endomorphism stability of `New.Arakelov.lieLattice` in ANY `O`-Lie chart:**
if `hz : IsLieChart A (genericBase K) V z m` for an `O`-action on `A / Spec (𝓞 K)`, then for
every `a : O` and every `x ∈ lieLattice A z`, `(m a).mulVec x ∈ lieLattice A z`! -/
theorem _root_.New.Arakelov.lieLattice_mulVec_mem
    {K : Type} [Field K] [NumberField K]
    {A : CategoryTheory.Over (Spec (CommRingCat.of (𝓞 K)))} [New.AddObj A]
    {O : Type} [Ring O] [New.ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (CommRingCat.of K)}
    (hz : New.IsLieChart A (New.Arakelov.genericBase K) V z m) (a : O)
    {x : ι → K} (hx : x ∈ New.Arakelov.lieLattice A z) :
    (m a).mulVec x ∈ New.Arakelov.lieLattice A z := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩
    have hay : New.Arakelov.IsIntegralTangent A (a • y) := hy.smul a
    have hgen_inf : New.IsInfinitesimal
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)
        (New.Arakelov.genericTangent A y) :=
      hy.isInfinitesimal_genericTangent
    have hcoords : New.Arakelov.lieCoords A z (a • y) = (m a).mulVec (New.Arakelov.lieCoords A z y) := by
      funext i
      dsimp only [New.Arakelov.lieCoords]
      have hgt : New.Arakelov.genericTangent A (a • y) = a • New.Arakelov.genericTangent A y :=
        New.ModuleObj.comp_smul _ a y
      rw [hgt, hz.tangentCoords_smul (New.Arakelov.genDualBase_eq K) hgen_inf a]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, TrivSqZeroExt.snd_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [New.Arakelov.tangentCoords_eq_inr_snd hz (New.Arakelov.genDualBase_eq K) hgen_inf j]
      change (TrivSqZeroExt.inl (m a i j) *
        TrivSqZeroExt.inr (New.tangentCoords z (New.Arakelov.genericTangent A y) j).snd).snd = _
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, smul_eq_mul, smul_zero, add_zero]
      rfl
    rw [← hcoords]
    exact Submodule.subset_span ⟨a • y, hay, rfl⟩
  · simp
  · intro u v _ _ hu hv
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    have hsmul : (m a).mulVec (c • u) = c • (m a).mulVec u := by
      funext i
      change ∑ j, m a i j * ((c : K) * u j) = (c : K) * ∑ j, m a i j * u j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsmul]
    exact Submodule.smul_mem _ c hu

/-- **Ultimate embedding-free, integral-iso-free, `κ=1`-free, `h_idx`-free, `h_stable`-free `hμ_det`
on `erh-14`'s ONE geometric Faltings height (`N1` + `M2a` + `B4` + `B5` + `U` + `HasHeight` + `(L1)` + `(L2)`):**
for ANY abelian scheme `A_s / Spec (𝓞 L)` whose complex fibre is `P.cmVariety s` (NO projective
embedding of `A_s`!), an `𝓞 (P.E s)`-eigen-chart `z` + equivariant `realLattice` uniformisations,
cyclic Lie lattice (`h_cyc`) with integral eigenlines (`h_eig`) (`h_stable` proved automatically
from `hz` + `hm`!), and a **complex** additive stable-product isomorphism
`ε : (P.cmVariety s)^m ≅ ((M.A Φ_vac)_ℂ)^{[E_s:F]·m}`, derives the exact `hμ_det` identity on
`M.height P.vacuumBottomCMType`! -/
theorem detHeight_of_cmVariety_eigenChart_realLattice_and_cyclicLie
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : CategoryTheory.Over (Spec (CommRingCat.of (𝓞 L)))} [New.IsAbelianScheme A_s]
    (e_cm : P.cmVariety s ≅
      (CategoryTheory.Over.pullback (New.Arakelov.complexBase L.val.toRingHom)).obj A_s)
    [New.IsAdditive e_cm.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    (ε : New.Arakelov.iterProd (P.cmVariety s) (m_pow - 1) ≅
      New.Arakelov.iterProd
        ((CategoryTheory.Over.pullback
          (New.Arakelov.complexBase (M.embK P.vacuumBottomCMType))).obj
          (M.A P.vacuumBottomCMType))
        (Module.finrank P.F (P.E s) * m_pow - 1))
    [New.IsAdditive ε.hom]
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : InfinitePlace (P.E s) × Unit → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (InfinitePlace (P.E s) × Unit) (InfinitePlace (P.E s) × Unit)
      (CommRingCat.of L)}
    (hz : letI := hMod; New.IsLieChart A_s (New.Arakelov.genericBase L) V z m)
    (A' : (L →+* ℂ) → CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [∀ σ, New.AddObj (A' σ)] (hMod' : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (A' σ))
    (p : ∀ σ : L →+* ℂ,
      (CategoryTheory.Over.map (New.Arakelov.complexBase σ)).obj (A' σ) ⟶ A_s)
    (hp : ∀ σ : L →+* ℂ, letI := hMod; letI := hMod' σ
      New.IsGroupBaseChange (New.Arakelov.complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : L →+* ℂ, New.Uniformisation (A' σ) (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat : ∀ σ : L →+* ℂ, (u σ).lattice = New.realLattice (P.E s) Unit)
    (χ : (L →+* ℂ) → 𝓞 (P.E s) → InfinitePlace (P.E s) × Unit → ℂ)
    (hm : ∀ (σ : L →+* ℂ) a, (m a).map σ = Matrix.diagonal (χ σ a))
    (hχ_val : ∀ (a : 𝓞 (P.E s)) (i : InfinitePlace (P.E s) × Unit),
      χ L.val.toRingHom a i = Φ i.1 (a : P.E s))
    (hR : ∀ (σ : L →+* ℂ) a v, letI := hMod' σ
      (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (hχ : ∀ (σ : L →+* ℂ) (i j : InfinitePlace (P.E s) × Unit), i ≠ j →
      ∃ a : 𝓞 (P.E s), χ σ a i ≠ χ σ a j)
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hμ : ∀ (embL : L →ₐ[ℚ] ℂ) (τ : P.Φ s), letI := hMod; letI := hMod' embL.toRingHom
      μ_emb embL τ = Real.log (‖(fderiv ℂ
        (fun v ↦ New.PointFn.ofSection (z (τ, ())) (CommRingCat.of ℂ)
          ((New.Arakelov.fibrePointEquiv (hp embL.toRingHom)
            ((u embL.toRingHom).expMap v)).left))
        0 (Pi.single (τ, ()) 1))⁻¹‖ ^ 2))
    (h_cyc : ∀ P_max : Ideal (𝓞 L), P_max.IsMaximal →
      ∃ v ∈ New.Arakelov.lieLattice A_s (z ∘ (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm),
        New.Arakelov.lieLattice A_s (z ∘ (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm) ≤
          Submodule.span (𝓞 L) (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ emb τ a * v τ) ⊔
            P_max • New.Arakelov.lieLattice A_s
              (z ∘ (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm))
    (h_eig : ∀ (τ : P.Φ s) (y : L),
      Pi.single τ y ∈
        New.Arakelov.lieLattice A_s (z ∘ (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm) ↔
      y ∈ (algebraMap (𝓞 L) L).range) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun embL ↦ μ_emb embL τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
        stageDiscrCorrection P s := by
  let eProd : P.Φ s ≃ (InfinitePlace (P.E s) × Unit) :=
    (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm
  -- Automatic `h_stable` from `hz` + `hm` + `hχ_val` via `lieLattice_mulVec_mem`!
  have h_stable : ∀ (a : 𝓞 (P.E s)) (x : P.Φ s → L),
      x ∈ New.Arakelov.lieLattice A_s (z ∘ eProd) →
      (fun τ ↦ emb τ a * x τ) ∈ New.Arakelov.lieLattice A_s (z ∘ eProd) := by
    intro a x hx
    have hma : (m a).submatrix eProd eProd = Matrix.diagonal (fun τ : P.Φ s ↦ emb τ (a : P.E s)) := by
      ext τ₁ τ₂
      have h1 := congrFun (congrFun (hm L.val.toRingHom a) (eProd τ₁)) (eProd τ₂)
      simp only [Matrix.map_apply] at h1
      change (L.val.toRingHom (m a (eProd τ₁) (eProd τ₂)) : ℂ) = _
      rw [h1]
      by_cases h : τ₁ = τ₂
      · subst h
        simp only [Matrix.diagonal_apply_eq, eProd, Equiv.prodUnique_symm_apply]
        rw [hχ_val a (τ₁, default)]
        exact (hemb τ₁ (a : P.E s)).symm
      · simp [h, eProd.injective.ne h]
    have hz_re : letI := hMod; New.IsLieChart A_s (New.Arakelov.genericBase L) V (z ∘ eProd)
        (fun b ↦ (m b).submatrix eProd eProd) := by
      let := hMod
      exact hz.reindex eProd
    have hmem := by
      let := hMod
      exact New.Arakelov.lieLattice_mulVec_mem hz_re a hx
    rw [hma] at hmem
    convert hmem using 1
    funext τ
    exact (Matrix.mulVec_diagonal (fun τ' ↦ emb τ' (a : P.E s)) x τ).symm
  have hdiag (σ : L →+* ℂ) := by
    letI := hMod
    letI := hMod' σ
    exact New.Arakelov.isPeriodDatum_diagonal_one_of_realLattice hz (hp σ) (u σ) (hlat σ)
      (χ σ) (hm σ) (hR σ) (hχ σ)
  let t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ := fun embL τ ↦
    letI := hMod; letI := hMod' embL.toRingHom
    (fderiv ℂ (fun v ↦ New.PointFn.ofSection (z (τ, ())) (CommRingCat.of ℂ)
      ((New.Arakelov.fibrePointEquiv (hp embL.toRingHom)
        ((u embL.toRingHom).expMap v)).left))
      0 (Pi.single (τ, ()) 1))⁻¹
  have ht : ∀ embL τ, t embL τ ≠ 0 := fun embL τ ↦ (hdiag embL.toRingHom).1 (τ, ())
  have h_per : ∀ σ : L →+* ℂ,
      New.Arakelov.IsPeriodDatum A_s (z ∘ eProd) σ
        (Matrix.diagonal (t (RingHom.equivRatAlgHom L ℂ σ))) 1 := by
    intro σ
    have hre := (hdiag σ).2.reindex eProd
    convert hre using 1
    ext τ₁ τ₂
    by_cases h : τ₁ = τ₂
    · subst h
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq]
      rfl
    · simp [h, eProd.injective.ne h]
  let : New.ModuleObj ℤ A_s := New.instModuleObjInt
  have hw : New.IsLieChart A_s (New.Arakelov.genericBase L) V (z ∘ eProd)
      (fun n : ℤ ↦ (m (n : 𝓞 (P.E s))).submatrix eProd eProd) :=
    (hz.restrictInt hMod).reindex eProd
  have h_fg : (New.Arakelov.lieLattice A_s (z ∘ eProd)).FG :=
    New.Arakelov.lieLattice_fg hsm hw
  have h_int : ∀ τ : P.Φ s, (Pi.single τ 1 : P.Φ s → L) ∈ New.Arakelov.lieLattice A_s (z ∘ eProd) :=
    fun τ ↦ (h_eig τ 1).2 ⟨1, map_one _⟩
  have h_idx := h_idx_of_cyclic_lieLattice P s emb hemb (New.Arakelov.lieLattice A_s (z ∘ eProd))
    h_fg h_stable h_cyc h_eig
  exact detHeight_of_cmVariety_and_complex_stableProductIso P s M μ_emb e_cm hsm hw ht hμ h_per
    h_int h_idx hm_pow ε

/-- **Ultimate embedding-free, integral-iso-free, `κ=1`-free, `h_idx`-free, `h_stable`-free `hμ_avg`
on `erh-14`'s ONE geometric Faltings height:** combines
`detHeight_of_cmVariety_eigenChart_realLattice_and_cyclicLie` with `hμ_const` and
`hAvg : ERH.YuanZhangAveraged P M.height`. -/
theorem avgOverComplexEmbs_eq_neg_log_bigOmega_of_cmVariety_eigenChart_realLattice_and_cyclicLie
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M.height)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : CategoryTheory.Over (Spec (CommRingCat.of (𝓞 L)))} [New.IsAbelianScheme A_s]
    (e_cm : P.cmVariety s ≅
      (CategoryTheory.Over.pullback (New.Arakelov.complexBase L.val.toRingHom)).obj A_s)
    [New.IsAdditive e_cm.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    (ε : New.Arakelov.iterProd (P.cmVariety s) (m_pow - 1) ≅
      New.Arakelov.iterProd
        ((CategoryTheory.Over.pullback
          (New.Arakelov.complexBase (M.embK P.vacuumBottomCMType))).obj
          (M.A P.vacuumBottomCMType))
        (Module.finrank P.F (P.E s) * m_pow - 1))
    [New.IsAdditive ε.hom]
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : InfinitePlace (P.E s) × Unit → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (InfinitePlace (P.E s) × Unit) (InfinitePlace (P.E s) × Unit)
      (CommRingCat.of L)}
    (hz : letI := hMod; New.IsLieChart A_s (New.Arakelov.genericBase L) V z m)
    (A' : (L →+* ℂ) → CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [∀ σ, New.AddObj (A' σ)] (hMod' : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (A' σ))
    (p : ∀ σ : L →+* ℂ,
      (CategoryTheory.Over.map (New.Arakelov.complexBase σ)).obj (A' σ) ⟶ A_s)
    (hp : ∀ σ : L →+* ℂ, letI := hMod; letI := hMod' σ
      New.IsGroupBaseChange (New.Arakelov.complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : L →+* ℂ, New.Uniformisation (A' σ) (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat : ∀ σ : L →+* ℂ, (u σ).lattice = New.realLattice (P.E s) Unit)
    (χ : (L →+* ℂ) → 𝓞 (P.E s) → InfinitePlace (P.E s) × Unit → ℂ)
    (hm : ∀ (σ : L →+* ℂ) a, (m a).map σ = Matrix.diagonal (χ σ a))
    (hχ_val : ∀ (a : 𝓞 (P.E s)) (i : InfinitePlace (P.E s) × Unit),
      χ L.val.toRingHom a i = Φ i.1 (a : P.E s))
    (hR : ∀ (σ : L →+* ℂ) a v, letI := hMod' σ
      (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (hχ : ∀ (σ : L →+* ℂ) (i j : InfinitePlace (P.E s) × Unit), i ≠ j →
      ∃ a : 𝓞 (P.E s), χ σ a i ≠ χ σ a j)
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hμ : ∀ (embL : L →ₐ[ℚ] ℂ) (τ : P.Φ s), letI := hMod; letI := hMod' embL.toRingHom
      μ_emb embL τ = Real.log (‖(fderiv ℂ
        (fun v ↦ New.PointFn.ofSection (z (τ, ())) (CommRingCat.of ℂ)
          ((New.Arakelov.fibrePointEquiv (hp embL.toRingHom)
            ((u embL.toRingHom).expMap v)).left))
        0 (Pi.single (τ, ()) 1))⁻¹‖ ^ 2))
    (h_cyc : ∀ P_max : Ideal (𝓞 L), P_max.IsMaximal →
      ∃ v ∈ New.Arakelov.lieLattice A_s (z ∘ (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm),
        New.Arakelov.lieLattice A_s (z ∘ (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm) ≤
          Submodule.span (𝓞 L) (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ emb τ a * v τ) ⊔
            P_max • New.Arakelov.lieLattice A_s
              (z ∘ (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm))
    (h_eig : ∀ (τ : P.Φ s) (y : L),
      Pi.single τ y ∈
        New.Arakelov.lieLattice A_s (z ∘ (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm) ↔
      y ∈ (algebraMap (𝓞 L) L).range)
    (hμ_const : ∀ τ₁ τ₂ : P.Φ s,
      New.avgOverComplexEmbs L (fun embL ↦ μ_emb embL τ₁) =
        New.avgOverComplexEmbs L (fun embL ↦ μ_emb embL τ₂))
    (τ : P.Φ s) :
    New.avgOverComplexEmbs L (fun embL ↦ μ_emb embL τ) = -Real.log (P.bigOmega s) :=
  avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight P s M hAvg μ_emb hμ_const
    (detHeight_of_cmVariety_eigenChart_realLattice_and_cyclicLie P s M emb hemb e_cm hsm hm_pow ε
      hMod hz A' hMod' p hp u hlat χ hm hχ_val hR hχ μ_emb hμ h_cyc h_eig) τ

end StageIndex

end ERH.MarkedCotangent


