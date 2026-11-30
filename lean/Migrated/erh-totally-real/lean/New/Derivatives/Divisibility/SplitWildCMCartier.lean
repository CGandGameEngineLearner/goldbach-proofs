import New.Derivatives.Divisibility.SplitWildLines
import New.Derivatives.Divisibility.SplitWildExitFraction
import New.Derivatives.Divisibility.CMCartier
import New.Reduction.Zeros.HeckeThetaFold

/-!
# Split-wild `P.F`-CM-Cartier polydisc theorem (`p ∤ discr k`) and `p ∣ discr k` obstruction

Two complementary results on the fixed-support divisibility field `splitWild_rows` (`p ∣ P.q₁ s`,
`¬SplitsCompletely P.F p`), built cleanly on `origin/erh-params` with zero edits to non-owned files:

## Part I (`p ∤ discr k`, `p ∣ P.q₁ s`)
Even though the cyclotomic tower `P.E s = P.F(ζ_{q₁})` is wildly ramified at `p ∣ P.q₁ s`, the
intrinsic CM host `P.F = k(√−δ)` is **unramified** at `p` (`ramificationIdx_eq_one_F_of_dvd_q₁_not_dvd_discr`).
Moreover, for every `τ : P.Φ s` restricting to `τ_F : InfinitePlace P.F`:
1. `1 / (p - 1) - P.splitWildPartnerGain s p τ = P.bottomCMRadius p τ_F`
   (`one_div_sub_splitWildPartnerGain_eq_bottomCMRadius`);
2. the native CM-word radius satisfies the exact Frobenius-predecessor recurrence
   `p ^ W.predExp j * W.radius p (W.predMark j) = 1 + W.radius p j` for every prime `p ≥ 2`
   (`ERH.NativeCMWord.pow_predExp_mul_radius_predMark`);
3. therefore, any formal group coordinate map `Y : (P.Φ s × Unit) → MvPowerSeries (P.Φ s × Unit) ℂ_[p]`
   satisfying the per-coordinate `P.F`-CM-Cartier `[p]`-multiplication equation
   `Y_z(p Z) = p Y_z(Z) + Q_z(Y(Z))` (with leading terms of Cartier weight `≥ 1 + r(z|_F)`, in
   particular `Y_{z'}^{p^{predExp(z|_F)}}` with `z'|_F = predMark(z|_F)`, and `p`-divisible terms of
   weight `≥ r(z|_F)`) has **integral coefficients on the exact split-wild partner polydisc**
   (`ERH.integralCoeffs_of_cmCartier_F` and `ERH.integralCoeffs_of_predMark_law_F`), valid for ALL
   `f_q ≥ 1` and ALL `p ≥ 2` (closing the `f_q ≥ 3, |Φ_𝔓| ≥ 2` gap where uniform degree-`p^h`
   divisibility fails at degree `p`).

## Part II (`p ∣ discr k` obstruction against constant `P.localWeight` in `frobPartnerWeight`)
For every totally real field `k` and every prime `p` with `(p : ℤ) ∣ discr k` (hence `p ∣ P.q₁ s`):
1. `FrobeniusPatternAverage.frobPartnerWeight` hardcodes the averaged `P.localWeight q e`
   identically across all readings `w ∣ p`, forcing `∃ τ : P.Φ s, 0 < P.splitWildPartnerGain s p τ`
   at **every** `[PadicPlace p]` (`New.Parameters.exists_splitWildPartnerGain_pos_of_dvd_discr`);
2. via `P.signFlipAut`, there always exists an **`F`-ordinary** `ι : PadicPlace p` at which no two
   marked embeddings of `P.E s` restrict to conjugate primes of `P.F` above `p`
   (`New.Parameters.exists_ordinaryF_padicPlace_of_dvd_q₁`, directly feeding
   `SplitWildExitFraction.{exitFractionAt_eq_zero_of_ordinaryF, splitWildExitGain_eq_zero_of_ordinaryF,
   exists_rosati_unit_gap_of_ordinaryF, norm_constantCoeff_hessian_le_one_of_ordinaryF,
   integralMarkedTranslateDerivatives_one_of_ordinaryF}`);
3. at any reading with `0 < P.splitWildPartnerGain s p τ₀`, any integral rescaling of a
   multiplicative coordinate `exp(∑ c_z Z_z) - 1` at the partner radius forces
   `‖c_{(τ₀, ())}‖ ≤ p ^ (-splitWildPartnerGain s p τ₀)` (`ERH.norm_le_of_expSubst_integral_rescale`),
   recording the exact obstruction against uniform-radius partner polydiscs and motivating the
   asymmetric light-row-debited JR-002 G1–G6 bound in `SplitWildCubicalDisk.lean`.

Next consumer: `carbon-6` (`SplitWildLines.lean` / Team DIVISIBILITY aggregator) for both the
unramified `P.F`-CM-Cartier discharge and the `SplitWildExitFraction` switch at `p ∣ discr k`.
-/

noncomputable section

open New NumberField InfinitePlace MvPowerSeries Finset
open scoped Classical

/-! ### Part I: Unramified `p ∤ discr k` exact `P.F`-CM-Cartier polydisc theorem -/

namespace ERH.NativeCMWord

variable {R : Type} [Fintype R] (W : NativeCMWord R)

/-- **Exact Frobenius-predecessor recurrence for the native CM-word Cartier radius:**
for every prime `p ≥ 2` and every marked position `j : W.Mark`,
`p ^ W.predExp j * W.radius p (W.predMark j) = 1 + W.radius p j`. -/
theorem pow_predExp_mul_radius_predMark {p : ℕ} [hp : Fact p.Prime] (j : W.Mark) :
    (p : ℝ) ^ W.predExp j * W.radius p (W.predMark j) = 1 + W.radius p j := by
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  set e : ℕ := W.predExp j
  set m : W.Mark := W.predMark j
  have he_pos : 0 < e := by
    dsimp only [e, predExp]
    omega
  set k : ℕ := e - 1
  have he_eq : e = k + 1 := by omega
  have hspec := (W.predExp_eq_iff j k).1 he_eq
  have hm_val : m.1 = W.g.symm^[k] (W.g.symm j.1) := by
    change W.g.symm^[W.predExp j - 1] (W.g.symm j.1) = _
    rfl
  have hcancel : ∀ n (r : R), W.g^[n] (W.g.symm^[n] r) = r := by
    intro n
    induction n with
    | zero => intro r; rfl
    | succ n ih =>
      intro r
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        Equiv.apply_symm_apply, ih]
  have hge_m : W.g^[e] m.1 = j.1 := by
    rw [hm_val, he_eq, Function.iterate_succ_apply', hcancel k, Equiv.apply_symm_apply]
  have hno_mark : ∀ i : ℕ, 0 < i → i < e → ¬W.mark (W.g^[i] m.1) := by
    intro i hi_pos hi_lt
    have hlt_k : e - 1 - i < k := by omega
    have hrew : W.g^[i] m.1 = W.g.symm^[e - 1 - i] (W.g.symm j.1) := by
      rw [hm_val]
      have hsplit : k = i + (e - 1 - i) := by omega
      conv_lhs => rw [hsplit, Function.iterate_add_apply]
      exact hcancel i _
    rw [hrew]
    exact hspec.2 _ hlt_k
  let f (n : ℕ) : ℝ := if 0 < n ∧ W.mark (W.g^[n] m.1) then (p : ℝ)⁻¹ ^ n else 0
  have h_geom : Summable fun n : ℕ ↦ (p : ℝ)⁻¹ ^ n :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hf_summ : Summable f :=
    h_geom.of_nonneg_of_le (fun n ↦ by dsimp [f]; split_ifs <;> positivity)
      (fun n ↦ by dsimp [f]; split_ifs; exact le_rfl; positivity)
  have hsplit := hf_summ.sum_add_tsum_nat_add (e + 1)
  have hfin : ∑ n ∈ range (e + 1), f n = (p : ℝ)⁻¹ ^ e := by
    rw [Finset.sum_eq_single_of_mem e (Finset.mem_range.2 (Nat.lt_succ_self e))]
    · simp only [f, he_pos, hge_m, j.2, and_self, ↓reduceIte]
    · intro n hn hne
      have hn_lt : n < e := by
        have := Finset.mem_range.1 hn
        omega
      dsimp only [f]
      by_cases hnpos : 0 < n
      · rw [ite_eq_right (fun h ↦ hno_mark n hnpos hn_lt h.2)]
      · rw [ite_eq_right (fun h ↦ hnpos h.1)]
  have htail : (∑' n : ℕ, f (n + (e + 1))) = (p : ℝ)⁻¹ ^ e * W.radius p j := by
    unfold NativeCMWord.radius
    rw [← tsum_mul_left]
    conv_rhs => rw [← Nat.succ_injective.tsum_eq (fun n hn ↦ by cases n <;> simp_all)]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]
    have hpos1 : 0 < n + (e + 1) := by omega
    have hpos2 : 0 < n + 1 := Nat.succ_pos n
    have hiter : W.g^[n + (e + 1)] m.1 = W.g^[n + 1] j.1 := by
      rw [show n + (e + 1) = (n + 1) + e by omega, Function.iterate_add_apply, hge_m]
    rw [hiter]
    by_cases hm' : W.mark (W.g^[n + 1] j.1)
    · simp only [hpos1, hpos2, hm', and_self, ↓reduceIte]
      rw [show n + (e + 1) = e + (n + 1) by omega, pow_add]
    · simp only [hpos1, hpos2, hm', and_false, ↓reduceIte, mul_zero]
  change (p : ℝ) ^ e * (∑' n, f n) = 1 + W.radius p j
  rw [← hsplit, hfin, htail, mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp0.ne',
    one_pow, one_mul]

end ERH.NativeCMWord

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma exists_emb_F_rootNegDelta_aux (P : Parameters k) (ψ : InfinitePlace k) :
    ∃ i₀ : P.F →+* ℂ, i₀.comp (algebraMap k P.F) = ψ.embedding ∧
      i₀ P.rF = (P.rootNegDelta ψ : ℂ) := by
  let : Algebra k ℂ := ψ.embedding.toRatAlgHom.toAlgebra
  have : IsScalarTower ℚ k ℂ := .of_algebraMap_eq' ψ.embedding.toRatAlgHom.comp_algebraMap.symm
  let φ : P.F →ₐ[k] ℂ := IsAlgClosed.lift
  have hφ_k : φ.toRingHom.comp (algebraMap k P.F) = ψ.embedding := by
    ext a; exact φ.commutes a
  have hsq : (φ P.rF) ^ 2 = (P.rootNegDelta ψ : ℂ) ^ 2 := by
    rw [← map_pow, P.rF_sq, map_neg]
    have h1 := congrArg ((↑) : galoisClosureC P.F → ℂ) (P.rootNegDelta_sq ψ)
    rw [← Subalgebra.coe_pow, h1]
    change -(φ (algebraMap k P.F (P.δ : k))) = -(ψ.embedding (P.δ : k))
    rw [φ.commutes]; rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact ⟨φ.toRingHom, hφ_k, h⟩
  · refine ⟨(starRingEnd ℂ).comp φ.toRingHom, ?_, ?_⟩
    · ext a
      change starRingEnd ℂ (φ (algebraMap k P.F a)) = ψ.embedding a
      rw [φ.commutes]
      exact RingHom.congr_fun
        (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal ψ.embedding)) a
    · change starRingEnd ℂ (φ P.rF) = (P.rootNegDelta ψ : ℂ)
      rw [h, map_neg]
      change -star (P.rootNegDelta ψ : ℂ) = (P.rootNegDelta ψ : ℂ)
      rw [← P.coe_complexConjGal]
      have hc : P.complexConjGal (P.rootNegDelta ψ) = -P.rootNegDelta ψ := by
        simpa [complexConjGal] using P.signFlipAut_rootNegDelta (fun _ ↦ -1) ψ
      rw [hc]
      simp

private lemma exists_cmEmb_F_im_pos (P : Parameters k) (w : InfinitePlace P.F) :
    ∃ φ : P.F →+* ℂ, InfinitePlace.mk φ = w ∧ 0 < (φ P.rF).im := by
  let ψ : InfinitePlace k := w.comap (algebraMap k P.F)
  obtain ⟨i₀, hi₀_k, hi₀_rF⟩ := P.exists_emb_F_rootNegDelta_aux ψ
  have him : 0 < (i₀ P.rF).im := by
    rw [hi₀_rF]
    exact P.rootNegDelta_im_pos ψ
  have hmk : InfinitePlace.mk i₀ = w := by
    have hrow : P.embRow i₀.toRatAlgHom = P.embRow w.embedding.toRatAlgHom := by
      have heq_emb : (P.embRow i₀.toRatAlgHom).embedding =
          (P.embRow w.embedding.toRatAlgHom).embedding := by
        ext a
        rw [P.embRow_embedding, P.embRow_embedding]
        change i₀ (algebraMap k P.F a) = w.embedding (algebraMap k P.F a)
        rw [← RingHom.comp_apply, hi₀_k]
        have hψ : ψ.embedding = w.embedding.comp (algebraMap k P.F) := by
          have h1 : InfinitePlace.mk (w.embedding.comp (algebraMap k P.F)) = ψ := by
            dsimp only [ψ]
            rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
          rw [← h1]
          exact InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)
        rw [hψ]; rfl
      rw [← InfinitePlace.mk_embedding (P.embRow i₀.toRatAlgHom), heq_emb,
        InfinitePlace.mk_embedding]
    rcases P.eq_or_eq_conjEmb_of_embRow_eq hrow with h | h
    · have heq : i₀ = w.embedding := congrArg AlgHom.toRingHom h
      rw [heq, InfinitePlace.mk_embedding]
    · have heq : i₀ = (starRingEnd ℂ).comp w.embedding := congrArg AlgHom.toRingHom h
      rw [heq]
      exact (InfinitePlace.mk_eq_iff (K := P.F).2 (Or.inr rfl)).symm.trans (InfinitePlace.mk_embedding w)
  exact ⟨i₀, hmk, him⟩

set_option warn.classDefReducibility false in
/-- Canonical `CMType P.F` choosing the embedding with `0 < (Φ w P.rF).im` at every infinite
place `w : InfinitePlace P.F` (kept as a `def` rather than a global `instance` to avoid
typeclass diamonds). -/
noncomputable def cmTypeF (P : Parameters k) : CMType P.F where
  Φ w := (P.exists_cmEmb_F_im_pos w).choose
  mk_Φ w := (P.exists_cmEmb_F_im_pos w).choose_spec.1

lemma cmTypeF_phi_rF_im_pos (P : Parameters k) (w : InfinitePlace P.F) :
    0 < (@PlaceEmbedding.Φ P.F _ P.cmTypeF.toPlaceEmbedding w P.rF).im :=
  (P.exists_cmEmb_F_im_pos w).choose_spec.2

/-- Native CM-word Cartier radius on the intrinsic host `P.F = k(√−δ)` at prime `p`, using
`P.cmTypeF`. -/
noncomputable def bottomCMRadius (P : Parameters k) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (σ : InfinitePlace P.F) : ℝ :=
  let : CMType P.F := P.cmTypeF
  (ERH.cmFieldWord P.F p).radius p ((ERH.cmFieldWord_markEquiv P.F p).symm σ)

/-- Predecessor place on `P.F` under `ERH.cmFieldWord P.F p` (using `P.cmTypeF`). -/
noncomputable def bottomCMPredMark (P : Parameters k) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (σ : InfinitePlace P.F) : InfinitePlace P.F :=
  let : CMType P.F := P.cmTypeF
  ERH.cmFieldWord_markEquiv P.F p
    ((ERH.cmFieldWord P.F p).predMark ((ERH.cmFieldWord_markEquiv P.F p).symm σ))

/-- Predecessor Frobenius exponent on `P.F` under `ERH.cmFieldWord P.F p` (using `P.cmTypeF`). -/
noncomputable def bottomCMPredExp (P : Parameters k) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (σ : InfinitePlace P.F) : ℕ :=
  let : CMType P.F := P.cmTypeF
  (ERH.cmFieldWord P.F p).predExp ((ERH.cmFieldWord_markEquiv P.F p).symm σ)

/-- For every prime `p ∣ P.q₁ s` not dividing `discr k`, the intrinsic CM host `P.F = k(√−δ)`
is **unramified** at `p` (even though `P.E s = P.F(ζ_{q₁})` is wildly ramified at `p`). -/
theorem ramificationIdx_eq_one_F_of_dvd_q₁_not_dvd_discr (P : Parameters k) {s p : ℕ}
    [hp : Fact p.Prime] (hp_q1 : p ∣ P.q₁ s) (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k)
    (w : FinPlace P.F) (hw : (p : 𝓞 P.F) ∈ w.asIdeal) :
    w.asIdeal.ramificationIdx ℤ = 1 := by
  have hp_ne_d : p ≠ P.d := fun h ↦ P.not_dvd_d_of_dvd_q₁ hp.out hp_q1 (h ▸ dvd_rfl)
  exact ramificationIdx_eq_one_of_not_dvd_discr (P.not_dvd_discr_F hp.out hp_discr hp_ne_d) hw

private lemma cmFieldWord_g_iterate_apply {E : Type} [Field E] [CMType E] {p : ℕ}
    [Fact p.Prime] [PadicPlace p] (e : ℕ) (σ : E →+* ℂ) (x : E) :
    ((ERH.cmFieldWord E p).g^[e] σ) x =
      (((frobAt E (p := p) ^ e) (toGaloisClosureC E σ x) : galoisClosureC E) : ℂ) := by
  induction e generalizing σ with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, AlgEquiv.mul_apply]
    have h_to : toGaloisClosureC E ((ERH.cmFieldWord E p).g σ) x =
        (frobAt E (p := p)) (toGaloisClosureC E σ x) := by
      apply Subtype.ext
      rfl
    rw [h_to]

/-- **Exact identification of the unramified split-wild Cartier radius with `bottomCMRadius`
(`cmFieldWord P.F p`):**
for every prime `p ∣ P.q₁ s` with `¬(p : ℤ) ∣ discr k` and every `τ : P.Φ s`,
`1 / (p - 1) - P.splitWildPartnerGain s p τ = P.bottomCMRadius p (τ.comap (algebraMap P.F (P.E s)))`. -/
theorem one_div_sub_splitWildPartnerGain_eq_bottomCMRadius (P : Parameters k) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hp_q1 : p ∣ P.q₁ s)
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) (τ : P.Φ s) :
    1 / ((p : ℝ) - 1) - (P.splitWildPartnerGain s p τ : ℝ) =
      P.bottomCMRadius p (τ.comap (algebraMap P.F (P.E s))) := by
  let : CMType P.F := P.cmTypeF
  let τF : InfinitePlace P.F := τ.comap (algebraMap P.F (P.E s))
  let r₀ : (ERH.cmFieldWord P.F p).Mark := (ERH.cmFieldWord_markEquiv P.F p).symm τF
  have h_sub := (ERH.cmFieldWord P.F p).one_div_sub_radius_eq_tsum_exitTimes (p := p) r₀
  have h_gain := P.splitWildPartnerGain_eq_tsum τ
  have h_quad : P.quadChar (primeBelow (P.placeRow s τ) (p := p)).asIdeal = 1 :=
    P.quadChar_eq_one_of_dvd hp.out hp_q1
      ((mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeBelow (P.placeRow s τ)))
  have hΦ_F : PlaceEmbedding.Φ τF = (PlaceEmbedding.Φ τ).comp (algebraMap P.F (P.E s)) := by
    have hmk : InfinitePlace.mk ((PlaceEmbedding.Φ τ).comp (algebraMap P.F (P.E s))) = τF := by
      dsimp only [τF]
      conv_rhs => rw [← PlaceEmbedding.mk_Φ τ, InfinitePlace.comap_mk]
    have him : 0 < (((PlaceEmbedding.Φ τ).comp (algebraMap P.F (P.E s))) P.rF).im := by
      simpa [Parameters.rE] using P.phi_rE_im_pos s τ
    have hcases := InfinitePlace.mk_eq_iff.1 ((PlaceEmbedding.mk_Φ τF).trans hmk.symm)
    rcases hcases with h | h
    · exact h
    · exfalso
      have hconj := RingHom.congr_fun h P.rF
      simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply] at hconj
      have hposF : 0 < (PlaceEmbedding.Φ τF P.rF).im := P.cmTypeF_phi_rF_im_pos τF
      have hconj_im := congrArg Complex.im hconj
      simp only [Complex.conj_im] at hconj_im
      change 0 < (PlaceEmbedding.Φ τ (algebraMap P.F (P.E s) P.rF)).im at him
      linarith
  have hrF_eq : toGaloisClosureC P.F (PlaceEmbedding.Φ τF) P.rF =
      P.rootNegDelta (P.placeRow s τ) := by
    apply Subtype.ext
    change PlaceEmbedding.Φ τF P.rF = (P.rootNegDelta (P.placeRow s τ) : ℂ)
    rw [hΦ_F]
    change PlaceEmbedding.Φ τ (P.rE s) = _
    rw [P.phi_rE s τ]
    have hsq := congrArg ((↑) : galoisClosureC P.F → ℂ) (P.rootNegDelta_sq (P.placeRow s τ))
    have him_pos : 0 < (P.rootNegDelta (P.placeRow s τ) : ℂ).im :=
      P.rootNegDelta_im_pos (P.placeRow s τ)
    have hre_zero : (P.rootNegDelta (P.placeRow s τ) : ℂ).re = 0 := by
      have hstar : star (P.rootNegDelta (P.placeRow s τ) : ℂ) =
          -(P.rootNegDelta (P.placeRow s τ) : ℂ) := by
        rw [← P.coe_complexConjGal]
        have hc : P.complexConjGal (P.rootNegDelta (P.placeRow s τ)) =
            -P.rootNegDelta (P.placeRow s τ) := by
          simpa [complexConjGal] using P.signFlipAut_rootNegDelta (fun _ ↦ -1) (P.placeRow s τ)
        rw [hc]; simp
      have hre := congrArg Complex.re hstar
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
      linarith
    have him_sq : (P.rootNegDelta (P.placeRow s τ) : ℂ).im ^ 2 =
        ((P.placeRow s τ).embedding (P.δ : k)).re := by
      have hsqC : ((P.rootNegDelta (P.placeRow s τ) : ℂ)) ^ 2 =
          -(P.placeRow s τ).embedding (P.δ : k) := by
        rw [← Subalgebra.coe_pow, hsq, Subalgebra.coe_neg]
        rfl
      have h1 := congrArg Complex.re hsqC
      rw [sq, Complex.mul_re, hre_zero, zero_mul, zero_sub, ← sq, Complex.neg_re] at h1
      linarith
    have him_eq : (P.rootNegDelta (P.placeRow s τ) : ℂ).im =
        Real.sqrt ((P.placeRow s τ).embedding (P.δ : k)).re := by
      rw [← Real.sqrt_sq him_pos.le, him_sq]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_self, hre_zero]
    · simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_add, him_eq]
  have htsum_eq :
      (∑' e : ℕ, if e ∈ (ERH.cmFieldWord P.F p).exitTimes r₀ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) =
      ∑' e : ℕ, if 0 < e then
        P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
          (P.placeRow s τ) / (p : ℝ) ^ e else 0 := by
    refine tsum_congr fun e ↦ ?_
    by_cases he : 0 < e
    · rw [ite_eq_left he, P.frobPartnerWeight_primeBelow hp_discr he.ne' (P.placeRow s τ), h_quad]
      simp only [one_ne_zero, ↓reduceIte]
      have hiter : ((ERH.cmFieldWord P.F p).g^[e] r₀.1) P.rF =
          ((frobAtGal (galoisClosureC P.F) (p := p) ^ e) (P.rootNegDelta (P.placeRow s τ)) : ℂ) := by
        change ((ERH.cmFieldWord P.F p).g^[e] (PlaceEmbedding.Φ τF)) P.rF = _
        rw [cmFieldWord_g_iterate_apply e (PlaceEmbedding.Φ τF) P.rF, hrF_eq]
        rfl
      have hmark_iff : (ERH.cmFieldWord P.F p).mark ((ERH.cmFieldWord P.F p).g^[e] r₀.1) ↔
          0 < (((ERH.cmFieldWord P.F p).g^[e] r₀.1) P.rF).im := by
        set emb := (ERH.cmFieldWord P.F p).g^[e] r₀.1
        constructor
        · intro hm
          change emb = PlaceEmbedding.Φ (InfinitePlace.mk emb) at hm
          rw [hm]
          exact P.cmTypeF_phi_rF_im_pos (InfinitePlace.mk emb)
        · intro hpos
          change emb = PlaceEmbedding.Φ (InfinitePlace.mk emb)
          rcases InfinitePlace.mk_eq_iff.1 (PlaceEmbedding.mk_Φ (InfinitePlace.mk emb)).symm with h | h
          · exact h
          · exfalso
            have hconj := RingHom.congr_fun h P.rF
            simp only [ComplexEmbedding.conjugate_coe_eq] at hconj
            have hpos' := P.cmTypeF_phi_rF_im_pos (InfinitePlace.mk emb)
            have hconj_im := congrArg Complex.im hconj
            simp only [Complex.conj_im] at hconj_im
            linarith
      have hne : (((frobAtGal (galoisClosureC P.F) (p := p) ^ e)
          (P.rootNegDelta (P.placeRow s τ)) : ℂ)).im ≠ 0 := by
        rw [← hiter]
        set emb := (ERH.cmFieldWord P.F p).g^[e] r₀.1
        have hpos_δ : 0 < (emb (algebraMap k P.F (P.δ : k))).re :=
          P.δ_totPos (emb.comp (algebraMap k P.F))
        intro h0
        have hsq : (emb P.rF) ^ 2 = -emb (algebraMap k P.F (P.δ : k)) := by
          rw [← map_pow, P.rF_sq, map_neg]
        have hre := congrArg Complex.re hsq
        rw [sq, Complex.mul_re, h0, mul_zero, sub_zero, Complex.neg_re] at hre
        nlinarith [sq_nonneg (emb P.rF).re, hpos_δ]
      have hnot_mark_iff : ¬(ERH.cmFieldWord P.F p).mark ((ERH.cmFieldWord P.F p).g^[e] r₀.1) ↔
          (((frobAtGal (galoisClosureC P.F) (p := p) ^ e)
            (P.rootNegDelta (P.placeRow s τ)) : ℂ)).im < 0 := by
        rw [hmark_iff, hiter, not_lt]
        exact ⟨fun hle ↦ lt_of_le_of_ne hle hne, le_of_lt⟩
      have hexit_iff : e ∈ (ERH.cmFieldWord P.F p).exitTimes r₀ ↔
          (((frobAtGal (galoisClosureC P.F) (p := p) ^ e)
            (P.rootNegDelta (P.placeRow s τ)) : ℂ)).im < 0 := by
        change (0 < e ∧ ¬(ERH.cmFieldWord P.F p).mark ((ERH.cmFieldWord P.F p).g^[e] r₀.1)) ↔ _
        rw [and_iff_right he, hnot_mark_iff]
      by_cases hlt : (((frobAtGal (galoisClosureC P.F) (p := p) ^ e)
          (P.rootNegDelta (P.placeRow s τ)) : ℂ)).im < 0
      · rw [ite_eq_left ⟨hexit_iff.2 hlt, he⟩, ite_eq_left hlt, inv_pow, one_div]
      · rw [ite_eq_right (fun h ↦ hlt (hexit_iff.1 h.1)), ite_eq_right hlt, zero_div]
    · simp [he]
  change _ = (ERH.cmFieldWord P.F p).radius p r₀
  linarith [h_sub, h_gain, htsum_eq]

end New.Parameters

namespace ERH

open New New.Raynaud NumberField MvPowerSeries

/-- **Per-coordinate `P.F`-CM-Cartier formal-group polydisc integrality for ALL unramified
`p ∣ P.q₁ s` (`¬(p : ℤ) ∣ discr k`, arbitrary residue degree `f_q ≥ 1`, arbitrary CM type,
including `p = 2`):**
given formal coordinates `Y : (P.Φ s × Unit) → MvPowerSeries (P.Φ s × Unit) ℂ_[p]` centered at `0`,
with `P.F`-radius-respecting linear tangent and multiplication-by-`p` equation
`Y_z(p Z) = p Y_z(Z) + Q_z(Y(Z))` where every nonzero term of `Q_z` has EITHER Cartier weight
`≥ 1 + r(z|_F)` (satisfied with equality by leading Frobenius terms `Y_{z'}^{p^{predExp(z|_F)}}`)
OR `p`-divisible coefficient and weight `≥ r(z|_F)`, EVERY `Y_z` is integral on the exact
split-wild partner polydisc! -/
theorem integralCoeffs_of_cmCartier_F
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hp_q1 : p ∣ P.q₁ s)
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k)
    (Y : P.Φ s × Unit → MvPowerSeries (P.Φ s × Unit) ℂ_[p])
    (hY0 : ∀ z, constantCoeff (Y z) = 0)
    (hYlin_norm : ∀ z w, ‖coeff (Finsupp.single w 1) (Y z)‖ ≤ 1)
    (hYlin_rad : ∀ z w, coeff (Finsupp.single w 1) (Y z) ≠ 0 →
      P.bottomCMRadius p (z.1.comap (algebraMap P.F (P.E s))) ≤
        P.bottomCMRadius p (w.1.comap (algebraMap P.F (P.E s))))
    (Q : P.Φ s × Unit → MvPowerSeries (P.Φ s × Unit) (valRingCp p))
    (hQ_low : ∀ z (d : P.Φ s × Unit →₀ ℕ), d.degree < 2 → coeff d (Q z) = 0)
    (hfe : ∀ z, rescale (fun _ ↦ (p : ℂ_[p])) (Y z) =
      (p : ℂ_[p]) • Y z + (seriesToCp (Q z)).subst Y)
    (hcartier : ∀ z (d : P.Φ s × Unit →₀ ℕ), 2 ≤ d.degree → coeff d (Q z) ≠ 0 →
      let r := fun u : P.Φ s × Unit ↦ P.bottomCMRadius p (u.1.comap (algebraMap P.F (P.E s)))
      1 + r z ≤ d.sum (fun u n ↦ (n : ℝ) * r u) ∨
        ((p : valRingCp p) ∣ coeff d (Q z) ∧ r z ≤ d.sum (fun u n ↦ (n : ℝ) * r u)))
    (z : P.Φ s × Unit) :
    WildThetaDisc.IntegralCoeffs
      ((Y z).rescale (fun u ↦ (P.exists_splitWildPartnerScale s p u.1).choose)) := by
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hp_ne : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let t (u : P.Φ s × Unit) : ℂ_[p] := (P.exists_splitWildPartnerScale s p u.1).choose
  let r (u : P.Φ s × Unit) : ℝ := P.bottomCMRadius p (u.1.comap (algebraMap P.F (P.E s)))
  have ht_norm (u : P.Φ s × Unit) : ‖t u‖ = (p : ℝ) ^ (-r u) := by
    rw [(P.exists_splitWildPartnerScale s p u.1).choose_spec,
      P.one_div_sub_splitWildPartnerGain_eq_bottomCMRadius hp_q1 hp_discr u.1]
  have ht_ne (u : P.Φ s × Unit) : t u ≠ 0 := by
    intro h0; have h := ht_norm u; rw [h0, norm_zero] at h
    exact (Real.rpow_pos_of_pos hp0 _).ne' h.symm
  have hr_nn (u : P.Φ s × Unit) : 0 ≤ r u := by
    let : CMType P.F := P.cmTypeF
    exact tsum_nonneg fun j ↦ by split_ifs <;> positivity
  have ht_le_one (u : P.Φ s × Unit) : ‖t u‖ ≤ 1 := by
    rw [ht_norm]
    calc (p : ℝ) ^ (-r u) ≤ (p : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le (neg_nonpos.2 (hr_nn u))
      _ = 1 := Real.rpow_zero _
  let c (u : P.Φ s × Unit) : ℂ_[p] := (p : ℂ_[p]) * t u
  have hc_ne (u : P.Φ s × Unit) : c u ≠ 0 := mul_ne_zero hp_ne (ht_ne u)
  let W (u : P.Φ s × Unit) : MvPowerSeries (P.Φ s × Unit) ℂ_[p] := (seriesToCp (Q u)).rescale t
  have hW_bound (u : P.Φ s × Unit) (d : P.Φ s × Unit →₀ ℕ) : ‖coeff d (W u)‖ ≤ ‖c u‖ := by
    by_cases hcz : coeff d (Q u) = 0
    · dsimp only [W]
      rw [coeff_rescale]
      change ‖_ * ((coeff d (Q u) : valRingCp p) : ℂ_[p])‖ ≤ _
      rw [hcz, Subring.coe_zero, mul_zero, norm_zero]
      exact norm_nonneg _
    have hd2 : 2 ≤ d.degree := by
      by_contra hlt
      exact hcz (hQ_low u d (by omega))
    have hprod_t :
        ‖d.prod (fun j n ↦ t j ^ n)‖ = (p : ℝ) ^ (-d.sum (fun j n ↦ (n : ℝ) * r j)) := by
      rw [Finsupp.prod, norm_prod, Finsupp.sum, ← Finset.sum_neg_distrib,
        Real.rpow_sum_of_pos hp0]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [norm_pow, ht_norm, ← Real.rpow_mul_natCast hp0.le]
      congr 1; ring
    dsimp only [W, c]
    rw [coeff_rescale, norm_mul, hprod_t, norm_mul, norm_p_eq_inv, ht_norm,
      ← Real.rpow_neg_one, ← Real.rpow_add hp0]
    rcases hcartier u d hd2 hcz with hlead | ⟨⟨q0, hq0⟩, hwt⟩
    · have hc1 : ‖coeff d (seriesToCp (Q u))‖ ≤ 1 := (coeff d (Q u)).property
      refine (mul_le_of_le_one_right (Real.rpow_nonneg hp0.le _) hc1).trans ?_
      apply Real.rpow_le_rpow_of_exponent_le hp1.le
      linarith
    · have hcp : ‖coeff d (seriesToCp (Q u))‖ ≤ (p : ℝ)⁻¹ := by
        change ‖((coeff d (Q u) : valRingCp p) : ℂ_[p])‖ ≤ _
        rw [hq0, Subring.coe_mul, Subring.coe_natCast, norm_mul, norm_p_eq_inv]
        exact mul_le_of_le_one_right (by positivity) q0.property
      refine (mul_le_mul_of_nonneg_left hcp (Real.rpow_nonneg hp0.le _)).trans ?_
      rw [← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp0]
      apply Real.rpow_le_rpow_of_exponent_le hp1.le
      linarith
  let N (u : P.Φ s × Unit) : MvPowerSeries (P.Φ s × Unit) (valRingCp p) := fun d ↦
    ⟨coeff d (W u) / c u, by
      change ‖_ / _‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.2 (hc_ne u))]
      exact hW_bound u d⟩
  have hN_low (u : P.Φ s × Unit) (d : P.Φ s × Unit →₀ ℕ) (hd : d.degree < 2) : coeff d (N u) = 0 := by
    apply Subtype.ext
    change coeff d (W u) / c u = 0
    have h0 : coeff d (W u) = 0 := by
      dsimp only [W]; rw [coeff_rescale]
      change _ * ((coeff d (Q u) : valRingCp p) : ℂ_[p]) = 0
      rw [hQ_low u d hd, Subring.coe_zero, mul_zero]
    rw [h0, zero_div]
  have hNc (u : P.Φ s × Unit) : seriesToCp (N u) = (c u)⁻¹ • W u := by
    ext d; rw [coeff_smul]; change coeff d (W u) / c u = _; rw [div_eq_inv_mul]
  let Z (u : P.Φ s × Unit) : MvPowerSeries (P.Φ s × Unit) ℂ_[p] := (t u)⁻¹ • (Y u).rescale t
  have hZ0 (u : P.Φ s × Unit) : constantCoeff (Z u) = 0 := by
    dsimp only [Z]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply,
      Raynaud.constantCoeff_rescale_mv, hY0 u, mul_zero]
  have hZs : HasSubst Z := hasSubst_of_constantCoeff_zero hZ0
  have hZ1 (u : P.Φ s × Unit) (d : P.Φ s × Unit →₀ ℕ) (hd : d.degree ≤ 1) : ‖coeff d (Z u)‖ ≤ 1 := by
    by_cases h0 : d = 0
    · subst d
      rw [coeff_zero_eq_constantCoeff_apply, hZ0 u, norm_zero]; exact zero_le_one
    obtain ⟨w, hw⟩ := Finsupp.ne_iff.1 h0
    obtain ⟨d', hd'⟩ : ∃ d', d = Finsupp.single w 1 + d' := exists_add_of_le
      (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (by simpa using hw)))
    have hd'0 : d'.degree = 0 := by rw [hd', map_add, Finsupp.degree_single] at hd; omega
    rw [d'.degree_eq_zero_iff.1 hd'0, add_zero] at hd'
    rw [hd']
    dsimp only [Z]
    rw [coeff_smul, coeff_rescale, Finsupp.prod_single_index (h := fun j n ↦ t j ^ n) (pow_zero _),
      pow_one, norm_mul, norm_inv, norm_mul]
    by_cases hcz : coeff (Finsupp.single w 1) (Y u) = 0
    · rw [hcz, norm_zero, mul_zero, mul_zero]; exact zero_le_one
    have htw : ‖t w‖ ≤ ‖t u‖ := by
      rw [ht_norm, ht_norm]
      exact Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg (hYlin_rad u w hcz))
    have hmul_le : ‖t w‖ * ‖coeff (Finsupp.single w 1) (Y u)‖ ≤ ‖t u‖ :=
      (mul_le_of_le_one_right (norm_nonneg _) (hYlin_norm u w)).trans htw
    calc ‖t u‖⁻¹ * (‖t w‖ * ‖coeff (Finsupp.single w 1) (Y u)‖)
        ≤ ‖t u‖⁻¹ * ‖t u‖ := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.2 (norm_nonneg _))
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 (ht_ne u))
  have hZfe (u : P.Φ s × Unit) :
      rescale (fun _ ↦ (p : ℂ_[p])) (Z u) = (p : ℂ_[p]) • (Z u + (seriesToCp (N u)).subst Z) := by
    have hYt (j : P.Φ s × Unit) : t j • Z j = (Y j).rescale t := by
      dsimp only [Z]; rw [smul_smul, mul_inv_cancel₀ (ht_ne j), one_smul]
    have hWsubst : (W u).subst Z = ((seriesToCp (Q u)).subst Y).rescale t := by
      dsimp only [W]
      rw [Raynaud.subst_rescale_eq t hZs, show (fun j ↦ t j • Z j) = fun j ↦ (Y j).rescale t from funext hYt,
        Raynaud.rescale_subst_eq t (hasSubst_of_constantCoeff_zero hY0)]
    have hres_comm : rescale (fun _ ↦ (p : ℂ_[p])) ((Y u).rescale t) =
        (rescale (fun _ ↦ (p : ℂ_[p])) (Y u)).rescale t := by
      rw [rescale_rescale, rescale_rescale, mul_comm]
    have hresZ : rescale (fun _ ↦ (p : ℂ_[p])) (Z u) =
        (t u)⁻¹ • (rescale (fun _ ↦ (p : ℂ_[p])) (Y u)).rescale t := by
      rw [← hres_comm]
      ext d
      dsimp only [Z]
      simp only [coeff_rescale, coeff_smul]
      ring
    have hres_smul : ((p : ℂ_[p]) • Y u).rescale t = (p : ℂ_[p]) • (Y u).rescale t := by
      ext d; rw [coeff_rescale, coeff_smul, coeff_smul, coeff_rescale]; ring
    rw [hresZ, hfe u, map_add, hres_smul, hNc, subst_smul hZs, hWsubst, smul_add, smul_add]
    simp only [Z, smul_smul]
    have hcoeff_eq : (t u)⁻¹ = (p : ℂ_[p]) * (c u)⁻¹ := by
      change (t u)⁻¹ = (p : ℂ_[p]) * ((p : ℂ_[p]) * t u)⁻¹
      field_simp [hp_ne, ht_ne u]
    rw [mul_comm (t u)⁻¹ (p : ℂ_[p]), ← hcoeff_eq]
  intro d
  have hZ_le := Raynaud.norm_coeff_le_one_of_functionalEquation N hN_low Z hZ0 hZ1 hZfe z d
  have hY_eq : coeff d ((Y z).rescale t) = t z * coeff d (Z z) := by
    dsimp only [Z]
    rw [coeff_smul, ← mul_assoc, mul_inv_cancel₀ (ht_ne z), one_mul]
  rw [hY_eq, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hZ_le).trans (ht_le_one z)

/-- Explicit `predMark` + `predExp` specialisation of `integralCoeffs_of_cmCartier_F`:
if `Q_z = ∑_{z'|_F = predMark(z|_F)} c_{z,z'} X_{z'}^{p^{predExp(z|_F)}} + p · rem_z` with `rem_z`
supported on degree `≥ 2` and Cartier weight `≥ r(z|_F)`, then `Y_z` is integral on the exact
split-wild partner polydisc via `ERH.NativeCMWord.pow_predExp_mul_radius_predMark`. -/
theorem integralCoeffs_of_predMark_law_F
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hp_q1 : p ∣ P.q₁ s)
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k)
    (Y : P.Φ s × Unit → MvPowerSeries (P.Φ s × Unit) ℂ_[p])
    (hY0 : ∀ z, constantCoeff (Y z) = 0)
    (hYlin_norm : ∀ z w, ‖coeff (Finsupp.single w 1) (Y z)‖ ≤ 1)
    (hYlin_rad : ∀ z w, coeff (Finsupp.single w 1) (Y z) ≠ 0 →
      P.bottomCMRadius p (z.1.comap (algebraMap P.F (P.E s))) ≤
        P.bottomCMRadius p (w.1.comap (algebraMap P.F (P.E s))))
    (leadCoeff : (P.Φ s × Unit) → (P.Φ s × Unit) → valRingCp p)
    (hlead_supp : ∀ z z', leadCoeff z z' ≠ 0 →
      z'.1.comap (algebraMap P.F (P.E s)) = P.bottomCMPredMark p (z.1.comap (algebraMap P.F (P.E s))))
    (rem : (P.Φ s × Unit) → MvPowerSeries (P.Φ s × Unit) (valRingCp p))
    (hrem_low : ∀ z (d : P.Φ s × Unit →₀ ℕ), d.degree < 2 → coeff d (rem z) = 0)
    (hrem_wt : ∀ z (d : P.Φ s × Unit →₀ ℕ), coeff d (rem z) ≠ 0 →
      P.bottomCMRadius p (z.1.comap (algebraMap P.F (P.E s))) ≤
        d.sum (fun u n ↦ (n : ℝ) * P.bottomCMRadius p (u.1.comap (algebraMap P.F (P.E s)))))
    (Q : P.Φ s × Unit → MvPowerSeries (P.Φ s × Unit) (valRingCp p))
    (hfe : ∀ z, rescale (fun _ ↦ (p : ℂ_[p])) (Y z) =
      (p : ℂ_[p]) • Y z + (seriesToCp (Q z)).subst Y)
    (hlaw : ∀ z, Q z =
      (∑ z' : P.Φ s × Unit, leadCoeff z z' •
          (MvPowerSeries.X z' : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) ^
            p ^ P.bottomCMPredExp p (z.1.comap (algebraMap P.F (P.E s)))) +
        (p : valRingCp p) • rem z)
    (z : P.Φ s × Unit) :
    WildThetaDisc.IntegralCoeffs
      ((Y z).rescale (fun u ↦ (P.exists_splitWildPartnerScale s p u.1).choose)) := by
  let : CMType P.F := P.cmTypeF
  have hpow_ge2 (σ : InfinitePlace P.F) : 2 ≤ p ^ P.bottomCMPredExp p σ := by
    have he_pos : 0 < P.bottomCMPredExp p σ := by
      dsimp only [Parameters.bottomCMPredExp, ERH.NativeCMWord.predExp]; omega
    exact hp.out.two_le.trans (Nat.le_self_pow he_pos.ne' p)
  apply integralCoeffs_of_cmCartier_F hp_q1 hp_discr Y hY0 hYlin_norm hYlin_rad Q _ hfe _ z
  · intro u d hd
    rw [hlaw u, map_add, map_sum, coeff_smul, hrem_low u d hd, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun z' _ ↦ ?_
    rw [coeff_smul, coeff_X_pow, ite_eq_right, mul_zero]
    rintro rfl
    rw [Finsupp.degree_single] at hd
    exact absurd hd (not_lt.2 (hpow_ge2 (u.1.comap (algebraMap P.F (P.E s)))))
  · intro u d _ hcz
    by_cases hlead : ∃ z' : P.Φ s × Unit, leadCoeff u z' ≠ 0 ∧
        d = Finsupp.single z' (p ^ P.bottomCMPredExp p (u.1.comap (algebraMap P.F (P.E s))))
    · left
      dsimp only
      obtain ⟨z', hz'_ne, rfl⟩ := hlead
      have hrow_eq := hlead_supp u z' hz'_ne
      rw [Finsupp.sum_single_index (by simp), hrow_eq]
      have hrec := (ERH.cmFieldWord P.F p).pow_predExp_mul_radius_predMark (p := p)
        ((ERH.cmFieldWord_markEquiv P.F p).symm (u.1.comap (algebraMap P.F (P.E s))))
      have hrad_pred :
          P.bottomCMRadius p (P.bottomCMPredMark p (u.1.comap (algebraMap P.F (P.E s)))) =
          (ERH.cmFieldWord P.F p).radius p
            ((ERH.cmFieldWord P.F p).predMark
              ((ERH.cmFieldWord_markEquiv P.F p).symm (u.1.comap (algebraMap P.F (P.E s))))) := by
        dsimp only [Parameters.bottomCMRadius, Parameters.bottomCMPredMark]
        rw [Equiv.symm_apply_apply]
      rw [hrad_pred, Nat.cast_pow]
      exact hrec.symm.le
    · right
      have hsum0 : coeff d (∑ z' : P.Φ s × Unit, leadCoeff u z' •
          (MvPowerSeries.X z' : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) ^
            p ^ P.bottomCMPredExp p (u.1.comap (algebraMap P.F (P.E s)))) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun z' _ ↦ ?_
        rw [coeff_smul, coeff_X_pow]
        by_cases hdz : d = Finsupp.single z' (p ^ P.bottomCMPredExp p (u.1.comap (algebraMap P.F (P.E s))))
        · have hc0 : leadCoeff u z' = 0 := by
            by_contra hne; exact hlead ⟨z', hne, hdz⟩
          rw [hc0, zero_mul]
        · rw [ite_eq_right hdz, mul_zero]
      have hcoeff_eq : coeff d (Q u) = (p : valRingCp p) * coeff d (rem u) := by
        rw [hlaw u, map_add, hsum0, zero_add, coeff_smul]
      refine ⟨⟨coeff d (rem u), hcoeff_eq⟩, hrem_wt u d fun hrem0 ↦ hcz (by rw [hcoeff_eq, hrem0, mul_zero])⟩

end ERH

/-! ### Part II: Rigorous `p ∣ discr k` obstruction at ordinary readings -/

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma exists_algebraMap_k_of_star_eq (P : Parameters k) {x : P.F} (hx : star x = x) :
    ∃ c : k, algebraMap k P.F c = x := by
  have hmem : x ∈ Algebra.adjoin k ({P.rF} : Set P.F) := by
    rw [P.adjoin_rF_eq_top]; trivial
  have hform : ∀ y ∈ Algebra.adjoin k ({P.rF} : Set P.F),
      ∃ a b : k, y = algebraMap k P.F a + algebraMap k P.F b * P.rF := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases Set.mem_singleton_iff.1 hz with rfl
      exact ⟨0, 1, by simp⟩
    | algebraMap a => exact ⟨a, 0, by simp⟩
    | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨a₁, b₁, rfl⟩ := h₁
      obtain ⟨a₂, b₂, rfl⟩ := h₂
      exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; ring⟩
    | mul z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨a₁, b₁, rfl⟩ := h₁
      obtain ⟨a₂, b₂, rfl⟩ := h₂
      refine ⟨a₁ * a₂ - b₁ * b₂ * (P.δ : k), a₁ * b₂ + b₁ * a₂, ?_⟩
      have hr2 : P.rF * P.rF = -algebraMap k P.F (P.δ : k) := by rw [← sq, P.rF_sq]
      simp only [map_add, map_sub, map_mul]
      linear_combination (algebraMap k P.F b₁ * algebraMap k P.F b₂) * hr2
  obtain ⟨a, b, rfl⟩ := hform x hmem
  have hstar_k (u : k) : star (algebraMap k P.F u) = algebraMap k P.F u := by
    obtain ⟨φ⟩ : Nonempty (P.F →+* ℂ) := inferInstance
    apply φ.injective
    rw [map_star_complex]
    exact RingHom.congr_fun
      (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap k P.F)))) u
  rw [star_add, star_mul, hstar_k a, hstar_k b, P.star_rF] at hx
  have h2b : (2 : P.F) * (algebraMap k P.F b * P.rF) = 0 := by
    linear_combination -hx
  have hb0 : b = 0 := by
    have hmul0 : algebraMap k P.F b * P.rF = 0 := (mul_eq_zero.1 h2b).resolve_left two_ne_zero
    have hmb0 : algebraMap k P.F b = 0 := (mul_eq_zero.1 hmul0).resolve_right P.rF_ne_zero
    exact (algebraMap k P.F).injective (hmb0.trans (map_zero _).symm)
  exact ⟨a, by simp [hb0]⟩

/-- **Existence of an `F`-ordinary `PadicPlace p` at EVERY fixed-support prime `p ∣ P.q₁ s`
(including EVERY `p ∣ discr k`):**
for every totally real field `k`, every `P : Parameters k`, every stage `s`, and every prime
`p ∣ P.q₁ s`, there exists a `p`-adic reading `ι : PadicPlace p` at which **no two** marked
embeddings `τ₁, τ₂ : P.Φ s` restrict to conjugate primes of `P.F` above `p`.
Feeds `SplitWildExitFraction.{exitFractionAt_eq_zero_of_ordinaryF, splitWildExitGain_eq_zero_of_ordinaryF,
exists_rosati_unit_gap_of_ordinaryF, norm_constantCoeff_hessian_le_one_of_ordinaryF,
integralMarkedTranslateDerivatives_one_of_ordinaryF}` directly. -/
theorem exists_ordinaryF_padicPlace_of_dvd_q₁ (P : Parameters k) (s p : ℕ)
    [hp : Fact p.Prime] [ι₀ : PadicPlace p] (hp_q1 : p ∣ P.q₁ s) :
    ∃ ι : PadicPlace p, ∀ τ₁ τ₂ : P.Φ s,
      star (placeOfEmb (ι.ιₚ.comp ((PlaceEmbedding.Φ τ₁).comp (algebraMap P.F (P.E s))))) ≠
        placeOfEmb (ι.ιₚ.comp ((PlaceEmbedding.Φ τ₂).comp (algebraMap P.F (P.E s)))) := by
  let L := galoisClosureC P.F
  have habove (q : FinPlace k) (hq : q ∈ finPlacesAbove k p) :
      ∃ wF : FinPlace P.F, wF.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal := by
    have hinj : Function.Injective (algebraMap (𝓞 k) (𝓞 P.F)) := fun a b hab ↦
      RingOfIntegers.ext ((algebraMap k P.F).injective (congrArg ((↑) : 𝓞 P.F → P.F) hab))
    have hker : RingHom.ker (algebraMap (𝓞 k) (𝓞 P.F)) ≤ q.asIdeal := by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le
    obtain ⟨wF, hwF_prime, hwF_lies⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := 𝓞 P.F) q.asIdeal hker
    have hwF_ne : wF ≠ ⊥ := by
      intro hbot
      apply q.ne_bot
      rw [← hwF_lies, hbot]
      exact Ideal.comap_bot_of_injective _ hinj
    exact ⟨⟨wF, hwF_prime, hwF_ne⟩, hwF_lies⟩
  let chosenF (q : FinPlace k) : FinPlace P.F :=
    if hq : q ∈ finPlacesAbove k p then (habove q hq).choose else Classical.choice inferInstance
  have hchosenF_comap {q : FinPlace k} (hq : q ∈ finPlacesAbove k p) :
      (chosenF q).asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal := by
    dsimp only [chosenF]
    rw [dite_eq_left hq]
    exact (habove q hq).choose_spec
  let stdLift (ς : InfinitePlace k) : P.F →ₐ[ℚ] ℂ :=
    (P.exists_emb_F_rootNegDelta_aux ς).choose.toRatAlgHom
  have hstdLift_k (ς : InfinitePlace k) :
      (stdLift ς).toRingHom.comp (algebraMap k P.F) = ς.embedding :=
    (P.exists_emb_F_rootNegDelta_aux ς).choose_spec.1
  have hstdLift_rF (ς : InfinitePlace k) :
      stdLift ς P.rF = (P.rootNegDelta ς : ℂ) :=
    (P.exists_emb_F_rootNegDelta_aux ς).choose_spec.2
  have hstdLift_row (ς : InfinitePlace k) : P.embRow (stdLift ς) = ς := by
    have heq_emb : (P.embRow (stdLift ς)).embedding = ς.embedding := by
      ext a
      rw [P.embRow_embedding]
      exact RingHom.congr_fun (hstdLift_k ς) a
    rw [← InfinitePlace.mk_embedding (P.embRow (stdLift ς)), heq_emb, InfinitePlace.mk_embedding]
  let ε : InfinitePlace k → ℤˣ := fun ς ↦
    if placeOfEmb (ι₀.ιₚ.comp (stdLift ς).toRingHom) = chosenF (@primeBelow k _ _ ς p hp ι₀)
    then 1 else -1
  let γ : Gal(L / ℚ) := P.signFlipAut ε
  have : Countable L :=
    Function.Injective.countable (Module.Basis.ofVectorSpace ℚ L).equivFun.injective
  obtain ⟨γC, hγC⟩ := New.exists_ringEquiv_extend (Eq.refl (Cardinal.mk ℂ))
    L.val.toRingHom (L.val.toRingHom.comp γ.toRingHom) L.val.injective
    (L.val.injective.comp γ.injective)
  let ι : PadicPlace p := ⟨ι₀.ιₚ.comp γC.toRingHom⟩
  refine ⟨ι, ?_⟩
  have h_tau_F (τ : P.Φ s) :
      placeOfEmb (ι.ιₚ.comp ((PlaceEmbedding.Φ τ).comp (algebraMap P.F (P.E s)))) =
        chosenF (@primeBelow k _ _ (P.placeRow s τ) p hp ι₀) := by
    let ς : InfinitePlace k := P.placeRow s τ
    have hcomp_eq : (PlaceEmbedding.Φ τ).comp (algebraMap P.F (P.E s)) = (stdLift ς).toRingHom := by
      have h_alg : ((PlaceEmbedding.Φ τ).comp (algebraMap P.F (P.E s))).toRatAlgHom = stdLift ς := by
        have hrow_eq : P.embRow ((PlaceEmbedding.Φ τ).comp (algebraMap P.F (P.E s))).toRatAlgHom =
            P.embRow (stdLift ς) := by
          rw [hstdLift_row]
          have heq_emb :
              (P.embRow ((PlaceEmbedding.Φ τ).comp (algebraMap P.F (P.E s))).toRatAlgHom).embedding =
                ς.embedding := by
            ext a
            rw [P.embRow_embedding]
            change PlaceEmbedding.Φ τ (algebraMap P.F (P.E s) (algebraMap k P.F a)) = ς.embedding a
            rw [← IsScalarTower.algebraMap_apply k P.F (P.E s)]
            exact RingHom.congr_fun (P.placeRow_embedding s τ).symm a
          rw [← InfinitePlace.mk_embedding (P.embRow _), heq_emb, InfinitePlace.mk_embedding]
        rcases P.eq_or_eq_conjEmb_of_embRow_eq hrow_eq with h | h
        · exact h
        · exfalso
          have h1 := AlgHom.congr_fun h P.rF
          have hpos1 : 0 < (PlaceEmbedding.Φ τ (P.rE s)).im := P.phi_rE_im_pos s τ
          have hpos2 : 0 < (stdLift ς P.rF).im := by
            rw [hstdLift_rF]
            exact P.rootNegDelta_im_pos ς
          change PlaceEmbedding.Φ τ (P.rE s) = star (stdLift ς P.rF) at h1
          rw [h1, Complex.star_def, Complex.conj_im] at hpos1
          linarith
      exact congrArg AlgHom.toRingHom h_alg
    have hγ_act : ι.ιₚ.comp ((PlaceEmbedding.Φ τ).comp (algebraMap P.F (P.E s))) =
        ι₀.ιₚ.comp (P.galActEmb γ (stdLift ς)).toRingHom := by
      rw [hcomp_eq]
      ext x
      change ι₀.ιₚ (γC (stdLift ς x)) = ι₀.ιₚ (γ (toGaloisClosureC P.F (stdLift ς).toRingHom x) : ℂ)
      have hsub := hγC (toGaloisClosureC P.F (stdLift ς).toRingHom x)
      exact congrArg ι₀.ιₚ hsub
    rw [hγ_act, P.galActEmb_signFlipAut ε (stdLift ς), hstdLift_row]
    set q : FinPlace k := @primeBelow k _ _ ς p hp ι₀
    have hq_above : q ∈ finPlacesAbove k p :=
      (mem_finPlacesAbove_iff hp.out).2 (@natCast_mem_primeBelow k _ _ ς p hp ι₀)
    by_cases hmatch : placeOfEmb (ι₀.ιₚ.comp (stdLift ς).toRingHom) = chosenF q
    · have hε1 : ε ς = 1 := by
        dsimp only [ε]
        exact ite_eq_left hmatch
      rw [ite_eq_left hε1, hmatch]
    · have hεm1 : ε ς = -1 := by
        dsimp only [ε]
        exact ite_eq_right hmatch
      have hεne1 : ε ς ≠ 1 := by rw [hεm1]; decide
      rw [ite_eq_right hεne1]
      have hconj_place : placeOfEmb (ι₀.ιₚ.comp (P.conjEmb (stdLift ς)).toRingHom) =
          star (placeOfEmb (ι₀.ιₚ.comp (stdLift ς).toRingHom)) := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        ext a
        rw [mem_star_place, mem_placeOfEmb, mem_placeOfEmb]
        change ‖ι₀.ιₚ (star ((stdLift ς).toRingHom (a : P.F)))‖ < 1 ↔
          ‖ι₀.ιₚ ((stdLift ς).toRingHom ((star a : 𝓞 P.F) : P.F))‖ < 1
        rw [show ((star a : 𝓞 P.F) : P.F) = star (a : P.F) from rfl,
          map_star_complex (stdLift ς).toRingHom]
      rw [hconj_place]
      let w₁ : FinPlace P.F := placeOfEmb (ι₀.ιₚ.comp (stdLift ς).toRingHom)
      have hw₁_comap : w₁.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal := by
        apply Ideal.ext
        intro a
        dsimp only [w₁, q]
        rw [Ideal.mem_comap, mem_placeOfEmb]
        change ‖ι₀.ιₚ ((stdLift ς).toRingHom (algebraMap k P.F (a : k)))‖ < 1 ↔
          ‖ι₀.ιₚ (ς.embedding (a : k))‖ < 1
        have hka : (stdLift ς).toRingHom (algebraMap k P.F (a : k)) = ς.embedding (a : k) :=
          RingHom.congr_fun (hstdLift_k ς) (a : k)
        rw [hka]
      have h_or : w₁ = chosenF q ∨ w₁ = star (chosenF q) := by
        by_cases h_eq : w₁ = chosenF q
        · exact Or.inl h_eq
        · right
          have hnot_le : ¬(chosenF q).asIdeal ≤ w₁.asIdeal := fun hle ↦
            h_eq (IsDedekindDomain.HeightOneSpectrum.ext
              ((chosenF q).isMaximal.eq_of_le w₁.isPrime.ne_top hle).symm)
          obtain ⟨a₀, ha₀_mem, ha₀_not⟩ := IsConcreteLE.not_le_iff_exists.1 hnot_le
          have hstar_of_not : ∀ a ∈ (chosenF q).asIdeal, a ∉ w₁.asIdeal → star a ∈ w₁.asIdeal := by
            intro a ha hnot
            have hinv : star ((a * star a : 𝓞 P.F) : P.F) = ((a * star a : 𝓞 P.F) : P.F) := by
              simp [mul_comm]
            obtain ⟨c, hc⟩ := P.exists_algebraMap_k_of_star_eq hinv
            let cO : 𝓞 k := ⟨c, (isIntegral_algebraMap_iff (A := k) (B := P.F)).1
              (hc ▸ (a * star a).2)⟩
            have hcO_eq : algebraMap (𝓞 k) (𝓞 P.F) cO = a * star a := RingOfIntegers.ext hc
            have hcO_q : cO ∈ q.asIdeal := by
              rw [← hchosenF_comap hq_above, Ideal.mem_comap, hcO_eq]
              exact Ideal.mul_mem_right _ _ ha
            have hprod_w₁ : a * star a ∈ w₁.asIdeal := by
              rw [← hcO_eq]
              rwa [← Ideal.mem_comap, hw₁_comap]
            exact (w₁.isPrime.mem_or_mem hprod_w₁).resolve_left hnot
          have hstar_le : (star (chosenF q)).asIdeal ≤ w₁.asIdeal := by
            intro x hx
            have hsx : star x ∈ (chosenF q).asIdeal := by simpa [mem_star_place] using hx
            by_cases hnot : star x ∉ w₁.asIdeal
            · simpa using hstar_of_not (star x) hsx hnot
            · push Not at hnot
              have hsum_mem : star x + a₀ ∈ (chosenF q).asIdeal :=
                (chosenF q).asIdeal.add_mem hsx ha₀_mem
              have hsum_not : star x + a₀ ∉ w₁.asIdeal := fun h ↦
                ha₀_not (by simpa using w₁.asIdeal.sub_mem h hnot)
              have h1 := hstar_of_not (star x + a₀) hsum_mem hsum_not
              have h2 := hstar_of_not a₀ ha₀_mem ha₀_not
              rw [star_add, star_star] at h1
              simpa using w₁.asIdeal.sub_mem h1 h2
          exact IsDedekindDomain.HeightOneSpectrum.ext
            ((star (chosenF q)).isMaximal.eq_of_le w₁.isPrime.ne_top hstar_le).symm
      rcases h_or with h | h
      · exact absurd h hmatch
      · change star w₁ = chosenF q
        rw [h, star_star]
  intro τ₁ τ₂ h_eq
  rw [h_tau_F τ₁, h_tau_F τ₂] at h_eq
  set q₁ := @primeBelow k _ _ (P.placeRow s τ₁) p hp ι₀
  set q₂ := @primeBelow k _ _ (P.placeRow s τ₂) p hp ι₀
  have hq₁ : q₁ ∈ finPlacesAbove k p := (mem_finPlacesAbove_iff hp.out).2 (@natCast_mem_primeBelow k _ _ _ p hp ι₀)
  have hq₂ : q₂ ∈ finPlacesAbove k p := (mem_finPlacesAbove_iff hp.out).2 (@natCast_mem_primeBelow k _ _ _ p hp ι₀)
  have hq_eq : q₁ = q₂ := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    have h_k := congrArg (fun w : FinPlace P.F ↦ w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F))) h_eq
    rw [hchosenF_comap hq₂] at h_k
    rw [← h_k, ← hchosenF_comap hq₁]
    ext a
    rw [Ideal.mem_comap, Ideal.mem_comap, mem_star_place]
    have hstar_k : star (algebraMap (𝓞 k) (𝓞 P.F) a) = algebraMap (𝓞 k) (𝓞 P.F) a := by
      apply RingOfIntegers.ext
      change star (algebraMap k P.F (a : k)) = algebraMap k P.F (a : k)
      obtain ⟨φ⟩ : Nonempty (P.F →+* ℂ) := inferInstance
      apply φ.injective
      rw [map_star_complex]
      exact RingHom.congr_fun
        (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap k P.F)))) (a : k)
    rw [hstar_k]
  rw [hq_eq] at h_eq
  exact (P.quadChar_eq_one_iff_star_ne (hchosenF_comap hq₂)).1
    (P.quadChar_eq_one_of_dvd hp.out hp_q1 hq₂) h_eq

end New.Parameters

namespace ERH

open New MvPowerSeries

/-- **Obstruction (multiplicative formal coordinate radius bound):**
if `T = New.expSubst (∑ j, c j • MvPowerSeries.X j) - 1` has integral coefficients after rescaling
by `t` with `‖t i‖ = p ^ (-(1 / (p - 1) - g))`, then **`‖c i‖ ≤ p ^ (-g)`**. -/
theorem norm_le_of_expSubst_integral_rescale {X : Type} [Fintype X] {p : ℕ} [hp : Fact p.Prime]
    {c t : X → ℂ_[p]} {i : X} {g : ℝ}
    (ht : ‖t i‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - g)))
    (hint : WildThetaDisc.IntegralCoeffs
      ((New.expSubst (∑ j : X, c j • (MvPowerSeries.X j : MvPowerSeries X ℂ_[p])) - 1).rescale t)) :
    ‖c i‖ ≤ (p : ℝ) ^ (-g) := by
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  by_contra hgt
  push Not at hgt
  have hbase_gt : 1 < ‖c i‖ * (p : ℝ) ^ g := by
    have hmul := mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hp0 g)
    rwa [← Real.rpow_add hp0, neg_add_cancel, Real.rpow_zero] at hmul
  have htend := tendsto_pow_atTop_atTop_of_one_lt hbase_gt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (htend.eventually_gt_atTop
    ((p : ℝ) ^ (1 / ((p : ℝ) - 1))))
  let m : ℕ := p ^ N
  have hm_ge : N ≤ m := (Nat.lt_pow_self hp.out.one_lt).le
  have hm_pos : 0 < m := pow_pos hp.out.pos N
  let d : X →₀ ℕ := Finsupp.single i m
  have hd_ne : d ≠ 0 := by
    intro h0
    have := congrArg (fun f : X →₀ ℕ ↦ f i) h0
    simp [d, hm_pos.ne'] at this
  let L : MvPowerSeries X ℂ_[p] := ∑ j : X, c j • (MvPowerSeries.X j : MvPowerSeries X ℂ_[p])
  have hL0 : constantCoeff L = 0 := by simp [L]
  have hL1 : coeff (Finsupp.single i 1) L = c i := by
    simp only [L, map_sum, coeff_smul, coeff_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne' : Finsupp.single i 1 ≠ Finsupp.single j 1 := fun h ↦
        hji (by have := congrArg (fun f : X →₀ ℕ ↦ f i) h; simp [Ne.symm hji] at this)
      simp [hne']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdeg_L : ∀ k (e : X →₀ ℕ), coeff e (L ^ k) ≠ 0 → e.degree = k := by
    intro k
    induction k with
    | zero =>
      intro e he
      rw [pow_zero, coeff_one] at he
      have : e = 0 := by by_contra h; exact he (ite_eq_right h)
      simp [this]
    | succ k ih =>
      intro e he
      rw [pow_succ, coeff_mul] at he
      obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      have hab_eq : a + b = e := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      have ha_ne : coeff a (L ^ k) ≠ 0 := left_ne_zero_of_mul hne
      have hb_ne : coeff b L ≠ 0 := right_ne_zero_of_mul hne
      have ha_deg : a.degree = k := ih a ha_ne
      have hb_deg : b.degree = 1 := by
        simp only [L, map_sum, coeff_smul, coeff_X] at hb_ne
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb_ne
        by_cases hbj : b = Finsupp.single j 1
        · rw [hbj, Finsupp.degree_single]
        · simp [hbj] at hj
      rw [← hab_eq, map_add, ha_deg, hb_deg]
  have hpow_single : ∀ n : ℕ, coeff (Finsupp.single i n) (L ^ n) = (c i) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, coeff_mul]
      have h_single :
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single i (n + 1)),
              coeff x.1 (L ^ n) * coeff x.2 L =
            coeff (Finsupp.single i n) (L ^ n) * coeff (Finsupp.single i 1) L := by
        refine Finset.sum_eq_single_of_mem (Finsupp.single i n, Finsupp.single i 1) ?_ ?_
        · rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.single_add]
        · rintro ⟨a, b⟩ hab hne
          by_cases hb0 : coeff b L = 0
          · rw [hb0, mul_zero]
          · simp only [L, map_sum, coeff_smul, coeff_X] at hb0
            obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb0
            have hbj : b = Finsupp.single j 1 := by
              by_contra h
              simp [h] at hj
            have hab_eq : a + b = Finsupp.single i (n + 1) :=
              Finset.HasAntidiagonal.mem_antidiagonal.1 hab
            have hji : j = i := by
              by_contra hji
              have hval := congrArg (fun f : X →₀ ℕ ↦ f j) hab_eq
              simp [hbj, hji] at hval
            subst j
            have ha_eq : a = Finsupp.single i n := by
              ext x
              have hval := congrArg (fun f : X →₀ ℕ ↦ f x) hab_eq
              by_cases hxi : x = i
              · subst x; simp [hbj] at hval ⊢; omega
              · simp [hbj, hxi] at hval ⊢; omega
            exact absurd (Prod.ext ha_eq hbj) hne
      rw [h_single, ih, hL1, pow_succ]
  have hpow_coeff (k : ℕ) : coeff d (L ^ k) = if k = m then (c i) ^ m else 0 := by
    by_cases hk : k = m
    · subst hk
      rw [ite_eq_left rfl]
      exact hpow_single m
    · rw [ite_eq_right hk]
      by_contra hne
      have h1 := hdeg_L k d hne
      rw [Finsupp.degree_single] at h1
      exact hk h1.symm
  have hcoeff_exp : coeff d (New.expSubst L - 1) = (c i) ^ m / (m.factorial : ℂ_[p]) := by
    rw [map_sub, coeff_one, ite_eq_right hd_ne, sub_zero]
    rw [New.expSubst, PowerSeries.subst,
      MvPowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hL0).const]
    rw [finsum_eq_single _ (Finsupp.single () m)]
    · rw [Finsupp.prod_single_index (h := fun _ e ↦ L ^ e) (pow_zero L), hpow_coeff m, ite_eq_left rfl]
      have hexp_c : MvPowerSeries.coeff (Finsupp.single () m) (PowerSeries.exp ℂ_[p]) =
          ((m.factorial : ℂ_[p])⁻¹) := by
        change PowerSeries.coeff m (PowerSeries.exp ℂ_[p]) = _
        rw [PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one]
        simp [Rat.cast_inv, Rat.cast_natCast]
      rw [hexp_c, smul_eq_mul, div_eq_inv_mul]
    · intro k hk
      have hk_ne : k () ≠ m := fun heq ↦ hk (by ext; simpa using heq)
      have hprod : k.prod (fun _ e ↦ L ^ e) = L ^ (k ()) := by
        rw [Finsupp.prod]
        by_cases h0 : k () = 0
        · have hk0 : k = 0 := by ext; exact h0
          simp [hk0]
        · have hsupp : k.support = {()} := by
            ext x; cases x; simp [h0]
          rw [hsupp, Finset.prod_singleton]
      rw [hprod, hpow_coeff (k ()), ite_eq_right hk_ne, smul_zero]
  have hd_le := hint d
  rw [coeff_rescale, hcoeff_exp, Finsupp.prod_single_index (h := fun j n ↦ t j ^ n) (pow_zero _),
    norm_mul, norm_pow, norm_div, norm_pow, ht, norm_factorial_eq_rpow] at hd_le
  have hdig : (p.digits m).sum = 1 := by
    have hdig_pow : ∀ n : ℕ, p.digits (p ^ n) = List.replicate n 0 ++ [1] := fun n ↦ by
      induction n with
      | zero => simp [Nat.digits_of_lt p 1 (by omega) hp.out.one_lt]
      | succ n ih =>
        rw [pow_succ', Nat.digits_base_mul hp.out.one_lt (pow_pos hp.out.pos n), ih]
        rfl
    change (p.digits (p ^ N)).sum = 1
    rw [hdig_pow N, List.sum_append, List.sum_replicate, smul_zero, zero_add, List.sum_singleton]
  rw [hdig, Nat.cast_one] at hd_le
  have h_eval :
      ((p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - g))) ^ m *
          (‖c i‖ ^ m / (p : ℝ) ^ (-(((m : ℝ) - 1) / ((p : ℝ) - 1)))) =
        (‖c i‖ * (p : ℝ) ^ g) ^ m * (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    rw [Real.rpow_neg hp0.le (((m : ℝ) - 1) / ((p : ℝ) - 1)), div_inv_eq_mul,
      ← Real.rpow_mul_natCast hp0.le]
    have hexp :
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - g) * (m : ℝ)) * (p : ℝ) ^ (((m : ℝ) - 1) / ((p : ℝ) - 1)) =
          ((p : ℝ) ^ g) ^ m * (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
      rw [← Real.rpow_add hp0, ← Real.rpow_mul_natCast hp0.le, ← Real.rpow_add hp0]
      congr 1
      have hpm1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 hp1).ne'
      field_simp [hpm1]
      ring
    calc (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - g) * (m : ℝ)) *
            (‖c i‖ ^ m * (p : ℝ) ^ (((m : ℝ) - 1) / ((p : ℝ) - 1)))
        = ‖c i‖ ^ m * ((p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - g) * (m : ℝ)) *
            (p : ℝ) ^ (((m : ℝ) - 1) / ((p : ℝ) - 1))) := by ring
      _ = ‖c i‖ ^ m * (((p : ℝ) ^ g) ^ m * (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) := by rw [hexp]
      _ = (‖c i‖ * (p : ℝ) ^ g) ^ m * (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
          rw [mul_pow]; ring
  rw [h_eval] at hd_le
  have hgt_m : (p : ℝ) ^ (1 / ((p : ℝ) - 1)) < (‖c i‖ * (p : ℝ) ^ g) ^ m := hN m hm_ge
  have hgt_one : 1 < (‖c i‖ * (p : ℝ) ^ g) ^ m * (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    have hmul := mul_lt_mul_of_pos_right hgt_m (Real.rpow_pos_of_pos hp0 (-(1 / ((p : ℝ) - 1))))
    rwa [← Real.rpow_add hp0, add_neg_cancel, Real.rpow_zero] at hmul
  linarith

end ERH
