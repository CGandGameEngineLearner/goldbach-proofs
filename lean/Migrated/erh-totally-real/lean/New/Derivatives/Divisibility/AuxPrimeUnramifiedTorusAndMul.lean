import New.Derivatives.Divisibility.AuxPrimeUnramifiedFormalGroup

/-!
# Unramified Auxiliary-Prime `TorusCMWord` and Similitude Torus

Supplies the standalone unramified-block torus-word and physical similitude-torus prefix at
`p = P.d`, consuming `AuxPrimeUnramifiedFormalGroup` and `AuxPrimeDieudonne`:

1. **§1 (`unramTorusWord` & word isomorphism with `AuxPrimeMarked.unramWord P s`):**
   - `unramTorusWord P s : TorusCMWord (UnramInertPlace P s) (UnramSplitPair P s)`;
   - `unramTorusEquiv : TorusPos (unramTorusWord P s).m (unramTorusWord P s).h ≃ UnramEmb P s`
     intertwining `g`, `c`, and `mark`;
   - `unramTorusMarkEquiv : (unramTorusWord P s).toNativeCMWord.Mark ≃ (AuxPrimeMarked.unramWord P s).Mark`
     preserving `predMark`, `predExp`, `exitTimes`, `partner`, and `radius` (hence exact `ha` matching
     `AuxPrimeMarked.numer` / `denom`, plus `dvd_denom_auxPrime`).
2. **§2 (Physical similitude torus & Teichmüller characters on `auxFullTorus P s`):**
   - Residue fields `UnramQuotInert`, `UnramQuotSplit` (`𝓞 (P.E s) ⧸ w.asIdeal`),
   - Physical Teichmüller lifts `unramTauI`, `unramTauS`, `unramTauP := teichmullerZMod P.d`,
   - `unramSimilitudeTorus := ERH.similitudeTorus P.d ...`,
   - `similitudeToAuxFullTorus : unramSimilitudeTorus P s →* auxFullTorus P s` whose
     `embAuxTorusWeight` agrees verbatim with `New.Raynaud.markData` on every unramified mark and
     satisfies `w(σ) * w(star ∘ σ) = teichmullerZMod P.d γ.1.2.2` at every unramified embedding.
-/

noncomputable section

open New New.Raynaud NumberField MvPowerSeries Finset
open ERH.AuxPrimeMarked ERH.AuxPrimeDieudonne ERH.AuxPrimeUnramifiedFormalGroup
open scoped Classical

namespace ERH.AuxPrimeUnramifiedTorus

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (s : ℕ) [PadicPlace P.d]

/-! ## §1. `unramTorusWord` and Exact Word Isomorphism with `AuxPrimeMarked.unramWord P s` -/

private lemma cmFieldWord_g_iter_place_and_congr (n : ℕ) (σ : P.E s →+* ℂ) :
    placeOfEmb (ιₚ.comp ((cmFieldWord (P.E s) P.d).g^[n] σ)) = placeOfEmb (ιₚ.comp σ) ∧
    ∀ y : 𝓞 (P.E s), ‖ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s) - (σ (y : P.E s)) ^ P.d ^ n)‖ < 1 := by
  let L := galoisClosureC (P.E s)
  have hcongr (y : 𝓞 (P.E s)) :
      ‖ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s) - (σ (y : P.E s)) ^ P.d ^ n)‖ < 1 := by
    let zL : 𝓞 L := ⟨toGaloisClosureC (P.E s) σ (y : P.E s),
      y.2.map (toGaloisClosureC (P.E s) σ).toRingHom.toIntAlgHom⟩
    have hiter : ((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s) = ((frobAtGal (p := P.d) L ^ n) (zL : L) : ℂ) := by
      induction n with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have h1 : (cmFieldWord (P.E s) P.d).g ((cmFieldWord (P.E s) P.d).g^[m] σ) (y : P.E s) =
            ((frobAtGal (p := P.d) L) (toGaloisClosureC (P.E s) ((cmFieldWord (P.E s) P.d).g^[m] σ) (y : P.E s)) : ℂ) := rfl
        rw [h1]
        have h2L : toGaloisClosureC (P.E s) ((cmFieldWord (P.E s) P.d).g^[m] σ) (y : P.E s) =
            (frobAtGal (p := P.d) L ^ m) (zL : L) := Subtype.ext ih
        rw [h2L, pow_succ']
        rfl
    have h := frobAtGal_pow_spec (p := P.d) L n zL
    rwa [← hiter] at h
  refine ⟨?_, hcongr⟩
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext y
  rw [mem_placeOfEmb, mem_placeOfEmb]
  change ‖ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s))‖ < 1 ↔ ‖ιₚ (σ (y : P.E s))‖ < 1
  have hpow : ‖ιₚ (σ (y : P.E s) ^ P.d ^ n)‖ < 1 ↔ ‖ιₚ (σ (y : P.E s))‖ < 1 := by
    rw [map_pow, norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n P.d_prime.ne_zero)
  rw [← hpow]
  constructor
  · intro hlt
    have hsplit : ιₚ (σ (y : P.E s) ^ P.d ^ n) =
        ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s)) -
          ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s) - σ (y : P.E s) ^ P.d ^ n) := by
      rw [← map_sub]; ring_nf
    rw [hsplit, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt (by rw [norm_neg]; exact hcongr y))
  · intro hlt
    have hsplit : ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s)) =
        ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s) - σ (y : P.E s) ^ P.d ^ n) +
          ιₚ (σ (y : P.E s) ^ P.d ^ n) := by
      rw [← map_add]; ring_nf
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hcongr y) hlt)

private lemma exists_complexEmb_above (w : FinPlace (P.E s))
    (hw : (P.d : 𝓞 (P.E s)) ∈ w.asIdeal) :
    ∃ σ : P.E s →+* ℂ, placeOfEmb (ιₚ.comp σ) = w := by
  have hw_mem : w ∈ finPlacesAbove (P.E s) P.d := (mem_finPlacesAbove_iff P.d_prime).2 hw
  have hcard := card_complexEmb_fibre_eq_localDeg P s w hw_mem
  have hpos : 0 < w.localDeg :=
    Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)
  have hne : (Finset.univ.filter fun σ : P.E s →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w).Nonempty :=
    Finset.card_pos.1 (hcard.symm ▸ hpos)
  obtain ⟨σ, hσ⟩ := hne
  exact ⟨σ, (Finset.mem_filter.1 hσ).2⟩

private def unramInertBaseEmb (i : UnramInertPlace P s) : P.E s →+* ℂ :=
  (exists_complexEmb_above P s i.1 i.2.1).choose

private lemma placeOfEmb_unramInertBaseEmb (i : UnramInertPlace P s) :
    placeOfEmb (ιₚ.comp (unramInertBaseEmb P s i)) = i.1 :=
  (exists_complexEmb_above P s i.1 i.2.1).choose_spec

private lemma unram_unramInertBaseEmb (i : UnramInertPlace P s) :
    ¬‖ιₚ (unramInertBaseEmb P s i (P.rE s))‖ < 1 := by
  intro hlt
  have hmem := (AuxPrimeDieudonne.rEInt_mem_placeOfEmb_iff P s (unramInertBaseEmb P s i)).2 hlt
  rw [placeOfEmb_unramInertBaseEmb] at hmem
  exact i.2.2.1 hmem

private def unramSplitBaseEmb (j : UnramSplitPair P s) : P.E s →+* ℂ :=
  (exists_complexEmb_above P s (unramSplitPairRep j) (unramSplitPairRep_mem j)).choose

private lemma placeOfEmb_unramSplitBaseEmb (j : UnramSplitPair P s) :
    placeOfEmb (ιₚ.comp (unramSplitBaseEmb P s j)) = unramSplitPairRep j :=
  (exists_complexEmb_above P s (unramSplitPairRep j) (unramSplitPairRep_mem j)).choose_spec

private lemma unram_unramSplitBaseEmb (j : UnramSplitPair P s) :
    ¬‖ιₚ (unramSplitBaseEmb P s j (P.rE s))‖ < 1 := by
  intro hlt
  have hmem := (AuxPrimeDieudonne.rEInt_mem_placeOfEmb_iff P s (unramSplitBaseEmb P s j)).2 hlt
  rw [placeOfEmb_unramSplitBaseEmb] at hmem
  exact unramSplitPairRep_notMem_rE j hmem

private lemma placeOfEmb_conj_eq_star (σ : P.E s →+* ℂ) :
    placeOfEmb (ιₚ.comp ((starRingEnd ℂ).comp σ)) = star (placeOfEmb (ιₚ.comp σ)) := by
  have h : (starRingEnd ℂ).comp σ = σ.comp (starRingEnd (P.E s)) := by
    ext x
    simp only [RingHom.comp_apply, starRingEnd_apply]
    exact (map_star_complex σ x).symm
  rw [h, ← RingHom.comp_assoc, placeOfEmb_comp_star]

omit [PadicPlace P.d] in
private lemma conj_ne_self_E (σ : P.E s →+* ℂ) : (starRingEnd ℂ).comp σ ≠ σ := by
  intro h_eq
  obtain ⟨y, hy⟩ : ∃ y : P.E s, star y ≠ y := by
    by_contra h; push Not at h
    exact IsCMField.complexConj_ne_one (P.E s) (AlgEquiv.ext h)
  have h1 := RingHom.congr_fun h_eq y
  simp only [RingHom.comp_apply, starRingEnd_apply] at h1
  rw [← map_star_complex σ y] at h1
  exact hy (σ.injective h1)

private lemma cmFrob_iterate_conj (n : ℕ) (σ : P.E s →+* ℂ) :
    (cmFieldWord (P.E s) P.d).g^[n] ((starRingEnd ℂ).comp σ) =
      (starRingEnd ℂ).comp ((cmFieldWord (P.E s) P.d).g^[n] σ) := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show (cmFieldWord (P.E s) P.d).g ((starRingEnd ℂ).comp σ) =
        (starRingEnd ℂ).comp ((cmFieldWord (P.E s) P.d).g σ) from ((cmFieldWord (P.E s) P.d).comm σ).symm,
      ih]

private lemma unram_inert_halfPeriod (i : UnramInertPlace P s) :
    let g := (cmFieldWord (P.E s) P.d).g
    let σ₀ := unramInertBaseEmb P s i
    let d := Function.minimalPeriod g σ₀
    0 < d / 2 ∧ 2 * (d / 2) = d ∧
    (starRingEnd ℂ).comp σ₀ = g^[d / 2] σ₀ := by
  set g := (cmFieldWord (P.E s) P.d).g
  set σ₀ := unramInertBaseEmb P s i
  set d := Function.minimalPeriod g σ₀
  have horb := unram_cmFieldWord_g_orbit_eq_placeFibre P s σ₀ (unram_unramInertBaseEmb P s i)
  have hd_eq : d = i.1.asIdeal.inertiaDeg ℤ := by
    rw [← placeOfEmb_unramInertBaseEmb P s i]
    exact horb.1
  have hd_pos : 0 < d := hd_eq ▸ Ideal.inertiaDeg_pos i.1.asIdeal ℤ
  have hmem_fib : (starRingEnd ℂ).comp σ₀ ∈
      Finset.univ.filter fun σ : P.E s →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = placeOfEmb (ιₚ.comp σ₀) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, placeOfEmb_conj_eq_star]
    rw [placeOfEmb_unramInertBaseEmb, i.2.2.2]
  rw [← horb.2] at hmem_fib
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.mem_image.1 hmem_fib
  have hk₀_lt : k₀ < d := by
    change k₀ < Function.minimalPeriod g σ₀
    rw [horb.1]
    exact Finset.mem_range.1 hk₀_mem
  have hk₀_eq' : (starRingEnd ℂ).comp σ₀ = g^[k₀] σ₀ := hk₀_eq.symm
  have hk₀_ne : k₀ ≠ 0 := by
    intro h0; rw [h0, Function.iterate_zero, id_eq] at hk₀_eq'
    exact conj_ne_self_E P s σ₀ hk₀_eq'
  have h2k_fix : g^[2 * k₀] σ₀ = σ₀ := by
    rw [two_mul, Function.iterate_add_apply, ← hk₀_eq', cmFrob_iterate_conj, ← hk₀_eq']
    exact (cmFieldWord (P.E s) P.d).hc σ₀
  have hd_dvd : d ∣ 2 * k₀ := Function.IsPeriodicPt.minimalPeriod_dvd h2k_fix
  obtain ⟨q, hq⟩ := hd_dvd
  have hq_pos : 0 < q := by
    by_contra h0; push Not at h0
    have hq0 : q = 0 := Nat.eq_zero_of_le_zero h0
    rw [hq0, mul_zero] at hq
    omega
  have hq_lt : q < 2 := by nlinarith
  have hq_eq : q = 1 := by omega
  have h2k : 2 * k₀ = d := by rw [hq, hq_eq, mul_one]
  have hk₀_div : d / 2 = k₀ := by omega
  dsimp only; rw [hk₀_div]
  exact ⟨by omega, h2k, hk₀_eq'⟩

/-- **Unramified-block `TorusCMWord` at the auxiliary prime `p = P.d`:**
decomposes `AuxPrimeMarked.unramWord P s` on `UnramInertPlace P s` and `UnramSplitPair P s`
with `2 * m i = f(w_i)` and `h j = f(w_j)`. -/
def unramTorusWord : TorusCMWord (UnramInertPlace P s) (UnramSplitPair P s) where
  m i := Function.minimalPeriod (cmFieldWord (P.E s) P.d).g (unramInertBaseEmb P s i) / 2
  h j := Function.minimalPeriod (cmFieldWord (P.E s) P.d).g (unramSplitBaseEmb P s j)
  hm i := (unram_inert_halfPeriod P s i).1
  hh j := by
    have horb := unram_cmFieldWord_g_orbit_eq_placeFibre P s (unramSplitBaseEmb P s j)
      (unram_unramSplitBaseEmb P s j)
    rw [horb.1]
    exact Ideal.inertiaDeg_pos _ ℤ
  b i x :=
    ((if (cmFieldWord (P.E s) P.d).mark
      ((cmFieldWord (P.E s) P.d).g^[x % (2 * (Function.minimalPeriod (cmFieldWord (P.E s) P.d).g
        (unramInertBaseEmb P s i) / 2))] (unramInertBaseEmb P s i)) then (1 : ℤ) else 0) : ℚ)
  bZ i x :=
    if (cmFieldWord (P.E s) P.d).mark
      ((cmFieldWord (P.E s) P.d).g^[x % (2 * (Function.minimalPeriod (cmFieldWord (P.E s) P.d).g
        (unramInertBaseEmb P s i) / 2))] (unramInertBaseEmb P s i)) then 1 else 0
  hbZ _ _ := by split_ifs <;> rfl
  hb _ _ := by split_ifs <;> simp
  hbc i x := by
    set g := (cmFieldWord (P.E s) P.d).g
    set σ₀ := unramInertBaseEmb P s i
    set d := Function.minimalPeriod g σ₀
    obtain ⟨_, h2m, hconj⟩ := unram_inert_halfPeriod P s i
    have h_step : g^[(x + d / 2) % (2 * (d / 2))] σ₀ =
        (starRingEnd ℂ).comp (g^[x % (2 * (d / 2))] σ₀) := by
      rw [h2m, Function.iterate_mod_minimalPeriod_eq, Function.iterate_mod_minimalPeriod_eq,
        Function.iterate_add_apply, ← hconj, cmFrob_iterate_conj]
    simp only [Nat.mod_mod]
    rw [h_step]
    by_cases hmark : (cmFieldWord (P.E s) P.d).mark (g^[x % (2 * (d / 2))] σ₀)
    · have hnot : ¬(cmFieldWord (P.E s) P.d).mark ((starRingEnd ℂ).comp (g^[x % (2 * (d / 2))] σ₀)) :=
        mt ((cmFieldWord (P.E s) P.d).cm _).1 (not_not.2 hmark)
      simp [hmark, hnot]
    · have hyes : (cmFieldWord (P.E s) P.d).mark ((starRingEnd ℂ).comp (g^[x % (2 * (d / 2))] σ₀)) :=
        ((cmFieldWord (P.E s) P.d).cm _).2 hmark
      simp [hmark, hyes]
  b' j x :=
    ((if (cmFieldWord (P.E s) P.d).mark
      ((cmFieldWord (P.E s) P.d).g^[x % Function.minimalPeriod (cmFieldWord (P.E s) P.d).g
        (unramSplitBaseEmb P s j)] (unramSplitBaseEmb P s j)) then (1 : ℤ) else 0) : ℚ)
  bZ' j x :=
    if (cmFieldWord (P.E s) P.d).mark
      ((cmFieldWord (P.E s) P.d).g^[x % Function.minimalPeriod (cmFieldWord (P.E s) P.d).g
        (unramSplitBaseEmb P s j)] (unramSplitBaseEmb P s j)) then 1 else 0
  hbZ' _ _ := by split_ifs <;> rfl
  hb' _ _ := by split_ifs <;> simp

lemma unramTorusWord_two_mul_m (i : UnramInertPlace P s) :
    2 * (unramTorusWord P s).m i = i.1.asIdeal.inertiaDeg ℤ := by
  have h1 := (unram_inert_halfPeriod P s i).2.1
  have horb := unram_cmFieldWord_g_orbit_eq_placeFibre P s (unramInertBaseEmb P s i)
    (unram_unramInertBaseEmb P s i)
  rw [placeOfEmb_unramInertBaseEmb] at horb
  exact h1.trans horb.1

lemma unramTorusWord_h (j : UnramSplitPair P s) :
    (unramTorusWord P s).h j = (unramSplitPairRep j).asIdeal.inertiaDeg ℤ := by
  have horb := unram_cmFieldWord_g_orbit_eq_placeFibre P s (unramSplitBaseEmb P s j)
    (unram_unramSplitBaseEmb P s j)
  rw [placeOfEmb_unramSplitBaseEmb] at horb
  exact horb.1

private def unramFromTorusPosFun :
    TorusPos (unramTorusWord P s).m (unramTorusWord P s).h → UnramEmb P s
  | Sum.inl ⟨i, x⟩ =>
      ⟨(cmFieldWord (P.E s) P.d).g^[x.1] (unramInertBaseEmb P s i), by
        have hpl := (cmFieldWord_g_iter_place_and_congr P s x.1 (unramInertBaseEmb P s i)).1
        intro hlt
        have hmem := (AuxPrimeDieudonne.rEInt_mem_placeOfEmb_iff P s _).2 hlt
        rw [hpl, placeOfEmb_unramInertBaseEmb] at hmem
        exact i.2.2.1 hmem⟩
  | Sum.inr ⟨j, (x, false)⟩ =>
      ⟨(cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j), by
        have hpl := (cmFieldWord_g_iter_place_and_congr P s x.1 (unramSplitBaseEmb P s j)).1
        intro hlt
        have hmem := (AuxPrimeDieudonne.rEInt_mem_placeOfEmb_iff P s _).2 hlt
        rw [hpl, placeOfEmb_unramSplitBaseEmb] at hmem
        exact unramSplitPairRep_notMem_rE j hmem⟩
  | Sum.inr ⟨j, (x, true)⟩ =>
      ⟨(starRingEnd ℂ).comp ((cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j)), by
        intro hlt
        have hmem := (AuxPrimeDieudonne.rEInt_mem_placeOfEmb_iff P s _).2 hlt
        rw [placeOfEmb_conj_eq_star, rEInt_mem_star_iff,
          (cmFieldWord_g_iter_place_and_congr P s x.1 (unramSplitBaseEmb P s j)).1,
          placeOfEmb_unramSplitBaseEmb] at hmem
        exact unramSplitPairRep_notMem_rE j hmem⟩

private lemma placeOfEmb_unramFromTorusPosFun
    (r : TorusPos (unramTorusWord P s).m (unramTorusWord P s).h) :
    placeOfEmb (ιₚ.comp (unramFromTorusPosFun P s r).val) =
      match r with
      | Sum.inl ⟨i, _⟩ => i.1
      | Sum.inr ⟨j, (_, false)⟩ => unramSplitPairRep j
      | Sum.inr ⟨j, (_, true)⟩ => star (unramSplitPairRep j) := by
  rcases r with ⟨i, x⟩ | ⟨j, x, o⟩
  · simp only [unramFromTorusPosFun, (cmFieldWord_g_iter_place_and_congr P s x.1 _).1,
      placeOfEmb_unramInertBaseEmb]
  · cases o
    · simp only [unramFromTorusPosFun, (cmFieldWord_g_iter_place_and_congr P s x.1 _).1,
        placeOfEmb_unramSplitBaseEmb]
    · simp only [unramFromTorusPosFun, placeOfEmb_conj_eq_star,
        (cmFieldWord_g_iter_place_and_congr P s x.1 _).1, placeOfEmb_unramSplitBaseEmb]

omit [PadicPlace P.d] in
private lemma unramSplitPair_eq_of_rep_eq {j₁ j₂ : UnramSplitPair P s}
    (h : unramSplitPairRep j₁ = unramSplitPairRep j₂ ∨
      unramSplitPairRep j₁ = star (unramSplitPairRep j₂)) :
    j₁ = j₂ := by
  rw [← Quotient.out_eq j₁, ← Quotient.out_eq j₂]
  exact Quotient.sound h

private lemma unramFromTorusPosFun_bijective :
    Function.Bijective (unramFromTorusPosFun P s) := by
  set g := (cmFieldWord (P.E s) P.d).g
  constructor
  · intro r₁ r₂ heq
    have hval : (unramFromTorusPosFun P s r₁).val = (unramFromTorusPosFun P s r₂).val :=
      congrArg Subtype.val heq
    have hpl := congrArg (fun σ : P.E s →+* ℂ ↦ placeOfEmb (ιₚ.comp σ)) hval
    rw [placeOfEmb_unramFromTorusPosFun, placeOfEmb_unramFromTorusPosFun] at hpl
    rcases r₁ with ⟨i₁, x₁⟩ | ⟨j₁, x₁, o₁⟩ <;> rcases r₂ with ⟨i₂, x₂⟩ | ⟨j₂, x₂, o₂⟩
    · dsimp only at hpl
      obtain rfl : i₁ = i₂ := Subtype.ext hpl
      have h2m : 2 * (unramTorusWord P s).m i₁ = Function.minimalPeriod g (unramInertBaseEmb P s i₁) :=
        (unram_inert_halfPeriod P s i₁).2.1
      have hx : x₁.1 = x₂.1 :=
        Function.iterate_injOn_Iio_minimalPeriod (h2m ▸ x₁.2) (h2m ▸ x₂.2) hval
      exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hx)))
    · cases o₂
      · dsimp only at hpl; exfalso; exact unramSplitPairRep_star_ne j₂ (by rw [← hpl, i₁.2.2.2])
      · dsimp only at hpl; exfalso
        have hst : star (unramSplitPairRep j₂) = unramSplitPairRep j₂ := by
          have := congrArg star hpl; rw [i₁.2.2.2, star_star] at this; exact hpl.symm.trans this
        exact unramSplitPairRep_star_ne j₂ hst
    · cases o₁
      · dsimp only at hpl; exfalso; exact unramSplitPairRep_star_ne j₁ (by rw [hpl, i₂.2.2.2])
      · dsimp only at hpl; exfalso
        have hst : star (unramSplitPairRep j₁) = unramSplitPairRep j₁ := by
          have := congrArg star hpl; rw [i₂.2.2.2, star_star] at this; exact hpl.trans this.symm
        exact unramSplitPairRep_star_ne j₁ hst
    · cases o₁ <;> cases o₂
      · dsimp only at hpl
        obtain rfl : j₁ = j₂ := unramSplitPair_eq_of_rep_eq P s (Or.inl hpl)
        have hx : x₁.1 = x₂.1 :=
          Function.iterate_injOn_Iio_minimalPeriod x₁.2 x₂.2 hval
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hx) rfl)))
      · dsimp only at hpl
        obtain rfl : j₁ = j₂ := unramSplitPair_eq_of_rep_eq P s (Or.inr hpl)
        exact absurd hpl.symm (unramSplitPairRep_star_ne j₁)
      · dsimp only at hpl
        obtain rfl : j₁ = j₂ := unramSplitPair_eq_of_rep_eq P s (Or.inr (by rw [← hpl, star_star]))
        exact absurd hpl (unramSplitPairRep_star_ne j₁)
      · dsimp only at hpl
        have hpl' : unramSplitPairRep j₁ = unramSplitPairRep j₂ := by
          have := congrArg star hpl; rwa [star_star, star_star] at this
        obtain rfl : j₁ = j₂ := unramSplitPair_eq_of_rep_eq P s (Or.inl hpl')
        have hval' : g^[x₁.1] (unramSplitBaseEmb P s j₁) = g^[x₂.1] (unramSplitBaseEmb P s j₁) := by
          have hc := congrArg (cmFieldWord (P.E s) P.d).c hval
          change (cmFieldWord (P.E s) P.d).c ((cmFieldWord (P.E s) P.d).c _) =
            (cmFieldWord (P.E s) P.d).c ((cmFieldWord (P.E s) P.d).c _) at hc
          rwa [(cmFieldWord (P.E s) P.d).hc, (cmFieldWord (P.E s) P.d).hc] at hc
        have hx : x₁.1 = x₂.1 :=
          Function.iterate_injOn_Iio_minimalPeriod x₁.2 x₂.2 hval'
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hx) rfl)))
  · intro σ
    let w := placeOfEmb (ιₚ.comp σ.val)
    have hw_mem : (P.d : 𝓞 (P.E s)) ∈ w.asIdeal := natCast_mem_placeOfEmb _
    have hw_not_rE : AuxPrimeDieudonne.rEInt P s ∉ w.asIdeal :=
      mt (AuxPrimeDieudonne.rEInt_mem_placeOfEmb_iff P s σ.val).1 σ.property
    by_cases hst : star w = w
    · let i : UnramInertPlace P s := ⟨w, hw_mem, hw_not_rE, hst⟩
      have horb := unram_cmFieldWord_g_orbit_eq_placeFibre P s (unramInertBaseEmb P s i)
        (unram_unramInertBaseEmb P s i)
      have hmem : σ.val ∈ Finset.univ.filter fun τ : P.E s →+* ℂ ↦
          placeOfEmb (ιₚ.comp τ) = placeOfEmb (ιₚ.comp (unramInertBaseEmb P s i)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, placeOfEmb_unramInertBaseEmb]; rfl
      rw [← horb.2] at hmem
      obtain ⟨x, hx_mem, hx_eq⟩ := Finset.mem_image.1 hmem
      have hx_lt : x < 2 * (unramTorusWord P s).m i := by
        rw [unramTorusWord_two_mul_m]; exact placeOfEmb_unramInertBaseEmb P s i ▸ Finset.mem_range.1 hx_mem
      exact ⟨Sum.inl ⟨i, ⟨x, hx_lt⟩⟩, Subtype.ext hx_eq⟩
    · let j : UnramSplitPair P s := Quotient.mk _ ⟨w, hw_mem, hw_not_rE, hst⟩
      have hrep_rel : w = unramSplitPairRep j ∨ w = star (unramSplitPairRep j) :=
        Quotient.exact (Quotient.out_eq j).symm
      rcases hrep_rel with hw_eq | hw_eq
      · have horb := unram_cmFieldWord_g_orbit_eq_placeFibre P s (unramSplitBaseEmb P s j)
          (unram_unramSplitBaseEmb P s j)
        have hmem : σ.val ∈ Finset.univ.filter fun τ : P.E s →+* ℂ ↦
            placeOfEmb (ιₚ.comp τ) = placeOfEmb (ιₚ.comp (unramSplitBaseEmb P s j)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, placeOfEmb_unramSplitBaseEmb]
          exact hw_eq
        rw [← horb.2] at hmem
        obtain ⟨x, hx_mem, hx_eq⟩ := Finset.mem_image.1 hmem
        have hx_lt : x < (unramTorusWord P s).h j := by
          rw [unramTorusWord_h]; exact placeOfEmb_unramSplitBaseEmb P s j ▸ Finset.mem_range.1 hx_mem
        exact ⟨Sum.inr ⟨j, (⟨x, hx_lt⟩, false)⟩, Subtype.ext hx_eq⟩
      · have horb := unram_cmFieldWord_g_orbit_eq_placeFibre P s (unramSplitBaseEmb P s j)
          (unram_unramSplitBaseEmb P s j)
        have hmem : (starRingEnd ℂ).comp σ.val ∈ Finset.univ.filter fun τ : P.E s →+* ℂ ↦
            placeOfEmb (ιₚ.comp τ) = placeOfEmb (ιₚ.comp (unramSplitBaseEmb P s j)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, placeOfEmb_conj_eq_star,
            placeOfEmb_unramSplitBaseEmb]
          change star w = unramSplitPairRep j
          rw [hw_eq, star_star]
        rw [← horb.2] at hmem
        obtain ⟨x, hx_mem, hx_eq⟩ := Finset.mem_image.1 hmem
        have hx_lt : x < (unramTorusWord P s).h j := by
          rw [unramTorusWord_h]; exact placeOfEmb_unramSplitBaseEmb P s j ▸ Finset.mem_range.1 hx_mem
        refine ⟨Sum.inr ⟨j, (⟨x, hx_lt⟩, true)⟩, Subtype.ext ?_⟩
        change (starRingEnd ℂ).comp (g^[x] (unramSplitBaseEmb P s j)) = σ.val
        rw [hx_eq]
        exact (cmFieldWord (P.E s) P.d).hc σ.val

/-- Canonical bijection between `TorusPos` of `unramTorusWord P s` and `UnramEmb P s`. -/
def unramTorusEquiv :
    TorusPos (unramTorusWord P s).m (unramTorusWord P s).h ≃ UnramEmb P s :=
  Equiv.ofBijective (unramFromTorusPosFun P s) (unramFromTorusPosFun_bijective P s)

lemma unramTorusEquiv_g (r : TorusPos (unramTorusWord P s).m (unramTorusWord P s).h) :
    unramTorusEquiv P s ((unramTorusWord P s).toNativeCMWord.g r) =
      (unramWord P s).g (unramTorusEquiv P s r) := by
  apply Subtype.ext
  rcases r with ⟨i, x⟩ | ⟨j, x, o⟩
  · rw [TorusCMWord.g_inl]
    change (cmFieldWord (P.E s) P.d).g^[(x.1 + 1) % (2 * (Function.minimalPeriod (cmFieldWord (P.E s) P.d).g
        (unramInertBaseEmb P s i) / 2))] (unramInertBaseEmb P s i) =
      (cmFieldWord (P.E s) P.d).g ((cmFieldWord (P.E s) P.d).g^[x.1] (unramInertBaseEmb P s i))
    rw [(unram_inert_halfPeriod P s i).2.1, Function.iterate_mod_minimalPeriod_eq,
      Function.iterate_succ_apply']
  · rw [TorusCMWord.g_inr]
    cases o
    · change (cmFieldWord (P.E s) P.d).g^[(x.1 + 1) %
          Function.minimalPeriod (cmFieldWord (P.E s) P.d).g (unramSplitBaseEmb P s j)]
          (unramSplitBaseEmb P s j) =
        (cmFieldWord (P.E s) P.d).g ((cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j))
      rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
    · change (cmFieldWord (P.E s) P.d).c ((cmFieldWord (P.E s) P.d).g^[(x.1 + 1) %
          Function.minimalPeriod (cmFieldWord (P.E s) P.d).g (unramSplitBaseEmb P s j)]
          (unramSplitBaseEmb P s j)) =
        (cmFieldWord (P.E s) P.d).g ((cmFieldWord (P.E s) P.d).c
          ((cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j)))
      rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply',
        ((cmFieldWord (P.E s) P.d).comm _).symm]

lemma unramTorusEquiv_c (r : TorusPos (unramTorusWord P s).m (unramTorusWord P s).h) :
    unramTorusEquiv P s ((unramTorusWord P s).toNativeCMWord.c r) =
      (unramWord P s).c (unramTorusEquiv P s r) := by
  apply Subtype.ext
  rcases r with ⟨i, x⟩ | ⟨j, x, o⟩
  · rw [TorusCMWord.c_inl]
    change (cmFieldWord (P.E s) P.d).g^[(x.1 + Function.minimalPeriod (cmFieldWord (P.E s) P.d).g
        (unramInertBaseEmb P s i) / 2) %
        (2 * (Function.minimalPeriod (cmFieldWord (P.E s) P.d).g (unramInertBaseEmb P s i) / 2))]
        (unramInertBaseEmb P s i) =
      (starRingEnd ℂ).comp ((cmFieldWord (P.E s) P.d).g^[x.1] (unramInertBaseEmb P s i))
    obtain ⟨_, h2m, hconj⟩ := unram_inert_halfPeriod P s i
    rw [h2m, Function.iterate_mod_minimalPeriod_eq, Function.iterate_add_apply, ← hconj,
      cmFrob_iterate_conj]
  · rw [TorusCMWord.c_inr]
    cases o
    · rfl
    · change (cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j) =
        (cmFieldWord (P.E s) P.d).c ((cmFieldWord (P.E s) P.d).c
          ((cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j)))
      exact ((cmFieldWord (P.E s) P.d).hc _).symm

lemma unramTorusEquiv_mark (r : TorusPos (unramTorusWord P s).m (unramTorusWord P s).h) :
    (unramWord P s).mark (unramTorusEquiv P s r) ↔ (unramTorusWord P s).toNativeCMWord.mark r := by
  rcases r with ⟨i, x⟩ | ⟨j, x, o⟩
  · rw [TorusCMWord.mark_inl]
    have hxlt : x.1 < 2 * (Function.minimalPeriod (cmFieldWord (P.E s) P.d).g (unramInertBaseEmb P s i) / 2) := x.2
    change (cmFieldWord (P.E s) P.d).mark ((cmFieldWord (P.E s) P.d).g^[x.1] (unramInertBaseEmb P s i)) ↔
      (if (cmFieldWord (P.E s) P.d).mark ((cmFieldWord (P.E s) P.d).g^[x.1 %
        (2 * (Function.minimalPeriod (cmFieldWord (P.E s) P.d).g (unramInertBaseEmb P s i) / 2))]
        (unramInertBaseEmb P s i)) then (1 : ℤ) else 0) = 1
    rw [Nat.mod_eq_of_lt hxlt]
    split_ifs with h <;> simp [h]
  · rw [TorusCMWord.mark_inr]
    have hxlt : x.1 < Function.minimalPeriod (cmFieldWord (P.E s) P.d).g (unramSplitBaseEmb P s j) := x.2
    cases o
    · simp only [eq_self, iff_true]
      change (cmFieldWord (P.E s) P.d).mark ((cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j)) ↔
        (if (cmFieldWord (P.E s) P.d).mark ((cmFieldWord (P.E s) P.d).g^[x.1 %
          Function.minimalPeriod (cmFieldWord (P.E s) P.d).g (unramSplitBaseEmb P s j)]
          (unramSplitBaseEmb P s j)) then (1 : ℤ) else 0) = 1
      rw [Nat.mod_eq_of_lt hxlt]
      split_ifs with h <;> simp [h]
    · simp only [Bool.true_eq_false, iff_false]
      change (cmFieldWord (P.E s) P.d).mark
          ((cmFieldWord (P.E s) P.d).c ((cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j))) ↔
        (if (cmFieldWord (P.E s) P.d).mark ((cmFieldWord (P.E s) P.d).g^[x.1 %
          Function.minimalPeriod (cmFieldWord (P.E s) P.d).g (unramSplitBaseEmb P s j)]
          (unramSplitBaseEmb P s j)) then (1 : ℤ) else 0) ≠ 1
      rw [Nat.mod_eq_of_lt hxlt, (cmFieldWord (P.E s) P.d).cm]
      split_ifs with h <;> simp [h]

/-- Mark bijection `(unramTorusWord P s).toNativeCMWord.Mark ≃ (AuxPrimeMarked.unramWord P s).Mark`. -/
def unramTorusMarkEquiv :
    (unramTorusWord P s).toNativeCMWord.Mark ≃ (unramWord P s).Mark :=
  NativeCMWord.markEquivOfEquiv (unramTorusWord P s).toNativeCMWord (unramWord P s)
    (unramTorusEquiv P s) (unramTorusEquiv_mark P s)

lemma unramTorus_radius_eq (r : (unramTorusWord P s).toNativeCMWord.Mark) :
    (unramTorusWord P s).toNativeCMWord.radius P.d r =
      (unramWord P s).radius P.d (unramTorusMarkEquiv P s r) :=
  (NativeCMWord.radius_of_equiv (unramTorusWord P s).toNativeCMWord (unramWord P s)
    (unramTorusEquiv P s) (unramTorusEquiv_g P s) (unramTorusEquiv_mark P s) P.d r).symm

lemma unramTorus_predExp_eq (r : (unramTorusWord P s).toNativeCMWord.Mark) :
    (unramTorusWord P s).toNativeCMWord.predExp r =
      (unramWord P s).predExp (unramTorusMarkEquiv P s r) :=
  (NativeCMWord.predExp_of_equiv (unramTorusWord P s).toNativeCMWord (unramWord P s)
    (unramTorusEquiv P s) (unramTorusEquiv_g P s) (unramTorusEquiv_mark P s) r).symm

lemma unramTorus_predMark_eq (r : (unramTorusWord P s).toNativeCMWord.Mark) :
    unramTorusMarkEquiv P s ((unramTorusWord P s).toNativeCMWord.predMark r) =
      (unramWord P s).predMark (unramTorusMarkEquiv P s r) :=
  (NativeCMWord.predMark_of_equiv (unramTorusWord P s).toNativeCMWord (unramWord P s)
    (unramTorusEquiv P s) (unramTorusEquiv_g P s) (unramTorusEquiv_mark P s) r).symm

/-- Exact rational radius identification `ha` between `AuxPrimeMarked.numer / denom` and
`New.Raynaud.markRadius` on `unramTorusWord P s`! -/
theorem unramTorus_numer_eq_denom_mul_markRadius
    (r : (unramTorusWord P s).toNativeCMWord.Mark) :
    (AuxPrimeMarked.numer P s (unramWordMarkEquiv P s (unramTorusMarkEquiv P s r)).val : ℚ) =
      (AuxPrimeMarked.denom P s : ℚ) *
        markRadius P.d (unramTorusWord P s).m (unramTorusWord P s).h
          (unramTorusWord P s).b (unramTorusWord P s).bZ
          (unramTorusWord P s).b' (unramTorusWord P s).bZ'
          ((unramTorusWord P s).markEquiv r) := by
  have hreal : ((AuxPrimeMarked.numer P s (unramWordMarkEquiv P s (unramTorusMarkEquiv P s r)).val : ℚ) : ℝ) =
      (((AuxPrimeMarked.denom P s : ℚ) *
        markRadius P.d (unramTorusWord P s).m (unramTorusWord P s).h
          (unramTorusWord P s).b (unramTorusWord P s).bZ
          (unramTorusWord P s).b' (unramTorusWord P s).bZ'
          ((unramTorusWord P s).markEquiv r) : ℚ) : ℝ) := by
    rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
      TorusCMWord.markRadius_eq_radius, unramTorus_radius_eq P s r,
      AuxPrimeMarked.unramWord_radius_eq P s (unramTorusMarkEquiv P s r)]
    have hdenom_pos : (0 : ℝ) < (AuxPrimeMarked.denom P s : ℝ) :=
      Nat.cast_pos.2 (AuxPrimeMarked.denom_pos P s)
    field_simp [hdenom_pos.ne']
  exact Rat.cast_injective hreal

lemma dvd_denom_auxPrime : (P.d - 1) ∣ AuxPrimeMarked.denom P s := by
  rw [AuxPrimeMarked.denom]
  have hdvd : (P.d - 1) ∣ (P.d ^ AuxPrimeMarked.period P s - 1) := by
    have haux : ∀ n : ℕ, (P.d - 1) ∣ (P.d ^ n - 1) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : 1 ≤ P.d ^ n := Nat.one_le_pow _ _ P.d_prime.pos
        have hp1 : 1 ≤ P.d := P.d_prime.one_le
        have h2 : P.d ^ (n + 1) - 1 = P.d * (P.d ^ n - 1) + (P.d - 1) := by
          zify [h1, hp1, Nat.one_le_pow (n + 1) P.d P.d_prime.pos]; ring
        rw [h2]; exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)
    exact haux (AuxPrimeMarked.period P s)
  exact dvd_mul_of_dvd_right hdvd 2

/-! ## §2. Exact Physical Similitude Torus and Teichmüller Characters on `auxFullTorus P s` -/

/-- Residue field `𝓞 (P.E s) ⧸ i.1.asIdeal` of an unramified inert place above `P.d`. -/
abbrev UnramQuotInert (i : UnramInertPlace P s) : Type := 𝓞 (P.E s) ⧸ i.1.asIdeal

/-- Residue field `𝓞 (P.E s) ⧸ (unramSplitPairRep j).asIdeal` of an unramified split pair above `P.d`. -/
abbrev UnramQuotSplit (j : UnramSplitPair P s) : Type := 𝓞 (P.E s) ⧸ (unramSplitPairRep j).asIdeal

omit [PadicPlace P.d] in
instance instFieldUnramQuotInert (i : UnramInertPlace P s) : Field (UnramQuotInert P s i) :=
  haveI : i.1.asIdeal.IsMaximal := i.1.isMaximal
  Ideal.Quotient.field i.1.asIdeal

omit [PadicPlace P.d] in
instance instFieldUnramQuotSplit (j : UnramSplitPair P s) : Field (UnramQuotSplit P s j) :=
  haveI : (unramSplitPairRep j).asIdeal.IsMaximal := (unramSplitPairRep j).isMaximal
  Ideal.Quotient.field (unramSplitPairRep j).asIdeal

omit [PadicPlace P.d] in
instance instCharPUnramQuotInert (i : UnramInertPlace P s) : CharP (UnramQuotInert P s i) P.d := by
  refine (CharP.charP_iff_prime_eq_zero P.d_prime).2 ?_
  have h0 : Ideal.Quotient.mk i.1.asIdeal (P.d : 𝓞 (P.E s)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 i.2.1
  simpa only [map_natCast] using h0

omit [PadicPlace P.d] in
instance instCharPUnramQuotSplit (j : UnramSplitPair P s) : CharP (UnramQuotSplit P s j) P.d := by
  refine (CharP.charP_iff_prime_eq_zero P.d_prime).2 ?_
  have h0 : Ideal.Quotient.mk (unramSplitPairRep j).asIdeal (P.d : 𝓞 (P.E s)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 (unramSplitPairRep_mem j)
  simpa only [map_natCast] using h0

omit [PadicPlace P.d] in
instance instAlgUnramQuotInert (i : UnramInertPlace P s) : Algebra (ZMod P.d) (UnramQuotInert P s i) :=
  ZMod.algebra (UnramQuotInert P s i) P.d

omit [PadicPlace P.d] in
instance instAlgUnramQuotSplit (j : UnramSplitPair P s) : Algebra (ZMod P.d) (UnramQuotSplit P s j) :=
  ZMod.algebra (UnramQuotSplit P s j) P.d

lemma card_unramQuotInert (i : UnramInertPlace P s) :
    Fintype.card (UnramQuotInert P s i) = P.d ^ (2 * (unramTorusWord P s).m i) := by
  rw [unramTorusWord_two_mul_m P s i, ← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply]
  exact i.1.q_eq_pow_inertiaDeg i.2.1

lemma card_unramQuotSplit (j : UnramSplitPair P s) :
    Fintype.card (UnramQuotSplit P s j) = P.d ^ (unramTorusWord P s).h j := by
  rw [unramTorusWord_h P s j, ← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply]
  exact (unramSplitPairRep j).q_eq_pow_inertiaDeg (unramSplitPairRep_mem j)

omit [PadicPlace P.d] in
/-- Residue-field complex conjugation isomorphism `𝓞 (P.E s) ⧸ w ≃+* 𝓞 (P.E s) ⧸ star w`. -/
def starQuotEquiv (w : FinPlace (P.E s)) :
    (𝓞 (P.E s) ⧸ w.asIdeal) ≃+* (𝓞 (P.E s) ⧸ (star w).asIdeal) :=
  Ideal.quotientEquiv w.asIdeal (star w).asIdeal
    (starRingAut : 𝓞 (P.E s) ≃+* 𝓞 (P.E s))
    (by rw [Ideal.map_comap_of_equiv]; rfl)

/-- Physical Teichmüller character at an unramified inert place `i`, read directly from `embAuxTorusWeight`. -/
def unramTauI (i : UnramInertPlace P s) : (UnramQuotInert P s i)ˣ →* ℂ_[P.d]ˣ :=
  let wA : AuxPlace P s := ⟨i.1, (mem_finPlacesAbove_iff P.d_prime).2 i.2.1⟩
  { toFun := fun u ↦ embAuxTorusWeight P s (unramInertBaseEmb P s i) (Function.update (1 : auxFullTorus P s) wA u)
    map_one' := by
      have h1 : Function.update (1 : auxFullTorus P s) wA 1 = 1 := by
        ext v; by_cases hv : v = wA <;> simp [hv]
      rw [h1, map_one]
    map_mul' := fun u₁ u₂ ↦ by
      have hm : Function.update (1 : auxFullTorus P s) wA (u₁ * u₂) =
          Function.update (1 : auxFullTorus P s) wA u₁ * Function.update (1 : auxFullTorus P s) wA u₂ := by
        ext v; simp only [Pi.mul_apply]; by_cases hv : v = wA
        · subst hv; simp
        · simp [hv]
      rw [hm, map_mul] }

/-- Physical Teichmüller character at an unramified split pair `j`, read directly from `embAuxTorusWeight`. -/
def unramTauS (j : UnramSplitPair P s) : (UnramQuotSplit P s j)ˣ →* ℂ_[P.d]ˣ :=
  let wA : AuxPlace P s := ⟨unramSplitPairRep j, (mem_finPlacesAbove_iff P.d_prime).2 (unramSplitPairRep_mem j)⟩
  { toFun := fun u ↦ embAuxTorusWeight P s (unramSplitBaseEmb P s j) (Function.update (1 : auxFullTorus P s) wA u)
    map_one' := by
      have h1 : Function.update (1 : auxFullTorus P s) wA 1 = 1 := by
        ext v; by_cases hv : v = wA <;> simp [hv]
      rw [h1, map_one]
    map_mul' := fun u₁ u₂ ↦ by
      have hm : Function.update (1 : auxFullTorus P s) wA (u₁ * u₂) =
          Function.update (1 : auxFullTorus P s) wA u₁ * Function.update (1 : auxFullTorus P s) wA u₂ := by
        ext v; simp only [Pi.mul_apply]; by_cases hv : v = wA
        · subst hv; simp
        · simp [hv]
      rw [hm, map_mul] }

private lemma embAuxTorusWeight_injective_at_place (σ : P.E s →+* ℂ) (wA : AuxPlace P s)
    (hw : placeOfEmb (ιₚ.comp σ) = wA.1) :
    Function.Injective (fun u : (𝓞 (P.E s) ⧸ wA.1.asIdeal)ˣ ↦
      embAuxTorusWeight P s σ (Function.update (1 : auxFullTorus P s) wA u)) := by
  obtain ⟨w, hw_mem⟩ := wA
  dsimp only at hw
  subst hw
  exact embAuxTorusWeight_injective_single P s σ

lemma unramTauI_injective (i : UnramInertPlace P s) : Function.Injective (unramTauI P s i) :=
  embAuxTorusWeight_injective_at_place P s (unramInertBaseEmb P s i)
    ⟨i.1, (mem_finPlacesAbove_iff P.d_prime).2 i.2.1⟩ (placeOfEmb_unramInertBaseEmb P s i)

lemma unramTauS_injective (j : UnramSplitPair P s) : Function.Injective (unramTauS P s j) :=
  embAuxTorusWeight_injective_at_place P s (unramSplitBaseEmb P s j)
    ⟨unramSplitPairRep j, (mem_finPlacesAbove_iff P.d_prime).2 (unramSplitPairRep_mem j)⟩
    (placeOfEmb_unramSplitBaseEmb P s j)

lemma embAuxTorusWeight_eq_of_place_eq (σ : P.E s →+* ℂ) (η₁ η₂ : auxFullTorus P s)
    (h : η₁ ⟨placeOfEmb (ιₚ.comp σ), (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩ =
      η₂ ⟨placeOfEmb (ιₚ.comp σ), (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩) :
    embAuxTorusWeight P s σ η₁ = embAuxTorusWeight P s σ η₂ := by
  simp only [embAuxTorusWeight, MonoidHom.coe_mk, OneHom.coe_mk, h]

private lemma embAuxTorusWeight_update_zmod (σ : P.E s →+* ℂ) (wA : AuxPlace P s)
    (hw : placeOfEmb (ιₚ.comp σ) = wA.1)
    [Algebra (ZMod P.d) (𝓞 (P.E s) ⧸ wA.1.asIdeal)] (r : (ZMod P.d)ˣ) :
    embAuxTorusWeight P s σ (Function.update (1 : auxFullTorus P s) wA
      (Units.map (algebraMap (ZMod P.d) (𝓞 (P.E s) ⧸ wA.1.asIdeal) :
        ZMod P.d →* 𝓞 (P.E s) ⧸ wA.1.asIdeal) r)) = teichmullerZMod P.d r := by
  let η : auxFullTorus P s := Function.update (1 : auxFullTorus P s) wA
    (Units.map (algebraMap (ZMod P.d) (𝓞 (P.E s) ⧸ wA.1.asIdeal) :
      ZMod P.d →* 𝓞 (P.E s) ⧸ wA.1.asIdeal) r)
  let z := embAuxTorusWeight P s σ η
  have hmem : (z : ℂ_[P.d]) ∈ valRingCp P.d := (embAuxTorusWeight_norm_eq_one P s σ η).le
  let n := r.val.val
  let φ := ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (valRingCp P.d))
  have htors : z ^ Fintype.card (auxFullTorus P s) = 1 :=
    ((embAuxTorusWeight P s σ).map_pow η _).symm.trans
      ((congrArg (embAuxTorusWeight P s σ) (show η ^ Fintype.card (auxFullTorus P s) = 1 from pow_card_eq_one)).trans
        (map_one _))
  change z = teichmullerLift φ r
  refine teichmullerLift_unique φ r (ζ := z) hmem (coprime_card_auxFullTorus P s) htors ?_
  have hlift : Ideal.Quotient.mk (placeOfEmb (ιₚ.comp σ)).asIdeal (n : 𝓞 (P.E s)) =
      (η ⟨placeOfEmb (ιₚ.comp σ), (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩).val := by
    obtain ⟨w, hw_mem⟩ := wA
    dsimp only at hw
    subst hw
    simp only [η, Function.update_self, Units.coe_map, MonoidHom.coe_ofClass]
    calc Ideal.Quotient.mk (placeOfEmb (ιₚ.comp σ)).asIdeal (n : 𝓞 (P.E s))
        = (n : 𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp σ)).asIdeal) := map_natCast _ n
      _ = algebraMap (ZMod P.d) _ (n : ZMod P.d) := (map_natCast (algebraMap (ZMod P.d) _) n).symm
      _ = algebraMap (ZMod P.d) _ r.val := congrArg _ (ZMod.natCast_zmod_val r.val)
  have hclose := embAuxTorusWeight_spec P s σ η (n : 𝓞 (P.E s)) hlift
  have hnz : ‖(z : ℂ_[P.d]) - (n : ℂ_[P.d])‖ < 1 := by simpa [z] using hclose
  let z₀ : valRingCp P.d := ⟨(z : ℂ_[P.d]), hmem⟩
  have heq : IsLocalRing.residue (valRingCp P.d) z₀ =
      IsLocalRing.residue (valRingCp P.d) (n : valRingCp P.d) := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, isUnit_integer_iff_norm_eq_one]
    exact hnz.ne
  exact heq.trans ((map_natCast (IsLocalRing.residue _) n).trans
    ((map_natCast φ n).symm.trans (congrArg φ (ZMod.natCast_zmod_val r.val))))

lemma unramTauI_comp (i : UnramInertPlace P s) (r : (ZMod P.d)ˣ) :
    unramTauI P s i (Units.map (algebraMap (ZMod P.d) (UnramQuotInert P s i) :
        ZMod P.d →* UnramQuotInert P s i) r) = teichmullerZMod P.d r :=
  embAuxTorusWeight_update_zmod P s (unramInertBaseEmb P s i)
    ⟨i.1, (mem_finPlacesAbove_iff P.d_prime).2 i.2.1⟩ (placeOfEmb_unramInertBaseEmb P s i) r

lemma unramTauS_comp (j : UnramSplitPair P s) (r : (ZMod P.d)ˣ) :
    unramTauS P s j (Units.map (algebraMap (ZMod P.d) (UnramQuotSplit P s j) :
        ZMod P.d →* UnramQuotSplit P s j) r) = teichmullerZMod P.d r :=
  embAuxTorusWeight_update_zmod P s (unramSplitBaseEmb P s j)
    ⟨unramSplitPairRep j, (mem_finPlacesAbove_iff P.d_prime).2 (unramSplitPairRep_mem j)⟩
    (placeOfEmb_unramSplitBaseEmb P s j) r

/-- The canonical unramified similitude torus `ERH.similitudeTorus` on `UnramQuotInert` and `UnramQuotSplit`. -/
abbrev unramSimilitudeTorus : Type :=
  similitudeTorus P.d (UnramQuotInert P s) (UnramQuotSplit P s) (unramTorusWord P s).m

omit [PadicPlace P.d] in
private lemma cast_units_one {w₁ w₂ : FinPlace (P.E s)} (h : w₁ = w₂) :
    cast (congrArg (fun w : FinPlace (P.E s) ↦ (𝓞 (P.E s) ⧸ w.asIdeal)ˣ) h)
      (1 : (𝓞 (P.E s) ⧸ w₁.asIdeal)ˣ) = 1 := by
  subst h; rfl

omit [PadicPlace P.d] in
private lemma cast_units_mul {w₁ w₂ : FinPlace (P.E s)} (h : w₁ = w₂)
    (a b : (𝓞 (P.E s) ⧸ w₁.asIdeal)ˣ) :
    cast (congrArg (fun w : FinPlace (P.E s) ↦ (𝓞 (P.E s) ⧸ w.asIdeal)ˣ) h) (a * b) =
      cast (congrArg (fun w : FinPlace (P.E s) ↦ (𝓞 (P.E s) ⧸ w.asIdeal)ˣ) h) a *
        cast (congrArg (fun w : FinPlace (P.E s) ↦ (𝓞 (P.E s) ⧸ w.asIdeal)ˣ) h) b := by
  subst h; rfl

/-- Embed `unramSimilitudeTorus P s` into `auxFullTorus P s` (acting trivially at ramified places,
by `γ.1.1 i` at unramified inert places `i`, by `(γ.1.2.1 j).1` at `unramSplitPairRep j`, and by
`starQuotEquiv (γ.1.2.1 j).2` at `star (unramSplitPairRep j)`). -/
def similitudeToAuxFullTorus : unramSimilitudeTorus P s →* auxFullTorus P s where
  toFun γ w :=
    if hr : AuxPrimeDieudonne.rEInt P s ∈ w.1.asIdeal then 1
    else if hst : star w.1 = w.1 then
      γ.1.1 ⟨w.1, (mem_finPlacesAbove_iff P.d_prime).1 w.2, hr, hst⟩
    else
      let j : UnramSplitPair P s := Quotient.mk _ ⟨w.1, (mem_finPlacesAbove_iff P.d_prime).1 w.2, hr, hst⟩
      if hw : w.1 = unramSplitPairRep j then
        cast (congrArg (fun v : FinPlace (P.E s) ↦ (𝓞 (P.E s) ⧸ v.asIdeal)ˣ) hw.symm) (γ.1.2.1 j).1
      else
        have hrep : w.1 = unramSplitPairRep j ∨ w.1 = star (unramSplitPairRep j) :=
          Quotient.exact (Quotient.out_eq j).symm
        have hw' : w.1 = star (unramSplitPairRep j) := hrep.resolve_left hw
        cast (congrArg (fun v : FinPlace (P.E s) ↦ (𝓞 (P.E s) ⧸ v.asIdeal)ˣ) hw'.symm)
          (Units.map (starQuotEquiv P s (unramSplitPairRep j)).toMonoidHom (γ.1.2.1 j).2)
  map_one' := by
    funext w
    dsimp only
    split_ifs with hr hst hw
    · rfl
    · rfl
    · exact cast_units_one P s hw.symm
    · let j : UnramSplitPair P s := Quotient.mk _ ⟨w.1, (mem_finPlacesAbove_iff P.d_prime).1 w.2, hr, hst⟩
      have hrep : w.1 = unramSplitPairRep j ∨ w.1 = star (unramSplitPairRep j) :=
        Quotient.exact (Quotient.out_eq j).symm
      have hw' : w.1 = star (unramSplitPairRep j) := hrep.resolve_left hw
      change cast (congrArg (fun v : FinPlace (P.E s) ↦ (𝓞 (P.E s) ⧸ v.asIdeal)ˣ) hw'.symm)
          (Units.map (starQuotEquiv P s (unramSplitPairRep j)).toMonoidHom 1) = 1
      rw [map_one]
      exact cast_units_one P s hw'.symm
  map_mul' γ₁ γ₂ := by
    funext w
    dsimp only [Pi.mul_apply]
    split_ifs with hr hst hw
    · simp
    · rfl
    · exact cast_units_mul P s hw.symm (γ₁.1.2.1 _).1 (γ₂.1.2.1 _).1
    · let j : UnramSplitPair P s := Quotient.mk _ ⟨w.1, (mem_finPlacesAbove_iff P.d_prime).1 w.2, hr, hst⟩
      have hrep : w.1 = unramSplitPairRep j ∨ w.1 = star (unramSplitPairRep j) :=
        Quotient.exact (Quotient.out_eq j).symm
      have hw' : w.1 = star (unramSplitPairRep j) := hrep.resolve_left hw
      change cast (congrArg (fun v : FinPlace (P.E s) ↦ (𝓞 (P.E s) ⧸ v.asIdeal)ˣ) hw'.symm)
          (Units.map (starQuotEquiv P s (unramSplitPairRep j)).toMonoidHom
            ((γ₁.1.2.1 j).2 * (γ₂.1.2.1 j).2)) = _
      rw [map_mul]
      exact cast_units_mul P s hw'.symm _ _

private lemma cast_splitRep_fst {j₁ j₂ : UnramSplitPair P s} (hj : j₁ = j₂)
    (γ : unramSimilitudeTorus P s)
    (hc : (UnramQuotSplit P s j₁)ˣ = (UnramQuotSplit P s j₂)ˣ) :
    cast hc (γ.1.2.1 j₁).1 = (γ.1.2.1 j₂).1 := by
  subst hj; rfl

private lemma cast_splitRep_snd {j₁ j₂ : UnramSplitPair P s} (hj : j₁ = j₂)
    (γ : unramSimilitudeTorus P s)
    (hc : (𝓞 (P.E s) ⧸ (star (unramSplitPairRep j₁)).asIdeal)ˣ =
      (𝓞 (P.E s) ⧸ (star (unramSplitPairRep j₂)).asIdeal)ˣ) :
    cast hc (Units.map (starQuotEquiv P s (unramSplitPairRep j₁)).toMonoidHom (γ.1.2.1 j₁).2) =
      Units.map (starQuotEquiv P s (unramSplitPairRep j₂)).toMonoidHom (γ.1.2.1 j₂).2 := by
  subst hj; rfl

private lemma similitudeToAuxFullTorus_splitRep (γ : unramSimilitudeTorus P s)
    (j : UnramSplitPair P s) :
    similitudeToAuxFullTorus P s γ
      ⟨unramSplitPairRep j, (mem_finPlacesAbove_iff P.d_prime).2 (unramSplitPairRep_mem j)⟩ =
        (γ.1.2.1 j).1 := by
  dsimp only [similitudeToAuxFullTorus, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [dite_eq_right (fun h ↦ absurd h (unramSplitPairRep_notMem_rE j)),
    dite_eq_right (fun h ↦ absurd h (unramSplitPairRep_star_ne j))]
  have hj_eq : (Quotient.mk _ ⟨unramSplitPairRep j, unramSplitPairRep_mem j,
      unramSplitPairRep_notMem_rE j, unramSplitPairRep_star_ne j⟩ : UnramSplitPair P s) = j :=
    Quotient.out_eq j
  rw [dite_eq_left (congrArg unramSplitPairRep hj_eq).symm]
  exact cast_splitRep_fst P s hj_eq γ _

private lemma similitudeToAuxFullTorus_star_splitRep (γ : unramSimilitudeTorus P s)
    (j : UnramSplitPair P s) :
    similitudeToAuxFullTorus P s γ
      ⟨star (unramSplitPairRep j),
        (mem_finPlacesAbove_iff P.d_prime).2 (by rw [mem_star_place]; simpa using unramSplitPairRep_mem j)⟩ =
        Units.map (starQuotEquiv P s (unramSplitPairRep j)).toMonoidHom (γ.1.2.1 j).2 := by
  have hw₁_not_rE : AuxPrimeDieudonne.rEInt P s ∉ (star (unramSplitPairRep j)).asIdeal := by
    rw [rEInt_mem_star_iff]; exact unramSplitPairRep_notMem_rE j
  have hw₁_star_ne : star (star (unramSplitPairRep j)) ≠ star (unramSplitPairRep j) := fun h ↦
    unramSplitPairRep_star_ne j (by simpa using h.symm)
  dsimp only [similitudeToAuxFullTorus, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [dite_eq_right (fun h ↦ absurd h hw₁_not_rE), dite_eq_right (fun h ↦ absurd h hw₁_star_ne)]
  have hj₁_eq : (Quotient.mk _ ⟨star (unramSplitPairRep j),
      by rw [mem_star_place]; simpa using unramSplitPairRep_mem j,
      hw₁_not_rE, hw₁_star_ne⟩ : UnramSplitPair P s) = j :=
    Eq.trans (Quotient.sound (Or.inr rfl)) (Quotient.out_eq j)
  have hne : star (unramSplitPairRep j) ≠
      unramSplitPairRep (Quotient.mk _ ⟨star (unramSplitPairRep j),
        by rw [mem_star_place]; simpa using unramSplitPairRep_mem j,
        hw₁_not_rE, hw₁_star_ne⟩ : UnramSplitPair P s) := by
    rw [hj₁_eq]; exact unramSplitPairRep_star_ne j
  rw [dite_eq_right (fun h ↦ absurd h hne)]
  exact cast_splitRep_snd P s hj₁_eq γ _

private lemma embAuxTorusWeight_star_split (γ : unramSimilitudeTorus P s) (j : UnramSplitPair P s) :
    embAuxTorusWeight P s ((starRingEnd ℂ).comp (unramSplitBaseEmb P s j))
      (similitudeToAuxFullTorus P s γ) = unramTauS P s j (γ.1.2.1 j).2 := by
  let σ₀ := unramSplitBaseEmb P s j
  let σ₁ := (starRingEnd ℂ).comp σ₀
  let w₀ : AuxPlace P s := ⟨unramSplitPairRep j,
    (mem_finPlacesAbove_iff P.d_prime).2 (unramSplitPairRep_mem j)⟩
  let w₁ : AuxPlace P s := ⟨star (unramSplitPairRep j),
    (mem_finPlacesAbove_iff P.d_prime).2 (by rw [mem_star_place]; simpa using unramSplitPairRep_mem j)⟩
  have hpl₁ : placeOfEmb (ιₚ.comp σ₁) = w₁.1 := by
    rw [placeOfEmb_conj_eq_star, placeOfEmb_unramSplitBaseEmb]
  have hval_w₁ : similitudeToAuxFullTorus P s γ w₁ =
      Units.map (starQuotEquiv P s (unramSplitPairRep j)).toMonoidHom (γ.1.2.1 j).2 :=
    similitudeToAuxFullTorus_star_splitRep P s γ j
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (γ.1.2.1 j).2.val
  have hmk₁ : Ideal.Quotient.mk (placeOfEmb (ιₚ.comp σ₁)).asIdeal (star a) =
      (similitudeToAuxFullTorus P s γ ⟨placeOfEmb (ιₚ.comp σ₁),
        (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩).val := by
    have hgen : ∀ (wA : AuxPlace P s), wA = w₁ →
        Ideal.Quotient.mk wA.1.asIdeal (star a) = (similitudeToAuxFullTorus P s γ wA).val := by
      rintro wA rfl
      rw [hval_w₁]
      change Ideal.Quotient.mk (star (unramSplitPairRep j)).asIdeal (star a) =
        starQuotEquiv P s (unramSplitPairRep j) (γ.1.2.1 j).2.val
      rw [← ha, starQuotEquiv, Ideal.quotientEquiv_apply]
      rfl
    exact hgen ⟨placeOfEmb (ιₚ.comp σ₁),
      (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩ (Subtype.ext hpl₁)
  have hspec₁ := embAuxTorusWeight_spec P s σ₁ (similitudeToAuxFullTorus P s γ) (star a) hmk₁
  have hσ₁_star : σ₁ ((star a : 𝓞 (P.E s)) : P.E s) = σ₀ (a : P.E s) := by
    change star (σ₀ (star (a : P.E s))) = σ₀ (a : P.E s)
    rw [map_star_complex, star_star]
  rw [hσ₁_star] at hspec₁
  have hmk₀ : Ideal.Quotient.mk (placeOfEmb (ιₚ.comp σ₀)).asIdeal a =
      (Function.update (1 : auxFullTorus P s) w₀ (γ.1.2.1 j).2
        ⟨placeOfEmb (ιₚ.comp σ₀),
          (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩).val := by
    have hgen : ∀ (wA : AuxPlace P s), wA = w₀ →
        Ideal.Quotient.mk wA.1.asIdeal a = (Function.update (1 : auxFullTorus P s) w₀ (γ.1.2.1 j).2 wA).val := by
      rintro wA rfl
      rw [Function.update_self]
      exact ha
    exact hgen ⟨placeOfEmb (ιₚ.comp σ₀),
      (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩
      (Subtype.ext (placeOfEmb_unramSplitBaseEmb P s j))
  have hspec₀ := embAuxTorusWeight_spec P s σ₀
    (Function.update (1 : auxFullTorus P s) w₀ (γ.1.2.1 j).2) a hmk₀
  let ζ₁ := embAuxTorusWeight P s σ₁ (similitudeToAuxFullTorus P s γ)
  let ζ₂ := unramTauS P s j (γ.1.2.1 j).2
  have hf_eq : (placeOfEmb (ιₚ.comp σ₁)).asIdeal.inertiaDeg ℤ =
      (placeOfEmb (ιₚ.comp σ₀)).asIdeal.inertiaDeg ℤ := by
    rw [hpl₁, placeOfEmb_unramSplitBaseEmb]
    have hq₁ := (star (unramSplitPairRep j)).q_eq_pow_inertiaDeg ((mem_finPlacesAbove_iff P.d_prime).1 w₁.2)
    have hq₀ := (unramSplitPairRep j).q_eq_pow_inertiaDeg (unramSplitPairRep_mem j)
    have hcard_eq : Fintype.card (𝓞 (P.E s) ⧸ (star (unramSplitPairRep j)).asIdeal) =
        Fintype.card (𝓞 (P.E s) ⧸ (unramSplitPairRep j).asIdeal) :=
      Fintype.card_congr (starQuotEquiv P s (unramSplitPairRep j)).symm.toEquiv
    exact Nat.pow_right_injective P.d_prime.two_le (by
      change P.d ^ (star (unramSplitPairRep j)).asIdeal.inertiaDeg ℤ =
        P.d ^ (unramSplitPairRep j).asIdeal.inertiaDeg ℤ
      rw [← hq₁, ← hq₀, FinPlace.q, FinPlace.q, Ideal.absNorm_apply, Ideal.absNorm_apply,
        Submodule.cardQuot_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card]
      exact hcard_eq)
  let q := P.d ^ (placeOfEmb (ιₚ.comp σ₀)).asIdeal.inertiaDeg ℤ
  have hq_gt1 : 1 < q := one_lt_pow₀ P.d_prime.one_lt (Ideal.inertiaDeg_pos _ ℤ).ne'
  have hqm1_pos : 0 < q - 1 := by omega
  have hcop_qm1 : P.d.Coprime (q - 1) := by
    have hdvd : P.d ∣ q := dvd_pow_self P.d (Ideal.inertiaDeg_pos _ ℤ).ne'
    rw [P.d_prime.coprime_iff_not_dvd]; intro hsub
    have h1 : P.d ∣ 1 := by have := Nat.dvd_sub hdvd hsub; rwa [Nat.sub_sub_self hq_gt1.le] at this
    exact P.d_prime.not_dvd_one h1
  have hζ₁_pow : ζ₁ ^ (q - 1) = 1 := by
    have h := embAuxTorusWeight_pow_eq_one P s σ₁ (similitudeToAuxFullTorus P s γ)
    rwa [hf_eq] at h
  have hζ₂_pow : ζ₂ ^ (q - 1) = 1 :=
    embAuxTorusWeight_pow_eq_one P s σ₀ (Function.update (1 : auxFullTorus P s) w₀ (γ.1.2.1 j).2)
  have hnorm_sub : ‖(ζ₁ : ℂ_[P.d]) - (ζ₂ : ℂ_[P.d])‖ < 1 := by
    have hsp : (ζ₁ : ℂ_[P.d]) - (ζ₂ : ℂ_[P.d]) =
        ((ζ₁ : ℂ_[P.d]) - ιₚ (σ₀ (a : P.E s))) - ((ζ₂ : ℂ_[P.d]) - ιₚ (σ₀ (a : P.E s))) := by ring
    rw [hsp, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hspec₁ (by rwa [norm_neg]))
  have hζ₂_norm : ‖(ζ₂ : ℂ_[P.d])‖ = 1 :=
    (isOfFinOrder_iff_pow_eq_one.2 ⟨q - 1, hqm1_pos, congrArg Units.val hζ₂_pow⟩).norm_eq_one
  let u : ℂ_[P.d] := (ζ₁ : ℂ_[P.d]) * ((ζ₂ : ℂ_[P.d]))⁻¹
  have hu_pow : u ^ (q - 1) = 1 := by
    dsimp only [u]
    rw [mul_pow, inv_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      hζ₁_pow, hζ₂_pow, Units.val_one, inv_one, mul_one]
  have hu_lt : ‖u - 1‖ < 1 := by
    have h1 : u - 1 = ((ζ₁ : ℂ_[P.d]) - (ζ₂ : ℂ_[P.d])) * ((ζ₂ : ℂ_[P.d]))⁻¹ := by
      dsimp only [u]; field_simp [ζ₂.ne_zero]
    rw [h1, norm_mul, norm_inv, hζ₂_norm, inv_one, mul_one]; exact hnorm_sub
  by_contra hne
  have hu_ne1 : u ≠ 1 := fun h1 ↦ hne (Units.ext (eq_of_mul_inv_eq_one h1))
  have hsum_zero : ∑ t ∈ Finset.range (q - 1), u ^ t = 0 := by
    have hgeom := mul_geom_sum u (q - 1)
    rw [hu_pow, sub_self] at hgeom
    exact (mul_eq_zero.1 hgeom).resolve_left (sub_ne_zero.2 hu_ne1)
  have hsum_sub : ‖(∑ t ∈ Finset.range (q - 1), u ^ t) - ((q - 1 : ℕ) : ℂ_[P.d])‖ < 1 := by
    have heq : (∑ t ∈ Finset.range (q - 1), u ^ t) - ((q - 1 : ℕ) : ℂ_[P.d]) =
        ∑ t ∈ Finset.range (q - 1), (u ^ t - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [heq]
    have hu_le : ‖u‖ ≤ 1 := by
      have h1 : u = (u - 1) + 1 := by ring
      rw [h1]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu_lt.le norm_one.le)
    have hpow_le_u (t : ℕ) : ‖u ^ t - 1‖ ≤ ‖u - 1‖ := by
      induction t with
      | zero => simp
      | succ t ih =>
        have hsplit : u ^ (t + 1) - 1 = u ^ t * (u - 1) + (u ^ t - 1) := by ring
        rw [hsplit]
        have hmul_le : ‖u ^ t * (u - 1)‖ ≤ ‖u - 1‖ := by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu_le)
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hmul_le ih)
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (u - 1))
      fun t _ ↦ hpow_le_u t).trans_lt hu_lt
  rw [hsum_zero, zero_sub, norm_neg, hcop_qm1.norm_natCast_eq_one ℂ_[P.d]] at hsum_sub
  exact lt_irrefl 1 hsum_sub

/-- Exact match between `embAuxTorusWeight` on `similitudeToAuxFullTorus γ` and the
`TorusCMWord` character `markData` at EVERY unramified mark `r : (unramTorusWord P s).toNativeCMWord.Mark`! -/
theorem embAuxTorusWeight_similitudeToAuxFullTorus_mark
    (γ : unramSimilitudeTorus P s) (r : (unramTorusWord P s).toNativeCMWord.Mark) :
    let wI : UnramInertPlace P s → ℕ → unramSimilitudeTorus P s →* ℂ_[P.d]ˣ := fun i t ↦
      { toFun := fun g ↦ unramTauI P s i (g.1.1 i) ^ P.d ^ t
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
    let wS : UnramSplitPair P s → ℕ → unramSimilitudeTorus P s →* ℂ_[P.d]ˣ := fun j t ↦
      { toFun := fun g ↦ unramTauS P s j (g.1.2.1 j).1 ^ P.d ^ t
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
    let wS' : UnramSplitPair P s → ℕ → unramSimilitudeTorus P s →* ℂ_[P.d]ˣ := fun j t ↦
      { toFun := fun g ↦ unramTauS P s j (g.1.2.1 j).2 ^ P.d ^ t
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
    embAuxTorusWeight P s (unramTorusEquiv P s r.val).val (similitudeToAuxFullTorus P s γ) =
      markData (unramTorusWord P s).bZ' wI wS wS' ((unramTorusWord P s).markEquiv r) γ := by
  intro wI wS wS'
  have hiter_wt (σ : P.E s →+* ℂ) (n : ℕ) (η : auxFullTorus P s) :
      embAuxTorusWeight P s ((cmFieldWord (P.E s) P.d).g^[n] σ) η =
        embAuxTorusWeight P s σ η ^ P.d ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
      refine embAuxTorusWeight_of_frobCongr P s (fun y ↦ ?_) η
      simpa using (cmFieldWord_g_iter_place_and_congr P s 1 ((cmFieldWord (P.E s) P.d).g^[n] σ)).2 y
  rcases r with ⟨⟨i, x⟩ | ⟨j, x, o⟩, hr_mark⟩
  · -- Unramified inert place `i`
    have hmeq : (unramTorusWord P s).markEquiv ⟨Sum.inl ⟨i, x⟩, hr_mark⟩ =
        Sum.inl ⟨i, ⟨x, by simpa [TorusCMWord.mark_inl] using hr_mark⟩⟩ := rfl
    rw [hmeq]
    dsimp only [markData, wI, MonoidHom.coe_mk, OneHom.coe_mk]
    change embAuxTorusWeight P s ((cmFieldWord (P.E s) P.d).g^[x.1] (unramInertBaseEmb P s i))
        (similitudeToAuxFullTorus P s γ) = unramTauI P s i (γ.1.1 i) ^ P.d ^ x.1
    rw [hiter_wt]
    congr 1
    refine embAuxTorusWeight_eq_of_place_eq P s (unramInertBaseEmb P s i) _ _ ?_
    let wA : AuxPlace P s := ⟨i.1, (mem_finPlacesAbove_iff P.d_prime).2 i.2.1⟩
    have hw_eq : (⟨placeOfEmb (ιₚ.comp (unramInertBaseEmb P s i)),
        (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩ : AuxPlace P s) = wA :=
      Subtype.ext (placeOfEmb_unramInertBaseEmb P s i)
    rw [hw_eq, Function.update_self]
    dsimp only [similitudeToAuxFullTorus, MonoidHom.coe_mk, OneHom.coe_mk, wA]
    rw [dite_eq_right (fun h ↦ absurd h i.2.2.1), dite_eq_left i.2.2.2]
  · -- Unramified split pair `j`, orientation `o : Bool`
    have hmeq : (unramTorusWord P s).markEquiv ⟨Sum.inr ⟨j, (x, o)⟩, hr_mark⟩ = Sum.inr ⟨j, x⟩ := rfl
    rw [hmeq]
    dsimp only [markData, wS, wS', MonoidHom.coe_mk, OneHom.coe_mk]
    cases o
    · have hb : (unramTorusWord P s).bZ' j x.1 = 1 := by
        simpa [TorusCMWord.mark_inr] using hr_mark
      rw [ite_eq_left hb]
      change embAuxTorusWeight P s ((cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j))
          (similitudeToAuxFullTorus P s γ) = unramTauS P s j (γ.1.2.1 j).1 ^ P.d ^ x.1
      rw [hiter_wt]
      congr 1
      refine embAuxTorusWeight_eq_of_place_eq P s (unramSplitBaseEmb P s j) _ _ ?_
      let wA : AuxPlace P s := ⟨unramSplitPairRep j,
        (mem_finPlacesAbove_iff P.d_prime).2 (unramSplitPairRep_mem j)⟩
      have hw_eq : (⟨placeOfEmb (ιₚ.comp (unramSplitBaseEmb P s j)),
          (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩ : AuxPlace P s) = wA :=
        Subtype.ext (placeOfEmb_unramSplitBaseEmb P s j)
      rw [hw_eq, Function.update_self]
      exact similitudeToAuxFullTorus_splitRep P s γ j
    · have hb : (unramTorusWord P s).bZ' j x.1 ≠ 1 := by
        simpa [TorusCMWord.mark_inr] using hr_mark
      rw [ite_eq_right hb]
      change embAuxTorusWeight P s ((starRingEnd ℂ).comp
          ((cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j)))
          (similitudeToAuxFullTorus P s γ) = unramTauS P s j (γ.1.2.1 j).2 ^ P.d ^ x.1
      rw [← cmFrob_iterate_conj, hiter_wt, embAuxTorusWeight_star_split]

/-- Similitude product law on `similitudeToAuxFullTorus γ` at EVERY unramified complex embedding
`σ : UnramEmb P s`: `embAuxTorusWeight σ η * embAuxTorusWeight (star ∘ σ) η = teichmullerZMod P.d γ.1.2.2`
(exact input hypothesis of `erh-20`'s unramified Picard comparison `hFsim`!). -/
theorem embAuxTorusWeight_similitude_mul_conj
    (γ : unramSimilitudeTorus P s) (σ : UnramEmb P s) :
    embAuxTorusWeight P s σ.val (similitudeToAuxFullTorus P s γ) *
      embAuxTorusWeight P s ((starRingEnd ℂ).comp σ.val) (similitudeToAuxFullTorus P s γ) =
        teichmullerZMod P.d γ.1.2.2 := by
  have hiter_wt (τ : P.E s →+* ℂ) (n : ℕ) (η : auxFullTorus P s) :
      embAuxTorusWeight P s ((cmFieldWord (P.E s) P.d).g^[n] τ) η =
        embAuxTorusWeight P s τ η ^ P.d ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
      refine embAuxTorusWeight_of_frobCongr P s (fun y ↦ ?_) η
      simpa using (cmFieldWord_g_iter_place_and_congr P s 1 ((cmFieldWord (P.E s) P.d).g^[n] τ)).2 y
  have hteich_pow (n : ℕ) (z : (ZMod P.d)ˣ) : teichmullerZMod P.d z ^ P.d ^ n = teichmullerZMod P.d z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, ih]
      have hpm1 : teichmullerZMod P.d z ^ (P.d - 1) = 1 := by
        let φ := ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (valRingCp P.d))
        simpa only [teichmullerZMod, ZMod.card] using teichmullerLift_pow_card_sub_one φ z
      have hp1 : 1 ≤ P.d := P.d_prime.one_le
      calc teichmullerZMod P.d z ^ P.d
          = teichmullerZMod P.d z ^ ((P.d - 1) + 1) := congrArg (teichmullerZMod P.d z ^ ·) (by omega)
        _ = teichmullerZMod P.d z := by rw [pow_succ, hpm1, one_mul]
  let r := (unramTorusEquiv P s).symm σ
  have hσ_eq : unramTorusEquiv P s r = σ := (unramTorusEquiv P s).apply_symm_apply σ
  rw [← hσ_eq]
  rcases r with ⟨i, x⟩ | ⟨j, x, o⟩
  · -- Inert place `i`: `star ∘ σ₀ = g^[m i] σ₀`, so product = `τI (γ.1.1 i ^ (P.d^(m i) + 1)) ^ P.d^x = τP γ.1.2.2`!
    have hconj := (unram_inert_halfPeriod P s i).2.2
    change embAuxTorusWeight P s ((cmFieldWord (P.E s) P.d).g^[x.1] (unramInertBaseEmb P s i)) _ *
      embAuxTorusWeight P s ((starRingEnd ℂ).comp
        ((cmFieldWord (P.E s) P.d).g^[x.1] (unramInertBaseEmb P s i))) _ = _
    rw [← cmFrob_iterate_conj, hconj, ← Function.iterate_add_apply, hiter_wt, hiter_wt]
    have hbase : embAuxTorusWeight P s (unramInertBaseEmb P s i) (similitudeToAuxFullTorus P s γ) =
        unramTauI P s i (γ.1.1 i) := by
      refine embAuxTorusWeight_eq_of_place_eq P s (unramInertBaseEmb P s i) _ _ ?_
      let wA : AuxPlace P s := ⟨i.1, (mem_finPlacesAbove_iff P.d_prime).2 i.2.1⟩
      have hw_eq : (⟨placeOfEmb (ιₚ.comp (unramInertBaseEmb P s i)),
          (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩ : AuxPlace P s) = wA :=
        Subtype.ext (placeOfEmb_unramInertBaseEmb P s i)
      rw [hw_eq, Function.update_self]
      dsimp only [similitudeToAuxFullTorus, MonoidHom.coe_mk, OneHom.coe_mk, wA]
      rw [dite_eq_right (fun h ↦ absurd h i.2.2.1), dite_eq_left i.2.2.2]
    rw [hbase]
    have hpow_comb : unramTauI P s i (γ.1.1 i) ^ P.d ^ x.1 *
        unramTauI P s i (γ.1.1 i) ^ P.d ^ (x.1 + (unramTorusWord P s).m i) =
        (unramTauI P s i (γ.1.1 i) ^ (P.d ^ (unramTorusWord P s).m i + 1)) ^ P.d ^ x.1 := by
      rw [pow_add, mul_comm (P.d ^ x.1), pow_mul, ← mul_pow, mul_comm (unramTauI P s i (γ.1.1 i)),
        ← pow_succ]
    change unramTauI P s i (γ.1.1 i) ^ P.d ^ x.1 *
        unramTauI P s i (γ.1.1 i) ^ P.d ^ (x.1 + (unramTorusWord P s).m i) = _
    rw [hpow_comb, ← map_pow, γ.2.1 i, unramTauI_comp, hteich_pow]
  · -- Split pair `j`: product of the two conjugate places is `(τS j u * τS j u') ^ P.d^x = τP γ.1.2.2`!
    have hpair_prod :
        embAuxTorusWeight P s (unramSplitBaseEmb P s j) (similitudeToAuxFullTorus P s γ) *
          embAuxTorusWeight P s ((starRingEnd ℂ).comp (unramSplitBaseEmb P s j))
            (similitudeToAuxFullTorus P s γ) = teichmullerZMod P.d γ.1.2.2 := by
      have h1 : embAuxTorusWeight P s (unramSplitBaseEmb P s j) (similitudeToAuxFullTorus P s γ) =
          unramTauS P s j (γ.1.2.1 j).1 := by
        refine embAuxTorusWeight_eq_of_place_eq P s (unramSplitBaseEmb P s j) _ _ ?_
        let wA : AuxPlace P s := ⟨unramSplitPairRep j,
          (mem_finPlacesAbove_iff P.d_prime).2 (unramSplitPairRep_mem j)⟩
        have hw_eq : (⟨placeOfEmb (ιₚ.comp (unramSplitBaseEmb P s j)),
            (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩ : AuxPlace P s) = wA :=
          Subtype.ext (placeOfEmb_unramSplitBaseEmb P s j)
        rw [hw_eq, Function.update_self]
        exact similitudeToAuxFullTorus_splitRep P s γ j
      rw [h1, embAuxTorusWeight_star_split, ← map_mul, γ.2.2 j, unramTauS_comp]
    cases o
    · change embAuxTorusWeight P s ((cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j)) _ *
        embAuxTorusWeight P s ((starRingEnd ℂ).comp
          ((cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j))) _ = _
      rw [← cmFrob_iterate_conj, hiter_wt, hiter_wt, ← mul_pow, hpair_prod, hteich_pow]
    · change embAuxTorusWeight P s ((starRingEnd ℂ).comp
          ((cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j))) _ *
        embAuxTorusWeight P s ((cmFieldWord (P.E s) P.d).c ((cmFieldWord (P.E s) P.d).c
          ((cmFieldWord (P.E s) P.d).g^[x.1] (unramSplitBaseEmb P s j)))) _ = _
      rw [(cmFieldWord (P.E s) P.d).hc, ← cmFrob_iterate_conj, hiter_wt, hiter_wt, mul_comm,
        ← mul_pow, hpair_prod, hteich_pow]

end ERH.AuxPrimeUnramifiedTorus
