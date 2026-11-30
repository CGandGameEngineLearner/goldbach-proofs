import New.Derivatives.Divisibility.CMCartierDieudonne

/-! # The étale part of the unramified CM type & marked orbit height identity -/

noncomputable section
open New NumberField Finset IsDedekindDomain ERH.CMDieudonne
open scoped Classical

namespace ERH.CMCartierParameters

variable (E : Type) [Field E] [CMType E] (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]

/-- Number of complex embeddings of `E` whose Frobenius orbit contains at least one marked
embedding (= height of the connected formal group `Â` at an unramified prime `p`). -/
def markedOrbitHeight : ℕ :=
  Fintype.card {σ : E →+* ℂ // ∃ (j : (cmFieldWord E p).Mark) (n : ℕ), (cmFieldWord E p).g^[n] j.val = σ}

theorem markedOrbitHeight_le : markedOrbitHeight E p ≤ Module.finrank ℚ E :=
  (Fintype.card_subtype_le _).trans_eq (NumberField.Embeddings.card E ℂ)

/-- **Exact marked orbit height = sum of predecessor gaps:**
`markedOrbitHeight E p = ∑ τ : InfinitePlace E, cmPredExp E p τ` (covering every residue degree). -/
theorem markedOrbitHeight_eq_sum_cmPredExp :
    markedOrbitHeight E p = ∑ τ : InfinitePlace E, cmPredExp E p τ := by
  let W := cmFieldWord E p
  let mEq := cmFieldWord_markEquiv E p
  let Orb := {σ : E →+* ℂ // ∃ (j : W.Mark) (n : ℕ), W.g^[n] j.val = σ}
  have hstep (τ : InfinitePlace E) :
      W.g^[cmPredExp E p τ] (W.predMark (mEq.symm τ)).1 = (mEq.symm τ).1 ∧
      ∀ s, 1 ≤ s → s < cmPredExp E p τ → ¬ W.mark (W.g^[s] (W.predMark (mEq.symm τ)).1) :=
    nativeCMWord_pred_step W (mEq.symm τ)
  let fwd : (Σ τ : InfinitePlace E, Fin (cmPredExp E p τ)) → Orb := fun ⟨τ, m⟩ ↦
    ⟨W.g^[m.1 + 1] (W.predMark (mEq.symm τ)).1,
      ⟨W.predMark (mEq.symm τ), m.1 + 1, rfl⟩⟩
  have hfwd_inj : Function.Injective fwd := by
    rintro ⟨τ₁, m₁⟩ ⟨τ₂, m₂⟩ heq
    have hval : W.g^[m₁.1 + 1] (W.predMark (mEq.symm τ₁)).1 =
        W.g^[m₂.1 + 1] (W.predMark (mEq.symm τ₂)).1 := congrArg Subtype.val heq
    set d₁ := cmPredExp E p τ₁ - (m₁.1 + 1)
    set d₂ := cmPredExp E p τ₂ - (m₂.1 + 1)
    have hreach (τ : InfinitePlace E) (m : Fin (cmPredExp E p τ)) :
        W.g^[cmPredExp E p τ - (m.1 + 1)] (W.g^[m.1 + 1] (W.predMark (mEq.symm τ)).1) =
          (mEq.symm τ).1 ∧
        ∀ s < cmPredExp E p τ - (m.1 + 1),
          ¬ W.mark (W.g^[s] (W.g^[m.1 + 1] (W.predMark (mEq.symm τ)).1)) := by
      constructor
      · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (show m.1 + 1 ≤ cmPredExp E p τ by omega)]
        exact (hstep τ).1
      · intro s hs
        rw [← Function.iterate_add_apply]
        exact (hstep τ).2 (s + (m.1 + 1)) (by omega) (by omega)
    have hr₁ := hreach τ₁ m₁
    have hr₂ := hreach τ₂ m₂
    rw [hval] at hr₁
    have hd_eq : cmPredExp E p τ₁ - (m₁.1 + 1) = cmPredExp E p τ₂ - (m₂.1 + 1) := by
      rcases lt_trichotomy d₁ d₂ with hlt | heq' | hgt
      · exfalso; exact hr₂.2 d₁ hlt (hr₁.1.symm ▸ (mEq.symm τ₁).2)
      · exact heq'
      · exfalso; exact hr₁.2 d₂ hgt (hr₂.1.symm ▸ (mEq.symm τ₂).2)
    have hτ : τ₁ = τ₂ := by
      apply mEq.symm.injective; apply Subtype.ext
      rw [← hr₁.1, hd_eq, hr₂.1]
    subst hτ
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    have hm1 : m₁.1 < cmPredExp E p τ₁ := m₁.2
    have hm2 : m₂.1 < cmPredExp E p τ₁ := m₂.2
    change m₁.1 = m₂.1
    omega
  have hfwd_surj : Function.Surjective fwd := by
    rintro ⟨σ, j, n, rfl⟩
    have hord := isOfFinOrder_of_finite W.g
    have hper : ∃ r : ℕ, W.mark (W.g^[r] (W.g^[n] j.1)) := by
      let L := orderOf W.g
      have hL : 0 < L := hord.orderOf_pos
      let r := L - n % L
      refine ⟨r, ?_⟩
      rw [← Function.iterate_add_apply]
      have hdvd : L ∣ r + n := by
        refine ⟨1 + n / L, ?_⟩
        have hlt := Nat.mod_lt n hL
        have hdiv := Nat.div_add_mod n L
        dsimp only [r]; rw [mul_add, mul_one]; omega
      obtain ⟨q, hq⟩ := hdvd
      have hfix : W.g^[r + n] j.1 = j.1 := by
        rw [hq, mul_comm, Function.iterate_mul]
        have h1 : W.g^[L] j.1 = j.1 := by
          change (W.g ^ L) j.1 = j.1; rw [pow_orderOf_eq_one]; rfl
        exact Function.IsPeriodicPt.iterate h1 q
      rw [hfix]; exact j.2
    set r := Nat.find hper
    have hr_mark : W.mark (W.g^[r] (W.g^[n] j.1)) := Nat.find_spec hper
    have hr_min : ∀ s < r, ¬ W.mark (W.g^[s] (W.g^[n] j.1)) := fun s hs ↦ Nat.find_min hper hs
    let τ : InfinitePlace E := mEq ⟨W.g^[r] (W.g^[n] j.1), hr_mark⟩
    have hτ_val : (mEq.symm τ).1 = W.g^[r] (W.g^[n] j.1) := by
      dsimp only [τ]; rw [Equiv.symm_apply_apply]
    have hτ_step := hstep τ
    have hr_lt : r < cmPredExp E p τ := by
      by_contra hge; push Not at hge
      have hback : W.g^[r - cmPredExp E p τ] (W.g^[n] j.1) = (W.predMark (mEq.symm τ)).1 := by
        apply W.g.injective.iterate (cmPredExp E p τ)
        rw [← Function.iterate_add_apply, show cmPredExp E p τ + (r - cmPredExp E p τ) = r by omega,
          ← hτ_val, hτ_step.1]
      have hk_pos : 0 < cmPredExp E p τ := by rw [cmPredExp, NativeCMWord.predExp]; omega
      exact hr_min (r - cmPredExp E p τ) (by omega) (hback.symm ▸ (W.predMark (mEq.symm τ)).2)
    refine ⟨⟨τ, ⟨cmPredExp E p τ - 1 - r, by omega⟩⟩, Subtype.ext ?_⟩
    apply W.g.injective.iterate r
    change W.g^[r] (W.g^[cmPredExp E p τ - 1 - r + 1] (W.predMark (mEq.symm τ)).1) = W.g^[r] (W.g^[n] j.1)
    rw [← Function.iterate_add_apply, show r + (cmPredExp E p τ - 1 - r + 1) = cmPredExp E p τ by omega,
      hτ_step.1, hτ_val]
  rw [markedOrbitHeight, ← Fintype.card_congr (Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩),
    Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- The prime factors above `p` omitted by the entire marked CM type. -/
def unmarkedPlaces : Finset (FinPlace E) :=
  (finPlacesAbove E p).filter fun w ↦ ∀ j : (cmFieldWord E p).Mark, placeOfEmb (ιₚ.comp j.val) ≠ w

/-- This ideal kills a subgroup of the marked period torus which specializes
injectively, since it contains a scalar invertible on every marked tangent. -/
def unmarkedIdeal : Ideal (𝓞 E) := ∏ w ∈ unmarkedPlaces E p, w.asIdeal

theorem unmarkedIdeal_data
    (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    let J := unmarkedIdeal E p
    J.absNorm = p ^ (Module.finrank ℚ E - markedOrbitHeight E p) ∧ (p : 𝓞 E) ∈ J ∧
    ∃ a ∈ J, ∀ j : (cmFieldWord E p).Mark, a - 1 ∈ (placeOfEmb (ιₚ.comp j.val)).asIdeal := by
  let W := cmFieldWord E p
  let v (σ : E →+* ℂ) := placeOfEmb (ιₚ.comp σ)
  let Q := unmarkedPlaces E p
  have above (σ) : v σ ∈ finPlacesAbove E p :=
    (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_placeOfEmb _)
  have orbit (σ : E →+* ℂ) : v σ ∈ Q ↔ ¬ ∃ (j : W.Mark) (n : ℕ), W.g^[n] j.val = σ := by
    change v σ ∈ (finPlacesAbove E p).filter _ ↔ _
    rw [mem_filter, and_iff_right (above σ)]
    constructor
    · rintro h ⟨j, n, hn⟩
      have hfib := (cmFieldWord_g_orbit_eq_placeFibre (E := E) (p := p) hu j.val).2
      have hpl : v σ = v j.val := by
        rw [← hn]
        have hmem : W.g^[n] j.val ∈ (Finset.range ((placeOfEmb (ιₚ.comp j.val)).asIdeal.inertiaDeg ℤ)).image
            (fun k ↦ W.g^[k] j.val) := by
          have hcard := (cmFieldWord_g_orbit_eq_placeFibre (E := E) (p := p) hu j.val).1
          have hpos : 0 < (placeOfEmb (ιₚ.comp j.val)).asIdeal.inertiaDeg ℤ := by
            have hq_gt : 1 < (placeOfEmb (ιₚ.comp j.val)).q := (placeOfEmb (ιₚ.comp j.val)).one_lt_q
            have hq_eq := (placeOfEmb (ιₚ.comp j.val)).q_eq_pow_inertiaDeg (natCast_mem_placeOfEmb _)
            by_contra h0; have : (placeOfEmb (ιₚ.comp j.val)).asIdeal.inertiaDeg ℤ = 0 := by omega
            rw [this, pow_zero] at hq_eq; omega
          refine Finset.mem_image.2 ⟨n % (placeOfEmb (ιₚ.comp j.val)).asIdeal.inertiaDeg ℤ,
            Finset.mem_range.2 (Nat.mod_lt n hpos), ?_⟩
          rw [← hcard]; exact Function.iterate_mod_minimalPeriod_eq
        rw [hfib] at hmem
        exact (Finset.mem_filter.1 hmem).2
      exact h j hpl.symm
    · intro h j hj
      have hfib := (cmFieldWord_g_orbit_eq_placeFibre (E := E) (p := p) hu j.val).2
      have hmem : σ ∈ (Finset.range ((placeOfEmb (ιₚ.comp j.val)).asIdeal.inertiaDeg ℤ)).image
          (fun k ↦ W.g^[k] j.val) := by
        rw [hfib]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.symm⟩
      obtain ⟨n, -, hn⟩ := Finset.mem_image.1 hmem
      exact h ⟨j, n, hn⟩
  have degree (w : FinPlace E) (hw : w ∈ Q) :
      w.asIdeal.absNorm = p ^ #(univ.filter fun σ ↦ v σ = w) := by
    have hpw := (mem_finPlacesAbove_iff hp.out).1 (mem_filter.mp hw).1
    have hfib_card : #(univ.filter fun σ : E →+* ℂ ↦ v σ = w) = w.asIdeal.inertiaDeg ℤ := by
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
      have hpl_eq (σ : E →+* ℂ) : placeOfEmb (toP σ).toRingHom = v σ := by
        ext y; rw [mem_placeOfEmb, mem_placeOfEmb]
        change ‖toP σ (y : E)‖ < 1 ↔ ‖ιₚ (σ (y : E))‖ < 1
        rw [← norm_algebraMap' ℂ_[p] (toP σ (y : E))]; simp [toP, algebraMap_padicEmbOfPlace]; rfl
      let eqP : (E →+* ℂ) ≃ (E →ₐ[ℚ] PadicAlgCl p) := Equiv.ofBijective toP htoP_bij
      have hcard_eq : #(univ.filter fun σ : E →+* ℂ ↦ v σ = w) = w.localDeg := by
        rw [← card_filter_placeOfEmb_eq_localDeg E ((mem_finPlacesAbove_iff hp.out).2 hpw)]
        refine Finset.card_bij (fun σ _ ↦ eqP σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ eqP.injective h)
          (fun τ hτ ↦ ⟨eqP.symm τ, ?_, eqP.apply_symm_apply τ⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          change placeOfEmb (toP σ).toRingHom = w; rw [hpl_eq, hσ]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          rw [← hpl_eq]; change placeOfEmb (eqP (eqP.symm τ)).toRingHom = w
          rw [eqP.apply_symm_apply, hτ]
      rw [hcard_eq, FinPlace.localDeg, hu w hpw, one_mul]
    rw [hfib_card]
    exact w.q_eq_pow_inertiaDeg hpw
  have cop (w w' : FinPlace E) (ne : w ≠ w') : IsCoprime w.asIdeal w'.asIdeal :=
    Ideal.isCoprime_iff_sup_eq.mpr (w.isMaximal.coprime_of_ne w'.isMaximal (fun h ↦ ne (HeightOneSpectrum.ext h)))
  have mem (a : 𝓞 E) : a ∈ unmarkedIdeal E p ↔ ∀ w ∈ Q, a ∈ w.asIdeal := by
    rw [unmarkedIdeal, Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ hij ↦ cop i j hij)]
    simp only [Submodule.mem_iInf, Q]
  refine ⟨?_, (mem _).2 (fun w hw ↦ (mem_finPlacesAbove_iff hp.out).1 (mem_filter.mp hw).1), ?_⟩
  · change Ideal.absNorm (∏ w ∈ Q, w.asIdeal) = _
    rw [map_prod, prod_congr rfl degree, prod_pow_eq_pow_sum, sum_card_fiberwise_eq_card_filter univ Q v]
    congr 1
    rw [← Fintype.card_subtype, show Module.finrank ℚ E = Fintype.card (E →+* ℂ) from
      (Embeddings.card E ℂ).symm, markedOrbitHeight, ← Fintype.card_subtype_compl]
    exact Fintype.card_congr (Equiv.subtypeEquivRight orbit)
  · let values (w : finPlacesAbove E p) : 𝓞 E := if w.val ∈ Q then 0 else 1
    obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal
      (fun (w w' : finPlacesAbove E p) (h : w ≠ w') ↦ cop w w' (Subtype.val_injective.ne h)) values
    refine ⟨a, (mem _).2 (fun w hw ↦ ?_), fun j ↦ ?_⟩
    · simpa [values, hw] using ha ⟨w, (mem_filter.mp hw).1⟩
    · have h : v j.val ∉ Q := fun hm ↦ (orbit j.val).mp hm ⟨j, 0, rfl⟩
      change a - 1 ∈ (v j.val).asIdeal
      simpa [values, h] using ha ⟨v j.val, above _⟩

end ERH.CMCartierParameters
