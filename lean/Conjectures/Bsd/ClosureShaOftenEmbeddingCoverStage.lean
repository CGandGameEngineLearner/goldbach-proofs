import Mathlib
import Conjectures.Bsd.ClosureOaiPort01
import Conjectures.Bsd.ClosureShaSeed01.GaloisAmbient
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_EC_Extend

set_option maxHeartbeats 1150000 in
theorem Conjectures.Bsd.ClosureShaOftenEmbeddingCoverStage : (∀ (K : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K] (p : Nat.Primes) [Fact p.val.Prime]
  (f : OAI.NumberTheory.ShaFiniteness.Pad p → Prop) (r : ℝ),
  ((∃ s : Finset (OAI.NumberTheory.RankCircuits.FinEmb K p), r * (Module.finrank ℚ K : ℝ) ≤ (s.card : ℝ) ∧
      ∀ e : OAI.NumberTheory.ShaFiniteness.Pad p, OAI.NumberTheory.ShaFiniteness.padRes K e ∈ s → f e) ↔
    r * (Module.finrank ℚ K : ℝ) ≤ (Nat.card {v : OAI.NumberTheory.RankCircuits.FinEmb K p //
      ∀ e : OAI.NumberTheory.ShaFiniteness.Pad p, OAI.NumberTheory.ShaFiniteness.padRes K e = v → f e} : ℝ)) ∧
  (∀ (f' : OAI.NumberTheory.ShaFiniteness.Pad p → Prop) (r' : ℝ),
    (∃ s : Finset (OAI.NumberTheory.RankCircuits.FinEmb K p), r * (Module.finrank ℚ K : ℝ) ≤ (s.card : ℝ) ∧
      ∀ e : OAI.NumberTheory.ShaFiniteness.Pad p, OAI.NumberTheory.ShaFiniteness.padRes K e ∈ s → f e) → r' ≤ r → (∀ e, f e → f' e) →
    (∃ s : Finset (OAI.NumberTheory.RankCircuits.FinEmb K p), r' * (Module.finrank ℚ K : ℝ) ≤ (s.card : ℝ) ∧
      ∀ e : OAI.NumberTheory.ShaFiniteness.Pad p, OAI.NumberTheory.ShaFiniteness.padRes K e ∈ s → f' e)) ∧
  (∀ (L : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField L], K ≤ L →
    (∃ s : Finset (OAI.NumberTheory.RankCircuits.FinEmb K p), r * (Module.finrank ℚ K : ℝ) ≤ (s.card : ℝ) ∧
      ∀ e : OAI.NumberTheory.ShaFiniteness.Pad p, OAI.NumberTheory.ShaFiniteness.padRes K e ∈ s → f e) → (∃ s : Finset (OAI.NumberTheory.RankCircuits.FinEmb L p), r * (Module.finrank ℚ L : ℝ) ≤ (s.card : ℝ) ∧
      ∀ e : OAI.NumberTheory.ShaFiniteness.Pad p, OAI.NumberTheory.ShaFiniteness.padRes L e ∈ s → f e)) ∧
  (∀ (ι : Type*) [Fintype ι] [Nonempty ι]
    (g : ι → OAI.NumberTheory.ShaFiniteness.AutC),
    (∀ (e : OAI.NumberTheory.ShaFiniteness.Pad p) (h : OAI.NumberTheory.ShaFiniteness.AutC),
      OAI.NumberTheory.ShaFiniteness.Fixes h K → f e → f (h.trans e)) →
    (∀ e : OAI.NumberTheory.ShaFiniteness.Pad p, ∃ s : Finset ι,
      r * (Fintype.card ι : ℝ) ≤ (s.card : ℝ) ∧
      ∀ i ∈ s, f ((g i).trans e)) →
    (∃ s : Finset (OAI.NumberTheory.RankCircuits.FinEmb K p), r * (Module.finrank ℚ K : ℝ) ≤ (s.card : ℝ) ∧
      ∀ e : OAI.NumberTheory.ShaFiniteness.Pad p, OAI.NumberTheory.ShaFiniteness.padRes K e ∈ s → f e))) := by
  classical
  open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness in
    intro K _ p _ f r
    let E := FinEmb K p
    let good : E → Prop := fun v => ∀ e : Pad p, padRes K e = v → f e
    let S : Finset E := Finset.univ.filter good
    have sizeK : Fintype.card E = Module.finrank ℚ K :=
      NumberField.Embeddings.card K (Cp p)
    have ek : (0 : ℝ) < Fintype.card E := by
      rw [sizeK]
      exact_mod_cast Module.finrank_pos
    let post (a : Cp p ≃+* Cp p) (b : E) : E := a.toRingHom.comp b
    have postinj (a : Cp p ≃+* Cp p) : Function.Injective (post a) := by
      intro x y he
      apply RingHom.ext
      intro t
      exact a.injective (DFunLike.congr_fun he t)
    let : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.mpr inferInstance
    have move (x y : E) : ∃ a : Cp p ≃+* Cp p, post a x = y := by
      obtain ⟨u, hu⟩ := EC.extend_pair_Cp K.val.toRingHom x
      obtain ⟨w, hw⟩ := EC.extend_pair_Cp K.val.toRingHom y
      refine ⟨u.symm.trans w, ?_⟩
      apply RingHom.ext
      intro t
      change w (u.symm (x t)) = y t
      rw [← hu, RingEquiv.symm_apply_apply, hw]
    have count (A : Type) [Fintype A] [Nonempty A] (b : A → E)
        (action : ∀ a : Cp p ≃+* Cp p, ∃ j : A → A,
          Function.Injective j ∧ ∀ i, b (j i) = post a (b i)) (s : Finset E) :
        (Fintype.card E : ℝ) * (∑ i : A, if b i ∈ s then (1 : ℝ) else 0) =
          (Fintype.card A : ℝ) * s.card := by
      have le (x y : E) : Fintype.card {i // b i = x} ≤ Fintype.card {i // b i = y} := by
        obtain ⟨a, ha⟩ := move x y
        obtain ⟨j, hj, h⟩ := action a
        apply Fintype.card_le_of_injective
          (fun i : {i // b i = x} => (⟨j i, by rw [h, i.property, ha]⟩ : {i // b i = y}))
        exact fun _ _ eq => Subtype.ext (hj (congrArg Subtype.val eq))
      let y := b (Classical.arbitrary A)
      let m : ℝ := Fintype.card {i // b i = y}
      have eq (x : E) : (Fintype.card {i // b i = x} : ℝ) = m :=
        congrArg Nat.cast (le_antisymm (le x y) (le y x))
      have split (u : E → ℝ) : ∑ i : A, u (b i) = m * ∑ x, u x := by
        rw [← Fintype.sum_fiberwise b (fun i => u (b i)), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        calc
          _ = ∑ _i : {i // b i = x}, u x := by
            apply Finset.sum_congr rfl
            intro i _
            exact congrArg u i.property
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, eq]
      have ca := split (fun _ => 1)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at ca
      rw [split (fun x => if x ∈ s then (1 : ℝ) else 0), ca]
      simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    have covers (e : Pad p) (he : padRes K e ∈ S) : f e :=
      (Finset.mem_filter.mp he).2 e rfl
    have cardS : Nat.card {v : E // good v} = S.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change _ ↔ _ ≤ (Nat.card {v : E // good v} : ℝ)
      rw [cardS]
      constructor
      · rintro ⟨s,hs,h⟩
        have inc : s ⊆ S := by
          intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact fun e he => h e (he.symm ▸ hx)
        exact hs.trans (by exact_mod_cast Finset.card_le_card inc)
      · exact fun h => ⟨S,h,covers⟩
    · rintro f' r' ⟨s,hs,h⟩ hle hf
      exact ⟨s, (mul_le_mul_of_nonneg_right hle (by positivity)).trans hs,
        fun e he => hf e (h e he)⟩
    · rintro L _ hKL ⟨s,hs,h⟩
      let b (w : FinEmb L p) : E := w.comp (IntermediateField.inclusion hKL).toRingHom
      have act (a : Cp p ≃+* Cp p) : ∃ j : FinEmb L p → FinEmb L p,
          Function.Injective j ∧ ∀ i, b (j i) = post a (b i) := by
        refine ⟨fun w => a.toRingHom.comp w, ?_, fun _ => rfl⟩
        intro w v h'
        apply RingHom.ext
        intro z
        exact a.injective (DFunLike.congr_fun h' z)
      have hn := count (FinEmb L p) b act s
      rw [sizeK, NumberField.Embeddings.card L (Cp p), ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one] at hn
      refine ⟨Finset.univ.filter fun w => b w ∈ s, ?_, fun e he => h e (Finset.mem_filter.mp he).2⟩
      rw [sizeK] at ek
      apply le_of_mul_le_mul_left _ ek
      rw [hn]
      nlinarith only [mul_le_mul_of_nonneg_left hs
        (show (0 : ℝ) ≤ Module.finrank ℚ L by positivity)]
    · intro ι _ _ g stable many
      have whole (e : Pad p) (he : f e) : padRes K e ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro e' same
        have fix : Fixes (e'.trans e.symm) K := by
          intro z hz
          have h : e' z = e z := DFunLike.congr_fun same (⟨z,hz⟩ : K)
          change e.symm (e' z) = z
          rw [h, RingEquiv.symm_apply_apply]
        have ee : (e'.trans e.symm).trans e = e' := by
          ext z
          exact e.apply_symm_apply _
        exact ee ▸ stable e _ fix he
      let A := Set.range post
      let : Fintype A := Fintype.ofFinite _
      let : Nonempty A := ⟨⟨post (RingEquiv.refl _), RingEquiv.refl _, rfl⟩⟩
      obtain ⟨e₀⟩ := (inferInstance : Nonempty (Pad p))
      let b (i : ι) (w : A) : E := w.val (padRes K ((g i).trans e₀))
      have act (i : ι) (a : Cp p ≃+* Cp p) : ∃ j : A → A,
          Function.Injective j ∧ ∀ w, b i (j w) = post a (b i w) := by
        have mem (w : A) : post a ∘ w.val ∈ A := by
          obtain ⟨c,hc⟩ := w.property
          exact ⟨c.trans a, by rw [← hc]; rfl⟩
        refine ⟨fun w => ⟨_,mem w⟩, ?_, fun _ => rfl⟩
        intro w z he
        apply Subtype.ext
        funext x
        exact postinj a (congrFun (congrArg Subtype.val he) x)
      have row (w : A) :
          r * (Fintype.card ι : ℝ) ≤ ∑ i, if b i w ∈ S then (1 : ℝ) else 0 := by
        obtain ⟨a, ha⟩ := w.property
        obtain ⟨s, hs, hh⟩ := many (e₀.trans a)
        have incl : s ⊆ Finset.univ.filter (fun i => b i w ∈ S) := by
          intro i hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change w.val _ ∈ S
          rw [← ha]
          exact whole _ (hh i hi)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact hs.trans (by exact_mod_cast Finset.card_le_card incl)
      refine ⟨S, ?_, covers⟩
      rw [← sizeK]
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun w _ => row w)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at hh
      have hmul := mul_le_mul_of_nonneg_left hh ek.le
      rw [Finset.mul_sum] at hmul
      have cc (i : ι) := count A (b i) (act i) S
      simp_rw [cc] at hmul
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmul
      have positive : 0 < (Fintype.card A : ℝ) * (Fintype.card ι : ℝ) := by positivity
      apply le_of_mul_le_mul_left _ positive
      nlinarith only [hmul]
