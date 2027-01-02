import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.SectorSpectral

/-
Exact expansion of `freeDens` in the `Phi` basis and Bessel inequality helpers for `(Bo3)`.
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Matrix Classical

namespace FerroDQSTL

/-! ### Exact expansion of `freeDens` in the `Phi` basis -/

private lemma prod_attach_insert_eq {ι K β : Type*} [DecidableEq ι] [CommMonoid β]
    {a : ι} {s : Finset ι} (ha : a ∉ s) (m : ↥(insert a s : Finset ι) → K) (f : ι → K → β) :
    (∏ r ∈ (insert a s).attach, f r.1 (m r)) =
      f a (m ⟨a, Finset.mem_insert_self a s⟩) *
      ∏ r ∈ s.attach, f r.1 (m ⟨r.1, Finset.mem_insert_of_mem r.2⟩) := by
  rw [← Finset.mul_prod_erase (insert a s).attach _
    (Finset.mem_attach _ ⟨a, Finset.mem_insert_self a s⟩)]
  congr 1
  exact Finset.prod_bij
    (s := (insert a s).attach.erase ⟨a, Finset.mem_insert_self a s⟩) (t := s.attach)
    (fun r hr => ⟨r.1, (Finset.mem_insert.mp r.2).resolve_left fun h =>
      (Finset.mem_erase.mp hr).1 (Subtype.ext h)⟩)
    (fun _ _ => Finset.mem_attach _ _)
    (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
    (fun r _ => ⟨⟨r.1, Finset.mem_insert_of_mem r.2⟩,
      Finset.mem_erase.mpr ⟨fun h => ha (by
        have hval : r.1 = a := congrArg Subtype.val h
        exact hval ▸ r.2), Finset.mem_attach _ _⟩, rfl⟩)
    (fun r _ => by cases r; rfl)

private lemma summable_prod_nonneg {K : Type*} {g : K → ℝ} (hg_nn : ∀ k, 0 ≤ g k)
    (hg_sum : Summable g) {p : ℕ} (t' : Finset (Fin p)) :
    Summable (fun m : ↥t' → K => ∏ r ∈ t'.attach, g (m r)) := by
  induction t' using Finset.induction with
  | empty => exact (hasSum_fintype _).summable
  | insert c u hc ihu =>
    let ec : (↥(insert c u : Finset (Fin p)) → K) ≃ K × (↥u → K) :=
      { toFun := fun m => (m ⟨c, Finset.mem_insert_self c u⟩,
          fun r => m ⟨r.1, Finset.mem_insert_of_mem r.2⟩)
        invFun := fun q r => if hr : r.1 = c then q.1
          else q.2 ⟨r.1, (Finset.mem_insert.mp r.2).resolve_left hr⟩
        left_inv := fun m => funext fun ⟨r, hr⟩ => by
          by_cases h : r = c
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨k, m⟩ => Prod.ext (by simp) (funext fun ⟨r, hr⟩ => by
          have hne : r ≠ c := fun h => hc (h ▸ hr); simp [hne]) }
    have hmul : Summable (fun q : K × (↥u → K) => g q.1 * ∏ r ∈ u.attach, g (q.2 r)) := by
      rw [summable_prod_of_nonneg fun q =>
        mul_nonneg (hg_nn _) (Finset.prod_nonneg fun _ _ => hg_nn _)]
      exact ⟨fun k => ihu.mul_left (g k),
        (hg_sum.mul_right (∑' m : ↥u → K, ∏ r ∈ u.attach, g (m r))).congr fun k => tsum_mul_left.symm⟩
    have hcomp : Summable (fun m : ↥(insert c u : Finset (Fin p)) → K =>
        g (ec m).1 * ∏ r ∈ u.attach, g ((ec m).2 r)) :=
      hmul.comp_injective ec.injective
    exact hcomp.congr fun m => (prod_attach_insert_eq hc m (fun _ k => g k)).symm

private lemma prod_tsum_eq_tsum_prod {K : Type*} {p : ℕ} {g : K → ℝ}
    (hg_nn : ∀ k, 0 ≤ g k) (hg_sum : Summable g)
    (h : Fin p → K → ℂ) (hh_norm : ∀ r k, ‖h r k‖ = g k) (s : Finset (Fin p)) :
    (∏ r ∈ s, ∑' k : K, h r k) = ∑' m : ↥s → K, ∏ r ∈ s.attach, h r.1 (m r) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.attach_empty]
    have huniq : ∀ f : ↥(∅ : Finset (Fin p)) → K, f = fun i => nomatch i.2 := fun f =>
      funext fun i => nomatch i.2
    rw [tsum_eq_single (fun i => nomatch i.2) (fun f hf => absurd (huniq f) hf)]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    let ea : (↥(insert a s : Finset (Fin p)) → K) ≃ K × (↥s → K) :=
      { toFun := fun m => (m ⟨a, Finset.mem_insert_self a s⟩,
          fun r => m ⟨r.1, Finset.mem_insert_of_mem r.2⟩)
        invFun := fun q r => if hr : r.1 = a then q.1
          else q.2 ⟨r.1, (Finset.mem_insert.mp r.2).resolve_left hr⟩
        left_inv := fun m => funext fun ⟨r, hr⟩ => by
          by_cases h' : r = a
          · subst h'; simp
          · simp [h']
        right_inv := fun ⟨k, m⟩ => Prod.ext (by simp) (funext fun ⟨r, hr⟩ => by
          have hne : r ≠ a := fun h' => ha (h' ▸ hr); simp [hne]) }
    have hs1 : Summable (fun k : K => ‖h a k‖) := hg_sum.congr fun k => (hh_norm a k).symm
    have hs2 : Summable (fun m : ↥s → K => ‖∏ r ∈ s.attach, h r.1 (m r)‖) :=
      (summable_prod_nonneg hg_nn hg_sum s).congr fun m => by
        rw [norm_prod]; exact Finset.prod_congr rfl fun r _ => (hh_norm r.1 (m r)).symm
    rw [tsum_mul_tsum_of_summable_norm hs1 hs2, ← ea.tsum_eq]
    exact tsum_congr fun m => (prod_attach_insert_eq ha m h).symm

private lemma card_perm_occTuple_eq {p : ℕ} (a : {a : O // number a = p})
    (m : Fin p → K) (hm : (∑ r : Fin p, Finsupp.single (m r) (1 : ℕ)) = a.1) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin p) =>
      (fun r => occTuple a.1 ((τ r).cast a.2.symm)) = m).card = occFact a.1 := by
  have hcnt_m : ∀ k : K, (Finset.univ.filter fun r : Fin p => m r = k).card = a.1 k := fun k => by
    have h1 := congrArg (fun u : O => u k) hm
    have hsum_app : ∀ s : Finset (Fin p),
        (∑ i ∈ s, Finsupp.single (m i) (1 : ℕ)) k = ∑ i ∈ s, (Finsupp.single (m i) (1 : ℕ)) k :=
      fun s => by
        induction s using Finset.induction with
        | empty => simp
        | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]
    rw [hsum_app Finset.univ] at h1
    simpa [Finsupp.single_apply, Finset.sum_ite, Finset.sum_const] using h1
  have hex0 : ∃ τ0 : Equiv.Perm (Fin p), (fun r => occTuple a.1 ((τ0 r).cast a.2.symm)) = m := by
    have hcard_eq : ∀ k : K,
        Fintype.card {r : Fin p // m r = k} =
        Fintype.card {r : Fin p // occTuple a.1 (r.cast a.2.symm) = k} := fun k => by
      rw [Fintype.card_subtype, Fintype.card_subtype, hcnt_m k, ← occTuple_count a.1 k]
      exact Finset.card_bij (fun r _ => r.cast a.2)
        (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; simpa using this))
        (fun r hr => ⟨r.cast a.2.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hr).2⟩, by simp⟩)
    let ek : ∀ k : K, {r : Fin p // m r = k} ≃
        {r : Fin p // occTuple a.1 (r.cast a.2.symm) = k} :=
      fun k => Fintype.equivOfCardEq (hcard_eq k)
    let f0 : Fin p → Fin p := fun r => (ek (m r) ⟨r, rfl⟩).1
    have hf0_eq : ∀ r : Fin p, occTuple a.1 ((f0 r).cast a.2.symm) = m r :=
      fun r => (ek (m r) ⟨r, rfl⟩).2
    have hf0_inj : Function.Injective f0 := fun r1 r2 heq => by
      have hk : m r1 = m r2 := by rw [← hf0_eq r1, heq, hf0_eq r2]
      have hgen : ∀ (k2 : K) (hk2 : m r1 = k2) (h2 : m r2 = k2),
          (ek (m r1) ⟨r1, rfl⟩).1 = (ek k2 ⟨r2, h2⟩).1 →
          ek (m r1) ⟨r1, rfl⟩ = ek (m r1) ⟨r2, hk2.symm ▸ h2⟩ := by
        rintro _ rfl _ hh; exact Subtype.ext hh
      exact congrArg Subtype.val ((ek (m r1)).injective (hgen (m r2) hk rfl heq))
    exact ⟨Equiv.ofBijective f0 ((Fintype.bijective_iff_injective_and_card f0).mpr ⟨hf0_inj, rfl⟩),
      funext fun r => hf0_eq r⟩
  obtain ⟨τ0, hτ0⟩ := hex0
  have hc := card_perm_comp_occTuple a.1 a.1 rfl
  rw [ite_eq_left rfl] at hc
  let e1 : Equiv.Perm (Fin p) ≃ Equiv.Perm (Fin (number a.1)) := Equiv.permCongr (finCongr a.2.symm)
  have hbij : (Finset.univ.filter fun τ : Equiv.Perm (Fin p) =>
        (fun r => occTuple a.1 ((τ r).cast a.2.symm)) = m).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (number a.1)) =>
        ∀ r, occTuple a.1 (σ r) = occTuple a.1 r).card :=
    Finset.card_bij (fun τ _ => e1 (τ * τ0⁻¹))
      (fun τ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
        have h1 := congrFun (Finset.mem_filter.mp hτ).2 (τ0.symm (r.cast a.2))
        have h2 := congrFun hτ0 (τ0.symm (r.cast a.2))
        dsimp [e1, Equiv.permCongr_apply] at *; simp at h1 h2 ⊢; rw [h1, ← h2]⟩)
      (fun _ _ _ _ heq => mul_right_cancel (e1.injective heq))
      (fun σ hσ => ⟨e1.symm σ * τ0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun r => by
        have h1 := (Finset.mem_filter.mp hσ).2 ((τ0 r).cast a.2.symm)
        have h2 := congrFun hτ0 r
        have h3 : ((e1.symm σ * τ0) r).cast a.2.symm = σ ((τ0 r).cast a.2.symm) := by
          dsimp [e1, Equiv.permCongr_apply]; simp
        rw [h3, h1, h2]⟩, by simp⟩)
  rw [hbij]
  have hpair : (Finset.univ.filter fun q : Equiv.Perm (Fin (number a.1)) × Equiv.Perm (Fin (number a.1)) =>
        ∀ r, occTuple a.1 (q.1 r) = occTuple a.1 (q.2 r)).card =
      (number a.1).factorial * (Finset.univ.filter fun σ : Equiv.Perm (Fin (number a.1)) =>
        ∀ r, occTuple a.1 (σ r) = occTuple a.1 r).card := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.univ.filter fun q : Equiv.Perm (Fin (number a.1)) × Equiv.Perm (Fin (number a.1)) =>
        ∀ r, occTuple a.1 (q.1 r) = occTuple a.1 (q.2 r))
      (t := (Finset.univ : Finset (Equiv.Perm (Fin (number a.1))))) (g := Prod.snd)
    have htriv : (Finset.univ.filter fun q : Equiv.Perm (Fin (number a.1)) × Equiv.Perm (Fin (number a.1)) =>
        ∀ r, occTuple a.1 (q.1 r) = occTuple a.1 (q.2 r)).filter (fun q => q.2 ∈ Finset.univ) =
        Finset.univ.filter fun q => ∀ r, occTuple a.1 (q.1 r) = occTuple a.1 (q.2 r) := by
      simp
    rw [htriv] at hfib
    rw [← hfib]
    have hconst : ∀ η : Equiv.Perm (Fin (number a.1)),
        ((Finset.univ.filter fun q : Equiv.Perm (Fin (number a.1)) × Equiv.Perm (Fin (number a.1)) =>
          ∀ r, occTuple a.1 (q.1 r) = occTuple a.1 (q.2 r)).filter fun q => q.2 = η).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (number a.1)) =>
          ∀ r, occTuple a.1 (σ r) = occTuple a.1 r).card := fun η =>
      Finset.card_bij (fun q _ => q.1 * η⁻¹)
        (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 (η⁻¹ r)
          have h2 := (Finset.mem_filter.mp hq).2
          rw [h2] at h1; simpa using h1⟩)
        (fun q1 hq1 q2 hq2 heq => Prod.ext (mul_right_cancel heq)
          ((Finset.mem_filter.mp hq1).2.trans (Finset.mem_filter.mp hq2).2.symm))
        (fun σ hσ => ⟨(σ * η, η), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun r => by simpa using (Finset.mem_filter.mp hσ).2 (η r)⟩, rfl⟩, by simp⟩)
    rw [Finset.sum_congr rfl fun η _ => hconst η, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (by rw [← hpair]; exact hc)

private lemma Phi_mul_star_Phi_eq {p : ℕ} (a : {a : O // number a = p}) (x y : Cp p) :
    Phi a.1 a.2 x * star (Phi a.1 a.2 y) =
      (((p.factorial : ℝ) * (occFact a.1 : ℝ) : ℝ) : ℂ)⁻¹ *
        ((occFact a.1 : ℂ) * ∑ m ∈ (Finset.univ.image fun τ : Equiv.Perm (Fin p) =>
            (fun r => occTuple a.1 ((τ r).cast a.2.symm))),
          ∑ σ : Equiv.Perm (Fin p),
            ∏ r : Fin p, (eMode (m r) (x r) * star (eMode (m r) (y (σ r))))) := by
  unfold Phi
  have hsq : (Real.sqrt ((p.factorial : ℝ) * (occFact a.1 : ℝ)) : ℂ) *
      (Real.sqrt ((p.factorial : ℝ) * (occFact a.1 : ℝ)) : ℂ) =
      (((p.factorial : ℝ) * (occFact a.1 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by have := occFact_pos a.1; positivity)]
  rw [star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_sum,
    show (Real.sqrt ((p.factorial : ℝ) * (occFact a.1 : ℝ)) : ℂ)⁻¹ *
        (∑ τ : Equiv.Perm (Fin p), ∏ r : Fin p, eMode (occTuple a.1 ((τ r).cast a.2.symm)) (x r)) *
        ((∑ η : Equiv.Perm (Fin p), star (∏ r : Fin p, eMode (occTuple a.1 ((η r).cast a.2.symm)) (y r))) *
          (Real.sqrt ((p.factorial : ℝ) * (occFact a.1 : ℝ)) : ℂ)⁻¹) =
      (((p.factorial : ℝ) * (occFact a.1 : ℝ) : ℝ) : ℂ)⁻¹ *
      ((∑ τ : Equiv.Perm (Fin p), ∏ r : Fin p, eMode (occTuple a.1 ((τ r).cast a.2.symm)) (x r)) *
        (∑ η : Equiv.Perm (Fin p), star (∏ r : Fin p, eMode (occTuple a.1 ((η r).cast a.2.symm)) (y r)))) by
      rw [← hsq, mul_inv]; ring]
  congr 1; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hrew_τ : ∀ τ : Equiv.Perm (Fin p),
      ∑ η : Equiv.Perm (Fin p),
        (∏ r, eMode (occTuple a.1 ((τ r).cast a.2.symm)) (x r)) *
          star (∏ r, eMode (occTuple a.1 ((η r).cast a.2.symm)) (y r)) =
      ∑ σ : Equiv.Perm (Fin p),
        ∏ r, (eMode (occTuple a.1 ((τ r).cast a.2.symm)) (x r) *
          star (eMode (occTuple a.1 ((τ r).cast a.2.symm)) (y (σ r)))) := fun τ => by
    refine Fintype.sum_equiv ((Equiv.mulLeft τ⁻¹).trans (Equiv.inv (Equiv.Perm (Fin p)))) _ _ fun η => ?_
    have hσ : ((Equiv.mulLeft τ⁻¹).trans (Equiv.inv (Equiv.Perm (Fin p)))) η = η⁻¹ * τ := by
      show (τ⁻¹ * η)⁻¹ = η⁻¹ * τ; rw [mul_inv_rev, inv_inv]
    rw [hσ, star_prod]
    have hreind : ∏ r : Fin p, star (eMode (occTuple a.1 ((η r).cast a.2.symm)) (y r)) =
        ∏ r : Fin p, star (eMode (occTuple a.1 ((τ r).cast a.2.symm)) (y ((η⁻¹ * τ) r))) := by
      symm
      refine Fintype.prod_equiv (η⁻¹ * τ) _ _ fun r => ?_
      have h2 : (τ r).cast a.2.symm = (η ((η⁻¹ * τ) r)).cast a.2.symm := by
        congr 1; simp [Equiv.Perm.mul_apply]
      rw [h2]
    rw [hreind, ← Finset.prod_mul_distrib]
  simp_rw [hrew_τ]
  have hhist_occ : ∀ τ : Equiv.Perm (Fin p),
      (∑ r : Fin p, Finsupp.single (occTuple a.1 ((τ r).cast a.2.symm)) (1 : ℕ)) = a.1 := fun τ => by
    ext k
    have hsum_app : ∀ s : Finset (Fin p),
        (∑ i ∈ s, Finsupp.single (occTuple a.1 ((τ i).cast a.2.symm)) (1 : ℕ)) k =
        ∑ i ∈ s, (Finsupp.single (occTuple a.1 ((τ i).cast a.2.symm)) (1 : ℕ)) k := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]
    rw [hsum_app Finset.univ]
    have hcnt : ∑ i : Fin p, (Finsupp.single (occTuple a.1 ((τ i).cast a.2.symm)) (1 : ℕ)) k =
        (Finset.univ.filter fun i : Fin (number a.1) => occTuple a.1 i = k).card := by
      simp_rw [Finsupp.single_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_bij (fun i _ => (τ i).cast a.2.symm)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ heq => τ.injective (Fin.ext (by have := congrArg Fin.val heq; simpa using this)))
        (fun j hj => ⟨τ.symm (j.cast a.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
    rw [hcnt, occTuple_count a.1 k]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image fun τ : Equiv.Perm (Fin p) =>
      (fun r => occTuple a.1 ((τ r).cast a.2.symm)))
    (g := fun τ : Equiv.Perm (Fin p) => (fun r => occTuple a.1 ((τ r).cast a.2.symm)))
    (fun τ hτ => Finset.mem_image_of_mem _ hτ)]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨τm, _, hτm⟩ := Finset.mem_image.mp hm
  have hm_hist : (∑ r : Fin p, Finsupp.single (m r) (1 : ℕ)) = a.1 := by
    rw [← hτm]; exact hhist_occ τm
  have hconst : ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin p) =>
      (fun r => occTuple a.1 ((τ r).cast a.2.symm)) = m),
      ∑ σ : Equiv.Perm (Fin p), ∏ r : Fin p, (eMode (occTuple a.1 ((τ r).cast a.2.symm)) (x r) *
        star (eMode (occTuple a.1 ((τ r).cast a.2.symm)) (y (σ r)))) =
      ∑ _τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin p) =>
        (fun r => occTuple a.1 ((τ r).cast a.2.symm)) = m),
      ∑ σ : Equiv.Perm (Fin p), ∏ r : Fin p, (eMode (m r) (x r) * star (eMode (m r) (y (σ r)))) :=
    Finset.sum_congr rfl fun τ hτ => by
      have h := (Finset.mem_filter.mp hτ).2
      exact Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun r _ => by rw [congrFun h r]
  rw [hconst, Finset.sum_const, card_perm_occTuple_eq a m hm_hist, nsmul_eq_mul, Finset.mul_sum]

lemma freeDens_eq_tsum_Phi (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (p : ℕ) (x y : Cp p) :
    freeDens sel t b p x y =
      ∑' a : {a : O // number a = p},
        ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y) := by
  let g : K → ℝ := fun k => if keepMode sel k then Real.exp (-modeCost sel t b k) else 0
  have hg_nn : ∀ k, 0 ≤ g k := fun k => by dsimp [g]; split_ifs <;> positivity
  have hg_sum : Summable g := (summable_exp_neg_modeCost sel ht hb).of_nonneg_of_le hg_nn fun k => by
    dsimp [g]; split_ifs <;> exact le_rfl
  have hkern : ∀ u v : Tor3, freeKernel sel t b u v =
      ∑' k : K, (g k : ℂ) * eMode k u * star (eMode k v) := fun u v => by
    unfold freeKernel; refine tsum_congr fun k => ?_
    dsimp [g]; split_ifs
    · unfold eMode; rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [mul_assoc ((Real.exp (-modeCost sel t b k) : ℝ) : ℂ), ← Complex.exp_add]
      congr 1; congr 1; push_cast; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp
  have hprod_sum : ∀ σ : Equiv.Perm (Fin p),
      ∏ r : Fin p, freeKernel sel t b (x r) (y (σ r)) =
      ∑' m : Fin p → K, (∏ r : Fin p, (g (m r) : ℂ)) *
        ∏ r : Fin p, (eMode (m r) (x r) * star (eMode (m r) (y (σ r)))) := fun σ => by
    simp_rw [hkern]
    have hsm := prod_tsum_eq_tsum_prod hg_nn hg_sum
      (fun r k => (g k : ℂ) * eMode k (x r) * star (eMode k (y (σ r))))
      (fun r k => by
        rw [norm_mul, norm_mul, norm_star, norm_eMode, norm_eMode, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hg_nn k)]; ring)
      Finset.univ
    let eu : (↥(Finset.univ : Finset (Fin p)) → K) ≃ (Fin p → K) :=
      { toFun := fun m r => m ⟨r, Finset.mem_univ r⟩
        invFun := fun m r => m r.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hsm, ← eu.tsum_eq]
    refine tsum_congr fun m => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_bij (fun r _ => r.1) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext h) (fun r _ => ⟨⟨r, Finset.mem_univ r⟩, Finset.mem_attach _ _, rfl⟩)
      (fun r _ => by dsimp [eu]; ring)
  have hnorm_m : Summable (fun m : Fin p → K => ∏ r : Fin p, g (m r)) := by
    let eu : (↥(Finset.univ : Finset (Fin p)) → K) ≃ (Fin p → K) :=
      { toFun := fun m r => m ⟨r, Finset.mem_univ r⟩
        invFun := fun m r => m r.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (eu.symm.summable_iff.mpr (summable_prod_nonneg hg_nn hg_sum Finset.univ)).congr fun m =>
      Finset.prod_bij (fun r _ => r.1) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun r _ => ⟨⟨r, Finset.mem_univ r⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ => rfl)
  have hterm_sm : ∀ σ : Equiv.Perm (Fin p), Summable (fun m : Fin p → K =>
      (∏ r : Fin p, (g (m r) : ℂ)) * ∏ r : Fin p, (eMode (m r) (x r) * star (eMode (m r) (y (σ r))))) :=
    fun σ => Summable.of_norm_bounded hnorm_m fun m => by
      rw [norm_mul, norm_prod, norm_prod]
      have h1 : ∏ r : Fin p, ‖(g (m r) : ℂ)‖ = ∏ r : Fin p, g (m r) :=
        Finset.prod_congr rfl fun r _ => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_nn _)]
      have h2 : ∏ r : Fin p, ‖eMode (m r) (x r) * star (eMode (m r) (y (σ r)))‖ = 1 :=
        Finset.prod_eq_one fun r _ => by rw [norm_mul, norm_star, norm_eMode, norm_eMode, mul_one]
      rw [h1, h2, mul_one]
  let hist : (Fin p → K) → {a : O // number a = p} := fun m =>
    ⟨∑ r : Fin p, Finsupp.single (m r) 1, by
      have hsum_n : ∀ s : Finset (Fin p), number (∑ r ∈ s, Finsupp.single (m r) 1) = s.card := fun s => by
        induction s using Finset.induction with
        | empty => simp [number]
        | insert r s hr ih =>
          rw [Finset.sum_insert hr, number_add, number_single, ih, Finset.card_insert_of_notMem hr]
          omega
      rw [hsum_n Finset.univ, Finset.card_univ, Fintype.card_fin]⟩
  have hprod_w : ∀ m : Fin p → K, ∏ r : Fin p, g (m r) = w sel t b (hist m).1 := fun m => by
    rw [w_eq_prod]
    have hsum_app : ∀ (k : K) (s : Finset (Fin p)),
        (∑ i ∈ s, Finsupp.single (m i) (1 : ℕ)) k = ∑ i ∈ s, (Finsupp.single (m i) (1 : ℕ)) k :=
      fun k s => by
        induction s using Finset.induction with
        | empty => simp
        | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]
    by_cases h0 : sel = true ∧ (hist m).1 0 ≠ 0
    · rw [ite_eq_left h0, zero_mul]
      have hne0 : ∑ i : Fin p, (Finsupp.single (m i) (1 : ℕ)) 0 ≠ 0 := by
        rw [← hsum_app 0 Finset.univ]; exact h0.2
      have hex : ∃ r : Fin p, m r = 0 := by
        by_contra hall; push Not at hall
        exact hne0 (Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (hall i).symm)
      obtain ⟨r, hr⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [g, keepMode, h0.1, hr])
    · rw [ite_eq_right h0, one_mul]
      have hkeep : ∀ r : Fin p, keepMode sel (m r) := fun r => by
        cases hs : sel
        · simp [keepMode]
        · simp only [keepMode]; right
          intro hmr; apply h0; refine ⟨hs, ?_⟩
          change (∑ i : Fin p, Finsupp.single (m i) (1 : ℕ)) 0 ≠ 0
          rw [hsum_app 0 Finset.univ]
          have hge : 1 ≤ ∑ i : Fin p, (Finsupp.single (m i) (1 : ℕ)) 0 :=
            (show (1 : ℕ) ≤ (Finsupp.single (m r) (1 : ℕ)) 0 by rw [hmr]; simp).trans
              (Finset.single_le_sum (f := fun i => (Finsupp.single (m i) (1 : ℕ)) 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
          omega
      have hfin : ∀ s : Finset (Fin p),
          Finsupp.prod (∑ r ∈ s, Finsupp.single (m r) 1) (fun k n => Real.exp (-modeCost sel t b k) ^ n) =
          ∏ r ∈ s, Real.exp (-modeCost sel t b (m r)) := fun s => by
        induction s using Finset.induction with
        | empty => simp [Finsupp.prod]
        | insert r s hr ih =>
          rw [Finset.sum_insert hr, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          have hsp : (Finsupp.single (m r) (1 : ℕ)).prod (fun k n => Real.exp (-modeCost sel t b k) ^ n) =
              Real.exp (-modeCost sel t b (m r)) :=
            (Finsupp.prod_single_index (b := (1 : ℕ))
              (h := fun k n => Real.exp (-modeCost sel t b k) ^ n) (pow_zero _)).trans (pow_one _)
          rw [hsp, ih, Finset.prod_insert hr]
      rw [hfin Finset.univ]
      exact Finset.prod_congr rfl fun r _ => by dsimp [g]; exact ite_eq_left (hkeep r)
  have hfib_sum : ∀ a : {a : O // number a = p},
      ((w sel t b a.1 : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y) =
      (p.factorial : ℂ)⁻¹ *
        ∑' m : {m : Fin p → K // hist m = a},
          (∏ r : Fin p, (g (m.1 r) : ℂ)) *
            ∑ σ : Equiv.Perm (Fin p), ∏ r : Fin p, (eMode (m.1 r) (x r) * star (eMode (m.1 r) (y (σ r)))) :=
    fun a => by
      let Fa := {m : Fin p → K // hist m = a}
      have hmem_supp : ∀ m : Fa, ∀ r : Fin p, m.1 r ∈ a.1.support := fun m r => by
        rw [Finsupp.mem_support_iff]
        have h1 := congrArg (fun u : O => u (m.1 r)) (congrArg Subtype.val m.2)
        change (∑ s : Fin p, Finsupp.single (m.1 s) 1) (m.1 r) = a.1 (m.1 r) at h1
        rw [← h1]
        have hsum_app : ∀ s : Finset (Fin p),
            (∑ i ∈ s, Finsupp.single (m.1 i) 1) (m.1 r) =
            ∑ i ∈ s, (Finsupp.single (m.1 i) (1 : ℕ)) (m.1 r) := fun s => by
          induction s using Finset.induction with
          | empty => simp
          | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]
        rw [hsum_app Finset.univ]
        have hge : 1 ≤ ∑ i : Fin p, (Finsupp.single (m.1 i) (1 : ℕ)) (m.1 r) :=
          (by simp : (1 : ℕ) ≤ (Finsupp.single (m.1 r) (1 : ℕ)) (m.1 r)).trans
            (Finset.single_le_sum (f := fun i => (Finsupp.single (m.1 i) (1 : ℕ)) (m.1 r))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
        omega
      let : Fintype Fa := Fintype.ofInjective (fun m : Fa => fun r : Fin p => (⟨m.1 r, hmem_supp m r⟩ : a.1.support))
        fun m1 m2 h => Subtype.ext (funext fun r => congrArg Subtype.val (congrFun h r))
      rw [tsum_fintype]
      have hprod_eq : ∀ m : Fa, (∏ r : Fin p, (g (m.1 r) : ℂ)) = ((w sel t b a.1 : ℝ) : ℂ) := fun m => by
        have := hprod_w m.1; rw [m.2] at this; rw [← Complex.ofReal_prod, this]
      simp_rw [hprod_eq, ← Finset.mul_sum]
      have hS := Phi_mul_star_Phi_eq a x y
      have hfib_eq : ∑ m ∈ Finset.univ.image (fun τ : Equiv.Perm (Fin p) =>
            (fun r => occTuple a.1 ((τ r).cast a.2.symm))),
            ∑ σ : Equiv.Perm (Fin p),
              ∏ r : Fin p, (eMode (m r) (x r) * star (eMode (m r) (y (σ r)))) =
          ∑ m : Fa, ∑ σ : Equiv.Perm (Fin p),
            ∏ r : Fin p, (eMode (m.1 r) (x r) * star (eMode (m.1 r) (y (σ r)))) := by
        have hhist_occ : ∀ τ : Equiv.Perm (Fin p),
            hist (fun r => occTuple a.1 ((τ r).cast a.2.symm)) = a := fun τ => Subtype.ext (by
          ext k; change (∑ r : Fin p, Finsupp.single (occTuple a.1 ((τ r).cast a.2.symm)) (1 : ℕ)) k = a.1 k
          have hsum_app : ∀ s : Finset (Fin p),
              (∑ i ∈ s, Finsupp.single (occTuple a.1 ((τ i).cast a.2.symm)) (1 : ℕ)) k =
              ∑ i ∈ s, (Finsupp.single (occTuple a.1 ((τ i).cast a.2.symm)) (1 : ℕ)) k := fun s => by
            induction s using Finset.induction with
            | empty => simp
            | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]
          rw [hsum_app Finset.univ]
          have hcnt : ∑ i : Fin p, (Finsupp.single (occTuple a.1 ((τ i).cast a.2.symm)) (1 : ℕ)) k =
              (Finset.univ.filter fun i : Fin (number a.1) => occTuple a.1 i = k).card := by
            simp_rw [Finsupp.single_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, smul_eq_mul, mul_one]
            exact Finset.card_bij (fun i _ => (τ i).cast a.2.symm)
              (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ heq => τ.injective (Fin.ext (by have := congrArg Fin.val heq; simpa using this)))
              (fun j hj => ⟨τ.symm (j.cast a.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
          rw [hcnt, occTuple_count a.1 k])
        refine Finset.sum_bij (fun m hm => ⟨m, by
            obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hm; exact hhist_occ τ⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun m _ => ?_)
          (fun _ _ => rfl)
        have hpos : 0 < (Finset.univ.filter fun τ : Equiv.Perm (Fin p) =>
            (fun r => occTuple a.1 ((τ r).cast a.2.symm)) = m.1).card := by
          rw [card_perm_occTuple_eq a m.1 (congrArg Subtype.val m.2)]
          exact occFact_pos a.1
        obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hpos
        exact ⟨m.1, Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, (Finset.mem_filter.mp hτ).2⟩, rfl⟩
      rw [mul_assoc, hS, hfib_eq]; push_cast
      have ho : (occFact a.1 : ℂ) ≠ 0 := by exact_mod_cast (occFact_pos a.1).ne'
      have hf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
      field_simp [ho, hf]
      convert rfl
  have hsum_all : ∑ σ : Equiv.Perm (Fin p), ∏ i : Fin p, freeKernel sel t b (x i) (y (σ i)) =
      ∑' m : Fin p → K, (∏ r : Fin p, (g (m r) : ℂ)) *
        ∑ σ : Equiv.Perm (Fin p), ∏ r : Fin p, (eMode (m r) (x r) * star (eMode (m r) (y (σ r)))) := by
    simp_rw [hprod_sum]; rw [← Summable.tsum_finsetSum fun σ _ => hterm_sm σ]
    exact tsum_congr fun m => (Finset.mul_sum _ _ _).symm
  let Fterm : (Fin p → K) → ℂ := fun m => (∏ r : Fin p, (g (m r) : ℂ)) *
    ∑ σ : Equiv.Perm (Fin p), ∏ r : Fin p, (eMode (m r) (x r) * star (eMode (m r) (y (σ r))))
  have hF_norm : Summable (fun m : Fin p → K => ‖Fterm m‖) :=
    (hnorm_m.mul_right (p.factorial : ℝ)).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      dsimp [Fterm]; rw [norm_mul, norm_prod]
      have h1 : ∏ r : Fin p, ‖(g (m r) : ℂ)‖ = ∏ r : Fin p, g (m r) :=
        Finset.prod_congr rfl fun r _ => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_nn _)]
      have h2 : ‖∑ σ : Equiv.Perm (Fin p), ∏ r : Fin p, (eMode (m r) (x r) * star (eMode (m r) (y (σ r))))‖ ≤
          (p.factorial : ℝ) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ =>
          (norm_prod _ _).le.trans (le_of_eq (Finset.prod_eq_one fun r _ => by
            rw [norm_mul, norm_star, norm_eMode, norm_eMode, mul_one]))).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]))
      rw [h1]; exact mul_le_mul_of_nonneg_left h2 (Finset.prod_nonneg fun _ _ => hg_nn _)
  let eFib : (Σ a : {a : O // number a = p}, {m : Fin p → K // hist m = a}) ≃ (Fin p → K) :=
    Equiv.sigmaFiberEquiv hist
  have htsum_eq_F : ∑' a : {a : O // number a = p}, ∑' m : {m : Fin p → K // hist m = a}, Fterm m.1 =
      ∑' m : Fin p → K, Fterm m := by
    rw [← eFib.tsum_eq Fterm]
    exact ((hF_norm.of_norm.comp_injective eFib.injective).tsum_sigma' fun a =>
      (hF_norm.of_norm.comp_injective (eFib.injective.comp sigma_mk_injective))).symm
  unfold freeDens
  calc (((1 / Zcont sel t b : ℝ) : ℂ) * ∑ σ : Equiv.Perm (Fin p), ∏ i : Fin p, freeKernel sel t b (x i) (y (σ i))) / (p.factorial : ℂ)
      = ((1 / Zcont sel t b : ℝ) : ℂ) * ((p.factorial : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin p), ∏ i : Fin p, freeKernel sel t b (x i) (y (σ i))) := by
        ring
    _ = ((1 / Zcont sel t b : ℝ) : ℂ) * ((p.factorial : ℂ)⁻¹ *
          ∑' a : {a : O // number a = p}, ∑' m : {m : Fin p → K // hist m = a}, Fterm m.1) := by
        rw [hsum_all, ← htsum_eq_F]
    _ = ((1 / Zcont sel t b : ℝ) : ℂ) *
          ∑' a : {a : O // number a = p}, ((w sel t b a.1 : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y) := by
        congr 1; rw [← tsum_mul_left]; exact tsum_congr fun a => (hfib_sum a).symm
    _ = ∑' a : {a : O // number a = p},
          ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y) := by
        rw [← tsum_mul_left]; exact tsum_congr fun a => by push_cast; ring

/-! ### Complete proof of Conjunct 1 (`(Bo3)`) -/

private lemma memLp_finset_sum_c {α ι : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, MeasureTheory.MemLp (f i) 2 μ) :
    MeasureTheory.MemLp (fun x => ∑ i ∈ s, f i x) 2 μ := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact MeasureTheory.MemLp.zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_c {α ι : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact MeasureTheory.integrable_zero _ _ _
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_c {α ι : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_c s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma bessel_orth {M n : ℕ} {f : (p : ℕ) → Fin n → Cp p → ℂ} (hf : orth M n f)
    {p : ℕ} (hp : p ≤ M) {u : Cp p → ℂ} (hu : MeasureTheory.MemLp u 2 (mc p)) :
    ∑ i : Fin n, ‖∫ x, star (f p i x) * u x ∂mc p‖ ^ 2 ≤ ∫ x, ‖u x‖ ^ 2 ∂mc p := by
  have : ∀ q, MeasureTheory.IsFiniteMeasure (mc q) := fun q => isFiniteMeasure_mc q
  let c : Fin n → ℂ := fun i => ∫ x, star (f p i x) * u x ∂mc p
  let res : (q : ℕ) → Cp q → ℂ := fun q x =>
    (if h : q = p then u (h ▸ x) else 0) - ∑ i : Fin n, c i * f q i x
  have hres_nn : ∀ q ∈ Finset.range (M + 1), 0 ≤ ∫ x, ‖res q x‖ ^ 2 ∂mc q :=
    fun q _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hint_prod : ∀ q ≤ M, ∀ a b' : Cp q → ℂ,
      MeasureTheory.MemLp a 2 (mc q) → MeasureTheory.MemLp b' 2 (mc q) →
      MeasureTheory.Integrable (fun x => star (a x) * b' x) (mc q) := fun q _ a b' ha hb' =>
    ((ha.star).integrable_mul hb')
  have hofReal_sq : ∀ q ≤ M, ∀ v : Cp q → ℂ, MeasureTheory.MemLp v 2 (mc q) →
      ((∫ x, ‖v x‖ ^ 2 ∂mc q : ℝ) : ℂ) = ∫ x, star (v x) * v x ∂mc q := fun q hqM v hv => by
    have hvi : MeasureTheory.Integrable (fun x => ‖v x‖ ^ 2) (mc q) :=
      ((hint_prod q hqM v v hv hv).norm).congr (Filter.Eventually.of_forall fun x => by
        dsimp only; rw [norm_mul, norm_star, sq])
    change Complex.ofRealCLM (∫ x, ‖v x‖ ^ 2 ∂mc q) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hvi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ((‖v x‖ ^ 2 : ℝ) : ℂ) = star (v x) * v x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hres_eq : ∑ q ∈ Finset.range (M + 1), ((∫ x, ‖res q x‖ ^ 2 ∂mc q : ℝ) : ℂ) =
      ((∫ x, ‖u x‖ ^ 2 ∂mc p : ℝ) : ℂ) - ((∑ i : Fin n, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ q ∈ Finset.range (M + 1),
        ((∫ x, ‖res q x‖ ^ 2 ∂mc q : ℝ) : ℂ) =
        (if q = p then ((∫ x, ‖u x‖ ^ 2 ∂mc p : ℝ) : ℂ) else 0) -
        (if q = p then ∑ i : Fin n, c i * star (c i) else 0) -
        (if q = p then ∑ i : Fin n, star (c i) * c i else 0) +
        ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * ∫ x, star (f q i x) * f q j x ∂mc q := fun q hq => by
      have hqM : q ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hml_u : MeasureTheory.MemLp (fun x : Cp q => if h : q = p then u (h ▸ x) else 0) 2 (mc q) := by
        by_cases h : q = p
        · subst h; simpa using hu
        · simp [h]
      have hml_s : MeasureTheory.MemLp (fun x : Cp q => ∑ i : Fin n, c i * f q i x) 2 (mc q) :=
        memLp_finset_sum_c Finset.univ (fun i x => c i * f q i x) fun i _ => (hf.1 q hqM i).const_mul (c i)
      rw [hofReal_sq q hqM (res q) (hml_u.sub hml_s)]
      let f1 : Cp q → ℂ := fun x =>
        star (if h : q = p then u (h ▸ x) else 0) * (if h : q = p then u (h ▸ x) else 0)
      let f2 : Cp q → ℂ := fun x =>
        ∑ i : Fin n, c i * (star (if h : q = p then u (h ▸ x) else 0) * f q i x)
      let f3 : Cp q → ℂ := fun x =>
        ∑ i : Fin n, star (c i) * (star (f q i x) * (if h : q = p then u (h ▸ x) else 0))
      let f4 : Cp q → ℂ := fun x =>
        ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * (star (f q i x) * f q j x)
      have hpt : ∀ x, star (res q x) * res q x = ((f1 x - f2 x) - f3 x) + f4 x := fun x => by
        dsimp [res, f1, f2, f3, f4]
        simp only [map_sub, sub_mul, mul_sub, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
        have hlast : ∑ j : Fin n, ∑ i : Fin n,
            (starRingEnd ℂ) (c i * f q i x) * (c j * f q j x) =
            ∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ) (c i) * c j *
              ((starRingEnd ℂ) (f q i x) * f q j x) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [map_mul]; ring
        have hb1 : ∑ i : Fin n, (starRingEnd ℂ) (if h : q = p then u (h ▸ x) else 0) * (c i * f q i x) =
            ∑ i : Fin n, c i * ((starRingEnd ℂ) (if h : q = p then u (h ▸ x) else 0) * f q i x) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have hb2 : ∑ i : Fin n, (starRingEnd ℂ) (c i * f q i x) * (if h : q = p then u (h ▸ x) else 0) =
            ∑ i : Fin n, (starRingEnd ℂ) (c i) *
              ((starRingEnd ℂ) (f q i x) * (if h : q = p then u (h ▸ x) else 0)) :=
          Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
        rw [hlast, hb1, hb2]; ring
      simp_rw [hpt]
      have hi1 : MeasureTheory.Integrable f1 (mc q) := hint_prod q hqM _ _ hml_u hml_u
      have hi2 : MeasureTheory.Integrable f2 (mc q) :=
        integrable_finset_sum_c Finset.univ _ fun i _ => (hint_prod q hqM _ _ hml_u (hf.1 q hqM i)).const_mul _
      have hi3 : MeasureTheory.Integrable f3 (mc q) :=
        integrable_finset_sum_c Finset.univ _ fun i _ => (hint_prod q hqM _ _ (hf.1 q hqM i) hml_u).const_mul _
      have hi4 : MeasureTheory.Integrable f4 (mc q) :=
        integrable_finset_sum_c Finset.univ _ fun i _ =>
          integrable_finset_sum_c Finset.univ _ fun j _ =>
            (hint_prod q hqM _ _ (hf.1 q hqM i) (hf.1 q hqM j)).const_mul _
      have hsplit_int : ∫ x, ((f1 x - f2 x) - f3 x) + f4 x ∂mc q =
          ((∫ x, f1 x ∂mc q - ∫ x, f2 x ∂mc q) - ∫ x, f3 x ∂mc q) + ∫ x, f4 x ∂mc q := by
        have h12 : ∫ x, f1 x - f2 x ∂mc q = ∫ x, f1 x ∂mc q - ∫ x, f2 x ∂mc q :=
          MeasureTheory.integral_sub hi1 hi2
        have h123 : ∫ x, (f1 x - f2 x) - f3 x ∂mc q = ∫ x, f1 x - f2 x ∂mc q - ∫ x, f3 x ∂mc q :=
          MeasureTheory.integral_sub (hi1.sub hi2) hi3
        have h1234 : ∫ x, ((f1 x - f2 x) - f3 x) + f4 x ∂mc q =
            ∫ x, (f1 x - f2 x) - f3 x ∂mc q + ∫ x, f4 x ∂mc q :=
          MeasureTheory.integral_add ((hi1.sub hi2).sub hi3) hi4
        rw [h1234, h123, h12]
      rw [hsplit_int]
      have hI2 : ∫ x, f2 x ∂mc q = ∑ i : Fin n, c i * ∫ x, star (if h : q = p then u (h ▸ x) else 0) * f q i x ∂mc q := by
        dsimp only [f2]
        rw [integral_finset_sum_c Finset.univ (fun i x => c i * (star (if h : q = p then u (h ▸ x) else 0) * f q i x))
          fun i _ => (hint_prod q hqM _ _ hml_u (hf.1 q hqM i)).const_mul _]
        exact Finset.sum_congr rfl fun i _ => MeasureTheory.integral_const_mul _ _
      have hI3 : ∫ x, f3 x ∂mc q = ∑ i : Fin n, star (c i) * ∫ x, star (f q i x) * (if h : q = p then u (h ▸ x) else 0) ∂mc q := by
        dsimp only [f3]
        rw [integral_finset_sum_c Finset.univ (fun i x => star (c i) * (star (f q i x) * (if h : q = p then u (h ▸ x) else 0)))
          fun i _ => (hint_prod q hqM _ _ (hf.1 q hqM i) hml_u).const_mul _]
        exact Finset.sum_congr rfl fun i _ => MeasureTheory.integral_const_mul _ _
      have hI4 : ∫ x, f4 x ∂mc q = ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * ∫ x, star (f q i x) * f q j x ∂mc q := by
        dsimp only [f4]
        rw [integral_finset_sum_c Finset.univ (fun i x => ∑ j : Fin n, star (c i) * c j * (star (f q i x) * f q j x))
          fun i _ => integrable_finset_sum_c Finset.univ _ fun j _ =>
            (hint_prod q hqM _ _ (hf.1 q hqM i) (hf.1 q hqM j)).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finset_sum_c Finset.univ (fun j x => star (c i) * c j * (star (f q i x) * f q j x))
          fun j _ => (hint_prod q hqM _ _ (hf.1 q hqM i) (hf.1 q hqM j)).const_mul _]
        exact Finset.sum_congr rfl fun j _ => MeasureTheory.integral_const_mul _ _
      rw [hI2, hI3, hI4]
      by_cases hqp : q = p
      · subst hqp; simp only [f1, ↓reduceDIte, ↓reduceIte]
        congr 1; congr 1; congr 1
        · exact (hofReal_sq q hqM u hu).symm
        · refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
          dsimp [c]; symm
          have hcc := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
            (φ := fun x => star (f q i x) * u x) ((hf.1 q hqM i).star.integrable_mul hu)
          refine hcc.symm.trans ?_
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          change (starRingEnd ℂ) ((starRingEnd ℂ) (f q i x) * u x) = (starRingEnd ℂ) (u x) * f q i x
          rw [map_mul, starRingEnd_self_apply, mul_comm]
      · simp [f1, hqp]
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hp_mem : p ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hp)
    simp only [Finset.sum_ite_eq', hp_mem, ↓reduceIte]
    have h4 : ∑ q ∈ Finset.range (M + 1), ∑ i : Fin n, ∑ j : Fin n,
        star (c i) * c j * ∫ x, star (f q i x) * f q j x ∂mc q =
        ∑ i : Fin n, star (c i) * c i := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.range (M + 1))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : ∀ j, ∑ q ∈ Finset.range (M + 1), star (c i) * c j * ∫ x, star (f q i x) * f q j x ∂mc q =
          star (c i) * c j * (if i = j then 1 else 0) := fun j => by
        rw [← Finset.mul_sum, hf.2 i j]
      simp_rw [hi]; simp
    rw [h4, Complex.ofReal_sum]
    have hc_sq : ∀ i : Fin n, c i * star (c i) = ((‖c i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hc_sq' : ∀ i : Fin n, star (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [mul_comm]; exact hc_sq i
    simp_rw [hc_sq, hc_sq']; ring
  have hre := congrArg Complex.re hres_eq
  rw [Complex.re_sum, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
  have hnn : 0 ≤ ∑ q ∈ Finset.range (M + 1), ∫ x, ‖res q x‖ ^ 2 ∂mc q := Finset.sum_nonneg hres_nn
  simp_rw [Complex.ofReal_re] at hre
  linarith

lemma bessel_rank_one {M n : ℕ} {f g : (p : ℕ) → Fin n → Cp p → ℂ} (hf : orth M n f) (hg : orth M n g)
    {p : ℕ} (hp : p ≤ M) {a b' : Cp p → ℂ} (ha : MeasureTheory.MemLp a 2 (mc p)) (hb' : MeasureTheory.MemLp b' 2 (mc p)) :
    ‖∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (a x * star (b' y)) * g p i y ∂mc p ∂mc p‖ ≤
      Real.sqrt (∫ x, ‖a x‖ ^ 2 ∂mc p) * Real.sqrt (∫ y, ‖b' y‖ ^ 2 ∂mc p) := by
  have : MeasureTheory.IsFiniteMeasure (mc p) := isFiniteMeasure_mc p
  have hfac : ∀ i : Fin n,
      ∫ x, ∫ y, star (f p i x) * (a x * star (b' y)) * g p i y ∂mc p ∂mc p =
      (∫ x, star (f p i x) * a x ∂mc p) * (∫ y, star (b' y) * g p i y ∂mc p) := fun i => by
    simp_rw [show ∀ x y, star (f p i x) * (a x * star (b' y)) * g p i y =
      (star (f p i x) * a x) * (star (b' y) * g p i y) from fun _ _ => by ring]
    simp_rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
  simp_rw [hfac]
  calc ‖∑ i : Fin n, (∫ x, star (f p i x) * a x ∂mc p) * (∫ y, star (b' y) * g p i y ∂mc p)‖
      ≤ ∑ i : Fin n, ‖∫ x, star (f p i x) * a x ∂mc p‖ * ‖∫ y, star (b' y) * g p i y ∂mc p‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
    _ ≤ Real.sqrt (∑ i : Fin n, ‖∫ x, star (f p i x) * a x ∂mc p‖ ^ 2) *
        Real.sqrt (∑ i : Fin n, ‖∫ y, star (b' y) * g p i y ∂mc p‖ ^ 2) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : Fin n => ‖∫ x, star (f p i x) * a x ∂mc p‖)
          (fun i : Fin n => ‖∫ y, star (b' y) * g p i y ∂mc p‖)
        exact Real.le_sqrt_of_sq_le hcs |>.trans_eq (by
          rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)])
    _ ≤ Real.sqrt (∫ x, ‖a x‖ ^ 2 ∂mc p) * Real.sqrt (∫ y, ‖b' y‖ ^ 2 ∂mc p) := by
        refine mul_le_mul (Real.sqrt_le_sqrt (bessel_orth hf hp ha)) ?_
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        refine Real.sqrt_le_sqrt ?_
        have hrew : ∀ i : Fin n, ‖∫ y, star (b' y) * g p i y ∂mc p‖ = ‖∫ y, star (g p i y) * b' y ∂mc p‖ :=
          fun i => by
            have hcc := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
              (φ := fun y => star (b' y) * g p i y) ((hb'.star).integrable_mul (hg.1 p hp i))
            rw [← norm_star]
            refine congrArg norm (hcc.symm.trans ?_)
            exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => by
              change (starRingEnd ℂ) ((starRingEnd ℂ) (b' y) * g p i y) = (starRingEnd ℂ) (g p i y) * b' y
              rw [map_mul, starRingEnd_self_apply, mul_comm])
        simp_rw [hrew]; exact bessel_orth hg hp hb'

lemma actualDens_eq_sum_J_l (sel : Bool) {t b : ℝ} (ht : 0 < t) (p l : ℕ)
    {n : ℕ} (μ : Fin n → ℝ) (u : Fin n → (FerroSpinGap.HSec l p → ℂ))
    (hmat : ∀ A B, rhoSec sel t b l p A B = ∑ i : Fin n, (μ i : ℂ) * u i A * star (u i B))
    (x y : Cp p) :
    actualDens sel t b p l x y =
      ∑ i : Fin n, (μ i : ℂ) * J_l (u i) x * star (J_l (u i) y) := by
  have _ := ht
  unfold actualDens J_l
  by_cases h : (state p l x).card = p ∧ (state p l y).card = p
  · rw [ite_eq_left h]; simp only [h.1, h.2, ↓reduceDIte]
    have hrho := hmat ⟨state p l x, h.1⟩ ⟨state p l y, h.2⟩
    change (((V l : ℝ) ^ p / (p.factorial : ℝ) : ℝ) : ℂ) * rhoSec sel t b l p ⟨state p l x, h.1⟩ ⟨state p l y, h.2⟩ = _
    rw [hrho, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    have hsq : (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) *
        (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) =
        (((V l : ℝ) ^ p / (p.factorial : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    calc (((V l : ℝ) ^ p / (p.factorial : ℝ) : ℝ) : ℂ) * ((μ i : ℂ) * u i ⟨state p l x, h.1⟩ * star (u i ⟨state p l y, h.2⟩))
        = ((Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) * (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ)) *
            ((μ i : ℂ) * u i ⟨state p l x, h.1⟩ * star (u i ⟨state p l y, h.2⟩)) := by rw [hsq]
      _ = (μ i : ℂ) * ((Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ) * u i ⟨state p l x, h.1⟩) *
            (star (u i ⟨state p l y, h.2⟩) * (Real.sqrt ((V l : ℝ) ^ p / (p.factorial : ℝ)) : ℂ)) := by ring
  · rw [ite_eq_right h]
    by_cases hx : (state p l x).card = p
    · have hy : (state p l y).card ≠ p := fun hy => h ⟨hx, hy⟩
      simp [hx, hy]
    · simp [hx]

private lemma bessel_free_term_int_norm_le {p : ℕ} {c : ℝ} (hc_nn : 0 ≤ c)
    {P : Prop} {a : O} (ha : number a = p) {fi gi : Cp p → ℂ}
    (hfi : MeasureTheory.MemLp fi 2 (mc p)) (hgi : MeasureTheory.MemLp gi 2 (mc p))
    (x : Cp p) :
    (MeasureTheory.Integrable (fun y => ‖star (fi x) * (if P then (c : ℂ) * Phi a ha x * star (Phi a ha y) else 0) * gi y‖) (mc p)) ∧
    ‖∫ y, star (fi x) * (if P then (c : ℂ) * Phi a ha x * star (Phi a ha y) else 0) * gi y ∂mc p‖ ≤
      ((if P then c else 0) * (p.factorial : ℝ) * (∫ y, ‖gi y‖ ∂mc p)) * ‖fi x‖ := by
  have : MeasureTheory.IsFiniteMeasure (mc p) := isFiniteMeasure_mc p
  have _ := hfi
  have hgi_n : MeasureTheory.Integrable (fun y => ‖gi y‖) (mc p) := (hgi.integrable one_le_two).norm
  have hnorm_pt : ∀ y, ‖(if P then (c : ℂ) * Phi a ha x * star (Phi a ha y) else 0)‖ ≤
      (if P then c else 0) * (p.factorial : ℝ) := fun y => by
    by_cases hP : P
    · simp only [hP, ↓reduceIte, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc_nn]
      calc c * ‖Phi a ha x‖ * ‖Phi a ha y‖
          ≤ c * (Real.sqrt (p.factorial : ℝ) * Real.sqrt (p.factorial : ℝ)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_Phi_le a ha x) (norm_Phi_le a ha y)
              (norm_nonneg _) (Real.sqrt_nonneg _)) hc_nn
        _ = c * (p.factorial : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · simp [hP]
  have hint_y : MeasureTheory.Integrable (fun y =>
      ‖star (fi x) * (if P then (c : ℂ) * Phi a ha x * star (Phi a ha y) else 0) * gi y‖) (mc p) := by
    by_cases hP : P
    · simp only [hP, ↓reduceIte]
      have h1 : MeasureTheory.Integrable (fun y => star (Phi a ha y) * gi y) (mc p) :=
        (Phi_memLp a ha).star.integrable_mul hgi
      have h2 := (h1.const_mul ((c : ℂ) * (star (fi x) * Phi a ha x))).norm
      exact h2.congr (Filter.Eventually.of_forall fun y => by dsimp only; exact congrArg norm (by ring))
    · simp only [hP, ↓reduceIte, mul_zero, zero_mul, norm_zero]
      exact MeasureTheory.integrable_zero _ _ _
  refine ⟨hint_y, (MeasureTheory.norm_integral_le_integral_norm _).trans ?_⟩
  have hle := MeasureTheory.integral_mono hint_y
    (hgi_n.const_mul ((if P then c else 0) * (p.factorial : ℝ) * ‖fi x‖)) fun y => by
    rw [norm_mul, norm_mul, norm_star]
    calc ‖fi x‖ * ‖(if P then (c : ℂ) * Phi a ha x * star (Phi a ha y) else 0)‖ * ‖gi y‖
        ≤ ‖fi x‖ * ((if P then c else 0) * (p.factorial : ℝ)) * ‖gi y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hnorm_pt y) (norm_nonneg _)) (norm_nonneg _)
      _ = ((if P then c else 0) * (p.factorial : ℝ) * ‖fi x‖) * ‖gi y‖ := by ring
  exact hle.trans_eq (by rw [MeasureTheory.integral_const_mul]; ring)

private lemma bessel_free_term_inner_eq {p : ℕ} {c : ℝ} {P : Prop} {a : O} (ha : number a = p)
    {fi gi : Cp p → ℂ} :
    (fun x => ∫ y, star (fi x) * (if P then (c : ℂ) * Phi a ha x * star (Phi a ha y) else 0) * gi y ∂mc p) =
      fun x => if P then (c : ℂ) * (∫ y, star (Phi a ha y) * gi y ∂mc p) * (star (fi x) * Phi a ha x) else 0 :=
  funext fun x => by
    by_cases hP : P
    · simp only [hP, ↓reduceIte]
      have heq : (fun y => star (fi x) * ((c : ℂ) * Phi a ha x * star (Phi a ha y)) * gi y) =
          fun y => ((c : ℂ) * (star (fi x) * Phi a ha x)) * (star (Phi a ha y) * gi y) :=
        funext fun _ => by ring
      rw [heq, MeasureTheory.integral_const_mul]; ring
    · simp [hP]

lemma bessel_free_tsum (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    {M n : ℕ} {f g : (p : ℕ) → Fin n → Cp p → ℂ} (hf : orth M n f) (hg : orth M n g)
    {p : ℕ} (hp : p ≤ M) (P : {a : O // number a = p} → Prop) :
    ‖∑ i : Fin n, ∫ x, ∫ y,
      star (f p i x) * (∑' a : {a : O // number a = p},
        if P a then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y) else 0) *
      g p i y ∂mc p ∂mc p‖ ≤
    ∑' a : {a : O // number a = p}, if P a then w sel t b a.1 / Zcont sel t b else 0 := by
  have : MeasureTheory.IsFiniteMeasure (mc p) := isFiniteMeasure_mc p
  have hZ_pos : 0 < Zcont sel t b := Real.exp_pos _
  have hw_nn : ∀ a : O, 0 ≤ w sel t b a := fun a => by unfold w; split_ifs <;> positivity
  have hc_nn : ∀ a : {a : O // number a = p}, 0 ≤ w sel t b a.1 / Zcont sel t b :=
    fun a => div_nonneg (hw_nn a.1) hZ_pos.le
  have hsum_c : Summable (fun a : {a : O // number a = p} => if P a then w sel t b a.1 / Zcont sel t b else 0) :=
    (((summable_w_and_z_eq sel ht hb).1.div_const (Zcont sel t b)).comp_injective Subtype.val_injective).of_nonneg_of_le
      (fun a => by split_ifs <;> [exact hc_nn a; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact hc_nn a])
  let term : {a : O // number a = p} → Cp p → Cp p → ℂ := fun a x y =>
    if P a then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y) else 0
  have hnorm_pt : ∀ a x y, ‖term a x y‖ ≤ (if P a then w sel t b a.1 / Zcont sel t b else 0) * (p.factorial : ℝ) :=
    fun a x y => by
      dsimp [term]; split_ifs
      · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hc_nn a)]
        calc _ ≤ (w sel t b a.1 / Zcont sel t b) * (Real.sqrt (p.factorial : ℝ) * Real.sqrt (p.factorial : ℝ)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_Phi_le a.1 a.2 x) (norm_Phi_le a.1 a.2 y)
                (norm_nonneg _) (Real.sqrt_nonneg _)) (hc_nn a)
          _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp
  have hswap_i : ∀ i : Fin n,
      ∫ x, ∫ y, star (f p i x) * (∑' a, term a x y) * g p i y ∂mc p ∂mc p =
      ∑' a, ∫ x, ∫ y, star (f p i x) * term a x y * g p i y ∂mc p ∂mc p := fun i => by
    have hfi : MeasureTheory.Integrable (fun x => ‖f p i x‖) (mc p) := (hf.1 p hp i).integrable one_le_two |>.norm
    have hgi : MeasureTheory.Integrable (fun y => ‖g p i y‖) (mc p) := (hg.1 p hp i).integrable one_le_two |>.norm
    have hy_swap : ∀ x : Cp p,
        ∫ y, star (f p i x) * (∑' a, term a x y) * g p i y ∂mc p =
        ∑' a, ∫ y, star (f p i x) * term a x y * g p i y ∂mc p := fun x => by
      have hs := MeasureTheory.hasSum_integral_of_dominated_convergence
        (μ := mc p) (F := fun a y => star (f p i x) * term a x y * g p i y)
        (bound := fun a y => ((if P a then w sel t b a.1 / Zcont sel t b else 0) * (p.factorial : ℝ) * ‖f p i x‖) * ‖g p i y‖)
        (fun a => ((MeasureTheory.aestronglyMeasurable_const.mul (by
          dsimp [term]; split_ifs
          · exact (continuous_const.mul ((continuous_Phi a.1 a.2).star)).aestronglyMeasurable
          · exact MeasureTheory.aestronglyMeasurable_const)).mul (hg.1 p hp i).aestronglyMeasurable))
        (fun a => Filter.Eventually.of_forall fun y => by
          rw [norm_mul, norm_mul, norm_star]
          calc _ ≤ ‖f p i x‖ * ((if P a then w sel t b a.1 / Zcont sel t b else 0) * (p.factorial : ℝ)) * ‖g p i y‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hnorm_pt a x y) (norm_nonneg _)) (norm_nonneg _)
            _ = _ := by ring)
        (Filter.Eventually.of_forall fun y => ((hsum_c.mul_right (p.factorial : ℝ)).mul_right ‖f p i x‖).mul_right ‖g p i y‖)
        ((hgi.const_mul (∑' a, (if P a then w sel t b a.1 / Zcont sel t b else 0) * (p.factorial : ℝ) * ‖f p i x‖)).congr
          (Filter.Eventually.of_forall fun y => by dsimp only; exact tsum_mul_right.symm))
        (Filter.Eventually.of_forall fun y =>
          (((hsum_c.mul_right (p.factorial : ℝ)).of_norm_bounded_eventually (Filter.Eventually.of_forall fun a => by
            simpa [norm_mul] using hnorm_pt a x y)).hasSum.mul_left (star (f p i x))).mul_right (g p i y))
      exact hs.tsum_eq.symm
    simp_rw [hy_swap]
    have hsx := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := mc p) (F := fun a x => ∫ y, star (f p i x) * term a x y * g p i y ∂mc p)
      (bound := fun a x => ((if P a then w sel t b a.1 / Zcont sel t b else 0) * (p.factorial : ℝ) * (∫ y, ‖g p i y‖ ∂mc p)) * ‖f p i x‖)
      (fun a => by
        rw [bessel_free_term_inner_eq a.2]; split_ifs
        · exact MeasureTheory.aestronglyMeasurable_const.mul
            ((hf.1 p hp i).star.aestronglyMeasurable.mul (continuous_Phi a.1 a.2).aestronglyMeasurable)
        · exact MeasureTheory.aestronglyMeasurable_const)
      (fun a => Filter.Eventually.of_forall fun x => (bessel_free_term_int_norm_le (hc_nn a) a.2 (hf.1 p hp i) (hg.1 p hp i) x).2)
      (Filter.Eventually.of_forall fun x => (((hsum_c.mul_right (p.factorial : ℝ)).mul_right _).mul_right _))
      ((hfi.const_mul (∑' a, (if P a then w sel t b a.1 / Zcont sel t b else 0) * (p.factorial : ℝ) * (∫ y, ‖g p i y‖ ∂mc p))).congr
        (Filter.Eventually.of_forall fun x => by dsimp only; exact tsum_mul_right.symm))
      (Filter.Eventually.of_forall fun x =>
        (Summable.of_norm_bounded (((hsum_c.mul_right (p.factorial : ℝ)).mul_right _).mul_right _)
          fun a => (bessel_free_term_int_norm_le (hc_nn a) a.2 (hf.1 p hp i) (hg.1 p hp i) x).2).hasSum)
    exact hsx.tsum_eq.symm
  change ‖∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (∑' a, term a x y) * g p i y ∂mc p ∂mc p‖ ≤ _
  simp_rw [hswap_i]
  have hsm_a : ∀ i : Fin n, Summable (fun a : {a : O // number a = p} =>
      ∫ x, ∫ y, star (f p i x) * term a x y * g p i y ∂mc p ∂mc p) := fun i => by
    have hfi : MeasureTheory.Integrable (fun x => ‖f p i x‖) (mc p) := (hf.1 p hp i).integrable one_le_two |>.norm
    refine Summable.of_norm_bounded (hsum_c.mul_right ((p.factorial : ℝ) * (∫ x, ‖f p i x‖ ∂mc p) * (∫ y, ‖g p i y‖ ∂mc p))) fun a => ?_
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hix : MeasureTheory.Integrable (fun x => ‖∫ y, star (f p i x) * term a x y * g p i y ∂mc p‖) (mc p) := by
      have heq : (fun x => ‖∫ y, star (f p i x) * term a x y * g p i y ∂mc p‖) =
          fun x => ‖(fun u => if P a then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) *
            (∫ y, star (Phi a.1 a.2 y) * g p i y ∂mc p) * (star (f p i u) * Phi a.1 a.2 u) else 0) x‖ :=
        funext fun x => congrArg norm (congrFun (bessel_free_term_inner_eq a.2) x)
      rw [heq]; by_cases hP : P a
      · simp only [hP, ↓reduceIte]
        exact (((hf.1 p hp i).star.integrable_mul (Phi_memLp a.1 a.2)).const_mul _).norm
      · simp only [hP, ↓reduceIte, norm_zero]
        exact MeasureTheory.integrable_zero _ _ _
    exact (MeasureTheory.integral_mono hix
      (hfi.const_mul ((if P a then w sel t b a.1 / Zcont sel t b else 0) * (p.factorial : ℝ) * (∫ y, ‖g p i y‖ ∂mc p)))
      fun x => (bessel_free_term_int_norm_le (hc_nn a) a.2 (hf.1 p hp i) (hg.1 p hp i) x).2).trans_eq
      (by rw [MeasureTheory.integral_const_mul]; ring)
  rw [← Summable.tsum_finsetSum fun i _ => hsm_a i]
  have hterm_bd : ∀ a : {a : O // number a = p},
      ‖∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * term a x y * g p i y ∂mc p ∂mc p‖ ≤
      if P a then w sel t b a.1 / Zcont sel t b else 0 := fun a => by
    by_cases hP : P a
    · simp only [term, hP, ↓reduceIte]
      have hfac : ∀ i : Fin n,
          ∫ x, ∫ y, star (f p i x) * (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y)) * g p i y ∂mc p ∂mc p =
          ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) *
            ∫ x, ∫ y, star (f p i x) * (Phi a.1 a.2 x * star (Phi a.1 a.2 y)) * g p i y ∂mc p ∂mc p := fun i => by
        simp_rw [show ∀ x y, star (f p i x) * (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y)) * g p i y =
          ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * (star (f p i x) * (Phi a.1 a.2 x * star (Phi a.1 a.2 y)) * g p i y) from fun _ _ => by ring,
          MeasureTheory.integral_const_mul]
      simp_rw [hfac, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hc_nn a)]
      have h1 := bessel_rank_one hf hg hp (Phi_memLp a.1 a.2) (Phi_memLp a.1 a.2)
      have hnorm1 : ∫ x, ‖Phi a.1 a.2 x‖ ^ 2 ∂mc p = 1 := by
        have h := congrArg Complex.re (Phi_orthonormal a.1 a.1 a.2 a.2)
        simp only [↓reduceIte, Complex.one_re] at h
        have hre := Complex.reCLM.integral_comp_comm
          (φ := fun x => star (Phi a.1 a.2 x) * Phi a.1 a.2 x)
          ((Phi_memLp a.1 a.2).star.integrable_mul (Phi_memLp a.1 a.2))
        rw [← h]
        change _ = Complex.reCLM (∫ x, star (Phi a.1 a.2 x) * Phi a.1 a.2 x ∂mc p)
        rw [← hre]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change ‖Phi a.1 a.2 x‖ ^ 2 = (star (Phi a.1 a.2 x) * Phi a.1 a.2 x).re
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hnorm1, Real.sqrt_one, mul_one] at h1
      exact mul_le_of_le_one_right (hc_nn a) h1
    · simp [term, hP]
  exact (norm_tsum_le_tsum_norm (hsum_c.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd)).trans
    ((hsum_c.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd).tsum_le_tsum hterm_bd hsum_c)


end FerroDQSTL
