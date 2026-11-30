import Lib.GaloisRep.BaseChange.CornerQuotient

/-!
# Base change levels away from the wildly ramified places

`New.exists_isBaseChangeLevel` builds, for a step `E' / E` with an integer of trace `1`
(`New.IsStep`), principal congruence levels over `E'` whose `σ`-cocycles split and whose indicator
functions match. An integer of trace `1` exists only if `E' / E` is tamely ramified. Here `E' / E`
is any cyclic step (`New.IsCyclicStep`) and `W` is a set of places of `E` such that the trace of
some integer of `E'` is a unit at every place outside `W ∪ W̄`. The same congruence levels are then
matching levels above every set of places disjoint from `W ∪ W̄`
(`New.exists_isBaseChangeLevelOff`). Above `W` nothing is claimed: there the matching data are an
input of `New.exists_isWeakBaseChange_of_matching_of_trace`.

The proof applies the congruence lemma on the factor of the integral adeles above the set of
places in question (`New.cocyclesSplit_and_isMatchingPair_of_congruence_of_corner`).

## Main definitions and results

* `New.HasTraceUnitOff E' W`: some integer of `E'` has trace a unit outside `W ∪ W̄`.
* `New.IsBaseChangeLevelOff`: `New.IsBaseChangeLevel`, with matching only above the sets of places
  disjoint from `W ∪ W̄`.
* `New.exists_isBaseChangeLevelOff`: such levels exist below any open subgroup.
-/

open scoped New.CyclicStep

open NumberField Matrix Set Valued Module Ideal Subtype

namespace New

variable {E E' n : Type} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
  {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsCyclicStep (E := E) E' μ]

variable (E') in
/-- Some integer `c` of `E'` has trace `t` down to `E` with `t` a unit at every place of `E`
outside `W` and its conjugate: `E' / E` is tamely ramified outside `W ∪ W̄`. -/
def HasTraceUnitOff (W : Set (FinPlace E)) : Prop :=
  ∃ (c : 𝓞 E') (t : 𝓞 E), Algebra.trace E E' (c : E') = (t : E) ∧
    ∀ w : FinPlace E, w ∉ W.conjClosure → t ∉ w.asIdeal

omit [NumberField E'] [IsCMField E'] in
/-- An integer of trace `1` has trace a unit everywhere. -/
lemma hasTraceUnitOff_of_trace_eq_one (h : ∃ c : 𝓞 E', Algebra.trace E E' c = 1)
    (W : Set (FinPlace E)) : HasTraceUnitOff E' W := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, 1, by simpa using hc, fun w _ h_mem ↦ w.isPrime.ne_top ((eq_top_iff_one _).2 h_mem)⟩

omit [NumberField E'] [IsCMField E'] in
/-- The trace of `1` is the degree, so it is a unit outside `W ∪ W̄` as soon as `W` contains the
places of `E` that divide the degree `[E' : E]`. For a cyclic step of prime degree `p` this is: `W`
contains the places above `p`. -/
lemma hasTraceUnitOff_of_finrank {W : Set (FinPlace E)}
    (hW : ∀ w : FinPlace E, ((finrank E E' : ℕ) : 𝓞 E) ∈ w.asIdeal → w ∈ W.conjClosure) :
    HasTraceUnitOff E' W :=
  ⟨1, (finrank E E' : ℕ), by simpa using Algebra.trace_algebraMap (R := E) (S := E') (1 : E),
    fun w hw h_mem ↦ hw (hW w h_mem)⟩

variable (σ) in
/-- Let `m` be an integral adele fixed by `star` and `σ`, with an inverse `k` fixed by `σ`. Suppose
that every prime ideal of the integral adeles modulo which some `σ ^ i`, `0 < i < [E' : E]`, is the
identity contains `e * m` for every `e`, that `μ` kills the norms of the unit ideles congruent to
`1` modulo `m`, and that some integral adele has trace `1` at the places above `S`. Then the
principal congruence level of `m` above `S` is a matching level. -/
lemma isMatchingLevel_congruenceLevel_of_trace {m : Ô E'} {k : 𝔸f E'} (hmk : m * k = 1)
    (hm_star : star m = m) (hk_fixed : adeleMap (σ : E' →+* E') k = k)
    (hm_fixed : intAdeleMap σ m = m)
    (h_inertia : ∀ e : Ô E', ∀ i ∈ Set.Ioo 0 (finrank E E'), ∀ (P : Ideal (Ô E')) [P.IsPrime],
      (∀ x : Ô E', (intAdeleMap σ ^ i) x - x ∈ P) → e * m ∈ P)
    (h_idele : ∀ y ∈ Ô E', ∀ d ∈ idelesUnitOff ∅,
      d.val - (m : 𝔸f E') * y = 1 → d ∈ kerCompNorm E' μ)
    (S : Set (FinPlace E))
    (h_trace : ∃ a : Ô E', (⟨idem (placesAbove E' S), idem_mem_Ô _⟩ : Ô E') *
      ∑ i ∈ Finset.range (finrank E E'), (intAdeleMap σ ^ i) a =
        ⟨idem (placesAbove E' S), idem_mem_Ô _⟩) :
    IsMatchingLevel σ μ S (localLevel n (placesAbove E' S) (congruenceLevel n k)) := by
  -- As in `isMatchingLevel_congruenceLevel`, with the congruence lemma on the corner of the
  -- idempotent `e` of the places above `S`.
  let L : Subgroup (Gf E' n) := localLevel n (placesAbove E' S) (congruenceLevel n k)
  have mem_L_iff_entries (g : Gf E' n) :
      g ∈ L ↔ ∀ i j : n, idem (placesAbove E' S) * k * (g.val.val - 1) i j ∈ Ô E' :=
    mem_localLevel_congruenceLevel hmk S g
  have h_stable (g : Gf E' n) : galoisGf σ g ∈ L ↔ g ∈ L :=
    galoisGf_mem_localLevel_congruenceLevel_iff hmk hk_fixed S g
  have h_open : L.IsOpen := by
    show IsOpen {g : Gf E' n | g ∈ L}
    simp only [mem_L_iff_entries]
    exact isOpen_Ô.matrix.preimage_of_continuous
  have mem_L_iff_lift (g : Gf E' n) : g ∈ L ↔ ∃ Y : Matrix n n (Ô E'),
      Y.map (Ô E').subtype = (idem (placesAbove E' S) * k) • (g.val.val - 1) := by
    rw [mem_L_iff_entries g]
    refine ⟨fun h_int ↦ ⟨fun i j ↦ ⟨_, h_int i j⟩, rfl⟩, fun ⟨Y, hY⟩ i j ↦ ?_⟩
    exact mem_of_eq_of_mem (congr_fun₂ hY i j).symm (Y i j).prop
  let e : Ô E' := ⟨idem (placesAbove E' S), idem_mem_Ô _⟩
  have he_fixed : intAdeleMap σ e = e :=
    Subtype.ext (by simp [e, intAdeleMap, adeleMap_idem_placesAbove])
  have he_star : star e = e := Subtype.ext (by simp [e, star_idem, preimage])
  have he_idem : e * e = e := Subtype.ext (by simp [e, idem_mul_self])
  have hem_star : star (e * m) = e * m := by rw [star_mul', he_star, hm_star]
  have hem_mul_ek : (e * m).val * (e * k) = e := by
    rw [MulMemClass.coe_mul, mul_mul_mul_comm]
    simp [e, hmk, idem_mul_self]
  have he_mul_ek : (e : 𝔸f E') * (e * k) = e * k := by simp [e, ← mul_assoc, idem_mul_self]
  have h_mem_ker (y y' : Ô E') (h_inv : (1 + (m * y).val) * (1 + (m * y').val) = 1) :
      .mkOfMulEqOne _ _ h_inv ∈ kerCompNorm E' μ := by
    have h_unit : Units.mkOfMulEqOne _ _ h_inv ∈ idelesUnitOff (∅ : Set (FinPlace E')) :=
      idelesUnitOff_empty.ge ((Submonoid.mem_units_iff ..).2
        ⟨(1 + m * y).prop, (1 + m * y').prop⟩)
    exact h_idele y y.prop _ h_unit (add_sub_cancel_right _ _)
  have h_pow : intAdeleMap (σ : E' →+* E') ^ finrank E E' = 1 := by
    ext y
    simp [adeleMap_pow_finrank_eq_one]
  obtain ⟨c, hc_fixed, hc_unit⟩ := exists_intAdeleMap_eq_isUnit_sub_star σ
  have h_star_comm (x : Ô E') :
      intAdeleMap (σ : E' →+* E') (star x) = star (intAdeleMap (σ : E' →+* E') x) :=
    Subtype.ext (adeleMap_star _ x.val)
  have h_starModule : StarModule (Ô E') (𝔸f E') := ⟨fun r x ↦ star_mul' r.val x⟩
  have h_algebraMap (x : Ô E') : algebraMap (Ô E') (𝔸f E') (intAdeleMap σ x) =
      adeleMap (σ : E' →+* E') (algebraMap (Ô E') (𝔸f E') x) := by
    simp [intAdeleMap, Algebra.algebraMap_ofSubring]
  obtain ⟨h_split, h_pair⟩ :=
    cocyclesSplit_and_isMatchingPair_of_congruence_of_corner (M := m) (v := e * k) e e
      isProfiniteRing_intAdeles he_idem he_star he_fixed he_idem h_pow finrank_pos h_trace
      hc_fixed hc_unit hem_star (by rw [map_mul, he_fixed, hm_fixed]) (h_inertia e) h_star_comm
      h_starModule isIntegrallyClosedIn_Ô (adeleMap_star σ) rfl (fun g ↦ (h_stable g).2)
      h_algebraMap hem_mul_ek he_mul_ek mem_L_iff_lift h_mem_ker
  exact
    { isOpen := h_open
      galoisGf_mem_iff := h_stable
      cocyclesSplit := h_split
      isMatchingPairAbove_indicator := h_pair }

include hσ hμ in
/-- If some integer of `E'` has trace a unit outside `W ∪ W̄`, then for every set `S` of places
disjoint from `W ∪ W̄` some integral adele of `E'` has trace `1` at the places above `S`. -/
lemma exists_trace_above_of_hasTraceUnitOff {W S : Set (FinPlace E)} (hW : HasTraceUnitOff E' W)
    (hS : Disjoint S W.conjClosure) :
    ∃ a : Ô E', (⟨idem (placesAbove E' S), idem_mem_Ô _⟩ : Ô E') *
      ∑ i ∈ Finset.range (finrank E E'), (intAdeleMap σ ^ i) a =
        ⟨idem (placesAbove E' S), idem_mem_Ô _⟩ := by
  obtain ⟨c, t, hct, ht⟩ := hW
  -- At a place above `S` the trace `t` is a unit.
  have ht_unit (u : FinPlace E') (hu : u ∈ placesAbove E' S) : t ∉ (u.below E).asIdeal := by
    refine ht _ fun h_mem ↦ ?_
    rcases hu with hu | hu
    · exact hS.le_bot ⟨hu, h_mem⟩
    · refine hS.le_bot ⟨hu, ?_⟩
      rcases h_mem with h | h
      · exact .inr (by simpa using h)
      · exact .inl h
  by_cases h_ne : (placesAbove E' S).Nonempty
  swap
  · -- no place above `S`: the idempotent is `0`
    have h_zero : (⟨idem (placesAbove E' S), idem_mem_Ô _⟩ : Ô E') = 0 :=
      Subtype.ext (by ext1 u; simp [show u ∉ placesAbove E' S from fun hu ↦ h_ne ⟨u, hu⟩])
    exact ⟨0, by rw [h_zero, zero_mul]⟩
  obtain ⟨u₀, hu₀⟩ := h_ne
  have ht_ne : (t : E) ≠ 0 := fun h ↦ ht_unit u₀ hu₀ (by
    rw [RingOfIntegers.coe_eq_zero_iff.mp h]; exact zero_mem _)
  -- `x = c / t` has trace `1`, and is integral at the places above `S`.
  let x : E' := (c : E') * (algebraMap E E' (t : E))⁻¹
  have hx_trace : ∑ τ : Gal(E'/E), τ x = 1 := by
    have h_smul : x = (t : E)⁻¹ • (c : E') := by
      rw [Algebra.smul_def, map_inv₀, mul_comm]
    rw [← trace_eq_sum_automorphisms, h_smul, map_smul, hct, smul_eq_mul, inv_mul_cancel₀ ht_ne,
      map_one]
  let a₀ : 𝔸f E' := idem (placesAbove E' S) * algebraMap E' (𝔸f E') x
  have ha₀ : a₀ ∈ Ô E' := by
    refine mem_Ô.2 fun u ↦ ?_
    by_cases hu : u ∈ placesAbove E' S
    · have h_t : v (algebraMap E' (LocField u) (algebraMap E E' (t : E))) = 1 :=
        v_algebraMap_eq_one (x := algebraMap (𝓞 E) (𝓞 E') t) (ht_unit u hu)
      have h_c : v (algebraMap E' (LocField u) (c : E')) ≤ 1 := by
        rw [v_algebraMap_eq_intValuation]
        exact u.intValuation_le_one c
      show v (idem (placesAbove E' S) u * algebraMap E' (LocField u) x) ≤ 1
      simpa [idem_apply, hu, x, h_t] using h_c
    · show v (idem (placesAbove E' S) u * algebraMap E' (LocField u) x) ≤ 1
      simp [hu]
  have h_pow : Function.Bijective fun j : Fin (finrank E E') ↦ σ ^ j.val :=
    bijective_pow_of_ne_one_of_prime_finrank hσ
  refine ⟨⟨a₀, ha₀⟩, Subtype.ext ?_⟩
  have h_sum : ((∑ i ∈ Finset.range (finrank E E'), (intAdeleMap σ ^ i) ⟨a₀, ha₀⟩ : Ô E') : 𝔸f E') =
      idem (placesAbove E' S) := by
    have h_term (i : ℕ) : (((intAdeleMap σ ^ i) ⟨a₀, ha₀⟩ : Ô E') : 𝔸f E') =
        idem (placesAbove E' S) * algebraMap E' (𝔸f E') ((σ ^ i) x) := by
      simp [a₀, adeleMap_gal_pow, adeleMap_idem_placesAbove]
    change (Ô E').subtype (∑ i ∈ Finset.range (finrank E E'), (intAdeleMap σ ^ i) ⟨a₀, ha₀⟩) = _
    rw [map_sum]
    simp only [Subring.coe_subtype, h_term, ← Finset.mul_sum, ← map_sum]
    have h_global : ∑ i ∈ Finset.range (finrank E E'), (σ ^ i) x = 1 := by
      rw [← hx_trace, ← h_pow.sum_comp, Finset.sum_range]
    rw [h_global, map_one, mul_one]
  rw [MulMemClass.coe_mul, h_sum]
  exact idem_mul_self _

variable (σ μ) in
/-- The local levels `K u` over `E'` form a base change level below the subgroup `H` of the finite
adelic unitary group over `E`, away from the set `W` of places of `E`: the conditions of
`New.IsBaseChangeLevel`, with matching asked only above the sets of places disjoint from
`W ∪ W̄`. -/
structure IsBaseChangeLevelOff (W : Set (FinPlace E)) (H : Subgroup (Gf E n))
    (K : (u : FinPlace E') → Subgroup (GL n (LocField u))) : Prop where
  /-- Each `K u` lies in `GL_n(O_u)`. -/
  le_localIntGL (u : FinPlace E') : K u ≤ localIntGL n u
  /-- The group cut out by `K` above a set `S` disjoint from `W ∪ W̄`, and its conjugates, is a
  matching level. -/
  isMatchingLevel (S : Set (FinPlace E)) (hS : Disjoint S W.conjClosure) :
    IsMatchingLevel σ μ S (localLevel n (placesAbove E' S) K)
  /-- The elements over `E` that lie in `K u` at every `u` lie in `H`. -/
  comap_le : (localLevel n univ K).comap baseChangeGf ≤ H
  /-- `K u = GL_n(O_u)` at the places `u` above an unramified place `w` and its conjugate, when
  `H` contains the integral points supported at `w` and its conjugate (`maxCompactAt n w`). -/
  eq_localIntGL (w : FinPlace E) (hw : IsStepUnramifiedAt E' μ w) (hH : maxCompactAt n w ≤ H)
    (u : FinPlace E') (hu : u ∈ placesAbove E' {w}) : K u = localIntGL n u

include hσ hμ in
/-- Let `E'/E` be a cyclic step with character `μ` (`IsCyclicStep`) in which some integer has trace
a unit outside `W ∪ W̄`. Let `σ ≠ 1` in `Gal(E'/E)` and let `H` be an open subgroup of the finite
adelic unitary group over `E`. Then some family `K` of subgroups `K u` of `GL n` over the
completions `E'_u` is a base change level below `H` away from `W`
(`IsBaseChangeLevelOff σ μ W H K`). -/
lemma exists_isBaseChangeLevelOff {W : Set (FinPlace E)} (hW : HasTraceUnitOff E' W)
    {H : Subgroup (Gf E n)} (hH : H.IsOpen) :
    ∃ K : (u : FinPlace E') → Subgroup (GL n (LocField u)), IsBaseChangeLevelOff σ μ W H K := by
  -- The levels are those of `exists_isBaseChangeLevel`: with `A` the places of `E'` above the
  -- unramified places off a finite set, `K u` is the principal congruence subgroup of the adele
  -- `m` that is `1` on `A` and a sufficiently divisible integer `N * C` off `A`.
  obtain ⟨C, hC, h_inertia⟩ := exists_forall_mem_of_forall_pow_sub_mem (hμ := hμ) hσ
  obtain ⟨S₀, hS₀_good, hS₀_le⟩ := exists_inf_trivialOn_le hH
  let A : Set (FinPlace E') := placesAbove E' {w | IsStepUnramifiedAt E' μ w ∧ w ∉ conjClosure S₀}
  have hA_unram (u : FinPlace E') (hu : u ∈ A) : IsStepUnramifiedPlace μ u :=
    isStepUnramifiedPlace_of_mem_placesAbove
      (fun w (hw : IsStepUnramifiedAt E' μ w ∧ w ∉ conjClosure S₀) ↦ hw.left) hu
  have hA_off (u : FinPlace E') (hu : u ∈ A) : u.below E ∉ (S₀ : Set (FinPlace E)) := by
    rcases hu with ⟨-, h_notMem⟩ | ⟨-, h_notMem⟩
    · exact fun hS₀ ↦ h_notMem (.inl hS₀)
    · exact fun hS₀ ↦ h_notMem (.inr (by simpa using hS₀))
  obtain ⟨N, hN, h_small⟩ := mem_nhds_zero_finAdele_iff.1
    ((eventually_mem_kerCompNorm hA_unram).and
      (eventually_mem_of_baseChangeGf_congr hH hS₀_le hA_off))
  obtain ⟨h_idele, h_group⟩ := h_small C (by simp)
  let m : Ô E' := N * C + ⟨idem A, idem_mem_Ô A⟩ * (1 - N * C)
  have hm : adeleOneOn A (N * C) = m := by simp [adeleOneOn, m]
  rw [hm] at h_idele h_group
  let k : 𝔸f E' := adeleOneOn A (algebraMap E' (𝔸f E') (N * C)⁻¹)
  have hmk : m * k = 1 := by
    rw [← hm]
    refine adeleOneOn_mul_adeleOneOn_of_mul_eq_one A ?_
    have h_ne : (N * C : E') ≠ 0 := by positivity
    simpa only [map_mul, map_natCast, map_one] using
      congrArg (algebraMap E' (𝔸f E')) (mul_inv_cancel₀ h_ne)
  have hm_star : star m = m := Subtype.ext (by simp [m, A, star_idem, preimage])
  have hk_fixed : adeleMap (σ : E' →+* E') k = k := by
    simp [k, A, adeleOneOn, adeleMap_idem_placesAbove]
  have hm_fixed : intAdeleMap σ m = m :=
    Subtype.ext (by simp [m, A, intAdeleMap, adeleMap_idem_placesAbove])
  -- No inertia at the primes that do not contain `e * m`: a totally ramified place is off `A`,
  -- so `m = N * C` there, which vanishes modulo a place dividing `C`.
  have h_inertia_m (e : Ô E') : ∀ i ∈ Set.Ioo 0 (finrank E E'), ∀ (P : Ideal (Ô E')) [P.IsPrime],
      (∀ x : Ô E', (intAdeleMap σ ^ i) x - x ∈ P) → e * m ∈ P := by
    refine h_inertia (e * m) fun u hCu h_inert ↦ ?_
    have huA : u ∉ A := fun hu ↦
      (hA_unram u hu).exists_notMem_inertia.elim fun τ hτ ↦ hτ (h_inert τ)
    have hC_red : (C : ResField u) = 0 := by simpa using algebraMap_ResField_eq_zero.2 hCu
    simp [m, hC_red, huA]
  refine ⟨congruenceLevel n k,
    { le_localIntGL := fun u g hg ↦ (mem_congruenceLevel.1 hg).left
      isMatchingLevel := fun S hS ↦ isMatchingLevel_congruenceLevel_of_trace σ hmk hm_star hk_fixed
        hm_fixed h_inertia_m h_idele S (exists_trace_above_of_hasTraceUnitOff hσ hW hS)
      comap_le := comap_localLevel_congruenceLevel_le hmk h_group
      eq_localIntGL := fun w h_unram hH_max u hu ↦ ?_ }⟩
  have hw_good : {w} ⊆ {w | IsStepUnramifiedAt E' μ w ∧ w ∉ conjClosure S₀} :=
    singleton_subset_iff.2 ⟨h_unram, not_or.2 (hS₀_good w hH_max)⟩
  have huA : u ∈ A := hu.imp (fun h ↦ hw_good h) fun h ↦ hw_good h
  exact congruenceLevel_adeleOneOn_eq_localIntGL_of_mem _ huA

omit [NumberField E'] [IsCMField E'] in
/-- If the places of `E'` above `T ∪ T̄` avoid those above `Z ∪ Z̄`, then `T` is disjoint from
`Z ∪ Z̄`: every place of `E` has a place of `E'` above it. -/
lemma disjoint_conjClosure_of_placesAbove_subset_compl {T Z : Set (FinPlace E)}
    (h : placesAbove E' T ⊆ (placesAbove E' Z)ᶜ) : Disjoint T Z.conjClosure := by
  refine Set.disjoint_left.2 fun w hT hZ ↦ ?_
  obtain ⟨u, rfl⟩ := FinPlace.comap_surjective (algebraMap E E') w
  exact h (show u ∈ placesAbove E' T from .inl hT) hZ

end New
