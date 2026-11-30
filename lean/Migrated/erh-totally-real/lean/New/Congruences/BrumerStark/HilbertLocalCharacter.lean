import New.Congruences.BrumerStark.HilbertCyclotomicInertia

/-! # Finite ramification of rank-one Hilbert characters away from p

The residue-characteristic powers of a local unit approach one after a
finite residue-field power. On a small p-adic ball, prime-to-p powers
preserve the distance from one. Their comparison kills the local image.
-/

open NumberField New IsDedekindDomain Filter Topology
open scoped NumberField

namespace ERH.DKRibet

variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]

private theorem norm_pow_sub_le {K : Type} [NormedField K] [IsUltrametricDist K] {y : K} (hy : ‖y - 1‖ ≤ 1) (m : ℕ) :
    ‖y ^ m - 1‖ ≤ ‖y - 1‖ := by
  have h1 : ‖y‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (y - 1) 1
    rw [sub_add_cancel, norm_one] at this; exact this.trans (max_le hy le_rfl)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show y ^ (m + 1) - 1 = y * (y ^ m - 1) + (y - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans ih
private theorem norm_geom_sub_le {K : Type} [NormedField K] [IsUltrametricDist K] {y : K} (hy : ‖y - 1‖ ≤ 1) (m : ℕ) :
    ‖(∑ i ∈ Finset.range m, y ^ i) - m‖ ≤ ‖y - 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (norm_pow_sub_le hy m))
private theorem norm_pow_sub_eq {K : Type} [NormedField K] [IsUltrametricDist K] {y : K} (hy : ‖y - 1‖ ≤ 1) {m : ℕ}
    (hm : ‖y - 1‖ < ‖(m : K)‖) : ‖y ^ m - 1‖ = ‖(m : K)‖ * ‖y - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  congr 1
  have h := (norm_geom_sub_le hy m).trans_lt hm
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this
private theorem norm_nat (m : ℕ) : ‖((m : ℕ) : PadicAlgCl l)‖ = ‖((m : ℕ) : ℚ_[l])‖ := by
  rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l)), PadicAlgCl.norm_extends]
private theorem norm_l_le : ‖((l : ℕ) : PadicAlgCl l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ l
private theorem norm_coprime {m : ℕ} (hm : m.Coprime l) : ‖((m : ℕ) : PadicAlgCl l)‖ = 1 := by
  rw [norm_nat]; exact Padic.norm_natCast_eq_one_iff.mpr hm.symm
/-- The open ball of radius `‖p‖` about one contains only the trivial torsion unit. -/
theorem hilbert_torsion_eq_one_of_near {k : ℕ} (hk : 0 < k) : ∀ y : PadicAlgCl l, ‖y - 1‖ < ‖((l : ℕ) : PadicAlgCl l)‖ → y ^ k = 1 → y = 1 := by
  induction k using Nat.recOnMul with
  | zero => exact absurd hk (lt_irrefl 0)
  | one => intro y _ h; simpa using h
  | prime p hp =>
    intro y hy h
    have hl : ‖((l : ℕ) : PadicAlgCl l)‖ ≤ ‖((p : ℕ) : PadicAlgCl l)‖ := by
      by_cases e : p = l
      · rw [e]
      · rw [norm_coprime ((Nat.coprime_primes hp Fact.out).2 e)]
        exact norm_l_le
    have := norm_pow_sub_eq (hy.le.trans norm_l_le) (hy.trans_le hl)
    rw [h, sub_self, norm_zero, eq_comm, mul_eq_zero] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 (this.resolve_left ((norm_nonneg _).trans_lt (hy.trans_le hl)).ne'))
  | mul a b iha ihb =>
    intro y hy h
    rw [pow_mul] at h
    exact iha (Nat.pos_of_mul_pos_right hk) y hy
      (ihb (Nat.pos_of_mul_pos_left hk) _ ((norm_pow_sub_le (hy.le.trans norm_l_le) a).trans_lt hy) h)
private theorem tendsto_pow_pow {K : Type} [NormedField K] [IsUltrametricDist K] {z : K} (hz : ‖z - 1‖ < 1) {p : ℕ}
    (hp : ‖(p : K)‖ < 1) : Tendsto (fun n : ℕ => z ^ p ^ n) atTop (𝓝 1) := by
  let c := max ‖z - 1‖ ‖(p : K)‖
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (le_max_left _ _)
  have key : ∀ n : ℕ, ‖z ^ p ^ n - 1‖ ≤ c ^ n := fun n => by
    induction n with
    | zero => simpa using hz.le
    | succ n ih =>
      have h1 := norm_pow_sub_le hz.le (p ^ n)
      have h2 := norm_geom_sub_le (h1.trans hz.le) p
      have h3 := IsUltrametricDist.norm_add_le_max ((∑ i ∈ Finset.range p, (z ^ p ^ n) ^ i) - p) (p : K)
      rw [sub_add_cancel] at h3
      rw [pow_succ, pow_mul, ← geom_sum_mul, norm_mul, pow_succ']
      exact mul_le_mul (h3.trans (max_le_max (h2.trans h1) le_rfl)) ih (norm_nonneg _) hc0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) key (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 (max_lt hz hp))
private theorem unit_pow {v : FinPlace E} {p : ℕ} (hp : ((p : ℕ) : 𝓞 E) ∈ v.asIdeal)
    {x : (v.adicCompletion E)ˣ} (hx : Valued.v x.val = 1) :
    ∃ M : ℕ, 0 < M ∧ Tendsto (fun n : ℕ => (x ^ M) ^ p ^ n) atTop (𝓝 1) := by
  have hlt : Valued.v ((p : ℕ) : v.adicCompletion E) < 1 := by
    have h : Valued.v (((algebraMap (𝓞 E) E (p : 𝓞 E) : E)) : v.adicCompletion E) =
        v.valuation E (algebraMap (𝓞 E) E (p : 𝓞 E)) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
    have h2 : v.valuation E (algebraMap (𝓞 E) E (p : 𝓞 E)) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem v _).mpr hp
    rw [← h] at h2
    have e : (((algebraMap (𝓞 E) E (p : 𝓞 E) : E)) : v.adicCompletion E) = ((p : ℕ) : v.adicCompletion E) := by
      rw [map_natCast]; exact map_natCast (algebraMap E (v.adicCompletion E)) p
    rwa [e] at h2
  have hM : ∃ M : ℕ, 0 < M ∧ Valued.v ((x : v.adicCompletion E) ^ M - 1) < 1 := by
    let O := v.adicCompletionIntegers E
    let y : O := ⟨x, hx.le⟩
    have : Finite (IsLocalRing.ResidueField O) := inferInstance
    obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => IsLocalRing.residue O (y ^ n)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm e.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    have h1 : y ^ b - y ^ a ∈ IsLocalRing.maximalIdeal O := Ideal.Quotient.eq.1 e.symm
    have h2 : Valued.v ((x : v.adicCompletion E) ^ b - (x : v.adicCompletion E) ^ a) < 1 :=
      (Valuation.mem_maximalIdeal_iff _ _).1 h1
    have hx' : Valued.v (x : v.adicCompletion E) = 1 := hx
    rwa [show (x : v.adicCompletion E) ^ b - (x : v.adicCompletion E) ^ a =
      (x : v.adicCompletion E) ^ a * ((x : v.adicCompletion E) ^ (b - a) - 1) by
        rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hlt.le, mul_one], map_mul, map_pow, hx', one_pow, one_mul] at h2
  obtain ⟨M, hM0, hM⟩ := hM
  refine ⟨M, hM0, ?_⟩
  rw [Units.isEmbedding_val₀.tendsto_nhds_iff]
  exact tendsto_pow_pow (K := v.adicCompletion E) (Valued.toNormedField.norm_lt_one_iff.2 hM)
    (Valued.toNormedField.norm_lt_one_iff.2 hlt)
/-- At residue characteristic different from `l`, a continuous local character
that reads a unit inside the small torsion-free ball reads that unit as one. -/
theorem hilbert_local_character_away {v : FinPlace E} (hv : ((l : ℕ) : 𝓞 E) ∉ v.asIdeal)
    (φ : (v.adicCompletion E)ˣ →* (PadicAlgCl l)ˣ) (hφ : Continuous φ) {x : (v.adicCompletion E)ˣ} (hx : Valued.v x.val = 1)
    (h : ‖((φ x : (PadicAlgCl l)ˣ) : PadicAlgCl l) - 1‖ < ‖((l : ℕ) : PadicAlgCl l)‖) : φ x = 1 := by
  have hl : l.Prime := Fact.out
  have hN : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  obtain ⟨a, p, hp, hNM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN l hl.ne_one
  have hmem : ((p : ℕ) : 𝓞 E) ∈ v.asIdeal := by
    have h := Ideal.absNorm_mem v.asIdeal
    rw [hNM, Nat.cast_mul, Nat.cast_pow] at h
    exact (v.isPrime.mem_or_mem h).resolve_left fun h' => hv (v.isPrime.mem_of_pow_mem a h')
  obtain ⟨M, hM, ht⟩ := unit_pow hmem hx
  have h1 := (norm_pow_sub_le (h.le.trans norm_l_le) M).trans_lt h
  have h2 : ∀ n : ℕ, ‖((φ ((x ^ M) ^ p ^ n) : (PadicAlgCl l)ˣ) : PadicAlgCl l) - 1‖ = ‖((φ x : (PadicAlgCl l)ˣ) : PadicAlgCl l) ^ M - 1‖ := fun n => by
    have hc := norm_coprime (l := l) (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hl).mpr hp).symm)
    rw [map_pow, map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      norm_pow_sub_eq (h1.le.trans norm_l_le) (by rw [hc]; exact h1.trans_le norm_l_le), hc, one_mul]
  have h3 := ((((Units.continuous_val.comp hφ).tendsto 1).comp ht).sub_const 1).norm
  simp only [Function.comp_def, h2, map_one, Units.val_one, sub_self, norm_zero] at h3
  exact Units.ext (hilbert_torsion_eq_one_of_near hM _ h (sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h3))))

set_option maxHeartbeats 100000

private theorem continuous_hilbert_locIdele (v : FinPlace E) : Continuous (locIdele v) := by
  unfold locIdele unitsMapNonUnital
  apply Continuous.units_map
  exact continuous_const.add ((continuous_singleAdele v).comp (continuous_id.sub continuous_const))

/-- The prime-to-p contribution has open kernel automatically. At the places
above p it suffices that the corrected character takes local units to torsion.
The finite-coordinate argument works for the whole restricted product. -/
theorem hilbert_idelic_character_open_kernel (Q : (𝔸f E)ˣ →* (PadicAlgCl l)ˣ) (hQ : Continuous Q)
    (above : ∀ v : FinPlace E, (l : 𝓞 E) ∈ v.asIdeal → ∀ u : (LocField v)ˣ,
      Valued.v u.val = 1 → IsOfFinOrder (Q (locIdele v u))) : Q.ker.IsOpen := by
  classical
  let V : Set (𝔸f E)ˣ := {x | ‖(Q x : PadicAlgCl l) - 1‖ < ‖(l : PadicAlgCl l)‖}
  have hV : IsOpen V := isOpen_lt (((Units.continuous_val.comp hQ).sub continuous_const).norm) continuous_const
  have h1 : (1 : (𝔸f E)ˣ) ∈ V := by
    simp [V, Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime l).ne_zero]
  obtain ⟨T, hT⟩ := exists_finset_cover_mulSupport_ideleAt hV h1
  have finiteNear : ∀ᶠ y in 𝓝 (1 : (𝔸f E)ˣ), ∀ v ∈ T, locIdele v (ideleAt v y) ∈ V := by
    apply T.eventually_all.mpr
    intro v _
    exact ((continuous_hilbert_locIdele v).comp (continuous_ideleAt v)).continuousAt
      (hV.mem_nhds (by simpa using h1))
  apply Q.ker.isOpen_of_mem_nhds (g := 1)
  filter_upwards [finiteNear, (isOpen_idelesUnitOff (K := E) ∅).mem_nhds (one_mem _)] with y hnear hu
  apply mem_of_locIdele_mem (isClosed_singleton.preimage hQ)
  intro v
  have hunit : Valued.v ((ideleAt v y : (LocField v)ˣ) : LocField v) = 1 := mem_idelesUnitOff.mp hu v (Set.notMem_empty _)
  have close : locIdele v (ideleAt v y) ∈ V := by
    by_cases hv : v ∈ T
    · exact hnear v hv
    · by_contra hnot
      have H := @hT (locIdele v (ideleAt v y)) ⟨locIdele_mem_idelesUnitOff hunit, hnot⟩
      simp only [Set.mem_iUnion, Set.mem_compl_iff] at H
      obtain ⟨w, hw, hne⟩ := H
      exact hne (ideleAt_locIdele_of_ne (ne_of_mem_of_not_mem hw hv) _)
  change Q (locIdele v (ideleAt v y)) = 1
  by_cases hvl : (l : 𝓞 E) ∈ v.asIdeal
  · obtain ⟨k, hk, hk1⟩ := (above v hvl _ hunit).exists_pow_eq_one
    exact Units.ext (hilbert_torsion_eq_one_of_near hk _ close (congrArg Units.val hk1))
  · exact hilbert_local_character_away hvl (Q.comp (locIdele v)) (hQ.comp (continuous_hilbert_locIdele v)) hunit close

end ERH.DKRibet
