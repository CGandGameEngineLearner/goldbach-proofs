import Lib.GroupScheme.Cubical.FiveCopy
import New.Derivatives.Divisibility.AuxPrimeCartierBlocks
import New.Derivatives.Divisibility.AuxPrimeDieudonne
import New.Derivatives.Divisibility.AuxPrimeOriginDisk
import New.Derivatives.Divisibility.AuxPrimeCanonicalBlocks
import New.Derivatives.Divisibility.AuxPrimeUnramifiedCartier
import New.Derivatives.Divisibility.CMCartier
import New.Derivatives.Divisibility.CMCartierDieudonne
import New.Derivatives.Divisibility.CMCartierFormalGroup
import New.Derivatives.Divisibility.CMCartierMarkedStage
import New.Derivatives.Divisibility.CubicalMultiplication
import New.Derivatives.Divisibility.PatternCountObjects
import New.Derivatives.Vacuum.ConjugateHostEndpoint

/-! # Auxiliary-prime approximation on the unramified rows

The self-conjugate places and conjugate pairs index the unramified rows. A unit
in the prime field lifts to a sum of two squares at every prime-power precision.
One totally real integer approximates the unramified projector at every embedding
of the CM field. These supply the arithmetic inputs for the unramified similitude
comparison of the signed theta section.
-/

noncomputable section

open New New.Raynaud New.CarryWeight NumberField MvPowerSeries Filter Topology Finset
open ERH.AuxPrimeMarked
open scoped Classical MvPowerSeries.WithPiTopology

namespace ERH.AuxPrimeUnramifiedFormalGroup

/-! ## Section 1: Unramified Places, `unramTorusWord`, & `unramSimilitudeTorus` -/

section UnramTorusWord

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (s : ℕ) [PadicPlace P.d]

/-- The integral element `P.rE s ∈ 𝓞 (P.E s)` whose square is `-algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ`. -/
abbrev rEInt : 𝓞 (P.E s) := ERH.AuxPrimeDieudonne.rEInt P s

omit [PadicPlace P.d] in
lemma rEInt_coe : ((rEInt P s : 𝓞 (P.E s)) : P.E s) = P.rE s := rfl

omit [PadicPlace P.d] in
lemma rEInt_sq : rEInt P s ^ 2 = -algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ :=
  ERH.AuxPrimeDieudonne.rEInt_sq P s

lemma rEInt_mem_placeOfEmb_iff (φ : P.E s →+* ℂ) :
    rEInt P s ∈ (placeOfEmb (ιₚ.comp φ)).asIdeal ↔ ‖ιₚ (φ (P.rE s))‖ < 1 :=
  ERH.AuxPrimeDieudonne.rEInt_mem_placeOfEmb_iff P s φ

omit [PadicPlace P.d] in
lemma rEInt_mem_star_iff (w : FinPlace (P.E s)) :
    rEInt P s ∈ (star w).asIdeal ↔ rEInt P s ∈ w.asIdeal := by
  have hstar : star (rEInt P s) = -rEInt P s := by
    apply Subtype.ext
    change star (algebraMap P.F (P.E s) P.rF) = -(algebraMap P.F (P.E s) P.rF)
    rw [← New.map_star_CM (algebraMap P.F (P.E s)) P.rF, P.star_rF, map_neg]
  rw [mem_star_place, hstar, neg_mem_iff]

/-- Self-conjugate unramified finite places of `P.E s` above `P.d` (`rEInt P s ∉ w`, `star w = w`). -/
abbrev UnramInertPlace : Type :=
  {w : FinPlace (P.E s) // (P.d : 𝓞 (P.E s)) ∈ w.asIdeal ∧ rEInt P s ∉ w.asIdeal ∧ star w = w}

private abbrev UnramSplitPlace : Type :=
  {w : FinPlace (P.E s) // (P.d : 𝓞 (P.E s)) ∈ w.asIdeal ∧ rEInt P s ∉ w.asIdeal ∧ star w ≠ w}

private def unramSplitPairSetoid : Setoid (UnramSplitPlace P s) where
  r w₁ w₂ := w₁.1 = w₂.1 ∨ w₁.1 = star w₂.1
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
        (fun h1 ↦ Or.inr (by rw [h1, star_star]))
      trans := fun h₁₂ h₂₃ ↦ by
        rcases h₁₂ with h1 | h1 <;> rcases h₂₃ with h2 | h2
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (h1.trans h2)
        · exact Or.inr (h1.trans (congrArg star h2))
        · exact Or.inl (by rw [h1, h2, star_star]) }

/-- Unordered conjugate pairs `{w, star w}` of unramified split finite places of `P.E s` above `P.d`. -/
def UnramSplitPair : Type :=
  Quotient (unramSplitPairSetoid P s)

/-- Canonical representative finite place `w` of an unramified split pair `j : UnramSplitPair P s`. -/
def unramSplitPairRep {P : Parameters k} {s : ℕ} (j : UnramSplitPair P s) : FinPlace (P.E s) :=
  (Quotient.out j).1

lemma unramSplitPairRep_mem {P : Parameters k} {s : ℕ} (j : UnramSplitPair P s) :
    (P.d : 𝓞 (P.E s)) ∈ (unramSplitPairRep j).asIdeal :=
  (Quotient.out j).2.1

lemma unramSplitPairRep_notMem_rE {P : Parameters k} {s : ℕ} (j : UnramSplitPair P s) :
    rEInt P s ∉ (unramSplitPairRep j).asIdeal :=
  (Quotient.out j).2.2.1

lemma unramSplitPairRep_star_ne {P : Parameters k} {s : ℕ} (j : UnramSplitPair P s) :
    star (unramSplitPairRep j) ≠ unramSplitPairRep j :=
  (Quotient.out j).2.2.2

instance instFintypeUnramInertPlace : Fintype (UnramInertPlace P s) :=
  Fintype.ofEquiv
    {w : finPlacesAbove (P.E s) P.d // rEInt P s ∉ w.1.asIdeal ∧ star w.1 = w.1}
    { toFun := fun w ↦ ⟨w.1.1, (mem_finPlacesAbove_iff P.d_prime).1 w.1.2, w.2.1, w.2.2⟩
      invFun := fun w ↦ ⟨⟨w.1, (mem_finPlacesAbove_iff P.d_prime).2 w.2.1⟩, w.2.2.1, w.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private instance instFintypeUnramSplitPlace : Fintype (UnramSplitPlace P s) :=
  Fintype.ofEquiv
    {w : finPlacesAbove (P.E s) P.d // rEInt P s ∉ w.1.asIdeal ∧ star w.1 ≠ w.1}
    { toFun := fun w ↦ ⟨w.1.1, (mem_finPlacesAbove_iff P.d_prime).1 w.1.2, w.2.1, w.2.2⟩
      invFun := fun w ↦ ⟨⟨w.1, (mem_finPlacesAbove_iff P.d_prime).2 w.2.1⟩, w.2.2.1, w.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instFintypeUnramSplitPair : Fintype (UnramSplitPair P s) :=
  let _ : Fintype (UnramSplitPlace P s) := instFintypeUnramSplitPlace P s
  Quotient.fintype (unramSplitPairSetoid P s)

/-- Residue field of a self-conjugate unramified place above `P.d`. -/
def UnramResFieldInert (i : UnramInertPlace P s) : Type :=
  ResField i.1

/-- Residue field of a split unramified pair representative above `P.d`. -/
def UnramResFieldSplit (j : UnramSplitPair P s) : Type :=
  ResField (unramSplitPairRep j)

instance (i : UnramInertPlace P s) : Field (UnramResFieldInert P s i) :=
  inferInstanceAs (Field (ResField i.1))

instance (j : UnramSplitPair P s) : Field (UnramResFieldSplit P s j) :=
  inferInstanceAs (Field (ResField (unramSplitPairRep j)))

instance (i : UnramInertPlace P s) : Fintype (UnramResFieldInert P s i) :=
  Fintype.ofFinite (ResField i.1)

instance (j : UnramSplitPair P s) : Fintype (UnramResFieldSplit P s j) :=
  Fintype.ofFinite (ResField (unramSplitPairRep j))

instance (i : UnramInertPlace P s) : CharP (UnramResFieldInert P s i) P.d :=
  resField_charP (P.E s) P.d i.2.1

instance (j : UnramSplitPair P s) : CharP (UnramResFieldSplit P s j) P.d :=
  resField_charP (P.E s) P.d (unramSplitPairRep_mem j)

instance (i : UnramInertPlace P s) : Algebra (ZMod P.d) (UnramResFieldInert P s i) :=
  ZMod.algebra (UnramResFieldInert P s i) P.d

instance (j : UnramSplitPair P s) : Algebra (ZMod P.d) (UnramResFieldSplit P s j) :=
  ZMod.algebra (UnramResFieldSplit P s j) P.d

/-! ## Section 2: Two-Norm Similitude Approximation & Unramified `p`-adic Néron–Severi (`hFsim`) -/

section TwoNormSimilitude

/-- **Sum of two squares mod `p ^ N`:** for every odd prime `p`, every `z : (ZMod p)ˣ`,
every `ν : ℕ` with `(ν : ZMod p) = z`, and every `N : ℕ`, there exist `a b : ℤ` such that
`(p ^ N : ℤ) ∣ a ^ 2 + b ^ 2 - ν`. -/
theorem exists_two_sq_mod_prime_pow {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (z : (ZMod p)ˣ) (ν N : ℕ) (hν : (ν : ZMod p) = (z : ZMod p)) :
    ∃ a b : ℤ, ((p ^ N : ℕ) : ℤ) ∣ a ^ 2 + b ^ 2 - (ν : ℤ) := by
  have h_mod_p : ∃ u₀ v₀ : ZMod p, u₀ ^ 2 + v₀ ^ 2 = (z : ZMod p) ∧ u₀ ≠ 0 := by
    obtain ⟨u₀, v₀, hsum⟩ := ZMod.sq_add_sq p (z : ZMod p)
    by_cases hu : u₀ = 0
    · refine ⟨v₀, u₀, by rw [add_comm, hsum], fun hv ↦ z.ne_zero ?_⟩
      rw [← hsum, hu, hv]; simp
    · exact ⟨u₀, v₀, hsum, hu⟩
  obtain ⟨u₀, v₀, huv_sum, hu₀_ne⟩ := h_mod_p
  -- Step 2: Inductive Newton lift in `ℤ` for `a_n^2 + b^2 ≡ ν (mod p^n)` with `(a_n : ZMod p) = u₀`.
  let b : ℤ := (v₀.val : ℤ)
  have h2u_ne : (2 : ZMod p) * u₀ ≠ 0 := by
    refine mul_ne_zero ?_ hu₀_ne
    intro h2
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
    have := Nat.le_of_dvd two_pos h2dvd
    omega
  have h_lift : ∀ n : ℕ, ∃ a : ℤ,
      (a : ZMod p) = u₀ ∧ ((p ^ n : ℕ) : ℤ) ∣ a ^ 2 + b ^ 2 - (ν : ℤ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨(u₀.val : ℤ), by simp, by simp⟩
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · refine ⟨(u₀.val : ℤ), by simp, ?_⟩
        rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp only [b, Int.cast_natCast, ZMod.natCast_zmod_val, hν, huv_sum, sub_self]
      · obtain ⟨a, ha_mod, q, hq⟩ := ih
        let t₀ : ZMod p := -(q : ZMod p) * ((2 : ZMod p) * u₀)⁻¹
        let a' : ℤ := a + ((p ^ n : ℕ) : ℤ) * (t₀.val : ℤ)
        refine ⟨a', ?_, ?_⟩
        · dsimp only [a']
          push_cast
          have hpn0 : ((p : ZMod p) ^ n) = 0 := by
            rw [ZMod.natCast_self, zero_pow hn_pos.ne']
          rw [hpn0, zero_mul, add_zero, ha_mod]
        · have h_lin0 : ((q + 2 * a * (t₀.val : ℤ) : ℤ) : ZMod p) = 0 := by
            push_cast
            rw [ha_mod, ZMod.natCast_zmod_val]
            dsimp only [t₀]
            have hmul : (2 : ZMod p) * u₀ * (-(q : ZMod p) * ((2 : ZMod p) * u₀)⁻¹) = -(q : ZMod p) := by
              rw [mul_left_comm (2 * u₀) (-(q : ZMod p)), mul_inv_cancel₀ h2u_ne, mul_one]
            rw [hmul, add_neg_cancel]
          obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h_lin0
          refine ⟨r + ((p ^ (n - 1) : ℕ) : ℤ) * (t₀.val : ℤ) ^ 2, ?_⟩
          have h_expand : a' ^ 2 + b ^ 2 - (ν : ℤ) =
              ((p ^ n : ℕ) : ℤ) * (q + 2 * a * (t₀.val : ℤ)) +
                ((p ^ n : ℕ) : ℤ) * ((p ^ n : ℕ) : ℤ) * (t₀.val : ℤ) ^ 2 := by
            dsimp only [a']
            linear_combination hq
          have h_pow_split : ((p ^ n : ℕ) : ℤ) = (p : ℤ) * ((p ^ (n - 1) : ℕ) : ℤ) := by
            have : p ^ n = p * p ^ (n - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ, mul_comm]
            exact_mod_cast this
          rw [h_expand, hr]
          push_cast [pow_succ]
          push_cast at h_pow_split
          linear_combination (p : ℤ)^n * (t₀.val : ℤ)^2 * h_pow_split
  obtain ⟨a, -, ha⟩ := h_lift N
  exact ⟨a, b, ha⟩

/-- A single totally real integer approximates the unramified projector at all
embeddings of the CM field, to the prescribed auxiliary-prime precision. -/
theorem exists_unramified_real_projector (P : Parameters k) (s N : ℕ) [PadicPlace P.d] :
    ∃ e : 𝓞 k, ∀ σ : P.E s →+* ℂ,
      ‖ιₚ (σ (algebraMap k (P.E s) (e : k))) -
        (if ‖ιₚ (σ (P.rE s))‖ < 1 then 0 else 1)‖ ≤ ‖(P.d : ℂ_[P.d])‖ ^ N := by
  obtain ⟨_, e, _, ram, unram⟩ := ERH.AuxPrimeOriginDisk.exists_blockIdempotent_at_d P s N
  refine ⟨e, fun σ ↦ ?_⟩
  let j : P.Φ s := InfinitePlace.mk σ
  have base : Φ j (algebraMap k (P.E s) (e : k)) = σ (algebraMap k (P.E s) (e : k)) := by
    rcases InfinitePlace.mk_eq_iff.mp (PlaceEmbedding.mk_Φ j : InfinitePlace.mk (Φ j) = InfinitePlace.mk σ) with h | h
    · rw [h]
    · have hx := RingHom.congr_fun h (algebraMap k (P.E s) (e : k))
      change star (Φ j (algebraMap k (P.E s) (e : k))) = _ at hx
      rwa [← map_star_complex, P.star_algebraMap_k] at hx
  have root : ‖ιₚ (Φ j (P.rE s))‖ = ‖ιₚ (σ (P.rE s))‖ := by
    rcases InfinitePlace.mk_eq_iff.mp (PlaceEmbedding.mk_Φ j : InfinitePlace.mk (Φ j) = InfinitePlace.mk σ) with h | h
    · rw [h]
    · have hx := RingHom.congr_fun h (P.rE s)
      change star (((Φ j).comp (algebraMap P.F (P.E s))) P.rF) = _ at hx
      rw [← map_star_complex, P.star_rF, map_neg] at hx
      rw [← hx, map_neg, norm_neg]
      rfl
  rw [← base, ← root, norm_p_eq_inv]
  split_ifs with hr
  · simpa only [sub_zero] using (ram j hr).2
  · simpa only [map_sub, map_one] using (unram j hr).1

/-- The real projector, extended to the CM field, gives the prescribed precision at
all unramified embeddings and vanishes to the same precision at ramified embeddings. -/
theorem exists_unram_idempotent (N : ℕ) :
    ∃ e_u : 𝓞 (P.E s),
      (∀ σ : P.E s →+* ℂ, ¬‖ιₚ (σ (P.rE s))‖ < 1 →
        ‖ιₚ (σ ((e_u - 1 : 𝓞 (P.E s)) : P.E s))‖ ≤ ‖(P.d : ℂ_[P.d])‖ ^ N) ∧
      (∀ σ : P.E s →+* ℂ, ‖ιₚ (σ (P.rE s))‖ < 1 →
        ‖ιₚ (σ (e_u : P.E s))‖ ≤ ‖(P.d : ℂ_[P.d])‖ ^ N) := by
  obtain ⟨e, bound⟩ := exists_unramified_real_projector P s N
  refine ⟨algebraMap (𝓞 k) (𝓞 (P.E s)) e, fun σ h ↦ ?_, fun σ h ↦ ?_⟩
  · change ‖ιₚ (σ (algebraMap k (P.E s) (e : k) - 1))‖ ≤ _
    simpa only [ite_eq_right h, map_sub, map_one] using bound σ
  · change ‖ιₚ (σ (algebraMap k (P.E s) (e : k)))‖ ≤ _
    simpa only [ite_eq_left h, sub_zero] using bound σ

end TwoNormSimilitude

end UnramTorusWord

/-! ## Section 3: Place-Separated Unramified Restriction & Cubical Multiplication (`hFmul`) -/

section UnramifiedFormalGroupMul

open ERH.AuxPrimeDieudonne ERH.AuxPrimeCartierBlocks ERH.CubicalMultiplication
  ERH.CMCartierParameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private theorem auxTorus_sign (P : Parameters k) (s : ℕ) [PadicPlace P.d] (σ : P.E s →+* ℂ) :
    (embAuxTorusWeight P s σ (fun _ ↦ -1) : ℂ_[P.d]) = -1 := by
  let η : auxFullTorus P s := fun _ ↦ -1
  let z : ℂ_[P.d] := embAuxTorusWeight P s σ η
  have sqη : η * η = 1 := by funext w; simp [η]
  have sq : z ^ 2 = 1 := by
    have u := congrArg (embAuxTorusWeight P s σ) sqη
    rw [map_mul, map_one] at u
    exact (pow_two z).trans (congrArg Units.val u)
  rcases sq_eq_one_iff.mp sq with eq | eq
  · have close := embAuxTorusWeight_spec P s σ η (-1) (by simp [η])
    change ‖z - _‖ < 1 at close
    simp only [map_neg, map_one, eq, sub_neg_eq_add] at close
    have odd : P.d.Coprime 2 := (Nat.coprime_primes P.d_prime Nat.prime_two).2
      (by have := AuxPrimeRamified.three_le_d P; omega)
    have two := odd.norm_natCast_eq_one ℂ_[P.d]
    norm_num at close two
    linarith
  · exact eq

private theorem killCompl_rename_self {I J R : Type*} [CommRing R] (e : J ↪ I)
    (G : MvPowerSeries J R) :
    MvPowerSeries.killCompl e (MvPowerSeries.rename e G) = G := by
  ext d
  rw [MvPowerSeries.coeff_killCompl, MvPowerSeries.coeff_embDomain_rename]

private theorem constantCoeff_killCompl {I J R : Type*} [CommRing R] (e : J ↪ I)
    (F : MvPowerSeries I R) :
    constantCoeff (MvPowerSeries.killCompl e F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_killCompl, Finsupp.embDomain_zero,
    coeff_zero_eq_constantCoeff_apply]

private theorem embDomain_comapDomain_eq {I J : Type*} (e : J ↪ I) (d : I →₀ ℕ)
    (hd : ∀ i ∈ d.support, i ∈ Set.range e) :
    (d.comapDomain e e.injective.injOn).embDomain e = d := by
  ext i
  rw [Finsupp.embDomain_apply]
  split_ifs with h
  · rw [Finsupp.comapDomain_apply]; congr 1; exact h.choose_spec
  · by_contra hne
    exact h (hd i (Finsupp.mem_support_iff.2 (Ne.symm hne)))

private theorem coeff_rename_eq_zero_of_notMem_range {I J R : Type*} [CommRing R] (e : J ↪ I)
    (G : MvPowerSeries J R) {d : I →₀ ℕ} {i : I} (hi : i ∈ d.support) (hnot : i ∉ Set.range e) :
    coeff d (MvPowerSeries.rename e G) = 0 := by
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.coeff_subst (HasSubst.X_comp e)]
  refine finsum_eq_zero_of_forall_eq_zero fun c ↦ ?_
  have hXprod : c.prod (fun j n ↦ ((MvPowerSeries.X (R := R)) ∘ (e : J → I)) j ^ n) =
      MvPowerSeries.monomial (c.embDomain e) 1 := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        ha, hb, MvPowerSeries.monomial_mul_monomial, one_mul, Finsupp.embDomain_add]
    | single j n =>
      rw [Finsupp.prod_single_index (h := fun j n ↦ ((MvPowerSeries.X (R := R)) ∘ (e : J → I)) j ^ n)
        (pow_zero _), Function.comp_apply, MvPowerSeries.X_pow_eq, Finsupp.embDomain_single]
  rw [hXprod, MvPowerSeries.coeff_monomial, ite_eq_right, smul_zero]
  intro heq
  have hdi : d i ≠ 0 := Finsupp.mem_support_iff.1 hi
  rw [heq, Finsupp.embDomain_of_notMem_range _ _ _ hnot] at hdi
  exact hdi rfl

private theorem eq_rename_killCompl_of_support_subset {I J R : Type*} [CommRing R]
    (e : J ↪ I) (F : MvPowerSeries I R)
    (hsupp : ∀ d : I →₀ ℕ, coeff d F ≠ 0 → ∀ i ∈ d.support, i ∈ Set.range e) :
    F = MvPowerSeries.rename e (MvPowerSeries.killCompl e F) := by
  ext d
  by_cases hd : ∀ i ∈ d.support, i ∈ Set.range e
  · let d₀ : J →₀ ℕ := d.comapDomain e e.injective.injOn
    have hd₀ : d₀.embDomain e = d := embDomain_comapDomain_eq e d hd
    conv_rhs => rw [← hd₀, MvPowerSeries.coeff_embDomain_rename]
    rw [MvPowerSeries.coeff_killCompl, hd₀]
  · have hFd : coeff d F = 0 := by
      by_contra hne; exact hd (hsupp d hne)
    rw [hFd, eq_comm]
    push Not at hd
    obtain ⟨i, hi, hnot⟩ := hd
    exact coeff_rename_eq_zero_of_notMem_range e _ hi hnot

private theorem killCompl_eq_zero_of_disjoint_support {I J R : Type*} [CommRing R]
    (e : J ↪ I) (F : MvPowerSeries I R)
    (hF₀ : constantCoeff F = 0)
    (hdisj : ∀ d : I →₀ ℕ, coeff d F ≠ 0 → ∀ i ∈ d.support, i ∉ Set.range e) :
    MvPowerSeries.killCompl e F = 0 := by
  ext d
  rw [MvPowerSeries.coeff_killCompl, coeff_zero]
  by_cases hd : d = 0
  · subst hd; simpa [Finsupp.embDomain_zero] using hF₀
  · obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hd
    by_contra hne
    have hmem : e j ∈ (d.embDomain e).support :=
      Finsupp.mem_support_iff.2 (by simpa using hj)
    exact hdisj (d.embDomain e) hne (e j) hmem ⟨j, rfl⟩

private theorem subst_of_eq_zero_outside_range {I J α : Type*} [Finite I] [Finite J]
    {p : ℕ} [Fact p.Prime] (e : J ↪ I) (F : MvPowerSeries I ℂ_[p])
    (g : I → MvPowerSeries α ℂ_[p]) (hg₀ : ∀ i, constantCoeff (g i) = 0)
    (hout : ∀ i, i ∉ Set.range e → g i = 0) :
    F.subst g = (MvPowerSeries.killCompl e F).subst (fun j ↦ g (e j)) := by
  have hg : HasSubst g := hasSubst_of_constantCoeff_zero hg₀
  have hge : HasSubst (fun j ↦ g (e j)) := hasSubst_of_constantCoeff_zero fun j ↦ hg₀ (e j)
  have hkx₀ (i : I) : constantCoeff (MvPowerSeries.killCompl e (MvPowerSeries.X i : MvPowerSeries I ℂ_[p])) = 0 :=
    (constantCoeff_killCompl e _).trans (constantCoeff_X i)
  have hkx : HasSubst (fun i : I ↦ MvPowerSeries.killCompl e (MvPowerSeries.X i : MvPowerSeries I ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero hkx₀
  have hproj : MvPowerSeries.killCompl e F =
      F.subst (fun i ↦ MvPowerSeries.killCompl e (MvPowerSeries.X i : MvPowerSeries I ℂ_[p])) := by
    have h := Cubical.killCompl_subst e (fun i : I ↦ constantCoeff_X (R := ℂ_[p]) i) F
    rwa [MvPowerSeries.subst_self, id_eq] at h
  rw [hproj, MvPowerSeries.subst_comp_subst_apply hkx hge]
  congr 1; funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [MvPowerSeries.killCompl_X, MvPowerSeries.subst_X hge]
  · rw [MvPowerSeries.killCompl_X_eq_zero hi, ← coe_substAlgHom hge, map_zero, hout i hi]

private theorem strict_block_inverse (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (T_dec Z_dec : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
    (hT₀ : ∀ τ, constantCoeff (T_dec τ) = 0)
    (hT₁ : ∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (T_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[P.d]))
    (hZT : ∀ τ, (Z_dec τ).subst T_dec = MvPowerSeries.X τ)
    (hT_place : ∀ τ (d : P.Φ s →₀ ℕ), coeff d (T_dec τ) ≠ 0 →
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))) :
    (∀ (b : Bool) (r : Row (ramBlock P s) b),
      Z_dec r.val = MvPowerSeries.rename (ramBlockEmb P s b) (restrictBlock P s b Z_dec r)) ∧
    (∀ (b : Bool) (r : Row (ramBlock P s) b),
      (restrictBlock P s b T_dec r).subst (restrictBlock P s b Z_dec) = MvPowerSeries.X r) ∧
    (∀ (b : Bool) (r : Row (ramBlock P s) b),
      (restrictBlock P s b Z_dec r).subst (restrictBlock P s b T_dec) = MvPowerSeries.X r) := by
  have hT_block_supp (b : Bool) (r : Row (ramBlock P s) b) (d : P.Φ s →₀ ℕ)
      (hd : coeff d (T_dec r.val) ≠ 0) : ∀ σ ∈ d.support, σ ∈ Set.range (ramBlockEmb P s b) := by
    intro σ hσ
    have hb : ramBlock P s σ = b :=
      (ramBlock_eq_of_placeOfEmb_eq P s (hT_place r.val d hd σ hσ)).trans r.property
    exact ⟨⟨σ, hb⟩, rfl⟩
  have hT_eq_ren (b : Bool) (r : Row (ramBlock P s) b) :
      T_dec r.val = MvPowerSeries.rename (ramBlockEmb P s b) (restrictBlock P s b T_dec r) :=
    eq_rename_killCompl_of_support_subset (ramBlockEmb P s b) (T_dec r.val) (hT_block_supp b r)
  have hT_b_strict (b : Bool) (r : Row (ramBlock P s) b) (d : Row (ramBlock P s) b →₀ ℕ)
      (hd : d.degree ≤ 1) :
      coeff d (restrictBlock P s b T_dec r) =
        coeff d (MvPowerSeries.X r : MvPowerSeries (Row (ramBlock P s) b) ℂ_[P.d]) := by
    rw [coeff_restrictBlock, hT₁ r.val _ (by
      have hdeg : (d.embDomain (ramBlockEmb P s b)).degree = d.degree := by
        rw [Finsupp.degree_apply, Finsupp.degree_apply]
        change (d.embDomain (ramBlockEmb P s b)).sum (fun _ n ↦ n) = d.sum (fun _ n ↦ n)
        exact Finsupp.sum_embDomain
      omega)]
    rw [coeff_X, coeff_X]
    by_cases h : d = Finsupp.single r 1
    · subst h; simp [Finsupp.embDomain_single, ramBlockEmb]
    · rw [ite_eq_right h, ite_eq_right]
      intro heq; apply h
      exact Finsupp.embDomain_injective (ramBlockEmb P s b)
        (by rw [heq, Finsupp.embDomain_single]; rfl)
  choose Zb hZb₀ hZb₁ hTbZb using fun b : Bool ↦
    strictRightInverse (restrictBlock P s b T_dec) (hT_b_strict b)
  let Z_lift (τ : P.Φ s) : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
    MvPowerSeries.rename (ramBlockEmb P s (ramBlock P s τ)) (Zb (ramBlock P s τ) ⟨τ, rfl⟩)
  have hZ_lift₀ (τ : P.Φ s) : constantCoeff (Z_lift τ) = 0 := by
    simp [Z_lift, constantCoeff_rename, hZb₀]
  have hTZ_lift (τ : P.Φ s) : (T_dec τ).subst Z_lift = MvPowerSeries.X τ := by
    let b := ramBlock P s τ
    let r : Row (ramBlock P s) b := ⟨τ, rfl⟩
    have h1 : T_dec τ = MvPowerSeries.rename (ramBlockEmb P s b) (restrictBlock P s b T_dec r) :=
      hT_eq_ren b r
    have hZL_sub : HasSubst Z_lift := hasSubst_of_constantCoeff_zero hZ_lift₀
    have hZb_sub : HasSubst (Zb b) := hasSubst_of_constantCoeff_zero (hZb₀ b)
    rw [h1, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.subst_comp_subst_apply (HasSubst.X_comp (ramBlockEmb P s b)) hZL_sub]
    have hfun : (fun q : Row (ramBlock P s) b ↦
        ((MvPowerSeries.X (R := ℂ_[P.d]) ∘ (ramBlockEmb P s b : Row (ramBlock P s) b → P.Φ s)) q).subst Z_lift) =
        fun q ↦ MvPowerSeries.rename (ramBlockEmb P s b) (Zb b q) := by
      funext q
      rw [Function.comp_apply, MvPowerSeries.subst_X hZL_sub]
      dsimp only [Z_lift, ramBlockEmb, Function.Embedding.coeFn_mk]
      rcases q with ⟨σ, hσ⟩
      have hsub : ∀ (b₁ b₂ : Bool) (h₁ : ramBlock P s σ = b₁) (h₂ : ramBlock P s σ = b₂),
          MvPowerSeries.rename (ramBlockEmb P s b₁) (Zb b₁ ⟨σ, h₁⟩) =
            MvPowerSeries.rename (ramBlockEmb P s b₂) (Zb b₂ ⟨σ, h₂⟩) := by
        rintro b₁ _ rfl rfl; rfl
      exact hsub (ramBlock P s σ) b rfl hσ
    rw [hfun]
    have hren : ∀ F : MvPowerSeries (Row (ramBlock P s) b) ℂ_[P.d],
        F.subst (fun q ↦ MvPowerSeries.rename (ramBlockEmb P s b) (Zb b q)) =
          MvPowerSeries.rename (ramBlockEmb P s b) (F.subst (Zb b)) := fun F ↦ by
      rw [MvPowerSeries.rename_eq_subst,
        MvPowerSeries.subst_comp_subst_apply hZb_sub (HasSubst.X_comp (ramBlockEmb P s b))]
      congr 1; funext q; rw [MvPowerSeries.rename_eq_subst]
    rw [hren, hTbZb b r, MvPowerSeries.rename_X]
    rfl
  have hZ_eq_lift (τ : P.Φ s) : Z_dec τ = Z_lift τ := by
    have h1 := congrArg (fun f : MvPowerSeries (P.Φ s) ℂ_[P.d] ↦ f.subst Z_lift) (hZT τ)
    rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀)
        (hasSubst_of_constantCoeff_zero hZ_lift₀),
      show (fun σ ↦ (T_dec σ).subst Z_lift) = MvPowerSeries.X from funext hTZ_lift,
      MvPowerSeries.subst_self, id_eq, MvPowerSeries.subst_X (hasSubst_of_constantCoeff_zero hZ_lift₀)] at h1
    exact h1
  have hZ_restrict_eq (b : Bool) (r : Row (ramBlock P s) b) :
      restrictBlock P s b Z_dec r = Zb b r := by
    unfold restrictBlock
    rw [hZ_eq_lift r.val]
    dsimp only [Z_lift]
    rcases r with ⟨σ, hσ⟩
    subst hσ
    exact killCompl_rename_self (ramBlockEmb P s (ramBlock P s σ)) (Zb (ramBlock P s σ) ⟨σ, rfl⟩)
  refine ⟨fun b r ↦ ?_, fun b r ↦ ?_, fun b r ↦ ?_⟩
  · rw [hZ_eq_lift r.val, hZ_restrict_eq b r]
    dsimp only [Z_lift]
    rcases r with ⟨σ, hσ⟩
    subst hσ
    rfl
  · rw [show restrictBlock P s b Z_dec = Zb b from funext (hZ_restrict_eq b)]
    exact hTbZb b r
  · have h1 := congrArg (MvPowerSeries.killCompl (ramBlockEmb P s b)) (hZT r.val)
    change MvPowerSeries.killCompl (ramBlockEmb P s b) ((Z_dec r.val).subst T_dec) =
      MvPowerSeries.killCompl (ramBlockEmb P s b) (MvPowerSeries.X (ramBlockEmb P s b r)) at h1
    rw [MvPowerSeries.killCompl_X] at h1
    have hZ_supp : ∀ d, coeff d (Z_dec r.val) ≠ 0 → ∀ σ ∈ d.support, ramBlock P s σ = b := by
      intro d hd σ hσ
      rw [hZ_eq_lift r.val] at hd
      have hren_eq : Z_lift r.val = MvPowerSeries.rename (ramBlockEmb P s b) (Zb b r) := by
        dsimp only [Z_lift]; rcases r with ⟨τ, hτ⟩; subst hτ; rfl
      rw [hren_eq] at hd
      by_contra hne
      have hnot : σ ∉ Set.range (ramBlockEmb P s b) := by rintro ⟨q, rfl⟩; exact hne q.property
      exact hd (coeff_rename_eq_zero_of_notMem_range (ramBlockEmb P s b) (Zb b r) hσ hnot)
    rw [restrictBlock_subst P s b (Z_dec r.val) T_dec hT₀ hZ_supp
      (fun q d hd σ hσ ↦ (ramBlock_eq_of_placeOfEmb_eq P s (hT_place q.val d hd σ hσ)).trans q.property)] at h1
    exact h1

private theorem z_dec_equivariant (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (T_dec Z_dec : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
    (hT₀ : ∀ τ, constantCoeff (T_dec τ) = 0)
    (hZ₀ : ∀ τ, constantCoeff (Z_dec τ) = 0)
    (hTZ : ∀ τ, (T_dec τ).subst Z_dec = MvPowerSeries.X τ)
    (hZT : ∀ τ, (Z_dec τ).subst T_dec = MvPowerSeries.X τ)
    (hT_equiv : ∀ (η : auxFullTorus P s) (τ : P.Φ s),
      rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (T_dec τ) =
        (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) • T_dec τ)
    (η : auxFullTorus P s) (τ : P.Φ s) :
    rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (Z_dec τ) =
      (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) • Z_dec τ := by
  let a (σ : P.Φ s) : ℂ_[P.d] := (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])
  have hT_sub : HasSubst T_dec := hasSubst_of_constantCoeff_zero hT₀
  have hZ_sub : HasSubst Z_dec := hasSubst_of_constantCoeff_zero hZ₀
  have h1 : (rescale a (Z_dec τ)).subst T_dec = (a τ • Z_dec τ).subst T_dec := by
    rw [← rescale_subst_of_equivariant a hT_sub (hT_equiv η), hZT τ,
      subst_smul hT_sub, hZT τ, rescale_eq_subst, MvPowerSeries.subst_X (HasSubst.smul_X a)]
    rfl
  have h2 := congrArg (fun f : MvPowerSeries (P.Φ s) ℂ_[P.d] ↦ f.subst Z_dec) h1
  rwa [MvPowerSeries.subst_comp_subst_apply hT_sub hZ_sub,
    MvPowerSeries.subst_comp_subst_apply hT_sub hZ_sub,
    show (fun σ ↦ (T_dec σ).subst Z_dec) = MvPowerSeries.X from funext hTZ,
    MvPowerSeries.subst_self, id_eq, id_eq] at h2

/-- **Unramified cubical multiplication & `hFmul` from ANY place-separated formal group chart:**
given a place-decomposed `auxFullTorus`-equivariant formal group `(T_dec, Z_dec)` with integral
addition, integral ternary cube, and integral symmetry comparison for a normalized unit `u`,
together with ANY unramified Cartier chart `(t_u, Nl_u, N'_u, Y_unram)` on `unramWord P s`,
restricts `(Z_dec, u)` to the unramified face and constructs `(Fc, U_mul, D, H₀)` satisfying
`hFc1`, `Fc ∘ Y_unram = rescale t_u θ`, `hu_eq`, `hu`, `hpow`, and `hFmul`. -/
theorem exists_unramified_mul_of_separated_chart (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (T_dec Z_dec : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
    (hT₀ : ∀ τ, constantCoeff (T_dec τ) = 0)
    (hT₁ : ∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (T_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[P.d]))
    (hZ₀ : ∀ τ, constantCoeff (Z_dec τ) = 0)
    (hTZ : ∀ τ, (T_dec τ).subst Z_dec = MvPowerSeries.X τ)
    (hZT : ∀ τ, (Z_dec τ).subst T_dec = MvPowerSeries.X τ)
    (hT_place : ∀ τ (d : P.Φ s →₀ ℕ), coeff d (T_dec τ) ≠ 0 →
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)))
    (hT_equiv : ∀ (η : auxFullTorus P s) (τ : P.Φ s),
      rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (T_dec τ) =
        (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) • T_dec τ)
    (u : (MvPowerSeries (P.Φ s) ℂ_[P.d])ˣ) (hu₁ : constantCoeff u.val = 1)
    (hadd : HasIntegralAddition (p := P.d) Z_dec)
    (hcube : HasIntegralCube Z_dec hZ₀ u)
    (hsym : (scalarFrame Z_dec hZ₀ u (-1) / multipleFrame Z_dec hZ₀ u 1).val ∈ seriesToCp.range)
    (t_u : (unramWord P s).Mark → ℂ_[P.d]) (ht_u_ne : ∀ y, t_u y ≠ 0)
    (Nl_u N'_u Y_unram : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark (valRingCp P.d))
    (hN'_low : ∀ y (d : (unramWord P s).Mark →₀ ℕ), d.degree < 2 → coeff d (N'_u y) = 0)
    (hNN' : ∀ y, Nl_u y = -MvPowerSeries.X ((unramWord P s).predMark y) ^ P.d ^ (unramWord P s).predExp y +
      (P.d : valRingCp P.d) • N'_u y)
    (hY₀ : ∀ y, constantCoeff (Y_unram y) = 0)
    (hY₁ : ∀ y (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 →
      coeff d (Y_unram y) = coeff d (MvPowerSeries.X y : MvPowerSeries _ (valRingCp P.d)))
    (hY_res : ∀ y,
      (MvPowerSeries.rename (unramWordMarkEquiv P s).symm
        (restrictBlock P s false T_dec (unramWordMarkEquiv P s y))).rescale t_u =
        t_u y • seriesToCp (Y_unram y))
    (hY_fe : ∀ y, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (seriesToCp (Y_unram y)) =
      (P.d : ℂ_[P.d]) • (seriesToCp (Y_unram y) +
        (seriesToCp (Nl_u y)).subst (fun j ↦ seriesToCp (Y_unram j)))) :
    let eU := unramWordMarkEquiv P s
    let θ := MvPowerSeries.rename eU.symm (MvPowerSeries.killCompl (ramBlockEmb P s false) u.val)
    ∃ (Fc : MvPowerSeries (unramWord P s).Mark ℂ_[P.d])
      (U_mul : (MvPowerSeries (unramWord P s).Mark (valRingCp P.d))ˣ)
      (D H₀ : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)),
      constantCoeff Fc = 1 ∧
      Fc.subst (fun j ↦ seriesToCp (Y_unram j)) = rescale t_u θ ∧
      (∀ Yc : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark ℂ_[P.d],
        (∀ j, constantCoeff (Yc j) = 0) →
        (∀ j (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 →
          coeff d (Yc j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d])) →
        (∀ j, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (Yc j) =
          (P.d : ℂ_[P.d]) • (Yc j + (seriesToCp (Nl_u j)).subst Yc)) →
        (MvPowerSeries.rename (Equiv.prodPUnit (unramWord P s).Mark).symm θ).rescale
            (fun x : (unramWord P s).Mark × Unit ↦ t_u x.1) =
          MvPowerSeries.rename (Equiv.prodPUnit (unramWord P s).Mark).symm (Fc.subst Yc)) ∧
      constantCoeff (U_mul : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)) = 1 ∧
      (U_mul : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)) =
        D ^ P.d + (P.d : valRingCp P.d) • H₀ ∧
      (rescale (fun _ ↦ (P.d : ℂ_[P.d])) Fc).subst
          (fun j ↦ seriesToCp (MvPowerSeries.X j + Nl_u j)) =
        Fc ^ P.d ^ 2 *
          rescale t_u (seriesToCp (U_mul : MvPowerSeries (unramWord P s).Mark (valRingCp P.d))) := by
  intro eU θ
  let M := (unramWord P s).Mark
  let ιU : M ↪ P.Φ s := eU.toEmbedding.trans (ramBlockEmb P s false)
  have hkill_eq : ∀ {R : Type} [CommRing R] (F : MvPowerSeries (P.Φ s) R),
      MvPowerSeries.killCompl ιU F =
        MvPowerSeries.rename eU.symm (MvPowerSeries.killCompl (ramBlockEmb P s false) F) := by
    intro R _ F
    ext d
    rw [MvPowerSeries.coeff_killCompl]
    have hren : coeff d (MvPowerSeries.rename eU.symm (MvPowerSeries.killCompl (ramBlockEmb P s false) F)) =
        coeff (d.equivMapDomain eU) (MvPowerSeries.killCompl (ramBlockEmb P s false) F) := by
      have h1 := MvPowerSeries.coeff_embDomain_rename eU.symm.toEmbedding
        (MvPowerSeries.killCompl (ramBlockEmb P s false) F) (d.equivMapDomain eU)
      have h2 : (d.equivMapDomain eU).embDomain eU.symm.toEmbedding = d := by
        ext y; rw [Finsupp.embDomain_apply]
        split_ifs with hmem
        · rw [Finsupp.equivMapDomain_apply]
          have hch : eU.symm hmem.choose = y := hmem.choose_spec
          have hinv : hmem.choose = eU y := eU.symm.injective (hch.trans (eU.symm_apply_apply y).symm)
          rw [hinv, eU.symm_apply_apply]
        · exact (hmem ⟨eU y, eU.symm_apply_apply y⟩).elim
      rwa [h2] at h1
    rw [hren, MvPowerSeries.coeff_killCompl]
    have hemb : d.embDomain ιU = (d.equivMapDomain eU).embDomain (ramBlockEmb P s false) := by
      ext τ
      by_cases hτ : τ ∈ Set.range ιU
      · obtain ⟨y, rfl⟩ := hτ
        have hτ' : ∃ r, ramBlockEmb P s false r = ιU y := ⟨eU y, rfl⟩
        rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply, dite_eq_left hτ']
        have hch : hτ'.choose = eU y := (ramBlockEmb P s false).injective hτ'.choose_spec
        rw [hch, Finsupp.equivMapDomain_apply, eU.symm_apply_apply]
      · have hτ' : τ ∉ Set.range (ramBlockEmb P s false) := by
          rintro ⟨r, rfl⟩; exact hτ ⟨eU.symm r, by simp [ιU, eU.apply_symm_apply]⟩
        rw [Finsupp.embDomain_of_notMem_range _ _ _ hτ, Finsupp.embDomain_of_notMem_range _ _ _ hτ']
    rw [hemb]
  have hθ_eq : θ = MvPowerSeries.killCompl ιU u.val := (hkill_eq u.val).symm
  let u_unram : (MvPowerSeries M ℂ_[P.d])ˣ := Units.map (MvPowerSeries.killCompl ιU).toMonoidHom u
  have hu_unram_val : u_unram.val = θ := hθ_eq.symm
  have hu_unram₁ : constantCoeff u_unram.val = 1 :=
    (constantCoeff_killCompl ιU u.val).trans hu₁
  -- Step 1: Extract block-decomposed two-sided inverse `Z_unram` of `T_unram`.
  obtain ⟨hZ_ren, hTZ_b, hZT_b⟩ := strict_block_inverse P s T_dec Z_dec hT₀ hT₁ hZT hT_place
  let T_unram (y : M) : MvPowerSeries M ℂ_[P.d] :=
    MvPowerSeries.rename eU.symm (restrictBlock P s false T_dec (eU y))
  let Z_unram (y : M) : MvPowerSeries M ℂ_[P.d] := MvPowerSeries.killCompl ιU (Z_dec (ιU y))
  have hZ_unram₀ (y : M) : constantCoeff (Z_unram y) = 0 :=
    (constantCoeff_killCompl ιU _).trans (hZ₀ _)
  have hT_unram₀ (y : M) : constantCoeff (T_unram y) = 0 := by
    rw [show T_unram y = MvPowerSeries.killCompl ιU (T_dec (ιU y)) from (hkill_eq _).symm]
    exact (constantCoeff_killCompl ιU _).trans (hT₀ _)
  have hZ_dec_false_eq (y : M) : Z_dec (ιU y) = MvPowerSeries.rename ιU (Z_unram y) := by
    have h1 := hZ_ren false (eU y)
    change Z_dec (ιU y) = MvPowerSeries.rename (ramBlockEmb P s false)
      (MvPowerSeries.killCompl (ramBlockEmb P s false) (Z_dec (ιU y))) at h1
    rw [h1, show Z_unram y = MvPowerSeries.rename eU.symm
        (MvPowerSeries.killCompl (ramBlockEmb P s false) (Z_dec (ιU y))) from hkill_eq _,
      MvPowerSeries.rename_rename]
    congr 2; funext r
    change (ramBlockEmb P s false) r = (ramBlockEmb P s false) (eU (eU.symm r))
    rw [eU.apply_symm_apply]
  have hZ_dec_outside_kill (τ : P.Φ s) (hτ : τ ∉ Set.range ιU) :
      MvPowerSeries.killCompl ιU (Z_dec τ) = 0 := by
    have hram : ramBlock P s τ = true := by
      by_contra hne
      have hf : ramBlock P s τ = false := Bool.eq_false_iff.2 hne
      exact hτ ⟨eU.symm ⟨τ, hf⟩, by simp [ιU, ramBlockEmb, eU.apply_symm_apply]⟩
    have hren := hZ_ren true ⟨τ, hram⟩
    refine killCompl_eq_zero_of_disjoint_support ιU (Z_dec τ) (hZ₀ τ) fun d hd σ hσ ↦ ?_
    rw [hren] at hd
    rintro ⟨y, rfl⟩
    have hnot : ιU y ∉ Set.range (ramBlockEmb P s true) := by
      rintro ⟨r, hr⟩
      change r.val = (eU y).val at hr
      have h1 : ramBlock P s (eU y).val = true := hr ▸ r.property
      rw [(eU y).property] at h1; exact Bool.false_ne_true h1
    exact hd (coeff_rename_eq_zero_of_notMem_range (ramBlockEmb P s true) _ hσ hnot)
  have hZT_unram (y : M) : (Z_unram y).subst T_unram = MvPowerSeries.X y := by
    have h1 := congrArg (MvPowerSeries.rename eU.symm) (hZT_b false (eU y))
    rw [MvPowerSeries.rename_X, eU.symm_apply_apply] at h1
    have hZ_u_eq : Z_unram y = MvPowerSeries.rename eU.symm (restrictBlock P s false Z_dec (eU y)) :=
      hkill_eq _
    rw [hZ_u_eq, MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply
      (HasSubst.X_comp eU.symm) (hasSubst_of_constantCoeff_zero hT_unram₀)]
    rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero fun r ↦ (constantCoeff_restrictBlock P s false T_dec r).trans (hT₀ _))
      (HasSubst.X_comp eU.symm)] at h1
    refine Eq.trans ?_ h1
    congr 1; funext r
    rw [Function.comp_apply, MvPowerSeries.subst_X (hasSubst_of_constantCoeff_zero hT_unram₀),
      ← MvPowerSeries.rename_eq_subst]
    dsimp only [T_unram]; rw [eU.apply_symm_apply]
  -- Step 2: `Z_unram` is odd (`rescale (-1) (Z_unram y) = -Z_unram y`).
  have hZ_unram_neg (y : M) : rescale (fun _ ↦ (-1 : ℂ_[P.d])) (Z_unram y) = -Z_unram y := by
    have h1 := z_dec_equivariant P s T_dec Z_dec hT₀ hZ₀ hTZ hZT hT_equiv (fun _ ↦ -1) (ιU y)
    simp_rw [auxTorus_sign P s, neg_one_smul] at h1
    have h2 := congrArg (MvPowerSeries.killCompl ιU) h1
    rw [map_neg] at h2
    refine Eq.trans ?_ h2
    ext d; simp [Z_unram, MvPowerSeries.coeff_killCompl, coeff_rescale, Finsupp.prod_embDomain]
  -- Step 3: Restrict `HasIntegralAddition`, `HasIntegralCube`, and `hsym` to `Z_unram`.
  have hadd_unram : HasIntegralAddition (p := P.d) Z_unram := by
    obtain ⟨A, hA₀, hA⟩ := hadd
    let κ₂ : Fin 2 × M ↪ Fin 2 × P.Φ s :=
      ⟨fun x ↦ (x.1, ιU x.2), fun x y h ↦ Prod.ext (Prod.mk.inj h).1 (ιU.injective (Prod.mk.inj h).2)⟩
    let Au (y : M) : MvPowerSeries (Fin 2 × M) (valRingCp P.d) :=
      MvPowerSeries.killCompl κ₂ (A (ιU y))
    have hAu₀ (y : M) : constantCoeff (Au y) = 0 := (constantCoeff_killCompl κ₂ _).trans (hA₀ _)
    refine ⟨Au, hAu₀, fun y ↦ ?_⟩
    have h1 := congrArg (MvPowerSeries.killCompl κ₂) (hA (ιU y))
    rw [Cubical.killCompl_subst κ₂ (fun τ ↦ by rw [seriesToCp, constantCoeff_map, hA₀ τ]; rfl),
      hZ_dec_false_eq y, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.subst_comp_subst_apply (HasSubst.X_comp ιU)
        (hasSubst_of_constantCoeff_zero fun τ ↦ (constantCoeff_killCompl κ₂ _).trans (by
          rw [seriesToCp, constantCoeff_map, hA₀ τ]; rfl))] at h1
    have hlhs : (fun j : M ↦ ((MvPowerSeries.X (R := ℂ_[P.d]) ∘ (ιU : M → P.Φ s)) j).subst
        (fun τ ↦ MvPowerSeries.killCompl κ₂ (seriesToCp (A τ)))) =
        fun j ↦ seriesToCp (Au j) := by
      funext j
      rw [Function.comp_apply, MvPowerSeries.subst_X (hasSubst_of_constantCoeff_zero fun τ ↦ (constantCoeff_killCompl κ₂ _).trans (by
        rw [seriesToCp, constantCoeff_map, hA₀ τ]; rfl))]
      ext d; rfl
    rw [hlhs] at h1
    refine h1.trans ?_
    rw [blockLog, blockLog, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hren : MvPowerSeries.rename (Prod.mk a) (MvPowerSeries.rename ιU (Z_unram y)) =
        MvPowerSeries.rename κ₂ (MvPowerSeries.rename (Prod.mk a) (Z_unram y)) := by
      rw [MvPowerSeries.rename_rename, MvPowerSeries.rename_rename]; rfl
    rw [hZ_dec_false_eq y, hren, killCompl_rename_self κ₂]
  have hcube_unram : HasIntegralCube Z_unram hZ_unram₀ u_unram := by
    let κ₃ : Fin 3 × M ↪ Fin 3 × P.Φ s :=
      ⟨fun x ↦ (x.1, ιU x.2), fun x y h ↦ Prod.ext (Prod.mk.inj h).1 (ιU.injective (Prod.mk.inj h).2)⟩
    have hkill_bL (S : Finset (Fin 3)) (τ : P.Φ s) :
        MvPowerSeries.killCompl κ₃ (blockLog Z_dec S τ) =
          if h : ∃ y, ιU y = τ then blockLog Z_unram S h.choose else 0 := by
      rw [blockLog, map_sum]
      by_cases h : ∃ y, ιU y = τ
      · obtain ⟨y, rfl⟩ := h
        have hy : (⟨y, rfl⟩ : ∃ y', ιU y' = ιU y).choose = y :=
          ιU.injective (⟨y, rfl⟩ : ∃ y', ιU y' = ιU y).choose_spec
        rw [dite_eq_left ⟨y, rfl⟩, hy, blockLog]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hren : MvPowerSeries.rename (Prod.mk a) (MvPowerSeries.rename ιU (Z_unram y)) =
            MvPowerSeries.rename κ₃ (MvPowerSeries.rename (Prod.mk a) (Z_unram y)) := by
          rw [MvPowerSeries.rename_rename, MvPowerSeries.rename_rename]; rfl
        rw [hZ_dec_false_eq y, hren, killCompl_rename_self κ₃]
      · rw [dite_eq_right h]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hram : ramBlock P s τ = true := by
          by_contra hne
          exact h ⟨eU.symm ⟨τ, Bool.eq_false_iff.2 hne⟩, by simp [ιU, ramBlockEmb, eU.apply_symm_apply]⟩
        let eTrue : Row (ramBlock P s) true ↪ Fin 3 × P.Φ s :=
          (ramBlockEmb P s true).trans ⟨Prod.mk a, Prod.mk_right_injective a⟩
        have hren_eq : MvPowerSeries.rename (Prod.mk a) (Z_dec τ) =
            MvPowerSeries.rename eTrue (restrictBlock P s true Z_dec ⟨τ, hram⟩) := by
          rw [hZ_ren true ⟨τ, hram⟩, MvPowerSeries.rename_rename]; rfl
        rw [hren_eq]
        refine killCompl_eq_zero_of_disjoint_support κ₃ _
          (by simp [constantCoeff_rename, constantCoeff_restrictBlock, hZ₀]) fun d hd x hx ↦ ?_
        rintro ⟨⟨b, y⟩, rfl⟩
        have hnot : κ₃ (b, y) ∉ Set.range eTrue := by
          rintro ⟨r, hr⟩
          have h2 : r.val = (eU y).val := (Prod.mk.inj hr).2
          have h1 : ramBlock P s (eU y).val = true := h2 ▸ r.property
          rw [(eU y).property] at h1; exact Bool.false_ne_true h1
        exact hd (coeff_rename_eq_zero_of_notMem_range eTrue _ hx hnot)
    have hpull (S : Finset (Fin 3)) :
        Units.map (MvPowerSeries.killCompl κ₃).toMonoidHom (blockFrame Z_dec hZ₀ u S) =
          blockFrame Z_unram hZ_unram₀ u_unram S := by
      apply Units.ext
      change MvPowerSeries.killCompl κ₃ (blockFrame Z_dec hZ₀ u S).val = _
      rw [blockFrame_val, blockFrame_val,
        Cubical.killCompl_subst κ₃ (fun τ ↦ by simp [blockLog, constantCoeff_rename, hZ₀])]
      rw [subst_of_eq_zero_outside_range ιU u.val _
        (fun τ ↦ (constantCoeff_killCompl κ₃ _).trans (by simp [blockLog, constantCoeff_rename, hZ₀]))
        (fun τ hτ ↦ by rw [hkill_bL S τ, dite_eq_right (show ¬∃ y, ιU y = τ from hτ)])]
      change (MvPowerSeries.killCompl ιU u.val).subst _ = (MvPowerSeries.killCompl ιU u.val).subst _
      congr 1; funext y
      rw [hkill_bL S (ιU y), dite_eq_left ⟨y, rfl⟩]
      congr 1; exact ιU.injective (⟨y, rfl⟩ : ∃ y', ιU y' = ιU y).choose_spec
    obtain ⟨U₃, hU₃⟩ := hcube
    refine ⟨Units.map (MvPowerSeries.killCompl κ₃).toMonoidHom U₃, ?_⟩
    apply Units.ext
    have hmap : (Units.map seriesToCp.toMonoidHom (Units.map (MvPowerSeries.killCompl κ₃).toMonoidHom U₃)).val =
        (Units.map (MvPowerSeries.killCompl κ₃).toMonoidHom (Units.map seriesToCp.toMonoidHom U₃)).val := by
      ext d; rfl
    rw [hmap, hU₃]
    have htern : Units.map (MvPowerSeries.killCompl κ₃).toMonoidHom (ternaryQuotient (blockFrame Z_dec hZ₀ u)) =
        ternaryQuotient (blockFrame Z_unram hZ_unram₀ u_unram) := by
      simp only [ternaryQuotient, map_div, map_mul, hpull]
    exact congrArg Units.val htern
  have hsym_unram :
      (scalarFrame Z_unram hZ_unram₀ u_unram (-1) / multipleFrame Z_unram hZ_unram₀ u_unram 1).val ∈
        seriesToCp.range := by
    have hsc (c : ℂ_[P.d]) :
        Units.map (MvPowerSeries.killCompl ιU).toMonoidHom (scalarFrame Z_dec hZ₀ u c) =
          scalarFrame Z_unram hZ_unram₀ u_unram c := by
      apply Units.ext
      change MvPowerSeries.killCompl ιU (scalarFrame Z_dec hZ₀ u c).val = _
      rw [scalarFrame_val, scalarFrame_val,
        Cubical.killCompl_subst ιU (fun τ ↦ by simp [smul_eq_C_mul, hZ₀])]
      rw [subst_of_eq_zero_outside_range ιU u.val _
        (fun τ ↦ (constantCoeff_killCompl ιU _).trans (by simp [smul_eq_C_mul, hZ₀]))
        (fun τ hτ ↦ by rw [map_smul, hZ_dec_outside_kill τ hτ, smul_zero])]
      change (MvPowerSeries.killCompl ιU u.val).subst _ = (MvPowerSeries.killCompl ιU u.val).subst _
      congr 1
    have hmul1 :
        Units.map (MvPowerSeries.killCompl ιU).toMonoidHom (multipleFrame Z_dec hZ₀ u 1) =
          multipleFrame Z_unram hZ_unram₀ u_unram 1 := by
      have h1 := hsc 1
      have hsc_m : ∀ {σ : Type} [Fintype σ] (Z : σ → MvPowerSeries σ ℂ_[P.d]) (hZ : ∀ i, constantCoeff (Z i) = 0)
          (v : (MvPowerSeries σ ℂ_[P.d])ˣ), scalarFrame Z hZ v 1 = multipleFrame Z hZ v 1 := fun Z hZ v ↦ by
        apply Units.ext; rw [scalarFrame_val, multipleFrame_val]; simp
      rwa [hsc_m, hsc_m] at h1
    obtain ⟨G, hG⟩ := hsym
    refine ⟨MvPowerSeries.killCompl ιU G, ?_⟩
    have hmap : seriesToCp (MvPowerSeries.killCompl ιU G) = MvPowerSeries.killCompl ιU (seriesToCp G) := by
      ext d; rfl
    rw [hmap, hG]
    have hdiv : Units.map (MvPowerSeries.killCompl ιU).toMonoidHom
        (scalarFrame Z_dec hZ₀ u (-1) / multipleFrame Z_dec hZ₀ u 1) =
        scalarFrame Z_unram hZ_unram₀ u_unram (-1) / multipleFrame Z_unram hZ_unram₀ u_unram 1 := by
      rw [map_div, hsc (-1), hmul1]
    exact congrArg Units.val hdiv
  have hdoub_unram : HasIntegralDoubling Z_unram hZ_unram₀ u_unram :=
    doubling_of_cube_symmetry Z_unram hZ_unram₀ u_unram hu_unram₁ hZ_unram_neg hcube_unram hsym_unram
  -- Step 4: Cubical multiplication on `(Z_unram, u_unram)` → `Q = D ^ P.d + P.d • H₀`.
  obtain ⟨Q, hQ_eq, hQ_supp⟩ := multiplication_of_cube Z_unram hZ_unram₀ (AuxPrimeRamified.three_le_d P)
    hadd_unram u_unram hu_unram₁ hcube_unram hdoub_unram
  have hQ₁ : constantCoeff Q = 1 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp Q) = 1
    rw [hQ_eq]
    have hmc (n : ℕ) : constantCoeff (multipleFrame Z_unram hZ_unram₀ u_unram n).val = 1 := by
      rw [multipleFrame_val]
      exact constantCoeff_subst_of_one hu_unram₁ fun i ↦ by simp [hZ_unram₀]
    change (Units.map constantCoeff.toMonoidHom
      (multipleFrame Z_unram hZ_unram₀ u_unram P.d / multipleFrame Z_unram hZ_unram₀ u_unram 1 ^ P.d ^ 2)).val = 1
    rw [map_div, map_pow, show Units.map constantCoeff.toMonoidHom (multipleFrame Z_unram hZ_unram₀ u_unram P.d) = 1 from
      Units.ext (hmc P.d),
      show Units.map constantCoeff.toMonoidHom (multipleFrame Z_unram hZ_unram₀ u_unram 1) = 1 from
      Units.ext (hmc 1), one_pow, div_one, Units.val_one]
  let U_mul : (MvPowerSeries M (valRingCp P.d))ˣ := (isUnit_iff_constantCoeff.mpr (hQ₁ ▸ isUnit_one)).unit
  have hU_mul_val : (U_mul : MvPowerSeries M (valRingCp P.d)) = Q := IsUnit.unit_spec _
  obtain ⟨D, H₀, hDH⟩ := ERH.exists_pow_add_prime_smul_of_support Q hQ_supp
  -- Step 5: Build `Fc` via the strict two-sided integral inverse `Z_sc` of `Y_unram`, and prove `hFmul`.
  let Yc (y : M) : MvPowerSeries M ℂ_[P.d] := seriesToCp (Y_unram y)
  have hYc₀ (y : M) : constantCoeff (Yc y) = 0 := congrArg Subtype.val (hY₀ y)
  have hYc₁ (y : M) (d : M →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Yc y) = coeff d (MvPowerSeries.X y : MvPowerSeries M ℂ_[P.d]) := by
    change ((coeff d (Y_unram y) : valRingCp P.d) : ℂ_[P.d]) = _
    rw [hY₁ y d hd, coeff_X, coeff_X]; split_ifs <;> rfl
  obtain ⟨Z_sc, hZ_sc₀, hZ_sc₁, hYZ_sc⟩ := strictRightInverse Y_unram hY₁
  obtain ⟨T_sc, hT_sc₀, _, hZT_sc⟩ := strictRightInverse Z_sc hZ_sc₁
  have hT_sc_eq : T_sc = Y_unram := by
    funext y
    have h1 := congrArg (fun f : MvPowerSeries M (valRingCp P.d) ↦ f.subst T_sc) (hYZ_sc y)
    rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ_sc₀)
        (hasSubst_of_constantCoeff_zero hT_sc₀),
      show (fun i ↦ (Z_sc i).subst T_sc) = MvPowerSeries.X from funext hZT_sc,
      MvPowerSeries.subst_self, id_eq, MvPowerSeries.subst_X (hasSubst_of_constantCoeff_zero hT_sc₀)] at h1
    exact h1.symm
  have hZY_sc (y : M) : (Z_sc y).subst Y_unram = MvPowerSeries.X y := hT_sc_eq ▸ hZT_sc y
  let Zc (y : M) : MvPowerSeries M ℂ_[P.d] := seriesToCp (Z_sc y)
  have hZc₀ (y : M) : constantCoeff (Zc y) = 0 := congrArg Subtype.val (hZ_sc₀ y)
  have hYc_sub : HasSubst Yc := hasSubst_of_constantCoeff_zero hYc₀
  have hZc_sub : HasSubst Zc := hasSubst_of_constantCoeff_zero hZc₀
  have hYZc (y : M) : (Yc y).subst Zc = MvPowerSeries.X y := by
    change (seriesToCp (Y_unram y)).subst (fun j ↦ seriesToCp (Z_sc j)) = _
    rw [seriesToCp, ← MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero hZ_sc₀), hYZ_sc y, map_X]
  have hZYc (y : M) : (Zc y).subst Yc = MvPowerSeries.X y := by
    change (seriesToCp (Z_sc y)).subst (fun j ↦ seriesToCp (Y_unram j)) = _
    rw [seriesToCp, ← MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero hY₀), hZY_sc y, map_X]
  -- Identify `Z_unram y = t_u y • rescale t_u⁻¹ (Zc y)`!
  let t_inv (y : M) : ℂ_[P.d] := (t_u y)⁻¹
  have hZ_unram_eq_sc (y : M) : Z_unram y = t_u y • rescale t_inv (Zc y) := by
    let Z_cand (j : M) : MvPowerSeries M ℂ_[P.d] := t_u j • rescale t_inv (Zc j)
    have hZ_cand₀ (j : M) : constantCoeff (Z_cand j) = 0 := by
      simp [Z_cand, constantCoeff_rescale_mv, hZc₀]
    have hZ_cand_sub : HasSubst Z_cand := hasSubst_of_constantCoeff_zero hZ_cand₀
    have hT_eq_sc (j : M) : T_unram j = t_u j • rescale t_inv (Yc j) := by
      have h1 := congrArg (rescale t_inv) (hY_res j)
      have hresc_smul : rescale t_inv (t_u j • Yc j) = t_u j • rescale t_inv (Yc j) := by
        ext d; simp [coeff_rescale, mul_left_comm]
      rw [rescale_rescale, show t_u * t_inv = 1 from funext fun i ↦ mul_inv_cancel₀ (ht_u_ne i),
        rescale_one, RingHom.id_apply] at h1
      exact h1.trans hresc_smul
    have hTZ_cand (j : M) : (T_unram j).subst Z_cand = MvPowerSeries.X j := by
      rw [hT_eq_sc j, MvPowerSeries.subst_smul hZ_cand_sub,
        subst_rescale_eq t_inv hZ_cand_sub]
      have harg : (fun i ↦ t_inv i • Z_cand i) = fun i ↦ rescale t_inv (Zc i) := by
        funext i; dsimp only [Z_cand, t_inv]; rw [smul_smul, inv_mul_cancel₀ (ht_u_ne i), one_smul]
      rw [harg, ← rescale_subst_eq t_inv hZc_sub, hYZc j, rescale_eq_subst,
        MvPowerSeries.subst_X (HasSubst.smul_X t_inv)]
      change t_u j • (t_inv j • MvPowerSeries.X j) = _
      rw [smul_smul, mul_inv_cancel₀ (ht_u_ne j), one_smul]
    have h1 := congrArg (fun f : MvPowerSeries M ℂ_[P.d] ↦ f.subst Z_cand) (hZT_unram y)
    rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT_unram₀) hZ_cand_sub,
      show (fun j ↦ (T_unram j).subst Z_cand) = MvPowerSeries.X from funext hTZ_cand,
      MvPowerSeries.subst_self, id_eq, MvPowerSeries.subst_X hZ_cand_sub] at h1
    exact h1
  let frameOf (f : MvPowerSeries M ℂ_[P.d]) : MvPowerSeries M ℂ_[P.d] :=
    (rescale t_u f).subst Zc
  let Fc : MvPowerSeries M ℂ_[P.d] := frameOf θ
  have hFc₁ : constantCoeff Fc = 1 :=
    constantCoeff_subst_of_one ((constantCoeff_rescale_mv _ _).trans (hu_unram_val ▸ hu_unram₁)) hZc₀
  have hsubst_frame (f : MvPowerSeries M ℂ_[P.d]) : (frameOf f).subst Yc = rescale t_u f := by
    rw [show frameOf f = (rescale t_u f).subst Zc from rfl,
      MvPowerSeries.subst_comp_subst_apply hZc_sub hYc_sub,
      show (fun j ↦ (Zc j).subst Yc) = MvPowerSeries.X from funext hZYc,
      MvPowerSeries.subst_self, id_eq]
  have hsubst_Yc_inj : Function.Injective (fun g : MvPowerSeries M ℂ_[P.d] ↦ g.subst Yc) := by
    intro f g he
    have h := congrArg (fun F : MvPowerSeries M ℂ_[P.d] ↦ F.subst Zc) he
    simpa only [MvPowerSeries.subst_comp_subst_apply hYc_sub hZc_sub,
      show (fun j ↦ (Yc j).subst Zc) = MvPowerSeries.X from funext hYZc,
      MvPowerSeries.subst_self, id_eq] using h
  have hNl_low (y : M) (d : M →₀ ℕ) (hd : d.degree < 2) : coeff d (seriesToCp (Nl_u y)) = 0 := by
    have hq : 2 ≤ P.d ^ (unramWord P s).predExp y :=
      P.d_prime.two_le.trans (Nat.le_self_pow (by rw [NativeCMWord.predExp]; omega) P.d)
    change ((coeff d (Nl_u y) : valRingCp P.d) : ℂ_[P.d]) = 0
    rw [hNN' y, map_add, map_neg, coeff_X_pow, coeff_smul, hN'_low y d hd, ite_eq_right,
      neg_zero, mul_zero, add_zero]
    · rfl
    · rintro rfl; rw [Finsupp.degree_single] at hd; omega
  have hmult_eq (n : ℕ) :
      (multipleFrame Z_unram hZ_unram₀ u_unram n).val =
        rescale t_inv (frameOf (rescale (fun _ ↦ (n : ℂ_[P.d])) θ)) := by
    have hA : HasSubst fun i ↦ rescale t_inv (Zc i) :=
      hasSubst_of_constantCoeff_zero fun i ↦ (constantCoeff_rescale_mv _ _).trans (hZc₀ i)
    rw [multipleFrame_val, hu_unram_val]
    dsimp only [frameOf]
    rw [rescale_subst_eq t_inv hZc_sub, rescale_rescale, subst_rescale_eq _ hA]
    congr 1; funext i
    rw [hZ_unram_eq_sc i, ← Nat.cast_smul_eq_nsmul ℂ_[P.d], smul_smul]
    rfl
  have hframe_prime :
      frameOf (rescale (fun _ ↦ (P.d : ℂ_[P.d])) θ) =
        (rescale (fun _ ↦ (P.d : ℂ_[P.d])) Fc).subst (fun j ↦ seriesToCp (MvPowerSeries.X j + Nl_u j)) := by
    let Mp_sc (j : M) : MvPowerSeries M ℂ_[P.d] := seriesToCp (MvPowerSeries.X j + Nl_u j)
    have hMp_sc₀ (j : M) : constantCoeff (Mp_sc j) = 0 := by
      have hNl₀ : constantCoeff (seriesToCp (Nl_u j)) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply]; exact hNl_low j 0 (by simp)
      dsimp only [Mp_sc]; rw [map_add, map_add, seriesToCp, map_X, constantCoeff_X, zero_add]
      exact hNl₀
    have hMp_sub : HasSubst Mp_sc := hasSubst_of_constantCoeff_zero hMp_sc₀
    have hMY (j : M) : (P.d : ℂ_[P.d]) • (Mp_sc j).subst Yc = rescale (fun _ ↦ (P.d : ℂ_[P.d])) (Yc j) := by
      rw [hY_fe j]
      change (P.d : ℂ_[P.d]) • (seriesToCp (MvPowerSeries.X j + Nl_u j)).subst Yc = _
      rw [map_add, seriesToCp, map_X, MvPowerSeries.subst_add hYc_sub, MvPowerSeries.subst_X hYc_sub]
    have hMY_sub : HasSubst (fun j ↦ (Mp_sc j).subst Yc) := by
      simpa only [substAlgHom_apply] using hMp_sub.comp hYc_sub
    apply hsubst_Yc_inj
    dsimp only
    rw [hsubst_frame, MvPowerSeries.subst_comp_subst_apply hMp_sub hYc_sub,
      subst_rescale_eq _ hMY_sub, funext hMY, ← rescale_subst_eq _ hYc_sub,
      show Fc = frameOf θ from rfl, hsubst_frame, rescale_rescale, rescale_rescale, mul_comm]
  have hFmul :
      (rescale (fun _ ↦ (P.d : ℂ_[P.d])) Fc).subst (fun j ↦ seriesToCp (MvPowerSeries.X j + Nl_u j)) =
        Fc ^ P.d ^ 2 * rescale t_u (seriesToCp (U_mul : MvPowerSeries M (valRingCp P.d))) := by
    rw [hU_mul_val, hQ_eq, ← hframe_prime]
    let v := multipleFrame Z_unram hZ_unram₀ u_unram
    have hv1 : (v 1).val = rescale t_inv Fc := by
      change (multipleFrame Z_unram hZ_unram₀ u_unram 1).val = _
      rw [hmult_eq 1]; simp [Fc, ← Pi.one_def]
    have hcancel_t : t_inv * t_u = 1 := funext fun i ↦ inv_mul_cancel₀ (ht_u_ne i)
    have hprod : (v 1 ^ P.d ^ 2).val * (v P.d / v 1 ^ P.d ^ 2).val = (v P.d).val := by
      rw [← Units.val_mul, mul_div_cancel]
    have hresc := congrArg (rescale t_u) hprod
    rw [map_mul, Units.val_pow_eq_pow_val, map_pow, hv1, rescale_rescale, hcancel_t,
      rescale_one, RingHom.id_apply, hmult_eq P.d, rescale_rescale, hcancel_t,
      rescale_one, RingHom.id_apply] at hresc
    exact hresc.symm
  refine ⟨Fc, U_mul, D, H₀, hFc₁, hsubst_frame θ, ?_, hU_mul_val ▸ hQ₁, hU_mul_val ▸ hDH, hFmul⟩
  intro Yc' hYc'₀ hYc'₁ hYc'p
  have hEq : Yc' = Yc := eq_of_functionalEquation (fun j ↦ seriesToCp (Nl_u j)) hNl_low
    Yc' Yc hYc'₀ hYc₀ (fun j d hd ↦ (hYc'₁ j d hd).trans (hYc₁ j d hd).symm) hYc'p hY_fe
  rw [hEq, hsubst_frame θ, rename_rescale]
  rfl

end UnramifiedFormalGroupMul

/-! ## Section 4: Direct Physical Unramified Formal-Group & `hFmul` Supply on `JointStageRealization` -/

section PhysicalJointStageUnramifiedMul

open New.Space New.Variety New.MarkedFrame CategoryTheory AlgebraicGeometry
  ERH.ThetaModel ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
  ERH.AuxPrimeDieudonne ERH.AuxPrimeCartierBlocks ERH.CubicalMultiplication

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Unconditional Unramified Formal-Group & `hFmul` Supply on any Primitive `JointStageRealization`:**
for any totally real field `k`, `P : Parameters k`, stage `s`, and `R : ERH.JointStageRealization P s`
with `P.d`-primitive `X`-axes (supplied on the physical selector `R := (exists_physical P s).choose`
by `ConjugateHostEndpoint.h_eig_modelStage_iff_padic_primitive_X_columns R` + `physical_hasPrimitiveAxes P s`),
constructs the unified Cartier scales `t`, unramified uniformizer `ϖ_u`, unit factors `cc_u`,
`auxFullTorus`-equivariant `[P.d]`-multiplication nonlinear part `(Nl_u, N'_u)` and strict integral
chart `Y_unram`, normalized Cartier frame `Fc`, and cubical multiplication quotient
`U_mul = D ^ P.d + P.d • H₀` satisfying ALL of `ht_norm`, `hϖ_norm`, `hcc_unit`, `ht_eq`, `hN'`,
`hNN'`, `hNeq`, `hY0`, `hYlin`, `hYeq`, `hYfe`, `hFc1`, `hFc_Y`, `hu_eq`, `hu`, `hpow`, and `hFmul`! -/
theorem exists_unramified_formalGroup_mul_of_jointStageRealization
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (R : ERH.JointStageRealization P s)
    (h_int : ∀ i j : P.Φ s,
      ‖coeff (Finsupp.single j 1) ((R.model.X i).map (ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1)
    (h_prim : ∀ j : P.Φ s, ∃ i : P.Φ s,
      ‖coeff (Finsupp.single j 1) ((R.model.X i).map (ιₚ.comp R.model.K.val.toRingHom))‖ = 1) :
    let eU := unramWordMarkEquiv P s
    let θ := MvPowerSeries.rename eU.symm (MvPowerSeries.killCompl (ramBlockEmb P s false)
      (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)))
    ∃ (t : P.Φ s → ℂ_[P.d])
      (ϖ_u : valRingCp P.d)
      (cc_u : (unramWord P s).Mark → valRingCp P.d)
      (Nl_u N'_u Y_unram : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark (valRingCp P.d))
      (Fc : MvPowerSeries (unramWord P s).Mark ℂ_[P.d])
      (U_mul : (MvPowerSeries (unramWord P s).Mark (valRingCp P.d))ˣ)
      (D H₀ : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)),
      (∀ τ, ‖t τ‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s))) ∧
      (‖(ϖ_u : ℂ_[P.d])‖ ^ AuxPrimeMarked.denom P s = (P.d : ℝ)⁻¹) ∧
      (∀ y, ‖(cc_u y : ℂ_[P.d])‖ = 1) ∧
      (∀ y, t (eU y).val = ((cc_u y * ϖ_u ^ AuxPrimeMarked.numer P s (eU y).val : valRingCp P.d) : ℂ_[P.d])) ∧
      (∀ y (d : (unramWord P s).Mark →₀ ℕ), d.degree < 2 → coeff d (N'_u y) = 0) ∧
      (∀ y, Nl_u y = -MvPowerSeries.X ((unramWord P s).predMark y) ^ P.d ^ (unramWord P s).predExp y +
        (P.d : valRingCp P.d) • N'_u y) ∧
      (∀ (η : auxFullTorus P s) y,
        rescale (fun j : (unramWord P s).Mark ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]))
            (seriesToCp (Nl_u y)) =
          (embAuxTorusWeight P s (Φ (eU y).val) η : ℂ_[P.d]) • seriesToCp (Nl_u y)) ∧
      (∀ y, constantCoeff (Y_unram y) = 0) ∧
      (∀ y (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 →
        coeff d (Y_unram y) = coeff d (MvPowerSeries.X y : MvPowerSeries _ (valRingCp P.d))) ∧
      (∀ (η : auxFullTorus P s) y,
        rescale (fun j : (unramWord P s).Mark ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]))
            (seriesToCp (Y_unram y)) =
          (embAuxTorusWeight P s (Φ (eU y).val) η : ℂ_[P.d]) • seriesToCp (Y_unram y)) ∧
      (∀ y, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (seriesToCp (Y_unram y)) =
        (P.d : ℂ_[P.d]) • (seriesToCp (Y_unram y) +
          (seriesToCp (Nl_u y)).subst (fun j ↦ seriesToCp (Y_unram j)))) ∧
      constantCoeff Fc = 1 ∧
      Fc.subst (fun j ↦ seriesToCp (Y_unram j)) = rescale (fun j ↦ t (eU j).val) θ ∧
      (∀ Yc : (unramWord P s).Mark → MvPowerSeries (unramWord P s).Mark ℂ_[P.d],
        (∀ j, constantCoeff (Yc j) = 0) →
        (∀ j (d : (unramWord P s).Mark →₀ ℕ), d.degree ≤ 1 →
          coeff d (Yc j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d])) →
        (∀ j, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (Yc j) =
          (P.d : ℂ_[P.d]) • (Yc j + (seriesToCp (Nl_u j)).subst Yc)) →
        (MvPowerSeries.rename (Equiv.prodPUnit (unramWord P s).Mark).symm θ).rescale
            (fun x : (unramWord P s).Mark × Unit ↦ t (eU x.1).val) =
          MvPowerSeries.rename (Equiv.prodPUnit (unramWord P s).Mark).symm (Fc.subst Yc)) ∧
      constantCoeff (U_mul : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)) = 1 ∧
      (U_mul : MvPowerSeries (unramWord P s).Mark (valRingCp P.d)) =
        D ^ P.d + (P.d : valRingCp P.d) • H₀ ∧
      (rescale (fun _ ↦ (P.d : ℂ_[P.d])) Fc).subst
          (fun j ↦ seriesToCp (MvPowerSeries.X j + Nl_u j)) =
        Fc ^ P.d ^ 2 *
          rescale (fun j ↦ t (eU j).val)
            (seriesToCp (U_mul : MvPowerSeries (unramWord P s).Mark (valRingCp P.d))) := by
  intro eU θ
  let S := R.modelStage
  obtain ⟨V, z, aff, et, land, x, hx, coords, _, i, hi, hU, _⟩ :=
    exists_modelStage_signedChart_of_jointStageRealization (p := P.d) R
  let β := New.Parameters.embValRingToValRingCp (p := P.d)
  have bounds (i₁ j₁ : P.Φ s) : ‖coeff (Finsupp.single j₁ 1) (chartParam z β x i₁)‖ ≤ 1 := by
    rw [coords i₁]; exact h_int i₁ j₁
  have units (j₁ : P.Φ s) : ∃ i₁ : P.Φ s, ‖coeff (Finsupp.single j₁ 1) (chartParam z β x i₁)‖ = 1 := by
    obtain ⟨i₁, h⟩ := h_prim j₁
    exact ⟨i₁, by rw [coords i₁]; exact h⟩
  obtain ⟨T, Z, Z₀, J, _, Gp, t₀, t₁, z₀, tz, zt, z₀₀, inv₀, _, j₀, _, _, _, z_eq,
      addition, endo, pmul, dim, regular⟩ :=
    AuxPrimeDieudonne.exists_aux_formalGroup_of_primitive_etaleChart S R.model.s_upper
      aff et land x hx bounds units
  let par := S.parallelogram
  let powers := R.modelStage_powers
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
    (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
    (powers.signedDivisor S.lattice par)
  let lin : (P.Φ s → ℂ) →ₗ[ℂ] (P.Φ s × Unit → ℂ) :=
    { toFun := fun v j ↦ R.model.s_upper j.1 * v j.1
      map_add' := fun v w ↦ by ext j; simp [mul_add]
      map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] }
  let uC := (MvPowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff (R.model.U.map R.model.K.val.toRingHom)) by
      rw [constantCoeff_map, isUnit_iff_ne_zero]
      exact (map_ne_zero _).mpr R.model.hU₀)).unit
  have huC : uC.val = R.model.U.map R.model.K.val.toRingHom := IsUnit.unit_spec _
  let u : (MvPowerSeries (P.Φ s) ℂ_[P.d])ˣ := Units.map (MvPowerSeries.map ιₚ).toMonoidHom uC
  have hu_val : u.val = R.model.U.map (ιₚ.comp R.model.K.val.toRingHom) := by
    change (MvPowerSeries.map ιₚ) uC.val = _; rw [huC, MvPowerSeries.map_map]
  obtain ⟨hiC, q, t₃, hq, hqi, hti, match₀⟩ :=
    exists_matchedTriplePoint_of_etaleChart S par powers R.model.s_upper aff et land x hx i hi
  have readC : ∀ v, alongLine v uC.val =
      taylorAtZero (fun c : ℂ ↦ chart.basis (c • lin v) i / chart.basis 0 i) := by
    rw [huC]; exact hU
  have cube₀ : HasIntegralCube Z₀ z₀₀ u :=
    chart.hasIntegralCube_of_markedPoints Z₀ z₀₀ (AuxPrimeRamified.three_le_d P) par i hiC lin uC
      readC q hq hqi t₃ hti (match₀ Z₀ z₀₀ inv₀)
  have cube : HasIntegralCube Z z₀ u :=
    ERH.hasIntegralCube_of_integralEquiv Z₀ Z z₀₀ z₀ J j₀ z_eq u cube₀
  obtain ⟨hu₁, ⟨h_sym_ser, h_sym₁, h_sym_eq⟩, _⟩ :=
    exists_sym_and_rosati_of_markedStage S par powers R.model.s_upper x hx i hi uC readC Z z₀ regular
  -- Step 1: Pass to the place-decomposed `auxFullTorus`-equivariant chart `(T_dec, Z_dec, Mp, M_π)`.
  obtain ⟨φ, ψ, Mp, M_π, cφ, cψ, _, _, φψ, ψφ, cD, cL, strict, inverse1, inverse2, place, equiv,
      mp, mpl, mps, mpe, piAct, pil, pis, pie, conj⟩ :=
    exists_aux_place_fullTorus_equivariant_chart P s T Z t₀ t₁ z₀ tz zt endo
  let T_dec (τ : P.Φ s) := (seriesToCp (φ τ)).subst T
  let Z_dec (τ : P.Φ s) := (Z τ).subst (fun σ ↦ seriesToCp (ψ σ))
  have hadd_dec : HasIntegralAddition (p := P.d) Z_dec :=
    ERH.hasIntegralAddition_of_integralEquiv Z Z_dec ψ φ cψ cφ ψφ (fun _ ↦ rfl) addition
  have hcube_dec : HasIntegralCube Z_dec cL u :=
    ERH.hasIntegralCube_of_integralEquiv Z Z_dec z₀ cL ψ cψ (fun _ ↦ rfl) u cube
  have hsym_dec :
      (scalarFrame Z_dec cL u (-1) / multipleFrame Z_dec cL u 1).val ∈ seriesToCp.range := by
    let L := mvLogOf u.val
    have hL₀ : constantCoeff L = 0 := constantCoeff_mvLogOf hu₁
    have hL1 : rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ ((1 : 𝓞 (P.E s)) : P.E s))) L = L := by
      simp [L, ← Pi.one_def]
    have hLm1 : rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ ((-1 : 𝓞 (P.E s)) : P.E s))) L =
        rescale (fun _ ↦ (-1 : ℂ_[P.d])) L := by
      congr 2; funext τ; simp
    have hdiff₀ : constantCoeff (L - rescale (fun _ ↦ (-1 : ℂ_[P.d])) L) = 0 := by
      simp [constantCoeff_rescale_mv, hL₀]
    have hexp_mul :
        expSubst (L - rescale (fun _ ↦ (-1 : ℂ_[P.d])) L) * rescale (fun _ ↦ (-1 : ℂ_[P.d])) u.val = u.val := by
      have hsub_add : L - rescale (fun _ ↦ (-1 : ℂ_[P.d])) L + rescale (fun _ ↦ (-1 : ℂ_[P.d])) L = L :=
        sub_add_cancel _ _
      have hexp_neg : expSubst (rescale (fun _ ↦ (-1 : ℂ_[P.d])) L) = rescale (fun _ ↦ (-1 : ℂ_[P.d])) u.val := by
        rw [← mvLogOf_rescale _ hu₁, expSubst_mvLogOf ((constantCoeff_rescale_mv _ _).trans hu₁)]
      rw [← hexp_neg, ← expSubst_add _ hdiff₀ ((constantCoeff_rescale_mv _ _).trans hL₀),
        hsub_add, expSubst_mvLogOf hu₁]
    have hsub_Z := congrArg (fun f : MvPowerSeries (P.Φ s) ℂ_[P.d] ↦ f.subst Z) hexp_mul
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero z₀), map_mul,
      coe_substAlgHom (hasSubst_of_constantCoeff_zero z₀)] at hsub_Z
    change (expSubst (rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ ((1 : 𝓞 (P.E s)) : P.E s))) L -
        rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ ((-1 : 𝓞 (P.E s)) : P.E s))) L)).subst Z =
      seriesToCp h_sym_ser at h_sym_eq
    rw [hL1, hLm1] at h_sym_eq
    rw [h_sym_eq] at hsub_Z
    let h_inv : MvPowerSeries (P.Φ s) (valRingCp P.d) := h_sym_ser.invOfUnit 1
    have h_inv_mul : seriesToCp h_sym_ser * seriesToCp h_inv = 1 := by
      rw [← map_mul, mul_invOfUnit h_sym_ser 1 h_sym₁, map_one]
    have hZ_sym : (scalarFrame Z z₀ u (-1) / multipleFrame Z z₀ u 1).val = seriesToCp h_inv := by
      have hsc_m : (scalarFrame Z z₀ u (-1)).val = (rescale (fun _ ↦ (-1 : ℂ_[P.d])) u.val).subst Z := by
        rw [scalarFrame_val, subst_rescale_eq _ (hasSubst_of_constantCoeff_zero z₀)]
      have hmul_m : (multipleFrame Z z₀ u 1).val = u.val.subst Z := by
        rw [multipleFrame_val]; simp
      apply (multipleFrame Z z₀ u 1).isUnit.mul_right_inj.mp
      change (multipleFrame Z z₀ u 1).val * (scalarFrame Z z₀ u (-1) / multipleFrame Z z₀ u 1).val =
        (multipleFrame Z z₀ u 1).val * seriesToCp h_inv
      rw [← Units.val_mul, mul_div_cancel, hsc_m, hmul_m, ← hsub_Z,
        mul_right_comm, h_inv_mul, one_mul]
    refine ⟨h_inv.subst ψ, ?_⟩
    have hψ_sub : HasSubst ψ := hasSubst_of_constantCoeff_zero cψ
    have hψc_sub : HasSubst (fun σ ↦ seriesToCp (ψ σ)) := hψ_sub.map _
    have hsc_d : (scalarFrame Z_dec cL u (-1)).val = ((scalarFrame Z z₀ u (-1)).val).subst (fun σ ↦ seriesToCp (ψ σ)) := by
      rw [scalarFrame_val, scalarFrame_val, MvPowerSeries.subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun τ ↦ by simp [z₀]) hψc_sub]
      congr 1; funext τ; exact (MvPowerSeries.subst_smul hψc_sub _ _).symm
    have hmul_d : (multipleFrame Z_dec cL u 1).val = ((multipleFrame Z z₀ u 1).val).subst (fun σ ↦ seriesToCp (ψ σ)) := by
      rw [multipleFrame_val, multipleFrame_val, MvPowerSeries.subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun τ ↦ by simp [z₀]) hψc_sub]
      congr 1; funext τ; simp [Z_dec]
    have hdiv_d : Units.map (substAlgHom (R := ℂ_[P.d]) hψc_sub).toMonoidHom
        (scalarFrame Z z₀ u (-1) / multipleFrame Z z₀ u 1) =
        scalarFrame Z_dec cL u (-1) / multipleFrame Z_dec cL u 1 := by
      rw [map_div]
      congr 1
      · exact Units.ext ((substAlgHom_apply _ _).trans hsc_d.symm)
      · exact Units.ext ((substAlgHom_apply _ _).trans hmul_d.symm)
    have hval := congrArg Units.val hdiv_d
    change substAlgHom hψc_sub (scalarFrame Z z₀ u (-1) / multipleFrame Z z₀ u 1).val = _ at hval
    rw [substAlgHom_apply, hZ_sym, ← MvPowerSeries.map_subst hψ_sub] at hval
    exact hval
  -- Step 2: Obtain the unit predecessor coefficients via `exists_aux_unit_predCoeff_of_formalGroup_finrank`.
  have hT_sub : HasSubst T := hasSubst_of_constantCoeff_zero t₀
  have hφ_sub : HasSubst φ := hasSubst_of_constantCoeff_zero cφ
  have hψ_sub : HasSubst ψ := hasSubst_of_constantCoeff_zero cψ
  have hD_sub : HasSubst T_dec := hasSubst_of_constantCoeff_zero cD
  have hinv_T (j : P.Φ s) : (seriesToCp (ψ j)).subst T_dec = T j := by
    rw [show (seriesToCp (ψ j)).subst T_dec =
        ((seriesToCp (ψ j)).subst (fun l ↦ seriesToCp (φ l))).subst T from
      (MvPowerSeries.subst_comp_subst_apply (hφ_sub.map _) hT_sub _).symm,
      seriesToCp, ← MvPowerSeries.map_subst hφ_sub, ψφ, map_X, MvPowerSeries.subst_X hT_sub]
  have htrans (G : MvPowerSeries (P.Φ s) (valRingCp P.d)) :
      (seriesToCp (G.subst ψ)).subst T_dec = (seriesToCp G).subst T := by
    rw [seriesToCp, MvPowerSeries.map_subst hψ_sub,
      MvPowerSeries.subst_comp_subst_apply (hψ_sub.map _) hD_sub]
    exact congrArg (MvPowerSeries.subst · ((MvPowerSeries.map _) G)) (funext hinv_T)
  have cmD (a : 𝓞 (P.E s)) (j : P.Φ s) : ∃ G : MvPowerSeries (P.Φ s) (valRingCp P.d),
      rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T_dec j) = (seriesToCp G).subst T_dec := by
    choose N hN using endo a
    have cN (l) : constantCoeff (N l) = 0 := by
      apply Subtype.ext
      have h := congrArg constantCoeff (hN l)
      rw [constantCoeff_rescale_mv, Cubical.constantCoeff_subst_of_zero t₀, t₀] at h
      exact h.symm
    refine ⟨((φ j).subst N).subst ψ, ?_⟩
    rw [htrans, rescale_subst_eq _ hT_sub, funext hN, seriesToCp,
      MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero cN),
      MvPowerSeries.subst_comp_subst_apply ((hasSubst_of_constantCoeff_zero cN).map _) hT_sub]
  let κ := IsLocalRing.ResidueField (valRingCp P.d)
  let res : valRingCp P.d →+* κ := IsLocalRing.residue _
  obtain ⟨fd, small⟩ := dim
  have gp₀ (j : P.Φ s) : constantCoeff (Gp j) = 0 := by
    apply Subtype.ext
    have h := congrArg constantCoeff (pmul j)
    rw [constantCoeff_rescale_mv, Cubical.constantCoeff_subst_of_zero t₀, t₀] at h
    exact h.symm
  let iso : (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun j ↦ (Gp j).map res)) ≃ₐ[κ]
      (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun j ↦ (Mp j).map res)) := by
    refine CMDieudonne.algEquiv_quotient_of_strictEquiv
      (fun j ↦ (φ j).map res) (fun j ↦ (ψ j).map res) _ _
      (fun j ↦ by rw [constantCoeff_map, cφ, map_zero])
      (fun j ↦ by rw [constantCoeff_map, cψ, map_zero])
      (fun j ↦ by rw [constantCoeff_map, gp₀, map_zero])
      (fun j ↦ by rw [← MvPowerSeries.map_subst hψ_sub, φψ, map_X])
      (fun j ↦ by rw [← MvPowerSeries.map_subst hφ_sub, ψφ, map_X]) (fun j ↦ ?_)
    have cg (l) : constantCoeff ((Gp l).subst ψ) = 0 := constantCoeff_subst_eq_zero hψ_sub cψ (gp₀ l)
    rw [conj Gp pmul j, MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero cg)]
    congr 1; funext l; exact MvPowerSeries.map_subst hψ_sub (Gp l)
  have _ : FiniteDimensional κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun j ↦ (Mp j).map res)) :=
    iso.toLinearEquiv.finiteDimensional
  have hres (y : valRingCp P.d) : res y = 0 ↔ ‖(y : ℂ_[P.d])‖ < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_integer_iff_norm_eq_one]
    exact ⟨fun ne ↦ lt_of_le_of_ne y.property ne, fun lt ↦ lt.ne⟩
  obtain ⟨unitR, unitU⟩ := exists_aux_unit_predCoeff_of_formalGroup_finrank P s T_dec Z_dec Mp M_π
    cD strict cL inverse1 inverse2 place cmD mp mpl mps mpe piAct pil pis pie res hres
    (iso.toLinearEquiv.finrank_eq ▸ small)
  -- Step 3: Build unified Cartier charts `(t, ϖ_u, cc_u, Nl_u, N'_u, Y_unram)` and apply Theorem 3.
  obtain ⟨t, _, ϖ_u, cc_u, Nl_u, N'_u, Y_unram, ht_norm, _, _, _, _, _, _,
      hϖ_norm, hcc_unit, ht_eq, hN'_low, hNN', hNeq, hY₀, hY₁, hY_res, hY_fe⟩ :=
    exists_aux_cartier_charts_of_unit_predCoeff P s T_dec Mp M_π
      cD strict place equiv mp mpl mps mpe piAct pil pis pie unitR unitU
  have ht_u_ne (y : (unramWord P s).Mark) : t (eU y).val ≠ 0 := by
    have hP_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
    exact norm_ne_zero_iff.1 ((ht_norm (eU y).val).symm ▸ Real.rpow_pos_of_pos hP_pos _).ne'
  have hNl_low (y : (unramWord P s).Mark) (d : (unramWord P s).Mark →₀ ℕ) (hd : d.degree < 2) :
      coeff d (seriesToCp (Nl_u y)) = 0 := by
    have hq : 2 ≤ P.d ^ (unramWord P s).predExp y :=
      P.d_prime.two_le.trans (Nat.le_self_pow (by rw [NativeCMWord.predExp]; omega) P.d)
    change ((coeff d (Nl_u y) : valRingCp P.d) : ℂ_[P.d]) = 0
    rw [hNN' y, map_add, map_neg, coeff_X_pow, coeff_smul, hN'_low y d hd, ite_eq_right,
      neg_zero, mul_zero, add_zero]
    · rfl
    · rintro rfl; rw [Finsupp.degree_single] at hd; omega
  have hY_eq (η : auxFullTorus P s) (y : (unramWord P s).Mark) :
      rescale (fun j : (unramWord P s).Mark ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]))
          (seriesToCp (Y_unram y)) =
        (embAuxTorusWeight P s (Φ (eU y).val) η : ℂ_[P.d]) • seriesToCp (Y_unram y) := by
    refine rescale_eq_smul_of_functionalEquation (fun j ↦ seriesToCp (Nl_u j)) hNl_low
      (fun j ↦ seriesToCp (Y_unram j)) (fun j ↦ congrArg Subtype.val (hY₀ j))
      (fun j d hd ↦ by
        change ((coeff d (Y_unram j) : valRingCp P.d) : ℂ_[P.d]) = _
        rw [hY₁ j d hd, coeff_X, coeff_X]; split_ifs <;> rfl)
      hY_fe (fun j ↦ (embAuxTorusWeight P s (Φ (eU j).val) η : ℂ_[P.d]))
      (fun _ ↦ Units.ne_zero _) (hNeq η) y
  obtain ⟨Fc, U_mul, D, H₀, hFc₁, hFc_Y, hu_eq, hU₁, hpow, hFmul⟩ :=
    exists_unramified_mul_of_separated_chart P s T_dec Z_dec cD strict cL inverse1 inverse2 place
      equiv u hu₁ hadd_dec hcube_dec hsym_dec (fun y ↦ t (eU y).val) ht_u_ne
      Nl_u N'_u Y_unram hN'_low hNN' hY₀ hY₁ hY_res hY_fe
  rw [hu_val] at hFc_Y hu_eq
  exact ⟨t, ϖ_u, cc_u, Nl_u, N'_u, Y_unram, Fc, U_mul, D, H₀,
    ht_norm, hϖ_norm, hcc_unit, ht_eq, hN'_low, hNN', hNeq,
    hY₀, hY₁, hY_eq, hY_fe, hFc₁, hFc_Y, hu_eq, hU₁, hpow, hFmul⟩

end PhysicalJointStageUnramifiedMul

end ERH.AuxPrimeUnramifiedFormalGroup
