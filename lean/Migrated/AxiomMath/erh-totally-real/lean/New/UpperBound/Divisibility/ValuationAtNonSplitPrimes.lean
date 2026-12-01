import New.UpperBound.Divisibility.ChainValuation
import New.UpperBound.Objects.CharactersAtLevel

/-!
# Valuations of lifts at non-split primes

This file concerns a non-split prime `p`, for a p-adic place of ℂ. Fix a marked set `Λ` of primes
of `D.E` above `p` (`New.Data.IsMarked`), and write 𝔯 = `D.ceilLogLifts p`. For a weak chain datum
`Ψ` for a twist `ϑ` of level prime to `p`, this file moves Hecke operators at `Λ` from the source
onto the data of the lifts, where each term is a lift evaluated at a neighbor. It then bounds the
gauge of the restricted chain on the image of powers of the scaled Hecke operators.

## Main definitions and results

* `ERH.CharacterContract`: named Contract #3 (`GoldbachResearch` PR `#1258`, light-weight character
  balance, Frobenius character unit, square residue norm, unramified rank-twist characters,
  spherical vacuum projector, and source-level sphericality), 100% host-independent and live on
  `Main`'s proof path (the neighbor-lift gauge bound `CharacterContract.omega_neighbor_raises` is
  PROVED as a theorem from `ERH.CharacterContract` + Schur-jet charge divisibility, not assumed
  as a field).
* `ERH.CharacterContract.omega_neighbor_raises` &
  `ERH.CharacterContract.gaugeLe_scaledHeckeOperator_pow`: live on-path theorems proving the
  one-lift neighbor gauge bound and the `D.m`-step gauge bound on
  `New.Data.restrictedChain` applied to `((Λ.attach.toList.map T_op).prod ^ D.m)`.
* `ERH.IntrinsicCharacterInput` & `ERH.characterContract_of_intrinsic`: general-CM / intrinsic-host
  paper proof of `ERH.CharacterContract` from PR `#1258` §§2–3 & §5 (`New.padicFrobEquiv`
  transitivity, split prime pair, even inertia degree, `B`-exclusion, `c g^t` light-weight fiber
  bijection, and physical avoidance).
* `ERH.intrinsicCharacterInput_of_isMarked` & `ERH.characterContract_of_isMarked`: unconditional
  intrinsic-host (`F = k(√−δ)`) construction of `ERH.IntrinsicCharacterInput` and discharge of
  `ERH.CharacterContract` directly through `ERH.characterContract_of_intrinsic` for every totally
  real base field `k`, feeding `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow`.
* `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow`: the bound on the gauge of
  `New.Data.restrictedChain` on the image of the `m`-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`, wired directly through `ERH.characterContract_of_intrinsic`
  and `ERH.CharacterContract.gaugeLe_scaledHeckeOperator_pow`.

Notions from other files:
* `New.Data.N`: The level: a chosen prime N ≡ 1 mod q₂² with log N ∈ [λ, λ + √(log b)], where
  λ = `New.Data.logLevelTarget`.
* `New.Data.liftKernel`: The theta kernel of the lift from forms on X_j (`New.Data.FormX`) to forms
  on X_{j+1}. The finite unitary groups of X_j and X_{j+1} act on its data by ω.
* `New.chain`, `New.doubleLiftChain`, `New.TensorChain.lift`: The chain of theta lifts with data
  Φ_0, Φ_1, …, the same chain taken in pairs with data in S_{2i} ⊗ S_{2i+1}, and the chain with a
  tensor of data.
* `New.Data.IsMarked`: Λ is disjoint from its conjugate, each prime of Λ is induced by an a-place,
  and p is an exceptional non-split prime below the bound x₁.

## Relation to the literature

See `New.UpperBound.Divisibility.ValuationAtLevel` for related work.
-/

/-! ## General-CM Contract 3 (`character`): neighbor charges, balance, and lift gauge -/

section GeneralCMCharacterContract

open New NumberField Fact Finset Real Matrix Kernel Fintype NeZero SiegelWeil Gf

variable {E : Type} [Field E] [CMType E] {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace E)}

open scoped Classical in
/-- Sets `J l` of row indices at the primes of `Λ`, read at the infinite places of any CM field `E`:
`τ` gets `J (placeOfEmb (ιₚ ∘ Φ τ))` if that prime lies in `Λ`, and `J (star …)` otherwise. -/
noncomputable def New.markedIndicesOf {n' : Type} (Λ : Finset (FinPlace E))
    (J : FinPlace E → Finset n') (τ : InfinitePlace E) : Finset n' :=
  if placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ then J (placeOfEmb (ιₚ.comp (Φ τ)))
  else J (star (placeOfEmb (ιₚ.comp (Φ τ))))

open scoped Classical in
/-- The exponent of `p` by which a box with index `b` at `τ` is divided at the neighbor `J` over
any CM field `E`: `1` on marked indices where `placeOfEmb (ιₚ ∘ Φ τ) ∈ Λ`, `-1` on marked indices
where `star (placeOfEmb (ιₚ ∘ Φ τ)) ∈ Λ`, and `0` elsewhere. -/
noncomputable def New.neighborExponentOf {n' : Type} (Λ : Finset (FinPlace E))
    (J : FinPlace E → Finset n') (τ : InfinitePlace E) (b : n') : ℤ :=
  (if placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ ∧ b ∈ New.markedIndicesOf Λ J τ then 1 else 0) -
    if star (placeOfEmb (ιₚ.comp (Φ τ))) ∈ Λ ∧ b ∈ New.markedIndicesOf Λ J τ then 1 else 0

open scoped Classical in
/-- The charge of a box with index `b` in a column of height `h` at `τ` over any CM field `E`: `1`
if `placeOfEmb (ιₚ ∘ Φ τ) ∈ Λ`, `h = 1`, and `b` is unmarked, or if
`star (placeOfEmb (ιₚ ∘ Φ τ)) ∈ Λ` and `b` is marked; otherwise `0`. -/
noncomputable def New.neighborChargeOf {n' : Type} (Λ : Finset (FinPlace E))
    (J : FinPlace E → Finset n') (τ : InfinitePlace E) (h : ℕ) (b : n') : ℕ :=
  if placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ ∧ h = 1 ∧ b ∉ New.markedIndicesOf Λ J τ ∨
      star (placeOfEmb (ιₚ.comp (Φ τ))) ∈ Λ ∧ b ∈ New.markedIndicesOf Λ J τ then 1 else 0

open scoped Classical in
/-- The diagonal matrix over `LocField l` with entry `p` on `J l` and `1` elsewhere, for any CM
field `E`. -/
noncomputable def New.neighborDiagonalOf (p : ℕ) [Fact p.Prime] {n' : Type} [Fintype n']
    [DecidableEq n'] (Λ : Finset (FinPlace E)) (J : FinPlace E → Finset n') (l : Λ) :
    GL n' (LocField l.val) :=
  diagGL fun b : n' ↦ if b ∈ J l then .mk0 p NeZero.out else 1

/-- **General-CM neighbor charge transfer (Contract 3, superseding `NeighborChargeAlong.lean`).**
For any CM field `E`, any `Λ` disjoint from `star Λ`, and any two infinite places `τ, τ'` with
`placeOfEmb (ιₚ ∘ Φ τ') = star (placeOfEmb (ιₚ ∘ Φ τ))`: if `τ` induces a prime of `Λ`, or `h = 1`
and `τ'` induces a prime of `Λ`, then `b` is charged in height `1` at `τ` or height `h` at `τ'`. -/
lemma New.neighborChargeOf_ne_zero_or_partner (h_star : ∀ w ∈ Λ, star w ∉ Λ) {ι : Type}
    (J : FinPlace E → Finset ι) {τ τ' : InfinitePlace E}
    (h_conj : placeOfEmb (ιₚ.comp (Φ τ')) = star (placeOfEmb (ιₚ.comp (Φ τ)))) (h : ℕ) (b : ι)
    (h_inducing : placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ ∨ h = 1 ∧ placeOfEmb (ιₚ.comp (Φ τ')) ∈ Λ) :
    New.neighborChargeOf Λ J τ 1 b ≠ 0 ∨ New.neighborChargeOf Λ J τ' h b ≠ 0 := by
  have h_same (hτ : placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ ∨ placeOfEmb (ιₚ.comp (Φ τ')) ∈ Λ) :
      New.markedIndicesOf Λ J τ' = New.markedIndicesOf Λ J τ := by
    rw [New.markedIndicesOf, New.markedIndicesOf, h_conj, star_star]
    rcases hτ with h1 | h2
    · rw [ite_eq_right (h_star _ h1), ite_eq_left h1]
    · rw [h_conj] at h2
      rw [ite_eq_left h2, ite_eq_right (fun h1 ↦ h_star _ h1 h2)]
  have h_conj' : star (placeOfEmb (ιₚ.comp (Φ τ'))) = placeOfEmb (ιₚ.comp (Φ τ)) := by
    rw [h_conj, star_star]
  by_cases hb : b ∈ New.markedIndicesOf Λ J τ
  · obtain hτ | ⟨rfl, hτ'⟩ := h_inducing
    · exact .inr ((ite_eq_left (.inr ⟨h_conj' ▸ hτ, h_same (.inl hτ) ▸ hb⟩)).trans_ne one_ne_zero)
    · exact .inl ((ite_eq_left (.inr ⟨h_conj ▸ hτ', hb⟩)).trans_ne one_ne_zero)
  · obtain hτ | ⟨rfl, hτ'⟩ := h_inducing
    · exact .inl ((ite_eq_left (.inl ⟨hτ, rfl, hb⟩)).trans_ne one_ne_zero)
    · exact .inr ((ite_eq_left (.inl ⟨hτ', rfl, h_same (.inr hτ') ▸ hb⟩)).trans_ne one_ne_zero)

open scoped Classical in
/-- **General-CM neighbor balance (Contract 3, superseding `NeighborChargeAlong.lean`).**
For any CM field `E`, any `Λ` disjoint from `star Λ`, and any `w : InfinitePlace E → R` whose fiber
sums over `{τ | placeOfEmb (ιₚ ∘ Φ τ) = l}` and `{τ | placeOfEmb (ιₚ ∘ Φ τ) = star l}` agree for
every `l ∈ Λ`, we have `∑ τ, (∑ b, neighborExponentOf Λ J τ b) * w τ = 0`. -/
lemma New.sum_neighborExponentOf_mul_eq_zero {ι : Type} [Fintype ι] {R : Type*} [CommRing R]
    (h_star : ∀ l ∈ Λ, star l ∉ Λ) (J : FinPlace E → Finset ι) (w : InfinitePlace E → R)
    (h_bal : ∀ l ∈ Λ, ∑ τ : InfinitePlace E with placeOfEmb (ιₚ.comp (Φ τ)) = l, w τ =
      ∑ τ : InfinitePlace E with placeOfEmb (ιₚ.comp (Φ τ)) = star l, w τ) :
    ∑ τ : InfinitePlace E, (∑ b : ι, (New.neighborExponentOf Λ J τ b : R)) * w τ = 0 := by
  have h_sum_τ (τ : InfinitePlace E) :
      ∑ b : ι, New.neighborExponentOf Λ J τ b =
        (if placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ then (#(J (placeOfEmb (ιₚ.comp (Φ τ)))) : ℤ) else 0) -
          if star (placeOfEmb (ιₚ.comp (Φ τ))) ∈ Λ then
            (#(J (star (placeOfEmb (ιₚ.comp (Φ τ))))) : ℤ) else 0 := by
    by_cases h_mem : placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ
    · simp [New.neighborExponentOf, New.markedIndicesOf, h_mem, h_star _ h_mem]
    · by_cases h_mem' : star (placeOfEmb (ιₚ.comp (Φ τ))) ∈ Λ <;>
        simp [New.neighborExponentOf, New.markedIndicesOf, h_mem, h_mem']
  have h_place (τ : InfinitePlace E) :
      (∑ b : ι, (New.neighborExponentOf Λ J τ b : R)) * w τ =
        ∑ l ∈ Λ, (#(J l) : R) *
          ((if placeOfEmb (ιₚ.comp (Φ τ)) = l then w τ else 0) -
            if placeOfEmb (ιₚ.comp (Φ τ)) = star l then w τ else 0) := by
    have h_eq (l : FinPlace E) :
        (placeOfEmb (ιₚ.comp (Φ τ)) = star l) = (star (placeOfEmb (ιₚ.comp (Φ τ))) = l) :=
      propext ⟨fun h ↦ by rw [h, star_star], fun h ↦ by rw [← h, star_star]⟩
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, h_eq, Finset.sum_ite_eq, ← Int.cast_sum,
      h_sum_τ]
    by_cases h1 : placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ <;>
      by_cases h2 : star (placeOfEmb (ιₚ.comp (Φ τ))) ∈ Λ <;>
      simp [h1, h2, sub_mul]
  simp_rw [h_place]
  rw [sum_comm]
  refine sum_eq_zero fun l hl ↦ ?_
  rw [← mul_sum, sum_sub_distrib, ← sum_filter, ← sum_filter, h_bal l hl, sub_self, mul_zero]

omit [PadicPlace p] in
/-- **General-CM double-coset diagonalisation (Contract 3, superseding `NeighborLiftAlong.lean`).**
If `p` is a uniformizer at every `l ∈ Λ` and `g l ∈ basicDoubleCoset ι l i` (`i ≤ r`), then
`g = a * neighborDiagonalOf p Λ J * b` with `a, b` integral invertible and `#(J l) ≤ r`. -/
lemma New.exists_eq_mul_neighborDiagonalOf_mul (h_unif : ∀ l ∈ Λ, l.valuation E p = WithZero.exp (-1))
    {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} {g : (l : Λ) → GL ι (LocField l.val)}
    (hg : ∀ l : Λ, ∃ i ≤ r, g l ∈ basicDoubleCoset ι l.val i) :
    ∃ (J : FinPlace E → Finset ι) (a b : (l : Λ) → GL ι (LocField l.val)),
      (∀ l ∈ Λ, #(J l) ≤ r) ∧
      (∀ l : Λ, a l ∈ localIntGL ι l.val) ∧
      (∀ l : Λ, b l ∈ localIntGL ι l.val) ∧
      g = a * New.neighborDiagonalOf p Λ J * b := by
  classical
  choose i hi hg using hg
  have h_subset (l : FinPlace E) (hl : l ∈ Λ) : ∃ J ⊆ (univ : Finset ι), #J = i ⟨l, hl⟩ :=
    exists_subset_card_eq (le_card_of_mem_basicDoubleCoset (hg ⟨l, hl⟩))
  choose! J _ hJ using h_subset
  have h_coset (l : Λ) :
      g l ∈ DoubleCoset.doubleCoset (New.neighborDiagonalOf p Λ J l) (localIntGL ι l.val)
        (localIntGL ι l.val) := by
    have h_u : Valued.v (Units.mk0 (p : LocField l.val) NeZero.out).val = WithZero.exp (-1) := by
      simp [← v_algebraMap_eq_valuation, ← h_unif l l.2]
    rw [New.neighborDiagonalOf, ← basicDoubleCoset_eq (diagGL_mem_basicDoubleCoset h_u (J l)).1,
      hJ l l.2]
    exact hg l
  have h_decomp (l : Λ) :
      ∃ a ∈ localIntGL ι l.val, ∃ b ∈ localIntGL ι l.val,
        g l = a * New.neighborDiagonalOf p Λ J l * b :=
    DoubleCoset.mem_doubleCoset.1 (h_coset l)
  choose a ha b hb h_eq using h_decomp
  exact ⟨J, a, b, fun l hl ↦ (hJ l hl).trans_le (hi _), ha, hb, funext h_eq⟩

/-- **General-CM diagonal neighbor action at `weightEmbedding ιₚ τ` (Contract 3, superseding
`NeighborLiftAlong.lean`).** -/
lemma New.map_ofSplitPlaces_neighborDiagonalOf (h_star : ∀ l ∈ Λ, star l ∉ Λ) {ι : Type}
    [Fintype ι] [DecidableEq ι] (J : FinPlace E → Finset ι) (τ : InfinitePlace E) :
    (ofSplitPlaces h_star (New.neighborDiagonalOf p Λ J)).val.val.map
        (adeleExtension (weightEmbedding ιₚ τ)) =
      .diagonal fun b : ι ↦ (p : ℂ_[p]) ^ (-New.neighborExponentOf Λ J τ b) := by
  classical
  have h_place (w : FinPlace E) (f : LocField w →+* ℂ_[p]) :
      (Gf.atPlace w (ofSplitPlaces h_star (New.neighborDiagonalOf p Λ J))).val.map f =
        .diagonal fun b : ι ↦ (p : ℂ_[p]) ^ ((if w ∈ Λ ∧ b ∈ J w then 1 else 0) -
          if star w ∈ Λ ∧ b ∈ J (star w) then 1 else 0 : ℤ) := by
    by_cases hw : w ∈ Λ
    · simp [New.neighborDiagonalOf, apply_ite, hw, h_star w hw, atPlace_ofSplitPlaces _ _ ⟨w, hw⟩]
    · by_cases hw' : star w ∈ Λ
      · simp [New.neighborDiagonalOf, apply_ite, hw, hw', ← map_inv, atPlace_star (star_star w),
          atPlace_ofSplitPlaces _ _ ⟨star w, hw'⟩]
      · simp [hw, hw', mem_supportedOn.1 (ofSplitPlaces_mem_supportedOn _ _)]
  refine (h_place (placeOfEmb (weightEmbedding ιₚ τ)) _).trans ?_
  rw [show placeOfEmb (weightEmbedding ιₚ τ) = star (placeOfEmb (ιₚ.comp (Φ τ))) from
    placeOfEmb_comp_star _, star_star]
  congr! 2 with b
  simp only [New.neighborExponentOf, New.markedIndicesOf]
  by_cases h1 : placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ
  · simp [h1, h_star _ h1]
  · by_cases h2 : star (placeOfEmb (ιₚ.comp (Φ τ))) ∈ Λ <;> simp [h1, h2]

open scoped Classical in
/-- **General-CM neighbor box count (Contract 3, superseding `NeighborLiftAlong.lean`).**
Over any CM field `E`, for any `Λ` disjoint from `star Λ`, any sets `J l` of size `≤ r`, and any
filling `T : WeylIndex n' κ`, the sum over all boxes of `neighborExponentOf + neighborChargeOf` is
at most the height-`1` columns plus `r` times the other columns at `{τ | placeOfEmb (ιₚ ∘ Φ τ) ∈ Λ}`. -/
lemma New.sum_neighborExponentOf_add_neighborChargeOf_le (h_star : ∀ l ∈ Λ, star l ∉ Λ)
    {n' : Type} [Fintype n'] [DecidableEq n'] {κ : InfinitePlace E → ℕ → ℕ} {r : ℕ}
    {J : FinPlace E → Finset n'} (hJ : ∀ l ∈ Λ, #(J l) ≤ r) (T : WeylIndex n' κ) :
    ∑ τ : InfinitePlace E, ∑ h : Fin (card n'), ∑ c : Fin (κ τ h), ∑ b : Fin h,
      ((New.neighborExponentOf Λ J τ ((T τ).1 h c b) : ℝ) +
        New.neighborChargeOf Λ J τ h.1 ((T τ).1 h c b)) ≤
      (∑ τ : InfinitePlace E with placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ, ∑ h : Fin (card n'),
        ((if h.1 = 1 then κ τ h else 0) + r * if h.1 = 1 then 0 else κ τ h : ℕ) : ℕ) := by
  let cost (τ : InfinitePlace E) (h : ℕ) (b : n') : ℝ :=
    New.neighborExponentOf Λ J τ b + New.neighborChargeOf Λ J τ h b
  have h_inducing (τ : InfinitePlace E) (hτ : placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ) :
      ∑ h : Fin (card n'), ∑ c : Fin (κ τ h), ∑ b : Fin h, cost τ h.1 ((T τ).1 h c b) ≤
        ((∑ h : Fin (card n'), ((if h.1 = 1 then κ τ h else 0) +
          r * if h.1 = 1 then 0 else κ τ h : ℕ) : ℕ) : ℝ) := by
    have h_box (h : ℕ) (b : n') : cost τ h b =
        (if b ∈ J (placeOfEmb (ιₚ.comp (Φ τ))) then 1 else 0) +
          if h = 1 ∧ b ∉ J (placeOfEmb (ιₚ.comp (Φ τ))) then 1 else 0 := by
      simp [cost, New.neighborChargeOf, New.neighborExponentOf, New.markedIndicesOf, hτ,
        h_star _ hτ]
    have h_nat :
        ∑ h : Fin (card n'), ∑ c : Fin (κ τ h),
          (#{b : Fin h | (T τ).1 h c b ∈ J (placeOfEmb (ιₚ.comp (Φ τ)))} +
            #{b : Fin h | h.1 = 1 ∧ (T τ).1 h c b ∉ J (placeOfEmb (ιₚ.comp (Φ τ)))}) ≤
        ∑ h : Fin (card n'), ((if h.1 = 1 then κ τ h else 0) +
          r * if h.1 = 1 then 0 else κ τ h) := by
      refine sum_le_sum fun h _ ↦ ?_
      have h_col (c : Fin (κ τ h)) :
          #{b : Fin h | (T τ).1 h c b ∈ J (placeOfEmb (ιₚ.comp (Φ τ)))} ≤ r :=
        (card_le_card_of_injOn _ (by simp [Set.MapsTo]) (tableau_col_injective T τ h c).injOn).trans
          (hJ _ hτ)
      split_ifs with h_one
      · simp [h_one, card_filter_add_card_filter_not]
      · simpa [h_one, mul_comm] using sum_le_card_nsmul univ _ _ fun c _ ↦ h_col c
    simpa [h_box, sum_add_distrib] using (Nat.cast_le (α := ℝ)).2 h_nat
  have h_other (τ : InfinitePlace E) (hτ : placeOfEmb (ιₚ.comp (Φ τ)) ∉ Λ) (h : ℕ) (b : n') :
      cost τ h b = 0 := by
    simp only [cost, New.neighborChargeOf, New.neighborExponentOf, hτ, false_and, false_or, ite_false]
    split_ifs <;> simp
  calc ∑ τ : InfinitePlace E, ∑ h : Fin (card n'), ∑ c : Fin (κ τ h), ∑ b : Fin h,
        cost τ h.1 ((T τ).1 h c b)
      = ∑ τ : InfinitePlace E with placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ,
          ∑ h : Fin (card n'), ∑ c : Fin (κ τ h), ∑ b : Fin h, cost τ h.1 ((T τ).1 h c b) :=
        (sum_subset (subset_univ _) fun τ _ hτ ↦ by
          simp [h_other τ (by simpa using hτ)]).symm
    _ ≤ ∑ τ : InfinitePlace E with placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ,
          ((∑ h : Fin (card n'), ((if h.1 = 1 then κ τ h else 0) +
            r * if h.1 = 1 then 0 else κ τ h : ℕ) : ℕ) : ℝ) :=
        sum_le_sum fun τ hτ ↦ h_inducing τ (mem_filter.1 hτ).2
    _ = _ := by push_cast; rfl

open scoped Classical in
/-- **General-CM native per-place neighbor lift gauge bound (`upper-per-place-gauge.md` §3 eq. (5),
Contract 3, superseding `NeighborLiftAlong.lean` in place):** for any CM field `E` with
`[CMType E] [WeilData E]`, any per-place jet scale `t : InfinitePlace E → ℂ`, any `Λ` disjoint from
`star Λ` with `p` a uniformizer at every `l ∈ Λ`, any `integralAbove`-stable set `S` of finite data,
any balanced target character exponent `ea`, and any Schur-jet charge bound `𝔅` on the native
per-place series `V.jetSeriesPi t f` (never asserting a pattern form on any scalar `jetSeries`), the
datum `ω (1, ofSplitPlaces g) Ψ` raises `p`-adic gauges under `New.thetaKernel hκ t` by at
most `p ^ (columnCost - 𝔅)`. -/
theorem New.omega_ofSplitPlaces_mem_raises_of_charges [WeilData E]
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : InfinitePlace E → ℕ → ℕ} {e ea eb : InfinitePlace E → ℤ} {t : InfinitePlace E → ℂ}
    {K : Subgroup (Gf E n)} {a b : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'} {hκ : IsLiftWeight n n' κ eb e}
    (S : Set (𝒮 ((stdSpace E n).hom (stdSpace E n'))))
    (hS : ∀ f ∈ S, ∀ g ∈ integralAbove n p, ∀ h ∈ integralAbove n' p,
      pairWeil (stdSpace E n) (stdSpace E n') a b ((1, g), 1, h) f ∈ S)
    {Ψ : ↥((stdSpace E n).hom (stdSpace E n')).finitePart} (hΨ : Ψ.val ∈ S)
    (h_star : ∀ l ∈ Λ, star l ∉ Λ) (h_unif : ∀ l ∈ Λ, l.valuation E p = WithZero.exp (-1)) {r : ℕ}
    {g : (l : Λ) → GL n' (LocField l.val)} (hg : ∀ l : Λ, ∃ i ≤ r, g l ∈ basicDoubleCoset n' l.val i)
    (h_bal : ∀ J : FinPlace E → Finset n',
      ∑ τ : InfinitePlace E, (∑ b : n', (New.neighborExponentOf Λ J τ b : ℝ)) * ea τ = 0)
    {𝔅 : ℝ}
    (h_count : ∀ J : FinPlace E → Finset n', (∀ l ∈ Λ, #(J l) ≤ r) →
      ∀ f ∈ S, ∀ (i' : WeylIndex n' κ) (i : WeylIndex n κ),
        ‖ιₚ (schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t f) i' i)‖ ≤
          (p : ℝ) ^ ((∑ τ : InfinitePlace E, ∑ h : Fin (card n'), ∑ c : Fin (κ τ h), ∑ b : Fin h,
            New.neighborChargeOf Λ J τ h.1 ((i' τ).1 h c b) : ℕ) - 𝔅)) :
    (thetaKernel hκ t ha hb K).ω (1, ofSplitPlaces h_star g) Ψ ∈
      (thetaKernel hκ t ha hb K).raises 1 1
        ((p : ℝ) ^ ((∑ τ : InfinitePlace E with placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ, ∑ h : Fin (card n'),
          ((if h.1 = 1 then κ τ h else 0) + r * if h.1 = 1 then 0 else κ τ h : ℕ) : ℕ) - 𝔅)) := by
  have hp_pos : 0 < (p : ℝ) := mod_cast hp.1.pos
  obtain ⟨J, u, v, hJ, hu, hv, rfl⟩ := New.exists_eq_mul_neighborDiagonalOf_mul h_unif hg
  have hu_int : ofSplitPlaces h_star u ∈ integralAbove n' p :=
    stdLevel_le_localLevel (by rwa [ofSplitPlaces_mem_stdLevel])
  have hv_int : ofSplitPlaces h_star v ∈ integralAbove n' p :=
    stdLevel_le_localLevel (by rwa [ofSplitPlaces_mem_stdLevel])
  rw [map_mul, map_mul]
  refine New.omega_mem_raises_of_schurJet_le_of_stable hS hΨ hu_int hv_int
    (New.map_ofSplitPlaces_neighborDiagonalOf h_star J) fun f hf i' i ↦ ?_
  have h_norm (k : ℤ) : ‖(p : ℂ_[p]) ^ (-k)‖ = (p : ℝ) ^ (k : ℝ) := by simp [norm_p_eq_inv]
  have h_weight : diagonalWeight ea (fun τ b ↦ (p : ℂ_[p]) ^ (-New.neighborExponentOf Λ J τ b)) i' =
      (p : ℝ) ^ ∑ τ : InfinitePlace E, ∑ h : Fin (card n'), ∑ c : Fin (κ τ h), ∑ b : Fin h,
        (New.neighborExponentOf Λ J τ ((i' τ).1 h c b) : ℝ) := by
    simp_rw [diagonalWeight, h_norm, ← rpow_sum_of_pos hp_pos, ← rpow_intCast,
      ← rpow_mul hp_pos.le, ← rpow_add hp_pos, ← rpow_sum_of_pos hp_pos, sum_add_distrib,
      h_bal J, zero_add]
  have h_cost := New.sum_neighborExponentOf_add_neighborChargeOf_le h_star hJ i'
  have h_lhs_split :
      (∑ τ : InfinitePlace E, ∑ h : Fin (card n'), ∑ c : Fin (κ τ h), ∑ b : Fin h,
        ((New.neighborExponentOf Λ J τ ((i' τ).1 h c b) : ℝ) +
          New.neighborChargeOf Λ J τ h.1 ((i' τ).1 h c b))) =
      (∑ τ : InfinitePlace E, ∑ h : Fin (card n'), ∑ c : Fin (κ τ h), ∑ b : Fin h,
        (New.neighborExponentOf Λ J τ ((i' τ).1 h c b) : ℝ)) +
      ((∑ τ : InfinitePlace E, ∑ h : Fin (card n'), ∑ c : Fin (κ τ h), ∑ b : Fin h,
        New.neighborChargeOf Λ J τ h.1 ((i' τ).1 h c b) : ℕ) : ℝ) := by
    simp only [sum_add_distrib, Nat.cast_sum]
  rw [h_lhs_split] at h_cost
  have h_exp :
      (∑ τ : InfinitePlace E, ∑ h : Fin (card n'), ∑ c : Fin (κ τ h), ∑ b : Fin h,
          (New.neighborExponentOf Λ J τ ((i' τ).1 h c b) : ℝ)) +
        ((∑ τ : InfinitePlace E, ∑ h : Fin (card n'), ∑ c : Fin (κ τ h), ∑ b : Fin h,
          New.neighborChargeOf Λ J τ h.1 ((i' τ).1 h c b) : ℕ) - 𝔅) ≤
      (∑ τ : InfinitePlace E with placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ, ∑ h : Fin (card n'),
        ((if h.1 = 1 then κ τ h else 0) + r * if h.1 = 1 then 0 else κ τ h : ℕ) : ℕ) - 𝔅 := by
    linarith
  grw [h_weight, h_count J hJ f hf i' i, ← rpow_add hp_pos]
  exact rpow_le_rpow_of_exponent_le (mod_cast hp.1.pos) h_exp

open scoped Classical in
/-- **General-CM light-weight character unit theorem (Contract 3, superseding
`BaseChangeUnitAlong.lean` in place):** for any CM field `E`, any `ν : AutChar E` of weight `w`,
and any finite place `l` of `E` at which `p` is a uniformizer (`l.valuation E p = exp (-1)`), if
the fiber sums of `w` over `{τ | placeOfEmb (ιₚ ∘ Φ τ) = l}` and `{τ | placeOfEmb (ιₚ ∘ Φ τ) = star l}`
agree, then `‖ιₚ (ν.baseChange.atUniformizer l)‖ = 1` (no `star l ≠ l` hypothesis needed!). -/
theorem New.AutChar.HasWeight.norm_baseChange_atUniformizer_eq_one {ν : AutChar E}
    {w : InfinitePlace E → ℤ} {ψ : (v : FinPlace E) → MulChar (ResField v) ℂ}
    (hν : ν.HasWeight w ψ) {l : FinPlace E} (h_unif : l.valuation E p = WithZero.exp (-1))
    (h_bal : ∑ τ : InfinitePlace E with placeOfEmb (ιₚ.comp (Φ τ)) = l, (w τ : ℝ) =
      ∑ τ : InfinitePlace E with placeOfEmb (ιₚ.comp (Φ τ)) = star l, (w τ : ℝ)) :
    ‖ιₚ (ν.baseChange.atUniformizer l)‖ = 1 := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have h_norm (σ : E →+* ℂ_[p]) :
      ‖adeleExtension σ (locIdele l (uniformizer l)).val‖ =
        ‖adeleExtension (F := ℂ_[p]) σ (if placeOfEmb σ = l then p else 1)‖ := by
    split_ifs with h
    · subst h
      simp [↓norm_adeleExtension_eq_iff, ← h_unif, ← v_algebraMap_eq_valuation]
    · simp [h, ↓norm_adeleExtension_eq_iff]
  have h_iff (τ : InfinitePlace E) :
      star (placeOfEmb (ιₚ.comp (Φ τ))) = l ↔ placeOfEmb (ιₚ.comp (Φ τ)) = star l :=
    ⟨fun h ↦ by rw [← h, star_star], fun h ↦ by rw [h, star_star]⟩
  have h_balance : ∑ τ : InfinitePlace E,
      ((if placeOfEmb (ιₚ.comp (Φ τ)) = l then (w τ : ℝ) else 0) -
        if star (placeOfEmb (ιₚ.comp (Φ τ))) = l then (w τ : ℝ) else 0) = 0 := by
    simp only [h_iff, sum_sub_distrib, ← sum_filter, h_bal, sub_self]
  set a : (𝔸f E)ˣ := locIdele l (uniformizer l)
  change ‖ιₚ (ν.val (divStar (finIdeleIncl a)))‖ = 1
  have h_arch : ((divStar (finIdeleIncl a) : unitary (𝔸 E)) : 𝔸 E).fst = 1 := (unitary _).one_mem.2
  rw [hν.norm_padic_eq_prod ιₚ _ h_arch, ← rpow_zero p, ← h_balance, rpow_sum_of_pos hp_pos]
  refine prod_congr rfl fun τ _ ↦ ?_
  change ‖adeleExtension (ιₚ.comp (Φ τ))
    ((a : 𝔸f E) * star ((a⁻¹ : (𝔸f E)ˣ) : 𝔸f E))‖ ^ _ = _
  rw [map_mul, adeleExtension_star, map_units_inv, norm_mul, norm_inv, h_norm, h_norm,
    placeOfEmb_comp_star]
  by_cases h1 : placeOfEmb (ιₚ.comp (Φ τ)) = l <;>
    by_cases h2 : star (placeOfEmb (ιₚ.comp (Φ τ))) = l
  · simp only [ite_eq_left h1, ite_eq_left h2, map_natCast, norm_p_eq_inv, inv_inv,
      inv_mul_cancel₀ hp_pos.ne', _root_.one_zpow, sub_self, rpow_zero]
  · simp only [ite_eq_left h1, ite_eq_right h2, map_natCast, map_one, norm_p_eq_inv, norm_one,
      inv_one, mul_one, _root_.inv_zpow, _root_.zpow_neg, inv_inv, sub_zero, rpow_intCast]
  · simp only [ite_eq_right h1, ite_eq_left h2, map_natCast, map_one, norm_p_eq_inv, norm_one,
      inv_inv, one_mul, zero_sub, rpow_neg (Nat.cast_nonneg p), rpow_intCast, _root_.zpow_neg]
  · simp only [ite_eq_right h1, ite_eq_right h2, map_one, norm_one, inv_one, mul_one,
      _root_.one_zpow, sub_self, rpow_zero]

open scoped Classical in
/-- **General-CM Hecke-operator gauge transport at a single prime (Contract 3, superseding
`HeckeProductGauge.lean` in place):** for any CM field `E`, any `Kernel n m κ e ea K S`, any `Λ`
disjoint from `star Λ`, and `l ∈ Λ` with `star l ≠ l`, lifting a uniform `raises` bound across
`heckeSplit` on the target side. -/
theorem New.Kernel.omega_heckeSplit_mem_raises {n m S : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {κ : InfinitePlace E → ℕ → ℕ} {e ea : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} [AddCommGroup S] [Module ℂ S] (k : Kernel n m κ e ea K S)
    {d : Gf E n} {d' : Gf E m} (h_star : ∀ l ∈ Λ, star l ∉ Λ) (l : Λ) (hl_split : star l.val ≠ l.val)
    (i : ℕ) {ψ : S} {g : (l' : Λ) → GL m (LocField l'.val)} {c : ℝ}
    (h_raises : ∀ u ∈ basicDoubleCoset m l.val i,
      k.ω (1, ofSplitPlaces h_star (g * Pi.mulSingle l u)) ψ ∈ k.raises d d' c) :
    k.ω (1, ofSplitPlaces h_star g)
        (heckeSplit (k.ω.comp (.inr (Gf E n) (Gf E m))) hl_split i ψ) ∈
      k.raises d d' c := by
  let ρ : Representation ℂ (Gf E m) S := k.ω.comp (.inr (Gf E n) (Gf E m))
  change k.ω (1, ofSplitPlaces h_star g) (heckeSplit ρ hl_split i ψ) ∈ k.raises d d' c
  rw [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset (by simp), map_sum]
  refine sum_mem fun u hu ↦ ?_
  have hu_mem : u.out ∈ basicDoubleCoset m l.val i := by simpa using hu
  have h_single : ofSplitPlaces h_star (Pi.mulSingle l u.out) = ofSplitPlace hl_split u.out :=
    MonoidHom.noncommPiCoprod_mulSingle ..
  have h_join : k.ω (1, ofSplitPlaces h_star g) (ρ (ofSplitPlace hl_split u.out) ψ) =
      k.ω (1, ofSplitPlaces h_star (g * Pi.mulSingle l u.out)) ψ := by
    simp [ρ, Kernel.omega_omega, h_single]
  simpa [hu_mem, h_join] using h_raises u.out hu_mem

open scoped Classical in
/-- **General-CM Hecke-product gauge bound (Contract 3, superseding `HeckeProductGauge.lean` in
place):** for any CM field `E`, any `Kernel n m κ e ea K S`, any `Λ` disjoint from `star Λ`, and
any `Nodup` list `L : List Λ`, a linear combination of `heckeSplit` operators `≤ r l` at each
`l ∈ L` multiplies a simultaneous neighbor `raises` bound `B` by `∏ l ∈ L, u l`. -/
theorem New.Kernel.omega_targetHeckeProduct_mem_raises {n m S : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {κ : InfinitePlace E → ℕ → ℕ} {e ea : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} [AddCommGroup S] [Module ℂ S] (k : Kernel n m κ e ea K S)
    {d : Gf E n} {d' : Gf E m} (h_star : ∀ l ∈ Λ, star l ∉ Λ) (h_split : ∀ l : Λ, star l.val ≠ l.val)
    (r : Λ → ℕ) (c : Λ → ℕ → ℂ) (u : Λ → ℝ)
    (hcoeff : ∀ l i, i ≤ r l → ‖ιₚ (c l i)‖ ≤ u l) {F : S} {B : ℝ} (hB : 0 ≤ B)
    (hneighbor : ∀ g : (l : Λ) → GL m (LocField l.val),
      (∀ l, ∃ i ≤ r l, g l ∈ basicDoubleCoset m l.val i) →
        k.ω (1, ofSplitPlaces h_star g) F ∈ k.raises d d' B)
    (L : List Λ) (hL : L.Nodup) (g : (l : Λ) → GL m (LocField l.val))
    (hoff : ∀ l : Λ, if l ∈ L then g l = 1 else ∃ i ≤ r l, g l ∈ basicDoubleCoset m l.val i) :
    k.ω (1, ofSplitPlaces h_star g)
        ((L.map fun l ↦ ∑ i ≤ r l, c l i •
          heckeSplit (k.ω.comp (.inr (Gf E n) (Gf E m))) (h_split l) i).prod F) ∈
      k.raises d d' ((L.map u).prod * B) := by
  induction L generalizing g with
  | nil => simpa using hneighbor g (by simpa using hoff)
  | cons l rest ih =>
    obtain ⟨hl, hrest⟩ := List.nodup_cons.1 hL
    have hu_nn (v : Λ) : 0 ≤ u v := (norm_nonneg _).trans (hcoeff v 0 (Nat.zero_le _))
    have hprod_nn : 0 ≤ (rest.map u).prod := List.prod_nonneg fun _ h ↦ by
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 h; exact hu_nn v
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, mul_assoc]
    refine sum_mem fun i hi ↦ smul_mem_raises k ?_ (mul_le_mul_of_nonneg_right
      (hcoeff l i (mem_Iic.1 hi)) (mul_nonneg hprod_nn hB))
    refine k.omega_heckeSplit_mem_raises h_star l (h_split l) i fun v hv ↦ ?_
    apply ih hrest
    intro l'
    obtain rfl | hne := eq_or_ne l' l
    · have hone : g l' = 1 := by simpa using hoff l'
      simpa [hl, hone] using ⟨i, mem_Iic.1 hi, hv⟩
    · simpa [hne] using hoff l'

/-- Every embedding `ψ : E →+* ℂ_[p]` of a number field `E` factors through any embedding
`j : L →+* ℂ_[p]` from an algebraically closed field `L` of characteristic zero. -/
private lemma exists_comp_eq_of_isAlgClosed {E L : Type} [Field E] [NumberField E]
    [Field L] [CharZero L] [IsAlgClosed L] {p : ℕ} [Fact p.Prime]
    (j : L →+* ℂ_[p]) (ψ : E →+* ℂ_[p]) :
    ∃ σ : E →+* L, j.comp σ = ψ := by
  classical
  have h_mem (x : E) : ∃ c : L, j c = ψ x := by
    have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    set P : Polynomial ℚ := minpoly ℚ x
    have hsplits : (P.map (algebraMap ℚ L)).Splits := IsAlgClosed.splits _
    have hmonic : (P.map (algebraMap ℚ L)).Monic := (minpoly.monic hint).map _
    have hprod : P.map (algebraMap ℚ L) =
        ((P.map (algebraMap ℚ L)).roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
      simpa [hmonic.leadingCoeff] using hsplits.eq_prod_roots
    have hmap : (P.map (algebraMap ℚ L)).map j = P.map (algebraMap ℚ ℂ_[p]) := by
      rw [Polynomial.map_map]
      congr 1
      exact Subsingleton.elim _ _
    have heval0 : Polynomial.eval (ψ x) (P.map (algebraMap ℚ ℂ_[p])) = 0 := by
      have h1 := congrArg ψ (minpoly.aeval ℚ x)
      rw [map_zero] at h1
      rw [← h1, Polynomial.aeval_def, Polynomial.eval_map, Polynomial.hom_eval₂]
      congr 1
      exact Subsingleton.elim _ _
    rw [← hmap, hprod, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
      Multiset.prod_eq_zero_iff, Multiset.mem_map] at heval0
    obtain ⟨q, hq, hq0⟩ := heval0
    rw [Multiset.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    rw [Multiset.mem_map] at hq'
    obtain ⟨r, -, rfl⟩ := hq'
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
    exact ⟨r, hq0.symm⟩
  choose f hf using h_mem
  refine ⟨{ toFun := f
            map_one' := j.injective (by rw [hf 1, map_one, map_one])
            map_mul' a b := j.injective (by rw [hf (a * b), map_mul, map_mul, hf a, hf b])
            map_zero' := j.injective (by rw [hf 0, map_zero, map_zero])
            map_add' a b := j.injective (by rw [hf (a + b), map_add, map_add, hf a, hf b]) },
    RingHom.ext hf⟩

/-- Every embedding `ψ : E →+* ℂ_[p]` of a number field `E` factors through `ιₚ : ℂ →+* ℂ_[p]`. -/
private lemma exists_comp_eq_of_padicPlace {E : Type} [Field E] [NumberField E] {p : ℕ}
    [Fact p.Prime] [PadicPlace p] (ψ : E →+* ℂ_[p]) :
    ∃ σ : E →+* ℂ, ιₚ.comp σ = ψ :=
  exists_comp_eq_of_isAlgClosed ιₚ ψ

/-- Canonical factorization of `σ : E →+* ℂ_[p]` through `algebraMap (PadicAlgCl p) ℂ_[p]`. -/
private noncomputable def liftToPadicAlgCl {K : Type} [Field K] [NumberField K] {p : ℕ}
    [Fact p.Prime] (σ : K →+* ℂ_[p]) : K →ₐ[ℚ] PadicAlgCl p :=
  (exists_comp_eq_of_isAlgClosed (algebraMap (PadicAlgCl p) ℂ_[p]) σ).choose.toRatAlgHom

private lemma algebraMap_liftToPadicAlgCl {K : Type} [Field K] [NumberField K] {p : ℕ}
    [Fact p.Prime] (σ : K →+* ℂ_[p]) (x : K) :
    algebraMap (PadicAlgCl p) ℂ_[p] (liftToPadicAlgCl σ x) = σ x :=
  RingHom.congr_fun
    (exists_comp_eq_of_isAlgClosed (algebraMap (PadicAlgCl p) ℂ_[p]) σ).choose_spec x

private lemma liftToPadicAlgCl_comp_algebraMap {K : Type} [Field K] [NumberField K] {p : ℕ}
    [Fact p.Prime] (τ : K →ₐ[ℚ] PadicAlgCl p) :
    liftToPadicAlgCl ((algebraMap (PadicAlgCl p) ℂ_[p]).comp τ.toRingHom) = τ := by
  ext x
  exact (algebraMap (PadicAlgCl p) ℂ_[p]).injective (algebraMap_liftToPadicAlgCl _ x)

/-- Chosen local arithmetic `p`-Frobenius in `Gp p = Gal(ℚ̄_p / ℚ_p)`. -/
private noncomputable def chosenLocalFrob (p : ℕ) [Fact p.Prime] : Gp p :=
  (IsLocalGalois.exists_isFrob (Γ := Gp p) (K := ℚ_[p]) (A := intQpBar p)).choose

private lemma isFrob_chosenLocalFrob (p : ℕ) [Fact p.Prime] :
    IsFrob (intQpBar p) p (chosenLocalFrob p) := by
  have h0 := (IsLocalGalois.exists_isFrob (Γ := Gp p) (K := ℚ_[p]) (A := intQpBar p)).choose_spec
  unfold chosenLocalFrob
  convert h0
  exact Selmer.residueCard_padic.symm

/-- **Universal arithmetic Frobenius permutation on `K →+* ℂ_[p]` (PR `#1258` §§2–3 & §5):**
for ANY number field `K` and ANY prime `p`, post-composition with the chosen local `p`-Frobenius
in `Gp p = Gal(ℚ̄_p / ℚ_p)` defines an explicit `Equiv.Perm (K →+* ℂ_[p])` preserving
`placeOfEmb`, commuting with all ring homomorphisms, raising `Q`-th roots of unity (`p.Coprime Q`)
to the `p`-th power, and acting transitively on `{σ | placeOfEmb σ = l}` at every unramified prime
`l` above `p`. -/
noncomputable def New.padicFrobEquiv (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : Equiv.Perm (K →+* ℂ_[p]) where
  toFun σ := (algebraMap (PadicAlgCl p) ℂ_[p]).comp
    (((chosenLocalFrob p).toAlgHom.restrictScalars ℚ).comp (liftToPadicAlgCl σ)).toRingHom
  invFun σ := (algebraMap (PadicAlgCl p) ℂ_[p]).comp
    ((((chosenLocalFrob p).symm.toAlgHom).restrictScalars ℚ).comp (liftToPadicAlgCl σ)).toRingHom
  left_inv σ := by
    ext x
    change algebraMap (PadicAlgCl p) ℂ_[p] ((chosenLocalFrob p).symm
      (liftToPadicAlgCl ((algebraMap (PadicAlgCl p) ℂ_[p]).comp
        (((chosenLocalFrob p).toAlgHom.restrictScalars ℚ).comp (liftToPadicAlgCl σ)).toRingHom) x)) = σ x
    rw [liftToPadicAlgCl_comp_algebraMap]
    change algebraMap (PadicAlgCl p) ℂ_[p] ((chosenLocalFrob p).symm (chosenLocalFrob p (liftToPadicAlgCl σ x))) = σ x
    rw [(chosenLocalFrob p).symm_apply_apply, algebraMap_liftToPadicAlgCl]
  right_inv σ := by
    ext x
    change algebraMap (PadicAlgCl p) ℂ_[p] (chosenLocalFrob p
      (liftToPadicAlgCl ((algebraMap (PadicAlgCl p) ℂ_[p]).comp
        ((((chosenLocalFrob p).symm.toAlgHom).restrictScalars ℚ).comp (liftToPadicAlgCl σ)).toRingHom) x)) = σ x
    rw [liftToPadicAlgCl_comp_algebraMap]
    change algebraMap (PadicAlgCl p) ℂ_[p] (chosenLocalFrob p ((chosenLocalFrob p).symm (liftToPadicAlgCl σ x))) = σ x
    rw [(chosenLocalFrob p).apply_symm_apply, algebraMap_liftToPadicAlgCl]

private lemma liftToPadicAlgCl_padicFrobEquiv_iterate {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (k : ℕ) (σ : K →+* ℂ_[p]) (x : K) :
    liftToPadicAlgCl ((New.padicFrobEquiv K p)^[k] σ) x =
      ((chosenLocalFrob p) ^ k) (liftToPadicAlgCl σ x) := by
  induction k generalizing σ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', AlgEquiv.mul_apply, ← ih]
    change liftToPadicAlgCl ((algebraMap (PadicAlgCl p) ℂ_[p]).comp
      (((chosenLocalFrob p).toAlgHom.restrictScalars ℚ).comp
        (liftToPadicAlgCl ((New.padicFrobEquiv K p)^[k] σ))).toRingHom) x = _
    rw [liftToPadicAlgCl_comp_algebraMap]
    rfl

private lemma norm_chosenLocalFrob_lt_one_iff {p : ℕ} [Fact p.Prime] (z : PadicAlgCl p) :
    ‖chosenLocalFrob p z‖ < 1 ↔ ‖z‖ < 1 := by
  have hdec : chosenLocalFrob p ∈ decompGroup (Gp p) (intQpBar p) :=
    (isFrob_chosenLocalFrob p).mem_decompGroup
  have h_le_iff (w : PadicAlgCl p) : ‖chosenLocalFrob p w‖ ≤ 1 ↔ ‖w‖ ≤ 1 :=
    New.mem_decompGroup_iff.1 hdec w
  by_cases hz : z = 0
  · simp [hz]
  · have hfz : chosenLocalFrob p z ≠ 0 := by
      simpa using (chosenLocalFrob p).injective.ne hz
    constructor <;> intro h
    · by_contra hge
      have h1 : ‖z⁻¹‖ ≤ 1 := by
        rw [_root_.norm_inv]
        exact inv_le_one_of_one_le₀ (not_lt.1 hge)
      have h2 : ‖chosenLocalFrob p z⁻¹‖ ≤ 1 := (h_le_iff z⁻¹).2 h1
      rw [map_inv₀, _root_.norm_inv] at h2
      exact not_lt_of_ge ((inv_le_one₀ (norm_pos_iff.2 hfz)).1 h2) h
    · by_contra hge
      have h1 : ‖chosenLocalFrob p z⁻¹‖ ≤ 1 := by
        rw [map_inv₀, _root_.norm_inv]
        exact inv_le_one_of_one_le₀ (not_lt.1 hge)
      have h2 : ‖z⁻¹‖ ≤ 1 := (h_le_iff z⁻¹).1 h1
      rw [_root_.norm_inv] at h2
      exact not_lt_of_ge ((inv_le_one₀ (norm_pos_iff.2 hz)).1 h2) h

/-- `New.padicFrobEquiv K p` preserves the induced finite place `placeOfEmb`. -/
lemma New.placeOfEmb_padicFrobEquiv {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (σ : K →+* ℂ_[p]) :
    placeOfEmb (New.padicFrobEquiv K p σ) = placeOfEmb σ := by
  ext x
  rw [mem_placeOfEmb, mem_placeOfEmb]
  change ‖algebraMap (PadicAlgCl p) ℂ_[p] (chosenLocalFrob p (liftToPadicAlgCl σ x))‖ < 1 ↔ ‖σ x‖ < 1
  rw [norm_algebraMap', norm_chosenLocalFrob_lt_one_iff, ← norm_algebraMap' ℂ_[p],
    algebraMap_liftToPadicAlgCl]

/-- `New.padicFrobEquiv` commutes with right composition by any ring homomorphism. -/
lemma New.padicFrobEquiv_comp_ringHom {K K' : Type} [Field K] [NumberField K]
    [Field K'] [NumberField K'] {p : ℕ} [Fact p.Prime] (σ : K →+* ℂ_[p]) (f : K' →+* K) :
    New.padicFrobEquiv K' p (σ.comp f) = (New.padicFrobEquiv K p σ).comp f := by
  ext x
  have h_eq : liftToPadicAlgCl (σ.comp f) x = liftToPadicAlgCl σ (f x) :=
    (algebraMap (PadicAlgCl p) ℂ_[p]).injective <| by
      rw [algebraMap_liftToPadicAlgCl, algebraMap_liftToPadicAlgCl]; rfl
  change algebraMap (PadicAlgCl p) ℂ_[p] (chosenLocalFrob p (liftToPadicAlgCl (σ.comp f) x)) =
    algebraMap (PadicAlgCl p) ℂ_[p] (chosenLocalFrob p (liftToPadicAlgCl σ (f x)))
  rw [h_eq]

/-- `New.padicFrobEquiv K p` acts pointwise on values in `ℂ_[p]`, hence descends to any subfield. -/
lemma New.padicFrobEquiv_apply_eq_of_eq {K : Type} [Field K] [NumberField K] {p : ℕ}
    [Fact p.Prime] {σ₁ σ₂ : K →+* ℂ_[p]} {x : K} (h : σ₁ x = σ₂ x) :
    (New.padicFrobEquiv K p σ₁) x = (New.padicFrobEquiv K p σ₂) x := by
  have h_lift : liftToPadicAlgCl σ₁ x = liftToPadicAlgCl σ₂ x :=
    (algebraMap (PadicAlgCl p) ℂ_[p]).injective <| by
      rw [algebraMap_liftToPadicAlgCl, algebraMap_liftToPadicAlgCl, h]
  change algebraMap (PadicAlgCl p) ℂ_[p] (chosenLocalFrob p (liftToPadicAlgCl σ₁ x)) =
    algebraMap (PadicAlgCl p) ℂ_[p] (chosenLocalFrob p (liftToPadicAlgCl σ₂ x))
  rw [h_lift]

/-- Iterated Frobenius congruence `‖((padicFrobEquiv K p)^[k] σ) x - (σ x) ^ (p ^ k)‖ < 1`
for every `x : 𝓞 K`. -/
lemma New.norm_padicFrobEquiv_iterate_sub_pow_lt_one {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (k : ℕ) (σ : K →+* ℂ_[p]) (x : 𝓞 K) :
    ‖((New.padicFrobEquiv K p)^[k] σ) x - (σ x) ^ (p ^ k)‖ < 1 := by
  have hφk : IsFrob (intQpBar p) (p ^ k) ((chosenLocalFrob p) ^ k) :=
    (isFrob_chosenLocalFrob p).pow k
  set z : PadicAlgCl p := liftToPadicAlgCl σ (x : K)
  have h_int : (intQpBar p).valuation z ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    exact norm_le_one_of_isIntegral (liftToPadicAlgCl σ).toRingHom x.prop
  have h_lt : (intQpBar p).valuation (((chosenLocalFrob p) ^ k) z - z ^ (p ^ k)) < 1 :=
    hφk.valuation_sub_pow_lt_one h_int
  have h_norm_lt : ‖((chosenLocalFrob p) ^ k) z - z ^ (p ^ k)‖ < 1 := by
    by_cases hz : ((chosenLocalFrob p) ^ k) z - z ^ (p ^ k) = 0
    · rw [hz]; simp
    · have h_not_inv : (((chosenLocalFrob p) ^ k) z - z ^ (p ^ k))⁻¹ ∉ intQpBar p := by
        intro hmem
        have hle : (intQpBar p).valuation (((chosenLocalFrob p) ^ k) z - z ^ (p ^ k))⁻¹ ≤ 1 :=
          (ValuationSubring.valuation_le_one_iff _ _).2 hmem
        have hval_ne : (intQpBar p).valuation (((chosenLocalFrob p) ^ k) z - z ^ (p ^ k)) ≠ 0 := by
          simpa using hz
        have hge : 1 ≤ (intQpBar p).valuation (((chosenLocalFrob p) ^ k) z - z ^ (p ^ k)) := by
          rw [map_inv₀] at hle
          exact (inv_le_one₀ (zero_lt_iff.2 hval_ne)).1 hle
        exact not_lt_of_ge hge h_lt
      have hgt : 1 < ‖(((chosenLocalFrob p) ^ k) z - z ^ (p ^ k))⁻¹‖ := not_le.1 h_not_inv
      rw [_root_.norm_inv] at hgt
      exact (one_lt_inv₀ (norm_pos_iff.2 hz)).1 hgt
  have h_map : algebraMap (PadicAlgCl p) ℂ_[p] (((chosenLocalFrob p) ^ k) z - z ^ (p ^ k)) =
      ((New.padicFrobEquiv K p)^[k] σ) x - (σ x) ^ (p ^ k) := by
    rw [map_sub, map_pow, ← liftToPadicAlgCl_padicFrobEquiv_iterate, algebraMap_liftToPadicAlgCl,
      algebraMap_liftToPadicAlgCl]
  rw [← h_map, norm_algebraMap']
  simpa using h_norm_lt

/-- `New.padicFrobEquiv K p` acts as the `p`-th power on every primitive `Q`-th root of unity
`ζ : 𝓞 K` when `p.Coprime Q`. -/
lemma New.padicFrobEquiv_primitiveRoot {K : Type} [Field K] [NumberField K] {p Q : ℕ}
    [hp : Fact p.Prime] [NeZero Q] (hcop : p.Coprime Q) {ζ : 𝓞 K}
    (hζ : IsPrimitiveRoot (ζ : K) Q) (σ : K →+* ℂ_[p]) :
    (New.padicFrobEquiv K p σ) (ζ : K) = (σ (ζ : K)) ^ p := by
  set a : ℂ_[p] := (New.padicFrobEquiv K p σ) (ζ : K)
  set b : ℂ_[p] := (σ (ζ : K)) ^ p
  have haQ : a ^ Q = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  have hbQ : b ^ Q = 1 := by
    dsimp only [b]; rw [← pow_mul, mul_comm, pow_mul, ← map_pow, hζ.pow_eq_one, map_one, one_pow]
  have hb_norm : ‖b‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg b) (NeZero.ne Q)).1 (by rw [← norm_pow, hbQ, norm_one])
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb_norm]; exact one_ne_zero)
  have h_sub_lt : ‖a - b‖ < 1 := by
    simpa [a, b, pow_one] using New.norm_padicFrobEquiv_iterate_sub_pow_lt_one (p := p) 1 σ ζ
  set u : ℂ_[p] := a * b⁻¹
  have huQ : u ^ Q = 1 := by rw [mul_pow, haQ, inv_pow, hbQ, inv_one, mul_one]
  have hu_norm : ‖u‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg u) (NeZero.ne Q)).1 (by rw [← norm_pow, huQ, norm_one])
  have hu_sub_lt : ‖u - 1‖ < 1 := by
    have h_eq : u - 1 = (a - b) * b⁻¹ := by dsimp only [u]; field_simp [hb_ne]
    rw [h_eq, norm_mul, norm_inv, hb_norm, inv_one, mul_one]
    exact h_sub_lt
  suffices hu1 : u = 1 by
    calc a = u * b := by dsimp only [u]; rw [mul_assoc, inv_mul_cancel₀ hb_ne, mul_one]
      _ = b := by rw [hu1, one_mul]
  by_contra hne
  have h_geom : (∑ k ∈ range Q, u ^ k) * (u - 1) = 0 := by rw [geom_sum_mul, huQ, sub_self]
  have h_sum0 : ∑ k ∈ range Q, u ^ k = 0 := (mul_eq_zero.1 h_geom).resolve_right (sub_ne_zero.2 hne)
  have h_term (k : ℕ) : ‖(1 : ℂ_[p]) - u ^ k‖ < 1 := by
    have h_fac : (1 : ℂ_[p]) - u ^ k = -(∑ j ∈ range k, u ^ j) * (u - 1) := by
      rw [neg_mul, geom_sum_mul, neg_sub]
    have h_le1 : ‖∑ j ∈ range k, u ^ j‖ ≤ 1 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
      rw [norm_pow, hu_norm, one_pow]
    rw [h_fac, norm_mul, norm_neg]
    exact (mul_le_mul_of_nonneg_right h_le1 (norm_nonneg _)).trans_lt (by simpa using hu_sub_lt)
  have h_Q_eq : (Q : ℂ_[p]) = ∑ k ∈ range Q, ((1 : ℂ_[p]) - u ^ k) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, h_sum0, sub_zero]
  have h_Q_lt : ‖(Q : ℂ_[p])‖ < 1 := by
    rw [h_Q_eq]
    have h_nonempty : (range Q).Nonempty := Finset.nonempty_range_iff.2 (NeZero.ne Q)
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (range Q) (fun k ↦ ‖(1 : ℂ_[p]) - u ^ k‖) h_nonempty
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun j hj ↦ hmax j hj).trans_lt (h_term k)
  have h_Q_one : ‖(Q : ℂ_[p])‖ = 1 := hcop.norm_natCast_eq_one ℂ_[p]
  linarith

/-- **Universal transitivity of `New.padicFrobEquiv K p` at unramified primes (PR `#1258` §3):**
for ANY number field `K`, ANY prime `p`, and ANY unramified finite place `l` of `K` above `p`
(`(p : 𝓞 K) ∈ l.asIdeal` and `l.valuation K p = exp (-1)`), `New.padicFrobEquiv K p` acts
transitively on `{σ : K →+* ℂ_[p] | placeOfEmb σ = l}`. -/
theorem New.exists_iterate_padicFrobEquiv_eq_of_unramified {K : Type} [Field K] [NumberField K]
    {p : ℕ} [hp : Fact p.Prime] {l : FinPlace K}
    (hl_mem : (p : 𝓞 K) ∈ l.asIdeal) (hl_unif : l.valuation K p = WithZero.exp (-1 : ℤ))
    {σ₁ σ₂ : K →+* ℂ_[p]} (h₁ : placeOfEmb σ₁ = l) (h₂ : placeOfEmb σ₂ = l) :
    ∃ j : ℕ, (New.padicFrobEquiv K p)^[j] σ₁ = σ₂ := by
  classical
  -- Bijection `(K →+* ℂ_[p]) ≃ (K →ₐ[ℚ] PadicAlgCl p)` preserving `placeOfEmb`.
  let e_emb : (K →+* ℂ_[p]) ≃ (K →ₐ[ℚ] PadicAlgCl p) :=
    { toFun := liftToPadicAlgCl
      invFun := fun τ ↦ (algebraMap (PadicAlgCl p) ℂ_[p]).comp τ.toRingHom
      left_inv := fun σ ↦ RingHom.ext (algebraMap_liftToPadicAlgCl σ)
      right_inv := liftToPadicAlgCl_comp_algebraMap }
  let _ : Fintype (K →+* ℂ_[p]) := Fintype.ofEquiv (K →ₐ[ℚ] PadicAlgCl p) e_emb.symm
  have h_pl_emb (σ : K →+* ℂ_[p]) : placeOfEmb (e_emb σ).toRingHom = placeOfEmb σ := by
    ext x
    rw [mem_placeOfEmb, mem_placeOfEmb]
    change ‖liftToPadicAlgCl σ x‖ < 1 ↔ ‖σ x‖ < 1
    rw [← norm_algebraMap' ℂ_[p], algebraMap_liftToPadicAlgCl]
  -- `l.asIdeal.ramificationIdx ℤ = 1` from `hl_unif`, so `l.localDeg = l.asIdeal.inertiaDeg ℤ`.
  have h_ram_one : l.asIdeal.ramificationIdx ℤ = 1 := by
    rw [ramificationIdx_eq_multiplicity_natCast hl_mem]
    have h_val : l.intValuation (p : 𝓞 K) = WithZero.exp (-1 : ℤ) := by
      rw [← l.valuation_of_algebraMap (K := K) (p : 𝓞 K)]
      simpa using hl_unif
    rw [l.intValuation_eq_exp_neg_multiplicity (Nat.cast_ne_zero.2 hp.out.ne_zero)] at h_val
    have h_int : -(multiplicity l.asIdeal (Ideal.span {(p : 𝓞 K)}) : ℤ) = -1 :=
      WithZero.exp_injective h_val
    omega
  have h_localDeg : l.localDeg = l.asIdeal.inertiaDeg ℤ := by
    simp only [FinPlace.localDeg, h_ram_one, one_mul]
  let g : Equiv.Perm (K →+* ℂ_[p]) := New.padicFrobEquiv K p
  set d : ℕ := Function.minimalPeriod g σ₁
  have hd_pos : 0 < d := by
    have hper : Function.IsPeriodicPt g (orderOf g) σ₁ := by
      change g^[orderOf g] σ₁ = σ₁
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
    exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf g, orderOf_pos g, hper⟩
  have hd_fix : g^[d] σ₁ = σ₁ := Function.iterate_minimalPeriod
  -- Every `x : 𝓞 K` satisfies `(mk x) ^ (p ^ d) = mk x`, so `inertiaDeg_ℤ(l) ∣ d`.
  have h_f_le_d : l.asIdeal.inertiaDeg ℤ ≤ d := by
    have h_dvd : l.asIdeal.inertiaDeg ℤ ∣ d := (l.inertiaDeg_dvd_iff_forall_pow_eq hl_mem d).2 fun x ↦ by
      rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← h₁,
        mem_placeOfEmb]
      have h_lt := New.norm_padicFrobEquiv_iterate_sub_pow_lt_one (p := p) d σ₁ x
      rw [show (New.padicFrobEquiv K p)^[d] σ₁ = σ₁ from hd_fix] at h_lt
      simpa [map_sub, map_pow] using h_lt
    exact Nat.le_of_dvd hd_pos h_dvd
  -- The `g`-orbit `O` of `σ₁` has size `d` and lies in `S = {σ | placeOfEmb σ = l}` of size `inertiaDeg_ℤ(l)`.
  let O : Finset (K →+* ℂ_[p]) := (Finset.range d).image fun i ↦ g^[i] σ₁
  let S : Finset (K →+* ℂ_[p]) := Finset.univ.filter fun σ : K →+* ℂ_[p] ↦ placeOfEmb σ = l
  have hO_card : #O = d := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      wlog hle : i ≤ j generalizing i j
      · exact (this hj hi hij.symm (le_of_not_ge hle)).symm
      have h_sub : g^[j - i] σ₁ = σ₁ := by
        apply g.injective.iterate i
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]
        exact hij.symm
      have h_dvd : d ∣ j - i := Function.IsPeriodicPt.minimalPeriod_dvd h_sub
      have h_lt : j - i < d := lt_of_le_of_lt (Nat.sub_le j i) (Finset.mem_range.1 hj)
      have h_zero : j - i = 0 := Nat.eq_zero_of_dvd_of_lt h_dvd h_lt
      omega
  have hO_sub_S : O ⊆ S := by
    intro σ hσ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hσ
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h_iter_pl (k : ℕ) : placeOfEmb (g^[k] σ₁) = l := by
      induction k with
      | zero => exact h₁
      | succ k ih => rw [Function.iterate_succ_apply', New.placeOfEmb_padicFrobEquiv, ih]
    exact h_iter_pl i
  have hS_card : #S = l.asIdeal.inertiaDeg ℤ := by
    rw [← h_localDeg, ← card_filter_placeOfEmb_eq_localDeg K ((mem_finPlacesAbove_iff hp.out).2 hl_mem)]
    refine Finset.card_bij (fun σ _ ↦ e_emb σ) (fun σ hσ ↦ ?_)
      (fun _ _ _ _ h ↦ e_emb.injective h) (fun τ hτ ↦ ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (h_pl_emb σ).trans (Finset.mem_filter.1 hσ).2⟩
    · refine ⟨e_emb.symm τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e_emb.apply_symm_apply τ⟩
      rw [← h_pl_emb (e_emb.symm τ), e_emb.apply_symm_apply]
      exact (Finset.mem_filter.1 hτ).2
  have hO_eq_S : O = S := Finset.eq_of_subset_of_card_le hO_sub_S (by rw [hO_card, hS_card]; exact h_f_le_d)
  have hσ₂_mem : σ₂ ∈ O := hO_eq_S.symm ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h₂⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hσ₂_mem
  exact ⟨j, hj⟩

omit [PadicPlace p] in
/-- **PR `#1258` §2 native Frobenius orbit period lemma:**
For a star-closed CM subfield `F ⊆ E` with `∃ x ∈ F, star x ≠ x`, an arithmetic Frobenius
`g : Equiv.Perm (E →+* ℂ_[p])` commuting with `starRingEnd E` and descending to `F`, and an
embedding `σ₀ : E →+* ℂ_[p]` whose least positive conjugate-return on `F` is `t` (`Odd t`), the
`g`-orbit of `σ₀|_F` has exact period `2 * t` and conjugate-return exponents `e = t * (2 * j + 1)`. -/
private lemma orbit_period_of_min_conj_return
    {F : Subfield E} (hF_star : ∀ x ∈ F, star x ∈ F) (hF_cm : ∃ x ∈ F, star x ≠ x)
    (g : Equiv.Perm (E →+* ℂ_[p]))
    (hg_star : ∀ σ, g (σ.comp (starRingEnd E)) = (g σ).comp (starRingEnd E))
    (hg_F : ∀ σ₁ σ₂, (∀ x ∈ F, σ₁ x = σ₂ x) → ∀ x ∈ F, g σ₁ x = g σ₂ x)
    (σ₀ : E →+* ℂ_[p]) {t : ℕ} (ht_odd : Odd t)
    (h_ret : ∀ x ∈ F, (g^[t] σ₀) x = σ₀ (star x))
    (h_min : ∀ s : ℕ, 0 < s → s < t → ¬∀ x ∈ F, (g^[s] σ₀) x = σ₀ (star x)) :
    (∀ e : ℕ, (∀ x ∈ F, (g^[e] σ₀) x = σ₀ x) ↔ 2 * t ∣ e) ∧
    (∀ e : ℕ, (∀ x ∈ F, (g^[e] σ₀) x = σ₀ (star x)) ↔ t ∣ e ∧ Odd (e / t)) := by
  have hg_iter_star (k : ℕ) (σ : E →+* ℂ_[p]) :
      g^[k] (σ.comp (starRingEnd E)) = (g^[k] σ).comp (starRingEnd E) := by
    induction k generalizing σ with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hg_star, Function.iterate_succ_apply']
  have hg_iter_F (k : ℕ) {σ₁ σ₂ : E →+* ℂ_[p]} (h : ∀ x ∈ F, σ₁ x = σ₂ x) :
      ∀ x ∈ F, (g^[k] σ₁) x = (g^[k] σ₂) x := by
    induction k with
    | zero => exact h
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hg_F _ _ ih x hx
  have h_not_self : ¬∀ x ∈ F, σ₀ (star x) = σ₀ x := by
    intro h
    obtain ⟨x, hx, hne⟩ := hF_cm
    exact hne (σ₀.injective (h x hx))
  have h_2t : ∀ x ∈ F, (g^[2 * t] σ₀) x = σ₀ x := fun x hx ↦ by
    rw [two_mul, Function.iterate_add_apply]
    have h1 := hg_iter_F t (σ₂ := σ₀.comp (starRingEnd E)) (fun y hy ↦ h_ret y hy) x hx
    rw [hg_iter_star] at h1
    simpa [RingHom.comp_apply, starRingEnd_apply, h_ret (star x) (hF_star x hx), star_star] using h1
  have h_mul_2t (k : ℕ) : ∀ x ∈ F, (g^[2 * t * k] σ₀) x = σ₀ x := by
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      exact (hg_iter_F (2 * t) ih x hx).trans (h_2t x hx)
  have h_sub_F {a b : ℕ} (ha : ∀ x ∈ F, (g^[a] σ₀) x = σ₀ x)
      (hb : ∀ x ∈ F, (g^[b] σ₀) x = σ₀ x) (hba : b ≤ a) :
      ∀ x ∈ F, (g^[a - b] σ₀) x = σ₀ x := by
    -- Find `m` with `b ≤ 2 * t * m`, use `g^[2*t*m - b] σ₀ = σ₀` on `F`.
    have h_mod (r : ℕ) (hr : b + r = 2 * t * b) : ∀ x ∈ F, (g^[r] σ₀) x = σ₀ x := by
      intro x hx
      have h1 := hg_iter_F r hb x hx
      rw [← Function.iterate_add_apply, add_comm r b, hr] at h1
      exact h1.symm.trans (h_mul_2t b x hx)
    have hb_le : b ≤ 2 * t * b := Nat.le_mul_of_pos_left b (by have := ht_odd.pos; omega)
    have h_inv := h_mod (2 * t * b - b) (Nat.add_sub_of_le hb_le)
    intro x hx
    have h1 := hg_iter_F (a - b) (h_mul_2t b) x hx
    rw [← Function.iterate_add_apply] at h1
    have h2 : a - b + 2 * t * b = a + (2 * t * b - b) := by omega
    rw [h2, add_comm a, Function.iterate_add_apply] at h1
    have h3 := hg_iter_F (2 * t * b - b) ha x hx
    exact h1.symm.trans (h3.trans (h_inv x hx))
  have h_fix_iff : ∀ e : ℕ, (∀ x ∈ F, (g^[e] σ₀) x = σ₀ x) ↔ 2 * t ∣ e := by
    intro e
    constructor
    · intro he
      -- Show `e % (2 * t) = 0`.
      have ht_pos : 0 < t := ht_odd.pos
      have h2t_pos : 0 < 2 * t := by omega
      set r := e % (2 * t)
      have hr_lt : r < 2 * t := Nat.mod_lt e h2t_pos
      have hr_fix : ∀ x ∈ F, (g^[r] σ₀) x = σ₀ x := by
        have hq : 2 * t * (e / (2 * t)) ≤ e := Nat.mul_div_le e (2 * t)
        have hr_eq : r = e - 2 * t * (e / (2 * t)) := by
          have := Nat.div_add_mod e (2 * t); omega
        rw [hr_eq]
        exact h_sub_F he (h_mul_2t (e / (2 * t))) hq
      suffices hr0 : r = 0 from Nat.dvd_of_mod_eq_zero hr0
      by_contra hr_ne
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
      rcases lt_trichotomy r t with hlt | hrt | hgt
      · -- `0 < r < t` and `g^[r] σ₀ = σ₀` on `F`, so `g^[t - r] σ₀ = g^[t] σ₀ = c σ₀` on `F`!
        have h_ret_sub : ∀ x ∈ F, (g^[t - r] σ₀) x = σ₀ (star x) := fun x hx ↦ by
          have h1 := hg_iter_F (t - r) hr_fix x hx
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le] at h1
          exact h1.symm.trans (h_ret x hx)
        exact h_min (t - r) (by omega) (by omega) h_ret_sub
      · exact h_not_self fun x hx ↦ (h_ret x hx).symm.trans (hrt ▸ hr_fix x hx)
      · -- `t < r < 2 * t`: `g^[r - t] σ₀ = g^[r] (g^[t] σ₀) ...`: actually `g^[2*t - r] σ₀ = σ₀` on `F` with `0 < 2*t - r < t`!
        have h_rev : ∀ x ∈ F, (g^[2 * t - r] σ₀) x = σ₀ x := h_sub_F h_2t hr_fix hr_lt.le
        have h_ret_sub : ∀ x ∈ F, (g^[r - t] σ₀) x = σ₀ (star x) := fun x hx ↦ by
          have h1 := hg_iter_F (r - t) h_rev x hx
          rw [← Function.iterate_add_apply, show r - t + (2 * t - r) = t by omega] at h1
          exact h1.symm.trans (h_ret x hx)
        exact h_min (r - t) (by omega) (by omega) h_ret_sub
    · rintro ⟨k, rfl⟩
      exact h_mul_2t k
  refine ⟨h_fix_iff, fun e ↦ ⟨fun he ↦ ?_, fun ⟨⟨k, hk⟩, hodd⟩ ↦ ?_⟩⟩
  · have h_add : ∀ x ∈ F, (g^[e + t] σ₀) x = σ₀ x := fun x hx ↦ by
      rw [Function.iterate_add_apply]
      have h1 := hg_iter_F e (σ₂ := σ₀.comp (starRingEnd E)) (fun y hy ↦ h_ret y hy) x hx
      rw [hg_iter_star] at h1
      simpa [RingHom.comp_apply, starRingEnd_apply, he (star x) (hF_star x hx), star_star] using h1
    obtain ⟨m, hm⟩ := (h_fix_iff (e + t)).1 h_add
    have ht_pos : 0 < t := ht_odd.pos
    cases m with
    | zero => simp at hm; omega
    | succ k =>
      have he_eq : e = t * (2 * k + 1) := by linarith
      refine ⟨⟨2 * k + 1, he_eq⟩, ?_⟩
      rw [he_eq, Nat.mul_div_cancel_left _ ht_pos]
      exact ⟨k, by ring⟩
  · have ht_pos : 0 < t := ht_odd.pos
    rw [hk, Nat.mul_div_cancel_left _ ht_pos] at hodd
    obtain ⟨j, rfl⟩ := hodd
    intro x hx
    rw [hk, show t * (2 * j + 1) = t + 2 * t * j by ring, Function.iterate_add_apply]
    exact (hg_iter_F t (h_mul_2t j) x hx).trans (h_ret x hx)

/-- **PR `#1258` §5 `c g^t` intrinsic light-weight bijection theorem (`determinant-next-obstacle.md`
§5, `translated-pattern-transfer.md` L127–155):**
Let `E` be an arbitrary CM field (`[CMType E]`), `F : Subfield E` a star-closed CM subfield from
which the CM type `Φ` is induced, `g : Equiv.Perm (E →+* ℂ_[p])` an arithmetic Frobenius action
preserving `placeOfEmb`, commuting with `starRingEnd E`, descending to `F`, and acting transitively
on embeddings inducing `l`. If `τ₀` induces `l` and its native restriction `i₀ = (ιₚ ∘ Φ τ₀)|_F`
satisfies `g^t i₀ = c i₀`, then `c g^t` acts as the identity on the native `g`-orbit of `i₀`,
preserves the induced CM type `Φ`, and restricts to an explicit bijection between ALL infinite
places of `E` inducing `l` and ALL infinite places of `E` inducing `star l`. -/
theorem New.exists_swap_inducing_of_native_return
    {F : Subfield E} (hF_star : ∀ x ∈ F, star x ∈ F)
    (hΦ_ind : ∀ (σ : E →+* ℂ) (τ : InfinitePlace E),
      (∀ x ∈ F, σ x = Φ τ x) → ∃ τ' : InfinitePlace E, Φ τ' = σ)
    (g : Equiv.Perm (E →+* ℂ_[p]))
    (hg_place : ∀ σ, placeOfEmb (g σ) = placeOfEmb σ)
    (hg_star : ∀ σ, g (σ.comp (starRingEnd E)) = (g σ).comp (starRingEnd E))
    (hg_F : ∀ σ₁ σ₂, (∀ x ∈ F, σ₁ x = σ₂ x) → ∀ x ∈ F, g σ₁ x = g σ₂ x)
    {l : FinPlace E}
    (hg_trans : ∀ σ₁ σ₂, placeOfEmb σ₁ = l → placeOfEmb σ₂ = l → ∃ j : ℕ, g^[j] σ₁ = σ₂)
    {τ₀ : InfinitePlace E} (hτ₀ : placeOfEmb (ιₚ.comp (Φ τ₀)) = l)
    {t : ℕ} (h_return : ∀ x ∈ F, (g^[t] (ιₚ.comp (Φ τ₀))) x = (ιₚ.comp (Φ τ₀)) (star x)) :
    ∃ e : {τ : InfinitePlace E // placeOfEmb (ιₚ.comp (Φ τ)) = l} ≃
        {τ : InfinitePlace E // placeOfEmb (ιₚ.comp (Φ τ)) = star l},
      ∀ τ, ιₚ.comp (Φ (e τ).1) = (g^[t] (ιₚ.comp (Φ τ.1))).comp (starRingEnd E) := by
  classical
  set σ₀ : E →+* ℂ_[p] := ιₚ.comp (Φ τ₀)
  have hg_iter_place (k : ℕ) (σ : E →+* ℂ_[p]) : placeOfEmb (g^[k] σ) = placeOfEmb σ := by
    induction k generalizing σ with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hg_place, ih]
  have hg_iter_star (k : ℕ) (σ : E →+* ℂ_[p]) :
      g^[k] (σ.comp (starRingEnd E)) = (g^[k] σ).comp (starRingEnd E) := by
    induction k generalizing σ with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hg_star, Function.iterate_succ_apply']
  have hg_iter_F (k : ℕ) {σ₁ σ₂ : E →+* ℂ_[p]} (h : ∀ x ∈ F, σ₁ x = σ₂ x) :
      ∀ x ∈ F, (g^[k] σ₁) x = (g^[k] σ₂) x := by
    induction k with
    | zero => exact h
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hg_F _ _ ih x hx
  have h_cg_orbit (j : ℕ) : ∀ x ∈ F, (g^[t] (g^[j] σ₀)) (star x) = (g^[j] σ₀) x := by
    intro x hx
    rw [← Function.iterate_add_apply, add_comm t j, Function.iterate_add_apply]
    have h1 : ∀ y ∈ F, (g^[t] σ₀) y = (σ₀.comp (starRingEnd E)) y := fun y hy ↦ h_return y hy
    have h2 := hg_iter_F j h1 (star x) (hF_star x hx)
    rw [hg_iter_star] at h2
    simpa [RingHom.comp_apply, starRingEnd_apply] using h2
  have h_Φ_inj : Function.Injective (fun τ : InfinitePlace E ↦ ιₚ.comp (Φ τ)) := fun τ₁ τ₂ h ↦ by
    have hΦ : Φ τ₁ = Φ τ₂ := RingHom.ext fun x ↦ ιₚ.injective (DFunLike.congr_fun h x)
    rw [← mk_Φ τ₁, ← mk_Φ τ₂, hΦ]
  have h_fwd (τ : InfinitePlace E) (hτ : placeOfEmb (ιₚ.comp (Φ τ)) = l) :
      ∃ τ' : InfinitePlace E,
        placeOfEmb (ιₚ.comp (Φ τ')) = star l ∧
        ιₚ.comp (Φ τ') = (g^[t] (ιₚ.comp (Φ τ))).comp (starRingEnd E) := by
    obtain ⟨j, hj⟩ := hg_trans σ₀ (ιₚ.comp (Φ τ)) hτ₀ hτ
    set ψ : E →+* ℂ_[p] := (g^[t] (ιₚ.comp (Φ τ))).comp (starRingEnd E)
    obtain ⟨σ, hσ⟩ := exists_comp_eq_of_padicPlace ψ
    have h_eq_F : ∀ x ∈ F, σ x = Φ τ x := fun x hx ↦ ιₚ.injective <| by
      change (ιₚ.comp σ) x = (ιₚ.comp (Φ τ)) x
      rw [hσ]
      change (g^[t] (ιₚ.comp (Φ τ))) (star x) = (ιₚ.comp (Φ τ)) x
      rw [← hj]
      exact h_cg_orbit j x hx
    obtain ⟨τ', hτ'⟩ := hΦ_ind σ τ h_eq_F
    refine ⟨τ', ?_, by rw [hτ', hσ]⟩
    rw [hτ', hσ]
    change placeOfEmb ((g^[t] (ιₚ.comp (Φ τ))).comp (starRingEnd E)) = star l
    rw [placeOfEmb_comp_star, hg_iter_place, hτ]
  have h_bwd (τ' : InfinitePlace E) (hτ' : placeOfEmb (ιₚ.comp (Φ τ')) = star l) :
      ∃ τ : InfinitePlace E,
        placeOfEmb (ιₚ.comp (Φ τ)) = l ∧
        ιₚ.comp (Φ τ') = (g^[t] (ιₚ.comp (Φ τ))).comp (starRingEnd E) := by
    have h_conj_l : placeOfEmb ((ιₚ.comp (Φ τ')).comp (starRingEnd E)) = l := by
      rw [placeOfEmb_comp_star, hτ', star_star]
    obtain ⟨j, hj⟩ := hg_trans σ₀ ((ιₚ.comp (Φ τ')).comp (starRingEnd E)) hτ₀ h_conj_l
    set ψ : E →+* ℂ_[p] := (g.symm^[t] ((ιₚ.comp (Φ τ')).comp (starRingEnd E)))
    have h_g_psi : g^[t] ψ = (ιₚ.comp (Φ τ')).comp (starRingEnd E) := by
      dsimp only [ψ]
      have h_cancel (k : ℕ) (x : E →+* ℂ_[p]) : g^[k] (g.symm^[k] x) = x := by
        induction k generalizing x with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', g.apply_symm_apply, ih]
      exact h_cancel t _
    have h_psi_place : placeOfEmb ψ = l := by
      rw [← hg_iter_place t ψ, h_g_psi, h_conj_l]
    obtain ⟨k, hk⟩ := hg_trans σ₀ ψ hτ₀ h_psi_place
    obtain ⟨σ, hσ⟩ := exists_comp_eq_of_padicPlace ψ
    have h_eq_F : ∀ x ∈ F, σ x = Φ τ' x := fun x hx ↦ ιₚ.injective <| by
      change (ιₚ.comp σ) x = (ιₚ.comp (Φ τ')) x
      rw [hσ]
      have h1 := h_cg_orbit k x hx
      rw [hk, h_g_psi] at h1
      simpa [RingHom.comp_apply, starRingEnd_apply] using h1.symm
    obtain ⟨τ, hτ⟩ := hΦ_ind σ τ' h_eq_F
    refine ⟨τ, ?_, ?_⟩
    · rw [hτ, hσ]; exact h_psi_place
    · rw [hτ, hσ, h_g_psi]
      ext x; simp [RingHom.comp_apply, starRingEnd_apply]
  choose fwd hfwd_pl hfwd_eq using h_fwd
  choose bwd hbwd_pl hbwd_eq using h_bwd
  refine ⟨{ toFun := fun τ ↦ ⟨fwd τ.1 τ.2, hfwd_pl τ.1 τ.2⟩
            invFun := fun τ' ↦ ⟨bwd τ'.1 τ'.2, hbwd_pl τ'.1 τ'.2⟩
            left_inv := fun ⟨τ, hτ⟩ ↦ by
              apply Subtype.ext
              apply h_Φ_inj
              have h1 := hbwd_eq (fwd τ hτ) (hfwd_pl τ hτ)
              rw [hfwd_eq τ hτ] at h1
              have h2 : g^[t] (ιₚ.comp (Φ τ)) = g^[t] (ιₚ.comp (Φ (bwd (fwd τ hτ) (hfwd_pl τ hτ)))) := by
                ext x
                have := DFunLike.congr_fun h1 (star x)
                simpa [RingHom.comp_apply, starRingEnd_apply] using this
              exact (g.injective.iterate t h2).symm
            right_inv := fun ⟨τ', hτ'⟩ ↦ by
              apply Subtype.ext
              apply h_Φ_inj
              have h1 := hfwd_eq (bwd τ' hτ') (hbwd_pl τ' hτ')
              rw [← hbwd_eq τ' hτ'] at h1
              exact h1 }, fun τ ↦ hfwd_eq τ.1 τ.2⟩

/-- **PR `#1258` §3 eq. (4): `ord_Q(p) ∣ inertiaDeg_ℤ(l)` for any primitive `Q`-th root of unity
`ζ_Q ∈ 𝓞 E` when `p.Coprime Q` and `(p : 𝓞 E) ∈ l.asIdeal`.** -/
lemma New.orderOf_dvd_inertiaDeg_of_primitiveRoot {K : Type} [Field K] [NumberField K]
    {p : ℕ} [hp : Fact p.Prime] {l : FinPlace K} (hl_mem : (p : NumberField.RingOfIntegers K) ∈ l.asIdeal)
    {Q : ℕ} [NeZero Q] (hcop : p.Coprime Q) {ζ : NumberField.RingOfIntegers K}
    (hζ : IsPrimitiveRoot (ζ : K) Q) :
    orderOf (ZMod.unitOfCoprime p hcop) ∣ l.asIdeal.inertiaDeg ℤ := by
  set deg : ℕ := l.asIdeal.inertiaDeg ℤ
  have hQ_pos : 0 < Q := NeZero.pos Q
  have hp_pos : 1 ≤ p ^ deg := Nat.one_le_pow deg p hp.out.one_le
  have h_mk_pow : (Ideal.Quotient.mk l.asIdeal ζ) ^ (p ^ deg) = Ideal.Quotient.mk l.asIdeal ζ :=
    (l.inertiaDeg_dvd_iff_forall_pow_eq hl_mem deg).1 dvd_rfl ζ
  have hζ_pow_Q : ζ ^ Q = 1 := Subtype.ext hζ.pow_eq_one
  set u : NumberField.RingOfIntegers K := ζ ^ (p ^ deg - 1)
  have hu_pow_Q : u ^ Q = 1 := by
    dsimp only [u]; rw [← pow_mul, mul_comm, pow_mul, hζ_pow_Q, one_pow]
  have h_mk_u : Ideal.Quotient.mk l.asIdeal u = 1 := by
    have h_mul : Ideal.Quotient.mk l.asIdeal ζ * Ideal.Quotient.mk l.asIdeal u =
        Ideal.Quotient.mk l.asIdeal ζ * 1 := by
      rw [mul_one, ← map_mul, show ζ * u = ζ ^ (p ^ deg) by
        dsimp only [u]; rw [← pow_succ', Nat.sub_add_cancel hp_pos], map_pow, h_mk_pow]
    have hζ_ne : Ideal.Quotient.mk l.asIdeal ζ ≠ 0 := fun h0 ↦ by
      have h1 : (1 : NumberField.RingOfIntegers K ⧸ l.asIdeal) = 0 := by
        rw [← map_one (Ideal.Quotient.mk l.asIdeal), ← hζ_pow_Q, map_pow, h0,
          zero_pow hQ_pos.ne']
      exact one_ne_zero h1
    exact mul_left_cancel₀ hζ_ne h_mul
  have hu_eq_one : u = 1 := by
    by_contra hne
    have h_geom : (∑ k ∈ range Q, u ^ k) * (u - 1) = 0 := by
      rw [geom_sum_mul, hu_pow_Q, sub_self]
    have h_sum_zero : ∑ k ∈ range Q, u ^ k = 0 :=
      (mul_eq_zero.1 h_geom).resolve_right (sub_ne_zero.2 hne)
    have h_Q_zero : Ideal.Quotient.mk l.asIdeal (Q : NumberField.RingOfIntegers K) = 0 := by
      have h1 := congrArg (Ideal.Quotient.mk l.asIdeal) h_sum_zero
      simp [map_sum, h_mk_u] at h1
      exact h1
    have h_dvd : p ∣ Q :=
      (l.natCast_mem_iff_dvd hl_mem).1 (Ideal.Quotient.eq_zero_iff_mem.1 h_Q_zero)
    exact hp.out.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl h_dvd)
  have h_eq_coe : (ζ : K) ^ (p ^ deg - 1) = 1 := by
    have := congrArg Subtype.val hu_eq_one
    push_cast [u] at this
    exact this
  have h_Q_dvd : Q ∣ p ^ deg - 1 := hζ.dvd_of_pow_eq_one _ h_eq_coe
  have h_mod : p ^ deg ≡ 1 [MOD Q] := ((Nat.modEq_iff_dvd' hp_pos).2 h_Q_dvd).symm
  refine orderOf_dvd_iff_pow_eq_one.2 (Units.ext ?_)
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  simpa [ZMod.unitOfCoprime, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).2 h_mod

/-- **PR `#1258` §3 split prime pair (`star l ≠ l`):**
At any prime `l` above `p` in a CM field `E` containing a primitive `Q`-th root of unity `ζ_Q`
with `2 ^ u ∣ Q`, `2 ≤ u`, `p.Coprime Q`, `(p : ZMod (2 ^ u)) ≠ -1`, and transitive Frobenius `g`
acting as `p`-th power on `ζ_Q`, we have `star l ≠ l`. -/
lemma New.star_ne_of_primitiveRoot_and_frob
    {Q u : ℕ} [NeZero Q] (hu : 2 ≤ u) (h2u : 2 ^ u ∣ Q) (hcop : p.Coprime Q)
    (hp_ne_neg : (p : ZMod (2 ^ u)) ≠ -1)
    {ζ : NumberField.RingOfIntegers E} (hζ : IsPrimitiveRoot (ζ : E) Q)
    (g : Equiv.Perm (E →+* ℂ_[p]))
    (hg_ζ : ∀ σ, (g σ) (ζ : E) = (σ (ζ : E)) ^ p)
    {l : FinPlace E}
    (hg_trans : ∀ σ₁ σ₂, placeOfEmb σ₁ = l → placeOfEmb σ₂ = l → ∃ j : ℕ, g^[j] σ₁ = σ₂)
    {τ₀ : InfinitePlace E} (hτ₀ : placeOfEmb (ιₚ.comp (Φ τ₀)) = l) :
    star l ≠ l := by
  intro h_eq
  set σ₀ : E →+* ℂ_[p] := ιₚ.comp (Φ τ₀)
  have h_conj_l : placeOfEmb (σ₀.comp (starRingEnd E)) = l := by
    rw [placeOfEmb_comp_star, hτ₀, h_eq]
  obtain ⟨e, he⟩ := hg_trans σ₀ (σ₀.comp (starRingEnd E)) hτ₀ h_conj_l
  have h_iter_ζ (k : ℕ) (σ : E →+* ℂ_[p]) : (g^[k] σ) (ζ : E) = (σ (ζ : E)) ^ (p ^ k) := by
    induction k generalizing σ with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', hg_ζ, ih, ← pow_mul, ← pow_succ]
  have h_star_ζ : star (ζ : E) = (ζ : E)⁻¹ := by
    have hnorm : ‖Φ τ₀ (ζ : E)‖ = 1 := by
      have hpow : ‖Φ τ₀ (ζ : E)‖ ^ Q = 1 := by
        rw [← norm_pow, ← map_pow, hζ.pow_eq_one, map_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne Q)).1 hpow
    have hne : Φ τ₀ (ζ : E) ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm]; exact one_ne_zero)
    apply (Φ τ₀).injective
    rw [map_star_complex, map_inv₀]
    exact mul_left_cancel₀ hne <| by
      change Φ τ₀ (ζ : E) * starRingEnd ℂ (Φ τ₀ (ζ : E)) = Φ τ₀ (ζ : E) * (Φ τ₀ (ζ : E))⁻¹
      rw [Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow, mul_inv_cancel₀ hne]
  have h_eval := DFunLike.congr_fun he (ζ : E)
  rw [h_iter_ζ, RingHom.comp_apply] at h_eval
  change (σ₀ (ζ : E)) ^ (p ^ e) = σ₀ (star (ζ : E)) at h_eval
  rw [h_star_ζ, map_inv₀] at h_eval
  have h_pow1 : (σ₀ (ζ : E)) ^ (p ^ e + 1) = 1 := by
    have hne : σ₀ (ζ : E) ≠ 0 := by
      intro h0
      have := hζ.pow_eq_one
      have h1 := congrArg σ₀ this
      rw [map_pow, h0, zero_pow (NeZero.ne Q), map_one] at h1
      exact zero_ne_one h1
    rw [pow_succ, h_eval, inv_mul_cancel₀ hne]
  have h_Q_dvd : Q ∣ p ^ e + 1 := (hζ.map_of_injective σ₀.injective).dvd_of_pow_eq_one _ h_pow1
  have h_unit : (ZMod.unitOfCoprime p hcop) ^ e = -1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have h0 : ((p ^ e + 1 : ℕ) : ZMod Q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h_Q_dvd
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h0
    simpa [ZMod.unitOfCoprime] using eq_neg_of_add_eq_zero_left h0
  exact Data.pow_ne_neg_one_of_ne_neg_one_two_pow hu h2u hcop hp_ne_neg h_unit

end GeneralCMCharacterContract

/-! ## One lift, evaluated at a neighbor -/

namespace New.Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-- The loss of the lift from `X_j` to `X_{j+1}` evaluated at a neighbor: `𝔯 = D.ceilLogLifts p` for
each low column (height below `n_{j+1}` and different from one) at a place of `placesInducing Λ`,
less the exact Frobenius-pattern divisibility bound `D.frobDivisibilityBound p j (placesInducing Λ)`. -/
noncomputable def liftLoss (Λ : Finset (FinPlace D.E)) (j : ℕ) : ℝ :=
  D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ,
    D.lowColumns j σ - D.frobDivisibilityBound p j (placesInducing Λ)

/-- At a non-split prime `p` (`¬SplitsCompletely P.F p`), a standard datum `φ` of level one for
`D.liftKernel ϑ j` multiplies `p`-adic gauges by at most `p ^ (-D.frobDivisibilityBound p j ∅)`
(consuming `h_div.weightedSchurDivisibility` directly; zero `norm_schurJet_le_intrinsic`, zero
base-place `P.localWeight`). -/
lemma mem_raises_neg_divisibilityBound (D : Data P) (h_div : P.HasStandardDataDivisibility D.src)
    (hp_nonsplit : ¬SplitsCompletely P.F p) (hp_not_dvd : ¬p ∣ P.q₁ D.towerExp) (ϑ : D.Twist)
    {j : ℕ} {φ : (D.homX j).finitePart} (hφ : φ.val ∈ standardData (D.homX j) 1) :
    φ ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (-D.frobDivisibilityBound p j ∅)) := by
  have h_exponent : D.frobDivisibilityBound p j ∅ =
      predictedDivisibilityOnWeight p (P.partner D.towerExp p) D.columnCount (D.n (j + 1))
        (P.frobPatternWeight D.towerExp p)
        (fun τ ↦ P.frobPatternWeight D.towerExp p τ 0) -
        diagramDigitSumLoss p D.columnCount (D.n (j + 1)) := by
    simp [frobDivisibilityBound, divisibilityBoundOnWeight, eraseHeightOne_empty]
  simp_rw [h_exponent, ← card_X]
  exact mem_raises_frobDivisibility h_div hp_nonsplit hp_not_dvd D.norm_iota_phi_star_piMBar_le_one hφ

/-! ## Local physical avoidance hypotheses (Contract 3, `translated-pattern-transfer.md`) -/

omit [PadicPlace p] in
/-- Let `p` be coprime to `ϑ.normQ` and not dividing `D.M * D.N`. Any prime `l` of `E` above `p`
contains none of `ϑ.normQ`, `D.piM`, `D.piMBar`, and `D.N`. -/
lemma notMem_asIdeal (hQ : p.Coprime ϑ.normQ) (hp_MN : ¬p ∣ D.M * D.N)
    {l : FinPlace D.E} (hl_mem : (p : NumberField.RingOfIntegers D.E) ∈ l.asIdeal) :
    ↑ϑ.normQ ∉ l.asIdeal ∧
    D.piM ∉ l.asIdeal ∧
    star D.piM ∉ l.asIdeal ∧
    ↑D.N ∉ l.asIdeal := by
  have h_level : ↑ϑ.normQ ∉ l.asIdeal := l.isPrime.notMem_of_isCoprime_of_mem hQ.cast hl_mem
  -- In the prime `l` above `p` the product `D.M * D.N = D.piM * star D.piM * D.N` is not contained.
  have h_MN : ↑(D.M * D.N) ∉ l.asIdeal := by rwa [l.natCast_mem_iff_dvd hl_mem]
  rw [Nat.cast_mul, ← piM_mul_star, l.isPrime.mul_mem_iff_mem_or_mem,
    l.isPrime.mul_mem_iff_mem_or_mem, not_or, not_or] at h_MN
  obtain ⟨⟨h_piM, h_piMBar⟩, h_N⟩ := h_MN
  exact ⟨h_level, h_piM, h_piMBar, h_N⟩

omit [PadicPlace p] in
/-- **Physical unramified-character hypothesis (Contract 3, `translated-pattern-transfer.md`).**
At any prime `l` of `E` above a prime `p` coprime to `ϑ.normQ` and not dividing `D.M * D.N`,
the base change `x ↦ ν(x/x̄)` of the twist `ν = rankTwist` of the character of each lift of the
chain, by a power of the splitting character fixed by the rank, is unramified at `l`. -/
lemma charUnramifiedAt_rankTwist (hQ : p.Coprime ϑ.normQ) (hp_MN : ¬p ∣ D.M * D.N)
    {l : FinPlace D.E} (hl_mem : (p : NumberField.RingOfIntegers D.E) ∈ l.asIdeal) (j k : ℕ) :
    CharUnramifiedAt (rankTwist (D.chainChar ϑ j) (D.X k)).baseChange.finPart l := by
  obtain ⟨h_level, h_piM, h_piMBar, h_N⟩ := D.notMem_asIdeal hQ hp_MN hl_mem
  have h_notMem_Q : l ∉ ϑ.Q ∧ star l ∉ ϑ.Q :=
    not_or.1 fun h_mem ↦ h_level (D.normQ_mem_and_notMem_of_mem_Q ϑ h_mem).left
  -- The tame part is trivial at `l` and `star l`: they are neither chosen places nor in `ϑ.Q`.
  apply D.hasWeight_liftChar.hasWeight_rankTwist.charUnramifiedAt <;>
    simp_all [liftTamePart, IsChosen, TameChar.pow, ϑ.toTameChar.tamePart_eq_one]

/-- **Physical spherical-vacuum hypothesis (Contract 3, `translated-pattern-transfer.md`).**
Let `Ψ` be a weak chain datum for `ϑ`, `p` a prime coprime to `ϑ.normQ` and not dividing
`D.M * D.N`, and `l` a prime of `E` above `p`. For every `x` in the support of `Ψ`, the
translated data `D.translateDatum x j` of the lifts are fixed by the vacuum projection at `l`. -/
lemma IsWeakChainDatum.projOn_translateDatum_eq_self (H : IsWeakChainDatum ϑ Ψ) {p : ℕ}
    [hp : Fact p.Prime] (hQ : p.Coprime ϑ.normQ) (hp_MN : ¬p ∣ D.M * D.N)
    {l : FinPlace D.E} (hl_mem : (p : NumberField.RingOfIntegers D.E) ∈ l.asIdeal)
    {x : D.Translations} (hx : x ∈ Ψ.support) (j : ℕ) :
    Space.projOn (homX j) {l} (D.translateDatum x j).val = (D.translateDatum x j).val := by
  obtain ⟨h_level, h_piM, h_piMBar, h_N⟩ := D.notMem_asIdeal hQ hp_MN hl_mem
  -- It suffices that `l` and `star l` avoid the level, and that neither is a chosen place.
  refine D.projOn_translateDatum (D.mem_integralAfter_of_mem_admissibleTranslations
    (H.support_subset _ hx) ?_)
  simp_all [star_eq_iff_star_eq, IsChosen, l.isPrime.mul_mem_iff_mem_or_mem]

omit [PadicPlace p] in
/-- **Physical source-level sphericality (Contract 3, `translated-pattern-transfer.md`):**
at any prime `l` above a prime `p` not dividing `D.M * D.N`, the maximal compact `maxCompactAt (D.X 0) l`
lies inside `D.levelX 0` (zero `IsMarked`/rational-companion/`chiK` hypotheses). -/
lemma maxCompactAt_le_levelX_of_not_dvd_M_mul_N (hp_MN : ¬p ∣ D.M * D.N) {l : FinPlace D.E}
    (hl_mem : (p : NumberField.RingOfIntegers D.E) ∈ l.asIdeal) :
    maxCompactAt (D.X 0) l ≤ D.levelX 0 := by
  have h_notMem (v : FinPlace D.E) (hv : ↑p ∈ v.asIdeal) : D.piM * D.piN ∉ v.asIdeal := by
    intro h_mem
    have h_norm : ((D.M * D.N : ℕ) : NumberField.RingOfIntegers D.E) ∈ v.asIdeal := by
      rw [Nat.cast_mul, ← piM_mul_star, ← piN_mul_star, mul_mul_mul_comm]
      exact v.asIdeal.mul_mem_right _ h_mem
    exact hp_MN ((v.natCast_mem_iff_dvd hv).1 h_norm)
  have h_le : maxCompactAt (D.X 0) l ≤ principalLevel (D.X 0) (D.piM * D.piN) := by
    refine inf_supportedOn_le_principalLevel fun w hw ↦ ?_
    obtain rfl : w = l := hw
    exact ⟨h_notMem w hl_mem,
      h_notMem (star w) (by simpa [mem_star_place] using hl_mem)⟩
  exact h_le.trans (D.principalLevel_le_levelX 0)

/-- **General-CM even-degree square-norm lemma (R11, Stage-1 & Stage-2 intrinsic hosts).**
For any CM field `E`, any prime `p`, and any split finite place `l` of `E` above `p`
(`star l ≠ l`) with even inertia degree `2 ∣ l.asIdeal.inertiaDeg ℤ`, we have
`l.q = (p ^ h) ^ 2` with `2 * h ≤ Core.numInfPlaces E`. -/
lemma _root_.New.exists_q_eq_sq_of_even_inertiaDeg {E : Type} [Field E] [CMType E] {p : ℕ}
    [hp : Fact p.Prime] {l : FinPlace E}
    (hl_mem : (p : NumberField.RingOfIntegers E) ∈ l.asIdeal)
    (hl_split : star l ≠ l) (h_even : 2 ∣ l.asIdeal.inertiaDeg ℤ) :
    ∃ h : ℕ, l.q = (p ^ h) ^ 2 ∧ 2 * h ≤ Core.numInfPlaces E := by
  classical
  set deg : ℕ := l.asIdeal.inertiaDeg ℤ
  have hq : l.q = p ^ deg := l.q_eq_pow_inertiaDeg hl_mem
  have h_le : deg ≤ Core.numInfPlaces E := by
    have h_star_mem : (p : NumberField.RingOfIntegers E) ∈ (star l).asIdeal := by
      rwa [mem_star_place, star_natCast]
    have h_star_deg : (star l).asIdeal.inertiaDeg ℤ = deg :=
      Nat.pow_right_injective hp.out.two_le <| by
        dsimp only
        rw [← (star l).q_eq_pow_inertiaDeg h_star_mem, q_star, hq]
    have h_sub : ({l, star l} : Finset (FinPlace E)) ⊆ finPlacesAbove E p := by
      intro w hw
      rw [mem_finPlacesAbove_iff hp.out]
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have h_sum_le : l.localDeg + (star l).localDeg ≤ 2 * Core.numInfPlaces E := by
      calc l.localDeg + (star l).localDeg
          = ∑ w ∈ ({l, star l} : Finset (FinPlace E)), w.localDeg := by
            rw [sum_pair hl_split.symm]
        _ ≤ ∑ w ∈ finPlacesAbove E p, w.localDeg := sum_le_sum_of_subset h_sub
        _ = Module.finrank ℚ E := sum_localDeg_eq_finrank E hp.out
        _ = 2 * Core.numInfPlaces E := finrank_eq_two_mul_card_infinitePlace E
    have h_l : deg ≤ l.localDeg :=
      Nat.le_mul_of_pos_left deg (l.asIdeal.ramificationIdx_pos ℤ)
    have h_sl : deg ≤ (star l).localDeg := by
      rw [← h_star_deg]
      exact Nat.le_mul_of_pos_left _ ((star l).asIdeal.ramificationIdx_pos ℤ)
    omega
  obtain ⟨h, h_deg⟩ := h_even
  exact ⟨h, by rw [hq, h_deg, pow_mul'], by omega⟩

open scoped Classical in
seal Finset.univ in
/-- **General-CM spherical Hecke-polynomial transfer through a theta kernel (R11, superseding
`SphericalChainTransfer.lean` in place).**
For any CM field `E` with `[CMType E] [WeilData E]`, any even ranks `n, m` with
`card m = card n + d`, any split prime `l` with `l.q = z ^ 2`, any `ν : AutChar E` with
`‖ιₚ (ν.baseChange.atUniformizer l)‖ ≤ 1` and unramified rank twists at `l`, and any
`Kernel n m κ e ea K ((stdSpace E n).hom (stdSpace E m)).finitePart` whose Weil action is
`pairWeil` twisted by `rankTwist ν n` and `rankTwist ν m`, there is ONE `p`-integral polynomial
`R : embValRing[X]` with `R.coeff 0 = 1` such that for every finite datum `F` equal to its vacuum
projection at `l` and every `φ` spherical at `l`, `K_th.lift F φ` is spherical at `l` and
`heckePolyOp … U (K_th.lift F φ) = R.aeval U • K_th.lift F (heckePolyOp … (z ^ d * U) φ)`. -/
theorem _root_.New.exists_heckePolyOp_thetaLift {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {d z : ℕ} (h_rank : Fintype.card m = Fintype.card n + d)
    (h_evenN : 2 ∣ Fintype.card n) (h_evenM : 2 ∣ Fintype.card m)
    {l : FinPlace E} (hl_split : star l ≠ l) (hq : l.q = z ^ 2)
    {ν : AutChar E} (h_unit : ‖ιₚ (ν.baseChange.atUniformizer l)‖ ≤ 1)
    (h_urN : CharUnramifiedAt (rankTwist ν n).baseChange.finPart l)
    (h_urM : CharUnramifiedAt (rankTwist ν m).baseChange.finPart l)
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e ea : NumberField.InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} [IsLevel K]
    (K_th : Kernel n m κ e ea K ((stdSpace E n).hom (stdSpace E m)).finitePart)
    (h_ω : ∀ (g : Gf E n) (g' : Gf E m) (F : ((stdSpace E n).hom (stdSpace E m)).finitePart),
      (K_th.ω (g, g') F).val =
        pairWeil (stdSpace E n) (stdSpace E m)
          (rankTwist ν n) (rankTwist ν m) ((1, g), (1, g')) F.val) :
    ∃ R : embValRing[X], R.coeff 0 = 1 ∧
      ∀ F : ((stdSpace E n).hom (stdSpace E m)).finitePart,
        ((stdSpace E n).hom (stdSpace E m)).projOn {l} F.val = F.val →
        ∀ φ ∈ sphericalAt (algFormRep κ e (n := n)) l,
          K_th.lift F φ ∈ sphericalAt (algFormRep κ ea) l ∧
          ∀ U : ℂ, heckePolyOp (algFormRep κ ea) hl_split U (K_th.lift F φ) =
            R.aeval U • K_th.lift F (heckePolyOp (algFormRep κ e) hl_split ((z : ℂ) ^ d * U) φ) := by
  have hz : (z : ℂ) ≠ 0 := fun hz ↦ by simpa [hq, Nat.cast_eq_zero.1 hz] using l.one_lt_q
  let χ : embValRing := ⟨ν.baseChange.atUniformizer l, h_unit⟩
  refine ⟨∏ k ∈ range d, (1 - C (l.q ^ k * z ^ Fintype.card n * χ) * .X),
    by simp [coeff_zero_prod], fun F h_vac φ hφ ↦ ?_⟩
  have h_equivariant (g : Gf E n) (g' : Gf E m) (v : AlgForm n κ e) :
      algFormRep κ ea g' (K_th.lift F v) = K_th.lift (K_th.ω (g, g') F) (algFormRep κ e g v) :=
    (K_th.lift_equivariant g g' F v).symm
  obtain ⟨h_sph, h_lift⟩ :=
    hecke_transfer_of_pairing h_rank h_urN h_urM hl_split h_vac K_th.lift F.property
      (fun g g' v ↦ ⟨K_th.ω (g, g') F, h_ω g g' F, h_equivariant g g' v⟩) hφ
  refine ⟨h_sph, fun U ↦ (h_lift U).trans ?_⟩
  have h_frob (r : Type) [Fintype r] (h_even : 2 ∣ Fintype.card r) :
      (rankTwist ν r).frobValue r l = z ^ Fintype.card r * χ := by
    rw [AutChar.frobValue, Exchange.spaceChar_rankTwist h_even, hq]
    simp only [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg z), Complex.ofReal_natCast, χ,
      HeckeChar.atUniformizer]
    exact mul_comm _ _
  have hχ : (χ : ℂ) ≠ 0 := by simp [χ, HeckeChar.atUniformizer]
  have h_scale : (l.q : ℂ) ^ d * (z ^ Fintype.card n * χ) / (z ^ Fintype.card m * χ) = z ^ d := by
    simp only [hq, h_rank, Nat.cast_pow]
    field
  rw [h_frob n h_evenN, h_frob m h_evenM, h_scale]
  simp [qPochhammer, map_prod, mul_assoc]

open scoped Classical in
/-- **General-CM triangular inversion of a Hecke-polynomial transfer identity (R11, superseding
`SphericalChainTransfer.exists_sum_heckeSplit_of_polynomial` in place).**
For any representations `π₁` on `V` (rank `n`) and `π₂` on `W` (rank `m`) with `card n ≤ card m`,
any split prime `l`, and any `R : embValRing[X]` with `R.coeff 0 = 1`, there exist `p`-integral
coefficients `c : ℕ → ℕ → embValRing` such that every linear map `Θ : V →ₗ[ℂ] W`, vector `φ : V`,
and scalar `s : ℂ` satisfying `heckePolyOp π₂ hl_split U (Θ φ) = R.aeval U • Θ (heckePolyOp π₁ hl_split (s * U) φ)`
also satisfies `∑ i' ≤ i, (c i i' : ℂ) • T_{i'} (Θ φ) = (s ^ i * l.q ^ i.choose 2) • Θ (T_i φ)`
for all `i ≤ card n`. -/
theorem _root_.New.exists_sum_heckeSplit_of_heckePolyOp {E n m V W : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (π₁ : Representation ℂ (Gf E n) V) (π₂ : Representation ℂ (Gf E m) W)
    {l : FinPlace E} (hl_split : star l ≠ l) (h_le : Fintype.card n ≤ Fintype.card m)
    {R : embValRing[X]} (hR : R.coeff 0 = 1) :
    ∃ c : ℕ → ℕ → embValRing, ∀ (Θ : V →ₗ[ℂ] W) (φ : V) (s : ℂ),
      (∀ U : ℂ, heckePolyOp π₂ hl_split U (Θ φ) =
        R.aeval U • Θ (heckePolyOp π₁ hl_split (s * U) φ)) →
      ∀ i ≤ Fintype.card n,
        ∑ i' ≤ i, (c i i' : ℂ) • heckeSplit π₂ hl_split i' (Θ φ) =
          (s ^ i * l.q ^ i.choose 2 : ℂ) • Θ (heckeSplit π₁ hl_split i φ) := by
  let b (i i' : ℕ) : embValRing :=
    PowerSeries.coeff i ((R : PowerSeries embValRing).invOfUnit 1 * .X ^ i')
  let c (i i' : ℕ) : embValRing := (-1) ^ i * (b i i' * ((-1) ^ i' * l.q ^ i'.choose 2))
  refine ⟨c, fun Θ φ s h_lift i hi ↦ ?_⟩
  have h_expand {r X : Type} [Fintype r] [DecidableEq r] [AddCommGroup X] [Module ℂ X]
      (σ : Representation ℂ (Gf E r) X) (t U : ℂ) (v : X) :
      heckePolyOp σ hl_split (t * U) v =
        ∑ j ∈ range (Fintype.card r + 1),
          U ^ j • ((-t) ^ j * l.q ^ j.choose 2 : ℂ) • heckeSplit σ hl_split j v := by
    simp only [heckePolyOp, heckePolyEval, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_smul, ← neg_mul, mul_pow, mul_comm (U ^ _), mul_right_comm]
  have h_poly (U : ℂ) :
      ∑ i' ∈ range (Fintype.card m + 1),
          U ^ i' • ((-1) ^ i' * l.q ^ i'.choose 2 : ℂ) • heckeSplit π₂ hl_split i' (Θ φ) =
        R.aeval U • ∑ i' ∈ range (Fintype.card n + 1),
          U ^ i' • ((-s) ^ i' * l.q ^ i'.choose 2 : ℂ) • Θ (heckeSplit π₁ hl_split i' φ) := by
    rw [← h_expand π₂ 1 U (Θ φ), one_mul, h_lift U, h_expand π₁ s U φ]
    simp only [map_sum, map_smul]
  have h_coeff :
      ∑ i' ∈ range (Fintype.card m + 1),
          (b i i' : ℂ) • ((-1) ^ i' * l.q ^ i'.choose 2 : ℂ) • heckeSplit π₂ hl_split i' (Θ φ) =
        ((-s) ^ i * l.q ^ i.choose 2 : ℂ) • Θ (heckeSplit π₁ hl_split i φ) :=
    sum_coeff_invOfUnit_smul_eq hR (mem_range_succ_iff.2 hi) h_poly
  have h_subset : Iic i ⊆ range (Fintype.card m + 1) := fun i' hi' ↦
    mem_range_succ_iff.2 ((mem_Iic.1 hi').trans (hi.trans h_le))
  rw [← sum_subset h_subset fun i' _ hi' ↦ by
    simp [b, PowerSeries.coeff_mul_X_pow', mem_Iic.not.1 hi']] at h_coeff
  calc ∑ i' ≤ i, (c i i' : ℂ) • heckeSplit π₂ hl_split i' (Θ φ)
      = ((-1) ^ i : ℂ) • ((-s) ^ i * l.q ^ i.choose 2 : ℂ) • Θ (heckeSplit π₁ hl_split i φ) := by
        simp [← h_coeff, smul_sum, c, smul_smul]
    _ = (s ^ i * l.q ^ i.choose 2 : ℂ) • Θ (heckeSplit π₁ hl_split i φ) := by
        rw [smul_smul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul]

omit hp in
/-- Let `p` be a natural number, `f = D.f` the number of infinite places of `D.E`, and `t = D.t`,
where the rank grows by `t + 1` at each lift. Put `z = p ^ h` and `q = z ^ 2` with `2 h ≤ f`. For
`i ≤ r ≤ t` the number `z ^ ((t + 1) i) * q ^ i.choose 2 = p ^ (h i (t + i))` divides
`p ^ (f r t)`. -/
lemma pow_mul_pow_choose_two_dvd {h i r : ℕ} (h_le_f : 2 * h ≤ D.f) (hi : i ≤ r) (hr : r ≤ D.t) :
    (p ^ h) ^ ((D.t + 1) * i) * ((p ^ h) ^ 2) ^ i.choose 2 ∣ p ^ (D.f * r * D.t) := by
  have h_choose : i + 2 * i.choose 2 = i * i := by
    induction i <;> grind [Nat.choose_one_right]
  have h_power : (p ^ h) ^ ((D.t + 1) * i) * ((p ^ h) ^ 2) ^ i.choose 2 =
      p ^ (h * (D.t * i + i * i)) := by
    rw [← h_choose]
    ring
  rw [h_power]
  refine pow_dvd_pow p ?_
  have h_i_le_t : i ≤ D.t := hi.trans hr
  calc h * (D.t * i + i * i) ≤ h * (D.t * r + D.t * r) := by gcongr
    _ = 2 * h * r * D.t := by ring
    _ ≤ D.f * r * D.t := by gcongr

omit hp in
/-- With `𝔯 = D.ceilLogLifts p`, the exponent `j f 𝔯 t` of the power of `p` needed for `j ≤ m` lifts
is at most `D.transferExponent p = 𝔯 f (n_m + 𝔯)`, as `m t ≤ n_m`. -/
lemma mul_le_transferExponent {j : ℕ} (hj : j ≤ D.m) :
    j * (D.f * D.ceilLogLifts p * D.t) ≤ D.transferExponent p := by
  have h_rank : j * D.t ≤ D.n D.m := (Nat.mul_le_mul hj D.t.le_succ).trans le_add_self
  calc j * (D.f * D.ceilLogLifts p * D.t) = D.ceilLogLifts p * D.f * (j * D.t) := by ring
    _ ≤ D.transferExponent p := Nat.mul_le_mul_left _ (h_rank.trans le_self_add)

/-! ## The valuation on the image of the scaled Hecke operators -/

/-- The action `b ↦ ω (1, b)` of the finite unitary group of `X_{j+1}` on the data of the lift from
`X_j` to `X_{j+1}`. -/
noncomputable abbrev liftTargetRep (ϑ : D.TameChar) (j : ℕ) :
    Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart :=
  (D.liftKernel ϑ j).ω.comp (.inr (Gf D.E (D.X j)) (Gf D.E (D.X (j + 1))))

/-- Let `ω` be the twisted Weil action of the theta lift `D.liftKernel ϑ j`, `a` an element of
the finite adelic unitary group of `X_j`, and `ψ` a datum fixed, under `b ↦ ω (1, b)`, by
`maxCompactAt _ l`, the elements of the maximal compact group
`stdLevel` that are `1` away from the split prime `l` and its conjugate. For `b` in `stdLevel`, the
operator `ω (a, b)` commutes at `ψ` with the Hecke operator of index `i` at `l`. -/
lemma liftKernel_omega_heckeSplit (ϑ : D.TameChar) (j : ℕ) {l : FinPlace D.E}
    (hl_split : star l ≠ l) (i : ℕ) {ψ : (D.homX j).finitePart}
    (hψ_sph : ψ ∈ levelSpace (liftTargetRep ϑ j) (maxCompactAt (D.X (j + 1)) l))
    (a : Gf D.E (D.X j)) {b : Gf D.E (D.X (j + 1))} (hb : b ∈ stdLevel D.E (D.X (j + 1))) :
    (D.liftKernel ϑ j).ω (a, b) (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) =
      heckeSplit (liftTargetRep ϑ j) hl_split i ((D.liftKernel ϑ j).ω (a, b) ψ) := by
  let k := D.liftKernel ϑ j
  let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart := liftTargetRep ϑ j
  calc k.ω (a, b) (heckeSplit ρ hl_split i ψ) = k.ω (a, 1) (ρ b (heckeSplit ρ hl_split i ψ)) := by
        simp [k, ρ, Kernel.omega_omega]
    _ = k.ω (a, 1) (heckeSplit ρ hl_split i (ρ b ψ)) := by
        rw [heckeSplit_comm_of_atPlace_mem hl_split i hψ_sph (mem_stdLevel_iff.1 hb l)]
    _ = heckeSplit ρ hl_split i (k.ω (a, 1) (ρ b ψ)) :=
        map_heckeSplit hl_split i _ (by simp [k, ρ, Kernel.omega_omega])
    _ = heckeSplit ρ hl_split i (k.ω (a, b) ψ) := by simp [k, ρ, Kernel.omega_omega]

/-- The lift takes the Hecke operators of the target group on the data to the Hecke operators on
the lifted forms. -/
lemma liftKernel_lift_heckeSplit (ϑ : D.TameChar) (j : ℕ) {l : FinPlace D.E} (hl_split : star l ≠ l)
    (i : ℕ) (ψ : (D.homX j).finitePart) (φ : D.FormX j) :
    (D.liftKernel ϑ j).lift (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) φ =
      heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
        ((D.liftKernel ϑ j).lift ψ φ) :=
  map_heckeSplit hl_split i ((D.liftKernel ϑ j).lift.flip φ) (by simp [← lift_equivariant _ 1])

end New.Data

/-! ## Character contract (`ERH.CharacterContract`, R12 / Contract #3 / PR `#1258`) -/

namespace ERH

open New New.Data Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel NumberField

open scoped Classical in
/-- **Character Contract (`ERH.CharacterContract`, R12 / Contract #3, `GoldbachResearch`
PR `#1258` `determinant-next-obstacle.md` §5 & `translated-pattern-transfer.md` pp. 2–6).**

Packages ONLY the pure character-balance, unramified-character, spherical-vacuum-projector, and
spherical-Hecke properties at an exceptional prime `p` (matching `ERH.CycleContract D p h F Λ T_op`):

1. **Split unramified prime pair with square residue norm & level avoidance (PR `#1258` §3 eqs. (4)–(5)):**
   `star_notMem`, `valuation_natCast`, `exists_q_eq_sq`, `not_dvd_M`, and `not_dvd_N`.
2. **Light-weight character balance (PR `#1258` §5, `translated-pattern-transfer.md` L127–155):**
   `weight_balance` asserts equal lift-weight fiber sums over `{τ | inducedPlace τ = l}` and
   `{τ | inducedPlace τ = star l}` for every `l ∈ Λ`, yielding `‖ιₚ ((D.chainChar ϑ e).baseChange.atUniformizer l)‖ = 1`
   via `CharacterContract.norm_baseChange_atUniformizer`.
3. **Physical unramified-character and spherical-vacuum hypotheses (`translated-pattern-transfer.md` pp. 5–6):**
   `charUnramifiedAt` (rank-twist base-change characters unramified at every `l ∈ Λ` whenever
   `p.Coprime ϑ.normQ`), `projOn_translateDatum` (translated finite data fixed by `Space.projOn {l}`),
   `maxCompactAt_le_levelX` (source level contains `maxCompactAt (D.X 0) l`), and `T_op_eq`.

The neighbor-lift gauge estimate is **NOT** a field of `ERH.CharacterContract`: it is **PROVED** as
a theorem (`ERH.CharacterContract.omega_neighbor_raises`) combining `ERH.CharacterContract` with
the Schur-jet charge divisibility bound (Contract #1 / `HasStandardDataDivisibility`).

**Live on `Main`'s proof path:** proved from pure native Frobenius data by
`ERH.characterContract_of_intrinsic` (invoked unconditionally on the intrinsic CM host `F = k(√−δ)`
by `ERH.characterContract_of_isMarked` via `ERH.intrinsicCharacterInput_of_isMarked`), and consumed
directly by `ERH.CharacterContract.omega_neighbor_raises` →
`ERH.CharacterContract.gaugeLe_scaledHeckeOperator_pow` →
`New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow` → `LocalDivisibility` →
`ShortAndEnough` → Theorem A → `MainInequality` → `ERH.main` → `Main.lean`.

**Explicit scope exclusions (PR `#1258` §6, `ERH-RESULTS.md` §R12):**
* Applies to odd good primes `p ∤ disc(F) Q M N`; does **NOT** cover the auxiliary ramified prime
  `P = Norm(δ)` (covered separately by Contract #5 / `ERH.AuxPrimeUpperContract`).
* Requires the same physical `WeilData`, row characters, and admissible translation packets; does
  **NOT** construct the principal polarization / norm-characteristic CM model over `F = k(√−δ)`
  or discharge the separate `ERH.CycleContract` colength bound. -/
structure CharacterContract {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (Λ : Finset (New.FinPlace D.E))
    (T_op : Λ → Module.End (New.embValRing (p := p)) D.SourceForm) : Prop where
  /-- `Λ` is disjoint from its complex conjugate (hence every `l ∈ Λ` is split: `star l ≠ l`). -/
  star_notMem : ∀ l ∈ Λ, star l ∉ Λ
  /-- `p` is a uniformizer at every `l ∈ Λ` (unramified). -/
  valuation_natCast : ∀ l ∈ Λ, l.valuation D.E p = WithZero.exp (-1 : ℤ)
  /-- Every `l ∈ Λ` has square residue norm `(p ^ h) ^ 2` with `2 * h ≤ D.f` (PR `#1258` eq. (5)). -/
  exists_q_eq_sq : ∀ l ∈ Λ, ∃ halfDeg : ℕ, l.q = (p ^ halfDeg) ^ 2 ∧ 2 * halfDeg ≤ D.f
  /-- `p` avoids the principal level `D.M = p₀ * p₁`. -/
  not_dvd_M : ¬p ∣ D.M
  /-- `p` avoids the terminal level prime `D.N`. -/
  not_dvd_N : p ≠ D.N
  /-- Full light-weight fiber balance between `{τ | inducedPlace τ = l}` and
  `{τ | inducedPlace τ = star l}` at every `l ∈ Λ` and lift step `j` (PR `#1258` §5). -/
  weight_balance : ∀ l ∈ Λ, ∀ (j : ℕ) (G : ℕ → ℝ),
    ∑ τ : D.Φ with New.Data.inducedPlace τ = l, G (D.liftWeight j τ) =
      ∑ τ : D.Φ with New.Data.inducedPlace τ = star l, G (D.liftWeight j τ)
  /-- Physical unramified-character hypothesis: for every twist `ϑ` with `p.Coprime ϑ.normQ`,
  every rank-twist base-change character is unramified at every `l ∈ Λ`. -/
  charUnramifiedAt : ∀ (ϑ : D.Twist), p.Coprime ϑ.normQ → ∀ l ∈ Λ, ∀ j k : ℕ,
    New.CharUnramifiedAt (New.rankTwist (D.chainChar ϑ j) (D.X k)).baseChange.finPart l
  /-- Physical spherical-vacuum projector hypothesis: for every weak chain datum `(ϑ, Ψ)` with
  `p.Coprime ϑ.normQ`, every translated datum `D.translateDatum x j` is fixed by `projOn {l}`. -/
  projOn_translateDatum : ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ),
    D.IsWeakChainDatum ϑ Ψ → p.Coprime ϑ.normQ → ∀ l ∈ Λ, ∀ x ∈ Ψ.support, ∀ j : ℕ,
      Space.projOn (D.homX j) {l} (D.translateDatum x j).val =
        (D.translateDatum x j).val
  /-- Physical source-level sphericality: `maxCompactAt (D.X 0) l ≤ D.levelX 0` for `l ∈ Λ`. -/
  maxCompactAt_le_levelX : ∀ l ∈ Λ, New.maxCompactAt (D.X 0) l ≤ D.levelX 0
  /-- `T_op l` is the scaled spherical Hecke operator `p ^ A_l • T_{l, 𝔯}` on `D.SourceForm`. -/
  T_op_eq : ∀ l : Λ,
    T_op l =
      (LinearMap.restrictScalars New.embValRing <|
        (p : ℂ) ^ D.heckeScalingExponent l.1 •
          (New.heckeSplit (New.algFormRep D.columnCount (D.lastEntry 0))
            (fun h ↦ star_notMem l.1 l.2 (h.symm ▸ l.2)) (D.ceilLogLifts p)).restrict
            fun _ hv ↦ New.heckeSplit_mem_levelSpace _ (D.ceilLogLifts p)
              (New.levelSpace_anti (maxCompactAt_le_levelX l.1 l.2) hv) New.IsLevel.le hv)

section CharacterContractConsumers

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : New.Parameters k} {D : New.Data P} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
  {Λ : Finset (New.FinPlace D.E)}
  {T_op : Λ → Module.End (New.embValRing (p := p)) D.SourceForm}

/-- Every prime `l ∈ Λ` in `ERH.CharacterContract` is split (`star l ≠ l`). -/
lemma CharacterContract.isSplit (hC : CharacterContract D p Λ T_op) {l : New.FinPlace D.E}
    (hl : l ∈ Λ) : star l ≠ l :=
  fun h_eq ↦ hC.star_notMem l hl (h_eq.symm ▸ hl)

open scoped Classical in
/-- **Frobenius character unit from `ERH.CharacterContract` (PR `#1258` §5):**
deduces `‖ιₚ ((D.chainChar ϑ e).baseChange.atUniformizer l)‖ = 1` directly from
`hC.weight_balance` and `hC.valuation_natCast` via general-CM
`New.AutChar.HasWeight.norm_baseChange_atUniformizer_eq_one`. -/
lemma CharacterContract.norm_baseChange_atUniformizer (hC : CharacterContract D p Λ T_op)
    (ϑ : D.TameChar) (e : ℕ) {l : New.FinPlace D.E} (hl : l ∈ Λ) :
    ‖New.ιₚ ((D.chainChar ϑ e).baseChange.atUniformizer l)‖ = 1 := by
  refine D.hasWeight_liftChar.norm_baseChange_atUniformizer_eq_one (hC.valuation_natCast l hl) ?_
  have h := hC.weight_balance l hl e (fun c ↦ -(c : ℝ))
  exact (Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦ by
    push_cast; rfl).trans
    (h.trans (Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦ by
      push_cast; rfl))

open scoped Classical in
/-- **Proved native per-place neighbor-lift gauge bound from `ERH.CharacterContract` + Schur-jet
charge bound** (`upper-per-place-gauge.md` §3 eq. (5) & §5; NOT a field of `CharacterContract`):
for ANY per-place jet scale `s_scale : D.Φ → ℂ` matching the carrier period profile product
`∏ τ, D.periodProfile τ ^ boxesAt = ∏ τ, s_scale τ ^ boxesAt`, derives
`ω (1, ofSplitPlaces g) (translateDatum x j) ∈ raises 1 1 (p ^ (∑ A_l + (𝔯 ∑ lowColumns - divB)))`
directly from `hC.weight_balance`, `New.omega_ofSplitPlaces_mem_raises_of_charges`, and the
Schur-jet charge bound `h_schur` on the native per-place series `(D.homX j).jetSeriesPi s_scale f`
(zero scalar pattern assumption). -/
theorem CharacterContract.omega_neighbor_raises (hC : CharacterContract D p Λ T_op)
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (H : D.IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {x : D.Translations} (hx : x ∈ Ψ.support) {j : ℕ}
    {s_scale : D.Φ → ℂ}
    (hs_prod : ∏ τ : D.Φ, D.periodProfile τ ^ New.boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ =
      ∏ τ : D.Φ, s_scale τ ^ New.boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ)
    {divB : ℝ}
    (h_schur : ∀ (J : New.FinPlace D.E → Finset (D.X (j + 1))),
      (∀ l ∈ Λ, #(J l) ≤ D.ceilLogLifts p) →
      ∀ f ∈ Parameters.standardData (D.homX j) 1,
      ∀ (rowFilling : WeylIndex (D.X (j + 1)) D.columnCount)
        (colFilling : WeylIndex (D.X j) D.columnCount),
        ‖ιₚ (schurJet D.columnCount
          ((D.homX j).jetSeriesPi s_scale f)
            rowFilling colFilling)‖ ≤
        (p : ℝ) ^ ((∑ τ : D.Φ, ∑ h : Fin (Fintype.card (D.X (j + 1))),
          ∑ c : Fin (D.columnCount τ h), ∑ b : Fin h,
            New.neighborChargeOf Λ J τ h.1 ((rowFilling τ).1 h c b) : ℕ) - divB))
    {g : (l : Λ) → Matrix.GeneralLinearGroup (D.X (j + 1)) (New.LocField l.val)}
    (hg : ∀ l : Λ, ∃ i ≤ D.ceilLogLifts p, g l ∈ New.basicDoubleCoset (D.X (j + 1)) l.val i) :
    (D.liftKernel ϑ j).ω (1, New.ofSplitPlaces hC.star_notMem g) (D.translateDatum x j) ∈
      (D.liftKernel ϑ j).raises 1 1
        ((p : ℝ) ^ (∑ l ∈ Λ, D.heckeScalingExponent l +
          (D.ceilLogLifts p * ∑ σ ∈ New.Data.placesInducing Λ, D.lowColumns j σ - divB))) := by
  have h_bal_last (J : New.FinPlace D.E → Finset (D.X (j + 1))) :
      ∑ τ : D.Φ, (∑ b : D.X (j + 1), (New.neighborExponentOf Λ J τ b : ℝ)) *
        D.lastEntry (j + 1) τ = 0 :=
    New.sum_neighborExponentOf_mul_eq_zero hC.star_notMem J (fun τ ↦ (D.lastEntry (j + 1) τ : ℝ))
      fun l hl ↦ by
        have h := hC.weight_balance l hl (j + 1) fun c ↦ ((D.n j / 2 : ℤ) - c : ℝ)
        simp only [lastEntry]
        exact (Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦ by
          push_cast; rfl).trans (h.trans (Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl)
            fun _ _ ↦ by push_cast; rfl))
  have h_one_lt : 1 < D.n (j + 1) := by
    have hpos : 0 < D.n (j + 1) := lt_of_lt_of_le D.k_pos (D.k_le_n (j + 1))
    obtain ⟨r, hr⟩ := D.n_even (j + 1)
    omega
  have h_col_eq :
      ((∑ τ : D.Φ with placeOfEmb (ιₚ.comp (New.Φ τ)) ∈ Λ, ∑ h : Fin (Fintype.card (D.X (j + 1))),
          ((if h.1 = 1 then D.columnCount τ h else 0) +
            D.ceilLogLifts p * if h.1 = 1 then 0 else D.columnCount τ h : ℕ) : ℕ) : ℝ) - divB =
      ∑ l ∈ Λ, D.heckeScalingExponent l +
        (D.ceilLogLifts p * ∑ σ ∈ New.Data.placesInducing Λ, D.lowColumns j σ - divB) := by
    have h_each (τ : D.Φ) :
        ∑ h : Fin (Fintype.card (D.X (j + 1))),
          ((if h.1 = 1 then D.columnCount τ h else 0) +
            D.ceilLogLifts p * if h.1 = 1 then 0 else D.columnCount τ h) =
        (if τ ∈ D.aPlaces then D.a else 0) + D.ceilLogLifts p * D.lowColumns j τ := by
      have h_top : (if τ ∈ D.aPlaces then D.a else 0) =
          ∑ h ∈ range (D.n (j + 1)), if h = 1 then D.columnCount τ h else 0 := by
        simp [columnCount, h_one_lt]
      simp only [h_top, lowColumns, mul_sum, ← card_X, sum_range, sum_add_distrib]
    have h_nat :
        ∑ τ : D.Φ with placeOfEmb (ιₚ.comp (New.Φ τ)) ∈ Λ, ∑ h : Fin (Fintype.card (D.X (j + 1))),
          ((if h.1 = 1 then D.columnCount τ h else 0) +
            D.ceilLogLifts p * if h.1 = 1 then 0 else D.columnCount τ h) =
        ∑ l ∈ Λ, D.heckeScalingExponent l +
          D.ceilLogLifts p * ∑ τ ∈ New.Data.placesInducing Λ, D.lowColumns j τ := by
      simp_rw [h_each, sum_add_distrib, ← mul_sum]
      congr 1
      rw [sum_heckeScalingExponent, mul_comm, sum_ite, sum_const, smul_eq_mul, sum_const_zero,
        add_zero]
      congr 1
      refine congrArg Finset.card ?_
      ext τ
      simp only [Finset.mem_inter, placesInducing, inducedPlace, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩,
        fun ⟨h2, h1⟩ ↦ ⟨(Finset.mem_filter.1 h1).2, h2⟩⟩
    rw [h_nat]
    push_cast
    ring
  rw [← h_col_eq, liftKernel,
    ← New.thetaKernel_eq_of_prod_pow_eq _ s_scale D.periodProfile
      (by simpa [New.boxesAt] using hs_prod.symm)]
  exact New.omega_ofSplitPlaces_mem_raises_of_charges
    (S := (Parameters.standardData (D.homX j) 1 : Set _))
    (fun _ hf _ hg _ hh ↦ pairWeil_mem_standardData
      (D.hasWeight_liftChar.hasWeight_rankTwist (n := D.X j))
      (D.hasWeight_liftChar.hasWeight_rankTwist (n := D.X (j + 1))) hf hg hh)
    (H.translateDatum_mem_standardData hQ hC.not_dvd_N hx j (.inr hC.not_dvd_M))
    hC.star_notMem hC.valuation_natCast hg h_bal_last h_schur

open scoped Classical in
/-- Hecke-polynomial transfer for one lift from `ERH.CharacterContract`. -/
lemma CharacterContract.exists_heckePolyOp_lift (hC : CharacterContract D p Λ T_op)
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (H : D.IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {l : New.FinPlace D.E} (hl : l ∈ Λ)
    {z : ℕ} (hq : l.q = z ^ 2) (e : ℕ) :
    ∃ R : embValRing[X], R.coeff 0 = 1 ∧ ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ U : ℂ, heckePolyOp (algFormRep D.columnCount (D.lastEntry (e + 1))) (hC.isSplit hl) U
            ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
          R.aeval U • (D.liftKernel ϑ e).lift (D.translateDatum x e)
            (heckePolyOp (algFormRep D.columnCount (D.lastEntry e)) (hC.isSplit hl)
              (z ^ (D.t + 1) * U) φ) := by
  have hk : Fintype.card (D.X (e + 1)) = Fintype.card (D.X e) + (D.t + 1) := by
    rw [card_X, card_X, n_succ]
  have h_even (k : ℕ) : 2 ∣ Fintype.card (D.X k) := by
    rw [card_X]; exact even_iff_two_dvd.1 (D.n_even k)
  obtain ⟨R, hR, h_tr⟩ := New.exists_heckePolyOp_thetaLift hk (h_even e) (h_even (e + 1))
    (hC.isSplit hl) hq (hC.norm_baseChange_atUniformizer ϑ.toTameChar (e + 1) hl).le
    (hC.charUnramifiedAt ϑ hQ l hl (e + 1) e)
    (hC.charUnramifiedAt ϑ hQ l hl (e + 1) (e + 1))
    (D.liftKernel ϑ e) (fun g g' F ↦ by rw [liftKernel_ω]; rfl)
  exact ⟨R, hR, fun x hx φ hφ ↦
    h_tr (D.translateDatum x e) (hC.projOn_translateDatum ϑ Ψ H hQ l hl x hx e) φ hφ⟩

open scoped Classical in
/-- Triangular Hecke-operator inversion for one lift from `ERH.CharacterContract`. -/
lemma CharacterContract.exists_sum_heckeSplit_lift_eq_smul (hC : CharacterContract D p Λ T_op)
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (H : D.IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {l : New.FinPlace D.E} (hl : l ∈ Λ)
    {z : ℕ} (hq : l.q = z ^ 2) (e : ℕ) :
    ∃ c : ℕ → ℕ → embValRing, ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ i ≤ D.n e,
          ∑ i' ≤ i, (c i i' : ℂ) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) (hC.isSplit hl) i'
                ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
            (z ^ ((D.t + 1) * i) * l.q ^ i.choose 2 : ℂ) •
              (D.liftKernel ϑ e).lift (D.translateDatum x e)
                (heckeSplit (algFormRep D.columnCount (D.lastEntry e)) (hC.isSplit hl) i φ) := by
  obtain ⟨R, hR, h_transfer⟩ := hC.exists_heckePolyOp_lift H hQ hl hq e
  have h_le : Fintype.card (D.X e) ≤ Fintype.card (D.X (e + 1)) := by
    rw [card_X, card_X]; exact D.n_mono e.le_succ
  obtain ⟨c, hc⟩ := New.exists_sum_heckeSplit_of_heckePolyOp
    (algFormRep D.columnCount (D.lastEntry e)) (algFormRep D.columnCount (D.lastEntry (e + 1)))
    (hC.isSplit hl) h_le hR
  refine ⟨c, fun x hx φ hφ ↦ ?_⟩
  obtain ⟨h_sph, h_lift⟩ := h_transfer x hx φ hφ
  refine ⟨h_sph, fun i hi ↦ ?_⟩
  simpa [pow_mul] using hc ((D.liftKernel ϑ e).lift (D.translateDatum x e)) φ
    ((z : ℂ) ^ (D.t + 1)) h_lift i (by rwa [card_X])

open scoped Classical in
/-- Uniform power-of-`p` Hecke-operator transfer for one lift from `ERH.CharacterContract`. -/
lemma CharacterContract.exists_sum_heckeSplit_lift_eq_pow_smul (hC : CharacterContract D p Λ T_op)
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (H : D.IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {l : New.FinPlace D.E} (hl : l ∈ Λ) (e : ℕ) :
    ∃ c : ℕ → ℕ → embValRing, ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ i ≤ D.ceilLogLifts p,
          ∑ i' ≤ i, (c i i' : ℂ) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) (hC.isSplit hl) i'
                ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
            (p : ℂ) ^ (D.f * D.ceilLogLifts p * D.t) •
              (D.liftKernel ϑ e).lift (D.translateDatum x e)
                (heckeSplit (algFormRep D.columnCount (D.lastEntry e)) (hC.isSplit hl) i φ) := by
  obtain ⟨halfDeg, hq, h_le_f⟩ := hC.exists_q_eq_sq l hl
  obtain ⟨c, h_transfer⟩ := hC.exists_sum_heckeSplit_lift_eq_smul H hQ hl hq e
  have h_le_t : D.ceilLogLifts p ≤ D.t := D.nat_le_of_hasLogBound
  have h_le_k : D.ceilLogLifts p ≤ D.k := D.nat_le_of_hasLogBound
  have h_dvd (i : ℕ) (hi : i ≤ D.ceilLogLifts p) : ∃ a : ℕ, p ^ (D.f * D.ceilLogLifts p * D.t) =
      a * ((p ^ halfDeg) ^ ((D.t + 1) * i) * l.q ^ i.choose 2) := by
    rw [hq]
    exact exists_eq_mul_left_of_dvd (pow_mul_pow_choose_two_dvd h_le_f hi h_le_t)
  choose! a ha using h_dvd
  refine ⟨fun i i' ↦ a i * c i i', fun x hx φ hφ ↦ ?_⟩
  obtain ⟨h_sph, h_lift⟩ := h_transfer x hx φ hφ
  refine ⟨h_sph, fun i hi ↦ ?_⟩
  have h_power : (p : ℂ) ^ (D.f * D.ceilLogLifts p * D.t) =
      a i * ((p ^ halfDeg : ℕ) ^ ((D.t + 1) * i) * l.q ^ i.choose 2) := mod_cast ha i hi
  rw [h_power, mul_smul, ← h_lift i (hi.trans (h_le_k.trans (D.k_le_n e))), smul_sum]
  simp [mul_smul]

open scoped Classical in
/-- Iterated Hecke-operator transfer over `e` lifts from `ERH.CharacterContract`. -/
lemma CharacterContract.exists_sum_heckeSplit_chain_eq_pow_smul (hC : CharacterContract D p Λ T_op)
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (H : D.IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {l : New.FinPlace D.E} (hl : l ∈ Λ) (e : ℕ) :
    ∃ c : ℕ → embValRing, ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
        chain (D.liftKernel ϑ) (D.translateDatum x) e φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry e)) l ∧
        ∑ i ≤ D.ceilLogLifts p, (c i : ℂ) •
            heckeSplit (algFormRep D.columnCount (D.lastEntry e)) (hC.isSplit hl) i
              (chain (D.liftKernel ϑ) (D.translateDatum x) e φ) =
          (p : ℂ) ^ (e * (D.f * D.ceilLogLifts p * D.t)) •
            chain (D.liftKernel ϑ) (D.translateDatum x) e
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (hC.isSplit hl)
                (D.ceilLogLifts p) φ) := by
  set r : ℕ := D.ceilLogLifts p
  induction e with
  | zero =>
    refine ⟨Pi.single r 1, fun x _ φ hφ ↦ ⟨hφ, ?_⟩⟩
    simp [chain, compUpTo, Pi.single_apply, apply_ite]
  | succ e ih =>
    obtain ⟨c, h_chain⟩ := ih
    obtain ⟨d, h_lift⟩ := hC.exists_sum_heckeSplit_lift_eq_pow_smul H hQ hl e
    refine ⟨fun i' ↦ ∑ i ∈ Icc i' r, c i * d i i', fun x hx φ hφ ↦ ?_⟩
    obtain ⟨h_sph, h_chain⟩ := h_chain x hx φ hφ
    obtain ⟨h_sph', h_lift⟩ := h_lift x hx _ h_sph
    refine ⟨h_sph', ?_⟩
    let Θ : D.FormX e →ₗ[ℂ] D.FormX (e + 1) := (D.liftKernel ϑ e).lift (D.translateDatum x e)
    let F : D.FormX 0 →ₗ[ℂ] D.FormX e := chain (D.liftKernel ϑ) (D.translateDatum x) e
    let T (j i : ℕ) : Module.End ℂ (D.FormX j) :=
      heckeSplit (algFormRep D.columnCount (D.lastEntry j)) (hC.isSplit hl) i
    calc ∑ i' ≤ r, ((∑ i ∈ Icc i' r, c i * d i i' : embValRing) : ℂ) • T (e + 1) i' (Θ (F φ))
        = ∑ i ≤ r, (c i : ℂ) • ∑ i' ≤ i, (d i i' : ℂ) • T (e + 1) i' (Θ (F φ)) := by
          simp only [smul_sum, smul_smul]
          rw [sum_comm' (t' := Iic r) (s' := fun i' ↦ Icc i' r) (by simp; omega)]
          simp [sum_smul]
      _ = (p : ℂ) ^ (D.f * r * D.t) • Θ (∑ i ≤ r, (c i : ℂ) • T e i (F φ)) := by
          rw [map_sum, smul_sum]
          refine sum_congr rfl fun i hi ↦ ?_
          rw [h_lift i (mem_Iic.1 hi), map_smul, smul_comm]
      _ = (p : ℂ) ^ ((e + 1) * (D.f * r * D.t)) • Θ (F (T 0 r φ)) := by
          rw [h_chain, map_smul, smul_smul, ← pow_add, Nat.succ_mul, add_comm (e * _)]

/-- Target-group spherical invariance of `D.translateDatum x j` at `l ∈ Λ` from
`ERH.CharacterContract`. -/
lemma CharacterContract.liftKernel_omega_translateDatum_of_mem_maxCompactAt
    (hC : CharacterContract D p Λ T_op) {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (H : D.IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ) {l : New.FinPlace D.E} (hl : l ∈ Λ)
    {x : D.Translations} (hx : x ∈ Ψ.support) (j : ℕ) {b : Gf D.E (D.X (j + 1))}
    (hb : b ∈ maxCompactAt (D.X (j + 1)) l) :
    (D.liftKernel ϑ j).ω (1, b) (D.translateDatum x j) = D.translateDatum x j := by
  have h_unram := hC.charUnramifiedAt ϑ hQ l hl (j + 1) j
  refine Subtype.ext ?_
  rw [liftKernel_ω]
  refine (pairWeil_eq_smul_of_projOn_eq {l}
    (hC.projOn_translateDatum ϑ Ψ H hQ l hl x hx j) (one_mem _) hb).trans ?_
  simp [h_unram.det_maxCompactAt_eq_one (hC.isSplit hl) hb, Prod.mk_one_one]

open scoped Classical in
/-- Hecke transfer along `j + 1` lifts from `ERH.CharacterContract`. -/
lemma CharacterContract.exists_hecke_transfer (hC : CharacterContract D p Λ T_op)
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (H : D.IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) (l : New.FinPlace D.E) (hl : l ∈ Λ) (j : ℕ) :
    (∀ x ∈ Ψ.support, ∀ b ∈ maxCompactAt (D.X (j + 1)) l,
      (D.liftKernel ϑ j).ω (1, b) (D.translateDatum x j) = D.translateDatum x j) ∧
    ∃ c : ℕ → ℂ,
      (j < D.m → ∀ i : ℕ, c i ∈ embValRing) ∧
      ∀ x ∈ Ψ.support,
        ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
          ∑ i ≤ D.ceilLogLifts p, c i •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) (hC.isSplit hl) i
                (chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) φ) =
            (p : ℂ) ^ D.transferExponent p • chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1)
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (hC.isSplit hl)
                (D.ceilLogLifts p) φ) := by
  refine ⟨fun x hx b hb ↦
    hC.liftKernel_omega_translateDatum_of_mem_maxCompactAt H hQ hl hx j hb, ?_⟩
  obtain ⟨c, h_chain⟩ := hC.exists_sum_heckeSplit_chain_eq_pow_smul H hQ hl (j + 1)
  set u : ℕ := (j + 1) * (D.f * D.ceilLogLifts p * D.t)
  refine ⟨fun i ↦ p ^ (D.transferExponent p - u : ℤ) * c i, fun hj i ↦ ?_, fun x hx φ hφ ↦ ?_⟩
  · rw [← Nat.cast_sub (mul_le_transferExponent hj), zpow_natCast]
    exact mul_mem (pow_mem (natCast_mem _ p) _) (c i).property
  · obtain ⟨-, h_chain⟩ := h_chain x hx φ hφ
    have h_power : (p : ℂ) ^ D.transferExponent p = p ^ (D.transferExponent p - u : ℤ) * p ^ u := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (NeZero.ne _), sub_add_cancel]
    simp [h_power, mul_smul, ← h_chain, smul_sum]

open scoped Classical in
/-- Moving a product of scaled Hecke operators `T_op` at `L : List Λ` onto the `j`-th lift datum
directly from `ERH.CharacterContract` + Schur-jet charge divisibility `h_schur` (calling the
proved theorem `CharacterContract.omega_neighbor_raises`). -/
lemma CharacterContract.exists_lift_eq_chain_scaledHeckeOperator
    (hC : CharacterContract D p Λ T_op) {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (H : D.IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ)
    (j : ℕ) {L : List Λ} (hL : L.Nodup) (s_scale : D.Φ → ℂ)
    (hs_prod : j < D.m →
      ∏ τ : D.Φ, D.periodProfile τ ^ New.boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ =
      ∏ τ : D.Φ, s_scale τ ^ New.boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ)
    (divB : ℝ)
    (h_schur : j < D.m → ∀ (J : New.FinPlace D.E → Finset (D.X (j + 1))),
      (∀ l ∈ Λ, #(J l) ≤ D.ceilLogLifts p) →
      ∀ f ∈ Parameters.standardData (D.homX j) 1,
      ∀ (rowFilling : WeylIndex (D.X (j + 1)) D.columnCount)
        (colFilling : WeylIndex (D.X j) D.columnCount),
        ‖ιₚ (schurJet D.columnCount
          ((D.homX j).jetSeriesPi s_scale f)
            rowFilling colFilling)‖ ≤
        (p : ℝ) ^ ((∑ τ : D.Φ, ∑ h : Fin (Fintype.card (D.X (j + 1))),
          ∑ c : Fin (D.columnCount τ h), ∑ b : Fin h,
            New.neighborChargeOf Λ J τ h.1 ((rowFilling τ).1 h c b) : ℕ) - divB)) :
    ∃ t : Module.End ℂ (D.homX j).finitePart, ∀ x ∈ Ψ.support,
      let newDatum : (D.homX j).finitePart := t (D.translateDatum x j)
      let k : Kernel (D.X j) (D.X (j + 1)) D.columnCount (D.lastEntry j) (D.lastEntry (j + 1))
          (D.levelX j) (D.homX j).finitePart := D.liftKernel ϑ j
      let C (e : ℕ) : D.FormX 0 →ₗ[ℂ] D.FormX e := chain (D.liftKernel ϑ) (D.translateDatum x) e
      (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
        k.ω (a, b) newDatum = t (k.ω (a, b) (D.translateDatum x j))) ∧
      (∀ y : D.SourceForm,
        k.lift newDatum (C j y.val) = C (j + 1) ((L.map T_op).prod y)) ∧
      ∀ g : (l : Λ) → Matrix.GeneralLinearGroup (D.X (j + 1)) (LocField l.val), j < D.m →
        (∀ l : Λ,
          if l ∈ L then
            g l = 1
          else
            ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) →
        k.ω (1, ofSplitPlaces hC.star_notMem g) newDatum ∈
          k.raises 1 1
            (p ^ ((L.map fun l : Λ ↦ (D.transferExponent p - D.heckeScalingExponent l.val : ℝ)).sum +
                ∑ l ∈ Λ, D.heckeScalingExponent l +
                (D.ceilLogLifts p * ∑ σ ∈ New.Data.placesInducing Λ, D.lowColumns j σ - divB))) := by
  have h_tr (l : Λ) := hC.exists_hecke_transfer H hQ l.val l.2 j
  have h_fix (l : Λ) := (h_tr l).1
  choose c hc h_hecke using fun l : Λ ↦ (h_tr l).2
  let k := D.liftKernel ϑ j
  let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart :=
    liftTargetRep ϑ.toTameChar j
  let s (l : Λ) : ℂ := p ^ D.heckeScalingExponent l.val / p ^ D.transferExponent p
  let op (l : Λ) : Module.End ℂ (D.homX j).finitePart :=
    ∑ i ≤ D.ceilLogLifts p, (c l i * s l) • heckeSplit ρ (hC.isSplit l.2) i
  refine ⟨(L.map op).prod, fun x hx ↦ ?_⟩
  have h_ab : ∀ M : List Λ,
      (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
        k.ω (a, b) ((M.map op).prod (D.translateDatum x j)) =
          (M.map op).prod (k.ω (a, b) (D.translateDatum x j))) ∧
      (∀ y : D.SourceForm,
        k.lift ((M.map op).prod (D.translateDatum x j))
            (chain (D.liftKernel ϑ) (D.translateDatum x) j y.val) =
          chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1)
            ((M.map T_op).prod y)) := by
    intro M
    induction M with
    | nil => exact ⟨by simp, fun y ↦ by simp [chain, compUpTo, k]⟩
    | cons l M ih =>
      obtain ⟨ih_comm, ih_lift⟩ := ih
      let newDatum : (D.homX j).finitePart := (M.map op).prod (D.translateDatum x j)
      have h_sph : newDatum ∈ levelSpace ρ (maxCompactAt (D.X (j + 1)) l.val) := by
        intro ⟨b, hb⟩
        change k.ω (1, b) newDatum = (1 : ℂ) • newDatum
        rw [one_smul, ih_comm 1 b hb.1, h_fix l x hx b hb]
      refine ⟨fun a b hb ↦ ?_, fun y ↦ ?_⟩
      · have h_comm (i : ℕ) : k.ω (a, b) (heckeSplit ρ (hC.isSplit l.2) i newDatum) =
            heckeSplit ρ (hC.isSplit l.2) i (k.ω (a, b) newDatum) :=
          liftKernel_omega_heckeSplit ϑ.toTameChar j (hC.isSplit l.2) i h_sph a hb
        simp [op, newDatum, ← ih_comm, hb, h_comm, k]
      · have h_lift (i : ℕ) (φ : D.FormX j) :
            k.lift (heckeSplit ρ (hC.isSplit l.2) i newDatum) φ =
              heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) (hC.isSplit l.2) i
                (k.lift newDatum φ) :=
          liftKernel_lift_heckeSplit ϑ.toTameChar j (hC.isSplit l.2) i newDatum φ
        let z : D.SourceForm := s l • (M.map T_op).prod y
        have hz : z.val ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0)) l.val :=
          levelSpace_anti (hC.maxCompactAt_le_levelX l.1 l.2) z.2
        have h_Top : (T_op l ((M.map T_op).prod y)).val =
            (p : ℂ) ^ D.heckeScalingExponent l.1 •
              heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (hC.isSplit l.2)
                (D.ceilLogLifts p) (((M.map T_op).prod y).val) := by
          rw [hC.T_op_eq l]; rfl
        have h_eval := h_hecke l x hx z.val hz
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
          mul_apply_eq_comp, mul_apply_eq_comp]
        change k.lift (op l newDatum) (chain (D.liftKernel ϑ) (D.translateDatum x) j y.val) =
          chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) (T_op l ((M.map T_op).prod y)).val
        have h_lhs : k.lift (op l newDatum) (chain (D.liftKernel ϑ) (D.translateDatum x) j y.val) =
            ∑ i ≤ D.ceilLogLifts p, (c l i * s l) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) (hC.isSplit l.2) i
                (chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) ((M.map T_op).prod y).val) := by
          simp only [op, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h_lift]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [ih_lift y]
        have h_rhs :
            (p : ℂ) ^ D.transferExponent p •
              chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1)
                (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (hC.isSplit l.2)
                  (D.ceilLogLifts p) z.val) =
            chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1)
              (T_op l ((M.map T_op).prod y)).val := by
          rw [h_Top, show z.val = s l • ((M.map T_op).prod y).val from rfl, map_smul, map_smul,
            map_smul, smul_smul]
          congr 1
          dsimp only [s]
          rw [mul_div_cancel₀ _ (by simp [NeZero.ne])]
        rw [h_lhs, ← h_rhs, ← h_eval]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show z.val = s l • ((M.map T_op).prod y).val from rfl, map_smul, map_smul, smul_smul]
  refine ⟨(h_ab L).1, (h_ab L).2, fun g hj hg ↦ ?_⟩
  have hp_pos : (0 : ℝ) < p := mod_cast hp.1.pos
  let u (l : Λ) : ℝ := (p : ℝ) ^ (D.transferExponent p - D.heckeScalingExponent l.val : ℝ)
  have h_coeff (l : Λ) (i : ℕ) (_ : i ≤ D.ceilLogLifts p) : ‖ιₚ (c l i * s l)‖ ≤ u l := by
    have hs : ‖ιₚ (s l)‖ = u l := by
      simp [s, u, rpow_sub, NeZero.pos, norm_p_eq_inv, div_eq_mul_inv, mul_comm]
    have hc_norm : ‖ιₚ (c l i)‖ ≤ 1 := hc l hj i
    rw [map_mul, norm_mul, hs]
    exact mul_le_of_le_one_left (rpow_nonneg hp_pos.le _) hc_norm
  have h_prod := k.omega_targetHeckeProduct_mem_raises hC.star_notMem (fun l ↦ hC.isSplit l.2)
    (fun _ ↦ D.ceilLogLifts p) (fun l i ↦ c l i * s l) u h_coeff (rpow_nonneg hp_pos.le _)
    (fun g' hg' ↦ hC.omega_neighbor_raises H hQ hx (hs_prod hj) (h_schur hj) hg') L hL g hg
  set Bj : ℝ := D.ceilLogLifts p * ∑ σ ∈ New.Data.placesInducing Λ, D.lowColumns j σ - divB
  have h_pow_eq : (L.map u).prod * (p : ℝ) ^ (∑ l ∈ Λ, D.heckeScalingExponent l + Bj) =
      (p : ℝ) ^ ((L.map fun l : Λ ↦ (D.transferExponent p - D.heckeScalingExponent l.val : ℝ)).sum +
        ∑ l ∈ Λ, D.heckeScalingExponent l + Bj) := by
    have h_map : ∀ M : List Λ, (M.map u).prod =
        (p : ℝ) ^ (M.map fun l : Λ ↦ (D.transferExponent p - D.heckeScalingExponent l.val : ℝ)).sum := by
      intro M
      induction M with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, iha, u, ← rpow_add hp_pos]
    rw [h_map L, ← rpow_add hp_pos, add_assoc]
  simpa only [op, Bj, h_pow_eq] using h_prod

/-- **Live on-path native per-place consumer of `ERH.CharacterContract` (`upper-per-place-gauge.md`
§3 eq. (5) & §5, R12 / Contract #3):**
for any `ERH.CharacterContract D p Λ T_op`, any weak chain datum `(ϑ, Ψ)` with
`p.Coprime ϑ.normQ`, any per-place jet scales `s_scale : ℕ → D.Φ → ℂ` matching the carrier period
profile products `∏ τ, D.periodProfile τ ^ boxesAt = ∏ τ, s_scale j τ ^ boxesAt`, any
Schur-jet charge divisibility bound `h_schur` on the native per-place series
`(D.homX j).jetSeriesPi (s_scale j) f` (zero scalar pattern assumption), and any integral source
form `v ∈ D.integralSourceForms`, the `D.m`-step restricted chain `D.restrictedChain ϑ Ψ` on
`((Λ.attach.toList.map T_op).prod ^ D.m) v` has `p`-adic gauge at most
`p ^ ∑ j < D.m, (#Λ * D.transferExponent p + (𝔯 ∑ lowColumns - divB j))`. -/
theorem CharacterContract.gaugeLe_scaledHeckeOperator_pow
    (hC : CharacterContract D p Λ T_op) {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (H : D.IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ)
    (s_scale : ℕ → D.Φ → ℂ)
    (hs_prod : ∀ j < D.m,
      ∏ τ : D.Φ, D.periodProfile τ ^ New.boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ =
      ∏ τ : D.Φ, s_scale j τ ^ New.boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ)
    (divB : ℕ → ℝ)
    (h_schur : ∀ j < D.m, ∀ (J : New.FinPlace D.E → Finset (D.X (j + 1))),
      (∀ l ∈ Λ, #(J l) ≤ D.ceilLogLifts p) →
      ∀ f ∈ Parameters.standardData (D.homX j) 1,
      ∀ (rowFilling : WeylIndex (D.X (j + 1)) D.columnCount)
        (colFilling : WeylIndex (D.X j) D.columnCount),
        ‖ιₚ (schurJet D.columnCount
          ((D.homX j).jetSeriesPi (s_scale j) f)
            rowFilling colFilling)‖ ≤
        (p : ℝ) ^ ((∑ τ : D.Φ, ∑ h : Fin (Fintype.card (D.X (j + 1))),
          ∑ c : Fin (D.columnCount τ h), ∑ b : Fin h,
            New.neighborChargeOf Λ J τ h.1 ((rowFilling τ).1 h c b) : ℕ) - divB j))
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m,
        (#Λ * D.transferExponent p +
          (D.ceilLogLifts p * ∑ σ ∈ New.Data.placesInducing Λ, D.lowColumns j σ - divB j)))
      (D.restrictedChain ϑ Ψ (((Λ.attach.toList.map T_op).prod ^ D.m) v)) := by
  classical
  let Y : Module.End embValRing D.SourceForm := (Λ.attach.toList.map T_op).prod
  have h_move (j : ℕ) : ∃ t : Module.End ℂ (D.homX j).finitePart, ∀ x ∈ Ψ.support,
      (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
        (D.liftKernel ϑ j).ω (a, b) (t (D.translateDatum x j)) =
          t ((D.liftKernel ϑ j).ω (a, b) (D.translateDatum x j))) ∧
      (∀ y : D.SourceForm,
        (D.liftKernel ϑ j).lift (t (D.translateDatum x j))
            (chain (D.liftKernel ϑ) (D.translateDatum x) j y.val) =
          chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) (Y y)) ∧
      (j < D.m → t (D.translateDatum x j) ∈
        (D.liftKernel ϑ j).raises 1 1 (p ^ (#Λ * D.transferExponent p +
          (D.ceilLogLifts p * ∑ σ ∈ New.Data.placesInducing Λ, D.lowColumns j σ - divB j)))) := by
    obtain ⟨t, ht⟩ := hC.exists_lift_eq_chain_scaledHeckeOperator H hQ j Λ.attach.nodup_toList
      (s_scale j) (hs_prod j) (divB j) (h_schur j)
    refine ⟨t, fun x hx ↦ ?_⟩
    obtain ⟨ht_comm, ht_lift, ht_raises⟩ := ht x hx
    refine ⟨ht_comm, ht_lift, fun hj ↦ ?_⟩
    simpa [← Nat.cast_sum, sum_attach, -List.map_subtype, Prod.mk_one_one] using ht_raises 1 hj
  choose t t_comm t_lift t_raises using h_move
  have h_chain (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      chain (D.liftKernel ϑ) (fun j ↦ t j (D.translateDatum x j)) j v =
        chain (D.liftKernel ϑ) (D.translateDatum x) j ((Y ^ j) v) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ← t_lift j x hx, ← ih]
      simp [chain, compUpTo]
  have h_comb : D.restrictedChain ϑ Ψ ((Y ^ D.m) v) =
      D.restrictToY (chainCombination ϑ Ψ (fun x j ↦ t j (D.translateDatum x j)) D.m v) := by
    simp +contextual [restrictedChain, Finsupp.sum, h_chain]
  have hv_gauge : GaugeLe 1 1 v.val := hv.2
  rw [h_comb]
  refine GaugeLe.restrictToY D hC.not_dvd_N ?_
  exact H.gaugeLe_chain hQ t (fun j x hx a b hb ↦ t_comm j x hx a b (D.isLevel_levelX.le hb)) 1
    (fun x hx j hj ↦ t_raises j x hx hj) hv_gauge

end CharacterContractConsumers

/-! ### PR `#1258` general-CM / intrinsic-host paper proof of `ERH.CharacterContract` -/

/-- **Named native inputs for PR `#1258` Contract #3 (`ERH.IntrinsicCharacterInput`):**
packages ONLY the pure geometric/algebraic field data of PR `#1258` §§2–3 & §5:
* physical avoidance `¬p ∣ D.M * D.N`, unramified places `Λ` above `p`, at most one per pair;
* intrinsic CM host subfield `F ⊆ D.E` inducing `Φ` and primitive root `ζ_Q ∈ 𝓞 D.E`
  (`4 ∣ q₀ ∣ Q`, `2 ^ u ∣ Q`, `p ≢ -1 mod 2 ^ u`, `Odd o₀`);
* native conjugate-return of odd minimal step `t` under the tree's constructed arithmetic
  Frobenius `New.padicFrobEquiv D.E p` (NOT assumed!), with opposite `q₀`-label on `D.bPlaces`.

Zero rational-companion, `chiK`, Galoisness of `F`, linear-disjointness, `omega_neighbor_raises`,
or Frobenius-existence assumptions; instantiated unconditionally on the intrinsic CM host
`F = k(√−δ)` for every totally real `k` and `hΛ : D.IsMarked Λ` by
`ERH.intrinsicCharacterInput_of_isMarked` on `Main`'s live proof path. -/
structure IntrinsicCharacterInput {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} (D : New.Data P) (p : ℕ)
    [Fact p.Prime] [New.PadicPlace p] (Λ : Finset (New.FinPlace D.E))
    (T_op : Λ → Module.End (New.embValRing (p := p)) D.SourceForm) : Prop where
  /-- `p` avoids the principal level primes `p₀, p₁` and terminal prime `D.N`. -/
  hp_MN : ¬p ∣ D.M * D.N
  /-- Every prime `l ∈ Λ` lies above `p`. -/
  hl_mem : ∀ l ∈ Λ, (p : 𝓞 D.E) ∈ l.asIdeal
  /-- `p` is unramified at every `l ∈ Λ`. -/
  hl_unif : ∀ l ∈ Λ, l.valuation D.E p = WithZero.exp (-1 : ℤ)
  /-- `Λ` contains at most one prime from each distinct conjugate pair `{l, star l}`
  (splitting `star l ≠ l` is proved below from `ζ` and `p ≢ -1 mod 2 ^ u`). -/
  h_pair : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, star l₁ = l₂ → l₁ = l₂
  /-- Primitive CM host subfield `F ⊆ D.E` inducing `Φ`, cyclotomic root `ζ_Q`, and odd minimal
  native conjugate-return `t` under `New.padicFrobEquiv D.E p` with opposite `q₀`-label on
  `D.bPlaces` (PR `#1258` §§2–3 & §5). -/
  native_frob_data :
    ∃ (F : Subfield D.E) (q₀ Q u : ℕ) (_ : NeZero q₀) (_ : NeZero Q)
      (hcop : p.Coprime Q) (hq₀Q : q₀ ∣ Q) (ζ : 𝓞 D.E),
      (∀ x ∈ F, star x ∈ F) ∧
      (∃ x ∈ F, star x ≠ x) ∧
      (∀ (σ : D.E →+* ℂ) (τ : D.Φ), (∀ x ∈ F, σ x = New.Φ τ x) → ∃ τ' : D.Φ, New.Φ τ' = σ) ∧
      4 ∣ q₀ ∧ 2 ≤ u ∧ 2 ^ u ∣ Q ∧ (p : ZMod (2 ^ u)) ≠ -1 ∧
      Odd (orderOf (-(ZMod.unitOfCoprime p (hcop.coprime_dvd_right hq₀Q)))) ∧
      IsPrimitiveRoot (ζ : D.E) Q ∧
      (∀ l ∈ Λ, ∃ (τ₀ : D.Φ) (t : ℕ),
        New.Data.inducedPlace τ₀ = l ∧ Odd t ∧
        (∀ x ∈ F, ((New.padicFrobEquiv D.E p)^[t] (New.ιₚ.comp (New.Φ τ₀))) x =
          (New.ιₚ.comp (New.Φ τ₀)) (star x)) ∧
        (∀ s : ℕ, 0 < s → s < t →
          ¬∀ x ∈ F, ((New.padicFrobEquiv D.E p)^[s] (New.ιₚ.comp (New.Φ τ₀))) x =
            (New.ιₚ.comp (New.Φ τ₀)) (star x)) ∧
        (∀ b ∈ D.bPlaces,
          New.Data.inducedPlace b = l ∨ New.Data.inducedPlace b = star l →
            (∀ x ∈ F, New.Φ b x = New.Φ τ₀ x) ∧
            New.ιₚ (New.Φ b ((ζ : D.E) ^ (Q / q₀))) =
              (New.ιₚ (New.Φ τ₀ ((ζ : D.E) ^ (Q / q₀))))⁻¹))
  /-- `T_op l` is the scaled spherical Hecke operator `p ^ A_l • T_{l, 𝔯}` on `D.SourceForm`. -/
  hT_op : ∀ (l : Λ) (hl_split : star l.1 ≠ l.1),
    T_op l =
      (LinearMap.restrictScalars New.embValRing <|
        (p : ℂ) ^ D.heckeScalingExponent l.1 •
          (New.heckeSplit (New.algFormRep D.columnCount (D.lastEntry 0)) hl_split
            (D.ceilLogLifts p)).restrict
            fun _ hv ↦ New.heckeSplit_mem_levelSpace _ (D.ceilLogLifts p)
              (New.levelSpace_anti
                (D.maxCompactAt_le_levelX_of_not_dvd_M_mul_N hp_MN (hl_mem l.1 l.2)) hv)
              New.IsLevel.le hv)

/-- **PR `#1258` general-CM / intrinsic-host paper proof of `ERH.CharacterContract`
(`determinant-next-obstacle.md` §§2–3 & §5, `translated-pattern-transfer.md` pp. 2–6):**
from `ERH.IntrinsicCharacterInput D p Λ T_op`, proves every field of `ERH.CharacterContract` using
the tree's constructed arithmetic Frobenius `New.padicFrobEquiv D.E p` (zero rational-companion,
`chiK`, Galoisness of `F`, or linear-disjointness assumptions):
1. Universal Frobenius transitivity at unramified primes (`New.exists_iterate_padicFrobEquiv_eq_of_unramified`);
2. Split prime pair `star l ≠ l` (`New.star_ne_of_primitiveRoot_and_frob`) and `star_notMem`;
3. Even inertia degree & square residue norm `l.q = (p ^ halfDeg) ^ 2` with `2 * halfDeg ≤ D.f`
   (`New.orderOf_dvd_inertiaDeg_of_primitiveRoot` + `New.exists_q_eq_sq_of_even_inertiaDeg`);
4. Light-weight `B`-exclusion on `{l, star l}` (`orbit_period_of_min_conj_return` +
   `New.Data.intrinsic_not_in_orbit_of_coord_neg_one`);
5. Full marked-weight fiber balance `weight_balance` via the `c g^t` bijection
   (`New.exists_swap_inducing_of_native_return`);
6. Physical unramified-character, spherical-vacuum projector, and source-level sphericality
   (`charUnramifiedAt_rankTwist`, `projOn_translateDatum_eq_self`,
   `maxCompactAt_le_levelX_of_not_dvd_M_mul_N`).

**Live on `Main`'s proof path** via `ERH.characterContract_of_isMarked`. -/
theorem characterContract_of_intrinsic {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} {D : New.Data P} {p : ℕ}
    [hp : Fact p.Prime] [New.PadicPlace p] {Λ : Finset (New.FinPlace D.E)}
    {T_op : Λ → Module.End (New.embValRing (p := p)) D.SourceForm}
    (hI : IntrinsicCharacterInput D p Λ T_op) :
    CharacterContract D p Λ T_op := by
  classical
  obtain ⟨F, q₀, Q, u, hq₀_nz, hQ_nz, hcop, hq₀Q, ζ, hF_star, hF_cm, hΦ_ind,
    h4, hu, h2u, hp_ne_neg, ho_odd, hζ, h_ret_all⟩ := hI.native_frob_data
  let g : Equiv.Perm (D.E →+* ℂ_[p]) := New.padicFrobEquiv D.E p
  have hg_place (σ : D.E →+* ℂ_[p]) : placeOfEmb (g σ) = placeOfEmb σ :=
    New.placeOfEmb_padicFrobEquiv σ
  have hg_star (σ : D.E →+* ℂ_[p]) : g (σ.comp (starRingEnd D.E)) = (g σ).comp (starRingEnd D.E) :=
    New.padicFrobEquiv_comp_ringHom σ (starRingEnd D.E)
  have hg_F (σ₁ σ₂ : D.E →+* ℂ_[p]) (h : ∀ x ∈ F, σ₁ x = σ₂ x) : ∀ x ∈ F, g σ₁ x = g σ₂ x :=
    fun x hx ↦ New.padicFrobEquiv_apply_eq_of_eq (h x hx)
  have hg_ζ (σ : D.E →+* ℂ_[p]) : (g σ) (ζ : D.E) = (σ (ζ : D.E)) ^ p :=
    New.padicFrobEquiv_primitiveRoot hcop hζ σ
  have hg_trans (l : New.FinPlace D.E) (hl : l ∈ Λ) (σ₁ σ₂ : D.E →+* ℂ_[p])
      (h₁ : placeOfEmb σ₁ = l) (h₂ : placeOfEmb σ₂ = l) : ∃ j : ℕ, g^[j] σ₁ = σ₂ :=
    New.exists_iterate_padicFrobEquiv_eq_of_unramified (hI.hl_mem l hl) (hI.hl_unif l hl) h₁ h₂
  have hcop_q₀ : p.Coprime q₀ := hcop.coprime_dvd_right hq₀Q
  have h_not_dvd_M : ¬p ∣ D.M := fun hM ↦ hI.hp_MN (hM.trans (dvd_mul_right D.M D.N))
  have h_not_dvd_N : p ≠ D.N := fun hN ↦ hI.hp_MN (hN ▸ dvd_mul_left D.N D.M)
  have h_split (l : New.FinPlace D.E) (hl : l ∈ Λ) : star l ≠ l := by
    obtain ⟨τ₀, _, hτ₀, -⟩ := h_ret_all l hl
    exact New.star_ne_of_primitiveRoot_and_frob hu h2u hcop hp_ne_neg hζ g hg_ζ
      (hg_trans l hl) hτ₀
  have h_star_notMem (l : New.FinPlace D.E) (hl : l ∈ Λ) : star l ∉ Λ :=
    fun hsl ↦ h_split l hl (hI.h_pair l hl (star l) hsl rfl).symm
  -- Step 2: `2 ∣ l.asIdeal.inertiaDeg ℤ` via `ord_Q(p) ∣ inertiaDeg_ℤ(l)` and `(p : ZMod 4) = 3`.
  have hp3 : (p : ZMod 4) = 3 := by
    let uq₀ : (ZMod q₀)ˣ := ZMod.unitOfCoprime p hcop_q₀
    have huq₀_pow : uq₀ ^ orderOf (-uq₀) = -1 := by
      have h1 : (-uq₀) ^ orderOf (-uq₀) = 1 := pow_orderOf_eq_one (-uq₀)
      rw [neg_pow, ho_odd.neg_one_pow] at h1
      exact neg_eq_iff_eq_neg.1 (by simpa using h1)
    exact (odd_of_pow_eq_neg_one_zmod h4 hcop_q₀ huq₀_pow).2.2
  have h_ordQ_even : 2 ∣ orderOf (ZMod.unitOfCoprime p hcop) := by
    let uQ : (ZMod Q)ˣ := ZMod.unitOfCoprime p hcop
    have h4Q : 4 ∣ Q := h4.trans hq₀Q
    have h1 : ((p : ZMod 4)) ^ orderOf uQ = 1 := by
      have h_ord : (uQ ^ orderOf uQ).val = (1 : ZMod Q) := by
        rw [pow_orderOf_eq_one, Units.val_one]
      have hcast := congrArg (ZMod.castHom h4Q (ZMod 4)) h_ord
      rw [Units.val_pow_eq_pow_val, map_pow, map_one] at hcast
      simpa [uQ, ZMod.unitOfCoprime] using hcast
    by_contra h_not_even
    obtain ⟨m, hm⟩ : Odd (orderOf uQ) := Nat.not_even_iff_odd.1 (by rwa [even_iff_two_dvd])
    rw [hm, hp3, pow_add, pow_mul, show (3 : ZMod 4) ^ 2 = 1 by decide, one_pow, one_mul,
      pow_one] at h1
    exact absurd h1 (by decide)
  have h_q_sq (l : New.FinPlace D.E) (hl : l ∈ Λ) :
      ∃ halfDeg : ℕ, l.q = (p ^ halfDeg) ^ 2 ∧ 2 * halfDeg ≤ D.f := by
    have h_even : 2 ∣ l.asIdeal.inertiaDeg ℤ :=
      h_ordQ_even.trans (New.orderOf_dvd_inertiaDeg_of_primitiveRoot (hI.hl_mem l hl) hcop hζ)
    exact New.exists_q_eq_sq_of_even_inertiaDeg (hI.hl_mem l hl) (h_split l hl) h_even
  -- Step 3 & 4: `B`-exclusion + `c g^t` bijection → full light-weight fiber balance.
  set ζ₀ : D.E := (ζ : D.E) ^ (Q / q₀)
  have hζ₀ : IsPrimitiveRoot ζ₀ q₀ := by
    have h_dvd : Q / q₀ ∣ Q := Nat.div_dvd_of_dvd hq₀Q
    have h_ne0 : Q / q₀ ≠ 0 := Nat.div_ne_zero_iff_of_dvd hq₀Q |>.2 ⟨NeZero.ne Q, NeZero.ne q₀⟩
    have h_prim := hζ.pow_of_dvd h_ne0 h_dvd
    rwa [Nat.div_div_self hq₀Q (NeZero.ne Q)] at h_prim
  have h_iter_ζ₀ (j : ℕ) (σ : D.E →+* ℂ_[p]) : (g^[j] σ) ζ₀ = (σ ζ₀) ^ (p ^ j) := by
    have h_iter_ζ (k : ℕ) (σ' : D.E →+* ℂ_[p]) : (g^[k] σ') (ζ : D.E) = (σ' (ζ : D.E)) ^ (p ^ k) := by
      induction k generalizing σ' with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', hg_ζ, ih, ← pow_mul, ← pow_succ]
    dsimp only [ζ₀]
    rw [map_pow, h_iter_ζ, map_pow, ← pow_mul, mul_comm (p ^ j), pow_mul]
  have h_weight_bal (l : New.FinPlace D.E) (hl : l ∈ Λ) (j : ℕ) (G : ℕ → ℝ) :
      ∑ τ : D.Φ with inducedPlace τ = l, G (D.liftWeight j τ) =
        ∑ τ : D.Φ with inducedPlace τ = star l, G (D.liftWeight j τ) := by
    obtain ⟨τ₀, t, hτ₀, ht_odd, h_ret, h_min, hB_spec⟩ := h_ret_all l hl
    set σ₀ : D.E →+* ℂ_[p] := ιₚ.comp (New.Φ τ₀)
    have h_star_ζ₀ : star ζ₀ = ζ₀⁻¹ := by
      have hnorm : ‖New.Φ τ₀ ζ₀‖ = 1 := by
        have hpow : ‖New.Φ τ₀ ζ₀‖ ^ q₀ = 1 := by
          rw [← norm_pow, ← map_pow, hζ₀.pow_eq_one, map_one, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne q₀)).1 hpow
      have hne : New.Φ τ₀ ζ₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm]; exact one_ne_zero)
      apply (New.Φ τ₀).injective
      rw [map_star_complex, map_inv₀]
      exact mul_left_cancel₀ hne <| by
        change New.Φ τ₀ ζ₀ * starRingEnd ℂ (New.Φ τ₀ ζ₀) = New.Φ τ₀ ζ₀ * (New.Φ τ₀ ζ₀)⁻¹
        rw [Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow, mul_inv_cancel₀ hne]
    have hσ₀_ζ₀_ne : σ₀ ζ₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrArg σ₀ hζ₀.pow_eq_one
      rw [map_pow, h0, zero_pow (NeZero.ne q₀), map_one] at h1
      exact zero_ne_one h1
    have h_period := orbit_period_of_min_conj_return hF_star hF_cm g hg_star hg_F σ₀ ht_odd h_ret h_min
    have h_excl := intrinsic_not_in_orbit_of_coord_neg_one h4 hcop_q₀ ht_odd ho_odd
    have h_no_B (b : D.Φ) (hb_pl : inducedPlace b = l ∨ inducedPlace b = star l) : b ∉ D.bPlaces := by
      intro hb
      obtain ⟨hb_F, hb_ζ₀⟩ := hB_spec b hb hb_pl
      rcases hb_pl with hb_l | hb_sl
      · obtain ⟨e, he⟩ := hg_trans l hl σ₀ (ιₚ.comp (New.Φ b)) hτ₀ hb_l
        have h2t : 2 * t ∣ e := (h_period.1 e).1 fun x hx ↦ by
          rw [he]; exact congrArg ιₚ (hb_F x hx)
        have h_eval : (σ₀ ζ₀) ^ (p ^ e) = (σ₀ ζ₀)⁻¹ := by
          rw [← h_iter_ζ₀, he]; exact hb_ζ₀
        have h_pow1 : (σ₀ ζ₀) ^ (p ^ e + 1) = 1 := by
          rw [pow_succ, h_eval, inv_mul_cancel₀ hσ₀_ζ₀_ne]
        have h_dvd : q₀ ∣ p ^ e + 1 :=
          (hζ₀.map_of_injective σ₀.injective).dvd_of_pow_eq_one _ h_pow1
        have h_unit : (ZMod.unitOfCoprime p hcop_q₀) ^ e = -1 := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
          have h0 : ((p ^ e + 1 : ℕ) : ZMod q₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h_dvd
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h0
          simpa [ZMod.unitOfCoprime] using eq_neg_of_add_eq_zero_left h0
        exact h_excl.1 e h2t h_unit
      · have h_conj_l : placeOfEmb ((ιₚ.comp (New.Φ b)).comp (starRingEnd D.E)) = l := by
          rw [placeOfEmb_comp_star]
          change star (inducedPlace b) = l
          rw [hb_sl, star_star]
        obtain ⟨e, he⟩ := hg_trans l hl σ₀ ((ιₚ.comp (New.Φ b)).comp (starRingEnd D.E)) hτ₀ h_conj_l
        have ⟨ht_dvd, h_odd_q⟩ := (h_period.2 e).1 fun x hx ↦ by
          rw [he, RingHom.comp_apply, starRingEnd_apply]
          exact congrArg ιₚ (hb_F (star x) (hF_star x hx))
        have h_eval : (σ₀ ζ₀) ^ (p ^ e) = σ₀ ζ₀ := by
          rw [← h_iter_ζ₀, he, RingHom.comp_apply, starRingEnd_apply, h_star_ζ₀, map_inv₀]
          change (ιₚ (New.Φ b ζ₀))⁻¹ = σ₀ ζ₀
          rw [hb_ζ₀, inv_inv]
          rfl
        have hp_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.out.one_le
        have h_pow1 : (σ₀ ζ₀) ^ (p ^ e - 1) = 1 := mul_right_cancel₀ hσ₀_ζ₀_ne <| by
          rw [← pow_succ, Nat.sub_add_cancel hp_pos, h_eval, one_mul]
        have h_dvd : q₀ ∣ p ^ e - 1 :=
          (hζ₀.map_of_injective σ₀.injective).dvd_of_pow_eq_one _ h_pow1
        have h_mod : p ^ e ≡ 1 [MOD q₀] := ((Nat.modEq_iff_dvd' hp_pos).2 h_dvd).symm
        have h_unit : -((ZMod.unitOfCoprime p hcop_q₀) ^ e) = -1 := by
          congr 1
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, Units.val_one]
          simpa [ZMod.unitOfCoprime, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).2 h_mod
        exact h_excl.2 e ht_dvd h_odd_q h_unit
    obtain ⟨e_swap, -⟩ := New.exists_swap_inducing_of_native_return hF_star hΦ_ind g
      hg_place hg_star hg_F (hg_trans l hl) hτ₀ h_ret
    calc ∑ τ : D.Φ with inducedPlace τ = l, G (D.liftWeight j τ)
        = ∑ τ : {τ : D.Φ // inducedPlace τ = l}, G (D.liftWeight j τ.1) :=
          Finset.sum_subtype (Finset.univ.filter fun τ : D.Φ ↦ inducedPlace τ = l)
            (fun _ ↦ by simp) (fun τ ↦ G (D.liftWeight j τ))
      _ = ∑ τ' : {τ : D.Φ // inducedPlace τ = star l}, G (D.liftWeight j τ'.1) := by
          refine Fintype.sum_equiv e_swap _ _ fun τ ↦ ?_
          have h1 : τ.1 ∉ D.bPlaces := h_no_B τ.1 (.inl τ.2)
          have h2 : (e_swap τ).1 ∉ D.bPlaces := h_no_B (e_swap τ).1 (.inr (e_swap τ).2)
          have h_w : (D.weight τ.1 : ℝ) = D.weight (e_swap τ).1 := by
            simp [cast_weight, ite_eq_right h1, ite_eq_right h2]
          simp [liftWeight_eq, Nat.cast_injective h_w]
      _ = ∑ τ : D.Φ with inducedPlace τ = star l, G (D.liftWeight j τ) :=
          (Finset.sum_subtype (Finset.univ.filter fun τ : D.Φ ↦ inducedPlace τ = star l)
            (fun _ ↦ by simp) (fun τ ↦ G (D.liftWeight j τ))).symm
  exact
    { star_notMem := h_star_notMem
      valuation_natCast := hI.hl_unif
      exists_q_eq_sq := h_q_sq
      not_dvd_M := h_not_dvd_M
      not_dvd_N := h_not_dvd_N
      weight_balance := h_weight_bal
      charUnramifiedAt := fun ϑ hQ l hl j' k' ↦
        D.charUnramifiedAt_rankTwist hQ hI.hp_MN (hI.hl_mem l hl) j' k'
      projOn_translateDatum := fun ϑ Ψ H hQ l hl x hx j' ↦
        H.projOn_translateDatum_eq_self hQ hI.hp_MN (hI.hl_mem l hl) hx j'
      maxCompactAt_le_levelX := fun l hl ↦
        D.maxCompactAt_le_levelX_of_not_dvd_M_mul_N hI.hp_MN (hI.hl_mem l hl)
      T_op_eq := fun l ↦ hI.hT_op l (h_split l.1 l.2) }

/-! ### Unconditional intrinsic-host (`F = k(√−δ)`) construction & live discharge on `Main` -/

/-- **Unconditional intrinsic-host (`F = k(√−δ)`) construction of `ERH.IntrinsicCharacterInput`**
for every totally real base field `k` and every marked set `hΛ : D.IsMarked Λ`, using ONLY the
intrinsic host `P.F = k(√−δ) ⊆ D.E`, `P.rEInt D.towerExp`, `P.zetaInt D.towerExp`, odd minimal
conjugate-return step `t = D.baseInertiaDeg p` under `New.padicFrobEquiv D.E p`, and
`hΛ.isExceptional.quadChar_eq_neg_one` (zero rational-companion, zero `chiK`, zero
`HasStandardDataDivisibility`, zero `hΛ.isConjugatePartner`). -/
theorem intrinsicCharacterInput_of_isMarked {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} {D : New.Data P} {p : ℕ}
    [hp : Fact p.Prime] [New.PadicPlace p] {Λ : Finset (New.FinPlace D.E)}
    (hΛ : D.IsMarked Λ) :
    IntrinsicCharacterInput D p Λ hΛ.scaledHeckeOperator := by
  classical
  obtain ⟨_, _, hp_MN⟩ := hΛ.not_dvd_M_mul_N
  have hcop : p.Coprime D.q₁ := hΛ.isExceptional.coprime_q₁
  have hp_ne_two : p ≠ 2 := fun h2 ↦
    Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (h2 ▸ dvd_rfl)
      (((by norm_num : 2 ∣ 18480).trans P.dvd_18480).trans (P.q₀.dvd_mul_right _)))
  -- Define the intrinsic CM host subfield `F = P.F = k(√−δ) ⊆ D.E`.
  let F : Subfield D.E := (algebraMap P.F D.E).fieldRange
  have hF_star : ∀ x ∈ F, star x ∈ F := by
    rintro _ ⟨c, rfl⟩
    exact ⟨star c, map_star_CM (algebraMap P.F D.E) c⟩
  have h_star_rE : star (P.rE D.towerExp) = -P.rE D.towerExp := by
    rw [Parameters.rE, ← map_star_CM, P.star_rF, map_neg]
  have h_star_k (a : k) : star (algebraMap k D.E a) = algebraMap k D.E a := by
    apply (New.Φ (P.basePlaceE D.towerExp)).injective
    rw [map_star_complex]
    have hreal : ComplexEmbedding.IsReal ((New.Φ (P.basePlaceE D.towerExp)).comp (algebraMap k D.E)) :=
      IsTotallyReal.complexEmbedding_isReal _
    simpa [RingHom.comp_apply] using RingHom.congr_fun hreal a
  have hF_cm : ∃ x ∈ F, star x ≠ x := by
    refine ⟨P.rE D.towerExp, ⟨P.rF, rfl⟩, ?_⟩
    rw [h_star_rE]
    intro h
    have h2 : (2 : D.E) * P.rE D.towerExp = 0 := by linear_combination -h
    have h0 : P.rE D.towerExp = 0 := (mul_eq_zero.1 h2).resolve_left two_ne_zero
    exact P.rF_ne_zero ((algebraMap P.F D.E).injective (by simpa [Parameters.rE] using h0))
  have hΦ_ind (σ : D.E →+* ℂ) (τ : D.Φ) (hσ : ∀ x ∈ F, σ x = New.Φ τ x) :
      ∃ τ' : D.Φ, New.Φ τ' = σ := by
    refine ⟨InfinitePlace.mk σ, (P.embOfPlace_eq_of_mk_eq D.towerExp rfl ?_).symm⟩
    rw [hσ (P.rE D.towerExp) ⟨P.rF, rfl⟩]
    exact P.phi_rE_im_pos D.towerExp τ
  -- Cyclotomic parameters matching `MarkedPrimes.lean`.
  obtain ⟨e_m, hm_eq, hs_eq⟩ := D.exists_m_eq_two_pow
  have hu : 2 ≤ e_m + 1 := by
    have h10 : 10000 ≤ 2 ^ (e_m + 1) := hm_eq ▸ D.ten_thousand_le_m
    by_contra hlt
    have he0 : e_m = 0 := by omega
    rw [he0] at h10; norm_num at h10
  have h4 : 4 ∣ P.q₀ := (by norm_num : 4 ∣ 18480).trans P.dvd_18480
  have hq₀Q : P.q₀ ∣ D.q₁ := P.q₀.dvd_mul_right _
  have h2u : 2 ^ (e_m + 1) ∣ D.q₁ := by
    have h_pow : 2 ^ (e_m + 1) ∣ 2 ^ D.towerExp := pow_dvd_pow 2 (by omega)
    exact (h_pow.trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)
  have hp_ne_neg : (p : ZMod (2 ^ (e_m + 1))) ≠ -1 := fun hneg ↦ by
    have h0 : ((p + 1 : ℕ) : ZMod (2 ^ (e_m + 1))) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, hneg, neg_add_cancel]
    exact hΛ.isExceptional.not_isPlusMinusOneModLifts (.inr (hm_eq ▸ (ZMod.natCast_eq_zero_iff _ _).1 h0))
  have ho_odd : Odd (orderOf (-(ZMod.unitOfCoprime p (hcop.coprime_dvd_right hq₀Q)))) := by
    have h_eq : orderOf (-(ZMod.unitOfCoprime p (hcop.coprime_dvd_right hq₀Q))) = D.o₀ p := by
      rw [o₀, ← orderOf_units]; congr 1
    rw [h_eq]; exact hΛ.isExceptional.odd_o₀
  -- Universal arithmetic Frobenius `g = New.padicFrobEquiv D.E p` on `k`.
  let g : Equiv.Perm (D.E →+* ℂ_[p]) := New.padicFrobEquiv D.E p
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr k :=
    P.not_dvd_discr_of_quadChar_ne_one hp.out
      ((mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeBelow P.basePlace))
      (by rw [hΛ.isExceptional.quadChar_eq_neg_one]; norm_num)
  have h_g_on_k (τ₀ : D.Φ) (h_row : P.placeRow D.towerExp τ₀ = P.basePlace) (s : ℕ) (a : k) :
      (g^[s] (New.ιₚ.comp (New.Φ τ₀))) (algebraMap k D.E a) =
        New.ιₚ ((frobPlace k s P.basePlace).embedding a) := by
    have h_emb_k : (New.Φ τ₀).comp (algebraMap k D.E) = P.basePlace.embedding := by
      rw [← h_row]; exact (P.placeRow_embedding D.towerExp τ₀).symm
    let Fk := galoisClosureC k
    let e₁ : k →+* PadicAlgCl p :=
      (liftToPadicAlgCl (g^[s] (New.ιₚ.comp (New.Φ τ₀)))).toRingHom.comp (algebraMap k D.E)
    let e₂ : k →+* PadicAlgCl p :=
      (padicEmbOfPlace Fk).toRingHom.comp
        (toGaloisClosureC k (frobPlace k s P.basePlace).embedding).toRingHom
    have h_cong (x : 𝓞 k) : (intQpBar p).valuation (e₁ x - e₂ x) < 1 := by
      have h_norm_lt : ‖e₁ x - e₂ x‖ < 1 := by
        rw [← norm_algebraMap' ℂ_[p] (e₁ x - e₂ x), map_sub]
        have hm1 : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ x) =
            (g^[s] (New.ιₚ.comp (New.Φ τ₀))) (algebraMap k D.E x) :=
          algebraMap_liftToPadicAlgCl _ _
        have hm2 : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ x) =
            New.ιₚ ((frobPlace k s P.basePlace).embedding (x : k)) :=
          algebraMap_padicEmbOfPlace Fk _
        rw [hm1, hm2]
        let xE : 𝓞 D.E := ⟨algebraMap k D.E x, x.2.map (algebraMap k D.E).toIntAlgHom⟩
        have h1 : ‖(g^[s] (New.ιₚ.comp (New.Φ τ₀))) (algebraMap k D.E x) -
            (New.ιₚ (P.basePlace.embedding (x : k))) ^ (p ^ s)‖ < 1 := by
          have h := New.norm_padicFrobEquiv_iterate_sub_pow_lt_one (p := p) s
            (New.ιₚ.comp (New.Φ τ₀)) xE
          have hval : (New.ιₚ.comp (New.Φ τ₀)) (xE : D.E) = New.ιₚ (P.basePlace.embedding (x : k)) := by
            change New.ιₚ (((New.Φ τ₀).comp (algebraMap k D.E)) (x : k)) = _
            rw [h_emb_k]
          rwa [hval] at h
        let xF : 𝓞 Fk := ⟨toGaloisClosureC k P.basePlace.embedding (x : k),
          x.2.map (toGaloisClosureC k P.basePlace.embedding).toRingHom.toIntAlgHom⟩
        have h2 : ‖New.ιₚ ((frobPlace k s P.basePlace).embedding (x : k)) -
            (New.ιₚ (P.basePlace.embedding (x : k))) ^ (p ^ s)‖ < 1 := by
          have h := frobAtGal_pow_spec Fk s xF
          rw [map_sub, map_pow] at h
          rw [frobPlace_embedding]
          exact h
        have hsplit : (g^[s] (New.ιₚ.comp (New.Φ τ₀))) (algebraMap k D.E x) -
            New.ιₚ ((frobPlace k s P.basePlace).embedding (x : k)) =
            ((g^[s] (New.ιₚ.comp (New.Φ τ₀))) (algebraMap k D.E x) -
              (New.ιₚ (P.basePlace.embedding (x : k))) ^ (p ^ s)) +
            -(New.ιₚ ((frobPlace k s P.basePlace).embedding (x : k)) -
              (New.ιₚ (P.basePlace.embedding (x : k))) ^ (p ^ s)) := by ring
        rw [hsplit]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 (by rw [norm_neg]; exact h2))
      by_cases hz : e₁ x - e₂ x = 0
      · simp [hz]
      · have h_not_inv : (e₁ x - e₂ x)⁻¹ ∉ intQpBar p := by
          intro hmem
          have hle : ‖(e₁ x - e₂ x)⁻¹‖ ≤ 1 := hmem
          rw [_root_.norm_inv] at hle
          exact not_lt_of_ge ((inv_le_one₀ (norm_pos_iff.2 hz)).1 hle) h_norm_lt
        exact lt_of_not_ge fun hge ↦ h_not_inv <| by
          rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
          exact inv_le_one_of_one_le₀ hge
    have h_eq := ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr
      (A := intQpBar p) (by simp [intQpBar, norm_p_lt_one]) hp_discr h_cong
    have hx := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (RingHom.congr_fun h_eq a)
    change algebraMap (PadicAlgCl p) ℂ_[p] (liftToPadicAlgCl (g^[s] (New.ιₚ.comp (New.Φ τ₀)))
      (algebraMap k D.E a)) =
      algebraMap (PadicAlgCl p) ℂ_[p] (padicEmbOfPlace Fk
        (toGaloisClosureC k (frobPlace k s P.basePlace).embedding a)) at hx
    rw [algebraMap_liftToPadicAlgCl, algebraMap_padicEmbOfPlace] at hx
    exact hx
  -- Helper: two places with the same `placeRow` agree on `P.rE` (both have positive imaginary part).
  have h_rE_eq_of_row_eq {τ₁ τ₂ : D.Φ} (hrow : P.placeRow D.towerExp τ₁ = P.placeRow D.towerExp τ₂) :
      New.Φ τ₁ (P.rE D.towerExp) = New.Φ τ₂ (P.rE D.towerExp) := by
    have hrE_sq : P.rE D.towerExp ^ 2 = -algebraMap k D.E (P.δ : k) := by
      rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F D.E]
    have hsq : (New.Φ τ₁ (P.rE D.towerExp)) ^ 2 = (New.Φ τ₂ (P.rE D.towerExp)) ^ 2 := by
      rw [← map_pow (New.Φ τ₁), ← map_pow (New.Φ τ₂), hrE_sq, map_neg, map_neg]
      have hemb1 := RingHom.congr_fun (P.placeRow_embedding D.towerExp τ₁) (P.δ : k)
      have hemb2 := RingHom.congr_fun (P.placeRow_embedding D.towerExp τ₂) (P.δ : k)
      change -(((New.Φ τ₁).comp (algebraMap k D.E)) (P.δ : k)) =
        -(((New.Φ τ₂).comp (algebraMap k D.E)) (P.δ : k))
      rw [← hemb1, ← hemb2, hrow]
    have h0 : (New.Φ τ₁ (P.rE D.towerExp) - New.Φ τ₂ (P.rE D.towerExp)) *
        (New.Φ τ₁ (P.rE D.towerExp) + New.Φ τ₂ (P.rE D.towerExp)) = 0 := by linear_combination hsq
    have hadd_ne : New.Φ τ₁ (P.rE D.towerExp) + New.Φ τ₂ (P.rE D.towerExp) ≠ 0 := by
      intro hzero
      have him := congrArg Complex.im hzero
      simp only [Complex.add_im, Complex.zero_im] at him
      linarith [P.phi_rE_im_pos D.towerExp τ₁, P.phi_rE_im_pos D.towerExp τ₂]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hadd_ne)
  refine
    { hp_MN := hp_MN
      hl_mem := fun l hl ↦ hΛ.natCast_mem_asIdeal hl
      hl_unif := fun l hl ↦ hΛ.valuation_natCast_eq_exp_neg_one hl
      h_pair := fun l₁ hl₁ l₂ hl₂ h ↦ absurd (h ▸ hl₂) (hΛ.star_notMem l₁ hl₁)
      native_frob_data := ⟨F, P.q₀, D.q₁, e_m + 1, inferInstance, inferInstance, hcop, hq₀Q,
        P.zetaInt D.towerExp, hF_star, hF_cm, hΦ_ind, h4, hu, h2u, hp_ne_neg, ho_odd,
        P.isPrimitiveRoot_zeta, fun l hl ↦ ?_⟩
      hT_op := fun _ _ ↦ rfl }
  -- Native conjugate-return at `l ∈ Λ` with `t = D.baseInertiaDeg p` (`Odd t`) on `F = P.F`.
  obtain ⟨τ₀, hτ₀_a, hτ₀_ind⟩ := hΛ.induced_by_aPlace l hl
  have hτ₀_row : P.placeRow D.towerExp τ₀ = P.basePlace := (Finset.mem_filter.1 hτ₀_a).2.1
  have hτ₀_cls : P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) τ₀ = 1 :=
    (Finset.mem_filter.1 hτ₀_a).2.2
  set t : ℕ := D.baseInertiaDeg p
  have ht_odd : Odd t := Odd.of_dvd_nat hΛ.isExceptional.odd_firstReturnStep (Nat.dvd_lcm_left _ _)
  have h_emb_k_τ₀ : (New.Φ τ₀).comp (algebraMap k D.E) = P.basePlace.embedding := by
    rw [← hτ₀_row]; exact (P.placeRow_embedding D.towerExp τ₀).symm
  -- Intrinsic conjugate-return at `τ₀` with `t = D.baseInertiaDeg p` (`Odd t`) from `P.quadChar`.
  have hcp_t : P.IsConjugatePartner D.towerExp p t τ₀ :=
    P.isConjugatePartner_of_quadChar_eq_neg_one
      (by rw [hτ₀_row]; exact hΛ.isExceptional.quadChar_eq_neg_one)
      (by rw [hτ₀_row]; exact dvd_rfl)
      (by rw [hτ₀_row]; change Odd (t / t); rw [Nat.div_self ht_odd.pos]; exact odd_one)
  have h_norm_rE : ‖New.ιₚ (New.Φ τ₀ (P.rE D.towerExp))‖ = 1 :=
    (P.norm_phi_rE_eq_one_iff_quadChar_ne_zero τ₀).2 (by
      rw [hτ₀_row, hΛ.isExceptional.quadChar_eq_neg_one]; norm_num)
  -- Show `g^[t] (ιₚ ∘ Φ τ₀) = (ιₚ ∘ Φ τ₀) ∘ star` on `P.rE D.towerExp` via `hcp_t`.
  have h_g_rE : (g^[t] (New.ιₚ.comp (New.Φ τ₀))) (P.rE D.towerExp) =
      (New.ιₚ.comp (New.Φ τ₀)) (star (P.rE D.towerExp)) := by
    set τ₁ : D.Φ := P.partner D.towerExp p t τ₀
    have hτ₁_row : P.placeRow D.towerExp τ₁ = P.basePlace := by
      rw [P.placeRow_partner D.towerExp hcop t, hτ₀_row,
        (frobPlace_eq_self_iff P.basePlace hp_discr t).2 dvd_rfl]
    have hτ₁_rE : New.Φ τ₁ (P.rE D.towerExp) = New.Φ τ₀ (P.rE D.towerExp) :=
      h_rE_eq_of_row_eq (hτ₁_row.trans hτ₀_row.symm)
    have h_pi_lt : ‖New.ιₚ (piPrime P.d p)‖ < 1 := norm_piPrime_lt_one P.d
    have h_conj_rE : starRingEnd ℂ (New.Φ τ₀ (P.rE D.towerExp)) = -New.Φ τ₀ (P.rE D.towerExp) := by
      change star (New.Φ τ₀ (P.rE D.towerExp)) = -New.Φ τ₀ (P.rE D.towerExp)
      rw [← map_star_complex, h_star_rE, map_neg]
    have h1 : ‖-(New.ιₚ (New.Φ τ₀ (P.rE D.towerExp))) -
        (New.ιₚ (New.Φ τ₀ (P.rE D.towerExp))) ^ (p ^ t)‖ < 1 := by
      have hle := norm_pow_sub_conj_partner_le_of_isConjugatePartner hcp_t (P.rEInt D.towerExp)
      rw [P.coe_rEInt, hτ₁_rE, h_conj_rE, map_neg, norm_sub_rev] at hle
      exact hle.trans_lt h_pi_lt
    have h2 : ‖(g^[t] (New.ιₚ.comp (New.Φ τ₀))) (P.rE D.towerExp) -
        (New.ιₚ (New.Φ τ₀ (P.rE D.towerExp))) ^ (p ^ t)‖ < 1 := by
      have h := New.norm_padicFrobEquiv_iterate_sub_pow_lt_one (p := p) t
        (New.ιₚ.comp (New.Φ τ₀)) (P.rEInt D.towerExp)
      simpa [P.coe_rEInt] using h
    have h_add_lt : ‖(g^[t] (New.ιₚ.comp (New.Φ τ₀))) (P.rE D.towerExp) +
        New.ιₚ (New.Φ τ₀ (P.rE D.towerExp))‖ < 1 := by
      have hsplit : (g^[t] (New.ιₚ.comp (New.Φ τ₀))) (P.rE D.towerExp) +
          New.ιₚ (New.Φ τ₀ (P.rE D.towerExp)) =
          ((g^[t] (New.ιₚ.comp (New.Φ τ₀))) (P.rE D.towerExp) -
            (New.ιₚ (New.Φ τ₀ (P.rE D.towerExp))) ^ (p ^ t)) +
          -(-(New.ιₚ (New.Φ τ₀ (P.rE D.towerExp))) -
            (New.ιₚ (New.Φ τ₀ (P.rE D.towerExp))) ^ (p ^ t)) := by ring
      rw [hsplit]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 (by rw [norm_neg]; exact h1))
    have hrE_sq : P.rE D.towerExp ^ 2 = -algebraMap k D.E (P.δ : k) := by
      rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F D.E]
    have hsq_eq : ((g^[t] (New.ιₚ.comp (New.Φ τ₀))) (P.rE D.towerExp)) ^ 2 =
        (New.ιₚ (New.Φ τ₀ (P.rE D.towerExp))) ^ 2 := by
      rw [← map_pow, ← map_pow New.ιₚ, ← map_pow (New.Φ τ₀), hrE_sq, map_neg, map_neg, map_neg,
        h_g_on_k τ₀ hτ₀_row t (P.δ : k), (frobPlace_eq_self_iff P.basePlace hp_discr t).2 dvd_rfl]
      change -New.ιₚ (P.basePlace.embedding (P.δ : k)) =
        -New.ιₚ (((New.Φ τ₀).comp (algebraMap k D.E)) (P.δ : k))
      rw [h_emb_k_τ₀]
    have h_pm : (g^[t] (New.ιₚ.comp (New.Φ τ₀))) (P.rE D.towerExp) =
          New.ιₚ (New.Φ τ₀ (P.rE D.towerExp)) ∨
        (g^[t] (New.ιₚ.comp (New.Φ τ₀))) (P.rE D.towerExp) =
          -New.ιₚ (New.Φ τ₀ (P.rE D.towerExp)) := by
      have h0 : ((g^[t] (New.ιₚ.comp (New.Φ τ₀))) (P.rE D.towerExp) -
            New.ιₚ (New.Φ τ₀ (P.rE D.towerExp))) *
          ((g^[t] (New.ιₚ.comp (New.Φ τ₀))) (P.rE D.towerExp) +
            New.ιₚ (New.Φ τ₀ (P.rE D.towerExp))) = 0 := by linear_combination hsq_eq
      rcases mul_eq_zero.1 h0 with ha | hb
      · exact .inl (sub_eq_zero.1 ha)
      · exact .inr (eq_neg_of_add_eq_zero_left hb)
    rcases h_pm with h_pos | h_neg
    · exfalso
      have h_norm_2 : ‖(2 : ℂ_[p])‖ = 1 :=
        ((p.coprime_primes hp.out Nat.prime_two).2 hp_ne_two).norm_natCast_eq_one ℂ_[p]
      rw [h_pos, show New.ιₚ (New.Φ τ₀ (P.rE D.towerExp)) + New.ιₚ (New.Φ τ₀ (P.rE D.towerExp)) =
        (2 : ℂ_[p]) * New.ιₚ (New.Φ τ₀ (P.rE D.towerExp)) by ring,
        norm_mul, h_norm_2, h_norm_rE, mul_one] at h_add_lt
      exact lt_irrefl 1 h_add_lt
    · rw [h_star_rE, map_neg]
      exact h_neg
  refine ⟨τ₀, t, hτ₀_ind, ht_odd, ?_, ?_, ?_⟩
  · -- `g^[t] (ιₚ ∘ Φ τ₀) = (ιₚ ∘ Φ τ₀) ∘ star` on all of `F = P.F = k(√−δ)`.
    rintro _ ⟨c, rfl⟩
    let T : Subalgebra k P.F :=
      { carrier := {y : P.F | (g^[t] (New.ιₚ.comp (New.Φ τ₀))) (algebraMap P.F D.E y) =
          (New.ιₚ.comp (New.Φ τ₀)) (star (algebraMap P.F D.E y))}
        mul_mem' := fun {a b} ha hb ↦ by
          change (g^[t] _) (algebraMap P.F D.E (a * b)) = _
          rw [map_mul, map_mul, star_mul', map_mul, ha, hb, mul_comm]
        one_mem' := by change (g^[t] _) (algebraMap P.F D.E 1) = _; simp
        add_mem' := fun {a b} ha hb ↦ by
          change (g^[t] _) (algebraMap P.F D.E (a + b)) = _
          rw [map_add, map_add, star_add, map_add, ha, hb]
        zero_mem' := by change (g^[t] _) (algebraMap P.F D.E 0) = _; simp
        algebraMap_mem' := fun a ↦ by
          change (g^[t] _) (algebraMap P.F D.E (algebraMap k P.F a)) = _
          rw [← IsScalarTower.algebraMap_apply k P.F D.E, h_g_on_k τ₀ hτ₀_row t a,
            (frobPlace_eq_self_iff P.basePlace hp_discr t).2 dvd_rfl, h_star_k]
          change New.ιₚ (P.basePlace.embedding a) = New.ιₚ (((New.Φ τ₀).comp (algebraMap k D.E)) a)
          rw [h_emb_k_τ₀] }
    have hle : Algebra.adjoin k ({P.rF} : Set P.F) ≤ T := by
      rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact h_g_rE
    exact hle (P.adjoin_rF_eq_top.symm ▸ Algebra.mem_top)
  · -- Minimality: `0 < s < t → ¬(g^[s] = star on F)`.
    intro s hs_pos hs_lt h_eq
    have h_frob_eq : frobPlace k s P.basePlace = P.basePlace := by
      have h_embs : (frobPlace k s P.basePlace).embedding = P.basePlace.embedding := by
        ext a
        apply New.ιₚ.injective
        rw [← h_g_on_k τ₀ hτ₀_row s a, h_eq (algebraMap k D.E a) ⟨algebraMap k P.F a, rfl⟩,
          h_star_k]
        change New.ιₚ (((New.Φ τ₀).comp (algebraMap k D.E)) a) = New.ιₚ (P.basePlace.embedding a)
        rw [h_emb_k_τ₀]
      rw [← InfinitePlace.mk_embedding (frobPlace k s P.basePlace), h_embs,
        InfinitePlace.mk_embedding]
    have h_dvd : t ∣ s := (frobPlace_eq_self_iff P.basePlace hp_discr s).1 h_frob_eq
    exact not_lt_of_ge (Nat.le_of_dvd hs_pos h_dvd) hs_lt
  · -- Every `b ∈ D.bPlaces` agrees with `τ₀` on `F = P.F` and has opposite `q₀`-label.
    intro b hb _
    have hb_row : P.placeRow D.towerExp b = P.basePlace := D.placeRow_of_mem_bPlaces b hb
    have hb_cls : P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) b = -1 :=
      D.placeClass_of_mem_bPlaces b hb
    have h_emb_k_b : (New.Φ b).comp (algebraMap k D.E) = P.basePlace.embedding := by
      rw [← hb_row]; exact (P.placeRow_embedding D.towerExp b).symm
    refine ⟨?_, ?_⟩
    · rintro _ ⟨c, rfl⟩
      let T : Subalgebra k P.F :=
        { carrier := {y : P.F | New.Φ b (algebraMap P.F D.E y) = New.Φ τ₀ (algebraMap P.F D.E y)}
          mul_mem' := fun {a₁ a₂} ha hb ↦ by
            change New.Φ b (algebraMap P.F D.E (a₁ * a₂)) = _
            rw [map_mul, map_mul, map_mul, ha, hb]
          one_mem' := by change New.Φ b (algebraMap P.F D.E 1) = _; simp
          add_mem' := fun {a₁ a₂} ha hb ↦ by
            change New.Φ b (algebraMap P.F D.E (a₁ + a₂)) = _
            rw [map_add, map_add, map_add, ha, hb]
          zero_mem' := by change New.Φ b (algebraMap P.F D.E 0) = _; simp
          algebraMap_mem' := fun a ↦ by
            change New.Φ b (algebraMap P.F D.E (algebraMap k P.F a)) = _
            rw [← IsScalarTower.algebraMap_apply k P.F D.E]
            change ((New.Φ b).comp (algebraMap k D.E)) a = ((New.Φ τ₀).comp (algebraMap k D.E)) a
            rw [h_emb_k_b, h_emb_k_τ₀] }
      have hle : Algebra.adjoin k ({P.rF} : Set P.F) ≤ T := by
        rw [Algebra.adjoin_le_iff]; rintro _ rfl
        exact h_rE_eq_of_row_eq (hb_row.trans hτ₀_row.symm)
      exact hle (P.adjoin_rF_eq_top.symm ▸ Algebra.mem_top)
    · -- `Φ b (ζ ^ (q₁ / q₀)) = (Φ τ₀ (ζ ^ (q₁ / q₀)))⁻¹`.
      have h_mul_eq : New.Φ b ((P.zetaInt D.towerExp : D.E) ^ (D.q₁ / P.q₀)) *
          New.Φ τ₀ ((P.zetaInt D.towerExp : D.E) ^ (D.q₁ / P.q₀)) = 1 := by
        change New.Φ b (P.ζ D.towerExp ^ (D.q₁ / P.q₀)) *
            New.Φ τ₀ (P.ζ D.towerExp ^ (D.q₁ / P.q₀)) = 1
        rw [map_pow, map_pow, P.phi_zeta_eq_zetaC_pow, P.phi_zeta_eq_zetaC_pow,
          ← pow_mul, ← pow_mul, ← pow_add]
        have h_dvd_sum : D.q₁ ∣
            (P.placeCoord D.towerExp b : ZMod D.q₁).val * (D.q₁ / P.q₀) +
            (P.placeCoord D.towerExp τ₀ : ZMod D.q₁).val * (D.q₁ / P.q₀) := by
          rw [← add_mul]
          have h_sum_q₀ : P.q₀ ∣
              (P.placeCoord D.towerExp b : ZMod D.q₁).val +
              (P.placeCoord D.towerExp τ₀ : ZMod D.q₁).val := by
            rw [← ZMod.natCast_eq_zero_iff]
            have h1 : (((P.placeCoord D.towerExp b : ZMod D.q₁).val : ℕ) : ZMod P.q₀) =
                (P.placeClass hq₀Q b : ZMod P.q₀) := by
              rw [Parameters.placeClass, ZMod.unitsMap_val, ← ZMod.cast_eq_val]
            have h2 : (((P.placeCoord D.towerExp τ₀ : ZMod D.q₁).val : ℕ) : ZMod P.q₀) =
                (P.placeClass hq₀Q τ₀ : ZMod P.q₀) := by
              rw [Parameters.placeClass, ZMod.unitsMap_val, ← ZMod.cast_eq_val]
            rw [Nat.cast_add, h1, h2, hb_cls, hτ₀_cls, Units.val_neg, Units.val_one, neg_add_cancel]
          obtain ⟨r, hr⟩ := h_sum_q₀
          refine ⟨r, ?_⟩
          rw [hr, mul_right_comm, Nat.mul_div_cancel' hq₀Q]
        obtain ⟨r, hr⟩ := h_dvd_sum
        rw [hr, pow_mul, (P.isPrimitiveRoot_zetaC D.towerExp).pow_eq_one, one_pow]
      have h_eq_inv : New.Φ b ((P.zetaInt D.towerExp : D.E) ^ (D.q₁ / P.q₀)) =
          (New.Φ τ₀ ((P.zetaInt D.towerExp : D.E) ^ (D.q₁ / P.q₀)))⁻¹ :=
        eq_inv_of_mul_eq_one_left h_mul_eq
      rw [h_eq_inv, map_inv₀]

/-- **Unconditional intrinsic-host (`F = k(√−δ)`) discharge of `ERH.CharacterContract`** for every
totally real `k` from any marked prime set `hΛ : D.IsMarked Λ` above an exceptional non-split prime
`p < D.x₁`, routed DIRECTLY through `ERH.characterContract_of_intrinsic` (zero `h_div`, zero
rational-companion, live on `Main`'s proof path). -/
theorem characterContract_of_isMarked {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} {D : New.Data P} {p : ℕ}
    [hp : Fact p.Prime] [New.PadicPlace p] {Λ : Finset (New.FinPlace D.E)}
    (hΛ : D.IsMarked Λ) :
    CharacterContract D p Λ hΛ.scaledHeckeOperator :=
  characterContract_of_intrinsic (intrinsicCharacterInput_of_isMarked hΛ)

end ERH

namespace New.Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

open Finset Real

/-- The level-one jet series evaluated at the place scales of the physical
kernel for the lift from stage `j` to stage `j + 1`. -/
def chainJetFamily (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p] (j : ℕ)
    (s : D.Φ → ℂ) : Set (MvPowerSeries (D.Φ × D.X (j + 1) × D.X j) (PadicComplex p)) :=
  {F | ∃ f ∈ Parameters.standardData (D.homX j) 1,
    F = ((D.homX j).jetSeriesPi s f).map ιₚ}

open scoped Classical in
/-- Transfer a weighted Schur count through all the lifts. The exits, partner
map on exits, and rates can change from one lift to the next. The
prime-pair identity is needed only on actual exits. -/
theorem IsWeakChainDatum.gaugeLe_weightedSourceExits (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ)
    {s : ℕ → D.Φ → ℂ}
    (hs : ∀ j < D.m, (∏ τ : D.Φ, D.periodProfile τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ) =
      ∏ τ : D.Φ, s j τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ)
    {S : ℕ → D.Φ → Set ℕ} {pr : ℕ → ℕ → D.Φ → D.Φ}
    {wt : ℕ → D.Φ → ℕ → ℝ} {w0 : ℕ → D.Φ → ℝ}
    (hpair : ∀ j < D.m, ∀ τ e, e ∈ S j τ →
      D.inducedPlace (pr j e τ) = star (D.inducedPlace τ))
    (hW : ∀ j < D.m, ERH.WeightedSchurDivisibility (S j) (pr j) (wt j) (w0 j)
        (D.chainJetFamily p j (s j)))
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, (#Λ * D.transferExponent p +
        (D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ, D.lowColumns j σ -
          divisibilityBoundOnWeight p (pr j) D.columnCount (D.n (j + 1))
            (wt j) (w0 j) (placesInducing Λ))))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) := by
  apply (ERH.characterContract_of_isMarked hΛ).gaugeLe_scaledHeckeOperator_pow H hQ s hs _ _ hv
  intro j hj J _ f hf i' i
  have h := hW j hj ⟨f, hf, rfl⟩ (isLiftWeight_columnCount j).1 (placesInducing Λ)
    (New.neighborChargeOf Λ J) (fun τ e he h b _ _ hm ↦
      New.neighborChargeOf_ne_zero_or_partner hΛ.star_notMem J (hpair j hj τ e he) h b
        (by
          rcases hm with hs | ⟨rfl, ht⟩
          · exact .inl (mem_filter.mp hs).2
          · exact .inr ⟨rfl, (mem_filter.mp ht).2⟩)) i' i
  rw [New.map_schurJet (isLiftWeight_columnCount j)]
  refine h.trans (rpow_le_rpow_of_exponent_le (mod_cast hp.out.one_le) ?_)
  simp only [divisibilityBoundOnWeight, ← card_X]
  exact sub_le_sub_left (sub_le_sub_left
    (polyDigitSumLoss_columnDetProd_le_diagramDigitSumLoss i') _) _

open scoped Classical in
/-- The source-dependent count of charged minor products gives a bound on the
whole Hecke image of the restricted chain, with the exit rate of each source
and the digit-sum loss of each lift. -/
theorem IsWeakChainDatum.gaugeLe_patternSourceExits (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ)
    {s : ℕ → D.Φ → ℂ}
    (hs : ∀ j < D.m, (∏ τ : D.Φ, D.periodProfile τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ) =
      ∏ τ : D.Φ, s j τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ)
    {S : ℕ → D.Φ → Set ℕ} {pr : ℕ → ℕ → D.Φ → D.Φ} {vπ : ℕ → ℝ}
    (hpair : ∀ j < D.m, ∀ τ e, e ∈ S j τ →
      D.inducedPlace (pr j e τ) = star (D.inducedPlace τ))
    (hc : ∀ j < D.m, ERH.PatternCountContract (S j) (pr j) (vπ j)
      (D.chainJetFamily p j (s j)))
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, (#Λ * D.transferExponent p +
        (D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ, D.lowColumns j σ -
          divisibilityBoundOnWeight p (pr j) D.columnCount (D.n (j + 1))
            (fun τ e ↦ if e ∈ S j τ then vπ j else 0)
            (fun τ ↦ if 0 ∈ S j τ then vπ j else 0) (placesInducing Λ))))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) :=
  H.gaugeLe_weightedSourceExits hQ hΛ hs hpair
    (fun j hj ↦ (hc j hj).toWeightedSchurDivisibility) hv

/-- The native weighted estimates needed at one prime by this particular chain at an arbitrary
per-place kernel profile `s₀ : D.Φ → ℂ`. Each lift may use a per-place scale profile with the
same box-weighted product as `s₀`. -/
def HasChainExitCountAt (D : Data P) (s₀ : D.Φ → ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  ∃ sc : ℕ → D.Φ → ℂ, ∀ j < D.m,
    (∏ τ : D.Φ, s₀ τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ) =
      ∏ τ : D.Φ, sc j τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ ∧
    ERH.WeightedSchurDivisibility (P.frobExitSet D.towerExp p) (P.partner D.towerExp p)
      (P.frobPatternWeight D.towerExp p) (fun τ ↦ P.frobPatternWeight D.towerExp p τ 0)
      (D.chainJetFamily p j (sc j))

open scoped Classical in
/-- At an unramified value of the auxiliary radical (`p ≠ d`) and any per-place kernel profile `s₀`,
the per-source rate identity and pattern form in each edge contract give `D.HasChainExitCountAt s₀ p`. -/
theorem HasChainExitCountAt.of_pattern {s₀ : D.Φ → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp_d : p ≠ P.d) {sc : ℕ → D.Φ → ℂ}
    (hs : ∀ j < D.m,
      (∏ τ : D.Φ, s₀ τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ) =
        ∏ τ : D.Φ, sc j τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ)
    (hc : ∀ j < D.m, ERH.PatternCountContract (P.frobExitSet D.towerExp p)
      (P.partner D.towerExp p) 1 (D.chainJetFamily p j (sc j))) : D.HasChainExitCountAt s₀ p := by
  refine ⟨sc, fun j hj ↦ ⟨hs j hj, ?_⟩⟩
  have hw : P.frobPatternWeight D.towerExp p = fun τ e ↦
      if e ∈ P.frobExitSet D.towerExp p τ then 1 else 0 :=
    funext fun τ ↦ funext fun e ↦ ERH.frobPatternWeight_eq_indicator_of_ne_d P hp_d τ e
  rw [hw]
  intro F hF κ hκ marked w hw i' i
  exact (hc j hj).toWeightedSchurDivisibility hF hκ marked w hw i' i

/-- Multihomogeneity permits a per-place scale contracting an upper frame precisely
when the box-weighted product of the requested profile `t : ι → ℂ` contracts. -/
theorem exists_scaleProfile_iff {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (b : ι → ℕ) (t u : ι → ℂ) (hu : ∀ τ, u τ ≠ 0) :
    (∃ sc : ι → ℂ, (∏ τ, t τ ^ b τ) = ∏ τ, sc τ ^ b τ ∧
      ∀ τ, ‖ιₚ (sc τ / u τ)‖ ≤ 1) ↔
      ‖ιₚ ((∏ τ, t τ ^ b τ) / ∏ τ, u τ ^ b τ)‖ ≤ 1 := by
  classical
  constructor
  · rintro ⟨sc, ht, hc⟩
    rw [ht, ← prod_div_distrib, map_prod, norm_prod]
    refine prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun τ _ ↦ ?_)
    rw [← div_pow, map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hc τ)
  · intro ht
    by_cases h0 : (∑ τ, b τ) = 0
    · have hb : ∀ τ, b τ = 0 := fun τ ↦ (sum_eq_zero_iff.mp h0) τ (mem_univ _)
      exact ⟨u, by simp [hb], fun τ ↦ by simp [hu τ]⟩
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq
        ((∏ τ, t τ ^ b τ) / ∏ τ, u τ ^ b τ) (Nat.pos_of_ne_zero h0)
      rw [← hc, map_pow, norm_pow] at ht
      have hc_le : ‖ιₚ c‖ ≤ 1 := le_of_not_gt fun h ↦ ht.not_gt (one_lt_pow₀ h h0)
      refine ⟨fun τ ↦ c * u τ, ?_, fun τ ↦ by simpa [hu τ] using hc_le⟩
      simp_rw [mul_pow]
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, hc, div_mul_cancel₀]
      exact prod_ne_zero_iff.mpr (fun τ _ ↦ pow_ne_zero _ (hu τ))

/-- For the native theta model at an exceptional prime and an arbitrary per-place kernel profile
`s₀ : D.Φ → ℂ`, one box-weighted norm comparison per lift suffices for `D.HasChainExitCountAt s₀ p`.
Uses `ERH.thetaModelNormU` (no `constantCoeff M.U = 1` assumption) and derives `3 ≤ p`,
`¬(p : ℤ) ∣ discr kBase`, and `‖ιₚ (P.vacuumScale / M.a)‖ = 1` automatically from
`hex.coprime_q₁`, `h_vac`, `M.torsion_readings`, and `h_prim`. -/
theorem HasChainExitCountAt.of_thetaModel {s₀ : D.Φ → ℂ} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hex : D.IsExceptional p) (M : ERH.ThetaModel P D.towerExp)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∃ γ : Unit → D.E, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (hU₀_le : ‖ιₚ (M.K.val (MvPowerSeries.constantCoeff M.U))‖ ≤ 1)
    (G : ERH.CMFieldPatternInputs D.E p
      (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P
        (hp.out.coprime_iff_not_dvd.mp hex.coprime_q₁) hex.ne_d)
      (ERH.three_le_of_not_dvd_q₁ P (hp.out.coprime_iff_not_dvd.mp hex.coprime_q₁))
      (MvPowerSeries.rename (Equiv.prodPUnit D.Φ).symm
        ((ERH.thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom))))
    (hX : ∀ τ : D.Φ, ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale
      (fun τ' : D.Φ ↦ (G.t τ' : PadicComplex p)) ∈ seriesToCp.range)
    (hscale : ∀ j < D.m, ‖ιₚ ((∏ τ : D.Φ, s₀ τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ) /
      ∏ τ : D.Φ, M.s_upper τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ)‖ ≤ 1) :
    D.HasChainExitCountAt s₀ p := by
  classical
  have hsc (j : ℕ) (hj : j < D.m) := (exists_scaleProfile_iff (p := p)
    (boxesAt D.columnCount (Fintype.card (D.X (j + 1)))) s₀ M.s_upper M.hs_upper_ne).2 (hscale j hj)
  choose sc hs hu using hsc
  refine ⟨fun j ↦ if hj : j < D.m then sc j hj else M.s_upper, fun j hj ↦ ?_⟩
  simp only [dite_eq_left hj]
  refine ⟨hs j hj, ?_⟩
  exact ERH.weightedSchurDivisibility_of_thetaModel_cmFieldInputs (n := D.X j) (n' := D.X (j + 1))
    P M h_vac h_prim (hp.out.coprime_iff_not_dvd.mp hex.coprime_q₁) hex.ne_d hU₀_le G hX (hu j hj)

/-- At the carrier's native period profile `D.periodProfile` with `D.sourceProfile = M.s_upper`,
the box-weighted scale comparison is discharged unconditionally via `D.norm_iota_phi_star_piMBar_le_one`,
giving `D.HasChainExitCountAt D.periodProfile p` with zero `hscale` hypothesis. -/
theorem HasChainExitCountAt.of_thetaModel_periodProfile {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hex : D.IsExceptional p) (M : ERH.ThetaModel P D.towerExp)
    (hsrc : D.sourceProfile = M.s_upper)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∃ γ : Unit → D.E, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (hU₀_le : ‖ιₚ (M.K.val (MvPowerSeries.constantCoeff M.U))‖ ≤ 1)
    (G : ERH.CMFieldPatternInputs D.E p
      (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P
        (hp.out.coprime_iff_not_dvd.mp hex.coprime_q₁) hex.ne_d)
      (ERH.three_le_of_not_dvd_q₁ P (hp.out.coprime_iff_not_dvd.mp hex.coprime_q₁))
      (MvPowerSeries.rename (Equiv.prodPUnit D.Φ).symm
        ((ERH.thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom))))
    (hX : ∀ τ : D.Φ, ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale
      (fun τ' : D.Φ ↦ (G.t τ' : PadicComplex p)) ∈ seriesToCp.range) :
    D.HasChainExitCountAt D.periodProfile p := by
  refine ⟨fun _ ↦ D.periodProfile, fun j _ ↦ ⟨rfl, ?_⟩⟩
  refine ERH.weightedSchurDivisibility_of_thetaModel_cmFieldInputs (n := D.X j) (n' := D.X (j + 1))
    P M h_vac h_prim (hp.out.coprime_iff_not_dvd.mp hex.coprime_q₁) hex.ne_d hU₀_le G hX ?_
  intro τ
  change ‖ιₚ (Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * D.sourceProfile τ / M.s_upper τ)‖ ≤ 1
  rw [hsrc, mul_div_cancel_right₀ _ (M.hs_upper_ne τ)]
  exact D.norm_iota_phi_star_piMBar_le_one τ

/-- The native weighted estimates needed at one prime by the current `D.liftKernel` chain. -/
abbrev HasChainExitCount (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  D.HasChainExitCountAt D.periodProfile p

/-- The global standard-data field specializes to the finitely many lift ranks at this prime. -/
theorem HasChainExitCount.of_standardData {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h_div : P.HasStandardDataDivisibility D.src) (hp_ns : ¬SplitsCompletely P.F p)
    (hp_not_dvd : ¬p ∣ P.q₁ D.towerExp) :
    D.HasChainExitCount p := by
  refine ⟨fun _ ↦ D.periodProfile, fun j _ ↦ ⟨rfl, ?_⟩⟩
  exact h_div.weightedSchurDivisibility (s := D.towerExp) (n := D.X j) (n' := D.X (j + 1))
    (u := fun τ ↦ Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F)))) hp_ns hp_not_dvd
    D.norm_iota_phi_star_piMBar_le_one

/-- The same native edge counts control every admissible mark, including the empty mark. -/
theorem HasChainExitCount.gaugeLe_hecke {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hc : D.HasChainExitCount p) (H : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {v : D.SourceForm}
    (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, (#Λ * D.transferExponent p + liftLoss Λ j))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) := by
  obtain ⟨sc, hsc⟩ := hc
  exact H.gaugeLe_weightedSourceExits hQ hΛ
    (fun j hj ↦ (hsc j hj).1)
    (fun _ _ τ _ he ↦ D.inducedPlace_partner_of_isConjugatePartner τ he)
    (fun j hj ↦ (hsc j hj).2) hv

open scoped Classical in
/-- Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)`
of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. Let
`p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked set of primes of `E = D.E`
above `p`. Let `Y` be the product over `l ∈ Λ` of `IsMarked.scaledHeckeOperator`, which is
`p ^ heckeScalingExponent l` times the Hecke operator of index `𝔯 = D.ceilLogLifts p` at `l`, and
let `v` be an integral source form. Apply to `Y ^ m v` the combination `Ψ` of the chains of
`m = D.m` theta lifts with data `D.translateDatum x`, and restrict to the space indexed by `D.Y m`.
Its gauge at the base point `1` is everywhere at most `p ^ c` (`GaugeLe`), where `c` is the sum over
`j < m` of `#Λ * D.transferExponent p + liftLoss Λ j`.

Wired directly through `ERH.characterContract_of_intrinsic` (`ERH.characterContract_of_isMarked`),
the proved theorem `ERH.CharacterContract.omega_neighbor_raises`, and
`ERH.CharacterContract.gaugeLe_scaledHeckeOperator_pow`. -/
theorem IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow (H : IsWeakChainDatum ϑ Ψ)
    (h_div : P.HasStandardDataDivisibility D.src)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {v : D.SourceForm}
    (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, (#Λ * D.transferExponent p + liftLoss Λ j))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) :=
  (HasChainExitCount.of_standardData h_div hΛ.isSmallNonsplit.2
    (hp.out.coprime_iff_not_dvd.1 hΛ.isExceptional.coprime_q₁)).gaugeLe_hecke H hQ hΛ hv

end New.Data
