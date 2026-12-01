import New.Colmez.AdelicWeilRep
import New.Colmez.DualGenerator

/-!
# Adelic Weil data exist: binary forms place by place, and orthogonal sums

The hypothesis of `AdelicWeilDatum.weilRep` — a family of local Weil data, unramified at all but
finitely many finite places — is satisfied by the forms of Yuan–Zhang §6.1:

* `WeilDatum.ofPair'`: the binary datum at `w` with its quadratic character written out,
  `χ = (-s₂/s₁, ·)_w` (`pairChar`; Team C's Hilbert symbol), from `weilGauss_mul_pair`.
* `AdelicWeilDatum.ofPairs`: for families `s₁ w, s₂ w ∈ K^×` of coefficients that are units at
  all but finitely many `w`, the binary forms `s₁ w · x² + s₂ w · z²` on `K_w²` (with the
  canonical generator `dualGen w` of the dual lattice, equal to `1` away from the different) and
  positive definite binary forms at the real places.  The coefficients may depend on the place:
  this covers an *incoherent* collection of local quadratic spaces, as for the totally definite
  incoherent quaternion algebra `𝔹 = E_𝔸 ⊕ E_𝔸 j`.
* `AdelicWeilDatum.sum`: orthogonal sums.

Finiteness inputs: `finite_valued_ne_one` (an element of `K^×` is a unit at almost all places),
`finite_different_le` (almost no place divides the different).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain

section Finiteness

variable (K : Type*) [Field K] [NumberField K]

/-- An element of `K^×` is a unit at all but finitely many finite places. -/
theorem finite_valued_ne_one (a : Kˣ) :
    {w : FinPlace K | Valued.v (algebraMap K (LocField w) (a : K)) ≠ 1}.Finite := by
  have h1 := FiniteAdeleRing.finite_valued_one_lt
    (algebraMap K (FiniteAdeleRing (𝓞 K) K) (a : K))
  have h2 := FiniteAdeleRing.finite_valued_one_lt
    (algebraMap K (FiniteAdeleRing (𝓞 K) K) ((a⁻¹ : Kˣ) : K))
  refine (h1.union h2).subset fun w hw ↦ ?_
  rcases lt_or_gt_of_ne hw with h | h
  · right
    change 1 < Valued.v (algebraMap K (LocField w) ((a⁻¹ : Kˣ) : K))
    rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀]
    refine (one_lt_inv₀ (lt_of_le_of_ne zero_le fun h0 ↦ ?_)).2 h
    have := (map_eq_zero _).1 h0.symm
    exact a.ne_zero ((map_eq_zero _).1 this)
  · left
    exact h

/-- Only finitely many finite places divide the different. -/
theorem finite_different_le :
    {w : FinPlace K | differentIdeal ℤ (𝓞 K) ≤ w.asIdeal}.Finite :=
  (Ideal.finite_factors (I := differentIdeal ℤ (𝓞 K)) differentIdeal_ne_bot).subset
    fun _ hw ↦ Ideal.dvd_iff_le.2 hw

/-- `2` is a unit at all but finitely many finite places. -/
theorem finite_valued_two_ne_one :
    {w : FinPlace K | Valued.v (2 : LocField w) ≠ 1}.Finite := by
  refine (finite_valued_ne_one K (Units.mk0 (2 : K) two_ne_zero)).subset fun w hw ↦ ?_
  change Valued.v (algebraMap K (LocField w) (2 : K)) ≠ 1
  rwa [map_ofNat]

variable {K}

open Classical in
/-- The canonical generator of the dual lattice of `O_w`: `1` away from the different. -/
def dualGen (w : FinPlace K) : (LocField w)ˣ :=
  if differentIdeal ℤ (𝓞 K) ≤ w.asIdeal then (exists_isDualGen K w).choose else 1

lemma dualGen_eq_one {w : FinPlace K} (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal) :
    dualGen w = 1 := by
  simp only [dualGen, hw, ↓reduceIte]

lemma isDualGen_dualGen (w : FinPlace K) : IsDualGen K w (dualGen w) := by
  by_cases hw : differentIdeal ℤ (𝓞 K) ≤ w.asIdeal
  · simp only [dualGen, hw, ↓reduceIte]
    exact (exists_isDualGen K w).choose_spec
  · rw [dualGen_eq_one hw]
    exact isDualGen_one K w hw

end Finiteness

variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]

/-- The quadratic character `t ↦ (-s₂/s₁, t)_w` of the binary form `s₁ x² + s₂ z²`. -/
def pairChar (w : FinPlace K) (s₁ s₂ : Kˣ) : (LocField w)ˣ →* ℤˣ :=
  MonoidHom.mk' (fun t ↦ hilbertSymbol w (-(s₂ * s₁⁻¹)) t)
    (hilbertSymbol_mul_right w (-(s₂ * s₁⁻¹)))

lemma pairChar_apply (w : FinPlace K) (s₁ s₂ : Kˣ) (t : (LocField w)ˣ) :
    pairChar w s₁ s₂ t = hilbertSymbol w (-(s₂ * s₁⁻¹)) t := rfl

/-- The binary Weil datum at `w` with the canonical generator of the dual lattice and the
explicit quadratic character `(-s₂/s₁, ·)_w` (`weilGauss_mul_pair`). -/
def WeilDatum.ofPair' (w : FinPlace K) (s₁ s₂ : Kˣ) : WeilDatum K w (Fin 2) where
  s := ![locUnit w s₁, locUnit w s₂]
  d := dualGen w
  hd := isDualGen_dualGen w
  χ := pairChar w s₁ s₂
  m := 1
  card := by simp
  scal t := by
    have h := weilGauss_mul_pair (isDualGen_dualGen w) s₁ s₂ t
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one]
    rw [h]
    rfl

lemma WeilDatum.ofPair'_d (w : FinPlace K) (s₁ s₂ : Kˣ) :
    (WeilDatum.ofPair' w s₁ s₂).d = dualGen w := rfl

/-- The binary datum is unramified away from `2`, the different and the coefficients. -/
lemma WeilDatum.isUnramified_ofPair' {w : FinPlace K} {s₁ s₂ : Kˣ}
    (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal) (h2 : Valued.v (2 : LocField w) = 1)
    (h₁ : Valued.v (algebraMap K (LocField w) (s₁ : K)) = 1)
    (h₂ : Valued.v (algebraMap K (LocField w) (s₂ : K)) = 1) :
    (WeilDatum.ofPair' w s₁ s₂).IsUnramified where
  different := hw
  two := h2
  coeff i := by
    fin_cases i
    · exact h₁
    · exact h₂
  dual := dualGen_eq_one hw

omit [Algebra K Ω] in
/-- The orthogonal sum of two unramified data is unramified. -/
lemma WeilDatum.IsUnramified.sum {w : FinPlace K} {n n' : Type} [Fintype n] [Fintype n']
    {D : WeilDatum K w n} {D' : WeilDatum K w n'} (h : D.IsUnramified) (h' : D'.IsUnramified)
    (hd : D'.d = D.d) : (D.sum D' hd).IsUnramified where
  different := h.different
  two := h.two
  coeff i := by
    rcases i with i | i
    · exact h.coeff i
    · exact h'.coeff i
  dual := h.dual

/-- The orthogonal sum of two positive definite real data. -/
def RealWeilDatum.sum {ι ι' : Type*} [Fintype ι] [Fintype ι'] (D : RealWeilDatum ι)
    (D' : RealWeilDatum ι') : RealWeilDatum (ι ⊕ ι') where
  s := Sum.elim D.s D'.s
  pos i := by
    rcases i with i | i
    · exact D.pos i
    · exact D'.pos i
  m := D.m + D'.m
  card := by rw [Fintype.card_sum, D.card, D'.card, mul_add]

namespace AdelicWeilDatum

/-- **An adelic Weil datum of binary forms**, with coefficients that may depend on the place and
are units at almost all places. -/
def ofPairs (s₁ s₂ : FinPlace K → Kˣ)
    (h₁ : {w : FinPlace K | Valued.v (algebraMap K (LocField w) (s₁ w : K)) ≠ 1}.Finite)
    (h₂ : {w : FinPlace K | Valued.v (algebraMap K (LocField w) (s₂ w : K)) ≠ 1}.Finite)
    (real : InfinitePlace K → RealWeilDatum (Fin 2)) : AdelicWeilDatum K (Fin 2) where
  fin w := WeilDatum.ofPair' w (s₁ w) (s₂ w)
  unram := by
    refine (((finite_different_le K).union (finite_valued_two_ne_one K)).union
      (h₁.union h₂)).subset fun w hw ↦ ?_
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
    exact hw (WeilDatum.isUnramified_ofPair' hcon.1.1 hcon.1.2 hcon.2.1 hcon.2.2)
  real := real

/-- The adelic Weil datum of one binary form `s₁ x² + s₂ z²` with coefficients in `K`. -/
def ofPair (s₁ s₂ : Kˣ) (real : InfinitePlace K → RealWeilDatum (Fin 2)) :
    AdelicWeilDatum K (Fin 2) :=
  ofPairs (fun _ ↦ s₁) (fun _ ↦ s₂) (finite_valued_ne_one K s₁) (finite_valued_ne_one K s₂) real

/-- The orthogonal sum of two adelic Weil data with the same generators of the dual lattices. -/
def sum {n n' : Type} [Fintype n] [Fintype n'] (𝒟 : AdelicWeilDatum K n)
    (𝒟' : AdelicWeilDatum K n') (hd : ∀ w, (𝒟'.fin w).d = (𝒟.fin w).d) :
    AdelicWeilDatum K (n ⊕ n') where
  fin w := (𝒟.fin w).sum (𝒟'.fin w) (hd w)
  unram := by
    refine (𝒟.unram.union 𝒟'.unram).subset fun w hw ↦ ?_
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
    exact hw (hcon.1.sum hcon.2 (hd w))
  real v := (𝒟.real v).sum (𝒟'.real v)

/-- **An adelic Weil datum in dimension four** from two families of binary forms: the shape of
`𝔹 = E_𝔸 ⊕ E_𝔸 j` (norm form of `E` and its multiple by `-j_w²` at each place). -/
def ofTwoPairs (s₁ s₂ s₃ s₄ : FinPlace K → Kˣ)
    (h₁ : {w : FinPlace K | Valued.v (algebraMap K (LocField w) (s₁ w : K)) ≠ 1}.Finite)
    (h₂ : {w : FinPlace K | Valued.v (algebraMap K (LocField w) (s₂ w : K)) ≠ 1}.Finite)
    (h₃ : {w : FinPlace K | Valued.v (algebraMap K (LocField w) (s₃ w : K)) ≠ 1}.Finite)
    (h₄ : {w : FinPlace K | Valued.v (algebraMap K (LocField w) (s₄ w : K)) ≠ 1}.Finite)
    (real real' : InfinitePlace K → RealWeilDatum (Fin 2)) : AdelicWeilDatum K (Fin 2 ⊕ Fin 2) :=
  (ofPairs s₁ s₂ h₁ h₂ real).sum (ofPairs s₃ s₄ h₃ h₄ real') fun _ ↦ rfl

end AdelicWeilDatum

end ERH.Colmez
