import New.Colmez.ThetaClassSum
import New.Colmez.LocalUnramSignChar
import New.Colmez.AdelicWeilDatumRational

/-!
# Lemma 6.1 of Yuan–Zhang for pseudo-theta series

Yuan–Zhang, *On the averaged Colmez conjecture*, §6.2, Lemma 6.1 (the key lemma), for actual
pseudo-theta series (`PseudoThetaDatum`, `PseudoThetaSeries.lean`).

* `PseudoThetaDatum.Admissible`: the conditions on a pseudo-theta datum (rational positive
  definite diagonal forms with discriminants; unramified outside `S`; at the places of `S` the
  coefficient agrees near `g = 1`, on the rational points of `V₁ - V₀`, with a Schwartz extension
  that is smooth and of bounded support in `u`; `μ` of finite index acting trivially);
* `Admissible.continuous_outerTheta`, `Admissible.outerTheta_ratGL_mul` (and the same for
  `innerTheta`): the theta series of an admissible datum are continuous and left
  `GL₂(K)`-invariant;
* `Admissible.exists_nhds_series_eq`: the approximation (6.2.1),
  `A(g) = ε₁(g) conj(ρ∞δ)(g)^{k₁} θ_{A,1}(g) - ε₀(g) conj(ρ∞δ)(g)^{k₀} θ_{A,0}(g)`
  for `g` with `g_w` near `1` at the places of `S`;
* **`keyLemma_pseudoTheta`**: Lemma 6.1.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter Complex Function Topology

open scoped ComplexConjugate

/-- `GL₂(O_w)` is a neighbourhood of `1` in `GL₂(K_w)`. -/
theorem integralGL_local_mem_nhds {K : Type} [Field K] [NumberField K] (w : FinPlace K) :
    {κ : GL (Fin 2) (LocField w) | (∀ i j, κ.1 i j ∈ LocInt w) ∧
      Valued.v ((GeneralLinearGroup.det κ : (LocField w)ˣ) : LocField w) = 1} ∈
      𝓝 (1 : GL (Fin 2) (LocField w)) := by
  have hopen : IsOpen ((LocInt w : Set (LocField w))) := Valued.isOpen_integer _
  have hone : ∀ i j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) (LocField w)) i j ∈ LocInt w := by
    intro i j
    by_cases hij : i = j
    · rw [hij, Matrix.one_apply_eq]
      exact one_mem _
    · rw [Matrix.one_apply_ne hij]
      exact zero_mem _
  have h2 : ∀ i j, {κ : GL (Fin 2) (LocField w) | κ.1 i j ∈ LocInt w} ∈
      𝓝 (1 : GL (Fin 2) (LocField w)) := fun i j ↦
    (hopen.preimage (Continuous.matrix_elem Units.continuous_val i j)).mem_nhds (hone i j)
  have h3 : ∀ i j, {κ : GL (Fin 2) (LocField w) | κ⁻¹.1 i j ∈ LocInt w} ∈
      𝓝 (1 : GL (Fin 2) (LocField w)) := fun i j ↦
    (hopen.preimage (Continuous.matrix_elem
      (Units.continuous_val.comp continuous_inv) i j)).mem_nhds (by
        change (1 : GL (Fin 2) (LocField w))⁻¹.1 i j ∈ LocInt w
        rw [inv_one]
        exact hone i j)
  have h4 := (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ h2 i j)
  have h5 := (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ h3 i j)
  filter_upwards [h4, h5] with κ e1 e2
  have hdet : ∀ κ' : GL (Fin 2) (LocField w), (∀ i j, κ'.1 i j ∈ LocInt w) →
      Valued.v ((GeneralLinearGroup.det κ' : (LocField w)ˣ) : LocField w) ≤ 1 := by
    intro κ' h
    have hmem : ((GeneralLinearGroup.det κ' : (LocField w)ˣ) : LocField w) ∈ LocInt w := by
      rw [GeneralLinearGroup.val_det_apply, det_fin_two]
      exact sub_mem (mul_mem (h 0 0) (h 1 1)) (mul_mem (h 0 1) (h 1 0))
    exact hmem
  refine ⟨e1, le_antisymm (hdet κ e1) ?_⟩
  have hmul : ((GeneralLinearGroup.det κ : (LocField w)ˣ) : LocField w) *
      ((GeneralLinearGroup.det κ⁻¹ : (LocField w)ˣ) : LocField w) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have h6 := congrArg (Valued.v : LocField w → _) hmul
  rw [map_mul, map_one] at h6
  calc (1 : _) = _ := h6.symm
    _ ≤ _ := mul_le_of_le_one_right' (hdet κ⁻¹ e2)

namespace PseudoThetaDatum

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] [Algebra K Ω]
  (A : PseudoThetaDatum K)

omit [Algebra K Ω] in
lemma loc₁_inl_of_mem {w : FinPlace K} (hw : w ∈ A.S) : A.loc₁ (.inl w) = A.ext w := by
  classical
  change (if w ∈ A.S then A.ext w else stdSim K w (A.a ⊕ A.b)) = _
  rw [ite_eq_left hw]

omit [Algebra K Ω] in
lemma loc₁_inl_of_notMem {w : FinPlace K} (hw : w ∉ A.S) :
    A.loc₁ (.inl w) = stdSim K w (A.a ⊕ A.b) := by
  classical
  change (if w ∈ A.S then A.ext w else stdSim K w (A.a ⊕ A.b)) = _
  rw [ite_eq_right hw]

omit [Algebra K Ω] in
lemma loc₀_inl_of_mem {w : FinPlace K} (hw : w ∈ A.S) : A.loc₀ (.inl w) = A.ext₀ w := by
  classical
  change (if w ∈ A.S then A.ext₀ w else stdSim K w A.a) = _
  rw [ite_eq_left hw]

omit [Algebra K Ω] in
lemma loc₀_inl_of_notMem {w : FinPlace K} (hw : w ∉ A.S) :
    A.loc₀ (.inl w) = stdSim K w A.a := by
  classical
  change (if w ∈ A.S then A.ext₀ w else stdSim K w A.a) = _
  rw [ite_eq_right hw]

/-- **The conditions on a pseudo-theta datum** under which Lemma 6.1 applies. -/
structure Admissible : Prop where
  /-- `μ` has finite index in the units -/
  finiteIndex : A.μ.FiniteIndex
  /-- the forms on the blocks `a`, `b` are rational diagonal forms -/
  rat_a : ∃ s : A.a → Kˣ, A.𝒟a.IsRational s
  rat_b : ∃ s : A.b → Kˣ, A.𝒟b.IsRational s
  /-- the forms on `V₁` and `V₀` have discriminants -/
  disc₁ : ∃ (m : ℕ) (δ : Kˣ), A.𝒟₁.HasDisc m δ
  disc₀ : A.truncated = true → ∃ (m : ℕ) (δ : Kˣ), A.𝒟a.HasDisc m δ
  /-- everything is unramified outside `S` -/
  unram_a : ∀ w, w ∉ A.S → (A.𝒟a.fin w).IsUnramified
  unram_b : ∀ w, w ∉ A.S → (A.𝒟b.fin w).IsUnramified
  unram_c : ∀ w, w ∉ A.S → (A.𝒟c.fin w).IsUnramified
  /-- the extensions are smooth: fixed by a neighbourhood of `1` -/
  smooth : ∀ w ∈ A.S, ∃ U : Set (GL (Fin 2) (LocField w)), U ∈ 𝓝 1 ∧
    ∀ κ ∈ U, (A.𝒟₁.fin w).simRepGL κ (A.ext w) = A.ext w
  smooth₀ : A.truncated = true → ∀ w ∈ A.S, ∃ U : Set (GL (Fin 2) (LocField w)), U ∈ 𝓝 1 ∧
    ∀ κ ∈ U, (A.𝒟a.fin w).simRepGL κ (A.ext₀ w) = A.ext₀ w
  /-- the extensions have bounded support in `u` -/
  usupp : ∀ w ∈ A.S, ∃ T : Set (WithZero (Multiplicative ℤ)), T.Finite ∧
    ∀ u' : (LocField w)ˣ, simSlice (A.ext w) u' ≠ 0 → Valued.v (u' : LocField w) ∈ T
  usupp₀ : A.truncated = true → ∀ w ∈ A.S, ∃ T : Set (WithZero (Multiplicative ℤ)), T.Finite ∧
    ∀ u' : (LocField w)ˣ, simSlice (A.ext₀ w) u' ≠ 0 → Valued.v (u' : LocField w) ∈ T
  /-- the central elements `α · 1`, `α ∈ μ`, fix the Schwartz functions -/
  center : ∀ e ∈ A.μ, A.𝒟₁.weilRep
    (ratGL K (gl2Z (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e))) A.Φ₁ = A.Φ₁
  center₀ : A.truncated = true → ∀ e ∈ A.μ, A.𝒟a.weilRep
    (ratGL K (gl2Z (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e))) A.Φ₀ = A.Φ₀
  /-- near `g = 1` the coefficient is the extension, at the rational points of `V₁ - V₀` -/
  coef_eq : ∀ w ∈ A.S, ∃ U : Set (GL (Fin 2) (LocField w)), U ∈ 𝓝 1 ∧
    ∀ κ ∈ U, ∀ (x : A.Pts) (u : Kˣ),
      A.coef w κ ((fun i ↦ algebraMap K (LocField w) (x.1 i)), locUnit w u) =
        (A.ext w : (A.a ⊕ A.b → LocField w) × (LocField w)ˣ → ℂ)
          ((fun i ↦ algebraMap K (LocField w) (x.1 i)), locUnit w u)
  /-- the extension on `V₀` is the restriction of the extension on `V₁` -/
  ext_restrict : A.truncated = true → ∀ w ∈ A.S, ∀ (x : A.a → K) (u : Kˣ),
    (A.ext w : (A.a ⊕ A.b → LocField w) × (LocField w)ˣ → ℂ)
        (Sum.elim (fun i ↦ algebraMap K (LocField w) (x i)) 0, locUnit w u) =
      (A.ext₀ w : (A.a → LocField w) × (LocField w)ˣ → ℂ)
        ((fun i ↦ algebraMap K (LocField w) (x i)), locUnit w u)

variable {A}

namespace Admissible

variable (hA : A.Admissible)

include hA

lemma unram₁ (w : FinPlace K) (hw : w ∉ A.S) : (A.𝒟₁.fin w).IsUnramified :=
  (hA.unram_a w hw).sum (hA.unram_b w hw) (A.hdb w)

lemma rat₁ : ∃ s : A.a ⊕ A.b → Kˣ, A.𝒟₁.IsRational s := by
  obtain ⟨sa, ha⟩ := hA.rat_a
  obtain ⟨sb, hb⟩ := hA.rat_b
  exact ⟨Sum.elim sa sb, ha.sum hb A.hdb⟩

/-- **The outer theta series of an admissible datum is continuous on `GL₂(𝔸_K)`.** -/
theorem continuous_outerTheta : Continuous A.outerTheta := by
  have := hA.finiteIndex
  obtain ⟨s, hs⟩ := hA.rat₁
  exact A.𝒟₁.continuous_classTheta_ptVec A.μ hs A.S A.eventually_loc₁
    (fun w hw ↦ A.loc₁_inl_of_notMem hw) hA.unram₁
    (fun w hw ↦ by rw [A.loc₁_inl_of_mem hw]; exact hA.smooth w hw) (fun v ↦ rfl)
    (fun w hw ↦ by rw [A.loc₁_inl_of_mem hw]; exact hA.usupp w hw)

/-- **The inner theta series of an admissible datum is continuous on `GL₂(𝔸_K)`.** -/
theorem continuous_innerTheta : Continuous A.innerTheta := by
  have := hA.finiteIndex
  by_cases ht : A.truncated = true
  · obtain ⟨s, hs⟩ := hA.rat_a
    have h : A.innerTheta = A.𝒟a.classTheta A.μ A.Φ₀ := by
      funext g
      unfold innerTheta
      rw [ite_eq_left ht]
      rfl
    rw [h]
    exact A.𝒟a.continuous_classTheta_ptVec A.μ hs A.S A.eventually_loc₀
      (fun w hw ↦ A.loc₀_inl_of_notMem hw) hA.unram_a
      (fun w hw ↦ by rw [A.loc₀_inl_of_mem hw]; exact hA.smooth₀ ht w hw) (fun v ↦ rfl)
      (fun w hw ↦ by rw [A.loc₀_inl_of_mem hw]; exact hA.usupp₀ ht w hw)
  · have h : A.innerTheta = fun _ ↦ 0 := by
      funext g
      unfold innerTheta
      rw [ite_eq_right ht]
    rw [h]
    exact continuous_const

/-- **The outer theta series of an admissible datum is left `GL₂(K)`-invariant.** -/
theorem outerTheta_ratGL_mul (γ : GL (Fin 2) K) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    A.outerTheta (ratGL K γ * g) = A.outerTheta g := by
  obtain ⟨s, hs⟩ := hA.rat₁
  obtain ⟨m, δ, hd⟩ := hA.disc₁
  exact A.𝒟₁.classTheta_ratGL_mul A.μ hs hd A.Φ₁ hA.center γ g

/-- **The inner theta series of an admissible datum is left `GL₂(K)`-invariant.** -/
theorem innerTheta_ratGL_mul (γ : GL (Fin 2) K) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    A.innerTheta (ratGL K γ * g) = A.innerTheta g := by
  by_cases ht : A.truncated = true
  · obtain ⟨s, hs⟩ := hA.rat_a
    obtain ⟨m, δ, hd⟩ := hA.disc₀ ht
    unfold innerTheta
    rw [ite_eq_left ht, ite_eq_left ht]
    exact A.𝒟a.classTheta_ratGL_mul A.μ hs hd A.Φ₀ (hA.center₀ ht) γ g
  · unfold innerTheta
    rw [ite_eq_right ht, ite_eq_right ht]

/-- **The approximation (6.2.1) of an admissible pseudo-theta series**: there are neighbourhoods
`U w` of `1` in `GL₂(K_w)`, `w ∈ S`, contained in `GL₂(O_w)`, such that for `g` with `g_w ∈ U w`
at the places of `S`

`A(g) = ε_c(g) conj(ρ∞δ(g))^{k₁} θ_{A,1}(g) - ε_c(g) ε_b(g) conj(ρ∞δ(g))^{k₀} θ_{A,0}(g)`,

with `ε_c`, `ε_b` the products of the local signs of `V/V₁` and `V₁/V₀` outside `S`. -/
theorem exists_nhds_series_eq :
    ∃ U : ∀ w : FinPlace K, Set (GL (Fin 2) (LocField w)),
      (∀ w ∈ A.S, U w ∈ 𝓝 1) ∧
      (∀ w ∈ A.S, ∀ κ ∈ U w, (∀ i j, κ.1 i j ∈ LocInt w) ∧
        Valued.v ((GeneralLinearGroup.det κ : (LocField w)ˣ) : LocField w) = 1) ∧
      ∀ g : GL (Fin 2) (AdeleRing (𝓞 K) K), (∀ w ∈ A.S, evalFiniteGL K w g ∈ U w) →
        A.series g =
          A.𝒟c.signProd A.S g * conj (adelicRhoDelta K g) ^ A.codim₁ * A.outerTheta g -
            A.𝒟c.signProd A.S g * A.𝒟b.signProd A.S g *
              conj (adelicRhoDelta K g) ^ A.codim₀ * A.innerTheta g := by
  classical
  have := hA.finiteIndex
  obtain ⟨s, hs⟩ := hA.rat₁
  choose! U₁ hU₁ hU₁' using hA.coef_eq
  choose! U₂ hU₂ hU₂' using hA.smooth
  have h3 : ∀ w ∈ A.S, ∃ U : Set (GL (Fin 2) (LocField w)), U ∈ 𝓝 1 ∧
      (A.truncated = true → ∀ κ ∈ U, (A.𝒟a.fin w).simRepGL κ (A.ext₀ w) = A.ext₀ w) := by
    intro w hw
    by_cases ht : A.truncated = true
    · obtain ⟨U, h1, h2⟩ := hA.smooth₀ ht w hw
      exact ⟨U, h1, fun _ ↦ h2⟩
    · exact ⟨Set.univ, univ_mem, fun h ↦ absurd h ht⟩
  choose! U₃ hU₃ hU₃' using h3
  refine ⟨fun w ↦ U₁ w ∩ U₂ w ∩ U₃ w ∩ {κ : GL (Fin 2) (LocField w) |
      (∀ i j, κ.1 i j ∈ LocInt w) ∧
        Valued.v ((GeneralLinearGroup.det κ : (LocField w)ˣ) : LocField w) = 1},
    fun w hw ↦ inter_mem (inter_mem (inter_mem (hU₁ w hw) (hU₂ w hw)) (hU₃ w hw))
      (integralGL_local_mem_nhds w), fun w hw κ hκ ↦ hκ.2, fun g hg ↦ ?_⟩
  have e := A.series_eq hs hA.unram_c (fun _ ↦ hA.unram_b) g
    (fun u x w hw ↦ by
      rw [hU₂' w hw _ (hg w hw).1.1.2]
      exact hU₁' w hw _ (hg w hw).1.1.1 x u)
    (fun ht u x w hw ↦ by
      rw [hU₂' w hw _ (hg w hw).1.1.2, hU₃' w hw ht _ (hg w hw).1.2]
      exact hA.ext_restrict ht w hw x u)
    (A.𝒟₁.summable_classTheta_ptVec A.μ A.S A.eventually_loc₁
      (fun w hw ↦ A.loc₁_inl_of_notMem hw)
      (fun w hw ↦ by rw [A.loc₁_inl_of_mem hw]; exact hA.usupp w hw) g)
    (fun ht ↦ A.𝒟a.summable_classTheta_ptVec A.μ A.S A.eventually_loc₀
      (fun w hw ↦ A.loc₀_inl_of_notMem hw)
      (fun w hw ↦ by rw [A.loc₀_inl_of_mem hw]; exact hA.usupp₀ ht w hw) g)
  have hδ : ∀ w ∈ A.S, nonarchDelta (evalFiniteGL K w g).1 = 1 := fun w hw ↦
    WeilDatum.nonarchDelta_of_integral _ (hg w hw).2.1 (hg w hw).2.2
  have hmc : ∀ w, (A.𝒟c.fin w).m = A.codim₁ := fun w ↦ by
    have h := (A.𝒟c.fin w).card
    unfold codim₁
    omega
  have hmc' : ∀ v, (A.𝒟c.real v).m = A.codim₁ := fun v ↦ by
    have h := (A.𝒟c.real v).card
    unfold codim₁
    omega
  have hmb : ∀ w, (A.𝒟b.fin w).m = Fintype.card A.b / 2 := fun w ↦ by
    have h := (A.𝒟b.fin w).card
    omega
  have hmb' : ∀ v, (A.𝒟b.real v).m = Fintype.card A.b / 2 := fun v ↦ by
    have h := (A.𝒟b.real v).card
    omega
  have hk : A.codim₀ = A.codim₁ + Fintype.card A.b / 2 := by
    obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
    have h1 := (A.𝒟b.real v).card
    have h2 := (A.𝒟c.real v).card
    unfold codim₀ codim₁
    omega
  have ec := A.𝒟c.finprod_restrictFactor A.S hA.unram_c g A.codim₁ hmc hmc' hδ
  have eb := A.𝒟b.finprod_restrictFactor A.S hA.unram_b g _ hmb hmb' hδ
  rw [e, ec, eb, hk, pow_add]
  ring

end Admissible

end PseudoThetaDatum

section KeyLemma

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] [Algebra K Ω]

omit [NumberField.IsTotallyReal K] [Algebra K Ω] in
lemma intUnit_cast_eq (z : ℤˣ) : (((z : ℤ)) : ℂ) = 1 ∨ (((z : ℤ)) : ℂ) = -1 := by
  rcases Int.units_eq_one_or z with h | h <;> rw [h] <;> simp

lemma finprod_eq_one_or_neg_one {α : Type*} (f : α → ℂ) (hf : ∀ a, f a = 1 ∨ f a = -1) :
    ∏ᶠ a, f a = 1 ∨ ∏ᶠ a, f a = -1 :=
  finprod_induction (p := fun x : ℂ ↦ x = 1 ∨ x = -1) (Or.inl rfl)
    (by rintro x y (rfl | rfl) (rfl | rfl) <;> simp) hf

omit [NumberField.IsTotallyReal K] [Algebra K Ω] in
open scoped Classical in
/-- Almost all local signs are `1`. -/
lemma finite_mulSupport_sign {n : Type} [Fintype n] (𝒟 : AdelicWeilDatum K n)
    (S : Finset (FinPlace K)) (hur : ∀ w, w ∉ S → (𝒟.fin w).IsUnramified)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    (mulSupport fun w : FinPlace K ↦
      if w ∈ S then (1 : ℂ) else (𝒟.fin w).unramSign (evalFiniteGL K w g)).Finite := by
  refine (finite_not_integralGL K g).subset fun w hw ↦ ?_
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_not] at hcon
  refine hw ?_
  by_cases hwS : w ∈ S
  · exact ite_eq_left hwS
  · change (if w ∈ S then (1 : ℂ) else _) = 1
    rw [ite_eq_right hwS, (hur w hwS).unramSign_of_integral _ hcon.1 hcon.2]

open scoped Classical in
/-- **Lemma 6.1 of Yuan–Zhang (the key lemma) for pseudo-theta series.** Let `A ℓ` be a finite
family of admissible pseudo-theta series whose sum is a continuous function `f` on `GL₂(𝔸_K)`,
left invariant under `GL₂(K)`, and suppose the quadratic characters of `V/V₁` and `V/V₀` depend
only on the codimensions (`η k`, trivial for `k = 0`). Then

1. `f = ∑_{codim V₁ = 0} θ_{A,1} - ∑_{codim V₀ = 0} θ_{A,0}`;
2. for every `k ≠ 0`, `∑_{codim V₁ = 2k} θ_{A,1} - ∑_{codim V₀ = 2k} θ_{A,0} = 0`

(`codim₁`, `codim₀` are half the codimensions). -/
theorem keyLemma_pseudoTheta {ι : Type} [Fintype ι] (A : ι → PseudoThetaDatum K)
    (hA : ∀ ℓ, (A ℓ).Admissible)
    (η : ℕ → ∀ w : FinPlace K, (LocField w)ˣ →* ℤˣ) (hη : ∀ w, η 0 w = 1)
    (hsign₁ : ∀ ℓ w, ((A ℓ).𝒟c.fin w).χ = η (A ℓ).codim₁ w)
    (hsign₀ : ∀ ℓ, (A ℓ).truncated = true → ∀ w,
      ((A ℓ).𝒟b.fin w).χ * ((A ℓ).𝒟c.fin w).χ = η (A ℓ).codim₀ w)
    (f : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ) (hf_cont : Continuous f)
    (hf_aut : ∀ γ ∈ rationalGL K (Fin 2), ∀ g, f (γ * g) = f g)
    (hsum : ∀ g, f g = ∑ ℓ, (A ℓ).series g) :
    (∀ g, f g = ∑ ℓ with (A ℓ).codim₁ = 0, (A ℓ).outerTheta g -
        ∑ ℓ with (A ℓ).codim₀ = 0, (A ℓ).innerTheta g) ∧
      ∀ k : ℕ, k ≠ 0 → ∀ g,
        ∑ ℓ with (A ℓ).codim₁ = k, (A ℓ).outerTheta g -
          ∑ ℓ with (A ℓ).codim₀ = k, (A ℓ).innerTheta g = 0 := by
  -- the bound for the codimensions
  set n : ℕ := Finset.univ.sup fun ℓ ↦ max (A ℓ).codim₁ (A ℓ).codim₀ with hn
  have hn₁ : ∀ ℓ, (A ℓ).codim₁ < n + 1 := fun ℓ ↦ Nat.lt_succ_of_le
    ((le_max_left _ _).trans (Finset.le_sup (f := fun ℓ ↦ max (A ℓ).codim₁ (A ℓ).codim₀)
      (Finset.mem_univ ℓ)))
  have hn₀ : ∀ ℓ, (A ℓ).codim₀ < n + 1 := fun ℓ ↦ Nat.lt_succ_of_le
    ((le_max_right _ _).trans (Finset.le_sup (f := fun ℓ ↦ max (A ℓ).codim₁ (A ℓ).codim₀)
      (Finset.mem_univ ℓ)))
  set k₁ : ι → Fin (n + 1) := fun ℓ ↦ ⟨(A ℓ).codim₁, hn₁ ℓ⟩ with hk₁
  set k₀ : ι → Fin (n + 1) := fun ℓ ↦ ⟨(A ℓ).codim₀, hn₀ ℓ⟩ with hk₀
  -- the places and the neighbourhoods
  set S₀ : Finset (FinPlace K) := Finset.univ.biUnion fun ℓ ↦ (A ℓ).S with hS₀
  have hSsub : ∀ ℓ, ∀ w ∈ (A ℓ).S, w ∈ S₀ := fun ℓ w hw ↦
    Finset.mem_biUnion.2 ⟨ℓ, Finset.mem_univ ℓ, hw⟩
  choose Uf hUf1 hUf2 hUf3 using fun ℓ ↦ (hA ℓ).exists_nhds_series_eq
  set U : ∀ w : FinPlace K, Set (GL (Fin 2) (LocField w)) := fun w ↦
    (⋂ ℓ, if w ∈ (A ℓ).S then Uf ℓ w else Set.univ) ∩
      {κ : GL (Fin 2) (LocField w) | (∀ i j, κ.1 i j ∈ LocInt w) ∧
        Valued.v ((GeneralLinearGroup.det κ : (LocField w)ˣ) : LocField w) = 1} with hU
  have hUnhds : ∀ w ∈ S₀, U w ∈ 𝓝 1 := fun w _ ↦
    inter_mem (Filter.iInter_mem.2 fun ℓ ↦ by
      by_cases hw : w ∈ (A ℓ).S
      · rw [ite_eq_left hw]
        exact hUf1 ℓ w hw
      · rw [ite_eq_right hw]
        exact univ_mem) (integralGL_local_mem_nhds w)
  have hUmem : ∀ ℓ, ∀ w ∈ (A ℓ).S, ∀ κ ∈ U w, κ ∈ Uf ℓ w := by
    intro ℓ w hw κ hκ
    have h := Set.mem_iInter.1 hκ.1 ℓ
    rwa [ite_eq_left hw] at h
  -- the signs
  set used : ℕ → Prop := fun k ↦ (∃ ℓ, (A ℓ).codim₁ = k) ∨
    ∃ ℓ, (A ℓ).truncated = true ∧ (A ℓ).codim₀ = k with hused
  set sg : ℕ → GL (Fin 2) (AdeleRing (𝓞 K) K) → FinPlace K → ℂ := fun k g w ↦
    if w ∈ S₀ then 1 else
      ((((η k w) (WeilDatum.iwasawaT (evalFiniteGL K w g)) : ℤˣ) : ℤ) : ℂ) with hsg
  set c : Fin (n + 1) → GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ := fun k g ↦
    if used k then ∏ᶠ w, sg k g w else 1 with hc
  have hsg_pm : ∀ k g w, sg k g w = 1 ∨ sg k g w = -1 := by
    intro k g w
    by_cases hw : w ∈ S₀
    · left
      exact ite_eq_left hw
    · rw [hsg]
      simp only [hw, ↓reduceIte]
      exact intUnit_cast_eq _
  have hc_pm : ∀ k g, c k g = 1 ∨ c k g = -1 := by
    intro k g
    by_cases hk : used k
    · rw [hc]
      simp only [hk, ↓reduceIte]
      exact finprod_eq_one_or_neg_one _ (hsg_pm k g)
    · left
      exact ite_eq_right hk
  -- the local sign of the block `c` outside `S₀`
  have hsg_c : ∀ ℓ g w, w ∉ S₀ → sg (A ℓ).codim₁ g w =
      ((A ℓ).𝒟c.fin w).unramSign (evalFiniteGL K w g) := by
    intro ℓ g w hw
    have hwS : w ∉ (A ℓ).S := fun h ↦ hw (hSsub ℓ w h)
    rw [((hA ℓ).unram_c w hwS).unramSign_eq_chiC, hsg]
    simp only [hw, ↓reduceIte]
    unfold WeilDatum.chiC
    rw [hsign₁ ℓ w]
  have hsg_bc : ∀ ℓ, (A ℓ).truncated = true → ∀ g w, w ∉ S₀ → sg (A ℓ).codim₀ g w =
      ((A ℓ).𝒟c.fin w).unramSign (evalFiniteGL K w g) *
        ((A ℓ).𝒟b.fin w).unramSign (evalFiniteGL K w g) := by
    intro ℓ ht g w hw
    have hwS : w ∉ (A ℓ).S := fun h ↦ hw (hSsub ℓ w h)
    rw [((hA ℓ).unram_c w hwS).unramSign_eq_chiC, ((hA ℓ).unram_b w hwS).unramSign_eq_chiC, hsg]
    simp only [hw, ↓reduceIte]
    unfold WeilDatum.chiC
    rw [← hsign₀ ℓ ht w, MonoidHom.mul_apply, Units.val_mul]
    push_cast
    ring
  -- right invariance of the signs under `GL₂(O_w)`
  have hsg_inv : ∀ k : ℕ, used k → ∀ (g κ : GL (Fin 2) (AdeleRing (𝓞 K) K)),
      (∀ v : FinPlace K, IsIntegralGL (evalFiniteGL K v κ)) → ∀ w, sg k (g * κ) w = sg k g w := by
    intro k hk g κ hκ w
    by_cases hw : w ∈ S₀
    · rw [hsg]
      simp only [hw, ↓reduceIte]
    · have hκ1 : ∀ i j, (evalFiniteGL K w κ).1 i j ∈ LocInt w := fun i j ↦
        (mem_LocInt_iff_norm_le_one K).2 ((hκ w).1 i j)
      have hκ2 : Valued.v ((GeneralLinearGroup.det (evalFiniteGL K w κ) : (LocField w)ˣ) :
          LocField w) = 1 := by
        rw [GeneralLinearGroup.val_det_apply]
        exact valued_eq_one_of_norm_eq_one (hκ w).2
      rcases hk with ⟨ℓ, rfl⟩ | ⟨ℓ, ht, rfl⟩
      · have hwS : w ∉ (A ℓ).S := fun h ↦ hw (hSsub ℓ w h)
        rw [hsg_c ℓ _ w hw, hsg_c ℓ _ w hw, map_mul,
          ((hA ℓ).unram_c w hwS).unramSign_mul_integral _ _ hκ1 hκ2]
      · have hwS : w ∉ (A ℓ).S := fun h ↦ hw (hSsub ℓ w h)
        rw [hsg_bc ℓ ht _ w hw, hsg_bc ℓ ht _ w hw, map_mul,
          ((hA ℓ).unram_c w hwS).unramSign_mul_integral _ _ hκ1 hκ2,
          ((hA ℓ).unram_b w hwS).unramSign_mul_integral _ _ hκ1 hκ2]
  -- the approximation for each term
  have happrox : ∀ ℓ (g : GL (Fin 2) (AdeleRing (𝓞 K) K)),
      (∀ v ∈ S₀, evalFiniteGL K v g ∈ U v) →
      (A ℓ).series g = conj (adelicRhoDelta K g) ^ (k₁ ℓ : ℕ) * (c (k₁ ℓ) g * (A ℓ).outerTheta g) -
        conj (adelicRhoDelta K g) ^ (k₀ ℓ : ℕ) * (c (k₀ ℓ) g * (A ℓ).innerTheta g) := by
    intro ℓ g hg
    have e := hUf3 ℓ g fun w hw ↦ hUmem ℓ w hw _ (hg w (hSsub ℓ w hw))
    have hint : ∀ w ∈ S₀, (∀ i j, (evalFiniteGL K w g).1 i j ∈ LocInt w) ∧
        Valued.v ((GeneralLinearGroup.det (evalFiniteGL K w g) : (LocField w)ˣ) :
          LocField w) = 1 := fun w hw ↦ (hg w hw).2
    -- the pointwise comparison of the signs
    have hptc : ∀ w, (if w ∈ (A ℓ).S then (1 : ℂ) else
        ((A ℓ).𝒟c.fin w).unramSign (evalFiniteGL K w g)) = sg (A ℓ).codim₁ g w := by
      intro w
      by_cases hwS : w ∈ (A ℓ).S
      · rw [ite_eq_left hwS]
        exact (ite_eq_left (hSsub ℓ w hwS)).symm
      · rw [ite_eq_right hwS]
        by_cases hw : w ∈ S₀
        · rw [((hA ℓ).unram_c w hwS).unramSign_of_integral _ (hint w hw).1 (hint w hw).2]
          exact (ite_eq_left hw).symm
        · exact (hsg_c ℓ g w hw).symm
    have hptb : ∀ w, w ∈ S₀ → (if w ∈ (A ℓ).S then (1 : ℂ) else
        ((A ℓ).𝒟b.fin w).unramSign (evalFiniteGL K w g)) = 1 := by
      intro w hw
      by_cases hwS : w ∈ (A ℓ).S
      · exact ite_eq_left hwS
      · rw [ite_eq_right hwS,
          ((hA ℓ).unram_b w hwS).unramSign_of_integral _ (hint w hw).1 (hint w hw).2]
    have h1 : (A ℓ).𝒟c.signProd (A ℓ).S g = c (k₁ ℓ) g := by
      have hk : used (A ℓ).codim₁ := Or.inl ⟨ℓ, rfl⟩
      rw [hc]
      simp only [hk₁, hk, ↓reduceIte]
      exact finprod_congr hptc
    have h0 : (A ℓ).truncated = true →
        (A ℓ).𝒟c.signProd (A ℓ).S g * (A ℓ).𝒟b.signProd (A ℓ).S g = c (k₀ ℓ) g := by
      intro ht
      have hk : used (A ℓ).codim₀ := Or.inr ⟨ℓ, ht, rfl⟩
      rw [hc]
      simp only [hk₀, hk, ↓reduceIte]
      unfold AdelicWeilDatum.signProd
      rw [← finprod_mul_distrib
        (finite_mulSupport_sign _ _ (hA ℓ).unram_c g) (finite_mulSupport_sign _ _ (hA ℓ).unram_b g)]
      refine finprod_congr fun w ↦ ?_
      by_cases hw : w ∈ S₀
      · rw [hptc w, hptb w hw, mul_one]
        rw [hsg]
        simp only [hw, ↓reduceIte]
      · have hwS : w ∉ (A ℓ).S := fun h ↦ hw (hSsub ℓ w h)
        rw [ite_eq_right hwS, ite_eq_right hwS]
        exact (hsg_bc ℓ ht g w hw).symm
    by_cases ht : (A ℓ).truncated = true
    · rw [e, h0 ht, h1]
      ring
    · have hin : (A ℓ).innerTheta g = 0 := by
        unfold PseudoThetaDatum.innerTheta
        rw [ite_eq_right ht]
      rw [e, h1, hin]
      ring
  -- the key lemma
  obtain ⟨r1, r2⟩ := keyLemma_of_approximation_conj K S₀ U hUnhds k₁ k₀
    (fun ℓ ↦ (A ℓ).series) (fun ℓ ↦ (A ℓ).outerTheta) (fun ℓ ↦ (A ℓ).innerTheta) f c hf_cont
    hf_aut (fun ℓ ↦ (hA ℓ).continuous_outerTheta)
    (fun ℓ γ hγ g ↦ by
      obtain ⟨γ₀, rfl⟩ := hγ
      exact (hA ℓ).outerTheta_ratGL_mul γ₀ g)
    (fun ℓ ↦ (hA ℓ).continuous_innerTheta)
    (fun ℓ γ hγ g ↦ by
      obtain ⟨γ₀, rfl⟩ := hγ
      exact (hA ℓ).innerTheta_ratGL_mul γ₀ g)
    (fun g ↦ by
      by_cases hk : used ((0 : Fin (n + 1)) : ℕ)
      · rw [hc]
        simp only [hk, ↓reduceIte]
        refine finprod_eq_one_of_forall_eq_one fun w ↦ ?_
        rw [hsg]
        by_cases hw : w ∈ S₀
        · simp only [hw, ↓reduceIte]
        · simp only [hw, ↓reduceIte, Fin.val_zero, hη w, MonoidHom.one_apply, Units.val_one,
            Int.cast_one]
      · exact ite_eq_right hk)
    (fun k g ↦ by
      rcases hc_pm k g with h | h <;> rw [h] <;> simp)
    (fun k g ↦ by
      rcases hc_pm k g with h | h <;> rw [h] <;> simp)
    (fun k g κ hκ ↦ by
      by_cases hk : used (k : ℕ)
      · rw [hc]
        simp only [hk, ↓reduceIte]
        exact finprod_congr (hsg_inv k hk g κ hκ)
      · rw [hc]
        simp only [hk, ↓reduceIte])
    hsum happrox
  have hf1 : ∀ ℓ, k₁ ℓ = 0 ↔ (A ℓ).codim₁ = 0 := fun ℓ ↦ by
    rw [hk₁, Fin.ext_iff]
    rfl
  have hf0 : ∀ ℓ, k₀ ℓ = 0 ↔ (A ℓ).codim₀ = 0 := fun ℓ ↦ by
    rw [hk₀, Fin.ext_iff]
    rfl
  refine ⟨fun g ↦ ?_, fun k hk g ↦ ?_⟩
  · have h := r1 g
    simp only [hf1, hf0] at h
    exact h
  · by_cases hkn : k < n + 1
    · have h := r2 ⟨k, hkn⟩ (fun h0 ↦ hk (congrArg Fin.val h0)) g
      have hg1 : ∀ ℓ, k₁ ℓ = ⟨k, hkn⟩ ↔ (A ℓ).codim₁ = k := fun ℓ ↦ by
        rw [hk₁, Fin.ext_iff]
      have hg0 : ∀ ℓ, k₀ ℓ = ⟨k, hkn⟩ ↔ (A ℓ).codim₀ = k := fun ℓ ↦ by
        rw [hk₀, Fin.ext_iff]
      simp only [hg1, hg0] at h
      exact h
    · have e1 : (Finset.univ.filter fun ℓ ↦ (A ℓ).codim₁ = k) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun ℓ _ h ↦ hkn (h ▸ hn₁ ℓ)
      have e0 : (Finset.univ.filter fun ℓ ↦ (A ℓ).codim₀ = k) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun ℓ _ h ↦ hkn (h ▸ hn₀ ℓ)
      rw [e1, e0, Finset.sum_empty, Finset.sum_empty, sub_zero]

end KeyLemma

end ERH.Colmez
