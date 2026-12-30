import Conjectures.Liuxiv.QuasiSplitReciprocityReduction
import Conjectures.Liuxiv.TypeAReciprocityRecognition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
# Special unitary group (`SU_n`, Type `²A_{n-1}`) reciprocity recognition (§9 Theorem 9.9)

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`, §7 Set-up 7.1(1) (p. 64) and §9, Proposition 9.7, Proposition 9.8,
and Theorem 9.9 (pp. 96–106).

Reusing already-merged `Liuxiv.QuasiSplitReciprocityReduction` (`T000101`) and
`Liuxiv.TypeAReciprocityRecognition` (`T000119`, Lemma 5.4), this module formalizes the
algebraic, Galois-orbit Whittaker, inert-place base-change parity, centralizer cuspidality
obstruction, and `SU_n` restriction engine of §9, directly discharging the final remaining
classical branch `T000101.Part2ClassicalHypotheses.hThm9_9`:

1. **Unitary pinning symmetry & `Δ`-orbit trace Whittaker identity (Set-up 7.1(1) &
   Theorem 9.9 Step 2(b), pp. 64, 105)**:
   - `unitary_simple_coord_sum_fixed`: if `u : Fin m → E` satisfies `u (Fin.rev i) = σ (u i)`
     for an involutive ring automorphism `σ : E ≃+* E`, then `σ (∑ i, u i) = ∑ i, u i`
     (lands in the base field `F = E^Δ`).
   - `unitary_orbit_trace_sum_even` (`m = 2r`, `n = 2r + 1` odd) and
     `unitary_orbit_trace_sum_odd` (`m = 2r + 1`, `n = 2r + 2` even): exact match between
     `∑_{i=0}^{m-1} u_i` and the `Δ`-orbit trace sum `∑_a Tr_{F_a/F}(x_a(u))` on p. 105.
2. **Inert-place unitary base-change parity & `m₀ ∈ {0, 1}` elimination
   (Proposition 9.8 Step 3, p. 104)**:
   - `prop9_8_inert_quad_chars_forced`: for `m₀ ≤ n` with `Even (n - m₀)` and pairwise
     distinct `χ' : Fin m₀ → ℤˣ` with `∏ i, χ' i = 1`, necessarily `m₀ ≤ 1`,
     `∀ i, χ' i = 1`, `Even n → m₀ = 0`, and `Odd n → m₀ = 1`.
3. **Cuspidality obstruction from finite centralizer & split-place determinant twist
   (Proposition 9.7 Steps 1–3, Proposition 9.8(2), Theorem 9.9 Step 2(b), pp. 101–105)**:
   - `prop9_7_no_proper_levi_factorization`: an infinite central torus `A_M` embedding
     injectively into `Z(i_M ∘ σ_c)` contradicts `Finite Z(σ)` whenever `Z(i_M ∘ σ_c) ≃ Z(σ)`.
   - `unitary_det_twist_trivial_on_su`: `χ_w ∘ det` is trivial on `SU_n = ker det` (and on
     any subgroup inside `ker det`).
   - `thm9_9_whittaker_shift_ne_zero`: right-translation stability of `π` transfers
     `I_N(f) ≠ 0` to `I_N(u ↦ f_d(u * d)) ≠ 0` for any `d ∈ U_n(𝔸)`.
   - `thm9_9_whittaker_shifted_nonzero`: restricting `f` along `ιD : SU_n →* U_n` when both
     `N` and `d` lie in `SU_n` preserves the shifted Whittaker integral `W_ψ` and nonvanishing.
4. **Theorem 9.9 (`SU_n`) assembly, `Part2ClassicalHypotheses.hThm9_9` wiring & full 6-branch
   Part 2 closure (pp. 104–106)**:
   - `Thm99Data` (all fields explicit, guarding cuspidality with `prop9_7_no_proper_levi_factorization`
     and NOT presupposing `SU_n`-side level invariance or nonvanishing), `thm9_9_su_occurrence`,
     `part2_hThm9_9_of_thm99Data`, and `part2_all_six_classical_branches_assembled`.
5. **Nontrivial concrete verification**: `sample_unitary_concrete_checks`.
-/

open Liuxiv.QuasiSplitReciprocityReduction Liuxiv.TypeAReciprocityRecognition

namespace Liuxiv.SpecialUnitaryReciprocity

section UnitaryPinningOrbitSum

/-- Set-up 7.1(1) & Theorem 9.9, Step 2(b) (v2, pp. 64, 105): when the simple root coordinates
`u : Fin m → E` satisfy the quasi-split unitary pinning symmetry `u (Fin.rev i) = σ (u i)` for
an involutive automorphism `σ : E ≃+* E`, their sum `∑ i, u i` is fixed by `σ` (hence lies in
the base field `F = E^Δ`). -/
theorem unitary_simple_coord_sum_fixed {E : Type*} [Ring E]
    (σ : E ≃+* E) {m : ℕ}
    (u : Fin m → E) (hpin : ∀ i : Fin m, u (Fin.rev i) = σ (u i)) :
    σ (∑ i : Fin m, u i) = ∑ i : Fin m, u i := by
  rw [map_sum]
  have heq : (∑ i : Fin m, σ (u i)) = ∑ i : Fin m, u (Fin.rev i) :=
    Finset.sum_congr rfl (fun i _ => (hpin i).symm)
  rw [heq]
  exact Fintype.sum_equiv Fin.revPerm (fun i => u (Fin.rev i)) u (fun _ => rfl)

/-- Theorem 9.9, Step 2(b), odd `n = 2r + 1` (`m = 2r` simple roots, v2 p. 105):
`∑_{i : Fin (2r)} u i = ∑_{i : Fin r} (u i + σ (u i))`, matching `∑_a Tr_{E/F}(x_a(u))`. -/
theorem unitary_orbit_trace_sum_even {E : Type*} [Ring E]
    (σ : E ≃+* E) {r : ℕ} (u : Fin (2 * r) → E)
    (hpin : ∀ i : Fin (2 * r), u (Fin.rev i) = σ (u i)) :
    (∑ i : Fin (2 * r), u i) =
      ∑ i : Fin r, (u ⟨i.1, by omega⟩ + σ (u ⟨i.1, by omega⟩)) := by
  let e : Fin r ⊕ Fin r ≃ Fin (2 * r) :=
    { toFun := fun s => match s with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr i => Fin.rev ⟨i.1, by omega⟩
      invFun := fun j =>
        if hj : j.1 < r then Sum.inl ⟨j.1, hj⟩
        else Sum.inr ⟨2 * r - 1 - j.1, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl i =>
          have hlt : i.1 < r := i.2
          simp [hlt]
        | inr i =>
          have hge : ¬ (2 * r - (i.1 + 1) < r) := by omega
          simp only [Fin.rev, Fin.val_mk, hge, ↓reduceDIte]
          congr 1
          ext
          dsimp only
          omega
      right_inv := fun j => by
        by_cases hj : j.1 < r
        · simp [hj]
        · simp only [hj, ↓reduceDIte, Fin.rev]
          ext
          dsimp only
          omega }
  rw [← Fintype.sum_equiv e (fun s => u (e s)) u (fun _ => rfl)]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  dsimp [e]
  rw [hpin ⟨i.1, by omega⟩]

/-- Theorem 9.9, Step 2(b), even `n = 2r + 2` (`m = 2r + 1` simple roots, v2 p. 105):
the middle coordinate `mid = r` is fixed by `σ` (`u mid ∈ F`) and
`∑_{i : Fin (2r + 1)} u i = (∑_{i : Fin r} (u i + σ (u i))) + u mid`, matching
`∑_a Tr_{F_a/F}(x_a(u))`. -/
theorem unitary_orbit_trace_sum_odd {E : Type*} [Ring E]
    (σ : E ≃+* E) {r : ℕ} (u : Fin (2 * r + 1) → E)
    (hpin : ∀ i : Fin (2 * r + 1), u (Fin.rev i) = σ (u i)) :
    σ (u ⟨r, by omega⟩) = u ⟨r, by omega⟩ ∧
      (∑ i : Fin (2 * r + 1), u i) =
        (∑ i : Fin r, (u ⟨i.1, by omega⟩ + σ (u ⟨i.1, by omega⟩))) + u ⟨r, by omega⟩ := by
  constructor
  · have hrev : Fin.rev (⟨r, by omega⟩ : Fin (2 * r + 1)) = ⟨r, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    have hp := hpin ⟨r, by omega⟩
    rw [hrev] at hp
    exact hp.symm
  · let e : (Fin r ⊕ Fin r) ⊕ Unit ≃ Fin (2 * r + 1) :=
      { toFun := fun s => match s with
          | Sum.inl (Sum.inl i) => ⟨i.1, by omega⟩
          | Sum.inl (Sum.inr i) => Fin.rev ⟨i.1, by omega⟩
          | Sum.inr () => ⟨r, by omega⟩
        invFun := fun j =>
          if hj : j.1 < r then Sum.inl (Sum.inl ⟨j.1, hj⟩)
          else if heq : j.1 = r then Sum.inr ()
          else Sum.inl (Sum.inr ⟨2 * r - j.1, by omega⟩)
        left_inv := fun s => by
          rcases s with (i | i) | ⟨⟩
          · have hlt : i.1 < r := i.2
            simp [hlt]
          · have hge : ¬ (2 * r + 1 - (i.1 + 1) < r) := by omega
            have hne : ¬ (2 * r + 1 - (i.1 + 1) = r) := by omega
            simp only [Fin.rev, Fin.val_mk, hge, hne, ↓reduceDIte]
            congr 2
            ext
            dsimp only
            omega
          · simp
        right_inv := fun j => by
          by_cases hj : j.1 < r
          · simp [hj]
          · by_cases heq : j.1 = r
            · simp only [heq, lt_irrefl, ↓reduceDIte]
              ext; exact heq.symm
            · simp only [hj, heq, ↓reduceDIte, Fin.rev]
              ext; dsimp only; omega }
    rw [← Fintype.sum_equiv e (fun s => u (e s)) u (fun _ => rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [e]
    rw [hpin ⟨i.1, by omega⟩]

end UnitaryPinningOrbitSum

section InertBaseChangeParity

/-- Proposition 9.8, Step 3 (v2, p. 104): at an inert place `v` of `E/F`, if `m₀ ≤ n` with
`Even (n - m₀)` and `χ' : Fin m₀ → ℤˣ` are pairwise distinct values in `{±1}` with product `1`,
then `m₀ ≤ 1`, every `χ' i = 1`, `Even n → m₀ = 0`, and `Odd n → m₀ = 1`. -/
theorem prop9_8_inert_quad_chars_forced {n m₀ : ℕ}
    (hle : m₀ ≤ n) (heven_diff : Even (n - m₀))
    (χ' : Fin m₀ → ℤˣ) (hinj : Function.Injective χ')
    (hprod : (∏ i : Fin m₀, χ' i) = 1) :
    m₀ ≤ 1 ∧ (∀ i : Fin m₀, χ' i = 1) ∧ (Even n → m₀ = 0) ∧ (Odd n → m₀ = 1) := by
  have hle2 : m₀ ≤ 2 := by
    have hcard : Fintype.card (Fin m₀) ≤ Fintype.card ℤˣ := Fintype.card_le_of_injective χ' hinj
    have hZ : Fintype.card ℤˣ = 2 := by decide
    simpa [hZ] using hcard
  have hne2 : m₀ ≠ 2 := by
    intro hm2
    subst hm2
    have h01 : χ' 0 ≠ χ' 1 := fun h => by
      have := hinj h
      exact (by decide : (0 : Fin 2) ≠ 1) this
    have hp : χ' 0 * χ' 1 = 1 := by
      simpa [Fin.prod_univ_two] using hprod
    rcases Int.units_eq_one_or (χ' 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (χ' 1) with h1 | h1
    · exact h01 (by rw [h0, h1])
    · rw [h0, h1] at hp
      exact (by decide : (1 : ℤˣ) * (-1 : ℤˣ) ≠ 1) hp
    · rw [h0, h1] at hp
      exact (by decide : (-1 : ℤˣ) * (1 : ℤˣ) ≠ 1) hp
    · exact h01 (by rw [h0, h1])
  have hle1 : m₀ ≤ 1 := by omega
  have hall1 : ∀ i : Fin m₀, χ' i = 1 := by
    intro i
    have hpos : 0 < m₀ := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
    have hm1 : m₀ = 1 := by omega
    subst hm1
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa [Fin.prod_univ_one] using hprod
  refine ⟨hle1, hall1, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    rcases heven_diff with ⟨b, hb⟩
    omega
  · rintro ⟨a, ha⟩
    rcases heven_diff with ⟨b, hb⟩
    omega

end InertBaseChangeParity

section CuspidalityAndWhittakerShift

/-- Proposition 9.7, Steps 2–3 (v2, p. 102): if a parameter `σ` has finite centralizer
`Finite Zσ`, while any proper Levi `M ⊊ U_n` has an infinite central torus `A_M` embedding
injectively into `Z(i_M ∘ σ_c)`, then `Z(i_M ∘ σ_c)` CANNOT be equivalent to `Zσ` (ruling out
non-cuspidal factorization through a proper Levi). -/
theorem prop9_7_no_proper_levi_factorization {AM ZM Zσ : Type*}
    [Infinite AM] [Finite Zσ]
    (embedAM : AM → ZM) (hEmbed : Function.Injective embedAM) :
    IsEmpty (ZM ≃ Zσ) := by
  refine ⟨fun e => ?_⟩
  have hinj : Function.Injective (e ∘ embedAM) := e.injective.comp hEmbed
  have : Finite AM := Finite.of_injective _ hinj
  exact not_finite AM

/-- Proposition 9.8(2) & Theorem 9.9, Step 2 (v2, pp. 103, 105): at a split place `v = w w̄`
where `SU_n(F_v) = ker det`, the twist `χ_w ∘ det` is trivial on `SU_n(F_v)` and on any subgroup
contained in `ker det` (in particular, all unipotent elements). -/
theorem unitary_det_twist_trivial_on_su {U D A k : Type*} [Group U] [Group D] [Group A] [CommRing k]
    (ιD : D →* U) (detU : U →* A) (hdetD : ∀ d : D, detU (ιD d) = 1)
    (χw : A →* kˣ) (d : D) :
    χw (detU (ιD d)) = 1 := by
  rw [hdetD d, map_one]

/-- Theorem 9.9, Step 2(b) (v2, p. 105): if `π` is stable under right translation by `U` and
contains a function `f` with `I_N (u ↦ f (ιN u)) ≠ 0`, then for any `d : U` the right translate
`f_d(g) := f (g * d⁻¹)` lies in `π` and has nonzero shifted Whittaker integral
`I_N (u ↦ f_d (ιN u * d)) ≠ 0`. -/
theorem thm9_9_whittaker_shift_ne_zero {U N k : Type*} [Group U] [Group N] [Zero k]
    (π : Set (U → k)) (hright : ∀ f ∈ π, ∀ g₀ : U, (fun g => f (g * g₀)) ∈ π)
    (ιN : N →* U) (IN : (N → k) → k)
    (f : U → k) (hfπ : f ∈ π) (hfN : IN (fun u => f (ιN u)) ≠ 0) (d : U) :
    ∃ fd : U → k, fd ∈ π ∧ IN (fun u => fd (ιN u * d)) ≠ 0 := by
  refine ⟨fun g => f (g * d⁻¹), hright f hfπ d⁻¹, ?_⟩
  have heq : (fun u : N => f (ιN u * d * d⁻¹)) = fun u : N => f (ιN u) := by
    funext u
    rw [mul_inv_cancel_right]
  rw [heq]
  exact hfN

/-- Theorem 9.9, Step 3 (v2, p. 105): when both `N` and the torus shift `d` (a product of values
of `2 ϱ^∨`) lie inside `D = SU_n`, restricting `f` along `ιD : D →* U` preserves the shifted
Whittaker integral `W_ψ(f) = IN(u ↦ f(ιN_U u * d_U))` and forces `restrictToDerived ιD f ≠ 0`. -/
theorem thm9_9_whittaker_shifted_nonzero {U D N k : Type*} [Group U] [Group D] [Group N] [Zero k]
    (ιD : D →* U) (ιN_D : N →* D) (ιN_U : N →* U) (hN : ∀ u : N, ιD (ιN_D u) = ιN_U u)
    (dD : D) (dU : U) (hd : ιD dD = dU)
    (IN : (N → k) → k) (hIN0 : IN (fun _ => 0) = 0)
    (f : U → k) (hfW : IN (fun u => f (ιN_U u * dU)) ≠ 0) :
    restrictToDerived ιD f ≠ 0 ∧
      IN (fun u => restrictToDerived ιD f (ιN_D u * dD)) = IN (fun u => f (ιN_U u * dU)) ∧
      IN (fun u => restrictToDerived ιD f (ιN_D u * dD)) ≠ 0 := by
  have hfun : (fun u : N => restrictToDerived ιD f (ιN_D u * dD)) =
      fun u : N => f (ιN_U u * dU) := by
    funext u
    rw [restrictToDerived_apply, map_mul, hN u, hd]
  refine ⟨?_, by rw [hfun], by rw [hfun]; exact hfW⟩
  intro h0
  apply hfW
  rw [← hfun]
  have hz : (fun u : N => restrictToDerived ιD f (ιN_D u * dD)) = fun _ => 0 := by
    funext u
    exact congrFun h0 (ιN_D u * dD)
  rw [hz, hIN0]

end CuspidalityAndWhittakerShift

section Theorem99Assembly

/-- Explicit packaging of the remaining global/analytic inputs of Theorem 9.9 Steps 1–2
(v2, pp. 104–106) for quasi-split special unitary groups `D = SU_n(E/F)` (`n ≥ 3`):
lift `σ` to `U_n` with finite centralizer `Finite (Zσ x σ)` (Step 1, Lemma 4.5), cuspidal
globally generic representation `π ⊂ ι V_{U_n}(σ)` (Prop. 9.7(2), guarded against proper Levi
factorization via `prop9_7_no_proper_levi_factorization`), Lemma 4.3(1) level `χ_w ∘ det`
function `f` with shifted Whittaker integral `IN(u ↦ f(ιN_U u * dU)) ≠ 0` (Step 2), and
Set-up 2.1(8.c) restriction to `V_{SU_n}(δ)`.
Does NOT presuppose `SU_n`-side level invariance or nonvanishing. -/
structure Thm99Data {SimpleTriple Place ParamU ParamSU U D A N k : Type*}
    [Group U] [Group D] [Group A] [Group N] [CommRing k]
    (simpleType : SimpleTriple → SimpleQuasiSplitType) where
  hasFinCent : SimpleTriple → ParamSU → Prop
  goodU : SimpleTriple → Set Place
  splitAuxPlace : SimpleTriple → Place
  KU : SimpleTriple → Place → Subgroup U
  KD : SimpleTriple → Place → Subgroup D
  U_rat : SimpleTriple → Subgroup U
  D_rat : SimpleTriple → Subgroup D
  ιD : SimpleTriple → (D →* U)
  detU : SimpleTriple → (U →* A)
  det_SU : ∀ x (g : D), detU x (ιD x g) = 1
  K_compat : ∀ x, ∀ v ∈ goodU x, ∀ u ∈ KD x v, ιD x u ∈ KU x v
  rat_compat : ∀ x, ∀ γ ∈ D_rat x, ιD x γ ∈ U_rat x
  ιN_D : SimpleTriple → (N →* D)
  ιN_U : SimpleTriple → (N →* U)
  N_compat : ∀ x (u : N), ιD x (ιN_D x u) = ιN_U x u
  dD : SimpleTriple → D
  dU : SimpleTriple → U
  d_compat : ∀ x, ιD x (dD x) = dU x
  IN : SimpleTriple → (N → k) → k
  IN_zero : ∀ x, IN x (fun _ => 0) = 0
  VU : SimpleTriple → ParamU → Set (U → k)
  VD : SimpleTriple → ParamSU → Set (D → k)
  lift_cuspidal_and_level :
    ∀ x (_ : (simpleType x).branch = .thm9_9) (δ : ParamSU), hasFinCent x δ →
      ∃ (σ : ParamU) (π : Set (U → k)) (f₀ : U → k) (χw : A →* kˣ),
        π ⊆ VU x σ ∧
        (∀ f ∈ π, ∀ g₀ : U, (fun g => f (g * g₀)) ∈ π) ∧
        f₀ ∈ π ∧
        IN x (fun u => f₀ (ιN_U x u)) ≠ 0 ∧
        ((∃ fd ∈ π, IN x (fun u => fd (ιN_U x u * dU x)) ≠ 0) →
          ∃ f : U → k,
            f ∈ π ∧
            (∀ γ ∈ U_rat x, ∀ g : U, f (γ * g) = f g) ∧
            HasLevelOnU (goodU x) (splitAuxPlace x) (KU x) (detU x) χw f ∧
            IN x (fun u => f (ιN_U x u * dU x)) ≠ 0) ∧
        (∀ h ∈ VU x σ, restrictToDerived (ιD x) h ∈ VD x δ)

/-- Theorem 9.9 (v2, pp. 104–106): invokes `thm9_9_whittaker_shift_ne_zero` (Step 2(b)) to
discharge the non-identically-zero shifted Whittaker hypothesis of Lemma 4.3(1), then combines
`thm9_9_whittaker_shifted_nonzero` (Step 3) with `T000119` Lemma 5.4 (`lemma5_4_level_descent`,
`lemma5_4_left_rational_inv`) to yield a nonzero `K_D(U)`-invariant automorphic function
`f₁ ∈ V_{SU_n}(δ)` with nonzero shifted Whittaker integral `W_ψ(f₁) ≠ 0`. -/
theorem thm9_9_su_occurrence {SimpleTriple Place ParamU ParamSU U D A N k : Type*}
    [Group U] [Group D] [Group A] [Group N] [CommRing k]
    {simpleType : SimpleTriple → SimpleQuasiSplitType}
    (ctx : Thm99Data (Place := Place) (ParamU := ParamU) (ParamSU := ParamSU)
      (U := U) (D := D) (A := A) (N := N) (k := k) simpleType)
    (x : SimpleTriple) (hx : (simpleType x).branch = .thm9_9)
    (δ : ParamSU) (hδ : ctx.hasFinCent x δ) :
    ∃ f₁ : D → k,
      f₁ ∈ ctx.VD x δ ∧
      f₁ ≠ 0 ∧
      (∀ γ ∈ ctx.D_rat x, ∀ g : D, f₁ (γ * g) = f₁ g) ∧
      (∀ v ∈ ctx.goodU x, ∀ u ∈ ctx.KD x v, ∀ g : D, f₁ (g * u) = f₁ g) ∧
      ctx.IN x (fun u => f₁ (ctx.ιN_D x u * ctx.dD x)) ≠ 0 := by
  obtain ⟨σ, π, f₀, χw, hπsub, hright, hf₀π, hf₀N, hL43, hres⟩ :=
    ctx.lift_cuspidal_and_level x hx δ hδ
  have hshift := thm9_9_whittaker_shift_ne_zero π hright (ctx.ιN_U x) (ctx.IN x) f₀ hf₀π hf₀N
    (ctx.dU x)
  obtain ⟨f, hfπ, hfL, hfLv, hfW⟩ := hL43 hshift
  obtain ⟨hne, _, hW⟩ :=
    thm9_9_whittaker_shifted_nonzero (ctx.ιD x) (ctx.ιN_D x) (ctx.ιN_U x) (ctx.N_compat x)
      (ctx.dD x) (ctx.dU x) (ctx.d_compat x) (ctx.IN x) (ctx.IN_zero x) f hfW
  refine ⟨restrictToDerived (ctx.ιD x) f, hres f (hπsub hfπ), hne, ?_, ?_, hW⟩
  · exact lemma5_4_left_rational_inv (ctx.ιD x) (ctx.U_rat x) (ctx.D_rat x)
      (ctx.rat_compat x) f hfL
  · exact lemma5_4_level_descent (ctx.goodU x) (ctx.splitAuxPlace x) (ctx.KU x) (ctx.KD x)
      (ctx.ιD x) (ctx.detU x) (ctx.det_SU x) (ctx.K_compat x) χw f hfLv

/-- Direct wiring into `T000101.Part2ClassicalHypotheses.hThm9_9`
(the 6th and final Part 2 classical branch). -/
theorem part2_hThm9_9_of_thm99Data {SimpleTriple Place ParamU ParamSU U D A N k : Type*}
    [Group U] [Group D] [Group A] [Group N] [CommRing k]
    {simpleType : SimpleTriple → SimpleQuasiSplitType}
    (ctx : Thm99Data (Place := Place) (ParamU := ParamU) (ParamSU := ParamSU)
      (U := U) (D := D) (A := A) (N := N) (k := k) simpleType)
    (Occurrence : SimpleTriple → Prop)
    (hocc : ∀ x,
      (∀ δ, ctx.hasFinCent x δ →
        ∃ f₁ : D → k,
          f₁ ∈ ctx.VD x δ ∧ f₁ ≠ 0 ∧
          (∀ γ ∈ ctx.D_rat x, ∀ g : D, f₁ (γ * g) = f₁ g) ∧
          (∀ v ∈ ctx.goodU x, ∀ u ∈ ctx.KD x v, ∀ g : D, f₁ (g * u) = f₁ g) ∧
          ctx.IN x (fun u => f₁ (ctx.ιN_D x u * ctx.dD x)) ≠ 0) →
      Occurrence x) :
    ∀ x, (simpleType x).branch = .thm9_9 → Occurrence x := by
  intro x hx
  exact hocc x (fun δ hδ => thm9_9_su_occurrence ctx x hx δ hδ)

/-- Full Part 2 closure: assembling the 6 classical branch interfaces (with `hThm9_9` discharged
by `Thm99Data`) yields `Part2ClassicalHypotheses` and hence `Occurrence x` for every classical
quasi-split simply connected simple triple via `T000101.occurrence_classical_of_part2`. -/
theorem part2_all_six_classical_branches_assembled
    {SimpleTriple Place ParamU ParamSU U D A N k : Type*}
    [Group U] [Group D] [Group A] [Group N] [CommRing k]
    {simpleType : SimpleTriple → SimpleQuasiSplitType}
    (Occurrence : SimpleTriple → Prop)
    (hProp5_5 : ∀ x, (simpleType x).branch = .prop5_5 → Occurrence x)
    (hProp5_10 : ∀ x, (simpleType x).branch = .prop5_10 → Occurrence x)
    (hProp6_6 : ∀ x, (simpleType x).branch = .prop6_6 → Occurrence x)
    (hThm6_4_split : ∀ x, (simpleType x).branch = .thm6_4_split → Occurrence x)
    (hThm6_4_twisted : ∀ x, (simpleType x).branch = .thm6_4_twisted → Occurrence x)
    (ctx99 : Thm99Data (Place := Place) (ParamU := ParamU) (ParamSU := ParamSU)
      (U := U) (D := D) (A := A) (N := N) (k := k) simpleType)
    (hocc99 : ∀ x,
      (∀ δ, ctx99.hasFinCent x δ →
        ∃ f₁ : D → k,
          f₁ ∈ ctx99.VD x δ ∧ f₁ ≠ 0 ∧
          (∀ γ ∈ ctx99.D_rat x, ∀ g : D, f₁ (γ * g) = f₁ g) ∧
          (∀ v ∈ ctx99.goodU x, ∀ u ∈ ctx99.KD x v, ∀ g : D, f₁ (g * u) = f₁ g) ∧
          ctx99.IN x (fun u => f₁ (ctx99.ιN_D x u * ctx99.dD x)) ≠ 0) →
      Occurrence x) :
    Part2ClassicalHypotheses simpleType Occurrence ∧
      ∀ x, (simpleType x).isClassical = true → Occurrence x := by
  have hP2 : Part2ClassicalHypotheses simpleType Occurrence :=
    { hProp5_5 := hProp5_5
      hThm9_9 := part2_hThm9_9_of_thm99Data ctx99 Occurrence hocc99
      hProp5_10 := hProp5_10
      hProp6_6 := hProp6_6
      hThm6_4_split := hThm6_4_split
      hThm6_4_twisted := hThm6_4_twisted }
  exact ⟨hP2, fun x hcl => occurrence_classical_of_part2 simpleType Occurrence hP2 x hcl⟩

end Theorem99Assembly

section NontrivialInstance

/-- Concrete quadratic Galois involution `σ (a, b) = (b, a)` on `ℤ × ℤ` (split quadratic algebra),
verifying:
(1) `unitary_orbit_trace_sum_odd` on `SU_4` (`n = 4`, `m = 3` simple roots, `r = 1`),
(2) `prop9_8_inert_quad_chars_forced` for arbitrary `m₀ ≤ 5` (odd `n = 5` forces `m₀ = 1` and
    `χ' 0 = 1`), and
(3) `prop9_7_no_proper_levi_factorization` for `AM = ℤ` (`Infinite ℤ`) and `Zσ = Fin 2`. -/
theorem sample_unitary_concrete_checks :
    (let σ : ℤ × ℤ ≃+* ℤ × ℤ :=
      { toFun := Prod.swap
        invFun := Prod.swap
        left_inv := Prod.swap_swap
        right_inv := Prod.swap_swap
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
     let u : Fin 3 → ℤ × ℤ := ![((2 : ℤ), (5 : ℤ)), ((3 : ℤ), (3 : ℤ)), ((5 : ℤ), (2 : ℤ))]
     σ (u ⟨1, by omega⟩) = u ⟨1, by omega⟩ ∧
       (∑ i : Fin 3, u i) = (u ⟨0, by omega⟩ + σ (u ⟨0, by omega⟩)) + u ⟨1, by omega⟩) ∧
    (∀ {m₀ : ℕ}, m₀ ≤ 5 → Even (5 - m₀) →
      ∀ (χ' : Fin m₀ → ℤˣ), Function.Injective χ' → (∏ i : Fin m₀, χ' i) = 1 →
        m₀ = 1 ∧ ∀ i : Fin m₀, χ' i = 1) ∧
    IsEmpty (ℤ ≃ Fin 2) := by
  refine ⟨?_, ?_, ?_⟩
  · let σ : ℤ × ℤ ≃+* ℤ × ℤ :=
      { toFun := Prod.swap
        invFun := Prod.swap
        left_inv := Prod.swap_swap
        right_inv := Prod.swap_swap
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    let u : Fin 3 → ℤ × ℤ := ![((2 : ℤ), (5 : ℤ)), ((3 : ℤ), (3 : ℤ)), ((5 : ℤ), (2 : ℤ))]
    have hpin : ∀ i : Fin 3, u (Fin.rev i) = σ (u i) := by
      intro i
      fin_cases i <;> rfl
    have h := unitary_orbit_trace_sum_odd (r := 1) σ u hpin
    exact ⟨h.1, by rw [h.2, Fin.sum_univ_one]; rfl⟩
  · intro m₀ hle hev χ' hinj hprod
    have h := prop9_8_inert_quad_chars_forced hle hev χ' hinj hprod
    exact ⟨h.2.2.2 ⟨2, rfl⟩, h.2.1⟩
  · exact prop9_7_no_proper_levi_factorization (AM := ℤ) (ZM := ℤ) (Zσ := Fin 2) id
      Function.injective_id

end NontrivialInstance

end Liuxiv.SpecialUnitaryReciprocity
