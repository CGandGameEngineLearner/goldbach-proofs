import Conjectures.Liuxiv.QuasiSplitReciprocityReduction
import Conjectures.Liuxiv.TypeAReciprocityRecognition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
# Special unitary reciprocity from lifted cuspidal data

Jihao Liu, liuxiv:2612.0205v2, Set-up 7.1 (p. 64), Propositions 9.7–9.8 and
Theorem 9.9 (pp. 96–106). The lift, local base change and analytic level input
are external. The proof transports a single nonzero function to the derived group.
-/

open Liuxiv.QuasiSplitReciprocityReduction Liuxiv.TypeAReciprocityRecognition

namespace Liuxiv.SpecialUnitaryReciprocity

/-- The pinned coordinates are permuted by the quadratic action. -/
theorem unitary_simple_coord_sum_fixed {E : Type*} [Ring E] (σ : E ≃+* E) {m : ℕ} (u : Fin m → E)
    (hpin : ∀ i : Fin m, u (Fin.rev i) = σ (u i)) : σ (∑ i : Fin m, u i) = ∑ i : Fin m, u i := by
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun i _ => (hpin i).symm)).trans (Equiv.sum_comp Fin.revPerm u)

/-- Pair each coordinate with its reverse, including the empty sum. -/
theorem unitary_orbit_trace_sum_even {E : Type*} [Ring E] (σ : E ≃+* E) {r : ℕ} (u : Fin (2 * r) → E)
    (hpin : ∀ i : Fin (2 * r), u (Fin.rev i) = σ (u i)) : (∑ i : Fin (2 * r), u i) = ∑ i : Fin r, (u
    ⟨i.1, by omega⟩ + σ (u ⟨i.1, by omega⟩)) := by
  let e := finCongr (show r + r = 2 * r by omega)
  rw [← Equiv.sum_comp e u, Fin.sum_univ_add, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rfl
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin r => u (e (Fin.natAdd r i)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hpin]
  apply congrArg u
  apply Fin.ext
  change r + (r - (i.val + 1)) = 2 * r - (i.val + 1)
  omega

/-- The central coordinate is fixed and contributes once. -/
theorem unitary_orbit_trace_sum_odd {E : Type*} [Ring E] (σ : E ≃+* E) {r : ℕ} (u : Fin (2 * r + 1) →
    E) (hpin : ∀ i : Fin (2 * r + 1), u (Fin.rev i) = σ (u i)) : σ (u ⟨r, by omega⟩) = u ⟨r, by omega⟩
    ∧ (∑ i : Fin (2 * r + 1), u i) = (∑ i : Fin r, (u ⟨i.1, by omega⟩ + σ (u ⟨i.1, by omega⟩))) + u
    ⟨r, by omega⟩ := by
  constructor
  · rw [← hpin]
    apply congrArg u
    apply Fin.ext
    rw [Fin.val_rev]
    simp
    omega
  · let e := finCongr (show r + (r+1) = 2 * r + 1 by omega)
    rw [← Equiv.sum_comp e u, Fin.sum_univ_add, Fin.sum_univ_succ,
      Finset.sum_add_distrib, add_assoc]
    apply congrArg₂ (· + ·)
    · rfl
    rw [add_comm]
    apply congrArg₂ (· + ·)
    · rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin r => u (e (Fin.natAdd r i.succ)))]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hpin]
      apply congrArg u
      apply Fin.ext
      change r + (r - (i.val + 1) + 1) = 2 * r + 1 - (i.val + 1)
      omega
    · rfl

/-- A nontrivial sign could appear only once, contrary to the product condition. -/
theorem prop9_8_inert_quad_chars_forced {n m₀ : ℕ} (hle : m₀ ≤ n) (heven_diff : Even (n - m₀)) (χ' :
    Fin m₀ → ℤˣ) (hinj : Function.Injective χ') (hprod : (∏ i : Fin m₀, χ' i) = 1) : m₀ ≤ 1 ∧ (∀ i :
    Fin m₀, χ' i = 1) ∧ (Even n → m₀ = 0) ∧ (Odd n → m₀ = 1) := by
  have hall (i : Fin m₀) : χ' i = 1 := by
    rcases Int.units_eq_one_or (χ' i) with hi | hi
    · exact hi
    have he : (∏ j, χ' j) = χ' i := by
      refine Finset.prod_eq_single i (fun j _ hji => ?_) (by simp)
      exact (Int.units_eq_one_or (χ' j)).resolve_right fun h => hji (hinj (h.trans hi.symm))
    exact he.symm.trans hprod
  have hle1 : m₀ ≤ 1 := by
    by_contra! h
    have eq := hinj ((hall ⟨0, by omega⟩).trans (hall ⟨1, h⟩).symm)
    exact Nat.zero_ne_one (congrArg Fin.val eq)
  obtain ⟨a, ha⟩ := heven_diff
  exact ⟨hle1, hall, fun ⟨b, hb⟩ => by omega, fun ⟨b, hb⟩ => by omega⟩

/-- An infinite subgroup of the Levi centralizer obstructs a finite centralizer. -/
theorem prop9_7_no_proper_levi_factorization {AM ZM Zσ : Type*} [Infinite AM] [Finite Zσ] (embedAM :
    AM → ZM) (hEmbed : Function.Injective embedAM) : IsEmpty (ZM ≃ Zσ) := by
  exact ⟨fun e => Finite.false (Finite.of_injective (e ∘ embedAM) (e.injective.comp hEmbed))⟩

/-- A determinant twist is invisible on the special unitary group. -/
theorem unitary_det_twist_trivial_on_su {U D A k : Type*} [Group U] [Group D] [Group A] [CommRing k]
    (ιD : D →* U) (detU : U →* A) (hdetD : ∀ d : D, detU (ιD d) = 1) (χw : A →* kˣ) (d : D) : χw (detU
    (ιD d)) = 1 := by
  rw [hdetD, map_one]

/-- Right translation by the inverse shift puts the original integral at the new point. -/
theorem thm9_9_whittaker_shift_ne_zero {U N k : Type*} [Group U] [Group N] [Zero k] (π : Set (U → k))
    (hright : ∀ f ∈ π, ∀ g₀ : U, (fun g => f (g * g₀)) ∈ π) (ιN : N →* U) (IN : (N → k) → k) (f : U →
    k) (hfπ : f ∈ π) (hfN : IN (fun u => f (ιN u)) ≠ 0) (d : U) : ∃ fd : U → k, fd ∈ π ∧ IN (fun u =>
    fd (ιN u * d)) ≠ 0 := by
  refine ⟨fun g => f (g * d⁻¹), hright f hfπ d⁻¹, ?_⟩
  simpa only [mul_inv_cancel_right] using hfN

/-- Restriction commutes with the shifted integrand, including the torus element. -/
theorem thm9_9_whittaker_shifted_nonzero {U D N k : Type*} [Group U] [Group D] [Group N] [Zero k] (ιD
    : D →* U) (ιN_D : N →* D) (ιN_U : N →* U) (hN : ∀ u : N, ιD (ιN_D u) = ιN_U u) (dD : D) (dU : U)
    (hd : ιD dD = dU) (IN : (N → k) → k) (hIN0 : IN (fun _ => 0) = 0) (f : U → k) (hfW : IN (fun u =>
    f (ιN_U u * dU)) ≠ 0) : restrictToDerived ιD f ≠ 0 ∧ IN (fun u => restrictToDerived ιD f (ιN_D u *
    dD)) = IN (fun u => f (ιN_U u * dU)) ∧ IN (fun u => restrictToDerived ιD f (ιN_D u * dD)) ≠ 0 := by
  have he : IN (fun u => restrictToDerived ιD f (ιN_D u * dD)) =
      IN (fun u => f (ιN_U u * dU)) := by
    apply congrArg IN
    funext u
    simp only [restrictToDerived, map_mul, hN, hd]
  have hn := he.trans_ne hfW
  refine ⟨fun h => hn ?_, he, hn⟩
  rw [h]
  exact hIN0

/-- Arithmetic and analytic inputs. The level theorem is applied only after producing a shifted witness. -/
structure Thm99Data {SimpleTriple Place ParamU ParamSU U D A N k : Type*} [Group U] [Group D] [Group
    A] [Group N] [CommRing k] (simpleType : SimpleTriple → SimpleQuasiSplitType) where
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
  lift_cuspidal_and_level : ∀ x (_ : (simpleType x).branch = .thm9_9) (δ : ParamSU), hasFinCent x δ →
    ∃ (σ : ParamU) (π : Set (U → k)) (f₀ : U → k) (χw : A →* kˣ), π ⊆ VU x σ ∧ (∀ f ∈ π, ∀ g₀ : U,
    (fun g => f (g * g₀)) ∈ π) ∧ f₀ ∈ π ∧ IN x (fun u => f₀ (ιN_U x u)) ≠ 0 ∧ ((∃ fd ∈ π, IN x (fun u
    => fd (ιN_U x u * dU x)) ≠ 0) → ∃ f : U → k, f ∈ π ∧ (∀ γ ∈ U_rat x, ∀ g : U, f (γ * g) = f g) ∧
    HasLevelOnU (goodU x) (splitAuxPlace x) (KU x) (detU x) χw f ∧ IN x (fun u => f (ιN_U x u * dU x))
    ≠ 0) ∧ (∀ h ∈ VU x σ, restrictToDerived (ιD x) h ∈ VD x δ)

/-- Restrict one function at all places, retaining its nonzero Whittaker value. -/
theorem thm9_9_su_occurrence {SimpleTriple Place ParamU ParamSU U D A N k : Type*} [Group U] [Group D]
    [Group A] [Group N] [CommRing k] {simpleType : SimpleTriple → SimpleQuasiSplitType} (ctx :
    Thm99Data (Place := Place) (ParamU := ParamU) (ParamSU := ParamSU) (U := U) (D := D) (A := A) (N
    := N) (k := k) simpleType) (x : SimpleTriple) (hx : (simpleType x).branch = .thm9_9) (δ : ParamSU)
    (hδ : ctx.hasFinCent x δ) : ∃ f₁ : D → k, f₁ ∈ ctx.VD x δ ∧ f₁ ≠ 0 ∧ (∀ γ ∈ ctx.D_rat x, ∀ g : D,
    f₁ (γ * g) = f₁ g) ∧ (∀ v ∈ ctx.goodU x, ∀ u ∈ ctx.KD x v, ∀ g : D, f₁ (g * u) = f₁ g) ∧ ctx.IN x
    (fun u => f₁ (ctx.ιN_D x u * ctx.dD x)) ≠ 0 := by
  obtain ⟨σ, π, f₀, χ, hin, hrt, hmem, hW, hlevel, hres⟩ := ctx.lift_cuspidal_and_level x hx δ hδ
  have hshift := thm9_9_whittaker_shift_ne_zero π hrt (ctx.ιN_U x) (ctx.IN x) f₀ hmem hW (ctx.dU x)
  obtain ⟨f, hf, hrat, hK, hn⟩ := hlevel hshift
  obtain ⟨hne, _, hW'⟩ := thm9_9_whittaker_shifted_nonzero (ctx.ιD x) (ctx.ιN_D x) (ctx.ιN_U x)
    (ctx.N_compat x) (ctx.dD x) (ctx.dU x) (ctx.d_compat x) (ctx.IN x) (ctx.IN_zero x) f hn
  exact ⟨restrictToDerived (ctx.ιD x) f, hres f (hin hf), hne,
    lemma5_4_left_rational_inv _ _ _ (ctx.rat_compat x) f hrat,
    lemma5_4_level_descent _ _ _ _ _ _ (ctx.det_SU x) (ctx.K_compat x) χ f hK, hW'⟩

/-- Adapter for the unitary field of the classical branch theorem. -/
theorem part2_hThm9_9_of_thm99Data {SimpleTriple Place ParamU ParamSU U D A N k : Type*} [Group U]
    [Group D] [Group A] [Group N] [CommRing k] {simpleType : SimpleTriple → SimpleQuasiSplitType} (ctx
    : Thm99Data (Place := Place) (ParamU := ParamU) (ParamSU := ParamSU) (U := U) (D := D) (A := A) (N
    := N) (k := k) simpleType) (Occurrence : SimpleTriple → Prop) (hocc : ∀ x, (∀ δ, ctx.hasFinCent x
    δ → ∃ f₁ : D → k, f₁ ∈ ctx.VD x δ ∧ f₁ ≠ 0 ∧ (∀ γ ∈ ctx.D_rat x, ∀ g : D, f₁ (γ * g) = f₁ g) ∧ (∀
    v ∈ ctx.goodU x, ∀ u ∈ ctx.KD x v, ∀ g : D, f₁ (g * u) = f₁ g) ∧ ctx.IN x (fun u => f₁ (ctx.ιN_D x
    u * ctx.dD x)) ≠ 0) → Occurrence x) : ∀ x, (simpleType x).branch = .thm9_9 → Occurrence x := by
  exact fun x hx => hocc x (fun δ hδ => thm9_9_su_occurrence ctx x hx δ hδ)

/-- Use the other five occurrence statements and derive the unitary one from the lifted data. -/
theorem part2_all_six_classical_branches_assembled {SimpleTriple Place ParamU ParamSU U D A N k :
    Type*} [Group U] [Group D] [Group A] [Group N] [CommRing k] {simpleType : SimpleTriple →
    SimpleQuasiSplitType} (Occurrence : SimpleTriple → Prop) (hProp5_5 : ∀ x, (simpleType x).branch =
    .prop5_5 → Occurrence x) (hProp5_10 : ∀ x, (simpleType x).branch = .prop5_10 → Occurrence x)
    (hProp6_6 : ∀ x, (simpleType x).branch = .prop6_6 → Occurrence x) (hThm6_4_split : ∀ x,
    (simpleType x).branch = .thm6_4_split → Occurrence x) (hThm6_4_twisted : ∀ x, (simpleType
    x).branch = .thm6_4_twisted → Occurrence x) (ctx99 : Thm99Data (Place := Place) (ParamU := ParamU)
    (ParamSU := ParamSU) (U := U) (D := D) (A := A) (N := N) (k := k) simpleType) (hocc99 : ∀ x, (∀ δ,
    ctx99.hasFinCent x δ → ∃ f₁ : D → k, f₁ ∈ ctx99.VD x δ ∧ f₁ ≠ 0 ∧ (∀ γ ∈ ctx99.D_rat x, ∀ g : D,
    f₁ (γ * g) = f₁ g) ∧ (∀ v ∈ ctx99.goodU x, ∀ u ∈ ctx99.KD x v, ∀ g : D, f₁ (g * u) = f₁ g) ∧
    ctx99.IN x (fun u => f₁ (ctx99.ιN_D x u * ctx99.dD x)) ≠ 0) → Occurrence x) :
    Part2ClassicalHypotheses simpleType Occurrence ∧ ∀ x, (simpleType x).isClassical = true →
    Occurrence x := by
  have h : Part2ClassicalHypotheses simpleType Occurrence :=
    ⟨hProp5_5, part2_hThm9_9_of_thm99Data ctx99 Occurrence hocc99, hProp5_10,
      hProp6_6, hThm6_4_split, hThm6_4_twisted⟩
  exact ⟨h, occurrence_classical_of_part2 simpleType Occurrence h⟩

/-- A nonidentity involution, an unknown inert block at rank five, and a cardinal obstruction. -/
theorem sample_unitary_concrete_checks :
    (let σ : ℤ × ℤ ≃+* ℤ × ℤ :=
       { toFun := Prod.swap, invFun := Prod.swap, left_inv := Prod.swap_swap,
         right_inv := Prod.swap_swap, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
     let u : Fin 3 → ℤ × ℤ := ![(2, 5), (3, 3), (5, 2)]
     σ (u ⟨1, by omega⟩) = u ⟨1, by omega⟩ ∧
       (∑ i : Fin 3, u i) = (u ⟨0, by omega⟩ + σ (u ⟨0, by omega⟩)) + u ⟨1, by omega⟩) ∧
    (∀ {m₀ : ℕ}, m₀ ≤ 5 → Even (5 - m₀) → ∀ (χ' : Fin m₀ → ℤˣ),
      Function.Injective χ' → (∏ i : Fin m₀, χ' i) = 1 → m₀ = 1 ∧ ∀ i : Fin m₀, χ' i = 1) ∧
    IsEmpty (ℤ ≃ Fin 2) := by
  refine ⟨?_, ?_, ⟨fun e => Finite.false (Finite.of_injective e e.injective)⟩⟩
  · intro σ u
    have hp : ∀ i, u (Fin.rev i) = σ (u i) := by
      intro i
      fin_cases i <;> rfl
    obtain ⟨hm, hs⟩ := unitary_orbit_trace_sum_odd σ (r := 1) u hp
    exact ⟨hm, by rw [Fin.sum_univ_one] at hs; exact hs⟩
  · intro m hm hd χ hi hp
    obtain ⟨_, hall, _, hodd⟩ := prop9_8_inert_quad_chars_forced hm hd χ hi hp
    exact ⟨hodd ⟨2, rfl⟩, hall⟩

end Liuxiv.SpecialUnitaryReciprocity
