import Lib.GaloisRep.Main.AllRanks
import Lib.GaloisRep.Main.LocalConditions
import Lib.General.NumberTheory.PadicLimitsValuation
import New.Derivatives.Field.PrimeDecomposition
import New.Derivatives.Field.WeilData
import New.Reduction.Data.AdmissibleData
import New.Reduction.Data.Existence

/-!
# Local loss above ℓ: main summand weights, b-places, crystalline relations and crystalline colength

This file provides the data for the bound on the loss of a lift at the places of `E` above `ℓ`
(`New.Selmer.eventually_exists_inClass_sum_dualDefect_le`). It defines the conditions on the weights
of a main summand and the unit of that bound, and studies the signs of the embeddings in a Galois
orbit that define b-places. Fix `ι : ℂ ≃ ℚ̄_ℓ` through `New.PadicIso`. For `e : E → ℚ̄_ℓ` and `g` in
`New.Gp ℓ`,
`New.Selmer.complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`. `New.Selmer.cmSign σ` is `1` if `σ` belongs to
the CM type and `-1` if not.

## Main definitions and results

* `New.Selmer.crystallineLoss`, `New.Selmer.defectBound`: the crystalline loss, and the unit of the
  bound on the total loss of a lift.
* `New.Selmer.ribetCocycles.exists_graph_subrepresentation`: for an element `a` of a noetherian ring
  `O` and finitely many matrix representations `u x` of a group, a cocycle with values in `(O/aO)^d`
  that obeys every linear relation among the families `(u x g - 1)_x` comes from an equivariant map
  on a subrepresentation, given by its graph. Its domain contains the families `(u x g - 1)_x` and
  all multiples of a power of `a` (Artin–Rees).
* `New.Selmer.SummandCoordIndex`, `New.Selmer.summandRep`: the summands of a lift, namely the main
  summand and `t` powers of the inverse cyclotomic character (`New.Selmer.tateTwist`).
* `New.Selmer.crysCocyclesAt`, `New.Selmer.crysRelations`: the crystalline cocycles at `v`, and the
  union over the places `v` above `ℓ` of the linear relations that hold on them, read as relations
  on functions on the global Galois group.
* `New.Selmer.crystallineColength`: the length by which cocycles in `New.Selmer.ribetCocycles`, with
  values in `(O/ℓ^M O)^n`, can miss these relations.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`. For these, `P.E s = K(ζ)`, where `K = ℚ(√-d)` and `P.ζ s` is
  a root of unity of order `P.q₁ s = 3^c 2^s q₀`, `c = ⌊log₃ s⌋ + 5`. The group `P.Φ s` of infinite
  places of `P.E s` is identified with `(ℤ/q₁)ˣ`, and `P.placeClass` reduces it modulo a divisor of
  `q₁`.
* `New.Data`: The admissible data `D`. Among them are the ranks `m`, `r`, `k = r + 1 - m`, the
  length `t = 5r`, the weight `natB` and the set `D.bPlaces` of b-places of `D.E = P.E D.towerExp`,
  which lies in the cyclotomic field of order `D.cyclotomicConductor = q₁ d`.
* `New.Gp`: The absolute Galois group G_p = Gal(Q̄_p over Q_p).
* `New.Period.crysCocycles`: Z_f(T), the module of maps c: Γ → T such that some y in B⊗T, B = B_max,
  has 1⊗c(g) = gy − y for all g.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`.

## Relation to the literature

See `Lib.PadicHodge.BlochKato` and `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

namespace New.Selmer

/-!
## Signs of embeddings, jump conditions of a main summand and the defect bound

* `New.Selmer.IsMainSummandWeights`: where the jumps of a main summand lie and how many are small or
  negative.

The numbers `D.k = D.r + 1 - D.m`, `D.halfGap = D.r ^ 8` (half the gap) and `D.natB` are read off
the data.
-/

section MainSummandWeights

variable {E : Type*} [Field E] {kBase : Type} [Field kBase] [NumberField kBase]
  [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)

open scoped Classical in
/-- The sign of a complex embedding σ of E: 1 if σ is the embedding the CM type chooses at its
place, and −1 otherwise. -/
def cmSign [c : PlaceEmbedding E] (σ : E →+* ℂ) : ℤˣ :=
  if σ = c.Φ (NumberField.InfinitePlace.mk σ) then 1 else -1

/-- The complex embedding ι⁻¹ ∘ g⁻¹ ∘ e of E, for e: E → ℚ̄_ℓ and g in G_ℓ. -/
def complexEmbeddingOf {ℓ : ℕ} [Fact ℓ.Prime] [PadicIso ℓ] (e : E →+* PadicAlgCl ℓ) (g : Gp ℓ) :
    E →+* ℂ :=
  ιℓ.symm.toRingHom.comp (g⁻¹.toRingHom.comp (α := E) e)

/-- The conditions on the jumps `J σ` (a multiset of integers for each complex embedding `σ`) of a
main summand of rank `r` with a string of length `t`, for admissible data `D`: each jump is low or
near `∓w_j(σ)`, where `w_j = D.liftWeight j` is the weight of the `j`-th lift, `j ≤ D.m`; few jumps
have `|u| ≤ 2 halfGap²`, and at most `r` jumps at `σ` and `σ̄` together are negative. -/
structure IsMainSummandWeights (r t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) where
  /-- The rank `r` lies between `1` and `D.r`. -/
  rank_mem : r ∈ Set.Icc 1 D.r
  /-- The length `t` of the string is at most `D.t`. -/
  t_le : t ≤ D.t
  /-- For one `j ≤ m`, each jump `u` at an embedding `σ` is low, `Δ / 4 ≤ |u| ≤ 2 m Δ` with
  `Δ = D.gap = 2 halfGap`, or high: within `D.t` of `-w_j(σ)` if `σ` is in the CM type, of `w_j(σ)`
  otherwise. -/
  low_or_high : ∃ j ≤ D.m, ∀ σ : D.E →+* ℂ, ∀ u ∈ J σ,
    D.gap ≤ 4 * u.natAbs ∧ u.natAbs ≤ 2 * D.m * D.gap ∨
    |cmSign σ * u + D.liftWeight j (NumberField.InfinitePlace.mk σ)| ≤ D.t
  /-- At most `r m / k` jumps `u` at `σ` are small: `|u| ≤ 2 halfGap²`. -/
  card_small_le (σ : D.E →+* ℂ) : (J σ).countP (·.natAbs ≤ 2 * D.halfGap ^ 2) * D.k ≤ r * D.m
  /-- At most `r` jumps at `σ` and `σ̄` together are negative. -/
  card_neg_le (σ : D.E →+* ℂ) : (J σ).countP (· < 0) + (J (star σ)).countP (· < 0) ≤ r

/-- Let `σ` be a complex embedding of the field `E` of the admissible data `D`, with sign
`cmSign σ` equal to `1` if `σ` belongs to the CM type and `-1` if not. Let `w` be the weight
`D.liftWeight j` of the character of the `j`-th lift at the infinite place of `σ`, and let
`D.t = 5 * D.r`. If an integer `u` lies within `D.t` of `-cmSign σ * w`, then `|u|` exceeds every
`B` with `B + D.t < w`. -/
lemma lt_natAbs_of_abs_add_liftWeight_le {D : Data P} {j B : ℕ} {σ : D.E →+* ℂ} {u : ℤ}
    (hB : B + D.t < D.liftWeight j (NumberField.InfinitePlace.mk σ))
    (h_near : |cmSign σ * u + D.liftWeight j (NumberField.InfinitePlace.mk σ)| ≤ D.t) :
    B < u.natAbs := by
  rw [abs_le] at h_near
  obtain hσ | hσ := Int.units_eq_one_or (cmSign σ) <;>
    simp only [hσ, Units.val_neg, Units.val_one] at h_near <;> omega

/-- The crystalline loss of three natural numbers h, b, l: the l-adic valuation of the product of
(2b)! and P^(h³), where P is the product of the natural numbers k with
max(b − 30h³, 0) < k ≤ b + 30h³. -/
@[irreducible]
def crystallineLoss (h b l : ℕ) : ℕ :=
  padicValNat l
    ((2 * b).factorial * (∏ k ∈ Finset.Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), k) ^ h ^ 3)

/-- The unit at `l` of the bound on the loss of a lift, for the data `D`:
`5237 (m/k) (natB v_l(M) + crystallineLoss halfGap natB l)`, where `v_l` is the `l`-adic valuation
and `M = D.M` is the product of the two level primes. -/
def defectBound (l : ℕ) : NNReal :=
  5237 * (D.m / D.k * (D.natB * padicValNat l D.M + crystallineLoss D.halfGap D.natB l))

end MainSummandWeights

/-!
## Spacing and signs of the b-places in a Galois orbit

For `e : E → ℚ̄_ℓ`, each `g` gives a complex embedding `New.Selmer.complexEmbeddingOf e g`, and so
an infinite place. The infinite places of `E` form a group identified with `(ℤ/q₁)ˣ` through the
action on the root of unity `New.Parameters.ζ`.

The results use two properties of the set `D.bPlaces` of b-places: its members have class `-1`
modulo `q₀` (`New.Data.placeClass_of_mem_bPlaces`) and it is sparse (`New.Data.sparse`).
-/

section BPlaceSpacing

open Fact Int ZMod IsCyclotomicExtension Parameters IsAlgClosed

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [hp : Fact ℓ.Prime]

/-- For any CM field `E` and any `ζ : E` with `star ζ = ζ⁻¹` (e.g., any root of unity), the CM-type
embedding `Φ (mk σ)` sends `ζ` to `σ ζ ^ cmSign σ`. -/
lemma map_eq_zpow_cmSign_of_star_eq_inv {E : Type} [Field E] [CMType E] {ζ : E}
    (hζ : star ζ = ζ⁻¹) (σ : E →+* ℂ) :
    Φ (NumberField.InfinitePlace.mk σ) ζ = σ ζ ^ (cmSign σ).val := by
  obtain hσ | hσ := Φ_mk_eq_or_star_eq σ
  · rw [← hσ]; simp [cmSign]
  · rw [← hσ]; simp [cmSign, ← RCLike.star_def, ← map_star_complex, hζ]

/-- For any CM field `E` with a primitive `q₁`-th root of unity `ζ` (`star ζ = ζ⁻¹`), `e : E → ℚ̄_ℓ`,
and `g, g' ∈ Gp ℓ`, if `(g' * g⁻¹) (e ζ ^ ℓ ^ a) = (e ζ ^ ℓ ^ a) ^ ℓ ^ n` and
`Φ (mk σ) ζ = Φ (mk σ') ζ ^ c.val` for `c : (ZMod q₁)ˣ` (with `σ = complexEmbeddingOf e g` and
`σ' = complexEmbeddingOf e g'`), then for every `m ∣ q₁` coprime to `ℓ ^ a`,
`(ZMod.unitsMap hm c).val = cmSign σ * cmSign σ' * ℓ ^ n`. -/
lemma unitsMap_eq_cmSign_mul_pow {E : Type} [Field E] [CMType E] {q₁ : ℕ} [NeZero q₁]
    {ζ : E} (hζ : IsPrimitiveRoot ζ q₁) (hζ_star : star ζ = ζ⁻¹) [PadicIso ℓ]
    (e : E →+* PadicAlgCl ℓ) (g g' : Gp ℓ) (a n : ℕ)
    (h_act : (g' * g⁻¹) (e ζ ^ ℓ ^ a) = (e ζ ^ ℓ ^ a) ^ ℓ ^ n)
    {c : (ZMod q₁)ˣ} (m : ℕ) (hm : m ∣ q₁) (h_coprime : (ℓ ^ a).Coprime m)
    (hc : Φ (NumberField.InfinitePlace.mk (complexEmbeddingOf e g)) ζ =
      Φ (NumberField.InfinitePlace.mk (complexEmbeddingOf e g')) ζ ^ (c : ZMod q₁).val) :
    (ZMod.unitsMap hm c).val =
      (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n := by
  set z : PadicAlgCl ℓ := e ζ
  set k : ℕ := (c : ZMod q₁).val
  have z_prim : IsPrimitiveRoot z q₁ := hζ.map_of_injective e.injective
  have h_places :
      complexEmbeddingOf e g ζ ^ (cmSign (complexEmbeddingOf e g)).val =
        (complexEmbeddingOf e g' ζ ^ (cmSign (complexEmbeddingOf e g')).val) ^ k := by
    rw [← map_eq_zpow_cmSign_of_star_eq_inv hζ_star, ← map_eq_zpow_cmSign_of_star_eq_inv hζ_star]
    exact hc
  generalize cmSign (complexEmbeddingOf e g) = s,
    cmSign (complexEmbeddingOf e g') = s' at h_places ⊢
  have h_padic : (g' * g⁻¹) z ^ s.val = (z ^ s'.val) ^ k := by
    simpa [complexEmbeddingOf] using congrArg (fun w : ℂ ↦ g' (ιℓ w)) h_places
  have h_pow : z ^ ((ℓ : ℤ) ^ n * s * ℓ ^ a) = z ^ ((s' : ℤ) * k * ℓ ^ a) :=
    calc
      z ^ ((ℓ : ℤ) ^ n * s * ℓ ^ a) = ((z ^ ℓ ^ a) ^ ℓ ^ n) ^ s.val := by
        simp only [← zpow_natCast, ← zpow_mul, Nat.cast_pow, mul_rotate ((ℓ : ℤ) ^ a)]
      _ = ((g' * g⁻¹) z ^ s.val) ^ ℓ ^ a := by
        rw [← h_act, map_pow, ← zpow_natCast, ← zpow_natCast, zpow_comm]
      _ = z ^ ((s' : ℤ) * k * ℓ ^ a) := by
        simp only [h_padic, ← zpow_natCast, ← zpow_mul, Nat.cast_pow]
  have h_dvd : (q₁ : ℤ) ∣ (ℓ ^ n * s - s' * k) * ℓ ^ a := by
    have z_ne : z ≠ 0 := z_prim.ne_zero (NeZero.ne _)
    rw [← z_prim.zpow_eq_one_iff_dvd, sub_mul, zpow_sub₀ z_ne, h_pow,
      div_self (zpow_ne_zero _ z_ne)]
  have h_dvd_sub : (m : ℤ) ∣ ℓ ^ n * s - s' * k :=
    h_coprime.symm.cast.dvd_of_dvd_mul_right (mod_cast hm.natCast.trans h_dvd)
  have h_mod : ((s' : ℤ) * k : ZMod m) = ℓ ^ n * (s : ℤ) :=
    mod_cast (intCast_eq_intCast_iff_dvd_sub (s' * k) (ℓ ^ n * s) m).2 h_dvd_sub
  calc
    (ZMod.unitsMap hm c).val = (s' : ℤ) * ((s' : ℤ) * k) := by
      simp [k, unitsMap, ← mul_assoc, ← Int.cast_mul]
    _ = (s * s' : ℤ) * ℓ ^ n := by simp [h_mod, mul_comm, mul_left_comm, mul_assoc]

/-- For any CM field `E`, integer `β : 𝓞 E` with `star (2 * β - 1) = -(2 * β - 1)` and prime `ℓ`
such that `(ℓ : 𝓞 E) ∣ β * (1 - β)` (for instance, `β = (1 + √-δ)/2` in any intrinsic CM host
`F = k(√-δ)` with `ℓ ∣ (1 + δ)/4` in `𝓞 k`), if two elements `g, g' : Gp ℓ` induce complex
embeddings whose CM-type embeddings agree on `2 * β - 1` (e.g., they lie in the same row of the
base totally real field `k`), then `cmSign (complexEmbeddingOf e g) = cmSign (complexEmbeddingOf e g')`. -/
lemma cmSign_eq_of_dvd_mul_one_sub {E : Type} [Field E] [CMType E]
    {β : NumberField.RingOfIntegers E} (hβ_star : star (2 * (β : E) - 1) = -(2 * (β : E) - 1))
    [PadicIso ℓ] {e : E →+* PadicAlgCl ℓ} {g g' : Gp ℓ}
    (hβ_phi : Φ (NumberField.InfinitePlace.mk (complexEmbeddingOf e g)) (2 * (β : E) - 1) =
      Φ (NumberField.InfinitePlace.mk (complexEmbeddingOf e g')) (2 * (β : E) - 1))
    (hℓ : (ℓ : NumberField.RingOfIntegers E) ∣ β * (1 - β)) :
    cmSign (complexEmbeddingOf e g) = cmSign (complexEmbeddingOf e g') := by
  have h_map (σ : E →+* ℂ) :
      σ (2 * (β : E) - 1) = cmSign σ * Φ (NumberField.InfinitePlace.mk σ) (2 * (β : E) - 1) := by
    obtain hσ | hσ := Φ_mk_eq_or_star_eq σ <;> rw [← hσ]
    · simp [cmSign]
    · change star (Φ (NumberField.InfinitePlace.mk σ) (2 * (β : E) - 1)) = _
      rw [← map_star_complex, hβ_star]
      simp [cmSign]
  by_contra h_ne
  have h_neg : cmSign (complexEmbeddingOf e g) = -cmSign (complexEmbeddingOf e g') :=
    units_ne_iff_eq_neg.1 h_ne
  set x : PadicAlgCl ℓ := e β
  have sqrt_sum : complexEmbeddingOf e g (2 * (β : E) - 1) +
      complexEmbeddingOf e g' (2 * (β : E) - 1) = 0 := by
    rw [h_map (complexEmbeddingOf e g), h_map (complexEmbeddingOf e g'), h_neg, hβ_phi]
    simp
  have x_conj : (g * g'⁻¹) x = 1 - x := by
    have h_padic : 2 * x - 1 + (2 * (g * g'⁻¹) x - 1) = 0 := by
      simpa [map_sub, map_mul, map_ofNat, complexEmbeddingOf] using
        congrArg (fun w : ℂ ↦ g (ιℓ w)) sqrt_sum
    linear_combination h_padic / 2
  have norm_eq : ‖1 - x‖ = ‖x‖ := by simpa [← x_conj] using dist_smul (g * g'⁻¹) x 0
  obtain ⟨y, hy⟩ := hℓ
  have x_mul : x * (1 - x) = (ℓ : PadicAlgCl ℓ) * e y := by
    simpa [map_mul, map_sub, map_one, map_natCast] using
      congrArg (fun w : NumberField.RingOfIntegers E ↦ e w) hy
  have hy_norm : ‖e y‖ ≤ 1 := by
    have hy_int : IsIntegral (intQpBar ℓ) (e y) :=
      ((NumberField.RingOfIntegers.isIntegral_coe y).map e.toIntAlgHom).tower_top
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hy_int
    rw [← hz]
    exact z.2
  have hℓ_norm : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] _), PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_lt_one_iff.2 dvd_rfl
  have norm_mul_lt : ‖x‖ * ‖x‖ < 1 :=
    calc
      ‖x‖ * ‖x‖ = ‖x‖ * ‖1 - x‖ := by rw [norm_eq]
      _ = ‖x * (1 - x)‖ := (norm_mul _ _).symm
      _ = ‖(ℓ : PadicAlgCl ℓ)‖ * ‖e y‖ := by rw [x_mul, norm_mul]
      _ ≤ ‖(ℓ : PadicAlgCl ℓ)‖ * 1 := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
      _ < 1 := by simpa using hℓ_norm
  have one_le : 1 ≤ ‖x‖ := by simpa [norm_eq] using dist_triangle_max 1 (1 - x) 0
  exact (one_le_mul_of_one_le_of_one_le one_le one_le).not_gt norm_mul_lt

/-- A complex embedding `σ` sends `r_E = √−δ` to `cmSign σ` times its CM-type value at `mk σ`. -/
lemma map_rEInt_eq_cmSign_mul (σ : D.E →+* ℂ) :
    σ (P.rEInt D.towerExp) =
      cmSign σ * Φ (NumberField.InfinitePlace.mk σ) (P.rEInt D.towerExp) := by
  -- `σ` or its conjugate is chosen by the CM type at its place, and conjugation negates `r_E`.
  by_cases hσ : σ = Φ (NumberField.InfinitePlace.mk σ)
  · rw [cmSign, ite_eq_left hσ, Units.val_one, Int.cast_one, one_mul, ← hσ]
  · have hst : star (Φ (NumberField.InfinitePlace.mk σ)) = σ :=
      (Φ_mk_eq_or_star_eq σ).resolve_left (Ne.symm hσ)
    have h_star_r : star ((P.rEInt D.towerExp : D.E)) = -(P.rEInt D.towerExp : D.E) := by
      rw [← coe_star_ringOfIntegers, P.star_rEInt]; simp
    rw [cmSign, ite_eq_right hσ]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    conv_lhs => rw [← hst]
    rw [RingHom.star_apply, ← map_star_complex, h_star_r, map_neg]

/-- Let `E = K_k(ζ)` with `K = ℚ(√-d)` and `ζ = P.ζ D.towerExp` a root of unity. For an infinite
place `w` of `E`, `Φ w` is the embedding at `w` that belongs to the CM type, the one that sends
`√-d` to the chosen complex root. For a complex embedding `σ` with place `w`, `Φ w` sends `ζ` to
`σ ζ ^ cmSign σ`. -/
lemma map_zeta_eq_zpow_cmSign (σ : D.E →+* ℂ) :
    Φ (NumberField.InfinitePlace.mk σ) (P.ζ D.towerExp) = σ (P.ζ D.towerExp) ^ (cmSign σ).val :=
  map_eq_zpow_cmSign_of_star_eq_inv (by simp) σ

variable [PadicIso ℓ]

/-- Let `P` be the parameters of the data `D`, `ζ = P.ζ D.towerExp` the root of unity of order `q₁`
in `E`, `e : E → ℚ̄_ℓ`, and `g`, `g'` in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`, with complex embeddings
`σ = complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e` and `σ' = ι⁻¹ ∘ g'⁻¹ ∘ e` for the fixed `ι : ℂ ≃ ℚ̄_ℓ`.
Suppose `g' * g⁻¹` raises `e ζ ^ ℓ ^ a` to the power `ℓ ^ n`. Let `c` be the ratio of the
coordinates `P.placeCoord D.towerExp` of the places of `σ` and `σ'` in `(ℤ/q₁)ˣ`. For `m ∣ q₁` prime
to `ℓ ^ a`, the reduction `ZMod.unitsMap hm c` of `c` modulo `m` is `cmSign σ * cmSign σ' * ℓ ^ n`. -/
lemma placeClass_eq_cmSign_mul_pow (e : D.E →+* PadicAlgCl ℓ) (g g' : Gp ℓ) (a n : ℕ)
    (h_act : (g' * g⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ a) = (e (P.ζ D.towerExp) ^ ℓ ^ a) ^ ℓ ^ n)
    (m : ℕ) (hm : m ∣ P.q₁ D.towerExp) (h_coprime : (ℓ ^ a).Coprime m) :
    (ZMod.unitsMap hm (P.placeCoord D.towerExp (NumberField.InfinitePlace.mk (complexEmbeddingOf e g)) /
      P.placeCoord D.towerExp (NumberField.InfinitePlace.mk (complexEmbeddingOf e g')))).val =
      (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n := by
  let τ : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e g)
  let τ' : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e g')
  let c : (ZMod (P.q₁ D.towerExp))ˣ := P.placeCoord D.towerExp τ / P.placeCoord D.towerExp τ'
  refine unitsMap_eq_cmSign_mul_pow isPrimitiveRoot_zeta (by simp) e g g' a n h_act m hm h_coprime
    (c := c) ?_
  have h_mul : P.placeCoord D.towerExp τ' * c = P.placeCoord D.towerExp τ := mul_div_cancel _ _
  have h_mod : ((P.placeCoord D.towerExp τ' : ZMod (P.q₁ D.towerExp)).val *
      (c : ZMod (P.q₁ D.towerExp)).val) ≡
      (P.placeCoord D.towerExp τ : ZMod (P.q₁ D.towerExp)).val [MOD P.q₁ D.towerExp] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Nat.cast_mul] using congrArg Units.val h_mul
  rw [P.phi_zeta_eq_zetaC_pow, P.phi_zeta_eq_zetaC_pow, ← pow_mul]
  exact pow_eq_pow_of_modEq (P.isPrimitiveRoot_zetaC D.towerExp) h_mod.symm

/-- Spacing of the b-places `D.bPlaces`, the sparse set of infinite places of `E` of weight `b` in
the data `D`. Let `e : E → ℚ̄_ℓ` for a prime `ℓ ≤ D.k * D.t = (D.r + 1 - D.m) * (5 * D.r)`, and let
`0 < i < n < l₀ s`, where `s = D.towerExp` and `l₀ s` is the least power of `3` above `27 s`. Let
`g' * g⁻¹` and `g' * g₁⁻¹` in `Gp ℓ` raise `e ζ ^ ℓ ^ a` to the powers `ℓ ^ n` and `ℓ ^ i`, where
`ζ = P.ζ s` generates `E` over `K_k`. Each `γ` in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)` gives the complex embedding
`complexEmbeddingOf e γ = ι⁻¹ ∘ γ⁻¹ ∘ e`, for the fixed `ι : ℂ ≃ ℚ̄_ℓ`. If the embeddings given by
`g` and `g'` lie over b-places, then the one given by `g₁` does not. -/
lemma notMem_bPlaces_of_short_arc {e : D.E →+* PadicAlgCl ℓ} {g g' g₁ : Gp ℓ} {a i n : ℕ}
    (h_mem : NumberField.InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
    (h_mem' : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') ∈ D.bPlaces)
    (h_act : (g' * g⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ a) = (e (P.ζ D.towerExp) ^ ℓ ^ a) ^ ℓ ^ n)
    (h_act₁ : (g' * g₁⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ a) = (e (P.ζ D.towerExp) ^ ℓ ^ a) ^ ℓ ^ i)
    (hℓ_le : ℓ ≤ D.k * D.t) (hi_pos : 0 < i) (hi_lt : i < n) (hn_lt : n < l₀ D.towerExp) :
    NumberField.InfinitePlace.mk (complexEmbeddingOf e g₁) ∉ D.bPlaces := by
  -- By `placeClass_eq_cmSign_mul_pow`, the coordinate ratios of the places of `g₁` and `g` to that
  -- of `g'` are `± ℓ ^ i` and `± ℓ ^ n` modulo the part of `q₁` prime to `ℓ`, which the sparseness
  -- of `D.bPlaces` excludes.
  intro h_mem₁
  have h_coprime : (ℓ ^ a).Coprime (ordCompl[ℓ] D.q₁) :=
    (Nat.coprime_ordCompl hp.out (NeZero.ne D.q₁)).pow_left a
  let place (γ : Gp ℓ) : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e γ)
  have h_ratio₁ : (ZMod.unitsMap (Nat.ordCompl_dvd D.q₁ ℓ)
      (P.placeCoord D.towerExp (place g₁) / P.placeCoord D.towerExp (place g'))).val =
      (cmSign (complexEmbeddingOf e g₁) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ i :=
    placeClass_eq_cmSign_mul_pow e g₁ g' a i h_act₁ _ _ h_coprime
  have h_ratio : (ZMod.unitsMap (Nat.ordCompl_dvd D.q₁ ℓ)
      (P.placeCoord D.towerExp (place g) / P.placeCoord D.towerExp (place g'))).val =
      (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n :=
    placeClass_eq_cmSign_mul_pow e g g' a n h_act _ _ h_coprime
  exact D.sparse ℓ hp.out hℓ_le i n hi_pos hi_lt hn_lt
    ⟨place g', h_mem', place g₁, h_mem₁, place g, h_mem,
      cmSign (complexEmbeddingOf e g₁) * cmSign (complexEmbeddingOf e g'),
      cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g'), h_ratio₁, h_ratio⟩

/-- Let the prime `ℓ` divide `D.cyclotomicConductor = q₁ d`, let `e : E → ℚ̄_ℓ`, and let `g`, `g'`
be in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`. Suppose the complex embeddings
`complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e` and `ι⁻¹ ∘ g'⁻¹ ∘ e`, for the fixed `ι : ℂ ≃ ℚ̄_ℓ`, both
lie over b-places: members of the set `D.bPlaces` of infinite places of `E` of weight `b`, all of
class `-1` modulo `q₀`. Then both or neither belong to the CM type, so their signs `cmSign`
agree. -/
lemma cmSign_eq_of_mem_bPlaces {e : D.E →+* PadicAlgCl ℓ} {g g' : Gp ℓ}
    (h_mem : NumberField.InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
    (h_mem' : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') ∈ D.bPlaces)
    (hℓ_cond : ℓ ∣ D.cyclotomicConductor) :
    cmSign (complexEmbeddingOf e g) = cmSign (complexEmbeddingOf e g') := by
  by_cases hℓ_q₁ : ℓ ∣ D.q₁
  · have h_two_sub : (2 * (P.betaFInE D.towerExp : D.E) - 1) = P.rEInt D.towerExp := by
      have h : (2 * P.betaFInE D.towerExp - 1 : NumberField.RingOfIntegers D.E) =
          P.rEInt D.towerExp := by
        simp [Parameters.rEInt, Parameters.rFInt, Parameters.betaFInE, map_ofNat]
      have h' := congrArg (algebraMap (NumberField.RingOfIntegers D.E) D.E) h
      rw [map_sub, map_mul, map_ofNat, map_one] at h'
      exact h'
    refine cmSign_eq_of_dvd_mul_one_sub (β := P.betaFInE D.towerExp)
      (by rw [h_two_sub]; exact congrArg Subtype.val (P.star_rEInt (s := D.towerExp)))
      (by
        rw [h_two_sub, P.coe_rEInt, P.phi_rE, P.phi_rE, D.placeRow_of_mem_bPlaces _ h_mem,
          D.placeRow_of_mem_bPlaces _ h_mem']) ?_
    exact P.dvd_betaFInE_mul_one_sub_of_dvd_q₁ out hℓ_q₁
  · -- `ℓ = d`: `g' * g⁻¹` acts on `P.ζ` as some power `d ^ n`, so the coordinate ratio of the two
    -- places is both `-d ^ n` and `1` modulo `q₀` (b-places have class `-1`); but no power of `d`
    -- is `-1`.
    by_contra h_ne
    have h_neg : cmSign (complexEmbeddingOf e g) = -cmSign (complexEmbeddingOf e g') :=
      units_ne_iff_eq_neg.1 h_ne
    have ℓ_eq : ℓ = P.d :=
      (Nat.prime_dvd_prime_iff_eq out out).1 ((hp.out.dvd_mul.1 hℓ_cond).resolve_left hℓ_q₁)
    have hζ_pow : (e (P.ζ D.towerExp) ^ ℓ ^ 0) ^ D.q₁ = 1 := by
      simp [← map_pow, isPrimitiveRoot_zeta.pow_eq_one]
    obtain ⟨n, hn⟩ : ∃ n : ℕ,
        (g' * g⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ 0) = (e (P.ζ D.towerExp) ^ ℓ ^ 0) ^ ℓ ^ n :=
      exists_apply_eq_pow hℓ_q₁ hζ_pow (g' * g⁻¹)
    let τ : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e g)
    let τ' : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e g')
    have hq₀_dvd : P.q₀ ∣ P.q₁ D.towerExp := P.q₀.dvd_mul_right (towerDeg D.towerExp)
    have h_ratio : (ZMod.unitsMap hq₀_dvd
        (P.placeCoord D.towerExp τ / P.placeCoord D.towerExp τ')).val =
        (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n :=
      placeClass_eq_cmSign_mul_pow e g g' 0 n hn P.q₀ hq₀_dvd (by simp)
    have h_one : (1 : ZMod P.q₀) = -P.d ^ n := by
      rw [map_div] at h_ratio
      change ((P.placeClass hq₀_dvd τ / P.placeClass hq₀_dvd τ' : (ZMod P.q₀)ˣ) : ZMod P.q₀) = _ at h_ratio
      simpa [τ, τ', D.placeClass_of_mem_bPlaces τ h_mem, D.placeClass_of_mem_bPlaces τ' h_mem',
        h_neg, ℓ_eq] using h_ratio
    exact P.d_pow_ne_neg_one n (by rw [h_one, neg_neg])

end BPlaceSpacing

/-! ## Cocycles obeying the relations among the u(g) − 1, and summands of a lift -/

section CocyclesAndSummands

open Matrix LinearMap Module Submodule Finsupp Ideal

open scoped Pointwise

section Cocycles

variable {O X G σ d : Type*} [CommRing O] [Monoid G] [Fintype σ] [DecidableEq σ] [Fintype d]
  [DecidableEq d] (u : X → G →* Matrix σ σ O) (ρ : G →* Matrix d d O)

/-- The cocycles `c : G → B ^ d` for `ρ`, with values in any `O`-module `B`, that obey the linear
relations among the families `(u x g - 1)_x`: for finitely supported `θ : G → O`, if
`∑ θ g • (u x g - 1) = 0` for all `x`, then `∑ θ g • c g = 0`. -/
def ribetCocyclesIn (B : Type*) [AddCommGroup B] [Module O B] : Submodule O (G → d → B) where
  carrier := {c ∈ obeying (cocycleRelations ρ) B | ∀ θ : G →₀ O,
    linearCombination O (fun (g : G) (x : X) ↦ u x g - 1) θ = 0 → linearCombination O c θ = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro c c' ⟨h_coc, h_rel⟩ ⟨h_coc', h_rel'⟩
    refine ⟨add_mem h_coc h_coc', fun θ hθ ↦ ?_⟩
    simpa [h_rel θ hθ, h_rel' θ hθ] using (bilinearCombination O O).map_add₂ c c' θ
  smul_mem' := by
    rintro s c ⟨h_coc, h_rel⟩
    refine ⟨smul_mem _ s h_coc, fun θ hθ ↦ ?_⟩
    exact ((bilinearCombination O O).map_smul₂ s c θ).trans (smul_eq_zero_of_right s (h_rel θ hθ))

/-- The cocycles `c : G → (O / a) ^ d` for `ρ` that obey the linear relations among the families
`(u x g - 1)_x`: the case `B = O / a` of `ribetCocyclesIn`. -/
abbrev ribetCocycles (a : O) : Submodule O (G → d → QuotSpan a) :=
  ribetCocyclesIn u ρ (QuotSpan a)

variable {u ρ} in
lemma mem_ribetCocycles {a : O} {c : G → d → QuotSpan a} :
    c ∈ ribetCocycles u ρ a ↔
      (∀ g h : G, c (g * h) = c g + ρ g • c h) ∧
      ∀ θ : G →₀ O,
        linearCombination O (fun (g : G) (x : X) ↦ u x g - 1) θ = 0 → linearCombination O c θ = 0 :=
  and_congr_left' mem_obeying_cocycleRelations

/-- For finite `X` and noetherian `O`, a cocycle `c : G → (O/a)^d` in `ribetCocycles u ρ a` extends
to an equivariant map on a submodule: for some `k` there is a subrepresentation `Y` of (families of
matrices) × `(O/a)^d`, with `g` acting by left multiplication with `(u x g)_x` and through `ρ`
(`actionRep`), whose points are determined by their first component and which contains
`((u x g - 1)_x + a ^ k • v, c g)` for all `g` and all families `v`.

This is a consequence of the Artin–Rees lemma for the principal ideal `(a)`: with `I` the span of
the families `(u x g - 1)_x`, the elements of `I` divisible by `a ^ k` lie in `a • I` for some
`k`. -/
lemma ribetCocycles.exists_graph_subrepresentation [Finite X] [IsNoetherianRing O] {a : O}
    {c : G → d → QuotSpan a} (hc : c ∈ ribetCocycles u ρ a) :
    ∃ (k : ℕ) (Y : Subrepresentation ((actionRep O (X → Matrix σ σ O) (MonoidHom.pi u)).prod
      (actionRep O (d → QuotSpan a) ρ))),
      Function.Injective (fun y : Y.toSubmodule ↦ y.val.fst) ∧
      ∀ (g : G) (v : X → Matrix σ σ O), ((fun x : X ↦ u x g - 1) + a ^ k • v, c g) ∈ Y := by
  -- `Y` is the graph of the map that sends `u g - 1` to `c g`, extended by zero to `a ^ (k + 1)`
  -- times everything. By Artin–Rees, for a suitable `k` the span of the `u g - 1` meets these
  -- multiples inside `a` times the span, where the map vanishes as `a` kills its values.
  let L : (G →₀ O) →ₗ[O] X → Matrix σ σ O := linearCombination O fun g x ↦ u x g - 1
  let C : (G →₀ O) →ₗ[O] d → QuotSpan a := linearCombination O c
  obtain ⟨h_coc, h_ker : ∀ θ : G →₀ O, L θ = 0 → C θ = 0⟩ := mem_ribetCocycles.1 hc
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ n ≥ k, a ^ n • (⊤ : Submodule O (X → Matrix σ σ O)) ⊓ L.range =
      a ^ (n - k) • (a ^ k • ⊤ ⊓ L.range) := by
    simpa only [span_singleton_pow, ideal_span_singleton_smul] using
      (span {a}).exists_pow_inf_eq_pow_smul L.range
  -- `N (θ, v) = (L θ + a ^ (k + 1) • v, C θ)`, and `Y` is its range
  let N : (G →₀ O) × (X → Matrix σ σ O) →ₗ[O] (X → Matrix σ σ O) × (d → QuotSpan a) :=
    (L.prod C).coprod (a ^ (k + 1) • inl O (X → Matrix σ σ O) (d → QuotSpan a))
  -- the action of `g` on the target of `N` is induced by a linear map `shift g` of the source
  let shift (g : G) : End O ((G →₀ O) × (X → Matrix σ σ O)) :=
    prodMap (lsum O fun h ↦ lsingle (g * h) - lsingle g) (mulLeft O fun x ↦ u x g)
  have h_shift (g : G) :
      ((actionRep O (X → Matrix σ σ O) (MonoidHom.pi u)).prod (actionRep O (d → QuotSpan a) ρ)) g
        ∘ₗ N = N ∘ₗ shift g := by
    -- both components are checked on the generators, by the cocycle rule and `mul_sub`
    ext <;> simp [N, L, C, shift, h_coc, mul_sub]
  refine ⟨k + 1, ⟨N.range, ?_⟩, ?_, fun g v ↦ ?_⟩
  · rintro g _ ⟨z, rfl⟩
    exact ⟨shift g z, (LinearMap.congr_fun (h_shift g) z).symm⟩
  · -- a point `N (θ, v)` of `Y` with first component zero is zero
    refine (injective_iff_map_eq_zero
      (domRestrict (fst O (X → Matrix σ σ O) (d → QuotSpan a)) N.range)).2 ?_
    rintro ⟨_, ⟨θ, v⟩, rfl⟩ (h_fst : (N (θ, v)).fst = 0)
    have hv : L θ = a ^ (k + 1) • -v := by simpa [N, add_eq_zero_iff_eq_neg] using h_fst
    -- by `hk`, `L θ = L (a • η)` for some `η`; so `C θ = a • C η = 0`
    have h_mem : L θ ∈ a ^ (k + 1) • (⊤ : Submodule O (X → Matrix σ σ O)) ⊓ L.range :=
      ⟨⟨-v, Submodule.mem_top, hv.symm⟩, L.mem_range_self θ⟩
    rw [hk (k + 1) k.le_succ] at h_mem
    obtain ⟨w, ⟨-, η, hw : L η = w⟩, hη : a ^ (k + 1 - k) • w = L θ⟩ := h_mem
    have h_aη : a • C η = 0 := funext fun i : d ↦ smul_quot_eq_zero_of_dvd dvd_rfl (C η i)
    have h_snd : C θ = 0 := by simpa [h_aη] using h_ker (a • η - θ) (by simp [← hη, hw])
    exact Subtype.ext (Prod.ext h_fst (by simpa [N] using h_snd))
  · exact ⟨(.single g 1, v), by simp [N, L, C]⟩

end Cocycles

/-- The index sets of the summands of a lift: `r` for the main summand, and one point for each of
the `t` characters, which are `1 × 1` summands. -/
def SummandCoordIndex (r : Type) {t : ℕ} : Option (Fin t) → Type
  | none => r
  | .some _ => Unit

/-- Each index set `SummandCoordIndex r i` is finite if `r` is. -/
instance {r : Type} [inst : Fintype r] {t : ℕ} :
    ∀ i : Option (Fin t), Fintype (SummandCoordIndex r i)
  | none => inst
  | .some _ => PUnit.fintype

/-- Each index set `SummandCoordIndex r i` has decidable equality if `r` has. -/
instance {r : Type} [inst : DecidableEq r] {t : ℕ} :
    ∀ i : Option (Fin t), DecidableEq (SummandCoordIndex r i)
  | none => inst
  | .some _ => instDecidableEqPUnit

variable {d : Type} [Fintype d] [DecidableEq d] {t ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E]
  [EmbeddedNumberField E] {O : CoeffRing ℓ} (T : Gal(Ω/E) →* Matrix d d O)

/-- The summands of a lift: `T` on the main summand, and on the summand of `e : Fin t` the Tate
twist `O(-e)`, the `e`-th power of the inverse cyclotomic character. -/
def summandRep : ∀ i : Option (Fin t), Gal(Ω/E) →* Matrix (SummandCoordIndex d i)
  (SummandCoordIndex d i) O
  | none => T
  | Option.some e => tateTwist ℓ E O e

end CocyclesAndSummands

/-!
## Crystalline conditions above ℓ as relations on cocycles, and crystalline colength

* `New.Selmer.localChart`: a chosen identification of the decomposition group at `v` with a subgroup
  of `Gal(ℚ̄_ℓ / ℚ_ℓ)`.

A relation is a finitely supported matrix-valued `f`, and `c` obeys it if `∑ γ, f γ • c γ = 0`.
`New.relationsOn Z` is the set of relations that hold on `Z`, `New.obeying R B` the module of
functions with values in `Bⁿ` that obey the relations `R`, and `New.relLength S T` the length of
`S / (S ⊓ T)`.
-/

section CrystallineConditions

variable (ℓ : ℕ) [ThePrime ℓ] {n : Type*} [Fintype n] [DecidableEq n]
  (E : Type) [Field E] [EmbeddedNumberField E] (v : placesDividing E ℓ) {O : CoeffRing ℓ}

/-- A chosen embedding Ω → ℚ̄_ℓ that induces the chosen place of Ω above v, together with the
homomorphism to Gal(ℚ̄_ℓ over ℚ_ℓ) from the decomposition group of that place that goes with it in
the sense of `New.GaloisRep.InducesPlace`. -/
instance localChart : GaloisRep.PadicPlaceEmbedding E (placeOver v.1) ℓ :=
  -- An embedding of `Ω` into `PadicAlgCl ℓ` induces the place, which lies above `ℓ`; it gives the
  -- open embedding of the decomposition group. Both chosen maps are read off the type of `loc`.
  have loc :=
    (exists_inducesPlace E _
      (exists_comap_intQpBar_eq
        (v.1.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.2 v.2)).choose_spec).choose_spec
  { isOpen_range := ⟨loc.2.1.2⟩, inducesPlace := loc, .. }

variable {ℓ E} (u : Gal(Ω/E) →* Matrix n n O)

/-- For g in Gal(ℚ̄_ℓ over ℚ_ℓ), the embedding of the coefficient ring O in ℂ_ℓ sending x to
g(x). -/
def coefficientEmbedding (O : CoeffRing ℓ) (g : Gp ℓ) : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] :=
  IsScalarTower.toAlgHom ℤ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]
    |>.comp (g.toAlgHom.restrictScalars ℤ_[ℓ])
    |>.comp O.val.val

/-- The O-module Z_f at v: crystalline cocycles (`New.Period.crysCocycles`) of the decomposition
group of the chosen place above v, with values in O^n acted on through u. -/
def crysCocyclesAt : Submodule O (decompGroup Gal(Ω/E) (placeOver v.val) → n → ↑O) :=
  Period.crysCocycles
    (actionRep O (n → ↑O) (u.comp (decompGroup Gal(Ω/E) (placeOver v.val)).subtype))

/-- The linear relations that hold on the crystalline cocycles `New.Selmer.crysCocyclesAt v u` for
some v above ℓ, extended by zero from the decomposition group to relations on functions on
Gal(Ω/E). -/
def crysRelations : Set (Gal(Ω/E) →₀ Matrix n n O) :=
  ⋃ v : placesDividing E ℓ, Finsupp.mapDomain Subtype.val '' relationsOn (crysCocyclesAt v u)

/-- The crystalline colength of the summand `u` modulo `ℓ ^ M`, with respect to a family `w` of
matrix representations of Gal(Ω/E): the length of the module of cocycles for `u` with values in
`(O/ℓ^M)^n` that obey every linear relation among the `(w x g - 1)_x` (`New.Selmer.ribetCocycles`),
modulo those that also obey the relations `New.Selmer.crysRelations u` of the crystalline cocycles
above `ℓ`. -/
abbrev crystallineColength {X σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : X → Gal(Ω/E) →* Matrix σ σ O) (M : ℕ) : ℕ∞ :=
  relLength (ribetCocycles w u (ℓ ^ M)) (obeying (crysRelations u) (QuotSpan ((ℓ : ↑O) ^ M)))

/-- Let `E` be a number field in the algebraic closure `Ω` of `ℚ`, `O` the ring of integers of a
finite Galois extension of `ℚ_ℓ` in `ℚ̄_ℓ`, and `u` a matrix
representation of `Gal(Ω/E)` over `O`. A function `c : Gal(Ω/E) → (O/a)^n` obeys the relations
`New.Selmer.crysRelations u` if and only if, for every place `v` of `E` above `ℓ`, its restriction
to the decomposition group of the chosen place over `v` obeys every linear relation
(`New.relationsOn`) that holds on the crystalline cocycles `New.Selmer.crysCocyclesAt v u`. -/
lemma obeying_crysRelations (u : Gal(Ω/E) →* Matrix n n O) {a : ↑O} :
    obeying (crysRelations u) (QuotSpan a) =
      ⨅ v : placesDividing E ℓ, (obeying (relationsOn (crysCocyclesAt v u)) (QuotSpan a)).comap
        (LinearMap.funLeft O (n → QuotSpan a) (↑)) := by
  ext c
  -- A relation pushed forward by `Finsupp.mapDomain` is evaluated on the restriction of `c`.
  simp [crysRelations, obeying, forall_comm (α := _ →₀ _), LinearMap.funLeft, Function.comp_def]

end CrystallineConditions

/-!
## Embeddings at a place above ℓ, local degree and Tate twists

`New.Selmer.IsCompletionGroup e j` says that `j` is an open embedding onto the elements that fix
`e E`.
-/

section LocalEmbeddings

open Period IsAlgClosed GaloisRep Set Algebra.IsAlgebraic Setoid QuotientGroup

variable {ℓ : ℕ} [ThePrime ℓ] {E Γ : Type _} [Field E] [Group Γ] [TopologicalSpace Γ]
  {e : E →+* PadicAlgCl ℓ} {j : Γ →* Gp ℓ}

/-- Every `ℤ_ℓ`-algebra map `O → ℂ_ℓ` is the restriction of an element of `Gp ℓ`, the Galois
group of `ℚ̄_ℓ` over `ℚ_ℓ`: it equals `coefficientEmbedding O g` for some `g`. -/
lemma coefficientEmbedding_surjective {O : CoeffRing ℓ} : (coefficientEmbedding O).Surjective := by
  intro γ
  -- Extend `γ` to an embedding `φ` of the algebraic extension `PadicAlgCl ℓ` of `O` in the
  -- algebraically closed field `ℂ_[ℓ]`; every such embedding comes from an element of `Gp ℓ`.
  let : Algebra O ℂ_[ℓ] := γ.toAlgebra
  have : Algebra.IsAlgebraic O (PadicAlgCl ℓ) := (isAlgebraic_iff_top ℤ_[ℓ] O).1 inferInstance
  have : Module.IsTorsionFree O ℂ_[ℓ] := (faithfulSMul_tower_top ℤ_[ℓ] O ℂ_[ℓ]).to_isTorsionFree
  let φ : PadicAlgCl ℓ →ₐ[O] ℂ_[ℓ] := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_gp_eq_algHom (φ.restrictScalars ℤ_[ℓ])
  refine ⟨g, AlgHom.ext fun x ↦ ?_⟩
  calc coefficientEmbedding O g x = φ x := (hg x).symm
    _ = γ x := φ.commutes x

/-- Let `emb` be an embedding `Ω → ℚ̄_ℓ` that induces the place `A` of `Ω`, with its map
`emb.toGp` from the decomposition group of `A` to `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`. An element `g` of this
group acts on `O` through the Tate twist `tateTwist ℓ E O c`, the `c`-th power of the inverse
cyclotomic character, as the power `-c` of the local cyclotomic character at `emb.toGp g`. -/
lemma tateTwist_smul [EmbeddedNumberField E] {O : CoeffRing ℓ} {A : ClosurePlace}
    {emb : PadicPlaceEmbedding E A ℓ} (c : ℕ) (g : decompGroup Gal(Ω/E) A) (x : Unit → ↑O) :
    tateTwist ℓ E O c g.val • x = cyclotomicGp (emb.toGp g) ^ (-c : ℤ) • x := by
  simp [funext_iff, emb.cyclotomicGp_eq_cyclotomicChar, tateTwist, cyclotomicInv, Units.smul_def,
    Algebra.smul_def]

variable [PadicIso ℓ]

/-- Let `j : Γ → Gp ℓ` be an open embedding whose image is the group of elements that fix `e E`
pointwise (`IsCompletionGroup e j`). Then `g` and `g'` give the same complex embedding
`ι⁻¹ ∘ g⁻¹ ∘ e` if and only if `g * g'⁻¹` is in the image of `j`. -/
lemma IsCompletionGroup.complexEmbeddingOf_eq_iff (hj : IsCompletionGroup e j) {g g' : Gp ℓ} :
    complexEmbeddingOf e g = complexEmbeddingOf e g' ↔ g * g'⁻¹ ∈ j.range := by
  have h_range : ∀ g : Gp ℓ, g ∈ j.range ↔ ∀ x : E, g (e x) = e x := hj.2
  -- the left side says that `g⁻¹` and `g'⁻¹` agree on `e E`, the right that `g * g'⁻¹` fixes it
  simp [complexEmbeddingOf, g.symm_apply_eq, eq_comm, RingHom.ext_iff, h_range]

/-- Let `j : Γ → Gp ℓ` be an open embedding whose image is the group of elements that fix `e E`
pointwise. The index of this image is the number of distinct complex embeddings
`complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`, for `g` in `Gp ℓ`. -/
lemma IsCompletionGroup.index_eq_card_range (hj : IsCompletionGroup e j) :
    j.range.index = Nat.card (range (complexEmbeddingOf e)) := by
  -- Two elements give the same embedding iff their inverses lie in one coset of `j.range`.
  have h_left (g g' : Gp ℓ) : leftRel j.range g g' ↔ ker (complexEmbeddingOf e) g⁻¹ g'⁻¹ := by
    simp [hj.complexEmbeddingOf_eq_iff, leftRel_eq]
  exact Nat.card_congr
    ((Quotient.congr (Equiv.inv (Gp ℓ)) h_left).trans
      (quotientKerEquivRange (complexEmbeddingOf e)))

/-- Let `E` be a number field in the algebraic closure `Ω` of `ℚ`, and `ι : ℂ ≃ ℚ̄_ℓ` the
isomorphism fixed by `PadicIso ℓ`. Let `v` and `w` be places of `E`
above the prime `ℓ`, and `e_v`, `e_w` the restrictions to `E` of the embeddings `Ω → ℚ̄_ℓ` of their
charts `localChart`. If `ι⁻¹ ∘ g⁻¹ ∘ e_v = ι⁻¹ ∘ g'⁻¹ ∘ e_w` for some `g` and `g'` in
`Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`, then `v = w`: a complex embedding determines its place above `ℓ`. -/
lemma eq_of_complexEmbeddingOf_localChart_eq [EmbeddedNumberField E] {v w : placesDividing E ℓ}
    {g g' : Gp ℓ}
    (h_eq : complexEmbeddingOf ((localChart ℓ E v).e.comp (algebraMap E Ω)) g =
      complexEmbeddingOf ((localChart ℓ E w).e.comp (algebraMap E Ω)) g') :
    v = w := by
  -- the valuation ring that the chart at a place pulls back lies over that place
  have h_over (v : placesDividing E ℓ) :
      IsPlaceOver ((intQpBar ℓ).comap (localChart ℓ E v).e) v.1 := by
    obtain ⟨⟨h_comap : (intQpBar ℓ).comap (localChart ℓ E v).e = placeOver v.1, -⟩, -⟩ :=
      (localChart ℓ E v).inducesPlace
    simpa only [h_comap] using FinPlace.isPlaceOver_placeOver v.1
  ext x
  -- `x` lies in the place exactly when its image has norm `< 1`, and `Gp ℓ` acts by isometries.
  have h_norm :
      ‖(ιℓ (complexEmbeddingOf ((localChart ℓ E v).e.comp (algebraMap E Ω)) g x) : ℂ_[ℓ])‖ < 1 ↔
      ‖(ιℓ (complexEmbeddingOf ((localChart ℓ E w).e.comp (algebraMap E Ω)) g' x) : ℂ_[ℓ])‖ <
        1 := by
    rw [h_eq]
  simpa [← h_over v x, ← h_over w x, comap_apply_lt_one_iff, complexEmbeddingOf, ← smul_coe_Cp]
    using h_norm

open scoped Classical in
/-- Let `E` be a number field in the algebraic closure `Ω` of `ℚ`, and `ι : ℂ ≃ ℚ̄_ℓ` the
isomorphism fixed by `PadicIso ℓ`. For each place `v` of `E` above the
prime `ℓ`, the chart `localChart ℓ E v` has an embedding `Ω → ℚ̄_ℓ` that induces a place above `v`.
Its restriction `e` to `E` gives the complex embeddings `complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`,
for `g` in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`. For distinct `v` these sets of embeddings are disjoint, so the
sums of `a` over them add up to at most the sum of `a` over all complex embeddings of `E`. -/
lemma sum_complexEmbeddingOf_le [EmbeddedNumberField E] (a : (E →+* ℂ) → ℕ) :
    ∑ v : placesDividing E ℓ,
        ∑ σ : E →+* ℂ with
          ∃ g : Gp ℓ, complexEmbeddingOf ((localChart ℓ E v).e.comp (algebraMap E Ω)) g = σ,
        a σ ≤
      ∑ σ : E →+* ℂ, a σ := by
  let R (v : placesDividing E ℓ) : Finset (E →+* ℂ) :=
    {σ : E →+* ℂ | ∃ g : Gp ℓ, complexEmbeddingOf ((localChart ℓ E v).e.comp
      (algebraMap E Ω)) g = σ}
  -- An embedding determines its place, so the sets for distinct places are disjoint.
  have h_disj : Set.PairwiseDisjoint (Finset.univ : Finset (placesDividing E ℓ)) R :=
    fun v _ w _ hvw ↦ Finset.disjoint_filter.2 fun σ _ ⟨g, hg⟩ ⟨g', hg'⟩ ↦
      hvw (eq_of_complexEmbeddingOf_localChart_eq (hg.trans hg'.symm))
  rw [← Finset.sum_biUnion h_disj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end LocalEmbeddings

end New.Selmer

/-- **Target 5(a) (`ERH.Target5_ramifiedPrimes_sign`, `prob:ram`(a), Roadmap §10.5) proved
unconditionally for every totally real number field `k`**: clause 1 (constant CM sign at
`ℓ ∣ d_k`) follows from `discrRad k ∣ P.q₀ ∣ P.q₁ s` and `cmSign_eq_of_dvd_mul_one_sub`;
clause 2 (existence of large `bPlaces` in `row(P.basePlace)` sparse along `c ↦ ℓ c`) follows
directly from `New.Parameters.exists_isSparse`. -/
theorem ERH.target5_ramifiedPrimes_sign (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : ERH.Target5_ramifiedPrimes_sign k := by
  refine ⟨?_, ?_⟩
  · intro P s bPlaces hb_row _ ℓ hp _ hℓ_discr e g g' _ hg hg'
    have hℓ_q₁ : ℓ ∣ P.q₁ s :=
      (((New.prime_dvd_discrRad_iff k hp.out).2 hℓ_discr).trans P.discrRad_dvd_q₀).mul_right _
    have h_two_sub : (2 * (P.betaFInE s : P.E s) - 1) = P.rEInt s := by
      have h : (2 * P.betaFInE s - 1 : NumberField.RingOfIntegers (P.E s)) = P.rEInt s := by
        simp [New.Parameters.rEInt, New.Parameters.rFInt, New.Parameters.betaFInE, map_ofNat]
      have h' := congrArg (algebraMap (NumberField.RingOfIntegers (P.E s)) (P.E s)) h
      rw [map_sub, map_mul, map_ofNat, map_one] at h'
      exact h'
    have hg_c : NumberField.InfinitePlace.mk (New.Selmer.complexEmbeddingOf e g) ∈ bPlaces := hg
    have hg'_c : NumberField.InfinitePlace.mk (New.Selmer.complexEmbeddingOf e g') ∈ bPlaces := hg'
    have h_sign := New.Selmer.cmSign_eq_of_dvd_mul_one_sub (e := e) (g := g) (g' := g')
      (β := P.betaFInE s)
      (by rw [h_two_sub]; exact congrArg Subtype.val (P.star_rEInt (s := s)))
      (by
        rw [h_two_sub, P.coe_rEInt, P.phi_rE, P.phi_rE, hb_row _ hg_c, hb_row _ hg'_c])
      (P.dvd_betaFInE_mul_one_sub_of_dvd_q₁ hp.out hℓ_q₁)
    simp only [New.Selmer.cmSign] at h_sign
    split_ifs at h_sign with h1 h2 h2
    · exact iff_of_true h1 h2
    · exact absurd h_sign (by decide)
    · exact absurd h_sign (by decide)
    · exact iff_of_false h1 h2
  · intro P s n L W hn hW h_lower h_upper h_room h_count hL
    obtain ⟨T, h_row, h_cls, h_card, h_sparse⟩ :=
      P.exists_isSparse hn hW h_lower h_upper (by simpa [Nat.cast_mul] using h_room) h_count hL
    exact ⟨T, h_row, h_cls, h_card, fun ℓ hℓ _ hℓL ↦ h_sparse ℓ hℓ hℓL⟩

/-- **Target 5(c) (`ERH.Target5_ramifiedPrimes_crystalline`, `prob:ram`(c), Roadmap §10.5) proved
unconditionally for every totally real number field `k`** in one line from
`New.GaloisRep.sphericalCompat_std` (`Lib/GaloisRep/Main/AllRanks.lean:467`) and the unconditional
`New.Parameters.instWeilDataE` (`New/Derivatives/Field/WeilData.lean`). -/
theorem ERH.target5_ramifiedPrimes_crystalline (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : ERH.Target5_ramifiedPrimes_crystalline k :=
  fun _ _ _ _ _ _ _ _ _ _ w _ ↦ New.GaloisRep.sphericalCompat_std w

section Target5Unit

open NumberField IsCyclotomicExtension ZMod PadicInt Subgroup Filter

private lemma dvd_prime_pow_of_not_dvd_succ {ℓ : ℕ} [Fact ℓ.Prime] {x : ℤ_[ℓ]} {h : ℕ}
    (hx : ¬(ℓ : ℤ_[ℓ]) ^ (h + 1) ∣ x) : x ∣ (ℓ : ℤ_[ℓ]) ^ h := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
  have hval : x.valuation ≤ h := by
    by_contra hgt
    push Not at hgt
    have hspec := PadicInt.unitCoeff_spec hx0
    have hdvd : (ℓ : ℤ_[ℓ]) ^ (h + 1) ∣ (ℓ : ℤ_[ℓ]) ^ x.valuation := pow_dvd_pow _ hgt
    exact hx (hdvd.trans ⟨(PadicInt.unitCoeff hx0 : ℤ_[ℓ]), by simpa [mul_comm] using hspec⟩)
  refine ⟨(PadicInt.unitCoeff hx0)⁻¹.val * (ℓ : ℤ_[ℓ]) ^ (h - x.valuation), ?_⟩
  calc
    (ℓ : ℤ_[ℓ]) ^ h = (ℓ : ℤ_[ℓ]) ^ x.valuation * (ℓ : ℤ_[ℓ]) ^ (h - x.valuation) := by
      rw [← pow_add, Nat.add_sub_of_le hval]
    _ = ((PadicInt.unitCoeff hx0 : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ x.valuation) *
        ((PadicInt.unitCoeff hx0)⁻¹.val * (ℓ : ℤ_[ℓ]) ^ (h - x.valuation)) := by
      rw [mul_comm (PadicInt.unitCoeff hx0 : ℤ_[ℓ]), mul_assoc,
        ← mul_assoc (PadicInt.unitCoeff hx0 : ℤ_[ℓ]), ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_mul]
    _ = x * ((PadicInt.unitCoeff hx0)⁻¹.val * (ℓ : ℤ_[ℓ]) ^ (h - x.valuation)) := by
      rw [← PadicInt.unitCoeff_spec hx0]

private lemma one_add_pow_expand (x n : ℕ) (hn : 1 ≤ n) :
    (1 + x) ^ n = 1 + x * n + ∑ j ∈ Finset.Icc 2 n, x ^ j * n.choose j := by
  rw [add_comm, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_id]
  have h1 : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [h1, Finset.sum_insert (by simp)]
  simp only [Nat.zero_add, pow_one, Nat.choose_one_right]
  have h_shift : ∑ j ∈ Finset.Icc 1 (n - 1), x ^ (j + 1) * n.choose (j + 1) =
      ∑ j ∈ Finset.Icc 2 n, x ^ j * n.choose j := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro _ _ _ _ h; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro j _; rfl
  rw [h_shift]
  ring

private lemma one_add_prime_pow_step {ℓ : ℕ} (hp : ℓ.Prime) {k c : ℕ}
    (hk : 1 ≤ k) (hk2 : ℓ = 2 → 2 ≤ k) (hc : ¬ℓ ∣ c) :
    ∃ c' : ℕ, ¬ℓ ∣ c' ∧ (1 + ℓ ^ k * c) ^ ℓ = 1 + ℓ ^ (k + 1) * c' := by
  have h_expand : (1 + ℓ ^ k * c) ^ ℓ =
      1 + ℓ ^ (k + 1) * c + ∑ j ∈ Finset.Icc 2 ℓ, (ℓ ^ k * c) ^ j * ℓ.choose j := by
    rw [one_add_pow_expand (ℓ ^ k * c) ℓ hp.one_le,
      show ℓ ^ k * c * ℓ = ℓ ^ (k + 1) * c by rw [pow_succ]; ring]
  have h_tail : ℓ ^ (k + 2) ∣ ∑ j ∈ Finset.Icc 2 ℓ, (ℓ ^ k * c) ^ j * ℓ.choose j := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    by_cases hjℓ : j = ℓ
    · rw [hjℓ]
      have h_exp : k + 2 ≤ ℓ * k := by
        rcases eq_or_ne ℓ 2 with rfl | h2
        · have := hk2 rfl; omega
        · have h3 : 3 ≤ ℓ := by have := hp.two_le; omega
          nlinarith
      calc ℓ ^ (k + 2) ∣ ℓ ^ (ℓ * k) := pow_dvd_pow ℓ h_exp
        _ = (ℓ ^ k) ^ ℓ := by rw [← pow_mul, mul_comm]
        _ ∣ (ℓ ^ k) ^ ℓ * c ^ ℓ * ℓ.choose ℓ :=
            (dvd_mul_right _ _).trans (dvd_mul_right _ _)
        _ = (ℓ ^ k * c) ^ ℓ * ℓ.choose ℓ := by rw [mul_pow]
    · have h_choose : ℓ ∣ ℓ.choose j := hp.dvd_choose_self (by omega) (by omega)
      have h_exp : k + 1 ≤ j * k := by nlinarith
      have h_pow : ℓ ^ (k + 1) ∣ (ℓ ^ k * c) ^ j := by
        rw [mul_pow, ← pow_mul]
        exact (pow_dvd_pow ℓ (by simpa [mul_comm] using h_exp)).trans (dvd_mul_right _ _)
      simpa [pow_succ] using mul_dvd_mul h_pow h_choose
  obtain ⟨d, hd⟩ := h_tail
  refine ⟨c + ℓ * d, fun h_div ↦ hc ((Nat.dvd_add_left (dvd_mul_right ℓ d)).1 h_div), ?_⟩
  rw [h_expand, hd, show ℓ ^ (k + 2) = ℓ ^ (k + 1) * ℓ by rw [pow_succ]]
  ring

private lemma not_prime_pow_dvd_one_add_pow_sub_one {ℓ : ℕ} (hp : ℓ.Prime) {s : ℕ}
    (hs : 1 ≤ s) (hs2 : ℓ = 2 → 2 ≤ s) {a : ℕ} (ha : a ≠ 0) :
    ¬ℓ ^ (s + a.factorization ℓ + 1) ∣ (1 + ℓ ^ s) ^ a - 1 := by
  set v : ℕ := a.factorization ℓ
  have h_pow_v : ∀ n : ℕ, ∃ c : ℕ, ¬ℓ ∣ c ∧ (1 + ℓ ^ s) ^ (ℓ ^ n) = 1 + ℓ ^ (s + n) * c := by
    intro n
    induction n with
    | zero => exact ⟨1, hp.not_dvd_one, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc, h_eq⟩ := ih
      rw [pow_succ, pow_mul, h_eq]
      obtain ⟨c', hc', h_step⟩ :=
        one_add_prime_pow_step hp (k := s + n) (by omega) (fun h2 ↦ by have := hs2 h2; omega) hc
      exact ⟨c', hc', by simpa [Nat.add_assoc] using h_step⟩
  obtain ⟨c, hc, hv_eq⟩ := h_pow_v v
  set m : ℕ := a / ℓ ^ v
  have hm_mul : ℓ ^ v * m = a := Nat.mul_div_cancel' (Nat.ordProj_dvd a ℓ)
  have hm_not_dvd : ¬ℓ ∣ m := by
    intro h_div
    have hdvd : ℓ ^ (v + 1) ∣ a := by
      rw [← hm_mul, pow_succ]
      exact mul_dvd_mul_left (ℓ ^ v) h_div
    have hle := (hp.pow_dvd_iff_le_factorization ha).1 hdvd
    omega
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hm_not_dvd (by simp [h0])
  set k : ℕ := s + v
  have h_expand_m : (1 + ℓ ^ k * c) ^ m =
      1 + ℓ ^ k * (m * c) + ∑ j ∈ Finset.Icc 2 m, (ℓ ^ k * c) ^ j * m.choose j := by
    rw [one_add_pow_expand (ℓ ^ k * c) m hm_pos]
    ring
  have h_tail_m : ℓ ^ (k + 1) ∣ ∑ j ∈ Finset.Icc 2 m, (ℓ ^ k * c) ^ j * m.choose j := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have hk_pos : 1 ≤ k := by omega
    have h_exp : k + 1 ≤ j * k := by nlinarith
    rw [mul_pow, ← pow_mul]
    exact (pow_dvd_pow ℓ (by simpa [mul_comm] using h_exp)).trans
      ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  obtain ⟨d, hd⟩ := h_tail_m
  have h_val : (1 + ℓ ^ s) ^ a - 1 = ℓ ^ k * (m * c + ℓ * d) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega)), ← hm_mul, pow_mul, hv_eq,
      h_expand_m, hd, show ℓ ^ (k + 1) = ℓ ^ k * ℓ by rw [pow_succ]]
    ring
  rw [h_val, show ℓ ^ (k + 1) = ℓ ^ k * ℓ by rw [pow_succ]]
  intro h_dvd
  have h_ℓ_dvd : ℓ ∣ m * c + ℓ * d :=
    (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).1 h_dvd
  have h_mc : ℓ ∣ m * c := (Nat.dvd_add_left (dvd_mul_right ℓ d)).1 h_ℓ_dvd
  exact (hp.dvd_mul.1 h_mc).elim hm_not_dvd hc

private def crtUnits {m n : ℕ} (hcop : m.Coprime n) :
    (ZMod m)ˣ × (ZMod n)ˣ ≃* (ZMod (m * n))ˣ :=
  MulEquiv.prodUnits.symm.trans (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).symm

private lemma crtUnits_unitsMap_fst {m n : ℕ} (hcop : m.Coprime n) (u : (ZMod m)ˣ) (v : (ZMod n)ˣ) :
    ZMod.unitsMap (dvd_mul_right m n) (crtUnits hcop (u, v)) = u := by
  ext
  have hval : ((crtUnits hcop (u, v) : (ZMod (m * n))ˣ).val) =
      (ZMod.chineseRemainder hcop).symm (u.val, v.val) := rfl
  rw [ZMod.unitsMap_val, hval]
  have h := congrArg Prod.fst ((ZMod.chineseRemainder hcop).apply_symm_apply (u.val, v.val))
  simpa [ZMod.chineseRemainder] using h

private lemma crtUnits_unitsMap_snd {m n : ℕ} (hcop : m.Coprime n) (u : (ZMod m)ˣ) (v : (ZMod n)ˣ) :
    ZMod.unitsMap (dvd_mul_left n m) (crtUnits hcop (u, v)) = v := by
  ext
  have hval : ((crtUnits hcop (u, v) : (ZMod (m * n))ˣ).val) =
      (ZMod.chineseRemainder hcop).symm (u.val, v.val) := rfl
  rw [ZMod.unitsMap_val, hval]
  have h := congrArg Prod.snd ((ZMod.chineseRemainder hcop).apply_symm_apply (u.val, v.val))
  simpa [ZMod.chineseRemainder] using h

private lemma unitsMap_comp_apply {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (x : (ZMod c)ˣ) :
    ZMod.unitsMap (hab.trans hbc) x = ZMod.unitsMap hab (ZMod.unitsMap hbc x) := by
  ext
  change ZMod.castHom (hab.trans hbc) (ZMod a) x.val =
    ((ZMod.castHom hab (ZMod a)).comp (ZMod.castHom hbc (ZMod b))) x.val
  rw [ZMod.castHom_comp]

private lemma cyclotomicCharMod_unitsMap_of_dvd {K : Type*} [Field K] [Algebra K New.Ω]
    {M N : ℕ} [NeZero M] [NeZero N] (h_dvd : M ∣ N) (g : Gal(New.Ω / K)) :
    ZMod.unitsMap h_dvd (New.cyclotomicCharMod New.Ω N g) = New.cyclotomicCharMod New.Ω M g := by
  ext
  change ZMod.castHom h_dvd (ZMod M) (New.cyclotomicCharMod New.Ω N g).val =
    (New.cyclotomicCharMod New.Ω M g).val
  let a : ℕ := (New.cyclotomicCharMod New.Ω N g).val.val
  have ha : (New.cyclotomicCharMod New.Ω N g).val = (a : ZMod N) := by simp [a]
  have hM : (New.cyclotomicCharMod New.Ω M g).val = (a : ZMod M) :=
    New.cyclotomicCharMod_eq_of_dvd h_dvd ha
  rw [ha, hM, map_natCast]

private lemma exists_crt_units_finset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (u : ∀ p ∈ S, (ZMod (p ^ e p))ˣ) :
    ∃ v : (ZMod (∏ p ∈ S, p ^ e p))ˣ,
      ∀ p (hp : p ∈ S),
        ZMod.unitsMap (Finset.dvd_prod_of_mem (fun q ↦ q ^ e q) hp) v = u p hp := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ hp ↦ absurd hp (Finset.notMem_empty _)⟩
  | @insert p S hpS ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨vS, hvS⟩ := ih hS' (fun q hq ↦ u q (Finset.mem_insert_of_mem hq))
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p S)
    have hcop : (p ^ e p).Coprime (∏ q ∈ S, q ^ e q) :=
      Nat.Coprime.prod_right fun q hq ↦
        ((Nat.coprime_primes hp_prime (hS' q hq)).2 fun h ↦ hpS (h ▸ hq)).pow _ _
    let v0 : (ZMod (p ^ e p * ∏ q ∈ S, q ^ e q))ˣ :=
      crtUnits hcop (u p (Finset.mem_insert_self p S), vS)
    have hprod : ∏ q ∈ insert p S, q ^ e q = p ^ e p * ∏ q ∈ S, q ^ e q :=
      Finset.prod_insert hpS
    let v : (ZMod (∏ q ∈ insert p S, q ^ e q))ˣ :=
      (Units.mapEquiv (ZMod.ringEquivCongr hprod).toMulEquiv).symm v0
    have hv_cast : ∀ {d : ℕ} (hd : d ∣ p ^ e p * ∏ q ∈ S, q ^ e q),
        ZMod.unitsMap (hprod ▸ hd) v = ZMod.unitsMap hd v0 := by
      intro d hd
      have : NeZero (p ^ e p * ∏ q ∈ S, q ^ e q) :=
        ⟨mul_ne_zero (pow_ne_zero _ hp_prime.ne_zero)
          (Finset.prod_ne_zero_iff.2 fun q hq ↦ pow_ne_zero _ (hS' q hq).ne_zero)⟩
      ext
      change ZMod.castHom (hprod ▸ hd) (ZMod d) ((ZMod.ringEquivCongr hprod).symm v0.val) =
        ZMod.castHom hd (ZMod d) v0.val
      have hv0 : v0.val = (v0.val.val : ZMod (p ^ e p * ∏ q ∈ S, q ^ e q)) :=
        (ZMod.natCast_zmod_val v0.val).symm
      have h_eq : (ZMod.ringEquivCongr hprod).symm v0.val =
          (v0.val.val : ZMod (∏ q ∈ insert p S, q ^ e q)) := by
        apply (ZMod.ringEquivCongr hprod).injective
        rw [RingEquiv.apply_symm_apply, map_natCast, ZMod.natCast_zmod_val]
      rw [h_eq, map_natCast]
      conv_rhs => rw [hv0]
      rw [map_natCast]
    refine ⟨v, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hqS
    · exact (hv_cast (dvd_mul_right (q ^ e q) _)).trans (crtUnits_unitsMap_fst hcop _ _)
    · have hq_dvd : q ^ e q ∣ p ^ e p * ∏ r ∈ S, r ^ e r :=
        (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) hqS).trans (dvd_mul_left _ _)
      rw [hv_cast hq_dvd,
        unitsMap_comp_apply (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) hqS) (dvd_mul_left _ _) v0,
        crtUnits_unitsMap_snd hcop, hvS q hqS]

private lemma four_dvd_cyclotomicChar_sub_one_of_fix {E : Type} [Field E] [New.EmbeddedNumberField E]
    {q₁ : ℕ} [NeZero q₁] (h4 : 4 ∣ q₁)
    (h_fix : ∀ g : Gal(New.Ω / E), New.cyclotomicCharMod New.Ω q₁ g = 1)
    (ℓ : ℕ) [hp : New.ThePrime ℓ] (g : Gal(New.Ω / E)) :
    (4 : ℤ_[ℓ]) ∣ (New.cyclotomicChar New.Ω ℓ g).val - 1 := by
  rcases eq_or_ne ℓ 2 with rfl | h2
  · have h4' : 2 ^ 2 ∣ q₁ := by simpa using h4
    have h4_one : New.cyclotomicCharMod New.Ω (2 ^ 2) g = 1 :=
      New.cyclotomicCharMod_eq_one_of_dvd h4' (h_fix g)
    have h_dvd := (New.pow_dvd_cyclotomicChar_sub_iff (σ := g) (l := 2) (q := 1) 2).2
      (by rw [h4_one]; simp)
    have h4_eq : (4 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 2 := by norm_num
    rwa [h4_eq]
  · have hcop : ¬ℓ ∣ 4 := fun hdvd ↦ h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      (hp.out.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by simpa using hdvd)))
    have hunit : IsUnit (4 : ℤ_[ℓ]) :=
      PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 hcop))
    exact hunit.dvd

private lemma exists_simultaneous_isGeneratorModKer_general {E : Type} [Field E]
    [New.EmbeddedNumberField E] {q₁ d : ℕ} [NeZero q₁] [NeZero d] (h4 : 4 ∣ q₁)
    (hd : d = 1 ∨ (d.Prime ∧ d ≠ 2))
    (h_fix : ∀ g : Gal(New.Ω / E), New.cyclotomicCharMod New.Ω q₁ g = 1)
    (h_surj : ∀ (N : ℕ) [NeZero N] (hN : q₁ * d ∣ N) (u : (ZMod N)ˣ),
      ZMod.unitsMap hN u = 1 → ∃ g : Gal(New.Ω / E), New.cyclotomicCharMod New.Ω N g = u) :
    ∃ γ : Gal(New.Ω / E),
      ∀ (ℓ : ℕ) [New.ThePrime ℓ], (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer γ := by
  classical
  set q : ℕ := q₁ * d with hq_def
  have hq_ne : NeZero q := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let μ (ℓ : ℕ) [Fact ℓ.Prime] : Gal(New.Ω / E) →* ℤ_[ℓ]ˣ :=
    if ℓ = 2 then (New.cyclotomicChar New.Ω ℓ) ^ 2 else New.cyclotomicChar New.Ω ℓ
  have hμ_cyc (ℓ : ℕ) [hp : Fact ℓ.Prime] (m : ℕ) :
      IsCyclic ((Units.map
        (toZModPow (m + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (m + 2))).toMonoidHom).comp (μ ℓ)).range := by
    by_cases h2 : ℓ = 2
    · subst h2
      have hμ2 : μ 2 = (New.cyclotomicChar New.Ω 2) ^ 2 := by simp [μ]
      rw [hμ2]
      have h_five : Nat.Coprime 5 (2 ^ (m + 2)) := (by decide : Nat.Coprime 5 2).pow_right (m + 2)
      refine isCyclic_of_le (H' := zpowers (unitOfCoprime 5 h_five)) ?_
      rintro _ ⟨g, rfl⟩
      simp [sq_mem_of_index_two (ZMod.index_zpowers_unitOfCoprime_five m h_five)]
    · have hμ_eq : μ ℓ = New.cyclotomicChar New.Ω ℓ := by
        simp [μ, ite_eq_right_iff.2 fun h ↦ absurd h h2]
      rw [hμ_eq]
      have : IsCyclic (ZMod (ℓ ^ (m + 2)))ˣ := isCyclic_units_of_prime_pow ℓ hp.out h2 (m + 2)
      infer_instance
  have hμ_cont (ℓ : ℕ) [Fact ℓ.Prime] : Continuous (μ ℓ) := by
    by_cases h2 : ℓ = 2
    · subst h2
      have hμ2 : μ 2 = (New.cyclotomicChar New.Ω 2) ^ 2 := by simp [μ]
      rw [hμ2]
      exact (New.continuous_cyclotomicChar (Ω := New.Ω) (K := E) 2).pow 2
    · have hμ_eq : μ ℓ = New.cyclotomicChar New.Ω ℓ := by
        simp [μ, ite_eq_right_iff.2 fun h ↦ absurd h h2]
      rw [hμ_eq]
      exact New.continuous_cyclotomicChar (Ω := New.Ω) (K := E) ℓ
  have hμ_ker (ℓ : ℕ) [Fact ℓ.Prime] : (μ ℓ).ker ≤ (New.cyclotomicChar New.Ω ℓ).ker := by
    have : New.ThePrime ℓ := ⟨⟩
    by_cases h2 : ℓ = 2
    · subst h2
      have hμ2 : μ 2 = (New.cyclotomicChar New.Ω 2) ^ 2 := by simp [μ]
      rw [hμ2]
      intro g hg
      simp only [MonoidHom.mem_ker, MonoidHom.pow_apply] at hg ⊢
      have h_sq : (New.cyclotomicChar New.Ω 2 g).val ^ 2 = 1 := by
        simpa [← Units.val_pow_eq_pow_val] using hg
      have h_not_four : ¬(4 : ℤ_[2]) ∣ -1 - 1 :=
        mod_cast (PadicInt.pow_p_dvd_int_iff (p := 2) 2 (-2)).not.mpr (by norm_num)
      have h_ne : (New.cyclotomicChar New.Ω 2 g).val ≠ -1 := fun h ↦
        h_not_four (by simpa only [h] using four_dvd_cyclotomicChar_sub_one_of_fix h4 h_fix 2 g)
      exact Units.val_eq_one.mp ((sq_eq_one_iff.mp h_sq).resolve_right h_ne)
    · have hμ_eq : μ ℓ = New.cyclotomicChar New.Ω ℓ := by
        simp [μ, ite_eq_right_iff.2 fun h ↦ absurd h h2]
      rw [hμ_eq]
  have h_exists_γm (m : ℕ) :
      ∃ γm : Gal(New.Ω / E), ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≤ m →
        ∀ g : Gal(New.Ω / E), ∃ n : ℤ,
          (Units.map (toZModPow (m + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (m + 2))).toMonoidHom) (μ ℓ γm) ^ n =
            (Units.map (toZModPow (m + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (m + 2))).toMonoidHom) (μ ℓ g) := by
    have h_gen (ℓ : ℕ) [Fact ℓ.Prime] :
        ∃ gℓ : Gal(New.Ω / E), ∀ g : Gal(New.Ω / E), ∃ n : ℤ,
          (Units.map (toZModPow (m + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (m + 2))).toMonoidHom) (μ ℓ gℓ) ^ n =
            (Units.map (toZModPow (m + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (m + 2))).toMonoidHom) (μ ℓ g) := by
      obtain ⟨⟨_, gℓ, rfl⟩, hgℓ⟩ := (hμ_cyc ℓ m).exists_generator
      exact ⟨gℓ, fun g ↦ (mem_zpowers_iff.mp (hgℓ ⟨_, g, rfl⟩)).imp fun n hn ↦ Subtype.ext_iff.mp hn⟩
    have h_gd : ∃ gd : Gal(New.Ω / E), ∀ [Fact d.Prime] (g : Gal(New.Ω / E)), ∃ n : ℤ,
        (Units.map (toZModPow (m + 2) : ℤ_[d] →+* ZMod (d ^ (m + 2))).toMonoidHom) (μ d gd) ^ n =
          (Units.map (toZModPow (m + 2) : ℤ_[d] →+* ZMod (d ^ (m + 2))).toMonoidHom) (μ d g) := by
      rcases hd with rfl | ⟨hd_prime, -⟩
      · exact ⟨1, fun [Fact (Nat.Prime 1)] _ ↦ absurd (Fact.out : Nat.Prime 1) Nat.not_prime_one⟩
      · have : Fact d.Prime := ⟨hd_prime⟩
        obtain ⟨gd, hgd⟩ := h_gen d
        exact ⟨gd, fun [_] g ↦ hgd g⟩
    obtain ⟨gd, hgd⟩ := h_gd
    let S : Finset ℕ := q.primeFactors ∪ (Finset.range (m + 1)).filter Nat.Prime
    have hS : ∀ p ∈ S, p.Prime := by
      intro p hp
      rcases Finset.mem_union.1 hp with hp1 | hp2
      · exact Nat.prime_of_mem_primeFactors hp1
      · exact (Finset.mem_filter.1 hp2).2
    let e (p : ℕ) : ℕ := max (q.factorization p) (m + 2)
    let N : ℕ := ∏ p ∈ S, p ^ e p
    have hN_pos : 0 < N := Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _
    have : NeZero N := ⟨hN_pos.ne'⟩
    have hq_prod : ∏ p ∈ q.primeFactors, p ^ q.factorization p = q := by
      have h1 : (q.factorization.prod fun p k ↦ p ^ k).factorization = q.factorization :=
        Nat.factorization_prod_pow_eq_self fun p hp ↦
          Nat.prime_of_mem_primeFactors (Nat.support_factorization q ▸ hp)
      have hne : q.factorization.prod (fun p k ↦ p ^ k) ≠ 0 := by
        rw [Finsupp.prod, Nat.support_factorization]
        exact Finset.prod_ne_zero_iff.2 fun p hp ↦
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.factorization_inj hne hq_ne.out h1
    have hqN : q ∣ N := by
      rw [← hq_prod]
      refine dvd_trans ?_
        (Finset.prod_dvd_prod_of_subset q.primeFactors S (fun p ↦ p ^ e p) Finset.subset_union_left)
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow p (le_max_left _ _)
    let u (p : ℕ) (hp : p ∈ S) : (ZMod (p ^ e p))ˣ :=
      if h : p ≤ m ∧ p ≠ d then
        let _ : Fact p.Prime := ⟨hS p hp⟩
        New.cyclotomicCharMod New.Ω (p ^ e p) ((h_gen p).choose * gd⁻¹)
      else 1
    obtain ⟨v, hv⟩ := exists_crt_units_finset S hS e u
    have hv_q : ZMod.unitsMap hqN v = 1 := by
      ext
      change ZMod.castHom hqN (ZMod q) v.val = 1
      have h_mod : ∀ p ∈ q.primeFactors,
          (v.val.val : ℕ) ≡ 1 [MOD p ^ (q.factorization p)] := by
        intro p hp
        have hpS : p ∈ S := Finset.mem_union_left _ hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have : Fact p.Prime := ⟨hp_prime⟩
        have hpe : p ^ q.factorization p ∣ p ^ e p := pow_dvd_pow p (le_max_left _ _)
        have hv_p := hv p hpS
        have hu_p : ZMod.unitsMap hpe (u p hpS) = 1 := by
          dsimp only [u]
          split_ifs with h
          · obtain ⟨_, hpd⟩ := h
            have hdvd_q₁ : p ^ q.factorization p ∣ q₁ := by
              have hpq : p ^ q.factorization p ∣ q₁ * d := Nat.ordProj_dvd q p
              have hcop : (p ^ q.factorization p).Coprime d := by
                rcases hd with rfl | ⟨hd_prime, -⟩
                · exact Nat.coprime_one_right _
                · exact ((Nat.coprime_primes hp_prime hd_prime).2 hpd).pow_left _
              exact hcop.dvd_of_dvd_mul_right hpq
            have hfix_mul : New.cyclotomicCharMod New.Ω q₁ ((h_gen p).choose * gd⁻¹) = 1 := by
              rw [map_mul, map_inv, h_fix, h_fix, inv_one, mul_one]
            rw [cyclotomicCharMod_unitsMap_of_dvd hpe]
            exact New.cyclotomicCharMod_eq_one_of_dvd hdvd_q₁ hfix_mul
          · simp
        have hdvd_N : p ^ q.factorization p ∣ N :=
          hpe.trans (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) hpS)
        have h_cast : ZMod.unitsMap hdvd_N v = 1 := by
          rw [unitsMap_comp_apply hpe (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) hpS) v, hv_p, hu_p]
        have h_eq : (v.val.val : ZMod (p ^ q.factorization p)) = 1 := by
          have h1 : ZMod.castHom hdvd_N (ZMod (p ^ q.factorization p)) v.val = 1 :=
            congrArg Units.val h_cast
          have hv_eq : v.val = (v.val.val : ZMod N) := (ZMod.natCast_zmod_val v.val).symm
          rw [hv_eq, map_natCast] at h1
          exact h1
        exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using h_eq)
      have h_all : (v.val.val : ℕ) ≡ 1 [MOD q] := by
        rw [← hq_prod]
        have h_int : ((∏ p ∈ q.primeFactors, p ^ q.factorization p : ℕ) : ℤ) ∣
            (v.val.val : ℤ) - 1 := by
          rw [Nat.cast_prod]
          refine Finset.prod_dvd_of_coprime ?_ fun p hp ↦ ?_
          · intro p hp r hr hpr
            exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
              (Nat.prime_of_mem_primeFactors hr)).2 hpr).pow _ _).isCoprime
          · exact Int.ModEq.dvd (Int.natCast_modEq_iff.2 (h_mod p hp)).symm
        exact Int.natCast_modEq_iff.1 (Int.modEq_iff_dvd.2 (by simpa using h_int)).symm
      have hv_eq : v.val = (v.val.val : ZMod N) := (ZMod.natCast_zmod_val v.val).symm
      rw [hv_eq, map_natCast]
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 h_all
    obtain ⟨hm, hhm⟩ := h_surj N hqN v hv_q
    refine ⟨hm * gd, fun ℓ hp hℓm ↦ ?_⟩
    have hℓS : ℓ ∈ S := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp.out⟩)
    have hℓ_dvd_e : ℓ ^ (m + 2) ∣ ℓ ^ e ℓ := pow_dvd_pow ℓ (le_max_right _ _)
    have h_hm_ℓ : New.cyclotomicCharMod New.Ω (ℓ ^ (m + 2)) hm =
        ZMod.unitsMap hℓ_dvd_e (u ℓ hℓS) := by
      have h_N_e : New.cyclotomicCharMod New.Ω (ℓ ^ e ℓ) hm = u ℓ hℓS := by
        rw [← cyclotomicCharMod_unitsMap_of_dvd (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) hℓS) hm,
          hhm, hv ℓ hℓS]
      rw [← cyclotomicCharMod_unitsMap_of_dvd hℓ_dvd_e hm, h_N_e]
    by_cases hℓd : ℓ = d
    · subst hℓd
      have hu_d : u ℓ hℓS = 1 := by simp [u]
      have h_eq : New.cyclotomicCharMod New.Ω (ℓ ^ (m + 2)) (hm * gd) =
          New.cyclotomicCharMod New.Ω (ℓ ^ (m + 2)) gd := by
        rw [map_mul, h_hm_ℓ, hu_d, map_one, one_mul]
      have h_mu_eq :
          (Units.map (toZModPow (m + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (m + 2))).toMonoidHom)
            (μ ℓ (hm * gd)) =
          (Units.map (toZModPow (m + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (m + 2))).toMonoidHom)
            (μ ℓ gd) := by
        have hd_ne2 : ℓ ≠ 2 := by
          rcases hd with h1 | ⟨-, hne2⟩
          · exact absurd (h1 ▸ hp.out) Nat.not_prime_one
          · exact hne2
        have hμ_eq : μ ℓ = New.cyclotomicChar New.Ω ℓ := by
          simp [μ, ite_eq_right_iff.2 fun h ↦ absurd h hd_ne2]
        rw [hμ_eq]
        have h_cyc := congrArg (fun f ↦ f (hm * gd))
          (New.cyclotomicCharMod_prime_pow_eq (Ω := New.Ω) (Γ := Gal(New.Ω / E)) (l := ℓ)
            (m + 2))
        have h_cyc2 := congrArg (fun f ↦ f gd)
          (New.cyclotomicCharMod_prime_pow_eq (Ω := New.Ω) (Γ := Gal(New.Ω / E)) (l := ℓ)
            (m + 2))
        exact h_cyc.symm.trans (h_eq.trans h_cyc2)
      intro g
      obtain ⟨n, hn⟩ := hgd g
      exact ⟨n, by rw [h_mu_eq, hn]⟩
    · have hu_ℓ : u ℓ hℓS = New.cyclotomicCharMod New.Ω (ℓ ^ e ℓ) ((h_gen ℓ).choose * gd⁻¹) := by
        simp [u, hℓm, hℓd]
      have h_eq : New.cyclotomicCharMod New.Ω (ℓ ^ (m + 2)) (hm * gd) =
          New.cyclotomicCharMod New.Ω (ℓ ^ (m + 2)) (h_gen ℓ).choose := by
        have h_red : ZMod.unitsMap hℓ_dvd_e (u ℓ hℓS) =
            New.cyclotomicCharMod New.Ω (ℓ ^ (m + 2)) ((h_gen ℓ).choose * gd⁻¹) := by
          rw [hu_ℓ, cyclotomicCharMod_unitsMap_of_dvd hℓ_dvd_e]
        rw [map_mul, h_hm_ℓ, h_red, map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one]
      have h_red_eq :
          (Units.map (toZModPow (m + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (m + 2))).toMonoidHom)
            (New.cyclotomicChar New.Ω ℓ (hm * gd)) =
          (Units.map (toZModPow (m + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (m + 2))).toMonoidHom)
            (New.cyclotomicChar New.Ω ℓ (h_gen ℓ).choose) := by
        have h_cyc := congrArg (fun f ↦ f (hm * gd))
          (New.cyclotomicCharMod_prime_pow_eq (Ω := New.Ω) (Γ := Gal(New.Ω / E)) (l := ℓ)
            (m + 2))
        have h_cyc2 := congrArg (fun f ↦ f (h_gen ℓ).choose)
          (New.cyclotomicCharMod_prime_pow_eq (Ω := New.Ω) (Γ := Gal(New.Ω / E)) (l := ℓ)
            (m + 2))
        exact h_cyc.symm.trans (h_eq.trans h_cyc2)
      set gℓ : Gal(New.Ω / E) := (h_gen ℓ).choose
      have h_mu_eq :
          (Units.map (toZModPow (m + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (m + 2))).toMonoidHom)
            (μ ℓ (hm * gd)) =
          (Units.map (toZModPow (m + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (m + 2))).toMonoidHom)
            (μ ℓ gℓ) := by
        by_cases h2 : ℓ = 2
        · subst h2
          have hμ2 : μ 2 = (New.cyclotomicChar New.Ω 2) ^ 2 := by simp [μ]
          rw [hμ2]
          simp only [MonoidHom.pow_apply, map_pow, h_red_eq]
        · have hμ_eq : μ ℓ = New.cyclotomicChar New.Ω ℓ := by
            simp [μ, ite_eq_right_iff.2 fun h ↦ absurd h h2]
          rw [hμ_eq]
          exact h_red_eq
      intro g
      obtain ⟨n, hn⟩ := (h_gen ℓ).choose_spec g
      exact ⟨n, by rw [h_mu_eq, hn]⟩
  choose γm hγm using h_exists_γm
  obtain ⟨γ, hγ⟩ : ∃ γ : Gal(New.Ω / E), ClusterPt γ (atTop.map γm) :=
    exists_clusterPt_of_compactSpace _
  refine ⟨γ, fun ℓ hp S S_closed S_ker hγS ↦ ?_⟩
  have h_inf : S = sInf {N : Subgroup Gal(New.Ω / E) | IsOpen (N : Set Gal(New.Ω / E)) ∧ S ≤ N} :=
    ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨S, S_closed⟩
  rw [h_inf, sInf_eq_top]
  intro N ⟨N_open, hSN⟩
  rw [eq_top_iff']
  intro g
  have near_one : ∀ᶠ y : ℤ_[ℓ] in nhds 1, ∀ x ∈ (Units.val ∘ μ ℓ) ⁻¹' {y}, x ∈ N :=
    (Units.continuous_val.comp (hμ_cont ℓ)).isClosedMap.eventually_nhds_fiber 1 fun x hx ↦
      N_open.mem_nhds (hSN (S_ker (hμ_ker ℓ (Units.ext hx))))
  obtain ⟨ε, ε_pos, hε⟩ := Metric.eventually_nhds_iff.mp near_one
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (ℓ : ℝ) ^ (-(j : ℤ)) < ε := exists_pow_neg_lt ℓ ε_pos
  obtain ⟨m, hm_ge, hγmN⟩ : ∃ m : ℕ, max ℓ j ≤ m ∧ γm m ∈ N :=
    frequently_atTop.mp (hγ.frequently (N_open.mem_nhds (hSN hγS))) (max ℓ j)
  let red : ℤ_[ℓ]ˣ →* (ZMod (ℓ ^ (m + 2)))ˣ :=
    Units.map (toZModPow (m + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (m + 2))).toMonoidHom
  have ker_le : (red.comp (μ ℓ)).ker ≤ N := fun x hx ↦ by
    have hx_one : toZModPow (m + 2) (μ ℓ x : ℤ_[ℓ]) = 1 := by
      simpa [red, Units.ext_iff] using hx
    have hle : j ≤ m + 2 := (le_max_right ℓ j).trans (hm_ge.trans (Nat.le_add_right m 2))
    have hx_mem : (μ ℓ x : ℤ_[ℓ]) - 1 ∈ RingHom.ker (toZModPow j) := by
      simp [← cast_toZModPow j (m + 2) hle, hx_one]
    rw [ker_toZModPow, ← norm_le_pow_iff_mem_span_pow, ← dist_eq_norm] at hx_mem
    exact hε (hx_mem.trans_lt hj) x rfl
  obtain ⟨n, hn⟩ := hγm m ℓ ((le_max_left ℓ j).trans hm_ge) g
  have h_mem : (γm m ^ n)⁻¹ * g ∈ N := ker_le (by
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul, map_inv, map_zpow]
    rw [hn, inv_mul_cancel])
  simpa using N.mul_mem (N.zpow_mem hγmN n) h_mem

/-- Pointwise domination of the exact `a`-th exponent `ERH.cyclotomicTermExp q a ℓ` by the
uniform maximum `ERH.cyclotomicDenomExp q t ℓ` for every `0 < a < t` and prime `ℓ`. -/
lemma ERH.cyclotomicTermExp_le_cyclotomicDenomExp {q t a ℓ : ℕ} [hp : Fact ℓ.Prime]
    (ha_pos : 0 < a) (ha_lt : a < t) :
    ERH.cyclotomicTermExp q a ℓ ≤ ERH.cyclotomicDenomExp q t ℓ := by
  have hval (n : ℕ) : padicValNat ℓ n = n.factorization ℓ := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def n hp.out]
  by_cases hℓq : ℓ ∣ q
  · simp only [ERH.cyclotomicTermExp, ERH.cyclotomicDenomExp, hℓq, ↓reduceIte]
    gcongr
    refine Nat.le_log_of_pow_le hp.out.one_lt ?_
    rw [hval]
    exact (Nat.le_of_dvd ha_pos (Nat.ordProj_dvd a ℓ)).trans (by omega)
  · simp only [ERH.cyclotomicTermExp, ERH.cyclotomicDenomExp, hℓq, ↓reduceIte]
    split_ifs with hdvd hℓt
    · obtain ⟨k, rfl⟩ := hdvd
      have hk_pos : 0 < k := by
        rcases eq_or_ne k 0 with rfl | hk
        · simp at ha_pos
        · exact Nat.pos_of_ne_zero hk
      have hℓ_sub_pos : 0 < ℓ - 1 := Nat.sub_pos_of_lt hp.out.one_lt
      have hcop : ℓ.Coprime (ℓ - 1) := by
        have h1 : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hp.out.one_le
        rw [← h1]
        exact (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)).symm
      have hv_pred : (ℓ - 1).factorization ℓ = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (hp.out.coprime_iff_not_dvd.1 hcop)
      have hv_eq : padicValNat ℓ ((ℓ - 1) * k) = k.factorization ℓ := by
        rw [hval, Nat.factorization_mul hℓ_sub_pos.ne' hk_pos.ne', Finsupp.add_apply, hv_pred,
          zero_add]
      rw [hv_eq]
      gcongr
      refine Nat.le_log_of_pow_le hp.out.one_lt ?_
      have hk_le : k ≤ (t - 1) / (ℓ - 1) :=
        (Nat.le_div_iff_mul_le hℓ_sub_pos).2 (by rw [mul_comm]; omega)
      exact (Nat.le_of_dvd hk_pos (Nat.ordProj_dvd k ℓ)).trans hk_le
    · exfalso
      have h_le : ℓ - 1 ≤ a := Nat.le_of_dvd ha_pos hdvd
      omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _

private lemma exists_cyclotomicChar_pow_sub_one_dvd_of_dvd_general {E : Type} [Field E]
    [New.EmbeddedNumberField E] {q : ℕ} [hq_ne : NeZero q] (h4 : 4 ∣ q)
    (h_surj : ∀ (N : ℕ) [NeZero N] (hN : q ∣ N) (u : (ZMod N)ˣ),
      ZMod.unitsMap hN u = 1 → ∃ g : Gal(New.Ω / E), New.cyclotomicCharMod New.Ω N g = u)
    (ℓ : ℕ) [hp : New.ThePrime ℓ] (hℓq : ℓ ∣ q) {a : ℕ} (ha_pos : 0 < a) :
    ∃ g' : Gal(New.Ω / E),
      (New.cyclotomicChar New.Ω ℓ g' ^ a).val - 1 ∣
        (ℓ : ℤ_[ℓ]) ^ ERH.cyclotomicTermExp q a ℓ := by
  set h_exp : ℕ := ERH.cyclotomicTermExp q a ℓ with hh_exp
  set sℓ : ℕ := q.factorization ℓ
  have hsℓ_padic : padicValNat ℓ q = sℓ := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def q hp.out]
  have ha_padic : padicValNat ℓ a = a.factorization ℓ := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def a hp.out]
  have hsℓ_pos : 1 ≤ sℓ := hp.out.factorization_pos_of_dvd hq_ne.out hℓq
  have hsℓ_2 : ℓ = 2 → 2 ≤ sℓ := by
    rintro rfl
    exact (hp.out.pow_dvd_iff_le_factorization hq_ne.out).1 (by simpa using h4)
  have hh_eq : h_exp = sℓ + a.factorization ℓ := by
    simp [hh_exp, ERH.cyclotomicTermExp, hℓq, hsℓ_padic, ha_padic]
  have h_sℓ_le : sℓ ≤ h_exp + 1 := by omega
  set M : ℕ := ordCompl[ℓ] q
  have hcop : (ℓ ^ (h_exp + 1)).Coprime M :=
    (Nat.coprime_ordCompl hp.out hq_ne.out).pow_left (h_exp + 1)
  let N : ℕ := ℓ ^ (h_exp + 1) * M
  have hN_pos : 0 < N := mul_pos (pow_pos hp.out.pos _) (Nat.ordCompl_pos ℓ hq_ne.out)
  have : NeZero N := ⟨hN_pos.ne'⟩
  have h_fact : q = ℓ ^ sℓ * M := (Nat.ordProj_mul_ordCompl_eq_self q ℓ).symm
  have hqN : q ∣ N := by
    rw [h_fact]
    exact mul_dvd_mul_right (pow_dvd_pow ℓ h_sℓ_le) M
  have hcop_unit : (1 + ℓ ^ sℓ).Coprime (ℓ ^ (h_exp + 1)) := by
    refine Nat.Coprime.pow_right _ (hp.out.coprime_iff_not_dvd.2 fun h_div ↦ ?_).symm
    exact hp.out.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self ℓ (by omega))).1 h_div)
  let uℓ : (ZMod (ℓ ^ (h_exp + 1)))ˣ := ZMod.unitOfCoprime (1 + ℓ ^ sℓ) hcop_unit
  let v : (ZMod N)ˣ := crtUnits hcop (uℓ, 1)
  have hv_fst : ZMod.unitsMap (dvd_mul_right (ℓ ^ (h_exp + 1)) M) v = uℓ :=
    crtUnits_unitsMap_fst hcop uℓ 1
  have hv_snd : ZMod.unitsMap (dvd_mul_left M (ℓ ^ (h_exp + 1))) v = 1 :=
    crtUnits_unitsMap_snd hcop uℓ 1
  have hv_q : ZMod.unitsMap hqN v = 1 := by
    have hcop_q : (ℓ ^ sℓ).Coprime M := (Nat.coprime_ordCompl hp.out hq_ne.out).pow_left sℓ
    have hv_eq : v.val = (v.val.val : ZMod N) := (ZMod.natCast_zmod_val v.val).symm
    have h_mod_sℓ : (v.val.val : ℕ) ≡ 1 [MOD ℓ ^ sℓ] := by
      have h1 : (v.val.val : ZMod (ℓ ^ (h_exp + 1))) = (1 + ℓ ^ sℓ : ℕ) := by
        have h : ZMod.castHom (dvd_mul_right (ℓ ^ (h_exp + 1)) M) (ZMod (ℓ ^ (h_exp + 1))) v.val =
            uℓ.val := congrArg Units.val hv_fst
        rw [hv_eq, map_natCast] at h
        simpa [uℓ] using h
      have h2 : (v.val.val : ℕ) ≡ 1 + ℓ ^ sℓ [MOD ℓ ^ (h_exp + 1)] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).1 h1
      have h3 : (v.val.val : ℕ) ≡ 1 + ℓ ^ sℓ [MOD ℓ ^ sℓ] := h2.of_dvd (pow_dvd_pow ℓ h_sℓ_le)
      exact h3.trans (by simp [Nat.ModEq])
    have h_mod_M : (v.val.val : ℕ) ≡ 1 [MOD M] := by
      have h1 : (v.val.val : ZMod M) = 1 := by
        have h : ZMod.castHom (dvd_mul_left M (ℓ ^ (h_exp + 1))) (ZMod M) v.val = 1 :=
          congrArg Units.val hv_snd
        rw [hv_eq, map_natCast] at h
        exact h
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using h1)
    have h_mod_q : (v.val.val : ℕ) ≡ 1 [MOD q] := by
      rw [h_fact]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_q).1 ⟨h_mod_sℓ, h_mod_M⟩
    ext
    change ZMod.castHom hqN (ZMod q) v.val = 1
    rw [hv_eq, map_natCast]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 h_mod_q
  obtain ⟨g', hg'⟩ := h_surj N hqN v hv_q
  refine ⟨g', dvd_prime_pow_of_not_dvd_succ fun hdvd ↦ ?_⟩
  have h_mod : (New.cyclotomicCharMod New.Ω (ℓ ^ (h_exp + 1)) (g' ^ a)).val = 1 := by
    have h1 := (New.pow_dvd_cyclotomicChar_sub_iff (σ := g' ^ a) (l := ℓ) (q := 1) (h_exp + 1)).1
      (by simpa [map_pow] using hdvd)
    simpa using h1
  have hg'_ℓ : (New.cyclotomicCharMod New.Ω (ℓ ^ (h_exp + 1)) g').val = (1 + ℓ ^ sℓ : ℕ) := by
    have h_eq : New.cyclotomicCharMod New.Ω (ℓ ^ (h_exp + 1)) g' = uℓ := by
      rw [← cyclotomicCharMod_unitsMap_of_dvd (dvd_mul_right (ℓ ^ (h_exp + 1)) M) g', hg', hv_fst]
    simpa [uℓ] using congrArg Units.val h_eq
  have h_pow_one : ((1 + ℓ ^ sℓ : ℕ) : ZMod (ℓ ^ (h_exp + 1))) ^ a = 1 := by
    simpa [map_pow, hg'_ℓ] using h_mod
  have h_dvd_nat : ℓ ^ (h_exp + 1) ∣ (1 + ℓ ^ sℓ) ^ a - 1 := by
    have h_mod_nat : (1 + ℓ ^ sℓ) ^ a ≡ 1 [MOD ℓ ^ (h_exp + 1)] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa [Nat.cast_pow] using h_pow_one)
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).1 h_mod_nat.symm
  rw [hh_eq] at h_dvd_nat
  exact not_prime_pow_dvd_one_add_pow_sub_one hp.out hsℓ_pos hsℓ_2 ha_pos.ne' h_dvd_nat

private lemma exists_cyclotomicChar_pow_sub_one_dvd_of_not_dvd_general {E : Type} [Field E]
    [New.EmbeddedNumberField E] {q : ℕ} [NeZero q] (h4 : 4 ∣ q)
    (h_surj : ∀ (N : ℕ) [NeZero N] (hN : q ∣ N) (u : (ZMod N)ˣ),
      ZMod.unitsMap hN u = 1 → ∃ g : Gal(New.Ω / E), New.cyclotomicCharMod New.Ω N g = u)
    (ℓ : ℕ) [hp : New.ThePrime ℓ] (hℓq : ¬ℓ ∣ q) {a : ℕ} (ha_pos : 0 < a) :
    ∃ g' : Gal(New.Ω / E),
      (New.cyclotomicChar New.Ω ℓ g' ^ a).val - 1 ∣
        (ℓ : ℤ_[ℓ]) ^ ERH.cyclotomicTermExp q a ℓ := by
  set h_exp : ℕ := ERH.cyclotomicTermExp q a ℓ with hh_exp
  have hℓ_ne2 : ℓ ≠ 2 := by
    rintro rfl
    exact hℓq ((by norm_num : 2 ∣ 4).trans h4)
  have : IsCyclic (ZMod (ℓ ^ (h_exp + 1)))ˣ :=
    isCyclic_units_of_prime_pow ℓ hp.out hℓ_ne2 (h_exp + 1)
  obtain ⟨uℓ, huℓ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (ℓ ^ (h_exp + 1)))ˣ)
  have hcop : (ℓ ^ (h_exp + 1)).Coprime q :=
    (hp.out.coprime_iff_not_dvd.2 hℓq).pow_left (h_exp + 1)
  let N : ℕ := ℓ ^ (h_exp + 1) * q
  have hN_pos : 0 < N := mul_pos (pow_pos hp.out.pos _) (NeZero.pos q)
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hqN : q ∣ N := dvd_mul_left q _
  let v : (ZMod N)ˣ := crtUnits hcop (uℓ, 1)
  have hv_fst : ZMod.unitsMap (dvd_mul_right (ℓ ^ (h_exp + 1)) q) v = uℓ :=
    crtUnits_unitsMap_fst hcop uℓ 1
  have hv_q : ZMod.unitsMap hqN v = 1 := crtUnits_unitsMap_snd hcop uℓ 1
  obtain ⟨g', hg'⟩ := h_surj N hqN v hv_q
  refine ⟨g', dvd_prime_pow_of_not_dvd_succ fun hdvd ↦ ?_⟩
  have h_mod : (New.cyclotomicCharMod New.Ω (ℓ ^ (h_exp + 1)) (g' ^ a)).val = 1 := by
    have h1 := (New.pow_dvd_cyclotomicChar_sub_iff (σ := g' ^ a) (l := ℓ) (q := 1) (h_exp + 1)).1
      (by simpa [map_pow] using hdvd)
    simpa using h1
  have hg'_ℓ : New.cyclotomicCharMod New.Ω (ℓ ^ (h_exp + 1)) g' = uℓ := by
    rw [← cyclotomicCharMod_unitsMap_of_dvd (dvd_mul_right (ℓ ^ (h_exp + 1)) q) g', hg', hv_fst]
  have huℓ_pow : uℓ ^ a = 1 := Units.ext (by simpa [map_pow, hg'_ℓ] using h_mod)
  have h_ord_dvd : orderOf uℓ ∣ a := orderOf_dvd_iff_pow_eq_one.2 huℓ_pow
  have h_ord_eq : orderOf uℓ = ℓ ^ h_exp * (ℓ - 1) := by
    rw [huℓ, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ hp.out h_exp]
  rw [h_ord_eq] at h_ord_dvd
  by_cases hdvd : ℓ - 1 ∣ a
  · have hh_eq : h_exp = 1 + padicValNat ℓ a := by simp [hh_exp, ERH.cyclotomicTermExp, hℓq, hdvd]
    have hpow_dvd : ℓ ^ (padicValNat ℓ a + 1) ∣ a := by
      rw [add_comm, ← hh_eq]
      exact (dvd_mul_right _ _).trans h_ord_dvd
    have hle : padicValNat ℓ a + 1 ≤ a.factorization ℓ :=
      (hp.out.pow_dvd_iff_le_factorization ha_pos.ne').1 hpow_dvd
    rw [Nat.padicValNat_def, ← Nat.factorization_def a hp.out] at hle
    omega
  · exact hdvd ((dvd_mul_left (ℓ - 1) _).trans h_ord_dvd)

/-- **Exact `t`-independent simultaneous cyclotomic generator (`erh-5` Page 1 §1 & Page 3 §1).**
For any embedded number field `E` with `4 ∣ q₁`, `d = 1` or `d` an odd prime,
`cyclotomicCharMod Ω q₁ = 1` on `Gal(Ω / E)`, and surjectivity of `cyclotomicCharMod Ω N` onto
`ker((ZMod N)ˣ → (ZMod (q₁ * d))ˣ)`, constructs ONE simultaneous topological generator
`γ : Gal(Ω / E)` such that for EVERY prime `ℓ` and EVERY `a > 0`,
`(cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ ERH.cyclotomicTermExp (q₁ * d) a ℓ`. -/
theorem New.Selmer.exists_simultaneous_generator_cyclotomicTermExp {E : Type} [Field E]
    [New.EmbeddedNumberField E] {q₁ d : ℕ} [NeZero q₁] [NeZero d] (h4 : 4 ∣ q₁)
    (hd : d = 1 ∨ (d.Prime ∧ d ≠ 2))
    (h_fix : ∀ g : Gal(New.Ω / E), New.cyclotomicCharMod New.Ω q₁ g = 1)
    (h_surj : ∀ (N : ℕ) [NeZero N] (hN : q₁ * d ∣ N) (u : (ZMod N)ˣ),
      ZMod.unitsMap hN u = 1 → ∃ g : Gal(New.Ω / E), New.cyclotomicCharMod New.Ω N g = u) :
    ∃ γ : Gal(New.Ω / E), ∀ (ℓ : ℕ) [New.ThePrime ℓ],
      (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer γ ∧
      ∀ a : ℕ, 0 < a →
        (New.cyclotomicChar New.Ω ℓ γ ^ a).val - 1 ∣
          (ℓ : ℤ_[ℓ]) ^ ERH.cyclotomicTermExp (q₁ * d) a ℓ := by
  have : NeZero (q₁ * d) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have h4q : 4 ∣ q₁ * d := h4.mul_right d
  obtain ⟨γ, hγ⟩ := exists_simultaneous_isGeneratorModKer_general h4 hd h_fix h_surj
  refine ⟨γ, fun ℓ hp ↦ ⟨hγ ℓ, fun a ha_pos ↦ ?_⟩⟩
  by_cases hℓq : ℓ ∣ q₁ * d
  · obtain ⟨g', hg'⟩ :=
      exists_cyclotomicChar_pow_sub_one_dvd_of_dvd_general h4q h_surj ℓ hℓq ha_pos
    exact ((hγ ℓ).pow_sub_one_dvd (New.continuous_cyclotomicChar ℓ) a g').trans hg'
  · obtain ⟨g', hg'⟩ :=
      exists_cyclotomicChar_pow_sub_one_dvd_of_not_dvd_general h4q h_surj ℓ hℓq ha_pos
    exact ((hγ ℓ).pow_sub_one_dvd (New.continuous_cyclotomicChar ℓ) a g').trans hg'

/-- **General simultaneous cyclotomic generator & sharp `ERH.cyclotomicDenomExp` divisibility for
any embedded number field `E` (`erh-5` Page 1 §1, unifying Stage 1 `d = P.d` and Stage 2 `d = 1`).** -/
theorem New.Selmer.exists_simultaneous_generator_cyclotomicDenomExp {E : Type} [Field E]
    [New.EmbeddedNumberField E] {q₁ d : ℕ} [NeZero q₁] [NeZero d] (h4 : 4 ∣ q₁)
    (hd : d = 1 ∨ (d.Prime ∧ d ≠ 2))
    (h_fix : ∀ g : Gal(New.Ω / E), New.cyclotomicCharMod New.Ω q₁ g = 1)
    (h_surj : ∀ (N : ℕ) [NeZero N] (hN : q₁ * d ∣ N) (u : (ZMod N)ˣ),
      ZMod.unitsMap hN u = 1 → ∃ g : Gal(New.Ω / E), New.cyclotomicCharMod New.Ω N g = u)
    (t : ℕ) :
    ∃ γ : Gal(New.Ω / E), ∀ (ℓ : ℕ) [New.ThePrime ℓ],
      (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer γ ∧
      ∀ a ∈ Set.Ioo 0 t,
        (New.cyclotomicChar New.Ω ℓ γ ^ a).val - 1 ∣
          (ℓ : ℤ_[ℓ]) ^ ERH.cyclotomicDenomExp (q₁ * d) t ℓ := by
  obtain ⟨γ, hγ⟩ :=
    New.Selmer.exists_simultaneous_generator_cyclotomicTermExp h4 hd h_fix h_surj
  exact ⟨γ, fun ℓ hp ↦ ⟨(hγ ℓ).1, fun a ⟨ha_pos, ha_lt⟩ ↦
    ((hγ ℓ).2 a ha_pos).trans (pow_dvd_pow (ℓ : ℤ_[ℓ])
      (ERH.cyclotomicTermExp_le_cyclotomicDenomExp ha_pos ha_lt))⟩⟩

/-- **Stage-2 Target 5(b) (`erh-5` Page 1 §1) with exact `t`-independent `cyclotomicTermExp` and
exact modulus `q` (NO `* P` factor) for any intrinsic host `F = k(√d₀)` (`[k : ℚ] > 1`,
`|Norm(d₀)| = P` odd prime `P ∤ discr k`) and cyclotomic tower `E = F(ζ_q)`
(`4 ∣ q`, `abelianConductor k ∣ q`).** -/
theorem New.Selmer.exists_simultaneous_generator_of_sq_eq_primeNorm
    {k F E : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field E] [New.EmbeddedNumberField E] [Algebra F E]
    (h_deg : 1 < Module.finrank ℚ k) (hF_deg : Module.finrank k F = 2)
    {d₀ : 𝓞 k} {P : ℕ} (hP : P.Prime) (hP_odd : P ≠ 2)
    (hP_ndvd : ¬(P : ℤ) ∣ NumberField.discr k)
    (h_norm : (Algebra.norm ℤ d₀).natAbs = P)
    {α : F} (hα : α ^ 2 = algebraMap k F (d₀ : k))
    {q : ℕ} [NeZero q] (h4 : 4 ∣ q) (hab : New.abelianConductor k ∣ q)
    {ζ : E} (hζ : IsPrimitiveRoot ζ q) (h_top : Algebra.adjoin F ({ζ} : Set E) = ⊤) :
    ∃ γ : Gal(New.Ω / E), ∀ (ℓ : ℕ) [New.ThePrime ℓ],
      (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer γ ∧
      ∀ a : ℕ, 0 < a →
        (New.cyclotomicChar New.Ω ℓ γ ^ a).val - 1 ∣
          (ℓ : ℤ_[ℓ]) ^ ERH.cyclotomicTermExp q a ℓ := by
  have h_fix (g : Gal(New.Ω / E)) : New.cyclotomicCharMod New.Ω q g = 1 := by
    have hζΩ := hζ.map_of_injective (algebraMap E New.Ω).injective
    have hg : g • algebraMap E New.Ω ζ = (algebraMap E New.Ω ζ) ^ 1 := by simp
    exact Units.ext (by simpa using New.cyclotomicCharMod_eq_of_isPrimitiveRoot hζΩ hg)
  have h_surj (N : ℕ) [NeZero N] (hN : q * 1 ∣ N) (u : (ZMod N)ˣ) (hu : ZMod.unitsMap hN u = 1) :
      ∃ g : Gal(New.Ω / E), New.cyclotomicCharMod New.Ω N g = u := by
    have hqN : q ∣ N := by simpa using hN
    have hu' : ZMod.unitsMap hqN u = 1 := by
      rw [unitsMap_comp_apply (dvd_of_eq (mul_one q).symm) hN u, hu, map_one]
    exact New.exists_gal_cyclotomicCharMod_eq_of_sq_eq_primeNorm h_deg hF_deg hP hP_odd hP_ndvd
      h_norm hα hab hζ h_top hqN u hu'
  simpa using New.Selmer.exists_simultaneous_generator_cyclotomicTermExp (E := E) (q₁ := q)
    (d := 1) h4 (.inl rfl) h_fix h_surj

/-- Exact `t`-independent simultaneous cyclotomic generator on `P.E s` (`Parameters k`), attaining
`(cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ ERH.cyclotomicTermExp (P.q₁ s * P.d) a ℓ` for all primes
`ℓ` and all `a > 0`. Feeds both `ERH.target5_ramifiedPrimes_unit` and the sharp `A_ℓ` Vandermonde
exponent in `DenominatorBound.lean`. -/
theorem New.Selmer.exists_simultaneous_generator_params {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : New.Parameters k) (s : ℕ) :
    ∃ γ : Gal(New.Ω / P.E s), ∀ (ℓ : ℕ) [New.ThePrime ℓ],
      (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer γ ∧
      ∀ a : ℕ, 0 < a →
        (New.cyclotomicChar New.Ω ℓ γ ^ a).val - 1 ∣
          (ℓ : ℤ_[ℓ]) ^ ERH.cyclotomicTermExp (P.q₁ s * P.d) a ℓ := by
  have : NeZero P.d := ⟨P.d_prime.ne_zero⟩
  have h4 : 4 ∣ P.q₁ s := ((by norm_num : 4 ∣ 18480).trans P.dvd_18480).mul_right _
  have hd : P.d = 1 ∨ (P.d.Prime ∧ P.d ≠ 2) :=
    .inr ⟨P.d_prime, (P.sixty_four_lt_d.trans' (by norm_num)).ne'⟩
  have h_fix (g : Gal(New.Ω / P.E s)) : New.cyclotomicCharMod New.Ω (P.q₁ s) g = 1 := by
    have hζ := P.isPrimitiveRoot_zeta.map_of_injective (algebraMap (P.E s) New.Ω).injective
    have hg : g • algebraMap (P.E s) New.Ω (P.ζ s) = (algebraMap (P.E s) New.Ω (P.ζ s)) ^ 1 := by
      simp
    exact Units.ext (by simpa using New.cyclotomicCharMod_eq_of_isPrimitiveRoot hζ hg)
  exact New.Selmer.exists_simultaneous_generator_cyclotomicTermExp (E := P.E s) (q₁ := P.q₁ s)
    (d := P.d) h4 hd h_fix (fun N _ hN u hu ↦
      P.exists_gal_cyclotomicCharMod_eq_of_unitsMap_eq_one s N hN u hu)

/-- **Target 5(b) (`ERH.Target5_ramifiedPrimes_unit`, `prob:ram`(b), corrected per `erh-5`
`0997b2fcebc` / `target5-intrinsic-denominator-erh-5.md` §1 / R8 item 1) proved unconditionally
for every totally real number field `k` (including both `k = ℚ` and `[k : ℚ] > 1`).** -/
theorem ERH.target5_ramifiedPrimes_unit (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : ERH.Target5_ramifiedPrimes_unit k := by
  intro P s t
  obtain ⟨γ, hγ⟩ := New.Selmer.exists_simultaneous_generator_params P s
  exact ⟨γ, fun ℓ hp ↦ ⟨(hγ ℓ).1, fun a ⟨ha_pos, ha_lt⟩ ↦
    ((hγ ℓ).2 a ha_pos).trans (pow_dvd_pow (ℓ : ℤ_[ℓ])
      (ERH.cyclotomicTermExp_le_cyclotomicDenomExp ha_pos ha_lt))⟩⟩

end Target5Unit

/-- **Target 5 (`ERH.Target5_ramifiedPrimes`, `prob:ram`, Roadmap §10.5) proved unconditionally for
every totally real number field `k`** (all three parts: `_sign`, `_unit` [corrected per `erh-5`
`0997b2fcebc` / R8], and `_crystalline`). -/
theorem ERH.target5_ramifiedPrimes (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : ERH.Target5_ramifiedPrimes k :=
  ⟨ERH.target5_ramifiedPrimes_sign k, ERH.target5_ramifiedPrimes_unit k,
    ERH.target5_ramifiedPrimes_crystalline k⟩

end
