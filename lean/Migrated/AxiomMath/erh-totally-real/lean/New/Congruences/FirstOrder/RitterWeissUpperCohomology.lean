import New.Congruences.FirstOrder.RitterWeissTateCohomology
import New.Congruences.FirstOrder.RitterWeissLocalGlobal

/-!
# Mackey–Shapiro cohomology transfer and `H¹ = H² = 0` for the Ritter–Weiss upper kernel

For any finite group `D`, any subgroup `P ≤ D` (cyclic or non-cyclic, including non-cyclic
`2`-Sylow subgroups at `ℓ = 2`), and any local-to-global Ritter–Weiss Tate square:

* **Shapiro's Lemma on `Representation.coind Q.subtype τ`** (`h0Tate_coind_eq_zero`,
  `h1_coind_eq_zero`, `h2_coind_eq_zero`): explicit cocycle/norm transfer in degrees `Ĥ⁰`, `H¹`,
  and `H²` for any subgroup `Q ≤ P` and any `Q`-representation `τ`.
* **Mackey double-coset decomposition** (`coindResEquivPi`):
  `(Rep.coind S.subtype (Rep.of ρ))|_P ≃ₗ[ℤ[P]] ∏_{o ∈ S \ D / P} Coind_{Q_o}^P (ρ_o)` for any
  two subgroups `S, P ≤ D`.
* **Mackey–Shapiro on `Rep.ind S.subtype (Rep.of ρ)`** (`h1Vanishes_ind`, `h2Vanishes_ind`,
  `h0TateVanishes_ind`): transfers vanishing of `H¹`, `H²`, `Ĥ⁰` on the conjugate intersections
  `Q_r = (r P r⁻¹) ∩ S ≤ S` (automatically `ℓ`-subgroups of `S` when `P` is an `ℓ`-Sylow!) to
  `(Rep.ind S.subtype (Rep.of ρ)).ρ.asModule` via `Rep.indCoindIso`.
* **Upper-kernel cohomological triviality** (`h1_h2_ker_localGlobalSquare_v`,
  `h1_h2_ker_assembled_v`): reduces `H1Vanishes ℤ P (ker v) ∧ H2Vanishes ℤ P (ker v)` on
  `erh-18`'s `localGlobalSquare` (and any enlarged auxiliary square!) to:
  1. ordinary surjectivity `Function.Surjective v` (NO separate invariant surjectivity `hπ_inv`!),
  2. `H¹(P, U) = H²(P, U) = 0` on the residual unit module `U`,
  3. local class-formation axioms on `(S j, p j)` at the conjugate intersections `(r P r⁻¹) ∩ S j`,
  4. global class-formation axioms on `(D, F)` at `P` (`H¹ = 0`, `|P| ∣ ord [F|_P]`, and
     Tate–Nakayama surjectivity `P → Ĥ⁰(P, C)`).
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open CategoryTheory LinearMap
open scoped MonoidAlgebra

/-! ### Subgroup-restriction helpers for `ℤ[D]`-linear maps and equivalences -/

section RestrictSubgroup

variable {D : Type*} [Group D] (P : Subgroup D)

/-- View a `ℤ[D]`-linear map as a `ℤ[P]`-linear map under `restrictSubgroupModule P`. -/
def restrictSubgroupLinearMap {M N : Type*} [AddCommGroup M] [Module ℤ[D] M]
    [AddCommGroup N] [Module ℤ[D] N] (f : M →ₗ[ℤ[D]] N) :
    letI : Module ℤ[P] M := restrictSubgroupModule P M
    letI : Module ℤ[P] N := restrictSubgroupModule P N
    M →ₗ[ℤ[P]] N :=
  letI : Module ℤ[P] M := restrictSubgroupModule P M
  letI : Module ℤ[P] N := restrictSubgroupModule P N
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun r m ↦ f.map_smul (MonoidAlgebra.mapDomainRingHom ℤ P.subtype r) m }

/-- View a `ℤ[D]`-linear equivalence as a `ℤ[P]`-linear equivalence under `restrictSubgroupModule P`. -/
def restrictSubgroupLinearEquiv {M N : Type*} [AddCommGroup M] [Module ℤ[D] M]
    [AddCommGroup N] [Module ℤ[D] N] (e : M ≃ₗ[ℤ[D]] N) :
    letI : Module ℤ[P] M := restrictSubgroupModule P M
    letI : Module ℤ[P] N := restrictSubgroupModule P N
    M ≃ₗ[ℤ[P]] N :=
  letI : Module ℤ[P] M := restrictSubgroupModule P M
  letI : Module ℤ[P] N := restrictSubgroupModule P N
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun r m ↦ e.map_smul (MonoidAlgebra.mapDomainRingHom ℤ P.subtype r) m }

/-- The `ℤ[P]`-linear equivalence identifying `ker (restrictSubgroupLinearMap P f)` with `ker f`. -/
def kerRestrictSubgroupEquiv {M N : Type*} [AddCommGroup M] [Module ℤ[D] M]
    [AddCommGroup N] [Module ℤ[D] N] (f : M →ₗ[ℤ[D]] N) :
    letI : Module ℤ[P] M := restrictSubgroupModule P M
    letI : Module ℤ[P] N := restrictSubgroupModule P N
    letI : Module ℤ[P] (LinearMap.ker f) := restrictSubgroupModule P (LinearMap.ker f)
    LinearMap.ker (restrictSubgroupLinearMap P f) ≃ₗ[ℤ[P]] LinearMap.ker f :=
  letI : Module ℤ[P] M := restrictSubgroupModule P M
  letI : Module ℤ[P] N := restrictSubgroupModule P N
  letI : Module ℤ[P] (LinearMap.ker f) := restrictSubgroupModule P (LinearMap.ker f)
  { toFun := fun x ↦ ⟨x.1, x.2⟩
    invFun := fun x ↦ ⟨x.1, x.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

end RestrictSubgroup

/-! ### Explicit Shapiro's Lemma on `Representation.coind Q.subtype τ` -/

section ShapiroCoind

variable {P M : Type*} [Group P] [AddCommGroup M] (Q : Subgroup P) (τ : Representation ℤ Q M)

/-- **Shapiro's Lemma for `Ĥ⁰` on `CoindV Q τ`:**
if `Ĥ⁰(Q, M) = 0`, then `Ĥ⁰(P, CoindV Q τ) = 0`. -/
theorem h0Tate_coind_eq_zero [Fintype P] [Fintype Q]
    (h0 : ∀ m : M, (∀ q : Q, τ q m = m) → ∃ u : M, ∑ q : Q, τ q u = m)
    (f : Representation.coindV Q.subtype τ)
    (hf : ∀ g : P, Representation.coind Q.subtype τ g f = f) :
    ∃ f₀ : Representation.coindV Q.subtype τ,
      ∑ g : P, Representation.coind Q.subtype τ g f₀ = f := by
  classical
  have hf1_inv (q : Q) : τ q (f.val 1) = f.val 1 := by
    have h1 := f.property q 1
    have h2 := congrArg (fun φ : Representation.coindV Q.subtype τ ↦ φ.val 1) (hf (q : P))
    change f.val (1 * (q : P)) = f.val 1 at h2
    rw [mul_one] at h1
    rw [one_mul] at h2
    exact h1.symm.trans h2
  obtain ⟨u, hu⟩ := h0 (f.val 1) hf1_inv
  let f₀ : Representation.coindV Q.subtype τ :=
    ⟨fun x ↦ if hx : x ∈ Q then τ ⟨x, hx⟩ u else 0, fun q x ↦ by
      dsimp only [Subgroup.coe_subtype]
      by_cases hx : x ∈ Q
      · have hqx : (q : P) * x ∈ Q := Q.mul_mem q.property hx
        simp only [hqx, hx, ↓reduceDIte]
        have hmul : (⟨(q : P) * x, hqx⟩ : Q) = q * ⟨x, hx⟩ := Subtype.ext rfl
        rw [hmul, map_mul]
        rfl
      · have hqx : (q : P) * x ∉ Q := fun h ↦ hx (by simpa using Q.mul_mem (Q.inv_mem q.property) h)
        simp only [hqx, hx, ↓reduceDIte, map_zero]⟩
  refine ⟨f₀, Subtype.ext <| funext fun x ↦ ?_⟩
  have hsum_val : (∑ g : P, Representation.coind Q.subtype τ g f₀).val x = ∑ g : P, f₀.val (x * g) := by
    rw [Submodule.coe_sum, Finset.sum_apply]
    rfl
  rw [hsum_val]
  have hreidx : ∑ g : P, f₀.val (x * g) = ∑ y : P, f₀.val y :=
    Equiv.sum_comp (Equiv.mulLeft x) f₀.val
  rw [hreidx]
  have hrestrict : ∑ y : P, f₀.val y = ∑ q : Q, τ q u := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : P ↦ y ∈ Q)]
    have hzero : ∑ y ∈ Finset.univ.filter (fun y : P ↦ y ∉ Q), f₀.val y = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ Q := (Finset.mem_filter.1 hy).2
      simp [f₀, hnot]
    rw [hzero, add_zero]
    refine Finset.sum_nbij' (fun y ↦ if hy : y ∈ Q then (⟨y, hy⟩ : Q) else 1) (fun q ↦ (q : P))
      (fun _ _ ↦ Finset.mem_univ _) (fun q _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, q.property⟩)
      (fun y hy ↦ by simp [(Finset.mem_filter.1 hy).2]) (fun q _ ↦ by simp [q.property])
      (fun y hy ↦ by simp [f₀, (Finset.mem_filter.1 hy).2])
  rw [hrestrict, hu]
  have hfx := congrArg (fun φ : Representation.coindV Q.subtype τ ↦ φ.val 1) (hf x)
  change f.val (1 * x) = f.val 1 at hfx
  rw [one_mul] at hfx
  exact hfx.symm

/-- **Shapiro's Lemma for `H¹` on `CoindV Q τ`:**
if `H¹(Q, M) = 0`, then `H¹(P, CoindV Q τ) = 0`. -/
theorem h1_coind_eq_zero
    (h1 : ∀ z : Q → M, (∀ g h : Q, z (g * h) = z g + τ g (z h)) →
      ∃ m : M, ∀ g : Q, z g = τ g m - m)
    (z : P → Representation.coindV Q.subtype τ)
    (hz : ∀ g h : P, z (g * h) = z g + Representation.coind Q.subtype τ g (z h)) :
    ∃ f : Representation.coindV Q.subtype τ,
      ∀ g : P, z g = Representation.coind Q.subtype τ g f - f := by
  have hz₀_cocycle (g h : Q) :
      (z ((g * h : Q) : P)).val 1 = (z (g : P)).val 1 + τ g ((z (h : P)).val 1) := by
    have h0 := congrArg (fun φ : Representation.coindV Q.subtype τ ↦ φ.val 1) (hz (g : P) (h : P))
    change (z ((g : P) * (h : P))).val 1 = (z (g : P)).val 1 + (z (h : P)).val (1 * (g : P)) at h0
    rw [one_mul] at h0
    have hprop := (z (h : P)).property g 1
    simp only [Subgroup.coe_subtype, mul_one] at hprop
    simpa [Subgroup.coe_mul, hprop] using h0
  obtain ⟨m, hm⟩ := h1 (fun q ↦ (z (q : P)).val 1) hz₀_cocycle
  let f : Representation.coindV Q.subtype τ :=
    ⟨fun x ↦ (z x).val 1 + m, fun q x ↦ by
      dsimp only [Subgroup.coe_subtype]
      have h0 := congrArg (fun φ : Representation.coindV Q.subtype τ ↦ φ.val 1) (hz (q : P) x)
      change (z ((q : P) * x)).val 1 = (z (q : P)).val 1 + (z x).val (1 * (q : P)) at h0
      rw [one_mul] at h0
      have hprop := (z x).property q 1
      simp only [Subgroup.coe_subtype, mul_one] at hprop
      rw [h0, hprop, hm q, map_add]
      abel⟩
  refine ⟨f, fun g ↦ Subtype.ext <| funext fun x ↦ ?_⟩
  have h0 := congrArg (fun φ : Representation.coindV Q.subtype τ ↦ φ.val 1) (hz x g)
  change (z (x * g)).val 1 = (z x).val 1 + (z g).val (1 * x) at h0
  rw [one_mul] at h0
  change (z g).val x = ((z (x * g)).val 1 + m) - ((z x).val 1 + m)
  rw [h0]
  abel

/-- **Shapiro's Lemma for `H²` on `CoindV Q τ`:**
if `H²(Q, M) = 0`, then `H²(P, CoindV Q τ) = 0`. -/
theorem h2_coind_eq_zero
    (h2 : ∀ F : Q × Q → M,
      (∀ g h k : Q, τ g (F (h, k)) - F (g * h, k) + F (g, h * k) - F (g, h) = 0) →
      ∃ c : Q → M, ∀ g h : Q, F (g, h) = τ g (c h) - c (g * h) + c g)
    (F : P × P → Representation.coindV Q.subtype τ)
    (hF : ∀ g h k : P,
      Representation.coind Q.subtype τ g (F (h, k)) - F (g * h, k) + F (g, h * k) - F (g, h) = 0) :
    ∃ c : P → Representation.coindV Q.subtype τ, ∀ g h : P,
      F (g, h) = Representation.coind Q.subtype τ g (c h) - c (g * h) + c g := by
  have hF_eval (g h k x : P) :
      (F (h, k)).val (x * g) - (F (g * h, k)).val x + (F (g, h * k)).val x - (F (g, h)).val x = 0 :=
    congrArg (fun φ : Representation.coindV Q.subtype τ ↦ φ.val x) (hF g h k)
  have hF₀_cocycle (g h k : Q) :
      τ g ((F ((h : P), (k : P))).val 1) - (F (((g * h : Q) : P), (k : P))).val 1 +
        (F ((g : P), ((h * k : Q) : P))).val 1 - (F ((g : P), (h : P))).val 1 = 0 := by
    have h0 := hF_eval (g : P) (h : P) (k : P) 1
    rw [one_mul] at h0
    have hprop := (F ((h : P), (k : P))).property g 1
    simp only [Subgroup.coe_subtype, mul_one] at hprop
    simpa [Subgroup.coe_mul, hprop] using h0
  obtain ⟨c₀, hc₀⟩ := h2 (fun p ↦ (F ((p.1 : P), (p.2 : P))).val 1) hF₀_cocycle
  obtain ⟨qcoord, hqcoord⟩ := exists_leftOrbit_coord Q
  let α : P → M := fun y ↦ (F ((qcoord y : P), (qcoord y : P)⁻¹ * y)).val 1 - c₀ (qcoord y)
  have hα (h : Q) (y : P) : α ((h : P) * y) - τ h (α y) = (F ((h : P), y)).val 1 - c₀ h := by
    let u : Q := qcoord y
    let r : P := (u : P)⁻¹ * y
    have hur : (u : P) * r = y := mul_inv_cancel_left (u : P) y
    have hqhy : qcoord ((h : P) * y) = h * u := hqcoord h y
    have hrhy : ((qcoord ((h : P) * y) : Q) : P)⁻¹ * ((h : P) * y) = r := by
      rw [hqhy, Subgroup.coe_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    have hcoc := hF_eval (h : P) (u : P) r 1
    rw [one_mul, hur] at hcoc
    have hprop := (F ((u : P), r)).property h 1
    simp only [Subgroup.coe_subtype, mul_one] at hprop
    rw [hprop] at hcoc
    have hc₀hu := hc₀ h u
    dsimp only [α]
    rw [hrhy, hqhy, Subgroup.coe_mul, map_sub]
    calc (F ((h : P) * (u : P), r)).val 1 - c₀ (h * u) -
            (τ h ((F ((u : P), r)).val 1) - τ h (c₀ u))
        = (-(τ h ((F ((u : P), r)).val 1) - (F ((h : P) * (u : P), r)).val 1 +
            (F ((h : P), y)).val 1 - (F ((h : P), (u : P))).val 1)) +
          ((F ((h : P), y)).val 1 - c₀ h) +
          ((τ h (c₀ u) - c₀ (h * u) + c₀ h) - (F ((h : P), (u : P))).val 1) := by abel
      _ = (F ((h : P), y)).val 1 - c₀ h := by rw [hcoc, ← hc₀hu]; abel
  let c : P → Representation.coindV Q.subtype τ := fun g ↦
    ⟨fun x ↦ (F (x, g)).val 1 - α (x * g) + α x, fun h x ↦ by
      dsimp only [Subgroup.coe_subtype]
      have hcoc := hF_eval (h : P) x g 1
      rw [one_mul] at hcoc
      have hprop := (F (x, g)).property h 1
      simp only [Subgroup.coe_subtype, mul_one] at hprop
      rw [hprop] at hcoc
      have h1 := hα h (x * g)
      have h2 := hα h x
      rw [map_add, map_sub, mul_assoc]
      calc (F ((h : P) * x, g)).val 1 - α ((h : P) * (x * g)) + α ((h : P) * x)
          = (τ h ((F (x, g)).val 1) - τ h (α (x * g)) + τ h (α x)) -
            (τ h ((F (x, g)).val 1) - (F ((h : P) * x, g)).val 1 +
              (F ((h : P), x * g)).val 1 - (F ((h : P), x)).val 1) -
            ((α ((h : P) * (x * g)) - τ h (α (x * g))) - ((F ((h : P), x * g)).val 1 - c₀ h)) +
            ((α ((h : P) * x) - τ h (α x)) - ((F ((h : P), x)).val 1 - c₀ h)) := by abel
        _ = τ h ((F (x, g)).val 1) - τ h (α (x * g)) + τ h (α x) := by
            rw [hcoc, h1, h2]; abel⟩
  refine ⟨c, fun g h ↦ Subtype.ext <| funext fun x ↦ ?_⟩
  have hcoc := hF_eval x g h 1
  rw [one_mul] at hcoc
  change (F (g, h)).val x =
    ((F (x * g, h)).val 1 - α (x * g * h) + α (x * g)) -
    ((F (x, g * h)).val 1 - α (x * (g * h)) + α x) +
    ((F (x, g)).val 1 - α (x * g) + α x)
  rw [mul_assoc]
  calc (F (g, h)).val x
      = ((F (g, h)).val x - (F (x * g, h)).val 1 + (F (x, g * h)).val 1 - (F (x, g)).val 1) +
        ((F (x * g, h)).val 1 - α (x * (g * h)) + α (x * g) -
          ((F (x, g * h)).val 1 - α (x * (g * h)) + α x) +
          ((F (x, g)).val 1 - α (x * g) + α x)) := by abel
    _ = ((F (x * g, h)).val 1 - α (x * (g * h)) + α (x * g)) -
        ((F (x, g * h)).val 1 - α (x * (g * h)) + α x) +
        ((F (x, g)).val 1 - α (x * g) + α x) := by rw [hcoc]; abel

end ShapiroCoind

/-! ### Mackey double-coset decomposition and Shapiro's Lemma for `Rep.ind` -/

section MackeyShapiro

variable {D M : Type*} [Group D] [AddCommGroup M] (S P : Subgroup D)

/-- Double-coset equivalence relation `S * x * P = S * y * P` on `D`. -/
def doubleCosetSetoid : Setoid D where
  r x y := ∃ (s : S) (g : P), (s : D) * x * (g : D) = y
  iseqv :=
    { refl := fun x ↦ ⟨1, 1, by simp⟩
      symm := fun ⟨s, g, h⟩ ↦ ⟨s⁻¹, g⁻¹, by
        rw [← h, Subgroup.coe_inv, Subgroup.coe_inv]
        group⟩
      trans := fun ⟨s₁, g₁, h₁⟩ ⟨s₂, g₂, h₂⟩ ↦ ⟨s₂ * s₁, g₁ * g₂, by
        rw [← h₂, ← h₁, Subgroup.coe_mul, Subgroup.coe_mul]
        group⟩ }

/-- The type of `(S, P)`-double cosets `S \ D / P`. -/
abbrev DoubleCoset := Quotient (doubleCosetSetoid S P)

/-- The conjugate intersection `P ∩ r⁻¹ S r ≤ P`. -/
def conjSubgroup (r : D) : Subgroup P where
  carrier := { g : P | r * (g : D) * r⁻¹ ∈ S }
  mul_mem' {g₁ g₂} h₁ h₂ := by
    show r * ((g₁ * g₂ : P) : D) * r⁻¹ ∈ S
    have heq : r * ((g₁ * g₂ : P) : D) * r⁻¹ = (r * (g₁ : D) * r⁻¹) * (r * (g₂ : D) * r⁻¹) := by
      rw [Subgroup.coe_mul]; group
    rw [heq]
    exact S.mul_mem h₁ h₂
  one_mem' := by show r * (1 : D) * r⁻¹ ∈ S; simp [S.one_mem]
  inv_mem' {g} hg := by
    show r * ((g⁻¹ : P) : D) * r⁻¹ ∈ S
    have heq : r * ((g⁻¹ : P) : D) * r⁻¹ = (r * (g : D) * r⁻¹)⁻¹ := by
      rw [Subgroup.coe_inv]; group
    rw [heq]
    exact S.inv_mem hg

/-- The conjugation homomorphism `P ∩ r⁻¹ S r →* S` sending `g ↦ r g r⁻¹`. -/
def conjToS (r : D) : conjSubgroup S P r →* S where
  toFun g := ⟨r * (g.1 : D) * r⁻¹, g.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g₁ g₂ := Subtype.ext (by simp [mul_assoc])

/-- The image subgroup `(r P r⁻¹) ∩ S ≤ S` of `conjToS S P r`. -/
def conjImageInS (r : D) : Subgroup S := (conjToS S P r).range

lemma conjToS_injective (r : D) : Function.Injective (conjToS S P r) := by
  intro g₁ g₂ h
  have h1 : r * (g₁.1 : D) * r⁻¹ = r * (g₂.1 : D) * r⁻¹ := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h1)))

/-- The isomorphism `P ∩ r⁻¹ S r ≃* (r P r⁻¹) ∩ S`. -/
def conjMulEquiv (r : D) : conjSubgroup S P r ≃* conjImageInS S P r :=
  MulEquiv.ofBijective ((conjToS S P r).rangeRestrict)
    ⟨fun _ _ h ↦ conjToS_injective S P r (congrArg Subtype.val h),
      (conjToS S P r).rangeRestrict_surjective⟩

/-- **Mackey double-coset decomposition** of `(Representation.coind S.subtype ρ).asModule`
restricted to `P ≤ D`, as a `ℤ[P]`-linear equivalence onto the product over `S \ D / P` of the
coinduced `P`-modules from `P ∩ r⁻¹ S r`. -/
def coindResEquivPi (ρ : Representation ℤ S M) :
    letI : Module ℤ[P] (Representation.coind S.subtype ρ).asModule :=
      restrictSubgroupModule P (Representation.coind S.subtype ρ).asModule
    (Representation.coind S.subtype ρ).asModule ≃ₗ[ℤ[P]]
      (∀ o : DoubleCoset S P,
        (Representation.coind (conjSubgroup S P (Quotient.out o)).subtype
          (ρ.comp (conjToS S P (Quotient.out o)))).asModule) := by
  classical
  let _ : Module ℤ[P] (Representation.coind S.subtype ρ).asModule :=
    restrictSubgroupModule P (Representation.coind S.subtype ρ).asModule
  let coindD := Representation.coind S.subtype ρ
  let coindO (o : DoubleCoset S P) :=
    Representation.coind (conjSubgroup S P (Quotient.out o)).subtype
      (ρ.comp (conjToS S P (Quotient.out o)))
  -- Forward map on underlying functions.
  let toFun0 (f : Representation.coindV S.subtype ρ) (o : DoubleCoset S P) :
      Representation.coindV (conjSubgroup S P (Quotient.out o)).subtype
        (ρ.comp (conjToS S P (Quotient.out o))) :=
    ⟨fun g : P ↦ f.val (Quotient.out o * (g : D)), fun h g ↦ by
      dsimp only [Subgroup.coe_subtype]
      have heq : Quotient.out o * (((h.1 : P) : D) * (g : D)) =
          ((conjToS S P (Quotient.out o) h : S) : D) * (Quotient.out o * (g : D)) := by
        change Quotient.out o * ((h.1 : D) * (g : D)) =
          (Quotient.out o * (h.1 : D) * (Quotient.out o)⁻¹) * (Quotient.out o * (g : D))
        group
      rw [Subgroup.coe_mul, heq]
      exact f.property (conjToS S P (Quotient.out o) h) (Quotient.out o * (g : D))⟩
  -- Inverse map: choose `(s x, g x)` with `s x * out [x] * g x = x`.
  have hrep (x : D) : ∃ sg : S × P, (sg.1 : D) * Quotient.out (Quotient.mk (doubleCosetSetoid S P) x) *
      (sg.2 : D) = x := by
    have hrel : (doubleCosetSetoid S P).r (Quotient.out (Quotient.mk (doubleCosetSetoid S P) x)) x :=
      Quotient.exact (Quotient.out_eq _)
    obtain ⟨s, g, hsg⟩ := hrel
    exact ⟨(s, g), hsg⟩
  choose sg hsg using hrep
  have hwelldef (h : ∀ o : DoubleCoset S P,
      Representation.coindV (conjSubgroup S P (Quotient.out o)).subtype
        (ρ.comp (conjToS S P (Quotient.out o))))
      (o : DoubleCoset S P) (s₁ s₂ : S) (g₁ g₂ : P)
      (heq : (s₁ : D) * Quotient.out o * (g₁ : D) = (s₂ : D) * Quotient.out o * (g₂ : D)) :
      ρ s₁ ((h o).val g₁) = ρ s₂ ((h o).val g₂) := by
    have hmem : Quotient.out o * ((g₁ * g₂⁻¹ : P) : D) * (Quotient.out o)⁻¹ ∈ S := by
      have h1 : Quotient.out o * ((g₁ * g₂⁻¹ : P) : D) * (Quotient.out o)⁻¹ =
          ((s₁⁻¹ * s₂ : S) : D) := by
        have h2 : (s₁ : D) * Quotient.out o * (g₁ : D) * (g₂ : D)⁻¹ = (s₂ : D) * Quotient.out o := by
          rw [heq, mul_assoc, mul_inv_cancel, mul_one]
        rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv]
        have h3 := congrArg (fun z : D ↦ (s₁ : D)⁻¹ * z * (Quotient.out o)⁻¹) h2
        simpa [mul_assoc] using h3
      rw [h1]
      exact (s₁⁻¹ * s₂).property
    let q : conjSubgroup S P (Quotient.out o) := ⟨g₁ * g₂⁻¹, hmem⟩
    have hq_eq : conjToS S P (Quotient.out o) q = s₁⁻¹ * s₂ := by
      apply Subtype.ext
      change Quotient.out o * ((g₁ * g₂⁻¹ : P) : D) * (Quotient.out o)⁻¹ = ((s₁⁻¹ * s₂ : S) : D)
      have h2 : (s₁ : D) * Quotient.out o * (g₁ : D) * (g₂ : D)⁻¹ = (s₂ : D) * Quotient.out o := by
        rw [heq, mul_assoc, mul_inv_cancel, mul_one]
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv]
      have h3 := congrArg (fun z : D ↦ (s₁ : D)⁻¹ * z * (Quotient.out o)⁻¹) h2
      simpa [mul_assoc] using h3
    have hprop := (h o).property q g₂
    simp only [Subgroup.coe_subtype] at hprop
    have hmul : ((q : conjSubgroup S P (Quotient.out o)).1 : P) * g₂ = g₁ := by
      change (g₁ * g₂⁻¹) * g₂ = g₁; group
    rw [hmul] at hprop
    change (h o).val g₁ = ρ (conjToS S P (Quotient.out o) q) ((h o).val g₂) at hprop
    rw [hprop, hq_eq, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  let invFun0 (h : ∀ o : DoubleCoset S P,
      Representation.coindV (conjSubgroup S P (Quotient.out o)).subtype
        (ρ.comp (conjToS S P (Quotient.out o)))) :
      Representation.coindV S.subtype ρ :=
    ⟨fun x ↦ ρ (sg x).1 ((h (Quotient.mk (doubleCosetSetoid S P) x)).val (sg x).2), fun s x ↦ by
      dsimp only [Subgroup.coe_subtype]
      have hmk : Quotient.mk (doubleCosetSetoid S P) ((s : D) * x) =
          Quotient.mk (doubleCosetSetoid S P) x :=
        Quotient.sound ⟨s⁻¹, 1, by simp⟩
      have h1 : (((sg ((s : D) * x)).1 : S) : D) *
            Quotient.out (Quotient.mk (doubleCosetSetoid S P) x) * ((sg ((s : D) * x)).2 : D) =
          (((s * (sg x).1 : S) : D)) *
            Quotient.out (Quotient.mk (doubleCosetSetoid S P) x) * ((sg x).2 : D) := by
        have ha := hsg ((s : D) * x)
        rw [hmk] at ha
        rw [ha, Subgroup.coe_mul, mul_assoc, mul_assoc, ← mul_assoc ((sg x).1 : D), hsg x]
      have h2 := hwelldef h (Quotient.mk (doubleCosetSetoid S P) x) (sg ((s : D) * x)).1
        (s * (sg x).1) (sg ((s : D) * x)).2 (sg x).2 h1
      rw [hmk]
      simpa [map_mul] using h2⟩
  -- Assemble the `ℤ`-linear equivalence, then upgrade to `ℤ[P]`-linear.
  let toFun (x : coindD.asModule) (o : DoubleCoset S P) : (coindO o).asModule :=
    (coindO o).asModuleEquiv.symm (toFun0 (coindD.asModuleEquiv x) o)
  let invFun (y : ∀ o : DoubleCoset S P, (coindO o).asModule) : coindD.asModule :=
    coindD.asModuleEquiv.symm (invFun0 (fun o ↦ (coindO o).asModuleEquiv (y o)))
  have hadd (x₁ x₂ : coindD.asModule) : toFun (x₁ + x₂) = toFun x₁ + toFun x₂ := by
    funext o
    dsimp only [toFun, Pi.add_apply]
    rw [← map_add]
    congr 1
  have hsingle (g : P) (c : ℤ) (x : coindD.asModule) :
      toFun (@HSMul.hSMul ℤ[P] coindD.asModule coindD.asModule
        (@instHSMul _ _ (restrictSubgroupModule P coindD.asModule).toSMul)
        (MonoidAlgebra.single g c) x) = MonoidAlgebra.single g c • toFun x := by
    have hsplit_l : @HSMul.hSMul ℤ[P] coindD.asModule coindD.asModule
        (@instHSMul _ _ (restrictSubgroupModule P coindD.asModule).toSMul)
        (MonoidAlgebra.single g c) x =
        c • (@HSMul.hSMul ℤ[P] coindD.asModule coindD.asModule
          (@instHSMul _ _ (restrictSubgroupModule P coindD.asModule).toSMul)
          (MonoidAlgebra.single g (1 : ℤ)) x) := by
      change (MonoidAlgebra.mapDomainRingHom ℤ P.subtype (MonoidAlgebra.single g c)) • x =
        c • ((MonoidAlgebra.mapDomainRingHom ℤ P.subtype (MonoidAlgebra.single g 1)) • x)
      simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
      rw [← smul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hsplit_r : MonoidAlgebra.single g c • toFun x =
        c • (MonoidAlgebra.single g (1 : ℤ) • toFun x) := by
      rw [← smul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hto_zsmul (k : ℤ) (z : coindD.asModule) : toFun (k • z) = k • toFun z := by
      funext o
      dsimp only [toFun, Pi.smul_apply]
      rw [← map_zsmul]
      congr 1
    rw [hsplit_l, hsplit_r, hto_zsmul]
    congr 1
    funext o
    dsimp only [toFun, Pi.smul_apply]
    rw [restrictSubgroup_single_smul, asModule_single_smul, asModule_single_smul,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    congr 1
    apply Subtype.ext
    funext h
    change (coindD.asModuleEquiv x).val (Quotient.out o * (h : D) * (g : D)) =
      (coindD.asModuleEquiv x).val (Quotient.out o * ((h * g : P) : D))
    rw [Subgroup.coe_mul, mul_assoc]
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        apply coindD.asModuleEquiv.injective
        dsimp only [invFun, toFun]
        rw [LinearEquiv.apply_symm_apply]
        apply Subtype.ext
        funext d
        change ρ (sg d).1 (((coindO _).asModuleEquiv ((coindO _).asModuleEquiv.symm
          (toFun0 (coindD.asModuleEquiv x) _))).val (sg d).2) = (coindD.asModuleEquiv x).val d
        rw [LinearEquiv.apply_symm_apply]
        change ρ (sg d).1 ((coindD.asModuleEquiv x).val (Quotient.out _ * ((sg d).2 : D))) = _
        rw [← (coindD.asModuleEquiv x).property (sg d).1, ← mul_assoc]
        simp only [Subgroup.coe_subtype, hsg d]
      right_inv := fun y ↦ by
        funext o
        apply (coindO o).asModuleEquiv.injective
        dsimp only [toFun, invFun]
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        apply Subtype.ext
        funext g
        let d : D := Quotient.out o * (g : D)
        have hmk : Quotient.mk (doubleCosetSetoid S P) d = o := by
          have h1 : Quotient.mk (doubleCosetSetoid S P) d =
              Quotient.mk (doubleCosetSetoid S P) (Quotient.out o) :=
            Quotient.sound ⟨1, g⁻¹, by simp [d, mul_assoc]⟩
          rw [h1, Quotient.out_eq]
        change ρ (sg d).1 (((coindO (Quotient.mk (doubleCosetSetoid S P) d)).asModuleEquiv
          (y (Quotient.mk (doubleCosetSetoid S P) d))).val (sg d).2) =
          ((coindO o).asModuleEquiv (y o)).val g
        have heq : ((sg d).1 : D) * Quotient.out o * ((sg d).2 : D) =
            ((1 : S) : D) * Quotient.out o * (g : D) := by
          have ha := hsg d
          rw [hmk] at ha
          simpa [d] using ha
        have hw := hwelldef (fun o' ↦ (coindO o').asModuleEquiv (y o')) o (sg d).1 1 (sg d).2 g heq
        rw [hmk]
        simpa using hw
      map_add' := hadd
      map_smul' := fun r x ↦ by
        induction r using MonoidAlgebra.induction_linear with
        | zero =>
          change toFun 0 = 0
          funext o
          dsimp only [toFun, Pi.zero_apply]
          rw [map_zero]
          have hz : toFun0 0 o = 0 := Subtype.ext (funext fun _ ↦ rfl)
          rw [hz, map_zero]
        | add r₁ r₂ hr₁ hr₂ =>
          simp only [RingHom.id_apply] at hr₁ hr₂ ⊢
          rw [add_smul, add_smul, hadd, hr₁, hr₂]
        | single g c =>
          exact hsingle g c x }

/-- **Mackey–Shapiro for `H¹` on `Rep.ind S.subtype (Rep.of ρ)`:**
if `H¹(Q, ρ) = 0` for every conjugate intersection `Q = (r P r⁻¹) ∩ S ≤ S`, then
`H¹(P, (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule) = 0`. -/
theorem h1Vanishes_ind [S.FiniteIndex] (ρ : Representation ℤ S M)
    (h1 : ∀ (r : D) (z : conjImageInS S P r → M),
      (∀ g h : conjImageInS S P r, z (g * h) = z g + ρ (g : S) (z h)) →
      ∃ m : M, ∀ g : conjImageInS S P r, z g = ρ (g : S) m - m) :
    @New.Selmer.H1Vanishes ℤ P _ _ (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule _
      (restrictSubgroupModule P (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule) := by
  classical
  let _ : Module ℤ[P] (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule :=
    restrictSubgroupModule P (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule
  let _ : Module ℤ[P] (Representation.coind S.subtype ρ).asModule :=
    restrictSubgroupModule P (Representation.coind S.subtype ρ).asModule
  let e₁ : (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule ≃ₗ[ℤ[P]]
      (Representation.coind S.subtype ρ).asModule :=
    restrictSubgroupLinearEquiv P
      (Rep.toModuleMonoidAlgebra.mapIso (Rep.indCoindIso (Rep.of ρ))).toLinearEquiv
  let e := e₁.trans (coindResEquivPi S P ρ)
  refine h1Vanishes_of_linearEquiv e.symm (h1Vanishes_pi fun o ↦ ?_)
  let r : D := Quotient.out o
  let Q := conjSubgroup S P r
  let τ := ρ.comp (conjToS S P r)
  have h1Q : ∀ z : Q → M, (∀ g h : Q, z (g * h) = z g + τ g (z h)) →
      ∃ m : M, ∀ g : Q, z g = τ g m - m := by
    intro z hz
    let eQ := conjMulEquiv S P r
    obtain ⟨m, hm⟩ := h1 r (fun q ↦ z (eQ.symm q)) fun g h ↦ by
      have h0 := hz (eQ.symm g) (eQ.symm h)
      rw [← map_mul] at h0
      have hcoe : conjToS S P r (eQ.symm g) = (g : S) := by
        have h1 : (eQ (eQ.symm g) : S) = (g : S) := congrArg Subtype.val (eQ.apply_symm_apply g)
        exact h1
      simpa [τ, hcoe] using h0
    refine ⟨m, fun g ↦ ?_⟩
    have h0 := hm (eQ g)
    rw [eQ.symm_apply_apply] at h0
    exact h0
  have h1coind := h1_coind_eq_zero Q τ h1Q
  intro z hz
  obtain ⟨f, hf⟩ := h1coind (fun g ↦ (Representation.coind Q.subtype τ).asModuleEquiv (z g))
    fun g h ↦ by
      have h0 := congrArg (Representation.coind Q.subtype τ).asModuleEquiv (hz g h)
      rw [map_add, asModule_single_smul, LinearEquiv.apply_symm_apply] at h0
      exact h0
  refine ⟨(Representation.coind Q.subtype τ).asModuleEquiv.symm f, fun g ↦
    (Representation.coind Q.subtype τ).asModuleEquiv.injective ?_⟩
  rw [map_sub, asModule_single_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact hf g

/-- **Mackey–Shapiro for `H²` on `Rep.ind S.subtype (Rep.of ρ)`:**
if `H²(Q, ρ) = 0` for every conjugate intersection `Q = (r P r⁻¹) ∩ S ≤ S`, then
`H²(P, (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule) = 0`. -/
theorem h2Vanishes_ind [S.FiniteIndex] (ρ : Representation ℤ S M)
    (h2 : ∀ (r : D) (F : conjImageInS S P r × conjImageInS S P r → M),
      (∀ g h k : conjImageInS S P r,
        ρ (g : S) (F (h, k)) - F (g * h, k) + F (g, h * k) - F (g, h) = 0) →
      ∃ c : conjImageInS S P r → M, ∀ g h : conjImageInS S P r,
        F (g, h) = ρ (g : S) (c h) - c (g * h) + c g) :
    @New.Selmer.H2Vanishes ℤ P _ _ (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule _
      (restrictSubgroupModule P (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule) := by
  classical
  let _ : Module ℤ[P] (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule :=
    restrictSubgroupModule P (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule
  let _ : Module ℤ[P] (Representation.coind S.subtype ρ).asModule :=
    restrictSubgroupModule P (Representation.coind S.subtype ρ).asModule
  let e₁ : (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule ≃ₗ[ℤ[P]]
      (Representation.coind S.subtype ρ).asModule :=
    restrictSubgroupLinearEquiv P
      (Rep.toModuleMonoidAlgebra.mapIso (Rep.indCoindIso (Rep.of ρ))).toLinearEquiv
  let e := e₁.trans (coindResEquivPi S P ρ)
  refine h2Vanishes_of_linearEquiv e.symm (h2Vanishes_pi fun o ↦ ?_)
  let r : D := Quotient.out o
  let Q := conjSubgroup S P r
  let τ := ρ.comp (conjToS S P r)
  have h2Q : ∀ F : Q × Q → M,
      (∀ g h k : Q, τ g (F (h, k)) - F (g * h, k) + F (g, h * k) - F (g, h) = 0) →
      ∃ c : Q → M, ∀ g h : Q, F (g, h) = τ g (c h) - c (g * h) + c g := by
    intro F hF
    let eQ := conjMulEquiv S P r
    obtain ⟨c, hc⟩ := h2 r (fun p ↦ F (eQ.symm p.1, eQ.symm p.2)) fun g h k ↦ by
      have h0 := hF (eQ.symm g) (eQ.symm h) (eQ.symm k)
      rw [← map_mul, ← map_mul] at h0
      have hcoe : conjToS S P r (eQ.symm g) = (g : S) :=
        congrArg Subtype.val (eQ.apply_symm_apply g)
      simpa [τ, hcoe] using h0
    refine ⟨fun g ↦ c (eQ g), fun g h ↦ ?_⟩
    have h0 := hc (eQ g) (eQ h)
    rw [eQ.symm_apply_apply, eQ.symm_apply_apply, ← map_mul] at h0
    exact h0
  have h2coind := h2_coind_eq_zero Q τ h2Q
  intro F hF
  obtain ⟨c, hc⟩ := h2coind (fun p ↦ (Representation.coind Q.subtype τ).asModuleEquiv (F p))
    fun g h k ↦ by
      have h0 := congrArg (Representation.coind Q.subtype τ).asModuleEquiv (hF g h k)
      rw [map_sub, map_add, map_sub, map_zero, asModule_single_smul,
        LinearEquiv.apply_symm_apply] at h0
      exact h0
  refine ⟨fun g ↦ (Representation.coind Q.subtype τ).asModuleEquiv.symm (c g), fun g h ↦
    (Representation.coind Q.subtype τ).asModuleEquiv.injective ?_⟩
  rw [map_add, map_sub, asModule_single_smul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact hc g h

/-- **Mackey–Shapiro for `Ĥ⁰` on `Rep.ind S.subtype (Rep.of ρ)`:**
if `Ĥ⁰(Q, ρ) = 0` for every conjugate intersection `Q = (r P r⁻¹) ∩ S ≤ S`, then
`Ĥ⁰(P, (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule) = 0`. -/
theorem h0TateVanishes_ind [Fintype P] [S.FiniteIndex] (ρ : Representation ℤ S M)
    (h0 : ∀ (r : D) [Fintype (conjImageInS S P r)] (m : M),
      (∀ q : conjImageInS S P r, ρ (q : S) m = m) →
      ∃ u : M, ∑ q : conjImageInS S P r, ρ (q : S) u = m) :
    @H0TateVanishes P (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule _ _ _
      (restrictSubgroupModule P (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule) := by
  classical
  let _ : Module ℤ[P] (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule :=
    restrictSubgroupModule P (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule
  let _ : Module ℤ[P] (Representation.coind S.subtype ρ).asModule :=
    restrictSubgroupModule P (Representation.coind S.subtype ρ).asModule
  let e₁ : (Rep.ind S.subtype (Rep.of ρ)).ρ.asModule ≃ₗ[ℤ[P]]
      (Representation.coind S.subtype ρ).asModule :=
    restrictSubgroupLinearEquiv P
      (Rep.toModuleMonoidAlgebra.mapIso (Rep.indCoindIso (Rep.of ρ))).toLinearEquiv
  let e := e₁.trans (coindResEquivPi S P ρ)
  refine h0TateVanishes_of_linearEquiv e.symm (h0TateVanishes_pi fun o ↦ ?_)
  let r : D := Quotient.out o
  let Q := conjSubgroup S P r
  let _ : Fintype Q := Fintype.ofFinite _
  have : Finite (conjImageInS S P r) := Finite.of_equiv Q (conjMulEquiv S P r).toEquiv
  let _ : Fintype (conjImageInS S P r) := Fintype.ofFinite _
  let τ := ρ.comp (conjToS S P r)
  have h0Q : ∀ m : M, (∀ q : Q, τ q m = m) → ∃ u : M, ∑ q : Q, τ q u = m := by
    intro m hm
    let eQ := conjMulEquiv S P r
    obtain ⟨u, hu⟩ := h0 r m fun q ↦ by
      have hcoe : conjToS S P r (eQ.symm q) = (q : S) :=
        congrArg Subtype.val (eQ.apply_symm_apply q)
      simpa [τ, hcoe] using hm (eQ.symm q)
    refine ⟨u, ?_⟩
    have hreidx : ∑ q : Q, τ q u = ∑ q : conjImageInS S P r, ρ (q : S) u :=
      Equiv.sum_comp eQ.toEquiv (fun q : conjImageInS S P r ↦ ρ (q : S) u)
    exact hreidx.trans hu
  have h0coind := h0Tate_coind_eq_zero Q τ h0Q
  intro x hx
  obtain ⟨f₀, hf₀⟩ := h0coind ((Representation.coind Q.subtype τ).asModuleEquiv x) fun g ↦ by
    have h1 := congrArg (Representation.coind Q.subtype τ).asModuleEquiv (hx g)
    rw [asModule_single_smul, LinearEquiv.apply_symm_apply] at h1
    exact h1
  refine ⟨(Representation.coind Q.subtype τ).asModuleEquiv.symm f₀,
    (Representation.coind Q.subtype τ).asModuleEquiv.injective ?_⟩
  rw [map_sum]
  have hterm (g : P) : (Representation.coind Q.subtype τ).asModuleEquiv
      (MonoidAlgebra.single g (1 : ℤ) • (Representation.coind Q.subtype τ).asModuleEquiv.symm f₀) =
      Representation.coind Q.subtype τ g f₀ := by
    rw [asModule_single_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp_rw [hterm]
  exact hf₀

end MackeyShapiro

/-! ### Direct `H¹ = H² = 0` transfer to the upper kernel of `localGlobalSquare` (and any assembled square) -/

section UpperKernelCohomology

private abbrev upperIndTerm {D : Type} [Group D] [TopologicalSpace D] {J : Type} (S : J → Subgroup D)
    [∀ j, Fintype (S j)]
    {LP : J → Type} [∀ j, AddCommGroup (LP j)] [∀ j, TopologicalSpace (LP j)]
    [∀ j, DiscreteTopology (LP j)]
    {τ : ∀ j, Representation ℤ (S j) (LP j)} (p : ∀ j, New.Z2 (τ j)) (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (action (p j)))).ρ.asModule

private local instance instUpperCohomAddCommGroup {D : Type} [Group D] [TopologicalSpace D] {J : Type} (S : J → Subgroup D)
    [∀ j, Fintype (S j)]
    {LP : J → Type} [∀ j, AddCommGroup (LP j)] [∀ j, TopologicalSpace (LP j)]
    [∀ j, DiscreteTopology (LP j)]
    {τ : ∀ j, Representation ℤ (S j) (LP j)} (p : ∀ j, New.Z2 (τ j)) :
    ∀ j, AddCommGroup (upperIndTerm S p j) := fun _ ↦ inferInstance

private local instance instUpperCohomModule {D : Type} [Group D] [TopologicalSpace D] {J : Type} (S : J → Subgroup D)
    [∀ j, Fintype (S j)]
    {LP : J → Type} [∀ j, AddCommGroup (LP j)] [∀ j, TopologicalSpace (LP j)]
    [∀ j, DiscreteTopology (LP j)]
    {τ : ∀ j, Representation ℤ (S j) (LP j)} (p : ∀ j, New.Z2 (τ j)) :
    ∀ j, Module ℤ[D] (upperIndTerm S p j) := fun _ ↦ inferInstance

private abbrev lowerIndTerm {D : Type} [Group D] {J : Type} (S : J → Subgroup D) (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (Representation.leftRegular ℤ (S j)))).ρ.asModule

private local instance instUpperCohomLowerAdd {D : Type} [Group D] {J : Type} (S : J → Subgroup D) :
    ∀ j, AddCommGroup (lowerIndTerm S j) := fun _ ↦ inferInstance

private local instance instUpperCohomLowerMod {D : Type} [Group D] {J : Type} (S : J → Subgroup D) :
    ∀ j, Module ℤ[D] (lowerIndTerm S j) := fun _ ↦ inferInstance

/-- **Master cohomological triviality theorem for the upper kernel `ker v` of ANY assembled
Ritter–Weiss Tate square** (covering `erh-18`'s `localGlobalSquare` AND any enlarged
`layerAuxiliarySquare` with arbitrary auxiliary unramified orbits!):

Given:
1. ordinary surjectivity `hv : Function.Surjective v` (NO separate invariant surjectivity!),
2. `H¹(P, U) = H²(P, U) = 0` on the residual unit module `U`,
3. local class-formation axioms on `(S j, p j)` at every conjugate intersection
   `Q = (r P r⁻¹) ∩ S j ≤ S j` (`H¹(Q, P j) = 0`, `[p j |_Q]` generates `H²(Q, P j)` of order
   divisible by `|Q|`),
4. global class-formation axioms on `(D, F)` at `P` (`H¹(P, C) = 0`, `|P| ∣ ord [F|_P]`, and
   Tate–Nakayama surjectivity `P → Ĥ⁰(P, C)`),

we conclude `H1Vanishes ℤ P (ker v) ∧ H2Vanishes ℤ P (ker v)` — feeding directly into
`New.Selmer.projective_of_sylow_h1_h2` (`NakayamaTateProjective.lean`) at BOTH odd `ℓ` and `ℓ = 2`! -/
theorem h1_h2_ker_assembled_v {D : Type} [Group D] [Fintype D] [DecidableEq D] [TopologicalSpace D]
    {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    {σ : Representation ℤ D C} (F : New.Z2 σ)
    {J : Type} (S : J → Subgroup D) [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {LP : J → Type} [∀ j, AddCommGroup (LP j)] [∀ j, TopologicalSpace (LP j)]
    [∀ j, DiscreteTopology (LP j)]
    {τ : ∀ j, Representation ℤ (S j) (LP j)} (p : ∀ j, New.Z2 (τ j))
    {U : Type} [AddCommGroup U] [Module ℤ[D] U]
    (v : (U × ∀ j, upperIndTerm S p j) →ₗ[ℤ[D]] (action F).asModule)
    (hv : Function.Surjective v)
    (P : Subgroup D) [Fintype P]
    (h1U : @New.Selmer.H1Vanishes ℤ P _ _ U _ (restrictSubgroupModule P U))
    (h2U : @New.Selmer.H2Vanishes ℤ P _ _ U _ (restrictSubgroupModule P U))
    (h1Loc : ∀ (j : J) (r : D) (z : conjImageInS (S j) P r → LP j),
      (∀ g h : conjImageInS (S j) P r, z (g * h) = z g + τ j (g : S j) (z h)) →
      ∃ m : LP j, ∀ g : conjImageInS (S j) P r, z g = τ j (g : S j) m - m)
    (hordLoc : ∀ (j : J) (r : D) (k : ℤ) (c : conjImageInS (S j) P r → LP j),
      (∀ g h : conjImageInS (S j) P r,
        k • (p j).val ((g : S j), (h : S j)) = τ j (g : S j) (c h) - c (g * h) + c g) →
      (Nat.card (conjImageInS (S j) P r) : ℤ) ∣ k)
    (hgenLoc : ∀ (j : J) (r : D) (u : conjImageInS (S j) P r × conjImageInS (S j) P r → LP j),
      (∀ g h k : conjImageInS (S j) P r,
        τ j (g : S j) (u (h, k)) - u (g * h, k) + u (g, h * k) - u (g, h) = 0) →
      ∃ (k : ℤ) (c : conjImageInS (S j) P r → LP j), ∀ g h : conjImageInS (S j) P r,
        u (g, h) = k • (p j).val ((g : S j), (h : S j)) +
          (τ j (g : S j) (c h) - c (g * h) + c g))
    (h1Glob : ∀ z : P → C, (∀ g h : P, z (g * h) = z g + σ (g : D) (z h)) →
      ∃ m : C, ∀ g : P, z g = σ (g : D) m - m)
    (hordGlob : ∀ (k : ℤ) (c : P → C),
      (∀ g h : P, k • F.val ((g : D), (h : D)) = σ (g : D) (c h) - c (g * h) + c g) →
      (Nat.card P : ℤ) ∣ k)
    (htnGlob : ∀ m : C, (∀ g : P, σ (g : D) m = m) →
      ∃ (a : P → ℤ) (m₁ : C),
        m = (∑ g : P, σ (g : D) m₁) + ∑ h : P, a h • ∑ g : P, F.val ((g : D), (h : D))) :
    @New.Selmer.H1Vanishes ℤ P _ _ (LinearMap.ker v) _ (restrictSubgroupModule P (LinearMap.ker v)) ∧
      @New.Selmer.H2Vanishes ℤ P _ _ (LinearMap.ker v) _
        (restrictSubgroupModule P (LinearMap.ker v)) := by
  let _ : ∀ j, (S j).FiniteIndex := fun _ ↦ Subgroup.finiteIndex_of_finite_quotient
  let B := U × ∀ j, upperIndTerm S p j
  let _ : Module ℤ[P] U := restrictSubgroupModule P U
  let _ : ∀ j, Module ℤ[P] (upperIndTerm S p j) := fun j ↦ restrictSubgroupModule P _
  let _ : Module ℤ[P] B := restrictSubgroupModule P B
  let _ : Module ℤ[P] (action F).asModule := restrictSubgroupModule P (action F).asModule
  let _ : Module ℤ[P] (LinearMap.ker v) := restrictSubgroupModule P (LinearMap.ker v)
  -- Identify `restrictSubgroupModule P B` with the product/pi of restricted modules.
  let eB : B ≃ₗ[ℤ[P]] (U × ∀ j, upperIndTerm S p j) :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ rfl }
  have h1B : New.Selmer.H1Vanishes ℤ P B := by
    refine h1Vanishes_of_linearEquiv eB.symm (h1Vanishes_prod h1U (h1Vanishes_pi fun j ↦ ?_))
    exact h1Vanishes_ind (S j) P (action (p j)) fun r ↦
      h1_tateAction_eq_zero (p j) (conjImageInS (S j) P r) (h1Loc j r) (hordLoc j r)
  have h2B : New.Selmer.H2Vanishes ℤ P B := by
    refine h2Vanishes_of_linearEquiv eB.symm (h2Vanishes_prod h2U (h2Vanishes_pi fun j ↦ ?_))
    exact h2Vanishes_ind (S j) P (action (p j)) fun r ↦
      h2_tateAction_eq_zero (p j) (conjImageInS (S j) P r) (hgenLoc j r)
  have h1C : New.Selmer.H1Vanishes ℤ P (action F).asModule :=
    h1Vanishes_tateAction F P h1Glob hordGlob
  have h0C : H0TateVanishes P (action F).asModule :=
    h0TateVanishes_tateAction F P htnGlob
  have hker := h1_h2_ker_of_surjective_of_h0Tate (restrictSubgroupLinearMap P v) hv h1B h2B h1C h0C
  exact ⟨h1Vanishes_of_linearEquiv (kerRestrictSubgroupEquiv P v) hker.1,
    h2Vanishes_of_linearEquiv (kerRestrictSubgroupEquiv P v) hker.2⟩

/-- Direct instantiation of `h1_h2_ker_assembled_v` on `erh-18`'s `localGlobalSquare`. -/
theorem h1_h2_ker_localGlobalSquare_v {D : Type} [Group D] [Fintype D] [DecidableEq D]
    [TopologicalSpace D]
    {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    {σ : Representation ℤ D C} (F : New.Z2 σ)
    {J : Type} [Fintype J] (S : J → Subgroup D) [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {LP : J → Type} [∀ j, AddCommGroup (LP j)] [∀ j, TopologicalSpace (LP j)]
    [∀ j, DiscreteTopology (LP j)]
    {τ : ∀ j, Representation ℤ (S j) (LP j)} (p : ∀ j, New.Z2 (τ j))
    (v : ∀ j, (τ j).IntertwiningMap (σ.comp (S j).subtype))
    (h : ∀ j, CompatibleClasses (p j) F (subgroupIncl (S j)) (v j))
    {U : Type} [AddCommGroup U] [Module ℤ[D] U] (u : U →ₗ[ℤ[D]] σ.asModule)
    (hv : Function.Surjective (localGlobalSquare F S p v h u).v)
    (P : Subgroup D) [Fintype P]
    (h1U : @New.Selmer.H1Vanishes ℤ P _ _ U _ (restrictSubgroupModule P U))
    (h2U : @New.Selmer.H2Vanishes ℤ P _ _ U _ (restrictSubgroupModule P U))
    (h1Loc : ∀ (j : J) (r : D) (z : conjImageInS (S j) P r → LP j),
      (∀ g h : conjImageInS (S j) P r, z (g * h) = z g + τ j (g : S j) (z h)) →
      ∃ m : LP j, ∀ g : conjImageInS (S j) P r, z g = τ j (g : S j) m - m)
    (hordLoc : ∀ (j : J) (r : D) (k : ℤ) (c : conjImageInS (S j) P r → LP j),
      (∀ g h : conjImageInS (S j) P r,
        k • (p j).val ((g : S j), (h : S j)) = τ j (g : S j) (c h) - c (g * h) + c g) →
      (Nat.card (conjImageInS (S j) P r) : ℤ) ∣ k)
    (hgenLoc : ∀ (j : J) (r : D) (u : conjImageInS (S j) P r × conjImageInS (S j) P r → LP j),
      (∀ g h k : conjImageInS (S j) P r,
        τ j (g : S j) (u (h, k)) - u (g * h, k) + u (g, h * k) - u (g, h) = 0) →
      ∃ (k : ℤ) (c : conjImageInS (S j) P r → LP j), ∀ g h : conjImageInS (S j) P r,
        u (g, h) = k • (p j).val ((g : S j), (h : S j)) +
          (τ j (g : S j) (c h) - c (g * h) + c g))
    (h1Glob : ∀ z : P → C, (∀ g h : P, z (g * h) = z g + σ (g : D) (z h)) →
      ∃ m : C, ∀ g : P, z g = σ (g : D) m - m)
    (hordGlob : ∀ (k : ℤ) (c : P → C),
      (∀ g h : P, k • F.val ((g : D), (h : D)) = σ (g : D) (c h) - c (g * h) + c g) →
      (Nat.card P : ℤ) ∣ k)
    (htnGlob : ∀ m : C, (∀ g : P, σ (g : D) m = m) →
      ∃ (a : P → ℤ) (m₁ : C),
        m = (∑ g : P, σ (g : D) m₁) + ∑ h : P, a h • ∑ g : P, F.val ((g : D), (h : D))) :
    @New.Selmer.H1Vanishes ℤ P _ _ (LinearMap.ker (localGlobalSquare F S p v h u).v) _
        (restrictSubgroupModule P (LinearMap.ker (localGlobalSquare F S p v h u).v)) ∧
      @New.Selmer.H2Vanishes ℤ P _ _ (LinearMap.ker (localGlobalSquare F S p v h u).v) _
        (restrictSubgroupModule P (LinearMap.ker (localGlobalSquare F S p v h u).v)) :=
  h1_h2_ker_assembled_v F S p (localGlobalSquare F S p v h u).v hv P h1U h2U
    h1Loc hordLoc hgenLoc h1Glob hordGlob htnGlob

end UpperKernelCohomology

end New.OddPart.RitterWeiss.Tate
