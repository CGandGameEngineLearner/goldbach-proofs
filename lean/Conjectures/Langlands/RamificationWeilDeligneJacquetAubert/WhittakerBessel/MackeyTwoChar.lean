
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.WhittakerBessel.CharacterNorm
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.WhittakerBessel.MackeyFiber
import Mathlib.LinearAlgebra.StdBasis

/-! Two-character Mackey coordinates. Evaluation uses the representative
`Quotient.out`. The inverse is independent of the factorization of each point
relative to that representative. Both characters enter with positive sign. -/


noncomputable section
namespace LFInfra.WhittakerBessel.Mackey
open DoubleCoset

variable {G : Type*} [Group G] {H J : Subgroup G} (χ : H →* ℂˣ) (η : J →* ℂˣ)

def space : Submodule ℂ (G → ℂ) :=
  { carrier := {f | ∀ (h : H) (g : G) (j : J), f (h * g * j) = (χ h : ℂ) * f g * (η j : ℂ)},
    zero_mem' := by intro h g j; simp, add_mem' := by
      intro f k hf hk h g j
      simp only [Pi.add_apply, hf h g j, hk h g j, mul_add, add_mul],
    smul_mem' := by
      intro a f hf h g j
      simp only [Pi.smul_apply, smul_eq_mul, hf h g j]
      ac_rfl }

/-- The stabilizer condition, written without membership transports. -/
def Compatible (g : G) : Prop := ∀ (h : H) (j : J), h * g = g * j → χ h = η j

theorem compatible_iff_intersection (g : G) :
    Compatible χ η g ↔ ∀ a : intersection H J g,
      χ ⟨a, ((mem_intersection H J g _).mp a.prop).1⟩ =
      η ⟨g⁻¹ * a * g, ((mem_intersection H J g _).mp a.prop).2⟩ := by
  constructor
  · intro hc a
    apply hc
    change (a : G) * g = g * (g⁻¹ * a * g)
    rw [mul_assoc g⁻¹, mul_inv_cancel_left]
  · intro hc h j he
    have hj : g⁻¹ * h * g = (j : G) := by rw [mul_assoc, he, inv_mul_cancel_left]
    let a : intersection H J g :=
      ⟨h, (mem_intersection H J g _).mpr ⟨h.prop, hj.symm ▸ j.prop⟩⟩
    exact (hc a).trans (congrArg η (Subtype.ext hj))

variable {χ η}

lemma compatible_of_ne_zero (f : space χ η) (g : G) (hf : f.val g ≠ 0) : Compatible χ η g := by
  intro h j he
  have l := f.prop h g 1
  have r := f.prop 1 g j
  simp only [Subgroup.coe_one, map_one, Units.val_one, mul_one, one_mul, he] at l r
  exact Units.ext (mul_right_cancel₀ hf (l.symm.trans (r.trans (mul_comm _ _))))

lemma weight_unique {g : G} (hc : Compatible χ η g) {a b : H} {i j : J}
    (e : a * g * i = b * g * j) : χ a * η i = χ b * η j := by
  have t := hc _ _ (compare_factors e)
  rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul,
    ← mul_assoc, ← mul_inv_eq_iff_eq_mul] at t
  exact t

lemma compatible_transport {g : G} (hc : Compatible χ η g) (a : H) (i : J) :
    Compatible χ η (a * g * i) := by
  intro h j he
  have t : ((h * a : H) : G) * g * i = a * g * ((i * j : J) : G) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc (h : G), mul_assoc (h : G),
      ← mul_assoc _ (i : G), he]
  have e := weight_unique hc t
  rw [map_mul, map_mul, ← mul_assoc, mul_assoc (χ h), mul_comm (χ h)] at e
  exact mul_left_cancel e

variable (χ η)

/-- Index set inside Mathlib's double quotient. -/
abbrev Good := {q : DoubleCoset.Quotient (H : Set G) J // Compatible χ η q.out}

theorem compatible_class (g : G) :
    Compatible χ η (mk H J g).out ↔ Compatible χ η g := by
  constructor
  · intro hc
    obtain ⟨h, hh, j, hj, e⟩ := DoubleCoset.eq.mp (out_eq' (mk H J g))
    rw [e]
    exact compatible_transport hc ⟨h, hh⟩ ⟨j, hj⟩
  · intro hc
    obtain ⟨h, hh, j, hj, e⟩ := mk_out_eq_mul H J g
    rw [e]
    exact compatible_transport hc ⟨h, hh⟩ ⟨j, hj⟩

open scoped Classical in
/-- Extend the coordinates by zero over incompatible classes. -/
def value (A : Good χ η → ℂ) (q : DoubleCoset.Quotient (H : Set G) J) : ℂ :=
  if h : Compatible χ η q.out then A ⟨q, h⟩ else 0

lemma decomposition (H J : Subgroup G) (x : G) :
    ∃ p : H × J, x = p.1 * (mk H J x).out * p.2 :=
  factors H J (mem_doubleCoset.mpr (DoubleCoset.eq.mp (out_eq' (mk H J x))))

def extend (A : Good χ η → ℂ) (x : G) : ℂ :=
  let p := (decomposition H J x).choose
  (χ p.1 : ℂ) * value χ η A (mk H J x) * (η p.2 : ℂ)

theorem extend_on (A : Good χ η → ℂ) (q : DoubleCoset.Quotient (H : Set G) J)
    (h : H) (j : J) :
    extend χ η A (h * q.out * j) = (χ h : ℂ) * value χ η A q * (η j : ℂ) := by
  let x : G := h * q.out * j
  have ex : mk H J x = q := by rw [show x = _ from rfl, mk_mul_mem, mk_mem_mul, out_eq']
  let p := (decomposition H J x).choose
  have ep : x = p.1 * (mk H J x).out * p.2 := (decomposition H J x).choose_spec
  change (χ p.1 : ℂ) * value χ η A (mk H J x) * (η p.2 : ℂ) = _
  rw [ex] at ep ⊢
  by_cases hc : Compatible χ η q.out
  · have t := congrArg Units.val (weight_unique hc
      (show (p.1 : G) * q.out * p.2 = h * q.out * j from ep.symm))
    rw [Units.val_mul, Units.val_mul] at t
    rw [mul_right_comm, t, mul_right_comm]
  · simp [value, hc]

lemma extend_mem (A : Good χ η → ℂ) : extend χ η A ∈ space χ η := by
  intro h x j
  let q := mk H J x
  obtain ⟨⟨a, i⟩, e⟩ : ∃ p : H × J, x = p.1 * q.out * p.2 := decomposition H J x
  change x = (a : G) * q.out * i at e
  rw [e, ← mul_assoc (h : G), ← mul_assoc (h : G), mul_assoc _ (i : G),
    ← Subgroup.coe_mul, ← Subgroup.coe_mul, extend_on, extend_on, map_mul, map_mul,
    Units.val_mul, Units.val_mul]
  simp only [mul_assoc]

/-- Restriction to compatible representatives with inverse given by weighted extension. -/
def equiv : space χ η ≃ₗ[ℂ] (Good χ η → ℂ) where
  toFun f q := f.val q.val.out
  invFun A := ⟨extend χ η A, extend_mem χ η A⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    let q := mk H J x
    let p := (decomposition H J x).choose
    have e : x = p.1 * q.out * p.2 := (decomposition H J x).choose_spec
    change extend χ η (fun r => f.val r.val.out) x = f.val x
    rw [e, extend_on, f.prop]
    by_cases hc : Compatible χ η q.out
    · simp [value, hc]
    · have hz : f.val q.out = 0 := by_contra fun hn => hc (compatible_of_ne_zero f _ hn)
      simp [value, hc, hz]
  right_inv A := by
    funext q
    have t := extend_on χ η A q.val 1 1
    simpa [value, q.prop] using t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compatible_iff_nonzero (x : G) :
    Compatible χ η x ↔ ∃ f : space χ η, f.val x ≠ 0 := by
  constructor
  · intro hx
    refine ⟨(equiv χ η).symm (fun _ => 1), ?_⟩
    change extend χ η (fun _ => 1) x ≠ 0
    have h := (compatible_class χ η x).mpr hx
    simp [extend, value, h, Units.ne_zero]
  · rintro ⟨f, hf⟩
    exact compatible_of_ne_zero f x hf

section Finite
variable [Finite G]

theorem finite_good : Finite (Good χ η) := by
  have : Finite (DoubleCoset.Quotient (H : Set G) J) :=
    Finite.of_surjective (mk H J) fun q => ⟨q.out, out_eq' q⟩
  infer_instance

/-- Normalized delta functions in the compatible coordinates. -/
def basis : Module.Basis (Good χ η) ℂ (space χ η) := by
  have := finite_good χ η
  exact (Pi.basisFun ℂ _).map (equiv χ η).symm

theorem basis_eval (q r : Good χ η) [DecidableEq (Good χ η)] :
    (basis χ η q).val r.val.out = if r = q then 1 else 0 := by
  have := finite_good χ η
  change equiv χ η (basis χ η q) r = _
  rw [basis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply,
    Pi.single_apply]

theorem basis_normalized (q : Good χ η) : (basis χ η q).val q.val.out = 1 := by
  classical
  rw [basis_eval, ite_eq_left rfl]

theorem basis_support (q : Good χ η) :
    Function.support (basis χ η q).val = doubleCoset q.val.out H J := by
  classical
  ext x
  change (basis χ η q).val x ≠ 0 ↔ x ∈ quotToDoubleCoset H J q.val
  rw [mem_quotToDoubleCoset_iff]
  constructor
  · intro hx
    let r : Good χ η := ⟨mk H J x, (compatible_class χ η x).mpr
      (compatible_of_ne_zero _ x hx)⟩
    by_contra he
    obtain ⟨p, hp⟩ := decomposition H J x
    have hz : (basis χ η q).val (mk H J x).out = 0 :=
      (basis_eval χ η q r).trans (ite_eq_right fun e => he (congrArg Subtype.val e))
    apply hx
    rw [hp, (basis χ η q).prop, hz, mul_zero, zero_mul]
  · intro he
    obtain ⟨p, hp⟩ := factors H J ((mem_quotToDoubleCoset_iff q.val x).mpr he)
    rw [hp, (basis χ η q).prop, basis_normalized, mul_one]
    exact mul_ne_zero (χ _).ne_zero (η _).ne_zero

/-- Local squared counting norm, also valid for a vector with other components. -/
theorem counting_norm (f : space χ η) (g : G) (hg : f.val g = 1)
    [Fintype (doubleCoset g H J)] :
    (∑ x : doubleCoset g H J, ‖f.val x‖ ^ 2) =
      (Nat.card H : ℝ) * Nat.card J / Nat.card (intersection H J g) := by
  have hn (x : doubleCoset g H J) : ‖f.val x‖ ^ 2 = 1 := by
    obtain ⟨p, hp⟩ := factors H J x.prop
    rw [hp, f.prop, hg, mul_one, norm_mul, character_norm, character_norm, mul_one, one_pow]
  simp only [hn, Finset.sum_const, Finset.card_univ, Nat.smul_one_eq_cast,
    ← Nat.card_eq_fintype_card]
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  exact_mod_cast doubleCoset_card H J g

theorem basis_norm (q : Good χ η) [Fintype (doubleCoset q.val.out H J)] :
    (∑ x : doubleCoset q.val.out H J, ‖(basis χ η q).val x‖ ^ 2) =
      (Nat.card H : ℝ) * Nat.card J / Nat.card (intersection H J q.val.out) :=
  counting_norm χ η _ _ (basis_normalized χ η q)

end Finite
end LFInfra.WhittakerBessel.Mackey
