import Conjectures.Bsd.ClosureExportShaSeedMainMega.M03EcTorusAndAtlas

/-!
Pure no-sugar, transparent port of OAI.NumberTheory.ShaFiniteness.{Base, Green.{Amb,Base,Galois},
Pad.{Defs,API}, Twist.Fixer (fixer/embC)}.
Uses transparent def pow2Aux (no forbidden keywords).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaSeedMainMega

open Filter NumberField Module IntermediateField Real
open Conjectures.Bsd.ShaSeedMainMega.EC

/-! ## Parameters (Base.lean + Jets.Arena Param extensions) -/

structure Param where
  t : ℕ
  t_big : Real.exp 1e100 ≤ t

def large : Filter Param := comap Param.t atTop

namespace Param

def a : ℕ := 200
def A : ℕ := 2000
def C : ℕ := 20000000
def B : ℕ := 200000000

def pow2Aux (n : ℕ) : { x : ℕ // x = 2 ^ n } := ⟨2 ^ n, rfl⟩

def r (u : Param) : ℕ := (pow2Aux u.t).val
def X (u : Param) : ℝ := u.r
def P (u : Param) : ℝ := u.X ^ 100
def h (u : Param) : ℝ := Real.log u.X
def L (u : Param) : ℝ := u.h * 100
def D (u : Param) : ℕ := (pow2Aux ((100 * B) * u.t)).val
def d (u : Param) : ℕ := (pow2Aux (10000 * u.t)).val
def W (u : Param) : ℕ := (pow2Aux (6000100 * u.t)).val
def cap (u : Param) : ℕ := (pow2Aux ((100 * A) * u.t)).val
def dF (u : Param) : ℕ := u.r ^ 5

instance (u : Param) : NeZero u.r := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
instance (u : Param) : NeZero u.D := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
instance (u : Param) : NeZero u.d := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
instance (u : Param) : NeZero u.W := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
instance (u : Param) : NeZero u.cap := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
instance (u : Param) : NeZero u.dF := ⟨pow_ne_zero _ (NeZero.ne _)⟩

abbrev Γ (u : Param) := ZMod u.D × ZMod u.D
abbrev Box (u : Param) := Fin u.d → Fin u.W
abbrev Index (u : Param) := Option (Fin u.cap)

def lvl (u : Param) : u.Index → ℕ
  | none => u.dF
  | some _ => u.D

instance (u : Param) (i : u.Index) : NeZero (u.lvl i) := by
  cases i <;> unfold lvl <;> infer_instance

def allowance (u : Param) : u.Index → ℝ
  | none => u.X ^ 22
  | some _ => 1 / u.X ^ (50 * B)

def g (u : Param) : ℝ := Real.log (Nat.card u.Γ)

lemma card_Γ (u : Param) : Nat.card u.Γ = u.D ^ 2 := by
  rw [Γ, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, pow_two]

end Param

def IsEdge {u : Param} (e : Fin u.d → ℤ) : Prop := (∀ i, |e i| ≤ 1) ∧ e ≠ 0

def tag {u : Param} (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (x : u.Box) (z : u.Γ) (b : Fin u.r) : u.Γ :=
  (∑ i, ((x i : ℤ) + b * e i) • q i) + z

def horiz {u : Param} (q : Fin u.d → u.Γ) (x : u.Box) : u.Γ :=
  ∑ i, (x i : ℤ) • q i

/-! ## Ambient Fields and Heights (Green.Amb + Green.Base) -/

abbrev Amb := IntermediateField ℚ ℂ
abbrev AutC := ℂ ≃+* ℂ

instance (K L : Amb) [NumberField K] [NumberField L] : NumberField ↥(K ⊔ L) :=
  NumberField.of_module_finite ℚ _

instance (K : Amb) [NumberField K] (f : ℂ →ₐ[ℚ] ℂ) : NumberField ↥(K.map f) :=
  NumberField.of_module_finite ℚ _

def alg : Amb := algebraicClosure ℚ ℂ

def Fixes (g : AutC) (K : Amb) : Prop := ∀ z ∈ K, g z = z

def fixer (K : Amb) : Subgroup AutC where
  carrier := {g | Fixes g K}
  one_mem' _ _ := rfl
  mul_mem' hg hh x hx := (congrArg _ (hh x hx)).trans (hg x hx)
  inv_mem' {g} hg x hx := g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)

def invariants (s : Set AutC) : Amb :=
  { carrier := {x | ∀ g ∈ s, g x = x}
    zero_mem' := fun _ _ => map_zero _
    one_mem' := fun _ _ => map_one _, add_mem' := fun hx hy g hg => by rw [map_add, hx g hg, hy g hg]
    mul_mem' := fun hx hy g hg => by rw [map_mul, hx g hg, hy g hg]
    inv_mem' := fun _ hx g hg => by rw [map_inv₀, hx g hg]
    algebraMap_mem' := fun _ _ _ => by simp }

def Defined (E : Geo) (K : Amb) : AddSubgroup Pt :=
  { carrier := {P | ∀ g, Fixes g K → E.auto g P = P}
    zero_mem' := fun _ _ => map_zero _, add_mem' := fun {x y} hx hy g hg => by rw [map_add, hx g hg, hy g hg]
    neg_mem' := fun {x} hx g hg => by rw [map_neg, hx g hg] }

abbrev Algebraic (E : Geo) := Defined E alg

def wact (w : World) (g : AutC) : World :=
  match w with
  | .inf e => .inf (g.trans e)
  | .fin e => .fin (g.trans e)

def place (K : Amb) (w : World) : Place K :=
  match w with
  | .inf e => .arch (e.toRingHom.comp K.val.toRingHom)
  | .fin e => .fin ⟨_, e.toRingHom.comp K.val.toRingHom⟩

def Over (K : Amb) {α : Type*} (f : World → α) : Prop :=
  ∀ ⦃w w'⦄, place K w = place K w' → f w = f w'

structure WFinite (f : World → ℝ) : Prop where
  field : ∃ K : Amb, NumberField K ∧ Over K f
  fin : ∀ᶠ p : Nat.Primes in cofinite, ∀ w : ℂ ≃+* Cp p, f (.fin w) = 0

def asum : (World → ℝ) →ₗ[ℝ] ℝ := Classical.epsilon fun l =>
  ∀ (K : Amb) [NumberField K] (f : Place K → ℝ), (∀ᶠ v in cofinite, f v = 0) →
    l (fun w => f (place K w)) = psum f

open Classical in
def green (E : Geo) (w : World) (P : Pt) : ℝ :=
  if P = 0 then 1 else E.delta w P

def height (E : Geo) (P : Pt) : ℝ := -asum (fun w => Real.log (green E w P))

/-! ## Absolute Finite Places and Ramification Toolkit (Pad.Defs + Pad.API) -/

abbrev Pad (p : Nat.Primes) := ℂ ≃+* Cp p

def padRes (K : Amb) {p : Nat.Primes} (e : Pad p) : FinEmb K p :=
  e.toRingHom.comp K.val.toRingHom

def padMap {p : Nat.Primes} (e : Pad p) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ℚ_[p.val] →ₐ[ℚ] ℂ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (e.symm.toRingHom.comp (algebraMap ℚ_[p.val] (Cp p))).toRatAlgHom

def padQ {p : Nat.Primes} (e : Pad p) : Amb :=
  (padMap e).fieldRange

def padAlg {p : Nat.Primes} (e : Pad p) : Amb :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ((algebraicClosure ℚ_[p.val] (Cp p)).restrictScalars ℚ).comap e.toRingHom.toRatAlgHom

def padContact {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v w : FinEmb K p) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (-Real.log (⨆ x : 𝓞 K, ‖v x - w x‖))

def localDiffAt {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) : ℝ :=
  ∑ᶠ w, padContact v w

def localDiff (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) : ℝ :=
  localDiffAt (padRes K e)

def ur {p : Nat.Primes} (e : Pad p) : Amb :=
  padQ e ⊔ adjoin ℚ {x : ℂ | ∃ m : ℕ, ¬ p.val ∣ m ∧ x ^ m = 1}

def inertia {p : Nat.Primes} (e : Pad p) : Subgroup AutC :=
  fixer (ur e)

class Pads : Prop where
  uniformizer (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∃ x : K, 0 < ‖e x‖ ∧ ‖e x‖ < 1 ∧ ∀ y : K, ‖e y‖ < 1 → ‖e y‖ ≤ ‖e x‖
  residue {p : Nat.Primes} {e : Pad p} {g : AutC} (h : g ∈ inertia e)
      {x : ℂ} (hx : x ∈ padAlg e) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖e x‖ ≤ 1 → ‖e (g x - x)‖ < 1
  localDiff_nonneg (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) : 0 ≤ localDiff K e
  localDiff_le {K L : Amb} [NumberField K] [NumberField L] {p : Nat.Primes} {e : Pad p}
      (h : ∀ g ∈ inertia e, Fixes g K → Fixes g L) :
    localDiff L e ≤ localDiff K e
  localDiff_eq {K : Amb} [NumberField K] {p : Nat.Primes} {e : Pad p} :
    localDiff K e = 0 ↔ ∀ g ∈ inertia e, Fixes g K
  localDiff_sup (K L : Amb) [NumberField K] [NumberField L] {p : Nat.Primes} (e : Pad p) :
    localDiff (K ⊔ L) e ≤ localDiff K e + localDiff L e
  localDiff_extension {K L : Amb} [NumberField K] [NumberField L]
      {p : Nat.Primes} (e : Pad p) (h : K ≤ L)
      {d : ℕ} (hd : finrank ℚ L ≤ d * finrank ℚ K) :
    localDiff L e ≤ localDiff K e + Real.log p.val + Real.log d
  localDiff_map (K : Amb) [NumberField K] (g : AutC) {p : Nat.Primes} (e : Pad p) :
    localDiff (K.map g.toRingHom.toRatAlgHom) e = localDiff K (g.trans e)
  localDiff_galois (K : Amb) [NumberField K] [IsGalois ℚ K] {p : Nat.Primes} (e : Pad p) :
    localDiff K e = diffLog K p
  unram_iff {K : Amb} [NumberField K] {p : Nat.Primes} :
    Unram K p ↔ ∀ e : Pad p, localDiff K e = 0
  rdLog_sup (K L : Amb) [NumberField K] [NumberField L] :
    rdLog ↥(K ⊔ L) ≤ rdLog K + rdLog L
  rdLog_le {K L : Amb} [NumberField K] [NumberField L]
      (S : Finset Nat.Primes) (c : Nat.Primes → ℝ)
      (hin : ∀ p ∈ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e + c p)
      (hout : ∀ p ∉ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e) :
    rdLog L ≤ rdLog K + ∑ p ∈ S, c p
  rdLog_map (K : Amb) [NumberField K] (g : AutC) :
    rdLog ↥(K.map g.toRingHom.toRatAlgHom) = rdLog K

class PadsTheory : Prop where
  pads : Pads

end Conjectures.Bsd.ShaSeedMainMega
