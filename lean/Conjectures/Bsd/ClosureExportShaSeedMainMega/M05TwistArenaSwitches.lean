import Conjectures.Bsd.ClosureExportShaSeedMainMega.M04BaseGreenPad

/-!
Pure no-sugar, transparent port of OAI.NumberTheory.ShaFiniteness.{Twist.{Defs,Class},
Jets.Arena, Switches}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaSeedMainMega

open Filter NumberField Module
open Conjectures.Bsd.ShaSeedMainMega.EC
open scoped BigOperators

/-! ## Twists by Cocycles and Cohomology Classes (Twist.Defs + Twist.Class) -/

structure Twist (E : Geo) where
  coc : AutC → Pt
  coc_mul (g h) : coc (g * h) = coc g + E.auto g (coc h)
  coc_alg (g) : coc g ∈ Algebraic E
  smooth : ∃ K : Amb, NumberField K ∧ ∀ g, Fixes g K → coc g = 0
  ctr {p : Nat.Primes} : Pad p → Pt
  cov {p} (e : Pad p) (g) : E.auto g (ctr (g.trans e)) + coc g = ctr e
  fix {p} (e : Pad p) (g) (h : Fixes g (padQ e)) : E.auto g (ctr e) + coc g = ctr e
  atInfinity : ∃ P : Pt, ∀ g : AutC, (∀ x : ℝ, g x = x) → E.auto g P + coc g = P

namespace Twist

variable {E : Geo} (T : Twist E)

def twist (g : AutC) (P : Pt) : Pt := E.auto g P + T.coc g

def Defined (K : Amb) (P : Pt) : Prop := ∀ g, Fixes g K → T.twist g P = P

def Killed (m : ℕ) : Prop := ∀ g, m • T.coc g = 0

def Hard (r : ℝ) : Prop :=
  ∀ (P : Pt) (S : Finset Pt), (∀ g, T.twist g P ∈ S) → r ≤ S.card

def field (K : Amb) (P : Pt) : Amb :=
  ⨅ (L : Amb) (_ : K ≤ L) (_ : T.Defined L P), L

def boundary (E : Geo) : Pt →+ (AutC → Pt) where
  toFun P g := E.auto g P - P
  map_zero' := funext fun g => by
    change E.auto g 0 - 0 = 0
    rw [map_zero, sub_zero]
  map_add' P Q := funext fun g => by
    change E.auto g (P + Q) - (P + Q) = (E.auto g P - P) + (E.auto g Q - Q)
    rw [map_add]
    abel

abbrev Class (E : Geo) := (AutC → Pt) ⧸ (boundary E).range

def mkClass (E : Geo) : (AutC → Pt) →+ Class E := QuotientAddGroup.mk' _

def toClass : Class E := mkClass E T.coc

abbrev period : ℕ := addOrderOf T.toClass

def scale (n : ℤ) : Twist E where
  coc := n • T.coc
  coc_mul g h := by simp [coc_mul, smul_add]
  coc_alg g := (Algebraic E).zsmul_mem (T.coc_alg g) n
  smooth := by
    obtain ⟨K, hK, h⟩ := T.smooth
    exact ⟨K, hK, fun g hg => by simp [h g hg]⟩
  ctr e := n • T.ctr e
  cov e g := by simp only [map_zsmul, Pi.smul_apply, ← smul_add, T.cov]
  fix e g h := by simp only [map_zsmul, Pi.smul_apply, ← smul_add, T.fix e g h]
  atInfinity := by
    obtain ⟨P, h⟩ := T.atInfinity
    exact ⟨n • P, fun g hg => by rw [map_zsmul, Pi.smul_apply, ← smul_add, h g hg]⟩

end Twist

/-! ## Arithmetic Arena and Switches (Jets.Arena + Switches) -/

structure Arena (E : Geo) (u : Param) (K : Amb) [NumberField K] [IsGalois ℚ K] where
  p : Nat.Primes
  p_good : E.Good p
  p_large : u.P ≤ Real.log p.val
  p_small : Real.log p.val ≤ 2 * u.P
  unram : Unram K p
  imag : ∃ i : K, i ^ 2 = -1
  theta : K
  theta_unit : ∀ q (v : FinEmb K q),
    letI : Fact q.val.Prime := ⟨q.property⟩
    ‖v theta‖ = 1
  theta_arch : ∀ v : Arch K, ‖v theta‖ ≤ Real.exp 1
  exc : Finset Nat.Primes
  exc_good : ∀ q ∉ exc, E.Good q
  exc_cost : (∑ q ∈ exc, diffLog K q) ≤ u.L ^ 2
  grid_le : grid u.D ≤ Defined E K
  iso : u.Γ ≃+ Grid u.D
  b15 : Pt
  b15_mem : b15 ∈ Defined E K
  b15_order : addOrderOf b15 = 15
  action : Gal(K/ℚ) → (u.Γ ≃+ u.Γ)
  action_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : Gal(K/ℚ)),
    IsInertia w (σ * τ⁻¹) → action σ = action τ

namespace Arena

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
  (B : Arena E u K)

def h (σ : Gal(K/ℚ)) : K := σ⁻¹ B.theta

def Hot (q : Nat.Primes) : Prop := q ∉ B.exc ∧ ¬ Unram K q

def Avoid (z : Pt) : Prop :=
  ∀ (q : Nat.Primes), q = B.p ∨ B.Hot q →
    ∀ (e : ℂ ≃+* Cp q) (k : ℕ), E.delta (.fin e) ((2 ^ k : ℕ) • z) = 1

def Follows {q : Nat.Primes} (w : FinEmb K q) (τ : Gal(K/ℚ)) (z : Gal(K/ℚ) → Pt) : Prop :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  ∃ (e : ℂ ≃+* Cp q) (_ : ∀ x : K, e x = w (τ x))
    (L : Amb) (_ : K ≤ L) (A : Pt) (_ : A ∈ Defined E L) (g : Gal(K/ℚ) → AutC),
    Fixes (g τ) L ∧
    (∀ σ : Gal(K/ℚ), IsInertia w (σ * τ⁻¹) → z σ - z τ = E.auto (g σ) A - A) ∧
    ∀ x ∈ L, ‖e x‖ ≤ 1 →
      ∃ f : Polynomial ℂ, (∀ i, ‖e (f.coeff i)‖ ≤ 1) ∧
        ∀ σ : Gal(K/ℚ), IsInertia w (σ * τ⁻¹) → f.eval (B.h σ : ℂ) = g σ x

open Classical in
def Light (z : u.Index → Gal(K/ℚ) → Pt) : Prop :=
  ∀ s : Finset Nat.Primes, (∀ q ∈ s, B.Hot q) →
    (∑ q ∈ s, diffLog K q * 𝔼 w : FinEmb K q,
        if ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ z i σ ≠ z i τ then (1 : ℝ) else 0)
      ≤ u.P ^ Param.A

end Arena

structure Switch {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : Arena E u K) (M : Type) where
  β : u.Index → M → ℤ
  β_bound : ∀ i m, |β i m| ≤ u.r
  z : u.Index → Gal(K/ℚ) → Pt
  z_mem : ∀ i σ, z i σ ∈ Defined E K
  z_height : ∀ i σ, height E (z i σ) ≤ u.allowance i
  b : Pt
  b_mem : b ∈ Defined E K
  b_tors : IsOfFinAddOrder b
  avoid : B.Avoid b
  avoid_z : ∀ i σ, B.Avoid (b + u.lvl i • z i σ)
  light : B.Light z
  follows : ∀ (q : Nat.Primes), B.Hot q →
    ∀ (w : FinEmb K q) (τ : Gal(K/ℚ)) (i : u.Index),
      (∀ σ, IsInertia w (σ * τ⁻¹) → z i σ = z i τ) ∨
      B.Follows w τ (z i)

namespace Switch

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
  {B : Arena E u K} {M : Type} (S : Switch B M)

def Hit (w : FinEmb K B.p) (σ : Gal(K/ℚ)) (t : u.Index → u.Γ) : Prop :=
  ∃ e : ℂ ≃+* Cp B.p, (∀ x : K, e x = w (σ x)) ∧
    ∀ i, E.delta (.fin e) (S.z i σ - B.iso (t i)) < 1

def CanShift {T : Type*} (w : FinEmb K B.p) (σ : Gal(K/ℚ))
    (tagFn : M → T) (sh : M → u.Γ) : Prop :=
  ∃ t, S.Hit w σ t ∧ ∃ χ : T → u.Γ, ∀ m,
    sh m = B.action σ (-(∑ i, S.β i m • t i)) + χ (tagFn m)

structure Realizes {T : Type*} (ev : Finset (FinEmb K B.p))
    (sh : FinEmb K B.p → M → u.Γ) (a : VPlace K B.p → M → T) : Prop where
  mass : (Nat.card (FinEmb K B.p) : ℝ) ≤ ev.card * (2 * u.X ^ 40)
  branches (w) : w ∈ ev → ∃ A : Finset Gal(K/ℚ),
    (1 - 1 / u.X) * (Nat.card Gal(K/ℚ) : ℝ) ≤ A.card ∧
    ∀ σ ∈ A, S.CanShift w σ (a (VPlace.mk (w.comp σ))) (sh w)

end Switch

namespace Arena

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
  {M : Type}

abbrev Offsets (B : Arena E u K) := VPlace K B.p → Fin u.d → u.Γ

def target (B : Arena E u K) (q : B.Offsets) (x : M → u.Box) (b : M → Fin u.r) (τ : u.Γ)
    (ℓ : Bool) (w : FinEmb K B.p) (m : M) : u.Γ :=
  horiz (q (VPlace.mk w)) (x m) + (if ℓ then (b m : ℕ) • τ else 0)

def Prepared (B : Arena E u K) (q : B.Offsets) : Prop :=
  ∀ e, IsEdge e →
    ∀ (τ : u.Γ) (M : Type) (x : M → u.Box) (z : M → u.Γ) (b : M → Fin u.r),
    ∃ S : Switch B M, ∀ ℓ : Bool, ∃ ev,
      S.Realizes ev (B.target q x b τ ℓ) (fun v m => tag (q v) e (x m) (z m) (b m))

end Arena

def SeedOutput (E : Geo) (u : Param) : Prop :=
  ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K)
    (B : Arena E u K) (q : B.Offsets), B.Prepared q

end Conjectures.Bsd.ShaSeedMainMega
