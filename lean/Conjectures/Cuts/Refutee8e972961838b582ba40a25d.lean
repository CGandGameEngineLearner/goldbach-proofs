import Mathlib

noncomputable section
namespace LeviObstruction

-- The nontrivial component acts by inversion, but its lift squares to -1.

inductive D where
  | e | s
  deriving DecidableEq
open D

instance : Fintype D where
  elems := {e,s}
  complete := by intro i; cases i <;> simp

instance : Group D where
  one := e
  mul i j := match i, j with
    | e, k => k
    | s, e => s
    | s, s => e
  inv i := i
  one_mul i := by cases i <;> rfl
  mul_one i := by cases i <;> rfl
  mul_assoc i j k := by cases i <;> cases j <;> cases k <;> rfl
  inv_mul_cancel i := by cases i <;> rfl

structure X where
  z : ℂˣ
  i : D

def prod : X → X → X
  | ⟨a,e⟩, ⟨b,j⟩ => ⟨a*b,j⟩
  | ⟨a,s⟩, ⟨b,e⟩ => ⟨a*b⁻¹,s⟩
  | ⟨a,s⟩, ⟨b,s⟩ => ⟨-(a*b⁻¹),e⟩

instance : Group X where
  one := ⟨1,e⟩
  mul := prod
  inv x := match x with
    | ⟨a,e⟩ => ⟨a⁻¹,e⟩
    | ⟨a,s⟩ => ⟨-a,s⟩
  one_mul := by rintro ⟨a,i⟩; change prod ⟨1,e⟩ _ = _; simp [prod]
  mul_one := by rintro ⟨a,_|_⟩ <;> change prod _ ⟨1,e⟩ = _ <;> simp [prod]
  mul_assoc := by
    rintro ⟨a,_|_⟩ ⟨b,_|_⟩ ⟨c,_|_⟩ <;>
      change prod (prod _ _) _ = prod _ (prod _ _) <;>
      simp [prod, mul_comm, mul_left_comm, mul_assoc]
  inv_mul_cancel := by
    rintro ⟨a,_|_⟩
    · change prod ⟨a⁻¹,e⟩ ⟨a,e⟩ = ⟨1,e⟩; simp [prod]
    · change prod ⟨-a,s⟩ ⟨a,s⟩ = ⟨1,e⟩; simp [prod]

def π : X →* D where
  toFun := X.i
  map_one' := rfl
  map_mul' := by rintro ⟨a,_|_⟩ ⟨b,_|_⟩ <;> rfl

def incl : ℂˣ →* X where
  toFun a := ⟨a,e⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def action : D →* MulAut ℂˣ where
  toFun i := match i with
    | e => 1
    | s => MulEquiv.inv ℂˣ
  map_one' := rfl
  map_mul' := by
    rintro (_|_) (_|_) <;> apply MulEquiv.ext <;> intro a
    · rfl
    · rfl
    · rfl
    · exact (inv_inv a).symm

def j : X := ⟨1,s⟩
def rep : Multiplicative ℤ →* X where
  toFun w := j ^ w.toAdd
  map_one' := zpow_zero _
  map_mul' _ _ := zpow_add _ _ _

theorem roots (n : ℕ) (hn : 0 < n) (x : ℂˣ) : ∃ y : ℂˣ, y ^ n = x := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) hn
  have h : y ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hy
    exact x.ne_zero hy.symm
  refine ⟨Units.mk0 y h, Units.ext ?_⟩
  simpa using hy

end LeviObstruction
open LeviObstruction LeviObstruction.D

theorem Conjectures.Cuts.Refutee8e972961838b582ba40a25d : ¬ (by
  classical
  exact
    ∀ (W J H T Δ : Type) [Group W] [Group J] [Group H] [CommGroup T]
      [Group Δ] [Fintype Δ] (d : W →* Multiplicative ℤ) (φ : W) (ρ : W →* J)
      (q : J →* H) (p : H →* Δ) (c : T →* J) (α : Δ →* MulAut T),
    let a := q.comp ρ
    let Θ := a '' (d.ker : Set W)
    let m := Fintype.card Δ * Nat.factorial Θ.ncard
    d φ = Multiplicative.ofAdd 1 → Θ.Finite → Function.Surjective (p.comp a) →
    (∀ n : ℕ, 0 < n → ∀ x : T, ∃ y : T, y ^ n = x) →
    (q.comp c).range = p.ker →
    (∀ j t, c ((α (p (q j))) t) = j * c t * j⁻¹) →
    ∃ u : T, let b := ∏ δ : Δ, (α δ) u
    (∀ δ, (α δ) b = b) ∧ c b ∈ Subgroup.center J ∧
    q (c b) ^ m = a φ ^ m ∧
    ∃ σ : W →* J,
      (∀ w, σ w = (c b) ^ (-(d w).toAdd) * ρ w) ∧
      (∀ w ∈ d.ker, σ w = ρ w) ∧ p.comp (q.comp σ) = p.comp a ∧
      Subgroup.centralizer (Set.range σ) = Subgroup.centralizer (Set.range ρ) ∧
      q (σ φ) ^ m = 1 ∧ (Set.range (q.comp σ)).Finite ∧
      (Set.range (q.comp σ)).ncard ≤ Θ.ncard * m) := by
  classical
  intro claim
  let φ := Multiplicative.ofAdd (1 : ℤ)
  let d := MonoidHom.id (Multiplicative ℤ)
  let q := MonoidHom.id X
  have hφ : rep φ = j := zpow_one _
  have hΘ : (q.comp rep) '' (d.ker : Set (Multiplicative ℤ)) = {1} := by
    ext x
    simp [d, q]
  have hs : Function.Surjective (π.comp (q.comp rep)) := by
    rintro (_|_)
    · exact ⟨1, map_one _⟩
    · exact ⟨φ, congrArg π hφ⟩
  have hk : (q.comp incl).range = π.ker := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩; rfl
    · rintro h
      obtain ⟨a,i⟩ := x
      change i = e at h
      subst i
      exact ⟨a,rfl⟩
  have he (x : X) (t : ℂˣ) : incl (action (π (q x)) t) = x * incl t * x⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    obtain ⟨a,_|_⟩ := x
    · change X.mk (t*a) e = X.mk (a*t) e; rw [mul_comm]
    · change X.mk (t⁻¹*a) s = X.mk (a*t⁻¹) s; rw [mul_comm]
  obtain ⟨u,hfix,_,hpow,_⟩ := claim _ _ _ _ _ d φ rep q π incl action rfl
    (by rw [hΘ]; exact Set.finite_singleton _) hs roots hk he
  let b := ∏ δ : D, action δ u
  have hi : b⁻¹ = b := hfix s
  have hb : b ^ 2 = 1 := by simpa only [sq, hi] using inv_mul_cancel b
  rw [hΘ, Set.ncard_singleton, show Fintype.card D = 2 by decide, Nat.factorial_one, mul_one] at hpow
  change incl b ^ 2 = rep φ ^ 2 at hpow
  rw [← map_pow, hb, map_one, hφ, sq] at hpow
  have bad := congrArg (fun x : X => (x.z : ℂ)) hpow
  change (1 : ℂˣ).val = (-(1 * (1 : ℂˣ)⁻¹)).val at bad
  norm_num at bad
