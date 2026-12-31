
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.Laurent

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace BaseChange
open Finset

variable {T : Type} [CommGroup T]

def norm (σ : MulAut T) (d : ℕ) (t : T) : T := ∏ i ∈ range d, (σ ^ i) t

theorem step (σ : MulAut T) (d : ℕ) (t : T) :
    norm σ (d+1) t = norm σ d t * (σ^d) t := prod_range_succ _ _

theorem split (d : ℕ) (t : T) : norm 1 d t = t ^ d := by simp [norm]

theorem norm_mul (σ : MulAut T) (d : ℕ) (t u : T) :
    norm σ d (t*u) = norm σ d t * norm σ d u := by
  simp only [norm, map_mul, prod_mul_distrib]

theorem frobenius {Γ : Type} [Group Γ] (a : Γ →* MulAut T) (g : Γ) (t : T) (d : ℕ) :
    (⟨t,g⟩ : LGroup a)^d = ⟨norm (a g) d t, g^d⟩ := by
  induction d with
  | zero => simp [norm]
  | succ d ih => rw [pow_succ, ih, step, pow_succ, ← map_pow]; rfl

theorem tower (σ : MulAut T) (d e : ℕ) (t : T) :
    norm σ (d*e) t = norm (σ^d) e (norm σ d t) := by
  induction e with
  | zero => simp [norm]
  | succ e ih =>
    rw [Nat.mul_succ, step, ← ih, ← pow_mul]
    unfold norm
    rw [prod_range_add, map_prod]
    simp only [pow_add, MulAut.mul_apply]

theorem equivariance (σ w : MulAut T) (h : Commute σ w) (d : ℕ) (t : T) :
    norm σ d (w t) = w (norm σ d t) := by
  unfold norm
  rw [map_prod]
  exact prod_congr rfl fun i _ => DFunLike.congr_fun (h.pow_left i).eq t

variable {I : Type}

def Weyl (W : Set (MulAut (Tor I))) :=
  spectra I ((fun w : MulAut (Tor I) => ⇑w) '' W)

def Algebraic (σ : MulAut (Tor I)) : Prop :=
  laurent I ≤ (laurent I).comap (pre σ)

theorem powers {σ : MulAut (Tor I)} (h : Algebraic σ) (n : ℕ) : Algebraic (σ^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ hp => hp
  | succ n ih =>
    rw [pow_succ]
    exact fun _ hp => h (ih hp)

theorem regular {σ : MulAut (Tor I)} (h : Algebraic σ) (d : ℕ) (i : I) :
    Regular (laurent I) (fun t => norm σ d t i) := by
  induction d with
  | zero => simpa [norm] using Regular.one (laurent I)
  | succ d ih =>
    simp only [step, Pi.mul_apply]
    exact ih.mul (g := fun t => (σ^d) t i)
      ⟨powers h d (coord i).1, powers h d (coord i).2⟩

/-- Use relative Weyl groups. An arbitrary absolute Weyl element need not
commute with the pinned Frobenius. -/
def transfer {σ : MulAut (Tor I)} (h : Algebraic σ) (d : ℕ)
    {W V : Set (MulAut (Tor I))} (inc : W ⊆ V) (c : ∀ w ∈ W, Commute σ w) :
    SpectralMap (Weyl W) (Weyl V) where
  point := norm σ d
  reg := subst_laurent _ (regular h d)
  orbit := by
    rintro _ ⟨w,hw,rfl⟩ t
    exact ⟨_,⟨w,inc hw,rfl⟩,equivariance σ w (c w hw) d t⟩

theorem transitivity {σ : MulAut (Tor I)} (h : Algebraic σ) (d e : ℕ)
    {W V U : Set (MulAut (Tor I))} (i : W ⊆ V) (j : V ⊆ U)
    (c : ∀ w ∈ W, Commute σ w) (b : ∀ w ∈ V, Commute (σ^d) w) :
    (transfer h (d*e) (i.trans j) c).pull =
      (transfer h d i c).pull.comp (transfer (powers h d) e j b).pull := by
  apply AlgHom.ext
  intro p
  apply Subtype.ext
  funext t
  exact congrArg p.val (tower σ d e t)

def gl (I : Type) (d : ℕ) : SpectralMap (glSpec I) (glSpec I) :=
  toGL (fun t => t ^ d) (fun i => (coord i).pow d) (by
    rintro _ ⟨w,rfl⟩ t
    exact ⟨w,by funext i; simp⟩)

theorem gl_norm (d : ℕ) (t : Tor I) : (gl I d).point t = norm 1 d t := (split d t).symm

abbrev T₁ := e₁ (Fin 2)
abbrev T₂ := e₂ (Fin 2)

theorem first (t : Tor (Fin 2)) : T₁.val t = (t 0 : ℂ) + (t 1 : ℂ) := by
  change traceFn t = _
  simp [traceFn, Fin.sum_univ_two]

theorem second (t : Tor (Fin 2)) : T₂.val t = (t 0 : ℂ) * (t 1 : ℂ) := by
  rw [T₂, e₂_eval]
  simp only [traceFn, squareFn, Fin.sum_univ_two]
  ring

theorem determinant (d : ℕ) : (gl _ d).pull T₂ = T₂ ^ d := by
  apply Subtype.ext
  funext t
  change T₂.val (t ^ d) = (T₂.val t)^d
  simp only [second, Pi.pow_apply, Units.val_pow_eq_pow_val, mul_pow]

theorem quadratic : (gl _ 2).pull T₁ = T₁^2 - 2*T₂ := by
  apply Subtype.ext
  funext t
  change T₁.val (t ^ 2) = (T₁.val t)^2 - 2*T₂.val t
  simp only [first, second, Pi.pow_apply, Units.val_pow_eq_pow_val]
  ring

theorem cubic : (gl _ 3).pull T₁ = T₁^3 - 3*T₁*T₂ := by
  apply Subtype.ext
  funext t
  change T₁.val (t ^ 3) = (T₁.val t)^3 - 3*T₁.val t*T₂.val t
  simp only [first, second, Pi.pow_apply, Units.val_pow_eq_pow_val]
  ring

end BaseChange

end LanglandsGroups.EndoscopyLGroup
