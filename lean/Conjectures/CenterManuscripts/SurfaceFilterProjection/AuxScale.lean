import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxOrbit

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Sys
variable (S : Sys)

def gain (m : ℕ) := (m+1)*(m+1)
def depth (n : ℕ) (L : Tests) := cap (n+6+24+mass L+4)
def width (J m : ℕ) := gain m + (2*m)*(2*m)*J
def tailDepth (n : ℕ) (L : Tests) (A B : ℕ) := cap (n+5*B+6+13*A+24+mass L+4)
def altMin (n : ℕ) (L : Tests) (A B : ℕ) := gain (tailDepth n L A B) + 3
def wordMin (n : ℕ) (L : Tests) (A : ℕ) := cap (n+5*A+24+mass L+4) + 1
def fixedJ (b e : ℕ) (t : ℤ) := (2*S.D.K.eval (S.T b e t)).natAbs

structure Scale (b e : ℕ) (r : Z) (n J m : ℕ) where
  y : Z
  u : Z
  cost : S.Costed b e r y n
  fit₁ : (env S.D (S.T b e r.1)).Fit u.1 J
  fit₂ : (env S.D (S.T b e r.2)).Fit u.2 J
  lt₁ : (m:ℤ) < y.1
  lt₂ : (m:ℤ) < y.2
  le₁ : y.1^(m+1) ≤ u.1^(gain m)
  le₂ : y.2^(m+1) ≤ u.2^(gain m)

variable {b e n J m t z : ℕ} {r : Z}
def movingScale (neg : Bool) (ht : S.start0 b e + m + 1 ≤ t) (hz : S.start0 b e + m + 1 ≤ z) :
    S.Scale b e (signed neg t,signed neg z) (S.timeCost b e) S.J m := by
  have hf := S.fit b e t (by omega)
  have hg := S.fit b e z (by omega)
  have hx : m+1 ≤ gain m := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨(t,z),(t,z),S.costed_time b e t z neg,?_,?_,by dsimp;omega,by dsimp;omega,
    pow_le_pow_right₀ (le_trans (by decide) hf.2.1) hx,
    pow_le_pow_right₀ (le_trans (by decide) hg.2.1) hx⟩
  · simp only [T_signed];exact hf
  · simp only [T_signed];exact hg

-- Fixed-parameter scale as in SurfaceFilterTrichotomy.FixedTransfer.
def fixedScale (b e : ℕ) (t : ℤ) (m : ℕ) :
    S.Scale b e (both t) (S.fixedCost b e t) (S.fixedJ b e t) m := by
  have hg := S.env_good b e t
  have hf : (env S.D (S.T b e t)).Fit 2 (S.fixedJ b e t) := by
    refine ⟨hg, le_rfl, by have := hg.kbig; exact le_trans (by decide) this.le, ?_⟩
    have h : (S.fixedJ b e t:ℤ) ≤ 2 ^ S.fixedJ b e t := by exact_mod_cast Nat.lt_two_pow_self.le
    exact le_trans (by unfold fixedJ;exact Int.le_natAbs) h
  let τ : ℤ := (m:ℤ)+1
  have hp : τ^(m+1) ≤ (2:ℤ)^gain m := by
    have h : τ ≤ (2:ℤ)^(m+1) := by unfold τ; exact_mod_cast Nat.lt_two_pow_self.le
    rw [gain,pow_mul]
    exact pow_le_pow_left₀ (by unfold τ;omega) h _
  exact ⟨both τ,both 2,S.costed_fixed b e t _,hf,hf,lt_add_one _,lt_add_one _,hp,hp⟩

lemma apart_le {r s r' s' x y X Y : ℤ} (h1 : 0 < x) (h2 : 0 < y)
    (h3 : 0 < X) (h4 : 0 < Y) (hr : r ≤ r') (hs : s ≤ s')
    (h : Apart r' s' x y X Y) : Apart r s x y X Y := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨(mul_le_mul_of_nonneg_left hr h1.le).trans_lt a,
      (mul_le_mul_of_nonneg_left hs h3.le).trans_lt b⟩
  exact Or.inr ⟨(mul_le_mul_of_nonneg_left hr h2.le).trans_lt a,
      (mul_le_mul_of_nonneg_left hs h4.le).trans_lt b⟩

end Sys

end
end SFD
