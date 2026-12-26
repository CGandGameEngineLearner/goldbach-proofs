import Conjectures.ArxivProblems.HoweRigidTwo.Axes

/-! Restriction of a quadratic character to a prime factor and
quadratic reciprocity with a prime congruent to one modulo four. -/

open Finset
open scoped Classical BigOperators
namespace RigidTwo.Symbols
open NeighbourClass
noncomputable section

variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime]

theorem square_trivial (ξ : Char q) (hξ : ξ^2 = 1)
    (x : (ZMod q)ˣ) (hx : quadraticChar (ZMod q) (x : ZMod q) = 1) :
    ξ (Additive.ofMul x) = 1 := by
  obtain ⟨t,ht⟩ := (quadraticChar_one_iff_isSquare x.ne_zero).mp hx
  have ht' : t ≠ 0 := by
    rintro rfl
    exact x.ne_zero (ht.trans (zero_mul _))
  let y := Units.mk0 t ht'
  have hxy : x = y^2 := Units.ext (by rw [sq,Units.val_mul]; exact ht)
  let g : (ZMod q)ˣ →* ℂ := ξ.toMonoidHom
  change g x = 1
  rw [hxy,map_pow]
  have hh := DFunLike.congr_fun hξ (Additive.ofMul y)
  rw [pow_apply,one_apply] at hh
  exact hh

theorem local_quadratic (ξ : Char q) (hξ : ξ^2 = 1) (hne : ξ ≠ 1)
    (x : (ZMod q)ˣ) :
    ξ (Additive.ofMul x) = (quadraticChar (ZMod q) (x : ZMod q) : ℤ) := by
  have hex : ∃ y : (ZMod q)ˣ, ξ (Additive.ofMul y) ≠ 1 := by
    by_contra! h
    apply hne
    exact DFunLike.ext _ _ fun y => h y.toMul
  obtain ⟨y,hy⟩ := hex
  have hy' : ξ (Additive.ofMul y) = -1 := by
    have hh := DFunLike.congr_fun hξ (Additive.ofMul y)
    rw [pow_apply,one_apply] at hh
    exact (sq_eq_one_iff.mp hh).resolve_left hy
  have hyq := (quadraticChar_dichotomy y.ne_zero).resolve_left
    fun h => hy (square_trivial ξ hξ y h)
  rcases quadraticChar_dichotomy x.ne_zero with hx|hx
  · rw [hx,Int.cast_one]
    exact square_trivial ξ hξ x hx
  · have hxy : quadraticChar (ZMod q) ((x*y : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [Units.val_mul,map_mul,hx,hyq,neg_mul_neg,one_mul]
    have hh := square_trivial ξ hξ (x*y) hxy
    rw [show Additive.ofMul (x*y) = Additive.ofMul x + Additive.ofMul y from rfl,
      AddChar.map_add_eq_mul,hy',mul_neg_one] at hh
    rw [hx,Int.cast_neg,Int.cast_one]
    simpa using congrArg Neg.neg hh

theorem reciprocity (ξ : Char q) (hξ : ξ^2 = 1) (hne : ξ ≠ 1)
    (hq : q ≠ 2) (hp : p % 4 = 1) (x : (ZMod q)ˣ) (he : (x : ZMod q) = p) :
    ξ (Additive.ofMul x) = (chi (q : ZMod p) : ℂ) := by
  have hqr := legendreSym.quadratic_reciprocity_one_mod_four hp hq
  unfold legendreSym at hqr
  simp only [Int.cast_natCast] at hqr
  rw [local_quadratic ξ hξ hne,he,hqr]
  simp [chi]

theorem chi_prod {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    (chi ((↑(∏ i ∈ S, f i)) : ZMod p) : ℂ) =
      ∏ i ∈ S, (chi (f i : ZMod p) : ℂ) := by
  simp [chi,Nat.cast_prod,map_prod,Int.cast_prod]

end
end RigidTwo.Symbols
