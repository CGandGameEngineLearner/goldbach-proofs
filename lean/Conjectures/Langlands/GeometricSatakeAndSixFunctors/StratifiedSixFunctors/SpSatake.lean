import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GLSatake

/-! Sp₄ has dual group SO₅. Its standard torus has two reciprocal pairs
and a single weight zero. Comparison with GL₅ is by restriction of
characters, with the two weight lattices kept separate. -/


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory
open scoped Classical MonoidalCategory
open Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open TorusIC Exterior

namespace SpFour
variable {k : Type} [Field k]

abbrev Index := (Fin 2 × Bool) ⊕ Unit

def weight : Index → Lat 2
  | .inl (i, false) => e i
  | .inl (i, true) => -e i
  | .inr _ => 0

def entries (z : Tor 2 k) : Index → kˣ
  | .inl (i, false) => z i
  | .inl (i, true) => (z i)⁻¹
  | .inr _ => 1

theorem eval_weight (z : Tor 2 k) (i : Index) :
    monomial (weight i) z = (entries z i : k) := by
  rcases i with ⟨i, _|_⟩ | ⟨⟩
  · exact coordinate z i
  · change monomial (-e i) z = _
    have h := (pairing k 2).mul (-e i) (e i) z
    rw [neg_add_cancel, Pairing.unit] at h
    change 1 = monomial (-e i) z * monomial (e i) z at h
    rw [coordinate] at h
    exact mul_right_cancel₀ (Units.ne_zero (z i)) (h.symm.trans (z i).inv_val.symm)
  · exact (pairing k 2).unit z

def standardTorus (z : Tor 2 k) : Tor 5 k :=
  entries z ∘ (Fintype.equivFinOfCardEq (α := Index) (n := 5) (by simp)).symm

def test (k : Type) [Field k] (d : ℕ) : Hecke k (Lat 2) :=
  traceFn (wedge k weight d)

theorem wedge_read (d : ℕ) (z : Tor 2 k) :
    eval z (test k d) = elementary (fun i => (entries z i : k)) d := by
  simp only [test, Exterior.wedge_read, eval_weight]

theorem compare (d : ℕ) (z : Tor 2 k) :
    eval (standardTorus z) (GeneralLinear.test k 5 d) = eval z (test k d) := by
  rw [GeneralLinear.wedge_read, wedge_read]
  exact reindex (fun i => (entries z i : k)) d
    (Fintype.equivFinOfCardEq (α := Index) (n := 5) (by simp)).symm

def signed (σ : Equiv.Perm (Fin 2)) (b : Fin 2 → Bool) : Equiv.Perm Index :=
  Equiv.sumCongr
    { toFun := fun p => (σ p.1, xor p.2 (b p.1))
      invFun := fun p => (σ.symm p.1, xor p.2 (b (σ.symm p.1)))
      left_inv := by rintro ⟨i,s⟩; simp
      right_inv := by rintro ⟨i,s⟩; simp }
    (Equiv.refl _)

def act (σ : Equiv.Perm (Fin 2)) (b : Fin 2 → Bool) (z : Tor 2 k) : Tor 2 k :=
  fun i => if b i then (z (σ i))⁻¹ else z (σ i)

theorem stable (σ : Equiv.Perm (Fin 2)) (b : Fin 2 → Bool) (d : ℕ) (z : Tor 2 k) :
    eval (act σ b z) (test k d) = eval z (test k d) := by
  have h : entries (act σ b z) = entries z ∘ signed σ b := by
    funext i
    rcases i with ⟨i, _|_⟩ | ⟨⟩
    · cases hb : b i <;> simp [act, signed, entries, hb]
    · cases hb : b i <;> simp [act, signed, entries, hb]
    · rfl
  rw [wedge_read, wedge_read, h]
  exact reindex (fun i => (entries z i : k)) d (signed σ b)

theorem convolution (d j : ℕ) (z : Tor 2 k) :
    eval z (test k d * test k j) =
      elementary (fun i => (entries z i : k)) d * elementary (fun i => (entries z i : k)) j := by
  rw [map_mul, wedge_read, wedge_read]

theorem fusion (d j : ℕ) (z : Tor 2 k) :
    traceFn (wedge k weight d ⊗ wedge k weight j) = test k d * test k j ∧
    ((pairing k 2).onHeart.obj (wedge k weight d ⊗ wedge k weight j)).character z =
      elementary (fun i => (entries z i : k)) d * elementary (fun i => (entries z i : k)) j := by
  refine ⟨trace_conv _ _, ?_⟩
  rw [← Pairing.read, trace_conv]
  exact convolution d j z

theorem standard (z : Tor 2 k) :
    eval z (test k 1) = (z 0 : k) + (z 0 : k)⁻¹ + ((z 1 : k) + (z 1 : k)⁻¹) + 1 := by
  rw [wedge_read, elementary_one, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp [entries, add_comm]

end SpFour
end LFInfra.StratifiedSixFunctors
end
