import Mathlib
import Conjectures.CenterManuscripts.QuinticFixedEquation.Back

/-! Rings with exactly k points (P12), a ring with countably many points (P13), assembly (P14). -/

open Polynomial

namespace QFE
noncomputable section

abbrev Pts (A : Subalgebra ℤ (RatFunc ℚ)) :=
  {p : RatFunc ℚ × RatFunc ℚ // p.1 ∈ A ∧ p.2 ∈ A ∧ qq p.1 p.2}

def iZ (k : ℕ) : BB k →ₐ[ℤ] RatFunc ℚ :=
  AlgHom.mk (io k) (fun r => by
    show io k (algebraMap ℤ (BB k) r) = algebraMap ℤ (RatFunc ℚ) r
    rw [eq_intCast, eq_intCast, map_intCast])

theorem iZ_apply (k : ℕ) (b : BB k) : iZ k b = io k b := rfl

theorem consts (k : ℕ) (A : Subalgebra ℤ (RatFunc ℚ)) (hA : ∀ x ∈ A, ∃ b, io k b = x) :
    ∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z := by
  intro q
  constructor
  · intro hq
    obtain ⟨b, hb⟩ := hA _ hq
    exact const_int (FA k) (FA_prim k) b q hb
  · rintro ⟨z, rfl⟩
    rw [map_intCast]
    have := A.algebraMap_mem z
    rwa [eq_intCast] at this

def ej (k : ℕ) (j : Fin k) : Fin k → ℤ := Pi.single j 1

def gens (k : ℕ) : Finset (RatFunc ℚ) := by
  classical
  exact Finset.univ.image (fun j => io k (Xn k (ej k j))) ∪
    Finset.univ.image (fun j => io k (Yn k (ej k j)))

def Ak (k : ℕ) : Subalgebra ℤ (RatFunc ℚ) := Algebra.adjoin ℤ (gens k : Set (RatFunc ℚ))

theorem Ak_fg (k : ℕ) : (Ak k).FG := ⟨gens k, rfl⟩

theorem X_mem (k : ℕ) (j : Fin k) : io k (Xn k (ej k j)) ∈ Ak k := by
  classical
  apply Algebra.subset_adjoin
  simp only [gens, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact Or.inl ⟨j, rfl⟩

theorem Y_mem (k : ℕ) (j : Fin k) : io k (Yn k (ej k j)) ∈ Ak k := by
  classical
  apply Algebra.subset_adjoin
  simp only [gens, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact Or.inr ⟨j, rfl⟩

theorem Ak_le (k : ℕ) : Ak k ≤ (Ap k).map (iZ k) := by
  classical
  apply Algebra.adjoin_le
  intro x hx
  simp only [gens, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
  rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨_, Xn_mem k _ ((lin_iff k _).mpr ⟨j, rfl⟩), rfl⟩
  · exact ⟨_, Yn_mem k _, rfl⟩

theorem Ak_consts (k : ℕ) : ∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ Ak k ↔ ∃ z : ℤ, q = z := by
  apply consts k
  intro x hx
  obtain ⟨b, -, hb⟩ := Ak_le k hx
  exact ⟨b, hb⟩

def ptk (k : ℕ) (j : Fin k) : Pts (Ak k) :=
  ⟨(io k (Xn k (ej k j)), io k (Yn k (ej k j))), X_mem k j, Y_mem k j, qq_pt k _⟩

theorem ej_inj (k : ℕ) (i j : Fin k) (h : ej k i = ej k j) : i = j := by
  by_contra hne
  have := congrFun h i
  simp only [ej, Pi.single_eq_same] at this
  rw [Pi.single_eq_of_ne hne] at this
  exact one_ne_zero this

theorem ptk_bij (k : ℕ) : Function.Bijective (ptk k) := by
  constructor
  · intro i j h
    have h1 := congrArg (fun p : Pts (Ak k) => p.1.1) h
    simp only [ptk] at h1
    exact ej_inj k i j (Xn_inj k _ _ (io_inj k h1))
  · rintro ⟨⟨x, y⟩, hx, hy, hq⟩
    obtain ⟨xb, hxb, rfl⟩ := Ak_le k hx
    obtain ⟨yb, hyb, rfl⟩ := Ak_le k hy
    obtain ⟨j, rfl, rfl⟩ := back k xb yb hxb hyb (by simpa only [AlgHom.coe_toRingHom, iZ_apply] using hq)
    exact ⟨j, rfl⟩

theorem Ak_equiv (k : ℕ) : Nonempty (Fin k ≃ Pts (Ak k)) := ⟨Equiv.ofBijective _ (ptk_bij k)⟩

/-! the infinite ring -/

theorem countable_poly : Countable ℚ[X] := inferInstance

theorem countable_ratfunc : Countable (RatFunc ℚ) := by
  haveI := countable_poly
  refine Function.Injective.countable (f := fun x : RatFunc ℚ => (x.num, x.denom)) ?_
  intro a b h
  simp only [Prod.mk.injEq] at h
  rw [← RatFunc.num_div_denom a, ← RatFunc.num_div_denom b, h.1, h.2]

def Ainf : Subalgebra ℤ (RatFunc ℚ) := (⊤ : Subalgebra ℤ (BB 1)).map (iZ 1)

theorem Ainf_fg : Ainf.FG := by
  apply Subalgebra.FG.map
  exact Algebra.FiniteType.out

theorem Ainf_consts : ∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ Ainf ↔ ∃ z : ℤ, q = z := by
  apply consts 1
  intro x hx
  obtain ⟨b, -, hb⟩ := hx
  exact ⟨b, hb⟩

def ptinf (n : ℕ) : Pts Ainf :=
  ⟨(io 1 (Xn 1 (fun _ => (n : ℤ))), io 1 (Yn 1 (fun _ => (n : ℤ)))),
    ⟨_, Algebra.mem_top, rfl⟩, ⟨_, Algebra.mem_top, rfl⟩, qq_pt 1 _⟩

theorem ptinf_inj : Function.Injective ptinf := by
  intro n m h
  have h1 := congrArg (fun p : Pts Ainf => p.1.1) h
  simp only [ptinf] at h1
  have := congrFun (Xn_inj 1 _ _ (io_inj 1 h1)) 0
  exact_mod_cast this

theorem Ainf_infinite : Infinite (Pts Ainf) := Infinite.of_injective _ ptinf_inj

theorem Ainf_countable : Countable (Pts Ainf) := by
  haveI := countable_ratfunc
  exact Subtype.countable

theorem main (m : ℕ) (H : Finset (MvPolynomial (Fin m) ℤ)) :
    ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧
      (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧
      Nonempty ({n : Fin m → ℤ // ∀ g ∈ H, MvPolynomial.eval n g = 0} ≃ Pts A) := by
  by_cases hfin : Finite {n : Fin m → ℤ // ∀ g ∈ H, MvPolynomial.eval n g = 0}
  · obtain ⟨e⟩ := Ak_equiv (Nat.card {n : Fin m → ℤ // ∀ g ∈ H, MvPolynomial.eval n g = 0})
    exact ⟨_, Ak_fg _, Ak_consts _, ⟨(Finite.equivFin _).trans e⟩⟩
  · haveI : Infinite {n : Fin m → ℤ // ∀ g ∈ H, MvPolynomial.eval n g = 0} :=
      not_finite_iff_infinite.mp hfin
    haveI := Ainf_infinite
    haveI := Ainf_countable
    exact ⟨Ainf, Ainf_fg, Ainf_consts, nonempty_equiv_of_countable⟩

end
end QFE
