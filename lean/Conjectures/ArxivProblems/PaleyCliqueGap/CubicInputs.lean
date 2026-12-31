import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.CompositePower

/-! Specializations of the linear and inseparable estimates at q=125. -/

noncomputable section

namespace PaleyShift.CubicInputs

open Polynomial Polynomial.Bivariate PaleyRows PaleyDigits PaleyNeighbors PaleyMixed Finset

variable {K ι : Type*} [Field K] [CharP K 5] [Fintype ι] {x ε : ι → K}

omit [Fintype ι] in
lemma linear (hx : Function.Injective x)
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) 125 → Cap 125 T.card)
    {F : K[X][Y]} {s : Finset ι} (hF : Irreducible F)
    (h1 : xdeg F = 1) (h2 : F.natDegree = 1)
    (hm : ∀ i ∈ s, F.evalEval (x i) (x i^125) = 0) :
    s.card ≤ 20 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hy : Function.Injective (fun i => x i^125) := (iterateFrobenius_inj K 5 3).comp hx
  by_cases hs : 1 < s.card
  · exact (hcap s (line_mobius hF h1 h2 hy hs hm)).at125 rfl
  · omega

theorem hline [DecidableEq K] (hx : Function.Injective x)
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) 125 → Cap 125 T.card)
    (F : K[X][Y]) (hF : Irreducible F) (h1 : xdeg F = 1) (h2 : F.natDegree = 1) :
    (univ.filter (fun i => F.evalEval (x i) (x i^125) = 0)).card ≤ 20 :=
  linear hx hcap hF h1 h2 (fun _ h => (mem_filter.mp h).2)

omit [Fintype ι] in
theorem hsmall (hx : Function.Injective x)
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) 125 → Cap 125 T.card)
    (P : K[X][Y]) (hp : P ≠ 0) (h1 : xdeg P ≤ 1) (h2 : P.natDegree ≤ 1)
    (s : Finset ι) (hm : ∀ i ∈ s, P.evalEval (x i) (x i^125) = 0) :
    s.card ≤ 20 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hy : Function.Injective (fun i => x i^125) := (iterateFrobenius_inj K 5 3).comp hx
  have hs : s ⊆ rowZeros s x (fun i => x i^125) P :=
    fun i hi => mem_rowZeros.mpr ⟨hi,hm i hi⟩
  refine (card_le_card hs).trans ((card_rowZeros (D := 1) (L := 19) hp ?_).trans (by omega))
  intro F hF hd
  by_cases hu : xdeg F = 0
  · exact (card_rowZeros_y hy.injOn hF.ne_zero hu).trans (by omega)
  by_cases hv : F.natDegree = 0
  · exact (card_rowZeros_x hx.injOn hF.ne_zero hv).trans (by omega)
  have hu' : xdeg F = 1 := by have := (xdeg_dvd hd hp).trans h1; omega
  have hv' : F.natDegree = 1 := by have := (natDegree_le_of_dvd hd hp).trans h2; omega
  rw [hu',hv']
  exact linear hx hcap hF hu' hv' (fun _ h => (mem_rowZeros.mp h).2)


theorem hins [IsAlgClosed K] [DecidableEq K] {A B : I 5 63 → K[X]}
    (hN : Fintype.card ι = 65) (hx : Function.Injective x)
    (hfix : ∀ i, x i^(5^(3+3)) = x i)
    (hxy : ∀ i j, (x i-x j)^63 = ε i * ε j * (x i^125 - x j^125)^63)
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) 125 → Cap 125 T.card)
    (hA : ∀ i, (A i).support ⊆ J 5 63) (hB : ∀ i, (B i).support ⊆ J 5 63)
    (ha : ∀ i z, (A i).eval (x z) = ε z * (x z^125)^i.val)
    (hab : ∀ i z, (B i).eval (x z) = x z^125 * (A i).eval (x z))
    (F : K[X][Y]) (hF : Irreducible F) (hu : 0 < xdeg F) (hv : 0 < F.natDegree)
    (hv' : F.natDegree ≤ 3) (hder : derivative (swap F) = 0) :
    (univ.filter (fun i => F.evalEval (x i) (x i^125)=0)).card ≤ xdeg F+13*F.natDegree := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine last_inseparable (p:=5) (e:=3) (d:=63) (t:=3) (c:=13)
    (by decide) (by decide) (by decide) (by decide) hx (by omega) (by omega)
    hfix hxy hA hB ha hab (by decide) (by omega) (by omega) ?_ hF hu hv hv' hder
    (fun _ hi => (mem_filter.mp hi).2)
  intro T hT hm
  have := (hcap _ hm).at125 rfl
  omega

end PaleyShift.CubicInputs
