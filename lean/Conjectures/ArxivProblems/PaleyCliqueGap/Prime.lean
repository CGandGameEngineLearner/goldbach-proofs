import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Equality
import Conjectures.ArxivProblems.PaleyCliqueGap.Norm
import Conjectures.ArxivProblems.PaleyCliqueGap.Window

noncomputable section
namespace PaleyLarge

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K] {p d h : ℕ} [CharP K p] [Fact p.Prime] {s : Finset K}

/-- The norm character on any pair of marks, including coincident marks. -/
lemma norm_eq (hd : 2*d = p+1) (hh : 2*h+1 = p) {z w : K}
    (he : (z-w)^d = (z^p - w^p)^d) :
    (z-w) * (z^p-w^p) = 0 ∨ ((z-w) * (z^p-w^p))^h = 1 := by
  by_cases hn : z - w = 0
  · exact Or.inl (by rw [hn, zero_mul])
  right
  have hs : z^p - w^p = (z-w)^p := (map_sub (frobenius K p) z w).symm
  rw [hs] at he ⊢
  apply mul_right_cancel₀ (pow_ne_zero d hn)
  rw [one_mul, ← pow_succ', ← pow_mul, ← pow_add, he, ← pow_mul]
  congr 1
  rw [← hd, ← hh]
  ring

/-- The moving theorem also compares components with overlapping sets of marks. -/
theorem enclosure [IsAlgClosed K] (hd : 2*d = p+1) (hh : 2*h+1 = p)
    (hc : ∀ z ∈ s, (z^p)^p = z)
    (he : ∀ z ∈ s, ∀ w ∈ s, (z-w)^d = (z^p - w^p)^d) :
    PaleyDense.Envelope p h s id (fun z => z^p) := by
  classical
  intro F D I J k j f e hI hJ hF hD hFx hFy hDx hDy hf he' hfp hep hC hM hjk hj hcount hdense
  refine PaleyClass.rigid (ι := ↥I) (κ := ↥J)
    (x := fun z => (z : K)) (y := fun z => (z : K)^p)
    (u := fun w => (w : K)) (v := fun w => (w : K)^p)
    hF hD hFx hFy hDx hDy hf he' hfp hep
    Subtype.val_injective Subtype.val_injective (fun z => hC z z.2) (fun w => hM w w.2)
    hh (fun _ => rfl) (fun w => hc w (hJ w.2))
    (fun z w => norm_eq hd hh (he z (hI z.2) w (hJ w.2))) hjk hj ?_ ?_
  · simpa using hcount
  · simpa using hdense

end PaleyLarge
end

namespace SquareFields

theorem prime {E : Type*} [Field E] [Fintype E] {p : ℕ}
    (ho : Fintype.card E = p^2) (hp : p.Prime) (hodd : Odd p) : Gap E p := by
  by_cases small : p < 100000
  · exact PaleyFinite.gap ho hp hodd small
  by_cases h₃ : p % 4 = 3
  · exact prime_three_mod_four ho hp h₃
  let : Fact p.Prime := ⟨hp⟩
  let : CharP E p := characteristic (t := 2) hp (by rwa [Nat.card_eq_fintype_card])
  let φ := algebraMap E (AlgebraicClosure E)
  let : CharP (AlgebraicClosure E) p := (φ.charP_iff φ.injective p).mp inferInstance
  have := Nat.odd_iff.mp hodd
  have hd : 2 * ((p+1)/2) = p+1 := by omega
  have hh : 2 * (p/2)+1 = p := by omega
  exact PaleyLarge.prime_reduction φ ho (by omega) hd hh (Nat.odd_iff.mpr (by omega))
    (fun _ hc he => PaleyLarge.enclosure hd hh hc he)

end SquareFields
