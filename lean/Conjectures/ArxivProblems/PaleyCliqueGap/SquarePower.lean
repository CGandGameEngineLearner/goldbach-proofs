import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.SquareGraphs
import Conjectures.ArxivProblems.PaleyCliqueGap.DigitShifts
import Conjectures.ArxivProblems.PaleyCliqueGap.Caps

/-! From the signed marked identity to the square-parameter contradiction. -/

noncomputable section
namespace PaleySquare

open Polynomial Polynomial.Bivariate PaleyRows PaleyMixed PaleyNeighbors
  PaleyShift PaleyDigits Finset Module

variable {K ι : Type*} [Field K] [Fintype ι] {p d : ℕ} {x ε : ι → K}

omit [Fintype ι] in
lemma cap_subset {q : ℕ}
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) q → Cap q T.card)
    {T : Finset ι} (S : Finset T)
    (h : HasMobius (fun i : S => x i.val.val) q) : Cap q S.card := by
  classical
  let R := S.image Subtype.val
  have hc : R.card = S.card := card_image_of_injective _ Subtype.val_injective
  rw [← hc]
  apply hcap R
  obtain ⟨a,b,c,e,hd,hne,he⟩ := h
  refine ⟨a,b,c,e,hd,?_,?_⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hne ⟨j,hj⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact he ⟨j,hj⟩

omit [Fintype ι] in
lemma square_no_line (hp : 11 ≤ p) (hd : 2*d=p^2+1)
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) (p^2) → Cap (p^2) T.card)
    {T : Finset ι} (hT : Fintype.card T = d+2)
    (S : Finset T) (hS : Fintype.card T ≤ S.card + (p+(p+1)/2-1)) :
    ¬ HasMobius (fun i : S => x i.val.val) (p^2) := by
  intro h
  have hh := (cap_subset hcap S h).first
  rw [Nat.sqrt_eq',pow_two] at hh
  rw [pow_two] at hd
  have := Nat.mul_le_mul_right p hp
  omega

variable [Fact p.Prime] [CharP K p]

lemma signed_space (hp : 11 ≤ p) (hd : 2*d=p^2+1)
    (hN : d < Fintype.card ι)
    (hx : Function.Injective x) (hs : ∀ i, ε i*ε i=1)
    (hid : ∀ i j, (x i-x j)^d = ε i*ε j*(x i^(p^2)-x j^(p^2))^d) :
    ∃ W : Submodule K K[X][Y], Module.Finite K W ∧
      (p+1)/2*((p+1)/2) ≤ finrank K W ∧
      (∀ P ∈ W, xdeg P ≤ (p+1)/2) ∧
      (∀ P ∈ rowModule W, Band p ((p+1)/2) P) ∧
      ∀ P ∈ rowModule W, ∀ i, P.evalEval (x i) (x i ^ p) = 0 := by
  have hp' : 3 ≤ p := by omega
  have hy : Function.Injective (fun i => x i ^ (p^2)) :=
    (iterateFrobenius_inj K p 2).comp hx
  obtain ⟨A,B,hA,hB,hl,_,_,_,hab⟩ := exists_pairs hy hN hs hid
  let V := pairs (p^2) A B
  have hV : Supported V p 2 d := pairs_supported hA hB
  have hv : ∀ P ∈ V, ∀ i, P.eval (x i) = 0 := pairs_vanish hab
  refine ⟨stage V p 1,inferInstance,?_,?_,?_,?_⟩
  · have hq : d < p^2 := by have := Nat.pow_le_pow_left hp 2; omega
    rw [stage_first,show V = _ from rfl,pairs_finrank hq hB hl,Fintype.card_coe,← pow_two]
    exact card_I hp' (by decide) hd
  · simpa only [bound_one] using stage_xdeg hp' hd hV (le_refl 1) (by decide)
  · intro P hP
    have H := stage_parts hp' (le_refl 2) hd hV hv hP
    exact ⟨H.degree,H.gap⟩
  · intro P hP i
    have h := (stage_row hp' hd hV hv (le_refl 1) (by decide) hP).2 i
    rwa [pow_one,subst_eval] at h

theorem square_impossible (hp : 11 ≤ p) (hd : 2*d=p^2+1)
    (hN : p^2+5 ≤ 2*Fintype.card ι)
    (hx : Function.Injective x) (hs : ∀ i, ε i*ε i=1)
    (hid : ∀ i j, (x i-x j)^d = ε i*ε j*(x i^(p^2)-x j^(p^2))^d)
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) (p^2) → Cap (p^2) T.card) :
    False := by
  obtain ⟨T,_,hTc⟩ := exists_subset_card_eq
    (show d+2 ≤ (univ : Finset ι).card by rw [card_univ]; omega)
  have hT : Fintype.card T = d+2 := (Fintype.card_coe T).trans hTc
  have hx' : Function.Injective (fun i : T => x i.val) := hx.comp Subtype.val_injective
  obtain ⟨W,hfin,hD,hdeg,hb,hv⟩ := signed_space hp hd (by omega : d < Fintype.card T)
    hx' (ε := fun i : T => ε i.val) (fun i => hs _) (fun i j => hid _ _)
  have hh := twice_half (p := p) (by omega) 1
  rw [pow_one] at hh
  have hc : p*((p+1)/2-1)+(p+1)/2+2 = Fintype.card T := by
    have h := d_split (p := p) (by omega) hd (le_refl 1) (by decide)
    rw [show 2-1=1 by decide,pow_one,← show (p+1)/2-1=(p-1)/2 by omega] at h
    omega
  exact square_rows (a := (p+1)/2) (p := p) (by omega) (by omega) hc hx'
    (square_no_line hp hd hcap hT) W hD hdeg hb hv

end PaleySquare
