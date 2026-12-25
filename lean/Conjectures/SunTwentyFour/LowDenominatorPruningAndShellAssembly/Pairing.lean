import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.TraceCycles
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Interpolation

open Finset
noncomputable section
namespace SunLow

variable {α : Type} [DecidableEq α]

lemma price_sum {Ω : Type} [Field Ω] (v : α → Ω) (ψ : Ω → ℂ)
    (h0 : ψ 0 = 1) (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) (D : Multiset α) :
    OrbitData.weight (fun x => ψ (v x)) D = ψ (D.map v).sum := by
  induction D using Multiset.induction with
  | empty => simp [OrbitData.weight,h0]
  | cons x D ih =>
    unfold OrbitData.weight at *
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,hψ,ih]

lemma exact_balance {Ω : Type} [Field Ω] [DecidableEq Ω] (v : α → Ω) (ψ : Ω → ℂ)
    (h0 : ψ 0 = 1) (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (a : Ω) (ha : ψ a ≠ 1)
    (A B : Finset (Multiset α)) {m n : ℕ} (hm : 0 < m)
    (H : ∀ t ∈ ({0,a} : Finset Ω), ∃ f : Multiset α → Multiset α → ℕ,
      (∀ D ∈ A, ∑ E ∈ B, f D E = m) ∧ (∀ E ∈ B, ∑ D ∈ A, f D E = n) ∧
      ∀ D ∈ A, ∀ E ∈ B, f D E ≠ 0 → ((D+E).map v).sum = t) :
    ∑ D ∈ A, OrbitData.weight (fun x => ψ (v x)) D = 0 := by
  classical
  refine balanced_sum (B:=B) (v:=fun E => ψ (-(E.map v).sum)) ?_
  refine ⟨m,n,hm,1,ψ a,Ne.symm ha,?_⟩
  intro c hc
  obtain ⟨t,ht,rfl⟩ : ∃ t ∈ ({0,a} : Finset Ω), c = ψ t := by
    rcases mem_insert.mp hc with h|h
    · exact ⟨0,by simp,h.trans h0.symm⟩
    · exact ⟨a,by simp,mem_singleton.mp h⟩
  obtain ⟨f,h1,h2,h3⟩ := H t ht
  refine ⟨f,h1,h2,?_⟩
  intro D hd E he hne
  have e := h3 D hd E he hne
  rw [Multiset.map_add,Multiset.sum_add] at e
  rw [price_sum v ψ h0 hψ,← hψ,← e,add_neg_cancel_right]

open scoped Classical
open Polynomial

def Pairing : Prop :=
  ∃ J : ℕ, ∀ (q : ℕ) [Fact q.Prime], 3 < q →
    ∀ (G : Polynomial (ZMod q)) (b : ZMod q), 3 ≤ G.natDegree → G.natDegree ≤ 4 →
      G.Separable → b ≠ 0 → ∀ d : ℕ, 2^J < d →
      let U := orbitModel G b
      ∃ l m n : ℕ, 0 < m ∧ ∀ t ∈ ({0,1} : Finset (Clo q)),
        ∃ f : Multiset (Point G b) → Multiset (Point G b) → ℕ,
          (∀ D ∈ U.divisors d, ∑ E ∈ U.divisors l, f D E = m) ∧
          (∀ E ∈ U.divisors l, ∑ D ∈ U.divisors d, f D E = n) ∧
          ∀ D ∈ U.divisors d, ∀ E ∈ U.divisors l, f D E ≠ 0 →
            ((D+E).map (fun x => x.val.2⁻¹)).sum = t

theorem vanishing_of_pairing (H : Pairing) : Vanishing := by
  obtain ⟨J,h⟩ := H
  refine ⟨J,?_⟩
  intro q hh hq G b hl hu hs hb z hz ψ h0 hψ hp d hd
  obtain ⟨l,m,n,hm,hf⟩ := h q hq G b hl hu hs hb d hd
  have h1 := hp 1
  rw [map_one,ZMod.val_one,pow_one] at h1
  have hn : ψ 1 ≠ 1 := by
    rw [h1]
    simpa only [pow_one] using hz.pow_ne_one_of_pos_of_lt one_ne_zero (by omega : 1 < q)
  exact exact_balance (fun x : Point G b => x.val.2⁻¹) ψ h0 hψ 1 hn
    ((orbitModel G b).divisors d) ((orbitModel G b).divisors l) hm hf

theorem prime_of_pairing (H : Pairing) : PrimeBound :=
  prime_of_vanishing (vanishing_of_pairing H)

end SunLow
