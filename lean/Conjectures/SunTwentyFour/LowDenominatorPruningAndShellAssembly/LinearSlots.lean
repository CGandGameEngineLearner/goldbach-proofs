import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Sections

open Finset Module
open scoped Classical
noncomputable section
namespace SunLow

lemma linear_fibre {K V W : Type} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [DecidableEq W]
    (T : V →ₗ[K] W) (ht : Function.Surjective T) (b : W) :
    (univ.filter (fun v => T v = b)).card =
      Fintype.card K ^ (finrank K V - finrank K W) := by
  obtain ⟨a,ha⟩ := ht b
  let e : ↥(univ.filter (fun v => T v = b)) ≃ ↥(LinearMap.ker T) :=
    { toFun := fun x => ⟨x.val-a,LinearMap.mem_ker.mpr
        (by rw [map_sub,(mem_filter.mp x.property).2,ha,sub_self])⟩
      invFun := fun x => ⟨x.val+a,mem_filter.mpr ⟨mem_univ _,by
        rw [map_add,LinearMap.mem_ker.mp x.property,zero_add,ha]⟩⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun x => Subtype.ext (add_sub_cancel_right _ _) }
  have hd := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ht,finrank_top] at hd
  let _ : Fintype (LinearMap.ker T) := Fintype.ofFinite _
  rw [← Fintype.card_coe,Fintype.card_congr e,Module.card_eq_pow_finrank (K:=K)]
  congr 1
  omega

variable {α K V : Type} [DecidableEq α] [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V]

def LinearSlots (K : Type) [Field K] [Module K V] (r : ℕ) (Z : V → Multiset α)
    (D : Multiset α) : Prop :=
  ∃ (T : V →ₗ[K] (Fin r → K)) (b : Fin r → K), Function.Surjective T ∧
    ∀ v, D ≤ Z v ↔ T v = b

lemma slot_count {r : ℕ} {Z : V → Multiset α} {D : Multiset α}
    (hh : LinearSlots K r Z D) :
    (univ.filter (fun v => D ≤ Z v)).card = Fintype.card K ^ (finrank K V - r) := by
  obtain ⟨T,b,ht,he⟩ := hh
  have h := linear_fibre T ht b
  simpa only [he,finrank_pi,Fintype.card_fin] using h

lemma affine_pair (U : OrbitData α) {d l : ℕ}
    (Z : V → Multiset α) (hz : ∀ v, Z v ∈ U.divisors (d+l))
    (hd : ∀ D ∈ U.divisors d, LinearSlots K d Z D)
    (hl : ∀ E ∈ U.divisors l, LinearSlots K l Z E)
    {Ω : Type} [AddCommMonoid Ω] (v : α → Ω) (t : Ω)
    (ht : ∀ i, ((Z i).map v).sum = t) :
    ∃ f : Multiset α → Multiset α → ℕ,
      (∀ D ∈ U.divisors d, ∑ E ∈ U.divisors l, f D E = Fintype.card K ^ (finrank K V - d)) ∧
      (∀ E ∈ U.divisors l, ∑ D ∈ U.divisors d, f D E = Fintype.card K ^ (finrank K V - l)) ∧
      ∀ D ∈ U.divisors d, ∀ E ∈ U.divisors l, f D E ≠ 0 →
        ((D+E).map v).sum = t :=
  incidence_pair U (s:=univ) (Z:=Z) (fun i _ => hz i)
    (fun D hD => slot_count (hd D hD)) (fun E hE => slot_count (hl E hE))
    v t (fun i _ => ht i)

end SunLow
