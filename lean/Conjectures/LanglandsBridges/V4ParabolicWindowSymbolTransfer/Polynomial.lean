import Mathlib
open MvPolynomial
namespace PWS
variable {I P W : Type} [Group P] [AddCommGroup W] [Module ℂ W]
    [Module (MvPolynomial I ℂ) W] [IsScalarTower ℂ (MvPolynomial I ℂ) W]

theorem finiteExponents (T : Finset I) (N : ℕ) :
    ∃ s : Finset (I →₀ ℕ), ∀ p : MvPolynomial I ℂ, p.vars ⊆ T → p.totalDegree ≤ N →
      p.support ⊆ s := by
  classical
  let S := {d : I →₀ ℕ | d.support ⊆ T ∧ ∀ i, d i ≤ N}
  let e : S → ↥T → Fin (N+1) := fun x i => ⟨x.val i.val,Nat.lt_succ_of_le (x.property.2 _)⟩
  have hi : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ T
    · exact congrArg Fin.val (congrFun h ⟨i,hi⟩)
    · have hx : x.val i = 0 := Classical.byContradiction fun ht => hi (x.property.1 (Finsupp.mem_support_iff.mpr ht))
      have hy : y.val i = 0 := Classical.byContradiction fun ht => hi (y.property.1 (Finsupp.mem_support_iff.mpr ht))
      rw [hx,hy]
  haveI : Finite S := Finite.of_injective e hi
  letI := Fintype.ofFinite S
  refine ⟨S.toFinset,fun p hp hn d hd => Set.mem_toFinset.mpr ⟨?_,?_⟩⟩
  · exact fun i hi => hp ((mem_vars_iff_mem_support i).mpr ⟨d,hd,hi⟩)
  · exact fun i => (le_degreeOf_of_mem_support i hd).trans ((degreeOf_le_totalDegree p i).trans hn)

theorem word {ι : I → Type} [∀ i, Fintype (ι i)] (r : ∀ i, ι i → P) (c : I → ℂ)
    (w : ℕ → P → W) (F : P → ℂ)
    (hx : ∀ m : ℕ, ∀ i x, (X i : MvPolynomial I ℂ) • w m x = ∑ a, w m (x*r i a))
    (hs : ∀ i x, (∑ a, F (x*r i a)) = c i * F x)
    (p : MvPolynomial I ℂ) :
    ∀ x : P, ∃ T : Finset P, ∀ (m : ℕ) (η : Module.Dual ℂ W),
      (∀ y∈T, η (w m y) = F y) → η (p • w m x) = aeval c p * F x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro x
    refine ⟨{x},fun m η h => ?_⟩
    have he : (C a : MvPolynomial I ℂ) • w m x = a • w m x :=
      algebraMap_smul (MvPolynomial I ℂ) _ _
    rw [he,map_smul η a, h _ (Finset.mem_singleton_self x),smul_eq_mul,aeval_C]
    rfl
  | add p q hp hq =>
    intro x
    obtain ⟨T,hT⟩ := hp x
    obtain ⟨U,hU⟩ := hq x
    refine ⟨T ∪ U,fun m η h => ?_⟩
    rw [add_smul,map_add,hT _ _ (fun y hy => h y (Finset.mem_union_left _ hy)),
      hU _ _ (fun y hy => h y (Finset.mem_union_right _ hy)),map_add,add_mul]
  | mul_X p i hp =>
    intro x
    choose T hT using fun a => hp (x*r i a)
    refine ⟨Finset.univ.biUnion T,fun m η h => ?_⟩
    have hv (a : ι i) : η (p • w m (x*r i a)) = aeval c p * F (x*r i a) :=
      hT a _ _ fun y hy => h y (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hy⟩)
    rw [mul_smul,hx,Finset.smul_sum,map_sum,Finset.sum_congr rfl (fun a _ => hv a),
      ← Finset.mul_sum, hs,map_mul,aeval_X,mul_assoc]
end PWS