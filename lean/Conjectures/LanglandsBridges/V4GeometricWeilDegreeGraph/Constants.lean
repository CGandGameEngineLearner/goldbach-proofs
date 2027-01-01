import Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph.ConstantsCount

namespace DG

open Polynomial

set_option maxHeartbeats 400000 in
theorem constants : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let q := Nat.card k
    let size := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let above := fun (L : Type) [Field L] [Algebra F L]
      (v : P) (T : ValuationSubring L) =>
      T.comap (algebraMap F L) = v.val
    let stable := fun (L : Type) [Field L] [Algebra F L]
      (T : ValuationSubring L) (s : L ≃ₐ[F] L) =>
      (∀ x : L, s x ∈ T ↔ x ∈ T)
    let geom := fun (L : Type) [Field L] [Algebra F L]
      (v : P) (T : ValuationSubring L) (s : L ≃ₐ[F] L) =>
      stable L T s ∧ ∀ x ∈ T, T.valuation ((s x) ^ size v - x) < 1
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let isConstElt := fun x : E => ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x
    let deg := fun (s : G) (n : ℕ) =>
      ∀ x : E, isConstElt x → (s x) ^ (q ^ n) = x
    let isLift := fun (v : P) (s : G) =>
      ∃ T : ValuationSubring E, above E v T ∧ geom E v T s
    let S := separableClosure F E
    let A := S ≃ₐ[F] S
    let res := AlgEquiv.restrictNormalHom (F := F) (K₁ := E) S
    let geomKer := {g : G | ∀ x, isConstElt x → g x = x}
    let weil := {g : G | ∃ j, deg g j ∨ deg g⁻¹ j}
    ∀ b : ℕ, 0 < b → (∃ s : G, deg s b) → (∀ s : G, ∀ n, deg s n → b ∣ n) →
      Dense {s : G | ∃ n, deg s n} →
      Nat.card {x : F // ∃ r : ℕ, 0 < r ∧ x ^ (q ^ r) = x} = q ^ b) := by
  classical
  intro k F _ _ _ _ _ P q size above stable geom E G isConstElt deg isLift S A res
    geomKer weil b hb hs hd dense
  letI : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  letI : Algebra k E := ((algebraMap F E).comp (algebraMap k F)).toAlgebra
  obtain ⟨s,hs⟩ := hs
  let C := {x : F // ∃ r : ℕ, 0 < r ∧ x ^ (q ^ r) = x}
  let R := {x : E // x ^ (q ^ b) = x}
  have sub (x : C) : (algebraMap F E x.val) ^ (q ^ b) = algebraMap F E x.val := by
    obtain ⟨r,hr,he⟩ := x.property
    have hx := hs (algebraMap F E x.val) ⟨r,hr,by rw [← map_pow,he]⟩
    rwa [s.commutes] at hx
  let f : C → R := fun x => ⟨algebraMap F E x.val,sub x⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext ((algebraMap F E).injective (congrArg Subtype.val he))
  have onto : Function.Surjective f := by
    intro x
    have hx (j : ℕ) : x.val ^ (q ^ (b*j)) = x.val := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,x.property]
    have fix (g : G) : g x.val = x.val := by
      let H := MulAction.stabilizer G x.val
      have cl : IsClosed (H : Set G) :=
        OpenSubgroup.isClosed ⟨H,stabilizer_isOpen_of_isIntegral (K:=F) x.val⟩
      have le : {t : G | ∃ n, deg t n} ⊆ (H : Set G) := by
        rintro t ⟨n,hn⟩
        obtain ⟨j,rfl⟩ := hd t n hn
        change t x.val = x.val
        have he := hn x.val ⟨b,hb,x.property⟩
        rwa [← map_pow,hx] at he
      exact show g ∈ H from closure_minimal le cl (dense g)
    have hsep : x.val ∈ S := by
      apply mem_separableClosure_iff.mpr
      apply (polySep k F b hb).of_dvd
      apply minpoly.dvd
      rw [map_sub,map_pow,aeval_X,sub_eq_zero]
      exact x.property
    let y : S := ⟨x.val,hsep⟩
    have hy : y ∈ Set.range (algebraMap F S) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=F) y).mpr
      intro t
      apply (algebraMap S E).injective
      exact (t.liftNormal_commutes E y).symm.trans (fix _)
    obtain ⟨z,hz⟩ := hy
    have he : algebraMap F E z = x.val := congrArg Subtype.val hz
    refine ⟨⟨z,b,hb,?_⟩,Subtype.ext he⟩
    apply (algebraMap F E).injective
    rw [map_pow,he,x.property]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf,onto⟩)).trans (count k E b hb)

end DG
