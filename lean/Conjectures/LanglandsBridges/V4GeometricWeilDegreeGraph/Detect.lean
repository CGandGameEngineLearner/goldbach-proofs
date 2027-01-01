import Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph.ConstantsCount

namespace DG
open Polynomial

set_option maxHeartbeats 400000 in
theorem detect : (by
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
    ∀ m : ℕ, 0 < m → ∃ U : Set A, IsOpen U ∧ 1 ∈ U ∧
      ∀ (s : G) (n : ℕ), res s ∈ U → deg s n → m ∣ n) := by
  classical
  intro k F _ _ _ _ _ P q size above stable geom E G isConstElt deg isLift S A res geomKer weil m hm
  letI : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  letI : Algebra k E := ((algebraMap F E).comp (algebraMap k F)).toAlgebra
  have hq : 1 < q := Finite.one_lt_card
  let D := fun b : ℕ => {x : E // x ^ (q ^ b) = x}
  have hcard (b : ℕ) (hb : 0 < b) : Nat.card (D b) = q ^ b := DG.count k E b hb
  have hfin (b : ℕ) (hb : 0 < b) : Finite (D b) := Nat.finite_of_card_ne_zero
    (by rw [hcard b hb]; exact pow_ne_zero _ (by omega))
  haveI := hfin m hm
  have hs (x : D m) : x.val ∈ S := by
    apply mem_separableClosure_iff.mpr
    apply (polySep k F m hm).of_dvd
    apply minpoly.dvd F x.val
    simp only [map_sub, map_pow, aeval_X, sub_eq_zero]
    exact x.property
  let j : D m → S := fun x => ⟨x.val,hs x⟩
  let U : Set A := ⋂ x : D m, (MulAction.stabilizer A (j x) : Set A)
  refine ⟨U,isOpen_iInter_of_finite (fun x => stabilizer_isOpen_of_isIntegral (K := F) (j x)),
    Set.mem_iInter.mpr (fun x => (MulAction.stabilizer A (j x)).one_mem),?_⟩
  intro s n hu hd
  have hfix (x : D m) : s x.val = x.val := by
    have h : res s (j x) = j x := Set.mem_iInter.mp hu x
    exact (AlgEquiv.restrictNormalHom_apply S s (j x)).symm.trans
      (congrArg (fun y : S => y.val) h)
  have hx (x : D m) : x.val ^ (q^n) = x.val := by
    have h := hd x.val ⟨m,hm,x.property⟩
    rwa [hfix x] at h
  suffices ∀ d : ℕ, (∀ x : D m, x.val ^ (q^d) = x.val) → m ∣ d from this n hx
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro h
    by_cases e : d = 0
    · subst d
      exact dvd_zero m
    have hd : 0 < d := Nat.pos_of_ne_zero e
    haveI := hfin d hd
    have hl : m ≤ d := by
      let f : D m → D d := fun x => ⟨x.val,h x⟩
      have hinj : Function.Injective f := fun x y hxy => Subtype.ext (congrArg (fun z : D d => z.val) hxy)
      have hle := Nat.card_le_card_of_injective f hinj
      rw [hcard m hm, hcard d hd] at hle
      exact le_of_not_gt fun hgt => not_lt_of_ge hle (pow_lt_pow_right₀ hq hgt)
    have hc : m ∣ (d-m) := by
      apply ih (d-m) (by omega)
      intro x
      have he : q^d = q^m * q^(d-m) := by rw [← pow_add,Nat.add_sub_of_le hl]
      have hh := h x
      rwa [he, pow_mul, x.property] at hh
    have hv := dvd_add (dvd_refl m) hc
    rwa [Nat.add_sub_of_le hl] at hv

end DG
