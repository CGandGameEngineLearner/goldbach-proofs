import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev

set_option maxHeartbeats 400000 in
theorem DG.cheb : (by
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
    (∃ b : ℕ, 0 < b ∧ ∃ s : G, deg s b) ∧
    Dense {s : G | ∃ n, deg s n} ∧
    ∀ v : P, ∀ s : G, isLift v s → ∃ n, 0 < n ∧ size v = q ^ n ∧ deg s n) := by
  classical
  intro k F _ _ _ _ _ P q size above stable geom E G c deg isLift S A res geomKer weil
  obtain ⟨h,_,hd⟩ := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev k F
  have hl (v : P) : ∃ s : G, isLift v s := by
    obtain ⟨n,_,_,⟨T,hT⟩,hh,_⟩ := h v
    obtain ⟨s,hs⟩ := hh T hT
    exact ⟨s,T,hT,hs⟩
  choose f hf using hl
  have hD := hd ∅ 0 f hf
  have get (v : P) (s : G) (hs : isLift v s) : ∃ n, 0 < n ∧ size v = q ^ n ∧ deg s n := by
    obtain ⟨n,hn,hq,_,_,he⟩ := h v
    exact ⟨n,hn,hq,he s hs⟩
  refine ⟨?_,hD.mono ?_,get⟩
  · obtain ⟨s,v,_⟩ := hD.nonempty
    obtain ⟨n,hn,_,hd⟩ := get v _ (hf v)
    exact ⟨n,hn,f v,hd⟩
  · rintro s ⟨v,_,_,a,_,rfl⟩
    obtain ⟨n,_,_,hdeg⟩ := get v _ (hf v)
    refine ⟨n,?_⟩
    intro x hx
    have ha : c (a⁻¹ x) := by
      obtain ⟨r,hr,hx⟩ := hx
      exact ⟨r,hr,by rw [← map_pow,hx]⟩
    change a (f v (a⁻¹ x)) ^ (q ^ n) = x
    rw [← map_pow,hdeg _ ha]
    exact a.apply_symm_apply x
