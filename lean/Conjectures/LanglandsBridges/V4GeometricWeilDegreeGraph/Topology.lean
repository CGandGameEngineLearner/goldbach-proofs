import Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph.TopologyRes
import Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph.TopologyGraph
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Cyclic

namespace DG

set_option maxHeartbeats 400000 in
theorem topology : (by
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
    ∀ (W : Subgroup (A × Multiplicative ℤ)),
    let i := (MonoidHom.fst A (Multiplicative ℤ)).comp W.subtype
    let d := (MonoidHom.snd A (Multiplicative ℤ)).comp W.subtype
    let D := fun w => (d w).toAdd
    (∀ g : G, g ∈ weil ↔ ∃ w : W, i w = res g) →
    (∀ g : G, g ∈ geomKer ↔ ∃ w : W, i w = res g ∧ D w = 0) →
    Dense {s : G | ∃ n, deg s n} → Function.Injective i →
    (∀ w : W, ∃! g : G, i w = res g) ∧ Continuous i ∧ DenseRange i ∧
    IsOpen (d.ker : Set W) ∧ IsCompact (d.ker : Set W) ∧
    ∀ r : W → G, (∀ w, i w = res (r w)) →
      (∀ x y : W, r (x*y) = r x * r y) ∧ Continuous r ∧
      ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (a : G → H),
        (∀ g ∈ weil, ∀ h ∈ weil, a (g*h) = a g * a h) →
        (Continuous (fun w => a (r w)) ↔ ContinuousOn a geomKer)) := by
  classical
  intro k F _ _ _ _ _ P q size above stable geom E G isConstElt deg isLift S A res geomKer weil
    W i d D hw hk hd hi
  have : CompactSpace G := PL.aut_compact F E
  have hdense : Dense weil := by
    apply hd.mono
    rintro g ⟨n,hn⟩
    exact ⟨n,Or.inl hn⟩
  have hclosed : IsClosed geomKer := by
    have he : geomKer = ⋂ x : E, ⋂ _ : isConstElt x, (MulAction.stabilizer G x : Set G) := by
      ext g
      constructor
      · intro h
        exact Set.mem_iInter₂.mpr fun x hx => h x hx
      · intro h x hx
        exact Set.mem_iInter₂.mp h x hx
    rw [he]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      (MulAction.stabilizer G x).isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral x)
  exact topologyGraph res (resBij F) (resCont F) weil geomKer hdense hclosed W hw hk hi

end DG
