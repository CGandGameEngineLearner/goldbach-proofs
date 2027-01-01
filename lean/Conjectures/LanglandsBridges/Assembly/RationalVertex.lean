import Conjectures.LanglandsBridges.V3TraceRationalCechVertexLifts
import Conjectures.LanglandsBridges.V3TraceFilteredCubeStalkDetection

open Conjectures.LanglandsBridges
namespace LiuTraceLink

/-- In (24.12) the sign and degree shift use the zero coordinates `s`.
The Čech class thus has ones on the complement, not on `s`. -/
theorem rationalNonzeroVertex : (by
  classical
  exact
    ∀ (K : Type) [Field K] [IsAlgClosed K] (q : ℕ) (G : Type) [Group G]
      (F : G →* G) (A B₀ : Subgroup G) (n r : ℕ) (σ : Equiv.Perm (Fin n))
      (π : G →* Multiplicative (Fin n → K)) (N : ℕ → Subgroup G)
      (I : ℕ → Type) (U V : ∀ i, Set (I i))
      (t : ∀ i, N i →* Multiplicative (I i →₀ K)),
    let c := fun (i : ℕ) (g : N i) => (t i g).toAdd
    let vert := fun S : Finset (Fin n) => fun j => if j ∈ S then (1 : K) else 0
    1 < q → Function.Surjective π →
    (∀ g j, (π (F g)).toAdd (σ j) = (π g).toAdd j ^ q) →
    A ≤ π.ker → B₀ ≤ π.ker → (∀ g ∈ A, F g ∈ A) → (∀ g ∈ B₀, F g ∈ B₀) →
    N 0 = π.ker → N r = ⊥ → Antitone N →
    (∀ i, i < r → ∀ g : G, ∀ h ∈ N i, g*h*g⁻¹*h⁻¹ ∈ N (i+1)) →
    (∀ i, i < r → ∀ g : N i, (c i g = 0 ↔ g.val ∈ N (i+1))) →
    (∀ i, i < r → ∀ g : N i, ∃ h : N i, h.val = F g.val ∧ ∀ j, c i h j = (c i g j)^q) →
    (∀ i, i < r → U i ∪ V i = Set.univ) →
    (∀ i, i < r → ∀ x : I i →₀ K,
      ((∃ g : N i, g.val ∈ A ∧ c i g = x) ↔ (x.support : Set (I i)) ⊆ U i) ∧
      ((∃ g : N i, g.val ∈ B₀ ∧ c i g = x) ↔ (x.support : Set (I i)) ⊆ V i)) →
    ∀ (k : Type) [Field k] [CharZero k],
    let S := Finset (Fin n)
    let sign := fun s : S => (-1 : k) ^
      ((s.product s).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)).card
    let Op := Σ d : ℕ, Module.End k (Fin d → k)
    let W := fun x : Op => Fin x.1 → k
    let Gr := Bool → Op
    let tr := fun x : Gr => LinearMap.trace k (W (x false)) (x false).2 -
      LinearMap.trace k (W (x true)) (x true).2
    let shift := fun (s : S) (p : Bool) => if Even s.card then p else !p
    ∀ (T : ℕ → Gr) (B : ℕ → Gr) (M : S → Gr),
    (∀ p, (T 0 p).1 = 0) →
    (∀ j, j ≤ n →
      ∃ (a : ∀ p, W (T j p) →ₗ[k] W (T (j+1) p))
        (b : ∀ p, W (T (j+1) p) →ₗ[k] W (B j p))
        (c : ∀ p : Bool, W (B j p) →ₗ[k] W (T j (!p))),
        ∀ p, Function.Exact (a p) (b p) ∧ Function.Exact (b p) (c p) ∧
          Function.Exact (c p) (a (!p)) ∧
          (T (j+1) p).2.comp (a p) = (a p).comp (T j p).2 ∧
          (B j p).2.comp (b p) = (b p).comp (T (j+1) p).2 ∧
          (T j (!p)).2.comp (c p) = (c p).comp (B j p).2) →
    (∀ j, j ≤ n → ∀ p,
      ∃ (i : ∀ s : S, W (M s (shift s p)) →ₗ[k] W (B j p))
        (r : ∀ s : S, W (B j p) →ₗ[k] W (M s (shift s p))),
        (∑ s ∈ Finset.univ.filter (fun s : S => s.card = j), (i s).comp (r s)) = 1 ∧
        (∀ s, s.card = j → (r s).comp (i s) = 1) ∧
        (∀ s t : S, s.card = j → t.card = j → s ≠ t → (r t).comp (i s) = 0) ∧
        (∀ s : S, s.card = j → ∀ x, (B j p).2 (i s x) ∈ LinearMap.range (i (s.image σ))) ∧
        (∀ s : S, s.card = j → s.image σ = s →
          (B j p).2.comp (i s) = sign s • ((i s).comp (M s (shift s p)).2))) →
    tr (T (n+1)) ≠ 0 →
    ∃ s : S, s.image σ = s ∧ tr (M s) ≠ 0 ∧
      ∃ g : G, F g = g ∧ (π g).toAdd = vert sᶜ ∧
        (∀ j, (π g).toAdd j = 0 ↔ j ∈ s) ∧
        ∀ h : G, F h = h → (π h).toAdd = vert sᶜ →
          ∃ a ∈ A, ∃ b ∈ B₀, F a = a ∧ F b = b ∧ h = a*g*b⁻¹) := by
  classical
  intro K _ _ q G _ F A B n r σ π N I U V t c vert hq onto frob subA subB fa fb n0 nr anti comm ker fr cover lifts
  obtain ⟨_,classify,vertex⟩ := V3TraceRationalCechVertexLifts K q G F A B n r σ π N I U V t
    hq onto frob subA subB fa fb n0 nr anti comm ker fr cover lifts
  intro k _ _ S sign Op W Gr tr shift T layers M start cycles pieces nz
  obtain ⟨s,hs,hn⟩ := (V3TraceFilteredCubeStalkDetection k n σ T layers M start cycles pieces).2 nz
  have hc : (sᶜ : Finset (Fin n)).image σ = sᶜ := by
    ext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    have hi : σ i ∈ s ↔ i ∈ s := by
      conv_lhs => rw [← hs]
      simp [Finset.mem_image]
    simp only [Finset.mem_image, σ.injective.eq_iff, exists_eq_right, Finset.mem_compl, hi]
  obtain ⟨g,hg,hval⟩ := vertex sᶜ hc
  refine ⟨s,hs,hn,g,hg,hval,?_,?_⟩
  · intro j
    rw [hval]
    by_cases hj : j ∈ s <;> simp [hj]
  intro h hh hπ
  apply (classify h g hh hg).mp
  exact Multiplicative.toAdd.injective (hπ.trans hval.symm)

#print axioms rationalNonzeroVertex
end LiuTraceLink
