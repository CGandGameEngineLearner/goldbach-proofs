import Conjectures.LanglandsBridges.Assembly.CompactOrbitLift
namespace LiuCuspLink
open LiuOrbitLink AdjointSatake
open scoped Classical
attribute [local instance] Packet.grp Packet.av Packet.mv Packet.ah Packet.mh Packet.ad Packet.md
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ K : Subgroup G} {d : ℕ}
/-- One parameter controls both the dual trace identities and all excursion values. -/
theorem fromDualTrace {Y : Type} (C : Y → Chart K d) (fin : FiniteMass Γ K) :
    ∃ b : ∀ y, ℕ → ((C y).D →₀ ℂ),
    (∀ y j, (C y).sat (b y j) = (C y).M.charpoly.coeff j) ∧
    let T := fun y j => op Γ K (ker K (C y).a (b y j))
    ∀ (k Δ P Z H W : Type) [NontriviallyNormedField k] [IsAlgClosed k] [CharZero k]
      [Group Δ] [TopologicalSpace Δ] [PartialOrder P] [WellFoundedLT P]
      [Group H] [TopologicalSpace H] [Group W]
      (ι : k ≃+* ℂ) (rows : Rows k ι Γ K P Z)
      (incl : W →* Δ) (δ : Δ →* H) (_hδ : Continuous δ)
      (ad : H →* Matrix (Fin d) (Fin d) k) (_had : Continuous ad)
      (F : Y → Δ) (deg : Y → ℕ) (f : Orbit Γ K → k)
         (R : P → Type) [∀ p, CommRing (R p)] [∀ p, Algebra ℂ (R p)]
         [∀ p, Algebra.FiniteType ℂ (R p)] (a : ∀ p, Y → ℕ → R p)
         (act : ∀ p, R p →ₐ[ℂ] Module.End ℂ (Z → ℂ)),
    let U := ad.comp δ
    let coeff := fun y j => ι ((U (F y)).charpoly.coeff j)
    let ct := fun p (h : Orbit Γ K → ℂ) z => ∑ i, ι (rows.wt p z i) * h (rows.arg p z i)
    let lower := fun p h => ∀ q, q < p → ct q h = 0
    IsCompact (K : Set G) → IsOpen (K : Set G) → f ≠ 0 →
       (∀ W : Submodule k (Fin d → k), (∀ g x, x ∈ W → (U g).mulVec x ∈ W) →
         ∃ W' : Submodule k (Fin d → k), (∀ g x, x ∈ W' → (U g).mulVec x ∈ W') ∧ IsCompl W W') →
       (∀ x, (∀ g, (U g).mulVec x = x) → x = 0) →
       (∀ y, 0 < deg y) →
       (∀ y t, (U (F y)).charpoly.IsRoot t → ‖t‖ = 1) →
       (∀ z : kˣ, ‖(z : k)‖ = 1 → ∃ ψ : Δ →* kˣ,
         Continuous (fun g => (ψ g : k)) ∧ ∀ y, ψ (F y) = z ^ deg y) →
    (∀ y j, j ≤ d → ∀ v, (Function.support v).Finite →
      pair Γ K (ι ∘ f) (T y j v) = coeff y j * pair Γ K (ι ∘ f) v) →
       (∀ p y j h, j ≤ d → lower p h →
         lower p (T y j h) ∧ ct p (T y j h) = act p (a p y j) (ct p h)) →
       (∀ p (χ : R p →ₐ[ℂ] ℂ), ∃ (A : Δ →* Matrix (Fin d) (Fin d) k) (u : Fin d → kˣ)
         (S : Set Y) (y₀ : Y) (v : Fin d → k),
         Continuous A ∧ Dense {g : Δ | ∃ y ∈ S, ∃ h : Δ, g = h * F y * h⁻¹} ∧ y₀ ∈ S ∧
         (A (F y₀)).IsUpperTriangular ∧ (∀ i, ‖A (F y₀) i i‖ = 1) ∧
         (∀ g i j, A g i j ≠ 0 → u i = u j) ∧
         v ≠ 0 ∧ (∀ g, (A g).mulVec v = v) ∧ (∀ i, v i ≠ 0 → u i = 1) ∧
         ∀ y ∈ S, ∀ j, j ≤ d → χ (a p y j) =
           ι (((Matrix.diagonal fun i => (u i : k) ^ deg y) * A (F y)).charpoly.coeff j)) →
    ∀ (test : ∀ n : ℕ, Set ((Fin n → H) → k))
    (_ht : ∀ n, ∀ u ∈ test n, Continuous u)
    (A : ∀ n, ↥(test n) → (Fin n → Δ) → Module.End k rows.space)
    (p : ∀ n, ↥(test n) → Packet (W := Fin n → W) (⊤ : Submodule k (Orbit Γ K →₀ k)))
    (_dense : DenseRange incl) (_comm : ∀ n u l v g h, Function.Commute (A n u g) (A l v h))
    (_cont : ∀ n u v y, Continuous (fun g => (A n u g v).val y))
    (_onPoint : ∀ n u y, (p n u).P (p n u).a₀ (Finsupp.single y 1) = f y / (mass Γ K y : k))
    (_prescribed : ∀ n (u : ↥(test n)) (w : Fin n → W),
      u.val (δ ∘ (incl ∘ w)) = (p n u).ξ ((p n u).δ w (p n u).x))
    (_realize : ∀ n u (w : Fin n → W) (g : (p n u).G), (p n u).q g = w → ∀ h : rows.space,
      ∃ d : (p n u).D, (p n u).sp d = (p n u).R g ((p n u).sp ((p n u).cr (rows.encode h))) ∧
        (p n u).an d = rows.encode (A n u (incl ∘ w) h)),
    ∃ h : rows.space, leftFunction h.val ≠ 0 ∧ IsCompact (Function.support (leftFunction h.val)) ∧
      (∃ L : Subgroup G, IsOpen (L : Set G) ∧ IsCompact (L : Set G) ∧ K ≤ L ∧
        ∀ a ∈ L, ∀ g, leftFunction h.val (QuotientGroup.mk (g*a)⁻¹) = leftFunction h.val (QuotientGroup.mk g⁻¹)) ∧
      (∀ q z, ∑ i, rows.wt q z i * leftFunction h.val
        (QuotientGroup.mk ((rows.arg q z i).out)⁻¹) = 0) ∧
      ∀ n (u : ↥(test n)) (t : Fin n → Δ),
        leftFunction (A n u t h).val = u.val (δ ∘ t) • leftFunction h.val := by
  obtain ⟨b,sat,hcompact,criterion⟩ := adjointCusp C fin
  refine ⟨b,sat,?_⟩
  intro T k Δ P Z H W _ _ _ _ _ _ _ _ _ _ ι rows incl δ hδ ad had F deg f R _ _ _ a act
    U coeff ct lower hk ho nf ss inv hdeg units extend dual transfer boundary test ht A p dense comm cont onPoint prescribed realize
  have massOne (q : P) (z : Z) : ∑ i, ι (rows.wt q z i) = 1 := by rw [← map_sum,rows.massOne,map_one]
  have van := (criterion k Δ P Z ι U F deg (ι ∘ f) (fun _ _ => 1) rows.len rows.arg
    (fun q z i => ι (rows.wt q z i)) R a act (had.comp hδ) ss inv hdeg units extend
    (fun y j hj => weak_one _ _ _ (hcompact y j) (dual y j hj)) massOne transfer boundary).2.2
  exact rows.compactJoint hk ho incl δ hδ test ht fin f nf (fun q z => congrFun (van q) z)
    A p dense comm cont onPoint prescribed realize

#print axioms fromDualTrace
end LiuCuspLink
