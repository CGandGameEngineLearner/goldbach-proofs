import Conjectures.LanglandsBridges.BridgeV1ChamberAnnihilatorToAutomorphicQuotient
import Conjectures.LanglandsBridges.BridgeV1EisensteinSumHeckeModel
import Conjectures.LanglandsBridges.DanusInducedSimpleRealization
open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
example : (by
  classical
  exact
    ∀ (G I X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (Γ J : Subgroup G) (cl : G → X)
      (σ : Representation ℂ G (G → ℂ)) (B : Submodule ℂ (G → ℂ))
      (n : I → ℕ) (g : ∀ i, Fin (n i) → G) (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let fixed := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      let cyc := fun f : G → ℂ => Submodule.span ℂ (Set.range (fun a => σ a f))
      let op := fun (i : I) (f : G → ℂ) => ∑ l, w i l • σ (g i l) f
      IsOpen (J : Set G) → IsCompact (J : Set G) → Function.Surjective cl →
      (∀ a b, Iff (cl a = cl b) (∃ γ : ↥Γ, ∃ j : ↥J, b = γ.val*a*j.val)) →
      (∀ a f x, σ a f x = f (x*a)) →
      (∀ f, fixed f → (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧ f ∈ D ∧
        ∀ i, ∀ h ∈ D, op i h ∈ D) → f ∈ B) →
      (∀ f ∈ B, (∀ a, σ a f ∈ B) ∧ IsLocallyConstant (fun a => σ a f)) →
      (∀ f ∈ B, fixed f → (∀ i, op i f = c i • f) →
        ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
          ∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
            ∀ h, Iff (h ∈ D) (h ∈ cyc f ∧ ∀ k ∈ K, σ k h = h)) →
      ∀ [Module (MvPolynomial I ℂ) (X →₀ ℂ)] [IsScalarTower ℂ (MvPolynomial I ℂ) (X →₀ ℂ)]
        [Module.Finite (MvPolynomial I ℂ) (X →₀ ℂ)],
      let δ := fun a => Finsupp.single (cl a) (1 : ℂ)
      (∀ i a, (MvPolynomial.X i : MvPolynomial I ℂ) • δ a =
        ∑ l, w i l • δ (a * g i l)) →
      ∀ (N d : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type) [CommRing O] [IsDomain O] [Algebra ℂ O]
        (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
        (pt : O →ₐ[ℂ] ℂ) (H : I → Matrix (Fin d) (Fin d) O)
        (F : Ω → (Fin d → ℂ) →ₗ[ℂ] (G → ℂ)),
      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (a : ℂ),
        ev x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j) →
      (∀ x, Function.Injective (F x) ∧ ∀ u, fixed (F x u)) →
      (∀ x i u, op i (F x u) = F x (((H i).map (ev x)).mulVec u)) →
      (∃ u : Fin d → ℂ, u ≠ 0 ∧ ∀ i, ((H i).map pt).mulVec u = c i • u) →
      (∀ p : MvPolynomial I ℂ, (∀ z : X →₀ ℂ, p • z = 0) → MvPolynomial.aeval c p = 0) ∧
      ∃ f : G → ℂ, f ≠ 0 ∧ fixed f ∧ f ∈ B ∧ (∀ i, op i f = c i • f) ∧
      let U := cyc f
      U ≤ B ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = σ a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = f ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        (∀ i, ∑ l, w i l • π (g i l) v = c i • v) ∧
        (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x))
) := BridgeV1ChamberAnnihilatorToAutomorphicQuotient
#print axioms BridgeV1ChamberAnnihilatorToAutomorphicQuotient

theorem changeReps {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (J : Subgroup G) (a : G) (n m : ℕ) (g : Fin n → G) (t : Fin m → G)
    (hg : (∀ z, Iff (z ∈ DoubleCoset.doubleCoset a J J) (∃ i, (g i)⁻¹ * z ∈ J)) ∧
      (∀ i j, (g i)⁻¹ * g j ∈ J → i = j))
    (ht : (∀ z, Iff (z ∈ DoubleCoset.doubleCoset a J J) (∃ i, (t i)⁻¹ * z ∈ J)) ∧
      (∀ i j, (t i)⁻¹ * t j ∈ J → i = j))
    (ρ : Representation ℂ G W) (v : W) (hv : ∀ k ∈ J, ρ k v = v) :
    ∑ i, ρ (g i) v = ∑ j, ρ (t j) v := by
  classical
  have trans {x y z : G} (h : x⁻¹ * y ∈ J) (k : y⁻¹ * z ∈ J) : x⁻¹ * z ∈ J := by
    simpa [mul_assoc] using J.mul_mem h k
  have sym {x y : G} (h : x⁻¹ * y ∈ J) : y⁻¹ * x ∈ J := by
    simpa using J.inv_mem h
  have h : ∀ i, ∃ j, (t j)⁻¹ * g i ∈ J := fun i =>
    (ht.1 _).mp ((hg.1 _).mpr ⟨i, by simp⟩)
  choose r hr using h
  have hinj : Function.Injective r := by
    intro i j hij
    have h' := hr i
    rw [hij] at h'
    exact hg.2 i j (trans (sym h') (hr j))
  have hsur : Function.Surjective r := by
    intro j
    obtain ⟨i, hi⟩ := (hg.1 (t j)).mp ((ht.1 _).mpr ⟨j, by simp⟩)
    exact ⟨i, ht.2 _ _ (trans (hr i) hi)⟩
  refine Fintype.sum_equiv (Equiv.ofBijective r ⟨hinj, hsur⟩) _ _ ?_
  intro i
  change ρ (g i) v = ρ (t (r i)) v
  have he := congrArg (ρ (t (r i))) (hv _ (hr i))
  simpa [← mul_apply_eq_comp, ← map_mul] using he

theorem seriesToQuotient : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module ℂ V]
      (P J : Subgroup G) (H : I → Subgroup G) (τ : Representation ℂ (↥P) V)
      (v : V) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let _R := Representation.coind P.subtype τ
      IsOpen (J : Set G) → v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →
      (∀ i, ∀ x ∈ H i, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) →
      (∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i) →
      (∀ i l, g i l ∈ H i) →
      (∀ i, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n i)), ∀ l,
        w i (σ l) = w i l ∧ (g i (σ l))⁻¹ * j * g i l ∈ J) →
      (∀ i, ∀ p : Fin (n i) → ↥P, (∀ l, (p l).val⁻¹ * g i l ∈ J) →
        ∑ l, w i l • τ (p l) v = c i • v) →

      ∀ a : I → G, (∀ i l, w i l = 1) →
      (∀ i, (∀ z, Iff (z ∈ DoubleCoset.doubleCoset (a i) J J) (∃ j, (g i j)⁻¹ * z ∈ J)) ∧
        (∀ j k, (g i j)⁻¹ * g i k ∈ J → j = k)) →
      ∀ (C Γ : Subgroup G) (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : G → V) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ J, f (a*k) = f a
      IsCompact (C : Set G) → J ≤ C → IsClosed (P : Set G) →
      (∀ a : G, ∃ p : ↥P, ∃ c : ↥C, a = p.val * c.val) →
      (∀ p : ↥P, p.val ∈ C → h p = 1) →
      (∀ p : ↥P, p.val ∈ Γ → h p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v) →
      (∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x)) →
      ∀ (D : Type) (rep : D → ↥Γ),
      (∀ γ : ↥Γ, ∃! i, γ.val * (rep i).val⁻¹ ∈ P) →
      (∀ x f, sectionAt x f → ∀ a : G, Summable (fun i => ℓ (f ((rep i).val * a)))) →

      (∀ x f, sectionAt x f → (∀ a, HasSum (fun i => ℓ (f ((rep i).val * a))) 0) → f = 0) →
      ∀ (X : Type) (cl : G → X) (σ : Representation ℂ G (G → ℂ)) (B : Submodule ℂ (G → ℂ)),
      let fixed := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      let cyc := fun f : G → ℂ => Submodule.span ℂ (Set.range (fun a => σ a f))
      let op := fun (i : I) (f : G → ℂ) => ∑ l, w i l • σ (g i l) f
      Function.Surjective cl →
      (∀ a b, Iff (cl a = cl b) (∃ γ : ↥Γ, ∃ j : ↥J, b = γ.val*a*j.val)) →
      (∀ a f x, σ a f x = f (x*a)) →
      (∀ f, fixed f → (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧ f ∈ D ∧
        ∀ i, ∀ h ∈ D, op i h ∈ D) → f ∈ B) →
      (∀ f ∈ B, (∀ a, σ a f ∈ B) ∧ IsLocallyConstant (fun a => σ a f)) →
      (∀ f ∈ B, fixed f → (∀ i, op i f = c i • f) →
        ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
          ∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
            ∀ h, Iff (h ∈ D) (h ∈ cyc f ∧ ∀ k ∈ K, σ k h = h)) →
      ∀ [Module (MvPolynomial I ℂ) (X →₀ ℂ)] [IsScalarTower ℂ (MvPolynomial I ℂ) (X →₀ ℂ)]
        [Module.Finite (MvPolynomial I ℂ) (X →₀ ℂ)],
      let δ := fun a => Finsupp.single (cl a) (1 : ℂ)
      (∀ i a, (MvPolynomial.X i : MvPolynomial I ℂ) • δ a =
        ∑ l, w i l • δ (a * g i l)) →
      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (a : ℂ),
        ev x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j) →
      (∀ p : MvPolynomial I ℂ, (∀ z : X →₀ ℂ, p • z = 0) → MvPolynomial.aeval c p = 0) ∧
      ∃ f : G → ℂ, f ≠ 0 ∧ fixed f ∧ f ∈ B ∧ (∀ i, op i f = c i • f) ∧
      let U := cyc f
      U ≤ B ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = σ a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = f ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        (∀ i, ∑ l, w i l • π (g i l) v = c i • v) ∧
        (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x))
) := by
  classical
  intro G V I _ _ _ _ _ _ P J H τ v n g w c R hJ hv hp hi hj hg hw hc a hw1 hrep
    C Γ ℓ N Ω O _ _ _ e ev pt h mon sectionAt hC hJC hclosed hiw htr hrat had D rep hrepD
    hsum hzero X cl σ B fixed cyc op hsur hcl hσ hfin hsmooth hadm _ _ _ δ hδ ho hn hne hev
  obtain ⟨hcomp, _, m, t, d, ι, S, E, Hk, ht, hinj, hfix, hsec, huniq, hval, hinv, _, hact, hpt⟩ :=
    BridgeV1EisensteinSumHeckeModel G V P C J Γ τ ℓ N Ω O e ev pt h hC hJ hJC hclosed
      hiw htr hrat had D rep hrepD hsum σ hσ
  obtain ⟨s, _, hs, hjs, _, heig, _⟩ :=
    DanusInducedSimpleRealization G V I P J H τ v n g w c hJ hv hp hi hj hg hw hc
  obtain ⟨u, hu⟩ := (hfix s).mpr hjs
  let F : Ω → (Fin d → ℂ) →ₗ[ℂ] (G → ℂ) := fun x =>
    { toFun := fun y => ∑ i, y i • E i x
      map_add' := by intro y z; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r y; simp [Finset.smul_sum, mul_smul] }
  refine BridgeV1ChamberAnnihilatorToAutomorphicQuotient G I X Γ J cl σ B n g w c hJ hcomp
    hsur hcl hσ hfin hsmooth hadm hδ N d Ω O e ev pt (fun i => Hk (a i)) F ho hn hne hev ?_ ?_ ?_
  · intro x
    refine ⟨?_, hinv x⟩
    intro y z hyz
    have hdiff : ∀ b, HasSum (fun i => ℓ (S x (y-z) ((rep i).val * b))) 0 := by
      intro b
      have he : F x (y-z) b = 0 := by rw [map_sub, hyz, sub_self]; rfl
      have hh : HasSum (fun i => ℓ (S x (y-z) ((rep i).val * b))) (F x (y-z) b) := hval x (y-z) b
      exact he ▸ hh
    have hz := hzero x _ (hsec x (y-z)).1 hdiff
    have he := (huniq x _ (hsec x (y-z)).1).unique (show S x (y-z) = S x (y-z) from rfl)
      (show S x 0 = S x (y-z) by rw [map_zero, hz])
    exact sub_eq_zero.mp he
  · intro x i y
    dsimp [op]
    simp only [hw1, one_smul]
    exact (changeReps J _ _ _ _ _ (hrep i) (ht (a i)) σ (F x y) (hinv x y).2).trans (hact (a i) x y)
  · refine ⟨u, fun hz => hs (by rw [← hu, hz, map_zero]), ?_⟩
    intro i
    apply hinj
    rw [hpt, map_smul, hu, ← changeReps J _ _ _ _ _ (hrep i) (ht (a i)) R s hjs]
    simpa only [hw1, one_smul] using heig i
#print axioms seriesToQuotient
end V1Assembly
