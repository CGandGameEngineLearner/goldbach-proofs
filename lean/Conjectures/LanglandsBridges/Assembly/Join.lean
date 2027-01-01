import Conjectures.LanglandsBridges.BridgeV1NormalizedSatakeParabolicRestriction
import Conjectures.LanglandsBridges.BridgeV1HyperspecialLevelAndParabolicTransfer
import Conjectures.LanglandsBridges.BridgeV1AdelicFlagHeightAndGrowth
import Conjectures.LanglandsBridges.BridgeV1FunctionFieldChamberConvergence
import Conjectures.LanglandsBridges.BridgeV1EisensteinSumHeckeModel
import Conjectures.LanglandsBridges.BridgeV1TruncatedTestsChamberInjectivity
import Conjectures.LanglandsBridges.BridgeV1ChamberToGlobalQuotient

open Conjectures.LanglandsBridges
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace V1Assembly
example : (by
  classical
  exact
    ∀ (G M V Λ : Type) [Group G] [Group M] [AddCommGroup V] [Module ℂ V]
      [AddCommGroup Λ] (P K : Subgroup G) (D U : Subgroup M)
      (q : ↥P →* M) (s : M →* ↥P) (d : M →* ℂˣ)
      (b : Λ → M) (dG dM : Λ → ℂˣ) (z : Multiplicative Λ →* ℂˣ)
      (π : Representation ℂ M V) (v : V),
      let J := K.comap P.subtype
      let B := U.comap q
      let supportReps := fun {A : Type} [Group A] (H : Subgroup A)
        (h : A → ℂ) (S : Finset A) =>
        (∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ H → x = y) ∧
        (∀ x, h x ≠ 0 → ∃ y ∈ S, y⁻¹*x ∈ H)
      let bi := fun {A : Type} [Group A] (H : Subgroup A) (h : A → ℂ) =>
        ∀ x, ∀ k ∈ H, h (k*x) = h x ∧ h (x*k) = h x
      let avg := fun {A : Type} [Group A] (N H : Subgroup A) (g : A → ℂ) =>
        ∑ᶠ a : ↥N ⧸ (H.comap N.subtype), g (Quotient.out a).val
      let ct := fun (f : G → ℂ) (m : M) =>
        (d m : ℂ) * avg q.ker J (fun n => f (s m * n).val)
      let satG := fun (f : G → ℂ) (l : Λ) =>
        (dG l : ℂ) * avg B J (fun n => f (s (b l) * n).val)
      let satM := fun (h : M → ℂ) (l : Λ) =>
        (dM l : ℂ) * avg U D (fun u => h (b l * u))
      let value := fun a : Λ → ℂ => ∑ᶠ l, a l * (z (Multiplicative.ofAdd l) : ℂ)
      (∀ m, q (s m) = m) →
      (∀ p ∈ J, q p ∈ D) →
      (∀ m ∈ D, s m ∈ J ∧ d m = 1 ∧ π m v = v) →
      (∀ u ∈ U, d u = 1) →
      (∀ l, dG l = dM l * d (b l)) →
      (∀ i j, ∀ a ∈ U, ∀ c ∈ U, (b i * a)⁻¹ * (b j * c) ∈ D → i = j) →
      (∀ (h : M → ℂ) (T : Finset M), bi D h → supportReps D h T →
        (∑ m ∈ T, h m • π m v) = value (satM h) • v) →
      ∀ f : G → ℂ, bi K f → (∃ S, supportReps K f S) →
      bi D (ct f) ∧ (satG f = satM (ct f)) ∧
      (Function.support (satG f)).Finite ∧
      (∀ l : Λ, (Function.support (fun a : ↥B ⧸ (J.comap B.subtype) =>
        f (s (b l) * (Quotient.out a).val).val)).Finite) ∧
      (∀ m : M, (Function.support (fun a : ↥(q.ker) ⧸ (J.comap q.ker.subtype) =>
        f (s m * (Quotient.out a).val).val)).Finite) ∧
      (∀ l : Λ, (Function.support (fun a : ↥U ⧸ (D.comap U.subtype) =>
        ct f (b l * (Quotient.out a).val))).Finite) ∧
      ∃ (T : Finset M) (R : M → Finset (↥P)),
        supportReps D (ct f) T ∧
        (∀ p : ↥P, f p.val ≠ 0 → ∃ m ∈ T, m⁻¹*q p ∈ D) ∧
        (∀ m, (∀ a ∈ R m, q a = 1 ∧ f (s m * a).val ≠ 0) ∧
          (∀ a ∈ R m, ∀ r ∈ R m, a.val⁻¹*r.val ∈ K → a = r) ∧
          (∀ a : ↥P, q a = 1 → f (s m * a).val ≠ 0 →
            ∃ r ∈ R m, r.val⁻¹*a.val ∈ K) ∧
          ct f m = (d m : ℂ) * ∑ a ∈ R m, f (s m * a).val) ∧
        (∑ m ∈ T, ((d m : ℂ) * ∑ a ∈ R m, f (s m * a).val) • π m v) =
          value (satG f) • v) := Conjectures.LanglandsBridges.BridgeV1NormalizedSatakeParabolicRestriction
#print axioms Conjectures.LanglandsBridges.BridgeV1NormalizedSatakeParabolicRestriction
example : (by
  classical
  exact
    ∀ (X : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K P : ∀ i, Subgroup (G i)) (U : Set X),
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      let loc := fun (i : X) (x : G i) => RestrictedProduct.mulSingle K i x
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      (∀ i ∉ U, ∀ O : Set (G i), IsOpen O → 1 ∈ O →
        ∃ D : Subgroup (G i), IsOpen (D : Set (G i)) ∧ (D : Set (G i)) ⊆ O) →
      ∀ (Q : Subgroup A) (V : Type) [AddCommGroup V] [Module ℂ V]
        (τ : Representation ℂ (↥Q) V) (v : V),
      (∀ a, Iff (a ∈ Q) (∀ i, a i ∈ P i)) →
      v ≠ 0 → IsLocallyConstant (fun p => τ p v) →
      ∀ (M : U → Type) [∀ i, Group (M i)] (D : ∀ i, Subgroup (M i))
        (q : ∀ i : U, ↥(P i.val) →* M i) (s : ∀ i : U, M i →* ↥(P i.val))
        (d : ∀ i, M i →* ℂˣ) (π : ∀ i, Representation ℂ (M i) V),
      (∀ i : U, ∀ x : G i.val, ∃ p : ↥(P i.val), p.val⁻¹*x ∈ K i.val) →
      (∀ i m, q i (s i m) = m) →
      (∀ i p, p.val ∈ K i.val → q i p ∈ D i) →
      (∀ i, ∀ m ∈ D i, (s i m).val ∈ K i.val ∧ d i m = 1 ∧ π i m v = v) →
      (∀ (i : U) (p : ↥(P i.val)) (a : ↥Q), a.val = loc i.val p.val →
        τ a v = (d i (q i p) : ℂ) • π i (q i p) v) →
      ∀ (I : Type) (u : I → U) (f : ∀ t : I, G (u t).val → ℂ) (c : I → ℂ)
        (T : ∀ t : I, Finset (M (u t))) (R : ∀ t : I, M (u t) → Finset (↥(P (u t).val))),
      (∀ t, let i := u t
        (∀ x, ∀ k ∈ K i.val, f t (k*x) = f t x ∧ f t (x*k) = f t x) ∧
        (∀ m ∈ T t, ∀ m' ∈ T t, m⁻¹*m' ∈ D i → m = m') ∧
        (∀ p : ↥(P i.val), f t p.val ≠ 0 → ∃ m ∈ T t, m⁻¹*q i p ∈ D i) ∧
        (∀ m ∈ T t,
          (∀ a ∈ R t m, q i a = 1 ∧ f t (s i m * a).val ≠ 0) ∧
          (∀ a ∈ R t m, ∀ b ∈ R t m, a.val⁻¹*b.val ∈ K i.val → a = b) ∧
          (∀ a : ↥(P i.val), q i a = 1 → f t (s i m * a).val ≠ 0 →
            ∃ b ∈ R t m, b.val⁻¹*a.val ∈ K i.val)) ∧
        (∑ m ∈ T t, ((d i m : ℂ) * ∑ a ∈ R t m, f t (s i m * a).val) • π i m v) = c t • v) →
      ∃ (J : Subgroup A) (H : I → Subgroup A) (n : I → ℕ)
        (g : ∀ t, Fin (n t) → A) (w : ∀ t, Fin (n t) → ℂ),
      IsOpen (J : Set A) ∧ IsCompact (J : Set A) ∧
      (∃ L : ∀ i, Subgroup (G i), (∀ i, L i ≤ K i ∧ IsOpen (L i : Set (G i))) ∧
        (∀ i ∈ U, L i = K i) ∧ {i | L i ≠ K i}.Finite ∧
        ∀ a : A, Iff (a ∈ J) (∀ i, a i ∈ L i)) ∧
      (∀ a ∈ J, ∀ i, a i ∈ K i) ∧
      (∀ a : A, (∀ i ∈ U, a i ∈ K i) → (∀ i ∉ U, a i = 1) → a ∈ J) ∧
      (∀ p : ↥Q, p.val ∈ J → τ p v = v) ∧
      (∀ t x, Iff (x ∈ H t) (∃ y, x = loc (u t).val y)) ∧
      (∀ t, ∀ x ∈ H t, ∃ p : ↥Q, ∃ j : ↥J, x = p.val * j.val) ∧
      (∀ t, ∀ j ∈ J, ∀ x ∈ H t, j*x*j⁻¹ ∈ H t) ∧
      (∀ t l, g t l ∈ H t ∧ w t l = f t (g t l (u t).val) ∧ w t l ≠ 0) ∧
      (∀ t x, f t x ≠ 0 → ∃! l, (g t l)⁻¹ * loc (u t).val x ∈ J) ∧
      (∀ t, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n t)), ∀ l,
        w t (σ l) = w t l ∧ (g t (σ l))⁻¹ * j * g t l ∈ J) ∧
      (∀ t, ∀ p : Fin (n t) → ↥Q, (∀ l, (p l).val⁻¹ * g t l ∈ J) →
        ∑ l, w t l • τ (p l) v = c t • v)) := Conjectures.LanglandsBridges.BridgeV1HyperspecialLevelAndParabolicTransfer
#print axioms Conjectures.LanglandsBridges.BridgeV1HyperspecialLevelAndParabolicTransfer
example : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [AddCommGroup V] [Module ℂ V] (P C Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
      (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      IsCompact (C : Set G) → (∀ g : G, ∃ p : ↥P, ∃ c : ↥C, g = p.val*c.val) →
      (∀ p : ↥P, p.val ∈ Γ → h p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v) →
      (∀ j, IsLocallyConstant (fun p : ↥P => Multiplicative.toAdd (h p) j)) →
      (∀ v, IsLocallyConstant (fun p : ↥P => τ p v)) →
      ∀ (Z₀ : Subgroup (↥P)) (χ : ↥Z₀ →* ℂˣ) (u : Fin N → ℝ),
      (∀ z : ↥Z₀, (∀ v, τ z.val v = (χ z : ℂ) • v) ∧
        ‖(χ z : ℂ)‖ = Real.exp (∑ j, u j * (Multiplicative.toAdd (h z.val) j : ℝ))) →
      (∀ v : V, ∃ A : Set (↥P), IsCompact A ∧ ∀ p : ↥P, ℓ (τ p v) ≠ 0 →
        ∃ (q : ↥P) (z : ↥Z₀) (a : ↥P), q.val ∈ Γ ∧ a ∈ A ∧ p = q*z.val*a) →
      ∀ (K S : Type) [Field K] (F : S → Type) [∀ s, Field (F s)]
        (ι : ∀ s, K →+* F s) (ν : ∀ s, F s → ℤ) (div : K → S →₀ ℤ),
      (∀ s, ν s 0 = 0 ∧ (∀ x y, x ≠ 0 → y ≠ 0 → ν s (x*y) = ν s x + ν s y) ∧
        ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν s x) (ν s y) ≤ ν s (x+y)) →
      (∀ x s, div x s = ν s (ι s x)) → (∀ x, (div x).sum (fun _ z => z) = 0) →
      ∀ (r d : ℕ) (o : Fin d)
        (ρ : Fin r → ↥Γ →* Matrix (Fin d) (Fin d) K)
        (R : ∀ s, Fin r → G →* Matrix (Fin d) (Fin d) (F s)),
      (∀ s j γ a b, R s j γ.val a b = ι s (ρ j γ a b)) →
      (∀ γ : ↥Γ, Iff (γ.val ∈ P) (∀ j i, i ≠ o → ρ j γ o i = 0)) →
      (∀ g : G, ∃ A : S →₀ ℕ, ∀ s j a b, -(A s : ℤ) ≤ ν s (R s j g a b)) →
      (∃ J : Subgroup G, IsOpen (J : Set G) ∧
        ∀ g ∈ J, ∀ s j a b, 0 ≤ ν s (R s j g a b)) →
      ∀ (W : Matrix (Fin r) (Fin N) ℝ) (D₀ : Matrix (Fin N) (Fin r) ℝ),
      D₀ * W = 1 →
      (∀ (p : ↥P) (j : Fin r), (∀ s i, i ≠ o → R s j p.val o i = 0) ∧
        (∀ s, R s j p.val o o ≠ 0) ∧
        ∃ l : S →₀ ℤ, (∀ s, l s = ν s (R s j p.val o o)) ∧
          (l.sum (fun _ z => z) : ℝ) = ∑ i, W j i * (Multiplicative.toAdd (h p) i : ℝ)) →
      ∀ (D : Type) (δ : D → ↥Γ), (∀ γ : ↥Γ, ∃! i, γ.val * (δ i).val⁻¹ ∈ P) →
      let pole := fun x : K => (div x).sum (fun _ z => (-z).toNat)
      ∃ (m : ℕ) (coord : D → Fin m → K), Function.Injective coord ∧
      let H := fun i => Finset.univ.sup (fun j => pole (coord i j))
      let Z := fun p : ↥P => Multiplicative.toAdd (h p)
      let size := fun p : ↥P => ∑ j, |(Z p j : ℝ)|
      ∃ (w : Fin N → ℝ) (B b : ℝ), 0 ≤ B ∧ 0 ≤ b ∧
      (∀ v : V, ∃ A : ℝ, 0 < A ∧ ∀ p : ↥P, ‖ℓ (τ p v)‖ ≤ A * Real.exp (b * size p)) ∧
      (∀ a : G, ∃ A : ℝ, 0 ≤ A ∧ ∀ i : D, ∃ (p : ↥P) (c : ↥C),
        (δ i).val * a = p.val * c.val ∧
        (H i : ℝ) ≤ A + ∑ j, w j * (Z p j : ℝ) ∧ size p ≤ A + B * H i)) := Conjectures.LanglandsBridges.BridgeV1AdelicFlagHeightAndGrowth
#print axioms Conjectures.LanglandsBridges.BridgeV1AdelicFlagHeightAndGrowth
example : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [AddCommGroup V] [Module ℂ V] (P C L Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
      (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O)
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      ∀ (K k : Type) [Field K] [Field k] [Fintype k] (S : Type)
        (div : K → S →₀ ℤ) (v₀ : S) (deg : ℕ) (ι : K →+* HahnSeries ℤ k),
      let pole := fun x : K => (div x).sum (fun _ z => (-z).toNat)
      0 < deg → div 0 = 0 →
      (∀ x, (div x).sum (fun _ z => z) = 0) →
      (∀ x, div x v₀ = (deg : ℤ) * (ι x).order) →
      (∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat) →
      IsCompact (C : Set G) → IsOpen (L : Set G) → L ≤ C →
      (∀ p : ↥P, p.val ∈ C → h p = 1) →
      ∀ (D : Type) (δ : D → ↥Γ) (m : ℕ) (coord : D → Fin m → K),
      (∀ γ : ↥Γ, ∃! i, γ.val * (δ i).val⁻¹ ∈ P) → Function.Injective coord →
      let H := fun i => Finset.univ.sup (fun j => pole (coord i j))
      let Z := fun p : ↥P => Multiplicative.toAdd (h p)
      let size := fun p : ↥P => ∑ j, |(Z p j : ℝ)|
      ∀ (w : Fin N → ℝ) (B b : ℝ), 0 ≤ B → 0 ≤ b →
      (∀ v : V, ∃ A : ℝ, 0 < A ∧ ∀ p : ↥P, ‖ℓ (τ p v)‖ ≤ A * Real.exp (b * size p)) →
      (∀ a : G, ∃ A : ℝ, 0 ≤ A ∧ ∀ i : D, ∃ (p : ↥P) (c : ↥C),
        (δ i).val * a = p.val * c.val ∧
        (H i : ℝ) ≤ A + ∑ j, w j * (Z p j : ℝ) ∧ size p ≤ A + B * H i) →
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Z p) 1)
      let y := fun j : Fin N => pt (e (AddMonoidAlgebra.single (Pi.single j 1) 1))
      (∀ n : ℕ, Set.Finite {i | H i ≤ n} ∧
        Set.ncard {i | H i ≤ n} ≤ Fintype.card k ^ (m * (3*n + 1))) ∧
      ∃ T : ℝ, ∀ t : ℝ, T < t →
        let Ω := {x : Fin N → ℂ | ∀ j, x j ≠ 0 ∧ |Real.log ‖x j / y j‖ + t * w j| < 1}
        IsOpen Ω ∧ Ω.Nonempty ∧
        ∃ ev : Ω → O →ₐ[ℂ] ℂ,
        (∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
          ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) ∧
        ∀ (x : Ω) (f : G → V),
          (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) →
          (∀ a, ∀ l ∈ L, f (a*l) = f a) →
          ∀ a : G, Summable (fun i => ‖ℓ (f ((δ i).val * a))‖) ∧
            Summable (fun i => ℓ (f ((δ i).val * a)))) := Conjectures.LanglandsBridges.BridgeV1FunctionFieldChamberConvergence
#print axioms Conjectures.LanglandsBridges.BridgeV1FunctionFieldChamberConvergence
example : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [AddCommGroup V] [Module ℂ V] (P C L Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
      (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      let R := Representation.coind P.subtype τ
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : G → V) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ L, f (a*k) = f a
      IsCompact (C : Set G) → IsOpen (L : Set G) → L ≤ C → IsClosed (P : Set G) →
      (∀ a : G, ∃ p : ↥P, ∃ c : ↥C, a = p.val * c.val) →
      (∀ p : ↥P, p.val ∈ C → h p = 1) →
      (∀ p : ↥P, p.val ∈ Γ → h p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v) →
      (∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x)) →
      ∀ (D : Type) (δ : D → ↥Γ),
      (∀ γ : ↥Γ, ∃! i, γ.val * (δ i).val⁻¹ ∈ P) →
      (∀ x f, sectionAt x f → ∀ a : G, Summable (fun i => ℓ (f ((δ i).val * a)))) →
      ∀ σ : Representation ℂ G (G → ℂ), (∀ a f x, σ a f x = f (x * a)) →
      IsCompact (L : Set G) ∧
      (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
        ∃ (d : ℕ) (a : Fin d → G), ∀ x : G, ∃ i, ∃ p : ↥P, ∃ k : ↥K, x = p.val * a i * k.val) ∧
      ∃ (m : G → ℕ) (t : ∀ a, Fin (m a) → G)
        (d : ℕ) (ι : (Fin d → ℂ) →ₗ[ℂ] Representation.coindV P.subtype τ)
        (S : Ω → (Fin d → ℂ) →ₗ[ℂ] (G → V))
        (E : Fin d → Ω → G → ℂ) (Hk : G → Matrix (Fin d) (Fin d) O),
      let F := fun (x : Ω) (u : Fin d → ℂ) => ∑ i, u i • E i x
      (∀ a, (∀ z, Iff (z ∈ DoubleCoset.doubleCoset a L L) (∃ i, (t a i)⁻¹ * z ∈ L)) ∧
        (∀ i j, (t a i)⁻¹ * t a j ∈ L → i = j)) ∧
      Function.Injective ι ∧
      (∀ y, Iff (y ∈ LinearMap.range ι) (∀ k ∈ L, R k y = y)) ∧
      (∀ x u, sectionAt x (S x u) ∧ ∀ c ∈ C, S x u c = (ι u).val c) ∧
      (∀ x f, sectionAt x f → ∃! u, S x u = f) ∧
      (∀ x u a, HasSum (fun i => ℓ (S x u ((δ i).val * a))) (F x u a)) ∧
      (∀ x u, (∀ γ ∈ Γ, ∀ a, F x u (γ*a) = F x u a) ∧ ∀ l ∈ L, σ l (F x u) = F x u) ∧
      (∀ a x u y, (∑ j, S x u (y * t a j)) = S x (((Hk a).map (ev x)).mulVec u) y) ∧
      (∀ a x u, (∑ j, σ (t a j) (F x u)) = F x (((Hk a).map (ev x)).mulVec u)) ∧
      (∀ a u, ι (((Hk a).map pt).mulVec u) = ∑ j, R (t a j) (ι u))) := Conjectures.LanglandsBridges.BridgeV1EisensteinSumHeckeModel
#print axioms Conjectures.LanglandsBridges.BridgeV1EisensteinSumHeckeModel
example : (by
  classical
  exact
    ∀ (G : Type) [Group G] (L Γ : Subgroup G) (B : Submodule ℂ (G → ℂ))
      (σ : Representation ℂ G (G → ℂ)) (N d : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
      (E : Fin d → Ω → G → ℂ) (Q : Type) (P : Q) (r : Q → ℕ) (β Y : Q → Type)
      [∀ q, AddCommGroup (Y q)] [∀ q, Module ℂ (Y q)],
      let Z := fun q : Q => Fin (r q) → ℤ
      let fixed := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) ∧ ∀ k ∈ L, σ k f = f
      let F := fun (x : Ω) (u : Fin d → ℂ) => ∑ i, u i • E i x
      ∀ (C : ∀ q, (G → ℂ) →ₗ[ℂ] Y q)
        (T : ∀ q, Representation ℂ (Multiplicative (Z q)) (Y q))
        (pair : ∀ q, β q → Y q →ₗ[ℂ] ℂ),
      let diff := fun (q : Q) (s : ℕ) (h : Fin s → Z q → ℂ) (v : Y q) =>
        ∀ a : Fin s → Z q,
          (List.ofFn (fun l : Fin s => (a l, h l (a l)))).foldl
            (fun y p => T q (Multiplicative.ofAdd p.1) y - p.2 • y) v = 0
      (∀ a f x, σ a f x = f (x*a)) →
      (∀ q y, (∀ j, pair q j y = 0) → y = 0) →
      (∀ q j z, ∃ (D : Type) (_ : TopologicalSpace D) (_ : CompactSpace D)
        (_ : MeasurableSpace D) (_ : BorelSpace D) (μ : MeasureTheory.Measure D)
        (w : D → ℂ) (g : D → G),
        MeasureTheory.Integrable w μ ∧ IsLocallyConstant (fun t => (g t : G ⧸ L)) ∧
        ∀ f, fixed f → pair q j (T q (Multiplicative.ofAdd z) (C q f)) =
          ∫ t, w t * f (g t) ∂μ) →
      (∀ f, fixed f → (∀ q, ∃ (s : ℕ) (η : Fin s → (Multiplicative (Z q) →* ℂˣ)),
        diff q s (fun l a => (η l (Multiplicative.ofAdd a) : ℂ)) (C q f)) → f ∈ B) →
      (∀ i x, fixed (E i x)) →
      (∀ (i : Fin d) (q : Q), ∃ (s : ℕ) (χ : Fin s → (Multiplicative (Z q) →* Oˣ)),
        ∀ x : Ω, diff q s
          (fun l a => ev x (χ l (Multiplicative.ofAdd a) : O)) (C q (E i x))) →
      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
        ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) →
      ∀ (b : ℕ) (φ : Ω → (Fin d → ℂ) →ₗ[ℂ] Y P)
        (mu : Ω → Z P → ℂ) (nu : Ω → Fin b → Z P → ℂ),
      (∀ x u, u ≠ 0 → ∃ j, pair P j (φ x u) ≠ 0) →
      (∀ x u a, T P (Multiplicative.ofAdd a) (φ x u) = mu x a • φ x u) →
      (∀ x u, diff P b (nu x) (C P (F x u) - φ x u)) →
      (∀ i, ∃ (a : Z P) (m n : Fin N → ℤ) (c k : ℂˣ), m ≠ n ∧
        ∀ x, mu x a = ev x (e (AddMonoidAlgebra.single m (c : ℂ))) ∧
          nu x i a = ev x (e (AddMonoidAlgebra.single n (k : ℂ)))) →
      ∃ θ : (q : Q) → β q → Z q → (G →₀ ℂ),
        let kills := fun (q : Q) (s : ℕ) (h : Fin s → Z q → ℂ) (v : G → ℂ) =>
          ∀ (j : β q) (a : Fin s → Z q) (z : Z q),
            (List.ofFn (fun l : Fin s => (a l, h l (a l)))).foldl
              (fun (g : Z q → ℂ) (p : Z q × ℂ) (u : Z q) => g (u + p.1) - p.2 * g u)
              (fun u => Finsupp.linearCombination ℂ v (θ q j u)) z = 0
        (∀ q j z f, fixed f → Finsupp.linearCombination ℂ f (θ q j z) =
          pair q j (T q (Multiplicative.ofAdd z) (C q f))) ∧
        (∀ (i : Fin d) (q : Q), ∃ (s : ℕ) (χ : Fin s → (Multiplicative (Z q) →* Oˣ)),
          ∀ x : Ω, kills q s
            (fun l a => ev x (χ l (Multiplicative.ofAdd a) : O)) (E i x)) ∧
        (∀ f, fixed f → (∀ q, ∃ (s : ℕ) (η : Fin s → (Multiplicative (Z q) →* ℂˣ)),
          kills q s (fun l a => (η l (Multiplicative.ofAdd a) : ℂ)) f) → f ∈ B) ∧
        ∃ U : Set (Fin N → ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧
          ∀ x : Ω, x.val ∈ U → Function.Injective (F x)) := Conjectures.LanglandsBridges.BridgeV1TruncatedTestsChamberInjectivity
#print axioms Conjectures.LanglandsBridges.BridgeV1TruncatedTestsChamberInjectivity
example : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module ℂ V]
      (P J : Subgroup G) (H : I → Subgroup G) (τ : Representation ℂ (↥P) V)
      (v : V) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let R := Representation.coind P.subtype τ
      IsOpen (J : Set G) → v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →
      (∀ i, ∀ x ∈ H i, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) →
      (∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i) →
      (∀ i l, g i l ∈ H i) →
      (∀ i, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n i)), ∀ l,
        w i (σ l) = w i l ∧ (g i (σ l))⁻¹ * j * g i l ∈ J) →
      (∀ i, ∀ p : Fin (n i) → ↥P, (∀ l, (p l).val⁻¹ * g i l ∈ J) →
        ∑ l, w i l • τ (p l) v = c i • v) →

      (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
        ∃ (d : ℕ) (a : Fin d → G), ∀ x : G, ∃ i, ∃ p : ↥P, ∃ k : ↥K, x = p.val * a i * k.val) →
      (∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x)) →
      IsClosed (P : Set G) →
      ∀ (L Γ : Subgroup G), L ≤ J → IsCompact (L : Set G) → IsOpen (L : Set G) →
      ∀ (B : Submodule ℂ (G → ℂ)) (σ : Representation ℂ G (G → ℂ)),
      (∀ a f x, σ a f x = f (x * a)) →
      (∀ f ∈ B, (∀ a, σ a f ∈ B) ∧ (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) ∧
        IsLocallyConstant (fun a => σ a f)) →
      ∀ (m : G → ℕ) (t : ∀ a, Fin (m a) → G),
      (∀ a, (∀ z, Iff (z ∈ DoubleCoset.doubleCoset a L L) (∃ i, (t a i)⁻¹ * z ∈ L)) ∧
        (∀ i j, (t a i)⁻¹ * t a j ∈ L → i = j)) →
      ∀ (d : ℕ) (ι : (Fin d → ℂ) →ₗ[ℂ] Representation.coindV P.subtype τ),
      Function.Injective ι →
      (∀ y, Iff (y ∈ LinearMap.range ι) (∀ k ∈ L, R k y = y)) →
      ∀ (N : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
        [CommRing O] [IsDomain O] [Algebra ℂ O]
        (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
        (pt : O →ₐ[ℂ] ℂ) (A M : Type) [AddCommGroup M] [Module O M] [Module.Finite O M]
        (row : A → M) (rhs : A → O) (test : Fin d → G → M) (E : Fin d → Ω → G → ℂ)
        (Q : Type) (r : Q → ℕ) (β : Q → Type),
      let Z := fun q : Q => Fin (r q) → ℤ
      ∀ θ : (q : Q) → β q → Z q → (G →₀ ℂ),
        IsOpen Ω → Ω.Nonempty →
        (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
        (∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
          ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) →
        let solves : {F : Type} → [Field F] → (O →+* F) → (M → F) → Prop :=
          fun {_} [_] φ u =>
            (∀ a d : M, u (a + d) = u a + u d) ∧
            (∀ (a : O) (d : M), u (a • d) = φ a * u d) ∧
            (∀ w : A, u (row w) = φ (rhs w))
        let kills := fun (q : Q) (s : ℕ) (h : Fin s → Z q → ℂ) (v : G → ℂ) =>
          ∀ (j : β q) (a : Fin s → Z q) (z : Z q),
            (List.ofFn (fun l : Fin s => (a l, h l (a l)))).foldl
              (fun (g : Z q → ℂ) (p : Z q × ℂ) (u : Z q) => g (u + p.1) - p.2 * g u)
              (fun u => Finsupp.linearCombination ℂ v (θ q j u)) z = 0
        (∀ x : Ω, ∃ u : M → ℂ,
          solves (ev x).toRingHom u ∧
          (∀ v : M → ℂ, solves (ev x).toRingHom v → v = u) ∧
          (∀ (i : Fin d) (a : G), u (test i a) = E i x a)) →
        (∀ (i : Fin d) (q : Q), ∃ (s : ℕ) (χ : Fin s → (Multiplicative (Z q) →* Oˣ)),
          ∀ x : Ω, kills q s
            (fun l a => ev x (χ l (Multiplicative.ofAdd a) : O)) (E i x)) →
        (∀ f : G → ℂ, (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) → (∀ k ∈ L, σ k f = f) →
          (∀ q, ∃ (b : ℕ) (η : Fin b → (Multiplicative (Z q) →* ℂˣ)),
            kills q b (fun l a => (η l (Multiplicative.ofAdd a) : ℂ)) f) → f ∈ B) →
        let F := fun (x : Ω) (u : Fin d → ℂ) => ∑ i, u i • E i x
        ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (ct : (G → ℂ) →ₗ[ℂ] Y)
          (b : ℕ) (main : Ω → (Fin d → ℂ) →ₗ[ℂ] Y)
          (aux : Ω → Fin b → (Fin d → ℂ) →ₗ[ℂ] Y)
          (T : Fin b → Module.End ℂ Y) (h k : Fin b → O),
        (∀ i j, Commute (T i) (T j)) → (∀ i, h i ≠ k i) →
        (∀ x, Function.Injective (main x)) →
        (∀ x u, ct (F x u) = main x u + ∑ i, aux x i u) →
        (∀ x i u, T i (main x u) = ev x (h i) • main x u ∧
          T i (aux x i u) = ev x (k i) • aux x i u) →
        (∀ x u, (∀ γ ∈ Γ, ∀ a, F x u (γ*a) = F x u a) ∧ ∀ l ∈ L, σ l (F x u) = F x u) →
        ∀ Hk : G → Matrix (Fin d) (Fin d) O,
        (∀ a x u, (∑ j, σ (t a j) (F x u)) = F x (((Hk a).map (ev x)).mulVec u)) →
        (∀ a u, ι (((Hk a).map pt).mulVec u) = ∑ j, R (t a j) (ι u)) →
      ∃ s : Representation.coindV P.subtype τ,
        s.val 1 = v ∧ s ≠ 0 ∧ (∀ j ∈ J, R j s = s) ∧
        (∀ x, s.val x ≠ 0 → ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) ∧
        (∀ i, ∑ l, w i l • R (g i l) s = c i • s) ∧
      let U := Submodule.span ℂ (Set.range (fun a => R a s))
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = R a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = s ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        (∀ i, ∑ l, w i l • π (g i l) v = c i • v) ∧
        (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x)) ∧
        ∃ (Z₁ : Submodule ℂ (G → ℂ)) (e : Z₁ →ₗ[ℂ] W), Z₁ ≤ B ∧
          (∀ a, ∀ f ∈ Z₁, σ a f ∈ Z₁) ∧ Function.Surjective e ∧
          ∀ a (f h : Z₁), h.val = σ a f.val → e h = π a (e f)) := Conjectures.LanglandsBridges.BridgeV1ChamberToGlobalQuotient
#print axioms Conjectures.LanglandsBridges.BridgeV1ChamberToGlobalQuotient
theorem flagToSeries : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [AddCommGroup V] [Module ℂ V] (P C L Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
      (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O)
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      IsCompact (C : Set G) → (∀ g : G, ∃ p : ↥P, ∃ c : ↥C, g = p.val*c.val) →
      (∀ p : ↥P, p.val ∈ Γ → h p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v) →
      (∀ j, IsLocallyConstant (fun p : ↥P => Multiplicative.toAdd (h p) j)) →
      (∀ v, IsLocallyConstant (fun p : ↥P => τ p v)) →
      ∀ (Z₀ : Subgroup (↥P)) (χ : ↥Z₀ →* ℂˣ) (u : Fin N → ℝ),
      (∀ z : ↥Z₀, (∀ v, τ z.val v = (χ z : ℂ) • v) ∧
        ‖(χ z : ℂ)‖ = Real.exp (∑ j, u j * (Multiplicative.toAdd (h z.val) j : ℝ))) →
      (∀ v : V, ∃ A : Set (↥P), IsCompact A ∧ ∀ p : ↥P, ℓ (τ p v) ≠ 0 →
        ∃ (q : ↥P) (z : ↥Z₀) (a : ↥P), q.val ∈ Γ ∧ a ∈ A ∧ p = q*z.val*a) →
      ∀ (K S : Type) [Field K] (F : S → Type) [∀ s, Field (F s)]
        (ι : ∀ s, K →+* F s) (ν : ∀ s, F s → ℤ) (div : K → S →₀ ℤ),
      (∀ s, ν s 0 = 0 ∧ (∀ x y, x ≠ 0 → y ≠ 0 → ν s (x*y) = ν s x + ν s y) ∧
        ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν s x) (ν s y) ≤ ν s (x+y)) →
      (∀ x s, div x s = ν s (ι s x)) → (∀ x, (div x).sum (fun _ z => z) = 0) →
      ∀ (r d : ℕ) (o : Fin d)
        (ρ : Fin r → ↥Γ →* Matrix (Fin d) (Fin d) K)
        (R : ∀ s, Fin r → G →* Matrix (Fin d) (Fin d) (F s)),
      (∀ s j γ a b, R s j γ.val a b = ι s (ρ j γ a b)) →
      (∀ γ : ↥Γ, Iff (γ.val ∈ P) (∀ j i, i ≠ o → ρ j γ o i = 0)) →
      (∀ g : G, ∃ A : S →₀ ℕ, ∀ s j a b, -(A s : ℤ) ≤ ν s (R s j g a b)) →
      (∃ J : Subgroup G, IsOpen (J : Set G) ∧
        ∀ g ∈ J, ∀ s j a b, 0 ≤ ν s (R s j g a b)) →
      ∀ (W : Matrix (Fin r) (Fin N) ℝ) (D₀ : Matrix (Fin N) (Fin r) ℝ),
      D₀ * W = 1 →
      (∀ (p : ↥P) (j : Fin r), (∀ s i, i ≠ o → R s j p.val o i = 0) ∧
        (∀ s, R s j p.val o o ≠ 0) ∧
        ∃ l : S →₀ ℤ, (∀ s, l s = ν s (R s j p.val o o)) ∧
          (l.sum (fun _ z => z) : ℝ) = ∑ i, W j i * (Multiplicative.toAdd (h p) i : ℝ)) →
      ∀ (D : Type) (δ : D → ↥Γ), (∀ γ : ↥Γ, ∃! i, γ.val * (δ i).val⁻¹ ∈ P) →

      ∀ (k : Type) [Field k] [Fintype k] (v₀ : S) (deg : ℕ) (ι₀ : K →+* HahnSeries ℤ k),
      0 < deg → div 0 = 0 →
      (∀ x, div x v₀ = (deg : ℤ) * (ι₀ x).order) →
      (∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat) →
      IsOpen (L : Set G) → L ≤ C → IsClosed (P : Set G) →
      (∀ p : ↥P, p.val ∈ C → h p = 1) →
      (∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x)) →
      ∀ σ : Representation ℂ G (G → ℂ), (∀ a f x, σ a f x = f (x * a)) →

      ∃ Ω : Set (Fin N → ℂ), IsOpen Ω ∧ Ω.Nonempty ∧ (∀ x : Ω, ∀ j, x.val j ≠ 0) ∧
        ∃ ev : Ω → O →ₐ[ℂ] ℂ,
        (∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
          ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) ∧
      let R := Representation.coind P.subtype τ
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : G → V) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ L, f (a*k) = f a
      IsCompact (L : Set G) ∧
      (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
        ∃ (d : ℕ) (a : Fin d → G), ∀ x : G, ∃ i, ∃ p : ↥P, ∃ k : ↥K, x = p.val * a i * k.val) ∧
      ∃ (m : G → ℕ) (t : ∀ a, Fin (m a) → G)
        (d : ℕ) (ι : (Fin d → ℂ) →ₗ[ℂ] Representation.coindV P.subtype τ)
        (S : Ω → (Fin d → ℂ) →ₗ[ℂ] (G → V))
        (E : Fin d → Ω → G → ℂ) (Hk : G → Matrix (Fin d) (Fin d) O),
      let F := fun (x : Ω) (u : Fin d → ℂ) => ∑ i, u i • E i x
      (∀ a, (∀ z, Iff (z ∈ DoubleCoset.doubleCoset a L L) (∃ i, (t a i)⁻¹ * z ∈ L)) ∧
        (∀ i j, (t a i)⁻¹ * t a j ∈ L → i = j)) ∧
      Function.Injective ι ∧
      (∀ y, Iff (y ∈ LinearMap.range ι) (∀ k ∈ L, R k y = y)) ∧
      (∀ x u, sectionAt x (S x u) ∧ ∀ c ∈ C, S x u c = (ι u).val c) ∧
      (∀ x f, sectionAt x f → ∃! u, S x u = f) ∧
      (∀ x u a, HasSum (fun i => ℓ (S x u ((δ i).val * a))) (F x u a)) ∧
      (∀ x u, (∀ γ ∈ Γ, ∀ a, F x u (γ*a) = F x u a) ∧ ∀ l ∈ L, σ l (F x u) = F x u) ∧
      (∀ a x u y, (∑ j, S x u (y * t a j)) = S x (((Hk a).map (ev x)).mulVec u) y) ∧
      (∀ a x u, (∑ j, σ (t a j) (F x u)) = F x (((Hk a).map (ev x)).mulVec u)) ∧
      (∀ a u, ι (((Hk a).map pt).mulVec u) = ∑ j, R (t a j) (ι u))
) := by
  classical
  intro G V _ _ _ _ _ _ P C L Γ τ ℓ N O _ _ _ e pt h hc hi hr hh ht Z₀ χ u hz hs
    K S _ F _ ι ν div hn hd hp r d o ρ R hρ hP hg hJ W D₀ hw hl D δ hδ
    k _ _ v₀ deg ι₀ hdeg h0 hι hsub hL hLC hclosed hC had σ hσ
  obtain ⟨m, coord, inj, w, B, b, hB, hb, growth, cmp⟩ :=
    BridgeV1AdelicFlagHeightAndGrowth G V P C Γ τ ℓ N h hc hi hr hh ht Z₀ χ u hz hs
      K S F ι ν div hn hd hp r d o ρ R hρ hP hg hJ W D₀ hw hl D δ hδ
  obtain ⟨_, T, hT⟩ :=
    BridgeV1FunctionFieldChamberConvergence G V P C L Γ τ ℓ N O e pt h K k S div v₀ deg ι₀
      hdeg h0 hp hι hsub hc hL hLC hC D δ m coord hδ inj w B b hB hb growth cmp
  obtain ⟨ho, he, ev, hev, hsum⟩ := hT (T+1) (lt_add_one T)
  refine ⟨_, ho, he, fun x j => (x.property j).1, ev, hev, ?_⟩
  exact BridgeV1EisensteinSumHeckeModel G V P C L Γ τ ℓ N _ O e ev pt h hc hL hLC
    hclosed hi hC hr had D δ hδ (fun x f hf a => (hsum x f hf.1 hf.2 a).2) σ hσ
#print axioms flagToSeries
theorem testsToQuotient : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module ℂ V]
      (P J : Subgroup G) (H : I → Subgroup G) (τ : Representation ℂ (↥P) V)
      (v : V) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let R := Representation.coind P.subtype τ
      IsOpen (J : Set G) → v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →
      (∀ i, ∀ x ∈ H i, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) →
      (∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i) →
      (∀ i l, g i l ∈ H i) →
      (∀ i, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n i)), ∀ l,
        w i (σ l) = w i l ∧ (g i (σ l))⁻¹ * j * g i l ∈ J) →
      (∀ i, ∀ p : Fin (n i) → ↥P, (∀ l, (p l).val⁻¹ * g i l ∈ J) →
        ∑ l, w i l • τ (p l) v = c i • v) →

      (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
        ∃ (d : ℕ) (a : Fin d → G), ∀ x : G, ∃ i, ∃ p : ↥P, ∃ k : ↥K, x = p.val * a i * k.val) →
      (∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x)) →
      IsClosed (P : Set G) →
      ∀ (L Γ : Subgroup G), L ≤ J → IsCompact (L : Set G) → IsOpen (L : Set G) →
      ∀ (B : Submodule ℂ (G → ℂ)) (σ : Representation ℂ G (G → ℂ)),
      (∀ a f x, σ a f x = f (x * a)) →
      (∀ f ∈ B, (∀ a, σ a f ∈ B) ∧ (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) ∧
        IsLocallyConstant (fun a => σ a f)) →
      ∀ (m : G → ℕ) (t : ∀ a, Fin (m a) → G),
      (∀ a, (∀ z, Iff (z ∈ DoubleCoset.doubleCoset a L L) (∃ i, (t a i)⁻¹ * z ∈ L)) ∧
        (∀ i j, (t a i)⁻¹ * t a j ∈ L → i = j)) →
      ∀ (d : ℕ) (ι : (Fin d → ℂ) →ₗ[ℂ] Representation.coindV P.subtype τ),
      Function.Injective ι →
      (∀ y, Iff (y ∈ LinearMap.range ι) (∀ k ∈ L, R k y = y)) →
      ∀ (N : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
        [CommRing O] [IsDomain O] [Algebra ℂ O]
        (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
        (pt : O →ₐ[ℂ] ℂ) (A M : Type) [AddCommGroup M] [Module O M] [Module.Finite O M]
        (row : A → M) (rhs : A → O) (test : Fin d → G → M) (E : Fin d → Ω → G → ℂ)
      (Q : Type) (P₀ : Q) (r : Q → ℕ) (β Y : Q → Type)
      [∀ q, AddCommGroup (Y q)] [∀ q, Module ℂ (Y q)],
      let Z := fun q : Q => Fin (r q) → ℤ
      let fixed := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) ∧ ∀ k ∈ L, σ k f = f
      let F := fun (x : Ω) (u : Fin d → ℂ) => ∑ i, u i • E i x
      ∀ (C : ∀ q, (G → ℂ) →ₗ[ℂ] Y q)
        (T : ∀ q, Representation ℂ (Multiplicative (Z q)) (Y q))
        (pair : ∀ q, β q → Y q →ₗ[ℂ] ℂ),
      let diff := fun (q : Q) (s : ℕ) (h : Fin s → Z q → ℂ) (v : Y q) =>
        ∀ a : Fin s → Z q,
          (List.ofFn (fun l : Fin s => (a l, h l (a l)))).foldl
            (fun y p => T q (Multiplicative.ofAdd p.1) y - p.2 • y) v = 0
      (∀ q y, (∀ j, pair q j y = 0) → y = 0) →
      (∀ q j z, ∃ (D : Type) (_ : TopologicalSpace D) (_ : CompactSpace D)
        (_ : MeasurableSpace D) (_ : BorelSpace D) (μ : MeasureTheory.Measure D)
        (w : D → ℂ) (g : D → G),
        MeasureTheory.Integrable w μ ∧ IsLocallyConstant (fun t => (g t : G ⧸ L)) ∧
        ∀ f, fixed f → pair q j (T q (Multiplicative.ofAdd z) (C q f)) =
          ∫ t, w t * f (g t) ∂μ) →
      (∀ f, fixed f → (∀ q, ∃ (s : ℕ) (η : Fin s → (Multiplicative (Z q) →* ℂˣ)),
        diff q s (fun l a => (η l (Multiplicative.ofAdd a) : ℂ)) (C q f)) → f ∈ B) →
      (∀ i x, fixed (E i x)) →
      (∀ (i : Fin d) (q : Q), ∃ (s : ℕ) (χ : Fin s → (Multiplicative (Z q) →* Oˣ)),
        ∀ x : Ω, diff q s
          (fun l a => ev x (χ l (Multiplicative.ofAdd a) : O)) (C q (E i x))) →
      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
        ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) →
      ∀ (b : ℕ) (φ : Ω → (Fin d → ℂ) →ₗ[ℂ] Y P₀)
        (mu : Ω → Z P₀ → ℂ) (nu : Ω → Fin b → Z P₀ → ℂ),
      (∀ x u, u ≠ 0 → ∃ j, pair P₀ j (φ x u) ≠ 0) →
      (∀ x u a, T P₀ (Multiplicative.ofAdd a) (φ x u) = mu x a • φ x u) →
      (∀ x u, diff P₀ b (nu x) (C P₀ (F x u) - φ x u)) →
      (∀ i, ∃ (a : Z P₀) (m n : Fin N → ℤ) (c k : ℂˣ), m ≠ n ∧
        ∀ x, mu x a = ev x (e (AddMonoidAlgebra.single m (c : ℂ))) ∧
          nu x i a = ev x (e (AddMonoidAlgebra.single n (k : ℂ)))) →
        let solves : {F : Type} → [Field F] → (O →+* F) → (M → F) → Prop :=
          fun {_} [_] φ u =>
            (∀ a d : M, u (a + d) = u a + u d) ∧
            (∀ (a : O) (d : M), u (a • d) = φ a * u d) ∧
            (∀ w : A, u (row w) = φ (rhs w))
        (∀ x : Ω, ∃ u : M → ℂ,
          solves (ev x).toRingHom u ∧
          (∀ v : M → ℂ, solves (ev x).toRingHom v → v = u) ∧
          (∀ (i : Fin d) (a : G), u (test i a) = E i x a)) →
        (∀ x u, (∀ γ ∈ Γ, ∀ a, F x u (γ*a) = F x u a) ∧ ∀ l ∈ L, σ l (F x u) = F x u) →
        ∀ Hk : G → Matrix (Fin d) (Fin d) O,
        (∀ a x u, (∑ j, σ (t a j) (F x u)) = F x (((Hk a).map (ev x)).mulVec u)) →
        (∀ a u, ι (((Hk a).map pt).mulVec u) = ∑ j, R (t a j) (ι u)) →
      ∃ s : Representation.coindV P.subtype τ,
        s.val 1 = v ∧ s ≠ 0 ∧ (∀ j ∈ J, R j s = s) ∧
        (∀ x, s.val x ≠ 0 → ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) ∧
        (∀ i, ∑ l, w i l • R (g i l) s = c i • s) ∧
      let U := Submodule.span ℂ (Set.range (fun a => R a s))
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = R a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = s ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        (∀ i, ∑ l, w i l • π (g i l) v = c i • v) ∧
        (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x)) ∧
        ∃ (Z₁ : Submodule ℂ (G → ℂ)) (e : Z₁ →ₗ[ℂ] W), Z₁ ≤ B ∧
          (∀ a, ∀ f ∈ Z₁, σ a f ∈ Z₁) ∧ Function.Surjective e ∧
          ∀ a (f h : Z₁), h.val = σ a f.val → e h = π a (e f)
) := by
  classical
  intro G V I _ _ _ _ _ _ P J H τ v n g w c R hJ hv hp hi hj hg hw hc hcov had hclosed
    L Γ hL hcomp hopen B σ hσ hB m t ht d ι hinj hfix N Ω O _ _ _ e ev pt A M _ _ _ row rhs test E
    Q P₀ r β Y _ _ Z fixed F C T pair diff hsep hpair hcrit hE hd ho hn hne hev
    b φ mu nu hφ hmu hnu hex solves hsol hF Hk hH hpt
  obtain ⟨θ, _, hk, hb, U, hu, hnon, hsub, huinj⟩ :=
    BridgeV1TruncatedTestsChamberInjectivity G L Γ B σ N d Ω O e ev E Q P₀ r β Y C T pair
      hσ hsep hpair hcrit hE hd ho hn hne hev b φ mu nu hφ hmu hnu hex
  let j : U → Ω := fun x => ⟨x.val, hsub x.property⟩
  let main : U → (Fin d → ℂ) →ₗ[ℂ] (G → ℂ) := fun x =>
    { toFun := F (j x)
      map_add' := by intro a b; simp [F, add_smul, Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [F, Finset.smul_sum, mul_smul] }
  refine BridgeV1ChamberToGlobalQuotient G V I P J H τ v n g w c hJ hv hp hi hj hg hw hc
    hcov had hclosed L Γ hL hcomp hopen B σ hσ hB m t ht d ι hinj hfix N U O e
    (fun x => ev (j x)) pt A M row rhs test (fun i x => E i (j x)) Q r β θ hu hnon
    (fun x => hne (j x)) (fun x => hev (j x)) (fun x => hsol (j x)) ?_
    (fun f h₁ h₂ => hb f ⟨h₁,h₂⟩) (G → ℂ) LinearMap.id 0 main (fun _ _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun x => huinj (j x) x.property) ?_
    (fun _ i => Fin.elim0 i) (fun x => hF (j x)) Hk (fun a x => hH a (j x)) hpt
  · intro i q
    obtain ⟨s, χ, hχ⟩ := hk i q
    exact ⟨s, χ, fun x => hχ (j x)⟩
  · intro x u
    simp [main, F]
#print axioms testsToQuotient
theorem satakeToLevel : (by
  classical
  exact
    ∀ (X : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K P : ∀ i, Subgroup (G i)) (U : Set X),
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      let loc := fun (i : X) (x : G i) => RestrictedProduct.mulSingle K i x
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      (∀ i ∉ U, ∀ O : Set (G i), IsOpen O → 1 ∈ O →
        ∃ D : Subgroup (G i), IsOpen (D : Set (G i)) ∧ (D : Set (G i)) ⊆ O) →
      ∀ (Q : Subgroup A) (V : Type) [AddCommGroup V] [Module ℂ V]
        (τ : Representation ℂ (↥Q) V) (v : V),
      (∀ a, Iff (a ∈ Q) (∀ i, a i ∈ P i)) →
      v ≠ 0 → IsLocallyConstant (fun p => τ p v) →
      ∀ (M : U → Type) [∀ i, Group (M i)] (D : ∀ i, Subgroup (M i))
        (q : ∀ i : U, ↥(P i.val) →* M i) (s : ∀ i : U, M i →* ↥(P i.val))
        (d : ∀ i, M i →* ℂˣ) (π : ∀ i, Representation ℂ (M i) V),
      (∀ i : U, ∀ x : G i.val, ∃ p : ↥(P i.val), p.val⁻¹*x ∈ K i.val) →
      (∀ i m, q i (s i m) = m) →
      (∀ i p, p.val ∈ K i.val → q i p ∈ D i) →
      (∀ i, ∀ m ∈ D i, (s i m).val ∈ K i.val ∧ d i m = 1 ∧ π i m v = v) →
      (∀ (i : U) (p : ↥(P i.val)) (a : ↥Q), a.val = loc i.val p.val →
        τ a v = (d i (q i p) : ℂ) • π i (q i p) v) →
      ∀ (I : Type) (u : I → U) (f : ∀ t : I, G (u t).val → ℂ) (c : I → ℂ),
      let supportReps := fun {A : Type} [Group A] (H : Subgroup A)
        (h : A → ℂ) (S : Finset A) =>
        (∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ H → x = y) ∧
        (∀ x, h x ≠ 0 → ∃ y ∈ S, y⁻¹*x ∈ H)
      let bi := fun {A : Type} [Group A] (H : Subgroup A) (h : A → ℂ) =>
        ∀ x, ∀ k ∈ H, h (k*x) = h x ∧ h (x*k) = h x
      let avg := fun {A : Type} [Group A] (N H : Subgroup A) (g : A → ℂ) =>
        ∑ᶠ a : ↥N ⧸ (H.comap N.subtype), g (Quotient.out a).val

      (∀ t, bi (K (u t).val) (f t) ∧ ∃ S, supportReps (K (u t).val) (f t) S) →
      ∀ (Λ : U → Type) [∀ i, AddCommGroup (Λ i)] (N : ∀ i, Subgroup (M i))
        (b : ∀ i, Λ i → M i) (dG dM : ∀ i, Λ i → ℂˣ)
        (z : ∀ i, Multiplicative (Λ i) →* ℂˣ),
      (∀ i, ∀ a ∈ N i, d i a = 1) →
      (∀ i a, dG i a = dM i a * d i (b i a)) →
      (∀ i j k, ∀ a ∈ N i, ∀ r ∈ N i, (b i j * a)⁻¹ * (b i k * r) ∈ D i → j = k) →
      let value := fun (i : U) (a : Λ i → ℂ) => ∑ᶠ l, a l * (z i (Multiplicative.ofAdd l) : ℂ)
      (∀ i (h : M i → ℂ) (T : Finset (M i)), bi (D i) h → supportReps (D i) h T →
        (∑ m ∈ T, h m • π i m v) = value i (fun l => (dM i l : ℂ) *
          avg (N i) (D i) (fun a => h (b i l * a))) • v) →
      (∀ t, let i := u t
        c t = value i (fun l => (dG i l : ℂ) * avg ((N i).comap (q i))
          ((K i.val).comap (P i.val).subtype) (fun n => f t (s i (b i l) * n).val))) →
      ∃ (J : Subgroup A) (H : I → Subgroup A) (n : I → ℕ)
        (g : ∀ t, Fin (n t) → A) (w : ∀ t, Fin (n t) → ℂ),
      IsOpen (J : Set A) ∧ IsCompact (J : Set A) ∧
      (∃ L : ∀ i, Subgroup (G i), (∀ i, L i ≤ K i ∧ IsOpen (L i : Set (G i))) ∧
        (∀ i ∈ U, L i = K i) ∧ {i | L i ≠ K i}.Finite ∧
        ∀ a : A, Iff (a ∈ J) (∀ i, a i ∈ L i)) ∧
      (∀ a ∈ J, ∀ i, a i ∈ K i) ∧
      (∀ a : A, (∀ i ∈ U, a i ∈ K i) → (∀ i ∉ U, a i = 1) → a ∈ J) ∧
      (∀ p : ↥Q, p.val ∈ J → τ p v = v) ∧
      (∀ t x, Iff (x ∈ H t) (∃ y, x = loc (u t).val y)) ∧
      (∀ t, ∀ x ∈ H t, ∃ p : ↥Q, ∃ j : ↥J, x = p.val * j.val) ∧
      (∀ t, ∀ j ∈ J, ∀ x ∈ H t, j*x*j⁻¹ ∈ H t) ∧
      (∀ t l, g t l ∈ H t ∧ w t l = f t (g t l (u t).val) ∧ w t l ≠ 0) ∧
      (∀ t x, f t x ≠ 0 → ∃! l, (g t l)⁻¹ * loc (u t).val x ∈ J) ∧
      (∀ t, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n t)), ∀ l,
        w t (σ l) = w t l ∧ (g t (σ l))⁻¹ * j * g t l ∈ J) ∧
      (∀ t, ∀ p : Fin (n t) → ↥Q, (∀ l, (p l).val⁻¹ * g t l ∈ J) →
        ∑ l, w t l • τ (p l) v = c t • v)
) := by
  classical
  intro X G _ _ _ _ K P U A loc hk hbase Q V _ _ τ v hQ hv hτ M _ D q s d π hi hq hD hs hπ
    I u f c supportReps bi avg hf Λ _ N b dG dM z hn hd hsep value he hc
  have keys : ∀ t, ∃ (T : Finset (M (u t))) (R : M (u t) → Finset (↥(P (u t).val))),
        let i := u t
        (∀ x, ∀ k ∈ K i.val, f t (k*x) = f t x ∧ f t (x*k) = f t x) ∧
        (∀ m ∈ T, ∀ m' ∈ T, m⁻¹*m' ∈ D i → m = m') ∧
        (∀ p : ↥(P i.val), f t p.val ≠ 0 → ∃ m ∈ T, m⁻¹*q i p ∈ D i) ∧
        (∀ m ∈ T,
          (∀ a ∈ R m, q i a = 1 ∧ f t (s i m * a).val ≠ 0) ∧
          (∀ a ∈ R m, ∀ b ∈ R m, a.val⁻¹*b.val ∈ K i.val → a = b) ∧
          (∀ a : ↥(P i.val), q i a = 1 → f t (s i m * a).val ≠ 0 →
            ∃ b ∈ R m, b.val⁻¹*a.val ∈ K i.val)) ∧
        (∑ m ∈ T, ((d i m : ℂ) * ∑ a ∈ R m, f t (s i m * a).val) • π i m v) = c t • v := by

    intro t
    let i := u t
    obtain ⟨_, _, _, _, _, _, T, R, hT, hproj, hR, hval⟩ :=
      BridgeV1NormalizedSatakeParabolicRestriction (G i.val) (M i) V (Λ i) (P i.val)
        (K i.val) (D i) (N i) (q i) (s i) (d i) (b i) (dG i) (dM i) (z i) (π i) v
        (hq i) (hD i) (hs i) (hn i) (hd i) (hsep i) (he i) (f t) (hf t).1 (hf t).2
    refine ⟨T, R, (hf t).1, hT.1, hproj, ?_, ?_⟩
    · exact fun m _ => ⟨(hR m).1, (hR m).2.1, (hR m).2.2.1⟩
    · rw [hc t]
      exact hval
  choose T R hTR using keys
  exact BridgeV1HyperspecialLevelAndParabolicTransfer X G K P U hk hbase Q V τ v hQ hv hτ
    M D q s d π hi hq hD hs hπ I u f c T R hTR
#print axioms satakeToLevel
end V1Assembly
