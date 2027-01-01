import Conjectures.LanglandsBridges.Assembly.RationalVertex
import Conjectures.LanglandsBridges.V3TraceRegularSpectralFrobenius
import Conjectures.LanglandsBridges.Assembly.DualTraceJoint

namespace LiuTraceLink
open Conjectures.LanglandsBridges
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

/-- The scalar in v3 (24.4) is obtained from the actual permutation cycles.
There is no assertion of nonzero trace in the hypotheses. -/
theorem cycleFactor (q d : ℕ) (hq : 1 < q) (C : Type) [Fintype C]
    (length : C → ℕ) (pos : ∀ c, 0 < length c) :
    (q : ℂ)^d * ∏ c, ((q : ℂ)^(length c) - 1) ≠ 0 := by
  have h : (1 : ℝ) < q := by exact_mod_cast hq
  have n : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  refine mul_ne_zero (pow_ne_zero _ n) (Finset.prod_ne_zero_iff.mpr ?_)
  intro c _
  have hh := one_lt_pow₀ h (pos c).ne'
  apply sub_ne_zero.mpr
  exact_mod_cast (show (q:ℕ)^length c ≠ 1 from by exact_mod_cast hh.ne')

/-- First derive the alternating trace of the regular spectral coefficient,
then specialize through the cycle factor. Either Frobenius convention is
allowed only if used consistently in the comparison. -/
theorem spectralSpecialization : (by
  classical
  exact
    ∀ (q m : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
      (B : Fin m → M ≃ₗ[ℂ] M)
      (D : (Fin m → M) ≃ₗ[ℂ] (Fin m → M))
      (Z P : Type) [Group Z] [Group P] [Fintype P]
      (π : Z →* P) (α : MulAut Z) (a : MulAut P),
    let V := Module.Dual ℂ (Fin m → M)
    let φ : V ≃ₗ[ℂ] V := D.dualMap
    ∀ ρ : Z →* Module.End ℂ V,
    let E := fun j : ℕ => ↥(⋀[ℂ]^j V)
    let R := fun (j : ℕ) (z : Z) => exteriorPower.map j (ρ z)
    let W : (j : ℕ) → Submodule ℂ (P → E j) := fun j => ⨅ z : Z, ⨅ p : P,
      LinearMap.ker ((LinearMap.proj (R := ℂ) (φ := fun _ : P => E j) (π z * p)) -
        (R j z).comp (LinearMap.proj p))
    1 < q → 0 < m →
    (∀ x i, ((D ^ m) x) i = (q : ℂ)^m • B i (x i)) →
    (∀ i v (b : ℂ), v ≠ 0 → B i v = b • v → ‖b‖ = 1) →
    Function.Surjective π → (∀ z, π (α z) = a (π z)) →
    (∀ z, π z = 1 → ∃ w, π w = 1 ∧ ρ z = ρ (w * (α w)⁻¹)) →
    (∀ z v, φ (ρ z v) = ρ (α z) (φ v)) →
    Submodule.span ℂ {v : V | ∀ z, π z = 1 → ∃ b : ℂ, ρ z v = b • v} = ⊤ →
    ∀ F : ∀ j, W j ≃ₗ[ℂ] W j,
    (∀ j (f : W j) p, (F j f).val (a p) = exteriorPower.map j φ.toLinearMap (f.val p)) →
    ∀ (inv : Bool) (C : Type) [Fintype C] (length : C → ℕ) (d : ℕ),
    (∀ c, 0 < length c) →
    let S := fun j => if inv then (F j).symm.toLinearMap else (F j).toLinearMap
    let original := ∑ j ∈ Finset.range (Module.finrank ℂ V + 1),
      (-1 : ℂ)^j * LinearMap.trace ℂ (W j) (S j)
    (q : ℂ)^d * (∏ c, ((q : ℂ)^(length c) - 1)) * original ≠ 0) := by
  classical
  intro q m M _ _ _ B D Z P _ _ _ π α a V φ ρ E R W hq hm power pure onto diagram lang conjugate span F act inv C _ length d pos S original
  obtain ⟨_,F',_,act',det⟩ := V3TraceRegularSpectralFrobenius q m M B D Z P π α a ρ
    hq hm power pure onto diagram lang conjugate span
  have eq : F = F' := by
    funext j
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    funext y
    obtain ⟨p,rfl⟩ := a.surjective y
    rw [act,act']
  subst F'
  exact mul_ne_zero (cycleFactor q d hq C length pos) ((det inv).2.1.trans_ne (det inv).2.2)

/-- Use the stalk comparison at every fixed vertex, not a selected nonzero
value of f. The zero set used for the orientation sign is the complement
of the one set used by the rational lift. -/
theorem traceFunctionFromCube : (by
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
    ∀ (X : Type) (f : X → k) (value : G → X),
    (∀ s : S, s.image σ = s → ∀ g, F g = g → (π g).toAdd = vert sᶜ →
      f (value g) = tr (M s)) →
    ∀ (e : k ≃+* ℂ) (spectral : ℂ), spectral ≠ 0 → e (tr (T (n+1))) = spectral →
      f ≠ 0 ∧ ∃ s : S, s.image σ = s ∧ ∃ g, F g = g ∧
        (∀ j, (π g).toAdd j = 0 ↔ j ∈ s) ∧ f (value g) ≠ 0) := by
  classical
  intro K _ _ q G _ F A B₀ n r σ π N I U V t c vert hq onto frob subA subB fa fb n0 nr anti comm ker fr cover lifts
    k _ _ S sign Op W Gr tr shift T layers M start cycles pieces X f value stalk e spectral nz eq
  have nt : tr (T (n+1)) ≠ 0 := by intro h; apply nz; rw [← eq,h,map_zero]
  obtain ⟨s,hs,hn,g,hg,hval,hzero,_⟩ := rationalNonzeroVertex K q G F A B₀ n r σ π N I U V t
    hq onto frob subA subB fa fb n0 nr anti comm ker fr cover lifts k T layers M start cycles pieces nt
  have ng := (stalk s hs g hg hval).trans_ne hn
  exact ⟨fun h => ng (congrFun h _),s,hs,g,hg,hzero,ng⟩

#print axioms spectralSpecialization
#print axioms traceFunctionFromCube
/-- A specialization comparison, at the same q, replaces the numerical
nonvanishing premise. The input F is constrained by its coordinate action. -/
theorem spectralToFunction : (by
  classical
  exact
    ∀ (q m : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
      (B : Fin m → M ≃ₗ[ℂ] M)
      (D : (Fin m → M) ≃ₗ[ℂ] (Fin m → M))
      (Z P : Type) [Group Z] [Group P] [Fintype P]
      (π : Z →* P) (α : MulAut Z) (a : MulAut P),
    let V := Module.Dual ℂ (Fin m → M)
    let φ : V ≃ₗ[ℂ] V := D.dualMap
    ∀ ρ : Z →* Module.End ℂ V,
    let E := fun j : ℕ => ↥(⋀[ℂ]^j V)
    let R := fun (j : ℕ) (z : Z) => exteriorPower.map j (ρ z)
    let W : (j : ℕ) → Submodule ℂ (P → E j) := fun j => ⨅ z : Z, ⨅ p : P,
      LinearMap.ker ((LinearMap.proj (R := ℂ) (φ := fun _ : P => E j) (π z * p)) -
        (R j z).comp (LinearMap.proj p))
    1 < q → 0 < m →
    (∀ x i, ((D ^ m) x) i = (q : ℂ)^m • B i (x i)) →
    (∀ i v (b : ℂ), v ≠ 0 → B i v = b • v → ‖b‖ = 1) →
    Function.Surjective π → (∀ z, π (α z) = a (π z)) →
    (∀ z, π z = 1 → ∃ w, π w = 1 ∧ ρ z = ρ (w * (α w)⁻¹)) →
    (∀ z v, φ (ρ z v) = ρ (α z) (φ v)) →
    Submodule.span ℂ {v : V | ∀ z, π z = 1 → ∃ b : ℂ, ρ z v = b • v} = ⊤ →
    ∀ F : ∀ j, W j ≃ₗ[ℂ] W j,
    (∀ j (f : W j) p, (F j f).val (a p) = exteriorPower.map j φ.toLinearMap (f.val p)) →
    ∀ (inv : Bool) (C : Type) [Fintype C] (length : C → ℕ) (d : ℕ),
    (∀ c, 0 < length c) →
    let S := fun j => if inv then (F j).symm.toLinearMap else (F j).toLinearMap
    let original := ∑ j ∈ Finset.range (Module.finrank ℂ V + 1),
      (-1 : ℂ)^j * LinearMap.trace ℂ (W j) (S j)
    let spectral := (q : ℂ)^d * (∏ c, ((q : ℂ)^(length c) - 1)) * original
    ∀ (K : Type) [Field K] [IsAlgClosed K] (G : Type) [Group G]
      (F : G →* G) (A B₀ : Subgroup G) (n r : ℕ) (σ : Equiv.Perm (Fin n))
      (π : G →* Multiplicative (Fin n → K)) (N : ℕ → Subgroup G)
      (I : ℕ → Type) (U V : ∀ i, Set (I i))
      (t : ∀ i, N i →* Multiplicative (I i →₀ K)),
    let c := fun (i : ℕ) (g : N i) => (t i g).toAdd
    let vert := fun S : Finset (Fin n) => fun j => if j ∈ S then (1 : K) else 0
    Function.Surjective π →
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
    ∀ (X : Type) (f : X → k) (value : G → X),
    (∀ s : S, s.image σ = s → ∀ g, F g = g → (π g).toAdd = vert sᶜ →
      f (value g) = tr (M s)) →
    ∀ e : k ≃+* ℂ, e (tr (T (n+1))) = spectral →
      f ≠ 0 ∧ ∃ s : S, s.image σ = s ∧ ∃ g, F g = g ∧
        (∀ j, (π g).toAdd j = 0 ↔ j ∈ s) ∧ f (value g) ≠ 0) := by
  classical
  intro q m M₀ _ _ _ B D Z P _ _ _ π₀ α a V₀ φ ρ E R W₀ hq hm power pure onto diagram lang conjugate span F₀ act inv C _ length d pos S₀ original spectral
  have nz : spectral ≠ 0 := spectralSpecialization q m M₀ B D Z P π₀ α a ρ
    hq hm power pure onto diagram lang conjugate span F₀ act inv C length d pos
  intro K _ _ G _ F A B₀ n r σ π N I U V t c vert onto' frob subA subB fa fb n0 nr anti comm ker fr cover lifts
    k _ _ S sign Op W Gr tr shift T layers M start cycles pieces X f value stalk e eq
  exact traceFunctionFromCube K q G F A B₀ n r σ π N I U V t hq onto' frob subA subB fa fb
    n0 nr anti comm ker fr cover lifts k T layers M start cycles pieces X f value stalk e spectral nz eq

#print axioms spectralToFunction
end LiuTraceLink
