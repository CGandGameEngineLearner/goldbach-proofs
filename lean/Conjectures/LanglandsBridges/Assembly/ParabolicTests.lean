import Conjectures.LanglandsBridges.Assembly.SpectralTransfer
import Conjectures.LanglandsBridges.V4ParabolicWindowSymbolTransfer
namespace LiuGlobalTransfer
set_option maxHeartbeats 4500000
def WindowComparison : Prop := (by
  classical
  exact
    ∀ (A I V M : Type) [Group A] [Group M]
      (Δ D P : Subgroup A) (J : ℕ → Subgroup A)
      (Ω : ℕ → Type) (lab : ∀ t, A → Ω t)
      (R : I → Finset A) (c : I → ℂ) (reps : ℕ → A → Finset A)
      (S : ℕ → Set I) (ht : ∀ t, Ω t → ℕ)
      (π : P →* M) (χ : M →* ℂˣ) (f : M → ℂ)
      (z : P) (α : ℂˣ) (r : ∀ i, ↥(R i) → P)
      (n : ℕ) (o : Fin n) (v₀ : V) (K : V → Type) [∀ v, Field (K v)]
      (ν : ∀ v, K v → ℤ) (ρ : ∀ v, A →* Matrix (Fin n) (Fin n) (K v))
      (b : Fin n → K v₀),
    let H := MvPolynomial I ℂ
    let ev : H →ₐ[ℂ] ℂ := MvPolynomial.aeval c
    let F := fun p : P => (χ (π p)).val * f (π p)
    let X := fun t : ℕ => Ω t →₀ ℂ
    let δ := fun (t : ℕ) (x : A) => (Finsupp.single (lab t x) 1 : X t)
    let avg := fun (t : ℕ) (x g : A) => ∑ a∈reps t g, δ 0 (x*a*g)
    J 0 = D → S 0 = Set.univ →
    (∀ t, Function.Surjective (lab t)) →
    (∀ t x y, lab t x = lab t y ↔ ∃ γ∈Δ, ∃ a∈J t, y = γ*x*a) →
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) →
    (∀ t, ∀ i∈S t, ∀ a∈J t, ∃ e : Equiv.Perm ↥(R i),
      ∀ h : ↥(R i), (e h).val⁻¹ * a * h.val ∈ J t) →
    (∀ i j x, (∑ a∈R i, ∑ b∈R j, δ 0 (x*a*b)) =
      ∑ b∈R j, ∑ a∈R i, δ 0 (x*b*a)) →
    (∀ t, ∀ i∈S t, ∀ x g, (∑ a∈R i, avg t (x*a) g) =
      ∑ h∈reps t g, ∑ a∈R i, δ 0 (x*h*g*a)) →
    (∀ t, {y | ht t y = 0}.Finite ∧
      ∀ N : ℕ, 0 < N → ∀ u : Ω t → ℂ,
        (∀ y, ht t y ≠ N → u y = 0) →
        (∀ i∈S t, ∀ x, ht t (lab t x) < N →
          (∀ a∈R i, ht t (lab t (x*a)) ≤ N) →
          (∑ a∈R i, u (lab t (x*a))) = 0) → u = 0) →
    (∃ γ∈Δ, γ ∉ P) →
    (∀ v x y, x ≠ 0 → y ≠ 0 → ν v (x*y) = ν v x + ν v y) →
    (∀ γ∈Δ, γ ∉ P → ∃ i : Fin n, i ≠ o ∧
      (∀ v, ρ v γ i o ≠ 0) ∧ ∃ E : Finset V, ∀ T : Finset V, E ⊆ T →
        (∑ v∈T, ν v (ρ v γ i o)) = 0) →
    (∀ x y : P, ∃ B : V →₀ ℕ, ∀ d∈D, ∀ v i,
      let a := ρ v (x.val*d*y.val⁻¹) i o
      a ≠ 0 → -(B v : ℤ) ≤ ν v a) →
    (∀ v, v ≠ v₀ → ρ v z.val = 1) →
    ρ v₀ z.val = Matrix.diagonal b → (∀ i, b i ≠ 0) →
    (∀ i, i ≠ o → ν v₀ (b o) < ν v₀ (b i)) →
    F 1 = 1 → (∀ x, F (z*x) = α.val * F x) →
    (∀ a : P, a.val∈Δ → ∀ x, F (a*x) = F x) →
    (∀ a : P, a.val∈D → ∀ x, F (x*a) = F x) →
    (∀ i, ∀ a : ↥(R i), (r i a).val⁻¹ * a.val ∈ D) →
    (∀ i x, (∑ a : ↥(R i), F (x*r i a)) = c i * F x) →
    (∀ T : Finset P, ∃ N : ℕ, ∀ m ≥ N, ∀ x∈T, ∀ y∈T,
      ∀ γ∈Δ, ∀ d∈D, (z^m*x).val = γ*(z^m*y).val*d → γ∈P) ∧
    ∃ mh : Module H (X 0),
      letI := mh
      IsScalarTower ℂ H (X 0) ∧
      Module.Finite H (X 0) ∧ Submodule.span ℂ (Set.range (δ 0)) = ⊤ ∧
      (∀ i x, (MvPolynomial.X i : H) • δ 0 x = ∑ a∈R i, δ 0 (x*a)) ∧
      (∀ T : Finset I, ∀ N : ℕ, ∃ m : ℕ, ∃ η : Module.Dual ℂ (X 0),
        ∀ p q : H, p.vars ⊆ T → p.totalDegree ≤ N → q.totalDegree ≤ 0 →
          η ((p*q) • δ 0 ((z^m).val)) = ev (p*q)) ∧
      (∀ t, ∃ (d : ℕ) (p : A → Fin d → H) (u : Fin d → A → X 0),
        d = Set.ncard {y | ht t y = 0} ∧ ∀ x g, avg t x g = ∑ j, p x j • u j g) ∧
      ∃ η : Module.Dual ℂ (X 0), η ≠ 0 ∧
        ∀ p : H, ∀ x : X 0, η (p • x) = ev p * η x)
theorem parabolicWindows : WindowComparison :=
  Conjectures.LanglandsBridges.V4ParabolicWindowSymbolTransfer
theorem pointwiseByParabolic :
  (by
  classical
  exact
    ∀ (A I V M : Type) [Group A] [Group M] [TopologicalSpace A] [IsTopologicalGroup A]
      (Δ D P : Subgroup A) (J : ℕ → Subgroup A)
      (Ω : ℕ → Type) (lab : ∀ t, A → Ω t)
      (R : I → Finset A) (c : I → ℂ) (reps : ℕ → A → Finset A)
      (S : ℕ → Set I) (ht : ∀ t, Ω t → ℕ)
      (π : P →* M) (χ : M →* ℂˣ) (f : M → ℂ)
      (z : P) (α : ℂˣ) (r : ∀ i, ↥(R i) → P)
      (n : ℕ) (o : Fin n) (v₀ : V) (K : V → Type) [∀ v, Field (K v)]
      (ν : ∀ v, K v → ℤ) (ρ : ∀ v, A →* Matrix (Fin n) (Fin n) (K v))
      (b : Fin n → K v₀) (B : Type) (rat good : A → Prop) (rad : B → A → Prop)
      (code : A → ℕ) (pt : ℕ → ℕ → A),
    let H := MvPolynomial I ℂ
    let ev : H →ₐ[ℂ] ℂ := MvPolynomial.aeval c
    let F := fun p : P => (χ (π p)).val * f (π p)
    let X := fun t : ℕ => Ω t →₀ ℂ
    let δ := fun (t : ℕ) (x : A) => (Finsupp.single (lab t x) 1 : X t)
    let avg := fun (t : ℕ) (x g : A) => ∑ a∈reps t g, δ 0 (x*a*g)
    J 0 = D → S 0 = Set.univ →
    (∀ t, Function.Surjective (lab t)) →
    (∀ t x y, lab t x = lab t y ↔ ∃ γ∈Δ, ∃ a∈J t, y = γ*x*a) →
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) →
    (∀ t, ∀ i∈S t, ∀ a∈J t, ∃ e : Equiv.Perm ↥(R i),
      ∀ h : ↥(R i), (e h).val⁻¹ * a * h.val ∈ J t) →
    (∀ i j x, (∑ a∈R i, ∑ b∈R j, δ 0 (x*a*b)) =
      ∑ b∈R j, ∑ a∈R i, δ 0 (x*b*a)) →
    (∀ t, ∀ i∈S t, ∀ x g, (∑ a∈R i, avg t (x*a) g) =
      ∑ h∈reps t g, ∑ a∈R i, δ 0 (x*h*g*a)) →
    (∀ t, {y | ht t y = 0}.Finite ∧
      ∀ N : ℕ, 0 < N → ∀ u : Ω t → ℂ,
        (∀ y, ht t y ≠ N → u y = 0) →
        (∀ i∈S t, ∀ x, ht t (lab t x) < N →
          (∀ a∈R i, ht t (lab t (x*a)) ≤ N) →
          (∑ a∈R i, u (lab t (x*a))) = 0) → u = 0) →
    (∃ γ∈Δ, γ ∉ P) →
    (∀ v x y, x ≠ 0 → y ≠ 0 → ν v (x*y) = ν v x + ν v y) →
    (∀ γ∈Δ, γ ∉ P → ∃ i : Fin n, i ≠ o ∧
      (∀ v, ρ v γ i o ≠ 0) ∧ ∃ E : Finset V, ∀ T : Finset V, E ⊆ T →
        (∑ v∈T, ν v (ρ v γ i o)) = 0) →
    (∀ x y : P, ∃ B : V →₀ ℕ, ∀ d∈D, ∀ v i,
      let a := ρ v (x.val*d*y.val⁻¹) i o
      a ≠ 0 → -(B v : ℤ) ≤ ν v a) →
    (∀ v, v ≠ v₀ → ρ v z.val = 1) →
    ρ v₀ z.val = Matrix.diagonal b → (∀ i, b i ≠ 0) →
    (∀ i, i ≠ o → ν v₀ (b o) < ν v₀ (b i)) →
    F 1 = 1 → (∀ x, F (z*x) = α.val * F x) →
    (∀ a : P, a.val∈Δ → ∀ x, F (a*x) = F x) →
    (∀ a : P, a.val∈D → ∀ x, F (x*a) = F x) →
    (∀ i, ∀ a : ↥(R i), (r i a).val⁻¹ * a.val ∈ D) →
    (∀ i x, (∑ a : ↥(R i), F (x*r i a)) = c i * F x) →
    (∀ x, rat x → x ∈ Δ) → (∀ x, good x → x ∈ D) →
    (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) →
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) →
    (∀ t x, ∃ i, (pt t i)⁻¹*x∈J t) →
    (∀ x, ∀ a∈D, code (x*a) = code x) →
    (∀ x y, code x = code y → lab 0 x = lab 0 y) →
    PointwiseData rat good rad False R c) := by
  classical
  intro A I V M ga gm ta tg Δ D P J Ω lab R c reps S ht π χ f z α r n o v₀ K fields ν ρ b
    B rat good rad code pt H ev F X δ avg h0 hs surj cosets rep perm comm mix shell
    proper add prod low out diag nz slope unit shift left right lift eig
    hrat hgood oj co cover hcode compatible
  have h := parabolicWindows
  unfold WindowComparison at h
  obtain ⟨_,mh,tower,finite,span₀,op,window,decomp,_⟩ :=
    h A I V M Δ D P J Ω lab R c reps S ht π χ f z α r n o v₀ K ν ρ b
      h0 hs surj cosets rep perm comm mix shell proper add prod low out diag nz slope
      unit shift left right lift eig
  letI : Module H (X 0) := mh
  have od : IsOpen (D : Set A) ∧ IsCompact (D : Set A) := h0 ▸ oj 0
  apply symbolsToData symbolSolvability
  unfold SymbolData
  refine ⟨ℕ,inferInstance,D,J,code,pt,(fun t => Set.ncard {y | ht t y = 0}),reps,
    (fun _ _ => ∅),X 0,inferInstance,inferInstance,mh,tower,finite,δ 0,hgood,hcode,
    co,cover,od.1,od.2,?_,?_,?_,span₀,op,?_,h0,oj,rep,?_,False.elim⟩
  · intro x y hxy
    exact congrArg (fun i => (Finsupp.single i 1 : X 0)) (compatible x y hxy)
  · intro a ha x
    have eq := (cosets 0 x (a*x)).mpr ⟨a,hrat a ha,1,(J 0).one_mem,(mul_one _).symm⟩
    exact congrArg (fun i => (Finsupp.single i 1 : X 0)) eq.symm
  · intro x a ha
    exact congrArg (fun i => (Finsupp.single i 1 : X 0)) (compatible _ _ (hcode x a ha))
  · intro T N
    obtain ⟨m,η,w⟩ := window T N
    refine ⟨0,1,Fin.elim0,Fin.elim0,1,(fun _ => (z^m).val),(fun _ => η),
      one_ne_zero,(fun j => Fin.elim0 j),?_⟩
    intro p q hp hn hq
    simpa using w p q hp hn hq
  intro t
  obtain ⟨d,p,u,hd,hd'⟩ := decomp t
  subst d
  exact ⟨p,u,hd'⟩
#print axioms pointwiseByParabolic
end LiuGlobalTransfer
