import Conjectures.LanglandsBridges.Assembly.LiuFiniteData
namespace LiuGlobalTransfer
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500

def CuspRecovery : Prop := (by
  classical
  exact
    ∀ (A I B Ω Y : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
      [Countable Ω] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
      (rat good : A → Prop) (rad : B → A → Prop)
      (D Δ : Subgroup A) (J : ℕ → Subgroup A) (lab : A → Ω) (x₀ : A)
      (pt : ℕ → Ω → A) (R : I → Finset A) (C : Subring ℂ) (c : I → C)
      (reps : ℕ → A → Finset A) (S : B → Finset A → Finset A)
      (shell : ℕ → Finset A) (χ : Δ →* Cˣ) (ν : A →* ℂˣ)
      (p : A → Y) (act : A → Y → Y) (μ : MeasureTheory.Measure Y)
      [MeasureTheory.IsFiniteMeasureOnCompacts μ] [MeasureTheory.Measure.IsOpenPosMeasure μ],
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let avg := fun (f : Ω → ℂ) (t : ℕ) (x g : A) =>
      ∑ a∈reps t g, f (lab (x*a*g))
    IsOpen (D : Set A) → (∀ a, good a → a∈D) →
    (∀ x y, lab x = lab y ↔ x⁻¹*y∈D) →
    (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) →
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) →
    (∀ t x, ∃ i, (pt t i)⁻¹*x∈J t) →
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) →
    (∀ a, rat a → ∃ δ : Δ, δ.val = a ∧ χ δ = 1) →
    Topology.IsQuotientMap p →
    (∀ x y, p x = p y ↔ x*y⁻¹∈Δ) →
    (∀ a, MeasureTheory.MeasurePreserving (act a) μ μ) →
    (∀ a x, act a (p x) = p (x*a)) →
    Continuous ν → (∀ δ : Δ, ‖((χ δ).val : ℂ)‖ = ‖(ν δ.val : ℂ)‖) →
    (∀ t x, (∃ δ : Δ, ∃ y∈shell t, ∃ j∈J t, x = δ.val*y*j) ∨
      ∃ b : B, ∀ u, rad b u → ∃ δ : Δ, χ δ = 1 ∧ ∃ j∈J t, u*x = δ.val*x*j) →
    (∀ b W, (S b W).Nonempty ∧ ∀ a∈S b W, rad b a) →
    (∀ (D₀ : Finset C) (L : Finset A) (T : Finset I) (P : Finset B) (E : Finset Δ),
      ∃ (k : Type) (_ : Field k) (σ : C →+* k) (f : Ω → k),
        (∀ a∈D₀, a ≠ 0 → σ a ≠ 0) ∧ f (lab x₀) = 1 ∧
        (∀ δ∈E, ∀ x∈L, f (lab (δ.val*x)) = σ (χ δ).val * f (lab x)) ∧
        (∀ i∈T, ∀ x∈L, (∑ a∈R i, f (lab (x*a))) = σ (c i) * f (lab x)) ∧
        ∀ b∈P, ∀ W : Finset A, W ⊆ L → ∀ x∈W, ∀ y∈L, rad b y →
          (∑ a∈S b W, f (lab (a*y*x))) = 0) →
    ∃ (x₁ : A) (f : Ω → ℂ) (S' : B → Finset A → Finset A)
      (m : ℕ → ℕ) (b : ∀ t, Fin (m t) → A) (z : ∀ t, Ω → Fin (m t) → ℂ),
      let h := fun x => f (lab x)
      let Z := span h
      f (lab x₁) = 1 ∧
      (∀ a, rat a → ∀ x, f (lab (a*x)) = f (lab x)) ∧
      (∀ a, good a → tr a h = h) ∧
      (∀ i x, (∑ a∈R i, f (lab (x*a))) = (c i : ℂ) * f (lab x)) ∧
      (∀ s W, (S' s W).Nonempty ∧ (∀ a∈S' s W, rad s a) ∧
        ∀ x∈W, ∀ y, rad s y → (∑ a∈S' s W, f (lab (a*y*x))) = 0) ∧
      (∀ g∈Z, (∀ δ : Δ, ∀ x, g (δ.val*x) = ((χ δ).val : ℂ) * g x) ∧
        IsLocallyConstant (fun a => tr a g) ∧ (g ≠ 0 → span g = Z)) ∧
      (∀ t, ∃ V : Submodule ℂ (A → ℂ), FiniteDimensional ℂ V ∧
        Module.finrank ℂ V ≤ (shell t).card ∧
        ∀ g, g∈V ↔ g∈Z ∧ ∀ j∈J t, tr j g = g) ∧
      (∀ t, ∀ x g : Fin ((shell t).card + 1) → A,
        (Matrix.of fun i j => avg f t (x i) (g j)).det = 0) ∧
      ∀ t i x g, (∑ j, z t i j * avg f t (x*b t j) g) =
        avg f t (pt t i) g * f (lab x))
def SymbolSolvability : Prop := (by
  classical
  exact
    ∀ (A I B Ω : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
      (rat : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
      (D : Subgroup A) (J : ℕ → Subgroup A) (lab : A → Ω)
      (pt : ℕ → Ω → A) (R : I → Finset A) (c : I → ℂ)
      (d : ℕ → ℕ) (reps : ℕ → A → Finset A)
      (S : B → Finset A → Finset A),
    let H := MvPolynomial I ℂ
    let ev : H →ₐ[ℂ] ℂ := MvPolynomial.aeval c
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let avg := fun (f : Ω → ℂ) (t : ℕ) (x g : A) =>
      ∑ a∈reps t g, f (lab (x*a*g))
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module H V]
      [IsScalarTower ℂ H V] [Module.Finite H V] (δ : A → V),
    IsOpen (D : Set A) → IsCompact (D : Set A) →
    (∀ x y, lab x = lab y → δ x = δ y) →
    (∀ a, rat a → ∀ x, δ (a*x) = δ x) →
    (∀ x, ∀ a∈D, δ (x*a) = δ x) →
    Submodule.span ℂ (Set.range δ) = ⊤ →
    (∀ i x, (MvPolynomial.X i : H) • δ x = ∑ a∈R i, δ (x*a)) →
    (∀ (T : Finset I) (N : ℕ),
      ∃ (m s : ℕ) (y : Fin m → I → ℂ) (w : Fin m → ℂ) (a : ℂ)
        (b : Fin s → A) (η : Fin s → Module.Dual ℂ V),
        a ≠ 0 ∧ (∀ j, ∃ i, y j i ≠ c i) ∧
        ∀ p q : H, p.vars ⊆ T → p.totalDegree ≤ N → q.totalDegree ≤ m →
          (∑ h, η h ((p*q) • δ (b h))) =
            a * ev (p*q) + ∑ j, w j * MvPolynomial.aeval (y j) (p*q)) →
    J 0 = D →
    (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) →
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) →
    (∀ t, ∃ (p : A → Fin (d t) → H) (u : Fin (d t) → A → V),
      ∀ x g, (∑ a∈reps t g, δ (x*a*g)) = ∑ j, p x j • u j g) →
    (elliptic →
      (∀ g, ∃ T : V →ₗ[H] V, ∀ x, T (δ x) = ∑ a∈reps 0 g, δ (x*a*g)) ∧
      (∀ p (W : Finset A), (S p W).Nonempty ∧ (∀ a∈S p W, rad p a) ∧
        ∀ x∈W, ∀ y, rad p y → (∑ a∈S p W, δ (a*y*x)) = 0) ∧
      ∀ ell₀ : Module.Dual ℂ V,
        let Z := span (ell₀ ∘ δ)
        ∃ P : Z →ₛₗ[starRingEnd ℂ] Module.Dual ℂ Z,
          (∀ x : Z, x ≠ 0 → 0 < (P x x).re) ∧
          ∀ g : A, ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ x y u v : Z,
            u.val = tr g x.val → v.val = tr g y.val → P u v = c₀ * P x y) →
    ∃ (x₀ : A) (f : Ω → ℂ) (ell₀ : Module.Dual ℂ V),
      (∀ p : H, ∀ v : V, ell₀ (p • v) = ev p * ell₀ v) ∧
      (∀ x, f (lab x) = ell₀ (δ x)) ∧ f (lab x₀) = 1 ∧
      (∀ a, rat a → ∀ x, f (lab (a*x)) = f (lab x)) ∧
      (∀ x, ∀ a∈D, f (lab (x*a)) = f (lab x)) ∧
      (∀ i x, (∑ a∈R i, f (lab (x*a))) = c i * f (lab x)) ∧
      (∀ t, ∀ x g : Fin (d t + 1) → A,
        (Matrix.of fun i j => avg f t (x i) (g j)).det = 0) ∧
      (elliptic →
        (∀ p (W : Finset A), ∀ x∈W, ∀ y, rad p y →
          (∑ a∈S p W, f (lab (a*y*x))) = 0) ∧
        (∀ h∈span (f ∘ lab), h ≠ 0 → span h = span (f ∘ lab)) ∧
        ∃ (m : ℕ → Ω → ℕ) (b : ∀ t i, Fin (m t i) → A)
          (z : ∀ t i, Fin (m t i) → ℂ),
          ∀ t i x g, (∑ j, z t i j * avg f t (x*b t i j) g) =
            avg f t (pt t i) g * f (lab x)))

theorem pointwiseByCusp (hc : CuspRecovery) :
  (by
  classical
  exact
    ∀ (A I B Ω Y : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
      [Countable Ω] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
      (rat good : A → Prop) (rad : B → A → Prop)
      (D Δ : Subgroup A) (J : ℕ → Subgroup A) (lab : A → Ω) (x₀ : A)
      (pt : ℕ → Ω → A) (R : I → Finset A) (C : Subring ℂ) (c : I → C)
      (reps : ℕ → A → Finset A) (S : B → Finset A → Finset A)
      (shell : ℕ → Finset A) (χ : Δ →* Cˣ) (ν : A →* ℂˣ)
      (p : A → Y) (act : A → Y → Y) (μ : MeasureTheory.Measure Y)
      [MeasureTheory.IsFiniteMeasureOnCompacts μ] [MeasureTheory.Measure.IsOpenPosMeasure μ],
    let _tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let _avg := fun (f : Ω → ℂ) (t : ℕ) (x g : A) =>
      ∑ a∈reps t g, f (lab (x*a*g))
    IsOpen (D : Set A) → (∀ a, good a → a∈D) →
    (∀ x y, lab x = lab y ↔ x⁻¹*y∈D) →
    (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) →
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) →
    (∀ t x, ∃ i, (pt t i)⁻¹*x∈J t) →
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) →
    (∀ a, rat a → ∃ δ : Δ, δ.val = a ∧ χ δ = 1) →
    Topology.IsQuotientMap p →
    (∀ x y, p x = p y ↔ x*y⁻¹∈Δ) →
    (∀ a, MeasureTheory.MeasurePreserving (act a) μ μ) →
    (∀ a x, act a (p x) = p (x*a)) →
    Continuous ν → (∀ δ : Δ, ‖((χ δ).val : ℂ)‖ = ‖(ν δ.val : ℂ)‖) →
    (∀ t x, (∃ δ : Δ, ∃ y∈shell t, ∃ j∈J t, x = δ.val*y*j) ∨
      ∃ b : B, ∀ u, rad b u → ∃ δ : Δ, χ δ = 1 ∧ ∃ j∈J t, u*x = δ.val*x*j) →
    (∀ b W, (S b W).Nonempty ∧ ∀ a∈S b W, rad b a) →
    (∀ (D₀ : Finset C) (L : Finset A) (T : Finset I) (P : Finset B) (E : Finset Δ),
      ∃ (k : Type) (_ : Field k) (σ : C →+* k) (f : Ω → k),
        (∀ a∈D₀, a ≠ 0 → σ a ≠ 0) ∧ f (lab x₀) = 1 ∧
        (∀ δ∈E, ∀ x∈L, f (lab (δ.val*x)) = σ (χ δ).val * f (lab x)) ∧
        (∀ i∈T, ∀ x∈L, (∑ a∈R i, f (lab (x*a))) = σ (c i) * f (lab x)) ∧
        ∀ b∈P, ∀ W : Finset A, W ⊆ L → ∀ x∈W, ∀ y∈L, rad b y →
          (∑ a∈S b W, f (lab (a*y*x))) = 0) →
    PointwiseData rat good rad True R (fun i => (c i : ℂ))) := by
  classical
  unfold CuspRecovery at hc
  intro A I B Ω Y group top tg count ty t2 meas bor rat good rad D Δ J lab x₀ pt R C c
    reps S shell χ ν p act μ compact pos tr avg od gd labD oj co cover rp ratΔ qp eqp mp ra
    cv norm geom supp finite
  obtain ⟨x₁,f,S',m,b,z,unit,left,_,eig,roots,_,_,rank,recover⟩ :=
    hc A I B Ω Y rat good rad D Δ J lab x₀ pt R C c reps S shell χ ν p act μ od gd labD oj co
      cover rp ratΔ qp eqp mp ra cv norm geom supp finite
  unfold PointwiseData
  refine ⟨Ω,count,D,J,lab,x₁,pt,C,c,fun t => (shell t).card,reps,S',fun t _ => m t,
    fun t _ => b t,fun _ => rfl,od,gd,?_,oj,co,cover,rp,
    fun _ s W => ⟨(roots s W).1,(roots s W).2.1⟩,?_⟩
  · intro x a ha
    exact ((labD x (x*a)).mpr (by simpa using ha)).symm
  · intro D₀ L T N P E
    exact ⟨ℂ,inferInstance,C.subtype,f,z,fun a _ ha h => ha (Subtype.ext h),unit,
      fun a _ ha x _ => left a ha x,fun i _ x _ => eig i x,
      fun t _ x g _ => rank t x g,fun _ =>
        ⟨fun p _ W _ x hx y _ hy => (roots p W).2.2 x hx y hy,
         fun t _ i _ x _ g _ => recover t i x g⟩⟩

theorem pointwiseBySymbols (hs : SymbolSolvability) :
  (by
  classical
  exact
    ∀ (A I B Ω : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Countable Ω]
      (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
      (D : Subgroup A) (J : ℕ → Subgroup A) (lab : A → Ω)
      (pt : ℕ → Ω → A) (R : I → Finset A) (c : I → ℂ)
      (d : ℕ → ℕ) (reps : ℕ → A → Finset A)
      (S : B → Finset A → Finset A),
    let H := MvPolynomial I ℂ
    let ev : H →ₐ[ℂ] ℂ := MvPolynomial.aeval c
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let _avg := fun (f : Ω → ℂ) (t : ℕ) (x g : A) =>
      ∑ a∈reps t g, f (lab (x*a*g))
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module H V]
      [IsScalarTower ℂ H V] [Module.Finite H V] (δ : A → V),
    IsOpen (D : Set A) → IsCompact (D : Set A) →
    (∀ x y, lab x = lab y → δ x = δ y) →
    (∀ a, rat a → ∀ x, δ (a*x) = δ x) →
    (∀ x, ∀ a∈D, δ (x*a) = δ x) →
    Submodule.span ℂ (Set.range δ) = ⊤ →
    (∀ i x, (MvPolynomial.X i : H) • δ x = ∑ a∈R i, δ (x*a)) →
    (∀ (T : Finset I) (N : ℕ),
      ∃ (m s : ℕ) (y : Fin m → I → ℂ) (w : Fin m → ℂ) (a : ℂ)
        (b : Fin s → A) (η : Fin s → Module.Dual ℂ V),
        a ≠ 0 ∧ (∀ j, ∃ i, y j i ≠ c i) ∧
        ∀ p q : H, p.vars ⊆ T → p.totalDegree ≤ N → q.totalDegree ≤ m →
          (∑ h, η h ((p*q) • δ (b h))) =
            a * ev (p*q) + ∑ j, w j * MvPolynomial.aeval (y j) (p*q)) →
    J 0 = D →
    (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) →
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) →
    (∀ t, ∃ (p : A → Fin (d t) → H) (u : Fin (d t) → A → V),
      ∀ x g, (∑ a∈reps t g, δ (x*a*g)) = ∑ j, p x j • u j g) →
    (elliptic →
      (∀ g, ∃ T : V →ₗ[H] V, ∀ x, T (δ x) = ∑ a∈reps 0 g, δ (x*a*g)) ∧
      (∀ p (W : Finset A), (S p W).Nonempty ∧ (∀ a∈S p W, rad p a) ∧
        ∀ x∈W, ∀ y, rad p y → (∑ a∈S p W, δ (a*y*x)) = 0) ∧
      ∀ ell₀ : Module.Dual ℂ V,
        let Z := span (ell₀ ∘ δ)
        ∃ P : Z →ₛₗ[starRingEnd ℂ] Module.Dual ℂ Z,
          (∀ x : Z, x ≠ 0 → 0 < (P x x).re) ∧
          ∀ g : A, ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ x y u v : Z,
            u.val = tr g x.val → v.val = tr g y.val → P u v = c₀ * P x y) →
    (∀ a, good a → a ∈ D) →
    (∀ x, ∀ a∈D, lab (x*a) = lab x) →
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) →
    (∀ t x, ∃ i, (pt t i)⁻¹*x∈J t) →
    PointwiseData rat good rad elliptic R c) := by
  classical
  unfold SymbolSolvability at hs
  intro A I B Ω group top tg count rat good rad elliptic D J lab pt R c d reps S
    H ev tr span avg V add modC modH tower fg δ od cd labδ leftδ rightδ gen hecke trace
    base oj rp factor ell gd labD co cover
  obtain ⟨x₀,f,_,_,_,unit,left,_,eig,rank,recovery⟩ :=
    hs A I B Ω rat rad elliptic D J lab pt R c d reps S V δ od cd labδ leftδ rightδ
      gen hecke trace base oj rp factor ell
  have supp : elliptic → ∀ p W, (S p W).Nonempty ∧ ∀ a∈S p W, rad p a :=
    fun he p W => ⟨((ell he).2.1 p W).1,((ell he).2.1 p W).2.1⟩
  let C : Subring ℂ := ⊤
  let c₀ : I → C := fun i => ⟨c i,Subring.mem_top _⟩
  unfold PointwiseData
  by_cases he : elliptic
  · obtain ⟨roots,_,m,b,z,recov⟩ := recovery he
    refine ⟨Ω,count,D,J,lab,x₀,pt,C,c₀,d,reps,S,m,b,fun _ => rfl,od,gd,labD,oj,co,cover,rp,supp,?_⟩
    intro D₀ L T N P Y
    exact ⟨ℂ,inferInstance,C.subtype,f,z,fun a _ ha h => ha (Subtype.ext h),unit,
      fun a _ ha x _ => left a ha x,fun i _ x _ => eig i x,
      fun t _ x g _ => rank t x g,fun _ =>
        ⟨fun p _ W _ x hx y _ hy => roots p W x hx y hy,
         fun t _ i _ x _ g _ => recov t i x g⟩⟩
  · refine ⟨Ω,count,D,J,lab,x₀,pt,C,c₀,d,reps,S,fun _ _ => 0,fun _ _ _ => 1,
      fun _ => rfl,od,gd,labD,oj,co,cover,rp,supp,?_⟩
    intro D₀ L T N P Y
    exact ⟨ℂ,inferInstance,C.subtype,f,fun _ _ _ => 0,fun a _ ha h => ha (Subtype.ext h),unit,
      fun a _ ha x _ => left a ha x,fun i _ x _ => eig i x,
      fun t _ x g _ => rank t x g,fun h => (he h).elim⟩
#print axioms pointwiseByCusp
#print axioms pointwiseBySymbols
end LiuGlobalTransfer
