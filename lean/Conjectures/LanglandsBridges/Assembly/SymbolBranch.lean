import Conjectures.LanglandsBridges.Assembly.PointwiseInputs
namespace LiuGlobalTransfer
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
def SymbolData {A I B : Type} [Group A] [TopologicalSpace A]
    (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
    (R : I → Finset A) (c : I → ℂ) : Prop := by
  classical
  exact
    ∃ (Ω : Type) (_ : Countable Ω)
      (D : Subgroup A) (J : ℕ → Subgroup A) (lab : A → Ω)
      (pt : ℕ → Ω → A) (d : ℕ → ℕ) (reps : ℕ → A → Finset A)
      (S : B → Finset A → Finset A),
    let H := MvPolynomial I ℂ
    let ev : H →ₐ[ℂ] ℂ := MvPolynomial.aeval c
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    ∃ (V : Type) (add : AddCommGroup V),
    letI := add
    ∃ (mc : Module ℂ V) (mh : Module H V),
    letI := mc
    letI := mh
    ∃ (_ : IsScalarTower ℂ H V) (_ : Module.Finite H V) (δ : A → V),
    (∀ a, good a → a ∈ D) ∧
    (∀ x, ∀ a∈D, lab (x*a) = lab x) ∧
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) ∧
    (∀ t x, ∃ i, (pt t i)⁻¹*x∈J t) ∧
    IsOpen (D : Set A) ∧ IsCompact (D : Set A) ∧
    (∀ x y, lab x = lab y → δ x = δ y) ∧
    (∀ a, rat a → ∀ x, δ (a*x) = δ x) ∧
    (∀ x, ∀ a∈D, δ (x*a) = δ x) ∧
    Submodule.span ℂ (Set.range δ) = ⊤ ∧
    (∀ i x, (MvPolynomial.X i : H) • δ x = ∑ a∈R i, δ (x*a)) ∧
    (∀ (T : Finset I) (N : ℕ),
      ∃ (m s : ℕ) (y : Fin m → I → ℂ) (w : Fin m → ℂ) (a : ℂ)
        (b : Fin s → A) (η : Fin s → Module.Dual ℂ V),
        a ≠ 0 ∧ (∀ j, ∃ i, y j i ≠ c i) ∧
        ∀ p q : H, p.vars ⊆ T → p.totalDegree ≤ N → q.totalDegree ≤ m →
          (∑ h, η h ((p*q) • δ (b h))) =
            a * ev (p*q) + ∑ j, w j * MvPolynomial.aeval (y j) (p*q)) ∧
    J 0 = D ∧
    (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) ∧
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) ∧
    (∀ t, ∃ (p : A → Fin (d t) → H) (u : Fin (d t) → A → V),
      ∀ x g, (∑ a∈reps t g, δ (x*a*g)) = ∑ j, p x j • u j g) ∧
    (elliptic →
      (∀ g, ∃ T : V →ₗ[H] V, ∀ x, T (δ x) = ∑ a∈reps 0 g, δ (x*a*g)) ∧
      (∀ p (W : Finset A), (S p W).Nonempty ∧ (∀ a∈S p W, rad p a) ∧
        ∀ x∈W, ∀ y, rad p y → (∑ a∈S p W, δ (a*y*x)) = 0) ∧
      ∀ ell₀ : Module.Dual ℂ V,
        let Z := span (ell₀ ∘ δ)
        ∃ P : Z →ₛₗ[starRingEnd ℂ] Module.Dual ℂ Z,
          (∀ x : Z, x ≠ 0 → 0 < (P x x).re) ∧
          ∀ g : A, ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ x y u v : Z,
            u.val = tr g x.val → v.val = tr g y.val → P u v = c₀ * P x y)

theorem symbolsToData (hs : SymbolSolvability) {A I B : Type}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
    (R : I → Finset A) (c : I → ℂ)
    (input : SymbolData rat good rad elliptic R c) :
    PointwiseData rat good rad elliptic R c := by
  classical
  unfold SymbolData at input
  obtain ⟨Ω,count,D,J,lab,pt,d,reps,S,V,add,mc,mh,tower,fg,δ,gd,labD,co,cover,od,cd,
    labδ,leftδ,rightδ,gen,hecke,trace,base,oj,rp,factor,ell⟩ := input
  let _ : Countable Ω := count
  let _ : AddCommGroup V := add
  let _ : Module ℂ V := mc
  let _ : Module (MvPolynomial I ℂ) V := mh
  let _ : IsScalarTower ℂ (MvPolynomial I ℂ) V := tower
  let _ : Module.Finite (MvPolynomial I ℂ) V := fg
  exact pointwiseBySymbols hs A I B Ω rat good rad elliptic D J lab pt R c d reps S V δ
    od cd labδ leftδ rightδ gen hecke trace base oj rp factor ell gd labD co cover
#print axioms symbolsToData
end LiuGlobalTransfer
