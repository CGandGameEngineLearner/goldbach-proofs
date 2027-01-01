import Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability.Dense
import Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability.Detect
import Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability.Fiber
import Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability.Program

open HSS
set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability : (by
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
            avg f t (pt t i) g * f (lab x))) := by
  classical
  intro A I B Ω _ _ _ rat rad ell D J lab pt R c d reps S H ev tr span avg V _ _ _ _ _ δ
    ho hc hl hr hD hd hx ht hJ hJJ hrep hfac hell
  have h0 := hrep 0
  rw [hJ] at h0
  obtain ⟨e0,he0,h0ev⟩ := HSS.fiber δ c ht
  let U := solutions δ ev
  have hU : ∃ f, f ∈ U ∧ f ≠ 0 := HSS.nonzero δ ev hd e0 he0 h0ev
  have hF : ∀ f∈U, ∀ a∈D, HSS.T a f = f := by
    rintro _ ⟨e,_,rfl⟩ a ha
    funext x
    exact congrArg e (hD x a ha)
  have hfin : ∀ f∈U, ∀ t, FiniteDimensional ℂ (col (reps t) f) :=
    fun f hf t => (HSS.compute δ ev (reps t) (d t) (hfac t) f hf).1
  have hdet : ell → ∀ f∈U, f ≠ 0 → ∀ h∈HSS.Z f, h ≠ 0 → ∃ y ∈ fixed D h, y ≠ 0 := by
    intro hel f hf hfn
    have hfix := hF f hf
    obtain ⟨e,he,rfl⟩ := hf
    obtain ⟨P,hp,hP⟩ := (hell hel).2.2 e
    exact HSS.detect D ho hc _ hfn hfix P hp hP
  obtain ⟨w,hw,⟨x₀,hwx⟩,hir⟩ := HSS.optimal D ho hc (reps 0) h0 U hU hF
    (fun f hf => hfin f hf 0) ell
    (fun hel f hf => HSS.avg_mem δ ev (reps 0) (hell hel).1 f hf) hdet
  have hw' := hw
  obtain ⟨e,he,rfl⟩ := hw
  obtain ⟨f,hf⟩ := HSS.factor δ lab hl e
  have fe : f ∘ lab = e ∘ δ := funext hf
  refine ⟨x₀,f,e,he,hf,(hf x₀).trans hwx,?_,?_,?_,?_,?_⟩
  · intro a ha x
    rw [hf,hf,hr _ ha]
  · intro x a ha
    rw [hf,hf,hD x a ha]
  · intro i x
    simp only [hf,← map_sum,← hx,he]
    exact congrArg (fun z : ℂ => z * e (δ x)) (MvPolynomial.aeval_X (R := ℂ) c i)
  · intro t x g
    have ha := (HSS.compute δ ev (reps t) (d t) (hfac t) (e ∘ δ) hw').2 x g
    simpa only [avg,HSS.av,Function.comp_apply,hf] using ha
  · intro hel
    refine ⟨?_,?_,?_⟩
    · intro p W x hxx y hy
      simp only [hf,← map_sum,((hell hel).2.1 p W).2.2 x hxx y hy,map_zero]
    · rw [fe]
      exact hir hel
    · have hn : e ∘ δ ≠ 0 := by
        intro hz
        rw [hz] at hwx
        exact zero_ne_one hwx
      have hs := HSS.recover D ho hc reps pt h0 (e ∘ δ) hn (hF _ hw') (hfin _ hw') (hir hel)
      simpa only [avg,HSS.av,Function.comp_apply,hf] using hs
