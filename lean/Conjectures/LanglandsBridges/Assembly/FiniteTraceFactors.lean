import Conjectures.LanglandsBridges.V4TraceSphericalDefectMoments
import Conjectures.LanglandsBridges.V4FunIntrinsicAutomorphicTensorFactor
import Conjectures.LanglandsBridges.V4CuspFiniteSphericalBoundaryCutoff

open Conjectures.LanglandsBridges
namespace LiuSpherical
set_option maxHeartbeats 1600000

/-- Conditional assembly. Only the good-place double cosets are indexed as tests.
The nonvanishing of the finite mass, boundary comparison and reduction remain inputs. -/
theorem finiteTraceFactors :
  (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set I),
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let loc := fun (i : I) (g : G i) => RestrictedProduct.mulSingle K i g
    let reps := fun (i : I) (h : G i) (n : ℕ) (g : Fin n → G i) =>
      (∀ a, a ∈ DoubleCoset.doubleCoset h (K i) (K i) ↔ ∃ j, (g j)⁻¹ * a ∈ K i) ∧
      ∀ j k, (g j)⁻¹ * g k ∈ K i → j = k

    let J := (i : U) × G i.val
    ∀ (P : Type) [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
      [MeasurableSpace A] [BorelSpace A] [PartialOrder P] [Finite P]
      (Δ D : Subgroup A) [DiscreteTopology Δ]
      (m : MeasureTheory.Measure A) [MeasureTheory.Measure.IsHaarMeasure m]
      [MeasureTheory.Measure.IsMulRightInvariant m]
      (Y : P → Type) [∀ p, TopologicalSpace (Y p)] [∀ p, CompactSpace (Y p)]
      [∀ p, MeasurableSpace (Y p)] [∀ p, BorelSpace (Y p)]
      (μ : ∀ p, MeasureTheory.Measure (Y p)) [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)]
      (u : ∀ p, Y p → A) (B : Finset A)
      (n : J → ℕ) (g : ∀ j : J, Fin (n j) → G j.1.val) (z : ∀ i, G i → ℂ)
      (T : J → Module.End ℂ (A → ℂ))
      (R W : P → Type) [∀ p, CommRing (R p)] [∀ p, Algebra ℂ (R p)]
      [∀ p, Algebra.FiniteType ℂ (R p)] [∀ p, AddCommGroup (W p)] [∀ p, Module ℂ (W p)]
      (act : ∀ p, R p →ₐ[ℂ] Module.End ℂ (W p)) (b : ∀ p, J → R p)
      (ct : ∀ p, (A → ℂ) →ₗ[ℂ] W p),
    let c := fun j : J => z j.1.val j.2
    let a := fun (j : J) (l : Fin (n j)) => loc j.1.val (g j l)
    let tr := fun g (f : A → ℂ) x => f (x*g)
    let cyc := fun f => Submodule.span ℂ (Set.range (fun g => tr g f))
    let base := fun f : A → ℂ => (∀ δ ∈ Δ, ∀ x, f (δ*x) = f x) ∧
      ∀ k ∈ D, tr k f = f
    let small := fun x : A => ∃ δ ∈ Δ, ∃ z ∈ B, ∃ k ∈ D, x = δ*z*k
    let vanish := fun (p : P) (f : A → ℂ) => ∀ x : A,
      MeasureTheory.Integrable (fun y => f (u p y*x)) (μ p) ∧
      (∫ y, f (u p y*x) ∂(μ p)) = 0
    let lower := fun p f => ∀ q : P, q < p → ct q f = 0
    let hit := fun (f : A → ℂ) (i : J) =>
      ∃ e : ℕ, 0 < e ∧ ((T i - c i • (1 : Module.End ℂ (A → ℂ))) ^ e) f = 0
    IsOpen (D : Set A) → IsCompact (D : Set A) → (∀ p, Continuous (u p)) →
    (∀ x, ¬ small x → ∃ p, ∀ y : Y p, ∃ δ ∈ Δ, ∃ k ∈ D, u p y*x = δ*x*k) →
    (∀ i f, T i f = ∑ j, tr (a i j) f) →
    (∀ i f, base f → base (T i f) ∧ ∀ j, T i (T j f) = T j (T i f)) →
    (∀ p f, base f → (ct p f = 0 ↔ vanish p f)) →
    (∀ p i f, base f → lower p f →
      lower p (T i f) ∧ ct p (T i f) = act p (b p i) (ct p f)) →
    (∀ p, ∀ χ : R p →ₐ[ℂ] ℂ, ∃ i, χ (b p i) ≠ c i) →
    (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
    (∀ i ∈ U, ∀ k ∈ K i, loc i k ∈ D) →
    (∀ j : J, reps j.1.val j.2 (n j) (g j)) →
    let same := fun x y : A => ∃ δ ∈ Δ, ∃ k ∈ D, x = δ*y*k
    (∀ b ∈ B, ∀ d ∈ B, same b d → b = d) →
    ∃ S : Finset J,
    let support := fun x : A => ∃ b ∈ B, same x b
    let near := fun x : A => support x ∨ ∃ i : S, ∃ j, ∃ k ∈ D, support (x*k*a i.val j)
    ∃ E : Finset A, ((∀ r ∈ E, near r) ∧ ∀ x, near x ↔ ∃! r : ↥E, same x r.val) ∧
    let atom := fun (b : ↥B) (x : A) => if same x b.val then (1 : ℂ) else 0
    let N : Matrix (↥S × ↥E) (↥B) ℂ := Matrix.of fun t b =>
      T t.1.val (atom b) t.2.val - c t.1.val * atom b t.2.val
    let M := N.conjTranspose * N
    let moments := fun j : ℕ => Matrix.trace (M ^ j)
    ∃ coeff : Fin B.card → ℂ,
    (∀ j : Fin B.card, moments (j.val+1) =
      ∑ i, coeff i * moments (j.val+1+(i.val+1))) ∧
    ((B.card : ℂ) - ∑ i, coeff i * moments (i.val+1) ≠ 0 ↔
    let part := fun (i : I) f => Submodule.span ℂ (Set.range fun a : G i => tr (loc i a) f)
    let rest := fun (i : I) f => Submodule.span ℂ (Set.range fun a : {a : A // a i = 1} => tr a.val f)
    let fixed := fun (i : I) f => ∀ k ∈ K i, tr (loc i k) f = f
    ∃ f : A → ℂ, f ≠ 0 ∧ base f ∧ (∀ j, T j f = c j • f) ∧
    (∀ y ∈ cyc f, (∀ δ ∈ Δ, ∀ x, y (δ*x) = y x) ∧
      IsLocallyConstant (fun g => tr g y) ∧ (∀ p, vanish p y) ∧ (y ≠ 0 → cyc y = cyc f)) ∧
    (∀ a : A, (∀ i ∈ U, a i ∈ K i) → (∀ i ∉ U, a i = 1) → tr a f = f) ∧
    ∀ i ∈ U,
      (∀ y ∈ part i f, y ≠ 0 → part i y = part i f) ∧
      (∀ y ∈ rest i f, y ≠ 0 → rest i y = rest i f) ∧
      (∀ y ∈ part i f, fixed i y ↔ ∃ z : ℂ, y = z • f) ∧
      (∀ y, y ∈ rest i f ↔ (y ∈ cyc f ∧ fixed i y)) ∧
      (∀ h n g, reps i h n g → ∀ y ∈ cyc f, fixed i y →
        (∑ j, tr (loc i (g j)) y) = z i h • y) ∧
      ∃ e : TensorProduct ℂ ↥(part i f) ↥(rest i f) ≃ₗ[ℂ] ↥(cyc f),
        ∀ (g : G i) (b : A), b i = 1 → ∀ (x : part i f) (y : rest i f),
          x.val = tr (loc i g) f → y.val = tr b f →
          (e (TensorProduct.tmul ℂ x y)).val = tr (loc i g * b) f)) := by
  classical
  intro I G _ _ _ _ K U A loc reps J P _ _ _ _ _ _ _ _ Δ D _ m _ _ Y _ _ _ _ μ _ u B n g z T R W _ _ _ _ _ act b ct
    c a tr cyc base small vanish lower hit op cp cu outside tf st cz transport exclude koc level rep same distinct
  obtain ⟨S,cutoff⟩ := V4CuspFiniteSphericalBoundaryCutoff A J P Δ D m Y μ u B n a
    (fun _ _ => 1) c T R W act b ct op cp cu outside (by simpa using tf) st cz transport exclude
  let raw := fun (i : S) (v : A → ℂ) (x : A) => ∑ j, (1 : ℂ) * v (x * a i.val j)
  have hraw (i : S) (v : A → ℂ) : raw i v = T i.val v := by
    funext x
    simp [tf,raw,tr,Finset.sum_apply]
  have hb (v : A → ℂ) : (∀ x y, same x y → v x = v y) ↔ base v := by
    constructor
    · intro h
      exact ⟨fun δ hδ x => h _ _ ⟨δ,hδ,1,D.one_mem,by simp⟩,
        fun k hk => funext fun x => h _ _ ⟨1,Δ.one_mem,k,hk,by simp⟩⟩
    rintro ⟨hl,hr⟩ x y ⟨δ,hδ,k,hk,rfl⟩
    rw [mul_assoc, hl δ hδ]
    exact congrFun (hr k hk) y
  obtain ⟨⟨E,he⟩,recover⟩ := V4TraceSphericalDefectMoments A ↥S Δ D B
    (fun i => n i.val) (fun i => a i.val) (fun _ _ => 1) (fun i => c i.val)
    op cp distinct (by
      intro i v hv
      apply (hb _).mpr
      change base (raw i v)
      rw [hraw]
      exact (st _ v ((hb _).mp hv)).1)
  obtain ⟨⟨coeff,hc⟩,formula⟩ := recover E he
  have eqRaw : raw = fun (i : S) v => T i.val v := funext fun i => funext (hraw i)
  refine ⟨S,E,he,?_⟩
  intro atom N M moments
  have hN : N = Matrix.of (fun (t : ↥S × ↥E) (b : ↥B) =>
      raw t.1 (atom b) t.2.val - c t.1.val * atom b t.2.val) := by rw [eqRaw]
  unfold moments M
  rw [hN]
  refine ⟨coeff,hc,?_⟩
  have criterion := (formula coeff hc).2.2.2.2.2.1
  refine criterion.trans ⟨?_,?_⟩
  · rintro ⟨v,nv,hv,_,test⟩
    have alltest (i : J) (hi : i ∈ S) : hit v i := by
      have eq : T i v = c i • v := (hraw ⟨i,hi⟩ v).symm.trans (funext (test ⟨i,hi⟩))
      exact ⟨1,by decide,by simp [eq]⟩
    have hv := (hb _).mp hv
    obtain ⟨f,_,nf,bf,eig,irr⟩ := (cutoff v hv alltest).2.2.2 nv
    refine ⟨f,nf,bf,eig,irr,?_⟩
    apply V4FunIntrinsicAutomorphicTensorFactor I G K U f z koc nf
      (fun y hy => ⟨(irr y hy).2.1,(irr y hy).2.2.2⟩)
      (fun i hi k hk => bf.2 _ (level i hi k hk))
    intro i hi h
    let j : J := ⟨⟨i,hi⟩,h⟩
    exact ⟨n j,g j,rep j,(tf j f).symm.trans (eig j)⟩

  · rintro ⟨f,nf,bf,eig,_⟩
    have hitf (i : J) (_ : i ∈ S) : hit f i := ⟨1,by decide,by simp [eig]⟩
    refine ⟨f,nf,(hb _).mpr bf,?_,?_⟩
    · intro x hx
      obtain ⟨δ,hδ,b,hb',k,hk,heq⟩ := (cutoff f bf hitf).2.1 x hx
      exact ⟨b,hb',δ,hδ,k,hk,heq⟩
    intro i x
    exact congrFun ((hraw i f).trans (eig i.val)) x

#print axioms finiteTraceFactors
end LiuSpherical
