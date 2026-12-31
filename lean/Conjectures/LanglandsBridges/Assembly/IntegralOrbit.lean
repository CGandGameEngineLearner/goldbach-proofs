import Conjectures.LanglandsBridges.Assembly.ThetaOrbit
import Conjectures.LanglandsBridges.Assembly.SiegelSupport
import Conjectures.LanglandsBridges.BridgeV1CompactConstantTermsAndQuotientVolumes
open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
example : (by
  classical
  exact
    ∀ (G Q I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [PartialOrder Q] [OrderTop Q] (H : Q → Subgroup G) (J : Subgroup G)
      (Z : Q → Type),
      let Y := fun q => DoubleCoset.Quotient (H q : Set G) (J : Set G)
      let cl := fun q => DoubleCoset.mk (H q) J
      IsOpen (J : Set G) →
      ∀ (D : Q → Q → Type) [∀ p q, TopologicalSpace (D p q)]
        [∀ p q, CompactSpace (D p q)] [∀ p q, MeasurableSpace (D p q)]
        [∀ p q, BorelSpace (D p q)] [∀ p q, SecondCountableTopology (D p q)]
        (μ : ∀ p q, MeasureTheory.Measure (D p q))
        [∀ p q, MeasureTheory.IsProbabilityMeasure (μ p q)]
        (u : ∀ p q, D p q → G) (deg : ∀ q, Y q → Z q),
      (∀ p q, p ≤ q → Continuous (u p q)) →
      (∀ q t, u q q t ∈ H q) →
      (∀ p q, p ≤ q → ∀ γ ∈ H p, ∃ k : D p q → D p q,
        MeasureTheory.MeasurePreserving k (μ p q) (μ p q) ∧
        ∀ t, u p q t * γ * (u p q (k t))⁻¹ ∈ H q) →
      (∀ p q, p < q → ∃ k : D p q × D q ⊤ → D p ⊤,
        MeasureTheory.MeasurePreserving k ((μ p q).prod (μ q ⊤)) (μ p ⊤) ∧
        ∀ t s, u q ⊤ s * u p q t * (u p ⊤ (k (t,s)))⁻¹ ∈ H ⊤) →
      (∀ p q, p < q → ∀ t a, deg q (cl q (u p q t * a)) = deg q (cl q a)) →
      ∀ (n : I → ℕ) (g : ∀ i, Fin (n i) → G) (rev : I → I),
      (∀ i, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (n i)), ∀ j, (g i (e j))⁻¹*k*g i j ∈ J) →
      (∀ i, ∃ e : Fin (n i) ≃ Fin (n (rev i)), ∀ j, ∃ a : ↥J, ∃ b : ↥J,
        (g i j)⁻¹ = a.val * g (rev i) (e j) * b.val) →
      ∀ (B : Q → Type) [∀ q, MeasurableSpace (B q)]
        (ν : ∀ q, MeasureTheory.Measure (B q))
        (proj : ∀ q, G → B q) (π : ∀ q, B q → Y q) (right : ∀ q, G → B q → B q),
      let cell := fun q y => {b : B q | π q b = y}
      let mass := fun q y => (ν q (cell q y)).toReal
      (∀ q, Function.Surjective (proj q) ∧ ∀ x, π q (proj q x) = cl q x) →
      (∀ q a, MeasureTheory.MeasurePreserving (right q a) (ν q) (ν q) ∧
        ∀ x, right q a (proj q x) = proj q (x*a)) →
      (∀ q y, MeasurableSet (cell q y) ∧ 0 < ν q (cell q y) ∧ ν q (cell q y) ≠ ⊤) →
      ∃ (R : ∀ p q, Y p → (Y q →₀ ℂ)) (K : ∀ q, I → Y q → (Y q →₀ ℂ)),
        let C := fun p q (f : Y q → ℂ) (x : Y p) => Finsupp.linearCombination ℂ f (R p q x)
        let T := fun q i (f : Y q → ℂ) (x : Y q) => Finsupp.linearCombination ℂ f (K q i x)
        (∀ p q, p ≤ q → ∀ a f, C p q f (cl p a) =
          ∫ t, f (cl q (u p q t * a)) ∂(μ p q)) ∧
        (∀ q x, R q q x = Finsupp.single x 1) ∧
        (∀ p q, p ≤ q → ∀ x, ∑ y ∈ (R p q x).support, R p q x y = 1) ∧
        (∀ p q, p < q → ∀ x y, R p q x y ≠ 0 →
          (∀ z, R p q x z ≠ 0 → deg q y = deg q z) ∧ star (R p q x y) = R p q x y) ∧
        (∀ p q, p < q → ∀ f, C p q (C q ⊤ f) = C p ⊤ f) ∧
        (∀ q i f a, T q i f (cl q a) = ∑ j, f (cl q (a * g i j))) ∧
        (∀ p q, p ≤ q → ∀ i f, C p q (T q i f) = T p i (C p q f)) ∧
        (∀ q x, 0 < mass q x) ∧
        ∀ q i x y, (mass q x : ℂ) * K q i x y = (mass q y : ℂ) * K q (rev i) y x) := BridgeV1CompactConstantTermsAndQuotientVolumes
#print axioms BridgeV1CompactConstantTermsAndQuotientVolumes
theorem integralFiniteGeneration : (by
  classical
  exact
    ∀ (G Q I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [PartialOrder Q] [OrderTop Q] [Finite Q] (H : Q → Subgroup G) (J : Subgroup G) (r : Q → ℕ),
      let Z := fun q : Q => Fin (r q) → ℤ
      let Y := fun q => DoubleCoset.Quotient (H q : Set G) (J : Set G)
      let cl := fun q => DoubleCoset.mk (H q) J
      IsOpen (J : Set G) →
      ∀ (D : Q → Q → Type) [∀ p q, TopologicalSpace (D p q)]
        [∀ p q, CompactSpace (D p q)] [∀ p q, MeasurableSpace (D p q)]
        [∀ p q, BorelSpace (D p q)] [∀ p q, SecondCountableTopology (D p q)]
        (μ : ∀ p q, MeasureTheory.Measure (D p q))
        [∀ p q, MeasureTheory.IsProbabilityMeasure (μ p q)]
        (u : ∀ p q, D p q → G) (deg : ∀ q, Y q → Z q),
      (∀ p q, p ≤ q → Continuous (u p q)) →
      (∀ q t, u q q t ∈ H q) →
      (∀ p q, p ≤ q → ∀ γ ∈ H p, ∃ k : D p q → D p q,
        MeasureTheory.MeasurePreserving k (μ p q) (μ p q) ∧
        ∀ t, u p q t * γ * (u p q (k t))⁻¹ ∈ H q) →
      (∀ p q, p < q → ∃ k : D p q × D q ⊤ → D p ⊤,
        MeasureTheory.MeasurePreserving k ((μ p q).prod (μ q ⊤)) (μ p ⊤) ∧
        ∀ t s, u q ⊤ s * u p q t * (u p ⊤ (k (t,s)))⁻¹ ∈ H ⊤) →
      (∀ p q, p < q → ∀ t a, deg q (cl q (u p q t * a)) = deg q (cl q a)) →

      ∀ (S : Type) (place : S → I) (rev : S → S) (n : I → ℕ) (g : ∀ i, Fin (n i) → G),
      Function.Involutive rev →
      let ns := fun j => n (place j)
      let gs := fun j => g (place j)
      (∀ i, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (ns i)), ∀ j, (gs i (e j))⁻¹*k*gs i j ∈ J) →
      (∀ i, ∃ e : Fin (ns i) ≃ Fin (ns (rev i)), ∀ j, ∃ a : ↥J, ∃ b : ↥J,
        (gs i j)⁻¹ = a.val * gs (rev i) (e j) * b.val) →
      ∀ (B : Q → Type) [∀ q, MeasurableSpace (B q)]
        (ν : ∀ q, MeasureTheory.Measure (B q))
        (proj : ∀ q, G → B q) (π : ∀ q, B q → Y q) (right : ∀ q, G → B q → B q),
      let cell := fun q y => {b : B q | π q b = y}
      (∀ q, Function.Surjective (proj q) ∧ ∀ x, π q (proj q x) = cl q x) →
      (∀ q a, MeasureTheory.MeasurePreserving (right q a) (ν q) (ν q) ∧
        ∀ x, right q a (proj q x) = proj q (x*a)) →
      (∀ q y, MeasurableSet (cell q y) ∧ 0 < ν q (cell q y) ∧ ν q (cell q y) ≠ ⊤) →

      let X := Y ⊤
      let δ := fun a => Finsupp.single (cl ⊤ a) (1 : ℂ)
      let w := fun (j : I) (_ : Fin (n j)) => (1 : ℂ)
      ∀ (σ : Representation ℂ G (G → ℂ)) (Aut : Submodule ℂ (G → ℂ)),
      let fixed := fun f : G → ℂ => (∀ γ ∈ H ⊤, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      let op := fun (i : I) (f : G → ℂ) => ∑ l, w i l • σ (g i l) f
      ∀ [Module (MvPolynomial I ℂ) (X →₀ ℂ)] [IsScalarTower ℂ (MvPolynomial I ℂ) (X →₀ ℂ)],

      (∀ a f x, σ a f x = f (x*a)) →
      (∀ i a, (MvPolynomial.X i : MvPolynomial I ℂ) • δ a =
        ∑ l, w i l • δ (a * g i l)) →
        ∀ (R T W : Q → Type) [∀ q, CommRing (R q)] [∀ q, CommRing (T q)]
        [∀ q, Group (W q)] [∀ q, Finite (W q)] [∀ q, MulSemiringAction (W q) (T q)]
        [∀ q, Algebra ℂ (R q)] [∀ q, Algebra (MvPolynomial S ℂ) (R q)]
        [∀ q, IsScalarTower ℂ (MvPolynomial S ℂ) (R q)]
        [∀ q, Algebra (MvPolynomial S ℂ) (T q)]
        [∀ q, SMulCommClass (W q) (MvPolynomial S ℂ) (T q)]
        [∀ q, Algebra.IsInvariant (MvPolynomial S ℂ) (T q) (W q)],
      ∀ (inc : ∀ q, R q →ₐ[MvPolynomial S ℂ] T q)
        (ρ : ∀ q, R q →ₐ[ℂ] Module.End ℂ (Y q → ℂ))
        (L : ∀ q, Multiplicative (Z q) →* R q)
        (shift : ∀ q, Z q → Y q → Y q),
      let tr := fun q a => ρ q (L q (Multiplicative.ofAdd a))
      let act := fun q p => ρ q (algebraMap (MvPolynomial S ℂ) (R q) p)
      let T₁ := fun q j => act q (MvPolynomial.X j)
      (∀ q, Function.Injective (inc q)) →
      (∀ q a y, deg q (shift q a y) = a + deg q y) →
      (∀ q a f y, Iff (tr q a f y = 0) (f (shift q a y) = 0)) →

      (∀ q j f a, T₁ q j f (cl q a) = ∑ l, f (cl q (a * gs j l))) →
      let cusp := fun q (f : Y q → ℂ) => ∀ p, p < q → ∀ a : G,
        (∫ t, f (cl q (u p q t * a)) ∂(μ p q)) = 0
      (∀ q a f, cusp q f → cusp q (tr q a f)) →
      (∀ q : Q, ∃ (r : ℕ) (t : (Fin r → ℕ) → G) (p : Fin r → Q)
        (N : Fin r → Subgroup G)
        (F : Type) (_ : NormedField F) (ϖ : F) (m : Fin r → ℕ)
        (w : ∀ i, Fin (m i) → Fin r → ℕ)
        (B : Fin r → Type) (_ : ∀ i, Group (B i)) (_ : ∀ i, TopologicalSpace (B i))
        (_ : ∀ i, IsTopologicalGroup (B i))
        (away : ∀ i, ↥(N i) →* B i) (loc : ∀ i, ↥(N i) → (Fin (m i) → F))
        (conj : ∀ i, (Fin r → ℕ) → ↥(N i) → ↥(N i)),
      (∀ i, p i < q) ∧
      (∀ i b, u (p i) q b ∈ N i) ∧
      ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧
      (∀ i a, 0 < w i a i) ∧
      (∀ i, Topology.IsEmbedding (fun x => (loc i x, away i x))) ∧
      (∀ i, loc i 1 = 0) ∧
      (∀ i, Dense (away i '' {x : ↥(N i) | x.val ∈ H q})) ∧
      (∀ i n x, (conj i n x).val = (t n)⁻¹ * x.val * t n ∧
        away i (conj i n x) = away i x ∧
        ∀ a, loc i (conj i n x) a = ϖ ^ (∑ j, w i a j * n j) * loc i x a) ∧
      (∀ z : Z q, ∃ C : Set G, IsCompact C ∧
        ∀ y, deg q y = z → ∃ n, ∃ x ∈ C, y = cl q (t n * x))) →

      let C := fun q (f : X → ℂ) (y : Y q) =>
        ∫ t, f (cl ⊤ (u q ⊤ t * y.out)) ∂(μ q ⊤)
      (∀ f, fixed f →
        (∀ q, ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Z q) →* ℂˣ)),
          ∀ a : Fin b → Z q,
            (List.ofFn (fun i => tr q (a i) -
              (χ i (Multiplicative.ofAdd (a i)) : ℂ) • (1 : Module.End ℂ (Y q → ℂ)))).prod
              (C q (fun x : X => f x.out)) = 0) → f ∈ Aut) →
      (∃ A : Finset (X →₀ ℂ), ∀ z : X →₀ ℂ, ∃ p : (X →₀ ℂ) → MvPolynomial S ℂ,
        z = ∑ a ∈ A, (MvPolynomial.rename (fun j => place (rev j)) (p a)) • a) ∧
      Module.Finite (MvPolynomial I ℂ) (X →₀ ℂ) ∧
      (∀ f, fixed f → (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧ f ∈ D ∧
        ∀ i, ∀ h ∈ D, op i h ∈ D) → f ∈ Aut)
) := by
  classical
  intro G Q I _ _ _ _ _ _ _ H J r Z Y cl hJ D _ _ _ _ _ μ _ u deg hcont hid hchange hprod hdeg
    S place rev n g hrev ns gs hperm hinv B _ ν proj π right cell hproj hr hcell
    X δ w σ Aut fixed op _ _ hσ hδ R T W _ _ _ _ _ _ _ _ _ _ _ inc ρ L shift tr act T₁
    hinc hshift htr hT cusp hcus hred C hcrit
  obtain ⟨row, ker, he, hidrow, _, hdegrow, htrans, hconv, hint, hpos, hbal⟩ :=
    BridgeV1CompactConstantTermsAndQuotientVolumes G Q S H J Z hJ D μ u deg hcont hid
      hchange hprod hdeg ns gs rev hperm hinv B ν proj π right hproj hr hcell
  let F := fun p q (f : Y q → ℂ) (x : Y p) => Finsupp.linearCombination ℂ f (row p q x)
  let P := fun q (f : Y q → ℂ) => ∀ p, p < q → F p q f = 0
  have hp (q) (f : Y q → ℂ) : P q f ↔ cusp q f := by
    constructor
    · intro hh p h a
      rw [← he p q h.le a f]
      exact congrFun (hh p h) (cl p a)
    · intro hh p h
      funext x
      have hx := he p q h.le x.out f
      exact (congrArg (F p q f) (DoubleCoset.out_eq' x).symm).trans (hx.trans (hh p h x.out))
  have heq (q) (f : X → ℂ) : F q ⊤ f = C q f := by
    funext y
    have hh := he q ⊤ le_top y.out f
    exact (congrArg (F q ⊤ f) (DoubleCoset.out_eq' y).symm).trans hh
  have hk (q) (j : S) (f : Y q → ℂ) :
      T₁ q j f = fun x => Finsupp.linearCombination ℂ f (ker q j x) := by
    funext x
    have hh := (hT q j f x.out).trans (hconv q j f x.out).symm
    erw [show cl q x.out = x from DoubleCoset.out_eq' x] at hh
    change T₁ q j f x = Finsupp.linearCombination ℂ f (ker q j (cl q x.out)) at hh
    rwa [show cl q x.out = x from DoubleCoset.out_eq' x] at hh
  refine constantTermFiniteGeneration G I (H ⊤) J σ Aut n g w hσ hδ S place rev Q r Y R T W inc ρ L
    deg shift (fun q => row q ⊤) (fun p q _ => row p q) (fun q y => (ν q (cell q y)).toReal) ker hinc hshift htr
    (fun q a f hf => (hp q _).mpr (hcus q a f ((hp q f).mp hf))) hrev
    (fun x => ⟨x, hidrow ⊤ x⟩) (fun p q h => htrans p q h) hdegrow ?_ hpos
    (fun q j f y => congrFun (hk q j f) y) hbal ?_ ?_ ?_
  · intro q a
    obtain ⟨k,t,p,N,F,hF,ϖ,m,wt,B₀,hg,ht,hgT,away,loc,conj,hh,hN,hϖ,hn,hw,hemb,hl,hd,hc,hcov⟩ := hred q
    obtain ⟨s,hs⟩ := siegelIntegralSupport G Q H J Z hJ D μ u deg hcont q k t p N F ϖ m wt B₀
      away loc conj hh hN hϖ hn hw hemb hl hd hc hcov a
    exact ⟨s, fun f hf => hs f ((hp q f).mp hf)⟩
  · intro q j f
    have hx : (fun x : X => ∑ l, w (place j) l * f (cl ⊤ (x.out * g (place j) l))) = T₁ ⊤ j f := by
      funext x
      have hh := hT ⊤ j f x.out
      erw [show cl ⊤ x.out = x from DoubleCoset.out_eq' x] at hh
      simpa only [w, one_mul] using hh.symm
    exact (congrArg (F q ⊤) (hx.trans (hk ⊤ j f))).trans
      ((hint q ⊤ le_top j f).trans (hk q j (F q ⊤ f)).symm)
  · intro p q h j f
    exact (congrArg (F p q) (hk q j f)).trans
      ((hint p q h.le j f).trans (hk p j (F p q f)).symm)
  · intro f hf ha
    apply hcrit f hf
    intro q
    have hh : C q (fun x : X => f x.out) = F q ⊤ (fun x : X => f x.out) := (heq q (fun x : X => f x.out)).symm
    rw [hh]
    exact ha q
#print axioms integralFiniteGeneration
end V1Assembly
