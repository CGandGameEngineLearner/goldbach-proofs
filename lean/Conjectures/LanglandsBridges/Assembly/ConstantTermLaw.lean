import Conjectures.LanglandsBridges.Assembly.EigenExponents
open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500

def ConstantTermLaw (G : Type) [Group G] [TopologicalSpace G] (Γ J : Subgroup G)
    (S : Type) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G) (rev : S → S) (f : G → ℂ) (c : S → ℂ) : Prop := by
  classical
  exact
    ∀ (Q : Type) (_ : PartialOrder Q) (_ : OrderTop Q) (_ : Finite Q) (H : Q → Subgroup G) (r : Q → ℕ),
      H ⊤ = Γ →
      let Z := fun q : Q => Fin (r q) → ℤ
      let Y := fun q => DoubleCoset.Quotient (H q : Set G) (J : Set G)
      let cl := fun q => DoubleCoset.mk (H q) J
      ∀ (D : Q → Q → Type) (_ : ∀ p q, TopologicalSpace (D p q))
        (_ : ∀ p q, CompactSpace (D p q)) (_ : ∀ p q, MeasurableSpace (D p q))
        (_ : ∀ p q, BorelSpace (D p q)) (_ : ∀ p q, SecondCountableTopology (D p q))
        (μ : ∀ p q, MeasureTheory.Measure (D p q))
        (_ : ∀ p q, MeasureTheory.IsProbabilityMeasure (μ p q))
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
      Function.Involutive rev →
      (∀ i, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (ns i)), ∀ j, (gs i (e j))⁻¹*k*gs i j ∈ J) →
      (∀ i, ∃ e : Fin (ns i) ≃ Fin (ns (rev i)), ∀ j, ∃ a : ↥J, ∃ b : ↥J,
        (gs i j)⁻¹ = a.val * gs (rev i) (e j) * b.val) →
      ∀ (B : Q → Type) (_ : ∀ q, MeasurableSpace (B q))
        (ν : ∀ q, MeasureTheory.Measure (B q))
        (proj : ∀ q, G → B q) (π : ∀ q, B q → Y q) (right : ∀ q, G → B q → B q),
      let cell := fun q y => {b : B q | π q b = y}
      (∀ q, Function.Surjective (proj q) ∧ ∀ x, π q (proj q x) = cl q x) →
      (∀ q a, MeasureTheory.MeasurePreserving (right q a) (ν q) (ν q) ∧
        ∀ x, right q a (proj q x) = proj q (x*a)) →
      (∀ q y, MeasurableSet (cell q y) ∧ 0 < ν q (cell q y) ∧ ν q (cell q y) ≠ ⊤) →
      ∀ (R T W : Q → Type) (_ : ∀ q, CommRing (R q)) (_ : ∀ q, CommRing (T q))
        (_ : ∀ q, Group (W q)) (_ : ∀ q, Finite (W q)) (_ : ∀ q, MulSemiringAction (W q) (T q))
        (_ : ∀ q, Algebra ℂ (R q)) (_ : ∀ q, Algebra (MvPolynomial S ℂ) (R q))
        (_ : ∀ q, IsScalarTower ℂ (MvPolynomial S ℂ) (R q))
        (_ : ∀ q, Algebra (MvPolynomial S ℂ) (T q))
        (_ : ∀ q, SMulCommClass (W q) (MvPolynomial S ℂ) (T q))
        (_ : ∀ q, Algebra.IsInvariant (MvPolynomial S ℂ) (T q) (W q))
        (inc : ∀ q, R q →ₐ[MvPolynomial S ℂ] T q)
        (ρ : ∀ q, R q →ₐ[ℂ] Module.End ℂ (Y q → ℂ))
        (L : ∀ q, Multiplicative (Z q) →* R q),
      let tr := fun q a => ρ q (L q (Multiplicative.ofAdd a))
      let act := fun q p => ρ q (algebraMap (MvPolynomial S ℂ) (R q) p)
      let T₁ := fun q j => act q (MvPolynomial.X j)
      (∀ q, Function.Injective (inc q)) →

      (∀ q j f a, T₁ q j f (cl q a) = ∑ l, f (cl q (a * gs j l))) →
      ∀ q,
        let C := fun y : Y q => ∫ t, f (u q ⊤ t * y.out) ∂(μ q ⊤)
        (∀ a, C (cl q a) = ∫ t, f (u q ⊤ t * a) ∂(μ q ⊤)) ∧
        (∀ j, T₁ q j C = c j • C) ∧
        ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Z q) →* ℂˣ)),
          ∀ a : Fin b → Z q,
            (List.ofFn (fun i => tr q (a i) -
              (χ i (Multiplicative.ofAdd (a i)) : ℂ) • (1 : Module.End ℂ (Y q → ℂ)))).prod C = 0

theorem constantTermLaw {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (Γ J : Subgroup G) (hJ : IsOpen (J : Set G))
    (S : Type) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G) (rev : S → S)
    (f : G → ℂ) (c : S → ℂ)
    (hf : (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, rightTranslate G j f = f)
    (eig : ∀ j, (∑ l, rightTranslate G (gs j l) f) = c j • f) :
    ConstantTermLaw G Γ J S ns gs rev f c := by
  classical
  unfold ConstantTermLaw
  intro Q _ _ _ H r ht Z Y cl D _ _ _ _ _ μ _ u deg hcont hid hchange hprod hdeg
    _ hperm hinv B _ ν proj π right cell hproj hr hcell R T W _ _ _ _ _ _ _ _ _ _ _
    inc ρ L tr act T₁ hinc hT q C
  subst Γ
  obtain ⟨row, ker, he, hidrow, _, hdegrow, htrans, hconv, hint, hpos, hbal⟩ :=
    BridgeV1CompactConstantTermsAndQuotientVolumes G Q S H J Z hJ D μ u deg hcont hid
      hchange hprod hdeg ns gs rev hperm hinv B ν proj π right hproj hr hcell
  let F := fun p q (f : Y q → ℂ) (x : Y p) => Finsupp.linearCombination ℂ f (row p q x)
  have hk (q) (j : S) (f : Y q → ℂ) :
      T₁ q j f = fun x => Finsupp.linearCombination ℂ f (ker q j x) := by
    funext x
    have hh := (hT q j f x.out).trans (hconv q j f x.out).symm
    erw [show cl q x.out = x from DoubleCoset.out_eq' x] at hh
    change T₁ q j f x = Finsupp.linearCombination ℂ f (ker q j (cl q x.out)) at hh
    rwa [show cl q x.out = x from DoubleCoset.out_eq' x] at hh
  let f₀ : Y ⊤ → ℂ := fun x => f x.out
  have rep (a : G) : f₀ (cl ⊤ a) = f a := by
    obtain ⟨γ,hγ,j,hj,e⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' (cl ⊤ a)).symm
    change f (cl ⊤ a).out = _
    rw [e]
    exact (congrFun (hf.2 j hj) (γ*a)).trans (hf.1 γ hγ a)
  have ev (a : G) : F q ⊤ f₀ (cl q a) = ∫ t, f (u q ⊤ t * a) ∂(μ q ⊤) := by
    exact (he q ⊤ le_top a f₀).trans (by exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => rep _))
  have hc : C = F q ⊤ f₀ := by
    funext y
    have hh := ev y.out
    rw [show cl q y.out = y from DoubleCoset.out_eq' y] at hh
    exact hh.symm
  have e (j : S) : T₁ ⊤ j f₀ = c j • f₀ := by
    funext x
    have hh := hT ⊤ j f₀ x.out
    erw [show cl ⊤ x.out = x from DoubleCoset.out_eq' x] at hh
    rw [hh]
    simp only [rep]
    have hj := congrFun (eig j) x.out
    rw [Finset.sum_apply] at hj
    exact hj
  have ce (j : S) : T₁ q j C = c j • C := by
    rw [hc]
    have b : F q ⊤ (c j • f₀) = T₁ q j (F q ⊤ f₀) :=
      (congrArg (F q ⊤) ((e j).symm.trans (hk ⊤ j f₀))).trans
        ((hint q ⊤ le_top j f₀).trans (hk q j (F q ⊤ f₀)).symm)
    rw [← b]
    funext y
    simp [F,Finsupp.linearCombination_apply, Finsupp.sum,Finset.mul_sum,mul_left_comm]
  exact ⟨fun a => by rw [hc,ev],ce,eigenExponents (W:=W q) (inc q) (hinc q) (ρ q) (L q) C c ce⟩
#print axioms constantTermLaw
end V1Assembly
