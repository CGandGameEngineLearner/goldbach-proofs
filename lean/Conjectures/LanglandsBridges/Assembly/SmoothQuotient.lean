import Conjectures.LanglandsBridges.Assembly.CanonicalRealization
namespace V1Assembly
set_option maxHeartbeats 6500000
set_option maxRecDepth 6500

noncomputable def smoothQuotient {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G) :
    Submodule ℂ (G → ℂ) where
  carrier := {f | (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ IsLocallyConstant (fun a => rightTranslate G a f)}
  zero_mem' := ⟨fun _ _ _ => rfl, IsLocallyConstant.const (0 : G → ℂ)⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨fun γ h a => ?_, hf'.add hg'⟩
    simp only [Pi.add_apply,hf γ h,hg γ h]
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    refine ⟨fun γ h a => ?_, hf'.comp (fun z => c • z)⟩
    simp only [Pi.smul_apply,hf γ h]

theorem smoothAction {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (f : G → ℂ) (hf : f ∈ smoothQuotient Γ) :
    (∀ a, rightTranslate G a f ∈ smoothQuotient Γ) ∧
    IsLocallyConstant (fun a => rightTranslate G a f) := by
  refine ⟨fun a => ⟨?_,?_⟩,hf.2⟩
  · intro γ h x
    change f (γ*x*a) = f (x*a)
    rw [mul_assoc,hf.1 γ h]
  · simp only [← mul_apply_eq_comp, ← map_mul]
    exact hf.2.comp_continuous (continuous_id.mul (continuous_const (y:=a)))

def GeometricLevel (G : Type) [Group G] [TopologicalSpace G] (Γ J : Subgroup G)
    (S : Type) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G) (rev : S → S) : Prop := by
  classical
  exact
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : OrderTop Q) (_ : Finite Q) (H : Q → Subgroup G) (r : Q → ℕ),
      H ⊤ = Γ ∧
      let Z := fun q : Q => Fin (r q) → ℤ
      let Y := fun q => DoubleCoset.Quotient (H q : Set G) (J : Set G)
      let cl := fun q => DoubleCoset.mk (H q) J
      ∃ (D : Q → Q → Type) (_ : ∀ p q, TopologicalSpace (D p q))
        (_ : ∀ p q, CompactSpace (D p q)) (_ : ∀ p q, MeasurableSpace (D p q))
        (_ : ∀ p q, BorelSpace (D p q)) (_ : ∀ p q, SecondCountableTopology (D p q))
        (μ : ∀ p q, MeasureTheory.Measure (D p q))
        (_ : ∀ p q, MeasureTheory.IsProbabilityMeasure (μ p q))
        (u : ∀ p q, D p q → G) (deg : ∀ q, Y q → Z q),
      (∀ p q, p ≤ q → Continuous (u p q)) ∧
      (∀ q t, u q q t ∈ H q) ∧
      (∀ p q, p ≤ q → ∀ γ ∈ H p, ∃ k : D p q → D p q,
        MeasureTheory.MeasurePreserving k (μ p q) (μ p q) ∧
        ∀ t, u p q t * γ * (u p q (k t))⁻¹ ∈ H q) ∧
      (∀ p q, p < q → ∃ k : D p q × D q ⊤ → D p ⊤,
        MeasureTheory.MeasurePreserving k ((μ p q).prod (μ q ⊤)) (μ p ⊤) ∧
        ∀ t s, u q ⊤ s * u p q t * (u p ⊤ (k (t,s)))⁻¹ ∈ H ⊤) ∧
      (∀ p q, p < q → ∀ t a, deg q (cl q (u p q t * a)) = deg q (cl q a)) ∧
      Function.Involutive rev ∧
      (∀ i, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (ns i)), ∀ j, (gs i (e j))⁻¹*k*gs i j ∈ J) ∧
      (∀ i, ∃ e : Fin (ns i) ≃ Fin (ns (rev i)), ∀ j, ∃ a : ↥J, ∃ b : ↥J,
        (gs i j)⁻¹ = a.val * gs (rev i) (e j) * b.val) ∧
      ∃ (B : Q → Type) (_ : ∀ q, MeasurableSpace (B q))
        (ν : ∀ q, MeasureTheory.Measure (B q))
        (proj : ∀ q, G → B q) (π : ∀ q, B q → Y q) (right : ∀ q, G → B q → B q),
      let cell := fun q y => {b : B q | π q b = y}
      (∀ q, Function.Surjective (proj q) ∧ ∀ x, π q (proj q x) = cl q x) ∧
      (∀ q a, MeasureTheory.MeasurePreserving (right q a) (ν q) (ν q) ∧
        ∀ x, right q a (proj q x) = proj q (x*a)) ∧
      (∀ q y, MeasurableSet (cell q y) ∧ 0 < ν q (cell q y) ∧ ν q (cell q y) ≠ ⊤) ∧
      ∃ (R T W : Q → Type) (_ : ∀ q, CommRing (R q)) (_ : ∀ q, CommRing (T q))
        (_ : ∀ q, Group (W q)) (_ : ∀ q, Finite (W q)) (_ : ∀ q, MulSemiringAction (W q) (T q))
        (_ : ∀ q, Algebra ℂ (R q)) (_ : ∀ q, Algebra (MvPolynomial S ℂ) (R q))
        (_ : ∀ q, IsScalarTower ℂ (MvPolynomial S ℂ) (R q))
        (_ : ∀ q, Algebra (MvPolynomial S ℂ) (T q))
        (_ : ∀ q, SMulCommClass (W q) (MvPolynomial S ℂ) (T q))
        (_ : ∀ q, Algebra.IsInvariant (MvPolynomial S ℂ) (T q) (W q))
        (inc : ∀ q, R q →ₐ[MvPolynomial S ℂ] T q)
        (ρ : ∀ q, R q →ₐ[ℂ] Module.End ℂ (Y q → ℂ))
        (L : ∀ q, Multiplicative (Z q) →* R q)
        (shift : ∀ q, Z q → Y q → Y q),
      let tr := fun q a => ρ q (L q (Multiplicative.ofAdd a))
      let act := fun q p => ρ q (algebraMap (MvPolynomial S ℂ) (R q) p)
      let T₁ := fun q j => act q (MvPolynomial.X j)
      (∀ q, Function.Injective (inc q)) ∧
      (∀ q a y, deg q (shift q a y) = a + deg q y) ∧
      (∀ q a f y, Iff (tr q a f y = 0) (f (shift q a y) = 0)) ∧

      (∀ q j f a, T₁ q j f (cl q a) = ∑ l, f (cl q (a * gs j l))) ∧
      let cusp := fun q (f : Y q → ℂ) => ∀ p, p < q → ∀ a : G,
        (∫ t, f (cl q (u p q t * a)) ∂(μ p q)) = 0
      (∀ q a f, cusp q f → cusp q (tr q a f)) ∧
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
        ∀ y, deg q y = z → ∃ n, ∃ x ∈ C, y = cl q (t n * x)))

theorem smoothLevel {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ J : Subgroup G) (ho : IsOpen (J : Set G))
    (S : Type) (n : S → ℕ) (g : ∀ i, Fin (n i) → G) (rev : S → S)
    (data : GeometricLevel G Γ J S n g rev) :
    IntegralInput G Γ J (rightTranslate G) (smoothQuotient Γ) S n g rev := by
  classical
  unfold GeometricLevel at data
  obtain ⟨Q, _, _, _, H, r, htop, D, _, _, _, _, _, μ, _, u, deg, hcont, hid, hchange,
    hprod, hdeg, hrev, hperm, hinv, B, _, ν, proj, π, right, hproj, hr, hcell,
    R, T, W, _, _, _, _, _, _, _, _, _, _, _, inc, ρ, L, shift, hinc, hshift, htr, hT,
    hcus, hred⟩ := data
  subst Γ
  unfold IntegralInput
  refine ⟨Q, inferInstance, inferInstance, inferInstance, H, r, rfl, D,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance, μ, inferInstance,
    u, deg, hcont, hid, hchange,hprod,hdeg,hrev,hperm,hinv,B,inferInstance,ν,proj,π,right,
    hproj,hr,hcell,R,T,W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inc,ρ,L,shift,hinc,hshift,htr,hT,hcus,hred,?_⟩
  intro C f hf _
  refine ⟨hf.1,(IsLocallyConstant.iff_exists_open _).mpr fun x => ?_⟩
  refine ⟨(fun y => x⁻¹*y) ⁻¹' (J : Set G), ho.preimage (continuous_const.mul continuous_id),
    show x⁻¹*x ∈ J by simp, ?_⟩
  intro y hy
  have he := hf.2 (x⁻¹*y) hy
  calc
    rightTranslate G y f = rightTranslate G (x*(x⁻¹*y)) f := by rw [mul_inv_cancel_left]
    _ = rightTranslate G x f := by rw [map_mul,mul_apply_eq_comp,he]
#print axioms smoothLevel
end V1Assembly
