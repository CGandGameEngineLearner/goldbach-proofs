import Conjectures.LanglandsBridges.Assembly.SourceSocleLink
import Conjectures.LanglandsBridges.V3SourceFirstPeriodCuspidalLift
import Conjectures.LanglandsBridges.V3SourceDegreeSlicesFixedCharacterSemisimplicity

/-! liuxiv:2612.0205v3 Proposition 2.4, Step 2. A single index of the first
period is selected before the compact level or distinguished vector. No
constant-term expansion, choice of projected function or semisimplicity
conclusion is supplied to the main theorem. -/
open MeasureTheory Conjectures.LanglandsBridges
namespace LiuSynthesis
noncomputable section
set_option maxHeartbeats 5600000
set_option maxRecDepth 6500

/-- Raw geometric and support inputs of the fixed-central-character theorem
restricted to the span of translates of the selected period slices. -/
def DegreeSliceGeometry {M : Type} [Group M] [TopologicalSpace M]
    (C : Submodule ℂ (M → ℂ)) : Prop :=
  ∃ (A Y : Type) (_ : CommGroup A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
    (Γ Δ : Subgroup M) (d : M →* A) (p : M → Y) (R : M → Y → Y)
    (μ : MeasureTheory.Measure Y) (_ : MeasureTheory.IsFiniteMeasureOnCompacts μ)
    (_ : MeasureTheory.Measure.IsOpenPosMeasure μ),
    let Z := Subgroup.center M
    let fix := fun (K : Subgroup M) (f : M → ℂ) => ∀ a ∈ K, SourceProjection.sh a f = f
    Δ = Γ ⊔ Z ∧ Γ ≤ d.ker ∧ Continuous d ∧
    (∃ D : Finset A, ∀ m, ∃ z : ↥Z, d (z.val * m) ∈ D) ∧
    Topology.IsQuotientMap p ∧ (∀ x y, p x = p y ↔ x*y⁻¹ ∈ Δ) ∧
    (∀ a, MeasureTheory.MeasurePreserving (R a) μ μ) ∧ (∀ a x, R a (p x) = p (x*a)) ∧
    (∀ f ∈ C, ∀ γ ∈ Γ, ∀ m, f (γ*m) = f m) ∧
    (∀ f ∈ C, ∃ K : Subgroup M, IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ fix K f) ∧
    (∀ K : Subgroup M, IsOpen (K : Set M) → IsCompact (K : Set M) → ∀ a : A,
      ∃ S : Set M, IsCompact S ∧ ∀ f ∈ C, fix K f → ∀ m, d m = a → f m ≠ 0 →
        ∃ γ ∈ Γ, ∃ s ∈ S, m = γ*s) ∧
    (∃ S : Set M, IsCompact S ∧ ∀ z : ↥Z, d z.val = 1 → ∃ γ ∈ Γ, ∃ s ∈ S, z.val = γ*s)

theorem DegreeSliceGeometry.spanned {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    {C : Submodule ℂ (M → ℂ)} (geo : DegreeSliceGeometry C) (stableC : SourceProjection.stable C)
    (χ : ↥(Subgroup.center M) →* ℂˣ) (V : Submodule ℂ (M → ℂ)) (le : V ≤ C)
    (st : SourceProjection.stable V)
    (sc : ∀ z : ↥(Subgroup.center M), ∀ u ∈ V, SourceProjection.sh z.val u = (χ z : ℂ) • u) :
    V = Submodule.span ℂ {u | ∃ T : Submodule ℂ (M → ℂ), T ≤ V ∧ SourceProjection.simple T ∧ u ∈ T} := by
  obtain ⟨A,Y,_,_,_,_,_,_,_,Γ,Δ,d,p,R,μ,_,_,hΔ,hΓ,hd,hD,hp,he,hm,hr,hi,hs,ht,hz⟩ := geo
  exact (V3SourceDegreeSlicesFixedCharacterSemisimplicity M A Y Γ Δ d p R μ C hΔ hΓ hd hD hp
    he hm hr stableC hi hs ht hz χ V le st sc).2.2

/-- The normalization on the full twisted span is exactly the inverse modulus
used for the period integrals; no passage to an unproved cusp subspace. -/
theorem twistSliceSpan {M G : Type} [Group M] (h : M → ℂ) (δ : M →* ℂˣ)
    (hδ : ∀ m, (δ m : ℂ) = Complex.exp (h m)) (cut : G → M → ℂ)
    (C : Submodule ℂ (M → ℂ)) (incl : Submodule.span ℂ (Set.range cut) ≤ C)
    (cusp : (M → ℂ) → Prop) (raw : ∀ u ∈ C, cusp (fun m => (δ m : ℂ)⁻¹ * u m)) :
    ∀ u ∈ Submodule.span ℂ (Set.range fun g m => Complex.exp (-(h m)) * cut g m), cusp u := by
  let L : (M → ℂ) →ₗ[ℂ] (M → ℂ) := {
    toFun := fun u m => (δ m : ℂ)⁻¹ * u m
    map_add' := by intro u v; funext m; simp [mul_add]
    map_smul' := by intro a u; funext m; simp [mul_left_comm] }
  have sub : Submodule.span ℂ (Set.range fun g m => Complex.exp (-(h m)) * cut g m) ≤ C.map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    refine ⟨cut g,incl (Submodule.subset_span ⟨g,rfl⟩),?_⟩
    funext m
    change (δ m : ℂ)⁻¹ * cut g m = _
    simp [hδ,Complex.exp_neg]
  intro u hu
  obtain ⟨w,hw,rfl⟩ := sub hu
  exact raw w hw

/-- Assemble the two integral and degree-slice inputs with the two source
socle theorems. The remaining center finiteness is a separate automorphic
input, not inferred merely from a compact bound at each fixed degree. -/
theorem firstPeriodSourceAllPlaces : (by
  classical
  exact
    ∀ (I : Type) (A : I → Type) [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
      [∀ i, IsTopologicalGroup (A i)] (J₀ : ∀ i, Subgroup (A i)) [DecidableEq I]
      [Fact (∀ i, IsOpen (J₀ i : Set (A i)))]
      (X : Type) [AddCommGroup X] [Module ℂ X] [Nontrivial X],
    let G := Adeles A J₀
    ∀ (Γ : Subgroup G) (V : Submodule ℂ (G → ℂ)) (π : Representation ℂ G X)
      (q : V →ₗ[ℂ] X) (n : ℕ) (N : Fin n → Subgroup G)
      (M D : Fin n → Type) [∀ i, Group (M i)] (ι : ∀ i, M i →* G)
      [∀ i, TopologicalSpace (D i)] [∀ i, CompactSpace (D i)] [∀ i, SecondCountableTopology (D i)]
      [∀ i, MeasurableSpace (D i)] [∀ i, BorelSpace (D i)]
      (μ : ∀ i, MeasureTheory.Measure (D i)) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
      (u : ∀ i, D i → G) (J : Fin n → Type) (B : ∀ i, J i → Type)
      [∀ i l, TopologicalSpace (B i l)] [∀ i l, CompactSpace (B i l)]
      [∀ i l, SecondCountableTopology (B i l)] [∀ i l, MeasurableSpace (B i l)]
      [∀ i l, BorelSpace (B i l)]
      (ν : ∀ i l, MeasureTheory.Measure (B i l)) [∀ i l, MeasureTheory.IsProbabilityMeasure (ν i l)]
      (v : ∀ i l, B i l → M i) (δ : ∀ i, M i →* ℂˣ)
      [∀ i, TopologicalSpace (M i)] [∀ i, IsTopologicalGroup (M i)]
      (P : Fin n → Subgroup G) (m : ∀ i, P i →* M i) (h : ∀ i, M i → ℂ) (Ω : Fin n → Set G),
    (∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
      ∃ W : Submodule ℂ X, FiniteDimensional ℂ W ∧ ∀ x, x ∈ W ↔ ∀ a ∈ L, π a x = x) →
    (∀ i, IsCompact (J₀ i : Set (A i))) →
    (∀ i, IsClosed (P i : Set G) ∧ Continuous (ι i) ∧ Continuous (m i) ∧
      (∀ b, ∃ p : P i, p.val = ι i b ∧ m i p = b) ∧
      Continuous (h i) ∧ IsLocallyConstant (h i) ∧ (∀ b c, h i (b*c) = h i b + h i c) ∧
      (∀ b, (δ i b : ℂ) = Complex.exp (h i b)) ∧
      (∀ p : P i, ∃ a ∈ N i, p.val = a * ι i (m i p)) ∧ IsCompact (Ω i) ∧
      (∀ g, ∃ p ∈ P i, ∃ c ∈ Ω i, g = p*c) ∧
      (∀ b, ∀ a ∈ N i, ι i b * a * (ι i b)⁻¹ ∈ N i)) →
    let R := fun (a : G) (f : G → ℂ) (g : G) => f (g*a)
    let ct := fun (i : Fin n) (f : G → ℂ) (g : G) => ∫ d, f (u i d * g) ∂(μ i)
    let low := fun i (f : G → ℂ) => ∀ j, j < i → ct j f = 0
    let cut := fun i (f : G → ℂ) g (m : M i) => f (ι i m * g)
    let norm := fun i (f : M i → ℂ) m => (δ i m : ℂ)⁻¹ * f m
    let cusp := fun i (f : M i → ℂ) => ∀ l m,
      MeasureTheory.Integrable (fun t => f (v i l t * m)) (ν i l) ∧
      (∫ t, f (v i l t * m) ∂(ν i l)) = 0
    Function.Surjective q →
    (∀ a (f : V), ∃ h : V, h.val = R a f.val ∧ q h = π a (q f)) →
    (∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a y)) = ⊤) →
    (∀ f : V, Continuous f.val ∧ (∀ γ ∈ Γ, ∀ g, f.val (γ*g) = f.val g) ∧
      ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ a ∈ K, R a f.val = f.val) →
    (∀ i, Continuous (u i)) → (∃ k, ∀ d, u k d ∈ Γ) →
    (∀ i, ∀ a ∈ N i, ∃ σ : D i → D i, MeasureTheory.MeasurePreserving σ (μ i) (μ i) ∧
      ∀ d, u i d * a * (u i (σ d))⁻¹ ∈ Γ) →
    (∀ i l, Continuous (fun t => ι i (v i l t)) ∧ (∀ t, δ i (v i l t) = 1) ∧
      ∃ j, j < i ∧ ∃ σ : D i × B i l → D j,
        MeasureTheory.MeasurePreserving σ ((μ i).prod (ν i l)) (μ j) ∧
        ∀ d t, u i d * ι i (v i l t) * (u j (σ (d,t)))⁻¹ ∈ Γ) →
    (∀ i (f : V), low i f.val → ct i f.val ≠ 0 →
      let C := Submodule.span ℂ (Set.range (cut i (ct i f.val)))
      DegreeSliceGeometry C ∧ ∀ w ∈ C, FiniteDimensional ℂ (Submodule.span ℂ
        (Set.range fun z : ↥(Subgroup.center (M i)) => SourceProjection.sh z.val w))) →
    ∃ i, (∀ f : V, low i f.val → ct i f.val = 0 → q f = 0) ∧
      ∀ (x : X) (H : Subgroup G), x ≠ 0 → IsCompact (H : Set G) → (∀ a ∈ H, π a x = x) →
      ∃ (f : V) (K : Subgroup G), q f = x ∧ low i f.val ∧ IsOpen (K : Set G) ∧ H ≤ K ∧
        (∀ a ∈ K, R a f.val = f.val) ∧
        let φ := ct i f.val
        let C := Submodule.span ℂ (Set.range (cut i φ))
        φ ≠ 0 ∧ (∀ w ∈ C, cusp i w ∧ cusp i (norm i w)) ∧
        ∃ (ψ : G → ℂ) (T : Submodule ℂ (M i → ℂ)) (χ : ↥(Subgroup.center (M i)) →* ℂˣ),
          T = Submodule.span ℂ (Set.range (cut i ψ)) ∧ T ≤ C ∧ SourceProjection.simple T ∧
          (∀ z : ↥(Subgroup.center (M i)), ∀ u ∈ T, SourceProjection.sh z.val u = (χ z : ℂ) • u) ∧
          SourceProjection.carries π x ψ ∧
          let twist := fun (u : M i → ℂ) (b : M i) => Complex.exp (-(h i b)) * u b
          let C₀ := Submodule.span ℂ (Set.range (fun g => twist (cut i ψ g)))
          let Y := Submodule.span ℂ (Set.range (fun a g => ψ (g*a)))
          (∀ u ∈ C₀, cusp i u) ∧
          ∃ (τ : Representation ℂ G Y) (σ : Representation ℂ (M i) C₀)
            (R₀ : Inducing τ (P i) (m i) σ) (proj : Y →ₗ[ℂ] X) (y : Y),
            y.val = ψ ∧ proj y = x ∧ Function.Surjective proj ∧
            (∀ a u, proj (τ a u) = π a (proj u)) ∧ Occurs τ π ∧
            (∀ u, IsLocallyConstant (fun a => τ a u)) ∧
            (∀ u, IsLocallyConstant (fun b => σ b u)) ∧ CyclicSimple σ ∧
            (∀ b, R₀.height b = h i (m i b)) ∧ (∀ u g, (R₀.ev u g).val = twist (cut i u.val g)) ∧
            (∀ b u, (σ b u).val = SourceProjection.sh b u.val) ∧
            ∀ U ⊆ sourcePlaces A J₀ π, LocalPK A J₀ (P i) U →
              ∃ (x₀ : X) (u : C₀), x₀ ≠ 0 ∧ u ≠ 0 ∧
                (∀ a ∈ level A J₀ U, π a x₀ = x₀) ∧
                (∀ p : P i, p.val ∈ level A J₀ U → σ (m i p) u = u) ∧
                R₀.MatchesSource π U x₀) := by
  classical
  intro I A _ _ _ J₀ _ _ X _ _ _ G Γ V π q n N M D _ ι _ _ _ _ _ μ _ u J B _ _ _ _ _ ν _ v δ
    _ _ P m h Ω adm hJ data R ct low cut norm cusp sur tr irr reg cu hk hn hv geos
  have smooth : ∀ w, IsLocallyConstant (fun a => π a w) := by
    intro w
    obtain ⟨f,rfl⟩ := sur w
    obtain ⟨_,_,L,op,fix⟩ := reg f
    have inv (a : G) (ha : a ∈ L) : π a (q f) = q f := by
      obtain ⟨y,hy,eq⟩ := tr a f
      have e : y = f := Subtype.ext (hy.trans (fix a ha))
      rw [← eq,e]
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro a
    refine ⟨{b : G | a⁻¹ * b ∈ L}, op.preimage (continuous_const.mul continuous_id),
      show a⁻¹ * a ∈ L by simp, ?_⟩
    intro b hb
    have e := congrArg (π a) (inv (a⁻¹ * b) hb)
    change π b (q f) = π a (q f)
    simpa only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] using e
  have occ : Occurs π π := by
    refine ⟨⟨⊤,fun _ _ _ => Submodule.mem_top,Submodule.subtype ⊤,
      fun x => ⟨⟨x,Submodule.mem_top⟩,rfl⟩,fun _ _ _ e => e⟩,smooth,adm⟩
  obtain ⟨i,kill,first⟩ := V3SourceFirstPeriodCuspidalLift G X Γ V π q n N M D ι μ u J B ν v δ
    sur tr irr reg cu hk hn hv
  refine ⟨i,kill,?_⟩
  intro x H hx hc fix
  obtain ⟨f,K,hf,lo,op,sub,hfix,nz,left,right,rel,cus⟩ := first x H hx hc fix
  let φ := ct i f.val
  let C := Submodule.span ℂ (Set.range (cut i φ))
  obtain ⟨geo,fin⟩ := geos i f lo nz
  obtain ⟨closed,inc,pr,sec,cont,lc,add,exp,split,cp,cover,normal⟩ := data i
  have stable : SourceProjection.stable C := SourceProjection.sl_stable (ι i) φ
  obtain ⟨ψ,T,χ,hT,le,simple,scalar,carry,model⟩ :=
    sourceSocleAllPlaces I A J₀ (M i) X (P i) (N i) K (ι i) (Ω i) (m i) (h i) C φ π x X π occ hJ
      closed inc pr sec cont lc add split cp op cover normal left (fun a ha g => congrFun (right a ha) g)
      stable (SourceProjection.ct_mem (ι i) φ) fin (geo.spanned stable) irr hx rel
  refine ⟨f,K,hf,lo,op,sub,hfix,nz,cus,ψ,T,χ,hT,le,simple,scalar,carry,?_,model⟩
  have incl : Submodule.span ℂ (Set.range (cut i ψ)) ≤ C := hT.symm.trans_le le
  exact twistSliceSpan (h i) (δ i) exp (cut i ψ) C incl (cusp i) (fun w hw => (cus w hw).2)

#print axioms DegreeSliceGeometry.spanned
#print axioms twistSliceSpan
#print axioms firstPeriodSourceAllPlaces
end
end LiuSynthesis
