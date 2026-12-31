import Conjectures.LanglandsBridges.Assembly.CentralTests
import Conjectures.LanglandsBridges.BridgeV1SiegelContractionUniformCuspSupport
namespace V1Assembly
open LiuAssembly LiuSynthesis MeasureTheory Conjectures.LanglandsBridges
set_option maxHeartbeats 6000000
variable {G D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G}

def SiegelCover (J Ξ : Subgroup G) (d : D → RadicalData Γ) : Prop := by
  classical
  exact
    let Y := DoubleCoset.Quotient (Γ : Set G) (J : Set G)
    let cl := DoubleCoset.mk Γ J
    ∃ (Z : Type) (deg : Y → Z) (s : Finset Z) (r : ℕ) (idx : Fin r → D)
      (t : (Fin r → ℕ) → G),
      let N := fun i => (d (idx i)).N
      (∀ x, ∃ z ∈ Ξ, deg (cl (z*x)) ∈ s) ∧
      (∀ i, NonarchimedeanGroup (N i)) ∧
      ∃ (F : Type) (_ : NormedField F) (ϖ : F) (m : Fin r → ℕ)
        (w : ∀ i, Fin (m i) → Fin r → ℕ)
        (B : Fin r → Type) (_ : ∀ i, Group (B i)) (_ : ∀ i, TopologicalSpace (B i))
        (_ : ∀ i, IsTopologicalGroup (B i))
        (away : ∀ i, ↥(N i) →* B i) (loc : ∀ i, ↥(N i) → (Fin (m i) → F))
        (conj : ∀ i, (Fin r → ℕ) → ↥(N i) → ↥(N i)),
      ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧
      (∀ i a, 0 < w i a i) ∧
      (∀ i, Topology.IsEmbedding (fun x => (loc i x, away i x))) ∧
      (∀ i, loc i 1 = 0) ∧
      (∀ i, Dense (away i '' {x : ↥(N i) | x.val ∈ Γ})) ∧
      (∀ i n x, (conj i n x).val = (t n)⁻¹ * x.val * t n ∧
        away i (conj i n x) = away i x ∧
        ∀ a, loc i (conj i n x) a = ϖ ^ (∑ j, w i a j * n j) * loc i x a) ∧
      (∀ z : Z, ∃ C : Set G, IsCompact C ∧
        ∀ y, deg y = z → ∃ n, ∃ x ∈ C, y = cl (t n * x))

theorem siegelSupport [T2Space G] [DiscreteTopology Γ]
    (J Ξ : Subgroup G) (d : D → RadicalData Γ) (ho : IsOpen (J : Set G))
    (f : G → ℂ) (hf : f ∈ smoothQuotient Γ) (fix : ∀ j ∈ J, rightTranslate G j f = f)
    (central : ∀ z ∈ Ξ, ∀ x, f x ≠ 0 → f (z*x) ≠ 0)
    (zero : ∀ i, (d i).average J ho f = 0) (cover : SiegelCover J Ξ d) :
    ∃ B : Finset G, ∀ x, f x ≠ 0 → ∃ t : ↥(Γ ⊔ Ξ), ∃ y ∈ B, ∃ j ∈ J, x = t.val*y*j := by
  classical
  obtain ⟨Z,deg,s,r,idx,t,norm,na,F,ff,ϖ,m,w,B,bg,bt,btop,away,loc,conj,hϖ,lt,
    wt,emb,unit,dense,act,cov⟩ := cover
  let Y := DoubleCoset.Quotient (Γ : Set G) (J : Set G)
  let cl := DoubleCoset.mk Γ J
  let N := fun i => (d (idx i)).N
  let h : Y → ℂ := fun y => f y.out
  have rep (x) : h (cl x) = f x := by
    have e : cl x = cl (cl x).out := (Quotient.out_eq _).symm
    obtain ⟨a,ha,b,hb,eq⟩ := DoubleCoset.eq.mp e
    unfold h
    rw [eq,show f (a*x*b) = f (a*x) from congrFun (fix b hb) _,hf.1 a ha]
  have lc : f ∈ locallyConstantQuotient Γ := by
    refine ⟨hf.1,?_⟩
    have hh := hf.2.comp (fun z => z 1)
    exact (show (fun a => rightTranslate G a f 1) = f from
      funext fun a => congrArg f (one_mul a)) ▸ hh
  have domain (i : Fin r) : ∃ (T : Type) (_ : MeasurableSpace T)
      (μ : Measure T) (_ : IsProbabilityMeasure μ) (u : T → ↥(N i)),
      IsCompact (Set.range u) ∧ ∀ g, (∫ a, h (cl ((u a).val*g)) ∂μ) = 0 := by
    let : MeasurableSpace (N i) := borel _
    have : NonarchimedeanGroup (d (idx i)).N := na i
    obtain ⟨E,_,μ,_,cp,_,_,_,_,prob,_,_,avg⟩ := (d (idx i)).compactPeriod
    refine ⟨E,inferInstance,μ,prob,Subtype.val,by simpa using cp,?_⟩
    intro g
    simp only [rep]
    rw [avg J ho f lc (fun k hk x => congrFun (fix k hk) x) g,zero]
    rfl
  choose T meas μ prob u hu using domain
  obtain ⟨_,bound⟩ := BridgeV1SiegelContractionUniformCuspSupport G Z Γ J r t deg N
    F ϖ m w B away loc conj ho hϖ lt wt emb unit dense act cov T μ u (fun i => (hu i).1)
  choose A hA using bound
  refine ⟨(s.biUnion A).image Quotient.out,?_⟩
  intro x hx
  obtain ⟨z,hz,hs⟩ := norm x
  let y := cl (z*x)
  have hy : y ∈ s.biUnion A := Finset.mem_biUnion.mpr ⟨deg y,hs,
    hA _ h (fun i => funext (hu i).2) y rfl (by rw [show y = cl (z*x) from rfl,rep];exact central z hz x hx)⟩
  have eq : cl y.out = cl (z*x) := Quotient.out_eq _
  obtain ⟨a,ha,b,hb,e⟩ := DoubleCoset.eq.mp eq
  have h₁ : z ∈ Γ ⊔ Ξ := (show Ξ ≤ Γ ⊔ Ξ from le_sup_right) hz
  have h₂ : a ∈ Γ ⊔ Ξ := (show Γ ≤ Γ ⊔ Ξ from le_sup_left) ha
  refine ⟨⟨z⁻¹*a,(Γ ⊔ Ξ).mul_mem ((Γ ⊔ Ξ).inv_mem h₁) h₂⟩,y.out,
    Finset.mem_image.mpr ⟨y,hy,rfl⟩,b,hb,?_⟩
  change x = z⁻¹*a*y.out*b
  rw [mul_assoc (z⁻¹*a),mul_assoc,← mul_assoc a,← e,inv_mul_cancel_left]
variable {W I : Type} [AddCommGroup W] [Module ℂ W]
def SiegelLift (Γ J : Subgroup G) (n : I → ℕ) (p : ∀ i, Fin (n i) → G) (c : I → ℂ)
    (f : G → ℂ) (V : Submodule ℂ (G → ℂ))
    (π : Representation ℂ G W) (q : V →ₗ[ℂ] W) (v : W) : Prop :=
  ∀ (D : Type) (d : D → RadicalData Γ) (ho : IsOpen (J : Set G)),
    (∀ i, (d i).average J ho f = 0) →
    ∀ [LocallyCompactSpace G] [SecondCountableTopology G], TwoSidedHaar G →
    ∀ (Λ : Type) [Group Λ] [TopologicalSpace Λ] [DiscreteTopology Λ]
      (deg : G →* Λ) (χ : Λ →* ℂˣ) (S : Set G),
    let Ξ := Subgroup.closure S
    Continuous deg → Γ ≤ deg.ker → Ξ ≤ Subgroup.center G →
    (∀ z ∈ Ξ, deg z = 1 → z = 1) →
    CentralTests S J n p c (χ.comp deg) →
    SiegelCover J Ξ d →
    ∃ s : W →ₗ[ℂ] V,
      (∀ w, q (s w) = w) ∧
      (∀ g w, (s (π g w)).val = rightTranslate G g (s w).val) ∧
      let A := LinearMap.range (V.subtype.comp s)
      A ≤ periodKernel (fun i => (d i).period) ∧
      (∀ h ∈ A, ∀ g, rightTranslate G g h ∈ A) ∧
      (∀ h ∈ A, h ≠ 0 → Submodule.span ℂ (Set.range fun g => rightTranslate G g h) = A) ∧
      (s v).val ≠ 0 ∧ (∀ j ∈ J, rightTranslate G j (s v).val = (s v).val) ∧
      (∀ i, ∑ j, rightTranslate G (p i j) (s v).val = c i • (s v).val)


theorem siegelLift [T2Space G] [DiscreteTopology Γ]
    (J : Subgroup G) (n : I → ℕ) (p : ∀ i, Fin (n i) → G) (c : I → ℂ)
    (f : G → ℂ) (V : Submodule ℂ (G → ℂ))
    (π : Representation ℂ G W) (q : V →ₗ[ℂ] W) (v : W)
    (hf : f ∈ smoothQuotient Γ) (fix : ∀ j ∈ J, rightTranslate G j f = f)
    (eig : ∀ i, ∑ a, rightTranslate G (p i a) f = c i • f)
    (lift : ArithmeticLift Γ J n p c f V π q v) :
    SiegelLift Γ J n p c f V π q v := by
  unfold SiegelLift
  intro E d ho vanish _ _ haar Λ _ _ _ deg χ S Ξ hd hr hc hi test cover
  apply lift E d ho vanish haar Λ deg χ S hd hr hc hi test
  refine siegelSupport J Ξ d ho f hf fix ?_ vanish cover
  intro z hz x hx
  obtain ⟨u,_,e⟩ := centralTests S J n p c _ f fix eig hc test z hz
  rw [e]
  exact mul_ne_zero u.ne_zero hx
#print axioms siegelLift
#print axioms siegelSupport
end V1Assembly
