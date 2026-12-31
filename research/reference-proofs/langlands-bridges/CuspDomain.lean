import Conjectures.LanglandsBridges.BridgeV1SiegelContractionUniformCuspSupport
import Conjectures.LanglandsBridges.BridgeV2CentralPeterssonPairing
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
set_option maxHeartbeats 3000000

def CoverFor (Δ : Subgroup G) (P : ∀ (Y : Type) [MeasurableSpace Y], Measure Y → (Y → G) → Prop) : Prop :=
  ∃ (r : ℕ) (t : (Fin r → ℕ) → G) (N : Fin r → Subgroup G)
    (F : Type) (_ : NormedField F) (ϖ : F) (m : Fin r → ℕ)
    (w : ∀ i, Fin (m i) → Fin r → ℕ)
    (B : Fin r → Type) (_ : ∀ i, Group (B i)) (_ : ∀ i, TopologicalSpace (B i))
    (_ : ∀ i, IsTopologicalGroup (B i))
    (away : ∀ i, ↥(N i) →* B i) (loc : ∀ i, ↥(N i) → (Fin (m i) → F))
    (conj : ∀ i, (Fin r → ℕ) → ↥(N i) → ↥(N i))
    (D : Fin r → Type) (_ : ∀ i, MeasurableSpace (D i))
    (μ : ∀ i, Measure (D i)) (_ : ∀ i, IsProbabilityMeasure (μ i))
    (u : ∀ i, D i → ↥(N i)),
    ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧ (∀ i a, 0 < w i a i) ∧
    (∀ i, Topology.IsEmbedding (fun x => (loc i x, away i x))) ∧
    (∀ i, loc i 1 = 0) ∧
    (∀ i, Dense (away i '' {x : ↥(N i) | x.val ∈ Δ})) ∧
    (∀ i n x, (conj i n x).val = (t n)⁻¹ * x.val * t n ∧
      away i (conj i n x) = away i x ∧
      ∀ a, loc i (conj i n x) a = ϖ ^ (∑ j, w i a j * n j) * loc i x a) ∧
    (∃ C : Set G, IsCompact C ∧ ∀ y, ∃ n, ∃ x ∈ C, ∃ a ∈ Δ, y = a*(t n * x)) ∧
    (∀ i, IsCompact (Set.range (u i))) ∧
    ∀ i, P (D i) (μ i) (fun a => (u i a).val)

def ZeroPeriod (f : G → ℂ) (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (u : Y → G) : Prop :=
  ∀ x, Integrable (fun a => f (u a*x)) μ ∧ (∫ a, f (u a*x) ∂μ) = 0

def CuspDomain (Δ : Subgroup G) (f : G → ℂ) : Prop := CoverFor Δ (ZeroPeriod f)

theorem CoverFor.toDomain {Δ : Subgroup G} {P : ∀ (Y : Type) [MeasurableSpace Y], Measure Y → (Y → G) → Prop}
    {f : G → ℂ} (c : CoverFor Δ P)
    (h : ∀ Y [MeasurableSpace Y] (μ : Measure Y) (u : Y → G), P Y μ u → ZeroPeriod f Y μ u) :
    CuspDomain Δ f := by
  obtain ⟨r,t,N,F,ff,a,m,w,B,bg,bt,bi,away,loc,conj,D,dm,μ,prob,u,ne,lt,wt,em,un,dn,act,cov,cp,v⟩ := c
  exact ⟨r,t,N,F,ff,a,m,w,B,bg,bt,bi,away,loc,conj,D,dm,μ,prob,u,ne,lt,wt,em,un,dn,act,cov,cp,fun i => h _ _ _ (v i)⟩

def orbit (f : G → ℂ) := Submodule.span ℂ (Set.range (fun g => fun x => f (x*g)))
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem orbitPeriods {f h : G → ℂ} (hy : h ∈ orbit f)
    {A : Type} [MeasurableSpace A] (μ : Measure A) (u : A → G)
    (hf : ∀ x, Integrable (fun a => f (u a*x)) μ ∧ (∫ a, f (u a*x) ∂μ) = 0) :
    ∀ x, Integrable (fun a => h (u a*x)) μ ∧ (∫ a, h (u a*x) ∂μ) = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,rfl⟩ := hy
    intro x
    simpa only [mul_assoc] using hf (x*g)
  | zero => simp
  | add y z _ _ h k =>
    intro x
    refine ⟨(h x).1.add (k x).1,?_⟩
    simp only [Pi.add_apply,integral_add (h x).1 (k x).1,(h x).2,(k x).2,add_zero]
  | smul c y _ h =>
    intro x
    refine ⟨(h x).1.const_mul c,?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,(h x).2,mul_zero]

theorem CuspDomain.uniform {Δ J : Subgroup G} {f : G → ℂ}
    (dom : CuspDomain Δ f) (ho : IsOpen (J : Set G))
    (left : ∀ a ∈ Δ, ∀ x, f (a*x) = f x) :
    ∃ B : Finset G, ∀ h ∈ orbit f, (∀ j ∈ J, ∀ x, h (x*j) = h x) →
      ∀ x, h x ≠ 0 → ∃ a ∈ Δ, ∃ b ∈ B, ∃ j ∈ J, x = a*b*j := by
  classical
  obtain ⟨r,t,N,F,_,ϖ,m,w,B,_,_,_,away,loc,conj,D,_,μ,_,u,ne,lt,wt,emb,unit,dense,act,cov,cp,van⟩ := dom
  obtain ⟨A,bound⟩ := (BridgeV1SiegelContractionUniformCuspSupport G Unit Δ J r t
    (fun _ => ()) N F ϖ m w B away loc conj ho ne lt wt emb unit dense act
    (fun _ => by
      obtain ⟨C,hc,h⟩ := cov
      refine ⟨C,hc,?_⟩
      intro y _
      obtain ⟨n,x,hx,a,ha,hy⟩ := h y.out
      refine ⟨n,x,hx,?_⟩
      have eq : DoubleCoset.mk Δ J y.out = y := Quotient.out_eq _
      rw [← eq]
      exact (DoubleCoset.eq.mpr ⟨a,ha,1,J.one_mem,by rw [mul_one];exact hy⟩).symm) D μ u cp).2 ()
  refine ⟨A.image Quotient.out,?_⟩
  intro h hh fix x hx
  have lh : ∀ a ∈ Δ, ∀ z, h (a*z) = h z := by
    clear hx fix
    induction hh using Submodule.span_induction with
    | mem y hy => obtain ⟨g,rfl⟩ := hy; intro a ha z; simp only [mul_assoc,left a ha]
    | zero => simp
    | add _ _ _ _ ih ik => intro a ha z; simp [ih a ha,ik a ha]
    | smul _ _ _ ih => intro a ha z; simp [ih a ha]
  let cl := DoubleCoset.mk Δ J
  have rep (z) : h (cl z).out = h z := by
    have e : cl z = cl (cl z).out := (Quotient.out_eq _).symm
    obtain ⟨a,ha,b,hb,eq⟩ := DoubleCoset.eq.mp e
    rw [eq,fix b hb,lh a ha]
  have mem : cl x ∈ A := by
    apply bound (fun y => h y.out) _ _ rfl (by rw [rep];exact hx)
    intro i
    funext g
    change (∫ a, h (cl ((u i a).val * g)).out ∂(μ i)) = 0
    simp only [rep]
    exact (orbitPeriods hh (μ i) (fun a => (u i a).val) (van i) g).2
  have eq : cl (cl x).out = cl x := Quotient.out_eq _
  obtain ⟨a,ha,b,hb,e⟩ := DoubleCoset.eq.mp eq
  exact ⟨a,ha,_,Finset.mem_image.mpr ⟨_,mem,rfl⟩,b,hb,e⟩

def SupportMod (Δ : Subgroup G) (f : G → ℂ) : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ x, f x ≠ 0 → ∃ t : Δ, ∃ y ∈ C, x = t.val*y

theorem finiteSupportMod (Δ J : Subgroup G) (hc : IsCompact (J : Set G))
    (f : G → ℂ) (s : Finset G)
    (h : ∀ x, f x ≠ 0 → ∃ t : Δ, ∃ y ∈ s, ∃ j ∈ J, x = t.val*y*j) :
    SupportMod Δ f := by
  refine ⟨⋃ y ∈ s, (fun j => y*j) '' (J : Set G),?_,?_⟩
  · exact s.finite_toSet.isCompact_biUnion fun y _ => hc.image (continuous_const.mul continuous_id)
  · intro x hx
    obtain ⟨t,y,hy,j,hj,e⟩ := h x hx
    exact ⟨t,y*j,Set.mem_iUnion₂.mpr ⟨y,hy,j,hj,rfl⟩,e.trans (mul_assoc ..)⟩

theorem cyclicSupport (Δ : Subgroup G) (χ : Δ →* ℂˣ) (f : G → ℂ)
    (cont : Continuous f) (law : ∀ t : Δ, ∀ x, f (t.val*x) = (χ t : ℂ) * f x)
    (sup : SupportMod Δ f) :
    ∀ y ∈ Submodule.span ℂ (Set.range (fun a => fun x => f (x*a))),
      Continuous y ∧ (∀ t : Δ, ∀ x, y (t.val*x) = (χ t : ℂ) * y x) ∧ SupportMod Δ y := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨C,hC,H⟩ := sup
    refine ⟨cont.comp (continuous_id.mul continuous_const),?_,
      (fun z => z*a⁻¹) '' C,hC.image (continuous_id.mul continuous_const),?_⟩
    · intro t z
      change f (t.val*z*a) = _ * f (z*a)
      rw [mul_assoc,law]
    · intro z hz
      obtain ⟨t,w,hw,e⟩ := H (z*a) hz
      exact ⟨t,w*a⁻¹,⟨w,hw,rfl⟩,by rw [← mul_assoc,← e,mul_inv_cancel_right]⟩
  | zero => exact ⟨continuous_const,by simp,∅,isCompact_empty,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨cx,lx,C,hC,sx⟩ := hx
    obtain ⟨cy,ly,D,hD,sy⟩ := hy
    refine ⟨cx.add cy,by simp [lx,ly,mul_add],C ∪ D,hC.union hD,?_⟩
    intro z hz
    by_cases ex : x z = 0
    · obtain ⟨t,w,hw,e⟩ := sy z (by simpa [ex] using hz)
      exact ⟨t,w,Or.inr hw,e⟩
    · obtain ⟨t,w,hw,e⟩ := sx z ex
      exact ⟨t,w,Or.inl hw,e⟩
  | smul a x _ hx =>
    obtain ⟨cx,lx,C,hC,sx⟩ := hx
    refine ⟨continuous_const.mul cx,by simp [lx,mul_left_comm],C,hC,?_⟩
    intro z hz
    exact sx z (fun e => hz (by simp [e]))

#print axioms CuspDomain.uniform
end V1Assembly.TraceRoute
