import FiniteProjection
import Conjectures.GeneralizedRamanujan.TraceImpliesSemisimple
import Conjectures.GeneralizedRamanujan.ExcursionWordRealization
import Mathlib
import Conjectures.GeneralizedRamanujan.FullJointSupport
import Conjectures.GeneralizedRamanujan.SemisimpleTraceDetection

/- EDGE-Public IV C3. Recovering labels from simultaneous invariant values on the full bundle.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/







namespace GRTrace
open LinearMap
noncomputable section
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ Γ V)

abbrev imageSpace := Submodule.span ℂ (Set.range ρ)

def imagePoint (g : Γ) : imageSpace ρ := ⟨ρ g, Submodule.subset_span (Set.mem_range_self g)⟩

def test (g : Γ) : Module.Dual ℂ (imageSpace ρ) :=
  ((trace ℂ V).comp (mulRight ℂ (ρ g))).comp (imageSpace ρ).subtype

def Detects : Prop :=
  ∀ X : Module.End ℂ V, X ∈ imageSpace ρ →
    ((∀ g : Γ, trace ℂ V (X * ρ g) = 0) ↔ X = 0)

theorem trace_span (h : Detects ρ) :
    Submodule.span ℂ (Set.range (test ρ)) = ⊤ := by
  let W := Submodule.span ℂ (Set.range (test ρ))
  have hz : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    change x = 0
    apply Subtype.ext
    exact (h x x.property).mp (fun g => (Submodule.mem_dualCoannihilator x).mp hx
      (test ρ g) (Submodule.subset_span (Set.mem_range_self g)))
  change W = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),hz,Submodule.dualAnnihilator_bot]

omit [Module.Finite ℂ V] in
theorem translate (g a : Γ) : test ρ a (imagePoint ρ g) = trace ℂ V (ρ (g * a)) := by
  rw [map_mul]; rfl

theorem recover [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {L : Type} [Field L] [TopologicalSpace L] [IsTopologicalRing L] (ι : ℂ ≃+* L)
    (h : Detects ρ) (hc : Continuous fun g => ι (trace ℂ V (ρ g))) (x : V)
    (l : Module.Dual ℂ V) : Continuous fun g => ι (l (ρ g x)) := by
  let f : Module.Dual ℂ (imageSpace ρ) :=
    (l.comp (LinearMap.applyₗ (R := ℂ) (M := V) (M₂ := V) x)).comp (imageSpace ρ).subtype
  have hf : f ∈ Submodule.span ℂ (Set.range (test ρ)) := by rw [trace_span ρ h]; trivial
  change Continuous fun g => ι (f (imagePoint ρ g))
  clear_value f
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,rfl⟩ := hu
    simp_rw [translate]
    exact hc.comp (continuous_id.mul continuous_const)
  | zero => simp; exact continuous_const
  | add a b _ _ ha hb => simp only [LinearMap.add_apply,map_add]; exact ha.add hb
  | smul c a _ ha => simp only [LinearMap.smul_apply,smul_eq_mul,map_mul]; exact (continuous_const (y := ι c)).mul ha

omit [Module.Finite ℂ V] in
theorem trace_eq_one (h : Detects ρ) (g : Γ)
    (hg : ∀ a, trace ℂ V (ρ (g * a)) = trace ℂ V (ρ a)) : ρ g = 1 := by
  apply sub_eq_zero.mp
  have h1 : (1 : Module.End ℂ V) ∈ imageSpace ρ := by
    rw [← map_one ρ]; exact (imagePoint ρ 1).property
  apply (h (ρ g - 1) ((imageSpace ρ).sub_mem (imagePoint ρ g).property h1)).mp
  intro a
  rw [sub_mul,one_mul,← map_mul,map_sub,hg,sub_self]
end
end GRTrace


namespace GRTrace
open ResearchSupport.Defs.Ramanujan.C3 LinearMap
noncomputable section
variable {V Γ : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {G J : Subgroup (Module.End ℂ V)ˣ} [Group Γ] [TopologicalSpace Γ]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

def pairTrace (G J : Subgroup (Module.End ℂ V)ˣ) : invariantTuples G J 2 := by
  refine ⟨fun x => trace ℂ V (x 0 * (x 1)⁻¹).val.val, ?_, ?_⟩
  · exact ((RegularSlot.coord (G := G) (0 : Fin 2)).mul
      (RegularSlot.coord (G := G) 1).inv).1 (trace ℂ V)
  intro a b _ _ x
  dsimp only
  rw [show a * x 0 * b * (a * x 1 * b)⁻¹ = a * (x 0 * (x 1)⁻¹) * a⁻¹ by group]
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,Units.val_mul]
  rw [trace_mul_comm ℂ _ (a.val⁻¹).val,← mul_assoc,Units.inv_mul,one_mul]

abbrev linearRep (σ : Γ →* G) : Representation ℂ Γ V :=
  (Units.coeHom _).comp (G.subtype.comp σ)

def pairLegs (g : Γ) (i : Fin 2) : Γ := if i = 0 then g else 1

theorem trace_read (E : ExcursionValues G J Γ ℓ ι) (h : J ≤ G) (σ : Γ →* G)
    (he : E.readWord = jointValue σ) (g : Γ) :
    E.value 2 (pairLegs g) (pairTrace G J) = trace ℂ V (linearRep σ g) := by
  have e := congrFun he (wordOfTest h (pairTrace G J) (pairLegs g))
  rw [wordOfTest_value] at e
  change E.value 2 (pairLegs g) (wordOfTest h (pairTrace G J) (pairLegs g)).asTest =
    trace ℂ V (σ (pairLegs g 0) * (σ (pairLegs g 1))⁻¹).val.val at e
  rw [show (wordOfTest h (pairTrace G J) (pairLegs g)).asTest = pairTrace G J from
    Subtype.ext (test_roundtrip _ _ _)] at e
  simp only [pairLegs,ite_true,one_ne_zero,ite_false,map_one,inv_one,mul_one] at e
  exact e

theorem trace_continuous (E : ExcursionValues G J Γ ℓ ι) (h : J ≤ G) (σ : Γ →* G)
    (he : E.readWord = jointValue σ) :
    Continuous fun g => ι.symm (trace ℂ V (linearRep σ g)) := by
  simp_rw [← trace_read E h σ he]
  apply (E.continuous 2 (pairTrace G J)).comp (f := pairLegs)
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · simp only [pairLegs,hi,ite_true]; exact continuous_id
  simp only [pairLegs,hi,ite_false]
  exact continuous_const
end
end GRTrace

namespace GRTrace
open ResearchSupport.Defs.Ramanujan.C3 LinearMap Field
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {B : DualFrame (absoluteGaloisGroup F) V} {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

def InertiaTrace (B : DualFrame (absoluteGaloisGroup F) V)
    (E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι) (v : Place F) : Prop :=
  ∀ A : ValuationSubring (AlgebraicClosure F), Above v A →
    ∀ g : A.inertiaSubgroup F, ∀ a : absoluteGaloisGroup F,
      E.value 2 (pairLegs ((show absoluteGaloisGroup F from g.val.val) * a)) (pairTrace B.G B.J) =
        E.value 2 (pairLegs a) (pairTrace B.G B.J)

variable (E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι)
  (σ : absoluteGaloisGroup F →* B.G)

theorem unramified_iff (hd : Detects (linearRep σ)) (he : E.readWord = jointValue σ)
    (v : Place F) : UnramifiedAt σ v ↔ InertiaTrace B E v := by
  constructor
  · intro u A hA g a
    rw [trace_read E B.sub σ he,trace_read E B.sub σ he]
    have e : linearRep σ g.val.val = 1 := by
      change (σ g.val.val).val.val = 1
      rw [u A hA g]
      rfl
    rw [map_mul,e,one_mul]
  intro e A hA g
  apply Subtype.ext
  apply Units.ext
  apply trace_eq_one (linearRep σ) hd
  intro a
  rw [← trace_read E B.sub σ he,← trace_read E B.sub σ he]
  exact e A hA g a

theorem label_from_words (hc : ringChar F ≠ ℓ) (hσ : ∀ a, B.proj (σ a) = B.action a)
    (hs : (linearRep σ).IsSemisimpleRepresentation)
    (hd : Detects (linearRep σ)) (he : E.readWord = jointValue σ)
    (hf : Set.Finite {v : Place F | ¬ InertiaTrace B E v}) :
    ∃ s : GlobalLabel F ℓ ι B, s.σ = σ ∧ s.values = E := by
  have hu : Set.Finite {v : Place F | ¬ UnramifiedAt σ v} := by
    simpa only [unramified_iff E σ hd he] using hf
  let s : GlobalLabel F ℓ ι B :=
    ⟨hc,σ,hσ,recover (linearRep σ) ι.symm hd (trace_continuous E B.sub σ he),hs,hu⟩
  exact ⟨s,rfl,ExcursionValues.read_injective B.sub he.symm⟩
end
end GRTrace

namespace ResearchSupport.Defs.Ramanujan.C3
open Integration MvPolynomial
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (B : DualFrame W V)

omit [Module.Finite ℂ V] in
theorem component_closed (S : Set B.Delta) :
    RegularClosed {x : Fin 1 → B.G | B.proj (x 0) ∈ S} := by
  classical
  let _ := B.groupDelta
  let _ := B.finiteDelta
  let I := {i : B.proj.range // i.val ∈ S}
  let _ := Fintype.ofFinite I
  choose r hr using fun i : I => i.val.property
  intro x hx
  by_contra hn
  have sep (i : I) : ∃ q : MatrixTest V, Vanishes B.J q ∧
      test q ((x 0).val * (r i).val⁻¹).val ≠ 0 := by
    by_contra! h
    have a := (B.kernel (x 0 * (r i)⁻¹)).mpr (B.closed _ h)
    rw [map_mul,map_inv,mul_inv_eq_one,hr] at a
    exact hn (show B.proj (x 0) ∈ S by rw [a]; exact i.property)
  choose q hq ht using sep
  let p := ∏ i, moveTest (r i).val⁻¹ (q i)
  let f : regularTuples B.G 1 := ⟨tupleFunction B.G p,p,rfl⟩
  have ev (y : Fin 1 → B.G) : f.val y =
      ∏ i, test (q i) ((y 0).val * (r i).val⁻¹).val := by
    change tupleEval p (fun i => (y i).val) = _
    rw [show (fun i => (y i).val) = (fun _ : Fin 1 => (y 0).val) from
      funext fun i => congrArg (fun j => (y j).val) (Subsingleton.elim i 0)]
    unfold p tupleEval
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => moveTest_eval _ _ _
  have e := hx f (by
    intro y hy
    let j : I := ⟨⟨B.proj (y 0),y 0,rfl⟩,hy⟩
    have m : (y 0).val * (r j).val⁻¹ ∈ B.J := by
      apply (B.kernel (y 0 * (r j)⁻¹)).mp
      rw [map_mul,map_inv,hr]
      exact mul_inv_cancel _
    rw [ev]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hq j _ m))
  rw [ev] at e
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => ht i) e

theorem component_test (d : B.Delta) :
    ∃ f : invariantTuples B.G B.J 1, ∀ x, f.val x = 1 ↔ B.proj (x 0) = d := by
  let _ := B.groupDelta
  obtain ⟨f,h₀,h₁⟩ := separate_regular (frame_points B 1)
    (component_closed B {u | u ≠ d}) (component_closed B {d})
    (Set.disjoint_left.mpr fun _ h k => h k)
  have inv (a b : B.G) (ha : a.val ∈ B.J) (hb : b.val ∈ B.J) (x : Fin 1 → B.G) :
      f.val (fun i => a * x i * b) = f.val x := by
    have e : B.proj (a * x 0 * b) = B.proj (x 0) := by
      rw [map_mul,map_mul,(B.kernel _).mpr ha,(B.kernel _).mpr hb,one_mul,mul_one]
    by_cases h : B.proj (x 0) = d
    · exact (h₁ _ (e.trans h)).trans (h₁ x h).symm
    exact (h₀ _ (e.trans_ne h)).trans (h₀ x h).symm
  refine ⟨⟨f.val,f.property,inv⟩,fun x => ⟨fun u => ?_,h₁ x⟩⟩
  by_contra hn
  exact zero_ne_one ((h₀ x hn).symm.trans u)
end
end ResearchSupport.Defs.Ramanujan.C3

namespace GRTrace
open ResearchSupport.Defs.Ramanujan.C3 Field
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (B : DualFrame (absoluteGaloisGroup F) V)
    (E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι)

def ActionTest : Prop :=
  ∀ g : absoluteGaloisGroup F, ∀ f : invariantTuples B.G B.J 1,
    (∀ x, f.val x = 1 ↔ B.proj (x 0) = B.action g) → E.value 1 (fun _ => g) f = 1

theorem action_iff (σ : absoluteGaloisGroup F →* B.G) (he : E.readWord = jointValue σ) :
    ActionTest B E ↔ ∀ g, B.proj (σ g) = B.action g := by
  have ev (g : absoluteGaloisGroup F) (f : invariantTuples B.G B.J 1) :
      E.value 1 (fun _ => g) f = f.val (fun _ => σ g) := by
    have e := congrFun he (wordOfTest B.sub f (fun _ => g))
    rw [wordOfTest_value] at e
    change E.value 1 (fun _ => g) (wordOfTest B.sub f (fun _ => g)).asTest = _ at e
    rw [show (wordOfTest B.sub f (fun _ => g)).asTest = f from
      Subtype.ext (test_roundtrip _ _ _)] at e
    exact e
  constructor
  · intro h g
    obtain ⟨f,hf⟩ := component_test B (B.action g)
    exact (hf (fun _ => σ g)).mp ((ev g f).symm.trans (h g f hf))
  intro h g f hf
  exact (ev g f).trans ((hf _).mpr (h g))

theorem label_iff (hc : ringChar F ≠ ℓ)
    (hd : ∀ σ : absoluteGaloisGroup F →* B.G, (linearRep σ).IsSemisimpleRepresentation →
      Detects (linearRep σ)) :
    (∃ s : GlobalLabel F ℓ ι B, s.values = E) ↔
    ActionTest B E ∧ Set.Finite {v : Place F | ¬ InertiaTrace B E v} ∧
      ∃ σ : absoluteGaloisGroup F →* B.G, (linearRep σ).IsSemisimpleRepresentation ∧
        E.readWord = jointValue σ := by
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨(action_iff B _ _ s.values_read).mpr s.overAction,?_,s.σ,s.semisimple,s.values_read⟩
    simp_rw [← unramified_iff s.values s.σ (hd _ s.semisimple) s.values_read]
    exact s.ramification
  rintro ⟨ha,hf,σ,hσ,he⟩
  obtain ⟨s,_,hs⟩ := label_from_words E σ hc ((action_iff B E σ he).mp ha) hσ (hd σ hσ) he hf
  exact ⟨s,hs⟩
end
end GRTrace

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)
open GRTrace

theorem occurring_label_iff (hf : BundleFinite k I J Λ)
    (comm : ∀ K i j, Commute (T K i) (T K j))
    (hi : SmoothIrreducible π) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)
    (E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι) :
    (∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz T s ∧ s.values = E) ↔
      OccurringValues k I J Λ hr hc hu hz T E ∧
      ActionTest B E ∧ Set.Finite {v : Place F | ¬ InertiaTrace B E v} ∧
      ∃ σ : absoluteGaloisGroup F →* B.G, (linearRep σ).IsSemisimpleRepresentation ∧
        E.readWord = jointValue σ := by
  have eq := label_iff B E hℓ (fun σ hs =>
    Conjectures.GeneralizedRamanujan.SemisimpleTraceDetection _ _ (linearRep σ) hs)
  rw [← eq]
  constructor
  · rintro ⟨s,h,rfl⟩
    exact ⟨(label_values_appear k I J Λ hr hc hu hz T hf comm hi hne s).mp h,s,rfl⟩
  rintro ⟨h,s,rfl⟩
  exact ⟨s,(label_values_appear k I J Λ hr hc hu hz T hf comm hi hne s).mpr h,rfl⟩

end
end ResearchSupport.Defs.Ramanujan.C3
namespace GRTrace
open Filter ResearchSupport.Defs.Ramanujan.C3
variable {X ι : Type} (R : Subalgebra ℂ (X → ℂ)) {l : Filter ι} (t : ι → X)

def eventualIdeal (l : Filter ι) : Ideal R where
  carrier := {f | ∀ᶠ i in l, f.val (t i) = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha,hb] with i h k
    exact (congrArg₂ (· + ·) h k).trans (zero_add _)
  smul_mem' := by
    intro a f hf
    filter_upwards [hf] with i h
    exact (congrArg (a.val (t i) * ·) h).trans (mul_zero _)

def Specializes (l : Filter ι) (x : X) : Prop :=
  ∀ f : X → ℂ, f ∈ R → (∀ᶠ i in l, f (t i) = 0) → f x = 0

theorem simultaneous [IsNoetherianRing R] (l : Filter ι) :
    ∀ᶠ i in l, Specializes R t l (t i) := by
  let I := eventualIdeal R t l
  obtain ⟨S,hS,e⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian I)
  have he : ∀ᶠ i in l, ∀ f ∈ S, f.val (t i) = 0 := by
    apply (eventually_all_finite hS).mpr
    intro f hf
    have a : f ∈ I := e ▸ Submodule.subset_span hf
    exact a
  filter_upwards [he] with i hi
  intro f hf h
  let φ : R →+* ℂ := (Pi.evalRingHom _ (t i)).comp R.val.toRingHom
  have le : I ≤ RingHom.ker φ := by
    rw [← e]
    exact Submodule.span_le.mpr (fun a ha => RingHom.mem_ker.mpr (hi a ha))
  exact RingHom.mem_ker.mp (le (show (⟨f,hf⟩ : R) ∈ I from h))

variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {G : Subgroup Aˣ} {n : ℕ}

theorem simultaneous_tuple (u : ι → Fin n → G) (l : Filter ι) :
    ∀ᶠ i in l, Specializes (regularTuples G n) u l (u i) := by
  let _ := regular_finite_type G n
  have : IsNoetherianRing (regularTuples G n) := Algebra.FiniteType.isNoetherianRing ℂ _
  exact simultaneous _ u l
end GRTrace

namespace GRTrace
open Filter ResearchSupport.Defs.Ramanujan.C3 MvPolynomial
noncomputable section
variable {X ι : Type} {R : Subalgebra ℂ (X → ℂ)} {l : Filter ι} {t : ι → X} {x : X}

theorem Specializes.eq (hx : Specializes R t l x) {f g : X → ℂ} (hf : f ∈ R) (hg : g ∈ R)
    (e : ∀ᶠ i in l, f (t i) = g (t i)) : f x = g x := by
  apply sub_eq_zero.mp
  exact hx _ (R.sub_mem hf hg) (e.mono fun _ h => sub_eq_zero.mpr h)

theorem Specializes.poly (hx : Specializes R t l x) {D : Type} (z : X → D → ℂ)
    (hz : ∀ d, (fun y => z y d) ∈ R) (p : MvPolynomial D ℂ) (c : ℂ)
    (he : ∀ᶠ i in l, eval (z (t i)) p = c) : eval (z x) p = c := by
  apply hx.eq (f := fun y => eval (z y) p) (g := fun _ => c) _ (R.algebraMap_mem c) he
  clear he
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact R.algebraMap_mem a
  | add p q hp hq => simp only [map_add]; exact R.add_mem hp hq
  | mul_X p d hp => simp only [map_mul,eval_X]; exact R.mul_mem hp (hz d)

variable {A : Type} [Ring A] [Algebra ℂ A] {G : Subgroup Aˣ} {n : ℕ}
  {u : ι → Fin n → G} {b : Fin n → G}
  (h : Specializes (regularTuples G n) u l b)

include h in
theorem at_point {f g : (Fin n → G) → A} (hf : RegularElement f) (hg : RegularElement g)
    (he : ∀ᶠ i in l, f (u i) = g (u i)) : f b = g b := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro a
  rw [map_sub,sub_eq_zero]
  exact h.eq (hf a) (hg a) (he.mono fun _ e => congrArg a e)

include h in
theorem eval_slot {m : ℕ} (v : (Fin n → G) → Fin m → Bool → A)
    (hv : ∀ j c, RegularElement (fun y => v y j c))
    (q : TuplePolynomial A m) (c : ℂ)
    (he : ∀ᶠ i in l, eval (fun (d : Fin m × Bool × Module.Dual ℂ A) => d.2.2 (v (u i) d.1 d.2.1)) q = c) :
    eval (fun (d : Fin m × Bool × Module.Dual ℂ A) => d.2.2 (v b d.1 d.2.1)) q = c :=
  h.poly (fun y (d : Fin m × Bool × Module.Dual ℂ A) => d.2.2 (v y d.1 d.2.1))
    (fun d => hv d.1 d.2.1 d.2.2) q c he
end
end GRTrace

namespace GRTrace
open Filter ResearchSupport.Defs.Ramanujan.C3
variable {Γ A ι : Type} [Group Γ] [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {G J : Subgroup Aˣ} {n : ℕ} {l : Filter ι}
  {u : ι → Fin n → G} {b : Fin n → G}
  (h : Specializes (regularTuples G n) u l b)
  (r : ι → Γ → G) (f : Γ → (Fin n → G) → A)
  (hf : ∀ g, RegularElement (f g))
  (he : ∀ g, ∀ᶠ i in l, f g (u i) = (r i g).val.val)
  (hm : ∀ g a, ∀ᶠ i in l, r i (g*a) = r i g * r i a)

include h hf he hm in
theorem point_hom (hG : UnitClosed G) :
    ∃ σ : Γ →* G, ∀ g, (σ g).val.val = f g b := by
  have mul (g a : Γ) : f (g*a) b = f g b * f a b := by
    apply at_point h (hf _) ((hf g).mul (hf a))
    filter_upwards [he (g*a),he g,he a,hm g a] with i e p q w
    rw [e,p,q,w]; rfl
  have one : f 1 b = 1 := by
    have reg : RegularElement (fun _ : Fin n → G => (1 : A)) := fun a =>
      (regularTuples G n).algebraMap_mem (a 1)
    apply at_point h (hf 1) reg
    filter_upwards [he 1,hm 1 1] with i e w
    rw [one_mul] at w
    have k : r i 1 = 1 := (mul_left_cancel (w.symm.trans (mul_one _).symm))
    rw [e,k]; rfl
  let t (g : Γ) : Aˣ := ⟨f g b,f g⁻¹ b,by rw [← mul,mul_inv_cancel,one],
    by rw [← mul,inv_mul_cancel,one]⟩
  have mem (g : Γ) : t g ∈ G := by
    apply hG
    intro q hq
    let v := fun y (_ : Fin 1) (c : Bool) => if c then f g y else f g⁻¹ y
    apply eval_slot h v (by intro j c;cases c;exact hf _;exact hf _) q 0
    filter_upwards [he g,he g⁻¹,hm g g⁻¹,hm 1 1] with i e a d k
    rw [one_mul] at k
    have z : r i 1 = 1 := mul_left_cancel (k.symm.trans (mul_one _).symm)
    rw [mul_inv_cancel,z] at d
    have j := eq_inv_of_mul_eq_one_right d.symm
    dsimp only [v]
    rw [e,a,j]
    exact hq _ (r i g).property
  let σ : Γ →* G := ⟨⟨fun g => ⟨t g,mem g⟩,Subtype.ext (Units.ext one)⟩,
    fun a c => Subtype.ext (Units.ext (mul a c))⟩
  exact ⟨σ,fun _ => rfl⟩
end GRTrace

namespace GRTrace
open Filter ResearchSupport.Defs.Ramanujan.C3
variable {Γ A ι : Type} [Group Γ] [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {G J : Subgroup Aˣ} {n : ℕ} {l : Filter ι}
  {u : ι → Fin n → G} {b : Fin n → G}
  (h : Specializes (regularTuples G n) u l b)
  (r : ι → Γ → G) (f : Γ → (Fin n → G) → A)
  (hf : ∀ g, RegularElement (f g))
  (he : ∀ g, ∀ᶠ i in l, f g (u i) = (r i g).val.val)
  (hm : ∀ g a, ∀ᶠ i in l, r i (g*a) = r i g * r i a)

include h hf he hm in
theorem point_words (hG : UnitClosed G) (c : ExcursionWord Γ G J → ℂ)
    (hc : ∀ w : ExcursionWord Γ G J,
      ∀ᶠ i in l, tupleEval w.test (fun j => (r i (w.legs j)).val) = c w) :
    ∃ σ : Γ →* G, (∀ g, (σ g).val.val = f g b) ∧ jointValue σ = c := by
  obtain ⟨σ,hσ⟩ := point_hom h r f hf he hm hG
  have inv (g : Γ) : ∀ᶠ i in l, f g⁻¹ (u i) = ((r i g).val⁻¹).val := by
    filter_upwards [he g⁻¹,hm g g⁻¹,hm 1 1] with i e d k
    rw [one_mul] at k
    have z : r i 1 = 1 := mul_left_cancel (k.symm.trans (mul_one _).symm)
    rw [mul_inv_cancel,z] at d
    rw [e,eq_inv_of_mul_eq_one_right d.symm]; rfl
  refine ⟨σ,hσ,funext fun w => ?_⟩
  let v := fun y (j : Fin w.arity) (d : Bool) => if d then f (w.legs j) y else f (w.legs j)⁻¹ y
  have ht := eval_slot h v (by intro j d;cases d;exact hf _;exact hf _) w.test (c w)
  unfold jointValue tupleEval
  simp only [← Subgroup.coe_inv,← map_inv,hσ]
  apply ht
  filter_upwards [hc w,eventually_all.mpr (fun j => he (w.legs j)),
    eventually_all.mpr (fun j => inv (w.legs j))] with i e p q
  dsimp only [v]
  simp_rw [p,q]
  exact e
end GRTrace

namespace GRTrace
variable {Γ H V : Type} [Group Γ] [Group H] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ Γ V} {τ : Representation ℂ H V}

def changeSpan (h : imageSpace τ ≤ imageSpace ρ)
    (S : Subrepresentation ρ) : Subrepresentation τ where
  toSubmodule := S.toSubmodule
  apply_mem_toSubmodule g v hv := by
    have a : τ g ∈ imageSpace ρ := h (imagePoint τ g).property
    exact Submodule.span_induction (p := fun X _ => X v ∈ S.toSubmodule)
      (by rintro _ ⟨i,rfl⟩; exact S.apply_mem_toSubmodule i hv)
      (by simp)
      (fun _ _ _ _ ha hb => S.toSubmodule.add_mem ha hb)
      (fun c _ _ ha => S.toSubmodule.smul_mem c ha) a

theorem semisimple_of_span (h : imageSpace ρ = imageSpace τ)
    (hs : ρ.IsSemisimpleRepresentation) : τ.IsSemisimpleRepresentation := by
  let e : Subrepresentation ρ ≃o Subrepresentation τ :=
    { toFun := changeSpan h.ge
      invFun := changeSpan h.le
      left_inv := fun _ => Subrepresentation.toSubmodule_injective rfl
      right_inv := fun _ => Subrepresentation.toSubmodule_injective rfl
      map_rel_iff' := by intro x y; rfl }
  exact e.complementedLattice_iff.mp hs
end GRTrace

namespace GRTrace
open Filter ResearchSupport.Defs.Ramanujan.C3
variable {Γ V ι : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {G J : Subgroup (Module.End ℂ V)ˣ} {n : ℕ} {l : Filter ι} [l.NeBot]

def spanOf (x : Fin n → G) := Submodule.span ℂ (Set.range fun j => (x j).val.val)

def SemiSpan (S : Submodule ℂ (Module.End ℂ V)) : Prop :=
  ∃ (H : Type) (_ : Group H) (ρ : Representation ℂ H V),
    ρ.IsSemisimpleRepresentation ∧ imageSpace ρ = S

theorem realize (hG : UnitClosed G) (c : ExcursionWord Γ G J → ℂ)
    (r : ι → Γ → G) (a : Fin n → Γ)
    (f : Γ → (Fin n → G) → Module.End ℂ V)
    (hf : ∀ g, RegularElement (f g))
    (hb : ∀ g x, f g x ∈ spanOf x)
    (he : ∀ g, ∀ᶠ i in l, f g (r i ∘ a) = (r i g).val.val)
    (hm : ∀ g z, ∀ᶠ i in l, r i (g*z) = r i g * r i z)
    (hs : ∀ᶠ i in l, SemiSpan (spanOf (r i ∘ a)))
    (hc : ∀ w : ExcursionWord Γ G J,
      ∀ᶠ i in l, tupleEval w.test (fun j => (r i (w.legs j)).val) = c w) :
    ∃ σ : Γ →* G, (linearRep σ).IsSemisimpleRepresentation ∧ jointValue σ = c := by
  obtain ⟨i,hi,⟨H,_,ρ,hρ,e⟩,ha⟩ :=
    ((simultaneous_tuple (fun i => r i ∘ a) l).and
      (hs.and (eventually_all.mpr fun j => he (a j)))).exists
  obtain ⟨σ,hσ,hc'⟩ := point_words hi r f hf he hm hG c hc
  refine ⟨σ,semisimple_of_span (ρ := ρ) ?_ hρ,hc'⟩
  rw [e]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have eq : (r i (a j)).val.val = (σ (a j)).val.val := (ha j).symm.trans (hσ _).symm
    change (r i (a j)).val.val ∈ imageSpace (linearRep σ)
    rw [eq]
    exact (imagePoint (linearRep σ) (a j)).property
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  change (σ g).val.val ∈ spanOf (r i ∘ a)
  rw [hσ]
  exact hb _ _
end GRTrace

namespace GRTrace
open Filter ResearchSupport.Defs.Ramanujan.C3 LinearMap
variable {Γ V ι : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {G J : Subgroup (Module.End ℂ V)ˣ} {n : ℕ} {l : Filter ι} [l.NeBot]

theorem equal_on_span {x : Fin n → G} (hs : SemiSpan (spanOf x))
    {Y Z : Module.End ℂ V} (hy : Y ∈ spanOf x) (hz : Z ∈ spanOf x)
    (h : ∀ j, trace ℂ V (Y * (x j).val.val) = trace ℂ V (Z * (x j).val.val)) : Y = Z := by
  obtain ⟨H,_,ρ,hρ,e⟩ := hs
  have hd : Detects ρ := Conjectures.GeneralizedRamanujan.SemisimpleTraceDetection _ _ ρ hρ
  apply sub_eq_zero.mp
  apply (hd _ (by rw [e]; exact (spanOf x).sub_mem hy hz)).mp
  intro g
  have m : ρ g ∈ spanOf x := e ▸ (imagePoint ρ g).property
  let f := (trace ℂ V).comp (mulLeft ℂ (Y-Z))
  have le : spanOf x ≤ ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change trace ℂ V ((Y-Z) * (x j).val.val) = 0
    rw [sub_mul,map_sub,h,sub_self]
  exact le m

noncomputable def lin (c : Fin n → ℂ) (x : Fin n → G) := ∑ j, c j • (x j).val.val

omit [Module.Finite ℂ V] in
theorem lin_mem (c : Fin n → ℂ) (x : Fin n → G) : lin c x ∈ spanOf x :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self j))

omit [Module.Finite ℂ V] in
theorem lin_regular (c : Fin n → ℂ) : RegularElement (lin (G := G) c) := by
  intro a
  simp only [lin,map_sum,map_smul]
  rw [show (fun x : Fin n → G => ∑ j, c j • a (x j).val.val) =
    ∑ j, c j • (fun x : Fin n → G => a (x j).val.val) by ext; simp]
  exact Subalgebra.sum_mem _ fun j _ =>
    (regularTuples G n).toSubmodule.smul_mem _ ((RegularSlot.coord j).1 a)

omit [Module.Finite ℂ V] in
theorem lin_trace (c : Fin n → ℂ) (x : Fin n → G) (Y : Module.End ℂ V) :
    trace ℂ V (lin c x * Y) = ∑ j, c j * trace ℂ V ((x j).val.val * Y) := by
  simp only [lin,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]

omit [Group Γ] in
theorem coordinates (r : ι → Γ → G) (a : Fin n → Γ)
    (hs : ∀ᶠ i in l, SemiSpan (spanOf (r i ∘ a)))
    (hb : ∀ g, ∀ᶠ i in l, (r i g).val.val ∈ spanOf (r i ∘ a))
    (t : Γ → Γ → ℂ)
    (ht : ∀ g z, ∀ᶠ i in l, trace ℂ V ((r i g).val.val * (r i z).val.val) = t g z)
    (g : Γ) : ∃ c : Fin n → ℂ, ∀ᶠ i in l, lin c (r i ∘ a) = (r i g).val.val := by
  have ht' (y : Γ) := eventually_all.mpr (fun j => ht y (a j))
  have ha := eventually_all.mpr (fun j => ht' (a j))
  obtain ⟨i,hi,hg,hh⟩ := ((hb g).and ((ht' g).and ha)).exists
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hi
  change lin c (r i ∘ a) = (r i g).val.val at hc
  refine ⟨c,?_⟩
  filter_upwards [hs,hb g,ht' g,ha] with j hj hm hy hz
  apply equal_on_span hj (lin_mem _ _) hm
  intro k
  simp only [Function.comp_apply]
  rw [hy,← hg,← hc,lin_trace,lin_trace]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Function.comp_apply,hz,hh]
end GRTrace

namespace GRTrace
open Filter ResearchSupport.Defs.Ramanujan.C3 LinearMap
variable {Γ V ι : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {G J : Subgroup (Module.End ℂ V)ˣ} {n : ℕ} {l : Filter ι} [l.NeBot]

theorem stabilize (hG : UnitClosed G) (h : J ≤ G) (c : ExcursionWord Γ G J → ℂ)
    (r : ι → Γ → G) (a : Fin n → Γ)
    (hm : ∀ g z, ∀ᶠ i in l, r i (g*z) = r i g * r i z)
    (hs : ∀ᶠ i in l, SemiSpan (spanOf (r i ∘ a)))
    (hb : ∀ g, ∀ᶠ i in l, (r i g).val.val ∈ spanOf (r i ∘ a))
    (hc : ∀ w : ExcursionWord Γ G J,
      ∀ᶠ i in l, tupleEval w.test (fun j => (r i (w.legs j)).val) = c w) :
    ∃ σ : Γ →* G, (linearRep σ).IsSemisimpleRepresentation ∧ jointValue σ = c := by
  let w (g : Γ) := wordOfTest h (pairTrace G J) (pairLegs g)
  have ht (g z : Γ) : ∀ᶠ i in l,
      trace ℂ V ((r i g).val.val * (r i z).val.val) = c (w (g*z)) := by
    filter_upwards [hc (w (g*z)),hm g z,hm 1 1] with i e p q
    rw [one_mul] at q
    have e1 : r i 1 = 1 := mul_left_cancel (q.symm.trans (mul_one _).symm)
    have e₂ := (pairTrace G J).property.1.choose_spec
    have u := congrFun e₂ (r i ∘ pairLegs (g*z))
    have e₃ : trace ℂ V (r i (pairLegs (g*z) 0) * (r i (pairLegs (g*z) 1))⁻¹).val.val =
        c (w (g*z)) := u.symm.trans e
    simp only [pairLegs,ite_true,one_ne_zero,ite_false,e1,p,inv_one,mul_one] at e₃
    exact e₃
  choose d hd using coordinates r a hs hb (fun g z => c (w (g*z))) ht
  exact realize hG c r a (fun g => lin (d g)) (fun g => lin_regular _)
    (fun _ _ => lin_mem _ _) hd hm hs hc
end GRTrace

namespace GRTrace
open Filter ResearchSupport.Defs.Ramanujan.C3
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {G J : Subgroup (Module.End ℂ V)ˣ}

def FiniteWitness (c : ExcursionWord Γ G J → ℂ) : Prop :=
  ∃ n ≤ Module.finrank ℂ (Module.End ℂ V), ∃ a : Fin n → Γ,
    ∀ (S : Finset Γ) (T : Finset (ExcursionWord Γ G J)), ∃ r : Γ → G,
      SemiSpan (spanOf (r ∘ a)) ∧
      (∀ g ∈ S, (r g).val.val ∈ spanOf (r ∘ a)) ∧
      (∀ g ∈ S, ∀ z ∈ S, r (g*z) = r g * r z) ∧
      ∀ w ∈ T, tupleEval w.test (fun j => (r (w.legs j)).val) = c w

theorem from_finite (hG : UnitClosed G) (h : J ≤ G)
    {c : ExcursionWord Γ G J → ℂ} (hc : FiniteWitness c) :
    ∃ σ : Γ →* G, (linearRep σ).IsSemisimpleRepresentation ∧ jointValue σ = c := by
  classical
  obtain ⟨n,_,a,ha⟩ := hc
  let I := Finset Γ × Finset (ExcursionWord Γ G J)
  choose r hs hb hm hw using fun i : I => ha i.1 i.2
  have mem (g : Γ) : ∀ᶠ i : I in atTop, g ∈ i.1 := by
    filter_upwards [eventually_ge_atTop (({g},∅) : I)] with i hi
    exact hi.1 (Finset.mem_singleton_self g)
  refine stabilize (l := atTop) hG h c r a ?_ (Eventually.of_forall hs) ?_ ?_
  · intro g z
    filter_upwards [mem g,mem z] with i u v
    exact hm i g u z v
  · intro g
    filter_upwards [mem g] with i u
    exact hb i g u
  intro w
  filter_upwards [eventually_ge_atTop ((∅,{w}) : I)] with i hi
  exact hw i w (hi.2 (Finset.mem_singleton_self w))

theorem to_finite (σ : Γ →* G) (hs : (linearRep σ).IsSemisimpleRepresentation) :
    FiniteWitness (jointValue (J := J) σ) := by
  classical
  obtain ⟨s,hu,hc,hb,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range (linearRep σ))
  choose a ha using fun i : Fin s.card => hu (s.equivFin.symm i).property
  have e : spanOf (σ ∘ a) = imageSpace (linearRep σ) := by
    unfold spanOf imageSpace
    rw [← hb]
    congr 1
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      change linearRep σ (a j) ∈ s
      rw [ha];exact (s.equivFin.symm j).property
    intro hx
    refine ⟨s.equivFin ⟨x,hx⟩,?_⟩
    change linearRep σ (a _) = x
    rw [ha,Equiv.symm_apply_apply]
  refine ⟨s.card,hc.le.trans (Submodule.finrank_le _),a,fun S T =>
    ⟨σ,⟨Γ,_,linearRep σ,hs,e.symm⟩,?_,fun g _ z _ => map_mul σ g z,fun _ _ => rfl⟩⟩
  intro g _
  rw [e]
  exact (imagePoint (linearRep σ) g).property
end GRTrace

namespace GRTrace
variable {V H : Type} [AddCommGroup V] [Module ℂ V] [Group H]
  (ρ : Representation ℂ H V)

def Stable (S : Submodule ℂ (Module.End ℂ V)) (U : Submodule ℂ V) : Prop :=
  ∀ X ∈ S, ∀ v ∈ U, X v ∈ U

def MatrixSpan (S : Submodule ℂ (Module.End ℂ V)) : Prop :=
  1 ∈ S ∧ (∀ X ∈ S, ∀ Y ∈ S, X * Y ∈ S) ∧
    ∀ U, Stable S U → ∃ W, Stable S W ∧ IsCompl U W

theorem stable_space (U : Subrepresentation ρ) : Stable (imageSpace ρ) U.toSubmodule := by
  intro X h v hv
  exact Submodule.span_induction (p := fun Y _ => Y v ∈ U.toSubmodule)
    (by rintro _ ⟨i,rfl⟩; exact U.apply_mem_toSubmodule i hv)
    (by simp) (fun _ _ _ _ ha hb => U.toSubmodule.add_mem ha hb)
    (fun c _ _ ha => U.toSubmodule.smul_mem c ha) h

def asRep {U : Submodule ℂ V} (h : Stable (imageSpace ρ) U) : Subrepresentation ρ :=
  ⟨U,fun g v hv => h _ (imagePoint ρ g).property v hv⟩

theorem matrix_semisimple (h : MatrixSpan (imageSpace ρ)) :
    ρ.IsSemisimpleRepresentation := by
  constructor
  intro U
  obtain ⟨W,hW,hc⟩ := h.2.2 _ (stable_space ρ U)
  exact ⟨asRep ρ hW, IsCompl.of_eq
    (Subrepresentation.toSubmodule_injective hc.inf_eq_bot)
    (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩

theorem image_mul (X) (hx : X ∈ imageSpace ρ) (Y) (hy : Y ∈ imageSpace ρ) :
    X * Y ∈ imageSpace ρ := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem _ k =>
      obtain ⟨a,rfl⟩ := k
      rw [← map_mul]
      exact (imagePoint ρ _).property
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add];exact (imageSpace ρ).add_mem ha hb
    | smul c _ _ ha => rw [mul_smul_comm];exact (imageSpace ρ).smul_mem c ha
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul];exact (imageSpace ρ).add_mem ha hb
  | smul c _ _ ha => rw [smul_mul_assoc];exact (imageSpace ρ).smul_mem c ha

theorem image_matrix (hs : ρ.IsSemisimpleRepresentation) : MatrixSpan (imageSpace ρ) := by
  refine ⟨by rw [← map_one ρ];exact (imagePoint ρ 1).property,image_mul ρ,?_⟩
  intro U hu
  obtain ⟨W,h⟩ := hs.exists_isCompl (asRep ρ hu)
  exact ⟨_,stable_space ρ W,IsCompl.of_eq
    (congrArg Subrepresentation.toSubmodule h.inf_eq_bot)
    (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩
end GRTrace

namespace GRTrace
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {S : Submodule ℂ (Module.End ℂ V)} {G : Subgroup (Module.End ℂ V)ˣ} {n : ℕ}

theorem inv_mem (h : MatrixSpan S) (g : (Module.End ℂ V)ˣ) (hg : g.val ∈ S) :
    (g⁻¹).val ∈ S := by
  let f : S →ₗ[ℂ] S := (LinearMap.mulLeft ℂ g.val).restrict (h.2.1 _ hg)
  have hi : Function.Injective f := by
    intro a b e
    have he : g.val * a.val = g.val * b.val := congrArg Subtype.val e
    exact Subtype.ext (g.isUnit.mul_right_inj.mp he)
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective hi ⟨1,h.1⟩
  have he : g.val * a.val = 1 := congrArg Subtype.val ha
  have eq : a.val = (g⁻¹).val := g.isUnit.mul_right_inj.mp (he.trans (Units.mul_inv g).symm)
  exact eq ▸ a.property

theorem matrix_iff (x : Fin n → G) : MatrixSpan (spanOf x) ↔ SemiSpan (spanOf x) := by
  constructor
  · intro h
    let H : Subgroup (Module.End ℂ V)ˣ :=
      { carrier := {g | g.val ∈ spanOf x}
        one_mem' := h.1
        mul_mem' := fun u v => h.2.1 _ u _ v
        inv_mem' := fun {g} => inv_mem h g }
    let ρ : Representation ℂ H V := (Units.coeHom _).comp H.subtype
    have e : imageSpace ρ = spanOf x := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨g,rfl⟩
        exact g.property
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (imagePoint ρ ⟨(x j).val,Submodule.subset_span (Set.mem_range_self j)⟩).property
    exact ⟨H,_,ρ,matrix_semisimple ρ (by rw [e];exact h),e⟩
  rintro ⟨H,_,ρ,hρ,e⟩
  rw [← e]
  exact image_matrix ρ hρ
end GRTrace

namespace GRTrace
open Filter ResearchSupport.Defs.Ramanujan.C3
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {G J : Subgroup (Module.End ℂ V)ˣ}

def MatrixWitness (c : ExcursionWord Γ G J → ℂ) : Prop :=
  ∃ n ≤ Module.finrank ℂ (Module.End ℂ V), ∃ a : Fin n → Γ,
    ∀ (S : Finset Γ) (T : Finset (ExcursionWord Γ G J)), ∃ r : Γ → G,
      MatrixSpan (spanOf (r ∘ a)) ∧
      (∀ g ∈ S, (r g).val.val ∈ spanOf (r ∘ a)) ∧
      (∀ g ∈ S, ∀ z ∈ S, r (g*z) = r g * r z) ∧
      ∀ w ∈ T, tupleEval w.test (fun j => (r (w.legs j)).val) = c w


theorem matrix_witness_iff (hG : UnitClosed G) (h : J ≤ G)
    (c : ExcursionWord Γ G J → ℂ) :
    MatrixWitness c ↔ ∃ σ : Γ →* G, (linearRep σ).IsSemisimpleRepresentation ∧
      c = jointValue σ := by
  have eq : MatrixWitness c ↔ FiniteWitness c := by
    unfold MatrixWitness FiniteWitness
    simp_rw [matrix_iff]
  rw [eq]
  constructor
  · intro u
    obtain ⟨σ,hσ,hc⟩ := from_finite hG h u
    exact ⟨σ,hσ,hc.symm⟩
  rintro ⟨σ,hσ,rfl⟩
  exact to_finite σ hσ
end GRTrace
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)
open GRTrace

theorem full_label_finite_iff (hf : BundleFinite k I J Λ)
    (comm : ∀ K i j, Commute (T K i) (T K j))
    (hi : SmoothIrreducible π) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)
    (E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι) :
    (∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz T s ∧ s.values = E) ↔
      OccurringValues k I J Λ hr hc hu hz T E ∧
      ActionTest B E ∧ Set.Finite {v : Place F | ¬ InertiaTrace B E v} ∧
      MatrixWitness E.readWord := by
  rw [occurring_label_iff k I J Λ hr hc hu hz T hf comm hi hne hℓ E,
    matrix_witness_iff (frame_closed B) B.sub]

end
end ResearchSupport.Defs.Ramanujan.C3









namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

def inc : invariantTuples G J n →ₐ[ℂ] regularTuples G n :=
  Subalgebra.inclusion (fun _ hx => hx.1)

theorem fixed (q : invariantTuples G J n) (a b : G) (ha : a.val ∈ J) (hb : b.val ∈ J) :
    doubleShift a b (inc q) = inc q :=
  Subtype.ext (funext (q.property.2 a b ha hb))

def shift (a b : G) : regularTuples G n →ₐ[ℂ] regularTuples G n where
  toFun := doubleShift a b
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable [Module.Finite ℂ A]
theorem fixed_mod (hd : SplitFiniteTranslations G J n)
    (U : Submodule ℂ (regularTuples G n)) (hu : DoubleStable J U)
    (q : regularTuples G n)
    (h : ∀ a b : G, a.val ∈ J → b.val ∈ J → doubleShift a b q - q ∈ U) :
    ∃ v : invariantTuples G J n, q - inc v ∈ U := by
  have hw := stable_doubleSpan (J := J) q
  obtain ⟨V,hv,hc,e⟩ := hd (doubleSpan q) (finite_doubleSpan q) hw (U ⊓ doubleSpan q)
    inf_le_right (fun a b ha hb f hf => ⟨hu a b ha hb f hf.1,hw a b ha hb f hf.2⟩)
  obtain ⟨u,hu',v,hv',eq⟩ := Submodule.mem_sup.mp
    (show q ∈ (U ⊓ doubleSpan q) ⊔ V by rw [e];exact mem_doubleSpan q)
  have fix (a b : G) (ha : a.val ∈ J) (hb : b.val ∈ J) : doubleShift a b v = v := by
    have t := V.sub_mem (hv a b ha hb v hv') hv'
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hc _ _ t
    refine ⟨?_,(show V ≤ doubleSpan q by exact e ▸ le_sup_right) t⟩
    have hh := h a b ha hb
    rw [← eq,show doubleShift a b (u+v) = doubleShift a b u + doubleShift a b v from rfl,
      add_sub_add_comm] at hh
    exact (U.add_mem_iff_right (U.sub_mem (hu a b ha hb u hu'.1) hu'.1)).mp hh
  refine ⟨⟨v.val,v.property,fun a b ha hb x => congrArg (fun f => f.val x) (fix a b ha hb)⟩,?_⟩
  change q - v ∈ U
  rw [← eq,add_sub_cancel_right]
  exact hu'.1
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

variable (χ : invariantTuples G J n →ₐ[ℂ] ℂ)

def Good (I : Ideal (regularTuples G n)) : Prop :=
  DoubleStable J (I.restrictScalars ℂ) ∧ ∀ f, inc f ∈ I → χ f = 0

theorem good_empty : Good χ (Ideal.span ∅) := by
  rw [Ideal.span_empty]
  constructor
  · intro a b _ _ f hf
    have e : f = 0 := hf
    rw [e]
    exact (shift a b).map_zero
  intro f hf
  have e : inc f = 0 := hf
  rw [show f = 0 from Subtype.ext (congrArg (fun q : regularTuples G n => q.val) e),map_zero]

variable [Module.Finite ℂ A]
theorem good_insert (hd : SplitFiniteTranslations G J n)
    {S : Set (regularTuples G n)} (ih : Good χ (Ideal.span S))
    (f : invariantTuples G J n) (hf : χ f = 0) :
    Good χ (Ideal.span (insert (inc f) S)) := by
  let I := Ideal.span S
  have hs (a b : G) (ha : a.val ∈ J) (hb : b.val ∈ J) (q : regularTuples G n) :
      doubleShift a b (q * inc f) = doubleShift a b q * inc f := by
    rw [show doubleShift a b (q * inc f) = doubleShift a b q * doubleShift a b (inc f) from rfl,
      fixed f a b ha hb]
  constructor
  · intro a b ha hb q hq
    obtain ⟨u,z,hz,rfl⟩ := Ideal.mem_span_insert.mp hq
    apply Ideal.mem_span_insert.mpr
    exact ⟨doubleShift a b u,_,ih.1 a b ha hb z hz,congrArg (· + doubleShift a b z) (hs a b ha hb u)⟩
  intro y hy
  obtain ⟨q,z,hz,e⟩ := Ideal.mem_span_insert.mp hy
  let U := (I.restrictScalars ℂ).comap (LinearMap.mulRight ℂ (inc f))
  have hu : DoubleStable J U := by
    intro a b ha hb p hp
    change doubleShift a b p * inc f ∈ I
    rw [← hs a b ha hb p]
    exact ih.1 a b ha hb _ hp
  obtain ⟨v,hv⟩ := fixed_mod hd U hu q (by
    intro a b ha hb
    change (doubleShift a b q - q) * inc f ∈ I
    rw [sub_mul,← hs a b ha hb,eq_sub_of_add_eq e.symm]
    change shift a b (inc y - z) - (inc y - z) ∈ I
    rw [map_sub,show shift a b (inc y) = inc y from fixed y a b ha hb,sub_sub_sub_cancel_left]
    exact I.sub_mem hz (ih.1 a b ha hb z hz))
  have h := ih.2 (y - v*f) (by
    rw [map_sub,map_mul,e,add_sub_right_comm,← sub_mul]
    exact I.add_mem hv hz)
  simpa only [map_sub,map_mul,hf,mul_zero,sub_zero] using h
end
end GRPoint

namespace GRPoint
open ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

variable [Module.Finite ℂ A] (χ : invariantTuples G J n →ₐ[ℂ] ℂ)

theorem point (hp : HasTuplePoints G n) (hd : SplitFiniteTranslations G J n) :
    ∃ x : Fin n → G, ∀ f : invariantTuples G J n, f.val x = χ f := by
  classical
  let S := inc '' {f | χ f = 0}
  let _ := regular_finite_type G n
  have : IsNoetherianRing (regularTuples G n) := Algebra.FiniteType.isNoetherianRing ℂ _
  have hg (s : Finset (regularTuples G n)) (h : (s : Set _) ⊆ S) :
      Good χ (Ideal.span (s : Set _)) := by
    induction s using Finset.induction_on with
    | empty => simpa using good_empty χ
    | @insert a s _ ih =>
      obtain ⟨f,hf,rfl⟩ := h (Finset.mem_insert_self a s)
      rw [Finset.coe_insert]
      exact good_insert χ hd (ih (fun _ e => h (Finset.mem_insert_of_mem e))) f hf
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (IsNoetherian.noetherian (Ideal.span S))
  have hI : Ideal.span S ≠ ⊤ := by
    intro e
    have z := (hg s hs).2 1 (by rw [← show Ideal.span S = Ideal.span (s : Set _) from he,e];trivial)
    exact one_ne_zero ((map_one χ).symm.trans z)
  obtain ⟨M,hm,hl⟩ := Ideal.exists_le_maximal _ hI
  obtain ⟨x,hx⟩ := hp M hm
  refine ⟨x,fun f => sub_eq_zero.mp ?_⟩
  let z := f - algebraMap ℂ _ (χ f)
  have hz : χ z = 0 := by simp [z]
  exact hx (inc z) (hl (Ideal.subset_span ⟨z,hz,rfl⟩))
end
end GRPoint

namespace GRPoint
open GRTrace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {Γ V : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ} {n : ℕ}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (E : ExcursionValues G J Γ ℓ ι)

def Represents (t : Fin n → Γ) (x : Fin n → G) : Prop :=
  ∀ f : invariantTuples G J n, f.val x = E.value n t f

theorem substitute {t : Fin n → Γ} {x : Fin n → G} (h : Represents E t x)
    {m : ℕ} (u : Fin m → LegExpr n) :
    Represents E (LegExpr.applyTo u t) (LegExpr.applyTo u x) := by
  intro f
  rw [← E.substitution u t f]
  exact h (LegExpr.pull G J u f)

theorem slot {t : Fin n → Γ} {x : Fin n → G} (h : Represents E t x)
    (j : Fin n) : Represents E (fun _ : Fin 1 => t j) (fun _ => x j) :=
  substitute E h (fun _ => .slot j)

theorem normalize (B : DualFrame Γ V) (D : ExcursionValues B.G B.J Γ ℓ ι)
    (ha : ∀ f : invariantTuples B.G B.J 1,
      (∀ x, f.val x = 1 ↔ B.proj (x 0) = B.action 1) → D.value 1 (fun _ => 1) f = 1)
    (hd : SplitFiniteTranslations B.G B.J n) (t : Fin n → Γ) (j : Fin n) (hj : t j = 1) :
    ∃ x : Fin n → B.G, x j = 1 ∧ Represents D t x := by
  let _ := B.groupDelta
  obtain ⟨x,hx⟩ := point (D.value n t) (frame_points B n) hd
  obtain ⟨f,hf⟩ := component_test B (B.action 1)
  have e := slot D (t := t) hx j f
  rw [hj,ha f hf] at e
  have hy : B.proj (x j) = 1 := ((hf _).mp e).trans (map_one _)
  have hm := (B.kernel _).mp hy
  refine ⟨fun k => x k * (x j)⁻¹,mul_inv_cancel _,fun u => ?_⟩
  have p := u.property.2 1 ((x j)⁻¹) B.J.one_mem (B.J.inv_mem hm) x
  simp only [one_mul] at p
  exact p.trans (hx u)
end
end GRPoint

namespace GRPoint
open GRTrace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {Γ V : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ} {n : ℕ}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (E : ExcursionValues G J Γ ℓ ι)

omit [TopologicalSpace Γ] [Module.Finite ℂ V] in
theorem word_pair (t : Fin n → Γ) (x : Fin n → G) (j : Fin n) (hj : t j = 1) (hx : x j = 1)
    (z : Γ × G) (hz : z ∈ Subgroup.closure (Set.range fun k => (t k,x k))) :
    ∃ u : LegExpr n, LegExpr.read t u = z.1 ∧ LegExpr.read x u = z.2 := by
  induction hz using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨.slot i,rfl,rfl⟩
  | one => exact ⟨.slot j,hj,hx⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u,hu,ku⟩ := ha
    obtain ⟨v,hv,kv⟩ := hb
    exact ⟨.triple u (.slot j) v,by simp [LegExpr.read,hj,hu,hv],by simp [LegExpr.read,hx,ku,kv]⟩
  | inv a _ ha =>
    obtain ⟨u,hu,ku⟩ := ha
    exact ⟨.triple (.slot j) u (.slot j),by simp [LegExpr.read,hj,hu],by simp [LegExpr.read,hx,ku]⟩

def Reads (H : Subgroup (Γ × G)) : Prop :=
  ∀ m (y : Fin m → H), Represents E (fun k => (y k).val.1) (fun k => (y k).val.2)

theorem of_tuple {t : Fin n → Γ} {x : Fin n → G} (j : Fin n) (hj : t j = 1) (hx : x j = 1)
    (h : Represents E t x) :
    Reads E (Subgroup.closure (Set.range fun k => (t k,x k))) := by
  intro m y
  choose u hu ku using fun k => word_pair t x j hj hx (y k).val (y k).property
  have et : LegExpr.applyTo u t = _ := funext hu
  have ex : LegExpr.applyTo u x = _ := funext ku
  rw [← et,← ex]
  exact substitute E h u

abbrev right (H : Subgroup (Γ × G)) : H →* G := (MonoidHom.snd Γ G).comp H.subtype

def value (g : Γ) : ℂ := E.value 2 (pairLegs g) (pairTrace G J)

theorem trace_read {H : Subgroup (Γ × G)} (h : Reads E H) (x : H) :
    LinearMap.trace ℂ V (linearRep (right H) x) = value E x.val.1 := by
  have e := h 2 (pairLegs x) (pairTrace G J)
  have a : (fun j => (pairLegs x j).val.1) = pairLegs x.val.1 := by
    funext j; unfold pairLegs; split <;> rfl
  rw [a] at e
  change LinearMap.trace ℂ V ((pairLegs x 0).val.2 * ((pairLegs x 1).val.2)⁻¹).val.val = _ at e
  simp only [pairLegs,ite_true,one_ne_zero,ite_false,Subgroup.coe_one,Prod.snd_one,inv_one,mul_one] at e
  exact e
end
end GRPoint

namespace GRPoint
open GRTrace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {Γ V : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ} {n : ℕ}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (E : ExcursionValues G J Γ ℓ ι)

abbrev op (H : Subgroup (Γ × G)) := linearRep (right H)
def Valid (H : Subgroup (Γ × G)) : Prop :=
  Reads E H ∧ (op H).IsSemisimpleRepresentation

variable {E} {H L : Subgroup (Γ × G)}
theorem detects (h : Valid E H) : Detects (op H) :=
  Conjectures.GeneralizedRamanujan.SemisimpleTraceDetection _ _ _ h.2

theorem unique (h : Valid E H) {x y : H} (e : x.val.1 = y.val.1) : x.val.2 = y.val.2 := by
  have eq : op H (x * y⁻¹) = 1 := by
    apply trace_eq_one _ (detects h)
    intro a
    rw [trace_read E h.1,trace_read E h.1]
    simp [e]
  apply mul_inv_eq_one.mp
  exact Subtype.ext (Units.ext eq)

omit [TopologicalSpace Γ] in
theorem anchors (H : Subgroup (Γ × G)) :
    ∃ n : ℕ, n = Module.finrank ℂ (imageSpace (op H)) ∧ ∃ a : Fin n → H,
      spanOf (right H ∘ a) = imageSpace (op H) ∧ LinearIndependent ℂ (op H ∘ a) := by
  classical
  obtain ⟨s,hu,hc,hb,hi⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range (op H))
  choose a ha using fun i : Fin s.card => hu (s.equivFin.symm i).property
  refine ⟨s.card,hc,a,?_,?_⟩
  · unfold spanOf imageSpace
    rw [← hb]
    congr 1
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      change op H (a j) ∈ s
      rw [ha];exact (s.equivFin.symm j).property
    intro hx
    refine ⟨s.equivFin ⟨x,hx⟩,?_⟩
    change op H (a _) = x
    rw [ha,Equiv.symm_apply_apply]
  rw [show op H ∘ a = (fun i : (s : Set _) => id i.val) ∘ s.equivFin.symm from funext ha]
  exact hi.linearIndependent.comp _ s.equivFin.symm.injective

theorem independent (h : Valid E H) (k : Reads E L) (a : Fin n → H) (b : Fin n → L)
    (e : ∀ i, (a i).val.1 = (b i).val.1)
    (hs : spanOf (right H ∘ a) = imageSpace (op H))
    (hi : LinearIndependent ℂ (op H ∘ a)) : LinearIndependent ℂ (op L ∘ b) := by
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hc
  apply hi c
  have ht : SemiSpan (spanOf (right H ∘ a)) := ⟨H,_,op H,h.2,hs.symm⟩
  change lin c (right H ∘ a) = 0
  change lin c (right L ∘ b) = 0 at hc
  apply equal_on_span ht (lin_mem _ _) (Submodule.zero_mem _)
  intro j
  rw [lin_trace,zero_mul,map_zero]
  have z := lin_trace c (right L ∘ b) (op L (b j))
  rw [hc,zero_mul,map_zero] at z
  refine Eq.trans ?_ z.symm
  apply Finset.sum_congr rfl
  intro i _
  change c i * LinearMap.trace ℂ V (op H (a i) * op H (a j)) =
    c i * LinearMap.trace ℂ V (op L (b i) * op L (b j))
  rw [← map_mul,← map_mul,trace_read E h.1,trace_read E k]
  simp only [Subgroup.coe_mul,Prod.fst_mul,e]
end
end GRPoint

namespace GRPoint
open GRTrace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {Γ V : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ} {n : ℕ}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (E : ExcursionValues G J Γ ℓ ι)

def LocalGraphs : Prop :=
  ∀ S : Finset Γ, ∃ H : Subgroup (Γ × G), Valid E H ∧ ∀ g ∈ S, ∃ a : H, a.val.1 = g

abbrev size (H : Subgroup (Γ × G)) := Module.finrank ℂ (imageSpace (op H))

theorem largest (h : LocalGraphs E) :
    ∃ H : Subgroup (Γ × G), Valid E H ∧ ∀ L, Valid E L → size L ≤ size H := by
  classical
  let P := fun n => ∃ H : Subgroup (Γ × G), Valid E H ∧ size H = n
  have bound (H : Subgroup (Γ × G)) : size H ≤ Module.finrank ℂ (Module.End ℂ V) :=
    Submodule.finrank_le _
  obtain ⟨H,hH,_⟩ := h ∅
  obtain ⟨M,hm,e⟩ := Nat.findGreatest_spec (P := P) (bound H) ⟨H,hH,rfl⟩
  exact ⟨M,hm,fun L hL => e.symm ▸ Nat.le_findGreatest (P := P) (bound L) ⟨L,hL,rfl⟩⟩

theorem extend_basis (h : LocalGraphs E)
    {H : Subgroup (Γ × G)} (hH : Valid E H) (hmax : ∀ L, Valid E L → size L ≤ size H)
    (a : Fin n → H) (hn : n = size H)
    (hs : spanOf (right H ∘ a) = imageSpace (op H))
    (hi : LinearIndependent ℂ (op H ∘ a)) (S : Finset Γ) :
    ∃ (L : Subgroup (Γ × G)) (d : Γ → L), Valid E L ∧
      (∀ g ∈ S, (d g).val.1 = g) ∧
      spanOf (right L ∘ (fun i => d (a i).val.1)) = imageSpace (op L) := by
  classical
  let U := S ∪ Finset.univ.image (fun i => (a i).val.1)
  obtain ⟨L,k,p⟩ := h U
  have ex (g : Γ) : ∃ z : L, g ∈ U → z.val.1 = g := by
    by_cases hg : g ∈ U
    · obtain ⟨z,hz⟩ := p g hg
      exact ⟨z,fun _ => hz⟩
    exact ⟨1,fun ht => False.elim (hg ht)⟩
  choose d hd using ex
  let b := fun i => d (a i).val.1
  have hb : LinearIndependent ℂ (op L ∘ b) :=
    independent hH k.1 a b (fun i => (hd _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).symm) hs hi
  refine ⟨L,d,k,fun g hg => hd g (Finset.mem_union_left _ hg),?_⟩
  change Submodule.span ℂ (Set.range (op L ∘ b)) = imageSpace (op L)
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  rw [finrank_span_eq_card hb,Fintype.card_fin,hn]
  exact hmax L k
end
end GRPoint

namespace GRPoint
open GRTrace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {Γ V : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ} {n : ℕ}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (E : ExcursionValues G J Γ ℓ ι)

theorem matrix_witness (h : LocalGraphs E) : MatrixWitness E.readWord := by
  classical
  obtain ⟨H,hH,hm⟩ := largest E h
  obtain ⟨n,hn,a,hs,hi⟩ := anchors H
  refine ⟨n,hn.le.trans (Submodule.finrank_le _),fun i => (a i).val.1,?_⟩
  intro S T
  let P := S.biUnion (fun g => S.image (fun z => g*z))
  let W := T.biUnion (fun w => Finset.univ.image w.legs)
  obtain ⟨L,d,k,hd,e⟩ := extend_basis E h hH hm a hn hs hi (S ∪ P ∪ W)
  have hd' (g) (hg : g ∈ S) := hd g (Finset.mem_union_left _ (Finset.mem_union_left _ hg))
  refine ⟨right L ∘ d,?_,?_,?_,?_⟩
  · change MatrixSpan (spanOf (right L ∘ (fun i => d (a i).val.1)))
    rw [e]
    exact image_matrix _ k.2
  · intro g _
    change op L (d g) ∈ spanOf (right L ∘ (fun i => d (a i).val.1))
    rw [e]
    exact (imagePoint (op L) _).property
  · intro g hg z hz
    have m : g*z ∈ P := Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_image_of_mem _ hz⟩
    change (d (g*z)).val.2 = (d g * d z).val.2
    apply unique k
    rw [hd _ (Finset.mem_union_left _ (Finset.mem_union_right _ m)),Subgroup.coe_mul,Prod.fst_mul,
      hd' g hg,hd' z hz]
  intro w hw
  have l := k.1 w.arity (fun j => d (w.legs j)) w.asTest
  have eh : (fun j => (d (w.legs j)).val.1) = w.legs := by
    funext j
    exact hd _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨w,hw,Finset.mem_image_of_mem w.legs (Finset.mem_univ j)⟩))
  rw [eh] at l
  exact l

theorem global_graph (h : J ≤ G) (σ : Γ →* G) (hs : (linearRep σ).IsSemisimpleRepresentation)
    (he : E.readWord = jointValue σ) : LocalGraphs E := by
  let H := (MonoidHom.id Γ).prod σ
  intro _
  refine ⟨H.range,⟨?_,?_⟩,fun g _ => ⟨⟨H g,g,rfl⟩,rfl⟩⟩
  · intro m y f
    let t := fun i => (y i).val.1
    have e := congrFun he (wordOfTest h f t)
    rw [wordOfTest_value] at e
    have ey : (fun k => (y k).val.2) = σ ∘ t := by
      funext k
      obtain ⟨a,ha⟩ := (y k).property
      change (y k).val.2 = σ (y k).val.1
      rw [← ha];rfl
    rw [ey]
    change E.value m t (wordOfTest h f t).asTest = _ at e
    rw [show (wordOfTest h f t).asTest = f from Subtype.ext (test_roundtrip _ _ _)] at e
    exact e.symm
  apply semisimple_of_span _ hs
  unfold imageSpace
  congr 1
  ext X
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨H g,g,rfl⟩,rfl⟩
  rintro ⟨⟨z,g,rfl⟩,rfl⟩
  exact ⟨g,rfl⟩
end
end GRPoint

namespace GRPoint
open GRTrace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {Γ V : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {G J : Subgroup (Module.End ℂ V)ˣ} {n : ℕ}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (E : ExcursionValues G J Γ ℓ ι)

def SemiTuple (x : Fin n → G) : Prop :=
  (linearRep (Subgroup.closure (Set.range x)).subtype).IsSemisimpleRepresentation

def ReduceTuples (G J : Subgroup (Module.End ℂ V)ˣ) : Prop :=
  ∀ m (x : Fin m → G) (j : Fin m), x j = 1 →
    ∃ y : Fin m → G, y j = 1 ∧ SemiTuple y ∧
      ∀ f : invariantTuples G J m, f.val y = f.val x

omit [Module.Finite ℂ V] [TopologicalSpace Γ] in
theorem semi_pair (t : Fin n → Γ) (x : Fin n → G) (hx : SemiTuple x) :
    (op (Subgroup.closure (Set.range fun i => (t i,x i)))).IsSemisimpleRepresentation := by
  let H := Subgroup.closure (Set.range fun i => (t i,x i))
  let K := Subgroup.closure (Set.range x)
  have e : H.map (MonoidHom.snd Γ G) = K := by
    unfold H K
    rw [MonoidHom.map_closure,← Set.range_comp]
    rfl
  apply semisimple_of_span _ hx
  unfold imageSpace
  congr 1
  ext X
  constructor
  · rintro ⟨⟨g,hg⟩,rfl⟩
    obtain ⟨z,hz,rfl⟩ := Subgroup.mem_map.mp (e.symm ▸ (show g ∈ K from hg) :
      g ∈ H.map (MonoidHom.snd Γ G))
    exact ⟨⟨z,hz⟩,rfl⟩
  rintro ⟨z,rfl⟩
  have hz : z.val.2 ∈ K := by rw [← e];exact Subgroup.mem_map.mpr ⟨z.val,z.property,rfl⟩
  exact ⟨⟨z.val.2,hz⟩,rfl⟩

theorem local_graphs (B : DualFrame Γ V) (D : ExcursionValues B.G B.J Γ ℓ ι)
    (ha : ∀ f : invariantTuples B.G B.J 1,
      (∀ x, f.val x = 1 ↔ B.proj (x 0) = B.action 1) → D.value 1 (fun _ => 1) f = 1)
    (hd : ∀ m, SplitFiniteTranslations B.G B.J m) (hs : ReduceTuples B.G B.J) :
    LocalGraphs D := by
  classical
  intro S
  let T := insert (1 : Γ) S
  let t := fun i => (T.equivFin.symm i).val
  let j := T.equivFin ⟨1,Finset.mem_insert_self _ _⟩
  have hj : t j = 1 := by simp [t,j]
  obtain ⟨x,hx,hv⟩ := normalize B D ha (hd T.card) t j hj
  obtain ⟨y,hy,hr,he⟩ := hs _ x j hx
  refine ⟨_,⟨of_tuple D j hj hy (fun f => (he f).trans (hv f)),semi_pair t y hr⟩,?_⟩
  intro g hg
  let i := T.equivFin ⟨g,Finset.mem_insert_of_mem hg⟩
  exact ⟨⟨(t i,y i),Subgroup.subset_closure (Set.mem_range_self i)⟩,
    show t i = g by simp [t,i]⟩
end
end GRPoint

namespace GRPoint
open GRTrace ResearchSupport.Defs.Ramanujan.C3 Field
noncomputable section
variable {F V U : Type} [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup U] [Module ℂ U]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (B : DualFrame (absoluteGaloisGroup F) V)
  (T : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ U)

def ComponentLaw : Prop :=
  ∀ g : absoluteGaloisGroup F, ∃ f : invariantTuples B.G B.J 1,
    (∀ x, f.val x = 1 ↔ B.proj (x 0) = B.action g) ∧
    IsNilpotent (operatorTest T B.sub (fun _ => g) f - 1)

def InertiaLaw : Prop :=
  ∃ S : Set (Place F), S.Finite ∧ ∀ v ∉ S, ∀ A : ValuationSubring (AlgebraicClosure F),
    Above v A → ∀ g : A.inertiaSubgroup F, ∀ a : absoluteGaloisGroup F,
      IsNilpotent (operatorTest T B.sub (pairLegs ((show absoluteGaloisGroup F from g.val.val) * a))
        (pairTrace B.G B.J) - operatorTest T B.sub (pairLegs a) (pairTrace B.G B.J))

theorem read_laws (hd : SplitFiniteTranslations B.G B.J 1)
    (r : OperatorRelations T B.sub ι) (hc : ComponentLaw B T) (hu : InertiaLaw B T)
    (χ : wordAlgebra T →ₐ[ℂ] ℂ) :
    ActionTest B (r.values χ) ∧ Set.Finite {v : Place F | ¬ InertiaTrace B (r.values χ) v} := by
  constructor
  · intro g f hf
    obtain ⟨p,hp,hn⟩ := hc g
    obtain ⟨x,hx⟩ := point ((r.values χ).value 1 (fun _ => g)) (frame_points B _) hd
    have e := (hn.map χ).eq_zero
    rw [map_sub,map_one,sub_eq_zero] at e
    rw [← hx]
    exact (hf x).mpr ((hp x).mp ((hx p).trans e))
  obtain ⟨S,hs,h⟩ := hu
  apply hs.subset
  intro v hv
  by_contra e
  apply hv
  intro A hA g a
  have z := ((h v e A hA g a).map χ).eq_zero
  rw [map_sub,sub_eq_zero] at z
  exact z
end
end GRPoint

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)
open GRTrace


open GRPoint
variable (D : ∀ t, SplitFiniteTranslations B.G B.J t) (hs : ReduceTuples B.G B.J)

include D hs in
theorem full_occurrence_iff (hf : BundleFinite k I J Λ)
    (comm : ∀ K i j, Commute (T K i) (T K j))
    (hi : SmoothIrreducible π) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)
    (E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι) :
    (∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz T s ∧ s.values = E) ↔
      OccurringValues k I J Λ hr hc hu hz T E ∧ ActionTest B E ∧
        Set.Finite {v : Place F | ¬ InertiaTrace B E v} := by
  rw [full_label_finite_iff k I J Λ hr hc hu hz T hf comm hi hne hℓ E]
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,?_⟩
  rintro ⟨ho,ha,hu'⟩
  exact ⟨ho,ha,hu',matrix_witness E (local_graphs B E (ha 1) (D) hs)⟩

include D hs in
theorem generic_label_exists (hf : BundleFinite k I J Λ)
    (r : ∀ L, OperatorRelations (T L) B.sub ι) (hπ : SmoothAdmissibleUnitary π)
    (hg : GloballyGeneric G k π e) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)
    (K : BundleLevel G.group.adelic)
    (ht : ∀ E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι,
      OccurringValues k I J Λ hr hc hu hz T E →
        ActionTest B E ∧ Set.Finite {v : Place F | ¬ InertiaTrace B E v}) :
    ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz T s := by
  obtain ⟨E,hE⟩ := generic_occurring k I J Λ hr hc hu hz T hf r hπ hg K
  obtain ⟨s,h,_⟩ := (full_occurrence_iff k I J Λ hr hc hu hz T D hs hf
    (fun L => (r L).commute) hπ.1 hne hℓ E).mpr ⟨hE,ht E hE⟩
  exact ⟨s,h⟩

end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)
open GRTrace


open GRPoint
variable (D : ∀ t, SplitFiniteTranslations B.G B.J t) (hs : ReduceTuples B.G B.J)


variable (hf : BundleFinite k I J Λ) (r : ∀ L, OperatorRelations (T L) B.sub ι)
    (ha : ∀ L, ComponentLaw B (T L)) (hi : ∀ L, InertiaLaw B (T L))
    (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)

include D hf r ha hi in
theorem occurrence_laws (E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι)
    (he : OccurringValues k I J Λ hr hc hu hz T E) :
    ActionTest B E ∧ Set.Finite {v : Place F | ¬ InertiaTrace B E v} := by
  obtain ⟨L,P,hP,x,hx⟩ := he
  let _ := hf L
  obtain ⟨χ,hχ,_⟩ := (r L).joint_projection (r L).commute E.readWord P hP
    (embedCusp k I J Λ L.group hr hc hu hz L.op x) hx
  rw [← ExcursionValues.read_injective B.sub hχ]
  exact read_laws B _ (D 1) (r L) (ha L) (hi L) χ

include D hs hf r ha hi hπ hne hℓ in
theorem full_spectrum :
    {E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι |
      OccurringValues k I J Λ hr hc hu hz T E} =
      GlobalLabel.values '' {s : GlobalLabel F ℓ ι B |
        AppearsSomewhere k I J Λ hr hc hu hz T s} := by
  ext E
  exact (show OccurringValues k I J Λ hr hc hu hz T E ↔
      ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz T s ∧ s.values = E by
    rw [full_occurrence_iff k I J Λ hr hc hu hz T D hs hf (fun L => (r L).commute) hπ.1 hne hℓ]
    exact ⟨fun h => ⟨h,occurrence_laws k I J Λ hr hc hu hz T D hf r ha hi E h⟩,And.left⟩)

include D hs hf r ha hi hπ hne hℓ in
theorem generic_full_spectrum (hg : GloballyGeneric G k π e)
    (K : BundleLevel G.group.adelic)
    (compat : BundleCompatible k I J Λ T) (hecke : BundleHecke k I J Λ T) :
    let S := GlobalLabel.values '' {s : GlobalLabel F ℓ ι B |
      AppearsSomewhere k I J Λ hr hc hu hz T s}
    S.Finite ∧ S.Nonempty := by
  have h := generic_finite_nonempty k I J Λ hr hc hu hz T hf r hπ hg K compat hecke
  dsimp only at h
  rw [full_spectrum k I J Λ hr hc hu hz T D hs hf r ha hi hπ hne hℓ] at h
  exact h

end
end ResearchSupport.Defs.Ramanujan.C3
