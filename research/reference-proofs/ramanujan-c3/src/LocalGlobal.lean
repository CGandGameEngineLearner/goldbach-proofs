import Part09
import CanonicalCenter
/- EDGE-Public, II V1 and IV C3.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/

/- EDGE II V1 and IV C3. Fixed-arity tests and uniqueness of a pure completion.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} (D : BasedDual G B r)
  {p : PlaceLift v} (P Q : LocalWD p.frame (localDual B p))

include D in
theorem based_fixed_weil (he : ∀ w : ExcursionWord p.weil B.G B.J,
    w.arity = 2 * Module.finrank ℂ (Module.End ℂ (Fin m → ℂ)) →
      jointValue P.r w = jointValue Q.r w) :
    ∃ g : (localDual B p).G, g.val ∈ B.J ∧ ∀ w, g * P.r w * g⁻¹ = Q.r w := by
  let : IsDomain (regularTuples (localDual B p).J 1) := WeilRigidity.neutral_domain B D.red.2.1
  exact fixed_arity_conjugacy P.r Q.r B.sub (frame_points B _) (Reynolds.based_split D _)
    (P.spanning_of_weil_orbit (WeilRigidity.closed_weil_orbit P))
    (Q.spanning_of_weil_orbit (WeilRigidity.closed_weil_orbit Q)) he

include D in
theorem based_fixed_pure_iff (hp : PureZero P) (hq : PureZero Q) :
    Matches P Q ↔ ∀ w : ExcursionWord p.weil B.G B.J,
    w.arity = 2 * Module.finrank ℂ (Module.End ℂ (Fin m → ℂ)) →
      jointValue P.r w = jointValue Q.r w := by
  constructor
  · rintro ⟨g,hg,hw,_⟩ w _
    exact congrFun (jointValue_conj P.r Q.r g hg hw) w
  intro he
  exact PureCompletionUniqueness _ _ _ _ P Q hp hq (based_fixed_weil D P Q he)

include D in
theorem pure_word_unique {A : Type} [Group A] [TopologicalSpace A]
    (T : ExcursionWord p.weil B.G B.J → BernsteinOperator A)
    (M : SmoothModule A) [Nontrivial M.V]
    (hp : PureZero P) (hq : PureZero Q) (tp : LocalWordTest T M P) (tq : LocalWordTest T M Q) :
    Matches P Q := by
  apply (based_fixed_pure_iff D P Q hp hq).mpr
  exact fun w _ => congrFun (same_joint_values (D := p.frame) (B := localDual B p) (P := P) (Q := Q) T M tp tq) w

#print axioms based_fixed_weil
#print axioms based_fixed_pure_iff
#print axioms pure_word_unique
end
end ResearchSupport.Defs.Ramanujan.C3

/- EDGE IV C3, full parameters after the central degree correction.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (C : PinnedAction D)
  {v : Place F} (p : PlaceLift v) {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))

def DegreeWords : Prop :=
  ∀ b : ExcursionWord p.weil B.G B.J,
    b.arity = 2 * Module.finrank ℂ (Module.End ℂ (Fin m → ℂ)) →
    jointValue (s.σ.comp p.toGlobal) b =
      jointValue Q.r (d.degreeWord p (Reynolds.based_orbit D).generates b)

def FullDegreeAgreement : Prop :=
  ∃! P, WDRestriction s p t P ∧
    (∃ g : B.G, g.val ∈ B.J ∧
      (∀ w, g * (show B.G from P.r w) * g⁻¹ =
        d.shiftedWeil p C (Reynolds.based_orbit D).generates Q.r w) ∧
      conjMap g.val P.N = Q.N) ∧
    TwistedMatch s p t (d.element ^ (placeDegree k v : ℤ)) (fun w => (Q.r w).val) Q.N

theorem words_iff_full (hp : ∀ P, WDRestriction s p t P → PureZero P) (hq : Q.openOrbit) :
    DegreeWords d p s Q ↔ FullDegreeAgreement d C p s t Q := by
  let _ : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  obtain ⟨P,hw,hu⟩ := local_monodromy p t s k
  have op := hp P hw
  have gen := (Reynolds.based_orbit D).generates
  have nz := KummerInertiaNonzero F v p ℓ t ι
  have h := FrobeniusUnipotentCentralizer F v p ℓ t ι nz (Fin m → ℂ) B s P hw
  have he := hw.split_words op (fun i _ => Reynolds.based_split D i) h.1 h.2
  constructor
  · intro eq
    let : IsDomain (regularTuples (localDual B p).J 1) := WeilRigidity.neutral_domain B D.red.2.1
    have hs : ClosedSpanningTuples (d.shiftedWeil p C gen Q.r) B.J := by
      refine Q.shifted_spanning _ (d.shift p) ?_ (fun _ => rfl) ?_ (WeilRigidity.closed_weil_orbit Q)
      · intro w a ha
        exact Subtype.ext (d.shift_central gen p w a.val ha).eq
      · intro w
        apply Subtype.ext
        change d.weilValue p w.val * (Q.r w.val).val = _
        rw [d.onInertia,one_mul]
    obtain ⟨a,ha,ea⟩ := fixed_arity_conjugacy (show p.weil →* B.G from P.r)
      (d.shiftedWeil p C gen Q.r) B.sub (frame_points B _) (Reynolds.based_split D _)
      (P.spanning_of_weil_orbit (WeilRigidity.closed_weil_orbit P)) hs
      (fun b hb => (congrFun he b).symm.trans ((eq b hb).trans (d.degreeWord_value C gen p Q b)))
    obtain ⟨g,hg,eg,en⟩ := P.pure_shift_match Q (d.shift p) (d.shift_central gen p) op hq a ha ea
    exact ⟨P,⟨hw,⟨g,hg,eg,en⟩,d.twisted_of_weil C gen p s t P Q hw op hq g hg eg⟩,
      fun R hR => hu R hR.1⟩
  rintro ⟨R,⟨hr,⟨g,hg,eg,_⟩,_⟩,_⟩ b _
  obtain rfl := hu R hr
  exact (congrFun he b).trans ((congrFun (jointValue_conj (show p.weil →* B.G from R.r)
    (d.shiftedWeil p C gen Q.r) g hg eg) b).trans (d.degreeWord_value C gen p Q b).symm)

#print axioms words_iff_full
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Integration Conjectures.GeneralizedRamanujan

theorem pure_has_open {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    {P : LocalWD D B} (h : PureZero P) : P.openOrbit := by
  obtain ⟨q,hq,hu⟩ := SurjectiveMonodromyOrbit W V D B P (PureZeroOrbitRank W V D B P h)
  refine ⟨q,hq,?_⟩
  intro X hx hn
  obtain ⟨g,hg,hc,he⟩ := hu X hx.1 hx.2 hn
  refine ⟨⟨g,B.sub hg⟩,hg,fun w => ?_,?_⟩
  · apply Subtype.ext
    change g * (P.r w).val * g⁻¹ = _
    rw [(hc w).eq,mul_inv_cancel_right]
  · change g.val * P.N * (g⁻¹).val = X
    rw [he,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]

variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v} {T : WordCenter p B G}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.localPoints v →* Module.End ℂ V} (hπ : SmoothAdmissibleUnitary π)
  {P Q : LocalWD p.frame (localDual B p)}
  {legs legs' : LeviLegFamily C p} {o o' : NormalizedOrders F}

include hπ in
theorem induction_choice (h1 : LeviWordLaws legs o T) (h2 : LeviWordLaws legs' o' T)
    (g1 : LocalInductionGraph legs o π P) (g2 : LocalInductionGraph legs' o' π Q)
    (op : P.openOrbit) (oq : Q.openOrbit) : Matches P Q := by
  have : Nontrivial (unitaryModule hπ).V := hπ.1.1
  have e := same_joint_values (B := localDual B p) (D := p.frame) (P := P) (Q := Q)
    T (unitaryModule hπ) (g1.word_test h1 hπ) (g2.word_test h2 hπ)
  obtain ⟨g,hg,he⟩ := based_fixed_weil D P Q (fun b _ => congrFun e b)
  exact P.open_match Q op oq g hg he

include hπ in
theorem pure_to_generic_choice (h1 : LeviWordLaws legs o T) (h2 : LeviWordLaws legs' o' T)
    (g1 : LocalInductionGraph legs o π P) (g2 : LocalInductionGraph legs' o' π Q)
    (hp : PureZero P) (oq : Q.openOrbit) : Matches P Q ∧ PureZero Q := by
  have e := induction_choice hπ h1 h2 g1 g2 (pure_has_open hp) oq
  exact ⟨e,(PureZeroTransport _ _ _ _ P Q e).mp hp⟩

#print axioms pure_has_open
#print axioms induction_choice
#print axioms pure_to_generic_choice
end ResearchSupport.Defs.Ramanujan.C3

/- EDGE IV C3. One nonzero local vector suffices, with no elementwise conjugacy assumption. -/
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Integration Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v} (T : WordCenter p B G)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.localPoints v →* Module.End ℂ V} (hπ : SmoothAdmissibleUnitary π)
  {Q : LocalWD p.frame (localDual B p)}
  {legs : LeviLegFamily C p} {o : NormalizedOrders F}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)

def VectorComparison (x : V) : Prop :=
  ∀ b : ExcursionWord p.weil B.G B.J,
    b.arity = 2 * Module.finrank ℂ (Module.End ℂ (Fin m → ℂ)) →
    (T (d.degreeWord p (Reynolds.based_orbit D).generates b)).op (unitaryModule hπ) x =
    jointValue (s.σ.comp p.toGlobal) b • x

theorem vector_iff_full (laws : LeviWordLaws legs o T) (g : LocalInductionGraph legs o π Q)
    (hp : ∀ P, WDRestriction s p t P → PureZero P) (hq : Q.openOrbit)
    (x : V) (hx : x ≠ 0) :
    VectorComparison T hπ d s x ↔ FullDegreeAgreement d C p s t Q := by
  rw [← words_iff_full d C p s t Q hp hq]
  have hd := g.word_test laws hπ
  constructor
  · intro hv b hb
    apply smul_left_injective ℂ hx
    exact (hv b hb).symm.trans (hd _ x)
  intro hw b hb
  exact (hd _ x).trans (congrArg (fun z : ℂ => z • x) (hw b hb).symm)

theorem simultaneous_choices (laws : LeviWordLaws legs o T) (g : LocalInductionGraph legs o π Q)
    (hp : ∀ P, WDRestriction s p t P → PureZero P) (hq : Q.openOrbit)
    (x : V) (hx : x ≠ 0) (he : VectorComparison T hπ d s x) :
    FullDegreeAgreement d C p s t Q ∧
    ∀ (legs' : LeviLegFamily C p) (o' : NormalizedOrders F) (R : LocalWD p.frame (localDual B p)),
      LeviWordLaws legs' o' T → LocalInductionGraph legs' o' π R → R.openOrbit →
        Matches Q R ∧ FullDegreeAgreement d C p s t R := by
  refine ⟨(vector_iff_full T hπ d s t laws g hp hq x hx).mp he,?_⟩
  intro legs' o' R laws' g' hr
  exact ⟨induction_choice hπ laws laws' g g' hq hr,
    (vector_iff_full T hπ d s t laws' g' hp hr x hx).mp he⟩

#print axioms vector_iff_full
#print axioms simultaneous_choices
end ResearchSupport.Defs.Ramanujan.C3

/- EDGE IV C3 / II V1. A projected neutral vector determines the required comparison.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field
theorem read_generalized {U : Type} [AddCommGroup U] [Module ℂ U]
    (S : Module.End ℂ U) (x : U) (hx : x ≠ 0) (a b : ℂ)
    (ha : ∃ n : ℕ, ((S-a • 1)^n) x = 0) :
    (∃ n : ℕ, ((S-b • 1)^n) x = 0) ↔ a = b := by
  rw [← Module.End.mem_maxGenEigenspace] at ha ⊢
  constructor
  · intro hb
    by_contra h
    exact hx (Submodule.disjoint_def.mp (S.disjoint_genEigenspace h ⊤ ⊤) x ha hb)
  exact fun e => e ▸ ha

variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v} (T : WordCenter p B G)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.localPoints v →* Module.End ℂ V} (hπ : SmoothAdmissibleUnitary π)
  {Q : LocalWD p.frame (localDual B p)}
  {legs : LeviLegFamily C p} {o : NormalizedOrders F}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)
  {U : Type} [AddCommGroup U] [Module ℂ U]
  (S : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ U)

noncomputable def localScalar (b : ExcursionWord p.weil B.G B.J) : ℂ :=
  bernsteinReading hπ (G.group.level v) (level_compact_open k G.group v).1
    (level_compact_open k G.group v).2 (T (d.degreeWord p (Reynolds.based_orbit D).generates b))

def NilpotentComparison (x : U) : Prop :=
  ∀ b : ExcursionWord p.weil B.G B.J,
    b.arity = 2 * Module.finrank ℂ (Module.End ℂ (Fin m → ℂ)) →
    ∃ n : ℕ, ((S (globalizeWord (B := B) p b) - localScalar T hπ d b • 1)^n) x = 0

theorem projected_iff_full (laws : LeviWordLaws legs o T) (g : LocalInductionGraph legs o π Q)
    (hp : ∀ P, WDRestriction s p t P → PureZero P) (hq : Q.openOrbit)
    (x : U) (hx : x ≠ 0) (hj : JointVector S (jointValue s.σ) x) :
    NilpotentComparison T hπ d S x ↔ FullDegreeAgreement d C p s t Q := by
  rw [← words_iff_full d C p s t Q hp hq]
  have ht : LocalWordTest T (admissibleSpace hπ) Q := g.word_test laws hπ
  have e := (reading_iff_words hπ (G.group.level v) (level_compact_open k G.group v).1
    (level_compact_open k G.group v).2 T Q).mp ht
  unfold NilpotentComparison DegreeWords
  apply forall_congr'
  intro b
  apply forall_congr'
  intro _
  rw [read_generalized _ x hx _ _ (hj (globalizeWord (B := B) p b))]
  unfold localScalar
  exact iff_of_eq (congrArg (fun z => jointValue (s.σ.comp p.toGlobal) b = z)
    (congrFun e (d.degreeWord p (Reynolds.based_orbit D).generates b)))

#print axioms projected_iff_full
end ResearchSupport.Defs.Ramanujan.C3

/- Full direct sum; nonzero projection of the zero-extended neutral copy. -/
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v} (T : WordCenter p B G)
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (hr : RationalEval k (twistAction π η) e) (hc : CompactModuloCenter G k (twistAction π η) e)
  (hu : Cuspidal G k (twistAction π η) e) (hz : Λ.subgroup ≤ (twistAction π η).ker)
  (S : BundleOperators k I J Λ B)
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : G.group.localPoints v →* Module.End ℂ W} (hτ : LocalFactor G π v τ)
  {Q : LocalWD p.frame (localDual B p)}
  {legs : LeviLegFamily C p} {o : NormalizedOrders F}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

def ProjectedComparison (s : GlobalLabel F ℓ ι B) : Prop :=
  ∃ (K : BundleLevel G.group.adelic)
    (P : Module.End ℂ (CuspidalBundle k I J Λ K.group))
    (x : fixedSpace (twistAction π η) K.group),
    let y := embedCusp k I J Λ K.group hr hc hu hz K.op x
    JointProjection (S K) (jointValue s.σ) P ∧ x ≠ 0 ∧
    (∀ i, i ≠ I.neutral → y i = 0) ∧ P y ≠ 0 ∧ NilpotentComparison T hτ.1 d (S K) (P y)

theorem every_appearing_iff (laws : LeviWordLaws legs o T) (g : LocalInductionGraph legs o τ Q)
    (hq : Q.openOrbit)
    (hp : ∀ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz S s →
      ∀ (t : TameSystem p ℓ) P, WDRestriction s p t P → PureZero P)
    (s : GlobalLabel F ℓ ι B) (hs : AppearsSomewhere k I J Λ hr hc hu hz S s)
    (t : TameSystem p ℓ) :
    ProjectedComparison T I J Λ d hr hc hu hz S hτ s ↔ FullDegreeAgreement d C p s t Q := by
  constructor
  · rintro ⟨K,P,x,hP,_,_,hne,hn⟩
    exact (projected_iff_full T hτ.1 d s t (S K) laws g (hp s hs t) hq _ hne (hP.1 _)).mp hn
  intro hm
  obtain ⟨K,hK⟩ := hs
  obtain ⟨P,x,hP,hne,hx,hn⟩ := bundle_witness k I J Λ K.group hr hc hu hz K.op (S K) s hK
  refine ⟨K,P,x,hP,hx,hn,hne,?_⟩
  exact (projected_iff_full T hτ.1 d s t (S K) laws g (hp s ⟨K,hK⟩ t) hq _ hne (hP.1 _)).mpr hm

#print axioms every_appearing_iff
end ResearchSupport.Defs.Ramanujan.C3

/- EDGE II V1 and IV C3. The neutral witness can be chosen before the local
   inducing data and the tame system. The local and global actions remain inputs. -/
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v} (T : WordCenter p B G)
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (hr : RationalEval k (twistAction π η) e) (hc : CompactModuloCenter G k (twistAction π η) e)
  (hu : Cuspidal G k (twistAction π η) e) (hz : Λ.subgroup ≤ (twistAction π η).ker)
  (S : BundleOperators k I J Λ B)
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : G.group.localPoints v →* Module.End ℂ W} (hτ : LocalFactor G π v τ)
  {Q : LocalWD p.frame (localDual B p)}
  {legs : LeviLegFamily C p} {o : NormalizedOrders F}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}


theorem all_choices_iff
    (laws : LeviWordLaws legs o T) (g : LocalInductionGraph legs o τ Q)
    (hq : Q.openOrbit) (t₀ : TameSystem p ℓ)
    (hp : ∀ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz S s →
      ∀ (t : TameSystem p ℓ) P, WDRestriction s p t P → PureZero P) :
    (∀ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz S s →
      FullDegreeAgreement d C p s t₀ Q) ↔
    (∀ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz S s →
      ProjectedComparison T I J Λ d hr hc hu hz S hτ s ∧
      ∀ (legs' : LeviLegFamily C p) (o' : NormalizedOrders F)
        (R : LocalWD p.frame (localDual B p)),
        LeviWordLaws legs' o' T → LocalInductionGraph legs' o' τ R → R.openOrbit →
        Matches Q R ∧ ∀ t : TameSystem p ℓ, FullDegreeAgreement d C p s t R) := by
  constructor
  · intro h s hs
    have hy := (every_appearing_iff T I J Λ d hr hc hu hz S hτ laws g hq hp s hs t₀).mpr (h s hs)
    refine ⟨hy,?_⟩
    intro legs' o' R laws' g' ho
    exact ⟨induction_choice hτ.1 laws laws' g g' hq ho,
      fun t => (every_appearing_iff T I J Λ d hr hc hu hz S hτ laws' g' ho hp s hs t).mp hy⟩
  intro h s hs
  exact ((h s hs).2 legs o Q laws g hq).2 t₀

#print axioms all_choices_iff
end ResearchSupport.Defs.Ramanujan.C3

#print axioms Conjectures.GeneralizedRamanujan.AdmissibleCommutant

#print axioms ResearchSupport.Defs.Ramanujan.C3.every_appearing_iff
#print axioms ResearchSupport.Defs.Ramanujan.C3.all_choices_iff
