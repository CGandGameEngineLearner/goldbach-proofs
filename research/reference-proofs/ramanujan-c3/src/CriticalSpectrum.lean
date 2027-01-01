import TraceMirror
import Conjectures.GeneralizedRamanujan.TraceCasimirOperator
section SourceAlternative
open Module GRPoint ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
namespace GRMirror
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {K : Subgroup (End ℂ V)ˣ} {ρ : K →* End ℂ W}

def Flat (ρ : K →* End ℂ W) : Prop :=
  ∀ X (u : ℂ → K), UnitFlow X (fun z => (u z).val) →
    ∀ (l : Dual ℂ W) (v : W), HasDerivAt (fun z => l (ρ (u z) v)) 0 0

theorem alternative (hc : UnitClosed K)
    (red : ∀ H, normalPart H K → unipotentPart H → H = ⊥)
    (hr : RegularGraph K ρ) : Flat ρ ∨ TraceSpace ρ := by
  obtain ⟨d,hd,hj,ht⟩ := regular_trace hc red ρ hr
  let S := (Submodule.span ℂ (directions K)).map d
  have e (Y : End ℂ W) : Y ∈ S ↔ ∃ X, joint K ρ X Y := by
    simp only [S,Submodule.mem_map,joint_iff hc hd]
  by_cases hs : S = ⊥
  · left
    intro X u hu l v
    have hm : d X ∈ S := (e _).mpr ⟨X,(hj _ _).mpr
      ⟨⟨_,hu,fun z => (u z).property⟩,rfl⟩⟩
    rw [hs,Submodule.mem_bot] at hm
    simpa [hm] using hd X u hu l v
  right
  refine ⟨S,hs,?_,?_,?_⟩
  · intro g Y hy
    obtain ⟨X,h⟩ := (e _).mp hy
    exact (e _).mpr ⟨_,joint_conj ρ g h⟩
  · intro Y hy h
    obtain ⟨X,hx⟩ := (e _).mp hy
    obtain ⟨hzx,rfl⟩ := (hj _ _).mp hx
    exact ht X hzx fun Z hz => h _ ((e _).mpr ⟨Z,(hj _ _).mpr ⟨hz,rfl⟩⟩)
  · intro N hn Y hy v
    obtain ⟨X,u,hu,hf⟩ := (e _).mp hy
    by_contra h
    obtain ⟨l,hl,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    have he : (fun z => l (ρ (u z) v)) = fun _ => l v := by
      funext z
      have hm := Submodule.mem_map_of_mem (f := l) (hn (u z) v)
      rw [hp,Submodule.mem_bot,map_sub,sub_eq_zero] at hm
      exact hm
    have h0 : ρ (u 0) = 1 := hf.1
    have h1 := hf.2 l v 0
    simp only [h0,one_apply_eq_self,he] at h1
    exact hl (h1.unique (hasDerivAt_const (0 : ℂ) (l v)))

def FlatLaw (K : Subgroup (End ℂ V)ˣ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (σ : K →* End ℂ M), RegularGraph K σ → Flat σ →
      ∀ N : Submodule ℂ M, (∀ g x, σ g x - x ∈ N) →
      (∀ g x, σ g x = x) ∨ traceCut σ N

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
lemma subrep (hr : RegularGraph K ρ) {M : Submodule ℂ W} (hs : RepStable ρ M) :
    RegularGraph K (repOn hs) := by
  intro l v
  obtain ⟨m,hm⟩ := l.exists_extend
  obtain ⟨q,hq⟩ := hr m v.val
  refine ⟨q,fun g => ?_⟩
  rw [← hq,← hm]
  rfl

theorem reduction (hc : UnitClosed K)
    (red : ∀ H, normalPart H K → unipotentPart H → H = ⊥)
    (hf : FlatLaw K) (hr : RegularGraph K ρ) : ReductionLaw ρ := by
  intro M hs N hn
  have h := subrep hr hs
  rcases alternative hc red h with f | t
  · exact hf M _ h f N hn
  · exact Or.inr (cut_of_space t hn)


end GRMirror
end
end SourceAlternative

section SourceCompleteFlat
open Module GRPoint GRTrace ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
namespace GRMirror
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {K : Subgroup (End ℂ V)ˣ}

lemma regular_conjugation (K : Subgroup (End ℂ V)ˣ) :
    RegularGraph K (repConj (linearRep (MonoidHom.id K))) := by
  intro l Y
  let b := Module.finBasis ℂ (End ℂ V)
  let L := fun i => l.comp (LinearMap.mulLeft ℂ (b i * Y))
  let p : TuplePolynomial (End ℂ V) 1 := ∑ i, MvPolynomial.X (0,true,b.coord i) *
    MvPolynomial.X (0,false,L i)
  refine ⟨p, fun g => ?_⟩
  change l (g.val.val * Y * (g.val⁻¹).val) = _
  conv_lhs => rw [← b.sum_repr g.val.val, Finset.sum_mul, Finset.sum_mul, map_sum]
  unfold tupleEval p
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul (MvPolynomial.eval _),MvPolynomial.eval_X,MvPolynomial.eval_X,smul_mul_assoc,smul_mul_assoc,map_smul]
  rfl

theorem complete_of_flat (hf : ∀ K : Subgroup (End ℂ V)ˣ, UnitClosed K → FlatLaw K) :
    CompleteLaw V := by
  intro G hc red
  rw [Representation.IsSemisimpleRepresentation,complementedLattice_iff]
  intro U
  obtain ⟨W,hw,hs⟩ := complement_of_reduction (U := U.toSubmodule)
    (ρ := linearRep (MonoidHom.id G)) (fun g x hx => U.apply_mem_toSubmodule g hx)
    (reduction hc red (hf G hc) (regular_conjugation G))
  let T : Subrepresentation (linearRep (MonoidHom.id G)) := ⟨W,fun g _ h => hs g _ h⟩
  refine ⟨T,?_⟩
  rw [isCompl_iff,disjoint_iff,codisjoint_iff]
  exact ⟨Subrepresentation.toSubmodule_injective hw.inf_eq_bot,
    Subrepresentation.toSubmodule_injective hw.sup_eq_top⟩


end GRMirror
end
end SourceCompleteFlat

section SourceFiniteCut
open Module GRPoint ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
namespace GRMirror
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Γ : Type} [Group Γ] {ρ : Γ →* End ℂ V}

omit [FiniteDimensional ℂ V] in
lemma average (h : Set.Finite (Set.range ρ)) :
    ∃ P : End ℂ V, (∀ g, P * ρ g = P ∧ ρ g * P = P) ∧
      ∀ (N : Submodule ℂ V), (∀ g x, ρ g x - x ∈ N) → ∀ v, v - P v ∈ N := by
  classical
  let s := h.toFinset
  have mem (a) : a ∈ s ↔ ∃ g, ρ g = a := h.mem_toFinset
  have hn : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_ne_zero.mpr ⟨ρ 1,(mem _).mpr ⟨1,rfl⟩⟩)
  let A := ∑ a ∈ s, a
  have left (g : Γ) (a) (ha : a ∈ s) : ρ g * a ∈ s := by
    obtain ⟨u,rfl⟩ := (mem _).mp ha
    exact (mem _).mpr ⟨_,map_mul ρ g u⟩
  have right (g : Γ) (a) (ha : a ∈ s) : a * ρ g ∈ s := by
    obtain ⟨u,rfl⟩ := (mem _).mp ha
    exact (mem _).mpr ⟨_,map_mul ρ u g⟩
  refine ⟨(s.card : ℂ)⁻¹ • A, fun g => ?_,fun N hN v => ?_⟩
  · rw [smul_mul_assoc,mul_smul_comm]
    constructor
    · congr 1
      unfold A
      rw [Finset.sum_mul]
      exact Finset.sum_nbij' (· * ρ g) (· * ρ g⁻¹) (right g) (right g⁻¹)
        (fun a _ => by rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one])
        (fun a _ => by rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]) (fun _ _ => rfl)
    · congr 1
      unfold A
      rw [Finset.mul_sum]
      exact Finset.sum_nbij' (ρ g * ·) (ρ g⁻¹ * ·) (left g) (left g⁻¹)
        (fun a _ => by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul])
        (fun a _ => by rw [← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]) (fun _ _ => rfl)
  · have hsum : ∑ a ∈ s, (v - a v) ∈ N := by
      refine N.sum_mem fun a ha => ?_
      obtain ⟨u,rfl⟩ := (mem _).mp ha
      simpa using N.neg_mem (hN u v)
    rw [Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ] at hsum
    have e := N.smul_mem (s.card : ℂ)⁻¹ hsum
    rw [smul_sub,inv_smul_smul₀ hn] at e
    simpa only [A,LinearMap.smul_apply,LinearMap.sum_apply] using e

theorem finite_cut (h : Set.Finite (Set.range ρ)) (N : Submodule ℂ V)
    (hd : ∀ g x, ρ g x - x ∈ N) : (∀ g x, ρ g x = x) ∨ traceCut ρ N := by
  obtain ⟨P,hp,hn⟩ := average h
  by_cases he : P = 1
  · left
    intro g x
    have hg := (hp g).1
    rw [he,one_mul] at hg
    rw [hg,one_apply_eq_self]
  right
  refine ⟨1-P,?_,fun v => hn N hd v, fun g => ?_⟩
  · intro ht
    have hi : P * P = P := by
      ext v
      have hm := hn (LinearMap.ker P) (fun g x => by
        rw [LinearMap.mem_ker,map_sub,← mul_apply_eq_comp,(hp g).1,sub_self]) v
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at hm
      exact hm.symm
    have hid : IsIdempotentElem (1-P) := by
      unfold IsIdempotentElem
      rw [sub_mul,one_mul,mul_sub,mul_one,hi,sub_self,sub_zero]
    exact he (sub_eq_zero.mp (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid ht)).symm
  · show (1-P) * ρ g = ρ g * (1-P)
    rw [sub_mul,mul_sub,one_mul,mul_one,(hp g).1,(hp g).2]


end GRMirror
end
end SourceFiniteCut

section SourceTangentPair
open Module GRPoint ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.PolynomialFlow
noncomputable section
namespace GRMirror
variable {A : Type} [AddCommGroup A] [Module ℂ A] {S : Set A} {a v : A}
def Tang (S : Set A) (a v : A) := ∀ p : Test A,
  (∀ y ∈ S, PolynomialFlow.read p y = 0) →
    HasDerivAt (fun z : ℂ => PolynomialFlow.read p (a + z • v)) 0 0

lemma transport (h : Tang S a v) (f : End ℂ A) (hf : ∀ y ∈ S, f y ∈ S) :
    Tang S (f a) (f v) := by
  intro p hp
  let q := MvPolynomial.rename (fun l : Dual ℂ A => l.comp f) p
  have e (x : A) : PolynomialFlow.read q x = PolynomialFlow.read p (f x) := by
    unfold PolynomialFlow.read q
    rw [MvPolynomial.eval_rename]
    rfl
  simpa only [e,map_add,map_smul] using h q fun y hy => (e y).trans (hp _ (hf y hy))

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {K : Subgroup (End ℂ V)ˣ}
def points (K : Subgroup (End ℂ V)ˣ) := both '' (K : Set (End ℂ V)ˣ)
def translate (g : (End ℂ V)ˣ) : End ℂ (MatPair V) :=
  ((LinearMap.mulLeft ℂ g.val).comp (LinearMap.fst ℂ _ _)).prod
    ((LinearMap.mulRight ℂ (g⁻¹).val).comp (LinearMap.snd ℂ _ _))

omit [FiniteDimensional ℂ V] in
lemma translated {x y : MatPair V} (h : Tang (points K) x y) {g : (End ℂ V)ˣ} (hg : g ∈ K) :
    Tang (points K) (translate g x) (translate g y) := by
  apply transport h
  rintro _ ⟨b,hb,rfl⟩
  exact ⟨g*b,K.mul_mem hg hb,by rw [both,mul_inv_rev];rfl⟩

lemma test_mul (l : Dual ℂ (End ℂ V)) : ∃ p : Test (MatPair V),
    ∀ x, PolynomialFlow.read p x = l (x.1*x.2) - l 1 := by
  let b := Module.finBasis ℂ (End ℂ V)
  let L := fun i => l.comp (LinearMap.mulLeft ℂ (b i))
  let p : Test (MatPair V) := ∑ i, MvPolynomial.X ((b.coord i).comp (LinearMap.fst ℂ _ _)) *
    MvPolynomial.X ((L i).comp (LinearMap.snd ℂ _ _))
  refine ⟨p - MvPolynomial.C (l 1),fun x => ?_⟩
  unfold PolynomialFlow.read p
  rw [map_sub,MvPolynomial.eval_C,map_sum]
  congr 1
  conv_rhs => rw [← b.sum_repr x.1,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul (MvPolynomial.eval _), MvPolynomial.eval_X, MvPolynomial.eval_X,
    smul_mul_assoc,map_smul]
  rfl

lemma opposite {y : MatPair V} (h : Tang (points K) (both 1) y) : y.2 = -y.1 := by
  rw [← add_eq_zero_iff_eq_neg,add_comm,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  obtain ⟨p,hp⟩ := test_mul l
  have he := h p (by
    rintro _ ⟨g,_,rfl⟩
    rw [hp,both,Units.mul_inv,sub_self])
  have e (z : ℂ) : PolynomialFlow.read p (both (1 : (End ℂ V)ˣ) + z • y) =
      z * l (y.1+y.2) + z * z * l (y.1*y.2) := by
    rw [hp]
    change l ((1 + z • y.1) * (1 + z • y.2)) - l 1 = _
    simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
      map_add,map_smul,smul_eq_mul]
    ring
  simp only [e] at he
  have hi := hasDerivAt_id' (0 : ℂ)
  have hd := (hi.mul_const (l (y.1+y.2))).fun_add ((hi.fun_mul hi).mul_const (l (y.1*y.2)))
  simpa using hd.unique he

theorem tangent_direction (hc : UnitClosed K) {X : End ℂ V}
    (h : Tang (points K) (both 1) (X,-X)) :
    ∃ u : ℂ → K, UnitFlow X (fun z => (u z).val) := by
  let b := (Module.finBasis ℂ V).equivFun
  let _ := NormedAddCommGroup.induced V _ b b.injective
  let _ := NormedSpace.induced ℂ V _ b
  obtain ⟨u,hu,_,hd⟩ := exponential X
  have ha : Along (points K) (fun a => fieldAt a X) := by
    rintro _ ⟨g,hg,rfl⟩
    have he := translated h hg
    rw [show translate g (both 1) = both g by
      change (g.val*1,1*(g⁻¹).val) = _
      rw [mul_one,one_mul];rfl,
      show translate g (X,-X) = fieldAt (both g) X by
        change (_, -X * (g⁻¹).val) = _
        rw [neg_mul];rfl] at he
    exact ⟨_,by simp,line _ _,he⟩
  have hk (z : ℂ) : u z ∈ K := by
    let D : MatPair V →ₗ[ℂ] MatPair V :=
      ((LinearMap.mulRight ℂ X).comp (LinearMap.fst ℂ _ _)).prod
        (-((LinearMap.mulLeft ℂ X).comp (LinearMap.snd ℂ _ _)))
    apply hc
    intro q hq
    rw [← read_both]
    have h0 : u 0 = 1 := Units.ext hu.flow.1
    apply preserve (D := fun a => fieldAt a X)
      (fun l => ⟨MvPolynomial.X (l.comp D),fun _ => MvPolynomial.eval_X _⟩)
      ha (fun t => both (u t)) ⟨1,K.one_mem,by rw [h0]⟩ hd
    rintro _ ⟨g,hg,rfl⟩
    rw [read_both]
    exact hq _ hg
  exact ⟨fun z => ⟨_,hk z⟩,hu⟩


end GRMirror
end
end SourceTangentPair

section SourceCritical
open Module GRPoint ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.PolynomialFlow
noncomputable section
namespace GRMirror
def CriticalLaw : Prop := by
  classical
  exact ∀ (A : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
      (S : Set A) (p : MvPolynomial (Module.Dual ℂ A) ℂ),
    let E := fun (q : MvPolynomial (Module.Dual ℂ A) ℂ) (x : A) =>
      MvPolynomial.eval (fun l => l x) q
    (∀ x ∈ S, ∀ v : A,
      (∀ q : MvPolynomial (Module.Dual ℂ A) ℂ, (∀ y ∈ S, E q y = 0) →
        HasDerivAt (fun t : ℂ => E q (x + t • v)) 0 0) →
      HasDerivAt (fun t : ℂ => E p (x + t • v)) 0 0) →
    Set.Finite (E p '' S)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {K : Subgroup (End ℂ V)ˣ} {ρ : K →* End ℂ W}

lemma realise (hc : UnitClosed K) (g : K) {y : MatPair V}
    (h : Tang (points K) (both g.val) y) :
    ∃ (X : End ℂ V) (u : ℂ → K), UnitFlow X (fun z => (u z).val) ∧
      Jet (fun z => both (g.val * (u z).val)) 0 y := by
  have he := translated h (K.inv_mem g.property)
  have e : translate g.val⁻¹ (both g.val) = both 1 := by
    change ((g.val⁻¹).val*g.val.val,(g.val⁻¹).val*((g.val⁻¹)⁻¹).val) = _
    rw [Units.inv_mul,Units.mul_inv];rfl
  rw [e] at he
  let X := (translate g.val⁻¹ y).1
  have hy : translate g.val⁻¹ y = (X,-X) := Prod.ext rfl (opposite he)
  rw [hy] at he
  obtain ⟨u,hu⟩ := tangent_direction hc he
  refine ⟨X,u,hu,?_⟩
  have hc' : translate g.val (translate g.val⁻¹ y) = y := by
    change (g.val.val*((g.val⁻¹).val*y.1),(y.2*((g.val⁻¹)⁻¹).val)*(g.val⁻¹).val) = _
    rw [inv_inv,← mul_assoc,Units.mul_inv,one_mul,mul_assoc,Units.mul_inv,mul_one]
  rw [hy] at hc'
  have h0 : Jet (fun z => both (u z).val) 0 (X,-X) := by
    simp only [both,hu.inv]
    exact jet_pair (fun _ => scalar_derivative hu.flow _)
      (fun _ => scalar_derivative (flow_neg hu.flow) _)
  intro l
  rw [← hc']
  have eq (z : ℂ) : both (g.val * (u z).val) = translate g.val (both (u z).val) := by
    rw [both,mul_inv_rev];rfl
  simp only [eq]
  exact h0 (l.comp (translate g.val))

omit [FiniteDimensional ℂ W] in
lemma finite_coeff (crit : CriticalLaw) (hc : UnitClosed K)
    (hr : RegularGraph K ρ) (hf : Flat ρ) (l : Dual ℂ W) (v : W) :
    Set.Finite (Set.range (fun g => l (ρ g v))) := by
  obtain ⟨p,hp⟩ := hr l v
  have h : ∀ x ∈ points K, ∀ y, Tang (points K) x y →
      HasDerivAt (fun z : ℂ => PolynomialFlow.read (tuples p) (x + z • y)) 0 0 := by
    rintro _ ⟨a,ha,rfl⟩ y hy
    let g : K := ⟨a,ha⟩
    obtain ⟨X,u,hu,hj⟩ := realise hc g hy
    obtain ⟨m,hm⟩ := linear_jet (tuples p) (both a)
    have e : (u 0).val = 1 := Units.ext hu.flow.1
    have hd := hm _ _ (by rw [e,mul_one]) hj
    have hh := hf X u hu (l.comp (ρ g)) v
    have eq (z : ℂ) : PolynomialFlow.read (tuples p) (both (g.val * (u z).val)) =
        l.comp (ρ g) (ρ (u z) v) := by
      rw [read_both]
      exact (hp (g*u z)).symm.trans (by rw [map_mul]; rfl)
    simp only [eq] at hd
    have hz := hm (fun z => both a + z • y) _ (by simp) (line _ _)
    rwa [hd.unique hh] at hz
  have he : Set.Finite (PolynomialFlow.read (tuples p) '' points K) :=
    crit _ _ (tuples p) h
  apply he.subset
  rintro _ ⟨g,rfl⟩
  exact ⟨_,⟨g.val,g.property,rfl⟩,(read_both p g.val).trans (hp g).symm⟩

theorem finite_image (crit : CriticalLaw) (hc : UnitClosed K)
    (hr : RegularGraph K ρ) (hf : Flat ρ) : Set.Finite (Set.range ρ) := by
  let b := Module.finBasis ℂ W
  let s := fun i j => Set.range (fun g : K => b.coord i (ρ g (b j)))
  have inst (i j) : Finite (s i j) := (finite_coeff crit hc hr hf (b.coord i) (b j)).to_subtype
  let f : Set.range ρ → ∀ i j, s i j := fun x i j => ⟨b.coord i (x.val (b j)),by
    obtain ⟨g,hg⟩ := x.property
    exact ⟨g,by simp only [hg]⟩⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply b.ext
  intro j
  apply b.repr.injective
  ext i
  exact congrArg Subtype.val (congrFun (congrFun h i) j)

theorem complete_of_critical (crit : CriticalLaw) : CompleteLaw V := by
  apply complete_of_flat
  intro G hc M _ _ _ σ hr hf N hn
  exact finite_cut (finite_image crit hc hr hf) N hn


end GRMirror
end
end SourceCritical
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

open GRPoint GRTrace WordComparison
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J n)
    (D : ∀ t, SplitFiniteTranslations B.G B.J t)
    (crit : GRMirror.CriticalLaw) (hP : ParabolicLaw B.G B.J)
    (hf : BundleFinite k I J Λ)
    (r : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)

include D crit hP hf r ha hi hπ hne hℓ in
theorem critical_spectrum :
    {E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι |
      OccurringValues k I J Λ hr hc hu hz (fun K => wordOperator (L K)) E} =
    GlobalLabel.values '' {s : GlobalLabel F ℓ ι B |
      AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s} :=
  full_spectrum k I J Λ hr hc hu hz _ D (reduce_groups (frame_closed B) (GRMirror.complete_of_critical crit) hP) hf r
    (fun K => component_leg B _ (r K) (ha K))
    (fun K => inertia_leg B _ (hi K)) hπ hne hℓ

include D crit hP hf r ha hi hπ hne hℓ in
theorem critical_spectrum_nonempty (hg : GloballyGeneric G k π e)
    (K : BundleLevel G.group.adelic) :
    ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s := by
  obtain ⟨E,hE⟩ := generic_occurring k I J Λ hr hc hu hz (fun K => wordOperator (L K)) hf r hπ hg K
  obtain ⟨s,hs,_⟩ := Set.ext_iff.mp (leg_spectrum k I J Λ hr hc hu hz L D (GRMirror.complete_of_critical crit) hP hf r ha hi hπ hne hℓ) E |>.mp hE
  exact ⟨s,hs⟩

end
end ResearchSupport.Defs.Ramanujan.C3
