import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Ring
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.GeometricFrobenius
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.UpperStar
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.Module

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceDescend
section
section
open Topology
namespace AstraDiff
noncomputable section
variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
structure QuotDeck (p : C(X,Y)) (t : C(X,X)) : Prop where
  q : IsQuotientMap p
  fixed : ∀ x, p (t x) = p x
  sq : ∀ x, t (t x) = x
  orb : ∀ x y, p x = p y → y = x ∨ y = t x

namespace QuotDeck
variable {p : C(X,Y)} {t : C(X,X)} (h : QuotDeck p t)
    {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
include h
theorem fact (s : C(X,K)) : Function.FactorsThrough
    ((s + s.comp t) : C(X,K)) p := by
  intro x y hx
  rcases h.orb x y hx with rfl|rfl
  · rfl
  · simp only [ContinuousMap.add_apply,ContinuousMap.comp_apply,h.sq,add_comm]
def transfer (s : C(X,K)) : C(Y,K) := h.q.lift (s + s.comp t) (h.fact s)
theorem atPoint (s : C(X,K)) (x : X) : h.transfer s (p x) = s x + s (t x) :=
  congrArg (fun f : C(X,K) => f x) (h.q.lift_comp (s + s.comp t) (h.fact s))
def average : C(X,K) →ₗ[K] C(Y,K) where
  toFun s := (2:K)⁻¹ • h.transfer s
  map_add' s u := by
    ext y
    obtain ⟨x,rfl⟩ := h.q.surjective y
    simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.add_apply,h.atPoint]
    ring
  map_smul' a s := by
    ext y
    obtain ⟨x,rfl⟩ := h.q.surjective y
    simp only [ContinuousMap.smul_apply,smul_eq_mul,h.atPoint,RingHom.id_apply]
    ring
lemma avg (s : C(X,K)) (x : X) : h.average s (p x) = (2:K)⁻¹ * (s x + s (t x)) := by
  change (2:K)⁻¹ * h.transfer s (p x) = _
  rw [h.atPoint]
theorem split [CharZero K] (s : C(Y,K)) : h.average (s.comp p) = s := by
  ext y
  obtain ⟨x,rfl⟩ := h.q.surjective y
  rw [h.avg,ContinuousMap.comp_apply,ContinuousMap.comp_apply,h.fixed,← two_mul,
    inv_mul_cancel_left₀ (two_ne_zero : (2:K) ≠ 0)]
theorem semilinear (a : C(Y,K)) (s : C(X,K)) :
    h.average ((a.comp p) * s) = a * h.average s := by
  ext y
  obtain ⟨x,rfl⟩ := h.q.surjective y
  simp only [ContinuousMap.mul_apply,h.avg,ContinuousMap.comp_apply,h.fixed]
  ring

theorem natural {p' : C(X',Y')} {t' : C(X',X')} (h' : QuotDeck p' t')
    (u : C(X',X)) (v : C(Y',Y)) (hp : ∀ x, p (u x) = v (p' x))
    (ht : ∀ x, t (u x) = u (t' x)) (s : C(X,K)) :
    h'.average (s.comp u) = (h.average s).comp v := by
  ext y
  obtain ⟨x,rfl⟩ := h'.q.surjective y
  rw [h'.avg,ContinuousMap.comp_apply,ContinuousMap.comp_apply,ContinuousMap.comp_apply,
    ← hp,h.avg,ht]



end QuotDeck
end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceCover
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace AstraDiff
noncomputable section


variable {X Y : Scheme.{0}} (p : X ⟶ Y) (t : X ⟶ X)
set_option maxHeartbeats 850000 in
abbrev cm {V T : Scheme} (f : V ⟶ T) : C(V,T) := ⟨f,f.continuous⟩
set_option maxHeartbeats 850000 in
def DeckOverFields : Prop :=
    ∀ (F : Type) [Field F] (u v : Spec (.of F) ⟶ X), u ≫ p = v ≫ p → v = u ∨ v = u ≫ t
set_option maxHeartbeats 850000 in
theorem quotientOfFields [UniversallyClosed p] (surj : Function.Surjective p)
    (ht : t ≫ p = p) (hs : t ≫ t = 𝟙 _)
    (orb : DeckOverFields p t) : QuotDeck (cm p) (cm t) where
  q := p.isClosedMap.isQuotientMap p.continuous surj
  fixed := fun x => congrArg (fun w : X ⟶ Y => w x) ht
  sq := fun x => congrArg (fun w : X ⟶ X => w x) hs
  orb := by
    intro a b hab
    let T := pullback p p
    obtain ⟨c,hc,hc'⟩ := Scheme.Pullback.exists_preimage_pullback (f:=p) (g:=p) a b hab
    let s := T.fromSpecResidueField c
    let u := s ≫ pullback.fst p p
    let v := s ≫ pullback.snd p p
    let x := IsLocalRing.closedPoint (T.residueField c)
    have hu : u x = a := (congrArg (pullback.fst p p) (T.fromSpecResidueField_apply c x)).trans hc
    have hv : v x = b := (congrArg (pullback.snd p p) (T.fromSpecResidueField_apply c x)).trans hc'
    rw [← hu,← hv]
    have huv : u ≫ p = v ≫ p := by
      exact (Category.assoc s (pullback.fst p p) p).trans
        ((congrArg (fun w : T ⟶ Y => s ≫ w)
          (pullback.condition (f := p) (g := p))).trans
          (Category.assoc s (pullback.snd p p) p).symm)
    rcases orb _ u v huv with e|e
    · exact Or.inl (congrArg (fun w : Spec (T.residueField c) ⟶ X => w x) e)
    · exact Or.inr (congrArg (fun w : Spec (T.residueField c) ⟶ X => w x) e)

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceSwap
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace AstraDiff
noncomputable section


variable {X Y V : Scheme.{0}} (p : X ⟶ Y) (t : X ⟶ X)
    (ht : t ≫ p = p) (hs : t ≫ t = 𝟙 _) (h : DeckOverFields p t) (u : V ⟶ Y)
set_option maxHeartbeats 850000 in
def swap : pullback u p ⟶ pullback u p :=
  pullback.lift (pullback.fst u p) (pullback.snd u p ≫ t)
    (by rw [Category.assoc,ht,pullback.condition])
set_option maxHeartbeats 850000 in
lemma swap_fst : swap p t ht u ≫ pullback.fst u p = pullback.fst u p := pullback.lift_fst _ _ _
set_option maxHeartbeats 850000 in
lemma swap_snd : swap p t ht u ≫ pullback.snd u p = pullback.snd u p ≫ t := pullback.lift_snd _ _ _
include hs in
set_option maxHeartbeats 850000 in
lemma swap_sq : swap p t ht u ≫ swap p t ht u = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc,swap_fst,swap_fst,Category.id_comp]
  · rw [Category.assoc,swap_snd,←Category.assoc,swap_snd,Category.assoc,hs,Category.comp_id,Category.id_comp]
include h in
set_option maxHeartbeats 850000 in
lemma swap_fields : DeckOverFields (pullback.fst u p) (swap p t ht u) := by
  intro F _ a b he
  have e : (a ≫ pullback.snd u p) ≫ p = (b ≫ pullback.snd u p) ≫ p := by
    rw [Category.assoc,Category.assoc,←pullback.condition,←Category.assoc,he,Category.assoc]
  rcases h F _ _ e with e|e
  · exact Or.inl (pullback.hom_ext he.symm e)
  · right
    apply pullback.hom_ext
    · rw [Category.assoc,swap_fst,he]
    · rw [Category.assoc,swap_snd,e,Category.assoc]
include h hs in
set_option maxHeartbeats 850000 in
theorem swap_q [UniversallyClosed p] [Surjective p] :
    QuotDeck (cm (pullback.fst u p)) (cm (swap p t ht u)) :=
  quotientOfFields _ _ (pullback.fst u p).surjective (swap_fst p t ht u) (swap_sq p t ht hs u)
    (swap_fields p t ht h u)
set_option maxHeartbeats 850000 in
lemma swap_nat {X' Y' V' : Scheme.{0}} (p' : X' ⟶ Y') (t' : X' ⟶ X')
    (ht' : t' ≫ p' = p') (u' : V' ⟶ Y') (a : V' ⟶ V) (b : X' ⟶ X)
    (f : pullback u' p' ⟶ pullback u p) (e : f ≫ pullback.fst u p = pullback.fst u' p' ≫ a)
    (e' : f ≫ pullback.snd u p = pullback.snd u' p' ≫ b) (g : t' ≫ b = b ≫ t) :
    swap p' t' ht' u' ≫ f = f ≫ swap p t ht u := by
  apply pullback.hom_ext
  · rw [Category.assoc,e,← Category.assoc,swap_fst,Category.assoc,swap_fst,e]
  · rw [Category.assoc,e',←Category.assoc,swap_snd,Category.assoc,g,Category.assoc f,
      swap_snd,←Category.assoc f,e',Category.assoc]


end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceFrob
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Hom
namespace AstraDiff
noncomputable section


variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
    {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
    (p : X ⟶ Y) (hp : p ≫ g = f)
    (t : X ⟶ X) (ht : t ≫ f = f)




set_option maxHeartbeats 950000 in
theorem invFrob : (geometricFiberMap p hp) ≫ ((g.geometricGaloisFrobenius.asIso)).inv = ((f.geometricGaloisFrobenius.asIso)).inv ≫ (geometricFiberMap p hp) := by
  have e := geometricFiberMap_comp_geometricGaloisFrobenius p hp
  apply (cancel_epi ((f.geometricGaloisFrobenius.asIso)).hom).mp
  rw [Iso.hom_inv_id_assoc,← Category.assoc,← e,Category.assoc,Iso.hom_inv_id,Category.comp_id]
omit [Finite k] in


set_option maxHeartbeats 950000 in
theorem geometricFields (h : DeckOverFields p t) : DeckOverFields (geometricFiberMap p hp) (geometricFiberMap t ht) := by
  intro K _ u v e
  have a := congrArg (fun w => w ≫ g.geometricFiberProj) e
  have b := congrArg (fun w => w ≫ g.geometricFiberToAlgebraicClosure) e
  simp only [Category.assoc,geometricFiberMap_comp_geometricFiberProj] at a
  simp only [Category.assoc,geometricFiberMap_comp_geometricFiberToAlgebraicClosure] at b
  rw [← Category.assoc,← Category.assoc v] at a
  rcases h K _ _ a with q|q
  · left
    exact geometricFiber_hom_ext f q b.symm
  · right
    apply geometricFiber_hom_ext f
    · rw [Category.assoc,geometricFiberMap_comp_geometricFiberProj,← Category.assoc,q]
    · rw [Category.assoc,geometricFiberMap_comp_geometricFiberToAlgebraicClosure,b]
variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]


set_option maxHeartbeats 950000 in
theorem frobSections (e : (geometricFiberMap t ht) ≫ (geometricFiberMap p hp) = (geometricFiberMap p hp))
    {V V' : Scheme.{0}} (u : V ⟶ g.geometricFiber) (v : V' ⟶ g.geometricFiber)
    (a : V' ⟶ V) (ha : a ≫ u = v ≫ ((g.geometricGaloisFrobenius.asIso)).inv)
    (hu : QuotDeck (cm (pullback.fst u (geometricFiberMap p hp))) (cm (swap (geometricFiberMap p hp) (geometricFiberMap t ht) e u)))
    (hv : QuotDeck (cm (pullback.fst v (geometricFiberMap p hp))) (cm (swap (geometricFiberMap p hp) (geometricFiberMap t ht) e v)))
    (s : C((pullback u (geometricFiberMap p hp) : Scheme.{0}),K)) :
    ∃ q : pullback v (geometricFiberMap p hp) ⟶ pullback u (geometricFiberMap p hp),
       q ≫ pullback.fst u (geometricFiberMap p hp) = pullback.fst v (geometricFiberMap p hp) ≫ a ∧
       q ≫ pullback.snd u (geometricFiberMap p hp) = pullback.snd v (geometricFiberMap p hp) ≫ ((f.geometricGaloisFrobenius.asIso)).inv ∧
       hv.average (s.comp (cm q)) = (hu.average s).comp (cm a) := by
  have hh : (pullback.fst v (geometricFiberMap p hp) ≫ a) ≫ u = (pullback.snd v (geometricFiberMap p hp) ≫ ((f.geometricGaloisFrobenius.asIso)).inv) ≫ (geometricFiberMap p hp) := by
    rw [Category.assoc,ha,← Category.assoc,pullback.condition,Category.assoc,invFrob,Category.assoc]
  let q := pullback.lift _ _ hh
  have l : q ≫ pullback.fst u (geometricFiberMap p hp) = pullback.fst v (geometricFiberMap p hp) ≫ a := pullback.lift_fst _ _ _
  have r : q ≫ pullback.snd u (geometricFiberMap p hp) = pullback.snd v (geometricFiberMap p hp) ≫ ((f.geometricGaloisFrobenius.asIso)).inv := pullback.lift_snd _ _ _
  have d := swap_nat (geometricFiberMap p hp) (geometricFiberMap t ht) e u (geometricFiberMap p hp) (geometricFiberMap t ht) e v a ((f.geometricGaloisFrobenius.asIso)).inv q l r (invFrob t ht)
  exact ⟨q,l,r,hu.natural hv (cm q) (cm a)
    (fun x => congrArg (fun w : pullback v (geometricFiberMap p hp) ⟶ V => w x) l)
    (fun x => congrArg (fun w : pullback v (geometricFiberMap p hp) ⟶ pullback u (geometricFiberMap p hp) => w x) d.symm) s⟩


end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceAdicAvg
section
section
open Topology PadicAlgCl
open scoped Padic
namespace AstraDiff.QuotDeck
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X,Y)} {t : C(X,X)} (h : QuotDeck p t)
    (o : IsOpenMap p) (l : ℕ) [Fact l.Prime]
include h o in
set_option maxHeartbeats 300000 in
theorem memAvg (s : locallyFiniteFunctions l X) :
    h.average s.1 ∈ locallyFiniteFunctions l Y := by
  let a := locallyFiniteFunctions l X
  have e : (h.average s.1).comp p = (2:PadicAlgCl l)⁻¹ • (s.1 + s.1.comp t) := by
    ext x
    exact h.avg s.1 x
  have hf : (h.average s.1).comp p ∈ a := by
    rw [e]
    exact a.smul_mem (a.add_mem s.2 (comp_mem_locallyFiniteFunctions s.2 t)) _
  intro y
  obtain ⟨x,rfl⟩ := h.q.surjective y
  obtain ⟨U,hU,hi⟩ := hf x
  refine ⟨p '' U,o.image_mem_nhds hU,?_⟩
  rw [Set.image_image]
  exact hi
set_option maxHeartbeats 300000 in
def adicAvg : locallyFiniteFunctions l X →ₗ[PadicAlgCl l] locallyFiniteFunctions l Y where
  toFun s := ⟨h.average s.val,h.memAvg o l s⟩
  map_add' x y := Subtype.ext (map_add h.average x.val y.val)
  map_smul' a x := Subtype.ext (map_smul h.average a x.val)
include h o in
set_option maxHeartbeats 300000 in
lemma splitAdic (s : locallyFiniteFunctions l Y) :
    h.adicAvg o l (locallyFiniteFunctionsComp l p s) = s :=
  Subtype.ext (h.split s.1)
include h o in
set_option maxHeartbeats 300000 in
lemma mulAdic (a : locallyFiniteFunctions l Y) (s : locallyFiniteFunctions l X) :
    h.adicAvg o l (locallyFiniteFunctionsComp l p a * s) = a * h.adicAvg o l s :=
  Subtype.ext (h.semilinear a.1 s.1)


end
end AstraDiff.QuotDeck

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRetraction
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale
open PadicAlgCl
namespace AstraDiff
noncomputable section


variable (l : ℕ) [Fact l.Prime] {X Y : Scheme.{0}} (p : X ⟶ Y)
    [IsFinite p] [Surjective p] [Etale p] (t : X ⟶ X)
    (ht : t ≫ p = p) (hs : t ≫ t = 𝟙 _) (h : DeckOverFields p t)
set_option maxHeartbeats 1450000 in
def retSection (V : Y.ProEt) :=
  (swap_q p t ht hs h V.hom).adicAvg (pullback.fst V.hom p).isOpenMap l
set_option maxHeartbeats 1450000 in
def retSheaf : (p)_*[WeilCoefficients.{0} l].obj (adicConstantSheaf l X) ⟶ adicConstantSheaf l Y :=
  ⟨{ app V := ModuleCat.ofHom (WeilCoefficients.uliftLinearMap (retSection l p t ht hs h V.unop))
     naturality V₁ V₂ a := by
       let u := V₁.unop.hom
       let v := V₂.unop.hom
       have : MorphismProperty.HasPullbacksAlong
           (@WeaklyEtale : MorphismProperty Scheme.{0}) p :=
         ⟨fun g _ => inferInstance⟩
       have hstable : MorphismProperty.IsStableUnderBaseChange
           (@WeaklyEtale : MorphismProperty Scheme.{0}) := inferInstance
       have : MorphismProperty.IsStableUnderBaseChangeAlong
           (@WeaklyEtale : MorphismProperty Scheme.{0}) p :=
         ⟨fun pb hg => hstable.of_isPullback pb hg⟩
       letI : Category.{0, 1} (MorphismProperty.Over
           (@WeaklyEtale : MorphismProperty Scheme.{0}) ⊤ Y) :=
         inferInstanceAs (Category.{0, 1} Y.ProEt)
       letI : Category.{0, 1} (MorphismProperty.Over
           (@WeaklyEtale : MorphismProperty Scheme.{0}) ⊤ X) :=
         inferInstanceAs (Category.{0, 1} X.ProEt)
       let PB : Y.ProEt ⥤ X.ProEt := MorphismProperty.Over.pullback @WeaklyEtale ⊤ p
       let g := (PB.map a.unop).left
       have e : g ≫ pullback.fst u p = pullback.fst v p ≫ a.unop.left :=
         pullback.lift_fst _ _ _
       have e' : g ≫ pullback.snd u p = pullback.snd v p ≫ 𝟙 _ := by
         rw [Category.comp_id]
         exact pullback.lift_snd _ _ _
       have d := swap_nat p t ht u p t ht v a.unop.left (𝟙 _) g e e' (by simp)
       ext x
       refine ULift.ext (Subtype.ext ?_)
       exact (swap_q p t ht hs h u).natural (swap_q p t ht hs h v)
         (cm g) (cm a.unop.left) (fun y => congrArg (fun w : pullback v p ⟶ V₁.unop.left => w y) e)
         (fun y => congrArg (fun w : pullback v p ⟶ pullback u p => w y) d.symm) x.down.1 }⟩
set_option maxHeartbeats 1450000 in
theorem retSheaf_id : adicConstantSheafToLowerStar l p ≫ retSheaf l p t ht hs h = 𝟙 _ := by
  apply (sheafToPresheaf (Scheme.ProEt.topology Y) (WeilCoefficients.{0} l)).map_injective
  refine NatTrans.ext (funext fun U => ?_)
  ext x
  exact ULift.ext ((swap_q p t ht hs h U.unop.hom).splitAdic
    (pullback.fst U.unop.hom p).isOpenMap l x.down)

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRetMod
section
universe uReassocAstraTraceRetMod vReassocAstraTraceRetMod
open CategoryTheory in
private theorem gouReassocAstraTraceRetModTwo {C : Type uReassocAstraTraceRetMod} [Category.{vReassocAstraTraceRetMod} C] {X Y Y' Z T : C}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z}
    (e : a ≫ b = c ≫ d) (k : Z ⟶ T) :
    a ≫ b ≫ k = c ≫ d ≫ k := by
  simpa only [Category.assoc] using congrArg (fun m => m ≫ k) e


section
open CategoryTheory MonoidalCategory MonObj Limits Opposite Functor.LaxMonoidal
open AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped Obj AlgebraicGeometry.ProEtale
namespace AstraDiff
noncomputable section


variable (l : ℕ) [Fact l.Prime] {X Y : Scheme.{0}} (p : X ⟶ Y)
    [IsFinite p] [Surjective p] [AlgebraicGeometry.Etale p] (t : X ⟶ X)
    (ht : t ≫ p = p) (hs : t ≫ t = 𝟙 _) (h : DeckOverFields p t)
set_option maxHeartbeats 3000000 in
lemma retLinear : Mod.act ((p)_*ᵃ[l].obj (AdicSheaf.unit l X)).X ≫ retSheaf l p t ht hs h =
    adicConstantSheaf l Y ◁ retSheaf l p t ht hs h ≫ Mod.act (AdicSheaf.unit l Y).X := by
  have : MorphismProperty.HasPullbacksAlong
      (@WeaklyEtale : MorphismProperty Scheme.{0}) p :=
    ⟨fun g _ => inferInstance⟩
  have hstable : MorphismProperty.IsStableUnderBaseChange
      (@WeaklyEtale : MorphismProperty Scheme.{0}) := inferInstance
  have : MorphismProperty.IsStableUnderBaseChangeAlong
      (@WeaklyEtale : MorphismProperty Scheme.{0}) p :=
    ⟨fun pb hg => hstable.of_isPullback pb hg⟩
  letI : Category.{0, 1} (MorphismProperty.Over
      (@WeaklyEtale : MorphismProperty Scheme.{0}) ⊤ Y) :=
    inferInstanceAs (Category.{0, 1} Y.ProEt)
  letI : Category.{0, 1} (MorphismProperty.Over
      (@WeaklyEtale : MorphismProperty Scheme.{0}) ⊤ X) :=
    inferInstanceAs (Category.{0, 1} X.ProEt)
  let PB : Y.ProEt ⥤ X.ProEt := MorphismProperty.Over.pullback @WeaklyEtale ⊤ p
  have : PB.IsContinuous (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) :=
    Scheme.ProEt.isContinuous_overPullback p
  have : ((Scheme.ProEt.topology Y).W (A := WeilCoefficients.{0} l)).IsMonoidal :=
    inferInstance
  letI : HasWeakSheafify (Scheme.ProEt.topology Y) (WeilCoefficients.{0} l) :=
    inferInstance
  have : ((Scheme.ProEt.topology X).W (A := WeilCoefficients.{0} l)).IsMonoidal :=
    inferInstance
  letI : HasWeakSheafify (Scheme.ProEt.topology X) (WeilCoefficients.{0} l) :=
    inferInstance
  let F := (p)_*[WeilCoefficients.{0} l]
  change ((adicConstantSheafToLowerStar l p ▷ _) ≫
    (CategoryTheory.Functor.LaxMonoidal.μ F _ _ ≫ F.map μ[adicConstantSheaf l X])) ≫ _ = _ ≫ μ[adicConstantSheaf l Y]
  apply Sheaf.tensor_hom_ext
  simp only [Functor.map_comp, Category.assoc]
  rw [← μ_natural_right_assoc, ← μ_natural_left_assoc, adicConstantSheaf_μ_comp_map_mul']
  have e := Functor.μ_sheafToPresheaf_comp_map_μ_sheafPushforwardContinuous
    (A := WeilCoefficients.{0} l) PB
    (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X)
    (adicConstantSheaf l X) (adicConstantSheaf l X)
  dsimp only [F]
  erw [(gouReassocAstraTraceRetModTwo e)]
  rw [show (sheafToPresheaf _ _).map (F.map μ[adicConstantSheaf l X]) =
      ((Functor.whiskeringLeft _ _ _).obj PB.op).map ((sheafToPresheaf _ _).map μ[adicConstantSheaf l X]) from rfl]
  let M := adicConstantSheaf l X
  let N := adicConstantSheaf l Y
  let G := sheafToPresheaf (Scheme.ProEt.topology X) (WeilCoefficients.{0} l)
  let G' := sheafToPresheaf (Scheme.ProEt.topology Y) (WeilCoefficients.{0} l)
  let H := (Functor.whiskeringLeft Y.ProEtᵒᵖ X.ProEtᵒᵖ (WeilCoefficients.{0} l)).obj PB.op
  let μ₁ := Functor.LaxMonoidal.μ G M M
  let μ₂ := G.map μ[adicConstantSheaf l X]
  let μ₃ := μ[(adicConstantSheaf l X).obj]
  let R : H.obj M.obj ⟶ N.obj := G'.map (retSheaf l p t ht hs h)
  let A : N.obj ⟶ H.obj M.obj := G'.map (adicConstantSheafToLowerStar l p)
  let B := Functor.LaxMonoidal.μ H M.obj M.obj
  have hmul : μ₁ ≫ μ₂ = μ₃ := adicConstantSheaf_μ_comp_map_mul' (l := l) X
  have hmap : H.map μ₁ ≫ H.map μ₂ = H.map μ₃ :=
    (Functor.map_comp H μ₁ μ₂).symm.trans (congrArg H.map hmul)
  have htail : H.map μ₁ ≫ H.map μ₂ ≫ R = H.map μ₃ ≫ R :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun z : H.obj (M.obj ⊗ M.obj) ⟶ H.obj M.obj => z ≫ R) hmap)
  have hfull := congrArg
    (fun z : H.obj (M.obj ⊗ M.obj) ⟶ N.obj => (A ▷ H.obj M.obj) ≫ B ≫ z) htail
  refine hfull.trans ?_
  refine NatTrans.ext (funext fun U ↦ ?_)
  exact ModuleCat.MonoidalCategory.tensor_ext fun a s ↦ ULift.ext
    ((swap_q p t ht hs h U.unop.hom).mulAdic (pullback.fst U.unop.hom p).isOpenMap l a.down s.down)

set_option maxHeartbeats 1800000 in
def retAdic : (p)_*ᵃ[l].obj (AdicSheaf.unit l X) ⟶ AdicSheaf.unit l Y :=
  Mod.homMk (retSheaf l p t ht hs h) (retLinear l p t ht hs h)

omit [IsFinite p] [Surjective p] [AlgebraicGeometry.Etale p] in
set_option maxHeartbeats 1800000 in
lemma unit_hom :
    ((adicUpperStarLowerStarAdjunction l p).unit.app (AdicSheaf.unit l Y) ≫
      (p)_*ᵃ[l].map (adicUpperStarUnitIso l p).hom).hom = adicConstantSheafToLowerStar l p := by
  rw [Mod.comp_hom', adicUpperStarLowerStarAdjunction, Adjunction.modAdjunction_unit_app_hom,
    adicLowerStar_map_hom, adicUpperStarUnitIso, Mod.regularIsoOfIsIso_hom_hom]
  exact ((upperStarLowerStarAdjunction (WeilCoefficients.{0} l) p).homEquiv_unit _ _ _).symm.trans
    (Equiv.apply_symm_apply _ _)

include ht hs h in
set_option maxHeartbeats 1800000 in
theorem unit_split :
    IsSplitMono ((adicUpperStarLowerStarAdjunction l p).unit.app (AdicSheaf.unit l Y)) := by
  refine ⟨⟨⟨(p)_*ᵃ[l].map (adicUpperStarUnitIso l p).hom ≫ retAdic l p t ht hs h, ?_⟩⟩⟩
  rw [← Category.assoc]
  apply Mod.hom_ext
  rw [Mod.comp_hom', unit_hom]
  exact retSheaf_id l p t ht hs h

end
end AstraDiff

end
end
