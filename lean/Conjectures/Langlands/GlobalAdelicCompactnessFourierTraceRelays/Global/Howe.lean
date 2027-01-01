import Mathlib.LinearAlgebra.Basis.VectorSpace
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.ThetaFunctor
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.SimpleHead

namespace LanglandsBCKit.GlobalInterfaces

/-! The small theta graph on occurring isomorphism classes. Test objects
can be supplied by a smooth dual on class representatives. The two
head bounds are assertions about submodules of the explicit coinvariants. -/

noncomputable section
namespace LanglandsBCGlobal.Theta

open Representation
universe u v w
variable {G : Type u} {H : Type v} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  (Ω : Representation ℂ (G × H) V)

def flip : Representation ℂ (H × G) V := Ω.comp MulEquiv.prodComm.toMonoidHom

abbrev Tests (G : Type u) [Group G] [TopologicalSpace G] :=
  Irr.{u,w} G → Rep.{w} ℂ G

variable (D : Tests.{u,w} G) (E : Tests.{v,w} H)

def Occurs (x : Irr.{u,w} G) (y : Irr.{v,w} H) : Prop :=
  ∃ Y : Irrep.{v,w} H, Y.isoClass = y ∧
    ∃ f : (big Ω (D x).ρ).IntertwiningMap Y.obj.ρ, f ≠ 0

def Heads : Prop := ∀ x, OneHead (big Ω (D x).ρ)

def support := {x : Irr.{u,w} G // ∃ y, Occurs Ω D x y}

theorem single (heads : Heads Ω D) {x : Irr.{u,w} G} {y z : Irr.{v,w} H}
    (hy : Occurs Ω D x y) (hz : Occurs Ω D x z) : y = z := by
  obtain ⟨Y, rfl, f, hf⟩ := hy
  obtain ⟨Z, rfl, g, hg⟩ := hz
  let _ : Y.obj.ρ.IsIrreducible := Y.property.2
  let _ : Z.obj.ρ.IsIrreducible := Z.property.2
  obtain ⟨e, _⟩ := (heads x).compare f g hf hg
  exact (Y.classEq Z).mpr ⟨e⟩

def Reciprocity : Prop := ∀ x y, Occurs Ω D x y ↔ Occurs (flip Ω) E y x

theorem graph (heads : Heads Ω D) (back : Heads (flip Ω) E)
    (reciprocity : Reciprocity Ω D E) :
    ∃! e : support Ω D ≃ support (flip Ω) E,
      ∀ x : support Ω D, Occurs Ω D x.val (e x).val := by
  have f (x : support Ω D) : ∃ y : support (flip Ω) E, Occurs Ω D x.val y.val := by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨⟨y, x.val, (reciprocity _ _).mp hy⟩, hy⟩
  choose t ht using f
  have inj : Function.Injective t := by
    intro x z he
    have h := ht x
    rw [he] at h
    exact Subtype.ext (single _ _ back ((reciprocity _ _).mp h)
      ((reciprocity _ _).mp (ht z)))
  have sur : Function.Surjective t := by
    intro y
    obtain ⟨x, hx⟩ := y.property
    have hm := (reciprocity _ _).mpr hx
    let a : support Ω D := ⟨x, y.val, hm⟩
    exact ⟨a, Subtype.ext (single _ _ heads (ht a) hm)⟩
  exact ⟨Equiv.ofBijective t ⟨inj, sur⟩, ht,
    fun _ he => Equiv.ext fun x => Subtype.ext (single _ _ heads (he x) (ht x))⟩

theorem occursOfKernel (x : Irr.{u,w} G) (Y : Irrep.{v,w} H)
    (d : Kernel Ω (D x).ρ Y.obj.ρ) (h : ∃ v t, d.form v t ≠ 0) :
    Occurs Ω D x Y.isoClass :=
  ⟨Y, rfl, d.descend, d.nonzero.mpr h⟩

end LanglandsBCGlobal.Theta
end

/-! Exchange the two test factors before taking coinvariants. The
contragredient is used solely through its evaluation pairing. Linear
forms need to be represented only when fixed by an open subgroup. -/

noncomputable section
namespace LanglandsBCGlobal.Theta

open Representation
universe u v w
variable {G : Type u} {H : Type v} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {X A : Rep.{w} ℂ G} {Y B : Rep.{w} ℂ H}

def Duality (X A : Rep.{w} ℂ G) :=
  {b : X.V →ₗ[ℂ] A.V →ₗ[ℂ] ℂ //
    (∀ g x a, b (X.ρ g x) (A.ρ g a) = b x a) ∧
    Function.Injective b ∧ ∀ (l : Module.Dual ℂ A.V) (U : OpenSubgroup G),
      (∀ g ∈ U, ∀ a, l (A.ρ g a) = l a) → l ∈ LinearMap.range b}

namespace Duality

variable (P : Duality X A) (Q : Duality Y B)

abbrev form : X.V →ₗ[ℂ] A.V →ₗ[ℂ] ℂ := P.val

theorem invariant (g : G) (x : X.V) (a : A.V) :
    P.form (X.ρ g x) (A.ρ g a) = P.form x a := P.property.1 g x a

theorem separate {x y : X.V} (eq : ∀ a, P.form x a = P.form y a) : x = y :=
  P.property.2.1 (LinearMap.ext eq)

theorem move (g : G) (x : X.V) (a : A.V) :
    P.form (X.ρ g x) a = P.form x (A.ρ g⁻¹ a) := by
  simpa only [X.ρ.self_inv_apply, A.ρ.self_inv_apply] using
    P.invariant g x (A.ρ g⁻¹ a)

variable {Ω : Representation ℂ (G × H) V} (hl : Smooth (left Ω))
  (f : (big Ω A.ρ).IntertwiningMap Y.ρ)

def scalar : V →ₗ[ℂ] B.V →ₗ[ℂ] Module.Dual ℂ A.V :=
  let c := (TensorProduct.mk ℂ V A.V).compr₂ (Coinvariants.mk (diagonal Ω A.ρ))
  let t := (c.compr₂ f.toLinearMap).compr₂ Q.form
  { toFun v := (t v).flip
    map_add' v w := by rw [map_add]; rfl
    map_smul' z v := by rw [map_smul, RingHom.id_apply]; rfl }

omit [TopologicalSpace G] in
theorem scalarApply (v : V) (b : B.V) (a : A.V) :
    Q.scalar f v b a = Q.form (f (pair Ω A.ρ v a)) b := rfl

include hl in
theorem evaluate (v : V) (b : B.V) :
    P.form (P.form.leftInverse (Q.scalar f v b)) = Q.scalar f v b := by
  obtain ⟨U,hU⟩ := hl v
  have hr : Q.scalar f v b ∈ LinearMap.range P.form := by
    refine P.property.2.2 _ U fun g hg a => ?_
    rw [scalarApply,scalarApply]
    exact congrArg (fun z => Q.form (f z) b)
      (by simpa only [hU g hg] using balance Ω A.ρ g v a)
  obtain ⟨x,hx⟩ := hr
  rw [← hx,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr P.property.2.1)]

def reversed (hl : Smooth (left Ω)) :
    Kernel (flip Ω) B.ρ X.ρ := by
  let t := (Q.scalar f).compr₂ P.form.leftInverse
  have e (v : V) (b : B.V) (a : A.V) :
      P.form (t v b) a = Q.form (f (pair Ω A.ρ v a)) b :=
    DFunLike.congr_fun (P.evaluate Q hl f v b) a
  refine ⟨t,fun h v b => P.separate fun a => ?_,fun g v b => P.separate fun a => ?_⟩
  · change P.form (t (right Ω h v) (B.ρ h b)) a = _
    rw [e,e,← bigPair,f.isIntertwining,Q.invariant]
  · change P.form (t (left Ω g v) b) a = _
    rw [e,P.move,e]
    have he := balance Ω A.ρ g v (A.ρ g⁻¹ a)
    rw [A.ρ.self_inv_apply] at he
    rw [he]

def transpose (hl : Smooth (left Ω)) :
    (big (flip Ω) B.ρ).IntertwiningMap X.ρ := (P.reversed Q f hl).descend

theorem transposeApply (v : V) (b : B.V) (a : A.V) :
    P.form (P.transpose Q f hl (pair (flip Ω) B.ρ v b)) a = Q.form (f (pair Ω A.ρ v a)) b := by
  rw [transpose, Kernel.descendPair]
  exact DFunLike.congr_fun (P.evaluate Q hl f v b) a

theorem twice (hr : Smooth (right Ω)) :
    Q.transpose P (P.transpose Q f hl) hr = f := by
  apply IntertwiningMap.ext
  apply ext Ω A.ρ
  intro v a
  apply Q.separate
  intro b
  exact (Q.transposeApply P hr (P.transpose Q f hl) v a b).trans (P.transposeApply Q hl f v b a)

set_option maxHeartbeats 600000 in
def exchange (hl : Smooth (left Ω)) (hr : Smooth (right Ω)) :
    (big Ω A.ρ).IntertwiningMap Y.ρ ≃ₗ[ℂ] (big (flip Ω) B.ρ).IntertwiningMap X.ρ where
  toFun f := P.transpose Q f hl
  invFun g := Q.transpose (Ω := flip Ω) P g hr
  left_inv f := P.twice Q hl f hr
  right_inv g := Q.twice (Ω := flip Ω) P hr g hl
  map_add' f g := by
    apply IntertwiningMap.ext
    apply ext (flip Ω) B.ρ
    intro v b
    apply P.separate
    intro a
    change P.form (P.transpose Q (f+g) hl (pair (flip Ω) B.ρ v b)) a =
      P.form (P.transpose Q f hl (pair (flip Ω) B.ρ v b) +
        P.transpose Q g hl (pair (flip Ω) B.ρ v b)) a
    rw [map_add,LinearMap.add_apply,transposeApply,transposeApply,transposeApply]
    exact DFunLike.congr_fun (map_add Q.form (f (pair Ω A.ρ v a)) (g (pair Ω A.ρ v a))) b
  map_smul' z f := by
    apply IntertwiningMap.ext
    apply ext (flip Ω) B.ρ
    intro v b
    apply P.separate
    intro a
    change P.form (P.transpose Q (z • f) hl (pair (flip Ω) B.ρ v b)) a =
      P.form (z • P.transpose Q f hl (pair (flip Ω) B.ρ v b)) a
    rw [map_smul,LinearMap.smul_apply,transposeApply,transposeApply]
    exact DFunLike.congr_fun (map_smul Q.form z (f (pair Ω A.ρ v a))) b

end Duality

variable (Ω : Representation ℂ (G × H) V)
  (D : Tests.{u,w} G) (E : Tests.{v,w} H)

theorem occursIff (x : Irr.{u,w} G) (Y : Irrep.{v,w} H) :
    Occurs Ω D x Y.isoClass ↔
      ∃ f : (big Ω (D x).ρ).IntertwiningMap Y.obj.ρ, f ≠ 0 := by
  refine ⟨?_,fun ⟨f,hf⟩ => ⟨Y,rfl,f,hf⟩⟩
  rintro ⟨Z,hZ,f,hf⟩
  obtain ⟨e⟩ := (Z.classEq Y).mp hZ
  refine ⟨e.toIntertwiningMap.comp f, fun h => hf ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply e.injective
  change e.toIntertwiningMap.comp f v = e 0
  rw [h,map_zero]
  rfl

theorem swapOccurrence (hl : Smooth (left Ω)) (hr : Smooth (right Ω))
    (X : Irrep.{u,w} G) (Y : Irrep.{v,w} H)
    (P : Duality X.obj (D X.isoClass)) (Q : Duality Y.obj (E Y.isoClass)) :
    Occurs Ω D X.isoClass Y.isoClass ↔ Occurs (flip Ω) E Y.isoClass X.isoClass := by
  rw [occursIff,occursIff]
  let e := P.exchange Q hl hr
  exact ⟨fun ⟨f,hf⟩ => ⟨e f,fun h => hf (e.injective (h.trans (map_zero e).symm))⟩,
    fun ⟨g,hg⟩ => ⟨e.symm g,fun h => hg (e.symm.injective (h.trans (map_zero e.symm).symm))⟩⟩

def RealizesDuals (D : Tests.{u,w} G) : Prop :=
  ∀ x, ∃ X : Irrep.{u,w} G, X.isoClass = x ∧ Nonempty (Duality X.obj (D x))

theorem reciprocal (hl : Smooth (left Ω)) (hr : Smooth (right Ω))
    (d : RealizesDuals D) (e : RealizesDuals E) : Reciprocity Ω D E := by
  intro x y
  obtain ⟨X,rfl,⟨P⟩⟩ := d x
  obtain ⟨Y,rfl,⟨Q⟩⟩ := e y
  exact swapOccurrence Ω D E hl hr X Y P Q

end LanglandsBCGlobal.Theta
end

end LanglandsBCKit.GlobalInterfaces
