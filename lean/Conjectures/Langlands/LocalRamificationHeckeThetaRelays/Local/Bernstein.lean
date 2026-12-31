import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Generators

namespace LanglandsBCKit.LocalInterfaces

/-! Reconstruction of the center from compact open levels. Compatibility
uses all maps between levels. Centrality separately at each level is weaker. -/

noncomputable section
namespace LanglandsBCLocal.Coset

universe u

abbrev Level (G : Type u) [Group G] [TopologicalSpace G] :=
  {K : OpenSubgroup G // IsCompact (K : Set G)}

variable {G : Type u} [Group G] [TopologicalSpace G]

def commonLevel [IsTopologicalGroup G] (K L : Level G) : Level G :=
  ⟨K.val ⊓ L.val, K.property.inter_right L.val.isClosed⟩

def transition {K L : Level G} (h : K.val ≤ L.val) :
    (action K.val).IntertwiningMap (action L.val) :=
  extend K.val (ρ := action L.val) (v := delta L.val) (fun g hg => fixed _ g (h hg))

theorem transitionDelta {K L : Level G} (h : K.val ≤ L.val) :
    transition h (delta K.val) = delta L.val := extendDelta _ _

abbrev Family (G : Type u) [Group G] [TopologicalSpace G] :=
  {z : ∀ K : Level G, (action K.val).IntertwiningMap (action K.val) //
    ∀ (K L : Level G) (f : (action K.val).IntertwiningMap (action L.val)),
      (z L).comp f = f.comp (z K)}

variable [IsTopologicalGroup G] (z : Family G)
  {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

theorem consistent {K L : Level G} (f : (action K.val).IntertwiningMap ρ)
    (g : (action L.val).IntertwiningMap ρ) (h : f (delta K.val) = g (delta L.val)) :
    f (z.val K (delta K.val)) = g (z.val L (delta L.val)) := by
  let J := commonLevel K L
  let p := transition (K := J) (L := K) inf_le_left
  let q := transition (K := J) (L := L) inf_le_right
  have ep : p (delta J.val) = delta K.val := transitionDelta _
  have eq : q (delta J.val) = delta L.val := transitionDelta _
  have e : f.comp p = g.comp q := detect J.val (by
    rw [f.comp_apply, g.comp_apply, ep, eq, h])
  calc
    _ = f (((z.val K).comp p) (delta J.val)) := by rw [Representation.IntertwiningMap.comp_apply, ep]
    _ = (f.comp p) (z.val J (delta J.val)) := by rw [z.property J K p]; rfl
    _ = g (((z.val L).comp q) (delta J.val)) := by rw [e, z.property J L q]; rfl
    _ = _ := by rw [Representation.IntertwiningMap.comp_apply, eq]

variable (c : Nonempty (Level G))

include c in
theorem represents (X : SmoothRep.{u,u} G) (x : X.obj.V) :
    ∃ (K : Level G) (f : (action K.val).IntertwiningMap X.obj.ρ), f (delta K.val) = x := by
  obtain ⟨U⟩ := c
  obtain ⟨K, hk, hx⟩ := Smooth.compactOpen X.property ⟨_, U.property⟩ x
  exact ⟨⟨K, hk⟩, extend K hx, extendDelta _ _⟩

include c in
theorem existsValue (X : SmoothRep.{u,u} G) (x : X.obj.V) :
    ∃ y : X.obj.V, ∀ (K : Level G) (f : (action K.val).IntertwiningMap X.obj.ρ),
      f (delta K.val) = x → f (z.val K (delta K.val)) = y := by
  obtain ⟨L, g, rfl⟩ := represents c X x
  exact ⟨_, fun K f h => consistent z (K := K) (L := L) f g h⟩

def value (X : SmoothRep.{u,u} G) (x : X.obj.V) := (existsValue z c X x).choose

theorem formula (X : SmoothRep.{u,u} G) (K : Level G)
    (f : (action K.val).IntertwiningMap X.obj.ρ) :
    value z c X (f (delta K.val)) = f (z.val K (delta K.val)) :=
  ((existsValue z c X _).choose_spec K f rfl).symm

theorem valueAdd (X : SmoothRep.{u,u} G) (x y : X.obj.V) :
    value z c X (x + y) = value z c X x + value z c X y := by
  obtain ⟨K, f, rfl⟩ := represents c X x
  obtain ⟨L, g, rfl⟩ := represents c X y
  let J := commonLevel K L
  let p := f.comp (transition (K := J) (L := K) inf_le_left)
  let q := g.comp (transition (K := J) (L := L) inf_le_right)
  have ep : p (delta J.val) = f (delta K.val) := congrArg f (transitionDelta _)
  have eq : q (delta J.val) = g (delta L.val) := congrArg g (transitionDelta _)
  rw [← ep, ← eq, formula z c X J p, formula z c X J q]
  exact formula z c X J (p + q)

theorem valueSmul (X : SmoothRep.{u,u} G) (a : ℂ) (x : X.obj.V) :
    value z c X (a • x) = a • value z c X x := by
  obtain ⟨K, f, rfl⟩ := represents c X x
  rw [formula z c X K f]
  exact formula z c X K (a • f)

theorem valueMap (X Y : SmoothRep.{u,u} G) (f : X.obj.ρ.IntertwiningMap Y.obj.ρ) (x : X.obj.V) :
    value z c Y (f x) = f (value z c X x) := by
  obtain ⟨K, g, rfl⟩ := represents c X x
  rw [formula z c X K g]
  exact formula z c Y K (f.comp g)

theorem valueGenerator (K : Level G) (x : (generator K.val).obj.V) :
    value z c (generator K.val) x = z.val K x := by
  obtain ⟨L, f, rfl⟩ := represents c (generator K.val) x
  rw [formula z c _ L f]
  change (f.comp (z.val L)) (delta L.val) = ((z.val K).comp f) (delta L.val)
  rw [z.property]

def operator (X : SmoothRep.{u,u} G) : X.obj.ρ.IntertwiningMap X.obj.ρ where
  toLinearMap := { toFun := value z c X, map_add' := valueAdd z c X, map_smul' := valueSmul z c X }
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    change value z c X (X.obj.ρ g x) = X.obj.ρ g (value z c X x)
    obtain ⟨K, f, rfl⟩ := represents c X x
    rw [← f.isIntertwining, valueMap z c (generator K.val) X f,
      valueGenerator z c K, formula z c X K f, (z.val K).isIntertwining, f.isIntertwining]

def assemble : BernsteinCenter.{u,u} G :=
  CategoryTheory.End.of
    { app := fun X => CategoryTheory.ObjectProperty.homMk (Rep.ofHom (operator z c X))
      naturality := by
        intro X Y f
        apply smoothExt
        exact valueMap z c X Y f.hom.hom }

def restrict (Z : BernsteinCenter.{u,u} G) : Family G :=
  ⟨fun K => (Z.app (generator K.val)).hom.hom, by
    intro K L f
    let g : Quiver.Hom (generator K.val) (generator L.val) :=
      CategoryTheory.ObjectProperty.homMk (Rep.ofHom f)
    exact congrArg (smoothHom _ _) (Z.naturality g)⟩

theorem restrictAssemble : restrict (assemble z c) = z := by
  apply Subtype.ext
  funext K
  exact Representation.IntertwiningMap.ext (LinearMap.ext (valueGenerator z c K))

include c in
theorem restrictInjective : Function.Injective (restrict (G := G)) := by
  intro Z W h
  apply CategoryTheory.CatCenter.ext
  intro X
  apply smoothExt
  intro x
  obtain ⟨K, f, rfl⟩ := represents c X x
  let g : Quiver.Hom (generator K.val) X := CategoryTheory.ObjectProperty.homMk (Rep.ofHom f)
  have e : Z.app (generator K.val) = W.app (generator K.val) :=
    (smoothHom _ _).injective (congrFun (congrArg Subtype.val h) K)
  have t := (Z.naturality g).trans ((congrArg (fun r => CategoryTheory.CategoryStruct.comp r g)
    e).trans (W.naturality g).symm)
  exact congrArg (fun r => (smoothHom _ _ r) (delta K.val)) t

def centerEquiv : BernsteinCenter.{u,u} G ≃ Family G :=
  Equiv.ofBijective restrict ⟨restrictInjective c, fun z => ⟨assemble z c, restrictAssemble z c⟩⟩

end LanglandsBCLocal.Coset
end

end LanglandsBCKit.LocalInterfaces
