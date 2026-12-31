import Conjectures.LanglandsBridges.Assembly.Core.RootCover
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace LiuRoot
variable {X T Y Z : Scheme.{0}} {I : Type} {U : I → X.Opens} {D : Square U}

def pull {p : Y ⟶ X} (x : Root D p) (u : T ⟶ Y) : Root D (u ≫ p) where
  x i := u.app _ (x.x i)
  sq i := by
    exact (map_pow (u.app (p ⁻¹ᵁ U i)).hom (x.x i) 2).symm.trans (congrArg (u.app (p ⁻¹ᵁ U i)).hom (x.sq i))
  glue i j := by
    have h := congrArg (u.app (p ⁻¹ᵁ (U i ⊓ U j))) (x.glue i j)
    rw [map_mul] at h
    have nat (a b : Y.Opens) (le : a ≤ b) (w : Γ(Y, b)) :
        T.presheaf.map (homOfLE (show u ⁻¹ᵁ a ≤ u ⁻¹ᵁ b from fun _ h => le h)).op
          (u.app b w) =
        u.app a (Y.presheaf.map (homOfLE le).op w) :=
      congrArg (fun l : Γ(Y, b) ⟶ Γ(T, u ⁻¹ᵁ a) => l w)
        (u.naturality (homOfLE le).op).symm
    exact (nat _ _ (show p ⁻¹ᵁ (U i ⊓ U j) ≤ p ⁻¹ᵁ U i from fun _ h => h.1) _).trans
      (h.trans (congrArg (u.app _ (p.app _ (D.d i j)) * ·)
        (nat _ _ (show p ⁻¹ᵁ (U i ⊓ U j) ≤ p ⁻¹ᵁ U j from fun _ h => h.2) _).symm))

theorem root_ext {f : T ⟶ X} {x y : Root D f} (h : ∀ i, x.x i = y.x i) : x = y := by
  cases x; cases y
  congr
  exact funext h

theorem over_eq {p : Y ⟶ X} {x : Root D p} {f : T ⟶ X}
    {y z : Root D f} {u : T ⟶ Y} (hy : Over x u y) (hz : Over x u z) : y = z :=
  root_ext fun i => eq_of_heq ((hy.2 i).symm.trans (hz.2 i))

theorem pull_over {p : Y ⟶ X} (x : Root D p) (u : T ⟶ Y) :
    Over x u (pull x u) := ⟨rfl,fun _ => HEq.rfl⟩


variable {S : Scheme.{0}} (f : X ⟶ S) (b : S ⟶ X) (z : Root D b)

def FiberRoots : Prop :=
  ∀ (K : Type) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S),
    PreconnectedSpace ↥(pullback f s) ∧
    ∀ t : Spec (.of K) ⟶ pullback f s,
      t ≫ pullback.fst f s = s ≫ b → t ≫ pullback.snd f s = 𝟙 _ →
      ∃ y : Root D (pullback.fst f s), Over y t (pull z s)

def PointedDescent : Prop :=
  ∀ (Y : Scheme.{0}) (p : Y ⟶ X) [IsFinite p] [Etale p]
    (w : S ⟶ Y), w ≫ p = b →
    (∀ (K : Type) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S),
      PreconnectedSpace ↥(pullback f s) ∧
      ∀ t : Spec (.of K) ⟶ pullback f s,
        t ≫ pullback.fst f s = s ≫ b → t ≫ pullback.snd f s = 𝟙 _ →
        ∃ a : pullback f s ⟶ Y, a ≫ p = pullback.fst f s ∧ t ≫ a = s ≫ w) →
    ∃! a : X ⟶ Y, a ≫ p = 𝟙 X ∧ b ≫ a = w

theorem extend_root (he : PointedDescent f b) (h : FiberRoots f b z) :
    ∃! y : Root D (𝟙 X), Over y b z := by
  obtain ⟨Y,p,x,hfin,het,uni⟩ := represent D
  obtain ⟨w,hw,uw⟩ := uni _ _ z
  have hf (K : Type) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S) :
      PreconnectedSpace ↥(pullback f s) ∧
      ∀ t : Spec (.of K) ⟶ pullback f s,
        t ≫ pullback.fst f s = s ≫ b → t ≫ pullback.snd f s = 𝟙 _ →
        ∃ a : pullback f s ⟶ Y, a ≫ p = pullback.fst f s ∧ t ≫ a = s ≫ w := by
    refine ⟨(h K s).1,?_⟩
    intro t l r
    obtain ⟨y,hy⟩ := (h K s).2 t l r
    obtain ⟨a,ha,_⟩ := uni _ _ y
    exact ⟨a,ha.1,(uni _ _ (pull z s)).unique (ha.trans hy) (hw.trans (pull_over z s))⟩
  obtain ⟨a,⟨ap,ba⟩,ua⟩ := he Y p w hw.1 hf
  have ex : ∃ y : Root D (𝟙 X), Over x a y := by
    rw [← ap]
    exact ⟨_,pull_over x a⟩
  obtain ⟨y,hy⟩ := ex
  refine ⟨y,⟨Category.comp_id _,?_⟩,?_⟩
  · intro i
    have hx := hw.2 i
    rw [← ba] at hx
    have ee : HEq (b.app _ (a.app _ (x.x i))) (b.app _ (y.x i)) := by
      have aux {g : X ⟶ X} (v : Root D g) (h : Over x a v) :
          HEq (b.app _ (a.app _ (x.x i))) (b.app _ (v.x i)) := by
        obtain ⟨rfl,hv⟩ := h
        rw [eq_of_heq (hv i)]
        exact HEq.rfl
      exact aux y hy
    exact ee.symm.trans hx
  · intro y' h'
    obtain ⟨a',ha',_⟩ := uni _ _ y'
    have e := ua a' ⟨ha'.1,uw _ (ha'.trans h')⟩
    subst a'
    exact over_eq ha' hy

end LiuRoot
#print axioms LiuRoot.extend_root
