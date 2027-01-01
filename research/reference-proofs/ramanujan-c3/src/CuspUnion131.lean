import FSConsequence130
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module
noncomputable section
variable {F : Type} [Field F] {n m : ℕ} {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  (K₀ : BundleLevel G.group.adelic)

def cuspUnion (_base : BundleLevel G.group.adelic) :
    Submodule ℂ (I.I → G.group.adelic → ℂ) := by
  refine ⟨⟨⟨{f | ∃ K : BundleLevel G.group.adelic, ∀ i, f i ∈ cuspidalComponents k I J Λ K.group i},?_⟩,⟨_base,fun _ => Submodule.zero_mem _⟩⟩,?_⟩
  ·
    rintro f g ⟨K,h⟩ ⟨L,t⟩
    let M := K.common L
    have a : M.group ≤ K.group := inf_le_left
    have b : M.group ≤ L.group := inf_le_right
    exact ⟨M,fun i => Submodule.add_mem _
      (component_le k I J Λ a K.compact M.op i (h i))
      (component_le k I J Λ b L.compact M.op i (t i))⟩
  ·
    rintro c f ⟨K,h⟩
    exact ⟨K,fun i => Submodule.smul_mem _ c (h i)⟩

def cuspIn (K : BundleLevel G.group.adelic) :
    CuspidalBundle k I J Λ K.group →ₗ[ℂ] cuspUnion k I J Λ K₀ where
  toFun f := ⟨fun i => (f i).val,K,fun i => (f i).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cuspIn_injective (K : BundleLevel G.group.adelic) :
    Function.Injective (cuspIn k I J Λ K₀ K) := by
  intro x y h
  have e : (fun i => (x i).val) = (fun i => (y i).val) := congrArg Subtype.val h
  exact funext fun i => Subtype.ext (congrFun e i)

theorem cuspIn_cover (x : cuspUnion k I J Λ K₀) :
    ∃ K y, cuspIn k I J Λ K₀ K y = x := by
  obtain ⟨K,h⟩ := x.property
  exact ⟨K,fun i => ⟨x.val i,h i⟩,rfl⟩

theorem cuspIn_pair (x y : cuspUnion k I J Λ K₀) :
    ∃ K a b, cuspIn k I J Λ K₀ K a = x ∧ cuspIn k I J Λ K₀ K b = y := by
  obtain ⟨K,a,rfl⟩ := cuspIn_cover k I J Λ K₀ x
  obtain ⟨L,b,rfl⟩ := cuspIn_cover k I J Λ K₀ y
  let M := K.common L
  have h : M.group ≤ K.group := inf_le_left
  have t : M.group ≤ L.group := inf_le_right
  exact ⟨M,refineBundle k I J Λ h K.compact M.op a,refineBundle k I J Λ t L.compact M.op b,rfl,rfl⟩

variable (T : BundleOperators k I J Λ B)

def CuspExtension (A : ExcursionWord (absoluteGaloisGroup F) B.G B.J →
    End ℂ (cuspUnion k I J Λ K₀)) : Prop :=
  ∀ w K y, A w (cuspIn k I J Λ K₀ K y) = cuspIn k I J Λ K₀ K (T K w y)


theorem cusp_function (ht : BundleCompatible k I J Λ T) :
    ∃ f : ExcursionWord (absoluteGaloisGroup F) B.G B.J →
      cuspUnion k I J Λ K₀ → cuspUnion k I J Λ K₀,
    ∀ w K y, f w (cuspIn k I J Λ K₀ K y) = cuspIn k I J Λ K₀ K (T K w y) := by
  let j := cuspIn k I J Λ K₀
  choose D a ha using cuspIn_cover k I J Λ K₀
  let f := fun w x => j (D x) (T (D x) w (a x))
  have hf : ∀ w K y, f w (j K y) = j K (T K w y) := by
    intro w K y
    let x := j K y
    let M := (D x).common K
    have l : M.group ≤ (D x).group := inf_le_left
    have r : M.group ≤ K.group := inf_le_right
    let u := refineBundle k I J Λ l (D x).compact M.op
    let v := refineBundle k I J Λ r K.compact M.op
    have e : u (a x) = v y := cuspIn_injective k I J Λ K₀ M (ha x)
    change j M (u (T (D x) w (a x))) = j M (v (T K w y))
    exact congrArg (j M) ((ht _ _ l w _).trans
      ((congrArg (T M w) e).trans (ht _ _ r w y).symm))
  exact ⟨f,hf⟩

theorem glue_linear {D X : Type} [AddCommGroup X] [Module ℂ X]
    {Y : D → Type} [∀ d, AddCommGroup (Y d)] [∀ d, Module ℂ (Y d)]
    (j : ∀ d, Y d →ₗ[ℂ] X) (T' : ∀ d, End ℂ (Y d))
    (pair : ∀ x y, ∃ d a b, j d a = x ∧ j d b = y)
    (g : X → X) (h : ∀ d y, g (j d y) = j d (T' d y)) :
    ∃ R : End ℂ X, ∀ x, R x = g x := by
  refine ⟨{
    toFun := g
    map_add' := by
      intro x y
      obtain ⟨d,u,v,rfl,rfl⟩ := pair x y
      rw [← map_add,h,h,h,map_add,map_add]
    map_smul' := by
      intro c x
      obtain ⟨d,u,_,rfl,_⟩ := pair x 0
      change g (c • j d u) = c • g (j d u)
      rw [← map_smul,h,h,map_smul,map_smul] },fun _ => rfl⟩

theorem cusp_glue (ht : BundleCompatible k I J Λ T) :
    ∃! A, CuspExtension k I J Λ K₀ T A := by
  let j := cuspIn k I J Λ K₀
  obtain ⟨f,hf⟩ := cusp_function k I J Λ K₀ T ht
  choose A hA using fun w => glue_linear j (fun K => T K w) (cuspIn_pair k I J Λ K₀) (f w) (hf w)
  have extA : CuspExtension k I J Λ K₀ T A := fun w K y => (hA w _).trans (hf w K y)
  refine ⟨A,extA,?_⟩
  intro R hR
  funext w
  apply LinearMap.ext
  intro x
  obtain ⟨K,u,rfl⟩ := cuspIn_cover k I J Λ K₀ x
  exact (hR w K u).trans (extA w K u).symm

#print axioms cusp_glue

theorem extension_compatible (A : ExcursionWord (absoluteGaloisGroup F) B.G B.J →
    End ℂ (cuspUnion k I J Λ K₀)) (h : CuspExtension k I J Λ K₀ T A) :
    BundleCompatible k I J Λ T := by
  intro K L le w y
  apply cuspIn_injective k I J Λ K₀ L
  exact (h w K y).symm.trans (h w L (refineBundle k I J Λ le K.compact L.op y))

theorem extension_commute (A : ExcursionWord (absoluteGaloisGroup F) B.G B.J →
    End ℂ (cuspUnion k I J Λ K₀)) (h : CuspExtension k I J Λ K₀ T A) :
    (∀ i j, Commute (A i) (A j)) ↔ ∀ K i j, Commute (T K i) (T K j) := by
  constructor
  · intro c K i j
    apply LinearMap.ext
    intro x
    apply cuspIn_injective k I J Λ K₀ K
    have e := DFunLike.congr_fun (c i j).eq (cuspIn k I J Λ K₀ K x)
    simp only [mul_apply_eq_comp,h i K,h j K] at e
    exact e
  · intro c i j
    apply LinearMap.ext
    intro x
    obtain ⟨K,y,rfl⟩ := cuspIn_cover k I J Λ K₀ x
    simp only [mul_apply_eq_comp,h i K,h j K]
    exact congrArg (cuspIn k I J Λ K₀ K) (DFunLike.congr_fun (c K i j).eq y)

#print axioms extension_commute
#print axioms extension_compatible
