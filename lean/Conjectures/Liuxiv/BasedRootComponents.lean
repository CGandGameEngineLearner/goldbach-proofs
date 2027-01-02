import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

noncomputable section
namespace Liuxiv.BasedRootComponents
open RootPairing
open scoped Classical

variable {ι M N Γ : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    {P : RootPairing ι ℚ M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base)

def linked (i j : b.support) : Prop :=
  Relation.ReflTransGen (fun u v => b.cartanMatrix u v ≠ 0) i j

def Parts := {s : Set b.support // ∃ i, s = {j | linked b i j}}

def roots (c : Parts b) : Submodule ℤ M :=
  Submodule.span ℤ (Set.range fun i : c.val => P.root i.val.val)

def coroots (c : Parts b) : Submodule ℤ N :=
  Submodule.span ℤ (Set.range fun i : c.val => P.coroot i.val.val)

def block (c : Parts b) : Matrix c.val c.val ℤ :=
  b.cartanMatrix.submatrix Subtype.val Subtype.val

def inPart (i : ι) (c : Parts b) : Prop :=
  P.root i ∈ roots b c ∧ P.coroot i ∈ coroots b c

section Graph
omit [P.IsReduced] [P.IsRootSystem] [DecidableEq ι] [Fintype ι]

private def partOf (i : b.support) : Parts b := ⟨{j | linked b i j}, i, rfl⟩

private theorem reversePath {i j : b.support} (h : linked b i j) : linked b j i := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact .head (mt b.cartanMatrix_apply_eq_zero_iff_symm.mp he) ih

private theorem part_eq {i j : b.support} (h : linked b i j) : partOf b i = partOf b j := by
  apply Subtype.ext
  ext k
  exact ⟨fun hk => (reversePath b h).trans hk, fun hk => h.trans hk⟩

private theorem owner (c : Parts b) {i : b.support} (hi : i ∈ c.val) : partOf b i = c := by
  obtain ⟨s, j, rfl⟩ := c
  exact (part_eq b (show linked b j i from hi)).symm

private theorem paths (c : Parts b) (i j : c.val) :
    Relation.ReflTransGen (fun u v => block b c u v ≠ 0) i j := by
  have hj : linked b i.val j.val := by
    change j.val ∈ (partOf b i.val).val
    rw [owner b c i.property]
    exact j.property
  suffices ∀ t : b.support, linked b i.val t → ∃ u : c.val, u.val = t ∧
      Relation.ReflTransGen (fun a b' => block b c a b' ≠ 0) i u by
    obtain ⟨u, hu, hp⟩ := this j.val hj
    rwa [show u = j from Subtype.ext hu] at hp
  intro t h
  induction h with
  | refl => exact ⟨i,rfl,.refl⟩
  | @tail a t h he ih =>
    obtain ⟨u, rfl, hp⟩ := ih
    have ht : t ∈ c.val := by
      have hh : t ∈ (partOf b i.val).val := h.tail he
      rwa [owner b c i.property] at hh
    exact ⟨⟨t,ht⟩,rfl,hp.tail he⟩

private theorem indec (c : Parts b) : (block b c).IsIndecomposable := by
  intro i j A B D e he
  by_contra! hn
  let x : Fin j := ⟨0,Nat.pos_of_ne_zero hn.2⟩
  let y : Fin i := ⟨0,Nat.pos_of_ne_zero hn.1⟩
  have stay (z : c.val) (h : Relation.ReflTransGen (fun u v => block b c u v ≠ 0)
      (e (.inr x)) z) : ∃ t, e.symm z = Sum.inr t := by
    induction h with
    | refl => exact ⟨x, e.symm_apply_apply _⟩
    | @tail u v _ huv ih =>
      obtain ⟨t,ht⟩ := ih
      cases hv : e.symm v with
      | inr s => exact ⟨s,rfl⟩
      | inl s => simp [he, ht, hv] at huv
  obtain ⟨t, ht⟩ := stay _ (paths b c (e (.inr x)) (e (.inl y)))
  simp at ht

private theorem off (c d : Parts b) (hne : c ≠ d) (i : c.val) (j : d.val) :
    P.pairing i.val.val j.val.val = 0 := by
  apply b.cartanMatrix_apply_eq_zero_iff_pairing.mp
  by_contra h
  exact hne ((owner b c i.property).symm.trans
    ((part_eq b (Relation.ReflTransGen.single h)).trans (owner b d j.property)))

private theorem orth (c d : Parts b) (hne : c ≠ d) :
    ∀ x ∈ roots b c, ∀ y ∈ coroots b d, P.toLinearMap x y = 0 := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁,h₂]
  | smul a x _ h => rw [map_zsmul, LinearMap.smul_apply, h, smul_zero]
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => exact map_zero _
    | add _ _ _ _ h₁ h₂ => rw [map_add,h₁,h₂,zero_add]
    | smul _ _ _ h => rw [map_zsmul,h,smul_zero]
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact off b c d hne i j

private theorem direct {A : Type} [AddCommGroup A] [Module ℚ A]
    (v : b.support → A) (hv : LinearIndependent ℚ v) :
    let L := fun c : Parts b => Submodule.span ℤ (Set.range fun i : c.val => v i.val)
    iSupIndep L ∧ (⨆ c, L c) = Submodule.span ℤ (Set.range v) := by
  intro L
  have hi : LinearIndependent ℤ v := hv.restrict_scalars (by
    intro x y h
    simpa only [zsmul_eq_mul, mul_one, Int.cast_inj] using h)
  constructor
  · apply iSupIndep_def.mpr
    intro c
    refine (hi.disjoint_span_image (show Disjoint c.val c.valᶜ from disjoint_compl_right)).mono ?_ ?_
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨_,i.property,rfl⟩
    · apply iSup_le
      intro d
      apply iSup_le
      intro hd
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨j.val, fun hj => hd ((owner b d j.property).symm.trans
        (owner b c hj)),rfl⟩
  · apply le_antisymm
    · apply iSup_le
      intro c
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i.val,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact le_iSup L (partOf b i) (Submodule.subset_span ⟨⟨i,Relation.ReflTransGen.refl⟩,rfl⟩)

private theorem atBase (i : b.support) : inPart b i.val (partOf b i) := by
  let j : (partOf b i).val := ⟨i,Relation.ReflTransGen.refl⟩
  exact ⟨Submodule.subset_span ⟨j,rfl⟩, Submodule.subset_span ⟨j,rfl⟩⟩

private theorem reflect_in (i j : ι) (c d : Parts b) (hi : inPart b i c) (hj : inPart b j d) :
    inPart b (P.reflectionPerm j i) c := by
  have main {A : Type} [AddCommGroup A] [Module ℚ A] (L : Parts b → Submodule ℤ A)
      (x y : A) (hx : x ∈ L c) (hy : y ∈ L d) (u v : ι)
      (ho : c ≠ d → P.pairing u v = 0) : x - P.pairing u v • y ∈ L c := by
    by_cases h : c = d
    · subst d
      rw [← P.algebraMap_pairingIn ℤ, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]
      exact (L c).sub_mem hx ((L c).smul_mem _ hy)
    · rw [ho h, zero_smul, sub_zero]; exact hx
  constructor
  · rw [P.root_reflectionPerm, P.reflection_apply_root]
    exact main (roots b) _ _ hi.1 hj.1 i j (fun h => orth b c d h _ hi.1 _ hj.2)
  · rw [P.coroot_reflectionPerm, P.coreflection_apply, P.root'_coroot_eq_pairing]
    exact main (coroots b) _ _ hi.2 hj.2 j i (fun h => orth b d c h.symm _ hj.1 _ hi.2)

end Graph

omit [P.IsReduced] in
private theorem finiteBlock (c : Parts b) : (block b c).IsFiniteCartan := by
  have h := b.cartanMatrix_isFiniteCartan
  refine ⟨fun i => h.diag i.val, fun i j hij => h.offDiag_nonpos _ _
    (fun e => hij (Subtype.ext e)), fun i j => h.zero_comm i.val j.val, ?_⟩
  obtain ⟨d,hd,hp⟩ := h.exists_posDef
  refine ⟨fun i => d i.val, fun i => hd i.val, ?_⟩
  have he : Matrix.diagonal (fun i : c.val => d i.val) * block b c =
      (Matrix.diagonal d * b.cartanMatrix).submatrix Subtype.val Subtype.val := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.submatrix_apply, Matrix.diagonal_mul]
    rfl
  rw [he]
  exact hp.submatrix Subtype.val_injective

theorem decompose (base : P.Base) :
    (∀ c : Parts base, Nonempty c.val ∧ (block base c).IsFiniteCartan ∧
      (block base c).IsIndecomposable ∧
      ∀ i j : c.val, Relation.ReflTransGen (fun u v => block base c u v ≠ 0) i j) ∧
    (iSupIndep (roots base) ∧ (⨆ c, roots base c) = P.rootSpan ℤ) ∧
    (iSupIndep (coroots base) ∧ (⨆ c, coroots base c) = P.flip.rootSpan ℤ) ∧
    (∀ i : ι, ∃! c, inPart base i c) ∧
    ∀ c d, c ≠ d → ∀ x ∈ roots base c, ∀ y ∈ coroots base d, P.toLinearMap x y = 0 := by
  have hr := direct base (fun i => P.root i.val) base.linearIndepOn_root
  have hc := direct base (fun i => P.coroot i.val) base.linearIndepOn_coroot
  refine ⟨?_, ⟨hr.1, ?_⟩, ⟨hc.1, ?_⟩, ?_, orth base⟩
  · intro c
    refine ⟨?_, finiteBlock base c, indec base c, paths base c⟩
    obtain ⟨s,i,rfl⟩ := c
    exact ⟨⟨i,Relation.ReflTransGen.refl⟩⟩
  · have he := base.span_int_root_support
    rw [Set.image_eq_range] at he
    exact hr.2.trans he
  · have he := base.span_int_coroot_support
    rw [Set.image_eq_range] at he
    exact hc.2.trans he
  · intro i
    have hex : ∃ c, inPart base i c := by
      apply base.induction_reflect i
      · rintro j ⟨c,hj⟩
        exact ⟨c, reflect_in base j j c c hj hj⟩
      · exact fun j hj => ⟨_, atBase base ⟨j,hj⟩⟩
      · rintro j k ⟨c,hj⟩ hk
        exact ⟨c, reflect_in base j k c _ hj (atBase base ⟨k,hk⟩)⟩
    obtain ⟨c,hc'⟩ := hex
    refine ⟨c,hc',fun d hd => by_contra fun hne => ?_⟩
    exact P.ne_zero i (Submodule.disjoint_def.mp (hr.1.pairwiseDisjoint hne) _ hd.1 hc'.1)

variable [Group Γ] (a : Γ →* P.Aut)

def based : Prop :=
  ∀ g i, (a g).indexEquiv i ∈ b.support ↔ i ∈ b.support

section Transport
omit [P.IsReduced] [P.IsRootSystem] [Fintype ι] [DecidableEq ι]

private def restrictPerm {A G : Type} [Group G] (f : G →* Equiv.Perm A)
    (s : Set A) (h : ∀ g x, f g x ∈ s ↔ x ∈ s) : G →* Equiv.Perm s :=
  MonoidHom.mk' (fun g => (f g).subtypePerm (h g)) fun g t => by
    apply Equiv.Perm.ext
    intro x
    apply Subtype.ext
    change f (g*t) x.val = f g (f t x.val)
    rw [map_mul]; rfl

private theorem image_path (u : Equiv.Perm b.support)
    (hu : ∀ i j, b.cartanMatrix (u i) (u j) = b.cartanMatrix i j)
    (i j : b.support) (h : linked b i j) : linked b (u i) (u j) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (by rw [hu]; exact he)

private def transport (u : Γ →* Equiv.Perm b.support)
    (hu : ∀ g i j, b.cartanMatrix (u g i) (u g j) = b.cartanMatrix i j)
    (g : Γ) (c : Parts b) : Parts b := by
  refine ⟨u g '' c.val, ?_⟩
  obtain ⟨s, i, rfl⟩ := c
  refine ⟨u g i, ?_⟩
  ext j
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact image_path b (u g) (hu g) i x hx
  · intro hj
    have hi := image_path b (u g⁻¹) (hu g⁻¹) _ _ (show linked b (u g i) j from hj)
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at hi
    exact ⟨u g⁻¹ j, hi, by rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl⟩

private def partAction (u : Γ →* Equiv.Perm b.support)
    (hu : ∀ g i j, b.cartanMatrix (u g i) (u g j) = b.cartanMatrix i j) :
    Γ →* Equiv.Perm (Parts b) := by
  let T := transport b u hu
  have hm (g t : Γ) (c : Parts b) : T (g*t) c = T g (T t c) := by
    apply Subtype.ext
    change u (g*t) '' c.val = u g '' (u t '' c.val)
    rw [map_mul, Set.image_image]; rfl
  have h1 (c : Parts b) : T 1 c = c := by
    apply Subtype.ext
    change u 1 '' c.val = _
    rw [map_one]
    exact Set.image_id _
  refine MonoidHom.mk' (fun g => ⟨T g, T g⁻¹, ?_, ?_⟩) ?_
  · intro c; rw [← hm, inv_mul_cancel, h1]
  · intro c; rw [← hm, mul_inv_cancel, h1]
  · exact fun g t => Equiv.Perm.ext (hm g t)

private theorem span_image {A : Type} [AddCommGroup A] [Module ℚ A]
    (v : b.support → A) (u : Equiv.Perm b.support) (f : A ≃ₗ[ℚ] A)
    (he : ∀ i, f (v i) = v (u i)) (c d : Parts b) (hd : d.val = u '' c.val) (x : A) :
    f x ∈ Submodule.span ℤ (Set.range fun i : d.val => v i.val) ↔
      x ∈ Submodule.span ℤ (Set.range fun i : c.val => v i.val) := by
  have eq : Set.range (fun i : d.val => v i.val) =
      (f.restrictScalars ℤ).toLinearMap '' Set.range (fun i : c.val => v i.val) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj,hji⟩ := (show i.val ∈ u '' c.val by rw [← hd]; exact i.property)
      exact ⟨v j, ⟨⟨j,hj⟩,rfl⟩, (he j).trans (congrArg v hji)⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨⟨u i.val, by rw [hd]; exact ⟨_,i.property,rfl⟩⟩, (he i.val).symm⟩
  rw [eq, ← Submodule.map_span]
  constructor
  · rintro ⟨y,hy,heq⟩
    exact f.injective heq ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

private theorem fixed_span {A : Type} [AddCommGroup A] [Module ℚ A]
    (v : b.support → A) (u : Equiv.Perm b.support) (f : A ≃ₗ[ℚ] A)
    (he : ∀ i, f (v i) = v (u i)) (c : Parts b) (hc : ∀ i : c.val, u i.val = i.val) :
    ∀ x ∈ Submodule.span ℤ (Set.range fun i : c.val => v i.val), f x = x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact (he i.val).trans (congrArg v (hc i))
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | smul a x _ hx => rw [map_zsmul,hx]

end Transport

theorem action (hb : based b a) :
    ∃ (u : Γ →* Equiv.Perm b.support) (v : Γ →* Equiv.Perm (Parts b)),
    (∀ g i, (u g i).val = (a g).indexEquiv i.val) ∧
    (∀ g i j, b.cartanMatrix (u g i) (u g j) = b.cartanMatrix i j) ∧
    (∀ g c, (v g c).val = u g '' c.val) ∧
    (∀ g c i, inPart b ((a g).indexEquiv i) (v g c) ↔ inPart b i c) ∧
    (∀ g c x, (a g).weightEquiv x ∈ roots b (v g c) ↔ x ∈ roots b c) ∧
    (∀ g c y, (a g).coweightEquiv.symm y ∈ coroots b (v g c) ↔ y ∈ coroots b c) ∧
    a.ker = u.ker ∧
    ∀ c : Parts b, ∀ H : Subgroup Γ, (∀ g ∈ H, v g c = c) →
      ∃ w : H →* Equiv.Perm c.val,
        (∀ g i, (w g i).val = u g.val i.val) ∧
        (∀ g i j, block b c (w g i) (w g j) = block b c i j) ∧
        ∀ g : H, w g = 1 ↔
          (∀ x ∈ roots b c, (a g.val).weightEquiv x = x) ∧
          (∀ y ∈ coroots b c, (a g.val).coweightEquiv.symm y = y) := by
  let u := restrictPerm ((RootPairing.Equiv.indexHom P).comp a) (b.support : Set ι) hb
  have hu (g : Γ) (i : b.support) : (u g i).val = (a g).indexEquiv i.val := rfl
  have hmat (g : Γ) (i j : b.support) : b.cartanMatrix (u g i) (u g j) = b.cartanMatrix i j := by
    apply FaithfulSMul.algebraMap_injective ℤ ℚ
    simp only [Base.cartanMatrix, Base.cartanMatrixIn_def, algebraMap_pairingIn, hu]
    simp
  let v := partAction b u hmat
  have hv (g : Γ) (c : Parts b) : (v g c).val = u g '' c.val := rfl
  have hr (g : Γ) (i : ι) : (a g).weightEquiv (P.root i) = P.root ((a g).indexEquiv i) := by
    simp [Hom.root_weightMap_apply]
  have hc (g : Γ) (i : ι) : (a g).coweightEquiv.symm (P.coroot i) = P.coroot ((a g).indexEquiv i) := by
    apply (a g).coweightEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    simp [Hom.coroot_coweightMap_apply]
  have hr' (g : Γ) (c : Parts b) (x : M) :
      (a g).weightEquiv x ∈ roots b (v g c) ↔ x ∈ roots b c :=
    span_image b (fun i => P.root i.val) (u g) (a g).weightEquiv
      (fun i => hr g i.val) c _ (hv g c) x
  have hc' (g : Γ) (c : Parts b) (y : N) :
      (a g).coweightEquiv.symm y ∈ coroots b (v g c) ↔ y ∈ coroots b c :=
    span_image b (fun i => P.coroot i.val) (u g) (a g).coweightEquiv.symm
      (fun i => hc g i.val) c _ (hv g c) y
  refine ⟨u,v,hu,hmat,hv,?_,hr',hc',?_,?_⟩
  · intro g c i
    have forward (d : Parts b) (hi : inPart b i d) :
        inPart b ((a g).indexEquiv i) (v g d) := by
      unfold inPart
      rw [← hr, ← hc, hr', hc']
      exact hi
    refine ⟨?_, forward c⟩
    intro hi
    obtain ⟨d,hd,_⟩ := (decompose b).2.2.2.1 i
    have he := (decompose b).2.2.2.1 ((a g).indexEquiv i)
    exact (v g).injective (he.unique (forward d hd) hi) ▸ hd
  · ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    constructor
    · intro he
      apply Equiv.Perm.ext
      intro i
      apply Subtype.ext
      rw [hu,he]; rfl
    · intro he
      apply RootPairing.Equiv.weightHom_injective P
      rw [map_one, RootPairing.Equiv.weightHom_apply]
      apply LinearEquiv.toLinearMap_injective
      apply b.toWeightBasis.ext
      intro i
      rw [Base.toWeightBasis_apply]
      change (a g).weightEquiv (P.root i.val) = P.root i.val
      rw [hr, ← hu, he]; rfl
  · intro c H hh
    have hmem (g : H) (i : b.support) : u g.val i ∈ c.val ↔ i ∈ c.val := by
      have he : u g.val '' c.val = c.val := (hv _ c).symm.trans (congrArg Subtype.val (hh _ g.property))
      exact (show u g.val i ∈ c.val ↔ u g.val i ∈ u g.val '' c.val by rw [he]).trans
        ⟨by rintro ⟨j,hj,hji⟩; exact (u g.val).injective hji ▸ hj, fun hi => ⟨i,hi,rfl⟩⟩
    let w := restrictPerm (u.comp H.subtype) c.val hmem
    refine ⟨w, fun _ _ => rfl, fun g i j => hmat g.val i.val j.val, ?_⟩
    intro g
    constructor
    · intro he
      have heq (i : c.val) : u g.val i.val = i.val := congrArg Subtype.val (DFunLike.congr_fun he i)
      exact ⟨fixed_span b (fun i => P.root i.val) (u g.val) (a g.val).weightEquiv
        (fun i => hr g.val i.val) c heq,
        fixed_span b (fun i => P.coroot i.val) (u g.val) (a g.val).coweightEquiv.symm
          (fun i => hc g.val i.val) c heq⟩
    · intro he
      apply Equiv.Perm.ext
      intro i
      apply Subtype.ext
      apply Subtype.ext
      apply P.root.injective
      exact (hr g.val i.val.val).symm.trans (he.1 _ (Submodule.subset_span ⟨i,rfl⟩))

end Liuxiv.BasedRootComponents
end
