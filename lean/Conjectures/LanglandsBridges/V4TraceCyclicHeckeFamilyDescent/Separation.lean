import Mathlib
import Conjectures.LanglandsBridges.V4TraceCyclicHeckeFamilyDescent.Density

namespace CH

variable {k Z I : Type} [Field k] [Fintype I] [DecidableEq I]

def semis (R : Z → Matrix I I k) : Prop :=
  ∀ S : Submodule k (I → k), (∀ z v, v ∈ S → (R z).mulVec v ∈ S) →
    ∃ U : Submodule k (I → k), IsCompl S U ∧ ∀ z v, v ∈ U → (R z).mulVec v ∈ U

def hom (R S : Z → Matrix I I k) : Submodule k (Matrix I I k) := by
  refine ⟨⟨⟨{b | ∀ z, b * S z = R z * b}, ?_⟩, ?_⟩, ?_⟩
  · intro a b ha hb z
    rw [add_mul,mul_add,ha z,hb z]
  · intro z
    simp
  · intro c a ha z
    rw [Matrix.smul_mul, Matrix.mul_smul, ha z]

theorem sep [CharZero k] (R S : Z → Matrix I I k) (hr : semis R) (hs : semis S)
    (b : Matrix I I k) (hb : b ∈ hom R S)
    (ht : ∀ a ∈ hom S R, Matrix.trace (b*a) = 0) : b = 0 := by
  classical
  change ∀ z, b * S z = R z * b at hb
  let f := Matrix.toLin' b
  have hf (z : Z) (x : I → k) : f ((S z).mulVec x) = (R z).mulVec (f x) := by
    change b.mulVec _ = (R z).mulVec (b.mulVec x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hb z]
  obtain ⟨U,hu,hU⟩ := hr (LinearMap.range f) (by
    rintro z _ ⟨x,rfl⟩
    exact ⟨_,hf z x⟩)
  obtain ⟨V,hv,hV⟩ := hs (LinearMap.ker f) (by
    intro z x hx
    rw [LinearMap.mem_ker,hf,LinearMap.mem_ker.mp hx,Matrix.mulVec_zero])
  let P := (LinearMap.range f).projection U hu
  have hP (z : Z) (x : I → k) : P ((R z).mulVec x) = (R z).mulVec (P x) := by
    have hm : x ∈ LinearMap.range f ⊔ U := by rw [hu.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y,⟨w,rfl⟩,t,ht,rfl⟩ := Submodule.mem_sup.mp hm
    have hy : f w ∈ LinearMap.range f := ⟨w,rfl⟩
    have hy' : (R z).mulVec (f w) ∈ LinearMap.range f := ⟨_,hf z w⟩
    unfold P
    rw [Matrix.mulVec_add,map_add,map_add,Submodule.projection_apply_of_mem_left hu hy',
      Submodule.projection_apply_of_mem_right hu (hU z t ht),
      Submodule.projection_apply_of_mem_left hu hy,
      Submodule.projection_apply_of_mem_right hu ht,add_zero,add_zero]
  obtain ⟨s,hs'⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let Q := V.projection (LinearMap.ker f) hv.symm
  let g := Q.comp (s.comp ((LinearMap.range f).projectionOnto U hu))
  have hfg (x : I → k) : f (g x) = P x := by
    let y := (LinearMap.range f).projectionOnto U hu x
    have hy : f (s y) = y.val := congrArg Subtype.val (LinearMap.congr_fun hs' y)
    have hq : s y - Q (s y) ∈ LinearMap.ker f := Submodule.sub_projection_mem hv.symm _
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at hq
    exact hq.symm.trans hy
  have hg (x : I → k) : g x ∈ V := Submodule.projection_apply_mem hv.symm _
  have hgc (z : Z) (x : I → k) : g ((R z).mulVec x) = (S z).mulVec (g x) := by
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hv.disjoint
    · rw [LinearMap.mem_ker,map_sub,hfg,hf,hfg,hP,sub_self]
    · exact V.sub_mem (hg _) (hV z _ (hg x))
  let a := LinearMap.toMatrix' g
  have ha : a ∈ hom S R := by
    intro z
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    dsimp only [a]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec, hgc]
  have hab : Matrix.toLin' (b*a) = P := by
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    exact LinearMap.ext hfg
  have hzero : P = 0 := by
    apply (LinearMap.IsIdempotentElem.trace_eq_zero_iff (Submodule.isIdempotentElem_projection hu)).mp
    change LinearMap.trace k (I → k) P = 0
    rw [← hab, Matrix.trace_toLin'_eq, ht a ha]
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  have h : P (f x) = f x := Submodule.projection_apply_of_mem_left hu ⟨x,rfl⟩
  rw [hzero, LinearMap.zero_apply] at h
  rw [Matrix.zero_mulVec]
  exact h.symm

theorem traceRep [CharZero k] (R S : Z → Matrix I I k) (hr : semis R) (hs : semis S)
    (l : Module.Dual k (Matrix I I k)) :
    ∃ T ∈ hom S R, ∀ b ∈ hom R S, l b = Matrix.trace (T*b) := by
  let f : hom R S →ₗ[k] Module.Dual k (hom S R) :=
    { toFun := fun b =>
        { toFun := fun a => Matrix.trace (b.val * a.val)
          map_add' := by
            intro a c
            simp only [Submodule.coe_add, mul_add, Matrix.trace_add]
          map_smul' := by
            intro x a
            simp only [SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul,
              RingHom.id_apply] }
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro c
        change Matrix.trace ((a.val + b.val)*c.val) = _
        rw [add_mul,Matrix.trace_add]
        rfl
      map_smul' := by
        intro x a
        apply LinearMap.ext
        intro c
        change Matrix.trace ((x • a.val)*c.val) = _
        rw [Matrix.smul_mul,Matrix.trace_smul]
        rfl }
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro b hb
    have hz := LinearMap.mem_ker.mp hb
    change b = 0
    apply Subtype.ext
    exact sep R S hr hs b.val b.property (fun a ha => LinearMap.congr_fun hz ⟨a,ha⟩)
  obtain ⟨Q,hq⟩ := LinearMap.dualMap_surjective_of_injective hi
    (l.comp (hom R S).subtype)
  obtain ⟨T,rfl⟩ := (Module.evalEquiv k (hom S R)).surjective Q
  refine ⟨T.val,T.property,?_⟩
  intro b hb
  rw [Matrix.trace_mul_comm]
  exact (LinearMap.congr_fun hq ⟨b,hb⟩).symm

theorem factor {k Z I : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Z]
    [Fintype I] [DecidableEq I] (α : MulAut Z) (R : Z →* Matrix I I k)
    (hss : ∀ S : Submodule k (I → k), (∀ z v, v ∈ S → (R z).mulVec v ∈ S) →
      ∃ U : Submodule k (I → k), IsCompl S U ∧ ∀ z v, v ∈ U → (R z).mulVec v ∈ U)
    (l : Module.Dual k (Matrix I I k))
    (hl : ∀ U, (∀ z, U * R z = R z * U) → ∀ b, (∀ z, b * R (α z) = R z * b) →
      l (U*b) = l (b*U)) :
    ∃ Q : Module.Dual k (Z → k), ∀ b, (∀ z, b * R (α z) = R z * b) →
      l b = Q (fun z => Matrix.trace (R z * b)) := by
  classical
  let S := fun z => R (α z)
  have hs : semis S := by
    intro W hw
    obtain ⟨U,hc,hu⟩ := hss W (by
      intro z x hx
      obtain ⟨y,rfl⟩ := α.surjective z
      exact hw y x hx)
    exact ⟨U,hc,fun z => hu (α z)⟩
  obtain ⟨T,hT,he⟩ := traceRep R S hss hs l
  change ∀ z, T * R z = S z * T at hT
  have hc (U : Matrix I I k) (hu : ∀ z, U * R z = R z * U) : T*U = U*T := by
    have hv (z : Z) : U*S z = S z*U := hu (α z)
    apply sub_eq_zero.mp
    apply sep S R hs hss
    · apply (hom S R).sub_mem
      · intro z
        rw [mul_assoc,hu,← mul_assoc,hT,mul_assoc]
      · intro z
        rw [mul_assoc,hT,← mul_assoc,hv,mul_assoc]
    intro b hb
    change ∀ z, b * S z = R z * b at hb
    have h1 : U*b ∈ hom R S := by
      intro z
      rw [mul_assoc,hb,← mul_assoc,hu,mul_assoc]
    have h2 : b*U ∈ hom R S := by
      intro z
      rw [mul_assoc,hv,← mul_assoc,hb,mul_assoc]
    rw [sub_mul,Matrix.trace_sub, mul_assoc T U, mul_assoc U T, Matrix.trace_mul_comm U (T*b),
      mul_assoc T b, ← he (U*b) h1, ← he (b*U) h2, hl U hu b hb, sub_self]
  have hsp := density R hss T hc
  suffices h : ∃ Q : Module.Dual k (Z → k), ∀ b : Matrix I I k,
      Matrix.trace (T*b) = Q (fun z => Matrix.trace (R z*b)) by
    obtain ⟨Q,hq⟩ := h
    exact ⟨Q,fun b hb => (he b hb).trans (hq b)⟩
  clear he hc hT
  induction hsp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,rfl⟩ := hx
    exact ⟨LinearMap.proj z,fun _ => rfl⟩
  | zero =>
    exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    exact ⟨p+q,fun b => by rw [add_mul,Matrix.trace_add,hp,hq]; rfl⟩
  | smul c x _ hx =>
    obtain ⟨p,hp⟩ := hx
    exact ⟨c • p,fun b => by rw [Matrix.smul_mul, Matrix.trace_smul,hp]; rfl⟩

end CH
