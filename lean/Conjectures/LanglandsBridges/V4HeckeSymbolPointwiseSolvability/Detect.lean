import Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability.Basic
namespace HSS

variable {A : Type} [Group A] 
def op (a : A) : (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun := T a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rt (f : A → ℂ) (a : A) (h : Z f) : Z f := ⟨T a h.val, stable f _ h.property a⟩

set_option maxHeartbeats 400000 in
theorem detect [TopologicalSpace A] [IsTopologicalGroup A] (D : Subgroup A)
    (ho : IsOpen (D : Set A)) (hc : IsCompact (D : Set A))
    (f : A → ℂ) (hf : f ≠ 0) (hD : ∀ a∈D, T a f = f)
    (P : Z f →ₛₗ[starRingEnd ℂ] Module.Dual ℂ (Z f))
    (hp : ∀ x : Z f, x ≠ 0 → 0 < (P x x).re)
    (hP : ∀ g : A, ∃ c : ℂ, c ≠ 0 ∧ ∀ x y u v : Z f,
      u.val = T g x.val → v.val = T g y.val → P u v = c * P x y)
    (h : A → ℂ) (hh : h ∈ Z f) (hn : h ≠ 0) :
    ∃ y : A → ℂ, y ∈ fixed D h ∧ y ≠ 0 := by
  classical
  let u : Z f := ⟨f,memZ f⟩
  let v : Z f := ⟨h,hh⟩
  have nn (z : Z f) (hz : z.val ≠ 0) : P z z ≠ 0 := by
    have h0 := hp z (fun e => hz (congrArg Subtype.val e))
    intro e
    rw [e,Complex.zero_re] at h0
    exact lt_irrefl _ h0
  have ex : ∃ g : A, P (rt f g v) u ≠ 0 := by
    by_contra! hz
    have hv : ∀ x : A → ℂ, ∀ hx : x ∈ Z f, P v ⟨x,hx⟩ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a,rfl⟩ := hx
        obtain ⟨c,_,hs⟩ := hP a
        have h1 := hs (rt f a⁻¹ v) u v (rt f a u) (by
          change h = T a (T a⁻¹ h)
          rw [← Tmul,mul_inv_cancel,Tone]) rfl
        rw [hz,mul_zero] at h1
        exact h1
      | zero => exact map_zero (P v)
      | add a b ha hb ia ib => exact (map_add (P v) ⟨a,ha⟩ ⟨b,hb⟩).trans (by rw [ia,ib,add_zero])
      | smul a b hb ib => exact (map_smul (P v) a ⟨b,hb⟩).trans (by rw [ib,smul_zero])
    exact nn v hn (hv _ hh)
  obtain ⟨g,hg⟩ := ex
  let w := rt f g v
  have hw : w.val ∈ Z h := Submodule.subset_span ⟨g,rfl⟩
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp hc
  have hs : IsLocallyConstant (fun a : D => rt f a.val w) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    have hl := (smooth D ho f hD w.val w.property).comp_continuous (f := (Subtype.val : D → A)) continuous_subtype_val
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hl a] with b hb
    exact Subtype.ext hb
  let O := hs.range_finite.toFinset
  have mem (b : Z f) : b ∈ O ↔ ∃ a : D, rt f a.val w = b := Set.Finite.mem_toFinset _
  have perm (a : A) (ha : a ∈ D) (b : Z f) (hb : b ∈ O) : rt f a b ∈ O := by
    obtain ⟨k,rfl⟩ := (mem b).mp hb
    exact (mem _).mpr ⟨⟨a*k.val,D.mul_mem ha k.property⟩,Subtype.ext (Tmul a k.val w.val)⟩
  let y : Z f := ∑ b ∈ O, b
  refine ⟨y.val,⟨?_,?_⟩,?_⟩
  · simp only [y,Submodule.coe_sum]
    apply Submodule.sum_mem
    intro b hb
    obtain ⟨a,rfl⟩ := (mem b).mp hb
    exact stable h _ hw _
  · intro a ha
    change op a (∑ b ∈ O, b : Z f).val = _
    rw [Submodule.coe_sum,map_sum]
    refine Finset.sum_nbij' (rt f a) (rt f a⁻¹) (perm a ha) (perm _ (D.inv_mem ha)) ?_ ?_ ?_
    · intro b _
      exact Subtype.ext (show T a⁻¹ (T a b.val) = b.val by rw [← Tmul,inv_mul_cancel,Tone])
    · intro b _
      exact Subtype.ext (show T a (T a⁻¹ b.val) = b.val by rw [← Tmul,mul_inv_cancel,Tone])
    · intro b _
      rfl
  · intro hy
    have he (b : Z f) (hb : b ∈ O) : P b u = P w u := by
      obtain ⟨a,rfl⟩ := (mem b).mp hb
      obtain ⟨c,_,h1⟩ := hP a.val
      have e := h1 u u u u (hD _ a.property).symm (hD _ a.property).symm
      have ec : c = 1 := mul_right_cancel₀ (nn u hf) (e.symm.trans (one_mul _).symm)
      rw [h1 w u _ _ rfl (hD _ a.property).symm,ec,one_mul]
    have hz : P y u = 0 := by rw [show y = 0 from Subtype.ext hy,map_zero]; rfl
    unfold y at hz
    rw [map_sum,LinearMap.sum_apply,Finset.sum_congr rfl he,
      Finset.sum_const,nsmul_eq_mul] at hz
    have hnO : O.Nonempty := ⟨_,(mem _).mpr ⟨1,rfl⟩⟩
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hnO.card_pos.ne') hg hz

end HSS