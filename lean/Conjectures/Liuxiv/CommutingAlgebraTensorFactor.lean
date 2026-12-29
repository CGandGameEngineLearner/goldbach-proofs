import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Tensor factors for two commuting actions

The cyclic spaces attached to a vector in a simple bimodule give a tensor
factorization under a scalar compression hypothesis. Only the effect of the
compressing operator on the left cyclic space is prescribed.
-/

namespace Liuxiv.CommutingAlgebraTensorFactor

variable {k A C Q : Type*} [Field k] [Ring A] [Algebra k A] [Ring C] [Algebra k C]
  [AddCommGroup Q] [Module k Q]

/-- Cyclic space generated under the first action. -/
def localSpan
    (ρA : A →ₐ[k] Module.End k Q) (w : Q) : Submodule k Q :=
  LinearMap.range ((LinearMap.applyₗ (R := k) (M₂ := Q) w).comp ρA.toLinearMap)

/-- Cyclic space generated under the second action. -/
def otherSpan (ρC : C →ₐ[k] Module.End k Q) (w : Q) : Submodule k Q :=
  LinearMap.range ((LinearMap.applyₗ (R := k) (M₂ := Q) w).comp ρC.toLinearMap)

theorem mem_localSpan_iff
    (ρA : A →ₐ[k] Module.End k Q) (w q : Q) : q ∈ localSpan ρA w ↔ ∃ a : A, ρA a w = q := Iff.rfl

theorem mem_otherSpan_iff (ρC : C →ₐ[k] Module.End k Q) (w q : Q) : q ∈ otherSpan ρC w ↔ ∃ c : C, ρC c w = q := Iff.rfl

theorem localSpan_invariant
    (ρA : A →ₐ[k] Module.End k Q) (w : Q) (a : A) {x : Q} (hx : x ∈ localSpan ρA w) : ρA a x ∈ localSpan ρA w := by
  obtain ⟨b, rfl⟩ := (mem_localSpan_iff ρA w x).mp hx
  exact ⟨a * b, by change ρA (a * b) w = _; rw [map_mul, mul_apply_eq_comp]⟩

theorem otherSpan_invariant (ρC : C →ₐ[k] Module.End k Q) (w : Q) (c : C) {y : Q} (hy : y ∈ otherSpan ρC w) : ρC c y ∈ otherSpan ρC w := by
  obtain ⟨d, rfl⟩ := (mem_otherSpan_iff ρC w y).mp hy
  exact ⟨c * d, by change ρC (c * d) w = _; rw [map_mul, mul_apply_eq_comp]⟩

private theorem commute_apply {ρA : A →ₐ[k] Module.End k Q} {ρC : C →ₐ[k] Module.End k Q}
    (h : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a)
    (a : A) (c : C) (x : Q) : ρA a (ρC c x) = ρC c (ρA a x) :=
  LinearMap.congr_fun (h a c) x

/-- If the compression of a whole left orbit lands in a right invariant space,
either the vector is zero or the entire image of the compression lies there. -/
private theorem orbit_test
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a)
    (hsimple : ∀ W : Submodule k Q, (∀ a : A, ∀ x ∈ W, ρA a x ∈ W) →
      (∀ c : C, ∀ x ∈ W, ρC c x ∈ W) → W = ⊥ ∨ W = ⊤)
    (ep : A) (Y : Submodule k Q) (hY : ∀ c : C, ∀ y ∈ Y, ρC c y ∈ Y)
    {v : Q} (hv : v ≠ 0) (h : ∀ a : A, ρA ep (ρA a v) ∈ Y) :
    LinearMap.range (ρA ep) ≤ Y := by
  let W : Submodule k Q :=
    { carrier := {x | ∀ a : A, ρA ep (ρA a x) ∈ Y}
      zero_mem' := by intro a; simp
      add_mem' := by
        intro x y hx hy a
        rw [map_add, map_add]
        exact Y.add_mem (hx a) (hy a)
      smul_mem' := by
        intro b x hx a
        rw [map_smul, map_smul]
        exact Y.smul_mem b (hx a) }
  have left : ∀ a : A, ∀ x ∈ W, ρA a x ∈ W := by
    intro a x hx b
    simpa only [map_mul, mul_apply_eq_comp] using hx (b * a)
  have right : ∀ c : C, ∀ x ∈ W, ρC c x ∈ W := by
    intro c x hx a
    rw [commute_apply hcomm a c, commute_apply hcomm ep c]
    exact hY c _ (hx a)
  rcases hsimple W left right with hbot | htop
  · exact (hv ((Submodule.eq_bot_iff W).mp hbot v h)).elim
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ W := Submodule.eq_top_iff'.mp htop x
    simpa only [map_one, one_apply_eq_self] using hx 1

theorem proj_range_eq_otherSpan
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a) (w : Q) (hw : w ≠ 0)
    (hsimple : ∀ W : Submodule k Q, (∀ a : A, ∀ x ∈ W, ρA a x ∈ W) → (∀ c : C, ∀ x ∈ W, ρC c x ∈ W) → W = ⊥ ∨ W = ⊤)
    (ep : A) (hepw : ρA ep w = w)
    (hprojL : ∀ a : A, ∃ lam : k, ρA ep (ρA a w) = lam • w) : LinearMap.range (ρA ep) = otherSpan ρC w := by
  apply le_antisymm
  · apply orbit_test ρA ρC hcomm hsimple ep _ (fun c _ h => otherSpan_invariant ρC w c h) hw
    intro a
    obtain ⟨r, hr⟩ := hprojL a
    rw [hr]
    exact (otherSpan ρC w).smul_mem r ((mem_otherSpan_iff _ _ _).mpr
      ⟨1, by rw [map_one, one_apply_eq_self]⟩)
  · intro y hy
    obtain ⟨c, rfl⟩ := (mem_otherSpan_iff _ _ _).mp hy
    exact ⟨ρC c w, by rw [commute_apply hcomm ep c, hepw]⟩

theorem localSpan_simple
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a) (w : Q) (hw : w ≠ 0)
    (hsimple : ∀ W : Submodule k Q, (∀ a : A, ∀ x ∈ W, ρA a x ∈ W) → (∀ c : C, ∀ x ∈ W, ρC c x ∈ W) → W = ⊥ ∨ W = ⊤)
    (ep : A) (hepw : ρA ep w = w)
    (hprojL : ∀ a : A, ∃ lam : k, ρA ep (ρA a w) = lam • w) :
    ∀ L' : Submodule k Q, L' ≤ localSpan ρA w → (∀ a : A, ∀ x ∈ L', ρA a x ∈ L') → L' = ⊥ ∨ L' = localSpan ρA w := by
  intro L hL hstable
  by_cases h : L = ⊥
  · exact Or.inl h
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff L).mp h
  have hn : ∃ a : A, ρA ep (ρA a x) ≠ 0 := by
    by_contra! hz
    have hle := orbit_test ρA ρC hcomm hsimple ep ⊥
      (by
        intro c y hy
        have hy0 : y = 0 := by simpa using hy
        simp [hy0])
      hx0 (fun a => by simp [hz a])
    exact hw (by simpa using hle (show w ∈ LinearMap.range (ρA ep) from ⟨w, hepw⟩))
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := (mem_localSpan_iff _ _ _).mp (hL (hstable a x hx))
  obtain ⟨r, hr⟩ := hprojL b
  rw [hb] at hr
  have hr0 : r ≠ 0 := fun he => ha (hr.trans (by rw [he, zero_smul]))
  have hm := hstable ep _ (hstable a x hx)
  rw [hr] at hm
  have hwL : w ∈ L := by simpa only [inv_smul_smul₀ hr0] using L.smul_mem r⁻¹ hm
  refine Or.inr (le_antisymm hL ?_)
  intro y hy
  obtain ⟨d, rfl⟩ := (mem_localSpan_iff _ _ _).mp hy
  exact hstable d w hwL

theorem local_proj_detects
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a) (w : Q) (hw : w ≠ 0)
    (hsimple : ∀ W : Submodule k Q, (∀ a : A, ∀ x ∈ W, ρA a x ∈ W) → (∀ c : C, ∀ x ∈ W, ρC c x ∈ W) → W = ⊥ ∨ W = ⊤)
    (ep : A) (hepw : ρA ep w = w)
    (hprojL : ∀ a : A, ∃ lam : k, ρA ep (ρA a w) = lam • w) {l : Q} (hl : l ∈ localSpan ρA w)
    (hzero : ∀ a : A, ρA ep (ρA a l) = 0) : l = 0 := by
  have hle : localSpan ρA l ≤ localSpan ρA w := by
    intro x hx
    obtain ⟨a, rfl⟩ := (mem_localSpan_iff _ _ _).mp hx
    exact localSpan_invariant ρA w a hl
  rcases localSpan_simple ρA ρC hcomm w hw hsimple ep hepw hprojL _ hle
    (fun a _ hx => localSpan_invariant ρA l a hx) with hbot | heq
  · exact (Submodule.eq_bot_iff _).mp hbot l
      ((mem_localSpan_iff _ _ _).mpr ⟨1, by rw [map_one, one_apply_eq_self]⟩)
  · have h : w ∈ localSpan ρA l := by
      rw [heq]
      exact (mem_localSpan_iff _ _ _).mpr ⟨1, by rw [map_one, one_apply_eq_self]⟩
    obtain ⟨a, ha⟩ := (mem_localSpan_iff _ _ _).mp h
    have hz := hzero a
    rw [ha, hepw] at hz
    exact (hw hz).elim

private noncomputable def pairAt
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (w : Q) (l : localSpan ρA w) : otherSpan ρC w →ₗ[k] Q :=
  (ρA (Classical.choose ((mem_localSpan_iff _ _ _).mp l.2))).domRestrict (otherSpan ρC w)

/-- For any right representative, evaluation only uses the left vector itself. -/
private theorem pairAt_eq
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a)
    (w : Q) (l : localSpan ρA w) (y : otherSpan ρC w) {c : C} (hc : ρC c w = y.1) :
    pairAt ρA ρC w l y = ρC c l.1 := by
  have h := (mem_localSpan_iff _ _ _).mp l.2
  change ρA (Classical.choose h) y.1 = _
  rw [← hc, commute_apply hcomm, Classical.choose_spec h]

/-- Multiplication on the cyclic spaces descends to a bilinear map. -/
noncomputable def tensorMulMap
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a) (w : Q) :
    TensorProduct k (localSpan ρA w) (otherSpan ρC w) →ₗ[k] Q :=
  TensorProduct.lift
    { toFun := pairAt ρA ρC w
      map_add' := by
        intro l m
        apply LinearMap.ext
        intro y
        obtain ⟨c, hc⟩ := (mem_otherSpan_iff _ _ _).mp y.2
        simp only [LinearMap.add_apply, pairAt_eq ρA ρC hcomm w _ y hc,
          Submodule.coe_add, map_add]
      map_smul' := by
        intro r l
        apply LinearMap.ext
        intro y
        obtain ⟨c, hc⟩ := (mem_otherSpan_iff _ _ _).mp y.2
        simp only [RingHom.id_apply, LinearMap.smul_apply, pairAt_eq ρA ρC hcomm w _ y hc,
          Submodule.coe_smul_of_tower, map_smul] }

private theorem mul_right_rep
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a)
    (w : Q) (l : localSpan ρA w) (y : otherSpan ρC w) {c : C} (hc : ρC c w = y.1) :
    tensorMulMap ρA ρC hcomm w (TensorProduct.tmul k l y) = ρC c l.1 :=
  pairAt_eq ρA ρC hcomm w l y hc

private theorem mul_left_rep
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a)
    (w : Q) (l : localSpan ρA w) (y : otherSpan ρC w) {a : A} (ha : ρA a w = l.1) :
    tensorMulMap ρA ρC hcomm w (TensorProduct.tmul k l y) = ρA a y.1 := by
  obtain ⟨c, hc⟩ := (mem_otherSpan_iff _ _ _).mp y.2
  rw [mul_right_rep ρA ρC hcomm w l y hc, ← ha, ← hc, commute_apply hcomm]

theorem tensorMulMap_tmul
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a) (w : Q) (a : A) (c : C) :
    tensorMulMap ρA ρC hcomm w
      (TensorProduct.tmul k (⟨ρA a w, ⟨a, rfl⟩⟩ : localSpan ρA w) (⟨ρC c w, ⟨c, rfl⟩⟩ : otherSpan ρC w)) = ρA a (ρC c w) :=
  mul_left_rep ρA ρC hcomm w _ _ (a := a) rfl

theorem tensorMulMap_equivariant_left
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a) (w : Q) (a : A) (l : localSpan ρA w) (y : otherSpan ρC w) :
    tensorMulMap ρA ρC hcomm w
      (TensorProduct.tmul k (⟨ρA a l.1, localSpan_invariant ρA w a l.2⟩ : localSpan ρA w) y) =
    ρA a (tensorMulMap ρA ρC hcomm w
      (TensorProduct.tmul k l y)) := by
  obtain ⟨c, hc⟩ := (mem_otherSpan_iff _ _ _).mp y.2
  rw [mul_right_rep ρA ρC hcomm w _ y hc, mul_right_rep ρA ρC hcomm w l y hc,
    commute_apply hcomm]

theorem tensorMulMap_equivariant_right
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a) (w : Q) (c : C) (l : localSpan ρA w) (y : otherSpan ρC w) :
    tensorMulMap ρA ρC hcomm w
      (TensorProduct.tmul k l (⟨ρC c y.1, otherSpan_invariant ρC w c y.2⟩ : otherSpan ρC w)) =
    ρC c (tensorMulMap ρA ρC hcomm w
      (TensorProduct.tmul k l y)) := by
  obtain ⟨a, ha⟩ := (mem_localSpan_iff _ _ _).mp l.2
  rw [mul_left_rep ρA ρC hcomm w l _ ha, mul_left_rep ρA ρC hcomm w l y ha]
  exact commute_apply hcomm a c y.1

theorem tensorMulMap_surjective
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a) (w : Q) (hw : w ≠ 0)
    (hsimple : ∀ W : Submodule k Q, (∀ a : A, ∀ x ∈ W, ρA a x ∈ W) → (∀ c : C, ∀ x ∈ W, ρC c x ∈ W) → W = ⊥ ∨ W = ⊤) :
    Function.Surjective (tensorMulMap ρA ρC hcomm w) := by
  let f := tensorMulMap ρA ρC hcomm w
  have left : ∀ a : A, ∀ x ∈ LinearMap.range f, ρA a x ∈ LinearMap.range f := by
    rintro a _ ⟨t, rfl⟩
    induction t with
    | tmul l y => exact ⟨_, tensorMulMap_equivariant_left ρA ρC hcomm w a l y⟩
    | add s t hs ht =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hs ht
  have right : ∀ c : C, ∀ x ∈ LinearMap.range f, ρC c x ∈ LinearMap.range f := by
    rintro c _ ⟨t, rfl⟩
    induction t with
    | tmul l y => exact ⟨_, tensorMulMap_equivariant_right ρA ρC hcomm w c l y⟩
    | add s t hs ht =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hs ht
  have hm : w ∈ LinearMap.range f := by
    have h := tensorMulMap_tmul ρA ρC hcomm w 1 1
    exact ⟨_, h.trans (by rw [map_one, map_one, one_apply_eq_self, one_apply_eq_self])⟩
  rcases hsimple _ left right with hbot | htop
  · exact (hw ((Submodule.eq_bot_iff _).mp hbot w hm)).elim
  · exact LinearMap.range_eq_top.mp htop

/-- Expand only in a basis of the right factor. For each left test operator
the compression gives a scalar relation among those basis vectors. -/
theorem tensorMulMap_injective
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a) (w : Q) (hw : w ≠ 0)
    (hsimple : ∀ W : Submodule k Q, (∀ a : A, ∀ x ∈ W, ρA a x ∈ W) → (∀ c : C, ∀ x ∈ W, ρC c x ∈ W) → W = ⊥ ∨ W = ⊤)
    (ep : A) (hepw : ρA ep w = w)
    (hprojL : ∀ a : A, ∃ lam : k, ρA ep (ρA a w) = lam • w) :
    Function.Injective (tensorMulMap ρA ρC hcomm w) := by
  classical
  let B := Module.Free.chooseBasis k (otherSpan ρC w)
  let E := TensorProduct.equivFinsuppOfBasisRight (M := localSpan ρA w) B
  have hB := B.linearIndependent.map' (otherSpan ρC w).subtype (Submodule.ker_subtype _)
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨v, rfl⟩ := E.symm.surjective t
  rw [show E = TensorProduct.equivFinsuppOfBasisRight B from rfl,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum] at ht ⊢
  rw [map_sum] at ht
  apply Finset.sum_eq_zero
  intro i hi
  suffices hvi : v i = 0 by rw [hvi, TensorProduct.zero_tmul]
  apply Subtype.ext
  apply local_proj_detects ρA ρC hcomm w hw hsimple ep hepw hprojL (v i).2
  intro a
  have compressed (j : Module.Free.ChooseBasisIndex k (otherSpan ρC w)) :
      ∃ r : k, ρA ep (ρA a (v j).1) = r • w := by
    obtain ⟨b, hb⟩ := (mem_localSpan_iff _ _ _).mp
      (localSpan_invariant ρA w a (v j).2)
    rw [← hb]
    exact hprojL b
  choose r hr using compressed
  have hsum : ∑ j ∈ v.support, r j • (B j).1 = 0 := by
    have h := congrArg (fun z => ρA ep (ρA a z)) ht
    simp only [map_sum, map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro j _
    obtain ⟨c, hc⟩ := (mem_otherSpan_iff _ _ _).mp (B j).2
    rw [mul_right_rep ρA ρC hcomm w _ _ hc, commute_apply hcomm a c,
      commute_apply hcomm ep c, hr, map_smul, hc]
  have hz : r i = 0 := linearIndependent_iff'.mp hB v.support r hsum i hi
  rw [hr, hz, zero_smul]

/-- The multiplication map identifies the tensor product with the ambient space. -/
noncomputable def tensorFactorEquiv
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a) (w : Q) (hw : w ≠ 0)
    (hsimple : ∀ W : Submodule k Q, (∀ a : A, ∀ x ∈ W, ρA a x ∈ W) → (∀ c : C, ∀ x ∈ W, ρC c x ∈ W) → W = ⊥ ∨ W = ⊤)
    (ep : A) (hepw : ρA ep w = w)
    (hprojL : ∀ a : A, ∃ lam : k, ρA ep (ρA a w) = lam • w) :
    TensorProduct k (localSpan ρA w) (otherSpan ρC w) ≃ₗ[k] Q :=
  LinearEquiv.ofBijective (tensorMulMap ρA ρC hcomm w)
    ⟨tensorMulMap_injective ρA ρC hcomm w hw hsimple ep hepw hprojL,
      tensorMulMap_surjective ρA ρC hcomm w hw hsimple⟩

theorem otherSpan_simple
    (ρA : A →ₐ[k] Module.End k Q) (ρC : C →ₐ[k] Module.End k Q)
    (hcomm : ∀ (a : A) (c : C), ρA a * ρC c = ρC c * ρA a) (w : Q)
    (hsimple : ∀ W : Submodule k Q, (∀ a : A, ∀ x ∈ W, ρA a x ∈ W) → (∀ c : C, ∀ x ∈ W, ρC c x ∈ W) → W = ⊥ ∨ W = ⊤)
    (ep : A) (hepw : ρA ep w = w)
    (hprojL : ∀ a : A, ∃ lam : k, ρA ep (ρA a w) = lam • w) :
    ∀ Y' : Submodule k Q, Y' ≤ otherSpan ρC w → (∀ c : C, ∀ y ∈ Y', ρC c y ∈ Y') → Y' = ⊥ ∨ Y' = otherSpan ρC w := by
  intro Y hY hstable
  by_cases h : Y = ⊥
  · exact Or.inl h
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff Y).mp h
  have horbit : ∀ a : A, ρA ep (ρA a y) ∈ Y := by
    intro a
    obtain ⟨c, hc⟩ := (mem_otherSpan_iff _ _ _).mp (hY hy)
    obtain ⟨r, hr⟩ := hprojL a
    rw [← hc, commute_apply hcomm a c, commute_apply hcomm ep c, hr, map_smul, hc]
    exact Y.smul_mem r hy
  have hle := orbit_test ρA ρC hcomm hsimple ep Y hstable hy0 horbit
  refine Or.inr (le_antisymm hY ?_)
  intro z hz
  obtain ⟨c, rfl⟩ := (mem_otherSpan_iff _ _ _).mp hz
  exact hle ⟨ρC c w, by rw [commute_apply hcomm ep c, hepw]⟩

end Liuxiv.CommutingAlgebraTensorFactor
