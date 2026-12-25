import Mathlib
import Conjectures.CenterManuscripts.ModelUnmarkedFamily.Secants
import Conjectures.CenterManuscripts.ModelProjectionEquation

/- SPDX-License-Identifier: Apache-2.0
   The incidence chart and its injectivity are from ModelOrderedPairOrbit
   by zhengzangw at goldbach-proofs 9e6f18395a.
   Evaluate both factors of the tensor product at a colliding pair.
   This preserves independence of the products with one factor on each branch. -/

noncomputable section
namespace Unmarked
open MvPolynomial CM013 TensorProduct
open Conjectures.CenterManuscripts.ModelProjectionEquation

variable {K L A : Type} [Field K] [Field L] [Algebra K L]
  [CommRing A] [Algebra K A] {n : ℕ}

lemma independentProducts (p q : A →ₐ[K] L) (inj : Function.Injective (ev p q))
    (r : Fin n → A) (hr : LinearIndependent K r) :
    LinearIndependent K (fun ij : Fin n × Fin n => p (r ij.1) * q (r ij.2)) := by
  classical
  have li : LinearIndependent K (fun ij : Fin n × Fin n => r ij.1 ⊗ₜ[K] r ij.2) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha ij
    obtain ⟨u,hu⟩ := interpolate hr (fun i => if i = ij.1 then 1 else 0)
    obtain ⟨v,hv⟩ := interpolate hr (fun j => if j = ij.2 then 1 else 0)
    let f := (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map u v)
    have h := congrArg f ha
    have e (z : Fin n × Fin n) : f (r z.1 ⊗ₜ[K] r z.2) = if z = ij then 1 else 0 := by
      simp [f,hu,hv,Prod.ext_iff,ite_and]
      split_ifs <;> rfl
    simpa only [map_sum,map_smul,e,map_zero,smul_eq_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true,mul_one,mul_ite,mul_zero] using h
  simpa [Function.comp_def,ev] using li.map' (ev p q).toLinearMap
    (LinearMap.ker_eq_bot.mpr inj)

lemma pairInj [IsDomain (A ⊗[K] A)] (ht : Algebra.trdeg K (A ⊗[K] A) ≤ 2)
    (p q : A →ₐ[K] L) (D : A) (r : Fin n → A) (c : Fin (n+n) → L)
    (hi : AlgebraicIndependent K c) (hp : Conditions p q D r c) :
    Function.Injective (ev p q) := by
  let d : Fin n → A ⊗[K] A := fun i => r i ⊗ₜ[K] D - D ⊗ₜ[K] r i
  have e (i) : ev p q (d i) = Cross p q D r i := by simp [d,ev,Cross]
  obtain ⟨j,hj⟩ := hp.1
  have inj := (chartInj (ev p q) c d j (by rwa [e]) (by simp only [e]; exact hp.2) ht hi).1
  intro x y h
  exact C_injective (R := A ⊗[K] A) (σ := Ix j) (inj (by simp [chart,h]))

lemma liftPair [IsDomain A] [IsDomain (A ⊗[K] A)]
    {M : Type} [Field M] [Algebra K M] [Algebra A M] [IsScalarTower K A M]
    [IsFractionRing A M] (ht : Algebra.trdeg K (A ⊗[K] A) ≤ 2)
    (p q : A →ₐ[K] L) (d : A) (r : Fin n → A) (c : Fin (n+n) → L)
    (hi : AlgebraicIndependent K c) (hp : Conditions p q d r c)
    (hd : p d ≠ 0) (he : q d ≠ 0)
    (s : Fin n → M) (hs : ∀ i, s i = algebraMap A M (r i) / algebraMap A M d)
    (hli : LinearIndependent K s) :
    ∃ a b : M →ₐ[K] L, (∀ i, a (s i) = p (r i) / p d) ∧
      (∀ i, b (s i) = q (r i) / q d) ∧
      LinearIndependent K (fun ij : Fin n × Fin n => a (s ij.1) * b (s ij.2)) := by
  have inj := pairInj ht p q d r c hi hp
  have ip : Function.Injective p := by
    intro x y e
    apply Algebra.TensorProduct.includeLeft_injective (S := A) (algebraMap K A).injective
    apply inj
    change ev p q (x ⊗ₜ[K] 1) = ev p q (y ⊗ₜ[K] 1)
    simp [ev,e]
  have iq : Function.Injective q := by
    intro x y e
    apply Algebra.TensorProduct.includeRight_injective (algebraMap K A).injective
    apply inj
    change ev p q (1 ⊗ₜ[K] x) = ev p q (1 ⊗ₜ[K] y)
    simp [ev,e]
  let a : M →ₐ[K] L := IsFractionRing.liftAlgHom ip
  let b : M →ₐ[K] L := IsFractionRing.liftAlgHom iq
  have ap (x) : a (algebraMap A M x) = p x :=
    IsFractionRing.lift_algebraMap (g := p.toRingHom) ip x
  have bq (x) : b (algebraMap A M x) = q x :=
    IsFractionRing.lift_algebraMap (g := q.toRingHom) iq x
  have ha (i) : a (s i) = p (r i) / p d := by rw [hs,map_div₀,ap,ap]
  have hb (i) : b (s i) = q (r i) / q d := by rw [hs,map_div₀,bq,bq]
  refine ⟨a,b,ha,hb,?_⟩
  have hr : LinearIndependent K r := by
    let g := (LinearMap.mulLeft K (algebraMap A M d)⁻¹).comp
      (IsScalarTower.toAlgHom K A M).toLinearMap
    have eq : g ∘ r = s := by
      funext i
      change (algebraMap A M d)⁻¹ * algebraMap A M (r i) = _
      rw [hs, inv_mul_eq_div]
    exact LinearIndependent.of_comp g (eq.symm ▸ hli)
  apply LinearIndependent.of_comp (LinearMap.mulLeft K (p d * q d))
  have eq (i j) : (p d * q d) * (a (s i) * b (s j)) = p (r i) * q (r j) := by
    rw [ha,hb]
    field_simp
  simp only [Function.comp_def,LinearMap.mulLeft_apply,eq]
  exact independentProducts p q inj r hr

abbrev Base (d : CurveData) := PlaneCoord KQ (fE KQ d.l)
abbrev Fn (d : CurveData) := PlaneFunc KQ (fE KQ d.l)
abbrev sections (d : CurveData) := d.sig KQ d.hl_absq

lemma sectionsLI (d : CurveData) :
    letI := planeCoord_isPrime d.hl_absq
    LinearIndependent KQ (sections d) := by
  have := planeCoord_isPrime d.hl_absq
  have li : LinearIndependent KQ (fun j : Fin 1 → Fin d.n =>
      ∏ i : Fin 1, sections d (j i)) := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank]
    change _ = Module.finrank KQ (d.W KQ d.hl_absq 1)
    rw [d.finrank_W_K 1 le_rfl]
    simp
  have e := li.comp (fun i (_ : Fin 1) => i) (by
    intro i j h
    exact congrFun h 0)
  simpa [Function.comp_def] using e

lemma secGen (d : CurveData) :
    letI := planeCoord_isPrime d.hl_absq
    IntermediateField.adjoin KQ (Set.range (sections d)) = ⊤ := by
  have := planeCoord_isPrime d.hl_absq
  let T := IntermediateField.adjoin KQ (Set.range (sections d))
  have hm (i) : sections d i ∈ T := IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
  have hx : d.coordX KQ d.hl_absq ∈ T := d.sig_ix_K ▸ hm d.ix
  have hy : d.coordY KQ d.hl_absq ∈ T := d.sig_iy_K ▸ hm d.iy
  have mem (a : Base d) : algebraMap (Base d) (Fn d) a ∈ T := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← d.evalPoly_eq_mk KQ d.hl_absq]
    unfold CurveData.evalPoly
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact T.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul,aeval_X]
      apply T.mul_mem hp
      fin_cases i
      · exact hx
      · exact hy
  apply top_unique
  intro z _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (Base d) z
  exact T.div_mem (mem a) (mem b)

variable (d : CurveData) [Algebra KQ L]

def good (a : L × L) : Prop := atPoint (mpoly d.l) a = 0 ∧ atPoint (mpoly d.D) a ≠ 0

def val (a : L × L) (i : Fin d.n) := atPoint (mpoly (d.r i)) a / atPoint (mpoly d.D) a

def image (c : Fin d.m → L) (a : L × L) (b : Bool) := ∑ i, c (row b i) * val d a i

lemma identify (a b : L × L) (ha : good d a) (hb : good d b) (ne : a ≠ b)
    (c : Fin d.m → L) (hi : AlgebraicIndependent KQ c)
    (he : image d c a = image d c b) :
    letI := planeCoord_isPrime d.hl_absq
    ∃ p q : Fn d →ₐ[KQ] L, q ≠ p ∧ (∀ i, p (sections d i) = val d a i) ∧
      (∀ i, q (sections d i) = val d b i) ∧
      LinearIndependent KQ (fun ij : Fin d.n × Fin d.n =>
        p (sections d ij.1) * q (sections d ij.2)) := by
  have := planeCoord_isPrime d.hl_absq
  let P := mpoly d.l
  let B := mpoly d.D
  let rr : Fin d.n → ZP := mpoly ∘ d.r
  have sep : ∀ k : Fin 2, ∃ i, ∀ x : L × L, atPoint P x = 0 → atPoint B x ≠ 0 →
      atPoint (rr i) x / atPoint B x = ![x.1,x.2] k := by
    intro k
    have h : ∃ i, ∀ u : d.V, d.sec i u = ![u.val.1,u.val.2] k := by
      fin_cases k
      · exact d.hx
      · exact d.hy
    obtain ⟨i,hi⟩ := h
    exact ⟨i,transfer (K := KQ) P B (rr i) k (fun x hx hd => hi ⟨x,hx,hd⟩)⟩
  have cond := conditions (K := KQ) P B rr c sep a b ha.1 ha.2 hb.1 hb.2 ne (congrFun he)
  let I := Ideal.span ({fE KQ d.l} : Set (Plane KQ))
  let π := Ideal.Quotient.mkₐ KQ I
  have : IsDomain (Base d ⊗[KQ] Base d) := product (dense I)
  have ht := dimension π (Ideal.Quotient.mk_surjective (I := I)) (by
    intro hin
    apply d.hl_absq.ne_zero
    apply hin
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  let lift (u : L × L) (hu : good d u) : Base d →ₐ[KQ] L :=
    Ideal.Quotient.liftₐ I (pt KQ u) (by
      intro z hz
      obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hz
      have hu' : pt KQ u (fE KQ d.l) = 0 := (evaluate (K := KQ) u P).trans hu.1
      rw [map_mul,hu',zero_mul])
  have ed (u : L × L) (h : good d u) (s : AList) :
      lift u h (π (fE KQ s)) = atPoint (mpoly s) u := evaluate (K := KQ) u (mpoly s)
  let D := π (fE KQ d.D)
  let R := fun i => π (fE KQ (d.r i))
  have hd : lift a ha D ≠ 0 := (ed a ha d.D).symm ▸ ha.2
  have hd' : lift b hb D ≠ 0 := (ed b hb d.D).symm ▸ hb.2
  have hs (i) : sections d i = algebraMap (Base d) (Fn d) (R i) /
      algebraMap (Base d) (Fn d) D := by
    unfold sections CurveData.sig CurveData.evalC
    rw [d.evalPoly_eq_mk,d.evalPoly_eq_mk]
    rfl
  obtain ⟨p,q,ep,eq,li⟩ := liftPair ht (lift a ha) (lift b hb) D R c hi cond hd hd'
    (sections d) hs (sectionsLI d)
  refine ⟨p,q,?_,?_,?_,li⟩
  · intro e
    apply ne
    have same (k : Fin 2) : ![a.1,a.2] k = ![b.1,b.2] k := by
      obtain ⟨i,h⟩ := sep k
      rw [← h a ha.1 ha.2,← h b hb.1 hb.2]
      have h' := (ep i).symm.trans ((congrArg (fun f : Fn d →ₐ[KQ] L => f (sections d i))
        e.symm).trans (eq i))
      simpa only [R,D,ed a ha,ed b hb,rr,B,Function.comp_apply] using h'
    exact Prod.ext (same 0) (same 1)
  · intro i
    rw [ep]
    unfold R D val
    rw [ed a ha,ed a ha]
  · intro i
    rw [eq]
    unfold R D val
    rw [ed b hb,ed b hb]

end Unmarked

