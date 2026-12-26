import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAmplitude
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisSquare
import Mathlib.Algebra.MvPolynomial.Funext

private noncomputable abbrev gouGuard_AstraFiberOpen_map_eq_zero := @map_eq_zero
private noncomputable abbrev gouGuard_AstraFiberOpen_map_ne_zero := @map_ne_zero

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSqCRT
section
section
open Polynomial
namespace AstraSquare
noncomputable section

variable {k : Type} [Field k]
set_option maxHeartbeats 1100000 in
theorem recover (P a b w u v : k[X]) (z : k) (hm : P.Monic)
    (eq : P*u + a*v = C z) (hn : z ≠ 0) (h : P ∣ a*w+b) :
    (C (-z⁻¹)*v*b) %ₘ P + P*(w /ₘ P) = w := by
  have e : C z⁻¹ * C z = (1:k[X]) := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  obtain ⟨c,hc⟩ := h
  have hd : P ∣ C (-z⁻¹)*v*b - w := by
    refine ⟨C z⁻¹ * (-u*w-v*c),?_⟩
    rw [map_neg]
    calc
      _ = -C z⁻¹ * v * b - C z⁻¹ * C z * w := by rw [e,one_mul]
      _ = _ := by rw [← eq]; linear_combination -C z⁻¹ * v * hc
  rw [modByMonic_eq_of_dvd_sub hm hd,modByMonic_add_div]
variable {T : Type} [CommRing T] (P a : T[X])
set_option maxHeartbeats 1100000 in
theorem bez (h : P.natDegree ≠ 0) : ∃ p q, p.degree < ↑a.natDegree ∧ q.degree < ↑P.natDegree ∧ P*p + a*q = C (resultant P a P.natDegree a.natDegree) :=
  Polynomial.exists_mul_add_mul_eq_C_resultant P a le_rfl le_rfl (Or.inl h)
set_option maxHeartbeats 1100000 in
def first (h : P.natDegree ≠ 0) : T[X] := Classical.choose (bez P a h)
set_option maxHeartbeats 1100000 in
def second (h : P.natDegree ≠ 0) : T[X] := Classical.choose (Classical.choose_spec (bez P a h))
set_option maxHeartbeats 1100000 in
lemma identity (h : P.natDegree ≠ 0) : P * first P a h + a * second P a h =
    C (resultant P a P.natDegree a.natDegree) :=
  (Classical.choose_spec (Classical.choose_spec (bez P a h))).2.2


end
end AstraSquare

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSqParam
section
section
open Polynomial
namespace AstraSquare
noncomputable section

variable (k : Type) [Field k] (j l : ℕ)
set_option maxHeartbeats 1500000 in
abbrev Idx := Fin j ⊕ Fin l ⊕ Unit
set_option maxHeartbeats 1500000 in
abbrev T := MvPolynomial (Idx j l) k
set_option maxHeartbeats 1500000 in
def B : (T k j l)[X] := X^j + ∑ i : Fin j, C (MvPolynomial.X (Sum.inl i)) * X^i.val
set_option maxHeartbeats 1500000 in
def Q : (T k j l)[X] := ∑ i : Fin l, C (MvPolynomial.X (Sum.inr (Sum.inl i))) * X^i.val
set_option maxHeartbeats 1500000 in
abbrev Z : T k j l := MvPolynomial.X (Sum.inr (Sum.inr ()))
set_option maxHeartbeats 1500000 in
abbrev P := B k j l ^ 2
set_option maxHeartbeats 1500000 in
lemma monB : (B k j l).Monic := monic_X_pow_add (degree_sum_fin_lt _)
set_option maxHeartbeats 1500000 in
lemma degB : (B k j l).natDegree = j := by
  unfold B
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow];exact degree_sum_fin_lt _),natDegree_X_pow]
set_option maxHeartbeats 1500000 in
lemma degP : (P k j l).natDegree = 2*j := by rw [P,natDegree_pow,degB]
set_option maxHeartbeats 1500000 in
lemma monP : (P k j l).Monic := (monB k j l).pow _
set_option maxHeartbeats 1500000 in
lemma posP (h : 0 < j) : (P k j l).natDegree ≠ 0 := by rw [degP];omega
variable {k} (a b : k[X]) (h : 0 < j)
set_option maxHeartbeats 1500000 in
abbrev base (f : k[X]) := f.map (MvPolynomial.C : k →+* T k j l)
set_option maxHeartbeats 1500000 in
def V (h : 0 < j) := second (P k j l) (base j l a) (posP k j l h)
set_option maxHeartbeats 1500000 in
def res := resultant (P k j l) (base j l a)
set_option maxHeartbeats 1500000 in
def expression (h : 0 < j) : (T k j l)[X] :=
  (C (Z k j l) * V j l a h * base j l b) %ₘ P k j l + P k j l * Q k j l
variable {Ω : Type} [Field Ω] (i : k →+* Ω)
set_option maxHeartbeats 1500000 in
def specialize (u v : Polynomial Ω) (z : Ω) : T k j l →+* Ω :=
  MvPolynomial.eval₂Hom i (Sum.elim (fun n => u.coeff n.val)
    (Sum.elim (fun n => v.coeff n.val) (fun _ => z)))
variable (u v : Polynomial Ω) (z : Ω)
set_option maxHeartbeats 1500000 in
lemma specB (hm : u.Monic) (hd : u.natDegree = j) :
    (B k j l).map (specialize j l i u v z) = u := by
  have e := hm.as_sum
  rw [hd,← Fin.sum_univ_eq_sum_range] at e
  simpa [B,specialize,Polynomial.map_sum] using e.symm
set_option maxHeartbeats 1500000 in
lemma specQ (hd : v.natDegree < l) :
    (Q k j l).map (specialize j l i u v z) = v := by
  have e := v.as_sum_range_C_mul_X_pow' hd
  rw [← Fin.sum_univ_eq_sum_range] at e
  simpa [Q,specialize,Polynomial.map_sum] using e.symm
set_option maxHeartbeats 1500000 in
lemma specBase (f : k[X]) :
    (base j l f).map (specialize j l i u v z) = f.map i := by
  rw [base,map_map]
  congr 1
  ext c
  simp [specialize]

end
end AstraSquare

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraRecovery
section
section
open Polynomial
namespace AstraSquare
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] (j l : ℕ) (a b : k[X]) (h : 0 < j) (i : k →+* Ω)
    (u v : Polynomial Ω) (z : Ω)
set_option maxHeartbeats 1500000 in
theorem recovery (h : 0 < j) (cop : IsCoprime a b) (hm : u.Monic) (hd : u.natDegree = j)
    (w : Polynomial Ω) (hw : w.natDegree < 2*j+l) (hl : 0 < l)
    (hdv : u^2 ∣ a.map i * w + b.map i) :
    ∃ e : T k j l →+* Ω, e.comp MvPolynomial.C = i ∧ (expression j l a b h).map e = w := by
  let v := w /ₘ (u^2)
  have hv : v.natDegree < l := by
    unfold v
    rw [natDegree_divByMonic _ (hm.pow 2),natDegree_pow,hd];omega
  have cp : IsCoprime (u^2) (a.map i) := by
    obtain ⟨c,hc⟩ := hdv
    obtain ⟨s,t,e⟩ := cop.map (Polynomial.mapRingHom i)
    change s * a.map i + t * b.map i = 1 at e
    refine ⟨t*c,s-t*w,?_⟩
    linear_combination e - t*hc
  let y := resultant (u^2) (a.map i)
  have hy : y ≠ 0 := ((isUnit_resultant_iff_isCoprime (hm.pow 2)).mpr cp).ne_zero
  let e := specialize j l i u v (-y⁻¹)
  have he : e.comp MvPolynomial.C = i := by ext c; simp [e,specialize]
  have ep : (P k j l).map e = u^2 := by rw [P,Polynomial.map_pow,specB _ _ _ _ _ _ hm hd]
  have ey : e (res j l a) = y := by
    rw [res,← resultant_map_map,ep,specBase,degP,base,
      natDegree_map_eq_of_injective (MvPolynomial.C_injective (Idx j l) k)]
    unfold y
    rw [natDegree_pow,hd,natDegree_map_eq_of_injective i.injective]
  have ez : e (Z k j l) = -y⁻¹ := by simp [e,Z,specialize]
  have eb := congrArg (Polynomial.map e) (identity (P k j l) (base j l a) (posP k j l h))
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,ep,specBase] at eb
  change _ = C (e (res j l a)) at eb
  rw [ey] at eb
  refine ⟨e,he,?_⟩
  rw [expression,Polynomial.map_add,map_modByMonic e (monP k j l),Polynomial.map_mul,
    Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,ez,ep,specBase,specQ _ _ _ _ _ _ hv]
  exact recover _ _ _ _ _ _ _ (hm.pow 2) eb hy hdv

end
end AstraSquare

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSquarePair
section
section
open Polynomial Multiset
namespace AstraSquare

set_option maxHeartbeats 1100000 in
theorem pairs {α : Type} [DecidableEq α] (j : ℕ) (s : Multiset α)
    (h : 2*j ≤ s.card) (he : ∀ x, s.count x % 2 = 0) :
    ∃ u v : Multiset α, u.card = j ∧ s = u + u + v := by
  induction j generalizing s with
  | zero => exact ⟨0,s,by simp⟩
  | succ j ih =>
    obtain ⟨x,hx⟩ := card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
    obtain ⟨t,rfl⟩ := exists_cons_of_mem hx
    have hx' : x ∈ t := by
      have h' := he x
      rw [count_cons_self] at h'
      exact count_pos.mp (by omega)
    obtain ⟨w,rfl⟩ := exists_cons_of_mem hx'
    rw [card_cons,card_cons] at h
    have hw (y : α) : w.count y % 2 = 0 := by
      have h' := he y
      by_cases hxy : y = x
      · subst y; rw [count_cons_self,count_cons_self] at h'; omega
      · simpa [count_cons,hxy] using h'
    obtain ⟨u,v,hu,rfl⟩ := ih w (by omega) hw
    exact ⟨x ::ₘ u,v,by simp [hu,cons_add,add_cons]⟩
set_option maxHeartbeats 1100000 in
theorem sqDivisor {k : Type} [Field k] [IsAlgClosed k] [DecidableEq k] (j : ℕ) (f : k[X])
    (h : 2*j ≤ f.natDegree) (he : ∀ x, f.roots.count x % 2 = 0) :
    ∃ u : k[X], u.Monic ∧ u.natDegree = j ∧ u^2 ∣ f := by
  have hs := IsAlgClosed.splits f
  obtain ⟨u,v,hu,hv⟩ := pairs j f.roots (by rwa [← hs.natDegree_eq_card_roots]) he
  refine ⟨_,monic_multisetProd_X_sub_C u,(natDegree_multiset_prod_X_sub_C_eq_card u).trans hu,?_⟩
  conv_rhs => rw [hs.eq_prod_roots,hv,Multiset.map_add,Multiset.map_add,Multiset.prod_add,Multiset.prod_add]
  rw [pow_two]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

end AstraSquare

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSqDim
section
section
open CategoryTheory AlgebraicGeometry AstraHermite AstraK2
namespace AstraSquare
noncomputable section

variable {k : Type} [Field k] {σ ι : Type} [Fintype σ] [Fintype ι]
set_option maxHeartbeats 1300000 in
theorem imageDim (f : MvPolynomial σ k →ₐ[k] MvPolynomial ι k) :
    topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal
      (⟨closure (Set.range (sm f.toRingHom).base),isClosed_closure⟩ :
        TopologicalSpace.Closeds (aff k σ))).subscheme ≤ (Fintype.card ι : WithBot ℕ∞) := by
  let R := MvPolynomial σ k
  let I := RingHom.ker f.toRingHom
  let J := Scheme.IdealSheafData.vanishingIdeal
    (⟨closure (Set.range (sm f.toRingHom).base),isClosed_closure⟩ : TopologicalSpace.Closeds (aff k σ))
  let i := J.subschemeι
  let q := sm (Ideal.Quotient.mk I)
  have a : Set.range i.base = PrimeSpectrum.zeroLocus (I : Set R) := by
    rw [show i = J.subschemeι from rfl,Scheme.IdealSheafData.range_subschemeι]
    unfold J
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact PrimeSpectrum.closure_range_comap f.toRingHom
  have b : Set.range q.base = PrimeSpectrum.zeroLocus (I : Set R) := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = _
    rw [← (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _
      _ Ideal.Quotient.mk_surjective).isClosed_range.closure_eq,
      PrimeSpectrum.closure_range_comap,Ideal.mk_ker]
  have e : topologicalKrullDim J.subscheme = ringKrullDim (R ⧸ I) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      i.isClosedEmbedding.isEmbedding.topologicalKrullDim_eq_range,a,← b,
      ← (show Topology.IsClosedEmbedding q.base from PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).isEmbedding.topologicalKrullDim_eq_range]
    rfl
  let g : (R ⧸ I) →ₐ[k] MvPolynomial ι k := Ideal.Quotient.liftₐ I f (fun _ h => h)
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  refine e.le.trans ((GouDiscrIncidenceCodim.ringKrullDim_le_of_injective_of_fg g hg).trans ?_)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
  simp

end
end AstraSquare

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSqScheme
section
section
open CategoryTheory AlgebraicGeometry AstraHermite AstraK2 Polynomial
namespace AstraSquare
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] (L j l : ℕ) (a b : k[X]) (h : 0 < j)
set_option maxHeartbeats 1500000 in
def param (h : 0 < j) : MvPolynomial (Fin L) k →ₐ[k] T k j l :=
  MvPolynomial.aeval (fun n => (expression j l a b h).coeff n.val)
set_option maxHeartbeats 1500000 in
def bad (h : 0 < j) : Set (aff k (Fin L)) := Set.range (sm (param L j l a b h).toRingHom).base
set_option maxHeartbeats 1500000 in
theorem badDim (h : 0 < j) :
    topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal
      (⟨closure (bad L j l a b h),isClosed_closure⟩ : TopologicalSpace.Closeds (aff k (Fin L)))).subscheme ≤
      ((j+l+1:ℕ) : WithBot ℕ∞) := by
  refine (imageDim (param L j l a b h)).trans ?_
  simp [Idx,add_assoc]
variable (y : sp Ω ⟶ aff k (Fin L))
set_option maxHeartbeats 1500000 in
def w := ∑ i : Fin L, Polynomial.C (ev y (MvPolynomial.X i)) * X^i.val
set_option maxHeartbeats 1500000 in
lemma coeffW (n : Fin L) : (w L y).coeff n.val = ev y (MvPolynomial.X n) := by
  rw [w,Polynomial.finsetSum_coeff,Finset.sum_eq_single n]
  · simp
  · intro i _ hi
    rw [coeff_C_mul_X_pow]
    simp [Fin.val_ne_of_ne hi,Ne.symm (Fin.val_ne_of_ne hi)]
  · simp
set_option maxHeartbeats 1500000 in
lemma natW (hl : 0 < L) : (w L y).natDegree < L := by
  by_cases h : w L y = 0
  · simpa [h] using hl
  exact (natDegree_lt_iff_degree_lt h).mpr (degree_sum_fin_lt _)
set_option maxHeartbeats 1500000 in
abbrev emb := (ev y).comp MvPolynomial.C
set_option maxHeartbeats 1500000 in
abbrev poly := a.map (emb L y) * w L y + b.map (emb L y)
set_option maxHeartbeats 1500000 in
lemma degPoly (ha : a ≠ 0) (hb : b ≠ 0) (hd : a.natDegree + L ≤ b.natDegree) :
    (poly L a b y).natDegree = b.natDegree := by
  have hm : b.map (emb L y) ≠ 0 := (Polynomial.map_ne_zero_iff (emb L y).injective).mpr hb
  unfold poly
  rw [natDegree_add_eq_right_of_degree_lt, natDegree_map_eq_of_injective (emb L y).injective]
  rw [degree_eq_natDegree hm,natDegree_map_eq_of_injective (emb L y).injective]
  by_cases hz : w L y = 0
  · simp [hz]
  have hl : 0 < L := Nat.pos_of_ne_zero (by intro e;subst L; simp [w] at hz)
  have hn := natW L y hl
  have hm' : a.map (emb L y) * w L y ≠ 0 :=
    mul_ne_zero ((Polynomial.map_ne_zero_iff (emb L y).injective).mpr ha) hz
  rw [degree_eq_natDegree hm',natDegree_mul ((Polynomial.map_ne_zero_iff (emb L y).injective).mpr ha) hz,
    natDegree_map_eq_of_injective (emb L y).injective]
  exact WithBot.coe_lt_coe.mpr (show a.natDegree + (w L y).natDegree < b.natDegree by omega)

end
end AstraSquare

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraWFiber
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AstraGWX AstraHermite
namespace AstraK2
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] (L r : ℕ)
    (y : sp Ω ⟶ aff k (Fin L))

set_option maxHeartbeats 860000 in
def fiberW : aff Ω (Fin r) ⟶ aff k (Fin L ⊕ Fin r) :=
  sm (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (AstraSquare.emb L y))
    (Sum.elim (fun i : Fin L => MvPolynomial.C (ev y (MvPolynomial.X i)))
      (fun i : Fin r => MvPolynomial.X i)))

set_option maxHeartbeats 860000 in
theorem fiberW_square :
    IsPullback (fiberW L r y) (aC Ω (Fin r)) (pW k L r) y := by
  refine IsPullback.of_right ?_ ?_ (affineCartesian k L r).flip
  · have e : fiberW L r y ≫ pV k L r = sm (MvPolynomial.map (σ:=Fin r) (AstraSquare.emb L y)) := by
      unfold fiberW pV sm
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext <;> intro i <;> simp
    have e' : y ≫ aC k (Fin L) = sm (AstraSquare.emb L y) := by
      rw [AstraSquare.emb,sm_comp,sm_ev]; rfl
    rw [e,e']
    exact (isPullback_SpecMap_of_isPushout _ _ _ _ (basePush (AstraSquare.emb L y) r)).flip
  · have e : fiberW L r y ≫ pW k L r = aC Ω (Fin r) ≫ sm (ev y) := by
      unfold fiberW pW aC sm
      rw [← Spec.map_comp,← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext <;> intro i <;> simp [AstraSquare.emb]
    rw [e,sm_ev]

variable (k)
set_option maxHeartbeats 860000 in
instance compactW : HasCompactification (pW k L r) := by
  have : LocallyOfFiniteType (pW k L r ≫ aC k (Fin L)) := by
    rw [(affineCartesian k L r).w]
    have := ftV k L r
    have := ftC k (Fin r)
    infer_instance
  have := locallyOfFiniteType_of_comp (pW k L r) (aC k (Fin L))
  exact HasCompactification.of_isQuasiAffine _
set_option maxHeartbeats 860000 in
instance compactWTotal : HasCompactification (pW k L r ≫ aC k (Fin L)) := by
  rw [(affineCartesian k L r).w]
  infer_instance

set_option maxHeartbeats 860000 in
theorem affineFibersW : affineFibers (pW k L r) r :=
  fun t => ⟨_,fiberW_square L r _⟩

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOdd
section
section
open CategoryTheory AlgebraicGeometry AstraHermite AstraK2 Polynomial
namespace AstraSquare
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    (L j l : ℕ) (a b : k[X]) (h : 0 < j)
    (y : sp Ω ⟶ aff k (Fin L))
set_option maxHeartbeats 1800000 in
theorem oddOff (ha : a ≠ 0) (hb : b ≠ 0) (hd : a.natDegree + L ≤ b.natDegree)
    (cop : IsCoprime a b) (hl : 0 < l) (e : L = 2*j+l)
    (x : sp Ω) (hx : y x ∉ closure (bad L j l a b h)) :
    ∃ z, (poly L a b y).roots.count z % 2 = 1 := by
  by_contra! hn
  have he (z : Ω) : (poly L a b y).roots.count z % 2 = 0 := by specialize hn z;omega
  obtain ⟨u,hm,hu,hv⟩ := sqDivisor j (poly L a b y) (by rw [degPoly L a b y ha hb hd];omega) he
  obtain ⟨f,hf,hw⟩ := recovery j l a b (emb L y) u h cop hm hu (w L y)
    (by rw [← e];exact natW L y (by omega)) hl hv
  have hh : f.comp (param L j l a b h).toRingHom = ev y := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,param,MvPolynomial.aeval_C]
      exact DFunLike.congr_fun hf c
    · intro n
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,param,MvPolynomial.aeval_X]
      rw [← Polynomial.coeff_map,hw,coeffW]
  have hp : sm f ≫ sm (param L j l a b h).toRingHom = y := by rw [← sm_comp,hh,sm_ev]
  apply hx
  apply subset_closure
  exact ⟨(sm f) x,congrArg (fun g : sp Ω ⟶ aff k (Fin L) => g x) hp⟩

end
end AstraSquare

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDL
section
section
open Polynomial AstraIncJ AstraK2
namespace AstraOdd
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {L r s : ℕ} (a b : Fin s → k[X])
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (φ : k →+* Ω) (w : Fin L → Ω) (v : Fin r → Ω)
set_option maxHeartbeats 1600000 in
def pt : Coord (k:=k) L r →+* Ω := MvPolynomial.eval₂Hom φ (Sum.elim w v)
set_option maxHeartbeats 1600000 in
def ff (i : Fin s) := (a i).map φ * vv w + (b i).map φ
set_option maxHeartbeats 1600000 in
def aa (i : Fin s) := (a i).map φ
set_option maxHeartbeats 1600000 in
lemma ptF (i : Fin s) : (FpolyBase (L,r) a b i).map (pt φ w v) = ff a b φ w i := by
  have e : (pt φ w v).comp MvPolynomial.C = φ := by ext x; simp [pt]
  simp [FpolyBase,WpolyBase,ff,vv,Polynomial.map_sum,Polynomial.map_map,e]
  simp [pt]
set_option maxHeartbeats 1600000 in
lemma ptG (i : Fin s) : ((GpolyBase (L,r) a b i).map (pt φ w v)).eval =
    G (ff a b φ w) (aa a φ) (vv v) i := by
  have e : (pt φ w v).comp MvPolynomial.C = φ := by ext x; simp [pt]
  funext x
  simp only [GpolyBase,Polynomial.map_add,Polynomial.map_mul,← derivative_map,ptF,
    Polynomial.map_map,e,Polynomial.map_sum,map_monomial,eval_add,eval_mul]
  simp [pt,G,aa,vv]
include hb hdeg in
set_option maxHeartbeats 1600000 in
theorem ptD : pt φ w v (disc L r a b) = norm (ff a b φ w) (aa a φ) (vv v) := by
  rw [disc,map_prod,norm]
  apply Finset.prod_congr rfl
  intro i _
  have hn : pt φ w v (MvPolynomial.C (b i).leadingCoeff⁻¹) ≠ 0 :=
    (gouGuard_AstraFiberOpen_map_ne_zero ((pt φ w v).comp MvPolynomial.C)).mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr (hb i)))
  rw [factor L r a b hb hdeg,ptG,mon,Polynomial.map_mul,Polynomial.map_C,roots_C_mul _ hn,ptF]

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraActR
section
section
open Polynomial
namespace AstraOdd
noncomputable section

variable {k : Type} [Field k] [DecidableEq k] {s : ℕ} (f : Fin s → k[X]) (α : k)
    (a : Fin s → k[X]) (i : Fin s)
    {r : ℕ} {R : Type} [CommRing R]
set_option maxHeartbeats 1600000 in
lemma law_comp_field (hm : α ∈ (f i).roots) (hr : (∑ t, (f t).natDegree) ≤ r)
    (ha : (a i).eval α ≠ 0) (u t : k) (v : Fin r → k) :
    law f α a i (RingHom.id k) t (law f α a i (RingHom.id k) u v) =
    law f α a i (RingHom.id k) (t*u) v := by
  funext j
  rw [← vvc (law _ _ _ _ _ t _) j,← vvc (law _ _ _ _ _ (t*u) _) j,
    law_shear f α a i hm hr,law_shear f α a i hm hr,law_shear f α a i hm hr,comp f α a i ha]
set_option maxHeartbeats 1600000 in
theorem law_comp [Infinite k] (hm : α ∈ (f i).roots) (hr : (∑ t, (f t).natDegree) ≤ r)
    (ha : (a i).eval α ≠ 0) (φ : k →+* R) (u t : R) (v : Fin r → R) :
    law f α a i φ t (law f α a i φ u v) = law f α a i φ (t*u) v := by
  let C := (MvPolynomial.C : k →+* MvPolynomial (Option (Option (Fin r))) k)
  let U := MvPolynomial.X (R:=k) (none : Option (Option (Fin r)))
  let T := MvPolynomial.X (R:=k) (some (none : Option (Fin r)))
  let V : Fin r → MvPolynomial (Option (Option (Fin r))) k := fun j => MvPolynomial.X (some (some j))
  have h : law f α a i C T (law f α a i C U V) = law f α a i C (T*U) V := by
    funext j
    apply MvPolynomial.funext
    intro x
    change (MvPolynomial.eval x ∘ law _ _ _ _ _ _ _) j = (MvPolynomial.eval x ∘ law _ _ _ _ _ _ _) j
    rw [natural,natural,natural,map_mul]
    have e : (MvPolynomial.eval x).comp C = RingHom.id k := by ext; simp [C]
    rw [e,law_comp_field f α a i hm hr ha]
  let ψ := MvPolynomial.eval₂Hom φ (fun o : Option (Option (Fin r)) => o.elim u (fun z => z.elim t v))
  have e : ψ.comp C = φ := by ext; simp [ψ,C]
  have hu : ψ U = u := by simp [ψ,U]
  have ht : ψ T = t := by simp [ψ,T]
  have hv : ψ ∘ V = v := by funext j; simp [ψ,V]
  have b := congrArg (fun z => ψ ∘ z) h
  rw [natural,natural,natural,map_mul,e,hu,ht,hv] at b
  exact b

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraScale
section
section
open Polynomial AstraIncJ AstraK2
namespace AstraOdd
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {L r s : ℕ} (a b : Fin s → k[X])
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (φ : k →+* Ω) (w : Fin L → Ω) (α : Ω) (i : Fin s)
    (hm : α ∈ (ff a b φ w i).roots) (hr : (∑ t, (ff a b φ w t).natDegree) ≤ r)
    (ha : (aa a φ i).eval α ≠ 0) (hd : ∀ t, t ≠ i → α ∉ (ff a b φ w t).roots)
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1600000 in
def value (ψ : Ω →+* R) (v : Fin r → R) : R :=
  MvPolynomial.eval₂Hom (ψ.comp φ) (Sum.elim (ψ ∘ w) v) (disc L r a b)
set_option maxHeartbeats 1600000 in
lemma value_map {S : Type} [CommRing S] (ψ : Ω →+* R) (θ : R →+* S) (v : Fin r → R) :
    θ (value a b φ w ψ v) = value a b φ w (θ.comp ψ) (θ ∘ v) := by
  unfold value
  rw [← RingHom.comp_apply]
  apply DFunLike.congr_fun
  ext x
  · simp
  · cases x <;> simp
include hb hdeg hm hr ha hd in
set_option maxHeartbeats 1600000 in
theorem scale (ψ : Ω →+* R) (u : R) (v : Fin r → R) :
    value a b φ w ψ (law (ff a b φ w) α (aa a φ) i ψ u v) =
    (u^2)^((ff a b φ w i).roots.count α) * value a b φ w ψ v := by
  let C := (MvPolynomial.C : Ω →+* MvPolynomial (Option (Fin r)) Ω)
  let U := MvPolynomial.X (R:=Ω) (none : Option (Fin r))
  let V : Fin r → MvPolynomial (Option (Fin r)) Ω := fun j => MvPolynomial.X (some j)
  have h : value a b φ w C (law (ff a b φ w) α (aa a φ) i C U V) =
      (U^2)^((ff a b φ w i).roots.count α) * value a b φ w C V := by
    apply MvPolynomial.funext
    intro x
    have e : (MvPolynomial.eval x).comp C = RingHom.id Ω := by ext; simp [C]
    rw [value_map,natural,map_mul,map_pow,map_pow,value_map,e]
    have hpt (v' : Fin r → Ω) : value a b φ w (RingHom.id Ω) v' = norm (ff a b φ w) (aa a φ) (vv v') :=
      ptD a b hb hdeg φ w v'
    rw [hpt,hpt,law_shear _ _ _ _ hm hr,norm_scale _ _ _ _ ha hd]
  let θ := MvPolynomial.eval₂Hom ψ (fun o : Option (Fin r) => o.elim u v)
  have e : θ.comp C = ψ := by ext; simp [θ,C]
  have hu : θ U = u := by simp [θ,U]
  have hv : θ ∘ V = v := by funext j; simp [θ,V]
  have h' := congrArg θ h
  rw [value_map,natural,map_mul,map_pow,map_pow,value_map,e,hu,hv] at h'
  exact h'

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraMotion
section
section
open Polynomial AstraK2
namespace AstraOdd
noncomputable section

variable {k : Type} [Field k] [DecidableEq k] {s : ℕ} (f : Fin s → k[X]) (α : k)
    (a : Fin s → k[X]) (i : Fin s)
    {r : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
set_option maxHeartbeats 1600000 in
abbrev P (r : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin r) R
set_option maxHeartbeats 1600000 in
abbrev c (r : ℕ) (R : Type) [CommRing R] := (MvPolynomial.C : R →+* P r R)
set_option maxHeartbeats 1600000 in
abbrev Xs (r : ℕ) (R : Type) [CommRing R] := (MvPolynomial.X : Fin r → P r R)
set_option maxHeartbeats 1600000 in
def move (r : ℕ) (ψ : k →+* S) (σ : R →+* S) (u : S) : P r R →+* P r S :=
  MvPolynomial.eval₂Hom ((c r S).comp σ)
    (law f α a i ((c r S).comp ψ) (c r S u) (Xs r S))
set_option maxHeartbeats 1600000 in
lemma move_c (ψ : k →+* S) (σ : R →+* S) (u : S) :
    (move f α a i r ψ σ u).comp (c r R) = (c r S).comp σ := by ext; simp [move,c]
set_option maxHeartbeats 1600000 in
lemma move_x (ψ : k →+* S) (σ : R →+* S) (u : S) :
    move f α a i r ψ σ u ∘ Xs r R = law f α a i ((c r S).comp ψ) (c r S u) (Xs r S) := by
  funext j; simp [move,Xs]
set_option maxHeartbeats 1600000 in
lemma move_end (ψ : k →+* S) (σ : R →+* S) (u : S) (hu : u^2 = 1) :
    move f α a i r ψ σ u = MvPolynomial.map σ := by
  ext j : 1
  · simp [move,c]
  · simp [move,law,← map_pow,hu,Xs]
set_option maxHeartbeats 1600000 in
theorem move_mul [Infinite k] (hm : α ∈ (f i).roots) (hr : (∑ t, (f t).natDegree) ≤ r)
    (ha : (a i).eval α ≠ 0) (ψ : k →+* S) (σ : R →+* S) (ρ : S →+* T) (u : S) (t : T) :
    (move f α a i r (ρ.comp ψ) ρ t).comp (move f α a i r ψ σ u) =
    move f α a i r (ρ.comp ψ) (ρ.comp σ) (ρ u*t) := by
  ext j : 1
  · ext; simp [move,c]
  · change (move f α a i r (ρ.comp ψ) ρ t ∘ (move f α a i r ψ σ u ∘ Xs r R)) j =
      (move f α a i r (ρ.comp ψ) (ρ.comp σ) (ρ u*t) ∘ Xs r R) j
    rw [move_x,move_x,natural,← RingHom.comp_assoc,move_c, RingHom.comp_assoc,
      ← RingHom.comp_apply,move_c,RingHom.comp_apply,move_x,law_comp _ _ _ _ hm hr ha,map_mul]

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraMotionD
section
section
open Polynomial AstraIncJ AstraK2
namespace AstraOdd
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {L r s : ℕ} (a b : Fin s → k[X])
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (φ : k →+* Ω) (w : Fin L → Ω) (α : Ω) (i : Fin s)
    (hm : α ∈ (ff a b φ w i).roots) (hr : (∑ t, (ff a b φ w t).natDegree) ≤ r)
    (ha : (aa a φ i).eval α ≠ 0) (hd : ∀ t, t ≠ i → α ∉ (ff a b φ w t).roots)
variable {R : Type} [CommRing R]

set_option maxHeartbeats 1600000 in
def dd (r : ℕ) (ψ : Ω →+* R) := value a b φ w ((c r R).comp ψ) (Xs r R)
variable {S : Type} [CommRing S]
include hb hdeg hm hr ha hd in
set_option maxHeartbeats 1600000 in
theorem move_d (ψ : Ω →+* R) (σ : R →+* S) (u : S) :
    move (ff a b φ w) α (aa a φ) i r (σ.comp ψ) σ u (dd a b φ w r ψ) =
    (c r S u ^ (ff a b φ w i).roots.count α)^2 * dd a b φ w r (σ.comp ψ) := by
  unfold dd
  rw [value_map,← RingHom.comp_assoc,move_c,RingHom.comp_assoc,move_x,
    scale a b hb hdeg φ w α i hm hr ha hd,← pow_mul,mul_comm 2,pow_mul]
include hb hdeg hm hr ha hd in
set_option maxHeartbeats 1600000 in
theorem lifted (ψ : Ω →+* R) (u : Rˣ) (ho : Odd ((ff a b φ w i).roots.count α)) :
    ∃ g : B (dd a b φ w r ψ) ≃+* B (dd a b φ w r ψ),
    g.toRingHom.comp (ι _) = (ι _).comp (move (ff a b φ w) α (aa a φ) i r ψ (RingHom.id R) u) ∧
    g (x _) = ι _ (c r R u ^ (ff a b φ w i).roots.count α) * x _ ∧
    (∀ _h : (u:R) = 1, g.toRingHom = RingHom.id _) ∧
    (∀ _h : (u:R) = -1, g.toRingHom = τ _) := by
  let d := dd a b φ w r ψ
  let m := move (ff a b φ w) α (aa a φ) i r ψ (RingHom.id R)
  let n := (ff a b φ w i).roots.count α
  have me (v : R) (h : v^2 = 1) : m v = RingHom.id _ := by
    unfold m
    rw [move_end _ _ _ _ _ _ _ h]
    exact DFunLike.ext _ _ MvPolynomial.map_id
  have e (v : R) : m v d = (c r R v ^ n)^2 * d :=
    move_d a b hb hdeg φ w α i hm hr ha hd ψ (RingHom.id R) v
  let g (v : R) := raise (m v) (c r R v^n) (e v)
  have mul (v t : R) (h : v*t = 1) : (g t).comp (g v) = RingHom.id _ := by
    have em : (m t).comp (m v) = RingHom.id _ := by
      have z := move_mul (ff a b φ w) α (aa a φ) i hm hr ha ψ (RingHom.id R) (RingHom.id R) v t
      simp only [RingHom.id_comp,RingHom.id_apply,h] at z
      exact z.trans (me 1 (by simp))
    have ev : m t (c r R v ^ n) * c r R t ^ n = 1 := by
      unfold m
      rw [map_pow,← RingHom.comp_apply,move_c,RingHom.comp_apply,RingHom.id_apply,
        ← mul_pow,← map_mul,h,map_one,one_pow]
    unfold g
    rw [lift_mul]
    simpa only [em,ev] using (lift_one d)
  refine ⟨RingEquiv.ofRingHom (g u) (g ↑u⁻¹) (mul _ _ (Units.inv_mul u)) (mul _ _ (Units.mul_inv u)),
    raise_ι _ _ (e u),raise_x _ _ (e u),?_,?_⟩
  · intro h
    change g u = _
    rw [h]
    unfold g
    simpa only [me 1 (by simp),map_one,one_pow] using lift_one d
  · intro h
    change g u = _
    rw [h]
    unfold g
    simpa only [me (-1) (by simp),map_neg,map_one,(show Odd n from ho).neg_one_pow] using lift_neg d

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGWXAxis
section
section
open Polynomial AstraIncJ AstraK2
namespace AstraOdd
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {L r s : ℕ} (a b : Fin s → k[X])
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (φ : k →+* Ω) (w : Fin L → Ω) (α : Ω) (i : Fin s)
    (hm : α ∈ (ff a b φ w i).roots) (hr : (∑ t, (ff a b φ w t).natDegree) ≤ r)
    (ha : (aa a φ i).eval α ≠ 0) (hd : ∀ t, t ≠ i → α ∉ (ff a b φ w t).roots)
variable {R : Type} [CommRing R]


include hb hdeg hm hr ha hd in
set_option maxHeartbeats 1600000 in
theorem gwxAxis :
    ∃ m : Fin r, ∃ E : V Ω r ≃+* (Side (k:=Ω) m)[X],
      ∃ c b₀ : Side (k:=Ω) m, ∃ h : Ω, h ≠ 0 ∧
      (∀ z : Ω, E (MvPolynomial.C z) = C (MvPolynomial.C z)) ∧
      E (dd a b φ w r (RingHom.id Ω)) =
        C c * (C b₀ + X * C (MvPolynomial.C h))^((ff a b φ w i).roots.count α) := by
  let f := ff a b φ w
  have hl : (lag f α).natDegree < r := lt_of_lt_of_le (deg f α (mem f α i hm)) hr
  let m : Fin r := ⟨_,hl⟩
  let d := dd a b φ w r (RingHom.id Ω)
  have hp (v : Fin r → Ω) : MvPolynomial.eval v d = norm f (aa a φ) (vv v) := by
    have e : (MvPolynomial.eval v).comp ((c r Ω).comp (RingHom.id Ω)) = RingHom.id Ω :=
      by ext; simp [c]
    have ev : MvPolynomial.eval v ∘ Xs r Ω = v := by funext j; simp [Xs]
    unfold d dd
    rw [value_map,e,ev]
    exact ptD a b hb hdeg φ w v
  obtain ⟨c',b₀,h,hn,he⟩ := factorAxis f α (aa a φ) i m ha hd hl d hp
  refine ⟨m,axisEquiv m (dir f α) (dir_one f α m rfl),c',b₀,h,hn,?_,he⟩
  intro z
  change axis m (dir f α) (MvPolynomial.C z) = _
  simp [axis]

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOddInput
section
section
open CategoryTheory AlgebraicGeometry Polynomial AstraK2 AstraGWX AstraHermite AstraIncJ
namespace AstraOdd
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {L r s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0) (y : sp Ω ⟶ aff k (Fin L)) (p : sp Ω)

set_option maxHeartbeats 1800000 in
def coeffs (y : sp Ω ⟶ aff k (Fin L)) (i : Fin L) := ev y (MvPolynomial.X i)




omit [IsAlgClosed Ω] [DecidableEq Ω] in
set_option maxHeartbeats 1800000 in
lemma ff_poly (i : Fin s) :
    ((ff a b ((AstraSquare.emb L y)) ((coeffs y)))) i = AstraSquare.poly L (a i) (b i) y := by
  simp only [ff,AstraSquare.poly,AstraSquare.w,vv,coeffs,C_mul_X_pow_eq_monomial]

omit [IsAlgClosed Ω] [DecidableEq Ω] in
include hb hdeg in
set_option maxHeartbeats 1800000 in
theorem deg_ff (i : Fin s) :
    (((ff a b ((AstraSquare.emb L y)) ((coeffs y)))) i).natDegree = (b i).natDegree := by
  by_cases h : a i = 0
  · simp only [ff,h,Polynomial.map_zero,zero_mul,zero_add,natDegree_map_eq_of_injective (((AstraSquare.emb L y))).injective]
  rw [ff_poly]
  exact AstraSquare.degPoly L _ _ y h (hb i) ((hdeg i).resolve_left h)

omit [IsAlgClosed Ω] [DecidableEq Ω] in
set_option maxHeartbeats 1800000 in
theorem rootHa (α : Ω) (hm : α ∈ (((ff a b ((AstraSquare.emb L y)) ((coeffs y)))) ((⟨0,hs⟩ : Fin s))).roots) (cop : IsCoprime (a ((⟨0,hs⟩ : Fin s))) (b ((⟨0,hs⟩ : Fin s)))) :
    (aa a ((AstraSquare.emb L y)) ((⟨0,hs⟩ : Fin s))).eval α ≠ 0 := by
  intro h
  have hf := Polynomial.isRoot_of_mem_roots hm
  simp only [IsRoot.def,ff,eval_add,eval_mul] at hf
  unfold aa at h
  rw [h,zero_mul,zero_add] at hf
  obtain ⟨u,v,hu⟩ := cop
  have hd := congrArg (fun f : k[X] => (f.map ((AstraSquare.emb L y))).eval α) hu
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,eval_add,eval_mul,eval_one,
    h,hf,mul_zero,zero_add] at hd
  exact zero_ne_one hd

set_option maxHeartbeats 1800000 in
theorem apart (α : Ω) (hm : α ∈ (((ff a b ((AstraSquare.emb L y)) ((coeffs y)))) ((⟨0,hs⟩ : Fin s))).roots)
    (hdet : ∀ t, t ≠ ((⟨0,hs⟩ : Fin s)) → (a ((⟨0,hs⟩ : Fin s)) * b t - a t * b ((⟨0,hs⟩ : Fin s))) ∣ D)
    (v : Fin r → Ω) (hv : sm (pt ((AstraSquare.emb L y)) ((coeffs y)) v) p ∈ W (L,r) a b D hs hb hdeg hD) :
    ∀ t, t ≠ ((⟨0,hs⟩ : Fin s)) → α ∉ (((ff a b ((AstraSquare.emb L y)) ((coeffs y)))) t).roots := by
  intro t ht hm'
  have hf := Polynomial.isRoot_of_mem_roots hm
  have hf' := Polynomial.isRoot_of_mem_roots hm'
  rw [IsRoot.def] at hf hf'
  have hΔ : (D.map ((AstraSquare.emb L y))).eval α = 0 := by
    obtain ⟨d,hd⟩ := hdet t ht
    rw [hd, Polynomial.map_mul, eval_mul]
    suffices ((a ((⟨0,hs⟩ : Fin s)) * b t - a t * b ((⟨0,hs⟩ : Fin s))).map ((AstraSquare.emb L y))).eval α = 0 by rw [this, zero_mul]
    simp only [ff,Polynomial.map_sub,Polynomial.map_mul,eval_sub,eval_mul,eval_add] at hf hf' ⊢
    linear_combination ((a ((⟨0,hs⟩ : Fin s))).map ((AstraSquare.emb L y))).eval α * hf' - ((a t).map ((AstraSquare.emb L y))).eval α * hf
  have he := (memW L r a b D hs hb hdeg hD _ p).mp hv
  change badRootsFinset (L,r) a b D hs (ev (sm (pt ((AstraSquare.emb L y)) ((coeffs y)) v))) = ∅ at he
  rw [show ev (sm (pt ((AstraSquare.emb L y)) ((coeffs y)) v)) = pt ((AstraSquare.emb L y)) ((coeffs y)) v from AstraK2.inj (sm_ev _)] at he
  apply Finset.notMem_empty α
  rw [← he,mem_badRootsFinset _ _ _ _ _ _ hb hdeg hD]
  right
  have eq : (pt ((AstraSquare.emb L y)) ((coeffs y)) v).comp MvPolynomial.C = ((AstraSquare.emb L y)) := by ext; simp [pt]
  rw [eq,ptF]
  exact ⟨hΔ,hf⟩

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOddOpen
section
section
open CategoryTheory AlgebraicGeometry Polynomial AstraK2 AstraGWX AstraHermite AstraIncJ
namespace AstraOdd
noncomputable section

variable {k Ω K : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    [Field K] [IsAlgClosed K] [DecidableEq K]
    {L r s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0) (φ : k →+* Ω) (w : Fin L → Ω) (p : sp Ω)


set_option maxHeartbeats 1800000 in
def apartD : Prop :=
  ∀ x, (D.map φ).eval x = 0 → (ff a b φ w ((⟨0,hs⟩ : Fin s))).eval x ≠ 0

omit [DecidableEq Ω] [DecidableEq K] [IsAlgClosed K] in
include hD in
set_option maxHeartbeats 1800000 in
lemma apartD_iff (ψ : Ω →+* K) :
    apartD a b D hs (ψ.comp φ) (ψ ∘ w) ↔ apartD a b D hs φ w := by
  have e : ff a b (ψ.comp φ) (ψ ∘ w) ((⟨0,hs⟩ : Fin s)) = (ff a b φ w ((⟨0,hs⟩ : Fin s))).map ψ := by
    simp [ff,vv,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_map,Polynomial.map_sum]
  unfold apartD
  rw [e,← Polynomial.map_map]
  have eq (x : Ω) (P : Polynomial Ω) : (P.map ψ).eval (ψ x) = ψ (P.eval x) := by
    rw [eval_map,eval₂_at_apply]
  constructor
  · intro h x hx he
    exact h (ψ x) (by rw [eq,hx,map_zero]) (by rw [eq,he,map_zero])
  · intro h t ht he
    obtain ⟨x,rfl⟩ := (IsAlgClosed.splits (D.map φ)).mem_range_of_isRoot
      (Polynomial.map_ne_zero hD) (i:=ψ) (x:=t) ht
    rw [eq] at ht he
    exact h x ((gouGuard_AstraFiberOpen_map_eq_zero ψ).mp ht) ((gouGuard_AstraFiberOpen_map_eq_zero ψ).mp he)

set_option maxHeartbeats 1800000 in
lemma memPt_aux (v : Fin r → Ω) :
    sm (pt φ w v) p ∈ (W (L,r) a b D hs hb hdeg hD) ↔ apartD a b D hs φ w ∧ pt φ w v (disc L r a b) ≠ 0 := by
  have ee : ev (sm (pt φ w v)) = pt φ w v := AstraK2.inj (sm_ev _)
  have eq : (pt φ w v).comp MvPolynomial.C = φ := by ext; simp [pt]
  have e : sm (pt φ w v) p ∈ (W (L,r) a b D hs hb hdeg hD) ↔
      ∀ x, ¬ IsBadRoot (L,r) a b D hs (pt φ w v) x := by
    rw [memW L r a b D hs hb hdeg hD _ p]
    change badRootsFinset (L,r) a b D hs (ev (sm (pt φ w v))) = ∅ ↔ _
    rw [ee,Finset.eq_empty_iff_forall_notMem]
    simp only [mem_badRootsFinset (L,r) a b D hs (pt φ w v) hb hdeg hD]
  constructor
  · intro h
    refine ⟨?_,by simpa only [ee] using AstraK2.nonzero L r a b D hs hb hdeg hD _ p h⟩
    intro x hx he
    apply e.mp h x
    right
    rw [eq,ptF]
    exact ⟨hx,he⟩
  · rintro ⟨hd,hv⟩
    apply e.mpr
    rintro x (⟨i,hf,hg⟩|⟨hx,he⟩)
    · apply hv
      rw [disc,map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [factor L r a b hb hdeg]
      apply Multiset.prod_eq_zero
      apply Multiset.mem_map.mpr
      refine ⟨x,?_,hg⟩
      have hm : (mon L r a b i).Monic := monic_scale_FpolyBase (L,r) a b i (hb i) (hdeg i)
      apply (Polynomial.mem_roots (hm.map (pt φ w v)).ne_zero).mpr
      rw [IsRoot.def,mon,Polynomial.map_mul,Polynomial.map_C,eval_mul,hf,mul_zero]
    · rw [eq] at hx
      rw [ptF] at he
      exact hd x hx he

omit [IsAlgClosed K] [DecidableEq K] in
set_option maxHeartbeats 1800000 in
lemma evalDD (ψ : Ω →+* K) (z : Fin r → K) :
    MvPolynomial.eval₂Hom ψ z (dd a b φ w r (RingHom.id Ω)) =
      pt (ψ.comp φ) (ψ ∘ w) z (disc L r a b) := by
  have e : (MvPolynomial.eval₂Hom ψ z).comp ((c r Ω).comp (RingHom.id Ω)) = ψ := by
    ext; simp [c]
  have e' : MvPolynomial.eval₂Hom ψ z ∘ Xs r Ω = z := by funext j; simp [Xs]
  rw [dd,value_map,e,e']
  rfl

set_option maxHeartbeats 1800000 in
theorem memAxis (v₀ : Fin r → Ω) (hv₀ : sm (pt φ w v₀) p ∈ (W (L,r) a b D hs hb hdeg hD))
    (ψ : Ω →+* K) (z : Fin r → K) (p' : sp K) :
    sm (pt (ψ.comp φ) (ψ ∘ w) z) p' ∈ (W (L,r) a b D hs hb hdeg hD) ↔
      MvPolynomial.eval₂Hom ψ z (dd a b φ w r (RingHom.id Ω)) ≠ 0 := by
  have h := ((memPt_aux a b D hs hb hdeg hD φ w p v₀).mp hv₀).1
  rw [evalDD,memPt_aux,apartD_iff a b D hs hD φ w ψ,and_iff_right h]

set_option maxHeartbeats 1800000 in
theorem hasAxis (ψ : Ω →+* K) (z : Fin r → K) (p' : sp K)
    (h : sm (pt (ψ.comp φ) (ψ ∘ w) z) p' ∈ (W (L,r) a b D hs hb hdeg hD)) :
    ∃ v₀ : Fin r → Ω, sm (pt φ w v₀) p ∈ (W (L,r) a b D hs hb hdeg hD) := by
  rw [memPt_aux,apartD_iff a b D hs hD φ w ψ,← evalDD] at h
  by_contra! no
  have hz : dd a b φ w r (RingHom.id Ω) = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    have eq : MvPolynomial.eval v = MvPolynomial.eval₂Hom (RingHom.id Ω) v := rfl
    rw [eq,evalDD]
    by_contra hv
    exact no v ((memPt_aux a b D hs hb hdeg hD φ w p v).mpr ⟨h.1,hv⟩)
  exact h.2 (by rw [hz,map_zero])


end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOddAxis
section
section
open CategoryTheory AlgebraicGeometry Polynomial AstraK2 AstraGWX AstraHermite AstraIncJ
namespace AstraOdd
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {L r s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0) (y : sp Ω ⟶ aff k (Fin L)) (p : sp Ω)




set_option maxHeartbeats 1800000 in
theorem axisOff {j l : ℕ} (hj : 0 < j) (hl : 0 < l) (e : L = 2*j+l)
    (off : y p ∉ closure (AstraSquare.bad L j l (a ((⟨0,hs⟩ : Fin s))) (b ((⟨0,hs⟩ : Fin s))) hj))
    (hr : (∑ t, (b t).natDegree) ≤ r)
    (ha : a ((⟨0,hs⟩ : Fin s)) ≠ 0) (cop : IsCoprime (a ((⟨0,hs⟩ : Fin s))) (b ((⟨0,hs⟩ : Fin s))))
    (hdet : ∀ t, t ≠ ((⟨0,hs⟩ : Fin s)) → (a ((⟨0,hs⟩ : Fin s)) * b t - a t * b ((⟨0,hs⟩ : Fin s))) ∣ D)
    (v : Fin r → Ω) (hv : sm (pt ((AstraSquare.emb L y)) ((coeffs y)) v) p ∈ W (L,r) a b D hs hb hdeg hD) :
    ∃ e : ℕ, Odd e ∧ ∃ m : Fin r, ∃ E : V Ω r ≃+* (Side (k:=Ω) m)[X],
      ∃ c b₀ : Side (k:=Ω) m, ∃ h : Ω, h ≠ 0 ∧
      (∀ z : Ω, E (MvPolynomial.C z) = C (MvPolynomial.C z)) ∧
      E (dd a b ((AstraSquare.emb L y)) ((coeffs y)) r (RingHom.id Ω)) =
        C c * (C b₀ + X * C (MvPolynomial.C h))^e := by
  obtain ⟨α,ho⟩ := AstraSquare.oddOff L j l _ _ hj y ha (hb ((⟨0,hs⟩ : Fin s)))
      ((hdeg ((⟨0,hs⟩ : Fin s))).resolve_left ha) cop hl e p off
  rw [← ff_poly a b y ((⟨0,hs⟩ : Fin s))] at ho
  have hm : α ∈ (((ff a b ((AstraSquare.emb L y)) ((coeffs y)))) ((⟨0,hs⟩ : Fin s))).roots := Multiset.count_pos.mp (by omega)
  have hr' : (∑ t, (((ff a b ((AstraSquare.emb L y)) ((coeffs y)))) t).natDegree) ≤ r := by
    simp_rw [deg_ff a b hb hdeg y]
    exact hr
  exact ⟨_,Nat.odd_iff.mpr ho,gwxAxis a b hb hdeg ((AstraSquare.emb L y)) ((coeffs y)) α ((⟨0,hs⟩ : Fin s)) hm hr'
      (rootHa a b hs y α hm cop) (apart a b D hs hb hdeg hD y p α hm hdet v hv)⟩

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberOpen
section
section
open CategoryTheory AlgebraicGeometry Polynomial AstraK2 AstraGWX AstraHermite AstraIncJ
namespace AstraOdd
noncomputable section

variable {k Ω K : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    [Field K] [IsAlgClosed K] [DecidableEq K]
    {L r s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0) (y : sp Ω ⟶ aff k (Fin L)) (p : sp Ω)



set_option maxHeartbeats 1300000 in
def fw (r : ℕ) := MvPolynomial.eval₂Hom (MvPolynomial.C.comp ((AstraSquare.emb L y)))
    (Sum.elim (fun i : Fin L => MvPolynomial.C (ev y (MvPolynomial.X i)))
      (fun i : Fin r => MvPolynomial.X i))
set_option maxHeartbeats 1300000 in
lemma fwD (r : ℕ) : fw y r (disc L r a b) = dd a b ((AstraSquare.emb L y)) ((coeffs y)) r (RingHom.id Ω) := rfl
set_option maxHeartbeats 1300000 in
lemma fwEval (u : V Ω r →+* K) :
    u.comp (fw y r) = pt ((u.comp MvPolynomial.C).comp ((AstraSquare.emb L y))) ((u.comp MvPolynomial.C) ∘ ((coeffs y)))
      (fun i => u (MvPolynomial.X i)) := by
  apply MvPolynomial.ringHom_ext
  · intro i; simp [fw,pt]
  · intro i; cases i <;> simp [fw,pt,coeffs]
set_option maxHeartbeats 1300000 in
theorem fiberOpen :
    (∀ t : PrimeSpectrum (V Ω r), sm (fw y r) t ∉ (W (L,r) a b D hs hb hdeg hD)) ∨
    ((∃ v : Fin r → Ω, sm (pt ((AstraSquare.emb L y)) ((coeffs y)) v) p ∈ (W (L,r) a b D hs hb hdeg hD)) ∧
    ∀ t : PrimeSpectrum (V Ω r), sm (fw y r) t ∈ (W (L,r) a b D hs hb hdeg hD) ↔ fw y r (disc L r a b) ∉ t.asIdeal) := by
  classical
  by_cases hv : ∃ v : Fin r → Ω, sm (pt ((AstraSquare.emb L y)) ((coeffs y)) v) p ∈ (W (L,r) a b D hs hb hdeg hD)
  · refine Or.inr ⟨hv,?_⟩
    obtain ⟨v,hv⟩ := hv
    intro t
    let B := sp (V Ω r)
    let K' := geomK (Y:=B) t
    let u : V Ω r →+* K' := ev (B.algClosurePoint t)
    let x : sp K' := IsLocalRing.closedPoint _
    have hx : sm u x = t := by rw [show sm u = _ from sm_ev (B.algClosurePoint t)];exact B.algClosurePoint_base t x
    rw [← hx]
    change ((sm u ≫ sm (fw y r)) x ∈ (W (L,r) a b D hs hb hdeg hD) ↔ u (fw y r (disc L r a b)) ∉ x.asIdeal)
    rw [← sm_comp,← RingHom.comp_apply,fwEval]
    rw [memAxis a b D hs hb hdeg hD ((AstraSquare.emb L y)) ((coeffs y)) p v hv,evalDD]
    let x₀ : PrimeSpectrum K' := x
    exact ⟨fun h hm => x₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (isUnit_iff_ne_zero.mpr h)),
      fun h he => h (by rw [he];exact x₀.asIdeal.zero_mem)⟩
  · left
    intro t ht
    let B := sp (V Ω r)
    let K' := geomK (Y:=B) t
    let u : V Ω r →+* K' := ev (B.algClosurePoint t)
    let x : sp K' := IsLocalRing.closedPoint _
    have hx : sm u x = t := by rw [show sm u = _ from sm_ev (B.algClosurePoint t)];exact B.algClosurePoint_base t x
    rw [← hx] at ht
    change (sm u ≫ sm (fw y r)) x ∈ (W (L,r) a b D hs hb hdeg hD) at ht
    rw [← sm_comp,fwEval] at ht
    exact hv (hasAxis a b D hs hb hdeg hD ((AstraSquare.emb L y)) ((coeffs y)) p _ _ x ht)

end
end AstraOdd

end
end
