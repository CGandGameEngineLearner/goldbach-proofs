import Mathlib

-- CM-013 · E005-CM-013 · ordered pairs on a plane curve

open Cardinal Algebra MvPolynomial
namespace CM013

theorem generic {m : ℕ} {K F L : Type} [Field K] [Field F] [Field L]
    [CharZero K] [CharZero F] [CharZero L] [Algebra K L] [Algebra F L]
    [Algebra.IsAlgebraic ℚ K]
    [Algebra (MvPolynomial (Fin m) ℚ) F] [IsFractionRing (MvPolynomial (Fin m) ℚ) F] :
    AlgebraicIndependent K (fun i : Fin m =>
      algebraMap F L (algebraMap (MvPolynomial (Fin m) ℚ) F (X i))) := by
  have h := (algebraicIndependent_X (Fin m) ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ _ F) (IsFractionRing.injective _ F)
  exact (h.map' (f := IsScalarTower.toAlgHom ℚ F L) (algebraMap F L).injective).extendScalars K

variable {K A B : Type} [CommRing K] [IsDomain K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem faithful [IsDomain A] [IsDomain B] [FaithfulSMul K A] [FaithfulSMul K B] (f : A →ₐ[K] B) (hf : Function.Surjective f)
    (fin : trdeg K A < ℵ₀) (le : trdeg K A ≤ trdeg K B) : Function.Injective f := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K B
  choose x hx using fun i : s => hf i.val
  have eq : f ∘ x = Subtype.val := funext hx
  have hi : AlgebraicIndependent K x := AlgebraicIndependent.of_comp f (eq.symm ▸ hs.1)
  have hb : IsTranscendenceBasis K x :=
    hi.isTranscendenceBasis_of_trdeg_le fin (le.trans_eq hs.cardinalMk_eq_trdeg.symm)
  have := hb.isAlgebraic
  apply (injective_iff_map_eq_zero f).mpr
  intro a ha
  by_contra hn
  obtain ⟨r,hr,t,he⟩ := (Algebra.IsAlgebraic.isAlgebraic
    (R := adjoin K (Set.range x)) a).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hn)
  obtain ⟨p,hp⟩ := (show r.val ∈ (aeval x : MvPolynomial s K →ₐ[K] A).range by rw [aeval_range]; exact r.property)
  change aeval x p = r.val at hp
  have h0 : aeval (f ∘ x) p = 0 := by
    change aeval (fun i => f (x i)) p = 0
    rw [← comp_aeval_apply, hp]
    change f (algebraMap (adjoin K (Set.range x)) A r) = 0
    rw [he,map_mul,ha,zero_mul]
  rw [eq] at h0
  have ep := (algebraicIndependent_iff_injective_aeval.mp hs.1) (h0.trans (map_zero _).symm)
  apply hr
  apply Subtype.ext
  rw [← hp,ep,map_zero]
  rfl

theorem lower {L ι : Type} [Field L] [Algebra K L] [FaithfulSMul K L] (S : Subalgebra K L)
    {c : ι → L} (hi : AlgebraicIndependent K c) (h : ∀ i, IsAlgebraic S (c i)) :
    #ι ≤ trdeg K S := by
  let U := adjoin S (Set.range c)
  have hu : Algebra.IsAlgebraic S U := by
    rw [← Subalgebra.isAlgebraic_iff, isAlgebraic_adjoin_iff]
    rintro _ ⟨i,rfl⟩
    exact h i
  let d : ι → U := fun i => ⟨c i, subset_adjoin (Set.mem_range_self i)⟩
  have hd : AlgebraicIndependent K d :=
    AlgebraicIndependent.of_comp (U.val.restrictScalars K) hi
  have : FaithfulSMul S U := (faithfulSMul_iff_algebraMap_injective S U).mpr (by
    intro a b h
    exact Subtype.ext (congrArg (fun t : U => (t : L)) h))
  have e := trdeg_add_eq K S (A := U)
  rw [trdeg_eq_zero (R := S) (A := U), add_zero] at e
  exact hd.cardinalMk_le_trdeg.trans_eq e.symm

theorem bound [IsDomain A] [IsDomain B] [Algebra A B] [FaithfulSMul A B] {m : ℕ}
    (f : MvPolynomial (Fin (m+1)) A →ₐ[A] B) (hf : Function.Surjective f)
    (hn : ¬Function.Injective f) : trdeg A B ≤ (m : Cardinal) := by
  by_contra! h
  apply hn
  have e : trdeg A (MvPolynomial (Fin (m+1)) A) = (m : Cardinal) + 1 := by simp
  apply faithful f hf
  · rw [e, ← Nat.cast_succ]
    exact natCast_lt_aleph0
  rw [e]
  exact natCast_add_one_le_iff.mpr h
end CM013

namespace CM013
theorem rigid {K T L ι J : Type} [Field K] [CommRing T] [IsDomain T] [Algebra K T]
    [Field L] [Algebra K L] [Finite J]
    (g : MvPolynomial ι T →ₐ[K] L) (h : trdeg K T ≤ 2) (size : 2 + #ι = #J)
    {c : J → L} (hi : AlgebraicIndependent K c) (hc : ∀ i, IsAlgebraic g.range (c i)) :
    Function.Injective g ∧ trdeg K T = 2 := by
  have e := trdeg_add_eq K T (A := MvPolynomial ι T)
  rw [trdeg_of_isDomain, lift_id] at e
  have lo := lower g.range hi hc
  have up := trdeg_le_of_surjective g.rangeRestrict g.rangeRestrict_surjective
  have eq := calc
    trdeg K (MvPolynomial ι T) = trdeg K T + #ι := e.symm
    _ ≤ 2 + #ι := add_le_add_left h _
    _ = #J := size
  constructor
  · have fin := eq.trans_lt mk_lt_aleph0
    have inj := faithful g.rangeRestrict g.rangeRestrict_surjective fin (eq.trans lo)
    exact fun _ _ he => inj (Subtype.ext he)
  · have fin : #ι < ℵ₀ := (add_lt_aleph0_iff.mp (size.trans_lt mk_lt_aleph0)).2
    apply le_antisymm h
    have le := lo.trans up
    rw [← size, ← e] at le
    obtain ⟨n,en⟩ := lt_aleph0.mp fin
    obtain ⟨m,em⟩ := lt_aleph0.mp (h.trans_lt ofNat_lt_aleph0)
    rw [en,em] at le
    have l : 2+n ≤ m+n := by exact_mod_cast le
    rw [em]
    exact_mod_cast (Nat.le_of_add_le_add_right l)
end CM013

namespace CM013
open TensorProduct MvPolynomial
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem dense [IsAlgClosed K] {σ : Type} [Finite σ]
    (I : Ideal (MvPolynomial σ K)) [I.IsPrime] (a : MvPolynomial σ K ⧸ I) (ha : a ≠ 0) :
    ∃ f : (MvPolynomial σ K ⧸ I) →ₐ[K] K, f a ≠ 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  by_contra! h
  apply ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) I]
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  exact h (Ideal.Quotient.liftₐ I (aeval x) hx)

noncomputable def spec (f : A →ₐ[K] K) : A ⊗[K] B →ₐ[K] B :=
  Algebra.TensorProduct.lift ((Algebra.ofId K B).comp f) (AlgHom.id K B)
    (fun _ _ => Commute.all _ _)

theorem witness (x : A ⊗[K] B) (hx : x ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ f : A →ₐ[K] K, spec f x = 0 → f a = 0 := by
  let b := Module.Free.chooseBasis K A
  let c := Module.Free.chooseBasis K B
  by_contra! h
  apply hx
  apply (b.tensorProduct c).repr.injective
  ext ⟨i,j⟩
  let u : A ⊗[K] B →ₗ[K] A := (TensorProduct.rid K A).toLinearMap.comp
    ((c.coord j).lTensor A)
  have e : (b.tensorProduct c).repr x (i,j) = b.coord i (u x) := by
    clear hx h
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
    | tmul a d => simp [u, Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.coord_apply]
  have hu : u x = 0 := by
    by_contra hn
    obtain ⟨f,hf,hnf⟩ := h _ hn
    apply hnf
    have eq : f (u x) = c.coord j (spec f x) := by
      clear hx h e hn hf hnf
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul a d =>
        simp [spec,u,← Algebra.smul_def]
        exact mul_comm _ _
    rw [eq,hf,map_zero]
  rw [e,hu,map_zero,map_zero]
  rfl

theorem product [IsDomain A] [IsDomain B]
    (hd : ∀ a : A, a ≠ 0 → ∃ f : A →ₐ[K] K, f a ≠ 0) :
    IsDomain (A ⊗[K] B) := by
  have : NoZeroDivisors (A ⊗[K] B) := by
    constructor
    intro x y he
    by_contra! hn
    obtain ⟨a,ha,ea⟩ := witness x hn.1
    obtain ⟨b,hb,eb⟩ := witness y hn.2
    obtain ⟨f,hf⟩ := hd _ (mul_ne_zero ha hb)
    apply hf
    rw [map_mul]
    have h := congrArg (spec f : A ⊗[K] B →ₐ[K] B) he
    rw [map_mul,map_zero] at h
    exact mul_eq_zero.mpr ((mul_eq_zero.mp h).imp (ea f) (eb f))
  exact NoZeroDivisors.to_isDomain _
end CM013

namespace CM013
open Algebra TensorProduct MvPolynomial
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [IsDomain A]
theorem dimension [IsDomain (A ⊗[K] A)] (q : MvPolynomial (Fin 2) K →ₐ[K] A)
    (hq : Function.Surjective q) (hn : ¬ Function.Injective q) :
    trdeg K (A ⊗[K] A) ≤ 2 := by
  have : FaithfulSMul A (A ⊗[K] A) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (Algebra.TensorProduct.includeLeft_injective (S := A) (algebraMap K A).injective)
  let r := (Algebra.TensorProduct.includeRight (A := A)).comp q
  let f : MvPolynomial (Fin 2) A →ₐ[A] A ⊗[K] A := aeval (r ∘ X)
  let g : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) A :=
    mapAlgHom (Algebra.ofId K A)
  have he : (f.restrictScalars K).comp g = r := by
    ext i
    simp [g,f,mapAlgHom_apply]
  have eq (p) : f (g p) = 1 ⊗ₜ[K] q p := DFunLike.congr_fun he p
  have hf : Function.Surjective f := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b,map_add _ _ _⟩
    | tmul a b =>
      obtain ⟨p,rfl⟩ := hq b
      refine ⟨C a * g p, ?_⟩
      rw [map_mul,eq,show f (C a) = a ⊗ₜ[K] (1 : A) from aeval_C _ _]
      simp
  have nf : ¬Function.Injective f := by
    intro inj
    apply hn
    intro x y h
    have hg : Function.Injective g := map_injective _ (algebraMap K A).injective
    apply hg
    apply inj
    rw [eq,eq,h]
  rw [← trdeg_add_eq K A]
  have h := add_le_add (bound (m := 1) q hq hn) (bound (m := 1) f hf nf)
  simpa [one_add_one_eq_two] using h
end CM013

namespace CM013
open Cardinal Algebra MvPolynomial
variable {K T L : Type} [Field K] [CommRing T] [Algebra K T] [Field L] [Algebra K L]
    {n : ℕ}

abbrev Ix (j : Fin n) := Bool × {i : Fin n // i ≠ j}
def row (b : Bool) (i : Fin n) : Fin (n+n) := if b then i.natAdd n else i.castAdd n

theorem rows (P : Fin (n+n) → Prop) (h : ∀ b i, P (row b i)) : ∀ k, P k :=
  Fin.addCases (h false) (h true)

theorem size (j : Fin n) : 2 + #(Ix j) = #(Fin (n+n)) := by
  have e : Fintype.card {i : Fin n // i ≠ j} = n - 1 := by
    simp
  simp only [Ix, mk_fintype, Fintype.card_prod, Fintype.card_bool,e,Fintype.card_fin]
  have h : 2 + 2 * (n - 1) = n + n := by have := j.isLt; omega
  exact_mod_cast h

noncomputable def chart (p : T →ₐ[K] L) (c : Fin (n+n) → L) (j : Fin n) :
    MvPolynomial (Ix j) T →ₐ[K] L := aevalTower p (fun a => c (row a.1 a.2.val))

noncomputable def varAt (j : Fin n) (b : Bool) (i : Fin n) : MvPolynomial (Ix j) T :=
  if h : i ≠ j then X (b,⟨i,h⟩) else 0

noncomputable def num (d : Fin n → T) (j : Fin n) (b : Bool) (i : Fin n) :
    MvPolynomial (Ix j) T :=
  if i = j then -∑ k ∈ Finset.univ.erase j, varAt j b k * C (d k)
  else varAt j b i * C (d j)

theorem solve (p : T →ₐ[K] L) (c : Fin (n+n) → L) (d : Fin n → T) (j : Fin n)
    (h : ∀ b, ∑ i, c (row b i) * p (d i) = 0) (b : Bool) (i : Fin n) :
    chart p c j (num d j b i) = c (row b i) * p (d j) := by
  by_cases hi : i = j
  · subst i
    rw [num, ite_eq_left rfl, map_neg,map_sum]
    have e := (Finset.add_sum_erase Finset.univ (fun k => c (row b k) * p (d k))
      (Finset.mem_univ j)).trans (h b)
    rw [eq_neg_of_add_eq_zero_left e]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp [varAt,(Finset.mem_erase.mp hk).1,chart]
  · simp [num,hi,varAt,chart]

theorem chartInj [IsDomain T] (p : T →ₐ[K] L) (c : Fin (n+n) → L) (d : Fin n → T)
    (j : Fin n) (hj : p (d j) ≠ 0) (h : ∀ b, ∑ i, c (row b i) * p (d i) = 0)
    (ht : trdeg K T ≤ 2) (hi : AlgebraicIndependent K c) :
    Function.Injective (chart p c j) ∧ trdeg K T = 2 := by
  apply rigid _ ht (size j) hi
  apply rows
  intro b i
  let S := (chart p c j).range
  have alg (z) : IsAlgebraic S (chart p c j z) :=
    isAlgebraic_algebraMap (R := S) ⟨_,z,rfl⟩
  have hd : IsAlgebraic S (p (d j)) := by simpa [chart] using alg (C (d j))
  have hn := alg (num d j b i)
  rw [solve p c d j h] at hn
  simpa [mul_assoc,hj] using hn.mul hd.inv
end CM013

namespace CM013
open Algebra MvPolynomial
variable {K T L : Type} [Field K] [CommRing T] [Algebra K T] [Field L] [Algebra K L]
    {n : ℕ}

theorem common [IsDomain T] (p q : T →ₐ[K] L) (c : Fin (n+n) → L) (d : Fin n → T)
    (hp : ∃ j, p (d j) ≠ 0) (hq : ∃ j, q (d j) ≠ 0)
    (ep : ∀ b, ∑ i, c (row b i) * p (d i) = 0)
    (eq : ∀ b, ∑ i, c (row b i) * q (d i) = 0)
    (ht : trdeg K T ≤ 2) (hi : AlgebraicIndependent K c) :
    ∃ (E : Type) (_ : Field E) (f g : E →+* L),
      (∀ x, ∃ z, f z = p x ∧ g z = q x) ∧ (∀ k, ∃ z, f z = c k ∧ g z = c k) := by
  obtain ⟨j,hj⟩ := hp
  obtain ⟨k,hk⟩ := hq
  have ip := (chartInj p c d j hj ep ht hi).1
  have iq' := (chartInj q c d k hk eq ht hi).1
  have hqj : q (d j) ≠ 0 := by
    intro he
    have ez : chart q c k (C (d j)) = chart q c k 0 := by simp [chart,he]
    have e := congrArg (chart p c k) (iq' ez)
    exact hj (by simpa [chart] using e)
  have iq := (chartInj q c d j hqj eq ht hi).1
  let A := MvPolynomial (Ix j) T
  let E := FractionRing A
  let f : E →+* L := IsFractionRing.lift (g := (chart p c j).toRingHom) ip
  let g : E →+* L := IsFractionRing.lift (g := (chart q c j).toRingHom) iq
  let u := algebraMap A E
  have ef (a : A) : f (u a) = chart p c j a := IsFractionRing.lift_algebraMap _ _
  have eg (a : A) : g (u a) = chart q c j a := IsFractionRing.lift_algebraMap _ _
  refine ⟨E,inferInstance,f,g,fun x => ⟨u (C x), ?_, ?_⟩, ?_⟩
  · rw [ef]; exact aevalTower_C _ _ _
  · rw [eg]; exact aevalTower_C _ _ _
  apply rows
  intro b i
  refine ⟨u (num d j b i) / u (C (d j)), ?_, ?_⟩
  · rw [map_div₀,ef,ef,solve p c d j ep]
    simp [chart,hj]
  · rw [map_div₀,eg,eg,solve q c d j eq]
    simp [chart,hqj]
end CM013

-- E005-CM-008, c30cf9a, Orbit.lean lines 7–25.
namespace CM008
open MvPolynomial

theorem extend {F L A : Type*} [Field F] [Field L] [Algebra F L] [Normal F L]
    [CommRing A] [Algebra F A] (f g : A →ₐ[F] L)
    (h : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom) :
    ∃ σ : L ≃ₐ[F] L, ∀ a, σ (f a) = g a := by
  let E := Algebra.IsAlgebraic.toIntermediateField f.range
  let p : A →ₐ[F] E := f.rangeRestrict
  have hp : Function.Surjective p := f.rangeRestrict_surjective
  have hk : RingHom.ker p.toRingHom ≤ RingHom.ker g.toRingHom := by
    intro a ha
    apply h
    exact congrArg (fun x : E => (x : L)) (show p a = 0 from ha)
  let e := AlgHom.liftOfSurjective p hp g hk
  refine ⟨AlgEquiv.ofBijective (e.liftNormal L) (AlgHom.normal_bijective F L L _), fun a => ?_⟩
  change e.liftNormal L (algebraMap E L (p a)) = g a
  rw [e.liftNormal_commutes]
  exact AlgHom.liftOfSurjective_apply p hp g hk a
end CM008

namespace CM013
open MvPolynomial
variable {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Normal F L]
theorem sync (f g : E →+* L)
    (h : ∀ a : F, ∃ z, f z = algebraMap F L a ∧ g z = algebraMap F L a) :
    ∃ σ : L ≃ₐ[F] L, ∀ z, σ (f z) = g z := by
  let S : Subalgebra F (L × L) :=
    { (f.prod g).range.toSubsemiring with
      algebraMap_mem' := by
        intro a
        obtain ⟨z,hf,hg⟩ := h a
        exact ⟨z,Prod.ext hf hg⟩ }
  let p := (AlgHom.fst F L L).comp S.val
  let q := (AlgHom.snd F L L).comp S.val
  have ker : RingHom.ker p.toRingHom ≤ RingHom.ker q.toRingHom := by
    rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := (show ∃ z, (f.prod g) z = x from hx)
    change f z = 0 → g z = 0
    intro hz
    rw [f.injective (hz.trans (map_zero f).symm),map_zero]
  obtain ⟨σ,hs⟩ := CM008.extend p q ker
  exact ⟨σ,fun z => hs ⟨(f.prod g) z,z,rfl⟩⟩

theorem fixed {m : ℕ} [CharZero F] [CharZero L]
    [Algebra (MvPolynomial (Fin m) ℚ) F] [IsFractionRing (MvPolynomial (Fin m) ℚ) F]
    (f g : E →+* L)
    (h : ∀ i : Fin m, ∃ z, f z = algebraMap F L (algebraMap (MvPolynomial (Fin m) ℚ) F (X i)) ∧
          g z = algebraMap F L (algebraMap (MvPolynomial (Fin m) ℚ) F (X i))) :
    ∃ σ : L ≃ₐ[F] L, ∀ z, σ (f z) = g z := by
  apply sync
  let R := MvPolynomial (Fin m) ℚ
  let u := (algebraMap F L).comp (algebraMap R F)
  have e (p : R) : ∃ z, f z = u p ∧ g z = u p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : CharZero E := ⟨fun m n e => by
        have t := congrArg f e
        simpa using t⟩
      exact ⟨algebraMap ℚ E a,
        DFunLike.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ E)) (u.comp C)) a,
        DFunLike.congr_fun (RingHom.ext_rat (g.comp (algebraMap ℚ E)) (u.comp C)) a⟩
    | add a b ha hb =>
      obtain ⟨x,hx,hx'⟩ := ha
      obtain ⟨y,hy,hy'⟩ := hb
      exact ⟨x+y,by rw [map_add,hx,hy,map_add],by rw [map_add,hx',hy',map_add]⟩
    | mul_X a i ha =>
      obtain ⟨x,hx,hx'⟩ := ha
      obtain ⟨y,hy,hy'⟩ := h i
      exact ⟨x*y,by rw [map_mul,hx,hy,map_mul]; rfl,by rw [map_mul,hx',hy',map_mul]; rfl⟩
  intro a
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective R a
  obtain ⟨x,hx,hx'⟩ := e p
  obtain ⟨y,hy,hy'⟩ := e q
  exact ⟨x/y,by rw [map_div₀,hx,hy,map_div₀]; rfl,by rw [map_div₀,hx',hy',map_div₀]; rfl⟩
end CM013

namespace CM013
open Algebra MvPolynomial TensorProduct
variable {K F L A : Type} [Field K] [Field F] [Field L] [Algebra F L] [Normal F L]
    [CharZero F] [CharZero L] [Algebra K L] [CommRing A] [Algebra K A] {n : ℕ}

noncomputable abbrev coeff (F L : Type) [Field F] [Field L] [Algebra F L] (m : ℕ)
    [Algebra (MvPolynomial (Fin m) ℚ) F] (i : Fin m) :=
  algebraMap F L (algebraMap (MvPolynomial (Fin m) ℚ) F (X i))

def Cross (p q : A →ₐ[K] L) (D : A) (r : Fin n → A) (i : Fin n) :=
  p (r i) * q D - p D * q (r i)

def Conditions (p q : A →ₐ[K] L) (D : A) (r : Fin n → A) (c : Fin (n+n) → L) :=
  (∃ i, Cross p q D r i ≠ 0) ∧ ∀ b, ∑ i, c (row b i) * Cross p q D r i = 0

noncomputable def ev (p q : A →ₐ[K] L) : A ⊗[K] A →ₐ[K] L :=
  Algebra.TensorProduct.lift p q (fun _ _ => Commute.all _ _)

variable [Algebra (MvPolynomial (Fin (n+n)) ℚ) F]
    [IsFractionRing (MvPolynomial (Fin (n+n)) ℚ) F]

theorem surface [IsDomain (A ⊗[K] A)] (ht : trdeg K (A ⊗[K] A) ≤ 2)
    (p q u v : A →ₐ[K] L) (D : A) (r : Fin n → A)
    (hi : AlgebraicIndependent K (coeff F L (n+n)))
    (hp : Conditions p q D r (coeff F L (n+n))) (hu : Conditions u v D r (coeff F L (n+n))) :
    ∃ σ : L ≃ₐ[F] L, ∀ z, σ (p z) = u z ∧ σ (q z) = v z := by
  let d : Fin n → A ⊗[K] A := fun i => r i ⊗ₜ[K] D - D ⊗ₜ[K] r i
  have e (a b : A →ₐ[K] L) (i) : ev a b (d i) = Cross a b D r i := by
    simp [d,ev,Cross]
  obtain ⟨E,inst,f,g,hx,hc⟩ := common (ev p q) (ev u v) (coeff F L (n+n)) d
    (by simpa only [e] using hp.1) (by simpa only [e] using hu.1)
    (by simpa only [e] using hp.2) (by simpa only [e] using hu.2) ht hi
  obtain ⟨σ,hσ⟩ := fixed (F := F) (m := n+n) f g hc
  have hh (z) : σ (ev p q z) = ev u v z := by
    obtain ⟨w,hw,hw'⟩ := hx z
    rw [← hw,← hw',hσ]
  exact ⟨σ,fun z => ⟨by simpa [ev] using hh (z ⊗ₜ[K] (1 : A)),
    by simpa [ev] using hh ((1 : A) ⊗ₜ[K] z)⟩⟩

abbrev Plane (K : Type) [Field K] := MvPolynomial (Fin 2) K

theorem curve [IsAlgClosed K] (P D : Plane K) (r : Fin n → Plane K)
    (hir : Irreducible P) (p q u v : Plane K →ₐ[K] L)
    (ep : p P = 0) (eq : q P = 0) (eu : u P = 0) (ew : v P = 0)
    (hi : AlgebraicIndependent K (coeff F L (n+n)))
    (hp : Conditions p q D r (coeff F L (n+n))) (hu : Conditions u v D r (coeff F L (n+n))) :
    ∃ σ : L ≃ₐ[F] L, ∀ z, σ (p z) = u z ∧ σ (q z) = v z := by
  let I : Ideal (Plane K) := Ideal.span {P}
  have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hir.prime
  let B := Plane K ⧸ I
  let m := Ideal.Quotient.mkₐ K I
  have : IsDomain (B ⊗[K] B) := product (dense I)
  have ht := dimension m (Ideal.Quotient.mk_surjective (I := I)) (by
    intro h
    apply hir.ne_zero
    apply h
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton P)))
  let lift (a : Plane K →ₐ[K] L) (ha : a P = 0) : B →ₐ[K] L :=
    Ideal.Quotient.liftₐ I a (by
      intro x hx
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul,ha,zero_mul])
  obtain ⟨σ,hσ⟩ := surface ht (lift p ep) (lift q eq) (lift u eu) (lift v ew)
    (m D) (m ∘ r) hi hp hu
  exact ⟨σ,fun z => hσ (m z)⟩
end CM013

-- E005-CM-008, c30cf9a, Transfer.lean lines 7–29.
namespace CM008
open MvPolynomial Module
variable {K M : Type*} [Field K] [Field M] [Algebra K M]
    {σ : Type*} [Finite σ]

theorem openTest [IsAlgClosed K] (f : MvPolynomial σ K →ₐ[K] M)
    (D : MvPolynomial σ K) (hd : f D ≠ 0) (P : MvPolynomial σ K) :
    f P = 0 ↔ ∀ x ∈ zeroLocus K (RingHom.ker f.toRingHom), aeval x D ≠ 0 → aeval x P = 0 := by
  constructor
  · exact fun hp x hx _ => hx P hp
  intro h
  have ht : D * P ∈ vanishingIdeal K (zeroLocus K (RingHom.ker f.toRingHom)) := by
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    rw [map_mul]
    by_cases hD : aeval x D = 0
    · rw [hD, zero_mul]
    · rw [h x hx hD, mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical] at ht
  obtain ⟨k, hk⟩ := ht
  change f ((D * P) ^ k) = 0 at hk
  rw [map_pow, map_mul] at hk
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero hk)).resolve_left hd
end CM008

namespace CM013
open MvPolynomial
abbrev ZP := MvPolynomial (Fin 2) ℤ
noncomputable def base (K : Type) [Field K] (p : ZP) : Plane K :=
  MvPolynomial.map (Int.castRingHom K) p
noncomputable def atPoint {L : Type} [Field L] (p : ZP) (x : L × L) : L :=
  aeval ![x.1,x.2] p
noncomputable def pt (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]
    (x : L × L) : Plane K →ₐ[K] L := aeval ![x.1,x.2]

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
theorem evaluate (x : L × L) (p : ZP) : pt K x (base K p) = atPoint p x := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pt,base,atPoint]
  | add p q hp hq => simp only [pt,base,atPoint,map_add] at *
                     rw [hp,hq]
  | mul_X p i hp => simp only [pt,base,atPoint,map_mul,map_X,aeval_X] at *
                    rw [hp]

theorem transfer [IsAlgClosed K] (P D r : ZP) (i : Fin 2)
    (h : ∀ x : K × K, atPoint P x = 0 → atPoint D x ≠ 0 →
      atPoint r x / atPoint D x = ![x.1,x.2] i)
    (a : L × L) (ha : atPoint P a = 0) (hd : atPoint D a ≠ 0) :
    atPoint r a / atPoint D a = ![a.1,a.2] i := by
  have en : pt K a (base K D) ≠ 0 := by rwa [evaluate]
  have ep : pt K a (base K P) = 0 := by rwa [evaluate]
  apply (div_eq_iff hd).mpr
  have e : pt K a (base K r - X i * base K D) = 0 := by
    apply (CM008.openTest _ _ en _).mpr
    intro x hx hD
    have ex : ![x 0,x 1] = x := by funext k; fin_cases k <;> rfl
    have eval (p : ZP) : aeval x (base K p) = atPoint p (x 0,x 1) := by
      rw [← evaluate (K := K)]
      simp only [pt,ex]
    have eP := hx (base K P) ep
    rw [eval] at hD eP
    rw [map_sub,map_mul,aeval_X,eval,eval,sub_eq_zero]
    have t := (div_eq_iff hD).mp (h _ eP hD)
    simpa only [ex] using t
  rw [map_sub,map_mul,evaluate,evaluate,sub_eq_zero] at e
  simpa only [pt,aeval_X] using e

theorem conditions (P D : ZP) (r : Fin n → ZP) (c : Fin (n+n) → L)
    (sep : ∀ k : Fin 2, ∃ i, ∀ x : L × L, atPoint P x = 0 → atPoint D x ≠ 0 →
      atPoint (r i) x / atPoint D x = ![x.1,x.2] k)
    (a b : L × L) (ha : atPoint P a = 0) (da : atPoint D a ≠ 0)
    (hb : atPoint P b = 0) (db : atPoint D b ≠ 0) (ne : a ≠ b)
    (h : ∀ u, ∑ i, c (row u i) * (atPoint (r i) a / atPoint D a) =
      ∑ i, c (row u i) * (atPoint (r i) b / atPoint D b)) :
    Conditions (pt K a) (pt K b) (base K D) (base K ∘ r) c := by
  let t (i) (x : L × L) := atPoint (r i) x / atPoint D x
  have e (i) : Cross (pt K a) (pt K b) (base K D) (base K ∘ r) i =
      (t i a - t i b) * (atPoint D a * atPoint D b) := by
    simp only [Cross,Function.comp_apply,evaluate,t]
    field_simp
  constructor
  · by_contra! hn
    apply ne
    have eq (k : Fin 2) : ![a.1,a.2] k = ![b.1,b.2] k := by
      obtain ⟨i,hi⟩ := sep k
      rw [← hi a ha da,← hi b hb db]
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((e i).symm.trans (hn i))).resolve_right
        (mul_ne_zero da db))
    exact Prod.ext (eq 0) (eq 1)
  · intro u
    simp only [e,← mul_assoc,← Finset.sum_mul,mul_sub,Finset.sum_sub_distrib,t,h u,
      sub_self,zero_mul]
end CM013

open CM013
set_option synthInstance.maxSize 2048 in
theorem Conjectures.CenterManuscripts.ModelOrderedPairOrbit : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let K := AlgebraicClosure ℚ; let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); ∀ l, absq l → let n := (poly l).totalDegree; let A := List (ℤ × ℕ × ℕ); ∀ (D : A) (r : Fin n → A), let V := {u : K × K | ev l u = 0 ∧ ev D u ≠ 0}; let s := fun (i : Fin n) (u : V) => ev (r i) u.val / ev D u.val; (V.Nonempty ∧ (∃ i : Fin n, ∀ u : V, s i u = 1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.2)) → let m := n + n; let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; let L := AlgebraicClosure F; let evalL := fun (a : A) (u : L × L) => MvPolynomial.aeval ![u.1,u.2] (poly a); let Y := {u : L × L | evalL l u = 0 ∧ evalL D u ≠ 0}; let t := fun (i : Fin n) (u : L × L) => evalL (r i) u / evalL D u; let c := fun j : Fin m => algebraMap F L (algebraMap R F (MvPolynomial.X j)); let f := fun u : L × L => (∑ i : Fin n, c (Fin.castAdd n i) * t i u, ∑ i : Fin n, c (Fin.natAdd n i) * t i u); let hit := fun a b => a ∈ Y ∧ b ∈ Y ∧ a ≠ b ∧ f a = f b; ∀ a b v w, hit a b → hit v w → ∃ σ : L ≃ₐ[F] L, (σ a.1, σ a.2) = v ∧ (σ b.1, σ b.2) = w) := by
  classical
  intro poly _Z absq K evK l hir n A D r V s hs m R F L evalL Y t c f hit a b v w hab hvw
  let : Algebra K L := (IsAlgClosed.lift : K →ₐ[ℚ] L).toRingHom.toAlgebra
  let P := poly l
  let B := poly D
  let rr : Fin n → ZP := poly ∘ r
  have sep : ∀ k : Fin 2, ∃ i, ∀ x : L × L, atPoint P x = 0 → atPoint B x ≠ 0 →
      atPoint (rr i) x / atPoint B x = ![x.1,x.2] k := by
    intro k
    have h : ∃ i, ∀ u : V, s i u = ![u.val.1,u.val.2] k := by
      fin_cases k
      · exact hs.2.2.1
      · exact hs.2.2.2
    obtain ⟨i,hi⟩ := h
    exact ⟨i,transfer (K := K) P B (rr i) k (fun x hx hd => hi ⟨x,hx,hd⟩)⟩
  have ee (i : A) (x : L × L) : evalL i x = atPoint (poly i) x := by
    unfold evalL atPoint
    congr 2 <;> exact Subsingleton.elim _ _
  have cond (x y : L × L) (h : hit x y) :
      Conditions (pt K x) (pt K y) (base K B) (base K ∘ rr) c := by
    refine conditions P B rr c sep x y ((ee l x).symm.trans h.1.1)
      (by rw [show B = poly D from rfl, ← ee]; exact h.1.2)
      ((ee l y).symm.trans h.2.1.1)
      (by rw [show B = poly D from rfl, ← ee]; exact h.2.1.2) h.2.2.1 ?_
    intro u
    simp only [rr,Function.comp_apply,B,← ee]
    cases u
    · exact congrArg Prod.fst h.2.2.2
    · exact congrArg Prod.snd h.2.2.2
  have hi : AlgebraicIndependent K c := generic (K := K) (F := F) (L := L) (m := m)
  have root (x : L × L) (hx : x ∈ Y) : pt K x (base K P) = 0 := by
    rw [evaluate]
    exact (ee l x).symm.trans hx.1
  obtain ⟨σ,hσ⟩ := curve (F := F) (base K P) (base K B) (base K ∘ rr) hir
    (pt K a) (pt K b) (pt K v) (pt K w)
    (root a hab.1) (root b hab.2.1) (root v hvw.1) (root w hvw.2.1)
    hi (cond a b hab) (cond v w hvw)
  have act (i : Fin 2) :
      σ (![a.1,a.2] i) = ![v.1,v.2] i ∧ σ (![b.1,b.2] i) = ![w.1,w.2] i := by
    simpa only [pt,MvPolynomial.aeval_X] using hσ (MvPolynomial.X i)
  exact ⟨σ, Prod.ext (act 0).1 (act 1).1, Prod.ext (act 0).2 (act 1).2⟩
