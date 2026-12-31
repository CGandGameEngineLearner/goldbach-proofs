import Mathlib
import Conjectures.ArxivProblems.PaleyDensitySpectrum
import Conjectures.ArxivProblems.GeneralizedPaleyStability

/-!
# Simultaneous power classes on the base line

The general multiplication determinant and the auxiliary-polynomial
estimate are given first. Each prescribed tuple then gives an upper
bound with the same main term. Summing the other upper bounds gives
the reverse inequality. Singletons and pairs control a second moment.
-/

noncomputable section

namespace PowerLimit

namespace Kummer

open Polynomial Finset

variable {ι : Type*} {a : ℕ}

section Roots

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Radicals with nonzero radicands in exponent prime to the characteristic
can be taken in a single Galois extension. -/
lemma root (c : F) (hc : c ≠ 0) (ha : (a:F) ≠ 0) :
    ∃ w : separableClosure F (AlgebraicClosure F),
      w^a = algebraMap F _ c := by
  have hpos : 0 < a := Nat.pos_of_ne_zero (fun h => ha (by rw [h,Nat.cast_zero]))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) c) hpos
  have he : aeval z (X^a-C c) = 0 := by
    simp only [map_sub,map_pow,aeval_X,aeval_C,hz,sub_self]
  have hsep : IsSeparable F z :=
    (separable_X_pow_sub_C c ha hc).of_dvd (minpoly.dvd F z he)
  exact ⟨⟨z,mem_separableClosure_iff.mpr hsep⟩,Subtype.ext hz⟩

variable [NeZero a]

lemma ratios {w : L} {ζ : F} (hζ : IsPrimitiveRoot ζ a)
    (hw : w ≠ 0) (h : w^a ∈ Set.range (algebraMap F L)) (σ : L ≃ₐ[F] L) :
    ∃ u : F, σ w = algebraMap F L u * w := by
  obtain ⟨c,hc⟩ := h
  have ht : (σ w/w)^a = 1 := by
    rw [div_pow,← map_pow,← hc,σ.commutes,hc,div_self (pow_ne_zero _ hw)]
  obtain ⟨i,_,hi⟩ := (hζ.map_of_injective (algebraMap F L).injective).eq_pow_of_pow_eq_one ht
  exact ⟨ζ^i,by rw [map_pow,hi,div_mul_cancel₀ _ hw]⟩

variable [IsGalois F L]

/-- Simultaneous eigenvectors have no scalar relation unless two of them
are proportional over the ground field. No finiteness of the extension
is required. -/
theorem independent {ζ : F} (hζ : IsPrimitiveRoot ζ a)
    (w : ι → L) (hw : ∀ i, w i ≠ 0)
    (hr : ∀ i, w i ^ a ∈ Set.range (algebraMap F L))
    (hp : ∀ i j, w i / w j ∈ Set.range (algebraMap F L) → i = j)
    (s : Finset ι) (c : ι → F)
    (hz : ∑ i ∈ s, algebraMap F L (c i) * w i = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c
  case _ =>
    rename_i s ih
    intro i hi
    by_contra hn
    have hex : ∃ j ∈ s, j ≠ i := by
      by_contra! h
      rw [sum_eq_single_of_mem i hi (fun j hj hji => False.elim (hji (h j hj)))] at hz
      exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hn) (hw i) hz
    obtain ⟨j,hj,hij⟩ := hex
    apply hij
    symm
    apply hp
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    choose r hr' using fun k => ratios hζ (hw k) (hr k) σ
    let d := fun k => c k * (r k - r j)
    have hdz : ∑ k ∈ s.erase j, algebraMap F L (d k) * w k = 0 := by
      rw [sum_erase_eq_sub hj,show d j = 0 by simp [d],map_zero,zero_mul,sub_zero]
      calc
        _ = σ (∑ k ∈ s, algebraMap F L (c k) * w k) -
            algebraMap F L (r j) * (∑ k ∈ s, algebraMap F L (c k) * w k) := by
          rw [map_sum,mul_sum,← sum_sub_distrib]
          apply sum_congr rfl
          intro k _
          rw [map_mul σ,σ.commutes,hr']
          simp only [d,map_mul,map_sub]
          ring
        _ = 0 := by rw [hz,map_zero,mul_zero,sub_zero]
    have he := ih _ (erase_ssubset hj) d hdz i (mem_erase.mpr ⟨Ne.symm hij,hi⟩)
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
    have hu : algebraMap F L (r j) ≠ 0 := fun h => hw j (σ.injective
      (by rw [map_zero,hr',h,zero_mul]))
    rw [map_div₀,hr',hr',heq,mul_div_mul_left _ _ hu]

end Roots

end Kummer
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Kummer

open Polynomial Finset

variable {ι : Type*} {a : ℕ}

section Matrix

variable {R T : Type*} [CommRing R] [CommRing T] [Fintype ι]

abbrev Dig (ι : Type*) (a : ℕ) := ι → Fin a

def mon (z : ι → R) (b : Dig ι a) : R := ∏ i, z i ^ (b i).val

lemma mon_map (f : R →+* T) (z : ι → R) (b : Dig ι a) :
    f (mon z b) = mon (f ∘ z) b := by
  simp only [mon,map_prod,map_pow,Function.comp_apply]

lemma mon_pow (z : ι → R) (b : Dig ι a) (n : ℕ) :
    (mon z b)^n = mon (fun i => z i ^ n) b := by
  unfold mon
  rw [← prod_pow]
  exact prod_congr rfl (fun i _ => by rw [← pow_mul,← pow_mul,mul_comm])

lemma mon_mul (z w : ι → R) (b : Dig ι a) : mon (z*w) b = mon z b * mon w b := by
  simp only [mon,Pi.mul_apply,mul_pow,prod_mul_distrib]

variable [NeZero a]

def carry (z : ι → R) (b c : Dig ι a) :=
  ∏ i, if a ≤ (b i).val + (c i).val then z i else 1

def matrixOf (z : ι → R) (U : Dig ι a → R) : Matrix (Dig ι a) (Dig ι a) R :=
  Matrix.of fun i j => U (j-i) * carry z (j-i) i

omit [NeZero a] in
lemma carry_rule (f : R →+* T) (z : ι → R) (w : ι → T)
    (hw : ∀ i, w i^a = f (z i)) (b c : Dig ι a) :
    f (carry z b c) * mon w (b+c) = mon w b * mon w c := by
  unfold carry mon
  rw [map_prod,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Pi.add_apply,Fin.val_add_eq_ite,← pow_add]
  split
  next h =>
    rw [← hw,← pow_add,Nat.add_sub_of_le h]
  rw [map_one,one_mul]

/-- Evaluation at a tuple of roots turns the reduction matrix into
multiplication by the corresponding character sum. -/
theorem eigen [DecidableEq ι] (f : R →+* T) (z : ι → R) (w : ι → T)
    (hw : ∀ i, w i^a = f (z i)) (U : Dig ι a → R) :
    ((matrixOf z U).map f).mulVec (mon w) =
      (∑ b, f (U b)*mon w b) • mon w := by
  funext i
  simp only [Matrix.mulVec,dotProduct]
  rw [← Equiv.sum_comp (Equiv.addRight i),
    Pi.smul_apply,smul_eq_mul,sum_mul]
  refine sum_congr rfl ?_
  intro b _
  simp only [Equiv.coe_addRight,Matrix.map_apply,matrixOf, Matrix.of_apply,add_sub_cancel_right,
    map_mul]
  rw [mul_assoc,carry_rule f z w hw,mul_assoc]

theorem determinant_vanishes [IsDomain T] [DecidableEq ι]
    (f : R →+* T) (z : ι → R) (w : ι → T)
    (hw : ∀ i, w i^a = f (z i)) (U : Dig ι a → R)
    (h : ∑ b, f (U b)*mon w b = 0) :
    f (matrixOf z U).det = 0 := by
  rw [RingHom.map_det,← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨mon w,?_,by
    change ((matrixOf z U).map f).mulVec (mon w) = 0
    rw [eigen f z w hw,h,zero_smul]⟩
  intro hz
  have hh := congrFun hz 0
  simp [mon] at hh

theorem determinant_nonzero [IsDomain R] [IsDomain T] [DecidableEq ι]
    (f : R →+* T) (z : ι → R) (w : ι → T)
    (hw : ∀ i, w i^a = f (z i))
    (hi : ∀ V : Dig ι a → R, V ≠ 0 → ∑ b, f (V b)*mon w b ≠ 0)
    (U : Dig ι a → R) (hu : U ≠ 0) : (matrixOf z U).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    ((Matrix.det_transpose _).trans hz)
  rw [Matrix.mulVec_transpose] at hker
  have hh : Matrix.vecMul (f ∘ v) ((matrixOf z U).map f) = 0 := by
    funext i
    have := congrArg f (congrFun hker i)
    simpa only [Matrix.vecMul_apply,dotProduct,Matrix.col,Matrix.transpose_apply,Function.comp_apply,Matrix.map_apply,
      map_sum,map_mul,Pi.zero_apply,map_zero] using this
  apply mul_ne_zero (hi U hu) (hi v hv)
  change (∑ b, f (U b)*mon w b) • ((f ∘ v) ⬝ᵥ mon w) = 0
  rw [← dotProduct_smul,← eigen f z w hw,Matrix.dotProduct_mulVec,hh,zero_dotProduct]

end Matrix

end Kummer
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Kummer

open Polynomial Finset

variable {ι : Type*} {a : ℕ}

variable {R : Type*} [CommRing R] [IsDomain R] [Fintype ι]
  {z : ι → R[X]} {r : ι → R}

lemma ord_pow {P : R[X]} (hP : P ≠ 0) (x : R) (n : ℕ) :
    (P^n).rootMultiplicity x = n * P.rootMultiplicity x := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    exact rootMultiplicity_eq_zero (by rw [IsRoot.def,eval_one];exact one_ne_zero)
  | succ n ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hP) hP),ih,add_mul,one_mul]

lemma mon_ne_zero {T : Type*} [CommRing T] [IsDomain T]
    {w : ι → T} (hw : ∀ i, w i ≠ 0) (b : Dig ι a) : mon w b ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hw i))

/-- Each radicand has an exclusive simple zero. -/
structure Exclusive (z : ι → R[X]) (r : ι → R) : Prop where
  nonzero : ∀ i, z i ≠ 0
  simple : ∀ i, (z i).rootMultiplicity (r i) = 1
  other : ∀ i j, j ≠ i → (z j).eval (r i) ≠ 0

namespace Exclusive
variable (H : Exclusive z r)
include H

theorem ord (i : ι) (b : Dig ι a) :
    (mon z b).rootMultiplicity (r i) = (b i).val := by
  classical
  let Q := ∏ j ∈ univ.erase i, z j ^ (b j).val
  have hn : Q ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (H.nonzero j))
  have hr : Q.rootMultiplicity (r i) = 0 := by
    apply rootMultiplicity_eq_zero
    rw [IsRoot.def,show Q = _ from rfl,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj
    rw [eval_pow]
    exact pow_ne_zero _ (H.other _ _ (mem_erase.mp hj).1)
  have he : mon z b = (z i) ^ (b i).val * Q :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  rw [he,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (H.nonzero i)) hn),
    ord_pow (H.nonzero i),H.simple,mul_one,hr,add_zero]

theorem residues {b c : Dig ι a} {U V : R[X]} (hu : U ≠ 0) (hv : V ≠ 0)
    (he : U^a * mon z b = V^a * mon z c) : b = c := by
  funext i
  apply Fin.ext
  have hh := congrArg (rootMultiplicity (r i)) he
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hu) (mon_ne_zero H.nonzero b)),
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hv) (mon_ne_zero H.nonzero c)),
    ord_pow hu,ord_pow hv,H.ord,H.ord] at hh
  have heq := congrArg (· % a) hh
  rw [Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt (b i).isLt,Nat.mod_eq_of_lt (c i).isLt] at heq
  exact heq

theorem separate {F L : Type*} [Field F] [Field L] [Algebra R[X] F]
    [IsFractionRing R[X] F] [Algebra F L]
    (w : ι → L) (hw : ∀ i, w i^a = algebraMap F L (algebraMap R[X] F (z i)))
    (b c : Dig ι a) (h : mon w b / mon w c ∈ Set.range (algebraMap F L)) :
    b = c := by
  let φ := (algebraMap F L).comp (algebraMap R[X] F)
  have hin : Function.Injective φ :=
    (algebraMap F L).injective.comp (IsFractionRing.injective R[X] F)
  have ht (x : Dig ι a) : mon w x ^ a = φ (mon z x) := by
    rw [mon_pow,mon_map]
    exact congrArg (fun u => mon u x) (funext hw)
  have hn (x : Dig ι a) : mon w x ≠ 0 := by
    by_cases ha : a = 0
    · have he : IsEmpty ι := ⟨fun i => by have := (x i).isLt;omega⟩
      simp [mon]
    intro he
    exact (map_ne_zero_iff _ hin).mpr (mon_ne_zero H.nonzero x)
      ((ht x).symm.trans (by rw [he,zero_pow ha]))
  obtain ⟨t,hq⟩ := h
  obtain ⟨U,V,hV,rfl⟩ := IsFractionRing.div_surjective R[X] t
  rw [map_div₀] at hq
  change φ U / φ V = _ at hq
  have hv := nonZeroDivisors.ne_zero hV
  have hv' := (map_ne_zero_iff _ hin).mpr hv
  have eq := (div_eq_div_iff hv' (hn c)).mp hq
  have hu : U ≠ 0 := by
    intro e
    rw [e,map_zero,zero_mul] at eq
    exact mul_ne_zero (hn b) hv' eq.symm
  apply H.residues hv hu
  apply hin
  rw [map_mul,map_mul,map_pow,map_pow,← ht,← ht,← mul_pow,← mul_pow,mul_comm (φ V),← eq]

end Exclusive

end Kummer
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Kummer

open Polynomial Finset

variable {ι : Type*} {a : ℕ}

variable {R : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]
  {z : ι → R[X]} {r : ι → R} [NeZero a]

/-- A multiplication norm without constructing an iterated tower of
simple extensions. The mere existence of roots and Galois symmetry suffice. -/
theorem norm_ne (H : Exclusive z r) (ha : (a : R[X]) ≠ 0)
    {ζ : R[X]} (hζ : IsPrimitiveRoot ζ a)
    (U : Dig ι a → R[X]) (hU : U ≠ 0) : (matrixOf z U).det ≠ 0 := by
  let F := FractionRing R[X]
  let L := separableClosure F (AlgebraicClosure F)
  let f := algebraMap R[X] F
  let g := algebraMap F L
  have hin : Function.Injective f := IsFractionRing.injective _ _
  have hf : (a : F) ≠ 0 := by
    rw [← map_natCast f a]
    exact (map_ne_zero_iff f hin).mpr ha
  have hz (i) := (map_ne_zero_iff _ hin).mpr (H.nonzero i)
  choose w hw using fun i => root _ (hz i) hf
  have ht (b : Dig ι a) : mon w b ^ a = g (f (mon z b)) := by
    rw [mon_pow,mon_map,mon_map]
    exact congrArg (fun t => mon t b) (funext hw)
  have hn (b : Dig ι a) : mon w b ≠ 0 := by
    intro h
    exact (map_ne_zero_iff (g.comp f) (g.injective.comp hin : Function.Injective (g.comp f))).mpr
      (mon_ne_zero H.nonzero b) ((ht b).symm.trans (by rw [h,zero_pow (NeZero.ne _)]))
  apply determinant_nonzero (g.comp f) _ w hw _ U hU
  intro V hV h
  have hh := independent (hζ.map_of_injective hin) (mon w) hn
    (fun b => ⟨f (mon z b),(ht b).symm⟩) (H.separate w hw) univ (f ∘ V) h
  exact hV (funext fun i => hin ((hh i (mem_univ i)).trans (map_zero f).symm))

omit [IsDomain R] [NeZero a] in
theorem norm_degree (z : ι → R[X]) (U : Dig ι a → R[X])
    {t : ℕ} (hU : ∀ b, (U b).natDegree ≤ t) :
    (matrixOf z U).det.natDegree ≤ a^Fintype.card ι * (t + ∑ i, (z i).natDegree) := by
  have hc (b c : Dig ι a) : (carry z b c).natDegree ≤ ∑ i, (z i).natDegree := by
    apply (natDegree_prod_le ..).trans
    apply sum_le_sum
    intro i _
    split
    · exact le_rfl
    rw [natDegree_one]
    exact Nat.zero_le _
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  have hcard : (univ : Finset (Dig ι a)).card = a^Fintype.card ι := by
    simp [Dig]
  rw [← hcard,← smul_eq_mul,← sum_const]
  exact sum_le_sum (fun i _ => natDegree_mul_le.trans (Nat.add_le_add (hU _) (hc _ _)))

end Kummer
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Kummer

open Polynomial Finset

variable {ι : Type*} {a : ℕ}

section Base

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]

theorem Exclusive.lift {z : ι → R[X]} {r : ι → R} (H : Exclusive z r)
    (φ : R →+* S) (hi : Function.Injective φ) (B : ι → S) (hb : ∀ i, B i ≠ 0) :
    Exclusive (fun i => C (B i) * (z i).map φ) (φ ∘ r) := by
  classical
  constructor
  · exact fun i => mul_ne_zero ((map_ne_zero_iff C C_injective).mpr (hb i))
      ((map_ne_zero_iff (mapRingHom φ) (PaleyClass.mapPoly_injective hi)).mpr (H.nonzero i))
  · intro i
    obtain ⟨g,hg,ht⟩ := (z i).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (H.nonzero i) (r i)
    rw [H.simple,pow_one] at hg
    have hm : ¬ (g.map φ).IsRoot (φ (r i)) := by
      rw [IsRoot.def,eval_map_apply]
      exact (map_ne_zero_iff _ hi).mpr (mt dvd_iff_isRoot.mpr ht)
    have hn : g.map φ ≠ 0 := fun hz => hm (by rw [hz,IsRoot.def,eval_zero])
    rw [Function.comp_apply,rootMultiplicity_C_mul (hb i),hg,Polynomial.map_mul,
      Polynomial.map_sub,map_X,map_C,
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hn),rootMultiplicity_X_sub_C,
      ite_eq_left rfl,rootMultiplicity_eq_zero hm,add_zero]
  intro i j hj
  rw [Function.comp_apply,eval_mul,eval_C,eval_map_apply]
  exact mul_ne_zero (hb j) ((map_ne_zero_iff _ hi).mpr (H.other i j hj))

end Base

open Polynomial.Bivariate

variable {K : Type*} [Field K] {p m q c : ℕ}

/-- Outer variable maps to X, scalar variable to X^q. -/
def project (q : ℕ) : K[X][Y] →+* K[X] :=
  (evalRingHom (X^q)).comp swap.toRingEquiv.toRingHom

theorem project_Y (q : ℕ) : project q (Y : K[X][Y]) = X := by
  change (swap Y).eval (X^q) = X
  rw [swap_Y,eval_C]

theorem project_C (q : ℕ) (r : K) : project q (CC r) = C r := by
  change (swap (C (C r))).eval (X^q) = C r
  rw [swap_C_C,eval_C]

theorem project_X (q : ℕ) : project q (C X : K[X][Y]) = X^q := by
  change (swap (C X)).eval (X^q) = X^q
  rw [swap_X,eval_X]

theorem short {P : K[X][Y]} (hP : P ≠ 0) (h : P.natDegree < q) :
    project q P ≠ 0 := by
  intro hz
  have hv : Y-C (X^q) ∣ swap P := dvd_iff_isRoot.mpr hz
  have hh := natDegree_le_of_dvd (map_dvd swap hv) (by simpa using hP)
  rw [swap_swap_apply,map_sub,swap_Y,swap_C,Polynomial.map_pow,Polynomial.map_X,
    natDegree_sub_eq_right_of_natDegree_lt,natDegree_X_pow] at hh
  · exact h.not_ge hh
  rw [natDegree_C,natDegree_X_pow]
  exact lt_of_le_of_lt (Nat.zero_le _) h

variable [Fact p.Prime] [CharP K p]

lemma project_frob (hq : q = p^m) (f : K[X]) :
    project q (C (f.map (iterateFrobenius K p m))) = f^q := by
  have he : (project q).comp (C.comp (mapRingHom (iterateFrobenius K p m))) =
      iterateFrobenius K[X] p m := by
    ext1
    · apply RingHom.ext
      intro r
      change project q (C ((C r).map (iterateFrobenius K p m))) = iterateFrobenius K[X] p m (C r)
      rw [map_C,project_C,iterateFrobenius_def,iterateFrobenius_def,map_pow]
    change project q (C (X.map (iterateFrobenius K p m))) = _
    rw [map_X,project_X,iterateFrobenius_def,hq]
  exact (DFunLike.congr_fun he f).trans (by rw [iterateFrobenius_def,hq])

theorem project_split (hq : q = p^m) (f : K[X]) (hac : a*c = q+1) :
    (f^c)^a = project q (C (f.map (iterateFrobenius K p m)) * f.map C) := by
  have he : project q (f.map C) = f := by
    rw [← swap_C]
    change (swap (swap (C f))).eval (X^q) = f
    rw [swap_swap_apply,eval_C]
  rw [map_mul,he,project_frob hq,← pow_mul,mul_comm c,hac,pow_succ]

end Kummer
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Kummer

open Polynomial Finset

variable {ι : Type*} {a : ℕ}

open Polynomial.Bivariate

variable {K : Type*} [Field K] {p m q c t u v : ℕ} {f : ι → K[X]} {r : ι → K}
  [Fintype ι] [DecidableEq ι] [NeZero a] [Fact p.Prime] [CharP K p]

/-- Low width in one variable ensures independence after specializing
the high variable to a Frobenius power. -/
theorem avoid (H : Exclusive f r) {ζ : K} (hζ : IsPrimitiveRoot ζ a)
    (ha : (a : K) ≠ 0) (hq : q = p^m) (hac : a*c = q+1)
    (U : Dig ι a → K[X][Y]) (hu : U ≠ 0) (ht : ∀ b, (U b).natDegree ≤ t)
    (hs : a^Fintype.card ι * (t + ∑ i, (f i).natDegree) < q) :
    ∑ b, project q (U b) * (mon f b)^c ≠ 0 := by
  let g := fun i => (f i).map (iterateFrobenius K p m)
  let z := fun i => C (g i) * (f i).map C
  have hz : Exclusive z (C ∘ r) :=
    H.lift C C_injective g (fun i => Polynomial.map_ne_zero (H.nonzero i))
  have hd : (matrixOf z U).det.natDegree < q := by
    refine (norm_degree z U ht).trans_lt (lt_of_le_of_lt ?_ hs)
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left
    exact sum_le_sum fun i _ => (natDegree_C_mul_le ..).trans natDegree_map_le
  have hζ' : IsPrimitiveRoot (C (C ζ) : K[X][Y]) a :=
    (hζ.map_of_injective (C_injective (R := K))).map_of_injective C_injective
  have ha' : (a : K[X][Y]) ≠ 0 := by
    rw [← map_natCast C a,← map_natCast C a]
    exact (map_ne_zero_iff _ C_injective).mpr ((map_ne_zero_iff _ C_injective).mpr ha)
  have hn := short (norm_ne hz ha' hζ' U hu) hd
  intro hs'
  apply hn
  refine determinant_vanishes (project q) z (fun i => (f i)^c)
    (fun i => project_split hq (f i) hac) U ?_
  simpa only [mon_pow] using hs'

section Grid

variable {R : Type*} [CommRing R]

def pack (c : Fin u → R) : R[X] := ∑ i, C (c i) * X^i.val

lemma pack_coeff (c : Fin u → R) (i : Fin u) : (pack c).coeff i.val = c i := by
  simp only [pack,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,sum_ite_eq,mem_univ,ite_true]

lemma pack_deg (c : Fin u → R) : (pack c).natDegree ≤ u-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))

end Grid

abbrev Slots (ι : Type*) (a u v : ℕ) := Dig ι a × Fin u × Fin v

def term (f : ι → K[X]) (q c : ℕ) (x : Slots ι a u v) :=
  X^(q*x.2.2.val) * (X^x.2.1.val * (mon f x.1)^c)

/-- Independent shifts and full q-blocks. The number of whole blocks
is unrestricted. -/
theorem grid (H : Exclusive f r) {ζ : K} (hζ : IsPrimitiveRoot ζ a)
    (ha : (a : K) ≠ 0) (hq : q = p^m) (hac : a*c = q+1)
    (hs : a^Fintype.card ι * (u-1 + ∑ i, (f i).natDegree) < q)
    (A : Slots ι a u v → K) (hA : A ≠ 0) :
    ∑ x, C (A x) * term f q c x ≠ 0 := by
  let U := fun b => pack fun i => pack fun j => A (b,i,j)
  have hu : U ≠ 0 := by
    intro he
    apply hA
    funext x
    have h := congrArg (fun P : K[X][Y] => (P.coeff x.2.1.val).coeff x.2.2.val)
      (congrFun he x.1)
    simpa only [U,pack_coeff,Pi.zero_apply,coeff_zero] using h
  have heq := avoid H hζ ha hq hac U hu (fun _ => pack_deg _) hs
  refine ne_of_eq_of_ne ?_ heq
  simp only [Slots,Fintype.sum_prod_type,U,pack,map_sum,map_mul,map_pow,project_Y,
    project_X,project_C,sum_mul,term]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end Kummer
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Kummer

open Polynomial Finset

variable {ι : Type*} {a : ℕ}

open PaleyLimit.Character

variable {K : Type*} [Field K] {p m q c t u v : ℕ}


/- Adapted from the private linear system and Hasse divisibility arguments
in our PaleyDensitySpectrum. All columns now use a common multiple. -/
private theorem conditions {I : Type*} [Fintype I] {t l : ℕ}
    (A : I → Fin t → K[X]) (hd : ∀ i r, (A i r).natDegree < l)
    (hs : t * l < Fintype.card I) :
    ∃ c : I → K, c ≠ 0 ∧ ∀ r, ∑ i, C (c i) * A i r = 0 := by
  classical
  let L : (I → K) →ₗ[K] (Fin t → Fin l → K) :=
    { toFun := fun c r j => ∑ i, c i * (A i r).coeff j
      map_add' := by
        intro c d
        funext r j
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := by
        intro a c
        funext r j
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum, mul_assoc] }
  have hl : Module.finrank K (Fin t → Fin l → K) < Module.finrank K (I → K) := by
    simpa [Module.finrank_pi, Module.finrank_pi_fintype] using hs
  obtain ⟨c,hc,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hl)
  refine ⟨c,hn,fun r => ?_⟩
  ext j
  rw [finsetSum_coeff, coeff_zero]
  simp only [coeff_C_mul]
  by_cases hj : j < l
  · exact congrFun (congrFun (LinearMap.mem_ker.mp hc) r) ⟨j,hj⟩
  exact sum_eq_zero fun i _ => by rw [coeff_eq_zero_of_natDegree_lt
    ((hd i r).trans_le (le_of_not_gt hj)), mul_zero]

private theorem clear_power (f g : K[X]) (n r : ℕ) :
    f^n ∣ f^r * hasseDeriv r (g*f^n) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, hasseDeriv_mul, mul_sum]
    apply dvd_sum
    rintro ⟨i,j⟩ hij
    have h : i+j = r := by simpa using hij
    subst r
    change f^n * f ∣ f^(i+j) * (hasseDeriv i (g*f^n) * hasseDeriv j f)
    rw [pow_add, mul_mul_mul_comm]
    apply mul_dvd_mul (ih i)
    cases j with
    | zero => simp [hasseDeriv_zero]
    | succ j => exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) _


lemma cleared (f g : K[X]) (hf : f ≠ 0) (hd : f ∣ g) (n i r : ℕ) :
    ∃ G : K[X], g^r * hasseDeriv r (X^i*f^n) = f^n * G ∧
      G.natDegree ≤ i+r*g.natDegree := by
  obtain ⟨G,hG⟩ := (clear_power f (X^i) n r).trans
    (mul_dvd_mul_right (pow_dvd_pow_of_dvd hd r) _)
  refine ⟨G,hG,?_⟩
  by_cases h : G = 0
  · simp [h]
  have hdeg := calc
    (f^n * G).natDegree = (g^r * hasseDeriv r (X^i*f^n)).natDegree := by rw [hG]
    _ ≤ (g^r).natDegree + ((X^i).natDegree + (f^n).natDegree) :=
        natDegree_mul_le.trans (Nat.add_le_add_left
          ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le ..).trans natDegree_mul_le)) _)
  rw [natDegree_mul (pow_ne_zero _ hf) h] at hdeg
  simp only [natDegree_pow,natDegree_X,mul_one] at hdeg
  omega

lemma stationary [Fact p.Prime] [CharP K p] (hq : q = p^m)
    {x : K} (hx : x^q = x) (j : ℕ) {r : ℕ} (hr : r < q) (g : K[X]) :
    eval x (hasseDeriv r (X^(q*j) * g)) = x^j * eval x (hasseDeriv r g) := by
  have hz : (X-C x)^q ∣ X^(q*j) * g - C (x^j) * g := by
    rw [← sub_mul,pow_mul,map_pow,show (X-C x)^q = X^q-C x by
      rw [show (X-C x)^q = X^q-C (x^q) by rw [hq, sub_pow_char_pow, map_pow],hx]]
    exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow _ _ _) _
  rw [same_jet hr hz,hasse_scalar,eval_mul,eval_C]

variable [Fintype ι]

def full (a : ℕ) (f : ι → K[X]) := ∏ i, f i^a

lemma mon_dvd (f : ι → K[X]) (b : Dig ι a) : mon f b ∣ full a f :=
  prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow _ (b i).isLt.le)

lemma full_bound (a : ℕ) (f : ι → K[X]) :
    (full a f).natDegree ≤ a * ∑ i, (f i).natDegree := by
  apply (natDegree_prod_le ..).trans
  simp only [natDegree_pow,mul_sum]
  exact le_rfl

lemma mon_bound (f : ι → K[X]) (b : Dig ι a) :
    (mon f b).natDegree ≤ a * ∑ i, (f i).natDegree := by
  apply (natDegree_prod_le ..).trans
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [natDegree_pow];exact Nat.mul_le_mul_right _ (b i).isLt.le

lemma mon_at (x : K) (f : ι → K[X]) (b : Dig ι a) :
    (mon f b).eval x = mon (fun i => (f i).eval x) b := mon_map (evalRingHom x) f b

lemma degree (A : Slots ι a u v → K) [DecidableEq ι]
    {f : ι → K[X]} {M : ℕ} (hM : a * ∑ i, (f i).natDegree ≤ M) :
    (∑ i, C (A i) * term f q c i).natDegree ≤ u+q*(v-1)+c*M := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  unfold term
  apply (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) natDegree_mul_le)).trans
  simp only [natDegree_pow,natDegree_X,mul_one]
  have hv := Nat.mul_le_mul_left q (show i.2.2.val ≤ v-1 by omega)
  have hw := Nat.mul_le_mul_left c ((mon_bound f i.1).trans hM)
  omega

end Kummer
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Kummer

open Polynomial Finset

variable {ι : Type*} {a : ℕ}

open PaleyLimit.Character

variable {K : Type*} [Field K] {p m q c t u v : ℕ}

variable [Fintype ι] [DecidableEq ι] [NeZero a] [Fact p.Prime] [CharP K p]
  {f A : ι → K[X]} {r : ι → K} {M : ℕ} {ζ : K}

/-- Simultaneous Stepanov bound. The exponent a need not be prime, and
the prescribed values may depend polynomially on the point. -/
theorem auxiliary (H : Exclusive f r) (hζ : IsPrimitiveRoot ζ a)
    (ha : (a : K) ≠ 0) (hq : q = p^m) (hac : a*c = q+1)
    (hM : a * ∑ i, (f i).natDegree ≤ M) (hA : a * ∑ i, (A i).natDegree ≤ M)
    (hs : a^Fintype.card ι * (u-1 + M) < q) (ht : t ≤ q)
    (hd : t*(u+v+t*M+M) < a^Fintype.card ι*(u*v))
    {T : Finset K} (hT : ∀ x ∈ T, x^q = x ∧
      ∀ i, eval x (f i) ≠ 0 ∧ (eval x (f i))^c = eval x (A i)) :
    T.card*t ≤ u+q*(v-1)+c*M := by
  let g := full a f
  have hg : g.natDegree ≤ M := (full_bound a f).trans hM
  have hu : ∑ i, (f i).natDegree ≤ M := (Nat.le_mul_of_pos_left _ (NeZero.pos a)).trans hM
  choose G hG hdeg using fun (i : Slots ι a u v) (d : Fin t) =>
    cleared _ g (mon_ne_zero H.nonzero i.1) (mon_dvd f i.1) c i.2.1.val d.val
  let P := fun (i : Slots ι a u v) (d : Fin t) =>
    mon A i.1 * (X^i.2.2.val * G i d)
  have hP (i : Slots ι a u v) (d : Fin t) : (P i d).natDegree < u+v+t*M+M := by
    apply lt_of_le_of_lt (natDegree_mul_le.trans
      (Nat.add_le_add ((mon_bound A i.1).trans hA) natDegree_mul_le))
    rw [natDegree_X_pow]
    have := (hdeg i d).trans (Nat.add_le_add_left (Nat.mul_le_mul d.isLt.le hg) _)
    omega
  obtain ⟨z,hz,hr⟩ := conditions P hP (by simpa [Slots,Dig] using hd)
  have hwidth := (Nat.mul_le_mul_left _ (Nat.add_le_add_left hu (u-1))).trans_lt hs
  refine (PaleyPole.multiplicity_count (grid H hζ ha hq hac hwidth z hz)
    (S := T) (N := t) ?_).trans (degree z hM)
  intro x hx
  obtain ⟨hxq,hfx⟩ := hT x hx
  have hn : eval x g ≠ 0 := by
    unfold g full
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    rw [eval_pow]
    exact pow_ne_zero _ (hfx i).1
  have hrel (b : Dig ι a) : eval x (mon f b) ^ c = eval x (mon A b) := by
    rw [mon_at,mon_at,mon_pow]
    exact congrArg (fun w => mon w b) (funext fun i => (hfx i).2)
  refine (vanishing_criterion _ _ _).mpr fun j hj => ?_
  let d : Fin t := ⟨j,hj⟩
  apply mul_left_cancel₀ (pow_ne_zero j hn)
  rw [mul_zero,← show eval x (0 : K[X]) = 0 from eval_zero,← hr d]
  rw [map_sum,eval_finsetSum,eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro i _
  have hgx := congrArg (eval x) (hG i d)
  rw [eval_mul,eval_mul,eval_pow,eval_pow,hrel] at hgx
  change eval x g ^ j * eval x (hasseDeriv j _) = _ at hgx
  simp only [term,hasse_scalar,eval_mul,eval_C,stationary hq hxq _ (hj.trans_le ht),P,
    eval_pow,eval_X]
  linear_combination z i * x^i.2.2.val * hgx

end Kummer
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Kummer

open Polynomial Finset

variable {ι : Type*} {a : ℕ}

open PaleyLimit.Character

variable {K : Type*} [Field K] {p m q c t u v : ℕ}

variable {D M L : ℕ}

/-- A common cut for the degree and dimension constraints. -/
def scale (D M : ℕ) := D*(2+D*M+2*M)+1

def loss (D M : ℕ) := (M+1)*8*scale D M

def depth (D M h : ℕ) := h*((h+1)+D*h*M+M)+1

lemma allowance {h : ℕ} (hh : 0 < h) (hD : 0 < D) :
    D*(depth D M h-1+M) < (scale D M*h)^2 ∧
    D*h*(depth D M h+(h+1)+D*h*M+M) < D*(depth D M h*(h+1)) := by
  constructor
  · have h₁ : h ≤ h*h := Nat.le_mul_of_pos_left _ hh
    have h₂ := Nat.mul_le_mul_left M h₁
    have h₃ := Nat.le_mul_of_pos_right M hh
    have hu : depth D M h-1+M ≤ (2+D*M+2*M)*(h*h) := by
      unfold depth
      rw [Nat.add_sub_cancel]
      linarith only [h₁,h₂,h₃]
    calc
      _ ≤ D*((2+D*M+2*M)*(h*h)) := Nat.mul_le_mul_left _ hu
      _ < scale D M*(h*h) := by
        rw [← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ ≤ _ := by
        rw [mul_pow,sq h]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  unfold depth
  linarith only [hD]

lemma pay {h R : ℕ} (hD : 0 < D) (hc : c ≤ q) (hh : 0 < h) (hq : 0 < q)
    (hl : scale D M * h ≤ q.sqrt) (hu : q.sqrt ≤ 2 * scale D M * h)
    (ht : R*(D*h) ≤ depth D M h + q*h+c*M) :
    D*R ≤ q + loss D M*q.sqrt := by
  have hs : D*(depth D M h-1+M) < q := ((allowance (M := M) hh hD).1).trans_le (by
    rw [sq]
    exact (Nat.mul_le_mul hl hl).trans (Nat.sqrt_le _))
  have hd : depth D M h ≤ q := by
    have := Nat.le_mul_of_pos_left (depth D M h-1+M) hD
    omega
  have hq₀ : q ≤ 8*scale D M*q.sqrt*h := calc
    _ ≤ 4*q.sqrt^2 := by have := Nat.lt_succ_sqrt q; have : 1 ≤ q.sqrt := Nat.le_sqrt.mpr hq; nlinarith
    _ = (4*q.sqrt)*q.sqrt := by ring
    _ ≤ (4*q.sqrt)*(2*scale D M*h) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ hh
  calc
    _ = R*(D*h) := by ring
    _ ≤ depth D M h + q*h+c*M := ht
    _ ≤ q*h+(M+1)*q := by linarith only [hd,Nat.mul_le_mul_right M hc]
    _ ≤ q*h+(M+1)*(8*scale D M*q.sqrt*h) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hq₀) _
    _ = _ := by unfold loss;ring

variable [Fintype ι] [DecidableEq ι] [NeZero a] [Fact p.Prime] [CharP K p]
  {f A : ι → K[X]} {r : ι → K} {ζ : K}

theorem upper (H : Exclusive f r) (hζ : IsPrimitiveRoot ζ a)
    (ha : (a : K) ≠ 0) (hq : q = p^m) (hac : a*c = q+1) (hc : c ≤ q)
    (hM : a * ∑ i, (f i).natDegree ≤ M) (hA : a * ∑ i, (A i).natDegree ≤ M)
    (hD : D = a^Fintype.card ι) (hlarge : scale D M ≤ q.sqrt)
    {T : Finset K} (hT : ∀ x ∈ T, x^q = x ∧
      ∀ i, eval x (f i) ≠ 0 ∧ (eval x (f i))^c = eval x (A i)) :
    D*T.card ≤ q + loss D M*q.sqrt := by
  let h := q.sqrt / scale D M
  have hx : 0 < D := hD.symm ▸ pow_pos (NeZero.pos a) _
  have hs : 0 < scale D M := Nat.succ_pos _
  have hh : 0 < h := Nat.div_pos hlarge hs
  have hl : scale D M*h ≤ q.sqrt := Nat.mul_div_le _ _
  have hu : q.sqrt ≤ 2*scale D M*h := by
    have hn := Nat.le_mul_of_pos_right (scale D M) hh
    rw [show 2*scale D M*h = 2*(scale D M*h) by ring]
    have := Nat.mod_lt q.sqrt hs
    have := Nat.div_add_mod q.sqrt (scale D M)
    unfold h at *
    omega
  have hd : D*h ≤ q := by
    have h₀ : D ≤ scale D M := (Nat.le_mul_of_pos_right _ (by omega : 0 < 2+D*M+2*M)).trans
      (Nat.le_succ _)
    exact ((Nat.mul_le_mul_right _ h₀).trans hl).trans (Nat.sqrt_le_self _)
  have hq₀ := (Nat.mul_pos hx hh).trans_le hd
  obtain ⟨hs₁,hs₂⟩ := allowance (M := M) hh hx
  apply pay hx hc hh hq₀ hl hu
  have hs₃ : D*(depth D M h-1+M) < q :=
    hs₁.trans_le (by rw [sq];exact (Nat.mul_le_mul hl hl).trans (Nat.sqrt_le _))
  rw [hD] at hs₃ hs₂ hd ⊢
  exact auxiliary H hζ ha hq hac hM hA hs₃ hd hs₂ hT

end Kummer
end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset PaleyLimit

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

def Adj (q c : ℕ) (x y : E) : Prop := (x-y)^c = (x^q-y^q)^c

def nb (T V : Finset E) (q c : ℕ) := by
  classical
  exact T.filter fun x => ∀ v ∈ V, Adj q c x v

@[simp] lemma mem_nb :
    x ∈ nb T V q c ↔ x ∈ T ∧ ∀ v ∈ V, Adj q c x v := by
  classical
  exact mem_filter

theorem nb_anti (h : U ⊆ V) : nb T V q c ⊆ nb T U q c :=
  fun _ hx => mem_nb.mpr ⟨(mem_nb.mp hx).1,fun v hv => (mem_nb.mp hx).2 v (h hv)⟩

/-- Distinguished base line and its conjugation. -/
structure Axis (T : Finset E) (q a c : ℕ) : Prop where
  ha : 2 ≤ a
  hc : 0 < c
  hac : a*c = q+1
  hq : 1 < q
  full : SquareSupport.Full T q
  order : Nat.card E = q^2
  frob : ∀ x y : E, (x-y)^q = x^q-y^q
  period : ∀ x : E, (x^q)^q = x

namespace Axis

variable (D : Axis T q a c)

theorem make [Fintype E] [Fact p.Prime] [CharP E p]
    (hq : p^m = q) (hm : 0 < m) (ho : Fintype.card E = q^2)
    (ha : 2 ≤ a) (hc : 0 < c) (hac : a*c = q+1) :
    ∃ T : Finset E, Axis T q a c := by
  classical
  subst q
  have hp := (Fact.out : p.Prime).one_lt
  refine ⟨(univ.filter fun z : E => z^p^m = z),ha,hc,hac,one_lt_pow₀ hp hm.ne',
    ⟨SquareSupport.subfield_card ho hm (dvd_mul_right ..),fun z => by simp⟩,
    by rw [Nat.card_eq_fintype_card,ho],fun x y => sub_pow_char_pow x y m,?_⟩
  intro x
  rw [← pow_mul,← sq,← ho,FiniteField.pow_card]

include D

lemma size : T.card = q := D.full.1

lemma fixed : x ∈ T ↔ x^q = x := D.full.2 _

lemma at_most : c ≤ q := by
  have := Nat.mul_le_mul_right c D.ha
  have := D.hac
  have := D.hc
  omega

theorem primitive [Fintype E] {n : ℕ} (hn : n ∣ q+1) :
    ∃ ζ : E, IsPrimitiveRoot ζ n := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have h : IsPrimitiveRoot (g:E) (q^2-1) := by
    rw [IsPrimitiveRoot.iff_orderOf,orderOf_units,hg,Nat.card_units,D.order]
  have hd : n ∣ q^2-1 := hn.trans (by
    have h₀ : q = q-1+1 := (Nat.sub_add_cancel D.hq.le).symm
    rw [show q^2-1 = (q+1)*(q-1) from Nat.sub_eq_of_eq_add (by nlinarith)]
    exact dvd_mul_right ..)
  obtain ⟨t,ht⟩ := hd
  have h₀ := D.hq
  have hq' : 1 < q^2 := one_lt_pow₀ h₀ (by decide)
  exact ⟨_,h.pow (by omega) (ht.trans (mul_comm _ _))⟩

lemma off (hx : x ∈ T) (hv : v ≠ v^q) : x-v ≠ 0 ∧ x-v^q ≠ 0 := by
  rw [sub_ne_zero,sub_ne_zero]
  rw [D.fixed] at hx
  constructor
  · rintro rfl
    exact hv hx.symm
  intro h
  exact hv (by rw [← D.period v,← h,hx,hx])

lemma ratio (hx : x ∈ T) (hv : v ≠ v^q) : ((x-v^q)/(x-v))^(q+1) = 1 := by
  have hu : ((x-v^q)/(x-v))^q = (x-v)/(x-v^q) := by
    rw [div_pow,D.frob,D.frob,D.period,D.fixed.mp hx]
  rw [pow_succ,hu,div_mul_div_comm,mul_comm (x-v),div_self]
  obtain ⟨h₀,h₁⟩ := D.off hx hv
  exact mul_ne_zero h₁ h₀

lemma numbered [NeZero a] {ζ : E} (hζ : IsPrimitiveRoot ζ a)
    (hx : x ∈ T) (hv : v ≠ v^q) :
    ∃ i : Fin a, ((x-v^q)/(x-v))^c = ζ ^ i.val := by
  have hh : (((x-v^q)/(x-v))^c)^a = 1 := by
    rw [← pow_mul,mul_comm c,D.hac,D.ratio hx hv]
  obtain ⟨i,hi,he⟩ := hζ.eq_pow_of_pow_eq_one hh
  exact ⟨⟨i,hi⟩,he.symm⟩

lemma class_one (hx : x ∈ T) (hv : v ≠ v^q) :
    ((x-v^q)/(x-v))^c = 1 ↔ Adj q c x v := by
  rw [div_pow,div_eq_iff (pow_ne_zero _ (D.off hx hv).1),one_mul,Adj,D.fixed.mp hx]
  exact eq_comm

end Axis

end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset PaleyLimit

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

namespace Torus

open Polynomial Kummer

def test (q a : ℕ) (v : E) := (X-C (v^q)) * (X-C v)^(a-1)

def target (q : ℕ) (z v : E) := C z * ((X-C (v^q))*(X-C v))

def length (a l : ℕ) := a*(l*a)

theorem exclusive (hV : Reps q V) (a : ℕ) :
    Exclusive (fun i : V => test q a i.val) (fun i : V => i.val^q) := by
  classical
  have hn (v : E) : test q a v ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ (X_sub_C_ne_zero _))
  refine ⟨fun i => hn _,?_,?_⟩
  · intro i
    have hz : ¬ ((X-C i.val)^(a-1)).IsRoot (i.val^q) := by
      rw [IsRoot.def,eval_pow,eval_sub,eval_C,eval_X]
      exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (hV.free i.property)))
    rw [test,rootMultiplicity_mul (hn i.val),rootMultiplicity_X_sub_C,ite_eq_left rfl,
      rootMultiplicity_eq_zero hz,add_zero]
  intro i j hi
  simp only [test,eval_mul,eval_sub,eval_C,eval_X,eval_pow]
  apply mul_ne_zero
  · apply sub_ne_zero.mpr
    intro he
    apply hi
    apply Subtype.ext
    rw [← hV.period _ i.property,← hV.period _ j.property,he]
  exact pow_ne_zero _ (sub_ne_zero.mpr
    (Ne.symm (hV.apart j.val j.property i.val i.property)))

lemma test_size (ha : 2 ≤ a) (q : ℕ) (v : E) :
    (test q a v).natDegree ≤ a := by
  unfold test
  rw [natDegree_mul (X_sub_C_ne_zero _) (pow_ne_zero _ (X_sub_C_ne_zero _)),natDegree_X_sub_C,
    natDegree_pow,natDegree_X_sub_C,mul_one]
  omega

lemma target_size (ha : 2 ≤ a) (q : ℕ) (z v : E) :
    (target q z v).natDegree ≤ a := by
  apply (natDegree_C_mul_le ..).trans
  apply natDegree_mul_le.trans
  rw [natDegree_X_sub_C,natDegree_X_sub_C]
  exact ha

lemma total (f : V → E[X]) (a : ℕ) (hf : ∀ i, (f i).natDegree ≤ a) :
    a * ∑ i, (f i).natDegree ≤ length a V.card := by
  apply Nat.mul_le_mul_left
  simpa only [sum_const,smul_eq_mul,card_univ,Fintype.card_coe] using
    sum_le_sum (s := univ) (fun i _ => hf i)

lemma test_at (D : Axis T q a c) (hx : x ∈ T) (hv : v ≠ v^q)
    (h : ((x-v^q)/(x-v))^c = z) :
    eval x (test q a v) ≠ 0 ∧ eval x (test q a v)^c = eval x (target q z v) := by
  simp only [test,target,eval_mul,eval_pow,eval_sub,eval_C,eval_X]
  obtain ⟨hr,hs⟩ := D.off hx hv
  refine ⟨mul_ne_zero hs (pow_ne_zero _ hr),?_⟩
  apply mul_right_cancel₀ (pow_ne_zero c hr)
  rw [div_pow,div_eq_iff (pow_ne_zero _ hr)] at h
  have hp : (x-v)^q = x-v^q := by rw [D.frob,D.fixed.mp hx]
  calc
    _ = ((x-v^q)*(x-v)^a)^c := by
      rw [← mul_pow, mul_assoc, ← pow_succ,Nat.sub_add_cancel (by have := D.ha;omega)]
    _ = (x-v^q)^c * (x-v)^(q+1) := by rw [mul_pow,← pow_mul,D.hac]
    _ = _ := by rw [h,pow_succ,hp];ring

/-- Points meeting a prescribed tuple of a-th power characters. -/
def fiber (T V : Finset E) (q c : ℕ) (ζ : E) (b : Dig V a) : Finset E := by
  classical
  exact T.filter (fun x => ∀ i : V, ((x-i.val^q)/(x-i.val))^c = ζ^(b i).val)

theorem fiber_upper [Fact p.Prime] [CharP E p] [NeZero a]
    (hpow : q = p^m) (D : Axis T q a c) (hV : Reps q V)
    {ζ : E} (hζ : IsPrimitiveRoot ζ a) (b : Dig V a)
    (hs : scale (a^V.card) (length a V.card) ≤ q.sqrt) :
    a^V.card*(fiber T V q c ζ b).card ≤ q + loss (a^V.card) (length a V.card)*q.sqrt := by
  classical
  let f := fun i : V => test q a i.val
  let g := fun i : V => target q (ζ^(b i).val) i.val
  have hm := total f a (fun _ => test_size D.ha _ _)
  have ht := total g a (fun _ => target_size D.ha _ _ _)
  apply upper (exclusive hV a) hζ hζ.neZero'.out hpow D.hac D.at_most hm ht
    (by rw [Fintype.card_coe]) hs
  intro x hx
  obtain ⟨ht,hr⟩ := mem_filter.mp hx
  exact ⟨D.fixed.mp ht,fun i => test_at D ht (hV.free i.property) (hr i)⟩

end Torus

end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset PaleyLimit

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

/-- If every bin has the same upper bound and the bins cover the sample,
the deficit at any one bin is controlled by the other errors. -/
theorem fill {ι α : Type*} [Fintype ι] (F : ι → Finset α)
    (A : Finset α) (hA : A.card = q) (hc : ∀ x ∈ A, ∃ i, x ∈ F i)
    {D M : ℕ} (hD : Fintype.card ι = D)
    (hu : ∀ i, D*(F i).card ≤ q+M) (j : ι) :
    q ≤ D*(F j).card + D*M := by
  classical
  let W := (univ : Finset ι).erase j
  have hd : W.card + 1 = D := by
    rw [show W = univ.erase j from rfl,card_erase_add_one (mem_univ j),card_univ,hD]
  have hle : q ≤ ∑ i, (F i).card := by
    have hs : A ⊆ univ.biUnion F := by
      intro x hx
      obtain ⟨i,hi⟩ := hc x hx
      exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
    rw [← hA]
    exact (card_le_card hs).trans card_biUnion_le
  have hv : D*(∑ i ∈ W, (F i).card) ≤ W.card*(q+M) := by
    rw [mul_sum]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := W) (fun i _ => hu i)
  rw [← sum_erase_add _ _ (mem_univ j)] at hle
  change q ≤ ∑ i ∈ W, (F i).card + (F j).card at hle
  linarith only [Nat.mul_le_mul_left D hle,hv,congrArg (· * (q+M)) hd,Nat.zero_le M]

def radius (a l : ℕ) := Kummer.scale (a^l) (Torus.length a l)
def error (a l : ℕ) := a^l * Kummer.loss (a^l) (Torus.length a l)

def Close (D n q M : ℕ) : Prop := D*n ≤ q+M ∧ q ≤ D*n+M

namespace Axis

open Kummer Torus

variable [Fintype E] [Fact p.Prime] [CharP E p]
    (D : Axis T q a c)
include D

/-- Simultaneous common neighborhoods for distinct conjugate pairs,
with constants uniform in characteristic, the field model and the points. -/
theorem estimate (hpow : q = p^m) (hV : Reps q V) (hs : radius a V.card ≤ q.sqrt) :
    Close (a^V.card) (nb T V q c).card q (error a V.card*q.sqrt) := by
  classical
  have ha : 0 < a := by have := D.ha; omega
  let _ : NeZero a := ⟨ha.ne'⟩
  obtain ⟨ζ,hζ⟩ := D.primitive (show a ∣ q+1 from ⟨c,D.hac.symm⟩)
  let F := fiber T V q c ζ (a := a)
  have cover : ∀ x ∈ T, ∃ i, x ∈ F i := by
    intro x hx
    choose b hb using fun i : V => D.numbered hζ hx (hV.free i.property)
    exact ⟨b,mem_filter.mpr ⟨hx,hb⟩⟩
  have hz : nb T V q c = F 0 := by
    ext x
    rw [mem_nb]
    unfold F fiber
    rw [mem_filter]
    apply and_congr_right
    intro hx
    simp only [Pi.zero_apply,Fin.val_zero,pow_zero]
    exact ⟨fun h i => (D.class_one hx (hV.free i.property)).mpr (h i.val i.property),
      fun h v hv => (D.class_one hx (hV.free hv)).mp (h ⟨v,hv⟩)⟩
  have hb (i : Dig V a) := fiber_upper hpow D hV hζ i hs
  rw [hz,error,mul_assoc]
  exact ⟨(hb 0).trans (Nat.add_le_add_left
    (Nat.le_mul_of_pos_left _ (pow_pos ha _)) _),
    fill F T D.size cover (by simp [Dig]) hb 0⟩

end Axis

end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset PaleyLimit

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

open scoped Classical

/-- Weights with mean zero under uniform sampling of a power class. -/
def score (a q c : ℕ) (v x : E) : ℤ :=
  (if Adj q c x v then (a:ℤ) else 0) - 1

lemma score_pair :
    (∑ x ∈ T, score a q c v x * score a q c w x) =
    (a:ℤ)^2*(nb T {v,w} q c).card -
      a*(nb T {v} q c).card - a*(nb T {w} q c).card + T.card := by
  have key (x : E) : score a q c v x * score a q c w x =
      (if ∀ u ∈ ({v,w} : Finset E), Adj q c x u then (a:ℤ)^2 else 0) -
      (if ∀ u ∈ ({v} : Finset E), Adj q c x u then (a:ℤ) else 0) -
      (if ∀ u ∈ ({w} : Finset E), Adj q c x u then (a:ℤ) else 0) + 1 := by
    by_cases h : Adj q c x v <;> by_cases g : Adj q c x w <;> simp [score,h,g] <;> ring
  simp only [key,sum_add_distrib,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    nb,mul_one,mul_comm]

def corr (a : ℕ) := error a 2 + error a 1 + error a 1

namespace Axis

variable (D : Axis T q a c)
include D

lemma diagonal : (∑ x ∈ T, score a q c v x * score a q c v x) ≤ (a:ℤ)^2*q := by
  have h : (2:ℤ) ≤ a := by exact_mod_cast D.ha
  rw [← D.size,show (a:ℤ)^2*T.card = ∑ _x ∈ T, (a:ℤ)^2 by simp [mul_comm]]
  apply sum_le_sum
  intro x _
  unfold score
  split <;> nlinarith

variable [Fintype E] [Fact p.Prime] [CharP E p]

lemma off_diagonal (hpow : q = p^m) (h₁ : radius a 1 ≤ q.sqrt)
    (h₂ : radius a 2 ≤ q.sqrt) (hV : Reps q V)
    (hv : v ∈ V) (hw : w ∈ V) (hne : v ≠ w) :
    (∑ x ∈ T, score a q c v x * score a q c w x) ≤ (corr a:ℤ)*q.sqrt := by
  have one (z : E) (hz : z ∈ V) :
      q ≤ a * (nb T {z} q c).card + error a 1*q.sqrt := by
    simpa only [card_singleton,pow_one] using
      (D.estimate hpow (hV.sub (singleton_subset_iff.mpr hz)) (by simpa using h₁)).2
  have hc : ({v,w} : Finset E).card = 2 := by simp [hne]
  have sub : ({v,w} : Finset E) ⊆ V := insert_subset hv (singleton_subset_iff.mpr hw)
  have two := (D.estimate hpow (hV.sub sub) (hc ▸ h₂)).1
  rw [hc] at two
  rw [score_pair,D.size,corr]
  have hv' := one v hv
  have hw' := one w hw
  zify at *
  linarith only [hv',hw',two]

end Axis


end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset PaleyLimit

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

/-- Moment bound for a family of almost orthogonal integer weights
that are positive on a common set. -/
theorem moment {α β : Type*} {J : Finset α} {A R : Finset β} {B M : ℕ}
    (f : α → β → ℤ) (hR : R ⊆ A) (hf : ∀ x ∈ R, ∀ j ∈ J, 1 ≤ f j x)
    (hd : ∀ j ∈ J, ∑ x ∈ A, f j x * f j x ≤ (B:ℤ))
    (ho : ∀ j ∈ J, ∀ i ∈ J, i ≠ j → ∑ x ∈ A, f j x * f i x ≤ (M:ℤ)) :
    R.card * J.card ≤ B + M*J.card := by
  classical
  have row (j : α) (hj : j ∈ J) :
      ∑ i ∈ J, ∑ x ∈ A, f j x * f i x ≤ (B:ℤ) + M*J.card := by
    calc
      _ ≤ ∑ i ∈ J, ((if i = j then (B:ℤ) else 0) + M) := by
        apply sum_le_sum
        intro i hi
        split
        · subst i
          exact (hd j hj).trans (le_add_of_nonneg_right (by positivity))
        · rw [zero_add]
          exact ho j hj i hi ‹_›
      _ = _ := by simp [sum_add_distrib,hj,mul_comm]
  have bound : (R.card:ℤ) * J.card * J.card ≤ (B + (M:ℤ)*J.card) * J.card := by
    calc
      _ = ∑ _x ∈ R, (J.card:ℤ)^2 := by simp [pow_two,mul_assoc]
      _ ≤ ∑ x ∈ R, (∑ j ∈ J, f j x)^2 := by
        refine sum_le_sum fun x hx => ?_
        have h : (J.card:ℤ) ≤ ∑ j ∈ J, f j x := by
          simpa using sum_le_sum (s := J) (hf x hx)
        gcongr
      _ ≤ ∑ x ∈ A, (∑ j ∈ J, f j x)^2 :=
        sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => sq_nonneg _)
      _ = ∑ j ∈ J, ∑ i ∈ J, ∑ x ∈ A, f j x * f i x := by
        simp only [pow_two,sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _j ∈ J, ((B:ℤ) + M*J.card) := sum_le_sum row
      _ = _ := by simp [mul_comm]
  rcases J.eq_empty_or_nonempty with h|h
  · simp [h]
  exact Nat.le_of_mul_le_mul_right (by exact_mod_cast bound) (card_pos.mpr h)

namespace Axis

variable [Fintype E] [Fact p.Prime] [CharP E p]
    (D : Axis T q a c)
include D

theorem incidence_bound (hpow : q = p^m) (h₁ : radius a 1 ≤ q.sqrt)
    (h₂ : radius a 2 ≤ q.sqrt) (hV : Reps q V) :
    (nb T V q c).card * V.card ≤ a^2*q + corr a*q.sqrt*V.card := by
  classical
  apply moment (score a q c) (fun _ hx => (mem_nb.mp hx).1)
  · intro x hx v hv
    rw [score,ite_eq_left ((mem_nb.mp hx).2 v hv)]
    have := D.ha
    omega
  · intro v _
    simpa only [Nat.cast_mul,Nat.cast_pow] using (D.diagonal (v := v))
  intro v hv w hw h
  simpa only [Nat.cast_mul] using D.off_diagonal hpow h₁ h₂ hV hv hw h.symm

end Axis


end PowerLimit
end
