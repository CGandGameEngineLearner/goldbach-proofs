import Conjectures.CenterManuscripts.ModelNodalSectionDescent.InfinityJet
import Conjectures.CenterManuscripts.ModelProjectionEquation.LinearDisjoint
import Conjectures.Erdos.MerelAllDimensions.M014

/- Extend a valuation while keeping the larger constant field trivial.
The order of a uniformizer need not be preserved. -/
noncomputable section
open MvPolynomial Curve WithZero
open Conjectures.CenterManuscripts.ModelProjectionEquation
namespace Conjectures.CenterManuscripts.ModelNodalSectionDescent.Boundary

variable {K L A M : Type} [Field K] [Field L] [Algebra K L]
  [Field A] [Algebra K A] [Field M] [Algebra L M]

def Disjoint (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra K A] [Algebra L M]
    (φ : A →+* M) : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : ι → A) (c : ι → L),
    (∑ i, c i • φ (a i)) = 0 → ∀ π : L →ₗ[K] K, (∑ i, π (c i) • a i) = 0

lemma lift_place (φ : A →+* M) (hd : Disjoint K L φ) (P : Place K A) :
    ∃ V : ValuationSubring M, V.valuation (φ P.uniformizer) < 1 ∧
      (∀ c : L, V.valuation (algebraMap L M c) ≤ 1) ∧
      (∀ x : A, P.1 x ≤ 1 → V.valuation (φ x) ≤ 1) := by
  classical
  let T := Set.range (fun u : P.ring => φ (u : A))
  let S := Submodule.span L T
  have hin (x : A) (hx : P.1 x ≤ 1) : φ x ∈ S :=
    Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  have hone : (1 : M) ∈ S := by simpa using hin 1 (by simp)
  have hmul : S * S ≤ S := by
    rw [show S = Submodule.span L T from rfl, Submodule.span_mul_span,Submodule.span_le]
    rintro _ ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    change φ x.val * φ y.val ∈ S
    rw [← map_mul]
    exact hin _ (show (x : A) * (y : A) ∈ P.ring from P.ring.toSubring.mul_mem x.property y.property)
  let B : Subalgebra L M := S.toSubalgebra hone
    (fun x y hx hy => Submodule.mul_le.mp hmul x hx y hy)
  let t : B := ⟨φ P.uniformizer, hin _ P.uniformizer_mem_ring⟩
  have hnu : ¬ IsUnit t := by
    intro h
    obtain ⟨a,ha⟩ := h.exists_right_inv
    have hh : φ P.uniformizer * a.val = 1 := congrArg Subtype.val ha
    obtain ⟨f,s,hs,_,he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp
      (show a.val ∈ S from a.property)
    have hs' : ∀ x : s, ∃ u : P.ring, φ u = x.val := fun x => hs x.property
    choose u hu using hs'
    let b : Option s → A := fun i => i.elim 1 (fun j => P.uniformizer * (u j : A))
    let g : Option s → L := fun i => i.elim (-1) (fun j => f j.val)
    have hz : ∑ i, g i • φ (b i) = 0 := by
      rw [Fintype.sum_option]
      simp only [b,g,Option.elim_none,Option.elim_some,map_one,neg_smul,one_smul,map_mul,hu,
        ← mul_smul_comm,← Finset.mul_sum,Finset.sum_coe_sort s (fun i => f i • i),he,hh,neg_add_cancel]
    obtain ⟨π,hπ⟩ := exists_linearMap_apply_eq_one (E₁ := K) (E₂ := L) one_ne_zero
    have hl := hd b g hz π
    rw [Fintype.sum_option] at hl
    simp only [b,g,Option.elim_none,Option.elim_some,map_neg,hπ,one_smul,neg_smul,
      ← mul_smul_comm,← Finset.mul_sum,neg_add_eq_zero] at hl
    have ht : P.1 (∑ i : s, π (f i.val) • (u i : A)) ≤ 1 := by
      apply P.1.map_sum_le
      intro i _
      rw [Algebra.smul_def,map_mul]
      exact mul_le_one' (P.algebraMap_mem_ring _) (u i).property
    have hc := mul_le_mul_of_nonneg_left ht (zero_le : 0 ≤ P.1 P.uniformizer)
    rw [← map_mul,← hl,map_one,mul_one,P.valuation_uniformizer] at hc
    exact (show exp (-1 : ℤ) < 1 by simp).not_ge hc
  have hproper : Ideal.span {t} ≠ ⊤ := fun h => hnu (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨I,hI,hsub⟩ := Ideal.exists_le_maximal _ hproper
  let _ := hI.isPrime
  have hker : RingHom.ker B.val.toRingHom ≤ I := by
    intro a ha
    have e : a = 0 := Subtype.ext ha
    rw [e]; exact I.zero_mem
  obtain ⟨W,hW⟩ := I.exists_valuationSubring_lt_one_iff B.val.toRingHom hker
  refine ⟨W,(hW t).2.mpr (hsub (Ideal.subset_span rfl)),fun c => ?_,fun x hx => ?_⟩
  · exact (W.valuation_le_one_iff _).mpr (hW ⟨_,B.algebraMap_mem c⟩).1
  · exact (W.valuation_le_one_iff _).mpr (hW ⟨_,hin x hx⟩).1

def tailAt (P : Place K A) (x : A) := (x - algebraMap K A (P.value x)) / P.uniformizer

lemma tail_le (P : Place K A) (hP : P.deg = 1) {x : A} (hx : P.1 x ≤ 1) :
    P.1 (tailAt P x) ≤ 1 := by
  let y := x - algebraMap K A (P.value x)
  have hh : P.1 y < 1 := mem_fibre.mp (P.mem_fibre_value hP hx)
  change P.1 (y / P.uniformizer) ≤ 1
  by_cases h : y = 0
  · simp [h]
  have hv := (P.valuation_lt_one_iff h).mp hh
  rw [P.valuation_le_one_iff]
  change 0 ≤ P.1.ord (y / P.uniformizer)
  rw [P.1.ord_div h P.uniformizer_ne_zero]
  have hu : P.1.ord P.uniformizer = 1 := P.ord_uniformizer
  change 0 < P.1.ord y at hv
  omega

lemma tail_jet (φ : A →+* M)
    (hc : ∀ c : K, φ (algebraMap K A c) = algebraMap L M (algebraMap K L c))
    (P : Place K A) (hP : P.deg = 1) (V : ValuationSubring M)
    (hV : ∀ x : A, P.1 x ≤ 1 → V.valuation (φ x) ≤ 1)
    {x : A} (hx : P.1 x ≤ 1) :
    Jet V.valuation (φ P.uniformizer) (φ x) (algebraMap K L (P.value x))
      (algebraMap K L (P.value (tailAt P x))) := by
  refine ⟨φ (tailAt P (tailAt P x)),hV _ (tail_le P hP (tail_le P hP hx)),?_⟩
  have e (y : A) : φ y = algebraMap L M (algebraMap K L (P.value y)) +
      φ P.uniformizer * φ (tailAt P y) := by
    rw [← hc,← map_mul,← map_add,tailAt,mul_div_cancel₀ _ P.uniformizer_ne_zero]
    rw [add_sub_cancel]
  exact (e x).trans (by rw [← e (tailAt P x)])

end Conjectures.CenterManuscripts.ModelNodalSectionDescent.Boundary

namespace Conjectures.CenterManuscripts.ModelNodalSectionDescent.Boundary

variable {K L A M : Type} [Field K] [Field L] [Algebra K L]
  [Field A] [Algebra K A] [Field M] [Algebra L M] {n : ℕ}

def rowVal (x : Fin n → M) (c : Fin n → L) := ∑ i, algebraMap L M (c i) * x i

def alpha (P : Place K A) (m : ℕ) (u : Fin n → A) :=
  fun i => P.value (P.uniformizer ^ m * u i)
def beta (P : Place K A) (m : ℕ) (u : Fin n → A) :=
  fun i => P.value (tailAt P (P.uniformizer ^ m * u i))

lemma scaled [IsAlgClosed L] (φ : A →+* M) (hd : Disjoint K L φ)
    (hc : ∀ c : K, φ (algebraMap K A c) = algebraMap L M (algebraMap K L c))
    (P : Place K A) (hP : P.deg = 1) (m : ℕ) (hm : 0 < m) (u : Fin n → A)
    (hu : ∀ i, P.1 (P.uniformizer ^ m * u i) ≤ 1)
    (c : Fin (n+n) → L) (ha : form (alpha P m u) (left c) ≠ 0)
    (hb : form (beta P m u) (right c) - slope (alpha P m u) c * form (beta P m u) (left c) ≠ 0)
    {x : Fin n → M} (hx : ∀ i, φ (u i) = x i)
    (p : MvPolynomial (Fin 2) L) (k : ℕ) (hk : k < p.totalDegree)
    (hp : aeval ![rowVal x (left c),rowVal x (right c)] p ∈
      Submodule.span L (Set.range fun j : Fin k → Fin n => ∏ i, x (j i))) :
    m ≤ (topPart p).rootMultiplicity (slope (alpha P m u) c) := by
  obtain ⟨V,ht,hl,hv⟩ := lift_place φ hd P
  let v := V.valuation
  let w := φ P.uniformizer
  let t := w ^ m
  have hw : 0 < v w := v.pos_iff.mpr ((map_ne_zero φ).mpr P.uniformizer_ne_zero)
  have ht' : v t < 1 := by
    rw [show t = w ^ m from rfl,map_pow]
    exact pow_lt_one₀ hw.le ht hm.ne'
  have hjet (i : Fin n) : Jet v w (t * x i) (algebraMap K L (alpha P m u i))
      (algebraMap K L (beta P m u i)) := by
    have h := tail_jet φ hc P hP V hv (hu i)
    rw [map_mul,map_pow,hx] at h
    exact h
  have hj (d : Fin n → L) : Jet v w (t * rowVal x d)
      (form (alpha P m u) d) (form (beta P m u) d) := by
    have h := jet_form v hl (alpha P m u) (beta P m u) d hjet
    rw [rowVal,Finset.mul_sum]
    simpa only [mul_left_comm t] using h
  let y := rowVal x (left c)
  let z := rowVal x (right c)
  have hy : v (t*y) = 1 := jet_unit v hl ht ha (hj (left c))
  have hz : v (t*z) ≤ 1 := jet_le v hl ht (hj (right c))
  have he : v (z / y - algebraMap L M (slope (alpha P m u) c)) = v w := by
    have hh := jet_div v hl ht ha hb (hj (left c)) (hj (right c))
    rw [mul_div_mul_left _ _ (v.pos_iff.mp (by
      change 0 < v (w^m);rw [map_pow];exact pow_pos hw m))] at hh
    exact hh
  have hpne : p ≠ 0 := by intro e; simp [e] at hk
  refine root_bound v hl (topPart p) (top_ne hpne) hw ht he ?_
  rw [← map_pow]
  refine leading_bound v hl p ht' hy hz ?_
  have hs : ∀ a ∈ Submodule.span L (Set.range fun j : Fin k → Fin n => ∏ i, x (j i)),
      v (t ^ k * a) ≤ 1 := by
    intro a h
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h
    · rintro _ ⟨j,rfl⟩
      have eq : t ^ k * ∏ i, x (j i) = ∏ i, (t * x (j i)) := by
        rw [Finset.prod_mul_distrib];simp
      rw [eq,map_prod]
      exact Finset.prod_le_one fun i _ => jet_le v hl ht (hjet (j i))
    · simp
    · intro a b _ _ h1 h2
      rw [mul_add]; exact le_trans (v.map_add _ _) (max_le h1 h2)
    · intro r a _ h
      rw [Algebra.smul_def,mul_left_comm,map_mul]
      exact mul_le_one' (hl _) h
  obtain ⟨b,hb'⟩ := Nat.exists_eq_add_of_le hk
  change p.totalDegree = k+1+b at hb'
  rw [hb',show k+1+b = 1+b+k by omega,pow_add,pow_add,pow_one,mul_assoc,mul_assoc,
    map_mul,map_mul,map_pow v t b]
  exact mul_le_of_le_one_right zero_le (mul_le_one' (pow_le_one₀ zero_le ht'.le) (hs _ hp))

end Conjectures.CenterManuscripts.ModelNodalSectionDescent.Boundary
