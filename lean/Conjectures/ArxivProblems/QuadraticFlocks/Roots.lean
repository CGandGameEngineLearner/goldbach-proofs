import Mathlib
import Conjectures.ArxivProblems.QuadraticFlocks.Interpolation

/-!
# Specialization and change of chart

One rational direction certifies simplicity over the generic field.
Inversion prepares the marked set so that the final rational polar
functionals can be used as new rows directly.
-/

/-! One degree-preserving specialization certifies simple generic roots. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

open Polynomial

variable {R L : Type*} [CommRing R] [Field L]

/-- It is enough for one of the two degrees to be retained. -/
lemma resultant_witness {f g : Polynomial K} (hf : f ≠ 0)
    (h : IsCoprime f g) {n : ℕ} (hg : g.natDegree ≤ n) :
    f.resultant g f.natDegree n ≠ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl]
  exact mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf))
    (Polynomial.resultant_ne_zero _ _ h)

lemma generic_coprime (f g : Polynomial R) (j : R →+* L) (hj : Function.Injective j)
    (s : R →+* K) (hf : f.map s ≠ 0) (hs : (f.map s).natDegree = f.natDegree)
    (hc : IsCoprime (f.map s) (g.map s)) : IsCoprime (f.map j) (g.map j) := by
  have det := resultant_witness hf hc Polynomial.natDegree_map_le
  rw [hs, Polynomial.resultant_map_map] at det
  by_contra h
  have hz : f.map j ≠ 0 := (Polynomial.map_ne_zero_iff hj).mpr
    (by intro e; rw [e,Polynomial.map_zero] at hf; exact hf rfl)
  have z := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hz,h⟩
  rw [Polynomial.natDegree_map_eq_of_injective hj,
    Polynomial.natDegree_map_eq_of_injective hj,Polynomial.resultant_map_map] at z
  exact det (by rw [hj (z.trans (map_zero j).symm),map_zero])

lemma generic_separable (f : Polynomial R) (j : R →+* L) (hj : Function.Injective j)
    (s : R →+* K) (hf : f.map s ≠ 0) (hs : (f.map s).natDegree = f.natDegree)
    (hc : (f.map s).Separable) : (f.map j).Separable := by
  rw [Polynomial.separable_def,Polynomial.derivative_map] at hc ⊢
  exact generic_coprime _ _ _ hj _ hf hs hc

end ConeFlocks

end

/-! Extraction of the distinct roots without a choice of ordering. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [IsAlgClosed K]

lemma root_list {f : Polynomial K} (h : f.Separable) :
    ∃ S : Finset K, S.card = f.natDegree ∧
      ∀ t ∈ S, f.eval t = 0 ∧ (Polynomial.derivative f).eval t ≠ 0 := by
  classical
  refine ⟨f.roots.toFinset,?_,?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots h)]
    exact (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  intro t ht
  have e : f.eval t = 0 := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp ht)
  exact ⟨e,h.eval₂_derivative_ne_zero (RingHom.id K) (x:=t) e⟩

omit [IsAlgClosed K] [Field K] in
lemma select_finite {S : Finset K} {ι : Type*} [Nonempty ι] (P : K → ι → Prop)
    (h : ∀ t ∈ S, ∃ w, P t w) :
    ∃ H : Finset ι, H.card ≤ S.card ∧ ∀ t ∈ S, ∃ w ∈ H, P t w := by
  classical
  choose! W hW using h
  exact ⟨S.image W,card_image_le,fun t ht => ⟨W t,mem_image_of_mem W ht,hW t ht⟩⟩

end ConeFlocks

end

/-! Unramifiedness of the generic residual section from one rational fiber. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [Fintype K] {T : Finset (Pt K)} {B D : Ring3 K} {a : Pt K}

lemma sharp (e : residual B = product T * D) (ha : a ∈ T)
    (d : Bound (Fintype.card K - T.card) D) :
    (ray a 0 D).natDegree = Fintype.card K - T.card ∧
    (pencil a D).natDegree = Fintype.card K - T.card := by
  classical
  have h := Polynomial.natDegree_mul_le (p := ray a 0 (product (T.erase a))) (q := ray a 0 D)
  rw [ray_complement e ha,power_degree] at h
  have k := (product_bound (T.erase a)).onRay a 0
  rw [card_erase_of_mem ha] at k
  have m : ((pencil a D).map (Polynomial.evalRingHom 0)).natDegree ≤ (pencil a D).natDegree :=
    Polynomial.natDegree_map_le
  rw [pencil_at] at m
  have := d.pencil_deg a
  have := card_pos.mpr ⟨a,ha⟩
  omega

lemma simple_ray (e : residual B = product T * D) (ha : a ∈ T) :
    (ray a 0 D).Separable := by
  classical
  have hn : ((Fintype.card K - 1 : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_sub Fintype.card_pos,Nat.cast_one,card_cast_zero,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  refine (Polynomial.separable_X_pow_sub_C (1:K) hn one_ne_zero).of_dvd ?_
  rw [map_one,← neg_sub,← ray_complement e ha]
  exact dvd_neg.mpr (dvd_mul_left _ _)

lemma simple_fiber {L : Type*} [Field L] (j : Polynomial K →+* L) (inj : Function.Injective j)
    (e : residual B = product T * D) (ha : a ∈ T) (d : Bound (Fintype.card K - T.card) D) :
    ((pencil a D).map j).Separable ∧
    ((pencil a D).map j).natDegree = Fintype.card K - T.card := by
  obtain ⟨x,y⟩ := sharp e ha d
  refine ⟨generic_separable _ j inj (Polynomial.evalRingHom 0) ?_ ?_ ?_,?_⟩
  · rw [pencil_at]
    intro eq
    exact unit_center e ha (by rw [← ray_base a 0,eq,Polynomial.eval_zero])
  · rw [pencil_at,x,y]
  · rw [pencil_at]
    exact simple_ray e ha
  · rw [Polynomial.natDegree_map_eq_of_injective inj,y]

end ConeFlocks

end

/-! Inversion in the ternary quadric and the norm criterion for row separation. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable {a b : Pt K}

lemma apart_of_nonsquare (h : ¬ IsSquare (norm (a-b))) : Apart a b := by
  constructor
  · intro e
    apply h
    exact ⟨a.2.2-b.2.2,by simp [norm,e,pow_two]⟩
  · intro r e
    apply h
    refine ⟨a.2.2-b.2.2 - (a.2.1-b.2.1)*r,?_⟩
    simp only [norm,Prod.fst_sub,Prod.snd_sub]
    unfold row at e
    linear_combination (a.2.1-b.2.1)*e

def invert (a : Pt K) : Pt K := (a.1 / norm a, a.2.1 / norm a, a.2.2 / norm a)

@[simp] lemma invert_zero : invert (0 : Pt K) = 0 := by simp [invert]

lemma norm_invert (a : Pt K) : norm (invert a) = (norm a)⁻¹ := by
  unfold invert
  change a.1 / norm a * (a.2.1 / norm a) + (a.2.2 / norm a)^2 = _
  rw [div_mul_div_comm,div_pow,← sq,← add_div]
  change norm a / (norm a)^2 = _
  by_cases h : norm a = 0
  · simp [h]
  field_simp

lemma invert_twice (ha : norm a ≠ 0) : invert (invert a) = a := by
  rw [invert,norm_invert]
  simp [invert,ha]

lemma dist_inversion (ha : norm a ≠ 0) (hb : norm b ≠ 0) :
    norm (invert a - invert b) * (norm a * norm b) = norm (a-b) := by
  simp only [norm,invert,Prod.fst_sub,Prod.snd_sub] at ha hb ⊢
  field_simp
  ring

lemma view_invert (a : Pt K) (u : Option K) : view (invert a) u = view a u / norm a := by
  cases u
  · rfl
  simp only [view,row,invert,div_eq_mul_inv]
  ring

end ConeFlocks

end

/-! Inverting an admissible family through its marked origin. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable {a b : Pt K} {T : Finset (Pt K)}

lemma invert_origin (h : Apart a 0) : Apart (invert a) 0 := by
  rw [view_apart]
  have hn : norm a ≠ 0 := by simpa only [sub_zero] using h.nonzero
  intro u
  rw [view_zero,view_invert]
  refine div_ne_zero ?_ hn
  simpa only [view_zero] using (view_apart.mp h u)

lemma invert_pair [Fintype K] (h : Apart a b) (ha : Apart a 0) (hb : Apart b 0) :
    Apart (invert a) (invert b) := by
  classical
  have na : norm a ≠ 0 := by simpa only [sub_zero] using ha.nonzero
  have nb : norm b ≠ 0 := by simpa only [sub_zero] using hb.nonzero
  have xa := ha.nonsquare
  have xb := hb.nonsquare
  rw [sub_zero] at xa xb
  refine apart_of_nonsquare (quadraticChar_neg_one_iff_not_isSquare.mp ?_)
  have w := quadraticChar_neg_one_iff_not_isSquare.mpr h.nonsquare
  rw [← dist_inversion na nb,map_mul,map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr xa,
    quadraticChar_neg_one_iff_not_isSquare.mpr xb] at w
  simpa using w

structure Centered (T : Finset (Pt K)) : Prop where
  valid : Admits T
  origin : (0 : Pt K) ∈ T

lemma Centered.off (h : Centered T) (ha : a ∈ T) (ne : a ≠ 0) : Apart a 0 :=
  h.valid ha h.origin ne

lemma Centered.back (h : Centered T) (ha : a ∈ T) : invert (invert a) = a := by
  by_cases ne : a = 0
  · simp [ne]
  exact invert_twice (by simpa only [sub_zero] using (h.off ha ne).nonzero)

lemma Centered.compatible [Fintype K] (h : Centered T) (ha : a ∈ T) (hb : b ∈ T)
    (ne : a ≠ b) : Apart (invert a) (invert b) := by
  rcases eq_or_ne a 0 with rfl|ax
  · rw [invert_zero]
    exact (invert_origin (h.off hb ne.symm)).symm
  rcases eq_or_ne b 0 with rfl|bx
  · rw [invert_zero]
    exact invert_origin (h.off ha ne)
  exact invert_pair (h.valid ha hb ne) (h.off ha ax) (h.off hb bx)

lemma Centered.reverse [Fintype K] [DecidableEq K] (h : Centered T) :
    Centered (T.image invert) ∧ (T.image invert).card = T.card := by
  refine ⟨⟨?_,by simpa only [invert_zero] using mem_image_of_mem invert h.origin⟩,
    card_image_of_injOn ?_⟩
  · intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact h.compatible ha hb (fun e => ne (congrArg invert e))
  · intro a ha b hb e
    rw [← h.back ha,← h.back hb,e]

end ConeFlocks

end
