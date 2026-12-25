import Conjectures.CenterManuscripts.ModelNodalSectionDescent.InfinityTop

/- Independence of projected values and projected jets at the boundary. -/
noncomputable section
open MvPolynomial
namespace Conjectures.CenterManuscripts.ModelNodalSectionDescent.Boundary

variable {K L M Γ : Type} [Field K] [Field L] [Algebra K L]
  [Field M] [Algebra L M] [LinearOrderedCommGroupWithZero Γ] {n : ℕ}

def form (a : Fin n → K) (c : Fin n → L) := ∑ i, c i * algebraMap K L (a i)

def left (c : Fin (n+n) → L) (i : Fin n) := c (Fin.castAdd n i)
def right (c : Fin (n+n) → L) (i : Fin n) := c (Fin.natAdd n i)
def slope (a : Fin n → K) (c : Fin (n+n) → L) := form a (right c) / form a (left c)

lemma generic_left {c : Fin (n+n) → L} (hc : AlgebraicIndependent K c) {a : Fin n → K}
    (ha : ∃ i, a i ≠ 0) : form a (left c) ≠ 0 := by
  classical
  intro he
  let f : MvPolynomial (Fin (n+n)) K := ∑ i, X (Fin.castAdd n i) * C (a i)
  have hf : aeval c f = 0 := by simpa only [f,map_sum,map_mul,aeval_X,aeval_C] using
      (show (∑ i, c (Fin.castAdd n i) * algebraMap K L (a i)) = 0 from he)
  have h0 := (algebraicIndependent_iff.mp hc f hf)
  obtain ⟨i,hi⟩ := ha
  let x : Fin n → K := fun j => if j = i then 1 else 0
  have ht := congrArg (MvPolynomial.eval (Fin.append x x)) h0
  simp [f,Fin.append_left,x] at ht
  exact hi ht

lemma generic_det {c : Fin (n+n) → L} (hc : AlgebraicIndependent K c)
    {a b : Fin n → K} {u w : Fin n → K}
    (hu : ∑ i, u i * a i = 0) (hv : (∑ i, u i * b i) ≠ 0)
    (hw : (∑ i, w i * a i) ≠ 0) :
    form b (right c) - slope a c * form b (left c) ≠ 0 := by
  classical
  have ha : ∃ i, a i ≠ 0 := by
    by_contra! h
    simp [h] at hw
  have hne := generic_left hc ha
  intro he
  apply sub_eq_zero.mp at he
  rw [slope,div_mul_eq_mul_div,eq_div_iff hne] at he
  let g (j : Fin n → Fin (n+n)) (v : Fin n → K) : MvPolynomial (Fin (n+n)) K :=
    ∑ i, X (j i) * C (v i)
  let f := g (Fin.natAdd n) b * g (Fin.castAdd n) a -
    g (Fin.natAdd n) a * g (Fin.castAdd n) b
  have h0 : f = 0 := by
    apply algebraicIndependent_iff.mp hc
    simpa only [f,g,form,left,right,map_sub,map_sum,map_mul,aeval_X,aeval_C] using
      (sub_eq_zero.mpr he)
  have ht := congrArg (MvPolynomial.eval (Fin.append w u)) h0
  simp only [f,g,map_sub,map_mul,map_sum,eval_X,eval_C,Fin.append_left,Fin.append_right,
    hu,zero_mul,sub_zero,map_zero] at ht
  exact mul_ne_zero hv hw ht

variable (v : Valuation M Γ)

def Jet (t y : M) (a b : L) : Prop :=
  ∃ r : M, v r ≤ 1 ∧ y = algebraMap L M a + t * (algebraMap L M b + t * r)

variable (hc : ∀ c : L, v (algebraMap L M c) ≤ 1)

include hc in
lemma jet_form (a b : Fin n → K) (c : Fin n → L) {t : M} {x : Fin n → M}
    (h : ∀ i, Jet v t (x i) (algebraMap K L (a i)) (algebraMap K L (b i))) :
    Jet v t (∑ i, algebraMap L M (c i) * x i) (form a c) (form b c) := by
  unfold Jet at h
  choose r hr eq using h
  refine ⟨∑ i, algebraMap L M (c i) * r i, v.map_sum_le (fun i _ => ?_), ?_⟩
  · rw [map_mul]
    exact mul_le_one' (hc _) (hr i)
  simp only [form,map_sum,map_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq];ring

include hc in
lemma jet_unit {t y : M} {a b : L} (ht : v t < 1)
    (ha : a ≠ 0) (h : Jet v t y a b) : v y = 1 := by
  obtain ⟨r,hr,rfl⟩ := h
  rw [v.map_add_eq_of_lt_left,unit_const v hc _ ha]
  rw [map_mul,unit_const v hc _ ha]
  apply lt_of_le_of_lt _ ht
  refine mul_le_of_le_one_right zero_le ?_
  apply le_trans (v.map_add _ _) (max_le (hc _) ?_)
  rw [map_mul]
  exact mul_le_one' ht.le hr

include hc in
lemma jet_le {t y : M} {a b : L} (ht : v t < 1)
    (h : Jet v t y a b) : v y ≤ 1 := by
  obtain ⟨r,hr,rfl⟩ := h
  apply le_trans (v.map_add _ _) (max_le (hc _) ?_)
  rw [map_mul]
  apply mul_le_one' ht.le
  apply le_trans (v.map_add _ _) (max_le (hc _) ?_)
  rw [map_mul]
  exact mul_le_one' ht.le hr

include hc in
lemma jet_div {t y z : M} {a b c d : L} (ht : v t < 1)
    (ha : a ≠ 0) (hder : d - c / a * b ≠ 0)
    (hy : Jet v t y a b) (hz : Jet v t z c d) :
    v (z / y - algebraMap L M (c / a)) = v t := by
  have hu := jet_unit v hc ht ha hy
  have hne : y ≠ 0 := by intro h; simp [h] at hu
  obtain ⟨r,hr,ey⟩ := hy
  obtain ⟨s,hs,ez⟩ := hz
  have hn : algebraMap L M a ≠ 0 := (map_ne_zero_iff _ (algebraMap L M).injective).mpr ha
  have e : z - algebraMap L M (c/a) * y = t * (algebraMap L M (d - c/a*b) +
      t * (s - algebraMap L M (c/a) * r)) := by
    rw [ez,ey,map_sub,map_mul,map_div₀]
    field_simp;ring
  have hi : v (s - algebraMap L M (c/a) * r) ≤ 1 := by
    rw [sub_eq_add_neg]
    apply le_trans (v.map_add _ _) (max_le hs ?_)
    rw [v.map_neg,map_mul]; exact mul_le_one' (hc _) hr
  rw [div_sub' hne,mul_comm y (algebraMap L M (c / a)),e,map_div₀,map_mul,hu,div_one,
    v.map_add_eq_of_lt_left,unit_const v hc _ hder,mul_one]
  rw [unit_const v hc _ hder,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hi) ht

end Conjectures.CenterManuscripts.ModelNodalSectionDescent.Boundary
