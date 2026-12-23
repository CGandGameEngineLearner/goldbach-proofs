import Mathlib

namespace EntropySubmod

noncomputable section
open Finset

variable {n k : ℕ}

noncomputable def mass (p : (Fin n → Fin k) → ℝ) (S : Finset (Fin n))
    (x : Fin n → Fin k) : ℝ := by
  classical
  exact ∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i∈S, y i = x i), p y

private theorem mass_nonneg (p : (Fin n → Fin k) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (S : Finset (Fin n)) (x : Fin n → Fin k) : 0 ≤ mass p S x := by
  classical
  unfold mass
  exact Finset.sum_nonneg fun y _ => hp y

private theorem mass_eq (p : (Fin n → Fin k) → ℝ) (S : Finset (Fin n))
    (x y : Fin n → Fin k) (h : ∀ i∈S, x i = y i) :
    mass p S x = mass p S y := by
  classical
  unfold mass
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hz i hi
    exact (hz i hi).trans (h i hi)
  · intro hz i hi
    exact (hz i hi).trans (h i hi).symm

private theorem pair_fiber_bound (p : (Fin n → Fin k) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (S T : Finset (Fin n)) (a b : Fin n → Fin k) :
    (∑ x : Fin n → Fin k, if (∀ i∈S, a i = x i) ∧ (∀ i∈T, b i = x i)
      then p x * ((p a * p b) / (mass p (S∪T) x * mass p (S∩T) x)) else 0)
      ≤ (if ∀ i∈S∩T, b i = a i then p a * (p b / mass p (S∩T) a) else 0) := by
  classical
  rw [← sum_filter]
  let F := (univ : Finset (Fin n → Fin k)).filter
    (fun x => (∀ i∈S, a i = x i) ∧ (∀ i∈T, b i = x i))
  change (∑ x∈F, p x * ((p a * p b) / (mass p (S∪T) x * mass p (S∩T) x))) ≤ _
  by_cases hF : F.Nonempty
  · obtain ⟨u, hu⟩ := hF
    have hu' : (∀ i∈S, a i = u i) ∧ (∀ i∈T, b i = u i) := (mem_filter.mp hu).2
    have hw : ∀ i∈S∩T, b i = a i := fun i hi =>
      (hu'.2 i (mem_inter.mp hi).2).trans (hu'.1 i (mem_inter.mp hi).1).symm
    rw [ite_eq_left hw]
    have hU : F = univ.filter (fun x : Fin n → Fin k => ∀ i∈S∪T, x i = u i) := by
      ext x
      simp only [F, mem_filter, mem_univ, true_and]
      constructor
      · intro hx i hi
        rcases mem_union.mp hi with hs | ht
        · exact (hx.1 i hs).symm.trans (hu'.1 i hs)
        · exact (hx.2 i ht).symm.trans (hu'.2 i ht)
      · intro hx
        exact ⟨fun i hi => (hu'.1 i hi).trans (hx i (mem_union_left T hi)).symm,
          fun i hi => (hu'.2 i hi).trans (hx i (mem_union_right S hi)).symm⟩
    have hmassU : ∀ x∈F, mass p (S∪T) x = mass p (S∪T) u := by
      intro x hx
      rw [hU] at hx
      exact mass_eq p _ x u (mem_filter.mp hx).2
    have hmassW : ∀ x∈F, mass p (S∩T) x = mass p (S∩T) a := by
      intro x hx
      exact mass_eq p _ x a fun i hi => ((mem_filter.mp hx).2.1 i (mem_inter.mp hi).1).symm
    calc
      _ = ∑ x∈F, p x * ((p a * p b) / (mass p (S∪T) u * mass p (S∩T) a)) := by
        apply sum_congr rfl
        intro x hx
        rw [hmassU x hx, hmassW x hx]
      _ = mass p (S∪T) u * ((p a * p b) / (mass p (S∪T) u * mass p (S∩T) a)) := by
        rw [← sum_mul, hU]
        rfl
      _ ≤ _ := by
        by_cases h0 : mass p (S∪T) u = 0
        · rw [h0, zero_mul]
          exact mul_nonneg (hp a) (div_nonneg (hp b) (mass_nonneg p hp _ _))
        by_cases hw0 : mass p (S∩T) a = 0
        · simp [hw0]
        · apply le_of_eq
          field_simp
  · rw [not_nonempty_iff_eq_empty.mp hF, sum_empty]
    split_ifs
    · exact mul_nonneg (hp a) (div_nonneg (hp b) (mass_nonneg p hp _ _))
    · exact le_rfl

theorem submod_ratio_le (p : (Fin n → Fin k) → ℝ)
    (S T : Finset (Fin n)) (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1) :
    ∑ x, p x * ((mass p S x * mass p T x) /
      (mass p (S∪T) x * mass p (S∩T) x)) ≤ 1 := by
  classical
  let U := S∪T
  let W := S∩T
  let F (x a b : Fin n → Fin k) :=
    if (∀ i∈S, a i = x i) ∧ (∀ i∈T, b i = x i)
      then p x * ((p a * p b) / (mass p U x * mass p W x)) else 0
  have hexpand (x : Fin n → Fin k) :
      p x * ((mass p S x * mass p T x) / (mass p U x * mass p W x)) =
        ∑ a, ∑ b, F x a b := by
    rw [show mass p S x = ∑ a∈univ.filter (fun a : Fin n → Fin k => ∀ i∈S, a i = x i), p a from rfl,
      show mass p T x = ∑ b∈univ.filter (fun b : Fin n → Fin k => ∀ i∈T, b i = x i), p b from rfl,
      sum_mul_sum]
    simp only [div_eq_mul_inv, sum_mul, mul_sum]
    simp only [sum_filter]
    apply sum_congr rfl
    intro a ha
    by_cases hsa : ∀ i∈S, a i = x i
    · rw [ite_eq_left hsa]
      apply sum_congr rfl
      intro b hb
      by_cases htb : ∀ i∈T, b i = x i
      · dsimp only [F]
        rw [ite_eq_left htb, ite_eq_left (And.intro hsa htb)]
        simp [div_eq_mul_inv]
      · simp [F, htb]
    · simp [F, hsa]
  calc
    _ = ∑ x, ∑ a, ∑ b, F x a b := sum_congr rfl fun x _ => hexpand x
    _ = ∑ a, ∑ b, ∑ x, F x a b := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ a, ∑ b, if ∀ i∈W, b i = a i then p a * (p b / mass p W a) else 0 := by
      apply sum_le_sum; intro a _
      apply sum_le_sum; intro b _
      exact pair_fiber_bound p hp S T a b
    _ ≤ ∑ a, p a := by
      apply sum_le_sum
      intro a ha
      rw [← sum_filter]
      simp only [div_eq_mul_inv, ← mul_sum, ← sum_mul]
      change p a * (mass p W a * (mass p W a)⁻¹) ≤ p a
      by_cases h0 : mass p W a = 0
      · simpa [h0] using hp a
      · simp [h0]
    _ = 1 := hm

end

noncomputable def entropy {n k : ℕ} (p : (Fin n → Fin k) → ℝ) (S : Finset (Fin n)) : ℝ := by
  classical
  exact ∑ x : Fin n → Fin k, -(p x * Real.log (mass p S x))

theorem entropy_submod_of_ratio_bound {n k : ℕ} (p : (Fin n → Fin k) → ℝ)
    (S T : Finset (Fin n)) (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1)
    (hbound : ∑ x, p x * ((mass p S x * mass p T x) /
      (mass p (S ∪ T) x * mass p (S ∩ T) x)) ≤ 1) :
    entropy p (S ∪ T) + entropy p (S ∩ T) ≤ entropy p S + entropy p T := by
  classical
  have mass_ge (R : Finset (Fin n)) (x : Fin n → Fin k) : p x ≤ mass p R x := by
    unfold mass
    apply Finset.single_le_sum (fun y _ => hp y)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  let f (x : Fin n → Fin k) (R : Finset (Fin n)) := -(p x * Real.log (mass p R x))
  let rat (x : Fin n → Fin k) :=
    (mass p S x * mass p T x) / (mass p (S ∪ T) x * mass p (S ∩ T) x)
  have hpt (x : Fin n → Fin k) :
      (f x (S ∪ T) + f x (S ∩ T)) - (f x S + f x T) ≤ p x * rat x - p x := by
    by_cases hx : p x = 0
    · simp [f, hx]
    · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
      have hR (R : Finset (Fin n)) : 0 < mass p R x := hpos.trans_le (mass_ge R x)
      have hrat : 0 < rat x := div_pos (mul_pos (hR S) (hR T)) (mul_pos (hR _) (hR _))
      have hl := Real.log_le_sub_one_of_pos hrat
      have hmul := mul_le_mul_of_nonneg_left hl (hp x)
      have hlRat : Real.log (rat x) = Real.log (mass p S x) + Real.log (mass p T x) -
          (Real.log (mass p (S ∪ T) x) + Real.log (mass p (S ∩ T) x)) := by
        unfold rat
        rw [Real.log_div (ne_of_gt (mul_pos (hR S) (hR T))) (ne_of_gt (mul_pos (hR _) (hR _))),
          Real.log_mul (ne_of_gt (hR S)) (ne_of_gt (hR T)),
          Real.log_mul (ne_of_gt (hR _)) (ne_of_gt (hR _))]
      rw [hlRat] at hmul
      dsimp [f]
      linarith only [hmul]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt x)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  unfold entropy
  change ∑ x, p x * rat x ≤ 1 at hbound
  change (∑ x, f x (S ∪ T)) + (∑ x, f x (S ∩ T)) ≤
    (∑ x, f x S) + (∑ x, f x T)
  linarith only [hsum, hbound, hm]

theorem entropy_empty {n k : ℕ} (p : (Fin n → Fin k) → ℝ) (hm : ∑ x, p x = 1) :
    entropy p ∅ = 0 := by
  classical
  simp [entropy, mass, hm]


theorem submodular (n k : ℕ) (p : (Fin n → Fin k) → ℝ) (S T : Finset (Fin n))
    (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1) :
    entropy p (S ∪ T) + entropy p (S ∩ T) ≤ entropy p S + entropy p T :=
  entropy_submod_of_ratio_bound p S T hp hm (submod_ratio_le p S T hp hm)

end EntropySubmod
namespace EntropyCopy
open Finset EntropySubmod
noncomputable section
variable {k : ℕ}

def restrict4 (x : Fin 5 → Fin k) : Fin 4 → Fin k := fun i => x i.castSucc
def extend5 (w : Fin 4 → Fin k) (r : Fin k) : Fin 5 → Fin k := Fin.snoc w r
def replaceA (w : Fin 4 → Fin k) (r : Fin k) : Fin 4 → Fin k := Function.update w 0 r

def q (p : (Fin 4 → Fin k) → ℝ) (x : Fin 5 → Fin k) : ℝ :=
  p (restrict4 x) * mass p {0,2,3} (replaceA (restrict4 x) (x 4)) /
    mass p {2,3} (restrict4 x)

@[simp] theorem restrict_extend (w : Fin 4 → Fin k) (r : Fin k) :
    restrict4 (extend5 w r) = w := by
  funext i; simp [restrict4, extend5]

@[simp] theorem extend_last (w : Fin 4 → Fin k) (r : Fin k) : extend5 w r 4 = r := by
  exact Fin.snoc_last _ _

private theorem sum5 (f : (Fin 5 → Fin k) → ℝ) :
    ∑ x, f x = ∑ w : Fin 4 → Fin k, ∑ r : Fin k, f (extend5 w r) := by
  classical
  calc
    _ = ∑ p : Fin k × (Fin 4 → Fin k), f (Fin.snocEquiv (fun _ : Fin 5 => Fin k) p) :=
      (Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin 5 => Fin k)) f).symm
    _ = _ := by rw [Fintype.sum_prod_type, sum_comm]; rfl

private theorem m_nonneg {n} (p : (Fin n → Fin k) → ℝ) (hp : ∀x,0≤p x)
    (S : Finset (Fin n)) (x : Fin n → Fin k) : 0 ≤ mass p S x := by
  unfold mass
  exact sum_nonneg (fun y _ => hp y)

private theorem m_self {n} (p : (Fin n → Fin k) → ℝ) (hp : ∀x,0≤p x)
    (S : Finset (Fin n)) (x : Fin n → Fin k) : p x ≤ mass p S x := by
  classical
  unfold mass
  apply single_le_sum (fun y _ => hp y)
  simp

private theorem m_mono {n} (p : (Fin n→Fin k)→ℝ) (hp : ∀x,0≤p x)
    (S T : Finset (Fin n)) (hst : S⊆T) (x : Fin n→Fin k) :
    mass p T x ≤ mass p S x := by
  classical
  unfold mass
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at *
    exact fun i hi => hy i (hst hi)
  · intros; apply hp

private theorem m_eq {n} (p : (Fin n→Fin k)→ℝ) (S : Finset (Fin n))
    (x y : Fin n→Fin k) (h : ∀i∈S,x i=y i) : mass p S x=mass p S y := by
  classical
  unfold mass
  congr 1
  ext z
  simp only [mem_filter, mem_univ,true_and]
  exact ⟨fun hz i hi => (hz i hi).trans (h i hi),fun hz i hi => (hz i hi).trans (h i hi).symm⟩

private theorem massCD (p : (Fin 4→Fin k)→ℝ) (w : Fin 4→Fin k) :
    mass p {2,3} w = ∑ y : Fin 4→Fin k, if y 2=w 2 ∧ y 3=w 3 then p y else 0 := by
  classical
  unfold mass
  rw [sum_filter]
  apply sum_congr rfl
  intro y _
  simp

private theorem massACD (p : (Fin 4→Fin k)→ℝ) (w : Fin 4→Fin k) (r : Fin k) :
    mass p {0,2,3} (replaceA w r) = ∑ y : Fin 4→Fin k,
      if y 0=r ∧ y 2=w 2 ∧ y 3=w 3 then p y else 0 := by
  classical
  unfold mass
  rw [sum_filter]
  apply sum_congr rfl
  intro y _
  simp [replaceA]

private theorem sum_A (p : (Fin 4→Fin k)→ℝ) (w : Fin 4→Fin k) :
    ∑ r : Fin k, mass p {0,2,3} (replaceA w r) = mass p {2,3} w := by
  classical
  simp only [massACD, massCD]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases h : y 2=w 2 ∧ y 3=w 3
  · simp [h]
  · simp [h]

private theorem acd_le_cd (p : (Fin 4→Fin k)→ℝ) (hp : ∀x,0≤p x)
    (w : Fin 4→Fin k) (r : Fin k) :
    mass p {0,2,3} (replaceA w r) ≤ mass p {2,3} w := by
  calc
    _ ≤ mass p {2,3} (replaceA w r) := m_mono p hp _ _ (by decide) _
    _ = _ := by apply m_eq; simp [replaceA]

theorem q_nonneg (p : (Fin 4→Fin k)→ℝ) (hp : ∀x,0≤p x) :
    ∀ x, 0≤q p x := by
  intro x
  exact div_nonneg (mul_nonneg (hp _) (m_nonneg p hp _ _)) (m_nonneg p hp _ _)

theorem q_marginal (p : (Fin 4→Fin k)→ℝ) (hp : ∀x,0≤p x) (w : Fin 4→Fin k) :
    ∑ r : Fin k, q p (extend5 w r) = p w := by
  classical
  simp only [q, restrict_extend, extend_last, div_eq_mul_inv, ← sum_mul, ← mul_sum, sum_A]
  by_cases h : mass p {2,3} w = 0
  · have h' : p w = 0 := le_antisymm (h ▸ m_self p hp {2,3} w) (hp w)
    simp [h,h']
  · field_simp

theorem q_sum (p : (Fin 4→Fin k)→ℝ) (hp : ∀x,0≤p x) (hm : ∑ x,p x=1) :
    ∑ x,q p x=1 := by
  rw [sum5]
  simp only [q_marginal p hp, hm]

theorem q_projection (p : (Fin 4→Fin k)→ℝ) (hp : ∀x,0≤p x) (w : Fin 4→Fin k) :
    ∑ v : Fin 5→Fin k, (if restrict4 v=w then q p v else 0) = p w := by
  classical
  rw [sum5]
  simp only [restrict_extend, sum_ite_irrel, q_marginal p hp]
  simp

theorem q_mass_first4 (p : (Fin 4→Fin k)→ℝ) (hp : ∀x,0≤p x)
    (S : Finset (Fin 4)) (x : Fin 5→Fin k) :
    mass (q p) (S.image Fin.castSucc) x = mass p S (restrict4 x) := by
  classical
  unfold mass
  rw [sum_filter, sum_filter, sum5]
  apply sum_congr rfl
  intro w _
  have he (r : Fin k) :
      (∀ i∈S.image Fin.castSucc, extend5 w r i=x i) ↔
        (∀ i∈S, w i=restrict4 x i) := by
    simp [mem_image, restrict4, extend5]
  simp only [he, sum_ite_irrel, q_marginal p hp, sum_const_zero]

theorem q_mass_rcd (p : (Fin 4→Fin k)→ℝ) (hp : ∀x,0≤p x) (x : Fin 5→Fin k) :
    mass (q p) {2,3,4} x = mass p {0,2,3} (replaceA (restrict4 x) (x 4)) := by
  classical
  conv_lhs => unfold mass; rw [sum_filter, sum5]
  have h (w : Fin 4→Fin k) (r : Fin k) :
      (∀ i ∈ ({2,3,4}:Finset (Fin 5)), extend5 w r i=x i) ↔
        (w 2 = restrict4 x 2 ∧ w 3 = restrict4 x 3) ∧ r=x 4 := by
    have h2 : extend5 w r 2=w 2 := congrFun (restrict_extend w r) (2:Fin 4)
    have h3 : extend5 w r 3=w 3 := congrFun (restrict_extend w r) (3:Fin 4)
    simp [h2,h3,restrict4,and_assoc]
  have hsum (w : Fin 4→Fin k) :
      (∑ r : Fin k, if ∀ i∈({2,3,4}:Finset (Fin 5)), extend5 w r i=x i
        then q p (extend5 w r) else 0) =
      if w 2=restrict4 x 2 ∧ w 3=restrict4 x 3
        then p w * mass p {0,2,3} (replaceA w (x 4)) / mass p {2,3} w else 0 := by
    by_cases hw : w 2=restrict4 x 2 ∧ w 3=restrict4 x 3
    · simp only [h, hw, true_and, ite_true, sum_ite_eq', mem_univ, q, restrict_extend, extend_last]
    · simp only [h, hw, false_and, ite_false, sum_const_zero]
  simp only [hsum]
  let w0 := restrict4 x
  let M := mass p {0,2,3} (replaceA w0 (x 4))
  let N := mass p {2,3} w0
  change (∑ w : Fin 4→Fin k, if w 2=w0 2 ∧ w 3=w0 3
    then p w * mass p {0,2,3} (replaceA w (x 4)) / mass p {2,3} w else 0) = M
  have e (w : Fin 4→Fin k) (hw : w 2=w0 2 ∧ w 3=w0 3) :
      mass p {0,2,3} (replaceA w (x 4)) = M ∧ mass p {2,3} w=N := by
    constructor
    · apply m_eq; simp [replaceA, hw]
    · apply m_eq; simp [hw]
  calc
    _ = ∑ w : Fin 4→Fin k, if w 2=w0 2 ∧ w 3=w0 3 then p w * M/N else 0 := by
      apply sum_congr rfl; intro w _
      by_cases hw : w 2=w0 2 ∧ w 3=w0 3
      · rw [ite_eq_left hw, ite_eq_left hw, (e w hw).1, (e w hw).2]
      · simp [hw]
    _ = N * M/N := by
      rw [← sum_filter, div_eq_mul_inv]
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [sum_filter, ← massCD]
    _ = M := by
      by_cases hN : N=0
      · have hM : M=0 := le_antisymm (hN ▸ acd_le_cd p hp w0 (x 4)) (m_nonneg p hp _ _)
        simp [hN,hM]
      · field_simp

theorem q_factor (p : (Fin 4→Fin k)→ℝ) (hp : ∀x,0≤p x) (x : Fin 5→Fin k) :
    q p x * mass (q p) {2,3} x =
      mass (q p) {0,1,2,3} x * mass (q p) {2,3,4} x := by
  classical
  have hCD := q_mass_first4 p hp ({2,3}:Finset (Fin 4)) x
  have hABCD := q_mass_first4 p hp (univ : Finset (Fin 4)) x
  rw [show ({2,3}:Finset (Fin 4)).image Fin.castSucc = ({2,3}:Finset (Fin 5)) from by decide] at hCD
  rw [show (univ:Finset (Fin 4)).image Fin.castSucc = ({0,1,2,3}:Finset (Fin 5)) from by decide] at hABCD
  rw [hABCD,hCD,q_mass_rcd p hp]
  have h_univ (w : Fin 4→Fin k) : mass p univ w=p w := by
    unfold mass
    have e : (univ.filter fun y : Fin 4→Fin k => ∀ i∈(univ : Finset (Fin 4)), y i=w i) = {w} := by
      ext y
      simp [funext_iff]
    rw [e, sum_singleton]
  rw [h_univ]
  unfold q
  by_cases hN : mass p {2,3} (restrict4 x)=0
  · have hA : p (restrict4 x)=0 := le_antisymm (hN ▸ m_self p hp {2,3} (restrict4 x)) (hp _)
    simp [hN,hA]
  · field_simp

end
end EntropyCopy
open Finset
namespace EntropyCopy
open EntropySubmod

noncomputable def marginal {α β : Type*} [Fintype α] (p : α → ℝ) (f : α → β) (b : β) : ℝ := by
  classical
  exact ∑ x ∈ univ.filter (fun x => f x = b), p x

theorem sum_marginal {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : α → β) (g : β → ℝ) :
    ∑ x, p x * g (f x) = ∑ b, marginal p f b * g b := by
  classical
  calc
    _ = ∑ b, ∑ x, if f x = b then p x * g b else 0 := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp
    _ = _ := by
      apply sum_congr rfl
      intro b hb
      rw [← sum_filter, ← sum_mul]
      rfl

theorem marginal_comp {α β γ : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : α → β) (g : β → γ) (c : γ) :
    marginal p (g ∘ f) c = marginal (marginal p f) g c := by
  classical
  have h := sum_marginal p f (fun b => if g b = c then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, marginal, sum_filter, Function.comp_apply] using h

theorem entropy_eq_view {n k : ℕ} {β : Type*} [Fintype β]
    (p : (Fin n → Fin k) → ℝ) (S : Finset (Fin n)) (f : (Fin n → Fin k) → β)
    (hf : ∀ x y, f y = f x ↔ ∀ i ∈ S, y i = x i) :
    entropy p S = ∑ b, -(marginal p f b * Real.log (marginal p f b)) := by
  classical
  have he (x : Fin n → Fin k) : mass p S x = marginal p f (f x) := by
    unfold mass marginal
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, hf]
  unfold entropy
  simp only [he, ← mul_neg]
  rw [sum_marginal p f (fun b => -Real.log (marginal p f b))]

theorem entropy_congr_views {n m k : ℕ} {β : Type*} [Fintype β]
    (p : (Fin n → Fin k) → ℝ) (q : (Fin m → Fin k) → ℝ)
    (S : Finset (Fin n)) (T : Finset (Fin m))
    (f : (Fin n → Fin k) → β) (g : (Fin m → Fin k) → β)
    (hf : ∀ x y, f y = f x ↔ ∀ i ∈ S, y i = x i)
    (hg : ∀ x y, g y = g x ↔ ∀ i ∈ T, y i = x i)
    (hpq : ∀ b, marginal p f b = marginal q g b) :
    entropy p S = entropy q T := by
  rw [entropy_eq_view p S f hf, entropy_eq_view q T g hg]
  simp only [hpq]

theorem entropy_first4 {k : ℕ} (p : (Fin 4 → Fin k) → ℝ) (q : (Fin 5 → Fin k) → ℝ)
    (hfirst : ∀ w : Fin 4 → Fin k, marginal q (fun v : Fin 5 → Fin k => v ∘ Fin.castSucc) w = p w)
    (S : Finset (Fin 4)) :
    entropy q (S.map Fin.castSuccEmb) = entropy p S := by
  classical
  let pr (x : Fin 4 → Fin k) : S → Fin k := fun i => x i
  let pg (x : Fin 5 → Fin k) : S → Fin k := fun i => x (Fin.castSucc i)
  apply entropy_congr_views q p _ _ pg pr
  · intro x y
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact congrFun h ⟨j,hj⟩
    · intro h
      funext i
      exact h (Fin.castSucc i) (mem_map.mpr ⟨i, i.property, rfl⟩)
  · intro x y
    constructor
    · intro h i hi
      exact congrFun h ⟨i,hi⟩
    · intro h
      funext i
      exact h i i.property
  · intro b
    change marginal q (pr ∘ (fun v : Fin 5 → Fin k => v ∘ Fin.castSucc)) b = _
    rw [marginal_comp, show marginal q (fun v : Fin 5 → Fin k => v ∘ Fin.castSucc) = p from funext hfirst]

def origTriple {k : ℕ} (x : Fin 4 → Fin k) : Fin k × Fin k × Fin k := (x 0,x 2,x 3)
def copyTriple {k : ℕ} (x : Fin 5 → Fin k) : Fin k × Fin k × Fin k := (x 4,x 2,x 3)

theorem copy_marginal_project {k : ℕ} {β : Type*} [Fintype β]
    (p : (Fin 4 → Fin k) → ℝ) (q : (Fin 5 → Fin k) → ℝ)
    (hcopy : ∀ b, marginal q copyTriple b = marginal p origTriple b)
    (g : Fin k × Fin k × Fin k → β) (b : β) :
    marginal q (g ∘ copyTriple) b = marginal p (g ∘ origTriple) b := by
  rw [marginal_comp,marginal_comp,show marginal q copyTriple = marginal p origTriple from funext hcopy]

theorem entropy_copy_single {k : ℕ} (p : (Fin 4 → Fin k) → ℝ) (q : (Fin 5 → Fin k) → ℝ)
    (hcopy : ∀ b, marginal q copyTriple b = marginal p origTriple b) :
    entropy q {4} = entropy p {0} := by
  classical
  apply entropy_congr_views q p _ _ (Prod.fst ∘ copyTriple) (Prod.fst ∘ origTriple)
  · simp [copyTriple, Function.comp_def]
  · simp [origTriple, Function.comp_def]
  · exact copy_marginal_project p q hcopy Prod.fst

theorem entropy_copy_left {k : ℕ} (p : (Fin 4 → Fin k) → ℝ) (q : (Fin 5 → Fin k) → ℝ)
    (hcopy : ∀ b, marginal q copyTriple b = marginal p origTriple b) :
    entropy q {2,4} = entropy p {0,2} := by
  classical
  let g (z : Fin k × Fin k × Fin k) := (z.1,z.2.1)
  apply entropy_congr_views q p _ _ (g ∘ copyTriple) (g ∘ origTriple)
  · simp [copyTriple, Function.comp_def, g, and_comm]
  · simp [origTriple, Function.comp_def, g]
  · exact copy_marginal_project p q hcopy g

theorem entropy_copy_right {k : ℕ} (p : (Fin 4 → Fin k) → ℝ) (q : (Fin 5 → Fin k) → ℝ)
    (hcopy : ∀ b, marginal q copyTriple b = marginal p origTriple b) :
    entropy q {3,4} = entropy p {0,3} := by
  classical
  let g (z : Fin k × Fin k × Fin k) := (z.1,z.2.2)
  apply entropy_congr_views q p _ _ (g ∘ copyTriple) (g ∘ origTriple)
  · simp [copyTriple, Function.comp_def, g, and_comm]
  · simp [origTriple, Function.comp_def, g]
  · exact copy_marginal_project p q hcopy g

theorem entropy_copy_triple {k : ℕ} (p : (Fin 4 → Fin k) → ℝ) (q : (Fin 5 → Fin k) → ℝ)
    (hcopy : ∀ b, marginal q copyTriple b = marginal p origTriple b) :
    entropy q {2,3,4} = entropy p {0,2,3} := by
  classical
  apply entropy_congr_views q p _ _ copyTriple origTriple
  · simp [copyTriple, and_comm, and_left_comm, and_assoc]
  · simp [origTriple]
  · exact hcopy

end EntropyCopy
open Finset
namespace EntropyCopy
open EntropySubmod

theorem mass_full5 {k : ℕ} (q : (Fin 5 → Fin k) → ℝ) (x : Fin 5 → Fin k) :
    mass q {0,1,2,3,4} x = q x := by
  classical
  have hu : ({0,1,2,3,4} : Finset (Fin 5)) = univ := by decide +kernel
  rw [hu]
  unfold mass
  have he : (univ.filter fun y : Fin 5 → Fin k => ∀ i ∈ (univ : Finset (Fin 5)), y i = x i) = {x} := by
    ext y
    simp [funext_iff]
  rw [he, sum_singleton]

theorem entropy_independent {k : ℕ} (q : (Fin 5 → Fin k) → ℝ)
    (hq : ∀ x, 0 ≤ q x)
    (hf : ∀ x, q x * mass q {2,3} x = mass q {0,1,2,3} x * mass q {2,3,4} x) :
    entropy q {2,3,4} + entropy q {0,1,2,3} -
      entropy q {0,1,2,3,4} - entropy q {2,3} = 0 := by
  classical
  have ge (S : Finset (Fin 5)) (x : Fin 5 → Fin k) : q x ≤ mass q S x := by
    unfold mass
    exact single_le_sum (fun y _ => hq y) (mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩)
  let f (x : Fin 5 → Fin k) (S : Finset (Fin 5)) := -(q x * Real.log (mass q S x))
  have hx (x : Fin 5 → Fin k) :
      f x {2,3,4} + f x {0,1,2,3} - f x {0,1,2,3,4} - f x {2,3} = 0 := by
    by_cases h : q x = 0
    · simp [f,h]
    have hp : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm h)
    have hR (S : Finset (Fin 5)) : 0 < mass q S x := hp.trans_le (ge S x)
    have hlog := congrArg Real.log (hf x)
    rw [Real.log_mul (ne_of_gt hp) (ne_of_gt (hR _)),
      Real.log_mul (ne_of_gt (hR _)) (ne_of_gt (hR _))] at hlog
    dsimp only [f]
    rw [mass_full5]
    have hh := congrArg (fun r : ℝ => q x * r) hlog
    linarith only [hh]
  unfold entropy
  change (∑ x, f x {2,3,4}) + (∑ x, f x {0,1,2,3}) -
    (∑ x, f x {0,1,2,3,4}) - (∑ x, f x {2,3}) = 0
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_eq_zero fun x _ => hx x

end EntropyCopy

namespace EntropyCopy
open EntropySubmod Finset

theorem q_first_view {k : ℕ} (p : (Fin 4 → Fin k) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (w : Fin 4 → Fin k) :
    marginal (q p) (fun v : Fin 5 → Fin k => v ∘ Fin.castSucc) w = p w := by
  classical
  unfold marginal
  rw [sum_filter]
  calc
    _ = ∑ v : Fin 5→Fin k, if restrict4 v=w then q p v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : restrict4 v=w
      · have hv' : v ∘ Fin.castSucc = w := hv
        simp [hv,hv']
      · have hv' : v ∘ Fin.castSucc ≠ w := hv
        simp [hv,hv']
    _ = _ := q_projection p hp w

theorem q_triple_view {k : ℕ} (p : (Fin 4 → Fin k) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (b : Fin k × Fin k × Fin k) :
    marginal (q p) copyTriple b = marginal p origTriple b := by
  classical
  let x : Fin 5 → Fin k := ![b.1,b.1,b.2.1,b.2.2,b.1]
  have left : marginal (q p) copyTriple b = mass (q p) {2,3,4} x := by
    unfold marginal mass
    congr 1
    ext y
    simp [Set.mem_setOf_eq, copyTriple, x, and_comm, and_left_comm, and_assoc, Prod.ext_iff]
  have right : marginal p origTriple b = mass p {0,2,3} (replaceA (restrict4 x) (x 4)) := by
    unfold marginal mass
    congr 1
    ext y
    simp [Set.mem_setOf_eq, origTriple, replaceA, restrict4, x, Prod.ext_iff]
  rw [left, right, q_mass_rcd p hp]

end EntropyCopy

namespace ZhangYeungAssembly
open EntropySubmod

theorem algebra5 (H : Finset (Fin 5) → ℝ)
    (hsub : ∀ S T : Finset (Fin 5), H (S ∪ T) + H (S ∩ T) ≤ H S + H T)
    (hR : H {4} = H {0})
    (hCR : H {2,4} = H {0,2})
    (hDR : H {3,4} = H {0,3})
    (hCDR : H {2,3,4} = H {0,2,3})
    (hInd : H {2,3,4} + H {0,1,2,3} - H {0,1,2,3,4} - H {2,3} = 0) :
    2 * (H {2} + H {3} - H {2,3} - H ∅) ≤
     (H {0} + H {1} - H {0,1} - H ∅) + (H {0} + H {2,3} - H {0,2,3} - H ∅) + 3 * (H {0,2} + H {0,3} - H {0,2,3} - H {0}) + (H {1,2} + H {1,3} - H {1,2,3} - H {1}) := by
  classical
  have h0 := hsub {0,4} {1,4}
  have hu0 : ({0,4} : Finset (Fin 5)) ∪ {1,4} = {0,1,4} := by decide +kernel
  have hi0 : ({0,4} : Finset (Fin 5)) ∩ {1,4} = {4} := by decide +kernel
  rw [hu0, hi0] at h0
  have h1 := hsub {0,2} {2,4}
  have hu1 : ({0,2} : Finset (Fin 5)) ∪ {2,4} = {0,2,4} := by decide +kernel
  have hi1 : ({0,2} : Finset (Fin 5)) ∩ {2,4} = {2} := by decide +kernel
  rw [hu1, hi1] at h1
  have h2 := hsub {0,3} {3,4}
  have hu2 : ({0,3} : Finset (Fin 5)) ∪ {3,4} = {0,3,4} := by decide +kernel
  have hi2 : ({0,3} : Finset (Fin 5)) ∩ {3,4} = {3} := by decide +kernel
  rw [hu2, hi2] at h2
  have h3 := hsub {0,1,2,3} {1,2,3,4}
  have hu3 : ({0,1,2,3} : Finset (Fin 5)) ∪ {1,2,3,4} = {0,1,2,3,4} := by decide +kernel
  have hi3 : ({0,1,2,3} : Finset (Fin 5)) ∩ {1,2,3,4} = {1,2,3} := by decide +kernel
  rw [hu3, hi3] at h3
  have h4 := hsub {1,2} {2,4}
  have hu4 : ({1,2} : Finset (Fin 5)) ∪ {2,4} = {1,2,4} := by decide +kernel
  have hi4 : ({1,2} : Finset (Fin 5)) ∩ {2,4} = {2} := by decide +kernel
  rw [hu4, hi4] at h4
  have h5 := hsub {1,3} {3,4}
  have hu5 : ({1,3} : Finset (Fin 5)) ∪ {3,4} = {1,3,4} := by decide +kernel
  have hi5 : ({1,3} : Finset (Fin 5)) ∩ {3,4} = {3} := by decide +kernel
  rw [hu5, hi5] at h5
  have h6 := hsub {0,1,2,3} {0,2,3,4}
  have hu6 : ({0,1,2,3} : Finset (Fin 5)) ∪ {0,2,3,4} = {0,1,2,3,4} := by decide +kernel
  have hi6 : ({0,1,2,3} : Finset (Fin 5)) ∩ {0,2,3,4} = {0,2,3} := by decide +kernel
  rw [hu6, hi6] at h6
  have h7 := hsub {0,2,4} {0,3,4}
  have hu7 : ({0,2,4} : Finset (Fin 5)) ∪ {0,3,4} = {0,2,3,4} := by decide +kernel
  have hi7 : ({0,2,4} : Finset (Fin 5)) ∩ {0,3,4} = {0,4} := by decide +kernel
  rw [hu7, hi7] at h7
  have h8 := hsub {1,2,4} {1,3,4}
  have hu8 : ({1,2,4} : Finset (Fin 5)) ∪ {1,3,4} = {1,2,3,4} := by decide +kernel
  have hi8 : ({1,2,4} : Finset (Fin 5)) ∩ {1,3,4} = {1,4} := by decide +kernel
  rw [hu8, hi8] at h8
  have h9 := hsub {0,1,2,3} {0,1,3,4}
  have hu9 : ({0,1,2,3} : Finset (Fin 5)) ∪ {0,1,3,4} = {0,1,2,3,4} := by decide +kernel
  have hi9 : ({0,1,2,3} : Finset (Fin 5)) ∩ {0,1,3,4} = {0,1,3} := by decide +kernel
  rw [hu9, hi9] at h9
  have h10 := hsub {0,1,3} {0,1,4}
  have hu10 : ({0,1,3} : Finset (Fin 5)) ∪ {0,1,4} = {0,1,3,4} := by decide +kernel
  have hi10 : ({0,1,3} : Finset (Fin 5)) ∩ {0,1,4} = {0,1} := by decide +kernel
  rw [hu10, hi10] at h10
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hR, hCR, hDR, hCDR, hInd]

theorem transfer4 {k : ℕ} (p : (Fin 4 → Fin k) → ℝ) (q : (Fin 5 → Fin k) → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hm : ∑ x, q x = 1)
    (hOrig : ∀ S : Finset (Fin 4),
      entropy q (S.map Fin.castSuccEmb) = entropy p S)
    (hR : entropy q {4} = entropy p {0})
    (hCR : entropy q {2,4} = entropy p {0,2})
    (hDR : entropy q {3,4} = entropy p {0,3})
    (hCDR : entropy q {2,3,4} = entropy p {0,2,3})
    (hInd : entropy q {2,3,4} + entropy q {0,1,2,3} -
      entropy q {0,1,2,3,4} - entropy q {2,3} = 0) :
    let H := entropy p
    2 * (H {2} + H {3} - H {2,3} - H ∅) ≤
     (H {0} + H {1} - H {0,1} - H ∅) + (H {0} + H {2,3} - H {0,2,3} - H ∅) + 3 * (H {0,2} + H {0,3} - H {0,2,3} - H {0}) + (H {1,2} + H {1,3} - H {1,2,3} - H {1}) := by
  dsimp only
  classical
  have hm0 : (∅ : Finset (Fin 4)).map Fin.castSuccEmb = (∅ : Finset (Fin 5)) := by decide +kernel
  have he0 : entropy q ∅ = entropy p ∅ := by
    rw [← hm0]
    exact hOrig ∅
  have hm1 : ({0} : Finset (Fin 4)).map Fin.castSuccEmb = ({0} : Finset (Fin 5)) := by decide +kernel
  have he1 : entropy q {0} = entropy p {0} := by
    rw [← hm1]
    exact hOrig {0}
  have hm2 : ({1} : Finset (Fin 4)).map Fin.castSuccEmb = ({1} : Finset (Fin 5)) := by decide +kernel
  have he2 : entropy q {1} = entropy p {1} := by
    rw [← hm2]
    exact hOrig {1}
  have hm3 : ({2} : Finset (Fin 4)).map Fin.castSuccEmb = ({2} : Finset (Fin 5)) := by decide +kernel
  have he3 : entropy q {2} = entropy p {2} := by
    rw [← hm3]
    exact hOrig {2}
  have hm4 : ({3} : Finset (Fin 4)).map Fin.castSuccEmb = ({3} : Finset (Fin 5)) := by decide +kernel
  have he4 : entropy q {3} = entropy p {3} := by
    rw [← hm4]
    exact hOrig {3}
  have hm5 : ({0,1} : Finset (Fin 4)).map Fin.castSuccEmb = ({0,1} : Finset (Fin 5)) := by decide +kernel
  have he5 : entropy q {0,1} = entropy p {0,1} := by
    rw [← hm5]
    exact hOrig {0,1}
  have hm6 : ({2,3} : Finset (Fin 4)).map Fin.castSuccEmb = ({2,3} : Finset (Fin 5)) := by decide +kernel
  have he6 : entropy q {2,3} = entropy p {2,3} := by
    rw [← hm6]
    exact hOrig {2,3}
  have hm7 : ({0,2,3} : Finset (Fin 4)).map Fin.castSuccEmb = ({0,2,3} : Finset (Fin 5)) := by decide +kernel
  have he7 : entropy q {0,2,3} = entropy p {0,2,3} := by
    rw [← hm7]
    exact hOrig {0,2,3}
  have hm8 : ({0,2} : Finset (Fin 4)).map Fin.castSuccEmb = ({0,2} : Finset (Fin 5)) := by decide +kernel
  have he8 : entropy q {0,2} = entropy p {0,2} := by
    rw [← hm8]
    exact hOrig {0,2}
  have hm9 : ({0,3} : Finset (Fin 4)).map Fin.castSuccEmb = ({0,3} : Finset (Fin 5)) := by decide +kernel
  have he9 : entropy q {0,3} = entropy p {0,3} := by
    rw [← hm9]
    exact hOrig {0,3}
  have hm10 : ({1,2} : Finset (Fin 4)).map Fin.castSuccEmb = ({1,2} : Finset (Fin 5)) := by decide +kernel
  have he10 : entropy q {1,2} = entropy p {1,2} := by
    rw [← hm10]
    exact hOrig {1,2}
  have hm11 : ({1,3} : Finset (Fin 4)).map Fin.castSuccEmb = ({1,3} : Finset (Fin 5)) := by decide +kernel
  have he11 : entropy q {1,3} = entropy p {1,3} := by
    rw [← hm11]
    exact hOrig {1,3}
  have hm12 : ({1,2,3} : Finset (Fin 4)).map Fin.castSuccEmb = ({1,2,3} : Finset (Fin 5)) := by decide +kernel
  have he12 : entropy q {1,2,3} = entropy p {1,2,3} := by
    rw [← hm12]
    exact hOrig {1,2,3}
  have h5 := algebra5 (entropy q) (fun S T => submodular 5 k q S T hq hm)
    (hR.trans he1.symm) (hCR.trans he8.symm) (hDR.trans he9.symm) (hCDR.trans he7.symm) hInd
  rw [he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12] at h5
  exact h5

end ZhangYeungAssembly

namespace ZhangYeungAssembly

theorem frozen_of_main
    (hmain : ∀ (k : ℕ) (p : (Fin 4 → Fin k) → ℝ),
      (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
      let H := EntropySubmod.entropy p
    2 * (H {2} + H {3} - H {2,3} - H ∅) ≤
     (H {0} + H {1} - H {0,1} - H ∅) + (H {0} + H {2,3} - H {0,2,3} - H ∅) + 3 * (H {0,2} + H {0,3} - H {0,2,3} - H {0}) + (H {1,2} + H {1,3} - H {1,2,3} - H {1})) : (by
  classical
  exact
    let H : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Finset (Fin n) → ℝ :=
      fun n k p S => ∑ x : Fin n → Fin k,
        -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))
    let Dist : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Prop :=
      fun n k p => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    let I : (k : ℕ) → ((Fin 4 → Fin k) → ℝ) → Finset (Fin 4) → Finset (Fin 4) → Finset (Fin 4) → ℝ :=
      fun k p X Y Z => H 4 k p (X ∪ Z) + H 4 k p (Y ∪ Z) - H 4 k p (X ∪ Y ∪ Z) - H 4 k p Z
    let V : (k : ℕ) → ((Fin 4 → Fin k) → ℝ) → ℝ :=
      fun k p => I k p {0} {1} ∅ - I k p {0} {1} {2} - I k p {0} {1} {3} - I k p {2} {3} ∅
    ∀ (k : ℕ) (p : (Fin 4 → Fin k) → ℝ), Dist 4 k p → 2 * I k p {2} {3} ∅ ≤ I k p {0} {1} ∅ + I k p {0} {2, 3} ∅ + 3 * I k p {2} {3} {0} + I k p {2} {3} {1}) := by

  classical
  dsimp only
  intro k p hp
  have hh := hmain k p hp.1 hp.2
  dsimp only at hh
  let H := EntropySubmod.entropy p
  change 2 * (H ({2} ∪ ∅) + H ({3} ∪ ∅) - H ({2} ∪ {3} ∪ ∅) - H ∅) ≤
    (H ({0} ∪ ∅) + H ({1} ∪ ∅) - H ({0} ∪ {1} ∪ ∅) - H ∅) +
    (H ({0} ∪ ∅) + H ({2,3} ∪ ∅) - H ({0} ∪ {2,3} ∪ ∅) - H ∅) +
    3 * (H ({2} ∪ {0}) + H ({3} ∪ {0}) - H ({2} ∪ {3} ∪ {0}) - H {0}) +
    (H ({2} ∪ {1}) + H ({3} ∪ {1}) - H ({2} ∪ {3} ∪ {1}) - H {1})
  simp only [Finset.union_empty]
  have huz0 : ({2} ∪ {3} ∪ {0} : Finset (Fin 4)) = {0,2,3} := by decide +kernel
  have huz1 : ({2} ∪ {3} ∪ {1} : Finset (Fin 4)) = {1,2,3} := by decide +kernel
  have huz2 : ({0} ∪ {2,3} : Finset (Fin 4)) = {0,2,3} := by decide +kernel
  have huz3 : ({2} ∪ {3} : Finset (Fin 4)) = {2,3} := by decide +kernel
  have huz4 : ({0} ∪ {1} : Finset (Fin 4)) = {0,1} := by decide +kernel
  have huz5 : ({2} ∪ {0} : Finset (Fin 4)) = {0,2} := by decide +kernel
  have huz6 : ({3} ∪ {0} : Finset (Fin 4)) = {0,3} := by decide +kernel
  have huz7 : ({2} ∪ {1} : Finset (Fin 4)) = {1,2} := by decide +kernel
  have huz8 : ({3} ∪ {1} : Finset (Fin 4)) = {1,3} := by decide +kernel
  rw [huz0, huz1, huz2, huz3, huz4, huz5, huz6, huz7, huz8]
  exact hh

end ZhangYeungAssembly

theorem Conjectures.InfoInequalities.ZhangYeung : (by
  classical
  exact
    let H : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Finset (Fin n) → ℝ :=
      fun n k p S => ∑ x : Fin n → Fin k,
        -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))
    let Dist : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Prop :=
      fun n k p => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    let I : (k : ℕ) → ((Fin 4 → Fin k) → ℝ) → Finset (Fin 4) → Finset (Fin 4) → Finset (Fin 4) → ℝ :=
      fun k p X Y Z => H 4 k p (X ∪ Z) + H 4 k p (Y ∪ Z) - H 4 k p (X ∪ Y ∪ Z) - H 4 k p Z
    let V : (k : ℕ) → ((Fin 4 → Fin k) → ℝ) → ℝ :=
      fun k p => I k p {0} {1} ∅ - I k p {0} {1} {2} - I k p {0} {1} {3} - I k p {2} {3} ∅
    ∀ (k : ℕ) (p : (Fin 4 → Fin k) → ℝ), Dist 4 k p → 2 * I k p {2} {3} ∅ ≤ I k p {0} {1} ∅ + I k p {0} {2, 3} ∅ + 3 * I k p {2} {3} {0} + I k p {2} {3} {1}) := by
  apply ZhangYeungAssembly.frozen_of_main
  intro k p hp hm
  let q := EntropyCopy.q p
  have hfirst := EntropyCopy.q_first_view p hp
  have hcopy := EntropyCopy.q_triple_view p hp
  exact ZhangYeungAssembly.transfer4 p q (EntropyCopy.q_nonneg p hp) (EntropyCopy.q_sum p hp hm)
    (EntropyCopy.entropy_first4 p q hfirst)
    (EntropyCopy.entropy_copy_single p q hcopy)
    (EntropyCopy.entropy_copy_left p q hcopy)
    (EntropyCopy.entropy_copy_right p q hcopy)
    (EntropyCopy.entropy_copy_triple p q hcopy)
    (EntropyCopy.entropy_independent q (EntropyCopy.q_nonneg p hp) (EntropyCopy.q_factor p hp))
