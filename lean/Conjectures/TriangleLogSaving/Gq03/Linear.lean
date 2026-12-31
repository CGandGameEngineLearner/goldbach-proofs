import Conjectures.TriangleLogSaving.Gq03.Board
import Conjectures.TriangleLogSaving.Gq03.BResolve

-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our private GL06 Linear, using our GR05 mirror arena and shift symmetry.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace StarAP
open Crown EngineA

private def atom (i : Fin 4) (d t : ℤ) : ℝ :=
  if i = 0 then (if t = d then 1 else 0) else (if t = d then 1 else 0) + (if t = -d then 1 else 0)

private def kernel4 (v : V) (b : Fin 4 → ℝ) (t : ℤ) :=
  ∑ i, b i * atom i (D v i) t

private lemma kernelCol (v : V) (b : Fin 4 → ℝ) (Z : Finset ℤ) (z : ℤ) :
    ∑ x ∈ Z, kernel4 v b (z-x) = ∑ i, b i * mark Z v i z := by
  unfold kernel4
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  congr 1
  have h (x d : ℤ) : z-x=d ↔ x=z-d := by omega
  by_cases hi : i = 0
  · subst i
    simp [atom,h,mark,show D v 0 = 0 from rfl]
  simp only [atom,hi,↓reduceIte,h,sub_neg_eq_add,sum_add_distrib,sum_ite_eq',mark,col]

private lemma away4 (v : V) (b : Fin 4 → ℝ) (t : ℤ) (ht : t ∉ arms v) :
    kernel4 v b t = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have h : t ≠ D v i := fun e => ht (mem_union_left _
    (mem_image.mpr ⟨i,mem_univ _,e.symm⟩))
  have k : t ≠ -D v i := fun e => ht (mem_union_right _
    (mem_image.mpr ⟨i,mem_univ _,e.symm⟩))
  simp [atom,h,k]

private lemma even4 (v : V) (b : Fin 4 → ℝ) (t : ℤ) :
    kernel4 v b (-t) = kernel4 v b t := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · subst i
    simp [atom,show D v 0 = 0 from rfl]
  simp only [atom,hi,↓reduceIte, neg_eq_iff_eq_neg, neg_neg, add_comm]

private lemma recover4 (v : V) (hp : ∀ i, 0 ≤ D v i) (hi : Function.Injective (D v))
    (f : ℤ → ℝ) (hf : ∀ t, f (-t) = f t) (h0 : ∀ t, f t ≠ 0 → t ∈ arms v) :
    ∀ t, f t = kernel4 v (fun i => f (D v i)) t := by
  have h (j : Fin 4) : f (D v j) = kernel4 v (fun i => f (D v i)) (D v j) := by
    unfold kernel4
    rw [sum_eq_single j]
    · by_cases hj : j = 0
      · simp [atom,hj]
      have hn : D v j ≠ -D v j := by
        have := hp j
        have := hi.ne hj
        have : D v 0 = 0 := rfl
        omega
      simp [atom,hj,hn]
    · intro i _ hij
      have hn : D v j ≠ -D v i := by
        have := hp i
        have := hp j
        have := hi.ne hij
        omega
      simp [atom,hi.ne hij.symm,hn]
    simp
  intro t
  by_cases ht : t ∈ arms v
  · rcases mem_union.mp ht with ht|ht
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact h i
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rw [hf, even4, h i]
  rw [away4 _ _ t ht]
  exact by_contra fun hn => ht (h0 _ hn)

theorem linear {v : V} {C : Finset ℤ} {a : ℤ} {n : ℕ} {E : Finset ℕ}
    (hd : ∀ i, D v i % 5 = 0)
    (hp : 0 < D v 1 ∧ 6*D v 1 < D v 2 ∧ 6*D v 2 < D v 3 ∧ 6*D v 3 < S v)
    (hc : 2 ≤ C.card) (ha : a % 5 = 4) (hm : ∀ x ∈ C, x % 5 = 1)
    (he : ∀ x ∈ mirror n E, x % 5 ≠ 0)
    (cover : ∀ t : ℤ, (∀ x ∈ C, x+t ∈ mirror n E) → t ∈ arms v)
    (lift : ∀ x ∈ insert a C, ∀ d ∈ arms v, x+d ∈ mirror n E)
    (w : ℕ → ℝ) (hw : ∀ z ∈ E, 0 ≤ w z) :
    sym (insert a C) (liftW n E w) ↔
     ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧
       ∀ z ∈ E, w z = ∑ i, b i * mark (insert a C) v i ((n:ℤ)-z) := by
  have dz : D v 0 = 0 := rfl
  have pos (i : Fin 4) : 0 ≤ D v i := by fin_cases i <;> norm_num <;> omega
  have inj : Function.Injective (D v) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h ⊢ <;> omega
  have hmod : ∀ x ∈ arms v, x % 5 = 0 := by
    simp only [arms,mem_union,mem_image,mem_univ,true_and]
    rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact hd i
    have := hd i
    omega
  have hs : ∀ x ∈ arms v, -x ∈ arms v := by
    simp only [arms,mem_union,mem_image,mem_univ,true_and]
    rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact Or.inr ⟨i,rfl⟩
    exact Or.inl ⟨i,(neg_neg _).symm⟩
  have eq (z : ℕ) (hz : z ∈ E) : liftW n E w ((n:ℤ)-z) = w z := by
    rw [liftW,ite_eq_left (show (n:ℤ)-z ∈ mirror n E from ⟨z,hz,rfl⟩)]
    simp [face]
  have hn (z) : 0 ≤ liftW n E w z := by
    by_cases h : z ∈ mirror n E
    · obtain ⟨y,hy,rfl⟩ := h
      rw [eq y hy]
      exact hw y hy
    simp [liftW,h]
  have h0 (z) (h : liftW n E w z ≠ 0) : z ∈ mirror n E :=
    by_contra fun he => h (ite_eq_right he)
  rw [resolve C (arms v) a _ hc ha hm hmod hs he cover _ hn h0]
  constructor
  · rintro ⟨f,hf,hev,hf0,heq⟩
    refine ⟨fun i => f (D v i),fun i => hf _,fun z hz => ?_⟩
    rw [← eq z hz,heq,← kernelCol]
    exact sum_congr rfl fun x _ => recover4 v pos inj f hev hf0 _
  rintro ⟨b,hb,hb'⟩
  refine ⟨kernel4 v b,?_,even4 v b,fun t h => by_contra fun hn => h (away4 _ _ _ hn),?_⟩
  · intro t
    refine sum_nonneg fun i _ => mul_nonneg (hb i) ?_
    unfold atom
    split_ifs <;> norm_num
  intro z
  by_cases hz : z ∈ mirror n E
  · obtain ⟨y,hy,rfl⟩ := hz
    rw [eq y hy,kernelCol,hb' y hy]
  rw [liftW,ite_eq_right hz]
  exact (sum_eq_zero fun x hx => away4 v b (z-x) fun h =>
    hz (by simpa using lift x hx _ h)).symm

end StarAP
