import Mathlib

set_option maxHeartbeats 2000000 in
theorem Conjectures.SampleCompression.DisjointProductBudget : (by
  classical
  let good (X : Type) (e : Finset X → X → ℝ) (K : Finset X) :=
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (U : I → Finset X),
      (∀ i, U i ⊆ K) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∀ x, ∑ i, p i * e (U i) x ≤ 1/2
  let both (X Y : Type) (e : Finset X → X → ℝ) (f : Finset Y → Y → ℝ)
      (K : Finset X) (L : Finset Y) :=
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (U : I → Finset X) (V : I → Finset Y),
      (∀ i, U i ⊆ K) ∧ (∀ i, V i ⊆ L) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ x, ∑ i, p i * e (U i) x ≤ 1/2) ∧ ∀ y, ∑ i, p i * f (V i) y ≤ 1/2
  exact ∀ (X Y : Type) (e : Finset X → X → ℝ) (f : Finset Y → Y → ℝ)
    (a b : ℕ), IsLeast {k | ∃ K, good X e K ∧ K.card = k} a →
    IsLeast {k | ∃ L, good Y f L ∧ L.card = k} b →
    IsLeast {k | ∃ K L, both X Y e f K L ∧ K.card + L.card = k} (a+b)) := by
  classical
  intro good both X Y e f a b hx hy
  constructor
  · obtain ⟨K,⟨I,ii,p,U,uk,pos,sp,ue⟩,ck⟩ := hx.1
    obtain ⟨L,⟨J,jj,q,V,vl,nn,sq,vf⟩,cl⟩ := hy.1
    refine ⟨K,L,⟨I × J,inferInstance,fun z => p z.1 * q z.2,fun z => U z.1,fun z => V z.2,
      fun z => uk _,fun z => vl _,fun z => mul_nonneg (pos _) (nn _),?_,?_,?_⟩,by rw [ck,cl]⟩
    · rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum,sq,mul_one,sp]
    · intro x
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_mul,← Finset.mul_sum,sq,mul_one]
      exact ue x
    · intro y
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      simp only [← Finset.sum_mul,sp,one_mul]
      exact vf y
  · rintro k ⟨K,L,⟨I,ii,p,U,V,u,v,h,s,f1,f2⟩,rfl⟩
    exact Nat.add_le_add (hx.2 (show K.card ∈ {m | ∃ D, good X e D ∧ D.card = m} from
      ⟨K,⟨I,ii,p,U,u,h,s,f1⟩,rfl⟩)) (hy.2 (show L.card ∈ {m | ∃ D, good Y f D ∧ D.card = m} from
      ⟨L,⟨I,ii,p,V,v,h,s,f2⟩,rfl⟩))
