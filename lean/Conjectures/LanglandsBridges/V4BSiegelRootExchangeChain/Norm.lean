import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Reg
import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Comm
namespace BR
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

private theorem normDown {i j : Fin m} {C B : Masks m} (hC : Reg C)
    (hi : (i,j) ∈ C.1) (hB : B = (C.1 \ {(i,j)},C.2)) (u v : Fin m)
    (ho : (u ≤ i ∧ v ≤ j) ∨ (u ≤ j ∧ v ≤ i))
    (h : u.val + v.val < i.val + j.val) (s : R) (g : G m R)
    (he : g.val = 1 + s • P u v) : g ∈ H B := by
  have hmem (a b : Fin m) (hab : a < b) (ha : (a ≤ i ∧ b ≤ j) ∨ (a ≤ j ∧ b ≤ i))
      (ht : a.val+b.val < i.val+j.val) : (a,b) ∈ B.1 := by
    subst B
    constructor
    · rcases ha with ha|ha
      · exact hC.down i j a b (Or.inl hi) ha.1 ha.2 hab
      · exact hC.down j i a b (Or.inr hi) ha.1 ha.2 hab
    · intro heq
      change (a,b) = (i,j) at heq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      omega
  rcases lt_trichotomy u v with huv|huv|huv
  · exact Subgroup.subset_closure (show gen B g from
      ⟨u,v,s,huv,Or.inr (Or.inl ⟨hmem u v huv ho h,he⟩)⟩)
  · subst v
    rw [Pdiag,smul_zero,add_zero] at he
    rw [show g = 1 from Units.ext he]
    exact Subgroup.one_mem _
  · rw [Pneg u v,smul_neg,← neg_smul] at he
    exact Subgroup.subset_closure (show gen B g from
      ⟨v,u,-s,huv,Or.inr (Or.inl ⟨hmem v u huv (by omega) (by omega),he⟩)⟩)

private theorem normUp {i j : Fin m} {C B : Masks m} (hC : Reg C)
    (hi : (i,j) ∈ C.2) (hB : B = (C.1,C.2 \ {(i,j)})) (u v : Fin m)
    (ho : (i ≤ u ∧ j ≤ v) ∨ (j ≤ u ∧ i ≤ v))
    (h : i.val + j.val < u.val + v.val) (s : R) (g : G m R)
    (he : g.val = 1 + s • N u v) : g ∈ H B := by
  have hmem (a b : Fin m) (hab : a < b) (ha : (i ≤ a ∧ j ≤ b) ∨ (j ≤ a ∧ i ≤ b))
      (ht : i.val+j.val < a.val+b.val) : (a,b) ∈ B.2 := by
    subst B
    constructor
    · rcases ha with ha|ha
      · exact hC.up i j a b (Or.inl hi) ha.1 ha.2 hab
      · exact hC.up j i a b (Or.inr hi) ha.1 ha.2 hab
    · intro heq
      change (a,b) = (i,j) at heq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      omega
  rcases lt_trichotomy u v with huv|huv|huv
  · exact Subgroup.subset_closure (show gen B g from
      ⟨u,v,s,huv,Or.inr (Or.inr ⟨hmem u v huv ho h,he⟩)⟩)
  · subst v
    rw [Ndiag,smul_zero,add_zero] at he
    rw [show g = 1 from Units.ext he]
    exact Subgroup.one_mem _
  · rw [Nneg u v,smul_neg,← neg_smul] at he
    exact Subgroup.subset_closure (show gen B g from
      ⟨v,u,-s,huv,Or.inr (Or.inr ⟨hmem v u huv (by omega) (by omega),he⟩)⟩)


private theorem normCross {i j a b : Fin m} (hij : i < j) (hab : a < b) {C : Masks m}
    (B : Masks m) (hC : Reg C) (hi : (i,j) ∈ C.1) (ha : (a,b) ∈ C.2)
    (s t : R) (x y : G m R) (hx : x.val = 1+s • P i j) (hy : y.val = 1+t • N a b) :
    x*y*x⁻¹*y⁻¹ ∈ H B := by
  have hne : (i,j) ≠ (a,b) := by
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hh := hC.cross i j j i (.inl hi) (.inr ha) le_rfl
    omega
  have h := PN i j a b hij hab hne s t x y hx hy
  have root (u v : Fin m) (hu : u.val + 1 < v.val) (r : R)
      (he : (x*y*x⁻¹*y⁻¹).val = 1 + r • A u v) : x*y*x⁻¹*y⁻¹ ∈ H B :=
    Subgroup.subset_closure (show gen B _ from ⟨u,v,r,by omega,.inl he⟩)
  split at h
  · rename_i h₁
    exact root i a (hC.cross i j b a (.inl hi) (.inr ha) h₁.ge) (s*t) h
  · split at h
    · rename_i h₂
      rw [smul_neg,← neg_smul] at h
      exact root i b (hC.cross i j a b (.inl hi) (.inl ha) h₂.ge) (-(s*t)) h
    · split at h
      · rename_i h₃
        rw [smul_neg,← neg_smul] at h
        exact root j a (hC.cross j i b a (.inr hi) (.inr ha) h₃.ge) (-(s*t)) h
      · split at h
        · rename_i h₄
          exact root j b (hC.cross j i a b (.inr hi) (.inl ha) h₄.ge) (s*t) h
        · rw [smul_zero,add_zero] at h
          rw [show x*y*x⁻¹*y⁻¹ = 1 from Units.ext h]
          exact Subgroup.one_mem _

theorem normP {i j : Fin m} (hij : i < j) {C B : Masks m} (hC : Reg C)
    (hi : (i,j) ∈ C.1) (hB : B = (C.1 \ {(i,j)},C.2))
    (s : R) (x : G m R) (hx : x.val = 1+s • P i j) (y : G m R) (hy : gen B y) :
    x*y*x⁻¹ ∈ H B := by
  have hy' : y ∈ H B := Subgroup.subset_closure hy
  suffices h : x*y*x⁻¹*y⁻¹ ∈ H B by simpa using (H B).mul_mem h hy'
  obtain ⟨a,b,t,hab,he|⟨_,he⟩|⟨ha,he⟩⟩ := hy
  · have h := PA i j a b hij hab s t x y hx he
    split at h
    · rw [smul_neg,← neg_smul] at h
      exact normDown hC hi hB a j (by omega) (by omega) (-(s*t)) _ h
    · split at h
      · exact normDown hC hi hB a i (by omega) (by omega) (s*t) _ h
      · rw [smul_zero,add_zero] at h
        rw [show x*y*x⁻¹*y⁻¹ = 1 from Units.ext h]
        exact Subgroup.one_mem _
  · rw [show x*y*x⁻¹*y⁻¹ = 1 from Units.ext (PP i j a b hij hab s t x y hx he)]
    exact Subgroup.one_mem _
  · subst B
    exact normCross hij hab _ hC hi ha s t x y hx he

theorem normN {i j : Fin m} (hij : i < j) {C B : Masks m} (hC : Reg C)
    (hi : (i,j) ∈ C.2) (hB : B = (C.1,C.2 \ {(i,j)}))
    (s : R) (x : G m R) (hx : x.val = 1+s • N i j) (y : G m R) (hy : gen B y) :
    x*y*x⁻¹ ∈ H B := by
  have hy' : y ∈ H B := Subgroup.subset_closure hy
  suffices h : x*y*x⁻¹*y⁻¹ ∈ H B by simpa using (H B).mul_mem h hy'
  obtain ⟨a,b,t,hab,he|⟨ha,he⟩|⟨_,he⟩⟩ := hy
  · have h := NA i j a b hij hab s t x y hx he
    split at h
    · exact normUp hC hi hB b j (by omega) (by omega) (s*t) _ h
    · split at h
      · rw [smul_neg,← neg_smul] at h
        exact normUp hC hi hB b i (by omega) (by omega) (-(s*t)) _ h
      · rw [smul_zero,add_zero] at h
        rw [show x*y*x⁻¹*y⁻¹ = 1 from Units.ext h]
        exact Subgroup.one_mem _
  · rw [show x*y*x⁻¹*y⁻¹ = (y*x*y⁻¹*x⁻¹)⁻¹ by group]
    apply Subgroup.inv_mem
    subst B
    exact normCross hab hij _ hC ha hi t s y x he hx
  · rw [show x*y*x⁻¹*y⁻¹ = 1 from Units.ext (NN i j a b hij hab s t x y hx he)]
    exact Subgroup.one_mem _

end BR
