import Conjectures.TriangleLogSaving.Eg05.PairSum

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05

variable {M W k j : ℕ} {A B : Side} {U V : Box} {x y : Twin} {u v : Vec}

def Side.whole (A : Side) : Band := ⟨A.ds,A.gs,A.fs⟩

lemma Valid.whole_fit (h : Valid A M W) : Fit A.whole M W := by
  exact ⟨h.d,h.g,fun _ hp => h.b _ (mem_union_right _ hp),
    fun _ hp _ hq => h.db _ hp _ (mem_union_right _ hq),
    fun _ hp _ hq => h.gb _ hp _ (mem_union_right _ hq),h.dg⟩

lemma Valid.solve_zero (h : Valid A M W) (s : Span M W) (p : PairSize W j k)
    (hk : k.Prime) (hj : j.Prime) (hx : x ∈ A.twins) (hu : u ∈ A.sol j k 0 x) :
    j = k ∧ x.1 = x.2 ∧ u.2.1 = u.2.2 := by
  obtain ⟨hv,hl⟩ := mem_filter.mp hu
  have h0 : j * prod3 (x.1,u.2.1) = k * prod3 (x.2,u.2.2) := by
    simp only [line,zero_mul,sub_zero,sub_eq_zero] at hl
    simp only [prod3,← mul_assoc]
    exact_mod_cast hl
  have hn : (prod3 (x.1,u.2.1)).Coprime k :=
    (((h.Dmem hx).coprime s p.bp p.bl).mul_left ((h.Gmem hx).coprime s p.bp p.bl)).mul_left
      ((h.Fmem hv).coprime s p.bp p.bl)
  have hjk : j = k := ((Nat.prime_dvd_prime_iff_eq hk hj).mp
    (hn.symm.dvd_of_dvd_mul_right (h0.symm ▸ dvd_mul_right k (prod3 (x.2,u.2.2))))).symm
  have hx' : (x.1,u.2.1) ∈ A.whole.terms := by
    obtain ⟨⟨hd,hg⟩,hf⟩ : (x.1.1 ∈ A.U.D ∧ x.1.2 ∈ A.U.G) ∧ u.2.1 ∈ A.U.F :=
      ⟨mem_product.mp (mem_product.mp hx).1,(mem_product.mp (mem_product.mp hv).2).1⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_union_left _ hd,mem_union_left _ hg⟩,
      mem_union_left _ hf⟩
  have hy' : (x.2,u.2.2) ∈ A.whole.terms := by
    obtain ⟨⟨hd,hg⟩,hf⟩ : (x.2.1 ∈ A.V.D ∧ x.2.2 ∈ A.V.G) ∧ u.2.2 ∈ A.V.F :=
      ⟨mem_product.mp (mem_product.mp hx).2,(mem_product.mp (mem_product.mp hv).2).2⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_union_right _ hd,mem_union_right _ hg⟩,
      mem_union_right _ hf⟩
  rw [hjk] at h0
  exact ⟨hjk,Prod.mk.inj (h.whole_fit.prod3_inj hx' hy' (Nat.eq_of_mul_eq_mul_left p.bp h0))⟩

def equalMass (k j : ℕ) (p : Seed × Seed) := if k = j ∧ p.1 = p.2 then shared p else 0

lemma equalMass_nonneg (k j : ℕ) (p : Seed × Seed) : 0 ≤ equalMass k j p := by
  unfold equalMass; split
  · exact shared_nonneg _
  · exact le_rfl

lemma duet_equal (hx : x.1 = x.2) (hy : y.1 = y.2)
    (hu : u.2.1 = u.2.2) (hv : v.2.1 = v.2.2) :
    (duet ((x,y),u,v)).1 = (duet ((x,y),u,v)).2 := by
  simp only [duet,hx,hy,hu,hv]

lemma diagonal_bound (s : Span M W) (p : PairSize W j k) (hk : k.Prime) (hj : j.Prime)
    (a : Valid (U.lhs V) M W) (b : Valid (U.rhs V) M W) :
    diagonal (U.lhs V) (U.rhs V) j k ≤
      ∑ z ∈ clash U.points V.points, equalMass k j z := by
  rw [U.sum_clash V]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  split_ifs
  · let A := U.lhs V
    let B := U.rhs V
    let t := fun (u v : Vec) => equalMass k j (duet ((x,y),u,v))
    simp only [Side.full,mul_sum,sum_mul]
    rw [sum_comm]
    apply le_trans (norm_sum_le _ _)
    apply le_trans (b:=∑ u ∈ A.sol j k 0 x, ∑ v ∈ B.sol j k 0 y, t u v)
    · refine sum_le_sum fun u hu => ?_
      refine (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
      obtain ⟨he,hxx,huu⟩ := a.solve_zero s p hk hj hx hu
      obtain ⟨_,hyy,hvv⟩ := b.solve_zero s p hk hj hy hv
      unfold t equalMass
      rw [ite_eq_left (And.intro he.symm (duet_equal hxx hyy huu hvv)),← duet_weight ((x,y),u,v),
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (shared_nonneg _)]
    · refine le_trans (b:=∑ u ∈ A.sol j k 0 x, ∑ v ∈ B.vecs, t u v) ?_ ?_
      · exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => equalMass_nonneg _ _ _)
      · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => sum_nonneg fun _ _ => equalMass_nonneg _ _ _)
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => equalMass_nonneg _ _ _

end EG05
end
