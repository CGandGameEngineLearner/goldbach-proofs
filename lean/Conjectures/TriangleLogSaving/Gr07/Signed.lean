import Conjectures.TriangleLogSaving.Gr07.Rigid

-- Adapted from our GB04 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace OrbitH

open scoped Topology

private def positions (s b : ℤ) (a : ℕ) :=
  (range (2*a+1)).image (shift s b a)
private def weight (s b : ℤ) (a : ℕ) (z : ℤ) :=
  ∑ j ∈ range (2*a+1), if z = shift s b a j then (-1:ℝ)^j else 0

private theorem negSpot (k : ℕ) (s b : ℤ) (hb : 0 < b) (a j : ℕ)
    (h : 2*k ≤ a) (he : Even a) (hj : j < k) :
    let z := s+2*b*(2*(j:ℤ)+1)
    z ∈ positions s b a ∧ weight s b a z = -1 := by
  intro z
  let l := 2*j+1+a
  have hl : l ∈ range (2*a+1) := mem_range.mpr (by unfold l;omega)
  have ez (i : ℕ) : z = shift s b a i ↔ i = l := by
    unfold z shift
    rw [add_right_inj,mul_right_inj' (by positivity : (2:ℤ)*b ≠ 0)]
    unfold l
    omega
  refine ⟨mem_image.mpr ⟨l,hl,((ez l).mpr rfl).symm⟩,?_⟩
  unfold weight
  simp_rw [ez]
  rw [sum_ite_eq' _ l,ite_eq_left hl]
  unfold l
  rw [pow_add, he.neg_one_pow, pow_succ,pow_mul]
  norm_num

theorem signed {ι : Type*} [Fintype ι] [Nonempty ι] (P : Finset ℤ) (f : ℤ → ℝ) (s b : ℤ)
    (hp : P.Nonempty) (hb : 0 < b)
    (h : ∀ x, sumInd P x = f (x+s+b) + f (x+s-b))
    (k : ℕ) (a : ι → ℕ) (ha : ∀ i, 2*k ≤ a i) (he : ∀ i, Even (a i))
    (w : ι → ℝ) (hw : 0 < ∑ i, w i) (e : ℤ → ℝ)
    (hz : ∀ z, e z = ∑ i, w i * (f (z+(2*(a i:ℤ)+1)*b)+f (z-(2*(a i:ℤ)+1)*b))) :
    (∃ C v, ∀ z, e z = evalC P C v z) ∧
    ∀ C v, (∀ z, e z = evalC P C v z) → k ≤ (C.filter fun j => v j < 0).card := by
  classical
  let T := univ.biUnion fun i => positions s b (a i)
  let q := fun x => ∑ i, w i * weight s b (a i) x
  have eval (z : ℤ) : e z = evalC P T q z := by
    rw [hz,evalC]
    unfold q
    simp only [sum_mul]
    rw [sum_comm (s:=T)]
    refine sum_congr rfl fun i _ => ?_
    rw [openArm P f s b h]
    simp only [mul_assoc,← mul_sum]
    congr 1
    unfold weight
    simp only [sum_mul]
    rw [sum_comm (s:=T)]
    refine sum_congr rfl fun j hj => ?_
    have hj' : shift s b (a i) j ∈ T :=
      mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hj⟩
    simp [ite_mul,hj']
  refine ⟨⟨T,q,eval⟩,?_⟩
  intro C v hv
  let z (j : ℕ) := s+2*b*(2*(j:ℤ)+1)
  have inj : Function.Injective z := by
    intro i j h
    unfold z at h
    rw [add_right_inj,mul_right_inj' (by positivity : (2:ℤ)*b ≠ 0)] at h
    omega
  have sub : (range k).image z ⊆ C.filter (fun j => v j < 0) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have ng (i : ι) := negSpot k s b hb (a i) j (ha i) (he i) (mem_range.mp hj)
    have hq : q (z j) < 0 := by
      unfold q z
      simp_rw [fun i => (ng i).2, mul_neg_one,sum_neg_distrib]
      exact neg_neg_of_pos hw
    have hn : z j ∈ T := by
      obtain ⟨i⟩ := (inferInstance : Nonempty ι)
      exact mem_biUnion.mpr ⟨i,mem_univ _, (ng i).1⟩
    have eq := rigid hp (C:=T) (D:=C) (f:=q) (g:=v) (fun x => (eval x).symm.trans (hv x)) (z j)
    rw [ite_eq_left hn] at eq
    rw [eq] at hq
    split at hq
    · exact mem_filter.mpr ⟨by assumption,hq⟩
    · exact False.elim (lt_irrefl _ hq)
  simpa only [card_image_of_injective _ inj,card_range] using card_le_card sub

end OrbitH
