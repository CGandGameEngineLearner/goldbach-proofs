import Mathlib
import Conjectures.Bsd.ClosureUpperWaveCV1

namespace Conjectures.Bsd.UpperWcHousingClosureAux

open Conjectures.Bsd.UpperWaveCV1.Housing

variable {d : ℕ} (S : Stock d)

theorem mul_eq [Fintype S.slot] (u v : S.Scalar) (z x : S.slot) :
    S.mul u v z x = ∑ i, u z i * v i x := finsum_eq_sum_of_fintype _

theorem post_eq [Fintype S.slot] (u : S.Scalar) (G : S.Table) (z x : S.slot) (y : S.Y) :
    S.post u G z x y = ∑ i, u z i * G i x y := finsum_eq_sum_of_fintype _

theorem pre_eq [Fintype S.slot] (G : S.Table) (u : S.Scalar) (z x : S.slot) (y : S.Y) :
    S.pre G u z x y = ∑ i, G z i y * u i x := finsum_eq_sum_of_fintype _

theorem edge_mul [Fintype S.slot] (u v : S.Scalar) (z x : S.slot)
    (h : S.mul u v z x ≠ 0) : ∃ i : S.slot, u z i ≠ 0 ∧ v i x ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  rw [mul_eq]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hu : u z i = 0
  · simp [hu]
  · simp [hc i hu]

theorem edge_post [Fintype S.slot] (u : S.Scalar) (G : S.Table) (z x : S.slot) (y : S.Y)
    (h : S.post u G z x y ≠ 0) : ∃ i : S.slot, u z i ≠ 0 ∧ G i x y ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  rw [post_eq]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hu : u z i = 0
  · simp [hu]
  · simp [hc i hu]

theorem edge_pre [Fintype S.slot] (G : S.Table) (u : S.Scalar) (z x : S.slot) (y : S.Y)
    (h : S.pre G u z x y ≠ 0) : ∃ i : S.slot, G z i y ≠ 0 ∧ u i x ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  rw [pre_eq]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hu : G z i y = 0
  · simp [hu]
  · simp [hc i hu]

theorem place_eq (u : S.Scalar) (z x : S.slot) (hu : IsScalar S u) (h : u z x ≠ 0) :
    S.place z = S.place x := by
  unfold Stock.place
  rw [hu.color h]

theorem mul_left [Fintype S.slot] (u v : S.Scalar) (z i x : S.slot) (hu : IsScalar S u)
    (h : u z i ≠ 0) : S.mul u v z x = u z i * v i x := by
  rw [mul_eq, Finset.sum_eq_single i]
  · intro j _ hj
    by_cases hz : u z j = 0
    · simp [hz]
    · exact absurd (hu.row hz h) hj
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem mul_right [Fintype S.slot] (u v : S.Scalar) (z i x : S.slot) (hu : IsScalar S u)
    (h : u i x ≠ 0) : S.mul v u z x = v z i * u i x := by
  rw [mul_eq, Finset.sum_eq_single i]
  · intro j _ hj
    by_cases hz : u j x = 0
    · simp [hz]
    · exact absurd (hu.col hz h) hj
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem post_left [Fintype S.slot] (u : S.Scalar) (G : S.Table) (z i x : S.slot) (y : S.Y)
    (hu : IsScalar S u) (h : u z i ≠ 0) : S.post u G z x y = u z i * G i x y := by
  rw [post_eq, Finset.sum_eq_single i]
  · intro j _ hj
    by_cases hz : u z j = 0
    · simp [hz]
    · exact absurd (hu.row hz h) hj
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem pre_right [Fintype S.slot] (G : S.Table) (u : S.Scalar) (z i x : S.slot) (y : S.Y)
    (hu : IsScalar S u) (h : u i x ≠ 0) : S.pre G u z x y = G z i y * u i x := by
  rw [pre_eq, Finset.sum_eq_single i]
  · intro j _ hj
    by_cases hz : u j x = 0
    · simp [hz]
    · exact absurd (hu.col hz h) hj
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem abs_mul_le_one (a b : ℤ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  have h0 : 0 ≤ |b| := abs_nonneg b
  have h1 : 0 ≤ |a| := abs_nonneg a
  nlinarith

theorem scalar_mul [Fintype S.slot] (u v : S.Scalar) (hu : IsScalar S u) (hv : IsScalar S v) :
    IsScalar S (S.mul u v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z x
    by_cases h : S.mul u v z x = 0
    · rw [h]; simp
    · obtain ⟨i, hi, hi'⟩ := edge_mul S u v z x h
      rw [mul_left S u v z i x hu hi]
      exact abs_mul_le_one _ _ (hu.trit _ _) (hv.trit _ _)
  · intro z x x' h h'
    obtain ⟨i, hi, hi'⟩ := edge_mul S u v z x h
    obtain ⟨j, hj, hj'⟩ := edge_mul S u v z x' h'
    have := hu.row hi hj
    subst this
    exact hv.row hi' hj'
  · intro z z' x h h'
    obtain ⟨i, hi, hi'⟩ := edge_mul S u v z x h
    obtain ⟨j, hj, hj'⟩ := edge_mul S u v z' x h'
    have := hv.col hi' hj'
    subst this
    exact hu.col hi hj
  · intro z x h
    obtain ⟨i, hi, hi'⟩ := edge_mul S u v z x h
    rw [hu.color hi, hv.color hi']

theorem scalar_neg (u : S.Scalar) (hu : IsScalar S u) : IsScalar S (-u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z x
    simp only [Pi.neg_apply, abs_neg]
    exact hu.trit z x
  · intro z x x' h h'
    simp only [Pi.neg_apply, neg_ne_zero] at h h'
    exact hu.row h h'
  · intro z z' x h h'
    simp only [Pi.neg_apply, neg_ne_zero] at h h'
    exact hu.col h h'
  · intro z x h
    simp only [Pi.neg_apply, neg_ne_zero] at h
    exact hu.color h

theorem scalar_zero : IsScalar S 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z x; simp
  · intro z x x' h; simp at h
  · intro z z' x h; simp at h
  · intro z x h; simp at h

theorem scalar_identity : IsScalar S S.identity := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z x
    unfold Stock.identity
    split_ifs <;> simp
  · intro z x x' h h'
    unfold Stock.identity at h h'
    split_ifs at h h' with h1 h2
    · rw [← h1, ← h2]
    · simp at h'
    · simp at h
    · simp at h
  · intro z z' x h h'
    unfold Stock.identity at h h'
    split_ifs at h h' with h1 h2
    · rw [h1, h2]
    · simp at h'
    · simp at h
    · simp at h
  · intro z x h
    unfold Stock.identity at h
    split_ifs at h with h1
    · rw [h1]
    · simp at h

theorem gate_zero : Gate S 0 := by
  refine ⟨?_, ?_⟩
  · intro z x y; simp
  · intro z x y h; simp at h

theorem gate_neg (G : S.Table) (hG : Gate S G) : Gate S (-G) := by
  refine ⟨?_, ?_⟩
  · intro z x y
    simp only [Pi.neg_apply, abs_neg]
    exact hG.trit z x y
  · intro z x y h
    simp only [Pi.neg_apply, neg_ne_zero] at h
    exact hG.tags h

theorem gate_post [Fintype S.slot] (G : S.Table) (u : S.Scalar) (hG : Gate S G)
    (hu : IsScalar S u) : Gate S (S.post u G) := by
  refine ⟨?_, ?_⟩
  · intro z x y
    by_cases h : S.post u G z x y = 0
    · rw [h]; simp
    · obtain ⟨i, hi, hi'⟩ := edge_post S u G z x y h
      rw [post_left S u G z i x y hu hi]
      exact abs_mul_le_one _ _ (hu.trit _ _) (hG.trit _ _ _)
  · intro z x y h i
    obtain ⟨j, hj, hj'⟩ := edge_post S u G z x y h
    rw [place_eq S u z j hu hj]
    exact hG.tags hj' i

theorem gate_pre [Fintype S.slot] (G : S.Table) (u : S.Scalar) (hG : Gate S G)
    (hu : IsScalar S u) : Gate S (S.pre G u) := by
  refine ⟨?_, ?_⟩
  · intro z x y
    by_cases h : S.pre G u z x y = 0
    · rw [h]; simp
    · obtain ⟨i, hi, hi'⟩ := edge_pre S G u z x y h
      rw [pre_right S G u z i x y hu hi']
      exact abs_mul_le_one _ _ (hG.trit _ _ _) (hu.trit _ _)
  · intro z x y h i
    obtain ⟨j, hj, hj'⟩ := edge_pre S G u z x y h
    rw [← place_eq S u j x hu hj']
    exact hG.tags hj i

theorem mul_assoc' [Fintype S.slot] (u v w : S.Scalar) :
    S.mul (S.mul u v) w = S.mul u (S.mul v w) := by
  funext z x
  rw [mul_eq, mul_eq]
  simp only [mul_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem identity_mul [Fintype S.slot] (u : S.Scalar) :
    S.mul S.identity u = u ∧ S.mul u S.identity = u := by
  constructor
  · funext z x
    rw [mul_eq, Finset.sum_eq_single z]
    · simp [Stock.identity]
    · intro j _ hj
      simp [Stock.identity, Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ z) h
  · funext z x
    rw [mul_eq, Finset.sum_eq_single x]
    · simp [Stock.identity]
    · intro j _ hj
      simp [Stock.identity, hj]
    · intro h; exact absurd (Finset.mem_univ x) h

end Conjectures.Bsd.UpperWcHousingClosureAux

open Conjectures.Bsd.UpperWaveCV1.Housing Conjectures.Bsd.UpperWcHousingClosureAux in
theorem Conjectures.Bsd.UpperWcHousingClosure : (Conjectures.Bsd.UpperWaveCV1.Housing.WaveCHousingClosure) := by
  intro d S
  haveI : Finite S.slot := S.sfin
  letI : Fintype S.slot := Fintype.ofFinite S.slot
  exact ⟨fun u v z x h => edge_mul S u v z x h,
    fun u G z x y h => edge_post S u G z x y h,
    fun G u z x y h => edge_pre S G u z x y h,
    fun u z x hu h => place_eq S u z x hu h,
    fun u v z i x hu h => mul_left S u v z i x hu h,
    fun u v z i x hu h => mul_right S u v z i x hu h,
    fun u G z i x y hu h => post_left S u G z i x y hu h,
    fun u G z i x y hu h => pre_right S G u z i x y hu h,
    fun u v hu hv => scalar_mul S u v hu hv,
    fun u hu => scalar_neg S u hu,
    scalar_zero S,
    scalar_identity S,
    gate_zero S,
    fun G hG => gate_neg S G hG,
    fun G u hG hu => gate_post S G u hG hu,
    fun G u hG hu => gate_pre S G u hG hu,
    fun u v w _ _ _ => mul_assoc' S u v w,
    fun u => identity_mul S u⟩
