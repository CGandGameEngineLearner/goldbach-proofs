import Conjectures.TriangleLogSaving.Ov02.Defs

namespace OV2
open PairErasure Finset
open scoped Classical
noncomputable section

private def side (S : Finset ℕ) (x : ℕ) : ℝ := if x ∈ S then -1 else 1
private def atom (x y : ℕ) : ℝ := if y = x then 1 else 0

private lemma atom_nonneg (x y : ℕ) : 0 ≤ atom x y := by
  unfold atom
  split <;> norm_num

private lemma atom_obs {x : ℕ} {S : Finset ℕ} (hx : x ∈ D) :
    obs S (atom x) = side S x := by
  unfold obs
  rw [sum_eq_single_of_mem x hx]
  · simp [atom,side]
  · intro y _ hne
    simp [atom,hne]

private lemma same_side {S : Finset ℕ} {x y : ℕ} (h : side S y ≠ -side S x) :
    side S y = side S x := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [side,hx,hy] at h ⊢

-- The four patterns on a pair of cuts supply a point opposite to x
-- on those two cuts, without prescribing its side on the third cut.
private lemma opposite_pair {A B : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D)
    (hout : ∃ u ∈ D, u ∉ A ∧ u ∉ B) (hab : meet A B) (x : ℕ) :
    ∃ y ∈ D, side A y = -side A x ∧ side B y = -side B x := by
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B
  · obtain ⟨y,hy,hya,hyb⟩ := hout
    exact ⟨y,hy,by simp [side,hA,hya],by simp [side,hB,hyb]⟩
  · obtain ⟨y,hy⟩ := hab.2.2
    obtain ⟨hyb,hya⟩ := mem_sdiff.mp hy
    exact ⟨y,hb hyb,by simp [side,hA,hya],by simp [side,hB,hyb]⟩
  · obtain ⟨y,hy⟩ := hab.2.1
    obtain ⟨hya,hyb⟩ := mem_sdiff.mp hy
    exact ⟨y,ha hya,by simp [side,hA,hya],by simp [side,hB,hyb]⟩
  · obtain ⟨y,hy⟩ := hab.1
    obtain ⟨hya,hyb⟩ := mem_inter.mp hy
    exact ⟨y,ha hya,by simp [side,hA,hya],by simp [side,hB,hyb]⟩

private def covered (A B C : Finset ℕ) (x : ℕ) : Prop :=
  ∃ m : ℕ → ℝ, (∀ y, 0 ≤ m y) ∧ 0 < m x ∧
    obs A m = 0 ∧ obs B m = 0 ∧ obs C m = 0

private lemma antipodes {A B C : Finset ℕ} {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D)
    (ha : side A y = -side A x) (hb : side B y = -side B x)
    (hc : side C y = -side C x) : covered A B C x := by
  refine ⟨fun u => atom x u + atom y u,fun u => add_nonneg (atom_nonneg x u)
    (atom_nonneg y u),?_,?_,?_,?_⟩
  · exact add_pos_of_pos_of_nonneg (by simp [atom]) (atom_nonneg y x)
  · rw [obs_plus,atom_obs hx,atom_obs hy,ha,add_neg_cancel]
  · rw [obs_plus,atom_obs hx,atom_obs hy,hb,add_neg_cancel]
  · rw [obs_plus,atom_obs hx,atom_obs hy,hc,add_neg_cancel]

-- If none of the three witnesses is antipodal to x, each differs
-- on exactly two cuts. In each column two signs are + and two are -.
private lemma cover_point {A B C : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D) (hc : C ⊆ D)
    (hout : ∃ u ∈ D, u ∉ A ∧ u ∉ B ∧ u ∉ C)
    (hab : meet A B) (hac : meet A C) (hbc : meet B C)
    (x : ℕ) (hx : x ∈ D) : covered A B C x := by
  obtain ⟨q,hq,qa,qb,qc⟩ := hout
  obtain ⟨y,hy,ya,yb⟩ := opposite_pair ha hb ⟨q,hq,qa,qb⟩ hab x
  by_cases yc : side C y = -side C x
  · exact antipodes hx hy ya yb yc
  obtain ⟨z,hz,za,zc⟩ := opposite_pair ha hc ⟨q,hq,qa,qc⟩ hac x
  by_cases zb : side B z = -side B x
  · exact antipodes hx hz za zb zc
  obtain ⟨t,ht,tb,tc⟩ := opposite_pair hb hc ⟨q,hq,qb,qc⟩ hbc x
  by_cases ta : side A t = -side A x
  · exact antipodes hx ht ta tb tc
  refine ⟨fun u => atom x u + atom y u + atom z u + atom t u,?_,?_,?_,?_,?_⟩
  · intro u
    exact add_nonneg (add_nonneg (add_nonneg (atom_nonneg x u) (atom_nonneg y u))
      (atom_nonneg z u)) (atom_nonneg t u)
  · have hp : 0 < atom x x := by simp [atom]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hp (atom_nonneg y x)) (atom_nonneg z x)) (atom_nonneg t x)
  · rw [obs_plus,obs_plus,obs_plus,atom_obs hx,atom_obs hy,atom_obs hz,atom_obs ht,
      ya,za,same_side ta]
    ring
  · rw [obs_plus,obs_plus,obs_plus,atom_obs hx,atom_obs hy,atom_obs hz,atom_obs ht,
      yb,same_side zb,tb]
    ring
  · rw [obs_plus,obs_plus,obs_plus,atom_obs hx,atom_obs hy,atom_obs hz,atom_obs ht,
      same_side yc,zc,tc]
    ring

private lemma sum_balanced {S : Finset ℕ} {m : ℕ → ℕ → ℝ}
    (h : ∀ x ∈ D, obs S (m x) = 0) :
    obs S (fun y => ∑ x ∈ D, m x y) = 0 := by
  have he (y : ℕ) :
      (if y ∈ S then -(∑ x ∈ D, m x y) else ∑ x ∈ D, m x y) =
        ∑ x ∈ D, if y ∈ S then -m x y else m x y := by
    by_cases hy : y ∈ S <;> simp [hy]
  unfold obs
  simp_rw [he]
  rw [sum_comm]
  exact sum_eq_zero h

-- Sum one nonnegative balancing measure through every point to obtain
-- strict positivity on the whole domain.
set_option maxRecDepth 8192 in
theorem triple_of_meet {A B C : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D) (hc : C ⊆ D)
    (hout : ∃ x ∈ D, x ∉ A ∧ x ∉ B ∧ x ∉ C)
    (hab : meet A B) (hac : meet A C) (hbc : meet B C) :
    ∃ m, Pos m ∧ obs A m = 0 ∧ obs B m = 0 ∧ obs C m = 0 := by
  have h := cover_point ha hb hc hout hab hac hbc
  unfold covered at h
  choose! m hm using h
  refine ⟨fun y => ∑ x ∈ D, m x y,?_,sum_balanced (fun x hx => (hm x hx).2.2.1),
    sum_balanced (fun x hx => (hm x hx).2.2.2.1),sum_balanced (fun x hx => (hm x hx).2.2.2.2)⟩
  intro y hy
  apply Finset.sum_pos'
  · exact fun x hx => (hm x hx).1 y
  · exact ⟨y,hy,(hm y hy).2.1⟩

end
end OV2
