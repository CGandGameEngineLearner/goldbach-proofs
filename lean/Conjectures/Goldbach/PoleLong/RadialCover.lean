import Conjectures.Goldbach.PoleLong.RadialInterpolation

/-! Greedy covering of small values of a polynomial by bands of radii.
All radii of the covering are distances to actual sample points. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Polynomial
open scoped Classical
variable {v : ℕ → ℝ} {z : ℝ} {S F : Finset ℕ}

/-- The interval of radii [r,4r), where r is measured to node a. -/
def inBand (v : ℕ → ℝ) (z : ℝ) (a i : ℕ) : Prop :=
  radius v z a ≤ radius v z i ∧ radius v z i < 4*radius v z a

theorem greedy (hp : ∀ i ∈ S, 0 < radius v z i) :
    ∃ T ⊆ S, separated v z T ∧ ∀ i ∈ S, ∃ a ∈ T, inBand v z a i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl|hs
    · exact ⟨∅,Subset.rfl, by simp [separated], by simp⟩
    obtain ⟨a,ha,hmin⟩ := S.exists_min_image (radius v z) hs
    let U := S.filter fun i => 4*radius v z a ≤ radius v z i
    have hsub : U ⊆ S := filter_subset _ _
    have hlt : U ⊂ S := ⟨hsub,fun h => by
      have h₁ := (mem_filter.mp (h ha)).2
      linarith [hp a ha]⟩
    obtain ⟨T,ht,hsep,hcov⟩ := ih U hlt (fun _ h => hp _ (hsub h))
    refine ⟨insert a T,insert_subset ha (ht.trans hsub),?_,?_⟩
    · have hn {i : ℕ} (hi : i ∈ T) : 4*radius v z a ≤ radius v z i :=
        (mem_filter.mp (ht hi)).2
      intro i hi' j hj' hij
      rcases mem_insert.mp hi' with rfl|hi <;> rcases mem_insert.mp hj' with rfl|hj
      · exact False.elim (hij rfl)
      · exact ⟨by linarith [hn hj,hp _ ha],Or.inl (hn hj)⟩
      · exact ⟨by linarith [hn hi,hp _ ha],Or.inr (hn hi)⟩
      · exact hsep i hi j hj hij
    · intro i hi
      rcases lt_or_ge (radius v z i) (4*radius v z a) with h|h
      · exact ⟨a,mem_insert_self _ _,hmin i hi,h⟩
      obtain ⟨b,hb,hc⟩ := hcov i (mem_filter.mpr ⟨hi,h⟩)
      exact ⟨b,mem_insert_of_mem hb,hc⟩

def large (v : ℕ → ℝ) (z : ℝ) (g : ℝ[X]) (F : Finset ℕ) :=
  F.filter fun i => |eval z g| ≤ 3*|eval (v i) g|

theorem small_cover (v : ℕ → ℝ) (z : ℝ) (g : ℝ[X]) (F : Finset ℕ) :
    ∃ T ⊆ F, T.card ≤ g.natDegree ∧ separated v z T ∧
      ∀ i ∈ F, i ∉ large v z g F → ∃ a ∈ T, inBand v z a i := by
  let S := F \ large v z g F
  have hs (i : ℕ) (hi : i ∈ S) : 3*|eval (v i) g| < |eval z g| := by
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hi
    exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hf,h⟩)
  have hpos : ∀ i ∈ S, 0 < radius v z i := by
    intro i hi
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    intro he
    have hh := hs i hi
    rw [he] at hh
    linarith [abs_nonneg (eval z g)]
  obtain ⟨T,ht,hsep,hcov⟩ := greedy hpos
  refine ⟨T,ht.trans sdiff_subset,?_,hsep,fun i hi h => hcov i (mem_sdiff.mpr ⟨hi,h⟩)⟩
  by_contra! hbig
  obtain ⟨i,hi,hmax⟩ := T.exists_max_image (fun i => |eval (v i) g|)
    (card_pos.mp (by omega))
  exact (hs i (ht hi)).not_ge (interpolate_bound hsep g hbig (abs_nonneg _) hmax)

theorem large_energy (v : ℕ → ℝ) (z : ℝ) (g : ℝ[X]) (F : Finset ℕ) :
    ((large v z g F).card:ℝ) * (eval z g)^2 ≤ 9 * ∑ i ∈ F, (eval (v i) g)^2 := by
  let A := large v z g F
  calc
    _ = ∑ _i ∈ A, (eval z g)^2 := by simp [A]
    _ ≤ ∑ i ∈ A, 9 * (eval (v i) g)^2 := by
      refine sum_le_sum fun i hi => ?_
      have h : |eval z g| ≤ 3*|eval (v i) g| := (mem_filter.mp hi).2
      have he := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [mul_pow, sq_abs, sq_abs] at he
      linarith
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _) (by norm_num)

end HeckeShadow.Radial
