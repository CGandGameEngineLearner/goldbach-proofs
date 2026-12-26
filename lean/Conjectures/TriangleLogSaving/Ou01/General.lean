import Conjectures.TriangleLogSaving.Ou01.Table

namespace PairErasure
open Finset

noncomputable def obs (C : Finset ℕ) (d : ℕ → ℝ) : ℝ :=
  ∑ x ∈ D, if x ∈ C then -d x else d x

def M := I.image row
def Full (U : Finset (Finset ℕ)) :=
  ∀ d : ℕ → ℝ, (∀ C ∈ U, obs C d = 0) → ∀ x ∈ D, d x = 0
def Pos (w : ℕ → ℝ) := ∀ x ∈ D, 0 < w x
open scoped Classical in
def Flip (C : Finset ℕ) :=
  ∃ w v : ℕ → ℝ, Pos w ∧ Pos v ∧
  (∀ U ∈ M.erase C, (obs U w)^2 = (obs U v)^2) ∧
  ((M.erase C).filter fun U => obs U w ≠ obs U v).card = 1

theorem deficient (J : Finset ℕ) (hj : J.card < D.card) :
    ∃ d : ℕ → ℝ, (∀ i ∈ J, lin d i = 0) ∧ ¬ ∀ x ∈ D, d x = 0 := by
  classical
  let liftD (f : ↥D → ℝ) (x : ℕ) := if h : x ∈ D then f ⟨x,h⟩ else 0
  let L : (↥D → ℝ) →ₗ[ℝ] (↥J → ℝ) := {
    toFun := fun f i => lin (liftD f) i.val
    map_add' := by
      intro a b
      ext i
      simp only [lin, Pi.add_apply, ← sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [liftD,dite_eq_left hx,Pi.add_apply]
      split <;> ring
    map_smul' := by
      intro c a
      ext i
      simp only [lin, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [liftD,dite_eq_left hx, Pi.smul_apply, smul_eq_mul]
      split <;> ring }
  have h : ¬Function.Injective L := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    simp only [Module.finrank_pi,Fintype.card_coe] at le
    exact Nat.not_le_of_lt hj le
  rw [← LinearMap.ker_eq_bot] at h
  obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨liftD f, fun i hi => congrFun (LinearMap.mem_ker.mp hf) ⟨i,hi⟩, ?_⟩
  intro z
  apply hne
  ext x
  simpa [liftD,x.property] using z x.val x.property

theorem obs_plus (C : Finset ℕ) (u v : ℕ → ℝ) :
    obs C (fun x => u x + v x) = obs C u + obs C v := by
  unfold obs
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro _ _
  split <;> ring

theorem obs_minus (C : Finset ℕ) (u v : ℕ → ℝ) :
    obs C (fun x => u x - v x) = obs C u - obs C v := by
  unfold obs
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro _ _
  split <;> ring

theorem large_scale {d l : ℝ} (hle : |d| ≤ l) {n : ℕ} (hn : 0 < n) :
    |d| < (n:ℝ)*(l+1) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have lp : 0 < l+1 := by linarith [abs_nonneg d]
  exact lt_of_lt_of_le (by linarith : |d| < l+1) (le_mul_of_one_le_left lp.le h1)

set_option maxRecDepth 8192 in
theorem positive_center (C : Finset ℕ) (hC : C ∈ M) (d : ℕ → ℝ) :
    ∃ m : ℕ → ℝ, (∀ x ∈ D, |d x| < m x) ∧ obs C m = 0 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
  have su := row_sub i hi
  obtain ⟨hp,hlt⟩ := (codes_ok.2 i hi).2
  have he : (D \ row i).card + (row i).card = 171 :=
    (card_sdiff_add_card_eq_card su).trans (card_range 171)
  let l := ∑ x ∈ D, |d x|
  let m (x : ℕ) := if x ∈ row i then ((D \ row i).card:ℝ)*(l+1)
    else ((row i).card:ℝ)*(l+1)
  refine ⟨m,?_,?_⟩
  · intro x hx
    have le : |d x| ≤ l := single_le_sum (f := fun x => |d x|) (fun _ _ => abs_nonneg _) hx
    have ht : 0 < (D \ row i).card := by omega
    unfold m
    split
    · exact large_scale le ht
    · exact large_scale le hp
  · unfold obs
    rw [← sum_sdiff su]
    rw [sum_congr (s₂ := D \ row i) rfl
        (fun x hx => show (if x ∈ row i then -m x else m x) = ((row i).card:ℝ)*(l+1)
          by simp [m,(mem_sdiff.mp hx).2]),
      sum_congr (s₂ := row i) rfl
        (fun x hx => show (if x ∈ row i then -m x else m x) = -(((D \ row i).card:ℝ)*(l+1))
          by simp [m,hx])]
    simp only [sum_const,nsmul_eq_mul]
    ring

end PairErasure
