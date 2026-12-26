import Mathlib
import Conjectures.TriangleLogSaving.Oh05.Base

namespace Summit.OK4

open Finset
open scoped Classical

def Collision (E : Finset ℕ) (k : ℕ) : Prop :=
  ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) ∧
    (∃ x ∈ D, w x ≠ v x) ∧
    (∀ i ∈ I \ E, (lin w i)^2 = (lin v i)^2) ∧
    ((I \ E).filter fun i => lin w i ≠ lin v i).card = k

private lemma lin_blend (m d : ℕ → ℝ) (a b : ℝ) (i : ℕ) :
    lin (fun x => a * m x + b * d x) i = a * lin m i + b * lin d i := by
  unfold lin
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split <;> ring

/-- Scale the positive midpoint so that either displacement stays positive.
Only rows bisecting the midpoint can change signed reading. -/
theorem build_collision {E F : Finset ℕ} {m d : ℕ → ℝ}
    (hp : ∀ x ∈ D, 0 < m x) (hn : ∃ x ∈ D, d x ≠ 0)
    (hb : ∀ i ∈ F, lin m i = 0) (hs : ∀ i ∈ I \ E, i ∉ F → lin d i = 0) :
    ∃ k : ℕ, k ≤ F.card ∧ Collision E k := by
  obtain ⟨x,hx,nx⟩ := hn
  let ratio (y : ℕ) := |d y| / m y
  obtain ⟨j,_,maximal⟩ := D.exists_max_image ratio ⟨x,hx⟩
  let c := ratio j + 1
  let w := fun y => c * m y + d y
  let v := fun y => c * m y - d y
  have lw (i : ℕ) : lin w i = c * lin m i + lin d i := by
    simpa [w] using lin_blend m d c 1 i
  have lv (i : ℕ) : lin v i = c * lin m i - lin d i := by
    simpa [v,sub_eq_add_neg] using lin_blend m d c (-1) i
  let changed := (I \ E).filter fun i => lin w i ≠ lin v i
  have sub : changed ⊆ F := by
    intro i hi
    obtain ⟨h,n⟩ := mem_filter.mp hi
    by_contra out
    apply n
    rw [lw,lv,hs i h out,add_zero,sub_zero]
  refine ⟨changed.card,card_le_card sub,w,v,?_,⟨x,hx,?_⟩,?_,rfl⟩
  · intro y hy
    have b : |d y| < c * m y :=
      (div_lt_iff₀ (hp y hy)).mp ((maximal y hy).trans_lt (lt_add_one _))
    obtain ⟨l,r⟩ := abs_lt.mp b
    dsimp only [w,v]
    constructor <;> linarith only [l,r]
  · intro eq
    apply nx
    dsimp only [w,v] at eq
    linarith only [eq]
  · intro i hi
    rw [lw,lv]
    by_cases h : i ∈ F
    · rw [hb i h]
      ring
    · rw [hs i hi h,add_zero,sub_zero]

/- The kernel argument is adapted from the null vector lemma in JZ08,
with measurement indices as rows, allowing repeated cuts. -/
private lemma null_direction (K : Finset ℕ) (small : K.card < D.card) :
    ∃ d : ℕ → ℝ, (∃ x ∈ D, d x ≠ 0) ∧ ∀ i ∈ K, lin d i = 0 := by
  let M : Matrix (↥K) (↥D) ℝ :=
    Matrix.of fun i x => if x.val ∈ row i.val then -1 else 1
  have lt : Module.finrank ℝ (↥K → ℝ) < Module.finrank ℝ (↥D → ℝ) := by
    simpa only [Module.finrank_pi,Fintype.card_coe] using small
  obtain ⟨u,ker,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) lt)
  let d := fun x => if hx : x ∈ D then u ⟨x,hx⟩ else 0
  refine ⟨d,?_,?_⟩
  · by_contra! z
    exact nz (funext fun x => by simpa [d,x.property] using z x.val x.property)
  · intro i hi
    have h := congrFun (LinearMap.mem_ker.mp ker) ⟨i,hi⟩
    unfold lin
    rw [← sum_coe_sort D (fun x => if x ∈ row i then -d x else d x)]
    simpa [d,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,M,ite_mul] using h

theorem dimension_witness {E F : Finset ℕ} (he : E ∈ I.powersetCard 2)
    (hf : F ∈ I.powersetCard 4) (h : Disjoint E F) :
    ∃ d : ℕ → ℝ, (∃ x ∈ D, d x ≠ 0) ∧ ∀ i ∈ I \ E, i ∉ F → lin d i = 0 := by
  obtain ⟨es,ec⟩ := mem_powersetCard.mp he
  obtain ⟨fs,fc⟩ := mem_powersetCard.mp hf
  have sub : F ⊆ I \ E := fun i hi =>
    mem_sdiff.mpr ⟨fs hi,fun he => disjoint_left.mp h he hi⟩
  have small : ((I \ E) \ F).card < D.card := by
    have a := card_sdiff_add_card_eq_card es
    have b := card_sdiff_add_card_eq_card sub
    rw [show I.card = 176 from card_range _] at a
    rw [show D.card = 171 from card_range _]
    omega
  obtain ⟨d,nz,z⟩ := null_direction _ small
  exact ⟨d,nz,fun i hi ni => z i (mem_sdiff.mpr ⟨hi,ni⟩)⟩

end Summit.OK4
