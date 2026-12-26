import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealOrder
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealSpec

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

variable {K : Type} [Field K] [NumberField K] {H M : IntermediateField K (L K)}
  [NumberField H] [NumberField M] [Normal K H] {m : ℕ}
  {E : WeierstrassCurve K} [E.IsElliptic]

open IntermediateField

def Fix (σ : GalH K H) := fixedField (Subgroup.zpowers σ)

theorem fix_mem {σ : GalH K H} {x : H} : x ∈ Fix σ ↔ σ x = x := by
  rw [Fix, mem_fixedField_iff]
  refine ⟨fun h => h σ (Subgroup.mem_zpowers σ), fun h f hf => ?_⟩
  have h' : σ ∈ MulAction.stabilizer (GalH K H) x := h
  exact Subgroup.zpowers_le.mpr h' hf

theorem fix_num (σ : GalH K H) : NumberField (Fix σ) := by
  letI : Module.Finite K H := over_finite
  exact NumberField.of_module_finite K _

theorem fix_degree {σ : GalH K H} (hs : σ*σ = 1) (hn : σ ≠ 1) :
    Module.finrank (Fix σ) H = 2 := by
  letI : Module.Finite K H := over_finite
  rw [Fix, finrank_fixedField_eq_card, Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [pow_two]; exact hs) hn

theorem neg_real {σ : GalH K H} (ι : Fix σ →+* ℝ) : ¬ Neg σ := by
  rintro ⟨xs,hxs,he⟩
  have aux (l : List H) (hl : ∀ x ∈ l, σ x = x) :
      ∃ z : Fix σ, (z : H) = (l.map fun x => x^2).sum ∧ 0 ≤ ι z := by
    induction l with
    | nil => exact ⟨0,by simp,by simp⟩
    | cons x xs ih =>
      obtain ⟨t,ht,ht'⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      let u : Fix σ := ⟨x, fix_mem.mpr (hl _ (List.mem_cons_self ..))⟩
      refine ⟨u^2+t,by simp [ht,u],?_⟩
      rw [map_add,map_pow]
      exact add_nonneg (sq_nonneg _) ht'
  obtain ⟨z,hz,hz'⟩ := aux xs hxs
  have e : z = -1 := Subtype.ext (hz.trans he)
  norm_num [e] at hz'

theorem real_neg {σ : GalH K H} (hn : ¬ Neg σ) : Nonempty (Fix σ →+* ℝ) := by
  letI : NumberField (Fix σ) := fix_num σ
  apply realhom
  intro h
  have aux (z : Fix σ) (hz : IsSumSq z) : ∃ xs : List H,
      (∀ x ∈ xs, σ x = x) ∧ (xs.map fun x => x^2).sum = (z : H) := by
    induction hz with
    | zero => exact ⟨[],by simp,by simp⟩
    | sq_add x _ ih =>
      obtain ⟨xs,hxs,e⟩ := ih
      refine ⟨(x:H) :: xs,?_,by simp [e]; ring⟩
      exact List.forall_mem_cons.mpr ⟨fix_mem.mp x.property, hxs⟩
  exact hn (aux _ h)

theorem root_i (d : SplitData E (4*m) M H) : ∃ i : H, i^2 = -1 := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L K) (show 0 < 2 by decide)
  have hi' : i^(4*m) = 1 := by
    rw [pow_mul, show 4 = (2:ℕ)*2 by rfl, pow_mul, hi]
    simp
  exact ⟨⟨i,d.hMH (d.fixed _ hi')⟩,Subtype.ext hi⟩

theorem nontriv (d : SplitData E (4*m) M H) {σ : GalH K H} (h : ¬ Neg σ) : σ ≠ 1 := by
  rintro rfl
  obtain ⟨i,hi⟩ := root_i d
  exact h ⟨[i],by simp,by simp [hi]⟩

end RealSel
end
