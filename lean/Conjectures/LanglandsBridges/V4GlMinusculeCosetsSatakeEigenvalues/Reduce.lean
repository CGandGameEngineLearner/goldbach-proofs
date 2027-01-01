import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Rows
import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Det
namespace Glc
variable {F : Type} [Field F] {O : ValuationSubring F} {p : F} {ord : F → ℤ} {T : Finset F} {n : ℕ}
variable (v : Disc O p ord T)
include v
theorem Disc.extendRow {a w : Mat F n} (hw : Intg O w)
    (up : ∀ i j, j < i → w i j = 0) (i : Fin n)
    (h : ∀ j, (a*w) i j / p ∈ O)
    (hdiag : ∀ j, a i j / p ∈ O ∨ (w j j ≠ 0 ∧ ord (w j j) = 0)) :
    ∀ j, a i j / p ∈ O := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases hdiag j with hj|⟨hn,ho⟩
    · exact hj
    have hi := h j
    rw [Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ j),add_div,Finset.sum_div] at hi
    have rest : (∑ k ∈ Finset.univ.erase j, a i k * w k j / p) ∈ O := by
      apply O.sum_mem
      intro k hk
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hk).1 with e|e
      · rw [mul_div_right_comm]
        exact mul_mem (ih k e) (hw k j)
      · simp [up _ _ e]
    apply v.dvd _ hn ho
    simpa using O.sub_mem hi rest

set_option maxHeartbeats 400000 in
theorem Disc.reduce {b : G F n} (hu : Up b) (hui : Up b⁻¹) (hb : Intg O b.val)
    (hw : Intg O (p • (b⁻¹).val)) :
    ∃ S : Finset (Fin n), ord b.val.det = S.card ∧ ∃ X : Mat F n,
      (∀ i j, if i < j ∧ i ∈ S ∧ j ∉ S then X i j ∈ T else X i j = 0) ∧
      ∀ i j, ((1-X)*b.val) i j / idx p S i ∈ O := by
  let w : Mat F n := p • (b⁻¹).val
  have he (j : Fin n) : b.val j j * w j j = p := by
    simp only [w,Matrix.smul_apply,smul_eq_mul]
    rw [mul_left_comm,← hu.dm hui,mul_inv_cancel,Units.val_one,Matrix.one_apply_eq,mul_one]
  have wn (j : Fin n) : w j j ≠ 0 := right_ne_zero_of_mul (by rw [he]; exact v.nz)
  have sum (j : Fin n) : ord (b.val j j) + ord (w j j) = 1 := by
    rw [← v.mul _ _ (hu.nz _) (wn _),he,v.op]
  let S := Finset.univ.filter (fun j => ord (b.val j j) = 1)
  have sv (j : Fin n) : j ∈ S ↔ ord (b.val j j) = 1 := by simp [S]
  have hv (j : Fin n) (hj : j ∉ S) : ord (b.val j j) = 0 := by
    have hl := (v.mem _ (hu.nz j)).mp (hb j j)
    have hr := (v.mem _ (wn j)).mp (hw j j)
    have hn := mt (sv j).mpr hj
    have ha := sum j
    omega
  have dc : ord b.val.det = S.card :=
    v.upval hu S (by intro i; split <;> rename_i h; exact (sv i).mp h; exact hv i h)
  have data (i : Fin n) : ∃ x : Fin n → F,
      (∀ j, if i < j ∧ i ∈ S ∧ j ∉ S then x j ∈ T else x j = 0) ∧
      (i ∈ S → ∀ j, j ∉ S → diff b.val i x j / p ∈ O) := by
    by_cases hi : i ∈ S
    · obtain ⟨x,hx,hr⟩ := v.row hu hb S hv i hi
      exact ⟨x,fun j => by simpa [hi] using hx j,fun _ => hr⟩
    exact ⟨0,fun j => by simp [hi],fun h => False.elim (hi h)⟩
  choose x hx using data
  let X : Mat F n := Matrix.of x
  have xm : Intg O X := by
    intro i j
    change x i j ∈ O
    have eq := (hx i).1 j
    split at eq
    · exact v.intT _ eq
    · simp [eq]
  refine ⟨S,dc,X,fun i => (hx i).1,?_⟩
  intro i
  by_cases hi : i ∈ S
  · rw [idx,if_pos hi]
    have upw (a b' : Fin n) (h : b' < a) : w a b' = 0 := by simp only [w,Matrix.smul_apply,hui _ _ h,smul_zero]
    apply v.extendRow (w := w) hw upw i
    · intro j
      have h : ((1-X)*b.val)*w = p • (1-X) := by
        unfold w
        rw [mul_assoc,Matrix.mul_smul,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_smul,mul_one]
      rw [h,Matrix.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ v.nz]
      exact O.sub_mem (oneI _ _) (xm _ _)
    · intro j
      by_cases hj : j ∈ S
      · right
        have hwj := sum j
        rw [(sv _).mp hj] at hwj
        exact ⟨wn j,by omega⟩
      left
      rw [sub_mul,one_mul,Matrix.sub_apply,Matrix.mul_apply]
      exact (hx i).2 hi j hj
  · intro j
    rw [idx,if_neg hi,div_one]
    exact mulI (a := 1-X) (fun a b' => O.sub_mem (oneI _ _) (xm _ _)) hb i j
end Glc

