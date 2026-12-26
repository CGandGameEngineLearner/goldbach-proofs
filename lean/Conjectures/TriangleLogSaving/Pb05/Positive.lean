import Conjectures.TriangleLogSaving.Ow01.Left0
import Conjectures.TriangleLogSaving.Ow01.Left44
import Conjectures.TriangleLogSaving.Ow01.Left88
import Conjectures.TriangleLogSaving.Ow01.Left132
import Conjectures.TriangleLogSaving.Pb05.Packed

/- The recovery argument and use of the left inverse adapt the verified
   Ow01.lean proof (goldbach-proofs, Apache-2.0). We use only 176 rows.
   One short relation supplies the one missing member of the three. -/

namespace PB5
open Finset

def Robust (S : Finset (Finset ℕ)) : Prop :=
  ∀ C ∈ S, ∀ w v : ℕ → ℝ, (∀ x ∈ range 171, 0 < w x) → (∀ x ∈ range 171, 0 < v x) →
    (∀ U ∈ S.erase C, (ouLin U w)^2 = (ouLin U v)^2) → ∀ x ∈ range 171, w x = v x

private theorem ouHaveSpan : ∀ x < 171, ouSpan x := by
  intro x hx
  by_cases h : x < 44
  · exact ouInv_sound ouIV0 x (by omega) (by omega)
  by_cases h' : x < 88
  · exact ouInv_sound ouIV44 x (by omega) (by omega)
  by_cases h'' : x < 132
  · exact ouInv_sound ouIV88 x (by omega) (by omega)
  exact ouInv_sound ouIV132 x (by omega) (by omega)


private def tie (i : ℕ) : ℤ :=
  (((0x8080808080808080808080807676767676767680808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080838383838d838383838383838383838383838383838383838383 >>> (8*i)) % 256 : ℕ) : ℤ) - 128

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private theorem tieTest :
    (∀ i ∈ range 184, (171 < i → tie i = 0) ∧ (169 ≤ i → i ≤ 171 → tie i ≠ 0)) ∧
    (List.range 171).all (fun x => ouDot tie x == 0) = true := by decide +kernel

theorem recover {a : ℕ} (ha : 169 ≤ a) (hb : a ≤ 171) (w : ℕ → ℝ)
    (hz : ∀ i < 184, keep a i = true → ouLin (ouRow i) w = 0) :
    ∀ x ∈ range 171, w x = 0 := by
  have nt := tieTest.2
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at nt
  have ort : ∑ i ∈ range 184, (tie i : ℝ) * ouLin (ouRow i) w = 0 := by
    rw [ouDot_real]
    exact sum_eq_zero fun x hx => by rw [nt x (mem_range.mp hx),Int.cast_zero,zero_mul]
  have hm : a ∈ range 184 := mem_range.mpr (by omega)
  rw [sum_eq_single a] at ort
  · have nz : (tie a : ℝ) ≠ 0 := by exact_mod_cast (tieTest.1 a hm).2 ha hb
    have ha0 := (mul_eq_zero.mp ort).resolve_left nz
    apply ouDot_full ouHaveSpan w
    intro i hi
    by_cases e : i = a
    · exact e.symm ▸ ha0
    · apply hz i (by omega)
      unfold keep
      exact decide_eq_true (by omega)
  · intro i hi ne
    by_cases hl : 171 < i
    · rw [(tieTest.1 i hi).1 hl,Int.cast_zero,zero_mul]
    · rw [hz i (mem_range.mp hi) (by unfold keep; exact decide_eq_true (by omega)),mul_zero]
  · exact fun hn => (hn hm).elim

noncomputable def padded (a : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  if keep a i then ouLin (ouRow i) w else 0

theorem null_real {a : ℕ} {tbl : ℕ → ℕ} (ht : GoodTable a tbl) (w : ℕ → ℝ) :
    ∀ r < 4, ∑ i ∈ range 184, (pbK tbl r i : ℝ) * padded a w i = 0 := by
  intro r hr
  have nh := ht.2.2 r hr
  simp only [checkNull,List.all_eq_true,List.mem_range,beq_iff_eq] at nh
  have hz : ∑ i ∈ range 184, (nullRow a tbl r i : ℝ) * ouLin (ouRow i) w = 0 := by
    rw [ouDot_real]
    exact sum_eq_zero fun x hx => by rw [nh x (mem_range.mp hx),Int.cast_zero,zero_mul]
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro i _
  by_cases h : keep a i = true <;> simp [padded,nullRow,h]

set_option maxHeartbeats 1800000 in
theorem sufficient {S : Finset (Finset ℕ)}
    (sub : S ⊆ (range 184).image ouRow)
    {a : ℕ} (ha : 169 ≤ a) (hb : a ≤ 171) {tbl : ℕ → ℕ} (ht : GoodTable a tbl)
    (incl : ∀ i, keep a i = true → ouRow i ∈ S) : Robust S := by
  intro C hc w v hw hv hm x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp (sub hc)
  let m := fun y => w y + v y
  let d := fun y => w y - v y
  obtain ⟨p,q,r,hpq,hqr,hr,htr,hcover⟩ := ouCover (pbFF tbl) ht.2.1 m
    (fun y hy => add_pos (hw y hy) (hv y hy))
  have hsup (i : ℕ) (hi : i < 184) (hp : i ≠ p) (hq : i ≠ q) (hri : i ≠ r)
      (he' : i ≠ e) : padded a d i = 0 := by
    unfold padded
    split
    next hkeep =>
      have hne : ouRow i ≠ ouRow e := fun h => he' (ouInj i e hi (mem_range.mp he) h)
      refine ouDiff _ _ _ (hm (ouRow i) (mem_erase.mpr ⟨hne,incl i hkeep⟩)) ?_
      intro h
      exact (hcover i hi h).elim hp (fun hh => hh.elim hq hri)
    · rfl
  have hzero := pbK_sound tbl ht.1 p q r hpq hqr hr htr e (padded a d) hsup (null_real ht d)
  have hz : ∀ i < 184, keep a i = true → ouLin (ouRow i) d = 0 := by
    intro i hi h
    simpa only [padded,h,ite_true] using hzero i hi
  exact sub_eq_zero.mp (recover ha hb d hz x hx)

end PB5
