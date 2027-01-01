import Conjectures.TriangleLogSaving.Gb03.Petals
import Conjectures.TriangleLogSaving.Gb03.Ban

open Finset
open scoped Classical
namespace TideB

def slot (i : Fin 4) : Fin 9 := i.castSucc.castSucc.castSucc.castSucc.castSucc

theorem ran {N h r : ℕ} (hb : 2000 ≤ N) (hc : chart 40000 N h r) :
   RangeData N (unit h r) := by
  obtain ⟨hm,hh,hr,hs,_⟩ := hc
  refine ⟨hb,?_,?_,?_⟩ <;> simp only [H,S,R,unit,Matrix.cons_val_zero,Matrix.cons_val_one] <;> omega

private theorem basic {N h r : ℕ} {i : Fin 4} {x : ℕ}
    (hx : rowOK N (unit h r) r (slot i) x) :
    center N (unit h r) x ∧ (x:ℤ) % 5 = 1 ∧
    ∀ a ∈ gain i, ((x:ℤ)+a*R (unit h r)).toNat.Prime := by
  have he := hx 0 (by fin_cases i <;> decide)
  have hi : (slot i).val < 4 := i.isLt
  have hn : slot i ≠ 4 := by omega
  simp only [zero_mul,add_zero,ite_eq_right hn,dite_eq_left hi] at he
  exact he

theorem baseRow {N h r : ℕ} {i : Fin 4} {x : ℕ}
    (hx : rowOK N (unit h r) r (slot i) x) : apt N (unit h r) i x := by
  refine ⟨(basic hx).1,?_⟩
  intro d hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  exact (basic hx).2.2 a ha

theorem ready {N h r m : ℕ} {U : USet} {t : Picks}
   (hc : chart 40000 N h r) (hd : Dry N m (unit h r) U t)
   (hm : ∀ i, ∀ x ∈ U i, rowOK N (unit h r) r (slot i) x ∧ exactRow (unit h r) i x)
   (ha : ∀ i : Fin 5, rowOK N (unit h r) r (Fin.natAdd 4 i) (t i))
   (ho : ∀ b : ℤ, (∀ x ∈ U 0, 0 < (x:ℤ)+b ∧ (x:ℤ)+b ≤ H (unit h r)+S (unit h r) ∧
     Real.sqrt (Real.log (((H (unit h r) + S (unit h r)).toNat:ℕ) : ℝ)) < Real.log ((x:ℤ)+b).toNat.minFac) → b ∈ rest (unit h r)) :
   Ready N m (unit h r) U t := by
  obtain ⟨_,_,_,_,hh,hr⟩ := hc
  let v := unit h r
  let good (x : ℤ) := ∀ d ∈ arms v, (x+d).toNat.Prime
  have start : center N v (t 0) ∧ (t 0:ℤ) % 5 = 4 ∧ good (t 0) := by
    have e := ha 0 0 (by decide)
    rw [zero_mul, add_zero, ite_eq_left (by decide), dite_eq_right (by decide)] at e
    exact e
  have aux (x : ℤ) (hx : x ∈ auxSet v t) : center N v x ∧ x % 5 = 1 ∧ good x := by
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hi0 := (mem_erase.mp hi).1
    have hne : Fin.natAdd 4 i ≠ (4:Fin 9) := by
      fin_cases i <;> first | decide | exact (hi0 rfl).elim
    have hge : ¬ (Fin.natAdd 4 i).val < 4 := by simp
    have e := ha i j hj
    rw [ite_eq_right hne, dite_eq_right hge] at e
    exact e
  have coreFacts (x : ℤ) (hx : x ∈ core v U t) : center N v x ∧ x % 5 = 1 := by
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨i,_,hy⟩ := mem_biUnion.mp hy
      have e := basic (hm i y hy).1
      exact ⟨e.1,e.2.1⟩
    exact ⟨(aux x hx).1,(aux x hx).2.1⟩
  refine ⟨hd,?_,?_,start.2.1,fun x hx => (coreFacts x hx).2,?_,fun i x hx => (hm i x hx).2,?_,ho⟩
  · simp [H,S,R,unit]
    omega
  · intro i
    fin_cases i <;> simp [D,R,unit] <;> omega
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact start.1
    exact (coreFacts x hx).1
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact start.2.2
    exact (aux x hx).2.2

end TideB
