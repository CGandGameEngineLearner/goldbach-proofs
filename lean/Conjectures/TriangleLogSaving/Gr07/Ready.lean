import Conjectures.TriangleLogSaving.Gr07.Petals
import Conjectures.TriangleLogSaving.Gr07.Ban

-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
open Finset
open scoped Classical
namespace OrbitH

def slot (i : Fin 4) : Fin 9 := i.castSucc.castSucc.castSucc.castSucc.castSucc

theorem ran {N k h r : ℕ} (hk : 0 < k) (hb : 2000 ≤ N) (hc : chart (100000*k) N h r) :
   RangeData N (unit k h r) := by
  obtain ⟨hm,hh,hr,hs,_⟩ := hc
  have hkr : (r:ℤ) ≤ (k:ℤ)*r := le_mul_of_one_le_left (by omega) (by omega)
  have hk' : (100:ℤ)*(100000*k)*r ≤ N := by exact_mod_cast hs
  rw [mul_assoc,mul_assoc] at hk'
  refine ⟨hb,?_,?_,?_,hk⟩ <;> simp only [H,S,R,unit,add_mul,mul_assoc] <;> omega

private theorem basic {N k h r : ℕ} {i : Fin 4} {x : ℕ}
    (hx : rowOK N (unit k h r) r (slot i) x) :
    center N (unit k h r) x ∧ (x:ℤ) % 5 = 1 ∧
    ∀ a ∈ gain k i, ((x:ℤ)+a*R (unit k h r)).toNat.Prime := by
  have he := hx 0 (by fin_cases i <;> simp [offs,slot])
  have hi : (slot i).val < 4 := i.isLt
  have hn : slot i ≠ 4 := by omega
  simp only [zero_mul,add_zero,ite_eq_right hn,dite_eq_left hi] at he
  exact he

theorem baseRow {N k h r : ℕ} {i : Fin 4} {x : ℕ}
    (hx : rowOK N (unit k h r) r (slot i) x) : apt N (unit k h r) i x := by
  refine ⟨(basic hx).1,?_⟩
  intro d hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  exact (basic hx).2.2 a ha

theorem ready {N k h r m : ℕ} {U : USet} {t : Picks}
   (hc : chart (100000*k) N h r) (hd : Dry N m (unit k h r) U t)
   (hm : ∀ i, ∀ x ∈ U i, rowOK N (unit k h r) r (slot i) x ∧ exactRow (unit k h r) i x)
   (ha : ∀ i : Fin 5, rowOK N (unit k h r) r (Fin.natAdd 4 i) (t i))
   (ho : ∀ b : ℤ, (∀ x ∈ U 0, 0 < (x:ℤ)+b ∧ (x:ℤ)+b ≤ H (unit k h r)+S (unit k h r) ∧
     Real.sqrt (Real.log (((H (unit k h r) + S (unit k h r)).toNat:ℕ) : ℝ)) < Real.log ((x:ℤ)+b).toNat.minFac) → b ∈ rest (unit k h r)) :
   Ready N m (unit k h r) U t := by
  obtain ⟨_,_,_,_,hh,hr⟩ := hc
  let v := unit k h r
  let good (x : ℤ) := ∀ d ∈ arms v, (x+d).toNat.Prime
  have start : center N v (t 0) ∧ (t 0:ℤ) % 5 = 4 ∧ good (t 0) := by
    have e := ha 0 0 (by simp [offs])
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
  · have eh : (2:ℤ) ∣ h := by exact_mod_cast dvd_trans (by decide : 2 ∣ 10) hh
    apply Int.emod_eq_zero_of_dvd
    simp only [H,S,unit,R]
    exact dvd_add (dvd_add eh (dvd_mul_of_dvd_left (dvd_add
      (dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 20000) _) (dvd_refl 2)) _))
      (dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 20000) _)
  · intro i
    have er : (5:ℤ) ∣ r := by exact_mod_cast dvd_trans (by decide : 5 ∣ 10) hr
    exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right er _)
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact start.1
    exact (coreFacts x hx).1
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact start.2.2
    exact (aux x hx).2.2

end OrbitH
