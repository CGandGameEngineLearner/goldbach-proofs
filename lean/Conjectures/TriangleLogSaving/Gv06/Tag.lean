import Conjectures.TriangleLogSaving.Gv06.Lot

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG
open CellP

def primesZ (N b d : ℕ) := lot N b (685*b) 1 0 d 0
def primesY (N b Q d z : ℕ) := lot N b (850*b) Q (z+d) 0 d

theorem tagged {N b m Q d : ℕ} {C : ℝ} (h : Frame N b m Q) (f : Fair C N b)
    (hd : step b m d) (z : ℕ) (hz : z ∈ primesZ N b d) :
    ((primesZ N b d).filter (fun w => w % Q = z % Q)).card ≤
      8*(primesY N b Q d z).card ∧ 10000 * tau N ≤ ((primesY N b Q d z).card:ℝ) := by
  obtain ⟨hz,hp⟩ := mem_filter.mp hz
  obtain ⟨hi,_,hs⟩ := mem_filter.mp hz
  have hz0 := (mem_Ico.mp hi).1
  have hQ : Q < z := by have := h.qy; have := h.yn; omega
  have hc : z.Coprime Q := hp.coprime_iff_not_dvd.mpr
    (fun e => hQ.not_ge (Nat.le_of_dvd h.qp e))
  have hc' : (z+d).Coprime Q := by
    apply Nat.coprime_of_dvd
    intro p hpr hpd hpq
    have hne : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ d := dvd_trans (dvd_mul_right 2 m) hd.2.2
      have h2z : 2 ∣ z := by omega
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2z
      have := h.bn
      omega
    apply hs p (mem_erase.mpr ⟨hne, Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd h.qp hpq).trans h.qy,hpr⟩⟩)
    simp [Nat.mod_eq_zero_of_dvd hpd]
  have hl := h.lo
  have hZ := (f (685*b) Q z d 0 (by omega) (by omega) h.qp h.qs hc
    (fun p e _ => hs p e)).2.2.1
  have hY := f (850*b) Q (z+d) 0 d (by omega) (by omega) h.qp h.qs hc' (by
    intro p e ep he
    have hm : z + d ≡ 0 + d [MOD p] := by simpa only [Nat.ModEq,add_zero,zero_add] using he
    exact (Nat.prime_of_mem_primesLE (mem_of_mem_erase e)).coprime_iff_not_dvd.mp
      (hc.symm.of_dvd_left ep) (Nat.modEq_zero_iff_dvd.mp (hm.add_right_cancel' d)))
  refine ⟨?_,hY.2.2.2⟩
  have eq : (primesZ N b d).filter (fun w => w % Q = z % Q) = lot N b (685*b) Q z d 0 := by
    ext w
    simp only [primesZ,lot,residue,mem_filter,Nat.mod_one]
    tauto
  have he : charge N b Q d 0 = charge N b Q 0 d := by
    unfold charge dens
    congr 1
    exact prod_congr rfl fun p _ => by simp only [eq_comm]
  rw [he] at hZ
  rw [eq]
  have ht := frame_t h
  have hle := le_of_mul_le_mul_right (hZ.trans ((mul_le_mul_of_nonneg_left hY.2.1
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (show _ = 8 * ((primesY N b Q d z).card:ℝ) * tau N^2 by
      unfold primesY; ring))) (by positivity)
  exact_mod_cast hle

private theorem unitLot {N b m Q : ℕ} {C : ℝ} (h : Frame N b m Q) (f : Fair C N b)
    (l d : ℕ) (hl : b ≤ l) (hu : l+b ≤ N) :
    (N:ℝ) ≤ C * tau N * 1 * charge N b 1 d 0 ∧
    charge N b 1 d 0 ≤ 2 * tau N^2 * (lot N b l 1 0 d 0).card := by
  have e := f l 1 0 d 0 hl hu (by decide) (by simpa using town h) (by decide)
    (fun p hp h1 => False.elim ((Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)).not_dvd_one h1))
  exact ⟨by simpa using e.1,e.2.1⟩

theorem baseZ {N b m Q d : ℕ} {C : ℝ} (h : Frame N b m Q) (f : Fair C N b)
    (hc : 1 ≤ C) : (N:ℝ) ≤ 2*C * tau N ^ 3 * (primesZ N b d).card := by
  have hl := h.lo
  have ht := frame_t h
  obtain ⟨h₁,h₂⟩ := unitLot h f (685*b) d (by omega) (by omega)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_)
  unfold primesZ
  ring

theorem baseX {N b m Q : ℕ} {C : ℝ} (h : Frame N b m Q) (f : Fair C N b) :
    (b:ℝ) ≤ 2 * tau N ^ 2 * (starts b).card := by
  have hl := h.lo
  have e := (unitLot h f (324*b) 0 (by omega) (by omega)).2
  have he : charge N b 1 0 0 = b := by simp [charge,dens]
  rw [he] at e
  refine e.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (by positivity))
  intro x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hx).1
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁,by omega⟩,hp⟩

end PairG
