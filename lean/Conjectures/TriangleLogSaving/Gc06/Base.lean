import Conjectures.TriangleLogSaving.Gc06.Coords

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

private theorem powersFree {I : Type} [Fintype I] (r : ℕ) (e : I → ℕ)
    (h : Function.Injective e) :
    Free (fun j => (2*(r:ℤ)+1) ^ e j) r := by
  intro d hd hz j
  by_contra hh
  obtain ⟨x,hx,hm⟩ := exists_min_image (univ.filter fun i => d i ≠ 0) e
    ⟨j,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
  have hn := (mem_filter.mp hx).2
  let b : ℤ := 2*(r:ℤ)+1
  have dv : b^(e x+1) ∣ ∑ i ∈ univ.erase x, d i*b^e i := by
    refine dvd_sum fun i hi => ?_
    by_cases hf : d i = 0
    · simp [hf]
    have he := hm i (mem_filter.mpr ⟨mem_univ i,hf⟩)
    have hx' := h.ne (mem_erase.mp hi).1
    exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _
  change (∑ i, d i*b^e i) = 0 at hz
  rw [← sum_erase_add _ _ (mem_univ x)] at hz
  rw [eq_neg_of_add_eq_zero_left hz,dvd_neg,pow_succ,mul_comm (d x)] at dv
  have hz' : b^e x ≠ 0 := by unfold b; positivity
  have := Int.natAbs_le_of_dvd_ne_zero ((mul_dvd_mul_iff_left hz').mp dv) hn
  unfold b at this
  have := abs_le.mp (hd x)
  omega

theorem basis_exists (k : ℕ) : ∃ s : Ix k → ℤ, UnitS s := by
  let f := Fintype.equivFin (Option (Fin k))
  let g := Equiv.swap (3:Fin 4) 0
  let e := fun j : Ix k => 4*(f j.2).val + (g j.1).val
  have h : Function.Injective e := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    change 4*(f y).val + (g x).val = 4*(f y').val + (g x').val at he
    have ea : (g x).val = (g x').val := by omega
    have eb : (f y).val = (f y').val := by omega
    exact Prod.ext (g.injective (Fin.ext ea)) (f.injective (Fin.ext eb))
  let r := distBound k
  refine ⟨_,powersFree r e h,fun j => by positivity,?_⟩
  intro i j
  obtain ⟨m,hm⟩ := (show Odd (2*r+1) from ⟨r,rfl⟩).pow (n:=(g i).val) |>.exists_bit1
  refine ⟨m,?_⟩
  have ee : e (i,some j) = (g i).val + e (3,some j) := by simp [e,g,add_comm]
  rw [ee,pow_add]
  congr 1
  exact_mod_cast hm

variable {k : ℕ} {s : Ix k → ℤ}

theorem enlarge (hs : UnitS s) {r : ℤ} (hr : 0 < r) :
    UnitS (fun j => s j*r) := by
  refine ⟨?_,fun j => mul_pos (hs.2.1 j) hr,?_⟩
  · intro d hd hz
    simp only [enc,← mul_assoc,← sum_mul] at hz
    exact hs.1 d hd ((mul_eq_zero.mp hz).resolve_right hr.ne')
  intro i j
  obtain ⟨n,hn⟩ := hs.2.2 i j
  exact ⟨n,by dsimp only; rw [hn,mul_assoc]⟩

theorem coords (hs : UnitS s) {d e : Ix k → ℤ} (hd : ∀ j, |d j| ≤ 16)
    (he : ∀ j, |e j| ≤ 16) (h : enc s d = enc s e) : d = e := by
  have hi : 32 ≤ (distBound k : ℤ) := by
    exact_mod_cast (show 32 ≤ distBound k from Nat.le_mul_of_pos_right 32 (by positivity))
  have hh : enc s (fun j => d j-e j) = 0 := by
    simp only [enc,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr h
  funext j
  exact sub_eq_zero.mp (hs.1 _ (fun l => by have h1 := abs_le.mp (hd l); have h2 := abs_le.mp (he l); rw [abs_le]; omega) hh j)

theorem enc_add (s a b : Ix k → ℤ) : enc s (a+b) = enc s a+enc s b := by
  simp [enc,add_mul,sum_add_distrib]
theorem enc_sub (s a b : Ix k → ℤ) : enc s (a-b) = enc s a-enc s b := by
  simp [enc,sub_mul,sum_sub_distrib]
theorem enc_wave (s : Ix k → ℤ) (i : Fin 4) (ε : Face k) :
    enc s (wave i ε) = tip s i ε := by
  unfold enc
  rw [Fintype.sum_prod_type]
  rw [sum_comm]
  simp [wave,ite_mul,tip]
theorem bit_abs (b : Bool) : |bit b| = 1 := by cases b <;> norm_num [bit]
theorem bit_inj : Function.Injective bit := by decide
theorem wave_abs (i : Fin 4) (ε : Face k) (j : Ix k) : |wave i ε j| ≤ 1 := by
  unfold wave
  split <;> simp [bit_abs]
theorem tip_eq (hs : UnitS s) {i j : Fin 4} {ε η : Face k}
    (e : tip s i ε = tip s j η) : i = j ∧ ε = η := by
  rw [← enc_wave,← enc_wave] at e
  have he := coords hs (fun l => (wave_abs _ _ l).trans (by decide))
    (fun l => (wave_abs _ _ l).trans (by decide)) e
  have h : i = j := by
    by_contra hh
    have eq := congrFun he (i,none)
    simp [wave,hh] at eq
    have := bit_abs (ε none)
    simp [eq] at this
  subst j
  refine ⟨rfl,funext fun t => bit_inj ?_⟩
  simpa [wave] using congrFun he (i,t)
theorem full_iff {x : ℤ} {i : Fin 4} : x ∈ full s i ↔ ∃ ε, x = tip s i ε := by
  change x ∈ univ.image (tip s i) ↔ _
  simp [eq_comm]
theorem full_card (hs : UnitS s) (i : Fin 4) : (full s i).card = 2^(k+1) := by
  change (univ.image (tip s i)).card = _
  rw [card_image_of_injective _ (fun _ _ h => (tip_eq hs h).2)]
  simp [Face]
theorem tip_neg (s : Ix k → ℤ) (i : Fin 4) (ε : Face k) :
    tip s i (fun j => !ε j) = -tip s i ε := by
  unfold tip
  rw [← sum_neg_distrib]
  exact sum_congr rfl (fun j _ => by cases h : ε j <;> simp [bit,h])
end TileC
