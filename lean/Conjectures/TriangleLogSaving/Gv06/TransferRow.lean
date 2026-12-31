import Conjectures.TriangleLogSaving.Gv06.Frame

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PairG
open CellP

def spot (n : ℕ) (e : Row) (i : Fin 4) : ℕ := ![n-e.u,n-(e.y-e.d),n-(e.u-e.d),n-e.y] i
def okay (n x : ℕ) := x ∈ (Icc 1 n).filter (fun x => n ≤ 4*x ∧ 2*x < n) ∧ Real.sqrt (Real.log n) < Real.log (n-x).minFac

private lemma okBound {N n x : ℕ} (hn : 1 ≤ n) (hu : n ≤ N)
    (hx : x ∈ (Icc 1 n).filter (fun x => n ≤ 4*x ∧ 2*x < n))
    (hp : boundP N < (n-x).minFac) : okay n x := by
  refine ⟨hx, ?_⟩
  have he : Real.exp (tau N) < ((n-x).minFac:ℝ) := Nat.lt_of_floor_lt hp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  exact (Real.sqrt_le_sqrt (Real.log_le_log hn' (by exact_mod_cast hu))).trans_lt
    ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans he)).mpr he)

theorem oldOK {N b m Q n : ℕ} (h : Frame N b m Q) (hl : 1199*b ≤ n) (hh : n ≤ 1203*b) (x : ℕ) (hx : x ∈ B n) : okay n x := by
  have := h.bn
  have := h.lo
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  have hu := (mem_filter.mp hx).2
  apply okBound (by omega) (by omega : n ≤ N) hx
  rw [hp.minFac_eq]
  exact h.yn.trans_le (by omega)

private lemma above {N u : ℕ} (hu : 1 < u) (ho : Odd u) (hs : safe N u) :
    boundP N < u.minFac := by
  by_contra! h
  have hd := Nat.minFac_dvd u
  obtain ⟨k,hk⟩ := ho
  exact hs _ (mem_erase.mpr ⟨by intro he; rw [he] at hd; omega,
    Nat.mem_primesLE.mpr ⟨h,Nat.minFac_prime (by omega)⟩⟩) hd

private lemma cleanHit {n b m : ℕ} {e : Row} (hc : Clean n m e)
    (hd : step b m e.d) (hu : e.d ≤ e.u) (hun : e.u ≤ n)
    (hy : e.d ≤ e.y) (hyn : e.y ≤ n) (i : Fin 4) (a : ℕ) (ha : a ∈ A n)
    (hm : (m:ℤ) ∣ (spot n e i:ℤ)-a) :
    (i = 0 ∧ spot n e i = a) ∨ (i = 2 ∧ spot n e i = a + e.d) := by
  have hdv : (m:ℤ) ∣ e.d := Int.natCast_dvd_natCast.mpr
    ((dvd_mul_left m 2).trans hd.2.2)
  fin_cases i
  · change (m:ℤ) ∣ ((n-e.u:ℕ):ℤ)-a at hm
    exact Or.inl ⟨rfl,(hc.1 a ha (Nat.modEq_iff_dvd.mpr hm)).symm⟩
  · change (m:ℤ) ∣ ((n-(e.y-e.d):ℕ):ℤ)-a at hm
    exfalso
    apply hc.2 a ha
    apply Nat.modEq_iff_dvd.mpr
    convert dvd_sub hm hdv using 1
    omega
  · change (m:ℤ) ∣ ((n-(e.u-e.d):ℕ):ℤ)-a at hm
    have ha' := hc.1 a ha (Nat.modEq_iff_dvd.mpr (by
      convert dvd_sub hm hdv using 1
      omega))
    exact Or.inr ⟨rfl, show n-(e.u-e.d) = a+e.d by omega⟩
  · change (m:ℤ) ∣ ((n-e.y:ℕ):ℤ)-a at hm
    exact (hc.2 a ha (Nat.modEq_iff_dvd.mpr hm)).elim

theorem rowOK {N b m Q n : ℕ} {E : Finset Row} (h : Frame N b m Q) (hl : 1199*b ≤ n) (hh : n ≤ 1203*b) (hE : Batch N b m Q n E) (e : Row) (he : e ∈ E) :
    (∀ i, okay n (spot n e i)) ∧ (∀ i, spot n e i ∈ B n ↔ 2 ≤ i.val) ∧
    (∀ i, spot n e i ∈ A n ↔ i = 0) ∧ (∀ i, ∀ a ∈ A n, ∀ j : ℤ, Odd j ∨
    (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) → (spot n e i : ℤ)-a ≠ j*m) := by
  obtain ⟨hd,hu,hU,hy,hY,-,-,pu,py,ou,oy,su,sy,nu,ny⟩ := hE.1.1 e he
  obtain ⟨hp,hc⟩ := hE.2.1 e he
  have hb := h.bn
  have hn := h.lo
  have dl := hd.1
  have dh := hd.2.1
  have hit := cleanHit hc hd (by omega) (by omega) (by omega) (by omega)
  have hi (i : Fin 4) : spot n e i ∈ (Icc 1 n).filter (fun x => n ≤ 4*x ∧ 2*x < n) := by
    rw [mem_filter, mem_Icc]
    fin_cases i <;> norm_num [spot] <;> omega
  have hb' (i : Fin 4) : spot n e i ∈ B n ↔ 2 ≤ i.val := by
    rw [B, mem_filter, and_iff_right (hi i)]
    fin_cases i
    · change (n-(n-e.u)).Prime ↔ 2 ≤ 0
      rw [Nat.sub_sub_self (by omega)]
      simp [nu]
    · change (n-(n-(e.y-e.d))).Prime ↔ 2 ≤ 1
      rw [Nat.sub_sub_self (by omega)]
      simp [ny]
    · change (n-(n-(e.u-e.d))).Prime ↔ 2 ≤ 2
      rw [Nat.sub_sub_self (by omega)]
      simp [pu]
    · change (n-(n-e.y)).Prime ↔ 2 ≤ 3
      rw [Nat.sub_sub_self (by omega)]
      simp [py]
  refine ⟨?_,hb',?_,?_⟩
  · intro i
    by_cases h2 : 2 ≤ i.val
    · exact oldOK h hl hh _ ((hb' i).mpr h2)
    apply okBound (by omega) (by omega : n ≤ N) (hi i)
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · change boundP N < (n-(n-e.u)).minFac
      rw [Nat.sub_sub_self (by omega)]
      exact above (by omega) ou su
    · change boundP N < (n-(n-(e.y-e.d))).minFac
      rw [Nat.sub_sub_self (by omega)]
      exact above (by omega) oy sy
  · intro i
    constructor
    · intro ha
      rcases hit i _ ha (by simp) with h0|h2
      · exact h0.1
      have := h2.2
      omega
    rintro rfl
    exact mem_filter.mpr ⟨hi 0,(mem_filter.mp hp).2⟩
  intro i a ha j hj eq
  have hm : (m:ℤ) ≠ 0 := by exact_mod_cast h.mp.ne'
  rcases hit i a ha (by rw [eq]; exact dvd_mul_left _ _) with ⟨-,hz⟩|⟨-,hz⟩
  · rw [hz,sub_self] at eq
    have hj0 := (mul_eq_zero.mp eq.symm).resolve_right hm
    rcases hj with ⟨k,hk⟩|⟨hne,-⟩ <;> omega
  have hdj : (e.d:ℤ) = j*m := by omega
  rcases hj with ⟨k,hk⟩|⟨-,hj⟩
  · obtain ⟨t,ht⟩ := hd.2.2
    have hjt : j = 2*(t:ℤ) := by
      apply mul_right_cancel₀ hm
      rw [← hdj,ht]
      push_cast
      ring
    omega
  · have hh' := congrArg Int.natAbs hdj
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hh'
    rw [mul_assoc, ← hh'] at hj
    omega

end PairG
