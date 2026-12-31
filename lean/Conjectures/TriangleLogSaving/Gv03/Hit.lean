import Conjectures.TriangleLogSaving.Gv03.Grid

open Finset
open scoped Classical
noncomputable section
namespace CellP

private theorem roughIff {n v : ℕ} (hv : v ∈ seg n) (h : 2 < n-v) :
    v ∈ rough n ↔ boundP n < (n-v).minFac := by
  have hpos := (Nat.minFac_prime (show n-v ≠ 1 by omega)).pos
  rw [rough, mem_filter, and_iff_right hv, Real.lt_log_iff_exp_lt (by exact_mod_cast hpos),
    boundP, Nat.floor_lt (Real.exp_pos _).le]

private theorem sameShift {n x v a b : ℕ} (hn : 1024 ≤ n)
    (he : Even (step n)) (hx : x ∈ seg n) (hv : v ∈ seg n) (hp : (n-x).Prime)
    (heq : x + b * step n = v + a * step n) :
    v ∈ rough n ↔ good (oddP (boundP n)) (step n) a {b} (n-x) := by
  have hx' := (mem_Ico.mp hx).2
  have hv' := (mem_Ico.mp hv).2
  unfold finish at hx' hv'
  have h : 2 < n-v := by omega
  have eq : n-x + a * step n = n-v + b * step n := by omega
  have hd (p : ℕ) : (n-x + a * step n) % p = (b * step n) % p ↔ p ∣ n-v := by
    rw [eq, Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro hm
      have hmod : n-v + b * step n ≡ 0 + b * step n [MOD p] := by
        rw [zero_add]
        exact hm
      exact Eq.trans (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hmod) (Nat.zero_mod p)
    · intro hm
      rw [Nat.add_mod, hm, zero_add, Nat.mod_mod]
  have hodd : ¬2 ∣ n-v := by
    intro hdv
    have d := even_iff_two_dvd.mp he
    have dx := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right d a)).mpr
      (eq.symm ▸ dvd_add hdv (dvd_mul_of_dvd_right d b) : 2 ∣ n-x + a * step n)
    have ho := hp.eq_two_or_odd
    rw [Nat.dvd_iff_mod_eq_zero] at dx
    omega
  rw [roughIff hv h]
  constructor
  · intro hm p hp' c hc
    obtain ⟨hle, hp''⟩ := Nat.mem_primesLE.mp (mem_erase.mp hp').2
    obtain rfl := mem_singleton.mp hc
    intro hf
    exact hm.not_ge ((Nat.minFac_le_of_dvd hp''.two_le ((hd p).mp hf)).trans hle)
  · intro hg
    by_contra! hf
    have hp' := Nat.minFac_prime (show n-v ≠ 1 by omega)
    have hne : (n-v).minFac ≠ 2 := by
      intro ha
      exact hodd (ha ▸ Nat.minFac_dvd (n-v))
    exact hg _ (mem_erase.mpr ⟨hne, Nat.mem_primesLE.mpr ⟨hf, hp'⟩⟩) b
      (mem_singleton_self _) ((hd _).mpr (Nat.minFac_dvd _))

theorem hitB (n a x : ℕ) (hn : 1024 ≤ n) (ht : 2 ≤ tau n) (hy : 2*boundP n < n)
    (hh : 0 < step n) (he : Even (step n)) (hx : x ∈ block n a) (hp : (n-x).Prime) :
    0 < seen n x ∧ (hits n a (freq n) (n-x)).card ≤ seen n x - 1 ∧
      seen n x - 1 ≤ (hits n a (freq n + 1) (n-x)).card := by
  obtain ⟨hx, ha⟩ := mem_filter.mp hx
  obtain ⟨hxl, hxu⟩ := mem_Ico.mp hx
  have hy' : boundP n < n-x := by unfold finish at hxu; omega
  have htwo : 2 ≤ boundP n := by
    apply Nat.le_floor
    norm_num
    linarith [Real.add_one_le_exp (tau n)]
  let W := (rough n).filter (fun v => v % step n = x % step n)
  have hw : x ∈ W := by
    refine mem_filter.mpr ⟨(roughIff hx (htwo.trans_lt hy')).mpr ?_, rfl⟩
    rwa [hp.minFac_eq]
  let r := (x - start n) % step n
  let f := fun b : ℕ => start n + r + b * step n
  let g := fun v : ℕ => (v - start n) / step n
  have hr : r < step n := Nat.mod_lt _ hh
  have hfg (v : ℕ) (hv : start n ≤ v) (hvx : v % step n = x % step n) : f (g v) = v := by
    have hd : v - start n ≡ x - start n [MOD step n] := by
      apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (start n))
      rw [Nat.add_sub_of_le hv, Nat.add_sub_of_le hxl]
      exact hvx
    have hv' : (v - start n) % step n = r := hd
    dsimp [f, g]
    rw [← hv', Nat.mul_comm _ (step n), add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hv]
  have hfa : f a = x := by rw [← ha]; exact hfg x hxl rfl
  have inj : Function.Injective f := by
    intro b c h
    exact Nat.mul_right_cancel hh (Nat.add_left_cancel h)
  have hf (b : ℕ) (hb : f b ∈ seg n) :
      f b ∈ rough n ↔ good (oddP (boundP n)) (step n) a {b} (n-x) := by
    apply sameShift hn he hx hb hp
    rw [← hfa]
    dsimp [f]
    omega
  change 0 < W.card ∧ _ ≤ W.card - 1 ∧ W.card - 1 ≤ _
  rw [← card_erase_of_mem hw]
  refine ⟨card_pos.mpr ⟨x, hw⟩, card_le_card_of_injOn f ?_ inj.injOn,
    card_le_card_of_injOn g ?_ ?_⟩
  · intro b hb
    obtain ⟨hb, hg⟩ := mem_filter.mp hb
    obtain ⟨hne, hb⟩ := mem_erase.mp hb
    have hb' := (Nat.le_div_iff_mul_le hh).mp (mem_range.mp hb : b+1 ≤ (seg n).card / step n)
    rw [seg, Nat.card_Ico, Nat.succ_mul] at hb'
    have hs : f b ∈ seg n := by
      apply mem_Ico.mpr
      dsimp [f]
      omega
    refine mem_erase.mpr ⟨fun h => hne (inj (h.trans hfa.symm)), mem_filter.mpr
      ⟨(hf b hs).mpr hg, ?_⟩⟩
    rw [← hfa]
    simp only [f, Nat.add_mul_mod_self_right]
  · intro v hv
    obtain ⟨hne, hw'⟩ := mem_erase.mp hv
    obtain ⟨hv', hmod⟩ := mem_filter.mp hw'
    have hs := (mem_filter.mp hv').1
    obtain ⟨hvl, hvu⟩ := mem_Ico.mp hs
    have eq := hfg v hvl hmod
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_range.mpr ?_⟩, ?_⟩
    · intro heq
      exact hne (eq.symm.trans ((congrArg f heq).trans hfa))
    · apply Nat.lt_succ_of_le
      apply Nat.div_le_div_right
      rw [seg, Nat.card_Ico]
      omega
    · apply (hf _ (eq.symm ▸ hs)).mp
      rwa [eq]
  · intro v hv w hw' heq
    obtain ⟨hv', hvm⟩ := mem_filter.mp (mem_erase.mp hv).2
    obtain ⟨hw'', hwm⟩ := mem_filter.mp (mem_erase.mp hw').2
    have ev := hfg v (mem_Ico.mp (mem_filter.mp hv').1).1 hvm
    have ew := hfg w (mem_Ico.mp (mem_filter.mp hw'').1).1 hwm
    exact ev.symm.trans ((congrArg f heq).trans ew)

end CellP
