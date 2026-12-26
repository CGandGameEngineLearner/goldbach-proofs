import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Finset

private def stepC (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
private def iterC (t x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => stepC y) t
private def arcC (h x n : ℕ) : Prop :=
  h < x ∧ x < 2*h ∧ x % 2 = 1 ∧ 0 < n ∧ iterC n x = h ∧ ∀ i < n, h < iterC i x
private def countC (x n : ℕ) := ((Finset.range (n+1)).filter (fun j => iterC j x % 2 = 1)).card
private noncomputable def arcD (k q : ℕ) : ℝ :=
  ((k : ℝ)+1) * Real.log 3 - ((k : ℝ)+(q : ℝ)+1) * Real.log 2
private noncomputable def slopeC (k q : ℕ) : ℝ := (2 : ℝ)^(k+q) / (3 : ℝ)^k

private theorem shiftC (a b t : ℕ) :
    2 ^ (b + Nat.totient (3^a) * t) ≡ 2^b [MOD 3^a] := by
  have co : Nat.Coprime 2 (3^a) := (show Nat.Coprime 2 3 by decide).pow_right a
  have he := ((Nat.ModEq.pow_totient co).pow t).mul_left (2^b)
  simpa only [pow_add, pow_mul, one_pow, mul_one] using he

private theorem baseC (k q B N : ℕ) :
    ∃ H : ℕ, N < H ∧ ∀ t : ℕ, let h := H + 2^(B+2)*3^k*t
      2^(B+2) ∣ h+1 ∧ 3^k ∣ 2^q*h+1 := by
  let R := 2^(B+2)
  let M := 3^k
  let A := 2^q*R
  have pm : 0 < M := by unfold M; positivity
  have pr : 0 < R := by unfold R; positivity
  have pq : 0 < 2^q := by positivity
  have co : Nat.Coprime A M := by
    unfold A R M
    rw [← pow_add]
    exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  let u := A^(Nat.totient M - 1)*(2^q-1)
  let L := u + M*(N+2)
  have pl : N+2 ≤ L :=
    (Nat.le_mul_of_pos_left (N+2) pm).trans (Nat.le_add_left _ _)
  have ph : N+2 ≤ R*L := pl.trans (Nat.le_mul_of_pos_left L pr)
  refine ⟨R*L-1,by omega,?_⟩
  intro t h
  have eq : h + 1 = R*(L+M*t) := by
    change R*L-1 + R*M*t + 1 = _
    rw [mul_add R L (M*t), ← mul_assoc R M t]
    omega
  refine ⟨⟨_,eq⟩,?_⟩
  have h1 : A * u ≡ 2^q-1 [MOD M] := by
    have ep : 0 < Nat.totient M := Nat.totient_pos.mpr pm
    unfold u
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ep]
    simpa only [one_mul] using (Nat.ModEq.pow_totient co).mul_right (2^q-1)
  have h2 : L+M*t ≡ u [MOD M] := by
    unfold L
    simp [Nat.ModEq, Nat.add_mod]
  have h3 : 2^q*h + 1 + (2^q-1) ≡ 0 + (2^q-1) [MOD M] := by
    rw [show 2^q*h + 1 + (2^q-1) = 2^q*(h+1) by rw [mul_add (2^q) h 1,mul_one]; omega,
        eq, ← mul_assoc, zero_add]
    exact (h2.mul_left A).trans h1
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ h3)

private def startC (h k q : ℕ) : ℕ :=
  2^k*((2^q*h+1)/3^k)-1

private theorem startSpec (h k q B : ℕ) (hb : B < k) (hr : 2^(B+2) ∣ h+1)
    (hm : 3^k ∣ 2^q*h+1) :
    let x := startC h k q
    h % 4 = 3 ∧ 2^k ∣ x+1 ∧ 3^k*(x+1) = 2^k*(2^q*h+1) ∧
      x % (2^B) = stepC h % (2^B) := by
  intro x
  have m4 : 4 ∣ h+1 := dvd_trans (show 2^2 ∣ 2^(B+2) from pow_dvd_pow 2 (by omega)) hr
  have ho : h % 4 = 3 := by omega
  let y := (2^q*h+1)/3^k
  have ey : 3^k*y = 2^q*h+1 := Nat.mul_div_cancel' hm
  have py : 0 < y := by
    apply Nat.pos_of_ne_zero
    intro h'
    rw [h',mul_zero] at ey
    omega
  have pr : 0 < 2^k*y := by positivity
  have ex : x+1 = 2^k*y := Nat.sub_add_cancel pr
  refine ⟨ho,⟨y,ex⟩,?_,?_⟩
  · rw [ex, mul_left_comm, ey]
  · have h1 : 2^B ∣ x+1 := dvd_trans (pow_dvd_pow 2 hb.le) ⟨y,ex⟩
    have h2 : 2^B ∣ stepC h + 1 := by
      refine (mul_dvd_mul_iff_left (show (2:ℕ) ≠ 0 by decide)).mp ?_
      rw [show 2 * (stepC h + 1) = 3*(h+1) by unfold stepC; split <;> omega,
          ← pow_succ']
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 (by omega : B+1 ≤ B+2)) hr) _
    exact Nat.ModEq.add_right_cancel' 1 (h1.modEq_zero_nat.trans h2.zero_modEq_nat)

open Finset

private theorem slopeBound (k q : ℕ) (s : Bool) (h : |arcD k q| < 1 / 8)
    (hs : if s then 0 < arcD k q else arcD k q < 0) :
    1 < slopeC k q ∧ slopeC k q < 2 ∧
      (if s then 2 * slopeC k q < 3 else 3 < 2 * slopeC k q) := by
  have hp : 0 < slopeC k q := by unfold slopeC; positivity
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hu := mul_pos h2 hp
  have hz := div_pos hu h3
  have hlog : Real.log (2 * slopeC k q / 3) = -arcD k q := by
    rw [Real.log_div hu.ne' h3.ne', Real.log_mul h2.ne' hp.ne']
    unfold slopeC arcD
    rw [Real.log_div (pow_ne_zero (k+q) h2.ne') (pow_ne_zero k h3.ne'),
        Real.log_pow, Real.log_pow, Nat.cast_add]
    ring
  have hlo := Real.one_sub_inv_le_log_of_pos hz
  have hhi := Real.log_le_sub_one_of_pos hz
  rw [hlog, inv_div] at hlo
  rw [hlog] at hhi
  obtain ⟨hneg, hpos⟩ := abs_lt.mp h
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hpos, hhi]
  · have hlt : 7 / 8 < 3 / (2 * slopeC k q) := by linarith only [hlo, hneg]
    rw [lt_div_iff₀ hu] at hlt
    linarith only [hlt]
  · by_cases hsign : s = true
    · rw [ite_eq_left hsign] at hs ⊢
      have hlt : 1 < 3 / (2 * slopeC k q) := by linarith only [hlo, hs]
      rw [lt_div_iff₀ hu, one_mul] at hlt
      exact hlt
    · rw [ite_eq_right hsign] at hs ⊢
      linarith only [hhi, hs]

open Finset

private theorem iterShiftC (x i : ℕ) :
    iterC (i+1) x = iterC i (stepC x) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg stepC ih

private theorem countShiftC (x n : ℕ) :
    countC x (n+1) = countC (stepC x) n + (if x % 2 = 1 then 1 else 0) := by
  unfold countC
  rw [card_filter, card_filter, sum_range_succ']
  simp only [iterShiftC]
  rfl

private def runC (h x n w : ℕ) : Prop :=
  iterC n x = h ∧ (∀ j < n, h < iterC j x) ∧ countC x n = w

private theorem prependC (h x n w : ℕ) (hx : h < x)
    (hy : runC h (stepC x) n w) :
    runC h x (n+1) (w + (if x % 2 = 1 then 1 else 0)) := by
  refine ⟨by rw [iterShiftC, hy.1], ?_, by rw [countShiftC, hy.2.2]⟩
  intro j hj
  cases j with
  | zero => exact hx
  | succ j =>
    rw [iterShiftC]
    exact hy.2.1 j (Nat.lt_of_succ_lt_succ hj)

private theorem evenRunC (h q : ℕ) (hh : 3 ≤ h) (ho : h % 4 = 3) :
    runC h (2^q * h) q 1 := by
  induction q with
  | zero =>
    have hp : h % 2 = 1 := by omega
    rw [Nat.pow_zero, Nat.one_mul]
    refine ⟨rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim, ?_⟩
    unfold countC
    rw [card_filter, sum_range_succ, sum_range_zero, Nat.zero_add]
    exact ite_eq_left hp
  | succ q ih =>
    have hp : 0 < 2^q := Nat.pow_pos (by decide)
    have hl : h ≤ 2^q * h := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right h (show 1 ≤ 2^q from hp)
    rw [Nat.pow_succ', Nat.mul_assoc]
    have hs : stepC (2 * (2^q * h)) = 2^q * h := by
      unfold stepC
      split <;> omega
    have hy : runC h (stepC (2 * (2^q * h))) q 1 := by rw [hs]; exact ih
    have hz : 2 * (2^q * h) % 2 ≠ 1 := by omega
    simpa only [ite_eq_right hz, Nat.add_zero] using
      prependC h (2 * (2^q * h)) q 1 (by omega) hy

private theorem oddRunC (h x k q : ℕ) (hh : 3 ≤ h) (ho : h % 4 = 3)
    (hx : h < x) (hdiv : 2^k ∣ x+1)
    (he : 3^k*(x+1) = 2^k*(2^q*h+1)) : runC h x (k+q) (k+1) := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at he
    have eq : x = 2^q*h := by omega
    rw [eq, Nat.zero_add]
    exact evenRunC h q hh ho
  | succ k ih =>
    obtain ⟨a, ha⟩ := hdiv
    rw [Nat.pow_succ', Nat.mul_assoc] at ha
    have hp : x % 2 = 1 := by omega
    have hs : stepC x + 1 = 3 * (2^k * a) := by
      unfold stepC
      split <;> omega
    have hd : 2^k ∣ stepC x + 1 := by
      refine ⟨3 * a, ?_⟩
      rw [hs, Nat.mul_left_comm]
    have he' : 3^k * (stepC x + 1) = 2^k * (2^q * h + 1) := by
      have h2 : 2 * (3^k * (stepC x + 1)) = 2 * (2^k * (2^q * h + 1)) := by
        calc
          _ = 3^k * (2 * (stepC x + 1)) := Nat.mul_left_comm _ _ _
          _ = 3^(k+1) * (x+1) := by
            rw [show 2 * (stepC x + 1) = 3 * (x+1) by omega, Nat.pow_succ, Nat.mul_assoc]
          _ = _ := by rw [he, Nat.pow_succ', Nat.mul_assoc]
      omega
    have hy := ih (stepC x) (by omega) hd he'
    rw [Nat.succ_add]
    simpa only [ite_eq_left hp] using prependC h x (k+q) (k+1) hx hy

private theorem arcOrbit (h x k q : ℕ) (hh : 3 ≤ h) (ho : h % 4 = 3)
    (hk : 0 < k) (hq : 0 < q) (hx : h < x) (hu : x < 2*h)
    (hdiv : 2^k ∣ x+1) (he : 3^k*(x+1) = 2^k*(2^q*h+1)) :
    arcC h x (k+q) ∧ countC x (k+q) = k+1 := by
  obtain ⟨hfinal, hbefore, hcount⟩ := oddRunC h x k q hh ho hx hdiv he
  refine ⟨⟨hx, hu, ?_, by omega, hfinal, hbefore⟩, hcount⟩
  obtain ⟨a,ha⟩ := hdiv
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ', Nat.mul_assoc] at ha
    omega

private theorem arcLogIrr : Irrational (Real.log 3 / Real.log 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rintro ⟨r, hr⟩
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  rw [Rat.cast_def] at hr
  have eq : (r.num : ℝ) * Real.log 2 = Real.log 3 * (r.den : ℝ) :=
    (div_eq_div_iff hd.ne' h2.ne').mp hr
  have hnum : 0 < (r.num : ℝ) := by
    apply lt_of_mul_lt_mul_right _ h2.le
    rw [zero_mul, eq]
    exact mul_pos h3 hd
  have hn : 0 ≤ r.num := by exact_mod_cast hnum.le
  have powers : (2 : ℝ) ^ r.num.toNat = (3 : ℝ) ^ r.den := by
    apply Real.log_injOn_pos
    · exact Set.mem_Ioi.mpr (pow_pos (by norm_num) _)
    · exact Set.mem_Ioi.mpr (pow_pos (by norm_num) _)
    · rw [Real.log_pow, Real.log_pow, ← Int.cast_natCast, Int.toNat_of_nonneg hn, eq,
        mul_comm (Real.log 3)]
  have natEq : (2 : ℕ) ^ r.num.toNat = 3 ^ r.den := by exact_mod_cast powers
  have dv : 3 ∣ (2 : ℕ) ^ r.num.toNat := by
    rw [natEq]
    exact dvd_pow_self 3 r.den_pos.ne'
  exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dv)

private theorem arcDense (a p c lo hi : ℝ) (hp : 0 < p)
    (hir : Irrational (a / p)) (h : lo < hi) :
    ∃ t : ℕ, ∃ m : ℤ,
      lo < (m : ℝ)*p - (c + (t : ℝ)*a) ∧ (m : ℝ)*p - (c + (t : ℝ)*a) < hi := by
  let _ : Fact (0 < p) := ⟨hp⟩
  have hz : DenseRange (fun t : ℤ => t • (a : AddCircle p)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hir
  have hd : DenseRange (fun t : ℕ => t • (a : AddCircle p)) :=
    denseRange_zsmul_iff_nsmul.mp hz
  have hd' : Dense (((↑) : ℝ → AddCircle p) ⁻¹'
      Set.range (fun t : ℕ => t • (a : AddCircle p))) :=
    QuotientAddGroup.dense_preimage_mk.mpr hd
  obtain ⟨r, hr, hlo, hhi⟩ := hd'.exists_between (show -c-hi < -c-lo by linarith)
  change ∃ t : ℕ, t • (a : AddCircle p) = (r : AddCircle p) at hr
  obtain ⟨t, ht⟩ := hr
  have he : (((t : ℝ)*a - r : ℝ) : AddCircle p) = 0 := by
    rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, ht, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff p).mp he
  rw [zsmul_eq_mul] at hm
  exact ⟨t, m, by linarith, by linarith⟩

private theorem choosePQ (Q M L : ℕ) (hM : 0 < M) (eps : ℝ) (hp : 0 < eps) (s : Bool) :
    ∃ k q : ℕ, L < k ∧ L < q ∧ (∃ t : ℕ, q = Q + M * t) ∧
      |arcD k q| < eps ∧ (if s then 0 < arcD k q else arcD k q < 0) := by
  let p := Real.log 3 - Real.log 2
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < p := sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hsmall : p ≤ Real.log 2 := by
    have h := Real.log_lt_log (show (0 : ℝ) < 3 by norm_num)
      (show (3 : ℝ) < 2 ^ (2 : ℕ) by norm_num)
    rw [Real.log_pow] at h
    norm_num at h
    unfold p
    linarith
  have hratio : Irrational (p / Real.log 2) := by
    unfold p
    rw [sub_div, div_self hb.ne']
    simpa only [Nat.cast_one] using arcLogIrr.sub_natCast 1
  have hir : Irrational (((M : ℝ) * Real.log 2) / p) := by
    rw [mul_div_assoc, ← inv_div]
    exact hratio.inv.natCast_mul hM.ne'
  let e := min eps (Real.log 2)
  have he : 0 < e := lt_min hp hb
  let lo : ℝ := if s then 0 else -e
  let hi : ℝ := if s then e else 0
  have width : lo < hi := by cases s <;> simp [lo, hi] <;> linarith
  have hlow : -e ≤ lo := by cases s <;> simp [lo]; linarith
  have hhigh : hi ≤ e := by cases s <;> simp [hi]; linarith
  let q₀ := Q + M * (L+3)
  obtain ⟨t, m, hl, hr⟩ := arcDense _ p ((q₀ : ℝ) * Real.log 2) lo hi hpos hir width
  let q := Q + M * (L+3+t)
  have hq : L+3 ≤ q := by
    have h := Nat.mul_le_mul_right (L+3+t) (show 1 ≤ M from hM)
    rw [one_mul] at h
    unfold q
    omega
  have hqeq : (q : ℝ) * Real.log 2 =
      (q₀ : ℝ) * Real.log 2 + (t : ℝ) * ((M : ℝ) * Real.log 2) := by
    unfold q q₀
    push_cast
    ring
  rw [← hqeq] at hl hr
  have hm : (L : ℝ) + 1 < (m : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hpos.le
    calc
      _ ≤ ((L : ℝ)+1) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hsmall (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      _ ≤ ((q : ℝ)-1) * Real.log 2 := by
        have hq' : (L : ℝ)+3 ≤ (q : ℝ) := by exact_mod_cast hq
        exact mul_le_mul_of_nonneg_right (by linarith) hb.le
      _ < _ := by
        have hle : e ≤ Real.log 2 := min_le_right _ _
        linarith only [hle, hlow, hl]
  have hm' : (L : ℤ) + 1 < m := by exact_mod_cast hm
  let k := m.toNat - 1
  have hk : L < k := by unfold k; omega
  have hki : (k : ℤ) + 1 = m := by unfold k; omega
  have hkr : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hki
  have heq : arcD k q = (m : ℝ)*p - (q : ℝ)*Real.log 2 := by
    rw [← hkr]
    unfold arcD p
    ring
  rw [← heq] at hl hr
  refine ⟨k, q, hk, by omega, ⟨L+3+t, rfl⟩, ?_, ?_⟩
  · have hep : e ≤ eps := min_le_left _ _
    rw [abs_lt]
    constructor <;> linarith only [hep, hlow, hhigh, hl, hr]
  · cases s <;> simp [lo, hi] at hl hr ⊢ <;> assumption

open Finset

private theorem bigC (k q B : ℕ) (s : Bool)
    (hlo : 1 < slopeC k q) (hhi : slopeC k q < 2)
    (hs : if s then 2 * slopeC k q < 3 else 3 < 2 * slopeC k q) :
    ∃ N : ℕ, ∀ h x : ℕ, N ≤ h → 3^k*(x+1) = 2^k*(2^q*h+1) →
      h < x ∧ x < 2*h ∧ (if s then 2*x+4*B < 3*h+1 else 3*h+1+4*B < 2*x) := by
  let b : ℝ := (2 : ℝ)^k / 3^k - 1
  have grow (u v : ℝ) (hu : 0 < u) :
      ∃ N : ℕ, ∀ h : ℕ, N ≤ h → v < (h : ℝ) * u := by
    obtain ⟨N, hN⟩ := exists_nat_gt (v / u)
    refine ⟨N, fun h hh => (div_lt_iff₀ hu).mp ?_⟩
    exact hN.trans_le (by exact_mod_cast hh)
  obtain ⟨N₁, h₁⟩ := grow (slopeC k q - 1) (-b) (sub_pos.mpr hlo)
  obtain ⟨N₂, h₂⟩ := grow (2 - slopeC k q) b (sub_pos.mpr hhi)
  obtain ⟨N₃, h₃⟩ : ∃ N : ℕ, ∀ h : ℕ, N ≤ h →
      (if s then 2 * b + 4 * (B : ℝ) - 1 < (h : ℝ) * (3 - 2 * slopeC k q)
       else 1 + 4 * (B : ℝ) - 2 * b < (h : ℝ) * (2 * slopeC k q - 3)) := by
    by_cases hsign : s = true
    · rw [ite_eq_left hsign] at hs
      simp only [ite_eq_left hsign]
      exact grow _ _ (sub_pos.mpr hs)
    · rw [ite_eq_right hsign] at hs
      simp only [ite_eq_right hsign]
      exact grow _ _ (sub_pos.mpr hs)
  refine ⟨N₁ + N₂ + N₃, ?_⟩
  intro h x hh he
  have hreal : (3 : ℝ)^k * ((x : ℝ) + 1) = 2^k * (2^q * (h : ℝ) + 1) := by
    exact_mod_cast he
  have hx : (x : ℝ) = slopeC k q * h + b := by
    have hx1 : (x : ℝ) + 1 = ((2 : ℝ)^(k+q) * h + 2^k) / 3^k := by
      rw [eq_div_iff (by positivity : (3 : ℝ)^k ≠ 0), mul_comm ((x : ℝ) + 1),
          hreal, pow_add, mul_add, mul_one, mul_assoc]
    rw [add_div, ← div_mul_eq_mul_div₀] at hx1
    unfold slopeC b
    linarith only [hx1]
  have hleft := h₁ h (by omega)
  have hright := h₂ h (by omega)
  have hsign := h₃ h (by omega)
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show (h : ℝ) < x by linarith only [hx, hleft])
  · exact_mod_cast (show (x : ℝ) < 2 * h by linarith only [hx, hright])
  · by_cases htrue : s = true
    · rw [ite_eq_left htrue] at hsign ⊢
      exact_mod_cast (show 2 * (x : ℝ) + 4 * (B : ℝ) < 3 * (h : ℝ) + 1 by
        linarith only [hx, hsign])
    · rw [ite_eq_right htrue] at hsign ⊢
      exact_mod_cast (show 3 * (h : ℝ) + 1 + 4 * (B : ℝ) < 2 * (x : ℝ) by
        linarith only [hx, hsign])

private def readyC (B : ℕ) (eps : ℝ) (s : Bool) (k q : ℕ) : Prop :=
  B < k ∧ 0 < q ∧ |arcD k q| < eps ∧
    (if s then 0 < arcD k q else arcD k q < 0)

private theorem seqC (B : ℕ) (eps : ℝ) (sign : ℕ → Bool) (hp : 0 < eps) :
    ∃ k q : ℕ → ℕ, (∀ i, readyC B eps (sign i) (k i) (q i)) ∧
      StrictMono k ∧ StrictMono q ∧
      ∀ i j, i ≤ j → 2^q j ≡ 2^q i [MOD 3^k i] := by
  classical
  have step (i : ℕ) (v : ℕ × ℕ) : ∃ w : ℕ × ℕ,
      readyC B eps (sign i) w.1 w.2 ∧ v.1 < w.1 ∧ v.2 < w.2 ∧
      2^w.2 ≡ 2^v.2 [MOD 3^v.1] := by
    obtain ⟨a,b,ha,hb,⟨t,ht⟩,he,hs⟩ :=
      choosePQ v.2 (Nat.totient (3^v.1)) (B+v.1+v.2) (Nat.totient_pos.mpr (by positivity))
        eps hp (sign i)
    refine ⟨(a,b),⟨show B < a by omega,show 0 < b by omega,he,hs⟩,show v.1 < a by omega,?_,?_⟩
    · change v.2 < b
      omega
    · change 2^b ≡ 2^v.2 [MOD 3^v.1]
      rw [ht]
      exact shiftC v.1 v.2 t
  let u : ℕ → ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ × ℕ) (0,0) (fun i v => Classical.choose (step i v))
  let k (i : ℕ) := (u (i+1)).1
  let q (i : ℕ) := (u (i+1)).2
  have sp (i : ℕ) : readyC B eps (sign i) (k i) (q i) ∧
      (u i).1 < k i ∧ (u i).2 < q i ∧ 2^q i ≡ 2^(u i).2 [MOD 3^(u i).1] :=
    Classical.choose_spec (step i (u i))
  have hk : StrictMono k := strictMono_nat_of_lt_succ (fun i => (sp (i+1)).2.1)
  have hq : StrictMono q := strictMono_nat_of_lt_succ (fun i => (sp (i+1)).2.2.1)
  refine ⟨k,q,fun i => (sp i).1,hk,hq,?_⟩
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact Nat.ModEq.rfl
  | succ j le ih =>
    have hm : 2^q (j+1) ≡ 2^q j [MOD 3^k j] := (sp (j+1)).2.2.2
    exact (hm.of_dvd (pow_dvd_pow 3 (hk.monotone le))).trans ih

theorem Conjectures.Collatz.BridgeSharedSigns : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ j < n, h < X j x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range (n + 1)).filter (fun j => X j x % 2 = 1)).card; let D : ℕ → ℕ → ℝ := fun k n => (k : ℝ) * Real.log 3 - ((n : ℝ) + 1) * Real.log 2; ∀ (d B : ℕ) (ε : ℝ) (sign : ℕ → Bool), 0 < d → 0 < ε → ∃ (H : ℕ) (K n : ℕ → ℕ), B < H ∧ (∀ i < d, 0 < K i ∧ 0 < n i) ∧ (∀ i < d, ∀ j < d, i < j → K i < K j ∧ n i < n j) ∧ (∀ t : ℕ, let h := H + 2 ^ (B + 2) * 3 ^ (K (d - 1) - 1) * t; 3 ≤ h ∧ h % 4 = 3 ∧ ∃ x : ℕ → ℕ, (∀ i < d, ∀ j < d, i < j → x i ≠ x j) ∧ (∀ i < d, Arc h (x i) (n i) ∧ W (x i) (n i) = K i ∧ x i % (2 ^ B) = T h % (2 ^ B) ∧ |D (K i) (n i)| < ε ∧ (if sign i then 2 * x i + 4 * B < 3 * h + 1 ∧ 0 < D (K i) (n i) else 3 * h + 1 + 4 * B < 2 * x i ∧ D (K i) (n i) < 0))))) := by
  classical
  intro T X Arc W D d B eps sign hd he
  obtain ⟨k,q,hp,hk,hq,halign⟩ := seqC B (min eps (1/8)) sign (lt_min he (by norm_num))
  have hbig (i : ℕ) : ∃ N : ℕ, ∀ h x : ℕ, N ≤ h →
      3^(k i)*(x+1) = 2^(k i)*(2^(q i)*h+1) →
      h < x ∧ x < 2*h ∧
      (if sign i then 2*x+4*B < 3*h+1 else 3*h+1+4*B < 2*x) := by
    have hi := hp i
    obtain ⟨lo,up,sg⟩ := slopeBound (k i) (q i) (sign i)
      (lt_min_iff.mp hi.2.2.1).2 hi.2.2.2
    exact bigC _ _ _ _ lo up sg
  obtain ⟨N,hN⟩ := Classical.axiomOfChoice hbig
  let j := d-1
  let M := (Finset.range d).sup N
  obtain ⟨H,hH,hall⟩ := baseC (k j) (q j) B (M+B+3)
  have hn (i l : ℕ) (hil : i < l) : k i + q i < k l + q l :=
    Nat.add_lt_add (hk hil) (hq hil)
  refine ⟨H,fun i => k i+1,fun i => k i+q i,by omega,?_,?_,?_⟩
  · intro i _
    exact ⟨Nat.succ_pos _,(hp i).2.1.trans_le (Nat.le_add_left _ _)⟩
  · intro i _ l _ hil
    exact ⟨Nat.succ_lt_succ (hk hil),hn i l hil⟩
  intro t h
  have hh : H ≤ h := Nat.le_add_right _ _
  have h3 : 3 ≤ h := by omega
  have hr : 2^(B+2) ∣ h+1 := (hall t).1
  have h4 : 4 ∣ h+1 := dvd_trans (show 2^2 ∣ 2^(B+2) from pow_dvd_pow 2 (by omega)) hr
  have ho : h % 4 = 3 := by omega
  let x := fun i => startC h (k i) (q i)
  have claims (i : ℕ) (hi : i < d) :
      arcC h (x i) (k i + q i) ∧ countC (x i) (k i+q i) = k i+1 ∧
      x i % 2^B = stepC h % 2^B ∧ |D (k i+1) (k i+q i)| < eps ∧
      (if sign i then 2*x i+4*B < 3*h+1 ∧ 0 < D (k i+1) (k i+q i)
       else 3*h+1+4*B < 2*x i ∧ D (k i+1) (k i+q i) < 0) := by
    have le : i ≤ j := by unfold j; omega
    have div : 3^(k i) ∣ 2^(q j)*h+1 :=
      dvd_trans (pow_dvd_pow 3 (hk.monotone le)) (hall t).2
    have di : 3^(k i) ∣ 2^(q i)*h+1 :=
      Nat.modEq_zero_iff_dvd.mp
        ((((halign i j le).symm.mul_right h).add_right 1).trans div.modEq_zero_nat)
    obtain ⟨_,hx,eq,con⟩ := startSpec h (k i) (q i) B (hp i).1 hr di
    have hiM : N i ≤ M := Finset.le_sup (f := N) (mem_range.mpr hi)
    obtain ⟨lo,up,sg⟩ := hN i h (x i) (by omega) eq
    obtain ⟨a,c⟩ := arcOrbit h (x i) (k i) (q i) h3 ho
      (Nat.zero_le B |>.trans_lt (hp i).1) (hp i).2.1 lo up hx eq
    have ed : D (k i+1) (k i+q i) = arcD (k i) (q i) := by
      dsimp [D,arcD]
      simp only [Nat.cast_add,Nat.cast_one]
    rw [ed]
    refine ⟨a,c,con,(lt_min_iff.mp (hp i).2.2.1).1,?_⟩
    have sd := (hp i).2.2.2
    split <;> rename_i e <;> simp only [e, ↓reduceIte] at sg sd <;> exact ⟨sg,sd⟩
  refine ⟨h3,ho,x,?_,claims⟩
  intro i hi l hl hil eq
  have bad := (claims l hl).1.2.2.2.2.2 _ (hn i l hil)
  rw [← eq,(claims i hi).1.2.2.2.2.1] at bad
  exact lt_irrefl _ bad
