import Conjectures.TriangleLogSaving.Lc02.Weigh
import Conjectures.TriangleLogSaving.Lc02.Upper
import Mathlib.Data.Nat.Factorial.Basic

open Finset

namespace LC02

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private lemma keyCert :
    (allKey.all fun z =>
      decide (4363 ≤ pk z ∧ 2*15015*invKey z % pk z = 1)) = true := by
  decide +kernel

lemma keyGood {z : ℕ} (hz : z ∈ allKey) :
    4363 ≤ pk z ∧ 2*15015*invKey z ≡ 1 [MOD pk z] := by
  have ht := of_decide_eq_true (List.all_eq_true.mp keyCert z hz)
  exact ⟨ht.1,ht.2.trans (Nat.mod_eq_of_lt (by omega : 1 < pk z)).symm⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private lemma extraCert :
    ((List.range 139).all fun i =>
      let p := 4363+i
      (allKey.any fun z => decide (pk z = p)) ||
      [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67].any fun d =>
        decide (2 ≤ d ∧ d < p ∧ p % d = 0)) = true := by
  decide +kernel

private lemma tinyPresent {p : ℕ} (hp : 4363 ≤ p) (hp' : p ≤ 4501) (hpp : p.Prime) :
    ∃ z ∈ allKey, pk z = p := by
  have h := List.all_eq_true.mp extraCert (p-4363) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [Nat.add_sub_of_le hp, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  rcases h with ⟨z,hz,he⟩ | ⟨d,_,hd⟩
  · exact ⟨z,hz,of_decide_eq_true he⟩
  · obtain ⟨hd₁,hd₂,hd₃⟩ := of_decide_eq_true hd
    exact (Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd₃) hd₁ hd₂ hpp).elim

private lemma mass_has {z : ℕ} {l : List ℕ} (hz : z ∈ l) : pk z ∣ masses l := by
  induction l with
  | nil => simp at hz
  | cons y l ih =>
    change pk z ∣ pk y * masses l
    rcases List.mem_cons.mp hz with e|h
    · rw [e]; exact Nat.dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

private lemma detected {p : ℕ} (hp : p.Prime) (l : List ℕ) (h : p ∣ masses l) :
    ∃ z ∈ l, p ∣ pk z := by
  induction l with
  | nil => exact (hp.not_dvd_one h).elim
  | cons y l ih =>
    change p ∣ pk y * masses l at h
    rcases hp.dvd_mul.mp h with h|h
    · exact ⟨y,List.mem_cons_self,h⟩
    · obtain ⟨z,hz,hd⟩ := ih h
      exact ⟨z,List.mem_cons_of_mem y hz,hd⟩

set_option maxRecDepth 52000 in
set_option maxHeartbeats 6000000 in
private lemma small_gcd :
    (masses groupKey).gcd (Nat.factorial 2115) = 1 := by decide +kernel

set_option maxRecDepth 24000 in
private lemma pk_bound : (groupKey.all fun z => decide (pk z ≤ 9218586)) = true := by
  decide +kernel

private lemma mass_refl {p : ℕ} (hp : p.Prime) (hbig : 4363 ≤ p) (h : weight p ≠ 0) :
    ∃ z ∈ groupKey, pk z = p := by
  have divides : p ∣ masses posit ∨ p ∣ masses negat ∨ p ∣ masses twice := by
    by_contra! hh
    apply h
    simp only [weight, ← Nat.dvd_iff_mod_eq_zero,ite_eq_right hh.1,ite_eq_right hh.2.1,ite_eq_right hh.2.2,ite_self]
  have he : ∃ z ∈ groupKey, p ∣ pk z := by
    rcases divides with h|h|h
    · obtain ⟨z,hz,hd⟩ := detected hp posit h
      exact ⟨z,by simp [groupKey,hz],hd⟩
    · obtain ⟨z,hz,hd⟩ := detected hp negat h
      exact ⟨z,by simp [groupKey,hz],hd⟩
    · obtain ⟨z,hz,hd⟩ := detected hp twice h
      exact ⟨z,by simp [groupKey,hz],hd⟩
  obtain ⟨z,hz,hd⟩ := he
  refine ⟨z,hz,?_⟩
  have hlo := (keyGood (z:=z) (by simp [allKey,hz])).1
  have hhi := of_decide_eq_true (List.all_eq_true.mp pk_bound z hz)
  obtain ⟨d,hd'⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0,mul_zero] at hd';omega)
  have h' := Nat.mul_le_mul_right d hbig
  have hd1 : d ≤ 2115 := by omega
  have hdm : d ∣ masses groupKey := dvd_trans (show d ∣ pk z by rw [hd'];exact dvd_mul_left _ _) (mass_has hz)
  have hdg := Nat.dvd_gcd hdm (Nat.dvd_factorial hd0 hd1)
  rw [small_gcd,Nat.dvd_one] at hdg
  simpa only [hdg,mul_one] using hd'

def goodRow (x : ℕ) : Prop :=
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x

lemma goodCell {j i : ℕ} (hj : j ∈ A) (hi : i < 3) : goodRow (cell j i) :=
  (mem_filter.mp hj).2 _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)

lemma trigger {x : ℕ} (hx : goodRow x) (hn : W weight x ≠ 0) :
    (∃ z ∈ groupKey, pk z ∣ x) ∨ (∃ z ∈ extr, pk z ∣ x ∧ D * pk z < x) := by
  obtain ⟨lo,hi,_,hrough,hsq⟩ := hx
  have hnp : ¬x.Prime := fun h => hn (by simp only [W,ite_eq_left h])
  obtain ⟨hp,hq,hlt,_⟩ := factors lo hi hrough hsq hnp
  have hp0 : 4363 ≤ x.minFac := by
    have hh : 4361 < x.minFac := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 3
      unfold N at hrough
      omega
    by_contra! h
    have hp2 : ¬ Nat.Prime 4362 := Nat.not_prime_of_dvd_of_lt (by decide : 2 ∣ 4362) le_rfl (by decide)
    exact hp2 ((by omega : x.minFac = 4362) ▸ hp)
  have hd := Nat.minFac_dvd x
  have he := Nat.mul_div_cancel' hd
  by_cases h : weight x.minFac = 0
  · by_cases h' : weight (x/x.minFac) = 0
    · have hq' : D < x/x.minFac := by
        by_contra hle
        apply hn
        rw [W,ite_eq_right hnp,ite_eq_right hle,h,h',sub_zero,sub_zero]
      have hdx : D * x.minFac < x := by
        rw [Nat.mul_comm]
        exact (Nat.mul_lt_mul_of_pos_left hq' hp.pos).trans_eq he
      have hmax : x.minFac ≤ 4501 := by
        unfold D at hdx
        unfold N at hi
        omega
      obtain ⟨z,hz,ez⟩ := tinyPresent hp0 hmax hp
      rcases List.mem_append.mp hz with hm|ht
      · exact .inl ⟨z,hm,by rw [ez];exact hd⟩
      · exact .inr ⟨z,ht,by rw [ez]; exact hd, by rw [ez]; exact hdx⟩
    · obtain ⟨z,hz,ez⟩ := mass_refl hq (by omega) h'
      exact .inl ⟨z,hz,by rw [ez]; exact ⟨x.minFac,by rw [mul_comm]; exact he.symm⟩⟩
  · obtain ⟨z,hz,ez⟩ := mass_refl hp hp0 h
    exact .inl ⟨z,hz,by rw [ez]; exact hd⟩

private lemma gcd_empty {x : ℕ} (hx : goodRow x) (he : Nat.gcd x (masses allKey) = 1) :
    W weight x = 0 := by
  by_contra h
  have aux {z : ℕ} (hz : z ∈ allKey) (hd : pk z ∣ x) : False := by
    have hn := Nat.dvd_gcd hd (mass_has hz)
    rw [he,Nat.dvd_one] at hn
    have hh := (keyGood hz).1
    omega
  rcases trigger hx h with ⟨z,hz,hd⟩|⟨z,hz,hd,_⟩
  · exact aux (List.mem_append_left _ hz) hd
  · exact aux (List.mem_append_right _ hz) hd

private lemma dActual {x d : ℕ} (hx : goodRow x)
    (hd : 2 ≤ d) (hdt : d < x) (hdx : d ∣ x) (hds : d ≤ x/d) :
    x.minFac = d := by
  obtain ⟨lo,hi,_,hrough,hsq⟩ := hx
  have hnp := Nat.not_prime_of_dvd_of_lt hdx hd hdt
  obtain ⟨hp,hq,hlt,_⟩ := factors lo hi hrough hsq hnp
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have he' := Nat.mul_div_cancel' hdx
  have h : x.minFac ∣ d*(x/d) := by rw [he']; exact Nat.minFac_dvd x
  rcases hp.dvd_mul.mp h with hdv|ht
  · have ht : x / d ∣ x / x.minFac := by
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [he]
      exact (mul_dvd_mul hdv (dvd_refl (x/d))).trans (dvd_of_eq he')
    have := (hq.eq_one_or_self_of_dvd _ ht).resolve_left (by omega)
    rw [this] at he'
    exact Nat.eq_of_mul_eq_mul_right hq.pos (he.trans he'.symm)
  · have hdv : d ∣ x / x.minFac := by
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [he,Nat.mul_comm]
      exact (mul_dvd_mul (dvd_refl d) ht).trans (dvd_of_eq he')
    have hh := (hq.eq_one_or_self_of_dvd _ hdv).resolve_left (by omega)
    rw [hh] at hds
    rw [hh,Nat.mul_comm] at he'
    have ht' := Nat.eq_of_mul_eq_mul_right hq.pos (he.trans he'.symm)
    omega

lemma dOK_exact {x d : ℕ} (hx : goodRow x) (h : dOK x d = true) :
    W weight x = approxW x d := by
  rw [dOK] at h
  rw [approxW]
  split at h
  next hd => rw [ite_eq_left hd];exact gcd_empty hx (eq_of_beq h)
  next hd =>
    obtain ⟨ha,hb,hc,he⟩ := of_decide_eq_true h
    have hdv := Nat.dvd_of_mod_eq_zero hc
    rw [ite_eq_right hd, W, ite_eq_right (Nat.not_prime_of_dvd_of_lt hdv ha hb)]
    rw [dActual hx ha hb hdv he]

end LC02
