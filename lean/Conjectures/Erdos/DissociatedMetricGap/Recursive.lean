import Mathlib
import Conjectures.Erdos.DissociatedMetricGap.Base
import Conjectures.Erdos.DissociatedMetricGap.Buffer

open Finset
namespace Gap963

variable {I : Type} [Fintype I] {j k P A N : ℕ} {q : ℤ}
  {w : Fin j → ℤ} {L : I → ℕ} {c : I → ℤ}

/-- The leading block reads the count of the tail. Its moduli need
    only one more factor P, no matter how long the remaining code is. -/
theorem Coherent.extend (hI : Fintype.card I = k)
    (hb : Buffer j k N q w) (hn : 0 < N) (ha : 0 < A)
    (hc : Coherent P 1 L c) :
    Coherent N A
      (Sum.elim (fun _ : Fin j => N*A*P) (fun i => N*A*L i))
      (Sum.elim w (fun i => q + (N : ℤ)*A*c i)) := by
  intro f b hf
  let e := fun i : Fin j => f (.inl i)
  let d := fun i : I => f (.inr i)
  let a := fun i : I => b (.inr i)
  let m := ∑ i, d i
  let Z := ∑ i, e i * b (.inl i)
  let V := ∑ i, d i * (c i + (L i : ℤ) * a i)
  have he : ∀ i, |e i| ≤ 1 := fun i => hf _
  have hd : ∀ i, |d i| ≤ 1 := fun i => hf _
  have hm : |m| ≤ (k : ℤ) := by
    refine (abs_sum_le_sum_abs d univ).trans ((sum_le_sum (fun i _ => hd i)).trans ?_)
    simp [hI]
  have h₁ : (∑ i, e i * (w i + ((N*A*P : ℕ):ℤ) * b (.inl i))) =
      (∑ i, e i * w i) + (N : ℤ)*A*(P*Z) := by
    unfold Z
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  have h₂ : (∑ i, d i * (q + (N:ℤ)*A*c i + ((N*A*L i : ℕ):ℤ) * a i)) =
      q*m + (N:ℤ)*A*V := by
    unfold V m
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  dsimp only
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type f]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [h₁,h₂]
  have hr : (∑ i, e i * w i) + (N:ℤ)*A*(P*Z) + (q*m + (N:ℤ)*A*V) =
      (q*m + ∑ i, e i * w i) + (N:ℤ)*A*(P*Z + V) := by ring
  rw [hr]
  intro hv
  have hrest : (N:ℤ) ∣ (N:ℤ)*A*(P*Z+V) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨hzero,hcount,hforce⟩ := hb m e hm he ((dvd_add_left hrest).mp hv)
  rw [hzero,zero_add]
  refine ⟨(add_comm _ _).trans hcount,dvd_mul_right _ _,?_⟩
  intro ht
  have hclos : P*Z + V = 0 := (mul_eq_zero.mp ht).resolve_left (by positivity)
  have hnext : (P:ℤ) ∣ V := ⟨-Z,by rw [mul_neg]; linarith only [hclos]⟩
  obtain ⟨hmzero,_,hkill⟩ := hc d a hd hnext
  have hezero := hforce hmzero
  have hz : Z = 0 := by simp [Z, hezero]
  have hvzero : V = 0 := by simpa only [hz,mul_zero,zero_add] using hclos
  have hdzero := hkill hvzero
  ext i
  cases i with
  | inl i => exact congrFun hezero i
  | inr i => exact congrFun hdzero i

/-- Every length supports an exposed count and independently variable
    congruence precision, at bounded aggregate cost. -/
theorem code_all (h A : ℕ) (ha : 0 < A) : HasCode h A := by
  induction h using Nat.strong_induction_on generalizing A with
  | ind h ih =>
    by_cases small : h < 2^132
    · exact code_small h A ha small
    obtain ⟨j,k,D,hjk,_,hkt,hD,hj,hadd,hsplit⟩ := split_room h (le_of_not_gt small)
    have hh : 0 < h := (Nat.zero_le k).trans_lt hkt
    obtain ⟨N,hN,ht,q,w,hbuf⟩ := buffer_exists (k := k) hD hj
    obtain ⟨hn',hnmul,hnhead⟩ := hsplit N ht
    obtain ⟨P,hp,hroom,I,inst,hI,s,L,c,hs,hL,htail,hcost,hc⟩ :=
      ih k hkt 1 Nat.zero_lt_one
    refine ⟨N,hN,hn',Fin j ⊕ I,inferInstance,by simp [hI,hjk],
      Sum.elim (fun _ => h^2) s,_,_,?_,?_,?_,?_,hc.extend hI hbuf hN ha⟩
    · intro i
      cases i with
      | inl i => exact pow_pos hh _
      | inr i => exact hs i
    · intro i
      cases i with
      | inl i => exact Nat.mul_pos (Nat.mul_pos hN ha) hp
      | inr i => exact Nat.mul_pos (Nat.mul_pos hN ha) (hL i)
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow, ← mul_div_assoc,mul_one]
      linarith only [hadd, htail]
    · intro i
      cases i with
      | inl i =>
        simp only [Sum.elim_inl]
        rw [show N*A*P*(h^2)^9 = A*(N*P*(h^2)^9) by ac_rfl, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (hnhead P hroom) (by positivity)
      | inr i =>
        simp only [Sum.elim_inr]
        have hle : ((L i * (s i)^9 : ℕ) : ℝ) ≤ Budget k * 2^k := by
          simpa using hcost i
        rw [show N*A*L i*(s i)^9 = A*(N*(L i*(s i)^9)) by ac_rfl, Nat.cast_mul,
          Nat.cast_mul N]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hle
          (show 0 ≤ (N:ℝ) by positivity)).trans hnmul) (by positivity)

end Gap963
