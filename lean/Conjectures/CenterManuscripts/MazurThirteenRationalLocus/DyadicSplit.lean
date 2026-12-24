import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.DyadicResidue

namespace X13.Dyadic

open Polynomial

/- The translated equation reduces to a square in characteristic two. -/
noncomputable def delta (H z : ℤ[X]) : ℤ[X] := (H+z*G)^2 - z^2*f

lemma expandDelta (H z : ℤ[X]) :
    delta H z = H^2 + 2 * (z*G*H) - 2 * (2*z^2*(X^2+X)) := by
  unfold delta f
  ring

lemma redDelta (H z : ℤ[X]) : red2 (delta H z) = red2 H ^ 2 := by
  rw [expandDelta,ds,da,dm 2,dm 2,dt,zero_mul,zero_mul,add_zero,sub_zero,dp]

lemma redDatum {H z q T : ℤ[X]} (e : delta H z = q^2*T) :
    red2 H ^ 2 = red2 q ^ 2 * red2 T := by rw [← redDelta H z,e,dm,dp]

lemma prodExtract {p q r : ℤ[X]} {n t : ℕ} (hp : red2 p ≠ 0)
    (hq : q.natDegree ≤ t) (he : p*q = 2^n*r) :
    ∃ z : ℤ[X], z.natDegree ≤ t ∧ q = 2^n*z ∧ p*z = r := by
  obtain ⟨z,hz⟩ := twoCancel (q:=q) (n:=n) hp ⟨r,he⟩
  refine ⟨z,degFactor (twoPowN n) (hz ▸ hq),hz,?_⟩
  apply mul_left_cancel₀ (twoPowN n)
  rw [hz] at he
  linear_combination he

lemma stripMod {H q : ℤ[X]} {a b : ℕ} (d : a+b=3)
    (dq : q.natDegree ≤ a) (dH : H.natDegree ≤ 3) (N : ℕ) :
    ∃ (m : ℕ) (A B : ℤ[X]), m ≤ N ∧ A.natDegree ≤ b ∧ B.natDegree ≤ 3 ∧
      H = q*A+2^m*B ∧
      (m=N ∨ ¬ ∃ r : (ZMod 2)[X], r.natDegree ≤ b ∧ red2 B = red2 q*r) := by
  induction N with
  | zero => exact ⟨0,0,H,le_rfl,by simp,dH,by simp,Or.inl rfl⟩
  | succ N ih =>
    obtain ⟨m,A,B,hm,dA,dB,he,hs⟩ := ih
    by_cases hx : ∃ r : (ZMod 2)[X], r.natDegree ≤ b ∧ red2 B = red2 q*r
    · obtain ⟨r,dr,er⟩ := hx
      have em : m = N := hs.resolve_right (not_not.mpr ⟨r,dr,er⟩)
      subst m
      obtain ⟨R,dR,hR⟩ := liftRed dr
      obtain ⟨S,hS⟩ := evenRed (p:=B-q*R) (by rw [ds,dm,hR,er,sub_self])
      refine ⟨N+1,A+2^N*R,S,le_rfl,degSum dA (degTwo N dR),?_,?_,Or.inl rfl⟩
      · apply degFactor (show (2:ℤ[X]) ≠ 0 by norm_num)
        rw [← hS]
        exact degSub dB (d ▸ degProd dq dR)
      · rw [pow_succ]
        linear_combination he + 2^N*hS
    · exact ⟨m,A,B,hm.trans (Nat.le_succ _),dA,dB,he,Or.inr hx⟩

lemma stripPositive {H q : ℤ[X]} {a b : ℕ} (d : a+b=3)
    (dq : q.natDegree ≤ a) (dH : H.natDegree ≤ 3) (n : ℕ)
    (h0 : ∃ r : (ZMod 2)[X], r.natDegree ≤ b ∧ red2 H = red2 q*r) :
    ∃ (j : ℕ) (A B : ℤ[X]), j ≤ n ∧ A.natDegree ≤ b ∧ B.natDegree ≤ 3 ∧
      H = q*A+2^(j+1)*B ∧
      (j=n ∨ ¬ ∃ r : (ZMod 2)[X], r.natDegree ≤ b ∧ red2 B = red2 q*r) := by
  obtain ⟨m,A,B,hm,dA,dB,e,h⟩ := stripMod d dq dH (n+1)
  cases m with
  | zero =>
    obtain ⟨r,dr,hr⟩ := h0
    apply False.elim
    apply (h.resolve_left (by omega))
    refine ⟨r-red2 A,degSub dr ((degRed A).trans dA),?_⟩
    rw [pow_zero,one_mul] at e
    rw [e,da,dm] at hr
    linear_combination hr
  | succ j =>
    exact ⟨j,A,B,Nat.le_of_succ_le_succ hm,dA,dB,e,h.imp_left Nat.succ.inj⟩

lemma leadingN {H q A B : ℤ[X]} {j : ℕ} (h : red2 H ≠ 0)
    (e : H = q*A + 2^(j+1)*B) : red2 A ≠ 0 := by
  intro eA
  apply h
  rw [e,da,dm,dm,dpp (Nat.succ_pos j),eA,mul_zero,zero_mul,zero_add]

/- If the remainder is divisible by one more power of two than the
   original scaling, reduction after division gives q*D = A*g. -/
lemma stripEnd {q A B T z : ℤ[X]} {n b : ℕ} (hq : red2 q ≠ 0) (hz : red2 z = 1)
    (dA : A.natDegree ≤ b) (dT : T.natDegree ≤ b+b)
    (e : delta (q*A + 2^(n+1)*B) (2^n*z) = q^2*T) :
    ∃ D : (ZMod 2)[X], D.natDegree ≤ b+b ∧ red2 q * D = red2 A * red2 G := by
  let w := B^2 + z*G*B - z^2*(X^2+X)
  have ex : q^2 * (T-A^2) =
      2^(n+1) * (q * (A*(2*B+z*G)) + 2^(n+1)*w) := by
    unfold w
    rw [pow_succ] at e ⊢
    unfold delta f at e
    linear_combination -e
  obtain ⟨D,dD,_,hD⟩ := prodExtract (by rw [dp]; exact pow_ne_zero 2 hq)
    (degSub dT (degSquare dA)) ex
  refine ⟨red2 D,(degRed _).trans dD,?_⟩
  apply mul_left_cancel₀ hq
  have h' := congrArg red2 hD
  rw [dm,dp,da,dm,dm,dm,da,dm,dm,dpp (Nat.succ_pos n),dt,hz,zero_mul,one_mul,
    zero_add,zero_mul,add_zero,sq,mul_assoc] at h'
  exact h'

/- Otherwise one can extract two integral quotients with prescribed
   bounds on their degrees. -/
lemma stripMid {q A B T z : ℤ[X]} {j a b : ℕ}
    (d : a+b=3) (dq : q.natDegree ≤ a) (hq : red2 q ≠ 0)
    (dA : A.natDegree ≤ b) (dT : T.natDegree ≤ b+b) (dBG : (B+z*G).natDegree ≤ 3)
    (e : delta (q*A + 2^(j+1)*B) (2^(j+1)*z) = q^2*T) :
    ∃ D W : ℤ[X], D.natDegree ≤ b+b ∧ W.natDegree ≤ b+3 ∧
      T-A^2 = 2^(j+2)*D ∧ delta B z = q*W ∧
      q*D - A*(B+z*G) = 2^j*W := by
  have ex : q^2 * (T-A^2) =
      2^(j+2) * (q * (A*(B+z*G)) + 2^j * delta B z) := by
    unfold delta at e ⊢
    rw [pow_succ] at e
    rw [pow_add]
    linear_combination -e
  obtain ⟨D,dD,td,hD⟩ := prodExtract (by rw [dp]; exact pow_ne_zero 2 hq)
    (degSub dT (degSquare dA)) ex
  have dQD : (q*D).natDegree ≤ b+3 := by
    have := degProd dq dD
    omega
  have ed : q * (q*D - A*(B+z*G)) = 2^j * delta B z := by
    linear_combination hD
  obtain ⟨W,dW,ew,he⟩ := prodExtract hq (degSub dQD (degProd dA dBG)) ed
  exact ⟨D,W,dD,dW,td,he.symm,ew⟩

end X13.Dyadic
