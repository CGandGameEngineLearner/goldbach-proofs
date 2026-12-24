import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.DyadicClear

namespace X13

open Polynomial

namespace Dyadic

/- If the old index were at most the new one, the cross-multiplied
   representatives would force a common linear factor of q and W.
   The bounds on the two cofactors are essential when that factor
   is supported at infinity. -/
lemma strict {H A B q u L D W Y P : ℤ[X]} {j : ℕ} {b x : ℤ}
    (hb : red2 (C b) = 1) (hx : Odd x)
    (hq : red2 q ≠ 0) (dq : q.natDegree ≤ 2)
    (dA : A.natDegree ≤ 1) (dD : D.natDegree ≤ 2)
    (dW : W.natDegree ≤ 4) (dL : L.natDegree ≤ 1) (dP : P.natDegree ≤ 3)
    (hn : red2 H ≠ 0)
    (hnB : ¬ ∃ l : (ZMod 2)[X], l.natDegree ≤ 1 ∧ red2 B = red2 q*l)
    (hB : red2 B^2 = red2 q*red2 W)
    (eH : H = q*A+2^(j+1)*B)
    (eT : u*C b-A^2 = 2^(j+2)*D) (eW : q*D-A*P = 2^j*W)
    (eL : C x*H = u*L+2^(j+1)*Y) : False := by
  have hA := leadingN hn eH
  have eq : A*((C b*C x)*q-A*L) = 2^(j+1)*(C b*Y + 2*D*L - C b*C x*B) := by
    rw [eH] at eL
    rw [pow_succ (2:ℤ[X]) (j+1)] at eT
    linear_combination C b*eL + L*eT
  obtain ⟨Z,eZ⟩ := twoCancel hA (n:=j+1) (q:=(C b*C x)*q-A*L) ⟨_,eq⟩
  have rq : red2 q = red2 A*red2 L := by
    have re := congrArg red2 eZ
    rw [ds,dm,dm,dm,dm,hb,do' hx,one_mul,one_mul,dpp (Nat.succ_pos j),zero_mul,
      sub_eq_zero] at re
    exact re
  have ew : A*(L*D-(C b*C x)*P) = 2^j*((C b*C x)*W-2*Z*D) := by
    rw [pow_succ] at eZ
    linear_combination (C b*C x)*eW - D*eZ
  have dLP : (L*D-(C b*C x)*P).natDegree ≤ 3 := by
    rw [mul_assoc (C b)]
    exact degSub (degProd dL dD) (degConst _ (degConst _ dP))
  obtain ⟨T,dT,_,eT'⟩ := prodExtract hA dLP ew
  have rw' : red2 W = red2 A * red2 T := by
    have re := congrArg red2 eT'
    rw [dm,ds,dm,dm,dm,dm,hb,do' hx,one_mul,one_mul,dt,zero_mul,zero_mul,sub_zero] at re
    exact re.symm
  exact noCommon hq ((degRed _).trans dq) hnB hB ((degRed _).trans dW)
    ((degRed _).trans dA) ((degRed _).trans dL) ((degRed _).trans dT) rq rw'

lemma noEnd {q A B : ℤ[X]} {n : ℕ} {d : ℤ} {T : ℤ[X]}
    (hq : red2 q ≠ 0) (dq : q.natDegree ≤ 2) (hd : Odd d)
    (hA : red2 A ≠ 0) (dA : A.natDegree ≤ 1) (dT : T.natDegree ≤ 2)
    (e : delta (q*A+2^(n+1)*B) (2^n*C d) = q^2*T) : False := by
  obtain ⟨D,dD,eD⟩ := stripEnd hq (do' hd) dA dT e
  apply noDivF hq ((degRed _).trans dq) hA (degProd dD ((degRed _).trans degG))
  rw [← mul_assoc,eD,df]
  ring

end Dyadic

open X13.Dyadic

theorem disk_descent {u q : ℤ[X]} {v h l : ℚ[X]} {a : ℚ} {s : ℕ}
    (hp : Pair u v) (hd : Disk u v s) (hq : Form q)
    (hh : h.natDegree ≤ 3) (hl : l.natDegree ≤ 1) (he : h - v = rat u * l)
    (_ha : a ≠ 0) (hrel : F - h^2 = C a * rat u * (rat q)^2) :
    ∃ t : ℕ, t < s ∧ Disk q h t := by
  have hd' := shiftDisk hd hl he
  obtain ⟨n,d,H,ho,e,hH,dH⟩ := chooseScale hp.1 hd' hh
  obtain ⟨b,hb,eq⟩ := quadEquation hp.1 hq e hH hrel
  have dq := hq.2
  have qn := primitiveN hq.1
  have dT : (u*C b).natDegree ≤ 2 := by
    rw [mul_comm]
    exact degConst _ hp.1.2
  have h0 := quadraticFactor qn ((degRed _).trans dq) ((degRed _).trans dT) (redDatum eq)
  obtain ⟨j,A,B,hj,dA,dB,eH,hs⟩ := stripPositive (b:=1) rfl dq dH n h0
  rw [eH] at eq
  have jne : j ≠ n := by
    intro h
    subst j
    exact noEnd qn dq ho (leadingN hH eH) dA dT eq
  have hnB := hs.resolve_left jne
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n by omega)
  rw [ht] at e
  refine ⟨t,?_,newDisk ho e dA dB eH hnB⟩
  by_contra hbad
  rw [ht,pow_add _ (j+1) t,mul_assoc ((2:ℤ[X])^(j+1))] at eq
  have dP : (B+(2^t*C d)*G).natDegree ≤ 3 := by
    rw [mul_assoc]
    exact degSum dB (degTwo _ (degConst _ degG))
  obtain ⟨D,W,dD,dW,eT,ew,eW⟩ := stripMid (by decide) dq qn dA dT dP eq
  have hB : red2 B^2 = red2 q*red2 W := by
    rw [← redDelta B (2^t*C d),ew,dm]
  obtain ⟨x,L,Y,hx,dL,eL⟩ := align hp.1 hd' e (show j+1+s ≤ j+1+t by omega)
  exact strict hb hx qn dq dA dD dW dL dP hH hnB hB eH eT eW eL

end X13
