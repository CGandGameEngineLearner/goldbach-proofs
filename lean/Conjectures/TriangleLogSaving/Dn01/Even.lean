import Conjectures.TriangleLogSaving.Dn01.Small

def evCorr161 (m : ℕ) (u : ℕ → ℕ) (h : ℕ) :=
  ∑ x ∈ Finset.range m, u x * u ((x+h) % m)

def evFold161 (m : ℕ) (u : ℕ → ℕ) (x : ℕ) := u x + u (m+x)

lemma evFoldS161 (m : ℕ) (u : ℕ → ℕ) :
    ∑ x ∈ Finset.range m, evFold161 m u x = ∑ x ∈ Finset.range (2*m), u x := by
  rw [two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
  rfl

lemma evFoldC161 (m : ℕ) (u : ℕ → ℕ) (h : ℕ) (hh : h < m) :
    evCorr161 m (evFold161 m u) h =
      evCorr161 (2*m) u h + evCorr161 (2*m) u (m+h) := by
  have aux (x : ℕ) (hx : x < m) :
      u ((x+h) % (2*m)) + u ((m+x+h) % (2*m)) = evFold161 m u ((x+h) % m) := by
    unfold evFold161
    rw [Nat.mod_eq_of_lt (by omega : x+h < 2*m)]
    by_cases hxh : x+h < m
    · rw [Nat.mod_eq_of_lt hxh, Nat.mod_eq_of_lt (by omega : m+x+h < 2*m), Nat.add_assoc]
    · rw [Nat.mod_eq_sub_mod (by omega : m ≤ x+h),
        Nat.mod_eq_of_lt (by omega : x+h-m < m),
        Nat.mod_eq_sub_mod (by omega : 2*m ≤ m+x+h),
        Nat.mod_eq_of_lt (by omega : m+x+h-2*m < 2*m),
        show m+x+h-2*m = x+h-m by omega,
        show m+(x+h-m) = x+h by omega, add_comm]
  unfold evCorr161
  rw [two_mul,Finset.sum_range_add, Finset.sum_range_add _ m m, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← two_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hr : (m+x+(m+h)) % (2*m) = (x+h) % (2*m) := by
    rw [show m+x+(m+h)=x+h+2*m by omega, Nat.add_mod_right]
  rw [hr, show x+(m+h)=m+x+h by omega, ← aux x (Finset.mem_range.mp hx)]
  unfold evFold161
  ring

lemma evFoldEq161 (m : ℕ) (v w : ℕ → ℕ)
    (H : ∀ h ∈ Finset.range (2*m), evCorr161 (2*m) v h = evCorr161 (2*m) w h) :
    ∀ h ∈ Finset.range m,
      evCorr161 m (evFold161 m v) h = evCorr161 m (evFold161 m w) h := by
  intro h hh
  replace hh := Finset.mem_range.mp hh
  rw [evFoldC161 m v h hh, evFoldC161 m w h hh,H h (Finset.mem_range.mpr (by omega)),
     H (m+h) (Finset.mem_range.mpr (by omega))]
open AddMonoidAlgebra in
private noncomputable def evPoly161 (u : ℕ → ℕ) : AddMonoidAlgebra (ZMod 7) (ZMod 44) :=
  ∑ i ∈ Finset.range 44, single (i : ZMod 44) (u i : ZMod 7)

open AddMonoidAlgebra in
private lemma evCoeff161 (u : ℕ → ℕ) (x : ZMod 44) :
    (evPoly161 u).coeff x = ↑(u x.val) := by
  rw [evPoly161,coeff_sum,Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem x.val (Finset.mem_range.mpr x.val_lt)]
  · simp
  · intro i hi h
    have he : (↑i : ZMod 44) ≠ x := fun e =>
      h ((ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)).symm.trans (congrArg ZMod.val e))
    simp [he]

open AddMonoidAlgebra in
private lemma evStar161 (k : ℕ) (hk : (↑(7^k : ℕ) : ZMod 44) = -1) (u : ℕ → ℕ) (h : ZMod 44) :
    ((evPoly161 u)^(7^k : ℕ) * evPoly161 u).coeff h = (evCorr161 44 u h.val : ZMod 7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : CharP (AddMonoidAlgebra (ZMod 7) (ZMod 44)) 7 :=
    CharP.of_ringHom_of_ne_zero singleZeroRingHom 7 (by decide)
  nth_rw 1 [evPoly161]
  rw [sum_pow_char_pow,Finset.sum_mul,coeff_sum,Finsupp.finsetSum_apply,
    evCorr161,Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hneg : (7^k : ℕ) • (↑i : ZMod 44) = -(i : ZMod 44) := by
    rw [nsmul_eq_mul,hk,neg_one_mul]
  rw [single_pow,hneg,ZMod.pow_card_pow,coeff_single_mul_apply,neg_neg,evCoeff161,
    ZMod.val_add,ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),Nat.cast_mul]

open AddMonoidAlgebra in
private lemma evReduce161 (f : AddMonoidAlgebra (ZMod 7) (ZMod 44)) :
    f^(7^10 : ℕ) = f := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : CharP (AddMonoidAlgebra (ZMod 7) (ZMod 44)) 7 :=
    CharP.of_ringHom_of_ne_zero singleZeroRingHom 7 (by decide)
  rw [← sum_coeff_single f]
  unfold Finsupp.sum
  rw [sum_pow_char_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [single_pow, ZMod.pow_card_pow, nsmul_eq_mul,
    show (↑(7^10 : ℕ) : ZMod 44) = 1 by decide, one_mul]

open AddMonoidAlgebra in
private lemma evAnnih161 (v w : ℕ → ℕ)
    (hc : ∀ h ∈ Finset.range 44, evCorr161 44 v h = evCorr161 44 w h)
    (m : AddMonoidAlgebra (ZMod 7) (ZMod 44)) (hm : evPoly161 v * m = 0) :
    evPoly161 w * m = 0 := by
  have eq : (evPoly161 w)^(7^5 : ℕ) * evPoly161 w = (evPoly161 v)^(7^5 : ℕ) * evPoly161 v := by
    ext h
    rw [evStar161 5 (by decide),evStar161 5 (by decide),hc _ (Finset.mem_range.mpr h.val_lt)]
  rw [← evReduce161 (evPoly161 w * m)]
  apply pow_eq_zero_of_le (by decide : (7^5 + 1 : ℕ) ≤ 7^10)
  rw [mul_pow,pow_succ,eq,pow_succ' m,mul_assoc,← mul_assoc (evPoly161 v),hm,zero_mul,mul_zero]

open AddMonoidAlgebra in
private noncomputable def evMask161 (z : ℕ) : AddMonoidAlgebra (ZMod 7) (ZMod 44) :=
  if z = 22 then single 0 1 - single (-22) 1 else
    single 0 1 + single (-22) 1 - (single (-11) 1 + single (-33) 1)

private lemma evMaskEq161 (u : ℕ → ℕ) (z : ℕ) :
    evPoly161 u * evMask161 z = 0 ↔
      ∀ x : ZMod 44, if z = 22 then
        (u x.val : ZMod 7) = (u (x+22).val : ZMod 7) else
        (u x.val : ZMod 7) + (u (x+22).val : ZMod 7) =
          (u (x+11).val : ZMod 7) + (u (x+33).val : ZMod 7) := by
  have e (f : AddMonoidAlgebra (ZMod 7) (ZMod 44)) : f = 0 ↔ ∀ x, f.coeff x = 0 :=
    ⟨fun h x => by rw [h];rfl,fun h => AddMonoidAlgebra.ext (Finsupp.ext h)⟩
  rw [e]
  by_cases hz : z = 22 <;>
    simp only [evMask161,hz, ↓reduceIte,mul_sub,mul_add,
      AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_add,
      Finsupp.sub_apply,Finsupp.add_apply,AddMonoidAlgebra.coeff_mul_single_apply,
      mul_one,neg_neg,neg_zero,add_zero,evCoeff161,sub_eq_zero]

private lemma evKill161 (v : ℕ → ℕ) (z : ℕ) (hz : z ∈ Finset.range 44)
    (hz' : 11 ∣ z) (hne : z ≠ 0)
    (hval : ∀ i ∈ Finset.range 44,
      v i = 1 + (if i=0 then 6 else 0) - (if i=z then 1 else 0)) :
    evPoly161 v * evMask161 z = 0 := by
  rw [evMaskEq161]
  have h (i : ZMod 44) := hval i.val (Finset.mem_range.mpr i.val_lt)
  simp only [h]
  replace hz := Finset.mem_range.mp hz
  rcases (show z = 11 ∨ z = 22 ∨ z = 33 by omega) with rfl|rfl|rfl <;> decide +kernel

private lemma evSmallEq161 (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4)
    (e : (a : ZMod 7) = (b : ZMod 7)) : a = b :=
  ((ZMod.natCast_eq_natCast_iff a b 7).mp e).eq_of_lt_of_lt (by omega) (by omega)

private lemma evDiv161 (v w : ℕ → ℕ)
    (_hv : ∑ i ∈ Finset.range 44, v i = 49) (hw : ∑ i ∈ Finset.range 44, w i = 49)
    (h2 : ∀ i ∈ Finset.range 44, w i ≤ 2)
    (hc : ∀ h ∈ Finset.range 44, evCorr161 44 v h = evCorr161 44 w h)
    (z : ℕ) (hz : z ∈ Finset.range 44) (hz' : 11 ∣ z) (hne : z ≠ 0)
    (hval : ∀ i ∈ Finset.range 44,
      v i = 1 + (if i=0 then 6 else 0) - (if i=z then 1 else 0)) : False := by
  have e := (evMaskEq161 w z).mp (evAnnih161 v w hc _ (evKill161 v z hz hz' hne hval))
  have h (i : ℕ) (hi : i < 11) :
      ∃ t, w i + w (11+i) + (w (22+i) + w (33+i)) = t + t := by
    have hj (j : ℕ) (hj : j < 44) := h2 j (Finset.mem_range.mpr hj)
    have h0 := hj i (by omega)
    have h1 := hj (11+i) (by omega)
    have h2' := hj (22+i) (by omega)
    have h3 := hj (33+i) (by omega)
    have cast (j : ℕ) (hj : j < 44) : (j : ZMod 44).val = j := ZMod.val_natCast_of_lt hj
    have h22 (k : ℕ) (hk : k < 22) : ((k : ZMod 44)+22).val = 22+k := by
      rw [ZMod.val_add,cast k (by omega),show (22 : ZMod 44).val = 22 by decide,
        Nat.mod_eq_of_lt (by omega),add_comm]
    by_cases hzz : z = 22
    · have p := e ↑i
      have q := e ↑(11+i)
      rw [ite_eq_left hzz, cast i (by omega), h22 i (by omega)] at p
      rw [ite_eq_left hzz, cast (11+i) (by omega), h22 (11+i) (by omega),
        show 22+(11+i) = 33+i by omega] at q
      have hp := evSmallEq161 _ _ (by omega : w i ≤ 4) (by omega : w (22+i) ≤ 4) p
      have hq := evSmallEq161 _ _ (by omega : w (11+i) ≤ 4) (by omega : w (33+i) ≤ 4) q
      exact ⟨w i + w (11+i),by omega⟩
    · have p := e ↑i
      rw [ite_eq_right hzz,cast i (by omega), h22 i (by omega),
        ZMod.val_add, ZMod.val_add,cast i (by omega),
        show (11 : ZMod 44).val = 11 by decide,show (33 : ZMod 44).val = 33 by decide,
        show (i+11) % 44=11+i by omega,show (i+33) % 44=33+i by omega,
        ← Nat.cast_add, ← Nat.cast_add] at p
      have hp := evSmallEq161 _ _ (by omega : w i + w (22+i) ≤ 4)
        (by omega : w (11+i) + w (33+i) ≤ 4) p
      exact ⟨w i + w (22+i),by omega⟩
  have hs : ∑ i ∈ Finset.range 44, w i =
      ∑ i ∈ Finset.range 11, (w i + w (11+i) + (w (22+i)+w (33+i))) := by
    rw [show 44 = 22+22 by decide,Finset.sum_range_add,show 22 = 11+11 by decide,
      Finset.sum_range_add,Finset.sum_range_add (fun i => w (11+11+i)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [← Nat.add_assoc]
  have he : Even (∑ i ∈ Finset.range 44, w i) := by
    rw [hs]
    apply Finset.even_sum
    exact fun i hi => h i (Finset.mem_range.mp hi)
  rw [hw] at he
  exact (by decide : ¬ Even 49) he
private def eY (u : ℕ → ℕ) (i : ℕ) := (u i : ℤ) - 1

private lemma eperm {R : Type} [CommRing R] (f : ℕ → R) (x : ℕ) (hx : x ∈ Finset.range 44) :
    ∑ y ∈ Finset.range 44, f ((x+y) % 44) = ∑ y ∈ Finset.range 44, f y := by
  rw [Finset.mem_range] at hx
  refine Finset.sum_bij (fun y _ => (x+y) % 44) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    rw [Finset.mem_range];omega
  · intro i hi j hj h
    rw [Finset.mem_range] at hi hj
    omega
  · intro y hy
    rw [Finset.mem_range] at hy
    exact ⟨(y+44-x) % 44,Finset.mem_range.mpr (by omega),by omega⟩

private lemma emoment (u : ℕ → ℕ) (hu : ∑ i ∈ Finset.range 44, u i = 49)
    (h : ℕ) (hh : h ∈ Finset.range 44) :
    ∑ x ∈ Finset.range 44, eY u x*eY u ((x+h) % 44) = (evCorr161 44 u h : ℤ)-54 := by
  have hsum : ∑ x ∈ Finset.range 44, (u x:ℤ) = 49 := by exact_mod_cast hu
  have hsum' : ∑ x ∈ Finset.range 44, (u ((x+h) % 44):ℤ) = 49 := by
    simpa only [add_comm h,hsum] using eperm (fun i => (u i : ℤ)) h hh
  have aux (a b : ℤ) : (a-1)*(b-1) = a*b-a-b+1 := by ring
  simp only [eY,aux,Finset.sum_add_distrib,Finset.sum_sub_distrib,hsum,hsum',evCorr161,
    Nat.cast_sum,Nat.cast_mul,Finset.sum_const, Finset.card_range,nsmul_eq_mul]
  ring

set_option maxHeartbeats 1200000 in
private lemma eTransfer {R : Type} [CommRing R] (v w : ℕ → ℕ) (hv : ∑ i ∈ Finset.range 44, v i = 49)
    (hw : ∑ i ∈ Finset.range 44, w i = 49)
    (hc : ∀ h ∈ Finset.range 44, evCorr161 44 v h = evCorr161 44 w h)
    (T : ℕ → R) (F : ℕ → ℕ → R)
    (hf : ∀ x ∈ Finset.range 44, ∀ h ∈ Finset.range 44, F x ((x+h) % 44) = T h) :
    (∑ x ∈ Finset.range 44, ∑ y ∈ Finset.range 44, ((eY w x*eY w y : ℤ):R)*F x y) =
     ∑ x ∈ Finset.range 44, ∑ y ∈ Finset.range 44, ((eY v x*eY v y : ℤ):R)*F x y := by
  have H (u : ℕ → ℕ) (hu : ∑ i ∈ Finset.range 44, u i = 49) :
      (∑ x ∈ Finset.range 44, ∑ y ∈ Finset.range 44, ((eY u x*eY u y : ℤ):R)*F x y) =
      ∑ h ∈ Finset.range 44, (((evCorr161 44 u h : ℤ)-54 : ℤ):R)*T h := by
    calc
      _ = ∑ x ∈ Finset.range 44, ∑ h ∈ Finset.range 44, ((eY u x*eY u ((x+h) % 44):ℤ):R)*T h := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← eperm (fun y => ((eY u x*eY u y : ℤ):R)*F x y) x hx]
        exact Finset.sum_congr rfl fun h hh => by rw [hf x hx h hh]
      _ = ∑ h ∈ Finset.range 44, (((evCorr161 44 u h : ℤ)-54 : ℤ):R)*T h := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro h hh
        rw [← Finset.sum_mul]
        rw [← Int.cast_sum,emoment u hu h hh]
  rw [H v hv,H w hw]
  exact Finset.sum_congr rfl fun h hh => by rw [hc h hh]

private def eA (s : ℤ) (k : ℕ) (u : ℕ → ℕ) (j : ℕ) :=
  ∑ x ∈ Finset.range 44, if k*x % 11=j then s^x * eY u x else 0

private lemma ePow (s : ℤ) (hs : s = 1 ∨ s = -1) (x h : ℕ) :
    s^x * s^((x+h) % 44) = s^h := by
  have hs2 : s^2=1 := by rcases hs with rfl|rfl <;> norm_num
  have hs44 : s^44=1 := by rw [show 44=2*22 by rfl,pow_mul,hs2,one_pow]
  have hc : s^(x+h)=s^((x+h) % 44) := by
    calc
      _ = s^((x+h) % 44+44*((x+h)/44)) := congrArg (s ^ ·) (Nat.mod_add_div (x+h) 44).symm
      _ = _ := by rw [pow_add,pow_mul,hs44,one_pow,mul_one]
  rw [← hc,← pow_add,show x+(x+h)=2*x+h by omega,pow_add,pow_mul,hs2,one_pow,one_mul]

private lemma eSqAux (s : ℤ) (k : ℕ) (u : ℕ → ℕ) :
    ∑ j ∈ Finset.range 11, (eA s k u j)^2 =
      ∑ x ∈ Finset.range 44, ∑ y ∈ Finset.range 44, eY u x*eY u y*
        (if k*x % 11=k*y % 11 then s^x*s^y else 0) := by
  let B (j x : ℕ) := if k*x % 11=j then s^x * eY u x else 0
  have aux (j : ℕ) : (eA s k u j)^2 =
      ∑ x ∈ Finset.range 44, ∑ y ∈ Finset.range 44, B j x*B j y := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul,pow_two,eA,B]
  simp only [aux]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single_of_mem (k*x % 11) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))]
  · by_cases h : k*x % 11=k*y % 11
    · simp [B,h];ring
    · simp [B,h,Ne.symm h]
  · intro j _ hj
    simp [B,Ne.symm hj]
private lemma eCoef (v : ℕ → ℕ) (z : ℕ) (hz : z ∈ Finset.range 44)
    (hval : ∀ i ∈ Finset.range 44, v i = 1 + (if i=0 then 6 else 0) - (if i=z then 1 else 0))
    (s : ℤ) (k : ℕ) (hk : k*z % 11=1) (j : ℕ) :
    eA s k v j = (if 0=j then 6 else 0) - (if 1=j then s^z else 0) := by
  have H (x : ℕ) (hx : x ∈ Finset.range 44) : eY v x =
      (if x=0 then 6 else 0) - (if x=z then 1 else 0) := by
    unfold eY
    rw [hval x hx]
    split_ifs <;> norm_num
  unfold eA
  have h0 : 0 ∈ Finset.range 44 := by decide
  calc
    _ = ∑ x ∈ Finset.range 44, ((if x=0 then (if k*x % 11=j then s^x*6 else 0) else 0) -
          (if x=z then (if k*x % 11=j then s^x else 0) else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [H x hx]
      split_ifs <;> ring
    _ = _ := by simp [Finset.sum_sub_distrib,h0,hz,hk]

private lemma eEnergy (v w : ℕ → ℕ) (hv : ∑ i ∈ Finset.range 44, v i = 49)
    (hw : ∑ i ∈ Finset.range 44, w i = 49)
    (hc : ∀ h ∈ Finset.range 44, evCorr161 44 v h = evCorr161 44 w h)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ) :
    ∑ j ∈ Finset.range 11, (eA s k w j)^2 =
    ∑ j ∈ Finset.range 11, (eA s k v j)^2 := by
  rw [eSqAux,eSqAux]
  refine eTransfer v w hv hw hc (fun h => if k*h % 11=0 then s^h else 0)
    (fun x y => if k*x % 11=k*y % 11 then s^x*s^y else 0) ?_
  intro x _ h _
  have hmod : k*((x+h) % 44) % 11 = (k*x+k*h) % 11 := by
    have a : ((x+h) % 44) % 11 = (x+h) % 11 := Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 44)
    rw [← mul_add, Nat.mul_mod, a, ← Nat.mul_mod]
  rw [ePow s hs x h,hmod]
  split_ifs <;> first | rfl | omega

private lemma eEval (u : ℕ → ℕ) (s : ℤ) (k : ℕ) (g : ℕ → ℤ) :
    ∑ j ∈ Finset.range 11, eA s k u j * g j =
      ∑ x ∈ Finset.range 44, s^x * eY u x * g (k*x % 11) := by
  simp only [eA, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul,Nat.mod_lt _ (by decide : 0<11)]

private lemma eEvalProd {R : Type} [CommRing R] (u : ℕ → ℕ) (s : ℤ) (k : ℕ) (f g : ℕ → ℤ) :
    (((∑ j ∈ Finset.range 11, eA s k u j * f j) * (∑ j ∈ Finset.range 11, eA s k u j * g j):ℤ):R) =
      ∑ x ∈ Finset.range 44, ∑ y ∈ Finset.range 44,
        ((eY u x*eY u y:ℤ):R) * (((s^x * s^y : ℤ):R) * (f (k*x % 11):R) * (g (k*y % 11):R)) := by
  rw [eEval,eEval,Finset.sum_mul]
  simp only [Int.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  push_cast
  ring

private lemma eSumSq (v w : ℕ → ℕ) (hv : ∑ i ∈ Finset.range 44, v i = 49)
    (hw : ∑ i ∈ Finset.range 44, w i = 49)
    (hc : ∀ h ∈ Finset.range 44, evCorr161 44 v h = evCorr161 44 w h)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ) :
    (∑ j ∈ Finset.range 11, eA s k w j)^2 = (∑ j ∈ Finset.range 11, eA s k v j)^2 := by
  have h := eTransfer v w hv hw hc (fun i => s^i) (fun x y =>
      (((s^x * s^y : ℤ):ℤ) * ((1:ℤ):ℤ) * ((1:ℤ):ℤ)))
    (fun x _ h _ => by simp [ePow s hs x h])
  have hw' := eEvalProd (R := ℤ) w s k (fun _ => 1) (fun _ => 1)
  have hv' := eEvalProd (R := ℤ) v s k (fun _ => 1) (fun _ => 1)
  simp only [Int.cast_id,mul_one] at h hw' hv'
  rw [pow_two,pow_two,hw',hv']
  exact h
private lemma eFourier (v w : ℕ → ℕ) (hv : ∑ i ∈ Finset.range 44, v i = 49)
    (hw : ∑ i ∈ Finset.range 44, w i = 49)
    (hc : ∀ h ∈ Finset.range 44, evCorr161 44 v h = evCorr161 44 w h)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ)
    (p : ℕ) (b : ℤ) (hb : (b : ZMod p)^11 = 1) :
    (((∑ j ∈ Finset.range 11, eA s k w j * b^(10-j)) *
       (∑ j ∈ Finset.range 11, eA s k w j * b^j):ℤ):ZMod p) =
    (((∑ j ∈ Finset.range 11, eA s k v j * b^(10-j)) *
       (∑ j ∈ Finset.range 11, eA s k v j * b^j):ℤ):ZMod p) := by
  rw [eEvalProd,eEvalProd]
  let r := (b : ZMod p)
  have modr (t : ℕ) : r^t=r^(t % 11) := by
    calc
      _ = r^(t % 11+11*(t/11)) := congrArg (r ^ ·) (Nat.mod_add_div t 11).symm
      _ = _ := by rw [pow_add,pow_mul,show r^11=1 from hb,one_pow,mul_one]
  refine eTransfer v w hv hw hc (fun h => ((s^h : ℤ) : ZMod p) * (r^(10+k*h))) _ ?_
  intro x _ h _
  have hmod : k*((x+h) % 44) % 11 = (k*x+k*h) % 11 := by
    have a : ((x+h) % 44) % 11 = (x+h) % 11 := Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 44)
    rw [← mul_add, Nat.mul_mod, a, ← Nat.mul_mod]
  rw [ePow s hs x h,hmod,Int.cast_pow, Int.cast_pow b,Int.cast_pow b,
    mul_assoc,← pow_add]
  exact congrArg ((s:ZMod p)^h * ·) ((modr _).trans ((congrArg (r ^ ·)
    (show (10 - k*x % 11 + (k*x+k*h) % 11) % 11 = (10+k*h) % 11 by omega)).trans (modr _).symm))
private lemma eSpecs (v w : ℕ → ℕ) (hv : ∑ i ∈ Finset.range 44, v i = 49)
    (hw : ∑ i ∈ Finset.range 44, w i = 49)
    (hc : ∀ h ∈ Finset.range 44, evCorr161 44 v h = evCorr161 44 w h)
    (z : ℕ) (hz : z ∈ Finset.range 44)
    (hval : ∀ i ∈ Finset.range 44, v i = 1 + (if i=0 then 6 else 0) - (if i=z then 1 else 0))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ) (hk : k*z % 11=1)
    (p : ℕ) [Fact p.Prime] (b : ℤ) (hb : (b : ZMod p)^11 = 1) (hb' : s^z*b=6) :
    (∑ j ∈ Finset.range 11, (eA s k w j)^2) = 37 ∧
    ((∑ j ∈ Finset.range 11, eA s k w j) = 6-s^z ∨
     (∑ j ∈ Finset.range 11, eA s k w j) = -(6-s^z)) ∧
    ((p:ℤ) ∣ (∑ j ∈ Finset.range 11, eA s k w j * b^j) ∨
     (p:ℤ) ∣ (∑ j ∈ Finset.range 11, eA s k w j * b^(10-j))) := by
  have h := eCoef v z hz hval s k hk
  have hu : (s^z)^2=1 := by rw [← pow_mul,mul_comm,pow_mul];rcases hs with rfl|rfl <;> norm_num
  have hh := eEnergy v w hv hw hc s hs k
  have ht := eSumSq v w hv hw hc s hs k
  have hf := eFourier v w hv hw hc s hs k p b hb
  have hv1 : ∑ j ∈ Finset.range 11, eA s k v j * b^j = 0 := by
    norm_num [Finset.sum_range_succ,h]
    linarith
  rw [hv1,mul_zero,Int.cast_zero,Int.cast_mul] at hf
  refine ⟨hh.trans ?_,?_,?_⟩
  · norm_num [Finset.sum_range_succ,h]
    linarith
  · norm_num [Finset.sum_range_succ,h] at ht
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using sq_eq_sq_iff_eq_or_eq_neg.mp ht
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mul_eq_zero.mp hf).symm
private lemma eInv44 : ∀ z ∈ Finset.range 44, ¬ 11 ∣ z →
    ∃ k ∈ Finset.Icc 1 10, k*z % 11=1 := by decide +kernel

set_option maxHeartbeats 3000000 in
private lemma eCard44 : ∀ k ∈ Finset.Icc 1 10, ∀ j ∈ Finset.range 11,
    ∀ r ∈ ({1,-1}:Finset ℤ),
    ((Finset.range 44).filter fun x => k*x % 11=j ∧ (-1:ℤ)^x = r).card = 2 := by
  decide +kernel

private lemma eBound44 (w : ℕ → ℕ) (h2 : ∀ i ∈ Finset.range 44, w i ≤ 2)
    (k : ℕ) (hk : k ∈ Finset.Icc 1 10) (j : ℕ) (hj : j ∈ Finset.range 11) :
    ((eA 1 k w j + eA (-1) k w j) % 2=0) ∧ (eA 1 k w j).natAbs+(eA (-1) k w j).natAbs ≤ 4 := by
  have H (r : ℤ) (hr : r ∈ ({1,-1}:Finset ℤ)) :
      ∃ t : ℤ, eA 1 k w j + r*eA (-1) k w j = 2*t ∧ t.natAbs ≤ 2 := by
    let D := (Finset.range 44).filter fun x => k*x % 11=j ∧ (-1:ℤ)^x = r
    refine ⟨∑ x ∈ D, eY w x, ?_, ?_⟩
    · unfold eA D
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hxr : (-1:ℤ)^x = 1 ∨ (-1:ℤ)^x = -1 := neg_one_pow_eq_or _ _
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl <;> rcases hxr with h|h <;> by_cases h' : k*x % 11=j <;>
        simp [h,h'] <;> ring
    · have hd : D.card=2 := eCard44 k hk j hj r hr
      have hx (x) (h : x ∈ D) : -1 ≤ eY w x ∧ eY w x ≤ 1 := by
        have ht := h2 x (Finset.mem_filter.mp h).1
        unfold eY
        omega
      have ht := Finset.sum_le_sum (s := D) fun x h => (hx x h).2
      have hb := Finset.sum_le_sum (s := D) fun x h => (hx x h).1
      simp only [Finset.sum_const,nsmul_eq_mul,hd] at hb ht
      norm_num at ht hb
      omega
  obtain ⟨t,e,et⟩ := H 1 (by simp)
  obtain ⟨u,d,du⟩ := H (-1) (by simp)
  rw [one_mul] at e
  rw [neg_one_mul] at d
  omega
private def edigs161 (b : ℤ) : ℕ → ℤ → List (List ℤ)
  | 0,u => if u == 0 then [[]] else []
  | n+1,u =>
    let d := u % 6
    (if d ≤ 4 then (edigs161 b n ((u-d)/b)).map (d :: ·) else []) ++
    (if d ≥ 2 then (edigs161 b n ((u-(d-6))/b)).map ((d-6) :: ·) else [])

private def edlist161 (b p : ℤ) (a u : ℕ) : List (List ℤ) :=
  (((List.range (2*u+1)).flatMap fun (x : ℕ) => edigs161 b 11 (((x:ℤ)-u)*p*a)).filter fun l =>
    l.sum.natAbs == a && (l.map fun x => x*x).sum == 37)

private def edeq161 : List ℤ → List ℤ → Bool
  | x::a,y::b => ((x+y) % 2 == 0) && (x.natAbs+y.natAbs ≤ 4) && edeq161 a b
  | [],[] => true
  | _,_ => false

private def edres161 := edlist161 6 3154757 5 18
private def edrev161 := edres161 ++ edres161.map List.reverse

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private lemma edelim161 : (edrev161.any fun a => edrev161.any fun b =>
    edeq161 a b) = false := by decide +kernel

private def ednum161 (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::t => x + b*ednum161 b t

private lemma eDigitsMem (b : ℤ) (hb : b=6 ∨ b= -6) (l : List ℤ)
    (h : ∀ x ∈ l, x.natAbs ≤ 4) : l ∈ edigs161 b l.length (ednum161 b l) := by
  induction l with
  | nil => simp [ednum161,edigs161]
  | cons x t ih =>
    specialize ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    rw [List.length_cons,ednum161,edigs161]
    rw [List.mem_append]
    by_cases hp : 0 ≤ x
    · left
      have h1 : (x+b*ednum161 b t) % 6=x := by rcases hb with rfl|rfl <;> omega
      rw [h1,ite_eq_left (show x≤4 by omega),show (x+b*ednum161 b t-x)/b=ednum161 b t by
        rw [add_comm,add_sub_cancel_right,Int.mul_ediv_cancel_left _ (by omega)]]
      exact List.mem_map.mpr ⟨_,ih,rfl⟩
    · right
      have h1 : (x+b*ednum161 b t) % 6=x+6 := by rcases hb with rfl|rfl <;> omega
      rw [h1,ite_eq_left (show x+6≥2 by omega),add_sub_cancel_right,
        show (x+b*ednum161 b t-x)/b=ednum161 b t by
          rw [add_comm,add_sub_cancel_right,Int.mul_ediv_cancel_left _ (by omega)]]
      exact List.mem_map.mpr ⟨_,ih,rfl⟩

private lemma eNumBound (b : ℤ) (hb : b=6 ∨ b= -6) (l : List ℤ)
    (h : ∀ x ∈ l, x.natAbs ≤ 4) :
    5*(ednum161 b l).natAbs+4 ≤ 4*6^l.length ∧ (b-1) ∣ ednum161 b l - l.sum := by
  induction l with
  | nil => simp [ednum161]
  | cons x t ih =>
    obtain ⟨h1,h2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    rw [List.length_cons, pow_succ,ednum161,List.sum_cons]
    constructor
    · rcases hb with rfl|rfl <;> omega
    · rw [show x + b*ednum161 b t - (x+t.sum) = (b-1)*ednum161 b t + (ednum161 b t - t.sum) by ring]
      exact dvd_add (dvd_mul_right _ _) h2

private def elst161 (A : ℕ → ℤ) := (List.range 11).map A

private lemma eListFacts (A : ℕ → ℤ) (b : ℤ) :
    (elst161 A).sum = ∑ j ∈ Finset.range 11, A j ∧
    ((elst161 A).map fun x => x*x).sum = ∑ j ∈ Finset.range 11, (A j)^2 ∧
    ednum161 b (elst161 A) = ∑ j ∈ Finset.range 11, A j * b^j ∧
    ednum161 b (elst161 A).reverse = ∑ j ∈ Finset.range 11, A j * b^(10-j) := by
  norm_num [elst161,show List.range 11=[0,1,2,3,4,5,6,7,8,9,10] by decide,
    ednum161,Finset.sum_range_succ]
  ring_nf
  simp

private lemma eListMem (l : List ℤ) (hlen : l.length=11)
    (h : ∀ x ∈ l, x.natAbs ≤ 4) (hs : l.sum=5 ∨ l.sum= -5)
    (ht : (l.map fun x => x*x).sum=37) (hp : 3154757 ∣ ednum161 6 l) :
    l ∈ edres161 := by
  have H := eNumBound 6 (Or.inl rfl) l h
  rw [hlen] at H
  norm_num at H
  have h5 : 5 ∣ ednum161 6 l := by clear hp; omega
  have hd : 15773785 ∣ ednum161 6 l := by
    obtain ⟨u,hu⟩ := h5
    obtain ⟨a,ha⟩ := hp
    exact ⟨3*u-1892854*a,by linarith only [hu,ha]⟩
  clear hp h5
  obtain ⟨z,hz⟩ := hd
  have hm := eDigitsMem 6 (Or.inl rfl) l h
  rw [hlen,hz] at hm
  unfold edres161 edlist161
  rw [List.mem_filter,List.mem_flatMap]
  refine ⟨⟨(z+18).toNat,List.mem_range.mpr (show (z+18).toNat < 37 by omega),?_⟩,?_⟩
  · rw [show (((z+18).toNat:ℤ)-(↑(18:ℕ):ℤ))*3154757*(↑(5:ℕ):ℤ) = 15773785*z by norm_num;omega]
    exact hm
  · simp [ht,show l.sum.natAbs=5 by omega]

private lemma eListOdd (l : List ℤ) (hlen : l.length=11)
    (h : ∀ x ∈ l, x.natAbs ≤ 4) (hs : l.sum=7 ∨ l.sum= -7)
    (hp : 51828151 ∣ ednum161 (-6) l) : False := by
  have H := eNumBound (-6) (Or.inr rfl) l h
  rw [hlen] at H
  norm_num at H
  have h7 : 7 ∣ ednum161 (-6) l := by clear hp; omega
  have ht : 362797057 ∣ ednum161 (-6) l := by
    obtain ⟨u,hu⟩ := h7
    obtain ⟨a,ha⟩ := hp
    exact ⟨2*u-14808043*a,by linarith only [hu,ha]⟩
  obtain ⟨z,hz⟩ := ht
  clear hp h7
  have hd : ednum161 (-6) l = 0 := by omega
  have hm := eDigitsMem (-6) (Or.inr rfl) l h
  rw [hlen,hd] at hm
  have hh : ∀ t ∈ edigs161 (-6) 11 0, t.sum=0 := by decide +kernel
  have := hh l hm
  omega

private lemma eCompatible (A B : ℕ → ℤ)
    (H : ∀ j ∈ Finset.range 11, (A j + B j) % 2=0 ∧ (A j).natAbs+(B j).natAbs ≤ 4) :
    edeq161 (elst161 A) (elst161 B) = true := by
  have aux (l : List ℕ) (h : ∀ j ∈ l, j ∈ Finset.range 11) :
      edeq161 (l.map A) (l.map B) = true := by
    induction l with
    | nil => rfl
    | cons j t ih =>
      have e := H j (h j (by simp))
      simp [edeq161,e.1,e.2,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  exact aux _ (fun _ hx => Finset.mem_range.mpr (List.mem_range.mp hx))

private lemma eEvenMem (A : ℕ → ℤ) (hA : ∀ j ∈ Finset.range 11, (A j).natAbs ≤ 4)
    (h1 : (∑ j ∈ Finset.range 11, (A j)^2) = 37 ∧
    ((∑ j ∈ Finset.range 11, A j) = 5 ∨ (∑ j ∈ Finset.range 11, A j) = -5) ∧
    (3154757 ∣ (∑ j ∈ Finset.range 11, A j * 6^j) ∨
     3154757 ∣ (∑ j ∈ Finset.range 11, A j * 6^(10-j)))) : elst161 A ∈ edrev161 := by
  obtain ⟨e,f,g,r⟩ := eListFacts A 6
  have h : ∀ x ∈ elst161 A, x.natAbs ≤ 4 := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact hA j (Finset.mem_range.mpr (List.mem_range.mp hj))
  obtain ⟨ha,hb,hc⟩ := h1
  rw [← f] at ha
  rw [← e] at hb
  unfold edrev161
  rcases hc with hl|hr
  · exact List.mem_append_left _ (eListMem _ (by simp [elst161]) h hb ha (g.symm ▸ hl))
  · have hu : (elst161 A).reverse ∈ edres161 := by
      apply eListMem _ (by simp [elst161]) (by simpa using h)
      · simpa using hb
      · simpa [List.map_reverse] using ha
      · exact r.symm ▸ hr
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hu,List.reverse_reverse _⟩)

private lemma eOddMem (A : ℕ → ℤ) (hA : ∀ j ∈ Finset.range 11, (A j).natAbs ≤ 4)
    (h1 : ((∑ j ∈ Finset.range 11, A j) = 7 ∨ (∑ j ∈ Finset.range 11, A j) = -7) ∧
    (51828151 ∣ (∑ j ∈ Finset.range 11, A j * (-6)^j) ∨
     51828151 ∣ (∑ j ∈ Finset.range 11, A j * (-6)^(10-j)))) : False := by
  obtain ⟨e,_,g,r⟩ := eListFacts A (-6)
  have h : ∀ x ∈ elst161 A, x.natAbs ≤ 4 := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact hA j (Finset.mem_range.mpr (List.mem_range.mp hj))
  obtain ⟨hb,hc⟩ := h1
  rw [← e] at hb
  rcases hc with hl|hr
  · exact eListOdd _ (by simp [elst161]) h hb (g.symm ▸ hl)
  · exact eListOdd (elst161 A).reverse (by simp [elst161]) (by simpa using h)
      (by simpa using hb) (r.symm ▸ hr)

set_option maxHeartbeats 3000000 in
lemma evNo44 (v w : ℕ → ℕ) (hv : ∑ i ∈ Finset.range 44, v i = 49)
    (hw : ∑ i ∈ Finset.range 44, w i = 49)
    (h0 : v 0 = 7) (h1 : ∀ x ∈ Finset.range 44, x ≠ 0 → v x ≤ 1)
    (h2 : ∀ x ∈ Finset.range 44, w x ≤ 2)
    (hc : ∀ h ∈ Finset.range 44, evCorr161 44 v h = evCorr161 44 w h) : False := by
  have H := (count161 44 v w (by decide) hv hw h0 h1 h2 (hc 0 (by decide))).2
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show ((Finset.range 44).filter fun x => v x = 0).card = 1 by omega)
  have hz1 : z ∈ Finset.range 44 ∧ v z = 0 := Finset.mem_filter.mp (by rw [hz];exact Finset.mem_singleton_self z)
  have hneq : z ≠ 0 := fun e => (by decide : (7:ℕ) ≠ 0) (h0.symm.trans ((congrArg v e).symm.trans hz1.2))
  have hval (i) (hi : i ∈ Finset.range 44) :
      v i = 1 + (if i=0 then 6 else 0) - (if i=z then 1 else 0) := by
    by_cases hh : i=0
    · subst i; simp [h0,Ne.symm hneq]
    by_cases he : i=z
    · subst i; simp [hz1.2,hneq]
    have hn : v i ≠ 0 := by
      intro e
      apply he
      have hm : i ∈ (Finset.range 44).filter (fun x => v x = 0) := Finset.mem_filter.mpr ⟨hi,e⟩
      rw [hz] at hm
      exact Finset.mem_singleton.mp hm
    have := h1 i hi hh
    rw [ite_eq_right hh,ite_eq_right he]
    omega
  by_cases hdiv : 11 ∣ z
  · exact evDiv161 v w hv hw h2 hc z hz1.1 hdiv hneq hval
  obtain ⟨k,hk,hkz⟩ := eInv44 z hz1.1 hdiv
  have Hc := eBound44 w h2 k hk
  have hb1 (j) (hj : j ∈ Finset.range 11) : (eA 1 k w j).natAbs ≤ 4 :=
    (Nat.le_add_right _ _).trans (Hc j hj).2
  have hb2 (j) (hj : j ∈ Finset.range 11) : (eA (-1) k w j).natAbs ≤ 4 :=
    (Nat.le_add_left _ _).trans (Hc j hj).2
  rcases (show (-1:ℤ)^z = 1 ∨ (-1:ℤ)^z = -1 from neg_one_pow_eq_or _ _) with eo|eo
  · let : Fact (Nat.Prime 3154757) := ⟨by rw [Nat.prime_def_minFac]; decide +kernel⟩
    have hf : ((6:ℤ):ZMod 3154757)^11 = 1 := by decide +kernel
    have ha := eSpecs v w hv hw hc z hz1.1 hval 1 (Or.inl rfl) k hkz 3154757 6 hf (by simp)
    have hb := eSpecs v w hv hw hc z hz1.1 hval (-1) (Or.inr rfl) k hkz 3154757 6 hf (by rw [eo,one_mul])
    rw [one_pow] at ha
    rw [eo] at hb
    rw [Nat.cast_ofNat,show (6:ℤ)-1=5 by decide] at ha hb
    have hbad : (edrev161.any fun a => edrev161.any fun b => edeq161 a b) = true :=
      List.any_eq_true.mpr ⟨_,eEvenMem _ hb1 ha,List.any_eq_true.mpr ⟨_,eEvenMem _ hb2 hb,
        eCompatible _ _ Hc⟩⟩
    exact (by decide : false ≠ true) (edelim161.symm.trans hbad)
  · let : Fact (Nat.Prime 51828151) := ⟨by rw [Nat.prime_def_minFac]; decide +kernel⟩
    have hf : ((-6:ℤ):ZMod 51828151)^11 = 1 := by decide +kernel
    have hb := eSpecs v w hv hw hc z hz1.1 hval (-1) (Or.inr rfl) k hkz 51828151 (-6) hf (by rw [eo];norm_num)
    rw [eo] at hb
    rw [Nat.cast_ofNat,show (6:ℤ)- -1=7 by decide] at hb
    exact eOddMem _ hb2 hb.2
