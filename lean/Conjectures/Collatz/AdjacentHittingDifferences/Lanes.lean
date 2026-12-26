import Conjectures.Collatz.AdjacentHittingDifferences.Trace

-- WordSound
section
namespace FirstStops

theorem terminal_ok {c X k r y s g F t : Nat}
    (v : Frame c X k 0 r y s g) (e : finishPass c F t r y s g=true) : wordGood c F X := by
  induction t generalizing k r y s g with
  | zero => simp [finishPass] at e
  | succ t ih =>
    rw [finishPass,Bool.or_eq_true] at e
    rcases e with endNow|e
    · exact v.close endNow
    simp only [Bool.cond_eq_ite,Nat.beq_eq] at e
    have v0 : Frame c X k (2*0) r y s g := v
    split at e
    · rename_i h
      exact ih (v0.even h) e
    · rename_i h
      exact ih (v0.odd h) e

theorem tree_ok {b c X k q r x y s g F t j : Nat} (hx : b<X)
    (v : Frame c X k q r y s g) (e : wordPass b c F t j x r y s g=true)
    (eq : X=x+r*q) (lq : q<2^j) : wordGood c F X := by
  induction j generalizing k q r x y s g with
  | zero =>
    have hq : q=0 := by omega
    subst q
    rw [Nat.mul_zero,Nat.add_zero] at eq
    rw [wordPass,Bool.or_eq_true,Nat.ble_eq] at e
    exact terminal_ok v (e.resolve_left (by omega))
  | succ j ih =>
    rw [wordPass,Bool.or_eq_true] at e
    rcases e with endNow|e
    · exact v.close endNow
    simp only [Bool.and_eq_true,Bool.cond_eq_ite,Nat.beq_eq,Nat.add_eq] at e
    rw [Nat.pow_succ] at lq
    have l : q/2 < 2^j := by omega
    by_cases he : q % 2=0
    · have qe : q=2*(q/2) := by omega
      have a := e.1
      have v' := v.changeQ (2*(q/2)) y (by rw [←qe])
      have h : X=x+(r+r)*(q/2) := by
        rw [eq,Nat.add_mul,← Nat.two_mul,← Nat.mul_assoc]
        rw [show 2*r*(q/2)=r*(2*(q/2)) by ac_rfl,←qe]
      split at a
      · rename_i he
        exact ih (v'.even he) a h l
      · rename_i he
        exact ih (v'.odd he) a h l
    · have qe : q=1+2*(q/2) := by omega
      have a := e.2
      have eq' (v w : Nat) : v+w*q=(v+w)+w*(2*(q/2)) := by
        conv => lhs;rw [qe,Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
      have v' := v.changeQ (2*(q/2)) (y+s) (eq' y s)
      have h : X=x+r+(r+r)*(q/2) := by rw [eq,eq',← Nat.mul_assoc,Nat.mul_two]
      split at a
      · rename_i he
        exact ih (v'.even he) a h l
      · rename_i he
        exact ih (v'.odd he) a h l

theorem sieve_ok {b c F t j : Nat} (e : wordPass b c F t j 0 1 0 1 c=true)
    (X : Nat) (hx : b<X) (hu : X<2^j) : wordGood c F X := by
  have v : Frame c X 0 X 1 0 1 c := by
    constructor <;> simp [path,odds,incPart,offset]
  exact tree_ok hx v e (by simp) hu

end FirstStops
end

-- WordBoxes
section
namespace FirstStops

def dyadicBox (b c F k j x : Nat) :=
  ∀ q, q<2^j → b<x+2^k*q → wordGood c F (x+2^k*q)

theorem check_box {b c F t k j x : Nat}
    (h : wordPass b c F t j x (2^k) (path k x) (3^(odds k x)) (incPart c k x)=true) :
    dyadicBox b c F k j x := by
  intro q hq hx
  obtain ⟨e,g⟩ := lift_path k x q
  have h0 : offset k (x+2^k*q)=offset k x := by
    have v := affine k (x+2^k*q)
    rw [g,e,Nat.mul_add,affine,Nat.mul_add (3^(odds k x)) x,
      show 2^k*(3^(odds k x)*q)=3^(odds k x)*(2^k*q) by ac_rfl] at v
    omega
  have v : Frame c (x+2^k*q) k q (2^k) (path k x) (3^(odds k x)) (incPart c k x) :=
    ⟨rfl,g,by rw [e],by unfold incPart;rw [h0,e]⟩
  exact tree_ok hx v h rfl hq

theorem join_box {b c F k j x : Nat}
    (a : dyadicBox b c F (k+1) j x) (d : dyadicBox b c F (k+1) j (x+2^k)) :
    dyadicBox b c F k (j+1) x := by
  intro q hq hx
  rw [Nat.pow_succ] at hq
  have w : q/2<2^j := by omega
  by_cases e : q % 2=0
  · have t : x+2^k*q = x+2^(k+1)*(q/2) := by
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(q/2)=q by omega]
    rw [t] at hx ⊢
    exact a _ w hx
  · have t : x+2^k*q = x+2^k+2^(k+1)*(q/2) := by
      rw [Nat.pow_succ,Nat.mul_assoc, Nat.add_assoc,
        ← Nat.mul_one (2^k)] 
      simp only [Nat.mul_one]
      conv => lhs;rw [show q=1+2*(q/2) by omega,Nat.mul_add,Nat.mul_one]
    rw [t] at hx ⊢
    exact d _ w hx

theorem layer_cover {b c F a j : Nat} (ha : 2<a)
    (hc : c≤3*b) (hp : 0<c) (hs : F*a≤b)
    (e : dyadicBox b c F 0 j 0) {x : Nat} (hx : b<x) (hu : x≤2^j-1) :
    witness a (2^j-1) c x := by
  have pos : 0<2^j := Nat.pow_pos (by decide)
  have w : wordGood c F x := by
    simpa using e x (by omega) (by simpa)
  obtain ⟨k,hk,hi,hl⟩ := w
  exact step_word ha (by omega) hp (by omega) hu hk hi hl

end FirstStops
end

-- Mid20
section
namespace FirstStops

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_1_0 : dyadicBox 65536 48 3 1 19 0 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_2_1 : dyadicBox 65536 48 3 2 18 1 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_4_3 : dyadicBox 65536 48 3 4 16 3 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_5_11 : dyadicBox 65536 48 3 5 15 11 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_27 : dyadicBox 65536 48 3 11 9 27 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1051 : dyadicBox 65536 48 3 11 9 1051 :=
  check_box (t:=172) (by decide)

theorem mid20_10_27 : dyadicBox 65536 48 3 10 10 27 :=
  join_box (k:=10) (j:=9) mid20_11_27 mid20_11_1051

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_539 : dyadicBox 65536 48 3 10 10 539 :=
  check_box (t:=172) (by decide)

theorem mid20_9_27 : dyadicBox 65536 48 3 9 11 27 :=
  join_box (k:=9) (j:=10) mid20_10_27 mid20_10_539

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_283 : dyadicBox 65536 48 3 11 9 283 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1307 : dyadicBox 65536 48 3 11 9 1307 :=
  check_box (t:=172) (by decide)

theorem mid20_10_283 : dyadicBox 65536 48 3 10 10 283 :=
  join_box (k:=10) (j:=9) mid20_11_283 mid20_11_1307

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_795 : dyadicBox 65536 48 3 11 9 795 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_1819 : dyadicBox 65536 48 3 12 8 1819 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_3867 : dyadicBox 65536 48 3 12 8 3867 :=
  check_box (t:=172) (by decide)

theorem mid20_11_1819 : dyadicBox 65536 48 3 11 9 1819 :=
  join_box (k:=11) (j:=8) mid20_12_1819 mid20_12_3867

theorem mid20_10_795 : dyadicBox 65536 48 3 10 10 795 :=
  join_box (k:=10) (j:=9) mid20_11_795 mid20_11_1819

theorem mid20_9_283 : dyadicBox 65536 48 3 9 11 283 :=
  join_box (k:=9) (j:=10) mid20_10_283 mid20_10_795

theorem mid20_8_27 : dyadicBox 65536 48 3 8 12 27 :=
  join_box (k:=8) (j:=11) mid20_9_27 mid20_9_283

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_155 : dyadicBox 65536 48 3 10 10 155 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_667 : dyadicBox 65536 48 3 11 9 667 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1691 : dyadicBox 65536 48 3 11 9 1691 :=
  check_box (t:=172) (by decide)

theorem mid20_10_667 : dyadicBox 65536 48 3 10 10 667 :=
  join_box (k:=10) (j:=9) mid20_11_667 mid20_11_1691

theorem mid20_9_155 : dyadicBox 65536 48 3 9 11 155 :=
  join_box (k:=9) (j:=10) mid20_10_155 mid20_10_667

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_9_411 : dyadicBox 65536 48 3 9 11 411 :=
  check_box (t:=172) (by decide)

theorem mid20_8_155 : dyadicBox 65536 48 3 8 12 155 :=
  join_box (k:=8) (j:=11) mid20_9_155 mid20_9_411

theorem mid20_7_27 : dyadicBox 65536 48 3 7 13 27 :=
  join_box (k:=7) (j:=12) mid20_8_27 mid20_8_155

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_91 : dyadicBox 65536 48 3 11 9 91 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1115 : dyadicBox 65536 48 3 11 9 1115 :=
  check_box (t:=172) (by decide)

theorem mid20_10_91 : dyadicBox 65536 48 3 10 10 91 :=
  join_box (k:=10) (j:=9) mid20_11_91 mid20_11_1115

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_603 : dyadicBox 65536 48 3 10 10 603 :=
  check_box (t:=172) (by decide)

theorem mid20_9_91 : dyadicBox 65536 48 3 9 11 91 :=
  join_box (k:=9) (j:=10) mid20_10_91 mid20_10_603

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_9_347 : dyadicBox 65536 48 3 9 11 347 :=
  check_box (t:=172) (by decide)

theorem mid20_8_91 : dyadicBox 65536 48 3 8 12 91 :=
  join_box (k:=8) (j:=11) mid20_9_91 mid20_9_347

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_8_219 : dyadicBox 65536 48 3 8 12 219 :=
  check_box (t:=172) (by decide)

theorem mid20_7_91 : dyadicBox 65536 48 3 7 13 91 :=
  join_box (k:=7) (j:=12) mid20_8_91 mid20_8_219

theorem mid20_6_27 : dyadicBox 65536 48 3 6 14 27 :=
  join_box (k:=6) (j:=13) mid20_7_27 mid20_7_91

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_7_59 : dyadicBox 65536 48 3 7 13 59 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_8_123 : dyadicBox 65536 48 3 8 12 123 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_251 : dyadicBox 65536 48 3 11 9 251 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1275 : dyadicBox 65536 48 3 11 9 1275 :=
  check_box (t:=172) (by decide)

theorem mid20_10_251 : dyadicBox 65536 48 3 10 10 251 :=
  join_box (k:=10) (j:=9) mid20_11_251 mid20_11_1275

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_763 : dyadicBox 65536 48 3 10 10 763 :=
  check_box (t:=172) (by decide)

theorem mid20_9_251 : dyadicBox 65536 48 3 9 11 251 :=
  join_box (k:=9) (j:=10) mid20_10_251 mid20_10_763

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_9_507 : dyadicBox 65536 48 3 9 11 507 :=
  check_box (t:=172) (by decide)

theorem mid20_8_251 : dyadicBox 65536 48 3 8 12 251 :=
  join_box (k:=8) (j:=11) mid20_9_251 mid20_9_507

theorem mid20_7_123 : dyadicBox 65536 48 3 7 13 123 :=
  join_box (k:=7) (j:=12) mid20_8_123 mid20_8_251

theorem mid20_6_59 : dyadicBox 65536 48 3 6 14 59 :=
  join_box (k:=6) (j:=13) mid20_7_59 mid20_7_123

theorem mid20_5_27 : dyadicBox 65536 48 3 5 15 27 :=
  join_box (k:=5) (j:=14) mid20_6_27 mid20_6_59

theorem mid20_4_11 : dyadicBox 65536 48 3 4 16 11 :=
  join_box (k:=4) (j:=15) mid20_5_11 mid20_5_27

theorem mid20_3_3 : dyadicBox 65536 48 3 3 17 3 :=
  join_box (k:=3) (j:=16) mid20_4_3 mid20_4_11

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_7_7 : dyadicBox 65536 48 3 7 13 7 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_9_71 : dyadicBox 65536 48 3 9 11 71 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_327 : dyadicBox 65536 48 3 11 9 327 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1351 : dyadicBox 65536 48 3 11 9 1351 :=
  check_box (t:=172) (by decide)

theorem mid20_10_327 : dyadicBox 65536 48 3 10 10 327 :=
  join_box (k:=10) (j:=9) mid20_11_327 mid20_11_1351

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_839 : dyadicBox 65536 48 3 10 10 839 :=
  check_box (t:=172) (by decide)

theorem mid20_9_327 : dyadicBox 65536 48 3 9 11 327 :=
  join_box (k:=9) (j:=10) mid20_10_327 mid20_10_839

theorem mid20_8_71 : dyadicBox 65536 48 3 8 12 71 :=
  join_box (k:=8) (j:=11) mid20_9_71 mid20_9_327

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_8_199 : dyadicBox 65536 48 3 8 12 199 :=
  check_box (t:=172) (by decide)

theorem mid20_7_71 : dyadicBox 65536 48 3 7 13 71 :=
  join_box (k:=7) (j:=12) mid20_8_71 mid20_8_199

theorem mid20_6_7 : dyadicBox 65536 48 3 6 14 7 :=
  join_box (k:=6) (j:=13) mid20_7_7 mid20_7_71

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_8_39 : dyadicBox 65536 48 3 8 12 39 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_167 : dyadicBox 65536 48 3 11 9 167 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1191 : dyadicBox 65536 48 3 11 9 1191 :=
  check_box (t:=172) (by decide)

theorem mid20_10_167 : dyadicBox 65536 48 3 10 10 167 :=
  join_box (k:=10) (j:=9) mid20_11_167 mid20_11_1191

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_679 : dyadicBox 65536 48 3 10 10 679 :=
  check_box (t:=172) (by decide)

theorem mid20_9_167 : dyadicBox 65536 48 3 9 11 167 :=
  join_box (k:=9) (j:=10) mid20_10_167 mid20_10_679

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_9_423 : dyadicBox 65536 48 3 9 11 423 :=
  check_box (t:=172) (by decide)

theorem mid20_8_167 : dyadicBox 65536 48 3 8 12 167 :=
  join_box (k:=8) (j:=11) mid20_9_167 mid20_9_423

theorem mid20_7_39 : dyadicBox 65536 48 3 7 13 39 :=
  join_box (k:=7) (j:=12) mid20_8_39 mid20_8_167

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_103 : dyadicBox 65536 48 3 11 9 103 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1127 : dyadicBox 65536 48 3 11 9 1127 :=
  check_box (t:=172) (by decide)

theorem mid20_10_103 : dyadicBox 65536 48 3 10 10 103 :=
  join_box (k:=10) (j:=9) mid20_11_103 mid20_11_1127

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_615 : dyadicBox 65536 48 3 10 10 615 :=
  check_box (t:=172) (by decide)

theorem mid20_9_103 : dyadicBox 65536 48 3 9 11 103 :=
  join_box (k:=9) (j:=10) mid20_10_103 mid20_10_615

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_359 : dyadicBox 65536 48 3 11 9 359 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1383 : dyadicBox 65536 48 3 11 9 1383 :=
  check_box (t:=172) (by decide)

theorem mid20_10_359 : dyadicBox 65536 48 3 10 10 359 :=
  join_box (k:=10) (j:=9) mid20_11_359 mid20_11_1383

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_871 : dyadicBox 65536 48 3 11 9 871 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_1895 : dyadicBox 65536 48 3 12 8 1895 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_3943 : dyadicBox 65536 48 3 12 8 3943 :=
  check_box (t:=172) (by decide)

theorem mid20_11_1895 : dyadicBox 65536 48 3 11 9 1895 :=
  join_box (k:=11) (j:=8) mid20_12_1895 mid20_12_3943

theorem mid20_10_871 : dyadicBox 65536 48 3 10 10 871 :=
  join_box (k:=10) (j:=9) mid20_11_871 mid20_11_1895

theorem mid20_9_359 : dyadicBox 65536 48 3 9 11 359 :=
  join_box (k:=9) (j:=10) mid20_10_359 mid20_10_871

theorem mid20_8_103 : dyadicBox 65536 48 3 8 12 103 :=
  join_box (k:=8) (j:=11) mid20_9_103 mid20_9_359

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_231 : dyadicBox 65536 48 3 10 10 231 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_743 : dyadicBox 65536 48 3 11 9 743 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1767 : dyadicBox 65536 48 3 11 9 1767 :=
  check_box (t:=172) (by decide)

theorem mid20_10_743 : dyadicBox 65536 48 3 10 10 743 :=
  join_box (k:=10) (j:=9) mid20_11_743 mid20_11_1767

theorem mid20_9_231 : dyadicBox 65536 48 3 9 11 231 :=
  join_box (k:=9) (j:=10) mid20_10_231 mid20_10_743

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_9_487 : dyadicBox 65536 48 3 9 11 487 :=
  check_box (t:=172) (by decide)

theorem mid20_8_231 : dyadicBox 65536 48 3 8 12 231 :=
  join_box (k:=8) (j:=11) mid20_9_231 mid20_9_487

theorem mid20_7_103 : dyadicBox 65536 48 3 7 13 103 :=
  join_box (k:=7) (j:=12) mid20_8_103 mid20_8_231

theorem mid20_6_39 : dyadicBox 65536 48 3 6 14 39 :=
  join_box (k:=6) (j:=13) mid20_7_39 mid20_7_103

theorem mid20_5_7 : dyadicBox 65536 48 3 5 15 7 :=
  join_box (k:=5) (j:=14) mid20_6_7 mid20_6_39

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_5_23 : dyadicBox 65536 48 3 5 15 23 :=
  check_box (t:=172) (by decide)

theorem mid20_4_7 : dyadicBox 65536 48 3 4 16 7 :=
  join_box (k:=4) (j:=15) mid20_5_7 mid20_5_23

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_7_15 : dyadicBox 65536 48 3 7 13 15 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_8_79 : dyadicBox 65536 48 3 8 12 79 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_207 : dyadicBox 65536 48 3 10 10 207 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_719 : dyadicBox 65536 48 3 11 9 719 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1743 : dyadicBox 65536 48 3 11 9 1743 :=
  check_box (t:=172) (by decide)

theorem mid20_10_719 : dyadicBox 65536 48 3 10 10 719 :=
  join_box (k:=10) (j:=9) mid20_11_719 mid20_11_1743

theorem mid20_9_207 : dyadicBox 65536 48 3 9 11 207 :=
  join_box (k:=9) (j:=10) mid20_10_207 mid20_10_719

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_9_463 : dyadicBox 65536 48 3 9 11 463 :=
  check_box (t:=172) (by decide)

theorem mid20_8_207 : dyadicBox 65536 48 3 8 12 207 :=
  join_box (k:=8) (j:=11) mid20_9_207 mid20_9_463

theorem mid20_7_79 : dyadicBox 65536 48 3 7 13 79 :=
  join_box (k:=7) (j:=12) mid20_8_79 mid20_8_207

theorem mid20_6_15 : dyadicBox 65536 48 3 6 14 15 :=
  join_box (k:=6) (j:=13) mid20_7_15 mid20_7_79

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_47 : dyadicBox 65536 48 3 10 10 47 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_559 : dyadicBox 65536 48 3 11 9 559 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1583 : dyadicBox 65536 48 3 11 9 1583 :=
  check_box (t:=172) (by decide)

theorem mid20_10_559 : dyadicBox 65536 48 3 10 10 559 :=
  join_box (k:=10) (j:=9) mid20_11_559 mid20_11_1583

theorem mid20_9_47 : dyadicBox 65536 48 3 9 11 47 :=
  join_box (k:=9) (j:=10) mid20_10_47 mid20_10_559

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_9_303 : dyadicBox 65536 48 3 9 11 303 :=
  check_box (t:=172) (by decide)

theorem mid20_8_47 : dyadicBox 65536 48 3 8 12 47 :=
  join_box (k:=8) (j:=11) mid20_9_47 mid20_9_303

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_8_175 : dyadicBox 65536 48 3 8 12 175 :=
  check_box (t:=172) (by decide)

theorem mid20_7_47 : dyadicBox 65536 48 3 7 13 47 :=
  join_box (k:=7) (j:=12) mid20_8_47 mid20_8_175

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_111 : dyadicBox 65536 48 3 11 9 111 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1135 : dyadicBox 65536 48 3 11 9 1135 :=
  check_box (t:=172) (by decide)

theorem mid20_10_111 : dyadicBox 65536 48 3 10 10 111 :=
  join_box (k:=10) (j:=9) mid20_11_111 mid20_11_1135

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_623 : dyadicBox 65536 48 3 10 10 623 :=
  check_box (t:=172) (by decide)

theorem mid20_9_111 : dyadicBox 65536 48 3 9 11 111 :=
  join_box (k:=9) (j:=10) mid20_10_111 mid20_10_623

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_9_367 : dyadicBox 65536 48 3 9 11 367 :=
  check_box (t:=172) (by decide)

theorem mid20_8_111 : dyadicBox 65536 48 3 8 12 111 :=
  join_box (k:=8) (j:=11) mid20_9_111 mid20_9_367

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_239 : dyadicBox 65536 48 3 11 9 239 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_1263 : dyadicBox 65536 48 3 12 8 1263 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_3311 : dyadicBox 65536 48 3 12 8 3311 :=
  check_box (t:=172) (by decide)

theorem mid20_11_1263 : dyadicBox 65536 48 3 11 9 1263 :=
  join_box (k:=11) (j:=8) mid20_12_1263 mid20_12_3311

theorem mid20_10_239 : dyadicBox 65536 48 3 10 10 239 :=
  join_box (k:=10) (j:=9) mid20_11_239 mid20_11_1263

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_751 : dyadicBox 65536 48 3 11 9 751 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1775 : dyadicBox 65536 48 3 11 9 1775 :=
  check_box (t:=172) (by decide)

theorem mid20_10_751 : dyadicBox 65536 48 3 10 10 751 :=
  join_box (k:=10) (j:=9) mid20_11_751 mid20_11_1775

theorem mid20_9_239 : dyadicBox 65536 48 3 9 11 239 :=
  join_box (k:=9) (j:=10) mid20_10_239 mid20_10_751

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_495 : dyadicBox 65536 48 3 11 9 495 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1519 : dyadicBox 65536 48 3 11 9 1519 :=
  check_box (t:=172) (by decide)

theorem mid20_10_495 : dyadicBox 65536 48 3 10 10 495 :=
  join_box (k:=10) (j:=9) mid20_11_495 mid20_11_1519

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_1007 : dyadicBox 65536 48 3 10 10 1007 :=
  check_box (t:=172) (by decide)

theorem mid20_9_495 : dyadicBox 65536 48 3 9 11 495 :=
  join_box (k:=9) (j:=10) mid20_10_495 mid20_10_1007

theorem mid20_8_239 : dyadicBox 65536 48 3 8 12 239 :=
  join_box (k:=8) (j:=11) mid20_9_239 mid20_9_495

theorem mid20_7_111 : dyadicBox 65536 48 3 7 13 111 :=
  join_box (k:=7) (j:=12) mid20_8_111 mid20_8_239

theorem mid20_6_47 : dyadicBox 65536 48 3 6 14 47 :=
  join_box (k:=6) (j:=13) mid20_7_47 mid20_7_111

theorem mid20_5_15 : dyadicBox 65536 48 3 5 15 15 :=
  join_box (k:=5) (j:=14) mid20_6_15 mid20_6_47

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_31 : dyadicBox 65536 48 3 11 9 31 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1055 : dyadicBox 65536 48 3 11 9 1055 :=
  check_box (t:=172) (by decide)

theorem mid20_10_31 : dyadicBox 65536 48 3 10 10 31 :=
  join_box (k:=10) (j:=9) mid20_11_31 mid20_11_1055

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_543 : dyadicBox 65536 48 3 10 10 543 :=
  check_box (t:=172) (by decide)

theorem mid20_9_31 : dyadicBox 65536 48 3 9 11 31 :=
  join_box (k:=9) (j:=10) mid20_10_31 mid20_10_543

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_9_287 : dyadicBox 65536 48 3 9 11 287 :=
  check_box (t:=172) (by decide)

theorem mid20_8_31 : dyadicBox 65536 48 3 8 12 31 :=
  join_box (k:=8) (j:=11) mid20_9_31 mid20_9_287

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_159 : dyadicBox 65536 48 3 12 8 159 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_2207 : dyadicBox 65536 48 3 12 8 2207 :=
  check_box (t:=172) (by decide)

theorem mid20_11_159 : dyadicBox 65536 48 3 11 9 159 :=
  join_box (k:=11) (j:=8) mid20_12_159 mid20_12_2207

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1183 : dyadicBox 65536 48 3 11 9 1183 :=
  check_box (t:=172) (by decide)

theorem mid20_10_159 : dyadicBox 65536 48 3 10 10 159 :=
  join_box (k:=10) (j:=9) mid20_11_159 mid20_11_1183

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_671 : dyadicBox 65536 48 3 11 9 671 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1695 : dyadicBox 65536 48 3 11 9 1695 :=
  check_box (t:=172) (by decide)

theorem mid20_10_671 : dyadicBox 65536 48 3 10 10 671 :=
  join_box (k:=10) (j:=9) mid20_11_671 mid20_11_1695

theorem mid20_9_159 : dyadicBox 65536 48 3 9 11 159 :=
  join_box (k:=9) (j:=10) mid20_10_159 mid20_10_671

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_415 : dyadicBox 65536 48 3 11 9 415 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1439 : dyadicBox 65536 48 3 11 9 1439 :=
  check_box (t:=172) (by decide)

theorem mid20_10_415 : dyadicBox 65536 48 3 10 10 415 :=
  join_box (k:=10) (j:=9) mid20_11_415 mid20_11_1439

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_927 : dyadicBox 65536 48 3 10 10 927 :=
  check_box (t:=172) (by decide)

theorem mid20_9_415 : dyadicBox 65536 48 3 9 11 415 :=
  join_box (k:=9) (j:=10) mid20_10_415 mid20_10_927

theorem mid20_8_159 : dyadicBox 65536 48 3 8 12 159 :=
  join_box (k:=8) (j:=11) mid20_9_159 mid20_9_415

theorem mid20_7_31 : dyadicBox 65536 48 3 7 13 31 :=
  join_box (k:=7) (j:=12) mid20_8_31 mid20_8_159

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_8_95 : dyadicBox 65536 48 3 8 12 95 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_9_223 : dyadicBox 65536 48 3 9 11 223 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_479 : dyadicBox 65536 48 3 11 9 479 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1503 : dyadicBox 65536 48 3 11 9 1503 :=
  check_box (t:=172) (by decide)

theorem mid20_10_479 : dyadicBox 65536 48 3 10 10 479 :=
  join_box (k:=10) (j:=9) mid20_11_479 mid20_11_1503

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_991 : dyadicBox 65536 48 3 10 10 991 :=
  check_box (t:=172) (by decide)

theorem mid20_9_479 : dyadicBox 65536 48 3 9 11 479 :=
  join_box (k:=9) (j:=10) mid20_10_479 mid20_10_991

theorem mid20_8_223 : dyadicBox 65536 48 3 8 12 223 :=
  join_box (k:=8) (j:=11) mid20_9_223 mid20_9_479

theorem mid20_7_95 : dyadicBox 65536 48 3 7 13 95 :=
  join_box (k:=7) (j:=12) mid20_8_95 mid20_8_223

theorem mid20_6_31 : dyadicBox 65536 48 3 6 14 31 :=
  join_box (k:=6) (j:=13) mid20_7_31 mid20_7_95

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_9_63 : dyadicBox 65536 48 3 9 11 63 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_319 : dyadicBox 65536 48 3 11 9 319 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1343 : dyadicBox 65536 48 3 11 9 1343 :=
  check_box (t:=172) (by decide)

theorem mid20_10_319 : dyadicBox 65536 48 3 10 10 319 :=
  join_box (k:=10) (j:=9) mid20_11_319 mid20_11_1343

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_831 : dyadicBox 65536 48 3 10 10 831 :=
  check_box (t:=172) (by decide)

theorem mid20_9_319 : dyadicBox 65536 48 3 9 11 319 :=
  join_box (k:=9) (j:=10) mid20_10_319 mid20_10_831

theorem mid20_8_63 : dyadicBox 65536 48 3 8 12 63 :=
  join_box (k:=8) (j:=11) mid20_9_63 mid20_9_319

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_191 : dyadicBox 65536 48 3 10 10 191 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_703 : dyadicBox 65536 48 3 11 9 703 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1727 : dyadicBox 65536 48 3 11 9 1727 :=
  check_box (t:=172) (by decide)

theorem mid20_10_703 : dyadicBox 65536 48 3 10 10 703 :=
  join_box (k:=10) (j:=9) mid20_11_703 mid20_11_1727

theorem mid20_9_191 : dyadicBox 65536 48 3 9 11 191 :=
  join_box (k:=9) (j:=10) mid20_10_191 mid20_10_703

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_447 : dyadicBox 65536 48 3 11 9 447 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_1471 : dyadicBox 65536 48 3 12 8 1471 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_3519 : dyadicBox 65536 48 3 12 8 3519 :=
  check_box (t:=172) (by decide)

theorem mid20_11_1471 : dyadicBox 65536 48 3 11 9 1471 :=
  join_box (k:=11) (j:=8) mid20_12_1471 mid20_12_3519

theorem mid20_10_447 : dyadicBox 65536 48 3 10 10 447 :=
  join_box (k:=10) (j:=9) mid20_11_447 mid20_11_1471

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_959 : dyadicBox 65536 48 3 11 9 959 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1983 : dyadicBox 65536 48 3 11 9 1983 :=
  check_box (t:=172) (by decide)

theorem mid20_10_959 : dyadicBox 65536 48 3 10 10 959 :=
  join_box (k:=10) (j:=9) mid20_11_959 mid20_11_1983

theorem mid20_9_447 : dyadicBox 65536 48 3 9 11 447 :=
  join_box (k:=9) (j:=10) mid20_10_447 mid20_10_959

theorem mid20_8_191 : dyadicBox 65536 48 3 8 12 191 :=
  join_box (k:=8) (j:=11) mid20_9_191 mid20_9_447

theorem mid20_7_63 : dyadicBox 65536 48 3 7 13 63 :=
  join_box (k:=7) (j:=12) mid20_8_63 mid20_8_191

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_127 : dyadicBox 65536 48 3 11 9 127 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1151 : dyadicBox 65536 48 3 11 9 1151 :=
  check_box (t:=172) (by decide)

theorem mid20_10_127 : dyadicBox 65536 48 3 10 10 127 :=
  join_box (k:=10) (j:=9) mid20_11_127 mid20_11_1151

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_639 : dyadicBox 65536 48 3 11 9 639 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_1663 : dyadicBox 65536 48 3 12 8 1663 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_3711 : dyadicBox 65536 48 3 12 8 3711 :=
  check_box (t:=172) (by decide)

theorem mid20_11_1663 : dyadicBox 65536 48 3 11 9 1663 :=
  join_box (k:=11) (j:=8) mid20_12_1663 mid20_12_3711

theorem mid20_10_639 : dyadicBox 65536 48 3 10 10 639 :=
  join_box (k:=10) (j:=9) mid20_11_639 mid20_11_1663

theorem mid20_9_127 : dyadicBox 65536 48 3 9 11 127 :=
  join_box (k:=9) (j:=10) mid20_10_127 mid20_10_639

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_10_383 : dyadicBox 65536 48 3 10 10 383 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_895 : dyadicBox 65536 48 3 11 9 895 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1919 : dyadicBox 65536 48 3 11 9 1919 :=
  check_box (t:=172) (by decide)

theorem mid20_10_895 : dyadicBox 65536 48 3 10 10 895 :=
  join_box (k:=10) (j:=9) mid20_11_895 mid20_11_1919

theorem mid20_9_383 : dyadicBox 65536 48 3 9 11 383 :=
  join_box (k:=9) (j:=10) mid20_10_383 mid20_10_895

theorem mid20_8_127 : dyadicBox 65536 48 3 8 12 127 :=
  join_box (k:=8) (j:=11) mid20_9_127 mid20_9_383

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_255 : dyadicBox 65536 48 3 11 9 255 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1279 : dyadicBox 65536 48 3 11 9 1279 :=
  check_box (t:=172) (by decide)

theorem mid20_10_255 : dyadicBox 65536 48 3 10 10 255 :=
  join_box (k:=10) (j:=9) mid20_11_255 mid20_11_1279

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_767 : dyadicBox 65536 48 3 11 9 767 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_1791 : dyadicBox 65536 48 3 12 8 1791 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_3839 : dyadicBox 65536 48 3 12 8 3839 :=
  check_box (t:=172) (by decide)

theorem mid20_11_1791 : dyadicBox 65536 48 3 11 9 1791 :=
  join_box (k:=11) (j:=8) mid20_12_1791 mid20_12_3839

theorem mid20_10_767 : dyadicBox 65536 48 3 10 10 767 :=
  join_box (k:=10) (j:=9) mid20_11_767 mid20_11_1791

theorem mid20_9_255 : dyadicBox 65536 48 3 9 11 255 :=
  join_box (k:=9) (j:=10) mid20_10_255 mid20_10_767

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_511 : dyadicBox 65536 48 3 12 8 511 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_2559 : dyadicBox 65536 48 3 12 8 2559 :=
  check_box (t:=172) (by decide)

theorem mid20_11_511 : dyadicBox 65536 48 3 11 9 511 :=
  join_box (k:=11) (j:=8) mid20_12_511 mid20_12_2559

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_11_1535 : dyadicBox 65536 48 3 11 9 1535 :=
  check_box (t:=172) (by decide)

theorem mid20_10_511 : dyadicBox 65536 48 3 10 10 511 :=
  join_box (k:=10) (j:=9) mid20_11_511 mid20_11_1535

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_1023 : dyadicBox 65536 48 3 12 8 1023 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_3071 : dyadicBox 65536 48 3 12 8 3071 :=
  check_box (t:=172) (by decide)

theorem mid20_11_1023 : dyadicBox 65536 48 3 11 9 1023 :=
  join_box (k:=11) (j:=8) mid20_12_1023 mid20_12_3071

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_12_2047 : dyadicBox 65536 48 3 12 8 2047 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_13_4095 : dyadicBox 65536 48 3 13 7 4095 :=
  check_box (t:=172) (by decide)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem mid20_13_8191 : dyadicBox 65536 48 3 13 7 8191 :=
  check_box (t:=172) (by decide)

theorem mid20_12_4095 : dyadicBox 65536 48 3 12 8 4095 :=
  join_box (k:=12) (j:=7) mid20_13_4095 mid20_13_8191

theorem mid20_11_2047 : dyadicBox 65536 48 3 11 9 2047 :=
  join_box (k:=11) (j:=8) mid20_12_2047 mid20_12_4095

theorem mid20_10_1023 : dyadicBox 65536 48 3 10 10 1023 :=
  join_box (k:=10) (j:=9) mid20_11_1023 mid20_11_2047

theorem mid20_9_511 : dyadicBox 65536 48 3 9 11 511 :=
  join_box (k:=9) (j:=10) mid20_10_511 mid20_10_1023

theorem mid20_8_255 : dyadicBox 65536 48 3 8 12 255 :=
  join_box (k:=8) (j:=11) mid20_9_255 mid20_9_511

theorem mid20_7_127 : dyadicBox 65536 48 3 7 13 127 :=
  join_box (k:=7) (j:=12) mid20_8_127 mid20_8_255

theorem mid20_6_63 : dyadicBox 65536 48 3 6 14 63 :=
  join_box (k:=6) (j:=13) mid20_7_63 mid20_7_127

theorem mid20_5_31 : dyadicBox 65536 48 3 5 15 31 :=
  join_box (k:=5) (j:=14) mid20_6_31 mid20_6_63

theorem mid20_4_15 : dyadicBox 65536 48 3 4 16 15 :=
  join_box (k:=4) (j:=15) mid20_5_15 mid20_5_31

theorem mid20_3_7 : dyadicBox 65536 48 3 3 17 7 :=
  join_box (k:=3) (j:=16) mid20_4_7 mid20_4_15

theorem mid20_2_3 : dyadicBox 65536 48 3 2 18 3 :=
  join_box (k:=2) (j:=17) mid20_3_3 mid20_3_7

theorem mid20_1_1 : dyadicBox 65536 48 3 1 19 1 :=
  join_box (k:=1) (j:=18) mid20_2_1 mid20_2_3

theorem mid20_0_0 : dyadicBox 65536 48 3 0 20 0 :=
  join_box (k:=0) (j:=19) mid20_1_0 mid20_1_1

end FirstStops
end

-- Through20
section
namespace FirstStops

theorem mid_bound {x h : Nat} (hx : 21845≤x) (hu : x<2^20) (f : finish x h) :
    plain (626573*65535) (500000*65487) x h := by
  have w (y : Nat) := layer_cover (x:=y) (a:=21845) (by decide) (by decide) (by decide) (by decide) mid20_0_0
  have hl : x≤2^20-1 := by omega
  exact lift_interval (a:=21845) (b:=65536) (m:=2^20-1) (c:=48) (p:=626573) (q:=500000)
    (by decide) (fun _ _ _ y z => floor_plain y z) (fun y l u => w y l u) hx hl f

theorem plain_margin {p q x h : Nat} (b : plain p q x h) (m : 3*(p*x)<q*(4*(x-1))) :
    margin x h := by
  unfold margin
  apply Nat.lt_of_mul_lt_mul_left (a:=q)
  calc
    _ = 3 * (q*2^h) := by ac_rfl
    _ ≤ 3 * (p*(3^(odds h x)*x)) := Nat.mul_le_mul_left _ b
    _ = 3*(p*x)*3^(odds h x) := by ac_rfl
    _ < q*(4*(x-1))*3^(odds h x) :=
      Nat.mul_lt_mul_of_pos_right m (Nat.pow_pos (by decide))
    _ = _ := by ac_rfl

theorem margin20 {x h : Nat} (lo : 16≤x) (hi : x<2^20) (p : finish x h) :
    margin x h := by
  by_cases hx : x≤65536
  · exact low_margin lo hx p
  exact plain_margin (mid_bound (by omega) hi p) (by omega)

theorem through20 (n a b : Nat) (hp : 0<n) (hn : n+1<2^20)
    (pa : hits n a) (pb : hits (n+1) b) : law n a b := by
  by_cases h : n≤15
  · exact small hp h pa pb
  obtain ⟨j,pj,qj⟩ := to_short pa
  obtain ⟨k,pk,qk⟩ := to_short pb
  exact large (by omega) (of_margin pj qj (margin20 (by omega) (by omega) pj))
    (of_margin pk qk (margin20 (by omega) (by omega) pk))

theorem through20_or_synchronized (n a b : Nat) (hp : 0<n)
    (hs : n+1<2^20 ∨ ∃ k, 2^k≤n ∧ together k (n % 2^k))
    (pa : hits n a) (pb : hits (n+1) b) : law n a b := by
  by_cases low : n≤8
  · exact small hp (by omega) pa pb
  rcases hs with h|⟨k,hk,ht⟩
  · exact through20 n a b hp h pa pb
  · exact residue_law (by omega) hk pa pb ht

end FirstStops
end

-- LaneBoxes
section
namespace FirstStops

def zone (b m K k r : Nat) := ∀ q : Nat,
  b≤r+2^k*q → r+2^k*q<m → witness (b/4) (m-1) (2*K) (r+2^k*q)

theorem zone_join {b m K k r : Nat}
    (a : zone b m K (k+1) r) (d : zone b m K (k+1) (r+2^k)) : zone b m K k r := by
  intro q lo hi
  by_cases e : q % 2=0
  · have t : r+2^k*q = r+2^(k+1)*(q/2) := by
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(q/2)=q by omega]
    rw [t] at lo hi ⊢
    exact a _ lo hi
  · have t : r+2^k*q = r+2^k+2^(k+1)*(q/2) := by
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.add_assoc]
      conv => lhs; rw [show q=1+2*(q/2) by omega,Nat.mul_add,Nat.mul_one]
    rw [t] at lo hi ⊢
    exact d _ lo hi

theorem zone_easy {b m K k r : Nat}
    (hb : 2<b/4) (hk : 0<K) (hc : 2*K≤3*b)
    (test : blockPass (2*K) 4 (2^k) (3^(odds k r)) (incPart (2*K) k r)=true) :
    zone b m K k r := by
  intro q lo hi
  obtain ⟨e,g⟩ := lift_path k r q
  have h0 : offset k (r+2^k*q)=offset k r := by
    have v := affine k (r+2^k*q)
    rw [g,e,Nat.mul_add,affine,Nat.mul_add (3^(odds k r)) r,
      show 2^k*(3^(odds k r)*q)=3^(odds k r)*(2^k*q) by ac_rfl] at v
    omega
  have v : Frame (2*K) (r+2^k*q) k q (2^k) (path k r) (3^(odds k r)) (incPart (2*K) k r) :=
    ⟨rfl,g,by rw [e],by unfold incPart;rw [h0,e]⟩
  obtain ⟨j,hj,p,t⟩ := v.close test
  exact step_word hb (by omega) (by omega) (by omega) (by omega) hj p t

def laneTests (k r w A N j : Nat) : Bool :=
  let s := 3^(odds k r)
  let z := path k r + s*A
  let x := r/2 + 2^(k-1)*A
  let d := 2^(k-1)
  Nat.blt (z+s*N) (2^(w+1)) && Nat.blt (x+d*N) (2^w) &&
    Pack.linearScan w N z s x d j

theorem laneTests_ok {k r w A N j : Nat}
    (t : laneTests k r w A N j=true) {i : Nat} (hi : i<N) :
    path j (path k r + 3^(odds k r)*A + 3^(odds k r)*i) ≤
      r/2 + 2^(k-1)*A + 2^(k-1)*i := by
  simp only [laneTests,Bool.and_eq_true,Nat.blt_eq] at t
  exact Pack.linearScan_ok t.1.1 t.1.2 t.2 i hi

theorem zone_lanes {b m K k r w A N j : Nat}
    (hb : 2<b/4) (hk : 0<k) (hr : r<2^k) (hj : k+j≤K)
    (bl : b=2^k*A) (ml : m=2^k*(A+N))
    (test : laneTests k r w A N j=true) : zone b m K k r := by
  intro q lo hi
  have p : 0<2^k := Nat.pow_pos (by decide)
  have hq : A≤q := by
    by_cases e : A≤q
    · exact e
    · have z := Nat.mul_le_mul_left (2^k) (by omega : q+1≤A)
      rw [Nat.mul_succ] at z
      omega
  have uq : q<A+N := Nat.lt_of_mul_lt_mul_left (a:=2^k) (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hq
  have v := laneTests_ok test (by omega : i<N)
  have z : 2*path (k+j) (r+2^k*(A+i)) ≤ 1*(r+2^k*(A+i)) := by
    rw [path_add,(lift_path k r _).2,Nat.mul_add,Nat.one_mul]
    have s : 2^k=2*2^(k-1) := by
      conv => lhs;rw [← Nat.sub_add_cancel hk,Nat.pow_succ,Nat.mul_comm]
    rw [s,Nat.mul_add (2*_),Nat.mul_assoc 2,Nat.mul_assoc 2]
    rw [Nat.add_assoc] at v
    omega
  exact glide_witness (by decide) hb (by omega) (by omega) hj z

theorem zone_all {b m K : Nat} (a : zone b m K 0 0) {x : Nat}
    (hi : b-1<x) (lo : x≤m-1) (hm : 0<m) : witness (b/4) (m-1) (2*K) x := by
  simpa using a x (by simp;omega) (by simp;omega)

end FirstStops
end

-- LaneCheck
section
namespace FirstStops

def zoneCheck (K w A N : Nat) : Nat → Nat → Nat → Bool
  | 0,k,r => blockPass (2*K) 4 (2^k) (3^(odds k r)) (incPart (2*K) k r) ||
    laneTests k r w A N (K-k)
  | j+1,k,r =>
    blockPass (2*K) 4 (2^k) (3^(odds k r)) (incPart (2*K) k r) ||
    (zoneCheck K w A N j (k+1) r && zoneCheck K w A N j (k+1) (r+2^k))

theorem zoneCheck_ok {b m K w A N j k r : Nat}
    (hb : 2<b/4) (hc : 2*K≤3*b) (hk : 0<k+j)
    (hr : r<2^k) (hj : k+j≤K) (bl : b=2^(k+j)*A) (ml : m=2^(k+j)*(A+N))
    (test : zoneCheck K w A N j k r=true) : zone b m K k r := by
  induction j generalizing k r with
  | zero =>
    rw [zoneCheck,Bool.or_eq_true] at test
    rcases test with e|test
    · exact zone_easy hb (by omega) hc e
    exact zone_lanes hb hk hr (Nat.le_of_eq (Nat.add_sub_of_le hj)) bl ml test
  | succ j ih =>
    rw [zoneCheck,Bool.or_eq_true,Bool.and_eq_true] at test
    rcases test with e|⟨a,d⟩
    · exact zone_easy hb (by omega) hc e
    · have v : k+1+j=k+(j+1) := by omega
      have g : b=2^(k+1+j)*A := by rw [v,←bl]
      have h : m=2^(k+1+j)*(A+N) := by rw [v,←ml]
      exact zone_join (ih (by omega) (by rw [Nat.pow_succ];omega) (by omega) g h a)
        (ih (by omega) (by rw [Nat.pow_succ];omega) (by omega) g h d)

end FirstStops
end

-- Lanes24
section
namespace FirstStops

private theorem toZone24 {k r : Nat} (hk : k≤13) (hr : r<2^k)
    (t : zoneCheck 336 48 128 1920 (13-k) k r=true) : zone 1048576 16777216 336 k r := by
  have e : k+(13-k)=13 := by omega
  exact zoneCheck_ok (by decide) (by decide) (by omega) hr (by omega)
    (by rw [e]) (by rw [e]) t

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_1_0 : zone 1048576 16777216 336 1 0 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_2_1 : zone 1048576 16777216 336 2 1 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_4_3 : zone 1048576 16777216 336 4 3 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_5_11 : zone 1048576 16777216 336 5 11 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_27 : zone 1048576 16777216 336 10 27 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_539 : zone 1048576 16777216 336 10 539 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_27 : zone 1048576 16777216 336 9 27 :=
  zone_join l24_10_27 l24_10_539

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_283 : zone 1048576 16777216 336 10 283 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_795 : zone 1048576 16777216 336 10 795 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_283 : zone 1048576 16777216 336 9 283 :=
  zone_join l24_10_283 l24_10_795

theorem l24_8_27 : zone 1048576 16777216 336 8 27 :=
  zone_join l24_9_27 l24_9_283

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_155 : zone 1048576 16777216 336 10 155 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_667 : zone 1048576 16777216 336 10 667 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_155 : zone 1048576 16777216 336 9 155 :=
  zone_join l24_10_155 l24_10_667

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_9_411 : zone 1048576 16777216 336 9 411 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_8_155 : zone 1048576 16777216 336 8 155 :=
  zone_join l24_9_155 l24_9_411

theorem l24_7_27 : zone 1048576 16777216 336 7 27 :=
  zone_join l24_8_27 l24_8_155

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_91 : zone 1048576 16777216 336 10 91 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_603 : zone 1048576 16777216 336 10 603 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_91 : zone 1048576 16777216 336 9 91 :=
  zone_join l24_10_91 l24_10_603

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_9_347 : zone 1048576 16777216 336 9 347 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_8_91 : zone 1048576 16777216 336 8 91 :=
  zone_join l24_9_91 l24_9_347

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_8_219 : zone 1048576 16777216 336 8 219 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_7_91 : zone 1048576 16777216 336 7 91 :=
  zone_join l24_8_91 l24_8_219

theorem l24_6_27 : zone 1048576 16777216 336 6 27 :=
  zone_join l24_7_27 l24_7_91

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_7_59 : zone 1048576 16777216 336 7 59 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_8_123 : zone 1048576 16777216 336 8 123 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_251 : zone 1048576 16777216 336 10 251 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_763 : zone 1048576 16777216 336 10 763 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_251 : zone 1048576 16777216 336 9 251 :=
  zone_join l24_10_251 l24_10_763

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_9_507 : zone 1048576 16777216 336 9 507 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_8_251 : zone 1048576 16777216 336 8 251 :=
  zone_join l24_9_251 l24_9_507

theorem l24_7_123 : zone 1048576 16777216 336 7 123 :=
  zone_join l24_8_123 l24_8_251

theorem l24_6_59 : zone 1048576 16777216 336 6 59 :=
  zone_join l24_7_59 l24_7_123

theorem l24_5_27 : zone 1048576 16777216 336 5 27 :=
  zone_join l24_6_27 l24_6_59

theorem l24_4_11 : zone 1048576 16777216 336 4 11 :=
  zone_join l24_5_11 l24_5_27

theorem l24_3_3 : zone 1048576 16777216 336 3 3 :=
  zone_join l24_4_3 l24_4_11

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_7_7 : zone 1048576 16777216 336 7 7 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_9_71 : zone 1048576 16777216 336 9 71 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_327 : zone 1048576 16777216 336 10 327 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_839 : zone 1048576 16777216 336 10 839 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_327 : zone 1048576 16777216 336 9 327 :=
  zone_join l24_10_327 l24_10_839

theorem l24_8_71 : zone 1048576 16777216 336 8 71 :=
  zone_join l24_9_71 l24_9_327

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_8_199 : zone 1048576 16777216 336 8 199 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_7_71 : zone 1048576 16777216 336 7 71 :=
  zone_join l24_8_71 l24_8_199

theorem l24_6_7 : zone 1048576 16777216 336 6 7 :=
  zone_join l24_7_7 l24_7_71

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_8_39 : zone 1048576 16777216 336 8 39 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_167 : zone 1048576 16777216 336 10 167 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_679 : zone 1048576 16777216 336 10 679 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_167 : zone 1048576 16777216 336 9 167 :=
  zone_join l24_10_167 l24_10_679

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_9_423 : zone 1048576 16777216 336 9 423 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_8_167 : zone 1048576 16777216 336 8 167 :=
  zone_join l24_9_167 l24_9_423

theorem l24_7_39 : zone 1048576 16777216 336 7 39 :=
  zone_join l24_8_39 l24_8_167

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_103 : zone 1048576 16777216 336 10 103 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_615 : zone 1048576 16777216 336 10 615 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_103 : zone 1048576 16777216 336 9 103 :=
  zone_join l24_10_103 l24_10_615

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_359 : zone 1048576 16777216 336 10 359 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_871 : zone 1048576 16777216 336 10 871 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_359 : zone 1048576 16777216 336 9 359 :=
  zone_join l24_10_359 l24_10_871

theorem l24_8_103 : zone 1048576 16777216 336 8 103 :=
  zone_join l24_9_103 l24_9_359

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_231 : zone 1048576 16777216 336 10 231 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_743 : zone 1048576 16777216 336 10 743 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_231 : zone 1048576 16777216 336 9 231 :=
  zone_join l24_10_231 l24_10_743

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_9_487 : zone 1048576 16777216 336 9 487 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_8_231 : zone 1048576 16777216 336 8 231 :=
  zone_join l24_9_231 l24_9_487

theorem l24_7_103 : zone 1048576 16777216 336 7 103 :=
  zone_join l24_8_103 l24_8_231

theorem l24_6_39 : zone 1048576 16777216 336 6 39 :=
  zone_join l24_7_39 l24_7_103

theorem l24_5_7 : zone 1048576 16777216 336 5 7 :=
  zone_join l24_6_7 l24_6_39

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_5_23 : zone 1048576 16777216 336 5 23 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_4_7 : zone 1048576 16777216 336 4 7 :=
  zone_join l24_5_7 l24_5_23

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_7_15 : zone 1048576 16777216 336 7 15 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_8_79 : zone 1048576 16777216 336 8 79 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_207 : zone 1048576 16777216 336 10 207 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_719 : zone 1048576 16777216 336 10 719 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_207 : zone 1048576 16777216 336 9 207 :=
  zone_join l24_10_207 l24_10_719

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_9_463 : zone 1048576 16777216 336 9 463 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_8_207 : zone 1048576 16777216 336 8 207 :=
  zone_join l24_9_207 l24_9_463

theorem l24_7_79 : zone 1048576 16777216 336 7 79 :=
  zone_join l24_8_79 l24_8_207

theorem l24_6_15 : zone 1048576 16777216 336 6 15 :=
  zone_join l24_7_15 l24_7_79

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_47 : zone 1048576 16777216 336 10 47 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_559 : zone 1048576 16777216 336 10 559 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_47 : zone 1048576 16777216 336 9 47 :=
  zone_join l24_10_47 l24_10_559

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_9_303 : zone 1048576 16777216 336 9 303 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_8_47 : zone 1048576 16777216 336 8 47 :=
  zone_join l24_9_47 l24_9_303

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_8_175 : zone 1048576 16777216 336 8 175 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_7_47 : zone 1048576 16777216 336 7 47 :=
  zone_join l24_8_47 l24_8_175

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_111 : zone 1048576 16777216 336 10 111 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_623 : zone 1048576 16777216 336 10 623 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_111 : zone 1048576 16777216 336 9 111 :=
  zone_join l24_10_111 l24_10_623

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_9_367 : zone 1048576 16777216 336 9 367 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_8_111 : zone 1048576 16777216 336 8 111 :=
  zone_join l24_9_111 l24_9_367

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_239 : zone 1048576 16777216 336 10 239 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_751 : zone 1048576 16777216 336 10 751 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_239 : zone 1048576 16777216 336 9 239 :=
  zone_join l24_10_239 l24_10_751

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_495 : zone 1048576 16777216 336 10 495 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_1007 : zone 1048576 16777216 336 10 1007 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_495 : zone 1048576 16777216 336 9 495 :=
  zone_join l24_10_495 l24_10_1007

theorem l24_8_239 : zone 1048576 16777216 336 8 239 :=
  zone_join l24_9_239 l24_9_495

theorem l24_7_111 : zone 1048576 16777216 336 7 111 :=
  zone_join l24_8_111 l24_8_239

theorem l24_6_47 : zone 1048576 16777216 336 6 47 :=
  zone_join l24_7_47 l24_7_111

theorem l24_5_15 : zone 1048576 16777216 336 5 15 :=
  zone_join l24_6_15 l24_6_47

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_31 : zone 1048576 16777216 336 10 31 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_543 : zone 1048576 16777216 336 10 543 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_31 : zone 1048576 16777216 336 9 31 :=
  zone_join l24_10_31 l24_10_543

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_9_287 : zone 1048576 16777216 336 9 287 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_8_31 : zone 1048576 16777216 336 8 31 :=
  zone_join l24_9_31 l24_9_287

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_159 : zone 1048576 16777216 336 10 159 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_671 : zone 1048576 16777216 336 10 671 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_159 : zone 1048576 16777216 336 9 159 :=
  zone_join l24_10_159 l24_10_671

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_415 : zone 1048576 16777216 336 10 415 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_927 : zone 1048576 16777216 336 10 927 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_415 : zone 1048576 16777216 336 9 415 :=
  zone_join l24_10_415 l24_10_927

theorem l24_8_159 : zone 1048576 16777216 336 8 159 :=
  zone_join l24_9_159 l24_9_415

theorem l24_7_31 : zone 1048576 16777216 336 7 31 :=
  zone_join l24_8_31 l24_8_159

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_8_95 : zone 1048576 16777216 336 8 95 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_9_223 : zone 1048576 16777216 336 9 223 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_479 : zone 1048576 16777216 336 10 479 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_991 : zone 1048576 16777216 336 10 991 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_479 : zone 1048576 16777216 336 9 479 :=
  zone_join l24_10_479 l24_10_991

theorem l24_8_223 : zone 1048576 16777216 336 8 223 :=
  zone_join l24_9_223 l24_9_479

theorem l24_7_95 : zone 1048576 16777216 336 7 95 :=
  zone_join l24_8_95 l24_8_223

theorem l24_6_31 : zone 1048576 16777216 336 6 31 :=
  zone_join l24_7_31 l24_7_95

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_9_63 : zone 1048576 16777216 336 9 63 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_319 : zone 1048576 16777216 336 10 319 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_831 : zone 1048576 16777216 336 10 831 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_319 : zone 1048576 16777216 336 9 319 :=
  zone_join l24_10_319 l24_10_831

theorem l24_8_63 : zone 1048576 16777216 336 8 63 :=
  zone_join l24_9_63 l24_9_319

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_191 : zone 1048576 16777216 336 10 191 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_703 : zone 1048576 16777216 336 10 703 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_191 : zone 1048576 16777216 336 9 191 :=
  zone_join l24_10_191 l24_10_703

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_447 : zone 1048576 16777216 336 10 447 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_959 : zone 1048576 16777216 336 10 959 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_447 : zone 1048576 16777216 336 9 447 :=
  zone_join l24_10_447 l24_10_959

theorem l24_8_191 : zone 1048576 16777216 336 8 191 :=
  zone_join l24_9_191 l24_9_447

theorem l24_7_63 : zone 1048576 16777216 336 7 63 :=
  zone_join l24_8_63 l24_8_191

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_127 : zone 1048576 16777216 336 10 127 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_639 : zone 1048576 16777216 336 10 639 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_127 : zone 1048576 16777216 336 9 127 :=
  zone_join l24_10_127 l24_10_639

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_383 : zone 1048576 16777216 336 10 383 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_895 : zone 1048576 16777216 336 10 895 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_383 : zone 1048576 16777216 336 9 383 :=
  zone_join l24_10_383 l24_10_895

theorem l24_8_127 : zone 1048576 16777216 336 8 127 :=
  zone_join l24_9_127 l24_9_383

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_255 : zone 1048576 16777216 336 10 255 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_767 : zone 1048576 16777216 336 10 767 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_255 : zone 1048576 16777216 336 9 255 :=
  zone_join l24_10_255 l24_10_767

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_511 : zone 1048576 16777216 336 10 511 :=
  toZone24 (by decide) (by decide) (by decide)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem l24_10_1023 : zone 1048576 16777216 336 10 1023 :=
  toZone24 (by decide) (by decide) (by decide)

theorem l24_9_511 : zone 1048576 16777216 336 9 511 :=
  zone_join l24_10_511 l24_10_1023

theorem l24_8_255 : zone 1048576 16777216 336 8 255 :=
  zone_join l24_9_255 l24_9_511

theorem l24_7_127 : zone 1048576 16777216 336 7 127 :=
  zone_join l24_8_127 l24_8_255

theorem l24_6_63 : zone 1048576 16777216 336 6 63 :=
  zone_join l24_7_63 l24_7_127

theorem l24_5_31 : zone 1048576 16777216 336 5 31 :=
  zone_join l24_6_31 l24_6_63

theorem l24_4_15 : zone 1048576 16777216 336 4 15 :=
  zone_join l24_5_15 l24_5_31

theorem l24_3_7 : zone 1048576 16777216 336 3 7 :=
  zone_join l24_4_7 l24_4_15

theorem l24_2_3 : zone 1048576 16777216 336 2 3 :=
  zone_join l24_3_3 l24_3_7

theorem l24_1_1 : zone 1048576 16777216 336 1 1 :=
  zone_join l24_2_1 l24_2_3

theorem l24_0_0 : zone 1048576 16777216 336 0 0 :=
  zone_join l24_1_0 l24_1_1

end FirstStops
end

-- Through24
section
namespace FirstStops

theorem measured24 {x h : Nat} (hx : 262144≤x) (hu : x<2^24) (f : finish x h) :
    plain (626573*65535*786432) (500000*65487*785760) x h := by
  refine lift_interval (a:=262144) (b:=1048575) (m:=16777215) (c:=672)
    (p:=626573*65535) (q:=500000*65487) (by decide) ?_ ?_ hx (by omega) f
  · intro y t ylo yhi p
    exact mid_bound (by omega) (by omega) p
  · intro y ylo yhi
    exact zone_all l24_0_0 ylo yhi (by decide)

theorem margin24 {x h : Nat} (lo : 16≤x) (hi : x<2^24) (p : finish x h) :
    margin x h := by
  by_cases hx : x<2^20
  · exact margin20 lo hx p
  exact plain_margin (measured24 (by omega) hi p) (by omega)

theorem through24 (n a b : Nat) (hp : 0<n) (hn : n+1<2^24)
    (pa : hits n a) (pb : hits (n+1) b) : law n a b := by
  by_cases h : n≤15
  · exact small hp h pa pb
  obtain ⟨j,pj,qj⟩ := to_short pa
  obtain ⟨k,pk,qk⟩ := to_short pb
  exact large (by omega) (of_margin pj qj (margin24 (by omega) (by omega) pj))
    (of_margin pk qk (margin24 (by omega) (by omega) pk))

theorem through24_or_synchronized (n a b : Nat) (hp : 0<n)
    (hs : n+1<2^24 ∨ ∃ k, 2^k≤n ∧ together k (n % 2^k))
    (pa : hits n a) (pb : hits (n+1) b) : law n a b := by
  by_cases low : n≤8
  · exact small hp (by omega) pa pb
  rcases hs with h|⟨k,hk,ht⟩
  · exact through24 n a b hp h pa pb
  · exact residue_law (by omega) hk pa pb ht

end FirstStops
end

-- PackFold
section
namespace FirstStops.Pack

/-- Each live input field must still occur, possibly at a lower index.
The index calculation is not trusted. The two checks at a hop catch lost
low fields and collisions with stationary live fields, respectively. -/
def kept (w n x y : Nat) : Prop :=
  ∀ i, i<n → cell w x i≠0 → ∃ j, j<n ∧ cell w y j=cell w x i

def send (shift m v : Nat) :=
  let p := v &&& m
  (v ^^^ p) ||| (p >>> shift)

def allowed (shift m v : Nat) :=
  let low := m >>> shift
  Nat.beq (low <<< shift) m &&
  Nat.beq ((v ^^^ (v &&& m)) &&& low) 0

theorem cell_zero (w i : Nat) : cell w 0 i=0 := by simp [cell]

theorem send_kept {w n t v d : Nat} (hw : 0<w)
    (test : allowed (w*d) (paint w n t) v=true) :
    kept w n v (send (w*d) (paint w n t) v) := by
  let m := paint w n t
  let a := v &&& m
  let b := v ^^^ a
  change (Nat.beq ((m >>> (w*d)) <<< (w*d)) m &&
    Nat.beq (b &&& (m >>> (w*d))) 0)=true at test
  rw [Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at test
  obtain ⟨hl,hr⟩ := test
  intro i hi hp
  change ∃ j, j<n ∧ cell w (b ||| (a >>> (w*d))) j=cell w v i
  have disjoint (j : Nat) : cell w b j &&& cell w m (j+d)=0 := by
    have e := congrArg (fun z => cell w z j) hr
    simpa only [cell_and,cell_shr,cell_zero] using e
  rcases coat_all hw t hi with h|h
  · change cell w m i=0 at h
    have eq : cell w b i=cell w v i := by
      unfold b a
      rw [cell_xor,cell_and,h,Nat.and_zero,Nat.xor_zero]
    have z : cell w m (i+d)=0 := by
      by_cases hn : i+d<n
      · rcases coat_all hw t hn with k|k
        · exact k
        · change cell w m (i+d)=2^w-1 at k
          have r := disjoint i
          rw [k,Nat.and_two_pow_sub_one_of_lt_two_pow (cell_fit _ _ _),eq] at r
          exact (hp r).elim
      · have hlimit : m<2^(w*n) := by
          have hu' : fits w n (fun _ => 2^w-1) := by
            intro j _
            exact Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
          unfold m paint
          rw [single_shift,repeat_unit hw]
          apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ Nat.and_le_right)
          rw [rows_mul]
          simpa only [Nat.mul_one] using row_limit hu'
        exact cell_lo _ _ _ (Nat.lt_of_lt_of_le hlimit
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_of_not_lt hn))))
    refine ⟨i,hi,?_⟩
    rw [cell_or,cell_shr,eq,show cell w a (i+d)=0 by
      unfold a;rw [cell_and,z,Nat.and_zero],Nat.or_zero]
  · change cell w m i=2^w-1 at h
    have id : d≤i := by
      by_cases q : i<d
      · have e := cell_shl_low (w:=w) (v:=m >>> (w*d)) q
        rw [hl,h] at e
        have r : 1<2^w := Nat.pow_le_pow_right (by decide : 2>0) (by omega : 1≤w)
        omega
      · omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le id
    rw [Nat.add_comm d j] at *
    have z := disjoint j
    rw [h,Nat.and_two_pow_sub_one_of_lt_two_pow (cell_fit _ _ _)] at z
    refine ⟨j,by omega,?_⟩
    rw [cell_or,cell_shr,z,Nat.zero_or]
    unfold a
    rw [cell_and,h,Nat.and_two_pow_sub_one_of_lt_two_pow (cell_fit _ _ _)]

def direct (w n : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,z => z
  | k+1,d,r,z =>
    let m := paint w n r
    let q := send (w*d) m r
    direct w n k (2*d) (q >>> 1) (send (w*d) m z)

def authorize (w n : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => true
  | k+1,d,r,z =>
    let m := paint w n r
    let q := send (w*d) m r
    allowed (w*d) m z && authorize w n k (2*d) (q >>> 1) (send (w*d) m z)

theorem direct_kept {w n k d r z : Nat} (hw : 0<w) (t : authorize w n k d r z=true) :
    kept w n z (direct w n k d r z) := by
  induction k generalizing d r z with
  | zero =>
    intro i hi _
    exact ⟨i,hi,rfl⟩
  | succ k ih =>
    rw [authorize] at t
    rw [Bool.and_eq_true] at t
    intro i hi hp
    obtain ⟨j,hj,he⟩ := send_kept hw t.1 i hi hp
    obtain ⟨l,hl,hle⟩ := ih t.2 j hj (he ▸ hp)
    exact ⟨l,hl,hle.trans he⟩

end FirstStops.Pack
end

-- PackFlight
section
namespace FirstStops.Pack

def fly (B U M : Nat) (next : Nat → Bool) : Nat → Nat → Bool
  | 0,x => Nat.beq (x &&& M) 0 && next x
  | k+1,x => Nat.beq (x &&& M) 0 && fly B U M next k (hop B U x)

def flight (w n k x : Nat) (next : Nat → Bool) :=
  fly (1 <<< (w+1)) (repeatUnit (w+1) n) (topMask w n) next k x

theorem fly_sound {w n k : Nat} {f : Nat → Nat} {next : Nat → Bool}
    (hf : fits (w+1) n f)
    (test : fly (2^(w+1)) (repeatUnit (w+1) n) (topMask w n) next k (rows (w+1) n f)=true) :
    fits w n (fun i => path k (f i)) ∧ next (rows (w+1) n (fun i => path k (f i)))=true := by
  induction k generalizing f with
  | zero =>
    rw [fly,Bool.and_eq_true,Nat.beq_eq] at test
    exact ⟨guard_sufficient hf test.1,test.2⟩
  | succ k ih =>
    rw [fly,Bool.and_eq_true,Nat.beq_eq] at test
    obtain ⟨a,b⟩ := test
    have ok := guard_sufficient hf a
    rw [repeat_unit (show 0<w+1 by omega),hop_correct (by omega) hf] at b
    rw [← repeat_unit (show 0<w+1 by omega)] at b
    exact ih (fits_next ok) b

theorem flight_sound {w n k : Nat} {f : Nat → Nat} {next : Nat → Bool}
    (hf : fits (w+1) n f)
    (test : flight w n k (rows (w+1) n f) next=true) :
    fits w n (fun i => path k (f i)) ∧ next (rows (w+1) n (fun i => path k (f i)))=true := by
  rw [flight,single_shift] at test
  exact fly_sound hf test

def flags (w n x a : Nat) := ((x+a) >>> w) &&& repeatUnit (w+1) n

def filterMask (w n x a : Nat) := ((1 <<< (w+1))-1)*flags w n x a

theorem flag_digit (w i v : Nat) :
    bit (cell (w+1) (v >>> w) i) = cell (w+1) v i / 2^w := by
  unfold bit cell
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    Nat.mod_mod_of_dvd _ (show 2∣2^(w+1) from Nat.pow_dvd_pow 2 (Nat.le_add_left 1 w)),
    Nat.pow_succ 2 w, Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,
    Nat.mul_comm (2^w)]

theorem keep_large {w n i : Nat} {f g : Nat → Nat} (hf : fits w n f) (hg : fits w n g)
    (hi : i<n) (fail : g i < f i) :
    cell (w+1) (rows (w+1) n f &&& filterMask w n (rows (w+1) n f)
      (rows (w+1) n (fun j => 2^w-1-g j))) i=f i := by
  have hx := fits_up hf
  have ha : fits (w+1) n (fun j => f j+(2^w-1-g j)) := by
    intro j hj
    have h := hf j hj
    dsimp only
    rw [Nat.pow_succ]
    omega
  have low := hf i hi
  have high := hg i hi
  have hq : (f i+(2^w-1-g i))/2^w=1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [cell_and,cell_row hx hi]
  unfold filterMask flags
  change f i &&& cell (w+1) (paint (w+1) n ((rows (w+1) n f+
    rows (w+1) n (fun j => 2^w-1-g j)) >>> w)) i=f i
  rw [coat (by omega) _ hi,flag_digit,rows_sum,cell_row ha hi,hq,Nat.mul_one]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (hx i hi)

end FirstStops.Pack
end

-- PackTrim
section
namespace FirstStops.Pack

/-- A radix cumulative sum suggests the displacement of each nonempty field.
Only the routing tests and the final size check are used in the proof. -/
def trim (w n s x a : Nat) (next : Nat → Nat → Bool) : Bool :=
  let W := w+1
  let b := (1 <<< W)-1
  let live := flags w n x a
  let m := b*live
  let z := x &&& m
  let off := repeatUnit W n-live
  let used := off % b
  let dst := n-used
  let prefixCode := ((used <<< (W*n))-(off <<< W))/b
  let rot := prefixCode &&& m
  let out := direct W n s 1 rot z
  authorize W n s 1 rot z &&
    Nat.blt out (1 <<< (W*dst)) && next dst out

theorem trim_keeps {w n s : Nat} {f g : Nat → Nat} {next : Nat → Nat → Bool}
    (hf : fits w n f) (hg : fits w n g)
    (test : trim w n s (rows (w+1) n f) (rows (w+1) n (fun i => 2^w-1-g i)) next=true) :
    ∃ (k : Nat) (u : Nat → Nat), fits (w+1) k u ∧ next k (rows (w+1) k u)=true ∧
      ∀ i, i<n → g i<f i → ∃ j, j<k ∧ u j=f i := by
  let x := rows (w+1) n f
  let a := rows (w+1) n (fun i => 2^w-1-g i)
  let m := filterMask w n x a
  let off := repeatUnit (w+1) n - flags w n x a
  let b := (1 <<< (w+1))-1
  let used := off % b
  let dst := n-used
  let rot := (((used <<< ((w+1)*n))-(off <<< (w+1)))/b) &&& m
  let z := x &&& m
  let out := direct (w+1) n s 1 rot z
  change (authorize (w+1) n s 1 rot z && Nat.blt out (1 <<< ((w+1)*dst)) &&
    next dst out)=true at test
  rw [Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,single_shift] at test
  obtain ⟨⟨v,small⟩,pass⟩ := test
  refine ⟨dst,cell (w+1) out,fun _ _ => cell_fit _ _ _,by rw [decode small];exact pass,?_⟩
  intro i hi he
  have hit : cell (w+1) z i=f i := keep_large hf hg hi he
  have hp : cell (w+1) z i≠0 := by omega
  obtain ⟨j,_,eq⟩ := direct_kept (by omega) v i hi hp
  have h : cell (w+1) out j=f i := eq.trans hit
  exact ⟨j,cell_bound _ _ _ _ small (by rw [h];omega),h⟩

def stretch (w n s k x a : Nat) (next : Nat → Nat → Bool) :=
  flight w n k x (fun z => trim w n s z a next)

def fixedOff (w n t : Nat) := ((1 <<< w)-1-t)*repeatUnit (w+1) n

theorem fixed_eq (w n t : Nat) :
    fixedOff w n t = rows (w+1) n (fun _ => 2^w-1-t) := by
  rw [fixedOff,repeat_unit (by omega),single_shift,rows_mul]
  simp


theorem stretch_sound {w n s k i t b : Nat} {f g : Nat → Nat} {next : Nat → Nat → Bool}
    (hf : fits (w+1) n f) (hg : fits w n g)
    (test : stretch w n s k (rows (w+1) n f) (rows (w+1) n (fun i => 2^w-1-g i)) next=true)
    (run : ∀ (m : Nat) (u : Nat → Nat), fits (w+1) m u → next m (rows (w+1) m u)=true →
      ∀ i, i<m → ∃ j, j≤t ∧ path j (u i) ≤ b)
    (hi : i<n) (hb : b≤g i) : ∃ j, j≤k+t ∧ path j (f i) ≤ g i := by
  unfold stretch at test
  obtain ⟨ht,h⟩ := flight_sound hf test
  by_cases e : path k (f i)≤g i
  · exact ⟨k,by omega,e⟩
  obtain ⟨m,u,hf',test',how⟩ := trim_keeps ht hg h
  obtain ⟨l,hl,eq⟩ := how i hi (Nat.lt_of_not_le e)
  obtain ⟨j,hj,hj'⟩ := run m u hf' test' l hl
  rw [eq] at hj'
  exact ⟨k+j,by omega,by rw [path_add];exact Nat.le_trans hj' hb⟩

end FirstStops.Pack
end

-- PackStream
section
namespace FirstStops.Pack

abbrev Plan := List (Nat × Nat)
def length (tail : Nat) : Plan → Nat
  | [] => tail
  | (k,_)::bs => k + length tail bs

def sweep (w b tail : Nat) : Plan → Nat → Nat → Bool
  | [],n,x => scan (1 <<< (w+1)) (repeatUnit (w+1) n) (topMask w n) (fixedOff w n b) tail x
  | (k,s)::bs,n,x => Nat.beq n 0 ||
    stretch w n s k x (fixedOff w n b) (sweep w b tail bs)

theorem sweep_ok {w b tail : Nat} (hb : b<2^w) (bs : Plan) :
    ∀ (n : Nat) (f : Nat → Nat), fits (w+1) n f → sweep w b tail bs n (rows (w+1) n f)=true →
      ∀ i, i<n → ∃ j, j≤length tail bs ∧ path j (f i)≤b := by
  induction bs with
  | nil =>
    intro n f hf test i hi
    rw [sweep,single_shift,fixed_eq] at test
    exact ⟨tail,Nat.le_refl _,scan_sound (g:=fun _ => b) hf (fun _ _ => hb) test i hi⟩
  | cons p bs ih =>
    obtain ⟨k,s⟩ := p
    intro n f hf test i hi
    rw [sweep,Bool.or_eq_true,Nat.beq_eq,fixed_eq] at test
    rcases test with h|h
    · omega
    exact stretch_sound (g:=fun _ => b) hf (fun _ _ => hb) h ih hi (Nat.le_refl _)

def stream (w n a d b e k s m tail : Nat) (bs : Plan) :=
  let x := rampPack (w+1) n a d
  let A := ((1 <<< w)-1)*repeatUnit (w+1) n - rampPack (w+1) n b e
  stretch w n s k x A (sweep w m tail bs)

theorem stream_sound {w n a d b e k s m tail : Nat} {bs : Plan}
    (ha : a+d*n<2^(w+1)) (hb : b+e*n<2^w) (hm : m≤b)
    (test : stream w n a d b e k s m tail bs=true) {i : Nat} (hi : i<n) :
    ∃ j, j≤k+length tail bs ∧ path j (a+d*i) ≤ b+e*i := by
  have hfg (x y m : Nat) (h : x+y*n<2^m) : fits m n (fun i => x+y*i) := by
    intro i hi
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left y (Nat.le_of_lt hi)) _) h
  have hg := hfg b e w hb
  unfold stream at test
  dsimp only at test
  rw [encode (by omega),encode (by omega)] at test
  have hd : ((1 <<< w)-1)*repeatUnit (w+1) n = rows (w+1) n (fun _ => 2^w-1) := by
    rw [single_shift,repeat_unit (by omega),rows_mul]
    simp
  rw [hd,sub_rows (by intro i hi;exact Nat.le_sub_one_of_lt (hg i hi))] at test
  exact stretch_sound (hfg a d (w+1) ha) hg test (sweep_ok (by omega) bs) hi (by omega)

end FirstStops.Pack
end

-- UnitStream
section
namespace FirstStops.Gate

structure Program where
  depth : Nat
  start : Nat
  size : Nat
  sweepBits : Nat
  first : Nat
  stages : Pack.Plan
  last : Nat
  time : Nat

namespace Program
variable (p : Program)

def lower := 3*2^p.depth*p.start
def upper := 3*2^p.depth*(p.start+p.size)
def Pass := 3≤p.depth ∧ 0<p.start ∧ p.depth+(p.first+Pack.length p.last p.stages)≤p.time

def run (r w : Nat) : Bool :=
  let jumpSize := 3*3^(odds p.depth r)
  let a := path p.depth r + jumpSize*p.start
  let step := 21*2^(p.depth-3)
  let m := step*p.start
  let b := 7*r/8+m
  Nat.blt (a+jumpSize*p.size) (1 <<< (w+1)) &&
  Nat.blt (b+step*p.size) (1 <<< w) &&
  Pack.stream w p.size a jumpSize b step p.first p.sweepBits m p.last p.stages

theorem run_step {r w i : Nat} (ok : p.Pass) (runok : p.run r w=true) (hi : i<p.size) :
    ∃ j, j≤p.time ∧ 8*path j (town p.depth r (p.start+i)) ≤ 7*town p.depth r (p.start+i) := by
  simp only [run,Bool.and_eq_true,Nat.blt_eq,Pack.single_shift] at runok
  obtain ⟨⟨a,b⟩,c⟩ := runok
  obtain ⟨j,hj,h⟩ := Pack.stream_sound a b (Nat.le_add_left _ _) c hi
  obtain ⟨hd,_,ht⟩ := ok
  refine ⟨p.depth+j,by omega,?_⟩
  unfold town
  rw [path_add,(lift_path p.depth r _).2]
  have e : path p.depth r + 3 ^ odds p.depth r * (3 * (p.start + i)) =
      path p.depth r + (3*3^odds p.depth r)*p.start + (3*3^odds p.depth r)*i := by
    rw [Nat.mul_add 3,Nat.mul_add (3^_)]
    ac_rfl
  rw [e]
  refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
  have z : 2^p.depth=8*2^(p.depth-3) := by
    conv => lhs;rw [← Nat.add_sub_of_le hd,Nat.pow_add]
  have m : 8*(21*2^(p.depth-3)*(p.start+i))=7*(2^p.depth*(3*(p.start+i))) := by
    rw [z,← Nat.mul_assoc 8,← Nat.mul_assoc 8 21,← Nat.mul_assoc 7,
      ← Nat.mul_assoc 7 8,← Nat.mul_assoc (7*8*_) 3,Nat.mul_comm _ 3]
    rw [← Nat.mul_assoc 3]
  rw [Nat.add_assoc (7*r/8),← Nat.mul_add,Nat.mul_add 8,Nat.mul_add 7,m]
  omega

theorem run_region {r w : Nat} (ok : p.Pass) (lo : 2<p.lower/4) (hr : r<3*2^p.depth)
    (test : p.run r w=true) : region p.lower p.upper (8*p.time) p.depth r := by
  intro q hmin hmax hu
  have tx : town p.depth r q=r+3*2^p.depth*q := by unfold town;ac_rfl
  have ha : p.start≤q := by
    by_cases x : p.start≤q
    · exact x
    have n := Nat.mul_le_mul_left (3*2^p.depth) (show q+1≤p.start by omega)
    rw [Nat.mul_succ] at n
    rw [tx] at hmin
    unfold lower at hmin
    omega
  have hz : q<p.start+p.size := by
    unfold upper at hmax
    rw [tx] at hmax
    exact Nat.lt_of_mul_lt_mul_left (a:=3*2^p.depth) (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,hj,h⟩ := p.run_step ok test (show i<p.size by omega)
  exact glide_exit (a:=7) (by decide) lo (by omega) hu hj h

end Program
end FirstStops.Gate
end

-- UnitBook
section
namespace FirstStops.Gate

inductive Book where
  | back (d s : Nat)
  | slow (w : Nat)
  | split (l r : Book)

namespace Book

def verify (p : Program) : Book → Nat → Nat → Bool
  | back d s,k,r => hit (8*p.time) k r d s
  | slow w,k,r => Nat.beq k p.depth && p.run r w
  | split l u,k,r => Nat.blt k p.depth && verify p l (k+1) r &&
      verify p u (k+1) (r+3*2^k)

theorem valid {p : Program} (hp : p.Pass) (lo : 2<p.lower/4)
    {tree : Book} {k r : Nat} (hk : k≤p.depth) (hr : r<3*2^k)
    (test : verify p tree k r=true) :
    region p.lower p.upper (8*p.time) k r := by
  induction tree generalizing k r with
  | back d s =>
    apply hit_region (d:=d) (s:=s) _ test
    have e := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0<2) hk)
    exact Nat.le_trans e (Nat.le_mul_of_pos_right _ hp.2.1)
  | slow w =>
    rw [verify,Bool.and_eq_true,Nat.beq_eq] at test
    obtain ⟨rfl,h⟩ := test
    exact p.run_region hp lo hr h
  | split l u ih ie =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at test
    obtain ⟨⟨h,ok⟩,done⟩ := test
    apply pair
    · exact ih (by omega) (by rw [Nat.pow_succ];omega) ok
    · exact ie (by omega) (by rw [Nat.pow_succ];omega) done

end Book
end FirstStops.Gate
end

-- UnitLocal
section
namespace FirstStops.Gate

def checked (B : Nat) := ∀ x, 12582912≤x → x<B → x % 3≠0 → exitTo 3145728 4640 x

def num : Nat := 626573*65535*786432*9437184
def den : Nat := 500000*65487*785760*9432544

theorem unit_shift {x h B : Nat} (f : checked B) (hx : 3145728≤x) (hu : x<B)
    (p : x % 3≠0) (h₁ : finish x h) : shifted 4640 num den x h := by
  refine move_bound (a:=3145728) (b:=12582912) (m:=B) (c:=4640)
    (p:=626573*65535*786432) (q:=500000*65487*785760) (by decide) ?_ f hx hu p h₁
  intro y t low high ht
  exact measured24 (by omega) (by omega) ht

theorem unit_margin {x h B : Nat} (f : checked B) (hx : 16≤x) (hu : x<B)
    (p : x % 3≠0) (h₁ : finish x h) : margin x h := by
  by_cases low : x<2^24
  · exact margin24 hx low h₁
  refine plain_margin (shifted_plain (unit_shift f (by omega) hu p h₁)) ?_
  unfold num den
  omega

theorem odd_margin {x h : Nat} (hx : 3145728≤x) (od : x % 2=1)
    (s : shifted 4640 num den (jump x) h) : margin x (h+1) := by
  have e := jump_eq x
  rw [show bit x=1 from od,Nat.pow_one] at e
  have v : 2*(num*(3*jump x-4640)) < den*(4*(x-1)*3) := by
    unfold num den
    omega
  unfold margin
  rw [Nat.pow_succ,odds,show bit x=1 from od,Nat.pow_add,Nat.pow_one]
  apply Nat.lt_of_mul_lt_mul_left (a:=den)
  calc
    _ = 2*(3*den*2^h) := by ac_rfl
    _ ≤ 2*(num*divPart 4640 h (jump x)) := Nat.mul_le_mul_left 2 s
    _ = 2*(num*(3*jump x-4640))*3^(odds h (jump x)) := by
      rw [divPart,Nat.mul_comm (3^_),Nat.mul_assoc 2 (num*_ ) _,Nat.mul_assoc num]
    _ < _ := by
      have hm := Nat.mul_lt_mul_of_pos_right v (show 0<3^(odds h (jump x)) from Nat.pow_pos (by decide))
      exact Nat.lt_of_lt_of_eq hm (by ac_rfl)

theorem margin_below {x h B : Nat} (f : checked B) (hx : 16≤x)
    (hu : 3*x+1<2*B) (p : finish x h) : margin x h := by
  induction h generalizing x with
  | zero => have := finish_zero p;omega
  | succ h ih =>
    by_cases low : x<2^24
    · exact margin24 hx low p
    have e := jump_eq x
    have t := (finish_tail p).2
    by_cases q : x % 2=0
    · rw [show bit x=0 from q,Nat.pow_zero] at e
      have b := ih (by omega) (by omega) t
      unfold margin at *
      rw [Nat.pow_succ,odds,show bit x=0 from q,Nat.zero_add]
      calc
        _ = 3*2^h*2 := by ac_rfl
        _ < 4*(jump x-1)*3^(odds h (jump x))*2 := Nat.mul_lt_mul_of_pos_right b (by decide)
        _ = 4*((jump x-1)*2)*3^(odds h (jump x)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    · have a : bit x=1 := by unfold bit;omega
      rw [a,Nat.pow_one] at e
      exact odd_margin (by omega) a (unit_shift f (by omega) (by omega) (by omega) t)

theorem local_law {B : Nat} (f : checked B) (n a b : Nat) (hp : 0<n)
    (hs : 3*(n+1)+1<2*B ∨ ∃ k, 2^k≤n ∧ together k (n % 2^k))
    (pa : hits n a) (pb : hits (n+1) b) : law n a b := by
  by_cases low : n≤15
  · exact small hp low pa pb
  rcases hs with h|⟨k,hk,ht⟩
  · obtain ⟨j,pj,qj⟩ := to_short pa
    obtain ⟨l,pl,ql⟩ := to_short pb
    exact large (by omega) (of_margin pj qj (margin_below f (by omega) (by omega) pj))
      (of_margin pl ql (margin_below f (by omega) h pl))
  · exact residue_law (by omega) hk pa pb ht

end FirstStops.Gate
end

-- UnitSecondStem
section
namespace FirstStops.Gate.UnitSecond
open Book

def config : Program := ⟨17, 32, 32736, 15, 31, [(55,15),(105,15)], 372, 580⟩
abbrev group (j r : Nat) := region 12582912 12884901888 4640 j r
theorem equip (b : Book) {j r : Nat} (hj : j≤17) (hr : r<3*2^j)
    (e : verify config b j r=true) : group j r :=
  valid (p:=config) (by unfold Program.Pass config; decide) (by decide) hj hr e

end FirstStops.Gate.UnitSecond
end
